// ============================================
// Ferzen-Md Lite - index.js
// Tech: Node.js + @whiskeysockets/baileys
// Lcaseogin: Pairing Code (tanpa QR)
// ============================================

import makeWASocket, {
  useMultiFileAuthState,
  DisconnectReason,
  downloadContentFromMessage,
  jidNormalizedUser,
  getContentType,
  generateWAMessageFromContent,
  proto,
} from '@whiskeysockets/baileys'
import { Boom } from '@hapi/boom'
import pino from 'pino'
import sharp from 'sharp'
import ytdl from '@distube/ytdl-core'
import readline from 'readline'
import { exec } from 'child_process'
import { promisify } from 'util'
import { tmpdir } from 'os'
import { writeFile, unlink, readFile, mkdir } from 'fs/promises'
import { existsSync } from 'fs'
import { join } from 'path'
import { randomInt } from 'crypto'
import config from './config.js'
import { bratGen } from 'brat-canvas'
import yts from 'yt-search'
import { GoogleGenAI } from '@google/genai'

const execAsync = promisify(exec)
const logger    = pino({ level: 'silent' })

// ── STORAGE PATHS ─────────────────────────────────────────────────────────────
const DATA_DIR       = config.sessionDir
const USER_FILE      = join(DATA_DIR, 'users.json')
const OWNER_FILE     = join(DATA_DIR, 'owners.json')
const GROUP_CFG_FILE = join(DATA_DIR, 'groups.json')

// ── GLOBAL STATE ──────────────────────────────────────────────────────────────
const spamMap       = new Map()
const cooldownMap   = new Map()
const gameMap       = new Map()
const broadcastList = new Set()
let ownerList       = [...config.owner]
const groupCfg      = new Map()   // jid → per-group settings
const userDB        = new Map()   // num → backwards-compatible user records
const knownGroups   = new Set()

let storedPhoneNumber    = config.phoneNumber?.replace(/[^0-9]/g, '') || ''
let pairingCodeRequested = false
let reconnectAttempts    = 0
const MAX_RECONNECT      = 15
let saveUserTimer        = null

// ── EXTRA BOT STATE ─────────────────────────────────────────────────
const blockedUsers = new Set()
const commandStats = new Map()
let maintenanceMode = false

// ── ECONOMY CONSTANTS ─────────────────────────────────────────────────────────

const CREDIT_START   = 5
const COIN_TO_CREDIT = 10

// ── PERSISTENT DATA ───────────────────────────────────────────────────────────

async function loadData() {
  try {
    if (existsSync(USER_FILE)) {
      const raw = JSON.parse(await readFile(USER_FILE, 'utf8'))
      for (const [k, v] of Object.entries(raw)) userDB.set(k, v)
    }
  } catch {}
  try {
    if (existsSync(OWNER_FILE)) {
      const raw = JSON.parse(await readFile(OWNER_FILE, 'utf8'))
      if (Array.isArray(raw) && raw.length) ownerList = raw
    }
  } catch {}
  try {
    if (existsSync(GROUP_CFG_FILE)) {
      const raw = JSON.parse(await readFile(GROUP_CFG_FILE, 'utf8'))
      for (const [k, v] of Object.entries(raw)) groupCfg.set(k, v)
    }
  } catch {}
}

function scheduleSaveUsers() {
  if (saveUserTimer) clearTimeout(saveUserTimer)
  saveUserTimer = setTimeout(async () => {
    try {
      const obj = {}
      for (const [k, v] of userDB) obj[k] = v
      await writeFile(USER_FILE, JSON.stringify(obj))
    } catch {}
  }, 5000)
}

async function saveOwners() {
  try { await writeFile(OWNER_FILE, JSON.stringify(ownerList)) } catch {}
}

async function saveGroups() {
  try {
    const obj = {}
    for (const [k, v] of groupCfg) obj[k] = v
    await writeFile(GROUP_CFG_FILE, JSON.stringify(obj))
  } catch {}
}

// ── USER DATA ─────────────────────────────────────────────────────────────────

function getUserData(jid) {
  const key = jid.split('@')[0]

  if (!userDB.has(key)) {
    userDB.set(key, {
      nick: '',
      coins: 0,
      credits: CREDIT_START,
      level: 1,
      xp: 0,
      joinDate: Date.now(),
      commandCount: 0,
      games: {
        played: 0,
        wins: 0,
        losses: 0
      },
      lastDaily: '',
      lastLogin: '',
      afk: '',
    })

    scheduleSaveUsers()
  }

  const user = userDB.get(key)

  // Pastikan data game tetap valid
  if (!user.games || typeof user.games !== 'object') {
    user.games = {}
  }

  for (const gameKey of ['played', 'wins', 'losses']) {
    if (!Number.isFinite(Number(user.games[gameKey]))) {
      user.games[gameKey] = 0
    }
  }

  // Default data untuk user lama
  for (const [keyName, value] of Object.entries({
    nick: '',
    coins: 0,
    credits: CREDIT_START,
    level: 1,
    xp: 0,
    joinDate: Date.now(),
    commandCount: 0,
    lastDaily: '',
    lastLogin: '',
    afk: '',
  })) {
    if (user[keyName] === undefined) {
      user[keyName] = value
    }
  }

  return user
}

function addCoins(jid, n) {
  const u = getUserData(jid)
  u.coins += n
  scheduleSaveUsers()
  return u.coins
}

function addCredits(jid, n) {
  const u = getUserData(jid)
  u.credits += n
  scheduleSaveUsers()
  return u.credits
}

function addXP(jid, amount = 5) {
  const u = getUserData(jid)

  if (!Number.isFinite(Number(u.xp))) {
    u.xp = 0
  }

  if (!Number.isFinite(Number(u.level)) || Number(u.level) < 1) {
    u.level = 1
  }

  u.xp += Number(amount)

  let levelUp = false

  while (u.xp >= u.level * 100) {
    u.xp -= u.level * 100
    u.level++
    levelUp = true
  }

  scheduleSaveUsers()

  return {
    xp: u.xp,
    level: u.level,
    levelUp
  }
}

function recordGame(jid, result) {
  const u = getUserData(jid)
  u.games.played++
  if (result === 'win') u.games.wins++
  if (result === 'loss') u.games.losses++
  scheduleSaveUsers()
  return u.games
}

function todayKey() {
  return new Date().toLocaleDateString('en-CA', { timeZone: 'Asia/Jakarta' })
}

function formatDate(value) {
  if (!value) return '-'
  return new Date(value).toLocaleDateString('id-ID', { dateStyle: 'medium' })
}

function formatUptimeSince(value) {
  const timestamp = typeof value === 'number' ? value : Date.parse(value)
  const days = Math.max(0, Math.floor((Date.now() - (Number.isFinite(timestamp) ? timestamp : Date.now())) / 86_400_000))
  if (days < 1) return 'kurang dari 1 hari'
  if (days < 30) return `${days} hari`
  const months = Math.floor(days / 30)
  return `${months} bulan ${days % 30} hari`
}

function groupSettings(jid) {
  if (!groupCfg.has(jid)) groupCfg.set(jid, {})
  return groupCfg.get(jid)
}

function totalCommands() {
  return [...userDB.values()].reduce((sum, user) => sum + (Number(user.commandCount) || 0), 0)
}

function gameReward(level) {
  const ranges = { easy: [1, 3], medium: [4, 6], hard: [7, 10], veryhard: [10, 20] }
  const [min, max] = ranges[level] || ranges.easy
  return randomInt(min, max + 1)
}

function addGameReward(jid, level = 'easy') {
  const reward = gameReward(level)
  const total = addCoins(jid, reward)
  return { reward, total }
}

const LIGHT_GAMES = {
  tebakkata: [
    ['Sesuatu yang punya jarum tapi tidak bisa menjahit?', 'jam'],
    ['Hewan yang dikenal sebagai raja hutan?', 'singa'],
  ],
  tebakgambar: [['Aku berbentuk bulat, punya jarum, dan biasanya menempel di dinding. Apa aku?', 'jam dinding']],
  tebaklogo: [['Logo berbentuk apel yang sudah digigit adalah logo perusahaan apa?', 'apple']],
  tebaknegara: [['Negara dengan Menara Eiffel?', 'prancis']],
  tebakemoji: [['Emoji 🐼 menunjukkan hewan apa?', 'panda']],
  tebakfilm: [['Film tentang kapal Titanic yang tenggelam dibintangi Leonardo DiCaprio?', 'titanic']],
  tebakhero: [['Superhero dengan perisai bergambar bintang?', 'captain america']],
  tebakml: [['Hero Mobile Legends yang dikenal sebagai raja barbar?', 'alucard']],
  tebakhok: [['Olahraga bela diri asal Jepang dengan sabuk warna-warni?', 'karate']],
  tebakbuah: [['Buah berwarna kuning yang biasa dimakan monyet?', 'pisang']],
  tebakhewan: [['Hewan yang memiliki belalai?', 'gajah']],
  tebakbendera: [['Bendera merah dan putih adalah bendera negara?', 'indonesia']],
  tebakkalimat: [['Lengkapi kalimat: sedikit-sedikit lama-lama menjadi ____?', 'bukit']],
  tebaklirik: [['Lanjutkan: “Balonku ada lima, rupa-rupa ____”?', 'warna']],
  susunkata: [['A-K-U-R-A', 'akura']],
  siapakahaku: [['Aku punya sayap tapi bukan burung, dan membawa orang. Aku?', 'pesawat']],
  caklontong: [['Hewan apa yang paling kaya?', 'beruang']],
  hangman: [['Aku punya banyak gigi tetapi tidak bisa menggigit. Apa aku?', 'sisir']],
}

function startLightGame(jid, sender, cmd) {
  const entry = randomChoice(LIGHT_GAMES[cmd] || [
    ['Ibukota Indonesia?', 'jakarta'],
    ['Planet terbesar?', 'jupiter'],
  ])
  const key = `guess:${jid}:${sender}`
  const level = ['tebaknegara', 'siapakahaku', 'asahotak'].includes(cmd) ? 'medium' : 'easy'
  gameMap.set(key, { answer: entry[1], question: entry[0], level, start: Date.now() })
  return { key, question: entry[0], level }
}

const TRUTH_PROMPTS = [
  'Apa kebiasaan kecil yang ingin kamu ubah?',
  'Apa hal paling lucu yang terjadi minggu ini?',
  'Siapa orang yang paling sering membuatmu tersenyum?',
  'Apa cita-cita kamu waktu kecil?',
  'Suka warna apa dan kenapa?',
  'Makanan favorit kamu apa?',
  'Pernah bolos sekolah/kuliah? Alasannya apa?',
  'Hal paling konyol yg pernah kamu lakuin?',
  'Kalo jadi superhero mau punya kekuatan apa?',
  'Pernah jatuh cinta pada pandangan pertama?',
  'Lagu yg lagi kamu dengerin sekarang apa?',
  'Pernah nangis nonton film? Film apa?',
  'Kalo dikasih 100 juta mau buat apa?',
  'Sifat kamu yg paling buruk apa?',
  'Pernah punya julukan? Julukan apa?',
  'Hal yg paling kamu takutin apa?',
  'Pernah malu karena ortu sendiri?',
  'Kalo bisa ketemu 1 tokoh dunia mau ketemu siapa?',
  'Hobi kamu apa selain main hp?',
  'Pernah dikejar anjing?',
  'Mata pelajaran paling dibenci apa?',
  'Pernah dapet nilai 100?',
]
const DARE_PROMPTS = [
  'Kirim emoji yang paling menggambarkan mood kamu.',
  'Tulis satu kalimat pujian untuk anggota grup.',
  'Kirim voice note singkat: “Saya siap jadi versi terbaik.”',
  'Kirim 5 emoji random ke grup',
  'Spill wallpaper hp kamu sekarang',
  'VN nyanyi 10 detik lagu apa aja',
  'Ganti nama 24 jam jadi "Aku Bucin"',
  'Kirim foto terakhir di galeri kamu',
  'Tag 3 orang dan bilang "kamu keren"',
  'Ketik "aku ganteng/cantik" 10x di grup',
  'Spill chat terakhir di WA tanpa sensor nama',
  'Kirim meme paling lucu di hp kamu',
  'Panggil owner grup "sayang" 1x',
  'Ganti bio WA jadi "Lagi gabut" 1 jam',
  'Kirim foto pake filter anjing/kucing',
  'Sebut 3 makanan yg kamu suka sambil VN',
]

const FAMILY_100 = {
  question: 'Sebutkan buah yang biasa berwarna merah.',
  answers: ['apel', 'semangka', 'stroberi', 'ceri'],
}

function gameStats(jid) {
  const games = getUserData(jid).games
  return `🎮 Bermain: ${games.played} · Menang: ${games.wins} · Kalah: ${games.losses}`
}

function normalizeAnswer(value) {
  return String(value || '').toLowerCase().trim().replace(/[^\p{L}\p{N}\s]/gu, '')
}


function useCredit(jid) {
  if (isOwner(jid + '@s.whatsapp.net')) return true  // owner unlimited
  const u = getUserData(jid)
  if (u.credits <= 0) return false
  u.credits--
  scheduleSaveUsers()
  return true
}

function groupConfigText(cfg) {
  return [
    `🔗 Anti link · ${cfg.antilink ? 'ON' : 'OFF'}`,
    `🛡️ Anti spam · ${cfg.antispam === false ? 'OFF' : 'ON'}`,
    `👋 Welcome · ${cfg.welcomeOn === false ? 'OFF' : 'ON'}`,
    `🚪 Goodbye · ${cfg.leaveOn === false ? 'OFF' : 'ON'}`,
    `🎮 Game · ${cfg.game === false ? 'OFF' : 'ON'}`,
    `📥 Downloader · ${cfg.downloader === false ? 'OFF' : 'ON'}`,
    `🎨 Sticker · ${cfg.sticker === false ? 'OFF' : 'ON'}`,
  ].join('\n')
}

function getStatus(jid) {
  if (isOwner(jid)) return '👑 Owner'
  const u = getUserData(jid)
  if (u.credits >= 50)  return '💎 Elite'
  if (u.credits >= 20)  return '🥇 Pro'
  if (u.credits >= 5)   return '🌟 Regular'
  return '🆓 Basic'
}

const GAME_COMMANDS = new Set([
  'ttt', 'tictactoe', 'suit', 'family100', 'tebakangka', 'tebakkata',
  'tebakgambar', 'tebaklogo', 'tebaknegara', 'tebakemoji', 'tebakfilm',
  'tebakhero', 'tebakml', 'tebakhok', 'tebakbuah', 'tebakhewan',
  'tebakbendera', 'tebakkalimat', 'tebaklirik', 'susunkata', 'siapakahaku',
  'caklontong', 'hangman', 'asahotak', 'math', 'kuis', 'truth', 'dare',
  'wouldyourather', 'spin', 'coinflip', 'luck', 'slot', 'dice',
])

// ── HELPERS ───────────────────────────────────────────────────────────────────

const sleep        = ms => new Promise(r => setTimeout(r, ms))
const randomChoice = arr => arr[Math.floor(Math.random() * arr.length)]

// ═════════════════════════════════════════════════════════════
// 🏅 BADGE SYSTEM — FUNCTIONS
// ═════════════════════════════════════════════════════════════

const BADGE_DIR = join(DATA_DIR, 'badges')
const BADGE_FILE = join(DATA_DIR, 'badges.json')

let badgeData = {
  badges: {},
  shop: {},
  owned: {},
  active: {}
}

let badgeDataLoaded = false
let badgeDataLoading = null


function normalizeBadgeName(name = '') {
  return String(name)
    .trim()
    .toLowerCase()
    .replace(/[^\p{L}\p{N}\s_-]/gu, '')
    .replace(/\s+/g, '_')
    .slice(0, 40)
}


function displayBadgeName(name = '') {
  return String(name)
    .replace(/_/g, ' ')
    .trim()
}


async function ensureBadgeData() {
  if (badgeDataLoaded) return badgeData

  if (badgeDataLoading) {
    await badgeDataLoading
    return badgeData
  }

  badgeDataLoading = (async () => {
    try {
      await mkdir(BADGE_DIR, { recursive: true })

      if (existsSync(BADGE_FILE)) {
        const raw = JSON.parse(
          await readFile(BADGE_FILE, 'utf8')
        )

        if (raw && typeof raw === 'object') {
          badgeData = {
            badges: raw.badges || {},
            shop: raw.shop || {},
            owned: raw.owned || {},
            active: raw.active || {}
          }
        }
      }
    } catch (err) {
      console.error(
        '[BADGE LOAD]',
        err?.message || err
      )
    }

    badgeDataLoaded = true
  })()

  await badgeDataLoading

  return badgeData
}


async function saveBadgeData() {
  try {
    await mkdir(BADGE_DIR, { recursive: true })

    await writeFile(
      BADGE_FILE,
      JSON.stringify(badgeData, null, 2)
    )
  } catch (err) {
    console.error(
      '[BADGE SAVE]',
      err?.message || err
    )
  }
}


function badgeUserKey(jid) {
  return String(jid || '')
    .split('@')[0]
}


function getOwnedBadges(jid) {
  const key = badgeUserKey(jid)

  if (!Array.isArray(badgeData.owned[key])) {
    badgeData.owned[key] = []
  }

  return badgeData.owned[key]
}


function hasBadge(jid, badgeKey) {
  return getOwnedBadges(jid)
    .includes(badgeKey)
}


function getActiveBadge(jid) {

  const key =
    badgeUserKey(jid)

  let badgeKey =
    badgeData.active[key]

  if (!badgeKey) {
    return null
  }

  const normalized =
    normalizeBadgeName(badgeKey)

  // Cek langsung
  if (hasBadge(jid, badgeKey)) {
    return (
      badgeData.badges[badgeKey] ||
      badgeData.badges[normalized] ||
      null
    )
  }

  // Cari badge yang key-nya cocok
  // walaupun format penyimpanannya berbeda
  const owned =
    getOwnedBadges(jid)

  const repaired =
    owned.find(
      ownedKey =>
        normalizeBadgeName(ownedKey) === normalized
    )

  if (!repaired) {

    delete badgeData.active[key]

    return null
  }

  badgeKey =
    repaired

  badgeData.active[key] =
    repaired

  return (
    badgeData.badges[repaired] ||
    badgeData.badges[normalized] ||
    null
  )
}


function getBadgeFilePath(badgeKey) {
  return join(BADGE_DIR, `${badgeKey}.png`)  // isi sesuai logika kamu
}  // ← tutup dulu sebelum saveBadgeImage


async function saveBadgeImage(
  badgeKey,
  buffer
) {
  const outputPath =
    getBadgeFilePath(badgeKey)

  // Pastikan PNG transparan dan ukurannya wajar
  const png = await sharp(buffer)
    .rotate()
    .resize({
      width: 500,
      height: 250,
      fit: 'inside',
      withoutEnlargement: true
    })
    .png()
    .toBuffer()

  await writeFile(outputPath, png)

  return outputPath
}


async function getBadgeImage(badgeKey) {
  const file =
    getBadgeFilePath(badgeKey)

  if (!existsSync(file)) {
    return null
  }

  try {
    return await readFile(file)
  } catch {
    return null
  }
}


async function buyBadge(jid, badgeKey) {
  const badge =
    badgeData.badges[badgeKey]

  if (!badge) {
    return {
      ok: false,
      message: 'Badge tidak ditemukan.'
    }
  }

  if (!badgeData.shop[badgeKey]) {
    return {
      ok: false,
      message: 'Badge tersebut belum tersedia di shop.'
    }
  }

  if (hasBadge(jid, badgeKey)) {
    return {
      ok: false,
      message: 'Kamu sudah memiliki badge tersebut.'
    }
  }

  const price =
    Number(badgeData.shop[badgeKey].price)

  const user =
    getUserData(jid)

  if (!isOwner(jid) && user.coins < price) {
    return {
      ok: false,
      message:
        `Koin kamu tidak cukup.\n\n` +
        `💰 Koin: ${user.coins}\n` +
        `🏷️ Harga: ${price}\n` +
        `❌ Kurang: ${price - user.coins}`
    }
  }

  if (!isOwner(jid)) {
    user.coins -= price
    scheduleSaveUsers()
  }

  const owned =
    getOwnedBadges(jid)

  owned.push(badgeKey)

  await saveBadgeData()

  return {
    ok: true,
    badge,
    price,
    total: isOwner(jid)
      ? Infinity
      : user.coins
  }
}

// ── PROFILE PP SYSTEM ──────────────────────────────────────

const PROFILE_PP_DIR = join(DATA_DIR, 'profile-pp')
const DEFAULT_PP_FILE = join(PROFILE_PP_DIR, 'pp-wa-old.png')

function profilePpKey(jid) {
  return normalizeNum(jid) || String(jid || 'unknown').replace(/[^a-zA-Z0-9_-]/g, '_')
}

function profilePpFile(jid) {
  const key = profilePpKey(jid)
  return join(PROFILE_PP_DIR, `${key}.png`)
}

async function ensureDefaultProfilePp() {
  if (existsSync(DEFAULT_PP_FILE)) {
    return DEFAULT_PP_FILE
  }

  await mkdir(PROFILE_PP_DIR, { recursive: true })

  const svg = `
  <svg width="512" height="512"
       xmlns="http://www.w3.org/2000/svg">

    <circle cx="256" cy="256" r="256" fill="#25D366"/>

    <circle cx="256" cy="256" r="184"
            fill="#ffffff"/>

    <path fill="#25D366"
      d="M164 151c-11 0-21 7-25 18l-20 58c-4 12-2 25 5 35
         37 55 84 102 139 139 10 7 23 9 35 5l58-20c11-4 18-14 18-25
         0-10-5-19-14-24l-43-25c-9-5-20-5-29 1l-27 18
         c-24-14-45-35-59-59l18-27c6-9 6-20 1-29l-25-43
         c-5-9-14-14-24-14z"/>
  </svg>`

  await sharp(Buffer.from(svg))
    .png()
    .toFile(DEFAULT_PP_FILE)

  return DEFAULT_PP_FILE
}

async function getCustomProfilePp(jid) {
  const file = profilePpFile(jid)

  if (!existsSync(file)) {
    return null
  }

  try {
    return await readFile(file)
  } catch {
    return null
  }
}

async function saveCustomProfilePp(jid, buffer) {
  await mkdir(PROFILE_PP_DIR, { recursive: true })

  const output = profilePpFile(jid)

  // PP PROFIL SELALU 1:1
  const png = await sharp(buffer)
    .rotate()
    .resize(700, 700, {
      fit: 'cover',
      position: 'centre'
    })
    .png()
    .toBuffer()

  await writeFile(output, png)

  return output
}

async function deleteCustomProfilePp(jid) {
  try {
    await unlink(profilePpFile(jid))
  } catch {}
}

async function getProfileImageBuffer(sock, jid) {

  // 1. Custom PP dari .setppprofil
  const custom = await getCustomProfilePp(jid)

  if (custom) {
    return custom
  }

  // 2. PP WhatsApp asli
  try {
    return await fetchPP(sock, jid)
  } catch {}

  // 3. Tidak punya PP / PP private
  try {
    return await readFile(
      await ensureDefaultProfilePp()
    )
  } catch {
    return null
  }
}

async function getImageBufferFromMessage(msg) {

  const imageMessage =
    msg?.message?.imageMessage

  const quotedImage =
    msg?.message
      ?.extendedTextMessage
      ?.contextInfo
      ?.quotedMessage
      ?.imageMessage

  const mediaMsg =
    imageMessage || quotedImage

  if (!mediaMsg) {
    return null
  }

  const stream =
    await downloadContentFromMessage(
      mediaMsg,
      'image'
    )

  const chunks = []

  for await (const chunk of stream) {
    chunks.push(chunk)
  }

  const buffer =
    Buffer.concat(chunks)

  return buffer.length
    ? buffer
    : null
}

async function createProfileCard({
  profileBuffer,
  badgeBuffer,
  name,
  number,
  level,
  xp,
  coins,
  credits,
  games,
  status
}) {

  const width = 1000
  const height = 1200

  const safeName =
    String(name || 'User')
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .slice(0, 24)

  const safeNumber =
    String(number || '-')
      .replace(/&/g, '&amp;')
      .slice(0, 24)

  const safeStatus =
    String(status || 'Member')
      .replace(/&/g, '&amp;')
      .slice(0, 30)

  const profileSize = 250

  let baseSvg = `
  <svg width="${width}" height="${height}"
       xmlns="http://www.w3.org/2000/svg">

    <defs>
      <linearGradient id="bg"
        x1="0" y1="0" x2="1" y2="1">
        <stop offset="0%" stop-color="#111827"/>
        <stop offset="100%" stop-color="#030712"/>
      </linearGradient>

      <linearGradient id="line"
        x1="0" y1="0" x2="1" y2="0">
        <stop offset="0%" stop-opacity="0"/>
        <stop offset="50%" stop-opacity="0.8"/>
        <stop offset="100%" stop-opacity="0"/>
      </linearGradient>
    </defs>

    <rect
      width="${width}"
      height="${height}"
      rx="45"
      fill="url(#bg)"
    />

    <rect
      x="30"
      y="30"
      width="${width - 60}"
      height="${height - 60}"
      rx="35"
      fill="none"
      stroke="#ffffff"
      stroke-opacity="0.12"
      stroke-width="3"
    />

    <text
      x="500"
      y="80"
      text-anchor="middle"
      font-size="32"
      font-family="Arial"
      font-weight="700"
      fill="white">
      FERZEN-MD
    </text>

    <line
      x1="100"
      y1="105"
      x2="900"
      y2="105"
      stroke="url(#line)"
      stroke-width="2"
    />

    <text
      x="390"
      y="190"
      font-size="42"
      font-family="Arial"
      font-weight="700"
      fill="white">
      ${safeName}
    </text>

    <text
      x="390"
      y="235"
      font-size="22"
      font-family="Arial"
      fill="#9ca3af">
      +${safeNumber}
    </text>

    <text
      x="390"
      y="285"
      font-size="22"
      font-family="Arial"
      fill="#d1d5db">
      ${safeStatus}
    </text>

    <text
      x="100"
      y="400"
      font-size="26"
      font-family="Arial"
      font-weight="700"
      fill="white">
      PROFILE
    </text>

    <line
      x1="100"
      y1="425"
      x2="900"
      y2="425"
      stroke="#ffffff"
      stroke-opacity="0.12"
    />

    <text x="100" y="485"
      font-size="25"
      font-family="Arial"
      fill="#d1d5db">
      LEVEL
    </text>

    <text x="900" y="485"
      text-anchor="end"
      font-size="28"
      font-family="Arial"
      font-weight="700"
      fill="white">
      ${level}
    </text>

    <text x="100" y="545"
      font-size="25"
      font-family="Arial"
      fill="#d1d5db">
      EXP
    </text>

    <text x="900" y="545"
      text-anchor="end"
      font-size="28"
      font-family="Arial"
      font-weight="700"
      fill="white">
      ${xp}
    </text>

    <text x="100" y="605"
      font-size="25"
      font-family="Arial"
      fill="#d1d5db">
      COIN
    </text>

    <text x="900" y="605"
      text-anchor="end"
      font-size="28"
      font-family="Arial"
      font-weight="700"
      fill="white">
      ${coins}
    </text>

    <text x="100" y="665"
      font-size="25"
      font-family="Arial"
      fill="#d1d5db">
      CREDIT
    </text>

    <text x="900" y="665"
      text-anchor="end"
      font-size="28"
      font-family="Arial"
      font-weight="700"
      fill="white">
      ${credits}
    </text>

    <text x="100" y="725"
      font-size="25"
      font-family="Arial"
      fill="#d1d5db">
      GAME
    </text>

    <text x="900" y="725"
      text-anchor="end"
      font-size="28"
      font-family="Arial"
      font-weight="700"
      fill="white">
      ${games}
    </text>

    <text
      x="500"
      y="1120"
      text-anchor="middle"
      font-size="20"
      font-family="Arial"
      fill="#6b7280">
      FERZEN-MD LITE
    </text>

  </svg>
  `
let image = sharp(Buffer.from(baseSvg))

// ── PP USER ──────────────────────────────────────────────
// PP SELALU 1:1 + ROUNDED

if (profileBuffer) {

  const avatar =
    await sharp(profileBuffer)
      .rotate()
      .resize(
        profileSize,
        profileSize,
        {
          fit: 'cover',
          position: 'centre'
        }
      )
      .png()
      .toBuffer()

  const maskSvg = `
    <svg
      width="${profileSize}"
      height="${profileSize}"
      xmlns="http://www.w3.org/2000/svg">

      <rect
        width="${profileSize}"
        height="${profileSize}"
        rx="${profileRadius}"
        ry="${profileRadius}"
        fill="white"/>

    </svg>
  `

  const mask =
    await sharp(
      Buffer.from(maskSvg)
    )
      .png()
      .toBuffer()

  const roundedAvatar =
    await sharp(avatar)
      .composite([
        {
          input: mask,
          blend: 'dest-in'
        }
      ])
      .png()
      .toBuffer()

  image =
    image.composite([
      {
        input: roundedAvatar,
        left: profileLeft,
        top: profileTop
      }
    ])
}

// ── BADGE / LOGO / TEKS PNG ──────────────────────────────
// Rasio mengikuti PNG asli.
// 1:1 tetap 1:1.
// Persegi panjang tetap persegi panjang.
// Tidak dipaksa menjadi kotak.

if (badgeBuffer) {

  const badge =
    await sharp(badgeBuffer)
      .rotate()
      .resize({
        width: 300,
        height: 130,
        fit: 'inside',
        withoutEnlargement: false
      })
      .png()
      .toBuffer()

  image =
    image.composite([
      {
        input: badge,

        // posisi kanan seperti area merah/hijau
        left: 620,
        top: 145
      }
    ])
}

  return await image
    .png()
    .toBuffer()
}

async function askAI(prompt) {
  try {
    const apiKey = process.env.GEMINI_API_KEY

    if (!apiKey) {
      return {
        error: 'GEMINI_API_KEY belum dipasang di Replit Secrets.'
      }
    }

    if (!prompt?.trim()) {
      return {
        error: 'Masukkan pertanyaan.\nContoh: .ai jelaskan apa itu JavaScript'
      }
    }

    const ai = new GoogleGenAI({
      apiKey
    })

    const response = await ai.models.generateContent({
      model: 'gemini-3-flash-preview',
      contents: prompt.trim()
    })

    const text = response?.text

    if (!text) {
      return {
        error: 'AI tidak memberikan jawaban.'
      }
    }

    return {
      text: text.trim()
    }

  } catch (err) {
    console.error('[AI ERROR]', err)

    return {
      error: `AI gagal: ${err?.message || 'Unknown error'}`
    }
  }
}

async function promptInput(q) {
  const rl = readline.createInterface({ input: process.stdin, output: process.stdout, terminal: false })
  return new Promise(r => { process.stdout.write(q); rl.once('line', a => { rl.close(); r(a.trim()) }) })
}

function getMsgText(msg) {
  const c = msg.message
  if (!c) return ''

  const text =
    c.conversation ||
    c.extendedTextMessage?.text ||
    c.imageMessage?.caption ||
    c.videoMessage?.caption

  if (text) return text.trim()

  const buttonId =
    c.buttonsResponseMessage?.selectedButtonId ||
    c.templateButtonReplyMessage?.selectedId

  if (buttonId) return buttonId.trim()

const listId =
  c.listResponseMessage?.singleSelectReply?.selectedRowId

if (listId) return listId.trim()

  const nativeFlow =
    c.interactiveResponseMessage?.nativeFlowResponseMessage

  if (nativeFlow?.paramsJson) {
    try {
      const params = JSON.parse(nativeFlow.paramsJson)

      return String(
        params.id ||
        params.button_id ||
        params.buttonId ||
        ''
      ).trim()
    } catch {}
  }

  return ''
}

// WhatsApp can address the same account with a phone-number JID or a LID.
// Prefer the phone-number identity when Baileys provides it so owner checks
// and user records do not accidentally use the opaque LID as their key.
function getSender(msg) {
  const key = msg.key || {}
  return key.participantPn
    || key.senderPn
    || key.participantAlt
    || key.participant
    || key.remoteJidAlt
    || key.remoteJid
    || ''
}
function getSenderIds(msg) {
  const key = msg.key || {}
  return [
    key.participantPn,
    key.senderPn,
    key.participantAlt,
    key.participant,
    key.remoteJidAlt,
    key.remoteJid,
  ].flatMap(jidCandidates)
}
function isGroup(msg)    { return msg.key.remoteJid?.endsWith('@g.us') || false }
function normalizeNum(s) { return String(s).replace(/[^0-9]/g, '') }

function jidCandidates(value) {
  if (!value) return []
  const raw = String(value)
  const candidates = [raw]
  try { candidates.push(jidNormalizedUser(raw)) } catch {}
  return [...new Set(candidates.filter(Boolean))]
}

function identitiesMatch(left, right) {
  const leftCandidates = jidCandidates(left)
  const rightCandidates = jidCandidates(right)
  for (const a of leftCandidates) {
    for (const b of rightCandidates) {
      if (a === b) return true
      const aBare = a.split('@')[0].split(':')[0]
      const bBare = b.split('@')[0].split(':')[0]
      // Never compare the numeric part of a LID with a phone number. They
      // are unrelated identifiers even though both contain digits.
      if (!a.endsWith('@lid') && !b.endsWith('@lid') && aBare && aBare === bBare) return true
    }
  }
  return false
}

function participantCandidates(participant) {
  if (!participant) return []
  if (typeof participant === 'string') return jidCandidates(participant)
  return [
    participant.id,
    participant.jid,
    participant.phoneNumber,
    participant.pn,
    participant.lid,
    participant.idAlt,
    participant.participantPn,
  ].flatMap(jidCandidates)
}

function isAdminParticipant(participant) {
  return participant?.admin === 'admin'
    || participant?.admin === 'superadmin'
    || participant?.isAdmin === true
    || participant?.isSuperAdmin === true
}

const UPSIDE_DOWN_CHARS = {
  a:'ɐ', b:'q', c:'ɔ', d:'p', e:'ǝ', f:'ɟ', g:'ɓ', h:'ɥ', i:'ᴉ', j:'ɾ',
  k:'ʞ', l:'ן', m:'ɯ', n:'u', o:'o', p:'d', q:'b', r:'ɹ', s:'s', t:'ʇ',
  u:'n', v:'ʌ', w:'ʍ', x:'x', y:'ʎ', z:'z',
  A:'∀', B:'𐐒', C:'Ɔ', D:'◖', E:'Ǝ', F:'Ⅎ', G:'פ', H:'H', I:'I', J:'ſ',
  K:'ʞ', L:'˥', M:'W', N:'N', O:'O', P:'Ԁ', Q:'Ό', R:'ᴚ', S:'S', T:'┴',
  U:'∩', V:'Λ', W:'M', X:'X', Y:'⅄', Z:'Z',
  '0':'0', '1':'Ɩ', '2':'ᄅ', '3':'Ɛ', '4':'ㄣ', '5':'ဌ', '6':'9',
  '7':'ㄥ', '8':'8', '9':'6', '?':'¿', '!':'¡', '.':'˙', ',':"'",
  "'":',', '(':')', ')':'(', '[':']', ']':'[',
}

function flipText(value) {
  return [...String(value)].reverse().map(char => UPSIDE_DOWN_CHARS[char] || char).join('')
}

function isOwner(sender) {
  const senders = Array.isArray(sender) ? sender : [sender]
  return senders.some(candidate =>
    ownerList.some(owner => identitiesMatch(candidate, owner))
  )
}

function checkCooldown(key) {
  const last = cooldownMap.get(key) || 0
  const now  = Date.now()
  if (now - last < config.cooldown) return Math.ceil((config.cooldown - (now - last)) / 1000)
  cooldownMap.set(key, now)
  return 0
}

function checkSpam(jid, text) {
  const now   = Date.now()
  const e     = spamMap.get(jid) || { lastMsg: '', count: 0, lastTime: 0, warned: false }
  if (text === e.lastMsg && now - e.lastTime < 5000) e.count++
  else { e.count = 1; e.warned = false }
  e.lastMsg = text; e.lastTime = now
  spamMap.set(jid, e)
  return e.count >= config.spamThreshold
}

async function isBotAdmin(sock, groupJid) {
  try {
    const meta  = await sock.groupMetadata(groupJid)
    const botIds = [
      sock.user?.id,
      sock.user?.jid,
      sock.user?.lid,
      sock.user?.phoneNumber,
      sock.user?.pn,
    ].flatMap(jidCandidates)
    const botNumber = sock.user?.id?.split('@')[0]?.split(':')[0]
    if (botNumber) botIds.push(`${botNumber}@s.whatsapp.net`)
    return meta.participants.some(p =>
      isAdminParticipant(p) && participantCandidates(p).some(id =>
        botIds.some(botId => identitiesMatch(id, botId))
      )
    )
  } catch { return false }
}

async function isSenderAdmin(sock, groupJid, sender) {
  try {
    const meta = await sock.groupMetadata(groupJid)
    const senderIds = Array.isArray(sender) ? sender.flatMap(jidCandidates) : jidCandidates(sender)
    return meta.participants.some(p =>
      isAdminParticipant(p) && participantCandidates(p).some(id =>
        senderIds.some(senderId => identitiesMatch(id, senderId))
      )
    )
  } catch { return false }
}

function formatUptime() {
  const up = process.uptime()
  return `${Math.floor(up/3600)}j ${Math.floor((up%3600)/60)}m ${Math.floor(up%60)}dtk`
}

function getJakartaTime() {
  return new Date().toLocaleString('id-ID', {
    timeZone: 'Asia/Jakarta', day: '2-digit', month: 'short',
    year: 'numeric', hour: '2-digit', minute: '2-digit',
  })
}

async function fetchPP(sock, jid) {
  const url = await sock.profilePictureUrl(jid, 'image')
  const res = await fetch(url)
  return Buffer.from(await res.arrayBuffer())
}

function getPhoneJid(value) {
  if (!value) return ''

  const raw = String(value)

  // Sudah phone JID
  if (raw.endsWith('@s.whatsapp.net')) {
    return raw
  }

  // LID bukan nomor telepon
  if (raw.endsWith('@lid')) {
    return ''
  }

  // Kalau berupa nomor biasa
  const num = raw.replace(/[^0-9]/g, '')
  return num ? `${num}@s.whatsapp.net` : ''
}

function getDisplayNumber(value) {
  const jid = getPhoneJid(value)

  if (!jid) return ''

  return `+${jid.split('@')[0].replace(/[^0-9]/g, '')}`
}

function findParticipantPhoneJid(meta, value) {
  if (!meta?.participants || !value) return ''

  const candidates = jidCandidates(value)

  const participant = meta.participants.find(p =>
    participantCandidates(p).some(id =>
      candidates.some(candidate =>
        identitiesMatch(id, candidate)
      )
    )
  )

  if (!participant) return ''

  const possible = [
    participant.phoneNumber,
    participant.pn,
    participant.id,
    participant.jid,
    participant.idAlt,
    participant.participantPn
  ]

  for (const candidate of possible) {
    const phoneJid = getPhoneJid(candidate)

    if (phoneJid) {
      return phoneJid
    }
  }

  return ''
}


// ═══════════════════════════════════════════════════════════
// RESOLVE USER → NOMOR WA ASLI
// LID tidak boleh menjadi key database economy
// ═══════════════════════════════════════════════════════════

async function resolveUserJid(sock, value, groupJid = '') {
  if (!value) return ''

  const raw = String(value)

  // Sudah nomor WA asli
  if (raw.endsWith('@s.whatsapp.net')) {
    return raw
  }

  // Nomor biasa
  if (!raw.endsWith('@lid')) {
    const phone = getPhoneJid(raw)

    if (phone) {
      return phone
    }
  }

  // LID → cari nomor WA dari participant grup
  if (
    raw.endsWith('@lid') &&
    groupJid?.endsWith('@g.us')
  ) {
    try {
      const meta =
        await sock.groupMetadata(groupJid)

      const phone =
        findParticipantPhoneJid(
          meta,
          raw
        )

      if (phone) {
        return phone
      }

    } catch (err) {
      console.error(
        '[RESOLVE USER ERROR]',
        err?.message || err
      )
    }
  }

  return ''
}

async function searchYoutube(query) {
  try {
    if (!query?.trim()) {
      return { error: 'Masukkan judul video.' }
    }

    console.log('[YT SEARCH] Mencari:', query)

    const result = await yts(query.trim())

    const video = result?.videos?.[0]

    if (!video) {
      return { error: 'Video tidak ditemukan.' }
    }

    console.log('[YT SEARCH] Ditemukan:', video.title)
    console.log('[YT SEARCH] URL:', video.url)

    return {
      url: video.url,
      title: video.title || 'YouTube Video',
      channel: video.author?.name || '-',
      thumbnail: video.thumbnail || ''
    }

  } catch (err) {
    console.error('[YT SEARCH ERROR]', err)

    return {
      error: `Gagal mencari YouTube: ${err?.message || 'Unknown error'}`
    }
  }
}

// ── EXTRA HELPERS ───────────────────────────────────────────────────

function getMentionedUser(msg) {
  const mentioned =
    msg?.message?.extendedTextMessage?.contextInfo?.mentionedJid ||
    msg?.message?.contextInfo?.mentionedJid ||
    msg?.mentionedJid ||
    []

  return mentioned[0] || ''
}

function getTargetNumber(text = '') {
  const match = String(text).match(/\d{8,15}/)
  return match ? `${match[0]}@s.whatsapp.net` : ''
}

function getTargetJid(msg, text = '') {
  return getMentionedUser(msg) || getTargetNumber(text)
}

function formatJidNumber(jid = '') {
  const raw = String(jid || '').trim()

  // Jangan tampilkan LID sebagai nomor HP
  if (!raw || raw.endsWith('@lid')) return ''

  // Phone-number JID
  if (raw.endsWith('@s.whatsapp.net')) {
    const num = raw
      .split('@')[0]
      .split(':')[0]
      .replace(/[^0-9]/g, '')

    return num ? `+${num}` : ''
  }

  // Nomor polos dari database
  if (/^\+?\d{8,15}$/.test(raw)) {
    const num = raw.replace(/[^0-9]/g, '')
    return num ? `+${num}` : ''
  }

  return ''
}

function trackCommand(command) {
  if (!command) return

  const key = String(command).toLowerCase()

  commandStats.set(
    key,
    (commandStats.get(key) || 0) + 1
  )
}

function getInviteCode(link = '') {
  const match = String(link).match(
    /chat\.whatsapp\.com\/([A-Za-z0-9_-]+)/
  )

  return match ? match[1] : ''
}

function getUserJids() {
  const result = new Set()

  for (const key of userDB.keys()) {
    const raw = String(key || '').trim()

    if (!raw) continue

    // Jangan masukkan LID
    if (raw.endsWith('@lid')) continue

    // Phone-number JID
    if (raw.endsWith('@s.whatsapp.net')) {
      const num = raw
        .split('@')[0]
        .split(':')[0]
        .replace(/[^0-9]/g, '')

      if (num) {
        result.add(`${num}@s.whatsapp.net`)
      }

      continue
    }

    // Nomor polos
    if (/^\+?\d{8,15}$/.test(raw)) {
      const num = raw.replace(/[^0-9]/g, '')

      if (num) {
        result.add(`${num}@s.whatsapp.net`)
      }
    }
  }

  return [...result]
}

function getCommandStatsText() {
  if (!commandStats.size) {
    return '📊 Belum ada command yang tercatat.'
  }

  const sorted = [...commandStats.entries()]
    .sort((a, b) => b[1] - a[1])
    .slice(0, 20)

  return sorted
    .map(([cmd, count], i) =>
      `${i + 1}. ${config.prefix}${cmd} — ${count}x`
    )
    .join('\n')
}


// ── STICKER ───────────────────────────────────────────────────────────────────

async function imageToSticker(buf) {
  return sharp(buf)
    .resize(512, 512, { fit: 'contain', background: { r:0, g:0, b:0, alpha:0 } })
    .webp({ quality: 80 })
    .toBuffer()
}

async function videoToSticker(buf) {
  const tmp = join(tmpdir(), `stk_${Date.now()}`)
  const inp = `${tmp}.mp4`, out = `${tmp}.webp`
  await writeFile(inp, buf)
  await execAsync(`ffmpeg -i "${inp}" -vf "scale=512:512:force_original_aspect_ratio=decrease,pad=512:512:(ow-iw)/2:(oh-ih)/2:color=0x00000000,fps=15" -vcodec webp -loop 0 -compression_level 6 -quality 70 -an -t 6 "${out}" -y`)
  const result = await readFile(out)
  await Promise.all([unlink(inp).catch(()=>{}), unlink(out).catch(()=>{})])
  return result
}

async function generateBrat(text) {
  const { bratGen } = await import('brat-canvas')

  const png = await bratGen(text, {
    theme: 'brat',
    W: 512,
    H: 512,

    C_BG: '#ffffff',
    C_BOX: '#ffffff',
    C_TEXT: '#000000',

    FONT_WEIGHT: 700,

    FS_MIN: 35,
    FS_MAX: 180,

    BLUR: 1
  })

  if (!png || !png.length) {
    throw new Error('bratGen menghasilkan gambar kosong')
  }

  // PNG Brat → WebP untuk sticker WhatsApp
  const sticker = await sharp(png)
    .ensureAlpha()
    .webp({
      quality: 90,
      effort: 4
    })
    .toBuffer()

  if (!sticker.length) {
    throw new Error('Konversi WebP menghasilkan buffer kosong')
  }

  return sticker
}
async function downloadMedia(msg) {
  const content  = msg.message
  const type     = getContentType(content)
  const mediaMsg = content[type]
  if (!mediaMsg) return null
  const stream = await downloadContentFromMessage(mediaMsg, type.replace('Message', ''))
  const chunks = []
  for await (const c of stream) chunks.push(c)
  return { buffer: Buffer.concat(chunks), mime: mediaMsg.mimetype || 'application/octet-stream' }
}

// ── DOWNLOADER ────────────────────────────────────────────────────────────────

async function downloadYoutube(url) {
  let inputPath = ''
  let outputPath = ''

  try {
    if (!url || !url.includes('youtu')) {
      return { error: 'URL YouTube tidak valid!' }
    }

    console.log('[YT] Mengambil audio:', url)

    // Ambil data download dari API
    const api =
      `https://ndikz-api.vercel.app/download/ytmp3?url=${encodeURIComponent(url)}`

    const apiRes = await fetch(api)

    if (!apiRes.ok) {
      return { error: 'API YouTube gagal merespons.' }
    }

    const data = await apiRes.json()

    if (!data?.status || !data?.download) {
      return {
        error: data?.message || 'Gagal mendapatkan audio dari YouTube.'
      }
    }

    const title =
      String(data.title || 'YouTube Audio')
        .replace(/[\\/:*?"<>|]/g, '')
        .slice(0, 100)

    console.log('[YT] Judul:', title)
    console.log('[YT] Download URL didapat')

    // Folder temporary
    const tempDir = join(tmpdir(), 'ferzen-yt')

    if (!existsSync(tempDir)) {
      await mkdir(tempDir, { recursive: true })
    }

    const id = `${Date.now()}-${randomInt(100000, 999999)}`

    inputPath = join(tempDir, `yt-${id}.input`)
    outputPath = join(tempDir, `yt-${id}.mp3`)

    // Download file dari API
    const fileRes = await fetch(data.download)

    if (!fileRes.ok) {
      return { error: 'Gagal mengambil file audio dari server.' }
    }

    const arrayBuffer = await fileRes.arrayBuffer()
    const inputBuffer = Buffer.from(arrayBuffer)

    if (!inputBuffer.length) {
      return { error: 'File audio kosong.' }
    }

    console.log(
      '[YT] File diterima:',
      (inputBuffer.length / 1024 / 1024).toFixed(2),
      'MB'
    )

    await writeFile(inputPath, inputBuffer)

    // Encode ulang supaya hasil benar-benar MP3 playable
    console.log('[YT] Encoding MP3 dengan FFmpeg...')

    await execAsync(
      `ffmpeg -y -i "${inputPath}" -vn -c:a libmp3lame -b:a 128k -ar 44100 -ac 2 "${outputPath}"`,
      {
        maxBuffer: 10 * 1024 * 1024
      }
    )

    const buffer = await readFile(outputPath)

    if (!buffer.length) {
      return { error: 'Hasil MP3 kosong.' }
    }

    console.log(
      '[YT] MP3 selesai:',
      (buffer.length / 1024 / 1024).toFixed(2),
      'MB'
    )

    return {
      buffer,
      title,
      mime: 'audio/mpeg'
    }

  } catch (err) {
    console.error('[YT ERROR]', err)

    return {
      error: `Downloader YouTube gagal: ${err?.message || 'Unknown error'}`
    }

  } finally {
    // Bersihkan file temporary
    try {
      if (inputPath) await unlink(inputPath)
    } catch {}

    try {
      if (outputPath) await unlink(outputPath)
    } catch {}
  }
}

async function downloadTiktok(url) {
  const res  = await fetch('https://www.tikwm.com/api/', {
    method: 'POST',
    headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
    body: `url=${encodeURIComponent(url)}&hd=1`,
  })
  const json    = await res.json()
  if (json.code !== 0) return { error: 'Gagal mengambil video TikTok. Coba lagi.' }
  const videoUrl = json.data?.hdplay || json.data?.play
  if (!videoUrl) return { error: 'URL video tidak ditemukan.' }
  const vr  = await fetch(videoUrl)
  const buf = Buffer.from(await vr.arrayBuffer())
  return { buffer: buf, title: json.data?.title || 'tiktok_video', mime: 'video/mp4' }
}

// ── GAME ─────────────────────────────────────────────────────────────────────

// ═════════════════════════════════════════════════════════════
// 🎮 EXTRA GAMES PACK — FERZEN-MD LITE
// Tidak mengubah sistem database/economy.
// Menggunakan gameMap + addCoins + recordGame.
// ═════════════════════════════════════════════════════════════

// ── 1. DUEL NUMBER ──────────────────────────────────────────

function gameDuelStart(player1, player2, name1 = 'Player 1', name2 = 'Player 2') {
  const n1 = randomInt(1, 100)
  const n2 = randomInt(1, 100)

  return {
    type: 'duel',
    player1,
    player2,
    name1,
    name2,
    n1,
    n2,
    start: Date.now()
  }
}


// ── 2. BATTLE ───────────────────────────────────────────────

function gameBattleStart(player1, player2, name1 = 'Player 1', name2 = 'Player 2') {
  return {
    type: 'battle',
    player1,
    player2,
    name1,
    name2,

    hp1: 100,
    hp2: 100,

    turn: player1,

    start: Date.now()
  }
}

function gameBattleAttack() {
  return randomInt(10, 31)
}

function gameBattleDefense() {
  return randomInt(5, 16)
}


// ── 3. QUICK MATH ───────────────────────────────────────────

function gameQuickMath() {
  const a = randomInt(5, 30)
  const b = randomInt(2, 20)

  const operations = [
    {
      symbol: '+',
      answer: a + b
    },
    {
      symbol: '-',
      answer: a - b
    },
    {
      symbol: '×',
      answer: a * b
    }
  ]

  const op = randomChoice(operations)

  return {
    question: `${a} ${op.symbol} ${b} = ?`,
    answer: op.answer
  }
}


// ── 4. BOMB ─────────────────────────────────────────────────

function gameBombStart() {
  const boxes = Array.from({ length: 9 }, (_, i) => i + 1)
  const bomb = randomChoice(boxes)

  return {
    boxes,
    bomb,
    start: Date.now()
  }
}


// ── 5. HIGH LOW ─────────────────────────────────────────────

function gameHighLowStart() {
  const current = randomInt(1, 13)

  return {
    current,
    start: Date.now()
  }
}


// ── 6. COIN DUEL ────────────────────────────────────────────

function gameCoinFlip() {
  return randomChoice(['kepala', 'ekor'])
}


// ── 7. JACKPOT ──────────────────────────────────────────────

function gameJackpot() {
  const symbols = [
    '🍒',
    '🍋',
    '🍊',
    '🍇',
    '⭐',
    '💎'
  ]

  const result = [
    randomChoice(symbols),
    randomChoice(symbols),
    randomChoice(symbols)
  ]

  const same = result[0] === result[1] &&
               result[1] === result[2]

  const pair = result[0] === result[1] ||
               result[1] === result[2] ||
               result[0] === result[2]

  return {
    result,
    jackpot: same,
    pair
  }
}


// ── 8. MYSTERY CARD ─────────────────────────────────────────

function gameMysteryCard() {
  const cards = [
    {
      name: 'Kartu Emas',
      reward: 10
    },
    {
      name: 'Kartu Berlian',
      reward: 15
    },
    {
      name: 'Kartu Perak',
      reward: 7
    },
    {
      name: 'Kartu Misterius',
      reward: 20
    },
    {
      name: 'Kartu Biasa',
      reward: 3
    }
  ]

  return randomChoice(cards)
}


// ── 9. LUCKY NUMBER ─────────────────────────────────────────

function gameLuckyNumber() {
  return randomInt(1, 20)
}


// ── 10. WORD SCRAMBLE ───────────────────────────────────────

function gameWordScramble() {
  const words = [
    'ferzen',
    'whatsapp',
    'javascript',
    'komputer',
    'internet',
    'programmer',
    'sekolah',
    'gaming',
    'android',
    'telegram'
  ]

  const answer = randomChoice(words)

  const shuffled = answer
    .split('')
    .sort(() => Math.random() - 0.5)
    .join('')

  return {
    answer,
    shuffled
  }
}

function mainSlot() {
  const sym = ['🍒', '🍋', '🍊', '🍇', '⭐', '💎', '🔔', '🍀']
  const s   = [randomChoice(sym), randomChoice(sym), randomChoice(sym)]
  return { display: s.join(' '), win: s[0]===s[1]&&s[1]===s[2], two: s[0]===s[1]||s[1]===s[2]||s[0]===s[2] }
}

function mainSuit(p) {
  const bot  = randomChoice(['batu','gunting','kertas'])
  const map  = { batu:'gunting', gunting:'kertas', kertas:'batu' }
  return { bot, hasil: p===bot ? 'seri' : map[p]===bot ? 'menang' : 'kalah' }
}

// ── CALCULATOR ────────────────────────────────────────────────────────────────

function safeCalc(expr) {
  // Hanya izinkan karakter angka dan operator matematika dasar
  if (!/^[\d\s+\-*/().%^]+$/.test(expr)) return null
  try {
    // Ganti ^ dengan ** untuk power
    const clean = expr.replace(/\^/g, '**')
    // eslint-disable-next-line no-new-func
    const result = Function(`"use strict"; return (${clean})`)()
    if (!isFinite(result)) return null
    return Math.round(result * 1e10) / 1e10  // bulatkan floating point noise
  } catch { return null }
}

// ── MENU ─────────────────────────────────────────────────────────────────────

function getMenuText({ sender = '', pushName = '' } = {}) {
  const p = config.prefix
  const ram = (process.memoryUsage().rss / 1024 / 1024).toFixed(1)
  const ownerNums = ownerList.map(o => `+${o}`).join(', ')
  const ownerName = config.ownerName || 'Owner'
  const u = sender ? getUserData(sender) : null
  const name = u?.nick || pushName || sender.split('@')[0] || 'User'

  return `╭─ ✦ *FERZEN-MD LITE* ✦
│ 🤖 WhatsApp Bot v${config.version}
│ ⚡ Ringan • Cepat • Stabil
╰──────────────

┌─ 📡 *STATUS*
│ 👤 User › ${name}
│ 👑 Status › ${sender && isOwner(sender) ? 'Owner' : 'Basic'}
│ ⚙️ Prefix › \`${p}\`
│ ⏱️ Uptime › ${formatUptime()}
│ 💾 RAM › ${ram} MB
│ 🟢 Ping › Online
│ 🕐 Waktu › ${getJakartaTime()}
│ 👑 Owner › ${ownerName}
│ 👥 Users › ${userDB.size}
│ 🌐 Groups › ${knownGroups.size}
└──────────────

┌─ 📜 *INFO*
│ • \`${p}owner\`
│ • \`${p}ownerinfo\`
│ • \`${p}rulesbot\`
│ • \`${p}today\`
│ • \`${p}time\`
│ • \`${p}ping\`
│ • \`${p}speed\`
│ • \`${p}runtime\`
│ • \`${p}donasi\`
│ • \`${p}feedback\`
└──────────────

┌─ 👤 *PROFIL & EKONOMI*
│ • \`${p}profil\`
│ • \`${p}setppprofil\`
│ • \`${p}defaultppprofil\`
│ • \`${p}setnick\`
│ • \`${p}kredit\`
│ • \`${p}daily\`
│ • \`${p}leaderboard\`
│ • \`${p}tukar\`
│ • \`${p}afk\`
│ • \`${p}avatar\`
└──────────────

┌─ 🏅 *BADGE*
│ • \`${p}addbadge\`
│ • \`${p}addshopbadge\`
│ • \`${p}shopbadge\`
│ • \`${p}buybadge\`
│ • \`${p}inventory\`
│ • \`${p}setbadge\`
│ • \`${p}unsetbadge\`
│ • \`${p}removebadge\`
│ • \`${p}editbadgeprice\`
│ • \`${p}delshopbadge\`
│ • \`${p}delbadge\`
└──────────────

┌─ 🛠️ *TOOLS*
│ • \`${p}calc\`
│ • \`${p}count\`
│ • \`${p}password\`
│ • \`${p}say\`
│ • \`${p}cekumur\`
│ • \`${p}cekzodiak\`
│ • \`${p}ai\`
│ • \`${p}del\`
│ • \`${p}tomp3\`
│ • \`${p}rmvbg\`
│ • \`${p}reverse\`
│ • \`${p}fliptext\`
│ • \`${p}flip\`
└──────────────

┌─ 🎨 *STICKER*
│ • \`${p}s\`
│ • \`${p}stiker\`
│ • \`${p}toimg\`
│ • \`${p}brat\`
└──────────────

┌─ ⬇️ *DOWNLOAD*
│ 🔑 1 Kredit
│ • \`${p}play\`
│ • \`${p}yt\`
│ • \`${p}tiktok\`
└──────────────

┌─ 👥 *GRUP · ADMIN*
│ • \`${p}info\`
│ • \`${p}open\`
│ • \`${p}close\`
│ • \`${p}antilink\`
│ • \`${p}antispam\`
│ • \`${p}welcome\`
│ • \`${p}goodbye\`
│ • \`${p}mute\`
│ • \`${p}unmute\`
│ • \`${p}warn\`
│ • \`${p}setwarn\`
│ • \`${p}resetwarn\`
│ • \`${p}warnlist\`
│ • \`${p}kick\`
│ • \`${p}add\`
│ • \`${p}promote\`
│ • \`${p}demote\`
│ • \`${p}setgrouprules\`
│ • \`${p}grouprules\`
│ • \`${p}pin\`
│ • \`${p}unpin\`
│ • \`${p}tagall\`
│ • \`${p}hidetag\`
│ • \`${p}linkgc\`
│ • \`${p}infogc\`
│ • \`${p}resetlink\`
│ • \`${p}listadmin\`
│ • \`${p}tagme\`
│ • \`${p}avo\`
└──────────────

┌─ 🎮 *GAME · 🪙 KOIN*
│ • \`${p}suit\`
│ • \`${p}family100\`
│ • \`${p}tebak*\`
│ • \`${p}truth\`
│ • \`${p}dare\`
│ • \`${p}coinflip\`
│ • \`${p}dice\`
│ • \`${p}luck\`
│ • \`${p}slot\`
│ • \`${p}kuis\`
│ • \`${p}spin\`
│ • \`${p}wouldyourather\`
│ • \`${p}math\`
│ • \`${p}duel\`
│ • \`${p}battle\`
│ • \`${p}mathbattle\`
│ • \`${p}tebakbomb\`
│ • \`${p}tinggirendah\`
│ • \`${p}tebakcoin\`
│ • \`${p}jackpot\`
│ • \`${p}kartu\`
│ • \`${p}lucky\`
│ • \`${p}susunkata2\`
│ • \`${p}quickmath\`
│ • \`${p}bomb\`
│ • \`${p}highlow\`
│ • \`${p}coinguess\`
│ • \`${p}luckynumber\`
│ • \`${p}scramble\`
│ • \`${p}asahotak\`
│ • \`${p}caklontong\`
│ • \`${p}hangman\`
│ • \`${p}siapakahaku\`
│ • \`${p}tebakkata\`
│ • \`${p}tebakgambar\`
│ • \`${p}tebaklogo\`
│ • \`${p}tebaknegara\`
│ • \`${p}tebakemoji\`
│ • \`${p}tebakfilm\`
│ • \`${p}tebakhero\`
│ • \`${p}tebakml\`
│ • \`${p}tebakhok\`
│ • \`${p}tebakbuah\`
│ • \`${p}tebakhewan\`
│ • \`${p}tebakbendera\`
│ • \`${p}tebakkalimat\`
│ • \`${p}tebaklirik\`
└──────────────

┌─ 📜 *RANDOM / QUOTES*
│ • \`${p}quote\`
│ • \`${p}fakta\`
│ • \`${p}katabijak\`
└──────────────

┌─ 👑 *OWNER*
│ • \`${p}restart\`
│ • \`${p}bc\`
│ • \`${p}addowner\`
│ • \`${p}delowner\`
│ • \`${p}topup\`
│ • \`${p}join\`
│ • \`${p}block\`
│ • \`${p}unblock\`
│ • \`${p}blocklist\`
│ • \`${p}users\`
│ • \`${p}cmdstats\`
│ • \`${p}inviteinfo\`
│ • \`${p}maintenance\`
│ • \`${p}addkoin\`
└──────────────

╭─ ✦ ⚡ *FERZEN-MD LITE*
│ 🚀 Ringan • Cepat • Stabil
│ 💫 Ketik \`${p}menu\` untuk membuka menu
╰──────────────
_© 2026 Ferzen-MD Lite_`
}

// ── AUTO CLEANUP ──────────────────────────────────────────────────────────────

function cleanupCache() {
  const now = Date.now()
  for (const [k, v] of spamMap)    if (now - v.lastTime > 60_000)  spamMap.delete(k)
  for (const [k, v] of cooldownMap) if (now - v > 600_000)         cooldownMap.delete(k)
  for (const [k, v] of gameMap)    if (v.start && now - v.start > (k.startsWith('kuis:') ? 60_000 : 200_000)) gameMap.delete(k)
  const ram = (process.memoryUsage().heapUsed / 1024 / 1024).toFixed(1)
  console.log(`[🧹 CLEANUP] RAM: ${ram} MB | spam:${spamMap.size} cd:${cooldownMap.size} game:${gameMap.size}`)
  if (global.gc) global.gc()
}

// ── MESSAGE HANDLER ───────────────────────────────────────────────────────────

async function removeBackground(imageBuffer) {
  const apiKey = process.env.REMOVE_BG_API_KEY

  if (!apiKey) {
    throw new Error('REMOVE_BG_API_KEY belum diset')
  }

  const response = await fetch('https://api.remove.bg/v1.0/removebg', {
    method: 'POST',
    headers: {
      'X-Api-Key': apiKey
    },
    body: (() => {
      const form = new FormData()
      form.append(
        'image_file',
        new Blob([imageBuffer], { type: 'image/jpeg' }),
        'image.jpg'
      )
      form.append('size', 'auto')
      return form
    })()
  })

  if (!response.ok) {
    const errorText = await response.text()
    throw new Error(`remove.bg ${response.status}: ${errorText}`)
  }

  return Buffer.from(await response.arrayBuffer())
}

async function convertVideoToMp3(inputPath, outputPath) {
  const execFileAsync = promisify(exec)

  await execFileAsync(
    `ffmpeg -y -i "${inputPath}" -vn -map 0:a:0 -c:a libmp3lame -q:a 2 "${outputPath}"`
  )
}

async function handleMessage(sock, msg) {
  try {
    const jid      = msg.key.remoteJid
    const sender   = getSender(msg)
    const senderIds = getSenderIds(msg)
    const senderNum = sender.split('@')[0]
    const text     = getMsgText(msg)

    // ── Tombol INTROO ────────────────────────────────────────────────────────
    const buttonId =
      msg.message?.buttonsResponseMessage?.selectedButtonId ||
      msg.message?.templateButtonReplyMessage?.selectedId ||
      msg.message?.interactiveResponseMessage?.nativeFlowResponseMessage
        ?.paramsJson
        ? (() => {
            try {
              const params = JSON.parse(
                msg.message.interactiveResponseMessage
                  .nativeFlowResponseMessage.paramsJson
              )
              return params.id || params.button_id || params.buttonId || ''
            } catch {
              return ''
            }
          })()
        : ''

    if (buttonId === 'introo') {
      const introText = config.autoReply?.introo
      if (introText) {
        return await sock.sendMessage(
          jid,
          { text: introText },
          { quoted: msg }
        )
      }
    }

    const isGrp    = isGroup(msg)
    const p        = config.prefix
    const pushName = msg.pushName || ''
    if (isGrp) knownGroups.add(jid)

    // Auto-read pesan masuk
    if (config.autoRead !== false) await sock.readMessages([msg.key]).catch(() => {})

    // Anti spam
    const cfg = isGrp ? groupSettings(jid) : {}
    const currentUser = getUserData(sender)
    if (text && cfg.antispam !== false && checkSpam(jid, text)) {
      const e = spamMap.get(jid)
      if (!e?.warned) { if (e) e.warned = true; await sock.sendMessage(jid, { text: '⚠️ Jangan spam ya!' }) }
      return
    }

// ── MUTE MEMBER ─────────────────────────────────────────────────────────
if (isGrp && Array.isArray(cfg.muted) && cfg.muted.length) {
  const senderCandidates = senderIds.length
    ? senderIds
    : [sender]

  // Cek apakah pengirim adalah bot
  const botIds = [
    sock.user?.id,
    sock.user?.jid,
    sock.user?.lid,
    sock.user?.phoneNumber,
    sock.user?.pn,
  ].flatMap(jidCandidates)

  const isBot = senderCandidates.some(senderId =>
    botIds.some(botId => identitiesMatch(senderId, botId))
  )

  // Owner bot tidak bisa kena mute
  const senderIsOwner = isOwner(senderCandidates)

  // Cocokkan semua identitas pengirim dengan daftar muted
  const isMuted = senderCandidates.some(senderId =>
    cfg.muted.some(mutedId =>
      normalizeNum(senderId) === normalizeNum(mutedId)
    )
  )

  if (isMuted && !isBot && !senderIsOwner) {
    try {
      await sock.sendMessage(jid, {
        delete: msg.key
      })
    } catch {}

    return
  }
}

if (isGrp && cfg.antilink && /https?:\/\/|chat\.whatsapp\.com\//i.test(text)
  && !text.startsWith(p)
  && !await isSenderAdmin(sock, jid, senderIds)
  && await isBotAdmin(sock, jid)) {

  try {
    // Hapus pesan yang mengandung link
    await sock.sendMessage(jid, {
      delete: msg.key
    })

    const action = cfg.antilinkAction || 'delete'

    if (action === 'kick') {
      try {
        await sock.groupParticipantsUpdate(
          jid,
          [sender],
          'remove'
        )

        await sock.sendMessage(jid, {
          text: `🚫 @${senderNum} mengirim link dan dikeluarkan dari grup.`,
          mentions: [sender]
        })

      } catch (kickErr) {
        console.error('[ANTILINK_KICK_ERR]', kickErr?.message || kickErr)

        await sock.sendMessage(jid, {
          text: `🔗 Link dari @${senderNum} dihapus.\n⚠️ Gagal mengeluarkan member tersebut.`,
          mentions: [sender]
        })
      }

    } else {
      await sock.sendMessage(jid, {
        text: `🔗 Link dari @${senderNum} dihapus karena anti-link aktif.`,
        mentions: [sender]
      })
    }

  } catch (err) {
    console.error('[ANTILINK_ERR]', err?.message || err)
  }

  return
}

    if (text && !text.startsWith(p) && currentUser.afk) {
      const reason = currentUser.afk
      currentUser.afk = ''
      scheduleSaveUsers()
      await sock.sendMessage(jid, { text: `👋 Selamat datang kembali! Status AFK dihapus.\nAlasan sebelumnya: ${reason}` }, { quoted: msg })
    }

    // ── Bukan command ─────────────────────────────────────────────────────────
    if (!text.startsWith(p)) {
      const lower = text.toLowerCase()

// ═════════════════════════════════════════════════════════════
// 🏅 BADGE SYSTEM — IMAGE HANDLER
// ═════════════════════════════════════════════════════════════

const badgePendingKey =
  `badgeadd:${sender}`

if (gameMap.has(badgePendingKey)) {

  const pending =
    gameMap.get(badgePendingKey)

  // Expired
  if (
    Date.now() - pending.start >
    120_000
  ) {

    gameMap.delete(
      badgePendingKey
    )

    return sock.sendMessage(jid, {
      text:
        `⏰ Waktu upload badge habis.\n\n` +
        `Silakan mulai lagi dengan:\n` +
        `${p}addbadge ${pending.name}`
    }, { quoted: msg })
  }

  // Pastikan cuma owner yang bisa upload
  if (!isOwner(sender)) {
    gameMap.delete(badgePendingKey)
    return
  }

  const imageMessage =
    msg.message?.imageMessage

  const quotedMessage =
    msg.message
      ?.extendedTextMessage
      ?.contextInfo
      ?.quotedMessage

  const quotedImage =
    quotedMessage?.imageMessage

  if (!imageMessage && !quotedImage) {
    return sock.sendMessage(jid, {
      text:
        `🏅 Menunggu gambar PNG untuk badge *${pending.name}*.\n\n` +
        `Kirim/reply gambarnya sekarang.`
    }, { quoted: msg })
  }

  try {

    await sock.sendMessage(jid, {
      text:
        `⏳ Menyimpan badge *${pending.name}*...`
    }, { quoted: msg })

    let mediaMsg
    let mediaWrapper

    if (imageMessage) {

      mediaMsg =
        imageMessage

      mediaWrapper = {
        message: {
          imageMessage
        }
      }

    } else {

      mediaMsg =
        quotedImage

      mediaWrapper = {
        message: {
          imageMessage: quotedImage
        }
      }
    }

    const stream =
      await downloadContentFromMessage(
        mediaMsg,
        'image'
      )

    const chunks = []

    for await (
      const chunk of stream
    ) {
      chunks.push(chunk)
    }

    const buffer =
      Buffer.concat(chunks)

    if (!buffer.length) {
      throw new Error(
        'Gambar kosong'
      )
    }

    await ensureBadgeData()

    const badgeKey =
      pending.key

    const outputPath =
      await saveBadgeImage(
        badgeKey,
        buffer
      )

    badgeData.badges[badgeKey] = {
      name: pending.name,
      key: badgeKey,
      file: `${badgeKey}.png`,
      createdAt:
        Date.now()
    }

    await saveBadgeData()

    gameMap.delete(
      badgePendingKey
    )

    return sock.sendMessage(jid, {
      image: {
        url: outputPath
      },
      caption:
        `✅ *BADGE BERHASIL DIBUAT!*\n\n` +
        `🏅 Nama: *${pending.name}*\n` +
        `📁 Format: PNG\n\n` +
        `Sekarang masukkan ke shop:\n` +
        `${p}addshopbadge ${pending.name} 500`
    }, { quoted: msg })

  } catch (err) {

    console.error(
      '[BADGE UPLOAD ERROR]',
      err?.message || err
    )

    return sock.sendMessage(jid, {
      text:
        `❌ Gagal menyimpan badge.\n\n` +
        `Error: ${err?.message || 'Unknown error'}`
    }, { quoted: msg })
  }
}

// ═════════════════════════════════════════════════════════════
// ⚔️ DUEL ACCEPT / BATTLE HANDLER
// ═════════════════════════════════════════════════════════════


// ── DUEL ACCEPT ─────────────────────────────────────────────

const duelKey = `duel:${jid}`

if (gameMap.has(duelKey)) {

  const game =
    gameMap.get(duelKey)

  if (
    game.status === 'waiting' &&
    identitiesMatch(sender, game.player2)
  ) {

    if (
      /^(tolak duel|tolak|gamau|nggak|tidak)$/i
        .test(lower.trim())
    ) {

      gameMap.delete(duelKey)

      return sock.sendMessage(jid, {
        text:
          `❌ @${game.player2.split('@')[0]} menolak duel.`,
        mentions: [
          game.player1,
          game.player2
        ]
      }, { quoted: msg })
    }

    if (
      /^(terima duel|terima|accept|gas|oke)$/i
        .test(lower.trim())
    ) {

      game.status = 'playing'

      return sock.sendMessage(jid, {
        text:
          `⚔️ *DUEL DIMULAI!*\n\n` +

          `👤 ${game.name1}\n` +
          `🎲 Angka: *???*\n\n` +

          `VS\n\n` +

          `👤 ${game.name2}\n` +
          `🎲 Angka: *???*\n\n` +

          `⏳ Sedang menentukan hasil...`
      }, { quoted: msg })
    }
  }

  if (
    game.status === 'playing' &&
    game.player1 &&
    game.player2
  ) {

    // Hanya pemain duel yang boleh memicu hasil
    if (
      identitiesMatch(sender, game.player1) ||
      identitiesMatch(sender, game.player2)
    ) {

      gameMap.delete(duelKey)

      let winner = null

      if (game.n1 > game.n2) {
        winner = game.player1
      } else if (game.n2 > game.n1) {
        winner = game.player2
      }

      if (!winner) {

        return sock.sendMessage(jid, {
          text:
            `⚔️ *DUEL SERI!*\n\n` +
            `${game.name1}: *${game.n1}*\n` +
            `${game.name2}: *${game.n2}*\n\n` +
            `🤝 Tidak ada pemenang.`
        }, { quoted: msg })
      }

      const loser =
        identitiesMatch(winner, game.player1)
          ? game.player2
          : game.player1

      recordGame(winner, 'win')
      recordGame(loser, 'loss')

      const reward =
        addGameReward(winner, 'medium')

      return sock.sendMessage(jid, {
        text:
          `🏆 *DUEL SELESAI!*\n\n` +

          `👤 ${game.name1}: *${game.n1}*\n` +
          `👤 ${game.name2}: *${game.n2}*\n\n` +

          `🏆 Pemenang: *${winner.split('@')[0]}*\n\n` +

          `🪙 +${reward.reward} koin\n` +
          `💰 Total: *${reward.total} koin*`,
        mentions: [
          winner,
          loser
        ]
      }, { quoted: msg })
    }
  }
}


// ── BATTLE ACCEPT ───────────────────────────────────────────

const battleKey = `battle:${jid}`

if (gameMap.has(battleKey)) {

  const game =
    gameMap.get(battleKey)

  // ACCEPT
  if (
    game.status === 'waiting' &&
    identitiesMatch(sender, game.player2) &&
    /^(terima battle|terima|accept|gas|oke)$/i
      .test(lower.trim())
  ) {

    game.status = 'playing'
    game.turn = game.player1

    return sock.sendMessage(jid, {
      text:
        `⚔️ *BATTLE DIMULAI!*\n\n` +

        `👤 ${game.name1}\n` +
        `❤️ HP: ${game.hp1}\n\n` +

        `VS\n\n` +

        `👤 ${game.name2}\n` +
        `❤️ HP: ${game.hp2}\n\n` +

        `🎯 Giliran: *${game.name1}*\n\n` +

        `Ketik:\n` +
        `⚔️ *serang*\n` +
        `🛡️ *bertahan*`
    }, { quoted: msg })
  }

  // TOLAK
  if (
    game.status === 'waiting' &&
    identitiesMatch(sender, game.player2) &&
    /^(tolak battle|tolak|gamau|nggak|tidak)$/i
      .test(lower.trim())
  ) {

    gameMap.delete(battleKey)

    return sock.sendMessage(jid, {
      text:
        `❌ @${game.player2.split('@')[0]} menolak battle.`,
      mentions: [
        game.player2
      ]
    }, { quoted: msg })
  }

  // ACTION
  if (
    game.status === 'playing' &&
    identitiesMatch(sender, game.turn)
  ) {

    const action =
      lower.trim()

    if (
      !['serang', 'bertahan'].includes(action)
    ) {
      return
    }

    const isPlayer1 =
      identitiesMatch(sender, game.player1)

    const damage =
      action === 'serang'
        ? gameBattleAttack()
        : 0

    const defense =
      action === 'bertahan'
        ? gameBattleDefense()
        : 0

    const enemy =
      isPlayer1
        ? game.player2
        : game.player1

    if (action === 'serang') {

      if (isPlayer1) {
        game.hp2 =
          Math.max(0, game.hp2 - damage)
      } else {
        game.hp1 =
          Math.max(0, game.hp1 - damage)
      }
    }

    if (action === 'bertahan') {

      if (isPlayer1) {
        game.hp1 =
          Math.min(100, game.hp1 + Math.floor(defense / 2))
      } else {
        game.hp2 =
          Math.min(100, game.hp2 + Math.floor(defense / 2))
      }
    }

    // WIN
    if (
      game.hp1 <= 0 ||
      game.hp2 <= 0
    ) {

      const winner =
        game.hp1 > game.hp2
          ? game.player1
          : game.player2

      const loser =
        identitiesMatch(winner, game.player1)
          ? game.player2
          : game.player1

      gameMap.delete(battleKey)

      recordGame(winner, 'win')
      recordGame(loser, 'loss')

      const reward =
        addGameReward(winner, 'hard')

      return sock.sendMessage(jid, {
        text:
          `🏆 *BATTLE SELESAI!*\n\n` +

          `👤 ${game.name1}\n` +
          `❤️ HP: ${game.hp1}\n\n` +

          `👤 ${game.name2}\n` +
          `❤️ HP: ${game.hp2}\n\n` +

          `🏆 Pemenang: *${winner.split('@')[0]}*\n\n` +

          `🪙 +${reward.reward} koin\n` +
          `💰 Total: *${reward.total} koin*`,
        mentions: [
          winner,
          loser
        ]
      }, { quoted: msg })
    }

    // GANTI TURN
    game.turn =
      isPlayer1
        ? game.player2
        : game.player1

    return sock.sendMessage(jid, {
      text:
        `⚔️ *BATTLE*\n\n` +

        `👤 ${game.name1}\n` +
        `❤️ ${game.hp1}/100\n\n` +

        `👤 ${game.name2}\n` +
        `❤️ ${game.hp2}/100\n\n` +

        `${action === 'serang'
          ? `⚔️ Serangan: *${damage} damage*`
          : `🛡️ Bertahan: *+${Math.floor(defense / 2)} HP*`}\n\n` +

        `🎯 Giliran: *${
          identitiesMatch(game.turn, game.player1)
            ? game.name1
            : game.name2
        }*\n\n` +

        `⚔️ *serang* | 🛡️ *bertahan*`
    }, { quoted: msg })
  }
}

// ═════════════════════════════════════════════════════════════
// 🎮 EXTRA GAME HANDLER
// ═════════════════════════════════════════════════════════════


// ── QUICK MATH ───────────────────────────────────────────────

const qmKey = `quickmath:${jid}:${sender}`

if (gameMap.has(qmKey)) {
  const game = gameMap.get(qmKey)

  const answer =
    Number(text.trim())

  if (Date.now() - game.start > 30_000) {
    gameMap.delete(qmKey)

    recordGame(sender, 'loss')

    return sock.sendMessage(jid, {
      text:
        `⏰ *WAKTU HABIS!*\n\n` +
        `Jawaban yang benar: *${game.answer}*`
    }, { quoted: msg })
  }

  if (!Number.isNaN(answer)) {

    if (answer === game.answer) {

      gameMap.delete(qmKey)

      recordGame(sender, 'win')

      const reward =
        addGameReward(sender, 'medium')

      return sock.sendMessage(jid, {
        text:
          `🧠 *BENAR!*\n\n` +
          `Jawaban: *${game.answer}*\n\n` +
          `🪙 +${reward.reward} koin\n` +
          `💰 Total: *${reward.total} koin*\n\n` +
          `${gameStats(sender)}`
      }, { quoted: msg })
    }

    return sock.sendMessage(jid, {
      text: '❌ Salah! Coba lagi.'
    }, { quoted: msg })
  }

  return
}


// ── BOMB ────────────────────────────────────────────────────

const bombKey = `bomb:${jid}:${sender}`

if (gameMap.has(bombKey)) {

  const game =
    gameMap.get(bombKey)

  const choice =
    Number(text.trim())

  if (
    !Number.isInteger(choice) ||
    choice < 1 ||
    choice > 9
  ) {
    return
  }

  gameMap.delete(bombKey)

  if (choice === game.bomb) {

    recordGame(sender, 'loss')

    return sock.sendMessage(jid, {
      text:
        `💣 *BOOM!*\n\n` +
        `Kamu memilih kotak *${choice}*.\n` +
        `Sayangnya itu BOM 💥\n\n` +
        `😢 Tidak mendapat koin.`
    }, { quoted: msg })
  }

  recordGame(sender, 'win')

  const reward =
    addGameReward(sender, 'medium')

  return sock.sendMessage(jid, {
    text:
      `🎉 *AMAN!*\n\n` +
      `Kotak *${choice}* bukan bom.\n\n` +
      `💣 Bom sebenarnya: *${game.bomb}*\n\n` +
      `🪙 +${reward.reward} koin\n` +
      `💰 Total: *${reward.total} koin*`
  }, { quoted: msg })
}


// ── HIGH LOW ────────────────────────────────────────────────

const hlKey = `highlow:${jid}:${sender}`

if (gameMap.has(hlKey)) {

  const game =
    gameMap.get(hlKey)

  const answer =
    lower.trim()

  if (!['tinggi', 'rendah'].includes(answer)) {
    return
  }

  if (Date.now() - game.start > 30_000) {

    gameMap.delete(hlKey)

    return sock.sendMessage(jid, {
      text:
        `⏰ Waktu habis!\n\n` +
        `Kartu berikutnya tidak sempat ditebak.`
    }, { quoted: msg })
  }

  const next =
    randomInt(1, 13)

  const win =
    answer === 'tinggi'
      ? next > game.current
      : next < game.current

  gameMap.delete(hlKey)

  if (win) {

    recordGame(sender, 'win')

    const reward =
      addGameReward(sender, 'medium')

    return sock.sendMessage(jid, {
      text:
        `🎲 *BENAR!*\n\n` +
        `Kartu sebelumnya: *${game.current}*\n` +
        `Kartu berikutnya: *${next}*\n\n` +
        `🪙 +${reward.reward} koin\n` +
        `💰 Total: *${reward.total} koin*`
    }, { quoted: msg })
  }

  recordGame(sender, 'loss')

  return sock.sendMessage(jid, {
    text:
      `😢 *SALAH!*\n\n` +
      `Kartu sebelumnya: *${game.current}*\n` +
      `Kartu berikutnya: *${next}*`
  }, { quoted: msg })
}


// ── COIN GUESS ──────────────────────────────────────────────

const coinKey = `coin:${jid}:${sender}`

if (gameMap.has(coinKey)) {

  const game =
    gameMap.get(coinKey)

  const answer =
    lower.trim()

  if (!['kepala', 'ekor'].includes(answer)) {
    return
  }

  gameMap.delete(coinKey)

  if (answer === game.result) {

    recordGame(sender, 'win')

    const reward =
      gameReward('medium')

    const total =
      addCoins(sender, reward)

    return sock.sendMessage(jid, {
      text:
        `🪙 *BENAR!*\n\n` +
        `Hasil coin: *${game.result}*\n\n` +
        `🪙 +${reward} koin\n` +
        `💰 Total: *${total} koin*`
    }, { quoted: msg })
  }

  recordGame(sender, 'loss')

  return sock.sendMessage(jid, {
    text:
      `🪙 *SALAH!*\n\n` +
      `Hasil coin: *${game.result}*`
  }, { quoted: msg })
}


// ── LUCKY NUMBER ────────────────────────────────────────────

const luckyKey = `lucky:${jid}:${sender}`

if (gameMap.has(luckyKey)) {

  const game =
    gameMap.get(luckyKey)

  const guess =
    Number(text.trim())

  if (!Number.isInteger(guess)) {
    return
  }

  game.attempts++

  if (guess === game.answer) {

    gameMap.delete(luckyKey)

    recordGame(sender, 'win')

    const reward =
      Math.max(3, 12 - game.attempts * 2)

    const total =
      addCoins(sender, reward)

    return sock.sendMessage(jid, {
      text:
        `🎯 *LUCKY!*\n\n` +
        `Angkanya adalah *${game.answer}*!\n` +
        `Percobaan: *${game.attempts}*\n\n` +
        `🪙 +${reward} koin\n` +
        `💰 Total: *${total} koin*`
    }, { quoted: msg })
  }

  if (game.attempts >= 5) {

    gameMap.delete(luckyKey)

    recordGame(sender, 'loss')

    return sock.sendMessage(jid, {
      text:
        `😢 *KESEMPATAN HABIS!*\n\n` +
        `Jawabannya adalah *${game.answer}*.`
    }, { quoted: msg })
  }

  return sock.sendMessage(jid, {
    text:
      guess < game.answer
        ? `📈 Terlalu kecil!\nKesempatan tersisa: ${5 - game.attempts}`
        : `📉 Terlalu besar!\nKesempatan tersisa: ${5 - game.attempts}`
  }, { quoted: msg })
}


// ── WORD SCRAMBLE ───────────────────────────────────────────

const scrambleKey =
  `scramble:${jid}:${sender}`

if (gameMap.has(scrambleKey)) {

  const game =
    gameMap.get(scrambleKey)

  const answer =
    normalizeAnswer(text)

  if (Date.now() - game.start > 60_000) {

    gameMap.delete(scrambleKey)

    recordGame(sender, 'loss')

    return sock.sendMessage(jid, {
      text:
        `⏰ *WAKTU HABIS!*\n\n` +
        `Jawaban: *${game.answer}*`
    }, { quoted: msg })
  }

  if (
    answer === normalizeAnswer(game.answer)
  ) {

    gameMap.delete(scrambleKey)

    recordGame(sender, 'win')

    const total =
      addCoins(sender, 5)

    return sock.sendMessage(jid, {
      text:
        `🧩 *BENAR!*\n\n` +
        `Jawaban: *${game.answer}*\n\n` +
        `🪙 +5 koin\n` +
        `💰 Total: *${total} koin*`
    }, { quoted: msg })
  }

  return sock.sendMessage(jid, {
    text: '❌ Belum benar. Coba lagi!'
  }, { quoted: msg })
}

      // Jawaban tebak angka
      const tKey = `tebak:${jid}:${sender}`
      if (gameMap.has(tKey)) {
        const game  = gameMap.get(tKey)
        const tebak = parseInt(text)
        if (!isNaN(tebak)) {
          game.attempts++
          if (tebak === game.angka) {
            gameMap.delete(tKey)
            recordGame(sender, 'win')
            const k = addCoins(sender, 3)
            return sock.sendMessage(jid, { text: `🎉 *BENAR!* Angkanya *${game.angka}*!\nPercobaan ke-${game.attempts} 👏\n\n🪙 +3 koin · Total: *${k} koin*\n${gameStats(sender)}` }, { quoted: msg })
          }
          if (game.attempts >= 10) {
            gameMap.delete(tKey)
            recordGame(sender, 'loss')
            return sock.sendMessage(jid, { text: `😔 Kesempatan habis. Jawabannya *${game.angka}*.\n${gameStats(sender)}` }, { quoted: msg })
          }
          return sock.sendMessage(jid, { text: tebak < game.angka ? '📈 Kurang! Coba *lebih besar*.' : '📉 Kebanyakan! Coba *lebih kecil*.' }, { quoted: msg })
        }
        return
      }

      // Jawaban kuis
      const kKey = `kuis:${jid}:${sender}`
      if (gameMap.has(kKey)) {
        const game = gameMap.get(kKey)
        if (lower.includes(game.soal.jawaban)) {
          gameMap.delete(kKey)
          recordGame(sender, 'win')
          const k = addCoins(sender, 5)
          return sock.sendMessage(jid, { text: `✅ *BENAR!* Jawaban: *${game.soal.jawaban}* 🎉\n\n🪙 +5 koin · Total: *${k} koin*\n${gameStats(sender)}` }, { quoted: msg })
        }
        if (Date.now() - game.start > 30_000) {
          gameMap.delete(kKey)
          return sock.sendMessage(jid, { text: `⏰ Waktu habis! Jawaban: *${game.soal.jawaban}*` })
        }
        return
      }

      // Jawaban semua game tebak ringan yang memakai database in-memory
      const gKey = `guess:${jid}:${sender}`
      if (gameMap.has(gKey)) {
        const game = gameMap.get(gKey)
        if (normalizeAnswer(text) === normalizeAnswer(game.answer)
          || normalizeAnswer(text).includes(normalizeAnswer(game.answer))) {
          gameMap.delete(gKey)
          recordGame(sender, 'win')
          const reward = addGameReward(sender, game.level)
          return sock.sendMessage(jid, {
            text: `✅ *BENAR!* Jawabannya *${game.answer}*.\n🪙 +${reward.reward} koin · Total: *${reward.total}*\n${gameStats(sender)}`,
          }, { quoted: msg })
        }
        if (Date.now() - game.start > 60_000) {
          gameMap.delete(gKey)
          recordGame(sender, 'loss')
          return sock.sendMessage(jid, { text: `⏰ Waktu habis! Jawabannya *${game.answer}*.` }, { quoted: msg })
        }
        return
      }

      const familyKey = `family100:${jid}`
      if (gameMap.has(familyKey)) {
        const game = gameMap.get(familyKey)
        const answer = normalizeAnswer(text)
        const match = game.answers.find(item => normalizeAnswer(item) === answer)
        if (match && !game.found.includes(match)) {
          game.found.push(match)
          const reward = addGameReward(sender, 'easy')
          if (game.found.length === game.answers.length) gameMap.delete(familyKey)
          return sock.sendMessage(jid, { text: `✅ Jawaban diterima: *${match}*\n🪙 +${reward.reward} koin\nProgress: ${game.found.length}/${game.answers.length}` }, { quoted: msg })
        }
      }

      // Auto reply keyword
      for (const [kw, reply] of Object.entries(config.autoReply)) {
        if (lower.includes(kw) && reply) { await sock.sendMessage(jid, { text: reply }, { quoted: msg }); return }
      }
      return
    }

// ── Parse command ─────────────────────────────────────────────────────────
const args = text.slice(p.length).trim().split(/\s+/)
const cmd  = args.shift()?.toLowerCase()
const body = args.join(' ')

// ── EXTRA BOT TRACKER ───────────────────────────────────────────────
trackCommand(cmd)

// Block check
if (sender && !isOwner(sender)) {
  const senderBlocked = [...blockedUsers].some(blocked =>
    identitiesMatch(blocked, sender)
  )

  if (senderBlocked) return
}

// Maintenance check
if (
  maintenanceMode &&
  sender &&
  !isOwner(sender) &&
  cmd !== 'maintenance'
) {
  return sock.sendMessage(jid, {
    text:
      '🔧 *BOT MAINTENANCE*\n\n' +
      'Bot sedang dalam maintenance.\n' +
    'Silakan coba lagi nanti.'
  }, { quoted: msg })
}

currentUser.commandCount++
addXP(sender, 5)
scheduleSaveUsers()

const noCooldownCmds = [
  'menu', 'menuall', 'ping', 'speed', 'kredit', 'profil',
  'flip', 'dice', 'calc', 'owner', 'ownerinfo', 'runtime',
  'time', 'today', 'rulesbot', 'info', 'infogc'
]

if (!noCooldownCmds.includes(cmd)) {
  const sisa = checkCooldown(`${jid}:${sender}:${cmd}`)
  if (sisa > 0) {
    return sock.sendMessage(jid, {
      text: `⏳ Tunggu *${sisa} detik* lagi.`
    }, { quoted: msg })
  }
}

if (isGrp && cfg.game === false && GAME_COMMANDS.has(cmd))
  return sock.sendMessage(jid, {
    text: '🎮 Fitur game sedang dimatikan oleh admin grup.'
  }, { quoted: msg })

if (
  isGrp &&
  cfg.downloader === false &&
  ['yt', 'youtube', 'tiktok', 'tt'].includes(cmd)
)
  return sock.sendMessage(jid, {
    text: '📥 Downloader sedang dimatikan oleh admin grup.'
  }, { quoted: msg })

if (
  isGrp &&
  cfg.sticker === false &&
  ['s', 'stiker', 'sticker', 'toimg'].includes(cmd) &&
  !(cmd === 'sticker' && ['on', 'off'].includes(body.toLowerCase()))
)
  return sock.sendMessage(jid, {
    text: '🎨 Fitur sticker sedang dimatikan oleh admin grup.'
  }, { quoted: msg })

switch (cmd) {

      // ── UTILITY ─────────────────────────────────────────────────────────────

case 'defaultppprofil': {

  gameMap.delete(
    `ppprofil:${sender}`
  )

  await deleteCustomProfilePp(sender)

  return sock.sendMessage(
    jid,
    {
      text:
        `✅ *PP PROFIL DIKEMBALIKAN KE DEFAULT!*\n\n` +
        `👤 Punya PP WhatsApp → memakai PP WhatsApp kamu.\n` +
        `🟢 Tidak punya / PP private → memakai PP WhatsApp old.`
    },
    { quoted: msg }
  )
}

case 'setppprofil': {

  const imageBuffer =
    await getImageBufferFromMessage(msg)

  if (imageBuffer) {

    try {

      await saveCustomProfilePp(
        sender,
        imageBuffer
      )

      return sock.sendMessage(
        jid,
        {
          text:
            `✅ *PP PROFIL BERHASIL DIUBAH!*\n\n` +
            `PP ini hanya digunakan untuk kartu ${p}profil.\n` +
            `PP WhatsApp asli kamu tidak berubah.\n\n` +
            `↩️ Reset: ${p}defaultppprofil`
        },
        { quoted: msg }
      )

    } catch (err) {

      console.error(
        '[SET PPPROFIL ERROR]',
        err?.message || err
      )

      return sock.sendMessage(
        jid,
        {
          text:
            `❌ Gagal menyimpan PP profil.\n\n` +
            `${err?.message || 'Unknown error'}`
        },
        { quoted: msg }
      )
    }
  }

  gameMap.set(
    `ppprofil:${sender}`,
    {
      type: 'ppprofil',
      start: Date.now()
    }
  )

  return sock.sendMessage(
    jid,
    {
      text:
        `🖼️ *SET PP PROFIL*\n\n` +
        `Kirim atau reply foto sekarang.\n\n` +
        `📐 PP otomatis menjadi 1:1.\n` +
        `◼️ Sudut dibuat rounded.\n\n` +
        `⚠️ Tidak mengubah PP WhatsApp asli.`
    },
    { quoted: msg }
  )
}

// ── ADD BADGE ────────────────────────────────────────────────
// Owner membuat badge baru.
// Setelah command, owner tinggal kirim/reply PNG.

case 'addbadge': {

  if (!isOwner(sender)) {
    return sock.sendMessage(jid, {
      text: '❌ Command ini khusus Owner!'
    }, { quoted: msg })
  }

  const badgeName =
    body.trim()

  if (!badgeName) {
    return sock.sendMessage(jid, {
      text:
        `🏅 *ADD BADGE*\n\n` +
        `Contoh:\n` +
        `${p}addbadge MARGA\n\n` +
        `Setelah itu kirim/reply PNG badge.`
    }, { quoted: msg })
  }

  const badgeKey =
    normalizeBadgeName(badgeName)

  if (!badgeKey) {
    return sock.sendMessage(jid, {
      text: '❌ Nama badge tidak valid.'
    }, { quoted: msg })
  }

  await ensureBadgeData()

  if (badgeData.badges[badgeKey]) {
    return sock.sendMessage(jid, {
      text:
        `❌ Badge *${badgeName}* sudah ada.\n\n` +
        `Gunakan nama lain.`
    }, { quoted: msg })
  }

  gameMap.set(
    `badgeadd:${sender}`,
    {
      type: 'badgeadd',
      name: badgeName.trim(),
      key: badgeKey,
      start: Date.now()
    }
  )

  return sock.sendMessage(jid, {
    text:
      `🏅 *BADGE BARU*\n\n` +
      `Nama: *${badgeName.trim()}*\n\n` +
      `📸 Sekarang kirim atau reply *gambar PNG badge*.\n\n` +
      `⏳ Menunggu gambar...`
  }, { quoted: msg })
}


// ── ADD BADGE KE SHOP ───────────────────────────────────────

case 'addshopbadge': {

  if (!isOwner(sender)) {
    return sock.sendMessage(jid, {
      text: '❌ Command ini khusus Owner!'
    }, { quoted: msg })
  }

  const argsBadge =
    body.trim().split(/\s+/)

  if (argsBadge.length < 2) {
    return sock.sendMessage(jid, {
      text:
        `🏪 *ADD SHOP BADGE*\n\n` +
        `Contoh:\n` +
        `${p}addshopbadge MARGA 500`
    }, { quoted: msg })
  }

  const price =
    Number(argsBadge.pop())

  const badgeName =
    argsBadge.join(' ').trim()

  const badgeKey =
    normalizeBadgeName(badgeName)

  if (
    !Number.isInteger(price) ||
    price < 0
  ) {
    return sock.sendMessage(jid, {
      text: '❌ Harga harus berupa angka 0 atau lebih.'
    }, { quoted: msg })
  }

  await ensureBadgeData()

  const badge =
    badgeData.badges[badgeKey]

  if (!badge) {
    return sock.sendMessage(jid, {
      text:
        `❌ Badge *${badgeName}* belum dibuat.\n\n` +
        `Buat dulu:\n` +
        `${p}addbadge ${badgeName}`
    }, { quoted: msg })
  }

  const image =
    await getBadgeImage(badgeKey)

  if (!image) {
    return sock.sendMessage(jid, {
      text:
        `❌ File PNG badge *${badge.name}* tidak ditemukan.`
    }, { quoted: msg })
  }

  badgeData.shop[badgeKey] = {
    price,
    addedAt:
      badgeData.shop[badgeKey]?.addedAt ||
      Date.now()
  }

  await saveBadgeData()

  return sock.sendMessage(jid, {
    text:
      `✅ *BADGE MASUK SHOP*\n\n` +
      `🏅 Nama: *${badge.name}*\n` +
      `🪙 Harga: *${price} Coin*`
  }, { quoted: msg })
}


// ── SHOP BADGE ──────────────────────────────────────────────

case 'shopbadge':
case 'badgeshop': {

  await ensureBadgeData()

  const entries =
    Object.entries(badgeData.shop)

  if (!entries.length) {
    return sock.sendMessage(jid, {
      text:
        `🏪 *BADGE SHOP*\n\n` +
        `Belum ada badge yang dijual.`
    }, { quoted: msg })
  }

  const lines =
    entries.map(([key, shop], index) => {

      const badge =
        badgeData.badges[key]

      if (!badge) return null

      return (
        `${index + 1}. 🏅 *${badge.name}*\n` +
        `   🪙 ${Number(shop.price)} Coin`
      )
    })
    .filter(Boolean)
    .join('\n\n')

  return sock.sendMessage(jid, {
    text:
      `╭─〔 🏪 *BADGE SHOP* 〕─╮\n\n` +
      `${lines}\n\n` +
      `╰────────────────────╯\n\n` +
      `🛒 Beli:\n` +
      `${p}buybadge NAMA`
  }, { quoted: msg })
}


// ── BUY BADGE ───────────────────────────────────────────────

case 'buybadge': {

  if (!body.trim()) {
    return sock.sendMessage(jid, {
      text:
        `🛒 Contoh:\n` +
        `${p}buybadge MARGA`
    }, { quoted: msg })
  }

  await ensureBadgeData()

  const badgeKey =
    normalizeBadgeName(body)

  const result =
    await buyBadge(sender, badgeKey)

  if (!result.ok) {
    return sock.sendMessage(jid, {
      text: `❌ ${result.message}`
    }, { quoted: msg })
  }

  return sock.sendMessage(jid, {
    text:
      `🎉 *BADGE BERHASIL DIBELI!*\n\n` +
      `🏅 Badge: *${result.badge.name}*\n` +
      `🪙 Harga: *${result.price} Coin*\n` +
      `💰 Sisa koin: *${result.total === Infinity ? '∞' : result.total}*\n\n` +
      `Gunakan:\n` +
      `${p}setbadge ${result.badge.name}`
  }, { quoted: msg })
}


// ── INVENTORY ────────────────────────────────────────────────

case 'inventory':
case 'invbadge':
case 'badgeinv': {

  await ensureBadgeData()

  const owned =
    getOwnedBadges(sender)

  if (!owned.length) {
    return sock.sendMessage(jid, {
      text:
        `╭─〔 🎒 *BADGE INVENTORY* 〕─╮\n\n` +
        `Belum ada badge yang kamu miliki.\n\n` +
        `🏪 Cek shop:\n` +
        `${p}shopbadge\n\n` +
        `╰────────────────────╯`
    }, { quoted: msg })
  }

  const active =
    badgeData.active[badgeUserKey(sender)]

  const lines =
    owned.map((key, index) => {

      const badge =
        badgeData.badges[key]

      if (!badge) return null

      const activeMark =
        key === active
          ? ' ✅ *AKTIF*'
          : ''

      return (
        `${index + 1}. 🏅 *${badge.name}*${activeMark}`
      )
    })
    .filter(Boolean)
    .join('\n')

  return sock.sendMessage(jid, {
    text:
      `╭─〔 🎒 *BADGE INVENTORY* 〕─╮\n\n` +
      `${lines}\n\n` +
      `📦 Total: *${owned.length} Badge*\n\n` +
      `🎨 Pakai:\n` +
      `${p}setbadge NAMA\n\n` +
      `╰────────────────────╯`
  }, { quoted: msg })
}


// ── SET BADGE ───────────────────────────────────────────────

case 'setbadge': {

  if (!body.trim()) {
    return sock.sendMessage(jid, {
      text:
        `🎨 Contoh:\n` +
        `${p}setbadge MARGA`
    }, { quoted: msg })
  }

  await ensureBadgeData()

  const badgeKey =
    normalizeBadgeName(body)

  if (!hasBadge(sender, badgeKey)) {
    return sock.sendMessage(jid, {
      text:
        `❌ Kamu belum memiliki badge *${body}*.\n\n` +
        `Cek inventory:\n` +
        `${p}inventory`
    }, { quoted: msg })
  }

  const badge =
    badgeData.badges[badgeKey]

  badgeData.active[
    badgeUserKey(sender)
  ] = badgeKey

  await saveBadgeData()

  return sock.sendMessage(jid, {
    text:
      `✅ *BADGE DIPAKAI*\n\n` +
      `🏅 Badge aktif: *${badge.name}*\n\n` +
      `Sekarang badge akan muncul di ${p}profil.`
  }, { quoted: msg })
}


// ── REMOVE ACTIVE BADGE ─────────────────────────────────────

case 'unsetbadge':
case 'removebadge': {

  await ensureBadgeData()

  const userKey =
    badgeUserKey(sender)

  if (!badgeData.active[userKey]) {
    return sock.sendMessage(jid, {
      text: '❌ Kamu belum memakai badge.'
    }, { quoted: msg })
  }

  delete badgeData.active[userKey]

  await saveBadgeData()

  return sock.sendMessage(jid, {
    text:
      `✅ Badge aktif dilepas.\n\n` +
      `Badge tetap tersimpan di inventory.`
  }, { quoted: msg })
}


// ── EDIT HARGA BADGE ────────────────────────────────────────

case 'editbadgeprice': {

  if (!isOwner(sender)) {
    return sock.sendMessage(jid, {
      text: '❌ Command ini khusus Owner!'
    }, { quoted: msg })
  }

  const priceArgs =
    body.trim().split(/\s+/)

  if (priceArgs.length < 2) {
    return sock.sendMessage(jid, {
      text:
        `✏️ Contoh:\n` +
        `${p}editbadgeprice MARGA 1000`
    }, { quoted: msg })
  }

  const price =
    Number(priceArgs.pop())

  const badgeName =
    priceArgs.join(' ')

  const badgeKey =
    normalizeBadgeName(badgeName)

  if (
    !Number.isInteger(price) ||
    price < 0
  ) {
    return sock.sendMessage(jid, {
      text: '❌ Harga tidak valid.'
    }, { quoted: msg })
  }

  await ensureBadgeData()

  if (!badgeData.shop[badgeKey]) {
    return sock.sendMessage(jid, {
      text:
        `❌ Badge *${badgeName}* belum ada di shop.`
    }, { quoted: msg })
  }

  badgeData.shop[badgeKey].price =
    price

  await saveBadgeData()

  return sock.sendMessage(jid, {
    text:
      `✅ *HARGA DIUBAH*\n\n` +
      `🏅 Badge: *${badgeData.badges[badgeKey]?.name || badgeName}*\n` +
      `🪙 Harga baru: *${price} Coin*`
  }, { quoted: msg })
}


// ── HAPUS DARI SHOP ─────────────────────────────────────────

case 'delshopbadge': {

  if (!isOwner(sender)) {
    return sock.sendMessage(jid, {
      text: '❌ Command ini khusus Owner!'
    }, { quoted: msg })
  }

  if (!body.trim()) {
    return sock.sendMessage(jid, {
      text:
        `Contoh:\n` +
        `${p}delshopbadge MARGA`
    }, { quoted: msg })
  }

  await ensureBadgeData()

  const badgeKey =
    normalizeBadgeName(body)

  if (!badgeData.shop[badgeKey]) {
    return sock.sendMessage(jid, {
      text: '❌ Badge tersebut tidak ada di shop.'
    }, { quoted: msg })
  }

  delete badgeData.shop[badgeKey]

  await saveBadgeData()

  return sock.sendMessage(jid, {
    text:
      `✅ Badge *${body}* dihapus dari shop.\n\n` +
      `⚠️ Badge yang sudah dibeli user tetap berada di inventory mereka.`
  }, { quoted: msg })
}


// ── HAPUS BADGE TOTAL ───────────────────────────────────────

case 'delbadge': {

  if (!isOwner(sender)) {
    return sock.sendMessage(jid, {
      text: '❌ Command ini khusus Owner!'
    }, { quoted: msg })
  }

  if (!body.trim()) {
    return sock.sendMessage(jid, {
      text:
        `Contoh:\n` +
        `${p}delbadge MARGA`
    }, { quoted: msg })
  }

  await ensureBadgeData()

  const badgeKey =
    normalizeBadgeName(body)

  if (!badgeData.badges[badgeKey]) {
    return sock.sendMessage(jid, {
      text: '❌ Badge tidak ditemukan.'
    }, { quoted: msg })
  }

  delete badgeData.badges[badgeKey]
  delete badgeData.shop[badgeKey]

  try {
    const file =
      getBadgeFilePath(badgeKey)

    if (existsSync(file)) {
      await unlink(file)
    }
  } catch {}

  // Hapus dari inventory user
  for (const userKey of Object.keys(badgeData.owned)) {

    badgeData.owned[userKey] =
      badgeData.owned[userKey]
        .filter(key => key !== badgeKey)

    if (
      badgeData.active[userKey] === badgeKey
    ) {
      delete badgeData.active[userKey]
    }
  }

  await saveBadgeData()

  return sock.sendMessage(jid, {
    text:
      `✅ Badge *${body}* berhasil dihapus total.`
  }, { quoted: msg })
}

case 'ai': {
  if (!body?.trim()) {
    return sock.sendMessage(
      jid,
      {
        text:
          `🤖 *AI FERZEN*\n\n` +
          `Contoh:\n` +
          `${p}ai jelaskan apa itu JavaScript`
      },
      { quoted: msg }
    )
  }

  await sock.sendMessage(
    jid,
    { text: '🤖 Sedang berpikir...' },
    { quoted: msg }
  )

  try {
    const result = await askAI(body)

    if (result.error) {
      return sock.sendMessage(
        jid,
        { text: `❌ ${result.error}` },
        { quoted: msg }
      )
    }

    return sock.sendMessage(
      jid,
      { text: result.text },
      { quoted: msg }
    )

  } catch (err) {
    console.error('[AI CASE]', err)

    return sock.sendMessage(
      jid,
      { text: '❌ Terjadi kesalahan saat menghubungi AI.' },
      { quoted: msg }
    )
  }
}
break

case 'block': {
  if (!isOwner(sender)) {
    return sock.sendMessage(jid, {
      text: '❌ Fitur ini khusus owner.'
    }, { quoted: msg })
  }

  const target = getTargetJid(msg, text)

  if (!target) {
    return sock.sendMessage(jid, {
      text:
        `❌ Tag user atau masukkan nomor.\n\n` +
        `Contoh:\n${p}block @user\n` +
        `${p}block 628xxxxxxxxxx`
    }, { quoted: msg })
  }

  if (isOwner(target)) {
    return sock.sendMessage(jid, {
      text: '❌ Owner tidak bisa diblok.'
    }, { quoted: msg })
  }

  try {
    blockedUsers.add(target)

    await sock.updateBlockStatus(target, 'block')

    return sock.sendMessage(jid, {
      text:
        `🚫 Berhasil memblokir @${target.split('@')[0]}.`,
      mentions: [target]
    }, { quoted: msg })
  } catch (err) {
    blockedUsers.delete(target)

    console.error('[BLOCK ERROR]', err)

    return sock.sendMessage(jid, {
      text: '❌ Gagal memblokir user.'
    }, { quoted: msg })
  }
}


case 'unblock': {
  if (!isOwner(sender)) {
    return sock.sendMessage(jid, {
      text: '❌ Fitur ini khusus owner.'
    }, { quoted: msg })
  }

  const target = getTargetJid(msg, text)

  if (!target) {
    return sock.sendMessage(jid, {
      text:
        `❌ Tag user atau masukkan nomor.\n\n` +
        `Contoh:\n${p}unblock @user`
    }, { quoted: msg })
  }

  try {
    blockedUsers.delete(target)

    await sock.updateBlockStatus(target, 'unblock')

    return sock.sendMessage(jid, {
      text:
        `✅ Berhasil membuka blokir @${target.split('@')[0]}.`,
      mentions: [target]
    }, { quoted: msg })
  } catch (err) {
    console.error('[UNBLOCK ERROR]', err)

    return sock.sendMessage(jid, {
      text: '❌ Gagal membuka blokir user.'
    }, { quoted: msg })
  }
}


case 'blocklist': {
  if (!isOwner(sender)) {
    return sock.sendMessage(jid, {
      text: '❌ Fitur ini khusus owner.'
    }, { quoted: msg })
  }

  if (!blockedUsers.size) {
    return sock.sendMessage(jid, {
      text: '🚫 Blocklist kosong.'
    }, { quoted: msg })
  }

  const list = [...blockedUsers]
    .map((user, i) =>
      `${i + 1}. ${formatJidNumber(user)}`
    )
    .join('\n')

  return sock.sendMessage(jid, {
    text:
      `🚫 *BLOCKLIST*\n\n` +
      `${list}\n\n` +
      `Total: ${blockedUsers.size} user`
  }, { quoted: msg })
}


case 'resetwarn': {
  if (!isGrp) {
    return sock.sendMessage(jid, {
      text: '❌ Hanya untuk grup!'
    }, { quoted: msg })
  }

  if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds)) {
    return sock.sendMessage(jid, {
      text: '❌ Hanya admin!'
    }, { quoted: msg })
  }

  const context = msg.message?.extendedTextMessage?.contextInfo

  const mentioned =
    context?.mentionedJid || []

  const quotedParticipant =
    context?.participant || ''

  const targets = [
    ...mentioned,
    ...(quotedParticipant ? [quotedParticipant] : [])
  ]

  const uniqueTargets = [
    ...new Map(
      targets.map(target => [
        String(target),
        target
      ])
    ).values()
  ]

  if (!uniqueTargets.length) {
    return sock.sendMessage(jid, {
      text:
        `❌ Tag atau reply member yang warning-nya mau direset.\n\n` +
        `Contoh:\n` +
        `• ${p}resetwarn @tag\n` +
        `• Reply pesan member → ${p}resetwarn`
    }, { quoted: msg })
  }

  const cfg = groupCfg.get(jid) || {}

  if (!cfg.warns) cfg.warns = {}

  const meta = await sock.groupMetadata(jid)

  const resetList = []
  const mentions = []

  for (const candidate of uniqueTargets) {
    const phoneJid = findParticipantPhoneJid(meta, candidate)

    const targetJid = phoneJid || candidate

    const targetNum = phoneJid
      ? phoneJid.split('@')[0]
      : normalizeNum(candidate)

    if (!targetNum) continue

    const oldWarn = Number(
      cfg.warns[targetNum] || 0
    )

    delete cfg.warns[targetNum]

    resetList.push({
      jid: targetJid,
      num: targetNum,
      oldWarn
    })

    if (phoneJid) {
      mentions.push(phoneJid)
    }
  }

  if (!resetList.length) {
    return sock.sendMessage(jid, {
      text: '❌ Member tidak ditemukan.'
    }, { quoted: msg })
  }

  groupCfg.set(jid, cfg)
  await saveGroups()

  const lines = resetList.map(x =>
    `✅ @${x.num} → *0 warning* (sebelumnya ${x.oldWarn})`
  )

  return sock.sendMessage(jid, {
    text:
      `🔄 *RESET WARNING*\n\n` +
      lines.join('\n'),
    mentions
  }, { quoted: msg })
}


case 'cmdstats':
case 'commandstats': {
  if (!isOwner(sender)) {
    return sock.sendMessage(jid, {
      text: '❌ Fitur ini khusus owner.'
    }, { quoted: msg })
  }

  return sock.sendMessage(jid, {
    text:
      `📊 *COMMAND STATISTICS*\n\n` +
      `${getCommandStatsText()}\n\n` +
      `Total jenis command: ${commandStats.size}`
  }, { quoted: msg })
}


case 'inviteinfo': {
  const link = text.trim()

  if (!link) {
    return sock.sendMessage(jid, {
      text:
        `❌ Masukkan link invite grup.\n\n` +
        `Contoh:\n${p}inviteinfo https://chat.whatsapp.com/xxxxx`
    }, { quoted: msg })
  }

  const inviteCode = getInviteCode(link)

  if (!inviteCode) {
    return sock.sendMessage(jid, {
      text: '❌ Link invite WhatsApp tidak valid.'
    }, { quoted: msg })
  }

  try {
    const info = await sock.groupGetInviteInfo(inviteCode)

    const subject = info?.subject || '-'
    const owner = info?.owner
      ? formatJidNumber(info.owner)
      : '-'

    const size =
      info?.size ??
      info?.participants?.length ??
      '-'

    return sock.sendMessage(jid, {
      text:
        `🔎 *GROUP INVITE INFO*\n\n` +
        `Nama   : ${subject}\n` +
        `Owner  : ${owner}\n` +
        `Member : ${size}\n` +
        `ID     : ${info?.id || '-'}`
    }, { quoted: msg })
  } catch (err) {
    console.error('[INVITE INFO ERROR]', err)

    return sock.sendMessage(jid, {
      text:
        '❌ Tidak bisa mengambil informasi invite.\n' +
        'Link mungkin sudah kedaluwarsa atau tidak valid.'
    }, { quoted: msg })
  }
}


case 'maintenance': {
  if (!isOwner(sender)) {
    return sock.sendMessage(jid, {
      text: '❌ Fitur ini khusus owner.'
    }, { quoted: msg })
  }

  const mode = text.trim().toLowerCase()

  if (!['on', 'off'].includes(mode)) {
    return sock.sendMessage(jid, {
      text:
        `🔧 *MAINTENANCE*\n\n` +
        `Status: ${maintenanceMode ? 'ON 🔴' : 'OFF 🟢'}\n\n` +
        `Gunakan:\n` +
        `${p}maintenance on\n` +
        `${p}maintenance off`
    }, { quoted: msg })
  }

  maintenanceMode = mode === 'on'

  return sock.sendMessage(jid, {
    text:
      maintenanceMode
        ? '🔴 Maintenance mode *AKTIF*.\nUser biasa tidak dapat menggunakan bot.'
        : '🟢 Maintenance mode *NONAKTIF*.\nBot kembali normal.'
  }, { quoted: msg })
}

case 'rmvbg': {
  const quoted =
    msg.message?.extendedTextMessage?.contextInfo?.quotedMessage

  const imageMessage =
    msg.message?.imageMessage ||
    quoted?.imageMessage

  if (!imageMessage) {
    return sock.sendMessage(jid, {
      text: `❌ Kirim atau reply foto lalu ketik ${p}rmvbg`
    }, { quoted: msg })
  }

  try {
    await sock.sendMessage(jid, {
      text: '⏳ Sedang menghapus background...'
    }, { quoted: msg })

    const stream = await downloadContentFromMessage(
      imageMessage,
      'image'
    )

    const chunks = []

    for await (const chunk of stream) {
      chunks.push(chunk)
    }

    const imageBuffer = Buffer.concat(chunks)
    const result = await removeBackground(imageBuffer)

    await sock.sendMessage(jid, {
      image: result,
      mimetype: 'image/png',
      caption: '✅ Background berhasil dihapus.'
    }, { quoted: msg })

  } catch (err) {
    console.error('[RMBG_ERR]', err?.message || err)

    await sock.sendMessage(jid, {
      text: '❌ Gagal menghapus background.\nCoba lagi nanti.'
    }, { quoted: msg })
  }

  break
}

case 'tomp3':
case 'mp3': {
  const quotedMsg =
    msg.message?.extendedTextMessage?.contextInfo?.quotedMessage

  const videoMessage =
    msg.message?.videoMessage ||
    quotedMsg?.videoMessage

  if (!videoMessage) {
    return sock.sendMessage(jid, {
      text: `❌ Kirim atau reply video lalu ketik ${p}tomp3`
    }, { quoted: msg })
  }

  const tempDir = join(tmpdir(), 'ferzen-tomp3')

  await mkdir(tempDir, { recursive: true })

  const id = `tomp3_${Date.now()}_${randomInt(100000)}`
  const inputPath = join(tempDir, `${id}.mp4`)
  const outputPath = join(tempDir, `${id}.mp3`)

  try {
    await sock.sendMessage(jid, {
      text: '⏳ Sedang mengubah video menjadi MP3...'
    }, { quoted: msg })

    const stream = await downloadContentFromMessage(
      videoMessage,
      'video'
    )

    const chunks = []

    for await (const chunk of stream) {
      chunks.push(chunk)
    }

    await writeFile(inputPath, Buffer.concat(chunks))

    await convertVideoToMp3(inputPath, outputPath)

    if (!existsSync(outputPath)) {
      throw new Error('File MP3 tidak ditemukan')
    }

    await sock.sendMessage(jid, {
      audio: {
        url: outputPath
      },
      mimetype: 'audio/mpeg',
      fileName: 'Ferzen-MP3.mp3',
      ptt: false
    }, { quoted: msg })

  } catch (err) {
    console.error('[TOMP3_ERR]', err?.message || err)

    await sock.sendMessage(jid, {
      text: '❌ Gagal mengubah video menjadi MP3.'
    }, { quoted: msg })

  } finally {
    try {
      if (existsSync(inputPath)) await unlink(inputPath)
      if (existsSync(outputPath)) await unlink(outputPath)
    } catch {}
  }

  break
}

      case 'menu': {
  const txt = getMenuText({ sender, pushName })

  try {
    // 🖼️ Kirim PP bot + menu TERLEBIH DAHULU
    try {
      const buf = await fetchPP(sock, sock.user.id)

      await sock.sendMessage(
        jid,
        { image: buf, caption: txt },
        { quoted: msg }
      )
    } catch {
      await sock.sendMessage(
        jid,
        { text: txt },
        { quoted: msg }
      )
    }

    // 🎵 Setelah menu terkirim, baru kirim audio Dandelions
    const audioPath = './media/dandelions.mp3'

    return sock.sendMessage(
      jid,
      {
        audio: { url: audioPath },
        mimetype: 'audio/mpeg',
        fileName: 'Dandelions.mp3'
      },
      { quoted: msg }
    )

  } catch (err) {
    console.error('[MENU AUDIO]', err)

    // Kalau audio gagal, menu tetap sudah terkirim
    return
  }
}

      case 'ping': {
        const t = Date.now()
        await sock.sendMessage(jid, { text: '🏓 Mengukur...' }, { quoted: msg })
        return sock.sendMessage(jid, { text: `🏓 *Pong!*\n⚡ Latensi: *${Date.now()-t} ms*\n🟢 Status: Online` }, { quoted: msg })
      }

      case 'brat': {
        if (!body) {
          return sock.sendMessage(jid, {
            text: `📝 Contoh: ${p}brat halo bro`
          }, { quoted: msg })
        }

        try {
          const brat = await generateBrat(body)

          return sock.sendMessage(jid, {
            sticker: brat
          }, { quoted: msg })

        } catch (err) {
          console.error('[BRAT_ERR]', err)
          return sock.sendMessage(jid, {
            text: '❌ Gagal membuat sticker Brat.'
          }, { quoted: msg })
        }
      }

      case 'speed':
        return sock.sendMessage(jid, { text: `⚡ *Speed Test*\n\nPing: aktif\nRuntime: ${formatUptime()}\nRAM: ${(process.memoryUsage().rss / 1024 / 1024).toFixed(1)} MB` }, { quoted: msg })

      case 'runtime': {
        const mb = (process.memoryUsage().rss/1024/1024).toFixed(1)
        return sock.sendMessage(jid, {
          text: `╭━━━━━━━━━━━━━━━━━╮\n┃  ⚙️ *SERVER STATUS*  ┃\n╰━━━━━━━━━━━━━━━━━╯\n\n🕐 Uptime   · ${formatUptime()}\n💾 RAM      · ${mb} MB\n👥 Users    · ${userDB.size}\n👥 Groups   · ${knownGroups.size}\n🧾 Commands · ${totalCommands()}\n🎮 Games    · ${gameMap.size}\n🟢 Status   · Online`
        }, { quoted: msg })
      }

      case 'owner': {
        const botNum = sock.user?.id?.split(':')[0] || 'unknown'
        const ownerName = config.ownerName || 'Owner'
        const ownerLines = ownerList.map((o, i) => `  ${i+1}. wa.me/${o}`).join('\n')
        const txt =
`╭━━━━━━━━━━━━━━━━━━╮
┃   👑 *INFO OWNER*   ┃
╰━━━━━━━━━━━━━━━━━━╯

🤖 *Bot*
  wa.me/${botNum}

 👑 *${ownerName}*
${ownerLines}

_Ferzen-Md Lite ⚡_`
        try {
          const buf = await fetchPP(sock, ownerList[0] + '@s.whatsapp.net')
          return sock.sendMessage(jid, { image: buf, caption: txt }, { quoted: msg })
        } catch { return sock.sendMessage(jid, { text: txt }, { quoted: msg }) }
      }

      case 'ownerinfo': {
        const botNum = sock.user?.id?.split(':')[0] || 'unknown'
        return sock.sendMessage(jid, {
          text: `👑 *OWNER INFO*\n\nBot: wa.me/${botNum}\nNama: ${config.ownerName || 'Owner'}\nNomor: ${ownerList.map(x => `wa.me/${x}`).join(', ')}\n\n∞ Koin · ∞ Kredit\nStatus · Owner`,
        }, { quoted: msg })
      }

      case 'rulesbot':
        return sock.sendMessage(jid, { text: `📜 *RULES*\n\n${config.rulesText}\n\n• Gunakan command sesuai kebutuhan\n• Jangan kirim konten berbahaya\n• Hormati privasi dan anggota lain` }, { quoted: msg })

      case 'donasi':
        return sock.sendMessage(jid, { text: `💛 *DONASI*\n\n${config.donationText}\n\nHubungi owner melalui ${p}ownerinfo untuk detail dukungan.` }, { quoted: msg })

      case 'feedback':
        return sock.sendMessage(jid, { text: `💬 *FEEDBACK*\n\nKirim saran atau laporan bug ke owner:\n${p}ownerinfo\n\nTerima kasih sudah membantu meningkatkan bot.` }, { quoted: msg })

      case 'afk': {
        const u = getUserData(sender)
        u.afk = body.slice(0, 120) || 'sedang tidak tersedia'
        scheduleSaveUsers()
        return sock.sendMessage(jid, { text: `💤 Status AFK aktif.\nAlasan: ${u.afk}` }, { quoted: msg })
      }

      case 'avatar': {
        const target = msg.message?.extendedTextMessage?.contextInfo?.mentionedJid?.[0]
          || msg.message?.extendedTextMessage?.contextInfo?.participant || sender
        try {
          const buf = await fetchPP(sock, target)
          return sock.sendMessage(jid, { image: buf, caption: `🖼️ Avatar @${target.split('@')[0]}`, mentions: [target] }, { quoted: msg })
        } catch {
          return sock.sendMessage(jid, { text: '❌ Foto profil tidak tersedia atau bersifat privat.' }, { quoted: msg })
        }
      }

      case 'tagme':
        return sock.sendMessage(jid, { text: `@${senderNum}`, mentions: [sender] }, { quoted: msg })

      case 'quote':
        return sock.sendMessage(jid, { text: `💬 “${body || 'Tetap melangkah, satu langkah kecil tetap berarti.'}”\n\n— ${pushName || senderNum}` }, { quoted: msg })

      case 'fakta':
        return sock.sendMessage(jid, { text: `🧠 *Fakta hari ini*\n\n${randomChoice(['Gurita memiliki tiga jantung.', 'Lebah bisa mengenali wajah manusia.', 'Pisang secara botani termasuk buah beri.'])}` }, { quoted: msg })

      case 'katabijak':
        return sock.sendMessage(jid, { text: `🌱 *Kata bijak*\n\n${randomChoice(['Konsistensi kecil mengalahkan niat besar yang tidak dimulai.', 'Prosesmu tidak harus cepat, tetapi harus terus berjalan.', 'Jadilah alasan seseorang merasa hari ini lebih ringan.'])}` }, { quoted: msg })

      case 'password': {
        const length = Math.min(32, Math.max(6, parseInt(body) || 12))
        const chars = 'ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz23456789!@#$%'
        let result = ''
        for (let i = 0; i < length; i++) result += chars[randomInt(chars.length)]
        return sock.sendMessage(jid, { text: `🔐 *Password acak*\n\n\`${result}\`\n\nSimpan dengan aman dan jangan bagikan di chat publik.` }, { quoted: msg })
      }

      case 'reverse':
        return sock.sendMessage(jid, { text: body ? body.split('').reverse().join('') : `Contoh: ${p}reverse Ferzen` }, { quoted: msg })

      case 'fliptext':
        return sock.sendMessage(jid, { text: body ? flipText(body) : `Contoh: ${p}fliptext halo` }, { quoted: msg })

      case 'say':
        return sock.sendMessage(jid, { text: body || `Contoh: ${p}say pesan` }, { quoted: msg })

      case 'count':
        return sock.sendMessage(jid, { text: `🔢 Jumlah karakter: ${(body || '').length}\nJumlah kata: ${(body.trim() ? body.trim().split(/\s+/) : []).length}` }, { quoted: msg })

      case 'cekumur':
        return sock.sendMessage(jid, { text: `🎂 ${body ? `Jika tahun lahir ${body}, perkiraan umurmu ${new Date().getFullYear() - parseInt(body)} tahun.` : `Contoh: ${p}cekumur 2000`}` }, { quoted: msg })

      case 'cekzodiak': {
        const date = body.match(/^(\d{1,2})[/-](\d{1,2})/)
        if (!date) return sock.sendMessage(jid, { text: `Contoh: ${p}cekzodiak 17/8` }, { quoted: msg })
        const day = Number(date[1]), month = Number(date[2])
        const signs = [[20,'Capricorn'],[19,'Aquarius'],[20,'Pisces'],[20,'Aries'],[21,'Taurus'],[21,'Gemini'],[23,'Cancer'],[23,'Leo'],[23,'Virgo'],[23,'Libra'],[22,'Scorpio'],[22,'Sagittarius'],[32,'Capricorn']]
        const idx = month === 1 ? (day < 20 ? 0 : 1) : month === 2 ? (day < 19 ? 1 : 2) : month === 3 ? (day < 20 ? 2 : 3) : month === 4 ? (day < 21 ? 3 : 4) : month === 5 ? (day < 21 ? 4 : 5) : month === 6 ? (day < 21 ? 5 : 6) : month === 7 ? (day < 23 ? 6 : 7) : month === 8 ? (day < 23 ? 7 : 8) : month === 9 ? (day < 23 ? 8 : 9) : month === 10 ? (day < 23 ? 9 : 10) : month === 11 ? (day < 22 ? 10 : 11) : month === 12 ? (day < 22 ? 11 : 0) : -1
        return sock.sendMessage(jid, { text: idx < 0 ? '❌ Tanggal tidak valid.' : `♈ *Zodiakmu: ${signs[idx][1]}*` }, { quoted: msg })
      }

      case 'daily': {
        const u = getUserData(sender)
        const today = todayKey()
        if (u.lastDaily === today) return sock.sendMessage(jid, { text: '⏳ Daily reward sudah diambil hari ini. Kembali besok!' }, { quoted: msg })
        u.lastDaily = today
        const reward = 5
        const total = addCoins(sender, reward)
        scheduleSaveUsers()
        return sock.sendMessage(jid, { text: `🎁 *Daily Reward*\n\n🪙 +${reward} koin\nTotal koin: *${total}*\n\nBonus login harian juga aktif setiap hari kamu memakai command.` }, { quoted: msg })
      }

      case 'leaderboard': {
  try {
    const users = [...userDB.entries()]
      .map(([num, user]) => {
        const cleanNum = String(num)
          .replace(/[^0-9]/g, '')

        const jidUser = `${cleanNum}@s.whatsapp.net`
        const owner = isOwner(jidUser)

        return {
          num: cleanNum,
          owner,
          nick: user.nick || cleanNum || 'User',
          level: Number(user.level) || 1,
          xp: Number(user.xp) || 0,
          coins: Number(user.coins) || 0,
          credits: Number(user.credits) || 0
        }
      })
      .sort((a, b) => {

        // 👑 OWNER SELALU DI ATAS
        if (a.owner && !b.owner) return -1
        if (!a.owner && b.owner) return 1

        // 📊 USER BIASA:
        // 1. Koin
        // 2. Kredit
        // 3. Level
        // 4. EXP
        if (b.coins !== a.coins) {
          return b.coins - a.coins
        }

        if (b.credits !== a.credits) {
          return b.credits - a.credits
        }

        if (b.level !== a.level) {
          return b.level - a.level
        }

        return b.xp - a.xp
      })

    if (!users.length) {
      return sock.sendMessage(
        jid,
        {
          text: '📊 Belum ada data leaderboard.'
        },
        { quoted: msg }
      )
    }

    const top = users.slice(0, 10)

    const lines = top.map((u, i) => {

      const rank =
        i === 0 ? '🥇' :
        i === 1 ? '🥈' :
        i === 2 ? '🥉' :
        `#${i + 1}`

      return `${rank} *${u.nick}*
   📱 +${u.num}
   ⭐ Lv.${u.level} · ✨ ${u.xp} XP
   🪙 ${u.owner ? '∞' : u.coins} · 💳 ${u.owner ? '∞' : u.credits}`
    }).join('\n\n')

    const txt =
`╭━━━━━━━━━━━━━━━━━━━━╮
┃   🏆 *LEADERBOARD*   ┃
╰━━━━━━━━━━━━━━━━━━━━╯

${lines}

━━━━━━━━━━━━━━━━━━━━
👑 Owner selalu #1
📊 Ranking: 🪙 Koin → 💳 Kredit → ⭐ Level → ✨ EXP`

    return sock.sendMessage(
      jid,
      { text: txt },
      { quoted: msg }
    )

  } catch (err) {
    console.error('[LEADERBOARD ERROR]', err)

    return sock.sendMessage(
      jid,
      {
        text: '❌ Gagal mengambil leaderboard.'
      },
      { quoted: msg }
    )
  }
}

      case 'today':
      case 'time':
        return sock.sendMessage(jid, { text: `🗓️ *Waktu sekarang*\n\n${getJakartaTime()}\nZona waktu: Asia/Jakarta` }, { quoted: msg })

      case 'info':
      case 'infogc': {
        if (isGrp) {
          const meta = await sock.groupMetadata(jid)
          const admins = meta.participants.filter(x => x.admin).map(x => `@${x.id.split('@')[0]}`).join(' ')
          const groupCfgText = groupConfigText(cfg)
          return sock.sendMessage(jid, {
            text: `╭━━━━━━━━━━━━━━━━━━━━━╮\n┃     📋 *INFO GRUP*     ┃\n╰━━━━━━━━━━━━━━━━━━━━━╯\n\n📌 Nama    · ${meta.subject}\n👥 Anggota · ${meta.participants.length}\n📅 Dibuat  · ${new Date(meta.creation * 1000).toLocaleDateString('id-ID')}\n🔒 Deskripsi:\n${meta.desc || '_Tidak ada deskripsi_'}\n\n👑 Admin:\n${admins || '_-_'}\n\n⚙️ *Pengaturan*\n${groupCfgText}`,
            mentions: meta.participants.filter(x => x.admin).map(x => x.id),
          }, { quoted: msg })
        }
        return sock.sendMessage(jid, {
          text: `ℹ️ *BOT INFO*\n\n🤖 ${config.botName} v${config.version}\n🟢 Online\n🕐 Runtime: ${formatUptime()}\n⚡ Ping: aktif\n💾 RAM: ${(process.memoryUsage().rss / 1024 / 1024).toFixed(1)} MB\n👤 Users: ${userDB.size}\n👥 Groups: ${knownGroups.size}\n🧾 Total command: ${totalCommands()}`,
        }, { quoted: msg })
      }

      case 'profil': {
  try {

    await ensureBadgeData()

    // ── TARGET ──────────────────────────────────────────────

    const context =
      msg.message?.extendedTextMessage?.contextInfo ||
      msg.message?.imageMessage?.contextInfo ||
      msg.message?.videoMessage?.contextInfo ||
      {}

    const mentionedJid =
      context.mentionedJid?.[0] || ''

    const quotedPart =
      context.participant || ''

    let target =
      mentionedJid ||
      quotedPart ||
      sender

    let targetPhoneJid =
      getPhoneJid(target)

    if (!targetPhoneJid && isGrp) {
      try {
        const meta =
          await sock.groupMetadata(jid)

        targetPhoneJid =
          findParticipantPhoneJid(
            meta,
            target
          ) || ''
      } catch {}
    }

    const userKey =
      targetPhoneJid || target

    const u =
      getUserData(userKey)

    // ── NOMOR ───────────────────────────────────────────────

    let targetNum =
      getDisplayNumber(targetPhoneJid)

    if (!targetNum) {
      const rawTarget =
        String(target || '')

      if (!rawTarget.endsWith('@lid')) {
        const digits =
          rawTarget.replace(/[^0-9]/g, '')

        if (digits.length >= 8) {
          targetNum = `+${digits}`
        }
      }
    }

    // ── NAMA ────────────────────────────────────────────────

    const nick =
      u.nick ||
      (target === sender ? pushName : '') ||
      (targetNum
        ? targetNum.replace('+', '')
        : 'User')

    // ── OWNER ───────────────────────────────────────────────

    const ownerCheck =
      targetPhoneJid ||
      target

    const ownerUser =
      isOwner(ownerCheck)

    // ── DATA ────────────────────────────────────────────────

    const games =
      u.games || {
        played: 0,
        wins: 0,
        losses: 0
      }

    const level =
      Number(u.level) || 1

    const xp =
      Number(u.xp) || 0

    const coins =
      Number(u.coins) || 0

    const credits =
      Number(u.credits) || 0

    const status =
      ownerUser
        ? '👑 Owner'
        : getStatus(ownerCheck)

// ── PP ────────────────────────────────────────────────────

let ppBuffer = null

try {

  const ppTarget =
    targetPhoneJid ||
    (target === sender ? sender : '')

  if (ppTarget) {

    ppBuffer =
      await getProfileImageBuffer(
        sock,
        ppTarget
      )
  }

} catch (err) {

  console.error(
    '[PROFILE PP ERROR]',
    err?.message || err
  )
}

    // ── BADGE ───────────────────────────────────────────────
let badgeBuffer = null
let activeBadge = null

if (!ownerUser) {

  activeBadge =
    getActiveBadge(userKey)

  if (activeBadge) {

    const badgeKey =
      normalizeBadgeName(
        activeBadge.key ||
        activeBadge.name
      )

    badgeBuffer =
      await getBadgeImage(
        badgeKey
      )
  }
}

    // Owner tetap bisa punya badge kalau suatu saat diberikan,
    // tapi untuk sekarang Owner menggunakan status Owner.

    const card =
      await createProfileCard({
        profileBuffer: ppBuffer,
        badgeBuffer,

        name: nick,
        number: targetNum || 'Tidak tersedia',

        level,
        xp,

        coins:
          ownerUser
            ? '∞'
            : coins,

        credits:
          ownerUser
            ? '∞'
            : credits,

        games:
          Number(games.played) || 0,

        status
      })

    return sock.sendMessage(
      jid,
      {
        image: card,
        caption:
  activeBadge
    ? `🏅 Badge aktif: *${activeBadge.name || '-'}*`
    : `🏅 Badge aktif: *Belum ada*`
      },
      { quoted: msg }
    )

  } catch (err) {

    console.error(
      '[PROFILE BADGE ERROR]',
      err?.message || err
    )

    return sock.sendMessage(
      jid,
      {
        text:
          '❌ Gagal membuat profile card.'
      },
      { quoted: msg }
    )
  }
}

      case 'calc': {
        if (!body) return sock.sendMessage(jid, { text: `🧮 Contoh: ${p}calc 25 * 4 + 10` }, { quoted: msg })
        const result = safeCalc(body)
        if (result === null) return sock.sendMessage(jid, { text: '❌ Ekspresi tidak valid.\nContoh: .calc 10 * (5 + 3)' }, { quoted: msg })
        return sock.sendMessage(jid, { text: `🧮 *Kalkulator*\n\n  ${body}\n  = *${result}*` }, { quoted: msg })
      }

      case 'flip': {
        const hasil = Math.random() < 0.5 ? '🪙 *HEADS!*' : '🥈 *TAILS!*'
        return sock.sendMessage(jid, { text: `🪙 *Lempar Koin*\n\nHasilnya... ${hasil}` }, { quoted: msg })
      }

      case 'dice': {
        const maks  = parseInt(body) || 6
        const valid = maks >= 2 && maks <= 1000
        const angka = randomInt(1, (valid ? maks : 6) + 1)
        return sock.sendMessage(jid, { text: `🎲 *Lempar Dadu* (1-${valid ? maks : 6})\n\nHasilnya... *${angka}*` }, { quoted: msg })
      }

      case 'family100': {
        const key = `family100:${jid}`
        if (gameMap.has(key)) {
          const game = gameMap.get(key)
          return sock.sendMessage(jid, { text: `👨‍👩‍👧‍👦 *FAMILY 100*\n\n${game.question}\nJawaban ditemukan: ${game.found.length}/${game.answers.length}` }, { quoted: msg })
        }
        gameMap.set(key, { ...FAMILY_100, found: [], start: Date.now() })
        return sock.sendMessage(jid, { text: `👨‍👩‍👧‍👦 *FAMILY 100*\n\n${FAMILY_100.question}\nJawab bersama-sama! (${FAMILY_100.answers.length} jawaban)` }, { quoted: msg })
      }

      case 'truth':
        recordGame(sender, '')
        return sock.sendMessage(jid, { text: `💬 *TRUTH*\n\n${randomChoice(TRUTH_PROMPTS)}` }, { quoted: msg })

      case 'dare':
        recordGame(sender, '')
        return sock.sendMessage(jid, { text: `🎯 *DARE*\n\n${randomChoice(DARE_PROMPTS)}` }, { quoted: msg })

      case 'wouldyourather':
        recordGame(sender, '')
        return sock.sendMessage(jid, { text: `🤔 *WOULD YOU RATHER*\n\n${randomChoice(['Punya waktu luang tanpa uang atau uang tanpa waktu?', 'Bisa terbang atau bisa menghilang?', 'Tinggal di pantai atau di pegunungan?'])}` }, { quoted: msg })

      case 'spin':
      case 'luck':
        recordGame(sender, '')
        return sock.sendMessage(jid, { text: `🎡 *${cmd.toUpperCase()}*\n\nHasil: *${randomChoice(['Sangat beruntung 🍀', 'Cukup beruntung ✨', 'Coba lagi nanti 🎲'])}*` }, { quoted: msg })

      case 'coinflip':
        recordGame(sender, '')
        return sock.sendMessage(jid, { text: `🪙 Hasil coin flip: *${randomChoice(['HEADS', 'TAILS'])}*` }, { quoted: msg })

      case 'math': {
        const expression = body || `${randomInt(2, 20)} + ${randomInt(2, 20)}`
        const result = safeCalc(expression)
        if (result === null) return sock.sendMessage(jid, { text: `Contoh: ${p}math 12 * 3` }, { quoted: msg })
        const key = `guess:${jid}:${sender}`
        gameMap.set(key, { answer: String(result), question: expression, level: 'medium', start: Date.now() })
        return sock.sendMessage(jid, { text: `🧠 *MATH*\n\nBerapa hasil: *${expression}*?` }, { quoted: msg })
      }

      case 'tebakkata':
      case 'tebakgambar':
      case 'tebaklogo':
      case 'tebaknegara':
      case 'tebakemoji':
      case 'tebakfilm':
      case 'tebakhero':
      case 'tebakml':
      case 'tebakhok':
      case 'tebakbuah':
      case 'tebakhewan':
      case 'tebakbendera':
      case 'tebakkalimat':
      case 'tebaklirik':
      case 'susunkata':
      case 'siapakahaku':
      case 'caklontong':
      case 'hangman':
      case 'asahotak': {
        const active = `guess:${jid}:${sender}`
        if (gameMap.has(active)) return sock.sendMessage(jid, { text: '🎮 Game kamu masih berjalan. Jawab game sebelumnya dulu.' }, { quoted: msg })
        const game = startLightGame(jid, sender, cmd)
        setTimeout(() => {
          const current = gameMap.get(game.key)
          if (current?.start === undefined || Date.now() - current.start < 55_000) return
          gameMap.delete(game.key)
          recordGame(sender, 'loss')
        }, 60_000)
        return sock.sendMessage(jid, { text: `🎮 *${cmd.toUpperCase()}*\n\n${game.question}\n\n⏱️ Jawab dalam 60 detik\n🏆 Level: ${game.level}` }, { quoted: msg })
      }

      // ── GRUP & MODERASI ─────────────────────────────────────────────────────

case 'pin':
case 'unpin': {
  if (!isGrp) {
    return sock.sendMessage(jid, {
      text: '❌ Hanya untuk grup!'
    }, { quoted: msg })
  }

  if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds)) {
    return sock.sendMessage(jid, {
      text: '❌ Kamu bukan admin!'
    }, { quoted: msg })
  }

  if (!await isBotAdmin(sock, jid)) {
    return sock.sendMessage(jid, {
      text: '❌ Bot harus menjadi admin!'
    }, { quoted: msg })
  }

  const context = msg.message?.extendedTextMessage?.contextInfo

  if (!context?.stanzaId) {
    return sock.sendMessage(jid, {
      text:
        `❌ Reply pesan yang mau di-${cmd === 'pin' ? 'pin' : 'unpin'}.\n\n` +
        `Contoh: reply pesan → ${p}${cmd}`
    }, { quoted: msg })
  }

  // Buat key pesan yang di-reply berdasarkan context WhatsApp
  const targetKey = {
    remoteJid: jid,
    id: context.stanzaId,
    fromMe: context.participant
      ? false
      : false
  }

  // Kalau pesan yang direply punya participant, masukkan ke key
  if (context.participant) {
    targetKey.participant = context.participant
  }

  try {
    await sock.sendMessage(jid, {
      pin: {
        type: cmd === 'pin' ? 1 : 2,
        time: cmd === 'pin' ? 86400 : 0,
        key: targetKey
      }
    })

    return sock.sendMessage(jid, {
      text: cmd === 'pin'
        ? '📌 Pesan berhasil dipin selama 24 jam.'
        : '📌 Pesan berhasil di-unpin.'
    }, { quoted: msg })

  } catch (err) {
    console.error(`[${cmd.toUpperCase()}_ERR]`, err?.stack || err)

    return sock.sendMessage(jid, {
      text:
        `❌ Gagal ${cmd === 'pin' ? 'mem-pin' : 'meng-unpin'} pesan.\n\n` +
        `${err?.message || 'Unknown error'}`
    }, { quoted: msg })
  }
}

case 'setgrouprules': {
  if (!isGrp) {
    return sock.sendMessage(jid, {
      text: '❌ Hanya untuk grup!'
    }, { quoted: msg })
  }

  if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds)) {
    return sock.sendMessage(jid, {
      text: '❌ Hanya admin!'
    }, { quoted: msg })
  }

  const cfg = groupSettings(jid)

  if (!body || body.toLowerCase() === 'off') {
    delete cfg.rules
    groupCfg.set(jid, cfg)
    await saveGroups()

    return sock.sendMessage(jid, {
      text: '✅ Rules grup berhasil dihapus.'
    }, { quoted: msg })
  }

  cfg.rules = body.trim()

  groupCfg.set(jid, cfg)
  await saveGroups()

  return sock.sendMessage(jid, {
    text: `✅ Rules grup berhasil disimpan.\n\n📜 ${cfg.rules}`
  }, { quoted: msg })
}


case 'grouprules': {
  if (!isGrp) {
    return sock.sendMessage(jid, {
      text: '❌ Hanya untuk grup!'
    }, { quoted: msg })
  }

  const cfg = groupSettings(jid)

  if (!cfg.rules) {
    return sock.sendMessage(jid, {
      text: `📜 Rules belum diatur.\n\nAdmin bisa menggunakan:\n${p}setrules isi rules`
    }, { quoted: msg })
  }

  return sock.sendMessage(jid, {
    text: `📜 *RULES GRUP*\n\n${cfg.rules}`
  }, { quoted: msg })
}

case 'mute':
case 'unmute': {
  if (!isGrp) {
    return sock.sendMessage(jid, {
      text: '❌ Hanya untuk grup!'
    }, { quoted: msg })
  }

  if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds)) {
    return sock.sendMessage(jid, {
      text: '❌ Hanya admin!'
    }, { quoted: msg })
  }

  const mentioned =
    msg.message?.extendedTextMessage?.contextInfo?.mentionedJid || []

  if (!mentioned.length) {
    return sock.sendMessage(jid, {
      text: `❌ Tag member.\n\nContoh:\n${p}${cmd} @tag`
    }, { quoted: msg })
  }

  const cfg = groupSettings(jid)

  if (!Array.isArray(cfg.muted)) cfg.muted = []

  const botNum = normalizeNum(sock.user?.id || '')
  let success = 0
  let skipped = 0

  for (const target of mentioned) {
    const num = normalizeNum(target)

    if (!num) continue

    // Owner bot dan bot tidak bisa di-mute
    if (num === botNum || isOwner(target)) {
      skipped++
      continue
    }

    if (cmd === 'mute') {
      if (!cfg.muted.includes(num)) {
        cfg.muted.push(num)
      }
      success++
    } else {
      if (cfg.muted.includes(num)) {
        cfg.muted = cfg.muted.filter(x => x !== num)
      }
      success++
    }
  }

  groupCfg.set(jid, cfg)
  await saveGroups()

  let result = cmd === 'mute'
    ? `🔇 Berhasil mute ${success} member.`
    : `🔊 Berhasil unmute ${success} member.`

  if (skipped) {
    result += `\n⚠️ ${skipped} target dilewati (bot/owner).`
  }

  return sock.sendMessage(jid, {
    text: result
  }, { quoted: msg })
}

case 'avo': {
  const context = msg.message?.extendedTextMessage?.contextInfo
  const qm = context?.quotedMessage

  if (!qm) {
    return sock.sendMessage(jid, {
      text: `❌ Balas pesan *View Once* dengan ${p}avo`
    }, { quoted: msg })
  }

  // Ambil media View Once dari pesan yang direply
  const media =
    qm.imageMessage ||
    qm.videoMessage

  if (!media) {
    return sock.sendMessage(jid, {
      text: `❌ Pesan yang dibalas bukan foto/video View Once.`
    }, { quoted: msg })
  }

  try {
    const isImage = !!qm.imageMessage
    const isVideo = !!qm.videoMessage

    // Pastikan memang ditandai View Once
    if (!media.viewOnce) {
      return sock.sendMessage(jid, {
        text: `❌ Itu bukan media View Once.`
      }, { quoted: msg })
    }

    const mediaType = isImage ? 'image' : isVideo ? 'video' : null

    if (!mediaType) {
      return sock.sendMessage(jid, {
        text: '❌ Jenis media tidak didukung.'
      }, { quoted: msg })
    }

    const stream = await downloadContentFromMessage(
      media,
      mediaType
    )

    const chunks = []

    for await (const chunk of stream) {
      chunks.push(chunk)
    }

    const buffer = Buffer.concat(chunks)

    if (!buffer.length) {
      throw new Error('Buffer View Once kosong')
    }

    if (isImage) {
      return sock.sendMessage(jid, {
        image: buffer,
        caption: media.caption || ''
      }, { quoted: msg })
    }

    return sock.sendMessage(jid, {
      video: buffer,
      caption: media.caption || '',
      mimetype: media.mimetype || 'video/mp4'
    }, { quoted: msg })

  } catch (err) {
    console.error('[AVO_ERR]', err?.message || err)

    return sock.sendMessage(jid, {
      text: '❌ Gagal membuka View Once.'
    }, { quoted: msg })
  }
}

case 'setpp': {
  if (!isGrp) {
    return sock.sendMessage(jid, {
      text: '❌ Hanya untuk grup!'
    }, { quoted: msg })
  }

  if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds)) {
    return sock.sendMessage(jid, {
      text: '❌ Hanya admin!'
    }, { quoted: msg })
  }

  if (!await isBotAdmin(sock, jid)) {
    return sock.sendMessage(jid, {
      text: '❌ Bot harus menjadi admin.'
    }, { quoted: msg })
  }

  const qm = msg.message?.extendedTextMessage?.contextInfo?.quotedMessage

  const imageMsg = msg.message?.imageMessage || qm?.imageMessage

  if (!imageMsg) {
    return sock.sendMessage(jid, {
      text: `❌ Kirim atau balas foto dengan *${p}setpp*`
    }, { quoted: msg })
  }

  try {
    const mediaMessage = msg.message?.imageMessage
      ? msg
      : { message: qm, key: msg.key }

    const dl = await downloadMedia(mediaMessage)

    if (!dl?.buffer) {
      return sock.sendMessage(jid, {
        text: '❌ Gagal mengambil foto.'
      }, { quoted: msg })
    }

    await sock.updateProfilePicture(jid, dl.buffer)

    return sock.sendMessage(jid, {
      text: '✅ Foto profil grup berhasil diubah.'
    }, { quoted: msg })

  } catch (err) {
    console.error('[SETPP_ERR]', err?.message || err)

    return sock.sendMessage(jid, {
      text: '❌ Gagal mengubah foto profil grup.'
    }, { quoted: msg })
  }
}


case 'setbiogrup': {
  if (!isGrp) {
    return sock.sendMessage(jid, {
      text: '❌ Hanya untuk grup!'
    }, { quoted: msg })
  }

  if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds)) {
    return sock.sendMessage(jid, {
      text: '❌ Hanya admin!'
    }, { quoted: msg })
  }

  if (!await isBotAdmin(sock, jid)) {
    return sock.sendMessage(jid, {
      text: '❌ Bot harus menjadi admin.'
    }, { quoted: msg })
  }

  if (!body) {
    return sock.sendMessage(jid, {
      text: `❌ Masukkan deskripsi grup.\n\nContoh:\n${p}setbiogrup Grup khusus mabar`
    }, { quoted: msg })
  }

  try {
    await sock.groupUpdateDescription(jid, body.trim())

    return sock.sendMessage(jid, {
      text: `✅ *Deskripsi grup berhasil diubah!*\n\n📝 ${body.trim()}`
    }, { quoted: msg })

  } catch (err) {
    console.error('[SETBIOGRUP_ERR]', err?.message || err)

    return sock.sendMessage(jid, {
      text: '❌ Gagal mengubah deskripsi grup.'
    }, { quoted: msg })
  }
}

case 'warnlist': {
  if (!isGrp) {
    return sock.sendMessage(
      jid,
      { text: '❌ Hanya untuk grup!' },
      { quoted: msg }
    )
  }

  const senderJid = sender || senderIds?.[0]

  if (
    !await isSenderAdmin(sock, jid, senderIds) &&
    !isOwner(senderJid)
  ) {
    return sock.sendMessage(
      jid,
      { text: '❌ Hanya admin!' },
      { quoted: msg }
    )
  }

  const cfg = groupCfg.get(jid) || {}
  const warns = cfg.warns || {}

  const limit =
    Number(cfg.warnLimit) > 0
      ? Number(cfg.warnLimit)
      : 3

  const entries = Object.entries(warns)
    .filter(([num, count]) => Number(count) > 0)
    .sort((a, b) => Number(b[1]) - Number(a[1]))

  if (!entries.length) {
    return sock.sendMessage(
      jid,
      {
        text:
`🛡️ *WARN LIST*

Tidak ada member yang sedang memiliki warning.

📌 Batas warning: *${limit}*`
      },
      { quoted: msg }
    )
  }

  const lines = []
  const mentions = []

  for (let i = 0; i < entries.length; i++) {
    const [storedNum, count] = entries[i]

    // Ambil hanya angka dari key database
    const number = String(storedNum)
      .replace(/\D/g, '')

    if (!number) continue

    const phoneJid = `${number}@s.whatsapp.net`

    lines.push(
      `${i + 1}. @${number} — *${count}/${limit}*`
    )

    mentions.push(phoneJid)
  }

  return sock.sendMessage(
    jid,
    {
      text:
`🛡️ *WARN LIST*

${lines.join('\n')}

📌 Batas warning: *${limit}*`,
      mentions
    },
    { quoted: msg }
  )
}

case 'warn': {
  if (!isGrp) {
    return sock.sendMessage(jid, {
      text: '❌ Hanya untuk grup!'
    }, { quoted: msg })
  }

  if (
    !await isSenderAdmin(sock, jid, senderIds) &&
    !isOwner(senderIds)
  ) {
    return sock.sendMessage(jid, {
      text: '❌ Hanya admin!'
    }, { quoted: msg })
  }

  const contextInfo =
    msg.message?.extendedTextMessage?.contextInfo ||
    msg.message?.imageMessage?.contextInfo ||
    msg.message?.videoMessage?.contextInfo ||
    msg.message?.documentMessage?.contextInfo ||
    {}

  const mentioned = contextInfo.mentionedJid || []

  const quotedParticipant =
    contextInfo.participantPn ||
    contextInfo.participant ||
    contextInfo.remoteJidAlt ||
    ''

  const targets = [...new Set([
    ...mentioned,
    ...(quotedParticipant ? [quotedParticipant] : [])
  ])]

  if (!targets.length) {
    return sock.sendMessage(jid, {
      text:
`❌ Tag atau reply member yang mau diberi warning.

Contoh:
${p}warn @tag

Atau reply pesan member lalu ketik:
${p}warn`
    }, { quoted: msg })
  }

  const cfg = groupCfg.get(jid) || {}

  if (!cfg.warns) cfg.warns = {}

  const limit =
    Number(cfg.warnLimit) > 0
      ? Number(cfg.warnLimit)
      : 3

  const meta = await sock.groupMetadata(jid)

  for (const candidate of targets) {

    // ── Cari participant asli di metadata grup ──
    const participant = meta.participants.find(member =>
      participantCandidates(member).some(id =>
        identitiesMatch(id, candidate)
      )
    )

    if (!participant) {
      console.log('[WARN] Participant tidak ditemukan:', candidate)

      continue
    }

    // ── JID untuk operasi grup / kick ──
    const targetJid =
      participant.id ||
      participant.jid ||
      candidate

    // ── Cari PHONE JID asli, bukan LID ──
    const phoneJid =
      findParticipantPhoneJid(meta, candidate) ||
      findParticipantPhoneJid(meta, targetJid) ||
      getPhoneJid(participant.phoneNumber) ||
      getPhoneJid(participant.pn)

    // Kalau tidak menemukan nomor asli, jangan simpan ID acak
    if (!phoneJid) {
      console.log(
        '[WARN] Phone JID tidak ditemukan:',
        candidate,
        participant
      )

      await sock.sendMessage(jid, {
        text:
`❌ Tidak bisa mendapatkan nomor WhatsApp asli member tersebut.

Coba gunakan:
• @tag langsung
• Reply pesan member`
      }, { quoted: msg })

      continue
    }

    // ── Nomor asli untuk database ──
    const targetNum =
      phoneJid
        .split('@')[0]
        .replace(/[^0-9]/g, '')

    if (!targetNum) continue

    // ── Simpan berdasarkan NOMOR, bukan LID ──
    cfg.warns[targetNum] =
      Number(cfg.warns[targetNum] || 0) + 1

    const current = cfg.warns[targetNum]

    // ── BATAS WARNING TERCAPAI ─────────────────────────────
    if (current >= limit) {

      if (!await isBotAdmin(sock, jid)) {
        groupCfg.set(jid, cfg)
        await saveGroups()

        return sock.sendMessage(jid, {
          text:
`⚠️ @${targetNum} sudah mencapai *${current}/${limit} warning*.

❌ Bot belum menjadi admin, jadi member tidak bisa dikeluarkan.`,
          mentions: [phoneJid]
        }, { quoted: msg })
      }

      try {
        await sock.groupParticipantsUpdate(
          jid,
          [targetJid],
          'remove'
        )
      } catch (err) {
        console.error(
          '[WARN_KICK_ERR]',
          err?.message || err
        )

        groupCfg.set(jid, cfg)
        await saveGroups()

        return sock.sendMessage(jid, {
          text:
`❌ Gagal mengeluarkan @${targetNum}
setelah mencapai batas warning.`,
          mentions: [phoneJid]
        }, { quoted: msg })
      }

      delete cfg.warns[targetNum]

      await sock.sendMessage(jid, {
        text:
`🚨 @${targetNum} mencapai *${limit}/${limit} warning*
dan dikeluarkan dari grup.`,
        mentions: [phoneJid]
      }, { quoted: msg })

      continue
    }

    // ── WARNING BIASA ──────────────────────────────────────
    await sock.sendMessage(jid, {
      text:
`⚠️ *WARNING*

@${targetNum} mendapat warning.

📊 Warning: *${current}/${limit}*

Jika mencapai ${limit} warning, member akan dikeluarkan.`,
      mentions: [phoneJid]
    }, { quoted: msg })
  }

  groupCfg.set(jid, cfg)
  await saveGroups()

  break
}

case 'users': {
  if (!isOwner(senderIds)) {
    return sock.sendMessage(jid, {
      text: '❌ Fitur ini khusus owner.'
    }, { quoted: msg })
  }

  const users = getUserJids()
    .map(jid => ({
      jid,
      number: formatJidNumber(jid)
    }))
    .filter(user => user.number)

  if (!users.length) {
    return sock.sendMessage(jid, {
      text: '👤 Belum ada user yang tercatat.'
    }, { quoted: msg })
  }

  const list = users
    .map((user, i) =>
      `${i + 1}. ${user.number}`
    )
    .join('\n')

  return sock.sendMessage(jid, {
    text:
      `👤 *USER YANG PERNAH MENGGUNAKAN BOT*\n\n` +
      `${list}\n\n` +
      `Total: ${users.length} user`
  }, { quoted: msg })
}

      case 'open':
      case 'close': {
        if (!isGrp) return sock.sendMessage(jid, { text: '❌ Hanya untuk grup!' }, { quoted: msg })
        if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds))
          return sock.sendMessage(jid, { text: '❌ Hanya admin yang bisa mengubah mode grup.' }, { quoted: msg })
        if (!await isBotAdmin(sock, jid))
          return sock.sendMessage(jid, { text: '❌ Bot harus menjadi admin.' }, { quoted: msg })
        await sock.groupSettingUpdate(jid, cmd === 'close' ? 'announcement' : 'not_announcement')
        return sock.sendMessage(jid, { text: cmd === 'close' ? '🔒 Grup ditutup. Hanya admin yang dapat mengirim pesan.' : '🔓 Grup dibuka untuk semua anggota.' }, { quoted: msg })
      }

      case 'antilink':
      case 'antispam':
      case 'welcome':
      case 'goodbye':
      case 'game':
      case 'downloader':
                      {
        if (!isGrp) return sock.sendMessage(jid, { text: '❌ Hanya untuk grup!' }, { quoted: msg })
        if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds))
          return sock.sendMessage(jid, { text: '❌ Hanya admin yang bisa mengubah pengaturan grup.' }, { quoted: msg })
if (cmd === 'antilink' && ['delete', 'hapus', 'kick'].includes(body.toLowerCase())) {
  const setting = groupSettings(jid)
  const mode = body.toLowerCase() === 'kick' ? 'kick' : 'delete'

  setting.antilink = true
  setting.antilinkAction = mode

  await saveGroups()

  return sock.sendMessage(jid, {
    text:
      `🔗 *ANTI-LINK*\n\n` +
      `Status: *ON*\n` +
      `Mode: *${mode === 'kick' ? 'KICK' : 'HAPUS PESAN'}*`
  }, { quoted: msg })
}
        const setting = groupSettings(jid)
        const key = cmd === 'goodbye' ? 'leaveOn' : cmd === 'welcome' ? 'welcomeOn' : cmd
        const value = body.toLowerCase() === 'on' ? true : body.toLowerCase() === 'off' ? false : !setting[key]
        setting[key] = value
        await saveGroups()
        return sock.sendMessage(jid, { text: `⚙️ *${cmd}* sekarang *${value ? 'ON' : 'OFF'}*.\n\n${groupConfigText(setting)}` }, { quoted: msg })
      }

      case 'hidetag': {
        if (!isGrp) return sock.sendMessage(jid, { text: '❌ Hanya untuk grup!' }, { quoted: msg })
        if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds))
          return sock.sendMessage(jid, { text: '❌ Hanya admin!' }, { quoted: msg })
        const meta = await sock.groupMetadata(jid)
        const members = meta.participants.map(x => x.id)
        return sock.sendMessage(jid, { text: body || '📢 Perhatian semua anggota.', mentions: members }, { quoted: msg })
      }

case 'add': {
  if (!isGrp) {
    return sock.sendMessage(
      jid,
      { text: '❌ Hanya bisa digunakan di grup!' },
      { quoted: msg }
    )
  }

  const senderJid = sender || senderIds?.[0]

  if (
    !await isSenderAdmin(sock, jid, senderIds) &&
    !isOwner(senderJid)
  ) {
    return sock.sendMessage(
      jid,
      { text: '❌ Hanya admin atau Owner yang bisa menggunakan command ini!' },
      { quoted: msg }
    )
  }

  if (!await isBotAdmin(sock, jid)) {
    return sock.sendMessage(
      jid,
      { text: '❌ Bot harus menjadi admin terlebih dahulu.' },
      { quoted: msg }
    )
  }

  const number = normalizeNum(body)

  if (!number || number.length < 8) {
    return sock.sendMessage(
      jid,
      {
        text:
`❌ Nomor tidak valid.

Contoh:
${p}add 628xxxxxxxxxx`
      },
      { quoted: msg }
    )
  }

  const target = `${number}@s.whatsapp.net`

  try {
    console.log('[ADD] Mencoba menambahkan:', target)

    const result = await sock.groupParticipantsUpdate(
      jid,
      [target],
      'add'
    )

    console.log('[ADD_RESULT]', JSON.stringify(result))

    const item = Array.isArray(result)
      ? result[0]
      : null

    const status = String(item?.status || '')

    // Status sukses
    if (
      status === '200' ||
      status === '207' ||
      status === '409'
    ) {
      return sock.sendMessage(
        jid,
        {
          text:
`✅ *ADD BERHASIL*

👤 Nomor: +${number}
📥 Status: ${status === '409' ? 'Sudah berada di grup' : 'Berhasil ditambahkan'}`
        },
        { quoted: msg }
      )
    }

    // Kalau WhatsApp menolak / tidak bisa menambahkan
    console.log('[ADD] Tidak berhasil, status:', status)

    const code = await sock.groupInviteCode(jid)
    const invite = `https://chat.whatsapp.com/${code}`

    return sock.sendMessage(
      jid,
      {
        text:
`⚠️ *Tidak bisa menambahkan langsung*

👤 Nomor: +${number}
📌 Status: ${status || 'Ditolak'}

🔗 *Link Grup:*
${invite}

Kirim link tersebut ke nomor +${number} agar bisa bergabung.`
      },
      { quoted: msg }
    )

  } catch (err) {
    console.error('[ADD_ERR]', err?.message || err)

    // Fallback link grup
    try {
      const code = await sock.groupInviteCode(jid)
      const invite = `https://chat.whatsapp.com/${code}`

      return sock.sendMessage(
        jid,
        {
          text:
`⚠️ *Gagal menambahkan langsung*

👤 Nomor: +${number}

🔗 *Link Grup:*
${invite}

Silakan kirim link tersebut ke nomor +${number}.`
        },
        { quoted: msg }
      )

    } catch (linkErr) {
      console.error(
        '[ADD_LINK_ERR]',
        linkErr?.message || linkErr
      )

      return sock.sendMessage(
        jid,
        {
          text:
`❌ Gagal menambahkan *+${number}*.

Bot juga gagal mengambil link grup.`
        },
        { quoted: msg }
      )
    }
  }
}

      case 'promote':
      case 'demote': {
        if (!isGrp) return sock.sendMessage(jid, { text: '❌ Hanya untuk grup!' }, { quoted: msg })
        if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds))
          return sock.sendMessage(jid, { text: '❌ Hanya admin!' }, { quoted: msg })
        if (!await isBotAdmin(sock, jid))
          return sock.sendMessage(jid, { text: '❌ Bot harus menjadi admin.' }, { quoted: msg })
        const mentions = msg.message?.extendedTextMessage?.contextInfo?.mentionedJid || []
        const number = normalizeNum(body)
        const targets = mentions.length ? mentions : number ? [`${number}@s.whatsapp.net`] : []
        if (!targets.length) return sock.sendMessage(jid, { text: `❌ Tag atau masukkan nomor.\nContoh: ${p}${cmd} 628xxxxxxxx` }, { quoted: msg })
        await sock.groupParticipantsUpdate(jid, targets, cmd === 'add' ? 'add' : cmd)
        return sock.sendMessage(jid, { text: `✅ Perintah *${cmd}* diproses untuk ${targets.length} nomor.` }, { quoted: msg })
      }

      case 'resetlink':
      case 'revoke': {
        if (!isGrp) return sock.sendMessage(jid, { text: '❌ Hanya untuk grup!' }, { quoted: msg })
        if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds))
          return sock.sendMessage(jid, { text: '❌ Hanya admin!' }, { quoted: msg })
        if (!await isBotAdmin(sock, jid)) return sock.sendMessage(jid, { text: '❌ Bot harus menjadi admin.' }, { quoted: msg })
        const code = await sock.groupRevokeInvite(jid)
        return sock.sendMessage(jid, { text: `✅ Link grup lama telah direset.\nKode baru tersedia melalui ${p}linkgc.` }, { quoted: msg })
      }

      case 'linkgc': {
        if (!isGrp) return sock.sendMessage(jid, { text: '❌ Hanya untuk grup!' }, { quoted: msg })
        if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds))
          return sock.sendMessage(jid, { text: '❌ Hanya admin!' }, { quoted: msg })
        const code = await sock.groupInviteCode(jid)
        return sock.sendMessage(jid, { text: `🔗 *Link grup:*\nhttps://chat.whatsapp.com/${code}` }, { quoted: msg })
      }

      case 'listadmin': {
        if (!isGrp) return sock.sendMessage(jid, { text: '❌ Hanya untuk grup!' }, { quoted: msg })
        const meta = await sock.groupMetadata(jid)
        const admins = meta.participants.filter(x => x.admin)
        return sock.sendMessage(jid, { text: `👑 *ADMIN GRUP*\n\n${admins.map((x, i) => `${i + 1}. @${x.id.split('@')[0]}`).join('\n')}`, mentions: admins.map(x => x.id) }, { quoted: msg })
      }

      // ── GRUP ─────────────────────────────────────────────────────────────────


      // ── DELETE ──────────────────────────────────────────────────────────────

      case 'del':
      case 'delete': {
        const ctx = msg.message?.extendedTextMessage?.contextInfo
        if (!ctx?.stanzaId) return sock.sendMessage(jid, { text: `❌ Balas pesan yang mau dihapus dengan *${p}del*` }, { quoted: msg })
        const isFromMe = ctx.participant
          ? jidNormalizedUser(ctx.participant) === jidNormalizedUser(sock.user?.id || '')
          : true
        if (!isFromMe && isGrp) {
          if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds))
            return sock.sendMessage(jid, { text: '❌ Hanya admin yang bisa hapus pesan orang lain.' }, { quoted: msg })
          if (!await isBotAdmin(sock, jid))
            return sock.sendMessage(jid, { text: '❌ Bot harus menjadi admin.' }, { quoted: msg })
        }
        try {
          await sock.sendMessage(jid, { delete: { remoteJid: jid, fromMe: isFromMe, id: ctx.stanzaId, ...(isGrp && ctx.participant ? { participant: ctx.participant } : {}) } })
        } catch { return sock.sendMessage(jid, { text: '❌ Gagal menghapus pesan.' }, { quoted: msg }) }
        break
      }

      case 'setnick': {
        if (!body) return sock.sendMessage(jid, { text: `❌ Contoh: ${p}setnick NamaKamu` }, { quoted: msg })
        const u = getUserData(sender)
        u.nick  = body.slice(0, 30).trim()
        scheduleSaveUsers()
        return sock.sendMessage(jid, { text: `✅ Nickname diubah ke *${u.nick}* 🎉` }, { quoted: msg })
      }

      case 'kredit': {
        const u        = getUserData(sender)
        const ownerU   = isOwner(senderIds)
        const name     = u.nick || pushName || senderNum
        const status   = getStatus(senderNum)
        return sock.sendMessage(jid, {
          text:
`╭━━━━━━━━━━━━━━━━━━━╮
┃  💰 *KREDIT & KOIN*  ┃
╰━━━━━━━━━━━━━━━━━━━╯

👤 ${name}
🏅 ${status}

🪙 Koin    · ${ownerU ? '∞' : u.coins}
💳 Kredit  · ${ownerU ? '∞' : u.credits}

${ownerU ? '_Owner tidak perlu kredit_ 👑' : `_${COIN_TO_CREDIT} koin = 1 kredit_\n_Main game untuk dapat koin!_`}`
        }, { quoted: msg })
      }

      case 'tukar': {
        if (isOwner(senderIds)) return sock.sendMessage(jid, { text: '👑 Owner tidak perlu tukar koin, kredit unlimited!' }, { quoted: msg })
        const u = getUserData(sender)
        if (u.coins < COIN_TO_CREDIT) {
          return sock.sendMessage(jid, { text: `❌ Koin tidak cukup!\n\n🪙 Kamu punya: *${u.coins} koin*\n📌 Butuh: *${COIN_TO_CREDIT} koin*\n\nMain game dulu untuk dapat koin!` }, { quoted: msg })
        }
        u.coins -= COIN_TO_CREDIT; u.credits++
        scheduleSaveUsers()
        return sock.sendMessage(jid, { text: `✅ *Berhasil tukar!*\n\n🪙 Koin   · *${u.coins}* (-${COIN_TO_CREDIT})\n💳 Kredit · *${u.credits}* (+1)` }, { quoted: msg })
      }

      // ── STICKER ─────────────────────────────────────────────────────────────

      case 's':
      case 'stiker':
      case 'sticker': {
        if (cmd === 'sticker' && isGrp && ['on', 'off'].includes(body.toLowerCase())) {
          if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds))
            return sock.sendMessage(jid, { text: '❌ Hanya admin!' }, { quoted: msg })
          const setting = groupSettings(jid)
          setting.sticker = body.toLowerCase() === 'on'
          await saveGroups()
          return sock.sendMessage(jid, { text: `🎨 Sticker grup sekarang *${setting.sticker ? 'ON' : 'OFF'}*.` }, { quoted: msg })
        }
        const qm      = msg.message?.extendedTextMessage?.contextInfo?.quotedMessage
        const hasM    = msg.message?.imageMessage || msg.message?.videoMessage
        const hasQM   = qm?.imageMessage || qm?.videoMessage
        if (!hasM && !hasQM) return sock.sendMessage(jid, { text: `❌ Kirim/balas foto atau video dengan caption *${p}s*` }, { quoted: msg })
        await sock.sendMessage(jid, { text: '⏳ Membuat sticker...' }, { quoted: msg })
        try {
          const dl  = hasM ? await downloadMedia(msg) : await downloadMedia({ message: qm, key: msg.key })
          const buf = dl.mime?.startsWith('video/') ? await videoToSticker(dl.buffer) : await imageToSticker(dl.buffer)
          return sock.sendMessage(jid, { sticker: buf }, { quoted: msg })
        } catch { return sock.sendMessage(jid, { text: '❌ Gagal membuat sticker.' }, { quoted: msg }) }
      }

      case 'toimg': {
        const qm  = msg.message?.extendedTextMessage?.contextInfo?.quotedMessage
        const sm  = msg.message?.stickerMessage || qm?.stickerMessage
        if (!sm) return sock.sendMessage(jid, { text: `❌ Balas sticker dengan *${p}toimg*` }, { quoted: msg })
        await sock.sendMessage(jid, { text: '⏳ Mengkonversi...' }, { quoted: msg })
        try {
          const dl  = await downloadMedia(msg.message?.stickerMessage ? msg : { message: qm, key: msg.key })
          const buf = await sharp(dl.buffer).png().toBuffer()
          return sock.sendMessage(jid, { image: buf, caption: '✅ Sticker → gambar' }, { quoted: msg })
        } catch { return sock.sendMessage(jid, { text: '❌ Gagal konversi sticker.' }, { quoted: msg }) }
      }

      // ── DOWNLOADER (butuh kredit) ────────────────────────────────────────────

      case 'yt':
case 'youtube': {
  if (!body) {
    return sock.sendMessage(
      jid,
      {
        text:
          `📥 *CARA PAKAI*\n\n` +
          `${p}yt [link YouTube]\n\n` +
          `🔑 Biaya: 1 kredit\n` +
          `💡 Cek kredit: ${p}kredit`
      },
      { quoted: msg }
    )
  }

  const u = getUserData(sender)

  if (!isOwner(senderIds) && u.credits <= 0) {
    return sock.sendMessage(
      jid,
      {
        text:
          `❌ *Kredit habis!*\n\n` +
          `💳 Kredit: *${u.credits}*\n` +
          `🪙 Koin: *${u.coins}*\n\n` +
          `Cara dapat kredit:\n` +
          `🎮 Main game → dapat koin\n` +
          `🔄 ${COIN_TO_CREDIT} koin = 1 kredit (${p}tukar)`
      },
      { quoted: msg }
    )
  }

  await sock.sendMessage(
    jid,
    { text: '⏳ Mengambil audio YouTube...' },
    { quoted: msg }
  )

  try {
    const r = await downloadYoutube(body.trim())

    if (r.error) {
      return sock.sendMessage(
        jid,
        { text: `❌ ${r.error}` },
        { quoted: msg }
      )
    }

    if (!isOwner(senderIds)) {
      useCredit(senderNum)
    }

    return sock.sendMessage(
      jid,
      {
        audio: r.buffer,
        mimetype: r.mime,
        fileName: `${r.title}.mp3`
      },
      { quoted: msg }
    )

  } catch (err) {
    console.error('[YT CASE]', err)

    return sock.sendMessage(
      jid,
      { text: '❌ Gagal download YouTube. Coba link lain.' },
      { quoted: msg }
    )
  }
}


case 'play': {
  if (!body) {
    return sock.sendMessage(
      jid,
      {
        text:
          `🎵 *CARA PAKAI*\n\n` +
          `${p}play [judul lagu/video]\n\n` +
          `Contoh:\n` +
          `${p}play alan walker faded\n\n` +
          `🔑 Biaya: 1 kredit`
      },
      { quoted: msg }
    )
  }

  const u = getUserData(sender)

  if (!isOwner(senderIds) && u.credits <= 0) {
    return sock.sendMessage(
      jid,
      {
        text:
          `❌ *Kredit habis!*\n\n` +
          `💳 Kredit: *${u.credits}*\n` +
          `🪙 Koin: *${u.coins}*\n\n` +
          `Cara dapat kredit:\n` +
          `🎮 Main game → dapat koin\n` +
          `🔄 ${COIN_TO_CREDIT} koin = 1 kredit (${p}tukar)`
      },
      { quoted: msg }
    )
  }

  await sock.sendMessage(
    jid,
    { text: '🔎 Mencari di YouTube...' },
    { quoted: msg }
  )

  try {
    const result = await searchYoutube(body.trim())

    if (result.error) {
      return sock.sendMessage(
        jid,
        { text: `❌ ${result.error}` },
        { quoted: msg }
      )
    }

    await sock.sendMessage(
      jid,
      {
        text:
          `🎵 *Ditemukan!*\n\n` +
          `📌 *Judul:* ${result.title}\n` +
          `👤 *Channel:* ${result.channel}\n\n` +
          `⏳ Mengambil audio...`
      },
      { quoted: msg }
    )

    const r = await downloadYoutube(result.url)

    if (r.error) {
      return sock.sendMessage(
        jid,
        { text: `❌ ${r.error}` },
        { quoted: msg }
      )
    }

    if (!isOwner(senderIds)) {
      useCredit(senderNum)
    }

    return sock.sendMessage(
      jid,
      {
        audio: r.buffer,
        mimetype: r.mime,
        fileName: `${r.title}.mp3`
      },
      { quoted: msg }
    )

  } catch (err) {
    console.error('[PLAY CASE]', err)

    return sock.sendMessage(
      jid,
      {
        text: '❌ Gagal mencari atau mengambil audio YouTube.'
      },
      { quoted: msg }
    )
  }
}
      case 'tiktok':
      case 'tt': {
        if (!body) return sock.sendMessage(jid, { text: `📥 Cara pakai:\n${p}tiktok [link TikTok]\n\n🔑 Biaya: 1 kredit\n💡 Cek kredit: ${p}kredit` }, { quoted: msg })
        const u = getUserData(sender)
        if (!isOwner(senderIds) && u.credits <= 0) {
          return sock.sendMessage(jid, { text: `❌ *Kredit habis!*\n💳 Kredit: *${u.credits}*\n🪙 Koin: *${u.coins}*\n\nCara dapat kredit:\n🎮 Main game → dapat koin\n🔄 ${COIN_TO_CREDIT} koin = 1 kredit (${p}tukar)` }, { quoted: msg })
        }
        await sock.sendMessage(jid, { text: `⏳ Mendownload video TikTok...` }, { quoted: msg })
        try {
          const r = await downloadTiktok(body)
          if (r.error) return sock.sendMessage(jid, { text: `❌ ${r.error}` }, { quoted: msg })
          useCredit(senderNum)
          return sock.sendMessage(jid, { video: r.buffer, caption: r.title, mimetype: r.mime }, { quoted: msg })
        } catch { return sock.sendMessage(jid, { text: '❌ Gagal download TikTok.' }, { quoted: msg }) }
      }

      // ── GRUP ────────────────────────────────────────────────────────────────

// ═════════════════════════════════════════════════════════════
// 🎮 EXTRA GAMES CASE
// ═════════════════════════════════════════════════════════════


// ── 1. DUEL ─────────────────────────────────────────────────

case 'duel': {

  if (!isGrp) {
    return sock.sendMessage(jid, {
      text: '❌ Duel hanya bisa dimainkan di grup.'
    }, { quoted: msg })
  }

  const target =
    getMentionedUser(msg)

  if (!target) {
    return sock.sendMessage(jid, {
      text:
        `⚔️ *DUEL MEMBER*\n\n` +
        `Tag member yang ingin kamu tantang.\n\n` +
        `Contoh:\n${p}duel @user`
    }, { quoted: msg })
  }

  if (identitiesMatch(sender, target)) {
    return sock.sendMessage(jid, {
      text: '❌ Tidak bisa duel melawan diri sendiri.'
    }, { quoted: msg })
  }

  const duelKey = `duel:${jid}`

  if (gameMap.has(duelKey)) {
    return sock.sendMessage(jid, {
      text: '⚔️ Masih ada duel yang sedang berlangsung di grup ini.'
    }, { quoted: msg })
  }

  const targetName =
    target.split('@')[0]

  const game = gameDuelStart(
    sender,
    target,
    pushName || sender.split('@')[0],
    targetName
  )

  game.status = 'waiting'

  gameMap.set(duelKey, game)

  return sock.sendMessage(jid, {
    text:
      `⚔️ *DUEL MEMBER!*\n\n` +
      `@${sender.split('@')[0]} menantang ` +
      `@${target.split('@')[0]}!\n\n` +
      `@${target.split('@')[0]} ketik:\n` +
      `*terima duel* atau *tolak duel*`,
    mentions: [sender, target]
  }, { quoted: msg })
}


// ── 2. BATTLE ───────────────────────────────────────────────

case 'battle': {

  if (!isGrp) {
    return sock.sendMessage(jid, {
      text: '❌ Battle hanya bisa dimainkan di grup.'
    }, { quoted: msg })
  }

  const target =
    getMentionedUser(msg)

  if (!target) {
    return sock.sendMessage(jid, {
      text:
        `⚔️ *BATTLE*\n\n` +
        `Contoh:\n${p}battle @user`
    }, { quoted: msg })
  }

  if (identitiesMatch(sender, target)) {
    return sock.sendMessage(jid, {
      text: '❌ Tidak bisa battle melawan diri sendiri.'
    }, { quoted: msg })
  }

  const battleKey = `battle:${jid}`

  if (gameMap.has(battleKey)) {
    return sock.sendMessage(jid, {
      text: '⚔️ Masih ada battle aktif di grup ini.'
    }, { quoted: msg })
  }

  const game = gameBattleStart(
    sender,
    target,
    pushName || sender.split('@')[0],
    target.split('@')[0]
  )

  game.status = 'waiting'

  gameMap.set(battleKey, game)

  return sock.sendMessage(jid, {
    text:
      `⚔️ *BATTLE CHALLENGE!*\n\n` +
      `👤 @${game.name1}\n` +
      `❤️ HP: 100\n\n` +
      `VS\n\n` +
      `👤 @${game.name2}\n` +
      `❤️ HP: 100\n\n` +
      `@${target.split('@')[0]} ketik *terima battle*`,
    mentions: [sender, target]
  }, { quoted: msg })
}


// ── 3. QUICK MATH ───────────────────────────────────────────

case 'quickmath':
case 'mathbattle': {

  const key = `quickmath:${jid}:${sender}`

  if (gameMap.has(key)) {
    return sock.sendMessage(jid, {
      text: '🧠 Kamu masih punya soal Quick Math aktif.'
    }, { quoted: msg })
  }

  const game = gameQuickMath()

  game.start = Date.now()

  gameMap.set(key, game)

  return sock.sendMessage(jid, {
    text:
      `🧠 *QUICK MATH*\n\n` +
      `Hitung secepat mungkin:\n\n` +
      `❓ *${game.question}*\n\n` +
      `⏱️ Waktu: 30 detik`
  }, { quoted: msg })
}


// ── 4. BOMB ────────────────────────────────────────────────

case 'bomb':
case 'tebakbomb': {

  const key = `bomb:${jid}:${sender}`

  if (gameMap.has(key)) {
    return sock.sendMessage(jid, {
      text: '💣 Kamu masih punya game Bomb aktif.'
    }, { quoted: msg })
  }

  const game = gameBombStart()

  gameMap.set(key, game)

  return sock.sendMessage(jid, {
    text:
      `💣 *TEBAK BOMB*\n\n` +
      `Pilih salah satu kotak:\n\n` +
      `1️⃣ 2️⃣ 3️⃣\n` +
      `4️⃣ 5️⃣ 6️⃣\n` +
      `7️⃣ 8️⃣ 9️⃣\n\n` +
      `⚠️ Ada 1 bom.\n` +
      `Ketik angka 1-9.`
  }, { quoted: msg })
}


// ── 5. HIGH LOW ────────────────────────────────────────────

case 'highlow':
case 'tinggirendah': {

  const key = `highlow:${jid}:${sender}`

  if (gameMap.has(key)) {
    return sock.sendMessage(jid, {
      text: '🎲 Kamu masih punya game High Low aktif.'
    }, { quoted: msg })
  }

  const game = gameHighLowStart()

  gameMap.set(key, game)

  return sock.sendMessage(jid, {
    text:
      `🎲 *HIGH LOW*\n\n` +
      `Kartu sekarang: *${game.current}*\n\n` +
      `Tebak kartu berikutnya:\n\n` +
      `⬆️ Ketik *tinggi*\n` +
      `⬇️ Ketik *rendah*`
  }, { quoted: msg })
}


// ── 6. COIN DUEL ───────────────────────────────────────────

case 'coinguess':
case 'tebakcoin': {

  const key = `coin:${jid}:${sender}`

  if (gameMap.has(key)) {
    return sock.sendMessage(jid, {
      text: '🪙 Kamu masih punya Coin Guess aktif.'
    }, { quoted: msg })
  }

  const result = gameCoinFlip()

  gameMap.set(key, {
    result,
    start: Date.now()
  })

  return sock.sendMessage(jid, {
    text:
      `🪙 *TEBAK COIN*\n\n` +
      `Pilih:\n\n` +
      `• *kepala*\n` +
      `• *ekor*\n\n` +
      `🎁 Benar = +3 sampai +6 koin`
  }, { quoted: msg })
}


// ── 7. JACKPOT ─────────────────────────────────────────────

case 'jackpot': {

  const result = gameJackpot()

  let reward = 0
  let status = ''

  if (result.jackpot) {
    reward = 20
    status = '💎 *JACKPOT!*'
  } else if (result.pair) {
    reward = 5
    status = '✨ *PAIR!*'
  } else {
    status = '😢 Tidak cocok.'
  }

  const total =
    reward > 0
      ? addCoins(sender, reward)
      : getUserData(sender).coins

  recordGame(
    sender,
    reward > 0 ? 'win' : 'loss'
  )

  return sock.sendMessage(jid, {
    text:
      `🎰 *JACKPOT*\n\n` +
      `${result.result.join(' | ')}\n\n` +
      `${status}\n\n` +
      `🪙 Hadiah: +${reward} koin\n` +
      `💰 Total: *${total} koin*`
  }, { quoted: msg })
}


// ── 8. MYSTERY CARD ─────────────────────────────────────────

case 'mysterycard':
case 'kartu': {

  const choices = ['1', '2', '3', '4', '5']

  if (!body || !choices.includes(body.trim())) {
    return sock.sendMessage(jid, {
      text:
        `🃏 *MYSTERY CARD*\n\n` +
        `Pilih satu kartu:\n\n` +
        `🃏 1   🃏 2   🃏 3   🃏 4   🃏 5\n\n` +
        `Contoh:\n${p}mysterycard 3`
    }, { quoted: msg })
  }

  const card =
    gameMysteryCard()

  const total =
    addCoins(sender, card.reward)

  recordGame(sender, 'win')

  return sock.sendMessage(jid, {
    text:
      `🃏 *MYSTERY CARD*\n\n` +
      `Kamu memilih kartu *${body}*.\n\n` +
      `🎴 Kartu: *${card.name}*\n` +
      `🪙 Hadiah: +${card.reward} koin\n\n` +
      `💰 Total: *${total} koin*`
  }, { quoted: msg })
}


// ── 9. LUCKY NUMBER ─────────────────────────────────────────

case 'luckynumber':
case 'lucky': {

  const key = `lucky:${jid}:${sender}`

  if (gameMap.has(key)) {
    return sock.sendMessage(jid, {
      text: '🎯 Kamu masih punya Lucky Number aktif.'
    }, { quoted: msg })
  }

  const answer =
    gameLuckyNumber()

  gameMap.set(key, {
    answer,
    attempts: 0,
    start: Date.now()
  })

  return sock.sendMessage(jid, {
    text:
      `🎯 *LUCKY NUMBER*\n\n` +
      `Tebak angka dari *1 sampai 20*.\n\n` +
      `🎁 Hadiah maksimal: *+10 koin*\n` +
      `🔢 Kamu punya 5 kesempatan.`
  }, { quoted: msg })
}


// ── 10. WORD SCRAMBLE ──────────────────────────────────────

case 'scramble':
case 'susunkata2': {

  const key = `scramble:${jid}:${sender}`

  if (gameMap.has(key)) {
    return sock.sendMessage(jid, {
      text: '🧩 Kamu masih punya game Scramble aktif.'
    }, { quoted: msg })
  }

  const game =
    gameWordScramble()

  game.start = Date.now()

  gameMap.set(key, game)

  return sock.sendMessage(jid, {
    text:
      `🧩 *WORD SCRAMBLE*\n\n` +
      `Susun huruf berikut:\n\n` +
      `🔤 *${game.shuffled.toUpperCase()}*\n\n` +
      `Ketik jawabanmu.\n` +
      `🎁 Benar = +5 koin`
  }, { quoted: msg })
}

      case 'kick': {
  if (!isGrp) {
    return sock.sendMessage(jid, {
      text: '❌ Hanya untuk grup!'
    }, { quoted: msg })
  }

  if (!await isSenderAdmin(sock, jid, senderIds)) {
    return sock.sendMessage(jid, {
      text: '❌ Kamu bukan admin!'
    }, { quoted: msg })
  }

  if (!await isBotAdmin(sock, jid)) {
    return sock.sendMessage(jid, {
      text: '❌ Bot harus menjadi admin.'
    }, { quoted: msg })
  }

  const contextInfo =
    msg.message?.extendedTextMessage?.contextInfo ||
    msg.message?.imageMessage?.contextInfo ||
    msg.message?.videoMessage?.contextInfo ||
    msg.message?.documentMessage?.contextInfo ||
    {}

  // Target dari @mention
  const mentioned = contextInfo.mentionedJid || []

  // Target dari reply
  const quotedParticipant =
    contextInfo.participantPn ||
    contextInfo.participant ||
    contextInfo.remoteJidAlt ||
    ''

  const targets = [...new Set([
    ...mentioned,
    ...(quotedParticipant ? [quotedParticipant] : [])
  ])]

  if (!targets.length) {
    return sock.sendMessage(jid, {
      text:
        `❌ Tag atau reply member yang mau di-kick.\n\n` +
        `Contoh:\n` +
        `${p}kick @mention\n` +
        `atau reply pesan member lalu ketik ${p}kick`
    }, { quoted: msg })
  }

  const meta = await sock.groupMetadata(jid)

  const mentions = targets.map(candidate => {
    const participant = meta.participants.find(p =>
      participantCandidates(p).some(id =>
        identitiesMatch(id, candidate)
      )
    )

    return participant?.id ||
      participant?.jid ||
      candidate
  })

  for (const target of mentions) {
    try {
      await sock.groupParticipantsUpdate(
        jid,
        [target],
        'remove'
      )

      await sleep(500)
    } catch (err) {
      console.error(
        '[KICK_ERR]',
        err?.message || err
      )
    }
  }

  return sock.sendMessage(jid, {
    text: `✅ Berhasil kick ${mentions.length} member.`
  }, { quoted: msg })
}

      case 'tagall': {
        if (!isGrp) return sock.sendMessage(jid, { text: '❌ Hanya untuk grup!' }, { quoted: msg })
        if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds)) return sock.sendMessage(jid, { text: '❌ Kamu bukan admin!' }, { quoted: msg })
        const meta    = await sock.groupMetadata(jid)
        const members = meta.participants.map(x => x.id)
        return sock.sendMessage(jid, {
          text: `${body || '📢 Perhatian untuk semua!'}\n\n${members.map(m => `@${m.split('@')[0]}`).join(' ')}`,
          mentions: members,
        }, { quoted: msg })
      }

      case 'setwelcome': {
        if (!isGrp) return sock.sendMessage(jid, { text: '❌ Hanya untuk grup!' }, { quoted: msg })
        if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds)) return sock.sendMessage(jid, { text: '❌ Kamu bukan admin!' }, { quoted: msg })
        const cfg = groupCfg.get(jid) || {}
        if (!body || body.toLowerCase() === 'off') {
          cfg.welcomeOn = false
          groupCfg.set(jid, cfg); await saveGroups()
          return sock.sendMessage(jid, { text: `✅ Pesan welcome *dimatikan*.${!body ? `\n\nUntuk aktifkan:\n${p}setwelcome [teks]\n\nVariabel: {name} {group} {count}` : ''}` }, { quoted: msg })
        }
        cfg.welcome = body; cfg.welcomeOn = true
        groupCfg.set(jid, cfg); await saveGroups()
        const preview = body.replace(/{name}/g,'@Member').replace(/{group}/g,jid).replace(/{count}/g,'50')
        return sock.sendMessage(jid, { text: `✅ *Pesan welcome diubah!*\n\n_Preview:_\n${preview}` }, { quoted: msg })
      }

      case 'setleave': {
        if (!isGrp) return sock.sendMessage(jid, { text: '❌ Hanya untuk grup!' }, { quoted: msg })
        if (!await isSenderAdmin(sock, jid, senderIds) && !isOwner(senderIds)) return sock.sendMessage(jid, { text: '❌ Kamu bukan admin!' }, { quoted: msg })
        const cfg = groupCfg.get(jid) || {}
        if (!body || body.toLowerCase() === 'off') {
          cfg.leaveOn = false
          groupCfg.set(jid, cfg); await saveGroups()
          return sock.sendMessage(jid, { text: `✅ Pesan leave *dimatikan*.` }, { quoted: msg })
        }
        cfg.leave = body; cfg.leaveOn = true
        groupCfg.set(jid, cfg); await saveGroups()
        const preview = body.replace(/{name}/g,'@Member').replace(/{group}/g,jid).replace(/{count}/g,'49')
        return sock.sendMessage(jid, { text: `✅ *Pesan leave diubah!*\n\n_Preview:_\n${preview}` }, { quoted: msg })
      }

      // ── GAME ────────────────────────────────────────────────────────────────

      case 'tebakangka': {
        const tKey = `tebak:${jid}:${sender}`
        if (gameMap.has(tKey)) return sock.sendMessage(jid, { text: '🎮 Game kamu masih berjalan! Ketik angkamu.' }, { quoted: msg })
        const angka = randomInt(1, 101)
        gameMap.set(tKey, { angka, attempts: 0, start: Date.now() })
        setTimeout(() => {
          if (gameMap.has(tKey)) {
            const g = gameMap.get(tKey)
            gameMap.delete(tKey)
            recordGame(sender, 'loss')
            sock.sendMessage(jid, { text: `⏰ Waktu habis! Jawabannya *${g.angka}*.` })
          }
        }, 180_000)
        return sock.sendMessage(jid, { text: `🎮 *Tebak Angka!*\n\nAku sembunyikan angka *1-100*.\nKetik tebakanmu! _(3 menit)_\n\n🪙 Menang: *+3 koin*` }, { quoted: msg })
      }

      case 'suit': {
        const pilihan = body.toLowerCase()
        if (!['batu','gunting','kertas'].includes(pilihan))
          return sock.sendMessage(jid, { text: `🪨✂️📄 Pilih: *batu / gunting / kertas*\nContoh: ${p}suit batu\n\n🪙 Menang: *+2 koin*` }, { quoted: msg })
        const { bot: bp, hasil } = mainSuit(pilihan)
        const emo = { batu:'🪨', gunting:'✂️', kertas:'📄' }
        const hasilTxt = hasil==='menang' ? '🎉 *Kamu Menang!*' : hasil==='kalah' ? '😔 *Kamu Kalah!*' : '🤝 *Seri!*'
        let extra = ''
        if (hasil === 'menang') {
          recordGame(sender, 'win')
          const k = addCoins(sender, 2)
          extra = `\n\n🪙 +2 koin · Total: *${k}*`
        } else if (hasil === 'kalah') {
          recordGame(sender, 'loss')
        } else {
          recordGame(sender, '')
        }
        return sock.sendMessage(jid, { text: `🪨✂️📄 *Suit!*\n\nKamu · ${emo[pilihan]} ${pilihan}\nBot  · ${emo[bp]} ${bp}\n\n${hasilTxt}${extra}\n${gameStats(sender)}` }, { quoted: msg })
      }

      case 'slot': {
        const { display, win, two } = mainSlot()
        let hasil = '😔 *Coba lagi!*', extra = ''
        if (win)      { recordGame(sender, 'win'); const k=addCoins(sender,10); hasil='🎉 *JACKPOT!*';         extra=`\n🪙 +10 koin · Total: *${k}*` }
        else if (two) { recordGame(sender, 'win'); const k=addCoins(sender,2);  hasil='😊 *Hampir! Dua sama.*'; extra=`\n🪙 +2 koin · Total: *${k}*` }
        else { recordGame(sender, 'loss') }
        return sock.sendMessage(jid, { text: `🎰 *SLOT MACHINE*\n\n┌────────────┐\n│ ${display} │\n└────────────┘\n\n${hasil}${extra}` }, { quoted: msg })
      }

      case 'kuis': {
        const kKey = `kuis:${jid}:${sender}`
        if (gameMap.has(kKey)) {
          const g = gameMap.get(kKey)
          return sock.sendMessage(jid, { text: `📝 Kuis aktif!\n\n❓ *${g.soal.soal}*\n\nKetik jawabanmu!` }, { quoted: msg })
        }
        const soal = randomChoice(config.kuis)
        gameMap.set(kKey, { soal, start: Date.now() })
        setTimeout(() => {
          if (gameMap.has(kKey)) {
            const g = gameMap.get(kKey)
            gameMap.delete(kKey)
            recordGame(sender, 'loss')
            sock.sendMessage(jid, { text: `⏰ Waktu habis! Jawaban: *${g.soal.jawaban}*` })
          }
        }, 30_000)
        return sock.sendMessage(jid, { text: `📝 *KUIS!*\n\n❓ *${soal.soal}*\n\n⏱️ Jawab dalam 30 detik\n🪙 Benar: *+5 koin*` }, { quoted: msg })
      }

      // ── OWNER ────────────────────────────────────────────────────────────────

case 'addkoin': {
  if (!isOwner(sender)) {
    return sock.sendMessage(
      jid,
      { text: '❌ Command ini khusus Owner!' },
      { quoted: msg }
    )
  }

  let rawTarget = null

  const mentioned =
    msg?.message?.extendedTextMessage?.contextInfo?.mentionedJid ||
    msg?.message?.contextInfo?.mentionedJid ||
    []

  if (mentioned.length > 0) {
    rawTarget = mentioned[0]
  }

  if (!rawTarget) {
    const ctx =
      msg?.message?.extendedTextMessage?.contextInfo ||
      msg?.message?.imageMessage?.contextInfo ||
      msg?.message?.videoMessage?.contextInfo ||
      msg?.message?.documentMessage?.contextInfo ||
      {}

    rawTarget =
      ctx?.participant ||
      ctx?.quotedMessage?.key?.participant ||
      null
  }

  if (!rawTarget) {
    return sock.sendMessage(
      jid,
      {
        text:
`❌ Target user tidak ditemukan.

Contoh:
${p}addkoin @user 100

Atau reply pesan user:
${p}addkoin 100`
      },
      { quoted: msg }
    )
  }

  // LID → nomor WhatsApp asli
  const target =
    await resolveUserJid(
      sock,
      rawTarget,
      jid
    )

  if (!target) {
    return sock.sendMessage(
      jid,
      {
        text:
`❌ Nomor WhatsApp asli target tidak ditemukan.

Pastikan target adalah member grup lalu mention ulang.`
      },
      { quoted: msg }
    )
  }

  const addArgs =
    body.trim().split(/\s+/)

  const amount =
    Number(addArgs[addArgs.length - 1])

  if (
    !Number.isInteger(amount) ||
    amount <= 0
  ) {
    return sock.sendMessage(
      jid,
      {
        text:
`❌ Jumlah koin tidak valid.

Contoh:
${p}addkoin @user 100`
      },
      { quoted: msg }
    )
  }

  try {
    const total =
      addCoins(
        target,
        amount
      )

    const targetNum =
      target.split('@')[0]

    return sock.sendMessage(
      jid,
      {
        text:
`✅ *KOIN DITAMBAHKAN*

👤 User   : @${targetNum}
🪙 Tambah : +${amount}
💰 Total  : ${total}`,
        mentions: [target]
      },
      { quoted: msg }
    )

  } catch (err) {
    console.error(
      '[ADDKOIN ERROR]',
      err
    )

    return sock.sendMessage(
      jid,
      { text: '❌ Gagal menambahkan koin.' },
      { quoted: msg }
    )
  }
}

case 'leave': {
  if (!isOwner(sender)) {
    return sock.sendMessage(
      jid,
      { text: '❌ Command ini khusus Owner!' },
      { quoted: msg }
    )
  }

  if (!isGroup(jid)) {
    return sock.sendMessage(
      jid,
      { text: '❌ Command ini hanya bisa digunakan di grup!' },
      { quoted: msg }
    )
  }

  try {
    await sock.groupLeave(jid)
  } catch (err) {
    console.error('[LEAVE ERROR]', err)

    return sock.sendMessage(
      jid,
      { text: '❌ Gagal keluar dari grup.' },
      { quoted: msg }
    )
  }

  break
}

case 'join': {
  if (!isOwner(sender)) {
    return sock.sendMessage(
      jid,
      { text: '❌ Fitur ini khusus Owner.' },
      { quoted: msg }
    )
  }

  const link = String(text || body || '').trim()

  if (!link) {
    return sock.sendMessage(
      jid,
      {
        text:
`❌ Masukkan link grup WhatsApp.

Contoh:
${p}join https://chat.whatsapp.com/xxxxx`
      },
      { quoted: msg }
    )
  }

  const match = link.match(
    /chat\.whatsapp\.com\/([A-Za-z0-9_-]+)/
  )

  if (!match?.[1]) {
    return sock.sendMessage(
      jid,
      { text: '❌ Link grup WhatsApp tidak valid.' },
      { quoted: msg }
    )
  }

  const inviteCode = match[1]

  try {
    console.log('[JOIN] Invite code:', inviteCode)

    const result = await sock.groupAcceptInvite(inviteCode)

    console.log('[JOIN RESULT]', result)

    const groupJid =
      typeof result === 'string'
        ? result
        : result?.gid || result?.id || null

    return sock.sendMessage(
      jid,
      {
        text:
`✅ *BERHASIL JOIN GRUP*

${groupJid ? `👥 ID Grup: ${groupJid}` : '🤖 Bot berhasil menerima undangan.'}`
      },
      { quoted: msg }
    )

  } catch (err) {
    console.error('[JOIN ERROR]', err)

    const errorText =
      err?.message ||
      err?.data?.message ||
      'Unknown error'

    return sock.sendMessage(
      jid,
      {
        text:
`❌ *GAGAL JOIN GRUP*

📌 Alasan:
${errorText}

Kemungkinan:
• Link sudah kedaluwarsa
• Link grup tidak valid
• Grup penuh
• Bot sudah berada di grup
• WhatsApp menolak permintaan join`
      },
      { quoted: msg }
    )
  }
}

      case 'restart': {
        if (!isOwner(senderIds)) return sock.sendMessage(jid, { text: '❌ Hanya owner!' }, { quoted: msg })
        await sock.sendMessage(jid, { text: '🔄 Restart bot...' }, { quoted: msg })
        await sleep(1000); process.exit(0)
        break
      }

      case 'broadcast':
      case 'bc': {
        if (!isOwner(senderIds)) return sock.sendMessage(jid, { text: '❌ Hanya owner!' }, { quoted: msg })
        if (!body) return sock.sendMessage(jid, { text: `📢 Cara: ${p}bc [pesan]` }, { quoted: msg })
        if (!broadcastList.size) return sock.sendMessage(jid, { text: '⚠️ Belum ada kontak.' }, { quoted: msg })
        let sent = 0
        await sock.sendMessage(jid, { text: `📢 Broadcast ke ${broadcastList.size} kontak...` }, { quoted: msg })
        for (const t of broadcastList) {
          try { await sock.sendMessage(t, { text: `📢 *Pesan dari Bot*\n\n${body}` }); sent++; await sleep(1000) } catch {}
        }
        return sock.sendMessage(jid, { text: `✅ Terkirim ke ${sent} kontak.` }, { quoted: msg })
      }

      case 'addowner': {
        if (!isOwner(senderIds)) return sock.sendMessage(jid, { text: '❌ Hanya owner!' }, { quoted: msg })
        const n = normalizeNum(body)
        if (!n || n.length < 8) return sock.sendMessage(jid, { text: `❌ Contoh: ${p}addowner 628xxxxxxxxxx` }, { quoted: msg })
        if (ownerList.some(o => normalizeNum(o) === n)) return sock.sendMessage(jid, { text: '⚠️ Nomor itu sudah owner.' }, { quoted: msg })
        ownerList.push(n); await saveOwners()
        return sock.sendMessage(jid, { text: `✅ *+${n}* ditambahkan sebagai owner!\n👑 Total owner: ${ownerList.length}` }, { quoted: msg })
      }

      case 'delowner': {
        if (!isOwner(senderIds)) return sock.sendMessage(jid, { text: '❌ Hanya owner!' }, { quoted: msg })
        const n   = normalizeNum(body)
        if (!n) return sock.sendMessage(jid, { text: `❌ Contoh: ${p}delowner 628xxxxxxxxxx` }, { quoted: msg })
        const idx = ownerList.findIndex(o => normalizeNum(o) === n)
        if (idx === -1) return sock.sendMessage(jid, { text: '❌ Nomor itu bukan owner.' }, { quoted: msg })
        if (ownerList.length === 1) return sock.sendMessage(jid, { text: '❌ Minimal 1 owner!' }, { quoted: msg })
        ownerList.splice(idx, 1); await saveOwners()
        return sock.sendMessage(jid, { text: `✅ *+${n}* dihapus dari owner.\n👑 Sisa: ${ownerList.length}` }, { quoted: msg })
      }

      case 'topup': {
        if (!isOwner(senderIds)) return sock.sendMessage(jid, { text: '❌ Hanya owner!' }, { quoted: msg })
        const amount = Number.parseInt(args.pop(), 10)
        const targetNum = normalizeNum(args.join(''))
        if (!targetNum || targetNum.length < 8 || !Number.isInteger(amount) || amount <= 0)
          return sock.sendMessage(jid, { text: `❌ Contoh: ${p}topup 628xxxxxxxxxx 5` }, { quoted: msg })
        const target = `${targetNum}@s.whatsapp.net`
        const newCred = addCredits(target, amount)
        return sock.sendMessage(jid, {
          text: `✅ +${amount} kredit untuk @${targetNum}!\nTotal: *${newCred} kredit*`,
          mentions: [target],
        }, { quoted: msg })
      }

      default: break
    }
  } catch (err) {
    console.error('[MSG_ERR]', err?.message || err)
  }
}

// ── GROUP UPDATE HANDLER ──────────────────────────────────────────────────────

async function handleGroupUpdate(sock, groupJid, participants, action) {
  try {
    const meta  = await sock.groupMetadata(groupJid)
    const cfg   = groupCfg.get(groupJid) || {}
    const count = meta.participants.length

    for (const rawParticipant of participants || []) {
      const participant = typeof rawParticipant === 'string'
        ? rawParticipant
        : rawParticipant?.id ||
          rawParticipant?.jid ||
          rawParticipant?.phoneNumber ||
          rawParticipant?.lid

      if (!participant) continue

      const member = meta.participants.find(p =>
        participantCandidates(p).some(id =>
          identitiesMatch(id, participant)
        )
      )

      const mentionJid = member?.id || member?.jid || participant
      const num =
        normalizeNum(mentionJid) ||
        mentionJid.split('@')[0]

      // ── MEMBER JOIN ───────────────────────────────────────────────────────
      if (action === 'add') {
        if (cfg.welcomeOn === false) continue

        const tpl =
          cfg.welcome ||
          `👋 Halo {name}, selamat datang di *{group}*! ??\nSekarang ada *{count}* anggota.`

        const text = tpl
          .replace(/{name}/g, `@${num}`)
          .replace(/{group}/g, meta.subject)
          .replace(/{count}/g, count)

        let buf = null

        // Ambil PP member
        try {
          buf = await fetchPP(sock, mentionJid)
        } catch (err) {
          console.error('[WELCOME_PP_ERR]', err?.message || err)
        }

        // ── WELCOME UTAMA ──────────────────────────────────────────────────
        try {
          if (buf) {
            await sock.sendMessage(groupJid, {
              image: buf,
              caption: text,
              mentions: [mentionJid]
            })
          } else {
            await sock.sendMessage(groupJid, {
              text,
              mentions: [mentionJid]
            })
          }
        } catch (err) {
          console.error('[WELCOME_SEND_ERR]', err?.message || err)

          // Fallback teks
          try {
            await sock.sendMessage(groupJid, {
              text,
              mentions: [mentionJid]
            })
          } catch {}
        }

// ── NATIVE FLOW INTRO ────────────────────────────────────────────────────

try {
  const introMessage = generateWAMessageFromContent(
    groupJid,
    {
      viewOnceMessage: {
        message: {
          messageContextInfo: {
            deviceListMetadata: {},
            deviceListMetadataVersion: 2
          },

          interactiveMessage:
            proto.Message.InteractiveMessage.create({
              body:
                proto.Message.InteractiveMessage.Body.create({
                  text:
                    '👋 Mau memperkenalkan diri?\n\n' +
                    'Tekan tombol di bawah untuk membuka menu INTRO.'
                }),

              footer:
                proto.Message.InteractiveMessage.Footer.create({
                  text: 'FERZEN-MD'
                }),

              nativeFlowMessage:
                proto.Message.InteractiveMessage.NativeFlowMessage.create({
                  buttons: [
                    {
                      name: 'single_select',

                      buttonParamsJson: JSON.stringify({
                        title: '📋 MENU INTRO',

                        sections: [
                          {
                            title: 'MENU MEMBER',

                            rows: [
                              {
                                header: '👋 INTRO',
                                title: 'Mulai INTRO',
                                description:
                                  'Buka form intro member',
                                id: 'introo'
                              }
                            ]
                          }
                        ]
                      })
                    }
                  ]
                })
            })
        }
      }
    },
    {
      userJid: sock.user?.id,
      timestamp: new Date()
    }
  )

  await sock.relayMessage(
    groupJid,
    introMessage.message,
    {
      messageId: introMessage.key.id
    }
  )
} catch (err) {
  await sock.sendMessage(groupJid, {
    text:
      '👋 Untuk memulai intro, ketik *introo*.'
  }).catch(() => {})
}

      // ── MEMBER LEAVE ──────────────────────────────────────────────────────
      } else if (action === 'remove') {
        if (cfg.leaveOn === false) continue

        const tpl =
          cfg.leave ||
          `👋 *{name}* telah meninggalkan grup.\nSampai jumpa! 🙏 Sisa *{count}* anggota.`

        const text = tpl
          .replace(/{name}/g, `@${num}`)
          .replace(/{group}/g, meta.subject)
          .replace(/{count}/g, count)

        await sock.sendMessage(groupJid, {
          text,
          mentions: [mentionJid]
        })
      }
    }
  } catch (err) {
    console.error(
      '[GROUP_UPDATE_ERR]',
      err?.message || err
    )
  }
}

// ── PAIRING CODE ──────────────────────────────────────────────────────────────

async function requestPairing(sock) {
  if (pairingCodeRequested) return
  pairingCodeRequested = true

  if (!storedPhoneNumber) {
    storedPhoneNumber = (await promptInput('📱 Masukkan nomor WA (contoh: 628xxxxxxxx): ')).replace(/[^0-9]/g, '')
  }
  if (!storedPhoneNumber) { console.log('❌ Nomor tidak valid!'); process.exit(1) }

  await sleep(5000)
  try {
    const code = await sock.requestPairingCode(storedPhoneNumber)
    console.log(`\n╔══════════════════════════════╗`)
    console.log(`║  PAIRING CODE: ${code.padEnd(10)}    ║`)
    console.log(`╚══════════════════════════════╝`)
    console.log('Buka WhatsApp → ⋮ → Perangkat Tertaut → Tautkan dengan nomor telepon\n')
  } catch (err) {
    console.error('❌ Gagal request pairing code:', err.message)
    pairingCodeRequested = false
  }
}

// ── MAIN CONNECTION ───────────────────────────────────────────────────────────

async function connectToWA() {
  if (!existsSync(config.sessionDir)) await mkdir(config.sessionDir, { recursive: true })

  const { state: authState, saveCreds } = await useMultiFileAuthState(config.sessionDir)

  const sock = makeWASocket({
    auth: authState,
    logger,
    printQRInTerminal: false,
    browser: ['Ubuntu', 'Chrome', '120.0.0'],
    connectTimeoutMs:    60_000,
    keepAliveIntervalMs: 30_000,
    retryRequestDelayMs: 500,
    maxMsgRetryCount:    3,
    syncFullHistory:     false,
    markOnlineOnConnect: true,
  })

  // ── Connection ─────────────────────────────────────────────────────────────
  sock.ev.on('connection.update', async ({ connection, lastDisconnect }) => {
    if (connection === 'connecting') {
      console.log('🔌 Menghubungkan ke WhatsApp...')
      if (!authState.creds.registered) requestPairing(sock).catch(e => console.error('[PAIR_ERR]', e.message))
    }
    if (connection === 'open') {
      reconnectAttempts = 0; pairingCodeRequested = false
      console.log(`✅ Bot terhubung! (${sock.user?.name || sock.user?.id})`)
    }
    if (connection === 'close') {
      const code = new Boom(lastDisconnect?.error)?.output?.statusCode || 0
      console.log(`❌ Koneksi terputus [${code}]`)
      if (code === DisconnectReason.loggedOut) { console.log('🚪 Logout! Hapus folder auth/ lalu restart.'); process.exit(1) }
      if (reconnectAttempts >= MAX_RECONNECT)  { console.log('⛔ Terlalu banyak gagal reconnect.'); process.exit(1) }
      reconnectAttempts++
      const delay = Math.min(reconnectAttempts * 5000, 60_000)
      console.log(`🔄 Reconnect ke-${reconnectAttempts} dalam ${delay/1000}s...`)
      setTimeout(connectToWA, delay)
    }
  })

  sock.ev.on('creds.update', saveCreds)

// ── Messages ───────────────────────────────────────────────────────────────
sock.ev.on('messages.upsert', async ({ messages, type }) => {
  if (type !== 'notify') return

  for (const msg of messages) {
    if (!msg.message || msg.key.fromMe) continue

    const jid = msg.key.remoteJid

    if (
      jid &&
      !jid.endsWith('@g.us') &&
      !jid.endsWith('@broadcast')
    ) {
      broadcastList.add(jid)
    }

    // ── POLL INTRO ─────────────────────────────────────────────────────────
    try {
      const pollUpdate =
        msg.message.pollUpdateMessage

      if (pollUpdate) {
        const pollMsg =
          pollUpdate.pollCreationMessageKey

        if (pollMsg) {
          // Untuk sementara kita teruskan ke handler utama.
          // Bagian pemrosesan vote akan kita pasang setelah
          // struktur poll update dari RC14 terdeteksi.
        }
      }
    } catch (err) {
      console.error(
        '[POLL_UPDATE_ERR]',
        err?.message || err
      )
    }

    await handleMessage(sock, msg)
  }
})

  // ── Group events ───────────────────────────────────────────────────────────
  sock.ev.on('group-participants.update', async ({ id, participants, action }) => {
    await handleGroupUpdate(sock, id, participants, action)
  })

// ── Call handler: auto reject + auto block ───────────────────────────────

sock.ev.on('call', async (calls) => {
  for (const call of calls) {

    if (call.status !== 'offer') {
      continue
    }

    console.log(
      `📞 Panggilan masuk dari ${call.from} — menolak${config.blockCalls === false ? '' : ' & memblokir'}...`
    )

    try {
      await sock.rejectCall(
        call.id,
        call.from
      )
    } catch {}

    if (config.blockCalls !== false) {
      try {
        await sock.updateBlockStatus(
          call.from,
          'block'
        )
      } catch {}
    }

    try {
      await sock.sendMessage(
        call.from,
        {
          text:
            `🚫 *Panggilan ditolak secara otomatis.*\n\n` +
            `Bot ini tidak menerima panggilan telepon.` +
            `${config.blockCalls === false ? '' : '\nNomor kamu telah diblokir.'}` +
            `\n\n_Ferzen-Md Lite ⚡_`
        }
      )
    } catch {}
    }
})

  return sock
}

// ── STARTUP ───────────────────────────────────────────────────────────────

console.log(`
╔══════════════════════════════════╗
║  Ferzen-Md Lite  ⚡              ║
║  Node.js + Baileys v7            ║
╚══════════════════════════════════╝
`)

console.log('🚀 Memulai bot...\n')

loadData().then(() => {

  console.log(
    `👑 Owner   : ${ownerList.join(', ')}`
  )

  console.log(
    `👥 Users   : ${userDB.size} terdaftar`
  )

  console.log(
    `⚙️  Groups  : ${groupCfg.size} grup terkonfigurasi`
  )

  setInterval(
    cleanupCache,
    10 * 60 * 1000
  )

  connectToWA().catch(err => {
    console.error('❌ Fatal:', err)
    process.exit(1)
  })
})