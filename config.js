// ============================================
// WhatsApp Bot Lite - config.js
// Edit file ini sesuai kebutuhan Anda
// ============================================

export default {
  // ── LOGIN ───────────────────────────────
  // Nomor telepon untuk pairing code login
  // Format: 628xxxxxxxxxx (tanpa + atau spasi)
  // Biarkan kosong '' untuk diminta saat pertama jalan
  phoneNumber: '',

  // ── OWNER ───────────────────────────────
  // Nomor owner yang bisa akses fitur khusus
  // Format array: ['628xxxxxxxxxx', '628yyyyyyyyy']
  ownerName: 'Owner Ferzen',
  owner: ['6287862183905'],

  // ── BOT ─────────────────────────────────
  prefix: '.',
  botName: 'Ferzen-Md Lite',
  version: '2.0.0',
  sessionDir: './auth',
  youtubeApiKey: 'AIzaSyAPj47tzL87ijFYUIIoz9gxAklkykmYhqs',

  // ── ANTI SPAM ────────────────────────────
  // Cooldown antar command (ms)
  cooldown: 3000,
  // Berapa pesan sama berturutan = spam
  spamThreshold: 5,
  // Pesan panggilan selalu ditolak dan pemanggil diblokir (fitur lama).
  autoRead: true,
  blockCalls: true,
  donationText: 'Dukungan kamu membantu Ferzen-Md Lite tetap ringan dan aktif.',
  rulesText: 'Gunakan bot dengan bijak, hormati anggota lain, dan jangan spam.',

  // ── AUTO REPLY ───────────────────────────
  // Tambahkan kata kunci dan balasannya di sini
  // Key: kata kunci (huruf kecil), Value: balasan
  autoReply: {
   // 'halo': 'Halo! Ada yang bisa dibantu? Ketik *.menu* untuk lihat fitur 😊',
   // 'hai': 'Hai! Ketik *.menu* untuk melihat semua fitur bot.',
  //  'bot': 'Ya, saya bot! Ketik *.menu* untuk melihat fitur saya.',
  //  'help': 'Ketik *.menu* untuk melihat semua fitur tersedia.',
  //  'selamat pagi': 'Selamat pagi juga! Semoga harimu menyenangkan ☀️',
   // 'selamat malam': 'Selamat malam! Istirahat yang baik 🌙',
  //  'terima kasih': 'Sama-sama! Senang bisa membantu 😊',
  //  'makasih': 'Sama-sama! 🙏
 //   'introo': `╔════════════════════╗
//║ 👤 FORM INTRO MEMBER
//╠════════════════════╣
//╟ Nama Lengkap :
//╟ Umur         :
//╟ Asal Kota    :
//╟ Gender       :
//╟ Hobi         :
//╚════════════════════╝`

'introo': `╭─〔 𝗜𝗡𝗧𝗥𝗢 𝗠𝗘𝗠𝗕𝗘𝗥 〕─╮

𖥔 Nama :
𖥔 Umur :
𖥔 Kelas :
𖥔 Asal  :
𖥔 Hobi :

───────────────
𖠿 Kenalin diri kalian
   dan enjoy di grup.

╰────────────────────╯`
    
  },

  // ── KUIS ─────────────────────────────────
  // Tambahkan pertanyaan kuis di sini
  kuis: [
    { soal: 'Ibukota Indonesia?', jawaban: 'jakarta' },
    { soal: 'Berapa 7 × 8?', jawaban: '56' },
    { soal: 'Planet terbesar di tata surya?', jawaban: 'jupiter' },
    { soal: 'Bahasa pemrograman yang menggunakan simbol ular?', jawaban: 'python' },
    { soal: 'Siapa penemu telepon?', jawaban: 'graham bell' },
    { soal: 'Berapa 15 + 27?', jawaban: '42' },
    { soal: 'Warna bendera Indonesia?', jawaban: 'merah putih' },
    { soal: 'Berapa sisi pada segitiga?', jawaban: '3' },
    { soal: 'Satuan dasar arus listrik?', jawaban: 'ampere' },
    { soal: 'Gas yang dibutuhkan manusia untuk bernapas?', jawaban: 'oksigen' },
  ],
}
