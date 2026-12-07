/* 中医诊疗系统 · 主程序（纯前端，数据存于浏览器 IndexedDB，可选加密同步到 GitHub 私有仓库） */
(function () {
  'use strict';
  const T = window.TCM;
  const KEY = 'tcm-clinic-v1';
  const DEFAULT_USAGE = '水煎服，每日 1 剂，早晚分温服';
  const NOTES = ['', '先煎', '后下', '包煎', '烊化', '冲服', '另煎', '打碎'];
  const UNITS = ['g', '枚', '片'];
  const LAB_ITEMS = ['血压：', '心率：', '血常规：', '尿常规：', '肝功能：', '肾功能：', '血糖：', '血脂：', '心电图：', 'B超：', 'CT：', 'MRI：', '胃镜：', '幽门螺杆菌：'];
  const IMPORT_PARTS = [
    ['chief', '主诉', false, ['chief']], ['hpi', '现病史', true, ['hpi']], ['four', '四诊点选与补充', true, ['symptoms', 'tongueBody', 'tongueCoat', 'pulse', 'exam']],
    ['labs', '辅助检查（文字）', false, ['labs']], ['dx', '诊断与治法', true, ['disease', 'syndrome', 'method', 'western']],
    ['rx', '处方（药物、剂数、用法）', true, ['rx']], ['advice', '医嘱', true, ['advice']]
  ];
  const ADVICE = ['忌食生冷', '忌辛辣油腻', '调畅情志', '避风寒', '规律作息', '清淡饮食', '7 日后复诊'];

  const $ = (s, el) => (el || document).querySelector(s);
  const main = $('#main'), modal = $('#modal'), toastEl = $('#toast');
  const esc = s => String(s == null ? '' : s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  const uid = () => Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
  const pad = n => String(n).padStart(2, '0');
  const dOnly = iso => { const d = new Date(iso); return d.getFullYear() + '-' + pad(d.getMonth() + 1) + '-' + pad(d.getDate()); };
  const dTime = iso => { const d = new Date(iso); return dOnly(d) + ' ' + pad(d.getHours()) + ':' + pad(d.getMinutes()); };
  const isToday = iso => dOnly(iso) === dOnly(new Date());
  const byDateDesc = (a, b) => new Date(b.date) - new Date(a.date);
  const clone = o => JSON.parse(JSON.stringify(o));

  /* ---------- 数据 ---------- */
  let storageBroken = false;
  let locked = null;                       // 数据已加密但尚未解锁时，这里放密文对象
  let cryptoKey = null, saltB64 = null;    // 解锁后的密钥（只在内存里，密码本身不保存）
  let saveChain = Promise.resolve();
  let booted = false;                      // 读完本机数据之前，绝不能保存（否则会用空数据覆盖）
  let useLS = false;                       // IndexedDB 不可用时退回 localStorage（容量小，约 5MB）
  let db = emptyDb();
  let draft = null;
  let pendingYes = null;

  /* 加密：密码经 PBKDF2(SHA-256, 30 万次) 派生 AES-GCM 256 位密钥 */
  const canCrypto = !!(window.crypto && window.crypto.subtle);
  const b64 = buf => { const u = new Uint8Array(buf); let s = ''; for (let i = 0; i < u.length; i += 0x8000) s += String.fromCharCode.apply(null, u.subarray(i, i + 0x8000)); return btoa(s); };
  const unb64 = s => Uint8Array.from(atob(s), c => c.charCodeAt(0));
  function deriveKey(pw, salt) {
    return crypto.subtle.importKey('raw', new TextEncoder().encode(pw), 'PBKDF2', false, ['deriveKey'])
      .then(base => crypto.subtle.deriveKey({ name: 'PBKDF2', salt: salt, iterations: 300000, hash: 'SHA-256' }, base, { name: 'AES-GCM', length: 256 }, false, ['encrypt', 'decrypt']));
  }
  function encStr(key, str) {
    const iv = crypto.getRandomValues(new Uint8Array(12));
    return crypto.subtle.encrypt({ name: 'AES-GCM', iv: iv }, key, new TextEncoder().encode(str)).then(ct => ({ iv: b64(iv), ct: b64(ct) }));
  }
  function decStr(key, o) {
    return crypto.subtle.decrypt({ name: 'AES-GCM', iv: unb64(o.iv) }, key, unb64(o.ct)).then(buf => new TextDecoder().decode(buf));
  }
  function emptyDb() { return { settings: {}, myFormulas: [], patients: [], visits: [], tomb: {}, draft: null }; }
  // 同步用：每条记录带修改时间 u；删除的记录在 tomb 里留下「已删除」标记
  function touch(o) { o.u = Date.now(); queueSync(2500); return o; }
  function bury(id) { (db.tomb || (db.tomb = {}))[id] = Date.now(); queueSync(2500); }

  // 启动：从 IndexedDB 读出本机数据；旧版本存在 localStorage 里的，第一次打开时搬过来
  async function boot() {
    let raw = null;
    try {
      raw = await kv.get('db');
      if (raw == null) {
        let old = null;
        try { old = localStorage.getItem(KEY); } catch (e) { /* 读不到就当没有 */ }
        if (old) { await kv.put('db', old); raw = old; try { localStorage.removeItem(KEY); } catch (e) { /* 忽略 */ } }
      }
    } catch (e) {
      useLS = true;
      try { raw = localStorage.getItem(KEY); } catch (e2) { storageBroken = true; }
    }
    db = seed();
    try {
      const d = raw ? JSON.parse(raw) : null;
      if (d && d.enc && d.ct) { locked = d; db = emptyDb(); }
      else if (d && Array.isArray(d.patients) && Array.isArray(d.visits)) { d.settings = d.settings || {}; d.myFormulas = d.myFormulas || []; d.tomb = d.tomb || {}; db = d; }
    } catch (e) { /* 数据损坏时用示例数据启动 */ }
    booted = true;
    askPersist();
    if (locked) showLock(); else route();
  }
  // 请浏览器把这里的数据当成「要长期保存」的，空间紧张时不要自动清掉（浏览器可以拒绝，拒绝也不影响使用）
  let persisted = null;
  function askPersist() {
    const st = navigator.storage;
    if (!st || !st.persisted) return;
    st.persisted().then(ok => ok || !st.persist ? ok : st.persist()).then(ok => {
      persisted = !!ok;
      if (location.hash === '#settings' && modal.hidden) route();
    }).catch(() => {});
  }
  /* 备份提醒（只看真实数据，示例数据不提醒）：
     没开同步 → 7 天没导出备份文件就提醒；
     开了 GitHub 同步 → 同步防的是电脑出事，防不了误删误改（会一起同步上去），所以同步 7 天没成功要提醒，备份文件也要每 30 天导出一份 */
  const BACKUP_DAYS = 7, EXPORT_DAYS_SYNC = 30;
  const daysSince = t => t ? Math.floor((Date.now() - t) / 864e5) : null;
  function backupInfo() {
    const real = db.patients.some(p => !p.demo) || db.visits.some(v => !v.demo);
    const sync = !!db.sync, days = daysSince(db.backupAt), syncDays = sync ? daysSince(db.sync.lastSync) : null;
    const old = (d, n) => d === null || d >= n;
    const syncDue = real && sync && old(syncDays, BACKUP_DAYS);
    const exportDue = real && old(days, sync ? EXPORT_DAYS_SYNC : BACKUP_DAYS);
    return { real: real, sync: sync, at: db.backupAt || 0, days: days, syncDays: syncDays, syncDue: syncDue, exportDue: exportDue, due: syncDue || exportDue };
  }
  const agoText = d => d === 0 ? '今天' : d === 1 ? '昨天' : d + ' 天前';
  // 本机保存着的那份数据（加密时是密文），用来核对密码
  const storedBlob = () => saveChain.then(() => useLS ? localStorage.getItem(KEY) : kv.get('db')).then(raw => JSON.parse(raw));
  function save() {
    if (!booted || locked) return;   // 未读完或未解锁时内存里是空壳，绝不能覆盖已有数据
    const json = JSON.stringify(db), key = cryptoKey, salt = saltB64;
    saveChain = saveChain
      .then(() => key ? encStr(key, json).then(o => JSON.stringify({ enc: 1, salt: salt, iv: o.iv, ct: o.ct })) : json)
      .then(val => useLS ? localStorage.setItem(KEY, val) : kv.put('db', val))
      .catch(() => toast('保存失败：浏览器存储不可用或已满', true));
  }
  let saveTimer = 0;
  function queueSave() { clearTimeout(saveTimer); saveTimer = setTimeout(save, 400); }

  function seed() {
    const at = (days, h, m) => { const t = new Date(Date.now() - days * 864e5); t.setHours(h, m, 0, 0); return t.toISOString(); };
    const rx = (name, extra, doses) => ({ formula: name + (extra.length ? '加减' : ''), herbs: T.formulaHerbs(name).concat(extra), doses: doses, usage: DEFAULT_USAGE });
    const h = (name, dose) => ({ name: name, dose: dose, unit: 'g', note: '' });
    const base = { pregnant: false, exam: '', demo: true };
    return {
      settings: { clinic: '', doctor: '' },
      myFormulas: [],
      draft: null,
      patients: [
        { id: 'demo-1', name: '陈静怡', gender: '女', birth: '1988-05-12', phone: '13800000001', allergy: '青霉素', history: '慢性浅表性胃炎', note: '', createdAt: at(10, 9, 0), demo: true },
        { id: 'demo-2', name: '王建国', gender: '男', birth: '1964-03-02', phone: '13800000002', allergy: '', history: '高血压病 8 年，服氨氯地平', note: '', createdAt: at(0, 0, 0), demo: true },
        { id: 'demo-3', name: '李晓梅', gender: '女', birth: '1997-09-21', phone: '13800000003', allergy: '', history: '', note: '', createdAt: at(5, 14, 0), demo: true }
      ],
      visits: [
        Object.assign({ id: 'demo-v1', patientId: 'demo-1', date: at(10, 9, 20), type: '初诊', chief: '胃脘胀痛反复半年，加重 1 周', hpi: '半年前因工作压力大出现胃脘胀痛，连及两胁，情绪波动时加重，嗳气后稍舒，时有反酸，纳食减少，二便尚调。', symptoms: ['胃脘痛', '胁肋胀痛', '嗳气', '反酸', '善太息', '情志抑郁', '纳呆'], tongueBody: ['淡红'], tongueCoat: ['薄白'], pulse: ['弦'], disease: '胃痛', western: '慢性浅表性胃炎', syndrome: '肝胃不和证', method: '疏肝理气，和胃止痛', rx: rx('柴胡疏肝散', [h('海螵蛸', 15), h('延胡索', 10)], 7), advice: '忌食生冷辛辣，调畅情志，规律进餐。7 日后复诊。' }, base),
        Object.assign({ id: 'demo-v2', patientId: 'demo-1', date: at(3, 10, 5), type: '复诊', chief: '服药后胃脘胀痛减轻，仍偶有反酸', hpi: '药后胀痛明显减轻，嗳气减少，纳食渐增，偶有反酸，夜寐尚可。', symptoms: ['胃脘痛', '嗳气', '反酸', '纳呆'], tongueBody: ['淡红'], tongueCoat: ['薄白'], pulse: ['弦', '细'], disease: '胃痛', western: '慢性浅表性胃炎', syndrome: '肝胃不和证', method: '疏肝和胃，佐以健脾', rx: rx('柴胡疏肝散', [h('海螵蛸', 15), h('白术', 10)], 7), advice: '效不更方，稍事加减。忌食生冷辛辣。' }, base),
        Object.assign({ id: 'demo-v3', patientId: 'demo-3', date: at(5, 14, 30), type: '初诊', chief: '入睡困难伴多梦 2 月', hpi: '近 2 月备考劳累，入睡困难，多梦易醒，白天乏力健忘，心慌，食欲差。', symptoms: ['失眠', '多梦', '心悸', '健忘', '乏力', '纳呆', '面色萎黄', '神疲'], tongueBody: ['淡白'], tongueCoat: ['薄白'], pulse: ['细', '弱'], disease: '不寐', western: '', syndrome: '心脾两虚证', method: '补益心脾，养血安神', rx: rx('归脾汤', [], 7), advice: '睡前避免饮茶、咖啡及使用手机，适度运动。' }, base),
        Object.assign({ id: 'demo-v4', patientId: 'demo-2', date: new Date(Date.now() - 40 * 60000).toISOString(), type: '初诊', chief: '头晕头胀 1 周', hpi: '1 周前劳累后出现头晕头胀，情绪急躁时加重，伴耳鸣、腰酸、夜寐不安。自测血压 150/95 mmHg。', symptoms: ['头晕', '头痛', '急躁易怒', '腰膝酸软', '耳鸣', '失眠', '口苦', '面红目赤'], tongueBody: ['红'], tongueCoat: ['薄黄'], pulse: ['弦', '细'], disease: '眩晕', western: '高血压病', syndrome: '肝阳上亢证', method: '平肝潜阳，滋养肝肾', rx: rx('天麻钩藤饮', [], 7), advice: '监测血压，继续服用降压药；忌烟酒辛辣，保证睡眠。' }, base)
      ]
    };
  }

  const draftDirty = () => { const d = db.draft; return !!d && !!(d.id || d.chief || d.hpi || d.symptoms.length || d.tongueBody.length || d.tongueCoat.length || d.pulse.length || d.rx.herbs.length || d.syndrome || d.labs || (d.photos || []).length); };
  const P = id => db.patients.find(p => p.id === id);
  const V = id => db.visits.find(v => v.id === id);
  const visitsOf = pid => db.visits.filter(v => v.patientId === pid).sort(byDateDesc);
  function ageOf(p) {
    const n = new Date();
    if (p.birth) { const b = new Date(p.birth); let a = n.getFullYear() - b.getFullYear(); if (n < new Date(n.getFullYear(), b.getMonth(), b.getDate())) a--; return a; }
    if (p.birthYear) return n.getFullYear() - p.birthYear;
    return null;
  }
  const ageText = p => { const a = ageOf(p); return a == null ? '—' : a + ' 岁'; };
  const dxText = v => [v.disease, v.syndrome].filter(Boolean).join(' · ') || '—';
  const rxText = v => { const n = v.rx.herbs.length; return n ? (v.rx.formula || '自拟方') + '（' + n + ' 味 × ' + v.rx.doses + ' 剂）' : '未开方'; };
  const fourText = v => [v.symptoms.join('、'), [v.tongueBody.length ? '舌' + v.tongueBody.join('、') : '', v.tongueCoat.length ? '苔' + v.tongueCoat.join('、') : ''].filter(Boolean).join('，'), v.pulse.length ? '脉' + v.pulse.join('') : ''].filter(Boolean).join('；');
  const tongueText = v => [v.tongueBody.length ? '舌' + v.tongueBody.join('、') : '', v.tongueCoat.length ? '苔' + v.tongueCoat.join('、') : ''].filter(Boolean).join('，');
  const herbLabel = h => esc(h.name) + ' ' + (h.dose === '' ? '' : h.dose) + esc(h.unit) + (h.note ? '<small>' + esc(h.note) + '</small>' : '');

  /* ---------- 辨证与处方审核 ---------- */
  function diagnose(d) {
    const S = new Set(d.symptoms), TB = new Set(d.tongueBody), TC = new Set(d.tongueCoat), PU = new Set(d.pulse);
    return T.SYNDROMES.map(sy => {
      const mainHit = sy.main.filter(x => S.has(x)), minorHit = sy.minor.filter(x => S.has(x));
      const tHit = sy.tongue.filter(x => TB.has(x)), cHit = sy.coat.filter(x => TC.has(x)), pHit = sy.pulse.filter(x => PU.has(x));
      const cap = Math.min(sy.minor.length, 4), need = sy.pulseNeed || sy.pulse.length;
      const score = mainHit.length * 3 + Math.min(minorHit.length, cap) + (tHit.length ? 2 : 0) + (cHit.length ? 2 : 0) + (need ? 3 * Math.min(1, pHit.length / need) : 0);
      const total = sy.main.length * 3 + cap + (sy.tongue.length ? 2 : 0) + (sy.coat.length ? 2 : 0) + (need ? 3 : 0);
      return { sy: sy, score: score, ratio: score / total, mainHit: mainHit, minorHit: minorHit, tHit: tHit, cHit: cHit, pHit: pHit, missing: sy.main.filter(x => !S.has(x)) };
    }).filter(r => r.mainHit.length > 0 && r.score >= 5).sort((a, b) => b.ratio - a.ratio || b.score - a.score).slice(0, 5);
  }

  function checkRx(rx, ctx) {
    const out = [], herbs = rx.herbs.filter(h => h.name && h.name.trim());
    const names = herbs.map(h => h.name.trim());
    const has = keys => names.filter(n => keys.some(k => n.indexOf(k) >= 0));
    T.FAN.forEach(g => {
      const a = has(g.a).filter(n => !(g.not || []).some(x => n.indexOf(x) >= 0)), b = has(g.b);
      if (a.length && b.length) out.push({ lv: 'danger', text: '十八反：' + a.join('、') + ' 与 ' + b.join('、') + ' 同用（' + g.label + '）' });
    });
    T.WEI.forEach(pair => {
      const a = has([pair[0]]), b = has([pair[1]]);
      if (a.length && b.length) out.push({ lv: 'danger', text: '十九畏：' + a[0] + ' 与 ' + b[0] + ' 同用' });
    });
    has(T.BANNED).forEach(n => out.push({ lv: 'danger', text: n + ' 含马兜铃酸，已取消药用标准，请改用替代品' }));
    if (ctx && ctx.pregnant) {
      const f = has(T.PREG_FORBID), c = has(T.PREG_CAUTION).filter(n => f.indexOf(n) < 0);
      if (f.length) out.push({ lv: 'danger', text: '妊娠禁用：' + f.join('、') });
      if (c.length) out.push({ lv: 'warn', text: '妊娠慎用：' + c.join('、') });
    }
    herbs.forEach(h => {
      const n = h.name.trim();
      const key = Object.keys(T.DOSE_CAP).filter(k => n.indexOf(k) >= 0).sort((a, b) => b.length - a.length)[0];
      if (h.dose === '' || h.dose == null || !(h.dose > 0)) { out.push({ lv: 'warn', text: n + ' 未填剂量' }); return; }
      if (!key || h.unit !== 'g') return;
      const cap = T.DOSE_CAP[key];
      if (h.dose > cap[0]) out.push({ lv: 'warn', text: n + ' ' + h.dose + 'g 超过《中国药典》常用量上限 ' + cap[0] + 'g' + (cap[1] ? '（' + cap[1] + '）' : '') + '，请确认' });
      else if (/先煎/.test(cap[1]) && h.note !== '先煎') out.push({ lv: 'warn', text: n + ' 宜先煎久煎，请标注煎法' });
    });
    const dup = names.filter((n, i) => names.indexOf(n) !== i);
    if (dup.length) out.push({ lv: 'warn', text: '重复药味：' + Array.from(new Set(dup)).join('、') });
    return out;
  }

  /* ---------- 通用界面 ---------- */
  let toastTimer = 0;
  function toast(msg, err) {
    toastEl.textContent = msg; toastEl.className = 'toast' + (err ? ' err' : ''); toastEl.hidden = false;
    clearTimeout(toastTimer); toastTimer = setTimeout(() => { toastEl.hidden = true; }, 2600);
  }
  function openModal(html, wide) {
    modal.innerHTML = '<div class="modal-box' + (wide ? ' wide' : '') + '" role="dialog" aria-modal="true">' + html + '</div>';
    modal.hidden = false;
    const f = $('input,select,textarea,button', modal); if (f) f.focus();
  }
  function closeModal() { modal.hidden = true; modal.innerHTML = ''; pendingYes = null; }
  function confirmBox(title, body, yesLabel, onYes, danger) {
    pendingYes = onYes;
    openModal('<h2>' + esc(title) + '</h2><div>' + body + '</div><div class="acts"><button class="btn" data-act="modal-close">取消</button><button class="btn ' + (danger ? 'danger' : 'primary') + '" data-act="modal-yes">' + esc(yesLabel) + '</button></div>');
  }
  const go = to => { if (location.hash === '#' + to) route(); else location.hash = to; };

  function visitTable(list, showPatient) {
    if (!list.length) return '<p class="empty">暂无病历</p>';
    return '<div class="tw"><table class="list"><thead><tr><th>就诊时间</th>' + (showPatient ? '<th>患者</th>' : '') + '<th>类型</th><th>主诉</th><th>诊断</th><th>处方</th></tr></thead><tbody>' +
      list.map(v => {
        const p = P(v.patientId) || { name: '（已删除）' };
        return '<tr data-act="go" data-to="visit/' + v.id + '"><td class="nowrap">' + dTime(v.date) + '</td>' + (showPatient ? '<td class="nowrap">' + esc(p.name) + idTag(p) + (v.demo ? ' <span class="tag gray">示例</span>' : '') + '</td>' : '') +
          '<td><span class="tag' + (v.type === '初诊' ? ' zhu' : '') + '">' + v.type + '</span></td><td>' + esc(v.chief) + '</td><td>' + esc(dxText(v)) + '</td><td>' + esc(rxText(v)) + '</td></tr>';
      }).join('') + '</tbody></table></div>';
  }

  /* ---------- 舌象照片（压缩后存 IndexedDB，病历里只记编号） ---------- */
  const MAX_PHOTOS = 6;
  const phCache = new Map();
  // 一个 IndexedDB 仓库：照片放 tcm-clinic/photos，病历数据放 tcm-clinic-data/kv
  function mkStore(dbName, storeName) {
    let opened;
    const open = () => opened || (opened = new Promise((res, rej) => {
      const r = indexedDB.open(dbName, 1);
      r.onupgradeneeded = () => r.result.createObjectStore(storeName);
      r.onsuccess = () => res(r.result); r.onerror = () => { opened = null; rej(r.error); };
    }));
    const tx = (mode, fn) => open().then(d => new Promise((res, rej) => {
      const t = d.transaction(storeName, mode), q = fn(t.objectStore(storeName));
      t.oncomplete = () => res(q.result); t.onerror = t.onabort = () => rej(t.error);
    }));
    return { put: (id, v) => tx('readwrite', s => s.put(v, id)), get: id => tx('readonly', s => s.get(id)), del: id => tx('readwrite', s => s.delete(id)), keys: () => tx('readonly', s => s.getAllKeys()) };
  }
  const idb = mkStore('tcm-clinic', 'photos');
  const kv = mkStore('tcm-clinic-data', 'kv');
  const phPut = (id, url) => cryptoKey ? encStr(cryptoKey, url).then(o => idb.put(id, { enc: 1, iv: o.iv, ct: o.ct })) : idb.put(id, url);
  const phGet = id => idb.get(id).then(v => v && v.enc ? decStr(cryptoKey, v) : v);
  // 换密钥（设置 / 修改 / 取消密码）：先用旧密钥读出全部照片，再用新密钥写回
  async function rekey(newKey, newSalt) {
    await saveChain;
    const ks = await idb.keys().catch(() => []), vals = [];
    for (const k of ks) vals.push([k, await phGet(k)]);
    cryptoKey = newKey; saltB64 = newSalt;
    for (const x of vals) if (x[1]) await phPut(x[0], x[1]);
    save(); await saveChain;
  }
  function compress(file) {
    return new Promise((res, rej) => {
      const url = URL.createObjectURL(file), img = new Image();
      img.onload = () => {
        const k = Math.min(1, 1280 / Math.max(img.width, img.height)), c = document.createElement('canvas');
        c.width = Math.round(img.width * k); c.height = Math.round(img.height * k);
        c.getContext('2d').drawImage(img, 0, 0, c.width, c.height);
        URL.revokeObjectURL(url); res(c.toDataURL('image/jpeg', 0.82));
      };
      img.onerror = () => { URL.revokeObjectURL(url); rej(new Error('decode')); };
      img.src = url;
    });
  }
  function hydratePhotos(root) {
    (root || document).querySelectorAll('img[data-photo]:not([src])').forEach(img => {
      const id = img.dataset.photo, set = u => { if (u) img.src = u; else img.alt = '照片缺失'; };
      if (phCache.has(id)) set(phCache.get(id));
      else phGet(id).then(u => { if (u) phCache.set(id, u); set(u); }).catch(() => set(null));
    });
  }
  function gcPhotos() {
    if (storageBroken || locked) return;
    const keep = new Set();
    db.visits.concat(db.draft ? [db.draft] : []).forEach(v => (v.photos || []).forEach(p => keep.add(p.id)));
    idb.keys().then(ks => ks.filter(k => !keep.has(k)).forEach(k => { phCache.delete(k); idb.del(k); })).catch(() => {});
  }
  const tonguePh = v => (v.photos || []).filter(p => p.kind !== 'lab');
  const labPh = v => (v.photos || []).filter(p => p.kind === 'lab');
  const photoThumbs = (list, removable) => list.map(ph => '<figure class="ph"><img data-photo="' + ph.id + '" data-act="photo-view" data-id="' + ph.id + '" alt="' + (ph.kind === 'lab' ? '检查报告' : '舌象照片') + '">' + (removable ? '<button type="button" class="ph-x" data-act="photo-del" data-id="' + ph.id + '" aria-label="删除这张照片">×</button>' : '') + '</figure>').join('');
  const photoSec = v => tonguePh(v).length ? '<h3>舌象照片</h3><div class="phs">' + photoThumbs(tonguePh(v)) + '</div>' : '';
  const labSec = v => (v.labs ? '<h3>辅助检查</h3><p>' + esc(v.labs) + '</p>' : '') + (labPh(v).length ? (v.labs ? '' : '<h3>辅助检查</h3>') + '<div class="phs" style="margin-top:6px">' + photoThumbs(labPh(v)) + '</div>' : '');
  function renderPhotos() {
    if (!draft) return;
    [['#ph-strip', tonguePh(draft), 'ph-file'], ['#lab-strip', labPh(draft), 'lab-file']].forEach(x => {
      const el = $(x[0]); if (!el) return;
      el.innerHTML = photoThumbs(x[1], true) + (x[1].length < MAX_PHOTOS ? '<label class="ph ph-add">＋<span>拍照 / 选图</span><input type="file" class="vh" id="' + x[2] + '" accept="image/*" multiple></label>' : '');
      hydratePhotos(el);
    });
  }
  function addPhotos(files, kind) {
    const d = draft, room = MAX_PHOTOS - (kind === 'lab' ? labPh(d) : tonguePh(d)).length;
    const list = Array.from(files).filter(f => /^image\//.test(f.type));
    if (!list.length) return;
    if (room <= 0) { toast('每次就诊每类最多 ' + MAX_PHOTOS + ' 张照片', true); return; }
    let failed = 0;
    list.slice(0, room).reduce((chain, f) => chain.then(() => compress(f)).then(url => {
      const id = uid();
      d.photos.push(kind === 'lab' ? { id: id, at: new Date().toISOString(), kind: 'lab' } : { id: id, at: new Date().toISOString() }); phCache.set(id, url);
      return phPut(id, url).catch(err => { d.photos.splice(d.photos.findIndex(p => p.id === id), 1); phCache.delete(id); throw err; });
    }).catch(() => { failed++; }), Promise.resolve()).then(() => {
      if (draft === d) renderPhotos();
      save();
      if (failed) toast(failed + ' 张图片未能保存（HEIC 格式请先转成 JPG）', true);
      else if (list.length > room) toast('只加入了前 ' + room + ' 张，每次就诊最多 ' + MAX_PHOTOS + ' 张', true);
    });
  }
  /* 全屏看图：两指捏合或双击放大，拖动看细节；舌象可与上次对照，同一次就诊多张可左右翻 */
  const viewer = document.createElement('div');
  viewer.className = 'viewer'; viewer.hidden = true;
  viewer.setAttribute('role', 'dialog'); viewer.setAttribute('aria-modal', 'true');
  document.body.appendChild(viewer);
  let vw = null;
  function viewPhoto(id) {
    const has = v => (v.photos || []).some(p => p.id === id);
    const owner = draft && has(draft) ? draft : db.visits.find(has);
    if (!owner) return;
    const lab = owner.photos.find(p => p.id === id).kind === 'lab', list = lab ? labPh(owner) : tonguePh(owner);
    const prev = lab ? null : visitsOf(owner.patientId).filter(v => v.id !== owner.id && new Date(v.date) < new Date(owner.date) && tonguePh(v).length)[0];
    vw = { owner: owner, list: list, i: Math.max(0, list.findIndex(p => p.id === id)), prev: prev, lab: lab, compare: false };
    renderViewer();
  }
  function renderViewer() {
    const o = vw, cur = o.list[o.i], kind = o.lab ? '检查报告' : '舌象照片';
    const pane = (pid, v, tag) => '<div class="vw-pane"><img data-photo="' + pid + '" alt="' + kind + '" draggable="false">' +
      '<p class="vw-cap">' + (tag ? '<b>' + tag + '</b>　' : '') + dOnly(v.date) + (!o.lab && tongueText(v) ? '　' + esc(tongueText(v)) : '') + '</p></div>';
    viewer.innerHTML = '<div class="vw-bar"><span>' + kind + (o.list.length > 1 && !o.compare ? '　' + (o.i + 1) + ' / ' + o.list.length : '') + '<small>两指或双击放大，拖动看细节</small></span>' +
      '<span class="vw-acts">' + (o.prev ? '<button type="button" data-act="vw-compare">' + (o.compare ? '只看本次' : '对照上次') + '</button>' : '') + '<button type="button" data-act="vw-close" aria-label="关闭">✕ 关闭</button></span></div>' +
      '<div class="vw-body' + (o.compare ? ' two' : '') + '">' + (o.compare ? pane(tonguePh(o.prev)[0].id, o.prev, '上次') + pane(cur.id, o.owner, '本次') : pane(cur.id, o.owner, '')) +
      (o.list.length > 1 && !o.compare ? '<button type="button" class="vw-nav l" data-act="vw-nav" data-d="-1" aria-label="上一张">‹</button><button type="button" class="vw-nav r" data-act="vw-nav" data-d="1" aria-label="下一张">›</button>' : '') + '</div>';
    viewer.hidden = false; document.body.classList.add('vw-open');
    hydratePhotos(viewer);
    viewer.querySelectorAll('.vw-pane').forEach(zoomable);
  }
  function closeViewer() { if (!vw) return; viewer.hidden = true; viewer.innerHTML = ''; vw = null; document.body.classList.remove('vw-open'); }
  // 一个可缩放的看图区：缩放 1–6 倍，以手指或鼠标所在位置为中心
  function zoomable(pane) {
    const img = pane.querySelector('img'), pts = new Map();
    let s = 1, x = 0, y = 0, pinch = null, lastTap = 0;
    const apply = () => { img.style.transform = 'translate(' + x + 'px,' + y + 'px) scale(' + s + ')'; };
    const clamp = () => {
      if (s <= 1.01) { s = 1; x = 0; y = 0; return; }
      const r = pane.getBoundingClientRect(), mx = r.width * (s - 1) / 2, my = r.height * (s - 1) / 2;
      x = Math.max(-mx, Math.min(mx, x)); y = Math.max(-my, Math.min(my, y));
    };
    const zoomAt = (ns, cx, cy) => {
      const r = pane.getBoundingClientRect(), px = cx - r.left - r.width / 2, py = cy - r.top - r.height / 2;
      ns = Math.max(1, Math.min(6, ns));
      x = px - (px - x) * ns / s; y = py - (py - y) * ns / s; s = ns;
      clamp(); apply();
    };
    const dist = () => { const p = Array.from(pts.values()); return Math.hypot(p[0].x - p[1].x, p[0].y - p[1].y); };
    pane.addEventListener('pointerdown', e => {
      try { pane.setPointerCapture(e.pointerId); } catch (err) { /* 忽略 */ }
      pts.set(e.pointerId, { x: e.clientX, y: e.clientY });
      if (pts.size === 2) { pinch = { s: s, d: dist() }; lastTap = 0; return; }
      const now = Date.now();
      if (now - lastTap < 320) { zoomAt(s > 1 ? 1 : 2.5, e.clientX, e.clientY); lastTap = 0; } else lastTap = now;
    });
    pane.addEventListener('pointermove', e => {
      const last = pts.get(e.pointerId); if (!last) return;
      pts.set(e.pointerId, { x: e.clientX, y: e.clientY });
      if (pts.size === 2 && pinch && pinch.d) {
        const p = Array.from(pts.values());
        zoomAt(pinch.s * dist() / pinch.d, (p[0].x + p[1].x) / 2, (p[0].y + p[1].y) / 2);
      } else if (pts.size === 1 && s > 1) { x += e.clientX - last.x; y += e.clientY - last.y; clamp(); apply(); }
    });
    const up = e => { pts.delete(e.pointerId); if (pts.size < 2) pinch = null; };
    pane.addEventListener('pointerup', up); pane.addEventListener('pointercancel', up);
    pane.addEventListener('wheel', e => { e.preventDefault(); zoomAt(s * (e.deltaY < 0 ? 1.25 : 0.8), e.clientX, e.clientY); }, { passive: false });
  }

  /* ---------- 导入患者记录：患者端「随诊本 → 发给医生」生成的 .txt 文件 ----------
     文件上半是给人看的小结，分隔线下面是 JSON；按处方编号（就是病历编号）自动找到患者。
     文件来自患者手机，内容一律当不可信数据：逐项校验、转义后才显示 */
  const PR_MARK = '-----CARE-NOTEBOOK-REPORT-----';
  const PR_FEEL = ['很差', '较差', '一般', '较好', '很好'], PR_GFP = { g: '好', f: '一般', p: '差' }, PR_STOOL = { n: '正常', d: '偏干', l: '偏稀', x: '未解' };
  const own = (o, k) => typeof k === 'string' && Object.prototype.hasOwnProperty.call(o, k);
  const prMD = d => +d.slice(5, 7) + '/' + +d.slice(8, 10);
  let pr = null;
  function prDay(x) {
    return [x.taken ? '服药 ' + x.taken + ' 次' : '', x.feel ? '感觉' + PR_FEEL[x.feel - 1] : '', x.sleep ? '睡眠' + PR_GFP[x.sleep] : '', x.appetite ? '胃口' + PR_GFP[x.appetite] : '', x.stool ? '大便' + PR_STOOL[x.stool] : ''].filter(Boolean).join('，');
  }
  function prText(r) {
    const head = '【随诊本记录】' + (r.rx.formula || '处方') + (r.rx.start ? '，' + prMD(r.rx.start) + ' 起服' : '') + (r.due ? '，已服 ' + r.got + '/' + r.due + ' 次' : '') + '。';
    return [head].concat(r.days.filter(x => prDay(x) || x.note).map(x => prMD(x.d) + ' ' + [prDay(x), x.note].filter(Boolean).join('；'))).join('\n');
  }
  async function readReport(file, hintPid) {
    let txt = '', o = null;
    try { txt = await file.text(); } catch (e) { /* 读不了就当无效 */ }
    const i = txt.indexOf(PR_MARK);
    try { o = JSON.parse(i >= 0 ? txt.slice(i + PR_MARK.length) : txt); } catch (e) { o = null; }
    if (!o || o.app !== 'care-notebook' || o.kind !== 'report' || !o.rx || typeof o.rx !== 'object' || !Array.isArray(o.days)) { toast('这不是「随诊本」发来的患者记录文件', true); return; }
    const str = (v, n) => typeof v === 'string' || typeof v === 'number' ? String(v).slice(0, n) : '';
    const ymdOk = s => typeof s === 'string' && /^\d{4}-\d{2}-\d{2}$/.test(s);
    const src = o.photos && typeof o.photos === 'object' ? o.photos : {};
    const okPic = id => own(src, id) && typeof src[id] === 'string' && src[id].length < 4e6 && /^data:image\/(jpeg|png|webp);base64,[A-Za-z0-9+/]+=*$/.test(src[id]);
    const photos = {}, photoDay = {};
    const days = o.days.filter(x => x && ymdOk(x.d)).slice(0, 120).map(x => {
      const pics = (Array.isArray(x.photos) ? x.photos : []).slice(0, 3).filter(okPic);
      pics.forEach(id => { photos[id] = src[id]; photoDay[id] = x.d; });
      return { d: x.d, feel: [1, 2, 3, 4, 5].indexOf(x.feel) >= 0 ? x.feel : 0, sleep: own(PR_GFP, x.sleep) ? x.sleep : '', appetite: own(PR_GFP, x.appetite) ? x.appetite : '', stool: own(PR_STOOL, x.stool) ? x.stool : '', note: str(x.note, 500).replace(/\s+/g, ' ').trim(), taken: Math.min(9, Math.max(0, parseInt(x.taken, 10) || 0)), photos: pics };
    }).sort((a, b) => a.d < b.d ? -1 : 1);
    const num = v => Math.min(999, Math.max(0, parseInt(v, 10) || 0));
    const rx = { id: str(o.rx.id, 60), formula: str(o.rx.formula, 40), date: typeof o.rx.date === 'string' && !isNaN(Date.parse(o.rx.date)) ? o.rx.date : '', start: ymdOk(o.rx.start) ? o.rx.start : '' };
    const v = rx.id && V(rx.id), pid = v && P(v.patientId) ? v.patientId : '';
    pr = { at: typeof o.at === 'string' && !isNaN(Date.parse(o.at)) ? o.at : '', name: str(o.name, 20), rx: rx, got: num(o.got), due: num(o.due), days: days, photos: photos, photoDay: photoDay, pid: pid };
    const p = pid && P(pid), ids = Object.keys(photos), room = MAX_PHOTOS;
    const pickP = hintPid || (db.patients.find(x => pr.name && x.name === pr.name) || {}).id || '';
    const cell = s => '<td>' + (s ? esc(s) : '<span class="muted">—</span>') + '</td>';
    openModal('<h2>导入患者记录</h2><p class="fine">来自患者手机上的「随诊本」' + (pr.at ? '，' + dTime(pr.at) + ' 生成' : '') + (pr.name ? '，患者填的名字：' + esc(pr.name) : '') + '。</p>' +
      '<p style="margin:10px 0">处方：<b>' + esc(rx.formula || '—') + '</b>' + (rx.date ? '（' + dOnly(rx.date) + ' 开）' : '') + (pr.due ? '　已服 <b>' + pr.got + '</b> / ' + pr.due + ' 次' : '') + '</p>' +
      (p ? '<p style="margin:0 0 10px">患者：<b>' + esc(p.name) + '</b>　<span class="fine">按处方自动对应</span></p>'
        : '<label class="f"><span>' + (rx.id && !v ? '这张处方在这台电脑上找不到（可能是别的设备开的或已删除），' : '') + '请选择这是哪位患者</span><select id="pr-pid"><option value="">— 选择患者 —</option>' + db.patients.slice().sort((a, b) => a.name.localeCompare(b.name, 'zh')).map(x => '<option value="' + esc(x.id) + '"' + (x.id === pickP ? ' selected' : '') + '>' + esc(x.name) + (x.phone ? '　' + esc(x.phone) : '') + '</option>').join('') + '</select></label>') +
      (days.length ? '<div class="tw" style="max-height:260px;overflow:auto"><table class="list"><thead><tr><th>日期</th><th>服药</th><th>感觉</th><th>睡眠</th><th>胃口</th><th>大便</th><th>备注</th></tr></thead><tbody>' +
        days.map(x => '<tr><td class="nowrap">' + prMD(x.d) + '</td>' + cell(x.taken ? x.taken + ' 次' : '') + cell(x.feel ? PR_FEEL[x.feel - 1] : '') + cell(PR_GFP[x.sleep]) + cell(PR_GFP[x.appetite]) + cell(PR_STOOL[x.stool]) + cell(x.note) + '</tr>').join('') + '</tbody></table></div>'
        : '<p class="muted">没有每日记录。</p>') +
      (ids.length ? '<h3 style="margin:14px 0 8px">舌象照片 ' + ids.length + ' 张（勾选的加入本次接诊，每次最多 ' + room + ' 张）</h3><div class="phs">' +
        ids.map((id, k) => '<figure class="ph pr-ph"><img src="' + photos[id] + '" alt="舌象照片"><label><input type="checkbox" data-pr-ph="' + esc(id) + '"' + (k >= ids.length - room ? ' checked' : '') + '> ' + prMD(photoDay[id]) + '</label></figure>').join('') + '</div>' : '') +
      '<p class="fine" style="margin-top:12px">导入后打开这位患者的复诊接诊页：每日记录整理成一段文字加在「现病史」后面，勾选的照片放进舌象照片，都可以再修改。</p>' +
      '<div class="acts"><button class="btn" data-act="modal-close">取消</button><button class="btn primary" data-act="pr-import">导入到复诊接诊</button></div>', true);
  }
  async function prImport() {
    const r = pr; if (!r) return;
    const sel = $('#pr-pid'), p = P(r.pid || (sel ? sel.value : ''));
    if (!p) { toast('请先选择患者', true); return; }
    if (draftDirty() && (db.draft.id || db.draft.patientId !== p.id)) {
      const o = P(db.draft.patientId);
      toast('有一份' + (o ? ' ' + o.name + ' ' : '') + '未保存的接诊草稿，请先保存或丢弃再导入', true); return;
    }
    const picked = Array.from(modal.querySelectorAll('input[data-pr-ph]:checked')).map(x => x.dataset.prPh);
    closeModal(); pr = null;
    prepareDraft(p);
    const d = draft, txt = prText(r);
    d.hpi = d.hpi && d.hpi.trim() ? d.hpi.replace(/\s+$/, '') + '\n' + txt : txt;
    let room = MAX_PHOTOS - tonguePh(d).length, n = 0;
    for (const id of picked) {
      if (room <= 0) break;
      const nid = uid();
      d.photos.push({ id: nid, at: new Date(r.photoDay[id] + 'T12:00:00').toISOString(), from: 'patient' }); phCache.set(nid, r.photos[id]);
      try { await phPut(nid, r.photos[id]); room--; n++; } catch (e) { d.photos.splice(d.photos.findIndex(x => x.id === nid), 1); phCache.delete(nid); }
    }
    save();
    go('consult/' + p.id);
    toast('已导入每日记录 ' + r.days.length + ' 天' + (n ? '、舌象照片 ' + n + ' 张' : '') + (picked.length > n ? '（照片超出上限，只加了 ' + n + ' 张）' : '') + '，核对后保存病历');
  }
  const prBtn = pid => '<label class="btn">导入患者记录<input type="file" id="pr-file"' + (pid ? ' data-pid="' + pid + '"' : '') + ' accept=".txt,.json,text/plain,application/json" hidden></label>';

  /* ---------- 工作台 ---------- */
  function backupBanner() {
    const b = backupInfo();
    if (!b.due) return '';
    const exp = b.at ? '已经 ' + b.days + ' 天没有导出备份文件了' : '还没有导出过备份文件';
    const msg = !b.sync ? exp + '。数据只存在这台电脑的浏览器里，电脑或浏览器出问题就会丢失，建议每周导出一次。'
      : b.syncDue ? (b.syncDays === null ? 'GitHub 同步还没有成功过' : 'GitHub 同步已经 ' + b.syncDays + ' 天没有成功了') + '，请到「设置与备份」检查同步。' + (b.exportDue ? exp + '。' : '')
      : exp + '。同步能防电脑出事，但误删、改错也会一起同步上去，建议每月另外导出一份存好。';
    return '<div class="banner"><span>' + msg + '</span><span class="acts">' + (b.syncDue ? '<button class="btn sm" data-act="go" data-to="settings">检查同步</button>' : '') + (b.exportDue ? '<button class="btn sm" data-act="export">导出备份文件</button>' : '') + '</span></div>';
  }
  function vDashboard() {
    const today = db.visits.filter(v => isToday(v.date)).length;
    const week = db.visits.filter(v => Date.now() - new Date(v.date) < 7 * 864e5).length;
    const recent = db.visits.slice().sort(byDateDesc).slice(0, 10);
    const dp = draftDirty() && P(db.draft.patientId);
    const hasDemo = db.patients.some(p => p.demo), bk = backupInfo();
    return '<header class="head"><div><h1>工作台</h1><p class="sub">' + new Date().toLocaleDateString('zh-CN', { year: 'numeric', month: 'long', day: 'numeric', weekday: 'long' }) + '</p></div>' +
      '<div class="acts">' + prBtn() + '<button class="btn" data-act="go" data-to="consult">已有患者接诊</button><button class="btn primary" data-act="patient-form" data-then="consult">新患者接诊</button></div></header>' +
      (dp ? '<div class="banner"><span>有一份未保存的接诊草稿：' + esc(dp.name) + '</span><span class="acts"><button class="btn sm" data-act="go" data-to="consult/' + dp.id + (db.draft.id ? '/edit/' + db.draft.id : '') + '">继续填写</button><button class="btn sm" data-act="draft-drop">丢弃</button></span></div>' : '') +
      backupBanner() +
      (hasDemo ? '<div class="banner info"><span>下面带「示例」标记的患者和病历是演示数据，方便你先试用。</span><button class="btn sm" data-act="demo-clear">清除示例数据</button></div>' : '') +
      '<p class="sum">今日接诊 <b>' + today + '</b> 人次<i></i>近 7 日 <b>' + week + '</b> 人次<i></i>在档患者 <b>' + db.patients.length + '</b> 人<i></i>病历 <b>' + db.visits.length + '</b> 份' + (bk.real ? '<i></i>上次导出备份 <b>' + (bk.at ? agoText(bk.days) : '无') + '</b>' : '') + '</p>' +
      '<section class="card"><h2>最近病历</h2>' + visitTable(recent, true) + '</section>';
  }

  /* ---------- 患者 ---------- */
  // 病历号 / ID：手动填写（如老师门诊的门诊号），存在患者的 mrn 上，和系统内部编号分开
  const idTag = p => p && p.mrn ? ' <span class="tag mrn">ID ' + esc(p.mrn) + '</span>' : '';
  function patientRows(q, pick) {
    q = (q || '').trim().toLowerCase();
    const list = db.patients.filter(p => !q || p.name.toLowerCase().indexOf(q) >= 0 || (p.phone || '').indexOf(q) >= 0 || String(p.mrn || '').toLowerCase().indexOf(q) >= 0)
      .map(p => ({ p: p, vs: visitsOf(p.id) })).sort((a, b) => new Date((b.vs[0] || b.p).date || b.p.createdAt) - new Date((a.vs[0] || a.p).date || a.p.createdAt));
    if (!list.length) return '<p class="empty">' + (q ? '没有匹配的患者' : '还没有患者，点右上角「新建患者」开始') + '</p>';
    return '<div class="tw"><table class="list"><thead><tr><th>姓名</th><th>性别</th><th>年龄</th><th>电话</th><th>过敏史</th><th>就诊</th><th>最近就诊</th><th></th></tr></thead><tbody>' +
      list.map(x => '<tr data-act="go" data-to="' + (pick ? 'consult/' : 'patient/') + x.p.id + '"><td class="nowrap"><b>' + esc(x.p.name) + '</b>' + idTag(x.p) + (x.p.demo ? ' <span class="tag gray">示例</span>' : '') + '</td><td>' + esc(x.p.gender) + '</td><td class="nowrap">' + ageText(x.p) + '</td><td>' + esc(x.p.phone || '—') + '</td><td>' + (x.p.allergy ? '<span class="allergy">' + esc(x.p.allergy) + '</span>' : '<span class="muted">无</span>') + '</td><td>' + x.vs.length + ' 次</td><td class="nowrap">' + (x.vs[0] ? dOnly(x.vs[0].date) : '—') + '</td><td><button class="btn sm" data-act="go" data-to="consult/' + x.p.id + '">接诊</button></td></tr>').join('') +
      '</tbody></table></div>';
  }
  function vPatients(pick) {
    return '<header class="head"><div><h1>' + (pick ? '接诊' : '患者档案') + '</h1><p class="sub">' + (pick ? '选择一位患者开始接诊，或新建患者' : '共 ' + db.patients.length + ' 位患者') + '</p></div>' +
      '<div class="acts"><input id="pq" type="search" placeholder="搜索姓名 / 电话 / ID" data-pick="' + (pick ? 1 : '') + '" style="width:200px"><button class="btn primary" data-act="patient-form" data-then="' + (pick ? 'consult' : '') + '">新建患者</button></div></header>' +
      '<section class="card"><div id="plist">' + patientRows('', pick) + '</div></section>';
  }
  const HIST = [
    { k: 'history', label: '既往史', short: '既往', ph: '既往疾病、手术外伤、输血、长期用药等' },
    { k: 'personal', label: '个人史', short: '个人', ph: '吸烟饮酒、作息、饮食偏好、职业、居住环境等' },
    { k: 'marital', label: '婚育史', short: '婚育', ph: '婚否、生育情况（孕 _ 产 _）、配偶健康等' },
    { k: 'menses', label: '月经史', short: '月经', ph: '初潮年龄、周期、经期、经量、末次月经、绝经年龄等', female: true },
    { k: 'family', label: '家族史', short: '家族', ph: '直系亲属主要疾病、遗传病等' }
  ];
  const histFields = p => HIST.filter(h => !h.female || p.gender !== '男' || p[h.k]);
  // 已填的病史一项一行；没填的合在一行「补充：个人史 家族史…」
  function histRows(p) {
    const fs = histFields(p), done = fs.filter(h => p[h.k]), todo = fs.filter(h => !p[h.k]);
    const btn = (h, t) => p.id ? '<button type="button" class="link" data-act="hist-form" data-id="' + p.id + '" data-f="' + h.k + '">' + t + '</button>' : '';
    return done.map(h => '<div class="hist"><dt>' + h.label + '</dt><dd>' + esc(p[h.k]) + ' ' + btn(h, '编辑') + '</dd></div>').join('') +
      (todo.length && p.id ? '<div class="hist"><dt>' + (done.length ? '补充病史' : '病史') + '</dt><dd class="hist-add">' + todo.map(h => btn(h, '+ ' + h.label)).join('') + '</dd></div>' : '');
  }
  function patientInfo(p) {
    return '<dl class="info">' + (p.mrn ? '<div><dt>病历号 / ID</dt><dd>' + esc(p.mrn) + '</dd></div>' : '') + '<div><dt>性别 / 年龄</dt><dd>' + esc(p.gender) + ' · ' + ageText(p) + (p.birth ? '（' + esc(p.birth) + '）' : '') + '</dd></div><div><dt>电话</dt><dd>' + esc(p.phone || '—') + '</dd></div><div><dt>过敏史</dt><dd>' + (p.allergy ? '<span class="allergy">' + esc(p.allergy) + '</span>' : '无') + '</dd></div>' + histRows(p) + (p.note ? '<div><dt>备注</dt><dd>' + esc(p.note) + '</dd></div>' : '') + '</dl>';
  }
  function vPatient(p) {
    const vs = visitsOf(p.id);
    return '<header class="head"><div><h1>' + esc(p.name) + idTag(p) + (p.demo ? ' <span class="tag gray">示例</span>' : '') + '</h1><p class="sub"><a class="link" href="#patients">患者档案</a> / 详情</p></div>' +
      '<div class="acts"><button class="btn danger" data-act="patient-del" data-id="' + p.id + '">删除</button><button class="btn" data-act="patient-form" data-id="' + p.id + '">编辑资料</button>' + prBtn(p.id) + '' + (vs.length ? '<button class="btn" data-act="go" data-to="consult/' + p.id + '/copy">复诊（沿用上次）</button>' : '') + '<button class="btn primary" data-act="go" data-to="consult/' + p.id + '">接诊</button></div></header>' +
      '<section class="card"><h2>基本资料</h2>' + patientInfo(p) + '</section>' +
      (vs.some(v => tonguePh(v).length) ? '<section class="card"><h2>舌象变化</h2><div class="ph-tl">' + vs.filter(v => tonguePh(v).length).reverse().map(v => '<div><div class="phs">' + photoThumbs(tonguePh(v)) + '</div><p class="cap">' + dOnly(v.date) + ' ' + v.type + (tongueText(v) ? '<br>' + esc(tongueText(v)) : '') + '</p></div>').join('') + '</div></section>' : '') +
      '<section class="card"><h2>就诊记录（' + vs.length + '）</h2>' + (vs.length ? '<div class="tl">' + vs.map(v => '<div class="tl-i" data-act="go" data-to="visit/' + v.id + '"><div class="tl-d">' + dTime(v.date) + '<br><span class="tag' + (v.type === '初诊' ? ' zhu' : '') + '">' + v.type + '</span></div><div><b>' + esc(v.chief) + '</b><br>' + esc(dxText(v)) + (v.method ? '　治法：' + esc(v.method) : '') + '<br><span class="muted">' + esc(rxText(v)) + '</span></div></div>').join('') + '</div>' : '<p class="empty">尚无就诊记录</p>') + '</section>';
  }
  function patientForm(id, then) {
    const p = id ? P(id) : { name: '', gender: '女', birth: '', phone: '', allergy: '', history: '', note: '' };
    const age = id ? ageOf(p) : null;
    openModal('<h2>' + (id ? '编辑患者资料' : '新建患者') + '</h2><form id="pf" data-id="' + (id || '') + '" data-then="' + (then || '') + '" autocomplete="off"><div class="g2">' +
      '<label class="f req"><span>姓名</span><input type="text" name="name" id="pf-name" required value="' + esc(p.name) + '"></label>' +
      '<label class="f"><span>性别</span><select name="gender" id="pf-gender"><option' + (p.gender === '女' ? ' selected' : '') + '>女</option><option' + (p.gender === '男' ? ' selected' : '') + '>男</option></select></label>' +
      '<label class="f span2"><span>病历号 / ID（可选）</span><input type="text" name="mrn" id="pf-mrn" maxlength="40" placeholder="如老师门诊的门诊号，用来查找和归类" value="' + esc(p.mrn || '') + '"></label>' +
      '<label class="f"><span>出生日期</span><input type="date" name="birth" id="pf-birth" value="' + esc(p.birth || '') + '"></label>' +
      '<label class="f"><span>或直接填年龄</span><input type="number" name="age" id="pf-age" min="0" max="120" value="' + (age == null ? '' : age) + '"></label>' +
      '<label class="f"><span>电话</span><input type="tel" name="phone" id="pf-phone" value="' + esc(p.phone || '') + '"></label>' +
      '<label class="f"><span>过敏史</span><input type="text" name="allergy" id="pf-allergy" placeholder="无则留空" value="' + esc(p.allergy || '') + '"></label>' +
      '<label class="f span2"><span>既往史</span><textarea name="history" id="pf-history" rows="3" placeholder="既往疾病、手术外伤、输血、长期用药等">' + esc(p.history || '') + '</textarea></label>' +
      '<details class="span2 pf-more"' + (HIST.some(h => h.k !== 'history' && p[h.k]) ? ' open' : '') + '><summary>更多病史（个人史、婚育史、月经史、家族史）</summary><div class="g2" style="margin-top:10px">' +
      HIST.filter(h => h.k !== 'history').map(h => '<label class="f span2"><span>' + h.label + (h.female ? '（女性）' : '') + '</span><textarea name="' + h.k + '" id="pf-' + h.k + '" rows="2" placeholder="' + h.ph + '">' + esc(p[h.k] || '') + '</textarea></label>').join('') + '</div></details>' +
      '<label class="f span2"><span>备注</span><input type="text" name="note" id="pf-note" value="' + esc(p.note || '') + '"></label>' +
      '</div><div class="acts"><button type="button" class="btn" data-act="modal-close">取消</button><button class="btn primary">' + (then === 'consult' ? '保存并接诊' : '保存') + '</button></div></form>');
  }
  function savePatient(form) {
    const f = new FormData(form), id = form.dataset.id;
    const name = String(f.get('name')).trim();
    if (!name) { toast('请填写姓名', true); return; }
    const p = id ? P(id) : { id: uid(), createdAt: new Date().toISOString() };
    touch(p); p.name = name; p.gender = f.get('gender'); p.birth = f.get('birth') || '';
    p.birthYear = !p.birth && f.get('age') !== '' ? new Date().getFullYear() - Number(f.get('age')) : null;
    p.phone = String(f.get('phone')).trim(); p.allergy = String(f.get('allergy')).trim(); HIST.forEach(h => { const val = String(f.get(h.k) || '').trim(); if (val) p[h.k] = val; else delete p[h.k]; }); p.note = String(f.get('note')).trim();
    const mrn = String(f.get('mrn') || '').trim();
    if (mrn) p.mrn = mrn; else delete p.mrn;
    const same = mrn ? db.patients.find(x => x !== p && String(x.mrn || '').trim() === mrn) : null;
    if (!id) db.patients.push(p);
    save(); closeModal(); toast(same ? '已保存。注意：ID ' + mrn + ' 和「' + same.name + '」重复' : id ? '资料已更新' : '患者已建档', !!same);
    go(form.dataset.then === 'consult' ? 'consult/' + p.id : 'patient/' + p.id);
  }

  /* ---------- 接诊 ---------- */
  function blankDraft(p) {
    return { id: null, patientId: p.id, date: new Date().toISOString(), type: visitsOf(p.id).length ? '复诊' : '初诊', pregnant: false, chief: '', hpi: '', symptoms: [], tongueBody: [], tongueCoat: [], pulse: [], exam: '', labs: '', disease: '', western: '', syndrome: '', method: '', effect: '', photos: [], rx: { formula: '', herbs: [], doses: 7, usage: DEFAULT_USAGE }, advice: '' };
  }
  const prevOf = d => visitsOf(d.patientId).filter(v => v.id !== d.id && new Date(v.date) < new Date(d.date))[0] || null;
  function prevCard(v, d) {
    if (!v) return '';
    return '<section class="card prevc"><details><summary><b>上次就诊</b>' + dOnly(v.date) + ' ' + v.type + '　' + esc(dxText(v)) + '　' + esc(rxText(v)) + '</summary><div class="rec">' +
      '<h3>主诉</h3><p>' + esc(v.chief) + '</p>' + (fourText(v) ? '<h3>四诊</h3><p>' + esc(fourText(v)) + '</p>' : '') + photoSec(v) + labSec(v) + (v.method ? '<h3>治法</h3><p>' + esc(v.method) + '</p>' : '') +
      (v.rx.herbs.length ? '<h3>处方　' + esc(v.rx.formula) + '</h3><div class="herbs">' + v.rx.herbs.map(h => '<span>' + herbLabel(h) + '</span>').join('') + '</div>' : '') + (v.advice ? '<h3>医嘱</h3><p>' + esc(v.advice) + '</p>' : '') + '</div></details>' +
      '<div class="prev-foot"><p class="fine" id="sx-diff"></p><button type="button" class="btn sm primary" data-act="import-prev">导入上次内容</button><label>上次治疗的疗效<select data-bind="effect" id="c-effect">' + ['', '痊愈', '显效', '有效', '无效'].map(e => '<option value="' + e + '"' + ((d.effect || '') === e ? ' selected' : '') + '>' + (e || '未评价') + '</option>').join('') + '</select></label></div></section>';
  }
  function updateDiff() {
    const el = $('#sx-diff'); if (!el || !draft) return;
    const prev = prevOf(draft); if (!prev) return;
    if (!useFour()) { el.textContent = '点开上面一行可查看上次的病历和处方。'; return; }
    const now = draft.symptoms, was = prev.symptoms;
    const gone = was.filter(x => now.indexOf(x) < 0), added = now.filter(x => was.indexOf(x) < 0), kept = was.length - gone.length;
    el.textContent = !now.length ? '下方带红色底线的选项是上次就诊时的所见，便于对照。'
      : '与上次相比：' + [gone.length ? '已消失 ' + gone.join('、') : '', kept ? '仍有 ' + kept + ' 项' : '', added.length ? '新增 ' + added.join('、') : ''].filter(Boolean).join('；');
  }
  function fxOptions() {
    const cs = Array.from(new Set(T.FORMULAS.map(f => f.cat)));
    return '<option value="">从方剂库选方…</option>' +
      (db.myFormulas.length ? '<optgroup label="我的常用方">' + db.myFormulas.map(f => '<option value="my:' + f.id + '">' + esc(f.name) + '</option>').join('') + '</optgroup>' : '') +
      cs.map(c => '<optgroup label="' + c + '">' + T.FORMULAS.filter(f => f.cat === c).map(f => '<option>' + f.name + '</option>').join('') + '</optgroup>').join('');
  }
  // 四诊点选区（含辨证参考、随症加味）默认关闭，在「设置与备份」里可打开
  const useFour = () => db.settings.showFour === true;
  function prepareDraft(p, mode, vid) {
    if (mode === 'edit' && V(vid)) {
      draft = db.draft && db.draft.id === vid ? db.draft : clone(V(vid));
    } else if (mode === 'copy') {
      const last = visitsOf(p.id)[0];
      draft = blankDraft(p);
      if (last) (useFour() ? ['symptoms', 'tongueBody', 'tongueCoat', 'pulse'] : []).concat(['disease', 'western', 'syndrome', 'method', 'rx', 'pregnant']).forEach(k => { draft[k] = clone(last[k]); });
      draft.type = '复诊';
      history.replaceState(null, '', '#consult/' + p.id);
    } else {
      draft = db.draft && db.draft.patientId === p.id && !db.draft.id ? db.draft : blankDraft(p);
    }
    delete draft.demo;
    draft.photos = draft.photos || [];
    db.draft = draft;
  }
  function vConsult(p) {
    const d = draft;
    const chips = (g, items) => items.map(v => '<button type="button" class="chip' + (d[g].indexOf(v) >= 0 ? ' on' : '') + (prev && prev[g].indexOf(v) >= 0 ? ' was" title="上次就诊时有' : '') + '" data-act="chip" data-g="' + g + '" data-v="' + v + '" aria-pressed="' + (d[g].indexOf(v) >= 0) + '">' + v + '</button>').join('');
    const row = (label, g, items, key) => '<div class="sx-row' + (key ? ' key' : '') + '"><span class="sx-l">' + label + '</span><div class="chips">' + chips(g, items) + '</div></div>';
    const local = new Date(new Date(d.date) - new Date().getTimezoneOffset() * 60000).toISOString().slice(0, 16);
    const prev = prevOf(d);
    const four = useFour(), steps = four ? ['一', '二', '三', '四', '五', '六'] : ['一', '', '二', '三', '四', '五'];
    const photoHint = '最多 ' + MAX_PHOTOS + ' 张，自动压缩后保存在本机；也可以按 Ctrl+V 直接粘贴截图。点缩略图放大' + (prev ? '，并与上次的舌象对照' : '') + '。';
    return '<header class="head"><div><h1>' + (d.id ? '修改病历' : '接诊') + '</h1><p class="sub"><a class="link" href="#patient/' + p.id + '">' + esc(p.name) + '</a> / ' + (d.id ? '修改 ' + dOnly(d.date) + ' 的病历' : '新病历（自动存草稿）') + '</p></div></header>' +
      '<div class="consult' + (four ? '' : ' nofour') + '">' +
      '<section class="card ptbar"><span class="nm">' + esc(p.name) + idTag(p) + '</span><span>' + esc(p.gender) + ' · ' + ageText(p) + '</span>' +
      (p.allergy ? '<span class="allergy">过敏：' + esc(p.allergy) + '</span>' : '') + '<span class="muted pt-hist">' + histFields(p).filter(h => p[h.k]).map(h => h.short + '：' + esc(p[h.k])).join('<br>') + ' <button type="button" class="link" data-act="hist-form" data-id="' + p.id + '">' + (histFields(p).some(h => p[h.k]) ? '编辑病史' : '添加病史') + '</button></span>' +
      '<label>就诊<select data-bind="type" id="c-type" style="width:auto"><option' + (d.type === '初诊' ? ' selected' : '') + '>初诊</option><option' + (d.type === '复诊' ? ' selected' : '') + '>复诊</option></select></label>' +
      '<label>时间<input type="datetime-local" data-bind="date" id="c-date" value="' + local + '"></label>' +
      (p.gender === '女' ? '<label><input type="checkbox" data-bind="pregnant" id="c-preg"' + (d.pregnant ? ' checked' : '') + '>妊娠期</label>' : '') + '</section>' + prevCard(prev, d) +

      '<section class="card"><h2><span class="step">一</span>主诉与病史</h2><div class="g2"><label class="f req span2"><span>主诉</span><input type="text" data-bind="chief" id="c-chief" placeholder="主要症状 + 持续时间，如：胃脘胀痛反复半年，加重 1 周" value="' + esc(d.chief) + '"></label>' +
      '<label class="f span2"><span>' + (four ? '现病史' : '现病史（含四诊所见、舌脉）') + '</span><textarea data-bind="hpi" id="c-hpi" rows="' + (four ? 3 : 7) + '" placeholder="' + (four ? '起病诱因、症状演变、诊治经过、现在症' : '起病诱因、症状演变、诊治经过、现在症；望闻问切所见，舌象、脉象') + '">' + esc(d.hpi) + '</textarea></label>' +
      (four ? '' : '<div class="span2"><span class="sx-l">舌象照片（可选）</span><div class="phs" id="ph-strip" style="margin-top:6px"></div><p class="fine" style="margin-top:6px">' + photoHint + '</p></div>') + '</div></section>' +

      (four ? '<section class="card"><h2><span class="step">二</span>四诊采集</h2>' +
      T.SYMPTOM_GROUPS.map(g => row(g.name, 'symptoms', g.items)).join('') +
      row('舌质', 'tongueBody', T.TONGUE_BODY, true) + row('舌苔', 'tongueCoat', T.TONGUE_COAT, true) +
      '<div class="sx-row key"><span class="sx-l">舌象照片</span><div><div class="phs" id="ph-strip"></div><p class="fine" style="margin-top:6px">' + photoHint + '</p></div></div>' +
      row('脉象', 'pulse', T.PULSES, true) +
      '<label class="f" style="margin-top:12px"><span>四诊补充（上面没有的症状、体征、检查结果）</span><textarea data-bind="exam" id="c-exam" rows="2">' + esc(d.exam) + '</textarea></label></section>' +

      '<aside class="sg-col"><div class="sg-wrap"><h2>辨证参考</h2><p class="fine">按已选症状、舌、脉与证型库逐条比对，实时更新。</p><div id="suggest"></div></div></aside>' : '') +

      '<section class="card"><h2><span class="step">' + steps[2] + '</span>辅助检查</h2>' +
      '<textarea data-bind="labs" id="c-labs" rows="3" placeholder="血压、血常规、生化、影像、心电图、胃镜等结果，没有可留空">' + esc(d.labs || '') + '</textarea>' +
      '<div class="chips" style="margin-top:8px">' + LAB_ITEMS.map(a => '<button type="button" class="chip" data-act="lab-add" data-v="' + a + '">+ ' + a.replace('：', '') + '</button>').join('') + '</div>' +
      '<p class="sx-l" style="margin-top:12px">检查报告照片（可选）</p><div class="phs" id="lab-strip" style="margin-top:6px"></div>' +
      '<p class="fine" style="margin-top:6px">化验单、影像报告可以直接拍照，最多 ' + MAX_PHOTOS + ' 张；光标在上面的文字框里时按 Ctrl+V 粘贴的截图会放到这里。</p></section>' +

      '<section class="card"><h2><span class="step">' + steps[3] + '</span>诊断</h2><div class="g4">' +
      '<label class="f"><span>中医病名</span><input type="text" data-bind="disease" id="c-disease" list="disease-list" value="' + esc(d.disease) + '"></label>' +
      '<label class="f"><span>证型</span><input type="text" data-bind="syndrome" id="c-syndrome" value="' + esc(d.syndrome) + '"></label>' +
      '<label class="f"><span>治法</span><input type="text" data-bind="method" id="c-method" value="' + esc(d.method) + '"></label>' +
      '<label class="f"><span>西医诊断</span><input type="text" data-bind="western" id="c-western" value="' + esc(d.western) + '"></label></div></section>' +

      '<section class="card"><h2><span class="step">' + steps[4] + '</span>处方</h2>' +
      '<div class="rx-tools"><select id="fx-pick" aria-label="从方剂库选方">' + fxOptions() + '</select>' +
      '<button type="button" class="btn" data-act="fx-pick" data-mode="replace">载入</button><button type="button" class="btn" data-act="fx-pick" data-mode="merge">合方</button></div>' +
      '<label class="f" style="margin-bottom:10px"><span>方名</span><input type="text" data-bind="rx.formula" id="c-formula" placeholder="如：柴胡疏肝散加减" value="' + esc(d.rx.formula) + '"></label>' +
      '<p class="fine" style="margin-bottom:6px">在最后一行直接打药名和剂量，打完会自动出现新的一行。药名框里写「黄芪30」也会自动分成药名和剂量。</p>' +
      '<div class="rx-grid" id="rx-body"></div><div class="rx-add" id="rx-add"></div>' +
      '<div class="rx-tools" style="margin-top:12px"><button type="button" class="btn" data-act="rx-text">整方文本编辑</button><button type="button" class="btn" data-act="my-save">存为常用方</button><button type="button" class="btn" data-act="rx-undo">撤销</button><button type="button" class="btn danger" data-act="rx-clear">清空</button></div>' +
      '<details class="rx-more"><summary>一句话快速输入（可选）</summary>' +
      '<div class="rx-cmd"><input type="text" id="rx-quick" list="rx-list" enterkeyhint="done" autocomplete="off" placeholder="例：柴胡疏肝散 加 延胡索10 海螵蛸15 去 川芎" aria-label="一句话输入方名或药物"><button type="button" class="btn primary" data-act="rx-go">确定</button></div>' +
      '<datalist id="rx-list">' + fxNames().map(f => '<option value="' + esc(f.name) + '">').join('') + T.ALL_HERBS.map(h => '<option value="' + h + '">').join('') + '</datalist>' +
      '<p class="fine" style="margin-top:6px">可以写：方名（载入整方）、合 方名（合方）、药名+剂量（加药或改剂量）、去 药名（删药）。</p></details>' +
      '<div class="rx-meta"><label>剂数<input type="number" min="1" max="60" data-bind="rx.doses" id="c-doses" value="' + d.rx.doses + '"></label><label class="use">用法<input type="text" data-bind="rx.usage" id="c-usage" value="' + esc(d.rx.usage) + '"></label><span class="rx-total" id="rx-total"></span></div>' +
      '<div class="warns" id="rx-warn"></div></section>' +

      '<section class="card"><h2><span class="step">' + steps[5] + '</span>医嘱</h2><textarea data-bind="advice" id="c-advice" rows="2" placeholder="饮食起居宜忌、复诊时间">' + esc(d.advice) + '</textarea><div class="chips" style="margin-top:8px">' + ADVICE.map(a => '<button type="button" class="chip" data-act="advice" data-v="' + a + '">+ ' + a + '</button>').join('') + '</div></section>' +

      '<div class="savebar"><button class="btn" data-act="consult-cancel">' + (d.id ? '放弃修改' : '放弃本次接诊') + '</button><button class="btn" data-act="consult-save">保存病历</button><button class="btn primary" data-act="consult-save" data-print="1">保存并打印处方</button></div>' +
      '</div>';
  }
  function updateSuggest() {
    const el = $('#suggest'); if (!el || !draft) return;
    const rs = diagnose(draft);
    if (!rs.length) {
      const n = draft.symptoms.length + draft.tongueBody.length + draft.tongueCoat.length + draft.pulse.length;
      el.innerHTML = '<p class="empty">' + (n ? '已选条目还不足以匹配证型，继续补充主症和舌脉。' : '在左侧点选症状、舌象、脉象后，这里会列出相符的证型、治法和代表方。') + '</p>';
      return;
    }
    el.innerHTML = rs.map(r => {
      const pct = Math.round(r.ratio * 100);
      const hits = r.mainHit.concat(r.minorHit, r.tHit.map(x => '舌' + x), r.cHit.map(x => '苔' + x), r.pHit.map(x => '脉' + x));
      return '<article class="sg"><header><h3>' + r.sy.name + '</h3><span class="lv' + (pct >= 70 ? ' hi' : '') + '">' + (pct >= 70 ? '高度相符' : pct >= 45 ? '较相符' : '部分相符') + ' ' + pct + '%</span></header>' +
        '<div class="bar"><i style="width:' + pct + '%"></i></div>' +
        '<p><b>相符</b>' + hits.join(' · ') + '</p>' +
        (r.missing.length ? '<p class="miss"><b>可追问</b>' + r.missing.join(' · ') + '</p>' : '') +
        '<p><b>治法</b>' + r.sy.method + '</p>' +
        '<div class="sg-act"><button type="button" class="btn sm primary" data-act="adopt" data-sy="' + r.sy.name + '">采用此证</button>' + r.sy.formulas.map(f => '<button type="button" class="btn sm" data-act="adopt" data-sy="' + r.sy.name + '" data-fx="' + f + '">' + f + '</button>').join('') + '</div></article>';
    }).join('');
  }
  // 一行药；i 为 'new' 时是末尾的空白行，打字后自动变成正式的一行
  function rxRow(h, i) {
    const blank = i === 'new';
    h = h || { name: '', dose: '', unit: 'g', note: '' };
    return '<div class="rx-row' + (blank ? ' blank' : '') + '" data-i="' + i + '"><span class="n">' + (blank ? '+' : i + 1) + '</span>' +
      '<input type="text" data-hf="name" id="h-name-' + i + '" list="herb-list" enterkeyhint="next" autocomplete="off" aria-label="药名" placeholder="' + (blank ? '药名' : '') + '" value="' + esc(h.name) + '">' +
      '<input type="text" inputmode="decimal" data-hf="dose" id="h-dose-' + i + '" enterkeyhint="next" autocomplete="off" aria-label="剂量" placeholder="' + (blank ? '剂量' : '') + '" value="' + h.dose + '">' +
      '<select data-hf="unit" id="h-unit-' + i + '" aria-label="单位">' + UNITS.map(u => '<option' + (u === h.unit ? ' selected' : '') + '>' + u + '</option>').join('') + '</select>' +
      '<select data-hf="note" id="h-note-' + i + '" aria-label="煎法">' + NOTES.map(n => '<option value="' + n + '"' + (n === h.note ? ' selected' : '') + '>' + (n || '煎法') + '</option>').join('') + '</select>' +
      (blank ? '<span></span><span></span>' : rowBtns(i, h.name)) + '</div>';
  }
  const rowBtns = (i, name) => '<button type="button" class="x add" data-act="rx-ins" data-i="' + i + '" aria-label="在下面插入一味药">+</button><button type="button" class="x" data-act="rx-del" data-i="' + i + '" aria-label="删除 ' + esc(name || '') + '">×</button>';
  let rxKeep = -1;   // 刚用「+」插入的空行，渲染时不要当作空行清掉
  function renderRx() {
    const el = $('#rx-body'); if (!el || !draft) return;
    draft.rx.herbs = draft.rx.herbs.filter((h, i) => h.name.trim() || h.dose !== '' || i === rxKeep);
    rxKeep = -1;
    el.innerHTML = draft.rx.herbs.map(rxRow).join('') + rxRow(null, 'new');
    renderRxMeta();
  }
  // 空白行里开始打字：把它记成一味新药，并在后面补一个新的空白行
  function promoteBlank(row) {
    const i = draft.rx.herbs.length;
    draft.rx.herbs.push({ name: '', dose: '', unit: row.querySelector('[data-hf=unit]').value, note: row.querySelector('[data-hf=note]').value });
    row.dataset.i = i; row.classList.remove('blank');
    row.querySelector('.n').textContent = i + 1;
    row.querySelectorAll('[id]').forEach(e => { e.id = e.id.replace(/-new$/, '-' + i); e.placeholder = ''; });
    row.lastElementChild.remove(); row.lastElementChild.remove();
    row.insertAdjacentHTML('beforeend', rowBtns(i));
    row.insertAdjacentHTML('afterend', rxRow(null, 'new'));
    return draft.rx.herbs[i];
  }
  // 药名框里写了「黄芪30」「石膏30先煎」：拆成药名、剂量、煎法
  function splitHerbName(t) {
    const row = t.closest('[data-i]'), i = row.dataset.i, h = draft.rx.herbs[+i];
    if (!h) return;
    const m = /^(.*?[^\d.\s])\s*(\d+(?:\.\d+)?)\s*(g|克|枚|片)?\s*[（(]?(先煎|后下|包煎|烊化|冲服|另煎|打碎)?[)）]?$/i.exec(t.value.trim());
    if (m) {
      h.name = m[1]; h.dose = +m[2]; t.value = m[1]; $('#h-dose-' + i).value = m[2];
      if (m[3] && m[3] !== '克') { h.unit = m[3].toLowerCase(); $('#h-unit-' + i).value = h.unit; }
      if (m[4]) { h.note = m[4]; $('#h-note-' + i).value = m[4]; }
    } else h.name = t.value.trim();
    const n = T.autoNote(h.name);
    if (n && !h.note) { h.note = n; $('#h-note-' + i).value = n; }
    renderRxMeta(); queueSave();
  }
  function renderRxMeta() {
    const rx = draft.rx, hs = rx.herbs.filter(h => h.name.trim());
    const g = hs.reduce((s, h) => s + (h.unit === 'g' ? Number(h.dose) || 0 : 0), 0);
    $('#rx-total').textContent = hs.length ? '共 ' + hs.length + ' 味，每剂 ' + Math.round(g * 10) / 10 + ' g' + (rx.doses > 1 ? '，' + rx.doses + ' 剂合计 ' + Math.round(g * rx.doses * 10) / 10 + ' g' : '') : '';
    const p = P(draft.patientId);
    $('#rx-warn').innerHTML = checkRx(rx, { pregnant: draft.pregnant }).map(w => '<div class="w ' + w.lv + '">' + esc(w.text) + '</div>').join('') +
      (hs.length && p && p.allergy ? '<div class="w">患者过敏史：' + esc(p.allergy) + '，请核对处方</div>' : '');
    const names = hs.map(h => h.name.trim());
    const adds = hs.length && useFour() ? draft.symptoms.map(s => ({ s: s, hs: (T.ADDITIONS[s] || []).filter(h => names.indexOf(h.name) < 0) })).filter(x => x.hs.length).slice(0, 8) : [];
    $('#rx-add').innerHTML = adds.length ? '<span class="fine">随症加味参考（常用经验加味，须结合证型取舍；点击加入处方）</span>' + adds.map(x => '<div class="rx-add-row"><span class="sx-l">' + x.s + '</span><div class="chips">' + x.hs.map(h => '<button type="button" class="chip" data-act="add-herb" data-n="' + h.name + '" data-d="' + h.dose + '" data-note="' + h.note + '">+ ' + h.name + ' ' + h.dose + 'g</button>').join('') + '</div></div>').join('') : '';
  }
  function loadFormula(name, mode, quiet) {
    const my = name.indexOf('my:') === 0 ? db.myFormulas.find(f => f.id === name.slice(3)) : null;
    const rx = draft.rx, hs = my ? clone(my.herbs) : T.formulaHerbs(name);
    if (my) name = my.name;
    if (!hs.length) return;
    if (mode === 'merge' && rx.herbs.length) {
      hs.forEach(h => { if (!rx.herbs.some(x => x.name === h.name)) rx.herbs.push(h); });
      rx.formula = rx.formula ? rx.formula.replace(/加减$/, '') + '合' + name : name;
    } else { rx.herbs = hs; rx.formula = name; }
    $('#c-formula').value = rx.formula;
    if (quiet) return;
    renderRx(); queueSave(); toast((mode === 'merge' ? '已合入 ' : '已载入 ') + name);
  }
  function askFormula(name) {
    if (!draft.rx.herbs.length) { loadFormula(name, 'replace'); return; }
    openModal('<h2>载入 ' + esc(name) + '</h2><p>当前处方已有 ' + draft.rx.herbs.length + ' 味药。</p><div class="acts"><button class="btn" data-act="modal-close">取消</button><button class="btn" data-act="fx-load" data-fx="' + esc(name) + '" data-mode="merge">合方（追加不重复的药）</button><button class="btn primary" data-act="fx-load" data-fx="' + esc(name) + '" data-mode="replace">替换当前处方</button></div>');
  }
  /* 处方的「直接打字」输入：方名、合方、加药、改剂量、去药，一句话里都能写 */
  let rxUndo = null;
  const snapRx = () => { rxUndo = clone(draft.rx); };
  // 可识别的方名：我的常用方优先，其次方剂库和别称；名字长的排前面，避免「桂枝汤」抢在「桂枝加龙骨牡蛎汤」前面
  function fxNames() {
    return db.myFormulas.map(f => ({ name: f.name, key: 'my:' + f.id }))
      .concat(T.FORMULAS.map(f => ({ name: f.name, key: f.name })), Object.keys(T.ALIAS || {}).map(a => ({ name: a, key: T.ALIAS[a] })))
      .sort((a, b) => b.name.length - a.name.length);
  }
  const HERB_RE = /^([^\d\s()（）+＋]+)\s*(\d+(?:\.\d+)?)?\s*(g|克|枚|片)?\s*(?:[（(]\s*(先煎|后下|包煎|烊化|冲服|另煎|打碎)\s*[)）]|(先煎|后下|包煎|烊化|冲服|另煎|打碎))?/i;
  // 从字符串开头读出一味药：返回 { len, herb }，读不出返回 null
  function readHerb(s) {
    const m = HERB_RE.exec(s); if (!m) return null;
    let name = m[1], note = m[4] || m[5] || '';
    if (!note && !m[2]) { const k = NOTES.find(x => x && name.length > x.length && name.endsWith(x)); if (k) { name = name.slice(0, -k.length); note = k; } }
    return { len: m[0].length, hasUnit: !!m[3], herb: { name: name, dose: m[2] ? +m[2] : '', unit: m[3] && m[3] !== '克' ? m[3].toLowerCase() : 'g', note: note } };
  }
  const herbsToText = hs => hs.map(h => h.name + (h.dose === '' ? '' : h.dose) + (h.unit !== 'g' ? h.unit : '') + (h.note ? '(' + h.note + ')' : '')).join(' ');
  function textToHerbs(text) {
    const s = text.replace(/[，、；;,：:\n]/g, ' '), out = [];
    let pos = 0;
    while (pos < s.length) {
      if (/[\s()（）+＋]/.test(s[pos])) { pos++; continue; }
      const r = readHerb(s.slice(pos));
      if (!r) { pos++; continue; }
      pos += r.len;
      if (!r.herb.note) r.herb.note = T.autoNote(r.herb.name);
      out.push(r.herb);
    }
    return out;
  }
  function runRx(text) {
    const s = text.replace(/[，、；;,：:]/g, ' ');
    if (!s.trim()) return;
    snapRx();
    const rx = draft.rx, names = fxNames(), miss = [], unknown = [];
    const formulaAt = i => names.find(f => s.startsWith(f.name, i));
    let pos = 0, mode = 'add', loaded = 0, edited = false;
    while (pos < s.length) {
      const ch = s[pos];
      if (/\s/.test(ch)) { pos++; continue; }
      let f = formulaAt(pos), merge = false;
      if (!f && ch === '合') { let j = pos + 1; while (s[j] === ' ') j++; f = formulaAt(j); if (f) { merge = true; pos = j; } }
      if (f) {
        // 一句话里的第一首方替换当前处方（除非写了「合」），后面的方一律合入
        loadFormula(f.key, merge || loaded ? 'merge' : 'replace', true);
        pos += f.name.length; loaded++; mode = 'add'; continue;
      }
      if (s.startsWith('加减', pos)) { pos += 2; mode = 'add'; continue; }
      if (ch === '加' || ch === '+' || ch === '＋') { mode = 'add'; pos++; continue; }
      if (ch === '去' || ch === '减' || ch === '-' || ch === '－') { mode = 'del'; pos++; continue; }
      const r = readHerb(s.slice(pos));
      if (!r) { pos++; continue; }
      pos += r.len;
      const h = r.herb;
      if (mode === 'del') {
        const n0 = rx.herbs.length;
        rx.herbs = rx.herbs.filter(x => x.name !== h.name);
        if (rx.herbs.length === n0) rx.herbs = rx.herbs.filter(x => x.name.indexOf(h.name) < 0);
        if (rx.herbs.length === n0) miss.push(h.name); else edited = true;
        continue;
      }
      // 没带剂量、又像方名的词：方剂库里没有这首方
      if (h.dose === '' && h.name.length >= 3 && /(汤|散|丸|饮|饮子|煎|丹|方|膏)$/.test(h.name) && !/石膏$/.test(h.name)) { unknown.push(h.name); if (!rx.herbs.length) rx.formula = h.name; continue; }
      const ex = rx.herbs.find(x => x.name === h.name);
      if (ex) { if (h.dose !== '') ex.dose = h.dose; if (r.hasUnit) ex.unit = h.unit; if (h.note) ex.note = h.note; }
      else { if (!h.note) h.note = T.autoNote(h.name); rx.herbs.push(h); }
      edited = true;
    }
    // 只有在成方基础上动了药才补「加减」；自己起的方名不动
    if (edited && rx.formula && !/加减$/.test(rx.formula) && names.some(f => rx.formula.indexOf(f.name) >= 0)) rx.formula += '加减';
    $('#c-formula').value = rx.formula;
    renderRx(); queueSave();
    if (unknown.length) toast('方剂库里没有「' + unknown.join('、') + '」' + (rx.herbs.length ? '' : '，已填为方名，请直接输入药物'), true);
    else if (miss.length) toast('处方里没有：' + miss.join('、'), true);
  }
  function saveVisit(print) {
    const d = draft;
    if (!d.chief.trim()) { toast('请先填写主诉', true); $('#c-chief').focus(); return; }
    d.rx.herbs = d.rx.herbs.filter(h => h.name.trim());
    d.rx.doses = Math.max(1, Number(d.rx.doses) || 1);
    const commit = () => {
      const v = touch(clone(d));
      if (v.id) { const i = db.visits.findIndex(x => x.id === v.id); db.visits[i] = v; } else { v.id = uid(); db.visits.push(v); }
      db.draft = null; draft = null; save(); closeModal(); toast('病历已保存');
      go('visit/' + v.id);
      if (print) setTimeout(() => printVisit(v.id, 'rx'), 350);
    };
    const danger = checkRx(d.rx, { pregnant: d.pregnant }).filter(w => w.lv === 'danger');
    if (danger.length) confirmBox('处方存在配伍禁忌', '<div class="warns">' + danger.map(w => '<div class="w danger">' + esc(w.text) + '</div>').join('') + '</div><p style="margin-top:10px">确认仍按此处方保存吗？</p>', '仍然保存', commit, true);
    else commit();
  }

  /* ---------- 病历查看与打印 ---------- */
  function vVisit(v) {
    const p = P(v.patientId) || { id: '', name: '（已删除）', gender: '', allergy: '' };
    const sec = (t, c) => c ? '<h3>' + t + '</h3><p>' + esc(c) + '</p>' : '';
    const four = fourText(v);
    return '<header class="head"><div><h1>门诊病历' + (v.demo ? ' <span class="tag gray">示例</span>' : '') + '</h1><p class="sub"><a class="link" href="#patient/' + p.id + '">' + esc(p.name) + '</a> / ' + dTime(v.date) + ' ' + v.type + '</p></div>' +
      '<div class="acts"><button class="btn danger" data-act="visit-del" data-id="' + v.id + '">删除</button><button class="btn" data-act="go" data-to="consult/' + p.id + '/edit/' + v.id + '">修改</button><button class="btn" data-act="go" data-to="consult/' + p.id + '/copy">复诊（沿用）</button><button class="btn" data-act="print" data-id="' + v.id + '" data-mode="record">打印病历</button><button class="btn" data-act="tag-form" data-id="' + v.id + '">加入病案夹</button><button class="btn" data-act="print" data-id="' + v.id + '" data-mode="rx">打印处方笺</button>' + (v.rx.herbs.length ? '<button class="btn primary" data-act="sheet-img" data-id="' + v.id + '" data-mode="rx">处方图片</button><button class="btn primary" data-act="send-patient" data-id="' + v.id + '">发给患者</button>' : '') + '</div></header>' +
      '<section class="card"><h2>患者</h2>' + (p.id ? patientInfo(p) : '<p class="muted">患者档案已删除</p>') + '</section>' +
      '<section class="card rec"><h2>病历' + (v.pregnant ? ' <span class="tag zhu">妊娠期</span>' : '') + '</h2>' + sec('主诉', v.chief) + sec('现病史', v.hpi) + sec('四诊', four) + photoSec(v) + sec('四诊补充', v.exam) + labSec(v) + sec('上次治疗的疗效', v.effect) +
      '<h3>诊断</h3><p>' + esc([v.disease && '中医：' + v.disease, v.syndrome && '证型：' + v.syndrome, v.western && '西医：' + v.western].filter(Boolean).join('　') || '—') + '</p>' + sec('治法', v.method) +
      '<h3>处方' + (v.rx.formula ? '　' + esc(v.rx.formula) : '') + '</h3>' + (v.rx.herbs.length ? '<div class="herbs">' + v.rx.herbs.map(h => '<span>' + herbLabel(h) + '</span>').join('') + '</div><p>共 ' + v.rx.herbs.length + ' 味 × ' + v.rx.doses + ' 剂　' + esc(v.rx.usage) + '</p>' : '<p class="muted">未开方</p>') +
      sec('医嘱', v.advice) +
      ((v.tags || []).length ? '<h3>病案夹</h3><p class="chips">' + v.tags.map(t => '<button type="button" class="chip" data-act="go" data-to="' + esc(caseHref('tag', t)) + '">' + esc(t) + '</button>').join('') + '</p>' : '') +
      '</section>';
  }
  // 名字水印：斜着平铺的淡色文字。默认用医师姓名，可在设置里改或关掉
  const wmText = () => { const s = db.settings; return s.wm === false ? '' : String(s.wmText || s.doctor || s.clinic || '').trim().slice(0, 20); };
  function wmSvg(id) {
    const t = wmText(); if (!t) return '';
    const w = Math.max(200, t.length * 34 + 90);
    return '<svg class="wm" aria-hidden="true" xmlns="http://www.w3.org/2000/svg"><defs><pattern id="' + id + '" width="' + w + '" height="130" patternUnits="userSpaceOnUse" patternTransform="rotate(-28)">' +
      '<text x="0" y="40" font-family="KaiTi,STKaiti,Kaiti SC,serif" font-size="28" fill="#000" fill-opacity=".075">' + esc(t) + '</text>' +
      '<text x="' + (w / 2) + '" y="105" font-family="KaiTi,STKaiti,Kaiti SC,serif" font-size="28" fill="#000" fill-opacity=".075">' + esc(t) + '</text>' +
      '</pattern></defs><rect width="100%" height="100%" fill="url(#' + id + ')"/></svg>';
  }
  /* 纸面背景：none 白纸 / fret 宣纸底＋回纹边框 / jing 再加淡色竖排《素问》经文 */
  const BG_TINT = '#FBF7EE', FRET = 'M1 15H15V1H3V12H12V4H6V9H9';
  const JING = '上古之人其知道者法于阴阳和于术数食饮有节起居有常不妄作劳故能形与神俱而尽终其天年度百岁乃去是以圣人不治已病治未病不治已乱治未乱恬惔虚无真气从之精神内守病安从来';
  const bgStyle = () => { const b = db.settings.bg; return b === 'none' || b === 'jing' ? b : 'fret'; };
  const svgAt = (inset, inner) => '<svg class="wm" aria-hidden="true" xmlns="http://www.w3.org/2000/svg"' + (inset ? ' style="inset:' + inset + 'px;width:calc(100% - ' + inset * 2 + 'px);height:calc(100% - ' + inset * 2 + 'px)"' : '') + '>' + inner + '</svg>';
  function bgSvg(id) {
    const b = bgStyle(); if (b === 'none') return '';
    let jing = '';
    if (b === 'jing') {
      // 8 列 × 14 字一块，从右往左竖排，整块平铺
      const cols = 8, rows = 14, cw = 46, ch = 36;
      let t = '';
      for (let c = 0; c < cols; c++) for (let r = 0; r < rows; r++) t += '<text x="' + ((cols - 1 - c) * cw + cw / 2) + '" y="' + (r * ch + 28) + '">' + JING[(c * rows + r) % JING.length] + '</text>';
      jing = '<defs><pattern id="' + id + '-j" width="' + cols * cw + '" height="' + rows * ch + '" patternUnits="userSpaceOnUse"><g font-family="KaiTi,STKaiti,Kaiti SC,serif" font-size="28" text-anchor="middle" fill="#3E5866" fill-opacity=".07">' + t + '</g></pattern></defs><rect width="100%" height="100%" fill="url(#' + id + '-j)"/>';
    }
    return svgAt(0, '<rect width="100%" height="100%" fill="' + BG_TINT + '"/>') +
      svgAt(8, '<defs><pattern id="' + id + '-f" width="16" height="16" patternUnits="userSpaceOnUse"><path d="' + FRET + '" fill="none" stroke="#B8403F" stroke-opacity=".38" stroke-width="1.4"/></pattern></defs><rect width="100%" height="100%" fill="url(#' + id + '-f)"/>') +
      svgAt(24, '<rect width="100%" height="100%" fill="' + BG_TINT + '"/>' + jing) +
      svgAt(28, '<rect x=".5" y=".5" width="99.6%" height="99.6%" fill="none" stroke="#B8403F" stroke-opacity=".35"/>');
  }
  const sheetLayers = id => bgSvg(id + '-bg') + wmSvg(id);
  // 处方笺上方名 / 病名 / 证型 / 治法可以不印（设置记住选择；门诊病历始终完整）
  const RX_OPTS = [['rxF', '方名'], ['rxDis', '病名'], ['rxSyn', '证型'], ['rxM', '治法']];
  function rxParts(v) {
    const on = k => db.settings[k] !== false;
    const dx = [on('rxDis') && v.disease, on('rxSyn') && v.syndrome].filter(Boolean).join(' · ') + (on('rxDis') && v.western ? '（' + v.western + '）' : '');
    return { f: on('rxF') ? v.rx.formula : '', dx: dx, m: on('rxM') ? v.method : '' };
  }
  function printVisit(id, mode) {
    const v = V(id); if (!v) return;
    const p = P(v.patientId) || { name: '', gender: '' };
    const s = db.settings;
    const sec = (t, c) => c ? '<div class="rp-sec"><b>' + t + '</b>' + esc(c) + '</div>' : '';
    const dx = [v.disease, v.syndrome].filter(Boolean).join(' · ') + (v.western ? '（' + v.western + '）' : '');
    const four = [fourText(v), v.exam].filter(Boolean).join('；');
    const head = '<div class="rp-head"><h1>' + esc(s.clinic || '中医门诊') + '</h1><p>' + (mode === 'rx' ? '处方笺' : '门诊病历') + '</p></div>' +
      '<div class="rp-info"><span>姓名：' + esc(p.name) + '</span>' + (p.mrn ? '<span>病历号：' + esc(p.mrn) + '</span>' : '') + '<span>性别：' + esc(p.gender) + '</span><span>年龄：' + (p.id ? ageText(p) : '') + '</span><span>日期：' + dOnly(v.date) + '</span><span>' + v.type + '</span>' + (p.allergy ? '<span>过敏史：' + esc(p.allergy) + '</span>' : '') + (v.pregnant ? '<span>妊娠期</span>' : '') + '</div>';
    const rp = '<div class="rp-R">Rp.</div><div class="rp-herbs">' + v.rx.herbs.map(h => '<span>' + herbLabel(h) + '</span>').join('') + '</div>' +
      '<div class="rp-sec"><b>用法</b>共 ' + v.rx.herbs.length + ' 味，' + v.rx.doses + ' 剂。' + esc(v.rx.usage) + '</div>';
    const html = head + (mode === 'rx'
      ? (q => sec('诊断', q.dx) + sec('治法', q.m) + sec('方名', q.f))(rxParts(v)) + rp + sec('医嘱', v.advice)
      : sec('主诉', v.chief) + sec('现病史', v.hpi) + HIST.map(h => p[h.k] ? sec(h.label, p[h.k]) : '').join('') + sec('四诊', four) + sec('辅助检查', v.labs) + sec('诊断', dx) + sec('治法', v.method) + (v.rx.herbs.length ? '<div class="rp-sec"><b>处方</b>' + esc(v.rx.formula) + '</div>' + rp : '') + sec('医嘱', v.advice)) +
      '<div class="rp-foot"><span>医师：' + esc(s.doctor || '') + (s.doctor ? '' : '＿＿＿＿＿＿') + '</span></div>';
    // 打印区和预览各用一个 pattern id：打印区平时是隐藏的，共用 id 会让预览里的水印画不出来
    const hasBg = bgStyle() !== 'none';
    $('#print').innerHTML = sheetLayers('wm-print') + html;
    $('#print').classList.toggle('has-bg', hasBg);
    openModal('<div class="sheet preview' + (hasBg ? ' has-bg' : '') + '">' + sheetLayers('wm-prev') + html + '</div>' + (mode === 'rx' ? '<div class="rx-opts" id="rx-opts"><span>处方笺上打印：</span>' + RX_OPTS.map(o => '<label><input type="checkbox" data-set="' + o[0] + '"' + (s[o[0]] === false ? '' : ' checked') + '> ' + o[1] + '</label>').join('') + '</div>' : '') + '<div class="acts"><button class="btn" data-act="modal-close">关闭</button><button class="btn" data-act="print" data-id="' + v.id + '" data-mode="' + (mode === 'rx' ? 'record' : 'rx') + '">改看' + (mode === 'rx' ? '门诊病历' : '处方笺') + '</button><button class="btn" data-act="sheet-img" data-id="' + v.id + '" data-mode="' + mode + '">保存为图片</button><button class="btn primary" data-act="do-print">打印</button></div>', true);
    const opts = $('#rx-opts');
    // 勾选变化后马上重画预览和打印区（设置由通用的 data-set 处理保存）
    if (opts) opts.addEventListener('change', e => { const t = e.target; if (t.dataset.set) { db.settings[t.dataset.set] = t.checked; printVisit(id, mode); } });
  }

  /* ---------- 处方笺图片（发微信用）：直接画在画布上，不依赖外部库 ---------- */
  let sheetFile = null;
  function drawSheet(v, mode) {
    const p = P(v.patientId) || { name: '', gender: '' }, s = db.settings;
    const W = 1080, M = 64, CW = W - M * 2, LW = 130;
    const SANS = '"Microsoft YaHei","PingFang SC","Noto Sans CJK SC","Noto Sans SC",sans-serif', KAI = '"KaiTi","STKaiti","Kaiti SC",' + SANS;
    const dx = [v.disease, v.syndrome].filter(Boolean).join(' · ') + (v.western ? '（' + v.western + '）' : '');
    const info = ['姓名：' + p.name].concat(p.mrn ? ['病历号：' + p.mrn] : [], ['性别：' + p.gender, '年龄：' + (p.id ? ageText(p) : ''), '日期：' + dOnly(v.date), v.type].concat(p.allergy ? ['过敏史：' + p.allergy] : [], v.pregnant ? ['妊娠期'] : []));
    const rq = rxParts(v);
    const before = mode === 'rx' ? [['诊断', rq.dx], ['治法', rq.m], ['方名', rq.f]]
      : [['主诉', v.chief], ['现病史', v.hpi]].concat(HIST.map(h => [h.label, p[h.k]]), [['四诊', [fourText(v), v.exam].filter(Boolean).join('；')], ['辅助检查', v.labs], ['诊断', dx], ['治法', v.method]]);
    const n = v.rx.herbs.length;
    const after = [['用法', n ? '共 ' + n + ' 味，' + v.rx.doses + ' 剂。' + v.rx.usage : ''], ['医嘱', v.advice]];
    const render = ctx => {
      let y = M;
      const wrap = (text, maxW) => {
        const lines = [];
        String(text).split('\n').forEach(par => { let line = ''; for (const ch of par) { if (line && ctx.measureText(line + ch).width > maxW) { lines.push(line); line = ch; } else line += ch; } lines.push(line); });
        return lines;
      };
      const rule = (h, color) => { ctx.fillStyle = color; ctx.fillRect(M, y, CW, h); ctx.fillStyle = '#000'; y += h; };
      const kv = pair => {
        if (!pair[1]) return;
        y += 18;
        ctx.font = 'bold 30px ' + SANS; ctx.fillText(pair[0], M, y);
        ctx.font = '30px ' + SANS;
        wrap(pair[1], CW - LW).forEach(l => { ctx.fillText(l, M + LW, y); y += 46; });
        y += 12; rule(1, '#aaa');
      };
      ctx.fillStyle = '#fff'; ctx.fillRect(0, 0, W, ctx.canvas.height);
      const bg = bgStyle();
      if (bg !== 'none') {
        // 宣纸底 → 回纹边框带 → 内框线 →（经文）
        const H = ctx.canvas.height, k = 1.5, o = 12, band = 24;
        ctx.fillStyle = BG_TINT; ctx.fillRect(0, 0, W, H);
        const tile = document.createElement('canvas'); tile.width = tile.height = 16 * k;
        const tc = tile.getContext('2d'); tc.scale(k, k); tc.strokeStyle = 'rgba(184,64,63,.38)'; tc.lineWidth = 1.4; tc.stroke(new Path2D(FRET));
        ctx.save(); ctx.fillStyle = ctx.createPattern(tile, 'repeat');
        ctx.fillRect(o, o, W - 2 * o, band); ctx.fillRect(o, H - o - band, W - 2 * o, band);
        ctx.fillRect(o, o, band, H - 2 * o); ctx.fillRect(W - o - band, o, band, H - 2 * o); ctx.restore();
        ctx.strokeStyle = 'rgba(184,64,63,.35)'; ctx.lineWidth = 1.5; ctx.strokeRect(o + band + 6, o + band + 6, W - 2 * (o + band + 6), H - 2 * (o + band + 6));
        if (bg === 'jing') {
          ctx.save(); ctx.font = '42px ' + KAI; ctx.fillStyle = 'rgba(62,88,102,.07)'; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
          const cw = 69, chh = 54, x0 = W - o - band - 40, rows = Math.floor((H - 2 * (o + band + 20)) / chh);
          for (let c = 0, i = 0; x0 - c * cw > o + band + 20; c++) for (let r = 0; r < rows; r++, i++) ctx.fillText(JING[i % JING.length], x0 - c * cw, o + band + 40 + r * chh);
          ctx.restore();
        }
      }
      const wt = wmText();
      if (wt) {
        // 名字水印：先画在底层，再画正文
        const H = ctx.canvas.height;
        ctx.save(); ctx.font = '44px ' + KAI; ctx.fillStyle = 'rgba(0,0,0,.075)'; ctx.textBaseline = 'middle';
        const step = ctx.measureText(wt).width + 150;
        ctx.translate(W / 2, H / 2); ctx.rotate(-28 * Math.PI / 180);
        const R = Math.hypot(W, H) / 2 + step;
        for (let yy = -R, row = 0; yy < R; yy += 200, row++) for (let xx = -R + (row % 2) * step / 2; xx < R; xx += step) ctx.fillText(wt, xx, yy);
        ctx.restore();
      }
      ctx.fillStyle = '#000'; ctx.textBaseline = 'top';
      ctx.textAlign = 'center';
      ctx.font = '56px ' + KAI; ctx.fillText(s.clinic || '中医门诊', W / 2, y); y += 78;
      ctx.font = '32px ' + SANS; ctx.fillText(mode === 'rx' ? '处  方  笺' : '门 诊 病 历', W / 2, y); y += 58;
      ctx.textAlign = 'left'; rule(4, '#000'); y += 20;
      ctx.font = '30px ' + SANS;
      let x = M;
      info.forEach(t => { const w = ctx.measureText(t).width; if (x > M && x + w > W - M) { x = M; y += 46; } ctx.fillText(t, x, y); x += w + 44; });
      y += 46 + 14; rule(2, '#000');
      before.forEach(kv);
      if (n) {
        y += 22; ctx.font = 'italic bold 52px Georgia,"Times New Roman",serif'; ctx.fillText('Rp.', M, y); y += 78;
        const colW = (CW - 40) / 3;
        v.rx.herbs.forEach((h, i) => {
          const cx = M + 20 + (i % 3) * colW, cy = y + Math.floor(i / 3) * 62, t = h.name + ' ' + h.dose + h.unit;
          ctx.font = '34px ' + SANS; ctx.fillText(t, cx, cy);
          if (h.note) { const w = ctx.measureText(t).width; ctx.font = '22px ' + SANS; ctx.fillText(h.note, cx + w + 6, cy + 2); }
        });
        y += Math.ceil(n / 3) * 62 + 16; rule(1, '#aaa');
      }
      after.forEach(kv);
      y += 48; ctx.font = '30px ' + SANS; ctx.fillText('医师：' + (s.doctor || '＿＿＿＿＿＿'), M, y);
      return y + 46 + M;
    };
    const c0 = document.createElement('canvas'); c0.width = W; c0.height = 10;
    const c = document.createElement('canvas'); c.width = W; c.height = Math.ceil(render(c0.getContext('2d')));
    render(c.getContext('2d'));
    return c;
  }
  function sheetImage(id, mode) {
    const v = V(id); if (!v) return;
    const c = drawSheet(v, mode), p = P(v.patientId) || { name: '' }, label = mode === 'rx' ? '处方笺' : '门诊病历';
    c.toBlob(b => {
      if (!b) { toast('生成图片失败', true); return; }
      sheetFile = new File([b], (mode === 'rx' ? '处方_' : '病历_') + p.name + '_' + dOnly(v.date) + '.png', { type: 'image/png' });
      let canShare = false;
      try { canShare = !!(navigator.canShare && navigator.canShare({ files: [sheetFile] })); } catch (e) { /* 不支持分享文件 */ }
      openModal('<h2>' + label + '图片</h2><img class="sheet-img" id="sheet-img" alt="' + label + '" src="' + c.toDataURL('image/png') + '"><p class="fine" style="margin-top:8px">手机上长按图片，可以直接发给微信好友或保存到相册。</p><div class="acts"><button class="btn" data-act="modal-close">关闭</button><button class="btn' + (canShare ? '' : ' primary') + '" data-act="sheet-dl">保存到本机</button>' + (canShare ? '<button class="btn primary" data-act="sheet-share">分享（微信等）</button>' : '') + '</div>', true);
    }, 'image/png');
  }

  /* ---------- 发给患者（患者端「随诊本」）：处方压缩后放在链接 # 后面，浏览器不会把 # 后面的内容发给服务器 ---------- */
  const PATIENT_APP = /^(localhost|127\.0\.0\.1)$/.test(location.hostname) ? 'http://localhost:8621/' : 'https://junrong2720-cmyk.github.io/care/';
  let patientMsg = '', ptLang = 'zh';  // 记住上次选的消息语言（本次打开期间）
  const b64u = u8 => { let s = ''; for (let i = 0; i < u8.length; i += 0x8000) s += String.fromCharCode.apply(null, u8.subarray(i, i + 0x8000)); return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, ''); };
  async function packRx(obj) {
    const bytes = new TextEncoder().encode(JSON.stringify(obj));
    if (window.CompressionStream) return 'z' + b64u(new Uint8Array(await new Response(new Blob([bytes]).stream().pipeThrough(new CompressionStream('deflate-raw'))).arrayBuffer()));
    return 'j' + b64u(bytes);
  }
  // 医嘱里写了「7 日后复诊」「2 周后复诊」就自动算出复诊日期
  function guessNext(v) {
    const m = /(\d+)\s*(日|天|周)\s*后?\s*复诊/.exec(v.advice || '');
    if (!m) return '';
    const d = new Date(v.date); d.setDate(d.getDate() + Number(m[1]) * (m[2] === '周' ? 7 : 1)); return dOnly(d.toISOString());
  }
  function sendPatient(id) {
    const v = V(id); if (!v || !v.rx.herbs.length) return;
    const p = P(v.patientId) || { name: '' };
    openModal('<h2>发给患者</h2><p class="fine">生成一个链接，用微信发给患者。患者点开后，处方会保存在 TA 手机上的「随诊本」里：每天服药打卡、煎药方法（先煎/后下等自动生成）、复诊提醒和症状日记。处方内容只在链接里，不经过任何服务器。</p>' +
      '<label class="f"><span>复诊日期</span><input type="date" id="pt-next" value="' + guessNext(v) + '"></label>' +
      '<label class="f"><span>消息语言（患者第一次打开 App 时会自己选界面语言）</span><select id="pt-lang">' + [['zh', '中文'], ['en', 'English'], ['ms', 'Bahasa Melayu']].map(l => '<option value="' + l[0] + '"' + (l[0] === ptLang ? ' selected' : '') + '>' + l[1] + '</option>').join('') + '</select></label>' +
      '<label style="display:block;margin:10px 0 4px"><input type="checkbox" id="pt-name" checked> 附带患者姓名</label>' +
      '<label style="display:block;margin:4px 0 10px"><input type="checkbox" id="pt-dx" checked> 附带诊断（病名 · 证型）</label>' +
      '<textarea id="pt-msg" rows="5" readonly style="width:100%;font-size:13px"></textarea><p class="fine" id="pt-len"></p>' +
      '<div class="acts"><button class="btn" data-act="modal-close">关闭</button><button class="btn" data-act="pt-copy">复制</button>' + (navigator.share ? '<button class="btn primary" data-act="pt-share">分享（微信等）</button>' : '') + '</div>');
    const make = async () => {
      const withName = $('#pt-name').checked, withDx = $('#pt-dx').checked, s = db.settings;
      const obj = {
        v: 1, id: v.id, t: Date.now(), d: v.date, c: s.clinic || '', dr: s.doctor || '', n: withName ? p.name : '',
        dx: withDx ? [v.disease, v.syndrome].filter(Boolean).join(' · ') : '', f: v.rx.formula || '自拟方',
        h: v.rx.herbs.filter(h => h.name && h.name.trim()).map(h => [h.name.trim(), h.dose === '' ? '' : String(h.dose), h.unit || 'g', h.note || '']),
        k: v.rx.doses, u: v.rx.usage || '', a: v.advice || '', nx: $('#pt-next').value || ''
      };
      const url = PATIENT_APP + '#rx=' + await packRx(obj);
      const nm = withName && p.name ? p.name : '', day = dOnly(v.date);
      ptLang = $('#pt-lang').value;
      patientMsg = ptLang === 'en'
        ? 'Hi' + (nm ? ' ' + nm : '') + ', here is your prescription from ' + day + ' (' + obj.f + '). Open the link to see how to cook the herbs, tick off daily doses and get follow-up reminders. Please open it in your phone browser and tap "Add to Home Screen":\n' + url
        : ptLang === 'ms'
          ? 'Hai' + (nm ? ' ' + nm : '') + ', ini preskripsi anda bertarikh ' + day + ' (' + obj.f + '). Buka pautan ini untuk melihat cara merebus herba, menanda dos harian dan peringatan temujanji susulan. Sila buka dalam pelayar telefon dan pilih "Tambah ke Skrin Utama":\n' + url
          : (nm ? nm + '，您好！' : '您好！') + '这是您 ' + day + ' 的处方（' + obj.f + '）。点开链接可以看煎药方法、每天服药打卡和复诊提醒，建议用手机浏览器打开并「添加到主屏幕」：\n' + url;
      const ta = $('#pt-msg'); if (ta) { ta.value = patientMsg; $('#pt-len').textContent = '链接长度 ' + url.length + ' 字符'; }
    };
    ['#pt-next', '#pt-name', '#pt-dx', '#pt-lang'].forEach(sel => $(sel).addEventListener('change', make));
    make().catch(e => toast('生成链接失败：' + e.message, true));
  }

  /* ---------- 知识库 ---------- */
  function libList(tab, q) {
    q = (q || '').trim();
    if (tab === 'mine') {
      const list = db.myFormulas.filter(f => !q || (f.name + f.herbs.map(h => h.name).join('')).indexOf(q) >= 0);
      return list.length ? list.map(f => '<article class="card"><h3>' + esc(f.name) + '<span class="tag zhu">自拟</span><small>' + dOnly(f.createdAt) + ' 保存</small></h3><p><b>组成</b>' + f.herbs.map(h => esc(h.name) + ' ' + h.dose + esc(h.unit) + (h.note ? '（' + esc(h.note) + '）' : '')).join('、') + '</p><p><b>合计</b>' + f.herbs.length + ' 味</p><div class="acts" style="margin-top:10px"><button class="btn sm danger" data-act="my-del" data-id="' + f.id + '">删除</button></div></article>').join('')
        : '<p class="empty" style="grid-column:1/-1">' + (q ? '没有匹配的常用方' : '还没有常用方。接诊开方后点「存为常用方」，就会保存到这里。') + '</p>';
    }
    if (tab === 'syndromes') {
      const list = T.SYNDROMES.filter(s => !q || (s.name + s.cat + s.main.join('') + s.minor.join('') + s.formulas.join('') + s.method).indexOf(q) >= 0);
      return list.length ? list.map(s => '<article class="card"><h3>' + s.name + '<span class="tag">' + s.cat + '</span></h3><p><b>主症</b>' + s.main.join('、') + '</p><p><b>兼症</b>' + s.minor.join('、') + '</p><p><b>舌脉</b>舌' + s.tongue.join('/') + (s.coat.length ? '，苔' + s.coat.join('/') : '') + '，脉' + s.pulse.join(s.pulseNeed ? '/' : '') + '</p><p><b>治法</b>' + s.method + '</p><p><b>代表方</b>' + s.formulas.join('、') + '</p></article>').join('') : '<p class="empty">没有匹配的证型</p>';
    }
    const list = T.FORMULAS.filter(f => !q || (f.name + f.cat + f.action + f.indication + f.herbs.map(h => h.name).join('')).indexOf(q) >= 0);
    return list.length ? list.map(f => '<article class="card"><h3>' + f.name + '<span class="tag">' + f.cat + '</span><small>' + f.source + '</small></h3><p><b>组成</b>' + f.herbs.map(h => h.name + ' ' + h.dose + h.unit + (h.note ? '（' + h.note + '）' : '')).join('、') + '</p><p><b>功用</b>' + f.action + '</p><p><b>主治</b>' + f.indication + '</p>' + (f.note ? '<p class="muted"><b>备注</b>' + f.note + '</p>' : '') + '</article>').join('') : '<p class="empty">没有匹配的方剂</p>';
  }
  function vLibrary(tab) {
    tab = tab === 'syndromes' || tab === 'mine' ? tab : 'formulas';
    return '<header class="head"><div><h1>方剂与证型</h1><p class="sub">方剂 ' + T.FORMULAS.length + ' 首 · 证型 ' + T.SYNDROMES.length + ' 个。剂量为教材或临床常用参考量，临证请自行斟酌。</p></div>' +
      '<div class="acts"><input id="lq" type="search" data-tab="' + tab + '" placeholder="' + (tab === 'syndromes' ? '搜索证型 / 症状 / 方名' : '搜索方名 / 药名 / 主治') + '" style="width:240px"></div></header>' +
      '<div class="tabs"><a href="#library" class="' + (tab === 'formulas' ? 'on' : '') + '">方剂库</a><a href="#library/syndromes" class="' + (tab === 'syndromes' ? 'on' : '') + '">证型库</a><a href="#library/mine" class="' + (tab === 'mine' ? 'on' : '') + '">我的常用方（' + db.myFormulas.length + '）</a></div>' +
      '<div class="lib" id="lib">' + libList(tab, '') + '</div>';
  }

  /* ---------- 设置与备份 ---------- */
  function vSettings() {
    const s = db.settings;
    return '<header class="head"><div><h1>设置与备份</h1><p class="sub">数据保存在这台电脑的这个浏览器里，换浏览器或清除浏览数据会丢失，请定期导出备份。</p></div></header>' +
      '<section class="card"><h2>打印抬头</h2><div class="g2"><label class="f"><span>诊所 / 机构名称</span><input type="text" data-set="clinic" id="s-clinic" placeholder="显示在处方笺和病历顶部" value="' + esc(s.clinic || '') + '"></label><label class="f"><span>医师姓名</span><input type="text" data-set="doctor" id="s-doctor" value="' + esc(s.doctor || '') + '"></label></div>' +
        '<label style="display:flex;gap:8px;align-items:flex-start;cursor:pointer;margin-top:12px"><input type="checkbox" data-set="wm" id="s-wm" style="margin-top:5px"' + (s.wm === false ? '' : ' checked') + '><span>处方笺、病历和处方图片加名字水印<br><span class="fine">淡色文字斜着铺满背景，防止被翻拍冒用。</span></span></label>' +
        '<label class="f" style="margin-top:8px"><span>水印文字（留空就用医师姓名）</span><input type="text" data-set="wmText" id="s-wmtext" maxlength="20" placeholder="' + esc(s.doctor || '如：峻雍') + '" value="' + esc(s.wmText || '') + '"></label>' +
        '<label class="f" style="margin-top:8px"><span>纸面背景</span><select data-set="bg" id="s-bg">' + [['fret', '宣纸底 ＋ 回纹边框'], ['jing', '宣纸底 ＋ 回纹边框 ＋ 淡色经文（《素问·上古天真论》）'], ['none', '白纸（不加背景）']].map(o => '<option value="' + o[0] + '"' + (bgStyle() === o[0] ? ' selected' : '') + '>' + o[1] + '</option>').join('') + '</select></label>' +
        '<p class="fine" style="margin-top:6px">打印时如果背景没印出来，在打印窗口的「更多设置」里勾选「背景图形」。黑白打印机会把底色印成很浅的灰。</p></section>' +
      '<section class="card"><h2>接诊页</h2><label style="display:flex;gap:8px;align-items:flex-start;cursor:pointer"><input type="checkbox" data-set="showFour" id="s-four" style="margin-top:5px"' + (s.showFour === true ? ' checked' : '') + '><span>显示四诊点选区<br><span class="fine">打开后，接诊页会多出症状、舌、脉的点选区，以及依赖它的辨证参考栏和随症加味提示。关闭时四诊直接写在现病史里。</span></span></label></section>' +
      '<section class="card"><h2>密码与加密</h2>' + (cryptoKey
        ? '<p><span class="tag" style="background:var(--ok-l);color:var(--ok)">已加密</span>　病历、舌象照片和备份文件都用你的密码加密保存。忘记密码无法找回数据。</p><div class="acts" style="margin-top:12px"><label style="display:flex;align-items:center;gap:6px">无操作自动锁定<select data-set="autoLock" id="s-lock" style="width:auto">' + [[5, '5 分钟'], [10, '10 分钟'], [30, '30 分钟'], [0, '不自动锁定']].map(o => '<option value="' + o[0] + '"' + (Number(s.autoLock == null ? 10 : s.autoLock) === o[0] ? ' selected' : '') + '>' + o[1] + '</option>').join('') + '</select></label><button class="btn" data-act="lock-now">立即锁定</button><button class="btn" data-act="pw-form" data-mode="change">修改密码</button><button class="btn danger" data-act="pw-form" data-mode="remove">取消密码</button></div>'
        : canCrypto ? '<p class="sub">目前没有密码，能打开这个页面的人都能看到病历。设置密码后，数据会加密保存，每次打开需要输入密码。</p><div class="acts" style="margin-top:12px"><button class="btn primary" data-act="pw-form" data-mode="set">设置密码</button></div>'
          : '<p class="sub">当前打开方式不支持加密，请用 Chrome 或 Edge 打开。</p>') + '</section>' +
      syncCard() +
      '<section class="card"><h2>数据备份</h2><p class="sub" style="margin-bottom:6px">当前：患者 ' + db.patients.length + ' 人，病历 ' + db.visits.length + ' 份。备份文件包含常用方和舌象照片' + (cryptoKey ? '，并用当前密码加密' : '') + '。</p>' +
        '<p class="fine" style="margin:0 0 12px">' + (db.backupAt ? '上次导出备份：' + dTime(db.backupAt) + '（' + agoText(daysSince(db.backupAt)) + '）' : '这台电脑还没有导出过备份') + '。' + (db.sync ? '开着同步：同步超过 ' + BACKUP_DAYS + ' 天没成功、或超过 ' + EXPORT_DAYS_SYNC + ' 天没导出备份文件，工作台会提醒（同步防不了误删误改）。' : '超过 ' + BACKUP_DAYS + ' 天没导出，工作台会提醒。') +
        (persisted === true ? '浏览器已同意长期保存这里的数据。' : persisted === false ? '浏览器没有同意长期保存（空间不足时可能清理），更要定期备份。' : '') + '</p><div class="acts"><button class="btn primary" data-act="export">导出备份文件</button><label class="btn">从备份恢复<input type="file" id="import-file" accept=".json,application/json" hidden></label></div></section>' +
      '<section class="card"><h2>清理</h2><div class="acts">' + (db.patients.some(p => p.demo) ? '<button class="btn" data-act="demo-clear">清除示例数据</button>' : '') + '<button class="btn danger" data-act="wipe">清空全部数据</button></div></section>';
  }
  function exportData() {
    const ids = db.visits.flatMap(v => (v.photos || []).map(p => p.id));
    Promise.all(ids.map(id => phGet(id).then(u => [id, u]).catch(() => [id, null]))).then(pairs => {
      const photos = {};
      pairs.forEach(x => { if (x[1]) photos[x[0]] = x[1]; });
      const lost = ids.length - Object.keys(photos).length, at = new Date().toISOString();
      const plain = JSON.stringify({ app: 'tcm-clinic', version: 2, exportedAt: at, settings: db.settings, myFormulas: db.myFormulas, patients: db.patients, visits: db.visits, photos: photos });
      const salt = saltB64;
      return (cryptoKey ? encStr(cryptoKey, plain).then(o => JSON.stringify({ app: 'tcm-clinic', version: 3, exportedAt: at, enc: 1, salt: salt, iv: o.iv, ct: o.ct })) : Promise.resolve(plain)).then(text => {
        download('中医诊疗备份_' + dOnly(new Date()) + (cryptoKey ? '_加密' : '') + '.json', text, 'application/json');
        db.backupAt = Date.now(); save();
        if (modal.hidden && /^(#(settings|dashboard)?)?$/.test(location.hash)) route();
        toast(lost ? '已导出，但有 ' + lost + ' 张照片读取失败、未包含在内' : '备份文件已导出' + (ids.length ? '（含 ' + ids.length + ' 张照片）' : '') + (cryptoKey ? '，已加密' : ''), !!lost);
      });
    }).catch(() => toast('导出失败', true));
  }
  function importData(file) {
    const r = new FileReader();
    r.onload = () => {
      let d;
      try { d = JSON.parse(r.result); } catch (e) { d = null; }
      if (d && d.enc && d.ct) openEncBackup(d); else applyBackup(d, false);
    };
    r.readAsText(file);
  }
  let pendingBackup = null;
  function openEncBackup(d) {
    if (!canCrypto) { toast('当前打开方式不支持解密，请用 Chrome 或 Edge 打开', true); return; }
    const ask = () => {
      pendingBackup = d;
      openModal('<h2>加密的备份文件</h2><form id="impf" autocomplete="off"><label class="f req"><span>导出这份备份时使用的密码</span><input type="password" name="pw" id="imp-pw" autocomplete="off" required></label><p class="lock-err" id="imp-err" role="alert"></p><div class="acts"><button type="button" class="btn" data-act="modal-close">取消</button><button class="btn primary">解密</button></div></form>');
    };
    // 与当前密码是同一把密钥时直接解开，否则询问密码
    if (cryptoKey && d.salt === saltB64) decStr(cryptoKey, d).then(t => applyBackup(JSON.parse(t), true), ask); else ask();
  }
  function decryptBackup(form) {
    const d = pendingBackup, err = $('#imp-err');
    err.textContent = '正在解密…';
    deriveKey(String(new FormData(form).get('pw')), unb64(d.salt)).then(k => decStr(k, d)).then(t => { pendingBackup = null; closeModal(); applyBackup(JSON.parse(t), true); }, () => { err.textContent = '密码不正确'; });
  }
  function applyBackup(d, wasEnc) {
    {
      if (!d || !Array.isArray(d.patients) || !Array.isArray(d.visits)) { toast('这不是有效的备份文件', true); return; }
      confirmBox('从备份恢复', '<p>备份中有患者 ' + d.patients.length + ' 人、病历 ' + d.visits.length + ' 份' + (d.exportedAt ? '（导出于 ' + dTime(d.exportedAt) + '）' : '') + '。</p><p>恢复会<b>覆盖</b>当前的全部数据。' + (cryptoKey ? '恢复后的数据用当前密码加密保存。' : wasEnc ? '当前没有设置密码，恢复后的数据<b>不加密</b>。' : '') + '</p>', '覆盖并恢复', () => {
        const ph = d.photos || {}, keys = Object.keys(ph);
        Promise.all(keys.map(k => phPut(k, ph[k]))).then(() => false, () => true).then(photoFail => {
          phCache.clear();
          db = { settings: d.settings || {}, myFormulas: d.myFormulas || [], patients: d.patients, visits: d.visits, draft: null }; draft = null; save(); closeModal();
          toast(photoFail ? '病历已恢复，但舌象照片未能写入' : '已从备份恢复' + (keys.length ? '（含 ' + keys.length + ' 张照片）' : ''), photoFail);
          go('dashboard');
        });
      }, true);
    }
  }

  /* ---------- 锁屏与密码 ---------- */
  const lockEl = $('#lock');
  function showLock() {
    document.body.classList.add('locked');
    lockEl.hidden = false;
    lockEl.innerHTML = '<form id="lockf" class="lock-box" autocomplete="off"><span class="seal">医</span><h1>中医诊疗系统</h1><p class="sub">数据已加密，请输入密码解锁</p>' +
      (canCrypto ? '<input type="password" id="lock-pw" name="pw" autocomplete="current-password" aria-label="密码" required><p class="lock-err" id="lock-err" role="alert"></p><button class="btn primary">解锁</button>'
        : '<p class="lock-err">当前打开方式不支持解密，请用 Chrome 或 Edge 打开。</p>') +
      '<button type="button" class="link" data-act="forgot">忘记密码？</button></form>';
    const i = $('#lock-pw'); if (i) i.focus();
  }
  function unlock(pw) {
    const err = $('#lock-err'), src = locked;
    err.textContent = '正在解锁…';
    let key;
    deriveKey(pw, unb64(src.salt)).then(k => { key = k; return decStr(k, src); }).then(t => {
      const d = JSON.parse(t);
      d.settings = d.settings || {}; d.myFormulas = d.myFormulas || []; d.tomb = d.tomb || {};
      db = d; cryptoKey = key; saltB64 = src.salt; locked = null;
      document.body.classList.remove('locked'); lockEl.hidden = true; lockEl.innerHTML = '';
      armIdle(); route(); queueSync(800);
    }, () => { err.textContent = '密码不正确'; const i = $('#lock-pw'); i.value = ''; i.focus(); });
  }
  function lockNow() {
    if (!cryptoKey) return;
    clearTimeout(saveTimer); save();
    saveChain.then(() => location.reload());   // 重新加载即清空内存里的明文和密钥
  }
  let idleTimer = 0, idleAt = 0;
  function armIdle() {
    clearTimeout(idleTimer);
    const m = Number(db.settings.autoLock == null ? 10 : db.settings.autoLock);
    if (cryptoKey && m > 0) idleTimer = setTimeout(lockNow, m * 60000);
  }
  ['click', 'keydown', 'input'].forEach(ev => document.addEventListener(ev, () => { const n = Date.now(); if (n - idleAt > 3000) { idleAt = n; armIdle(); } }, true));
  function pwForm(mode) {
    const cur = '<label class="f req"><span>当前密码</span><input type="password" name="cur" id="pw-cur" autocomplete="current-password" required></label>';
    const nw = '<label class="f req"><span>' + (mode === 'change' ? '新密码' : '密码') + '（至少 6 位）</span><input type="password" name="nw" id="pw-nw" autocomplete="new-password" minlength="6" required></label><label class="f req"><span>再输入一次</span><input type="password" name="nw2" id="pw-nw2" autocomplete="new-password" required></label>';
    const body = mode === 'set' ? nw + '<label style="display:flex;gap:8px;align-items:flex-start;cursor:pointer"><input type="checkbox" id="pw-ok" required style="margin-top:5px"><span>我明白：密码不会保存在任何地方，<b>忘记密码后数据无法找回</b>，也没有重置的办法。</span></label>'
      : mode === 'change' ? cur + nw + '<p class="fine">以前导出的加密备份文件仍用旧密码，修改后建议重新导出一份。</p>'
        : cur + '<p>取消后，病历和照片将<b>不加密</b>保存，打开页面不再需要密码。</p>';
    openModal('<h2>' + { set: '设置密码', change: '修改密码', remove: '取消密码' }[mode] + '</h2><form id="pwf" data-mode="' + mode + '" autocomplete="off"><div style="display:flex;flex-direction:column;gap:12px">' + body + '</div><p class="lock-err" id="pw-err" role="alert"></p><div class="acts"><button type="button" class="btn" data-act="modal-close">取消</button><button class="btn ' + (mode === 'remove' ? 'danger' : 'primary') + '">' + { set: '加密并保存', change: '修改密码', remove: '取消密码' }[mode] + '</button></div></form>');
  }
  async function doPw(form) {
    const f = new FormData(form), mode = form.dataset.mode, err = $('#pw-err');
    const cur = String(f.get('cur') || ''), nw = String(f.get('nw') || '');
    if (mode !== 'remove') {
      if (nw.length < 6) { err.textContent = '密码至少 6 位'; return; }
      if (nw !== String(f.get('nw2') || '')) { err.textContent = '两次输入的密码不一致'; return; }
    }
    err.textContent = '正在处理，请稍候…';
    try {
      if (mode !== 'set') {
        const ok = await Promise.all([deriveKey(cur, unb64(saltB64)), storedBlob()]).then(x => decStr(x[0], x[1])).then(() => true, () => false);
        if (!ok) { err.textContent = '当前密码不正确'; return; }
      }
      if (db.sync && mode === 'remove') { err.textContent = '已开启同步，请先断开同步再取消密码'; return; }
      if (db.sync && mode === 'change') {
        // 先用旧密码把两边同步齐，再换密钥并整体重新上传
        err.textContent = '正在同步…';
        if (!(await syncNow(true))) { err.textContent = '修改密码前需要先成功同步一次，请检查网络后重试'; return; }
        db.sync.forcePush = true;
      }
      clearTimeout(saveTimer);
      if (mode === 'remove') await rekey(null, null);
      else { const salt = crypto.getRandomValues(new Uint8Array(16)); await rekey(await deriveKey(nw, salt), b64(salt)); }
      phCache.clear(); closeModal(); armIdle(); queueSync(300);
      toast({ set: '已设置密码，数据已加密', change: '密码已修改', remove: '已取消密码' }[mode]);
      route();
    } catch (e) { err.textContent = '操作失败，请重试'; }
  }

  /* ---------- 多设备同步：GitHub 私有仓库，只上传密文 ----------
   * 仓库结构（第 2 版）：
   *   v2/meta.json                设置和删除记录（加密），带密钥标记 salt
   *   v2/r/<编号>.<修改时间>.json   每份病历 / 患者 / 常用方各一个加密文件；文件名带修改时间，看目录就知道哪份变了
   *   photos/<编号>.<密钥标记>.json 每张照片一个加密文件
   * 每次同步只提交改动过的文件，并且合成一次提交，仓库不会因为病历变多而越涨越快。
   * 旧版的 data.json（全部病历一个大文件）会被读出、合并后删除。
   * 合并规则：同一份记录以修改时间较晚的为准；删除靠 tomb 标记传播。 */
  const SHARED = ['clinic', 'doctor', 'showFour', 'autoLock', 'folders', 'u'];
  const RDIR = 'v2/r/', META = 'v2/meta.json', PDIR = 'photos/', LEGACY = 'data.json';
  const stamp = r => r.u || Date.parse(r.createdAt || r.date || '') || 0;
  const pickShared = st => { const o = {}; SHARED.forEach(k => { if (st && st[k] !== undefined) o[k] = st[k]; }); return o; };
  function payloadOf(d) { return { settings: pickShared(d.settings), myFormulas: d.myFormulas, patients: d.patients, visits: d.visits, tomb: d.tomb || {} }; }
  function canon(p) {
    const by = a => a.slice().sort((x, y) => (x.id < y.id ? -1 : 1)), t = {};
    Object.keys(p.tomb).sort().forEach(k => { t[k] = p.tomb[k]; });
    return JSON.stringify({ s: SHARED.map(k => p.settings[k]), f: by(p.myFormulas), p: by(p.patients), v: by(p.visits), t: t });
  }
  const canonMeta = m => canon({ settings: pickShared(m.settings), tomb: m.tomb || {}, myFormulas: [], patients: [], visits: [] });
  async function api(c, method, path, body) {
    let res;
    try {
      res = await fetch('https://api.github.com/repos/' + encodeURIComponent(c.owner) + '/' + encodeURIComponent(c.repo) + path, {
        method: method, cache: 'no-store', body: body ? JSON.stringify(body) : undefined,
        headers: { Authorization: 'Bearer ' + c.token, Accept: 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28' } });
    } catch (e) { throw { code: 'net' }; }
    if (res.status === 403 && res.headers.get('x-ratelimit-remaining') === '0') throw { code: 'rate' };
    if (res.status === 401 || res.status === 403) throw { code: 'auth' };
    if (res.status === 404) return null;
    if (res.status === 409 || res.status === 422) throw { code: 'conflict', status: res.status };
    if (!res.ok) throw { code: 'http', status: res.status };
    return res.json();
  }
  async function pool(items, n, fn) {
    let i = 0;
    const run = async () => { while (i < items.length) await fn(items[i++]); };
    await Promise.all(Array.from({ length: Math.min(n, items.length) }, run));
  }
  // 远端读取的缓存：没变就不重复下载，空闲时一次同步只需问一次 GitHub
  const ghCache = { commit: null, tree: null, list: null, metaSha: null, metaSalt: null, meta: null };
  const blobText = (c, sha) => api(c, 'GET', '/git/blobs/' + sha).then(b => { if (!b) throw { code: 'http', status: 404 }; return atob(b.content.replace(/\s/g, '')); });
  async function readHead(c) {
    const ref = await api(c, 'GET', '/git/ref/heads/' + (c.branch || 'main')).catch(e => { throw e.code === 'conflict' ? { code: 'empty' } : e; });
    if (!ref) throw { code: 'empty' };
    const head = ref.object.sha;
    if (ghCache.commit !== head) {
      const cm = await api(c, 'GET', '/git/commits/' + head);
      ghCache.commit = head; ghCache.tree = cm.tree.sha; ghCache.list = null;
    }
    if (!ghCache.list) {
      const t = await api(c, 'GET', '/git/trees/' + ghCache.tree + '?recursive=1');
      if (!t || t.truncated) throw { code: 'http', status: 'tree' };
      ghCache.list = t.tree;
    }
    return { head: head, tree: ghCache.tree, list: ghCache.list };
  }
  // 仓库里已有数据时，拿到它的加密对象（用来核对密码）；没有数据返回 null
  async function remoteAnchor(c) {
    const h = await readHead(c), e = h.list.find(x => x.path === META) || h.list.find(x => x.path === LEGACY);
    return e ? JSON.parse(await blobText(c, e.sha)) : null;
  }
  async function syncCore() {
    const c = db.sync, force = !!c.forcePush, tag = saltB64.replace(/[^A-Za-z0-9]/g, '').slice(0, 10);
    const h = await readHead(c);
    // 1. 看清云端有什么
    let metaE = null, legacyE = null;
    const recs = new Map(), stale = [], photos = new Map();
    h.list.forEach(e => {
      if (e.type !== 'blob') return;
      if (e.path === META) metaE = e;
      else if (e.path === LEGACY) legacyE = e;
      else if (e.path.indexOf(RDIR) === 0) {
        const m = /^v2\/r\/([^/]+)\.(\d+)\.json$/.exec(e.path); if (!m) return;
        const cur = recs.get(m[1]), x = { u: +m[2], path: e.path, sha: e.sha };
        if (!cur || x.u > cur.u) { if (cur) stale.push(cur.path); recs.set(m[1], x); } else stale.push(e.path);
      } else if (e.path.indexOf(PDIR) === 0) photos.set(e.path.slice(PDIR.length), e);
    });
    let rmeta = null;
    if (metaE) {
      if (ghCache.metaSha === metaE.sha && ghCache.metaSalt === saltB64) rmeta = ghCache.meta;
      else {
        const o = JSON.parse(await blobText(c, metaE.sha));
        if (o.salt === saltB64) {
          rmeta = JSON.parse(await decStr(cryptoKey, o).catch(() => { throw { code: 'pw', remote: o }; }));
          ghCache.metaSha = metaE.sha; ghCache.metaSalt = saltB64; ghCache.meta = rmeta;
        } else if (!force) throw { code: 'pw', remote: o };
      }
    }
    let legacy = null;   // 旧版大文件：读出来合并，然后删掉
    if (legacyE) {
      const o = JSON.parse(await blobText(c, legacyE.sha));
      if (o.salt === saltB64) legacy = JSON.parse(await decStr(cryptoKey, o).catch(() => 'null'));
      else if (!metaE && !force) throw { code: 'pw', remote: o };
    }
    // 2. 合并删除记录和设置
    const local = payloadOf(db), tomb = Object.assign({}, local.tomb);
    [rmeta, legacy].forEach(x => Object.keys((x && x.tomb) || {}).forEach(k => { if (!(tomb[k] >= x.tomb[k])) tomb[k] = x.tomb[k]; }));
    let settings = local.settings;
    [rmeta, legacy].forEach(x => { if (x && x.settings && (x.settings.u || 0) > (settings.u || 0)) settings = pickShared(x.settings); });
    // 3. 合并记录：本机的 + 旧大文件里的 + 云端比本机新的
    const idx = new Map();
    const take = (k, r) => { const cur = idx.get(r.id); if (!cur || stamp(r) > stamp(cur.r)) idx.set(r.id, { k: k, r: r }); };
    local.patients.forEach(r => take('p', r)); local.visits.forEach(r => take('v', r)); local.myFormulas.forEach(r => take('f', r));
    if (legacy) { (legacy.patients || []).forEach(r => take('p', r)); (legacy.visits || []).forEach(r => take('v', r)); (legacy.myFormulas || []).forEach(r => take('f', r)); }
    const want = [], unreadable = new Set();
    recs.forEach((e, id) => { if (tomb[id] >= e.u) return; const cur = idx.get(id); if (!cur || stamp(cur.r) < e.u) want.push([id, e]); });
    await pool(want, 6, async x => {
      try { const o = JSON.parse(await blobText(c, x[1].sha)); const d = JSON.parse(await decStr(cryptoKey, o)); take(d.k, d.r); }
      catch (err) { if (err && err.code && err.code !== 'http') throw err; unreadable.add(x[0]); }
    });
    const out = { p: [], v: [], f: [] };
    idx.forEach((x, id) => { if (!(tomb[id] >= stamp(x.r))) out[x.k].push(x.r); });
    // 4. 算出要上传、要删除的文件
    const entries = new Map();
    const put = (path, content) => entries.set(path, { path: path, mode: '100644', type: 'blob', content: content });
    const del = path => entries.set(path, { path: path, mode: '100644', type: 'blob', sha: null });
    const keep = new Set();
    for (const k of ['p', 'v', 'f']) for (const r of out[k]) {
      keep.add(r.id);
      const e = recs.get(r.id), u = stamp(r), path = RDIR + r.id + '.' + u + '.json';
      if (e && e.u === u && !force) continue;
      const o = await encStr(cryptoKey, JSON.stringify({ k: k, r: r }));
      put(path, JSON.stringify({ iv: o.iv, ct: o.ct }));
      if (e && e.path !== path) del(e.path);
    }
    recs.forEach((e, id) => { if (!keep.has(id) && !unreadable.has(id)) del(e.path); });
    stale.forEach(del);
    const meta = { settings: settings, tomb: tomb };
    if (force || !rmeta || canonMeta(meta) !== canonMeta(rmeta)) {
      const o = await encStr(cryptoKey, JSON.stringify(meta));
      put(META, JSON.stringify({ v: 2, salt: saltB64, iv: o.iv, ct: o.ct }));
    }
    if (legacyE && legacy) del(LEGACY);
    // 照片：云端缺的上传，本机缺的下载，没有病历引用的从云端删除
    const need = new Set(out.v.flatMap(v => (v.photos || []).map(p => p.id)));
    const have = new Set(await idb.keys().catch(() => []));
    let got = 0;
    await pool(Array.from(need), 4, async id => {
      const name = id + '.' + tag + '.json', e = photos.get(name);
      if (e) { if (!have.has(id)) { const o = JSON.parse(await blobText(c, e.sha)); await idb.put(id, { enc: 1, iv: o.iv, ct: o.ct }); got++; } }
      else if (have.has(id)) { const v = await idb.get(id); if (v && v.enc) put(PDIR + name, JSON.stringify({ iv: v.iv, ct: v.ct })); }
    });
    if (!unreadable.size) photos.forEach((e, name) => { const id = name.split('.')[0]; if (!need.has(id) || name !== id + '.' + tag + '.json') del(e.path); });
    // 5. 先更新本机，再把改动合成一次提交（别的设备抢先提交时 PATCH 返回 422，整个同步重来一次）
    const merged = { settings: settings, myFormulas: out.f, patients: out.p, visits: out.v, tomb: tomb };
    const changed = canon(merged) !== canon(local);
    if (changed) {
      db.myFormulas = out.f; db.patients = out.p; db.visits = out.v; db.tomb = tomb;
      SHARED.forEach(k => { if (settings[k] !== undefined) db.settings[k] = settings[k]; });
      if (db.draft && !P(db.draft.patientId)) db.draft = null;
    }
    if (entries.size) {
      let base = h.tree, chunk = [], size = 0;
      const flush = async () => { if (chunk.length) base = (await api(c, 'POST', '/git/trees', { base_tree: base, tree: chunk })).sha; chunk = []; size = 0; };
      for (const e of entries.values()) {
        const n = (e.content || '').length + 200;
        if (chunk.length && (chunk.length >= 100 || size + n > 1500000)) await flush();
        chunk.push(e); size += n;
      }
      await flush();
      const cm = await api(c, 'POST', '/git/commits', { message: 'sync', tree: base, parents: [h.head] });
      await api(c, 'PATCH', '/git/refs/heads/' + (c.branch || 'main'), { sha: cm.sha });
      ghCache.commit = cm.sha; ghCache.tree = base; ghCache.list = null;
    }
    delete c.forcePush;
    c.lastSync = Date.now();
    c.unreadable = unreadable.size;
    save();
    if (changed && !draft && modal.hidden) route(); else if (got) hydratePhotos(main);
  }
  let syncing = null, syncTimer = 0, pwAsked = false, pendingRemote = null;
  const syncMsg = { msg: '', err: false };
  function setSync(msg, err) {
    syncMsg.msg = msg; syncMsg.err = !!err;
    const el = $('#side-sync'); el.textContent = msg; el.hidden = !msg; el.classList.toggle('err', !!err);
    const s = $('#sync-status'); if (s) { s.textContent = msg; s.classList.toggle('allergy', !!err); }
  }
  function syncNow(manual) {
    if (!db.sync || !cryptoKey || locked) return Promise.resolve(false);
    if (syncing) return syncing;
    if (navigator.onLine === false) { setSync('离线，联网后自动同步', true); return Promise.resolve(false); }
    setSync('正在同步…');
    const run = n => syncCore().catch(e => { if (e && e.code === 'conflict' && n > 0) return run(n - 1); throw e; });
    syncing = run(2).then(() => {
      const t = new Date(), bad = db.sync && db.sync.unreadable;
      setSync('已同步 ' + pad(t.getHours()) + ':' + pad(t.getMinutes()) + (bad ? '（' + bad + ' 份云端记录无法解密）' : ''), !!bad); return true;
    }, e => {
      const code = e && e.code;
      setSync(code === 'auth' ? '同步失败：访问令牌无效、过期或权限不足' : code === 'net' ? '同步失败：连不上 GitHub' : code === 'pw' ? '同步暂停：云端数据的密码与本机不同'
        : code === 'rate' ? '同步暂停：GitHub 访问次数超限，稍后自动重试' : code === 'empty' ? '同步失败：仓库是空的，请先在仓库里建一个 README 文件'
        : code === 'http' && e.status === 404 ? '同步失败：找不到仓库，或令牌没有读写权限' : '同步失败，稍后自动重试', true);
      if (code === 'pw' && modal.hidden && (manual || !pwAsked)) { pwAsked = true; askSyncPw(e.remote); }
      return false;
    }).then(r => { syncing = null; return r; });
    return syncing;
  }
  function queueSync(ms) {
    if (!db || !db.sync) return;
    clearTimeout(syncTimer); syncTimer = setTimeout(() => syncNow(false), ms || 2500);
  }
  function askSyncPw(remote) {
    pendingRemote = remote;
    openModal('<h2>云端数据换了密码</h2><form id="syncpwf" autocomplete="off"><p>仓库里的数据是用另一个密码加密的（通常是你在另一台设备上修改了密码）。请输入那个密码，这台设备也会改用它。</p><label class="f req" style="margin-top:12px"><span>另一台设备现在使用的密码</span><input type="password" name="pw" id="syncpw" autocomplete="off" required></label><p class="lock-err" id="syncpw-err" role="alert"></p><div class="acts"><button type="button" class="btn" data-act="modal-close">以后再说</button><button class="btn primary">确定</button></div></form>');
  }
  async function adoptSyncPw(form) {
    const o = pendingRemote, err = $('#syncpw-err');
    err.textContent = '正在验证…';
    try {
      const key = await deriveKey(String(new FormData(form).get('pw')), unb64(o.salt));
      await decStr(key, o);
      clearTimeout(saveTimer); await rekey(key, o.salt); phCache.clear();
      pendingRemote = null; closeModal(); toast('密码已更新，继续同步'); syncNow(true);
    } catch (e) { err.textContent = '密码不正确'; }
  }
  function syncForm() {
    openModal('<h2>开启同步</h2><form id="syncf" autocomplete="off"><div style="display:flex;flex-direction:column;gap:12px">' +
      '<label class="f req"><span>GitHub 用户名</span><input type="text" name="owner" id="sync-owner" required></label>' +
      '<label class="f req"><span>私有仓库名</span><input type="text" name="repo" id="sync-repo" required></label>' +
      '<label class="f req"><span>访问令牌（以 github_pat_ 开头）</span><input type="password" name="token" id="sync-token" autocomplete="off" required></label>' +
      '<label class="f req"><span>密码</span><input type="password" name="pw" id="sync-pw" autocomplete="current-password" required></label>' +
      '<p class="fine">' + (cryptoKey ? '第一台设备：填这台设备的密码。第二台设备：填第一台设备的密码，这台设备会改用同一个密码。' : '这台设备还没有设密码，这里填的密码就会成为它的密码（至少 6 位）。如果另一台设备已经在同步，必须填和它相同的密码。忘记密码无法找回数据。') + '本机的示例数据不会带到云端。上传的全部是密文，令牌只保存在本机并随数据一起加密。</p>' +
      '</div><p class="lock-err" id="sync-err" role="alert"></p><div class="acts"><button type="button" class="btn" data-act="modal-close">取消</button><button class="btn primary">连接并同步</button></div></form>');
  }
  async function connectSync(form) {
    const f = new FormData(form), err = $('#sync-err'), pw = String(f.get('pw'));
    const c = { owner: String(f.get('owner')).trim(), repo: String(f.get('repo')).trim(), token: String(f.get('token')).trim() };
    if (!c.owner || !c.repo || !c.token) { err.textContent = '请把三项都填上'; return; }
    err.textContent = '正在连接…';
    try {
      const repo = await api(c, 'GET', '');
      if (!repo) { err.textContent = '找不到这个仓库，或令牌无权访问它'; return; }
      c.branch = repo.default_branch || 'main';
      ghCache.commit = null;
      const o = await remoteAnchor(c);
      if (o) {
        let key;
        try { key = await deriveKey(pw, unb64(o.salt)); await decStr(key, o); }
        catch (e) { err.textContent = '密码不对：仓库里已有数据，需要填另一台设备上使用的密码'; return; }
        if (o.salt !== saltB64) { clearTimeout(saveTimer); await rekey(key, o.salt); phCache.clear(); }
        const dp = db.patients.filter(p => p.demo).map(p => p.id);
        db.visits = db.visits.filter(v => !v.demo && dp.indexOf(v.patientId) < 0); db.patients = db.patients.filter(p => !p.demo);
      } else if (!cryptoKey) {
        // 这台设备还没设密码，仓库也是空的：直接用填的密码加密本机数据
        if (pw.length < 6) { err.textContent = '密码至少 6 位'; return; }
        const salt = crypto.getRandomValues(new Uint8Array(16));
        clearTimeout(saveTimer); await rekey(await deriveKey(pw, salt), b64(salt)); phCache.clear();
      } else {
        const ok = await Promise.all([deriveKey(pw, unb64(saltB64)), storedBlob()]).then(x => decStr(x[0], x[1])).then(() => true, () => false);
        if (!ok) { err.textContent = '密码不正确'; return; }
      }
      armIdle();
      db.sync = c; pwAsked = false; save(); closeModal(); route();
      const ok = await syncNow(true);
      toast(ok ? '同步已开启' : '设置已保存，但首次同步没有成功：' + syncMsg.msg, !ok);
      if (location.hash === '#settings' && modal.hidden) route();
    } catch (e) {
      err.textContent = e && e.code === 'auth' ? '访问令牌无效、过期或权限不足' : e && e.code === 'net' ? '连不上 GitHub，请检查网络' : e && e.code === 'empty' ? '这个仓库是空的，请先在仓库里建一个 README 文件' : '连接失败，请重试';
    }
  }
  function syncCard() {
    const c = db.sync;
    return '<section class="card"><h2>多设备同步</h2>' + (!canCrypto
      ? '<p class="sub">当前打开方式不支持加密，无法同步。请用 Chrome、Edge 或三星浏览器打开。</p>'
      : !c ? '<p class="sub">把加密后的数据存进你的 GitHub 私有仓库，让电脑和手机看到同一份病历。需要一个私有仓库和一个只能访问它的访问令牌。</p><div class="acts" style="margin-top:12px"><button class="btn primary" data-act="sync-form">开启同步</button></div>'
        : '<p>仓库 <b>' + esc(c.owner + '/' + c.repo) + '</b>　<span id="sync-status"' + (syncMsg.err ? ' class="allergy"' : '') + '>' + esc(syncMsg.msg) + '</span></p><p class="fine" style="margin-top:4px">上次成功同步：' + (c.lastSync ? dTime(c.lastSync) : '还没有') + '。保存病历后会自动同步，另外每 3 分钟检查一次。</p><div class="acts" style="margin-top:12px"><button class="btn" data-act="sync-now">立即同步</button><button class="btn danger" data-act="sync-off">断开同步</button></div>') + '</section>';
  }

  /* ---------- 病案分类：按中医病名 / 证型 / 西医诊断自动归类，加上自建的「病案夹」 ----------
     病案夹记在病历自己的 tags 上，跟着病历一起加密、同步，不需要另外的存储 */
  const NONE = '~none';
  const splitNames = t => String(t || '').split(/[、，,；;／\/]+/).map(x => x.trim()).filter(Boolean);
  const CASE_MODES = {
    dz: { label: '中医病名', of: v => splitNames(v.disease), none: '未填病名' },
    sy: { label: '证型', of: v => splitNames(v.syndrome), none: '未填证型' },
    wx: { label: '西医诊断', of: v => splitNames(v.western), none: '未填西医诊断' },
    tag: { label: '我的病案夹', of: v => (v.tags || []).slice(), none: null }
  };
  // 病案夹 = 设置里登记过的名字（可以是空的）+ 病历上用到的名字
  const allTags = () => Array.from(new Set((db.settings.folders || []).concat(db.visits.flatMap(v => v.tags || [])))).sort((a, b) => a.localeCompare(b, 'zh'));
  const cleanName = t => String(t || '').trim().replace(/[\/／]/g, '-').slice(0, 30);
  function setFolders(list) {
    db.settings.folders = Array.from(new Set(list.filter(Boolean))).sort((a, b) => a.localeCompare(b, 'zh'));
    db.settings.u = Date.now(); queueSync(2500);
  }
  function caseGroups(mode) {
    const m = CASE_MODES[mode], map = new Map();
    db.visits.forEach(v => {
      let keys = m.of(v);
      if (!keys.length) { if (!m.none) return; keys = [NONE]; }
      Array.from(new Set(keys)).forEach(k => { if (!map.has(k)) map.set(k, []); map.get(k).push(v); });
    });
    if (mode === 'tag') (db.settings.folders || []).forEach(k => { if (!map.has(k)) map.set(k, []); });
    return Array.from(map, x => ({ key: x[0], name: x[0] === NONE ? m.none : x[0], visits: x[1].sort(byDateDesc), patients: new Set(x[1].map(v => v.patientId)).size }))
      .sort((a, b) => (a.key === NONE) - (b.key === NONE) || b.patients - a.patients || b.visits.length - a.visits.length || a.name.localeCompare(b.name, 'zh'));
  }
  // 路由里会整体解码一次，所以名字要编码两次，名字里有「/」也不会出错
  const caseHref = (mode, key) => 'cases/' + mode + '/' + encodeURIComponent(encodeURIComponent(key));
  function caseCards(mode, q) {
    q = (q || '').trim();
    const gs = caseGroups(mode).filter(g => !q || g.name.indexOf(q) >= 0);
    if (!gs.length) return '<p class="empty" style="grid-column:1/-1">' + (q ? '没有匹配的分类' : mode === 'tag' ? '还没有病案夹。点右上角「新建病案夹」，或者在任意一份病历里点「加入病案夹」。' : '还没有病历') + '</p>';
    return gs.map(g => {
      const top = tally(g.visits.map(v => v.rx.formula)).slice(0, 2).map(x => x[0]).join('、');
      return '<button type="button" class="case-card' + (g.key === NONE ? ' none' : '') + '" data-act="go" data-to="' + esc(caseHref(mode, g.key)) + '"><b>' + esc(g.name) + '</b>' +
        '<span class="case-n">' + g.patients + ' 位患者 · ' + g.visits.length + ' 次就诊</span>' +
        '<span class="fine">' + (g.visits.length ? '最近 ' + dOnly(g.visits[0].date) + (top ? '　常用：' + esc(top) : '') : '还没有病历，点进去添加') + '</span></button>';
    }).join('');
  }
  function vCases(mode) {
    mode = CASE_MODES[mode] ? mode : 'dz';
    return '<header class="head"><div><h1>病案分类</h1><p class="sub">按病名、证型、西医诊断自动归类；也可以建自己的病案夹。点进去看这一类的全部患者和病历。</p></div>' +
      '<div class="acts"><input id="cq" type="search" data-mode="' + mode + '" placeholder="搜索分类名" style="width:200px">' + (mode === 'tag' ? '<button class="btn primary" data-act="tag-new">新建病案夹</button>' : '') + '</div></header>' +
      '<div class="tabs">' + Object.keys(CASE_MODES).map(k => '<a href="#cases/' + k + '" class="' + (k === mode ? 'on' : '') + '">' + CASE_MODES[k].label + (k === 'tag' ? '（' + allTags().length + '）' : '') + '</a>').join('') + '</div>' +
      '<div class="case-grid" id="case-grid">' + caseCards(mode, '') + '</div>';
  }
  function vCase(mode, key) {
    const m = CASE_MODES[mode]; if (!m) return vCases('dz');
    const g = caseGroups(mode).find(x => x.key === key);
    const name = key === NONE ? m.none : key;
    if (g && !g.visits.length) return '<header class="head"><div><h1>' + esc(name) + '</h1><p class="sub"><a class="link" href="#cases/tag">病案分类</a> / 我的病案夹</p></div>' +
      '<div class="acts"><button class="btn" data-act="tag-rename" data-k="' + esc(key) + '">改名</button><button class="btn danger" data-act="tag-drop" data-k="' + esc(key) + '">删除这个病案夹</button><button class="btn primary" data-act="pick-open" data-k="' + esc(key) + '">添加病历</button></div></header>' +
      '<section class="card"><p class="empty">这个病案夹还是空的。点「添加病历」，从全部病历里勾选要放进来的。</p><div class="acts" style="justify-content:center"><button class="btn primary" data-act="pick-open" data-k="' + esc(key) + '">添加病历</button></div></section>';
    if (!g) return '<header class="head"><div><h1>' + esc(name) + '</h1><p class="sub"><a class="link" href="#cases/' + mode + '">病案分类</a> / ' + m.label + '</p></div></header><p class="empty">这一类下面已经没有病历了。</p>';
    const byP = new Map();
    g.visits.forEach(v => { if (!byP.has(v.patientId)) byP.set(v.patientId, []); byP.get(v.patientId).push(v); });
    const rxs = g.visits.filter(v => v.rx.herbs.length);
    const herbs = tally(rxs.flatMap(v => Array.from(new Set(v.rx.herbs.map(h => h.name.trim()))))).slice(0, 10).map(x => x[0] + ' ' + x[1]);
    const line = (t, arr) => arr.length ? '<p><b>' + t + '</b>' + arr.map(esc).join('、') + '</p>' : '';
    const ctrl = mode === 'tag' ? '<button class="btn" data-act="tag-rename" data-k="' + esc(key) + '">改名</button><button class="btn danger" data-act="tag-drop" data-k="' + esc(key) + '">删除这个病案夹</button><button class="btn" data-act="pick-open" data-k="' + esc(key) + '">添加 / 移出病历</button>'
      : key !== NONE ? '<button class="btn" data-act="case-rename" data-mode="' + mode + '" data-k="' + esc(key) + '">改名或合并</button>' : '';
    return '<header class="head"><div><h1>' + esc(name) + '</h1><p class="sub"><a class="link" href="#cases/' + mode + '">病案分类</a> / ' + m.label + '</p></div>' +
      '<div class="acts">' + ctrl + '<button class="btn primary" data-act="case-csv" data-mode="' + mode + '" data-k="' + esc(key) + '">导出这一类（CSV）</button></div></header>' +
      '<p class="sum"><b>' + byP.size + '</b> 位患者<i></i><b>' + g.visits.length + '</b> 次就诊<i></i><b>' + rxs.length + '</b> 张处方<i></i>' + dOnly(g.visits[g.visits.length - 1].date) + ' 至 ' + dOnly(g.visits[0].date) + '</p>' +
      '<section class="card case-sum">' +
      (mode !== 'dz' ? line('病名', tally(g.visits.flatMap(v => splitNames(v.disease))).slice(0, 5).map(x => x[0] + ' ' + x[1])) : '') +
      (mode !== 'sy' ? line('证型', tally(g.visits.flatMap(v => splitNames(v.syndrome))).slice(0, 5).map(x => x[0] + ' ' + x[1])) : '') +
      line('常用方', tally(g.visits.map(v => v.rx.formula)).slice(0, 5).map(x => x[0] + ' ' + x[1])) +
      line('高频药物', herbs) +
      '<p class="fine">数字是出现的次数。想看更细的用药规律，可以导出 CSV。</p></section>' +
      Array.from(byP, x => {
        const pt = P(x[0]) || { id: '', name: '（已删除）', gender: '' }, vs = x[1];
        return '<section class="card case-pt"><header><h2>' + (pt.id ? '<a class="link" href="#patient/' + pt.id + '">' + esc(pt.name) + '</a>' : esc(pt.name)) + idTag(pt) + '</h2><span class="muted">' + esc(pt.gender || '') + (pt.id ? ' · ' + ageText(pt) : '') + '　' + vs.length + ' 次就诊</span></header>' +
          visitTable(vs, false) + '</section>';
      }).join('');
  }
  function caseVisits(mode, key) { const g = caseGroups(mode).find(x => x.key === key); return g ? g.visits : []; }
  function tagForm(v) {
    const tags = allTags(), mine = v.tags || [];
    const same = v.disease ? db.visits.filter(x => x.id !== v.id && x.patientId === v.patientId && splitNames(x.disease).some(n => splitNames(v.disease).indexOf(n) >= 0)) : [];
    openModal('<h2>加入病案夹</h2><form id="tagf" data-id="' + v.id + '" autocomplete="off"><div style="display:flex;flex-direction:column;gap:10px">' +
      (tags.length ? tags.map((t, i) => '<label style="display:flex;gap:8px;align-items:center"><input type="checkbox" name="t" id="tag-' + i + '" value="' + esc(t) + '"' + (mine.indexOf(t) >= 0 ? ' checked' : '') + '>' + esc(t) + '</label>').join('') : '<p class="fine">还没有病案夹，在下面起个名字就会新建。</p>') +
      '<label class="f"><span>新建病案夹（可选）</span><input type="text" name="nw" id="tag-new" placeholder="如：失眠跟诊、论文病例" maxlength="30"></label>' +
      (same.length ? '<label style="display:flex;gap:8px;align-items:flex-start"><input type="checkbox" name="same" id="tag-same" checked style="margin-top:5px"><span>同时把这位患者同病名的另外 ' + same.length + ' 次就诊也放进勾选的病案夹</span></label>' : '') +
      '</div><div class="acts"><button type="button" class="btn" data-act="modal-close">取消</button><button class="btn primary">保存</button></div></form>');
  }
  function saveTags(form) {
    const v = V(form.dataset.id); if (!v) return;
    const f = new FormData(form), nw = String(f.get('nw') || '').trim().replace(/[\/／]/g, '-');
    const picked = f.getAll('t').map(String).concat(nw ? [nw] : []);
    if (nw && (db.settings.folders || []).indexOf(nw) < 0) setFolders((db.settings.folders || []).concat([nw]));
    const before = new Set(v.tags || []);
    const added = picked.filter(t => !before.has(t)), removed = Array.from(before).filter(t => picked.indexOf(t) < 0);
    const targets = [v].concat(f.get('same') && v.disease ? db.visits.filter(x => x.id !== v.id && x.patientId === v.patientId && splitNames(x.disease).some(n => splitNames(v.disease).indexOf(n) >= 0)) : []);
    let n = 0;
    targets.forEach((x, i) => {
      const cur = new Set(x.tags || []), size = cur.size, had = JSON.stringify(Array.from(cur).sort());
      added.forEach(t => cur.add(t));
      if (i === 0) removed.forEach(t => cur.delete(t));   // 取消勾选只影响这一份病历
      const next = Array.from(cur).sort((a, b) => a.localeCompare(b, 'zh'));
      if (JSON.stringify(next.slice().sort()) !== had || cur.size !== size) { if (next.length) x.tags = next; else delete x.tags; touch(x); n++; }
    });
    save(); closeModal(); route();
    toast(n ? '已更新 ' + n + ' 份病历的病案夹' : '没有变化');
  }
  // 批量改名：病名 / 证型 / 西医诊断里的某个名字，或病案夹名字
  // 批量添加：从全部病历里勾选放进病案夹（已在里面的默认勾上，取消勾选就是移出）
  const pickText = v => { const pt = P(v.patientId) || {}; return [pt.name || '', pt.mrn || '', v.chief, v.disease, v.syndrome, v.western, v.rx.formula, (v.tags || []).join(' ')].join(' ').toLowerCase(); };
  function pickForm(key) {
    const list = db.visits.slice().sort(byDateDesc);
    openModal('<h2>「' + esc(key) + '」里放哪些病历</h2><form id="pickf" data-k="' + esc(key) + '" autocomplete="off">' +
      '<input type="search" id="pick-q" placeholder="搜索姓名、主诉、诊断、方名" style="margin-bottom:8px">' +
      '<div class="pick-bar"><button type="button" class="btn sm" data-act="pick-all" data-v="1">全选显示的</button><button type="button" class="btn sm" data-act="pick-all" data-v="">全不选显示的</button><span class="fine" id="pick-n"></span></div>' +
      '<div class="pick-list" id="pick-list">' + (list.length ? list.map(v => {
        const pt = P(v.patientId) || { name: '（已删除）' };
        return '<label class="pick-row" data-s="' + esc(pickText(v)) + '"><input type="checkbox" name="v" value="' + v.id + '"' + ((v.tags || []).indexOf(key) >= 0 ? ' checked' : '') + '>' +
          '<span class="nowrap">' + dOnly(v.date) + '</span><b>' + esc(pt.name) + '</b><span>' + esc(dxText(v)) + '</span><span class="muted">' + esc(v.chief) + '</span></label>';
      }).join('') : '<p class="empty">还没有病历</p>') + '</div>' +
      '<div class="acts"><button type="button" class="btn" data-act="modal-close">取消</button><button class="btn primary">保存</button></div></form>', true);
    pickCount();
  }
  function pickCount() {
    const el = $('#pick-n'); if (!el) return;
    el.textContent = '已选 ' + modal.querySelectorAll('#pick-list input:checked').length + ' 份';
  }
  function savePick(form) {
    const key = form.dataset.k, on = new Set(new FormData(form).getAll('v').map(String));
    let add = 0, out = 0;
    db.visits.forEach(v => {
      const had = (v.tags || []).indexOf(key) >= 0, want = on.has(v.id);
      if (had === want) return;
      if (want) { v.tags = (v.tags || []).concat([key]).sort((a, b) => a.localeCompare(b, 'zh')); add++; }
      else { v.tags = v.tags.filter(t => t !== key); if (!v.tags.length) delete v.tags; out++; }
      touch(v);
    });
    if ((db.settings.folders || []).indexOf(key) < 0) setFolders((db.settings.folders || []).concat([key]));
    save(); closeModal(); route();
    toast(add || out ? (add ? '放进 ' + add + ' 份' : '') + (add && out ? '，' : '') + (out ? '移出 ' + out + ' 份' : '') : '没有变化');
  }
  function renameAll(mode, from, to) {
    let n = 0;
    if (mode === 'tag' && (db.settings.folders || []).indexOf(from) >= 0) setFolders(db.settings.folders.map(t => t === from ? to : t));
    db.visits.forEach(v => {
      if (mode === 'tag') {
        if (!(v.tags || []).some(t => t === from)) return;
        v.tags = Array.from(new Set(v.tags.map(t => t === from ? to : t).filter(Boolean))).sort((a, b) => a.localeCompare(b, 'zh'));
        if (!v.tags.length) delete v.tags;
      } else {
        const field = { dz: 'disease', sy: 'syndrome', wx: 'western' }[mode], names = splitNames(v[field]);
        if (names.indexOf(from) < 0) return;
        v[field] = Array.from(new Set(names.map(x => x === from ? to : x))).join('、');
      }
      touch(v); n++;
    });
    save();
    return n;
  }
  function renameForm(mode, key) {
    const m = CASE_MODES[mode], others = caseGroups(mode).filter(g => g.key !== key && g.key !== NONE).map(g => g.name);
    const n = caseVisits(mode, key).length;
    openModal('<h2>' + (mode === 'tag' ? '病案夹改名' : m.label + '改名或合并') + '</h2><form id="renf" data-mode="' + mode + '" data-k="' + esc(key) + '" autocomplete="off">' +
      '<p class="fine" style="margin-bottom:10px">会把 ' + n + ' 份病历里的「' + esc(key) + '」改成新名字。' + (mode === 'tag' ? '' : '新名字如果已经存在，就等于把两类合并成一类，比如把「胃脘痛」并入「胃痛」。') + '</p>' +
      '<label class="f req"><span>新名字</span><input type="text" name="to" id="ren-to" list="ren-list" required maxlength="30" value="' + esc(key) + '"></label>' +
      '<datalist id="ren-list">' + others.map(o => '<option value="' + esc(o) + '">').join('') + '</datalist>' +
      '<div class="acts"><button type="button" class="btn" data-act="modal-close">取消</button><button class="btn primary">确定</button></div></form>');
  }

  /* ---------- 病历统计 ---------- */
  const rq = { kw: '', from: '', to: '' };
  function filteredVisits() {
    const kw = rq.kw.trim().toLowerCase();
    return db.visits.filter(v => {
      const day = dOnly(v.date);
      if (rq.from && day < rq.from) return false;
      if (rq.to && day > rq.to) return false;
      if (!kw) return true;
      const p = P(v.patientId);
      return [(p && p.name) || '', (p && p.mrn) || '', v.chief, v.disease, v.syndrome, v.western, v.rx.formula, v.rx.herbs.map(h => h.name).join(' '), v.symptoms.join(' '), v.hpi, v.labs || '', (v.tags || []).join(' ')].join(' ').toLowerCase().indexOf(kw) >= 0;
    }).sort(byDateDesc);
  }
  const tally = arr => { const m = new Map(); arr.forEach(x => { if (x) m.set(x, (m.get(x) || 0) + 1); }); return Array.from(m).sort((a, b) => b[1] - a[1] || String(a[0]).localeCompare(String(b[0]), 'zh')); };
  const pct = (n, d) => d ? Math.round(n / d * 1000) / 10 + '%' : '—';
  function statTable(title, heads, rows, note) {
    return '<section class="card"><h2>' + title + '</h2>' + (rows.length ? '<div class="tw"><table class="list stat"><thead><tr>' + heads.map((h, i) => '<th' + (i ? ' class="num"' : '') + '>' + h + '</th>').join('') + '</tr></thead><tbody>' +
      rows.map(r => '<tr>' + r.map((c, i) => '<td' + (i ? ' class="num"' : '') + '>' + esc(c) + '</td>').join('') + '</tr>').join('') + '</tbody></table></div>' : '<p class="empty">暂无数据</p>') + (note ? '<p class="fine" style="margin-top:8px">' + note + '</p>' : '') + '</section>';
  }
  function recBody() {
    const list = filteredVisits(), n = list.length, rxs = list.filter(v => v.rx.herbs.length), nr = rxs.length;
    const herbStat = new Map(), pairs = [];
    rxs.forEach(v => {
      const names = Array.from(new Set(v.rx.herbs.map(h => h.name.trim()))).sort((a, b) => a.localeCompare(b, 'zh'));
      names.forEach(nm => { const s = herbStat.get(nm) || { n: 0, g: 0, gn: 0 }; s.n++; herbStat.set(nm, s); });
      v.rx.herbs.forEach(h => { const s = herbStat.get(h.name.trim()); if (h.unit === 'g' && h.dose > 0) { s.g += Number(h.dose); s.gn++; } });
      for (let i = 0; i < names.length; i++) for (let j = i + 1; j < names.length; j++) pairs.push(names[i] + ' + ' + names[j]);
    });
    const herbRows = Array.from(herbStat).sort((a, b) => b[1].n - a[1].n || a[0].localeCompare(b[0], 'zh')).slice(0, 20).map(x => [x[0], x[1].n, pct(x[1].n, nr), x[1].gn ? Math.round(x[1].g / x[1].gn * 10) / 10 + ' g' : '—']);
    const pairRows = tally(pairs).filter(x => x[1] >= 2).slice(0, 15).map(x => [x[0], x[1], pct(x[1], nr)]);
    const eff = list.filter(v => v.effect);
    const rows3 = (arr, total) => tally(arr).slice(0, 10).map(x => [x[0], x[1], pct(x[1], total)]);
    return '<p class="sum">符合条件的病历 <b>' + n + '</b> 份<i></i>患者 <b>' + new Set(list.map(v => v.patientId)).size + '</b> 人<i></i>处方 <b>' + nr + '</b> 张</p>' +
      '<div class="acts" style="margin-bottom:16px"><button class="btn" data-act="csv-visits">导出病历表（CSV）</button><button class="btn" data-act="csv-matrix">导出用药矩阵（CSV）</button><span class="fine">可用 Excel / SPSS 打开，做频次、关联规则等用药规律分析。</span></div>' +
      '<div class="stats">' +
      statTable('中医病名', ['病名', '例次', '占比'], rows3(list.map(v => v.disease), n)) +
      statTable('证型', ['证型', '例次', '占比'], rows3(list.map(v => v.syndrome), n)) +
      statTable('疗效评价', ['疗效', '例次', '占比'], rows3(eff.map(v => v.effect), eff.length), eff.length ? '复诊时对上次治疗的评价，共 ' + eff.length + ' 次。总有效率 ' + pct(eff.filter(v => v.effect !== '无效').length, eff.length) + '。' : '复诊接诊时在「上次治疗的疗效」里选择后，这里会统计。') +
      statTable('高频药物（前 20）', ['药名', '频次', '使用率', '平均剂量'], herbRows) +
      statTable('常用药对（前 15）', ['药对', '同现', '占处方'], pairRows, pairRows.length ? '' : '同时出现在 2 张及以上处方里的药对会列在这里。') +
      '</div>' +
      '<section class="card"><h2>病历列表</h2>' + visitTable(list.slice(0, 50), true) + (n > 50 ? '<p class="fine">仅显示最近 50 份，导出 CSV 可得到全部。</p>' : '') + '</section>';
  }
  function vRecords() {
    return '<header class="head"><div><h1>病历统计</h1><p class="sub">按关键词和日期筛选病历，统计病种、证型和用药规律。</p></div></header>' +
      '<section class="card filt"><label class="f"><span>关键词（姓名 / 主诉 / 症状 / 诊断 / 方名 / 药名）</span><input type="search" id="rq-kw" value="' + esc(rq.kw) + '"></label>' +
      '<label class="f"><span>起始日期</span><input type="date" id="rq-from" value="' + rq.from + '"></label><label class="f"><span>截止日期</span><input type="date" id="rq-to" value="' + rq.to + '"></label>' +
      '<button class="btn" data-act="rq-clear">清除筛选</button></section><div id="rec-body">' + recBody() + '</div>';
  }
  function download(name, text, type) {
    const a = document.createElement('a');
    a.href = URL.createObjectURL(new Blob([text], { type: type }));
    a.download = name; document.body.appendChild(a); a.click(); a.remove();
    setTimeout(() => URL.revokeObjectURL(a.href), 2000);
  }
  const csv = rows => '﻿' + rows.map(r => r.map(c => '"' + String(c == null ? '' : c).replace(/"/g, '""') + '"').join(',')).join('\r\n');
  function csvVisits(only, fname) {
    const list = (only || filteredVisits()).slice().sort((a, b) => new Date(a.date) - new Date(b.date));
    if (!list.length) { toast('没有可导出的病历', true); return; }
    const rows = [['就诊时间', '姓名', '病历号', '性别', '年龄', '初复诊', '妊娠期', '主诉', '现病史', '症状', '舌质', '舌苔', '脉象', '四诊补充', '辅助检查', '中医病名', '证型', '西医诊断', '治法', '上次疗效', '方名', '药物组成', '药味数', '剂数', '用法', '医嘱', '病案夹'].concat(HIST.map(h => h.label))];
    list.forEach(v => {
      const p = P(v.patientId) || {}, a = p.id ? ageOf(p) : null, has = v.rx.herbs.length;
      rows.push([dTime(v.date), p.name || '', p.mrn || '', p.gender || '', a == null ? '' : a, v.type, v.pregnant ? '是' : '', v.chief, v.hpi, v.symptoms.join('、'), v.tongueBody.join('、'), v.tongueCoat.join('、'), v.pulse.join('、'), v.exam, v.labs || '', v.disease, v.syndrome, v.western, v.method, v.effect || '', v.rx.formula,
        v.rx.herbs.map(h => h.name + h.dose + h.unit + (h.note ? '(' + h.note + ')' : '')).join('、'), has, has ? v.rx.doses : '', has ? v.rx.usage : '', v.advice, (v.tags || []).join('、')].concat(HIST.map(h => p[h.k] || '')));
    });
    download((fname || '病历表') + '_' + dOnly(new Date()) + '.csv', csv(rows), 'text/csv;charset=utf-8');
    toast('已导出 ' + list.length + ' 份病历');
  }
  function csvMatrix() {
    const list = filteredVisits().filter(v => v.rx.herbs.length).reverse();
    if (!list.length) { toast('没有可导出的处方', true); return; }
    const sets = list.map(v => new Set(v.rx.herbs.map(h => h.name.trim())));
    const herbs = tally(sets.flatMap(s => Array.from(s))).map(x => x[0]);
    const rows = [['序号', '就诊时间', '姓名', '中医病名', '证型'].concat(herbs)];
    list.forEach((v, i) => rows.push([i + 1, dTime(v.date), (P(v.patientId) || {}).name || '', v.disease, v.syndrome].concat(herbs.map(h => sets[i].has(h) ? 1 : 0))));
    download('用药矩阵_' + dOnly(new Date()) + '.csv', csv(rows), 'text/csv;charset=utf-8');
    toast('已导出 ' + list.length + ' 张处方 × ' + herbs.length + ' 味药');
  }
  function saveMy(form) {
    const name = String(new FormData(form).get('name')).trim();
    if (!name) { toast('请填写方名', true); return; }
    const herbs = clone(draft.rx.herbs.filter(h => h.name.trim()));
    const old = db.myFormulas.find(f => f.name === name);
    if (old) { old.herbs = herbs; old.createdAt = new Date().toISOString(); touch(old); }
    else db.myFormulas.push(touch({ id: uid(), name: name, herbs: herbs, createdAt: new Date().toISOString() }));
    save(); closeModal(); $('#fx-pick').innerHTML = fxOptions();
    toast(old ? '已更新常用方「' + name + '」' : '已存为常用方「' + name + '」');
  }

  /* ---------- 路由 ---------- */
  function route() {
    closeViewer();
    if (locked) return;
    $('#side-lock').hidden = !cryptoKey;
    const parts = decodeURIComponent(location.hash.slice(1) || 'dashboard').split('/');
    const view = parts[0], a = parts[1], b = parts[2], c = parts[3];
    const missing = '<p class="empty">没有找到这条记录。<a class="link" href="#dashboard">回工作台</a></p>';
    let html, nav = view;
    draft = null;
    if (!modal.hidden) closeModal();
    if (view === 'patients') html = vPatients(false);
    else if (view === 'patient') { html = P(a) ? vPatient(P(a)) : missing; nav = 'patients'; }
    else if (view === 'consult') {
      if (!a && draftDirty() && P(db.draft.patientId)) { location.replace('#consult/' + db.draft.patientId + (db.draft.id ? '/edit/' + db.draft.id : '')); return; }
      if (!a) html = vPatients(true);
      else if (!P(a)) html = missing;
      else { prepareDraft(P(a), b, c); html = vConsult(P(a)); }
    }
    else if (view === 'visit') { html = V(a) ? vVisit(V(a)) : missing; nav = 'patients'; }
    else if (view === 'records') html = vRecords();
    else if (view === 'cases') html = b != null ? vCase(a, decodeURIComponent(b)) : vCases(a);
    else if (view === 'library') html = vLibrary(a);
    else if (view === 'settings') html = vSettings();
    else { html = vDashboard(); nav = 'dashboard'; }
    main.innerHTML = html;
    document.querySelectorAll('#nav a').forEach(el => el.classList.toggle('on', el.dataset.nav === nav));
    window.scrollTo(0, 0);
    if (draft) { updateSuggest(); renderRx(); updateDiff(); renderPhotos(); save(); }
    hydratePhotos(main);
    gcPhotos();
  }

  /* ---------- 事件 ---------- */
  const acts = {
    go: el => go(el.dataset.to),
    'modal-close': closeModal,
    'pr-import': () => prImport(),
    'modal-yes': () => { const f = pendingYes; if (f) f(); },
    'patient-form': el => patientForm(el.dataset.id, el.dataset.then),
    'patient-del': el => {
      const p = P(el.dataset.id), n = visitsOf(p.id).length;
      confirmBox('删除患者', '<p>将删除 <b>' + esc(p.name) + '</b> 的档案' + (n ? '及其 ' + n + ' 份病历' : '') + '，无法恢复。</p>', '删除', () => {
        bury(p.id); visitsOf(p.id).forEach(v => bury(v.id));
        db.patients = db.patients.filter(x => x.id !== p.id); db.visits = db.visits.filter(v => v.patientId !== p.id);
        if (db.draft && db.draft.patientId === p.id) db.draft = null;
        save(); closeModal(); toast('已删除'); go('patients');
      }, true);
    },
    'visit-del': el => {
      const v = V(el.dataset.id);
      confirmBox('删除病历', '<p>将删除 ' + dTime(v.date) + ' 的这份病历，无法恢复。</p>', '删除', () => {
        bury(v.id); db.visits = db.visits.filter(x => x.id !== v.id); save(); closeModal(); toast('已删除'); go('patient/' + v.patientId);
      }, true);
    },
    chip: el => {
      const arr = draft[el.dataset.g], v = el.dataset.v, i = arr.indexOf(v);
      if (i >= 0) arr.splice(i, 1); else arr.push(v);
      el.classList.toggle('on', i < 0); el.setAttribute('aria-pressed', i < 0);
      updateSuggest(); updateDiff(); renderRxMeta(); queueSave();
    },
    adopt: el => {
      const sy = T.SYNDROMES.find(s => s.name === el.dataset.sy);
      draft.syndrome = sy.name; draft.method = sy.method;
      $('#c-syndrome').value = sy.name; $('#c-method').value = sy.method;
      queueSave();
      if (el.dataset.fx) askFormula(el.dataset.fx); else toast('已填入证型和治法');
    },
    'fx-pick': el => { const name = $('#fx-pick').value; if (!name) { toast('请先选择方剂', true); return; } snapRx(); loadFormula(name, el.dataset.mode); },
    'fx-load': el => { const fx = el.dataset.fx, mode = el.dataset.mode; closeModal(); snapRx(); loadFormula(fx, mode); },
    'rx-go': () => { const i = $('#rx-quick'); runRx(i.value); i.value = ''; i.focus(); },
    'rx-clear': () => { if (!draft.rx.herbs.length && !draft.rx.formula) return; snapRx(); draft.rx.herbs = []; draft.rx.formula = ''; $('#c-formula').value = ''; renderRx(); queueSave(); toast('已清空，点「撤销」可以恢复'); },
    'rx-undo': () => {
      if (!rxUndo) { toast('没有可撤销的操作', true); return; }
      const cur = clone(draft.rx); draft.rx = rxUndo; rxUndo = cur;
      $('#c-formula').value = draft.rx.formula; $('#c-doses').value = draft.rx.doses; $('#c-usage').value = draft.rx.usage;
      renderRx(); queueSave(); toast('已撤销（再点一次可恢复）');
    },
    'rx-text': () => openModal('<h2>整方文本编辑</h2><form id="rxtf" autocomplete="off"><label class="f"><span>一味药写「药名+剂量」，用空格或顿号隔开；煎法写在后面，如 石膏30先煎、阿胶9(烊化)</span><textarea name="t" id="rxt" rows="8" style="font-size:15px;line-height:1.9">' + esc(herbsToText(draft.rx.herbs)) + '</textarea></label><p class="fine" style="margin-top:8px">保存后会用这里的内容替换整张处方，可以随意增删、调换顺序。</p><div class="acts"><button type="button" class="btn" data-act="modal-close">取消</button><button class="btn primary">保存</button></div></form>', true),
    'rx-ins': el => {
      const i = +el.dataset.i + 1;
      draft.rx.herbs.splice(i, 0, { name: '', dose: '', unit: 'g', note: '' });
      rxKeep = i; renderRx(); queueSave();
      const n = $('#h-name-' + i); if (n) n.focus();
    },
    'rx-del': el => { draft.rx.herbs.splice(+el.dataset.i, 1); renderRx(); queueSave(); },
    advice: el => {
      const ta = $('#c-advice'), v = el.dataset.v;
      draft.advice = (draft.advice ? draft.advice.replace(/[，。\s]*$/, '') + '，' : '') + v; ta.value = draft.advice; queueSave();
    },
    'consult-save': el => saveVisit(!!el.dataset.print),
    'import-prev': () => {
      const prev = prevOf(draft); if (!prev) return;
      const parts = IMPORT_PARTS.filter(x => x[0] !== 'four' || useFour());
      const has = x => x[3].some(k => k === 'rx' ? prev.rx.herbs.length : Array.isArray(prev[k]) ? prev[k].length : prev[k]);
      openModal('<h2>导入 ' + dOnly(prev.date) + ' 的内容</h2><form id="impprevf"><p class="fine" style="margin-bottom:10px">勾选的部分会覆盖本次已填的内容；处方导入后可以点「撤销」恢复。</p><div style="display:flex;flex-direction:column;gap:10px">' +
        parts.map(x => '<label style="display:flex;gap:8px;align-items:center' + (has(x) ? '' : ';color:var(--ink3)') + '"><input type="checkbox" name="' + x[0] + '" id="imp-' + x[0] + '"' + (x[2] && has(x) ? ' checked' : '') + (has(x) ? '' : ' disabled') + '>' + x[1] + (has(x) ? '' : '（上次没有填）') + '</label>').join('') +
        '</div><div class="acts"><button type="button" class="btn" data-act="modal-close">取消</button><button class="btn primary">导入</button></div></form>');
    },
    'consult-cancel': () => {
      const pid = draft.patientId;
      confirmBox('放弃', '<p>本次填写的内容不会保存。</p>', '放弃', () => { db.draft = null; draft = null; save(); closeModal(); go('patient/' + pid); }, true);
    },
    'draft-drop': () => { db.draft = null; save(); route(); },
    'demo-clear': () => confirmBox('清除示例数据', '<p>将删除所有带「示例」标记的患者和病历，你自己录入的数据不受影响。</p>', '清除', () => {
      const dp = db.patients.filter(p => p.demo).map(p => p.id);
      db.visits.filter(v => v.demo || dp.indexOf(v.patientId) >= 0).forEach(v => bury(v.id)); dp.forEach(bury);
      db.patients = db.patients.filter(p => !p.demo); db.visits = db.visits.filter(v => !v.demo && P(v.patientId));
      if (db.draft && !P(db.draft.patientId)) db.draft = null;
      save(); closeModal(); toast('示例数据已清除'); route();
    }),
    wipe: () => db.sync ? toast('已开启同步，请先断开同步再清空', true) : confirmBox('清空全部数据', '<p>将删除<b>所有</b>患者和病历，无法恢复。建议先导出备份。</p>', '全部清空', () => {
      db = { settings: db.settings, myFormulas: db.myFormulas, patients: [], visits: [], draft: null }; save(); closeModal(); toast('已清空'); go('dashboard');
    }, true),
    print: el => printVisit(el.dataset.id, el.dataset.mode),
    export: exportData,
    'do-print': () => window.print(),
    'lab-add': el => {
      const ta = $('#c-labs'), v = el.dataset.v;
      const cur = ta.value.replace(/\s+$/, '');
      ta.value = (cur ? cur + '\n' : '') + v;
      draft.labs = ta.value; queueSave();
      // 光标放到冒号后面，接着打结果
      ta.focus(); ta.setSelectionRange(ta.value.length, ta.value.length);
    },
    'sheet-img': el => sheetImage(el.dataset.id, el.dataset.mode),
    'send-patient': el => sendPatient(el.dataset.id),
    'pt-copy': () => {
      if (!patientMsg) return;
      const done = () => toast('已复制，粘贴到微信发给患者');
      if (navigator.clipboard) navigator.clipboard.writeText(patientMsg).then(done, () => { $('#pt-msg').select(); document.execCommand('copy'); done(); });
      else { $('#pt-msg').select(); document.execCommand('copy'); done(); }
    },
    'pt-share': () => { if (patientMsg) navigator.share({ text: patientMsg }).catch(() => {}); },
    'sheet-share': () => { if (sheetFile) navigator.share({ files: [sheetFile] }).catch(() => {}); },
    'sheet-dl': () => {
      if (!sheetFile) return;
      const a = document.createElement('a');
      a.href = URL.createObjectURL(sheetFile); a.download = sheetFile.name;
      document.body.appendChild(a); a.click(); a.remove();
      setTimeout(() => URL.revokeObjectURL(a.href), 2000);
      toast('图片已保存到下载文件夹');
    },
    'lock-now': lockNow,
    'sync-form': syncForm,
    'sync-now': () => syncNow(true).then(ok => { toast(ok ? '同步完成' : syncMsg.msg || '同步失败', !ok); if (location.hash === '#settings' && modal.hidden) route(); }),
    'sync-off': () => confirmBox('断开同步', '<p>这台设备将不再与 GitHub 仓库同步，并删除保存在本机的访问令牌。</p><p>本机数据和仓库里的数据都会保留，以后可以重新开启。</p>', '断开', () => { delete db.sync; save(); setSync(''); closeModal(); toast('已断开同步'); route(); }, true),
    'pw-form': el => pwForm(el.dataset.mode),
    forgot: () => confirmBox('忘记密码', '<p>密码没有保存在任何地方，无法找回或重置，加密的数据也无法解开。</p><p>如果你有备份文件（未加密的，或记得当时密码的），可以清除本机数据后，到「设置与备份」里从备份恢复。</p><p><b>清除后，这台电脑这个浏览器里的全部病历和照片将永久删除。</b></p>', '清除本机全部数据', () => {
      try { localStorage.removeItem(KEY); } catch (e) { /* 忽略 */ }
      kv.del('db').catch(() => {});
      idb.keys().then(ks => Promise.all(ks.map(k => idb.del(k)))).catch(() => {}).then(() => location.reload());
    }, true),
    'photo-view': el => viewPhoto(el.dataset.id),
    'vw-close': closeViewer,
    'vw-compare': () => { vw.compare = !vw.compare; renderViewer(); },
    'vw-nav': el => { vw.i = (vw.i + Number(el.dataset.d) + vw.list.length) % vw.list.length; renderViewer(); },
    'photo-del': el => { draft.photos = draft.photos.filter(p => p.id !== el.dataset.id); renderPhotos(); queueSave(); },
    'add-herb': el => {
      draft.rx.herbs.push({ name: el.dataset.n, dose: Number(el.dataset.d), unit: 'g', note: el.dataset.note || T.autoNote(el.dataset.n) });
      if (draft.rx.formula && !/加减$/.test(draft.rx.formula)) { draft.rx.formula += '加减'; $('#c-formula').value = draft.rx.formula; }
      renderRx(); queueSave();
    },
    'my-save': () => {
      const n = draft.rx.herbs.filter(h => h.name.trim()).length;
      if (!n) { toast('处方里还没有药', true); return; }
      openModal('<h2>存为常用方</h2><form id="mf" autocomplete="off"><label class="f req"><span>方名</span><input type="text" id="mf-name" name="name" required value="' + esc(draft.rx.formula || '') + '"></label><p class="fine" style="margin-top:8px">保存当前处方的 ' + n + ' 味药和剂量，同名会覆盖。之后在「从方剂库选方」的最上面可以直接选用。</p><div class="acts"><button type="button" class="btn" data-act="modal-close">取消</button><button class="btn primary">保存</button></div></form>');
    },
    'my-del': el => {
      const f = db.myFormulas.find(x => x.id === el.dataset.id);
      confirmBox('删除常用方', '<p>将删除常用方「' + esc(f.name) + '」，已保存的病历不受影响。</p>', '删除', () => { bury(f.id); db.myFormulas = db.myFormulas.filter(x => x.id !== f.id); save(); closeModal(); toast('已删除'); route(); }, true);
    },
    'csv-visits': () => csvVisits(),
    'case-csv': el => csvVisits(caseVisits(el.dataset.mode, el.dataset.k), (CASE_MODES[el.dataset.mode] || {}).label + '_' + (el.dataset.k === NONE ? '未填' : el.dataset.k)),
    'tag-form': el => tagForm(V(el.dataset.id)),
    'hist-form': el => {
      const pt = P(el.dataset.id); if (!pt) return;
      openModal('<h2>' + esc(pt.name) + ' 的病史</h2><form id="histf" data-id="' + pt.id + '" autocomplete="off"><div style="display:flex;flex-direction:column;gap:12px">' +
        histFields(pt).map(h => '<label class="f"><span>' + h.label + '</span><textarea name="' + h.k + '" id="hist-' + h.k + '" rows="' + (h.k === 'history' ? 4 : 2) + '" placeholder="' + h.ph + '">' + esc(pt[h.k] || '') + '</textarea></label>').join('') +
        '</div><p class="fine" style="margin-top:8px">保存在患者档案里，以后每次接诊、打印门诊病历都会带上。没有的留空。</p><div class="acts"><button type="button" class="btn" data-act="modal-close">取消</button><button class="btn primary">保存</button></div></form>', true);
      const t = $('#hist-' + (el.dataset.f || 'history')) || $('#hist-history');
      if (t) { t.focus(); t.setSelectionRange(t.value.length, t.value.length); }
    },
    'case-rename': el => renameForm(el.dataset.mode, el.dataset.k),
    'tag-rename': el => renameForm('tag', el.dataset.k),
    'tag-new': () => openModal('<h2>新建病案夹</h2><form id="tagnewf" autocomplete="off"><label class="f req"><span>名字</span><input type="text" name="n" id="tagnew-n" required maxlength="30" placeholder="如：失眠跟诊、论文病例、疑难病例"></label><p class="fine" style="margin-top:8px">建好后点进去就能从全部病历里勾选要放进来的。</p><div class="acts"><button type="button" class="btn" data-act="modal-close">取消</button><button class="btn primary">新建</button></div></form>'),
    'pick-open': el => pickForm(el.dataset.k),
    'pick-all': el => { modal.querySelectorAll('#pick-list .pick-row:not([hidden]) input').forEach(i => { i.checked = !!el.dataset.v; }); pickCount(); },
    'tag-drop': el => {
      const k = el.dataset.k, n = caseVisits('tag', k).length;
      confirmBox('删除病案夹', '<p>会把「' + esc(k) + '」从 ' + n + ' 份病历上拿掉。病历本身不会删除。</p>', '删除病案夹', () => { renameAll('tag', k, ''); closeModal(); toast('已删除病案夹'); go('cases/tag'); }, true);
    },
    'csv-matrix': csvMatrix,
    'rq-clear': () => { rq.kw = rq.from = rq.to = ''; route(); }
  };

  document.addEventListener('click', e => {
    if (e.target === modal) { closeModal(); return; }
    const el = e.target.closest('[data-act]'); if (!el) return;
    const inner = e.target.closest('button,a,input,select,label');
    if (inner && inner !== el && el.contains(inner) && !inner.dataset.act) return;
    if (inner && inner !== el && inner.dataset.act) { e.stopPropagation(); acts[inner.dataset.act](inner, e); return; }
    acts[el.dataset.act](el, e);
  });
  document.addEventListener('input', e => {
    const t = e.target;
    if (t.dataset.bind && draft) {
      const path = t.dataset.bind.split('.'), obj = path.length > 1 ? draft[path[0]] : draft, k = path[path.length - 1];
      if (t.type === 'checkbox') obj[k] = t.checked;
      else if (k === 'date') { const d = new Date(t.value); if (!isNaN(d)) obj[k] = d.toISOString(); }
      else if (k === 'doses') obj[k] = Number(t.value) || 1;
      else obj[k] = t.value;
      if (k === 'pregnant' || k === 'doses') renderRxMeta();
      queueSave();
    } else if (t.dataset.hf && draft) {
      const row = t.closest('[data-i]'), f = t.dataset.hf;
      if (row.dataset.i === 'new' && (f === 'unit' || f === 'note' || t.value === '')) return;
      const h = row.dataset.i === 'new' ? promoteBlank(row) : draft.rx.herbs[+row.dataset.i];
      if (f === 'dose') { const v = parseFloat(t.value); h.dose = isNaN(v) ? '' : v; } else h[f] = t.value;
      renderRxMeta(); queueSave();
    } else if (t.id === 'pq') $('#plist').innerHTML = patientRows(t.value, !!t.dataset.pick);
    else if (t.id === 'lq') $('#lib').innerHTML = libList(t.dataset.tab, t.value);
    else if (t.id === 'cq') $('#case-grid').innerHTML = caseCards(t.dataset.mode, t.value);
    else if (t.id === 'pick-q') { const q = t.value.trim().toLowerCase(); modal.querySelectorAll('.pick-row').forEach(r => { r.hidden = !!q && r.dataset.s.indexOf(q) < 0; }); }
    else if (t.id.indexOf('rq-') === 0) { rq[t.id.slice(3)] = t.value; $('#rec-body').innerHTML = recBody(); }
    else if (t.dataset.set) { db.settings[t.dataset.set] = t.type === 'checkbox' ? t.checked : t.value; db.settings.u = Date.now(); queueSave(); queueSync(2500); }
    else if (t.id === 'pf-birth' && t.value) $('#pf-age').value = ageOf({ birth: t.value });
    else if (t.id === 'pf-age') $('#pf-birth').value = '';
  });
  document.addEventListener('change', e => {
    const t = e.target;
    if (t.name === 'v' && t.closest('#pick-list')) { pickCount(); return; }
    if (t.id === 'import-file' && t.files[0]) { if (db.sync) toast('已开启同步，请先断开同步再从备份恢复', true); else importData(t.files[0]); t.value = ''; }
    else if (t.id === 'ph-file' && draft) { addPhotos(t.files); t.value = ''; }
    else if (t.id === 'pr-file' && t.files[0]) { readReport(t.files[0], t.dataset.pid); t.value = ''; }
    else if (t.id === 'lab-file' && draft) { addPhotos(t.files, 'lab'); t.value = ''; }
    else if (t.dataset.hf === 'name' && draft) splitHerbName(t);
  });
  document.addEventListener('keydown', e => {
    if (vw) {
      if (e.key === 'Escape') { closeViewer(); return; }
      if ((e.key === 'ArrowLeft' || e.key === 'ArrowRight') && vw.list.length > 1 && !vw.compare) { vw.i = (vw.i + (e.key === 'ArrowLeft' ? -1 : 1) + vw.list.length) % vw.list.length; renderViewer(); return; }
    }
    if (e.key === 'Escape' && !modal.hidden) closeModal();
    if (e.key === 'Enter' && e.target.id === 'rx-quick') { e.preventDefault(); runRx(e.target.value); e.target.value = ''; }
    // 药物表格里按回车：药名 → 剂量 → 下一行药名
    else if (e.key === 'Enter' && draft && (e.target.dataset.hf === 'name' || e.target.dataset.hf === 'dose')) {
      e.preventDefault();
      const t = e.target, row = t.closest('[data-i]');
      if (t.dataset.hf === 'name') {
        if (row.dataset.i === 'new') return;   // 空白行还没打字
        splitHerbName(t);
        const dose = row.querySelector('[data-hf=dose]');
        if (dose.value === '') dose.focus(); else { const next = row.nextElementSibling; if (next) next.querySelector('[data-hf=name]').focus(); }
      }
      else { const next = row.nextElementSibling || $('#rx-body .rx-row.blank'); if (next) next.querySelector('[data-hf=name]').focus(); }
    }
  });
  document.addEventListener('paste', e => {
    if (!draft || !modal.hidden || !e.clipboardData) return;
    const imgs = Array.from(e.clipboardData.files || []).filter(f => /^image\//.test(f.type));
    if (imgs.length) { e.preventDefault(); addPhotos(imgs, document.activeElement && document.activeElement.id === 'c-labs' ? 'lab' : ''); }
  });
  document.addEventListener('submit', e => {
    if (e.target.id === 'pf') { e.preventDefault(); savePatient(e.target); }
    else if (e.target.id === 'mf') { e.preventDefault(); saveMy(e.target); }
    else if (e.target.id === 'lockf') { e.preventDefault(); unlock(String(new FormData(e.target).get('pw'))); }
    else if (e.target.id === 'pwf') { e.preventDefault(); doPw(e.target); }
    else if (e.target.id === 'impf') { e.preventDefault(); decryptBackup(e.target); }
    else if (e.target.id === 'impprevf') {
      e.preventDefault();
      const f = new FormData(e.target), prev = prevOf(draft); let n = 0;
      if (!prev) return;
      IMPORT_PARTS.forEach(x => { if (!f.get(x[0])) return; if (x[0] === 'rx') snapRx(); x[3].forEach(k => { draft[k] = clone(prev[k] == null ? '' : prev[k]); }); n++; });
      closeModal();
      if (!n) return;
      db.draft = draft; save(); route();   // 重新画接诊页，导入的内容全部显示出来
      toast('已导入 ' + n + ' 项，请按本次情况修改');
    }
    else if (e.target.id === 'tagf') { e.preventDefault(); saveTags(e.target); }
    else if (e.target.id === 'histf') {
      e.preventDefault();
      const pt = P(e.target.dataset.id); if (!pt) return;
      const f = new FormData(e.target); let changed = false;
      HIST.forEach(h => {
        if (!f.has(h.k)) return;
        const val = String(f.get(h.k)).trim();
        if (val !== (pt[h.k] || '')) { if (val) pt[h.k] = val; else delete pt[h.k]; changed = true; }
      });
      if (changed) { touch(pt); save(); toast('病史已保存'); }
      closeModal(); route();
    }
    else if (e.target.id === 'pickf') { e.preventDefault(); savePick(e.target); }
    else if (e.target.id === 'tagnewf') {
      e.preventDefault();
      const n = cleanName(new FormData(e.target).get('n'));
      if (!n) { toast('请填写名字', true); return; }
      if (allTags().indexOf(n) >= 0) { toast('已经有叫「' + n + '」的病案夹了', true); return; }
      setFolders((db.settings.folders || []).concat([n])); save(); closeModal(); go(caseHref('tag', n)); toast('已新建病案夹「' + n + '」');
    }
    else if (e.target.id === 'renf') {
      e.preventDefault();
      const mode = e.target.dataset.mode, from = e.target.dataset.k, to = String(new FormData(e.target).get('to')).trim().replace(/[\/／]/g, '-');
      if (!to) { toast('请填写新名字', true); return; }
      if (to === from) { closeModal(); return; }
      const n = renameAll(mode, from, to);
      closeModal(); toast('已改 ' + n + ' 份病历'); go(caseHref(mode, to));
    }
    else if (e.target.id === 'rxtf') {
      e.preventDefault(); snapRx();
      draft.rx.herbs = textToHerbs(String(new FormData(e.target).get('t')));
      closeModal(); renderRx(); queueSave(); toast('处方已更新，共 ' + draft.rx.herbs.length + ' 味');
    }
    else if (e.target.id === 'syncf') { e.preventDefault(); connectSync(e.target); }
    else if (e.target.id === 'syncpwf') { e.preventDefault(); adoptSyncPw(e.target); }
  });
  window.addEventListener('hashchange', route);
  window.addEventListener('beforeunload', () => { clearTimeout(saveTimer); save(); });
  // 加密保存是异步的，页面切到后台时先存一次，避免关闭瞬间来不及写入
  document.addEventListener('visibilitychange', () => { if (document.hidden) { clearTimeout(saveTimer); save(); } else queueSync(1000); });
  setInterval(() => { if (!document.hidden) syncNow(false); }, 180000);
  window.addEventListener('online', () => queueSync(1000));

  $('#herb-list').innerHTML = T.ALL_HERBS.map(h => '<option value="' + h + '">').join('');
  $('#disease-list').innerHTML = T.DISEASES.map(h => '<option value="' + h + '">').join('');

  // 自检：证型引用的症状、方剂必须都在库里
  function selfCheck() {
    const vocab = new Set(T.SYMPTOM_GROUPS.flatMap(g => g.items)), fx = new Set(T.FORMULAS.map(f => f.name)), bad = [];
    T.SYNDROMES.forEach(s => {
      s.main.concat(s.minor).forEach(x => { if (!vocab.has(x)) bad.push(s.name + ' 症状:' + x); });
      s.tongue.forEach(x => { if (T.TONGUE_BODY.indexOf(x) < 0) bad.push(s.name + ' 舌:' + x); });
      s.coat.forEach(x => { if (T.TONGUE_COAT.indexOf(x) < 0) bad.push(s.name + ' 苔:' + x); });
      s.pulse.forEach(x => { if (T.PULSES.indexOf(x) < 0) bad.push(s.name + ' 脉:' + x); });
      s.formulas.forEach(x => { if (!fx.has(x)) bad.push(s.name + ' 方:' + x); });
    });
    return bad;
  }
  window.TCMApp = { diagnose: diagnose, checkRx: checkRx, selfCheck: selfCheck, db: () => db, encrypted: () => !!cryptoKey };

  boot();
  // 放到网上（https）后启用离线支持；本地双击或 localhost 预览时不启用
  if (location.protocol === 'https:' && 'serviceWorker' in navigator) navigator.serviceWorker.register('sw.js').catch(() => {});
})();
