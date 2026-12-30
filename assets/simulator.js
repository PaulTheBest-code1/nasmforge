/* Simulatorul NASMForge: motorul (NasmSimulator), verificarea codului și interfața (Simulator).
   Registrele sunt BigInt pe 64 de biți, iar memoria este pe octeți, little-endian. */
(() => {
    const MASK = w => (1n << BigInt(w)) - 1n;
    const signed = (v, w = 64) => BigInt.asIntN(w, v);
    const hex = v => '0x' + v.toString(16).toUpperCase();
    const REGS = ['RAX', 'RBX', 'RCX', 'RDX', 'RSI', 'RDI', 'RBP', 'RSP', 'R8', 'R9', 'R10', 'R11', 'R12', 'R13', 'R14', 'R15'];
    const NAMES = {};
    REGS.forEach((r, i) => {
        NAMES[r] = [r, 64, 0];
        if (i > 7) { NAMES[r + 'D'] = [r, 32, 0]; NAMES[r + 'W'] = [r, 16, 0]; NAMES[r + 'B'] = [r, 8, 0]; return; }
        const s = r.slice(1);
        NAMES['E' + s] = [r, 32, 0]; NAMES[s] = [r, 16, 0];
        if (i < 4) { NAMES[s[0] + 'L'] = [r, 8, 0]; NAMES[s[0] + 'H'] = [r, 8, 8]; } else NAMES[s + 'L'] = [r, 8, 0];
    });
    const SIZE = { byte: 8, word: 16, dword: 32, qword: 64 };
    const DATA = { db: 1, dw: 2, dd: 4, dq: 8 }, RES = { resb: 1, resw: 2, resd: 4, resq: 8 };
    const STACK_TOP = 0x8000, CODE = 0x401000, LIMIT = 0x100000;

    // Condițiile de salt: ce citesc din RFLAGS și ce înseamnă.
    const CC = {
        e: [f => f.ZF, 'egal'], ne: [f => !f.ZF, 'diferit'],
        g: [f => !f.ZF && f.SF === f.OF, 'mai mare, cu semn'], ge: [f => f.SF === f.OF, 'mai mare sau egal, cu semn'],
        l: [f => f.SF !== f.OF, 'mai mic, cu semn'], le: [f => f.ZF || f.SF !== f.OF, 'mai mic sau egal, cu semn'],
        a: [f => !f.CF && !f.ZF, 'mai mare, fără semn'], ae: [f => !f.CF, 'mai mare sau egal, fără semn'],
        b: [f => f.CF, 'mai mic, fără semn'], be: [f => f.CF || f.ZF, 'mai mic sau egal, fără semn'],
        s: [f => f.SF, 'rezultat negativ'], ns: [f => !f.SF, 'rezultat pozitiv sau zero'], o: [f => f.OF, 'depășire cu semn'], no: [f => !f.OF, 'fără depășire cu semn']
    };
    const ALIAS = { z: 'e', nz: 'ne', nle: 'g', nl: 'ge', nge: 'l', ng: 'le', nbe: 'a', nb: 'ae', nc: 'ae', nae: 'b', c: 'b', na: 'be' };
    const cond = c => CC[c] || CC[ALIAS[c]];

    const stripComment = s => { let q = ''; for (let i = 0; i < s.length; i++) { const c = s[i]; if (q) { if (c === q) q = ''; } else if (c === '"' || c === "'" || c === '`') q = c; else if (c === ';') return s.slice(0, i); } return s; };
    const splitArgs = s => { const out = []; let q = '', cur = ''; for (const c of s) { if (q) { if (c === q) q = ''; cur += c; } else if (c === ',') { out.push(cur.trim()); cur = ''; } else { if (c === '"' || c === "'" || c === '`') q = c; cur += c; } } if (cur.trim()) out.push(cur.trim()); return out; };
    const isString = s => /^(["'`]).*\1$/.test(s);

    class NasmSimulator {
        constructor() { this.reset(); }

        reset() {
            this.regs = Object.fromEntries(REGS.map(r => [r, 0n]));
            this.regs.RSP = this.regs.RBP = BigInt(STACK_TOP);
            this.flags = { ZF: 0, SF: 0, CF: 0, OF: 0 };
            this.bytes = new Map();
            this.cells = new Map();      // adresă -> mărime în octeți, pentru afișare
            this.names = new Map();      // adresă -> eticheta datelor
            this.symbols = {};           // etichete de date și constante equ
            this.labels = {};            // etichete de cod -> indexul instrucțiunii
            this.instructions = [];
            this.pc = 0; this.stepCount = 0; this.halted = false; this.fault = false;
            this.output = ''; this.history = [];
            this.lastLine = 0; this.lastExplanation = '';
            this.changed = { regs: {}, flags: [], mem: [] };
        }

        parse(code) {
            this.reset();
            let here = 0x100;
            code.split('\n').forEach((raw, i) => {
                let t = stripComment(raw).trim();
                if (!t || /^(section|segment|global|extern|default|bits)\b/i.test(t)) return;
                const lab = t.match(/^([A-Za-z_.$][\w.$]*)\s*:\s*/);
                let name = null;
                if (lab) { name = lab[1]; t = t.slice(lab[0].length); if (!t) { this.labels[name] = this.instructions.length; return; } }
                const d = t.match(/^(?:([A-Za-z_.$][\w.$]*)\s+)?(d[bwdq]|res[bwdq]|equ)\s+(.+)$/i);
                if (d) {
                    name = name || d[1]; const kind = d[2].toLowerCase();
                    if (kind === 'equ') { this.symbols[name] = this.evalExpr(d[3], here); return; }
                    if (name) { this.symbols[name] = BigInt(here); this.names.set(here, name); }
                    if (RES[kind]) { const n = Number(this.evalExpr(d[3], here)) * RES[kind]; for (let k = 0; k < n; k++) this.bytes.set(here + k, 0); here += n; return; }
                    const n = DATA[kind];
                    for (const v of splitArgs(d[3])) {
                        if (isString(v) && (v.length > 3 || kind === 'db')) { for (const b of new TextEncoder().encode(v.slice(1, -1))) { this.write(here, 8 * n, BigInt(b)); here += n; } }
                        else { this.write(here, 8 * n, this.evalExpr(v, here)); here += n; }
                    }
                    return;
                }
                if (name) this.labels[name] = this.instructions.length;
                this.instructions.push({ text: t.replace(/\s+/g, ' '), lineNum: i + 1 });
            });
            if (this.labels._start !== undefined) this.pc = this.labels._start;
            this.changed = { regs: {}, flags: [], mem: [] };
        }

        /* --- expresii, operanzi, memorie --- */
        atom(s, here) {
            s = s.trim();
            if (s === '$') return BigInt(here || 0);
            if (isString(s)) { let v = 0n; [...new TextEncoder().encode(s.slice(1, -1))].forEach((b, i) => { v |= BigInt(b) << BigInt(8 * i); }); return v; }
            if (/^0x[0-9a-f_]+$/i.test(s) || /^0b[01_]+$/i.test(s)) return BigInt(s.replace(/_/g, ''));
            if (/^[0-9][0-9a-f]*h$/i.test(s)) return BigInt('0x' + s.slice(0, -1));
            if (/^\d+$/.test(s)) return BigInt(s);
            const r = NAMES[s.toUpperCase()];
            if (r) return this.regs[r[0]];
            if (Object.hasOwn(this.symbols, s)) return this.symbols[s];
            if (Object.hasOwn(this.labels, s)) return BigInt(CODE + this.labels[s]);
            throw new Error(`Nu știu ce este „${s}”.`);
        }
        evalExpr(e, here) {
            const tok = e.match(/"[^"]*"|'[^']*'|`[^`]*`|[+\-*]|[^+\-*\s]+/g) || [];
            let sum = 0n, sign = 1n, prod = null, mul = false;
            const flush = () => { if (prod !== null) sum += sign * prod; prod = null; };
            for (const t of tok) {
                if (t === '*') { mul = true; continue; }
                if (t === '+' || t === '-') { const had = prod !== null; flush(); if (had) sign = 1n; if (t === '-') sign = -sign; continue; }
                if (/^(rel|abs)$/i.test(t)) continue;
                const v = this.atom(t, here);
                prod = mul ? prod * v : v; mul = false;
            }
            flush();
            return sum;
        }
        operand(s) {
            const m = s.match(/^(byte|word|dword|qword)\b\s*(?:ptr\s+)?(.*)$/i);
            const size = m ? SIZE[m[1].toLowerCase()] : 0, body = (m ? m[2] : s).trim();
            if (body[0] === '[') { const ea = BigInt.asUintN(64, this.evalExpr(body.slice(1, -1))); return { kind: 'mem', w: size, ea, addr: Number(ea), text: body }; }
            const r = NAMES[body.toUpperCase()];
            if (r) return { kind: 'reg', reg: r[0], w: r[1], sh: r[2], text: body.toUpperCase() };
            return { kind: 'imm', w: size, v: this.evalExpr(body), text: body };
        }
        check(addr) { if (addr >= LIMIT) throw new Error(`Eroare de segmentare (SIGSEGV): adresa ${hex(BigInt(addr))} nu aparține programului.`); }
        read(addr, w) { this.check(addr); let v = 0n; for (let i = 0; i < w / 8; i++) v |= BigInt(this.bytes.get(addr + i) || 0) << BigInt(8 * i); return v; }
        write(addr, w, v) {
            this.check(addr); v = BigInt.asUintN(w, v);
            for (let i = 0; i < w / 8; i++) { this.bytes.set(addr + i, Number((v >> BigInt(8 * i)) & 255n)); }
            for (const [a, n] of this.cells) if (a < addr + w / 8 && addr < a + n && !(a <= addr && a + n >= addr + w / 8)) this.cells.delete(a);
            if (![...this.cells].some(([a, n]) => a <= addr && a + n >= addr + w / 8)) this.cells.set(addr, w / 8);
            this.changed.mem.push(addr);
        }
        get(o, w = o.w || 64) {
            if (o.kind === 'imm') return BigInt.asUintN(w, o.v);
            if (o.kind === 'mem') return this.read(o.addr, w);
            return (this.regs[o.reg] >> BigInt(o.sh)) & MASK(o.w);
        }
        set(o, v, w = o.w || 64) {
            if (o.kind === 'mem') return this.write(o.addr, w, v);
            v = BigInt.asUintN(o.w, v);
            const old = this.regs[o.reg];
            // O scriere pe 32 de biți pune zero în jumătatea de sus; pe 16 și 8 biți restul rămâne.
            this.regs[o.reg] = o.w >= 32 ? v : (old & ~(MASK(o.w) << BigInt(o.sh)) & MASK(64)) | (v << BigInt(o.sh));
        }
        setZS(r, w) { r = BigInt.asUintN(w, r); this.flags.ZF = r === 0n ? 1 : 0; this.flags.SF = Number(r >> BigInt(w - 1)); return r; }
        addFlags(a, b, w) { const r = this.setZS(a + b, w); this.flags.CF = a + b > MASK(w) ? 1 : 0; this.flags.OF = signed(a, w) + signed(b, w) === signed(r, w) ? 0 : 1; return r; }
        subFlags(a, b, w) { const r = this.setZS(a - b, w); this.flags.CF = a < b ? 1 : 0; this.flags.OF = signed(a, w) - signed(b, w) === signed(r, w) ? 0 : 1; return r; }
        push(v) { this.regs.RSP = BigInt.asUintN(64, this.regs.RSP - 8n); this.write(Number(this.regs.RSP), 64, v); }
        pop() { const v = this.read(Number(this.regs.RSP), 64); this.regs.RSP += 8n; return v; }

        snapshot() { return { regs: { ...this.regs }, flags: { ...this.flags }, bytes: new Map(this.bytes), cells: new Map(this.cells), pc: this.pc, halted: this.halted, fault: this.fault, output: this.output, lastLine: this.lastLine, lastExplanation: this.lastExplanation, changed: this.changed, stepCount: this.stepCount }; }
        back() { const s = this.history.pop(); if (!s) return false; Object.assign(this, s); return true; }

        step(record = true) {
            if (this.halted) return false;
            if (this.pc >= this.instructions.length) { this.halted = true; return false; }
            if (this.stepCount >= 5000) { this.halted = this.fault = true; this.lastExplanation = 'Oprit după 5000 de pași. Probabil bucla nu se termină niciodată: verifică condiția de ieșire.'; return false; }
            const before = this.snapshot();
            if (record) this.history.push(before);
            this.changed = { regs: {}, flags: [], mem: [] };
            const ins = this.instructions[this.pc];
            this.lastLine = ins.lineNum; this.stepCount++;
            try { this.lastExplanation = this.exec(ins.text); }
            catch (e) { this.halted = this.fault = true; this.lastExplanation = e.message; }
            for (const r of REGS) if (this.regs[r] !== before.regs[r]) this.changed.regs[r] = before.regs[r];
            for (const f in this.flags) if (this.flags[f] !== before.flags[f]) this.changed.flags.push(f);
            if (this.pc >= this.instructions.length) this.halted = true;
            return !this.halted;
        }
        runAll(code) { if (code !== undefined) this.parse(code); while (this.step(false)); }

        exec(text) {
            const m = text.match(/^(\S+)\s*(.*)$/), op = m[1].toLowerCase(), raw = splitArgs(m[2]);
            const F = this.flags, n = (v, w = 64) => signed(BigInt.asUintN(w, v), w).toString();
            let next = this.pc + 1;
            const jump = l => { if (!Object.hasOwn(this.labels, l)) throw new Error(`Eticheta „${l}” nu există.`); next = this.labels[l]; };
            const finish = msg => { this.pc = next; return msg; };
            if (op === 'nop') return finish('Nu face nimic. Trece la instrucțiunea următoare.');
            if (op === 'jmp') { jump(raw[0]); return finish(`Sare direct la ${raw[0]}.`); }
            if (op[0] === 'j' && cond(op.slice(1))) {
                const [test, name] = cond(op.slice(1)), yes = test(F);
                if (yes) jump(raw[0]);
                return finish(`Condiția „${name}” este ${yes ? `adevărată, așa că sare la ${raw[0]}` : 'falsă, așa că merge mai departe fără salt'}.`);
            }
            if (op === 'call') { this.push(BigInt(CODE + next)); jump(raw[0]); return finish(`Pune adresa de întoarcere pe stivă, apoi sare la ${raw[0]}.`); }
            if (op === 'ret') {
                if (this.regs.RSP >= BigInt(STACK_TOP)) { this.halted = true; return 'Funcția s-a terminat. Nu a fost apelată cu call, așa că programul se oprește aici.'; }
                const to = Number(this.pop()) - CODE;
                if (to < 0 || to > this.instructions.length) throw new Error('Eroare de segmentare (SIGSEGV): ret a scos de pe stivă o valoare care nu este o adresă de întoarcere. Verifică dacă fiecare push are un pop.');
                next = to; return finish('Scoate adresa de întoarcere de pe stivă și revine după call.');
            }
            if (op === 'leave') { this.regs.RSP = this.regs.RBP; this.regs.RBP = this.pop(); return finish('Reface RSP din RBP, apoi scoate vechiul RBP de pe stivă.'); }
            if (op === 'cqo') { this.regs.RDX = signed(this.regs.RAX) < 0n ? MASK(64) : 0n; return finish(`Copiază bitul de semn al lui RAX în tot RDX. RAX este ${signed(this.regs.RAX) < 0n ? 'negativ, deci RDX devine -1' : 'pozitiv sau zero, deci RDX devine 0'}.`); }
            if (op === 'cdq') { this.regs.RDX = signed(this.regs.RAX & MASK(32), 32) < 0n ? MASK(32) : 0n; return finish('Copiază bitul de semn al lui EAX în tot EDX.'); }
            if (op === 'syscall') {
                const R = this.regs, nr = R.RAX;
                if (nr === 60n) { this.halted = true; return `Apelul de sistem exit. Programul se termină cu codul ${n(R.RDI, 32)}.`; }
                if (nr === 1n) {
                    const len = Number(R.RDX), at = Number(R.RSI);
                    if (len > 4096) throw new Error(`write ar trebui să afișeze ${R.RDX} octeți. Verifică lungimea din RDX.`);
                    this.check(at + len);
                    const b = []; for (let i = 0; i < len; i++) b.push(this.bytes.get(at + i) || 0);
                    this.output += new TextDecoder().decode(new Uint8Array(b));
                    R.RAX = BigInt(len); R.RCX = BigInt(CODE + next); R.R11 = 0x202n;
                    return finish(`Apelul de sistem write. Afișează ${len} octeți de la adresa ${hex(BigInt(at))}. RAX primește numărul de octeți scriși.`);
                }
                throw new Error(`Simulatorul cunoaște apelurile write (1) și exit (60), nu și ${nr}.`);
            }
            const o = raw.map(a => this.operand(a)), [d, s] = o, D = raw[0], S = raw[1];
            const w = d.w || (s && s.kind === 'reg' && s.w) || 64;
            switch (op) {
                case 'mov': { const v = s.kind === 'imm' ? BigInt.asUintN(w, s.v) : this.get(s, w); this.set(d, v, w);
                    return finish(`Copiază ${s.kind === 'imm' ? S : n(v, w)} în ${D}.` + (d.kind === 'reg' && d.w === 32 ? ` Scrierea pe 32 de biți pune zero în jumătatea de sus a lui ${d.reg}.` : '')); }
                case 'movzx': case 'movsx': case 'movsxd': { const sw = s.w || 8, v = this.get(s, sw), z = op === 'movzx'; this.set(d, z ? v : signed(v, sw), w);
                    return finish(z ? `Citește ${sw} biți și completează cu zerouri. ${D} devine ${v}.` : `Citește ${sw} biți și copiază bitul de semn în restul registrului. ${D} devine ${n(signed(v, sw))}.`); }
                case 'lea': { const v = s.ea; this.set(d, v, w); return finish(`Calculează adresa ${S} = ${v} (${hex(v)}) și o pune în ${D}. Nu citește memoria.`); }
                case 'xchg': { const a = this.get(d, w), b = this.get(s, w); this.set(d, b, w); this.set(s, a, w); return finish(`Schimbă între ele ${D} și ${S}.`); }
                case 'push': { const v = this.get(d, 64); this.push(v); return finish(`Scade RSP cu 8, apoi pune ${n(v)} în vârful stivei.`); }
                case 'pop': { const v = this.pop(); this.set(d, v, 64); return finish(`Scoate ${n(v)} din vârful stivei în ${D}, apoi crește RSP cu 8.`); }
                case 'add': { const a = this.get(d, w), b = this.get(s, w), r = this.addFlags(a, b, w); this.set(d, r, w); return finish(`${D} = ${n(a, w)} + ${n(b, w)} = ${n(r, w)}.`); }
                case 'sub': { const a = this.get(d, w), b = this.get(s, w), r = this.subFlags(a, b, w); this.set(d, r, w); return finish(`${D} = ${n(a, w)} - ${n(b, w)} = ${n(r, w)}.`); }
                case 'cmp': { const a = this.get(d, w), b = this.get(s, w); this.subFlags(a, b, w); return finish(`Compară ${n(a, w)} cu ${n(b, w)}: face scăderea doar ca să seteze indicatorii. ${D} nu se schimbă.`); }
                case 'neg': { const a = this.get(d, w), r = this.subFlags(0n, a, w); this.set(d, r, w); return finish(`Schimbă semnul: ${D} devine ${n(r, w)}.`); }
                case 'inc': case 'dec': { const c = F.CF, a = this.get(d, w), r = op === 'inc' ? this.addFlags(a, 1n, w) : this.subFlags(a, 1n, w); F.CF = c; this.set(d, r, w); return finish(`${op === 'inc' ? 'Adună' : 'Scade'} 1: ${D} devine ${n(r, w)}. CF nu se schimbă.`); }
                case 'not': { const r = ~this.get(d, w); this.set(d, r, w); return finish(`Inversează toți biții lui ${D}.`); }
                case 'and': case 'or': case 'xor': case 'test': {
                    const a = this.get(d, w), b = this.get(s, w), r = op === 'or' ? a | b : op === 'xor' ? a ^ b : a & b;
                    this.setZS(r, w); F.CF = F.OF = 0;
                    if (op === 'test') return finish(`Face ȘI pe biți între ${D} și ${S} doar ca să seteze indicatorii. ${r === 0n ? 'Rezultatul este zero.' : 'Rezultatul nu este zero.'}`);
                    this.set(d, r, w);
                    if (op === 'xor' && D.toUpperCase() === S.toUpperCase()) return finish(`Un registru XOR cu el însuși dă zero. ${d.reg || D} devine 0.`);
                    return finish(`${{ and: 'ȘI', or: 'SAU', xor: 'SAU exclusiv' }[op]} pe biți: ${D} devine ${n(r, w)}.`);
                }
                case 'imul': {
                    if (o.length === 1) { const p = signed(this.get(NAMES.RAX && { kind: 'reg', reg: 'RAX', w, sh: 0 }, w), w) * signed(this.get(d, w), w); this.wide(p, w); F.CF = F.OF = p === signed(BigInt.asUintN(w, p), w) ? 0 : 1; return finish('Înmulțește cu semn. Rezultatul ocupă RDX (sus) și RAX (jos).'); }
                    const a = signed(this.get(o.length === 3 ? s : d, w), w), b = signed(this.get(o.length === 3 ? o[2] : s, w), w), p = a * b;
                    this.set(d, p, w); F.CF = F.OF = p === signed(BigInt.asUintN(w, p), w) ? 0 : 1;
                    return finish(`${D} = ${a} × ${b} = ${n(p, w)}.` + (F.OF ? ' Rezultatul nu a încăput, deci CF și OF devin 1.' : ''));
                }
                case 'mul': { const p = this.get({ kind: 'reg', reg: 'RAX', w, sh: 0 }) * this.get(d, w); this.wide(p, w); F.CF = F.OF = p > MASK(w) ? 1 : 0; return finish('Înmulțește fără semn. Rezultatul ocupă RDX (sus) și RAX (jos).'); }
                case 'div': case 'idiv': {
                    if (w < 32) throw new Error(`Simulatorul face ${op} doar pe 32 și 64 de biți.`);
                    const sg = op === 'idiv', A = { kind: 'reg', reg: 'RAX', w, sh: 0 }, X = { kind: 'reg', reg: 'RDX', w, sh: 0 };
                    let by = this.get(d, w), num = (this.get(X) << BigInt(w)) | this.get(A);
                    if (sg) { by = signed(by, w); num = signed(num, 2 * w); }
                    if (by === 0n) throw new Error('Eroare la împărțire (SIGFPE): împărțitorul este zero.');
                    const q = num / by, r = num % by;
                    if (sg ? q !== signed(BigInt.asUintN(w, q), w) : q > MASK(w)) throw new Error(`Eroare la împărțire (SIGFPE): câtul nu încape în RAX. ${sg ? 'Ai uitat cqo înainte de idiv?' : 'Ai uitat să pui RDX pe zero înainte de div?'}`);
                    this.set(A, q); this.set(X, r);
                    return finish(`${num} împărțit la ${by}: câtul ${q} merge în RAX, restul ${r} în RDX.`);
                }
                case 'shl': case 'sal': case 'shr': case 'sar': {
                    const k = this.get(s, 8) & (w === 64 ? 63n : 31n), a = this.get(d, w); if (!k) return finish('Deplasare cu 0 biți: nu se schimbă nimic.');
                    const left = op === 'shl' || op === 'sal', r = left ? a << k : op === 'shr' ? a >> k : signed(a, w) >> k;
                    F.CF = Number(left ? (a << k >> BigInt(w)) & 1n : ((op === 'shr' ? a : signed(a, w)) >> (k - 1n)) & 1n);
                    const z = this.setZS(r, w); if (k === 1n) F.OF = left ? F.SF ^ F.CF : op === 'shr' ? Number(a >> BigInt(w - 1)) : 0;
                    this.set(d, z, w);
                    return finish(`Mută biții cu ${k} ${left ? 'la stânga' : 'la dreapta'}, ${op === 'sar' ? 'păstrând semnul' : 'completând cu zero'}. ${D} devine ${op === 'shr' ? z : n(z, w)}.`);
                }
            }
            if (op.startsWith('set') && cond(op.slice(3))) { const [t, name] = cond(op.slice(3)), y = t(F) ? 1n : 0n; this.set(d, y, 8); return finish(`Condiția „${name}” este ${y ? 'adevărată' : 'falsă'}, deci ${D} devine ${y}.`); }
            if (op.startsWith('cmov') && cond(op.slice(4))) { const [t, name] = cond(op.slice(4)), y = t(F); this.set(d, y ? this.get(s, w) : this.get(d, w), w); return finish(`Condiția „${name}” este ${y ? `adevărată, deci copiază ${S} în ${D}` : `falsă, deci ${D} rămâne la fel`}.`); }
            throw new Error(`Simulatorul nu cunoaște instrucțiunea „${op}”.`);
        }
        wide(p, w) { this.set({ kind: 'reg', reg: 'RAX', w, sh: 0 }, p); this.set({ kind: 'reg', reg: 'RDX', w, sh: 0 }, p >> BigInt(w)); }
    }

    /* --- verificarea codului înainte de rulare --- */
    const ZERO = 'cqo cdq syscall nop ret leave'.split(' '), ONE = 'inc dec neg not idiv div mul push pop jmp call'.split(' '), TWO = 'mov movzx movsx movsxd lea add sub xor and or shl sal shr sar cmp test xchg'.split(' ');
    const arity = op => ZERO.includes(op) ? [0, 0] : ONE.includes(op) || (op[0] === 'j' && cond(op.slice(1))) || (op.startsWith('set') && cond(op.slice(3))) ? [1, 1] : TWO.includes(op) || (op.startsWith('cmov') && cond(op.slice(4))) ? [2, 2] : op === 'imul' ? [1, 3] : null;
    function validateNasmForSimulator(source) {
        const lines = source.split('\n').map(l => stripComment(l).trim()), errors = [], code = new Set(), syms = new Set();
        lines.forEach(t => { const m = t.match(/^([A-Za-z_.$][\w.$]*)\s*:/); if (m) code.add(m[1]); const d = t.match(/^([A-Za-z_.$][\w.$]*)\s*:?\s+(d[bwdq]|res[bwdq]|equ)\s/i); if (d) syms.add(d[1]); });
        const known = s => /^(\$|\d\w*|"[^"]*"|'[^']*'|`[^`]*`|rel|abs)$/i.test(s) || NAMES[s.toUpperCase()] || code.has(s) || syms.has(s);
        lines.forEach((t, i) => {
            const fail = message => errors.push({ line: i + 1, message });
            t = t.replace(/^[A-Za-z_.$][\w.$]*\s*:\s*/, '');
            if (!t || /^(section|segment|global|extern|default|bits)\b/i.test(t) || /^(?:[\w.$]+\s+)?(d[bwdq]|res[bwdq]|equ)\s/i.test(t)) return;
            const m = t.match(/^([A-Za-z]\w*)\s*(.*)$/);
            if (!m) return fail('Nu recunosc instrucțiunea. Verifică numele și sintaxa NASM.');
            const op = m[1].toLowerCase(), args = splitArgs(m[2]), ar = arity(op);
            if (!ar) return fail(/^(mov[ua]p|add[ps][sd]|mul[ps][sd]|sub[ps][sd]|div[ps][sd]|int|hlt)/.test(op) ? `${op} este o instrucțiune reală, dar simulatorul nu o cunoaște încă.` : `Instrucțiunea „${op}” nu există sau nu este cunoscută de simulator.`);
            if (args.length < ar[0] || args.length > ar[1]) return fail(`${op} are nevoie de ${ar[0] === 0 ? 'niciun operand' : ar[0] === 1 ? 'un operand' : 'doi operanzi, separați prin virgulă'}, dar ai scris ${args.length}.`);
            if ((t.match(/\[/g) || []).length !== (t.match(/\]/g) || []).length) return fail('O paranteză [ sau ] lipsește.');
            if ((op[0] === 'j' || op === 'call') && !code.has(args[0])) return fail(`Eticheta „${args[0]}” nu există. Adaug-o pe un rând separat: ${args[0]}:`);
            if (op[0] === 'j' || op === 'call') return;
            const mem = args.map(a => a.includes('['));
            if (args.length === 2 && mem[0] && mem[1]) return fail('Cei doi operanzi nu pot fi amândoi în memorie. Treci valoarea printr-un registru.');
            if (op === 'lea' && !mem[1]) return fail('lea are nevoie de o adresă între paranteze drepte, de exemplu [rbx + 8].');
            if (!NAMES[(args[0] || '').toUpperCase()] && !mem[0] && args.length && !['push', 'cmp', 'test'].includes(op)) return fail(`Primul operand este destinația și trebuie să fie registru sau memorie, nu „${args[0]}”.`);
            if (args.length && mem[0] && !/^(byte|word|dword|qword)\b/i.test(args[0]) && !(args[1] && NAMES[args[1].toUpperCase()]) && !['push', 'pop'].includes(op) && !op.startsWith('set')) return fail('Nu se știe câți octeți să folosească. Scrie mărimea: byte, word, dword sau qword înainte de [ ].');
            if (args.length === 2 && NAMES[args[0].toUpperCase()] && NAMES[args[1].toUpperCase()] && !/^(movzx|movsxd?|sh[lr]|sa[lr])$/.test(op) && NAMES[args[0].toUpperCase()][1] !== NAMES[args[1].toUpperCase()][1]) return fail(`${args[0]} și ${args[1]} au mărimi diferite.`);
            for (const a of args) for (const s of a.replace(/^(byte|word|dword|qword)\b/i, '').match(/"[^"]*"|'[^']*'|`[^`]*`|[^\s+\-*[\]]+/g) || []) if (!known(s)) return fail(`Nu știu ce este „${s}”. Nu este registru, număr sau etichetă definită.`);
        });
        return errors;
    }

    /* --- exemple --- */
    const PRESETS = {
        zero: ['Capcana pe 32 de biți', '; Ce rămâne în RAX după fiecare scriere?\nmov rax, 0xFFFFFFFF12345678\nmov ax, 5\nmov al, 0xFF\nmov eax, 1          ; jumătatea de sus devine zero'],
        arith: ['Împărțire cu semn', '; 47 / 5 = 9, rest 2\nmov rax, 47\nmov rbx, 5\ncqo                 ; pregătește RDX\nidiv rbx\nsub rax, 9          ; rezultatul 0 aprinde ZF'],
        loop: ['Buclă: suma 1..5', '; Suma numerelor de la 1 la 5\n    xor rax, rax\n    mov rcx, 1\n.loop:\n    cmp rcx, 5\n    jg .gata\n    add rax, rcx\n    inc rcx\n    jmp .loop\n.gata:'],
        stack: ['Stivă: push și pop', '; Interschimbă RAX și RBX cu ajutorul stivei\nmov rax, 100\nmov rbx, 200\npush rax\npush rbx\npop rax\npop rbx'],
        lea: ['MOV sau LEA', '; lea calculează adresa, mov citește valoarea\nmov qword [0x208], 99\nmov rbx, 0x200\nlea rax, [rbx + 8]\nmov rdx, [rbx + 8]\nlea rcx, [rdx + rdx*4]   ; 99 * 5'],
        call: ['Funcție: calc(2, 3, 4)', '; calc(a, b, c) = (a + b) * c\n_start:\n    mov rdi, 2\n    mov rsi, 3\n    mov rdx, 4\n    call calc\n    mov rdi, rax\n    mov rax, 60\n    syscall\n\ncalc:\n    push rbp\n    mov rbp, rsp\n    mov rax, rdi\n    add rax, rsi\n    imul rax, rdx\n    pop rbp\n    ret'],
        hello: ['Afișează un mesaj', "section .data\n    msg db 'Salut C++!', 10\n    len equ $ - msg\n\nsection .text\n    global _start\n_start:\n    mov rax, 1          ; write\n    mov rdi, 1          ; stdout\n    mov rsi, msg\n    mov rdx, len\n    syscall\n\n    mov rax, 60         ; exit\n    xor rdi, rdi\n    syscall"]
    };
    // Lecțiile 5, 6 și 8 arată doar o parte din program; aici primesc un apel de probă ca să aibă ce rula.
    function withCaller(code) {
        const c = code.trimEnd();
        if (/^\s*calc:/m.test(c) && !/call\s+calc/.test(c)) return '; Apel de probă: calc(2, 3, 4)\n_start:\n    mov rdi, 2\n    mov rsi, 3\n    mov rdx, 4\n    call calc\n    mov rdi, rax\n    mov rax, 60\n    syscall\n\n' + c;
        if (/^\s*my_strlen:/m.test(c) && !/call\s+my_strlen/.test(c)) return "; Apel de probă: my_strlen(\"NASM\")\nsection .data\n    text db 'NASM', 0\nsection .text\n_start:\n    mov rdi, text\n    call my_strlen\n    mov rdi, rax\n    mov rax, 60\n    syscall\n\n" + c;
        if (/call\s+sum\b/.test(c) && !/^\s*sum:/m.test(c)) return c + '\nmov rdi, rax\nmov rax, 60\nsyscall\n\n; Corpul funcției sum\nsum:\n    lea rax, [rdi + rsi]\n    ret';
        return code;
    }

    /* --- interfața --- */
    const sim = new NasmSimulator();
    const $ = id => document.getElementById(id);
    const FLAG_TEXT = { ZF: ['Zero', 'rezultatul este 0'], SF: ['Semn', 'rezultatul este negativ'], CF: ['Transport', 'rezultatul fără semn nu încape'], OF: ['Depășire', 'rezultatul cu semn nu încape'] };
    let root, editor, errors = [], timer = 0, opener = null;
    const esc = s => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');

    function build() {
        root = document.createElement('div');
        root.id = 'sim'; root.className = 'sim'; root.hidden = true;
        root.setAttribute('role', 'dialog'); root.setAttribute('aria-modal', 'true'); root.setAttribute('aria-label', 'Simulator CPU');
        root.innerHTML = `
            <header class="sim-top">
                <h2>Simulator CPU</h2>
                <label>Exemplu <select id="sim-preset"><option value="">Codul meu</option>${Object.entries(PRESETS).map(([k, v]) => `<option value="${k}">${v[0]}</option>`).join('')}</select></label>
                <button type="button" id="sim-close" class="sim-btn">Închide</button>
            </header>
            <div class="sim-body">
                <section class="sim-code" aria-label="Cod">
                    <div class="sim-ed" id="sim-ed"><div class="sim-gutter" id="sim-gutter" aria-hidden="true"></div><div class="sim-area"><div id="sim-mark-last" class="sim-mark" hidden></div><div id="sim-mark-next" class="sim-mark next" hidden></div><pre id="sim-hl" aria-hidden="true"></pre><textarea id="sim-src" spellcheck="false" autocapitalize="off" autocomplete="off" autocorrect="off" wrap="off" aria-label="Cod NASM, se poate edita"></textarea></div></div>
                    <div class="sim-say" id="sim-say" aria-live="polite"></div>
                    <div class="sim-ctl">
                        <button type="button" id="sim-step" class="sim-btn main">Pas</button>
                        <button type="button" id="sim-back" class="sim-btn">Înapoi</button>
                        <button type="button" id="sim-play" class="sim-btn">Rulează</button>
                        <button type="button" id="sim-end" class="sim-btn">Până la final</button>
                        <button type="button" id="sim-reset" class="sim-btn">De la capăt</button>
                    </div>
                </section>
                <section class="sim-state" aria-label="Starea procesorului">
                    <h3>Registre</h3>
                    <div class="sim-regs"><div class="sim-reg sim-scale" aria-hidden="true"><span></span><div class="sim-digits"><i style="grid-column:1/9;color:var(--w64)">64</i><i style="grid-column:9/13;color:var(--w32)">32</i><i style="grid-column:13/15;color:var(--w16)">16</i><i style="grid-column:15/17;color:var(--w8)">8</i></div><span>zecimal</span></div><div id="sim-regs"></div></div>
                    <h3>Indicatori RFLAGS</h3>
                    <div class="sim-flags" id="sim-flags"></div>
                    <div class="sim-mem">
                        <div><h3>Stivă</h3><div id="sim-stack"></div></div>
                        <div><h3>Memorie</h3><div id="sim-ram"></div></div>
                    </div>
                    <div id="sim-out-box" hidden><h3>Terminal</h3><pre id="sim-out"></pre></div>
                </section>
            </div>`;
        document.body.append(root);
        editor = $('sim-src');
        editor.addEventListener('input', () => { $('sim-preset').value = ''; load(); });
        editor.addEventListener('keydown', e => { if (e.key === 'Tab' && !e.shiftKey) { e.preventDefault(); editor.setRangeText('    ', editor.selectionStart, editor.selectionEnd, 'end'); load(); } });
        $('sim-preset').addEventListener('change', e => { if (PRESETS[e.target.value]) { editor.value = PRESETS[e.target.value][1]; load(); } });
        $('sim-step').addEventListener('click', () => { stop(); if (sim.halted) sim.parse(editor.value); sim.step(); render(); });
        $('sim-back').addEventListener('click', () => { stop(); sim.back(); render(); });
        $('sim-play').addEventListener('click', () => { if (timer) { stop(); render(); return; } if (sim.halted) sim.parse(editor.value); play(); });
        $('sim-end').addEventListener('click', () => { stop(); if (sim.halted) sim.parse(editor.value); while (sim.step()); render(); });
        $('sim-reset').addEventListener('click', load);
        $('sim-close').addEventListener('click', close);
        root.addEventListener('keydown', e => {
            if (e.key === 'Escape') { e.stopPropagation(); close(); }
            if (e.key === 'Tab') { const f = [...root.querySelectorAll('button:not(:disabled),select,textarea')], a = document.activeElement; if (e.shiftKey && a === f[0]) { e.preventDefault(); f.at(-1).focus(); } else if (!e.shiftKey && a === f.at(-1)) { e.preventDefault(); f[0].focus(); } }
        });
    }
    function stop() { clearTimeout(timer); timer = 0; }
    function play() { const go = sim.step(); timer = go ? setTimeout(play, 650) : 0; render(); }
    function load() {
        stop(); errors = validateNasmForSimulator(editor.value);
        if (errors.length) sim.reset(); else try { sim.parse(editor.value); } catch (e) { sim.reset(); errors = [{ line: 0, message: e.message }]; }
        render();
    }

    const digits = (v, old) => { const a = v.toString(16).toUpperCase().padStart(16, '0'), b = old === undefined ? a : old.toString(16).toUpperCase().padStart(16, '0'), z = a.search(/[^0]/); return [...a].map((c, i) => `<b class="${i < 8 ? 'q' : i < 12 ? 'd' : i < 14 ? 'w' : 'b'}${c !== b[i] ? ' hit' : ''}${z < 0 ? (i < 15 ? ' nil' : '') : i < z ? ' nil' : ''}">${c}</b>`).join(''); };
    function render() {
        const src = editor.value, lines = src.split('\n'), bad = new Set(errors.map(e => e.line));
        const next = !errors.length && !sim.halted ? sim.instructions[sim.pc] : null;
        $('sim-hl').innerHTML = highlight(src, 'asm') + '\n';
        $('sim-gutter').innerHTML = lines.map((_, i) => `<span class="${bad.has(i + 1) ? 'bad' : next && next.lineNum === i + 1 ? 'now' : ''}">${i + 1}</span>`).join('');
        editor.style.width = `calc(${Math.max(...lines.map(l => l.length)) + 3}ch + 1.75rem)`;
        const place = (el, n) => { el.hidden = !n; if (n) el.style.top = `calc(${n - 1} * var(--lh) + .75rem)`; };
        place($('sim-mark-last'), errors.length ? errors[0].line : sim.lastLine); $('sim-mark-last').classList.toggle('bad', !!errors.length || sim.fault);
        place($('sim-mark-next'), next && next.lineNum);
        const at = (next && next.lineNum) || sim.lastLine;
        if (at && document.activeElement !== editor) { const ed = $('sim-ed'), h = parseFloat(getComputedStyle($('sim-hl')).lineHeight), y = (at - 1) * h; if (y < ed.scrollTop + h || y > ed.scrollTop + ed.clientHeight - 3 * h) ed.scrollTop = y - ed.clientHeight / 2; }

        let head, body, cls = '';
        if (errors.length) { cls = 'bad'; head = errors[0].line ? `Linia ${errors[0].line} trebuie corectată` : 'Codul trebuie corectat'; body = errors[0].message + (errors.length > 1 ? (errors.length === 2 ? ' Mai este o problemă după aceasta.' : ` Mai sunt ${errors.length - 1} probleme după aceasta.`) : ''); }
        else if (!sim.instructions.length) { head = 'Nu este nimic de rulat'; body = 'Scrie cel puțin o instrucțiune sau alege un exemplu.'; }
        else if (!sim.stepCount) { head = 'Gata de rulare'; body = 'Apasă Pas ca să execuți câte o instrucțiune. Ce se schimbă apare colorat.'; }
        else { cls = sim.fault ? 'bad' : ''; const done = sim.instructions.find(x => x.lineNum === sim.lastLine); head = `<code>${done ? highlight(done.text, 'asm') : ''}</code>`; body = sim.lastExplanation + (sim.halted && !sim.fault && !/termin|oprește/.test(sim.lastExplanation) ? ' Programul s-a terminat.' : ''); }
        $('sim-say').className = 'sim-say ' + cls;
        $('sim-say').innerHTML = `<strong>${head}</strong><p>${esc(body)}</p>`;
        const none = !!errors.length || !sim.instructions.length;
        ['sim-step', 'sim-play', 'sim-end'].forEach(i => { $(i).disabled = none; });
        $('sim-back').disabled = !sim.history.length; $('sim-reset').disabled = none || !sim.stepCount;
        $('sim-play').textContent = timer ? 'Pauză' : 'Rulează';

        const show = REGS.filter((r, i) => i < 8 || sim.regs[r] !== 0n || r in sim.changed.regs || new RegExp(`\\b${r}[dwb]?\\b`, 'i').test(src));
        $('sim-regs').innerHTML = show.map(r => { const ch = r in sim.changed.regs; return `<div class="sim-reg${ch ? ' on' : ''}"><span class="nm">${r}</span><div class="sim-digits" aria-label="${hex(sim.regs[r])}">${digits(sim.regs[r], sim.changed.regs[r])}</div><span class="dec">${signed(sim.regs[r])}</span></div>`; }).join('');
        $('sim-flags').innerHTML = Object.entries(FLAG_TEXT).map(([f, [name, why]]) => `<div class="${sim.flags[f] ? 'set' : ''}${sim.changed.flags.includes(f) ? ' on' : ''}"><b>${f}</b><span class="v">${sim.flags[f]}</span><small>${name}: ${why}</small></div>`).join('');

        const sp = Number(sim.regs.RSP), bp = Number(sim.regs.RBP), st = [];
        for (let a = sp; a < STACK_TOP && st.length < 10 && a >= 0x1000; a += 8) { const v = sim.read(a, 64), code = Number(v) - CODE; st.push(`<div class="cell${sim.changed.mem.includes(a) ? ' on' : ''}"><span>${hex(BigInt(a))}</span><b>${code >= 0 && code <= sim.instructions.length ? (sim.instructions[code] ? `întoarcere la linia ${sim.instructions[code].lineNum}` : 'întoarcere la final') : signed(v)}</b><em>${[a === sp && 'RSP', a === bp && 'RBP'].filter(Boolean).join(' ')}</em></div>`); }
        $('sim-stack').innerHTML = st.join('') || '<p class="sim-none">Goală. push și call adaugă valori aici.</p>';
        // Octeții consecutivi (șiruri) se grupează pe un rând; restul apar câte o valoare.
        const list = [...sim.cells].filter(([a]) => a < 0x1000).sort((x, y) => x[0] - y[0]), rows = [];
        for (let i = 0; i < list.length;) {
            let [a, n] = list[i], j = i + 1, name = sim.names.get(a);
            if (n === 1) { while (j < list.length && list[j][1] === 1 && list[j][0] === list[j - 1][0] + 1 && !sim.names.has(list[j][0])) j++; }
            const part = list.slice(i, j), hot = part.some(([x]) => sim.changed.mem.includes(x));
            const val = n === 1 ? (part.length > 1 ? '„' + esc(part.map(([x]) => { const c = sim.bytes.get(x); return c === 10 ? '\\n' : c === 0 ? '\\0' : c > 31 && c < 127 ? String.fromCharCode(c) : '·'; }).join('')) + '”' : (() => { const c = sim.bytes.get(a); return c + (c > 31 && c < 127 ? ` „${esc(String.fromCharCode(c))}”` : ''); })()) : signed(sim.read(a, 8 * n), 8 * n);
            rows.push(`<div class="cell${hot ? ' on' : ''}"><span>${hex(BigInt(a))}</span><b>${val}</b><em>${name ? esc(name) : ''}</em></div>`); i = j;
        }
        $('sim-ram').innerHTML = rows.slice(0, 16).join('') || '<p class="sim-none">Nefolosită. Datele și scrierile cu [ ] apar aici.</p>';
        $('sim-out-box').hidden = !sim.output; $('sim-out').textContent = sim.output;
    }
    function open(code) {
        if (!root) build();
        opener = document.activeElement;
        document.querySelectorAll('video').forEach(v => v.pause());
        if (code !== undefined && code !== null) { editor.value = withCaller(code); $('sim-preset').value = ''; }
        else if (!editor.value) { editor.value = PRESETS.arith[1]; $('sim-preset').value = 'arith'; }
        root.hidden = false; document.documentElement.classList.add('sim-open');
        load(); $('sim-ed').scrollTop = 0; $(errors.length || !sim.instructions.length ? 'sim-src' : 'sim-step').focus({ preventScroll: true });
    }
    function close() { stop(); root.hidden = true; document.documentElement.classList.remove('sim-open'); window.dispatchEvent(new Event('simclose')); if (opener && opener.isConnected) opener.focus({ preventScroll: true }); }

    window.NasmSimulator = NasmSimulator;
    window.validateNasmForSimulator = validateNasmForSimulator;
    window.Simulator = { open, close, isOpen: () => !!root && !root.hidden, withCaller, PRESETS };
})();
