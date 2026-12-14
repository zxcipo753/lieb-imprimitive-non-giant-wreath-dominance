#!/usr/bin/env python3
"""Exact finite checks for the reciprocal comparison and its strictness for R > 1.
The analytic and representation-theoretic arguments are in the manuscript.
For the independent inventory comparison, run the accompanying GAP program.

Standard library only. Zero assert statements, zero floating-point literals,
zero external JSON cycle-count tables.
"""
import ast
import hashlib
from collections import Counter, deque
from fractions import Fraction, Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, isqrt, prod
from pathlib import Path
from random import Random


def top_check(condition, message):
    if not condition:
        raise RuntimeError(message)


# ============================================================================
# Stage 0: First-principles algebraic & generator group inventories (25 groups)
# ============================================================================
CENSUS_SHA256 = '77834f368f4c1c303decfa852ed79e2908d7f81fc8f8cf280642cda66facc5f1'


def census_digest(small, profiles):
    """Match GAP's independently reconstructed census, including identity."""
    rows = []
    for b,i in sorted(small):
        counts = profiles.get((b,i))
        if counts is None:
            counts = {(r,):n for r,n in small[b,i].items()}
        for t,n in counts.items():
            if n:
                rows.append(f"{b}.{i}:" + ",".join(map(str,t)) + f"={n}")
    return hashlib.sha256(("\n".join(sorted(rows))+"\n").encode("ascii")).hexdigest()


def build_exact_algebraic_inventories():
    """Independently construct and certify all 25 large/sporadic/classical small-degree inventories
    directly from explicit permutation generators, the extended binary Golay code G_24,
    symplectic matrix intertwiners on minus-type quadratic refinements, Jordan canonical forms,
    finite-field projective/semilinear actions, and wreath/subset cycle arithmetic.
    Zero hardcoded cycle-count tables are trusted."""

    def perm_mul(p, q):
        return tuple(p[q[i]] for i in range(len(p)))

    def perm_inv(p):
        r = [0] * len(p)
        for i, x in enumerate(p):
            r[x] = i
        return tuple(r)

    def conj_perm(p, pi):
        n = len(p)
        out = [0] * n
        for x in range(n):
            out[pi[x]] = pi[p[x]]
        return tuple(out)

    def bsgs_contains(g, base, orbs):
        ID = tuple(range(len(g)))
        for i, bpt in enumerate(base):
            img = g[bpt]
            if img not in orbs[i]:
                return False
            g = perm_mul(perm_inv(orbs[i][img]), g)
        return g == ID

    def ctype(g):
        seen, out = 0, []
        for i in range(len(g)):
            if not (seen >> i & 1):
                j, k = i, 0
                while not (seen >> j & 1):
                    seen |= 1 << j
                    j = g[j]
                    k += 1
                if k > 1:
                    out.append(k)
        return tuple(sorted(out))

    def bsgs(gens, n, base_hint=()):
        ID = tuple(range(n))
        base = list(base_hint)
        gens = [g for g in gens if g != ID]

        def build_orb(lgens, bpt):
            orb = {bpt: ID}
            q = deque([bpt])
            while q:
                pt = q.popleft()
                u = orb[pt]
                for g in lgens:
                    npt = g[pt]
                    if npt not in orb:
                        orb[npt] = perm_mul(g, u)
                        q.append(npt)
            return orb

        sgs = [[] for _ in base]
        orbs = [{b: ID} for b in base]

        def extend_base(g):
            for i in range(n):
                if g[i] != i and i not in base:
                    base.append(i)
                    sgs.append([])
                    orbs.append({i: ID})
                    return len(base) - 1
            raise RuntimeError("identity in extend_base")

        def sift(g):
            for i, bpt in enumerate(base):
                pt = g[bpt]
                if pt not in orbs[i]:
                    return g, i
                g = perm_mul(perm_inv(orbs[i][pt]), g)
            return g, len(base)

        def add_sgen(g, lvl):
            for j in range(lvl + 1):
                sgs[j].append(g)
                orbs[j] = build_orb(sgs[j], base[j])

        for g in gens:
            r, lvl = sift(g)
            if r != ID:
                if lvl == len(base):
                    lvl = extend_base(r)
                add_sgen(r, lvl)
        i = len(base) - 1
        while i >= 0:
            added = False
            for pt, u in list(orbs[i].items()):
                for g in list(sgs[i]):
                    v = orbs[i][g[pt]]
                    sg = perm_mul(perm_inv(v), perm_mul(g, u))
                    if sg == ID:
                        continue
                    r, lvl = sift(sg)
                    if r != ID:
                        if lvl == len(base):
                            lvl = extend_base(r)
                        add_sgen(r, lvl)
                        i = lvl
                        added = True
                        break
                if added:
                    break
            if not added:
                i -= 1
        return base, sgs, orbs, sift

    def enum_profile(orbs, n, expected_order):
        ID = tuple(range(n))
        prof = Counter()
        def rec(lvl, cur):
            if lvl == len(orbs):
                prof[ctype(cur)] += 1
            else:
                for u in orbs[lvl].values():
                    rec(lvl + 1, perm_mul(cur, u))
        rec(0, ID)
        top_check(sum(prof.values()) == expected_order and prof[()] == 1, f"enum order {expected_order}")
        return prof

    def certify_mathieu_classes(name, n, gens, base_hint, k_trans, expected_order, hex_reps):
        base, sgs, orbs, sift = bsgs(gens, n, base_hint)
        order = prod(len(o) for o in orbs)
        top_check(order == expected_order, f"{name} BSGS order")
        top_check([len(o) for o in orbs[:k_trans]] == [n - j for j in range(k_trans)], f"{name} k-transitivity")
        ID = tuple(range(n))
        tail_elems = [ID]
        for lvl in range(k_trans, len(orbs)):
            tail_elems = [perm_mul(a, u) for a in tail_elems for u in orbs[lvl].values()]
        orb_inv = [{pt: perm_inv(u) for pt, u in o.items()} for o in orbs[:k_trans]]

        def map_k(src, dst):
            def from_base(target):
                g = ID
                for i in range(k_trans):
                    pre = perm_inv(g)[target[i]]
                    g = perm_mul(g, orbs[i][pre])
                return g
            return perm_mul(from_base(dst), perm_inv(from_base(src)))

        def get_cycles(p):
            seen, cycs = set(), []
            for i in range(n):
                if i not in seen:
                    c, j = [], i
                    while j not in seen:
                        seen.add(j)
                        c.append(j)
                        j = p[j]
                    cycs.append(c)
            cycs.sort(key=lambda c: -len(c))
            return cycs

        def count_conj(x, y):
            if x == ID:
                return order if y == ID else 0
            cx, cy = get_cycles(x), get_cycles(y)
            if sorted(len(c) for c in cx) != sorted(len(c) for c in cy):
                return 0
            pts = [p for c in cx for p in c][:k_trans]
            h = map_k(pts, base[:k_trans])
            xp = perm_mul(h, perm_mul(x, perm_inv(h)))
            len_xp, len_y = [0] * n, [0] * n
            for c in get_cycles(xp):
                for v in c:
                    len_xp[v] = len(c)
            for c in cy:
                for v in c:
                    len_y[v] = len(c)
            by_len_y = {}
            for pt in range(n):
                by_len_y.setdefault(len_y[pt], []).append(pt)
            forced = [None] * k_trans
            for k in range(k_trans):
                for j in range(k):
                    if xp[base[j]] == base[k]:
                        forced[k] = (j, 1)
                        break
                    if xp[base[k]] == base[j]:
                        forced[k] = (j, -1)
                        break
            y_inv = perm_inv(y)
            total = 0
            chosen = [0] * k_trans
            used = [False] * n

            def dfs(k, P, P_inv):
                nonlocal total
                if k == k_trans:
                    y_conj = perm_mul(P_inv, perm_mul(y, P))
                    for s in tail_elems:
                        ok = True
                        for i in range(n):
                            if s[xp[i]] != y_conj[s[i]]:
                                ok = False
                                break
                        if ok:
                            total += 1
                    return
                if forced[k] is not None:
                    j, dirn = forced[k]
                    cands = (y[chosen[j]] if dirn == 1 else y_inv[chosen[j]],)
                else:
                    cands = by_len_y[len_xp[base[k]]]
                for cand in cands:
                    if used[cand]:
                        continue
                    ok = True
                    for j in range(k):
                        if xp[base[k]] == base[j] and y[cand] != chosen[j]:
                            ok = False
                            break
                        if xp[base[j]] == base[k] and y[chosen[j]] != cand:
                            ok = False
                            break
                    if not ok:
                        continue
                    pre = P_inv[cand]
                    u = orbs[k][pre]
                    u_inv = orb_inv[k][pre]
                    chosen[k] = cand
                    used[cand] = True
                    dfs(k + 1, perm_mul(P, u), perm_mul(u_inv, P_inv))
                    used[cand] = False

            dfs(0, ID, ID)
            return total

        reps = [tuple(bytes.fromhex(h)) for h in hex_reps]
        prof = Counter()
        for i, r in enumerate(reps):
            rem, _ = sift(r)
            top_check(rem == ID, f"{name} witness not in group")
            ct = ctype(r)
            for j in range(i):
                if ctype(reps[j]) == ct:
                    top_check(count_conj(reps[j], r) == 0, f"{name} duplicate conjugacy class")
            cz = count_conj(r, r)
            top_check(cz > 0 and order % cz == 0, f"{name} centralizer divides order")
            prof[ct] += order // cz
        top_check(sum(prof.values()) == order and prof[()] == 1, f"{name} total class mass")
        return prof, sgs, orbs

    # 1. Extended binary Golay code G_24 and M_24, M_23, M_22:2, M_22
    qr = {pow(x, 2, 23) for x in range(1, 23)}
    inv23 = {x: pow(x, -1, 23) for x in range(1, 23)}
    golay_basis = []
    for i in range(23):
        m = 1 << 23
        for q in qr:
            m |= 1 << ((i + q) % 23)
        x = m
        for bv in golay_basis:
            if x ^ bv < x:
                x ^= bv
        if x:
            golay_basis.append(x)
            golay_basis.sort(reverse=True)
    top_check(len(golay_basis) == 12, "Golay code dimension")
    golay_code = {0}
    for bv in golay_basis:
        golay_code |= {c ^ bv for c in golay_code}
    top_check(Counter(bin(c).count("1") for c in golay_code) == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1},
              "Golay weight enumerator")

    def preserves_golay(g):
        for bv in golay_basis:
            img = 0
            for i in range(24):
                if (bv >> i) & 1:
                    img |= 1 << g[i]
            if img not in golay_code:
                return False
        return True

    a24 = tuple((x + 1) % 23 for x in range(23)) + (23,)
    c24 = tuple(23 if x == 0 else (-inv23[x]) % 23 for x in range(23)) + (0,)
    d24 = tuple(23 if x == 23 else (0 if x == 0 else ((pow(x, 3, 23) if x in qr else (2 * pow(x, 3, 23)) % 23)))
                for x in range(24))
    for g in (a24, c24, d24):
        top_check(preserves_golay(g), "M24 generator preserves G_24")

    M24_REPS = ["000102030405060708090a0b0c0d0e0f1011121314151617", "14101608070a0f090b0e04171505030100130d060c021112", "0c00110b0904010e17030712020a08101406050f1516130d", "151413170e0710031208090d16040b000c0f0a0102110605", "020c0612030900080d0b0e05110717141501041016130f0a", "110201050b030c170a120804060e0d1516000914130f1007", "00050611120a0b150f040d070103170914131602080e0c10", "00110e0b051317141601021003060f0c04070a1512080d09", "070917040615051316140d0c02030e0f1012010b080a1100", "0b080705150d0a0c1216041700060e0f1009140211030113", "110a14040e0317151016000608050b09120d130701020f0c", "040511170c06120a150f0310070b0816020e14010d000913", "11160a13150c00170507040906100102140e120b0d0f0308", "0113150902000e0506080f17110d030410161207140a0b0c", "03090217040e1606110c0a0501140b0f0d13120810150700", "0b1704050f161311010015060310070a1409120c0d02080e", "0f0209170613031210050b000e040a0d150111081407160c", "1412150a040f1301160b1102060c0d050009170708030e10", "16100a09040f01170d150b0307130605080200120e110c14", "06160203040f000807090a0b101712050c110e141315010d", "0200140b080d0f1107130e1009050c1604170a1201031506", "140201100705161711120c04130d091508060e0a000b030f", "01140004110d1506170a090812051303070f0c0e02100b16", "091012170a160208070b031106010414050e15000f0d0c13", "0b13111005160212081704030f090e070c140001060a0d15", "0301140c160d11000815051007170e120f060b130204090a"]
    M23_REPS = ["000102030405060708090a0b0c0d0e0f10111213141516", "080b161405110e0c07020315010d130f040a0912100006", "0c000e040a03120b01061008150d090f11141602050713", "031608090500020704060e0f1312140d150a100c11010b", "090b0406000308070502140d0c101112010e15130a160f", "020d00080906050703040a100c010e150b111613140f12", "06100c0b01131602030a0814050f150411120d00070e09", "0912130711060a0514030b02000115100d0f04160c0e08", "12140d0104100c0b091600110e150f020308060a071305", "0607151404030e11160512080f13020d01090c000b0a10", "010a0c1512161011020e09080d0b040514001303060f07", "090e0b05031106010d12040c08021307100a150f141600", "041202070f0114090803130b0c0d1500060e051610110a", "13030d00160910040c0f15020b08050a1412071106010e", "0d07111315000a050b03020c160912010e1408040f1006", "0409070e08130f030a1001021115160d0c050612000b14", "0f0110121613140a0b0407080d02000e060515030c1109"]
    M22_2_REPS = ["000102030405060708090a0b0c0d0e0f101112131415", "12000f110a030715080c1410040d020e0b0105091306", "05120e01141115060804130b0a0d0f021000030c0907", "0305020013010607080a0910140d0e0f0b1211040c15", "1311100f050200120d1409070e0615080b010c0a0304", "0a010b080210130c060314121500040d07110e090f05", "03110c00071214040a0d0815020910130e01050f060b", "05080f1509140c0001120a0d03020e0b101113040706", "14010b061207030508130a02150f0e0d10110409000c", "0b15120006050d040308140211091007010f0c0e130a", "020a0c0b0d050906000313120f080104150711100e14", "121411020905080d0b000e0c070315060a040f011013", "0f10041100050b030c1215070d0213080e0906140a01", "13150410110e0b010608000f0302140512090c070d0a", "070a111209140f150b06130510040d0e0c0803010200", "0100090c080d050a0f0b070e12110214030610150413", "020d0b080a0614001004130e150c0301071112090f05", "0b0c0e1013140f02070a09030515080d001112040106", "04090002130615100f0a0d0107051211030c0b080e14", "1404110e050b030906120d01000c0f0213150a100708", "101213070c02030d0814050004060b110e09010a0f15"]
    SP6_REPS = [[1, 2, 4, 8, 16, 32], [34, 13, 10, 44, 55, 32], [45, 4, 33, 6, 50, 32], [1, 2, 4, 8, 48, 32], [3, 1, 20, 24, 60, 44], [2, 3, 40, 36, 28, 32], [1, 2, 52, 56, 48, 44], [3, 1, 4, 8, 16, 32], [1, 2, 40, 36, 28, 32], [11, 15, 6, 19, 54, 38], [23, 17, 9, 50, 25, 47], [52, 61, 24, 31, 46, 55], [22, 14, 37, 39, 60, 18], [1, 42, 49, 32, 13, 8], [15, 14, 12, 9, 32, 16], [4, 11, 5, 6, 16, 32], [12, 8, 3, 2, 32, 16], [13, 2, 48, 22, 60, 58], [53, 33, 23, 22, 4, 40], [3, 1, 28, 24, 52, 16], [9, 45, 7, 6, 32, 25], [37, 12, 14, 15, 28, 32], [38, 37, 36, 47, 56, 32], [13, 2, 60, 58, 48, 38], [60, 58, 13, 2, 48, 38], [25, 46, 51, 58, 22, 17], [5, 3, 4, 15, 16, 48], [45, 47, 24, 56, 10, 44], [34, 39, 4, 63, 53, 36], [39, 23, 10, 59, 56, 53]]

    alg_profiles = {}
    alg_hists = {}
    alg_bsgs = {}

    def record(key, prof):
        alg_profiles[key] = prof
        h = Counter()
        for t, n in prof.items():
            h[sum(j // 2 for j in t)] += n
        alg_hists[key] = h

    p24, sgs24, orbs24 = certify_mathieu_classes("M24", 24, [a24, c24, d24], (23, 22, 21, 20, 19), 5, 244823040, M24_REPS)
    top_check([len(o) for o in orbs24] == [24,23,22,21,20,16,3], "M24 base indices")
    record((24, 1), p24)
    p23, _, _ = certify_mathieu_classes("M23", 23, [g[:23] for g in sgs24[1]], (22, 21, 20, 19), 4, 10200960, M23_REPS)
    record((23, 5), p23)
    u22 = orbs24[0][22]
    swap22_23 = perm_mul(u22, orbs24[1][perm_inv(u22)[23]])
    top_check(swap22_23[22] == 23 and swap22_23[23] == 22
              and perm_mul(swap22_23, swap22_23) == tuple(range(24)), "M22:2 outer involution")
    p22_2, _, _ = certify_mathieu_classes("M22:2", 22, [g[:22] for g in sgs24[2]] + [swap22_23[:22]],
                                          (21, 20, 19), 3, 887040, M22_2_REPS)
    record((22, 2), p22_2)
    p22_1 = Counter({t: n for t, n in p22_2.items() if sum(j % 2 == 0 for j in t) % 2 == 0})
    top_check(sum(p22_1.values()) == 443520, "M22 index-two even subgroup")
    record((22, 1), p22_1)

    # 2. Sp_6(2) on 28 minus-type quadratic forms over F_2^6 (30 exact symplectic conjugacy classes)
    def alt(x, y):
        return (((x >> 0) & (y >> 1)) ^ ((x >> 1) & (y >> 0)) ^ ((x >> 2) & (y >> 3)) ^
                ((x >> 3) & (y >> 2)) ^ ((x >> 4) & (y >> 5)) ^ ((x >> 5) & (y >> 4))) & 1

    def Q0(x):
        return (((x >> 0) & (x >> 1)) ^ ((x >> 2) & (x >> 3)) ^ ((x >> 4) & (x >> 5)) ^ (x >> 4) ^ (x >> 5)) & 1

    minus_forms = [v for v in range(64) if sum(1 for x in range(64) if (Q0(x) ^ alt(v, x)) == 0) == 28]
    top_check(len(minus_forms) == 28, "Sp_6(2) minus-type forms")
    fidx = {v: i for i, v in enumerate(minus_forms)}

    def mat_apply(M, x):
        res = 0
        for i in range(6):
            if (x >> i) & 1:
                res ^= M[i]
        return res

    def mat_to_perm28(M):
        v0 = 0
        for i in range(6):
            if Q0(M[i]) ^ Q0(1 << i):
                v0 |= 1 << (i ^ 1)
        perm = []
        for v in minus_forms:
            w = v0
            for i in range(6):
                if alt(v, M[i]):
                    w ^= 1 << (i ^ 1)
            perm.append(fidx[w])
        return tuple(perm)

    I6 = (1, 2, 4, 8, 16, 32)
    sp_order = 63 * 32 * 15 * 8 * 3 * 2
    top_check(sp_order == 1451520, "Sp_6(2) symplectic frame count")

    def sp6_count_conj(A, B):
        if A == I6:
            return sp_order if B == I6 else 0
        U = []
        span_map = {0: 0}
        forced = []
        def add_u(v, src):
            idx = len(U)
            U.append(v)
            forced.append(src)
            span_map.update([(w ^ v, m | (1 << idx)) for w, m in span_map.items()])
        for start in (1, 2, 4, 8, 16, 32):
            if len(U) == 6:
                break
            if start in span_map:
                continue
            add_u(start, None)
            cur = start
            while len(U) < 6:
                nxt = mat_apply(A, cur)
                if nxt in span_map:
                    break
                add_u(nxt, len(U) - 1)
                cur = nxt
        altU = [[alt(U[j], U[k]) for k in range(6)] for j in range(6)]
        AU_mask = [span_map[mat_apply(A, U[k])] for k in range(6)]
        checks_at = [[] for _ in range(6)]
        for j in range(6):
            hi_bit = AU_mask[j].bit_length() - 1 if AU_mask[j] else 0
            checks_at[max(j, hi_bit)].append((j, AU_mask[j]))
        A_tab = [mat_apply(A, x) for x in range(64)]
        B_tab = [mat_apply(B, x) for x in range(64)]
        ordA, ordB = [0] * 64, [0] * 64
        for x in range(1, 64):
            c, k = A_tab[x], 1
            while c != x:
                c = A_tab[c]
                k += 1
            ordA[x] = k
            c, k = B_tab[x], 1
            while c != x:
                c = B_tab[c]
                k += 1
            ordB[x] = k
        by_ordB = {}
        for x in range(1, 64):
            by_ordB.setdefault(ordB[x], []).append(x)
        G = [0] * 6
        total = 0

        def dfs(k):
            nonlocal total
            if k == 6:
                total += 1
                return
            cands = (B_tab[G[forced[k]]],) if forced[k] is not None else by_ordB.get(ordA[U[k]], ())
            for v in cands:
                if v == 0:
                    continue
                ok = True
                for j in range(k):
                    if alt(G[j], v) != altU[j][k]:
                        ok = False
                        break
                if not ok:
                    continue
                G[k] = v
                for j, mask in checks_at[k]:
                    rhs, m = 0, mask
                    while m:
                        b = m & -m
                        rhs ^= G[b.bit_length() - 1]
                        m ^= b
                    if B_tab[G[j]] != rhs:
                        ok = False
                        break
                if ok:
                    dfs(k + 1)

        dfs(0)
        return total

    sp_reps = [tuple(r) for r in SP6_REPS]
    sp_ctypes = [ctype(mat_to_perm28(r)) for r in sp_reps]
    p28 = Counter()
    for i, r in enumerate(sp_reps):
        for a_i in range(6):
            for b_i in range(a_i + 1, 6):
                top_check(alt(r[a_i], r[b_i]) == alt(1 << a_i, 1 << b_i), "Sp_6(2) witness not symplectic")
        for j in range(i):
            if sp_ctypes[j] == sp_ctypes[i]:
                top_check(sp6_count_conj(sp_reps[j], r) == 0, "Sp_6(2) duplicate class")
        cz = sp6_count_conj(r, r)
        top_check(cz > 0 and sp_order % cz == 0, "Sp_6(2) centralizer")
        p28[sp_ctypes[i]] += sp_order // cz
    top_check(sum(p28.values()) == sp_order and p28[()] == 1, "Sp_6(2) total class mass")
    record((28, 6), p28)

    # 3. Direct algebraic enumerations: PGL_2(7,11,13,17), PGammaL_2(8,9,16), M_11, M_12, PGammaL_3(4), W(E_6)
    def pgl2_prime(p):
        gens = [
            tuple((j + 1) % p for j in range(p)) + (p,),
            (p,) + tuple((-pow(j, -1, p)) % p for j in range(1, p)) + (0,),
            tuple((next(v for v in range(2, p) if pow(v, (p - 1) // 2, p) != 1) * j) % p for j in range(p)) + (p,),
        ]
        base, _, orbs, _ = bsgs(gens, p + 1)
        return enum_profile(orbs, p + 1, p * (p * p - 1)), (base, orbs)

    for key, p in (((8, 5), 7), ((12, 4), 11), ((14, 2), 13), ((18, 2), 17)):
        prof_p, bo_p = pgl2_prime(p)
        record(key, prof_p)
        alg_bsgs[key] = bo_p

    # 9.9 = PGammaL_2(8) directly on P^1(F_8) (F_2[X]/(X^3+X+1), infinity=8), plus certified conjugacy to coordinate generators
    def mul8(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x & 8:
                x ^= 11
            y >>= 1
        return z
    inv8 = {x: next(y for y in range(1, 8) if mul8(x, y) == 1) for x in range(1, 8)}
    gens9 = [
        tuple(x ^ 1 for x in range(8)) + (8,),
        tuple(mul8(2, x) for x in range(8)) + (8,),
        tuple(8 if x == 0 else inv8[x] for x in range(8)) + (0,),
        tuple(mul8(x, x) for x in range(8)) + (8,),
    ]
    b9, _, o9, _ = bsgs(gens9, 9)
    top_check(prod(len(o) for o in o9) == 1512, "PGammaL_2(8) order")
    pi9 = tuple(bytes.fromhex("000102040805030607"))
    for h in ("010203040506000708", "000204060103050708", "070306010504020008", "000605040302010807"):
        top_check(bsgs_contains(conj_perm(tuple(bytes.fromhex(h)), pi9), b9, o9), "9.9 coordinate conjugacy")
    record((9, 9), enum_profile(o9, 9, 1512))
    alg_bsgs[(9, 9)] = (b9, o9)

    # 10.7 = PGammaL_2(9) directly on P^1(F_9) (F_3[i]/(i^2+1), little-endian, infinity=9), plus certified conjugacy
    def add9(x, y):
        return ((x % 3 + y % 3) % 3) + 3 * ((x // 3 + y // 3) % 3)
    def mul9(x, y):
        a0, b0 = x % 3, x // 3
        c0, d0 = y % 3, y // 3
        return ((a0 * c0 - b0 * d0) % 3) + 3 * ((a0 * d0 + b0 * c0) % 3)
    inv9 = {x: next(y for y in range(1, 9) if mul9(x, y) == 1) for x in range(1, 9)}
    gens10 = [
        tuple(add9(x, 1) for x in range(9)) + (9,),
        tuple(mul9(4, x) for x in range(9)) + (9,),
        tuple(9 if x == 0 else inv9[x] for x in range(9)) + (0,),
        tuple((x % 3) + 3 * ((-(x // 3)) % 3) for x in range(9)) + (9,),
    ]
    b10, _, o10, _ = bsgs(gens10, 10)
    top_check(prod(len(o) for o in o10) == 1440, "PGammaL_2(9) order")
    for h in ("01020004050307080609", "00010206070803040509", "00050708010304060209", "09010206050403080700"):
        top_check(bsgs_contains(tuple(bytes.fromhex(h)), b10, o10), "10.7 coordinate conjugacy")
    record((10, 7), enum_profile(o10, 10, 1440))
    alg_bsgs[(10, 7)] = (b10, o10)

    # 12.2 = M_12 and 11.6 = M_11 directly from the Golay dodecad stabilizer inside certified M_24
    D0 = min(w for w in golay_code if bin(w).count("1") == 12)
    D_pts = [i for i in range(24) if (D0 >> i) & 1]
    D_pos = {p: idx for idx, p in enumerate(D_pts)}
    def act_mask(g, mask):
        res, m = 0, mask
        while m:
            lsb = m & -m
            res |= 1 << g[lsb.bit_length() - 1]
            m ^= lsb
        return res
    ID24 = tuple(range(24))
    orbD = {D0: ID24}
    qD = deque([D0])
    while qD:
        cur = qD.popleft()
        u = orbD[cur]
        for g in (a24, c24, d24):
            nxt = act_mask(g, cur)
            if nxt not in orbD:
                orbD[nxt] = perm_mul(g, u)
                qD.append(nxt)
    top_check(len(orbD) == 2576, "Golay dodecad orbit size")
    m12_gens = set()
    ID12 = tuple(range(12))
    for cur, u in orbD.items():
        for g in (a24, c24, d24):
            nxt = act_mask(g, cur)
            s = perm_mul(perm_inv(orbD[nxt]), perm_mul(g, u))
            rest = tuple(D_pos[s[p]] for p in D_pts)
            if rest != ID12:
                m12_gens.add(rest)
    b12, s12, o12, _ = bsgs(list(m12_gens), 12)
    top_check(prod(len(o) for o in o12) == 95040, "Golay M_12 dodecad stabilizer order")
    pi12 = tuple(bytes.fromhex("0001020304080a06050b0907"))
    for h in ("010200040503070806090a0b", "000306020508010407090a0b", "000804050106070302090a0b",
              "090102060504030807000a0b", "0001020708060503040a090b", "000102060708030405090b0a"):
        top_check(bsgs_contains(conj_perm(tuple(bytes.fromhex(h)), pi12), b12, o12), "12.2 Golay conjugacy")
    alg_bsgs[12, 2] = (b12, o12)
    record((12, 2), enum_profile(o12, 12, 95040))

    orb11 = {11: ID12}
    q11 = deque([11])
    while q11:
        pt = q11.popleft()
        u = orb11[pt]
        for g in s12[0]:
            npt = g[pt]
            if npt not in orb11:
                orb11[npt] = perm_mul(g, u)
                q11.append(npt)
    top_check(len(orb11) == 12, "M_12 transitivity on dodecad")
    ID11 = tuple(range(11))
    m11_gens = set()
    for pt, u in orb11.items():
        for g in s12[0]:
            s = perm_mul(perm_inv(orb11[g[pt]]), perm_mul(g, u))
            if s[:11] != ID11:
                m11_gens.add(s[:11])
    b11, _, o11, _ = bsgs(list(m11_gens), 11)
    top_check(prod(len(o) for o in o11) == 7920, "Golay M_11 point stabilizer order")
    pi11 = tuple(bytes.fromhex("00010203070a0408050609"))
    for h in ("09070a0306050401080002", "030a020604000507010809"):
        top_check(bsgs_contains(conj_perm(tuple(bytes.fromhex(h)), pi11), b11, o11), "11.6 Golay conjugacy")
    record((11, 6), enum_profile(o11, 11, 7920))

    # 17.8 = PGammaL_2(16) on P^1(F_16)
    def mul16(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x & 16:
                x ^= 19
            y >>= 1
        return z
    inv16 = {x: next(y for y in range(1, 16) if mul16(x, y) == 1) for x in range(1, 16)}
    gens17 = [
        tuple(x ^ 1 for x in range(16)) + (16,),
        tuple(mul16(2, x) for x in range(16)) + (16,),
        tuple(16 if x == 0 else inv16[x] for x in range(16)) + (0,),
        tuple(mul16(x, x) for x in range(16)) + (16,),
    ]
    b17, _, orbs17, _ = bsgs(gens17, 17)
    record((17, 8), enum_profile(orbs17, 17, 16320))
    alg_bsgs[(17, 8)] = (b17, orbs17)

    # 21.7 = PGammaL_3(4) on P^2(F_4)
    add4 = [[i ^ j for j in range(4)] for i in range(4)]
    mul4 = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    inv4 = [0, 1, 3, 2]
    frob4 = [0, 1, 3, 2]
    p2_pts = []
    for x, y, z in product(range(4), repeat=3):
        if (x, y, z) == (0, 0, 0):
            continue
        c = inv4[next(v for v in (x, y, z) if v)]
        pt = (mul4[c][x], mul4[c][y], mul4[c][z])
        if pt not in p2_pts:
            p2_pts.append(pt)
    p2_idx = {p: i for i, p in enumerate(p2_pts)}
    def mat_p2(M):
        out = []
        for x, y, z in p2_pts:
            nx = add4[add4[mul4[M[0][0]][x]][mul4[M[0][1]][y]]][mul4[M[0][2]][z]]
            ny = add4[add4[mul4[M[1][0]][x]][mul4[M[1][1]][y]]][mul4[M[1][2]][z]]
            nz = add4[add4[mul4[M[2][0]][x]][mul4[M[2][1]][y]]][mul4[M[2][2]][z]]
            c = inv4[next(v for v in (nx, ny, nz) if v)]
            out.append(p2_idx[(mul4[c][nx], mul4[c][ny], mul4[c][nz])])
        return tuple(out)
    gens21 = [
        mat_p2([[1, 1, 0], [0, 1, 0], [0, 0, 1]]),
        mat_p2([[1, 0, 0], [0, 1, 1], [0, 0, 1]]),
        mat_p2([[0, 1, 0], [0, 0, 1], [1, 0, 0]]),
        mat_p2([[2, 0, 0], [0, 1, 0], [0, 0, 1]]),
        tuple(p2_idx[(frob4[x], frob4[y], frob4[z])] for x, y, z in p2_pts),
    ]
    b21, _, orbs21, _ = bsgs(gens21, 21)
    record((21, 7), enum_profile(orbs21, 21, 120960))
    alg_bsgs[(21, 7)] = (b21, orbs21)

    # 27.13 = W(E_6) on 27 lines of the Schlafli double-six
    pairs = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    pidx = {p: 12 + k for k, p in enumerate(pairs)}
    def perm_s6(p):
        out = [0] * 27
        for i in range(6):
            out[i] = p[i]
            out[6 + i] = 6 + p[i]
        for k, (u, v) in enumerate(pairs):
            a_i, b_i = sorted((p[u], p[v]))
            out[12 + k] = pidx[(a_i, b_i)]
        return tuple(out)
    g_crem = list(range(27))
    for x, y in ((0, pidx[(1, 2)]), (1, pidx[(0, 2)]), (2, pidx[(0, 1)]),
                 (9, pidx[(4, 5)]), (10, pidx[(3, 5)]), (11, pidx[(3, 4)])):
        g_crem[x], g_crem[y] = y, x
    gens27 = [
        perm_s6([1, 0, 2, 3, 4, 5]),
        perm_s6([1, 2, 3, 4, 5, 0]),
        tuple(g_crem),
        tuple([6 + i for i in range(6)] + [i for i in range(6)] + list(range(12, 27))),
    ]
    _, _, orbs27, _ = bsgs(gens27, 27)
    record((27, 13), enum_profile(orbs27, 27, 51840))

    # 4. Linear/affine Jordan-canonical-form full cycle profiles (8.3, 13.7, 15.4, 16.11, 27.11, 31.10, 32.3)
    @lru_cache(None)
    def parts(n, least=1):
        if n == 0:
            return ((),)
        return tuple((j,) + rest for j in range(least, n + 1) for rest in parts(n - j, j))

    def poly_mul(a, b, p):
        c = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] = (c[i + j] + x * y) % p
        return tuple(c)

    def divisible(a, b, p):
        rem = list(a)
        for i in range(len(a) - len(b), -1, -1):
            c = rem[i + len(b) - 1]
            for j, v in enumerate(b):
                rem[i + j] = (rem[i + j] - c * v) % p
        return not any(rem[:len(b) - 1])

    def irreducibles(p, d):
        pool = []
        for k in range(1, d + 1):
            for tail in product(range(p), repeat=k):
                if not tail[0]:
                    continue
                f = tail + (1,)
                if all(not divisible(f, h, p) for h in pool if 2 * (len(h) - 1) <= k):
                    pool.append(f)
        return pool

    def jordan_types(pool, remaining, start=0):
        if remaining == 0:
            yield ()
            return
        for i in range(start, len(pool)):
            f = pool[i]
            deg = len(f) - 1
            if deg > remaining:
                break
            for n in range(1, 1 + remaining // deg):
                for part in parts(n):
                    for tail in jordan_types(pool, remaining - n * deg, i + 1):
                        yield ((f, part),) + tail

    def centralizer(typ, p):
        res = F(1)
        for f, part in typ:
            q = p ** (len(f) - 1)
            res *= q ** sum(min(u, v) for u in part for v in part)
            for mult in Counter(part).values():
                res *= prod(1 - F(1, q ** i) for i in range(1, mult + 1))
        top_check(res.denominator == 1, "GL centralizer")
        return res.numerator

    def encode(vec, p):
        return sum(x * p ** i for i, x in enumerate(vec))

    def canonical_map(typ, p):
        linear = [0]
        eigen1 = []
        for f, part in typ:
            for s in part:
                h = (1,)
                for _ in range(s):
                    h = poly_mul(h, f, p)
                size = len(h) - 1
                offset = len(linear)
                if f == (p - 1, 1):
                    eigen1.append((s, offset))
                block = []
                for j in range(p ** size):
                    lead = j // p ** (size - 1)
                    shifted = (p * j) % p ** size
                    block.append(encode([((shifted // p ** i) - lead * c) % p
                                         for i, c in enumerate(h[:-1])], p))
                linear = [v + offset * w for w in block for v in linear]
        return linear, eigen1

    def linear_profiles(p, d):
        b = p ** d
        order = prod(b - p ** i for i in range(d))
        normalized = []
        for j in range(1, b):
            v = [(j // p ** i) % p for i in range(d)]
            u = pow(next(x for x in v if x), -1, p)
            normalized.append(encode([u * x % p for x in v], p))
        points = sorted(set(normalized))
        labels = [-1] + [{v: i for i, v in enumerate(points)}[v] for v in normalized]
        aff, proj = Counter(), Counter()
        for typ in jordan_types(irreducibles(p, d), d):
            mass, rem = divmod(order, centralizer(typ, p))
            top_check(rem == 0, "Jordan class size")
            action, blocks = canonical_map(typ, p)
            proj[ctype([labels[action[j]] for j in points])] += mass
            choices = [(0, 1)]
            for s in sorted({size for size, _ in blocks}):
                offset = next(off for size, off in blocks if size == s)
                mult = sum(size == s for size, _ in blocks)
                smaller = sum(size < s for size, _ in blocks)
                choices.append((offset, p ** smaller * (p ** mult - 1)))
            for offset, ncosets in choices:
                g = action if offset == 0 else [
                    v + (1 if v // offset % p < p - 1 else 1 - p) * offset for v in action]
                aff[ctype(g)] += mass * ncosets * p ** (d - len(blocks))
        for k in list(proj):
            top_check(proj[k] % (p - 1) == 0, "projective scalar quotient")
            proj[k] //= (p - 1)
        top_check(sum(aff.values()) == b * order and aff[()] == 1, "AGL profile mass")
        top_check(sum(proj.values()) == order // (p - 1) and proj[()] == 1, "PGL profile mass")
        return aff, proj

    aff23, _ = linear_profiles(2, 3)
    aff33, proj33 = linear_profiles(3, 3)
    aff24, proj24 = linear_profiles(2, 4)
    aff25, proj25 = linear_profiles(2, 5)
    record((8, 3), aff23)
    record((13, 7), proj33)
    record((15, 4), proj24)
    record((16, 11), aff24)
    record((27, 11), aff33)
    record((31, 10), proj25)
    record((32, 3), aff25)

    # 5. Subset/wreath actions 21.3 = S_7 on 2-sets, 25.26 = S_5 wr S_2 (exact cycle-type enumeration via partitions)
    def class_sz(part):
        return factorial(sum(part)) // prod(j ** m * factorial(m) for j, m in Counter(part).items())

    # 21.3: S_7 acting on 2-subsets (exact from all 15 partitions of 7)
    p21_3 = Counter()
    for part in parts(7):
        g = []
        off = 0
        for c in part:
            g.extend([(off + (j + 1) % c) for j in range(c)])
            off += c
        pairs7 = [(i, j) for i in range(7) for j in range(i + 1, 7)]
        p7idx = {p: k for k, p in enumerate(pairs7)}
        perm21 = tuple(p7idx[tuple(sorted((g[i], g[j])))] for i, j in pairs7)
        p21_3[ctype(perm21)] += class_sz(part)
    top_check(sum(p21_3.values()) == 5040 and p21_3[()] == 1, "21.3 S_7 on pairs")
    record((21, 3), p21_3)

    # 25.26: S_5 wr S_2 on 5x5 grid (exact from all 7x7 partition pairs + swapped monodromy)
    p25_26 = Counter()
    def make_perm(part):
        g, off = [], 0
        for c in part:
            g.extend([(off + (j + 1) % c) for j in range(c)])
            off += c
        return g
    for p1 in parts(5):
        g1 = make_perm(p1)
        # Swap coordinate blocks (monodromy p1, 120 lifts)
        perm_sw = tuple(g1[y] * 5 + x for x in range(5) for y in range(5))
        p25_26[ctype(perm_sw)] += class_sz(p1) * 120
        for p2 in parts(5):
            g2 = make_perm(p2)
            perm_id = tuple(g1[x] * 5 + g2[y] for x in range(5) for y in range(5))
            p25_26[ctype(perm_id)] += class_sz(p1) * class_sz(p2)
    top_check(sum(p25_26.values()) == 28800 and p25_26[()] == 1, "25.26 S_5 wr S_2")
    record((25, 26), p25_26)

    top_check(len(alg_hists) == 25, "all 25 algebraic inventories built")
    print("[Stage 0] First-principles algebraic inventories: 25/25 built from Golay/symplectic/finite-field/Jordan models "
          "(M_24: 26 classes, 244823040; M_23: 17; M_22:2: 21; Sp_6(2): 30; Golay M_12/M_11 & PGammaL_2(8,9) conjugated)")
    return alg_hists, alg_profiles, alg_bsgs


# ============================================================================
# Stage 1: PrimGrp v3.4.4 census (b=5..450), uniform a>=10 & low-rank
# ============================================================================
def stage_census(alg_hists, alg_profiles, alg_bsgs):


    def lcm(*values):
        value = 1
        for i in values:
            value = value // gcd(value, i) * i
        return value


    def check(condition, message):
        if not condition:
            raise RuntimeError(message)


    def inventory(hist, base=3):
        return sum((F(n, base**r - 1) for r, n in hist.items() if r), F(0))


    def first_strength(hist):
        a = 1
        while inventory(hist, a + 1) > 1:
            a += 1
        return a


    def band(x, places=6):
        unit = 10**places
        lo = x.numerator * unit // x.denominator
        return f'[{lo}/{unit},{lo + 1}/{unit})'


    @lru_cache(None)
    def partitions(n, least=1):
        if n == 0:
            return ((),)
        return tuple((j,) + rest for j in range(least, n + 1)
                     for rest in partitions(n - j, j))


    def class_size(part):
        return factorial(sum(part)) // prod(j**m * factorial(m)
                                            for j, m in Counter(part).items())


    def cycles(g):
        seen = bytearray(len(g))
        lengths = []
        for i in range(len(g)):
            if seen[i]:
                continue
            j, size = i, 0
            while not seen[j]:
                seen[j] = 1
                size += 1
                j = g[j]
            lengths.append(size)
        return lengths


    def rank(g):
        return sum(j // 2 for j in cycles(g))


    def perm_hist(b, generators, order, profile=None):
        # Permutations in one coset are streamed with bytes.translate.
        identity = bytes(range(b))
        tabs = []
        for gen in generators:
            check(sorted(gen) == list(identity), 'invalid generator')
            tabs.append(bytes.maketrans(identity, bytes(gen)))
        # Enumerate the point stabilizer, then stream its cosets.
        trans = {0: identity}
        queue = deque([0])
        while queue:
            i = queue.popleft()
            for t in tabs:
                j = t[i]
                if j not in trans:
                    trans[j] = trans[i].translate(t)
                    queue.append(j)
        check(len(trans) == b, 'intransitive generator list')
        inverse = {i: bytes.maketrans(g, identity) for i, g in trans.items()}
        stab_gens = {g.translate(t).translate(inverse[t[i]])
                     for i, g in trans.items() for t in tabs} - {identity}
        # Avoid a redundant long generating set by adding its elements one at a time.
        stab = {identity}
        stab_tabs = []
        for s in sorted(stab_gens):
            if s in stab:
                continue
            stab_tabs.append(bytes.maketrans(identity, s))
            todo = deque(stab)
            while todo:
                g = todo.popleft()
                for t in stab_tabs:
                    h = g.translate(t)
                    if h not in stab:
                        stab.add(h)
                        todo.append(h)
        check(len(stab) * b == order, 'Schreier stabilizer order')
        hist = Counter()
        for g in trans.values():
            t = bytes.maketrans(identity, g)
            for h in stab:
                lengths = cycles(h.translate(t))
                hist[sum(j//2 for j in lengths)] += 1
                if profile is not None:
                    profile[tuple(sorted(j for j in lengths if j>1))] += 1
        return hist


    def fixed_ksubsets(part, power, k):
        if k == 1:
            return sum(t for t in part if power % t == 0)
        if k == 2:
            fixed = sum(t for t in part if power % t == 0)
            twocycles = sum(t // 2 for t in part if t // gcd(t, power) == 2)
            return comb(fixed, 2) + twocycles
        counts = [1] + [0] * k
        for t in part:
            g = gcd(t, power)
            length = t // g
            if length <= k:
                for _ in range(g):
                    for i in range(k, length - 1, -1):
                        counts[i] += counts[i - length]
        return counts[k]


    @lru_cache(None)
    def odd_divisors(n, bound):
        return tuple(i for i in range(1, min(bound, n) + 1, 2) if n % i == 0)


    def odd_cycle_counts(order, degree, fixed):
        counts = {}
        for j in odd_divisors(order, degree):
            remaining = fixed(j) - sum(k * n for k, n in counts.items() if j % k == 0)
            check(remaining >= 0 and remaining % j == 0, 'cycle inversion')
            if remaining:
                counts[j] = remaining // j
        return tuple(counts.items())


    @lru_cache(None)
    def twist_types(m, k, t):
        # Monodromy around a t-cycle on coordinates, acting on (k-subsets)^t.
        v = comb(m, k)
        result = Counter()
        for part in partitions(m):
            order = lcm(*part)
            def fix(j):
                h = gcd(t, j)
                return fixed_ksubsets(part, j // h, k)**h
            typ = odd_cycle_counts(t * order, v**t, fix)
            result[typ] += class_size(part) * factorial(m)**(t - 1)
        return tuple(result.items())


    def cartesian_odd(A, B):
        out = Counter()
        for u, n in A:
            for v, m in B:
                out[lcm(u, v)] += n * m * gcd(u, v)
        return tuple(sorted(out.items()))


    def wreath_hist(m, k, ell):
        b = comb(m, k)**ell
        hist = Counter()
        for top in partitions(ell):
            # Only the number of odd cycles is needed in the final factor.
            prefix = {((1, 1),): class_size(top)}
            for t in top[:-1]:
                nxt = Counter()
                for A, x in prefix.items():
                    for B, y in twist_types(m, k, t):
                        nxt[cartesian_odd(A, B)] += x * y
                prefix = nxt
            for A, x in prefix.items():
                for B, y in twist_types(m, k, top[-1]):
                    odd = sum(n * h * gcd(u, v) for u, n in A for v, h in B)
                    check((b - odd) % 2 == 0, 'odd-cycle parity')
                    hist[(b - odd) // 2] += x * y
        check(sum(hist.values()) == factorial(m)**ell * factorial(ell), 'wreath mass')
        check(hist[0] == 1, 'nonfaithful product action')
        return hist


    def poly_mul(a, b, p):
        c = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] = (c[i+j] + x*y) % p
        return tuple(c)


    def divisible(a, b, p):
        rem = list(a)
        for i in range(len(a) - len(b), -1, -1):
            c = rem[i + len(b) - 1]
            for j, v in enumerate(b):
                rem[i + j] = (rem[i + j] - c * v) % p
        return not any(rem[:len(b)-1])


    def irreducibles(p, d):
        pool = []
        for k in range(1, d + 1):
            for tail in product(range(p), repeat=k):
                if not tail[0]:
                    continue
                f = tail + (1,)
                if all(not divisible(f, h, p) for h in pool if 2*(len(h)-1) <= k):
                    pool.append(f)
        return pool


    def jordan_types(pool, remaining, start=0):
        if remaining == 0:
            yield ()
            return
        for i in range(start, len(pool)):
            f = pool[i]
            deg = len(f) - 1
            if deg > remaining:
                break
            for n in range(1, 1 + remaining // deg):
                for part in partitions(n):
                    for tail in jordan_types(pool, remaining - n*deg, i+1):
                        yield ((f, part),) + tail


    def centralizer(typ, p):
        result = F(1)
        for f, part in typ:
            q = p**(len(f) - 1)
            result *= q**sum(min(u, v) for u in part for v in part)
            for mult in Counter(part).values():
                result *= prod(1 - F(1, q**i) for i in range(1, mult+1))
        check(result.denominator == 1, 'nonintegral GL centralizer')
        return result.numerator


    def encode(vec, p):
        return sum(x * p**i for i, x in enumerate(vec))


    def canonical_map(typ, p):
        # Multiplication by X on direct summands F_p[X]/(f^s), in radix p.
        linear = [0]
        eigen1 = []
        determinant = 1
        for f, part in typ:
            for s in part:
                h = (1,)
                for _ in range(s):
                    h = poly_mul(h, f, p)
                size = len(h) - 1
                determinant = determinant * (-1)**size * h[0] % p
                offset = len(linear)
                if f == (p-1, 1):
                    eigen1.append((s, offset))
                block = []
                for j in range(p**size):
                    lead = j // p**(size-1)
                    shifted = (p*j) % p**size
                    block.append(encode([((shifted // p**i) - lead*c) % p
                                         for i, c in enumerate(h[:-1])], p))
                linear = [v + offset*w for w in block for v in linear]
        return linear, eigen1, determinant


    @lru_cache(None)
    def projective_labels(p, d):
        dim = p**d
        normalized = []
        for j in range(1, dim):
            v = [(j // p**i) % p for i in range(d)]
            u = pow(next(x for x in v if x), -1, p)
            normalized.append(encode([u*x % p for x in v], p))
        points = sorted(set(normalized))
        labels = {v: i for i, v in enumerate(points)}
        return points, [-1] + [labels[v] for v in normalized]


    @lru_cache(None)
    def linear_hists(p, d):
        b = p**d
        order = prod(b-p**i for i in range(d))
        points, labels = projective_labels(p, d)
        affine, special, projective = Counter(), Counter(), Counter()
        for typ in jordan_types(irreducibles(p, d), d):
            mass, remainder = divmod(order, centralizer(typ, p))
            check(not remainder, 'class size')
            action, blocks, det = canonical_map(typ, p)
            projective[rank([labels[action[j]] for j in points])] += mass
            choices = [(0, 1)]
            for s in sorted({size for size, _ in blocks}):
                offset = next(off for size, off in blocks if size == s)
                multiplicity = sum(size == s for size, _ in blocks)
                smaller = sum(size < s for size, _ in blocks)
                choices.append((offset, p**smaller * (p**multiplicity - 1)))
            for offset, ncosets in choices:
                g = action if offset == 0 else [
                    v + (1 if v // offset % p < p-1 else 1-p) * offset for v in action]
                r = rank(g)
                count = mass * ncosets * p**(d - len(blocks))
                affine[r] += count
                if det == 1:
                    special[r] += count
        check(sum(affine.values()) == b*order and affine[0] == 1, 'AGL mass')
        check(sum(special.values())*(p-1) == b*order, 'ASL mass')
        check(sum(projective.values()) == order and projective[0] == p-1, 'PGL mass')
        for r in projective:
            check(projective[r] % (p-1) == 0, 'scalar quotient')
            projective[r] //= p-1
        return affine, special, projective

    # PrimGrp 3.4.4. Named constructions or explicit group
    # generators are zero-based image lists in hexadecimal, one byte per point.
    CERTIFICATES = '''
5 1 5 0102030400
5 2 10 0102030400 0004030201
5 3 20 0102030400 0002040103
6 1 60 psl
6 2 120 pgl
7 1 7 01020304050600
7 2 14 01020304050600 00060504030201
7 3 21 01020304050600 00020406010305
7 4 42 01020304050600 00030602050104
7 5 168 03010200040605 02000106030504
8 1 56 0100030205040706 0203000106070405 0405060700010203 0002040603010705
8 2 168 0100030205040706 0203000106070405 0405060700010203 0002040603010705 0001040506070203
8 3 1344 alg
8 4 168 0102030405060007 0002040601030507 0706030205040100
8 5 336 alg
9 1 36 010200040503070806 030405060708000102 000306020508010407
9 2 72 010200040503070806 030405060708000102 000306020508010407 000102060708030405
9 3 72 010200040503070806 030405060708000102 000306020508010407 000804050106070302
9 4 72 010200040503070806 030405060708000102 000306040701080205
9 5 144 010200040503070806 030405060708000102 000102070806050304 000306040701080205
9 6 216 010200040503070806 030405060708000102 000306020508010407 000102040503080607
9 7 432 010200040503070806 030405060708000102 000306040701080205 000102040503080607
9 8 504 010203040506000708 070306010504020008 000605040302010807
9 9 1512 alg
10 1 60 04080701060500090302 00050406020103070908
10 2 120 04080701060500090302 07040108050209000603
10 3 360 01020004050307080609 00030602050801040709 09010206050403080700
10 4 720 01020004050307080609 00050708010304060209 09010206050403080700
10 5 720 01020004050307080609 00030602050801040709 00010206070803040509 09010206050403080700
10 6 720 01020004050307080609 00030602050801040709 00080405010607030209 09010206050403080700
10 7 1440 alg
11 1 11 0102030405060708090a00
11 2 22 0102030405060708090a00 000a090807060504030201
11 3 55 0102030405060708090a00 00040801050902060a0307
11 4 110 0102030405060708090a00 00020406080a0103050709
11 5 660 0403090100050a07080206 00010a0602070809030504
11 6 7920 alg
12 1 7920 040807010605000903020a0b 000504060201030709080a0b 0a060405020301070809000b 000405060102030708090b0a
12 2 95040 alg
12 3 660 0102030405060708090a000b 00040801050902060a03070b 0b0a05070802090304060100
12 4 1320 alg
13 1 13 0102030405060708090a0b0c00
13 2 26 0102030405060708090a0b0c00 000c0b0a090807060504030201
13 3 39 0102030405060708090a0b0c00 000306090c0205080b0104070a
13 4 52 0102030405060708090a0b0c00 0008030b060109040c07020a05
13 5 78 0102030405060708090a0b0c00 0004080c03070b02060a010509
13 6 156 0102030405060708090a0b0c00 00020406080a0c01030507090b
13 7 5616 alg
14 1 1092 psl
14 2 2184 alg
15 1 2520 03070b04000c08090d01050e0a0602 08050e060d00070b0409020a010c03
15 2 360 0e0805020b0904010c0a03000d0706 03070b04000c08090d01050e0a0602
15 3 720 0e0805020b0904010c0a03000d0706 060a0b0c0905000d0804010203070e
15 4 20160 alg
16 1 80 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 00020406080a0c0e0f0d0b0907050301
16 2 160 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 000204060f0d0b09010305070e0c0a08 000108090f0e070602030a0b0d0c0504
16 3 240 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 00020406080a0c0e090b0d0f01030507
16 4 288 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 00020301080a0b090c0e0f0d04060705 0004080c05010d090a0e02060f0b0703 00010203050407060a0b08090f0e0d0c
16 5 320 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 00020406080a0c0e0f0d0b0907050301 000104050f0e0b0a020306070d0c0908
16 6 480 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 00010405020306070f0e0b0a0d0c0908 0002080a06040e0c05070d0f03010b09
16 7 576 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 00020301080a0b090c0e0f0d04060705 0004080c05010d090a0e02060f0b0703 00010203050407060a0b08090f0e0d0c 00010302040507060c0d0f0e08090b0a
16 8 576 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 00020301080a0b090c0e0f0d04060705 0004080c05010d090a0e02060f0b0703 00010405030207060c0d08090f0e0b0a
16 9 960 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 00020406080a0c0e090b0d0f01030507 0001040509080d0c0f0e0b0a06070203
16 10 1152 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 00020301080a0b090c0e0f0d04060705 0004080c05010d090a0e02060f0b0703 00010203050407060a0b08090f0e0d0c 000104050203060708090c0d0a0b0e0f
16 11 322560 alg
16 12 5760 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 00020406080a0c0e090b0d0f01030507 000103020d0c0e0f08090b0a05040607
16 13 1920 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 000204060a080e0c090b0d0f03010705 0001080905040d0c02030a0b07060f0e
16 14 2880 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 0002080a0f0d070506040e0c090b0103 0004080c05010d090a0e02060f0b0703
16 15 960 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 0002080a090b01030d0f050704060c0e 00040f0b05010a0e03070c080602090d
16 16 11520 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 000204060e0c0a08030107050d0f090b 000108090f0e070602030a0b0d0c0504
16 17 5760 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 0002080a0c0e040605070d0f090b0103 00040c080501090d0b0f07030e0a0206
16 18 1920 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 00020406080a0c0e0f0d0b0907050301 00010203040506070f0e0d0c0b0a0908
16 19 960 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 00020406080a0c0e0f0d0b0907050301 000108090f0e070602030a0b0d0c0504
16 20 40320 010003020504070609080b0a0d0c0f0e 02030001060704050a0b08090e0f0c0d 04050607000102030c0d0e0f08090a0b 08090a0b0c0d0e0f0001020304050607 00020301080a0b090c0e0f0d04060705 000104050d0c0908020306070f0e0b0a
17 1 17 0102030405060708090a0b0c0d0e0f1000
17 2 34 0102030405060708090a0b0c0d0e0f1000 00100f0e0d0c0b0a090807060504030201
17 3 68 0102030405060708090a0b0c0d0e0f1000 000d0905010e0a06020f0b0703100c0804
17 4 136 0102030405060708090a0b0c0d0e0f1000 0009010a020b030c040d050e060f071008
17 5 272 0102030405060708090a0b0c0d0e0f1000 000306090c0f0104070a0d100205080b0e
17 6 4080 00010c0b0307100f090a060d0805020e04 08000d0b04020f070106030a10050c090e
17 7 8160 00010c0b0307100f090a060d0805020e04 08000d0b04020f070106030a10050c090e 00010b0504030e0708100d020f0a060c09
17 8 16320 alg
18 1 2448 psl
18 2 4896 alg
19 1 19 0102030405060708090a0b0c0d0e0f10111200
19 2 38 0102030405060708090a0b0c0d0e0f10111200 001211100f0e0d0c0b0a090807060504030201
19 3 57 0102030405060708090a0b0c0d0e0f10111200 00070e020910040b12060d01080f030a11050c
19 4 114 0102030405060708090a0b0c0d0e0f10111200 000810050d020a12070f040c010911060e030b
19 5 171 0102030405060708090a0b0c0d0e0f10111200 0004080c100105090d1102060a0e1203070b0f
19 6 342 0102030405060708090a0b0c0d0e0f10111200 00020406080a0c0e101201030507090b0d0f11
20 1 3420 psl
20 2 6840 pgl
21 1 336 010005030402060e0c0d0b0a080907131411120f10 12140e130d0c100708090f110504020a060b000301 060708090a000b0c0d0e010f101102121303140405
21 2 2520 060708090a000b0c0d0e010f101102121303140405 00010205030406070a08090b0e0c0d110f10131412
21 3 5040 alg
21 4 20160 060708090a000b0c0d0e010f101102121303140405 000d06140a080b0104030f0c121109050e13020710
21 5 40320 060708090a000b0c0d0e010f101102121303140405 000d06140a080b0104030f0c121109050e13020710 00090c0a1105060e1001030b0213070f0804120d14
21 6 60480 060708090a000b0c0d0e010f101102121303140405 000d06140a080b0104030f0c121109050e13020710 000912130d0106071005040b020a0e0f14030c1108
21 7 120960 alg
22 1 443520 alg
22 2 887040 alg
23 1 23 0102030405060708090a0b0c0d0e0f1011121314151600
23 2 46 0102030405060708090a0b0c0d0e0f1011121314151600 00161514131211100f0e0d0c0b0a090807060504030201
23 3 253 0102030405060708090a0b0c0d0e0f1011121314151600 00020406080a0c0e1012141601030507090b0d0f111315
23 4 506 0102030405060708090a0b0c0d0e0f1011121314151600 00050a0f1402070c111604090e1301060b101503080d12
23 5 10200960 alg
24 1 244823040 alg
24 2 6072 0102030405060708090a0b0c0d0e0f101112131415160017 00020406080a0c0e1012141601030507090b0d0f11131517 17160b0f1109130d14051002150712030a040e06080c0100
24 3 12144 0102030405060708090a0b0c0d0e0f101112131415160017 00050a0f1402070c111604090e1301060b101503080d1217 17160b0f1109130d14051002150712030a040e06080c0100
25 1 75 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f141804090e13121703080d0c11160207060b101501
25 2 150 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f141804090e13121703080d0c11160207060b101501 0001020304181415161712130f10110c0d0e0a0b0607080905
25 3 150 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f141804090e13121703080d0c11160207060b101501 000403020114181716150f131211100a0e0d0c0b0509080706
25 4 200 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f1404090e131803080d121702070c111601060b1015 000a14050f020c160711040e180913010b150610030d170812
25 5 200 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f1404090e131803080d121702070c111601060b1015 000102030414151617180f101112130a0b0c0d0e0506070809
25 6 200 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f1403080d121701060b101504090e131802070c1116
25 7 300 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f141804090e13121703080d0c11160207060b101501 000403020114181716150f131211100a0e0d0c0b0509080706 0001020304181415161712130f10110c0d0e0a0b0607080905
25 8 300 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f141804090e13121703080d0c11160207060b101501 000f05140a031208170d011006150b041309180e021107160c
25 9 300 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f141804090e13121703080d0c11160207060b101501 00030104020f12101311050806090714171518160a0d0b0e0c
25 10 400 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 000102030414151617180f101112130a0b0c0d0e0506070809 00050a0f1403080d121701060b101504090e131802070c1116
25 11 400 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f1401060b101502070c111603080d121704090e1318 000102030414151617180f101112130a0b0c0d0e0506070809 00030104020f12101311050806090714171518160a0d0b0e0c
25 12 600 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f141804090e13121703080d0c11160207060b101501 000e1707100811010a180b1409120213030c150516060f040d
25 13 600 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f141804090e13121703080d0c11160207060b101501 0001020304181415161712130f10110c0d0e0a0b0607080905 00030104020f12101311050806090714171518160a0d0b0e0c
25 14 600 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f141804090e13121703080d0c11160207060b101501 0016130b08100d050218070415120a170f0c09010e06031411
25 15 600 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f141804090e13121703080d0c11160207060b101501 000a14050f160711020c13040e18090b150610010812030d17
25 16 800 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f1403080d121701060b101504090e131802070c1116 00010203040a0b0c0d0e141516171805060708090f10111213
25 17 1200 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f141804090e13121703080d0c11160207060b101501 0001020304181415161712130f10110c0d0e0a0b0607080905 0016130b08100d050218070415120a170f0c09010e06031411
25 18 1200 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f141804090e13121703080d0c11160207060b101501 000a14050f160711020c13040e18090b150610010812030d17 00020401030a0c0e0b0d141618151705070906080f11131012
25 19 2400 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f141804090e13121703080d0c11160207060b101501 000a14050f160711020c13040e18090b150610010812030d17 001007170e160d040f061305150c030b0212091408180a0111
25 20 3000 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f141804090e13121703080d0c11160207060b101501 00140f0a0515100b0601110c0702160d08031712090418130e
25 21 6000 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f141804090e13121703080d0c11160207060b101501 0001020304181415161712130f10110c0d0e0a0b0607080905 000d1509110613020a170c1408100412010e160518070f030b
25 22 12000 010203040006070809050b0c0d0e0a101112130f1516171814 05060708090a0b0c0d0e0f1011121314151617180001020304 00050a0f141804090e13121703080d0c11160207060b101501 00010203040d0e0a0b0c151617181409050607081112130f10 000d1509110613020a170c1408100412010e160518070f030b
25 23 7200 00050a0f1401060b101502070c111603080d121704090e1318 05060809070a0b0d0e0c0f1012131114151718160001030402 01020304000607080905101112130f15161718140b0c0d0e0a
25 24 14400 00050a0f1401060b101502070c111603080d121704090e1318 05060809070a0b0d0e0c0f1012131114151718160001030402 01020304000607080905101112130f15161718140b0c0d0e0a 000102040305060709080a0b0c0e0d14151618170f10111312
25 25 14400 05060809070a0b0d0e0c0f1012131114151718160001030402 01020304000607080905101112130f15161718140b0c0d0e0a 00050a140f01060b151002070c161103080d171204090e1813
25 26 28800 alg
26 1 7800 00050a0f141804090e13121703080d0c11160207060b10150119 010203040006070809050b0c0d0e0a101112130f151617181419 00030104020f12101311050806090714171518160a0d0b0e0c19 190402030106050d130e12160f07090c15170a0818100b111400
26 2 15600 00050a0f141804090e13121703080d0c11160207060b10150119 010203040006070809050b0c0d0e0a101112130f151617181419 0016130b08100d050218070415120a170f0c09010e0603141119 190402030106050d130e12160f07090c15170a0818100b111400
26 3 15600 00050a0f141804090e13121703080d0c11160207060b10150119 010203040006070809050b0c0d0e0a101112130f151617181419 00050a0f1401060b101502070c111603080d121704090e131819 00030104020f12101311050806090714171518160a0d0b0e0c19 190402030106050d130e12160f07090c15170a0818100b111400
26 4 15600 00050a0f141804090e13121703080d0c11160207060b10150119 010203040006070809050b0c0d0e0a101112130f151617181419 000e1707100811010a180b1409120213030c150516060f040d19 190402030106050d130e12160f07090c15170a0818100b111400
26 5 31200 00050a0f141804090e13121703080d0c11160207060b10150119 010203040006070809050b0c0d0e0a101112130f151617181419 00050a0f1401060b101502070c111603080d121704090e131819 0016130b08100d050218070415120a170f0c09010e0603141119 190402030106050d130e12160f07090c15170a0818100b111400
27 1 324 0102000405030708060a0b090d0e0c10110f131412161715191a18 0304050607080001020c0d0e0f1011090a0b15161718191a121314 090a0b0c0d0e0f101112131415161718191a000102030405060708 000102090a0b1213141a1819080607110f100d0e0c161715040503 0003060104070205081a14171812151913160d100a0e110b0c0f09
27 2 351 0102000405030708060a0b090d0e0c10110f131412161715191a18 0304050607080001020c0d0e0f1011090a0b15161718191a121314 090a0b0c0d0e0f101112131415161718191a000102030405060708 000306090c0f121518191316070104100a0d0e110b171a14050802
27 3 648 0102000405030708060a0b090d0e0c10110f131412161715191a18 0304050607080001020c0d0e0f1011090a0b15161718191a121314 090a0b0c0d0e0f101112131415161718191a000102030405060708 000102090a0b1213141a1819080607110f100d0e0c161715040503 0003060104070205081a14171812151913160d100a0e110b0c0f09 000603020805010704121815141a17131916090f0c0b110e0a100d
27 4 648 0102000405030708060a0b090d0e0c10110f131412161715191a18 0304050607080001020c0d0e0f1011090a0b15161718191a121314 090a0b0c0d0e0f101112131415161718191a000102030405060708 000306090c0f1215180104070a0d101316190205080b0e1114171a 00010206070803040512131418191a151617090a0b0f10110c0d0e 000102060708030405090a0b0f10110c0d0e12131418191a151617
27 5 648 0102000405030708060a0b090d0e0c10110f131412161715191a18 0304050607080001020c0d0e0f1011090a0b15161718191a121314 090a0b0c0d0e0f101112131415161718191a000102030405060708 000102090a0b1213141a1819080607110f100d0e0c161715040503 000306090c0f1215181a1417080205110b0e0d100a161913040701
27 6 702 0102000405030708060a0b090d0e0c10110f131412161715191a18 0304050607080001020c0d0e0f1011090a0b15161718191a121314 090a0b0c0d0e0f101112131415161718191a000102030405060708 000306090c0f121518191316070104100a0d0e110b171a14050802 000201060807030504121413181a19151716090b0a0f11100c0e0d
27 7 1053 0102000405030708060a0b090d0e0c10110f131412161715191a18 0304050607080001020c0d0e0f1011090a0b15161718191a121314 090a0b0c0d0e0f101112131415161718191a000102030405060708 000306090c0f121518191316070104100a0d0e110b171a14050802 0001020a0b0914121318191a070806110f100c0d0e161715050304
27 8 1296 0102000405030708060a0b090d0e0c10110f131412161715191a18 0304050607080001020c0d0e0f1011090a0b15161718191a121314 090a0b0c0d0e0f101112131415161718191a000102030405060708 000102110f101617150607080e0c0d1314120304050b090a191a18 000306110b0e161913020508100a0d1518120104070f090c171a14 00091216040d111a08010a1317050e0f1806020b1415030c101907
27 9 2106 0102000405030708060a0b090d0e0c10110f131412161715191a18 0304050607080001020c0d0e0f1011090a0b15161718191a121314 090a0b0c0d0e0f101112131415161718191a000102030405060708 000306090c0f121518191316070104100a0d0e110b171a14050802 0002010e0d0c19181a070608090b0a171615050403100f11121413
27 10 151632 linear
27 11 303264 alg
27 12 25920 00030405060708090a01020b13140c150d0e16170f101811191a12 0b011203161a09190705180c0d0e00020f10110413141506080a17
27 13 51840 alg
28 1 336 0708090a0b000c0d0e0f10011112131402151617031819041a051b06 1b15111a180c06141019170b050d131208020f0e0701160a04090300 05040302010006191714100b1b16130f0a1a120e09180d081507110c
28 2 504 0007151b140a120e1a021808060f0111160d0c031909171005040b13 0102030405060008090a0b0c0d070f10111213140e161718191a1b15
28 3 1512 0007151b140a120e1a021808060f0111160d0c031909171005040b13 0102030405060008090a0b0c0d070f10111213140e161718191a1b15 000204060103051517191b16181a090b0d080a0c07140f11130e1012
28 4 6048 0302000114120f190e1518130c1a040a171109070805160d060b101b 060704050a0b080900010203110c161b100d171a130e1518120f1419
28 5 12096 0302000114120f190e1518130c1a040a171109070805160d060b101b 060704050a0b080900010203110c161b100d171a130e1518120f1419 02030001060704050a0b08090c0d0f0e1011131218191b1a14151716
28 6 1451520 alg
28 7 20160 0708090a0b000c0d0e0f10011112131402151617031819041a051b06 000102030604050708090c0a0b0d0e110f10121513141816171a1b19
28 8 40320 0708090a0b000c0d0e0f10011112131402151617031819041a051b06 000103020506040709080b0c0a0e0d10110f121718161415131b191a
28 9 9828 0102000405030708060a0b090d0e0c10110f131412161715191a181b 000306090c0f121518191316070104100a0d0e110b171a140508021b 1b02011a0a150d0f14160419100613070c12110e08050918170b0300
28 10 19656 0102000405030708060a0b090d0e0c10110f131412161715191a181b 000306090c0f121518191316070104100a0d0e110b171a140508021b 000201060807030504121413181a19151716090b0a0f11100c0e0d1b 1b02011a0a150d0f14160419100613070c12110e08050918170b0300
28 11 29484 0102000405030708060a0b090d0e0c10110f131412161715191a181b 000306090c0f121518191316070104100a0d0e110b171a140508021b 0001020a0b0914121318191a070806110f100c0d0e1617150503041b 1b02011a0a150d0f14160419100613070c12110e08050918170b0300
28 12 58968 0102000405030708060a0b090d0e0c10110f131412161715191a181b 000306090c0f121518191316070104100a0d0e110b171a140508021b 0002010e0d0c19181a070608090b0a171615050403100f111214131b 1b02011a0a150d0f14160419100613070c12110e08050918170b0300
29 1 29 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c00
29 2 58 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c00 001c1b1a191817161514131211100f0e0d0c0b0a090807060504030201
29 3 116 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c00 000c180713020e1a091504101c0b170612010d190814030f1b0a160511
29 4 203 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c00 00100313061609190c1c0f0212051508180b1b0e0111041407170a1a0d
29 5 406 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c00 0004080c1014181c03070b0f13171b02060a0e12161a0105090d111519
29 6 812 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c00 00020406080a0c0e10121416181a1c01030507090b0d0f11131517191b
30 1 12180 psl
30 2 24360 pgl
31 1 31 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e00
31 2 62 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e00 001e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201
31 3 93 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e00 0019130d07011a140e08021b150f09031c16100a041d17110b051e18120c06
31 4 155 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e00 00100111021203130414051506160717081809190a1a0b1b0c1c0d1d0e1e0f
31 5 186 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e00 001a15100b06011b16110c07021c17120d08031d18130e09041e19140f0a05
31 6 310 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e00 001b17130f0b07031e1a16120e0a06021d1915110d0905011c1814100c0804
31 7 465 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e00 0009121b050e17010a131c060f18020b141d071019030c151e08111a040d16
31 8 930 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e00 000306090c0f1215181b1e0205080b0e1114171a1d0104070a0d101316191c
31 9 372000 linear
31 10 9999360 alg
32 1 992 010003020504070609080b0a0d0c0f0e111013121514171619181b1a1d1c1f1e 02030001060704050a0b08090e0f0c0d12131011161714151a1b18191e1f1c1d 04050607000102030c0d0e0f08090a0b14151617101112131c1d1e1f18191a1b 08090a0b0c0d0e0f000102030405060718191a1b1c1d1e1f1011121314151617 101112131415161718191a1b1c1d1e1f000102030405060708090a0b0c0d0e0f 00020406080a0c0e10121416181a1c1e050701030d0f090b151711131d1f191b
32 2 4960 010003020504070609080b0a0d0c0f0e111013121514171619181b1a1d1c1f1e 02030001060704050a0b08090e0f0c0d12131011161714151a1b18191e1f1c1d 04050607000102030c0d0e0f08090a0b14151617101112131c1d1e1f18191a1b 08090a0b0c0d0e0f000102030405060718191a1b1c1d1e1f1011121314151617 101112131415161718191a1b1c1d1e1f000102030405060708090a0b0c0d0e0f 0002040610121416181a1c1e080a0c0e1b191f1d0b090f0d0301070513111715 0001080902030a0b15141d1c17161f1e181910111a1b12130d0c05040f0e0706
32 3 319979520 alg
32 4 14880 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e001f 0009121b050e17010a131c060f18020b141d071019030c151e08111a040d161f 1f1e0f0a170605161b18030e12130b021d140c0d111c0704091a190815100100
32 5 29760 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e001f 000306090c0f1215181b1e0205080b0e1114171a1d0104070a0d101316191c1f 1f1e0f0a170605161b18030e12130b021d140c0d111c0704091a190815100100
33 2 163680 0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e001f20 00100111021203130414051506160717081809190a1a0b1b0c1c0d1d0e1e0f1f20 1f12051d0a021b1614100413170e0d18091e010b0819070c0f151c061a03110020 001e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201201f
35 1 20160 01030507090b0d02060e0f00101112130a17181a19040c1b1c1f1621151e202214081d 0205060301040007090b0d080a0c0e11151419130f1610121e1720181a221b1d1c211f
35 2 40320 01030507090b0d02060e0f00101112130a17181a19040c1b1c1f1621151e202214081d 02010003050406070b090d080c0a0e0f16141713111510121e191c1b1a1d182220211f
36 8 25920 00020407090b0c0e0d1113101612191b18011a0f1f05171c151d1e2106030822230a2014 010305070a060d0f1012140c13181a00111b1d171f200e1e0219211c08150b2209230416
36 9 51840 00020407090b0c0e0d1113101612191b18011a0f1f05171c151d1e2106030822230a2014 010305070a060d0f1012140c13181a00111b1d171f200e1e0219211c08150b2209230416 000106080405020703090a15170e0d100f1c1e13140b160c21191a1b111d122220181f23
36 10 1451520 01030507090b0d02060e0f00101112130a17181a19040c1b1c1f1621151e202214081d23 02010003050406070b090d080c0a0e0f16141713111510121e191c1b1a1d182220211f23 23010216041306070f140a0b12190e0810110c0509150317210d1d1b1c1a1e201f182200'''

    # Degree, counts affine / product action, then id,order,transitivity,
    # number of orbits on ordered distinct pairs for each residual record.
    CATALOGUE = '''
33 0 0 1,32736,3,1 2,163680,3,1
35 0 0 1,20160,1,2 2,40320,1,2 3,2520,1,3 4,5040,1,3
36 0 8 1,504,1,4 2,1512,1,2 3,720,1,3 4,720,1,4 5,1440,1,3 6,6048,1,3 7,12096,1,2 8,25920,1,2 9,51840,1,2 10,1451520,2,1 11,181440,1,2 12,362880,1,2
37 9 0
38 0 0 1,25308,2,1 2,50616,3,1
40 0 0 1,25920,1,2 2,51840,1,2 3,25920,1,2 4,51840,1,2 5,6065280,2,1 6,12130560,2,1
41 8 0
42 0 0 1,34440,2,1 2,68880,3,1
43 8 0
44 0 0 1,39732,2,1 2,79464,3,1
45 0 0 1,720,1,5 2,720,1,4 3,1440,1,4 4,25920,1,2 5,51840,1,2 6,1814400,1,2 7,3628800,1,2
47 4 0
48 0 0 1,51888,2,1 2,103776,3,1
49 33 5
50 0 0 1,126000,1,2 2,252000,1,2 3,58800,2,1 4,117600,3,1 5,117600,2,1 6,117600,3,1 7,235200,3,1
52 0 0 1,11232,1,3
53 6 0
54 0 0 1,74412,2,1 2,148824,3,1
55 0 0 1,660,1,8 2,1320,1,5 3,1320,1,5 4,7920,1,2 5,19958400,1,2 6,39916800,1,2
56 0 0 1,20160,1,2 2,40320,1,2 3,40320,1,2 4,40320,1,2 5,80640,1,2 6,20160,1,3 7,40320,1,3
57 0 0 1,3420,1,3 2,1876896,2,1 3,5630688,2,1
59 4 0
60 0 0 1,3600,1,4 2,7200,1,3 3,7200,1,3 4,7200,1,4 5,14400,1,3 6,102660,2,1 7,205320,3,1
61 12 0
62 0 0 1,113460,2,1 2,226920,3,1
63 0 0 1,6048,1,3 2,12096,1,3 3,6048,1,4 4,12096,1,3 5,1451520,1,2 6,20158709760,2,1
64 64 8
65 0 0 1,7800,1,3 2,15600,1,3 3,62400,2,1 4,124800,2,1 5,249600,2,1 6,29120,2,1 7,87360,2,1 8,262080,3,1 9,524160,3,1 10,786240,3,1 11,1572480,3,1
66 0 0 1,1320,1,6 2,7920,1,3 3,95040,1,2 4,239500800,1,2 5,479001600,1,2
67 8 0
68 0 0 1,4080,1,4 2,8160,1,4 3,16320,1,3 4,150348,2,1 5,300696,3,1
71 8 0
72 0 0 1,178920,2,1 2,357840,3,1
73 12 0 13,16482816,2,1 14,49448448,2,1
74 0 0 1,194472,2,1 2,388944,3,1
77 0 0 1,443520,1,2 2,887040,1,2
78 0 0 1,1092,1,8 2,2184,1,6 3,3113510400,1,2 4,6227020800,1,2
79 8 0
80 0 0 1,246480,2,1 2,492960,3,1
81 145 8
82 0 0 1,265680,2,1 2,531360,2,1 3,531360,3,1 4,531360,3,1 5,1062720,3,1 6,1062720,2,1 7,1062720,3,1 8,2125440,3,1
83 4 0
84 0 0 1,181440,1,3 2,362880,1,3 3,285852,2,1 4,571704,3,1
85 0 0 1,979200,1,2 2,1958400,1,2 3,987033600,2,1 4,1974067200,2,1
89 8 0
90 0 0 1,352440,2,1 2,704880,3,1
91 0 0 1,1092,1,11 2,2184,1,7 3,1092,1,10 4,2184,1,7 5,43589145600,1,2 6,87178291200,1,2 7,42456960,2,1 8,84913920,2,1
97 12 0
98 0 0 1,456288,2,1 2,912576,3,1
100 0 32 1,604800,1,2 2,1209600,1,2 3,44352000,1,2 4,88704000,1,2
101 9 0
102 0 0 1,2448,1,7 2,515100,2,1 3,1030200,3,1
103 8 0
104 0 0 1,546312,2,1 2,1092624,3,1
105 0 0 1,40320,1,3 2,40320,1,3 3,80640,1,3 4,120960,1,3 5,120960,1,3 6,241920,1,3 7,40320,1,4 8,653837184000,1,2 9,1307674368000,1,2
107 4 0
108 0 0 1,612468,2,1 2,1224936,3,1
109 12 0
110 0 0 1,647460,2,1 2,1294920,3,1
112 0 0 1,3265920,1,2 2,6531840,1,2 3,6531840,1,2 4,6531840,1,2 5,13063680,1,2 6,13063680,1,2 7,13063680,1,2 8,26127360,1,2
113 10 0
114 0 0 1,721392,2,1 2,1442784,3,1
117 0 0 1,11232,1,5 2,6065280,1,2 3,12130560,1,2
119 0 0 1,197406720,1,2 2,394813440,1,2
120 0 0 1,5040,1,6 2,181440,1,2 3,4080,1,7 4,8160,1,5 5,16320,1,3 6,20160,1,3 7,40320,1,3 8,40320,1,3 9,40320,1,3 10,80640,1,3 11,40320,1,4 12,979200,1,2 13,1958400,1,2 14,1451520,1,2 15,47377612800,2,1 16,174182400,1,2 17,348364800,1,2 18,1814400,1,3 19,3628800,1,3 20,10461394944000,1,2 21,20922789888000,1,2
121 48 6 49,237783237120,2,1
122 0 0 1,885720,2,1 2,1771440,3,1 3,1771440,2,1 4,1771440,3,1 5,3542880,3,1
125 33 10
126 0 0 1,1814400,1,2 2,3628800,1,2 3,126000,2,1 4,252000,2,1 5,378000,2,1 6,756000,2,1 7,3265920,1,2 8,6531840,1,2 9,6531840,1,2 10,6531840,1,2 11,13063680,1,2 12,181440,1,4 13,362880,1,4 14,976500,2,1 15,1953000,3,1 16,2929500,2,1 17,5859000,3,1
127 12 0 13,163849992929280,2,1
128 3 0 4,1024128,2,1 5,2048256,3,1
129 0 0 1,2097024,3,1 2,14679168,3,1
130 0 0 1,6065280,1,2 2,12130560,1,2 3,12130560,1,2 4,12130560,1,2 5,24261120,1,2
131 8 0
132 0 0 1,1123980,2,1 2,2247960,3,1
133 0 0 1,212427600,2,1
135 0 0 1,1451520,1,3 2,174182400,1,2 3,348364800,1,2
136 0 0 1,2448,1,11 2,4896,1,8 3,4080,1,8 4,8160,1,6 5,16320,1,4 6,47377612800,2,1 7,979200,1,2 8,1958400,1,2 9,197406720,1,2 10,394813440,1,2 11,177843714048000,1,2 12,355687428096000,1,2
137 8 0
138 0 0 1,1285608,2,1 2,2571216,3,1
139 8 0
140 0 0 1,1342740,2,1 2,2685480,3,1
144 0 10 1,5616,1,7 2,11232,1,5 3,95040,1,4 4,190080,1,3 5,190080,1,3
149 6 0
150 0 0 1,1653900,2,1 2,3307800,3,1
151 12 0
152 0 0 1,1721400,2,1 2,3442800,3,1
153 0 0 1,2448,1,14 2,4896,1,9 3,3201186852864000,1,2 4,6402373705728000,1,2
155 0 0 1,9999360,1,2
156 0 0 1,4680000,1,2 2,9360000,1,2 3,4680000,1,2 4,9360000,1,2 5,7254000000,2,1 6,14508000000,2,1 7,29016000000,2,1
157 12 0
158 0 0 1,1934868,2,1 2,3869736,3,1
162 0 0 1,3265920,1,2 2,6531840,1,2 3,6531840,1,2 4,6531840,1,2 5,13063680,1,2
163 10 0
164 0 0 1,2165292,2,1 2,4330584,3,1
165 0 0 1,13685760,1,2 2,27371520,1,2 3,7920,1,7 4,19958400,1,3 5,39916800,1,3
167 4 0
168 0 0 1,28224,1,5 2,56448,1,4 3,56448,1,4 4,56448,1,5 5,112896,1,4 6,2328648,2,1 7,4657296,3,1
169 68 5
170 0 0 1,2413320,2,1 2,4826640,3,1 3,4826640,2,1 4,4826640,3,1 5,9653280,3,1
171 0 0 1,3420,1,14 2,6840,1,9 3,60822550204416000,1,2 4,121645100408832000,1,2
173 6 0
174 0 0 1,2588772,2,1 2,5177544,3,1
175 0 0 1,58800,1,4 2,117600,1,4 3,126000,1,3 4,252000,1,3
176 0 0 1,13685760,1,2 2,27371520,1,2 3,443520,1,2 4,44352000,2,1
179 4 0
180 0 0 1,2867580,2,1 2,5735160,3,1
181 18 0
182 0 0 1,2964780,2,1 2,5929560,3,1
183 0 0 1,270178272,2,1 2,810534816,2,1
186 0 0 1,744000,1,3
190 0 0 1,3420,1,15 2,6840,1,10 3,1216451004088320000,1,2 4,2432902008176640000,1,2
191 8 0
192 0 0 1,3483840,2,1 2,6967680,3,1
193 14 0
194 0 0 1,3594432,2,1 2,7188864,3,1
196 0 8
197 9 0
198 0 0 1,3822588,2,1 2,7645176,3,1
199 12 0
200 0 0 1,3940200,2,1 2,7880400,3,1
203 0 0 1,12180,1,7
208 0 0 1,62400,1,4 2,124800,1,4 3,249600,1,3
210 0 0 1,1814400,1,4 2,3628800,1,4 3,25545471085854720000,1,2 4,51090942171709440000,1,2
211 16 0
212 0 0 1,4696860,2,1 2,9393720,3,1
216 0 20
220 0 0 1,95040,1,4 2,239500800,1,3 3,479001600,1,3
223 8 0
224 0 0 1,5544672,2,1 2,11089344,3,1
225 0 10
227 4 0
228 0 0 1,5848428,2,1 2,11696856,3,1
229 12 0
230 0 0 1,6004380,2,1 2,12008760,3,1
231 0 0 1,443520,1,3 2,887040,1,3 3,562000363888803840000,1,2 4,1124000727777607680000,1,2
233 8 0
234 0 0 1,5616,1,17 2,11232,1,11 3,6324552,2,1 4,12649104,3,1
239 8 0
240 0 0 1,6825840,2,1 2,13651680,3,1
241 20 0
242 0 0 1,6998640,2,1 2,13997280,3,1
243 34 0
244 0 0 1,7174332,2,1 2,14348664,3,1 3,35871660,2,1 4,71743320,3,1
248 0 0 1,14880,1,8
251 8 0
252 0 0 1,7906500,2,1 2,15813000,3,1
253 0 0 1,6072,1,17 2,12144,1,11 3,6072,1,15 4,10200960,1,2 5,10200960,1,2 6,12926008369442488320000,1,2 7,25852016738884976640000,1,2
255 0 0 1,47377612800,1,2 2,5348063769211699200,2,1
256 238 4
257 9 0 1,16776960,3,1 2,33553920,3,1 3,67107840,3,1 4,134215680,3,1
258 0 0 1,8487168,2,1 2,16974336,3,1
263 4 0
264 0 0 1,9095592,2,1 2,18191184,3,1
266 0 0 1,175560,1,4
269 6 0
270 0 0 1,9732420,2,1 2,19464840,3,1
271 16 0
272 0 0 1,9951120,2,1 2,19902240,3,1
273 0 0 1,1425715200,2,1 2,2851430400,2,1 3,4277145600,2,1 4,5702860800,2,1 5,8554291200,2,1 6,17108582400,2,1
275 0 0 1,898128000,1,2 2,1796256000,1,2
276 0 0 1,6072,1,18 2,12144,1,12 3,495766656000,2,1 4,244823040,1,2 5,310224200866619719680000,1,2 6,620448401733239439360000,1,2
277 12 0
278 0 0 1,10626828,2,1 2,21253656,3,1
280 0 0 1,181440,1,4 2,362880,1,4 3,20160,1,7 4,40320,1,5 5,40320,1,6 6,40320,1,6 7,60480,1,5 8,80640,1,5 9,120960,1,4 10,120960,1,5 11,120960,1,4 12,241920,1,4 13,3265920,1,2 14,6531840,1,2 15,6531840,1,2 16,6531840,1,2 17,13063680,1,2 18,13063680,1,2 19,13063680,1,2 20,26127360,1,2 21,604800,1,3 22,1209600,1,3
281 16 0
282 0 0 1,11093880,2,1 2,22187760,3,1
283 8 0
284 0 0 1,11332452,2,1 2,22664904,3,1
285 0 0 1,6840,1,17
286 0 0 1,3113510400,1,3 2,6227020800,1,3
289 80 15
290 0 0 1,12068640,2,1 2,24137280,3,1 3,24137280,2,1 4,24137280,3,1 5,48274560,3,1
293 6 0
294 0 0 1,12576732,2,1 2,25153464,3,1
297 0 0 1,13685760,1,2 2,27371520,1,2
300 0 0 1,7800,1,17 2,15600,1,10 3,15600,1,11 4,15600,1,12 5,31200,1,8 6,4680000,1,3 7,9360000,1,3 8,7755605021665492992000000,1,2 9,15511210043330985984000000,1,2
307 12 0 1,6950204928,2,1
308 0 0 1,14467068,2,1 2,28934136,3,1
311 8 0
312 0 0 1,15039960,2,1 2,30079920,3,1
313 16 0
314 0 0 1,15331992,2,1 2,30663984,3,1
315 0 0 1,1451520,1,4 2,604800,1,5 3,1209600,1,4
317 6 0
318 0 0 1,15927348,2,1 2,31854696,3,1
324 0 8
325 0 0 1,4680000,1,3 2,9360000,1,3 3,1018368000,1,2 4,2036736000,1,2 5,4073472000,1,2 6,7800,1,20 7,15600,1,10 8,15600,1,15 9,15600,1,13 10,31200,1,9 11,201645730563302817792000000,1,2 12,403291461126605635584000000,1,2
330 0 0 1,443520,1,4 2,887040,1,4 3,19958400,1,4 4,39916800,1,4
331 16 0
332 0 0 1,18132180,2,1 2,36264360,3,1
336 0 0 1,40320,1,7 2,40320,1,7 3,80640,1,6 4,120960,1,6 5,120960,1,5 6,241920,1,5 7,1451520,1,4
337 20 0
338 0 0 1,19136208,2,1 2,38272416,3,1
341 0 0 1,258492255436800,2,1 2,516984510873600,2,1
343 76 12
344 0 0 1,5663616,2,1 2,11327232,2,1 3,20176632,2,1 4,40353264,3,1 5,60529896,2,1 6,121059792,3,1
347 4 0
348 0 0 1,20890788,2,1 2,41781576,3,1
349 12 0
350 0 0 1,21254100,2,1 2,42508200,3,1
351 0 0 1,9828,1,20 2,19656,1,13 3,29484,1,8 4,58968,1,5 5,4585351680,1,2 6,9170703360,1,2 7,4245696,1,2 8,5444434725209176080384000000,1,2 9,10888869450418352160768000000,1,2
353 12 0
354 0 0 1,21993312,2,1 2,43986624,3,1
357 0 0 1,987033600,1,2 2,1974067200,1,2 3,1974067200,1,2 4,1974067200,1,2 5,3948134400,1,2
359 4 0
360 0 0 1,129600,1,6 2,259200,1,5 3,259200,1,5 4,259200,1,4 5,259200,1,5 6,259200,1,6 7,259200,1,4 8,259200,1,5 9,518400,1,4 10,518400,1,4 11,518400,1,5 12,518400,1,4 13,518400,1,5 14,518400,1,4 15,518400,1,4 16,1036800,1,4 17,23133960,2,1 18,46267920,3,1
361 86 4
362 0 0 1,23522760,2,1 2,47045520,3,1 3,47045520,2,1 4,47045520,3,1 5,94091040,3,1
364 0 0 1,4585351680,1,2 2,9170703360,1,2 3,4585351680,1,2 4,9170703360,1,2 5,4245696,1,3 6,43589145600,1,3 7,87178291200,1,3 8,21032402889738240,2,1 9,42064805779476480,2,1
367 8 0
368 0 0 1,24715248,2,1 2,49430496,3,1
369 0 0 1,265680,1,5 2,531360,1,5 3,1062720,1,4
373 12 0
374 0 0 1,25947372,2,1 2,51894744,3,1
378 0 0 1,9828,1,21 2,19656,1,14 3,29484,1,9 4,58968,1,6 5,4585351680,1,2 6,9170703360,1,2 7,4245696,1,3 8,152444172305856930250752000000,1,2 9,304888344611713860501504000000,1,2
379 16 0
380 0 0 1,27219780,2,1 2,54439560,3,1
381 0 0 1,5644682640,2,1 2,16934047920,2,1
383 4 0
384 0 0 1,28090752,2,1 2,56181504,3,1
389 6 0
390 0 0 1,29431740,2,1 2,58863480,3,1
396 0 0 1,95040,1,9 2,190080,1,6
397 18 0
398 0 0 1,31285188,2,1 2,62570376,3,1
400 0 8 1,138297600,1,2 2,276595200,1,2 3,138297600,1,2 4,276595200,1,2 5,2317591180800,2,1 6,4635182361600,2,1
401 15 0
402 0 0 1,32240400,2,1 2,64480800,3,1
406 0 0 1,12180,1,20 2,24360,1,14 3,4420880996869850977271808000000,1,2 4,8841761993739701954543616000000,1,2
409 16 0
410 0 0 1,34208760,2,1 2,68417520,3,1
416 0 0 1,62400,1,8 2,124800,1,6 3,249600,1,4 4,503193600,1,2 7,251596800,1,2
419 8 0
420 0 0 1,36779820,2,1 2,73559640,3,1
421 24 0
422 0 0 1,37309020,2,1 2,74618040,3,1
425 0 0 1,3916800,1,4
431 8 0
432 0 0 1,40031280,2,1 2,80062560,3,1
433 20 0
434 0 0 1,40591152,2,1 2,81182304,3,1
435 0 0 1,12180,1,23 2,24360,1,15 3,132626429906095529318154240000000,1,2 4,265252859812191058636308480000000,1,2
439 8 0
440 0 0 1,42302040,2,1 2,84604080,3,1
441 0 22
443 8 0
444 0 0 1,43468932,2,1 2,86937864,3,1
449 14 0
450 0 0 1,45259200,2,1 2,90518400,3,1
'''


    def explicit_histograms(profiles, alg_hists, alg_profiles):
        result = {}
        for line in CERTIFICATES.strip().splitlines():
            b, i, order, fields = line.split(' ', 3)
            b, i, order = int(b), int(i), int(order)
            if fields == 'alg':
                hist = Counter(alg_hists[b, i])
                if (b, i) in alg_profiles:
                    profiles[b, i] = Counter(alg_profiles[b, i])
            elif fields == 'linear':
                hist = linear_hists(3, 3)[1] if b == 27 else linear_hists(5, 3)[2]
            else:
                profile = Counter() if b <= 32 else None
                hist = perm_hist(b, small_generators(b,fields), order, profile)
                if profile is not None:
                    profiles[b,i] = profile
            check(sum(hist.values()) == order and hist[0] == 1, f'group mass {(b,i)}')
            result[b, i] = hist
        return result


    def ambient_actions():
        values = {}
        # If ell=1, k>=2 forces m<=30. If ell>=2, m<=21.
        for m in range(2, 31):
            for k in range(1, m//2 + 1):
                v = comb(m, k)
                ell = 1
                while v**ell <= 450:
                    if v**ell >= 33 and (k, ell) != (1, 1):
                        test = inventory(wreath_hist(m, k, ell))
                        check(test < 1, f'subset/product exception {(m,k,ell)}')
                        values[m, k, ell] = test
                    ell += 1
        return values


    def prime_powers(low, high):
        for p in range(2, high+1):
            if any(p % j == 0 for j in range(2, p) if j*j <= p):
                continue
            b, d = p, 1
            while b <= high:
                if b >= low:
                    yield b, p, d
                b, d = b*p, d+1


    def affine_actions():
        exceptional = {}
        for b, p, d in prime_powers(33, 450):
            r = (b+3)//4 if p == 2 else (b-b//p+2)//3
            order = b * prod(b-p**i for i in range(d))
            if order >= 3**r:
                hist = linear_hists(p, d)[0]
                value = inventory(hist)
                check(value < 1, f'affine exception {(d,p)}')
                exceptional[b] = value
        check(set(exceptional) == {64,81,128}, 'affine screening range')
        return exceptional


    @lru_cache(None)
    def normal_bound(b, order, transitivity, pair_orbits, least_rank=0):
        # Abel summation of bounds on cumulative counts. Remove the identity
        # from every fixed-tuple count before using the falling factorial.
        rank0 = max((b+8)//9, least_rank)
        if order <= 3**rank0:
            return F(order-1, 3**rank0-1)
        total, previous = F(0), 0
        for r in range(rank0, b//2 + 1):
            fixed = max(0, b-3*r)
            cap = order-1
            numerator = denominator = 1
            for t in range(1, min(fixed, max(2, transitivity))+1):
                numerator *= b+1-t
                denominator *= fixed+1-t
                orbits = pair_orbits if t == 2 else 1
                cap = min(cap, (order*orbits-numerator)//denominator)
            check(cap >= previous, 'cumulative rank bound')
            total += F(cap-previous, 3**r-1)
            previous = cap
        check(previous == order-1, 'rank tail')
        return total


    def middle_census(ambient, exact):
        counts = Counter()
        remaining = {}
        for line in CATALOGUE.strip().splitlines():
            head, affine, pa, *fields = line.split()
            b = int(head)
            counts['affine'] += int(affine)
            counts['product'] += int(pa)
            records = [tuple(map(int, field.split(','))) for field in fields]
            orders = Counter(n for _, n, _, _ in records)
            subset_orders = {order for (m,k,ell) in ambient
                             if ell == 1 and 2*k < m and comb(m,k) == b
                             for order in (factorial(m), factorial(m)//2)}
            # A nonunique subset order cannot be identified from the order alone.
            # One moved pair separates at least 2*C(m-2,k-1) subsets.
            for m,k,ell in ambient:
                if ell==1 and 2*k<m and comb(m,k)==b:
                    for order in (factorial(m),factorial(m)//2):
                        check(orders[order]>0, "missing subset action")
                        if orders[order]>1:
                            check((m,k)==(8,3) and 6*comb(m-2,k-1)>=b, "subset motion")
            for i, n, t, u in records:
                if n in subset_orders and orders[n] == 1:
                    counts['unique subset order'] += 1
                elif normal_bound(b, n, t, u) < 1:
                    counts['fixed tuples'] += 1
                elif (b,i) in exact:
                    value = inventory(exact[b,i])
                    check(value < 1, f'explicit residual {(b,i)}')
                    remaining[b,i] = value
                    counts['explicit'] += 1
                elif b in (40, 63, 127, 255):
                    p, d = {40:(3,4), 63:(2,6), 127:(2,7), 255:(2,8)}[b]
                    value = inventory(linear_hists(p, d)[2])
                    check(value < 1, f'projective ambient {b}')
                    remaining[b,i] = value
                    counts['linear'] += 1
                elif b in (57, 73, 85, 121):
                    maxfix = {57:9, 73:10, 85:22, 121:41}[b]
                    value = F(n-1, 3**((b-maxfix+2)//3)-1)
                    check(value < 1, f'projective fixed points {(b,i)}')
                    remaining[b,i] = value
                    counts['projective motion'] += 1
                elif (b,i) == (120,15):
                    value = normal_bound(b, n, t, u, 19)
                    check(value < 1, 'symplectic fixed points')
                    remaining[b,i] = value
                    counts['symplectic motion'] += 1
                else:
                    raise RuntimeError(f'uncovered PrimGrp action {(b,i)}')
        check(sum(counts.values()) == 2496, 'middle catalogue size')
        return counts, remaining

    # Generators of small actions for exact inventories and inclusions.
    def small_generators(b, fields):
        if fields in ('psl', 'pgl'):
            p = b-1
            gens = [[(j+1) % p for j in range(p)] + [p],
                    [p] + [(-pow(j, -1, p)) % p for j in range(1,p)] + [0]]
            if fields == 'pgl':
                unit = next(v for v in range(2,p) if pow(v,(p-1)//2,p) != 1)
                gens.append([unit*j % p for j in range(p)] + [p])
            return [bytes(g) for g in gens]
        return [bytes.fromhex(s) for s in fields.split()]


    @lru_cache(None)
    def triple_coefficients(a):
        check(2 <= a <= 10, "strength range")
        k = 2 if a <= 4 else 3 if a <= 6 else 4
        theta = F(2*a,k*(k+2))
        path = 2*a if a <= 4 else F(39*a,20) if a <= 6 else F(7*a,5)
        check(theta<=1 and path**2<=8*(theta*k)*(theta*k*k), "path")
        k = 12
        theta = F(2*a,k*(k+2))
        triangle = F(72*a,25) if a <= 6 else F(14*a,5)
        check(theta<=1 and triangle**2<=4*(a*(1-theta)+2*theta*k)*(theta*k*k), "triangle")
        return path, triangle


    def odd_cost(typ, a):
        path, triangle = triple_coefficients(a)
        return prod((1+a)**(j//2) if j%2 == 0 else
                    (1+a)**((j-3)//2)*(1+(triangle if j == 3 else path)) for j in typ)


    def odd_test(profile, a):
        return sum(F(n,odd_cost(typ,a)-1) for typ,n in profile.items() if typ)

    TRANSITIVITIES = '''
5 1 1 2
6 2 3
7 1 1 1 2 2
8 2 2 3 2 3
9 1 1 2 2 2 2 2 3 3
10 1 1 2 3 2 3 3
11 1 1 1 2 2 4
12 3 5 2 3
13 1 1 1 1 1 2 2
14 2 3
15 2 1 1 2
16 1 1 2 1 1 2 1 1 2 1 3 2 2 2 2 2 2 1 1 3
17 1 1 1 1 2 3 3 3
18 2 3
19 1 1 1 1 1 2
20 2 3
21 1 1 1 2 2 2 2
22 3 3
23 1 1 1 2 4
24 5 2 3
25 1 1 1 1 1 1 1 1 1 1 1 2 1 2 2 1 2 2 2 2 2 2 1 1 1 1
26 2 3 2 3 3
27 1 1 1 1 1 2 1 1 2 2 2 1 1
28 1 1 2 2 2 2 1 1 2 3 2 3
29 1 1 1 1 1 2
30 2 3
31 1 1 1 1 1 1 1 2 2 2
32 2 2 3 2 3
'''

    def jordan_discount(b):
        k = b//2
        bad_primes = {2,3} | {p for p in range(2,b-2) if all(p%i for i in range(2,p) if i*i<=p)}
        loads = Counter()
        for part in partitions(b):
            L = [j for j in part if j>1]
            if not L or any(p in L and sum(j%p==0 for j in L)==1 for p in bad_primes):
                continue
            discount = b-sum(L)+1 if any(j%2 for j in L) else 1
            discount = max([discount]+[max(2,(j-1)//2) for j in L if j>2])
            loads[sum(j//2 for j in L)] += F(class_size(part),discount)
        for a in range(1,100):
            if (1+a)**2>=factorial(b-1) or all(comb(k,r)*a**r>=v for r,v in loads.items()):
                return a
        raise RuntimeError('missing elementary finite bound')


    def gaussian_mul(a,b):
        return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


    def dot(u,v):
        xy = [gaussian_mul((r,-s),w) for (r,s),w in zip(u,v)]
        return sum(t[0] for t in xy), sum(t[1] for t in xy)


    def norm2(z):
        return z[0]**2+z[1]**2


    def gram_permanent(vectors):
        d = len(vectors[0])
        poly = {(0,)*d:(1,0)}
        for v in vectors:
            new = {}
            for indices, coefficient in poly.items():
                for j, entry in enumerate(v):
                    if entry == (0,0):
                        continue
                    alpha = indices[:j]+(indices[j]+1,)+indices[j+1:]
                    u,t = gaussian_mul(entry,coefficient)
                    x,y = new.get(alpha,(0,0))
                    new[alpha] = x+u,y+t
            poly = new
        return sum(norm2(z)*prod(factorial(i) for i in alpha) for alpha,z in poly.items())


    GRID = 1 << 26


    def ceil_nth(n, d):
        if n <= 1 or d == 1:
            return n
        x = 1 << ((n.bit_length()+d-1)//d)
        while True:
            y = ((d-1)*x+n//x**(d-1))//d
            if y >= x:
                return x if x**d == n else x+1
            x = y


    def adversarial_psd():
        from random import Random
        rng = Random(8675309)
        def vector(d):
            while True:
                v = tuple((rng.randrange(-2,3),rng.randrange(-2,3)) for _ in range(d))
                if any(x!=(0,0) for x in v):
                    return v
        def basis(d,j):
            return tuple((int(i==j),0) for i in range(d))
        def pad(v,d):
            return v+((0,0),)*(d-len(v))
        samples = []
        for j in range(32):
            d = 2+j%2
            u,v = vector(d),vector(d)
            if j%4==0:
                samples.append([u,v]*5)
            elif j%4==1:
                samples.append([u if i%2==0 else vector(d) for i in range(10)])
            elif j%4==2:
                samples.append([vector(d) if i<5 else (u if i%2 else v) for i in range(10)])
            else:
                samples.append([vector(d) for _ in range(10)])
        samples.append([basis(1,0)]*10)
        samples.append([basis(10,i) for i in range(10)])
        for j in range(5):
            vs = []
            for i in range(10):
                v = list(pad(vector(2),12))
                v[2+i] = (7+j,2-j)
                vs.append(tuple(v))
            samples.append(vs)
        e,f = basis(2,0),basis(2,1)
        u,v = ((1,0),(1,0)),((1,0),(0,1))
        d0 = gaussian_mul(dot(e,u),dot(f,v)); e0 = gaussian_mul(dot(e,v),dot(f,u))
        check(norm2(d0)==norm2(e0)==1 and all(norm2((d0[0]+s*e0[0],d0[1]+s*e0[1]))==2
                                               for s in (-1,1)), 'complex weight separation')
        samples.append([e,f,u,v,e,u,f,v,u,e])
        for vectors in samples:
            A = [[norm2(dot(u,v)) for v in vectors] for u in vectors]
            W = []
            for i in range(0,10,2):
                W.append([sum(ceil_nth(GRID**2*n,2) for n in
                              (A[i][j]*A[i+1][j+1],A[i][j+1]*A[i+1][j])) for j in range(0,10,2)])
            left = sum(prod(W[i][(m*i+t)%5] for i in range(5)) for m in range(1,5) for t in range(5))
            perm = gram_permanent(vectors)
            check(left<=GRID**5*perm,'complex PSD F20 budget')
            check(perm>=prod(gram_permanent(vectors[i:i+2]) for i in range(0,10,2)),'Fock product')
        return len(samples)


    def low_rank_budgets(small):
        # Compare with exp(H) by raising both sides to the denominator of H.
        eu = F(27183,10000)
        def beats(r,b,a,target):
            H = sum((F(1,j) for j in range(1,r)),F(0))
            ratio = F(factorial(a*b+r-1),target*factorial(r-1)*factorial(a)**b)
            return ratio**H.denominator >= eu**(a*b*H.numerator)
        thresholds = ((2,5),(3,15),(4,36),(5,64),(6,102))
        for r,b in thresholds:
            H = sum((F(1,j) for j in range(1,r)),F(0))
            check(beats(r,b,2,factorial(b-1)), 'low-rank starting value')
            check(F((2*b+r)*(2*b+r+1),2*b)**H.denominator >= eu**(2*H.numerator),
                  'low-rank degree ratio')
            check(F(2*b+r,3)**H.denominator >= eu**H.numerator,
                  'low-rank cell size ratio')
        for b in range(6,15):
            a = 4 if b==6 else 3 if b<=8 else 2
            order = max(sum(hist.values()) for (n,i),hist in small.items() if n==b)
            check(beats(3,b,a,order) and F(a*b+3,a+1)**2>eu**3,
                  'rank-three short degrees')
        check(F(factorial(20),2*2**9)>4464*eu**27 and 21*22>20*eu**3,
              "Bochert rank-three start and ratio")
        return thresholds


    def symmetric_psd(profiles):
        # Integrate the private Gaussian coordinates before taking moments
        # of the shared coordinates. This allows full-rank, near-diagonal
        # tests even on the 48 original Gram vectors for M24.
        total = 0
        for b,i in ((6,2),(8,3),(11,6),(12,2),(16,11),(23,5),(24,1)):
            moved = Counter()
            for typ,count in profiles[b,i].items():
                moved[sum(typ)] += count
            # Two shared complex directions u,v with squared norms 2, 3
            # and squared inner product 1, for example (1,1,0), (1,0,1+i).
            U,V,cross = 2,3,1
            for h in (0,1,3,9):
                diagonal = (U+h*h)*(V+h*h)+cross
                off = U*V+cross
                budget = sum(count*off**m*diagonal**(b-m) for m,count in moved.items())
                perm = 0
                for u in range(b+1):
                    for v in range(b+1):
                        moment = factorial(u)*factorial(v)*sum(
                            comb(u,j)*comb(v,j)*U**(u-j)*V**(v-j)*cross**j
                            for j in range(min(u,v)+1))
                        perm += comb(b,u)*comb(b,v)*h**(4*b-2*u-2*v)*moment
                check(budget<=perm,'two common factors and private noise')
                total += 1
            for a in (2,3,4,5,6):
                for h in (0,1,5):
                    # Each cell repeats the vector e0+h*ei exactly a times.
                    poly = [1]
                    factors = [comb(a,j)**2*factorial(a-j)*h**(2*(a-j)) for j in range(a+1)]
                    for _ in range(b):
                        updated = [0]*(len(poly)+a)
                        for power,x in enumerate(poly):
                            for j,y in enumerate(factors):
                                updated[power+j] += x*y
                        poly = updated
                    permanent = sum(factorial(j)*v for j,v in enumerate(poly))
                    budget = factorial(a)**b*sum(count*(1+h*h)**(a*(b-m))
                                                for m,count in moved.items())
                    check(budget<=permanent,'repeated common-plus-private vector cells')
                    total += 1
        return total


    def finite_budgets(exact, profiles):
        small = {k:h for k,h in exact.items() if k[0]<=32}
        for key, profile in profiles.items():
            ranks = Counter()
            for typ,n in profile.items():
                check(sum(typ)<=key[0] and all(j>=2 for j in typ), 'invalid cycle profile')
                ranks[sum(j//2 for j in typ)] += n
            check(ranks==small[key], 'profile/rank inventory mismatch')
        tr = {(int(v[0]),i):int(t) for row in TRANSITIVITIES.strip().splitlines()
              for v in [row.split()] for i,t in enumerate(v[1:],1)}
        check(set(tr)==set(small) and len(tr)==188, 'small catalogue coverage')
        for row in BASE_DATA.strip().splitlines():
            b,i,*_ = map(int,row.split())
            check(tr[b,i]>=2, "residual transitivity")
        ok = {(b,i,a) for (b,i),h in small.items() for a in range(2,11)
              if inventory(h,a+1)<1 or ((b,i) in profiles and odd_test(profiles[b,i],a)<1)}
        containers = [(6,2,(1,)),(5,3,range(1,3)),(7,4,range(1,4)),(8,3,(1,2)),(8,5,(4,)),
                      (9,7,range(1,7)),(9,9,(8,)),(10,7,range(3,7)),(12,4,(3,)),
                      (14,2,(1,)),(16,11,range(1,21)),(17,8,(6,7)),(21,7,(4,5,6)),
                      (22,2,(1,)),(27,11,range(1,11))]
        # Directly certify every small-degree same-action subgroup inclusion before propagating
        cert_fields = {}
        for line in CERTIFICATES.strip().splitlines():
            cb, ci, _, cfields = line.split(' ', 3)
            cert_fields[int(cb), int(ci)] = cfields
        def perm_mul_s(p, q):
            return tuple(p[q[j]] for j in range(len(p)))
        def perm_inv_s(p):
            r = [0] * len(p)
            for j, x in enumerate(p):
                r[x] = j
            return tuple(r)
        def conj_s(p, pi):
            out = [0] * len(p)
            for x in range(len(p)):
                out[pi[x]] = pi[p[x]]
            return tuple(out)
        def in_bsgs(g, bo):
            base, orbs = bo
            ID = tuple(range(len(g)))
            for j, bpt in enumerate(base):
                img = g[bpt]
                if img not in orbs[j]:
                    return False
                g = perm_mul_s(perm_inv_s(orbs[j][img]), g)
            return g == ID
        def check_affine_child(b, p, d, gens):
            vecs = []
            for x in range(b):
                v, t = [], x
                for _ in range(d):
                    v.append(t % p)
                    t //= p
                vecs.append(v)
            def from_vec(v):
                res = 0
                for c in reversed(v):
                    res = res * p + c
                return res
            for g in gens:
                g0 = vecs[g[0]]
                for x in range(b):
                    gx = vecs[g[x]]
                    for j in range(d):
                        vx = list(vecs[x])
                        vx[j] = (vx[j] + 1) % p
                        gy = vecs[g[from_vec(vx)]]
                        gej = vecs[g[p**j]]
                        for k in range(d):
                            check((gy[k] - gx[k]) % p == (gej[k] - g0[k]) % p,
                                  f'affine containment check b={b}')
        affine_parents = {(5,3):(5,1), (7,4):(7,1), (8,3):(2,3), (9,7):(3,2), (16,11):(2,4), (27,11):(3,3)}
        proj_relab = {
            (8,5): tuple(range(8)),
            (9,9): tuple(bytes.fromhex("000102040805030607")),
            (10,7): tuple(range(10)),
            (12,4): tuple(range(12)),
            (17,8): tuple(bytes.fromhex("100001050b0e060f0408030a0207090d0c")),
            (21,7): tuple(bytes.fromhex("0501000a0b0d130e0f0908111402040c0610120703")),
        }
        for b, parent, children in containers:
            for child in children:
                if child == parent:
                    continue
                if (b, parent) in affine_parents:
                    if (b, child) == (27, 10):
                        check(cert_fields[27, 10] == 'linear', '27.10=ASL(3,3)<=AGL(3,3)')
                    else:
                        p_a, d_a = affine_parents[b, parent]
                        check_affine_child(b, p_a, d_a, small_generators(b, cert_fields[b, child]))
                elif (b, parent) in ((6, 2), (14, 2)):
                    check(cert_fields[b, child] == 'psl', f'{b}.{child}=PSL_2<=PGL_2')
                elif (b, parent) == (22, 2):
                    check(child == 1 and cert_fields[22, 1] == 'alg', '22.1=M_22<=M_22:2')
                else:
                    pi = proj_relab[b, parent]
                    for g in small_generators(b, cert_fields[b, child]):
                        check(in_bsgs(conj_s(g, pi), alg_bsgs[b, parent]),
                              f'projective containment {b}.{child} <= {b}.{parent}')

        # Fixed-point extension for GL(3,2). The other stabilizers were built
        # directly in the affine and Golay models.
        seven = small_generators(7, cert_fields[7,5])
        def linear(pi):
            for g in seven:
                h = [0]*8
                for x in range(7):
                    h[pi[x]] = pi[g[x]]
                if any(h[x^y] != h[x]^h[y] for x,y in product(range(8),repeat=2)):
                    return False
            return True
        check(any(linear(pi) for pi in permutations(range(1,8))), "7.5 fixes zero in 8.3")
        # Conjugate into the same dodecad action as the Golay construction.
        pi = tuple(bytes.fromhex("0008090b070305060201040a"))
        pi12 = tuple(bytes.fromhex("0001020304080a06050b0907"))
        check(sorted(pi)==list(range(12)), "relabelling")
        for g in small_generators(12,cert_fields[12,1]):
            check(in_bsgs(conj_s(conj_s(g,pi),pi12),alg_bsgs[12,2]), "12.1 in 12.2")
        parents = {(b,i):(b,j) for b,j,ids in containers for i in ids if i!=j}
        parents.update({(7,5):(8,3), (11,6):(12,2), (12,1):(12,2),
                        (15,4):(16,11), (23,5):(24,1)})
        check(not set(parents).intersection(parents.values()), "inheritance depth")
        check(all((*key,10) in ok for key in small), "strength ten")
        return ok, small, parents


    def run_census(alg_hists, alg_profiles):
        profiles = {}
        exact = explicit_histograms(profiles, alg_hists, alg_profiles)
        affine = affine_actions()
        check(set(affine) == {64, 81, 128}, 'exceptional affine degrees')
        check(affine[64] < F(146470, 10**6) and affine[81] < F(11, 10**6)
              and affine[128] < F(20, 10**9), 'sharper affine T_3 bounds')
        ambient = ambient_actions()
        counts, rest = middle_census(ambient, exact)
        check(dict(counts) == {
            'affine': 1669, 'product': 203, 'unique subset order': 64,
            'fixed tuples': 543, 'explicit': 6, 'linear': 5,
            'projective motion': 5, 'symplectic motion': 1,
        }, 'middle-range disposition table')
        check(len(ambient) == 67 and max(ambient, key=ambient.get) == (6, 1, 2), 'subset/product census')
        limits = (139074, 3423, 295939, 5, 196)
        for (m, k, ell), value in ambient.items():
            if ell == 1:
                family = 0 if k == 2 else 1
            elif k == 1:
                family = 2 if ell == 2 else 3
            else:
                family = 4
            check(value < F(limits[family], 10**6), 'subset/product table upper bound')
        # Self-contained b>=451 tail arithmetic (Liebeck-Saxl + Maroti + subset/product)
        check(451**81 < 3**451 and 512**90 < 3**512, 'tail normal branch b>=451')
        check((2*31)**6 <= 3**29 and 32**6 <= 3*31**6 and comb(30, 2) < 451
              and (2*30)**9 <= 3**91 and (2*15)**84 <= 3**451, 'tail one-subset branch b>=451')
        check(21**2 < 451 and (5*22)**6 <= 2**6 * 3**22 and 23**6 <= 3*22**6
              and 3**21 >= 8*22**6 and F(3,2)*((F(19,15)**2 - 1) + F(1, 2**22)) < 1, 'tail ell=2 branch')
        for v_t, ell_t in ((8, 3), (5, 4), (4, 5), (3, 6), (2, 9)):
            check(v_t**ell_t >= 451 and 3**(v_t**(ell_t - 1)) >= (4*v_t*ell_t)**(3*ell_t),
                  f'tail ell>=3 minimal pair {(v_t, ell_t)}')
        check(F(3, 2) * (F(1, 12) + F(1, 64)) < 1, 'tail ell>=3 total')
        small = {k: h for k, h in exact.items() if k[0] <= 32}
        check(set(small)-set(profiles)=={(27,10),(31,9)}, "rank-only actions")
        check(census_digest(small,profiles)==CENSUS_SHA256, "independent GAP census digest")
        failed = sorted(k for k, h in small.items() if inventory(h) > 1)
        expected_raw = {
            (5,2):3, (5,3):4, (6,1):7, (6,2):9, (7,3):4, (7,4):4, (7,5):9,
            (8,1):3, (8,2):7, (8,3):17, (8,4):7, (8,5):8,
            (9,2):3, (9,3):3, (9,4):3, (9,5):3, (9,6):6, (9,7):6, (9,8):6, (9,9):13,
            (10,1):3, (10,2):3, (10,3):5, (10,4):5, (10,5):5, (10,6):5, (10,7):6,
            (11,5):5, (11,6):9, (12,1):8, (12,2):14, (12,3):4, (12,4):4,
            (13,7):6, (14,1):3, (14,2):4, (15,1):4, (15,3):3, (15,4):6,
            (16,10):3, (16,11):8, (16,12):4, (16,13):3, (16,14):4, (16,15):3,
            (16,16):4, (16,17):4, (16,18):3, (16,19):3, (16,20):6,
            (17,6):3, (17,7):3, (17,8):3, (21,4):3, (21,5):3, (21,6):4, (21,7):4,
            (22,1):5, (22,2):5, (23,5):6, (24,1):8,
            (27,10):3, (27,11):3, (28,6):3, (31,10):3, (32,3):4,
        }
        check(len(failed) == 66 and set(failed) == set(expected_raw), 'raw census size')
        for key_r, exp_u in expected_raw.items():
            check(first_strength(small[key_r]) == exp_u, f'Raw first strength {key_r}')
        check(inventory(small[6, 2], 9) == F(8399, 7280) and inventory(small[6, 2], 10) <= 1, 'six-point threshold')
        check(inventory(small[7, 4]) == F(145, 52) and inventory(small[9, 7]) == F(2179, 208), 'affine raw sums')
        ok, small_map, parents = finite_budgets(exact, profiles)
        low_rank = low_rank_budgets(small)
        jordan = [jordan_discount(b) for b in range(5, 19)]
        check(jordan == [4, 8, 14, 12, 18, 18, 27, 28, 37, 38, 48, 50, 62, 66], 'Jordan matching bounds')
        n_adv = adversarial_psd()
        n_sym = symmetric_psd(profiles)
        print(f'[Stage 1] Raw census: {len(failed)}/188 actions in b=5..32 exceed T_3=1 (66/66 first strengths verified); '
              f'2496/2496 in b=33..450 pass T_3<1; b>=451 tail certified; subgroup and stabilizer reductions checked')
        print(f'[Stage 1] Low-rank thresholds: {low_rank}; Jordan b=5..18 max={max(jordan)}; '
              f'PSD instances: {n_adv} direct + {n_sym} structured')
        return ok, small_map, parents, profiles, n_adv + n_sym
    return run_census(alg_hists, alg_profiles)


# Residual actions: degree, PrimGrp ID, successive orbit sizes, base (one-based).
BASE_DATA = '''
5 3 5 4 1 2
6 2 6 5 4 1 2 3
7 4 7 6 1 2
8 3 8 7 6 4 1 2 3 5
8 5 8 7 6 1 2 3
9 7 9 8 6 1 2 4
9 9 9 8 7 3 1 2 3 4
10 7 10 9 8 2 1 2 3 4
11 5 11 10 6 1 2 3
12 2 12 11 10 9 8 1 2 3 4 5
12 4 12 11 10 1 2 3
13 7 13 12 9 4 1 2 3 6
14 2 14 13 12 1 2 3
15 1 15 14 12 1 2 4
16 11 16 15 14 12 8 1 2 3 5 9
17 8 17 16 15 4 1 2 3 4
21 7 21 20 16 9 2 1 2 3 4 5
22 2 22 21 20 16 6 1 2 3 5 8
24 1 24 23 22 21 20 16 3 1 2 3 4 5 7 6
32 3 32 31 30 28 24 16 1 2 3 5 9 17
'''

def stage_residual(small, profiles, parents, ok):
    chains = {}
    for row in BASE_DATA.strip().splitlines():
        b,i,*numbers = map(int,row.split())
        h = len(numbers)//2
        indices, base = tuple(numbers[:h]), numbers[h:]
        top_check(indices[:2]==(b,b-1) and len(base)==len(set(base))==h and
                  all(1<=t<=b for t in base) and all(2<=k<=b for k in indices) and
                  prod(indices)==sum(small[b,i].values()), "base record")
        chains[b,i] = indices
    needed = {(b,i,a) for b,i in small if (b,i) not in parents
              for a in range(2,10) if (b,i,a) not in ok}
    top_check(set(chains)=={(b,i) for b,i,a in needed}, "residual list")
    print("[Bases] arities by action", {k:[a for a in range(2,10) if (*k,a) in needed]
                                       for k in chains}, flush=True)

    def check(condition, message):
        if not condition:
            raise RuntimeError(message)


    def ceilq(x):
        return -(-x.numerator // x.denominator)


    def up_power(x, exponent):
        x, exponent = F(x), F(exponent)
        check(x >= 0 and exponent >= 0, "power domain")
        if not exponent:
            return F(1)
        if not x or exponent.denominator == 1:
            return x ** exponent.numerator
        grid = 1 << 24
        n, d = exponent.numerator, exponent.denominator
        top, bot = x.numerator**n * grid**d, x.denominator**n
        v = top // bot
        if d == 2:
            k = isqrt(v)
        else:
            lo, hi = 0, 1 << ((v.bit_length()+d-1)//d)
            while hi-lo > 1:
                mid = (hi+lo)//2
                if mid**d <= v:
                    lo = mid
                else:
                    hi = mid
            k = hi if hi**d <= v else lo
        return F(k + (k**d * bot < top), grid)


    # Log enclosures in integer units. Each increment bounds log(1+1/k).
    LOG_UNIT = 1 << 40
    MANTISSA = 1 << 15


    @lru_cache(None)
    def log_tables():
        low, high = [0], [0]
        for k in range(MANTISSA, 2*MANTISSA):
            low.append(low[-1] + LOG_UNIT*(2*k-1)//(2*k*k))
            high.append(high[-1] + (LOG_UNIT+k-1)//k)
        return low, high


    def logs(x):
        x = F(x)
        p, q = x.numerator, x.denominator
        check(p > 0, "log domain")
        e = p.bit_length()-q.bit_length()
        if e >= 0:
            q <<= e
        else:
            p <<= -e
        if p < q:
            p *= 2
            e -= 1
        k, rem = divmod((p-q)*MANTISSA, q)
        low, high = log_tables()
        l2, h2 = low[-1], high[-1]
        return (low[k] + e*(l2 if e >= 0 else h2),
                high[k+bool(rem)] + e*(h2 if e >= 0 else l2))


    def exp_up(bound):
        # Find a dyadic number whose certified lower log exceeds bound (in log units).
        scale = 1 << 18
        lo, hi = 0, scale
        while logs(F(hi,scale))[0] < bound:
            hi *= 2
        while hi-lo > 1:
            m = (hi+lo)//2
            if logs(F(m,scale))[0] >= bound:
                hi = m
            else:
                lo = m
        return F(hi,scale)


    ROW_MESH = 192


    # Columns are 2000 lambda, 20 d_*, first mesh index, curvature bound.
    parameters = {2:(2000,18,45,16), 3:(1817,16,35,16), 4:(1632,15,28,24),
                  5:(1472,15,24,24), 6:(1338,12,21,48), 7:(1220,12,18,48),
                  8:(1120,12,17,48), 9:(1040,12,15,48)}

    @lru_cache(None)
    def bin_minimum(a,j):
        lam, center, first, curvature = parameters[a]
        anchor = F(center,20)
        ell = F(lam*(ROW_MESH+j),2000*ROW_MESH)
        def at(d):
            return (logs(d+ell)[0]+d*d/ell*logs(1+ell/d)[0]
                    -2*LOG_UNIT*(d-anchor)/(1+anchor))
        return min(at(F(k,64)) for k in range(first,65))-F(curvature*LOG_UNIT,8*64**2)

    @lru_cache(None)
    def angular_rows(a,b):
        n = a*b
        lam, center, first, curvature = parameters[a]
        d, ell, anchor = F(first,64), F(lam,2000), F(center,20)
        check(factorial(a)**2*ell**a<=a**a and factorial(a)*d**a<=1,"frame and domain")
        check(2/d+2/(d+ell)+(1+ell)/(d+ell)**2<=curvature, "curvature")
        c = (F(logs(factorial(2*n-1)//factorial(n-1))[0],n)
             -LOG_UNIT*sum(F(1,k) for k in range(1,n))-2*logs(1+anchor)[1])
        out = []
        for j in range((b-1)*ROW_MESH):
            low = n*(c+bin_minimum(a,j))
            out.append((F(j+1,ROW_MESH),low.numerator//low.denominator))
        return out

    @lru_cache(None)
    def base_envelope(a,key,z):
        b = key[0]
        alphas = [F(k-1,b-1) for k in chains[key]]
        data = [(logs(prod(1+alpha*(z+s-1) for alpha in alphas))[1],lo)
                for s,lo in angular_rows(a,b)]
        return [(r,max(100*v-r*l for v,l in data)) for r in range(0,81,2)]

    def convex_cap(s, power):
        k = s.numerator//s.denominator
        return k + (s-k)**power


    def row_cap(a,b,U):
        """Log majorization from products of the largest entries in each row."""
        eu = F(27183,10000)
        check(sum(F(1,factorial(i)) for i in range(10))+F(11,10*factorial(10)) < eu,
              "exponential enclosure")
        prev,values = F(1),[]
        for d in range(1,b):
            k = d+1
            c = F(1+a*d)
            if k>=3:
                harm = sum(F(1,i) for i in range(1,a))
                projected = F(factorial(a*k+a-1),factorial(a-1)*factorial(a)**k)
                c = max(c,projected/up_power(eu,a*k*harm))
            now = min(prev,min(F(1),(U-1)/a)*prev,U/c)
            values.append(now/prev)
            prev = now
        return sum(values)


    @lru_cache(None)
    def energy_grid(a,b):
        return [(ceilq(convex_cap(s,a)*LOG_UNIT),lo) for s,lo in angular_rows(a,b)]


    def mean_energy(a,b,U,logU):
        H = row_cap(a,b,U)
        best = H
        rounded = ceilq(H*LOG_UNIT)
        for r in (12,16,20,22,24,26,30,36,40):
            excess = max(100*min(rounded,d)-r*lo for d,lo in energy_grid(a,b))
            best = min(best,F(r*logU+excess,100*LOG_UNIT))
        return best


    def matching_ratio(a,U,size):
        best = F(0)
        for j in range(size+1):
            if (1+a)**j > U:
                continue
            for h in range(size+1-j):
                t = min(F(1),(up_power(U/(1+a)**j,F(1,h))-1)/a) if h else F(0)
                total = j+h*t
                if total:
                    val = comb(j,2)+j*h*t+comb(h,2)*t*t
                    best = max(best,val/total)
        return best


    def interval_bound(a,key,U,profile):
        """Upper bound for the nonidentity sum, valid up to U."""
        b,h = key[0],len(chains[key])
        caps = {}
        for t in profile:
            rank = sum(j//2 for j in t)
            exponent = F(sum(t),2) if t[0]==t[-1] else F(rank)
            caps[t] = min(F(1),up_power((up_power(U,F(1,rank))-1)/a,exponent))
            if t[0]==t[-1]==3:
                coeff = F(72*a,25) if a<=6 else F(14*a,5)
                caps[t] = min(caps[t], ((up_power(U,F(1,len(t)))-1)/coeff)**len(t))
        limits = {t:profile[t]*caps[t] for t in profile}
        hi = logs(U)[1]
        if key==(8,3):
            k = matching_ratio(a,U,4)
            limits[2,2] = min(limits[2,2],4*k*mean_energy(a,b,U,hi),
                               7*k*(U-1)/(a+a*a*k))
        best = sum(limits.values())
        exponent = 1-F(2*h,a*b)
        check(exponent>=0, "base exponent")
        for z in (F(1,2),F(3,4),F(1)):
            rhs = exp_up(F(min(r*hi+c for r,c in base_envelope(a,key,z)),100))-z**h
            check(rhs>=0,"identity charge")
            charges = {t:1/(up_power(1/z,F(h*(b-sum(t)),b))*
                            up_power(caps[t],exponent)) for t in profile}
            mass = F(0)
            for t in sorted(profile,key=charges.get):
                take = min(limits[t],rhs/charges[t])
                mass += take
                rhs -= take*charges[t]
            best = min(best,mass)
        return best

    def cover(a,key):
        """Strict upper bounds off the identity for R>1, including endpoints."""
        profile = {t:n for t,n in profiles[key].items() if t}
        check(2*len(chains[key])<=a*key[0], "large-R exponent")
        env = base_envelope(a,key,F(1))
        if (a,key)==(2,(6,2)):
            check(dict(env)[40]<60*logs(F(25,2))[0],"PGL threshold")
            check(matching_ratio(2,F(25,2),3)<=F(2,3),"three-edge ratio")
            return F(25,2),40,0
        start = 2
        while not any(c < (100-r)*logs(start)[0] for r,c in env):
            start += 1
            check(start<10000,"large-R threshold")
        slope = next(r for r,c in env if c < (100-r)*logs(start)[0])
        t0 = F(1,32)
        near = F(0)
        for t,n in profile.items():
            rank = sum(j//2 for j in t)
            check(rank>=2,"cycle rank")
            near += n*(t0/(a*rank))**rank
        check(near<t0,"initial interval")
        def visit(left,right,depth):
            if interval_bound(a,key,right,profile)<left-1:
                return 1
            check(depth<20,f"uncovered {a} {key} [{left},{right}]")
            middle = (left+right)/2
            return visit(left,middle,depth+1)+visit(middle,right,depth+1)
        return start,slope,visit(1+t0,F(start),0)

    leaves = 0
    for b,i,a in sorted(needed):
        start,r,n = cover(a,(b,i))
        print(f"[Base] {b}.{i} a={a} start={start} slope={r}/100 leaves={n}", flush=True)
        leaves += n
    print(f"[Bases] {len(chains)} actions, {len(needed)} cases, {leaves} leaves")
    top_check((len(chains),len(needed),leaves)==(20,55,524), "interval totals")
    return needed


# Six points: verify the incidence identities and all rounded constants.

def six_points(elements, cycle_type):
    check = top_check
    p = [F(i,1000) for i in (1000,1000,1000,912,732,615)]
    for m in range(1,6):
        check((1+max(p[m],1-p[m]))**m<=1+2*m, "color law")
    for t,low in zip([(2,),(2,2),(2,2,2),(3,),(4,),(5,),(6,)],
                     (770,588,437,660,568,485,410)):
        total = F(0)
        for w in permutations(p):
            v, pos = F(1), 0
            for d in t:
                part = w[pos:pos+d]
                pos += d
                v *= prod(part)+prod(1-x for x in part)
            total += v
        check(total>=720*F(low,1000),f"color coefficient {t} {total/720}")

    def edges(g):
        return frozenset(tuple(sorted((i,j))) for i,j in enumerate(g) if i!=j)
    def matchings(g,k):
        return [frozenset(M) for M in combinations(edges(g),k) if len(set().union(*M))==2*k]
    match = {frozenset({(t,5)}|{tuple(sorted(((t-j)%5,(t+j)%5))) for j in (1,2)})
             for t in range(5)}
    check(len(set().union(*match))==15,"one-factorization")
    all3 = {frozenset(M) for M in combinations(combinations(range(6),2),3)
            if len(set().union(*M))==6}
    A = {frozenset(M) for J in match for M in combinations(J,2)}
    C = all3-match
    B = {frozenset(M) for J in C for M in combinations(J,2)}
    check((len(A),len(B),len(C))==(15,30,10) and not A&B,"matching partition")
    G = list(elements(6,2))
    types = Counter(cycle_type(g) for g in G)
    check(types=={():1,(2,2):15,(2,2,2):10,(4,):30,(5,):24,(6,):20,(3,3):20},"PGL types")
    for t,targets in [((2,2),A),((2,2,2),C)]:
        check(Counter(edges(g) for g in G if cycle_type(g)==t)==Counter(targets),"involutions")
    for j,mult in [(4,2),(5,4)]:
        incidence = Counter(M for g in G if cycle_type(g)==(j,) for M in matchings(g,2))
        check(incidence==Counter({M:mult for M in B}),"short cycles")
    long = Counter(edges(g) for g in G if cycle_type(g)==(6,))
    check(long==Counter({J|K:2 for J,K in combinations(match,2)}),"alternating 6-cycles")
    parts = Counter(frozenset((0,g[0],g[g[0]])) for g in G if cycle_type(g)==(3,3))
    check(len(parts)==10 and set(parts.values())=={2},"paired triangles")
    check(F(25,2)<=(1+2*F(2,3))**3,"matching product")
    for m,ub,uc in [(F(1),412,481),(F(5,4),0,351)]:
        coeff = (1-F(568,1000)*m+F(4,5)*(1-F(485,1000)*m)+
                 F(2,9)*(1-F(437,1000)*m)-F(588,1000)*m)
        check(coeff<=F(ub,1000) and 1-m*(F(410,1000)+F(437,4000))<=F(uc,1000),"linear bounds")
    check(412*F(9,2)/3+481*F(9,2)**2/108<770,"small mass")
    for cutoff,mult in [(F(9,2),F(1,3)),(F(6),F(16,27))]:
        check(F(23,8)+cutoff*(-F(77,80)+F(265,1000)*F(2,3)+F(351,1000)*mult)<0,"large mass")
    # These generators preserve the distinguished one-factorization.
    for g in G:
        image = {frozenset(tuple(sorted((g[i],g[j]))) for i,j in J) for J in match}
        check(image==match,"PGL invariant matchings")
    print("[Six points] color law, incidence counts and scalar bounds passed")


def structured_examples(profiles):
    def need(condition, reason):
        if not condition:
            raise RuntimeError(reason)


    def ceilq(x):
        return -(-x.numerator // x.denominator)


    GRID = 1 << 36
    ONE = F(1)


    def nth(n, q):
        """Integer ceiling root."""
        if n < 2 or q == 1:
            return n
        if q == 2:
            z = isqrt(n)
            return z + (z*z < n)
        z = 1 << ((n.bit_length() + q - 1)//q)
        for _ in range(256):
            y = ((q-1)*z + n//z**(q-1))//q
            if y >= z:
                return z + (z**q < n)
            z = y
        raise RuntimeError("integer root iteration bound")


    ORDERS = {6:120, 7:168, 8:1344, 9:1512, 11:7920, 12:95040,
              16:322560, 24:244823040}
    TARGETS = [(5,b) for b in (8,9,11,12)] + [(4,b) for b in (6,7,8,9,11,12)] + [
        (a,b) for b in (16,24) for a in (3,2)]


    PROFILES = {b:{t:n for t,n in profiles[b,i].items() if t}
                for b,i in [(6,2),(7,5),(8,3),(9,9),(11,6),(12,2),(16,11),(24,1)]}
    need(all(1+sum(PROFILES[b].values())==ORDERS[b] for b in ORDERS),"PSD group orders")
    def gaussian_mul(a,b):
        return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


    def dot(u,v):
        xy = [gaussian_mul((r,-s),w) for (r,s),w in zip(u,v)]
        return sum(t[0] for t in xy), sum(t[1] for t in xy)


    def norm2(z):
        return z[0]**2+z[1]**2


    def gram_permanent(vectors):
        d = len(vectors[0])
        poly = {(0,)*d:(1,0)}
        for v in vectors:
            new = {}
            for indices, coefficient in poly.items():
                for j, entry in enumerate(v):
                    if entry == (0,0):
                        continue
                    alpha = indices[:j]+(indices[j]+1,)+indices[j+1:]
                    u,t = gaussian_mul(entry,coefficient)
                    x,y = new.get(alpha,(0,0))
                    new[alpha] = x+u,y+t
            poly = new
        return sum(norm2(z)*prod(factorial(i) for i in alpha) for alpha,z in poly.items())


    def root_abs(square):
        return F(nth(square*GRID**2,2),GRID)


    def two_exceptional_budget(W,b):
        value=F(0)
        for i,j in permutations(range(b),2):
            missing=[k for k in (0,1) if k not in (i,j)]
            value+=W[0][min(i,2)]*W[1][min(j,2)]*prod(W[2][k] for k in missing)*W[2][2]**(b-2-len(missing))
        return (ORDERS[b]//(b*(b-1)))*value


    def exact_psd_checks():
        # Two labelled exceptional cells. Double transitivity counts every
        # ordered image pair with the same multiplicity, including both fixed.
        tested=0
        e=((1,0),(0,0))
        f=((0,0),(1,0))
        u=((1,0),(1,0))
        v=((1,0),(0,1))
        z=((2,1),(-1,2))
        d=gaussian_mul(dot(e,u),dot(f,v))
        alt=gaussian_mul(dot(e,v),dot(f,u))
        need(norm2(d)==norm2(alt)==1 and
             norm2((d[0]+alt[0],d[1]+alt[1]))==2, "complex reciprocal separation")
        cancel=((1,0),(-1,0))
        d=gaussian_mul(dot(e,u),dot(f,cancel))
        alt=gaussian_mul(dot(e,cancel),dot(f,u))
        need((d[0]+alt[0],d[1]+alt[1])==(0,0) and norm2(d)==norm2(alt)==1,
             "zero mixed permanent with positive reciprocal weight")
        for a,b in TARGETS:
            lists=[((u,)*a,(v,)*a,(e,)*a),((z,)*a,(f,)*a,(v,)*a)]
            if a==2:
                lists.extend((((e,f),(u,v),(z,u)),((e,f),(u,cancel),(v,z))))
            for cells in lists:
                W=[]
                for left in cells:
                    row=[]
                    for right in cells:
                        if a==2:
                            x=norm2(dot(left[0],right[0]))*norm2(dot(left[1],right[1]))
                            y=norm2(dot(left[0],right[1]))*norm2(dot(left[1],right[0]))
                            row.append(root_abs(x)+root_abs(y))
                        else:
                            row.append(factorial(a)*root_abs(norm2(dot(left[0],right[0]))**a))
                    W.append(row)
                perm=gram_permanent(cells[0]+cells[1]+cells[2]*(b-2))
                need(two_exceptional_budget(W,b)<=perm, "phase-sensitive PSD budget")
                tested+=1

            if a>2:
                singles=(u,v,e)
                for pair_cells in (((e,f),(u,cancel),(v,z)),((u,v),(e,f),(z,u))):
                    W=[]
                    for i,source in enumerate(pair_cells):
                        row=[]
                        for j,pivot in enumerate(pair_cells):
                            x=norm2(dot(source[0],pivot[0]))*norm2(dot(source[1],pivot[1]))
                            y=norm2(dot(source[0],pivot[1]))*norm2(dot(source[1],pivot[0]))
                            sing=norm2(dot(singles[i],singles[j]))
                            q=(root_abs(x)+root_abs(y))*root_abs(sing**(a-2))
                            row.append(q)
                            # Normalize target factors individually in the frame inequality.
                            lengths=[dot(z,z)[0] for z in pivot]
                            length=dot(singles[j],singles[j])[0]
                            frame=prod(sum(F(norm2(dot(w,z)),d) for z,d in zip(pivot,lengths))
                                       for w in source)*F(sing,length)**(a-2)
                            need(q*q<=F(factorial(a)**2,a**a)*frame*prod(lengths)*length**(a-2),
                                 "reciprocal pivot frame on orthogonal sectors")
                        W.append(row)
                    first=gram_permanent(pair_cells[0]+pair_cells[1]+pair_cells[2]*(b-2))
                    other=gram_permanent(singles[:2]+(singles[2],)*(b-2))
                    need(two_exceptional_budget(W,b)<=first*other**(a-2),"heterogeneous block budget")
                    tested+=1

            counts=Counter({0:1})
            for t,n in PROFILES[b].items():
                counts[sum(t)]+=n
            for h in (0,1,5,19):
                polys=[1]
                block=[comb(a,j)**2*factorial(a-j)*h**(2*(a-j)) for j in range(a+1)]
                for _ in range(b):
                    new=[0]*(len(polys)+a)
                    for i,c in enumerate(polys):
                        for j,d in enumerate(block):
                            new[i+j]+=c*d
                    polys=new
                perm=sum(factorial(j)*c for j,c in enumerate(polys))
                budget=factorial(a)**b*sum(n*(1+h*h)**(a*(b-s)) for s,n in counts.items())
                need(budget<=perm,"repeated vectors with private directions")
                tested+=1
            for h in (1,4,13):
                U,V,c=2,3,1
                diag=((U+h*h)*(V+h*h)+c)*(1+h*h)**(a-2)
                budget=sum(n*(U*V+c)**s*diag**(b-s) for s,n in counts.items())
                perm=0
                for i in range(b+1):
                    for j in range(b+1):
                        moment=factorial(i)*factorial(j)*sum(
                            comb(i,k)*comb(j,k)*U**(i-k)*V**(j-k)*c**k for k in range(min(i,j)+1))
                        perm+=comb(b,i)*comb(b,j)*h**(4*b-2*i-2*j)*moment
                singleton=sum(comb(b,i)*h**(2*(b-i))*factorial(i) for i in range(b+1))
                need(budget<=perm*singleton**(a-2),"full-rank complex block Gram")
                tested+=1
        return tested


    return exact_psd_checks()


def phase_examples(profiles):
    def check(ok, message):
        if not ok:
            raise RuntimeError(message)


    GRID = 1 << 24
    ACTIONS = {
        (6,1): (60,2, '010203040005 050402030100'),
        (6,2): (120,3, '010203040005 050402030100 000204010305'),
        (7,5): (168,2, '03010200040605 02000106030504'),
        (8,3): (1344,3, '0100030205040706 0203000106070405 0405060700010203 0002040603010705 0001040502030607'),
        (8,5): (336,3, '0102030405060007 0003060205010407 0706030205040100'),
        (9,8): (504,3, '010203040506000708 070306010504020008 000605040302010807'),
        (9,9): (1512,3, '010203040506000708 000204060103050708 070306010504020008 000605040302010807'),
        (10,7): (1440,3, '01020004050307080609 00010206070803040509 00050708010304060209 09010206050403080700'),
        (11,6): (7920,4, '09070a0306050401080002 030a020604000507010809'),
        (12,1): (7920,3, '040807010605000903020a0b 000504060201030709080a0b 0a060405020301070809000b 000405060102030708090b0a'),
        (12,2): (95040,5, '010200040503070806090a0b 000306020508010407090a0b 000804050106070302090a0b 090102060504030807000a0b 0001020708060503040a090b 000102060708030405090b0a'),
    }


    def elements(b, i):
        order, transitivity, raw = ACTIONS[b,i]
        identity = bytes(range(b))
        gens = [bytes.fromhex(s) for s in raw.split()]
        check(all(sorted(g) == list(identity) for g in gens), 'generator permutation')
        tabs = [bytes.maketrans(identity,g) for g in gens]
        transports = {0:identity}
        queue = deque([0])
        while queue:
            v = queue.popleft()
            for tab in tabs:
                w = tab[v]
                if w not in transports:
                    transports[w] = transports[v].translate(tab)
                    queue.append(w)
        check(len(transports) == b, 'point orbit')
        inverses = {v:bytes.maketrans(g,identity) for v,g in transports.items()}
        schreier = {g.translate(t).translate(inverses[t[v]])
                    for v,g in transports.items() for t in tabs}
        stabilizer, basis = {identity}, []
        for gen in sorted(schreier):
            if gen in stabilizer:
                continue
            basis.append(bytes.maketrans(identity,gen))
            queue = deque(stabilizer)
            while queue:
                g = queue.popleft()
                for t in basis:
                    h = g.translate(t)
                    if h not in stabilizer:
                        stabilizer.add(h)
                        queue.append(h)
            check(len(stabilizer) <= order//b, 'stabilizer bound')
        check(len(stabilizer)*b == order, 'action order')
        fiber = sum(h[:transitivity] == identity[:transitivity] for h in stabilizer)
        check(fiber*prod(range(b-transitivity+1,b+1)) == order, 'ordered-tuple orbit')
        for rep in transports.values():
            tab = bytes.maketrans(identity,rep)
            for h in stabilizer:
                yield h.translate(tab)


    def cycle_type(g):
        seen = bytearray(len(g))
        out = []
        for i in range(len(g)):
            if seen[i]:
                continue
            j, length = i, 0
            while not seen[j]:
                seen[j] = 1
                length += 1
                j = g[j]
            if length > 1:
                out.append(length)
        return tuple(sorted(out))

    def gmul(z,w):
        return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])


    def gnorm(z):
        return z[0]**2+z[1]**2


    def inner(u,v):
        pairs = [gmul((z[0],-z[1]),w) for z,w in zip(u,v)]
        return tuple(map(sum,zip(*pairs)))


    def polynomial(vectors):
        d = len(vectors[0])
        coeff = {(0,)*d:(1,0)}
        for v in vectors:
            out = {}
            for exponent,c in coeff.items():
                for j,z in enumerate(v):
                    if z == (0,0):
                        continue
                    e = exponent[:j]+(exponent[j]+1,)+exponent[j+1:]
                    x,y = out.get(e,(0,0))
                    h,k = gmul(c,z)
                    out[e] = x+h,y+k
            coeff = out
        return coeff


    def gram_per(vectors):
        return sum(prod(factorial(k) for k in e)*gnorm(c) for e,c in polynomial(vectors).items())


    def upper_abs(zsq):
        n = zsq*GRID**2
        k = isqrt(n)
        return k+(k*k!=n)


    def psd_checks(a,b,idx):
        # Conditional integration over two private directions in each cell.
        # All off-diagonal cross Grams have rank one; the cells can have rank three.
        cell_per,common = [],[]
        whole = [1]
        for i in range(b):
            factors = [((1,(i+j)%3-1),(1+(i+j)%2,1-j),((i+2*j)%3-1,1+j))
                       for j in range(a)]
            terms = [0]*(a+1)
            for (d,e,f),c in polynomial(factors).items():
                terms[d] += factorial(e)*factorial(f)*gnorm(c)
            cell_per.append(sum(factorial(d)*v for d,v in enumerate(terms)))
            common.append(factorial(a)*terms[a])
            out = [0]*(len(whole)+a)
            for h,c in enumerate(whole):
                for j,v in enumerate(terms):
                    out[h+j] += c*v
            whole = out
        per_private = sum(factorial(j)*v for j,v in enumerate(whole))
        # One factor in each of a orthogonal complex two-planes.
        layers = [[((1+(i+j)%3,(2*i+j)%4-1),((i*i+j)%5-2,1+(i+2*j)%3))
                   for i in range(b)] for j in range(a)]
        per_layers = prod(gram_per(layer) for layer in layers)
        layers_up = [[upper_abs(prod(gnorm(inner(layer[i],layer[j])) for layer in layers))
                      for j in range(b)] for i in range(b)]
        # Arbitrary complex pairs sharing three coordinates, with deliberately
        # misaligned phases, near parallel factors, orthogonality and repetitions.
        if a==2:
            cell = [[((1,0),(0,0),(0,0)),((0,0),(1,0),(0,0))],
                    [((1,0),(1,0),(0,1)),((1,0),(0,1),(1,0))]]
            for i in range(2,b):
                u = ((1,i%2),((i+1)%3-1,1),(i%3-1,0))
                v = u if i%4==0 else ((1,0),(i%2-1,i%3),(0,1+i%2))
                cell.append([u,v])
            pair_up = []
            for u,v in cell:
                row = []
                for x,y in cell:
                    d = gnorm(gmul(inner(x,u),inner(y,v)))
                    e = gnorm(gmul(inner(y,u),inner(x,v)))
                    row.append(upper_abs(d)+upper_abs(e))
                pair_up.append(row)
            check(pair_up[0][1]==2*GRID,'opposed-sector phase example')
            per_pairs = gram_per([u for pair in cell for u in pair])
        # Rotated complete orthogonal bases saturate *every* normalized weight.
        bases = []
        diag = 1
        for i in range(b):
            u = [(1+(i+j*j)%3,(i*i+2*j)%5-2) for j in range(a)]
            h = sum(gnorm(z) for z in u)
            diag *= h**(2*a)
            for j in range(a):
                vector = []
                for r in range(a):
                    x,y = gmul(u[r],(u[j][0],-u[j][1]))
                    vector.append(((h if r==j else 0)-2*x,-2*y))
                bases.append(vector)
        check(ACTIONS[b,idx][0]*diag<=gram_per(bases),'complex orthogonal bases PSD test')
        total_private,total_layers,total_pairs = 0,0,0
        for g in elements(b,idx):
            total_private += prod(cell_per[j] if k==j else common[j] for j,k in enumerate(g))
            total_layers += prod(layers_up[j][k] for j,k in enumerate(g))
            if a==2:
                total_pairs += prod(pair_up[j][k] for j,k in enumerate(g))
        check(total_private<=per_private,'private-noise exact PSD test')
        check(total_layers<=per_layers*GRID**b,'complex two-plane layer PSD test')
        if a==2:
            check(total_pairs<=per_pairs*GRID**b,'interfering complex-pair PSD test')
        return 3+int(a==2)


    six_points(elements,cycle_type)
    for key in ACTIONS:
        check(Counter(cycle_type(g) for g in elements(*key))==profiles[key],"profile cross-check")
    return sum(psd_checks(a,b,i) for a in (3,2) for b,i in ACTIONS
               if a==3 or (b,i) not in ((8,5),(9,8)))


def affine_examples(profiles):
    check = top_check
    def orbit_sizes(b):
        return (8,7,6,4) if b == 8 else (9,8,7,3)


    def group(b):
        if b == 8:
            basis = [(u,v,w) for u in range(1,8) for v in range(1,8) if v!=u
                     for w in range(1,8) if w not in (u,v,u^v)]
            return [tuple(s ^ (u if i&1 else 0) ^ (v if i&2 else 0)
                          ^ (w if i&4 else 0) for i in range(8))
                    for u,v,w in basis for s in range(8)]
        # F_8 in the polynomial basis modulo X^3+X+1; point 8 is infinity.
        def mul(x,y):
            z = 0
            while y:
                if y&1:
                    z ^= x
                x <<= 1
                if x&8:
                    x ^= 11
                y >>= 1
            return z
        inv = {x:next(y for y in range(1,8) if mul(x,y)==1) for x in range(1,8)}
        points = range(9)
        elements = []
        for h,k,l,m in product(range(8),repeat=4):
            if not (mul(h,m)^mul(k,l)):
                continue
            if next(v for v in (h,k,l,m) if v) != 1:
                continue
            mobius = []
            for x in points:
                top,bot = (h,l) if x==8 else (mul(h,x)^k,mul(l,x)^m)
                mobius.append(mul(top,inv[bot]) if bot else 8)
            fr = list(points)
            for _ in range(3):
                elements.append(tuple(mobius[x] for x in fr))
                fr = [mul(x,x) if x!=8 else 8 for x in fr]
        return elements


    def cycle_type(g):
        seen, lengths = set(), []
        for i in range(len(g)):
            if i in seen:
                continue
            j, k = i, 0
            while j not in seen:
                seen.add(j)
                k += 1
                j = g[j]
            if k > 1:
                lengths.append(k)
        return tuple(sorted(lengths))


    @lru_cache(None)
    def action(b):
        gs = group(b)
        check(len(set(gs))==len(gs)==prod(orbit_sizes(b)), "action order")
        base = (0,1,2,4) if b==8 else (8,0,1,2)
        stab = gs
        for i,k in zip(base,orbit_sizes(b)):
            check(len({g[i] for g in stab})==k, "base orbit")
            stab = [g for g in stab if g[i]==i]
        check(len(stab)==1 and len({(g[0],g[1]) for g in gs})==b*(b-1),
              "base and double transitivity")
        profile = Counter(cycle_type(g) for g in gs)
        check(profile.pop(())==1, "identity")
        if b==8:
            by_direction = {d:{(i,i^d) for i in range(8) if i<(i^d)} for d in range(1,8)}
            expected = {frozenset(pair) for lines in by_direction.values()
                        for pair in combinations(lines,2)}
            actual = {frozenset((i,j) for i,j in enumerate(g) if i<j)
                      for g in gs if cycle_type(g)==(2,2)}
            check(expected==actual and len(actual)==profile[2,2]==42, "parallel pairs")
        return gs,profile


    def gmul(z,w):
        r,s = z
        h,k = w
        return r*h-s*k,r*k+s*h


    def sq(z):
        return z[0]**2+z[1]**2


    def inner(u,v):
        terms = [gmul((r,-s),w) for (r,s),w in zip(u,v)]
        return tuple(map(sum,zip(*terms)))


    def norm_product(vectors):
        d = len(vectors[0])
        coeff = {(0,)*d:(1,0)}
        for v in vectors:
            new = {}
            for alpha,c in coeff.items():
                for j,w in enumerate(v):
                    if w==(0,0):
                        continue
                    beta = alpha[:j]+(alpha[j]+1,)+alpha[j+1:]
                    r,s = new.get(beta,(0,0))
                    h,k = gmul(c,w)
                    new[beta] = r+h,s+k
            coeff = new
        return sum(prod(factorial(j) for j in alpha)*sq(c) for alpha,c in coeff.items())


    def opposed_blocks(a,b,expected):
        gs,_ = action(b)
        n = 4 if a==2 else 2
        g = next(h for h in gs if cycle_type(h)==(2,)*n)
        pairs = [(i,j) for i,j in enumerate(g) if i<j]
        check(len(pairs)==n,"separated blocks")
        basis = [((1,0),(0,0)),((0,0),(1,0))]
        rotated = [((1,0),(0,1)),((1,0),(0,-1))]
        d = gmul(inner(basis[0],rotated[0]),inner(basis[1],rotated[1]))
        e = gmul(inner(basis[0],rotated[1]),inner(basis[1],rotated[0]))
        check(d==(-e[0],-e[1]) and sq(d)==1,"opposite mixed phases")
        p = norm_product(basis)
        q = norm_product(rotated)
        per = (norm_product(basis+rotated)*factorial(2)**(a-2))**n
        W = [[int(i==j) for j in range(b)] for i in range(b)]
        for i,j in pairs:
            W[i][i],W[j][j] = p,q
            W[i][j] = W[j][i] = 2
        total = sum(prod(W[i][j] for i,j in enumerate(h)) for h in gs)
        ratio = F(per,(p*q)**n)
        check(ratio==expected and total<=per,"opposed complex PSD test")
        return ratio


    def private_noise(a,b,noise):
        # Each physical factor has one common coordinate and its own private one.
        gs,_ = action(b)
        cell_per, moved = [],[]
        all_terms = [1]
        def times_linear(poly,v,c):
            return [v*(poly[j] if j<len(poly) else 0)+(c*poly[j-1] if j else 0)
                    for j in range(len(poly)+1)]
        for i in range(b):
            local = [1]
            for j in range(a):
                c = sq((1+(i+j)%2,(2*i+j)%5-2))
                v = (noise*(1+j%2))**2
                local = times_linear(local,v,c)
                all_terms = times_linear(all_terms,v,c)
            cell_per.append(sum(factorial(k)*n for k,n in enumerate(local)))
            moved.append(factorial(a)*local[-1])
        per = sum(factorial(k)*n for k,n in enumerate(all_terms))
        total = sum(prod(cell_per[i] if i==j else moved[i] for i,j in enumerate(g))
                    for g in gs)
        check(total<=per,"full-rank private-direction PSD test")


    def dense_phases(a,b):
        # Independent Gaussian-integer polynomial norm and outward radical arithmetic.
        gs,_ = action(b)
        cells = [[((1,0),(0,0),(0,0)),((0,0),(1,0),(0,0))],
                 [((1,0),(1,0),(0,1)),((1,0),(0,1),(1,0))]]
        for i in range(2,b):
            u = ((1,i%2),((i+1)%3-1,1),(i%3-1,0))
            v = u if i%4==0 else ((1,0),(i%2-1,i%3),(0,1+i%2))
            cells.append([u,v])
        extra = [((1,i%3),(i%2,1)) for i in range(b)]
        per = norm_product([v for cell in cells for v in cell])
        if a==3:
            per *= norm_product(extra)
        grid = 1<<24
        def mod_upper(n):
            v = n*grid*grid
            r = isqrt(v)
            return r+(r*r<v)
        W = []
        for i,(u,v) in enumerate(cells):
            row = []
            for j,(h,k) in enumerate(cells):
                d = gmul(inner(u,h),inner(v,k))
                e = gmul(inner(u,k),inner(v,h))
                if (i,j)==(0,1):
                    check(sq(d)==sq(e)==1 and sq((d[0]+e[0],d[1]+e[1]))==2,
                          "quadrature mixed phases")
                q = sq(inner(extra[i],extra[j])) if a==3 else 1
                row.append(mod_upper(sq(d)*q)+mod_upper(sq(e)*q))
            W.append(row)
        total = sum(prod(W[i][j] for i,j in enumerate(g)) for g in gs)
        check(total<=per*grid**b,"dense phase-sensitive PSD test")


    for a,b,value in ((2,9,81),(3,8,36),(2,8,81)):
        check(action(b)[1]=={t:n for t,n in profiles[b,3 if b==8 else 9].items() if t},
              "affine/projective action cross-check")
        opposed_blocks(a,b,value)
        for noise in (1,3):
            private_noise(a,b,noise)
        dense_phases(a,b)
    return 12


def mathieu_examples():
    check = top_check
    N = 12
    ORDER = 95040
    GENERATORS = (
        "010200040503070806090a0b", "000306020508010407090a0b",
        "000804050106070302090a0b", "090102060504030807000a0b",
        "0001020708060503040a090b", "000102060708030405090b0a",
    )
    CENSUS = {
        (2,)*4: 495, (2,)*6: 396, (2, 2, 4, 4): 2970, (2, 3, 6): 15840,
        (2, 8): 11880, (2, 10): 9504, (3,)*3: 1760, (3,)*4: 2640,
        (4, 4): 2970, (4, 8): 11880, (5, 5): 9504, (6, 6): 7920,
        (11,): 17280,
    }


    def cycle_type(g):
        used = 0
        parts = []
        for i in range(N):
            if used >> i & 1:
                continue
            j, size = i, 0
            while not used >> j & 1:
                used |= 1 << j
                j, size = g[j], size+1
            if size > 1:
                parts.append(size)
        return tuple(sorted(parts))


    def group_check():
        identity = bytes(range(N))
        gens = [bytes.fromhex(s) for s in GENERATORS]
        check(all(sorted(g) == list(identity) for g in gens), "permutation generators")
        levels = []
        for i in range(5):
            tables = [bytes.maketrans(identity, g) for g in gens]
            orbit = {i: identity}
            todo = [i]
            for v in todo:
                for t in tables:
                    w = t[v]
                    if w not in orbit:
                        orbit[w] = orbit[v].translate(t)
                        todo.append(w)
            check(len(orbit) == N-i, "ordered base orbit")
            inverses = {v: bytes.maketrans(g, identity) for v, g in orbit.items()}
            gens = sorted({g.translate(t).translate(inverses[t[v]])
                           for v, g in orbit.items() for t in tables} - {identity})
            levels.append([bytes.maketrans(identity, g) for g in orbit.values()])
        check(not gens, "pointwise base stabilizer")
        def stream(i):
            if i == len(levels):
                yield identity
            else:
                for h in stream(i+1):
                    for t in levels[i]:
                        yield h.translate(t)
        counts = Counter()
        witness_24 = None
        for g in stream(0):
            ct = cycle_type(g)
            counts[ct] += 1
            if witness_24 is None and ct == (2, 2, 2, 2):
                witness_24 = g
        check(counts.pop(()) == 1 and counts == CENSUS and sum(counts.values())+1 == ORDER,
              "Mathieu class counts")
        check(witness_24 is not None and witness_24.translate(bytes.maketrans(identity, witness_24)) == identity,
              "M_12 four-transposition witness")
        # By sharp 5-transitivity (trivial pointwise 5-point stabilizer above), no nonidentity element
        # fixes >=5 points; hence no proper nonempty subproduct of the four disjoint transpositions
        # of witness_24 lies in M_12 (each such subproduct fixes at least 6 points).
        check(sum(witness_24[j] == j for j in range(N)) == 4, "four-transposition fixed count")

    def gmul(z, w):
        x,y = z
        u,v = w
        return x*u-y*v, x*v+y*u


    def gadd(z, w):
        return z[0]+w[0], z[1]+w[1]


    def conj(z):
        return z[0], -z[1]


    def norm(z):
        return z[0]**2+z[1]**2


    def inner(u, v):
        w = (0,0)
        for a,b in zip(u,v):
            w = gadd(w, gmul(conj(a),b))
        return w


    def gram_per(vectors):
        terms = {tuple(0 for _ in vectors[0]):(1,0)}
        for v in vectors:
            nxt = {}
            for alpha, c in terms.items():
                for j, z in enumerate(v):
                    if norm(z):
                        beta = alpha[:j]+(alpha[j]+1,)+alpha[j+1:]
                        nxt[beta] = gadd(nxt.get(beta,(0,0)), gmul(c,z))
            terms = nxt
        return sum(norm(c)*prod(factorial(j) for j in alpha) for alpha,c in terms.items())


    def pair_block(a, phase, noise):
        L = 4
        endpoint = (0,-L) if phase == 0 else (0,L)
        first = (0,L) if phase == 0 else (L,0)
        shared = [((L,0),(0,0)), ((0,0),(L,0)), ((L,0),first), ((L,0),endpoint)]
        vec = [u+tuple((noise if i==j else 0,0) for j in range(4))
               for i,u in enumerate(shared)]
        A, B = vec[:2],vec[2:]
        d = gmul(inner(A[0],B[0]), inner(A[1],B[1]))
        e = gmul(inner(A[0],B[1]), inner(A[1],B[0]))
        if phase == 0:
            check(norm(gadd(d,e)) == 0 and norm(d) > 0, "complete phase cancellation")
        else:
            check(gmul(d,conj(e))[1] != 0, "nonreal relative phase")
        check(norm(d) == norm(e) == L**8, "two equal mixed moduli")
        P = gram_per(A)*gram_per(B)
        R, x = F(gram_per(vec),P), F(4*L**8,P)
        if a == 3:
            u, v = ((1,0),(0,0),(0,0)), ((1,0),(1,0),(0,1))
            P = gram_per([u])*gram_per([v])
            R *= F(gram_per([u,v]),P)
            x *= F(norm(inner(u,v)),P)
        return R,x


    def polynomial_product(a,b):
        out = [0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j] += x*y
        return out


    def moment(coeff):
        return sum(factorial(j)*v for j,v in enumerate(coeff))


    def psd_checks(a):
        tests = 0
        for noise in (0,1,2):
            for phases in ((0,0,0,0),(0,1,0,1),(1,1,1,1)):
                pieces = [pair_block(a,phase,noise) for phase in phases]
                R = prod(r for r,x in pieces)
                total = 1+prod(x for r,x in pieces)
                check(total <= R, "four disjoint phase-sensitive Gram blocks")
                if noise == 0 and not any(phases):
                    expected = (81, 2) if a == 2 else (256, F(82,81))
                    check((R,total) == expected, "interior cancellation example")
                tests += 1
        for h in (0,1,2,3):
            # Repeated vector per cell, shared direction plus an imaginary private component.
            q = [comb(a,j)**2*factorial(a-j)*h**(2*(a-j)) for j in range(a+1)]
            P = moment(q)
            check(P == factorial(a)*(1+h*h)**a, "repeated-vector cell")
            coeff = [1]
            for _ in range(N):
                coeff = polynomial_product(coeff,q)
            total = P**N + sum(n*P**(N-sum(t))*factorial(a)**sum(t) for t,n in CENSUS.items())
            check(total <= moment(coeff), "dense repeated-vector Gram")
            tests += 1
        for h in (1,2,4):
            # Independent private coordinates for every physical factor.
            q, common = [1],factorial(a)
            for r in range(a):
                c = (1+r,2-r)
                q = polynomial_product(q,[(h+r)**2,norm(c)])
                common *= norm(c)
            coeff = [1]
            for _ in range(N):
                coeff = polynomial_product(coeff,q)
            P = moment(q)
            total = P**N + sum(n*P**(N-sum(t))*common**sum(t) for t,n in CENSUS.items())
            check(total <= moment(coeff), "full-rank private-coordinate Gram")
            tests += 1
        vec, cells = [],1
        for i in range(N):
            v = [(1+(i+j*j)%3,(i*i+2*j)%5-2) for j in range(a)]
            h = sum(map(norm,v))
            columns = []
            for j in range(a):
                col = []
                for r in range(a):
                    x,y = gmul(v[r],conj(v[j]))
                    col.append(((h if r==j else 0)-2*x,-2*y))
                columns.append(tuple(col))
            check(all(inner(u,v) == ((h*h if j==k else 0),0)
                      for j,u in enumerate(columns) for k,v in enumerate(columns)),
                  "complex orthogonal basis")
            vec.extend(columns)
            cells *= h**(2*a)
        check(ORDER*cells <= gram_per(vec), "dense unit reciprocal weights")
        return tests+1


    group_check()
    return sum(psd_checks(a) for a in (3,2))


def stage_companion_checks():


    ZERO = (0, 0)
    ONE = (1, 0)
    SCALE = 1 << 36


    def check(condition, message):
        if not condition:
            raise RuntimeError(message)


    def add(z, w):
        return z[0] + w[0], z[1] + w[1]


    def mul(z, w):
        return z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0]


    def sq(z):
        return z[0] ** 2 + z[1] ** 2


    def inner(x, y):
        return (sum(a*c + b*d for (a, b), (c, d) in zip(x, y)),
                sum(a*d - b*c for (a, b), (c, d) in zip(x, y)))


    def vector(dimension, entries):
        v = [ZERO] * dimension
        for k, z in entries.items():
            v[k] = z
        return tuple(v)


    def gram(vectors):
        return [[inner(x, y) for y in vectors] for x in vectors]


    def permanent(rows, gaussian=False):
        """Subset DP with either integer or Gaussian-integer entries."""
        n = len(rows)
        size = 1 << n
        zero = ZERO if gaussian else 0
        dp = [zero] * size
        dp[0] = ONE if gaussian else 1
        for mask in range(size - 1):
            old = dp[mask]
            if old == zero:
                continue
            row = rows[bin(mask).count("1")]
            free = (size - 1) ^ mask
            while free:
                bit = free & -free
                free ^= bit
                z = row[bit.bit_length() - 1]
                if z != zero:
                    index = mask | bit
                    if gaussian:
                        dp[index] = add(dp[index], mul(old, z))
                    else:
                        dp[index] += old * z
        return dp[-1]


    def occupations(vectors):
        """Unnormalized occupation weights in an orthonormal mode basis."""
        d = len(vectors[0])
        coefficients = {(0,) * d: ONE}
        for v in vectors:
            updated = {}
            for index, z in coefficients.items():
                for j, w in enumerate(v):
                    if w == ZERO:
                        continue
                    target = index[:j] + (index[j] + 1,) + index[j+1:]
                    updated[target] = add(updated.get(target, ZERO), mul(z, w))
            coefficients = updated
        return {index: sq(z) * prod(factorial(k) for k in index)
                for index, z in coefficients.items() if z != ZERO}


    def fock(vectors):
        return sum(occupations(vectors).values())


    def sqrt_bounds(n, denominator=1):
        """Endpoints in units of 1/SCALE for sqrt(n/denominator)."""
        scaled = n * SCALE ** 2
        lo = isqrt(scaled // denominator)
        hi = lo + (lo * lo * denominator != scaled)
        return lo, hi


    def abs_block_bounds(matrix):
        # Each permutation product is one square root of an integer.
        n = len(matrix)
        lo = hi = 0
        for perm in permutations(range(n)):
            norm = prod(sq(matrix[i][j]) for i, j in enumerate(perm))
            lower, upper = sqrt_bounds(norm)
            lo += lower
            hi += upper
        return lo, hi


    def principal_per(matrix):
        re, im = permanent(matrix, True)
        check(im == 0 and re >= 0, "invalid Gram permanent")
        return re


    def intervals_for_blocks(matrix, a):
        n = len(matrix)
        b = n // a
        lower = [[0] * b for _ in range(b)]
        upper = [[0] * b for _ in range(b)]
        for i in range(b):
            for j in range(i, b):
                block = [row[j*a:(j+1)*a] for row in matrix[i*a:(i+1)*a]]
                lo, hi = abs_block_bounds(block)
                lower[i][j] = lower[j][i] = lo
                upper[i][j] = upper[j][i] = hi
        return permanent(lower), permanent(upper)


    def sample_root(d, rng):
        while True:
            v = tuple((rng.randrange(-2, 3), rng.randrange(-2, 3)) for _ in range(d))
            if any(z != ZERO for z in v):
                return v


    def pair_cases(b, rng):
        n = 2*b
        for j in range(3):
            d = j + 2
            for _ in range(3):
                yield "low rank", [sample_root(d, rng) for _ in range(n)]
        units = (ONE, (0, 1), (-1, 0), (0, -1))
        for j in range(3):
            # Cyclic complex phases, each root with a private or shared direction.
            cells = []
            for i in range(b):
                for k in range(2):
                    t = 2*i + k
                    v = {t: (4+j, 0), (t+2) % n: units[(i+k+j) % 4],
                         (t+3) % n: units[(2*i+k+j+1) % 4]}
                    cells.append(vector(n, v))
            yield "sparse cycle", cells
        for j in range(3):
            # Mutually orthogonal sectors, including frustrated triangle phases.
            d = b + 2
            cells = []
            for i in range(b):
                for k in range(2):
                    off = k*d
                    v = {off+i: (j+2, 0), off+(i+1) % b: units[(i+j+k) % 4],
                         off+b: units[(i+2*k) % 4], off+b+1: units[(i*j+k) % 4]}
                    cells.append(vector(2*d, v))
            yield "sectors", cells
        for j in range(3):
            # Nearly parallel roots or nearly orthogonal rotations in each pair.
            cells = []
            for i in range(b):
                s = units[i % 4]
                cells.append(vector(b+2, {0: (3, 0), 1: s, i+2: ONE}))
                cells.append(vector(b+2, {0: (3 if j < 2 else 1, 0),
                                           1: mul((1 if j == 0 else -3, 0), s),
                                           i+2: units[(i+j+1) % 4]}))
            yield "perturbed pairs", cells
        cells = [vector(n, {i: ONE}) for i in range(n)]
        yield "orthogonal", cells
        cells = []
        for i in range(b):
            p, q = (i+1, 1), (2-i, 2+i % 3)
            cells.extend([(p, q), ((-q[0], q[1]), (p[0], -p[1]))])
        yield "rotated orthogonal pairs", cells
        # Put a nontrivial complex pair interaction on disjoint two-cell components.
        cells = []
        for i in range(b):
            s = 4*(i//2)
            if i % 2:
                cells.extend([vector(n, {s: ONE, s+1: (0, 1), s+2: (8, 0)}),
                              vector(n, {s: (1, 1), s+1: ONE, s+3: (8, 0)})])
            else:
                cells.extend([vector(n, {s: ONE}), vector(n, {s+1: ONE})])
        yield "near equality", cells


    def stress_pairs():
        rng = Random(261207595)
        total_count = 0
        for b in (5, 6, 7):
            count = 0
            largest = Fraction(0)
            for name, roots in pair_cases(b, rng):
                mat = gram(roots)
                full = principal_per(mat)
                if len(roots[0]) <= 4:
                    check(full == fock(roots), "Wick cross-check")
                lo, hi = intervals_for_blocks(mat, 2)
                right = full * SCALE**b
                check(0 < lo <= hi <= right, f"pair interval at b={b}, {name}")
                if name == "rotated orthogonal pairs":
                    diagonal_product = prod(sq(mat[2*i][2*i]) for i in range(b))
                    check(lo == hi == factorial(b)*diagonal_product*SCALE**b,
                          "rotated pairs attain all unit weights")
                if hi < right:
                    largest = max(largest, Fraction(hi, right))
                count += 1
            # Round up so the printed strict-case bound is itself a certificate.
            ppb = -(-largest.numerator * 10**9 // largest.denominator)
            total_count += count
        return total_count


    def absolute_counterexamples():
        # 3I-J is the Gram of e1-e2, e2-e3, e3-e1. Identity padding.
        simplex = [[(2 if i == j else -1, 0) for j in range(3)] for i in range(3)]
        check(principal_per(simplex) == 12, "simplex permanent")
        check(abs_block_bounds(simplex) == (16*SCALE, 16*SCALE), "simplex absolute permanent")
        for b in (2, 5, 6, 7):
            check(16**b > 12**b, "direct sum counterexample")
        a = 32
        signs = [[(-1)**bin(i & j).count("1") for j in range(a)] for i in range(a)]
        check(all(sum(x*y for x, y in zip(signs[i], signs[j])) == a*(i == j)
                  for i in range(a) for j in range(a)), "Sylvester orthogonality")
        check(factorial(a)**2 > a**a * comb(2*a, a), "off-diagonal counterexample")
        check(factorial(22)**2 > 22**22 * comb(44, 22), "Fourier threshold")
        check(22*(22-10)-5 > 0, "positive factorial ratio tail")


    def stress_larger_blocks():
        rng = Random(19662612)
        total_count = 0
        for b in (5, 6, 7):
            for a in (3, 4):
                # Dense singular Grams, with distinct internal products and complex phases.
                for j in range(4):
                    cells = []
                    for i in range(b):
                        cell = []
                        for k in range(a):
                            z = (rng.randrange(-2, 3), rng.randrange(-2, 3))
                            cell.append(((3 + (i+k+j) % 2, 0), z))
                        cells.append(cell)
                    norms = prod(fock(cell) for cell in cells)
                    full = fock([x for cell in cells for x in cell])
                    check(factorial(b) * norms <= full, "dense reciprocal upper bound")
                    total_count += 1
                # Separate a sectors with one root of each color per cell.
                sectors = [[sample_root(3, rng) for _ in range(b)] for _ in range(a)]
                grams = [gram(sector) for sector in sectors]
                weight = [[sqrt_bounds(prod(sq(g[i][j]) for g in grams))[1]
                           for j in range(b)] for i in range(b)]
                check(permanent(weight) <= SCALE**b * prod(principal_per(g) for g in grams),
                      "sector stress")
                total_count += 1
                # A direct sum of coupled pairs (and a singleton if b is odd).
                # Each first block spans the first a coordinates. The unused second
                # half of the other block is removed by a limiting reciprocal metric.
                right = upper = diagonal = 1
                for j in range(b//2):
                    x = [vector(2*a, {k: (3, 0), (k+1) % a: (1, 1)}) for k in range(a)]
                    y = [vector(2*a, {k: (1, j+1), (k+1) % a: (0, 1),
                                        a+k: (11, 0), a+(k+1) % a: (1, -1)})
                         for k in range(a)]
                    px = principal_per(gram(x))
                    py = principal_per(gram(y))
                    projected = principal_per(gram([v[:a] for v in y]))
                    full = principal_per(gram(x+y))
                    upper *= px * (py+projected)
                    right *= full
                    diagonal *= px*py
                # The odd singleton has unit permanent and orthogonal support.
                check(upper <= right < factorial(b)*diagonal, "sparse projection stress")
                total_count += 1
        return total_count


    def occupancy_checks():
        # Orthogonal incoming modes (unnormalized Walsh columns with row phases)
        # with different occupations and noncommuting projections onto output spans.
        d = 8
        phases = [ONE, (0, 1), (-1, 0), (0, -1), (1, 0), (0, -1), (0, 1), (-1, 0)]
        basis = [tuple(mul(phases[i], ((-1)**bin(i & j).count("1"), 0))
                       for i in range(d)) for j in range(d)]
        for multiplicities in ((1, 1, 1, 1), (2, 1, 1), (2, 2)):
            a = sum(multiplicities)
            y = [basis[j] for j, m in enumerate(multiplicities) for _ in range(m)]
            weights = occupations(y)
            py = sum(weights.values())
            for root in ((1, 1, 1, 1), (2, 2), (3, 1), (4,)):
                x = [vector(d, {j: ONE}) for j, m in enumerate(root) for _ in range(m)]
                px = prod(factorial(m) for m in root)
                d0 = len(root)
                ratio = Fraction(principal_per(gram(x+y)), px*py)
                weighted = sum(mass * prod(comb(m+alpha[j], m) for j, m in enumerate(root))
                               for alpha, mass in weights.items())
                check(ratio == Fraction(weighted, py), "number-operator identity")
                event = Fraction(sum(mass for alpha, mass in weights.items()
                                     if sum(alpha[:d0]) == a), py)
                m = max(multiplicities)
                for i in range(d0):
                    mean = Fraction(sum(mass*alpha[i] for alpha, mass in weights.items()), py)
                    second = Fraction(sum(mass*alpha[i]*(alpha[i]-1)
                                          for alpha, mass in weights.items()), py)
                    check(mean <= m and second <= 2*mean**2, "factorial moment")
                # z=37/100 at M=1, z=1/8 at M=2. Both are inside the analytic range.
                z = Fraction(37, 100) if m == 1 else Fraction(1, 8)
                check((1-m*z)**(-(1+2*m)) <= (2+2*m)**m, "rational exponential base")
                generating = sum(mass*(1+z)**sum(alpha[:d0])
                                 for alpha, mass in weights.items()) / py
                check(1 + ((1+z)**a-1)*event <= generating <= ratio,
                      "occupation generating bounds")
                if m == 1 and max(root) == 1:
                    check(1 + comb(a, 2)*event <= ratio, "two-particle coefficient")


    def scalar_checks():
        def star_terms(u, k):
            t = F(2*u, k*(k+2))
            check(t <= 1, "admissible star parameter")
            return (u*(1-t), t*k, t*k*k)
        # Negative and zero strengths use only the cut. Sample both boundaries.
        for u, k in product((-2, -1, 0), (1, 2, 3, 4)):
            check(max(star_terms(u, k)) <= 0, "nonpositive star coefficients")
        theta = Fraction(3, 4)
        check(star_terms(3, 2) == (F(3, 4), F(3, 2), 3), "three-cell star")
        check(theta*4 == 3 and (3*(1-theta) + 4*theta)/3 == Fraction(5, 4)
              and 4*theta/3 == 1, "three-block coefficients")
        # The squared-variable AM-GM identity has degree <= 3 in each variable.
        # Four distinct values per variable certify the polynomial identity.
        for x, y, z in product(range(4), repeat=3):
            check((x+y+z)*(x*y+y*z+z*x)-9*x*y*z ==
                  x*(y-z)**2+y*(z-x)**2+z*(x-y)**2, "three-variable identity")
        # Downstream applications of the tuned star: endpoint chord comparisons.
        for a in (3,4):
            slope = a*(1-F(2*a,15)+F(4,5))
            A, B, C = star_terms(a, 3)
            check(A+2*B == slope and C > 0, "three-pivot coefficients")
            check((1+slope)**100>=(1+a)**111, "three-pivot chord")
        A, B, C = star_terms(4, 4)
        check(A+2*B == C == F(16, 3), "quartic coefficients")
        for t in (0,1,3):
            check((1+F(16,9)*(t+max(0,t-1)))**5 >= (1+F(4*t,3))**6,
                  "quartic chord")
        check(100**3 < 4*63**3, "37/100 is an admissible orthogonal tilt")
        for a, b in ((6, 5), (7, 6), (9, 7)):
            check(comb(a, 2)*6*(b//2) >= b*(b-1)*(2*b-1), "finite all-top examples")
        check(1+2*4 < 2**4 <= comb(10, 2), "higher-cut frame example")
        check(sum(Fraction(1, factorial(j)) for j in range(5))+Fraction(1,100) < Fraction(11,4),
              "bound on e")
        check(factorial(15)*4**14 > 2**7*factorial(7)*11**14 and 17*16 > 121,
              "two-plane base and ratio")
        x = [(ONE, ZERO), (ZERO, ONE)]
        y = [(ONE, ONE), (ONE, (-1, 0))]
        check(fock(x+y) == 3*fock(x)*fock(y), "two-block marginal obstruction")
        check(abs_block_bounds([row[2:] for row in gram(x+y)[:2]]) == (2*SCALE, 2*SCALE),
              "unit-weight marginal obstruction")
        xx = [x[0], y[0], x[1], ((-1, 0), ONE)]
        # W for first roots xx and a common orthogonal unit second root.
        v = [1, -1, 1, -1]
        check(sum(v[i]*v[j]*isqrt(sq(inner(xx[i], xx[j])))
                  for i in range(4) for j in range(4)) == -2, "indefinite weight")


    def power_checks():
        roots = [((1, 1), ONE), (ONE, (0, 1)), ((-1, 1), (2, 0)), ((2, 1), (-1, 0))]
        for b in (2, 3, 4):
            block = roots[:b]
            mat = gram(block)
            diagonal = prod(mat[i][i][0] for i in range(b))
            p = fock(block)
            physical = [Fraction(fock(block*m), factorial(m)**b * diagonal**m)
                        for m in (1, 2, 3, 4)]
            check(physical[0]**2 <= physical[1] <= physical[2] <= physical[3],
                  "duplicate packet and radial monotonicity")
            check(permanent([[sq(v) for v in row] for row in mat]) <= p*p,
                  "power-block square estimate")
            check(sum(comb(b, k) for k in range(b+1)) == 2**b, "purity coefficients")


    def kernel_examples():
        # Heisenberg order 27. Two equal central types vs two inverse types.
        q = list(product(range(3), repeat=2))
        def heis(g, h):
            x, y, z = g
            u, v, w = h
            return (x+u) % 3, (y+v) % 3, (z+w+x*v) % 3
        for u, v in product(q, repeat=2):
            g, h = u+(0,), v+(0,)
            gh, hg = heis(g, h), heis(h, g)
            check(gh[:2] == hg[:2] and (gh[2]-hg[2]) % 3 == (u[0]*v[1]-u[1]*v[0]) % 3,
                  "central commutator")
        for m, expected in ((2, 1), (0, 9)):
            rad = [u for u in q if all(m*(u[0]*v[1]-u[1]*v[0]) % 3 == 0 for v in q)]
            check(len(rad) == expected, "radical comparison")
        # The three overlapping projections of G^3: a direct Cauchy-Schwarz
        # test with G=S3, arbitrary strictly positive integer functions.
        g = list(permutations(range(3)))
        pairs = list(product(g, repeat=3))
        check(len(set((x,y) for x,y,z in pairs))==len(g)**2<len(pairs), "noninjective coordinate")
        check(len({((x,y),(y,z),(z,x)) for x,y,z in pairs})==len(pairs), "joint injection")
        rng = Random(1966)
        fs = [{(x, y): rng.randrange(1, 8) for x, y in product(g, repeat=2)} for _ in range(3)]
        value = sum(fs[0][x,y]*fs[1][y,z]*fs[2][z,x] for x,y,z in product(g, repeat=3))
        check(value**2 <= prod(sum(v*v for v in f.values()) for f in fs), "overlapping projections")


    def run_companion_checks():
        absolute_counterexamples()
        scalar_checks()
        occupancy_checks()
        power_checks()
        kernel_examples()
        n_pairs = stress_pairs()
        n_larger = stress_larger_blocks()
        n_total = n_pairs + n_larger
        check(n_pairs == 63 and n_larger == 36 and n_total == 99, "Companion PSD instance count")
        print(f'[Examples] Block and kernel examples passed ({n_total} reciprocal PSD instances)')
        return n_total
    return run_companion_checks()

# ============================================================================
# Main global assembly & zero-exception ledger verification
# ============================================================================
def main():
    source = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(source)
    for node in ast.walk(tree):
        top_check(not isinstance(node, ast.Assert), "AST audit failed: ast.Assert present")
        top_check(
            not (isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))),
            "AST audit failed: inexact float/complex literal present",
        )
    print("[AST] Verified 0 ast.Assert nodes and 0 float/complex literals")

    alg_hists, alg_profiles, alg_bsgs = build_exact_algebraic_inventories()
    ok, small_map, parents, profiles, psd1 = stage_census(alg_hists, alg_profiles, alg_bsgs)
    counts = (psd1, structured_examples(profiles), phase_examples(profiles),
              affine_examples(profiles), mathieu_examples(), stage_companion_checks())
    top_check(counts==(173,154,69,12,34,99),f"PSD regression counts {counts}")
    print(f"[Examples] {sum(counts)} exact PSD tests {counts}", flush=True)
    ok.update(stage_residual(small_map, profiles, parents, ok))
    for child,parent in parents.items():
        for a in range(2,11):
            if (*parent,a) in ok:
                ok.add((*child,a))
    for a in range(2,11):
        missing = sorted(k for k in small_map if (*k,a) not in ok)
        top_check(not missing,f"uncertified actions at a={a}: {missing}")
    print("[Coverage] 188 actions at strengths 2 through 10, 2496 middle actions, tail arithmetic. Strict for R > 1.")
    print("PASS")


if __name__ == "__main__":
    main()
