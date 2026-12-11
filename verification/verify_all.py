#!/usr/bin/env python3
"""Unified exact-rational verifier for unconditional reciprocal-metric dominance
across all non-giant primitive tops T <= S_b (all a >= 2, all b >= 5), together
with companion block-permanent and subdirect-kernel checks.

Standard library only. Zero assert statements, zero floating-point literals,
zero external JSON cycle-count tables.
"""
import ast
import base64
import json
import zlib
from bisect import bisect_right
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
# Stage 1: Exact PrimGrp v3.4.4 census (b=5..450), uniform a>=6 & low-rank
# ============================================================================
def stage_census_and_uniform_six(alg_hists, alg_profiles, alg_bsgs):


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

    # PrimGrp v3.4.4. H-rows are rank histograms; remaining explicit group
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
                        check(test <= 1, f'subset/product exception {(m,k,ell)}')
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
            if order > 3**r:
                hist = linear_hists(p, d)[0]
                value = inventory(hist)
                check(value <= 1, f'affine exception {(d,p)}')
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
            for i, n, t, u in records:
                if n in subset_orders and orders[n] == 1:
                    counts['unique subset order'] += 1
                elif normal_bound(b, n, t, u) <= 1:
                    counts['fixed tuples'] += 1
                elif (b,i) in exact:
                    value = inventory(exact[b,i])
                    check(value <= 1, f'explicit residual {(b,i)}')
                    remaining[b,i] = value
                    counts['explicit'] += 1
                elif b in (40, 63, 127, 255):
                    p, d = {40:(3,4), 63:(2,6), 127:(2,7), 255:(2,8)}[b]
                    value = inventory(linear_hists(p, d)[2])
                    check(value <= 1, f'projective ambient {b}')
                    remaining[b,i] = value
                    counts['linear'] += 1
                elif b in (57, 73, 85, 121):
                    maxfix = {57:9, 73:10, 85:22, 121:41}[b]
                    value = F(n-1, 3**((b-maxfix+2)//3)-1)
                    check(value <= 1, f'projective fixed points {(b,i)}')
                    remaining[b,i] = value
                    counts['projective motion'] += 1
                elif (b,i) == (120,15):
                    value = normal_bound(b, n, t, u, 19)
                    check(value <= 1, 'symplectic fixed points')
                    remaining[b,i] = value
                    counts['symplectic motion'] += 1
                else:
                    raise RuntimeError(f'uncovered PrimGrp action {(b,i)}')
        check(sum(counts.values()) == 2496, 'middle catalogue size')
        return counts, remaining

    # Generators of small actions used in the matching-orbit certificates.
    MATCH_ACTIONS = '''
5 3 0102030400 0002040103
6 2 pgl
7 5 03010200040605 02000106030504
8 3 0100030205040706 0203000106070405 0405060700010203 0002040603010705 0001040502030607
8 5 0102030405060007 0003060205010407 0706030205040100
9 7 010200040503070806 030405060708000102 000306040701080205 000102040503080607
9 9 010203040506000708 000204060103050708 070306010504020008 000605040302010807
11 6 09070a0306050401080002 030a020604000507010809
12 2 010200040503070806090a0b 000306020508010407090a0b 000804050106070302090a0b 090102060504030807000a0b 0001020708060503040a090b 000102060708030405090b0a
'''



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


    def orbit(root, operations):
        reached, todo = {root}, deque([root])
        while todo:
            g = todo.popleft()
            for act in operations:
                h = act(g)
                if h not in reached:
                    reached.add(h)
                    todo.append(h)
        return reached


    def classes(b, generators, order):
        identity = bytes(range(b))
        left = [bytes.maketrans(identity, g) for g in generators]
        group = orbit(identity, [lambda h,t=t: h.translate(t) for t in left])
        check(len(group) == order, 'matching group order')
        def conjugator(g,t):
            inv = identity.translate(bytes.maketrans(g, identity))
            def act(h):
                return inv.translate(bytes.maketrans(identity, h)).translate(t)
            return act
        acts = [conjugator(g,t) for g,t in zip(generators,left)]
        result = []
        while group:
            g = next(iter(group))
            cls = orbit(g, acts)
            check(cls <= group, 'conjugacy partition')
            group.difference_update(cls)
            if g != identity:
                result.append((g,len(cls)))
        return result


    def edge(i,j):
        return max(i,j)*(max(i,j)-1)//2 + min(i,j)


    def cycle_matchings(g):
        options = []
        seen = set()
        for v in range(len(g)):
            if v in seen:
                continue
            cycle = []
            while v not in seen:
                seen.add(v)
                cycle.append(v)
                v = g[v]
            n = len(cycle)
            if n == 1:
                continue
            starts = n if n % 2 else min(2,n-1)
            options.append([tuple(edge(cycle[(s+i)%n], cycle[(s+i+1)%n])
                                  for i in range(0,n-1,2)) for s in range(starts)])
        return [bytes(sorted(e for chunk in choice for e in chunk)) for choice in product(*options)]


    def matching_orbits(b, generators, order, discounts=None):
        identity = bytes(range(comb(b,2)))
        operations = []
        for g in generators:
            table = bytes.maketrans(identity, bytes(edge(g[i],g[j]) for j in range(b) for i in range(j)))
            operations.append(lambda m,t=table: bytes(sorted(m.translate(t))))
        owner, sizes, loads = {}, {}, Counter()
        def identify(m):
            if m not in owner:
                images = orbit(m, operations)
                rep = min(images)
                owner.update(dict.fromkeys(images,rep))
                sizes[rep] = len(images)
            return owner[m]
        discounts = {} if discounts is None else discounts
        expected = F(0)
        for g,n in classes(b,generators,order):
            typ = tuple(sorted(j for j in cycles(g) if j > 1))
            mass = n * discounts.get(typ, 1)
            expected += mass
            match = cycle_matchings(g)
            for m in match:
                loads[identify(m)] += F(mass,len(match))
        check(sum(loads.values()) == expected, 'matching load conservation')
        def perfect(points):
            if not points:
                yield ()
                return
            for j in range(1,len(points)):
                for rest in perfect(points[1:j]+points[j+1:]):
                    yield (edge(points[0],points[j]),) + rest
        # In odd degree the dummy vertex's partner is the omitted point.
        for tup in perfect(tuple(range(b + b%2))):
            identify(bytes(sorted(e for e in tup if e < comb(b,2))))
        # Record orbit transitions when a uniformly random edge is erased.
        down = {}
        for r in range(b//2, 1, -1):
            for m in list(sizes):
                if len(m) == r:
                    down[m] = Counter(identify(m[:j]+m[j+1:]) for j in range(r))
        return sizes, loads, down, owner


    def matching_pass(b, certificate, a):
        sizes, demand, down, _ = certificate
        demand = demand.copy()
        for r in range(b//2,0,-1):
            num = factorial(b)//(factorial(b-2*r) * 2**r * factorial(r))
            capacity = F(comb(b//2,r)*a**r, num)
            for m in sizes:
                if len(m) != r:
                    continue
                excess = demand[m] - capacity*sizes[m]
                if excess > 0:
                    if r == 1:
                        return False
                    for n,c in down[m].items():
                        demand[n] += excess*c/r
        return True


    def corner_cost(b, certificate, a):
        sizes, loads, _, owner = certificate
        k = b//2
        total = F(0)
        # All perfect or near-perfect matchings, grouped under the action. Orbits
        # with zero load at their own rank can also receive smaller matchings.
        check(sum(sizes[m] for m in sizes if len(m)==k) == factorial(b)//(2**k*factorial(k)),
              'maximal matching orbits incomplete')
        for m in sizes:
            if len(m) != k:
                continue
            coeff = []
            for mask in range(1<<k):
                N = bytes(e for i,e in enumerate(m) if mask>>i&1)
                if not N:
                    coeff.append(F(0)); continue
                r = len(N)
                rep = owner[N]
                Nr = factorial(b)//(factorial(b-2*r)*2**r*factorial(r))
                coeff.append(F(Nr,comb(k,r))*loads[rep]/sizes[rep])
            for j in range(k):
                for mask in range(1<<k):
                    if mask>>j&1:
                        coeff[mask] += coeff[mask ^ (1<<j)]
            worst = max(coeff[S]/((1+a)**bin(S).count('1')-1) for S in range(1,1<<k))
            total += worst*sizes[m]*F(2**k*factorial(k),factorial(b))
        return total

    # Rational matching allocations. Headers give degree, ID, lower R, denominator.
    ROUTINGS = '''
8 3 1 213840
mass 00050e1b 65873
mass 0005131a 45360
mass 0008121a 97536
drop 0005 1622016
drop 00050e1b 10478160
00050e1b 0005 3161904
00050e1b 00050e 2619540
0005131a 0005 2177280
0005131a 000513 8981280
0005131a 0005131a 35925120
0005131a 0008 2177280
0008121a 00 405504
0008121a 0008 3870720
0008121a 000812 20528640
0008121a 0008121a 65862720
12 2 1 2856699856260000
mass 00050e1b2c41 1407731952410400
mass 00050e22363e 202906736629591
mass 0005131a2c41 140473601772000
mass 0005131a363f 653129611200000
mass 00051329343f 348963794903658
drop 00050e22363e 596620855907640108
drop 00050e3e 64866630604924800
drop 0005131a2c 14719847360294304000
drop 0005131a2c41 20211803295172416000
drop 00051329343f 1131253143078960000
00050e1b2c41 00050e 435199303236031200
00050e1b2c41 00050e1b 111728705489280000
00050e1b2c41 00050e1b2c 11312531430789600000
00050e1b2c41 00050e1b2c41 25453195719276600000
00050e1b2c41 00050e1b3f 22213698082277760000
00050e1b2c41 00050e22 2508158079312897600
00050e1b2c41 000513 15916460187780000
00050e1b2c41 0005131a 3346723765409400000
00050e22363e 00050e22 486976167911018400
00050e22363e 00050e2236 975169776241814346
00050e22363e 00050e22363e 10715910574881959892
00050e22363e 00050e3e 486976167911018400
0005131a2c41 000513 48041971806024000
0005131a2c41 0005131a 241052700640752000
0005131a2c41 0005131a2c 915325989146352000
0005131a2c41 0005131a2c41 6938272138722624000
0005131a363f 000513 223370327030400000
0005131a363f 0005131a 826494702372900000
0005131a363f 0005131a36 5656265715394800000
0005131a363f 0005131a363f 28281328576974000000
0005131a363f 00051329 674029758758400000
00051329343f 00051329 837513107768779200
00051329343f 0005132934 188542190513160000
12 2 7001 1054192574562750000
mass 00050e1b2c41 546377969835652500
mass 00050e22363e 53395975466264375
mass 0005131a2c41 63598204383131250
mass 0005131a363f 241177555080000000
mass 00051329343f 101346600722444000
drop 00050e 531796508951400000000
drop 00050e1b 95909011623841500000
drop 00050e1b3f 4458641106487941450000
drop 00050e22363e 1222460046371947477500
drop 00050e3e 200792620570381245000
drop 0005131a2c 3736561206861138600000
drop 0005131a2c41 6877803717752757300000
intercept 00050e22363e 1888489893888405
intercept 0005131a2c41 15590645531636175
intercept 0005131a363f 3410939707560000
intercept 00051329343f 17395420109716638
00050e1b2c41 00050e 77858252067105405000
00050e1b2c41 00050e1b 536952091486393957500
00050e1b2c41 00050e1b2c 4174602595268490000000
00050e1b2c41 00050e1b2c41 9392855839354102500000
00050e1b2c41 00050e1b3f 6878903290978189275000
00050e1b2c41 00050e22 1155590623471355190000
00050e1b2c41 0005131a 1311307127605566000000
00050e22363e 00050e22 141369770376253335000
00050e22363e 00050e2236 203743341061991246250
00050e22363e 00050e22363e 2952142548896542522500
00050e22363e 00050e3e 141369770376253335000
0005131a2c41 000513 130885104620484112500
0005131a2c41 0005131a2c 523540418481936450000
0005131a2c41 0005131a2c41 3141242510891618700000
0005131a363f 0005 35453100596760000000
0005131a363f 0005131a 311322539615298750000
0005131a363f 0005131a36 2087301297634245000000
0005131a363f 0005131a363f 10436506488171225000000
0005131a363f 00051329 389984106564360000000
00051329343f 00051329 364999782501882066000
00051329343f 00051329343f 6569996085033877188000
'''

    MATCH_ACTIONS += '''
6 1 psl
8 2 0100030205040706 0203000106070405 0405060700010203 0002040603010705 0001040506070203
8 4 0102030405060007 0002040601030507 0706030205040100
12 1 040807010605000903020a0b 000504060201030709080a0b 0a060405020301070809000b 000405060102030708090b0a
'''



    EXTRA_ROUTINGS = '''
7 5 5 15750
mass 00050e 5397
mass 000513 5292
mass 000c13 3163
drop 00050e 81375
drop 000c 160335
00050e 00 26985
00050e 0005 134925
00050e 00050e 674625
000513 00 26460
000513 0005 132300
000513 000513 661500
000513 000c 132300
000c13 000c 110705
8 4 3 31185
mass 00050e1b 7850
mass 0005131a 3969
mass 00080d1b 3969
mass 0008121a 3822
mass 00090c1b 3969
mass 000c1318 3822
drop 00050e 178605
drop 0005131a 285768
drop 00080d1b 285768
drop 00090c1b 285768
00050e1b 00050e 439425
00050e1b 0009 55125
0005131a 0005 59535
0005131a 000513 71442
0005131a 0005131a 369117
0005131a 0008 59535
0005131a 000c 59535
00080d1b 0008 59535
00080d1b 00080d 71442
00080d1b 00080d1b 369117
00080d1b 0009 59535
0008121a 0008 57330
00090c1b 0009 59535
00090c1b 00090c 71442
00090c1b 00090c1b 369117
00090c1b 000c 59535
000c1318 000c 57330
9 8 4 441936
mass 00050e1b 162732
mass 00050e23 70308
mass 00051922 70308
mass 00051b20 15965
mass 00090c1b 70308
drop 00050e 9203280
drop 000519 9203280
drop 00051b20 23499488
drop 00090c 9203280
00050e1b 00050e 20178768
00050e1b 000519 20178768
00050e1b 00051b 20178768
00050e1b 00090c 20178768
00050e23 0005 1687392
00050e23 00050e 5343408
00050e23 00050e23 24748416
00051922 000519 5343408
00051922 00051922 24748416
00051922 000c 1687392
00051b20 0005 383160
00051b20 00051b 830180
00051b20 00051b20 4342480
00051b20 0009 383160
00051b20 000c 383160
00090c1b 0009 1687392
00090c1b 00090c 5343408
00090c1b 00090c1b 24748416
12 1 4 50705845608759040800
mass 00050e1b2c41 8792980224223269690
mass 00050e1b3540 17716191250039680960
mass 00050e223440 2360687845161627336
mass 00050e22363e 4665360286863649260
mass 00050e2c333e 4070108167455042936
mass 000514232841 11191947711263271445
drop 00050e22 3548281812353512842240
drop 00050e22363e 36724247576246400037920
drop 00050e353e 54085026751958808777600
drop 0005142336 32710814341375274013600
drop 00051b 7062560869571098842480
drop 00051b21 5322254747981631898960
drop 00052832 10461533733016590395520
00050e1b2c41 00050e 1090329547803685441560
00050e1b2c41 00050e1b 1125501468700578520320
00050e1b2c41 00050e1b2c 1433592723967589227680
00050e1b2c41 00050e1b2c41 100397574305342900784000
00050e1b2c41 00050e22 3306160564307949403440
00050e1b2c41 00050e2c 1125501468700578520320
00050e1b2c41 00051b 1090329547803685441560
00050e1b3540 0005 336280233397730914080
00050e1b3540 00050e 1187967014811727696800
00050e1b3540 00050e35 3605668450130587251840
00050e1b3540 00050e353e 18931390924654209974400
00050e1b3540 00050e3d 7634744938533731355360
00050e1b3540 000514 443535226544189105280
00050e1b3540 0005142336 34220901862186659842400
00050e1b3540 00051428 7415403231240424900320
00050e1b3540 00051b 1187967014811727696800
00050e1b3540 00051b32 6542162868275054802720
00050e1b3540 000528 871794477751382532960
00050e1b3540 00052832 9510548395477916557920
00050e223440 0005 56656508283879056064
00050e223440 00050e22 1189786673961460177344
00050e223440 00050e3d 1246443182245339233408
00050e223440 00051435 1303099690529218289472
00050e22363e 0005 111968646884727582240
00050e22363e 00050e22 2351341584579279227040
00050e22363e 00050e2236 6120707929374400006320
00050e22363e 00050e22363e 13474539576425050354080
00050e22363e 00050e223e 6120707929374400006320
00050e22363e 00050e2c 2239372937694551644800
00050e22363e 00050e3e 280166384202526778400
00050e22363e 00051435 1642206820976004539520
00050e22363e 000532 466536028686364926000
00050e2c333e 00050e2c 2539747496491946792064
00050e2c333e 00050e3e 1025667258198670819872
00050e2c333e 000532 504693412764425324064
000514232841 0005 268606745070318514680
000514232841 00051423 5327367110561317207820
000514232841 00051428 6177955136617325837640
000514232841 00051b 581981280985690115140
000514232841 00051b21 3044209777463609833040
'''


    @lru_cache(None)
    def triple_coefficients(a):
        # For the tuned three-cell inequality W=a(1-theta), U=theta*k,
        # V=theta*k**2. On a path only the two incident edges are used.
        path, triangle = F(7*a,5), F(14*a,5)
        if 2 <= a <= 6:
            k = F(2) if a <= 4 else F(3)
            theta = F(2*a)/(k*(k+2))
            trial = 2*a if a <= 4 else F(39*a,20)
            check(theta<=1 and trial**2<=8*(theta*k)*(theta*k*k),'tuned path coefficient')
            path = max(path,trial)
            k = F(12)
            theta = F(2*a)/(k*(k+2))
            trial = F(72*a,25)
            check(theta<=1 and trial**2<=4*(a*(1-theta)+2*theta*k)*(theta*k*k),
                  'tuned triangle coefficient')
            triangle = max(triangle,trial)
        return path, triangle


    def odd_cost(typ, a):
        path, triangle = triple_coefficients(a)
        return prod((1+a)**(j//2) if j%2 == 0 else
                    (1+a)**((j-3)//2)*(1+(triangle if j == 3 else path)) for j in typ)


    def odd_test(profile, a):
        return sum(F(n,odd_cost(typ,a)-1) for typ,n in profile.items() if typ)


    def read_routings(table=ROUTINGS):
        routings = {}
        for line in table.strip().splitlines():
            values = line.split()
            if len(values) == 4:
                b, i, lower, denominator = map(int, values)
                entries = {}
                routings[b,i,lower] = entries
            else:
                kind, rep, num = values
                key = kind if kind in ('mass','drop','intercept') else bytes.fromhex(kind)
                entries[key,bytes.fromhex(rep)] = F(int(num),denominator)
        return routings


    def certify_routing(b, cert, weights, a, lower):
        sizes, loads, down, owner = cert
        fronts = sorted(m for m in sizes if len(m) == b//2)
        allocated = Counter()
        spent = F(0)
        for m in fronts:
            mass = weights.get(('mass',m),0)
            intercept = weights.get(('intercept',m),0)
            spent += mass+intercept
            k = len(m)
            coeff = [F(0)]
            for S in range(1,1<<k):
                n = owner[bytes(x for j,x in enumerate(m) if S>>j & 1)]
                price = weights.get((m,n),0)
                coeff.append(price)
                allocated[n] += price
            for j in range(k):
                for S in range(1<<k):
                    if S>>j & 1:
                        coeff[S] += coeff[S ^ (1<<j)]
            for S, demand in enumerate(coeff):
                check(demand <= mass*((1+a)**bin(S).count('1')-1) + intercept*(lower-1),
                      'corner inequality for ' + m.hex())
        check(all(v >= 0 for v in weights.values()) and spent <= 1, 'routing budget')
        for n in sizes:
            drop = weights.get(('drop',n),0)
            if drop:
                check(len(n) >= 2,'drop to empty matching')
                allocated[n] += drop
                for sub, mult in down[n].items():
                    allocated[sub] -= drop*mult/len(n)
        check(all(allocated[n] >= loads[n] for n in sizes), 'uncovered matching demand')


    @lru_cache(None)
    def projection_constants(b, a=2):
        # e < 2.7183, by the exponential series with a geometric tail.
        eu = F(27183,10000)
        check(sum(F(1,factorial(i)) for i in range(10)) + F(11,10*factorial(10)) < eu,
              'exponential majorant')
        constants = [0,1]
        for j in range(2,b):
            k = j+1
            if a != 2:
                harmonic = sum(F(1,i) for i in range(1,a))
                exponent = a*k*harmonic
                ceiling = -(-exponent.numerator//exponent.denominator)
                value = F(factorial(a*k+a-1),factorial(a-1)*factorial(a)**k)/eu**ceiling
                constants.append(max(1,value.numerator//value.denominator))
                continue
            n = 2*k
            c2 = F(k,k+1)**2
            check((1-c2)*(1+c2)**k >= 1 and 2**(k+2)*(n+1)**(n+1) >= (n+2)**(n+2),
                  'angular metric endpoint')
            exact_lower = factorial(n+1)/eu**n
            constants.append(exact_lower.numerator//exact_lower.denominator)
        return constants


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


    def upper_power(x, p, q):
        # Integer majorant on a fixed grid for a nonnegative rational power.
        if x == 0:
            return F(0)
        x = F(x)
        numer = GRID**q*x.numerator**p
        denom = x.denominator**p
        return F(ceil_nth((numer+denom-1)//denom,q),GRID)


    TILE_GRID = 512
    TILE_SCALE = 1 << 16


    def four_pair_lift(t, closed):
        # Evaluate the twelve ordered Fock minorants on a four-vertex
        # path or cycle, with every traversed w equal to t and chords zero.
        W = [[1 if i==j else t if abs(i-j)==1 or (closed and abs(i-j)==3) else 0
              for j in range(4)] for i in range(4)]
        best = F(0)
        for i in (0,1):  # the other two eliminations are reflections
            left = [j for j in range(4) if j!=i]
            S = [[W[j][k]+F(10,11)*W[j][i]*W[i][k] for k in left] for j in left]
            d,e,f = S[0][0],S[1][1],S[2][2]
            x,y,z = S[0][1],S[0][2],S[1][2]
            per = d*e*f+d*z*z+e*y*y+f*x*x+2*x*y*z
            best = max(best, per+F(2,3)*max(d*z*z,e*y*y,f*x*x))
        return best


    @lru_cache(None)
    def tiling_bounds(a):
        # Lower bounds on each closed cycle at the left grid endpoint t.
        # For a rotated tiling, t is the geometric mean of the edge weights.
        ks = (F(5,4),F(3,2),2,F(5,2),3,4,5,6,8,12,16)
        shapes = []
        for k in ks:
            theta = F(2*a)/(k*(k+2))
            if theta<=1:
                shapes.append((a*(1-theta),theta*k,theta*k*k))
        table = [[] for j in range(25)]
        for idx in range(TILE_GRID):
            t = F(idx,TILE_GRID)
            x = t*t
            pair = 1+a*x
            path = max(pair,1+2*a*x*x)
            tri = 1+a*x+2*a*x*x
            for w,u,v in shapes:
                path = max(path,1+(w+u)*x,1+2*u*x+v*x*x)
                tri = max(tri,1+(w+2*u)*x+v*x*x)
            four = closed_four = 1
            if a==2:
                z = F(6,5)*x
                path = max(path,12*x*x,(1+z)**2+F(5,3)*z*z)
                tri = max(tri,12*x*x,(1+z)**2+F(5,3)*(t+z)**2)
                four = four_pair_lift(t,False)
                closed_four = four_pair_lift(t,True)
            factors = [(n,int(TILE_SCALE*v)) for n,v in ((2,pair),(3,path),(4,four))]
            dynamic = [TILE_SCALE]
            for j in range(1,len(table)):
                lower = dynamic[-1]
                for n,v in factors:
                    if n<=j:
                        lower = max(lower,dynamic[j-n]*v//TILE_SCALE)
                dynamic.append(lower)
                if j==3:
                    lower = max(lower,int(TILE_SCALE*tri))
                elif j==4:
                    lower = max(lower,int(TILE_SCALE*closed_four))
                table[j].append(lower)
        return table


    @lru_cache(None)
    def cycle_constants(a,j):
        check(2<=j<=24,'cycle tiling length')
        lower8 = [v**8 for v in tiling_bounds(a)[j]]
        values = []
        for p in range(1,25):
            # C*t^(j*p/8) minorizes the cycle. On each grid interval
            # use the lower bound at its left and the power at its right.
            scale = TILE_GRID**(j*p)
            floor8 = min(scale*x//(k+1)**(j*p) for k,x in enumerate(lower8))
            root = ceil_nth(floor8,8)
            values.append(F(root-(root**8>floor8),TILE_SCALE))
        return tuple(values)


    @lru_cache(None)
    def type_constants(typ,a):
        return tuple(prod(col) for col in zip(*(cycle_constants(a,j) for j in typ)))


    def row_interval(b, profile, mode, U, constants, a, tilings=False):
        U = F(U)
        cap = min(1,(U-1)/a)
        v = [F(1)]
        for j in range(1,b):
            v.append(min(v[-1]*cap, U/constants[j] if j>1 else cap))
        # p_j=y_j^(gamma*s/4). Round the sixteenth roots outward once.
        roots = sorted((upper_power(high/low,1,16) for high,low in zip(v[1:],v)),reverse=True)
        powers, bounds = {}, {}
        for typ, count in profile.items():
            if not typ:
                continue
            s = sum(typ)
            r = sum(j//2 for j in typ)
            homogeneous = len(set(typ)) == 1
            parts = (r, s if homogeneous else 2*r)
            if parts not in bounds:
                x = max(0, (upper_power(U,1,r)-1)/a)
                bounds[parts] = min(1, upper_power(x,parts[1],2))
            N = min(bounds[parts], (U-1)/(odd_cost(typ,a)-1), ((U-1)/(a*r))**r)
            if tilings:
                for exponent,c in enumerate(type_constants(typ,a),1):
                    if U<c and (U/c)**8<N**exponent:
                        N = min(N,upper_power(U/c,8,exponent))
            best = count*N
            pairs = 2*typ.count(2)
            for index in (1,2,3,4):
                k = index*s
                if k not in powers:
                    ps = [min(GRID,(p.numerator**k*GRID+p.denominator**k-1)//p.denominator**k)
                          for p in roots]
                    squares = sum(x*x for x in ps)
                    powers[k] = ps, squares, sum(ps)**2-squares
                ps, squares, off = powers[k]
                if mode == 'F20':
                    if typ == (2,2):
                        term = squares
                    elif typ == (4,):
                        term = max(2*(ps[0]+ps[j])*(sum(ps)-ps[0]-ps[j]) for j in (1,2,3))
                    else:
                        term = 2*(ps[0]*ps[1]+ps[2]*ps[3])
                    term = F(b*term,s*GRID**2)
                else:
                    off_mean = (F(off,b-2) if mode == '3-transitive' else
                                squares-(ps[0]-ps[1])**2)
                    term = F(count, s*(b-1)*GRID**2)*(pairs*squares+(s-pairs)*off_mean)
                if index < 4:
                    term *= upper_power(N,4-index,4)
                best = min(best,term)
            yield best


    def row_test(b, profile, mode, a=2, probe=False, tilings=False):
        order = sum(profile.values())
        constants = projection_constants(b,a)
        start = F(1)
        ranks = [(sum(j//2 for j in typ),count) for typ,count in profile.items() if typ]
        while sum(count*(start/(a*r))**r for r,count in ranks) > start:
            start /= 2
        # Adaptive bisection of failed boxes, checked with the upper-endpoint
        # bounds and lower-endpoint budget. A power of two is only an initial cut.
        checked = 0
        while start < order-1:
            end = min(2*start,order-1)
            todo = [(start,end,0)]
            while todo:
                lo,hi,depth = todo.pop()
                if sum(row_interval(b,profile,mode,1+hi,constants,a,tilings)) <= lo:
                    checked += 1
                    continue
                if depth >= 15 and probe:
                    return 0
                check(depth < 15, f'row cover stalled: {b}, {lo}, {hi}')
                mid = (lo+hi)/2
                todo.extend(((lo,mid,depth+1),(mid,hi,depth+1)))
            start = end
        return checked

    # Transitivity degrees of the consecutive non-giant records in degrees 5..32.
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


    # Additional row inequalities needed after the odd-cycle criterion. Each row
    # below is actually verified; an omitted triple makes no negative assertion.
    ROW_CERTS = '''
11 5 2
23 5 3
5 3 2
7 4 2
8 1 2
9 5 2
9 6 2
9 8 2
10 3 2
10 4 2 3
10 6 2 3
10 7 4
11 5 3
12 1 5
12 3 2
12 4 2 3
13 7 3
14 1 2
14 2 2
15 1 2
16 11 5
16 12 2
16 16 2
16 17 2
16 20 2 3
17 6 2
17 7 2
17 8 2
21 5 2
21 6 2
21 7 2
22 1 2
22 2 2 3
23 5 4
24 1 5
28 6 2
31 10 2
32 3 2
'''



    MATCH_ACTIONS += '''
9 8 010203040506000708 070306010504020008 000605040302010807
10 2 04080701060500090302 07040108050209000603
10 5 01020004050307080609 00030602050801040709 00010206070803040509 09010206050403080700
10 7 01020004050307080609 00010206070803040509 00050708010304060209 09010206050403080700
11 5 0403090100050a07080206 00010a0602070809030504
'''


    def five_three():
        from itertools import combinations
        edges = list(combinations(range(5),2))
        pentagons = [{tuple(sorted((i,(i+step)%5))) for i in range(5)} for step in (1,2)]
        match = [set((e,f)) for e,f in combinations(edges,2) if set(e).isdisjoint(f)]
        for mask in range(1<<10):
            on = {e for j,e in enumerate(edges) if mask>>j & 1}
            lower = 0
            for e in edges:
                k = sum(set(e).isdisjoint(f) for f in on)
                lower += (1+3*(e in on))*(1+k+2*comb(k,2))
            upper = 10*(1+sum(m <= on for m in match))
            upper += 2*sum(int(m<=on) + int(c-m<=on) for c in pentagons for m in match if m<=c)
            check(lower>=upper,'five-point cubic-cell corner')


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
        ok = {(b,i,a) for (b,i),h in small.items() for a in range(2,7)
              if inventory(h,a+1)<=1 or ((b,i) in profiles and odd_test(profiles[b,i],a)<=1)}
        for row in ROW_CERTS.strip().splitlines():
            b, i, *strengths = map(int,row.split())
            mode = 'F20' if (b,i)==(5,3) else ('3-transitive' if tr[b,i]>=3 else '2-transitive')
            check(tr[b,i]>=2,'row action lacks double transitivity')
            for a in strengths:
                row_test(b,profiles[b,i],mode,a)
                ok.add((b,i,a))
        for b,i,a in ((8,5,2),(10,5,2),(10,5,3),(13,7,2),(15,4,2),(15,4,3),
                      (16,11,4),(23,5,2),(24,1,4)):
            mode = '3-transitive' if tr[b,i]>=3 else '2-transitive'
            check(tr[b,i]>=2,'tiled row action')
            row_test(b,profiles[b,i],mode,a,tilings=True)
            ok.add((b,i,a))
        five_three()
        ok.add((5,3,3))
        routings = read_routings()
        extra = read_routings(EXTRA_ROUTINGS)
        for line in MATCH_ACTIONS.strip().splitlines():
            if not line.strip():
                continue
            b, i, data = line.split(' ',2)
            b, i = int(b), int(i)
            order = sum(small[b,i].values())
            gens = small_generators(b,data)
            cert = matching_orbits(b,gens,order)
            for a in range(2,7):
                if (b,i,a) not in ok and (matching_pass(b,cert,a) or corner_cost(b,cert,a)<=1):
                    ok.add((b,i,a))
            for (e,j,a), prices in extra.items():
                if (b,i)==(e,j):
                    certify_routing(b,cert,prices,a,1)
                    ok.update((b,i,t) for t in range(a,7))
            if (b,i)==(8,3):
                certify_routing(b,cert,routings[b,i,1],6,1)
                ok.add((b,i,6))
            if (b,i)==(12,2):
                check(F(2,5)**3 >= F(1,2)**4 and (1+F(84,5)/2)**4>7001, 'four triangles')
                check(F(9,10)**11*(odd_cost((11,),6)-1)>=7000, 'eleven-cycle discount')
                low = matching_orbits(b,gens,order,{(3,3,3,3):F(2,5),(11,):F(9,10)})
                certify_routing(b,low,routings[b,i,1],6,1)
                certify_routing(b,cert,routings[b,i,7001],6,7001)
                ok.add((b,i,6))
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
        for b,parent,children in containers:
            for a in range(2,7):
                if (b,parent,a) in ok:
                    ok.update((b,child,a) for child in children)
        return ok, small, containers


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
        check(451**81 <= 3**451 and 512**90 <= 3**512, 'tail normal branch b>=451')
        check((2*31)**6 <= 3**29 and 32**6 <= 3*31**6 and comb(30, 2) < 451
              and (2*30)**9 <= 3**91 and (2*15)**84 <= 3**451, 'tail one-subset branch b>=451')
        check(21**2 < 451 and (5*22)**6 <= 2**6 * 3**22 and 23**6 <= 3*22**6
              and 3**21 >= 8*22**6 and F(3,2)*((F(19,15)**2 - 1) + F(1, 2**22)) < 1, 'tail ell=2 branch')
        for v_t, ell_t in ((8, 3), (5, 4), (4, 5), (3, 6), (2, 9)):
            check(v_t**ell_t >= 451 and 3**(v_t**(ell_t - 1)) >= (4*v_t*ell_t)**(3*ell_t),
                  f'tail ell>=3 minimal pair {(v_t, ell_t)}')
        check(F(3, 2) * (F(1, 12) + F(1, 64)) < 1, 'tail ell>=3 total')
        small = {k: h for k, h in exact.items() if k[0] <= 32}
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
            check(first_strength(small[key_r]) == exp_u, f'Table 1 first strength {key_r}')
        check(inventory(small[6, 2], 9) == F(8399, 7280) and inventory(small[6, 2], 10) <= 1, 'six-point threshold')
        check(inventory(small[7, 4]) == F(145, 52) and inventory(small[9, 7]) == F(2179, 208), 'affine raw sums')
        ok, small_map, containers = finite_budgets(exact, profiles)
        low_rank = low_rank_budgets(small)
        jordan = [jordan_discount(b) for b in range(5, 19)]
        check(jordan == [4, 8, 14, 12, 18, 18, 27, 28, 37, 38, 48, 50, 62, 66], 'Jordan matching bounds')
        n_adv = adversarial_psd()
        n_sym = symmetric_psd(profiles)
        print(f'[Stage 1] Raw census: {len(failed)}/188 actions in b=5..32 exceed T_3=1 (66/66 first strengths verified); '
              f'2496/2496 in b=33..450 pass T_3<=1; b>=451 tail certified; 15/15 inclusion families verified')
        print(f'[Stage 1] Low-rank thresholds: {low_rank}; Jordan b=5..18 max={max(jordan)}; '
              f'PSD instances: {n_adv} direct + {n_sym} structured')
        return ok, small_map, containers, profiles, n_adv + n_sym
    return run_census(alg_hists, alg_profiles)


# ============================================================================
# Stage 2: Higher-arity (a=4,5) and degree 16,24 (a=2,3) exact closures (14/14)
# ============================================================================
def stage_higher_arity_and_deg16_24(certified_profiles):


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


    def up(x):
        return F(ceilq(x*GRID), GRID)


    def down(x):
        return -up(-x)


    @lru_cache(16000)
    def power(x, p, q=1):
        if p == 0:
            return ONE
        x = F(x)
        need(x >= 0 and p > 0 and q > 0, "power domain")
        e = F(p, q)
        p, q = e.numerator, e.denominator
        return F(nth(ceilq(x**p * GRID**q), q), GRID)


    PROFILES = {}
    ORDERS = {6:120, 7:168, 8:1344, 9:1512, 11:7920, 12:95040,
              16:322560, 24:244823040}
    TRANS = {6:3, 7:2, 8:3, 9:3, 11:4, 12:5, 16:3, 24:5}
    CHAINS = {6:(6,5,4), 7:(7,6,4), 8:(8,7,6,4), 9:(9,8,7,3),
              11:(11,10,9,8), 12:(12,11,10,9,8), 16:(16,15,14,12,8)}
    TARGETS = [(5,b) for b in (8,9,11,12)] + [(4,b) for b in (6,7,8,9,11,12)] + [
        (a,b) for b in (16,24) for a in (3,2)]


    def spectrum_boxes(a, denominator):
        """Lower grid endpoints of sorted trace-a spectra (closed boxes)."""
        def visit(prefix, start, remaining):
            if len(prefix) == a-1:
                for n in range(max(start, remaining-a, 0), remaining+1):
                    yield prefix+(n,)
                return
            for n in range(start, remaining//(a-len(prefix))+1):
                yield from visit(prefix+(n,),n,remaining-n)
        return visit((),0,a*denominator)


    @lru_cache(None)
    def spectral_losses(a):
        # Keep the ratio for every k on a fixed lower dyadic grid.
        last = {3:24,4:12,5:12}[a]
        unit = 1 << 28
        cll = F(factorial(a)**2, a**a)
        best = [10**30]*(last+1)
        den = 6
        for box in spectrum_boxes(a,den):
            variance = sum(max(n-den,den-1-n,0)**2 for n in box)
            pair_mass = F(variance,2*den**2)
            pivot = 1+pair_mass*{3:F(2,3), 4:F(1,3), 5:F(3,10)}[a]
            cell = [0]*(last+1)
            for t in (1,2,3,4,6,8,12,16,24):
                # delta=t/24, with denominator 24 also for box endpoints.
                floor_spec = [4*n for n in box]
                determinant = F(prod(max(t,n) for n in floor_spec),24**a)
                mean = 1+F(sum(max(0,t-n) for n in floor_spec),24*a)
                start = determinant/mean**a * max(ONE, cll*(1+pair_mass)**2/pivot**2)
                rate = pivot/mean**a
                value = int(start*unit)
                for k in range(1,last+1):
                    value = value*rate.numerator//rate.denominator
                    cell[k] = max(cell[k],value)
            for k in range(2,last+1):
                best[k] = min(best[k],cell[k])
        return [F(n,unit) for n in best]


    @lru_cache(None)
    def four_spectrum():
        # Sorted, trace-four eigenvalues. All endpoints are integers in units 1/D.
        D=768
        target=F(11,10)
        accepted=0
        visited=0
        def visit(low,high):
            nonlocal accepted,visited
            visited+=1
            need(visited<=500000,"spectral subdivision limit")
            # Each individual tightening contains the original feasible points.
            low=tuple(max(x,4*D-sum(high)+y) for x,y in zip(low,high))
            high=tuple(min(y,4*D-sum(low)+x) for x,y in zip(low,high))
            low=tuple(max(low[:i+1]) for i in range(4))
            high=tuple(min(high[i:]) for i in range(4))
            if any(l>h for l,h in zip(low,high)) or sum(low)>4*D or sum(high)<4*D:
                return
            S=F(sum(max(l-D,D-h,0)**2 for l,h in zip(low,high)),2*D**2)
            P=1+S/3
            self_gain=F(9,4)*(1+S)**2
            wanted=set(range(3,9))
            for t in (8,12,6,4,10,16,3,2,14,18,20,24,32,48,1):
                delta=t*(D//48)
                det=F(prod(max(x,delta) for x in low),D**4)
                mean=1+F(sum(max(0,delta-x) for x in low),4*D)
                factor=det*max(P*P,self_gain)
                mean4=mean**4
                wanted={k for k in wanted if factor*P**(k-2)<target*mean4**(k+1)}
                if not wanted:
                    accepted+=1
                    return
            i=max(range(4),key=lambda j:high[j]-low[j])
            mid=(low[i]+high[i])//2
            need(low[i]<mid<high[i],"four-dimensional spectral precision")
            visit(low,high[:i]+(mid,)+high[i+1:])
            visit(low[:i]+(mid,)+low[i+1:],high)
        for n in spectrum_boxes(4,6):
            low=tuple(i*(D//6) for i in n)
            high=tuple(i+D//6 for i in low)
            visit(low,high)
        return target,accepted,visited


    @lru_cache(None)
    def constants(a,b):
        # Rank-a tilted Gaussian, with a uniform analytic clipping estimate.
        ehi = F(27183,10000)
        harmonic = sum(F(1,j) for j in range(1,a))
        costs = [ONE,ONE]
        for d in range(2,b):
            k=d+1
            m=a*k
            angular=F(factorial(m+a-1),factorial(a-1))/power(ehi,(m*harmonic).numerator,(m*harmonic).denominator)
            if a==2:
                # The exact two-dimensional clipped estimate in the supplied result.
                s=F(k,k+1)**2
                need((1-s)*(1+s)**k>=1 and 2**(k+2)*(m+1)**(m+1)>=(m+2)**(m+2),
                     "two-plane endpoint")
                C=angular
            else:
                c=F(factorial(a)**2,a**a)
                # Coherent-state evaluation and a regularized angular metric.
                delta=F(a-1,m+1)
                loss=max(spectral_losses(a)[k],F(1,comb(m+a-1,a-1)),
                         delta**(a-1)*(a+delta)/(1+delta)**(m+a))
                if a==4 and 3<=k<=8:
                    loss=max(loss,four_spectrum()[0])
                C=angular*max(F(1,factorial(a)**k),loss/c**k)
            costs.append(max(ONE,F(C.numerator//C.denominator)))
        return costs


    def row_prefix(b,a,U,cap=ONE):
        ymax=min(cap,(U-1)/a)
        V=[ONE]
        for d in range(1,b):
            cand=V[-1]*ymax
            if d>=2:
                cand=min(cand,U/constants(a,b)[d],(U-1)/(a*d))
            V.append(cand)
        return V


    def row_vector(V):
        return sorted((min(ONE,power(v/u,1,16)) for v,u in zip(V[1:],V)),reverse=True)


    def triangle_parameters(a):
        for k in (F(3,2),2,F(5,2),3,4,6,8,12,16):
            t=F(2*a)/(k*(k+2))
            if t<=1:
                yield a*(1-t),t*k,t*k*k


    SCALE=1<<18
    MESH=256
    EXPONENTS=tuple(range(1,25))


    @lru_cache(None)
    def tile_constants(a):
        shapes=tuple(triangle_parameters(a))
        table=[[] for _ in range(25)]
        for idx in range(MESH):
            t=F(idx,MESH)
            x=t*t
            pair=1+a*x
            path=max([pair,1+2*a*x*x]+[1+max((w+u)*x,2*u*x+v*x*x) for w,u,v in shapes])
            tri=max([1+a*x+2*a*x*x]+[1+(w+2*u)*x+v*x*x for w,u,v in shapes])
            four=closed4=ONE
            if a==2:
                z=F(6,5)*x
                path=max(path,12*x*x,(1+z)**2+F(5,3)*z*z)
                tri=max(tri,12*x*x,(1+z)**2+F(5,3)*(t+z)**2)
                four=pair_four(t,False)
                closed4=pair_four(t,True)
            options=tuple((j,int(v*SCALE)) for j,v in ((2,pair),(3,path),(4,four)))
            line=[SCALE]
            for j in range(1,25):
                best=max([line[-1]]+[line[j-l]*v//SCALE for l,v in options if l<=j])
                line.append(best)
                table[j].append(max(best,int(SCALE*tri) if j==3 else 0,
                                    int(SCALE*closed4) if j==4 else 0))
        result={}
        wanted={j for a0,b in TARGETS if a==a0 for t in PROFILES[b] for j in t}
        for j in sorted(wanted):
            vals=[v**8 for v in table[j]]
            cs=[]
            for p in EXPONENTS:
                K=MESH**(j*p)
                value=min(v*K//(i+1)**(j*p) for i,v in enumerate(vals))
                z=nth(value,8)
                cs.append(F(z-(z**8>value),SCALE))
            result[j]=cs
        return result


    def pair_four(t,closed):
        W=[[ONE if i==j else t if abs(i-j)==1 or (closed and abs(i-j)==3) else F(0)
            for j in range(4)] for i in range(4)]
        ans=ONE
        for i in (0,1):
            J=[j for j in range(4) if j!=i]
            S=[[W[j][k]+F(10,11)*W[j][i]*W[i][k] for k in J] for j in J]
            d,e,f=S[0][0],S[1][1],S[2][2]
            x,y,z=S[0][1],S[0][2],S[1][2]
            ans=max(ans,d*e*f+d*z*z+e*y*y+f*x*x+2*x*y*z+F(2,3)*max(d*z*z,e*y*y,f*x*x))
        return ans


    @lru_cache(None)
    def type_constants(a,t):
        return tuple(prod(col) for col in zip(*(tile_constants(a)[j] for j in t)))


    def individual(a,t,U):
        s=sum(t)
        r=sum(j//2 for j in t)
        q=(power(U,1,r)-1)/a
        N=min(ONE,power(q,s if len(set(t))==1 else 2*r,2))
        for p,c in zip(EXPONENTS,type_constants(a,t)):
            if U<c and (U/c)**8<N**p:
                N=min(N,power(U/c,8,p))
        return N


    def powers_on_row(root,n,d):
        return [min(ONE,power(y,n,d)) for y in root]


    def walk(b,j,root,n):
        # root is the sorted 16th root of the prefix ratios;
        # n/(16*d) is the desired edge exponent on a d-step path.
        length=min(j-1,TRANS[b]-1)
        if b in (8,16) and j>4:
            length=max(length,3)
        if b==16 and (j>8 or j in (5,8)):
            length=max(length,4)
        best=ONE
        for d in range(1,length+1):
            y=powers_on_row(root,n,d)
            total=sum(y)
            val=sum(z*(total-z)**(d-1) for z in y)/prod(range(b-d,b))
            if b in (8,16) and d>=3:
                val*=F(b-3,b-4)
            if b==16 and d==4:
                val*=F(b-4,b-8)
            best=min(best,val)
        return best


    def row_upper(b,s,t,N,root,memo):
        best=N
        for idx in (1,2,3,4):
            term=ONE
            for j,mult in Counter(t).items():
                key=(j,2*idx*s)
                if key not in memo:
                    memo[key]=walk(b,j,root,2*idx*s)
                term*=memo[key]**(j*mult)
            best=min(best,power(term,1,s)*power(N,4-idx,4))
        return best


    def pack(bounds,charges):
        left=ONE
        result=F(0)
        for c,u in sorted(zip(charges,bounds)):
            z=min(u,left/c)
            result+=z
            left-=c*z
            if not left:
                break
        return result


    @lru_cache(2048)
    def logratio(U, a):
        scale = 256
        rhs = U**scale
        low, high = 0, scale * (ceilq(U).bit_length()+1)
        for _ in range(high.bit_length()+1):
            if low >= high:
                break
            mid = (low+high)//2
            if (1+a)**mid >= rhs:
                high = mid
            else:
                low = mid+1
        need(low == high and (1+a)**high >= rhs, "logarithm enclosure")
        return F(high,scale)


    def base_upper(b,a,U,root,ts,Ns,bounds,budget):
        result=sum(bounds)
        if result <= budget or b not in CHAINS:
            return result
        h=len(CHAINS[b])
        alphas=[F(k-1,b-1) for k in CHAINS[b]]
        for p in (F(1,4),F(1,2),F(3,4),ONE,F(b,2*h)):
            if 2*p*h>b:
                continue
            D=sum(powers_on_row(root,16*p.numerator,p.denominator))
            occupancy=[]
            for t in ts:
                beta=min(F(j//2,j) for j in t)
                exponent=min(p,ONE)
                occupancy.append(power(min(ONE,logratio(U,a)/(beta*sum(t))),
                                       exponent.numerator,exponent.denominator))
            for z in (F(1,2), F(3,4),ONE,F(1,4),F(1,8),F(2,5),F(3,5),F(4,5),F(5,4)):

                ident=z**h/prod(z+l*D for l in alphas)
                if ident>=1:
                    continue
                cs=[]
                for t,N,occ in zip(ts,Ns,occupancy):
                    s=sum(t);f=b-s
                    av=(f*z+s*occ)/b
                    den=prod(l*(z+D)+(1-l)*av for l in alphas)
                    # Inverse powers are rounded in the correct direction.
                    e=1-2*p*h/b
                    cost=den*(1-ident)*power(N,e.numerator,e.denominator)*power(1/z,h*f,b)
                    cs.append(1/cost)
                result=min(result,pack(bounds,cs))
                if result <= budget:
                    return result
        return result



    def elementary_cap(k,r,a,U,cap=ONE):
        """Supremum of e_r with z_i in [0,1] and product(1+a*z_i)<=U."""
        best=F(0)
        for j in range(k+1):
            remaining=U/(1+a*cap)**j
            if remaining<1:
                break
            for h in range(k-j+1):
                t=min(cap,(power(remaining,1,h)-1)/a) if h else F(0)
                val=sum(comb(j,l)*comb(h,r-l)*cap**l*t**(r-l)
                        for l in range(min(j,r)+1) if r-l<=h)
                best=max(best,val)
        return best


    def cycles(g):
        seen=set()
        result=[]
        for i in range(len(g)):
            if i in seen:
                continue
            c=[]
            while i not in seen:
                c.append(i)
                seen.add(i)
                i=g[i]
            if len(c)>1:
                result.append(c)
        return result


    def generators(b):
        if b==6:
            return [bytes((1,2,3,4,0,5)),bytes((5,4,2,3,1,0)),bytes((0,2,4,1,3,5))]
        strings={
            7:'03010200040605 02000106030504',
            8:'0100030205040706 0203000106070405 0405060700010203 0002040603010705 0001040502030607',
            9:'010203040506000708 000204060103050708 070306010504020008 000605040302010807',
            11:'09070a0306050401080002 030a020604000507010809',
            12:('010200040503070806090a0b 000306020508010407090a0b 000804050106070302090a0b '
                '090102060504030807000a0b 0001020708060503040a090b 000102060708030405090b0a')}
        return [bytes.fromhex(w) for w in strings[b].split()]


    def matching_key(edges):
        return tuple(sorted(tuple(sorted(e)) for e in edges))


    def full_matchings(vs):
        if len(vs)<=1:
            yield ()
            return
        if len(vs)%2:
            for i in vs:
                yield from full_matchings(tuple(j for j in vs if j!=i))
            return
        for j in vs[1:]:
            for rest in full_matchings(tuple(v for v in vs[1:] if v!=j)):
                yield ((vs[0],j),)+rest


    @lru_cache(None)
    def small_group(b):
        gen=generators(b)
        identity=bytes(range(b))
        todo=[identity]
        seen={identity}
        maps=[bytes.maketrans(identity,g) for g in gen]
        for g in todo:
            for tr in maps:
                h=g.translate(tr)
                if h not in seen:
                    seen.add(h)
                    todo.append(h)
                    need(len(todo)<=ORDERS[b], "group closure")
        need(len(todo)==ORDERS[b],"small group order")
        return todo


    @lru_cache(None)
    def small_demands(b):
        todo=small_group(b)
        owner={}
        def identify(key):
            if key not in owner:
                orbit={matching_key((h[i],h[j]) for i,j in key) for h in todo}
                owner.update(dict.fromkeys(orbit,min(orbit)))
            return owner[key]
        caps=Counter()
        for M in full_matchings(tuple(range(b))):
            seen_sub=Counter(identify(matching_key(N)) for r in range(1,len(M)+1)
                             for N in combinations(M,r))
            for n,count in seen_sub.items():
                caps[n]=max(caps[n],count)
        data={}
        hist=Counter()
        for g in todo[1:]:
            cs=cycles(g)
            typ=tuple(sorted(map(len,cs)))
            hist[typ]+=1
            options=[]
            for c in cs:
                j=len(c)
                options.append([[(c[(s+i)%j],c[(s+i+1)%j]) for i in range(0,j-1,2)]
                                for s in range(j if j%2 else min(2,j-1))])
            mass=F(1,prod(map(len,options)))
            for choice in product(*options):
                key=identify(matching_key(edge for chunk in choice for edge in chunk))
                data.setdefault(typ,Counter())[caps[key]]+=mass
        need(hist==PROFILES[b],"small group cycle inventory")
        return data


    def sharpen(b,a,U,ts,Ns,bounds,root,cap=ONE):
        k=b//2
        if b<=8:
            data=small_demands(b)
            er={}
            for i,(t,N) in enumerate(zip(ts,Ns)):
                s=sum(t)
                r=sum(j//2 for j in t)
                if r not in er:
                    er[r]=elementary_cap(k,r,a,U,cap)
                single=min(cap,(power(U,1,r)-1)/a)**r
                cost=sum(count*min(single,er[r]/z) for z,count in data[t].items())
                if len(set(t))==1:
                    cost*=power(N,s-2*r,s)
                bounds[i]=min(bounds[i],cost)
        if TRANS[b]>=4:
            for i,(t,N) in enumerate(zip(ts,Ns)):
                s=sum(t)
                if s<6:
                    continue
                for p in (F(1,2),ONE,F(3,2),F(2),F(s,4)):
                    if 4*p>s:
                        continue
                    y=powers_on_row(root,16*p.numerator,p.denominator)
                    D=sum(y)
                    q=((b-4)*D*D+2*sum(z*z for z in y))/((b-1)*(b-2)*(b-3))
                    e=1-4*p/s
                    bounds[i]=min(bounds[i],PROFILES[b][t]*q*power(N,e.numerator,e.denominator))


    def interval(b,a,U,budget=F(0)):
        V=row_prefix(b,a,U)
        root=row_vector(V)
        ts=tuple(PROFILES[b])
        memo={}
        Ns=[individual(a,t,U) for t in ts]
        bounds=[PROFILES[b][t]*row_upper(b,sum(t),t,N,root,memo) for t,N in zip(ts,Ns)]
        sharpen(b,a,U,ts,Ns,bounds,root)
        return base_upper(b,a,U,root,ts,Ns,bounds,budget)


    def affine_sixteen_inventory():
        hist=Counter()
        for p in range(1,16):
            for q in range(1,16):
                if q==p:
                    continue
                plane=[0,p,q,p^q]
                for r in range(1,16):
                    if r in plane:
                        continue
                    space=plane+[r^x for x in plane]
                    for s in range(1,16):
                        if s in space:
                            continue
                        lin=space+[s^x for x in space]
                        for offset in range(16):
                            g=tuple(x^offset for x in lin)
                            hist[tuple(sorted(map(len,cycles(g))))]+=1
        return hist


    def streamed_inventory(b):
        identity=bytes(range(b))
        def table(g):
            return bytes.maketrans(identity,g)
        def inverse(g):
            inv=bytearray(b)
            for i,j in enumerate(g):
                inv[j]=i
            return bytes(inv)
        gens=generators(b)
        levels=[]
        for expected in CHAINS[b]:
            for point in range(b):
                trans={point:identity}
                queue=[point]
                maps=[table(g) for g in gens]
                for j in queue:
                    for g,mapping in zip(gens,maps):
                        k=g[j]
                        if k not in trans:
                            trans[k]=trans[j].translate(mapping)
                            queue.append(k)
                if len(trans)==expected:
                    break
            else:
                raise RuntimeError("base orbit size")
            inv={j:table(inverse(g)) for j,g in trans.items()}
            gens=sorted({t.translate(mapping).translate(inv[g[j]])
                         for j,t in trans.items() for g,mapping in zip(gens,maps)}-{identity})
            levels.append(tuple(table(h) for h in trans.values()))
        need(not gens,"base pointwise stabilizer")
        hist=Counter()
        def stream(depth,g):
            if depth<0:
                hist[tuple(sorted(map(len,cycles(g))))]+=1
                return
            for mapping in levels[depth]:
                stream(depth-1,g.translate(mapping))
        stream(len(levels)-1,identity)
        return hist


    def group_checks():
        for b,counts in PROFILES.items():
            need(1+sum(counts.values())==ORDERS[b] and all(n>0 and sum(t)<=b and min(t)>=2
                 for t,n in counts.items()),"finite cycle data")
            for h in range(1,TRANS[b]+1):
                def falling(f):
                    return prod(range(f-h+1,f+1)) if f>=h else 0
                need(falling(b)+sum(n*falling(b-sum(t)) for t,n in counts.items())==ORDERS[b],
                     "fixed ordered tuple incidence")
            if b in CHAINS:
                need(prod(CHAINS[b])==ORDERS[b],"base indices")
            if b<=8:
                small_demands(b)
            elif b<24:
                hist=affine_sixteen_inventory() if b==16 else streamed_inventory(b)
                need(hist.pop((),0)==1 and hist==counts,"independent streamed cycle inventory")
        for g in generators(8):
            need(all(g[i^j]==g[i]^g[j]^g[0] for i in range(8) for j in range(8)),
                 "affine eight-point coordinates")


    def six_point_certificate():
        b,a=6,4
        edges={e:1<<i for i,e in enumerate(combinations(range(b),2))}
        def edge(i,j):
            return edges[tuple(sorted((i,j)))]
        diff=Counter({0:-ONE})
        for g in small_group(b)[1:]:
            options=[]
            for c in cycles(g):
                n=len(c)
                arcs=[edge(c[i],c[(i+1)%n]) for i in range(n)]
                if n==2:
                    options.append([arcs[0]])
                    continue
                sets=[sum(arcs[(i+j)%n] for i in range(0,n-1,2))
                      for j in range(n if n%2 else 2)]
                if n%2:
                    sets=sets+[sum(arcs)-mask for mask in sets]
                options.append(sets)
            mass=F(1,prod(map(len,options)))
            for masks in product(*options):
                diff[sum(masks)]-=mass
        # Two thirds on a uniform perfect matching. One third on two triangles.
        for perm in permutations(range(b)):
            pairs=[{0:ONE,edge(perm[i],perm[i+1]):a} for i in (0,2,4)]
            triangles=[]
            for pos in (0,3):
                bars=[edge(i,j) for i,j in combinations(perm[pos:pos+3],2)]
                tile={0:ONE}
                tile.update({m:F(16,9) for m in bars})
                tile.update({i+j:F(2) for i,j in combinations(bars,2)})
                triangles.append(tile)
            for tiles,weight in ((pairs,2),(triangles,1)):
                for choice in product(*(t.items() for t in tiles)):
                    masks,coeff=zip(*choice)
                    diff[sum(masks)]+=F(weight,3*factorial(b))*prod(coeff)
        den=1
        for q in diff.values():
            den=den*q.denominator//gcd(den,q.denominator)
        values=[0]*(1<<len(edges))
        for mask,q in diff.items():
            values[mask]=int(q*den)
        for i in range(len(edges)):
            bit=1<<i
            for start in range(0,len(values),2*bit):
                for j in range(start,start+bit):
                    values[j+bit]+=values[j]
        need(values[0]==0 and min(values[1:])>0, "six-point multiaffine comparison")
        return len(values), F(min(values[1:]),den)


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



    def cover(a,b):
        ranks=Counter()
        for t,count in PROFILES[b].items():
            ranks[sum(j//2 for j in t)]+=count
        initial=ONE
        for _ in range(30):
            if sum(n*(initial/(a*r))**r for r,n in ranks.items())<=initial:
                break
            initial/=2
        else:
            raise RuntimeError("near-one comparison")
        leaves=0
        def verify(lo,hi,depth):
            nonlocal leaves
            if interval(b,a,1+hi,lo)<=lo:
                leaves+=1
                return
            need(depth>0, "uncovered interval at a=%d b=%d, %s <= R <= %s"%(a,b,1+lo,1+hi))
            mid=(lo+hi)/2
            verify(lo,mid,depth-1)
            verify(mid,hi,depth-1)
        lo=initial
        while lo<ORDERS[b]-1:
            hi=min(2*lo,F(ORDERS[b]-1))
            verify(lo,hi,10)
            lo=hi
        return leaves


    IDS={6:'6.2',7:'7.5',8:'8.3',9:'9.9',11:'11.6',12:'12.2',16:'16.11',24:'24.1'}


    def run_higher_arity(certified_profiles):
        PROFILES.clear()
        for b, key in ((6,(6,2)),(7,(7,5)),(8,(8,3)),(9,(9,9)),(11,(11,6)),(12,(12,2)),(16,(16,11)),(24,(24,1))):
            PROFILES[b] = {t: n for t, n in certified_profiles[key].items() if t}
        need(len(TARGETS) == len(set(TARGETS)) == 14, 'target inventory')
        group_checks()
        need(sum(F(1, factorial(j)) for j in range(11)) + F(12, 11*factorial(11)) < F(27183, 10000),
             'exponential constant')
        corners, margin = six_point_certificate()
        target, accepted, visited = four_spectrum()
        need(corners == 32768 and margin == F(269, 486), 'six-point Boolean certificate')
        need(target == F(11, 10) and accepted == 1002 and visited == 1323, 'four-dimensional spectral tilt')
        closed_pairs = set()
        id_map = {6:(6,2), 7:(7,5), 8:(8,3), 9:(9,9), 11:(11,6), 12:(12,2), 16:(16,11), 24:(24,1)}
        leaves_by_target = {}
        total_leaves = 0
        for a, b in TARGETS:
            if (a, b) != (4, 6):
                lv = cover(a, b)
                leaves_by_target[a, b] = lv
                total_leaves += lv
            bi = id_map[b]
            closed_pairs.add((bi[0], bi[1], a))
        need(leaves_by_target[4, 8] == 74 and leaves_by_target[2, 16] == 61 and total_leaves == 340,
             'Stage 2 quoted leaf counts')
        n_psd = exact_psd_checks()
        print(f'[Stage 2] Higher-arity & deg 16,24: 14/14 closed (32768-corner cube surplus {margin}; '
              f'4D tilt 11/10 in {accepted}/{visited} boxes; {total_leaves} interval leaves; {n_psd} PSD instances)')
        return closed_pairs, n_psd
    return run_higher_arity(certified_profiles)


# ============================================================================
# Stage 3: Degrees 6..12 at a=2,3 via 3D tilted plane & LP duals (15/20 closed)
# ============================================================================
def stage_small_degree_lp():


    def check(ok, message):
        if not ok:
            raise RuntimeError(message)


    GRID = 1 << 24
    TILE_GRID = 256
    TILE_SCALE = 1 << 18


    def root_floor(n, d):
        check(n >= 0 and d > 0, 'integer root domain')
        if d == 1 or n < 2:
            return n
        if d == 2:
            return isqrt(n)
        x = 1 << ((n.bit_length()+d-1)//d)
        for _ in range(n.bit_length()+d+2):
            y = ((d-1)*x+n//x**(d-1))//d
            if y >= x:
                return x
            x = y
        raise RuntimeError('integer root failed to converge')


    def up(x, p=1, q=1):
        x = F(x)
        check(x >= 0 and p >= 0 and q > 0, 'upper power domain')
        if p == 0:
            return F(1)
        if not x:
            return F(0)
        exponent = F(p,q)
        p,q = exponent.numerator,exponent.denominator
        u,v = x.numerator**p*GRID**q, x.denominator**p
        h = root_floor(u//v,q)
        return F(h+(h**q*v < u),GRID)


    def tilt_boxes():
        # lambda1 and lambda2 in [i/B,(i+1)/B], lambda3 = 3-lambda1-lambda2.
        # The sorted, trace-three simplex is covered, including its boundary.
        B = 384
        ks = range(2,13)
        goal = {k:(F(6,5) if k==2 else F(4,3)) for k in ks}
        for i in range(B,3*B+1):
            for j in range(0,min(i,3*B-i)+1):
                ls = (i,j,max(0,3*B-i-j-2))
                hs = (i+1,j+1,3*B-i-j)
                if ls[2] > hs[1]:
                    continue
                P = max(B**3,prod(ls)+B*sum(x*x for x in ls)-3*B**3)
                P_hi = F(prod(hs)+B*sum(x*x for x in hs)-3*B**3,B**3)
                s = max(F(0),(F(sum(x*x for x in ls),B**2)-3)/2)
                check(s<=3 and P_hi>=1,'pivot spectral enclosure')
                terms = (1+s)**2 if s<=1 else 2*s*(1+s) if s<=2 else 3*s*s
                pivot = max(F(1),F(4,3)*terms/P_hi**2)
                s_hi = F(sum(max(abs(l-B),abs(h-B))**2 for l,h in zip(ls,hs)),2*B**2)
                for k in ks:
                    if k>=3 and s_hi<=F(1,4):
                        continue  # analytic near-orthogonal estimate in the proof
                    m,d = 3*k,3*k+1
                    low = [max(d*x,3*B) for x in ls]
                    high = [max(d*x,3*B) for x in hs]
                    trace = 3*B*d+sum(max(0,3*B-d*x) for x in ls)
                    var_n = sum(max(0,low[v]-high[w])**2 for v,w in ((0,1),(0,2),(1,2)))
                    correction = pivot*(1+F((m+3)*var_n,72*high[0]**2))
                    left = P**k*prod(low)*3**(m+3)*(B*d)**m
                    right = B**(3*k)*trace**(m+3)
                    check(left*correction.numerator*goal[k].denominator >=
                          right*correction.denominator*goal[k].numerator,
                          f'three-plane tilt {k},{i},{j}')
        return goal


    @lru_cache(None)
    def projections():
        eu = F(27183,10000)
        check(sum(F(1,factorial(i)) for i in range(10))+F(11,10*factorial(10)) < eu,
              'upper exponential series')
        # 1.64873 is an upper bound for sqrt(e).
        half = F(164873,100000)
        check(half**2 > eu, 'upper half exponential')
        tilt = tilt_boxes()
        cs = {}
        for k in range(2,13):
            n = 2*k
            c2 = F(k,k+1)**2
            # k=2 uses the elementary pair bound alone.
            if k >= 3:
                check((1-c2)*(1+c2)**k >= 1 and
                      2**(k+2)*(n+1)**(n+1) >= (n+2)**(n+2), 'two-plane endpoints')
            v2 = factorial(n+1)/eu**n if k >= 3 else F(1)
            v3 = F(factorial(3*k+2),2)*tilt[k]*F(3,4)**k/half**(9*k)
            for a,value in ((2,v2),(3,v3)):
                # The all-leaves monomial also follows from the one-slot star.
                cs[a,k] = max(1+a*(k-1),int(value*TILE_SCALE)/F(TILE_SCALE))
        return cs


    def four_pair_lift(t, closed):
        # Evaluate the twelve ordered Fock minorants on a four-vertex
        # path or cycle, with every traversed w equal to t and chords zero.
        W = [[1 if i==j else t if abs(i-j)==1 or (closed and abs(i-j)==3) else 0
              for j in range(4)] for i in range(4)]
        best = F(0)
        for i in (0,1):  # the other two eliminations are reflections
            left = [j for j in range(4) if j!=i]
            S = [[W[j][k]+F(10,11)*W[j][i]*W[i][k] for k in left] for j in left]
            d,e,f = S[0][0],S[1][1],S[2][2]
            x,y,z = S[0][1],S[0][2],S[1][2]
            per = d*e*f+d*z*z+e*y*y+f*x*x+2*x*y*z
            best = max(best, per+F(2,3)*max(d*z*z,e*y*y,f*x*x))
        return best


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


    @lru_cache(None)
    def tile_constants(a):
        # Minorize the cycle gain by c*t^(j*p/8) on every grid interval.
        cs = projections()
        table = [[] for _ in range(13)]
        tuned = []
        for k in map(F,('5/4','3/2','2','5/2','3','4','6','8','12','20')):
            theta = 2*a/(k*(k+2))
            if theta <= 1:
                tuned.append((a*(1-theta),theta*k,theta*k*k))
        for idx in range(TILE_GRID):
            t = F(idx,TILE_GRID)
            x = t*t
            pair = 1+a*x
            path = max(pair,1+2*a*x*x,cs[a,3]*x*x)
            tri = max(1+a*x+2*a*x*x,path)
            for w,u,v in tuned:
                path = max(path,1+(w+u)*x,1+2*u*x+v*x*x)
                tri = max(tri,1+(w+2*u)*x+v*x*x)
            four = closed_four = 1
            if a == 2:
                z = F(6,5)*x
                path = max(path,(1+z)**2+F(5,3)*z*z)
                tri = max(tri,(1+z)**2+F(5,3)*(t+z)**2)
                four,closed_four = four_pair_lift(t,False),four_pair_lift(t,True)
            choices = [(s,int(TILE_SCALE*v)) for s,v in ((2,pair),(3,path),(4,four))]
            dynamic = [TILE_SCALE]
            for j in range(1,13):
                base = max([dynamic[-1]]+[dynamic[j-s]*v//TILE_SCALE for s,v in choices if s<=j])
                dynamic.append(base)
                if j == 3:
                    base = max(base,int(TILE_SCALE*tri))
                if j == 4:
                    base = max(base,int(TILE_SCALE*closed_four))
                table[j].append(base)
        cert = {}
        for j in range(2,13):
            values = [v**8 for v in table[j]]
            for p in range(1,25):
                numer = TILE_GRID**(j*p)
                r = min(numer*v//k**(j*p) for k,v in enumerate(values,1))
                cert[j,p] = F(root_floor(r,8),TILE_SCALE)
        return cert


    @lru_cache(None)
    def type_constants(a,typ):
        c = tile_constants(a)
        return [prod(c[j,p] for j in typ) for p in range(1,25)]


    @lru_cache(maxsize=12288)
    def scalar_cap(a,typ,U):
        if not typ:
            return F(1)
        s = sum(typ)
        r = sum(j//2 for j in typ)
        e = s if typ[0] == typ[-1] else 2*r
        bound = min(F(1),up((up(U,1,r)-1)/a,e,2))
        for p,c in enumerate(type_constants(a,typ),1):
            if c > U and (U/c)**8 < bound**p:
                bound = min(bound,up(U/c,8,p))
        return bound


    def row_ratios(a,b,U,H=1):
        prev = F(1)
        roots = []
        cap = min(F(H),(U-1)/a)
        for j in range(1,b):
            v = min(cap*prev,U/projections()[a,j+1])
            roots.append(v/prev)
            prev = v
        return sorted(roots,reverse=True)


    def row_prices(a,b,profile,trans,U):
        idx = next(i for (n,i),(order,t,raw) in ACTIONS.items() if n==b and order==sum(profile.values())+1)
        loads = path_loads(b,idx)
        ratios = row_ratios(a,b,U)
        caps = {}
        def cap(typ):
            if typ not in caps:
                caps[typ] = scalar_cap(a,typ,U)
            return caps[typ]
        @lru_cache(None)
        def powers(p):
            return [up(v,p.numerator,p.denominator) for v in ratios]
        prices = {}
        for typ,n in profile.items():
            s = sum(typ)
            N = cap(typ)
            best = n*N
            pairs = 2*typ.count(2)
            for gamma in (F(1),F(3,4),F(1,2),F(1,4)):
                v = powers(gamma*s/4)
                sq = sum(x*x for x in v)
                off = ((sum(v)**2-sq)/(b-2) if trans>=3 else sq-(v[0]-v[1])**2)
                price = F(n,s*(b-1))*(pairs*sq+(s-pairs)*off)
                best = min(best,price*up(N, (1-gamma).numerator,(1-gamma).denominator))
            # Consecutive images of points in cycles of one chosen length.
            for length in set(typ):
                m = length*typ.count(length)
                other = tuple(j for j in typ if j!=length)
                B = cap(other)
                for r in range(1,length):
                    multiplicity = loads[typ,length,r]
                    check(multiplicity >= 1, 'path incidence')
                    for p in {F(1),F(1,2),F(m,2*r)}:
                        e = F(m,2)/p-r
                        if e < 0:
                            continue
                        H = sum(powers(p))
                        exponent = 2*p/m
                        xmax = min(up(N/B,exponent.numerator,exponent.denominator),F(1))
                        # Evaluate the scalar maximum with upper enclosures.
                        if e == 0:
                            val = H**(r-1)
                        elif r == 1:
                            val = up(xmax,e.numerator,e.denominator)
                        else:
                            x = min(xmax,H*e/(e+r-1))
                            val = up(x,e.numerator,e.denominator)*(H-x)**(r-1)
                        best = min(best,F(b*multiplicity,m)*B*H*val)
            prices[typ] = best
        return prices


    @lru_cache(None)
    def path_loads(b,idx):
        """Maximal multiplicity of each prescribed ordered path, by conjugacy."""
        order,t,_ = ACTIONS[b,idx]
        extension = Counter()
        profile = Counter()
        for g in elements(b,idx):
            typ = cycle_type(g)
            profile[typ] += 1
            if not all(g[i]==i+1 for i in range(t-1)):
                continue
            path = [0]
            while g[path[-1]] != 0:
                path.append(g[path[-1]])
            for r in range(t-1,len(path)):
                extension[typ,len(path),r,bytes(path[:r+1])] += 1
        loads = Counter()
        for (typ,l,r,_),n in extension.items():
            loads[typ,l,r] = max(loads[typ,l,r],n)
        for typ,n in profile.items():
            for l in set(typ):
                for r in range(1,min(l,t)):
                    num = n*l*typ.count(l)
                    den = factorial(b)//factorial(b-r-1)
                    check(num%den==0,'short path incidence')
                    loads[typ,l,r] = num//den
                check(all(loads[typ,l,r]>0 for r in range(1,l)),'full path incidence')
        return loads


    def near_one(a,profile):
        t = F(1)
        for _ in range(24):
            if sum(n*(t/(a*r))**r for typ,n in profile.items()
                   for r in [sum(j//2 for j in typ)]) <= t:
                return t
            t /= 2
        raise RuntimeError('identity ray')


    def cover(a,b,i,profile,depth_limit=3):
        order,trans,_ = ACTIONS[b,i]
        lo = near_one(a,profile)
        failed, passed = [], 0
        @lru_cache(None)
        def price(t):
            return sum(row_prices(a,b,profile,trans,1+t).values())
        while lo < order-1:
            hi = min(2*lo,F(order-1))
            todo = [(lo,hi,0)]
            while todo:
                left,right,depth = todo.pop()
                if price(right) <= left:
                    passed += 1
                elif depth == depth_limit or (price(left)>left and price(right)>right and depth>=2):
                    failed.append((1+left,1+right))
                else:
                    mid = (left+right)/2
                    todo.extend(((mid,right,depth+1),(left,mid,depth+1)))
            lo = hi
        bands = []
        for left,right in sorted(failed):
            if bands and bands[-1][1] == left:
                bands[-1] = (bands[-1][0],right)
            else:
                bands.append((left,right))
        return passed,bands


    def edge(i,j):
        return max(i,j)*(max(i,j)-1)//2+min(i,j)


    def cycle_lists(g):
        seen = set()
        out = []
        for i in range(len(g)):
            if i in seen:
                continue
            c = []
            while i not in seen:
                seen.add(i)
                c.append(i)
                i = g[i]
            if len(c)>1:
                out.append(c)
        return out


    def class_reps(b,idx):
        identity = bytes(range(b))
        raw = ACTIONS[b,idx][2]
        gens = [bytes.fromhex(s) for s in raw.split()]
        maps = [(bytes.maketrans(identity,g),identity.translate(bytes.maketrans(g,identity))) for g in gens]
        unseen = set(elements(b,idx))
        unseen.remove(identity)
        reps = []
        for root in sorted(unseen):
            if root not in unseen:
                continue
            unseen.remove(root)
            queue = [root]
            size = 1
            while queue:
                g = queue.pop()
                for t,inv in maps:
                    h = bytes(g[i] for i in inv).translate(t)
                    if h in unseen:
                        unseen.remove(h)
                        queue.append(h)
                        size += 1
            reps.append((root,size))
        return reps


    class PatternOrbits:
        def __init__(self,b,idx):
            self.b = b
            self.pairs = [(i,j) for j in range(b) for i in range(j)]
            ident = bytes(range(len(self.pairs)))
            self.maps = [bytes.maketrans(ident,bytes(edge(g[i],g[j]) for i,j in self.pairs))
                         for g in map(bytes.fromhex,ACTIONS[b,idx][2].split())]
            self.seen = {}
            self.sizes = {}

        def orbit(self,pattern):
            if pattern not in self.seen:
                reached = {pattern}
                queue = [pattern]
                while queue:
                    p = queue.pop()
                    for tab in self.maps:
                        q = bytes(sorted(p.translate(tab)))
                        if q not in reached:
                            reached.add(q)
                            queue.append(q)
                rep = min(reached)
                self.sizes[rep] = len(reached)
                self.seen.update(dict.fromkeys(reached,rep))
            return self.seen[pattern]

        def allowed(self,pattern):
            inds = set(pattern)
            verts = {v for e in inds for v in self.pairs[e]}
            if len(verts) == 2*len(inds) and all(pattern.count(e)==2 for e in inds):
                return True
            if self.b>8 and len(verts)>4:
                return False
            return len(pattern)<=self.b and all(sum(v in self.pairs[e] for e in inds)<=2 for v in verts)


    def mono(*indices):
        return bytes(sorted(indices))


    def pmul(A,B):
        ans = Counter()
        for s,c in A.items():
            for t,d in B.items():
                ans[bytes(sorted(s+t))] += c*d
        return ans


    def add_scaled(A,B,c):
        for t,x in B.items():
            A[t] += c*x


    ONE = {b'':F(1)}


    def block_polys(a,vertices):
        n = len(vertices)
        if n == 1:
            return [ONE]
        if n == 2:
            e = edge(*vertices)
            return [{b'':F(1),mono(e,e):F(a)}]
        if n == 3:
            polys = []
            for i in vertices:
                j,k = [v for v in vertices if v!=i]
                e,f,h = edge(i,j),edge(i,k),edge(j,k)
                ee,ff,hh,ww = mono(e,e),mono(f,f),mono(h,h),mono(e,e,f,f)
                polys.append({b'':F(1),hh:F(a),ww:F(2*a)})
                polys.append({ww:F(projections()[a,3])})
                if a==2:
                    t = F(6,5)
                    polys.append({b'':F(1),ee:t,ff:t,hh:F(5,3),
                                  mono(e,f,h):F(10,3)*t,ww:F(8,3)*t*t})
                else:
                    kappa = F(2)
                    theta = F(2*a)/(kappa*(kappa+2))
                    polys.append({b'':F(1),ee:theta*kappa,ff:theta*kappa,
                                  hh:a*(1-theta),ww:theta*kappa**2})
            return polys
        check(n == 4 and a == 2,'block dimensions')
        polys = []
        for pivot in vertices:
            a0,a1,a2 = left = [v for v in vertices if v!=pivot]
            def entry(i,j):
                out = Counter(ONE if i==j else {mono(edge(i,j)):F(1)})
                out[mono(edge(i,pivot),edge(j,pivot))] += F(10,11)
                return out
            d,e,f = [entry(j,j) for j in left]
            x,y,z = entry(a0,a1),entry(a0,a2),entry(a1,a2)
            square = [pmul(diag,pmul(off,off)) for diag,off in ((d,z),(e,y),(f,x))]
            per = pmul(d,pmul(e,f))
            add_scaled(per,pmul(x,pmul(y,z)),2)
            for term in square:
                add_scaled(per,term,1)
            for term in square:
                candidate = per.copy()
                add_scaled(candidate,term,F(2,3))
                polys.append(candidate)
        return polys


    def central_shapes(b,a,allowed):
        # Uniformly relabel any partition using the following block sizes.
        def parts(left,mx):
            if not left:
                yield ()
            for k in range(min(left,mx),0,-1):
                for tail in parts(left-k,k):
                    yield (k,)+tail
        for sizes in parts(b,4 if a==2 else 3):
            if sizes[0]<2 or sizes.count(1)>2:
                continue
            # Symmetrization makes all root and terminal choices equivalent.
            # Pure three-cell projections can be used independently of one another.
            nt = sizes.count(3)
            for t in range(nt+1):
                for mode in ((0,2) if nt>t else (0,)):
                    first = 0
                    poly = ONE
                    threes = 0
                    for k in sizes:
                        ps = block_polys(a,list(range(first,first+k)))
                        pick = 0
                        if k==3:
                            pick = 1 if threes<t else mode
                            threes += 1
                        factor = {p:c for p,c in ps[pick].items() if allowed(p)}
                        poly = {p:c for p,c in pmul(poly,factor).items() if allowed(p)}
                        first += k
                    yield sizes,t,mode,poly


    def abstract_shape(p,pairs):
        # Canonical unlabeled graph of paths and cycles with integer edge exponents.
        adj = {}
        for e,m in Counter(p).items():
            i,j = pairs[e]
            adj.setdefault(i,[]).append((j,m))
            adj.setdefault(j,[]).append((i,m))
        out = []
        while adj:
            v = next((i for i in adj if len(adj[i])==1),next(iter(adj)))
            cyc = len(adj[v])==2
            initial = v
            prev = None
            seq = []
            while True:
                options = [(j,w) for j,w in adj[v] if j!=prev]
                del adj[v]
                if not options:
                    break
                j,w = options[0]
                seq.append(w)
                prev,v = v,j
                if v==initial:
                    break
            z = tuple(seq)
            if cyc:
                z = min(x[i:]+x[:i] for x in (z,z[::-1]) for i in range(len(z)))
            else:
                z = min(z,z[::-1])
            out.append((int(cyc),z))
        return tuple(sorted(out))


    def populations(b,key):
        # Number of injections divided by the component automorphism orders.
        count,used = 1,0
        for cyc,z in key:
            L = len(z)
            n = L if cyc else L+1
            used += n
            if cyc:
                aut = sum(x[i:]+x[:i]==z for x in (z,z[::-1]) for i in range(L))
            else:
                aut = 1+int(z==z[::-1])
            count *= aut
        count *= prod(factorial(n) for n in Counter(key).values())
        total = factorial(b)//factorial(b-used)
        check(total%count==0,'pattern automorphisms')
        return total//count


    def angular_projections_for_routes(a,b):
        # Rational color weights below the Fock lift. The first variable has
        # probability one in the first color. Every later row has total mass one.
        rows = []
        for m in range(b):
            if m==0:
                tau = F(1)
            else:
                h = min(1000,root_floor((1+2*m)*1000**m,m)-1000)
                tau = max(F(h,1000), F(1,m))
                check(tau>=F(1,m) and (1+tau)**m<=1+2*m,'color lift parameter')
            full = int(1/tau)
            rows.append([tau]*full+[1-full*tau])
        return rows


    @lru_cache(None)
    def color_coeff(b,typ):
        rows = angular_projections_for_routes(2,b)
        @lru_cache(None)
        def rec(mask,parts):
            if not parts:
                return F(1)
            labels = [i for i in range(b) if mask>>i&1]
            k = parts[0]
            ans = F(0)
            for S in combinations(labels,k):
                same = sum(prod(rows[j][h] for j in S) for h in range(min(len(rows[j]) for j in S)))
                ans += same*rec(mask-sum(1<<i for i in S),parts[1:])
            return ans/comb(len(labels),k)
        return rec((1<<b)-1,tuple(typ))


    def pattern_model(a,b,idx,profile):
        host = PatternOrbits(b,idx)
        averaged = {}
        for g,size in class_reps(b,idx):
            cs = cycle_lists(g)
            typ = tuple(sorted(map(len,cs)))
            edges = [(edge(u,c[(j+1)%len(c)]),len(c))
                     for c in cs for j,u in enumerate(c) if len(c)>2 or j==0]
            local = {}
            # All placements of the given length signature are invariant under
            # independent cycle rotation and interchange of equal-length cycles.
            for h in range(1,sum(typ)//2+1):
                for picked in combinations(edges,h):
                    used = Counter(l for e,l in picked)
                    if any(2*n>l*typ.count(l) for l,n in used.items()):
                        continue
                    p = bytes(sorted(e for e,l in picked for _ in range(2)))
                    if not host.allowed(p):
                        continue
                    key = (abstract_shape(p,host.pairs),tuple(sorted((l,2*n) for l,n in used.items())))
                    entry = local.setdefault(key,Counter())
                    entry[host.orbit(p)] += 1
            # Keep an entire directed triangle or quadrilateral. Opposite
            # orientations have the same undirected weight.
            for c in cs:
                if len(c) in (3,4):
                    p = bytes(sorted(edge(i,c[(j+1)%len(c)]) for j,i in enumerate(c)))
                    key = (abstract_shape(p,host.pairs),((len(c),len(c)),))
                    local.setdefault(key,Counter())[host.orbit(p)] += 1
            for key,atoms in local.items():
                out = averaged.setdefault((typ,key),Counter())
                total = sum(atoms.values())
                for rep,n in atoms.items():
                    out[rep] += F(size*n,total)
        # Total mass of simple directed paths of s arcs for a weighted start.
        path_starts = {}
        for s in (1,2,3):
            counts = Counter()
            for vs in permutations(range(b),s+1):
                p = bytes(sorted(e for j in range(s) for e in (edge(vs[j],vs[j+1]),)*2))
                counts[host.orbit(p)] += 1
            path_starts[s] = counts
        double_match = Counter()
        for e,f in combinations(range(len(host.pairs)),2):
            if set(host.pairs[e]).isdisjoint(host.pairs[f]):
                double_match[host.orbit(mono(e,e,f,f))] += 1
        atoms = sorted({rep for route in averaged.values() for rep in route} |
                       {rep for counts in path_starts.values() for rep in counts} | set(double_match))
        shape = {rep: abstract_shape(rep,host.pairs) for rep in atoms}
        relevant = set(shape.values())
        atomset = set(atoms)
        budgets = []
        saved = set()
        def store(baseline,coeff,self_coeff=None):
            row = (baseline,tuple(sorted((k,v) for k,v in coeff.items() if v)),
                   tuple(sorted((self_coeff or {}).items())))
            if row not in saved:
                saved.add(row)
                budgets.append(row)
        for sizes,t,mode,p in central_shapes(b,a,host.allowed):
            shapes = Counter()
            for m,c in p.items():
                if m:
                    shapes[abstract_shape(m,host.pairs)] += c
            co = {rep:shapes[k]*F(host.sizes[rep],populations(b,k))
                  for rep,k in shape.items() if k in shapes}
            store(p.get(b'',0),co)
        # A fixed relabelling, averaged only under T, can concentrate a block
        # budget on the matching and path orbits that actually occur in the top.
        if b<=9:
            generators = [bytes.fromhex(t) for t in ACTIONS[b,idx][2].split()]
            chain = [generators]
            ident = bytes(range(b))
            for k0 in range(b):
                gens = chain[-1]
                tabs = [bytes.maketrans(ident,g) for g in gens]
                tr = {k0:ident}
                todo = [k0]
                while todo:
                    u = todo.pop()
                    for t0 in tabs:
                        if t0[u] not in tr:
                            tr[t0[u]]=tr[u].translate(t0)
                            todo.append(t0[u])
                inv = {u:bytes.maketrans(v,ident) for u,v in tr.items()}
                chain.append(sorted({v.translate(t0).translate(inv[t0[u]])
                                     for u,v in tr.items() for t0 in tabs}-{ident}))
            # Right coset transversal by anchor positions of 0,1,... .
            # Direct consecutive swaps generate S_b on the right of a T-orbit.
            # Use the lexicographic canonical image of an ordered labeling.
            def canonical(p):
                q=list(p)
                for h in range(b):
                    # Find which positions can carry h while preserving the
                    # labels 0,...,h-1 already placed.
                    tr=transports[h]
                    j=min(i for i,u in enumerate(q) if u in tr)
                    tab=tr[q[j]]
                    q=[tab[u] for u in q]
                return bytes(q)
            transports = []
            for h,gens in enumerate(chain[:-1]):
                found={h:ident}; pending=[h]
                while pending:
                    u=pending.pop()
                    for g in gens:
                        if g[u] not in found:
                            found[g[u]]=found[u].translate(bytes.maketrans(ident,g))
                            pending.append(g[u])
                transports.append({u:ident.translate(bytes.maketrans(w,ident)) for u,w in found.items()})
            representatives={ident}; todo=[ident]
            while todo:
                p0=todo.pop()
                for h in range(b-1):
                    q=list(p0);q[h],q[h+1]=q[h+1],q[h]
                    p1=canonical(q)
                    if p1 not in representatives:
                        representatives.add(p1);todo.append(p1)
            check(len(representatives)*ACTIONS[b,idx][0]==factorial(b),'labeling cosets')
            ids=bytes(range(len(host.pairs)))
            tabs=[bytes.maketrans(ids,bytes(edge(g[u],g[v]) for u,v in host.pairs))
                  for g in sorted(representatives)]
            for sizes,t,mode,p in central_shapes(b,a,host.allowed):
                if not all(k>=2 for k in sizes) and sizes.count(1)>1:
                    continue
                valid=[(m,c) for m,c in p.items() if m and abstract_shape(m,host.pairs) in relevant]
                for tab in tabs:
                    co=Counter()
                    for m,c in valid:
                        rep=host.orbit(bytes(sorted(m.translate(tab))))
                        if rep in atomset:
                            co[rep]+=c
                    store(p.get(b'',0),co)
        if a==2:
            co = {}
            for rep,k in shape.items():
                if all(cyc or z==(2,) for cyc,z in k) and all(not cyc or set(z)=={1} for cyc,z in k):
                    typ = tuple(sorted(len(z) if cyc else 2 for cyc,z in k))
                    co[rep] = 2**sum(cyc for cyc,z in k)*color_coeff(b,typ)*host.sizes[rep]
            # Avoid counting a small cycle both in its orbit mean and as a type.
            direct = {typ:color_coeff(b,typ) for typ in profile if any(l>2 for l in typ) and typ not in ((3,),(4,))}
            store(1,co,direct)
            tau = angular_projections_for_routes(2,b)[-1][0]
            def last_step(typ):
                fixed = b-sum(typ)
                val = fixed*color_coeff(b-1,typ) if fixed else 0
                for j in set(typ):
                    short = list(typ)
                    short.remove(j)
                    if j>2:
                        short.append(j-1)
                    val += tau*j*typ.count(j)*color_coeff(b-1,tuple(sorted(short)))
                return val/b
            rich = {}
            for rep,k in shape.items():
                if rep in co:
                    typ = tuple(sorted(len(z) if cyc else 2 for cyc,z in k))
                    rich[rep] = 2**sum(cyc for cyc,z in k)*last_step(typ)*host.sizes[rep]
                elif k.count((0,(2,2)))==1 and all(not cyc and z in ((2,),(2,2)) for cyc,z in k):
                    r = len(k)-1
                    rich[rep] = host.sizes[rep]*tau**2*(color_coeff(b-1,(2,)*r)+
                                                        color_coeff(b-1,(2,)*(r+1)))/b
            store(1,rich,{typ:last_step(typ) for typ in direct})
        # Deletion kernels: keep any fixed number of edges with their original
        # multiplicities, grouping images by the true T-orbits.
        deletion = []
        for rep in atoms:
            es = sorted(set(rep))
            for h in range(1,len(es)):
                choices = Counter()
                for sub in combinations(es,h):
                    small = bytes(e for e in rep if e in sub)
                    root = host.orbit(small)
                    if root not in atomset:
                        break
                    choices[root] += 1
                else:
                    deletion.append((rep,h,len(es),choices,shape[rep]))
        for (typ,key),route in averaged.items():
            check(sum(route.values())==profile[typ], 'placement mass')
        return atoms,sorted(averaged.items()),budgets,path_starts,deletion,double_match


    def mean_row_cap(a,b,U,H):
        """Bound the total edge mass using disjoint matching moments."""
        h = b//2
        M = b*(b-1)//2
        coeffs = [[F(a**r*comb(h,r),factorial(b)//(factorial(b-2*r)*2**r*factorial(r)))
                   for r in range(1,h+1)]]
        if a == 2:
            coeffs.append([color_coeff(b,(2,)*r) for r in range(1,h+1)])
        def infeasible(E):
            moments = [E,max(F(0),((1+F(1,M))*E**2-2*H*E)/2)]
            for r in range(3,h+1):
                moments.append(moments[-1]*max(F(0),E-2*(r-1)*H)/r)
            return any(1+sum(c*v for c,v in zip(row,moments))>U for row in coeffs)
        lo,hi = 0, (b*H.numerator*256+2*H.denominator-1)//(2*H.denominator)
        while hi-lo>1:
            mid=(lo+hi)//2
            if infeasible(F(mid,256)):
                hi=mid
            else:
                lo=mid
        return min(H,F(2*hi,256*b))


    def model_rows(a,b,idx,profile,model,L,U):
        # Variables are the total V_type/(R-1) and the orbit means mu/(R-1).
        # All right sides are nonnegative, including the rows with zero right side.
        atoms,routes,budgets,path_starts,deletion,double_match = model
        types = sorted(profile)
        ix = {k:i for i,k in enumerate(types+atoms)}
        rows = []
        for baseline,co,direct in budgets:
            terms = {ix[k]:v for k,v in co}
            terms.update({ix[k]:v for k,v in direct})
            rows.append((terms,1+F(1-baseline,L-1)))
        individual = row_prices(a,b,profile,ACTIONS[b,idx][1],U)
        for typ in types:
            rows.append(({ix[typ]:F(1)},individual[typ]/(L-1)))
        caps = {typ:scalar_cap(a,typ,U) for typ in set(types)|
                {tuple(j for j in typ if j==l) for typ in types for l in typ}}
        factors = {}
        for (typ,(shape,signature)),route in routes:
            key = (typ,signature)
            if key not in factors:
                frac = {l:F(n,l*typ.count(l)) for l,n in signature}
                f = max(frac.values())
                e = 1-f
                c = up(caps[typ],e.numerator,e.denominator)
                for l in set(typ):
                    e = f-frac.get(l,0)
                    c *= up(caps[(l,)*typ.count(l)],e.numerator,e.denominator)
                factors[key] = up(c)
            rows.append(({ix[typ]:F(1),**{ix[k]:-v*factors[key] for k,v in route.items()}},F(0)))
        for rep,h,d,small,shape in deletion:
            cap = F(1)
            if all(not cyc and z==(2,) for cyc,z in shape):
                cap = min(cap,up((up(U,1,d)-1)/a,d-h))
            if shape==((0,(2,2)),):
                cap = min(cap,up(U/projections()[a,3],1,2))
            count = sum(small.values())
            rows.append(({ix[rep]:F(1),**{ix[k]:-cap*F(v,count) for k,v in small.items()}},F(0)))
        # Start in the distribution proportional to a whole short-path monomial.
        # One inequality for each initial path length suffices, using the best
        # available continuation from any cycle length in the permutation.
        loads = path_loads(b,idx)
        H = sum(row_ratios(a,b,U))
        for typ in types:
            for s,counts in path_starts.items():
                best = None
                for l in sorted(set(typ)):
                    m = l*typ.count(l)
                    other = tuple(j for j in typ if j!=l)
                    B = scalar_cap(a,other,U)
                    N = caps[typ]
                    xmax = min(F(1),up(N/B,2,m))
                    for r in range(s,min(l-1,m//2)+1):
                        e = F(m,2)-r
                        d = r-s
                        x = min(xmax,H*e/(e+d)) if e+d else xmax
                        val = up(x,e.numerator,e.denominator)*(H-x)**d
                        price = F(loads[typ,l,r],m)*B*val
                        best = price if best is None else min(best,price)
                if best is not None:
                    rows.append(({ix[typ]:F(1),**{ix[k]:-n*best for k,n in counts.items()}},F(0)))
        # A common walk charges all types through the same prescribed path.
        order,t,_ = ACTIONS[b,idx]
        ratios = row_ratios(a,b,U)
        for power in (F(1,2),F(1)):
            H0 = sum(up(y,power.numerator,power.denominator) for y in ratios)
            for r in range(1,min(b-1,t+1)+1):
                for s in range(min(r,3)+1 if power==1 else 1):
                    load_cost = {}
                    d = r-max(1,s)
                    for typ in types:
                        for l in sorted(set(typ)):
                            m = l*typ.count(l)
                            e = F(m,2)/power-r
                            if l<=r or e<0:
                                continue
                            B = scalar_cap(a,tuple(j for j in typ if j!=l),U)
                            z = 2*power/m
                            xmax = min(F(1),up(caps[typ]/B,z.numerator,z.denominator))
                            x = min(xmax,H0*e/(e+d)) if e+d else xmax
                            load_cost[typ,l] = m/(B*up(x,e.numerator,e.denominator)*(H0-x)**d)
                    for mode in ('all','closed','long'):
                        for f in range(min(2,t-r+1)+1):
                            terms = Counter()
                            mass,raw = 0,0
                            for (typ,l),cost in load_cost.items():
                                h = b-sum(typ)
                                if h<f or (mode=='closed' and l!=r+1) or (mode=='long' and l==r+1):
                                    continue
                                terms[ix[typ]] += cost*F(comb(h,f),comb(b,f))
                                mass += profile[typ]*l*typ.count(l)*factorial(h)//factorial(h-f)
                                raw += loads[typ,l,r]
                            if not terms:
                                continue
                            fixed = min(t,r+f+(mode=='closed'))
                            load = min(raw,order*factorial(b-fixed)//factorial(b))
                            if r+1+f<=t:
                                den = factorial(b)//factorial(b-r-1-f)
                                check(mass%den==0,'anchored incidence')
                                load = min(load,mass//den)
                            check(load>0,'joint path capacity')
                            if s:
                                terms.update({ix[k]:-load*n for k,n in path_starts[s].items()})
                                rhs = F(0)
                            else:
                                rhs = (b-f)*load*H0/(L-1)
                            rows.append((dict(terms),rhs))
        # Moment constraints for the total undirected edge mass E and all
        # unoriented disjoint pairs / oriented adjacent pairs.
        num_edges = comb(b,2)
        single = ix[next(iter(path_starts[1]))]
        for j in range(1,2*b+1):
            z = F(j,2*b)*num_edges
            rhs = z*z/(L-1)
            adjacent = {ix[k]:-v for k,v in path_starts[2].items()}
            matching = {ix[k]:-2*v for k,v in double_match.items()}
            rows.append(({single:(2*z-1)*num_edges,**adjacent,**matching},rhs))
            rows.append(({single:(8*z/b-2)*num_edges,**adjacent},4*rhs/b))
            rows.append(({single:((2*z)*(1+F(1,num_edges))-2*H)*num_edges,**matching},
                         (1+F(1,num_edges))*rhs))
        # Randomly prescribe a partial permutation by choosing distinct domains
        # uniformly and drawing unused images with weights x, or z on the diagonal.
        D = mean_row_cap(a,b,U,H)
        edge_orbit = next(iter(path_starts[1]))
        arity = ACTIONS[b,idx][1]
        order = ACTIONS[b,idx][0]
        for k in range(2,min(arity,b//2)+1):
            fiber = F(order*factorial(b-k),factorial(b))
            for z in (F(1,16),F(1,4),F(1,2),F(1)):
                def denom(d):
                    return prod((1-F(j,b-1))*(d+z)+F(j,b-1) for j in range(k))
                d0,d1 = denom(0),denom(D)
                # Use both the constant cap and its convex chord in mean row mass.
                terms = {}
                for typ in types:
                    s = sum(typ)
                    # Lower dyadic power by reciprocal of an upper power.
                    f = F(k*(b-s),b)
                    beta = 1-F(2*k,b)
                    terms[ix[typ]] = 1/(up(1/z,f.numerator,f.denominator)*
                                        up(caps[typ],beta.numerator,beta.denominator))
                rows.append((terms.copy(),(fiber*d1-z**k)/(L-1)))
                terms[ix[edge_orbit]] = -fiber*(b-1)*(d1-d0)/D
                rows.append((terms,(fiber*d0-z**k)/(L-1)))
        return rows


    @lru_cache(None)
    def small_stabilizers(b,idx):
        counts = [0]*(1<<b)
        for g in elements(b,idx):
            counts[sum(1<<j for j,w in enumerate(g) if j==w)] += 1
        for j in range(b):
            bit = 1<<j
            for mask in range(1<<b):
                if not mask&bit:
                    counts[mask] += counts[mask|bit]
        return [min(counts[mask] for mask in range(1<<b) if bin(mask).count("1")==k)
                for k in range(b+1)]


    def base_rows(a,b,idx,profile,L,U):
        types = sorted(profile)
        stab = small_stabilizers(b,idx)
        rr = row_ratios(a,b,U)
        D = mean_row_cap(a,b,U,sum(rr))
        caps = {typ:scalar_cap(a,typ,U) for typ in types}
        # Upward bound on log_{1+a} U.
        left,right = 0,64*U.numerator.bit_length()
        while right-left>1:
            mid = (right+left)//2
            if (1+a)**mid*U.denominator**64>=U.numerator**64:
                right=mid
            else:
                left=mid
        logU = F(right,64)
        rows = []
        for k in range(2,b+1):
            for p in sorted({F(1),F(1,2),F(b,2*k)}):
                exponent = 1-F(2*k,b)*p
                if exponent<0:
                    continue
                Hp = sum(up(v,p.numerator,p.denominator) for v in rr)
                if p<1:
                    Hp = min(Hp,(b-1)*up(D/(b-1),p.numerator,p.denominator))
                else:
                    Hp = min(Hp,D)
                for z in (F(1,16),F(1,4),F(1,2),F(1)):
                    def denom(aligned):
                        return prod(F(b-1-j,b-1)*(Hp+z)+F(j,b-1)*aligned for j in range(k))
                    terms = {}
                    for h,typ in enumerate(types):
                        s = sum(typ)
                        eta = max(F(l,l//2) for l in typ)
                        av = min(F(1),eta*logU/s)
                        if p<1:
                            av = up(av,p.numerator,p.denominator)
                        aligned = ((b-s)*z+s*av)/b
                        f = F(k*(b-s),b)
                        divisor = up(denom(aligned))*up(1/z,f.numerator,f.denominator)
                        divisor *= up(caps[typ],exponent.numerator,exponent.denominator)
                        terms[h] = 1/divisor
                    rhs = (stab[k]-z**k/denom(z))/(L-1)
                    check(rhs>=0,'base identity charge')
                    rows.append((terms,rhs))
        return rows


    def mixed_rows(a,b,idx,profile,model,L,U):
        types = sorted(profile)
        atoms,routes,_,starts,_,_ = model
        ix = {k:j for j,k in enumerate(types+atoms)}
        loads = path_loads(b,idx)
        H = sum(row_ratios(a,b,U))
        rows = []
        for typ in types:
            lengths = sorted(set(typ))
            if len(lengths)!=2:
                continue
            first,second = ([l]*typ.count(l) for l in lengths)
            bands = []
            t = F(1)
            while t<U:
                u = min(U,t*F(9,8))
                bands.append((scalar_cap(a,tuple(first),u),scalar_cap(a,tuple(second),U/t)))
                t = u
            exponents = {}
            for (key,(_,sig)),route in routes:
                if key!=typ:
                    continue
                if sig not in exponents:
                    es = dict(sig)
                    rem = [1-F(es.get(l,0),l*typ.count(l)) for l in lengths]
                    exponents[sig] = max(prod(up(z,e.numerator,e.denominator)
                                              for z,e in zip(pair,rem)) for pair in bands)
                c = exponents[sig]
                rows.append(({ix[typ]:F(1),**{ix[k]:-c*v for k,v in route.items()}},F(0)))
            N = scalar_cap(a,typ,U)
            for s,counts in starts.items():
                best = None
                for j,l in enumerate(lengths):
                    m = l*typ.count(l)
                    for r in range(s,min(l-1,m//2)+1):
                        e,d = F(m,2)-r,r-s
                        upper = F(0)
                        for pair in bands:
                            B = pair[1-j]
                            xmax = up(min(pair[j],N/B),2,m)
                            x = min(xmax,H*e/(e+d)) if e+d else xmax
                            upper = max(upper,B*up(x,e.numerator,e.denominator)*(H-x)**d)
                        v = F(loads[typ,l,r],m)*upper
                        best = v if best is None else min(best,v)
                if best is not None:
                    rows.append(({ix[typ]:F(1),**{ix[k]:-best*n for k,n in counts.items()}},F(0)))
        return rows


    def dual_bound(rows,profile,number_of_atoms,L,weights):
        bounds = [profile[typ] for typ in sorted(profile)]+[1]*number_of_atoms
        k = len(profile)
        collected = [F(0)]*len(bounds)
        objective = F(0)
        last = -1
        for r,n in weights:
            check(isinstance(r,int) and last<r<len(rows) and isinstance(n,int) and n>0,
                  'dual certificate index or price')
            last = r
            coefficients,rhs = rows[r]
            price = F(n,10**9)
            objective += price*rhs
            for j,v in coefficients.items():
                collected[j] += price*v
        for j,v in enumerate(collected):
            objective += max(0,int(j<k)-v)*bounds[j]/(L-1)
        return objective


    # Gaussian integers and Fock polynomials for independent PSD checks.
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


    def subtract_intervals(bands,added):
        for L,U in sorted(added):
            out = []
            for l,h in bands:
                if U<=l or h<=L:
                    out.append((l,h))
                    continue
                if l<L:
                    out.append((l,L))
                if U<h:
                    out.append((U,h))
            bands = out
        return bands


    def run_small_degree_lp():
        records = json.loads(zlib.decompress(base64.b85decode(WITNESSES)).decode('ascii'))
        target = [(a, b, i) for a in (3, 2) for b, i in ACTIONS if a == 3 or (b, i) not in ((8, 5), (9, 8))]
        check(len(target) == 20 and len(records) == 20, 'target manifest')
        closed_pairs = set()
        open_windows = {}
        tests, witnesses = 0, 0
        for a, b, i in target:
            key = f'{a}/{b}.{i}'
            data, expected = records[key]
            profile = Counter(cycle_type(g) for g in elements(b, i))
            check(profile.pop(()) == 1, 'unique identity')
            _, bands = cover(a, b, i, profile)
            certified = []
            if data:
                model = pattern_model(a, b, i, profile)
                for left, right, weights in data:
                    L, U = F(left), F(right)
                    check(1 < L < U <= ACTIONS[b, i][0], 'interval endpoints')
                    rows = model_rows(a, b, i, profile, model, L, U)
                    if any(r >= len(rows) for r, w in weights):
                        rows.extend(base_rows(a, b, i, profile, L, U))
                    if any(r >= len(rows) for r, w in weights):
                        rows.extend(mixed_rows(a, b, i, profile, model, L, U))
                    check(dual_bound(rows, profile, len(model[0]), L, weights) <= 1,
                          f'dual certificate {key} [{L},{U}]')
                    certified.append((L, U))
            bands = subtract_intervals(bands, certified)
            check(bands == [(F(l), F(h)) for l, h in expected], 'status window ' + key)
            tests += psd_checks(a, b, i)
            witnesses += len(certified)
            if not bands:
                closed_pairs.add((b, i, a))
            else:
                open_windows[(b, i, a)] = bands
        check(1001**9898 <= 19797 * 1000**9898 and 1001**9899 > 19799 * 1000**9899, 'color-law floor crossover')
        check(len(closed_pairs) == 15 and len(open_windows) == 5, 'small-degree LP split')
        print(f'[Stage 3] Small-degree LP & 3D tilt: 15/20 closed ({witnesses} rational witnesses; {tests} PSD instances); '
              f'5 residual windows handed to Stages 4-5')
        return closed_pairs, open_windows, tests

    # Embedded dual witnesses. Each adjacent string is part of one base85 payload.
    WITNESSES = (
        b"c-p<aS(0SU&7QfJxK1N|9(pS@u0+;*@Am=Vej<{YKTD-HeQLEBl@aH_0XXL2f4#~-bNa`8{XhTu*T291_3wXw@elbQgMawfY"
        b"rno;dA`2>^{>*tYR#kOw3@zH``7L(>;LYek8OPAx?8QC59=%Mx>u=NpL+W0b&pb7;#2*~IS>6YO?@2YYqq{pUo-P@f6cl3D0"
        b"T7IS-x^xy`+?Q=j6A$wAuXQ{2Hx~T}$GvD}VJlQp#g4KI*q)=P|OqXzj1s7GJHrD5w2Z#;mo@wMwh}Q?6fChpU?}P5YPi)$A"
        b"*JX70`YX@8Bp%FsUzy^en>=}Q2uKJwI)?CGU`m7P<nspkd~vhbyUt-0#|-*&fu8ejUfTc0Im`&koEvyHwBC#Xv(U%SmZs(l<"
        b"^s{+qx{}!G8WrTUv8r0Fzdu?Mtj@rIT*;}Be<;0qL>#BQaCsv!I*`GwKkxTCOL8Ph^jEvb1t>zX1jC4bU6!bII5|kS)gYV{)"
        b"6H3aQ!zm{O=%FHfzNBgbXpQZp(o@##qt+mms5F~k=HvL%uVyL5{wNxVqOIx&LC0N258R7ptt3&hgZo3YSp@dZd$qBGXua&(("
        b"@t~E5=1LSoF)EBrHw-(k)Y{NZ8ZC#u+v15G>ih!NB9wI*FzA2-Gv~%#wY?YUZV#^<}9oBVt1le-GWv`>=^{ABZ;=Xbth00d^"
        b"0&s^jx8Gj1d%i`<qBKb4@yOaSAP=qNdWFKw{ldg|48GP`*UIyy9+U9aRL~ahY`S#1nZqh1x28i~M$7(ihyUAN06eBD`=q^LB"
        b"!j*?SfC&fOYK_qNz!xLdWXG|Q-Eml70M$beM#6u9Tw453>u-F~-p(lYigSsV#ca{3ZC={(s!6+Kl~L&6}CFLn_FZGG9058hw"
        b"<2rFG$p<8Sp$Tws!J1fYaOBbMzb&$W4@Yo&s!dDet+d=;Q8^|wd7g4~G--oz1B_7)K&8EAp6JA=(y1LNsw9qB0V!*g8l7Kre"
        b"UG*SEk#G`1?XtA5Jp`S}EzyMwDT>?G6(N=|k)5faLziUIrLRs0y<DJ+Nw16>l9;-RW%WQY*GFQ-#CGl?tgf*hXRp@x^!KDg*"
        b"tM;?OA;%B#J+7fUn1N_S{u$m_e;0%$RNp^T$|lZklrK%#<W`v(t8pYxkLczWwq?0+>yTY+!RQE{wAbL;;y;v$U=G@T>{v!-0"
        b"e700=Wj#GX%;(1ED7kU3_CF_&?>HcDEZSr0<3}^V`tgUkTEaZkaSw2{h-1*1GIIHzzfD(;62^8m^BcGNwdI7tsR4RcO_1aMi"
        b"F7s%y2LTrQN%o6GXcE{2iHYcQ{gV3RS3DZ8~U^}+T_M?6|tGF4L7BvhIDb)Q?Bhf|gPB?>hC-k7<HCv^!|Yo?P#pphi&d+Bj"
        b"2bUl;A-yTjN?!RPm3XxPyycZ|X+uzU{5>LYX2&K_>k+7RipdyCop;1I2U0HGWQ6UlxQd@SpL?5X>Dbiwy6MY1j;5Eh-ecs+E"
        b"`ba=Zl8qJOC?i?KYCEn03cI>m7k%{h;Vc1pBwi%eq*#L-O9~b~HFQt7RNRy<x{KLB`>?q5pZGhi<mi?RN>!SAIJ$Ltvbe$Sp"
        b"U_>gf~1L#23UMMy8vq#Nh19|_Ef23=;~c`3k2s}(Ea=kbT{!s-GOe|9nvZ=SKq?DWQy2lJGP}ak!9^*TdFJ9xDEP~kSN}Y+a"
        b"Q#QF^Xeb0zzuA1hQMhmT7SrvMyEAPm?2CnB-C&vuaAk>Lt7EBh>YOC5Nj$TJl3;+~juPyXir-G-1#X9u{c%M|KOeA=UdZ>|>"
        b"7gmPEa2(n%aL#A?k|>d;3qiL19db=x=W?go)~LR69*H`edMuNY)Wf!Vbi=oV39+m#-=gA&~`c1`)stP@MD6*E94LZu;5?Uz$"
        b">Om|3fKD*kKU=>BH*`QnUND7#nVIPIMB{{!L#cnLZlv9za<hL8Pl^&IBGr5w=mx$AOxQXgyS^}8k?~=^}Yeh2tNPCHHX(Z!K"
        b"SyU1YJwx!YHn(_JR*`;{+yE8(wkr9bWMN(veDuKgZ;R8ue_ITulgh5vg>h*&g;-fky8LYz*XIRe>$()|bhDfE{~$0Vvt%Qiw"
        b"J25>PfH8wvTb8)T`OHJ*=jPFc}zie$-9s&8=-l6{%00jy!7^euEQQ(|H%eUhdpF8j%JtB7y>cuFQ~dxQVtm8Irszl*348Ad&"
        b"tz0UFTP|Pv|x;r&JwpyUc=9K!}_4aEcySXHSPyggi{d;FQ^AoVguqoT9rr+A*+#L*)Jlg*7;&qIvYK%M!w++?qKrOJEy>zmo"
        b"bFhz@>%KXm)`i+%Z{4U|zk{2}I)0plO_YGVp)3bUGE89g##W=XdCbvB+6G8Uq^<lq&)Hn{gf;=?TVHGa4bv*^gO_+<O%U>3b"
        b"x;<8E7U0%Uw=n|=^9M0(YNE^oIU-JBd#3<y$D3Ufw*7UxNf-=w}Lx9(R7V(LM#y{KPliAG@*uf_{YR9Y(F*5L*%%nCpk&vFv"
        b"O@3_XjrcW$BSwT?G?S?hV~%P5!(onvpm6%b97vpUm_x|aX^j3bhuBZ3*q1pZGTk!~R|u~lX*gHN4A<RpJ&D*5ANSpjSB*zx*"
        b"$RrC50B{P$)GfmWNaa$G;<j)TgZb+<%$i7loSVs2V|0qG8rpz9~S7y$|6N-oNg>2W-{MUc5FH<@O-TV3v`(qix-+^bBc?!I<"
        b"4FSmk#JDT`+OEn0Fi|kaw7-1r83?#r6x^?^3<X**<D}V3^J$7rNvP&Tw~nOJqn&%KQs@%g3mCa?o4yOq6iP0h@86LuSYY*>j"
        b"kBu8N`ekPp?$q4&lyEmv(+ok>syy(Oq+=Na2VZ<$>(+``)u@&;GGhA;?efV(Z3XZk^|u3jrS)SU~au8JsY_K~=NSd4^EDu)X"
        b"slErUp9WD?%6+!@q3#xu0*C1b)P0wDb&BF!qj${zqb=I9D(zEfu!grGZl+-WIbftVv9Jdf4#5klFbn<)@&D51?m}Sjk3A())"
        b"(J~s*qs~`iqJc?1VYGI62ni@|3<Coef?IUqa=9u8|6e|U`(?&d60~wQ>JCu@x-degAaXHcY$mfxvZT7zZ)_%cjl7ja4K~Xd`"
        b"ugEzGpPt^gAguo*lX>>X5zCf4R+W}zV5;wb2bxi!iU|Jk&s&nY|O)T@@!?vtx!g?Q}pK?Oou#Lp&DVjP9Uxx4YY_xxu`Ivlk"
        b"RmN+nKIq>G0u92b&A!hv_zkO}6jCY+?spx*bABd?%@5*8=u}z|*Zo7cx^<!$EZRYQ!aios7Lw4ns89OWe2Y&KY~jSCl<)6pd"
        b"u0I7D>R-;R)xM<u#TLymogjAVkGdMPDCoH59^uZcq>4kebc_4eThDd;VBAchg7mj2N7OgJ2e)JyCvOLQGlo6BCq)m`QXq<U$"
        b"+(RU+gExTi(rdOC6xcbwhfl#+`Pu&7G>MjXnccrAwq}b%Z&#?4C@^FVur00XUw}l-dDVBo=lHBlZYzhwy{wwA3fY>D)K1|VU"
        b"iP$tR)zc=(nq1WAkLIq(SVafw9Kisx47R9YkiY=)EA-WJwT$lA%14X90CKGMNY@g%jIgFIT{}i<#rf(U+zUn!8C}klssrox$"
        b"!ZRB1KT1K$|GPhjxZ6nElRZ9^lh9%cLeXsV@DXW(@YCds9q~YEFg_FQFd2FNzV}Z(szS<B;cjN+i}<>U&NPEK0={OIO8XRtx"
        b"K<*m!CxADpFR1+(n0;jXMzh)Ul2v8pAG0=EvuB7-~QW8J59Nf?krzUGo8#3-B7QjgYZqI=Gt&d+D~x#|;xj_bkiM?IAp5aS%"
        b">z<uHz%qU<3N7zZ8F4M#AJ-YU^qF5}4PaAZk%;B0NTrk#x>c2Z8qZk2;L-R%+aalXVMM|cnp5XtJ}*hmwU&_(c0k$KkFb!-S"
        b"j>xSKMq8LH8>pX_5jwAAfg;Kt_iulqVTSc76WE2wGN*)Szn`OurmEM?cjKB~QcDglNu1enzLwtM<agxpaB;^0tEFBv#r*+9M"
        b"MJC}<{LEpN7F?wi<kv-$RJ!Dc@Gr61HA<!7<VLl5oR_9Q&gS}JKx6&ZNsKEa#LIcwmjPrnXJ-~;09|mi1dIWQs%8(v83Pal&"
        b"c|et(ver0`(=QIYQGF1@3vZm!WaO1BwbH83F~e*83Poem^m0g0v$PXj1vsbHrh2#^5V{|@i2gpKWljyfY7+RCN4B&qn3TO2c"
        b"p+KGG~C9aW2-)te6Ui2P6|N1K>W2YnFRU&H$n`JkZx;w0?fg7@&0=Zx0VR11yPqy|q90AJcCmBOV5jzQ??{3_v7T0@EGXWPa"
        b";Q0w4b*SO5fjY}S;DSgd(alr!n-cE7pE0NFC+NXlUWsm1Qbp|L=dFfyyfSU`4<5Sqh)knA8VH?Q*0i`{rK7AO{7J1ihktlKw"
        b"(1(3XX?}r7*a!j{Rk<!~k$7Y`rMOmg0V1b6W>0wP{0rG6v0FVBVVLc;-Knii-I`}Olu0)(ioZ2525XZZ;7Ym@_EY9j~4)#_j"
        b"gCd2r-(-N?PnmqpBe`gaZ@&{$eE*&C#OLqK#@Ny&HNpwO6O|hwJLuS)lArQ3WcM3i!X*+e*&<%XTtX$$G(8%Wr{mC)xiI;78"
        b"D~I-$a4h4ykvX5$qw1Ot*4_rNZD-{kQNtPr1jEaoP>2b#$_Dw^4$3{4$`j%<LC+t;+0N3T{lMHUggn=b(#cl#?d9HS9VCtZ#"
        b"N%coVHqz0J<}d7}8Q&VjNj@Lcpq_J;oq~u?<4woJGoYU*SQduCDTUHW{ZgAB#f*4TVzMjYx`EWv2OXj*Q!W4Gg(Wt3ji2^Rg"
        b"Rhj*J>_tdlyy^yKa>am{Z(wB*U>51n^Den=cdW(l51m?p9?xC(LxLH*?>GL3kD^@PYq#)&6J-VX2NB26zxc$gpNykqfpiw!v"
        b"M$O>IM5|qI+FDddHH0vZ@M>r-Xbg(7e{}t~@%S`v<T<FLE@I00AjueO3AsyZkAMfk6NI8<3sPpoUOe#+$!#ieOdc4_qXUL$v"
        b"p%F2JL`^!pgL&q@vGb0^i2J?p4t{e#Qiqr*mhe$LqyV=&=tt`40<`k*4vFV{rH<Tp{U+DTJGzFE{&U`u5Z$9(-bvz@-L@wLo"
        b"Oehz=vi(WM!1BZantMNozEW{?|lBy11KLqG~SUFAXZv#uNv<R{K4d5<=`FtoA{@Xhj*m^7q)c0yrZjJK=W*m+}WhS9)(p2ZC"
        b"#7Sl6~coIkGWkj_j=LSLt^dO)I=z^V51gd?SxYSMJ1E#KYpUe))!YqJ_R1c?tOuZl4$z>85j>eKLCZcJrt%c`K91#^IuBR><"
        b"KZAtt#>go`9$WER}$Yr^Z=M*`vI^Zx}Gttl>X^cfdn=(l~Nu#;>_loB`>>9wQntGn9J6|Cv%uC6ofbR%rD6DHV)i!eBKNYUa"
        b"1-6Ya*O(dM>BZ2fPIZwjHlgj%1A=>NP4~>iN4{z9h>N`>q`H?`mNa(id5qak#c{DAp7Qqm>NH<Y7suV`L+H1>ZC4TCL5L_fq"
        b"AjUfn7cCt2%SG_dODghkk<cWyo{q^Q10YFeL`Fwmz%DKnEoLIwCKKawkzg8LbYNU0|7n?qp-^K1T0TyY9DPaUs4{|!$l=@wi"
        b"Vh`nY+NpC3k)7Ek{i)HwK!4f5~s_gV{lPQ9=?W)q~3KodvMXj9gPYAxTp#*qvjhz5sx&Ct;<Epz&Ifk3@w>>5w{f=q4Q*6Jh"
        b"Es?h}2^Qd)P`2TA4={=_--^T|_CL=)EMi<tUD${QZY;(YGIZJpbc|!(%uS#M2{4&PC{28JGLvA{=$u)2Uxsr2DIb5QVs0G%+"
        b"m2HBa0PVs}qgIv0sIMVa6t_~(^dKU@SIrbi9oq78AI$M<obd0k(Ji^TS+<)g!Tw?N^E&B$z$rx9F4UU_(wL0BPa&|HX-BC3^"
        b"ohaHh%(Ta%X4wjOoTJ(-<8p)<vZehC>MdUvs!C0}`f9Wh`wIC%}N-x>Pb9`o0PmyZ1!&0S*X(GsJQ8_79`JC4@5?Q&PN4?=i"
        b"PB`?iR3cI|`(qjj5j9<wk}t9b6(4O~$4aK9E-6{&V5y8fn~1%vV^xEF-D(_%%Tm&$X5)CW+*yhc4ZeClp*z%o3;`n7hoyAE2"
        b"C2D6y&>^Nm6_wdHY`PejY1bs7#K?x)Fxif6-<lxmKVnuOHIjOSqIKi<d|<(F_O)RlE)cYA{{$Z&=>VvjVRRcaK6Q)sH3an#B"
        b"+6qE(82<l}BYGx33f8*=&#h$#SR2#{USEO=w$QT2a2lG^o*Z(hm~1D{9Kbbh3)5PYR|Zd@GmG0#Gx(zjTsyPoqR3Wg%5;M&C"
        b"(Hnz;~>orOzOJ(x&TaFQwQ<{)g#{!5_Ou)e51L0R$%oGhu4QBMp&V%;cfNh+NghdDSE^68fLEBr9K#0n!gl`^COy@FHa9d-&"
        b"a_sLyinN?2{WNK_miu#;J^=0Ck><HaPiuj}gow%}dNJ-~ITzPjmFhN{_N@%zr;$p3MXu6tUZdk}i@eqh{NFgra!|VbC;$jwf"
        b"&6*LHER>5Eh>O-;<&-4ofKwuOhpB^D7VjV8Ry>AeUpC_2ml|;w66D0~1Uy&m5LeJP(@92LQtH(lIwP)Sjm%Tr9wOaihd;0Xi"
        b"7VKGxbhN9z7am@z;u0kT>IgNcH%C)o_=G)6um~m&4^1_K+G`@am_IZyVnXAtd?#c;u1V}ci4!Vai~_Pg2?My#?L7`sLJa(uC"
        b"3T$QOz}jvYqmTT~1Aa#F8ZXILd(PVPWe8(kg0aM~ND2FS4gYS(%dr><(p#$3~!Dl$CKcJX>azl}?fQ*n+aU@28f^D69V+Wsy"
        b"+!c`1~Y+?#oaV`MSSc6@3{w>7R`Bx8bjvsv>{R-U5%kCTW{m!PSKvbs%H$m*1pHr#PFN&Hl5rrXUbT9w9$`d7l|)dPf4e;{k"
        b"Gr(^kAJ+;h|<9j!_q<ICDDH!S_oxz;41W^2T7-fYCF>hR3500KlS!8m_wvT$8jzZ?!D^x_>PD+O|!jpxOAD)7mq*f^Has)wK"
        b"%v7(w5^*U8m!G(TxY8A*=Bp=VWMxu3yn@uaK7&->xx^N|K9?B7lA??VwFzK~W{$r?vY~s8Eu?-xfYdk@9x{d0lDL$N9~U@N("
        b"0XiylBitqa<}<K$XfPp4#LZLvl^Wsyd-(`kRpT^eX`e_Y{ORxtBGh8H5?;9K2M`4;Kb{s42gG-^i&lTinLo$o^o2ML+hpdAa"
        b"<~Bo=5sK>?0^&h*dVrbGyKncQ{YYMuaEa<qW!8w!5AHSEb0z6XVdG1e>6_**9@_@w;er$C`DM)aWj$I`g4BI^1n+qdWiGtJI"
        b";pKnerE=$`PKEaY#Rc_l2q>tV<Xm&%A}hd7gHc|JK>9G7LbgVFthV054Osrk~K63DO(3)Wb<#bw0`mh3hz<L_16Z-(yG{H`%"
        b"B-KjA>7hd`R@|_E>TjzxdPWMev<#;LbO=b4)pu6rX5#dnW&|P@nUOH`bm*$n%f9nXWLt)I3AG+&~N7xp+QwEV9MUC^f_qXD|"
        b"67473%zUX&V*?&8dUQ7hE5VS2DU!Xs(&Wzc6g2gei^6;ly^1M5erlD`n;?u!=q^Pl^@%fUpQrhciR9qP)&T?m&wfBD=EVdkg"
        b"fsk}J1CS~pZanV6MCCl7xVL{-iRV0u+jyklJ0L0D2d$Cx{1T&spv8vP^5XHM2VU_tPIZ@0E)yBE?$5lEa(=uazS~13MepYOZ"
        b"9>x9+RV%4=7kDnaD+eQY<Ev!Vxo2D4$se6m0Nfk26rH8S^?}1BF<ER~R@b&ri2y8z~aZ2NcOIg5>prGO1wM7b{jNN(|=#Wi}"
        b"cvq87IgibyV2IOo2l&iZPlmh^)1{FHn>fl4>n9Tdsa;>mXhrBVG**8yc2+aBq)t#F4r%^aXm6}0OGMfL}wT?a+B3aOG22Fk}"
        b"z0Y!W;ygkZ5*$b406ap0C2<AF5I}h4PWj&xsWqY`k8V52Dsa*nD^z#9Q7~UB3g7W;-YE;BI?wJCL+{#TG!^O%VM@BR*K<Qq%"
        b"UJkEh9QxtKlID)ReawXR$b!sh;1HBlInOATrfglHh4c0CQ!7;<oN@2+LKGklPY9}XFQGs5kzkN0U6$_wlJ}39R}&buN-Bed6"
        b"7O8%Zf`mT(z#C`Kiw7(5-ImQkWkb^<n<Pp8+pV%2a;|Hg>!#CKIYGl_48w=g4?n_0m=IxKObz6$hZ-GrR^OO1L1``ejsUBDx"
        b")8qynoD}AM58wG>QaC^7v<+pMU*)vVlV3p4^Os6ocVK!1{oqi;L>(0m}Qw{Q0qdegu?-!+L6fKmPjpWCI0hHR(Bs4m+#<mkz"
        b"#Ip`$N*h#XMfKjzPm_48x@{5U^9em>biku;Q`=~3_OFuY^~9jpvVta<74{waTasvn>F$EW%6>EoHeuo0T&p-eS<Jm>30OVG&"
        b"5@z%UXfud*`@!E#31v--jTpGp9GytA9HmY=K(6p<OX)LN<L5NhN;L^Os<$0sw)#R&LF)PVKw}2YY^zOW!Es%y485Ic?e_AYF"
        b"+~^sUle%mpkY>Sc{`c^rY7eQ+FOwwRKjW1M=Wk}*jPNdUrZ$V9L$n<hn1>2?kF`}Awc56>&<KEaOVzmzrrXFRNyPa)D`-`H)"
        b"8iRqStp_-iCfcSf60O(5NULw6L(UPGOv`kgzzmTnnX0Gvl3K68ZHmgKovZ=9o=r7jz;dsbgDF~dk8I?NxD-cjxFj{Jc7}~L^"
        b"K!5%h+y<Hfe(?`D?g<E|i-s^Xs6?+`aS4pbIgO<rQ9=?y1zNQcuVIY{iohdsu=)eohY3U{gouT3YXagf_H=czK)=hyD$^ErK"
        b"}2ps9JTK^@&RnZyL~EM%!yc}2$|7QGLY_8($x8Znj^q=;CX>LsrjoA~Gy5PL#;SSx{?+I*>nk3|som<J^9_s!kwrNll)+@UO"
        b"Wj_(!Jk^;nmv*dQ8Q?Zk48qruy(0MF#=X&-mhqp^k50hHKo0E$i;qu}>8jBm{nWjx4mu#Wtv9*m;ZSm;vBM7_etUX*toSxkL"
        b"mDa*iSM)9JVYTwq0Gw#^`^RlXic#qgf#@O}DGG=M0~vgGpX~O?@*qMvf;`gRDZ+hpKox>_J)Z^yYnhvQp1UQeHYU~xa*_RVw"
        b"+VVRtA3v=A9@kP@YWB}fxa_BFqeFY71>?$#G6K)|Eyd%{i=FoLiXDi27SY}sK?Maf0y8tkrshv|0>PU<jBhDQn=rERe1}}9R"
        b"5{FyG*(?hbwaa{-Ve2?e%%m3DQ?P;`;pkwfggBz!&RN2_AK=7Wl>>eS0Zgxec3Og!(yue-WE<@o!(mSDfY~A44Mk?!H@mOJ+"
        b"K4M5OfH(fe0ifCroZcHeKDzAqkOHfvq(i_vspP9uHQQt4iWq6;J1SSe1lPFKoc<ap-OzDweEl(;e2x83{4IyH7w`FPV?N7K+"
        b"iMu@}DOy^mE(Cf4|wGo#zo&TbrUVbK`JxY3|0%;3B_j1Sxrad772N~l?%x^&;A_v~Uw|fW(w|*SSdNr|JI>6h{uO5vmw(dbn"
        b"tI(*&HOUs;NVpgND)Bk(!j$uPoaJhbil)=gD0Ou#%h0bD6!+Iwj@bMRjh+c9>*Zx(!g8m?q*8+vh}GX=j1?y)R#kgB1-!J<?"
        b"qNkK*Xtk0>DQgH+g0Y1ijiqR4bY5g*bf|3416qvXraZin5Z#JzR><jd1Lif253bUmu}MtT1ibaEFdOVY$7fZ2Sk!ncpA<2iO"
        b"Y!nZqbX5$CC+Ro%lWB9tyjo-heI^NuB7>m{x^H!mI2nO8kVc{8o(9DF$<`^us|X*)d7W<Cse0N{pJ7V7db5&8uh-nZ+v4b{t"
        b"fyU`cYX=xayfP>5b4Urvwsbf%=w-O7Z$bxbFv&5y3es7kMuW`=a?LIq{PSNCpvYwIG&D`W2ng$U>MtMqhT77b(38?nctfUyJ"
        b"t&&TfPlI7NSj4^0t^wpfaY{iNoiY{)?K{86cxNbqCLd(ha!55vn3UE~1q^aBwT9meTy2`DrRCZ@ik5KtNIVXW3SDS+o9>p_d"
        b"g^2{#z%q|!?=B*rEYq|=<Tw?apX9`<^Z#a?lPXqerjQ~utkSSk?>V_~hhUA!GI;QFE=E1HaK7nqq5;gTp^hD|?|BSiHu}R7-"
        b"DWKkL^8EGvU3K9By^}}4<E)s2C|(l2tS(~*Epb9Mx5c91bX@>2dJlLxf3?0A<6@>lAv_*>^MDBVLCHJ;`EYCy2Hutj|tI*Vb"
        b"tPc3N1B{b~0&}PpaObi|M2HV&4SSsmo~jR6y&>(YW9m-5jq?!@8fg!8*0yx@;3Yr^{no^MNPUI3A%Anc?SnR9HnL4mv_Yite"
        b"RgV)Dha^dnD;C2D(IRpE^4LC+9z*hzKND516F^T<d~ho?I#W4UG5vzPN0ufpx!6o@F?>N)Ksb6|((d~`Ps8g;^tG_8A6+$7R"
        b"GN-UR>{@27v4x3DX^-nq7I_|7=)Q|wGF)d&&@?AB$=nCV2qL<&?*>^S7D6DIip9=aFi$8cX76OKjffG9-=TBj&VX`BlduGf@"
        b"OlnvbX^+&q@vD{Vl>Dwv=0Ey3LjqgY4C~_cIg{H-yS7((8HbUE_qKwB397@Fr+qdj2CbxaG8#IP+?cgbN`v};J>RulZeR4E>"
        b"i^8|=ESD{y;7K9+@LpqAj@8z>4vD|n$99>o?cGpuO<xdX-i%$J%f&Q4<s}3fY5ae$*~rEnM9-!(|Bx*9l%WMMXR3pp+1Iim#"
        b"ZMbMv!%;GukE7=R)npt)MJ4Dx@8W{Kh<|MxN+;%o}%e1fWt8c=KK`1fW>jy6Ik(NKkQ5Ua;TnlX-9^!ND~NXOKprvi!XeZ#J"
        b"`&TYyQ4FQu!ez5v-NKO%~)hS&Mj(Qb*Ju6lPR;&4g^O28gCtE(8VLCNx(8?tOgih5A-NBZ8I)r;kH3(XO4lbXuG_psDM6c_3"
        b"s(<%|$IS7!=DAh{@MhNQVbTY1`P$BBIO@0s}jCr2IiA-JMI(=9c+Y~C?iHCJ4_3*5<F^+z?*1SAhse+KbS<g8oa^?O-%lNR8"
        b"PzpZIP%9<^P1+po+z75_`Oo*Oxc*UpvFu>4ME0Xa+v@yw6>|Rm54!GF!n7aMQ+AVQG?ZDdiHU#jR2?339p3zFjwWUMakV7#r"
        b"1tjmt{qI%UA@?&#lR<0VKSudcpRA}2;+Q;E9o5=V@8=1gEP1wK7glN-j*BS_(`;qF`a|5qEn~@H;@d?UesOb>!sDpyPbqjf+"
        b"?A%lo6eZnHnL|f=PBv{@Ik=*yKbGJXH2)n3c6bq<o$j3RU+x#k?jkOZ)|q7no%L3x4(r%#O`uq4;Rp1lzd=W*4>bJ(|eDEO`"
        b"uu7ah#fs+#sZ1&5g#JHtmISO|s+h7v`!-TGdoL%WxAf!az*%p_%TP}?Mn$d}eI*O>Jt%XN<(sKrFpiKY+ZG1S_)FC<CNKN_#"
        b"XtjO6w{hwpDkrt>aFiAI8rhsXdi&?3|JRi(rfH55AM6W2r8QxxMsGXKkoPk<-EX>h~zk^$u`Vuke)|R6!i`N8rS2Z(BM&Q1Y"
        b">}Pb%y0~qEkYfgJi~c9^+O|%~=D?*AwdOH}C$$^+6XoD`*n}$yr*?4L8JJa>Y4T|?w|u$Q23RpBD#Y8cX;b~mhsr3Zy!xpiV"
        b"VF?b(O#M@G)g1goDZh0r8`9*`>?5Hj@WGTayXhRQX#%tePi15h7BqC>>fx$zM+(Lh$B7dl8$ht*Jv|SQ1_q*AsDeEhDzm%4@"
        b"vTRg22`0cgbxmM_y2CDP3d14A4wtPZ!*49IP^+NmhzaVgswQP@2ol^Lhsv<;2Q*7_=>F-)1-A>qw?-sPE{-nnafwToe~yNR<"
        b"Y`c|7JswbJ>S>P0GUsCx*8)UJPVpj`qp%`ciL45_%1-Dw0;^~-WzXGkRvv&P}>ZJuGeNNt;@xYQn`j%u-qi&T1{lPf7hs?3+"
        b"vV>}6-_@LI&2M{HTB@)T#p6_)u)AhC7b`La55abvUXK2n0t{`MT0?i_Ubj^vu2Yz2NwEn5D9!zig5>r%5IHvm<*<+Y)So%>P"
        b"1*XN@NU4KqnYwsx?P8kAb@6r6b%dHzxtJz|<C8QT(~>dSgE)@qWPZhE-$g4!sTb2^Ozw;Z!!%=RMtZ|^q4)SU-!uKHrYkq-L"
        b"Jh_-Ow-^(3yu$KaZDrj_k3gMX_J852{BAF;t5lI2d0M&qY8O^5&V*ZlRMhS#WnVAjBZSnDrb6V!xADXA=RGJJMJy8cyX_*x6"
        b"oM^_l1J2eQ__Z1fhCyUmjD*a4!c=Unv*&=(`lRz;NGgqbazz=E?bt)v=^Oam(3ouUi=Dmcad@UwJ&Zr{n((_p}I)E1|(OLt`"
        b"AT2h&vdwRA9@WcraY^Z9UKdSafmGu^@ye)3{GqOqBOBORO19EfCYc`7NAG9(W=vSOdM&d<+eC1ixw7}1oxg1uxP1R)WIPbL$"
        b"IT03`|b_5*udH|p`K3pXLz(R=|VgNAR=k$`-Z=W527EOx|08P3MpaUR=Cw6tTzcuNmd|yB4rHP7qYw8`=Eq-4wtu1#u-PgZ="
        b"w%3zT_3Bi6JwsYzjs(-x61fXPUvAg&;#bs6Y#T?jT93|WUO%lQwO#bfWa`tKgzfbopY8SJgw}n1lFc`xkdD_En}yQ@{gXQ9e"
        b"|8IsAemfE%Qzs3j~!JQ5OA`P{&(4;w~F4s$@~#9f7<C7t7mvuaM=0cVkigm?Al2aJXib;mdF+Ce{A<Ft}`pn{*uXuf09qCNV"
        b"H_ciA#k}!h6~<JI~~iZ_^nFC3z<lxuk59V!Q#NqWq`;ag{zT1}ItO7Q>{leI}a$Xg$9upClGyN}VT$ccbRodf`U2z+loh1_q"
        b"p7CI%ggDlLjiCdTeYX&ra{afCS{Vr&=htmcT<+&oqUgWpm<lP{(XTHP@)%Fmo|q{EFPy*x6#%ie}DDNt^-6T8nO94yki+uQR"
        b"Q2)L~m$IaJmRlvo{7MDvevhCHXV#zGVnT4}K26<U5ws6&K<gEMtR+NmkOaC$4m?LB9k5eIzaMY!;i4O+_2o;6^ALoH_Fge-{"
        b"x=mXGBVLtANU6~D9;5UIV{~ay_Q;+g#3I;X;!nys@zK2r0)!B0V5W5qj1)#uV>HF_W%lZ7VY$vY>?Ts|7m>q~P#Sr^%?+-Xz"
        b"Gl6T5=LUWVd87wFnVNq6|a+<x`r5;(yjCdA?>snQgmeQ%Q-0tj20#WC$)iG&3y^#PZ?i&W-@Wo*|7!FAuJRlbbltFG&(;wHQ"
        b"^pr;H>CHVqfzd)&{bf-DFkX*m7rVZ#6>S>uXmx@0;m8XTP3{%qQwB#yR_-#G=OtDato+wPL`F&Th(LxVqBm#l*}dcK5+fPsN"
        b"(oMr4~>jfL)s4!gRW&QPY--NQ~DojEx({B`DQGFG*p!;`<s-Xm;mP4>y#>kCXihzp;zDi?ch*RFPaD#u0XW9n`qlJfS)MF+X"
        b"XaqTaucNxb$Uu-Z6x32YI1NrVY2-q0te=o*0Y@}+fxDPfc#7O&Mqsz+nz^e<g#t<6sT=lbCh}cu-cJ^vByzZ4=I5*>-ovdIv"
        b"x@G$qgY=x8`k21n&Q7Rs%zJjqEL=|8*+q}qpIac)NUG6=l%0JNxpK>dv!jI4yqv)Fp5rq6*&Cxc^F8}us&zelPe(8k>W%JJD"
        b"w`g<3whJu=V!<FE%)rA>O6CkbE!`+HD}KZif!KaD(BnAVKRN&KkEj;_5`Brb0;HU$%Z>~m|#zzHvo{Mul9%#vXmpDvScnP+S"
        b"*~(&yT+fH4^kA(hFdMxf|lbapF_UG-``u66?*;C<R=JgxB?oyxZ5!mpG?&RIcZoomRbi&pDFiRGxDV=1TQ@&T3Kj_M9_Qaxk"
        b"BBj_#F4eon#%wLa&(f90H1$auor&q=S{%J-bQ9?g}NpR;*-)Xz!1?;ZS}Peti-PD-O9UTo(iOdk5j&dE@(?!{krPV$zc-?8("
        b"VnM6LQ+0QvK)0`%DP9Kqf&PgTdEajf_`77sS(27qSv2zX!kUZyP=;nCN34!Z9r<IA;{xJ=?1wC;x7?0U6-&z%QiTR{DC*k3f"
        b"BIBF{PjGWCzex5bb6CUL?kA90uI?vwG)s(?be^G8@V=vOTW#PXA6#xKm1pc!n55~M1aPhj<!*&A?Llp`y#OIcj73{4pa8Xul"
        b"syhQQsw=x6eh^TDMy~7N@C!nAzCUtd2?;0e2uo&L0{vzRWR065QjFiwtip7QSUmA=O1D^^7}tT@kGX5*ijb5Ojnt0jeMbj^u"
        b"_f3+GF;~qB6q%Z1)2bg<*?6nysYIC}#N<)hxwkRx*yy2V6-!%K!*N7;FCH+x^>TChRimXjz(xLD~z!;2|dJ14xxN?+~;&MS*"
        b"SB=_=?uB<r`FdjAIXu!$aC2WEwNGMv0wjmdX(HcOUFuWZxXW!FdGuvnF{Ztz(RLh8M>Q=RreK=gFTx`|1d3@RsPhiHg#Rdbo"
        b"DBDij~r4cX1h+`W`E#a}-90G<cGW>LUAZoDlVA`^g9(c}Q^g%H#E}CwNO%`VqKw)Z1I1FC-b;=Am4}*x3cMBRP(7_#s51hat"
        b"wEl1cO$C09|BMr8TCWc$bT)FNKjs87K<$)wpTFk+Lg0J|ykicc5BZM3q7m52U@w6s=~9%`LeYUvjfUbL(~m8`*<u!Mw`5cI+"
        b"D9X;#pOvn`jt1*GCz$ZNMxM0t-^s6v|qa&Nrb-Am~DN!_D{=<Vs4`sml#V>ecQw<uJ@fK<d{@4$<46~OVD*nfudI)iKzuNbq"
        b"OuSm#Pg}U#NuMVt}?y`)??ICNX$uI7<4`BQNL>@3apcE@?KC>&lDPZ5zhn686L7I{uVPIAHY=55^_Ti64K?B~~=Izi~<WnM;"
        b"n}aHIgKtivQyYTH$uF^Lqhu67M3SujZ?*3J9DtlWn=7!1}fb8H;ne3)Y~8yeb;=iXzM$&H+;Jj_9|mmwl9TZ}nK?lIQZU3yF"
        b"2EoPPOlTIlX2^Jv=W85xtjLHBZ46=EcgLY;rUwsUYF$Z<<nZVM%%rR}^*cpcka|l+cX-n;TkS3o2>t#mf!1x2tGe1&<E}!r>"
        b";15*&^kgagK@g$WKh`HG*A|0g;EycTnEzOx6o$c!^=JI?A8LZlPqBxh&=Kn8X2u|cyS-z^futnE;O5l}BxlDdD{oR`Z5_pco"
        b"fWnb46^ajX`Ekg(xWi#bWU&VcLr&R84oSSco>6pJQ3WLei(%EJ(f+BaT#P1XI!zh#2JK|k4&C8UFo4GlXFg9+-?lQ?9jnPs&"
        b"W~GEh6+ZdichgNSak0q3B$C1Yf+)0K;s(8rG@1E_;|im=Am4&-nrvXAk@S{$ut)FnQj~*n<fJe=a^~?Cm4O$9v`7{~$g3Wsc"
        b"qRVGg-0qh99Vi0(RVC-I7*$i^JHWM}*!1EHxsJ<?->%X*{-X-Ni*^!?5p^s_JzGC$ITogy|$^HD7nbX2~VFLQ{O$seS3nPby"
        b"<Mhq%F%t4QwILlKW&KyiuV{wyDc!D{Ie~cXyB!W3`q-@mBWe#d{c3mf6**2o1d)Pc994iwYT;wrwNUn}tkP@WF4jev9Sd@PM"
        b"a%r}xfufb5q}bb7+P*u#N>t;Lfo3IJKP_$c@|QUFfH0>`>)#iIZ4C$q1P0DFcWcYXmmd&Jg9HdEst8zn)S~)jUQigd&hrD5V"
        b"xWwCY%vcmV{>+^>0Ae<X@lI3z+_5u3||B$`||R-kOPx<yj--j)9vc)8A`36{dV&>h`3bV4$;jkcHe&zgbCT+tT@nzC=&85%c"
        b"qDF^JWd*>}Q!r4g=c?VyWx3J0x!?9c+;Bn0KX);o&vfB}}t^=aCN*mW9YxAi)-gg+)|8z6=uRs_tGsbdk{GR+r%FQjZWLA$W"
        b"kILN2FMYBs$8F&bqvjb;-t+}2qiAA#!qWBL5}`P&QCv1dyF!1TRc?kM@N!d@+Zs9Q#*czJUEUTCr~z?x0H4uLA=*(1pPCjwQ"
        b"xgzEA6)ZhNx@B!!{bMEWbfyRuua^z_zmg?&lrtK}vEPDv|jf#chX+`Url)({F68~*lSAtiSE(X(0&q>lG$t(*-e1u@8I52xB"
        b"8$Ow!TYW{VR5gn!ne9U-8v*#`bDQPYQ+K>QTTj4*@$BWavN5YQdwyBB<bh|~zz*H29PLgv)U})qDT7J#c^>2N`Cazb?0sfdH"
        b"+qs+?EOL5H>NMOTas}!XFiECqcw9+qe1FNS~KPUdT4kBF<tl1XwB5D*?*;VXPrj6v}T5>Pr`Rvw-tsNv}Qb)PxdleuP!6Bjz"
        b"eo4TaPx`h=v+7>WtR1OGgYew%OCnsn16Vn|93g(i){!%b|5*M0mfnW{*}ijxt&=7B8IE(zS^u%%C+J`pTvCg~w<ugUa{eKx<"
        b"1C>`QA}TGp}ip5Nuz&(NY=3R*8yt(Vq};y%}!kb+a&bYf^jn%&kT@rHFo&#MjfyqvB!e7=0e{_tGOkuCK~HD(8}=j*g}d-yf"
        b"{yJk`D(PB#v106|@^yB9<*^vf>5lr*;WmYOOCNO#0sSFd$_!{==Z3_<Z#2Hz0VxlI{#)(1jcFG6)u>u$@eDYNGb|P_}+_1Ml"
        b"U$%vg#1(66_wA(cy#0Z<FDo0!r{!dXZ`<?R*^{;0owFxA3}1%9+lOv%^TIKE`}5`EZJ6ZQ(|NlNzkO0yx0cpnYa4DyuD_Pzt"
        b"8(5h%bz)i>AXD?i0k+5Y|r%GR^I;hW!{dxUSrt&un}>V#XE1uP1L^}*UjJhs_jY_dp$$=V<QH&>corIeSKrL{~q`C_sjlz8H"
        b"Q1^V`ZV8<ud2+w)levy;JBO?|sQ`c#z+0Jx~nsqZMT2C~k@OV=S-x{`=*4f2EY>zQ57WQO^5qx9v!`1<_yo5=}nN&sxuRiO="
        b"HK@u0uK&E+}&{j$HGB>{Ea_mgXKV~_XKy@xhG4Vv-Z*X|GJ)0RG>NSW8Od(|gD#p@XXc6jgY%kla?>$;pz7&F>Ec>Q83laVJ"
        b"jqZ#MVS&toIuU}`Vq`jVGc9aVF>ql(W^Vi=m$Lq;W-D^)^tNL6PUcYVpV>=Z)=e<_C^M-!v2O_g*05Dg)tp|Wwydl>CxL*zc"
        b"7#CO`0LH49{N47IZtpFPk|8fH+4}<n%qiTL|0W$m`=LL^euPXuz8nDL;wf?mz(mKv0O2Ic2j@*}?ojVHux9VKwWZ^}zoq7Jd"
        b"3%3l$8mlTaKG&DX9G&B&-<Ahkk0$%dC4l7>DCNI*D<ZN<BbEk)ALe*g-G5C;{cFdit(!-Up@fH3w=Yt*_vbkup^tUfK%0bUi"
        b"^}z_#lBd%3lbG9nEqfkZXO4g+IO=5YUrxMG&KZVrw-JNXOfXn9x1vy#i&_4;-*|D_t2(vu`O65iFMT2EqCAfgl$B1q2Jj^+M"
        b"2nugcK?=f#r7`{N$eIeeg!K_DrV+@drH=zr<?xrq162ZH6!z=goauo?vH(_jGdwK8{zVO{hO98?P6t|+iUSM%b)4Z(*G?w11"
        b"sI$j?fFiUs$3jsUd`(1HSurBs3AEUGKlxuoRjZGT~kw^zy8`t%<;+l|o<>R{+?2&0u-4pJFKoH-H!p6HB{q1cpqHOuWfGs|2"
        b"wT06yLyoe^bzh8W+d>h)f7f5Uh=kPpV)p&8TqB)EjQg%P(=T2t)2*l2AwrQeP3-r)-o|oY`+V14E1{OWq1j$ba+kiTdR&T1|"
        b"6`KDB|+%b-f|rCKbb;#UcVVB64Od3gX6-s^;n=JIfDzB%gO?^1I^n{fo9l-ys-~7SS~D?X?Mu?$Ln8<2|xRvMLPEalPDML=>"
        b"Wr+r1AuZD*HDtFwKTa_5;lGQwN6iv~R$4P%)pD)sMG-@T7xc<II!GMe7eZ`+Nfwxs`1mP*_alLm2_(?WYDx#T0Na#6X$8+N-"
        b"X8>lx2o{G?c<e#f`G?(K=MVNsP(D1|5-OALE-oLQQh**op0@b@=|uYL=cQc?(uZO{8On$D;yk6EYRzx}Pbb5QD>8QJec0w*i"
        b"_?%$*7)D==X*MSHtUuAm1q|q}JpG-#vr04m|DQMB7hcxDWdXUzu?r<PyOoq=swIKgz7wZ3X5XQckuQS}lX4blAI-Vn4*>=wI"
        b"TJs7uD-qXSa5Qop8f1&FC;0I=ObUzn;y)0De(4gsgqzI=<=U0<2WR<#2>A>n(Pa){_(LS%zs1o9+cfG;+p~|TM7`YhfdrCj?"
        b"d~d%SH1d`gg-?e;=lFVD{aJ#M|^oD)9Ss{lbLnr&9>D0OeQ?<Lmr<o62HHA|Mp@Q5=P>E+DssP)YA@qUR;@jbi#P&eXn}fI{"
        b"gifnZE54D(t-kes{Yk9i0~FBl&&Y$~*&w{^E7a3&}nMn*K<!8AG)WNo7~=olZC048M9DN%S}GLrHqEvAxgsj*NBQH(AGY_pk"
        b"elUUJnQ2Kt~|`$*>e_`Y1&(wffuQekb`DK~Ixo?W_=PVy1?Z>j=3nh<Yi@xcGd<zWcH@<kIsLT5np1U>Iw<TdJ<4su`h@)X8"
        b"jyzle#x0qu2=sR~+d1M(SUi~p2Oq6*YaQ>4g+Y}CVq1Kq~h^^mNI=k)uXKloSXZl9>+2z4%HJKy*1eV@ldy)FOmW64MX|~Gv"
        b"Lpa$tvV5QxaAG}3jkG_6lUzi0dN%8IN2H%Qpl_hPtU3H0pG<+VnH_&exxr}88oO*aC7S#6UfQNfQmgJ7d_RVbNTHm)-GQ=iu"
        b")Rnl{!?t&E}XV~(+r}&fRlPoCikp>bI>2&PH?!RNTz4ce}I#wROYIOTlof>EKFH}AN-k^N}S!7`wKXi*-|U&&BPRRk(@D{Hm"
        b"V`J|N9f1EH7Zq#<6}M*j~)r|KLv|yFH?se*-70B3cxe+jLlB5pm6Ww;s5jeuI-Pkbd~{4YU_AwNHFfb0!H?{u0i~xP%<lv#i"
        b"o!Ic5);Yr9Tk*WXWYG7^{A@EIxgz$Q~tqByK~cMNx5z8~Xnz+{elk2oAJ*0nn0|C4RFqSdSY0w(p}jX8f|<Q~XgS)%I`n}v~"
        b"*URLxsV6qr~<mi;K)x{;6L;-WH!E})E3z&32*L5eozQM*U>GsK<)kg~UzXg=OrHG?)fkpCOPfZRT$E=SlzX7^P`OIg|^@Z(4"
        b"m(@3Y#9WK9|5AQ-+hF5Me@$I6<)R;q+W48&e#L0FQONBqWPF3|#Y)I``N^O~k#5evgcDgEJE4G+c-2@d21yUr8Q^>U0w-Ex-"
        b"${ROpuK1V{KRLo4*&kQ@{^(OJ0H1J$<}mVy<=*XS(B~j-{7R5`|8bi*j^0e|EA!#4*>Z~KntnMc@&ZjN<Rw?0d(8gmfr|ZIX"
        b"jC6j(hXK_L{ApzHf8K8B`ESyZ;8Ituhnpy^ap3*jCo_DOI9PFt=Zb%wi-9-{bZDr%89gA|IDNFxk(4e}+jaPpD2l5WiVQ|0U"
        b"i4l>IYckUpGM%Wl&+S;oyBURY&(_m3;}zX|uKq{>tIgggHs-0kr+euSI;Gqz+MKcPQYOj7joiqRHE(Dv^*x9!@jf;M=hH2lO"
        b"XvL-ubepLeIL(YD(qwlc22x@&^F@`S>9}n?2fG$>{`Pf4M&5YP-r!q<Y4-<d;FE(GNpNJl};{-jhz3}2bG0OT;YS#W1(1ys$"
        b"M`*FqB#-M0&;=aJuYUwojsxp%0;6xRz1VB;ZlqXErbjIP3e3dFpmM-WlYJrkfVoKr?({2|OkugXsRy!Gp^fVkn;y3POWjY-?"
        b"93xDFe%mYJ~0E6h;f9vegLynRKyJ!zQHDcZ;wy@)M>5p>u&)q^!N8LQqTr0=naX0e79Z2zX3|(^2XiYVS7=g`-xFzxtxOSzW"
        b"|gOZo?Dp1}L+?e7>9k%HUlegZUGn)%r%yfT(xaUW^a=FjCl~K@0KU!r2)NlH$TkQIy?c{SKjJLP$OV;YT<dd!lzg>EjF93zq"
        b"nXPv*ya{m@^*$wH!3E}RU4NoQ>egC&@jI)8(6F&2BCEb|*|FFF)IIF$B(*2n#&_hc;?H7af`B*rHD5fXGFrJ}3xCqSExySdv"
        b"g-e7xGEQ@!HGRBTAS$`{<%rlOn8~~-+IG26^WrWF^{Wn0nmzbX>_y;!Gfa!+S4NMyt)c4<lDJ-;n+!C{(V~HzZGIS^BUqw?}"
        b"3{F38$phJoD&=q3B!j#En(Qq8EKzUemFBix@qo!5NN<h(2~7G!n67mag5}MKW>?||e`Y2o`7qAE0@RvOc0GU+ZSs991}L$p-"
        b"pX%)HX9szt92gOUW{V-#3<9Or*EPCD?oX0^fg%MoT`s`B&cmainUBX0ZLuP8dr5bu(6ZwLxM^l(I=Yz_8!%Rky+0@Vuaz|`A"
        b"DWl)W-{}e}Z$^znoF+Z=k)*Df`4HgCo`+e+%bGdDauwDHKuFd^waQYh(S&p`)_J;)HeHVS6zt?i+_%D`ffQD%ooJoKDVyT2+"
        b"kS{%2M_DPZa@ezfYxwlNB*f)vY3ZJcttP3>>6zAA&zKQPR&$nFb7eg>SiJMI`7-~*TRNG9g#t{XO&z#G&7{-!#at(ts<w?R3"
        b"nIIbrz^Z>>N)OUlF>3-4*v;GF-LeKVfVQjsZV|RQa_XnsZ0|4@A$z&`RTOI3xax;FqJ*!!dJzANj_KC^Cbj{L#g;EBluMcx5"
        b"naffB&>`&%(dph9@SiNOzM|Ww%IjJ?+T%BV6lU$7r_?OJxlzK}Ckq!U*ZXfWLGa5;@HKA^KMMr%5&n#Um5h#vz72_u<uN~=h"
        b"SJ+)aiRY>je(6WIYXu1A$>JsgCA(8@^1Nvx*x%&x54dW1DnMz_2;&`9{?4rQ(*t=&111+8!nT#Prhba(a8Wju(Euveac|g`8"
        b"FSN`7_{@*pzYsr;hGKtP1;KVnUPQd&-EaXEEA;9;2EqIDf-8iQ;k#Qr{qbareLBTO7uMhu^>+^eVi8O+{GFe|Q;}ZTR(7vjh"
        b"!Ti8Fi=EpW21ZRcAtHr^5!ECPypqJXn4>MVa{XSyTSBas=dT*~}YzL?^=zUOaz!Pp^MUDpA8E@MK^WW2#jQ^jY>h56=iPWly"
        b"aOqtRz;I>u!Pvr=G65F?e|0GBDfxmXfinhr0GQlh5aU-4&$gf2|%qQY0bg#dqx9N`}y82v5))JTFG+KvHIoa-Mb3AAM%_LtG"
        b"|9UTnL5V;;dDnNqUJ`EY8ynL~k?ZeRPEc@MC~1{V$Kc7*d?QS7pp@pTVW9tj^PL8Z-1~30uQK%QOcHyC^hIpx8*&$$9?P%ln"
        b"l0t^QH7Q5?Bh>WAtrYAwHPn~zSxK<E(Rwi-`VT)4%%zXTV_yfNhiUnUl~CBJ$){Hz{rk}<2<syqK+dl=1$YbH2;QLG3NBi6+"
        b"f}_5zCE0`7wwNu&+i~<%200;yI&`{zu4r-q+e(lzDI8%wUkuoMJ(mLC(|`cLjcgoVhkBr{9=DzEomCnKQ*3q_09<--pDIBxI"
        b"oNue@xz<~OFOq=Wuc1=7zryp;JzQI{s&-fbQ(>6l_?u!oMB=8faX;d?jhY^PTwL;rhqh-^H$;Ok(2PNAen2FRM=*#vN=a!fk"
        b"rwg=tKH<GrDVWfg_b<1kclXIBYsFOYWiCT#|3jgOH!pM}85?Kd>5q8c$RXG||5>d<7(t}Bgf?1HW50p~M`BZAXgZ5%@S^aeA"
        b"iY=5|e+(z3!6_d&8A<0Ywm-r-(Bf?zI42t~e26M=(v9Eu?I3$Vlf~KUdt4+_DH}!ee*z_2C!+5IC<l`ve`H*Pk}jw9KuPOa_"
        b"1<NmoGjtE*t~$fq<i`YR}TB{k11{op?f(n)@ilK$20y&JH4ls%pr=uhYi2OTG)&h8izd}_+qB!|2~la-A|tVt;*<6p^mEgM;"
        b"gggXExhEZI|HzwbM(T_pcg@hC!d?gK)xIow2m#zY8Z*(!<NCe-ch|RjGO&*FL8hu|MOx-l2V2U48!0wp0V{{<~mh<XyQ&0#>"
        b"vb@DFWB_CSe2$M{8eogq-Y+xW^HC4X>vzSE^YV1ChkY^8s5TmdFqjOf8%#`No?xZbD6*ydq6mgfjJ&&DNEU;DE?VQW$A)93d"
        b"Aofrp8^pjUukvY=eR+&}16H%Sb5IX)#CsQKBN&oHNG9{z(-#jx;KcRayW?k1$%uYrs&Q|^wShg6X9Xa$&)$sK3vjEGE;o^h*"
        b"e*|{fj>1!F_5t08(hX4Q)@%DO6OXowJo%CX12r$Iw#EUK+wCJqe*%?t1@sy{J67tm?kGon?%5wmz3c3Z1B{(<?;ra&P??fR)"
        b"^qy?_`yIIc8G*u*1ra|`lDGGf+~5MW4fh{2CH0VW{-d^fh*sa8nHuFRw#*$7#_}WGrEWRIGYb0>X)uW)cRIi_)zI~jJ;CtAD"
        b"Q!8ZC<&zVRgbYG}5-S?G5{S`qDz3ZJ74+Rl+O<mG+|TbogNk%u{^?lTL$CSBI}bWpXy#IVc*6k#JPwE>b5)O&_3N{dQXc{iw"
        b"`MPO*ji{iC2Kq|Bh96-%%v-^=A}!Rj{cVETq+>iew+&WaERlNa^&;d3!Kj6loTLwZ1;8FjzX8M{u|rEI4WlShDlH@_ZkR-U#"
        b"L;)17+#o%X}?d<Kq|9mv~D^(#m{lH5OF$-YFg_w;^z9GyY9vt5fV4H)OCFw(q4PxR%vV?s;XJSbp@v#|0Pwfbl(4KXtGPt5f"
        b"TSyBE^!y(!9;DJ}6b}+G^I51E2Q3Uzqp$sFgLo8$2ww31<0Bc)<x_O*k*v*(;oA1d>BBisMS~Tz_gm2Z;}b;(xp3<|vD%3He"
        b"4f}TG&%0qd6HQ0blm>*NM?P|qkkUBaIKg;!y}oHId76{ogUhl&;H{B^|<UgP98`D>fM~e3ktEglh%#Z;l2NkMOwPE@5|<Sw7"
        b"iR0huED__w8cQA9Ne+e|p{+82tMXdawsC&2!*R4fHthMaw)1iQgXAZG5nc7Kl1F`xnn~neM@;#>m0s*lzpV!x*`>y$FVfQOe"
        b"zXc#l0yHa(M<Pnp@iHC#gRylx8jlcqC$9&tZe?88QbxSx_JxM@Bef>qz9$wE5fdqeUZw^f#YDlRf~TiIpK4DuDXRitELQNL3"
        b")hgJ03JdyR~3s~z@!1V?w1%2~z0u5?bF8Nlh>QPAxG##iZ@R&Vhx>Z=^_CUSZ|C0NG8qMj8L=9@2oRE%;smz)3MKuPssf(C`"
        b"vTWcYlX*_-{5zm8bi<?cMa0d#9vrpk6=VGL^!-&G{$xj=Z>_gyvsRMPfuSGXANP`Dd0ixbGL=Lw>1imZ8P-iqdvYOm?S>6c#"
        b"#c=1y4%mgURcZZ6Xs%2l=I}3QQ7r8IZ?glO{n%{D}PL<lKuU0FP;9ae$b!I*l2G9w*}*j!StCJwt0eiqx(L4vVd==+bH$+xE"
        b"JFO_9xsdMRxA9XEXoUg@HYrz0=W<&$Dr$8Q*<w^V{Q?L0uo$-k)8p68=29G5L9w^K2&b$1HoEO^;5tal>b%^?lq6SD?Scy(j"
        b"^Qf_yegS6h-b;#m|9*}jOQb>DtYmO%RSdQ1K=N<VubxUl)jr&!v<7{^4Z(!FwTznAEdY4T1jri1QSsBRD2WD@p$n2a+7;;Ct"
        b"V`}vFIJ9B@7tm141d06ytnwM>pv@8U@YF(e|?f0+FaPe<A%a*&0hp{Ch!caV{Sx_gRyypAQ^<;^t{s9>=)$Ox0c$lta%@1Uq"
        b"CdzudwLgCUBKmlOEB+`N-p4^d`!RfGls$@(2qJVndkpT6u^MvC-=MPUfP*i3P1^G)X-+Jw<Ad7P-=_eYft#NXV@lj8u}&P(f"
        b"n<t@P2r0f0(Z0g`|n?Di_9Nv!I0YJ$q^nV4Lc$y$-|^|r7?QF-Hp%BUo1rbWPYaYPTz%S&te+T6^M+SW4Gc-=Dq*?1)|>sA~"
        b"FjnD5zMOV>vGsu{?+g9sYWL{37f>KhH;NPd!AWJ9W8H&yyHb)hQ=GH3@G&f8m?=cfp}&<#hCvmB})N;6BTyKxd{fM&Z@-^J|"
        b">?bC~i_eF+_looJtb7)!FNNWABEdGw8&UU<>(0U-lxVaV*m4~bb)<6$mF&9uAD@bdv5ymp941=BdFCmdb+IpicP%1W~G?tR`"
        b"3pWpk`si3B%a``+-=C0D6x7;cl-^Z|i3%rf*P0imvuWv5L?*Hj@8mBBDR%i>5CZof=qo3i2St=2A5j7Z@z>%34QaIV&Cw2g("
        b"^-D|pKF%JVIYEZyW6BvrHW{!TslopXM`f-%BZALSn~2VSjC)l1o{JUm(`OcQR0{ZPopk&CsOO9?xeP}<a$4HZy6@-IY2`fYR"
        b"ldFZ|H^4~4{f>DIqjszJf{BJX^Bh>Z_PfZwW5mozTD|QPJ0jOV{AeuabDXB=390+uT<1zB<KIF^Rhsz`@kMMFWy`8si=NlR+"
        b"7pB@X(H*mtl}e7T@|Gs9VF8s@In)Ot$uU+nlxGEN=SG*4-}ud|a6Cg*s;oTDBqqMyY0g9|smQNzT)kOfaYyPoJ|gh5H0;-aq"
        b"nmHnBw2vpt>dLG_HAvZsng>v=XpdHWn0p3P{c=4E6&`~4%f-Li;Fk7w^BhnTsbZ*z<yQIPc1w{RtbE&dCnQ18w>x&Zr={{QF"
        b"vLH)cGsuym2XAj6f*5^M>W)r_pR``Yd#AlvX8+M^RDo@zPsP;rC%Z+7rbl=dc6Tklr^+z<y+dAe%7-a^7?K@!g?a?nmaidK3"
        b"mW*@N<1K|g!JW@rp1&<yM5f=h`xdTvo|oC42fu7b`Zec>sn}Sv<}Z2wG(JA9_fPhcDPNd%VCjY_?~@sEaRy9SkU*YWslnLqp"
        b"T@_h_5R7;AtfXyZ?Dr$dY}7Z#Qd=x3P}zIjKnG4KaG!1>-`gNVCyE8AyWP)#uLwlx#Q_XAyPdT^ZnEK__W?X+0*Sb?1p**0B"
        b";xOCDoXU`POt@UXhyZ0@?lhkNDyL&v)oQE={*YD`O+h0<2$d(RyDv@tcaoV0(@$x486oD~;XL%Zet>P1?2iMp}6M?Qe`p7d!"
        b"j#MPrTX@~^gd+2_OM>~aGh2LTb;(dqTPioLb%yz1?5Hj&-NP~KP3&Wyc(D#G5M{V6N_O%&((NOOCW?a+<z_50uKO)|vC^QJ`"
        b"?{B+CPMkD<Pi+scCzmKiiKV~HDf2?nx_x=3;{(sXlSVR"
    )

    return run_small_degree_lp()


# ============================================================================
# Stage 4: Global Gaussian covariance + ordered base closures for
#          (2, 9.9), (3, 8.3), (2, 8.3), (3, 9.7), and (2, 9.7)
# ============================================================================
def stage_gaussian_covariance_closures():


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


    @lru_cache(None)
    def angular_rows(a,b):
        """(right endpoint of s-bin, lower n*L throughout bin, in log units)."""
        n = a*b
        anchor = F(9,10) if a == 2 else F(4,5)
        croot = F(1) if a == 2 else F(1817,2000)
        check(a == 2 or F(4,3)*croot**3 <= 1, "frame coefficient")
        c = (F(logs(factorial(2*n-1)//factorial(n-1))[0], n)
             - LOG_UNIT*sum(F(1,k) for k in range(1,n)) - 2*logs(1+anchor)[1])
        delta_first = 45 if a == 2 else 35
        check(factorial(a)*F(delta_first,64)**a <= 1, "cell scaling enclosure")
        deltas = [F(j,64) for j in range(delta_first,65)]
        out = []
        for j in range((b-1)*ROW_MESH):
            ell = croot*(1+F(j,ROW_MESH))
            def at(d):
                return (logs(d+ell)[0] + d*d/ell*logs(1+ell/d)[0]
                        - 2*LOG_UNIT*(d-anchor)/(1+anchor))
            low = n*(c + min(at(d) for d in deltas) - F(16*LOG_UNIT,8*64**2))
            out.append((F(j+1,ROW_MESH),low.numerator//low.denominator))
        return out


    def orbit_sizes(b):
        return (8,7,6,4) if b == 8 else (9,8,7,3)


    def convex_cap(s, power):
        k = s.numerator//s.denominator
        return k + (s-k)**power


    @lru_cache(None)
    def base_envelope(a,b,z):
        """Affine upper bounds on the mean of the four log denominators."""
        alphas = [F(k-1,b-1) for k in orbit_sizes(b)]
        data = []
        for s, lower in angular_rows(a,b):
            factors = [alpha*(z+s)+(1-alpha)*max(1,z) for alpha in alphas]
            data.append((logs(prod(factors))[1], lower))
        # Each pair (r,c) represents 100 log K <= r log R + c.
        return [(r,max(100*v-r*l for v,l in data)) for r in range(0,81,2)]


    def large_check(a,b,start):
        low = logs(start)[0]
        env = base_envelope(a,b,F(1))
        expected_slope = {(2,9): 34, (3,8): 26, (2,8): 40}[a, b]
        env_map = dict(env)
        check(env_map[expected_slope] <= (100 - expected_slope) * low,
              "large half-line {} {} {} slope {}/100".format(a, b, start, expected_slope))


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


    def four_tile(t, closed):
        W = [[F(1) if i==j else t if abs(i-j)==1 or (closed and abs(i-j)==3)
              else F(0) for j in range(4)] for i in range(4)]
        best = F(0)
        for i in (0,1):
            rest = [j for j in range(4) if j!=i]
            S = [[W[j][k]+F(10,11)*W[j][i]*W[i][k] for k in rest] for j in rest]
            a,b,c = (S[j][j] for j in range(3))
            u,v,w = S[0][1], S[0][2], S[1][2]
            squares = (a*w*w,b*v*v,c*u*u)
            best = max(best,a*b*c+sum(squares)+2*u*v*w)
        return best


    TILE_MESH = 256


    @lru_cache(None)
    def tile_table(a):
        out = {k:[] for k in range(2,10)}
        for i in range(TILE_MESH+1):
            t = F(i,TILE_MESH)
            x = t*t
            pair = 1+a*x
            path = max(pair,1+2*a*x*x)
            triangle = 1+a*x+2*a*x*x
            four = closed_four = F(1)
            if a==2:
                z = F(6,5)*x
                path = max(path,(1+z)**2+z*z)
                triangle = max(triangle,(1+z)**2+(t+z)**2)
                four,closed_four = four_tile(t,False),four_tile(t,True)
            path_values = [F(1)]
            for j in range(1,10):
                path_values.append(max([path_values[-1]]+
                                       [path_values[j-k]*v for k,v in
                                        ((2,pair),(3,path),(4,four)) if j>=k]))
                if j>=2:
                    term = triangle if j==3 else closed_four if j==4 else 1
                    out[j].append(max(term,path_values[j]))
        check(all(values==sorted(values) for values in out.values()), "monotone tile tables")
        return out


    def cap_type(a,t,U):
        lengths = sorted(set(t))
        tab = tile_table(a)
        def cutoff(j,budget):
            if budget < 1:
                return F(0)
            k = bisect_right(tab[j],budget)
            return F(min(k,TILE_MESH),TILE_MESH)
        if len(lengths)==1:
            j = t[0]
            budget = up_power(U,F(1,len(t)))
            return cutoff(j,budget)**sum(t)
        check(len(lengths)==2 and t[0]==2 and len(t)==2,"mixed cycle families")
        j = t[1]
        best = F(0)
        for i in range(TILE_MESH):
            if tab[2][i] > U:
                break
            best = max(best,F(i+1,TILE_MESH)**2*cutoff(j,U/tab[2][i])**j)
        return best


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


    def matching_ratio(a,U):
        best = F(0)
        for j in range(5):
            if (1+a)**j > U:
                continue
            for h in range(5-j):
                t = min(F(1),(up_power(U/(1+a)**j,F(1,h))-1)/a) if h else F(0)
                total = j+h*t
                if total:
                    val = comb(j,2)+j*h*t+comb(h,2)*t*t
                    best = max(best,val/total)
        return best


    @lru_cache(None)
    def interval_bound(a,b,U):
        _, profile = action(b)
        caps = {t:cap_type(a,t,U) for t in profile}
        for t in caps:
            rank = sum(j//2 for j in t)
            exponent = F(sum(t),2) if t[0]==t[-1] else F(rank)
            caps[t] = min(caps[t],up_power((up_power(U,F(1,rank))-1)/a,exponent))
        limits = {t:profile[t]*caps[t] for t in profile}
        hi = logs(U)[1]
        if b==8:
            k = matching_ratio(a,U)
            limits[2,2] = min(limits[2,2],4*k*mean_energy(a,b,U,hi),
                                7*k*(U-1)/(a+a*a*k))
        best = sum(limits.values())
        p = F(1,a)
        exponent = 1-F(8,b)*p
        for z in (F(1,2),F(3,4),F(1)):
            rhs = exp_up(F(min(r*hi+c for r,c in base_envelope(a,b,z)),100))-z**4
            check(rhs>=0,"identity charge")
            charges = {t:1/(up_power(1/z,F(4*(b-sum(t)),b))*
                            up_power(caps[t],exponent)) for t in profile}
            mass = F(0)
            for t in sorted(profile,key=charges.get):
                take = min(limits[t],rhs/charges[t])
                mass += take
                rhs -= take*charges[t]
            best = min(best,mass)
        return best


    def cover(a,b,start):
        _,profile = action(b)
        t0 = F(1,32)
        near = F(0)
        for t,n in profile.items():
            rank = sum(j//2 for j in t)
            near += n*(t0/(a*rank))**rank
        check(near<=t0,"initial interval")
        large_check(a,b,F(start))
        def visit(left,right,depth):
            if interval_bound(a,b,right)<=left-1:
                return 1
            check(depth<18,"uncovered interval {} {} [{}, {}]".format(a,b,left,right))
            middle = (left+right)/2
            return visit(left,middle,depth+1)+visit(middle,right,depth+1)
        return visit(1+t0,F(start),0)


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


    def opposed_blocks(a,b,window):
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
        check(window[0]<ratio<window[1] and total<=per,"in-window complex PSD test")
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


    def close_agl23():
        pts = [(x, y) for x in range(3) for y in range(3)]
        idx = {p: i for i, p in enumerate(pts)}
        gs = []
        for a00, a01, a10, a11 in product(range(3), repeat=4):
            if (a00*a11 - a01*a10) % 3 == 0:
                continue
            for tx, ty in pts:
                gs.append(tuple(idx[((a00*x + a01*y + tx) % 3, (a10*x + a11*y + ty) % 3)] for x, y in pts))
        check(len(set(gs)) == len(gs) == 432, 'AGL(2,3) order')
        stab = gs
        for bpt, expected_orb in ((0, 9), (1, 8), (3, 6)):
            check(len({g[bpt] for g in stab}) == expected_orb, 'AGL(2,3) base orbit')
            stab = [g for g in stab if g[bpt] == bpt]
        check(len(stab) == 1 and len({(g[0], g[1]) for g in gs}) == 72, 'AGL(2,3) double transitivity')
        profile = Counter(cycle_type(g) for g in gs)
        check(profile.pop(()) == 1, 'AGL(2,3) identity')

        def env(a, z):
            alphas = [F(k - 1, 8) for k in (9, 8, 6)]
            data = []
            for s, lower in angular_rows(a, 9):
                factors = [alpha*(z + s) + (1 - alpha)*max(1, z) for alpha in alphas]
                data.append((logs(prod(factors))[1], lower))
            return [(r, max(100*v - r*l for v, l in data)) for r in range(0, 81, 2)]

        def k_up(a, z, U):
            hi = logs(U)[1]
            best = min((r*hi + c + 99)//100 for r, c in env(a, z))
            return exp_up(best)

        leaf_counts = {}
        for a, R0 in ((3, 11), (2, 9)):
            low0 = logs(R0)[0]
            check(any(c <= (100 - r)*low0 for r, c in env(a, F(1))), f'AGL(2,3) half-line a={a}')
            t0 = F(1, 2)
            check(sum(cnt * (t0 / (a * sum(j//2 for j in typ)))**sum(j//2 for j in typ)
                      for typ, cnt in profile.items()) <= t0, f'AGL(2,3) near-one a={a}')
            eta = F(2, 3*a)
            todo = [(1 + t0, F(R0), 0)]
            leaves = 0
            while todo:
                L, U, depth = todo.pop()
                caps = {}
                for typ, cnt in profile.items():
                    m = sum(typ)
                    r = sum(j//2 for j in typ)
                    x = max(F(0), (up_power(U, F(1, r)) - 1)/a)
                    e_m = F(m, 2) if len(set(typ)) == 1 else F(r)
                    N = min(F(1), up_power(x, e_m))
                    if len(set(typ)) == 1 or (len(typ) == 2 and typ[0] == 2):
                        N = min(N, cap_type(a, typ, U))
                    caps[typ] = (cnt, N)
                best_sum = sum(cnt*N for cnt, N in caps.values())
                for z in (F(1, 2), F(3, 4), F(1)):
                    rhs = k_up(a, z, U) - z**3
                    if rhs <= 0:
                        best_sum = F(0)
                        break
                    items = []
                    for typ, (cnt, N) in caps.items():
                        m = sum(typ)
                        k_val = up_power(N, 1 - eta) * up_power(1/z, F(9 - m, 3))
                        items.append((k_val, cnt*N))
                    items.sort(reverse=True)
                    rem, tot = rhs, F(0)
                    for k_val, cap_v in items:
                        if rem <= 0:
                            break
                        take = min(cap_v, rem*k_val)
                        tot += take
                        rem -= take/k_val
                    best_sum = min(best_sum, tot)
                if best_sum <= L - 1:
                    leaves += 1
                else:
                    check(depth < 12, f'AGL(2,3) interval stalled a={a} [{L},{U}]')
                    mid = (L + U)/2
                    todo.extend([(mid, U, depth + 1), (L, mid, depth + 1)])
            leaf_counts[a] = leaves
        return leaf_counts


    def run_gaussian_covariance():
        closed = set()
        summary = []
        expected_leaves = {(2, 9): 8, (3, 8): 12, (2, 8): 88}
        n_psd = 0
        for a, b, high, lo, hi in (
                (2, 9, 40, F(40), F(1957, 16)),
                (3, 8, 32, F(6850277, 2097152), F(1908143, 32768)),
                (2, 8, 24, F(1433, 256), F(74663, 512))):
            leaves = cover(a, b, high)
            check(leaves == expected_leaves[a, b], f'Stage 4 leaf count {(a, b)}')
            ratio = opposed_blocks(a, b, (lo, hi))
            n_psd += 1
            for noise in (1, 3):
                private_noise(a, b, noise)
                n_psd += 1
            dense_phases(a, b)
            n_psd += 1
            gid = 3 if b == 8 else 9
            closed.add((b, gid, a))
            summary.append(f'({a},{b}.{gid}):{leaves}L/R={ratio}')
        agl23_leaves = close_agl23()
        check(agl23_leaves[3] == 3 and agl23_leaves[2] == 3, 'AGL(2,3) leaf counts')
        closed.add((9, 7, 3))
        closed.add((9, 7, 2))
        summary.append(f'(3,9.7):{agl23_leaves[3]}L')
        summary.append(f'(2,9.7):{agl23_leaves[2]}L')
        print(f'[Stage 4] Gaussian covariance + ordered base: 5/5 closed on [1,inf) '
              f'({", ".join(summary)}; {n_psd} PSD instances)')
        return closed, n_psd
    return run_gaussian_covariance()


# ============================================================================
# Stage 5: Global Gaussian covariance + concave hull + sharp 5-transitivity
#          closure for M_12 at a=3 and a=2
# ============================================================================
def stage_mathieu12_closure():


    def check(condition, message):
        if not condition:
            raise RuntimeError(message)


    N = 12
    ORDER = 95040
    UNIT = 1 << 28
    LOG = 1 << 40
    MESH = 64
    SIGMA = 256
    TILE = 256
    TILE_UNIT = 1 << 18
    CENTER = F(17, 20)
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


    def ceiling(n, d):
        return -((-n) // d)


    def upper(x, scale=UNIT):
        x = F(x)
        return F(ceiling(x.numerator*scale, x.denominator), scale)


    def lower(x, scale=UNIT):
        x = F(x)
        return F(x.numerator*scale // x.denominator, scale)


    def root_floor(n, d):
        check(n >= 0 and d >= 1, "root domain")
        if n < 2 or d == 1:
            return n
        if d == 2:
            return isqrt(n)
        x = 1 << ceiling(n.bit_length(), d)
        while True:
            y = ((d-1)*x + n//x**(d-1))//d
            if y >= x:
                check(x**d <= n < (x+1)**d, "integer root")
                return x
            x = y


    @lru_cache(maxsize=8192)
    def power(x, exponent):
        x, exponent = F(x), F(exponent)
        check(x >= 0 and exponent >= 0, "upper power domain")
        p, q = exponent.numerator, exponent.denominator
        if p == 0:
            return F(1)
        num, den = x.numerator**p * UNIT**q, x.denominator**p
        h = root_floor(num//den, q)
        return F(h + (h**q*den < num), UNIT)


    def log_kernel(n, d):
        """Interval in units of 1/LOG for log(n/d), where 1 <= n/d <= 2."""
        check(d <= n <= 2*d, "reduced logarithm")
        a, b = LOG*(n-d), n+d
        low, high = a//b, ceiling(a, b)
        low2, high2 = low*low//LOG, ceiling(high*high, LOG)
        x, y, lo, hi = low, high, 0, 0
        for j in range(1, 28, 2):
            lo += 2*x//j
            hi += ceiling(2*y, j)
            x, y = x*low2//LOG, ceiling(y*high2, LOG)
        return lo, hi+1


    LOG_TWO = log_kernel(2, 1)


    def logs(x):
        x = F(x)
        check(x > 0, "positive logarithm")
        n, d = x.numerator, x.denominator
        k = n.bit_length() - d.bit_length()
        if k >= 0:
            d <<= k
        else:
            n <<= -k
        if n < d:
            n *= 2
            k -= 1
        lo, hi = log_kernel(n, d)
        a, b = LOG_TWO if k >= 0 else reversed(LOG_TWO)
        return lo+k*a, hi+k*b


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


    @lru_cache(None)
    def star(a, k):
        if k == 2:
            return F(1+a)
        eu, half = F(27183, 10000), F(164873, 100000)
        if a == 2:
            c = F(k, k+1)
            check((1-c*c)*(1+c*c)**k >= 1 and
                  (2*k+1)**(2*k+1) >= 2**k*(k+1)**(2*k+2), "two-plane tilt")
            g = factorial(2*k+1)/eu**(2*k)
        else:
            g = factorial(3*k)*F(3, 4)**k/half**(9*k)
        return max(F(1+a*(k-1)), lower(g))


    def row_ratios(a, U):
        previous = F(1)
        vals = []
        for j in range(1, N):
            v = min(previous, U/star(a, j+1), (U-1)/(a*j))
            check(v > 0, "positive prefix envelope")
            vals.append(v/previous)
            previous = v
        return vals


    @lru_cache(None)
    def cycle_constants(a):
        """Lower bounds for a rotated cycle at each scalar power."""
        bounds = [[] for j in range(N+1)]
        tuned = []
        for k in map(F, ("5/4","3/2","2","5/2","3","4","6","8","12","20")):
            theta = 2*a/(k*(k+2))
            if theta <= 1:
                tuned.append((a*(1-theta), theta*k, theta*k*k))
        for i in range(TILE):
            w = F(i, TILE)
            x = w*w
            pair = 1+a*x
            path = max(pair, 1+2*a*x*x, star(a, 3)*x*x)
            triangle = max(path, 1+a*x+2*a*x*x)
            for W, B, V in tuned:
                path = max(path, 1+(W+B)*x, 1+2*B*x+V*x*x)
                triangle = max(triangle, 1+(W+2*B)*x+V*x*x)
            tiles = ((2, int(pair*TILE_UNIT)), (3, int(path*TILE_UNIT)))
            dp = [TILE_UNIT]
            for j in range(1, N+1):
                value = max([dp[-1]] + [dp[j-s]*c//TILE_UNIT for s,c in tiles if s<=j])
                dp.append(value)
                if j == 3:
                    value = max(value, int(triangle*TILE_UNIT))
                bounds[j].append(value**8)
        out = {}
        for j in range(2, N+1):
            for p in range(1, 25):
                factor = TILE**(j*p)
                val = min(factor*b//h**(j*p) for h,b in enumerate(bounds[j], 1))
                out[j,p] = F(root_floor(val, 8), TILE_UNIT)
        return out


    @lru_cache(None)
    def type_constants(a, typ):
        data = cycle_constants(a)
        return tuple(prod(data[j,p] for j in typ) for p in range(1,25))


    def individual(a, typ, U):
        m, r = sum(typ), sum(j//2 for j in typ)
        e = F(m, 2) if typ[0] == typ[-1] else F(r)
        bound = power(min(1, (power(U, F(1,r))-1)/a), e)
        for p,c in enumerate(type_constants(a,typ), 1):
            if c > U and (U/c)**8 < bound**p:
                bound = min(bound, power(U/c, F(8,p)))
        return bound


    @lru_cache(None)
    def angular_table(a):
        m = a*N
        radial = F(logs(factorial(2*m-1)//factorial(m-1))[0], m*LOG)
        C = radial - sum(F(1, j) for j in range(1,m))
        constant = (C*LOG - 2*logs(1+CENTER)[1]).__floor__()
        lam = F(1) if a == 2 else F(9,10)
        start = root_floor(SIGMA**a//factorial(a), a)
        bands = []
        for h in range(start, SIGMA):
            s, v = F(h, SIGMA), F(h+1, SIGMA)
            cost = (2*LOG*(v-CENTER)/(1+CENTER)).__ceil__()
            bands.append((s, logs(v)[1], cost, h*h))
        table = []
        for i in range((N-1)*MESH + 1):
            Z = lam*(1+F(i,MESH))
            terms = []
            for s, logv, cost, h2 in bands:
                ell = logs(s+Z)[0]
                terms.append(constant-cost+ell+h2*Z.denominator*(ell-logv)//(SIGMA**2*Z.numerator))
            # The true minimum is increasing in the row mass.
            table.append(max(table[-1], min(terms)) if table else min(terms))
        return table


    @lru_cache(None)
    def concentrated(a, p, i):
        # Fixed right endpoint t=i/MESH of the angular row-mass bin.
        j,r = divmod(i,MESH)
        return j + power(F(r,MESH), a*p)


    def mean_cap(a, p, H, Hrow, logU):
        """Upper concave hull of rational row bounds, with integer coordinates."""
        check(p >= F(1,a), "moment exponent")
        table = angular_table(a)
        end = min((N-1)*MESH, (MESH*Hrow).__ceil__())
        hull = []
        for i in range(end):
            x = table[i]
            y = (UNIT*min(H, concentrated(a,p,i+1))).__ceil__()
            if hull and x == hull[-1][0]:
                y = max(y,hull.pop()[1])
            while len(hull) >= 2:
                x0,y0 = hull[-2]
                x1,y1 = hull[-1]
                if (y1-y0)*(x-x1) > (y-y1)*(x1-x0):
                    break
                hull.pop()
            hull.append((x,y))
        xbar = F(logU, a*N)
        check(hull and xbar >= hull[0][0], "angular row-hull domain")
        for (x0,y0),(x1,y1) in zip(hull,hull[1:]):
            if xbar <= x1:
                return upper((y0+(xbar-x0)*(y1-y0)/(x1-x0))/UNIT)
        return F(hull[-1][1],UNIT)


    def fill(bounds, costs):
        # K is the reciprocal of a lower price. Unit total budget is available.
        left, total = F(1), F(0)
        for typ in sorted(bounds, key=costs.__getitem__, reverse=True):
            K = costs[typ]
            amount = min(bounds[typ], left*K)
            total += amount
            left -= amount/K
            if not left:
                break
        return total


    def interval_upper(a, U):
        ratios = row_ratios(a, U)
        logU = logs(U)[1]
        @lru_cache(None)
        def H(p):
            return sum(power(y,p) for y in ratios)
        @lru_cache(None)
        def D(p):
            return mean_cap(a, p, H(p), H(F(1,a)), logU)
        caps = {t: individual(a,t,U) for t in CENSUS}
        bounds = {t:n*caps[t] for t,n in CENSUS.items()}
        invol = (2,)*4
        for p in (F(1,2),F(1),F(3,2),F(2)):
            pairs = (8*D(p)**2 + 2*D(2*p))/990
            bounds[invol] = min(bounds[invol], CENSUS[invol]*pairs*power(caps[invol], 1-p/2))
        for typ in ((4,4),(5,5)):
            m, r = sum(typ), typ[0]-1
            for p in (F(1,2),F(1),F(m,2*r)):
                e = m/(2*p)-r
                h = H(p)
                x = min(F(1), power(caps[typ], 2*p/m), h*e/(e+r-1))
                factor = power(x,e)*(h-x)**(r-1)
                value = N*D(p)*CENSUS[typ]*factor/prod(range(N-r,N+1))
                bounds[typ] = min(bounds[typ],value)
        best = sum(bounds.values())
        log_ratio = F(logU, logs(1+a)[0])
        for p in (F(1,2),F(3,4),F(1),F(6,5)):
            mean = D(p)
            for z in (F(2,5),F(3,5),F(4,5),F(1)):
                def denominator(aligned):
                    return prod(((11-j)*(z+mean)+j*aligned)/11 for j in range(5))
                I = z**5/denominator(z)
                costs = {}
                for typ, cap in caps.items():
                    s = sum(typ)
                    beta = min(F(j//2,j) for j in typ)
                    moved = power(min(F(1),log_ratio/(s*beta)), min(F(1),p))
                    aligned = ((N-s)*z + s*moved)/N
                    K = denominator(aligned)*power(1/z, F(5*(N-s),N))
                    K *= power(cap, 1-F(5,6)*p)*(1-I)
                    costs[typ] = upper(K)
                best = min(best, fill(bounds,costs))
        return best


    def cover(a):
        # Near one use the rotated maximum matching without angular estimates.
        t = F(1,8)
        ranks = [(sum(j//2 for j in typ), n) for typ,n in CENSUS.items()]
        check(sum(n*(t/(a*r))**r for r,n in ranks) <= t, "near-one certificate")
        count = 0
        def segment(L,U,depth):
            nonlocal count
            B = interval_upper(a,U)
            if B <= L-1:
                count += 1
                return
            check(depth < 16, f"uncovered interval at a={a}, [{L},{U}]")
            mid = (L+U)/2
            segment(L,mid,depth+1)
            segment(mid,U,depth+1)
        while 1+t < ORDER:
            u = min(2*t, F(ORDER-1))
            segment(1+t,1+u,0)
            t = u
        return count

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
        tests, inside = 0, 0
        L,U = (F(49,4),F(25637,32)) if a==2 else (F(1689,64),F(3490605,8192))
        for noise in (0,1,2):
            for phases in ((0,0,0,0),(0,1,0,1),(1,1,1,1)):
                pieces = [pair_block(a,phase,noise) for phase in phases]
                R = prod(r for r,x in pieces)
                total = 1+prod(x for r,x in pieces)
                check(total <= R, "four disjoint phase-sensitive Gram blocks")
                if noise == 0 and not any(phases):
                    expected = (81, 2) if a == 2 else (256, F(82,81))
                    check((R,total) == expected, "interior cancellation example")
                inside += L < R < U
                tests += 1
        check(inside >= 3, "PSD witnesses inside the former open interval")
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
        return tests+1, inside


    def run_mathieu12():
        check(9*LOG <= 4*29*3**29, 'logarithm tail reserve')
        eu = F(27183, 10000)
        check(sum(F(1, factorial(j)) for j in range(10)) + F(11, 10*factorial(10)) < eu
              and F(164873, 100000)**2 > eu, 'exponential enclosures')
        check(F(9, 10)**3 <= F(3, 4), 'three-factor frame rounding')
        group_check()
        counts = {}
        total_psd = 0
        for a in (3, 2):
            c = cover(a)
            tests, inside = psd_checks(a)
            counts[a] = (c, tests, inside)
            total_psd += tests
        check(counts[3][0] == 37 and counts[2][0] == 62, 'M_12 leaf counts')
        print(f'[Stage 5] Mathieu M_12 global closure: (3,12.2)={counts[3][0]} leaves, '
              f'(2,12.2)={counts[2][0]} leaves; {total_psd} exact PSD instances ({counts[3][2]}+{counts[2][2]} in-window)')
        return {(12, 2, 3), (12, 2, 2)}, total_psd
    return run_mathieu12()


# ============================================================================
# Stage 6: Companion block-permanent & subdirect-kernel exact integer checks
# ============================================================================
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
        pass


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
        pass


    def scalar_checks():
        theta = Fraction(3, 4)
        check(theta*4 == 3 and (3*(1-theta) + 4*theta)/3 == Fraction(5, 4)
              and 4*theta/3 == 1, "three-block coefficients")
        # The squared-variable AM-GM identity has degree <= 3 in each variable.
        # Four distinct values per variable certify the polynomial identity.
        for x, y, z in product(range(4), repeat=3):
            check((x+y+z)*(x*y+y*z+z*x)-9*x*y*z ==
                  x*(y-z)**2+y*(z-x)**2+z*(x-y)**2, "three-variable identity")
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
        pass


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
        pass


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
        rng = Random(1966)
        fs = [{(x, y): rng.randrange(1, 8) for x, y in product(g, repeat=2)} for _ in range(3)]
        value = sum(fs[0][x,y]*fs[1][y,z]*fs[2][z,x] for x,y,z in product(g, repeat=3))
        check(value**2 <= prod(sum(v*v for v in f.values()) for f in fs), "overlapping projections")
        pass


    def run_companion_checks():
        absolute_counterexamples()
        scalar_checks()
        occupancy_checks()
        power_checks()
        kernel_examples()
        n_pairs = stress_pairs()
        n_larger = stress_larger_blocks()
        n_total = n_pairs + n_larger
        check(n_pairs == 63 and n_larger == 36 and n_total == 99, "Stage 6 PSD instance count")
        print(f'[Stage 6] Companion block-permanent & subdirect-kernel suite: certified ({n_total} reciprocal PSD instances)')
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
    ok, small_map, containers, profiles, psd1 = stage_census_and_uniform_six(alg_hists, alg_profiles, alg_bsgs)
    ok_s2, psd2 = stage_higher_arity_and_deg16_24(profiles)
    ok_s3, open_s3, psd3 = stage_small_degree_lp()
    ok_s4, psd4 = stage_gaussian_covariance_closures()
    ok_s5, psd5 = stage_mathieu12_closure()
    psd6 = stage_companion_checks()
    psd_total = psd1 + psd2 + psd3 + psd4 + psd5 + psd6
    top_check(psd_total == 541, f"total PSD test instances {psd_total} != 541")

    # Confirm Stages 4 and 5 close every single residual window left by Stage 3
    top_check(set(open_s3) <= (ok_s4 | ok_s5), "residual Stage 3 windows not fully closed")

    # Combine all certified triples and propagate subgroup monotonicity in the same action
    all_ok = set(ok) | ok_s2 | ok_s3 | ok_s4 | ok_s5
    for b, parent, children in containers:
        for a in range(2, 7):
            if (b, parent, a) in all_ok:
                all_ok.update((b, child, a) for child in children)

    # Global zero-exception audit across all 188 non-giant actions in b=5..32 and all a=2..6
    top_check(len(small_map) == 188, "small catalogue size")
    for a in range(2, 7):
        missing = sorted(k for k in small_map if (*k, a) not in all_ok)
        top_check(not missing, f"uncertified actions remain at a={a}: {missing}")

    print(f"[Global Ledger] 188/188 non-giant primitive actions in b=5..32 CLOSED at every a in {{2,3,4,5,6}} "
          f"(and a>=6 uniformly); 2496/2496 in b=33..450 pass T_3<=1; b>=451 tail certified; "
          f"{psd_total} PSD test instances; 0 exceptions remain")
    print("PASS")


if __name__ == "__main__":
    main()
