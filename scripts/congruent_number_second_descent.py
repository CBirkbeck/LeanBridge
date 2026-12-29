"""Write the Lean file of rank 0 by a second descent for one congruent number curve
E_m : y^2 = x^3 - m^2 x with m = q or m = 2 q, q a prime with q = 1 (mod 8), or the file that
completes the integers below 100.

For such m the 2-descent of scripts/congruent_number_descent.py leaves the four classes (1, 1),
(1, q), (q, 1) and (q, q), and refuses m; the script checks this. The second descent of
LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.SecondDescent excludes the
last three when three conditions on squares modulo q hold, with q = x^2 + 2 y^2:
  m = q:   2 (1 + v) for v^2 = -1, 2 (1 + s) for s^2 = 2 and y (1 + v) for v^2 = -1
           are not squares (WeierstrassCurve.finrank_congruentNumberCurve_eq_zero_of_prime);
  m = 2 q: y (s + r) for s^2 = 2 and r^2 = -2, 2 + s for s^2 = 2 and y (r + t) for r^2 = -2 and
           t^2 = -4 are not squares
           (WeierstrassCurve.finrank_congruentNumberCurve_two_mul_eq_zero_of_prime).
The script checks the three conditions in Python, exactly as the Lean statements quantify over
ZMod q (0 is a square), and refuses m unless all three hold. The file then uses the forms of
LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.SecondDescentEuler, which
take one square root of each kind, the least, and the non-squares by Euler's criterion,
a^((q - 1) / 2) = -1 modulo q
(WeierstrassCurve.finrank_congruentNumberCurve_eq_zero_of_pow_div_two_eq_neg_one and
WeierstrassCurve.finrank_congruentNumberCurve_two_mul_eq_zero_of_pow_div_two_eq_neg_one). It
proves the roots and the powers by `decide +kernel`, that E_m(Q) has rank 0, and that m t^2 is not
a congruent number for t = 1 and for each t >= 2 with m t^2 < 100. Each file can be checked on its
own with `lake env lean FILE`.

The conditions hold for m = 17, 73, 82, 89 and 97, the squarefree parts of 17, 68, 73, 82, 89 and
97, the six integers below 100 that neither the LMFDB lists as congruent numbers (knowl
ec.congruent_number) nor the 2-descent proves not congruent. The summary file imports the files
of these five m and the two files of the integers below 100, and proves that an integer below 100
is a congruent number if and only if the LMFDB lists it. Of the 101 primes q = 1 (mod 8) below
3000, the conditions hold for 53 values m = q and 52 values m = 2 q.

Files are created, never overwritten.

Usage:
  python3 scripts/congruent_number_second_descent.py --n 17              (prints the file of E_17)
  python3 scripts/congruent_number_second_descent.py --n 17 --out DIR    (writes
                                DIR/CongruentNumberSecondDescent17.lean)
  python3 scripts/congruent_number_second_descent.py --conditions 17 82  (prints the data checked)
  python3 scripts/congruent_number_second_descent.py --summary [--out DIR]
                                (writes DIR/CongruentNumberSecondDescentBelowHundred.lean, or
                                prints it)
"""
import argparse
import itertools
import math
import os
import sys

MODULE = "LeanBridge.LMFDB.EllipticCurves.CongruentNumberSecondDescent"
GENERAL = "LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.SecondDescentEuler"
LISTED = "LeanBridge.LMFDB.EllipticCurves.CongruentNumberBelowHundred"
DESCENT = "LeanBridge.LMFDB.EllipticCurves.CongruentNumberDescentBelowHundred"
BELOW = 100
# The congruent integers below 100, as the knowl ec.congruent_number lists them.
CONGRUENT = [5, 6, 7, 13, 14, 15, 20, 21, 22, 23, 24, 28, 29, 30, 31, 34, 37, 38, 39, 41, 45, 46,
             47, 52, 53, 54, 55, 56, 60, 61, 62, 63, 65, 69, 70, 71, 77, 78, 79, 80, 84, 85, 86, 87,
             88, 92, 93, 94, 95, 96]


def primes_of(n):
    n, ps, p = abs(n), [], 2
    while p * p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        ps.append(n)
    return ps


def is_prime(n):
    return n > 1 and primes_of(n) == [n]


def squarefree_part(n):
    m = 1
    for p in primes_of(n):
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        if v % 2:
            m *= p
    return m


# The first descent, as in scripts/congruent_number_descent.py (WeierstrassCurve.
# IsTrivialCongruentDescent): the pairs of divisors of m that meet the real place, the condition at
# 2 and the condition at each odd prime p | m.

def signed_divisors(n):
    ps = primes_of(n)
    ds = [math.prod(c) for r in range(len(ps) + 1) for c in itertools.combinations(ps, r)]
    return sorted(ds + [-d for d in ds], key=lambda d: (abs(d), d))


def is_square_mod(a, p):
    """IsSquare (a : ZMod p) for an odd prime p (0 is a square)."""
    a %= p
    return a == 0 or pow(a, (p - 1) // 2, p) == 1


def at_two(n, b1, b2):
    return (b1 % 8 == 1 and b2 % 4 == 1) or (n % 2 == 0 and b1 % 8 == 5 and b2 % 8 == (5 - n) % 8)


def at_odd(n, p, b1, b2):
    q = n // p
    if b1 % p and b2 % p:
        return is_square_mod(b1, p) and is_square_mod(b2, p)
    if b1 % p:
        return is_square_mod(-b1, p) and is_square_mod(-(b2 // p * q), p)
    if b2 % p:
        return is_square_mod(b1 // p * q, p) and is_square_mod(2 * b2, p)
    return is_square_mod(-(b1 // p * q), p) and is_square_mod(-(2 * (b2 // p) * q), p)


def survivors(m):
    ds = signed_divisors(m)
    return [(b1, b2) for b1 in ds for b2 in ds if b1 * b2 > 0 and at_two(m, b1, b2)
            and all(at_odd(m, p, b1, b2) for p in primes_of(m) if p != 2)]


# The second descent.

def prime_and_k(m):
    """(q, k) with m = k q, k = 1 or 2 and q a prime with q = 1 (mod 8), or None."""
    for k in (1, 2):
        if m % k == 0 and is_prime(m // k) and (m // k) % 8 == 1:
            return m // k, k
    return None


def rep(q):
    """(x, y) with x, y > 0 and q = x^2 + 2 y^2, y least."""
    for y in range(1, math.isqrt(q // 2) + 1):
        x = math.isqrt(q - 2 * y * y)
        if x > 0 and x * x == q - 2 * y * y:
            return x, y
    return None


def roots(q, c):
    return [t for t in range(q) if (t * t - c) % q == 0]


def conditions(q, k, y):
    """The three hypotheses of the rank-zero theorem for k q, each a list of the values over ZMod q
    that must not be squares, with whether none of them is."""
    if k == 1:
        vals = [[2 * (1 + v) for v in roots(q, -1)], [2 * (1 + s) for s in roots(q, 2)],
                [y * (1 + v) for v in roots(q, -1)]]
    else:
        vals = [[y * (s + r) for s in roots(q, 2) for r in roots(q, -2)],
                [2 + s for s in roots(q, 2)],
                [y * (r + t) for r in roots(q, -2) for t in roots(q, -4)]]
    return [(sorted({a % q for a in vs}), not any(is_square_mod(a, q) for a in vs)) for vs in vals]


def certificate(q, k, y):
    """The least square roots that the file names, (v, s) for k = 1 and (s, r, t) for k = 2, and
    the three values at them that Euler's criterion shows to be non-squares."""
    if k == 1:
        v, s = roots(q, -1)[0], roots(q, 2)[0]
        return [("v", v), ("s", s)], [2 * (1 + v), 2 * (1 + s), y * (1 + v)]
    s, r, t = roots(q, 2)[0], roots(q, -2)[0], roots(q, -4)[0]
    return [("s", s), ("r", r), ("t", t)], [y * (s + r), 2 + s, y * (r + t)]


def check(m):
    """The data of the file of E_m, or the reason the script refuses m."""
    qk = prime_and_k(m)
    if qk is None:
        return None, "m must be q or 2 q for a prime q = 1 (mod 8)"
    q, k = qk
    expected = sorted([(1, 1), (1, q), (q, 1), (q, q)])
    if sorted(survivors(m)) != expected:
        return None, "the 2-descent for E_%d leaves %s, not %s" % (m, survivors(m), expected)
    x, y = rep(q)
    conds = conditions(q, k, y)
    if not all(ok for _, ok in conds):
        return None, "a condition of the second descent fails for E_%d: %s" % (m, conds)
    named, vals = certificate(q, k, y)
    if any(pow(a % q, q // 2, q) != q - 1 for a in vals):
        return None, "Euler's criterion fails for E_%d at %s: %s" % (m, named, vals)
    return (q, k, x, y, conds, named), None


def words(text):
    """The words of a docstring text, keeping code spans and a closing `-/` with their
    neighbours."""
    out, span = [], False
    for w in text.split(" "):
        if span:
            out[-1] += " " + w
        else:
            out.append(w)
        span ^= w.count("`") % 2 == 1
    if len(out) > 1 and out[-1] == "-/":
        out[-2:] = [out[-2] + " -/"]
    return out


def pack(first, fragments, indent, width=100):
    """Fill lines greedily with the fragments, the first line starting with `first`."""
    lines, line = [], first
    for frag in fragments:
        if line.strip() and len(line) + 1 + len(frag) > width:
            lines.append(line)
            line = " " * indent + frag
        else:
            line = line + ("" if line.endswith(" ") or not line.strip() else " ") + frag
    lines.append(line)
    return "\n".join(lines)


def multiples(m):
    return [(m * t * t, t) for t in range(1, math.isqrt(BELOW) + 1) if t == 1 or m * t * t < BELOW]


def names(ks):
    ks = ["`%s`" % k for k in ks]
    if len(ks) == 1:
        return ks[0]
    return ", ".join(ks[:-1]) + " and " + ks[-1]


def docstring(docs):
    out = ["/-!"]
    for d in docs:
        out.append(pack("", words(d), 2 if d.startswith("* ") else 0))
    return out + ["-/"]


def curve_file(m, data):
    q, k, x, y, _, named = data
    ks = multiples(m)
    classes = "`(1, %d)`, `(%d, 1)` and `(%d, %d)`" % (q, q, q, q)
    if k == 1:
        roots_ = "`v = %d` of `-1` and `s = %d` of `2`" % (named[0][1], named[1][1])
        values = "`2 (1 + v)`, `2 (1 + s)` and `y (1 + v)`"
        theorem = "finrank_congruentNumberCurve_eq_zero_of_pow_div_two_eq_neg_one"
    else:
        roots_ = "`s = %d` of `2`, `r = %d` of `-2` and `t = %d` of `-4`" % tuple(
            root for _, root in named)
        values = "`y (s + r)`, `2 + s` and `y (r + t)`"
        theorem = "finrank_congruentNumberCurve_two_mul_eq_zero_of_pow_div_two_eq_neg_one"
    docs = ["# Rank zero for `E_%d` by a second descent" % m, "",
            "The 2-descent for the congruent number curve `E_%d : y² = x³ - %d² x` leaves the "
            "classes %s besides `(1, 1)`. With `%d = x² + 2 y²` for `x = %d` and `y = %d`, and "
            "with the square roots %s modulo `%d`, the kernel checks by Euler's criterion that "
            "none of %s is a square modulo `%d`, so that the second descent of `%s` excludes them. "
            "Hence `E_%d(ℚ)` has rank `0`, and %s %s not %s (LMFDB `ec.congruent_number`)."
            % (m, m, classes, q, x, y, roots_, q, values, q, GENERAL, m,
               names([kk for kk, _ in ks]), "is" if len(ks) == 1 else "are",
               "a congruent number" if len(ks) == 1 else "congruent numbers"), "",
            "This file is generated by `scripts/congruent_number_second_descent.py`.", "",
            "## Main results", "",
            "* `WeierstrassCurve.finrank_congruentNumberCurve_%d`: `E_%d(ℚ)` has rank `0`."
            % (m, m)]
    docs += ["* `Rat.not_isCongruentNumber_%d`: `%d` is not a congruent number." % (kk, kk)
             for kk, _ in ks]
    out = ["import %s" % GENERAL, ""] + docstring(docs)
    out += ["", "namespace WeierstrassCurve", "",
            pack("/--", words("**`E_%d(ℚ)` has rank `0`** (LMFDB `ec.congruent_number`, "
                              "`ec.congruent_number_curve`): the second descent excludes the "
                              "classes %s that the 2-descent leaves. -/" % (m, classes)), 0),
            "lemma finrank_congruentNumberCurve_%d :" % m,
            "    Module.finrank ℤ (congruentNumberCurve (%d : ℚ)).toAffine.Point = 0 := by" % m]
    given = ["(%s := %d)" % (name, root) for name, root in named]
    if k == 1:
        out += [pack("  simpa using", [theorem, "(q := %d)" % q, "(x := %d)" % x, "(y := %d)" % y]
                     + given + ["(by norm_num)"] * 3 + ["(by decide +kernel)"] * 5, 4)]
    else:
        out += ["  rw [show (%d : ℚ) = 2 * (%d : ℕ) by norm_num]" % (m, q),
                pack("  exact", [theorem, "(x := %d)" % x, "(y := %d)" % y] + given
                     + ["(by norm_num)"] * 3 + ["(by decide +kernel)"] * 6, 4)]
    out += ["", "end WeierstrassCurve", "", "namespace Rat"]
    for kk, t in ks:
        why = ("`E_%d(ℚ)` has rank `0`" % m if t == 1
               else "`%d = %d * %d ^ 2` and `E_%d(ℚ)` has rank `0`" % (kk, m, t, m))
        out += ["", pack("/--", words("**`%d` is not a congruent number** (LMFDB "
                                      "`ec.congruent_number`): %s. -/" % (kk, why)), 0),
                "lemma not_isCongruentNumber_%d : ¬(%d : ℚ).IsCongruentNumber := by" % (kk, kk)]
        if t == 1:
            out += ["  simpa using not_isCongruentNumber_mul_sq_of_finrank_eq_zero (by norm_num)",
                    "    WeierstrassCurve.finrank_congruentNumberCurve_%d one_ne_zero" % m]
        else:
            out += ["  rw [show (%d : ℚ) = %d * %d ^ 2 by norm_num]" % (kk, m, t),
                    "  exact not_isCongruentNumber_mul_sq_of_finrank_eq_zero (by norm_num)",
                    "    WeierstrassCurve.finrank_congruentNumberCurve_%d (by norm_num)" % m]
    out += ["", "end Rat"]
    return "\n".join(out) + "\n"


def finset(lead, ks, tail):
    """The fragments of `lead ({k₁, …, kₙ} : Finset ℕ)` followed by `tail`."""
    return (["%s({%d," % (lead, ks[0])] + ["%d," % kk for kk in ks[1:-1]]
            + ["%d} : Finset ℕ)%s" % (ks[-1], tail)])


def summary():
    first = [kk for kk in range(1, BELOW) if survivors(squarefree_part(kk)) == [(1, 1)]]
    rest = [kk for kk in range(1, BELOW) if kk not in first and kk not in CONGRUENT]
    ms = sorted({squarefree_part(kk) for kk in rest})
    assert not set(first) & set(CONGRUENT), set(first) & set(CONGRUENT)
    for m in ms:
        data, why = check(m)
        assert data is not None, why
    out = ["import %s" % LISTED, "import %s" % DESCENT] + ["import %s%d" % (MODULE, m) for m in ms]
    docs = ["# The congruent integers below `%d`" % BELOW, "",
            "An integer below `%d` is a congruent number if and only if the LMFDB lists it (LMFDB "
            "`ec.congruent_number`). The %d listed integers are congruent "
            "(`Rat.isCongruentNumber_natCast_of_mem`), %d of the other %d are not by 2-descent "
            "(`Rat.not_isCongruentNumber_natCast_of_mem`), and the last %d, %s, are not by a "
            "second descent for their squarefree parts %s, in the files `%s<m>`."
            % (BELOW, len(CONGRUENT), len(first), len(first) + len(rest), len(rest), names(rest),
               names(ms), MODULE), "",
            "This file is generated by `scripts/congruent_number_second_descent.py`.", "",
            "## Main results", "",
            "* `Rat.not_isCongruentNumber_natCast_of_notMem` (LMFDB `ec.congruent_number`): the "
            "integers below `%d` that the LMFDB does not list are not congruent numbers." % BELOW,
            "* `Rat.isCongruentNumber_natCast_iff_mem` (LMFDB `ec.congruent_number`): an integer "
            "below `%d` is a congruent number if and only if the LMFDB lists it." % BELOW]
    out += [""] + docstring(docs) + ["", "namespace Rat", ""]
    out.append(pack("/--", words("**The integers below `%d` that are not congruent** (LMFDB "
                                 "`ec.congruent_number`): the integers below `%d` that the LMFDB "
                                 "does not list are not congruent numbers: `0`, %d by 2-descent "
                                 "and %s by a second descent. -/"
                                 % (BELOW, BELOW, len(first), names(rest))), 0))
    out.append(pack("lemma not_isCongruentNumber_natCast_of_notMem {n : ℕ} (h : n < %d)" % BELOW,
                    finset("(hn : n ∉ ", CONGRUENT, ") :") + ["¬(n : ℚ).IsCongruentNumber := by"],
                    4))
    out.append(pack("  have key : ∀ k < %d," % BELOW,
                    finset("k ∉ ", CONGRUENT, " →") + ["k = 0 ∨"] + finset("k ∈ ", first, " ∨")
                    + finset("k ∈ ", rest, " := by"), 6))
    out += ["    decide +kernel", "  rcases key n h hn with rfl | hn | hn",
            "  · exact fun h' ↦ by simpa using h'.pos",
            "  · exact not_isCongruentNumber_natCast_of_mem hn", "  · fin_cases hn"]
    lemmas = (["not_isCongruentNumber_%d," % kk for kk in rest[:-1]]
              + ["not_isCongruentNumber_%d]" % rest[-1]])
    out.append(pack("    exacts [", lemmas, 6).replace("[ ", "["))
    out += ["", pack("/--", words("**The congruent integers below `%d`** (LMFDB "
                                  "`ec.congruent_number`): an integer below `%d` is a congruent "
                                  "number if and only if it is one of the %d that the LMFDB lists. "
                                  "-/" % (BELOW, BELOW, len(CONGRUENT))), 0)]
    out.append(pack("lemma isCongruentNumber_natCast_iff_mem {n : ℕ} (h : n < %d) :" % BELOW,
                    ["(n : ℚ).IsCongruentNumber ↔"] + finset("n ∈ ", CONGRUENT, " :="), 4))
    out += ["  ⟨fun hc ↦ not_not.mp fun hn ↦ not_isCongruentNumber_natCast_of_notMem h hn hc,",
            "    isCongruentNumber_natCast_of_mem⟩", "", "end Rat"]
    return "\n".join(out) + "\n"


def write(text, out, name):
    if out is None:
        sys.stdout.write(text)
        return
    path = os.path.join(out, name)
    with open(path, "x", encoding="utf-8", newline="\n") as f:
        f.write(text)
    print("wrote", path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, help="m = q or 2 q, q prime, q = 1 (mod 8): the file of E_m")
    ap.add_argument("--conditions", type=int, nargs="+", help="print the data checked for each m")
    ap.add_argument("--summary", action="store_true", help="the file of the integers below 100")
    ap.add_argument("--out", help="directory for the file (default: print it)")
    args = ap.parse_args()
    if args.conditions:
        for m in args.conditions:
            data, why = check(m)
            if data is None:
                print("m = %d: refused: %s" % (m, why))
                continue
            q, k, x, y, conds, named = data
            print("m = %d = %d * %d: survivors %s; %d = %d^2 + 2 * %d^2; the values that must not "
                  "be squares modulo %d: %s; the roots named: %s"
                  % (m, k, q, survivors(m), q, x, y, q, [vs for vs, _ in conds], named))
        return
    if args.summary:
        write(summary(), args.out, "CongruentNumberSecondDescentBelowHundred.lean")
        return
    if args.n is None:
        sys.exit("give --n, --conditions or --summary")
    data, why = check(args.n)
    if data is None:
        sys.exit(why)
    write(curve_file(args.n, data), args.out, "CongruentNumberSecondDescent%d.lean" % args.n)


if __name__ == "__main__":
    main()
