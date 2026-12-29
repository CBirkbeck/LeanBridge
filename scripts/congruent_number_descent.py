"""Write the Lean file of rank 0 by 2-descent for one congruent number curve E_m : y^2 = x^3 - m^2 x,
or the file that collects these results for the integers below 100.

For a squarefree m > 0 the script lists the pairs (b1, b2) of divisors of m that meet the local
conditions of the 2-descent for E_m, exactly as WeierstrassCurve.IsTrivialCongruentDescent states
them (LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.DescentClass): the real
place (b1 b2 > 0), the condition at 2 (CongruentDescentAtTwo) and the condition at each odd prime
p | m (CongruentDescentAt). It refuses m unless (1, 1) is the only such pair. The file then proves
IsTrivialCongruentDescent m by `decide +kernel` over the divisors of m, that E_m(Q) has rank 0
(finrank_congruentNumberCurve_eq_zero_of_isTrivialCongruentDescent), and that m t^2 is not a
congruent number for t = 1 and for each t >= 2 with m t^2 < 100. Each file can be checked on its own
with `lake env lean FILE`.

The summary file imports the files of the squarefree m whose 2-descent leaves only (1, 1), and
proves that the integers below 100 with such a squarefree part are not congruent numbers: 43 of the
49 integers below 100 missing from the LMFDB's list of congruent numbers (knowl
ec.congruent_number). For the other six, 17, 68, 73, 82, 89 and 97 (m = 17, 73, 82, 89 and 97), the
2-descent leaves four classes; scripts/congruent_number_second_descent.py proves them not congruent
by a second descent.

Files are created, never overwritten.

Usage:
  python3 scripts/congruent_number_descent.py --n 91              (prints the file of E_91)
  python3 scripts/congruent_number_descent.py --n 91 --out DIR    (writes DIR/CongruentNumberDescent91.lean)
  python3 scripts/congruent_number_descent.py --survivors 17 91   (prints the pairs that survive)
  python3 scripts/congruent_number_descent.py --summary [--out DIR]
                                (writes DIR/CongruentNumberDescentBelowHundred.lean, or prints it)
"""
import argparse
import itertools
import math
import os
import sys

MODULE = "LeanBridge.LMFDB.EllipticCurves.CongruentNumberDescent"
GENERAL = "LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.Descent"
BELOW = 100
# The congruent integers below 100, as the knowl ec.congruent_number lists them.
CONGRUENT = [5, 6, 7, 13, 14, 15, 20, 21, 22, 23, 24, 28, 29, 30, 31, 34, 37, 38, 39, 41, 45, 46, 47,
             52, 53, 54, 55, 56, 60, 61, 62, 63, 65, 69, 70, 71, 77, 78, 79, 80, 84, 85, 86, 87, 88,
             92, 93, 94, 95, 96]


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


def is_squarefree(n):
    return n > 0 and all(n % (p * p) for p in primes_of(n))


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


def signed_divisors(n):
    ps = primes_of(n)
    ds = [math.prod(c) for r in range(len(ps) + 1) for c in itertools.combinations(ps, r)]
    return sorted(ds + [-d for d in ds], key=lambda d: (abs(d), d))


def is_square_mod(a, p):
    """IsSquare (a : ZMod p) for an odd prime p (0 is a square)."""
    a %= p
    return a == 0 or pow(a, (p - 1) // 2, p) == 1


def at_two(n, b1, b2):
    """CongruentDescentAtTwo n b1 b2 (Python's % agrees with Lean's Int.emod for p > 0)."""
    return (b1 % 8 == 1 and b2 % 4 == 1) or (n % 2 == 0 and b1 % 8 == 5 and b2 % 8 == (5 - n) % 8)


def at_odd(n, p, b1, b2):
    """CongruentDescentAt n p b1 b2; the quotients are exact where they matter."""
    q = n // p
    if b1 % p and b2 % p:
        return is_square_mod(b1, p) and is_square_mod(b2, p)
    if b1 % p:
        return is_square_mod(-b1, p) and is_square_mod(-(b2 // p * q), p)
    if b2 % p:
        return is_square_mod(b1 // p * q, p) and is_square_mod(2 * b2, p)
    return is_square_mod(-(b1 // p * q), p) and is_square_mod(-(2 * (b2 // p) * q), p)


def odd_primes(m):
    return [p for p in primes_of(m) if p != 2]


def survivors(m):
    """The pairs of divisors of m that IsTrivialCongruentDescent m quantifies over and that meet
    all its conditions."""
    ds = signed_divisors(m)
    return [(b1, b2) for b1 in ds for b2 in ds if b1 * b2 > 0 and at_two(m, b1, b2)
            and all(at_odd(m, p, b1, b2) for p in odd_primes(m))]


def is_trivial(m):
    return survivors(m) == [(1, 1)]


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
    ks = ["`%d`" % k for k in ks]
    if len(ks) == 1:
        return ks[0]
    return ", ".join(ks[:-1]) + " and " + ks[-1]


def curve_file(m):
    ps = odd_primes(m)
    ks = multiples(m)
    places = "the real place and at `2`" if not ps else (
        "the real place, at `2` and at %s" % names(ps))
    docs = ["# Rank zero for `E_%d` by 2-descent" % m, "",
            "The 2-descent for the congruent number curve `E_%d : y² = x³ - %d² x` leaves only the "
            "trivial class: among the pairs `(b₁, b₂)` of divisors of `%d`, only `(1, 1)` meets the "
            "local conditions at %s, which the kernel checks. Hence `E_%d(ℚ)` has rank `0`, and %s "
            "%s not %s (LMFDB `ec.congruent_number`)."
            % (m, m, m, places, m, names([k for k, _ in ks]), "is" if len(ks) == 1 else "are",
               "a congruent number" if len(ks) == 1 else "congruent numbers"), "",
            "This file is generated by `scripts/congruent_number_descent.py`.", "",
            "## Main results", "",
            "* `WeierstrassCurve.finrank_congruentNumberCurve_%d`: `E_%d(ℚ)` has rank `0`." % (m, m)]
    docs += ["* `Rat.not_isCongruentNumber_%d`: `%d` is not a congruent number." % (k, k)
             for k, _ in ks]
    out = ["import %s" % GENERAL, "", "/-!"]
    for d in docs:
        out.append(pack("", d.split(" "), 2) if d.startswith("* ") else pack("", d.split(" "), 0))
    out += ["-/", "", "namespace WeierstrassCurve", ""]
    icc = "Finset.Icc (-%d : ℤ) %d," % (m, m)
    conds = ["CongruentDescentAt %d %d b₁ b₂" % (m, p) for p in ps]
    hps = ["(hp %d (by norm_num) (by norm_num) (by norm_num) (by norm_num))" % p for p in ps]
    if len(ps) < 3:
        conds = [c + " →" for c in conds]
    else:
        # With three odd primes or more, the conditions at them form one conjunction: as nested
        # implications, the Decidable instance of `key` exceeds the default synthInstance.maxSize.
        conds = [c + " ∧" for c in conds[:-1]] + [conds[-1] + " →"]
        hps = [h[1:-1] for h in hps]
        hps = ["⟨" + hps[0] + ","] + [h + "," for h in hps[1:-1]] + [hps[-1] + "⟩"]
    stmt = (["∀ b₁ ∈ " + icc, "b₁ ∣ %d →" % m, "∀ b₂ ∈ " + icc, "b₂ ∣ %d →" % m, "0 < b₁ * b₂ →",
             "CongruentDescentAtTwo %d b₁ b₂ →" % m] + conds + ["b₁ = 1 ∧ b₂ = 1 := by"])
    args = (["key", "b₁", "(Int.mem_Icc_of_dvd (by norm_num) hb₁)", "hb₁", "b₂",
             "(Int.mem_Icc_of_dvd (by norm_num) hb₂)", "hb₂", "hr", "h2"] + hps)
    out += ["lemma isTrivialCongruentDescent_%d : IsTrivialCongruentDescent %d := by" % (m, m),
            "  intro b₁ b₂ hb₁ hb₂ hr h2 %s" % ("hp" if ps else "_"),
            pack("  have key :", stmt, 6),
            "    decide +kernel",
            pack("  exact", args, 4), "",
            pack("/--", ("**`E_%d(ℚ)` has rank `0`** (LMFDB `ec.congruent_number`, "
                         "`ec.congruent_number_curve`): the 2-descent leaves only the trivial "
                         "class. -/" % m).split(" "), 0),
            "lemma finrank_congruentNumberCurve_%d :" % m,
            "    Module.finrank ℤ (congruentNumberCurve (%d : ℚ)).toAffine.Point = 0 := by" % m,
            "  simpa using finrank_congruentNumberCurve_eq_zero_of_isTrivialCongruentDescent",
            "    (by norm_num) (by norm_num) isTrivialCongruentDescent_%d" % m, "",
            "end WeierstrassCurve", "", "namespace Rat"]
    for k, t in ks:
        why = ("`E_%d(ℚ)` has rank `0`" % m if t == 1
               else "`%d = %d * %d ^ 2` and `E_%d(ℚ)` has rank `0`" % (k, m, t, m))
        out += ["", pack("/--", ("**`%d` is not a congruent number** (LMFDB `ec.congruent_number`): "
                                 "%s. -/" % (k, why)).split(" "), 0),
                "lemma not_isCongruentNumber_%d : ¬(%d : ℚ).IsCongruentNumber := by" % (k, k)]
        if t == 1:
            out += ["  simpa using not_isCongruentNumber_mul_sq_of_finrank_eq_zero (by norm_num)",
                    "    WeierstrassCurve.finrank_congruentNumberCurve_%d one_ne_zero" % m]
        else:
            out += ["  rw [show (%d : ℚ) = %d * %d ^ 2 by norm_num]" % (k, m, t),
                    "  exact not_isCongruentNumber_mul_sq_of_finrank_eq_zero (by norm_num)",
                    "    WeierstrassCurve.finrank_congruentNumberCurve_%d (by norm_num)" % m]
    out += ["", "end Rat"]
    return "\n".join(out) + "\n"


def summary():
    ks = [k for k in range(1, BELOW) if is_trivial(squarefree_part(k))]
    assert not set(ks) & set(CONGRUENT), set(ks) & set(CONGRUENT)
    ms = sorted({squarefree_part(k) for k in ks}, key=str)
    rest = [k for k in range(1, BELOW) if k not in ks and k not in CONGRUENT]
    rest_m = sorted({squarefree_part(k) for k in rest})
    out = ["import %s%d" % (MODULE, m) for m in ms]
    docs = ["# The integers below `%d` that 2-descent proves not congruent" % BELOW, "",
            "A positive integer `k` is a congruent number if and only if its squarefree part `m` "
            "is, and `m` is not congruent when the 2-descent for the congruent number curve `E_m` "
            "leaves only the trivial class, so that `E_m(ℚ)` has rank `0`. Of the %d integers "
            "below `%d` missing from the LMFDB's list of congruent numbers (LMFDB "
            "`ec.congruent_number`), this proves %d, whose squarefree parts are %s, by the files "
            "`%s<m>`."
            % (BELOW - 1 - len(CONGRUENT), BELOW, len(ks), names(sorted(ms)), MODULE), "",
            "For the other %d, %s, with squarefree parts %s, the 2-descent leaves classes other "
            "than `(1, 1)`; a second descent proves that they are not congruent either, in "
            "`LeanBridge.LMFDB.EllipticCurves.CongruentNumberSecondDescentBelowHundred`."
            % (len(rest), names(rest), names(rest_m)), "",
            "This file is generated by `scripts/congruent_number_descent.py`.", "",
            "## Main results", "",
            "* `Rat.not_isCongruentNumber_natCast_of_mem` (LMFDB `ec.congruent_number`): the %d "
            "integers below `%d` whose squarefree part has a trivial 2-descent are not congruent "
            "numbers." % (len(ks), BELOW)]
    out += ["", "/-!"]
    for d in docs:
        out.append(pack("", d.split(" "), 2) if d.startswith("* ") else pack("", d.split(" "), 0))
    out += ["-/", "", "namespace Rat", ""]
    out.append(pack("/--", ("**%d integers below `%d` that are not congruent** (LMFDB "
                            "`ec.congruent_number`): the integers below `%d` whose squarefree part "
                            "`m` has a 2-descent for `E_m` that leaves only the trivial class are "
                            "not congruent numbers. -/" % (len(ks), BELOW, BELOW)).split(" "), 0))
    elems = (["%d," % k for k in ks[:-1]]
             + ["%d}" % ks[-1], ": Finset ℕ)) :", "¬(n : ℚ).IsCongruentNumber := by"])
    out.append(pack("lemma not_isCongruentNumber_natCast_of_mem {n : ℕ} (hn : n ∈ ({", elems, 4)
               .replace("({ ", "({"))
    out.append("  fin_cases hn")
    lemmas = ["not_isCongruentNumber_%d," % k for k in ks[:-1]] + ["not_isCongruentNumber_%d]" % ks[-1]]
    out.append(pack("  exacts [", lemmas, 4).replace("[ ", "["))
    out += ["", "end Rat"]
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
    ap.add_argument("--n", type=int, help="a squarefree m > 0: the file of E_m")
    ap.add_argument("--survivors", type=int, nargs="+", help="print the pairs that survive")
    ap.add_argument("--summary", action="store_true", help="the file of the integers below 100")
    ap.add_argument("--out", help="directory for the file (default: print it)")
    args = ap.parse_args()
    if args.survivors:
        for m in args.survivors:
            print("m = %d: %s" % (m, survivors(m)))
        return
    if args.summary:
        write(summary(), args.out, "CongruentNumberDescentBelowHundred.lean")
        return
    m = args.n
    if m is None or not is_squarefree(m):
        sys.exit("--n must be a squarefree integer m > 0")
    if not is_trivial(m):
        sys.exit("the 2-descent for E_%d leaves the classes %s, not only (1, 1)" % (m, survivors(m)))
    write(curve_file(m), args.out, "CongruentNumberDescent%d.lean" % m)


if __name__ == "__main__":
    main()
