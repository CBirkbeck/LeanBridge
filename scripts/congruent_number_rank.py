"""Write LeanBridge/LMFDB/EllipticCurves/CongruentNumberRank.lean: lower bounds for the rank of the
congruent number curves E_n : y^2 = x^3 - n^2 x, n <= 3000, from the generators listed in the LMFDB.

For each n with at least two listed generators (by default; see --min-rank and --max-rank) the
script writes `k <= finrank`, where k is the number of generators, proved with
`le_finrank_congruentNumberCurve_of_certificate`. For k = 1 it uses
`one_le_finrank_congruentNumberCurve_of_y_ne_zero` instead: a point with y != 0 has infinite order,
so no certificate is needed (--rank-one-certificate keeps the general certificate for k = 1). For
each n it also writes that n is a congruent number, from the bound on the rank with
`Rat.isCongruentNumber_iff_finrank_pos`. Every point is checked on the curve, the
x-coordinates of the 2^k - 1 nonempty sums are recomputed here, and for each one a witness that x,
x - n or x + n is not a square is searched (a negative value, or a prime p with a*b not a square mod
p for x = a/b), and the same for the three translates by the points of order 2. Lean checks all of
it again, so nothing computed here is trusted.

Input: a text file with one line per n, `n<TAB>[[x1,y1],[x2,y2],...]`, as in the LMFDB congruent
number data (file CN.MWgroup, https://www.lmfdb.org/EllipticCurve/Q/CongruentNumbers).

Usage: python scripts/congruent_number_rank.py CN.MWgroup OUTPUT.lean [--min-rank K] [--max-rank K]
           [--min-n N] [--max-n N] [--rank-one-certificate]

The whole file for n <= 3000 is about 0.5 MB with the default --min-rank 2. The 1492 curves with
exactly one generator (--min-rank 1 --max-rank 1) take 1.2 MB (CongruentNumberRankOne.lean), and the
31 curves with four generators (--min-rank 4 --max-n 1000000) 0.25 MB
(CongruentNumberRankFour.lean). For the file of a single curve, or one file for
each curve, see scripts/congruent_number_rank_curve.py.
"""
import argparse
import textwrap
import itertools
import math
from fractions import Fraction as F

PRIMES = [p for p in range(3, 2000) if all(p % k for k in range(2, math.isqrt(p) + 1))]
WORDS = {1: "one", 2: "two", 3: "three", 4: "four", 5: "five", 6: "six", 7: "seven", 8: "eight"}


def is_square(q):
    q = F(q)
    return (q >= 0 and math.isqrt(q.numerator) ** 2 == q.numerator
            and math.isqrt(q.denominator) ** 2 == q.denominator)


def non_square_witness(q):
    """('neg',) if q < 0, ('p', p) if q = a/b with a*b not a square mod the prime p, else None."""
    q = F(q)
    if q < 0:
        return ("neg",)
    if is_square(q):
        return None
    a, b = q.numerator, q.denominator
    for p in PRIMES:
        if a % p and b % p and pow(a * b % p, (p - 1) // 2, p) == p - 1:
            return ("p", p)
    return None


def add_two_torsion_x(n, x, e):
    """x(P + (e, 0)) for P = (x, y), as `addTwoTorsionX` in CongruentNumberRankCertificate.lean."""
    return (x ** 3 - n * n * x) / (x - e) ** 2 - x - e


def lit(q):
    q = F(q)
    s = str(abs(q.numerator)) if q.denominator == 1 else "%d / %d" % (abs(q.numerator), q.denominator)
    return ("-" if q < 0 else "") + s


def not_double_x(n, X):
    for k, e in enumerate((0, n, -n)):
        q = X - e
        w = non_square_witness(q)
        if not w:
            continue
        if w[0] == "neg":
            pf = "not_isSquare_of_neg (by norm_num [addTwoTorsionX])"
        else:
            pf = ("not_isSquare_of_not_isSquare_zmod (%d) %d (by norm_num [addTwoTorsionX]) (by norm_num) %d "
                  "(by decide)" % (q.numerator, q.denominator, w[1]))
        return ["Or.inl (%s)", "Or.inr (Or.inl (%s))", "Or.inr (Or.inr (%s))"][k] % pf
    raise ValueError("no witness for x = %s (n = %d)" % (X, n))


def cert(n, x):
    """The proof of `NotDoubleModTorsion n x`."""
    if x in (0, n, -n):
        raise ValueError("2-torsion")
    parts = (["by norm_num", "by norm_num", "by norm_num", not_double_x(n, x)]
             + [not_double_x(n, add_two_torsion_x(n, x, e)) for e in (0, n, -n)])
    return "⟨" + ",\n      ".join(parts) + "⟩"


def chord(p, q):
    """p + q on E_n for x(p) != x(q), as `addX` and `addY` in Mathlib (a1 = a2 = a3 = 0)."""
    l = (p[1] - q[1]) / (p[0] - q[0])
    x = l * l - p[0] - q[0]
    return (x, -(l * (x - p[0]) + p[1]))


def sum_coords(pts):
    """The nonempty sums of `pts`, in the order of `sumCoords` in Lean."""
    if not pts:
        return []
    p, rest = pts[0], pts[1:]
    s = sum_coords(rest)
    if any(p[0] == q[0] for q in s):
        raise ValueError("chord not defined")
    return s + [p] + [chord(p, q) for q in s]


def theorem_congruent(n, k):
    """The Lean theorem that n is a congruent number, from the theorem `k ≤ finrank`."""
    return """
/-- `{n}` is a congruent number, since `E_{n}` has positive rank. -/
theorem _root_.Rat.isCongruentNumber_{n} : ({n} : ℚ).IsCongruentNumber :=
  (Rat.isCongruentNumber_iff_finrank_pos (by norm_num)).mpr
    (Nat.zero_lt_of_lt {word}_le_finrank_congruentNumberCurve_{n})
""".format(n=n, word=WORDS[k])


def theorem_rank_one(n, p):
    """The Lean theorem `1 ≤ finrank` for the point `p` of E_n with y != 0."""
    x, y = p
    assert y * y == x ** 3 - n * n * x and y != 0, (n, x, y)
    return """
/-- `E_{n}` has rank at least `1`: `({x}, {y})` has infinite order, since `y ≠ 0`. -/
theorem one_le_finrank_congruentNumberCurve_{n} :
    1 ≤ Module.finrank ℤ (congruentNumberCurve ({n} : ℚ)).toAffine.Point := by
  simpa using one_le_finrank_congruentNumberCurve_of_y_ne_zero (n := {n})
    (x := {x}) (y := {y}) (by norm_num) (by norm_num) (by norm_num)
""".format(n=n, x=lit(x), y=lit(y))


def theorem(n, pts, rank_one_certificate=False):
    """The Lean theorem `k ≤ finrank` for the points `pts` of E_n, k = len(pts)."""
    k = len(pts)
    for x, y in pts:
        assert y * y == x ** 3 - n * n * x, (n, x, y)
    if k == 1 and not rank_one_certificate:
        return theorem_rank_one(n, pts[0])
    xs = [q[0] for q in sum_coords(pts)]
    certs = [cert(n, x) for x in xs]
    pairs = ["(%s, %s)" % (lit(x), lit(y)) for x, y in pts]
    if k == 1:
        shown = "`%s` has infinite order" % pairs[0]
    else:
        shown = "%s and `%s` are independent" % (", ".join("`%s`" % q for q in pairs[:-1]), pairs[-1])
    return """
/-- `E_{n}` has rank at least `{k}`: {shown}. -/
theorem {word}_le_finrank_congruentNumberCurve_{n} :
    {k} ≤ Module.finrank ℤ (congruentNumberCurve ({n} : ℚ)).toAffine.Point := by
  simpa using le_finrank_congruentNumberCurve_of_certificate (n := {n}) (by norm_num)
    [{pairs}]
    (by norm_num) (by sum_coords_norm_num)
    [{xs}]
    (by sum_coords_norm_num)
    {certs}
""".format(n=n, k=k, word=WORDS[k], shown=shown, pairs=", ".join(pairs),
           xs=", ".join(lit(x) for x in xs),
           # `List.Forall p [x]` is `p x`, and `List.Forall p (x :: l)` is `p x ∧ List.Forall p l`
           certs=certs[0] if k == 1 else "⟨" + ",\n    ".join(certs) + "⟩")


def theorem_any_order(n, pts, rank_one_certificate=False):
    """`theorem` for the first ordering of `pts` for which every chord is defined, and
    `theorem_congruent`."""
    for perm in itertools.permutations(pts):
        try:
            return theorem(n, list(perm), rank_one_certificate) + theorem_congruent(n, len(pts))
        except (ValueError, ZeroDivisionError):
            continue
    raise ValueError("no certificate for n = %d" % n)


def generators(path, max_n=None, min_rank=1):
    """The generators listed for each n; lines with fewer than `min_rank` are skipped unread."""
    out = {}
    for line in open(path, encoding="utf-8"):
        a, b = line.rstrip("\n").split("\t")
        n = int(a)
        if max_n is not None and n > max_n:
            break
        if b.count("[") - 1 < min_rank:
            continue
        s = b.strip()[1:-1]
        pts = []
        for part in s.split("],[") if s else []:
            x, y = part.strip("[]").split(",")
            pts.append((F(x), F(y)))
        for x, y in pts:
            assert y * y == x ** 3 - n * n * x, (n, x, y)
        out[n] = pts
    return out


HEADER = """import LeanBridge.LMFDB.EllipticCurves.CongruentNumberRankCertificate

/-!
# Lower bounds for the rank of the congruent number curves, {range}

{text}

This file is generated by `scripts/congruent_number_rank.py`.
-/

open WeierstrassCurve Affine

namespace WeierstrassCurve
"""

FOOTER = "\nend WeierstrassCurve\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("data")
    ap.add_argument("output")
    ap.add_argument("--min-rank", type=int, default=2)
    ap.add_argument("--max-rank", type=int, default=None)
    ap.add_argument("--min-n", type=int, default=1)
    ap.add_argument("--max-n", type=int, default=3000)
    ap.add_argument("--rank-one-certificate", action="store_true",
                    help="for k = 1, use the general certificate instead of y != 0")
    args = ap.parse_args()
    gens = generators(args.data, args.max_n, args.min_rank)
    thms, count, failed = [], {}, []
    for n in sorted(gens):
        k = len(gens[n])
        if n < args.min_n or k < args.min_rank or (args.max_rank is not None and k > args.max_rank):
            continue
        try:
            thms.append(theorem_any_order(n, gens[n], args.rank_one_certificate))
            count[k] = count.get(k, 0) + 1
        except ValueError:
            failed.append(n)
    if args.max_rank is None:
        which = "at least %s generators" % WORDS[args.min_rank]
    elif args.max_rank == args.min_rank:
        which = "exactly %s generator%s" % (WORDS[args.min_rank], "" if args.min_rank == 1 else "s")
    else:
        which = "between %s and %s generators" % (WORDS[args.min_rank], WORDS[args.max_rank])
    if args.min_n <= 1:
        rng, rng_lean = "n ≤ %d" % args.max_n, "`n ≤ %d`" % args.max_n
    else:
        rng = "%d ≤ n ≤ %d" % (args.min_n, args.max_n)
        rng_lean = "`%d ≤ n ≤ %d`" % (args.min_n, args.max_n)
    text = ("For each %s for which the LMFDB congruent number data (file `CN.MWgroup`) lists %s of "
            "`E_n(ℚ)`, this file proves that the rank of `E_n` is at least the number of generators "
            "listed, and that `n` is a congruent number. The points are those generators"
            % (rng_lean, which))
    if args.max_rank == 1 and not args.rank_one_certificate:
        text += (", and `one_le_finrank_congruentNumberCurve_of_y_ne_zero` checks that the generator "
                 "is a point with `y ≠ 0`, so of infinite order.")
    else:
        text += ", and each certificate is checked by `le_finrank_congruentNumberCurve_of_certificate`."
    with open(args.output, "w", encoding="utf-8", newline="\n") as f:
        f.write(HEADER.format(range=rng, text=textwrap.fill(text, 100)) + "".join(thms) + FOOTER)
    print("theorems by rank bound:", dict(sorted(count.items())), "failed:", failed)


if __name__ == "__main__":
    main()
