"""Write the Lean file of the rank of one congruent number curve E_m : y^2 = x^3 - m^2 x, when the
upper bound by 2-descent meets the lower bound proved from the LMFDB's generators, or the file of
the ranks of E_m for the squarefree m below 100.

For a squarefree m > 0 the script lists, as scripts/congruent_number_descent.py does, the pairs
(b1, b2) of divisors of m that meet the local conditions of the 2-descent for E_m: the set
WeierstrassCurve.congruentDescentClasses m of
LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.DescentClass. The script
accepts m when there are 2^k of them with k >= 1 and the files written by
scripts/congruent_number_rank.py prove that E_m has rank at least k
(one_le_finrank_congruentNumberCurve_m in LeanBridge.LMFDB.EllipticCurves.CongruentNumberRankOne for
k = 1, two_le_finrank_congruentNumberCurve_m in LeanBridge.LMFDB.EllipticCurves.CongruentNumberRank
for k = 2). The file then proves that congruentDescentClasses m lies in the set of these 2^k pairs,
by `decide +kernel` over the divisors of m, and that E_m(Q) has rank exactly k, the upper bound by
finrank_congruentNumberCurve_le_of_subset. Rank 0 is left to scripts/congruent_number_descent.py.
The file can be checked on its own with `lake env lean FILE`.

The summary file imports, for each squarefree m < 100, the file of this script if it accepts m, and
otherwise the file of rank 0 of scripts/congruent_number_descent.py (if the 2-descent leaves only
(1, 1)) or of scripts/congruent_number_second_descent.py, and refuses to be written if one of them
is missing. It proves the ranks 0, 1 and 2 of E_m for the squarefree m < 100.

Files are created, never overwritten.

Usage:
  python3 -B scripts/congruent_number_exact_rank.py --n 6             (prints the file of E_6)
  python3 -B scripts/congruent_number_exact_rank.py --n 6 --out DIR   (writes DIR/CongruentNumberExactRank6.lean)
  python3 -B scripts/congruent_number_exact_rank.py --list 100        (the squarefree m < 100 accepted)
  python3 -B scripts/congruent_number_exact_rank.py --summary [--out DIR]
                                (writes DIR/CongruentNumberRankBelowHundred.lean, or prints it)
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from congruent_number_descent import is_squarefree, names, odd_primes, pack, survivors, write  # noqa: E402

GENERAL = "LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.DescentRank"
REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# The lower bounds k <= rank E_m written by scripts/congruent_number_rank.py: module and lemma.
LOWER = {1: ("LeanBridge.LMFDB.EllipticCurves.CongruentNumberRankOne",
             "one_le_finrank_congruentNumberCurve_%d"),
         2: ("LeanBridge.LMFDB.EllipticCurves.CongruentNumberRank",
             "two_le_finrank_congruentNumberCurve_%d")}
WORDS = {1: "two", 2: "four"}
# The files of the summary: the exact ranks of this script, and rank 0 by the first descent of
# scripts/congruent_number_descent.py or the second descent of
# scripts/congruent_number_second_descent.py.
EXACT = "LeanBridge.LMFDB.EllipticCurves.CongruentNumberExactRank"
FIRST = "LeanBridge.LMFDB.EllipticCurves.CongruentNumberDescent"
SECOND = "LeanBridge.LMFDB.EllipticCurves.CongruentNumberSecondDescent"
BELOW = 100
RANKS = {0: "zero", 1: "one", 2: "two"}


def rank_of(pairs):
    """The k with 2^k = len(pairs), or None."""
    k = len(pairs).bit_length() - 1
    return k if len(pairs) == 2 ** k else None


def lower_bound(m, k):
    """The module and the name of the lemma `k ≤ rank E_m`, if that file proves it."""
    if k not in LOWER:
        return None
    module, lemma = LOWER[k]
    path = os.path.join(REPO, *module.split(".")) + ".lean"
    with open(path, encoding="utf-8") as f:
        text = f.read()
    lemma = lemma % m
    return (module, lemma) if "theorem %s :" % lemma in text or "lemma %s :" % lemma in text else None


def accepts(m):
    """Why the script refuses m, or None if it accepts it."""
    if not is_squarefree(m):
        return "m must be a squarefree integer m > 0"
    pairs = survivors(m)
    k = rank_of(pairs)
    if k is None or k == 0:
        return "the 2-descent for E_%d leaves the classes %s, not 2^k of them with k >= 1" % (m, pairs)
    if lower_bound(m, k) is None:
        return "no file of scripts/congruent_number_rank.py proves that E_%d has rank at least %d" % (m, k)
    return None


def pair(b):
    return "(%d, %d)" % b


def finset(pairs, coe):
    """The fragments of `({p₁, …, p_j} : Finset (ℤ × ℤ))`, one pair each, the last with the type
    ascription (so that no line starts with its colon), with `↑` if coe."""
    frags = [pair(b) + "," for b in pairs[:-1]] + [pair(pairs[-1]) + "} : Finset (ℤ × ℤ))"]
    frags[0] = ("↑({" if coe else "({") + frags[0]
    return frags


def curve_file(m):
    pairs = survivors(m)
    k = rank_of(pairs)
    module, lemma = lower_bound(m, k)
    ps = odd_primes(m)
    places = "the real place and at `2`" if not ps else (
        "the real place, at `2` and at %s" % names(ps))
    listed = ["`%s`" % pair(b) for b in pairs]
    listed = ", ".join(listed[:-1]) + " and " + listed[-1]
    docs = ["# The rank of `E_%d` by 2-descent" % m, "",
            "The 2-descent for the congruent number curve `E_%d : y² = x³ - %d² x` leaves %s "
            "classes: among the pairs `(b₁, b₂)` of divisors of `%d`, only %s meet the local "
            "conditions at %s, which the kernel checks. Hence `E_%d(ℚ)` has rank at most `%d`, and "
            "with the %s of infinite order of `%s`, its rank is `%d` (LMFDB "
            "`ec.congruent_number_curve`)."
            % (m, m, WORDS[k], m, listed, places, m, k,
               "point" if k == 1 else "independent points", module, k), "",
            "This file is generated by `scripts/congruent_number_exact_rank.py`.", "",
            "## Main results", "",
            "* `WeierstrassCurve.finrank_congruentNumberCurve_%d` (LMFDB `ec.congruent_number_curve`): "
            "`E_%d(ℚ)` has rank `%d`." % (m, m, k)]
    out = ["import %s" % GENERAL, "import %s" % module, "", "/-!"]
    for d in docs:
        out.append(pack("", d.split(" "), 2) if d.startswith("* ") else pack("", d.split(" "), 0))
    out += ["-/", "", "namespace WeierstrassCurve", ""]
    icc = "Finset.Icc (-%d : ℤ) %d," % (m, m)
    stmt = (["∀ b₁ ∈ " + icc, "b₁ ∣ %d →" % m, "∀ b₂ ∈ " + icc, "b₂ ∣ %d →" % m, "0 < b₁ * b₂ →",
             "CongruentDescentAtTwo %d b₁ b₂ →" % m]
            + ["CongruentDescentAt %d %d b₁ b₂ →" % (m, p) for p in ps]
            + ["(b₁, b₂) ∈"] + finset(pairs, False) + [":= by"])
    args = (["key", "b₁", "(Int.mem_Icc_of_dvd (by norm_num) hb₁)", "hb₁", "b₂",
             "(Int.mem_Icc_of_dvd (by norm_num) hb₂)", "hb₂", "hr", "h2"]
            + ["(hp %d (by norm_num) (by norm_num) (by norm_num) (by norm_num))" % p for p in ps])
    out += ["lemma congruentDescentClasses_%d_subset :" % m,
            pack("    ", ["congruentDescentClasses %d ⊆" % m] + finset(pairs, True) + [":= by"], 6),
            "  rintro ⟨b₁, b₂⟩ ⟨hb₁, hb₂, hr, h2, %s⟩" % ("hp" if ps else "-"),
            pack("  have key :", stmt, 6),
            "    decide +kernel",
            pack("  exact", args, 4), "",
            pack("/--", ("**`E_%d(ℚ)` has rank `%d`** (LMFDB `ec.congruent_number_curve`): the "
                         "2-descent leaves the %s classes %s, so the rank is at most `%d`, and "
                         "`E_%d(ℚ)` has %s of infinite order. -/"
                         % (m, k, WORDS[k], listed, k, m,
                            "a point" if k == 1 else "two independent points")).split(" "), 0),
            "lemma finrank_congruentNumberCurve_%d :" % m,
            "    Module.finrank ℤ (congruentNumberCurve (%d : ℚ)).toAffine.Point = %d := by" % (m, k),
            "  refine le_antisymm ?_ %s" % lemma,
            pack("  simpa using", ["finrank_congruentNumberCurve_le_of_subset", "(by norm_num)",
                                   "(by norm_num)", "congruentDescentClasses_%d_subset" % m,
                                   "(by decide)"], 4), "",
            "end WeierstrassCurve"]
    return "\n".join(out) + "\n"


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


def summary():
    """The file of the ranks of E_m for the squarefree m < 100, from the files of the three
    scripts."""
    ranks, modules = {}, []
    for m in range(1, BELOW):
        if not is_squarefree(m):
            continue
        if accepts(m) is None:
            ranks[m], module = rank_of(survivors(m)), "%s%d" % (EXACT, m)
        else:
            ranks[m], module = 0, "%s%d" % (FIRST if survivors(m) == [(1, 1)] else SECOND, m)
        if not os.path.exists(os.path.join(REPO, *module.split(".")) + ".lean"):
            sys.exit("the file of %s is missing" % module)
        modules.append(module)
    of = {k: [m for m in ranks if ranks[m] == k] for k in RANKS}
    congruent = len(of[1]) + len(of[2])
    out = ["import %s" % module for module in sorted(modules)] + ["", "/-!"]
    docs = ["# The ranks of the congruent number curves `E_m` for the squarefree `m < %d`" % BELOW,
            "",
            "For each of the %d squarefree `m < %d`, this file gives the rank of `E_m(ℚ)` for the "
            "congruent number curve `E_m : y² = x³ - m² x` (LMFDB `ec.congruent_number_curve`): "
            "`0` for the %d that are not congruent numbers, by 2-descent (the files `%s<m>`) or "
            "by a second descent (the files `%s<m>`), %s for %s, and `1` for the other %d of the "
            "%d congruent numbers, by 2-descent and points of infinite order (the files `%s<m>`)."
            % (len(ranks), BELOW, len(of[0]), FIRST, SECOND, "`2`", names(of[2]), len(of[1]),
               congruent, EXACT), "",
            "This file is generated by `scripts/congruent_number_exact_rank.py`.", "",
            "## Main results", "",
            "* `WeierstrassCurve.finrank_congruentNumberCurve_natCast_eq_zero_of_mem` (LMFDB "
            "`ec.congruent_number`, `ec.congruent_number_curve`): the %d squarefree `m < %d` that "
            "are not congruent numbers have rank `0`." % (len(of[0]), BELOW),
            "* `WeierstrassCurve.finrank_congruentNumberCurve_natCast_eq_one_of_mem` (LMFDB "
            "`ec.congruent_number_curve`): %d of the %d squarefree congruent numbers `m < %d` have "
            "rank `1`." % (len(of[1]), congruent, BELOW),
            "* `WeierstrassCurve.finrank_congruentNumberCurve_natCast_eq_two_of_mem` (LMFDB "
            "`ec.congruent_number_curve`): %s have rank `2`." % names(of[2])]
    for d in docs:
        out.append(pack("", words(d), 2 if d.startswith("* ") else 0))
    out += ["-/", "", "namespace WeierstrassCurve"]
    why = {0: ("the %d squarefree `m < %d` that are not congruent numbers: the 2-descent for `E_m` "
               "leaves only the trivial class, or a second descent excludes the others"
               % (len(of[0]), BELOW)),
           1: ("%d of the %d squarefree congruent numbers `m < %d`: the 2-descent for `E_m` leaves "
               "two classes, and `E_m(ℚ)` has a point of infinite order"
               % (len(of[1]), congruent, BELOW)),
           2: ("%s: the 2-descent for `E_m` leaves four classes, and `E_m(ℚ)` has two independent "
               "points" % names(of[2]))}
    for k, word in RANKS.items():
        knowls = ("`ec.congruent_number`, `ec.congruent_number_curve`" if k == 0
                  else "`ec.congruent_number_curve`")
        out += ["", pack("/--", words("**The squarefree `m < %d` of rank `%d`** (LMFDB %s): "
                                      "`E_m(ℚ)` has rank `%d` for %s. -/"
                                      % (BELOW, k, knowls, k, why[k])), 0)]
        head = "lemma finrank_congruentNumberCurve_natCast_eq_%s_of_mem {m : ℕ}" % word
        binder = "(hm : m ∈ ({%s} : Finset ℕ)) :" % ", ".join("%d" % m for m in of[k])
        result = "Module.finrank ℤ (congruentNumberCurve (m : ℚ)).toAffine.Point = %d := by" % k
        if len(head) + 1 + len(binder) > 100 and 4 + len(binder) <= 100:
            # A binder that fits on a line of its own is not broken.
            out.append(pack(head, [binder, result], 4))
        else:
            elems = (["%d," % m for m in of[k][:-1]]
                     + ["%d}" % of[k][-1], ": Finset ℕ)) :", result])
            out.append(pack(head + " (hm : m ∈ ({", elems, 4).replace("({ ", "({"))
        out.append("  fin_cases hm")
        lemmas = (["finrank_congruentNumberCurve_%d," % m for m in of[k][:-1]]
                  + ["finrank_congruentNumberCurve_%d]" % of[k][-1]])
        out.append(pack("  exacts [", lemmas, 4).replace("[ ", "["))
    out += ["", "end WeierstrassCurve"]
    return "\n".join(out) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, help="a squarefree m > 0: the file of E_m")
    ap.add_argument("--list", type=int, metavar="B", help="print the squarefree m < B accepted")
    ap.add_argument("--summary", action="store_true", help="the file of the squarefree m < 100")
    ap.add_argument("--out", help="directory for the file (default: print it)")
    args = ap.parse_args()
    if args.list:
        for m in range(1, args.list):
            if is_squarefree(m) and accepts(m) is None:
                print("m = %d: rank %d, classes %s" % (m, rank_of(survivors(m)), survivors(m)))
        return
    if args.summary:
        write(summary(), args.out, "CongruentNumberRankBelowHundred.lean")
        return
    m = args.n
    if m is None:
        sys.exit("--n, --list or --summary is needed")
    why = accepts(m)
    if why is not None:
        sys.exit(why)
    write(curve_file(m), args.out, "CongruentNumberExactRank%d.lean" % m)


if __name__ == "__main__":
    main()
