import LeanBridge.ForMathlib.NumberTheory.LFunction.RiemannZeta
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# The spectral label of an L-function

The LMFDB encodes the spectral parameters `μⱼ` and `νₖ` of the functional equation
`Λ(s) = N ^ (s / 2) ∏ⱼ Γ_ℝ(s + μⱼ) ∏ₖ Γ_ℂ(s + νₖ) L(s)` of an L-function, in its analytic
normalisation, by its **spectral label** `x-y` (LMFDB `lfunction.spectral_label`), the part `x-y` of
the label `d-N-q.k-x-y-i` of the L-function (LMFDB `lfunction.label`).

* First, factors `Γ_ℝ(s + μ) Γ_ℝ(s + μ + 1)` are combined into `Γ_ℂ(s + μ)` as often as possible. As
  `re μⱼ` is `0` or `1`, this pairs `min (a, b)` parameters `μ = it` with as many parameters
  `μ + 1 = 1 + it`, where `a` and `b` are their multiplicities, into parameters `ν = it` of factors
  `Γ_ℂ`, of real part `0`. The combined factors have the same product
  (`AnalyticLFunction.SelbergData.prod_labelμ_mul_prod_labelν`), and no two of them can be combined
  again (`AnalyticLFunction.SelbergData.add_one_notMem_labelμ`).
* `x` lists the factors `Γ_ℝ(s + μ)` as `r u` with `u = re μ`, then the factors `Γ_ℂ(s + ν)` as
  `c v` with `v = 2 re ν`, each kind sorted by `u` or `v`. When the greatest common divisor `n` of
  the multiplicities of all the `r u` and `c v` exceeds `1`, each term is listed with its
  multiplicity divided by `n`, followed by `e n`: `r0r0c0c0` becomes `r0c0e2`.
* `y` is `0` exactly when all the `μⱼ` and `νₖ` are real
  (`AnalyticLFunction.SelbergData.spectralLabelIm_eq_zero_iff`). Otherwise it lists the imaginary
  parts of the parameters after combining, in the order of `x`, by increasing absolute value among
  the parameters with the same real part, and with `-t` before `t`. An imaginary part `0` is written
  `p0`. For `t > 0`, an imaginary part `t` is written `p t` and an imaginary part `-t` is written
  `m t`, except that a `-t` that stands just before a `t` is written `c t` together with it. So
  `a ≥ 1` imaginary parts `-t` and `b ≥ 1` imaginary parts `t` with the same real part give `a - 1`
  terms `m t`, one term `c t` and `b - 1` terms `p t`, in this order
  (`AnalyticLFunction.spectralLabelIm_replicate_add_replicate`). The number `t` is rounded to two
  decimals, so that `p0.00` and `m0.00` stand for nonzero imaginary parts of absolute value less
  than `0.005` (`AnalyticLFunction.spectralDecimal_eq_zero`).

## Implementation notes

The knowl does not say which common divisor `n` of the multiplicities is taken, nor, for imaginary
parts `-t` and `t` with the same real part, in which order they come and how many of them form terms
`c t`. These choices are those of the code that labels the L-functions of the LMFDB: the functions
`make_label` and `prelabel` of `edgarcosta/motivic-lfunctions` (see the references). Where that code
differs from the knowl, we follow the knowl:
* `make_label` combines factors `Γ_ℝ(s + μ) Γ_ℝ(s + μ + 1)` only for `μ = 0`;
* the code writes `y = 0` for the L-functions that the database marks as `algebraic`, where the
  knowl asks that all the parameters be real;
* the code treats two neighbouring imaginary parts `0` with the same real part as a pair `-t` and
  `t`, so that `k ≥ 2` of them give `k - 1` terms `c0`, where the knowl writes `p0` for an imaginary
  part `0`.

An imaginary part is written `p0` when it is exactly `0`, where the knowl says "zero to the known
precision", which is a condition on the approximations in the database. Ties are rounded up, as by
Mathlib's `round`, in line with the knowl's `p0.00` and `m0.00` for absolute values smaller than
`0.005` only. The real parts are read as natural numbers, which they are by the normalisation of the
Selberg data. The imaginary parts may lie in any ordered field with a floor function: over `ℚ` the
label can be evaluated (`AnalyticLFunction.spectralLabelIm_coe`).

## Main definitions

* `AnalyticLFunction.spectralLabelRe`: the part `x` of a spectral label, from the values `u` and
  `v`.
* `AnalyticLFunction.spectralLabelIm`: the part `y` of a spectral label, from the values `u` and `v`
  and the imaginary parts.
* `AnalyticLFunction.SelbergData.labelμ`, `AnalyticLFunction.SelbergData.labelν`: the parameters of
  the factors `Γ_ℝ` and `Γ_ℂ` after combining pairs of factors `Γ_ℝ`.
* `AnalyticLFunction.SelbergData.spectralLabel`, `AnalyticLFunction.spectralLabel` (LMFDB
  `lfunction.spectral_label`): the spectral label.

## Main results

* `AnalyticLFunction.spectralLabelRe_zero_zero_zero_zero`: the knowl's example, `r0r0c0c0` is
  encoded `r0c0e2`.
* `AnalyticLFunction.spectralLabelIm_eq_zero_iff`: the part `y` is `0` exactly when all the
  parameters that it encodes are real.
* `AnalyticLFunction.spectralDecimal_eq_zero`: a number `t` with `0 ≤ t < 0.005` is written `0.00`.
* `AnalyticLFunction.spectralLabelIm_replicate_add_replicate`: the terms of the part `y` for the
  imaginary parts `-t` and `t` with the same real part, each with some multiplicity.
* `AnalyticLFunction.SelbergData.prod_labelμ_mul_prod_labelν`: combining factors does not change the
  gamma factor.
* `AnalyticLFunction.SelbergData.add_one_notMem_labelμ`: after combining factors, no two factors
  `Γ_ℝ(s + μ) Γ_ℝ(s + μ + 1)` are left.
* `AnalyticLFunction.SelbergData.natCast_floor_re_of_mem_labelμ` and
  `AnalyticLFunction.SelbergData.natCast_floor_two_mul_re_of_mem_labelν`: the values `u` and `v` are
  integers.
* `AnalyticLFunction.SelbergData.spectralLabelIm_eq_zero_iff`: the part `y` is `0` exactly when all
  the parameters `μⱼ` and `νₖ` of the functional equation are real.
* `AnalyticLFunction.spectralLabelRe_append_spectralLabelIm_maass`: the parameters `1 ± 9.53 i` of
  two factors `Γ_ℝ`, as for an odd Maass form such as the first Maass form of level `1`, are encoded
  `r1e2-c9.53`.
* `AnalyticLFunction.spectralLabelRe_append_spectralLabelIm_selfDual` and
  `AnalyticLFunction.spectralLabelRe_append_spectralLabelIm_notSelfDual`: two spectral labels of the
  LMFDB, `r0e4-c4.72c12.47` and `r0e4-p2.27m6.04m13.14p16.90`.
* `AnalyticLFunction.spectralLabel_zeta`: the spectral label of the Riemann zeta function is `r0-0`.

## References

* LMFDB knowl `lfunction.spectral_label`.
* https://github.com/edgarcosta/motivic-lfunctions, commit `f55827e`: `CCtuple`, `spectral_str` and
  `make_label` in `label.py` (lines 123–140 and 198–260), `prelabel` in `read_lfunctions.py` (lines
  754–845).
-/

open Prod

namespace AnalyticLFunction

variable (m us vs : Multiset ℕ) (u a b : ℕ) {K : Type*} [Field K] [LinearOrder K] [FloorRing K]
  (t : K) (rs cs : Multiset (ℕ × K)) (D : SelbergData) {s z : ℂ}

/-- The multiset `m` with each multiplicity divided by `n`, rounding down. -/
def spectralDivCount (n : ℕ) : Multiset ℕ :=
  m.dedup.bind fun a ↦ Multiset.replicate (m.count a / n) a

/-- The greatest common divisor of the multiplicities of the elements of `us` and of `vs`, the
largest `n` that shortens the part `x` of a spectral label by `e n`. -/
def spectralExponent : ℕ :=
  (us.toFinset.gcd us.count).gcd (vs.toFinset.gcd vs.count)

/-- The concatenation of the terms `r a`, or `c a`, for the elements `a` of `m` in increasing order,
where the string `l` is the letter `"r"`, or `"c"`. -/
def spectralTerms (l : String) : String :=
  String.join (m.sort.map fun a ↦ l ++ toString a)

/-- The **part `x` of a spectral label** (LMFDB `lfunction.spectral_label`) of a functional equation
with factors `Γ_ℝ(s + μ)` with `re μ = u` for `u` in `us` and factors `Γ_ℂ(s + ν)` with `2 re ν = v`
for `v` in `vs`: the terms `r u` in increasing order followed by the terms `c v` in increasing
order, and, when the greatest common divisor `n` of all the multiplicities exceeds `1`, the terms
with their multiplicities divided by `n` followed by `e n`. -/
def spectralLabelRe : String :=
  if 1 < spectralExponent us vs then
    spectralTerms (spectralDivCount us (spectralExponent us vs)) "r" ++
      spectralTerms (spectralDivCount vs (spectralExponent us vs)) "c" ++ "e" ++
      toString (spectralExponent us vs)
  else spectralTerms us "r" ++ spectralTerms vs "c"

/-- **The knowl's example**: `r0r0c0c0` is encoded `r0c0e2`. -/
lemma spectralLabelRe_zero_zero_zero_zero : spectralLabelRe {0, 0} {0, 0} = "r0c0e2" := by
  decide +kernel

/-- The key `(u, |t|, t)` by which the parameters `(u, t)` are sorted in a spectral label, in the
lexicographic order. -/
def spectralKey (x : ℕ × K) : ℕ ×ₗ K ×ₗ K :=
  toLex (x.1, toLex (|x.2|, x.2))

/-- The parameters `(u, t)` in the order of a spectral label: by increasing `u`, then by increasing
`|t|`, and then `-t` before `t`. -/
def spectralSort (xs : Multiset (ℕ × K)) : List (ℕ × K) :=
  (xs.map spectralKey).sort.map fun x ↦ ((ofLex x).1, (ofLex (ofLex x).2).2)

/-- A number `t ≥ 0` rounded to two decimals and written with two decimals, as `9.53` or `0.00`;
ties are rounded up. -/
def spectralDecimal : String :=
  toString ((round (100 * t)).toNat / 100) ++ "." ++
    (if (round (100 * t)).toNat % 100 < 10 then "0" else "") ++
    toString ((round (100 * t)).toNat % 100)

/-- The term of the part `y` of a spectral label for an imaginary part `t` on its own: `p0` if
`t = 0`, `p t` if `0 < t`, and `m |t|` if `t < 0`. -/
def spectralTermIm : String :=
  if t = 0 then "p0" else (if t < 0 then "m" else "p") ++ spectralDecimal |t|

/-- The terms of the part `y` of a spectral label for a sorted list of parameters `(u, t)`, with `t`
the imaginary part and `u` the value `re μ` or `2 re ν`: a parameter `(u, -t)` with `0 < t` that
stands just before `(u, t)` is written `c t` together with it, and any other one on its own. -/
def spectralTermsIm : List (ℕ × K) → String
  | [] => ""
  | [x] => spectralTermIm x.2
  | x :: y :: l =>
    if x.2 < 0 ∧ y = (x.1, -x.2) then "c" ++ spectralDecimal y.2 ++ spectralTermsIm l
    else spectralTermIm x.2 ++ spectralTermsIm (y :: l)

/-- The **part `y` of a spectral label** (LMFDB `lfunction.spectral_label`) of a functional equation
with factors `Γ_ℝ(s + μ)` with `(re μ, im μ)` in `rs` and factors `Γ_ℂ(s + ν)` with `(2 re ν, im ν)`
in `cs`: `0` if all the imaginary parts vanish, and otherwise the terms `spectralTermsIm` of the
sorted parameters of the factors `Γ_ℝ`, followed by those of the factors `Γ_ℂ`. -/
def spectralLabelIm : String :=
  if ∀ x ∈ rs + cs, x.2 = 0 then "0"
  else spectralTermsIm (spectralSort rs) ++ spectralTermsIm (spectralSort cs)

/-- **The part `y` of a spectral label is `0` exactly when all the parameters are real** (LMFDB
`lfunction.spectral_label`): otherwise it starts with a term of at least two characters. -/
lemma spectralLabelIm_eq_zero_iff : spectralLabelIm rs cs = "0" ↔ ∀ x ∈ rs + cs, x.2 = 0 := by
  have hs : "0".length = 1 ∧ "p0".length = 2 ∧ "p".length = 1 ∧ "m".length = 1 ∧ "c".length = 1 ∧
      ".".length = 1 := by
    decide
  have hlen {xs : Multiset (ℕ × K)} (hxs : xs ≠ 0) :
      1 < (spectralTermsIm (spectralSort xs)).length := by
    rcases h : spectralSort xs with _ | ⟨x, _ | ⟨y, l⟩⟩
    · exact absurd (by simpa [spectralSort] using congrArg List.length h) hxs
    all_goals grind [spectralTermsIm, spectralTermIm, spectralDecimal, String.length_append]
  rcases eq_or_ne (rs + cs) 0 with h | h
  · simp [spectralLabelIm, h]
  · grind [spectralLabelIm, String.length_append, add_eq_zero]

/-- The part `y` of a spectral label for lists of parameters, in a form that the kernel can evaluate
over `ℚ`. -/
lemma spectralLabelIm_coe (l l' : List (ℕ × K)) : spectralLabelIm (l : Multiset (ℕ × K)) l' =
    if ∀ x ∈ l ++ l', x.2 = 0 then "0"
    else spectralTermsIm (l.insertionSort (spectralKey · ≤ spectralKey ·)) ++
      spectralTermsIm (l'.insertionSort (spectralKey · ≤ spectralKey ·)) := by
  have h (l : List (ℕ × K)) :
      spectralSort (l : Multiset (ℕ × K)) = l.insertionSort (spectralKey · ≤ spectralKey ·) := by
    rw [spectralSort, Multiset.map_coe, Multiset.coe_sort, List.mergeSort_eq_insertionSort,
      ← l.map_insertionSort (spectralKey · ≤ spectralKey ·) _ _ fun _ _ _ _ ↦ .rfl, List.map_map]
    exact List.map_id _
  rw [spectralLabelIm, h, h]
  exact if_congr .rfl rfl rfl

variable {t} [IsStrictOrderedRing K] in
/-- **A number `t` with `0 ≤ t < 0.005` is written `0.00`**, so that `p0.00` and `m0.00` stand for
nonzero imaginary parts of absolute value less than `0.005` (LMFDB `lfunction.spectral_label`). -/
lemma spectralDecimal_eq_zero (h₀ : 0 ≤ t) (h : t < 1 / 200) : spectralDecimal t = "0.00" := by
  rw [spectralDecimal, round_eq_zero_iff.mpr ⟨by linarith, by linarith⟩]
  decide +kernel

variable {t} [IsStrictOrderedRing K] in
/-- **The terms for the imaginary parts `-t` and `t`** (LMFDB `lfunction.spectral_label`), where
`t > 0`: if there are only factors `Γ_ℝ(s + μ)`, all with the same `re μ`, of which `a + 1` have
`im μ = -t` and `b + 1` have `im μ = t`, then the part `y` consists of `a` terms `m t`, one term
`c t` and `b` terms `p t`, in this order. -/
lemma spectralLabelIm_replicate_add_replicate (ht : 0 < t) : spectralLabelIm
    (Multiset.replicate (a + 1) (u, -t) + Multiset.replicate (b + 1) (u, t)) 0 =
      String.join (List.replicate a ("m" ++ spectralDecimal t)) ++ ("c" ++ spectralDecimal t) ++
        String.join (List.replicate b ("p" ++ spectralDecimal t)) := by
  have h : spectralTermsIm (List.replicate b (u, t)) =
      String.join (List.replicate b ("p" ++ spectralDecimal t)) := by
    induction b with
    | zero => rfl
    | succ b ih =>
      cases b with grind [spectralTermsIm, spectralTermIm, String.join_cons, String.append_empty]
  have hs : (List.replicate (a + 1) (u, -t) ++ List.replicate (b + 1) (u, t)).Pairwise
      (spectralKey · ≤ spectralKey ·) := by
    simp [List.pairwise_append, spectralKey, Lex.toLex_le_toLex, (neg_lt_self ht).le]
  rw [← Multiset.coe_replicate, ← Multiset.coe_replicate, Multiset.coe_add, ← Multiset.coe_nil,
    spectralLabelIm_coe, ite_eq_right fun h₀ ↦ ht.ne' (h₀ (u, t) (by simp)), hs.insertionSort_eq]
  clear hs
  induction a with
  | zero => simp [List.replicate_succ, spectralTermsIm, ht, h]
  | succ a ih => grind [spectralTermsIm, spectralTermIm, String.join_cons]

namespace SelbergData

open scoped Classical in
/-- The parameters `μ = it` of the factors `Γ_ℝ(s + μ)` that are combined with a factor
`Γ_ℝ(s + μ + 1)` into `Γ_ℂ(s + μ)`, each with multiplicity `min (a, b)`, where `a` and `b` are the
multiplicities of `μ` and `μ + 1` among the parameters `μⱼ`. -/
noncomputable def pairedμ : Multiset ℂ :=
  ∑ z ∈ D.μ.toFinset with z.re = 0, Multiset.replicate (min (D.μ.count z) (D.μ.count (z + 1))) z

open scoped Classical in
/-- The parameters `μ` of the factors `Γ_ℝ(s + μ)` that remain after combining the pairs of factors
`Γ_ℝ(s + μ) Γ_ℝ(s + μ + 1)` into `Γ_ℂ(s + μ)`. -/
noncomputable def labelμ : Multiset ℂ :=
  D.μ - D.pairedμ - D.pairedμ.map (· + 1)

/-- The parameters `ν` of the factors `Γ_ℂ(s + ν)` after combining the pairs of factors
`Γ_ℝ(s + μ) Γ_ℝ(s + μ + 1)` into `Γ_ℂ(s + μ)`: those of the functional equation and the combined
ones. -/
noncomputable def labelν : Multiset ℂ :=
  D.ν + D.pairedμ

open scoped Classical in
lemma count_pairedμ (w : ℂ) :
    D.pairedμ.count w = if w.re = 0 then min (D.μ.count w) (D.μ.count (w + 1)) else 0 := by
  by_cases hw : w ∈ D.μ <;> simp [pairedμ, Multiset.count_sum', Multiset.count_replicate, hw]

lemma pairedμ_add_map_le : D.pairedμ + D.pairedμ.map (· + 1) ≤ D.μ := by
  classical
  rw [Multiset.le_iff_count]
  intro w
  have hmap : (D.pairedμ.map (· + 1)).count w = D.pairedμ.count (w - 1) := by
    simpa using Multiset.count_map_eq_count' (· + 1) D.pairedμ (add_left_injective 1) (w - 1)
  rw [Multiset.count_add, hmap, D.count_pairedμ, D.count_pairedμ, sub_add_cancel]
  split_ifs with h₁ h₂ h₂
  · simp [h₁] at h₂
  all_goals omega

lemma labelμ_add_pairedμ_add_map : D.labelμ + D.pairedμ + D.pairedμ.map (· + 1) = D.μ := by
  rw [labelμ, tsub_tsub, add_assoc, tsub_add_cancel_of_le D.pairedμ_add_map_le]

/-- **Combining factors does not change the gamma factor** (LMFDB `lfunction.spectral_label`): the
product of the factors `Γ_ℝ(s + μ)` for `μ` in `labelμ` and `Γ_ℂ(s + ν)` for `ν` in `labelν` is the
gamma factor `∏ⱼ Γ_ℝ(s + μⱼ) ∏ₖ Γ_ℂ(s + νₖ)`, by `Γ_ℝ(s + μ) Γ_ℝ(s + μ + 1) = Γ_ℂ(s + μ)`. -/
lemma prod_labelμ_mul_prod_labelν : (D.labelμ.map fun x ↦ Complex.Gammaℝ (s + x)).prod *
    (D.labelν.map fun x ↦ Complex.Gammaℂ (s + x)).prod = D.gammaFactor s := by
  simp [gammaFactor, ← D.labelμ_add_pairedμ_add_map, labelν, ← Complex.Gammaℝ_mul_Gammaℝ_add_one,
    add_assoc]
  ring1

lemma re_eq_zero_or_one_of_mem_labelμ (hz : z ∈ D.labelμ) : z.re = 0 ∨ z.re = 1 :=
  D.re_eq_zero_or_one_of_mem_μ z (Multiset.mem_of_le (tsub_le_self.trans tsub_le_self) hz)

/-- **Factors `Γ_ℝ` are combined as much as possible** (LMFDB `lfunction.spectral_label`): no pair
`Γ_ℝ(s + μ) Γ_ℝ(s + μ + 1)` remains. -/
lemma add_one_notMem_labelμ (hz : z ∈ D.labelμ) : z + 1 ∉ D.labelμ := by
  classical
  intro hz'
  have hre : z.re = 0 := by
    have h : (z + 1).re = z.re + 1 := by
      simp
    grind [re_eq_zero_or_one_of_mem_labelμ]
  have hmap : (D.pairedμ.map (· + 1)).count (z + 1) = D.pairedμ.count z :=
    Multiset.count_map_eq_count' (· + 1) D.pairedμ (add_left_injective 1) z
  have hpair : D.pairedμ.count z = min (D.μ.count z) (D.μ.count (z + 1)) := by
    rw [D.count_pairedμ, ite_eq_left hre]
  have h₀ : 0 < D.labelμ.count z := Multiset.count_pos.mpr hz
  have h₁ : 0 < D.labelμ.count (z + 1) := Multiset.count_pos.mpr hz'
  rw [labelμ, Multiset.count_sub, Multiset.count_sub] at h₀ h₁
  omega

/-- **The values `u = re μ` of a spectral label are integers** (LMFDB `lfunction.spectral_label`),
so that the natural numbers in the label are these values. -/
lemma natCast_floor_re_of_mem_labelμ (hz : z ∈ D.labelμ) : (⌊z.re⌋₊ : ℝ) = z.re := by
  rcases D.re_eq_zero_or_one_of_mem_labelμ hz with h | h <;> simp [h]

/-- **The values `v = 2 re ν` of a spectral label are integers** (LMFDB `lfunction.spectral_label`),
so that the natural numbers in the label are these values. -/
lemma natCast_floor_two_mul_re_of_mem_labelν (hz : z ∈ D.labelν) :
    (⌊2 * z.re⌋₊ : ℝ) = 2 * z.re := by
  classical
  rcases Multiset.mem_add.mp hz with hz | hz
  · rcases D.exists_two_mul_re_eq_of_mem_ν z hz with ⟨k, -, h⟩
    simp [h]
  · have h₀ : 0 < D.pairedμ.count z := Multiset.count_pos.mpr hz
    have h : z.re = 0 := by
      grind [count_pairedμ]
    simp [h]

/-- The **spectral label** `x-y` (LMFDB `lfunction.spectral_label`) of Selberg data: after combining
factors `Γ_ℝ(s + μ) Γ_ℝ(s + μ + 1)` into `Γ_ℂ(s + μ)` (`labelμ`, `labelν`), the part `x`
(`spectralLabelRe`) of the values `re μ` and `2 re ν` and the part `y` (`spectralLabelIm`) of the
imaginary parts. -/
noncomputable def spectralLabel : String :=
  spectralLabelRe (D.labelμ.map fun z ↦ ⌊z.re⌋₊) (D.labelν.map fun z ↦ ⌊2 * z.re⌋₊) ++ "-" ++
    spectralLabelIm (D.labelμ.map fun z ↦ (⌊z.re⌋₊, z.im))
      (D.labelν.map fun z ↦ (⌊2 * z.re⌋₊, z.im))

/-- **The part `y` of the spectral label of Selberg data is `0` exactly when all the parameters `μⱼ`
and `νₖ` are real** (LMFDB `lfunction.spectral_label`). -/
lemma spectralLabelIm_eq_zero_iff : spectralLabelIm (D.labelμ.map fun z ↦ (⌊z.re⌋₊, z.im))
    (D.labelν.map fun z ↦ (⌊2 * z.re⌋₊, z.im)) = "0" ↔ ∀ z ∈ D.μ + D.ν, z.im = 0 := by
  rw [AnalyticLFunction.spectralLabelIm_eq_zero_iff, ← D.labelμ_add_pairedμ_add_map, labelν]
  simp [or_imp, forall_and]
  tauto

end SelbergData

/-- The **spectral label** `x-y` (LMFDB `lfunction.spectral_label`) of an analytic L-function, the
spectral label of its Selberg data. -/
noncomputable def spectralLabel (L : AnalyticLFunction) : String :=
  L.selbergData.spectralLabel

/-- **An example with complex parameters**: the gamma factor
`Γ_ℝ(s + 1 + 9.53 i) Γ_ℝ(s + 1 - 9.53 i)` of an odd Maass form of spectral parameter `9.53`, with
the parameters `μ = 1 ± 9.53 i`, is encoded `r1e2-c9.53`. The first Maass form of level `1` is odd,
of spectral parameter `9.5336…`, so that the knowl's rules give its L-function the same spectral
label. -/
lemma spectralLabelRe_append_spectralLabelIm_maass : spectralLabelRe {1, 1} 0 ++ "-" ++
    spectralLabelIm {(1, (953 / 100 : ℝ)), (1, -(953 / 100))} 0 = "r1e2-c9.53" := by
  have hdec : spectralDecimal (953 / 100 : ℝ) = "9.53" := by
    have h : round (100 * (953 / 100 : ℝ)) = 953 := by
      norm_num
    rw [spectralDecimal, h]
    decide +kernel
  have hIm : spectralLabelIm {(1, (953 / 100 : ℝ)), (1, -(953 / 100))} 0 = "c9.53" := by
    rw [Multiset.pair_comm]
    refine (spectralLabelIm_replicate_add_replicate 1 0 0 (by norm_num)).trans ?_
    rw [hdec]
    decide +kernel
  rw [hIm]
  decide +kernel

/-- **A spectral label of the LMFDB with conjugate parameters**: the four parameters
`±4.72095103638 i` and `±12.46875226152 i` of factors `Γ_ℝ`, as the LMFDB gives them for its
self-dual L-function `4-1-1.1-r0e4-c4.72c12.47-0`, are encoded `r0e4-c4.72c12.47`. -/
lemma spectralLabelRe_append_spectralLabelIm_selfDual : spectralLabelRe {0, 0, 0, 0} 0 ++ "-" ++
    spectralLabelIm {(0, (12.46875226152 : ℚ)), (0, 4.72095103638), (0, -12.46875226152),
      (0, -4.72095103638)} 0 = "r0e4-c4.72c12.47" :=
  (congrArg _ (spectralLabelIm_coe [_, _, _, _] [])).trans (by decide +kernel)

/-- **A spectral label of the LMFDB without conjugate parameters**: the four parameters
`16.89972715592 i`, `2.27258771492 i`, `-6.03583588968 i` and `-13.13647898116 i` of factors `Γ_ℝ`,
as the LMFDB gives them for its L-function `4-1-1.1-r0e4-p2.27m6.04m13.14p16.90-0`, which is not
self-dual, are encoded `r0e4-p2.27m6.04m13.14p16.90`. -/
lemma spectralLabelRe_append_spectralLabelIm_notSelfDual : spectralLabelRe {0, 0, 0, 0} 0 ++ "-" ++
    spectralLabelIm {(0, (16.89972715592 : ℚ)), (0, 2.27258771492), (0, -6.03583588968),
      (0, -13.13647898116)} 0 = "r0e4-p2.27m6.04m13.14p16.90" :=
  (congrArg _ (spectralLabelIm_coe [_, _, _, _] [])).trans (by decide +kernel)

/-- **The spectral label of the Riemann zeta function is `r0-0`**, as in its LMFDB label
`1-1-1.1-r0-0-0`: its only factor is `Γ_ℝ(s)`. -/
lemma spectralLabel_zeta : zeta.spectralLabel = "r0-0" := by
  have h : zeta.selbergData.pairedμ = 0 := by
    simp [SelbergData.pairedμ, zeta]
  have hx : spectralLabelRe {0} 0 = "r0" := by
    decide +kernel
  simp only [spectralLabel, SelbergData.spectralLabel, SelbergData.labelμ, SelbergData.labelν, h]
  simp [zeta, spectralLabelIm, hx]

end AnalyticLFunction
