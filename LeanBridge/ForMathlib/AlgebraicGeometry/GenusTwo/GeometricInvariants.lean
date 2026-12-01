import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.IgusaInvariants
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.IsomorphicEquations
import TauCeti.Data.Fintype.Fiber

/-!
# Geometric invariants of genus two curves

The Igusa–Clebsch invariants `I₂, I₄, I₆, I₁₀`, the Igusa invariants `J₂, …, J₁₀` and the
G2-invariants `g₁, g₂, g₃` of a genus two curve are invariants of its geometric isomorphism class
(LMFDB `g2c.geometric_invariants`). If two genus two Weierstrass equations over a field `K` of
characteristic not two define curves that become isomorphic over a field `L` containing `K`, such
as an algebraic closure of `K`, then their Igusa–Clebsch invariants, read in `L` through any
`K`-embeddings of the splitting fields where they are defined, satisfy `I₂ₖ' = λᵏ I₂ₖ` for some
`λ ≠ 0`: they are equivalent under the action of weights `1, 2, 3, 5` that defines weighted
projective space. The same holds for the Igusa invariants, of weights `1, …, 5`, and the
G2-invariants are equal. When `L` is algebraically closed, such embeddings exist
(`IsAlgClosed.lift`).

The proof rests on the covariance of the orbit sums that define the Igusa–Clebsch invariants. Write
a binary sextic as the product `∏ (zᵢ x - xᵢ z)` of six linear forms, with roots `(xᵢ : zᵢ)` and
brackets `(ij) = xᵢ zⱼ - xⱼ zᵢ`. Each `I₂ₖ` sums, over the `S₆`-orbit of a `k`-regular graph with
`3k` edges, the products of the squared brackets along the edges. Hence:

* `I₂ₖ` does not depend on the factorisation into linear forms. Two factorisations of the same
  sextic differ by a permutation of the forms and by scalars `cᵢ` with `∏ cᵢ = 1`, and scaling the
  forms by `cᵢ` multiplies each product by `(∏ cᵢ)^(2k)`, as every vertex lies on `k` edges.
* Multiplying the sextic by `μ` multiplies `I₂ₖ` by `μ^(2k)`, and the substitution
  `(x, z) ↦ (ax + bz, cx + dz)` multiplies each bracket by `ad - bc`, hence `I₂ₖ` by
  `(ad - bc)^(6k)`.

Two equations whose curves become isomorphic over `L` are related over `L` by a change of variables
`x = (aX + b) / (cX + d)`, `y = (eY + t(X)) / (cX + d)³`
(`HyperellipticEquation.exists_changeOfVariables_of_algEquiv`), which turns the sextic `4f + h²`
into `e⁻²` times its substitution by `(a, b, c, d)`, so that `λ = e⁻⁴ (ad - bc)⁶`.

This is invariance only: that the invariants determine the geometric isomorphism class (Igusa's
theorem) is a different statement, and that `I₁₀` is the discriminant, so that the invariants are
never all zero and define points of weighted projective space, is not proved here. As for the
discriminant (LMFDB `g2c.discriminant`), genus two curves are given by Weierstrass equations over a
field of characteristic not two, and two equations define the same curve when their function fields
are isomorphic, so that two curves over `K` have the same geometric isomorphism class when the
function fields of their base changes to an algebraic closure are isomorphic. The Igusa invariants
divide by `2` and `3`, so they are only meaningful away from characteristics `2` and `3`, as for the
LMFDB's curves over `ℚ`.

## Main definitions

* `Polynomial.binaryRootForm`: the linear form `q₂ X - q₁` of a root `(q₁ : q₂)` of a binary form.
* `Polynomial.binaryRootComp`: the root of `F(ax + bz, cx + dz)` matching a root of a binary form
  `F`.

## Main results

* `Polynomial.sexticOrbitSum_igusaClebschGraph_eq_of_prod_eq`: the orbit sums of the Igusa–Clebsch
  invariants do not depend on the factorisation of the sextic into linear forms.
* `Polynomial.sexticOrbitSum_igusaClebschGraph_eq_of_prod_eq_binaryComp`: their covariance
  `I₂ₖ(μ F(ax + bz, cx + dz)) = μ^(2k) (ad - bc)^(6k) I₂ₖ(F)`, for factorisations into linear forms.
* `Polynomial.igusaClebsch_eq_of_map_eq`: the covariance of the Igusa–Clebsch invariants of two
  polynomials over `K` whose images in `L` are related by such a substitution.
* `HyperellipticEquation.exists_igusaClebsch_eq_of_algEquiv` (LMFDB `g2c.geometric_invariants`):
  the Igusa–Clebsch invariants are weighted projective invariants of the geometric isomorphism
  class.
* `HyperellipticEquation.exists_igusa_eq_of_algEquiv` (LMFDB `g2c.geometric_invariants`): so are
  the Igusa invariants.
* `HyperellipticEquation.g2Invariants_eq_of_algEquiv` (LMFDB `g2c.geometric_invariants`): the
  G2-invariants are absolute invariants of the geometric isomorphism class.

## References

* J.-I. Igusa, *Arithmetic variety of moduli for genus two*, Ann. of Math. 72 (1960), 612–649.
-/

open Finset Polynomial

namespace Polynomial

variable {L L' M F : Type*} [Field L] [Field L'] [CommMonoid M] [FunLike F L L']
  [RingHomClass F L L'] (f : F) (w : Fin 6 → M) (t : Fin 6 → L) {a b c d u : L} {q : L × L}
  {r s : Fin 6 → L × L} (e : Sym2 (Fin 6)) {G : Finset (Sym2 (Fin 6))} (k : Fin 4)

variable (q) in
/-- The **linear form** `q₂ X - q₁` of a root `q = (q₁ : q₂)` of a binary form: the binary linear
form `q₂ x - q₁ z` at `z = 1`. A binary form with roots `(xᵢ : zᵢ)` is, up to a scalar, the product
of the binary linear forms `zᵢ x - xᵢ z` of its roots. -/
noncomputable def binaryRootForm : L[X] :=
  C q.2 * X - C q.1

variable (a b c d q) in
/-- The root `(d q₁ - b q₂ : a q₂ - c q₁)` of the binary form `F(ax + bz, cx + dz)` matching a root
`q = (q₁ : q₂)` of a binary form `F`: the substitution `(x, z) ↦ (ax + bz, cx + dz)` turns the
linear form `q₂ x - q₁ z` of `q` into the linear form of this root. -/
def binaryRootComp : L × L :=
  (d * q.1 - b * q.2, a * q.2 - c * q.1)

variable (q) in
open scoped Classical in
/-- The point `q₁ / q₂` of the projective line over `L`, as an element of `Option L` with `none` at
infinity, of a root `q = (q₁ : q₂)` of a binary form. -/
private noncomputable def binaryRootPoint : Option L :=
  if q.2 = 0 then none else some (q.1 / q.2)

lemma binaryRootForm_smul (μ : L) : binaryRootForm (μ • q) = C μ * binaryRootForm q := by
  rw [binaryRootForm, binaryRootForm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, C_mul,
    C_mul]
  ring1

lemma natDegree_binaryRootForm_le : (binaryRootForm q).natDegree ≤ 1 := by
  rw [binaryRootForm]
  compute_degree

lemma binaryRootForm_map (φ : L →+* L') :
    (binaryRootForm q).map φ = binaryRootForm (φ q.1, φ q.2) := by
  simp [binaryRootForm]

lemma binaryComp_binaryRootForm :
    (binaryRootForm q).binaryComp 1 a b c d = binaryRootForm (binaryRootComp a b c d q) := by
  rw [binaryRootForm, sub_eq_add_neg, ← C_neg, binaryComp_C_mul_X_add_C, binaryRootForm,
    binaryRootComp]
  simp only [map_add, map_mul, map_neg, map_sub]
  ring1

lemma binaryRootForm_ne_zero (hq : q ≠ 0) : binaryRootForm q ≠ 0 := fun h ↦
  hq (Prod.ext (by simpa [binaryRootForm] using congrArg (·.coeff 0) h)
    (by simpa [binaryRootForm] using congrArg (·.coeff 1) h))

lemma binaryRootComp_ne_zero (hdet : a * d - b * c ≠ 0) (hq : q ≠ 0) :
    binaryRootComp a b c d q ≠ 0 := by
  intro h
  have h₁ : d * q.1 - b * q.2 = 0 := congrArg Prod.fst h
  have h₂ : a * q.2 - c * q.1 = 0 := congrArg Prod.snd h
  have h₃ : (a * d - b * c) * q.1 = 0 := by
    linear_combination a * h₁ + b * h₂
  have h₄ : (a * d - b * c) * q.2 = 0 := by
    linear_combination c * h₁ + d * h₂
  exact hq (Prod.ext ((mul_eq_zero.mp h₃).resolve_left hdet)
    ((mul_eq_zero.mp h₄).resolve_left hdet))

private lemma map_pair_ne_zero (hq : q ≠ 0) : (f q.1, f q.2) ≠ 0 := fun h ↦
  hq (Prod.ext ((map_eq_zero f).mp (congrArg Prod.fst h))
    ((map_eq_zero f).mp (congrArg Prod.snd h)))

private lemma binaryRootPoint_eq_none_iff : binaryRootPoint q = none ↔ q.2 = 0 := by
  rw [binaryRootPoint]
  split_ifs with h <;> simp [h]

variable [DecidableEq L] in
private lemma count_roots_binaryRootForm (x : L) :
    (binaryRootForm q).roots.count x = if binaryRootPoint q = some x then 1 else 0 := by
  by_cases hq : q.2 = 0
  · simp [binaryRootPoint, hq, binaryRootForm]
  · rw [binaryRootForm, roots_C_mul_X_sub_C _ hq, inv_mul_eq_div, Multiset.count_singleton]
    simp [binaryRootPoint, hq, eq_comm]

variable [DecidableEq L] in
private lemma natDegree_binaryRootForm :
    (binaryRootForm q).natDegree = if q.2 = 0 then 0 else 1 := by
  split_ifs with hq
  · rw [binaryRootForm, hq, C_0, zero_mul, zero_sub, natDegree_neg, natDegree_C]
  · rw [binaryRootForm, natDegree_sub_C, natDegree_C_mul_X _ hq]

variable [DecidableEq L] in
private lemma count_roots_prod_binaryRootForm (hr : ∀ i, r i ≠ 0) (x : L) :
    (∏ i, binaryRootForm (r i)).roots.count x = #{i | binaryRootPoint (r i) = some x} := by
  rw [roots_prod _ _ (prod_ne_zero_iff.mpr fun i _ ↦ binaryRootForm_ne_zero (hr i)),
    Multiset.count_bind, card_filter]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun i _ ↦ count_roots_binaryRootForm x)

variable [DecidableEq L] in
private lemma natDegree_prod_binaryRootForm (hr : ∀ i, r i ≠ 0) :
    (∏ i, binaryRootForm (r i)).natDegree = #{i | (r i).2 ≠ 0} := by
  rw [natDegree_prod _ _ fun i _ ↦ binaryRootForm_ne_zero (hr i), card_filter]
  exact sum_congr rfl fun i _ ↦ by rw [natDegree_binaryRootForm, ite_not]

private lemma exists_eq_smul_of_binaryRootPoint_eq {q' : L × L} (hq : q ≠ 0)
    (h : binaryRootPoint q' = binaryRootPoint q) : ∃ μ : L, q' = μ • q := by
  by_cases hz : q.2 = 0
  · have hz' : q'.2 = 0 :=
      binaryRootPoint_eq_none_iff.mp (h.trans (binaryRootPoint_eq_none_iff.mpr hz))
    have hx : q.1 ≠ 0 := fun hx ↦ hq (Prod.ext hx hz)
    refine ⟨q'.1 / q.1, Prod.ext ?_ ?_⟩
    · rw [Prod.smul_fst, smul_eq_mul, div_mul_cancel₀ _ hx]
    · rw [Prod.smul_snd, smul_eq_mul, hz, hz', mul_zero]
  · have hz' : q'.2 ≠ 0 := fun hz' ↦
      hz (binaryRootPoint_eq_none_iff.mp (h.symm.trans (binaryRootPoint_eq_none_iff.mpr hz')))
    have hxz : q'.1 / q'.2 = q.1 / q.2 := by
      simpa [binaryRootPoint, hz, hz'] using h
    rw [div_eq_div_iff hz' hz] at hxz
    refine ⟨q'.2 / q.2, Prod.ext ?_ ?_⟩
    · rw [Prod.smul_fst, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hz]
      linear_combination hxz
    · rw [Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ hz]

private lemma exists_perm_smul_of_prod_binaryRootForm_eq (hr : ∀ i, r i ≠ 0) (hs : ∀ i, s i ≠ 0)
    (h : ∏ i, binaryRootForm (s i) = C u * ∏ i, binaryRootForm (r i)) :
    ∃ (σ : Equiv.Perm (Fin 6)) (μ : Fin 6 → L), (∀ i, s (σ i) = μ i • r i) ∧ ∏ i, μ i = u := by
  classical
  have hP : ∏ i, binaryRootForm (r i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ binaryRootForm_ne_zero (hr i)
  have hu : u ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at h
    exact prod_ne_zero_iff.mpr (fun i _ ↦ binaryRootForm_ne_zero (hs i)) h
  have hocc (y : Option L) :
      Function.occCount (binaryRootPoint ∘ r) y = Function.occCount (binaryRootPoint ∘ s) y := by
    rw [Function.occCount_eq_card_filter, Function.occCount_eq_card_filter]
    rcases y with _ | x
    · have hn (v : Fin 6 → L × L) : #{i | (binaryRootPoint ∘ v) i = none} = #{i | (v i).2 = 0} :=
        congrArg card (filter_congr fun i _ ↦ binaryRootPoint_eq_none_iff)
      have hdeg : #{i | (r i).2 ≠ 0} = #{i | (s i).2 ≠ 0} := by
        rw [← natDegree_prod_binaryRootForm hr, ← natDegree_prod_binaryRootForm hs, h,
          natDegree_C_mul hu]
      have hr' : #{i | (r i).2 = 0} + #{i | (r i).2 ≠ 0} = #(univ : Finset (Fin 6)) :=
        card_filter_add_card_filter_not _
      have hs' : #{i | (s i).2 = 0} + #{i | (s i).2 ≠ 0} = #(univ : Finset (Fin 6)) :=
        card_filter_add_card_filter_not _
      rw [hn, hn]
      omega
    · simp only [Function.comp_apply]
      rw [← count_roots_prod_binaryRootForm hr, ← count_roots_prod_binaryRootForm hs, h,
        roots_C_mul _ hu]
  rcases Function.exists_perm_of_occCount_eq hocc with ⟨σ, hσ⟩
  choose μ hμ using fun i ↦ exists_eq_smul_of_binaryRootPoint_eq (hr i) (congrFun hσ i)
  refine ⟨σ, μ, hμ, C_injective <| mul_right_cancel₀ hP ?_⟩
  rw [← h, ← Equiv.prod_comp σ fun i ↦ binaryRootForm (s i), map_prod, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by rw [hμ, binaryRootForm_smul]

variable {e} in
private lemma lift_mul_eq_prod_pow (he : ¬e.IsDiag) :
    Sym2.lift ⟨fun i j ↦ w i * w j, fun _ _ ↦ mul_comm _ _⟩ e =
      ∏ i, w i ^ if i ∈ e then 1 else 0 := by
  induction e using Sym2.ind with
  | h x y =>
    have hxy : x ≠ y := fun h ↦ he (Sym2.mk_isDiag_iff.mpr h)
    have hite (i : Fin 6) :
        (if i ∈ s(x, y) then 1 else 0) = (if x = i then 1 else 0) + if y = i then 1 else 0 := by
      by_cases hx : x = i <;> by_cases hy : y = i <;> simp_all [eq_comm]
    simp only [Sym2.lift_mk, hite, pow_add, prod_mul_distrib, prod_pow_boole, mem_univ, ite_true]

private lemma prod_lift_mul_eq_prod_pow (hG : ∀ e ∈ G, ¬e.IsDiag) :
    ∏ e ∈ G, Sym2.lift ⟨fun i j ↦ w i * w j, fun _ _ ↦ mul_comm _ _⟩ e =
      ∏ i, w i ^ #{e ∈ G | i ∈ e} := by
  induction G using Finset.induction_on with
  | empty => simp
  | @insert e G he ih =>
    have hdeg (i : Fin 6) :
        #{e' ∈ insert e G | i ∈ e'} = (if i ∈ e then 1 else 0) + #{e' ∈ G | i ∈ e'} := by
      rw [filter_insert]
      split_ifs with hi
      · rw [card_insert_of_notMem fun h ↦ he (mem_filter.mp h).1, add_comm]
      · rw [zero_add]
    rw [prod_insert he, ih fun e' he' ↦ hG e' (mem_insert_of_mem he'),
      lift_mul_eq_prod_pow w (hG e (mem_insert_self e G))]
    simp only [hdeg, pow_add, prod_mul_distrib]

private lemma prod_lift_mul_igusaClebschGraph :
    ∏ e ∈ igusaClebschGraph k, Sym2.lift ⟨fun i j ↦ w i * w j, fun _ _ ↦ mul_comm _ _⟩ e =
      (∏ i, w i) ^ ![1, 2, 3, 5] k := by
  have hdiag : ∀ k : Fin 4, ∀ e ∈ igusaClebschGraph k, ¬e.IsDiag := by
    decide
  have hdeg : ∀ k : Fin 4, ∀ i : Fin 6, #{e ∈ igusaClebschGraph k | i ∈ e} = ![1, 2, 3, 5] k := by
    decide
  rw [prod_lift_mul_eq_prod_pow w (hdiag k), ← prod_pow]
  exact prod_congr rfl fun i _ ↦ by rw [hdeg k i]

variable {k} in
private lemma prod_lift_mul_of_mem_sexticOrbit {H : Finset (Sym2 (Fin 6))}
    (hH : H ∈ sexticOrbit (igusaClebschGraph k)) :
    ∏ e ∈ H, Sym2.lift ⟨fun i j ↦ w i * w j, fun _ _ ↦ mul_comm _ _⟩ e =
      (∏ i, w i) ^ ![1, 2, 3, 5] k := by
  rcases mem_image.mp hH with ⟨σ, -, rfl⟩
  rw [prod_image fun _ _ _ _ h ↦ Sym2.map.injective σ.injective h, ← Equiv.prod_comp σ w]
  exact (prod_congr rfl fun e _ ↦ Sym2.ind (fun _ _ ↦ rfl) e).trans
    (prod_lift_mul_igusaClebschGraph (w ∘ σ) k)

variable (r) in
lemma sexticBracketSq_smul : sexticBracketSq (fun i ↦ t i • r i) e =
    Sym2.lift ⟨fun i j ↦ t i ^ 2 * t j ^ 2, fun _ _ ↦ mul_comm _ _⟩ e * sexticBracketSq r e := by
  induction e using Sym2.ind with
  | h i j =>
    simp only [sexticBracketSq, Sym2.lift_mk, Prod.smul_fst, Prod.smul_snd]
    ring1

variable (r) in
lemma sexticOrbitSum_smul : sexticOrbitSum (fun i ↦ t i • r i) (igusaClebschGraph k) =
    (∏ i, t i) ^ (2 * ![1, 2, 3, 5] k) * sexticOrbitSum r (igusaClebschGraph k) := by
  rw [sexticOrbitSum, sexticOrbitSum, mul_sum]
  refine sum_congr rfl fun H hH ↦ ?_
  rw [prod_congr rfl fun e _ ↦ sexticBracketSq_smul t r e, prod_mul_distrib,
    prod_lift_mul_of_mem_sexticOrbit (fun i ↦ t i ^ 2) hH, prod_pow, ← pow_mul]

variable (r) in
lemma sexticBracketSq_binaryRootComp : sexticBracketSq (fun i ↦ binaryRootComp a b c d (r i)) e =
    (a * d - b * c) ^ 2 * sexticBracketSq r e := by
  induction e using Sym2.ind with
  | h i j =>
    simp only [sexticBracketSq, Sym2.lift_mk, binaryRootComp]
    ring1

variable (r) in
lemma sexticOrbitSum_binaryRootComp :
    sexticOrbitSum (fun i ↦ binaryRootComp a b c d (r i)) (igusaClebschGraph k) =
      (a * d - b * c) ^ (6 * ![1, 2, 3, 5] k) * sexticOrbitSum r (igusaClebschGraph k) := by
  have hcard : ∀ k : Fin 4, 2 * #(igusaClebschGraph k) = 6 * ![1, 2, 3, 5] k := by
    decide
  rw [sexticOrbitSum, sexticOrbitSum, mul_sum]
  refine sum_congr rfl fun H hH ↦ ?_
  rcases mem_image.mp hH with ⟨σ, -, rfl⟩
  rw [prod_congr rfl fun e _ ↦ sexticBracketSq_binaryRootComp r e, prod_mul_distrib, prod_const,
    card_image_of_injective _ (Sym2.map.injective σ.injective), ← pow_mul, hcard k]

/-- **The orbit sums of the Igusa–Clebsch invariants do not depend on the factorisation**: if two
families `r` and `s` of nonzero roots `(xᵢ : zᵢ)` have products of linear forms `∏ (zᵢ X - xᵢ)` that
differ by a factor `u`, then the orbit sum of the graph of `I₂ₖ` is multiplied by `u^(2k)`. The two
families differ by a permutation and by scalars `μᵢ` with `∏ μᵢ = u`, and every vertex of the graph
lies on `k` edges. -/
lemma sexticOrbitSum_igusaClebschGraph_eq_of_prod_eq (hr : ∀ i, r i ≠ 0) (hs : ∀ i, s i ≠ 0)
    (h : ∏ i, binaryRootForm (s i) = C u * ∏ i, binaryRootForm (r i)) :
    sexticOrbitSum s (igusaClebschGraph k) =
      u ^ (2 * ![1, 2, 3, 5] k) * sexticOrbitSum r (igusaClebschGraph k) := by
  rcases exists_perm_smul_of_prod_binaryRootForm_eq hr hs h with ⟨σ, μ, hμ, rfl⟩
  rw [← sexticOrbitSum_comp s _ σ, ← sexticOrbitSum_smul]
  congr 1
  funext i
  exact hμ i

/-- **Covariance of the orbit sums of the Igusa–Clebsch invariants**: if the product of the linear
forms of a family `s` of nonzero roots is `u` times the substitution of `(ax + bz, cx + dz)` in the
binary sextic with roots `r`, with `ad - bc ≠ 0`, then the orbit sum of the graph of `I₂ₖ` is
multiplied by `(u² (ad - bc)⁶)^k`: each bracket is multiplied by `ad - bc`. -/
lemma sexticOrbitSum_igusaClebschGraph_eq_of_prod_eq_binaryComp (hr : ∀ i, r i ≠ 0)
    (hs : ∀ i, s i ≠ 0) (hdet : a * d - b * c ≠ 0)
    (h : ∏ i, binaryRootForm (s i) = C u * (∏ i, binaryRootForm (r i)).binaryComp 6 a b c d) :
    sexticOrbitSum s (igusaClebschGraph k) =
      (u ^ 2 * (a * d - b * c) ^ 6) ^ ![1, 2, 3, 5] k * sexticOrbitSum r (igusaClebschGraph k) := by
  have hr' (i : Fin 6) : binaryRootComp a b c d (r i) ≠ 0 :=
    binaryRootComp_ne_zero hdet (hr i)
  rw [binaryComp_prod _ fun i ↦ natDegree_binaryRootForm_le] at h
  simp only [binaryComp_binaryRootForm] at h
  rw [sexticOrbitSum_igusaClebschGraph_eq_of_prod_eq k hr' hs h, sexticOrbitSum_binaryRootComp,
    mul_pow, ← pow_mul, ← pow_mul, mul_assoc]

variable (r G) in
lemma map_sexticOrbitSum :
    f (sexticOrbitSum r G) = sexticOrbitSum (fun i ↦ (f (r i).1, f (r i).2)) G := by
  rw [sexticOrbitSum, sexticOrbitSum, map_sum]
  refine sum_congr rfl fun H _ ↦ ?_
  rw [map_prod]
  refine prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | h i j => simp [sexticBracketSq]

variable {K : Type*} [Field K] {p p' : K[X]}

lemma sexticRoots_ne_zero (hp : p ≠ 0) (i : Fin 6) : p.sexticRoots i ≠ 0 := by
  rw [sexticRoots]
  split_ifs <;> simp [hp]

lemma prod_binaryRootForm_sexticRoots (hp : p.natDegree ≤ 6) :
    ∏ i, binaryRootForm (p.sexticRoots i) =
      C ((-1) ^ (6 - p.natDegree)) * p.map (algebraMap K p.SplittingField) := by
  have hs : (p.map (algebraMap K p.SplittingField)).Splits := SplittingField.splits p
  have hl : (p.map (algebraMap K p.SplittingField)).roots.toList.length = p.natDegree := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots, natDegree_map]
  conv_rhs => rw [hs.eq_prod_roots, leadingCoeff_map,
    ← Multiset.coe_toList (p.map (algebraMap K p.SplittingField)).roots, Multiset.map_coe,
    Multiset.prod_coe]
  simp only [sexticRoots, binaryRootForm_smul]
  generalize (p.map (algebraMap K p.SplittingField)).roots.toList = l at hl ⊢
  have h6 : ∏ i : Fin 6, (if (i : ℕ) < p.natDegree then X - C (l.getD i 0) else -1) =
      (l.map fun x ↦ X - C x).prod * (-1) ^ (6 - p.natDegree) := by
    refine (Fin.prod_univ_eq_prod_range
      (fun n ↦ if n < p.natDegree then X - C (l.getD n 0) else -1) 6).trans ?_
    rw [← prod_range_mul_prod_Ico _ hp, prod_congr rfl fun n hn ↦ ite_eq_left (mem_range.mp hn),
      prod_congr rfl fun n hn ↦ ite_eq_right (not_lt.mpr (mem_Ico.mp hn).1), prod_const,
      Nat.card_Ico, ← hl, prod_range]
    congr 1
    refine (prod_congr rfl fun i _ ↦ ?_).trans (Fin.prod_univ_fun_getElem l _)
    simp
  have hform (i : Fin 6) :
      binaryRootForm (if (i : ℕ) < p.natDegree then (l.getD i 0, 1) else (1, 0)) =
        if (i : ℕ) < p.natDegree then X - C (l.getD i 0) else -1 := by
    split_ifs <;> simp [binaryRootForm]
  rw [prod_mul_distrib, ← map_prod, Fintype.prod_ite_eq', prod_congr rfl fun i _ ↦ hform i, h6,
    map_pow, map_neg, map_one]
  ring1

variable [Algebra K L] (φ : p.SplittingField →ₐ[K] L)

lemma prod_binaryRootForm_algHom_sexticRoots (hp : p.natDegree ≤ 6) :
    ∏ i, binaryRootForm (φ (p.sexticRoots i).1, φ (p.sexticRoots i).2) =
      C ((-1) ^ (6 - p.natDegree)) * p.map (algebraMap K L) := by
  have h : (∏ i, binaryRootForm (p.sexticRoots i)).map (φ : p.SplittingField →+* L) =
      (C ((-1) ^ (6 - p.natDegree)) * p.map (algebraMap K p.SplittingField)).map
        (φ : p.SplittingField →+* L) := by
    rw [prod_binaryRootForm_sexticRoots hp]
  rw [Polynomial.map_prod, Polynomial.map_mul, map_C, map_pow, map_neg, map_one,
    Polynomial.map_map, AlgHom.comp_algebraMap] at h
  simp only [binaryRootForm_map] at h
  exact h

/-- **Covariance of the Igusa–Clebsch invariants**: if two polynomials `p` and `p'` over `K`,
nonzero of degree at most `6`, have images in a field `L` related by `p' = v p(aX + b, cX + d)` as
binary sextics, with `ad - bc ≠ 0`, then their Igusa–Clebsch invariants, read in `L` through any
`K`-embeddings of their splitting fields, satisfy `I₂ₖ(p') = (v² (ad - bc)⁶)^k I₂ₖ(p)`. -/
lemma igusaClebsch_eq_of_map_eq (hp : p ≠ 0) (hp6 : p.natDegree ≤ 6) (hp' : p' ≠ 0)
    (hp'6 : p'.natDegree ≤ 6) {v : L} (hdet : a * d - b * c ≠ 0)
    (h : p'.map (algebraMap K L) = C v * (p.map (algebraMap K L)).binaryComp 6 a b c d)
    (φ' : p'.SplittingField →ₐ[K] L) : φ' (p'.igusaClebsch k) =
      (v ^ 2 * (a * d - b * c) ^ 6) ^ ![1, 2, 3, 5] k * φ (p.igusaClebsch k) := by
  have hsq (n : ℕ) : ((-1 : L) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hv : ((-1) ^ (6 - p'.natDegree) * v * (-1) ^ (6 - p.natDegree)) ^ 2 = v ^ 2 := by
    rw [mul_pow, mul_pow, hsq, hsq, one_mul, mul_one]
  rw [igusaClebsch, igusaClebsch, map_sexticOrbitSum, map_sexticOrbitSum,
    sexticOrbitSum_igusaClebschGraph_eq_of_prod_eq_binaryComp
      (u := (-1) ^ (6 - p'.natDegree) * v * (-1) ^ (6 - p.natDegree)) k
      (fun i ↦ map_pair_ne_zero φ (sexticRoots_ne_zero hp i))
      (fun i ↦ map_pair_ne_zero φ' (sexticRoots_ne_zero hp' i)) hdet ?_, hv]
  rw [prod_binaryRootForm_algHom_sexticRoots φ' hp'6, h,
    prod_binaryRootForm_algHom_sexticRoots φ hp6, binaryComp_C_mul, ← mul_assoc, ← mul_assoc,
    ← C_mul, ← C_mul, mul_assoc _ ((-1) ^ (6 - p.natDegree)), ← sq, hsq, mul_one]

end Polynomial

namespace HyperellipticEquation

variable {g : ℕ}

lemma simplifiedPolynomial_map {R S : Type*} [CommRing R] [CommRing S]
    (E : HyperellipticEquation g R) (φ : R →+* S) :
    (E.map φ).simplifiedPolynomial = E.simplifiedPolynomial.map φ := by
  simp [simplifiedPolynomial]

variable {K L : Type*} [Field K] [Field L] [Invertible (2 : K)]

section Map

variable (E : HyperellipticEquation g K) (φ : K →+* L)

variable {E} in
lemma simplifiedPolynomial_ne_zero (hE : E.discriminant ≠ 0) : E.simplifiedPolynomial ≠ 0 :=
  (squarefree_simplifiedPolynomial hE).ne_zero

variable [Invertible (2 : L)] in
lemma discriminant_map : (E.map φ).discriminant = φ E.discriminant := by
  have hr : (E.map φ).rhs = E.rhs.map φ := by
    simp only [rhs, map_h, map_f, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      map_C, map_pow, invOf_eq_inv, map_inv₀, map_ofNat]
  rw [discriminant, discriminant, hr, binaryDiscr_map, map_mul, map_pow, map_ofNat]

end Map

variable [Algebra K L] {E E' : HyperellipticEquation 2 K}
  (φ : E.simplifiedPolynomial.SplittingField →ₐ[K] L)
  (φ' : E'.simplifiedPolynomial.SplittingField →ₐ[K] L)

/-- **The Igusa–Clebsch invariants are weighted projective invariants of the geometric isomorphism
class** (LMFDB `g2c.geometric_invariants`, `g2c.igusa_clebsch_invariants`): if two genus two
Weierstrass equations with nonzero discriminant over a field `K` of characteristic not two define
curves that become isomorphic over a field `L` containing `K`, for instance an algebraic closure,
then their Igusa–Clebsch invariants, read in `L` through any `K`-embeddings of their splitting
fields, satisfy `I₂ₖ' = λᵏ I₂ₖ` for some `λ ≠ 0`, for `I₂, I₄, I₆, I₁₀` of weights `1, 2, 3, 5`. -/
lemma exists_igusaClebsch_eq_of_algEquiv (hE : E.discriminant ≠ 0) (hE' : E'.discriminant ≠ 0)
    (τ : (E.map (algebraMap K L)).FunctionField ≃ₐ[L] (E'.map (algebraMap K L)).FunctionField) :
    ∃ l : L, l ≠ 0 ∧ ∀ k, φ' (E'.igusaClebsch k) = l ^ ![1, 2, 3, 5] k * φ (E.igusaClebsch k) := by
  let _ : Invertible (2 : L) := (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ 2).symm
  have hEL : (E.map (algebraMap K L)).discriminant ≠ 0 := by
    simpa [discriminant_map] using hE
  have hE'L : (E'.map (algebraMap K L)).discriminant ≠ 0 := by
    simpa [discriminant_map] using hE'
  rcases exists_changeOfVariables_of_algEquiv le_rfl hEL hE'L τ with
    ⟨a, b, c, d, e, t, ht, hdet, he, hc⟩
  have hs : E'.simplifiedPolynomial.map (algebraMap K L) =
      C (e⁻¹ ^ 2) * (E.simplifiedPolynomial.map (algebraMap K L)).binaryComp 6 a b c d := by
    rw [← simplifiedPolynomial_map, ← simplifiedPolynomial_map, hc,
      simplifiedPolynomial_changeOfVariables]
  exact ⟨(e⁻¹ ^ 2) ^ 2 * (a * d - b * c) ^ 6,
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero he))) (pow_ne_zero _ hdet),
    fun k ↦ igusaClebsch_eq_of_map_eq k φ (simplifiedPolynomial_ne_zero hE)
      (E.natDegree_simplifiedPolynomial.trans_le E.natDegree_rhs_le)
      (simplifiedPolynomial_ne_zero hE')
      (E'.natDegree_simplifiedPolynomial.trans_le E'.natDegree_rhs_le) hdet hs φ'⟩

/-- **The Igusa invariants are weighted projective invariants of the geometric isomorphism class**
(LMFDB `g2c.geometric_invariants`, `g2c.igusa_invariants`): if two genus two Weierstrass equations
with nonzero discriminant over a field `K` of characteristic not two define curves that become
isomorphic over a field `L` containing `K`, then their Igusa invariants, read in `L` through any
`K`-embeddings of their splitting fields, satisfy `J₂ₖ' = λᵏ J₂ₖ` for some `λ ≠ 0`, for
`J₂, J₄, J₆, J₈, J₁₀` of weights `1, …, 5`. -/
lemma exists_igusa_eq_of_algEquiv (hE : E.discriminant ≠ 0) (hE' : E'.discriminant ≠ 0)
    (τ : (E.map (algebraMap K L)).FunctionField ≃ₐ[L] (E'.map (algebraMap K L)).FunctionField) :
    ∃ l : L, l ≠ 0 ∧ ∀ k : Fin 5, φ' (E'.igusa k) = l ^ ((k : ℕ) + 1) * φ (E.igusa k) := by
  rcases exists_igusaClebsch_eq_of_algEquiv φ φ' hE hE' τ with ⟨l, hl, h⟩
  simp only [HyperellipticEquation.igusaClebsch] at h
  refine ⟨l, hl, fun k ↦ ?_⟩
  fin_cases k <;>
    simp [HyperellipticEquation.igusa, Polynomial.igusa, h, map_ofNat φ', map_ofNat φ] <;> ring1

/-- **The G2-invariants are absolute invariants of the geometric isomorphism class** (LMFDB
`g2c.geometric_invariants`, `g2c.g2_invariants`): if two genus two Weierstrass equations with
nonzero discriminant over a field `K` of characteristic not two define curves that become isomorphic
over a field `L` containing `K`, then their G2-invariants `g₁, g₂, g₃`, read in `L` through any
`K`-embeddings of their splitting fields, are equal: the quotients of Igusa invariants that define
them have weight `0`, and the weighted scaling preserves their case distinctions. -/
lemma g2Invariants_eq_of_algEquiv (hE : E.discriminant ≠ 0) (hE' : E'.discriminant ≠ 0)
    (τ : (E.map (algebraMap K L)).FunctionField ≃ₐ[L] (E'.map (algebraMap K L)).FunctionField)
    (k : Fin 3) : φ' (E'.g2Invariants k) = φ (E.g2Invariants k) := by
  rcases exists_igusa_eq_of_algEquiv φ φ' hE hE' τ with ⟨l, hl, h⟩
  simp only [HyperellipticEquation.igusa] at h
  have hz (k : Fin 5) :
      E'.simplifiedPolynomial.igusa k = 0 ↔ E.simplifiedPolynomial.igusa k = 0 := by
    rw [← map_eq_zero φ', h, mul_eq_zero, map_eq_zero φ, or_iff_right (pow_ne_zero _ hl)]
  simp only [HyperellipticEquation.g2Invariants, Polynomial.g2Invariants]
  rcases eq_or_ne (E.simplifiedPolynomial.igusa 0) 0 with h0 | h0
  · rw [ite_eq_right (not_not.mpr ((hz 0).mpr h0)), ite_eq_right (not_not.mpr h0)]
    rcases eq_or_ne (E.simplifiedPolynomial.igusa 1) 0 with h1 | h1
    · rw [ite_eq_right (not_not.mpr ((hz 1).mpr h1)), ite_eq_right (not_not.mpr h1)]
      rcases eq_or_ne (φ (E.simplifiedPolynomial.igusa 4)) 0 with hy | hy <;> fin_cases k <;>
        simp [h, hy]
      field_simp
    · rw [ite_eq_left ((not_congr (hz 1)).mpr h1), ite_eq_left h1]
      fin_cases k <;> simp [h] <;> field_simp
  · rw [ite_eq_left ((not_congr (hz 0)).mpr h0), ite_eq_left h0]
    fin_cases k <;> simp [h] <;> field_simp

end HyperellipticEquation
