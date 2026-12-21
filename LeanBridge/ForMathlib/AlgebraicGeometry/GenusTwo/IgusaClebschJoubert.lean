import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.IgusaDiscriminant
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.JoubertInvariants
import Mathlib.Combinatorics.Colex

/-!
# The Igusa–Clebsch invariants of six points through Joubert's functions

The Igusa–Clebsch invariants `I₂, I₄, I₆, I₁₀` of six points `rᵢ = (xᵢ:zᵢ)` of the projective line
are sums, over the `S₆`-orbits of four graphs, of the products of the squared brackets `(ij)²` along
the edges (`Polynomial.sexticOrbitSum`). Through Joubert's functions `x_a` of the six points and
their synthemes `m_ab`, with `pₖ = ∑ x_aᵏ`, they are `16 I₂ = 4 p₂`, `1024 I₄ = 12 p₄ - 2 p₂²`,
`16384 I₆ = 4 (7 p₂ p₄ - p₂³ - 6 p₆)` and `I₁₀ = (∏_{b ≠ 0} m_0b)²`. Each orbit sum is computed as a
sum over representatives of the orbit, which are checked by coding the graphs as natural numbers.

This gives Igusa's theorem for six points: if `2` and `3` are invertible and `I₁₀ ≠ 0`, the
Igusa–Clebsch invariants determine the six points up to a Möbius transformation. If those of `s` are
`l^(2k) I₂ₖ` for those `I₂ₖ` of `r`, then `p₂, p₄, p₆` scale by `l², l⁴, l⁶`, and the product
`∏_{b ≠ 0} (x₀ + x_b) = 4⁵ ∏_{b ≠ 0} m_0b` by `c⁵` for `c = l` or `c = -l`. A sextic whose roots
`y_a` satisfy `∑ y_a = ∑ y_a³ = 0` is determined by these four quantities, so that Joubert's
functions of `s` are those of `r` times `c`, up to a permutation, which comes from a permutation of
the points up to a sign. The synthemes of `s` are then a common multiple of those of the reordered
`r`, so the two sextuples have the same cross-ratios, and the Möbius transformation taking the first
three points of one to those of the other takes every point to the corresponding point.

## Main results

* `Polynomial.sexticOrbitSum_igusaClebschGraph_zero`,
  `Polynomial.sexticOrbitSum_igusaClebschGraph_one`,
  `Polynomial.sexticOrbitSum_igusaClebschGraph_two`,
  `Polynomial.sexticOrbitSum_igusaClebschGraph_three`: `I₂, I₄, I₆, I₁₀` of six points through
  Joubert's functions.
* `Polynomial.exists_prod_eq_binaryComp_of_sexticOrbitSum_eq` (LMFDB
  `g2c.igusa_clebsch_invariants`): Igusa's theorem for six points.

## References

* J.-I. Igusa, *Arithmetic variety of moduli for genus two*, Ann. of Math. 72 (1960), 612–649.
-/

open Equiv Finset

variable {L : Type*} [Field L] (r : Fin 6 → L × L)

namespace Polynomial

lemma sexticBracketSq_mk (i j : Fin 6) : sexticBracketSq r s(i, j) = sexticBracket r i j ^ 2 :=
  rfl

/-- The code `2ⁱ + 2ʲ` of an edge `ij` on six vertices. -/
private def edgeCode : Sym2 (Fin 6) → ℕ :=
  Sym2.lift ⟨fun i j ↦ 2 ^ (i : ℕ) + 2 ^ (j : ℕ), fun _ _ ↦ add_comm _ _⟩

/-- The code `∑ 2 ^ edgeCode (σ e)` of the image of a graph on six vertices under a permutation. -/
private def graphCode (G : Finset (Sym2 (Fin 6))) (σ : Perm (Fin 6)) : ℕ :=
  ∑ e ∈ G, 2 ^ edgeCode (e.map σ)

private lemma edgeCode_injective : Function.Injective edgeCode := by
  decide

private lemma graphCode_eq_iff {G : Finset (Sym2 (Fin 6))} {σ τ : Perm (Fin 6)} :
    graphCode G σ = graphCode G τ ↔ G.image (Sym2.map σ) = G.image (Sym2.map τ) := by
  have h (σ : Perm (Fin 6)) :
      graphCode G σ = ∑ n ∈ (G.image (Sym2.map σ)).image edgeCode, 2 ^ n := by
    rw [sum_image fun _ _ _ _ h ↦ edgeCode_injective h,
      sum_image fun _ _ _ _ h ↦ Sym2.map.injective σ.injective h]
    rfl
  rw [h, h]
  refine ⟨fun hστ ↦ image_injective edgeCode_injective ?_, fun hστ ↦ by rw [hστ]⟩
  rw [← toFinset_bitIndices_sum_two_pow ((G.image (Sym2.map σ)).image edgeCode), hστ,
    toFinset_bitIndices_sum_two_pow]

private lemma sexticOrbitSum_eq_sum {ι : Type*} [Fintype ι] (T : ι → Perm (Fin 6))
    (G : Finset (Sym2 (Fin 6))) (h₀ : ∃ i, graphCode G (T i) = graphCode G 1)
    (h₁ : ∀ i, ∀ k : Fin 5, ∃ j, graphCode G (swap k.castSucc k.succ * T i) = graphCode G (T j))
    (h₂ : ∀ i j, graphCode G (T i) = graphCode G (T j) → i = j) :
    sexticOrbitSum r G = ∑ i, ∏ e ∈ G, sexticBracketSq (r ∘ T i) e := by
  have hmul (σ τ : Perm (Fin 6)) :
      G.image (Sym2.map ⇑(σ * τ)) = (G.image (Sym2.map τ)).image (Sym2.map σ) := by
    rw [image_image, ← Sym2.map_comp, Perm.coe_mul]
  have hT : sexticOrbit G = univ.image fun i ↦ G.image (Sym2.map (T i)) := by
    ext H
    simp only [sexticOrbit, mem_image, mem_univ, true_and]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨T i, hi⟩⟩
    rintro ⟨σ, rfl⟩
    have hσ : σ ∈ Submonoid.closure (Set.range fun k : Fin 5 ↦ swap k.castSucc k.succ) :=
      Perm.mclosure_swap_castSucc_succ 5 ▸ Submonoid.mem_top σ
    induction hσ using Submonoid.closure_induction_left with
    | one =>
      rcases h₀ with ⟨i, hi⟩
      exact ⟨i, graphCode_eq_iff.mp hi⟩
    | mul_left x hx y _ ih =>
      rcases hx with ⟨k, rfl⟩
      rcases ih with ⟨i, hi⟩
      rcases h₁ i k with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [← graphCode_eq_iff.mp hj, hmul, hmul, hi]
  rw [sexticOrbitSum, hT, sum_image fun i _ j _ h ↦ h₂ i j (graphCode_eq_iff.mpr h)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [prod_image fun _ _ _ _ h ↦ Sym2.map.injective (T i).injective h]
  exact prod_congr rfl fun e _ ↦ (sexticBracketSq_comp r (T i) e).symm

private lemma sq_joubert_add_joubert {a b : Fin 6} (h : a < b) :
    (joubert r a + joubert r b) ^ 2 = 16 * joubertSyntheme r a b ^ 2 := by
  rw [joubert_add_joubert r h]
  ring1

/-- **The Igusa–Clebsch invariant `I₂` of six points through Joubert's functions**:
`16 I₂ = 4 ∑ x_a²`. -/
lemma sexticOrbitSum_igusaClebschGraph_zero :
    16 * sexticOrbitSum r (igusaClebschGraph 0) = 4 * ∑ a, joubert r a ^ 2 := by
  have h₁ : ∑ a, joubert r a = 0 := sum_joubert r
  rw [sexticOrbitSum_eq_sum r (fun p : Fin 5 × Fin 3 ↦ swap 1 p.1.succ * swap 3 (p.2.natAdd 3))
    (igusaClebschGraph 0) (by decide) (by decide) (by decide)]
  simp only [igusaClebschGraph, Matrix.cons_val]
  simp (disch := decide) only [prod_insert, prod_singleton]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_six,
    Fin.reduceSucc, Fin.reduceNatAdd, sexticBracketSq_mk, sexticBracket, Function.comp_apply,
    Perm.coe_mul, swap_apply_def, Fin.reduceEq, ↓reduceIte] at h₁ ⊢
  linear_combination (norm := skip) -sq_joubert_add_joubert r (by decide : (0 : Fin 6) < 1) -
    sq_joubert_add_joubert r (by decide : (0 : Fin 6) < 2) -
    sq_joubert_add_joubert r (by decide : (0 : Fin 6) < 3) -
    sq_joubert_add_joubert r (by decide : (0 : Fin 6) < 4) -
    sq_joubert_add_joubert r (by decide : (0 : Fin 6) < 5) -
    sq_joubert_add_joubert r (by decide : (1 : Fin 6) < 2) -
    sq_joubert_add_joubert r (by decide : (1 : Fin 6) < 3) -
    sq_joubert_add_joubert r (by decide : (1 : Fin 6) < 4) -
    sq_joubert_add_joubert r (by decide : (1 : Fin 6) < 5) -
    sq_joubert_add_joubert r (by decide : (2 : Fin 6) < 3) -
    sq_joubert_add_joubert r (by decide : (2 : Fin 6) < 4) -
    sq_joubert_add_joubert r (by decide : (2 : Fin 6) < 5) -
    sq_joubert_add_joubert r (by decide : (3 : Fin 6) < 4) -
    sq_joubert_add_joubert r (by decide : (3 : Fin 6) < 5) -
    sq_joubert_add_joubert r (by decide : (4 : Fin 6) < 5) +
    (joubert r 0 + joubert r 1 + joubert r 2 + joubert r 3 + joubert r 4 + joubert r 5) * h₁
  simp only [joubertSyntheme, sexticBracket, Matrix.cons_val]
  ring1

/-- Representatives of the ten splits of six points into two triples: the identity and the
transpositions of a point of `{0, 1, 2}` with a point of `{3, 4, 5}`. -/
private def splitSwap (s : Option (Fin 3 × Fin 3)) : Perm (Fin 6) :=
  s.elim 1 fun p ↦ swap (p.1.castAdd 3) (p.2.natAdd 3)

/-- The six permutations of `{3, 4, 5}`. -/
private def tripleSwap (k : Fin 3 × Fin 2) : Perm (Fin 6) :=
  swap 3 (k.1.natAdd 3) * swap 4 (k.2.natAdd 4)

private lemma prod_igusaClebschGraph_one : 1024 * ∏ e ∈ igusaClebschGraph 1, sexticBracketSq r e =
    (joubert r 1 ^ 2 + joubert r 2 ^ 2 + joubert r 5 ^ 2 - joubert r 0 ^ 2 - joubert r 3 ^ 2 -
      joubert r 4 ^ 2) ^ 2 := by
  rw [← thirty_two_mul_sexticBracket_triangles]
  simp only [igusaClebschGraph, Matrix.cons_val]
  simp (disch := decide) only [prod_insert, prod_singleton, sexticBracketSq_mk]
  ring1

/-- **The Igusa–Clebsch invariant `I₄` of six points through Joubert's functions**:
`1024 I₄ = 12 ∑ x_a⁴ - 2 (∑ x_a²)²`. -/
lemma sexticOrbitSum_igusaClebschGraph_one : 1024 * sexticOrbitSum r (igusaClebschGraph 1) =
    12 * ∑ a, joubert r a ^ 4 - 2 * (∑ a, joubert r a ^ 2) ^ 2 := by
  have h (i j : Fin 3) (a : Fin 6) :
      joubert (r ∘ swap (i.castAdd 3) (j.natAdd 3)) a = -joubert r (joubertSwap i j a) :=
    congrFun (joubert_comp_swap r i j) a
  rw [sexticOrbitSum_eq_sum r splitSwap (igusaClebschGraph 1) (by decide) (by decide) (by decide),
    mul_sum]
  simp only [prod_igusaClebschGraph_one, splitSwap, Fintype.sum_option, Option.elim_none,
    Option.elim_some, Perm.coe_one, Function.comp_id, Fintype.sum_prod_type, Fin.sum_univ_three, h]
  simp only [joubertSwap, Matrix.cons_val, Perm.coe_mul, Function.comp_apply, swap_apply_def,
    Fin.reduceEq, ↓reduceIte, Fin.sum_univ_six]
  ring1

private lemma sum_prod_igusaClebschGraph_two :
    16384 * ∑ k, ∏ e ∈ igusaClebschGraph 2, sexticBracketSq (r ∘ tripleSwap k) e =
      (joubert r 1 ^ 2 + joubert r 2 ^ 2 + joubert r 5 ^ 2 - joubert r 0 ^ 2 - joubert r 3 ^ 2 -
        joubert r 4 ^ 2) ^ 2 * ((joubert r 0 + joubert r 3) ^ 2 + (joubert r 0 + joubert r 4) ^ 2 +
          (joubert r 3 + joubert r 4) ^ 2 + (joubert r 1 + joubert r 2) ^ 2 +
            (joubert r 1 + joubert r 5) ^ 2 + (joubert r 2 + joubert r 5) ^ 2) := by
  have hG : igusaClebschGraph 2 = igusaClebschGraph 1 ∪ {s(0, 3), s(1, 4), s(2, 5)} := by
    decide
  have hd : Disjoint (igusaClebschGraph 1) {s(0, 3), s(1, 4), s(2, 5)} := by
    decide
  have hs (k : Fin 3 × Fin 2) :
      (igusaClebschGraph 1).image (Sym2.map (tripleSwap k)) = igusaClebschGraph 1 := by
    revert k
    decide
  have h₁ (k : Fin 3 × Fin 2) : ∏ e ∈ igusaClebschGraph 1, sexticBracketSq (r ∘ tripleSwap k) e =
      ∏ e ∈ igusaClebschGraph 1, sexticBracketSq r e := by
    simp only [sexticBracketSq_comp]
    rw [← prod_image fun _ _ _ _ h ↦ Sym2.map.injective (tripleSwap k).injective h, hs k]
  have hW : 16 * ∑ k, ∏ e ∈ {s(0, 3), s(1, 4), s(2, 5)}, sexticBracketSq (r ∘ tripleSwap k) e =
      (joubert r 0 + joubert r 3) ^ 2 + (joubert r 0 + joubert r 4) ^ 2 +
        (joubert r 3 + joubert r 4) ^ 2 + (joubert r 1 + joubert r 2) ^ 2 +
          (joubert r 1 + joubert r 5) ^ 2 + (joubert r 2 + joubert r 5) ^ 2 := by
    simp (disch := decide) only [prod_insert, prod_singleton]
    simp only [tripleSwap, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      Fin.reduceNatAdd, sexticBracketSq_mk, sexticBracket, Function.comp_apply, Perm.coe_mul,
      swap_apply_def, Fin.reduceEq, ↓reduceIte]
    linear_combination (norm := skip) -sq_joubert_add_joubert r (by decide : (0 : Fin 6) < 3) -
      sq_joubert_add_joubert r (by decide : (0 : Fin 6) < 4) -
      sq_joubert_add_joubert r (by decide : (3 : Fin 6) < 4) -
      sq_joubert_add_joubert r (by decide : (1 : Fin 6) < 2) -
      sq_joubert_add_joubert r (by decide : (1 : Fin 6) < 5) -
      sq_joubert_add_joubert r (by decide : (2 : Fin 6) < 5)
    simp only [joubertSyntheme, sexticBracket, Matrix.cons_val]
    ring1
  rw [hG]
  simp only [prod_union hd, h₁, ← mul_sum]
  rw [← prod_igusaClebschGraph_one, ← hW]
  ring1

/-- **The Igusa–Clebsch invariant `I₆` of six points through Joubert's functions**:
`16384 I₆ = 4 (7 ∑ x_a² ∑ x_a⁴ - (∑ x_a²)³ - 6 ∑ x_a⁶)`. -/
lemma sexticOrbitSum_igusaClebschGraph_two : 16384 * sexticOrbitSum r (igusaClebschGraph 2) = 4 *
    (7 * (∑ a, joubert r a ^ 2) * ∑ a, joubert r a ^ 4 - (∑ a, joubert r a ^ 2) ^ 3 -
      6 * ∑ a, joubert r a ^ 6) := by
  have h (i j : Fin 3) (a : Fin 6) :
      joubert (r ∘ swap (i.castAdd 3) (j.natAdd 3)) a = -joubert r (joubertSwap i j a) :=
    congrFun (joubert_comp_swap r i j) a
  have hc (σ τ : Perm (Fin 6)) : r ∘ ⇑(σ * τ) = (r ∘ ⇑σ) ∘ ⇑τ := rfl
  have h₁ : ∑ a, joubert r a = 0 := sum_joubert r
  have h₃ : ∑ a, joubert r a ^ 3 = 0 := sum_joubert_pow_three r
  rw [sexticOrbitSum_eq_sum r
    (fun q : Option (Fin 3 × Fin 3) × (Fin 3 × Fin 2) ↦ splitSwap q.1 * tripleSwap q.2)
    (igusaClebschGraph 2) (by decide) (by decide +kernel) (by decide), Fintype.sum_prod_type,
    mul_sum]
  simp only [hc, sum_prod_igusaClebschGraph_two]
  simp only [splitSwap, Fintype.sum_option, Option.elim_none, Option.elim_some, Perm.coe_one,
    Function.comp_id, Fintype.sum_prod_type, Fin.sum_univ_three, h]
  simp only [joubertSwap, Matrix.cons_val, Perm.coe_mul, Function.comp_apply, swap_apply_def,
    Fin.reduceEq, ↓reduceIte]
  linear_combination (norm := skip) 16 * (∑ a, joubert r a ^ 3) * h₃ +
    (8 * ∑ a, joubert r a ^ 5 + 4 * (∑ a, joubert r a ^ 4) * ∑ a, joubert r a -
      8 * (∑ a, joubert r a ^ 3) * ∑ a, joubert r a ^ 2) * h₁
  simp only [Fin.sum_univ_six]
  ring1

/-- **The Igusa–Clebsch invariant `I₁₀` of six points through Joubert's functions**:
`I₁₀ = (∏_{b ≠ 0} m_0b)²`, the square of the product of the synthemes of the total `0`. -/
lemma sexticOrbitSum_igusaClebschGraph_three :
    sexticOrbitSum r (igusaClebschGraph 3) = (∏ b : Fin 5, joubertSyntheme r 0 b.succ) ^ 2 := by
  rw [sexticOrbitSum_eq_sum r (fun _ : Unit ↦ 1) (igusaClebschGraph 3) (by decide)
    (by decide) (by decide), Fintype.sum_unique, Perm.coe_one, Function.comp_id,
    (by decide : igusaClebschGraph 3 = {s(0, 1), s(2, 3), s(4, 5), s(0, 5), s(1, 2), s(3, 4),
      s(0, 4), s(1, 3), s(2, 5), s(0, 3), s(1, 5), s(2, 4), s(0, 2), s(1, 4), s(3, 5)})]
  simp (disch := decide) only [prod_insert, prod_singleton, sexticBracketSq_mk]
  simp only [Fin.prod_univ_five, Fin.reduceSucc, joubertSyntheme, Matrix.cons_val]
  ring1

variable {r} in
private lemma sexticBracket_ne_zero (hr : sexticOrbitSum r (igusaClebschGraph 3) ≠ 0) {i j : Fin 6}
    (hij : i ≠ j) : sexticBracket r i j ≠ 0 := by
  rw [sexticOrbitSum, sexticOrbit_igusaClebschGraph_three, sum_singleton, prod_ne_zero_iff] at hr
  refine ne_zero_pow two_ne_zero (hr s(i, j) ?_)
  rw [igusaClebschGraph_three, mem_filter]
  exact ⟨mem_univ _, fun h ↦ hij (Sym2.mk_isDiag_iff.mp h)⟩

private lemma prod_joubert_add_joubert : ∏ b : Fin 5, (joubert r 0 + joubert r b.succ) =
    4 ^ 5 * ∏ b : Fin 5, joubertSyntheme r 0 b.succ := by
  rw [prod_congr rfl fun b _ ↦ joubert_add_joubert r (Fin.succ_pos b), prod_mul_distrib,
    Fin.prod_const]

private lemma roots_prod_X_sub_C_apply (y : Fin 6 → L) :
    (∏ a, (X - C (y a))).roots = univ.val.map y := by
  rw [roots_prod _ _ (prod_ne_zero_iff.mpr fun a _ ↦ X_sub_C_ne_zero (y a))]
  simp

variable {r} in
private lemma exists_prod_eq_binaryComp_of_mul_sub_mul_eq_zero {s : Fin 6 → L × L} {a b c d : L}
    (hdet : a * d - b * c ≠ 0) (hr : ∀ i, r i ≠ 0) (hs : ∀ i, s i ≠ 0) (h : ∀ i,
      (binaryRootComp a b c d (r i)).1 * (s i).2 - (s i).1 * (binaryRootComp a b c d (r i)).2 = 0) :
    ∃ u : L, u ≠ 0 ∧ ∏ i, binaryRootForm (s i) =
      C u * (∏ i, binaryRootForm (r i)).binaryComp 6 a b c d := by
  have hq (q q' : L × L) (hq' : q' ≠ 0) (he : q.1 * q'.2 - q'.1 * q.2 = 0) :
      ∃ t : L, q = t • q' := by
    rcases eq_or_ne q'.2 0 with h₂ | h₂
    · have h₁ : q'.1 ≠ 0 := fun h₁ ↦ hq' (Prod.ext h₁ h₂)
      rw [h₂, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero, or_iff_right h₁] at he
      refine ⟨q.1 / q'.1, Prod.ext (div_mul_cancel₀ _ h₁).symm ?_⟩
      rw [Prod.smul_snd, smul_eq_mul, h₂, mul_zero, he]
    · refine ⟨q.2 / q'.2, Prod.ext ?_ (div_mul_cancel₀ _ h₂).symm⟩
      rw [Prod.smul_fst, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h₂]
      linear_combination he
  choose t ht using fun i ↦ hq _ _ (hs i) (h i)
  have ht₀ : ∏ i, t i ≠ 0 := prod_ne_zero_iff.mpr fun i _ hi ↦
    binaryRootComp_ne_zero hdet (hr i) (by rw [ht i, hi, zero_smul])
  refine ⟨(∏ i, t i)⁻¹, inv_ne_zero ht₀, ?_⟩
  rw [binaryComp_prod _ fun i ↦ natDegree_binaryRootForm_le]
  simp only [binaryComp_binaryRootForm, ht, binaryRootForm_smul]
  rw [prod_mul_distrib, ← map_prod, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ht₀, C_1, one_mul]

variable {r} in
private lemma exists_prod_eq_binaryComp_of_bracket {s : Fin 6 → L × L} {α β : L} (hα : α ≠ 0)
    (hβ : β ≠ 0) (hr : ∀ i j, i ≠ j → sexticBracket r i j ≠ 0)
    (hs : ∀ i j, i ≠ j → sexticBracket s i j ≠ 0) (h : ∀ i,
      α * sexticBracket r i 1 * sexticBracket s 0 i +
        β * sexticBracket r 0 i * sexticBracket s 1 i = 0) : ∃ a b c d : L, a * d - b * c ≠ 0 ∧
          ∃ u : L, u ≠ 0 ∧ ∏ i, binaryRootForm (s i) =
            C u * (∏ i, binaryRootForm (r i)).binaryComp 6 a b c d := by
  have hq₀ (q : Fin 6 → L × L) (hq : ∀ i j, i ≠ j → sexticBracket q i j ≠ 0) (i : Fin 6) :
      q i ≠ 0 := fun h ↦ by
    rcases exists_ne i with ⟨j, hj⟩
    refine hq i j hj.symm ?_
    rw [sexticBracket, h, Prod.fst_zero, Prod.snd_zero, zero_mul, mul_zero, sub_zero]
  have hdet : (β * (r 0).1 * (s 1).2 - α * (r 1).1 * (s 0).2) *
      (α * (r 1).2 * (s 0).1 - β * (r 0).2 * (s 1).1) -
        (α * (r 1).1 * (s 0).1 - β * (r 0).1 * (s 1).1) *
            (β * (r 0).2 * (s 1).2 - α * (r 1).2 * (s 0).2) ≠ 0 := by
    intro h0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero hα hβ) (hr 0 1 (by decide)))
      (hs 0 1 (by decide)) ?_
    simp only [sexticBracket]
    linear_combination h0
  refine ⟨_, _, _, _, hdet, exists_prod_eq_binaryComp_of_mul_sub_mul_eq_zero hdet (hq₀ r hr)
    (hq₀ s hs) fun i ↦ ?_⟩
  simp only [binaryRootComp]
  linear_combination (norm := skip) h i
  simp only [sexticBracket]
  ring1

variable {r} in
private lemma exists_prod_eq_binaryComp_of_joubert_eq {s : Fin 6 → L × L} {μ : L} (h4 : (4 : L) ≠ 0)
    (hr : ∀ i j, i ≠ j → sexticBracket r i j ≠ 0) (hs : ∀ i j, i ≠ j → sexticBracket s i j ≠ 0)
    (h : ∀ a, joubert s a = μ * joubert r a) : ∃ a b c d : L, a * d - b * c ≠ 0 ∧ ∃ u : L, u ≠ 0 ∧
      ∏ i, binaryRootForm (s i) = C u * (∏ i, binaryRootForm (r i)).binaryComp 6 a b c d := by
  have hm {a b : Fin 6} (hab : a < b) : joubertSyntheme s a b = μ * joubertSyntheme r a b :=
    mul_left_cancel₀ h4 <| by
      linear_combination -joubert_add_joubert s hab + h a + h b + μ * joubert_add_joubert r hab
  refine exists_prod_eq_binaryComp_of_bracket (mul_ne_zero (hr 0 2 (by decide)) (hs 2 1
    (by decide))) (mul_ne_zero (hr 2 1 (by decide)) (hs 0 2 (by decide))) hr hs fun i ↦ ?_
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]
  · simp only [sexticBracket]
    ring1
  · simp only [sexticBracket]
    ring1
  · simp only [sexticBracket]
    ring1
  · refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (hr 4 5 (by decide)) (hs 4 5 (by decide)))
    linear_combination (norm := skip) joubertSyntheme r 3 5 * hm (by decide : (2 : Fin 6) < 4) -
      joubertSyntheme r 2 4 * hm (by decide : (3 : Fin 6) < 5)
    simp only [joubertSyntheme, sexticBracket, Matrix.cons_val]
    ring1
  · refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (hr 3 5 (by decide)) (hs 3 5 (by decide)))
    linear_combination (norm := skip) joubertSyntheme r 1 4 * hm (by decide : (0 : Fin 6) < 5) -
      joubertSyntheme r 0 5 * hm (by decide : (1 : Fin 6) < 4)
    simp only [joubertSyntheme, sexticBracket, Matrix.cons_val]
    ring1
  · refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (hr 3 4 (by decide)) (hs 3 4 (by decide)))
    linear_combination (norm := skip) joubertSyntheme r 0 2 * hm (by decide : (1 : Fin 6) < 3) -
      joubertSyntheme r 1 3 * hm (by decide : (0 : Fin 6) < 2)
    simp only [joubertSyntheme, sexticBracket, Matrix.cons_val]
    ring1

variable {r} in
/-- **Igusa's theorem for six points** (LMFDB `g2c.igusa_clebsch_invariants`): if `2` and `3` are
invertible, six points `r` of the projective line with `I₁₀ ≠ 0` are determined by their
Igusa–Clebsch invariants up to a Möbius transformation. If the invariants of six points `s` are
`l^(2k) I₂ₖ` for those `I₂ₖ` of `r`, of weights `k = 1, 2, 3, 5`, then the binary sextic
`∏ (zᵢ' x - xᵢ' z)` with roots `s` is a nonzero multiple of the substitution
`(x, z) ↦ (ax + bz, cx + dz)`, with `ad - bc ≠ 0`, in the binary sextic with roots `r`. -/
lemma exists_prod_eq_binaryComp_of_sexticOrbitSum_eq (h2 : (2 : L) ≠ 0) (h3 : (3 : L) ≠ 0)
    {s : Fin 6 → L × L} (hr : sexticOrbitSum r (igusaClebschGraph 3) ≠ 0) {l : L} (hl : l ≠ 0)
    (h : ∀ k, sexticOrbitSum s (igusaClebschGraph k) =
      l ^ (2 * ![1, 2, 3, 5] k) * sexticOrbitSum r (igusaClebschGraph k)) : ∃ a b c d : L,
        a * d - b * c ≠ 0 ∧ ∃ u : L, u ≠ 0 ∧ ∏ i, binaryRootForm (s i) =
          C u * (∏ i, binaryRootForm (r i)).binaryComp 6 a b c d := by
  have h4 : (4 : L) ≠ 0 := ne_of_eq_of_ne (by norm_num) (mul_ne_zero h2 h2)
  have h12 : (12 : L) ≠ 0 := ne_of_eq_of_ne (by norm_num) (mul_ne_zero h4 h3)
  have h24 : (24 : L) ≠ 0 := ne_of_eq_of_ne (by norm_num) (mul_ne_zero h2 h12)
  have h48 : (48 : L) ≠ 0 := ne_of_eq_of_ne (by norm_num) (mul_ne_zero h4 h12)
  have h₀ :
      sexticOrbitSum s (igusaClebschGraph 0) = l ^ 2 * sexticOrbitSum r (igusaClebschGraph 0) :=
    h 0
  have h₁ :
      sexticOrbitSum s (igusaClebschGraph 1) = l ^ 4 * sexticOrbitSum r (igusaClebschGraph 1) :=
    h 1
  have h₂ :
      sexticOrbitSum s (igusaClebschGraph 2) = l ^ 6 * sexticOrbitSum r (igusaClebschGraph 2) :=
    h 2
  have h₃ :
      sexticOrbitSum s (igusaClebschGraph 3) = l ^ 10 * sexticOrbitSum r (igusaClebschGraph 3) :=
    h 3
  have hs : sexticOrbitSum s (igusaClebschGraph 3) ≠ 0 := h₃ ▸ mul_ne_zero (pow_ne_zero _ hl) hr
  have hp₂ : ∑ a, joubert s a ^ 2 = l ^ 2 * ∑ a, joubert r a ^ 2 := by
    refine mul_left_cancel₀ h4 ?_
    linear_combination 16 * h₀ - sexticOrbitSum_igusaClebschGraph_zero s +
      l ^ 2 * sexticOrbitSum_igusaClebschGraph_zero r
  have hp₄ : ∑ a, joubert s a ^ 4 = l ^ 4 * ∑ a, joubert r a ^ 4 := by
    refine mul_left_cancel₀ h12 ?_
    linear_combination 1024 * h₁ - sexticOrbitSum_igusaClebschGraph_one s +
      l ^ 4 * sexticOrbitSum_igusaClebschGraph_one r +
        2 * (∑ a, joubert s a ^ 2 + l ^ 2 * ∑ a, joubert r a ^ 2) * hp₂
  have hp₆ : ∑ a, joubert s a ^ 6 = l ^ 6 * ∑ a, joubert r a ^ 6 := by
    refine mul_left_cancel₀ h24 ?_
    linear_combination sexticOrbitSum_igusaClebschGraph_two s -
      l ^ 6 * sexticOrbitSum_igusaClebschGraph_two r - 16384 * h₂ +
        (28 * ∑ a, joubert s a ^ 4 - 4 * ((∑ a, joubert s a ^ 2) ^ 2 +
          l ^ 2 * (∑ a, joubert s a ^ 2) * ∑ a, joubert r a ^ 2 +
            l ^ 4 * (∑ a, joubert r a ^ 2) ^ 2)) * hp₂ +
        28 * l ^ 2 * (∑ a, joubert r a ^ 2) * hp₄
  have hD : (∏ b : Fin 5, joubertSyntheme s 0 b.succ) ^ 2 =
      (l ^ 5 * ∏ b : Fin 5, joubertSyntheme r 0 b.succ) ^ 2 := by
    rw [mul_pow, ← sexticOrbitSum_igusaClebschGraph_three, ← sexticOrbitSum_igusaClebschGraph_three,
      h₃]
    ring1
  have hc : ∃ c : L, c ^ 2 = l ^ 2 ∧ ∏ b : Fin 5, joubertSyntheme s 0 b.succ =
      c ^ 5 * ∏ b : Fin 5, joubertSyntheme r 0 b.succ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hD with hD | hD
    · exact ⟨l, rfl, hD⟩
    · exact ⟨-l, neg_sq l, hD.trans (by ring1)⟩
  rcases hc with ⟨c, hc, hD⟩
  have hx₁ : ∑ a, c * joubert r a = 0 := by
    rw [← mul_sum, sum_joubert, mul_zero]
  have hx₃ : ∑ a, (c * joubert r a) ^ 3 = 0 := by
    simp [mul_pow, ← mul_sum, sum_joubert_pow_three]
  have e₂ : ∑ a, joubert s a ^ 2 = ∑ a, (c * joubert r a) ^ 2 := by
    simp only [mul_pow, ← mul_sum]
    rw [hp₂, hc]
  have e₄ : ∑ a, joubert s a ^ 4 = ∑ a, (c * joubert r a) ^ 4 := by
    simp only [mul_pow, ← mul_sum]
    linear_combination hp₄ - (c ^ 2 + l ^ 2) * (∑ a, joubert r a ^ 4) * hc
  have e₆ : ∑ a, joubert s a ^ 6 = ∑ a, (c * joubert r a) ^ 6 := by
    simp only [mul_pow, ← mul_sum]
    linear_combination hp₆ - (c ^ 4 + c ^ 2 * l ^ 2 + l ^ 4) * (∑ a, joubert r a ^ 6) * hc
  have e₅ : ∏ b : Fin 5, (joubert s 0 + joubert s b.succ) =
      ∏ b : Fin 5, (c * joubert r 0 + c * joubert r b.succ) := by
    simp only [← mul_add, prod_mul_distrib, Fin.prod_const, prod_joubert_add_joubert, hD]
    ring1
  have hpoly : ∏ a, (X - C (joubert s a)) = ∏ a, (X - C (c * joubert r a)) := by
    refine mul_left_cancel₀ (C_ne_zero.mpr h48) ?_
    rw [C_mul_prod_X_sub_C_eq_of_sum_eq_zero (sum_joubert s) (sum_joubert_pow_three s),
      C_mul_prod_X_sub_C_eq_of_sum_eq_zero hx₁ hx₃, e₂, e₄, e₆, e₅]
  have hm : univ.val.map (joubert s) = univ.val.map fun a ↦ c * joubert r a := by
    rw [← roots_prod_X_sub_C_apply, ← roots_prod_X_sub_C_apply, hpoly]
  rcases Function.exists_perm_of_map_univ_eq hm with ⟨π, hπ⟩
  rcases exists_joubert_comp_eq (R := L) π with ⟨σ, n, hσ⟩
  have hn : ((-1 : L) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hy (a : Fin 6) : joubert s a = c * (-1) ^ n * joubert (r ∘ σ) a := by
    rw [hσ, Pi.smul_apply, Function.comp_apply, ← congrFun hπ a, Function.comp_apply]
    linear_combination -(c * joubert r (π a)) * hn
  have hσr : ∏ i, binaryRootForm ((r ∘ σ) i) = ∏ i, binaryRootForm (r i) :=
    Equiv.prod_comp σ fun i ↦ binaryRootForm (r i)
  rw [← hσr]
  exact exists_prod_eq_binaryComp_of_joubert_eq (r := r ∘ σ) h4
    (fun i j hij ↦ sexticBracket_ne_zero hr (σ.injective.ne hij))
    (fun _ _ ↦ sexticBracket_ne_zero hs) hy

end Polynomial
