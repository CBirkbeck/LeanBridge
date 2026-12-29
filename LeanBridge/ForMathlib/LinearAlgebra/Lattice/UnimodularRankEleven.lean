import LeanBridge.ForMathlib.LinearAlgebra.Lattice.NeighborAdjacency
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.SmallRankUnimodular
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.CoveringRadius

/-!
# Positive definite unimodular lattices of rank at most eleven

A nonzero positive definite unimodular lattice of rank at most `11` without vectors of norm `1` is
the root lattice `E₈`. Splitting off the vectors of norm `1`, a positive definite unimodular lattice
of rank `n ≤ 11` is therefore `Iₙ` or `I_{n-8} ⊕ E₈`. Tau Ceti has this for `n ≤ 9`, in
`TauCeti.LinearAlgebra.IntegralLattice.PosDef.SmallRankUnimodular`. The bound `11` is best possible
(not proved here): the lattice `D₁₂⁺` of rank `12`, a two-neighbour of `I₄ ⊕ E₈`, is unimodular and
has no vector of norm `1`.

Let `L` be a nonzero positive definite unimodular lattice of rank `n ≤ 11` without vectors of norm
`1`. The proof goes by induction on `n`. For `n ≤ 9` this is Tau Ceti's theorem, and for `n = 10`
and `n = 11` a Kneser neighbour of `L` leads to a contradiction.

* `L` has a vector `v` of norm `4`. By Hermite's inequality, a positive definite lattice of rank
  between `2` and `12` and determinant at most `3` has a vector of norm `2` or `4`, since the
  determinant of its even sublattice is at most `12`. If this gives a vector `r ∈ L` of norm `2`,
  then the orthogonal complement of `r` in `L` has rank `n - 1` and determinant `2`, so it has a
  vector `s` of norm `2` or `4`, and `r + s` or `s` has norm `4`.
* As `v / 2` has norm `1`, it does not lie in `L`, and the two-neighbour `M` of `L` along `v`
  contains it. So `M ≅ I_k ⊕ M₀` with `k ≥ 1`, and `M₀`, of rank less than `n` and without vectors
  of norm `1`, is `0` or `E₈` by induction.
* If `M₀ = 0`, then `L` is a two-neighbour of `Iₙ`, so `4 ∣ n`, which excludes `10` and `11`.
* If `M₀ ≅ E₈`, then `1 ≤ k ≤ 3`, and every two-neighbour of `I_k ⊕ E₈` has a vector of norm `1`.

The last step holds for `I_k ⊕ P`, with `k ≥ 1`, whenever `P` is a positive definite lattice of odd
discriminant, every vector of `ℚP` is within norm `r` of `P`, and `k / 4 + r < 2`. For `P = E₈` the
covering radius gives `r = 1`. Suppose that no unit vector `eᵢ` of `I_k` lies in the two-neighbour
`L`, and let `(a, x) ∈ L` be a vector outside `I_k ⊕ P`. Each `aᵢ` is half an odd integer: `2aᵢ` is
an integer, and if `aᵢ` were one, then `eᵢ` would lie in the dual of `L`, hence in `L`, as `L`
contains `2eᵢ` and has odd index in its dual. Let `w ∈ P` be within norm `r` of `x`. Either
`(a - (½, …, ½), w)` or its sum with `e₁` lies in `L`, and subtracting it from `(a, x)` gives a
vector `((±½, …, ±½), x - w)` of `L`. Its norm is a positive integer and at most `k / 4 + r < 2`, so
it is `1`.

## Main results

* `TauCeti.IntegralLattice.IsNeighbor.exists_form_eq_add_half`: if `L` is a two-neighbour of `N` of
  odd discriminant, a vector of `N` outside `L` and a vector of `L` outside `N` pair to half an odd
  integer.
* `TauCeti.IntegralLattice.IsNeighbor.nonempty_vectorsOfNorm_one` and
  `TauCeti.IntegralLattice.IsNeighbor.nonempty_vectorsOfNorm_one_of_card_le_three`: a two-neighbour
  of `I_k ⊕ P` has a vector of norm `1`, for `P` as above and for `P = E₈` with `1 ≤ k ≤ 3`.
* `TauCeti.IntegralLattice.IsPosDef.exists_integralNorm_eq_two_or_eq_four`: a positive definite
  lattice of rank between `2` and `12` and determinant at most `3` has a vector of norm `2` or `4`.
* `TauCeti.IntegralLattice.IsPosDef.exists_integralNorm_eq_four_of_isUnimodular`: a nonzero positive
  definite unimodular lattice of rank at most `12` has a vector of norm `4`.
* `TauCeti.IntegralLattice.IsPosDef.exists_isNeighbor_nonempty_vectorsOfNorm_one`: such a lattice,
  if it has no vector of norm `1`, has a two-neighbour with one.
* `TauCeti.IntegralLattice.IsPosDef.nonempty_isometry_typeE₈RootLattice_of_finrank_le_eleven`: a
  nonzero positive definite unimodular lattice of rank at most `11` without vectors of norm `1` is
  `E₈`.
* `TauCeti.IntegralLattice.IsPosDef.nonempty_isometry_of_isUnimodular_of_finrank_le_eleven`: a
  positive definite unimodular lattice of rank `n ≤ 11` is `Iₙ` or `I_{n-8} ⊕ E₈`.

## References

* M. Kneser, *Klassenzahlen definiter quadratischer Formen*, Arch. Math. 8 (1957), 241--250.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 16.
-/

open LinearMap (BilinForm)

open Module TauCeti

open Submodule (inclusion)

variable {ι V : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup V] [Module ℚ V]
  {L N : IntegralLattice V}

namespace TauCeti.IntegralLattice

/-- Two vectors of a two-neighbour `L` of `N` outside `N` add up to a vector of `L ∩ N`, which has
index two in `L`. -/
lemma IsNeighbor.add_mem_inf_of_notMem (h : L.IsNeighbor N 2) {x y : V} (hx : x ∈ L.carrier)
    (hxN : x ∉ N.carrier) (hy : y ∈ L.carrier) (hyN : y ∉ N.carrier) :
    x + y ∈ L.carrier ⊓ N.carrier :=
  (AddSubgroup.add_mem_iff_of_relIndex_eq_two h.relIndex_inf_left hx hy).mpr <|
    iff_of_false (hxN ·.2) (hyN ·.2)

/-- **A vector `x ∈ N` outside a two-neighbour `L` of `N` pairs with every vector `y ∈ L` outside
`N` to half an odd integer**, if the discriminant is odd. As `2y ∈ N`, twice `B(x, y)` is an
integer, and `B(x, y)` is not one, since `x` would then lie in `L`
(`TauCeti.IntegralLattice.IsNeighbor.mem_carrier_iff`). -/
lemma IsNeighbor.exists_form_eq_add_half (h : L.IsNeighbor N 2) (hd : Odd L.discriminant) {x y : V}
    (hx : x ∈ N.carrier) (hxL : x ∉ L.carrier) (hy : y ∈ L.carrier) (hyN : y ∉ N.carrier) :
    ∃ c : ℤ, L.form x y = c + 1 / 2 := by
  rcases Submodule.mem_one.mp (N.le_dual hx _ (h.nsmul_mem_left hy).2) with ⟨k, hk⟩
  rw [map_nsmul, ← h.form_eq, eq_intCast, two_nsmul] at hk
  rcases k.even_or_odd' with ⟨c, rfl | rfl⟩ <;> push_cast at hk
  · refine (hxL <| (h.symm.mem_carrier_iff Nat.prime_two
      (h.discriminant_eq ▸ hd.coprime_two_left) hy hyN hx).mpr ⟨c, ?_⟩).elim
    rw [N.isSymm.eq, ← h.form_eq]
    linarith
  · exact ⟨c, by linarith⟩

/-- **A two-neighbour `L` of `I_k ⊕ P` has a vector of norm `1`**, for `k ≥ 1`, if `P` is a positive
definite lattice of odd discriminant, every vector of `ℚP` is within norm `r` of `P`, and
`k / 4 + r < 2`. Here `I_k ⊕ P` is any lattice `N` given with an isometry. If no unit vector `eᵢ` of
`I_k` lies in `L`, then a vector `(a, x) ∈ L` outside `N` has half-integral coordinates `aᵢ`
(`TauCeti.IntegralLattice.IsNeighbor.exists_form_eq_add_half`). For `w ∈ P` within norm `r` of `x`,
either `(a - (½, …, ½), w)` or its sum with `e₁` lies in `L`, and its difference with `(a, x)` has a
positive integral norm that is at most `k / 4 + r`. -/
lemma IsNeighbor.nonempty_vectorsOfNorm_one (h : L.IsNeighbor N 2) {W : Type*} [AddCommGroup W]
    [Module ℚ W] {P : IntegralLattice W} (hP : P.IsPosDef) (hd : Odd P.discriminant)
    (e : Isometry ((unitLattice ι).orthogonalSum P) N) {r : ℚ}
    (hr : ∀ x, ∃ w ∈ P.carrier, P.norm (x - w) ≤ r) (hι : Fintype.card ι / 4 + r < 2) :
    (L.vectorsOfNorm 1).Nonempty := by
  classical
  have hdL : Odd L.discriminant := by
    simpa [h.discriminant_eq, ← e.discriminant_eq] using hd
  have hform (x z : (ι → ℚ) × W) : L.form (e x) (e z) = ∑ i, x.1 i * z.1 i + P.form x.2 z.2 := by
    simp [h.form_eq]
  have hu (i : ι) : e (Pi.single i 1, 0) ∈ N.carrier :=
    (e.apply_mem_carrier_iff _).mpr ⟨single_one_mem_unitLattice_carrier ι i, P.carrier.zero_mem⟩
  by_contra h1
  have hL (i : ι) : e (Pi.single i 1, 0) ∉ L.carrier := fun hi ↦ h1
    ⟨⟨_, hi⟩, mem_vectorsOfNorm.mpr <| by simp [norm_apply, hform, Pi.single_apply]⟩
  rcases h.symm.exists_mem_notMem (by norm_num) with ⟨y, hy, hyN⟩
  rcases e.surjective y with ⟨⟨a, x⟩, rfl⟩
  have hc (i : ι) : ∃ c : ℤ, a i = c + 1 / 2 := by
    simpa [hform, Pi.single_apply] using h.exists_form_eq_add_half hdL (hu i) (hL i) hy hyN
  choose c hc using hc
  rcases hr x with ⟨w, hw, hwr⟩
  have hb : ∃ b : ι → ℚ, (∀ i, b i = c i ∨ b i = c i + 1) ∧ e (b, w) ∈ L.carrier := by
    by_cases hm : e (fun i ↦ (c i : ℚ), w) ∈ L.carrier
    · exact ⟨_, fun _ ↦ Or.inl rfl, hm⟩
    · have hmN : e (fun i ↦ (c i : ℚ), w) ∈ N.carrier := (e.apply_mem_carrier_iff _).mpr
        ⟨(mem_unitLattice_carrier_iff ι _).mpr fun i ↦ ⟨c i, rfl⟩, hw⟩
      refine ⟨(fun i ↦ (c i : ℚ)) + Pi.single (Classical.arbitrary ι) 1, fun i ↦ ?_, ?_⟩
      · by_cases hi : i = Classical.arbitrary ι <;> simp [hi]
      · simpa [← map_add] using (h.symm.add_mem_inf_of_notMem hmN hm (hu _) (hL _)).2
  rcases hb with ⟨b, hb, hbL⟩
  let s : L := ⟨e (a - b, x - w), by simpa [← map_sub] using sub_mem hy hbL⟩
  have hs : (L.integralForm s s : ℚ) = Fintype.card ι / 4 + P.norm (x - w) := by
    have hab (i : ι) : (a i - b i) * (a i - b i) = 1 / 4 := by
      rcases hb i with h | h <;> rw [h, hc] <;> ring1
    rw [integralForm_cast, norm_apply]
    simp [s, hform, hab, div_eq_mul_inv]
  have hw0 : 0 ≤ P.norm (x - w) := hP.nonneg _
  have hι0 : (0 : ℚ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos
  have hs0 : (0 : ℚ) < L.integralForm s s := by
    linarith
  have hs2 : (L.integralForm s s : ℚ) < 2 := by
    linarith
  norm_cast at hs0 hs2
  exact h1 ⟨s, L.mem_vectorsOfNorm_one_iff.mpr <| by omega⟩

/-- **A two-neighbour of `I_k ⊕ E₈` with `1 ≤ k ≤ 3` has a vector of norm `1`**: every vector of
`ℚE₈` is within norm `1` of `E₈`, and `3 / 4 + 1 < 2`. -/
lemma IsNeighbor.nonempty_vectorsOfNorm_one_of_card_le_three (h : L.IsNeighbor N 2)
    (hι : Fintype.card ι ≤ 3) (e : Isometry ((unitLattice ι).orthogonalSum typeE₈RootLattice) N) :
    (L.vectorsOfNorm 1).Nonempty := by
  have hι3 : (Fintype.card ι : ℚ) ≤ 3 := by
    exact_mod_cast hι
  exact h.nonempty_vectorsOfNorm_one isPosDef_typeE₈RootLattice (by simp) e
    exists_norm_sub_le_one_typeE₈RootLattice <| by linarith

/-- **A positive definite lattice of rank between `2` and `12` and determinant at most `3` has a
vector of norm `2` or `4`.** Its even sublattice has index at most `2`, so determinant at most `12`,
and its minimum is less than `6` by Hermite's inequality
`3 ^ (n choose 2) · (min L)ⁿ ≤ 4 ^ (n choose 2) · det L`. -/
lemma IsPosDef.exists_integralNorm_eq_two_or_eq_four (hL : L.IsPosDef) (hd : L.determinant ≤ 3)
    (h2 : 2 ≤ finrank ℤ L) (h12 : finrank ℤ L ≤ 12) :
    ∃ x : L, L.integralNorm x = 2 ∨ L.integralNorm x = 4 := by
  have hE : L.evenSublattice.IsPosDef := by
    rwa [IsPosDef, evenSublattice_form]
  have hrank : finrank ℤ L.evenSublattice = finrank ℤ L := by
    rw [finrank_carrier, finrank_carrier]
  have : Nontrivial L.evenSublattice := nontrivial_of_finrank_pos (R := ℤ) <| by omega
  have hdet : L.evenSublattice.determinant ≤ 12 := by
    rw [determinant_eq_mul_relIndex_sq _ _ L.evenSublattice_form L.evenSublattice_carrier_le]
    have hidx : L.evenSublattice.carrier.toAddSubgroup.relIndex L.carrier.toAddSubgroup ≤ 2 :=
      L.relIndex_evenSublattice_le_two
    interval_cases L.evenSublattice.carrier.toAddSubgroup.relIndex L.carrier.toAddSubgroup <;> omega
  have hmin : L.evenSublattice.minimum < 6 := by
    by_contra! h
    have h6 : (6 : ℤ) ≤ L.evenSublattice.minimum := by
      exact_mod_cast h
    have hH : 3 ^ (finrank ℤ L).choose 2 * (L.evenSublattice.minimum : ℤ) ^ finrank ℤ L ≤
        4 ^ (finrank ℤ L).choose 2 * L.evenSublattice.determinant :=
      hrank ▸ hE.three_pow_mul_minimum_pow_le
    grw [← h6, hdet] at hH
    interval_cases finrank ℤ L <;> norm_num [Nat.choose_two_right] at hH
  have hge : 2 ≤ L.evenSublattice.minimum := hE.two_le_minimum L.isEven_evenSublattice
  rcases hE.isPosSemidef.exists_ne_zero_integralNorm_eq_minimum with ⟨x, -, hx⟩
  rcases (L.evenSublattice.even_integralNorm_iff x).mpr
    (L.isEven_evenSublattice.exists_norm_eq_two_mul x) with ⟨z, hz⟩
  refine ⟨inclusion L.evenSublattice_carrier_le x, ?_⟩
  rw [integralNorm_apply, integralForm_inclusion _ _ L.evenSublattice_form, ← integralNorm_apply]
  omega

/-- Let `N` be positive definite of rank between `3` and `13` and determinant `4`, and `x` a vector
of norm `2` that pairs evenly with `N`. Then `N = ℤx ⊕ T`, where `T` has determinant `2`, and `T`
has a vector of norm `2` or `4`. -/
private lemma IsPosDef.exists_integralForm_eq_zero_of_determinant_eq_four (hN : N.IsPosDef)
    (hd : N.determinant = 4) {x : N} (hx : N.integralForm x x = 2)
    (hdvd : ∀ y, 2 ∣ N.integralForm x y) (h3 : 3 ≤ finrank ℤ N) (h13 : finrank ℤ N ≤ 13) :
    ∃ t : N, N.integralForm x t = 0 ∧ (N.integralNorm t = 2 ∨ N.integralNorm t = 4) := by
  let T : Submodule ℤ N := N.integralForm.orthogonal (ℤ ∙ x)
  have hdet : 2 * (ofIntegralForm _ (N.isSymm_integralForm.restrict T)).determinant = 4 := by
    rw [← hd, ← hx, ← N.determinant_eq_integralForm_mul_determinant_orthogonal x (by simp [hx])
      (by rwa [hx])]
  have hrank : finrank ℤ T + 1 = finrank ℤ N :=
    N.finrank_orthogonal_span_singleton_add_one x fun h ↦ by simp [h] at hx
  rw [(ofIntegralForm.carrierEquiv _ (N.isSymm_integralForm.restrict T)).finrank_eq] at hrank
  rcases (hN.isPosDef_ofIntegralForm_restrict T).exists_integralNorm_eq_two_or_eq_four
    (by omega) (by omega) (by omega) with ⟨y, hy⟩
  rcases (ofIntegralForm.carrierEquiv _ _).surjective y with ⟨t, rfl⟩
  rw [integralNorm_apply, ofIntegralForm.integralForm_carrierEquiv, BilinForm.restrict_apply,
    LinearMap.domRestrict_apply, ← integralNorm_apply] at hy
  exact ⟨t, t.property x (Submodule.mem_span_singleton_self x), hy⟩

/-- **A nonzero positive definite unimodular lattice of rank at most `12` has a vector of norm
`4`.** In rank at most `2` it is twice a vector of norm `1`. In higher rank there is a vector of
norm `4` or a vector `r` of norm `2`
(`TauCeti.IntegralLattice.IsPosDef.exists_integralNorm_eq_two_or_eq_four`). In the second case the
vectors that pair evenly with `r` form a sublattice of determinant `4`, in which `r` is orthogonal
to a vector `s` of norm `2` or `4`, and `r + s` or `s` has norm `4`. -/
lemma IsPosDef.exists_integralNorm_eq_four_of_isUnimodular [Nontrivial L] (hL : L.IsPosDef)
    (hU : L.IsUnimodular) (h12 : finrank ℤ L ≤ 12) : ∃ x : L, L.integralNorm x = 4 := by
  by_cases h3 : finrank ℤ L < 3
  · rcases hL.isPosSemidef.exists_ne_zero_integralNorm_eq_minimum with ⟨x, -, hx⟩
    rw [hL.minimum_eq_one_of_isUnimodular_of_finrank_le_five hU (by omega)] at hx
    exact ⟨(2 : ℤ) • x, by simp [hx]⟩
  have hd : L.determinant = 1 := hL.determinant_eq_one_of_isUnimodular hU
  rcases hL.exists_integralNorm_eq_two_or_eq_four (by omega) (by omega) h12 with ⟨r, hr | hr⟩
  swap
  · exact ⟨r, hr⟩
  have : L.IsNondegenerate := ⟨hU.nondegenerate⟩
  have hw : ∃ w, IsCoprime (L.integralForm r w) (2 : ℕ) :=
    L.exists_isCoprime_integralForm Nat.prime_two
      (L.isUnimodular_iff_discriminant_eq_one.mp hU ▸ Nat.coprime_one_right 2) fun y hy ↦ by
        rw [hy, integralNorm_zsmul] at hr
        omega
  rcases hw with ⟨w, hw⟩
  let N : IntegralLattice V := L.restrictFull (L.neighborKernel 2 r) (L.neighborKernel_le 2 r)
  have hNr : N.carrier = L.neighborKernel 2 r := restrictFull_carrier ..
  have hNL : N.carrier ≤ L.carrier := hNr.trans_le <| L.neighborKernel_le 2 r
  have hform : N.form = L.form := restrictFull_form ..
  have hN : N.IsPosDef := by
    rwa [IsPosDef, hform]
  have hNd : N.determinant = 4 := by
    simp [determinant_eq_mul_relIndex_sq N L hform hNL, hd, hNr, L.relIndex_neighborKernel 2 hw]
  have hrank : finrank ℤ N = finrank ℤ L := by
    rw [finrank_carrier, finrank_carrier]
  have hB (x y : N) : L.integralForm (inclusion hNL x) (inclusion hNL y) = N.integralForm x y :=
    integralForm_inclusion N L hform hNL x y
  let x : N := ⟨r, hNr.ge <| L.coe_mem_neighborKernel_self 2 <| by simp [hr]⟩
  rcases hN.exists_integralForm_eq_zero_of_determinant_eq_four hNd
    (by rwa [← hB, ← integralNorm_apply])
    (fun y ↦ hB x y ▸ (L.coe_mem_neighborKernel_iff 2 r _).mp (hNr.le y.property)) (by omega)
    (by omega) with ⟨t, hxt, ht⟩
  rw [integralNorm_apply, ← hB, ← integralNorm_apply] at ht
  rcases ht with ht | ht
  · have hrt : L.integralForm r (inclusion hNL t) = 0 := (hB x t).trans hxt
    exact ⟨r + inclusion hNL t, by simp [integralNorm_add, hr, ht, hrt]⟩
  · exact ⟨_, ht⟩

/-- **A nonzero positive definite unimodular lattice `L` of rank at most `12` without vectors of
norm `1` has a two-neighbour with a vector of norm `1`**: the neighbour along a vector `v ∈ L` of
norm `4`, which contains `v / 2`. -/
lemma IsPosDef.exists_isNeighbor_nonempty_vectorsOfNorm_one [Nontrivial L] (hL : L.IsPosDef)
    (hU : L.IsUnimodular) (h1 : L.vectorsOfNorm 1 = ∅) (hn : finrank ℤ L ≤ 12) :
    ∃ M : IntegralLattice V, L.IsNeighbor M 2 ∧ (M.vectorsOfNorm 1).Nonempty := by
  rcases hL.exists_integralNorm_eq_four_of_isUnimodular hU hn with ⟨v, hv⟩
  have h4 : ((2 : ℕ) : ℤ) ^ 2 ∣ L.integralNorm v := by
    simp [hv]
  have : L.IsNondegenerate := ⟨hU.nondegenerate⟩
  have hw : ∃ w, IsCoprime (L.integralForm v w) (2 : ℕ) :=
    L.exists_isCoprime_integralForm Nat.prime_two
      (L.isUnimodular_iff_discriminant_eq_one.mp hU ▸ Nat.coprime_one_right 2) fun y hy ↦ by
        rw [hy, integralNorm_zsmul] at hv
        simpa [h1] using L.mem_vectorsOfNorm_intCast.mpr (by omega : L.integralNorm y = 1)
  rcases hw with ⟨w, hw⟩
  refine ⟨L.neighbor 2 v h4, isNeighbor_neighbor h4 hw, ⟨_, inv_smul_mem_neighbor_carrier h4⟩,
    mem_vectorsOfNorm.mpr ?_⟩
  rw [norm_smul, norm_def, neighbor_form, ← norm_def, ← integralNorm_cast, hv]
  norm_num

/-- **A nonzero positive definite unimodular lattice of rank at most `11` without vectors of norm
`1` is `E₈`.** Tau Ceti has this in rank at most `9`. In rank `10` or `11`, a two-neighbour of the
lattice with a vector of norm `1` is, by induction, `I_k ⊕ M₀` with `k ≥ 1` and `M₀` either `0` or
`E₈`. The first is impossible, as `4` does not divide the rank, and the second by
`TauCeti.IntegralLattice.IsNeighbor.nonempty_vectorsOfNorm_one_of_card_le_three`. -/
lemma IsPosDef.nonempty_isometry_typeE₈RootLattice_of_finrank_le_eleven [Nontrivial L]
    (hL : L.IsPosDef) (hU : L.IsUnimodular) (h1 : L.vectorsOfNorm 1 = ∅) (hn : finrank ℤ L ≤ 11) :
    Nonempty (Isometry typeE₈RootLattice L) := by
  induction hd : finrank ℤ L using Nat.strong_induction_on generalizing V L with
  | _ n ih =>
    by_cases h9 : finrank ℤ L ≤ 9
    · exact hL.nonempty_isometry_typeE₈RootLattice_of_vectorsOfNorm_one_eq_empty hU h1 h9
    rcases hL.exists_isNeighbor_nonempty_vectorsOfNorm_one hU h1 (by omega) with ⟨M, hN, h1M⟩
    have hM : M.IsPosDef := by
      rwa [IsPosDef, ← hN.form_eq]
    have hMU : M.IsUnimodular := hN.isUnimodular hU
    have hrank :
        finrank ℤ M.unitNormSubmodule + finrank ℤ M.unitNormComplement = finrank ℤ L := by
      rw [hM.finrank_unitNormSubmodule_add_finrank_unitNormComplement, finrank_carrier,
        finrank_carrier]
    have hk : 0 < finrank ℤ M.unitNormSubmodule := (Nat.mul_pos_iff_of_pos_left two_pos).mp <|
      hM.two_mul_finrank_unitNormSubmodule ▸ h1M.ncard_pos (hM.finite_vectorsOfNorm 1)
    rcases subsingleton_or_nontrivial M.unitNormComplement with h0 | h0
    · rcases hM.nonempty_isometry_unitLattice_of_unitNormSubmodule_eq_top
        (hM.unitNormSubmodule_eq_top_iff.mpr h0) with ⟨e⟩
      have h4 : 4 ∣ finrank ℤ L := by
        simpa [finrank_carrier] using four_dvd_of_isNeighbor_of_isometry_unitLattice e hN h1
      omega
    · rcases ih _ (by omega) hM.isPosDef_unitNormComplement
        (hM.isUnimodular_unitNormComplement_iff.mpr hMU) M.vectorsOfNorm_one_unitNormComplement
        (by omega) rfl with ⟨e⟩
      have h8 : finrank ℤ M.unitNormComplement = 8 := by
        rw [← e.finrank_carrier_eq, finrank_carrier, finrank_fin_fun]
      have : Nonempty (Fin (finrank ℤ M.unitNormSubmodule)) := Fin.pos_iff_nonempty.mp hk
      exact ((hN.nonempty_vectorsOfNorm_one_of_card_le_three (by rw [Fintype.card_fin]; omega) <|
        ((Isometry.refl _).orthogonalSum e).trans hM.unitNormDecomposition).ne_empty h1).elim

/-- **A positive definite unimodular lattice of rank `n ≤ 11` is `Iₙ` or `I_{n-8} ⊕ E₈`**: the
orthogonal complement of its vectors of norm `1` is unimodular without vectors of norm `1`, so it is
`0` or `E₈`. -/
lemma IsPosDef.nonempty_isometry_of_isUnimodular_of_finrank_le_eleven (hL : L.IsPosDef)
    (hU : L.IsUnimodular) (hn : finrank ℤ L ≤ 11) : Nonempty
      (Isometry (unitLattice (Fin (finrank ℤ L))) L) ∨ Nonempty
        (Isometry ((unitLattice (Fin (finrank ℤ L - 8))).orthogonalSum typeE₈RootLattice) L) := by
  rcases subsingleton_or_nontrivial L.unitNormComplement with h0 | h0
  · exact Or.inl <| hL.nonempty_isometry_unitLattice_of_unitNormSubmodule_eq_top <|
      hL.unitNormSubmodule_eq_top_iff.mpr h0
  · have hrank : finrank ℤ L.unitNormSubmodule + finrank ℤ L.unitNormComplement = finrank ℤ L :=
      hL.finrank_unitNormSubmodule_add_finrank_unitNormComplement
    rcases hL.isPosDef_unitNormComplement.nonempty_isometry_typeE₈RootLattice_of_finrank_le_eleven
      (hL.isUnimodular_unitNormComplement_iff.mpr hU) L.vectorsOfNorm_one_unitNormComplement
      (by omega) with ⟨e⟩
    have hk : finrank ℤ L.unitNormSubmodule = finrank ℤ L - 8 := by
      rw [← hrank, ← e.finrank_carrier_eq, finrank_carrier, finrank_fin_fun, Nat.add_sub_cancel]
    exact Or.inr ⟨hk ▸ ((Isometry.refl _).orthogonalSum e).trans hL.unitNormDecomposition⟩

end TauCeti.IntegralLattice
