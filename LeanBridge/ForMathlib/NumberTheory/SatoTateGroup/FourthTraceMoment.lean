import LeanBridge.ForMathlib.NumberTheory.SatoTateGroup.ConjugationRepresentation
import LeanBridge.ForMathlib.NumberTheory.SatoTateGroup.HodgeCondition
import LeanBridge.ForMathlib.NumberTheory.SatoTateGroup.MatrixLieAlgebra

/-!
# Larsen's alternative for the fourth trace moment of a Sato–Tate group

The fourth trace moment of a Sato–Tate group `G` is `E[t⁴]`, the expected value of the fourth power
of the trace of a random element (`SatoTateGroup.fourthTraceMoment`). LMFDB
`st_group.fourth_trace_moment` states two facts about it, known as *Larsen's alternative*:

* if `E[t⁴] ≤ 5`, then `G` is irreducible;
* if `G` has odd weight, then `E[t⁴] = 3` for `G = USp(2g)`, and `E[t⁴] > 3` otherwise.

The first holds in every positive degree; in degree `0` the moment is `0`. The second needs two
hypotheses that the knowl does not state:

* `2g ≥ 4`: the moment is `2` for `USp(2)`, and `3` for the normaliser of `U(1)` in `USp(2)`;
* `G` is infinite: some finite subgroups of `USp(2g)` have moment `3` too, such as `SL₂(𝔽₉)` in
  `USp(4)` and the double cover of the Hall–Janko group in `USp(6)`. The Sato–Tate group of a motive
  of odd weight and positive degree is infinite, as it satisfies the Hodge condition
  (`SatoTateGroup.HodgeCondition`): its Hodge circle passes through `1` and `-1`.

The trace is real, as `G` preserves a nondegenerate bilinear form. So `E[t⁴] = E[|t|⁴]` is the
dimension of the algebra of the linear endomorphisms of the matrices `M_d(ℂ)` that commute with the
conjugation by `G` (`ConjugationRepresentation.lean`).

* If `ℂ^d` is reducible, this dimension is at least `6`.
* On `USp(2g)` with `g ≥ 2`, `t²` is the sum of the irreducible characters of highest weights `2ω₁`,
  `ω₂` and `0`. They are real, as `x` and `x⁻¹` have the same characteristic polynomial, so
  `E[t⁴] = 3` by orthonormality.
* In odd weight, let `𝔰𝔭(2g)` be the space of the matrices `X` with `XᵀΩ = -ΩX`, for the symplectic
  form `Ω`, and `𝔤_ℂ` the complex span of the Lie algebra of `G`. In the chain
  `0 ⊆ 𝔤_ℂ ⊆ 𝔰𝔭(2g) ⊆ 𝔰𝔭(2g) + ℂ ⊆ M_{2g}(ℂ)` of subspaces stable under `G`, the first inclusion is
  strict if `G` is infinite, the second unless `G = USp(2g)` (`MatrixLieAlgebra.lean`), the third
  for `g ≥ 1` and the fourth for `g ≥ 2`. So `E[t⁴] ≥ 4`.

The moment is a complex number in Lean, and the inequalities are those of the partial order of `ℂ`
(the scope `ComplexOrder`): for a real number `a`, `a ≤ z` means that `z` is real and at least `a`.

## Main definitions

* `SatoTateGroup.IsIrreducible`: the standard representation of `G` on `ℂ^d` is irreducible.

## Main results

* `SatoTateGroup.fourthTraceMoment_eq_finrank`: the fourth trace moment is the dimension of the
  algebra of equivariant endomorphisms of the matrices.
* `SatoTateGroup.isIrreducible_of_fourthTraceMoment_le_five` (LMFDB `st_group.fourth_trace_moment`):
  a Sato–Tate group of positive degree with `E[t⁴] ≤ 5` is irreducible.
* `SatoTateGroup.symplecticMomentMatrix_eq_one`: the moment matrix of `USp(2g)` is the identity.
* `SatoTateGroup.fourthTraceMoment_eq_card`: if `t²` is a sum of distinct irreducible characters of
  `USp(2g)`, then the fourth trace moment of `USp(2g)` is their number.
* `SatoTateGroup.fourthTraceMoment_eq_three` (LMFDB `st_group.fourth_trace_moment`): `E[t⁴] = 3` for
  `USp(2g)` with `g ≥ 2`.
* `SatoTateGroup.fourthTraceMoment_eq_two`: `E[t⁴] = 2` for `USp(2)`.
* `SatoTateGroup.three_lt_fourthTraceMoment` (LMFDB `st_group.fourth_trace_moment`): `E[t⁴] > 3` for
  every infinite Sato–Tate group of odd weight and degree at least `4` other than `USp(2g)`.
* `SatoTateGroup.HodgeCondition.infinite`: a Sato–Tate group of odd weight and positive degree with
  the Hodge condition is infinite.
* `SatoTateGroup.HodgeCondition.three_lt_fourthTraceMoment` (LMFDB `st_group.fourth_trace_moment`):
  so `E[t⁴] > 3` for such a group of degree at least `4` other than `USp(2g)`.
* `SatoTateGroup.HodgeCondition.fourthTraceMoment_eq_three_iff`: `E[t⁴] = 3` characterises `USp(2g)`
  among these groups.

## References

* M. Larsen, *The normal distribution as a limit of generalized Sato–Tate measures*, preprint.
* N. M. Katz, *Larsen's alternative, moments, and the monodromy of Lefschetz pencils*, in:
  Contributions to automorphic forms, geometry, and number theory, Johns Hopkins Univ. Press, 2004,
  521–560, Theorem 1.1.6.
* K. S. Kedlaya, A. V. Sutherland, *Hyperelliptic curves, L-polynomials, and random matrices*,
  arXiv:0803.4462, Theorem 2.
* R. M. Guralnick, P. H. Tiep, *Decompositions of small tensor powers and Larsen's conjecture*,
  Represent. Theory 9 (2005), 138–208, Table I, for the finite groups.
-/

open ContRepresentation Matrix MeasureTheory Module Representation TauCeti

open scoped ComplexConjugate ComplexOrder

namespace SatoTateGroup

variable {r : ℕ} (s : Multiset ℂ) {G : SatoTateGroup} (x : G.toSubgroup)

variable (G) in
/-- A Sato–Tate group `G` of degree `d` is **irreducible** if its standard representation on `ℂ^d`
is irreducible: `d` is positive, and `0` and `ℂ^d` are the only subspaces of `ℂ^d` that are stable
under `G` (LMFDB `st_group.fourth_trace_moment`). -/
def IsIrreducible : Prop :=
  (ofMatrix G.matrixHom).toRepresentation.IsIrreducible

lemma trace_inv : G.trace x⁻¹ = G.trace x := by
  simp [trace_eq_powerSum_one, powerSum, charpoly_matrix_inv]

variable (G) in
/-- **The fourth trace moment of a Sato–Tate group of degree `d` is the dimension of the algebra of
the linear endomorphisms of `M_d(ℂ)` that commute with the conjugation by `G`.** -/
lemma fourthTraceMoment_eq_finrank : G.fourthTraceMoment =
    finrank ℂ (IntertwiningMap (conjMatrix G.matrixHom) (conjMatrix G.matrixHom)) := by
  rw [← integral_trace_mul_trace_sq G.continuous_matrixHom]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h : (G.trace x⁻¹ * G.trace x) ^ 2 = G.trace x ^ 4 := by
    rw [trace_inv]
    ring1
  exact h.symm

/-- **Larsen's alternative, first part** (LMFDB `st_group.fourth_trace_moment`): a Sato–Tate group
of positive degree whose fourth trace moment is at most `5` is irreducible. -/
lemma isIrreducible_of_fourthTraceMoment_le_five (hd : 0 < G.degree) (h : G.fourthTraceMoment ≤ 5) :
    G.IsIrreducible := by
  have : Nonempty (Fin G.degree) := ⟨⟨0, hd⟩⟩
  have : (ofMatrix G.matrixHom).toRepresentation.IsSemisimpleRepresentation :=
    ContRepresentation.isSemisimpleRepresentation_of_continuous _
      (continuous_ofMatrix G.continuous_matrixHom)
  rw [fourthTraceMoment_eq_finrank] at h
  exact isIrreducible_ofMatrix_of_finrank_le_five (by exact_mod_cast h)

/-! ### The unitary symplectic group -/

lemma symplecticSchur_single_zero_two (hr : 0 < r) :
    symplecticSchur (Pi.single ⟨0, hr⟩ 2 : Fin r → ℕ) s = s.sum ^ 2 - s.esymm 2 := by
  have hn : ∑ k, (Pi.single ⟨0, hr⟩ 2 : Fin r → ℕ) k = 2 := by
    simp
  have h₁ {j : ℕ} (hj : 0 < j) (hj' : j ≤ 2) :
      conjugateHighestWeight (Pi.single ⟨0, hr⟩ 2 : Fin r → ℕ) j = 1 := by
    refine Finset.card_eq_one.mpr ⟨⟨0, hr⟩, Finset.ext fun i ↦ ?_⟩
    simp [highestWeight, apply_ite, Fin.le_def, Fin.ext_iff, hj.not_ge, hj']
  rw [symplecticSchur, ← det_submatrix_equiv_self (finCongr hn.symm), det_fin_two]
  simp [h₁, esymmOfInt, Multiset.esymm_one]
  ring1

lemma symplecticSchur_single_one_one (hr : 1 < r) :
    symplecticSchur (Pi.single ⟨1, hr⟩ 1 : Fin r → ℕ) s = s.esymm 2 - 1 := by
  have hn : ∑ k, (Pi.single ⟨1, hr⟩ 1 : Fin r → ℕ) k = 1 := by
    simp
  have h₁ : conjugateHighestWeight (Pi.single ⟨1, hr⟩ 1 : Fin r → ℕ) 1 = 2 := by
    refine Finset.card_eq_two.mpr ⟨⟨0, one_pos.trans hr⟩, ⟨1, hr⟩, by simp, Finset.ext fun i ↦ ?_⟩
    simp [highestWeight, apply_ite, Fin.le_def, Fin.ext_iff, Nat.le_one_iff_eq_zero_or_eq_one]
  rw [symplecticSchur, det_eq_elem_of_card_eq_one (by rw [Fintype.card_fin, hn])
    ⟨0, one_pos.trans_eq hn.symm⟩]
  simp [h₁, esymmOfInt]

lemma conj_symplecticCharacter (hw : Odd G.weight) (c : Fin (G.degree / 2) → ℕ) :
    conj (G.symplecticCharacter c x) = G.symplecticCharacter c x := by
  rcases exists_hasSymplecticMonomial hw (G.degree_eq_of_odd hw) c with ⟨χ, hχ⟩
  have h₁ (y : G.toSubgroup) :
      ambientCharacter G.weight G.degree χ (G.toAmbient y) = G.symplecticCharacter c y :=
    hχ.ambientCharacter_eq (G.toAmbient y)
  have h₂ : ambientCharacter G.weight G.degree χ (G.toAmbient x)⁻¹ =
      conj (ambientCharacter G.weight G.degree χ (G.toAmbient x)) :=
    character_apply_inv _ _ χ.model.isUnitary _
  rw [← h₁, ← h₂, ← map_inv, h₁, symplecticCharacter, charpoly_matrix_inv]
  exact (h₁ x).symm

lemma continuous_symplecticCharacter (hw : Odd G.weight) (c : Fin (G.degree / 2) → ℕ) :
    Continuous (G.symplecticCharacter c) := by
  rcases exists_hasSymplecticMonomial hw (G.degree_eq_of_odd hw) c with ⟨χ, hχ⟩
  have h₁ :
      G.symplecticCharacter c = fun x ↦ ambientCharacter G.weight G.degree χ (G.toAmbient x) :=
    funext fun x ↦ (hχ.ambientCharacter_eq (G.toAmbient x)).symm
  exact h₁ ▸ (ambientCharacter G.weight G.degree χ).continuous.comp
    (continuous_inclusion G.le_ambientGroup)

lemma integral_toAmbient (h : G.toSubgroup = G.ambient) (f : ambientGroup G.weight G.degree → ℂ) :
    ∫ x, f (G.toAmbient x) ∂haarProb G.toSubgroup =
      ∫ a, f a ∂haarProb (ambientGroup G.weight G.degree) := by
  rcases G with ⟨w, d, _, H, _, _⟩
  have h : H = ambientGroup w d := h
  subst h
  rfl

/-- **The moment matrix of `USp(2g)` is the identity matrix**, by the orthonormality of the
irreducible characters. -/
lemma symplecticMomentMatrix_eq_one (hw : Odd G.weight) (h : G.toSubgroup = G.ambient) :
    G.symplecticMomentMatrix = 1 := by
  ext c c'
  rcases exists_hasSymplecticMonomial hw (G.degree_eq_of_odd hw) c with ⟨χ, hχ⟩
  rcases exists_hasSymplecticMonomial hw (G.degree_eq_of_odd hw) c' with ⟨ψ, hψ⟩
  have h₁ : G.symplecticMomentMatrix c c' = ∫ a, ambientCharacter G.weight G.degree χ a *
      conj (ambientCharacter G.weight G.degree ψ a) ∂haarProb (ambientGroup G.weight G.degree) := by
    rw [← integral_toAmbient h]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have h₂ : ambientCharacter G.weight G.degree χ (G.toAmbient x) = G.symplecticCharacter c x :=
      hχ.ambientCharacter_eq (G.toAmbient x)
    have h₃ : ambientCharacter G.weight G.degree ψ (G.toAmbient x) = G.symplecticCharacter c' x :=
      hψ.ambientCharacter_eq (G.toAmbient x)
    simp [h₂, h₃, conj_symplecticCharacter x hw]
  rw [h₁]
  by_cases hc : c = c'
  · subst hc
    rw [hχ.eq_of_eq hψ, integral_ambientCharacter_mul_conj_self, one_apply_eq]
  · have h₂ : ψ ≠ χ := by
      rintro rfl
      exact hc (hχ.eq hψ)
    rw [integral_ambientCharacter_mul_conj_of_ne _ _ h₂, one_apply_ne hc]

/-- **The fourth trace moment of `USp(2g)` is the number of irreducible characters of which `t²` is
the sum**, when these are distinct. -/
lemma fourthTraceMoment_eq_card (hw : Odd G.weight) (h : G.toSubgroup = G.ambient) {ι : Type*}
    [Fintype ι] {c : ι → Fin (G.degree / 2) → ℕ} (hc : c.Injective)
    (ht : ∀ x, G.trace x ^ 2 = ∑ i, G.symplecticCharacter (c i) x) :
    G.fourthTraceMoment = Fintype.card ι := by
  classical
  let χ : ι → G.toSubgroup → ℂ := fun i ↦ G.symplecticCharacter (c i)
  have hχ (i : ι) : Continuous (χ i) := continuous_symplecticCharacter hw _
  have h₁ (x : G.toSubgroup) : (G.trace ^ 4) x = ∑ i, ∑ j, χ i x * χ j x :=
    (pow_mul (G.trace x) 2 2).trans <| (congrArg (· ^ 2) (ht x)).trans <| (sq _).trans <|
      Finset.sum_mul_sum _ _ _ _
  have h₂ (i j : ι) : Integrable (fun x ↦ χ i x * χ j x) (haarProb G.toSubgroup) :=
    ((hχ i).mul (hχ j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₃ : G.fourthTraceMoment = ∑ i, ∑ j, G.symplecticMomentMatrix (c i) (c j) := by
    rw [fourthTraceMoment, traceMoment, moment, expectation, funext h₁,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h₂ i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ h₂ i j
  have h₄ (i j : ι) : G.symplecticMomentMatrix (c i) (c j) = if i = j then 1 else 0 := by
    rw [symplecticMomentMatrix_eq_one hw h]
    exact Matrix.one_apply.trans (by simp [hc.eq_iff])
  simp [h₃, h₄]

/-- **The fourth trace moment of `USp(2g)` is `3` for `g ≥ 2`** (LMFDB
`st_group.fourth_trace_moment`). -/
lemma fourthTraceMoment_eq_three (hw : Odd G.weight) (hd : 2 < G.degree)
    (h : G.toSubgroup = G.ambient) : G.fourthTraceMoment = 3 := by
  have hr : 1 < G.degree / 2 := by
    have h₁ : G.degree = G.degree / 2 + G.degree / 2 := G.degree_eq_of_odd hw
    omega
  let c : Fin 3 → Fin (G.degree / 2) → ℕ :=
    ![Pi.single ⟨0, one_pos.trans hr⟩ 2, Pi.single ⟨1, hr⟩ 1, 0]
  have hc : c.Injective := fun i j hij ↦ by
    have h₁ : c i ⟨0, one_pos.trans hr⟩ = c j ⟨0, one_pos.trans hr⟩ := congrFun hij _
    have h₂ : c i ⟨1, hr⟩ = c j ⟨1, hr⟩ := congrFun hij _
    clear hij
    fin_cases i <;> fin_cases j <;> simp_all [c]
  refine (fourthTraceMoment_eq_card hw h hc fun x ↦ ?_).trans (by simp)
  have h₁ : G.trace x = (G.matrix x).charpoly.roots.sum := trace_eq_sum_roots_charpoly _
  have h₂ : ∑ i, G.symplecticCharacter (c i) x = G.symplecticCharacter (Pi.single ⟨0, _⟩ 2) x +
      G.symplecticCharacter (Pi.single ⟨1, hr⟩ 1) x + G.symplecticCharacter 0 x :=
    Fin.sum_univ_three _
  rw [h₁, h₂, symplecticCharacter, symplecticCharacter, symplecticCharacter,
    symplecticSchur_single_zero_two, symplecticSchur_single_one_one, symplecticSchur_zero]
  ring1

/-- **The fourth trace moment of `USp(2)` is `2`**, so the value `3` of LMFDB
`st_group.fourth_trace_moment` needs `g ≥ 2`. -/
lemma fourthTraceMoment_eq_two (hw : Odd G.weight) (hd : G.degree = 2)
    (h : G.toSubgroup = G.ambient) : G.fourthTraceMoment = 2 := by
  have hr : 0 < G.degree / 2 := by
    omega
  let c : Fin 2 → Fin (G.degree / 2) → ℕ := ![Pi.single ⟨0, hr⟩ 2, 0]
  have hc : c.Injective := fun i j hij ↦ by
    have h₁ : c i ⟨0, hr⟩ = c j ⟨0, hr⟩ := congrFun hij _
    clear hij
    fin_cases i <;> fin_cases j <;> simp_all [c]
  refine (fourthTraceMoment_eq_card hw h hc fun x ↦ ?_).trans (by simp)
  have h₁ : G.trace x = (G.matrix x).charpoly.roots.sum := trace_eq_sum_roots_charpoly _
  have h₂ : ∑ i, G.symplecticCharacter (c i) x = G.symplecticCharacter (Pi.single ⟨0, hr⟩ 2) x +
      G.symplecticCharacter 0 x :=
    Fin.sum_univ_two _
  have h₃ : (G.matrix x).charpoly.roots.esymm 2 = 1 :=
    (esymm_roots_charpoly_sub (g := 1) hw hd (G.toAmbient x) zero_le_two).trans
      (Multiset.esymm_zero _)
  rw [h₁, h₂, symplecticCharacter, symplecticCharacter, symplecticSchur_single_zero_two,
    symplecticSchur_zero, h₃, sub_add_cancel]

/-! ### The other groups of odd weight -/

lemma add_eq_zero_of_isSkewAdjoint_diagonal (hw : Odd G.weight) {v : Fin G.degree → ℂ}
    (hv : (ambientForm G.weight G.degree).IsSkewAdjoint (diagonal v)) {i : ℕ}
    (hi : i + G.degree / 2 < G.degree) :
    v ⟨i, (Nat.le_add_right _ _).trans_lt hi⟩ + v ⟨i + G.degree / 2, hi⟩ = 0 := by
  have h : -v ⟨i, (Nat.le_add_right _ _).trans_lt hi⟩ = v ⟨i + G.degree / 2, hi⟩ := by
    simpa [ambientForm, hw, satoTateForm] using
      congrFun₂ hv ⟨i, (Nat.le_add_right _ _).trans_lt hi⟩ ⟨i + G.degree / 2, hi⟩
  rw [← h, add_neg_cancel]

lemma four_le_finrank_intertwiningMap_conjMatrix [Infinite G.toSubgroup] (hw : Odd G.weight)
    (hd : 2 < G.degree) (h : G.toSubgroup ≠ G.ambient) :
    4 ≤ finrank ℂ (IntertwiningMap (conjMatrix G.matrixHom) (conjMatrix G.matrixHom)) := by
  have : (conjMatrix G.matrixHom).IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_conjMatrix G.continuous_matrixHom
  let Ω : Matrix (Fin G.degree) (Fin G.degree) ℂ := ambientForm G.weight G.degree
  let S₀ : Subrepresentation (conjMatrix G.matrixHom) :=
    ⟨Submodule.span ℂ {1}, fun g Y hY ↦ by
      rcases Submodule.mem_span_singleton.mp hY with ⟨c, rfl⟩
      have h₁ : G.matrix g * G.matrix g⁻¹ = 1 := congrArg G.matrix (mul_inv_cancel g)
      rwa [conjMatrix_apply, matrixHom_apply, matrixHom_apply, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, h₁]⟩
  let S₁ : Subrepresentation (conjMatrix G.matrixHom) :=
    ⟨Submodule.span ℂ G.matrixLieAlgebra, fun g _ hY ↦ (Submodule.map_span_le _ _ _).mpr
      (fun _ hX ↦ Submodule.subset_span (conj_mem_matrixLieAlgebra g hX))
        (Submodule.mem_map_of_mem hY)⟩
  let S₂ : Subrepresentation (conjMatrix G.matrixHom) :=
    ⟨skewAdjointMatricesSubmodule Ω, fun g _ hX ↦ (mem_skewAdjointMatricesSubmodule _ _).mpr <|
      isSkewAdjoint_conj g ((mem_skewAdjointMatricesSubmodule _ _).mp hX)⟩
  have h₁ : ⊥ < S₁ := by
    rcases G.exists_mem_matrixLieAlgebra_ne_zero with ⟨X, hX, hX'⟩
    exact bot_lt_iff_ne_bot.mpr fun h₂ ↦ hX' <| (Submodule.mem_bot ℂ).mp <|
      (congrArg Subrepresentation.toSubmodule h₂).le (Submodule.subset_span hX)
  have h₂ : S₁ < S₂ := by
    refine lt_of_le_not_ge ?_ fun h₃ ↦ h (toSubgroup_eq_ambient hw h₃)
    exact Submodule.span_le.mpr fun X hX ↦
      (mem_skewAdjointMatricesSubmodule _ _).mpr (isSkewAdjoint_ambientForm hX)
  have h₃ : S₂ < S₂ ⊔ S₀ := by
    refine left_lt_sup.mpr fun h₃ ↦ ?_
    have h₄ : Ω.IsSkewAdjoint (diagonal fun _ ↦ 1) :=
      (mem_skewAdjointMatricesSubmodule _ _).mp (h₃ (Submodule.mem_span_singleton_self _))
    have h₅ : (1 : ℂ) + 1 = 0 := add_eq_zero_of_isSkewAdjoint_diagonal (i := 0) hw h₄ (by omega)
    norm_num at h₅
  have h₄ : S₂ ⊔ S₀ < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h₄ ↦ ?_
    let v : Fin G.degree → ℂ := Pi.single ⟨0, by omega⟩ 1
    have h₅ : diagonal v ∈ (S₂ ⊔ S₀).toSubmodule :=
      (congrArg Subrepresentation.toSubmodule h₄).ge Submodule.mem_top
    rcases Submodule.mem_sup.mp h₅ with ⟨Y, hY, _, hZ, h₆⟩
    rcases Submodule.mem_span_singleton.mp hZ with ⟨c, rfl⟩
    have h₇ : Y = diagonal fun i ↦ v i - c := by
      rw [eq_sub_of_add_eq h₆, smul_one_eq_diagonal, diagonal_sub]
    have h₈ : Ω.IsSkewAdjoint (diagonal fun i ↦ v i - c) :=
      h₇ ▸ (mem_skewAdjointMatricesSubmodule _ _).mp hY
    have hd' : ¬G.degree ≤ 1 := by
      omega
    have h₉ : 1 - c + -c = 0 := by
      simpa [v, hd'] using add_eq_zero_of_isSkewAdjoint_diagonal (i := 0) hw h₈ (by omega)
    have h₁₀ : c = 0 := by
      simpa [v, Fin.ext_iff] using add_eq_zero_of_isSkewAdjoint_diagonal (i := 1) hw h₈ (by omega)
    simp [h₁₀] at h₉
  exact length_le_finrank_intertwiningMap <| LTSeries.mk 4 ![⊥, S₁, S₂, S₂ ⊔ S₀, ⊤] <|
    Fin.strictMono_iff_lt_succ.mpr <| by simp [Fin.forall_fin_succ, h₁, h₂, h₃, h₄]

/-- **Larsen's alternative, second part, for infinite groups** (LMFDB
`st_group.fourth_trace_moment`): an infinite Sato–Tate group of odd weight and degree `2g ≥ 4` other
than `USp(2g)` has fourth trace moment greater than `3`. -/
lemma three_lt_fourthTraceMoment [Infinite G.toSubgroup] (hw : Odd G.weight) (hd : 2 < G.degree)
    (h : G.toSubgroup ≠ G.ambient) : 3 < G.fourthTraceMoment := by
  rw [fourthTraceMoment_eq_finrank]
  exact_mod_cast four_le_finrank_intertwiningMap_conjMatrix hw hd h

/-- **A Sato–Tate group of odd weight and positive degree with the Hodge condition is infinite**:
its Hodge circle is a continuous map from a connected space that takes the values `1` and `-1`. -/
lemma HodgeCondition.infinite (hG : G.HodgeCondition) (hw : Odd G.weight) (hd : 0 < G.degree) :
    Infinite G.toSubgroup := by
  rcases hG with ⟨θ, _, -, hh, hpq⟩
  refine not_finite_iff_infinite.mp fun _ ↦ ?_
  have h₁ : θ (-1) = 1 := (θ.continuous.isConst_of_preconnectedSpace (-1) 1).trans (map_one θ)
  have h₂ : (-1 : Matrix (Fin G.degree) (Fin G.degree) ℂ) = 1 :=
    (matrix_eq_neg_one_of_hasHodgeEigenvalues hw hh hpq).symm.trans (congrArg G.matrix h₁)
  have h₃ : (-1 : ℂ) = 1 := by
    simpa using congrFun₂ h₂ ⟨0, hd⟩ ⟨0, hd⟩
  norm_num at h₃

/-- **Larsen's alternative, second part** (LMFDB `st_group.fourth_trace_moment`): a Sato–Tate group
of odd weight and degree `2g ≥ 4` with the Hodge condition, other than `USp(2g)`, has fourth trace
moment greater than `3`. -/
lemma HodgeCondition.three_lt_fourthTraceMoment (hG : G.HodgeCondition) (hw : Odd G.weight)
    (hd : 2 < G.degree) (h : G.toSubgroup ≠ G.ambient) : 3 < G.fourthTraceMoment := by
  have : Infinite G.toSubgroup := hG.infinite hw (two_pos.trans hd)
  exact SatoTateGroup.three_lt_fourthTraceMoment hw hd h

/-- **The fourth trace moment characterises `USp(2g)`** among the Sato–Tate groups of odd weight and
degree `2g ≥ 4` with the Hodge condition: it is `3` exactly for `USp(2g)`. -/
lemma HodgeCondition.fourthTraceMoment_eq_three_iff (hG : G.HodgeCondition) (hw : Odd G.weight)
    (hd : 2 < G.degree) : G.fourthTraceMoment = 3 ↔ G.toSubgroup = G.ambient :=
  ⟨fun h ↦ by_contra fun h₁ ↦ (hG.three_lt_fourthTraceMoment hw hd h₁).ne' h,
    fourthTraceMoment_eq_three hw hd⟩

end SatoTateGroup
