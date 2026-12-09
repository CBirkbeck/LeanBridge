import LeanBridge.ForMathlib.NumberTheory.ShimuraCurve.EichlerOrderLevelExistence
import LeanBridge.ForMathlib.NumberTheory.ShimuraCurve.MatrixMaximalOrder
import TauCeti.RingTheory.IntegralOrder.LeftOrder

/-!
# A quaternion algebra over `ℚ` has finitely many conjugacy classes of maximal orders

LMFDB `shimcurve.order` says that a quaternion algebra `B` over `ℚ` never has a unique maximal
order, but that the number of `B^×`-conjugacy classes of its maximal orders is finite. This file
defines these classes, `QuaternionAlgebra.maximalOrderClasses`, the orbits of the maximal orders
under conjugation `O ↦ γ O γ⁻¹` by the units `γ` of `B`, and their number, the type number
`QuaternionAlgebra.typeNumber`, and proves that there are finitely many classes.

By Tau Ceti's splitting criterion, `B` is either isomorphic to `M₂(ℚ)` or a division algebra. In the
first case any two maximal orders are conjugate, as the maximal orders of `M₂(ℚ)` are the conjugates
of `M₂(ℤ)`. In the second case fix an order `O`.

* `[O : α O] = nrd(α)²` for a unit `α ∈ O`: the determinant of left multiplication by `α` on `B` is
  `nrd(α)²`, as computed in the basis `1, i, j, k` of `(a, b / ℚ) ≅ B`.
* Every lattice `I ⊆ O` with `I O ⊆ I`, of index `n` in `O`, contains a unit `α` of `B` with
  `[I : α O] ≤ C`, for a constant `C` depending only on `O`; this replaces Minkowski's theorem on
  `B ⊗ ℝ`. Among the `(t + 1)⁴ > n` combinations with coefficients in `{0, …, t}` of a `ℤ`-basis of
  `O`, for `t = ⌊n^{1/4}⌋`, two agree modulo `I`; their difference `α ∈ I` is nonzero, hence a unit,
  and `|nrd(α)| ≤ C₀ t² ≤ C₀ √n` for a constant `C₀`, so that `[I : α O] = nrd(α)² / n ≤ C₀²`. Then
  `C! I ⊆ α O`, with `C = ⌊C₀²⌋`.
* For a maximal order `O'`, a multiple `I` of the lattice `O' O` lies in `O`, and `J = α⁻¹ I`, for
  `α` as above, lies between `O` and `(C!)⁻¹ O`. The conjugate `α⁻¹ O' α` maps `J` into itself, so
  it lies in the left order `{x : x J ⊆ J}` of `J` (Tau Ceti's `Submodule.leftOrder`, an order), and
  is equal to it, being maximal. As there are finitely many lattices between `O` and `(C!)⁻¹ O`,
  the maximal orders fall into finitely many classes.

## Main definitions

* `QuaternionAlgebra.maximalOrderClasses` (LMFDB `shimcurve.order`): the `B^×`-conjugacy classes of
  maximal orders of a quaternion algebra `B` over `ℚ`.
* `QuaternionAlgebra.typeNumber`: the type number of `B`, the number of these classes.

## Main results

* `QuaternionAlgebra.det_mulLeft`: the determinant of left multiplication by `x` on a quaternion
  algebra over `ℚ` is `nrd(x)²`.
* `Subalgebra.relIndex_smul_toSubmodule`: `[O : α O] = nrd(α)²` for an order `O` and a unit `α ∈ O`.
* `QuaternionAlgebra.typeNumber_eq_one_of_algEquiv_matrix` (LMFDB `shimcurve.order`): a quaternion
  algebra over `ℚ` isomorphic to `M₂(ℚ)` has exactly one conjugacy class of maximal orders.
* `QuaternionAlgebra.finite_maximalOrderClasses` (LMFDB `shimcurve.order`): a quaternion algebra
  over `ℚ` has finitely many conjugacy classes of maximal orders.

## References

* J. Voight, *Quaternion algebras*, Graduate Texts in Mathematics 288, Springer (2021): the class
  set and the type number of a quaternion order.
-/

open Module MulAction QuaternionAlgebra Submodule TauCeti

open scoped Pointwise Quaternion

namespace AddSubgroup

variable {G : Type*} [AddCommGroup G] {H K : AddSubgroup G}

lemma exists_ne_zero_sum_zsmul_mem {ι : Type*} [Fintype ι] {c : ι → G} (hc : ∀ i, c i ∈ K)
    (hH : H.relIndex K ≠ 0) {t : ℕ} (ht : H.relIndex K < (t + 1) ^ Fintype.card ι) :
    ∃ v : ι → ℤ, v ≠ 0 ∧ (∀ i, |v i| ≤ t) ∧ ∑ i, v i • c i ∈ H := by
  classical
  have : Finite (K ⧸ H.addSubgroupOf K) := Nat.finite_of_card_ne_zero hH
  let f : (ι → Fin (t + 1)) → K ⧸ H.addSubgroupOf K := fun w ↦
    QuotientAddGroup.mk ⟨∑ i, ((w i : ℕ) : ℤ) • c i, sum_mem fun i _ ↦ zsmul_mem (hc i) _⟩
  have hf : ¬Function.Injective f := fun hf ↦ (Nat.card_le_card_of_injective f hf).not_gt <| by
    rw [Nat.card_eq_fintype_card (α := ι → Fin (t + 1)), Fintype.card_fun, Fintype.card_fin]
    exact ht
  rcases Function.not_injective_iff.mp hf with ⟨w, w', hww, hne⟩
  refine ⟨fun i ↦ ((w' i : ℕ) : ℤ) - (w i : ℕ), fun h ↦ hne (funext fun i ↦ Fin.ext ?_),
    fun i ↦ ?_, ?_⟩
  · have h' : ((w' i : ℕ) : ℤ) - (w i : ℕ) = 0 := congrFun h i
    omega
  · have h₁ : (w i : ℕ) ≤ t := (w i).is_le
    have h₂ : (w' i : ℕ) ≤ t := (w' i).is_le
    simp only [abs_le]
    constructor <;> omega
  · simpa only [mem_addSubgroupOf, neg_add_eq_sub, coe_sub, ← Finset.sum_sub_distrib,
      ← sub_smul] using QuotientAddGroup.eq.mp hww

end AddSubgroup

variable {B : Type*} [Ring B]

namespace Subalgebra

lemma toSubmodule_mul_toSubmodule_mul (O' O : Subalgebra ℤ B) :
    toSubmodule O' * (toSubmodule O' * toSubmodule O) = toSubmodule O' * toSubmodule O := by
  rw [← mul_assoc, (isIdempotentElem_toSubmodule O').eq]

lemma toSubmodule_mul_mul_toSubmodule (O' O : Subalgebra ℤ B) :
    toSubmodule O' * toSubmodule O * toSubmodule O = toSubmodule O' * toSubmodule O := by
  rw [mul_assoc, (isIdempotentElem_toSubmodule O).eq]

lemma toSubmodule_le_toSubmodule_mul (O' O : Subalgebra ℤ B) :
    toSubmodule O ≤ toSubmodule O' * toSubmodule O := fun x hx ↦ by
  simpa using mul_mem_mul ((mem_toSubmodule O').mpr O'.one_mem) hx

variable [Algebra ℚ B] in
lemma finite_setOf_toSubmodule_le {O : Subalgebra ℤ B} (hO : O.IsQuaternionOrder) {K : ℕ}
    (hK : K ≠ 0) : {J : Submodule ℤ B | toSubmodule O ≤ J ∧ ∀ x ∈ J, K • x ∈ O}.Finite := by
  have : IsFullLattice ℚ (toSubmodule O) := hO
  have : Free ℤ (toSubmodule O) := IsLattice.free ℚ (toSubmodule O)
  have : Module.Finite ℤ (toSubmodule O) := IsLattice.finite ℚ (toSubmodule O)
  have : NeZero K := ⟨hK⟩
  let b : Basis (Free.ChooseBasisIndex ℤ (toSubmodule O)) ℤ (toSubmodule O) :=
    Free.chooseBasis ℤ (toSubmodule O)
  let c : Basis (Free.ChooseBasisIndex ℤ (toSubmodule O)) ℚ B := b.extendOfIsFullLattice ℚ
  have hc (i) : c i ∈ O := by
    rw [b.extendOfIsFullLattice_apply ℚ]
    exact (b i).2
  let g : (Free.ChooseBasisIndex ℤ (toSubmodule O) → ZMod K) → B := fun w ↦
    ∑ i, (((w i).val : ℚ) / K) • c i
  have hg (x : B) (hx : K • x ∈ O) : ∃ w, x - g w ∈ O := by
    have h₁ (i) : (K : ℚ) * c.repr x i = b.repr ⟨K • x, hx⟩ i := by
      rw [← nsmul_eq_mul, ← Finsupp.smul_apply, ← map_nsmul, ← eq_intCast (algebraMap ℤ ℚ)]
      exact b.extendOfIsFullLattice_repr ℚ ⟨K • x, hx⟩ i
    generalize b.repr ⟨K • x, hx⟩ = z at h₁
    refine ⟨fun i ↦ z i, ?_⟩
    have hx' : x - g (fun i ↦ z i) = ∑ i, (z i / K : ℤ) • c i := by
      simp only [g]
      rw [← c.sum_repr x, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1
      have h₂ : (((z i : ZMod K).val : ℤ) : ℚ) = ((z i % K : ℤ) : ℚ) := by
        rw [ZMod.val_intCast]
      have h₃ : ((z i % K + K * (z i / K) : ℤ) : ℚ) = z i := by
        rw [Int.emod_add_mul_ediv]
      have hK' : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK
      push_cast at h₂ h₃
      field_simp
      linear_combination h₁ i - h₃ - h₂
    rw [hx']
    exact sum_mem fun i _ ↦ O.zsmul_mem (hc i) _
  have hle : ∀ J₁ ∈ {J : Submodule ℤ B | toSubmodule O ≤ J ∧ ∀ x ∈ J, K • x ∈ O},
      ∀ J₂ ∈ {J : Submodule ℤ B | toSubmodule O ≤ J ∧ ∀ x ∈ J, K • x ∈ O},
        g ⁻¹' J₁ ⊆ g ⁻¹' J₂ → J₁ ≤ J₂ := by
    rintro J₁ ⟨hJ₁, hK₁⟩ J₂ ⟨hJ₂, -⟩ h x hx
    rcases hg x (hK₁ x hx) with ⟨w, hw⟩
    have hw₁ : g w ∈ J₁ := by
      rw [← sub_sub_cancel x (g w)]
      exact sub_mem hx (hJ₁ hw)
    rw [← sub_add_cancel x (g w)]
    exact add_mem (hJ₂ hw) (h hw₁)
  exact (Set.toFinite ((fun J : Submodule ℤ B ↦ g ⁻¹' J) '' _)).of_finite_image
    fun J₁ hJ₁ J₂ hJ₂ h ↦ le_antisymm (hle J₁ hJ₁ J₂ hJ₂ h.le) (hle J₂ hJ₂ J₁ hJ₁ h.ge)

end Subalgebra

namespace QuaternionAlgebra

lemma mk_toSubring_map_conj (O : Subalgebra ℤ B) (γ : Bˣ) :
    (Quotient.mk _ (O.map (MulSemiringAction.toAlgHom ℤ B (ConjAct.toConjAct γ))).toSubring :
      orbitRel.Quotient (ConjAct Bˣ) (Subring B)) = Quotient.mk _ O.toSubring :=
  Quotient.sound ⟨ConjAct.toConjAct γ, rfl⟩

lemma det_mulLeft_quaternionAlgebra {a b : ℚ} (x : ℍ[ℚ,a,b]) :
    LinearMap.det (LinearMap.mulLeft ℚ x) = reducedNorm _ x ^ 2 := by
  rw [← LinearMap.det_toMatrix (basisOneIJK a 0 b), Algebra.toMatrix_lmul_eq,
    reducedNorm_quaternionAlgebra]
  have h : Algebra.leftMulMatrix (basisOneIJK a 0 b) x =
      !![x.re, a * x.imI, b * x.imJ, -(a * b * x.imK);
         x.imI, x.re, b * x.imK, -(b * x.imJ);
         x.imJ, -(a * x.imK), x.re, a * x.imI;
         x.imK, -x.imJ, x.imI, x.re] := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, coe_basisOneIJK_repr]
    fin_cases i <;> fin_cases j <;> simp [basisOneIJK]
  rw [h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring1

variable [Algebra ℚ B]

lemma abs_reducedNorm_sum_le (c : Fin 4 → B) {v : Fin 4 → ℚ} {t : ℚ} (hv : ∀ i, |v i| ≤ t) :
    letI M : Fin 4 → Fin 4 → ℚ := fun i j ↦ if i = j then reducedNorm B (c i) else if i < j then
      ratReducedTrace B (c i) * ratReducedTrace B (c j) - ratReducedTrace B (c i * c j) else 0
    |reducedNorm B (∑ i, v i • c i)| ≤ t ^ 2 * ∑ i, ∑ j, |M i j| := by
  rw [reducedNorm_sum_fin_four, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have h : |v i| * |v j| ≤ t ^ 2 := by
    rw [sq]
    exact mul_le_mul (hv i) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (hv i))
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

variable (B) in
/-- The **`B^×`-conjugacy classes of maximal orders** of a quaternion algebra `B` over `ℚ` (LMFDB
`shimcurve.order`): the orbits of the maximal orders of `B`, as subrings of `B`, under conjugation
`O ↦ γ O γ⁻¹` by the units `γ` of `B`. -/
def maximalOrderClasses : Set (orbitRel.Quotient (ConjAct Bˣ) (Subring B)) :=
  (fun O : Subalgebra ℤ B ↦ Quotient.mk _ O.toSubring) '' {O | O.IsMaximalQuaternionOrder}

variable (B) in
/-- The **type number** of a quaternion algebra `B` over `ℚ`: the number of `B^×`-conjugacy classes
of maximal orders of `B`, which is finite (`QuaternionAlgebra.finite_maximalOrderClasses`). -/
noncomputable def typeNumber : ℕ :=
  (maximalOrderClasses B).ncard

lemma subsingleton_maximalOrderClasses (e : B ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) :
    (maximalOrderClasses B).Subsingleton := by
  rintro _ ⟨O₁, h₁, rfl⟩ _ ⟨O₂, h₂, rfl⟩
  rcases Subalgebra.exists_eq_map_conj_of_isMaximalQuaternionOrder (h₁.map e) (h₂.map e) with
    ⟨γ, hγ⟩
  have h : O₂ = O₁.map (MulSemiringAction.toAlgHom ℤ B
      (ConjAct.toConjAct (γ.map (e.symm : Matrix (Fin 2) (Fin 2) ℚ →* B)))) := by
    refine Subalgebra.map_injective ?_ (hγ.trans (SetLike.ext fun y ↦ ⟨?_, ?_⟩))
    · exact e.injective
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by simp [ConjAct.units_smul_def]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by simp [ConjAct.units_smul_def]⟩
  dsimp only
  rw [h, mk_toSubring_map_conj]

/-- **A quaternion algebra over `ℚ` isomorphic to `M₂(ℚ)` has exactly one conjugacy class of maximal
orders** (LMFDB `shimcurve.order`): the maximal orders of `M₂(ℚ)` are the conjugates of `M₂(ℤ)`. -/
lemma typeNumber_eq_one_of_algEquiv_matrix (e : B ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) :
    typeNumber B = 1 :=
  Set.ncard_eq_one.mpr ⟨_, (subsingleton_maximalOrderClasses e).eq_singleton_of_mem
    ⟨_, Subalgebra.isMaximalQuaternionOrder_range_mapMatrix.map e.symm, rfl⟩⟩

variable [Algebra.IsCentral ℚ B] [IsSimpleRing B] in
/-- **The determinant of left multiplication by `x` on a quaternion algebra over `ℚ` is `nrd(x)²`**:
in the basis `1, i, j, k` of `(a, b / ℚ) ≅ B` it is the determinant of a `4 × 4` matrix. -/
lemma det_mulLeft (h4 : finrank ℚ B = 4) (x : B) :
    LinearMap.det (LinearMap.mulLeft ℚ x) = reducedNorm B x ^ 2 := by
  rcases exists_nonempty_algEquiv_of_finrank_eq_four (by simp) h4 with ⟨a, b, ⟨e⟩⟩
  rw [← e.apply_symm_apply x, ← AlgEquiv.linearEquivConj_mulLeft, LinearEquiv.conj_apply,
    LinearMap.comp_assoc, LinearMap.det_conj, det_mulLeft_quaternionAlgebra,
    reducedNorm_algEquiv e]

end QuaternionAlgebra

variable [Algebra ℚ B] [Algebra.IsCentral ℚ B] [IsSimpleRing B] {O : Subalgebra ℤ B}

namespace Subalgebra

/-- **`[O : α O] = nrd(α)²` for an order `O` and a unit `α ∈ O`** of a quaternion algebra over `ℚ`:
the index of the image of a lattice under a linear automorphism is the absolute value of its
determinant, here `nrd(α)²` (`QuaternionAlgebra.det_mulLeft`). -/
lemma relIndex_smul_toSubmodule (h4 : finrank ℚ B = 4) (hO : O.IsQuaternionOrder) {α : Bˣ}
    (hα : (α : B) ∈ O) :
    (((α : B) • toSubmodule O).toAddSubgroup.relIndex (toSubmodule O).toAddSubgroup : ℚ) =
      reducedNorm B α ^ 2 := by
  rcases nonempty_basis_of_isQuaternionOrder h4 hO with ⟨x⟩
  have : IsFullLattice ℚ (toSubmodule O) := hO
  let b : Basis (Fin 4) ℤ (toSubmodule O) := x.map O.toSubmoduleEquiv.symm
  let c : Basis (Fin 4) ℚ B := b.extendOfIsFullLattice ℚ
  have hle : ((α : B) • toSubmodule O).toAddSubgroup ≤ (toSubmodule O).toAddSubgroup := by
    rintro _ ⟨y, hy, rfl⟩
    exact O.mul_mem hα hy
  have hc : ((α : B) • toSubmodule O).toAddSubgroup =
      .closure (Set.range (c.map (α.mulLeftLinearEquiv ℚ B))) := by
    have hspan : span ℤ (Set.range c) = toSubmodule O := b.span_range_extendOfIsFullLattice
    apply AddSubgroup.toIntSubmodule.injective
    rw [AddSubgroup.toIntSubmodule_closure, toIntSubmodule_toAddSubgroup, restrictScalars_self]
    conv_lhs => rw [← hspan]
    rw [smul_span, Set.smul_set_range]
    rfl
  have hm : ((α.mulLeftLinearEquiv ℚ B) : B →ₗ[ℚ] B) = LinearMap.mulLeft ℚ (α : B) := rfl
  rw [AddSubgroup.relIndex_eq_abs_det _ _ hle _ c hc
    b.toAddSubgroup_eq_closure_range_extendOfIsFullLattice, Basis.coe_map,
    ← LinearEquiv.coe_toLinearMap, Basis.det_comp, Basis.det_self, mul_one, hm, det_mulLeft h4,
    abs_sq]

lemma exists_forall_nsmul_mem_smul_toSubmodule (h4 : finrank ℚ B = 4) (hB : IsDivision B)
    (hO : O.IsQuaternionOrder) : ∃ K : ℕ, K ≠ 0 ∧ ∀ I : Submodule ℤ B, I ≤ toSubmodule O →
      I * toSubmodule O ≤ I → I.toAddSubgroup.relIndex (toSubmodule O).toAddSubgroup ≠ 0 → ∃ α : Bˣ,
      (α : B) ∈ I ∧ ∀ x ∈ I, K • x ∈ (α : B) • toSubmodule O := by
  rcases nonempty_basis_of_isQuaternionOrder h4 hO with ⟨x⟩
  have : IsFullLattice ℚ (toSubmodule O) := hO
  let b : Basis (Fin 4) ℤ (toSubmodule O) := x.map O.toSubmoduleEquiv.symm
  let c : Basis (Fin 4) ℚ B := b.extendOfIsFullLattice ℚ
  have hc (i : Fin 4) : c i ∈ (toSubmodule O).toAddSubgroup := by
    rw [b.extendOfIsFullLattice_apply ℚ]
    exact (b i).2
  rcases (⟨_, fun _ _ hv ↦ abs_reducedNorm_sum_le c hv⟩ : ∃ C : ℚ, ∀ v : Fin 4 → ℚ, ∀ t : ℚ,
    (∀ i, |v i| ≤ t) → |reducedNorm B (∑ i, v i • c i)| ≤ t ^ 2 * C) with ⟨C, hC⟩
  refine ⟨⌊C ^ 2⌋₊.factorial, Nat.factorial_ne_zero _, fun I hIO hIr hn ↦ ?_⟩
  let n : ℕ := I.toAddSubgroup.relIndex (toSubmodule O).toAddSubgroup
  let t : ℕ := Nat.sqrt (Nat.sqrt n)
  have ht₁ : t ^ 4 ≤ n :=
    (pow_mul t 2 2).trans_le ((Nat.pow_le_pow_left (Nat.sqrt_le' _) 2).trans (Nat.sqrt_le' n))
  have ht₂ : n < (t + 1) ^ 4 := (Nat.lt_succ_sqrt' n).trans_le
    ((Nat.pow_le_pow_left (Nat.lt_succ_sqrt' _) 2).trans_eq (pow_mul (t + 1) 2 2).symm)
  rcases AddSubgroup.exists_ne_zero_sum_zsmul_mem hc hn (by rwa [Fintype.card_fin]) with
    ⟨v, hv0, hvt, hvI⟩
  have hv : ∑ i, v i • c i = ∑ i, (v i : ℚ) • c i := by
    simp only [Int.cast_smul_eq_zsmul]
  have hα : ∑ i, (v i : ℚ) • c i ≠ 0 := fun h ↦ hv0 <| funext fun i ↦ by
    exact_mod_cast Fintype.linearIndependent_iff.mp c.linearIndependent _ h i
  rcases hB _ hα with ⟨u, hu⟩
  have huI : (u : B) ∈ I := by
    rw [hu, ← hv]
    exact hvI
  have hle : (u : B) • toSubmodule O ≤ I := by
    rintro _ ⟨y, hy, rfl⟩
    exact hIr (mul_mem_mul huI hy)
  have h₁ : (((u : B) • toSubmodule O).toAddSubgroup.relIndex I.toAddSubgroup : ℚ) * n =
      reducedNorm B u ^ 2 := by
    rw [← Nat.cast_mul, AddSubgroup.relIndex_mul_relIndex _ _ _ ((toAddSubgroup_le _ _).mpr hle)
      ((toAddSubgroup_le _ _).mpr hIO)]
    exact relIndex_smul_toSubmodule h4 hO (hIO huI)
  have h₂ : |reducedNorm B u| ≤ t ^ 2 * C := by
    rw [hu]
    exact hC _ _ fun i ↦ by exact_mod_cast hvt i
  have h₃ : reducedNorm B u ^ 2 ≤ C ^ 2 * n := by
    have h₄ : (t : ℚ) ^ 4 ≤ n := by exact_mod_cast ht₁
    have h₅ : reducedNorm B u ^ 2 ≤ (t ^ 2 * C) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    nlinarith [sq_nonneg C]
  have hm : ((u : B) • toSubmodule O).toAddSubgroup.relIndex I.toAddSubgroup ≤ ⌊C ^ 2⌋₊ :=
    Nat.le_floor <| le_of_mul_le_mul_right (h₁.trans_le h₃) <| by
      exact_mod_cast Nat.pos_of_ne_zero hn
  have hm0 : ((u : B) • toSubmodule O).toAddSubgroup.relIndex I.toAddSubgroup ≠ 0 := fun h ↦
    reducedNorm_ne_zero h4 <| pow_eq_zero_iff two_ne_zero |>.mp <| by
      rw [← h₁, h, Nat.cast_zero, zero_mul]
  refine ⟨u, huI, fun y hy ↦ ?_⟩
  rcases Nat.dvd_factorial (Nat.pos_of_ne_zero hm0) hm with ⟨k, hk⟩
  rw [hk, mul_comm, mul_smul]
  exact nsmul_mem ((mem_toAddSubgroup _).mp
    (AddSubgroup.nsmul_relIndex_mem _ ((mem_toAddSubgroup I).mpr hy))) k

lemma exists_map_conj_eq_leftOrder (h4 : finrank ℚ B = 4) (hB : IsDivision B)
    (hO : O.IsQuaternionOrder) : ∃ K : ℕ, K ≠ 0 ∧ ∀ O' : Subalgebra ℤ B,
      O'.IsMaximalQuaternionOrder → ∃ J : Submodule ℤ B, toSubmodule O ≤ J ∧ (∀ x ∈ J, K • x ∈ O) ∧
      ∃ γ : Bˣ, O'.map (MulSemiringAction.toAlgHom ℤ B (ConjAct.toConjAct γ)) = J.leftOrder := by
  rcases exists_forall_nsmul_mem_smul_toSubmodule h4 hB hO with ⟨K, hK, h⟩
  refine ⟨K, hK, fun O' hO' ↦ ?_⟩
  have : IsFullLattice ℚ (toSubmodule O) := hO
  have hfg : (toSubmodule O' * toSubmodule O).FG := hO'.prop.fg.mul hO.fg
  have : IsFullLattice ℚ (toSubmodule O' * toSubmodule O) :=
    .of_le_of_fg ℚ (toSubmodule_le_toSubmodule_mul O' O) hfg
  rcases IsLattice.exists_ne_zero_forall_smul_mem ℚ (toSubmodule O) hO.span_eq_top hfg with
    ⟨N, hN0, hN⟩
  let a : ℚˣ := .mk0 N (Int.cast_ne_zero.mpr hN0)
  have ha (p : B) : a • p = N • p := by
    rw [Units.smul_def, Units.val_mk0, Int.cast_smul_eq_zsmul]
  have hIO : a • (toSubmodule O' * toSubmodule O) ≤ toSubmodule O := fun y hy ↦ by
    rcases (mem_smul_pointwise_iff_exists _ _ _).mp hy with ⟨p, hp, rfl⟩
    rw [ha]
    exact hN p hp
  have hIr : a • (toSubmodule O' * toSubmodule O) * toSubmodule O ≤
      a • (toSubmodule O' * toSubmodule O) := mul_le.mpr fun y hy z hz ↦ by
    rcases (mem_smul_pointwise_iff_exists _ _ _).mp hy with ⟨p, hp, rfl⟩
    rw [ha, smul_mul_assoc, ← ha]
    refine Submodule.smul_mem_pointwise_smul _ _ _ ?_
    rw [← toSubmodule_mul_mul_toSubmodule O' O]
    exact mul_mem_mul hp hz
  have hIl : toSubmodule O' * (a • (toSubmodule O' * toSubmodule O)) ≤
      a • (toSubmodule O' * toSubmodule O) := mul_le.mpr fun x hx y hy ↦ by
    rcases (mem_smul_pointwise_iff_exists _ _ _).mp hy with ⟨p, hp, rfl⟩
    rw [ha, mul_smul_comm, ← ha]
    refine Submodule.smul_mem_pointwise_smul _ _ _ ?_
    rw [← toSubmodule_mul_toSubmodule_mul O' O]
    exact mul_mem_mul hx hp
  rcases h _ hIO hIr IsFullLattice.relIndex_ne_zero with ⟨u, huI, huK⟩
  have hOJ : toSubmodule O ≤ ((u⁻¹ : Bˣ) : B) • a • (toSubmodule O' * toSubmodule O) :=
    fun y hy ↦ (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨u * y, hIr (mul_mem_mul huI hy), by
      rw [smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]⟩
  have hJK : ∀ x ∈ ((u⁻¹ : Bˣ) : B) • a • (toSubmodule O' * toSubmodule O), K • x ∈ O :=
    fun x hx ↦ by
      rcases (mem_smul_pointwise_iff_exists _ _ _).mp hx with ⟨y, hy, rfl⟩
      rcases (mem_smul_pointwise_iff_exists _ _ _).mp (huK y hy) with ⟨z, hz, hyz⟩
      rw [smul_eq_mul, ← mul_smul_comm, ← hyz, smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]
      exact hz
  have : IsFullLattice ℚ (((u⁻¹ : Bˣ) : B) • a • (toSubmodule O' * toSubmodule O)) :=
    .of_nsmul_mem_of_nsmul_mem hK (fun v hv ↦ nsmul_mem (hOJ hv) K) hJK
  refine ⟨_, hOJ, hJK, u⁻¹, (hO'.map (MulSemiringAction.toAlgEquiv ℚ B
    (ConjAct.toConjAct u⁻¹))).eq_of_le (isQuaternionOrder_iff_isOrder.mpr (leftOrder_isOrder _))
    ?_⟩
  rintro _ ⟨x, hx, rfl⟩ m hm
  rcases (mem_smul_pointwise_iff_exists _ _ _).mp hm with ⟨y, hy, rfl⟩
  refine (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨x * y, hIl (mul_mem_mul hx hy), ?_⟩
  simp [ConjAct.units_smul_def, mul_assoc]

end Subalgebra

namespace QuaternionAlgebra

lemma finite_maximalOrderClasses_of_isDivision (h4 : finrank ℚ B = 4) (hB : IsDivision B) :
    (maximalOrderClasses B).Finite := by
  rcases exists_isQuaternionOrder B h4 with ⟨O, hO⟩
  rcases Subalgebra.exists_map_conj_eq_leftOrder h4 hB hO with ⟨K, hK, h⟩
  refine ((Subalgebra.finite_setOf_toSubmodule_le hO hK).image
    fun J ↦ Quotient.mk _ J.leftOrder.toSubring).subset ?_
  rintro _ ⟨O', hO', rfl⟩
  rcases h O' hO' with ⟨J, hOJ, hJK, γ, hγ⟩
  refine ⟨J, ⟨hOJ, hJK⟩, ?_⟩
  dsimp only
  rw [← hγ, mk_toSubring_map_conj]

/-- **A quaternion algebra over `ℚ` has finitely many conjugacy classes of maximal orders** (LMFDB
`shimcurve.order`): its type number is finite. By Tau Ceti's splitting criterion it is isomorphic to
`M₂(ℚ)`, with one class, or a division algebra, whose maximal orders are conjugate to left orders of
the finitely many lattices between a fixed order `O` and `K⁻¹ O`, for some `K`. -/
lemma finite_maximalOrderClasses (h4 : finrank ℚ B = 4) : (maximalOrderClasses B).Finite := by
  rcases exists_nonempty_algEquiv_of_finrank_eq_four (by simp) h4 with ⟨a, b, ⟨e⟩⟩
  rcases QuaternionAlgebra.forall_isUnit_or_nonempty_algEquiv_matrix a b with h | ⟨⟨f⟩⟩
  · refine finite_maximalOrderClasses_of_isDivision h4 fun y hy ↦ ?_
    rw [← e.apply_symm_apply y]
    exact (h _ ((map_ne_zero_iff _ e.symm.injective).mpr hy)).map e
  · exact (subsingleton_maximalOrderClasses (e.symm.trans f)).finite

end QuaternionAlgebra
