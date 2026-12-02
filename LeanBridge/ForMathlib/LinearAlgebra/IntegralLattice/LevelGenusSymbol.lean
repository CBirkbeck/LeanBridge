import LeanBridge.ForMathlib.LinearAlgebra.IntegralLattice.LevelExponent
import LeanBridge.ForMathlib.LinearAlgebra.Lattice.GenusSymbolSign
import TauCeti.LinearAlgebra.IntegralLattice.Unit

/-!
# The level of an integral lattice from its Conway genus symbol

The level `N` of a nondegenerate integral lattice `L` (LMFDB `lattice.level`) is the smallest
positive integer such that `N B(v, v)` is an even integer for every `v` in the dual lattice `Lᵛ`,
and it is the exponent `e` of the discriminant group `Lᵛ / L` or twice it
(`TauCeti.IntegralLattice.level_eq_exponent_or_eq_two_mul_exponent`). This file proves the
knowl's criterion through the Conway genus symbol: `N = 2e` exactly when the highest dyadic Jordan
constituent `q f_q` of `L`, the nonzero constituent of largest scale `q = 2 ^ k` of the dyadic
Jordan decompositions `L ⊗ ℤ_2 = ⊕_q q f_q`, has type `I` (the unimodular form `f_q` is odd), and
`N = e` exactly when it has type `II`.

The proof is local at `2`. Write `e = 2 ^ a m` with `m` odd. For `v ∈ Lᵛ` the vector `w = e v`
lies in `L`, with `B(w, L) ⊆ eℤ` and `e B(v, v) = B(w, w) / e`, so that `N = e` exactly when `2e`
divides `B(w, w)` for every `w ∈ L` with `B(w, L) ⊆ eℤ`. Approximating the vectors of `L ⊗ ℤ_2`
by vectors of `L`, `m` being a unit of `ℤ_2`, this says that `2 ^ (a + 1)` divides `B(w, w)` for
every `w ∈ L ⊗ ℤ_2` with `B(w, L ⊗ ℤ_2) ⊆ 2 ^ a ℤ_2`, which is the type `II` of the constituent
of scale `2 ^ a`. The same comparison shows that `2 ^ a` is the scale of the highest constituent.
A vector of a constituent of larger scale would lie in `2 (L ⊗ ℤ_2)`, and by Nakayama's lemma that
constituent is zero. If every constituent had scale below `2 ^ a`, then `e v` would lie in `2L` for
every `v ∈ Lᵛ`, against the minimality of `e`.

The parenthetical of the knowl, "or if `2` does not divide the discriminant", holds for even
lattices only: an odd lattice of odd discriminant, such as `ℤ` with `B(x, y) = xy`, has level `2e`.

## Main definitions

* `TauCeti.IntegralLattice.highestDyadicIndex` (LMFDB `lattice.level`): the exponent `k` of the
  scale `2 ^ k` of the highest dyadic Jordan constituent of `L`.

## Main results

* `TauCeti.IntegralLattice.isLeast_level_dualCarrier` (LMFDB `lattice.level`): the level is the
  smallest positive integer `N` such that `N B(v, v)` is even for every `v ∈ Lᵛ`.
* `TauCeti.IntegralLattice.jordanRank_highestDyadicIndex_ne_zero` and
  `TauCeti.IntegralLattice.jordanRank_eq_zero_of_highestDyadicIndex_lt`: `highestDyadicIndex` is
  the largest `k` whose Jordan rank at `q = 2 ^ k` is nonzero.
* `TauCeti.IntegralLattice.highestDyadicIndex_eq`: the scale of the highest dyadic constituent is
  the `2`-part of the exponent of the discriminant group.
* `TauCeti.IntegralLattice.level_eq_exponent_iff` and
  `TauCeti.IntegralLattice.level_eq_two_mul_exponent_iff` (LMFDB `lattice.level`): the level is
  `e` exactly when the highest dyadic constituent has type `II`, and `2e` exactly when it has type
  `I`.
* `TauCeti.IntegralLattice.level_eq_exponent_of_isEven_of_odd_determinant` (LMFDB `lattice.level`):
  an even lattice of odd discriminant has level `e`.
* `TauCeti.IntegralLattice.level_eq_two_mul_exponent_of_not_isEven_of_odd_determinant` and
  `LeanBridge.IntegralLattice.level_unitLattice_ne_exponent`: an odd lattice of odd discriminant has
  level `2e`, for instance `ℤⁿ` with its standard form.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
* O. T. O'Meara, *Introduction to Quadratic Forms*, §91C and §93.
-/

open Module TensorProduct

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] {B : BilinForm R M} {π : R} {N : ℕ → Submodule R M} {k : ℕ}

lemma IsJordanSplitting.eq_bot_of_forall_exists_eq_smul (h : B.IsJordanSplitting π N)
    (hπ : ¬IsUnit π) (hk : ∀ x ∈ N k, ∃ z, x = π • z) : N k = ⊥ := by
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {π}) (N k)
    (Finite.iff_fg.mp (h.finite k)) (fun x hx ↦ ?_) ?_
  · rcases hk x hx with ⟨z, rfl⟩
    rw [← (N k).projection_apply_of_mem_left (h.isCompl_biSup_ne k) hx, map_smul]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self π)
      ((N k).projection_apply_mem _ z)
  · rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.span_singleton_le_iff_mem]
    exact (IsLocalRing.mem_maximalIdeal π).mpr hπ

end LinearMap.BilinForm

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (L : IntegralLattice V) {p : ℕ} [Fact p.Prime]
  {s : ℕ} {c : ℤ} {x : L} {v : V} {w z : L.LocalCarrier p}

variable (w) in
lemma intCast_dvd_localIntegralForm_tmul (hx : ∀ y : L, c ∣ L.integralForm x y) :
    (c : ℤ_[p]) ∣ L.localIntegralForm p (1 ⊗ₜ x) w := by
  induction w using TensorProduct.inductionOn with
  | tmul a y =>
    rw [localIntegralForm_tmul]
    exact (Int.cast_dvd_cast _ _ (hx y)).mul_left _
  | add w w' hw hw' =>
    rw [map_add]
    exact hw.add hw'

variable (s w) in
lemma exists_eq_tmul_add_pow_smul :
    ∃ (x : L) (z : L.LocalCarrier p), w = (1 : ℤ_[p]) ⊗ₜ x + (p : ℤ_[p]) ^ s • z := by
  induction w using TensorProduct.inductionOn with
  | tmul a y =>
    rcases Ideal.mem_span_singleton'.mp (PadicInt.appr_spec s a) with ⟨d, hd⟩
    refine ⟨a.appr s • y, d ⊗ₜ y, ?_⟩
    rw [tmul_smul, smul_tmul', smul_tmul', ← add_tmul, nsmul_eq_mul, mul_one, smul_eq_mul,
      mul_comm, hd, add_sub_cancel]
  | add w w' hw hw' =>
    rcases hw with ⟨x, z, rfl⟩
    rcases hw' with ⟨x', z', rfl⟩
    exact ⟨x + x', z + z', by rw [tmul_add, smul_add, add_add_add_comm]⟩

lemma exists_forall_dvd_and_eq_tmul_add (hc : ¬(p : ℤ) ∣ c)
    (hw : ∀ y, (p : ℤ_[p]) ^ s ∣ L.localIntegralForm p w y) : ∃ (x : L) (z : L.LocalCarrier p),
      (∀ y : L, (p : ℤ) ^ s * c ∣ L.integralForm x y) ∧
        w = (1 : ℤ_[p]) ⊗ₜ x + (p : ℤ_[p]) ^ (s + 1) • z := by
  rcases PadicInt.isUnit_intCast_iff.mpr hc with ⟨μ, hμ⟩
  rcases L.exists_eq_tmul_add_pow_smul (s + 1) ((↑μ⁻¹ : ℤ_[p]) • w) with ⟨x, z, hxz⟩
  refine ⟨c • x, (μ : ℤ_[p]) • z, fun y ↦ ?_, ?_⟩
  · rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, mul_comm c]
    refine mul_dvd_mul_right ((PadicInt.pow_p_dvd_int_iff s _).mp ?_) c
    have h : (↑μ⁻¹ : ℤ_[p]) * L.localIntegralForm p w (1 ⊗ₜ y) = L.integralForm x y +
        (p : ℤ_[p]) ^ (s + 1) * L.localIntegralForm p z (1 ⊗ₜ y) := by
      simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        localIntegralForm_tmul, one_mul] using
        congrArg (fun v ↦ L.localIntegralForm p v (1 ⊗ₜ y)) hxz
    rw [eq_sub_of_add_eq h.symm]
    exact ((hw _).mul_left _).sub ((pow_dvd_pow _ s.le_succ).mul_right _)
  · have hw' : w = (μ : ℤ_[p]) • ((↑μ⁻¹ : ℤ_[p]) • w) := by
      rw [smul_smul, Units.mul_inv, one_smul]
    rw [hw', hxz, smul_add, smul_tmul', smul_eq_mul, mul_one, hμ, smul_comm (c : ℤ_[p]),
      ← smul_tmul, Int.smul_one_eq_cast]

lemma exists_eq_smul_of_tmul_eq_smul (h : (1 : ℤ_[p]) ⊗ₜ x = (p : ℤ_[p]) • z) :
    ∃ u : L, x = (p : ℤ) • u := by
  let b : Basis (Free.ChooseBasisIndex ℤ L) ℤ L := Free.chooseBasis ℤ L
  have hdvd (i : Free.ChooseBasisIndex ℤ L) : (p : ℤ) ∣ b.repr x i := by
    have hi : (b.repr x i : ℤ_[p]) = p * (b.baseChange ℤ_[p]).repr z i := by
      simpa using congrArg (fun w ↦ (b.baseChange ℤ_[p]).repr w i) h
    simpa using (PadicInt.pow_p_dvd_int_iff 1 _).mp
      ⟨(b.baseChange ℤ_[p]).repr z i, by rw [pow_one, hi]⟩
  choose d hd using hdvd
  refine ⟨∑ i, d i • b i, ?_⟩
  rw [Finset.smul_sum]
  nth_rewrite 1 [← b.sum_repr x]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hd i, mul_smul]

lemma dvd_integralForm_of_eq_nsmul (hv : v ∈ L.dualCarrier) {n : ℕ} (hx : (x : V) = n • v) (y : L) :
    (n : ℤ) ∣ L.integralForm x y := by
  rcases Submodule.mem_one.mp ((BilinForm.mem_dualSubmodule _).mp hv y y.2) with ⟨t, ht⟩
  refine ⟨t, Int.cast_injective (α := ℚ) ?_⟩
  rw [L.integralForm_cast, hx]
  simp [← ht]

lemma inv_smul_mem_dualCarrier_of_forall_dvd (hx : ∀ y : L, c ∣ L.integralForm x y) :
    (c : ℚ)⁻¹ • (x : V) ∈ L.dualCarrier := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [Int.cast_zero, inv_zero, zero_smul]
    exact zero_mem _
  refine (BilinForm.mem_dualSubmodule _).mpr fun y hy ↦ ?_
  rcases hx ⟨y, hy⟩ with ⟨k, hk⟩
  refine Submodule.mem_one.mpr ⟨k, ?_⟩
  rw [map_smul, LinearMap.smul_apply, ← L.integralForm_cast x ⟨y, hy⟩, hk, eq_intCast, smul_eq_mul,
    Int.cast_mul, ← mul_assoc, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hc), one_mul]

lemma exists_mem_dualCarrier_notMem {f : ℕ} (hf : 0 < f)
    (he : AddMonoid.exponent L.DiscriminantGroup = 2 * f) :
    ∃ v ∈ L.dualCarrier, f • v ∉ L.carrier := by
  rcases AddMonoid.exponent_min (G := L.DiscriminantGroup) f hf (by omega) with ⟨g, hg⟩
  rcases L.carrierInDual.mkQ_surjective g with ⟨v, rfl⟩
  refine ⟨v, v.2, fun h ↦ hg ?_⟩
  rw [← map_nsmul, Submodule.mkQ_apply, discriminantGroup_mk_eq_zero_iff]
  exact h

lemma not_two_dvd_exponent_of_odd_determinant (hd : Odd L.determinant) :
    ¬(2 : ℤ) ∣ AddMonoid.exponent L.DiscriminantGroup := by
  have h : AddMonoid.exponent L.DiscriminantGroup ∣ L.determinant.natAbs := by
    rw [← L.discriminant_def, ← L.natCard_discriminantGroup]
    exact AddGroup.exponent_dvd_nat_card
  exact_mod_cast ((Int.natAbs_odd.mpr hd).of_dvd_nat h).not_two_dvd_nat

variable [L.IsNondegenerate] {a m k : ℕ}

lemma exponent_discriminantGroup_ne_zero : AddMonoid.exponent L.DiscriminantGroup ≠ 0 :=
  AddMonoid.exponent_ne_zero_of_finite

lemma level_eq_exponent_iff_forall_dvd : L.level = AddMonoid.exponent L.DiscriminantGroup ↔
    ∀ x : L, (∀ y : L, (AddMonoid.exponent L.DiscriminantGroup : ℤ) ∣ L.integralForm x y) →
      2 * (AddMonoid.exponent L.DiscriminantGroup : ℤ) ∣ L.integralForm x x := by
  have he : ((AddMonoid.exponent L.DiscriminantGroup : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr L.exponent_discriminantGroup_ne_zero)
  constructor
  · intro hN x hx
    rcases (L.level_dvd_iff (AddMonoid.exponent L.DiscriminantGroup)).mp
      (Int.natCast_dvd_natCast.mpr hN.dvd) _ (L.inv_smul_mem_dualCarrier_of_forall_dvd hx) with
      ⟨k, hk⟩
    refine ⟨k, Int.cast_injective (α := ℚ) ?_⟩
    simp only [norm_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hk
    rw [← L.integralForm_cast] at hk
    push_cast at hk he ⊢
    field_simp at hk
    linear_combination hk
  · intro H
    refine Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp ((L.level_dvd_iff _).mpr fun v hv ↦ ?_))
      L.exponent_discriminantGroup_dvd_level
    let w : L := ⟨_, L.nsmul_mem_carrier _ AddMonoid.exponent_nsmul_eq_zero ⟨v, hv⟩⟩
    rcases H w (L.dvd_integralForm_of_eq_nsmul hv rfl) with ⟨k, hk⟩
    refine ⟨k, mul_left_cancel₀ he ?_⟩
    have h : (L.integralForm w w : ℚ) = (2 * AddMonoid.exponent L.DiscriminantGroup * k : ℤ) :=
      congrArg _ hk
    rw [L.integralForm_cast] at h
    simp only [w, map_nsmul, LinearMap.smul_apply, Int.cast_mul] at h
    rw [norm_apply, Int.cast_natCast]
    linear_combination h

variable (a) in
lemma dyadicJordanType_eq_II_iff : L.dyadicJordanType a = .II ↔ ∀ w : L.LocalCarrier 2,
    (∀ y, ((2 : ℕ) : ℤ_[2]) ^ a ∣ L.localIntegralForm 2 w y) →
      ((2 : ℕ) : ℤ_[2]) ^ (a + 1) ∣ L.localIntegralForm 2 w w := by
  rcases L.exists_isJordanSplitting_localIntegralForm 2 L.form_nondegenerate with ⟨N, hN⟩
  rw [dyadicJordanType_eq a hN, ← hN.forall_mem_pow_succ_dvd_iff (L.isSymm_localIntegralForm 2)]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by simp) h

lemma level_eq_exponent_iff_dyadicJordanType_eq (hm : Odd m)
    (he : AddMonoid.exponent L.DiscriminantGroup = 2 ^ a * m) :
    L.level = AddMonoid.exponent L.DiscriminantGroup ↔ L.dyadicJordanType a = .II := by
  have hm' : ¬((2 : ℕ) : ℤ) ∣ m := by
    exact_mod_cast hm.not_two_dvd_nat
  have hE : (AddMonoid.exponent L.DiscriminantGroup : ℤ) = ((2 : ℕ) : ℤ) ^ a * m := by
    rw [he, Nat.cast_mul, Nat.cast_pow]
  have h2E : 2 * (AddMonoid.exponent L.DiscriminantGroup : ℤ) = ((2 : ℕ) : ℤ) ^ (a + 1) * m := by
    rw [hE, pow_succ', mul_assoc, Nat.cast_ofNat]
  rw [L.level_eq_exponent_iff_forall_dvd, L.dyadicJordanType_eq_II_iff]
  constructor
  · intro H w hw
    rcases L.exists_forall_dvd_and_eq_tmul_add hm' hw with ⟨x, z, hx, rfl⟩
    have hxx : ((2 : ℕ) : ℤ_[2]) ^ (a + 1) ∣ L.localIntegralForm 2 (1 ⊗ₜ x) (1 ⊗ₜ x) := by
      rw [localIntegralForm_tmul, one_mul, one_mul]
      have h : ((2 : ℕ) : ℤ) ^ (a + 1) * m ∣ L.integralForm x x := h2E ▸ H x (hE ▸ hx)
      exact (PadicInt.pow_p_dvd_int_iff (a + 1) _).mpr (dvd_of_mul_right_dvd h)
    simp only [map_add, map_smul]
    exact (hxx.add (dvd_mul_right _ _)).add (dvd_mul_right _ _)
  · intro H x hx
    have h2a : ((2 : ℕ) : ℤ_[2]) ^ a ∣ ((AddMonoid.exponent L.DiscriminantGroup : ℤ) : ℤ_[2]) := by
      rw [hE, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      exact dvd_mul_right _ _
    have h2 : ((2 : ℕ) : ℤ) ^ (a + 1) ∣ L.integralForm x x := by
      refine (PadicInt.pow_p_dvd_int_iff (a + 1) _).mp ?_
      have h : ((2 : ℕ) : ℤ_[2]) ^ (a + 1) ∣ L.localIntegralForm 2 (1 ⊗ₜ x) (1 ⊗ₜ x) :=
        H _ fun y ↦ h2a.trans (L.intCast_dvd_localIntegralForm_tmul y hx)
      rwa [localIntegralForm_tmul, one_mul, one_mul] at h
    have hm2 : (m : ℤ) ∣ L.integralForm x x := (dvd_mul_left _ _).trans (hE ▸ hx x)
    exact h2E ▸ (Int.prime_two.coprime_iff_not_dvd.mpr hm').pow_left.mul_dvd h2 hm2

lemma exists_eq_two_smul_of_forall_dvd
    (hx : ∀ y : L, 2 * (AddMonoid.exponent L.DiscriminantGroup : ℤ) ∣ L.integralForm x y) :
    ∃ u : L, x = (2 : ℤ) • u := by
  refine ⟨⟨_, L.nsmul_mem_carrier _ AddMonoid.exponent_nsmul_eq_zero
    ⟨_, L.inv_smul_mem_dualCarrier_of_forall_dvd hx⟩⟩, Subtype.ext ?_⟩
  have he : (2 : ℚ) * AddMonoid.exponent L.DiscriminantGroup ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr L.exponent_discriminantGroup_ne_zero)
  simp only [SetLike.val_smul, ← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ he, one_smul]

lemma jordanRank_two_eq_zero_of_lt (hm : Odd m)
    (he : AddMonoid.exponent L.DiscriminantGroup = 2 ^ a * m) (hk : a < k) :
    L.jordanRank 2 k = 0 := by
  rcases L.exists_isJordanSplitting_localIntegralForm 2 L.form_nondegenerate with ⟨N, hN⟩
  have : Module.Finite ℤ_[2] (N k) := hN.finite k
  rw [jordanRank_eq 2 k hN, Submodule.finrank_eq_zero]
  refine hN.eq_bot_of_forall_exists_eq_smul PadicInt.irreducible_p.not_isUnit fun w hw ↦ ?_
  have hwy (y : L.LocalCarrier 2) : ((2 : ℕ) : ℤ_[2]) ^ (a + 1) ∣ L.localIntegralForm 2 w y :=
    (pow_dvd_pow _ hk).trans (hN.pow_dvd_apply hw y)
  rcases L.exists_forall_dvd_and_eq_tmul_add (c := m) (by exact_mod_cast hm.not_two_dvd_nat) hwy
    with ⟨x, z, hx, rfl⟩
  have he' : ((2 : ℕ) : ℤ) ^ (a + 1) * m = 2 * (AddMonoid.exponent L.DiscriminantGroup : ℤ) := by
    rw [he]
    push_cast
    ring1
  rcases L.exists_eq_two_smul_of_forall_dvd fun y ↦ he' ▸ hx y with ⟨u, rfl⟩
  refine ⟨1 ⊗ₜ u + ((2 : ℕ) : ℤ_[2]) ^ (a + 1) • z, ?_⟩
  rw [tmul_smul, smul_add, smul_smul, ← pow_succ', ← Int.cast_smul_eq_zsmul ℤ_[2], Int.cast_ofNat,
    Nat.cast_ofNat]

lemma le_of_jordanRank_two_ne_zero (hm : Odd m)
    (he : AddMonoid.exponent L.DiscriminantGroup = 2 ^ a * m) (hk : L.jordanRank 2 k ≠ 0) : k ≤ a :=
  not_lt.mp fun hak ↦ hk (L.jordanRank_two_eq_zero_of_lt hm he hak)

lemma le_of_forall_jordanRank_two_eq_zero {j : ℕ} (hm : Odd m)
    (he : AddMonoid.exponent L.DiscriminantGroup = 2 ^ a * m)
    (hj : ∀ k, j < k → L.jordanRank 2 k = 0) : a ≤ j := by
  by_contra! hja
  rcases L.exists_isJordanSplitting_localIntegralForm 2 L.form_nondegenerate with ⟨N, hN⟩
  have he' : AddMonoid.exponent L.DiscriminantGroup = 2 * (2 ^ (a - 1) * m) := by
    rw [he, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  rcases L.exists_mem_dualCarrier_notMem (Nat.mul_pos (by positivity) hm.pos) he' with
    ⟨v, hv, hfv⟩
  let w : L := ⟨_, L.nsmul_mem_carrier _ AddMonoid.exponent_nsmul_eq_zero ⟨v, hv⟩⟩
  have h2a :
      ((2 : ℕ) : ℤ_[2]) ^ (j + 1) ∣ ((AddMonoid.exponent L.DiscriminantGroup : ℤ) : ℤ_[2]) := by
    rw [he]
    push_cast
    exact (pow_dvd_pow _ hja).trans (dvd_mul_right _ _)
  have hloc (y : L.LocalCarrier 2) :
      ((2 : ℕ) : ℤ_[2]) ^ (j + 1) ∣ L.localIntegralForm 2 (1 ⊗ₜ w) y :=
    h2a.trans (L.intCast_dvd_localIntegralForm_tmul y (L.dvd_integralForm_of_eq_nsmul hv rfl))
  have hbot : ⨆ i ∈ Set.Ici (j + 1), N i = ⊥ := iSup₂_eq_bot.mpr fun i hi ↦ by
    have : Module.Finite ℤ_[2] (N i) := hN.finite i
    rw [← Submodule.finrank_eq_zero, ← jordanRank_eq 2 i hN]
    exact hj i hi
  have hmem : (1 : ℤ_[2]) ⊗ₜ w ∈ (⨆ i ∈ Set.Ici (j + 1), N i) ⊔ Ideal.span {(2 : ℤ_[2])} • ⊤ :=
    hN.mem_biSup_sup_smul_top (mem_nonZeroDivisors_of_ne_zero PadicInt.irreducible_p.ne_zero) hloc
  rw [hbot, bot_sup_eq, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hmem
  rcases hmem with ⟨z, -, hz⟩
  rcases L.exists_eq_smul_of_tmul_eq_smul hz.symm with ⟨u, hu⟩
  have h : AddMonoid.exponent L.DiscriminantGroup • v = (2 : ℤ) • (u : V) := by
    simpa using congrArg Subtype.val hu
  rw [he', mul_smul, two_nsmul, two_zsmul] at h
  have hfu : (2 : ℚ) • ((2 ^ (a - 1) * m) • v) = (2 : ℚ) • (u : V) := by
    rw [two_smul, two_smul, h]
  rw [smul_right_injective V two_ne_zero hfu] at hfv
  exact hfv u.2

/-- The **index of the highest dyadic Jordan constituent** of a nondegenerate integral lattice `L`
(LMFDB `lattice.level`): the largest `k` such that the constituent of scale `2 ^ k` of the dyadic
Jordan decompositions of `L` is nonzero, that is, such that the Jordan rank `n_q`, `q = 2 ^ k`, of
the Conway genus symbol of `L` is nonzero (`jordanRank_highestDyadicIndex_ne_zero`,
`jordanRank_eq_zero_of_highestDyadicIndex_lt`), and `0` when `L` has rank zero. -/
noncomputable def highestDyadicIndex : ℕ :=
  sSup {k | L.jordanRank 2 k ≠ 0}

/-- **The highest dyadic Jordan constituent has scale the `2`-part of the exponent of the
discriminant group**: if this exponent is `2 ^ a m` with `m` odd, the highest constituent has
scale `2 ^ a`. -/
lemma highestDyadicIndex_eq (hm : Odd m) (he : AddMonoid.exponent L.DiscriminantGroup = 2 ^ a * m) :
    L.highestDyadicIndex = a := by
  refine le_antisymm ?_ (L.le_of_forall_jordanRank_two_eq_zero hm he fun k hk ↦ ?_)
  · rcases Set.eq_empty_or_nonempty {k | L.jordanRank 2 k ≠ 0} with h | h
    · rw [highestDyadicIndex, h, csSup_empty]
      exact bot_le
    · exact csSup_le h fun k ↦ L.le_of_jordanRank_two_ne_zero hm he
  · by_contra h
    exact (le_csSup ⟨a, fun k ↦ L.le_of_jordanRank_two_ne_zero hm he⟩ h).not_gt hk

/-- **The dyadic Jordan constituents above the highest one are zero.** -/
lemma jordanRank_eq_zero_of_highestDyadicIndex_lt (hk : L.highestDyadicIndex < k) :
    L.jordanRank 2 k = 0 := by
  rcases Nat.exists_eq_two_pow_mul_odd L.exponent_discriminantGroup_ne_zero with ⟨a, m, hm, he⟩
  rw [L.highestDyadicIndex_eq hm he] at hk
  exact L.jordanRank_two_eq_zero_of_lt hm he hk

/-- **The highest dyadic Jordan constituent of a lattice of positive rank is nonzero.** -/
lemma jordanRank_highestDyadicIndex_ne_zero (h : finrank ℤ L ≠ 0) :
    L.jordanRank 2 L.highestDyadicIndex ≠ 0 := by
  rcases Nat.exists_eq_two_pow_mul_odd L.exponent_discriminantGroup_ne_zero with ⟨a, m, hm, he⟩
  refine Nat.sSup_mem (s := {k | L.jordanRank 2 k ≠ 0}) ?_
    ⟨a, fun k ↦ L.le_of_jordanRank_two_ne_zero hm he⟩
  by_contra! hS
  rcases L.exists_isJordanSplitting_localIntegralForm 2 L.form_nondegenerate with ⟨N, hN⟩
  refine h ?_
  rw [← Module.finrank_baseChange (R := ℤ_[2]), ← finrank_top,
    ← hN.isInternal.submodule_iSup_eq_top, iSup_eq_bot.mpr fun i ↦ ?_, finrank_bot]
  have : Module.Finite ℤ_[2] (N i) := hN.finite i
  rw [← Submodule.finrank_eq_zero, ← jordanRank_eq 2 i hN]
  exact not_not.mp (Set.eq_empty_iff_forall_notMem.mp hS i)

/-- **The level is the exponent `e` of the discriminant group exactly when the highest dyadic
Jordan constituent has type `II`** (LMFDB `lattice.level`). -/
lemma level_eq_exponent_iff : L.level = AddMonoid.exponent L.DiscriminantGroup ↔
    L.dyadicJordanType L.highestDyadicIndex = .II := by
  rcases Nat.exists_eq_two_pow_mul_odd L.exponent_discriminantGroup_ne_zero with ⟨a, m, hm, he⟩
  rw [L.highestDyadicIndex_eq hm he]
  exact L.level_eq_exponent_iff_dyadicJordanType_eq hm he

/-- **The level is twice the exponent `e` of the discriminant group exactly when the highest
dyadic Jordan constituent has type `I`** (LMFDB `lattice.level`). -/
lemma level_eq_two_mul_exponent_iff : L.level = 2 * AddMonoid.exponent L.DiscriminantGroup ↔
    L.dyadicJordanType L.highestDyadicIndex = .I := by
  have h : L.level = 2 * AddMonoid.exponent L.DiscriminantGroup ↔
      ¬L.level = AddMonoid.exponent L.DiscriminantGroup :=
    ⟨fun h h' ↦ L.exponent_discriminantGroup_ne_zero (by omega),
      L.level_eq_exponent_or_eq_two_mul_exponent.resolve_left⟩
  rw [h, L.level_eq_exponent_iff]
  cases L.dyadicJordanType L.highestDyadicIndex <;> simp

/-- **The level is the smallest positive integer `N` such that `N B(v, v)` is an even integer
for every `v` in the dual lattice** (LMFDB `lattice.level`). -/
lemma isLeast_level_dualCarrier :
    IsLeast {N : ℕ | 0 < N ∧ ∀ x ∈ L.dualCarrier, ∃ k : ℤ, (N : ℚ) * L.norm x = 2 * k} L.level := by
  refine ⟨⟨L.level_pos, fun x hx ↦ ?_⟩, fun N ⟨hN, h⟩ ↦ Nat.le_of_dvd hN
    (Int.natCast_dvd_natCast.mp ((L.level_dvd_iff N).mpr ?_))⟩
  · simpa using (L.level_dvd_iff L.level).mp dvd_rfl x hx
  · simpa using h

/-- **The level of an even lattice of odd discriminant is the exponent `e` of its discriminant
group** (LMFDB `lattice.level`, its parenthetical as corrected). -/
lemma level_eq_exponent_of_isEven_of_odd_determinant (hL : L.IsEven) (hd : Odd L.determinant) :
    L.level = AddMonoid.exponent L.DiscriminantGroup :=
  L.level_eq_exponent_iff_forall_dvd.mpr fun x hx ↦
    (Int.prime_two.coprime_iff_not_dvd.mpr <| L.not_two_dvd_exponent_of_odd_determinant hd).mul_dvd
      (L.integralNorm_apply x ▸ hL x).two_dvd (hx x)

/-- **The level of an odd lattice of odd discriminant is twice the exponent `e` of its
discriminant group**, so that the parenthetical of LMFDB `lattice.level` as written fails for
these lattices. -/
lemma level_eq_two_mul_exponent_of_not_isEven_of_odd_determinant (hL : ¬L.IsEven)
    (hd : Odd L.determinant) : L.level = 2 * AddMonoid.exponent L.DiscriminantGroup := by
  refine L.level_eq_exponent_or_eq_two_mul_exponent.resolve_left fun h ↦ hL fun x ↦ ?_
  rcases (L.level_dvd_iff (AddMonoid.exponent L.DiscriminantGroup)).mp
    (Int.natCast_dvd_natCast.mpr h.dvd) x (L.le_dualCarrier x.2) with ⟨k, hk⟩
  rw [← L.integralNorm_cast] at hk
  have hk' : (AddMonoid.exponent L.DiscriminantGroup : ℤ) * L.integralNorm x = 2 * k := by
    exact_mod_cast hk
  exact even_iff_two_dvd.mpr ((Int.prime_two.dvd_or_dvd ⟨k, hk'⟩).resolve_left
    (L.not_two_dvd_exponent_of_odd_determinant hd))

end TauCeti.IntegralLattice

open TauCeti IntegralLattice

namespace LeanBridge.IntegralLattice

/-- **The parenthetical of LMFDB `lattice.level` as written fails**: the lattice `ℤⁿ`, `n > 0`,
with its standard form, for instance `ℤ` with `B(x, y) = xy`, has determinant `1`
(`TauCeti.IntegralLattice.unitLattice_determinant`), but its level is not the exponent of its
discriminant group. -/
lemma level_unitLattice_ne_exponent (ι : Type*) [Fintype ι] [Nonempty ι] :
    (unitLattice ι).level ≠ AddMonoid.exponent (unitLattice ι).DiscriminantGroup := by
  rw [level_eq_two_mul_exponent_of_not_isEven_of_odd_determinant _ (not_isEven_unitLattice ι)
    (unitLattice_determinant ι ▸ odd_one)]
  exact fun h ↦ (unitLattice ι).exponent_discriminantGroup_ne_zero (by omega)

end LeanBridge.IntegralLattice
