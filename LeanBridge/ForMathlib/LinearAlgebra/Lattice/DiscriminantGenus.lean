import LeanBridge.ForMathlib.LinearAlgebra.Lattice.DiscriminantForm
import LeanBridge.ForMathlib.LinearAlgebra.Lattice.DyadicGaussSum
import LeanBridge.ForMathlib.LinearAlgebra.Lattice.GenusSymbolCanonical
import TauCeti.NumberTheory.IntegralLattice.Localization.Discriminant.Classification
import TauCeti.NumberTheory.IntegralLattice.Localization.Discriminant.Form
import TauCeti.NumberTheory.IntegralLattice.Dyadic.Classification
import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum
import TauCeti.LinearAlgebra.FiniteBilinearModule.Primary.Component
import TauCeti.Data.ZMod.Torsion
import TauCeti.NumberTheory.Padics.RatCast

/-!
# The discriminant form and the signature determine the genus of an even lattice

Nikulin's theorem for even lattices: two nondegenerate even integral lattices with the same
signature and isometric discriminant quadratic forms lie in the same genus. With the genus
invariance of the discriminant form (Tau Ceti's
`TauCeti.IntegralLattice.SameGenus.nonempty_isometry_discriminantQuadraticModule`), two
nondegenerate even lattices lie in the same genus exactly when they have the same signature and
isometric discriminant forms, either Tau Ceti's half-norm forms with values in `ℚ / ℤ` or the
LMFDB's torsion quadratic forms `Q_L : L^∨ / L → ℚ / 2ℤ` (LMFDB `lattice.discriminant_group`).

Tau Ceti reduces the genus to the signature, the discriminant bilinear form and the `2`-adic
completion, and classifies the lattices over `ℤ_2` by the ranks and types of the constituents of a
Jordan splitting `⊕_j 2 ^ j f_j` and by their partial signed oddities. This file reads these off
the `2`-primary part of the discriminant form. Along a basis adapted to the splitting, the
`2`-primary part of `L^∨ / L` is `⊕_j (ℤ / 2 ^ j) ^ (n_j)`, with the half-norm
`x ↦ 2 ^ (-j - 1) f_j(x, x)` on the summand of index `j`. Its numbers of `2 ^ m`-torsion elements
give the ranks `n_j` for `j ≥ 1`, and the rank gives `n_0`. Its Gauss sums `Σ_x e(2 ^ m q(x))` are
products of dyadic Gauss sums of the constituents: the Gauss sum at `2 ^ m` vanishes exactly when
`f_m` is odd, which gives the types, and otherwise it is a positive real times the phase
`Φ(m) = Π_(m ≤ j) ε_j ^ (j - m) ζ₈ ^ (t_j)` in the signs `ε_j` and oddities `t_j` of the
constituents. The phases `Φ(0)` and `Φ(j + 1)` and the product of the signs, `χ₈` of the odd part
of the determinant (which the order of `L^∨ / L` and the signature fix), give the partial signed
oddities.

The odd case of Nikulin's theorem (Corollary 1.16.3: two odd lattices with the same signature and
isometric discriminant bilinear forms lie in the same genus) is not formalised.

## Main results

* `Matrix.quadGaussSum_eq_zero_of_dotProduct_mulVec_ne_zero`: a quadratic Gauss sum modulo `2`
  vanishes when some vector has odd norm.
* `LinearMap.BilinForm.dyadicGaussSum_one_eq_zero`: the dyadic Gauss sum of level `1` of a
  symmetric form with a vector of odd norm vanishes.
* `TauCeti.IntegralLattice.sameGenus_of_isometry_discriminantQuadraticModule` (LMFDB
  `lattice.discriminant_group`): two nondegenerate even lattices with the same signature and
  isometric discriminant quadratic forms lie in the same genus.
* `TauCeti.IntegralLattice.sameGenus_iff_nonempty_isometry_discriminantQuadraticModule` (LMFDB
  `lattice.discriminant_group`): the equivalence, with Tau Ceti's discriminant quadratic forms.
* `TauCeti.IntegralLattice.sameGenus_iff_exists_torsionQuadraticForm_apply_eq` (LMFDB
  `lattice.discriminant_group`): the equivalence, with the torsion quadratic forms
  `Q_L : L^∨ / L → ℚ / 2ℤ`.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, Math. USSR
  Izv. 14 (1980), 103–167, Corollary 1.9.4.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
-/

open Module Matrix TensorProduct

open LinearMap (BilinForm toMatrix₂)

namespace Matrix

/-- **A quadratic Gauss sum modulo `2` vanishes when some vector has odd norm**: for a symmetric
matrix `G` over `ℤ / 2` and a vector `e` with `eᵀ G e ≠ 0`, the translation by `e` changes the
sign of every term of `Σ_c (-1) ^ (cᵀ G c)`. -/
lemma quadGaussSum_eq_zero_of_dotProduct_mulVec_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι (ZMod (2 ^ 1))} (hG : Gᵀ = G) {e : ι → ZMod (2 ^ 1)} (he : e ⬝ᵥ G *ᵥ e ≠ 0) :
    G.quadGaussSum = 0 := by
  have hc (c : ι → ZMod (2 ^ 1)) : ZMod.stdAddChar ((c + e) ⬝ᵥ G *ᵥ (c + e)) =
      ZMod.stdAddChar (e ⬝ᵥ G *ᵥ e) * ZMod.stdAddChar (c ⬝ᵥ G *ᵥ c) := by
    have h2 : (2 : ZMod (2 ^ 1)) = 0 := by decide
    have hec : e ⬝ᵥ G *ᵥ c = c ⬝ᵥ G *ᵥ e := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hG]
    rw [← AddChar.map_add_eq_mul, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    congr 1
    linear_combination hec + (c ⬝ᵥ G *ᵥ e) * h2
  have hS : G.quadGaussSum = ZMod.stdAddChar (e ⬝ᵥ G *ᵥ e) * G.quadGaussSum := by
    rw [quadGaussSum, Finset.mul_sum, ← Fintype.sum_equiv (Equiv.addRight e)
      (fun c ↦ ZMod.stdAddChar ((c + e) ⬝ᵥ G *ᵥ (c + e))) _ fun c ↦ rfl]
    exact Finset.sum_congr rfl fun c _ ↦ hc c
  have hne : ZMod.stdAddChar (e ⬝ᵥ G *ᵥ e) ≠ 1 := fun h1 ↦
    he (ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm))
  by_contra h0
  exact hne (mul_right_cancel₀ h0 (hS.symm.trans (one_mul _).symm))

end Matrix

namespace LinearMap.BilinForm

/-- **The dyadic Gauss sum of level `1` of an odd form vanishes**: if a symmetric bilinear form
`C` over `ℤ_2` has a vector `v` of odd norm, then `Σ_(x ∈ K / 2 K) (-1) ^ C(x, x) = 0`. -/
lemma dyadicGaussSum_one_eq_zero {K : Type*} [AddCommGroup K] [Module ℤ_[2] K] [Free ℤ_[2] K]
    [Module.Finite ℤ_[2] K] {C : BilinForm ℤ_[2] K} (hCs : C.IsSymm) {v : K}
    (hv : ¬(2 : ℤ_[2]) ∣ C v v) : C.dyadicGaussSum 1 = 0 := by
  refine Matrix.quadGaussSum_eq_zero_of_dotProduct_mulVec_ne_zero ?_
    (e := PadicInt.toZModPow 1 ∘ (finBasis ℤ_[2] K).repr v) fun h0 ↦ hv ?_
  · ext i j
    simp [hCs.eq (finBasis ℤ_[2] K j)]
  · have hq : PadicInt.toZModPow 1 (C v v) = (PadicInt.toZModPow 1 ∘ (finBasis ℤ_[2] K).repr v) ⬝ᵥ
        (toMatrix₂ (finBasis ℤ_[2] K) (finBasis ℤ_[2] K) C).map (PadicInt.toZModPow 1) *ᵥ
          (PadicInt.toZModPow 1 ∘ (finBasis ℤ_[2] K).repr v) := by
      rw [apply_eq_dotProduct_toMatrix_mulVec (finBasis ℤ_[2] K), RingHom.map_dotProduct]
      exact congrArg _ (funext fun i ↦ RingHom.map_mulVec _ _ _ i)
    rw [← hq, PadicInt.toZModPow_eq_zero_iff_dvd, pow_one] at h0
    exact_mod_cast h0

end LinearMap.BilinForm

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {L : IntegralLattice V} {M : IntegralLattice W} {N : ℕ → Submodule ℤ_[2] (L.LocalCarrier 2)}
  {J : ℕ} {ι : Type*} [Fintype ι] {b : Basis ι ℤ_[2] (L.LocalCarrier 2)} {s : ι → ℕ}
  {U : Matrix ι ι ℤ_[2]}

variable (J) in
/-- The unit Gram matrix `⊕_j f_j` of a dyadic Jordan splitting `⊕_j 2 ^ j f_j` of the
localization, block diagonal along the adapted basis. -/
private noncomputable def unitGram
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N) :
    Matrix ((j : Fin J) × Fin (finrank ℤ_[2] (N j))) ((j : Fin J) × Fin (finrank ℤ_[2] (N j)))
      ℤ_[2] :=
  blockDiagonal' fun j : Fin J ↦ toMatrix₂ (finBasis ℤ_[2] (N j)) (finBasis ℤ_[2] (N j))
    (h.unitForm j)

/-- The unit Gram matrix has a unit determinant. -/
private lemma isUnit_det_unitGram
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N) :
    IsUnit (unitGram J h).det := by
  rw [unitGram, det_blockDiagonal']
  exact IsUnit.prod_univ_iff.mpr fun j ↦
    BilinForm.isUnit_det_toMatrix₂_of_isPerfPair _ (h.isPerfPair_unitForm j)

/-- In the adapted basis, the form is `2 ^ j` times the unit Gram matrix. -/
private lemma localIntegralForm_adaptedBasis
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N) (hJ : ∀ j, J ≤ j → N j = ⊥)
    (a a' : (j : Fin J) × Fin (finrank ℤ_[2] (N j))) :
    L.localIntegralForm 2 (h.adaptedBasis hJ a) (h.adaptedBasis hJ a') =
      2 ^ (a.1 : ℕ) * unitGram J h a a' := by
  rw [← LinearMap.toMatrix₂_apply, h.toMatrix₂_adaptedBasis hJ, unitGram]
  rcases a with ⟨j, i⟩
  rcases a' with ⟨j', i'⟩
  rcases eq_or_ne j j' with rfl | hjj
  · simp
  · simp [blockDiagonal'_apply_ne _ _ _ hjj]

variable [L.IsNondegenerate] in
/-- If `2 ^ k` divides `B(x, y)` for every `y`, then `2 ^ (-k) x` lies in the localized dual. -/
private lemma exists_localizationDualToCompletion_eq {x : L.LocalCarrier 2} {k : ℕ}
    (hx : ∀ y, (2 : ℤ_[2]) ^ k ∣ L.localIntegralForm 2 x y) :
    ∃ z : L.LocalDualCarrier 2, L.localizationDualToCompletion 2 z =
      ((2 : ℚ_[2]) ^ k)⁻¹ • L.localizationToCompletion 2 x := by
  rw [← LinearMap.mem_range, range_localizationDualToCompletion, BilinForm.mem_dualSubmodule]
  rintro _ ⟨y, rfl⟩
  rcases hx y with ⟨t, ht⟩
  refine Submodule.mem_one.mpr ⟨t, ?_⟩
  rw [BilinForm.smul_left, completedRationalForm_localizationToCompletion, ht, map_mul, map_pow,
    map_ofNat, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]

/-- For a basis `b` of the localization with `B(b a, b a') = 2 ^ (s a) U(a, a')`, the form pairs
`b a` with anything into `2 ^ (s a) ℤ_2`. -/
private lemma two_pow_dvd_localIntegralForm
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') (a : ι)
    (y : L.LocalCarrier 2) : (2 : ℤ_[2]) ^ s a ∣ L.localIntegralForm 2 (b a) y := by
  refine ⟨(U *ᵥ b.repr y) a, ?_⟩
  conv_lhs => rw [← b.sum_repr y]
  simp only [map_sum, map_smul, hb, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring1

variable [L.IsNondegenerate] in
/-- For a basis `b` of the localization with `B(b a, b a') = 2 ^ (s a) U(a, a')`, the vector
`2 ^ (-s a) b a` of the localized dual. -/
private noncomputable def dualVector
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') (a : ι) :
    L.LocalDualCarrier 2 :=
  (exists_localizationDualToCompletion_eq (two_pow_dvd_localIntegralForm hb a)).choose

variable [L.IsNondegenerate] in
/-- The image of `dualVector` in the completed rational space is `2 ^ (-s a) b a`. -/
private lemma localizationDualToCompletion_dualVector
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') (a : ι) :
    L.localizationDualToCompletion 2 (dualVector hb a) =
      ((2 : ℚ_[2]) ^ s a)⁻¹ • L.localizationToCompletion 2 (b a) :=
  (exists_localizationDualToCompletion_eq (two_pow_dvd_localIntegralForm hb a)).choose_spec

variable [L.IsNondegenerate] in
/-- The dual vectors pair with the basis through `U`. -/
private lemma localDualPairingEquiv_dualVector
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') (a a' : ι) :
    L.localDualPairingEquiv 2 (dualVector hb a) (b a') = U a a' := by
  refine FaithfulSMul.algebraMap_injective ℤ_[2] ℚ_[2] ?_
  rw [← completedRationalForm_localizationDualToCompletion, localizationDualToCompletion_dualVector,
    BilinForm.smul_left, completedRationalForm_localizationToCompletion, hb, map_mul, map_pow,
    map_ofNat, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]

variable [L.IsNondegenerate] in
/-- The localized perfect pairing on the localized carrier is the localized form. -/
private lemma localDualPairingEquiv_localCarrierToDual (x y : L.LocalCarrier 2) :
    L.localDualPairingEquiv 2 (L.localCarrierToDual 2 x) y = L.localIntegralForm 2 x y := by
  refine FaithfulSMul.algebraMap_injective ℤ_[2] ℚ_[2] ?_
  rw [← completedRationalForm_localizationDualToCompletion,
    localizationDualToCompletion_localCarrierToDual, completedRationalForm_localizationToCompletion]

variable [L.IsNondegenerate] in
/-- A combination of the dual vectors pairs with the basis through `U`. -/
private lemma localDualPairingEquiv_sum_smul_dualVector
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') (w : ι → ℤ_[2]) (a' : ι) :
    L.localDualPairingEquiv 2 (∑ a, w a • dualVector hb a) (b a') = (w ᵥ* U) a' := by
  simp [localDualPairingEquiv_dualVector, vecMul, dotProduct]

variable [L.IsNondegenerate] in
/-- `2 ^ (s a)` times the dual vector indexed by `a` is the basis vector `b a`. -/
private lemma two_pow_smul_dualVector
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') (a : ι) :
    (2 : ℤ_[2]) ^ s a • dualVector hb a = L.localCarrierToDual 2 (b a) := by
  refine L.localizationDualToCompletion_injective 2 ?_
  rw [map_smul, localizationDualToCompletion_localCarrierToDual,
    localizationDualToCompletion_dualVector, ← algebraMap_smul ℚ_[2], smul_smul, map_pow,
    map_ofNat, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

variable [L.IsNondegenerate] [DecidableEq ι] in
/-- The dual vectors span the localized dual when `U` is invertible. -/
private lemma exists_eq_sum_smul_dualVector
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') (hU : IsUnit U.det)
    (z : L.LocalDualCarrier 2) : ∃ w : ι → ℤ_[2], z = ∑ a, w a • dualVector hb a := by
  refine ⟨(fun a' ↦ L.localDualPairingEquiv 2 z (b a')) ᵥ* U⁻¹,
    (L.localDualPairingEquiv 2).injective (b.ext fun a' ↦ ?_)⟩
  rw [localDualPairingEquiv_sum_smul_dualVector, vecMul_vecMul, nonsing_inv_mul _ hU, vecMul_one]

variable [L.IsNondegenerate] in
/-- A combination of the dual vectors with coefficients divisible by the scales lies in the
localized carrier. -/
private lemma sum_smul_dualVector_mem_range
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') {w : ι → ℤ_[2]}
    (hw : ∀ a, (2 : ℤ_[2]) ^ s a ∣ w a) :
    ∑ a, w a • dualVector hb a ∈ LinearMap.range (L.localCarrierToDual 2) := by
  choose t ht using hw
  refine ⟨∑ a, t a • b a, ?_⟩
  simp only [map_sum, map_smul, ← two_pow_smul_dualVector hb, smul_smul, ht, mul_comm]

variable [L.IsNondegenerate] [DecidableEq ι] in
/-- A combination of the dual vectors in the localized carrier has coefficients divisible by the
scales. -/
private lemma two_pow_dvd_of_sum_smul_dualVector_mem_range
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') (hU : IsUnit U.det)
    {w : ι → ℤ_[2]} (hw : ∑ a, w a • dualVector hb a ∈ LinearMap.range (L.localCarrierToDual 2))
    (a : ι) : (2 : ℤ_[2]) ^ s a ∣ w a := by
  rcases hw with ⟨x, hx⟩
  have hU' : w ᵥ* U = (fun a ↦ 2 ^ s a * b.repr x a) ᵥ* U := by
    funext a'
    rw [← localDualPairingEquiv_sum_smul_dualVector hb, ← hx,
      localDualPairingEquiv_localCarrierToDual]
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hb, vecMul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring1
  have hw' : w ᵥ* U ᵥ* U⁻¹ = (fun a ↦ 2 ^ s a * b.repr x a) ᵥ* U ᵥ* U⁻¹ :=
    congrArg (· ᵥ* U⁻¹) hU'
  simp only [vecMul_vecMul, mul_nonsing_inv _ hU, vecMul_one] at hw'
  exact ⟨_, congrFun hw' a⟩

variable [L.IsNondegenerate] in
/-- The class of the dual vector indexed by `a` in the discriminant group of the localization, as
a homomorphism from `ℤ / 2 ^ (s a)`. -/
private noncomputable def dualClass
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') (a : ι) :
    ZMod (2 ^ s a) →+ L.LocalDiscriminantGroup 2 :=
  ZMod.lift _ ⟨zmultiplesHom _ (Submodule.Quotient.mk (dualVector hb a)), by
    rw [zmultiplesHom_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      ← Int.cast_smul_eq_zsmul ℤ_[2], Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat,
      two_pow_smul_dualVector]
    exact LinearMap.mem_range_self _ _⟩

variable [L.IsNondegenerate] in
/-- The value of `dualClass` on the class of a natural number. -/
private lemma dualClass_natCast (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a')
    (a : ι) (k : ℕ) : dualClass hb a k = Submodule.Quotient.mk ((k : ℤ_[2]) • dualVector hb a) := by
  have hk : ((k : ℤ) : ZMod (2 ^ s a)) = k := Int.cast_natCast k
  rw [← hk, dualClass, ZMod.lift_coe, zmultiplesHom_apply, ← Submodule.Quotient.mk_smul,
    ← Int.cast_smul_eq_zsmul ℤ_[2], Int.cast_natCast]

variable [L.IsNondegenerate] in
/-- The homomorphism `(c_a)_a ↦ Σ_a c_a [2 ^ (-s a) b a]` from `⊕_a ℤ / 2 ^ (s a)` to the
discriminant group of the localization. -/
private noncomputable def dualClassHom
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') :
    ((a : ι) → ZMod (2 ^ s a)) →+ L.LocalDiscriminantGroup 2 :=
  ∑ a, (dualClass hb a).comp (Pi.evalAddMonoidHom (fun a ↦ ZMod (2 ^ s a)) a)

variable [L.IsNondegenerate] in
/-- The value of `dualClassHom` on a family of classes of natural numbers. -/
private lemma dualClassHom_natCast
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') (n : ι → ℕ) :
    dualClassHom hb (fun a ↦ (n a : ZMod (2 ^ s a))) =
      Submodule.Quotient.mk (∑ a, (n a : ℤ_[2]) • dualVector hb a) := by
  simp [dualClassHom, dualClass_natCast, ← Submodule.mkQ_apply]

variable [L.IsNondegenerate] [DecidableEq ι] in
/-- **The discriminant group of the localization is `⊕_a ℤ / 2 ^ (s a)`**, through
`dualClassHom`, when `U` is invertible. -/
private lemma bijective_dualClassHom
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') (hU : IsUnit U.det) :
    Function.Bijective (dualClassHom hb) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc ↦ funext fun a ↦ ?_, fun z ↦ ?_⟩
  · have hcn : c = fun a ↦ ((c a).val : ZMod (2 ^ s a)) :=
      funext fun a ↦ (ZMod.natCast_zmod_val (c a)).symm
    rw [hcn, dualClassHom_natCast, Submodule.Quotient.mk_eq_zero] at hc
    have h0 : PadicInt.toZModPow (s a) ((c a).val : ℤ_[2]) = 0 :=
      (PadicInt.toZModPow_eq_zero_iff_dvd _ _).mpr
        (two_pow_dvd_of_sum_smul_dualVector_mem_range hb hU hc a)
    rwa [map_natCast, ZMod.natCast_zmod_val] at h0
  · rcases Submodule.Quotient.mk_surjective _ z with ⟨z, rfl⟩
    rcases exists_eq_sum_smul_dualVector hb hU z with ⟨w, rfl⟩
    refine ⟨fun a ↦ ((PadicInt.toZModPow (s a) (w a)).val : ZMod (2 ^ s a)), ?_⟩
    rw [dualClassHom_natCast, Submodule.Quotient.eq, ← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    refine sum_smul_dualVector_mem_range hb fun a ↦ (PadicInt.toZModPow_eq_zero_iff_dvd _ _).mp ?_
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]

/-- `gcd(2 ^ m, 2 ^ k) = 2 ^ min(m, k)`. -/
private lemma gcd_two_pow_two_pow (m k : ℕ) : (2 ^ m).gcd (2 ^ k) = 2 ^ min m k := by
  rcases le_total m k with hmk | hkm
  · rw [Nat.gcd_eq_left (pow_dvd_pow 2 hmk), min_eq_left hmk]
  · rw [Nat.gcd_eq_right (pow_dvd_pow 2 hkm), min_eq_right hkm]

variable [L.IsNondegenerate] [DecidableEq ι] in
/-- **The `2 ^ m`-torsion of the `2`-primary discriminant group** has `2 ^ Σ_a min(m, s a)`
elements, the group being `⊕_a ℤ / 2 ^ (s a)`. -/
private lemma natCard_torsionBy_primaryComponent
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') (hU : IsUnit U.det)
    (m : ℕ) : Nat.card (AddSubgroup.torsionBy (AddCommGroup.primaryComponent L.DiscriminantGroup 2)
      (2 ^ m : ℕ)) = 2 ^ ∑ a, min m (s a) := by
  rw [Nat.card_congr (((L.primaryComponentEquivLocalDiscriminantGroup 2).trans
    (AddEquiv.ofBijective _ (bijective_dualClassHom hb hU)).symm).torsionByCongr _).toEquiv,
    Nat.card_congr (AddSubgroup.torsionByPiEquiv _ _).toEquiv, Nat.card_pi,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [ZMod.card_torsionBy, gcd_two_pow_two_pow]

/-- A representative of a `2`-primary discriminant class has a half-norm with a `2`-power
denominator. -/
private lemma exists_two_pow_mul_form_self_div_two_eq_intCast (hL : L.IsEven) {x : L.dualCarrier}
    (hx : (Submodule.Quotient.mk x : L.DiscriminantGroup) ∈
      AddCommGroup.primaryComponent L.DiscriminantGroup 2) :
    ∃ (k : ℕ) (n : ℤ), (2 : ℚ) ^ k * (L.form x x / 2) = n := by
  rcases AddCommGroup.mem_primaryComponent.mp hx with ⟨k, hk⟩
  have h0 : L.discriminantQuadraticMap hL (Submodule.Quotient.mk (2 ^ k • x)) = 0 := by
    rw [Submodule.Quotient.mk_smul, hk, map_zero]
  rcases (L.discriminantQuadraticMap_mk_eq_zero_iff hL _).mp h0 with ⟨n, hn⟩
  refine ⟨2 * k, n, ?_⟩
  simp only [Submodule.coe_smul_of_tower, map_nsmul, LinearMap.smul_apply] at hn
  push_cast at hn ⊢
  linear_combination hn / 2

variable [L.IsNondegenerate] in
/-- The half-norm of the `2`-primary class of a local dual vector `z` is `r` modulo `1`, as soon
as the rational `r` has a `2`-power denominator and differs from `B(z, z) / 2` by an element of
`ℤ_2`. -/
private lemma discriminantQuadraticMap_symm_mk_eq (hL : L.IsEven) {z : L.LocalDualCarrier 2} {r : ℚ}
    {k : ℕ} {n : ℤ} (hr : (2 : ℚ) ^ k * r = n) {t : ℤ_[2]}
    (ht : L.completedRationalForm 2 (L.localizationDualToCompletion 2 z)
      (L.localizationDualToCompletion 2 z) / 2 = r + algebraMap ℤ_[2] ℚ_[2] t) :
    L.discriminantQuadraticMap hL ((L.primaryComponentEquivLocalDiscriminantGroup 2).symm
      (Submodule.Quotient.mk z)) = r := by
  rcases Submodule.Quotient.mk_surjective _ ((L.primaryComponentEquivLocalDiscriminantGroup 2).symm
    (Submodule.Quotient.mk z) : L.DiscriminantGroup) with ⟨x, hx⟩
  rcases exists_one_tmul_eq_add_localCarrierToDual hx with ⟨y, hy⟩
  rcases exists_two_pow_mul_form_self_div_two_eq_intCast hL (hx ▸
    ((L.primaryComponentEquivLocalDiscriminantGroup 2).symm (Submodule.Quotient.mk z)).property)
    with ⟨k', n', hn'⟩
  rcases hL.two_dvd_localIntegralForm_apply_self y with ⟨w, hw⟩
  have h1 : L.completedRationalForm 2 (L.localizationDualToCompletion 2 (1 ⊗ₜ x))
      (L.localizationDualToCompletion 2 (1 ⊗ₜ x)) = ((L.form x x : ℚ) : ℚ_[2]) := by
    simp
  rw [hy] at h1
  simp only [map_add, LinearMap.add_apply, localizationDualToCompletion_localCarrierToDual,
    completedRationalForm_localizationToCompletion, hw, map_mul, map_ofNat] at h1
  rw [(L.isSymm_completedRationalForm 2).eq (L.localizationToCompletion 2 y),
    completedRationalForm_localizationDualToCompletion] at h1
  rw [← hx, discriminantQuadraticMap_mk]
  refine Padic.addCircle_coe_eq_coe_of_eq_add_algebraMap (k := k' + k)
    (n := 2 ^ k * n' - 2 ^ k' * n) ?_ (z := t + L.localDualPairingEquiv 2 z y + w) ?_
  · push_cast
    linear_combination (2 : ℚ) ^ k * hn' - (2 : ℚ) ^ k' * hr
  · rw [map_add, map_add]
    push_cast
    linear_combination -h1 / 2 + ht

/-- `e(x / n)` for the class of `x` modulo `n`, through the rational circle, is the standard
additive character of `ℤ / n`. -/
private lemma expCircle_toRatAddCircle {n : ℕ} [NeZero n] (x : ZMod n) :
    expCircle (ZMod.toRatAddCircle n x) = ZMod.stdAddChar x := by
  rw [ZMod.toRatAddCircle_apply, expCircle_coe, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  push_cast
  congr 1
  ring1

variable [L.IsNondegenerate] in
/-- The completed form between a local dual vector and a combination of the dual vectors. -/
private lemma completedRationalForm_sum_smul_dualVector
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') (z : L.LocalDualCarrier 2)
    (w : ι → ℤ_[2]) : L.completedRationalForm 2 (L.localizationDualToCompletion 2 z)
      (L.localizationDualToCompletion 2 (∑ a, w a • dualVector hb a)) =
      ∑ a, ((2 : ℚ_[2]) ^ s a)⁻¹ *
        algebraMap ℤ_[2] ℚ_[2] (w a * L.localDualPairingEquiv 2 z (b a)) := by
  simp only [map_sum, localizationDualToCompletion_dualVector, LinearMap.map_smul_of_tower,
    completedRationalForm_localizationDualToCompletion, smul_eq_mul]
  simp only [Algebra.smul_def, map_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by ring1

variable [L.IsNondegenerate] [DecidableEq ι] in
/-- `2 ^ K B(y, y)` for `y = Σ_a w_a 2 ^ (-s a) b a` is `wᵀ D w`, where `D = U diag(2 ^ (K - s a))`
and `s a ≤ K`. -/
private lemma two_pow_mul_completedRationalForm_sum_smul_dualVector
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') {K : ℕ} (hK : ∀ a, s a ≤ K)
    (w : ι → ℤ_[2]) : (2 : ℚ_[2]) ^ K * L.completedRationalForm 2
      (L.localizationDualToCompletion 2 (∑ a, w a • dualVector hb a))
      (L.localizationDualToCompletion 2 (∑ a, w a • dualVector hb a)) =
      algebraMap ℤ_[2] ℚ_[2] (w ⬝ᵥ (U * diagonal fun a ↦ (2 : ℤ_[2]) ^ (K - s a)) *ᵥ w) := by
  rw [completedRationalForm_sum_smul_dualVector, Finset.mul_sum, dotProduct_mulVec,
    ← vecMul_vecMul, dotProduct, map_sum (algebraMap ℤ_[2] ℚ_[2])]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [vecMul_diagonal, localDualPairingEquiv_sum_smul_dualVector]
  simp only [map_mul, map_pow, map_ofNat]
  rw [pow_sub₀ _ two_ne_zero (hK a)]
  ring1

/-- An element of `ℤ_2` is its residue modulo `2 ^ k` plus a multiple of `2 ^ k`. -/
private lemma exists_eq_val_toZModPow_add (k : ℕ) (x : ℤ_[2]) :
    ∃ t : ℤ_[2], x = ((PadicInt.toZModPow k x).val : ℤ_[2]) + 2 ^ k * t := by
  have hx : PadicInt.toZModPow k (x - ((PadicInt.toZModPow k x).val : ℤ_[2])) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rcases (PadicInt.toZModPow_eq_zero_iff_dvd _ _).mp hx with ⟨t, ht⟩
  exact ⟨t, by linear_combination ht⟩

variable [L.IsNondegenerate] [DecidableEq ι] in
/-- **The discriminant quadratic form in the dual vectors**: the `2`-primary class of
`Σ_a w_a 2 ^ (-s a) b a` has half-norm `wᵀ D w / 2 ^ (K + 1)` modulo `1`, where
`D = U diag(2 ^ (K - s a))` and `s a ≤ K`. -/
private lemma discriminantQuadraticMap_symm_mk (hL : L.IsEven)
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') {K : ℕ} (hK : ∀ a, s a ≤ K)
    (w : ι → ℤ_[2]) :
    L.discriminantQuadraticMap hL ((L.primaryComponentEquivLocalDiscriminantGroup 2).symm
      (Submodule.Quotient.mk (∑ a, w a • dualVector hb a))) =
      ZMod.toRatAddCircle (2 ^ (K + 1)) (PadicInt.toZModPow (K + 1)
        (w ⬝ᵥ (U * diagonal fun a ↦ (2 : ℤ_[2]) ^ (K - s a)) *ᵥ w)) := by
  rcases exists_eq_val_toZModPow_add (K + 1)
    (w ⬝ᵥ (U * diagonal fun a ↦ (2 : ℤ_[2]) ^ (K - s a)) *ᵥ w) with ⟨t, ht⟩
  have h2K : (2 : ℚ_[2]) ^ K * L.completedRationalForm 2
      (L.localizationDualToCompletion 2 (∑ a, w a • dualVector hb a))
      (L.localizationDualToCompletion 2 (∑ a, w a • dualVector hb a)) =
      ((PadicInt.toZModPow (K + 1) (w ⬝ᵥ (U * diagonal fun a ↦ (2 : ℤ_[2]) ^ (K - s a)) *ᵥ
        w)).val : ℚ_[2]) + 2 ^ (K + 1) * algebraMap ℤ_[2] ℚ_[2] t := by
    rw [two_pow_mul_completedRationalForm_sum_smul_dualVector hb hK]
    refine (congrArg (algebraMap ℤ_[2] ℚ_[2]) ht).trans ?_
    rw [map_add, map_mul, map_pow, map_ofNat, map_natCast]
  refine (discriminantQuadraticMap_symm_mk_eq hL (k := K + 1)
    (n := ((PadicInt.toZModPow (K + 1) (w ⬝ᵥ (U * diagonal fun a ↦ (2 : ℤ_[2]) ^ (K - s a)) *ᵥ
      w)).val : ℤ)) ?_ (t := t) ?_).trans (ZMod.toRatAddCircle_apply _ _).symm
  · push_cast
    field_simp
  · push_cast
    field_simp
    linear_combination 2 * h2K

variable [L.IsNondegenerate] [DecidableEq ι] in
/-- **The Gauss sums of the `2`-primary discriminant form in the dual vectors**: a positive
multiple of `Σ_x e(2 ^ m q(x))` is the quadratic Gauss sum of `2 ^ m D` modulo `2 ^ (K + 1)`,
where `D = U diag(2 ^ (K - s a))` and `s a ≤ K`. -/
private lemma exists_natCast_mul_scaledGaussSum_eq (hL : L.IsEven)
    (hb : ∀ a a', L.localIntegralForm 2 (b a) (b a') = 2 ^ s a * U a a') (hU : IsUnit U.det) {K : ℕ}
    (hK : ∀ a, s a ≤ K) (m : ℕ) : ∃ n : ℕ, 0 < n ∧ (n : ℂ) *
      ((L.discriminantQuadraticModule hL).primaryComponent 2).scaledGaussSum (2 ^ m) =
        ((2 ^ m : ZMod (2 ^ (K + 1))) • (U * diagonal fun a ↦ (2 : ℤ_[2]) ^ (K - s a)).map
          (PadicInt.toZModPow (K + 1))).quadGaussSum := by
  have hdvd (a : ι) : 2 ^ s a ∣ 2 ^ (K + 1) := pow_dvd_pow 2 (Nat.le_succ_of_le (hK a))
  let π : (ι → ZMod (2 ^ (K + 1))) →+ (a : ι) → ZMod (2 ^ s a) :=
    AddMonoidHom.pi fun a ↦ (ZMod.castHom (hdvd a) (ZMod (2 ^ s a))).toAddMonoidHom.comp
      (Pi.evalAddMonoidHom (fun _ ↦ ZMod (2 ^ (K + 1))) a)
  have hπ : Function.Surjective π := fun y ↦ ⟨fun a ↦ ((y a).val : ZMod (2 ^ (K + 1))),
    funext fun a ↦ (ZMod.cast_natCast (hdvd a) _).trans (ZMod.natCast_zmod_val (y a))⟩
  have hΓ : ((L.discriminantQuadraticModule hL).primaryComponent 2).scaledGaussSum (2 ^ m) =
      ∑ y : (a : ι) → ZMod (2 ^ s a), expCircle ((2 ^ m : ℕ) • L.discriminantQuadraticMap hL
        ((L.primaryComponentEquivLocalDiscriminantGroup 2).symm (dualClassHom hb y))) :=
    (finsum_comp_equiv (f := fun x : AddCommGroup.primaryComponent L.DiscriminantGroup 2 ↦
      expCircle ((2 ^ m : ℕ) • L.discriminantQuadraticMap hL x))
      ((AddEquiv.ofBijective _ (bijective_dualClassHom hb hU)).trans
        (L.primaryComponentEquivLocalDiscriminantGroup 2).symm).toEquiv).symm.trans
          (finsum_eq_sum_of_fintype _)
  refine ⟨Nat.card π.ker, Nat.card_pos, ?_⟩
  rw [hΓ, ← nsmul_eq_mul, ← π.sum_comp_of_surjective hπ, quadGaussSum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc : PadicInt.toZModPow (K + 1) ((fun a ↦ ((c a).val : ℤ_[2])) ⬝ᵥ
      (U * diagonal fun a ↦ (2 : ℤ_[2]) ^ (K - s a)) *ᵥ fun a ↦ ((c a).val : ℤ_[2])) =
      c ⬝ᵥ (U * diagonal fun a ↦ (2 : ℤ_[2]) ^ (K - s a)).map (PadicInt.toZModPow (K + 1)) *ᵥ
        c := by
    have hcv : PadicInt.toZModPow (K + 1) ∘ (fun a ↦ ((c a).val : ℤ_[2])) = c :=
      funext fun a ↦ by simp
    rw [RingHom.map_dotProduct, hcv]
    exact congrArg _ ((funext fun i ↦ RingHom.map_mulVec _ _ _ i).trans (by rw [hcv]))
  have hπc : π c = fun a ↦ ((c a).val : ZMod (2 ^ s a)) := funext fun a ↦ ZMod.cast_eq_val (c a)
  rw [hπc, dualClassHom_natCast, discriminantQuadraticMap_symm_mk hL hb hK, ← map_nsmul,
    expCircle_toRatAddCircle, hc, nsmul_eq_mul, smul_mulVec, dotProduct_smul, smul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]

variable (J) in
/-- The phase `Φ(m) = Π_(m ≤ j < J) ε_j ^ (j - m) ζ₈ ^ (t_j)` of the Gauss sums of the
`2`-primary discriminant form, read off a dyadic Jordan splitting with signs `ε_j` and oddities
`t_j`. -/
private noncomputable def gaussPhase
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N) (m : ℕ) : ℂ :=
  ∏ j ∈ Finset.range J,
    if m ≤ j then (h.dyadicSign j : ℂ) ^ (j - m) * ZMod.stdAddChar (h.dyadicOddity j) else 1

/-- The phase of the Gauss sums has absolute value `1`. -/
private lemma norm_gaussPhase (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N)
    (m : ℕ) : ‖gaussPhase J h m‖ = 1 := by
  rw [gaussPhase, norm_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  split_ifs
  · rw [norm_mul, norm_pow, AddChar.norm_apply, mul_one]
    rcases h.dyadicSign_eq_one_or_eq_neg_one (j := j) with h1 | h1 <;> simp [h1]
  · exact norm_one

/-- The matrix `2 ^ m D` modulo `2 ^ (J + 1)` along the adapted basis of a dyadic Jordan
splitting is block diagonal, with blocks the Gram matrices of `2 ^ (m + J - j) f_j`. -/
private lemma smul_map_unitGram_mul_diagonal
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N) (m : ℕ) :
    (2 ^ m : ZMod (2 ^ (J + 1))) • (unitGram J h * diagonal fun a : (j : Fin J) ×
      Fin (finrank ℤ_[2] (N j)) ↦ (2 : ℤ_[2]) ^ (J - (a.1 : ℕ))).map (PadicInt.toZModPow (J + 1)) =
      blockDiagonal' fun j : Fin J ↦ (toMatrix₂ (finBasis ℤ_[2] (N j)) (finBasis ℤ_[2] (N j))
        ((2 : ℤ_[2]) ^ (m + (J - j)) • h.unitForm j)).map (PadicInt.toZModPow (J + 1)) := by
  ext ⟨j, i⟩ ⟨j', i'⟩
  rcases eq_or_ne j j' with rfl | hjj
  · simp only [unitGram, Matrix.smul_apply, map_apply, mul_diagonal, blockDiagonal'_apply_eq,
      LinearMap.toMatrix₂_apply, LinearMap.smul_apply, smul_eq_mul, map_mul, map_pow, map_ofNat]
    ring1
  · simp [unitGram, blockDiagonal'_apply_ne _ _ _ hjj]

/-- The quadratic Gauss sum of `2 ^ m D` along the adapted basis is the product of the dyadic
Gauss sums of level `J + 1` of the constituents `2 ^ (m + J - j) f_j`. -/
private lemma quadGaussSum_smul_map_unitGram_mul_diagonal
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N) (m : ℕ) :
    ((2 ^ m : ZMod (2 ^ (J + 1))) • (unitGram J h * diagonal fun a : (j : Fin J) ×
      Fin (finrank ℤ_[2] (N j)) ↦ (2 : ℤ_[2]) ^ (J - (a.1 : ℕ))).map
        (PadicInt.toZModPow (J + 1))).quadGaussSum =
      ∏ j : Fin J, ((2 : ℤ_[2]) ^ (m + (J - j)) • h.unitForm j).dyadicGaussSum (J + 1) := by
  rw [smul_map_unitGram_mul_diagonal, quadGaussSum_blockDiagonal']
  rfl

/-- The dyadic Gauss sum of level `J + 1` of `2 ^ (m + J - j) f_j`, for `j < J`, is a positive
multiple of `ε_j ^ (j - m) ζ₈ ^ (t_j)` if `m ≤ j` and is positive if `j < m`, provided `f_j` is
even when `j = m`. -/
private lemma exists_dyadicGaussSum_two_pow_smul_unitForm_eq
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N) {j m : ℕ} (hj : j < J)
    (hm : j = m → ∀ x : N j, (2 : ℤ_[2]) ∣ h.unitForm j x x) :
    ∃ r : ℝ, 0 < r ∧ ((2 : ℤ_[2]) ^ (m + (J - j)) • h.unitForm j).dyadicGaussSum (J + 1) =
      r * if m ≤ j then (h.dyadicSign j : ℂ) ^ (j - m) * ZMod.stdAddChar (h.dyadicOddity j)
        else 1 := by
  rcases lt_trichotomy j m with hjm | hjm | hjm
  · refine ⟨2 ^ ((J + 1) * finrank ℤ_[2] (N j)), by positivity, ?_⟩
    rw [ite_eq_right (not_le.mpr hjm), mul_one,
      BilinForm.dyadicGaussSum_eq_of_forall_dvd _ _ fun x ↦ ?_]
    · push_cast
      rfl
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  · subst hjm
    have hj2 (x : N j) : (2 : ℤ_[2]) ^ 1 ∣ h.unitForm j x x := by
      rw [pow_one]
      exact hm rfl x
    refine ⟨2 ^ (J * finrank ℤ_[2] (N j)) * 2 ^ (1 * finrank ℤ_[2] (N j)), by positivity, ?_⟩
    rw [ite_eq_left le_rfl, Nat.sub_self, pow_zero, one_mul, show j + (J - j) = J by omega,
      show J + 1 = 1 + J by omega, BilinForm.dyadicGaussSum_two_pow_smul,
      BilinForm.dyadicGaussSum_eq_of_forall_dvd _ _ hj2, BilinForm.IsJordanSplitting.dyadicOddity,
      BilinForm.dyadicOddity_eq_zero_of_forall_two_dvd (h.isPerfPair_unitForm j)
        (h.isSymm_unitForm (L.isSymm_localIntegralForm 2)) (hm rfl), AddChar.map_zero_eq_one,
      mul_one]
    push_cast
    ring1
  · refine ⟨2 ^ ((m + (J - j)) * finrank ℤ_[2] (N j)) *
      √2 ^ ((j - m + 1 + 1) * finrank ℤ_[2] (N j)), by positivity, ?_⟩
    rw [ite_eq_left hjm.le, show J + 1 = j - m + 1 + (m + (J - j)) by omega,
      BilinForm.dyadicGaussSum_two_pow_smul,
      h.dyadicGaussSum_unitForm (j - m + 1) (L.isSymm_localIntegralForm 2) j (by omega),
      show j - m + 1 - 1 = j - m by omega]
    push_cast
    ring1

variable [L.IsNondegenerate] in
/-- **The Gauss sums of the `2`-primary discriminant form at a scale of type `II`**: if the
constituent of scale `2 ^ m` of a dyadic Jordan splitting is even, then `Σ_x e(2 ^ m q(x))` is a
positive multiple of the phase `Φ(m)`. -/
private lemma exists_scaledGaussSum_eq (hL : L.IsEven)
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N) (hJ : ∀ j, J ≤ j → N j = ⊥)
    {m : ℕ} (hm : ∀ x : N m, (2 : ℤ_[2]) ∣ h.unitForm m x x) : ∃ r : ℝ, 0 < r ∧
      ((L.discriminantQuadraticModule hL).primaryComponent 2).scaledGaussSum (2 ^ m) =
        r * gaussPhase J h m := by
  rcases exists_natCast_mul_scaledGaussSum_eq hL (localIntegralForm_adaptedBasis h hJ)
    (isUnit_det_unitGram h) (K := J) (fun a ↦ a.1.isLt.le) m with ⟨n, hn, hΓ⟩
  choose r hr hrΓ using fun j : Fin J ↦ exists_dyadicGaussSum_two_pow_smul_unitForm_eq h j.isLt
    (m := m) fun hjm x ↦ by
      subst hjm
      exact hm x
  rw [quadGaussSum_smul_map_unitGram_mul_diagonal] at hΓ
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨(∏ j, r j) / n, div_pos (Finset.prod_pos fun j _ ↦ hr j) (Nat.cast_pos.mpr hn), ?_⟩
  refine mul_left_cancel₀ hn' ?_
  rw [hΓ, Finset.prod_congr rfl fun j _ ↦ hrΓ j, Finset.prod_mul_distrib, gaussPhase,
    ← Fin.prod_univ_eq_prod_range]
  push_cast
  field_simp

variable [L.IsNondegenerate] in
/-- **The Gauss sums of the `2`-primary discriminant form at a scale of type `I`** vanish: if the
constituent of scale `2 ^ m` of a dyadic Jordan splitting is odd, then `Σ_x e(2 ^ m q(x)) = 0`. -/
private lemma scaledGaussSum_eq_zero (hL : L.IsEven)
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N) (hJ : ∀ j, J ≤ j → N j = ⊥)
    {m : ℕ} (hmJ : m < J) {x : N m} (hx : ¬(2 : ℤ_[2]) ∣ h.unitForm m x x) :
    ((L.discriminantQuadraticModule hL).primaryComponent 2).scaledGaussSum (2 ^ m) = 0 := by
  rcases exists_natCast_mul_scaledGaussSum_eq hL (localIntegralForm_adaptedBasis h hJ)
    (isUnit_det_unitGram h) (K := J) (fun a ↦ a.1.isLt.le) m with ⟨n, hn, hΓ⟩
  have h0 : ((2 : ℤ_[2]) ^ (m + (J - m)) • h.unitForm m).dyadicGaussSum (J + 1) = 0 := by
    rw [show J + 1 = 1 + (m + (J - m)) by omega, BilinForm.dyadicGaussSum_two_pow_smul,
      BilinForm.dyadicGaussSum_one_eq_zero (h.isSymm_unitForm (L.isSymm_localIntegralForm 2)) hx,
      mul_zero]
  have hprod :
      ∏ j : Fin J, ((2 : ℤ_[2]) ^ (m + (J - j)) • h.unitForm j).dyadicGaussSum (J + 1) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨m, hmJ⟩) ?_
    exact h0
  rw [quadGaussSum_smul_map_unitGram_mul_diagonal, hprod] at hΓ
  exact (mul_eq_zero.mp hΓ).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- The constituent of scale `2 ^ i` of a dyadic Jordan splitting has type `II` in the sense of
Tau Ceti's classification exactly when its unit form is even. -/
private lemma forall_two_mul_two_pow_dvd_iff
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N) (i : ℕ) :
    (∀ v ∈ N i, 2 * 2 ^ i ∣ L.localIntegralForm 2 v v) ↔
      ∀ x : N i, (2 : ℤ_[2]) ∣ h.unitForm i x x := by
  refine ⟨fun hv x ↦ ?_, fun hx v hv ↦ ?_⟩
  · have hB : (2 : ℤ_[2]) ^ i * h.unitForm i x x = L.localIntegralForm 2 x x :=
      h.pow_mul_unitForm x x
    have hx : 2 ^ i * 2 ∣ (2 : ℤ_[2]) ^ i * h.unitForm i x x := by
      rw [mul_comm, hB]
      exact hv x x.2
    exact (mul_dvd_mul_iff_left (pow_ne_zero i two_ne_zero)).mp hx
  · have hB : (2 : ℤ_[2]) ^ i * h.unitForm i ⟨v, hv⟩ ⟨v, hv⟩ = L.localIntegralForm 2 v v :=
      h.pow_mul_unitForm ⟨v, hv⟩ ⟨v, hv⟩
    rw [← hB, mul_comm]
    exact mul_dvd_mul_left _ (hx ⟨v, hv⟩)

variable [L.IsNondegenerate] in
/-- **The type of a constituent from the Gauss sums**: below `J`, the constituent of scale `2 ^ i`
of a dyadic Jordan splitting is even exactly when `Σ_x e(2 ^ i q(x)) ≠ 0`. -/
private lemma scaledGaussSum_ne_zero_iff (hL : L.IsEven)
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N) (hJ : ∀ j, J ≤ j → N j = ⊥)
    {i : ℕ} (hiJ : i < J) :
    ((L.discriminantQuadraticModule hL).primaryComponent 2).scaledGaussSum (2 ^ i) ≠ 0 ↔
      ∀ x : N i, (2 : ℤ_[2]) ∣ h.unitForm i x x := by
  refine ⟨fun hΓ x ↦ by_contra fun hx ↦ hΓ (scaledGaussSum_eq_zero hL h hJ hiJ hx), fun hx ↦ ?_⟩
  rcases exists_scaledGaussSum_eq hL h hJ hx with ⟨r, hr, hΓ⟩
  rw [hΓ]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
    (norm_ne_zero_iff.mp ((norm_gaussPhase h i).trans_ne one_ne_zero))

/-- Tau Ceti's sign of a dyadic constituent is the dyadic sign. -/
private lemma constituentSign_eq_dyadicSign
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N) (i : ℕ) :
    h.constituentSign i = h.dyadicSign i :=
  h.constituentSign_eq (h.pow_smul_unitForm i) (finBasis ℤ_[2] (N i))

/-- Tau Ceti's oddity of a dyadic constituent is the dyadic oddity. -/
private lemma stdAddChar_constituentOddity
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N) (i : ℕ) :
    ZMod.stdAddChar (h.constituentOddity (L.isSymm_localIntegralForm 2) i) =
      ZMod.stdAddChar (h.dyadicOddity i) := by
  rcases BilinForm.exists_isDyadicCharacteristic (h.isPerfPair_unitForm i)
    (h.isSymm_unitForm (L.isSymm_localIntegralForm 2)) with ⟨w, hw⟩
  rw [h.constituentOddity_eq (L.isSymm_localIntegralForm 2) (h.pow_smul_unitForm i)
    (BilinForm.isCharacteristic_iff.mpr hw), BilinForm.IsJordanSplitting.dyadicOddity,
    BilinForm.dyadicOddity_eq (h.isPerfPair_unitForm i)
      (h.isSymm_unitForm (L.isSymm_localIntegralForm 2)) hw]

/-- **The partial signed oddities from the phases**: for `j < J`, Tau Ceti's partial signed
oddity `σ_j` satisfies `ζ₈ ^ (σ_j) Φ(j + 1) = Φ(0) (Π_i ε_i) ^ (j + 1)`. -/
private lemma stdAddChar_partialSignedOddity_mul_gaussPhase
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N) {j₀ : ℕ} (hj₀ : j₀ < J) :
    ZMod.stdAddChar (h.partialSignedOddity (L.isSymm_localIntegralForm 2) j₀) *
      gaussPhase J h (j₀ + 1) =
        gaussPhase J h 0 * (∏ j ∈ Finset.range J, (h.dyadicSign j : ℂ)) ^ (j₀ + 1) := by
  have hIic : Finset.Iic j₀ = (Finset.range J).filter (· ≤ j₀) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_range]
    omega
  rw [h.stdAddChar_partialSignedOddity, AddChar.map_sum_eq_prod, ← Finset.prod_mul_distrib, hIic,
    Finset.prod_filter, gaussPhase, gaussPhase, ← Finset.prod_mul_distrib, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hε : (h.dyadicSign j : ℂ) ^ 2 = 1 := by
    rcases h.dyadicSign_eq_one_or_eq_neg_one (j := j) with h1 | h1 <;> simp [h1]
  rw [constituentSign_eq_dyadicSign h j, stdAddChar_constituentOddity h j,
    ite_eq_left (Nat.zero_le j), Nat.sub_zero]
  by_cases hj : j ≤ j₀
  · rw [ite_eq_left hj, ite_eq_right (show ¬j₀ + 1 ≤ j by omega), mul_one, mul_right_comm,
      ← pow_add, show j + (j₀ + 1) = j₀ + 1 - j + 2 * j by omega, pow_add, pow_mul, hε, one_pow,
      mul_one]
  · rw [ite_eq_right hj, ite_eq_left (show j₀ + 1 ≤ j by omega), one_mul, mul_right_comm, ← pow_add,
      show j + (j₀ + 1) = j - (j₀ + 1) + 2 * (j₀ + 1) by omega, pow_add, pow_mul, hε, one_pow,
      mul_one]

variable [L.IsNondegenerate] in
/-- The product of the dyadic signs of a dyadic Jordan splitting is `χ₈` of the odd part of the
determinant. -/
private lemma prod_dyadicSign_eq_χ₈_determinant
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N)
    (hJ : ∀ j, J ≤ j → N j = ⊥) : ∏ j ∈ Finset.range J, h.dyadicSign j =
      ZMod.χ₈ (L.determinant / 2 ^ L.determinant.natAbs.factorization 2 : ℤ) := by
  have hv : ∑ j : Fin J, (j : ℕ) * finrank ℤ_[2] (N j) = L.determinant.natAbs.factorization 2 := by
    refine ((L.factorization_natAbs_determinant 2).trans ?_).symm
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range J) fun k hk ↦
      Finset.mem_coe.mpr <| Finset.mem_range.mpr <| by_contra fun hkJ ↦ hk <| by
        rw [jordanRank_eq 2 k h, hJ k (not_lt.mp hkJ), finrank_bot, mul_zero],
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [jordanRank_eq 2 j h]
  have h2 : (2 : ℤ) ^ L.determinant.natAbs.factorization 2 ∣ L.determinant := by
    exact_mod_cast Int.natCast_dvd.mpr (Nat.ordProj_dvd _ 2)
  have hdet : (LinearMap.toMatrix₂ ((Free.chooseBasis ℤ L).baseChange ℤ_[2])
      ((Free.chooseBasis ℤ L).baseChange ℤ_[2]) (L.localIntegralForm 2)).det =
        (L.determinant : ℤ_[2]) :=
    L.det_toMatrix_localIntegralForm 2 _
  have hχ : ZMod.χ₈ (L.determinant / 2 ^ L.determinant.natAbs.factorization 2 : ℤ) =
      ZMod.χ₈ (PadicInt.toZModPow 3
        ((L.determinant / 2 ^ L.determinant.natAbs.factorization 2 : ℤ) : ℤ_[2])) := by
    rw [map_intCast (PadicInt.toZModPow 3)]
  rw [← Fin.prod_univ_eq_prod_range, hχ]
  refine h.prod_dyadicSign_eq_χ₈ hJ ((Free.chooseBasis ℤ L).baseChange ℤ_[2]) ?_
  rw [hdet, hv, Nat.cast_ofNat]
  exact_mod_cast (Int.mul_ediv_cancel' h2).symm

variable [L.IsNondegenerate] in
/-- **The torsion of the `2`-primary discriminant group from a dyadic Jordan splitting**: its
`2 ^ m`-torsion has `2 ^ Σ_j n_j min(m, j)` elements, `n_j` being the ranks of the constituents. -/
private lemma natCard_torsionBy_primaryComponent_eq
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N) (hJ : ∀ j, J ≤ j → N j = ⊥)
    (m : ℕ) : Nat.card (AddSubgroup.torsionBy (AddCommGroup.primaryComponent L.DiscriminantGroup 2)
      (2 ^ m : ℕ)) = 2 ^ ∑ j ∈ Finset.range J, finrank ℤ_[2] (N j) * min m j := by
  rw [natCard_torsionBy_primaryComponent (localIntegralForm_adaptedBasis h hJ)
    (isUnit_det_unitGram h), Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ finrank ℤ_[2] (N j) * min m j)]
  simp

/-- The ranks of the constituents of a dyadic Jordan splitting add up to the rank. -/
private lemma sum_range_finrank_eq_finrank
    (h : (L.localIntegralForm 2).IsJordanSplitting ((2 : ℕ) : ℤ_[2]) N)
    (hJ : ∀ j, J ≤ j → N j = ⊥) : ∑ j ∈ Finset.range J, finrank ℤ_[2] (N j) = finrank ℤ L := by
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ finrank ℤ_[2] (N j)),
    ← (finrank_eq_card_basis ((Free.chooseBasis ℤ L).baseChange ℤ_[2])).trans
      (finrank_eq_card_chooseBasisIndex ℤ L).symm,
    finrank_eq_card_basis (h.adaptedBasis hJ), Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- `f(i + 1) + Σ_j f_j min(i, j) + Σ_j f_j min(i + 2, j) = 2 Σ_j f_j min(i + 1, j)` for `f`
vanishing from `J` on. -/
private lemma add_sum_mul_min_add_sum_mul_min {f : ℕ → ℕ} (hf : ∀ j, J ≤ j → f j = 0) (i : ℕ) :
    f (i + 1) + ∑ j ∈ Finset.range J, f j * min i j + ∑ j ∈ Finset.range J, f j * min (i + 2) j =
      2 * ∑ j ∈ Finset.range J, f j * min (i + 1) j := by
  have key (j : ℕ) : f j * min i j + f j * min (i + 2) j + (if j = i + 1 then f j else 0) =
      2 * (f j * min (i + 1) j) := by
    split_ifs with hj
    · subst hj
      rw [show min i (i + 1) = i by omega, show min (i + 2) (i + 1) = i + 1 by omega, min_self]
      ring1
    · rw [add_zero, ← mul_add, show min i j + min (i + 2) j = 2 * min (i + 1) j by omega]
      ring1
  have hsum : ∑ j ∈ Finset.range J, (f j * min i j + f j * min (i + 2) j +
      (if j = i + 1 then f j else 0)) = ∑ j ∈ Finset.range J, 2 * (f j * min (i + 1) j) :=
    Finset.sum_congr rfl fun j _ ↦ key j
  have hite : (if i + 1 ∈ Finset.range J then f (i + 1) else 0) = f (i + 1) := by
    split_ifs with hi
    · rfl
    · rw [hf (i + 1) (by simpa using hi)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', hite,
    ← Finset.mul_sum] at hsum
  omega

/-- **The ranks from the torsion counts**: functions `ℕ → ℕ` vanishing from `J` on, with the same
sums `Σ_j f_j min(m, j)` for every `m`, agree from `1` on. -/
private lemma eq_of_forall_sum_mul_min_eq {f g : ℕ → ℕ} (hf : ∀ j, J ≤ j → f j = 0)
    (hg : ∀ j, J ≤ j → g j = 0)
    (hfg : ∀ m, ∑ j ∈ Finset.range J, f j * min m j = ∑ j ∈ Finset.range J, g j * min m j) (i : ℕ) :
    f (i + 1) = g (i + 1) := by
  have hf' : f (i + 1) + ∑ j ∈ Finset.range J, g j * min i j +
      ∑ j ∈ Finset.range J, g j * min (i + 2) j =
        2 * ∑ j ∈ Finset.range J, g j * min (i + 1) j := by
    rw [← hfg i, ← hfg (i + 2), ← hfg (i + 1)]
    exact add_sum_mul_min_add_sum_mul_min hf i
  exact Nat.add_right_cancel (Nat.add_right_cancel
    (hf'.trans (add_sum_mul_min_add_sum_mul_min hg i).symm))

/-- Positive multiples of complex numbers of absolute value `1` agree only if the numbers do. -/
private lemma eq_of_ofReal_mul_eq_ofReal_mul {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {z z' : ℂ}
    (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1) (h : (r : ℂ) * z = r' * z') : z = z' := by
  have hn : ‖(r : ℂ) * z‖ = ‖(r' : ℂ) * z'‖ := congrArg (fun x : ℂ ↦ ‖x‖) h
  rw [norm_mul, norm_mul, hz, hz', mul_one, mul_one, Complex.norm_of_nonneg hr.le,
    Complex.norm_of_nonneg hr'.le] at hn
  subst hn
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h

variable [L.IsNondegenerate] [M.IsNondegenerate] in
/-- **Nikulin's theorem for even lattices** (LMFDB `lattice.discriminant_group`; Nikulin,
Corollary 1.9.4): two nondegenerate even lattices with the same signature and isometric
discriminant quadratic forms lie in the same genus. -/
lemma sameGenus_of_isometry_discriminantQuadraticModule (hL : L.IsEven) (hM : M.IsEven)
    (hsig : L.signature = M.signature)
    (f : FiniteQuadraticModule.Isometry (L.discriminantQuadraticModule hL)
      (M.discriminantQuadraticModule hM)) : L.SameGenus M := by
  have hcard : Nat.card L.DiscriminantGroup = Nat.card M.DiscriminantGroup :=
    Nat.card_congr f.toLinearEquiv.toEquiv
  have hneg : L.sigNeg = M.sigNeg := congrArg (fun s ↦ s.2.2) hsig
  have hdet : L.determinant = M.determinant := by
    rw [L.determinant_eq_neg_one_pow_sigNeg_mul_discriminant,
      M.determinant_eq_neg_one_pow_sigNeg_mul_discriminant, hneg, ← natCard_discriminantGroup L,
      ← natCard_discriminantGroup M, hcard]
  have e : AddCommGroup.primaryComponent L.DiscriminantGroup 2 ≃+
      AddCommGroup.primaryComponent M.DiscriminantGroup 2 :=
    (f.restrictPrimaryComponent 2).toLinearEquiv.toAddEquiv
  have hΓ (m : ℕ) : ((L.discriminantQuadraticModule hL).primaryComponent 2).scaledGaussSum (2 ^ m) =
      ((M.discriminantQuadraticModule hM).primaryComponent 2).scaledGaussSum (2 ^ m) :=
    (f.restrictPrimaryComponent 2).scaledGaussSum_eq (2 ^ m)
  refine sameGenus_iff_nonempty_isometry_and_localIntegralForm_two_equivalent.mpr
    ⟨hsig, ⟨f.toFiniteBilinearModule⟩, ?_⟩
  rcases L.exists_isJordanSplitting_localIntegralForm 2 L.form_nondegenerate with ⟨N, hN⟩
  rcases M.exists_isJordanSplitting_localIntegralForm 2 M.form_nondegenerate with ⟨N', hN'⟩
  rcases hN.exists_forall_eq_bot with ⟨J, hJ⟩
  rcases hN'.exists_forall_eq_bot with ⟨J', hJ'⟩
  have hK (k : ℕ) : ∀ j, J + J' + k ≤ j → N j = ⊥ := fun j hj ↦ hJ j (by omega)
  have hK' (k : ℕ) : ∀ j, J + J' + k ≤ j → N' j = ⊥ := fun j hj ↦ hJ' j (by omega)
  have htype (i : ℕ) : (∀ x : N i, (2 : ℤ_[2]) ∣ hN.unitForm i x x) ↔
      ∀ x : N' i, (2 : ℤ_[2]) ∣ hN'.unitForm i x x := by
    rw [← scaledGaussSum_ne_zero_iff hL hN (hK (i + 1)) (by omega),
      ← scaledGaussSum_ne_zero_iff hM hN' (hK' (i + 1)) (by omega), hΓ]
  have hS (m : ℕ) : ∑ j ∈ Finset.range (J + J' + 1), finrank ℤ_[2] (N j) * min m j =
      ∑ j ∈ Finset.range (J + J' + 1), finrank ℤ_[2] (N' j) * min m j :=
    Nat.pow_right_injective le_rfl ((natCard_torsionBy_primaryComponent_eq hN (hK 1) m).symm.trans
      ((Nat.card_congr (e.torsionByCongr (2 ^ m : ℕ)).toEquiv).trans
        (natCard_torsionBy_primaryComponent_eq hN' (hK' 1) m)))
  have hn (i : ℕ) : finrank ℤ_[2] (N (i + 1)) = finrank ℤ_[2] (N' (i + 1)) :=
    eq_of_forall_sum_mul_min_eq (fun j hj ↦ by rw [hK 1 j hj, finrank_bot])
      (fun j hj ↦ by rw [hK' 1 j hj, finrank_bot]) hS i
  refine (localIntegralForm_two_equivalent_iff_stdAddChar_partialSignedOddity_eq L M hN hN').mpr
    ⟨fun i ↦ ?_, fun i ↦ (forall_two_mul_two_pow_dvd_iff hN i).trans
      ((htype i).trans (forall_two_mul_two_pow_dvd_iff hN' i).symm), fun j hj ↦ ?_⟩
  · rcases i with _ | i
    · have h0 : ∑ j ∈ Finset.range (J + J' + 1), finrank ℤ_[2] (N j) =
          ∑ j ∈ Finset.range (J + J' + 1), finrank ℤ_[2] (N' j) :=
        (sum_range_finrank_eq_finrank hN (hK 1)).trans ((L.finrank_eq_of_signature_eq hsig).trans
          (sum_range_finrank_eq_finrank hN' (hK' 1)).symm)
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_congr rfl fun i _ ↦ hn i]
        at h0
      exact Nat.add_left_cancel h0
    · exact hn i
  · have hII : ∀ x : N (j + 1), (2 : ℤ_[2]) ∣ hN.unitForm (j + 1) x x :=
      (forall_two_mul_two_pow_dvd_iff hN (j + 1)).mp hj
    have h0 : ∀ x : N 0, (2 : ℤ_[2]) ∣ hN.unitForm 0 x x :=
      (forall_two_mul_two_pow_dvd_iff hN 0).mp fun v _ ↦ by
        simpa using hL.two_dvd_localIntegralForm_apply_self v
    rcases exists_scaledGaussSum_eq hL hN (hK (j + 2)) hII with ⟨r₁, hr₁, hΓ₁⟩
    rcases exists_scaledGaussSum_eq hM hN' (hK' (j + 2)) ((htype (j + 1)).mp hII) with
      ⟨r₂, hr₂, hΓ₂⟩
    rcases exists_scaledGaussSum_eq hL hN (hK (j + 2)) h0 with ⟨r₃, hr₃, hΓ₃⟩
    rcases exists_scaledGaussSum_eq hM hN' (hK' (j + 2)) ((htype 0).mp h0) with ⟨r₄, hr₄, hΓ₄⟩
    have hΦ₁ :
        gaussPhase (J + J' + (j + 2)) hN (j + 1) = gaussPhase (J + J' + (j + 2)) hN' (j + 1) :=
      eq_of_ofReal_mul_eq_ofReal_mul hr₁ hr₂ (norm_gaussPhase hN _) (norm_gaussPhase hN' _)
        (hΓ₁.symm.trans ((hΓ (j + 1)).trans hΓ₂))
    have hΦ₀ : gaussPhase (J + J' + (j + 2)) hN 0 = gaussPhase (J + J' + (j + 2)) hN' 0 :=
      eq_of_ofReal_mul_eq_ofReal_mul hr₃ hr₄ (norm_gaussPhase hN _) (norm_gaussPhase hN' _)
        (hΓ₃.symm.trans ((hΓ 0).trans hΓ₄))
    have hP : ∏ i ∈ Finset.range (J + J' + (j + 2)), (hN.dyadicSign i : ℂ) =
        ∏ i ∈ Finset.range (J + J' + (j + 2)), (hN'.dyadicSign i : ℂ) := by
      rw [← Int.cast_prod, ← Int.cast_prod, prod_dyadicSign_eq_χ₈_determinant hN (hK (j + 2)),
        prod_dyadicSign_eq_χ₈_determinant hN' (hK' (j + 2)), hdet]
    refine mul_right_cancel₀ (norm_ne_zero_iff.mp
      ((norm_gaussPhase (J := J + J' + (j + 2)) hN (j + 1)).trans_ne one_ne_zero)) ?_
    rw [stdAddChar_partialSignedOddity_mul_gaussPhase (J := J + J' + (j + 2)) hN (by omega), hΦ₁,
      stdAddChar_partialSignedOddity_mul_gaussPhase (J := J + J' + (j + 2)) hN' (by omega), hΦ₀,
      hP]

variable [L.IsNondegenerate] [M.IsNondegenerate] in
/-- **Nikulin's theorem for even lattices**, as an equivalence (LMFDB `lattice.discriminant_group`;
Nikulin, Corollary 1.9.4): two nondegenerate even lattices lie in the same genus exactly when they
have the same signature and isometric discriminant quadratic forms. -/
lemma sameGenus_iff_nonempty_isometry_discriminantQuadraticModule (hL : L.IsEven) (hM : M.IsEven) :
    L.SameGenus M ↔ L.signature = M.signature ∧ Nonempty (FiniteQuadraticModule.Isometry
      (L.discriminantQuadraticModule hL) (M.discriminantQuadraticModule hM)) :=
  ⟨fun h ↦ ⟨h.signature_eq, h.nonempty_isometry_discriminantQuadraticModule hL⟩,
    fun ⟨hsig, ⟨f⟩⟩ ↦ sameGenus_of_isometry_discriminantQuadraticModule hL hM hsig f⟩

variable [L.IsNondegenerate] [M.IsNondegenerate] in
/-- **Nikulin's theorem for even lattices** with the torsion quadratic forms
`Q_L : L^∨ / L → ℚ / 2ℤ`, `u + L ↦ B(u, u) + 2ℤ` (LMFDB `lattice.discriminant_group`; Nikulin,
Corollary 1.9.4): two nondegenerate even lattices lie in the same genus exactly when they have the
same signature and an isomorphism of their discriminant groups carries one torsion quadratic form
to the other. -/
lemma sameGenus_iff_exists_torsionQuadraticForm_apply_eq (hL : L.IsEven) (hM : M.IsEven) :
    L.SameGenus M ↔ L.signature = M.signature ∧ ∃ e : L.DiscriminantGroup ≃+ M.DiscriminantGroup,
      ∀ x, M.torsionQuadraticForm hM (e x) = L.torsionQuadraticForm hL x := by
  rw [sameGenus_iff_nonempty_isometry_discriminantQuadraticModule hL hM]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨f⟩
    refine ⟨f.toLinearEquiv.toAddEquiv, fun x ↦ ?_⟩
    rw [torsionQuadraticForm, torsionQuadraticForm, LinearMap.compQuadraticMap_apply,
      LinearMap.compQuadraticMap_apply]
    exact congrArg _ (f.map_app x)
  · rintro ⟨e, he⟩
    have hq (x : L.DiscriminantGroup) :
        M.discriminantQuadraticMap hM (e x) = L.discriminantQuadraticMap hL x := by
      have hx : M.torsionQuadraticForm hM (e x) = L.torsionQuadraticForm hL x := he x
      rw [torsionQuadraticForm, torsionQuadraticForm, LinearMap.compQuadraticMap_apply,
        LinearMap.compQuadraticMap_apply, LinearEquiv.coe_toLinearMap,
        AddEquiv.coe_toIntLinearEquiv] at hx
      exact (AddCircle.equivAddCircle 1 2 one_ne_zero two_ne_zero).injective hx
    exact ⟨{ e.toIntLinearEquiv with map_app' := hq }⟩

end TauCeti.IntegralLattice
