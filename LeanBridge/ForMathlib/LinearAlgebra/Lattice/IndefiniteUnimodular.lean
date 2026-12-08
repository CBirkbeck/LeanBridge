import LeanBridge.ForMathlib.LinearAlgebra.Lattice.SignatureEigenvalues
import LeanBridge.ForMathlib.NumberTheory.QuadraticForm.HasseMinkowski
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.IntegralLattice.Examples
import TauCeti.LinearAlgebra.IntegralLattice.Milgram
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.UnitNorm
import TauCeti.LinearAlgebra.IntegralLattice.Scaling
import TauCeti.LinearAlgebra.IntegralLattice.Unit
import TauCeti.LinearAlgebra.QuadraticForm.BaseChange
import TauCeti.NumberTheory.IntegralLattice.EvenUnimodular.Genus

/-!
# Indefinite unimodular lattices

An indefinite unimodular integral lattice `L` is isotropic: some nonzero vector of `L` has norm
zero (LMFDB `lattice.hyperbolic_plane`). In rank at least five this is Meyer's theorem. In rank at
most four the lattice lies in the genus of an isotropic lattice, `I_{p,q} = ⟨1⟩^p ⊕ ⟨-1⟩^q` if it
is odd and `U` or `U ⊕ U` if it is even, so it is isotropic at every prime; it is isotropic at the
real place because it is indefinite, and the Hasse–Minkowski theorem applies. Dividing an
isotropic vector by the gcd of its pairings gives, by unimodularity, a primitive isotropic vector
`x` and a vector `y` with `x · y = 1`.

The plane spanned by `x` and `y` is unimodular, so it splits off orthogonally. It is the
hyperbolic plane `U` if `y · y` is even, and `⟨1⟩ ⊕ ⟨-1⟩` if `y · y` is odd; in an odd lattice
`y` can always be chosen with `y · y` odd. Splitting off unit vectors one at a time then gives the
classification of indefinite odd unimodular lattices: such a lattice of signature `(p, q)` is
isometric to `I_{p,q}`.

## Main definitions

* `LeanBridge.signedUnitLattice`: the lattice `I_{p,q} = ⟨1⟩^p ⊕ ⟨-1⟩^q`.

## Main results

* `TauCeti.IntegralLattice.SameGenus.isLocallyIsotropic_norm`: a nondegenerate indefinite lattice
  in the genus of an isotropic lattice is isotropic at every place of `ℚ`.
* `TauCeti.IntegralLattice.IsUnimodular.not_anisotropic_norm`: an indefinite unimodular lattice
  is isotropic.
* `TauCeti.IntegralLattice.IsUnimodular.exists_integralForm_eq_one_of_isIndefinite`: it has
  vectors `x` and `y` with `x · x = 0` and `x · y = 1`.
* `TauCeti.IntegralLattice.IsUnimodular.nonempty_isometry_signedUnitLattice`: an odd indefinite
  unimodular lattice of signature `(p, q)` is isometric to `I_{p,q}`.

## Implementation notes

The results stated with dot notation on Tau Ceti's predicates `IsUnimodular` and `SameGenus` are in
Tau Ceti's namespace `TauCeti.IntegralLattice`; every other declaration is in `LeanBridge`.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter V, §2.
* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapter II, §4.
-/

open IsDedekindDomain LinearMap Module NumberField QuadraticForm QuadraticMap Rat Submodule TauCeti
  IntegralLattice

open scoped TensorProduct

universe u

variable {V : Type u} {W X : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup X] [Module ℚ X] {L : IntegralLattice V} {M : IntegralLattice W}
  {P : IntegralLattice X} (p q : ℕ)

namespace LeanBridge

/-! ### The lattices `I_{p,q}` -/

/-- The odd unimodular lattice `I_{p,q} = ⟨1⟩^p ⊕ ⟨-1⟩^q`: the orthogonal sum of the unit lattice
`ℤ^p` and the negative of the unit lattice `ℤ^q`. -/
noncomputable def signedUnitLattice : IntegralLattice ((Fin p → ℚ) × (Fin q → ℚ)) :=
  (unitLattice (Fin p)).orthogonalSum (-unitLattice (Fin q))

@[simp]
lemma signature_signedUnitLattice : (signedUnitLattice p q).signature = (p, 0, q) := by
  have hp : (unitLattice (Fin p)).signature = (Fintype.card (Fin p), 0, 0) :=
    unitLattice_signature (Fin p)
  have hq : (unitLattice (Fin q)).signature = (Fintype.card (Fin q), 0, 0) :=
    unitLattice_signature (Fin q)
  simp only [Prod.ext_iff, Fintype.card_fin] at hp hq
  rw [signedUnitLattice, signature_orthogonalSum, IntegralLattice.sigPos_neg, sigNull_neg,
    IntegralLattice.sigNeg_neg, hp.1, hp.2.1, hp.2.2, hq.1, hq.2.1, hq.2.2]
  simp only [add_zero, zero_add]

lemma isUnimodular_signedUnitLattice : (signedUnitLattice p q).IsUnimodular := by
  rw [isUnimodular_iff_discriminant_eq_one, signedUnitLattice, discriminant_orthogonalSum,
    discriminant_neg, unitLattice_discriminant, unitLattice_discriminant, mul_one]

lemma isEven_signedUnitLattice_iff : (signedUnitLattice p q).IsEven ↔ p = 0 ∧ q = 0 := by
  simp [signedUnitLattice]

variable {p q} in
lemma not_anisotropic_norm_signedUnitLattice (hp : p ≠ 0) (hq : q ≠ 0) :
    ¬(signedUnitLattice p q).norm.Anisotropic := by
  rw [not_anisotropic_iff_exists]
  refine ⟨(Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨0, by omega⟩ 1), fun h ↦ ?_, ?_⟩
  · simpa using congrFun (congrArg Prod.fst h) ⟨0, by omega⟩
  · simp [signedUnitLattice, norm_apply, Pi.single_apply]

variable {p q} in
lemma nonempty_isometry_signedUnitLattice_of_eq {p' q' : ℕ} (hp : p = p') (hq : q = q') :
    Nonempty (Isometry (signedUnitLattice p q) (signedUnitLattice p' q')) := by
  subst hp hq
  exact ⟨Isometry.refl _⟩

lemma isUnimodular_hyperbolicPlane : hyperbolicPlane.IsUnimodular := by
  rw [isUnimodular_iff_discriminant_eq_one, hyperbolicPlane_discriminant]

lemma not_anisotropic_norm_hyperbolicPlane : ¬hyperbolicPlane.norm.Anisotropic := by
  rw [not_anisotropic_iff_exists]
  exact ⟨Pi.single 0 1, fun h ↦ by simpa using congrFun h 0, by simp⟩

end LeanBridge

namespace TauCeti.IntegralLattice

/-! ### Isotropy of indefinite unimodular lattices -/

open HeightOneSpectrum in
/-- **Local isotropy from the genus.** A nondegenerate indefinite lattice in the genus of an
isotropic lattice is isotropic at every finite and at the real place of `ℚ`: at a prime `p` the
genus identifies `ℚ_p ⊗ L` with `ℚ_p ⊗ M`, and `ℚ_p` is the completion of `ℚ` at `p`. -/
lemma SameGenus.isLocallyIsotropic_norm [L.IsNondegenerate] (h : L.SameGenus M)
    (hM : ¬M.norm.Anisotropic) (hL : L.IsIndefinite) : L.norm.IsLocallyIsotropic := by
  have : FiniteDimensional ℚ V := L.finiteDimensional
  refine (isLocallyIsotropic_iff _).mpr ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · let _ : Algebra ℚ (v.adicCompletion ℚ) := instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
    let p : Nat.Primes := primesEquiv v
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
    have : FaithfulSMul ℚ ℚ_[p] :=
      (faithfulSMul_iff_algebraMap_injective ℚ ℚ_[p]).mpr (algebraMap ℚ ℚ_[p]).injective
    rcases h.completedRationalForm_equivalent p with ⟨e⟩
    have hMp : ¬(M.norm.baseChange ℚ_[p]).Anisotropic := not_anisotropic_baseChange hM
    rw [M.norm_baseChange p, not_anisotropic_iff_exists] at hMp
    rcases hMp with ⟨y, hy, hyy⟩
    let f : ℚ_[p] ≃ₐ[ℚ] v.adicCompletion ℚ :=
      AlgEquiv.ofCommutes (adicCompletion.padicEquiv v).toRingEquiv.symm fun r ↦ by simp
    have hnorm : L.norm.baseChange (v.adicCompletion ℚ) =
        (L.form.baseChange (v.adicCompletion ℚ)).toQuadraticMap := by
      ext m
      simp [norm_apply]
    rw [atFinitePlace_def, hnorm, not_anisotropic_iff_exists]
    refine ⟨f.toLinearEquiv.rTensor V (e.symm y), fun h0 ↦ hy ?_, ?_⟩
    · simpa using congrArg e ((f.toLinearEquiv.rTensor V).map_eq_zero_iff.mp h0)
    · have hx : f.toLinearEquiv.rTensor V (e.symm y) =
          (f : ℚ_[p] →ₐ[ℚ] _).toLinearMap.rTensor V (e.symm y) :=
        rfl
      rw [BilinMap.toQuadraticMap_apply, hx, BilinForm.baseChange_rTensor_rTensor,
        ← completedRationalForm_def, e.symm.map_app, ← BilinMap.toQuadraticMap_apply, hyy,
        map_zero]
  · rw [anisotropic_atRealPlace_iff_realNegativeIndex_eq_zero_or_realPositiveIndex_eq_zero
      L.nondegenerate_norm, ← realSignature_snd, ← realSignature_fst,
      realSignature_eq_sigPos_sigNeg]
    exact fun h ↦ h.elim hL.2.ne' hL.1.ne'

open LeanBridge in
/-- **Indefinite unimodular lattices are isotropic.** The rational form of an indefinite
unimodular lattice represents zero nontrivially: in rank at least five by Meyer's theorem, and
otherwise because the lattice lies in the genus of `I_{p,q}`, `U` or `U ⊕ U`, so that the
Hasse–Minkowski theorem applies. -/
lemma IsUnimodular.not_anisotropic_norm (hLu : L.IsUnimodular) (hL : L.IsIndefinite) :
    ¬L.norm.Anisotropic := by
  have : L.IsNondegenerate := ⟨hLu.nondegenerate⟩
  have : FiniteDimensional ℚ V := L.finiteDimensional
  have hsum : L.sigPos + L.sigNeg = finrank ℚ V := L.sigPos_add_sigNeg
  have hsig : L.signature = (L.sigPos, 0, L.sigNeg) := by rw [signature, L.sigNull_eq_zero]
  have hp : 0 < L.sigPos := hL.1
  have hq : 0 < L.sigNeg := hL.2
  rcases le_or_gt 5 (finrank ℚ V) with h5 | h5
  · exact not_anisotropic_of_sigPos_pos_of_sigNeg_pos L.norm h5 hp hq
  refine (not_anisotropic_iff_isLocallyIsotropic L.norm).mpr ?_
  by_cases hLe : L.IsEven
  · have h8 : (8 : ℤ) ∣ L.sigPos - L.sigNeg := L.eight_dvd_sigPos_sub_sigNeg_of_isUnimodular hLe hLu
    rcases (by omega : L.sigPos = 1 ∧ L.sigNeg = 1 ∨ L.sigPos = 2 ∧ L.sigNeg = 2) with
      ⟨h1, h1'⟩ | ⟨h2, h2'⟩
    · refine (sameGenus_of_isEven_of_isUnimodular hLe isEven_hyperbolicPlane hLu
        isUnimodular_hyperbolicPlane ?_).isLocallyIsotropic_norm
        not_anisotropic_norm_hyperbolicPlane hL
      rw [hsig, h1, h1', hyperbolicPlane_signature]
    · refine (sameGenus_of_isEven_of_isUnimodular hLe
        ((isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlane, isEven_hyperbolicPlane⟩) hLu
        ?_ ?_).isLocallyIsotropic_norm ?_ hL
      · rw [isUnimodular_iff_discriminant_eq_one, discriminant_orthogonalSum,
          hyperbolicPlane_discriminant]
      · have hU : hyperbolicPlane.signature = (1, 0, 1) := hyperbolicPlane_signature
        simp only [Prod.ext_iff] at hU
        rw [hsig, h2, h2', signature_orthogonalSum, hU.1, hU.2.1, hU.2.2]
      · rw [not_anisotropic_iff_exists]
        exact ⟨(Pi.single 0 1, 0), fun h ↦ by simpa using congrFun (congrArg Prod.fst h) 0,
          by simp [norm_apply]⟩
  · refine ((sameGenus_iff_of_isUnimodular hLu (isUnimodular_signedUnitLattice _ _)).mpr
      ⟨by rw [hsig, signature_signedUnitLattice], iff_of_false hLe ?_⟩).isLocallyIsotropic_norm
      (not_anisotropic_norm_signedUnitLattice hp.ne' hq.ne') hL
    rw [isEven_signedUnitLattice_iff]
    omega

/-- **A hyperbolic pair in an indefinite unimodular lattice.** An indefinite unimodular lattice
has vectors `x` and `y` with `x · x = 0` and `x · y = 1`: an isotropic vector divided by the gcd of
its pairings lies in the lattice, by unimodularity. -/
lemma IsUnimodular.exists_integralForm_eq_one_of_isIndefinite (hLu : L.IsUnimodular)
    (hL : L.IsIndefinite) : ∃ x y : L, L.integralForm x x = 0 ∧ L.integralForm x y = 1 := by
  rcases (not_anisotropic_iff_exists _).mp (hLu.not_anisotropic_norm hL) with ⟨v, hv, hvv⟩
  rcases IsLattice.exists_ne_zero_smul_mem ℚ L.carrier IsFullLattice.span_eq_top v with
    ⟨s, hs, hsv⟩
  rw [norm_apply] at hvv
  let f : L →ₗ[ℤ] ℤ := L.integralForm ⟨s • v, hsv⟩
  have hf : range f ≠ ⊥ := by
    intro h0
    have hx : (⟨s • v, hsv⟩ : L) = 0 :=
      (L.nondegenerate_integralForm_iff.mpr hLu.nondegenerate).1 ⟨s • v, hsv⟩ fun z ↦
        (LinearMap.congr_fun (range_eq_bot.mp h0) z).trans (LinearMap.zero_apply z)
    have h1 : (s : ℚ) • v = 0 := by
      rw [Int.cast_smul_eq_zsmul]
      simpa using congrArg Subtype.val hx
    exact hv ((smul_eq_zero.mp h1).resolve_left (Int.cast_ne_zero.mpr hs))
  let d : ℤ := IsPrincipal.generator (range f)
  have hd : (d : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr ((IsPrincipal.eq_bot_iff_generator_eq_zero _).not.mp hf)
  rcases IsPrincipal.generator_mem (range f) with ⟨z₀, hz₀⟩
  have hmem : (d : ℚ)⁻¹ • s • v ∈ L.carrier := by
    rw [(isUnimodular_def L).mp hLu, BilinForm.mem_dualSubmodule]
    intro z hz
    rcases (IsPrincipal.mem_iff_eq_smul_generator _).mp (mem_range_self f ⟨z, hz⟩) with ⟨c, hc⟩
    have hcz : L.form (s • v) z = c * d := by
      rw [← L.integralForm_cast ⟨s • v, hsv⟩ ⟨z, hz⟩]
      exact_mod_cast hc
    refine mem_one.mpr ⟨c, ?_⟩
    rw [map_smul, LinearMap.smul_apply, hcz, smul_eq_mul, algebraMap_int_eq, eq_intCast]
    field_simp
  refine ⟨⟨_, hmem⟩, z₀, Int.cast_injective (α := ℚ) ?_, Int.cast_injective (α := ℚ) ?_⟩
  · rw [integralForm_cast]
    simp [hvv]
  · have hz : L.form (s • v) z₀ = d := by
      rw [← L.integralForm_cast ⟨s • v, hsv⟩ z₀]
      exact_mod_cast hz₀
    rw [integralForm_cast, Int.cast_one, map_smul, LinearMap.smul_apply, hz, smul_eq_mul,
      inv_mul_cancel₀ hd]

end TauCeti.IntegralLattice

namespace LeanBridge

/-! ### Indefinite odd unimodular lattices -/

private lemma nonempty_isometry_smul_unitLattice_orthogonalSum {ι κ ι' : Type*} [Fintype ι]
    [Fintype κ] [Fintype ι'] (n : ℤ) (σ : ι ⊕ κ ≃ ι') : Nonempty
      (Isometry ((n • unitLattice ι).orthogonalSum (n • unitLattice κ)) (n • unitLattice ι')) := by
  classical
  refine ⟨Isometry.ofGramMatrixEq (orthogonalSumBasis _ _ (unitLatticeBasis ι)
    (unitLatticeBasis κ)) ((unitLatticeBasis ι').reindex σ.symm) ?_⟩
  rw [gramMatrix_orthogonalSum, gramMatrix_smul, gramMatrix_smul, gramMatrix_smul,
    gramMatrix_reindex, gramMatrix_unitLatticeBasis, gramMatrix_unitLatticeBasis,
    gramMatrix_unitLatticeBasis]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply, Matrix.intCast_apply]

private lemma nonempty_isometry_orthogonalSum_signedUnitLattice_succ_left (hP : finrank ℤ P = 1)
    (hdet : P.determinant = 1) : Nonempty (Isometry (P.orthogonalSum (signedUnitLattice p q))
      (signedUnitLattice (p + 1) q)) := by
  rcases nonempty_isometry_of_finrank_le_one (M := unitLattice (Fin 1)) (by simp [hP]) hP.le
    (by rw [hdet, unitLattice_determinant]) with ⟨e₁⟩
  rcases nonempty_isometry_smul_unitLattice_orthogonalSum 1
    (finSumFinEquiv.trans (finCongr (add_comm 1 p))) with ⟨e₂⟩
  simp only [one_smul] at e₂
  exact ⟨((e₁.orthogonalSum (Isometry.refl _)).trans (Isometry.orthogonalSumAssoc
    (unitLattice (Fin 1)) (unitLattice (Fin p)) (-unitLattice (Fin q))).symm).trans
    (e₂.orthogonalSum (Isometry.refl _))⟩

private lemma nonempty_isometry_orthogonalSum_signedUnitLattice_succ_right (hP : finrank ℤ P = 1)
    (hdet : P.determinant = -1) : Nonempty (Isometry (P.orthogonalSum (signedUnitLattice p q))
      (signedUnitLattice p (q + 1))) := by
  rcases nonempty_isometry_of_finrank_le_one (M := -unitLattice (Fin 1)) (by simp [hP]) hP.le
    (by simp [hdet]) with ⟨e₁⟩
  rcases nonempty_isometry_smul_unitLattice_orthogonalSum (-1) (finSumFinEquiv (m := q)) with
    ⟨e₂⟩
  simp only [← IntegralLattice.neg_def] at e₂
  exact ⟨(((Isometry.orthogonalSumComm _ _).trans (Isometry.orthogonalSumAssoc _ _ _)).trans
    ((Isometry.refl _).orthogonalSum ((Isometry.refl _).orthogonalSum e₁))).trans
    ((Isometry.refl _).orthogonalSum e₂)⟩

lemma isUnimodular_of_isometry_orthogonalSum (hP : P.IsUnimodular)
    (e : Isometry (P.orthogonalSum M) L) (hL : L.IsUnimodular) : M.IsUnimodular := by
  rw [← e.isUnimodular_iff, isUnimodular_iff_discriminant_eq_one, discriminant_orthogonalSum,
    (isUnimodular_iff_discriminant_eq_one P).mp hP, one_mul] at hL
  exact (isUnimodular_iff_discriminant_eq_one M).mpr hL

private lemma exists_integralForm_eq_one_of_not_isEven (hLe : ¬L.IsEven) {x y : L}
    (hxy : L.integralForm x y = 1) :
    ∃ y₁ : L, L.integralForm x y₁ = 1 ∧ Odd (L.integralForm y₁ y₁) := by
  by_cases hy : Even (L.integralForm y y)
  · rcases (by simpa [IsEven, integralNorm_apply] using hLe :
      ∃ w : L, ¬Even (L.integralForm w w)) with ⟨w, hw⟩
    rcases hy with ⟨m, hm⟩
    rcases Int.not_even_iff_odd.mp hw with ⟨r, hr⟩
    have hs : L.integralForm w y = L.integralForm y w := L.isSymm_integralForm.eq w y
    refine ⟨(1 - L.integralForm x w) • y + w, ?_,
      (1 - L.integralForm x w) ^ 2 * m + (1 - L.integralForm x w) * L.integralForm y w + r, ?_⟩
    · simp only [map_add, map_zsmul, hxy]
      ring1
    · simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply]
      linear_combination (1 - L.integralForm x w) ^ 2 * hm + (1 - L.integralForm x w) * hs + hr
  · exact ⟨y, hxy, Int.not_even_iff_odd.mp hy⟩

private lemma exists_integralForm_eq_one_and_neg_one (hLu : L.IsUnimodular) (hLe : ¬L.IsEven)
    (hL : L.IsIndefinite) :
    ∃ u v : L, L.integralForm u u = 1 ∧ L.integralForm v v = -1 ∧ L.integralForm u v = 0 := by
  rcases hLu.exists_integralForm_eq_one_of_isIndefinite hL with ⟨x, y, hx, hxy⟩
  rcases exists_integralForm_eq_one_of_not_isEven hLe hxy with ⟨y₁, hxy₁, k, hk⟩
  have hs : L.integralForm y₁ x = 1 := (L.isSymm_integralForm.eq y₁ x).trans hxy₁
  refine ⟨y₁ - k • x, y₁ - (k + 1) • x, ?_, ?_, ?_⟩ <;>
    simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, hx, hxy₁, hs, hk] <;>
    ring1

variable (L) in
/-- Splitting off a vector `w` of norm `c = ±1`: the isometry `⟨c⟩ ⊕ w^⊥ ≅ L`. -/
private noncomputable def rankOneSplitting (w : L) {c : ℤ} (hw : L.integralForm w w = c)
    (hc : IsUnit c) : Isometry ((rankOne c).orthogonalSum (ofIntegralForm
      (L.integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ w)))
      (L.isSymm_integralForm.restrict _))) L :=
  ((Isometry.ofEq (ofGramMatrix_singleton_eq_rankOne c hw _)).symm.orthogonalSum
    (Isometry.refl _)).trans (L.unitNormSplittingIsometry w (by rwa [hw]))

variable (L) in
private lemma not_isEven_ofIntegralForm_orthogonal (w : L) {z : L} (hwz : L.integralForm w z = 0)
    (hz : ¬Even (L.integralForm z z)) : ¬(ofIntegralForm
      (L.integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ w)))
      (L.isSymm_integralForm.restrict _)).IsEven := by
  have hzT : z ∈ L.integralForm.orthogonal (ℤ ∙ w) := by
    rw [BilinForm.mem_orthogonal_iff]
    intro n hn
    rcases mem_span_singleton.mp hn with ⟨a, rfl⟩
    simp [hwz]
  intro hE
  have h : Even ((ofIntegralForm (L.integralForm.restrict (L.integralForm.orthogonal (ℤ ∙ w)))
      (L.isSymm_integralForm.restrict _)).integralNorm
        (ofIntegralForm.carrierEquiv _ _ ⟨z, hzT⟩)) :=
    hE _
  rw [integralNorm_apply, ofIntegralForm.integralForm_carrierEquiv, BilinForm.restrict_apply] at h
  exact hz h

private lemma nonempty_isometry_signedUnitLattice_aux (n : ℕ) {Y : Type u} [AddCommGroup Y]
    [Module ℚ Y] (N : IntegralLattice Y) (hn : finrank ℤ N = n) (hNu : N.IsUnimodular)
    (hN : ¬N.IsEven ∧ N.IsIndefinite ∨ finrank ℤ N = 1) :
    Nonempty (Isometry N (signedUnitLattice N.sigPos N.sigNeg)) := by
  induction n using Nat.strong_induction_on generalizing Y with
  | _ n ih =>
    have : N.IsNondegenerate := ⟨hNu.nondegenerate⟩
    have hsum : N.sigPos + N.sigNeg = finrank ℤ N := by rw [N.sigPos_add_sigNeg, finrank_carrier]
    have hdet : N.determinant = (-1) ^ N.sigNeg := by
      rw [N.determinant_eq_neg_one_pow_sigNeg_mul_discriminant,
        (isUnimodular_iff_discriminant_eq_one N).mp hNu, Nat.cast_one, mul_one]
    rcases hN with ⟨hNe, hN⟩ | h1
    swap
    · refine nonempty_isometry_of_finrank_le_one ?_ h1.le ?_
      · rw [signedUnitLattice, finrank_orthogonalSum, finrank_neg, finrank_unitLattice,
          finrank_unitLattice, Fintype.card_fin, Fintype.card_fin, hsum]
      · simp [signedUnitLattice, hdet]
    rcases exists_integralForm_eq_one_and_neg_one hNu hNe hN with ⟨u, v, huu, hvv, huv⟩
    have hvu : N.integralForm v u = 0 := (N.isSymm_integralForm.eq v u).trans huv
    have hp : 0 < N.sigPos := hN.1
    have hq : 0 < N.sigNeg := hN.2
    by_cases hcase : 2 ≤ N.sigPos ∨ N.sigNeg = 1
    · -- Split off `u`; its complement contains `v`.
      let C : IntegralLattice (ℚ ⊗[ℤ] ↥(N.integralForm.orthogonal (ℤ ∙ u))) :=
        ofIntegralForm (N.integralForm.restrict (N.integralForm.orthogonal (ℤ ∙ u)))
          (N.isSymm_integralForm.restrict _)
      let e : Isometry ((rankOne 1).orthogonalSum C) N := rankOneSplitting N u huu isUnit_one
      have hCe : ¬C.IsEven := not_isEven_ofIntegralForm_orthogonal N u huv (by rw [hvv]; decide)
      have hCu : C.IsUnimodular :=
        isUnimodular_of_isometry_orthogonalSum ((isUnimodular_rankOne_iff 1).mpr isUnit_one) e hNu
      have hsig : ((rankOne 1).orthogonalSum C).signature = N.signature := e.signature_eq
      have hrank : finrank ℤ ((rankOne 1).orthogonalSum C) = finrank ℤ N := e.finrank_carrier_eq
      have h1 : (rankOne 1).signature = (1, 0, 0) := rankOne_signature_of_pos one_pos
      simp only [signature_orthogonalSum, Prod.ext_iff, finrank_orthogonalSum, finrank_rankOne]
        at hsig hrank h1
      have hC : ¬C.IsEven ∧ C.IsIndefinite ∨ finrank ℤ C = 1 := by
        by_cases hp2 : 2 ≤ N.sigPos
        · exact Or.inl ⟨hCe, by omega, by omega⟩
        · exact Or.inr (by omega)
      rcases ih (finrank ℤ C) (by omega) C rfl hCu hC with ⟨eC⟩
      rcases nonempty_isometry_orthogonalSum_signedUnitLattice_succ_left C.sigPos C.sigNeg
        (finrank_rankOne 1) (rankOne_determinant 1) with ⟨eA⟩
      rcases nonempty_isometry_signedUnitLattice_of_eq (p := C.sigPos + 1) (p' := N.sigPos)
        (q := C.sigNeg) (q' := N.sigNeg) (by omega) (by omega) with ⟨eS⟩
      exact ⟨((e.symm.trans ((Isometry.refl _).orthogonalSum eC)).trans eA).trans eS⟩
    · -- Split off `v`; its complement contains `u`.
      let C : IntegralLattice (ℚ ⊗[ℤ] ↥(N.integralForm.orthogonal (ℤ ∙ v))) :=
        ofIntegralForm (N.integralForm.restrict (N.integralForm.orthogonal (ℤ ∙ v)))
          (N.isSymm_integralForm.restrict _)
      let e : Isometry ((rankOne (-1)).orthogonalSum C) N := rankOneSplitting N v hvv isUnit_one.neg
      have hCe : ¬C.IsEven := not_isEven_ofIntegralForm_orthogonal N v hvu (by rw [huu]; decide)
      have hCu : C.IsUnimodular := isUnimodular_of_isometry_orthogonalSum
        ((isUnimodular_rankOne_iff (-1)).mpr isUnit_one.neg) e hNu
      have hsig : ((rankOne (-1)).orthogonalSum C).signature = N.signature := e.signature_eq
      have hrank : finrank ℤ ((rankOne (-1)).orthogonalSum C) = finrank ℤ N := e.finrank_carrier_eq
      have h1 : (rankOne (-1)).signature = (0, 0, 1) := rankOne_signature_of_neg (by norm_num)
      simp only [signature_orthogonalSum, Prod.ext_iff, finrank_orthogonalSum, finrank_rankOne]
        at hsig hrank h1
      rcases ih (finrank ℤ C) (by omega) C rfl hCu (Or.inl ⟨hCe, by omega, by omega⟩) with ⟨eC⟩
      rcases nonempty_isometry_orthogonalSum_signedUnitLattice_succ_right C.sigPos C.sigNeg
        (finrank_rankOne (-1)) (rankOne_determinant (-1)) with ⟨eA⟩
      rcases nonempty_isometry_signedUnitLattice_of_eq (p := C.sigPos) (p' := N.sigPos)
        (q := C.sigNeg + 1) (q' := N.sigNeg) (by omega) (by omega) with ⟨eS⟩
      exact ⟨((e.symm.trans ((Isometry.refl _).orthogonalSum eC)).trans eA).trans eS⟩

end LeanBridge

namespace TauCeti.IntegralLattice

open LeanBridge in
/-- **Indefinite odd unimodular lattices.** An odd indefinite unimodular lattice of signature
`(p, q)` is isometric to `I_{p,q} = ⟨1⟩^p ⊕ ⟨-1⟩^q`. -/
lemma IsUnimodular.nonempty_isometry_signedUnitLattice (hLu : L.IsUnimodular) (hLe : ¬L.IsEven)
    (hL : L.IsIndefinite) : Nonempty (Isometry L (signedUnitLattice L.sigPos L.sigNeg)) :=
  nonempty_isometry_signedUnitLattice_aux _ L rfl hLu (Or.inl ⟨hLe, hL⟩)

end TauCeti.IntegralLattice
