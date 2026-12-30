import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.FiniteDimensional
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.FourierJacobiCoefficient
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.JacobianDeterminant
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The Jacobian criterion for Siegel modular forms of degree 2

Let `f₁, f₂, f₃, f₄` be scalar-valued Siegel modular forms of degree `2` and weights `k₁, …, k₄` on
an arithmetic subgroup `Γ` of `Sp(4, ℚ)`. If their Jacobian `det(kᵢfᵢ, ∂fᵢ/∂τ, ∂fᵢ/∂z, ∂fᵢ/∂ω)` is
not identically zero, then they are algebraically independent over `ℂ`.

The relations `R(f₁, …, f₄) = 0` form an ideal that is homogeneous for the weights `kᵢ`: `Γ`
contains the images `γ` of `!![1, 0; c, 1]` for the multiples `c` of some `N ≠ 0`, and
`F(γZ) = (cτ + 1)^k F(Z)` for a form `F` of weight `k`, so the values at `Z` of the weighted
homogeneous components `R_n` of a relation are the coefficients of a polynomial with the infinitely
many roots `cτ + 1`. Let `R` be a weighted homogeneous relation of weight `n`. By Euler's identity
`∑ kᵢXᵢ ∂R/∂Xᵢ = nR` and the chain rule `∂_E R(f) = ∑ (∂R/∂Xᵢ)(f) ∂_E fᵢ`, the values at `Ω` of the
`(∂R/∂Xᵢ)(f)` form a vector in the left kernel of the Jacobian matrix at `Ω`, so the Jacobian times
each `(∂R/∂Xᵢ)(f)` vanishes. The holomorphic functions on `ℋ_g` have no zero divisors, by Osgood's
lemma and the identity theorem on the convex set of the coordinates of `ℋ_g`, so the relations
`∂R/∂Xᵢ`, weighted homogeneous of smaller total degrees, are zero by induction, and `R` is a
constant relation, hence zero.

By this criterion, Ibukiyama's generators are algebraically independent: `X`, `Y`, `Z`, `K` on
`Γ₀(2)`, whose Jacobian is `χ₁₉`; `α₁`, `β₃`, `γ₄`, `δ₃` on `Γ₀(3)`, whose Jacobian is a nonzero
multiple of `χ₁₄`; and `X`, `X(2Ω)`, `f₂(2Ω)`, `K(2Ω)` on `Γ₀(4)` and `f₁(2Ω)`, `X`, `X(2Ω)`,
`f₃(2Ω)` on `Γ₀^{ψ₄}(4) = ker ψ₄`, whose Jacobians are nonzero by their coefficients of `z` along
the diagonal (LMFDB `mf.siegel.family.gamma0_2`, `mf.siegel.family.gamma0_3`,
`mf.siegel.family.gamma0_4`, `mf.siegel.family.gamma0_4_psi_4`).

## Main results

* `SiegelUpperHalfSpace.aeval_weightedHomogeneousComponent_eq_zero`: the weighted homogeneous
  components of a relation between modular forms on an arithmetic group are relations.
* `SiegelUpperHalfSpace.IsHolomorphic.eq_zero_or_eq_zero_of_mul_eq_zero`: the holomorphic functions
  on `ℋ_g` have no zero divisors.
* `SiegelUpperHalfSpace.directionalDeriv_aeval`: the chain rule for polynomials in holomorphic
  functions.
* `SiegelUpperHalfSpace.algebraicIndependent_of_jacobianDet_ne_zero`: the Jacobian criterion.
* `SymplecticGroup.IsArithmetic.iSupIndep_scalarModularForms`: on an arithmetic subgroup of
  `Sp(4, ℚ)`, Siegel modular forms of distinct weights are independent.

## References

* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
-/

open Complex Matrix MvPolynomial SpecialLinearGroup SymplecticGroup Topology

open scoped MatrixGroups

/-- An element of `A i` in the supremum of submodules `P j ≤ A j` lies in `P i`, if the `A j` are
independent. -/
lemma iSupIndep.mem_of_mem_iSup {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A P : ι → Submodule R M} (hA : iSupIndep A) (hP : ∀ i, P i ≤ A i) {i : ι} {x : M}
    (hx : x ∈ A i) (hx' : x ∈ ⨆ i, P i) : x ∈ P i := by
  rw [iSup_split_single P i] at hx'
  rcases Submodule.mem_sup.mp hx' with ⟨_, hy, z, hz, rfl⟩
  rwa [Submodule.disjoint_def.mp (hA i) z ((Submodule.add_mem_iff_right _ (hP i hy)).mp hx)
    (iSup₂_mono (fun i _ ↦ hP i) hz), add_zero]

variable {H : Subgroup (symplecticGroup (Fin 2) ℤ)} [H.Normal]
    {Γ : Subgroup (symplecticGroup (Fin 2) ℚ)} {l σ : Type*} {u v : SiegelUpperHalfSpace l → ℂ}
    {g : σ → SiegelUpperHalfSpace l → ℂ} (P : MvPolynomial σ ℂ) (τ : SiegelUpperHalfSpace l)
    {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {w : ℤ} {M : SL(2, ℤ)} (m : ℕ) {N n : ℕ}
    (Z : SiegelUpperHalfSpace (Fin 2)) {f : Fin 4 → SiegelUpperHalfSpace (Fin 2) → ℂ}
    {k : Fin 4 → ℕ} {R : MvPolynomial (Fin 4) ℂ}

namespace SymplecticGroup

lemma embedFirst_lowerUnipotent_mem : embedFirst (lowerUnipotent (H.index * m : ℕ)) ∈ H := by
  have h : (embedFirst (lowerUnipotent 1) ^ H.index) ^ m ∈ H := pow_mem (H.pow_index_mem _) m
  rwa [← pow_mul, ← map_pow, lowerUnipotent_pow, mul_one] at h

end SymplecticGroup

namespace SiegelUpperHalfSpace

lemma apply_smul_embedFirst_of_mem (hF : F ∈ scalarModularForms w Γ)
    (hM : map (Int.castRingHom ℚ) (embedFirst M) ∈ Γ) :
    F (map (Int.castRingHom ℝ) (embedFirst M) • Z) =
      UpperHalfPlane.denom M (toJacobiPoint Z).1 ^ w * F Z := by
  simpa [map_algebraMap_map_intCast, denom_embedFirst, denom_toJacobiPoint] using
    ((mem_scalarModularForms_iff w Γ F).mp hF).2 ⟨_, hM⟩ Z

private lemma aeval_apply : aeval g P τ = aeval (fun i ↦ g i τ) P :=
  comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) τ) _

private lemma aeval_weightedHomogeneousComponent_apply_eq_zero
    (hf : ∀ i, f i ∈ scalarModularForms (k i) Γ) (h : aeval f R = 0) (hN : N ≠ 0)
    (hγ : ∀ m : ℕ, map (Int.castRingHom ℚ) (embedFirst (lowerUnipotent (N * m : ℕ))) ∈ Γ) :
    aeval f (weightedHomogeneousComponent k n R) Z = 0 := by
  let s : Finset ℕ := R.support.image (Finsupp.weight k)
  let γ (m : ℕ) : symplecticGroup (Fin 2) ℝ :=
    map (Int.castRingHom ℝ) (embedFirst (lowerUnipotent (N * m : ℕ)))
  let p : Polynomial ℂ := ∑ j ∈ s, .monomial j (aeval f (weightedHomogeneousComponent k j R) Z)
  have hR : ∑ j ∈ s, aeval f (weightedHomogeneousComponent k j R) = aeval f R := by
    rw [← map_sum, ← finsum_eq_sum_of_support_subset _ <| Function.support_subset_iff'.mpr <|
      weightedHomogeneousComponent_eq_zero_of_notMem _ _, sum_weightedHomogeneousComponent]
  have hP (m : ℕ) : p.eval ((N * m : ℕ) * Z.val 0 0 + 1) = aeval f R (γ m • Z) := by
    have hfZ (i : Fin 4) : f i (γ m • Z) = (((N * m : ℕ) : ℂ) * Z.val 0 0 + 1) ^ k i * f i Z := by
      simpa [γ, denom_toJacobiPoint, coe_lowerUnipotent] using
        apply_smul_embedFirst_of_mem Z (hf i) (hγ m)
    rw [← hR, Finset.sum_apply]
    refine (Polynomial.eval_finsetSum _ _ _).trans <| Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_monomial, aeval_apply, aeval_apply, funext hfZ,
      (weightedHomogeneousComponent_isWeightedHomogeneous j R).aeval_pow_mul, mul_comm]
  have hp : p = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ <| Set.infinite_of_injective_forall_mem
      (fun _ _ hab ↦ mul_right_injective₀ hN <| Nat.cast_injective <| mul_right_cancel₀
        (toJacobiPoint Z).1.ne_zero <| add_right_cancel hab) fun m ↦ (hP m).trans (congrFun h _)
  by_cases hn : n ∈ s
  · simpa [p, Finsupp.single_apply, hn] using congrArg (fun q : Polynomial ℂ ↦ q.coeff n) hp
  · rw [weightedHomogeneousComponent_eq_zero_of_notMem _ _ _ hn, map_zero, Pi.zero_apply]

/-- **The weighted homogeneous components of a relation between modular forms are relations**: for
Siegel modular forms `fᵢ` of degree `2` and weights `kᵢ` on an arithmetic subgroup `Γ`, if
`R(f) = 0`, then `R_n(f) = 0` for every weighted homogeneous component `R_n` of `R`. Indeed `Γ`
contains the image `γ` of `!![1, 0; c, 1]` for the multiples `c` of some `N ≠ 0`, and
`R_n(f)(γZ) = (cτ + 1)ⁿ R_n(f)(Z)`, so the `R_n(f)(Z)` are the coefficients of a polynomial with the
infinitely many roots `cτ + 1`. -/
lemma aeval_weightedHomogeneousComponent_eq_zero (hΓ : IsArithmetic Γ)
    (hf : ∀ i, f i ∈ scalarModularForms (k i) Γ) (h : aeval f R = 0) :
    aeval f (weightedHomogeneousComponent k n R) = 0 :=
  funext fun Z ↦ aeval_weightedHomogeneousComponent_apply_eq_zero Z hf h
    hΓ.finiteIndex_normalCore_comap.index_ne_zero fun m ↦
      Subgroup.mem_comap.mp <| Subgroup.normalCore_le _ (embedFirst_lowerUnipotent_mem m)

variable [Fintype l] in
lemma IsHolomorphic.aeval (hg : ∀ i, IsHolomorphic (g i)) : IsHolomorphic (aeval g P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact isHolomorphic_iff_differentiableOn.mpr <|
      (differentiableOn_const a).congr fun _ hZ ↦ extend_of_mem _ hZ
  | add _ _ hp hq => simpa using hp.add hq
  | mul_X _ i hp => simpa using hp.mul (hg i)

lemma convex_coordSet : Convex ℝ (coordSet l) :=
  (TauCeti.convex_setOfPred_posDef (𝕜 := ℝ) (R := ℝ)).linear_preimage <|
    imLm.mapMatrix.comp (ofSymCoords.restrictScalars ℝ)

variable [Fintype l] in
/-- **The holomorphic functions on `ℋ_g` have no zero divisors**: if `uv = 0` and `u ≠ 0`, then `v`
vanishes on the open set where `u` does not, so `v = 0` by the identity theorem on the convex, hence
connected, set of the coordinates of the points of `ℋ_g`. -/
lemma IsHolomorphic.eq_zero_or_eq_zero_of_mul_eq_zero (hu : IsHolomorphic u) (hv : IsHolomorphic v)
    (h : u * v = 0) : u = 0 ∨ v = 0 := by
  refine or_iff_not_imp_left.mpr fun hu₀ ↦ ?_
  rw [isHolomorphic_iff_differentiableOn_coordSet] at hu hv
  rcases Function.ne_iff.mp hu₀ with ⟨τ, hτ⟩
  have hU : coordSet l ∈ 𝓝 τ.toCoords := isOpen_coordSet.mem_nhds τ.toCoords_mem_coordSet
  have hv₀ : extendCoords v =ᶠ[𝓝 τ.toCoords] 0 := by
    filter_upwards [hU, (hu.continuousOn.continuousAt hU).eventually_ne
      (by rwa [extendCoords_toCoords])] with _ hx hux
    rw [extendCoords_of_mem hx] at hux ⊢
    exact (mul_eq_zero.mp (congrFun h _)).resolve_left hux
  funext τ'
  simpa [extendCoords_toCoords] using (hv.analyticOnNhd_of_finiteDimensional isOpen_coordSet
    |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero convex_coordSet.isPreconnected
      τ.toCoords_mem_coordSet hv₀) τ'.toCoords_mem_coordSet

variable [Fintype l] [Fintype σ] in
/-- **The chain rule for polynomials in holomorphic functions** on `ℋ_g`: the derivative of
`P(g₁, …, gₙ)` in the direction of `E` is `∑ (∂P/∂Xᵢ)(g) ∂_E gᵢ`. -/
lemma directionalDeriv_aeval (hg : ∀ i, IsHolomorphic (g i)) (E : Matrix l l ℂ) :
    directionalDeriv E (aeval g P) τ =
      ∑ i, aeval g (pderiv i P) τ * directionalDeriv E (g i) τ := by
  have h : HasFDerivAt (fun x ↦ aeval (fun i ↦ extendCoords (g i) x) P) ((∑ j, aeval
      (fun i ↦ extendCoords (g i) τ.toCoords) (pderiv j P) • ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.pi fun i ↦ fderiv ℂ (extendCoords (g i)) τ.toCoords)) τ.toCoords :=
    (P.hasFDerivAt_eval _).comp τ.toCoords
      (hasFDerivAt_pi.mpr fun i ↦ ((hg i).differentiableAt_extendCoords τ).hasFDerivAt)
  rw [(IsHolomorphic.aeval _ hg).directionalDeriv_eq_fderiv, (h.congr_of_eventuallyEq ?_).fderiv]
  · simp [(hg _).directionalDeriv_eq_fderiv, extendCoords_toCoords, aeval_apply]
  · filter_upwards [isOpen_coordSet.mem_nhds τ.toCoords_mem_coordSet] with _ hx
    simp [extendCoords_of_mem hx, aeval_apply]

private lemma jacobianDet_mul_aeval_pderiv_eq_zero (hf : ∀ i, IsHolomorphic (f i))
    (hR : R.IsWeightedHomogeneous k n) (h : aeval f R = 0) (i : Fin 4) :
    jacobianDet f k * aeval f (pderiv i R) = 0 := by
  funext Ω
  let A : Matrix (Fin 4) (Fin 4) ℂ := of fun j ↦ ![k j * f j Ω,
    directionalDeriv !![1, 0; 0, 0] (f j) Ω, directionalDeriv !![0, 1; 1, 0] (f j) Ω,
    directionalDeriv !![0, 0; 0, 1] (f j) Ω]
  have hE (E : Matrix (Fin 2) (Fin 2) ℂ) :
      ∑ j, aeval f (pderiv j R) Ω * directionalDeriv E (f j) Ω = 0 := by
    rw [← directionalDeriv_aeval R Ω hf, h]
    simp [directionalDeriv, extend]
  have h₀ : ∑ j, aeval f (pderiv j R) Ω * (k j * f j Ω) = 0 := by
    simpa [h, mul_assoc, mul_comm, mul_left_comm] using
      congrFun (congrArg (aeval f) hR.sum_weight_X_mul_pderiv) Ω
  have hA : (fun j ↦ aeval f (pderiv j R) Ω) ᵥ* A = 0 := by
    ext c
    fin_cases c
    · simpa [A, vecMul, dotProduct] using h₀
    · simpa [A, vecMul, dotProduct] using hE !![1, 0; 0, 0]
    · simpa [A, vecMul, dotProduct] using hE !![0, 1; 1, 0]
    · simpa [A, vecMul, dotProduct] using hE !![0, 0; 0, 1]
  simpa [jacobianDet, mul_adjugate, vecMul_smul] using congrFun (congrArg (· ᵥ* adjugate A) hA) i

private lemma totalDegree_pderiv_lt {i : Fin 4} (h : pderiv i R ≠ 0) :
    (pderiv i R).totalDegree < R.totalDegree :=
  (totalDegree_pderiv_le i R).trans_lt <| Nat.sub_one_lt fun h₀ ↦ h <| by
    rw [totalDegree_eq_zero_iff_eq_C.mp h₀, pderiv_C]

private lemma eq_zero_of_isWeightedHomogeneous (hf : ∀ i, IsHolomorphic (f i))
    (hJ : IsHolomorphic (jacobianDet f k)) (hJ₀ : jacobianDet f k ≠ 0)
    (hR : R.IsWeightedHomogeneous k n) (h : aeval f R = 0) : R = 0 := by
  induction hd : R.totalDegree using Nat.strong_induction_on generalizing R n with
  | _ d ih =>
    have hp (i : Fin 4) : pderiv i R = 0 := by
      have hi : aeval f (pderiv i R) = 0 := (hJ.eq_zero_or_eq_zero_of_mul_eq_zero (.aeval _ hf)
        (jacobianDet_mul_aeval_pderiv_eq_zero hf hR h i)).resolve_left hJ₀
      rcases le_or_gt (k i) n with hle | hlt
      · by_contra hi₀
        exact hi₀ (ih _ (hd ▸ totalDegree_pderiv_lt hi₀) (hR.pderiv (Nat.sub_add_cancel hle))
          hi rfl)
      · exact ((hR.comp_weight (Nat.castAddMonoidHom ℤ)).pderiv
          (sub_add_cancel _ _)).eq_zero_of_neg (fun j ↦ (k j).cast_nonneg)
          (sub_neg.mpr <| Nat.cast_lt.mpr hlt)
    rcases Function.ne_iff.mp hJ₀ with ⟨Ω, -⟩
    rw [eq_C_constantCoeff_of_forall_pderiv_eq_zero hp] at h ⊢
    simpa using congrFun h Ω

/-- **The Jacobian criterion**: Siegel modular forms `f₁, f₂, f₃, f₄` of degree `2` and weights
`k₁, …, k₄` on an arithmetic subgroup `Γ` of `Sp(4, ℚ)` whose Jacobian
`det(kᵢfᵢ, ∂fᵢ/∂τ, ∂fᵢ/∂z, ∂fᵢ/∂ω)` is not identically zero are algebraically independent. -/
lemma algebraicIndependent_of_jacobianDet_ne_zero (hΓ : IsArithmetic Γ)
    (hf : ∀ i, f i ∈ scalarModularForms (k i) Γ) (hJ : jacobianDet f k ≠ 0) :
    AlgebraicIndependent ℂ f :=
  algebraicIndependent_iff.mpr fun R hR ↦ (sum_weightedHomogeneousComponent k R).symm.trans <|
    finsum_eq_zero_of_forall_eq_zero fun n ↦ eq_zero_of_isWeightedHomogeneous (fun i ↦ (hf i).1)
      (jacobianDet_mem_scalarModularForms hf).1 hJ
      (weightedHomogeneousComponent_isWeightedHomogeneous n R)
      (aeval_weightedHomogeneousComponent_eq_zero hΓ hf hR)

private lemma iSupIndep_scalarModularForms_of_forall_mem (hN : N ≠ 0)
    (hγ : ∀ m : ℕ, map (Int.castRingHom ℚ) (embedFirst (lowerUnipotent (N * m : ℕ))) ∈ Γ) :
    iSupIndep fun k : ℕ ↦ scalarModularForms k Γ := by
  classical
  refine iSupIndep_of_dfinsupp_lsum_injective _ ((injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_)
  ext k Z
  have hv' (W : SiegelUpperHalfSpace (Fin 2)) : ∑ i ∈ v.support, (v i : _ → ℂ) W = 0 := by
    simpa [DFinsupp.sumAddHom_apply, DFinsupp.sum] using congrFun hv W
  have h (m : ℕ) : (∑ i ∈ v.support, Polynomial.C ((v i : _ → ℂ) Z) * Polynomial.X ^ i).eval
      ((N * m : ℕ) * Z.val 0 0 + 1) = 0 := by
    rw [← hv' (map (Int.castRingHom ℝ) (embedFirst (lowerUnipotent (N * m : ℕ))) • Z),
      Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [apply_smul_embedFirst_of_mem Z (v i).2 (hγ m), denom_toJacobiPoint, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm, zpow_natCast]
    simp [coe_lowerUnipotent]
  have hP : ∑ i ∈ v.support, Polynomial.C ((v i : _ → ℂ) Z) * Polynomial.X ^ i = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ <| Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ ↦ ((N * m : ℕ) : ℂ) * Z.val 0 0 + 1) (fun _ _ hab ↦ by
        simpa [hN] using mul_right_cancel₀ (toJacobiPoint Z).1.ne_zero (add_right_cancel hab)) h
  by_cases hk : k ∈ v.support
  · simpa [hk] using congrArg (fun p : Polynomial ℂ ↦ p.coeff k) hP
  · simp [DFinsupp.notMem_support_iff.mp hk]

end SiegelUpperHalfSpace

namespace SymplecticGroup

/-- **Siegel modular forms of distinct weights are independent** on an arithmetic subgroup `Γ` of
`Sp(4, ℚ)` (LMFDB `mf.siegel`): if `Σ_k F_k = 0` with `F_k ∈ M_k(Γ)`, then every `F_k = 0`. Indeed
`Γ` contains the image `γ` of `ι₁(1, 0; c, 1)` for the multiples `c` of some `N ≠ 0`, and
`F_k(γZ) = (cτ + 1)^k F_k(Z)`, so the `F_k(Z)` are the coefficients of a polynomial with the
infinitely many roots `cτ + 1`. -/
lemma IsArithmetic.iSupIndep_scalarModularForms (hΓ : IsArithmetic Γ) :
    iSupIndep fun k : ℕ ↦ SiegelUpperHalfSpace.scalarModularForms k Γ :=
  SiegelUpperHalfSpace.iSupIndep_scalarModularForms_of_forall_mem
    hΓ.finiteIndex_normalCore_comap.index_ne_zero fun m ↦ Subgroup.mem_comap.mp <|
      Subgroup.normalCore_le _ (embedFirst_lowerUnipotent_mem m)

end SymplecticGroup
