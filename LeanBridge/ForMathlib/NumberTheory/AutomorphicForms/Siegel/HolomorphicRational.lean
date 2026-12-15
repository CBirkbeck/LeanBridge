import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DirectSum
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Classification
import TauCeti.RepresentationTheory.Compact.Averaging

/-!
# Holomorphic representations of `GL(n, ℂ)` are rational

A finite-dimensional representation `ρ` of `GL(n, ℂ)` is holomorphic if its matrix coefficients
`A ↦ φ(ρ(A) v)` are holomorphic functions of the entries of `A`, and rational if they are of the
form `P(A) / det(A)ᵐ` for a polynomial `P` in the entries of `A`. The two conditions are equivalent.
So the theorem of the highest weight, which is proved for rational representations
(`Representation.existsUnique_isGLHighestWeightVector` and Tau Ceti's
`TauCeti.IsRationalRep.existsUnique_nonempty_equiv_rationalWeylRep`), classifies the irreducible
holomorphic representations, which are the irreducible weights of Siegel modular forms.

The main step concerns the unitary group `U(n)`: every matrix coefficient `u ↦ φ(σ(u) v)` of a
finite-dimensional continuous representation `σ` of `U(n)` is the restriction of a rational function
on `GL(n, ℂ)`. The entries `uᵢⱼ` and their complex conjugates, which are the entries `(u⁻¹)ⱼᵢ`,
generate an algebra of restrictions of rational functions. It separates the points of `U(n)`, so it
is dense in the continuous functions, by the Stone–Weierstrass theorem. The functions
`u ↦ φ(σ(u⁻¹) w)` for `w ∈ V` form a finite-dimensional space, and only the zero function is
orthogonal to the dense algebra. So the evaluation at `1` on this space is the integral against an
element `r` of the algebra: `φ(w) = ∫ r(u) φ(σ(u⁻¹) w) du` for all `w ∈ V`, where `du` is the Haar
measure of total mass `1`. Take `w = σ(A) v` for `A ∈ U(n)` and replace `u` by `A u`: then
`φ(σ(A) v) = ∫ r(A u) φ(σ(u⁻¹) v) du`. If `r = P / detᵐ`, then `det(A)ᵐ φ(σ(A) v)` is the integral
of `P(A u)` times a continuous function of `u`, and hence a polynomial in the entries of `A`.

If `ρ` is a holomorphic representation of `GL(n, ℂ)`, this applies to its restriction to `U(n)`. By
the identity theorem for the unitary group, a matrix coefficient of `ρ` that agrees with a rational
function on `U(n)` agrees with it on `GL(n, ℂ)`
(`SiegelUpperHalfSpace.IsHolomorphicRep.apply_eq_of_forall_unitary`).

## Main results

* `Representation.exists_mem_rationalFunctions_of_continuous`: the matrix coefficients of a
  finite-dimensional continuous representation of `U(n)` are restrictions of rational functions on
  `GL(n, ℂ)`.
* `SiegelUpperHalfSpace.IsHolomorphicRep.isRationalRep`: finite-dimensional holomorphic
  representations of `GL(n, ℂ)` are rational.
* `SiegelUpperHalfSpace.isHolomorphicRep_iff_isRationalRep` (LMFDB `repn.irrep.gl` and
  `repn.highest.weight`): a finite-dimensional representation of `GL(n, ℂ)` is holomorphic exactly
  when it is rational.
* `SiegelUpperHalfSpace.exists_linearEquiv_pi_modularForms_rationalWeylRep`: the space of Siegel
  modular forms of a holomorphic weight is a direct sum of spaces whose weights are irreducible
  representations `V_λ` of highest weight `λ`.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98, 1985,
  Chapter III.
* H. Weyl, *The Classical Groups*, Princeton University Press, 1939, Chapter VIII, §11.
-/

open Function MeasureTheory Module MvPolynomial Representation Set TauCeti Matrix GeneralLinearGroup

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (GL (Fin n) ℂ) V}

/-! ### Matrix coefficients of the unitary group -/

private lemma exists_forall_eval_eq {B : Type*} [CommRing B] [Algebra ℂ B] (L : B →ₗ[ℂ] ℂ)
    (u : Matrix (Fin n) (Fin n) B) (P : MvPolynomial (Fin n × Fin n) ℂ) (b : B) :
    ∃ Q : MvPolynomial (Fin n × Fin n) ℂ, ∀ A : Matrix (Fin n) (Fin n) ℂ,
      eval (fun p ↦ A p.1 p.2) Q = L (aeval (fun p ↦ ∑ k, A p.1 k • u k p.2) P * b) := by
  induction P using MvPolynomial.induction_on generalizing b with
  | C a => exact ⟨C (a * L b), fun A ↦ by simp [← Algebra.smul_def]⟩
  | add P P' hP hP' =>
    rcases hP b with ⟨Q, hQ⟩
    rcases hP' b with ⟨Q', hQ'⟩
    exact ⟨Q + Q', fun A ↦ by simp [hQ, hQ', add_mul]⟩
  | mul_X P p hP =>
    choose Q hQ using fun k ↦ hP (u k p.2 * b)
    exact ⟨∑ k, X (p.1, k) * Q k, fun A ↦ by
      simp [hQ, Finset.mul_sum, Finset.sum_mul, mul_assoc]⟩

/-- The matrix entries, as continuous functions on `U(n)`. -/
private noncomputable def entries (n : ℕ) : Matrix (Fin n) (Fin n) C(unitaryGroup (Fin n) ℂ, ℂ) :=
  of fun i j ↦ ⟨fun u ↦ u.val i j, continuous_subtypeVal.matrix_elem i j⟩

private lemma aeval_sum_smul_entries_apply (A : Matrix (Fin n) (Fin n) ℂ)
    (P : MvPolynomial (Fin n × Fin n) ℂ) (u : unitaryGroup (Fin n) ℂ) :
    aeval (fun p ↦ ∑ k, A p.1 k • entries n k p.2) P u = eval (fun p ↦ (A * u.val) p.1 p.2) P := by
  have hu (i j : Fin n) : entries n i j u = u.val i j := rfl
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P p hP => simp [hP, hu, Matrix.mul_apply]

private lemma separatesPoints_adjoin_entries :
    (StarAlgebra.adjoin ℂ (range (uncurry (entries n)))).SeparatesPoints := fun u v h ↦ by
  rcases Function.ne_iff.mp (Subtype.coe_ne_coe.mpr h) with ⟨i, hi⟩
  rcases Function.ne_iff.mp hi with ⟨j, hij⟩
  exact ⟨_, ⟨_, StarAlgebra.subset_adjoin ℂ _ ⟨(i, j), rfl⟩, rfl⟩, hij⟩

private lemma exists_mem_rationalFunctions_eq {a : C(unitaryGroup (Fin n) ℂ, ℂ)}
    (ha : a ∈ StarAlgebra.adjoin ℂ (range (uncurry (entries n)))) :
    ∃ r ∈ rationalFunctions ℂ n, (fun u ↦ r (Unitary.toUnits u)) = a := by
  refine Algebra.adjoin_le (S := ((rationalFunctions ℂ n).map <| AlgHom.pi fun u ↦
    Pi.evalAlgHom ℂ _ (Unitary.toUnits u)).comap <| ContinuousMap.coeFnAlgHom ℂ) ?_ ha
  rintro b (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, hb⟩)
  · exact ⟨_, polynomialFunctions_le_rationalFunctions (entry_mem_polynomialFunctions i j), rfl⟩
  · exact ⟨_, entry_inv_mem_rationalFunctions j i, funext fun u ↦
      (eq_star_iff_eq_star.mp (DFunLike.congr_fun hb u)).symm⟩

private lemma exists_mem_forall_haarAverage_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {S : StarSubalgebra ℂ C(G, ℂ)} (hS : S.SeparatesPoints) (κ : V →ₗ[ℂ] C(G, ℂ)) (x : G) :
    ∃ a ∈ S, ∀ v, haarAverage G (𝕜 := ℂ) (a * κ v) = κ v x := by
  have hS' : (Submodule.span ℂ (S : Set C(G, ℂ))).topologicalClosure = ⊤ :=
    Submodule.eq_top_iff'.mpr fun f ↦ closure_mono Submodule.subset_span <|
      (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hS).ge
        (StarSubalgebra.mem_top : f ∈ ⊤)
  let B : S.toSubalgebra.toSubmodule →ₗ[ℂ] Dual ℂ V :=
    ((LinearMap.mul ℂ C(G, ℂ)).compl₁₂ (Submodule.subtype _) κ).compr₂ (haarAverage G).toLinearMap
  have hB : (ContinuousMap.evalCLM ℂ x).toLinearMap ∘ₗ κ ∈ B.range := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := B.range),
      Submodule.mem_dualAnnihilator]
    intro v hv
    have hκ : ⇑(κ v) = 0 :=
      (κ v).continuous.eq_zero_of_forall_integral_smul_eq_zero <|
        (integrable_continuousMap G (κ v)).integral_smul_eq_zero_of_span_closure_eq_top hS'
          fun a ha ↦ (Submodule.mem_dualCoannihilator v).mp hv _ ⟨⟨a, ha⟩, rfl⟩
    exact congrFun hκ x
  rcases hB with ⟨a, ha⟩
  exact ⟨a, a.2, LinearMap.congr_fun ha⟩

/-- **Matrix coefficients of the unitary group are rational functions**: every matrix coefficient
`u ↦ φ(σ(u) v)` of a finite-dimensional continuous representation `σ` of `U(n)` is the restriction
of a rational function on `GL(n, ℂ)`. -/
lemma Representation.exists_mem_rationalFunctions_of_continuous
    (σ : Representation ℂ (unitaryGroup (Fin n) ℂ) V)
    (hσ : ∀ (φ : Dual ℂ V) (v : V), Continuous fun u ↦ φ (σ u v)) (φ : Dual ℂ V) (v : V) :
    ∃ r ∈ rationalFunctions ℂ n, ∀ u, r (Unitary.toUnits u) = φ (σ u v) := by
  let : MeasurableSpace (unitaryGroup (Fin n) ℂ) := borel _
  have : BorelSpace (unitaryGroup (Fin n) ℂ) := ⟨rfl⟩
  let κ : V →ₗ[ℂ] C(unitaryGroup (Fin n) ℂ, ℂ) :=
    { toFun w := ⟨_, (hσ φ w).comp continuous_inv⟩
      map_add' _ _ := ContinuousMap.ext fun _ ↦ by simp
      map_smul' _ _ := ContinuousMap.ext fun _ ↦ by simp }
  rcases exists_mem_forall_haarAverage_eq separatesPoints_adjoin_entries κ 1 with ⟨a, ha, hκ⟩
  rcases exists_mem_rationalFunctions_eq ha with ⟨r, ⟨P, m, hP⟩, hr⟩
  let b : C(unitaryGroup (Fin n) ℂ, ℂ) := ⟨fun u ↦ star u.val.det ^ m, by fun_prop⟩
  rcases exists_forall_eval_eq (haarAverage (unitaryGroup (Fin n) ℂ)).toLinearMap (entries n) P
    (b * κ v) with ⟨Q, hQ⟩
  refine ⟨fun g ↦ (g.val.det ^ m)⁻¹ * eval (fun p ↦ g.val p.1 p.2) Q,
    mem_rationalFunctions_iff_inv.mpr ⟨Q, m, fun _ ↦ rfl⟩, fun A ↦ ?_⟩
  have hA : aeval (fun p ↦ ∑ k, A.val p.1 k • entries n k p.2) P * (b * κ v) =
      A.val.det ^ m • (a * κ (σ A v)).comp (ContinuousMap.mulLeft A) := by
    ext u
    have hu : star u.val.det * u.val.det = 1 := (det_of_mem_unitary u.2).1
    have hκ' : κ (σ A v) (A * u) = κ v u := by
      simp [κ, ← mul_apply_eq_comp, ← map_mul]
    have hP' :
        eval (fun p ↦ (A.val * u.val) p.1 p.2) P = (A.val.det * u.val.det) ^ m * a (A * u) := by
      simpa [← hr] using (hP (Unitary.toUnits (A * u))).symm
    simp only [ContinuousMap.mul_apply, aeval_sum_smul_entries_apply, hP',
      ContinuousMap.smul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mulLeft, hκ', b,
      ContinuousMap.coe_mk]
    linear_combination (A.val.det ^ m * a (A * u) * κ v u) * congr($hu ^ m)
  exact (inv_mul_eq_iff_eq_mul₀ <| pow_ne_zero m (UnitaryGroup.det_isUnit A).ne_zero).mpr <|
    (hQ A).trans <| (congrArg _ hA).trans <| (map_smul _ _ _).trans <| congrArg _ <|
      (haarAverage_comp_mulLeft _ _ A).trans <| (hκ _).trans <| by simp [κ]

/-! ### Holomorphic representations of `GL(n, ℂ)` -/

namespace SiegelUpperHalfSpace

/-- **Holomorphic representations are rational**: every finite-dimensional holomorphic
representation of `GL(n, ℂ)` is rational. On `U(n)` its matrix coefficients agree with rational
functions, and so they do on `GL(n, ℂ)`, by the identity theorem for the unitary group. -/
lemma IsHolomorphicRep.isRationalRep (h : IsHolomorphicRep ρ) : IsRationalRep ρ := by
  refine isRationalRep_iff_forall_dual_apply_mem_rationalFunctions.mpr fun φ v ↦ ?_
  rcases exists_mem_rationalFunctions_of_continuous (ρ.comp Unitary.toUnits)
    h.continuous_dual_apply_toUnits φ v with ⟨r, hr, hφ⟩
  rcases mem_rationalFunctions_iff_inv.mp hr with ⟨P, m, hP⟩
  have hP' : Differentiable ℂ fun A : Fin n → Fin n → ℂ ↦ eval (fun p ↦ A p.1 p.2) P :=
    (differentiableOn_univ.mp (AnalyticOnNhd.eval_mvPolynomial P).differentiableOn).comp
      (by fun_prop)
  exact mem_rationalFunctions_iff_inv.mpr ⟨P, m, h.apply_eq_of_forall_unitary
    (((differentiable_det.pow m).differentiableOn.inv fun _ ↦ pow_ne_zero m).mul
      hP'.differentiableOn) fun u ↦ (hφ u).symm.trans (hP _)⟩

/-- **Holomorphic and rational representations agree** (LMFDB `repn.irrep.gl` and
`repn.highest.weight`): a finite-dimensional representation of `GL(n, ℂ)` is holomorphic exactly
when it is rational. -/
lemma isHolomorphicRep_iff_isRationalRep : IsHolomorphicRep ρ ↔ IsRationalRep ρ :=
  ⟨(·.isRationalRep), isHolomorphicRep_of_isRationalRep⟩

/-- **Siegel modular forms reduce to highest weights**: for a holomorphic finite-dimensional
representation `ρ` of `GL(g, ℂ)`, the space `M_ρ(Γ, ψ)` is isomorphic to a direct sum of finitely
many spaces `M_{V_λ}(Γ, ψ)`, where `V_λ` is the irreducible representation of highest weight `λ`. -/
lemma exists_linearEquiv_pi_modularForms_rationalWeylRep (Γ : Subgroup (symplecticGroup (Fin n) ℚ))
    (ψ : Γ →* ℂˣ) (h : IsHolomorphicRep ρ) : ∃ (m : ℕ) (μ : Fin m → DominantWeight n),
      Nonempty (modularForms ρ Γ ψ ≃ₗ[ℂ] ∀ i,
        modularForms (V := (weylModuleOfShape ℂ n (μ i).detShiftShape).toSubmodule)
          (rationalWeylRep ℂ n (μ i)) Γ ψ) := by
  rcases exists_linearEquiv_pi_modularForms Γ ψ h with ⟨m, S, hS, -, ⟨e⟩⟩
  have hμ (i : Fin m) : ∃ μ, Nonempty ((S i).toRepresentation.Equiv (rationalWeylRep ℂ n μ)) := by
    have : (S i).toRepresentation.IsIrreducible := (hS i).1
    exact (hS i).2.isRationalRep.exists_nonempty_equiv_rationalWeylRep
  choose μ hμ using hμ
  exact ⟨m, μ, ⟨e.trans <| .piCongrRight fun i ↦ modularFormsCongr Γ ψ (hμ i).some⟩⟩

end SiegelUpperHalfSpace
