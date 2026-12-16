import LeanBridge.ForMathlib.Algebra.Lie.UniversalEnveloping.ComplexSlTwo
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.Casimir
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Matrix.ContDiff

/-!
# The enveloping algebra of `𝔰𝔩₂(ℂ)` acting on functions on `SL(2, ℂ)`

The real Lie algebra `𝔰𝔩₂(ℂ)` of `SL(2, ℂ)` acts on smooth functions `Φ : SL(2, ℂ) → V` by the
left-invariant differential operators `(XΦ)(g) = d/dt Φ(g exp(tX))|_{t=0}` (the right regular
action), and this action extends to the universal enveloping algebra `U(ℂ ⊗_ℝ 𝔰𝔩₂(ℂ))` of the
complexification. The Casimir elements `Ψ` and `Ψ'`, which generate the centre of `U(ℂ ⊗_ℝ 𝔰𝔩₂(ℂ))`
(`ComplexSlTwo.center_eq_adjoin`), act by the differential operators
`HyperbolicThreeSpace.casimirOne` and `HyperbolicThreeSpace.casimirTwo` that define harmonic Bianchi
modular forms.

Here `Φ` is smooth when `Φ ∘ slRetraction` is smooth on the open set `GL(2, ℂ)` of `M₂(ℂ)`, where
`slRetraction A = diag(1, det A⁻¹) A` retracts `GL(2, ℂ)` onto its closed submanifold `SL(2, ℂ)`, so
these are the smooth functions on the manifold `SL(2, ℂ)`. The derivative `XΦ` is the derivative of
`Φ ∘ slRetraction` at `g` in the direction `gX`, and `[X, Y]Φ = X(YΦ) - Y(XΦ)` is the symmetry of
the second derivative.

## Main definitions

* `HyperbolicThreeSpace.slRetraction`: the retraction `A ↦ diag(1, det A⁻¹) A` of `GL(2, ℂ)` onto
  `SL(2, ℂ)`.
* `HyperbolicThreeSpace.slSmoothFunctions`: the smooth functions `SL(2, ℂ) → V`.
* `HyperbolicThreeSpace.lieDerivSl`: the derivative `XΦ` along `X ∈ 𝔰𝔩₂(ℂ)`.
* `HyperbolicThreeSpace.lieDerivSlHom`: the right regular action of the real Lie algebra `𝔰𝔩₂(ℂ)` on
  smooth functions.
* `HyperbolicThreeSpace.envelopingAction` (LMFDB `mf.bianchi`): its extension to the universal
  enveloping algebra `U(ℂ ⊗_ℝ 𝔰𝔩₂(ℂ))`.

## Main results

* `HyperbolicThreeSpace.lieDerivSl_apply_eq_deriv`: `(XΦ)(g) = d/dt Φ(g γ(t))|_{t=0}` for every
  curve `γ` in `SL(2, ℂ)` with `γ(0) = 1` and `γ'(0) = X`.
* `HyperbolicThreeSpace.coe_envelopingAction_casimirOne`,
  `HyperbolicThreeSpace.coe_envelopingAction_casimirTwo` (LMFDB `mf.bianchi`): the Casimir elements
  `Ψ` and `Ψ'` act by the differential operators `HyperbolicThreeSpace.casimirOne` and
  `HyperbolicThreeSpace.casimirTwo`.
* `HyperbolicThreeSpace.bianchiLift_mem_slSmoothFunctions`: the lift of a real analytic function on
  `ℋ₃` to `SL(2, ℂ)` is smooth.
* `HyperbolicThreeSpace.isBianchiHarmonic_iff_envelopingAction` (LMFDB `mf.bianchi`): `F` is
  harmonic if and only if `Ψ` and `Ψ'` act on its lift by the scalar `(k² - 4) / 8`.

## References

* D. Bump, *Automorphic Forms and Representations*, Cambridge Studies in Advanced Mathematics 55,
  Cambridge University Press, 1997, §2.2.
-/

open Complex Filter LieAlgebra Matrix TauCeti Topology

open ComplexSlTwo (casimir partOne partTwo standardTriple)

open SpecialLinear (sl)

open UniversalEnvelopingAlgebra (ι)

open scoped ComplexConjugate ContDiff Matrix.Norms.Elementwise MatrixGroups TensorProduct

namespace HyperbolicThreeSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (X Y : sl (Fin 2) ℂ) (g : SL(2, ℂ)) {Φ Ψ : SL(2, ℂ) → V}
  {A : Matrix (Fin 2) (Fin 2) ℂ} {n : WithTop ℕ∞} {k : ℕ}
  {F : HyperbolicThreeSpace → Fin (k + 1) → ℂ}

variable (A) in
/-- The retraction `A ↦ diag(1, det A⁻¹) A` of `GL(2, ℂ)` onto `SL(2, ℂ)`, sending the singular
matrices to `1`. -/
noncomputable def slRetraction : SL(2, ℂ) :=
  if h : A.det = 0 then 1 else ⟨diagonal ![1, A.det⁻¹] * A, by simp [h]⟩

lemma coe_slRetraction (h : A.det ≠ 0) :
    (slRetraction A : Matrix (Fin 2) (Fin 2) ℂ) = diagonal ![1, A.det⁻¹] * A := by
  simp [slRetraction, h]

lemma slRetraction_coe : slRetraction g = g := by
  ext i j
  fin_cases i <;> simp [coe_slRetraction]

lemma slRetraction_diagonal_mul {c : ℂ} (hc : c ≠ 0) :
    slRetraction (diagonal ![1, c] * A) = slRetraction A := by
  by_cases h : A.det = 0
  · simp [slRetraction, h]
  · ext i j
    fin_cases i <;> simp [coe_slRetraction, h, hc, mul_assoc]

variable (V) in
/-- The **smooth functions** `Φ : SL(2, ℂ) → V`: those for which `Φ ∘ slRetraction` is smooth on the
open set `GL(2, ℂ)` of `M₂(ℂ)`. As `slRetraction` is a smooth retraction of `GL(2, ℂ)` onto its
closed submanifold `SL(2, ℂ)`, these are the smooth functions on the manifold `SL(2, ℂ)`. -/
def slSmoothFunctions : Submodule ℂ (SL(2, ℂ) → V) where
  carrier := {Φ | ContDiffOn ℝ ∞ (Φ ∘ slRetraction) {A | A.det ≠ 0}}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := contDiffOn_const
  smul_mem' c _ h := h.const_smul c

lemma mem_slSmoothFunctions :
    Φ ∈ slSmoothFunctions V ↔ ContDiffOn ℝ ∞ (Φ ∘ slRetraction) {A | A.det ≠ 0} :=
  Iff.rfl

lemma differentiableAt_comp_slRetraction (hΦ : Φ ∈ slSmoothFunctions V) (h : A.det ≠ 0) :
    DifferentiableAt ℝ (Φ ∘ slRetraction) A :=
  ((mem_slSmoothFunctions.1 hΦ).differentiableOn (by simp)).differentiableAt
    ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds h)

lemma fderiv_comp_slRetraction_diagonal_mul (hΦ : Φ ∈ slSmoothFunctions V) {c : ℂ} (hc : c ≠ 0)
    (h : A.det ≠ 0) (H : Matrix (Fin 2) (Fin 2) ℂ) :
    fderiv ℝ (Φ ∘ slRetraction) (diagonal ![1, c] * A) (diagonal ![1, c] * H) =
      fderiv ℝ (Φ ∘ slRetraction) A H := by
  let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    (LinearMap.mulLeft ℝ (diagonal ![1, c])).toContinuousLinearMap
  have hL : (Φ ∘ slRetraction) ∘ L = Φ ∘ slRetraction :=
    funext fun B ↦ congrArg Φ (slRetraction_diagonal_mul hc)
  have hd : DifferentiableAt ℝ (Φ ∘ slRetraction) (L A) :=
    differentiableAt_comp_slRetraction hΦ (by simp [L, h, hc])
  have he : fderiv ℝ ((Φ ∘ slRetraction) ∘ L) A = (fderiv ℝ (Φ ∘ slRetraction) (L A)).comp L := by
    rw [fderiv_comp A hd L.differentiableAt, L.fderiv]
  rw [hL] at he
  rw [he]
  rfl

variable (Φ) in
/-- The derivative `(XΦ)(g) = d/dt Φ(g exp(tX))|_{t=0}` of `Φ : SL(2, ℂ) → V` along `X ∈ 𝔰𝔩₂(ℂ)`, as
the derivative of `Φ ∘ slRetraction` at `g` in the direction `gX`. -/
noncomputable def lieDerivSl : SL(2, ℂ) → V :=
  fun g ↦ fderiv ℝ (Φ ∘ slRetraction) g ((g : Matrix (Fin 2) (Fin 2) ℂ) * X)

lemma lieDerivSl_slRetraction (hΦ : Φ ∈ slSmoothFunctions V) (h : A.det ≠ 0) :
    lieDerivSl X Φ (slRetraction A) = fderiv ℝ (Φ ∘ slRetraction) A (A * X) := by
  rw [lieDerivSl, coe_slRetraction h, Matrix.mul_assoc,
    fderiv_comp_slRetraction_diagonal_mul hΦ (inv_ne_zero h) h]

lemma lieDerivSl_mem_slSmoothFunctions (hΦ : Φ ∈ slSmoothFunctions V) :
    lieDerivSl X Φ ∈ slSmoothFunctions V :=
  (((contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_ne_fun (by fun_prop) continuous_const)).1
    hΦ).2.clm_apply (contDiffOn_id.matrix_mul contDiffOn_const)).congr fun _ h ↦
    lieDerivSl_slRetraction X hΦ h

lemma lieDerivSl_add (hΦ : Φ ∈ slSmoothFunctions V) (hΨ : Ψ ∈ slSmoothFunctions V) :
    lieDerivSl X (Φ + Ψ) = lieDerivSl X Φ + lieDerivSl X Ψ :=
  funext fun g ↦ by
    rw [lieDerivSl, Pi.add_comp, fderiv_add (differentiableAt_comp_slRetraction hΦ (by simp))
      (differentiableAt_comp_slRetraction hΨ (by simp))]
    rfl

lemma lieDerivSl_smul (c : ℂ) (hΦ : Φ ∈ slSmoothFunctions V) :
    lieDerivSl X (c • Φ) = c • lieDerivSl X Φ :=
  funext fun g ↦ by
    rw [lieDerivSl, Pi.smul_comp, fderiv_const_smul (differentiableAt_comp_slRetraction hΦ
      (by simp)) c]
    rfl

/-- The derivative `Φ ↦ XΦ` along `X ∈ 𝔰𝔩₂(ℂ)`, as an endomorphism of the smooth functions. -/
noncomputable def lieDerivSlEnd : Module.End ℂ (slSmoothFunctions V) where
  toFun f := ⟨lieDerivSl X f, lieDerivSl_mem_slSmoothFunctions X f.2⟩
  map_add' f f' := Subtype.ext (lieDerivSl_add X f.2 f'.2)
  map_smul' c f := Subtype.ext (lieDerivSl_smul X c f.2)

lemma coe_lieDerivSlEnd (f : slSmoothFunctions V) :
    (lieDerivSlEnd X f : SL(2, ℂ) → V) = lieDerivSl X f :=
  rfl

lemma lieDerivSl_lieDerivSl (hΦ : Φ ∈ slSmoothFunctions V) : lieDerivSl X (lieDerivSl Y Φ) g =
    fderiv ℝ (fderiv ℝ (Φ ∘ slRetraction)) g (g * X) (g * Y) +
      fderiv ℝ (Φ ∘ slRetraction) g (g * X * Y) := by
  have hU : {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0} ∈ 𝓝 (g : Matrix (Fin 2) (Fin 2) ℂ) :=
    (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds (by simp)
  have he : lieDerivSl Y Φ ∘ slRetraction =ᶠ[𝓝 (g : Matrix (Fin 2) (Fin 2) ℂ)]
      fun A ↦ fderiv ℝ (Φ ∘ slRetraction) A (A * Y) :=
    mem_of_superset hU fun A h ↦ lieDerivSl_slRetraction Y hΦ h
  have h₁ : HasFDerivAt (fderiv ℝ (Φ ∘ slRetraction)) (fderiv ℝ (fderiv ℝ (Φ ∘ slRetraction)) g)
      (g : Matrix (Fin 2) (Fin 2) ℂ) :=
    ((((contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_ne_fun (by fun_prop)
      continuous_const)).1 hΦ).2.differentiableOn (by simp)).differentiableAt hU).hasFDerivAt
  let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    (LinearMap.mulRight ℝ (Y : Matrix (Fin 2) (Fin 2) ℂ)).toContinuousLinearMap
  have h : fderiv ℝ (lieDerivSl Y Φ ∘ slRetraction) g (g * X) =
      fderiv ℝ (Φ ∘ slRetraction) g (g * X * Y) +
        fderiv ℝ (fderiv ℝ (Φ ∘ slRetraction)) g (g * X) (g * Y) :=
    DFunLike.congr_fun ((h₁.clm_apply L.hasFDerivAt).congr_of_eventuallyEq he).fderiv
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * X)
  exact h.trans (add_comm _ _)

lemma lieDerivSl_lie (hΦ : Φ ∈ slSmoothFunctions V) :
    lieDerivSl ⁅X, Y⁆ Φ = lieDerivSl X (lieDerivSl Y Φ) - lieDerivSl Y (lieDerivSl X Φ) := by
  funext g
  have hs : fderiv ℝ (fderiv ℝ (Φ ∘ slRetraction)) g (g * X) (g * Y) =
      fderiv ℝ (fderiv ℝ (Φ ∘ slRetraction)) g (g * Y) (g * X) :=
    ((mem_slSmoothFunctions.1 hΦ).contDiffAt ((isOpen_ne_fun (by fun_prop)
      continuous_const).mem_nhds (by simp))).isSymmSndFDerivAt (by simp) _ _
  rw [Pi.sub_apply, lieDerivSl_lieDerivSl X Y g hΦ, lieDerivSl_lieDerivSl Y X g hΦ, hs,
    add_sub_add_left_eq_sub, ← map_sub, lieDerivSl]
  simp [LieRing.of_associative_ring_bracket, Matrix.mul_sub, Matrix.mul_assoc]

variable (V) in
/-- The **right regular action** of the real Lie algebra `𝔰𝔩₂(ℂ)` of `SL(2, ℂ)` on the smooth
functions `SL(2, ℂ) → V`, by the left-invariant differential operators `Φ ↦ XΦ`. -/
noncomputable def lieDerivSlHom : sl (Fin 2) ℂ →ₗ⁅ℝ⁆ Module.End ℂ (slSmoothFunctions V) where
  toFun := lieDerivSlEnd
  map_add' X Y := LinearMap.ext fun f ↦ Subtype.ext <| funext fun g ↦ by
    simp [lieDerivSlEnd, lieDerivSl, Matrix.mul_add]
  map_smul' r X := LinearMap.ext fun f ↦ Subtype.ext <| funext fun g ↦ by
    simp [lieDerivSlEnd, lieDerivSl]
  map_lie' {X Y} := LinearMap.ext fun f ↦ Subtype.ext (lieDerivSl_lie X Y f.2)

variable (V) in
/-- The action of the universal enveloping algebra `U(ℂ ⊗_ℝ 𝔰𝔩₂(ℂ))` of the complexified Lie algebra
of `SL(2, ℂ)` on the smooth functions `SL(2, ℂ) → V` (LMFDB `mf.bianchi`), by left-invariant
differential operators: the extension of the right regular action
`HyperbolicThreeSpace.lieDerivSlHom`. -/
noncomputable def envelopingAction :
    UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] sl (Fin 2) ℂ) →ₐ[ℂ] Module.End ℂ (slSmoothFunctions V) :=
  UniversalEnvelopingAlgebra.lift ℂ ((lieDerivSlHom V).liftBaseChange ℂ)

lemma envelopingAction_ι_tmul (c : ℂ) (f : slSmoothFunctions V) :
    envelopingAction V (ι ℂ (c ⊗ₜ X)) f = c • lieDerivSlEnd X f :=
  rfl

/-- `(XΦ)(g) = d/dt Φ(g γ(t))|_{t=0}` for every curve `γ` in `SL(2, ℂ)` with `γ(0) = 1` and
`γ'(0) = X`, such as `t ↦ exp(tX)`. -/
lemma lieDerivSl_apply_eq_deriv (hΦ : Φ ∈ slSmoothFunctions V) {γ : ℝ → SL(2, ℂ)} (h₀ : γ 0 = 1)
    (hγ : HasDerivAt (fun t ↦ (γ t : Matrix (Fin 2) (Fin 2) ℂ)) X 0) :
    lieDerivSl X Φ g = deriv (fun t ↦ Φ (g * γ t)) 0 := by
  let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    (LinearMap.mulLeft ℝ (g : Matrix (Fin 2) (Fin 2) ℂ)).toContinuousLinearMap
  have hd : HasFDerivAt (Φ ∘ slRetraction) (fderiv ℝ (Φ ∘ slRetraction) g) (L (γ 0)) := by
    simpa [L, h₀] using (differentiableAt_comp_slRetraction hΦ (by simp)).hasFDerivAt
  exact ((hd.comp_hasDerivAt 0 (L.hasFDerivAt.comp_hasDerivAt 0 hγ)).congr_of_eventuallyEq
    (.of_forall fun t ↦ congrArg Φ ((slRetraction_coe (g * γ t)).symm.trans
      (congrArg slRetraction (Matrix.SpecialLinearGroup.coe_mul g (γ t)))))).deriv.symm

lemma hasDerivAt_sl2Exp (b : Fin 3) (w : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (sl2Exp b (t * w) : Matrix (Fin 2) (Fin 2) ℂ))
      ((w • standardTriple b : sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const w
  have h₁ : HasDerivAt (fun t : ℝ ↦ cexp (t * w)) w 0 := by simpa using h.cexp
  have h₂ : HasDerivAt (fun t : ℝ ↦ cexp (-(t * w))) (-w) 0 := by simpa using h.neg.cexp
  refine hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ ?_
  fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [sl2Exp, standardTriple, h, h₁, h₂, hasDerivAt_const]

lemma lieDerivSl_smul_standardTriple (hΦ : Φ ∈ slSmoothFunctions V) (b : Fin 3) (w : ℂ) :
    lieDerivSl (w • standardTriple b) Φ = lieDeriv b w Φ :=
  funext fun g ↦ lieDerivSl_apply_eq_deriv _ g hΦ (by simp [sl2Exp_zero]) (hasDerivAt_sl2Exp b w)

lemma coe_envelopingAction_ι_partOne (f : slSmoothFunctions V) (b : Fin 3) :
    (envelopingAction V (ι ℂ (partOne (standardTriple b))) f : SL(2, ℂ) → V) = lieDerivOne b f := by
  have h : lieDerivSl (standardTriple b) f = lieDeriv b 1 (f : SL(2, ℂ) → V) := by
    simpa using lieDerivSl_smul_standardTriple f.2 b 1
  simp only [partOne, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    envelopingAction_ι_tmul, Submodule.coe_smul, Submodule.coe_sub, one_smul, coe_lieDerivSlEnd, h,
    lieDerivSl_smul_standardTriple f.2, lieDerivOne]

lemma coe_envelopingAction_ι_partTwo (f : slSmoothFunctions V) (b : Fin 3) :
    (envelopingAction V (ι ℂ (partTwo (standardTriple b))) f : SL(2, ℂ) → V) = lieDerivTwo b f := by
  have h : lieDerivSl (standardTriple b) f = lieDeriv b 1 (f : SL(2, ℂ) → V) := by
    simpa using lieDerivSl_smul_standardTriple f.2 b 1
  simp only [partTwo, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    envelopingAction_ι_tmul, Submodule.coe_smul, Submodule.coe_add, one_smul, coe_lieDerivSlEnd, h,
    lieDerivSl_smul_standardTriple f.2, lieDerivTwo]

/-- The Casimir element `Ψ` of `U(ℂ ⊗_ℝ 𝔰𝔩₂(ℂ))` (LMFDB `mf.bianchi`) acts on the smooth functions
on `SL(2, ℂ)` by the differential operator `HyperbolicThreeSpace.casimirOne`. -/
lemma coe_envelopingAction_casimirOne (f : slSmoothFunctions V) :
    (envelopingAction V ComplexSlTwo.casimirOne f : SL(2, ℂ) → V) = casimirOne f := by
  simp only [ComplexSlTwo.casimirOne, casimir, map_add, map_smul, map_mul, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul,
    coe_envelopingAction_ι_partOne, casimirOne]

/-- The Casimir element `Ψ'` of `U(ℂ ⊗_ℝ 𝔰𝔩₂(ℂ))` (LMFDB `mf.bianchi`) acts on the smooth functions
on `SL(2, ℂ)` by the differential operator `HyperbolicThreeSpace.casimirTwo`. -/
lemma coe_envelopingAction_casimirTwo (f : slSmoothFunctions V) :
    (envelopingAction V ComplexSlTwo.casimirTwo f : SL(2, ℂ) → V) = casimirTwo f := by
  simp only [ComplexSlTwo.casimirTwo, casimir, map_add, map_smul, map_mul, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul,
    coe_envelopingAction_ι_partTwo, casimirTwo]

@[fun_prop]
private lemma contDiff_conj : ContDiff ℝ n fun z : ℂ ↦ conj z :=
  conjCLE.contDiff

@[fun_prop]
private lemma contDiff_normSq : ContDiff ℝ n fun z : ℂ ↦ normSq z := by
  simpa [normSq_eq_norm_sq] using contDiff_norm_sq ℝ

@[fun_prop]
private lemma contDiff_ofReal : ContDiff ℝ n fun x : ℝ ↦ (x : ℂ) :=
  ofRealCLM.contDiff

lemma contDiffAt_bianchiLift_comp
    (hF : ∀ z : HyperbolicThreeSpace, AnalyticAt ℝ (extend F) z.coords) {γ : E → SL(2, ℂ)} {x : E}
    (hγ : ∀ i j, ContDiffAt ℝ n (fun x ↦ (γ x : Matrix (Fin 2) (Fin 2) ℂ) i j) x) :
    ContDiffAt ℝ n (fun x ↦ bianchiLift k F (γ x)) x := by
  have h₀₀ : ContDiffAt ℝ n (fun x ↦ (γ x : Matrix (Fin 2) (Fin 2) ℂ) 0 0) x := hγ 0 0
  have h₀₁ : ContDiffAt ℝ n (fun x ↦ (γ x : Matrix (Fin 2) (Fin 2) ℂ) 0 1) x := hγ 0 1
  have h₁₀ : ContDiffAt ℝ n (fun x ↦ (γ x : Matrix (Fin 2) (Fin 2) ℂ) 1 0) x := hγ 1 0
  have h₁₁ : ContDiffAt ℝ n (fun x ↦ (γ x : Matrix (Fin 2) (Fin 2) ℂ) 1 1) x := hγ 1 1
  have hN (y : E) : moebiusDenom (γ y) (0, 1) ≠ 0 := (moebiusDenom_pos (γ y) one_pos).ne'
  have hD : ContDiffAt ℝ n (fun x ↦ moebiusDenom (γ x) (0, 1)) x := by
    simp only [moebiusDenom]
    fun_prop
  have hM : ContDiffAt ℝ n (fun x ↦ moebius (γ x) (0, 1)) x := by
    simp only [moebius, div_eq_mul_inv, ← ofReal_inv]
    fun_prop (disch := first | exact hN | exact hN _)
  have hE : ContDiffAt ℝ n (fun x ↦ extend F (moebius (γ x) (0, 1))) x :=
    ContDiffAt.comp (g := extend F) x (hF (γ x • basePoint)).contDiffAt hM
  simp only [bianchiLift_apply, inv_automorphyFactor]
  refine contDiffAt_pi.2 fun i ↦ ?_
  simp only [mulVec]
  refine ContDiffAt.sum fun j _ ↦ ContDiffAt.mul ?_ (contDiffAt_pi.1 hE j)
  simp only [symPowMatrix, of_apply, Matrix.smul_apply, cons_val_zero, cons_val_one, ← ofReal_inv]
  fun_prop (disch := first | exact hN | exact hN _)

lemma contDiffAt_slRetraction_apply (h : A.det ≠ 0) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun B ↦ (slRetraction B : Matrix (Fin 2) (Fin 2) ℂ) i j) A := by
  have hU : {B : Matrix (Fin 2) (Fin 2) ℂ | B.det ≠ 0} ∈ 𝓝 A :=
    (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds h
  have hd : ContDiffAt ℝ ∞ (fun B : Matrix (Fin 2) (Fin 2) ℂ ↦ B.det) A := by
    simp only [det_fin_two]
    fun_prop
  refine ContDiffAt.congr_of_eventuallyEq (f := fun B ↦ ![1, B.det⁻¹] i * B i j) ?_
    (mem_of_superset hU fun B hB ↦ by simp [coe_slRetraction hB])
  fin_cases i
  · simp only [Fin.zero_eta, cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, cons_val_one, cons_val_fin_one]
    fun_prop (disch := exact h)

/-- **The lift `Φ_F` of a real analytic function** `F : ℋ₃ → ℂ^{k+1}` to `SL(2, ℂ)` is smooth. -/
lemma bianchiLift_mem_slSmoothFunctions
    (hF : ∀ z : HyperbolicThreeSpace, AnalyticAt ℝ (extend F) z.coords) :
    bianchiLift k F ∈ slSmoothFunctions (Fin (k + 1) → ℂ) :=
  (isOpen_ne_fun (by fun_prop) continuous_const).contDiffOn_iff.2 fun _ h ↦
    contDiffAt_bianchiLift_comp hF (contDiffAt_slRetraction_apply h)

/-- A function `F : ℋ₃ → ℂ^{k+1}` with smooth lift `Φ_F` to `SL(2, ℂ)`, such as a real analytic one
(`HyperbolicThreeSpace.bianchiLift_mem_slSmoothFunctions`), is **harmonic** (LMFDB `mf.bianchi`) if
and only if the Casimir elements `Ψ` and `Ψ'`, which generate the centre of `U(ℂ ⊗_ℝ 𝔰𝔩₂(ℂ))`, act
on `Φ_F` by the scalar `(k² - 4) / 8`. -/
lemma isBianchiHarmonic_iff_envelopingAction {f : slSmoothFunctions (Fin (k + 1) → ℂ)}
    (hf : (f : SL(2, ℂ) → Fin (k + 1) → ℂ) = bianchiLift k F) : IsBianchiHarmonic k F ↔
      envelopingAction _ ComplexSlTwo.casimirOne f = harmonicEigenvalue k • f ∧
        envelopingAction _ ComplexSlTwo.casimirTwo f = harmonicEigenvalue k • f := by
  simp [IsBianchiHarmonic, Subtype.ext_iff, coe_envelopingAction_casimirOne,
    coe_envelopingAction_casimirTwo, hf]

end HyperbolicThreeSpace
