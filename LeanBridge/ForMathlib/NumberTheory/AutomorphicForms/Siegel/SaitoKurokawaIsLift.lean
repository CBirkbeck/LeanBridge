import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeOneHecke
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.HeckeEigenformLocal
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SaitoKurokawaEigenvalues

/-!
# Saito–Kurokawa lifts are lifts

A Siegel eigenform is a lift (LMFDB `mf.siegel.lift`) if its Euler factors are products of Euler
factors that arise from Siegel eigenforms of lower degree
(`SiegelUpperHalfSpace.SiegelEigenform.IsLift`). This file proves it for the Saito–Kurokawa lifts.

A normalised Hecke eigenform `f ∈ S_k(SL(2, ℤ))` gives the Siegel eigenform `W ↦ f(W₀₀)` of degree
one, whose Satake parameter at `p` is `(a; b/a)` for the Satake parameters `a`, `b` of `f`. Its
spinor Euler factor is the factor `Q_p(f, X) = 1 - a_p(f) X + p^{k-1} X²` of `L(s, f)`, and its
standard Euler factor is `Q_p^st(f, X) = (1 - X)(1 - (a/b) X)(1 - (b/a) X)`. A Saito–Kurokawa lift
`F` of `g ∈ S_{2k}(SL(2, ℤ))` is a Siegel eigenform of degree two with the spinor Euler factors
`Q_p(g, X)(1 - p^{k-1} X)(1 - p^k X)`, by `SiegelUpperHalfSpace.saitoKurokawaSpinTheorem`: the
products of those of the eigenform of degree one and of two shifts of the Riemann zeta function.

## Main definitions

* `HeckeRing.GL2.Newform.siegelEigenform`: the Siegel eigenform of degree one of `f`.
* `SiegelUpperHalfSpace.IsSaitoKurokawaLift.siegelEigenform`: a Saito–Kurokawa lift as a Siegel
  eigenform of degree two.

## Main results

* `HeckeRing.GL2.Newform.isSatakeParameter_toUpperHalfPlane`,
  `HeckeRing.GL2.Newform.isHeckeEigenform_toUpperHalfPlane`: `W ↦ f(W₀₀)` has the Satake parameter
  `(a; b/a)` at `p` and is an eigenform of all Hecke operators of `Sp(2, ℤ)`.
* `HeckeRing.GL2.Newform.isEulerFactor_spinor_siegelEigenform`,
  `HeckeRing.GL2.Newform.isEulerFactor_standard_siegelEigenform`: the Euler factors of the Siegel
  eigenform of degree one of `f`.
* `SiegelUpperHalfSpace.IsSaitoKurokawaLift.isHeckeEigenform` (LMFDB
  `mf.siegel.lift.saito_kurokawa`): a Saito–Kurokawa lift is an eigenform of all Hecke operators.
* `SiegelUpperHalfSpace.IsSaitoKurokawaLift.isLift` (LMFDB `mf.siegel.lift`): a Saito–Kurokawa lift
  is a lift.

## References

* A. N. Andrianov, *Modular descent and the Saito–Kurokawa conjecture*, Invent. Math. 53 (1979),
  267–280.
-/

open HeckeRing GL2 Polynomial SiegelUpperHalfSpace

variable {k : ℤ} (f : Newform 1 k) (p : ℕ) [Fact p.Prime] {g : Newform 1 (2 * k)}
  {F : SiegelUpperHalfSpace (Fin 2) → ℂ}

namespace HeckeRing.GL2.Newform

/-- The Satake parameters of a normalised Hecke eigenform of level one are units. -/
lemma exists_units_satakeParameters_eq_pair :
    ∃ a b : ℂˣ, f.satakeParameters p = {(a : ℂ), (b : ℂ)} := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rcases f.exists_satakeParameters_eq_pair p with ⟨a, b, h⟩
  exact ⟨.mk0 a (f.ne_zero_of_mem_satakeParameters p hp (by simp [h])),
    .mk0 b (f.ne_zero_of_mem_satakeParameters p hp (by simp [h])), h⟩

/-- **The Satake parameters of the Siegel eigenform of degree one** (LMFDB `mf.siegel.lift`): if the
normalised Hecke eigenform `f ∈ S_k(SL(2, ℤ))` has the Satake parameters `a`, `b` at `p`, then
`W ↦ f(W₀₀)` has the Satake parameter `(a; b/a)` at `p`. -/
lemma isSatakeParameter_toUpperHalfPlane {a b : ℂˣ}
    (h : f.satakeParameters p = {(a : ℂ), (b : ℂ)}) :
    IsSatakeParameter p (TauCeti.detPowerRep ℂ 1 k) (fun W ↦ f.toCuspForm W.toUpperHalfPlane) a
      fun _ ↦ b / a := by
  have hp : p.Prime := Fact.out
  rcases (f.satakeParameters_eq_pair_iff p).mp h with ⟨hs, hpr⟩
  rw [f.dirichletLift_natCast_eq_one, one_mul] at hpr
  refine SiegelUpperHalfSpace.isSatakeParameter_toUpperHalfPlane f.ne_zero ?_ hpr
  exact (f.heckeTCuspNat_eq_eigenvalue_smul hp p.coprime_one_right).trans <|
    congrArg (· • f.toCuspForm) (hs.trans (f.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ _)).symm

/-- **A normalised Hecke eigenform of level one is a Siegel eigenform of degree one** (LMFDB
`mf.siegel.lift`): `W ↦ f(W₀₀)` is an eigenform of every Hecke operator of `Sp(2, ℤ)`. -/
lemma isHeckeEigenform_toUpperHalfPlane : IsHeckeEigenform (TauCeti.detPowerRep ℂ 1 k)
    (⟨_, toUpperHalfPlane_mem_slashInvariantsOf f.toCuspForm⟩ : slashInvariants _) := by
  refine (isHeckeEigenform_iff_forall_isSatakeParameter _).mpr
    ⟨isHolomorphic_toUpperHalfPlane (CuspFormClass.holo f.toCuspForm), fun p _ ↦ ?_⟩
  rcases f.exists_units_satakeParameters_eq_pair p with ⟨a, b, h⟩
  exact ⟨a, _, f.isSatakeParameter_toUpperHalfPlane p h⟩

/-- **The Siegel eigenform of degree one** (LMFDB `mf.siegel.lift`) `W ↦ f(W₀₀)` of a normalised
Hecke eigenform `f ∈ S_k(SL(2, ℤ))`, of weight `det^k`. -/
noncomputable def siegelEigenform : SiegelEigenform where
  degree := 1
  V := ℂ
  ρ := TauCeti.detPowerRep ℂ 1 k
  form := ⟨_, toUpperHalfPlane_mem_slashInvariantsOf f.toCuspForm⟩
  isHeckeEigenform := f.isHeckeEigenform_toUpperHalfPlane

/-- **The spinor Euler factor in degree one** (LMFDB `mf.siegel.lift`): that of the Siegel eigenform
of `f` is the Euler factor `Q_p(f, X) = 1 - a_p(f) X + p^{k-1} X²` of `L(s, f)`. -/
lemma isEulerFactor_spinor_siegelEigenform :
    f.siegelEigenform.IsEulerFactor .spinor p (f.ellipticEulerFactor p) := by
  rcases f.exists_units_satakeParameters_eq_pair p with ⟨a, b, h⟩
  refine ⟨a, _, f.isSatakeParameter_toUpperHalfPlane p h, (spinorEulerFactor_fin_one _ _).trans ?_⟩
  rw [f.ellipticEulerFactor_eq_prod, h, Units.val_div_eq_div_val, mul_div_cancel₀ _ a.ne_zero]
  simp

/-- **The standard Euler factor in degree one** (LMFDB `mf.siegel.lift`): that of the Siegel
eigenform of `f` is `Q_p^st(f, X) = (1 - X)(1 - (a/b) X)(1 - (b/a) X)` for the Satake parameters
`a`, `b` of `f` at `p`. -/
lemma isEulerFactor_standard_siegelEigenform :
    f.siegelEigenform.IsEulerFactor .standard p (f.standardEulerFactor p) := by
  rcases f.exists_units_satakeParameters_eq_pair p with ⟨a, b, h⟩
  refine ⟨a, _, f.isSatakeParameter_toUpperHalfPlane p h,
    (congrArg ((1 - X) * ·) (Fin.prod_univ_one _)).trans ?_⟩
  rw [standardEulerFactor, f.satakeRatios_eq p h, Units.val_div_eq_div_val, inv_div,
    mul_comm (1 - C _ * X)]
  simp

end HeckeRing.GL2.Newform

namespace SiegelUpperHalfSpace

/-- **A Saito–Kurokawa lift is an eigenform of all Hecke operators of `Sp(4, ℤ)`** (LMFDB
`mf.siegel.lift.saito_kurokawa`). -/
lemma IsSaitoKurokawaLift.isHeckeEigenform (h : IsSaitoKurokawaLift k g F) :
    IsHeckeEigenform (TauCeti.detPowerRep ℂ 2 (k + 1)) ⟨F, h.mem_slashInvariants⟩ := by
  refine (isHeckeEigenform_iff_forall_isSatakeParameter _).mpr ⟨?_, fun p _ ↦ ?_⟩
  · rcases h with ⟨φ, hφ, -, -, rfl⟩
    exact ((mem_modularForms_iff_slashInvariants _ _).mp
      (maassLiftTheorem.mem_modularForms (k + 1) φ hφ.1)).1
  · rcases saitoKurokawaSpinTheorem k g F h p with ⟨α₀, α, hα, -⟩
    exact ⟨α₀, α, hα⟩

/-- **A Saito–Kurokawa lift as a Siegel eigenform** (LMFDB `mf.siegel.lift.saito_kurokawa`) of
degree two and weight `det^{k+1}`. -/
noncomputable def IsSaitoKurokawaLift.siegelEigenform (h : IsSaitoKurokawaLift k g F) :
    SiegelEigenform where
  degree := 2
  V := ℂ
  ρ := TauCeti.detPowerRep ℂ 2 (k + 1)
  form := ⟨F, h.mem_slashInvariants⟩
  isHeckeEigenform := h.isHeckeEigenform

/-- **A Saito–Kurokawa lift is a lift** (LMFDB `mf.siegel.lift`): the spinor Euler factors of a
Saito–Kurokawa lift of `g` are the products `Q_p(g, X)(1 - p^{k-1} X)(1 - p^k X)` of the spinor
Euler factors of the Siegel eigenform of degree one of `g` and of those of `ζ(s - k + 1)` and
`ζ(s - k)`. -/
lemma IsSaitoKurokawaLift.isLift (h : IsSaitoKurokawaLift k g F) : h.siegelEigenform.IsLift := by
  refine ⟨.spinor, 1, fun _ ↦ g.siegelEigenform, fun _ ↦ .spinor, 0, {k - 1, k},
    fun _ ↦ one_lt_two, fun p _ ↦ ?_⟩
  rcases saitoKurokawaSpinTheorem k g F h p with ⟨α₀, α, hα, hQ⟩
  refine ⟨_, _, ⟨α₀, α, hα, hQ⟩, fun _ ↦ g.isEulerFactor_spinor_siegelEigenform p, ?_⟩
  simp [mul_assoc]

end SiegelUpperHalfSpace
