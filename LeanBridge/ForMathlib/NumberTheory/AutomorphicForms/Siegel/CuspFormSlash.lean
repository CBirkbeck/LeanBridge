import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.PhiOperatorIterate

/-!
# The slash operators of `GSp(2g, ℚ)⁺` preserve Siegel cusp forms

A Siegel modular form `f` of degree `g ≥ 1` and weight `ρ` is a cusp form if `Φ(f ∣_ρ γ) = 0` for
every `γ ∈ Sp(2g, ℚ)`, where `Φ(F)(τ) = lim_{t → ∞} F(diag(τ, it))`
(`SiegelUpperHalfSpace.IsSiegelCuspForm`, LMFDB `mf.siegel.cusp_form`). This file proves that the
slash operator `f ↦ f ∣_ρ β` of every rational similitude `β ∈ GSp(2g, ℚ)⁺`
(`SiegelUpperHalfSpace.gspSlash`) preserves this condition, in every degree and for every weight.

For `γ ∈ Sp(2g, ℚ)`, write `βγ = δ D` with `δ ∈ Sp(2g, ℚ)` and `D = diag(r 1_g, 1_g)`, where
`r = r(β)` is the multiplier. Then `(f ∣_ρ β) ∣_ρ γ = (f ∣_ρ δ) ∣_ρ D`. The similitude `D` acts on
the Siegel upper half-space by `τ ↦ rτ` with automorphy factor `1`, so that
`(F ∣_ρ D)(τ) = r^e F(rτ)` for a constant `e`. As `r diag(τ, it) = diag(rτ, i(rt))` and `rt → ∞` as
`t → ∞`, `Φ(F) = 0` implies `Φ(F ∣_ρ D) = 0`.

The slash operator of `GSp(2g, ℚ)⁺` is defined on `ℋ_g` indexed by `Fin g`, and the Siegel `Φ`
operator on `ℋ_g` indexed by `l ⊕ Unit`, `g = |l| + 1`; the cusp condition is transported along
`SiegelUpperHalfSpace.finSumUnitEquiv` (`SiegelUpperHalfSpace.isSiegelCuspForm_comp_reindex_iff`).
In degree `2`, this is the cusp condition `SiegelUpperHalfSpace.IsCuspForm`.

## Main definitions

* `SiegelUpperHalfSpace.gspDilation`: the similitude `diag(r 1_g, 1_g)` of multiplier `r > 0`.
* `SiegelUpperHalfSpace.gspSymplecticPart`: the symplectic part `β diag(r(β)⁻¹ 1_g, 1_g)` of a
  similitude `β ∈ GSp(2g, ℚ)⁺`.
* `SiegelUpperHalfSpace.siegelCuspFormsFin` (LMFDB `mf.siegel.cusp_form`): the space `S_ρ(Γ, ψ)` of
  Siegel cusp forms on `ℋ_g` indexed by `Fin g`, for `g ≥ 1`.

## Main results

* `SiegelUpperHalfSpace.ofSp_gspSymplecticPart_mul_gspDilation`: every `β ∈ GSp(2g, ℚ)⁺` is
  `γ diag(r(β) 1_g, 1_g)` with `γ ∈ Sp(2g, ℚ)` its symplectic part.
* `SiegelUpperHalfSpace.HasSiegelPhi.comp_gspDilation`: `Φ` commutes with `τ ↦ rτ`.
* `SiegelUpperHalfSpace.IsSiegelCuspForm.gspSlash_comp_reindex`: the slash operators of
  `GSp(2g, ℚ)⁺` preserve the cusp condition.
* `SiegelUpperHalfSpace.comp_reindex_mem_modularForms_iff`: `M_ρ(Γ)` through a reindexing.
* `SiegelUpperHalfSpace.comp_reindex_mem_siegelCuspForms_iff`: `S_ρ(Γ)` on `ℋ_g` indexed by `Fin g`
  is `SiegelUpperHalfSpace.siegelCuspForms` through the reindexing.
* `SiegelUpperHalfSpace.siegelCuspFormsFin_eq_cuspForms`: in degree `2`, it is
  `SiegelUpperHalfSpace.cuspForms`.
-/

open Complex Filter Module Topology

open Matrix hiding mul_inv_rev

namespace SiegelUpperHalfSpace

variable {l m : Type*} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] {r : ℚ} (hr : 0 < r)
    (τ : SiegelUpperHalfSpace l) {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The similitude `diag(r 1_g, 1_g)` of `GSp(2g, ℚ)⁺`, of multiplier `r > 0`. It acts on the Siegel
upper half-space by `τ ↦ rτ`, with automorphy factor `1`. -/
def gspDilation : gspPlus l :=
  ⟨fromBlocks (r • 1) 0 0 1, r, hr, by
    simp [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul]⟩

lemma gspDenom_gspDilation : τ.gspDenom (gspDilation hr) = 1 := by
  simp [gspDenom, gspDilation]

lemma gspDenomGL_gspDilation : τ.gspDenomGL (gspDilation hr) = 1 :=
  Units.ext <| τ.gspDenom_gspDilation hr

lemma val_gspSmul_gspDilation : (τ.gspSmul (gspDilation hr)).val = (r : ℂ) • τ.val := by
  rw [gspSmul_val, gspDenom_gspDilation, inv_one, Matrix.mul_one]
  ext i j
  simp [gspNum, gspDilation, Matrix.mul_apply, Matrix.one_apply, apply_ite]

lemma gspSmul_gspDilation_reindex (e : l ≃ m) :
    (reindex e τ).gspSmul (gspDilation hr) = reindex e (τ.gspSmul (gspDilation hr)) :=
  SiegelUpperHalfSpace.ext <| by
    rw [val_gspSmul_gspDilation, val_reindex, val_reindex, val_gspSmul_gspDilation]
    rfl

lemma gspSmul_gspDilation_phiPoint (t : Set.Ioi (0 : ℝ)) : (τ.phiPoint t).gspSmul (gspDilation hr) =
    (τ.gspSmul (gspDilation hr)).phiPoint
      ⟨r * t, Set.mem_Ioi.mpr <| mul_pos (Rat.cast_pos.mpr hr) t.2⟩ :=
  SiegelUpperHalfSpace.ext <| by
    rw [val_gspSmul_gspDilation]
    ext (i | i) (j | j) <;> simp [phiPoint, val_gspSmul_gspDilation, mul_assoc]

/-- The **symplectic part** `β diag(r(β)⁻¹ 1_g, 1_g) ∈ Sp(2g, ℚ)` of a similitude
`β ∈ GSp(2g, ℚ)⁺`, where `r(β)` is the multiplier of `β`. -/
noncomputable def gspSymplecticPart (β : gspPlus l) : symplecticGroup l ℚ :=
  letI Q : Matrix (l ⊕ l) (l ⊕ l) ℚ := fromBlocks ((multiplier β)⁻¹ • 1) 0 0 1
  ⟨β * Q, by
    have hQ : Qᵀ * J l ℚ * Q = (multiplier β)⁻¹ • J l ℚ := by
      simp [Q, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul]
    have h : ((β : Matrix (l ⊕ l) (l ⊕ l) ℚ) * Q)ᵀ * J l ℚ * (β * Q) =
        Qᵀ * ((β : Matrix (l ⊕ l) (l ⊕ l) ℚ)ᵀ * J l ℚ * β) * Q := by
      simp [Matrix.mul_assoc]
    rw [SymplecticGroup.mem_iff', h, transpose_mul_J_mul, Matrix.mul_smul, Matrix.smul_mul, hQ,
      smul_smul, mul_inv_cancel₀ (multiplier_pos β).ne', one_smul]⟩

/-- **Every similitude `β ∈ GSp(2g, ℚ)⁺` is `γ diag(r(β) 1_g, 1_g)` with `γ ∈ Sp(2g, ℚ)`**, where
`r(β)` is the multiplier of `β` and `γ = β diag(r(β)⁻¹ 1_g, 1_g)` its symplectic part. -/
lemma ofSp_gspSymplecticPart_mul_gspDilation (β : gspPlus l) :
    ofSp (gspSymplecticPart β) * gspDilation (multiplier_pos β) = β :=
  Subtype.ext <| by
    simp [ofSp, gspSymplecticPart, gspDilation, Matrix.mul_assoc, fromBlocks_multiply,
      (multiplier_pos β).ne']

/-- **The Siegel `Φ` operator commutes with `τ ↦ rτ`**, for rational `r > 0`: if `Φ(f) = F`, then
`Φ(τ ↦ f(rτ))` is `τ ↦ F(rτ)`, since `r diag(τ, it) = diag(rτ, i(rt))` and `rt → ∞` as `t → ∞`. -/
lemma HasSiegelPhi.comp_gspDilation {f : SiegelUpperHalfSpace (l ⊕ Unit) → V}
    {F : SiegelUpperHalfSpace l → V} (hf : HasSiegelPhi f F) :
    HasSiegelPhi (f ∘ gspSmul (gspDilation hr)) (F ∘ gspSmul (gspDilation hr)) := by
  intro τ φ
  have hr' : (0 : ℝ) < r := Rat.cast_pos.mpr hr
  have hs : Tendsto (fun t : Set.Ioi (0 : ℝ) ↦ (⟨r * t, mul_pos hr' t.2⟩ : Set.Ioi (0 : ℝ))) atTop
      atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨⟨b / r, div_pos b.2 hr'⟩, fun a ha ↦
      Subtype.coe_le_coe.mp <| (div_le_iff₀' hr').mp <| Subtype.coe_le_coe.mpr ha⟩
  simpa [Function.comp_def, gspSmul_gspDilation_phiPoint] using
    (hf (τ.gspSmul (gspDilation hr)) φ).comp hs

/-- **The slash operators of `GSp(2g, ℚ)⁺` preserve the Siegel cusp forms** (LMFDB
`mf.siegel.cusp_form`, `mf.siegel.hecke_operator`), in every degree `g` and for every weight `ρ`: if
`Φ(f ∣_ρ γ) = 0` for every `γ ∈ Sp(2g, ℚ)`, then `Φ((f ∣_ρ β) ∣_ρ γ) = 0` for every
`β ∈ GSp(2g, ℚ)⁺` and `γ ∈ Sp(2g, ℚ)`. Here `ℋ_g` is indexed by `Fin g`, and the cusp condition is
transported along an equivalence `e : l ⊕ Unit ≃ Fin g`. Write `βγ = δ diag(r 1_g, 1_g)` with
`δ ∈ Sp(2g, ℚ)`: then `((f ∣_ρ β) ∣_ρ γ)(τ) = r^e (f ∣_ρ δ)(rτ)` for a constant `e`. -/
lemma IsSiegelCuspForm.gspSlash_comp_reindex {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    {f : SiegelUpperHalfSpace (Fin n) → V} (e : l ⊕ Unit ≃ Fin n) (β : gspPlus (Fin n))
    (hf : IsSiegelCuspForm (ρ.comp (e.reindexGL ℂ).toMonoidHom) (f ∘ reindex e)) :
    IsSiegelCuspForm (ρ.comp (e.reindexGL ℂ).toMonoidHom) (gspSlash ρ β f ∘ reindex e) := by
  have : NeZero n := ⟨fun hn ↦ (finCongr hn <| e <| .inr ()).elim0⟩
  rw [isSiegelCuspForm_comp_reindex_iff] at hf ⊢
  intro γ τ φ
  rw [← gspSlash_ofSp, ← gspSlash_mul, ← ofSp_gspSymplecticPart_mul_gspDilation (β * ofSp γ),
    gspSlash_mul, gspSlash_ofSp]
  simpa [gspSlash, gspDenomGL_gspDilation, gspSmul_gspDilation_reindex] using
    (hf (gspSymplecticPart (β * ofSp γ))).comp_gspDilation (multiplier_pos (β * ofSp γ)) τ φ
      |>.const_mul _

/-- The space `S_ρ(Γ, ψ)` of **Siegel cusp forms** (LMFDB `mf.siegel.cusp_form`) of degree
`g = n + 1 ≥ 1`, weight `ρ` and character `ψ` on a subgroup `Γ` of `Sp(2g, ℚ)`, on the Siegel upper
half-space `ℋ_g` indexed by `Fin g`: the Siegel modular forms `f ∈ M_ρ(Γ, ψ)` with `Φ(f ∣_ρ γ) = 0`
for every `γ ∈ Sp(2g, ℚ)`, where `Φ` takes the limit in the last diagonal entry
(`SiegelUpperHalfSpace.finSumUnitEquiv`). It is `SiegelUpperHalfSpace.siegelCuspForms` through the
reindexing (`SiegelUpperHalfSpace.comp_reindex_mem_siegelCuspForms_iff`) and, for `g = 2`,
`SiegelUpperHalfSpace.cuspForms` (`SiegelUpperHalfSpace.siegelCuspFormsFin_eq_cuspForms`). For
`g = 1`, `M_ρ(Γ, ψ)` lacks the growth condition at the cusps of
`SiegelUpperHalfSpace.modularFormsDegreeOne`. -/
def siegelCuspFormsFin (ρ : Representation ℂ (GL (Fin (n + 1)) ℂ) V)
    (Γ : Subgroup (symplecticGroup (Fin (n + 1)) ℚ)) (ψ : Γ →* ℂˣ) :
    Submodule ℂ (SiegelUpperHalfSpace (Fin (n + 1)) → V) where
  carrier := {f ∈ modularForms ρ Γ ψ | IsSiegelCuspForm
    (ρ.comp ((finSumUnitEquiv n).reindexGL ℂ).toMonoidHom) (f ∘ reindex (finSumUnitEquiv n))}
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, hf.2.add _ hg.2⟩
  zero_mem' := ⟨zero_mem _, isSiegelCuspForm_zero _⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1, hf.2.const_smul _ c⟩

lemma siegelCuspFormsFin_le_modularForms (ρ : Representation ℂ (GL (Fin (n + 1)) ℂ) V)
    (Γ : Subgroup (symplecticGroup (Fin (n + 1)) ℚ)) (ψ : Γ →* ℂˣ) :
    siegelCuspFormsFin ρ Γ ψ ≤ modularForms ρ Γ ψ :=
  fun _ hf ↦ hf.1

/-- **Siegel modular forms through a reindexing**: for `e : l ≃ m`, a function `f` on `ℋ_g` indexed
by `m` is a Siegel modular form of weight `ρ` on `Γ` exactly when `f ∘ e` is one of weight `ρ ∘ e`
on `e⁻¹(Γ)`. -/
lemma comp_reindex_mem_modularForms_iff (e : l ≃ m) {ρ : Representation ℂ (GL m ℂ) V}
    {Γ : Subgroup (symplecticGroup m ℚ)} {f : SiegelUpperHalfSpace m → V} : f ∘ reindex e ∈
    modularForms (ρ.comp (e.reindexGL ℂ).toMonoidHom)
      (Γ.comap (SymplecticGroup.reindex e).toMonoidHom) 1 ↔ f ∈ modularForms ρ Γ 1 := by
  refine ⟨fun h ↦ ?_, comp_reindex_mem_modularForms e⟩
  rw [mem_modularForms_iff_slash] at h ⊢
  refine ⟨?_, fun γ ↦ ?_⟩
  · have hf : (f ∘ reindex e) ∘ reindex e.symm = f :=
      funext fun τ ↦ congrArg f <| (reindex e).apply_symm_apply τ
    exact hf ▸ h.1.comp_reindex e.symm
  · have hγ : slash (ρ.comp (e.reindexGL ℂ).toMonoidHom)
        (SymplecticGroup.map (algebraMap ℚ ℝ) ((SymplecticGroup.reindex e).symm γ))
        (f ∘ reindex e) = f ∘ reindex e :=
      (h.2 ⟨(SymplecticGroup.reindex e).symm γ, by simp⟩).trans <| one_smul ..
    rw [slash_comp_reindex, ← SymplecticGroup.map_reindex, MulEquiv.apply_symm_apply] at hγ
    exact ((reindex e).surjective.injective_comp_right hγ).trans (one_smul ..).symm

/-- **The Siegel cusp forms on `ℋ_g` indexed by `Fin g` are those of
`SiegelUpperHalfSpace.siegelCuspForms`** (LMFDB `mf.siegel.cusp_form`) on `ℋ_g` indexed by
`Fin n ⊕ Unit`, `g = n + 1`, through the reindexing `SiegelUpperHalfSpace.finSumUnitEquiv`. -/
lemma comp_reindex_mem_siegelCuspForms_iff {ρ : Representation ℂ (GL (Fin (n + 1)) ℂ) V}
    {Γ : Subgroup (symplecticGroup (Fin (n + 1)) ℚ)} {f : SiegelUpperHalfSpace (Fin (n + 1)) → V} :
    f ∘ reindex (finSumUnitEquiv n) ∈ siegelCuspForms
      (ρ.comp ((finSumUnitEquiv n).reindexGL ℂ).toMonoidHom)
      (Γ.comap (SymplecticGroup.reindex (finSumUnitEquiv n)).toMonoidHom) 1 ↔ f ∈ siegelCuspFormsFin
      ρ Γ 1 :=
  and_congr_left' <| comp_reindex_mem_modularForms_iff _

lemma hasSiegelPhi_comp_reindex_iff_siegelOperatorVanishes {f : SiegelUpperHalfSpace (Fin 2) → V} :
    HasSiegelPhi (f ∘ reindex (finSumUnitEquiv 1)) 0 ↔ SiegelOperatorVanishes f := by
  have h (τ : SiegelUpperHalfSpace (Fin 1)) (t : Set.Ioi (0 : ℝ)) :
      reindex (finSumUnitEquiv 1) (τ.phiPoint t) = diagPoint τ.toUpperHalfPlane t := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hs : Function.Surjective toUpperHalfPlane := fun τ ↦
    ⟨⟨diagonal fun _ ↦ τ, diagonal_transpose _, by simpa using τ.im_pos⟩, rfl⟩
  simp [HasSiegelPhi, SiegelOperatorVanishes, h, hs.forall]

/-- **In degree `2`, the Siegel cusp forms are those of `SiegelUpperHalfSpace.cuspForms`** (LMFDB
`mf.siegel.cusp_form`, `mf.siegel.cusp_form_degree2`): `Φ(F)(τ') = lim_{t → ∞} F(diag(τ', it))`
vanishes for `τ'` in `ℋ_1` exactly when it does for `τ'` in the upper half-plane. -/
lemma siegelCuspFormsFin_eq_cuspForms (ρ : Representation ℂ (GL (Fin 2) ℂ) V)
    (Γ : Subgroup (symplecticGroup (Fin 2) ℚ)) (ψ : Γ →* ℂˣ) :
    siegelCuspFormsFin ρ Γ ψ = cuspForms ρ Γ ψ :=
  Submodule.ext fun f ↦ and_congr_right' <| (isSiegelCuspForm_comp_reindex_iff _ ρ f).trans <|
    forall_congr' fun _ ↦ hasSiegelPhi_comp_reindex_iff_siegelOperatorVanishes

end SiegelUpperHalfSpace
