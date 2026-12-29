import Mathlib.NumberTheory.ModularForms.Basic

/-!
# Division of modular forms by a nowhere vanishing form

Let `Γ` be a subgroup of `SL(2, ℤ)`, and let `D` be a modular form of weight `w_D` on `Γ` that
vanishes nowhere on `ℍ`, such as an eta quotient. A modular form `f` of weight `w` on `Γ` is `D^j`
times a modular form of weight `w - j w_D` on `Γ` as soon as `f ∣_w σ = O((D ∣_{w_D} σ)^j)` at `i∞`
for every `σ ∈ SL(2, ℤ)`: the quotient `f / D^j` is holomorphic, invariant under `Γ` in weight
`w - j w_D`, and bounded at every cusp. This generalises Tau Ceti's division by the discriminant
(`ModularForm.mem_range_mulDiscriminant_iff`), the case `D = Δ` and `j = 1`.

## Main definitions

* `ModularForm.divPow`: the quotient `f / D^j` as a modular form of weight `w - j w_D`. As a
  function it is `f / D^j`, and `D^j` times it is `f`.
-/

open Asymptotics UpperHalfPlane

open scoped MatrixGroups

namespace ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {w wD : ℤ} {j : ℕ} {f : ModularForm Γ w}
    {D : ModularForm Γ wD} {hΓ : Γ ≤ 𝒮ℒ} {hD : ∀ τ, D τ ≠ 0}
    {hf : ∀ σ : SL(2, ℤ), (⇑f ∣[w] σ) =O[atImInfty] fun τ ↦ (⇑D ∣[wD] σ) τ ^ j}

variable (hΓ hD hf) in
/-- **Division by a power of a nowhere vanishing form**: if `Γ ≤ SL(2, ℤ)`, `D` vanishes nowhere,
and `f ∣_w σ = O((D ∣_{w_D} σ)^j)` at `i∞` for every `σ ∈ SL(2, ℤ)`, then `f / D^j` is a modular
form of weight `w - j w_D` on `Γ`. -/
noncomputable def divPow : ModularForm Γ (w - j * wD) where
  toFun := ⇑f / ⇑D ^ j
  slash_action_eq' γ hγ := by
    rcases hΓ hγ with ⟨γ, rfl⟩
    have hfγ : ⇑f ∣[w] γ = ⇑f := SlashInvariantFormClass.slash_action_eq f _ hγ
    have hDγ : ⇑D ∣[wD] γ = ⇑D := SlashInvariantFormClass.slash_action_eq D _ hγ
    exact (div_slash_SL2 w (j * wD) γ f (⇑D ^ j)).trans (by rw [pow_slash_SL2, hfγ, hDγ])
  holo' := f.holo'.div (D.holo'.pow j) fun τ ↦ pow_ne_zero j (hD τ)
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono hΓ)).mpr fun σ _ ↦ by
    rw [div_slash_SL2, pow_slash_SL2, IsBoundedAtImInfty, Filter.BoundedAtFilter]
    exact (div_isBoundedUnder_of_isBigO (hf σ)).isBigO_one ℝ

/-- The quotient `f / D^j`, as a function. -/
@[simp]
lemma coe_divPow : ⇑(divPow hΓ hD hf) = ⇑f / ⇑D ^ j :=
  rfl

/-- The product of `D^j` and the quotient `f / D^j` is `f`. -/
lemma pow_mul_divPow : ⇑D ^ j * ⇑(divPow hΓ hD hf) = ⇑f :=
  funext fun τ ↦ mul_div_cancel₀ (f τ) (pow_ne_zero j (hD τ))

end ModularForm
