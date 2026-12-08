import LeanBridge.ForMathlib.MeasureTheory.Group.FundamentalDomainUnfolding
import TauCeti.MeasureTheory.Group.FundamentalDomain

/-!
# Integrals over fundamental domains of a subgroup

Let a countable group `G` act measurably on `X`, preserving a measure `μ`, let `Γ' ≤ Γ` be
subgroups of `G`, and let `D` and `D'` be fundamental domains for `Γ` and `Γ'`. For a
`Γ`-invariant function `φ` integrable on `D'`, `∫_{D'} φ dμ = [Γ : Γ'] ∫_D φ dμ`, with Mathlib's
relative index `Subgroup.relIndex` (`0` when the index is infinite): the translates of `D` by a
right transversal of `Γ'` in `Γ` tile a fundamental domain for `Γ'` (Tau Ceti's
`MeasureTheory.IsFundamentalDomain.subgroup_iUnion_out_inv_smul`), on which `φ` takes the same
values as on `D`, and two fundamental domains for `Γ'` give the same integral of `φ`.

## Main results

* `MeasureTheory.IsFundamentalDomain.setIntegral_eq_relIndex_nsmul`:
  `∫_{D'} φ dμ = [Γ : Γ'] ∫_D φ dμ`.
-/

open scoped Pointwise

namespace MeasureTheory.IsFundamentalDomain

variable {G X E : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
    [MeasurableConstSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Γ Γ' : Subgroup G} {D D' : Set X} {φ : X → E}

/-- **The integral over a fundamental domain of a subgroup**: if `Γ' ≤ Γ`, `D` and `D'` are
fundamental domains for `Γ` and `Γ'`, and `φ` is `Γ`-invariant and integrable on `D'`, then
`∫_{D'} φ dμ = [Γ : Γ'] ∫_D φ dμ`, with the relative index `Subgroup.relIndex` (`0` when the index
is infinite). -/
lemma setIntegral_eq_relIndex_nsmul (hle : Γ' ≤ Γ) (hD : IsFundamentalDomain Γ D μ)
    (hD' : IsFundamentalDomain Γ' D' μ) (hφ : ∀ (g : Γ) (x : X), φ (g • x) = φ x)
    (hφD' : IntegrableOn φ D' μ) : ∫ x in D', φ x ∂μ = Γ'.relIndex Γ • ∫ x in D, φ x ∂μ := by
  have hT :
      IsFundamentalDomain (Γ'.subgroupOf Γ) (⋃ q : Γ ⧸ Γ'.subgroupOf Γ, (q.out : Γ)⁻¹ • D) μ :=
    hD.subgroup_iUnion_out_inv_smul (Γ'.subgroupOf Γ)
  have hT' : IsFundamentalDomain (Γ' ⊓ Γ : Subgroup G)
      (⋃ q : Γ ⧸ Γ'.subgroupOf Γ, (q.out : Γ)⁻¹ • D) μ :=
    isFundamentalDomain_subgroupOf_iff.1 hT
  rw [inf_of_le_left hle] at hT'
  have hφ' (g : Γ') (x : X) : φ (g • x) = φ x :=
    hφ ⟨g, hle g.2⟩ x
  have hr : Function.Bijective fun q : Γ ⧸ Γ'.subgroupOf Γ ↦
      (QuotientGroup.mk ((q.out : Γ)⁻¹)⁻¹ : Γ ⧸ Γ'.subgroupOf Γ) := by
    simp only [inv_inv, QuotientGroup.out_eq']
    exact Function.bijective_id
  rw [hD'.setIntegral_eq hT' hφ', ← hD.setIntegral_tsum_smul_eq hT hr (fun h ↦ hφ h)
    ((hD'.integrableOn_iff hT' hφ').mp hφD')]
  simp only [hφ, tsum_const, ← Nat.cast_smul_eq_nsmul ℝ, integral_smul]
  rfl

end MeasureTheory.IsFundamentalDomain
