import TauCeti.Analysis.Complex.RiemannSurface.BelyiPair.Automorphism
import TauCeti.Analysis.Complex.RiemannSurface.BelyiPair.Hom

/-!
# The monodromy group of an analytic Belyi pair seen from a regular pair above it

Let `Q` be a regular analytic Belyi pair, `P` an analytic Belyi pair, and `q` a point of the fibre
of `Q` over a point `b` of `ℂ ∖ {0, 1}`. A morphism `f : Q → P` is determined by its value at `q`,
and the automorphisms of `Q` act on these morphisms by precomposition. When every point of the
fibre of `P` over `b` is such a value, the permutations of that fibre induced by the automorphisms
of `Q` are exactly the monodromy permutations of `P`. An automorphism `a` moves `q` along a loop
`γ`, since the cover of `Q` is path connected, and `f (a q) = f (γ · q) = γ · f q` because morphisms
commute with monodromy. Conversely a loop `γ` moves `q` to another point of the fibre, which is
`a q` for some automorphism `a` because `Q` is regular.

This is the topological half of the comparison between the monodromy group of a Belyi map and the
Galois group of the Galois closure of its function field
(`LeanBridge/ForMathlib/AlgebraicGeometry/Curve/Belyi/GaloisGroup.lean`).

## Main definitions

* `TauCeti.AnalyticBelyiPair.Hom.fiberApply`: the value of a morphism at a point of a fibre over
  `ℂ ∖ {0, 1}`.

## Main results

* `TauCeti.AnalyticBelyiPair.Hom.fiberApply_injective`: a morphism is determined by its value at
  one point of a fibre.
* `TauCeti.AnalyticBelyiPair.Hom.fiberApply_monodromyPerm`: morphisms commute with monodromy.
* `TauCeti.AnalyticBelyiPair.Iso.exists_smul_eq_of_isRegular`: the automorphisms of a regular pair
  act transitively on its fibres over `ℂ ∖ {0, 1}`.
* `TauCeti.AnalyticBelyiPair.mem_range_monodromyPerm_iff`: the monodromy permutations of `P` are
  the permutations induced by the automorphisms of a regular pair `Q` above it.

## References

* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, LMS Student Texts 79, Cambridge University Press, 2012, §2.8 and §4.3.
-/

open Function TauCeti RiemannSurface ThricePuncturedSphere

namespace TauCeti.AnalyticBelyiPair

variable {P Q : AnalyticBelyiPair} {b : ThricePuncturedSphere} (f : Q.Hom P)
  (q : Q.restrict ⁻¹' {b})

/-- The value of a morphism `f : Q → P` of analytic Belyi pairs at a point of the fibre of `Q` over
a point `b` of `ℂ ∖ {0, 1}`, a point of the fibre of `P` over `b`. -/
noncomputable def Hom.fiberApply : P.restrict ⁻¹' {b} :=
  fiberMap f.restrict f.restrict_comp_restrict b q

/-- The value of a morphism at a point of a fibre is its value at that point. -/
@[simp]
lemma Hom.coe_fiberApply : ((f.fiberApply q : P.β ⁻¹' Set.range toOnePoint) : P.X) = f q := by
  rw [fiberApply, fiberMap_apply_coe, coe_restrict_apply]

/-- **A morphism of analytic Belyi pairs is determined by its value at one point** of a fibre over
`ℂ ∖ {0, 1}`. -/
lemma Hom.fiberApply_injective : Injective fun f : Q.Hom P ↦ f.fiberApply q := fun f g h ↦
  eq_of_apply_eq (q : Q.β ⁻¹' Set.range toOnePoint) <| by
    simpa using congrArg (fun x : P.restrict ⁻¹' {b} ↦ ((x : P.β ⁻¹' Set.range toOnePoint) : P.X)) h

/-- If there are at least as many morphisms `Q → P` as the degree of `P`, every point of a fibre
of `P` over `ℂ ∖ {0, 1}` is the value of exactly one of them at a given point of the fibre of
`Q`. -/
lemma Hom.bijective_fiberApply (h : degree P.β ≤ Nat.card (Q.Hom P)) :
    Bijective fun f : Q.Hom P ↦ f.fiberApply q := by
  have : Finite (P.restrict ⁻¹' {b}) := (P.finite_restrict_preimage_singleton b).to_subtype
  refine (fiberApply_injective q).bijective_of_nat_card_le ?_
  rwa [Nat.card_coe_set_eq, P.ncard_restrict_preimage_singleton]

/-- **Morphisms of analytic Belyi pairs commute with monodromy** on the fibres over `ℂ ∖ {0, 1}`. -/
lemma Hom.fiberApply_monodromyPerm (γ : FundamentalGroup ThricePuncturedSphere b) :
    f.fiberApply (Q.isCoveringMap_restrict.monodromyPerm b γ q) =
      P.isCoveringMap_restrict.monodromyPerm b γ (f.fiberApply q) := by
  simpa [Hom.fiberApply] using
    Q.isCoveringMap_restrict.fiberMap_monodromy P.isCoveringMap_restrict f.restrict
      f.restrict_comp_restrict γ.asHom q

/-- Precomposing a morphism with an automorphism `a` amounts to evaluating it at the image under
`a` of the point. -/
lemma Hom.fiberApply_smul (a : Q.Iso Q) : f.fiberApply (a • q) = (f.comp a.toHom).fiberApply q :=
  Subtype.ext <| Subtype.ext <| by simp

/-- **The automorphisms of a regular analytic Belyi pair act transitively on each fibre** over
`ℂ ∖ {0, 1}`: the action is free and there are as many automorphisms as points in the fibre. -/
lemma Iso.exists_smul_eq_of_isRegular (hQ : Q.IsRegular) (q' : Q.restrict ⁻¹' {b}) :
    ∃ a : Q.Iso Q, a • q = q' := by
  have : Finite (Q.restrict ⁻¹' {b}) := (Q.finite_restrict_preimage_singleton b).to_subtype
  refine (Injective.bijective_of_nat_card_le (fun a a' h ↦ IsCancelSMul.right_cancel a a' q h)
    ?_).surjective q'
  rw [Nat.card_coe_set_eq, Q.ncard_restrict_preimage_singleton]
  exact (AnalyticBelyiPair.isRegular_iff.mp hQ).ge

/-- **The monodromy permutations of an analytic Belyi pair `P` are the permutations induced by the
automorphisms of a regular pair `Q` above it.** Fix a point `q` of the fibre of `Q` over `b`, and
assume that there are `deg P` morphisms `Q → P`, so that every point of the fibre of `P` is the
value at `q` of exactly one of them. A permutation `σ` of the fibre of `P` is a monodromy
permutation exactly when some automorphism `a` of `Q` satisfies `f (a q) = σ (f q)` for every
morphism `f : Q → P`. -/
lemma mem_range_monodromyPerm_iff (hQ : Q.IsRegular) (h : Nat.card (Q.Hom P) = degree P.β)
    {σ : Equiv.Perm (P.restrict ⁻¹' {b})} : σ ∈ (P.isCoveringMap_restrict.monodromyPerm b).range ↔
      ∃ a : Q.Iso Q, ∀ f : Q.Hom P, (f.comp a.toHom).fiberApply q = σ (f.fiberApply q) := by
  constructor
  · rintro ⟨γ, rfl⟩
    rcases Iso.exists_smul_eq_of_isRegular q hQ (Q.isCoveringMap_restrict.monodromyPerm b γ q) with
      ⟨a, ha⟩
    exact ⟨a, fun f ↦ by rw [← Hom.fiberApply_smul, ha, Hom.fiberApply_monodromyPerm]⟩
  · rintro ⟨a, ha⟩
    rcases Q.isCoveringMap_restrict.exists_monodromy_eq q (a • q) with ⟨γ, hγ⟩
    refine ⟨γ, Equiv.ext fun x ↦ ?_⟩
    rcases (Hom.bijective_fiberApply q h.ge).surjective x with ⟨f, rfl⟩
    rw [← ha, ← Hom.fiberApply_smul, ← hγ, ← IsCoveringMap.coe_monodromyPerm,
      Hom.fiberApply_monodromyPerm]

end TauCeti.AnalyticBelyiPair
