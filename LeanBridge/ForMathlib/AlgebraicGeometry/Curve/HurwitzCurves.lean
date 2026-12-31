import LeanBridge.ForMathlib.Analysis.Complex.RiemannSurface.FunctionFieldGenus
import LeanBridge.ForMathlib.GroupTheory.SpecificGroups.HurwitzGroups
import LeanBridge.ForMathlib.GroupTheory.TriangleGroup.FiniteQuotients
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FilledCover.AnalyticBelyiPair.Invariants
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FilledCover.Genus
import TauCeti.Analysis.Complex.RiemannSurface.BelyiPair.Algebraization
import TauCeti.FieldTheory.FunctionField.Automorphism.HigherGenus
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound
import TauCeti.GroupTheory.TriangleGroup.CosetTriple

/-!
# Curves attaining Hurwitz's bound

By Hurwitz's theorem, a curve of genus `g ≥ 2` over `ℂ` has at most `84 (g - 1)` automorphisms
(`TauCeti.card_algEquiv_le_eighty_four_mul_genus_sub_one_of_charZero`, for its function field). This
file proves that the bound is attained for infinitely many genera `g`, among them `3` and `7`.

Let `N ≠ Δ(2, 3, 7)` be a normal subgroup of finite index `n` of the triangle group
`Δ(2, 3, 7) = ⟨x, y, z | x², y³, z⁷, zyx⟩`. The action of `Δ(2, 3, 7)` on the cosets of `N` is a
regular permutation triple of some genus `g` with `n = 84 (g - 1)`
(`LeanBridge.TriangleGroup.eq_eighty_four_mul_genus_cosetTriple_sub_one`). By Riemann's existence
theorem (`TauCeti.AnalyticBelyiPair.isoClassEquivConnectedIsoClass`) it is the monodromy of a Belyi
map `β : X → ℙ¹(ℂ)` of degree `n` on a compact Riemann surface `X` of genus `g`, whose automorphisms
over `ℙ¹(ℂ)` form a group isomorphic to `Δ(2, 3, 7) / N`
(`TauCeti.TriangleGroup.automorphismGroupMulEquivQuotientKer`). These are the automorphisms of the
field `M(X)` of meromorphic functions on `X` over `ℂ(t)`
(`TauCeti.AnalyticBelyiPair.isoMulEquivAlgEquiv`), so `M(X)`, a function field of genus `g` over `ℂ`
(`RiemannSurface.genus_meromorphicFunction`), has at least `n` automorphisms over `ℂ`. By Hurwitz's
bound it has no others, so its automorphism group over `ℂ` is isomorphic to `Δ(2, 3, 7) / N`.

The triangle group `Δ(2, 3, 7)` has normal subgroups of arbitrarily large finite index
(`LeanBridge.TriangleGroup.exists_normal_lt_index`, from Mal'cev's theorem), which gives infinitely
many genera. In the same way a surjective homomorphism from `Δ(2, 3, 7)` onto a nontrivial finite
group `G` gives a function field whose automorphism group is isomorphic to `G`, so the quotients
`PSL(2, 7)` of order `168` and `SL(2, 8) = PSL(2, 8)` of order `504` give the genera `3` and `7`,
those of Klein's quartic and of the Fricke–Macbeath curve. That the function fields found are those
of these two curves, the only curves of their genera attaining the bound, is not proved here.

## Main results

* `LeanBridge.TriangleGroup.exists_natCard_algEquiv_eq_index`: a normal subgroup `N ≠ Δ(2, 3, 7)` of
  finite index `n` gives a function field over `ℂ` of genus `g` with `n = 84 (g - 1)`, whose
  automorphism group is isomorphic to `Δ(2, 3, 7) / N`.
* `LeanBridge.TriangleGroup.exists_natCard_algEquiv_eq_natCard`: so does a surjective homomorphism
  from `Δ(2, 3, 7)` onto a nontrivial finite group `G`, with automorphism group isomorphic to `G`.
* `LeanBridge.infinite_setOfPred_natCard_algEquiv_eq_eighty_four_mul_genus_sub_one`: Hurwitz's bound
  is attained for infinitely many genera.
* `LeanBridge.exists_genus_eq_three_natCard_algEquiv_eq`: it is attained in genus `3`, with
  automorphism group `PSL(2, 7)`.
* `LeanBridge.exists_genus_eq_seven_natCard_algEquiv_eq`: it is attained in genus `7`, with
  automorphism group `SL(2, 8)`.

## References

* A. Hurwitz, *Über algebraische Gebilde mit eindeutigen Transformationen in sich*, Math. Ann. 41
  (1893), 403–442.
* A. M. Macbeath, *On a theorem of Hurwitz*, Proc. Glasgow Math. Assoc. 5 (1961), 90–96.
* A. M. Macbeath, *On a curve of genus 7*, Proc. London Math. Soc. (3) 15 (1965), 527–542.
-/

open Matrix QuotientGroup TauCeti RiemannSurface

open scoped MatrixGroups

namespace LeanBridge.TriangleGroup

variable {N : Subgroup (TriangleGroup 2 3 7)} [N.Normal]

/-- **The curves of the finite quotients of `Δ(2, 3, 7)`**: let `N ≠ Δ(2, 3, 7)` be a normal
subgroup of finite index `n` of the triangle group `Δ(2, 3, 7)`. Some function field over `ℂ`, of
genus `g` with `n = 84 (g - 1)`, has exactly `n` automorphisms over `ℂ`, and they form a group
isomorphic to `Δ(2, 3, 7) / N`. By Riemann's existence theorem, it is the field of meromorphic
functions of a Galois cover of `ℙ¹(ℂ)` with group `Δ(2, 3, 7) / N`, branched over `0`, `1` and `∞`
with ramification indices `2`, `3` and `7`. -/
lemma exists_natCard_algEquiv_eq_index [N.FiniteIndex] (hN : N ≠ ⊤) : ∃ (F : Type) (_ : Field F)
    (_ : Algebra ℂ F), IsFunctionField ℂ F ∧ N.index = 84 * (genus ℂ F - 1) ∧
      Nat.card (F ≃ₐ[ℂ] F) = N.index ∧ Nonempty ((F ≃ₐ[ℂ] F) ≃* TriangleGroup 2 3 7 ⧸ N) := by
  let e : TriangleGroup 2 3 7 ⧸ N ≃ Fin N.index := Finite.equivFin _
  let C : ConnectedIsoClass N.index := .mk (TriangleGroup.cosetConnectedTriple N e)
  rcases Quotient.exists_rep ((AnalyticBelyiPair.isoClassEquivConnectedIsoClass _).symm C) with
    ⟨P, hP⟩
  have hC : AnalyticBelyiPair.isoClassEquivConnectedIsoClass _ ⟦P⟧ = C := by
    rw [hP, Equiv.apply_symm_apply]
  have hg : genus ℂ (MeromorphicFunction P.val.X) = (TriangleGroup.cosetTriple N e).genus := by
    rw [genus_meromorphicFunction, ← AnalyticBelyiPair.isoClassGenus_mk P,
      ← AnalyticBelyiPair.genus_isoClassEquivConnectedIsoClass, hC, ConnectedIsoClass.genus_mk,
      TriangleGroup.coe_cosetConnectedTriple]
  have hn : Nat.card (P.val.Iso P.val) = N.index := by
    rw [← AnalyticBelyiPair.isoClassNatCardAut_mk P,
      ← AnalyticBelyiPair.automorphismOrder_isoClassEquivConnectedIsoClass, hC,
      ← ConnectedIsoClass.isRegular_iff_automorphismOrder, ConnectedIsoClass.isRegular_mk,
      TriangleGroup.coe_cosetConnectedTriple, TriangleGroup.isRegular_cosetTriple_iff]
    infer_instance
  have h84 : N.index = 84 * (genus ℂ (MeromorphicFunction P.val.X) - 1) :=
    hg ▸ eq_eighty_four_mul_genus_cosetTriple_sub_one hN e
  have hg₂ : 2 ≤ genus ℂ (MeromorphicFunction P.val.X) := by
    have : N.index ≠ 0 := N.index_ne_zero_of_finite
    omega
  have hF : IsFunctionField ℂ (MeromorphicFunction P.val.X) := MeromorphicFunction.isFunctionField
  have : Finite (MeromorphicFunction P.val.X ≃ₐ[ℂ] MeromorphicFunction P.val.X) :=
    finite_algEquiv_of_two_le_genus hF isIntegrallyClosedIn_of_isAlgClosed
      (fun _ ↦ Nat.cast_injective.injOn) hg₂
  rcases (P.val.nonempty_restrict_preimage_singleton_equiv ThricePuncturedSphere.basePt).map
    (·.trans (finCongr P.property)) with ⟨ν⟩
  let t : PermutationTriple N.index := P.val.isCoveringMap_restrict.monodromyTriple ν
  have ht : t.Equivalent (TriangleGroup.cosetTriple N e) :=
    ConnectedIsoClass.mk_eq_mk_iff_equivalent.mp
      ((AnalyticBelyiPair.isoClassEquivConnectedIsoClass_mk P ν).symm.trans hC)
  have hd : t.HasDividingOrders 2 3 7 :=
    ht.hasDividingOrders_iff.mpr (TriangleGroup.hasDividingOrders_cosetTriple N e)
  have hker : (TriangleGroup.toPerm t hd.1 hd.2.1 hd.2.2).ker = N :=
    (TriangleGroup.ker_toPerm_eq_of_equivalent ht _ _ _ (TriangleGroup.cosetTriple_σ0_pow N e)
      (TriangleGroup.cosetTriple_σ1_pow N e) (TriangleGroup.cosetTriple_σinf_pow N e)).trans
      (TriangleGroup.ker_toPerm_cosetTriple_of_normal N e)
  let ψ : (P.val.toAlgebraicBelyiPair ≃ₐ[RatFunc ℂ] P.val.toAlgebraicBelyiPair) →*
      MeromorphicFunction P.val.X ≃ₐ[ℂ] MeromorphicFunction P.val.X :=
    (AlgEquiv.autCongr P.val.toAlgebraicBelyiPairEquiv).toMonoidHom.comp
      (AlgEquiv.restrictScalarsHom ℂ)
  have hψ : Function.Bijective ψ :=
    ((AlgEquiv.autCongr _).injective.comp
      (AlgEquiv.restrictScalarsHom_injective ℂ)).bijective_of_nat_card_le <|
      (card_algEquiv_le_eighty_four_mul_genus_sub_one_of_charZero hF
        isIntegrallyClosedIn_of_isAlgClosed hg₂).trans_eq <| h84.symm.trans <| hn.symm.trans <|
        Nat.card_congr AnalyticBelyiPair.isoEquivAlgEquiv
  let χ :
      (MeromorphicFunction P.val.X ≃ₐ[ℂ] MeromorphicFunction P.val.X) ≃* TriangleGroup 2 3 7 ⧸ N :=
    (MulEquiv.ofBijective ψ hψ).symm.trans <| (MulEquiv.unop <|
      P.val.isoMulEquivAlgEquiv.symm.trans <| (P.val.isoMulEquivAutomorphismGroup ν).trans <|
        TriangleGroup.automorphismGroupMulEquivQuotientKer t _ _ _
          ((AnalyticBelyiPair.isRegular_monodromyTriple_iff_natCard_iso ν).mpr hn)).trans <|
      quotientMulEquivOfEq hker
  exact ⟨_, inferInstance, inferInstance, hF, h84, Nat.card_congr χ.toEquiv, ⟨χ⟩⟩

/-- **The curves of the Hurwitz groups**: let `f : Δ(2, 3, 7) →* G` be a surjective homomorphism
onto a nontrivial finite group `G`, a *Hurwitz group*. Some function field over `ℂ`, of genus `g`
with `|G| = 84 (g - 1)`, has exactly `|G|` automorphisms over `ℂ`, and they form a group isomorphic
to `G`. -/
lemma exists_natCard_algEquiv_eq_natCard {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {f : TriangleGroup 2 3 7 →* G} (hf : Function.Surjective f) : ∃ (F : Type) (_ : Field F)
    (_ : Algebra ℂ F), IsFunctionField ℂ F ∧ Nat.card G = 84 * (genus ℂ F - 1) ∧
      Nat.card (F ≃ₐ[ℂ] F) = Nat.card G ∧ Nonempty ((F ≃ₐ[ℂ] F) ≃* G) := by
  have h : f.ker.index = Nat.card G := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top]
  have : f.ker.FiniteIndex := ⟨h ▸ Nat.card_pos.ne'⟩
  have hker : f.ker ≠ ⊤ := fun hN ↦ Finite.one_lt_card.ne <| by rw [← h, hN, Subgroup.index_top]
  rcases exists_natCard_algEquiv_eq_index hker with ⟨F, _, _, hF, hg, hn, ⟨χ⟩⟩
  exact ⟨F, _, _, hF, h.symm.trans hg, hn.trans h, ⟨χ.trans (quotientKerEquivOfSurjective f hf)⟩⟩

end LeanBridge.TriangleGroup

namespace LeanBridge

/-- **Hurwitz's bound is attained for infinitely many genera** (LMFDB
`curve.highergenus.hurwitz_bound`): for infinitely many `g ≥ 2`, some function field of genus `g`
over `ℂ` has exactly `84 (g - 1)` automorphisms over `ℂ`, the bound of Hurwitz's theorem
(`TauCeti.card_algEquiv_le_eighty_four_mul_genus_sub_one_of_charZero`). Indeed the triangle group
`Δ(2, 3, 7)` has normal subgroups of arbitrarily large finite index, by Mal'cev's theorem. -/
lemma infinite_setOfPred_natCard_algEquiv_eq_eighty_four_mul_genus_sub_one : {g : ℕ | 2 ≤ g ∧
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F), IsFunctionField ℂ F ∧ genus ℂ F = g ∧ Nat.card
    (F ≃ₐ[ℂ] F) = 84 * (g - 1)}.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
  rcases TriangleGroup.exists_normal_lt_index (a := 2) (b := 3) (c := 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (84 * M + 1) with ⟨N, hN, hlt⟩
  have : N.FiniteIndex := ⟨by omega⟩
  rcases TriangleGroup.exists_natCard_algEquiv_eq_index (N := N)
    (fun h ↦ by rw [h, Subgroup.index_top] at hlt; omega) with ⟨F, _, _, hF, hg, hn, -⟩
  have hle : genus ℂ F ≤ M := hM ⟨by omega, F, _, _, hF, rfl, hn.trans hg⟩
  omega

/-- **Hurwitz's bound is attained in genus `3`** (LMFDB `curve.highergenus.hurwitz_bound`): some
function field of genus `3` over `ℂ` has exactly `168 = 84 (3 - 1)` automorphisms over `ℂ`, and they
form a group isomorphic to `PSL(2, 7)`, as for Klein's quartic `x³y + y³z + z³x = 0`. That it is the
function field of Klein's quartic is not proved here. -/
lemma exists_genus_eq_three_natCard_algEquiv_eq : ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F),
    IsFunctionField ℂ F ∧ genus ℂ F = 3 ∧ Nat.card (F ≃ₐ[ℂ] F) = 168 ∧
      Nonempty ((F ≃ₐ[ℂ] F) ≃* PSL(2, ZMod 7)) := by
  have h : Nat.card PSL(2, ZMod 7) = 168 := ProjectiveSpecialLinearGroup.card_two_zmod_seven
  have : Nontrivial PSL(2, ZMod 7) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rcases TriangleGroup.exists_natCard_algEquiv_eq_natCard
    ProjectiveSpecialLinearGroup.surjective_hurwitzHomZModSeven with ⟨F, _, _, hF, hg, hn, hG⟩
  exact ⟨F, _, _, hF, by omega, hn.trans h, hG⟩

/-- **Hurwitz's bound is attained in genus `7`** (LMFDB `curve.highergenus.hurwitz_bound`): some
function field of genus `7` over `ℂ` has exactly `504 = 84 (7 - 1)` automorphisms over `ℂ`, and they
form a group isomorphic to `SL(2, 8) = PSL(2, 8)` (its centre is trivial), as for the
Fricke–Macbeath curve. That it is the function field of the Fricke–Macbeath curve is not proved
here. -/
lemma exists_genus_eq_seven_natCard_algEquiv_eq : ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F),
    IsFunctionField ℂ F ∧ genus ℂ F = 7 ∧ Nat.card (F ≃ₐ[ℂ] F) = 504 ∧
      Nonempty ((F ≃ₐ[ℂ] F) ≃* SL(2, GaloisField 2 3)) := by
  have h₈ : Nat.card (GaloisField 2 3) = 8 := GaloisField.card 2 3 (by norm_num)
  have h₇ : Nat.card (GaloisField 2 3)ˣ = 7 := by rw [Nat.card_units, h₈]
  have : Nontrivial (GaloisField 2 3)ˣ := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rcases exists_ne (1 : (GaloisField 2 3)ˣ) with ⟨ζ, hζ⟩
  have hζ₇ : (ζ : GaloisField 2 3) ^ 7 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← h₇, pow_card_eq_one', Units.val_one]
  have h : Nat.card SL(2, GaloisField 2 3) = 504 :=
    SpecialLinearGroup.card_two_of_natCard_eq_eight h₈
  have : Nontrivial SL(2, GaloisField 2 3) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rcases TriangleGroup.exists_natCard_algEquiv_eq_natCard
    (SpecialLinearGroup.surjective_hurwitzHom hζ₇ (Units.val_eq_one.not.mpr hζ) h₈) with
    ⟨F, _, _, hF, hg, hn, hG⟩
  exact ⟨F, _, _, hF, by omega, hn.trans h, hG⟩

end LeanBridge
