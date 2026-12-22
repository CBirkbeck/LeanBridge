import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.GeneratingTuple
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.HurwitzCurves
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.SignatureRiemannHurwitz
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.StandardGeneratorsGenusZero
import LeanBridge.ForMathlib.GroupTheory.SpecificGroups.PSL27Classes

/-!
# The genus `3` Hurwitz surface and the actions of `PSL(2, 7)` on it

The group `PSL(2, 7)` of order `168 = 84 (3 - 1)` is a quotient of the triangle group
`Δ(2, 3, 7)` (`Matrix.ProjectiveSpecialLinearGroup.surjective_hurwitzHomZModSeven`). By Riemann's
existence theorem (`TauCeti.AnalyticBelyiPair.isoClassEquivConnectedIsoClass`), the action of
`Δ(2, 3, 7)` on the cosets of the kernel `N` is the monodromy of a Belyi map `β : X → ℙ¹(ℂ)` on a
compact connected Riemann surface `X`, of genus `3` by the Riemann–Hurwitz formula, whose
automorphisms over `ℙ¹(ℂ)` form a group isomorphic to `Δ(2, 3, 7) / N ≃ PSL(2, 7)`
(`TauCeti.TriangleGroup.automorphismGroupMulEquivQuotientKer`).

Every biholomorphism of `X` is one of these automorphisms: they are `168` biholomorphisms, and the
group of all biholomorphisms of `X` embeds into the group of automorphisms of the field `M(X)` of
meromorphic functions on `X`, by pulling functions back, since meromorphic functions separate the
points of `X`. That group has at most `84 (3 - 1) = 168` elements, by Hurwitz's bound
(`TauCeti.card_algEquiv_le_eighty_four_mul_genus_sub_one_of_charZero`). So the group of
biholomorphisms of `X` is isomorphic to `PSL(2, 7)`, and so is the group of automorphisms of
`M(X)` over `ℂ`. The signature of the action of the biholomorphisms on `X` is `[0; 2, 3, 7]`
(`MulAction.natCard_eq_eighty_four_mul_genus_sub_one_iff`).

The actions of `PSL(2, 7)` as a Hurwitz group in genus `3` have exactly two refined passports
(LMFDB `curve.highergenus.aut.refinedpassport`). The entries of a generating vector have orders
`2`, `3` and `7`, the periods of the signature. In `PSL(2, 7)` the elements of order `2` form one
conjugacy class, those of order `3` another, and those of order `7` two classes, exchanged by
inversion and by the outer automorphism of conjugation by `diag(-1, 1)`
(`LeanBridge.ForMathlib.GroupTheory.SpecificGroups.PSL27Classes`). So the passport is determined by
the class of the entry of order `7`. The action of `PSL(2, 7)` on `X` gives one of the two
passports, and its twist by the outer automorphism gives the other.

That `X` is Klein's quartic `x³y + y³z + z³x = 0`, the only compact Riemann surface of genus `3`
with `168` automorphisms, is not proved here.

## Main definitions

* `LeanBridge.HurwitzGenusThree.belyiPair`: the Belyi pair of the quotient `PSL(2, 7)` of
  `Δ(2, 3, 7)`.
* `LeanBridge.HurwitzGenusThree.Surface`: its compact connected Riemann surface.
* `LeanBridge.HurwitzGenusThree.hurwitzPassports` (LMFDB `dq.curve.highergenus.aut.label`): the
  refined passports of the actions of `PSL(2, 7)` as a Hurwitz group in genus `3`.

## Main results

* `LeanBridge.HurwitzGenusThree.genus_eq_three`: the surface has genus `3`.
* `LeanBridge.HurwitzGenusThree.natCard_diff`: it has `168` biholomorphisms.
* `LeanBridge.HurwitzGenusThree.nonempty_mulEquiv_diff`: they form a group isomorphic to
  `PSL(2, 7)`.
* `LeanBridge.HurwitzGenusThree.bijective_comapHom`: they are the automorphisms of the field of
  meromorphic functions over `ℂ`, by pulling back.
* `LeanBridge.HurwitzGenusThree.h_quotientSignature`,
  `LeanBridge.HurwitzGenusThree.periods_quotientSignature`: the signature of their action is
  `[0; 2, 3, 7]`.
* `LeanBridge.HurwitzGenusThree.ncard_hurwitzPassports` (LMFDB `dq.curve.highergenus.aut.label`):
  `PSL(2, 7)` acts in exactly two ways as a Hurwitz group in genus `3`, up to refined passports.

## References

* A. Hurwitz, *Über algebraische Gebilde mit eindeutigen Transformationen in sich*, Math. Ann. 41
  (1893), 403–442.
* F. Klein, *Ueber die Transformation siebenter Ordnung der elliptischen Functionen*, Math. Ann. 14
  (1878), 428–471.
-/

open List Matrix ProjectiveSpecialLinearGroup MulAction QuotientGroup TauCeti RiemannSurface

open scoped MatrixGroups Manifold

namespace LeanBridge.HurwitzGenusThree

private lemma index_ker : hurwitzHomZModSeven.ker.index = 168 := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr surjective_hurwitzHomZModSeven,
    Subgroup.card_top, card_two_zmod_seven]

private lemma ker_ne_top : hurwitzHomZModSeven.ker ≠ ⊤ :=
  fun h ↦ by simpa [h] using index_ker

/-- A numbering of the cosets of the kernel of `hurwitzHomZModSeven : Δ(2, 3, 7) →* PSL(2, 7)`. -/
private noncomputable def cosetEquiv :
    TriangleGroup 2 3 7 ⧸ hurwitzHomZModSeven.ker ≃ Fin hurwitzHomZModSeven.ker.index :=
  Finite.equivFin _

/-- **The Belyi pair of the Hurwitz group `PSL(2, 7)`**: a Belyi map `β : X → ℙ¹(ℂ)` on a compact
connected Riemann surface `X`, whose monodromy is the action of `Δ(2, 3, 7)` on the cosets of the
kernel of `hurwitzHomZModSeven : Δ(2, 3, 7) →* PSL(2, 7)`. By Riemann's existence theorem it is
unique up to isomorphism. -/
noncomputable def belyiPair :
    {P : AnalyticBelyiPair.{0} // degree P.β = hurwitzHomZModSeven.ker.index} :=
  ((AnalyticBelyiPair.isoClassEquivConnectedIsoClass _).symm
    (.mk (TriangleGroup.cosetConnectedTriple _ cosetEquiv))).out

/-- **The genus `3` Hurwitz surface**, the compact connected Riemann surface of
`LeanBridge.HurwitzGenusThree.belyiPair`. -/
abbrev Surface : Type :=
  belyiPair.val.X

private lemma isoClassEquivConnectedIsoClass_belyiPair :
    AnalyticBelyiPair.isoClassEquivConnectedIsoClass _ ⟦belyiPair⟧ =
      .mk (TriangleGroup.cosetConnectedTriple _ cosetEquiv) := by
  rw [belyiPair, Quotient.out_eq, Equiv.apply_symm_apply]

private lemma genus_eq_genus_cosetTriple :
    RiemannSurface.genus Surface = (TriangleGroup.cosetTriple _ cosetEquiv).genus := by
  rw [← AnalyticBelyiPair.isoClassGenus_mk belyiPair,
    ← AnalyticBelyiPair.genus_isoClassEquivConnectedIsoClass,
    isoClassEquivConnectedIsoClass_belyiPair, ConnectedIsoClass.genus_mk,
    TriangleGroup.coe_cosetConnectedTriple]

/-- **The genus `3` Hurwitz surface has genus `3`**, by the Riemann–Hurwitz formula
`168 = 84 (g - 1)` for the action of `Δ(2, 3, 7)` on the cosets of the kernel of
`hurwitzHomZModSeven`. -/
lemma genus_eq_three : RiemannSurface.genus Surface = 3 := by
  have h : 168 = 84 * (RiemannSurface.genus Surface - 1) := by
    rw [← index_ker, genus_eq_genus_cosetTriple]
    exact TriangleGroup.eq_eighty_four_mul_genus_cosetTriple_sub_one ker_ne_top cosetEquiv
  omega

private lemma natCard_iso : Nat.card (belyiPair.val.Iso belyiPair.val) = 168 := by
  rw [← index_ker, ← AnalyticBelyiPair.isoClassNatCardAut_mk belyiPair,
    ← AnalyticBelyiPair.automorphismOrder_isoClassEquivConnectedIsoClass,
    isoClassEquivConnectedIsoClass_belyiPair, ← ConnectedIsoClass.isRegular_iff_automorphismOrder,
    ConnectedIsoClass.isRegular_mk, TriangleGroup.coe_cosetConnectedTriple,
    TriangleGroup.isRegular_cosetTriple_iff]
  infer_instance

private lemma nonempty_mulEquiv_iso :
    Nonempty (belyiPair.val.Iso belyiPair.val ≃* PSL(2, ZMod 7)ᵐᵒᵖ) := by
  rcases (belyiPair.val.nonempty_restrict_preimage_singleton_equiv ThricePuncturedSphere.basePt).map
    (·.trans (finCongr belyiPair.property)) with ⟨ν⟩
  let t : PermutationTriple hurwitzHomZModSeven.ker.index :=
    belyiPair.val.isCoveringMap_restrict.monodromyTriple ν
  have ht : t.Equivalent (TriangleGroup.cosetTriple _ cosetEquiv) :=
    ConnectedIsoClass.mk_eq_mk_iff_equivalent.mp
      ((AnalyticBelyiPair.isoClassEquivConnectedIsoClass_mk belyiPair ν).symm.trans
        isoClassEquivConnectedIsoClass_belyiPair)
  have hd : t.HasDividingOrders 2 3 7 :=
    ht.hasDividingOrders_iff.mpr (TriangleGroup.hasDividingOrders_cosetTriple _ cosetEquiv)
  have hker : (TriangleGroup.toPerm t hd.1 hd.2.1 hd.2.2).ker = hurwitzHomZModSeven.ker :=
    (TriangleGroup.ker_toPerm_eq_of_equivalent ht _ _ _ (TriangleGroup.cosetTriple_σ0_pow _ _)
      (TriangleGroup.cosetTriple_σ1_pow _ _) (TriangleGroup.cosetTriple_σinf_pow _ _)).trans
      (TriangleGroup.ker_toPerm_cosetTriple_of_normal _ cosetEquiv)
  exact ⟨(belyiPair.val.isoMulEquivAutomorphismGroup ν).trans <|
    (TriangleGroup.automorphismGroupMulEquivQuotientKer t _ _ _
      ((AnalyticBelyiPair.isRegular_monodromyTriple_iff_natCard_iso ν).mpr
        (natCard_iso.trans index_ker.symm))).trans <|
    MulEquiv.op <| (quotientMulEquivOfEq hker).trans <|
      quotientKerEquivOfSurjective _ surjective_hurwitzHomZModSeven⟩

/-- The biholomorphism of `X` of an automorphism of the Belyi pair. -/
private noncomputable def isoToDiff : belyiPair.val.Iso belyiPair.val →* Diff 𝓘(ℂ) Surface 1 where
  toFun e := Diff.ofLE (by simp) e.toDiffeomorph
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma injective_isoToDiff : Function.Injective isoToDiff :=
  fun _ _ h ↦ DFunLike.ext _ _ fun x ↦ DFunLike.congr_fun h x

private lemma exists_apply_ne (f : Diff 𝓘(ℂ) Surface 1) : ∃ x₁ x₂, f x₁ ≠ f x₂ := by
  rcases belyiPair.val.β.nonconstant with ⟨x₁, x₂, h⟩
  exact ⟨x₁, x₂, f.injective.ne fun h' ↦ h (h' ▸ rfl)⟩

/-- The pullback of meromorphic functions along a biholomorphism `f` of `X`, `g ↦ g ∘ f`. -/
private noncomputable def comapAlgEquiv (f : Diff 𝓘(ℂ) Surface 1) :
    MeromorphicFunction Surface ≃ₐ[ℂ] MeromorphicFunction Surface :=
  .ofAlgHom (MeromorphicFunction.comap f (f.mdifferentiable (by simp)) (exists_apply_ne f))
    (MeromorphicFunction.comap f.symm (f.symm.mdifferentiable (by simp)) (exists_apply_ne f⁻¹))
    (AlgHom.ext fun _ ↦ MeromorphicFunction.ext fun _ ↦ by simp)
    (AlgHom.ext fun _ ↦ MeromorphicFunction.ext fun _ ↦ by simp)

private lemma comapAlgEquiv_apply (f : Diff 𝓘(ℂ) Surface 1) (g : MeromorphicFunction Surface)
    (x : Surface) : comapAlgEquiv f g x = g (f x) :=
  rfl

private lemma injective_comapAlgEquiv : Function.Injective comapAlgEquiv := by
  refine fun _ _ h ↦ Diffeomorph.ext fun _ ↦ by_contra fun hx ↦ ?_
  rcases MeromorphicFunction.exists_apply_ne_apply_of_ne hx with ⟨_, hg⟩
  exact hg <| by rw [← comapAlgEquiv_apply, ← comapAlgEquiv_apply, h]

private lemma two_le_genus : 2 ≤ genus ℂ (MeromorphicFunction Surface) := by
  simp [genus_meromorphicFunction, genus_eq_three]

private instance : Finite (MeromorphicFunction Surface ≃ₐ[ℂ] MeromorphicFunction Surface) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn) two_le_genus

private lemma natCard_algEquiv_le :
    Nat.card (MeromorphicFunction Surface ≃ₐ[ℂ] MeromorphicFunction Surface) ≤ 168 := by
  simpa [genus_meromorphicFunction, genus_eq_three] using
    card_algEquiv_le_eighty_four_mul_genus_sub_one_of_charZero MeromorphicFunction.isFunctionField
      isIntegrallyClosedIn_of_isAlgClosed two_le_genus

instance : Finite (Diff 𝓘(ℂ) Surface 1) :=
  .of_injective _ injective_comapAlgEquiv

private lemma bijective_isoToDiff : Function.Bijective isoToDiff :=
  injective_isoToDiff.bijective_of_nat_card_le <|
    (Nat.card_le_card_of_injective _ injective_comapAlgEquiv).trans
      (natCard_algEquiv_le.trans natCard_iso.ge)

/-- **The genus `3` Hurwitz surface has `168` biholomorphisms**, the bound `84 (g - 1)` of
Hurwitz's theorem. -/
lemma natCard_diff : Nat.card (Diff 𝓘(ℂ) Surface 1) = 168 :=
  (Nat.card_congr (Equiv.ofBijective _ bijective_isoToDiff)).symm.trans natCard_iso

/-- **The automorphism group of the genus `3` Hurwitz surface is `PSL(2, 7)`** (LMFDB
`dq.curve.highergenus.aut.label`): its biholomorphisms form a group isomorphic to `PSL(2, 7)`.
They are the automorphisms of its Belyi pair, so every biholomorphism commutes with the Belyi
map. -/
lemma nonempty_mulEquiv_diff : Nonempty (PSL(2, ZMod 7) ≃* Diff 𝓘(ℂ) Surface 1) := by
  rcases nonempty_mulEquiv_iso with ⟨φ⟩
  exact ⟨(MulEquiv.inv' _).trans <| φ.symm.trans <| .ofBijective isoToDiff bijective_isoToDiff⟩

/-- The pullback of meromorphic functions along the inverse of a biholomorphism of `X`, as a
homomorphism to the automorphisms of the field `M(X)` over `ℂ`. -/
noncomputable def comapHom :
    Diff 𝓘(ℂ) Surface 1 →* MeromorphicFunction Surface ≃ₐ[ℂ] MeromorphicFunction Surface where
  toFun f := comapAlgEquiv f⁻¹
  map_one' := AlgEquiv.ext fun _ ↦ MeromorphicFunction.ext fun _ ↦ rfl
  map_mul' _ _ := AlgEquiv.ext fun _ ↦ MeromorphicFunction.ext fun _ ↦ rfl

/-- **The automorphisms of the field of meromorphic functions of the genus `3` Hurwitz surface are
its biholomorphisms** (LMFDB `dq.curve.highergenus.aut.label`): every automorphism of `M(X)` over
`ℂ` is the pullback along the inverse of a unique biholomorphism of `X`. -/
lemma bijective_comapHom : Function.Bijective comapHom :=
  (injective_comapAlgEquiv.comp inv_injective).bijective_of_nat_card_le
    (natCard_algEquiv_le.trans natCard_diff.ge)

/-- **The signature of the automorphism group of the genus `3` Hurwitz surface starts with `0`**
(LMFDB `dq.curve.highergenus.aut.label`): the quotient by the biholomorphisms has genus `0`. -/
lemma h_quotientSignature : (quotientSignature (Diff 𝓘(ℂ) Surface 1) Surface).h = 0 :=
  (natCard_eq_eighty_four_mul_genus_sub_one_iff.mp <| by rw [natCard_diff, genus_eq_three]).1

/-- **The periods of the signature of the automorphism group of the genus `3` Hurwitz surface are
`2, 3, 7`** (LMFDB `dq.curve.highergenus.aut.label`): its signature is `[0; 2, 3, 7]`. -/
lemma periods_quotientSignature :
    (quotientSignature (Diff 𝓘(ℂ) Surface 1) Surface).periods = [2, 3, 7] :=
  (natCard_eq_eighty_four_mul_genus_sub_one_iff.mp <| by rw [natCard_diff, genus_eq_three]).2

attribute [local instance] quotientChartedSpace isManifold_quotientChartedSpace t2Space_quotient

/-- **The refined passports of the actions of `PSL(2, 7)` as a Hurwitz group in genus `3`** (LMFDB
`dq.curve.highergenus.aut.label`): the refined passports `(g, PSL(2, 7), (C₁, C₂, C₃))`
(`RefinedPassport.ofGeneratingVector`) of the generating vectors (`MulAction.IsGeneratingTuple`)
of the actions of `PSL(2, 7)` on compact connected Riemann surfaces `X` of genus `g = 3` with
signature `[0; 2, 3, 7]`. Such an action is a finite group `H` of biholomorphisms of `X`, which acts
by evaluation, with an isomorphism `ι : PSL(2, 7) ≃* H`, and the refined passport of a generating
vector `(s₁, s₂, s₃)` of `H` is that of `(ι⁻¹(s₁), ι⁻¹(s₂), ι⁻¹(s₃))`. -/
def hurwitzPassports : Set (RefinedPassport PSL(2, ZMod 7) 3) :=
  {p | ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : IsManifold 𝓘(ℂ) 1 X)
    (_ : T2Space X) (_ : CompactSpace X) (_ : ConnectedSpace X) (H : Subgroup (Diff 𝓘(ℂ) X 1))
    (_ : Finite H) (ι : PSL(2, ZMod 7) ≃* H) (s : Fin 3 → H), RiemannSurface.genus X = 3 ∧
      (quotientSignature H X).h = 0 ∧ (quotientSignature H X).periods = [2, 3, 7] ∧
        IsGeneratingTuple H X s ∧ p = .ofGeneratingVector (RiemannSurface.genus X) (ι.symm ∘ s)}

private lemma natCard_top :
    Nat.card (⊤ : Subgroup (Diff 𝓘(ℂ) Surface 1)) = 84 * (RiemannSurface.genus Surface - 1) := by
  rw [Subgroup.card_top, natCard_diff, genus_eq_three]

private lemma h_quotientSignature_top :
    (quotientSignature (⊤ : Subgroup (Diff 𝓘(ℂ) Surface 1)) Surface).h = 0 :=
  (natCard_eq_eighty_four_mul_genus_sub_one_iff.mp natCard_top).1

private lemma periods_quotientSignature_top :
    (quotientSignature (⊤ : Subgroup (Diff 𝓘(ℂ) Surface 1)) Surface).periods = [2, 3, 7] :=
  (natCard_eq_eighty_four_mul_genus_sub_one_iff.mp natCard_top).2

private lemma exists_isGeneratingTuple_top :
    ∃ s : Fin 3 → (⊤ : Subgroup (Diff 𝓘(ℂ) Surface 1)), IsGeneratingTuple _ Surface s := by
  have : PathConnectedSpace ↥(branchPoints (⊤ : Subgroup (Diff 𝓘(ℂ) Surface 1)) Surface)ᶜ :=
    pathConnectedSpace_compl_branchPoints_of_subgroup ⊤ one_ne_zero
  rcases RiemannSurface.exists_isStandardGeneratingSystem
    (MulAction.h_quotientSignature.symm.trans h_quotientSignature_top)
    (Set.toFinite (branchPoints (⊤ : Subgroup (Diff 𝓘(ℂ) Surface 1)) Surface))
    (Classical.arbitrary _) with ⟨γ, hγ⟩
  rcases exists_isGeneratingTuple hγ with ⟨n, s, hs⟩
  have hn : n = 3 := by
    simpa [periods_quotientSignature_top] using congrArg length hs.ofFn_orderOf
  subst hn
  exact ⟨s, hs⟩

private lemma orderOf_symm_apply {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {H : Subgroup (Diff 𝓘(ℂ) X 1)} [Finite H] (ι : PSL(2, ZMod 7) ≃* H) {s : Fin 3 → H}
    (hs : IsGeneratingTuple H X s) (h : (quotientSignature H X).periods = [2, 3, 7]) (i : Fin 3) :
    orderOf (ι.symm (s i)) = ![2, 3, 7] i :=
  (ι.symm.orderOf_eq _).trans <| congrFun (ofFn_injective (hs.ofFn_orderOf.trans (h.trans rfl))) i

private lemma ofGeneratingVector_eq_ofGeneratingVector {u t : Fin 3 → PSL(2, ZMod 7)}
    (hu : ∀ i, orderOf (u i) = ![2, 3, 7] i) (ht : ∀ i, orderOf (t i) = ![2, 3, 7] i)
    (h : IsConj (u 2) (t 2)) :
    RefinedPassport.ofGeneratingVector 3 u = .ofGeneratingVector 3 t := by
  refine (RefinedPassport.ofGeneratingVector_eq_ofGeneratingVector_iff ..).mpr fun i ↦ ?_
  fin_cases i
  exacts [isConj_of_orderOf_eq_two (hu 0) (ht 0), isConj_of_orderOf_eq_three (hu 1) (ht 1), h]

private lemma ofGeneratingVector_ne_ofGeneratingVector {u : Fin 3 → PSL(2, ZMod 7)}
    (hu : ∀ i, orderOf (u i) = ![2, 3, 7] i) :
    RefinedPassport.ofGeneratingVector 3 u ≠ .ofGeneratingVector 3 (conjDiagNegOne ∘ u) :=
  fun h ↦ not_isConj_inv_of_orderOf_eq_seven (hu 2) <|
    ((RefinedPassport.ofGeneratingVector_eq_ofGeneratingVector_iff ..).mp h 2).trans <|
      isConj_conjDiagNegOne_inv_of_orderOf_eq_seven (hu 2)

/-- **`PSL(2, 7)` acts in exactly two ways as a Hurwitz group in genus `3`, up to refined
passports** (LMFDB `dq.curve.highergenus.aut.label`): the actions of `PSL(2, 7)` on compact
connected Riemann surfaces of genus `3` with signature `[0; 2, 3, 7]` have two refined passports.
The entries of a generating vector have orders `2`, `3` and `7`, and the passport is determined by
the class of the entry of order `7`, one of the two classes of elements of order `7`, which
inversion exchanges. The action of `PSL(2, 7)` on the genus `3` Hurwitz surface gives one passport,
and its twist by conjugation by `diag(-1, 1)` gives the other. -/
lemma ncard_hurwitzPassports : hurwitzPassports.ncard = 2 := by
  rcases exists_isGeneratingTuple_top with ⟨s, hs⟩
  rcases nonempty_mulEquiv_diff with ⟨φ⟩
  let ι : PSL(2, ZMod 7) ≃* (⊤ : Subgroup (Diff 𝓘(ℂ) Surface 1)) := φ.trans Subgroup.topEquiv.symm
  have hmem (ι : PSL(2, ZMod 7) ≃* (⊤ : Subgroup (Diff 𝓘(ℂ) Surface 1))) :
      RefinedPassport.ofGeneratingVector 3 (ι.symm ∘ s) ∈ hurwitzPassports :=
    ⟨Surface, _, _, _, _, _, _, ⊤, _, ι, s, genus_eq_three, h_quotientSignature_top,
      periods_quotientSignature_top, hs, by rw [genus_eq_three]⟩
  have ht (i : Fin 3) : orderOf (ι.symm (s i)) = ![2, 3, 7] i :=
    orderOf_symm_apply ι hs periods_quotientSignature_top i
  have ht' (i : Fin 3) : orderOf (conjDiagNegOne (ι.symm (s i))) = ![2, 3, 7] i :=
    (conjDiagNegOne.orderOf_eq _).trans (ht i)
  refine (congrArg Set.ncard <| subset_antisymm (fun _ hp ↦ ?_) <| Set.insert_subset (hmem ι) <|
    Set.singleton_subset_iff.mpr (hmem (conjDiagNegOne.symm.trans ι))).trans
      (Set.ncard_pair (ofGeneratingVector_ne_ofGeneratingVector ht))
  rcases hp with ⟨_, _, _, _, _, _, _, _, _, ι', s', hX, -, h', hs', rfl⟩
  rw [hX]
  have hu (i : Fin 3) : orderOf (ι'.symm (s' i)) = ![2, 3, 7] i := orderOf_symm_apply ι' hs' h' i
  exact (isConj_or_isConj_inv_of_orderOf_eq_seven (hu 2) (ht 2)).imp
    (ofGeneratingVector_eq_ofGeneratingVector hu ht) fun h ↦
      ofGeneratingVector_eq_ofGeneratingVector hu ht'
        (h.trans (isConj_conjDiagNegOne_inv_of_orderOf_eq_seven (ht 2)).symm)

end LeanBridge.HurwitzGenusThree
