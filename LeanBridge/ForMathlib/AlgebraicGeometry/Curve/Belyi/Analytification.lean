import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Analytification.RiemannExistence
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.AnalyticPair
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FilledCover.AnalyticBelyiPair.Basic

/-!
# Algebraic Belyi pairs over `ℂ` and their permutation triples

Every algebraic Belyi pair `X` over `ℂ` comes from an analytic one: the Riemann surface of its
function field (`TauCeti.IsFunctionField.riemannSurface`), with the function `t` as Belyi map, is
an analytic Belyi pair whose field of meromorphic functions is `X` over `ℂ(t)`. Tau Ceti's
algebraization of analytic Belyi pairs is injective on isomorphism classes, so it is a bijection
onto the isomorphism classes of algebraic Belyi pairs over `ℂ`. Composed with Tau Ceti's Riemann
existence theorem for the covers of `ℂ ∖ {0, 1}`, this identifies the isomorphism classes of
algebraic Belyi pairs of degree `n` over `ℂ` with the isomorphism classes of connected permutation
triples of degree `n` (LMFDB `belyi.permutation_triple`). A permutation triple is thus a model of a
Belyi map, linked to it by a proved bijection, and the invariants which the LMFDB reads off a
triple are invariants of the map.

## Main definitions

* `TauCeti.AlgebraicBelyiPair.toAnalyticBelyiPair`: the analytic Belyi pair of an algebraic Belyi
  pair over `ℂ`.
* `TauCeti.AlgebraicBelyiPair.toAnalyticBelyiPairAlgEquiv`: its field of meromorphic functions is
  the algebraic Belyi pair.
* `TauCeti.AnalyticBelyiPair.isoClassEquivAlgebraicIsoClass`: isomorphism classes of analytic and
  of algebraic Belyi pairs of degree `n` correspond.
* `TauCeti.AlgebraicBelyiPair.IsoClass.connectedIsoClassEquiv`: isomorphism classes of algebraic
  Belyi pairs of degree `n` over `ℂ` correspond to isomorphism classes of connected permutation
  triples of degree `n`.
* `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple`: a permutation triple of an isomorphism
  class of algebraic Belyi pairs over `ℂ`.

## Main results

* `TauCeti.AlgebraicBelyiPair.isFunctionField`: the field of an algebraic Belyi pair is an algebraic
  function field over its constants.
* `TauCeti.AnalyticBelyiPair.exists_toAlgebraicBelyiPairIsoClass_eq`: every isomorphism class of
  algebraic Belyi pairs over `ℂ` is the class of the field of meromorphic functions of an analytic
  Belyi pair.
* `TauCeti.AlgebraicBelyiPair.IsoClass.exists_isMonodromyTriple` and
  `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple.equivalent`: every class has a permutation
  triple, unique up to relabeling.
* `TauCeti.AlgebraicBelyiPair.IsoClass.isMonodromyTriple_connectedIsoClassEquiv_symm_mk` and
  `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple.eq`: every connected triple is the
  permutation triple of exactly one class.
* `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple.exists_analytic`: a permutation triple of
  a class is the monodromy triple of an analytic Belyi pair whose function field is in the class.

## References

* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, LMS Student Texts 79, Cambridge University Press, 2012, §1.3 and §4.
-/

open TauCeti AlgebraicBelyiPair RiemannSurface ThricePuncturedSphere

open scoped SchemePointTopology

variable {n : ℕ} {c : AlgebraicBelyiPair.IsoClass ℂ} {t t' : PermutationTriple n}
  (X : AlgebraicBelyiPair ℂ) (P : AnalyticBelyiPair.{0}) (ν : P.restrict ⁻¹' {basePt} ≃ Fin n)

namespace TauCeti.AlgebraicBelyiPair

/-- **The field of an algebraic Belyi pair is an algebraic function field** over its constants: it
is finite over the rational function field. -/
lemma isFunctionField {k : Type*} [Field k] [CharZero k] (Y : AlgebraicBelyiPair k) :
    IsFunctionField k Y :=
  isFunctionField_iff_functionField.mpr inferInstance

/-- **The analytic Belyi pair of an algebraic Belyi pair over `ℂ`**: the Riemann surface of its
function field, with the function `t` as Belyi map. -/
noncomputable def toAnalyticBelyiPair : AnalyticBelyiPair.{0} :=
  analyticBelyiPair X.isFunctionField.meromorphicFunctionEquiv

/-- **An algebraic Belyi pair over `ℂ` is the function field of its analytic Belyi pair**, over
`ℂ(t)`. -/
noncomputable def toAnalyticBelyiPairAlgEquiv :
    X.toAnalyticBelyiPair.toAlgebraicBelyiPair ≃ₐ[RatFunc ℂ] X :=
  analyticBelyiPairAlgEquiv X.isFunctionField.meromorphicFunctionEquiv

/-- The Belyi map of the analytic Belyi pair of `X` has the degree of `X` over `ℂ(t)`. -/
lemma degree_β_toAnalyticBelyiPair :
    degree X.toAnalyticBelyiPair.β = Module.finrank (RatFunc ℂ) X :=
  degree_β_analyticBelyiPair X.isFunctionField.meromorphicFunctionEquiv

end TauCeti.AlgebraicBelyiPair

namespace TauCeti.AnalyticBelyiPair

/-- **Every isomorphism class of algebraic Belyi pairs of degree `n` over `ℂ` is the class of the
field of meromorphic functions of an analytic Belyi pair of degree `n`.** -/
lemma exists_toAlgebraicBelyiPairIsoClass_eq (hc : c.degree = n) :
    ∃ P, toAlgebraicBelyiPairIsoClass n P = c := by
  induction c using IsoClass.ind with
  | h X =>
    rw [IsoClass.degree_mk] at hc
    refine ⟨⟦⟨X.toAnalyticBelyiPair, X.degree_β_toAnalyticBelyiPair.trans hc⟩⟧, ?_⟩
    rw [toAlgebraicBelyiPairIsoClass_mk]
    exact IsoClass.mk_eq_mk X.toAnalyticBelyiPairAlgEquiv

variable (n) in
/-- **Riemann's existence theorem for Belyi pairs**: taking fields of meromorphic functions is a
bijection from the isomorphism classes of analytic Belyi pairs of degree `n` to the isomorphism
classes of algebraic Belyi pairs of degree `n` over `ℂ`. -/
noncomputable def isoClassEquivAlgebraicIsoClass :
    Quotient (isoSetoid.{0} n) ≃ {c : AlgebraicBelyiPair.IsoClass ℂ // c.degree = n} :=
  .ofBijective (fun P ↦ ⟨toAlgebraicBelyiPairIsoClass n P, degree_toAlgebraicBelyiPairIsoClass P⟩)
    ⟨fun _ _ h ↦ toAlgebraicBelyiPairIsoClass_injective n (congrArg Subtype.val h),
      fun c ↦ (exists_toAlgebraicBelyiPairIsoClass_eq c.property).imp fun _ ↦ Subtype.ext⟩

/-- The class of algebraic Belyi pairs attached to a class of analytic Belyi pairs is the class of
the field of meromorphic functions of any representative. -/
@[simp]
lemma coe_isoClassEquivAlgebraicIsoClass_apply (x : Quotient (isoSetoid.{0} n)) :
    (isoClassEquivAlgebraicIsoClass n x : AlgebraicBelyiPair.IsoClass ℂ) =
      toAlgebraicBelyiPairIsoClass n x :=
  rfl

end TauCeti.AnalyticBelyiPair

namespace TauCeti.AlgebraicBelyiPair.IsoClass

variable (n) in
/-- **Belyi maps over `ℂ` are permutation triples** (LMFDB `belyi.permutation_triple`): the
isomorphism classes of algebraic Belyi pairs of degree `n` over `ℂ` correspond to the isomorphism
classes of connected permutation triples of degree `n`. The class of a pair is sent to the class of
the monodromy triple of the analytic Belyi pair with that function field. -/
noncomputable def connectedIsoClassEquiv : {c : IsoClass ℂ // c.degree = n} ≃ ConnectedIsoClass n :=
  (AnalyticBelyiPair.isoClassEquivAlgebraicIsoClass n).symm.trans
    (AnalyticBelyiPair.isoClassEquivConnectedIsoClass n)

/-- The class of permutation triples of the function field of an analytic Belyi pair is the class
of its monodromy triple. -/
lemma connectedIsoClassEquiv_mk_toAlgebraicBelyiPair (h : (mk P.toAlgebraicBelyiPair).degree = n) :
    connectedIsoClassEquiv n ⟨mk P.toAlgebraicBelyiPair, h⟩ =
      .mk ⟨P.isCoveringMap_restrict.monodromyTriple ν,
        P.isCoveringMap_restrict.isConnected_monodromyTriple ν⟩ := by
  have hP : RiemannSurface.degree P.β = n := P.degree_β_eq_of_restrict_preimage_singleton_equiv ν
  have hsymm : (AnalyticBelyiPair.isoClassEquivAlgebraicIsoClass n).symm
      ⟨mk P.toAlgebraicBelyiPair, h⟩ = ⟦⟨P, hP⟩⟧ :=
    (AnalyticBelyiPair.isoClassEquivAlgebraicIsoClass n).symm_apply_eq.mpr
      (Subtype.ext (AnalyticBelyiPair.toAlgebraicBelyiPairIsoClass_mk ⟨P, hP⟩).symm)
  rw [connectedIsoClassEquiv, Equiv.trans_apply, hsymm,
    AnalyticBelyiPair.isoClassEquivConnectedIsoClass_mk]

variable (c t) in
/-- A permutation triple `t` of degree `n` is a **permutation triple of** an isomorphism class `c`
of algebraic Belyi pairs over `ℂ` when `c` has degree `n`, `t` is connected and `c` corresponds to
the class of `t` (LMFDB `belyi.permutation_triple`). The permutation triples of `c` are the
monodromy triples of the analytic Belyi pairs with function field in `c`
(`TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple.exists_analytic`), and they form a single
class up to relabeling (`TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple.equivalent`). -/
def IsMonodromyTriple : Prop :=
  ∃ (hc : c.degree = n) (ht : t.IsConnected), connectedIsoClassEquiv n ⟨c, hc⟩ = .mk ⟨t, ht⟩

/-- The monodromy triple of an analytic Belyi pair is a permutation triple of the class of its field
of meromorphic functions. -/
lemma isMonodromyTriple_mk_toAlgebraicBelyiPair :
    (mk P.toAlgebraicBelyiPair).IsMonodromyTriple (P.isCoveringMap_restrict.monodromyTriple ν) := by
  have h : (mk P.toAlgebraicBelyiPair).degree = n := by
    rw [degree_mk, AnalyticBelyiPair.finrank_toAlgebraicBelyiPair,
      P.degree_β_eq_of_restrict_preimage_singleton_equiv ν]
  exact ⟨h, _, connectedIsoClassEquiv_mk_toAlgebraicBelyiPair P ν h⟩

variable (c) in
/-- **Every isomorphism class of algebraic Belyi pairs over `ℂ` has a permutation triple.** -/
lemma exists_isMonodromyTriple : ∃ t : PermutationTriple c.degree, c.IsMonodromyTriple t := by
  rcases ConnectedIsoClass.mk_surjective (connectedIsoClassEquiv c.degree ⟨c, rfl⟩) with ⟨t, ht⟩
  exact ⟨t.val, rfl, t.property, ht.symm⟩

/-- **Every connected permutation triple is the permutation triple of a class of Belyi pairs**: the
class which corresponds to the class of the triple. -/
lemma isMonodromyTriple_connectedIsoClassEquiv_symm_mk (ht : t.IsConnected) :
    ((connectedIsoClassEquiv n).symm (.mk ⟨t, ht⟩) : IsoClass ℂ).IsMonodromyTriple t :=
  ⟨((connectedIsoClassEquiv n).symm (.mk ⟨t, ht⟩)).property, ht,
    (connectedIsoClassEquiv n).apply_symm_apply _⟩

/-- **The permutation triples of a class are unique up to relabeling.** -/
lemma IsMonodromyTriple.equivalent (h : c.IsMonodromyTriple t) (h' : c.IsMonodromyTriple t') :
    t.Equivalent t' := by
  rcases h with ⟨_, _, h⟩
  rcases h' with ⟨_, _, h'⟩
  exact ConnectedIsoClass.mk_eq_mk_iff_equivalent.mp (h.symm.trans h')

/-- A relabeling of a permutation triple of a class is a permutation triple of the class. -/
lemma IsMonodromyTriple.of_equivalent (h : c.IsMonodromyTriple t) (htt' : t.Equivalent t') :
    c.IsMonodromyTriple t' := by
  rcases h with ⟨hc, ht, h⟩
  rcases PermutationTriple.equivalent_iff_exists_smul_eq.mp htt' with ⟨τ, rfl⟩
  exact ⟨hc, (PermutationTriple.isConnected_smul_iff τ t).mpr ht,
    h.trans (ConnectedIsoClass.mk_eq_mk_iff_equivalent.mpr htt')⟩

/-- **A permutation triple determines its class**: two classes of algebraic Belyi pairs over `ℂ`
with a common permutation triple are equal. -/
lemma IsMonodromyTriple.eq {c' : IsoClass ℂ} (h : c.IsMonodromyTriple t)
    (h' : c'.IsMonodromyTriple t) : c = c' := by
  rcases h with ⟨_, _, h⟩
  rcases h' with ⟨_, _, h'⟩
  exact congrArg Subtype.val ((connectedIsoClassEquiv n).injective (h.trans h'.symm))

/-- **A permutation triple of a class is a monodromy triple**: it is the monodromy triple, for a
suitable numbering of the fibre over `1/2`, of an analytic Belyi pair whose field of meromorphic
functions lies in the class. -/
lemma IsMonodromyTriple.exists_analytic (h : c.IsMonodromyTriple t) : ∃ (P : AnalyticBelyiPair.{0})
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin n), mk P.toAlgebraicBelyiPair = c ∧
      P.isCoveringMap_restrict.monodromyTriple ν = t := by
  induction c using ind with
  | h X =>
    have hP : RiemannSurface.degree X.toAnalyticBelyiPair.β = n := by
      rw [X.degree_β_toAnalyticBelyiPair, ← degree_mk, h.1]
    rcases X.toAnalyticBelyiPair.nonempty_restrict_preimage_singleton_equiv basePt with ⟨ν⟩
    have hX : mk X.toAnalyticBelyiPair.toAlgebraicBelyiPair = mk X :=
      mk_eq_mk X.toAnalyticBelyiPairAlgEquiv
    have h' : (mk X).IsMonodromyTriple
        (X.toAnalyticBelyiPair.isCoveringMap_restrict.monodromyTriple (ν.trans (finCongr hP))) :=
      hX ▸ isMonodromyTriple_mk_toAlgebraicBelyiPair X.toAnalyticBelyiPair (ν.trans (finCongr hP))
    rcases PermutationTriple.equivalent_iff_exists_smul_eq.mp (h'.equivalent h) with ⟨τ, hτ⟩
    exact ⟨X.toAnalyticBelyiPair, (ν.trans (finCongr hP)).trans τ, hX,
      by rw [IsCoveringMap.monodromyTriple_trans, hτ]⟩

end TauCeti.AlgebraicBelyiPair.IsoClass
