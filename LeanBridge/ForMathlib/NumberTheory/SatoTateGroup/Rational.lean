import LeanBridge.ForMathlib.NumberTheory.SatoTateGroup.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Classification

/-!
# Rational Sato–Tate groups, their minimal supergroups and maximality

A Sato–Tate group `G ⊆ U(d)` is rational if the average of every irreducible character `χ` of
`GL_d(ℂ)` over every connected component `H` of `G`, for the Haar measure restricted to `H` and
normalised to mass `1`, is an integer. The irreducible characters of the algebraic group `GL_d(ℂ)`
are those of its irreducible rational representations, and by Tau Ceti's highest-weight
classification (`FDRep.existsUnique_nonempty_iso_rationalWeylFDRep`) they are the characters `χ_λ`
of its rational Weyl modules `V_λ`, for the dominant weights `λ` of `GL_d`. The definition
quantifies over the `χ_λ`, and is equivalent to the condition for every irreducible rational
character.

The minimal supergroups of `G` are the closed subgroups of its ambient group that contain `G`
properly with finite index and properly contain no other such supergroup; for rational `G` the
LMFDB lists only the rational ones. A rational `G` is maximal if it has no proper finite-index
supergroup in its ambient group, rational or not: the knowl's "has no supergroups", with the
recorded fix "in its ambient group". This is the rule of the LMFDB's code
(`lmfdb/sato_tate_groups/main.py`, `mu_data`), which lists only the supergroups with the same
ambient group. `SatoTateGroup.IsMaximalOfWeight` states that rule for every closed subgroup of
`U(d)` in a given weight, also for the groups the LMFDB lists in neither `USp(d)` nor `O(d)`, whose
ambient group is `U(d)` by the recorded fix of LMFDB `st_group.ambient`; on Sato–Tate groups it is
maximality in the ambient group.

## Main definitions

* `SatoTateGroup.IsRationalSubgroup`: the rationality condition on a closed subgroup of `U(d)`.
* `SatoTateGroup.IsRational` (LMFDB `st_group.rational`).
* `SatoTateGroup.IsFiniteIndexSupergroup`: proper closed finite-index supergroups in the ambient
  group.
* `SatoTateGroup.IsMinimalSupergroup`, `SatoTateGroup.IsMinimalRationalSupergroup`,
  `SatoTateGroup.IsMaximal` (LMFDB `st_group.supgroups`).
* `SatoTateGroup.IsMaximalOfWeight` (LMFDB `st_group.supgroups`): maximality of a closed subgroup of
  `U(d)` in a given weight, by the rule of the LMFDB's code.

## Main results

* `LeanBridge.range_character_rationalWeylFDRep`: the characters of the rational Weyl modules are
  all the irreducible rational characters of `GL_d(ℂ)`.
* `SatoTateGroup.isRationalSubgroup_iff_forall_character` and
  `SatoTateGroup.isRational_iff_forall_character` (LMFDB `st_group.rational`): rationality is the
  integrality condition for every irreducible rational character of `GL_d(ℂ)`.
* `SatoTateGroup.isMaximal_iff_isMaximalOfWeight` (LMFDB `st_group.supgroups`): on Sato–Tate groups,
  maximality in the ambient group is the rule of the LMFDB's code.
-/

open CategoryTheory Matrix MeasureTheory TauCeti

variable {d : ℕ} (K : Subgroup (unitaryGroup (Fin d) ℂ))
    (hK : IsClosed (K : Set (unitaryGroup (Fin d) ℂ))) (G : SatoTateGroup)
    (H : Subgroup (unitaryGroup (Fin G.degree) ℂ))

namespace LeanBridge

/-- **The characters of the rational Weyl modules are all the irreducible rational characters of
`GL_d(ℂ)`**: by Tau Ceti's highest-weight classification
(`FDRep.existsUnique_nonempty_iso_rationalWeylFDRep`), a simple finite-dimensional rational
representation of `GL_d(ℂ)` is isomorphic to the rational Weyl module `V_λ` of a dominant weight
`λ`, so it has the character of `V_λ`; and each `V_λ` is simple and rational. -/
lemma range_character_rationalWeylFDRep : Set.range (fun l ↦ (rationalWeylFDRep ℂ d l).character) =
    {χ | ∃ V : FDRep ℂ (GL (Fin d) ℂ), Simple V ∧ IsRationalRep V.ρ ∧ V.character = χ} := by
  ext χ
  refine ⟨?_, ?_⟩
  · rintro ⟨l, rfl⟩
    exact ⟨rationalWeylFDRep ℂ d l, inferInstance, isRationalRep_rationalWeylRep d l, rfl⟩
  · rintro ⟨V, _, hρ, rfl⟩
    rcases (V.existsUnique_nonempty_iso_rationalWeylFDRep hρ).exists with ⟨l, ⟨i⟩⟩
    exact ⟨l, (FDRep.char_iso i).symm⟩

end LeanBridge

namespace SatoTateGroup

/-- A closed subgroup `K` of `U(d)` satisfies the **rationality condition** of LMFDB
`st_group.rational` if for every dominant weight `λ` of `GL_d` and every connected component `C` of
`K`, the average `∫_C χ_λ dμ / μ(C)` of the character `χ_λ` of Tau Ceti's rational Weyl module
`V_λ` over `C`, for the Haar probability measure `μ` of `K`, is an integer. The `χ_λ` are all the
irreducible rational characters of `GL_d(ℂ)` (`LeanBridge.range_character_rationalWeylFDRep`), so
this is the condition for every irreducible character, as in the knowl
(`SatoTateGroup.isRationalSubgroup_iff_forall_character`). -/
def IsRationalSubgroup : Prop :=
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  letI : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  ∀ (l : DominantWeight d) (g : K), ∃ n : ℤ,
    (∫ x in connectedComponent g, Representation.character
        (V := (weylModuleOfShape ℂ d l.detShiftShape).toSubmodule) (rationalWeylRep ℂ d l)
        (Unitary.toUnits (x : unitaryGroup (Fin d) ℂ)) ∂haarProb K) /
      (haarProb K (connectedComponent g)).toReal = (n : ℂ)

/-- **The rationality condition holds for every irreducible rational character of `GL_d(ℂ)`**
(LMFDB `st_group.rational`): a simple finite-dimensional rational representation `V` of `GL_d(ℂ)`
is isomorphic to a rational Weyl module `V_λ` (Tau Ceti's
`FDRep.existsUnique_nonempty_iso_rationalWeylFDRep`), so its character is `χ_λ`; and every `V_λ` is
simple and rational. -/
lemma isRationalSubgroup_iff_forall_character : IsRationalSubgroup K hK ↔
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    letI : MeasurableSpace K := borel K
    haveI : BorelSpace K := ⟨rfl⟩
    ∀ (V : FDRep ℂ (GL (Fin d) ℂ)) [Simple V], IsRationalRep V.ρ → ∀ g : K, ∃ n : ℤ,
      (∫ x in connectedComponent g, V.character (Unitary.toUnits (x : unitaryGroup (Fin d) ℂ))
        ∂haarProb K) / (haarProb K (connectedComponent g)).toReal = n := by
  refine ⟨fun h V _ hV g ↦ ?_,
    fun h l ↦ h (rationalWeylFDRep ℂ d l) (isRationalRep_rationalWeylRep d l)⟩
  rcases (V.existsUnique_nonempty_iso_rationalWeylFDRep hV).exists with ⟨l, ⟨i⟩⟩
  rw [FDRep.char_iso i]
  exact h l g

/-- A Sato–Tate group `G` of degree `d` is **rational** (LMFDB `st_group.rational`) if for every
irreducible character `χ` of `GL_d(ℂ)` and every connected component `H` of `G`, the integral of
`χ` over `H` for the Haar measure restricted to `H` and normalised so that `H` has measure `1` is
an integer. The irreducible characters are those of the irreducible rational representations, which
by the highest-weight classification are the characters of Tau Ceti's rational Weyl modules `V_λ`
for the dominant weights `λ` of `GL_d`, over which the definition quantifies
(`SatoTateGroup.isRational_iff_forall_character`). The connected components are the cosets of the
identity component. -/
def IsRational : Prop :=
  IsRationalSubgroup G.toSubgroup G.isClosed

/-- **A Sato–Tate group `G` of degree `d` is rational exactly when the average of every irreducible
rational character of `GL_d(ℂ)` over every connected component of `G` is an integer** (LMFDB
`st_group.rational`): the knowl's definition, with all the irreducible characters. -/
lemma isRational_iff_forall_character : G.IsRational ↔ ∀ (V : FDRep ℂ (GL (Fin G.degree) ℂ))
    [Simple V], IsRationalRep V.ρ → ∀ g : G.toSubgroup, ∃ n : ℤ, (∫ x in connectedComponent g,
      V.character (Unitary.toUnits (x : unitaryGroup (Fin G.degree) ℂ)) ∂haarProb G.toSubgroup) /
        (haarProb G.toSubgroup (connectedComponent g)).toReal = n :=
  isRationalSubgroup_iff_forall_character G.toSubgroup G.isClosed

/-- A subgroup `H` of `U(d)` is a **proper finite-index supergroup** of the Sato–Tate group `G` if
it is closed, lies in the ambient group of `G`, contains `G` properly, and `G` has finite index
in it. -/
def IsFiniteIndexSupergroup : Prop :=
  IsClosed (H : Set (unitaryGroup (Fin G.degree) ℂ)) ∧ H ≤ G.ambient ∧ G.toSubgroup < H ∧
    G.toSubgroup.relIndex H ≠ 0

/-- A **minimal supergroup** (LMFDB `st_group.supgroups`) of a Sato–Tate group `G`: a proper
finite-index supergroup `H` of `G` in its ambient group that properly contains no other proper
finite-index supergroup of `G`. -/
def IsMinimalSupergroup : Prop :=
  G.IsFiniteIndexSupergroup H ∧ ∀ H', G.IsFiniteIndexSupergroup H' → ¬H' < H

/-- A **minimal rational supergroup** (LMFDB `st_group.supgroups`) of a Sato–Tate group `G`: a
rational proper finite-index supergroup `H` of `G` that properly contains no other rational proper
finite-index supergroup of `G`. For rational `G` these are the minimal supergroups the LMFDB
lists. -/
def IsMinimalRationalSupergroup : Prop :=
  ∃ hH : G.IsFiniteIndexSupergroup H, IsRationalSubgroup H hH.1 ∧
    ∀ H' (hH' : G.IsFiniteIndexSupergroup H'), IsRationalSubgroup H' hH'.1 → ¬H' < H

/-- A rational Sato–Tate group `G` is **maximal** (LMFDB `st_group.supgroups`) if it has no proper
finite-index supergroup in its ambient group, rational or not: the knowl's "has no supergroups",
with the recorded fix "in its ambient group". This is the rule of the LMFDB's code, which lists
only the supergroups with the same ambient group
(`SatoTateGroup.isMaximal_iff_isMaximalOfWeight`). -/
def IsMaximal : Prop :=
  G.IsRational ∧ ∀ H, ¬G.IsFiniteIndexSupergroup H

/-- **Maximality** (LMFDB `st_group.supgroups`) of a closed subgroup `K` of `U(d)` in weight `w`, by
the rule of the LMFDB's code (`lmfdb/sato_tate_groups/main.py`, `mu_data`), for every group the
LMFDB lists, also those in neither `USp(d)` nor `O(d)`: `K` is rational, and no closed subgroup `L`
of `U(d)` that contains `K` properly with finite index has the same ambient group as `K`. With the
recorded fix of LMFDB `st_group.ambient`, the ambient group of `K` is `ambientGroup w d` (`USp(d)`
or `O(d)`) if `K` lies in it, and `U(d)` otherwise; so `L` has the same one, that is, lies in it,
exactly when `K ≤ ambientGroup w d → L ≤ ambientGroup w d`. -/
def IsMaximalOfWeight (w : ℕ) : Prop :=
  IsRationalSubgroup K hK ∧ ∀ L : Subgroup (unitaryGroup (Fin d) ℂ),
    IsClosed (L : Set (unitaryGroup (Fin d) ℂ)) → K < L → K.relIndex L ≠ 0 →
      ¬(K ≤ ambientGroup w d → L ≤ ambientGroup w d)

/-- **On Sato–Tate groups, maximality in the ambient group is the rule of the LMFDB's code**
(LMFDB `st_group.supgroups`): a Sato–Tate group lies in its ambient group, so its supergroups with
the same ambient group are those in `G.ambient`. -/
lemma isMaximal_iff_isMaximalOfWeight :
    G.IsMaximal ↔ IsMaximalOfWeight G.toSubgroup G.isClosed G.weight :=
  and_congr_right fun _ ↦ forall_congr' fun _ ↦
    ⟨fun h hL hGL hi hA ↦ h ⟨hL, hA G.le_ambientGroup, hGL, hi⟩,
      fun h ⟨hL, hA, hGL, hi⟩ ↦ h hL hGL hi fun _ ↦ hA⟩

end SatoTateGroup
