import TauCeti.Algebra.Algebra.Subalgebra.MaximalCommutative
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Absolutely irreducible descent along a maximal subfield of the endomorphisms

Let `U` be an irreducible representation of a group `G` over a field `F`. Its equivariant
endomorphisms form a division algebra `D` over `F` (Schur's lemma). A maximal commutative
subalgebra `L` of `D` is a field, equal to its own centralizer in `D`, and `U` becomes a
representation over `L` whose equivariant endomorphisms are exactly the scalars of `L`: an
absolutely irreducible representation. Its character `χ_L` takes values in `L`, and the character
of `U` is the trace `Tr_{L/F} ∘ χ_L` (restriction of scalars from `L` to `F`).

This is the step of the classical theory of the Schur index (Isaacs, *Character Theory of Finite
Groups*, Chapter 10) that produces a field of the right degree over which an irreducible complex
constituent of `ℂ ⊗_F U` is realized.

## Main results

* `FDRep.exists_finrank_hom_self_eq_one_of_algHom`: a field `L` acting on `U` by equivariant
  endomorphisms, equal to its centralizer among them, makes `U` a representation over `L` with
  one-dimensional endomorphisms, whose character traces down to that of `U`.
* `FDRep.exists_finrank_hom_self_eq_one_character_eq_trace`: such a field of finite degree exists
  for every irreducible `U`, namely a maximal commutative subalgebra of the endomorphisms.

## References

* I. M. Isaacs, *Character Theory of Finite Groups* (1976), Chapter 10.
* J.-P. Serre, *Linear Representations of Finite Groups* (1977), §12.2.
-/

open CategoryTheory Module Representation

universe u

namespace FDRep

variable {F G : Type u} [Field F] [Group G] (U : FDRep F G)

/-- **Descent of an irreducible representation to a self-centralizing field of endomorphisms.**
If a field `L` acts on `U` by equivariant `F`-linear endomorphisms through `f : L →ₐ[F] End_F(U)`,
and every equivariant endomorphism commuting with `f(L)` lies in `f(L)`, then `U` is a
representation `X` over `L` whose equivariant endomorphisms are the scalars, and the character of
`U` is `Tr_{L/F}` of the character of `X`. -/
lemma exists_finrank_hom_self_eq_one_of_algHom [Nontrivial U] {L : Type u} [Field L] [Algebra F L]
    (f : L →ₐ[F] Module.End F U) (hf : ∀ l g, Commute (f l) (U.ρ g))
    (hcent : ∀ d : Module.End F U, (∀ g, Commute d (U.ρ g)) → (∀ l, Commute d (f l)) →
      d ∈ f.range) : ∃ X : FDRep L G, finrank L (X ⟶ X) = 1 ∧
      ∀ g, U.character g = Algebra.trace F L (X.character g) := by
  let _ : Module L U := Module.compHom U f.toRingHom
  have : IsScalarTower F L U := IsScalarTower.of_algebraMap_smul fun a v ↦
    congr($(f.commutes a) v).trans (algebraMap_end_apply F F U a v)
  have : FiniteDimensional L U := .of_restrictScalars_finite F L U
  let ρ : Representation L G U :=
    { toFun g :=
        { toFun := U.ρ g
          map_add' := map_add (U.ρ g)
          map_smul' l v := congr($((hf l g).symm) v) }
      map_one' := LinearMap.ext fun v ↦ congr($(U.ρ.map_one) v)
      map_mul' g h := LinearMap.ext fun v ↦ congr($(U.ρ.map_mul g h) v) }
  refine ⟨FDRep.of ρ, ?_, fun g ↦ ?_⟩
  · rcases exists_ne (0 : U) with ⟨v, hv⟩
    have hne : 𝟙 (FDRep.of ρ) ≠ 0 := fun h ↦ hv (by simpa using congr(($h).hom.hom.hom v))
    refine (finrank_eq_one_iff_of_ne_zero' _ hne).mpr fun φ ↦ ?_
    rcases hcent ((φ.hom.hom.hom).restrictScalars F)
      (fun g ↦ LinearMap.ext fun w ↦ congr($(hom_hom_hom_comm φ g) w))
      (fun l ↦ LinearMap.ext fun w ↦ φ.hom.hom.hom.map_smul l w) with ⟨l, hl⟩
    exact ⟨l, Action.hom_ext _ _ <| FGModuleCat.hom_ext <| LinearMap.ext fun w ↦ congr($hl w)⟩
  · rw [character_of]
    exact LinearMap.trace_restrictScalars (ρ g)

/-- **A maximal subfield of the endomorphisms of an irreducible representation** (Isaacs,
Chapter 10; Serre, §12.2). For an irreducible representation `U` over `F`, a commutative
subalgebra `L` of maximal dimension among the commutative subalgebras of equivariant endomorphisms
is a field of finite degree over `F`, equal to its own centralizer among the equivariant
endomorphisms, so `U` is a representation over `L` whose equivariant endomorphisms are the scalars,
and the character of `U` is `Tr_{L/F}` of its character over `L`. -/
lemma exists_finrank_hom_self_eq_one_character_eq_trace [Simple U] : ∃ (L : Type u) (_ : Field L)
    (_ : Algebra F L) (_ : FiniteDimensional F L) (X : FDRep L G), finrank L (X ⟶ X) = 1 ∧
      ∀ g, U.character g = Algebra.trace F L (X.character g) := by
  have hU : IsIrreducible U.ρ := (simple_iff_isIrreducible U).mp ‹_›
  have : Nontrivial U := hU.nontrivial
  have hunit (d : Module.End F U) (hd : ∀ g, Commute d (U.ρ g)) (h0 : d ≠ 0) : IsUnit d :=
    d.isUnit_iff.mpr <| (IsIrreducible.bijective_or_eq_zero
      (d.intertwiningMap_of_isIntertwiningMap U.ρ U.ρ fun g v ↦ congr($(hd g) v))).resolve_right
        fun h ↦ h0 (LinearMap.ext fun v ↦ congr($h v))
  let P : Subalgebra F (Module.End F U) → Prop :=
    fun E ↦ (∀ x ∈ E, ∀ g, Commute x (U.ρ g)) ∧ ∀ x ∈ E, ∀ y ∈ E, Commute x y
  have hbot : P ⊥ := by
    refine ⟨fun x hx g ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rcases Algebra.mem_bot.mp hx with ⟨a, rfl⟩
      exact Algebra.commute_algebraMap_left a _
    · rcases Algebra.mem_bot.mp hx with ⟨a, rfl⟩
      exact Algebra.commute_algebraMap_left a y
  rcases TauCeti.exists_forall_finrank_le F (Module.End F U) P ⟨⊥, hbot⟩ with ⟨E, ⟨hEρ, hEcomm⟩, hE⟩
  have hself (d : Module.End F U) (hd : ∀ g, Commute d (U.ρ g)) (hdE : ∀ x ∈ E, Commute d x) :
      d ∈ E := by
    have hgen : ∀ a ∈ insert d (E : Set (Module.End F U)), ∀ b ∈ insert d (E : Set _),
        Commute a b := by
      rintro a (rfl | ha) b (rfl | hb)
      · exact Commute.refl _
      · exact hdE b hb
      · exact (hdE a ha).symm
      · exact hEcomm a ha b hb
    have hA : P (Algebra.adjoin F (insert d (E : Set (Module.End F U)))) := by
      refine ⟨fun x hx g ↦ (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx ?_).symm,
        fun x hx y hy ↦ Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy fun c hc ↦
          (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx fun b hb ↦ hgen c hc b hb).symm⟩
      rintro b (rfl | hb)
      · exact (hd g).symm
      · exact (hEρ b hb g).symm
    exact Subalgebra.mem_of_finrank_adjoin_insert_le (hE _ hA)
  have hinv (x : Module.End F U) (hx : x ∈ E) (h0 : x ≠ 0) : ∃ y ∈ E, x * y = 1 := by
    rcases hunit x (hEρ x hx) h0 with ⟨u, rfl⟩
    exact ⟨_, hself _ (fun g ↦ (hEρ _ hx g).units_inv_left)
      (fun y hy ↦ (hEcomm _ hx y hy).units_inv_left), u.mul_inv⟩
  have hfield : IsField E := by
    refine ⟨⟨0, 1, zero_ne_one⟩, fun x y ↦ Subtype.ext (hEcomm x x.2 y y.2), fun {x} hx ↦ ?_⟩
    rcases hinv x x.2 fun h ↦ hx (Subtype.ext h) with ⟨y, hy, hxy⟩
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
  let _ : Field E := hfield.toField
  rcases U.exists_finrank_hom_self_eq_one_of_algHom E.val (fun x g ↦ hEρ x x.2 g)
    fun d hd hdE ↦ (Subalgebra.range_val E).symm ▸ hself d hd fun x hx ↦ hdE ⟨x, hx⟩ with ⟨X, hX⟩
  exact ⟨E, _, _, FiniteDimensional.finiteDimensional_subalgebra E, X, hX⟩

end FDRep
