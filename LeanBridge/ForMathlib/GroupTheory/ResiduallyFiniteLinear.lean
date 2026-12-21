import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Index
import TauCeti.GroupTheory.Index.Basic
import TauCeti.RingTheory.Jacobson.Int

/-!
# Finitely generated linear groups are residually finite

Mal'cev proved in 1940 that a finitely generated group `G` of invertible matrices is residually
finite: every element other than `1` survives in a finite quotient of `G`. This file proves it for
matrices over any commutative ring `A`.

The entries of the matrices of a finite set of generators generate a subring `R` of `A` that is
finitely generated over `ℤ`, and all elements of `G` have their entries in `R`. If `g ≠ 1`, some
entry of `g - 1` is a nonzero `a ∈ R`. By Krull's intersection theorem there are a maximal ideal `m`
of `R` and a power `mᵏ` with `a ∉ mᵏ`. The residue field `R / m` is finite, hence so are `R / mᵏ`
and the group of invertible matrices over it, in which the image of `g` is not `1`.

The group `PSL(n, A)` is linear too, as it acts faithfully on the matrices by conjugation. So its
finitely generated subgroups are residually finite.

An infinite residually finite group has normal subgroups of arbitrarily large finite index.

## Main results

* `Ideal.exists_finite_quotient_notMem`: a nonzero element of a commutative ring of finite type over
  `ℤ` is nonzero modulo an ideal with finite quotient.
* `Matrix.residuallyFinite_of_injective`: Mal'cev's theorem for a finitely generated group of
  matrices over a commutative ring.
* `Representation.residuallyFinite_of_injective`: a finitely generated group with a faithful
  representation on a finite free module over a commutative ring is residually finite.
* `Matrix.ProjectiveSpecialLinearGroup.residuallyFinite_of_injective`: a finitely generated group
  that embeds in `PSL(n, A)` is residually finite.
* `Group.exists_finiteIndexNormalSubgroup_lt_index`: an infinite residually finite group has normal
  subgroups of arbitrarily large finite index.

## References

* A. I. Mal'cev, *On isomorphic matrix representations of infinite groups*, Mat. Sb. 8 (50) (1940),
  405–422.
* R. C. Lyndon, P. E. Schupp, *Combinatorial Group Theory*, Springer, 1977, Proposition III.7.11.
-/

open Algebra Function Ideal Module

variable {G A n : Type*} [Group G] [CommRing A] [Fintype n] [DecidableEq n]

namespace Ideal

/-- A nonzero element `a` of a commutative ring `A` of finite type over `ℤ` is nonzero modulo some
ideal with finite quotient: a power of a maximal ideal that contains the annihilator of `a`. -/
lemma exists_finite_quotient_notMem [FiniteType ℤ A] {a : A} (ha : a ≠ 0) :
    ∃ I : Ideal A, Finite (A ⧸ I) ∧ a ∉ I := by
  have : IsNoetherianRing A := FiniteType.isNoetherianRing ℤ A
  rcases exists_le_maximal _ ((torsionOf_eq_top_iff A a).not.mpr ha) with ⟨m, hm, hle⟩
  have : Finite (A ⧸ m) := m.finite_quotient_of_isMaximal_of_finiteType_int
  by_contra! h
  have hpow (k : ℕ) : a ∈ m ^ k := h _ (finite_quotient_pow (IsNoetherian.noetherian m) k)
  rcases (m.mem_iInf_smul_pow_eq_bot_iff a).mp (by simpa using hpow) with ⟨r, hr⟩
  have hr' : 1 - (r : A) ∈ m := hle (by rw [mem_torsionOf_iff, sub_smul, one_smul, hr, sub_self])
  exact hm.ne_top <| (eq_top_iff_one m).mpr <| by simpa using m.add_mem hr' r.2

end Ideal

namespace Matrix

/-- **Mal'cev's theorem**: a finitely generated group `G` that embeds in the monoid of `n × n`
matrices over a commutative ring `A`, hence in `GL(n, A)`, is residually finite. -/
lemma residuallyFinite_of_injective [Group.FG G] {f : G →* Matrix n n A} (hf : Injective f) :
    Group.ResiduallyFinite G := by
  rcases Monoid.exists_finite_of_isMulFG G with ⟨S, hS, hS'⟩
  let R : Subalgebra ℤ A := adjoin ℤ ((fun p : G × n × n ↦ f p.1 p.2.1 p.2.2) '' S ×ˢ Set.univ)
  have : FiniteType ℤ R := .adjoin_of_finite ((hS.prod Set.finite_univ).image _)
  have hR : Submonoid.closure S ≤ R.toSubring.matrix.toSubmonoid.comap f :=
    Submonoid.closure_le.mpr fun s hs i j ↦ subset_adjoin ⟨(s, i, j), ⟨hs, trivial⟩, rfl⟩
  have hmem (g : G) (i j : n) : f g i j ∈ R := hR (hS' ▸ Submonoid.mem_top g) i j
  let φ : G →* Matrix n n R :=
    { toFun := fun g ↦ .of fun i j ↦ ⟨f g i j, hmem g i j⟩
      map_one' := by ext i j; rcases eq_or_ne i j with rfl | h <;> simp [*]
      map_mul' := fun g h ↦ by ext i j; simp [Matrix.mul_apply] }
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom fun g hg ↦ ?_
  have hφ : ∃ i j, φ g i j ≠ (1 : Matrix n n R) i j := by
    by_contra! h
    refine hg (hf ?_)
    ext i j
    simpa [φ, Matrix.one_apply, apply_ite] using congr($(h i j).1)
  rcases hφ with ⟨i, j, hij⟩
  rcases exists_finite_quotient_notMem (sub_ne_zero.mpr hij) with ⟨I, hI, hij⟩
  refine ⟨(Matrix n n (R ⧸ I))ˣ, inferInstance, inferInstance,
    ((Ideal.Quotient.mk I).mapMatrix.toMonoidHom.comp φ).toHomUnits, fun h ↦ hij ?_⟩
  have h' : (Ideal.Quotient.mk I).mapMatrix (φ g) i j = (1 : Matrix n n (R ⧸ I)) i j :=
    congr($(h).1 i j)
  rw [← Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  simpa [Matrix.one_apply] using h'

end Matrix

namespace Representation

/-- A finitely generated group with a faithful representation on a finite free module over a
commutative ring is residually finite. -/
lemma residuallyFinite_of_injective {M : Type*} [AddCommGroup M] [Module A M] [Module.Free A M]
    [Module.Finite A M] [Group.FG G] {ρ : Representation A G M} (hρ : Injective ρ) :
    Group.ResiduallyFinite G := by
  classical
  let e : Module.End A M ≃ₐ[A] Matrix _ _ A :=
    LinearMap.toMatrixAlgEquiv (Free.chooseBasis A M)
  exact Matrix.residuallyFinite_of_injective (f := e.toMonoidHom.comp ρ) (e.injective.comp hρ)

end Representation

namespace Matrix.ProjectiveSpecialLinearGroup

/-- A finitely generated group that embeds in `PSL(n, A)`, for a commutative ring `A`, is residually
finite: `PSL(n, A)` acts faithfully on the matrices by conjugation. -/
lemma residuallyFinite_of_injective [Group.FG G] {f : G →* ProjectiveSpecialLinearGroup n A}
    (hf : Injective f) : Group.ResiduallyFinite G := by
  let c : SpecialLinearGroup n A →* Module.End A (Matrix n n A) :=
    (DistribMulAction.toModuleEnd A (Matrix n n A)).comp
      (ConjAct.toConjAct.toMonoidHom.comp (SpecialLinearGroup.toGL : _ →* GL n A))
  have hc' (g : SpecialLinearGroup n A) : g ∈ c.ker ↔ ∀ X : Matrix n n A, g * X = X * g :=
    LinearMap.ext_iff.trans <| forall_congr' fun _ ↦
      (SpecialLinearGroup.toGL g).mul_inv_eq_iff_eq_mul
  have hc : Subgroup.center (SpecialLinearGroup n A) = c.ker := by
    ext g
    rw [hc']
    refine ⟨fun hg X ↦ ?_, fun hg ↦ Subgroup.mem_center_iff.mpr fun h ↦ ?_⟩
    · rcases SpecialLinearGroup.mem_center_iff.mp hg with ⟨r, -, hr⟩
      rw [← hr, scalar_commute r (Commute.all r) X]
    · exact Subtype.ext (hg h).symm
  exact Representation.residuallyFinite_of_injective (ρ := (QuotientGroup.lift _ c hc.le).comp f)
    (((QuotientGroup.injective_lift_iff _ c hc.le).mpr hc).comp hf)

end Matrix.ProjectiveSpecialLinearGroup

namespace Group

/-- An infinite residually finite group has normal subgroups of arbitrarily large finite index. -/
lemma exists_finiteIndexNormalSubgroup_lt_index [Infinite G] [ResiduallyFinite G] (N : ℕ) :
    ∃ H : FiniteIndexNormalSubgroup G, N < H.toSubgroup.index := by
  induction N with
  | zero => exact ⟨.ofSubgroup ⊤, by simp⟩
  | succ N ih =>
    rcases ih with ⟨H, hH⟩
    have : Infinite H.toSubgroup := H.toSubgroup.infinite_of_finiteIndex
    rcases exists_ne (1 : H.toSubgroup) with ⟨h, hh⟩
    rcases exists_finiteIndexNormalSubgroup_notMem (h : G) (by simpa using hh) with ⟨K, hK⟩
    have hlt : H.toSubgroup ⊓ K.toSubgroup < H.toSubgroup := inf_lt_left.mpr fun hle ↦ hK (hle h.2)
    exact ⟨H ⊓ K, (Nat.succ_le_of_lt hH).trans_lt (Subgroup.index_strictAnti hlt)⟩

end Group
