import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.ComplexMultiplication.Basic
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.CyclicExists
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.EndomorphismCharZero
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Cyclic

/-!
# Cyclic isogenies and their degrees

Let `W₁` and `W₂` be isogenous elliptic curves over a field `K`. There is a cyclic isogeny `W₁ → W₂`
(`WeierstrassCurve.IsIsogenous.exists_isCyclic`), and this file is about its degree (LMFDB
`ec.isogeny`).

Suppose that `K` has characteristic zero and that `W₂` has no complex multiplication over `K`: every
endomorphism of `W₂` over `K` is multiplication by an integer. Then the morphisms `W₁ → W₂` over `K`
are the integer multiples `n • f` of one of them (Tau Ceti's
`TauCeti.Isogeny.Hom.exists_generator_of_surjective_intCast`), and `n • f` is cyclic only for
`n = ±1` (`TauCeti.Isogeny.IsCyclic.natAbs_eq_one`). So all the cyclic isogenies `W₁ → W₂` have the
degree of `f`: between two isogenous curves without complex multiplication over `K` there is a
unique degree of cyclic isogeny.

Complex multiplication is an isogeny invariant: an isogeny `φ : W₁ → W₂` embeds the endomorphisms of
`W₁` into the morphisms `W₁ → W₂`, by `g ↦ φ ∘ g`, and a ring whose additive group is cyclic is a
quotient of `ℤ`. So in the isogeny class of a curve without complex multiplication over `K`, the
degrees of the cyclic isogenies between curves in two isomorphism classes are the single entry of
the isogeny matrix, and the degrees of the cyclic isogenies within the class are the entries of the
matrix. Over a number field the class is finite by a theorem of Shafarevich
(`WeierstrassCurve.finite_isogenyClass`); whenever the class is finite, so are these degrees, and
the isogeny class degree (LMFDB `ec.isogeny_class_degree`) is their least common multiple
(`WeierstrassCurve.isogenyClassDegree_eq_lcm`).

If `W₁` and `W₂` have complex multiplication over `K`, still in characteristic zero, the morphisms
`W₁ → W₂` form a free abelian group of rank `2`, as the endomorphisms of `W₂` do. For a basis `f`,
`g` of it, no `f + n • g` is a proper multiple, so it is a cyclic isogeny, and its degree is a
quadratic polynomial in `n` with leading coefficient `deg g > 0`. So there are cyclic isogenies
`W₁ → W₂` of infinitely many degrees.

In characteristic `p` this holds for all isogenous curves, with or without complex multiplication:
if `ψ : W₁ → W₂` is cyclic, then so is `[pᵏ] ∘ ψ`, of degree `p²ᵏ deg ψ`
(`TauCeti.Isogeny.isCyclic_mulByIntIsogenyOfNeZero_comp_iff`). In both cases the degrees of the
cyclic isogenies within the isogeny class have no positive common multiple, and the isogeny class
degree is then `0` here.

## Main results

* `Int.cast_surjective_of_isAddCyclic`: a ring whose additive group is cyclic is a quotient of `ℤ`.
* `TauCeti.Isogeny.IsCyclic.degree_eq`: over a field of characteristic zero, two cyclic isogenies
  `W₁ → W₂` have the same degree when `W₂` has no complex multiplication.
* `WeierstrassCurve.IsIsogenous.hasCM_iff`: of two isogenous elliptic curves, either both or neither
  have complex multiplication.
* `WeierstrassCurve.IsIsogenous.existsUnique_isCyclic_degree`: over a field of characteristic zero,
  two isogenous elliptic curves without complex multiplication have a unique degree of cyclic
  isogeny between them.
* `WeierstrassCurve.IsIsogenous.infinite_setOfPred_isCyclic_degree_of_charP`: over a field of
  characteristic `p`, there are cyclic isogenies of infinitely many degrees between any two
  isogenous elliptic curves.
* `WeierstrassCurve.IsIsogenous.finrank_hom_eq_two`: over a field of characteristic zero, the
  morphisms between two isogenous elliptic curves with complex multiplication have rank `2`.
* `WeierstrassCurve.IsIsogenous.infinite_setOfPred_isCyclic_degree`: between two isogenous elliptic
  curves with complex multiplication there are cyclic isogenies of infinitely many degrees.
* `WeierstrassCurve.IsomorphismClass.cyclicIsogenyDegrees_eq_singleton`: over a field of
  characteristic zero, in the isogeny class of an elliptic curve without complex multiplication, the
  degree of the cyclic isogenies between curves in two isomorphism classes is the entry of the
  isogeny matrix.
* `WeierstrassCurve.isogenyClassCyclicDegrees_eq_range`: the degrees of the cyclic isogenies within
  such a class are the entries of the isogeny matrix.
* `WeierstrassCurve.finite_isogenyClassCyclicDegrees`: they are finitely many when the isogeny class
  is finite.
* `WeierstrassCurve.HasCM.isogenyClassDegree_eq_zero`: the isogeny class degree of a curve with
  complex multiplication is `0`.
* `WeierstrassCurve.isogenyClassDegree_eq_zero_of_charP`: over a field of characteristic `p`, the
  isogeny class degree of every elliptic curve is `0`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.2(b), III.6.3, III.6.4
  and III.9.4.
-/

open TauCeti Isogeny WeierstrassCurve

open scoped Classical

/-- **A ring whose additive group is cyclic is a quotient of `ℤ`**: if `g` generates it, with
`1 = e • g` and `g * g = c • g`, then `g = (e • g) * g = e • c • g = c • 1 = c`. -/
lemma Int.cast_surjective_of_isAddCyclic {R : Type*} [Ring R] [IsAddCyclic R] :
    Function.Surjective (Int.cast : ℤ → R) := by
  rcases IsAddCyclic.exists_generator (α := R) with ⟨g, hg⟩
  rcases AddSubgroup.mem_zmultiples_iff.mp (hg 1) with ⟨e, he⟩
  rcases AddSubgroup.mem_zmultiples_iff.mp (hg (g * g)) with ⟨c, hc⟩
  have hgc : g = c := by
    rw [← one_mul g, ← he, smul_mul_assoc, ← hc, smul_comm, he, zsmul_one]
  intro x
  rcases AddSubgroup.mem_zmultiples_iff.mp (hg x) with ⟨m, rfl⟩
  exact ⟨m * c, by rw [Int.cast_mul, hgc, zsmul_eq_mul]⟩

variable {K : Type*} [Field K] {W W₁ W₂ : WeierstrassCurve K} [W.IsElliptic] [W₁.IsElliptic]
  [W₂.IsElliptic] {φ ψ : Isogeny W₁.toAffine W₂.toAffine}

namespace TauCeti.Isogeny

variable [CharZero K] in
/-- **Two cyclic isogenies into a curve without complex multiplication have the same degree** (LMFDB
`ec.isogeny`), over a field of characteristic zero: they are `±g` for a generator `g` of the cyclic
group of morphisms `W₁ → W₂`. -/
lemma IsCyclic.degree_eq (hW : ¬W₂.HasCM) (hφ : φ.IsCyclic) (hψ : ψ.IsCyclic) :
    φ.degree = ψ.degree := by
  rcases Hom.exists_generator_of_surjective_intCast (not_exists_not.mp hW)
    (Hom.ofIsogeny_ne_zero φ) with ⟨g, -, hg⟩
  have key {χ : Isogeny W₁.toAffine W₂.toAffine} (hχ : χ.IsCyclic) : χ.degree = g.degree := by
    rcases (hg (Hom.ofIsogeny χ)).exists with ⟨a, ha⟩
    have ha0 : a ≠ 0 := fun h ↦ Hom.ofIsogeny_ne_zero χ <| by rw [← ha, h, zero_smul]
    rw [← Hom.degree_ofIsogeny, ← ha, Hom.degree_zsmul,
      hχ.natAbs_eq_one (Int.cast_ne_zero.mpr ha0) ha.symm, one_pow, one_mul]
  exact (key hφ).trans (key hψ).symm

end TauCeti.Isogeny

namespace WeierstrassCurve

lemma IsIsogenous.not_hasCM (h : W₁.IsIsogenous W₂) (hW : ¬W₂.HasCM) : ¬W₁.HasCM := by
  rcases h with ⟨α⟩
  have : IsAddCyclic (Hom W₁.toAffine W₂.toAffine) :=
    Hom.isAddCyclic_of_surjective_intCast (not_exists_not.mp hW)
  have : IsAddCyclic (Hom W₁.toAffine W₁.toAffine) :=
    isAddCyclic_of_injective (Hom.compLeftHom (Hom.ofIsogeny α)) <|
      (injective_iff_map_eq_zero _).mpr fun _ hg ↦
        (Hom.comp_eq_zero_iff.mp hg).resolve_left (Hom.ofIsogeny_ne_zero α)
  exact not_exists_not.mpr Int.cast_surjective_of_isAddCyclic

/-- **Complex multiplication is an isogeny invariant** (LMFDB `ec.isogeny`): an isogeny
`α : W₁ → W₂` embeds the endomorphisms of `W₁` into the morphisms `W₁ → W₂`, which form a cyclic
group when `W₂` has no complex multiplication, and a ring whose additive group is cyclic is a
quotient of `ℤ`. -/
lemma IsIsogenous.hasCM_iff (h : W₁.IsIsogenous W₂) : W₁.HasCM ↔ W₂.HasCM :=
  ⟨not_imp_not.mp h.not_hasCM, not_imp_not.mp h.symm.not_hasCM⟩

variable [CharZero K] in
/-- **Between two isogenous curves without complex multiplication there is a unique degree of cyclic
isogeny** (LMFDB `ec.isogeny`), over a field of characteristic zero. This fails for all isogenous
curves in characteristic `p` (`infinite_setOfPred_isCyclic_degree_of_charP`). -/
lemma IsIsogenous.existsUnique_isCyclic_degree (h : W₁.IsIsogenous W₂) (hW : ¬W₂.HasCM) :
    ∃! d : ℕ, ∃ α : Isogeny W₁.toAffine W₂.toAffine, α.IsCyclic ∧ α.degree = d := by
  rcases h.exists_isCyclic with ⟨α, hα⟩
  exact ⟨α.degree, ⟨α, hα, rfl⟩, fun _ ⟨β, hβ, hβd⟩ ↦ hβd ▸ hβ.degree_eq hW hα⟩

/-- **Between any two isogenous curves in characteristic `p` there are cyclic isogenies of
infinitely many degrees** (LMFDB `ec.isogeny`), with or without complex multiplication: if `ψ` is a
cyclic isogeny between them, so is `[pᵏ] ∘ ψ`, of degree `p²ᵏ deg ψ`. -/
lemma IsIsogenous.infinite_setOfPred_isCyclic_degree_of_charP (p : ℕ) [Fact p.Prime] [CharP K p]
    (h : W₁.IsIsogenous W₂) :
    {d : ℕ | ∃ α : Isogeny W₁.toAffine W₂.toAffine, α.IsCyclic ∧ α.degree = d}.Infinite := by
  rcases h.exists_isCyclic with ⟨ψ, hψ⟩
  have hp : p.Prime := Fact.out
  have : ExpChar K p := .prime hp
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (p ^ k) ^ 2 * ψ.degree)
    (fun k l hkl ↦ Nat.pow_right_injective hp.two_le <| Nat.pow_left_injective two_ne_zero <|
      Nat.eq_of_mul_eq_mul_right ψ.degree_pos hkl) fun k ↦ ?_
  have hk : ((p ^ k : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hp.ne_zero)
  refine ⟨_, (isCyclic_mulByIntIsogenyOfNeZero_comp_iff p hk).mpr ⟨hψ, k, Int.natAbs_natCast _⟩, ?_⟩
  rw [← Hom.degree_ofIsogeny, ofIsogeny_mulByIntIsogenyOfNeZero_comp, Hom.degree_zsmul,
    Hom.degree_ofIsogeny, Int.natAbs_natCast]

variable [CharZero K] in
lemma IsIsogenous.module_finite_hom (h : W₁.IsIsogenous W₂) :
    Module.Finite ℤ (Hom W₁.toAffine W₂.toAffine) :=
  h.symm.elim fun β ↦ .of_injective (Hom.ofIsogeny β).compRightHom.toIntLinearMap <|
    Hom.compRightHom_injective <| Hom.ofIsogeny_ne_zero β

variable [CharZero K] in
/-- **The morphisms between two isogenous curves with complex multiplication form a group of rank
`2`**, over a field of characteristic zero: composition with isogenies `W₁ → W₂` and `W₂ → W₁`
embeds this group and the endomorphism ring of `W₂` into each other. -/
lemma IsIsogenous.finrank_hom_eq_two (h : W₁.IsIsogenous W₂) (hW : W₂.HasCM) :
    Module.finrank ℤ (Hom W₁.toAffine W₂.toAffine) = 2 := by
  have : Module.Finite ℤ (Hom W₁.toAffine W₂.toAffine) := h.module_finite_hom
  rcases h, h.symm, hW with ⟨⟨α⟩, ⟨β⟩, _, hw⟩
  rw [← Affine.finrank_hom_eq_two hw]
  refine le_antisymm ?_ ?_
  · exact (Hom.ofIsogeny β).compRightHom.toIntLinearMap.finrank_le_finrank_of_injective <|
      Hom.compRightHom_injective <| Hom.ofIsogeny_ne_zero β
  · exact (Hom.ofIsogeny α).compRightHom.toIntLinearMap.finrank_le_finrank_of_injective <|
      Hom.compRightHom_injective <| Hom.ofIsogeny_ne_zero α

/-- **Between two isogenous curves with complex multiplication there are cyclic isogenies of
infinitely many degrees** (LMFDB `ec.isogeny`). In characteristic zero, if `f` and `g` form a basis
of the group of morphisms `W₁ → W₂`, no `f + n • g` is a proper multiple, so it is a cyclic isogeny,
and its degree is a quadratic polynomial in `n` with leading coefficient `deg g > 0`. In
characteristic `p` this is `infinite_setOfPred_isCyclic_degree_of_charP`. -/
lemma IsIsogenous.infinite_setOfPred_isCyclic_degree (h : W₁.IsIsogenous W₂) (hW : W₂.HasCM) :
    {d : ℕ | ∃ α : Isogeny W₁.toAffine W₂.toAffine, α.IsCyclic ∧ α.degree = d}.Infinite := by
  rcases (CharP.exists' K).symm with ⟨p, _, _⟩ | _
  · exact h.infinite_setOfPred_isCyclic_degree_of_charP p
  have : Module.Finite ℤ (Hom W₁.toAffine W₂.toAffine) := h.module_finite_hom
  let b : Module.Basis (Fin 2) ℤ (Hom W₁.toAffine W₂.toAffine) :=
    Module.finBasisOfFinrankEq ℤ _ <| h.finrank_hom_eq_two hW
  let t : ℤ := QuadraticMap.polar (Hom.degreeForm W₁.toAffine W₂.toAffine) (b 0) (b 1)
  have hdvd (n m : ℤ) (χ : Hom W₁.toAffine W₂.toAffine) (hm : b 0 + n • b 1 = m • χ) : m ∣ 1 :=
    ⟨b.repr χ 0, by simpa using congrArg (b.repr · 0) hm⟩
  have hne (n : ℤ) : b 0 + n • b 1 ≠ 0 := fun h0 ↦
    one_ne_zero <| zero_dvd_iff.mp <| hdvd n 0 0 <| h0.trans (zero_smul ℤ _).symm
  have hcyc (n : ℤ) : (Hom.toIsogeny (hne n)).IsCyclic := by
    refine by_contra fun hn ↦ ?_
    rcases exists_ofIsogeny_eq_zsmul_of_not_isCyclic hn with ⟨p, hp, -, χ, hχ⟩
    rw [Hom.ofIsogeny_toIsogeny] at hχ
    exact hp.ne_one <| Nat.dvd_one.mp <| Int.natCast_dvd_natCast.mp <| hdvd n p _ hχ
  have hdeg (n : ℤ) :
      ((b 0 + n • b 1).degree : ℤ) = (b 0).degree + n * n * (b 1).degree + n * t := by
    rw [← Hom.degreeForm_apply, QuadraticMap.map_add (Hom.degreeForm _ _), QuadraticMap.map_smul,
      QuadraticMap.polar_smul_right, Hom.degreeForm_apply, Hom.degreeForm_apply, smul_eq_mul,
      smul_eq_mul]
  have h1 : 1 ≤ ((b 1).degree : ℤ) := Nat.one_le_cast.mpr <| Nat.one_le_iff_ne_zero.mpr <|
    (Hom.degree_eq_zero_iff _).not.mpr <| b.ne_zero 1
  refine Set.infinite_of_forall_exists_gt fun d ↦ ⟨(b 0 + (|t| + d + 1) • b 1).degree,
    ⟨_, hcyc _, by rw [← Hom.degree_ofIsogeny, Hom.ofIsogeny_toIsogeny]⟩, Int.ofNat_lt.mp ?_⟩
  rw [hdeg]
  nlinarith [neg_abs_le t, abs_nonneg t]

variable [CharZero K] in
/-- **In the isogeny class of a curve without complex multiplication, the cyclic isogenies between
curves in two isomorphism classes have a single degree** (LMFDB `ec.isogeny`), the entry of the
isogeny matrix, over a field of characteristic zero. -/
lemma IsomorphismClass.cyclicIsogenyDegrees_eq_singleton (hW : ¬W.HasCM) (c c' : W.isogenyClass) :
    c.1.cyclicIsogenyDegrees c'.1 = {W.isogenyMatrix c c'} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨(isLeast_isogenyMatrix c c').1, ?_⟩
  rcases c with ⟨c, hc⟩
  rcases c' with ⟨c', hc'⟩
  rintro _ ⟨V₁, V₂, _, _, rfl, rfl, α, hα, rfl⟩
  rcases exists_isCyclic_degree_eq_isogenyMatrix hc hc' with ⟨β, hβ, hβd⟩
  exact (hα.degree_eq ((mk_mem_isogenyClass_iff.mp hc').hasCM_iff.not.mp hW) hβ).trans hβd

variable [CharZero K] in
/-- **The degrees of the cyclic isogenies within the isogeny class of a curve without complex
multiplication are the entries of the isogeny matrix** (LMFDB `ec.isogeny_class_degree`), over a
field of characteristic zero. -/
lemma isogenyClassCyclicDegrees_eq_range (hW : ¬W.HasCM) :
    W.isogenyClassCyclicDegrees = Set.range (Function.uncurry W.isogenyMatrix) := by
  ext d
  refine ⟨fun hd ↦ ?_, ?_⟩
  · rcases Set.mem_iUnion₂.mp hd with ⟨c, hc, hd⟩
    rcases Set.mem_iUnion₂.mp hd with ⟨c', hc', hd⟩
    rw [IsomorphismClass.cyclicIsogenyDegrees_eq_singleton hW ⟨c, hc⟩ ⟨c', hc'⟩,
      Set.mem_singleton_iff] at hd
    exact ⟨(⟨c, hc⟩, ⟨c', hc'⟩), hd.symm⟩
  · rintro ⟨⟨c, c'⟩, rfl⟩
    exact Set.mem_iUnion₂_of_mem c.2 <| Set.mem_iUnion₂_of_mem c'.2 (isLeast_isogenyMatrix c c').1

variable [CharZero K] in
/-- **A finite isogeny class without complex multiplication has finitely many degrees of cyclic
isogenies** (LMFDB `ec.isogeny_class_degree`), over a field of characteristic zero: they are the
entries of the isogeny matrix. Over a number field every isogeny class is finite by a theorem of
Shafarevich (`WeierstrassCurve.finite_isogenyClass`). The isogeny class degree is then their least
common multiple (`WeierstrassCurve.isogenyClassDegree_eq_lcm`). -/
lemma finite_isogenyClassCyclicDegrees (hW : ¬W.HasCM) (h : W.isogenyClass.Finite) :
    W.isogenyClassCyclicDegrees.Finite := by
  have : Finite W.isogenyClass := h.to_subtype
  exact isogenyClassCyclicDegrees_eq_range hW ▸ Set.finite_range _

lemma isogenyClassDegree_eq_zero_of_infinite (h : {d : ℕ | ∃ α : Isogeny W.toAffine W.toAffine,
    α.IsCyclic ∧ α.degree = d}.Infinite) : W.isogenyClassDegree = 0 := by
  refine by_contra fun h0 ↦ h <| (Set.finite_Iic W.isogenyClassDegree).subset fun d hd ↦
    Nat.le_of_dvd (Nat.pos_of_ne_zero h0) <| dvd_isogenyClassDegree ?_ h0
  exact Set.mem_iUnion₂_of_mem (mk_mem_isogenyClass_self W) <| Set.mem_iUnion₂_of_mem
    (mk_mem_isogenyClass_self W) <| IsomorphismClass.mk_mem_cyclicIsogenyDegrees_iff.mpr hd

/-- **The isogeny class degree of a curve with complex multiplication is `0`** (LMFDB
`ec.isogeny_class_degree`): the cyclic isogenies within the isogeny class have infinitely many
degrees, which have no positive common multiple. -/
lemma HasCM.isogenyClassDegree_eq_zero (hW : W.HasCM) : W.isogenyClassDegree = 0 :=
  isogenyClassDegree_eq_zero_of_infinite <|
    (IsIsogenous.refl W).infinite_setOfPred_isCyclic_degree hW

variable (W) in
/-- **The isogeny class degree of every curve in characteristic `p` is `0`** (LMFDB
`ec.isogeny_class_degree`): the cyclic isogenies within the isogeny class have infinitely many
degrees, which have no positive common multiple. -/
lemma isogenyClassDegree_eq_zero_of_charP (p : ℕ) [Fact p.Prime] [CharP K p] :
    W.isogenyClassDegree = 0 :=
  isogenyClassDegree_eq_zero_of_infinite <|
    (IsIsogenous.refl W).infinite_setOfPred_isCyclic_degree_of_charP p

end WeierstrassCurve
