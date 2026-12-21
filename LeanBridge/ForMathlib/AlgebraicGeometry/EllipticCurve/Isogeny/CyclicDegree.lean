import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.ComplexMultiplication.Basic
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.CyclicExists
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.EndomorphismCharZero
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Cyclic

/-!
# Cyclic isogenies and their degrees

Over a field `K` of characteristic zero, every isogeny `φ` is `[m] ∘ ψ` for an integer `m ≥ 1` and a
cyclic isogeny `ψ` (LMFDB `ec.isogeny`): if `φ` is not cyclic, it is `[p] ∘ χ` for a prime `p`, as
in the proof of `TauCeti.Isogeny.exists_isCyclic`, and induction on the degree applies to `χ`.

Let `W₁` and `W₂` be elliptic curves over a field `K` of characteristic zero, and suppose that `W₂`
has no complex multiplication over `K`: every endomorphism of `W₂` over `K` is multiplication by an
integer. Then the morphisms `W₁ → W₂` over `K` are the integer multiples `n • f` of one of them (Tau
Ceti's `TauCeti.Isogeny.Hom.exists_generator_of_surjective_intCast`). If an isogeny `n • f` is
cyclic, its kernel over an algebraic closure contains the `n`-torsion of `W₁`, which is `(ℤ/n)²` and
is cyclic only for `n = ±1`. So all the cyclic isogenies `W₁ → W₂` have the degree of `f`: between
two isogenous curves without complex multiplication over `K` there is a unique degree of cyclic
isogeny (LMFDB `ec.isogeny`).

Complex multiplication is an isogeny invariant: an isogeny `φ : W₁ → W₂` embeds the endomorphisms of
`W₁` into the morphisms `W₁ → W₂`, by `g ↦ φ ∘ g`, and a ring whose additive group is cyclic is a
quotient of `ℤ`. So in the isogeny class of a curve without complex multiplication over `K`, the
degrees of the cyclic isogenies between curves in two isomorphism classes are the single entry of
the isogeny matrix, and the degrees of the cyclic isogenies within the class are the entries of the
matrix. Over a number field the class is finite by a theorem of Shafarevich
(`WeierstrassCurve.finite_isogenyClass`); whenever the class is finite, so are these degrees, and
the isogeny class degree (LMFDB `ec.isogeny_class_degree`) is their least common multiple
(`WeierstrassCurve.isogenyClassDegree_eq_lcm`).

If `W₁` and `W₂` are isogenous and have complex multiplication over `K`, the morphisms `W₁ → W₂`
form a free abelian group of rank `2`, as the endomorphisms of `W₂` do. For a basis `f`, `g` of it,
no `f + n • g` is a proper multiple, so it is a cyclic isogeny, and its degree is a quadratic
polynomial in `n` with leading coefficient `deg g > 0`. So there are cyclic isogenies `W₁ → W₂` of
infinitely many degrees (LMFDB `ec.isogeny`), and the degrees of the cyclic isogenies within the
isogeny class have no positive common multiple: the isogeny class degree is then `0` here.

## Main results

* `Int.cast_surjective_of_isAddCyclic`: a ring whose additive group is cyclic is a quotient of `ℤ`.
* `TauCeti.Isogeny.IsCyclic.natAbs_eq_one`: over a field of characteristic zero, a cyclic isogeny
  `n • f` has `n = ±1`.
* `TauCeti.Isogeny.IsCyclic.degree_eq`: over a field of characteristic zero, two cyclic isogenies
  `W₁ → W₂` have the same degree when `W₂` has no complex multiplication.
* `TauCeti.Isogeny.exists_isCyclic_mulByIntIsogenyOfNeZero_comp_eq`: over a field of characteristic
  zero, every isogeny is a cyclic isogeny followed by a multiplication map `[m]`.
* `WeierstrassCurve.IsIsogenous.hasCM_iff`: of two isogenous elliptic curves, either both or neither
  have complex multiplication.
* `WeierstrassCurve.IsIsogenous.existsUnique_isCyclic_degree`: over a field of characteristic zero,
  two isogenous elliptic curves without complex multiplication have a unique degree of cyclic
  isogeny between them.
* `WeierstrassCurve.IsIsogenous.finrank_hom_eq_two`: over a field of characteristic zero, the
  morphisms between two isogenous elliptic curves with complex multiplication have rank `2`.
* `WeierstrassCurve.IsIsogenous.infinite_setOf_isCyclic_degree`: over a field of characteristic
  zero, between two isogenous elliptic curves with complex multiplication there are cyclic isogenies
  of infinitely many degrees.
* `WeierstrassCurve.IsomorphismClass.cyclicIsogenyDegrees_eq_singleton`: in the isogeny class of an
  elliptic curve without complex multiplication, the degree of the cyclic isogenies between curves
  in two isomorphism classes is the entry of the isogeny matrix.
* `WeierstrassCurve.isogenyClassCyclicDegrees_eq_range`: the degrees of the cyclic isogenies within
  the class are the entries of the isogeny matrix.
* `WeierstrassCurve.finite_isogenyClassCyclicDegrees`: they are finitely many when the isogeny class
  is finite.
* `WeierstrassCurve.HasCM.isogenyClassDegree_eq_zero`: over a field of characteristic zero, the
  isogeny class degree of a curve with complex multiplication is `0`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.2(b), III.4.11, III.6.1,
  III.6.3, III.6.4(b) and III.9.4.
-/

open AddSubgroup TauCeti Isogeny WeierstrassCurve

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
  [W₂.IsElliptic] {φ ψ : Isogeny W₁.toAffine W₂.toAffine} {n : ℤ} {f : Hom W₁.toAffine W₂.toAffine}

namespace TauCeti.Isogeny

lemma torsionBy_natAbs_le_geometricKer (h : Hom.ofIsogeny φ = n • f) :
    torsionBy _ n.natAbs ≤ φ.geometricKer := by
  intro P hP
  rw [geometricKer, AddMonoidHom.mem_ker, Hom.pointMapHom_apply, ← Hom.ofIsogeny_map, h,
    Hom.map_zsmul, Hom.zsmul_pointMap, ← Hom.pointMap_zsmul,
    natAbs_nsmul_eq_zero.mp (torsionBy.nsmul_iff.mp hP), Hom.pointMap_zero]

variable [CharZero K] in
/-- **A cyclic isogeny is no proper multiple** (LMFDB `ec.isogeny`), over a field of characteristic
zero: if `φ = n • f` is cyclic, then `n = ±1`, since the kernel of `φ` over an algebraic closure
contains the `n`-torsion, which is `(ℤ/n)²`. -/
lemma IsCyclic.natAbs_eq_one (hφ : φ.IsCyclic) (h : Hom.ofIsogeny φ = n • f) : n.natAbs = 1 := by
  have hn : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr fun hn ↦ Hom.ofIsogeny_ne_zero φ <| by
    rw [h, hn, zero_smul]
  have : NeZero n.natAbs := ⟨hn⟩
  have : IsAddCyclic φ.geometricKer := hφ
  rcases torsion_addEquiv_prod (W₁.map (algebraMap K (AlgebraicClosure K))) n.natAbs
    (Nat.cast_ne_zero.mpr hn) with ⟨e⟩
  have : IsAddCyclic (ZMod n.natAbs × ZMod n.natAbs) :=
    e.isAddCyclic.mp <| isAddCyclic_of_le <| torsionBy_natAbs_le_geometricKer h
  rw [← Nat.coprime_self, ← Nat.card_zmod n.natAbs]
  exact coprime_card_of_isAddCyclic_prod _ _

variable [CharZero K] in
/-- **Two cyclic isogenies into a curve without complex multiplication have the same degree** (LMFDB
`ec.isogeny`), over a field of characteristic zero: they are `±g` for a generator `g` of the cyclic
group of morphisms `W₁ → W₂`. -/
lemma IsCyclic.degree_eq (hW : ¬W₂.HasCM) (hφ : φ.IsCyclic) (hψ : ψ.IsCyclic) :
    φ.degree = ψ.degree := by
  rcases Hom.exists_generator_of_surjective_intCast (not_exists_not.mp hW)
    (Hom.ofIsogeny_ne_zero φ) with ⟨g, -, hg⟩
  rcases (hg (Hom.ofIsogeny φ)).exists with ⟨a, ha⟩
  rcases (hg (Hom.ofIsogeny ψ)).exists with ⟨b, hb⟩
  rw [← Hom.degree_ofIsogeny, ← Hom.degree_ofIsogeny, ← ha, ← hb, Hom.degree_zsmul,
    Hom.degree_zsmul, hφ.natAbs_eq_one ha.symm, hψ.natAbs_eq_one hb.symm]

variable [CharZero K] in
lemma exists_ofIsogeny_eq_zsmul_of_not_isCyclic (hφ : ¬φ.IsCyclic) : ∃ p : ℕ, p.Prime ∧
    ∃ χ : Isogeny W₁.toAffine W₂.toAffine, Hom.ofIsogeny φ = (p : ℤ) • Hom.ofIsogeny χ := by
  rcases exists_prime_torsionBy_le_geometricKer hφ with ⟨p, hp, hle⟩
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hker :
      ((mulByIntIsogenyOfNeZero W₁.toAffine hp0).map (algebraMap K (AlgebraicClosure K))).ker ≤
        (φ.map (algebraMap K (AlgebraicClosure K))).ker := by
    rw [mulByIntIsogeny_map, ker_mulByIntIsogeny_eq_torsionBy, ker_eq_map_ker_toPointHom]
    intro P hP
    rw [mem_map_equiv, AddMonoidHom.mem_ker, ← Hom.pointMap_ofIsogeny_eq_toPointHom]
    exact hle <| torsionBy.nsmul_iff.mpr <| by
      rw [← map_nsmul, torsionBy.nsmul_iff.mp hP, map_zero]
  rcases (existsUnique_comp_eq_iff_ker_le (by
    rw [mulByIntIsogeny_map]
    exact card_ker_mulByIntIsogeny_eq_degree _ (Int.cast_ne_zero.mpr hp0)) _).mpr hker with
    ⟨ξ, hξ, hξu⟩
  rcases (existsUnique_map_eq_iff_galoisFixed _ _ ξ).mpr fun σ ↦ hξu _ <|
    (congrArg (ξ.galoisConj _ _ σ).comp (galoisConj_map_algebraMap _ _
      (mulByIntIsogenyOfNeZero W₁.toAffine hp0) σ).symm).trans <|
    (galoisConj_comp _ _ _ ξ _ σ).symm.trans <|
    (congrArg (galoisConj _ _ · σ) hξ).trans (galoisConj_map_algebraMap _ _ φ σ) with ⟨χ, hχ, -⟩
  refine ⟨p, hp, χ, (Hom.map_inj (algebraMap K (AlgebraicClosure K))).mp ?_⟩
  rw [Hom.map_zsmul, Hom.ofIsogeny_map, Hom.ofIsogeny_map, hχ, ← hξ,
    ← Hom.ofIsogeny_comp_ofIsogeny, mulByIntIsogeny_map, ofIsogeny_mulByIntIsogeny, Hom.comp_zsmul,
    Hom.comp_id]

variable [CharZero K] (φ) in
/-- **Every isogeny is a cyclic isogeny followed by a multiplication map** (LMFDB `ec.isogeny`),
over a field of characteristic zero: `φ = [m] ∘ ψ` for an integer `m ≥ 1` and a cyclic isogeny `ψ`.
If `φ` is not cyclic, its kernel over an algebraic closure contains the `p`-torsion for a prime `p`,
so `φ = [p] ∘ χ` for an isogeny `χ` of degree `deg φ / p²`, and the claim follows by induction on
the degree. -/
lemma exists_isCyclic_mulByIntIsogenyOfNeZero_comp_eq : ∃ (m : ℕ) (hm : (m : ℤ) ≠ 0)
    (ψ : Isogeny W₁.toAffine W₂.toAffine), ψ.IsCyclic ∧
    (mulByIntIsogenyOfNeZero W₂.toAffine hm).comp ψ = φ := by
  generalize hd : φ.degree = d
  induction d using Nat.strong_induction_on generalizing φ with
  | _ d ih =>
    by_cases hφ : φ.IsCyclic
    · refine ⟨1, Nat.cast_ne_zero.mpr one_ne_zero, φ, hφ, Hom.ofIsogeny_injective ?_⟩
      rw [← Hom.ofIsogeny_comp_ofIsogeny, ofIsogeny_mulByIntIsogeny, Hom.zsmul_comp, Hom.id_comp,
        Nat.cast_one, one_smul]
    · rcases exists_ofIsogeny_eq_zsmul_of_not_isCyclic hφ with ⟨p, hp, χ, hχ⟩
      have hχd : χ.degree < d := by
        rw [← hd, ← Hom.degree_ofIsogeny φ, hχ, Hom.degree_zsmul, Hom.degree_ofIsogeny,
          Int.natAbs_natCast]
        exact lt_mul_of_one_lt_left χ.degree_pos (Nat.one_lt_pow two_ne_zero hp.one_lt)
      rcases ih _ hχd χ rfl with ⟨m, hm, ψ, hψ, rfl⟩
      refine ⟨p * m, Nat.cast_ne_zero.mpr (mul_ne_zero hp.ne_zero (Nat.cast_ne_zero.mp hm)), ψ, hψ,
        Hom.ofIsogeny_injective ?_⟩
      rw [hχ, ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.ofIsogeny_comp_ofIsogeny,
        ofIsogeny_mulByIntIsogeny, ofIsogeny_mulByIntIsogeny, Hom.zsmul_comp, Hom.zsmul_comp,
        Hom.id_comp, ← mul_zsmul, Nat.cast_mul]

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
isogeny** (LMFDB `ec.isogeny`), over a field of characteristic zero. -/
lemma IsIsogenous.existsUnique_isCyclic_degree (h : W₁.IsIsogenous W₂) (hW : ¬W₂.HasCM) :
    ∃! d : ℕ, ∃ α : Isogeny W₁.toAffine W₂.toAffine, α.IsCyclic ∧ α.degree = d := by
  rcases h.exists_isCyclic with ⟨α, hα⟩
  exact ⟨α.degree, ⟨α, hα, rfl⟩, fun _ ⟨β, hβ, hβd⟩ ↦ hβd ▸ hβ.degree_eq hW hα⟩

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

variable [CharZero K] in
/-- **Between two isogenous curves with complex multiplication there are cyclic isogenies of
infinitely many degrees** (LMFDB `ec.isogeny`), over a field of characteristic zero: if `f` and `g`
form a basis of the group of morphisms `W₁ → W₂`, no `f + n • g` is a proper multiple, so it is a
cyclic isogeny, and its degree is a quadratic polynomial in `n` with leading coefficient
`deg g > 0`. -/
lemma IsIsogenous.infinite_setOf_isCyclic_degree (h : W₁.IsIsogenous W₂) (hW : W₂.HasCM) :
    {d : ℕ | ∃ α : Isogeny W₁.toAffine W₂.toAffine, α.IsCyclic ∧ α.degree = d}.Infinite := by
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
    rcases exists_ofIsogeny_eq_zsmul_of_not_isCyclic hn with ⟨p, hp, χ, hχ⟩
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

variable [CharZero K] in
/-- **The isogeny class degree of a curve with complex multiplication is `0`** (LMFDB
`ec.isogeny_class_degree`), over a field of characteristic zero: the cyclic isogenies within the
isogeny class have infinitely many degrees, which have no positive common multiple. -/
lemma HasCM.isogenyClassDegree_eq_zero (hW : W.HasCM) : W.isogenyClassDegree = 0 := by
  refine by_contra fun h ↦ (IsIsogenous.refl W).infinite_setOf_isCyclic_degree hW <|
    (Set.finite_Iic W.isogenyClassDegree).subset fun d hd ↦ Nat.le_of_dvd (Nat.pos_of_ne_zero h) <|
      dvd_isogenyClassDegree ?_ h
  exact Set.mem_iUnion₂_of_mem (mk_mem_isogenyClass_self W) <| Set.mem_iUnion₂_of_mem
    (mk_mem_isogenyClass_self W) <| IsomorphismClass.mk_mem_cyclicIsogenyDegrees_iff.mpr hd

end WeierstrassCurve
