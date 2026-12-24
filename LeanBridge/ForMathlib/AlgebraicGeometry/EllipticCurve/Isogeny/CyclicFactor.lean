import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular

/-!
# The cyclic factor of an isogeny

Let `φ : W₁ → W₂` be an isogeny of elliptic curves over a field `K`. Then `φ = [m] ∘ ψ` for an
integer `m ≥ 1` and a cyclic isogeny `ψ` over `K` (LMFDB `ec.isogeny`).

If the kernel of `φ` over an algebraic closure `K̄` is not cyclic, it contains the `p`-torsion of
`W₁` for a prime `p`. This `p` is not the characteristic of `K`, where the `p`-torsion has at most
`p` points. So the `p`-torsion is defined over the separable closure `Kˢ` of `K`, and `φ` factors
through `[p]` over `Kˢ`. The factor is fixed by the Galois conjugations, as `φ` and `[p]` are, so it
descends to an isogeny `χ` over `K` with `φ = p • χ`, and induction on the degree applies to `χ`.

Conversely, if `φ = n • f` is cyclic and `n` is not zero in `K`, then `n = ±1`, since the kernel of
`φ` contains the `n`-torsion of `W₁`, which is `(ℤ/n)²`. So `[n] ∘ ψ` is cyclic exactly when `ψ` is
cyclic and `n` is `±1`, or `±pᵏ` if `K` has characteristic `p`.

## Main results

* `AddCommGroup.isAddCyclic_of_forall_card_torsionBy_le`: a finite abelian group whose `p`-torsion
  has at most `p` elements for every prime `p` is cyclic.
* `TauCeti.Isogeny.mem_ker_iff_pointMap_eq_zero`: the points over `K` whose translations fix the
  functions pulled back along `φ` are those that `φ` sends to the point at infinity.
* `TauCeti.Isogeny.exists_ofIsogeny_eq_zsmul_of_torsionBy_le`: an isogeny whose kernel contains the
  `n`-torsion, for an integer `n` that is not zero in `K`, is `n • χ` for an isogeny `χ`.
* `TauCeti.Isogeny.exists_ofIsogeny_eq_zsmul_of_not_isCyclic`: an isogeny that is not cyclic is
  `p • χ` for an isogeny `χ` and a prime `p` that is not zero in `K`.
* `TauCeti.Isogeny.IsCyclic.natAbs_eq_one`: a cyclic isogeny `n • f`, for an integer `n` that is not
  zero in `K`, has `n = ±1`.
* `TauCeti.Isogeny.exists_isCyclic_mulByIntIsogenyOfNeZero_comp_eq`: every isogeny is a cyclic
  isogeny followed by a multiplication map `[m]`.
* `TauCeti.Isogeny.isCyclic_mulByIntIsogenyOfNeZero_comp_iff`: `[n] ∘ ψ` is cyclic exactly when `ψ`
  is cyclic and `|n|` is a power of the characteristic exponent of `K`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.11, III.4.12, III.6.4.
-/

open AddSubgroup TauCeti Isogeny WeierstrassCurve Affine

open scoped Classical

variable {A K : Type*} [AddCommGroup A] [Finite A] [Field K] {W₁ W₂ : Affine K} [W₁.IsElliptic]
  [W₂.IsElliptic] {φ ψ : Isogeny W₁ W₂} {f : Hom W₁ W₂} {n : ℤ}

namespace AddCommGroup

lemma card_torsionBy_mul_le (p k : ℕ) :
    Nat.card (torsionBy A (p * k : ℕ)) ≤ Nat.card (torsionBy A k) * Nat.card (torsionBy A p) := by
  let f : torsionBy A (p * k : ℕ) →+ A :=
    (nsmulAddMonoidHom k).comp (torsionBy A (p * k : ℕ)).subtype
  have hker : Nat.card f.ker ≤ Nat.card (torsionBy A k) :=
    Nat.card_le_card_of_injective (fun x ↦ ⟨x.1.1, torsionBy.nsmul_iff.mpr x.2⟩) fun x y h ↦
      Subtype.ext <| Subtype.ext <| Subtype.mk.inj h
  have hrange : Nat.card f.range ≤ Nat.card (torsionBy A p) := by
    refine card_le_of_le ?_
    rintro _ ⟨x, rfl⟩
    exact torsionBy.nsmul_iff.mpr <| (smul_smul p k x.1).trans <| torsionBy.nsmul_iff.mp x.2
  rw [← card_ker_mul_card_range f]
  exact Nat.mul_le_mul hker hrange

lemma card_torsionBy_le (h : ∀ p : ℕ, p.Prime → Nat.card (torsionBy A p) ≤ p) {n : ℕ} (hn : 0 < n) :
    Nat.card (torsionBy A n) ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (Nat.succ_le_of_lt hn).eq_or_lt with rfl | hn1
    · refine (card_le_one_iff_eq_bot _).mpr <| eq_bot_iff.mpr fun x hx ↦ ?_
      exact mem_bot.mpr <| (one_nsmul x).symm.trans <| torsionBy.nsmul_iff.mp hx
    · have hp : n.minFac.Prime := Nat.minFac_prime hn1.ne'
      exact (congrArg (fun m : ℕ ↦ Nat.card (torsionBy A m))
        (Nat.mul_div_cancel' n.minFac_dvd)).symm.trans_le <|
        (card_torsionBy_mul_le n.minFac (n / n.minFac)).trans <|
        (Nat.mul_le_mul (ih _ (Nat.div_lt_self hn hp.one_lt)
        (Nat.div_pos (Nat.minFac_le hn) hp.pos)) (h _ hp)).trans_eq <|
        Nat.div_mul_cancel n.minFac_dvd

/-- **A finite abelian group is cyclic as soon as its `p`-torsion has at most `p` elements for every
prime `p`**: its `n`-torsion then has at most `n` elements for every `n`. -/
lemma isAddCyclic_of_forall_card_torsionBy_le
    (h : ∀ p : ℕ, p.Prime → Nat.card (torsionBy A p) ≤ p) : IsAddCyclic A := by
  let _ : Fintype A := Fintype.ofFinite A
  refine isAddCyclic_of_card_nsmul_eq_zero_le fun n hn ↦ le_of_eq_of_le ?_ (card_torsionBy_le h hn)
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr <| Equiv.subtypeEquivRight fun _ ↦ torsionBy.nsmul_iff.symm

end AddCommGroup

namespace TauCeti.Isogeny

variable [DecidableEq K] (φ) in
/-- **The kernel of an isogeny on points**: a point `P` of `W₁` over `K` lies in Tau Ceti's
`TauCeti.Isogeny.ker`, that is, translation by `P` fixes the functions pulled back along `φ`,
exactly when `φ` sends `P` to the point at infinity. -/
lemma mem_ker_iff_pointMap_eq_zero (P : W₁.Point) :
    Point.equivBaseChangeSelf W₁ P ∈ φ.ker ↔ (Hom.ofIsogeny φ).pointMap P = 0 := by
  let ι : K →+* W₁.FunctionField := algebraMap K W₁.FunctionField
  have hP (Q : (W₁.map ι).toAffine.Point) : ((Hom.ofIsogeny φ).map ι).pointMap
      (Q + P.mapAlong ι ι.injective) = ((Hom.ofIsogeny φ).map ι).pointMap Q ↔
      (Hom.ofIsogeny φ).pointMap P = 0 := by
    rw [Hom.pointMap_add, add_eq_left, Hom.pointMap_map, ← Point.mapAlong_zero ι ι.injective,
      (Point.mapAlong_injective ι ι.injective).eq_iff]
  rw [mem_ker_iff_map_tautologicalPoint_eq, ← Hom.tautologicalPoint_ofIsogeny,
    ← Hom.pointMap_map_algebraMap_map_genericPoint, map_translation_genericPoint,
    translatedGenericPoint_def, ← Hom.pointMap_map_algebraMap_genericPoint, ← hP W₁.genericPoint,
    Point.mapAlong_eq_map]
  rfl

lemma torsionBy_natAbs_le_geometricKer (h : Hom.ofIsogeny φ = n • f) :
    torsionBy _ n.natAbs ≤ φ.geometricKer := by
  intro P hP
  rw [geometricKer, AddMonoidHom.mem_ker, Hom.pointMapHom_apply, ← Hom.ofIsogeny_map, h,
    Hom.map_zsmul, Hom.zsmul_pointMap, ← Hom.pointMap_zsmul,
    natAbs_nsmul_eq_zero.mp (torsionBy.nsmul_iff.mp hP), Hom.pointMap_zero]

/-- **An isogeny whose kernel contains the `n`-torsion is `n` times an isogeny over `K`**, for an
integer `n` that is not zero in `K`. All the `n`-torsion of `W₁` is defined over the separable
closure `Kˢ`, so `φ = ξ ∘ [n]` over `Kˢ` for a unique isogeny `ξ` (Silverman III.4.11). The Galois
conjugations fix `φ` and `[n]`, so they fix `ξ`, which therefore descends to `K`. -/
lemma exists_ofIsogeny_eq_zsmul_of_torsionBy_le (hn : (n : K) ≠ 0)
    (h : torsionBy (W₁.map (algebraMap K (AlgebraicClosure K))).Point n ≤ φ.geometricKer) :
    ∃ χ : Isogeny W₁ W₂, Hom.ofIsogeny φ = n • Hom.ofIsogeny χ := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Int.cast_zero
  let σ : SeparableClosure K →ₐ[K] AlgebraicClosure K := IntermediateField.val _
  have hker : ((mulByIntIsogenyOfNeZero W₁ hn0).map (algebraMap K (SeparableClosure K))).ker ≤
      (φ.map (algebraMap K (SeparableClosure K))).ker := fun Q hQ ↦ by
    rcases (Point.equivBaseChangeSelf _).surjective Q with ⟨P, rfl⟩
    rw [mulByIntIsogeny_map, mem_ker_mulByIntIsogeny_iff, ← map_zsmul,
      AddEquiv.map_eq_zero_iff] at hQ
    rw [mem_ker_iff_pointMap_eq_zero, ← Hom.ofIsogeny_map]
    refine Point.map_injective (W' := W₂) (f := σ) <|
      ((Hom.pointMap_map_algebraMap_map (.ofIsogeny φ) σ P).symm.trans ?_).trans (map_zero _).symm
    rw [Hom.ofIsogeny_map]
    exact h <| (Submodule.mem_torsionBy_iff _ _).mpr <|
      (map_zsmul (Point.map (W' := W₁) σ) n P).symm.trans <|
        (congrArg (Point.map (W' := W₁) σ) hQ).trans <| map_zero _
  rcases (existsUnique_comp_eq_iff_ker_le (by
    rw [mulByIntIsogeny_map]
    exact card_ker_mulByIntIsogeny_eq_degree _ <| by
      rwa [← map_intCast (algebraMap K (SeparableClosure K)), map_ne_zero]) _).mpr hker with
    ⟨ξ, hξ, hξu⟩
  rcases (existsUnique_map_eq_iff_galoisFixed _ _ ξ).mpr fun σ ↦ hξu _ <|
    (congrArg (ξ.galoisConj _ _ σ).comp (galoisConj_map_algebraMap _ _
      (mulByIntIsogenyOfNeZero W₁.toAffine hn0) σ).symm).trans <|
    (galoisConj_comp _ _ _ ξ _ σ).symm.trans <|
    (congrArg (galoisConj _ _ · σ) hξ).trans (galoisConj_map_algebraMap _ _ φ σ) with ⟨χ, hχ, -⟩
  refine ⟨χ, (Hom.map_inj (algebraMap K (SeparableClosure K))).mp ?_⟩
  rw [Hom.map_zsmul, Hom.ofIsogeny_map, Hom.ofIsogeny_map, hχ, ← hξ,
    ← Hom.ofIsogeny_comp_ofIsogeny, mulByIntIsogeny_map, ofIsogeny_mulByIntIsogeny, Hom.comp_zsmul,
    Hom.comp_id]

lemma exists_prime_torsionBy_le_geometricKer (hφ : ¬φ.IsCyclic) : ∃ p : ℕ, p.Prime ∧ (p : K) ≠ 0 ∧
    torsionBy (W₁.map (algebraMap K (AlgebraicClosure K))).Point p ≤ φ.geometricKer := by
  by_contra! h
  refine hφ <| AddCommGroup.isAddCyclic_of_forall_card_torsionBy_le fun p hp ↦ ?_
  let H : AddSubgroup (W₁.map (algebraMap K (AlgebraicClosure K))).Point :=
    (torsionBy φ.geometricKer p).map φ.geometricKer.subtype
  have hHT : H ≤ torsionBy _ p := map_le_iff_le_comap.mpr fun x hx ↦
    torsionBy.nsmul_iff.mpr <| congrArg Subtype.val <| torsionBy.nsmul_iff.mp hx
  have : Finite (torsionBy (W₁.map (algebraMap K (AlgebraicClosure K))).Point p) :=
    finite_torsionBy _ <| Nat.cast_ne_zero.mpr hp.ne_zero
  rw [← card_map_of_injective φ.geometricKer.subtype_injective]
  by_cases hpK : (p : K) = 0
  · have : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hpK
    have : ExpChar K p := .prime hp
    have : ExpChar (AlgebraicClosure K) p :=
      expChar_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
    exact (card_le_of_le hHT).trans <| natCard_torsionBy_le p _
  · have hT : Nat.card (torsionBy (W₁.map (algebraMap K (AlgebraicClosure K))).Point p) = p ^ 2 :=
      natCard_torsionBy _ <| by
        rwa [← map_intCast (algebraMap K (AlgebraicClosure K)), map_ne_zero, Int.cast_natCast]
    rcases (Nat.dvd_prime_pow hp).mp (hT ▸ card_dvd_of_le hHT) with ⟨i, hi, hHi⟩
    rcases hi.lt_or_eq with hi | rfl
    · exact hHi.trans_le <| (Nat.pow_le_pow_right hp.pos (Nat.lt_succ_iff.mp hi)).trans_eq <|
        pow_one p
    · exact (h p hp hpK (eq_of_le_of_card_ge hHT (hT.trans hHi.symm).le ▸ map_subtype_le _)).elim

/-- **An isogeny that is not cyclic is `p` times an isogeny over `K`**, for a prime `p` that is not
zero in `K`: its kernel over an algebraic closure contains the `p`-torsion of `W₁` for such `p`. -/
lemma exists_ofIsogeny_eq_zsmul_of_not_isCyclic (hφ : ¬φ.IsCyclic) : ∃ p : ℕ, p.Prime ∧
    (p : K) ≠ 0 ∧ ∃ χ : Isogeny W₁ W₂, Hom.ofIsogeny φ = (p : ℤ) • Hom.ofIsogeny χ := by
  rcases exists_prime_torsionBy_le_geometricKer hφ with ⟨p, hp, hpK, h⟩
  exact ⟨p, hp, hpK, exists_ofIsogeny_eq_zsmul_of_torsionBy_le (by rwa [Int.cast_natCast]) h⟩

/-- **A cyclic isogeny is no proper multiple** (LMFDB `ec.isogeny`) by an integer that is not zero
in `K`: if `φ = n • f` is cyclic, then `n = ±1`, since the kernel of `φ` over an algebraic closure
contains the `n`-torsion, which is `(ℤ/n)²`. -/
lemma IsCyclic.natAbs_eq_one (hφ : φ.IsCyclic) (hn : (n : K) ≠ 0) (h : Hom.ofIsogeny φ = n • f) :
    n.natAbs = 1 := by
  have hn' : (n.natAbs : K) ≠ 0 := by
    rwa [Ne, CharP.cast_eq_zero_iff K (ringChar K), ← Int.natCast_dvd,
      ← CharP.intCast_eq_zero_iff K]
  have : NeZero n.natAbs := ⟨fun h0 ↦ hn' <| by rw [h0, Nat.cast_zero]⟩
  have : IsAddCyclic φ.geometricKer := hφ
  rcases torsion_addEquiv_prod (W₁.map (algebraMap K (AlgebraicClosure K))) n.natAbs
    (by rwa [← map_natCast (algebraMap K (AlgebraicClosure K)), map_ne_zero]) with ⟨e⟩
  have : IsAddCyclic (ZMod n.natAbs × ZMod n.natAbs) :=
    e.isAddCyclic.mp <| isAddCyclic_of_le <| torsionBy_natAbs_le_geometricKer h
  rw [← Nat.coprime_self, ← Nat.card_zmod n.natAbs]
  exact coprime_card_of_isAddCyclic_prod _ _

lemma ofIsogeny_mulByIntIsogenyOfNeZero_comp {V : Affine K} (χ : Isogeny V W₂) (hn : n ≠ 0) :
    Hom.ofIsogeny ((mulByIntIsogenyOfNeZero W₂ hn).comp χ) = n • Hom.ofIsogeny χ := by
  rw [← Hom.ofIsogeny_comp_ofIsogeny, ofIsogeny_mulByIntIsogeny, Hom.zsmul_comp, Hom.id_comp]

variable (φ) in
/-- **Every isogeny is a cyclic isogeny followed by a multiplication map** (LMFDB `ec.isogeny`):
`φ = [m] ∘ ψ` for an integer `m ≥ 1` and a cyclic isogeny `ψ`. If `φ` is not cyclic, its kernel over
an algebraic closure contains the `p`-torsion for a prime `p` that is not zero in `K`, so
`φ = [p] ∘ χ` for an isogeny `χ` of degree `deg φ / p²`, and the claim follows by induction on the
degree. -/
lemma exists_isCyclic_mulByIntIsogenyOfNeZero_comp_eq : ∃ (m : ℕ) (hm : (m : ℤ) ≠ 0)
    (ψ : Isogeny W₁ W₂), ψ.IsCyclic ∧ (mulByIntIsogenyOfNeZero W₂ hm).comp ψ = φ := by
  generalize hd : φ.degree = d
  induction d using Nat.strong_induction_on generalizing φ with
  | _ d ih =>
    by_cases hφ : φ.IsCyclic
    · refine ⟨1, Nat.cast_ne_zero.mpr one_ne_zero, φ, hφ, Hom.ofIsogeny_injective ?_⟩
      rw [ofIsogeny_mulByIntIsogenyOfNeZero_comp, Nat.cast_one, one_smul]
    · rcases exists_ofIsogeny_eq_zsmul_of_not_isCyclic hφ with ⟨p, hp, -, χ, hχ⟩
      have hχd : χ.degree < d := by
        rw [← hd, ← Hom.degree_ofIsogeny φ, hχ, Hom.degree_zsmul, Hom.degree_ofIsogeny,
          Int.natAbs_natCast]
        exact lt_mul_of_one_lt_left χ.degree_pos (Nat.one_lt_pow two_ne_zero hp.one_lt)
      rcases ih _ hχd χ rfl with ⟨m, hm, ψ, hψ, rfl⟩
      refine ⟨p * m, Nat.cast_ne_zero.mpr (mul_ne_zero hp.ne_zero (Nat.cast_ne_zero.mp hm)), ψ, hψ,
        Hom.ofIsogeny_injective ?_⟩
      rw [hχ, ofIsogeny_mulByIntIsogenyOfNeZero_comp, ofIsogeny_mulByIntIsogenyOfNeZero_comp,
        ← mul_zsmul, Nat.cast_mul]

/-- **When a multiple of an isogeny is cyclic**: over a field of characteristic exponent `p`, the
isogeny `[n] ∘ ψ` is cyclic exactly when `ψ` is cyclic and `|n|` is a power of `p`. So `n = ±1` in
characteristic zero, where `p = 1`, but in characteristic `p` every `[pᵏ] ∘ ψ` with `ψ` cyclic is
cyclic. -/
lemma isCyclic_mulByIntIsogenyOfNeZero_comp_iff (p : ℕ) [ExpChar K p] (hn : n ≠ 0) :
    ((mulByIntIsogenyOfNeZero W₂ hn).comp ψ).IsCyclic ↔ ψ.IsCyclic ∧ ∃ k : ℕ, n.natAbs = p ^ k := by
  have h : Hom.ofIsogeny ((mulByIntIsogenyOfNeZero W₂ hn).comp ψ) = n • Hom.ofIsogeny ψ :=
    ofIsogeny_mulByIntIsogenyOfNeZero_comp ψ hn
  refine ⟨fun hφ ↦ ⟨by_contra fun hψ ↦ ?_, ?_⟩, fun ⟨hψ, k, hk⟩ ↦ by_contra fun hφ ↦ ?_⟩
  · rcases exists_ofIsogeny_eq_zsmul_of_not_isCyclic hψ with ⟨q, hq, hqK, χ, hχ⟩
    exact hq.ne_one <| hφ.natAbs_eq_one (n := q) (by rwa [Int.cast_natCast]) <| by
      rw [h, hχ, smul_comm]
  · rcases ‹ExpChar K p› with _ | hp
    · exact ⟨0, hφ.natAbs_eq_one (Int.cast_ne_zero.mpr hn) h⟩
    · refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Int.natAbs_ne_zero.mpr hn)
        fun {q} hq hqn ↦ ?_⟩
      by_contra hqp
      have hqK : (q : K) ≠ 0 := fun h0 ↦
        hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp <| (CharP.cast_eq_zero_iff K p q).mp h0).symm
      rcases Int.natCast_dvd.mpr hqn with ⟨m, rfl⟩
      exact hq.ne_one <| hφ.natAbs_eq_one (n := q) (by rwa [Int.cast_natCast]) <|
        h.trans (mul_smul _ _ _)
  · rcases exists_ofIsogeny_eq_zsmul_of_not_isCyclic hφ with ⟨q, hq, hqK, χ, hχ⟩
    have hqp : ¬q ∣ p := fun hqp ↦ by
      rcases ‹ExpChar K p› with - | hp
      · exact hq.one_lt.ne' <| Nat.dvd_one.mp hqp
      · exact hqK <| (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp ▸ CharP.cast_eq_zero K p
    rcases (Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr fun hqn ↦
      hqp <| hq.dvd_of_dvd_pow <| hk ▸ Int.natCast_dvd.mp hqn with ⟨a, b, hab⟩
    refine hq.ne_one <| hψ.natAbs_eq_one (n := q) (f := a • Hom.ofIsogeny ψ + b • Hom.ofIsogeny χ)
      (by rwa [Int.cast_natCast]) ?_
    rw [smul_add, smul_comm _ b, ← hχ, h, smul_smul, smul_smul, ← add_smul, mul_comm _ a, hab,
      one_smul]

end TauCeti.Isogeny
