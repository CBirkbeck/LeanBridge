import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
import TauCeti.GroupTheory.FiniteAbelian.InvariantFactors

/-!
# The torsion structure of an elliptic curve

The torsion subgroup `E(K)_tors` of an elliptic curve `E` over a field `K` is Mathlib's
`AddCommGroup.torsion`; over a number field it is finite (Mathlib's
`WeierstrassCurve.Affine.finite_torsion`). When it is finite, its **torsion structure** (LMFDB
`ec.torsion_subgroup`) is the list of its invariant factors: the unique list `[n₁, …, nₖ]` of
integers greater than `1` with `n₁ ∣ ⋯ ∣ nₖ` and `E(K)_tors ≅ ℤ/n₁ × ⋯ × ℤ/nₖ` (Tau Ceti's
`TauCeti.AddCommGroup.invariantFactors`).

Over every field and for every integer `n ≠ 0`, `E` has at most `n²` points of order dividing `n`,
the kernel of the isogeny `[n]` of degree `n²`. A prime `p` dividing the first invariant factor of
`E(K)_tors` divides them all, so `p ^ k` points of `E(K)_tors` have order dividing `p`, for `k` the
number of invariant factors; hence `k ≤ 2`. So a finite torsion subgroup is cyclic or a product of
two cyclic groups, and its torsion structure is `[]`, `[n]` or `[n₁, n₂]` with `n₁ ∣ n₂`. An
infinite torsion subgroup need not be: over an algebraically closed field of characteristic zero it
is `(ℚ/ℤ)²`.

## Main definitions

* `WeierstrassCurve.Affine.torsionStructure` (LMFDB `ec.torsion_subgroup`): the invariant factors of
  a finite torsion subgroup.

## Main results

* `AddCommGroup.length_invariantFactors_le`: a finite abelian group with at most `p ^ r` elements of
  order dividing `p`, for every prime `p`, has at most `r` invariant factors.
* `AddCommGroup.nonempty_addEquiv_zmod_prod`: a finite abelian group of order `N` and exponent `e`
  with at most two invariant factors is `ℤ/(N/e) × ℤ/e`.
* `WeierstrassCurve.Affine.natCard_torsionBy_le_sq`: over every field, an elliptic curve has at most
  `n²` points of order dividing `n`.
* `WeierstrassCurve.Affine.length_torsionStructure_le_two`: the torsion structure of a finite
  torsion subgroup has at most two entries.
* `WeierstrassCurve.Affine.nonempty_torsion_addEquiv_zmod_prod`: a finite torsion subgroup of order
  `N` and exponent `e` is `ℤ/(N/e) × ℤ/e`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.6.4(b).
-/

open TauCeti

variable {A : Type*} [AddCommGroup A] [Finite A] {F : Type*} [Field F] [DecidableEq F]
  (W : WeierstrassCurve.Affine F) [W.IsElliptic]

namespace AddCommGroup

/-- **A finite abelian group with at most `p ^ r` elements of order dividing `p`, for every prime
`p`, has at most `r` invariant factors**: a prime `p` dividing the first invariant factor divides
them all, so `p ^ k` elements have order dividing `p`, for `k` the number of invariant factors. -/
lemma length_invariantFactors_le {r : ℕ}
    (h : ∀ p : ℕ, p.Prime → Nat.card (AddSubgroup.torsionBy A p) ≤ p ^ r) :
    (AddCommGroup.invariantFactors A).length ≤ r := by
  rcases hA : AddCommGroup.invariantFactors A with _ | ⟨d, l⟩
  · exact Nat.zero_le r
  have hp : d.minFac.Prime :=
    Nat.minFac_prime (AddCommGroup.one_lt_of_mem_invariantFactors (hA ▸ List.mem_cons_self)).ne'
  have hcard : Nat.card (AddSubgroup.torsionBy A d.minFac) = ((d :: l).map d.minFac.gcd).prod :=
    hA ▸ AddCommGroup.card_torsionBy_eq_prod_map_gcd d.minFac
  have hle : d.minFac ^ ((d :: l).map d.minFac.gcd).length ≤ ((d :: l).map d.minFac.gcd).prod := by
    refine List.pow_length_le_prod _ _ fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    refine (Nat.gcd_eq_left ?_).ge
    rcases List.mem_cons.mp he with rfl | he
    · exact Nat.minFac_dvd e
    · exact (Nat.minFac_dvd d).trans <| List.rel_of_pairwise_cons
        (hA ▸ AddCommGroup.pairwise_dvd_invariantFactors) he
  rw [List.length_map, ← hcard] at hle
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (hle.trans (h _ hp))

/-- **A finite abelian group with at most two invariant factors is a product of two cyclic groups**:
if it has order `N` and exponent `e`, it is `ℤ/(N/e) × ℤ/e`. -/
lemma nonempty_addEquiv_zmod_prod (h : (AddCommGroup.invariantFactors A).length ≤ 2) :
    Nonempty (A ≃+ ZMod (Nat.card A / AddMonoid.exponent A) × ZMod (AddMonoid.exponent A)) := by
  rcases hA : AddCommGroup.invariantFactors A with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · have : Subsingleton A := AddCommGroup.invariantFactors_eq_nil_iff.mp hA
    rw [Nat.card_of_subsingleton 0, AddMonoid.exp_eq_one_iff.mpr this, Nat.div_one]
    refine AddCommGroup.nonempty_addEquiv_iff_invariantFactors_eq.mpr ?_
    rw [hA, eq_comm, AddCommGroup.invariantFactors_eq_nil_iff]
    infer_instance
  · have ha : 1 < a := AddCommGroup.one_lt_of_mem_invariantFactors (hA ▸ List.mem_singleton_self a)
    have he : AddMonoid.exponent A = a := by
      rw [← AddCommGroup.getLast_invariantFactors (by simp [hA])]
      simp [hA]
    have : NeZero a := ⟨(zero_lt_one.trans ha).ne'⟩
    rw [← AddCommGroup.prod_invariantFactors, he, hA, List.prod_singleton,
      Nat.div_self (zero_lt_one.trans ha)]
    refine AddCommGroup.nonempty_addEquiv_iff_invariantFactors_eq.mpr ?_
    rw [hA, AddCommGroup.invariantFactors_congr AddEquiv.uniqueProd,
      AddCommGroup.invariantFactors_zmod ha.ne']
  · have ha : 1 < a := AddCommGroup.one_lt_of_mem_invariantFactors (hA ▸ List.mem_cons_self)
    have hb : 1 < b := AddCommGroup.one_lt_of_mem_invariantFactors
      (hA ▸ List.mem_cons_of_mem a (List.mem_singleton_self b))
    have he : AddMonoid.exponent A = b := by
      rw [← AddCommGroup.getLast_invariantFactors (by simp [hA])]
      simp [hA]
    have : NeZero a := ⟨(zero_lt_one.trans ha).ne'⟩
    have : NeZero b := ⟨(zero_lt_one.trans hb).ne'⟩
    rw [← AddCommGroup.prod_invariantFactors, he, hA, List.prod_cons, List.prod_singleton,
      Nat.mul_div_cancel a (zero_lt_one.trans hb)]
    refine AddCommGroup.nonempty_addEquiv_iff_invariantFactors_eq.mpr ?_
    rw [hA, AddCommGroup.invariantFactors_zmod_prod ha.ne' (List.rel_of_pairwise_cons
      (hA ▸ AddCommGroup.pairwise_dvd_invariantFactors) (List.mem_singleton_self b))]
  · simp [hA] at h

end AddCommGroup

namespace WeierstrassCurve.Affine

/-- **An elliptic curve has at most `n²` points of order dividing `n`**, over every field and for
every nonzero integer `n`: they form the kernel of the isogeny `[n]`, of degree `n²`. -/
lemma natCard_torsionBy_le_sq {n : ℤ} (hn : n ≠ 0) :
    Nat.card (AddSubgroup.torsionBy W.Point n) ≤ n.natAbs ^ 2 := by
  have h : Nat.card (Isogeny.mulByIntIsogenyOfNeZero W hn).ker ≤
      (Isogeny.mulByIntIsogenyOfNeZero W hn).degree :=
    Isogeny.card_ker_le_degree _
  rwa [Isogeny.ker_mulByIntIsogeny_eq_torsionBy, baseChange_self,
    Isogeny.degree_mulByIntIsogenyOfNeZero] at h

variable [Finite (AddCommGroup.torsion W.Point)] in
/-- The **torsion structure** (LMFDB `ec.torsion_subgroup`) of an elliptic curve `E` over a field
`K` whose torsion subgroup `E(K)_tors` is finite, as it is over a number field: the list of the
invariant factors of `E(K)_tors`, the unique list `[n₁, …, nₖ]` of integers greater than `1` with
`n₁ ∣ ⋯ ∣ nₖ` and `E(K)_tors ≅ ℤ/n₁ × ⋯ × ℤ/nₖ` (Tau Ceti's
`TauCeti.AddCommGroup.invariantFactors_eq_iff`). It is `[]` for the trivial group, `[n]` for a
cyclic group of order `n > 1` and `[n₁, n₂]` otherwise
(`WeierstrassCurve.Affine.length_torsionStructure_le_two`). -/
noncomputable def torsionStructure : List ℕ :=
  AddCommGroup.invariantFactors (AddCommGroup.torsion W.Point)

variable [Finite (AddCommGroup.torsion W.Point)] in
/-- **The torsion structure has at most two entries** (LMFDB `ec.torsion_subgroup`), over every
field on which the torsion subgroup is finite: it has at most `p²` points of order dividing `p`, for
every prime `p`. -/
lemma length_torsionStructure_le_two : W.torsionStructure.length ≤ 2 := by
  refine AddCommGroup.length_invariantFactors_le fun p hp ↦ ?_
  have : Finite (AddSubgroup.torsionBy W.Point p) :=
    W.finite_torsionBy (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [← AddSubgroup.card_map_of_injective (AddCommGroup.torsion W.Point).subtype_injective]
  refine (AddSubgroup.card_le_of_le <| AddSubgroup.map_le_iff_le_comap.mpr fun x hx ↦ ?_).trans <|
    (W.natCard_torsionBy_le_sq (Nat.cast_ne_zero.mpr hp.ne_zero)).trans_eq <| by
      rw [Int.natAbs_natCast]
  exact AddSubgroup.torsionBy.nsmul_iff.mpr <| congrArg Subtype.val <|
    AddSubgroup.torsionBy.nsmul_iff.mp hx

variable [Finite (AddCommGroup.torsion W.Point)] in
/-- **A finite torsion subgroup is a product of two cyclic groups** (LMFDB `ec.torsion_subgroup`),
over every field: if it has order `N` and exponent `e`, it is `ℤ/(N/e) × ℤ/e`, which is cyclic
exactly when `N = e` (Mathlib's `IsAddCyclic.iff_exponent_eq_card`). -/
lemma nonempty_torsion_addEquiv_zmod_prod : Nonempty (AddCommGroup.torsion W.Point ≃+ ZMod
    (Nat.card (AddCommGroup.torsion W.Point) / AddMonoid.exponent (AddCommGroup.torsion W.Point)) ×
    ZMod (AddMonoid.exponent (AddCommGroup.torsion W.Point))) :=
  AddCommGroup.nonempty_addEquiv_zmod_prod W.length_torsionStructure_le_two

end WeierstrassCurve.Affine
