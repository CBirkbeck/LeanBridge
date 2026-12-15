import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.SignatureRiemannSurface
import TauCeti.Analysis.Complex.RiemannSurface.Genus

/-!
# The Riemann–Hurwitz formula for the signature of a group of automorphisms

Let a finite group `G` act faithfully by holomorphic maps on a compact connected Riemann surface `X`
of genus `g`, with signature `[g₀; m₁, …, m_r]` (`MulAction.quotientSignature`). The projection
`X → X/G` has degree `|G|`, and over the branch point with period `m_i` there are `|G| / m_i`
points, each of local multiplicity `m_i`. So the Riemann–Hurwitz formula for this projection is
`2g - 2 = |G| (2g₀ - 2 + ∑ (1 - 1/m_i))`. If `g ≥ 2`, then the second factor is positive, and hence
at least `1/42`, with equality only for the signature `[0; 2, 3, 7]`. This gives Hurwitz's bound
`|G| ≤ 84 (g - 1)` (LMFDB `curve.highergenus.hurwitz_bound`), with equality if and only if the
signature is `[0; 2, 3, 7]`. In genus `2` equality does not occur, because the formula excludes
automorphisms of order `7`.

For a finite group of automorphisms of a function field the same formula is
`Subgroup.two_mul_genus_sub_two_eq`.

## Main results

* `MulAction.two_mul_genus_sub_two_eq`: the Riemann–Hurwitz formula in terms of the signature.
* `MulAction.natCard_le_eighty_four_mul_genus_sub_one` (LMFDB `curve.highergenus.hurwitz_bound`):
  Hurwitz's bound for finite groups of automorphisms.
* `MulAction.natCard_eq_eighty_four_mul_genus_sub_one_iff`: the groups of order `84 (g - 1)` are
  those with signature `[0; 2, 3, 7]`.
* `MulAction.two_mul_genus_sub_two_eq_of_prime`: the Riemann–Hurwitz formula for a group of prime
  order, in terms of the number of branch points.
* `MulAction.natCard_lt_eighty_four_of_genus_eq_two` (LMFDB `curve.highergenus.hurwitz_bound`):
  Hurwitz's bound is not attained in genus `2`.
-/

open Finset TauCeti RiemannSurface Signature

open scoped Manifold

namespace MulAction

attribute [local instance] quotientChartedSpace isManifold_quotientChartedSpace t2Space_quotient

/-- The fibre of `X → X/G` over the orbit of `x` has `|G| / |G_x|` points. -/
lemma ncard_preimage_quotientMk_mul_card_stabilizer {G X : Type*} [Group G] [MulAction G X]
    (P : orbitRel.Quotient G X) :
    (Quotient.mk'' ⁻¹' {P} : Set X).ncard * Nat.card (stabilizer G P.out) = Nat.card G := by
  have h : (Quotient.mk'' ⁻¹' {P} : Set X) = orbit G P.out := by
    simpa using preimage_quotientMk_singleton G P.out
  rw [h, ← index_stabilizer, Subgroup.index_mul_card]

variable {G X : Type*} [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X] [TopologicalSpace X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [ContMDiffConstSMul 𝓘(ℂ) 1 G X]

/-- The ramification degree of the projection `X → X/G` is `|G| ∑ (1 - 1/m_i)`, where the `m_i` are
the periods of the signature of the action. -/
lemma ramificationDegree_quotientMk : (ramificationDegree (quotientFiniteHolomorphicMap G X) : ℚ) =
    Nat.card G * ((quotientSignature G X).periods.map fun m : ℕ ↦ 1 - (m : ℚ)⁻¹).sum := by
  let : Fintype (branchPoints G X) := Fintype.ofFinite _
  let f : FiniteHolomorphicMap X (orbitRel.Quotient G X) := quotientFiniteHolomorphicMap G X
  have hf : ((f ⁻¹' branchPoints G X).ncard + ramificationDegree f : ℚ) =
      Nat.card G * Nat.card (branchPoints G X) := by
    rw [← branchValues_quotientFiniteHolomorphicMap, ← degree_quotientMk G X]
    exact_mod_cast f.ncard_preimage_branchValues_add_ramificationDegree
  have hcard : ((f ⁻¹' branchPoints G X).ncard : ℚ) =
      Nat.card G * ∑ b : branchPoints G X, (Nat.card (stabilizer G b.1.out) : ℚ)⁻¹ := by
    rw [Set.ncard_preimage_eq_sum_ncard_preimage_singleton f (Set.toFinite _) fun P _ ↦
      f.finite_fiber P, Nat.cast_sum, sum_subtype _ fun _ ↦ (Set.toFinite _).mem_toFinset, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← ncard_preimage_quotientMk_mul_card_stabilizer b.1, Nat.cast_mul]
    exact (mul_inv_cancel_right₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') _).symm
  have hsum : ((quotientSignature G X).periods.map fun m : ℕ ↦ 1 - (m : ℚ)⁻¹).sum =
      Nat.card (branchPoints G X) -
        ∑ b : branchPoints G X, (Nat.card (stabilizer G b.1.out) : ℚ)⁻¹ := by
    rw [quotientSignature, periods_ofList, ((List.mergeSort_perm ..).map _).sum_eq, List.map_map,
      sum_map_toList]
    simp
  linear_combination hf - hcard - Nat.card G * hsum

/-- **The Riemann–Hurwitz formula in terms of the signature.** Let a finite group `G` act faithfully
by holomorphic maps on a compact connected Riemann surface `X` of genus `g`, with signature
`[g₀; m₁, …, m_r]`. Then `2g - 2 = |G| (2g₀ - 2 + ∑ (1 - 1/m_i))`, where the second factor is
`TauCeti.Signature.mu`. -/
lemma two_mul_genus_sub_two_eq :
    2 * (genus X : ℚ) - 2 = Nat.card G * (quotientSignature G X).mu := by
  rw [mu_eq_of_periods_eq rfl, h_quotientSignature, mul_add, ← ramificationDegree_quotientMk,
    ← degree_quotientMk G X]
  exact_mod_cast riemannHurwitz (quotientFiniteHolomorphicMap G X)

/-- **Hurwitz's bound** `|G| ≤ 84 (g - 1)` (LMFDB `curve.highergenus.hurwitz_bound`) for a finite
group `G` acting faithfully by holomorphic maps on a compact connected Riemann surface of genus
`g ≥ 2`. -/
lemma natCard_le_eighty_four_mul_genus_sub_one (hX : 2 ≤ genus X) :
    Nat.card G ≤ 84 * (genus X - 1) :=
  card_le_eighty_four_mul_sub_one hX <|
    (quotientSignature G X).mu_eq_sum_periods ▸ two_mul_genus_sub_two_eq.symm

/-- **Hurwitz's bound is attained exactly by the groups with signature `[0; 2, 3, 7]`.** A finite
group `G` acting faithfully by holomorphic maps on a compact connected Riemann surface of genus `g`
has order `84 (g - 1)` if and only if the action has this signature. Both force `g ≥ 2`. -/
lemma natCard_eq_eighty_four_mul_genus_sub_one_iff : Nat.card G = 84 * (genus X - 1) ↔
    (quotientSignature G X).h = 0 ∧ (quotientSignature G X).periods = [2, 3, 7] := by
  have h : 2 * (genus X : ℚ) - 2 = Nat.card G * (quotientSignature G X).mu :=
    two_mul_genus_sub_two_eq
  have hG : 0 < Nat.card G := Nat.card_pos
  have hX : Nat.card G = 84 * (genus X - 1) ↔ (Nat.card G + 84 : ℚ) = 84 * genus X := by
    norm_cast
    omega
  rw [← mu_eq_one_div_forty_two_iff, hX]
  refine ⟨fun h' ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr hG.ne') ?_, fun h' ↦ ?_⟩
  · linear_combination -h - h' / 42
  · linear_combination -42 * h - 42 * Nat.card G * h'

/-- **The Riemann–Hurwitz formula for a group of prime order `p`.** If such a group acts faithfully
by holomorphic maps on a compact connected Riemann surface of genus `g`, with `r` branch points and
a quotient of genus `g₀`, then `2g - 2 = p (2g₀ - 2) + r (p - 1)`. -/
lemma two_mul_genus_sub_two_eq_of_prime (hG : (Nat.card G).Prime) : 2 * (genus X : ℤ) - 2 =
    Nat.card G * (2 * genus (orbitRel.Quotient G X) - 2) +
      Nat.card (branchPoints G X) * (Nat.card G - 1) := by
  have hm (j : Fin (quotientSignature G X).r) : (quotientSignature G X).m j = Nat.card G := by
    rcases mem_periods_quotientSignature_iff.mp <| (mem_periods _).mpr ⟨j, rfl⟩ with ⟨x, hx, hj⟩
    exact hj ▸ ((Nat.dvd_prime hG).mp (stabilizer G x).card_subgroup_dvd_card).resolve_left
      (mt Subgroup.card_eq_one.mp hx)
  have hG' : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hG.ne_zero
  have h : 2 * (genus X : ℚ) - 2 = Nat.card G * (2 * genus (orbitRel.Quotient G X) - 2) +
      Nat.card (branchPoints G X) * (Nat.card G - 1) := by
    rw [two_mul_genus_sub_two_eq (G := G), mu_def, h_quotientSignature, ← r_quotientSignature]
    simp [hm]
    field_simp
  exact_mod_cast h

/-- **Hurwitz's bound is not attained in genus `2`** (LMFDB `curve.highergenus.hurwitz_bound`): a
finite group `G` acting faithfully by holomorphic maps on a compact connected Riemann surface of
genus `2` has fewer than `84 = 84 (2 - 1)` elements. A group of order `84` would have an element of
order `7`, but for the group generated by this element the Riemann–Hurwitz formula
`2 = 7 (2g₀ - 2) + 6r` has no solution. -/
lemma natCard_lt_eighty_four_of_genus_eq_two (hX : genus X = 2) : Nat.card G < 84 := by
  refine ((natCard_le_eighty_four_mul_genus_sub_one hX.ge).trans_eq (by rw [hX])).lt_of_ne
    fun hG ↦ ?_
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rcases exists_prime_orderOf_dvd_card' 7 (hG ▸ by norm_num : 7 ∣ Nat.card G) with ⟨g, hg⟩
  rw [← Nat.card_zpowers] at hg
  refine absurd (two_mul_genus_sub_two_eq_of_prime (G := Subgroup.zpowers g) (X := X) ?_) ?_ <;>
    rw [hg]
  · norm_num
  · omega

end MulAction
