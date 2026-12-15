import LeanBridge.ForMathlib.NumberTheory.SatoTateGroup.TorusU1
import LeanBridge.ForMathlib.NumberTheory.SatoTateGroup.TraceMoments
import TauCeti.NumberTheory.SatoTate.Hodge.Condition

/-!
# The Hodge condition on a Sato–Tate group

LeanBridge's `SatoTateGroup` is a closed subgroup of the unitary symplectic or orthogonal group. The
Sato–Tate group `G` of a motive of weight `w` satisfies further Sato–Tate axioms, among them the
*Hodge condition* (`SatoTateGroup.HodgeCondition`): there is a continuous homomorphism from `U(1)`
to the identity component `G⁰`, a Hodge circle, such that the image of `u` has the eigenvalues
`u^{p-q}` with multiplicities the Hodge numbers `h^{p,q}` of the motive, which vanish unless
`p + q = w`. This is the axiom (ST2) of Fité, Kedlaya, Rotger and Sutherland. It holds exactly when
`G` has a Hodge circle in the sense of Tau Ceti, `TauCeti.SatoTate.IsHodgeCircle`
(`SatoTateGroup.hodgeCondition_iff`).

The Hodge circles of the LMFDB (`SatoTateGroup.IsHodgeCircle`, LMFDB `st_group.hodge_circle`) differ
in two ways. The knowl does not say that `h^{p,q}` vanishes unless `p + q = w`, and without this the
trivial homomorphism is a Hodge circle of the trivial subgroup of `USp(2)`. It also asks that the
conjugates of the image generate a dense subgroup of `G⁰`, as Fité, Kedlaya and Sutherland later did
for all the Hodge circles of `G` together. The results here do not need this, and it fails for the
torus `U(1) × U(1)` in `USp(4)`, which satisfies the Hodge condition. So the Hodge condition follows
from a Hodge circle of the LMFDB whose Hodge numbers vanish unless `p + q = w`, but not conversely.

Three LMFDB knowls state facts about Sato–Tate groups of odd weight that need the Hodge condition.
One is Larsen's alternative for the fourth trace moment (LMFDB `st_group.fourth_trace_moment`),
proved in `FourthTraceMoment.lean`. The other two are proved here; that they need the condition is
shown by the trivial subgroup of `USp(2)`, of weight `1`. The Hodge circle of a group of odd weight
passes through `-1`, so `-1 ∈ G⁰`, and multiplication by `-1` preserves the Haar measure and the
connected components and changes the sign of the trace `t`. So, in odd weight:
* the distributions of `t` and of `a₁ = -t` are equal and symmetric about zero, so that the moment
  sequences of `t` and `a₁` coincide, and their odd terms vanish (LMFDB `st_group.trace_moments`);
* on each connected component of `G` the trace is either constant and equal to zero or takes each
  value with probability zero (LMFDB `st_group.trace_zero_density`).

## Main definitions

* `SatoTateGroup.HodgeCondition`: the Hodge condition.

## Main results

* `SatoTateGroup.hodgeCondition_torusU1`, `SatoTateGroup.HodgeCondition.mono`,
  `WeierstrassCurve.hodgeCondition_satoTateGroup`: the Hodge condition holds for `U(1)`, it passes
  to larger Sato–Tate groups, and it holds for the Sato–Tate group of an elliptic curve.
* `SatoTateGroup.hodgeCondition_iff`: the Hodge condition holds exactly when there is a Hodge circle
  in the sense of Tau Ceti.
* `SatoTateGroup.continuous_matrix_trace`: the trace is continuous (LMFDB
  `st_group.trace_zero_density`).
* `SatoTateGroup.HodgeCondition.neg_one_mem`: in odd weight the group contains `-1`.
* `SatoTateGroup.HodgeCondition.traceDistribution_map_neg`,
  `SatoTateGroup.HodgeCondition.map_charpolyCoeff_one_eq_traceDistribution`,
  `SatoTateGroup.HodgeCondition.moment_charpolyCoeff_one_eq_traceMoment`,
  `SatoTateGroup.HodgeCondition.traceMoment_eq_zero_of_odd`: in odd weight the distribution of `t`
  is symmetric about zero and equal to that of `a₁`, and the moments of `t` and `a₁` coincide and
  vanish in odd degree (LMFDB `st_group.trace_moments`).
* `SatoTateGroup.HodgeCondition.eq_zero_of_trace_eq`,
  `SatoTateGroup.HodgeCondition.trace_eq_zero_or_forall_measure_eq_zero`: in odd weight a trace that
  is constant on a connected component is zero there, and otherwise the trace takes each value on
  the component with probability zero (LMFDB `st_group.trace_zero_density`).

## References

* F. Fité, K. S. Kedlaya, V. Rotger, A. V. Sutherland, *Sato–Tate distributions and Galois
  endomorphism modules in genus 2*, Compositio Math. 148 (2012), Definition 3.1.
* F. Fité, K. S. Kedlaya, A. V. Sutherland, *Sato–Tate groups of some weight 3 motives*, Contemp.
  Math. 663 (2016), §1 and Remark 2.3.
-/

open Finset Matrix MeasureTheory Polynomial SatoTateGroup TauCeti

open Subgroup (connectedComponentOfOne)

namespace SatoTateGroup

variable (G : SatoTateGroup)

/-- The **Hodge condition** on a Sato–Tate group `G` of weight `w`, the Sato–Tate axiom that LMFDB
`st_group.trace_moments`, `st_group.trace_zero_density` and `st_group.fourth_trace_moment` use in
odd weight: there is a continuous homomorphism `h : U(1) → G`, with values in the identity component
`G⁰`, such that `h(u)` has the eigenvalues `u^{p-q}` with multiplicities `h^{p,q}`
(`HasHodgeEigenvalues`), for nonnegative integers `h^{p,q}` that vanish unless `p + q = w`, as the
Hodge numbers of a motive of weight `w` do. -/
def HodgeCondition : Prop :=
  ∃ (h : Circle →ₜ* G.toSubgroup) (hodge : ℕ → ℕ → ℕ),
    (∀ u, h u ∈ connectedComponentOfOne G.toSubgroup) ∧ G.HasHodgeEigenvalues h hodge ∧
      ∀ p q, hodge p q ≠ 0 → p + q = G.weight

/-- **The Sato–Tate group `U(1)` satisfies the Hodge condition**, with the Hodge numbers
`h^{1,0} = h^{0,1} = 1` of an elliptic curve. -/
lemma hodgeCondition_torusU1 : torusU1.HodgeCondition :=
  ⟨torusU1HodgeCircle, _, torusU1HodgeCircle_mem, hasHodgeEigenvalues_torusU1HodgeCircle,
    fun _ _ h ↦ (ite_ne_right_iff.mp h).1⟩

/-- **The trace is continuous on a Sato–Tate group**, and so varies continuously on each of its
connected components (LMFDB `st_group.trace_zero_density`). -/
lemma continuous_matrix_trace : Continuous G.trace :=
  G.isEntryPolynomial_trace.continuous

namespace HodgeCondition

variable {G} (c : ConnectedComponents G.toSubgroup) (n : ℕ)

/-- **The Hodge condition passes to larger Sato–Tate groups** of the same weight and degree. -/
lemma mono (hG : G.HodgeCondition) {K : Subgroup (unitaryGroup (Fin G.degree) ℂ)}
    (hK : IsClosed (K : Set (unitaryGroup (Fin G.degree) ℂ)))
    (hK' : K ≤ ambientGroup G.weight G.degree) (h : G.toSubgroup ≤ K) :
    HodgeCondition { G with toSubgroup := K, isClosed := hK, le_ambientGroup := hK' } := by
  rcases hG with ⟨θ, hodge, -, hh, hpq⟩
  let θ' : Circle →ₜ* K :=
    ⟨(Subgroup.inclusion h).comp θ.toMonoidHom, (continuous_inclusion h).comp θ.continuous⟩
  exact ⟨θ', hodge, θ'.mem_connectedComponentOfOne, hh, hpq⟩

/-- **A Sato–Tate group of odd weight with the Hodge condition contains `-1`.** -/
lemma neg_one_mem (hG : G.HodgeCondition) (hw : Odd G.weight) : -1 ∈ G.toSubgroup := by
  rcases hG with ⟨_, _, -, hh, hpq⟩
  exact G.neg_one_mem_of_hasHodgeEigenvalues hw hh hpq

/-- **In odd weight the distribution of the trace is symmetric about zero** (LMFDB
`st_group.trace_moments`). -/
lemma traceDistribution_map_neg (hG : G.HodgeCondition) (hw : Odd G.weight) :
    G.traceDistribution.map Neg.neg = G.traceDistribution :=
  SatoTateGroup.traceDistribution_map_neg (hG.neg_one_mem hw)

/-- **In odd weight the coefficient `a₁ = -t` has the same distribution as the trace `t`** (LMFDB
`st_group.trace_moments`), which is symmetric about zero. -/
lemma map_charpolyCoeff_one_eq_traceDistribution (hG : G.HodgeCondition) (hw : Odd G.weight) :
    (haarProb G.toSubgroup).map (G.charpolyCoeff 1) = G.traceDistribution := by
  rw [funext G.charpolyCoeff_one_eq_neg_trace]
  exact (Measure.map_map measurable_neg G.measurable_trace).symm.trans
    (hG.traceDistribution_map_neg hw)

/-- **In odd weight the moment sequences of `t` and `a₁` coincide** (LMFDB
`st_group.trace_moments`). -/
lemma moment_charpolyCoeff_one_eq_traceMoment (hG : G.HodgeCondition) (hw : Odd G.weight) :
    G.moment (G.charpolyCoeff 1) n = G.traceMoment n :=
  SatoTateGroup.moment_charpolyCoeff_one_eq_traceMoment n (hG.neg_one_mem hw)

variable {n} in
/-- **In odd weight the odd trace moments vanish** (LMFDB `st_group.trace_moments`). -/
lemma traceMoment_eq_zero_of_odd (hG : G.HodgeCondition) (hw : Odd G.weight) (hn : Odd n) :
    G.traceMoment n = 0 :=
  SatoTateGroup.traceMoment_eq_zero_of_odd (hG.neg_one_mem hw) hn

/-- **In odd weight a trace that is constant on a connected component is zero there** (LMFDB
`st_group.trace_zero_density`). -/
lemma eq_zero_of_trace_eq (hG : G.HodgeCondition) (hw : Odd G.weight) {t : ℂ}
    (ht : ∀ g, ConnectedComponents.mk g = c → G.trace g = t) : t = 0 := by
  rcases hG with ⟨_, _, h₀, hh, hpq⟩
  exact G.eq_zero_of_trace_eq_of_hasHodgeEigenvalues c hw h₀ hh hpq ht

/-- **On each connected component of a Sato–Tate group of odd weight, the trace is either constant
and equal to zero or takes each value with probability zero** (LMFDB
`st_group.trace_zero_density`). -/
lemma trace_eq_zero_or_forall_measure_eq_zero (hG : G.HodgeCondition) (hw : Odd G.weight) :
    (∀ g, ConnectedComponents.mk g = c → G.trace g = 0) ∨ ∀ t, haarProb G.toSubgroup
      ({g | G.trace g = t} ∩ ConnectedComponents.mk ⁻¹' {c}) = 0 :=
  (G.trace_const_or_forall_measure_eq_zero c).imp_left fun ⟨_, ht⟩ ↦
    hG.eq_zero_of_trace_eq c hw ht ▸ ht

end HodgeCondition

/-! ### Comparison with the Hodge circles of Tau Ceti -/

variable {G} {h : Circle →ₜ* G.toSubgroup} {hodge : ℕ → ℕ → ℕ}

@[to_additive]
private lemma prod_range_prod_range_eq {M : Type*} [CommMonoid M] {w : ℕ} {f : ℕ → ℕ → M}
    (hf : ∀ p q, p + q ≠ w → f p q = 1) :
    ∏ p ∈ range (w + 1), ∏ q ∈ range (w + 1), f p q = ∏ p : Fin (w + 1), f p (w - p) :=
  (prod_range _).trans <| prod_congr rfl fun p _ ↦ prod_eq_single _
    (fun q _ hq ↦ hf _ _ (by omega)) fun hp ↦ absurd (mem_range.mpr (by omega)) hp

lemma hasHodgeEigenvalues_iff (hpq : ∀ p q, hodge p q ≠ 0 → p + q = G.weight) :
    G.HasHodgeEigenvalues h hodge ↔ ∑ p : Fin (G.weight + 1), hodge p (G.weight - p) = G.degree ∧
      ∀ u, (G.matrix (h u)).charpoly = ∏ p : Fin (G.weight + 1),
        (X - C ((u ^ (2 * (p : ℤ) - G.weight) : Circle) : ℂ)) ^ hodge p (G.weight - p) := by
  have h₁ (p q : ℕ) : p + q ≠ G.weight → hodge p q = 0 := not_imp_comm.mp (hpq p q)
  have h₂ (p : Fin (G.weight + 1)) : ((p : ℕ) : ℤ) - (G.weight - p : ℕ) = 2 * p - G.weight := by
    omega
  rw [HasHodgeEigenvalues, sum_range_sum_range_eq h₁]
  refine and_congr_right fun _ ↦ forall_congr' fun u ↦ ?_
  rw [prod_range_prod_range_eq fun p q hne ↦ by rw [h₁ p q hne, pow_zero]]
  simp [h₂]

lemma charpoly_matrix_inv (g : G.toSubgroup) : (G.matrix g⁻¹).charpoly = (G.matrix g).charpoly := by
  have hΩ : IsUnit (ambientForm G.weight G.degree) := by
    rcases G.weight.even_or_odd with hw | hw
    · exact ambientForm_of_even hw _ ▸ isUnit_one
    · exact (G.degree_eq_of_odd hw).symm ▸ isUnit_ambientForm_of_odd hw
  have h₁ : G.matrix g * G.matrix g⁻¹ = 1 := congrArg G.matrix (mul_inv_cancel g)
  have h₂ :
      (G.matrix g)ᵀ * ambientForm G.weight G.degree * G.matrix g = ambientForm G.weight G.degree :=
    G.le_ambientGroup g.2
  refine (charpoly_eq_of_mul_eq_mul ((isUnit_iff_isUnit_det _).mp hΩ).ne_zero ?_).symm.trans
    (G.matrix g).charpoly_transpose
  nth_rw 2 [← h₂]
  rw [Matrix.mul_assoc _ (G.matrix g), h₁, Matrix.mul_one]

private lemma count_roots_prod_X_sub_C_pow {ι : Type*} [Fintype ι] {z : ι → ℂ} (hz : z.Injective)
    (a : ι → ℕ) (i : ι) : (∏ j, (X - C (z j)) ^ a j).roots.count (z i) = a i := by
  classical
  rw [roots_prod _ _ (prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)),
    Multiset.count_bind]
  simp [Multiset.count_singleton, hz.eq_iff]

private lemma eq_rev_of_charpoly_eq {a : Fin (G.weight + 1) → ℕ} (p : Fin (G.weight + 1))
    (ha : ∀ u, (G.matrix (h u)).charpoly = ∏ i : Fin (G.weight + 1),
      (X - C ((u ^ (2 * (i : ℤ) - G.weight) : Circle) : ℂ)) ^ a i) : a p = a p.rev := by
  let u : Circle := .exp (2 * Real.pi * √2)
  let z : Fin (G.weight + 1) → ℂ := fun i ↦ ((u ^ (2 * (i : ℤ) - G.weight) : Circle) : ℂ)
  have hz : z.Injective := fun i j hij ↦ by
    have h₁ : 2 * (i : ℤ) - G.weight = 2 * (j : ℤ) - G.weight :=
      injective_zpow_iff_not_isOfFinOrder.mpr (fun hu ↦
        Circle.isOfFinOrder_exp_two_pi_mul_iff.mp hu irrational_sqrt_two) (Circle.coe_injective hij)
    omega
  have h₁ : ∏ i, (X - C (z i)) ^ a i = ∏ i, (X - C (z i)) ^ a i.rev := by
    rw [← ha u, ← charpoly_matrix_inv, ← map_inv, ha, ← Equiv.prod_comp Fin.revPerm]
    refine prod_congr rfl fun i _ ↦ ?_
    have h₂ : -(2 * ((i.rev : ℕ) : ℤ) - G.weight) = 2 * (i : ℤ) - G.weight := by
      grind
    rw [Fin.revPerm_apply, inv_zpow' u, h₂]
  rw [← count_roots_prod_X_sub_C_pow hz a p, h₁, count_roots_prod_X_sub_C_pow hz (a ·.rev)]

variable (G) in
/-- **The Hodge condition holds exactly when there is a Hodge circle in the sense of Tau Ceti**,
whose Hodge numbers `h^{p,w-p}` are indexed by `p` and symmetric in odd weight. The symmetry is no
further condition, since an element of a Sato–Tate group and its inverse have the same
characteristic polynomial. -/
lemma hodgeCondition_iff : G.HodgeCondition ↔ ∃ (H : SatoTate.HodgeNumbers G.weight G.degree)
    (h : Circle →ₜ* G.toSubgroup), SatoTate.IsHodgeCircle H ⟨G.toSubgroup, G.isClosed⟩ h := by
  refine ⟨fun ⟨h, hodge, h₀, hh, hpq⟩ ↦ ?_, fun ⟨H, h, h₀, hh⟩ ↦ ?_⟩
  · rcases (hasHodgeEigenvalues_iff hpq).mp hh with ⟨h₁, h₂⟩
    exact ⟨⟨fun p ↦ hodge p (G.weight - p), h₁, fun _ ↦ (eq_rev_of_charpoly_eq · h₂)⟩, h, h₀, h₂⟩
  · let hodge : ℕ → ℕ → ℕ := fun p q ↦ if hpq : p + q = G.weight then H.h ⟨p, by omega⟩ else 0
    have h₁ (p : Fin (G.weight + 1)) : hodge p (G.weight - p) = H.h p := dite_eq_left (by omega)
    have hpq (p q : ℕ) (hne : hodge p q ≠ 0) : p + q = G.weight := (dite_ne_right_iff.mp hne).1
    refine ⟨h, hodge, h₀, (hasHodgeEigenvalues_iff hpq).mpr ?_, hpq⟩
    simpa [h₁] using ⟨H.sum_eq, hh⟩

end SatoTateGroup

namespace WeierstrassCurve

/-- **The Sato–Tate group of an elliptic curve satisfies the Hodge condition**: it contains `U(1)`
in each of its three cases. -/
lemma hodgeCondition_satoTateGroup {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] :
    W.satoTateGroup.HodgeCondition := by
  have h : satoTateU1.HodgeCondition := torusU1_eq_satoTateU1 ▸ hodgeCondition_torusU1
  unfold satoTateGroup
  split_ifs
  · exact h
  · exact h.mono satoTateNU1.isClosed satoTateNU1.le_ambientGroup fun _ ↦ .inl
  · exact h.mono satoTateSU2.isClosed le_rfl satoTateU1.le_ambientGroup

end WeierstrassCurve
