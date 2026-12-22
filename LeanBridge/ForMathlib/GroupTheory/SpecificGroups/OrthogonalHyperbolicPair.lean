import LeanBridge.ForMathlib.GroupTheory.SpecificGroups.OmegaGroup
import Mathlib.GroupTheory.GroupAction.Transitive
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Nonsingular

/-!
# Orthogonal groups acting on hyperbolic pairs

A hyperbolic pair of a quadratic form `Q` is a pair `(u, w)` of vectors with `Q u = Q w = 0` and
`polar Q u w = 1`. Let `Q = [0, 0] ⊥ Q'` be the orthogonal sum of the hyperbolic plane
`[0, 0] = x₀ x₁` (Tau Ceti's `TauCeti.binaryQuadraticForm F 0 0`) and a quadratic form `Q'` on a
finite-dimensional space `W` whose polar form is nondegenerate. Then `O(Q)` acts transitively on the
hyperbolic pairs of `Q`, in every characteristic: the polar complement of a hyperbolic pair `(u, w)`
is isometric to `Q'` (Tau Ceti's splitting
`QuadraticForm.equivalent_binaryQuadraticForm_zero_prod_restrict_orthogonal` and Witt cancellation
of the hyperbolic plane, `TauCeti.equivalent_of_equivalent_binaryQuadraticForm_zero_prod`), and
`(x, v) ↦ x₀ u + x₁ w + σ v` lies in `O(Q)` for such an isometry `σ`. The stabiliser of the pair
`(e₀, 0), (e₁, 0)` of coordinate vectors is `O(Q')`, acting on the second factor, and every nonzero
vector `u` with `Q u = 0` lies in a hyperbolic pair, hence in exactly `|W|` of them. The
orbit–stabiliser theorem then gives `|O(Q)| = Z |W| |O(Q')|`, where `Z` is the number of nonzero
vectors `v` with `Q v = 0`. This is the inductive step of the orders of the orthogonal groups
`O⁺(2m, q)` and `O⁻(2m, q)` for every `q`.

## Main definitions

* `QuadraticForm.hyperbolicPairs`: the hyperbolic pairs of `Q`, a subset of `V × V` invariant under
  `O(Q)`.

## Main results

* `QuadraticForm.exists_smul_eq_of_mem_hyperbolicPairs`: `O([0, 0] ⊥ Q')` acts transitively on the
  hyperbolic pairs.
* `QuadraticForm.natCard_orthogonalGroup_binaryQuadraticForm_prod`:
  `|O([0, 0] ⊥ Q')| = Z |W| |O(Q')|`.
-/

open MulAction TauCeti QuadraticMap

namespace QuadraticForm

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  {Q : QuadraticForm F V} {Q' : QuadraticForm F W}

variable (Q) in
/-- The **hyperbolic pairs** of a quadratic form `Q`: the pairs `(u, w)` of vectors with
`Q u = Q w = 0` and `polar Q u w = 1`, a subset of `V × V` invariant under `O(Q)`. -/
def hyperbolicPairs : SubMulAction (orthogonalGroup Q) (V × V) where
  carrier := {p | Q p.1 = 0 ∧ Q p.2 = 0 ∧ polar Q p.1 p.2 = 1}
  smul_mem' g _ hp := ⟨(map_app_of_mem_orthogonalGroup g.2 _).trans hp.1,
    (map_app_of_mem_orthogonalGroup g.2 _).trans hp.2.1,
    (polar_apply_of_mem_orthogonalGroup g.2 _ _).trans hp.2.2⟩

lemma mem_hyperbolicPairs_iff {p : V × V} :
    p ∈ hyperbolicPairs Q ↔ Q p.1 = 0 ∧ Q p.2 = 0 ∧ polar Q p.1 p.2 = 1 :=
  Iff.rfl

lemma ker_polarBilin_binaryQuadraticForm_prod (hQ' : (polarBilin Q').ker = ⊥) :
    (polarBilin ((binaryQuadraticForm F 0 0).prod Q')).ker = ⊥ :=
  ker_polarBilin_prod (LinearMap.separatingLeft_iff_ker_eq_bot.mp
    nondegenerate_polarBilin_binaryQuadraticForm_zero.1) hQ'

variable (Q') in
lemma single_mem_hyperbolicPairs_binaryQuadraticForm_prod :
    ((Pi.single 0 1, 0), (Pi.single 1 1, 0)) ∈
      hyperbolicPairs ((binaryQuadraticForm F 0 0).prod Q') :=
  ⟨by simp, by simp, by simp⟩

variable (Q') in
lemma natCard_stabilizer_single_hyperbolicPairs :
    Nat.card (stabilizer (orthogonalGroup ((binaryQuadraticForm F 0 0).prod Q'))
      (⟨_, single_mem_hyperbolicPairs_binaryQuadraticForm_prod Q'⟩ : hyperbolicPairs _)) =
      Nat.card (orthogonalGroup Q') := by
  let φ : orthogonalGroup Q' →* orthogonalGroup ((binaryQuadraticForm F 0 0).prod Q') :=
    (orthogonalGroupProd _ Q').comp (MonoidHom.inr _ _)
  have hφ : Function.Injective φ :=
    (orthogonalGroupProd_injective _ Q').comp (Prod.mk_right_injective 1)
  have h : stabilizer _
      (⟨_, single_mem_hyperbolicPairs_binaryQuadraticForm_prod Q'⟩ : hyperbolicPairs _) =
      φ.range := by
    ext g
    rw [mem_stabilizer_iff, Subtype.ext_iff, SubMulAction.val_smul, Prod.ext_iff]
    constructor
    · rintro ⟨h₀, h₁⟩
      simp only [Subgroup.smul_def, Prod.smul_fst, Prod.smul_snd, LinearEquiv.smul_def] at h₀ h₁
      have hg₁ (x : Fin 2 → F) : (g : ((Fin 2 → F) × W) ≃ₗ[F] (Fin 2 → F) × W) (x, 0) = (x, 0) := by
        have hx :
            ((x, 0) : (Fin 2 → F) × W) = x 0 • (Pi.single 0 1, 0) + x 1 • (Pi.single 1 1, 0) := by
          ext i
          · fin_cases i <;> simp
          · simp
        rw [hx, map_add, map_smul, map_smul, h₀, h₁]
      have hg₂ (v : W) : ((g : ((Fin 2 → F) × W) ≃ₗ[F] (Fin 2 → F) × W) (0, v)).1 = 0 := by
        have k (x : Fin 2 → F) : polar ((binaryQuadraticForm F 0 0).prod Q')
            ((g : ((Fin 2 → F) × W) ≃ₗ[F] (Fin 2 → F) × W) (0, v)) (x, 0) = 0 := by
          rw [← hg₁ x, polar_apply_of_mem_orthogonalGroup g.2]
          simp
        ext i
        fin_cases i
        · simpa using k (Pi.single 1 1)
        · simpa using k (Pi.single 0 1)
      rcases (mem_range_orthogonalGroupProd_iff _ Q').mpr ⟨fun _ ↦ by rw [hg₁], hg₂⟩ with
        ⟨⟨g₁, g₂⟩, rfl⟩
      have hg : g₁ = 1 := Subtype.ext <| LinearEquiv.ext fun x ↦ by
        simpa using hg₁ x
      exact ⟨g₂, by simp [φ, hg]⟩
    · rintro ⟨_, rfl⟩
      simp [φ, Subgroup.smul_def]
  rw [h, Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv.symm]

variable (Q') in
/-- The partners of `(e₀, 0)` in `[0, 0] ⊥ Q'`, the vectors `w` with `([0, 0] ⊥ Q') w = 0` and
`polar ([0, 0] ⊥ Q') (e₀, 0) w = 1`, are the `((-Q' v, 1), v)` for `v` in `W`. -/
private def singlePartnersEquiv : {w // ((binaryQuadraticForm F 0 0).prod Q') w = 0 ∧
    polar ((binaryQuadraticForm F 0 0).prod Q') (Pi.single 0 1, 0) w = 1} ≃ W where
  toFun w := w.1.2
  invFun v := ⟨(![-Q' v, 1], v), by simp, by simp⟩
  left_inv w := by
    rcases w with ⟨⟨x, _⟩, h₀, h₁⟩
    simp at h₀ h₁
    refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) rfl)
    fin_cases i
    · simp
      linear_combination -h₀ + x 0 * h₁
    · simp
      linear_combination -h₁
  right_inv _ := rfl

variable [FiniteDimensional F W] in
/-- **`O([0, 0] ⊥ Q')` acts transitively on the hyperbolic pairs**, in every characteristic, when
the polar form of `Q'` is nondegenerate: every hyperbolic pair is the image of the pair `(e₀, 0)`,
`(e₁, 0)` of coordinate vectors. -/
lemma exists_smul_eq_of_mem_hyperbolicPairs (hQ' : (polarBilin Q').ker = ⊥)
    {p : ((Fin 2 → F) × W) × ((Fin 2 → F) × W)}
    (hp : p ∈ hyperbolicPairs ((binaryQuadraticForm F 0 0).prod Q')) :
    ∃ g : orthogonalGroup ((binaryQuadraticForm F 0 0).prod Q'),
      g • ((Pi.single 0 1, 0), (Pi.single 1 1, 0)) = p := by
  rcases p with ⟨u, w⟩
  rcases hp with ⟨hu, hw, huw⟩
  rcases equivalent_of_equivalent_binaryQuadraticForm_zero_prod
    (equivalent_binaryQuadraticForm_zero_prod_restrict_orthogonal hu hw huw) with ⟨σ⟩
  let f : Module.End F ((Fin 2 → F) × W) := LinearMap.coprod
    ((LinearMap.proj 0).smulRight u + (LinearMap.proj 1).smulRight w)
    ((Submodule.subtype _).comp σ.toLinearEquiv.toLinearMap)
  have hf (x : (Fin 2 → F) × W) :
      ((binaryQuadraticForm F 0 0).prod Q') (f x) = ((binaryQuadraticForm F 0 0).prod Q') x := by
    have h : polar ((binaryQuadraticForm F 0 0).prod Q') (x.1 0 • u + x.1 1 • w) (σ x.2) = 0 :=
      (σ x.2).2 _ (Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩)
    have h' : ((binaryQuadraticForm F 0 0).prod Q') (σ x.2) = Q' x.2 := σ.map_app x.2
    have hx : f x = x.1 0 • u + x.1 1 • w + (σ x.2 : (Fin 2 → F) × W) := rfl
    rw [hx, QuadraticMap.map_add ((binaryQuadraticForm F 0 0).prod Q'), h, h',
      apply_smul_add_smul_of_polar_eq_one hu hw huw]
    simp
  rcases exists_orthogonalGroup_toLinearMap_eq
    (LinearMap.separatingLeft_iff_ker_eq_bot.mpr (ker_polarBilin_binaryQuadraticForm_prod hQ')) hf
    with ⟨g, hg⟩
  refine ⟨g, Prod.ext ?_ ?_⟩
  · simpa [f, Subgroup.smul_def] using LinearMap.congr_fun hg (Pi.single 0 1, 0)
  · simpa [f, Subgroup.smul_def] using LinearMap.congr_fun hg (Pi.single 1 1, 0)

variable [FiniteDimensional F W] in
lemma natCard_hyperbolicPairs_binaryQuadraticForm_prod (hQ' : (polarBilin Q').ker = ⊥) :
    Nat.card (hyperbolicPairs ((binaryQuadraticForm F 0 0).prod Q')) =
      Nat.card {v // ((binaryQuadraticForm F 0 0).prod Q') v = 0 ∧ v ≠ 0} * Nat.card W := by
  have hP (u : {v // ((binaryQuadraticForm F 0 0).prod Q') v = 0 ∧ v ≠ 0}) : Nonempty
      ({w // ((binaryQuadraticForm F 0 0).prod Q') w = 0 ∧
        polar ((binaryQuadraticForm F 0 0).prod Q') u w = 1} ≃ W) := by
    rcases exists_isotropic_polar_eq_one_of_radical_eq_bot (eq_bot_mono radical_le_ker_polarBilin
      (ker_polarBilin_binaryQuadraticForm_prod hQ')) u.2.2 u.2.1 with ⟨w, hw, huw⟩
    rcases exists_smul_eq_of_mem_hyperbolicPairs hQ' (p := (u, w)) ⟨u.2.1, hw, huw⟩ with ⟨g, hg⟩
    have hu : (g : ((Fin 2 → F) × W) ≃ₗ[F] (Fin 2 → F) × W) (Pi.single 0 1, 0) = u :=
      congrArg Prod.fst hg
    refine ⟨(Equiv.subtypeEquiv (g : ((Fin 2 → F) × W) ≃ₗ[F] (Fin 2 → F) × W).toEquiv
      fun _ ↦ ?_).symm.trans (singlePartnersEquiv Q')⟩
    rw [← hu]
    simp [map_app_of_mem_orthogonalGroup g.2]
  rw [← Nat.card_prod, ← Nat.card_congr (Equiv.sigmaEquivProdOfEquiv fun u ↦ (hP u).some)]
  exact Nat.card_congr
    { toFun p := ⟨⟨p.1.1, p.2.1, fun h ↦ by simpa [h] using p.2.2.2⟩, ⟨p.1.2, p.2.2⟩⟩
      invFun s := ⟨(s.1.1, s.2.1), s.1.2.1, s.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }

variable [FiniteDimensional F W] in
/-- **`|O([0, 0] ⊥ Q')| = Z |W| |O(Q')|`**, in every characteristic, when the polar form of `Q'` is
nondegenerate, `Z` being the number of nonzero vectors `v` with `([0, 0] ⊥ Q') v = 0`:
`O([0, 0] ⊥ Q')` acts transitively on the hyperbolic pairs
(`QuadraticForm.exists_smul_eq_of_mem_hyperbolicPairs`), the stabiliser of `(e₀, 0), (e₁, 0)` is
`O(Q')`, and every nonzero vector `u` with `([0, 0] ⊥ Q') u = 0` lies in `|W|` hyperbolic pairs
`(u, w)`. Over an infinite field both sides are `0`, as `Nat.card` of an infinite type. -/
lemma natCard_orthogonalGroup_binaryQuadraticForm_prod (hQ' : (polarBilin Q').ker = ⊥) :
    Nat.card (orthogonalGroup ((binaryQuadraticForm F 0 0).prod Q')) =
      Nat.card {v // ((binaryQuadraticForm F 0 0).prod Q') v = 0 ∧ v ≠ 0} * Nat.card W *
          Nat.card (orthogonalGroup Q') := by
  have h : IsPretransitive (orthogonalGroup ((binaryQuadraticForm F 0 0).prod Q'))
      (hyperbolicPairs ((binaryQuadraticForm F 0 0).prod Q')) :=
    (isPretransitive_iff_base ⟨_, single_mem_hyperbolicPairs_binaryQuadraticForm_prod Q'⟩).mpr
      fun p ↦ (exists_smul_eq_of_mem_hyperbolicPairs hQ' p.2).imp fun _ hg ↦ Subtype.ext hg
  rw [← Subgroup.card_mul_index (stabilizer _
    (⟨_, single_mem_hyperbolicPairs_binaryQuadraticForm_prod Q'⟩ : hyperbolicPairs _)),
    index_stabilizer_of_transitive, natCard_stabilizer_single_hyperbolicPairs,
    natCard_hyperbolicPairs_binaryQuadraticForm_prod hQ', mul_comm]

end QuadraticForm
