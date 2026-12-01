import Mathlib.Analysis.InnerProductSpace.PiL2
import LeanBridge.ForMathlib.LinearAlgebra.RootSystem.EuclideanIrreducible

/-!
# Root systems generating the same lattice

LMFDB `lattice.root_lattice` says that in some cases several root systems generate the same lattice.
In the plane, the root systems `A₁ × A₁ = {±e₁, ±e₂}` and `B₂ = {±e₁, ±e₂, ±e₁ ± e₂}` are not
isomorphic, having `4` and `8` roots, but both generate the lattice `ℤ²`. Irreducible root systems
do it too: in space, `D₃ = {±eᵢ ± eⱼ}` and `C₃ = {±2eᵢ, ±eᵢ ± eⱼ}` are irreducible and not
isomorphic, having `12` and `18` roots, but both generate the same lattice, since each `±2eᵢ` is
the sum of two roots of `D₃`.

Integral root systems are checked by computation: a finite set `S` of integral vectors in `ℤⁿ` gives
a root system in `ℝⁿ` as soon as it has, for each `i`, two vectors adding up to `2eᵢ`, its vectors
are pairwise non-proportional but for `±`, `v ⬝ v` divides `2 v ⬝ w`, and `S` is stable under the
integral reflections `w ↦ w - (2 v ⬝ w / v ⬝ v) v`. The root system is irreducible as soon as some
vector of `S` is joined to every vector of `S` in at most two steps between non-orthogonal vectors.
All these conditions are decidable.

## Main definitions

* `EuclideanRootSystem.intCastLp`: the embedding of `ℤⁿ` in `ℝⁿ`.
* `EuclideanRootSystem.rootsA₁A₁` and `EuclideanRootSystem.rootsB₂`: the root systems `A₁ × A₁`
  and `B₂` in `ℤ²`.
* `EuclideanRootSystem.rootsD₃` and `EuclideanRootSystem.rootsC₃`: the root systems `D₃` and `C₃`
  in `ℤ³`.

## Main results

* `EuclideanRootSystem.isEuclideanRootSystem_image_intCastLp` and
  `EuclideanRootSystem.isProdIrreducible_image_intCastLp`: the computational criteria for an
  integral root system and for its irreducibility.
* `EuclideanRootSystem.rootLattice_rootsA₁A₁_eq_rootLattice_rootsB₂` and
  `EuclideanRootSystem.not_isomorphic_rootsA₁A₁_rootsB₂` (LMFDB `lattice.root_lattice`): `A₁ × A₁`
  and `B₂` generate the same lattice `ℤ²`, but they are not isomorphic.
* `EuclideanRootSystem.isProdIrreducible_rootsD₃`, `EuclideanRootSystem.isProdIrreducible_rootsC₃`,
  `EuclideanRootSystem.rootLattice_rootsD₃_eq_rootLattice_rootsC₃` and
  `EuclideanRootSystem.not_isomorphic_rootsD₃_rootsC₃` (LMFDB `lattice.root_lattice`): the
  irreducible root systems `D₃` and `C₃` generate the same lattice, but they are not isomorphic.
-/

open Set WithLp

open Submodule (span span_le subset_span)

open scoped RealInnerProductSpace

namespace EuclideanRootSystem

variable {n : ℕ}

variable (n) in
/-- The embedding of `ℤⁿ` in the Euclidean space `ℝⁿ`. -/
noncomputable def intCastLp : (Fin n → ℤ) →+ EuclideanSpace ℝ (Fin n) where
  toFun v := toLp 2 fun i ↦ (v i : ℝ)
  map_zero' := by
    ext
    simp
  map_add' v w := by
    ext
    simp

lemma intCastLp_apply (v : Fin n → ℤ) (i : Fin n) : intCastLp n v i = v i :=
  rfl

lemma intCastLp_injective : Function.Injective (intCastLp n) := fun v w hvw ↦
  funext fun i ↦ Int.cast_injective (α := ℝ) <| by rw [← intCastLp_apply, hvw, intCastLp_apply]

lemma intCastLp_smul (k : ℤ) (v : Fin n → ℤ) : intCastLp n (k • v) = (k : ℝ) • intCastLp n v := by
  ext
  simp [intCastLp_apply]

lemma inner_intCastLp (v w : Fin n → ℤ) : ⟪intCastLp n v, intCastLp n w⟫ = ((v ⬝ᵥ w : ℤ) : ℝ) := by
  simp [PiLp.inner_apply, intCastLp_apply, dotProduct, mul_comm]

lemma intCastLp_single_two (i : Fin n) :
    intCastLp n (Pi.single i 2) = (2 : ℝ) • EuclideanSpace.single i 1 := by
  ext j
  simp [intCastLp_apply, Pi.single_apply]

/-- **A finite set of integral vectors is a root system in `ℝⁿ`** when it has, for each `i`, two
vectors adding up to `2eᵢ`, its vectors are pairwise non-proportional but for `±`, `v ⬝ v` divides
`2 v ⬝ w`, and it is stable under the integral reflections `w ↦ w - (2 v ⬝ w / v ⬝ v) v`. -/
lemma isEuclideanRootSystem_image_intCastLp (S : Finset (Fin n → ℤ)) (h0 : 0 ∉ S)
    (hspan : ∀ i, ∃ v ∈ S, ∃ w ∈ S, v + w = Pi.single i 2)
    (hred : ∀ v ∈ S, ∀ w ∈ S, (∀ i j, v i * w j = v j * w i) → w = v ∨ w = -v)
    (hdvd : ∀ v ∈ S, ∀ w ∈ S, v ⬝ᵥ v ∣ 2 * v ⬝ᵥ w)
    (hrefl : ∀ v ∈ S, ∀ w ∈ S, w - (2 * v ⬝ᵥ w / v ⬝ᵥ v) • v ∈ S) :
    IsEuclideanRootSystem (intCastLp n '' S) := by
  have hne (v : Fin n → ℤ) (hv : v ∈ S) : ((v ⬝ᵥ v : ℤ) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr fun hvv ↦ h0 (dotProduct_self_eq_zero.mp hvv ▸ hv)
  have hcoeff (v : Fin n → ℤ) (hv : v ∈ S) (w : Fin n → ℤ) (hw : w ∈ S) :
      2 * ⟪intCastLp n v, intCastLp n w⟫ / ⟪intCastLp n v, intCastLp n v⟫ =
        ((2 * v ⬝ᵥ w / v ⬝ᵥ v : ℤ) : ℝ) := by
    rw [inner_intCastLp, inner_intCastLp, Int.cast_div (hdvd v hv w hw) (hne v hv), Int.cast_mul,
      Int.cast_two]
  refine ⟨S.finite_toSet.image _, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨v, hv, hv0⟩
    exact h0 (intCastLp_injective (hv0.trans (map_zero _).symm) ▸ hv)
  · refine eq_top_iff.mpr <| (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq.symm.le.trans <|
      span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rcases hspan i with ⟨v, hv, w, hw, hvw⟩
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, SetLike.mem_coe,
      ← Submodule.smul_mem_iff _ (two_ne_zero' ℝ), ← intCastLp_single_two, ← hvw, map_add]
    exact add_mem (subset_span ⟨v, hv, rfl⟩) (subset_span ⟨w, hw, rfl⟩)
  · rintro _ ⟨v, hv, rfl⟩ c ⟨w, hw, hcw⟩
    have hprop (i j : Fin n) : v i * w j = v j * w i := Int.cast_injective (α := ℝ) <| by
      rw [Int.cast_mul, Int.cast_mul, ← intCastLp_apply w, ← intCastLp_apply w, hcw]
      simp only [PiLp.smul_apply, intCastLp_apply]
      ring1
    rcases hred v hv w hw hprop with rfl | rfl
    · exact .inl hcw.symm
    · exact .inr (hcw.symm.trans (map_neg _ _))
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    exact ⟨_, hcoeff v hv w hw⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    refine ⟨_, hrefl v hv w hw, ?_⟩
    rw [map_sub, intCastLp_smul, hcoeff v hv w hw]

/-- **An integral root system is irreducible** (for the product) as soon as some root `v` is joined
to every root `w` in at most two steps between non-orthogonal roots. -/
lemma isProdIrreducible_image_intCastLp {S : Finset (Fin n → ℤ)}
    (h : IsEuclideanRootSystem (intCastLp n '' S))
    (hconn : ∃ v ∈ S, ∀ w ∈ S, v ⬝ᵥ w ≠ 0 ∨ ∃ u ∈ S, v ⬝ᵥ u ≠ 0 ∧ u ⬝ᵥ w ≠ 0) :
    IsProdIrreducible (intCastLp n '' S) := by
  have hreach (v w : Fin n → ℤ) (hv : v ∈ S) (hw : w ∈ S) (hvw : v ⬝ᵥ w ≠ 0) :
      h.toRootPairing.nonorthogonalGraph.Reachable ⟨_, v, hv, rfl⟩ ⟨_, w, hw, rfl⟩ := by
    rcases eq_or_ne v w with rfl | hne
    · rfl
    refine (h.toRootPairing.nonorthogonalGraph_adj.mpr ⟨fun heq ↦ hne <| intCastLp_injective <|
      congrArg Subtype.val heq, fun horth ↦ hvw ?_⟩).reachable
    have hvv : ((v ⬝ᵥ v : ℤ) : ℝ) ≠ 0 :=
      inner_intCastLp v v ▸ inner_self_ne_zero.mpr (h.ne_zero ⟨v, hv, rfl⟩)
    have hpair : 2 * ⟪intCastLp n v, intCastLp n w⟫ / ⟪intCastLp n v, intCastLp n v⟫ = 0 :=
      (h.toRootPairing_pairing ⟨_, w, hw, rfl⟩ ⟨_, v, hv, rfl⟩).symm.trans horth.2
    rwa [inner_intCastLp, inner_intCastLp, div_eq_zero_iff, or_iff_left hvv, mul_eq_zero,
      or_iff_right (two_ne_zero' ℝ), Int.cast_eq_zero] at hpair
  rw [h.isProdIrreducible_iff, RootPairing.isIrreducible_iff_connected_nonorthogonalGraph,
    SimpleGraph.connected_iff_exists_forall_reachable]
  rcases hconn with ⟨v, hv, hconn⟩
  refine ⟨⟨_, v, hv, rfl⟩, ?_⟩
  rintro ⟨_, w, hw, rfl⟩
  rcases hconn w hw with hvw | ⟨u, hu, hvu, huw⟩
  · exact hreach v w hv hw hvw
  · exact (hreach v u hv hu hvu).trans (hreach u w hu hw huw)

lemma rootLattice_image_intCastLp (S : Finset (Fin n → ℤ)) (hbasis : ∀ i, Pi.single i 1 ∈ S) :
    rootLattice (intCastLp n '' S) = LinearMap.range (intCastLp n).toIntLinearMap := by
  have hS : span ℤ (S : Set (Fin n → ℤ)) = ⊤ :=
    eq_top_iff.mpr <| (Pi.basisFun ℤ (Fin n)).span_eq.symm.le.trans <| Submodule.span_mono <| by
      rintro _ ⟨i, rfl⟩
      rw [Pi.basisFun_apply]
      exact hbasis i
  rw [rootLattice, ← AddMonoidHom.coe_toIntLinearMap, Submodule.span_image, hS, Submodule.map_top]

lemma rootLattice_image_intCastLp_le {S T : Finset (Fin n → ℤ)}
    (hST : ∀ v ∈ T, v ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = v) :
    rootLattice (intCastLp n '' T) ≤ rootLattice (intCastLp n '' S) := by
  refine span_le.mpr ?_
  rintro _ ⟨v, hv, rfl⟩
  rcases hST v hv with hvS | ⟨a, ha, b, hb, rfl⟩
  · exact subset_span ⟨v, hvS, rfl⟩
  · rw [map_add]
    exact add_mem (subset_span ⟨a, ha, rfl⟩) (subset_span ⟨b, hb, rfl⟩)

lemma not_isomorphic_image_intCastLp {S T : Finset (Fin n → ℤ)} (hST : S.card ≠ T.card) :
    ¬Isomorphic (intCastLp n '' S) (intCastLp n '' T) := by
  rintro ⟨f, hf⟩
  have hcard : (f '' (intCastLp n '' S)).ncard = (intCastLp n '' T).ncard := congrArg ncard hf
  rw [ncard_image_of_injective _ f.injective, ncard_image_of_injective _ intCastLp_injective,
    ncard_image_of_injective _ intCastLp_injective, ncard_coe_finset, ncard_coe_finset] at hcard
  exact hST hcard

/-- The root system **`A₁ × A₁`** in `ℤ²`: the vectors `±e₁` and `±e₂`. -/
def rootsA₁A₁ : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}

/-- The root system **`B₂`** in `ℤ²`: the vectors `±e₁`, `±e₂` and `±e₁ ± e₂`. -/
def rootsB₂ : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 1], ![1, -1], ![-1, 1], ![-1, -1]}

lemma isEuclideanRootSystem_rootsA₁A₁ : IsEuclideanRootSystem (intCastLp 2 '' rootsA₁A₁) :=
  isEuclideanRootSystem_image_intCastLp _ (by decide) (by decide) (by decide) (by decide)
    (by decide)

lemma isEuclideanRootSystem_rootsB₂ : IsEuclideanRootSystem (intCastLp 2 '' rootsB₂) :=
  isEuclideanRootSystem_image_intCastLp _ (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **`A₁ × A₁` and `B₂` generate the same lattice** (LMFDB `lattice.root_lattice`), `ℤ²`. -/
lemma rootLattice_rootsA₁A₁_eq_rootLattice_rootsB₂ :
    rootLattice (intCastLp 2 '' rootsA₁A₁) = rootLattice (intCastLp 2 '' rootsB₂) := by
  rw [rootLattice_image_intCastLp _ (by decide), rootLattice_image_intCastLp _ (by decide)]

/-- **`A₁ × A₁` and `B₂` are not isomorphic** (LMFDB `lattice.root_lattice`): they have `4` and
`8` roots. -/
lemma not_isomorphic_rootsA₁A₁_rootsB₂ :
    ¬Isomorphic (intCastLp 2 '' rootsA₁A₁) (intCastLp 2 '' rootsB₂) :=
  not_isomorphic_image_intCastLp (by decide)

/-- The root system **`D₃`** in `ℤ³`: the vectors `±eᵢ ± eⱼ` for `i ≠ j`. -/
def rootsD₃ : Finset (Fin 3 → ℤ) :=
  {![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![-1, 0, 1],
    ![-1, 0, -1], ![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1]}

/-- The root system **`C₃`** in `ℤ³`: the vectors `±2eᵢ`, and `±eᵢ ± eⱼ` for `i ≠ j`. -/
def rootsC₃ : Finset (Fin 3 → ℤ) :=
  {![2, 0, 0], ![-2, 0, 0], ![0, 2, 0], ![0, -2, 0], ![0, 0, 2], ![0, 0, -2], ![1, 1, 0],
    ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1],
    ![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1]}

lemma isEuclideanRootSystem_rootsD₃ : IsEuclideanRootSystem (intCastLp 3 '' rootsD₃) :=
  isEuclideanRootSystem_image_intCastLp _ (by decide) (by decide) (by decide) (by decide)
    (by decide)

lemma isEuclideanRootSystem_rootsC₃ : IsEuclideanRootSystem (intCastLp 3 '' rootsC₃) :=
  isEuclideanRootSystem_image_intCastLp _ (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **The root system `D₃` is irreducible** (LMFDB `lattice.root_lattice`). -/
lemma isProdIrreducible_rootsD₃ : IsProdIrreducible (intCastLp 3 '' rootsD₃) :=
  isProdIrreducible_image_intCastLp isEuclideanRootSystem_rootsD₃ (by decide)

/-- **The root system `C₃` is irreducible** (LMFDB `lattice.root_lattice`). -/
lemma isProdIrreducible_rootsC₃ : IsProdIrreducible (intCastLp 3 '' rootsC₃) :=
  isProdIrreducible_image_intCastLp isEuclideanRootSystem_rootsC₃ (by decide)

/-- **`D₃` and `C₃` generate the same lattice** (LMFDB `lattice.root_lattice`): each `±2eᵢ` is a
sum of two roots of `D₃`. -/
lemma rootLattice_rootsD₃_eq_rootLattice_rootsC₃ :
    rootLattice (intCastLp 3 '' rootsD₃) = rootLattice (intCastLp 3 '' rootsC₃) :=
  le_antisymm (rootLattice_image_intCastLp_le (by decide))
    (rootLattice_image_intCastLp_le (by decide))

/-- **`D₃` and `C₃` are not isomorphic** (LMFDB `lattice.root_lattice`): they have `12` and `18`
roots. -/
lemma not_isomorphic_rootsD₃_rootsC₃ :
    ¬Isomorphic (intCastLp 3 '' rootsD₃) (intCastLp 3 '' rootsC₃) :=
  not_isomorphic_image_intCastLp (by decide)

end EuclideanRootSystem
