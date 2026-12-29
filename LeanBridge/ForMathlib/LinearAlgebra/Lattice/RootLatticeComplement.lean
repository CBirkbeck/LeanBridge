import TauCeti.LinearAlgebra.ExtendByZero
import TauCeti.LinearAlgebra.IntegralLattice.PrimitiveEmbedding
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.WeylGroup
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.HighestRoot

/-!
# The root lattices `E₇` and `E₆` as orthogonal complements in `E₈`

Write `B` for the form of the root lattice `E₈`, and call its vectors of norm `2` its roots. The
orthogonal complement of a root in `E₈` is a root lattice `E₇`, and that of two roots `a` and `b`
with `B(a, b) = -1`, which span a root lattice `A₂`, is a root lattice `E₆`.

In coordinates with respect to the simple roots `α₁, …, α₈` of Bourbaki, extension by zero embeds
`E₇` and `E₆` in `E₈` as the sublattices of the vectors `y` with `y₈ = 0` and with `y₇ = y₈ = 0`.
The highest root `θ` has `B(θ, y) = y₈`, and `B(-α₈, y) = y₇ - 2 y₈`, so these sublattices are the
orthogonal complements of `θ`, and of `θ` and `-α₈`, and `B(θ, -α₈) = -1`. The general case follows,
because the isometry group of `E₈` acts transitively on the roots, by Tau Ceti's
`TauCeti.IntegralLattice.exists_carrierEquiv_typeE₈RootVector_eq`, and on the pairs of roots
`(a, b)` with `B(a, b) = -1`.

Two lattices with primitive embeddings in a third lattice that have the same rational image are
isometric. So a lattice with a primitive embedding in `E₈` whose rational image is the orthogonal
complement of `a`, or of `a` and `b`, is isometric to `E₇`, or to `E₆`.

## Main results

* `TauCeti.IntegralLattice.IsPrimitiveEmbedding.nonempty_isometry_of_range_eq`: two lattices with
  primitive embeddings in the same lattice that have the same rational image are isometric.
* `TauCeti.IntegralLattice.IsPosDef.exists_carrierEquiv_eq_self_and_carrierEquiv_eq`: in a positive
  definite lattice, the isometries that fix a root `a` act transitively on the roots `b` with
  `B(a, b) = -1`.
* `LeanBridge.IntegralLattice.isPrimitiveEmbedding_extendByZero`: the lattice of a principal
  submatrix of a Gram matrix embeds primitively in the lattice of that Gram matrix.
* `LeanBridge.IntegralLattice.exists_carrierEquiv_typeE₈RootLattice_eq_and_eq`: the isometries of
  `E₈` act transitively on the pairs of roots `(a, b)` with `B(a, b) = -1`.
* `LeanBridge.IntegralLattice.exists_isPrimitiveEmbedding_typeE₇RootLattice`: the orthogonal
  complement of a root of `E₈` is `E₇`.
* `LeanBridge.IntegralLattice.exists_isPrimitiveEmbedding_typeE₆RootLattice`: the orthogonal
  complement of two roots of `E₈` with product `-1` is `E₆`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plates V, VI and VII.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 4, §8.
-/

open Function TauCeti DynkinType IntegralLattice

variable {V W X : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup X] [Module ℚ X] {L : IntegralLattice V} {M : IntegralLattice W}
  {N : IntegralLattice X}

namespace TauCeti.IntegralLattice

/-- **Primitive sublattices with the same rational span are isometric**: two lattices with primitive
embeddings in the same lattice that have the same rational image are isometric. -/
lemma IsPrimitiveEmbedding.nonempty_isometry_of_range_eq {f : V →ₗ[ℚ] X} {g : W →ₗ[ℚ] X}
    (hf : IsPrimitiveEmbedding L N f) (hg : IsPrimitiveEmbedding M N g)
    (h : LinearMap.range f = LinearMap.range g) : Nonempty (Isometry L M) := by
  let e : V ≃ₗ[ℚ] W :=
    .ofInjective f hf.injective ≪≫ₗ .ofEq _ _ h ≪≫ₗ (LinearEquiv.ofInjective g hg.injective).symm
  have he (x : V) : g (e x) = f x :=
    congrArg Subtype.val <| (LinearEquiv.ofInjective g hg.injective).apply_symm_apply _
  refine ⟨⟨⟨e, fun x y ↦ ?_⟩, Submodule.ext fun y ↦ ?_⟩⟩
  · simpa [he, hf.map_form] using (hg.map_form (e x) (e y)).symm
  · rw [Submodule.mem_map_equiv, ← hf.apply_mem_carrier_iff, ← he, ← hg.apply_mem_carrier_iff]
    simp

/-- **The isometries that fix a root `a` act transitively on the roots `b` with `B(a, b) = -1`**, in
a positive definite lattice whose vectors of norm `2` are called roots. If `B(b, c) ≥ 1`, then
`b = c`, or `b - c` is a root orthogonal to `a` whose reflection takes `b` to `c`. Otherwise the
negative of the reflection in `a` fixes `a` and takes `b` to the root `-(a + b)`, and
`B(-(a + b), c) = 1 - B(b, c) ≥ 1`. -/
lemma IsPosDef.exists_carrierEquiv_eq_self_and_carrierEquiv_eq (hL : L.IsPosDef) {a b c : L}
    (ha : L.integralNorm a = 2) (hb : L.integralNorm b = 2) (hc : L.integralNorm c = 2)
    (hab : L.integralForm a b = -1) (hac : L.integralForm a c = -1) :
    ∃ g : Isometry L L, g.carrierEquiv a = a ∧ g.carrierEquiv b = c := by
  have key {b : L} (hb : L.integralNorm b = 2) (hab : L.integralForm a b = -1)
      (hbc : 1 ≤ L.integralForm b c) :
      ∃ g : Isometry L L, g.carrierEquiv a = a ∧ g.carrierEquiv b = c := by
    rcases eq_or_ne b c with rfl | hne
    · exact ⟨.refl L, by simp, by simp⟩
    · have h0 : 0 < L.integralNorm (b - c) := hL.posDef_integralNorm _ (sub_ne_zero.mpr hne)
      rw [integralNorm_sub] at h0
      have h1 : L.integralForm b c = 1 := by
        omega
      refine ⟨rootReflection (b - c) (by rw [integralNorm_sub, hb, hc, h1]; rfl), ?_, ?_⟩
      · simp [L.isSymm_integralForm.eq _ a, hab, hac]
      · simp [L.isSymm_integralForm.eq _ b, ← integralNorm_apply, hb, h1]
  rcases le_or_gt 1 (L.integralForm b c) with h | h
  · exact key hb hab h
  · have hb' : L.integralNorm (-(a + b)) = 2 := by
      rw [integralNorm_neg, integralNorm_add, ha, hb, hab]
      rfl
    have hab' : L.integralForm a (-(a + b)) = -1 := by
      simp [← integralNorm_apply, ha, hab]
    have hbc' : 1 ≤ L.integralForm (-(a + b)) c := by
      simp
      omega
    rcases key hb' hab' hbc' with ⟨g, hga, hgb⟩
    refine ⟨((rootReflection a ha).trans (.neg L)).trans g, ?_, ?_⟩
    · simp [← integralNorm_apply, ha, two_smul, hga]
    · simp [hab, ← hgb, add_comm]

end TauCeti.IntegralLattice

namespace LeanBridge.IntegralLattice

/-- **A principal submatrix of a Gram matrix gives a primitive sublattice**: if `G` is the submatrix
of `H` along an injective map of indices, extension by zero is a primitive embedding of the lattice
with Gram matrix `G` in the lattice with Gram matrix `H`. -/
lemma isPrimitiveEmbedding_extendByZero {ι κ : Type*} [Fintype ι] [Fintype κ] {G : Matrix ι ι ℤ}
    {H : Matrix κ κ ℤ} (hG : G.IsSymm) (hH : H.IsSymm) {e : ι → κ} (he : Injective e)
    (h : H.submatrix e e = G) : IsPrimitiveEmbedding (ofGramMatrix (Pi.basisFun ℚ ι) G hG)
      (ofGramMatrix (Pi.basisFun ℚ κ) H hH) (ExtendByZero.linearMap ℚ ℚ e) := by
  refine (isPrimitiveEmbedding_iff_forall_apply_mem_carrier_iff _
    (extend_injective he (0 : κ → ℚ)) fun x y ↦ ?_).mpr fun x ↦ ?_
  · simp only [form_ofGramMatrix_basisFun_apply, ExtendByZero.linearMap_apply]
    refine (Fintype.sum_of_injective e he _ _ (fun k hk ↦ ?_) fun i ↦ ?_).symm
    · simp [extend_apply' _ _ _ hk]
    · rw [he.extend_apply]
      congr 1
      refine Fintype.sum_of_injective e he _ _ (fun k hk ↦ ?_) fun j ↦ ?_
      · simp [extend_apply' _ _ _ hk]
      · simp [he.extend_apply, ← h]
  · simp only [mem_ofGramMatrix_basisFun_carrier_iff, ExtendByZero.linearMap_apply]
    refine ⟨fun hx i ↦ he.extend_apply x 0 i ▸ hx (e i), fun hx k ↦ ?_⟩
    by_cases hk : ∃ i, e i = k
    · rcases hk with ⟨i, rfl⟩
      exact (he.extend_apply x 0 i).symm ▸ hx i
    · exact ⟨0, by simp [extend_apply' _ _ _ hk]⟩

/-- The product of a root of `E₈` with a vector `y`, in simple-root coordinates: the coefficient of
`y j` is the product of the root with the simple root `αⱼ`. -/
lemma form_typeE₈RootVector (i : Fin 240) (y : Fin 8 → ℚ) :
    typeE₈RootLattice.form (typeE₈RootVector i) y = ∑ j, (e8Root i j : ℚ) * y j := by
  rw [funext (typeE₈RootVector_apply i), typeE₈RootLattice_def]
  simpa [e8Root_apply, Matrix.vecMul, dotProduct, Finset.sum_mul] using Finset.sum_comm

/-- The highest root `θ` of `E₈`, of index `119` in Tau Ceti's list by
`TauCeti.DynkinType.highestRoot_e8SimplyConnectedBase`, has `B(θ, y) = y₈` in simple-root
coordinates. -/
lemma form_typeE₈RootVector_119 (y : Fin 8 → ℚ) :
    typeE₈RootLattice.form (typeE₈RootVector 119) y = y 7 := by
  simp [form_typeE₈RootVector, Fin.sum_univ_eight]

/-- The root `-α₈` of `E₈`, of index `127` in Tau Ceti's list, has `B(-α₈, y) = y₇ - 2 y₈` in
simple-root coordinates. -/
lemma form_typeE₈RootVector_127 (y : Fin 8 → ℚ) :
    typeE₈RootLattice.form (typeE₈RootVector 127) y = y 6 - 2 * y 7 := by
  rw [form_typeE₈RootVector, (by decide : e8Root 127 = ![0, 0, 0, 0, 0, 0, 1, -2])]
  simp [Fin.sum_univ_eight, sub_eq_add_neg]

/-- The isometries of `E₈` act transitively on its vectors of norm `2`. -/
lemma exists_carrierEquiv_typeE₈RootLattice_eq {a b : typeE₈RootLattice}
    (ha : typeE₈RootLattice.integralNorm a = 2) (hb : typeE₈RootLattice.integralNorm b = 2) :
    ∃ g : Isometry typeE₈RootLattice typeE₈RootLattice, g.carrierEquiv a = b := by
  rcases (norm_typeE₈RootLattice_eq_two_iff a).mp (by simp [← integralNorm_cast, ha]) with ⟨i, rfl⟩
  rcases (norm_typeE₈RootLattice_eq_two_iff b).mp (by simp [← integralNorm_cast, hb]) with ⟨j, rfl⟩
  exact exists_carrierEquiv_typeE₈RootVector_eq i j

/-- **The isometries of `E₈` act transitively on the pairs of roots `(a, b)` with `B(a, b) = -1`**,
the bases of its root sublattices `A₂`. -/
lemma exists_carrierEquiv_typeE₈RootLattice_eq_and_eq {a b c d : typeE₈RootLattice}
    (ha : typeE₈RootLattice.integralNorm a = 2) (hb : typeE₈RootLattice.integralNorm b = 2)
    (hc : typeE₈RootLattice.integralNorm c = 2) (hd : typeE₈RootLattice.integralNorm d = 2)
    (hab : typeE₈RootLattice.integralForm a b = -1)
    (hcd : typeE₈RootLattice.integralForm c d = -1) :
    ∃ g : Isometry typeE₈RootLattice typeE₈RootLattice, g.carrierEquiv a = c ∧
      g.carrierEquiv b = d := by
  rcases exists_carrierEquiv_typeE₈RootLattice_eq ha hc with ⟨g, rfl⟩
  rcases isPosDef_typeE₈RootLattice.exists_carrierEquiv_eq_self_and_carrierEquiv_eq hc
    (by simpa using hb : typeE₈RootLattice.integralNorm (g.carrierEquiv b) = 2) hd
    (by rw [g.carrierEquiv_map_integralForm, hab]) hcd with ⟨g', hc', hd'⟩
  exact ⟨g.trans g', by simpa using hc', by simpa using hd'⟩

/-- **The orthogonal complement of a root in `E₈` is `E₇`**: for a vector `a` of norm `2` of `E₈`,
the lattice `E₇` has a primitive embedding in `E₈` whose rational image consists of the vectors
orthogonal to `a`. -/
lemma exists_isPrimitiveEmbedding_typeE₇RootLattice {a : typeE₈RootLattice}
    (ha : typeE₈RootLattice.integralNorm a = 2) : ∃ f : (Fin 7 → ℚ) →ₗ[ℚ] Fin 8 → ℚ,
      IsPrimitiveEmbedding typeE₇RootLattice typeE₈RootLattice f ∧
        ∀ y, y ∈ LinearMap.range f ↔ typeE₈RootLattice.form a y = 0 := by
  rcases exists_carrierEquiv_typeE₈RootLattice_eq (integralNorm_typeE₈RootVector 119) ha with
    ⟨g, rfl⟩
  refine ⟨_, g.isPrimitiveEmbedding.comp <| isPrimitiveEmbedding_extendByZero _ _
    (Fin.castLE_injective <| by omega) (by simp), fun y ↦ ?_⟩
  rcases EquivLike.surjective g y with ⟨z, rfl⟩
  rw [LinearMap.range_comp, Submodule.mem_map_equiv, g.coe_carrierEquiv_apply, g.map_app,
    ← g.coe_toLinearEquiv, LinearEquiv.symm_apply_apply, ExtendByZero.mem_range_linearMap_iff,
    Fin.range_castLE, form_typeE₈RootVector_119]
  grind

/-- **The orthogonal complement of a root sublattice `A₂` in `E₈` is `E₆`**: for vectors `a` and `b`
of norm `2` of `E₈` with `B(a, b) = -1`, the lattice `E₆` has a primitive embedding in `E₈` whose
rational image consists of the vectors orthogonal to `a` and `b`. -/
lemma exists_isPrimitiveEmbedding_typeE₆RootLattice {a b : typeE₈RootLattice}
    (ha : typeE₈RootLattice.integralNorm a = 2) (hb : typeE₈RootLattice.integralNorm b = 2)
    (hab : typeE₈RootLattice.integralForm a b = -1) : ∃ f : (Fin 6 → ℚ) →ₗ[ℚ] Fin 8 → ℚ,
      IsPrimitiveEmbedding typeE₆RootLattice typeE₈RootLattice f ∧ ∀ y, y ∈ LinearMap.range f ↔
        typeE₈RootLattice.form a y = 0 ∧ typeE₈RootLattice.form b y = 0 := by
  have h : typeE₈RootLattice.integralForm (typeE₈RootVector 119) (typeE₈RootVector 127) = -1 := by
    rw [← Int.cast_inj (α := ℚ), integralForm_cast, form_typeE₈RootVector_119,
      typeE₈RootVector_apply, (by decide : e8Coroot 127 7 = -1)]
  rcases exists_carrierEquiv_typeE₈RootLattice_eq_and_eq (integralNorm_typeE₈RootVector 119)
    (integralNorm_typeE₈RootVector 127) ha hb h hab with ⟨g, rfl, rfl⟩
  refine ⟨_, g.isPrimitiveEmbedding.comp <| isPrimitiveEmbedding_extendByZero _ _
    (Fin.castLE_injective <| by omega) (by simp), fun y ↦ ?_⟩
  rcases EquivLike.surjective g y with ⟨z, rfl⟩
  rw [LinearMap.range_comp, Submodule.mem_map_equiv, g.coe_carrierEquiv_apply, g.map_app,
    g.coe_carrierEquiv_apply, g.map_app, ← g.coe_toLinearEquiv, LinearEquiv.symm_apply_apply,
    ExtendByZero.mem_range_linearMap_iff, Fin.range_castLE, form_typeE₈RootVector_119,
    form_typeE₈RootVector_127]
  grind

end LeanBridge.IntegralLattice
