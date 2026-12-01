import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.GaloisRep.ModEllCMTorsion
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.GaloisRep.ModEllDeterminant
import LeanBridge.ForMathlib.LinearAlgebra.Matrix.GL2.BorelPlusMinus
import LeanBridge.ForMathlib.LinearAlgebra.Matrix.GL2.CartanEtale
import LeanBridge.ForMathlib.LinearAlgebra.Matrix.GL2.SplitCartanConjugacy
import LeanBridge.ForMathlib.RingTheory.Etale.SplitInertRamified
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.NumberTheory.GaussSum

/-!
# The image of a maximal mod-`ℓ` Galois representation over `ℚ`

Let `W` be an elliptic curve over `ℚ`, `O` its geometric endomorphism ring and `ℓ` a prime, and
suppose that the mod-`ℓ` representation `ρ̄` of `Gal(ℚ̄/ℚ)` is maximal: its image contains
`SL₂(𝔽_ℓ) ∩ Aut_O(E[ℓ])` (LMFDB `ec.maximal_galois_rep`). This file determines the image, as the
knowl states it, in every basis of `E[ℓ]`:

* without complex multiplication (`O = ℤ`) the image contains `SL₂(𝔽_ℓ)` and its determinant, the
  cyclotomic character, is surjective, so the image is `GL₂(𝔽_ℓ)`;
* with complex multiplication, by an order `O` of an imaginary quadratic field `K`, the subgroup
  `G_K` of the automorphisms fixing `K` acts through `Aut_O(E[ℓ]) = (O/ℓO)ˣ`, the Cartan subgroup
  of `O/ℓO`, and reaches all of it: maximality gives the elements of determinant `1`, and the
  determinant of `G_K` covers the determinants of `(O/ℓO)ˣ`. The other automorphisms act
  semilinearly through the conjugation of `O`. So, according to the decomposition of `ℓ` in `O`:
  - if `ℓ` splits or is inert, `O/ℓO` is `𝔽_ℓ × 𝔽_ℓ` or `𝔽_{ℓ²}`, the conjugation is not trivial on
    it, and the image is the normaliser of a split or a non-split Cartan subgroup (in the LMFDB's
    convention for `ℓ = 2`, a subgroup containing the Cartan subgroup with index `2`);
  - if `ℓ` ramifies, `O/ℓO` is the ring of dual numbers `𝔽_ℓ[ε]` and the image is conjugate to the
    group of matrices `(a b; 0 ±a)`, a Borel subgroup only for `ℓ ≤ 3`, against the knowl's "a Borel
    subgroup".

For an odd unramified `ℓ` the determinant of `G_K`, the cyclotomic character, must be onto `𝔽_ℓˣ`,
that is `K ⊄ ℚ(ζ_ℓ)`. If it were not onto, then `σ ∈ G_K` exactly when `det ρ̄(σ)` is a square, and
for `w ∈ O` of discriminant `D = t(w)² - 4 deg w` with `ℓ ∤ D` (such a `w` exists as `O/ℓO` is
reduced), `δ = c(w) - c(ŵ)` would satisfy `σ(δ) = (det ρ̄(σ) / ℓ) δ`, as does the quadratic Gauss
sum `g`, with `g² = ±ℓ`. So `δ g` would be rational and `±D ℓ` a square, forcing `ℓ ∣ D`. For a
ramified `ℓ` the determinants of `(O/ℓO)ˣ` are the squares `a²`, those of the squares of
automorphisms, which lie in `G_K` (an index-`2` subgroup).

## Main results

* `WeierstrassCurve.modGaloisImageGL_eq_top_of_not_hasGeometricCM` (LMFDB `ec.maximal_galois_rep`):
  without complex multiplication, the image is `GL₂(𝔽_ℓ)`.
* `WeierstrassCurve.isSplitIn_or_isInertIn_or_isRamifiedIn_geometricEnd` (LMFDB
  `ec.maximal_galois_rep`): with complex multiplication, `ℓ` splits, is inert or ramifies in `O`.
* `WeierstrassCurve.isSplitCartanNormalizer_modGaloisImageGL` and
  `WeierstrassCurve.isNonsplitCartanNormalizer_modGaloisImageGL` (LMFDB `ec.maximal_galois_rep`):
  for `ℓ` split, respectively inert, in `O`, the image is the normaliser of a split, respectively
  non-split, Cartan subgroup.
* `WeierstrassCurve.exists_modGaloisImageGL_eq_map_conj_upperTriangularPlusMinus` and
  `WeierstrassCurve.isBorelSubgroup_modGaloisImageGL_iff` (LMFDB `ec.maximal_galois_rep`): for `ℓ`
  ramified in `O`, the image is conjugate to the group of matrices `(a b; 0 ±a)`, and it is a Borel
  subgroup exactly when `ℓ ≤ 3`.
* `WeierstrassCurve.torsionGeometricEndCentralizer_le_range`: a maximal image contains
  `Aut_O(E[ℓ])` as soon as the determinants of `Aut_O(E[ℓ])` are those of elements of `G_K`.
* `WeierstrassCurve.exists_mem_geometricEndFixingSubgroup_det_eq_of_discr`: for `ℓ` odd and
  `w ∈ O` of discriminant prime to `ℓ`, the determinant of `G_K` is onto `𝔽_ℓˣ` (`K ⊄ ℚ(ζ_ℓ)`).
* `WeierstrassCurve.modGaloisRepresentation_notMem_torsionGeometricEndCentralizer` and
  `WeierstrassCurve.relIndex_torsionGeometricEndCentralizer_range`: for `ℓ` unramified, the
  automorphisms outside `G_K` are not `O`-linear on `E[ℓ]`, and `Aut_O(E[ℓ])` has index `2` in the
  image.

## References

* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Invent.
  Math. 15 (1972), §4.5.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, II.2.
* Á. Lozano-Robledo, *Galois representations attached to elliptic curves with complex
  multiplication*, Algebra Number Theory 16 (2022), Theorems 1.2 and 1.4.
-/

open Module Matrix TauCeti Isogeny WeierstrassCurve Affine GeneralLinearGroup Polynomial

open scoped IsMulCommutative TensorProduct

namespace WeierstrassCurve

private lemma le_of_ker_inf_le {G M : Type*} [Group G] [Group M] {φ : G →* M} {C H : Subgroup G}
    (h₁ : φ.ker ⊓ C ≤ H) (h₂ : ∀ c ∈ C, ∃ h ∈ H ⊓ C, φ h = φ c) : C ≤ H := by
  intro c hc
  rcases h₂ c hc with ⟨h, hh, hφ⟩
  have hch : c * h⁻¹ ∈ φ.ker ⊓ C :=
    ⟨MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hφ, mul_inv_cancel]),
      C.mul_mem hc (C.inv_mem (Subgroup.mem_inf.mp hh).2)⟩
  simpa using H.mul_mem (h₁ hch) (Subgroup.mem_inf.mp hh).1

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {ℓ : ℕ}
  {σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ} (f : W.GeometricEnd) (u : (ZMod ℓ)ˣ)

open Algebra in
lemma one_tmul_dual : (1 ⊗ₜ f.dual : ZMod ℓ ⊗[ℤ] W.GeometricEnd) =
    ((QuadraticMap.polar (fun h : W.GeometricEnd ↦ (h.degree : ℤ)) f 1 : ℤ) :
      ZMod ℓ ⊗[ℤ] W.GeometricEnd) - 1 ⊗ₜ f := by
  rw [Hom.dual_eq_polar_smul_one_sub, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
    ← TensorProduct.one_def, zsmul_eq_mul, mul_one]

open Algebra in
lemma one_tmul_mul_self : (1 ⊗ₜ f * 1 ⊗ₜ f : ZMod ℓ ⊗[ℤ] W.GeometricEnd) =
    ((QuadraticMap.polar (fun h : W.GeometricEnd ↦ (h.degree : ℤ)) f 1 : ℤ) :
      ZMod ℓ ⊗[ℤ] W.GeometricEnd) * 1 ⊗ₜ f - (f.degree : ZMod ℓ ⊗[ℤ] W.GeometricEnd) := by
  rw [TensorProduct.tmul_mul_tmul, mul_one, Hom.mul_self_eq_polar_smul_sub_degree,
    TensorProduct.tmul_sub, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    ← TensorProduct.one_def, zsmul_eq_mul, zsmul_eq_mul, mul_one, Int.cast_natCast]

lemma exists_notMem_geometricEndFixingSubgroup_of_hasGeometricCM (hW : W.HasGeometricCM) :
    ∃ σ, σ ∉ W.geometricEndFixingSubgroup := by
  rcases hW with ⟨w, hw⟩
  refine exists_notMem_geometricEndFixingSubgroup w fun ⟨q, hq⟩ ↦ hw ?_
  exact mem_range_intCast_of_invariantDifferentialScalar_eq_ratCast w <|
    hq.symm.trans (eq_ratCast _ q)

variable (σ) in
lemma mul_self_mem_geometricEndFixingSubgroup : σ * σ ∈ W.geometricEndFixingSubgroup := by
  by_cases hσ : σ ∈ W.geometricEndFixingSubgroup
  · exact mul_mem hσ hσ
  · exact mul_mem_geometricEndFixingSubgroup hσ hσ

variable [DecidableEq (SeparableClosure ℚ)] in
/-- **A maximal image contains `Aut_O(E[ℓ])` when `G_K` reaches its determinants**: if every
automorphism of `E[ℓ]` commuting with `O` has the determinant of some `ρ̄(σ)` with `σ ∈ G_K`, then
it is `ρ̄(σ)` times an automorphism of determinant `1` commuting with `O`, which lies in the image
by maximality. -/
lemma torsionGeometricEndCentralizer_le_range (hmax : W.IsMaximalModGaloisRepresentation ℓ)
    (h : ∀ c ∈ W.torsionGeometricEndCentralizer ℓ, ∃ σ ∈ W.geometricEndFixingSubgroup,
      Units.map LinearMap.det (W.modGaloisRepresentation ℓ σ) = Units.map LinearMap.det c) :
    W.torsionGeometricEndCentralizer ℓ ≤ (W.modGaloisRepresentation ℓ).range :=
  le_of_ker_inf_le hmax fun c hc ↦ by
    rcases h c hc with ⟨σ, hσ, hd⟩
    exact ⟨_, ⟨⟨σ, rfl⟩, modGaloisRepresentation_mem_torsionGeometricEndCentralizer hσ⟩, hd⟩

variable [Fact ℓ.Prime]

lemma mem_bot_of_two_mul_eq_intCast (h2 : ℓ ≠ 2) {x : ZMod ℓ ⊗[ℤ] W.GeometricEnd} {t : ℤ}
    (h : 2 * x = t) : x ∈ (⊥ : Subalgebra (ZMod ℓ) (ZMod ℓ ⊗[ℤ] W.GeometricEnd)) :=
  mem_bot_of_two_smul_eq_algebraMap (two_ne_zero_of_ne_two ℓ h2) (t := t) <| by
    rw [two_smul, ← two_mul, h, map_intCast]

lemma exists_discr_ne_zero (hW : W.HasGeometricCM)
    (hℓ : ℓ.IsSplitIn W.GeometricEnd ∨ ℓ.IsInertIn W.GeometricEnd) (h2 : ℓ ≠ 2) :
    ∃ w : W.GeometricEnd, ((QuadraticMap.polar (fun h : W.GeometricEnd ↦ (h.degree : ℤ)) w 1 ^ 2 -
      4 * w.degree : ℤ) : ZMod ℓ) ≠ 0 := by
  rcases exists_notMem_bot_geometricEnd ℓ hW with ⟨x, hx⟩
  rcases exists_one_tmul_eq x with ⟨w, rfl⟩
  refine ⟨w, fun hD ↦ hx (mem_bot_of_two_mul_eq_intCast h2
    (t := QuadraticMap.polar (fun h : W.GeometricEnd ↦ (h.degree : ℤ)) w 1) ?_)⟩
  have hD' : ((QuadraticMap.polar (fun h : W.GeometricEnd ↦ (h.degree : ℤ)) w 1 ^ 2 -
      4 * w.degree : ℤ) : ZMod ℓ ⊗[ℤ] W.GeometricEnd) = 0 := by
    rw [← map_intCast (algebraMap (ZMod ℓ) (ZMod ℓ ⊗[ℤ] W.GeometricEnd)), hD, map_zero]
  push_cast at hD'
  have hsq : (2 * 1 ⊗ₜ w - ((QuadraticMap.polar (fun h : W.GeometricEnd ↦ (h.degree : ℤ)) w 1 :
      ℤ) : ZMod ℓ ⊗[ℤ] W.GeometricEnd)) ^ 2 = 0 := by
    linear_combination 4 * one_tmul_mul_self w + hD'
  linear_combination (Nat.isReduced_of_isSplitIn_or_isInertIn hℓ).eq_zero _ ⟨2, hsq⟩

lemma exists_basis_of_isRamifiedIn (hW : W.HasGeometricCM) (hℓ : ℓ.IsRamifiedIn W.GeometricEnd) :
    ∃ bA : Basis (Fin 2) (ZMod ℓ) (ZMod ℓ ⊗[ℤ] W.GeometricEnd), bA 0 * bA 0 = 0 ∧ bA 1 = 1 := by
  have hA : finrank (ZMod ℓ) (ZMod ℓ ⊗[ℤ] W.GeometricEnd) = 2 :=
    finrank_zmod_tensorProduct_geometricEnd ℓ hW
  have hε : ∃ ε : ZMod ℓ ⊗[ℤ] W.GeometricEnd, IsNilpotent ε ∧ ε ≠ 0 := by
    by_contra! h
    exact hℓ ⟨h⟩
  rcases hε with ⟨ε, hεn, hε₀⟩
  have hεε : ε * ε = 0 := by
    have h : aeval (Algebra.lmul (ZMod ℓ) _ ε) (Algebra.lmul (ZMod ℓ) _ ε).charpoly = 0 :=
      (Algebra.lmul (ZMod ℓ) _ ε).aeval_self_charpoly
    rw [(hεn.map (Algebra.lmul (ZMod ℓ) _)).charpoly_eq_X_pow_finrank, hA, map_pow, aeval_X,
      ← map_pow] at h
    simpa [sq] using LinearMap.congr_fun h 1
  have hli : LinearIndependent (ZMod ℓ) ![ε, 1] := by
    refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_
    have ht : t • ε = 0 := by
      have h : (s • ε + t • 1) * ε = 0 * ε := congrArg (· * ε) hst
      simpa [add_mul, smul_mul_assoc, hεε] using h
    have ht₀ : t = 0 := by
      by_contra ht₀
      exact hε₀ ((smul_eq_zero.mp ht).resolve_left ht₀)
    subst ht₀
    refine ⟨?_, rfl⟩
    by_contra hs₀
    exact hε₀ ((smul_eq_zero.mp (by simpa using hst)).resolve_left hs₀)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hA]), ?_, ?_⟩
  · simpa using hεε
  · simp

/-- **With complex multiplication, every prime splits, is inert or ramifies in the geometric
endomorphism ring** (LMFDB `ec.maximal_galois_rep`): the geometric endomorphism ring is free of
rank `2` over `ℤ`. -/
lemma isSplitIn_or_isInertIn_or_isRamifiedIn_geometricEnd (hW : W.HasGeometricCM) :
    ℓ.IsSplitIn W.GeometricEnd ∨ ℓ.IsInertIn W.GeometricEnd ∨ ℓ.IsRamifiedIn W.GeometricEnd := by
  rcases hW with ⟨w, hw⟩
  exact Nat.isSplitIn_or_isInertIn_or_isRamifiedIn (finrank_hom_eq_two hw)

variable (W ℓ) [DecidableEq (SeparableClosure ℚ)] (b : Basis (Fin 2) (ZMod ℓ)
  (AddSubgroup.torsionBy (W⁄(SeparableClosure ℚ)).toAffine.Point (ℓ : ℤ)))

lemma exists_det_modGaloisRepresentation_eq : ∃ σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ,
    Units.map LinearMap.det (W.modGaloisRepresentation ℓ σ) = u := by
  have h : ((W.modGaloisImage (K := SeparableClosure ℚ) ℓ).map
      (Units.map LinearMap.det)).index = 1 :=
    W.modGaloisImageDetIndex_eq_one ℓ
  rw [Subgroup.index_eq_one] at h
  rcases (h ▸ Subgroup.mem_top u : u ∈ (W.modGaloisImage (K := SeparableClosure ℚ) ℓ).map
    (Units.map LinearMap.det)) with ⟨-, ⟨σ, rfl⟩, hσ⟩
  exact ⟨σ, hσ⟩

/-- **Without complex multiplication, the image of a maximal mod-`ℓ` representation over `ℚ` is
`GL₂(𝔽_ℓ)`** (LMFDB `ec.maximal_galois_rep`): it contains `SL₂(𝔽_ℓ)`, and its determinant, the
cyclotomic character, is surjective. -/
lemma modGaloisImageGL_eq_top_of_not_hasGeometricCM (hW : ¬W.HasGeometricCM)
    (hmax : W.IsMaximalModGaloisRepresentation ℓ) : W.modGaloisImageGL ℓ b = ⊤ := by
  have hrange : (W.modGaloisRepresentation (K := SeparableClosure ℚ) ℓ).range = ⊤ := by
    refine eq_top_iff.mpr (le_of_ker_inf_le (φ := Units.map LinearMap.det) ?_ fun c _ ↦ ?_)
    · rw [inf_top_eq]
      exact (W.isMaximalModGaloisRepresentation_iff_of_not_hasGeometricCM ℓ hW).mp hmax
    · rcases W.exists_det_modGaloisRepresentation_eq ℓ (Units.map LinearMap.det c) with ⟨σ, hσ⟩
      exact ⟨_, ⟨⟨σ, rfl⟩, Subgroup.mem_top _⟩, hσ⟩
  rw [modGaloisImageGL, modGaloisRepresentationGL, MonoidHom.range_comp, hrange,
    Subgroup.map_top_of_surjective _ (toLin' b).symm.surjective]

variable {W ℓ} {e : ZMod ℓ ⊗[ℤ] W.GeometricEnd ≃ₗ[ZMod ℓ]
  AddSubgroup.torsionBy (W⁄(SeparableClosure ℚ)).toAffine.Point (ℓ : ℤ)}

/-- **For an unramified `ℓ`, the automorphisms outside `G_K` are not `O`-linear on `E[ℓ]`**
(LMFDB `ec.maximal_galois_rep`): otherwise every `f` and its dual `t - f` would act alike, so that
`2 x` would be a scalar for every `x ∈ O/ℓO`. For `ℓ` odd this makes `O/ℓO = 𝔽_ℓ`; for `ℓ = 2` it
makes `x + n` nilpotent for some integer `n`, which cannot happen in the reduced ring `O/2O` unless
`x` is a scalar. -/
lemma modGaloisRepresentation_notMem_torsionGeometricEndCentralizer (hW : W.HasGeometricCM)
    (hℓ : ℓ.IsSplitIn W.GeometricEnd ∨ ℓ.IsInertIn W.GeometricEnd)
    (hσ : σ ∉ W.geometricEndFixingSubgroup) :
    W.modGaloisRepresentation ℓ σ ∉ W.torsionGeometricEndCentralizer ℓ := by
  intro hmem
  rcases exists_notMem_bot_geometricEnd ℓ hW with ⟨x, hx⟩
  rcases exists_one_tmul_eq x with ⟨w, rfl⟩
  have hconj : (1 ⊗ₜ w.dual : ZMod ℓ ⊗[ℤ] W.GeometricEnd) = 1 ⊗ₜ w := by
    refine geometricEndTorsionAlgHom_injective W ℓ ?_
    rw [geometricEndTorsionAlgHom_one_tmul, geometricEndTorsionAlgHom_one_tmul]
    refine (Units.mul_left_inj (W.modGaloisRepresentation ℓ σ)).mp ?_
    rw [← modGaloisRepresentation_mul_torsionRepresentation_of_notMem w hσ]
    exact (Submonoid.mem_centralizer_iff.mp hmem.1 _ ⟨w, rfl⟩).symm
  rw [one_tmul_dual] at hconj
  refine hx ?_
  by_cases h2 : ℓ = 2
  · subst h2
    have h2' : (2 : ZMod 2 ⊗[ℤ] W.GeometricEnd) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) (ZMod 2 ⊗[ℤ] W.GeometricEnd)) 2]
      exact (map_eq_zero_iff _ (algebraMap (ZMod 2) _).injective).mpr rfl
    have ht : ((QuadraticMap.polar (fun h : W.GeometricEnd ↦ (h.degree : ℤ)) w 1 : ℤ) :
        ZMod 2 ⊗[ℤ] W.GeometricEnd) = 0 := by
      linear_combination hconj + (1 ⊗ₜ w : ZMod 2 ⊗[ℤ] W.GeometricEnd) * h2'
    have hn : (w.degree : ZMod 2 ⊗[ℤ] W.GeometricEnd) ^ 2 = w.degree := by
      rw [← map_natCast (algebraMap (ZMod 2) (ZMod 2 ⊗[ℤ] W.GeometricEnd)), ← map_pow,
        ZMod.pow_card]
    have hsq : (1 ⊗ₜ w + (w.degree : ZMod 2 ⊗[ℤ] W.GeometricEnd)) ^ 2 = 0 := by
      linear_combination one_tmul_mul_self w + (1 ⊗ₜ w : ZMod 2 ⊗[ℤ] W.GeometricEnd) * ht +
        ((w.degree : ZMod 2 ⊗[ℤ] W.GeometricEnd) * 1 ⊗ₜ w) * h2' + hn
    refine Algebra.mem_bot.mpr ⟨-(w.degree : ZMod 2), ?_⟩
    rw [map_neg, map_natCast]
    linear_combination -((Nat.isReduced_of_isSplitIn_or_isInertIn hℓ).eq_zero _ ⟨2, hsq⟩)
  · exact mem_bot_of_two_mul_eq_intCast h2 (by linear_combination -hconj)

/-- **For an unramified `ℓ`, `Aut_O(E[ℓ])` has index `2` in the image**: `G_K` has index `2` and
acts through `Aut_O(E[ℓ])`, while the other automorphisms do not. -/
lemma relIndex_torsionGeometricEndCentralizer_range (hW : W.HasGeometricCM)
    (hℓ : ℓ.IsSplitIn W.GeometricEnd ∨ ℓ.IsInertIn W.GeometricEnd) :
    (W.torsionGeometricEndCentralizer ℓ).relIndex (W.modGaloisRepresentation ℓ).range = 2 := by
  rcases exists_notMem_geometricEndFixingSubgroup_of_hasGeometricCM hW with ⟨τ, hτ⟩
  refine Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr ⟨_, ⟨τ, rfl⟩,
    modGaloisRepresentation_notMem_torsionGeometricEndCentralizer hW hℓ hτ, ?_⟩
  rintro _ ⟨σ, rfl⟩
  by_cases hσ : σ ∈ W.geometricEndFixingSubgroup
  · exact .inr (modGaloisRepresentation_mem_torsionGeometricEndCentralizer hσ)
  · refine .inl ?_
    rw [← map_mul]
    exact modGaloisRepresentation_mem_torsionGeometricEndCentralizer
      (mul_mem_geometricEndFixingSubgroup hσ hτ)

/-- **The cyclotomic character is onto on `G_K`, for `ℓ` odd and unramified** (`K ⊄ ℚ(ζ_ℓ)`): if
some `w ∈ O` has discriminant `t(w)² - 4 deg w` prime to `ℓ`, every unit of `𝔽_ℓ` is
`det ρ̄(σ)` for some `σ ∈ G_K`. Otherwise `σ ∈ G_K` exactly when `det ρ̄(σ)` is a square, so
`δ = c(w) - c(ŵ)` and the quadratic Gauss sum `g` are both multiplied by the Legendre symbol of
`det ρ̄(σ)`; `δ g` is then rational, and `±(t(w)² - 4 deg w) ℓ`, its square, is the square of an
integer, which forces `ℓ` to divide the discriminant. -/
lemma exists_mem_geometricEndFixingSubgroup_det_eq_of_discr (hℓ : ℓ ≠ 2) {w : W.GeometricEnd}
    (hw : ((QuadraticMap.polar (fun h : W.GeometricEnd ↦ (h.degree : ℤ)) w 1 ^ 2 -
      4 * w.degree : ℤ) : ZMod ℓ) ≠ 0) : ∃ σ ∈ W.geometricEndFixingSubgroup,
    Units.map LinearMap.det (W.modGaloisRepresentation ℓ σ) = u := by
  by_contra! hu
  let d : (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) →* (ZMod ℓ)ˣ :=
    (Units.map LinearMap.det).comp (W.modGaloisRepresentation ℓ)
  have hsurj (v : (ZMod ℓ)ˣ) : ∃ σ, d σ = v := W.exists_det_modGaloisRepresentation_eq ℓ v
  have hsqv (v : (ZMod ℓ)ˣ) (hv : IsSquare (v : ZMod ℓ)) : ∃ ρ, d (ρ * ρ) = v := by
    rcases hv with ⟨c, hc⟩
    have hc₀ : c ≠ 0 := by
      rintro rfl
      exact v.ne_zero (by rw [hc, mul_zero])
    rcases hsurj (Units.mk0 c hc₀) with ⟨ρ, hρ⟩
    exact ⟨ρ, by rw [map_mul, hρ]; exact Units.ext (by rw [Units.val_mul, Units.val_mk0, hc])⟩
  have hker (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) (hσ : d σ = 1) :
      σ ∈ W.geometricEndFixingSubgroup := by
    by_contra hσG
    rcases hsurj u with ⟨ρ, hρ⟩
    by_cases hρG : ρ ∈ W.geometricEndFixingSubgroup
    · exact hu ρ hρG hρ
    · exact hu (ρ * σ) (mul_mem_geometricEndFixingSubgroup hρG hσG)
        (by rw [map_mul, hρ, hσ, mul_one] : d (ρ * σ) = u)
  have hmem (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :
      σ ∈ W.geometricEndFixingSubgroup ↔ quadraticChar (ZMod ℓ) (d σ : ZMod ℓ) = 1 := by
    rw [quadraticChar_one_iff_isSquare (d σ).ne_zero]
    refine ⟨fun hσ ↦ ?_, fun h ↦ ?_⟩
    · by_contra hns
      by_cases hus : IsSquare (u : ZMod ℓ)
      · rcases hsqv u hus with ⟨ρ, hρ⟩
        exact hu _ (mul_self_mem_geometricEndFixingSubgroup ρ) hρ
      · have hqu : quadraticChar (ZMod ℓ) u = -1 := (quadraticChar_dichotomy u.ne_zero).resolve_left
          ((quadraticChar_one_iff_isSquare u.ne_zero).not.mpr hus)
        have hqd : quadraticChar (ZMod ℓ) (d σ : ZMod ℓ) = -1 :=
          (quadraticChar_dichotomy (d σ).ne_zero).resolve_left
            ((quadraticChar_one_iff_isSquare (d σ).ne_zero).not.mpr hns)
        have h' : IsSquare ((u * d σ : (ZMod ℓ)ˣ) : ZMod ℓ) := by
          rw [← quadraticChar_one_iff_isSquare (Units.ne_zero _), Units.val_mul, map_mul, hqu, hqd]
          rfl
        rcases hsqv _ h' with ⟨ρ, hρ⟩
        exact hu (ρ * ρ * σ⁻¹) (mul_mem (mul_self_mem_geometricEndFixingSubgroup ρ) (inv_mem hσ))
          (by rw [map_mul, map_inv, hρ, mul_inv_cancel_right] : d (ρ * ρ * σ⁻¹) = u)
    · rcases hsqv (d σ) h with ⟨ρ, hρ⟩
      have h₁ : d (σ * (ρ * ρ)⁻¹) = 1 := by
        rw [map_mul, map_inv, hρ, mul_inv_cancel]
      simpa only [inv_mul_cancel_right] using
        mul_mem (hker _ h₁) (mul_self_mem_geometricEndFixingSubgroup ρ)
  have hℓK : (ℓ : SeparableClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  rcases exists_isPrimitiveRoot_weilPairing (W⁄(SeparableClosure ℚ)) ℓ hℓK with ⟨S, T, hζ⟩
  have hcard : Nat.card (rootsOfUnity ℓ (SeparableClosure ℚ)) = ℓ := hζ.card_rootsOfUnity
  have hσζ (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :
      σ (((weilPairing (W⁄(SeparableClosure ℚ)) ℓ hℓK S T).toMul : (SeparableClosure ℚ)ˣ) :
        SeparableClosure ℚ) = (((weilPairing (W⁄(SeparableClosure ℚ)) ℓ hℓK S T).toMul :
          (SeparableClosure ℚ)ˣ) : SeparableClosure ℚ) ^ (d σ : ZMod ℓ).val := by
    rw [MonoidHom.comp_apply, Units.coe_map, W.det_modGaloisRepresentation hℓK hcard σ]
    exact modularCyclotomicCharacter.spec _ hcard σ.toRingEquiv
      (weilPairing (W⁄(SeparableClosure ℚ)) ℓ hℓK S T).toMul.2
  let ψ : AddChar (ZMod ℓ) (SeparableClosure ℚ) := AddChar.zmodChar ℓ hζ.pow_eq_one
  let χ : MulChar (ZMod ℓ) (SeparableClosure ℚ) :=
    (quadraticChar (ZMod ℓ)).ringHomComp (Int.castRingHom (SeparableClosure ℚ))
  have hχ : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod ℓ)).comp _
  have hringChar : ringChar (ZMod ℓ) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  have hg2 : gaussSum χ ψ ^ 2 = χ (-1) * ℓ := by
    rw [gaussSum_sq ((MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr
      (quadraticChar_ne_one hringChar)) hχ (AddChar.zmodChar_primitive_of_primitive_root ℓ hζ),
      ZMod.card]
  have hσg (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :
      σ (gaussSum χ ψ) = χ (d σ : ZMod ℓ) * gaussSum χ ψ := by
    have h₁ (a : ZMod ℓ) : σ (χ a * ψ a) = χ a * ψ.mulShift (d σ : ZMod ℓ) a := by
      rw [map_mul, MulChar.ringHomComp_apply, eq_intCast, map_intCast, AddChar.zmodChar_apply,
        map_pow, hσζ, ← pow_mul, ← AddChar.zmodChar_apply' hζ.pow_eq_one, AddChar.mulShift_apply,
        Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [gaussSum, map_sum, Finset.sum_congr rfl fun a _ ↦ h₁ a, ← gaussSum, gaussSum_mulShift_eq,
      hχ.inv]
    rfl
  set t : ℤ := QuadraticMap.polar (fun h : W.GeometricEnd ↦ (h.degree : ℤ)) w 1
  have h₁ : invariantDifferentialScalar w * invariantDifferentialScalar w =
      t * invariantDifferentialScalar w - w.degree :=
    map_mul_self_eq_polar_mul_sub_degree w (invariantDifferentialScalarHom _)
  have h₂ : invariantDifferentialScalar w.dual = t - invariantDifferentialScalar w := by
    rw [← invariantDifferentialScalarHom_apply, Hom.dual_eq_polar_smul_one_sub, map_sub, map_zsmul,
      map_one, zsmul_eq_mul, mul_one, invariantDifferentialScalarHom_apply]
  have hσδ (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :
      σ (invariantDifferentialScalar w - invariantDifferentialScalar w.dual) = χ (d σ : ZMod ℓ) *
        (invariantDifferentialScalar w - invariantDifferentialScalar w.dual) := by
    rw [MulChar.ringHomComp_apply, eq_intCast, map_sub]
    by_cases hσ : σ ∈ W.geometricEndFixingSubgroup
    · rw [hσ w, hσ w.dual, (hmem σ).mp hσ, Int.cast_one, one_mul]
    · rw [map_invariantDifferentialScalar_eq_dual_of_notMem _ hσ,
        map_invariantDifferentialScalar_eq_dual_of_notMem _ hσ, Hom.dual_dual,
        (quadraticChar_dichotomy (d σ).ne_zero).resolve_left ((hmem σ).not.mp hσ), Int.cast_neg,
        Int.cast_one]
      ring1
  have hχσ (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :
      χ (d σ : ZMod ℓ) * χ (d σ : ZMod ℓ) = 1 := by
    rw [MulChar.ringHomComp_apply, eq_intCast, ← Int.cast_mul, ← sq,
      quadraticChar_sq_one (d σ).ne_zero, Int.cast_one]
  have hfix (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :
      σ ((invariantDifferentialScalar w - invariantDifferentialScalar w.dual) * gaussSum χ ψ) =
        (invariantDifferentialScalar w - invariantDifferentialScalar w.dual) * gaussSum χ ψ := by
    rw [map_mul, hσδ, hσg]
    linear_combination
      ((invariantDifferentialScalar w - invariantDifferentialScalar w.dual) * gaussSum χ ψ) * hχσ σ
  rcases (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hfix with ⟨q, hq⟩
  have hq2 : ((q ^ 2 : ℚ) : SeparableClosure ℚ) =
      (((t ^ 2 - 4 * w.degree) * quadraticChar (ZMod ℓ) (-1) * ℓ : ℤ) : SeparableClosure ℚ) := by
    rw [Rat.cast_pow, ← eq_ratCast (algebraMap ℚ (SeparableClosure ℚ)) q, hq, mul_pow, hg2, h₂,
      MulChar.ringHomComp_apply, eq_intCast]
    push_cast
    linear_combination (4 * (quadraticChar (ZMod ℓ) (-1) : SeparableClosure ℚ) * ℓ) * h₁
  rcases Rat.isSquare_intCast_iff.mp ⟨q, (Rat.cast_injective (hq2.trans
    (Rat.cast_intCast _).symm)).symm.trans (sq q)⟩ with ⟨k, hk⟩
  have hℓ0 : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have hdvd : (ℓ : ℤ) ∣ k * k := hk ▸ dvd_mul_left (ℓ : ℤ) _
  have hneg : ((quadraticChar (ZMod ℓ) (-1) ^ 2 : ℤ) : ZMod ℓ) = (1 : ℤ) :=
    congrArg _ (quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero))
  refine hw ?_
  rcases (Nat.prime_iff_prime_int.mp (Fact.out : ℓ.Prime)).dvd_or_dvd hdvd with
    ⟨k', rfl⟩ | ⟨k', rfl⟩ <;>
  · have h' : (((t ^ 2 - 4 * w.degree) * quadraticChar (ZMod ℓ) (-1) : ℤ) : ZMod ℓ) =
        ((ℓ * (k' * k') : ℤ) : ZMod ℓ) :=
      congrArg _ (mul_right_cancel₀ hℓ0 (by linear_combination hk))
    push_cast [ZMod.natCast_self] at h' hneg ⊢
    linear_combination (quadraticChar (ZMod ℓ) (-1) : ZMod ℓ) * h' -
      ((t : ZMod ℓ) ^ 2 - 4 * w.degree) * hneg

lemma exists_mem_geometricEndFixingSubgroup_det_eq (hW : W.HasGeometricCM)
    (hℓ : ℓ.IsSplitIn W.GeometricEnd ∨ ℓ.IsInertIn W.GeometricEnd) :
    ∃ σ ∈ W.geometricEndFixingSubgroup,
      Units.map LinearMap.det (W.modGaloisRepresentation ℓ σ) = u := by
  by_cases h2 : ℓ = 2
  · subst h2
    exact ⟨1, one_mem _, Subsingleton.elim _ _⟩
  · rcases exists_discr_ne_zero hW hℓ h2 with ⟨w, hw⟩
    exact exists_mem_geometricEndFixingSubgroup_det_eq_of_discr u h2 hw

lemma cartanSubgroup_le_modGaloisImageGL (hW : W.HasGeometricCM)
    (hℓ : ℓ.IsSplitIn W.GeometricEnd ∨ ℓ.IsInertIn W.GeometricEnd)
    (hmax : W.IsMaximalModGaloisRepresentation ℓ)
    (he : ∀ x y, e (x * y) = W.geometricEndTorsionAlgHom ℓ x (e y)) :
    cartanSubgroup (b.map e.symm) ≤ W.modGaloisImageGL ℓ b := by
  rw [← map_torsionGeometricEndCentralizer he b, modGaloisImageGL, modGaloisRepresentationGL,
    MonoidHom.range_comp]
  exact Subgroup.map_mono <| torsionGeometricEndCentralizer_le_range hmax fun c _ ↦
    exists_mem_geometricEndFixingSubgroup_det_eq _ hW hℓ

lemma relIndex_cartanSubgroup_modGaloisImageGL (hW : W.HasGeometricCM)
    (hℓ : ℓ.IsSplitIn W.GeometricEnd ∨ ℓ.IsInertIn W.GeometricEnd)
    (he : ∀ x y, e (x * y) = W.geometricEndTorsionAlgHom ℓ x (e y)) :
    (cartanSubgroup (b.map e.symm)).relIndex (W.modGaloisImageGL ℓ b) = 2 := by
  rw [← map_torsionGeometricEndCentralizer he b, modGaloisImageGL, modGaloisRepresentationGL,
    MonoidHom.range_comp, Subgroup.relIndex_map_map_of_injective _ _ (toLin' b).symm.injective]
  exact relIndex_torsionGeometricEndCentralizer_range hW hℓ

/-- **For a prime `ℓ` split in the CM order, a maximal image over `ℚ` is the normaliser of a split
Cartan subgroup** (LMFDB `ec.maximal_galois_rep`): `G_K` acts through `Aut_O(E[ℓ]) = (O/ℓO)ˣ`, a
split Cartan subgroup as `O/ℓO ≅ 𝔽_ℓ × 𝔽_ℓ`, onto it by maximality and the determinant, and the
other automorphisms act semilinearly, giving the coset of index `2`. -/
lemma isSplitCartanNormalizer_modGaloisImageGL (hW : W.HasGeometricCM)
    (hℓ : ℓ.IsSplitIn W.GeometricEnd) (hmax : W.IsMaximalModGaloisRepresentation ℓ) :
    IsSplitCartanNormalizer (W.modGaloisImageGL ℓ b) := by
  rcases W.exists_linearEquiv_geometricEndTorsion ℓ hW with ⟨e, he⟩
  have : Algebra.Etale (ZMod ℓ) (ZMod ℓ ⊗[ℤ] W.GeometricEnd) := hℓ.etale
  exact isSplitCartanNormalizer_iff_exists_relIndex_eq_two.mpr
    ⟨_, (isSplitCartanSubgroup_cartanSubgroup_iff (b.map e.symm)).mpr hℓ,
      cartanSubgroup_le_modGaloisImageGL b hW (.inl hℓ) hmax he,
      relIndex_cartanSubgroup_modGaloisImageGL b hW (.inl hℓ) he⟩

/-- **For a prime `ℓ` inert in the CM order, a maximal image over `ℚ` is the normaliser of a
non-split Cartan subgroup** (LMFDB `ec.maximal_galois_rep`): as in the split case, with
`O/ℓO ≅ 𝔽_{ℓ²}` a field. -/
lemma isNonsplitCartanNormalizer_modGaloisImageGL (hW : W.HasGeometricCM)
    (hℓ : ℓ.IsInertIn W.GeometricEnd) (hmax : W.IsMaximalModGaloisRepresentation ℓ) :
    IsNonsplitCartanNormalizer (W.modGaloisImageGL ℓ b) := by
  rcases W.exists_linearEquiv_geometricEndTorsion ℓ hW with ⟨e, he⟩
  have : Algebra.Etale (ZMod ℓ) (ZMod ℓ ⊗[ℤ] W.GeometricEnd) := hℓ.etale
  exact isNonsplitCartanNormalizer_iff_exists_relIndex_eq_two.mpr
    ⟨_, (isNonsplitCartanSubgroup_cartanSubgroup_iff (b.map e.symm)).mpr hℓ,
      cartanSubgroup_le_modGaloisImageGL b hW (.inr hℓ) hmax he,
      relIndex_cartanSubgroup_modGaloisImageGL b hW (.inr hℓ) he⟩

/-- **For a prime `ℓ` ramified in the CM order, a maximal image over `ℚ` is conjugate to the group
of matrices `(a b; 0 ±a)`** (LMFDB `ec.maximal_galois_rep`, corrected): `O/ℓO` is the ring of dual
numbers `𝔽_ℓ[ε]`, `E[ℓ]` is free of rank `1` over it, and in the basis `(ε v, v)` of `E[ℓ]` the
group `G_K` acts through the matrices `(a b; 0 a)` of the units `a + b ε`, all of which it reaches
by maximality, their determinants `a²` being those of the squares of automorphisms, while the other
automorphisms act through the conjugation `ε ↦ -ε`, by matrices `(-a b; 0 a)`. -/
lemma exists_modGaloisImageGL_eq_map_conj_upperTriangularPlusMinus (hW : W.HasGeometricCM)
    (hℓ : ℓ.IsRamifiedIn W.GeometricEnd) (hmax : W.IsMaximalModGaloisRepresentation ℓ) :
    ∃ g : GL (Fin 2) (ZMod ℓ),
      W.modGaloisImageGL ℓ b = upperTriangularPlusMinus.map (MulAut.conj g).toMonoidHom := by
  rcases W.exists_linearEquiv_geometricEndTorsion ℓ hW with ⟨e, he⟩
  rcases exists_basis_of_isRamifiedIn hW hℓ with ⟨bA, hb₀, hb₁⟩
  have hb : (bA.map e).map e.symm = bA := by
    ext i
    rw [Basis.map_apply, Basis.map_apply, LinearEquiv.symm_apply_apply]
  have hC : (W.torsionGeometricEndCentralizer ℓ).map (toLin' (bA.map e)).symm.toMonoidHom =
      cartanSubgroup bA := by
    rw [map_torsionGeometricEndCentralizer he (bA.map e), hb]
  have hshape {c : LinearMap.GeneralLinearGroup (ZMod ℓ)
      (AddSubgroup.torsionBy (W⁄(SeparableClosure ℚ)).toAffine.Point (ℓ : ℤ))}
      (hc : c ∈ W.torsionGeometricEndCentralizer ℓ) : (toLin' (bA.map e)).symm c 1 0 = 0 ∧
        (toLin' (bA.map e)).symm c 1 1 = (toLin' (bA.map e)).symm c 0 0 :=
    (mem_cartanSubgroup_iff_of_mul_self_eq_zero bA hb₀ hb₁).mp (hC.le ⟨c, hc, rfl⟩)
  have hle : W.torsionGeometricEndCentralizer ℓ ≤ (W.modGaloisRepresentation ℓ).range := by
    refine torsionGeometricEndCentralizer_le_range hmax fun c hc ↦ ?_
    rcases hshape hc with ⟨h₁₀, h₁₁⟩
    have hdet : LinearMap.det c.val = (toLin' (bA.map e)).symm c 0 0 ^ 2 := by
      rw [← LinearMap.det_toMatrix (bA.map e), ← coe_toLin'_symm, det_fin_two, h₁₀, h₁₁]
      ring1
    have h₀₀ : (toLin' (bA.map e)).symm c 0 0 ≠ 0 := fun h ↦
      (Units.map LinearMap.det c).ne_zero (by rw [Units.coe_map, hdet, h, zero_pow two_ne_zero])
    rcases W.exists_det_modGaloisRepresentation_eq ℓ (Units.mk0 _ h₀₀) with ⟨σ, hσ⟩
    refine ⟨σ * σ, mul_self_mem_geometricEndFixingSubgroup σ, Units.ext ?_⟩
    rw [map_mul, map_mul, hσ, Units.val_mul, Units.val_mk0, Units.coe_map, hdet, sq]
  have hsemi {σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ}
      (hσ : σ ∉ W.geometricEndFixingSubgroup) :
      (toLin' (bA.map e)).symm (W.modGaloisRepresentation ℓ σ) 1 0 = 0 ∧
        (toLin' (bA.map e)).symm (W.modGaloisRepresentation ℓ σ) 1 1 =
          -(toLin' (bA.map e)).symm (W.modGaloisRepresentation ℓ σ) 0 0 := by
    rcases exists_one_tmul_eq (bA 0) with ⟨f, hf⟩
    have ht : ((QuadraticMap.polar (fun h : W.GeometricEnd ↦ (h.degree : ℤ)) f 1 : ℤ) :
        ZMod ℓ) = 0 := by
      have h₀ : bA.coord 0 ((QuadraticMap.polar (fun h : W.GeometricEnd ↦ (h.degree : ℤ)) f 1 :
          ℤ) • bA 0 - f.degree • bA 1) = 0 := by
        rw [hb₁, zsmul_eq_mul, nsmul_eq_mul, mul_one, ← hf, ← one_tmul_mul_self f, hf, hb₀,
          map_zero]
      rwa [map_sub, map_zsmul, map_nsmul, Basis.coord_apply, Basis.coord_apply, bA.repr_self,
        bA.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne zero_ne_one, nsmul_zero,
        sub_zero, zsmul_eq_mul, mul_one] at h₀
    have hdual : (1 ⊗ₜ f.dual : ZMod ℓ ⊗[ℤ] W.GeometricEnd) = -bA 0 := by
      rw [one_tmul_dual, ← map_intCast (algebraMap (ZMod ℓ) (ZMod ℓ ⊗[ℤ] W.GeometricEnd)), ht,
        map_zero, zero_sub, hf]
    have h₁ : (W.modGaloisRepresentation ℓ σ).val
        (Hom.torsionRepresentation (W⁄(SeparableClosure ℚ)).toAffine ℓ f (e 1)) =
        Hom.torsionRepresentation (W⁄(SeparableClosure ℚ)).toAffine ℓ f.dual
          ((W.modGaloisRepresentation ℓ σ).val (e 1)) :=
      LinearMap.congr_fun (modGaloisRepresentation_mul_torsionRepresentation_of_notMem f hσ) (e 1)
    rw [← geometricEndTorsionAlgHom_one_tmul, ← geometricEndTorsionAlgHom_one_tmul, hf, hdual, ← he,
      mul_one, ← e.apply_symm_apply ((W.modGaloisRepresentation ℓ σ).val (e 1)), ← he] at h₁
    have hM (i j : Fin 2) : (toLin' (bA.map e)).symm (W.modGaloisRepresentation ℓ σ) i j =
        bA.repr (e.symm ((W.modGaloisRepresentation ℓ σ).val (e (bA j)))) i := by
      rw [coe_toLin'_symm, LinearMap.toMatrix_apply, Basis.map_apply, Basis.map_repr,
        LinearEquiv.trans_apply]
    have hr : bA.repr (e.symm ((W.modGaloisRepresentation ℓ σ).val (e (bA 0)))) =
        -Finsupp.single 0 (bA.repr (e.symm ((W.modGaloisRepresentation ℓ σ).val (e 1))) 1) := by
      have hneg : -bA 0 * e.symm ((W.modGaloisRepresentation ℓ σ).val (e 1)) =
          -(e.symm ((W.modGaloisRepresentation ℓ σ).val (e 1)) * bA 0) := by
        ring1
      rw [h₁, LinearEquiv.symm_apply_apply, hneg, map_neg, repr_mul_basis_zero bA _ hb₀ hb₁]
    refine ⟨?_, ?_⟩
    · rw [hM, hr, Finsupp.neg_apply, Finsupp.single_eq_of_ne one_ne_zero, neg_zero]
    · rw [hM, hM, hr, hb₁, Finsupp.neg_apply, Finsupp.single_eq_same, neg_neg]
  have key : W.modGaloisImageGL ℓ (bA.map e) = upperTriangularPlusMinus := by
    rw [modGaloisImageGL, modGaloisRepresentationGL, MonoidHom.range_comp]
    refine le_antisymm ?_ fun g ⟨h₁₀, h₁₁⟩ ↦ ?_
    · rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      by_cases hσ : σ ∈ W.geometricEndFixingSubgroup
      · rcases hshape (modGaloisRepresentation_mem_torsionGeometricEndCentralizer hσ) with
          ⟨h₁₀, h₁₁⟩
        exact ⟨h₁₀, .inl h₁₁⟩
      · rcases hsemi hσ with ⟨h₁₀, h₁₁⟩
        exact ⟨h₁₀, .inr h₁₁⟩
    · have hCH : cartanSubgroup bA ≤
          (W.modGaloisRepresentation ℓ).range.map (toLin' (bA.map e)).symm.toMonoidHom :=
        hC ▸ Subgroup.map_mono hle
      rcases h₁₁ with h₁₁ | h₁₁
      · exact hCH ((mem_cartanSubgroup_iff_of_mul_self_eq_zero bA hb₀ hb₁).mpr ⟨h₁₀, h₁₁⟩)
      · rcases exists_notMem_geometricEndFixingSubgroup_of_hasGeometricCM hW with ⟨τ, hτ⟩
        rcases hsemi hτ with ⟨s₁₀, s₁₁⟩
        set s : GL (Fin 2) (ZMod ℓ) := (toLin' (bA.map e)).symm (W.modGaloisRepresentation ℓ τ)
        have hs :
            s ∈ (W.modGaloisRepresentation ℓ).range.map (toLin' (bA.map e)).symm.toMonoidHom :=
          ⟨_, ⟨τ, rfl⟩, rfl⟩
        have hh : s⁻¹ * g ∈ upperTriangularPlusMinus :=
          mul_mem (inv_mem ⟨s₁₀, .inr s₁₁⟩) ⟨h₁₀, .inr h₁₁⟩
        have hg : g = s * (s⁻¹ * g) := (mul_inv_cancel_left s g).symm
        have e₀₀ : g 0 0 = s 0 0 * (s⁻¹ * g) 0 0 := by
          conv_lhs => rw [hg]
          rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hh.1, mul_zero, add_zero]
        have e₁₁ : g 1 1 = s 1 1 * (s⁻¹ * g) 1 1 := by
          conv_lhs => rw [hg]
          rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, s₁₀, zero_mul, zero_add]
        have hs₀₀ : s 0 0 ≠ 0 := fun h ↦ s.det_ne_zero (by rw [det_fin_two, h, s₁₀]; ring1)
        have hdiag : (s⁻¹ * g) 1 1 = (s⁻¹ * g) 0 0 :=
          mul_left_cancel₀ hs₀₀ (by linear_combination e₁₁ - h₁₁ + e₀₀ + (s⁻¹ * g) 1 1 * s₁₁)
        have hh' : s⁻¹ * g ∈ cartanSubgroup bA :=
          (mem_cartanSubgroup_iff_of_mul_self_eq_zero bA hb₀ hb₁).mpr ⟨hh.1, hdiag⟩
        rw [hg]
        exact mul_mem hs (hCH hh')
  rcases W.exists_modGaloisImageGL_eq_map_conj ℓ (bA.map e) b with ⟨P, hP⟩
  exact ⟨P, hP.trans (congrArg _ key)⟩

/-- **For a prime `ℓ` ramified in the CM order, a maximal image over `ℚ` is a Borel subgroup
exactly when `ℓ ≤ 3`** (LMFDB `ec.maximal_galois_rep`, corrected): it is conjugate to the group of
matrices `(a b; 0 ±a)`, which is the whole Borel subgroup only for `ℓ ≤ 3`. -/
lemma isBorelSubgroup_modGaloisImageGL_iff (hW : W.HasGeometricCM)
    (hℓ : ℓ.IsRamifiedIn W.GeometricEnd) (hmax : W.IsMaximalModGaloisRepresentation ℓ) :
    IsBorelSubgroup (W.modGaloisImageGL ℓ b) ↔ ℓ ≤ 3 := by
  rcases exists_modGaloisImageGL_eq_map_conj_upperTriangularPlusMinus b hW hℓ hmax with ⟨g, hg⟩
  rw [hg]
  exact isBorelSubgroup_map_conj_upperTriangularPlusMinus_iff g

end WeierstrassCurve
