import TauCeti.Data.Matrix.DotProduct
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Conorm
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.RingTheory.Valuation.FinsetDvd
import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct

/-!
# Function fields of genus zero as plane conics

Let `F` be a function field of genus `0` over a field `k`, with `k` algebraically closed in `F`. By
Riemann–Roch it has an effective divisor `B` of degree `2` whose Riemann–Roch space `L(B)` has
dimension `3`. The six products of three linearly independent functions `u₀, u₁, u₂` in `L(B)` lie
in `L(2B)`, of dimension at most `5`, so the `uᵢ` satisfy a nonzero ternary quadratic relation
`Q(u₀, u₁, u₂) = 0` (`LeanBridge.exists_toQuadraticForm'_ne_zero`): the curve of `F` is a plane
conic.

A nontrivial zero of `Q` over `k` gives a divisor of degree one on `F`
(`LeanBridge.exists_degree_eq_one_of_not_anisotropic`), which makes `F` a rational function field
(Tau Ceti's `TauCeti.nonempty_algEquiv_ratFunc_of_genus_eq_zero_of_divisor_degree_eq_one`). In
coordinates in which the zero is `[0:0:1]`, the relation reads `u₂ ℓ(u₀, u₁) + q(u₀, u₁) = 0` for a
linear form `ℓ` and a binary quadratic form `q`, not both zero. The projection `t = u₀ / u₁` from
the zero is transcendental over `k`, so that `ℓ(t, 1) ≠ 0` and `u₂ / u₁` lies in `k(t)`. The pole
divisor `(t)_∞` lies below the divisor `B + div(u₁)` of degree `2`. The Riemann–Roch space of the
latter contains `u₂ / u₁`, which is not in `L((t)_∞) ∩ k(t) = k + k t`, so the two divisors differ
and `(t)_∞` has degree one (`LeanBridge.exists_degree_eq_one_of_apply_two_two_eq_zero`).

Conversely, a valuation ring of `F` over `k` with a `k`-algebra homomorphism to a ring `L` turns the
zero `[u₀:u₁:u₂]` of `Q` into a nontrivial zero over `L`: divide by the coordinate of least
valuation, which brings the three coordinates into the valuation ring, and map them to `L`. For the
local rings of a curve, this turns its points over the completions of a number field into the local
isotropy of `Q`, as the base change of `Q` to `L` is `Q` with its coefficients mapped to `L`
(`Matrix.baseChange_toQuadraticForm'`).

## Main results

* `LeanBridge.exists_degree_eq_one_of_forall_not_anisotropic`: a function field of genus `0` over
  `k`, with `k` algebraically closed in it, has a divisor of degree one as soon as every ternary
  quadratic form over `k` that is isotropic over the function field is isotropic over `k`.
* `Matrix.not_anisotropic_toQuadraticForm'_map_of_valuationRing`: a quadratic form isotropic over
  the fraction field of a valuation ring is isotropic over every nontrivial ring the valuation ring
  maps to.
* `Matrix.not_anisotropic_baseChange_toQuadraticForm'`: the quadratic form of a matrix over `k` that
  is isotropic over a `k`-algebra `L` has an isotropic base change to `L`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 1.6.3.
-/

open IntermediateField Matrix Module Polynomial QuadraticMap TauCeti

variable {k F L ι : Type*} [Field k] [Field F] [Algebra k F] [CommRing L] [Algebra k L] [Fintype ι]
  [DecidableEq ι] {M : Matrix ι ι k} {Q : Matrix (Fin 3) (Fin 3) k} {B : Divisor k F}
  {u : Fin 3 → F}

namespace Matrix

/-- **A nontrivial zero over the fraction field of a valuation ring specialises.** If the quadratic
form of a matrix over `k` is isotropic over the fraction field `F` of a valuation ring `A` over `k`,
then it is isotropic over every nontrivial `k`-algebra `L` that `A` maps to: dividing a nontrivial
zero by its coordinate of least valuation brings it into `A`, with one coordinate `1`, and the map
`A → L` keeps this coordinate. -/
lemma not_anisotropic_toQuadraticForm'_map_of_valuationRing {A : Type*} [CommRing A] [IsDomain A]
    [ValuationRing A] [Algebra A F] [IsFractionRing A F] [Algebra k A] [IsScalarTower k A F]
    [Nontrivial L] (φ : A →ₐ[k] L) (hM : ¬(M.map (algebraMap k F)).toQuadraticForm'.Anisotropic) :
    ¬(M.map (algebraMap k L)).toQuadraticForm'.Anisotropic := by
  simp only [Anisotropic, toQuadraticForm'_apply, not_forall] at hM ⊢
  rcases hM with ⟨x, hMx, hx⟩
  rcases ValuationRing.exists_ne_zero_forall_isInteger_div (R := A) hx with ⟨j, hj, hjx⟩
  choose b hb using fun i ↦ RingHom.mem_rangeS.mp (hjx i)
  have hbj : b j = 1 := IsFractionRing.injective A F (by simp [hb, hj])
  have hbx : algebraMap A F ∘ b = (x j)⁻¹ • x := funext fun i ↦ by simp [hb, div_eq_inv_mul]
  have hMb : b ⬝ᵥ M.map (algebraMap k A) *ᵥ b = 0 := IsFractionRing.injective A F <| by
    simp [RingHom.map_dotProduct_mulVec, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq k A F,
      hbx, mulVec_smul, hMx]
  refine ⟨φ ∘ b, ?_, Function.ne_iff.mpr ⟨j, by simp [hbj]⟩⟩
  simpa [RingHom.map_dotProduct_mulVec, Function.comp_def] using congrArg (φ : A →+* L) hMb

variable (L M) in
/-- The base change to a `k`-algebra `L` of the quadratic form of a matrix `M` over `k` is the
quadratic form of `M` mapped to `L`, read through `L ⊗[k] (ι → k) ≃ (ι → L)`. -/
lemma baseChange_toQuadraticForm' [Invertible (2 : k)] : M.toQuadraticForm'.baseChange L =
    (M.map (algebraMap k L)).toQuadraticForm'.comp
      (TensorProduct.piScalarRight k L L ι).toLinearMap := by
  ext m
  simp [toQuadraticForm'_apply, RingHom.map_dotProduct_mulVec, Algebra.smul_def, Function.comp_def]

/-- **Isotropy over an algebra is isotropy of the base change.** If the quadratic form of a matrix
`M` over `k` is isotropic over a `k`-algebra `L`, then its base change to `L` is not anisotropic. -/
lemma not_anisotropic_baseChange_toQuadraticForm' [Invertible (2 : k)]
    (hM : ¬(M.map (algebraMap k L)).toQuadraticForm'.Anisotropic) :
    ¬(M.toQuadraticForm'.baseChange L).Anisotropic :=
  fun h ↦ hM fun x hx ↦ (TensorProduct.piScalarRight k L L ι).symm.map_eq_zero_iff.mp <| h _ <| by
    simp [M.baseChange_toQuadraticForm' L, hx]

end Matrix

namespace LeanBridge

/-- Three functions `u₀, u₁, u₂` in the Riemann–Roch space `L(B)` of an effective divisor `B` of
degree `2` are a zero of a nonzero ternary quadratic form over `k`: their six products lie in
`L(2B)`, of dimension at most `5`. -/
lemma exists_toQuadraticForm'_ne_zero (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hB₀ : 0 ≤ B) (hB : B.degree = 2) (huB : ∀ i, u i ∈ riemannRochSpace B) :
    ∃ Q : Matrix (Fin 3) (Fin 3) k, Q.toQuadraticForm' ≠ 0 ∧
      u ⬝ᵥ Q.map (algebraMap k F) *ᵥ u = 0 := by
  have hm (i j : Fin 3) : u i * u j ∈ riemannRochSpace (B + B) :=
    mul_mem_riemannRochSpace_add (huB i) (huB j)
  let m : Fin 6 → riemannRochSpace (B + B) :=
    ![⟨_, hm 0 0⟩, ⟨_, hm 0 1⟩, ⟨_, hm 0 2⟩, ⟨_, hm 1 1⟩, ⟨_, hm 1 2⟩, ⟨_, hm 2 2⟩]
  have : FiniteDimensional k (riemannRochSpace (B + B)) := finiteDimensional_riemannRochSpace hF _
  have hm₆ : ¬LinearIndependent k m := fun hli ↦ by
    have h₁ : 6 ≤ (B + B).dim := by simpa [Divisor.dim_def] using hli.fintype_card_le_finrank
    have h₂ : ((B + B).dim : ℤ) ≤ (B + B)⁺.degree + 1 :=
      Divisor.dim_le_degree_posPart_add_one hF hex (B + B)
    rw [posPart_eq_self.mpr (add_nonneg hB₀ hB₀), Divisor.degree_add] at h₂
    omega
  rcases Fintype.not_linearIndependent_iff.mp hm₆ with ⟨g, hg, i, hi⟩
  refine ⟨!![g 0, g 1, g 2; 0, g 3, g 4; 0, 0, g 5], fun h ↦ hi ?_, ?_⟩
  · have hx (x : Fin 3 → k) : g 0 * (x 0 * x 0) + g 1 * (x 0 * x 1) + g 2 * (x 0 * x 2) +
        (g 3 * (x 1 * x 1) + g 4 * (x 1 * x 2)) + g 5 * (x 2 * x 2) = 0 := by
      simpa [toQuadraticForm'_apply_eq_sum_sum, Fin.sum_univ_three] using congr($h x)
    have h₀ : g 0 = 0 := by simpa using hx ![1, 0, 0]
    have h₃ : g 3 = 0 := by simpa using hx ![0, 1, 0]
    have h₅ : g 5 = 0 := by simpa using hx ![0, 0, 1]
    have h₁ : g 1 = 0 := by simpa [h₀, h₃] using hx ![1, 1, 0]
    have h₂ : g 2 = 0 := by simpa [h₀, h₅] using hx ![1, 0, 1]
    have h₄ : g 4 = 0 := by simpa [h₃, h₅] using hx ![0, 1, 1]
    fin_cases i <;> assumption
  · have hu : algebraMap k F (g 0) * (u 0 * u 0) + algebraMap k F (g 1) * (u 0 * u 1) +
        algebraMap k F (g 2) * (u 0 * u 2) + algebraMap k F (g 3) * (u 1 * u 1) +
          algebraMap k F (g 4) * (u 1 * u 2) + algebraMap k F (g 5) * (u 2 * u 2) = 0 := by
      simpa [m, Fin.sum_univ_six, Algebra.smul_def] using congr(($hg : F))
    simp [dotProduct, mulVec, Fin.sum_univ_three]
    linear_combination hu

/-- If three linearly independent functions `u₀, u₁, u₂` in the Riemann–Roch space `L(B)` of a
divisor `B` of degree `2` are a zero of a nonzero ternary quadratic form over `k` without the term
`x₂²`, then `F` has a divisor of degree one, the pole divisor of `u₀ / u₁`. -/
lemma exists_degree_eq_one_of_apply_two_two_eq_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hB : B.degree = 2) (hu : LinearIndependent k u)
    (huB : ∀ i, u i ∈ riemannRochSpace B) (hQ : Q.toQuadraticForm' ≠ 0) (hQ₂ : Q 2 2 = 0)
    (hQu : u ⬝ᵥ Q.map (algebraMap k F) *ᵥ u = 0) : ∃ D : Divisor k F, D.degree = 1 := by
  have hu₁ : u 1 ≠ 0 := hu.ne_zero 1
  let t : F := u 0 / u 1
  let r : F := u 2 / u 1
  have hu' : LinearIndependent k (LinearMap.mulRight k (u 1)⁻¹ ∘ u) :=
    hu.map' _ (LinearMap.ker_eq_bot.mpr (mul_left_injective₀ (inv_ne_zero hu₁)))
  have ht : Transcendental k t := hex.transcendental_of_notMem_span_one <| by
    simpa [t, hu₁, div_eq_mul_inv] using hu'.notMem_span_image (s := {1}) (by simp)
  have hr : r ∉ Submodule.span k {1, t} := by
    simpa [t, r, hu₁, div_eq_mul_inv] using hu'.notMem_span_image (s := {1, 0}) (by simp)
  let ℓ : k[X] := C (Q 0 2 + Q 2 0) * X + C (Q 1 2 + Q 2 1)
  let q : k[X] := C (Q 0 0) * X ^ 2 + C (Q 0 1 + Q 1 0) * X + C (Q 1 1)
  have hℓq : r * aeval t ℓ + aeval t q = 0 := by
    simp [dotProduct, mulVec, Fin.sum_univ_three, hQ₂] at hQu
    simp [ℓ, q, t, r]
    field_simp
    linear_combination hQu
  have hℓ : aeval t ℓ ≠ 0 := fun hℓ ↦ by
    have hℓ₀ : ℓ = 0 := transcendental_iff.mp ht ℓ hℓ
    have hq₀ : q = 0 := transcendental_iff.mp ht q (by rwa [hℓ, mul_zero, zero_add] at hℓq)
    have h₁ : Q 0 2 + Q 2 0 = 0 := by simpa [ℓ] using congr(($hℓ₀).coeff 1)
    have h₂ : Q 1 2 + Q 2 1 = 0 := by simpa [ℓ] using congr(($hℓ₀).coeff 0)
    have h₃ : Q 0 0 = 0 := by simpa [q] using congr(($hq₀).coeff 2)
    have h₄ : Q 0 1 + Q 1 0 = 0 := by simpa [q] using congr(($hq₀).coeff 1)
    have h₅ : Q 1 1 = 0 := by simpa [q] using congr(($hq₀).coeff 0)
    refine hQ (QuadraticMap.ext fun x ↦ ?_)
    simp [toQuadraticForm'_apply_eq_sum_sum, Fin.sum_univ_three]
    linear_combination x 0 * x 2 * h₁ + x 1 * x 2 * h₂ + x 0 ^ 2 * h₃ + x 0 * x 1 * h₄ +
      x 1 ^ 2 * h₅ + x 2 ^ 2 * hQ₂
  have hrt : r ∈ k⟮t⟯ := (mem_adjoin_simple_iff k r).mpr ⟨-q, ℓ, by
    rw [map_neg, eq_div_iff hℓ, eq_neg_of_add_eq_zero_left hℓq]⟩
  let z : Fˣ := (Units.mk0 (u 1) hu₁)⁻¹
  have hz (i : Fin 3) : u i / u 1 ∈ riemannRochSpace (B - Divisor.principal hF z) := by
    simpa [z, div_eq_inv_mul] using mul_mem_riemannRochSpace_sub_principal hF z (huB i)
  have hz₀ : 0 ≤ B - Divisor.principal hF z :=
    one_mem_riemannRochSpace_iff.mp (by simpa [hu₁] using hz 1)
  let D : Divisor k F := Divisor.poles hF (Units.mk0 t ht.ne_zero)
  have hD : D ≤ B - Divisor.principal hF z :=
    (poles_le_iff_mem_riemannRochSpace hF hz₀ _).mpr (hz 0)
  have hne : D ≠ B - Divisor.principal hF z := fun h ↦
    hr (mem_span_pair_of_mem_adjoin hF ht hrt (h ▸ hz 2 : r ∈ riemannRochSpace D))
  have h₁ : 0 < (B - Divisor.principal hF z - D).degree :=
    Divisor.degree_pos hF (sub_nonneg.mpr hD) (sub_ne_zero.mpr hne.symm)
  have h₂ : 0 < D.degree := by
    have : FiniteDimensional k⟮t⟯ F := hF.finiteDimensional_adjoin ht
    rw [Divisor.degree_poles hF (Units.mk0 t ht.ne_zero) ht, Units.val_mk0]
    exact Int.natCast_pos.mpr finrank_pos
  rw [Divisor.degree_sub, Divisor.degree_sub, Divisor.degree_principal] at h₁
  exact ⟨D, by omega⟩

/-- If three linearly independent functions in the Riemann–Roch space `L(B)` of a divisor `B` of
degree `2` are a zero of a nonzero ternary quadratic form over `k` that is isotropic over `k`, then
`F` has a divisor of degree one: a change of coordinates over `k` moves the zero over `k` to
`[0:0:1]`. -/
lemma exists_degree_eq_one_of_not_anisotropic (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hB : B.degree = 2) (hu : LinearIndependent k u)
    (huB : ∀ i, u i ∈ riemannRochSpace B) (hQ : Q.toQuadraticForm' ≠ 0)
    (hQu : u ⬝ᵥ Q.map (algebraMap k F) *ᵥ u = 0) (hQk : ¬Q.toQuadraticForm'.Anisotropic) :
    ∃ D : Divisor k F, D.degree = 1 := by
  rcases not_forall₂.mp hQk with ⟨a, hQa, ha⟩
  rcases exists_linearIndependent_cons_of_lt_finrank
    (linearIndependent_unique_iff.mpr ha : LinearIndependent k ![a]) (by simp) with ⟨x, hx⟩
  rcases exists_linearIndependent_cons_of_lt_finrank hx (by simp) with ⟨y, hy⟩
  let W : Matrix (Fin 3) (Fin 3) k := Matrix.of ![y, x, a]
  have hW : IsUnit W.det := W.isUnit_iff_isUnit_det.mp (linearIndependent_row_iff_isUnit.mp hy)
  let v : Fin 3 → F := u ᵥ* W⁻¹.map (algebraMap k F)
  have hvu : v ᵥ* W.map (algebraMap k F) = u := by simp [v, ← Matrix.map_mul, nonsing_inv_mul W hW]
  have hmem {S : Submodule k F} {w : Fin 3 → F} (hw : ∀ i, w i ∈ S) (N : Matrix (Fin 3) (Fin 3) k)
      (j : Fin 3) : (w ᵥ* N.map (algebraMap k F)) j ∈ S := by
    simpa [vecMul, dotProduct, ← Algebra.commutes, ← Algebra.smul_def] using
      S.sum_mem fun i _ ↦ S.smul_mem (N i j) (hw i)
  have : FiniteDimensional k (Submodule.span k (Set.range v)) :=
    .span_of_finite k (Set.finite_range v)
  have hv : LinearIndependent k v := linearIndependent_iff_card_le_finrank_span.mpr <|
    (linearIndependent_iff_card_le_finrank_span.mp hu).trans <| Submodule.finrank_mono <|
      Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦
        hvu ▸ hmem (fun j ↦ Submodule.subset_span (Set.mem_range_self j)) W i
  refine exists_degree_eq_one_of_apply_two_two_eq_zero hF hex hB hv (hmem huB W⁻¹) (Q := W * Q * Wᵀ)
    (fun h ↦ hQ ?_) ?_ ?_
  · exact QuadraticMap.ext fun x ↦
      ((isometryEquivCongr hW Q).symm.map_app x).symm.trans (DFunLike.congr_fun h _)
  · rw [← toQuadraticForm'_single (W * Q * Wᵀ) 2, ← (isometryEquivCongr hW Q).map_app,
      isometryEquivCongr_apply, mulVec_single_one]
    exact hQa
  · rw [Matrix.map_mul, Matrix.map_mul, transpose_map, ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_transpose, dotProduct_mulVec, hvu, hQu]

/-- **A function field of genus zero is that of a conic.** Let `F` be a function field of genus `0`
over `k`, with `k` algebraically closed in `F`. If every ternary quadratic form over `k` (the
quadratic form of a matrix `Q`) that is isotropic over `F` is isotropic over `k`, then `F` has a
divisor of degree one. Indeed three linearly independent functions in the Riemann–Roch space of an
effective divisor of degree `2` are a nontrivial zero in `F` of such a form, and a nontrivial zero
of that form over `k` gives a divisor of degree one. -/
lemma exists_degree_eq_one_of_forall_not_anisotropic (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0)
    (h : ∀ Q : Matrix (Fin 3) (Fin 3) k, ¬(Q.map (algebraMap k F)).toQuadraticForm'.Anisotropic →
      ¬Q.toQuadraticForm'.Anisotropic) : ∃ D : Divisor k F, D.degree = 1 := by
  rcases exists_degree_eq_two_and_three_le_dim_of_genus_eq_zero hF hex hg with ⟨B, hB₀, hB, hB₃⟩
  rcases exists_linearIndependent_of_le_finrank hB₃ with ⟨u, hu⟩
  have hu' : LinearIndependent k fun i ↦ (u i : F) := hu.map' _ (riemannRochSpace B).ker_subtype
  rcases exists_toQuadraticForm'_ne_zero hF hex hB₀ hB fun i ↦ (u i).2 with ⟨Q, hQ, hQu⟩
  exact exists_degree_eq_one_of_not_anisotropic hF hex hB hu' (fun i ↦ (u i).2) hQ hQu
    (h Q fun hA ↦ hu'.ne_zero 0 (congrFun (hA _ ((toQuadraticForm'_apply _ _).trans hQu)) 0))

end LeanBridge
