import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.GreenIdentity
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.LevelOperators
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.ReflectionAutomorphism
import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Basic
import TauCeti.NumberTheory.ModularForms.AtkinLehner.Operator
import TauCeti.NumberTheory.ModularForms.Fricke.OldSpace

/-!
# The Fricke involution and the reflection on spaces of Maass forms

Let `N ≥ 1`, and let `M(N, 1, λ)` be the space of Maass forms of weight `0` on `Γ₀(N)` with trivial
character and eigenvalue `λ` (`UpperHalfPlane.maassSpace`). Two involutions act on it:

* the **Fricke involution** `F ↦ F(-1/(Nz))`, through the action `z ↦ -1/(Nz)` on `ℍ` of Tau Ceti's
  matrix `TauCeti.frickeGL ℝ N = !![0, -1; N, 0]`;
* the **reflection** `F ↦ F(-z̄)`, through the action `z ↦ -z̄` of `UpperHalfPlane.maassReflection`,
  the diagonal matrix with entries `-1` and `1`.

Both are cases of one statement. If `b ∈ GL(2, ℝ)`, of either sign of the determinant, normalises
`Γ₀(N)`, then `F ↦ F(b ·)` maps `M(N, 1, λ)` to itself and preserves the Petersson inner product:
the hyperbolic Laplacian commutes with every `b` (Tau Ceti's theorem, transported by
`UpperHalfPlane.hyperbolicLaplacian_comp_ofComplex_eq_neg`), and `b` maps a fundamental domain of
`Γ₀(N)` to one. The other Atkin–Lehner matrices are covered too.

Both involutions preserve the old space: for `G` of level `M` and `N = d e M`, the Fricke involution
of level `N` maps `G(d ·)` to `G'(e ·)`, where `G'` is the image of `G` under the one of level `M`.
So they preserve the new space, its orthogonal complement. They commute with each other and with the
Hecke operators `T_p`, the Fricke involution for the primes `p ∤ N`.

## Main results

* `UpperHalfPlane.contDiffOn_comp_gl_smul`: `z ↦ F(bz)` is as smooth as `F`, for `b ∈ GL(2, ℝ)`.
* `UpperHalfPlane.comp_smul_mem_maassSpace`, `UpperHalfPlane.maassPetersson_comp_smul`: the
  normaliser of `Γ₀(N)` in `GL(2, ℝ)` acts on `M(N, 1, λ)`, by isometries.
* `UpperHalfPlane.comp_frickeGL_smul_mem_maassSpace`,
  `UpperHalfPlane.comp_frickeGL_smul_mem_maassOldSpace`,
  `UpperHalfPlane.comp_frickeGL_smul_mem_maassNewSpace`: the Fricke involution preserves
  `M(N, 1, λ)`, its old space and its new space.
* `UpperHalfPlane.comp_maassReflection_smul_mem_maassSpace`,
  `UpperHalfPlane.comp_maassReflection_smul_mem_maassOldSpace`,
  `UpperHalfPlane.comp_maassReflection_smul_mem_maassNewSpace`: so does the reflection.
* `UpperHalfPlane.frickeGL_smul_maassReflection_smul`: the two involutions commute.
* `UpperHalfPlane.maassHeckeOperator_comp_frickeGL_smul`: the Fricke involution of level `N`
  commutes with `T_p` for `p ∤ N`.
* `UpperHalfPlane.maassHeckeOperator_comp_maassReflection_smul`: the reflection commutes with every
  `T_p`.

## References

* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160.
* H. Iwaniec, *Spectral methods of automorphic forms*, second edition, Chapter 8.
-/

open MeasureTheory CongruenceSubgroup ModularGroup Matrix SpecialLinearGroup TauCeti

open scoped ComplexConjugate ContDiff MatrixGroups Pointwise

namespace UpperHalfPlane

variable {N d p : ℕ} {F G : ℍ → ℂ} {eigenvalue : ℂ} {χ : DirichletCharacter ℂ N} {b : GL (Fin 2) ℝ}
  {n : WithTop ℕ∞} {τ : ℍ}

/-- **The two hyperbolic Laplacians differ by a sign**: LeanBridge's `y² (∂ₓ² + ∂ᵧ²)`, for functions
on `ℂ`, is minus Tau Ceti's, for functions on `ℍ`. -/
lemma hyperbolicLaplacian_comp_ofComplex_eq_neg (hF : ContDiffAt ℝ 2 (F ∘ ofComplex) τ) :
    hyperbolicLaplacian (F ∘ ofComplex) τ = -TauCeti.UpperHalfPlane.hyperbolicLaplacian F τ := by
  simp [hyperbolicLaplacian_eq_mul_laplacian hF, UpperHalfPlane.hyperbolicLaplacian_apply]

lemma contDiffOn_comp_maassReflection_smul (hF : ContDiffOn ℝ n (F ∘ ofComplex) {w | 0 < w.im}) :
    ContDiffOn ℝ n ((fun τ ↦ F (maassReflection • τ)) ∘ ofComplex) {w | 0 < w.im} := by
  have h : ContDiffOn ℝ n ((F ∘ ofComplex) ∘ fun w ↦ -conj w) {w | 0 < w.im} :=
    hF.comp Complex.conjCLE.contDiff.neg.contDiffOn fun w hw ↦ by simpa using hw
  refine h.congr fun w hw ↦ congrArg F ?_
  ext
  rw [coe_maassReflection_smul, coe_ofComplex_of_im_pos hw,
    coe_ofComplex_of_im_pos (by simpa using hw)]

variable (b) in
/-- **`GL(2, ℝ)` preserves smoothness on `ℍ`**: `z ↦ F(bz)` is as smooth as `F`, for `b` of either
sign of the determinant. -/
lemma contDiffOn_comp_gl_smul (hF : ContDiffOn ℝ n (F ∘ ofComplex) {w | 0 < w.im}) :
    ContDiffOn ℝ n ((fun τ ↦ F (b • τ)) ∘ ofComplex) {w | 0 < w.im} := by
  rcases b.det.ne_zero.lt_or_gt with hb | hb
  · have hbJ : 0 < (b * maassReflection).det.val := by
      simpa [maassReflection_eq_J] using hb
    have h : (fun τ ↦ F (b • τ)) = fun τ ↦ F ((b * maassReflection) • maassReflection • τ) := by
      funext τ
      rw [smul_smul, mul_assoc, maassReflection_eq_J, ← sq, J_sq, mul_one]
    rw [h]
    exact contDiffOn_comp_maassReflection_smul (contDiffOn_comp_smul hbJ hF)
  · exact contDiffOn_comp_smul hb hF

lemma isFundamentalDomain_smul_gammaZeroDomain
    (hb : ConjAct.toConjAct b⁻¹ • (Gamma0 N).map (mapGL ℝ) = (Gamma0 N).map (mapGL ℝ)) :
    IsFundamentalDomain ((Gamma0 N).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
      (b • gammaZeroDomain N) volume :=
  isFundamentalDomain_smul_of_inv_conjAct_eq hb <| isFundamentalDomain_gammaZeroDomain N

/-- **The normaliser of `Γ₀(N)` acts on Maass forms**: for `F` in `M(N, 1, λ)` and `b ∈ GL(2, ℝ)`
with `b⁻¹ Γ₀(N) b = Γ₀(N)`, the function `z ↦ F(bz)` lies in `M(N, 1, λ)`. -/
lemma comp_smul_mem_maassSpace
    (hb : ConjAct.toConjAct b⁻¹ • (Gamma0 N).map (mapGL ℝ) = (Gamma0 N).map (mapGL ℝ))
    (hF : F ∈ maassSpace N 1 eigenvalue) : (fun τ ↦ F (b • τ)) ∈ maassSpace N 1 eigenvalue := by
  have hF' : ContDiffOn ℝ ∞ ((fun τ ↦ F (b • τ)) ∘ ofComplex) {w | 0 < w.im} :=
    contDiffOn_comp_gl_smul b hF.1
  refine ⟨hF', ?_, fun γ hγ τ ↦ ?_, fun w hw ↦ ?_⟩
  · have h : IntegrableOn (fun τ : ℍ ↦ ‖F τ‖ ^ 2) (b • gammaZeroDomain N) := by
      simpa using (integrableOn_iff_of_isFundamentalDomain hF.2.2.1 <|
        isFundamentalDomain_smul_gammaZeroDomain hb).mpr hF.2.1
    rw [← (measurePreserving_smul b volume).integrableOn_comp_preimage
      (measurableEmbedding_const_smul b), Set.preimage_smul, inv_smul_smul] at h
    simpa [Function.comp_def] using h
  · have h : b * mapGL ℝ γ * b⁻¹ ∈ (Gamma0 N).map (mapGL ℝ) := by
      simpa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def] using
        hb.ge (Subgroup.mem_map_of_mem _ hγ)
    rcases h with ⟨γ', hγ', h⟩
    have h1 : b • γ • τ = γ' • b • τ := by
      rw [MulAction.compHom_smul_def, MulAction.compHom_smul_def, h, smul_smul, smul_smul,
        inv_mul_cancel_right]
    have h2 : F (b • γ • τ) = F (b • τ) := by
      rw [h1, smul_eq_of_mem_maassSpace_one hF hγ']
    simpa [dirichletCharacter_one_apply_of_mem_gamma0 hγ] using h2
  · lift w to ℍ using hw
    have h : hyperbolicLaplacian (F ∘ ofComplex) ↑(b • w) +
        eigenvalue * (F ∘ ofComplex) ↑(b • w) = 0 := hF.2.2.2 _ (b • w).im_pos
    rw [hyperbolicLaplacian_comp_ofComplex_eq_neg
      (contDiffAt_two_of_contDiffOn hF.1 (b • w).im_pos)] at h
    rw [hyperbolicLaplacian_comp_ofComplex_eq_neg (contDiffAt_two_of_contDiffOn hF' w.im_pos),
      TauCeti.UpperHalfPlane.hyperbolicLaplacian_comp_smul
        (contDiffAt_two_of_contDiffOn hF.1 (b • w).im_pos)]
    simpa using h

/-- **The normaliser of `Γ₀(N)` acts by isometries** for the Petersson inner product: for `F` and
`G` in `M(N, 1, λ)` and `b ∈ GL(2, ℝ)` with `b⁻¹ Γ₀(N) b = Γ₀(N)`, `⟨F(b ·), G(b ·)⟩ = ⟨F, G⟩`, as
`b` maps a fundamental domain of `Γ₀(N)` to one. -/
lemma maassPetersson_comp_smul
    (hb : ConjAct.toConjAct b⁻¹ • (Gamma0 N).map (mapGL ℝ) = (Gamma0 N).map (mapGL ℝ))
    (hF : F ∈ maassSpace N 1 eigenvalue) (hG : G ∈ maassSpace N 1 eigenvalue) :
    maassPetersson N (fun τ ↦ F (b • τ)) (fun τ ↦ G (b • τ)) = maassPetersson N F G := by
  rw [maassPetersson_eq_setIntegral hF hG <| isFundamentalDomain_smul_gammaZeroDomain hb,
    ← Set.image_smul,
    (measurePreserving_smul b volume).setIntegral_image_emb (measurableEmbedding_const_smul b)]
  rfl

lemma comp_smul_mem_maassNewSpace
    (hb : ConjAct.toConjAct b⁻¹ • (Gamma0 N).map (mapGL ℝ) = (Gamma0 N).map (mapGL ℝ))
    (hb2 : ∀ τ : ℍ, b • b • τ = τ) (hold : ∀ G ∈ maassOldSpace N 1 eigenvalue,
      (fun τ ↦ G (b • τ)) ∈ maassOldSpace N 1 eigenvalue) (hF : F ∈ maassNewSpace N 1 eigenvalue) :
    (fun τ ↦ F (b • τ)) ∈ maassNewSpace N 1 eigenvalue := by
  refine ⟨comp_smul_mem_maassSpace hb hF.1, fun G hG ↦ ?_⟩
  have hG' : (fun τ ↦ G (b • τ)) ∈ maassSpace N 1 eigenvalue :=
    maassOldSpace_le N 1 eigenvalue (hold G hG)
  have h : maassPetersson N (fun τ ↦ F (b • τ)) (fun τ ↦ G (b • b • τ)) =
      maassPetersson N F fun τ ↦ G (b • τ) :=
    maassPetersson_comp_smul (G := fun τ ↦ G (b • τ)) hb hF.1 hG'
  simp only [hb2] at h
  rw [h]
  exact hF.2 _ (hold G hG)

variable (N) in
lemma toConjAct_inv_maassReflection_smul :
    ConjAct.toConjAct maassReflection⁻¹ • (Gamma0 N).map (mapGL ℝ) = (Gamma0 N).map (mapGL ℝ) :=
  conjAct_inv_J_smul_eq_of_le (Gamma0_map_le_conjAct_inv_J N)

/-- **The reflection preserves the space of Maass forms**: `z ↦ F(-z̄)` lies in `M(N, 1, λ)` for `F`
in `M(N, 1, λ)`. -/
lemma comp_maassReflection_smul_mem_maassSpace (hF : F ∈ maassSpace N 1 eigenvalue) :
    (fun τ ↦ F (maassReflection • τ)) ∈ maassSpace N 1 eigenvalue :=
  comp_smul_mem_maassSpace (toConjAct_inv_maassReflection_smul N) hF

lemma maassLevelRaise_eq_apply_scaleGL_smul [NeZero d] :
    maassLevelRaise d G τ = G (scaleGL d • τ) := by
  rw [maassLevelRaise, ← coe_scaleGL_smul, ofComplex_apply]

variable (τ) in
lemma coe_ofComplex_natCast_mul (hp : p ≠ 0) : (ofComplex (p * τ) : ℂ) = p * τ :=
  coe_ofComplex_of_im_pos <| by simpa using mul_pos (Nat.cast_pos.mpr hp.pos) τ.im_pos

variable (τ) in
lemma coe_ofComplex_add_natCast_div (hp : p ≠ 0) (j : ℕ) :
    (ofComplex ((τ + j) / p) : ℂ) = (τ + j) / p :=
  coe_ofComplex_of_im_pos <| by simpa using div_pos τ.im_pos (Nat.cast_pos.mpr hp.pos)

variable (τ) in
/-- **The reflection commutes with the Hecke operators**: `T_p` maps `z ↦ F(-z̄)` to
`z ↦ (T_p F)(-z̄)`, for `F` in `M(N, χ, λ)` and `p ≠ 0`. The reflection exchanges the points
`(z + j)/p` and `(-z̄ - j)/p`, and the sum over `j` modulo `p` does not see the sign of `j`. -/
lemma maassHeckeOperator_comp_maassReflection_smul (hp : p ≠ 0)
    (hF : F ∈ maassSpace N χ eigenvalue) :
    maassHeckeOperator p ((fun τ ↦ F (maassReflection • τ)) ∘ ofComplex) τ =
      maassHeckeOperator p (F ∘ ofComplex) ↑(maassReflection • τ) := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hT (τ : ℍ) : F ((1 : ℝ) +ᵥ τ) = F τ := by
    rw [← ofComplex_apply ((1 : ℝ) +ᵥ τ), coe_vadd, Complex.ofReal_one, add_comm]
    simpa using comp_add_one_of_mem_maassSpace hF τ.im_pos
  let g (j : ℕ) : ℂ := F (ofComplex ((↑(maassReflection • τ) + j) / p))
  have h1 : maassReflection • ofComplex (p * τ) = ofComplex (p * ↑(maassReflection • τ)) := by
    ext
    rw [coe_ofComplex_natCast_mul _ hp, coe_maassReflection_smul, coe_maassReflection_smul,
      coe_ofComplex_natCast_mul _ hp, map_mul, Complex.conj_natCast, mul_neg]
  have h2 {j : ℕ} (hj : j < p) :
      F (maassReflection • ofComplex ((τ + (p - 1 - j : ℕ)) / p)) = g (j + 1) := by
    rw [← hT]
    refine congrArg F ?_
    ext
    rw [coe_vadd, coe_ofComplex_add_natCast_div _ hp, coe_maassReflection_smul,
      coe_maassReflection_smul, coe_ofComplex_add_natCast_div _ hp, Nat.sub_sub,
      Nat.cast_sub (by omega)]
    simp [field]
    ring1
  have h3 : g p = g 0 := by
    refine .trans (congrArg F ?_) (hT _)
    ext
    rw [coe_vadd, coe_ofComplex_add_natCast_div _ hp, coe_ofComplex_add_natCast_div _ hp]
    simp [field, add_comm]
  simp only [maassHeckeOperator, Function.comp_apply, h1]
  congr 2
  rw [← Finset.sum_range_reflect, Finset.sum_congr rfl fun j hj ↦ h2 (Finset.mem_range.mp hj)]
  linear_combination (Finset.sum_range_succ' g p).symm.trans (Finset.sum_range_succ g p) + h3

variable [NeZero N]

variable (N) in
lemma toConjAct_inv_frickeGL_smul :
    ConjAct.toConjAct (frickeGL ℝ N)⁻¹ • (Gamma0 N).map (mapGL ℝ) = (Gamma0 N).map (mapGL ℝ) := by
  rw [← atkinLehnerGL_fricke (NeZero.pos N)]
  exact Gamma0_map_inv_conjAct_atkinLehnerGL_eq (NeZero.pos N) dvd_rfl _

/-- **The Fricke involution preserves the space of Maass forms**: `z ↦ F(-1/(Nz))` lies in
`M(N, 1, λ)` for `F` in `M(N, 1, λ)`, `N ≠ 0`. -/
lemma comp_frickeGL_smul_mem_maassSpace (hF : F ∈ maassSpace N 1 eigenvalue) :
    (fun τ ↦ F (frickeGL ℝ N • τ)) ∈ maassSpace N 1 eigenvalue :=
  comp_smul_mem_maassSpace (toConjAct_inv_frickeGL_smul N) hF

lemma comp_smul_mem_maassOldSpace (h : ∀ M d : ℕ, M ≠ N → d * M ∣ N →
      ∀ G ∈ maassSpace M 1 eigenvalue, (fun τ ↦ maassLevelRaise d G (b • τ)) ∈
        maassOldSpace N 1 eigenvalue) (hF : F ∈ maassOldSpace N 1 eigenvalue) :
    (fun τ ↦ F (b • τ)) ∈ maassOldSpace N 1 eigenvalue := by
  refine Submodule.span_le (p := (maassOldSpace N 1 eigenvalue).comap <|
    LinearMap.funLeft ℂ ℂ fun τ : ℍ ↦ b • τ).mpr ?_ hF
  rintro - ⟨-, M, d, hM, χ, hMN, hd, hχ, G, hG, rfl⟩
  have hχ' : χ = 1 := DirichletCharacter.changeLevel_injective hM <| by
    rw [hχ, DirichletCharacter.changeLevel_one]
  subst hχ'
  exact h M d hMN hd G hG

/-- **The Fricke involution preserves the old space** of `M(N, 1, λ)`, `N ≠ 0`: for `G` of level `M`
and `N = d e M`, it maps `G(d ·)` to `G'(e ·)`, where `G'(z) = G(-1/(Mz))`. -/
lemma comp_frickeGL_smul_mem_maassOldSpace (hF : F ∈ maassOldSpace N 1 eigenvalue) :
    (fun τ ↦ F (frickeGL ℝ N • τ)) ∈ maassOldSpace N 1 eigenvalue := by
  refine comp_smul_mem_maassOldSpace (fun M d hMN hd G hG ↦ ?_) hF
  rcases id hd with ⟨e, he⟩
  have hN : d * e * M = N := by
    rw [he]
    ring1
  have heM : e * M ∣ N := ⟨d, by rw [← hN]; ring1⟩
  have : NeZero d := .of_dvd (dvd_of_mul_right_dvd hd)
  have : NeZero M := .of_dvd (dvd_of_mul_left_dvd hd)
  have : NeZero e := .of_dvd (dvd_of_mul_right_dvd heM)
  have h : (fun τ ↦ maassLevelRaise d G (frickeGL ℝ N • τ)) =
      maassLevelRaise e fun τ ↦ G (frickeGL ℝ M • τ) := by
    funext τ
    rw [maassLevelRaise_eq_apply_scaleGL_smul, maassLevelRaise_eq_apply_scaleGL_smul, smul_smul,
      scaleGL_mul_frickeGL hN, mul_smul, glScalar_smul, mul_smul]
  rw [h]
  simpa using maassLevelRaise_mem_maassOldSpace (comp_frickeGL_smul_mem_maassSpace hG) heM hMN

/-- **The reflection preserves the old space** of `M(N, 1, λ)`, `N ≠ 0`: it commutes with
`G ↦ G(d ·)`. -/
lemma comp_maassReflection_smul_mem_maassOldSpace (hF : F ∈ maassOldSpace N 1 eigenvalue) :
    (fun τ ↦ F (maassReflection • τ)) ∈ maassOldSpace N 1 eigenvalue := by
  refine comp_smul_mem_maassOldSpace (fun M d hMN hd G hG ↦ ?_) hF
  have : NeZero d := .of_dvd (dvd_of_mul_right_dvd hd)
  have h : (fun τ ↦ maassLevelRaise d G (maassReflection • τ)) =
      maassLevelRaise d fun τ ↦ G (maassReflection • τ) := by
    funext τ
    rw [maassLevelRaise_eq_apply_scaleGL_smul, maassLevelRaise_eq_apply_scaleGL_smul]
    refine congrArg G ?_
    ext
    simp [coe_maassReflection_smul]
  rw [h]
  simpa using maassLevelRaise_mem_maassOldSpace (comp_maassReflection_smul_mem_maassSpace hG) hd hMN

/-- **The Fricke involution preserves the new space** of `M(N, 1, λ)`, `N ≠ 0`, being an isometry
that preserves the old space. -/
lemma comp_frickeGL_smul_mem_maassNewSpace (hF : F ∈ maassNewSpace N 1 eigenvalue) :
    (fun τ ↦ F (frickeGL ℝ N • τ)) ∈ maassNewSpace N 1 eigenvalue :=
  comp_smul_mem_maassNewSpace (toConjAct_inv_frickeGL_smul N) frickeGL_smul_frickeGL_smul
    (fun _ ↦ comp_frickeGL_smul_mem_maassOldSpace) hF

/-- **The reflection preserves the new space** of `M(N, 1, λ)`, `N ≠ 0`, being an isometry that
preserves the old space. -/
lemma comp_maassReflection_smul_mem_maassNewSpace (hF : F ∈ maassNewSpace N 1 eigenvalue) :
    (fun τ ↦ F (maassReflection • τ)) ∈ maassNewSpace N 1 eigenvalue :=
  comp_smul_mem_maassNewSpace (toConjAct_inv_maassReflection_smul N) J_smul_J_smul
    (fun _ ↦ comp_maassReflection_smul_mem_maassOldSpace) hF

lemma coe_frickeGL_smul_eq_neg_one_div : ↑(frickeGL ℝ N • τ) = -1 / (N * τ : ℂ) := by
  rw [frickeGL_smul_eq_S_smul, modular_S_smul, coe_mk, coe_pos_real_smul, Complex.real_smul,
    ← neg_inv, neg_div, one_div, Complex.ofReal_natCast]

/-- **The Fricke involution commutes with the reflection**: both composites are `z ↦ 1/(N z̄)`. -/
lemma frickeGL_smul_maassReflection_smul :
    frickeGL ℝ N • maassReflection • τ = maassReflection • frickeGL ℝ N • τ := by
  ext
  simp [coe_frickeGL_smul_eq_neg_one_div, coe_maassReflection_smul, div_neg]

variable (τ) in
/-- **The Fricke involution commutes with the Hecke operators `T_p`, `p ∤ N`**: for `F` in
`M(N, 1, λ)`, `N ≠ 0`, and a prime `p ∤ N`, `T_p` maps `z ↦ F(wz)`, `w = -1/(N ·)`, to
`z ↦ (T_p F)(wz)`. Indeed `w(pz) = w(z)/p` and `w(z/p) = p w(z)`, and if `N j k ≡ -1 mod p`, then
`w((z + j)/p)` and `(w(z) + k)/p` are in the same `Γ₀(N)`-orbit. -/
lemma maassHeckeOperator_comp_frickeGL_smul (hp : p.Prime) (hpN : ¬p ∣ N)
    (hF : F ∈ maassSpace N 1 eigenvalue) :
    maassHeckeOperator p ((fun τ ↦ F (frickeGL ℝ N • τ)) ∘ ofComplex) τ =
      maassHeckeOperator p (F ∘ ofComplex) ↑(frickeGL ℝ N • τ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  have hN : (N : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h1 : frickeGL ℝ N • ofComplex (p * τ) = ofComplex ((↑(frickeGL ℝ N • τ) + (0 : ℕ)) / p) := by
    ext
    rw [coe_ofComplex_add_natCast_div _ hp0, coe_frickeGL_smul_eq_neg_one_div,
      coe_frickeGL_smul_eq_neg_one_div, coe_ofComplex_natCast_mul _ hp0]
    simp [field]
  have h2 : frickeGL ℝ N • ofComplex ((τ + (0 : ℕ)) / p) = ofComplex (p * ↑(frickeGL ℝ N • τ)) := by
    ext
    rw [coe_ofComplex_natCast_mul _ hp0, coe_frickeGL_smul_eq_neg_one_div,
      coe_frickeGL_smul_eq_neg_one_div, coe_ofComplex_add_natCast_div _ hp0]
    simp [field]
  have h3 {j k : ℕ} (h : p ∣ N * j * k + 1) : F (frickeGL ℝ N • ofComplex ((τ + j) / p)) =
      F (ofComplex ((↑(frickeGL ℝ N • τ) + k) / p)) := by
    rcases h with ⟨m, hm⟩
    have hm1 : (N : ℤ) * j * k + 1 = p * m := by
      exact_mod_cast hm
    have hm2 : (N : ℂ) * j * k + 1 = p * m := by
      exact_mod_cast hm
    let γ : SL(2, ℤ) := ⟨!![m, k; N * j, p], by
      rw [det_fin_two_of]
      linear_combination -hm1⟩
    have hγ : γ ∈ Gamma0 N := by
      rw [Gamma0_mem]
      simp [γ]
    have hγτ (σ : ℍ) : (↑(γ • σ) : ℂ) = (m * σ + k) / (N * j * σ + p) := by
      rw [coe_specialLinearGroup_apply]
      simp [γ]
    have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
    have hj : (τ : ℂ) + j ≠ 0 := fun h ↦ τ.im_ne_zero <| by
      simpa using congrArg Complex.im h
    have hden : (N : ℂ) * j * (-1 / (N * ((τ + j) / p))) + p = p * τ / (τ + j) := by
      field_simp
      ring1
    rw [← smul_eq_of_mem_maassSpace_one hF hγ]
    refine congrArg F ?_
    ext
    rw [hγτ, coe_ofComplex_add_natCast_div _ hp0, coe_frickeGL_smul_eq_neg_one_div,
      coe_frickeGL_smul_eq_neg_one_div, coe_ofComplex_add_natCast_div _ hp0, hden]
    field_simp
    linear_combination hm2
  have h4 : ∑ x : ZMod p with x ≠ 0, F (frickeGL ℝ N • ofComplex ((τ + x.val) / p)) =
      ∑ x : ZMod p with x ≠ 0, F (ofComplex ((↑(frickeGL ℝ N • τ) + x.val) / p)) := by
    have hinv : (fun x : ZMod p ↦ -(N * x)⁻¹).Involutive := fun x ↦ by simp [field]
    refine Finset.sum_equiv (hinv.toPerm _) (by simp [hN]) fun x hx ↦
      h3 ((ZMod.natCast_eq_zero_iff _ _).mp ?_)
    simp only [Finset.mem_filter_univ] at hx
    simp [field]
  simp only [maassHeckeOperator, sum_range_eq_sum_zmod, Function.comp_apply, h1]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ (0 : ZMod p)), h4,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ (0 : ZMod p)) fun x : ZMod p ↦
      F (ofComplex ((↑(frickeGL ℝ N • τ) + x.val) / p))]
  simp [Finset.filter_eq', ← h2]
  ring1

end UpperHalfPlane
