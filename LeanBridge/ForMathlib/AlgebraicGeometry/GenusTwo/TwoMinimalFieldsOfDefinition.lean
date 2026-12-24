import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.CurveDiscriminant
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.FieldOfDefinition
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# A curve of genus two with two minimal fields of definition

A variety may have more than one minimal field of definition, and this does occur for curves of
genus two (LMFDB `ag.minimal_field`). We prove that the genus 2 curve
`C : y² = x(x - 1)(x + 2)(x² - 2i)` over `ℂ` has the two minimal fields of definition `ℚ(i)` and
`ℚ(√-2)`.

* The curve is defined over `ℚ(i)` by its equation.
* It is defined over `ℚ(√-2)`: put `w = √-2`. The substitution `x = (wX + wi) / (X - i)` turns the
  sextic form of the equation into `r(X² + 1)(X² + 2X - 1)((1 + 2w)X² + 1 - 2w)` for some `r ∈ ℂˣ`,
  and a square root of `r` absorbs the scalar.
* It is not defined over `ℝ`. Suppose that the substitution `x = (aX + b) / (cX + d)` turns the
  sextic form into a multiple of a real one. The roots of the latter are stable under complex
  conjugation, so the six branch points `∞, 0, 1, -2, ±(1 + i)` of `C` are permuted by the
  antiholomorphic map `x ↦ (nx̄ + iu) / (ivx̄ + n̄)` that corresponds to complex conjugation, where
  `n ∈ ℂ` and `u, v ∈ ℝ` satisfy `|n|² + uv = |ad - bc|² > 0`. But the only map of this shape that
  permutes the branch points is `x ↦ -2 / x̄`, for which `n = 0` and `u = -2v`, so that
  `|n|² + uv = -2v² ≤ 0`.

A subfield of `ℚ(i)` or `ℚ(√-2)` that is not contained in `ℝ` is the whole field, as both fields are
imaginary quadratic. So neither of them contains a smaller field of definition.

The model of `C` is a smooth proper geometrically integral curve of genus two, like that of every
`GenusTwoCurve`: see `HyperellipticEquation.smoothOfRelativeDimension_projModel`,
`HyperellipticEquation.geometricallyIntegral_projModel` and
`HyperellipticEquation.finrank_cohomology_projModel`.

## Main definitions

* `GenusTwoCurve.gaussianQuintic` (LMFDB `ag.minimal_field`): the curve `C`.

## Main results

* `GenusTwoCurve.fieldRange_ofRealHom_notMem_fieldsOfDefinition_gaussianQuintic`: `C` is not defined
  over `ℝ`.
* `GenusTwoCurve.isMinimalFieldOfDefinition_gaussianQuintic_closure_I` (LMFDB `ag.minimal_field`):
  `ℚ(i)` is a minimal field of definition of `C`.
* `GenusTwoCurve.isMinimalFieldOfDefinition_gaussianQuintic_closure_sqrt_two_mul_I` (LMFDB
  `ag.minimal_field`): `ℚ(√-2)` is a minimal field of definition of `C`.
* `GenusTwoCurve.nontrivial_setOfPred_isMinimalFieldOfDefinition_gaussianQuintic` (LMFDB
  `ag.minimal_field`): `C` has more than one minimal field of definition.

## References

* J.-F. Mestre, *Construction de courbes de genre 2 à partir de leurs modules*, in: Effective
  methods in algebraic geometry, Progress in Mathematics 94, Birkhäuser, 1991, 313–334.
* G. Cardona, J. Quer, *Field of moduli and field of definition for curves of genus 2*, in:
  Computational aspects of algebraic curves, Lecture Notes Series on Computing 13, World Scientific,
  2005, 71–83.
-/

open AlgebraicGeometry Complex HyperellipticEquation Polynomial Scheme

open scoped ComplexConjugate

variable {r : ℚ} {w : ℂ}

namespace GenusTwoCurve

/-- The coefficients of `X` in the six linear forms with product
`XZ(X - Z)(X + 2Z)(X - (1 + i)Z)(X + (1 + i)Z)`. -/
private noncomputable def formX : Fin 6 → ℂ :=
  ![0, 1, 1, 1, 1, 1]

/-- The coefficients of `Z` in the six linear forms with product
`XZ(X - Z)(X + 2Z)(X - (1 + i)Z)(X + (1 + i)Z)`. -/
private noncomputable def formZ : Fin 6 → ℂ :=
  ![1, 0, -1, 2, -1 - I, 1 + I]

private lemma prod_forms :
    ∏ i, (C (formX i) * X + C (formZ i)) = X * (X - 1) * (X + 2) * (X ^ 2 - 2 * C I) := by
  refine Polynomial.funext fun x ↦ ?_
  simp [Fin.prod_univ_six, formX, formZ]
  linear_combination -(x * (x - 1) * (x + 2)) * I_sq

private lemma form_ne_zero {i j : Fin 6} (hij : i < j) :
    formX i * formZ j - formX j * formZ i ≠ 0 := by
  revert hij
  fin_cases i <;> fin_cases j <;> norm_num [formX, formZ, Complex.ext_iff]

/-- **The genus 2 curve `y² = x(x - 1)(x + 2)(x² - 2i)` over `ℂ`** (LMFDB `ag.minimal_field`), which
has the two minimal fields of definition `ℚ(i)` and `ℚ(√-2)`. Its branch points are `∞`, `0`, `1`,
`-2` and `±(1 + i)`. -/
noncomputable def gaussianQuintic : GenusTwoCurve ℂ where
  h := 0
  f := X * (X - 1) * (X + 2) * (X ^ 2 - 2 * C I)
  natDegree_h_le := natDegree_zero.trans_le (Nat.zero_le _)
  natDegree_f_le := by
    compute_degree
    norm_num
  discriminant_ne_zero := by
    simp only [discriminant, rhs, zero_pow two_ne_zero, mul_zero, add_zero, ← prod_forms]
    rw [binaryDiscr_prod _ _ (by norm_num)]
    exact mul_ne_zero (by norm_num) <| Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero 2 (form_ne_zero (Finset.mem_Ioi.mp hj))

private lemma simplifiedPolynomial_gaussianQuintic :
    gaussianQuintic.simplifiedPolynomial = C 4 * ∏ i, (C (formX i) * X + C (formZ i)) := by
  rw [prod_forms, C_ofNat]
  simp [simplifiedPolynomial, gaussianQuintic]

private lemma closure_I_mem_fieldsOfDefinition_gaussianQuintic :
    Subfield.closure {I} ∈ gaussianQuintic.projModel.fieldsOfDefinition ℂ := by
  have hI : I ∈ Subfield.closure {I} := Subfield.mem_closure_of_mem rfl
  refine gaussianQuintic.mem_fieldsOfDefinition_projModel_iff_exists_map_eq.mpr
    ⟨4 * (X * (X - 1) * (X + 2) * (X ^ 2 - 2 * C ⟨I, hI⟩)), 1, 0, 0, 1, 1, by simp, one_ne_zero,
      Eq.trans ?_ (binaryComp_one_zero_zero_one gaussianQuintic.simplified.natDegree_f_le).symm⟩
  simp [simplifiedPolynomial, gaussianQuintic, Subfield.algebraMap_ofSubfield]

/-- The substitution `x = (wX + wi) / (X - i)` for `w² = -2` turns the sextic form of the curve into
a multiple of a form with coefficients in `ℚ(w)`. -/
private lemma binaryComp_prod_forms (hw : w ^ 2 = -2) :
    (∏ i, (C (formX i) * X + C (formZ i))).binaryComp 6 w (w * I) 1 (-I) = C (4 * (1 + I)) *
        ((X ^ 2 + 1) * (X ^ 2 + 2 * X - 1) * ((1 + 2 * C w) * X ^ 2 + (1 - 2 * C w))) := by
  rw [binaryComp_prod _ fun i ↦ by compute_degree]
  simp only [binaryComp_C_mul_X_add_C]
  refine Polynomial.funext fun x ↦ ?_
  simp [Fin.prod_univ_six, formX, formZ]
  grind [I_sq]

private lemma sqrt_two_mul_I_sq : (√2 * I) ^ 2 = -2 := by
  rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat, mul_neg_one]

private lemma closure_sqrt_two_mul_I_mem_fieldsOfDefinition_gaussianQuintic :
    Subfield.closure {√2 * I} ∈ gaussianQuintic.projModel.fieldsOfDefinition ℂ := by
  have hw : √2 * I ∈ Subfield.closure {√2 * I} := Subfield.mem_closure_of_mem rfl
  refine gaussianQuintic.mem_fieldsOfDefinition_projModel_iff_exists_map_eq.mpr
    ⟨(X ^ 2 + 1) * (X ^ 2 + 2 * X - 1) * ((1 + 2 * C ⟨_, hw⟩) * X ^ 2 + (1 - 2 * C ⟨_, hw⟩)),
      √2 * I, √2 * I * I, 1, -I, 4 * (4 * (1 + I)), by simp [Complex.ext_iff],
      by simp [Complex.ext_iff], ?_⟩
  rw [simplifiedPolynomial_gaussianQuintic, binaryComp_C_mul,
    binaryComp_prod_forms sqrt_two_mul_I_sq, ← mul_assoc (C 4), ← C_mul]
  simp [Subfield.algebraMap_ofSubfield]

/-- If `l ∏ⱼ (xⱼ(aX + bZ) + zⱼ(cX + dZ))` has real coefficients for some `l ≠ 0`, then the
antiholomorphic map `x ↦ (nx̄ + u) / (vx̄ + n̄)`, with `n = ad̄ - bc̄`, `u = bā - ab̄` and
`v = cd̄ - dc̄`, maps each root `[-zⱼ:xⱼ]` of `∏ⱼ (xⱼX + zⱼZ)` to a root. -/
private lemma exists_mul_eq_of_map_conj_eq {m : ℕ} {l a b c d : ℂ} (hl : l ≠ 0) {x z : Fin m → ℂ}
    (h : (C l * (∏ i, (C (x i) * X + C (z i))).binaryComp m a b c d).map conj =
      C l * (∏ i, (C (x i) * X + C (z i))).binaryComp m a b c d) (j : Fin m) :
    letI n : ℂ := a * conj d - b * conj c
    ∃ i, x i * (n * conj (z j) - (b * conj a - a * conj b) * conj (x j)) =
      z i * (conj n * conj (x j) - (c * conj d - d * conj c) * conj (z j)) := by
  let α (i : Fin m) : ℂ := x i * a + z i * c
  let β (i : Fin m) : ℂ := x i * b + z i * d
  have hd (s t : ℂ) : (C s * X + C t).natDegree ≤ 1 := by
    compute_degree
  have hb : (∏ i, (C (x i) * X + C (z i))).binaryComp m a b c d = ∏ i, (C (α i) * X + C (β i)) := by
    rw [binaryComp_prod _ fun i ↦ hd _ _]
    simp [binaryComp_C_mul_X_add_C, α, β]
  have hs (s t : ℂ) : (C l * ∏ i, (C (α i) * X + C (β i))).binaryComp m 0 s 0 t =
      C (l * ∏ i, (α i * s + β i * t)) := by
    rw [binaryComp_C_mul, binaryComp_prod _ fun i ↦ hd _ _]
    simp [binaryComp_C_mul_X_add_C]
  rw [hb] at h
  have h₀ : l * ∏ i, (α i * conj (β j) + β i * conj (-α j)) = 0 := by
    rw [← C_eq_zero, ← hs, ← h, ← map_zero conj, ← binaryComp_map, hs,
      Finset.prod_eq_zero (Finset.mem_univ j) (by ring1), mul_zero, C_0, Polynomial.map_zero]
  rcases Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp h₀).resolve_left hl) with ⟨i, -, hi⟩
  refine ⟨i, sub_eq_zero.mp <| .trans ?_ hi⟩
  simp [α, β]
  ring1

private lemma not_forall_exists_formX_mul_eq {n u v : ℂ} (hu : u.re = 0) (hv : v.re = 0)
    (h : 0 < normSq n + u.im * v.im) : ¬∀ j, ∃ i,
      formX i * (n * conj (formZ j) - u * conj (formX j)) =
        formZ i * (conj n * conj (formX j) - v * conj (formZ j)) := by
  intro hN
  rw [normSq_apply] at h
  have hD : n.re * n.re + n.im * n.im + u.im * v.im ≠ 0 := h.ne'
  have h₀ (hs : n.re = 0) (ht : n.im = 0) (huv : u.im = -2 * v.im) : False := by
    rw [hs, ht, huv] at h
    linarith [sq_nonneg v.im]
  simp [formX, formZ, Fin.exists_fin_succ, Fin.forall_fin_succ, Complex.ext_iff] at hN
  grind

/-- **The curve `y² = x(x - 1)(x + 2)(x² - 2i)` is not defined over `ℝ`**, hence not over any
subfield of `ℝ`. -/
lemma fieldRange_ofRealHom_notMem_fieldsOfDefinition_gaussianQuintic :
    ofRealHom.fieldRange ∉ gaussianQuintic.projModel.fieldsOfDefinition ℂ := by
  rw [gaussianQuintic.mem_fieldsOfDefinition_projModel_iff_exists_map_eq]
  rintro ⟨p, a, b, c, d, r, hdet, hr, h⟩
  have hp : (p.map (algebraMap _ ℂ)).map conj = p.map (algebraMap _ ℂ) := by
    ext n
    rcases (p.coeff n).2 with ⟨x, hx⟩
    simp [Subfield.algebraMap_ofSubfield, ← hx]
  have hF : p.map (algebraMap _ ℂ) =
      C (r⁻¹ * 4) * (∏ i, (C (formX i) * X + C (formZ i))).binaryComp 6 a b c d := by
    rw [C_mul, mul_assoc, ← binaryComp_C_mul, ← simplifiedPolynomial_gaussianQuintic, ← h,
      ← mul_assoc, ← C_mul, inv_mul_cancel₀ hr, C_1, one_mul]
  rw [hF] at hp
  exact not_forall_exists_formX_mul_eq (by simp; ring1) (by simp; ring1)
    ((normSq_pos.mpr hdet).trans_eq (by simp [normSq_apply]; ring1))
    (exists_mul_eq_of_map_conj_eq (by simp [hr]) hp)

private lemma exists_eq_add_mul_of_mem_closure {z : ℂ} (hr : r < 0) (hw : w ^ 2 = r)
    (hz : z ∈ Subfield.closure {w}) : ∃ p q : ℚ, z = p + q * w := by
  have : Fact (¬IsSquare r) := ⟨fun h ↦ hr.not_ge h.nonneg⟩
  let φ : QuadraticAlgebra ℚ r 0 →ₐ[ℚ] ℂ := QuadraticAlgebra.lift ⟨w, by simp [← hw, sq]⟩
  have hφ : Subfield.closure {w} ≤ φ.toRingHom.fieldRange :=
    Subfield.closure_le.mpr <| Set.singleton_subset_iff.mpr ⟨QuadraticAlgebra.omega, by simp [φ]⟩
  rcases hφ hz with ⟨y, rfl⟩
  exact ⟨y.re, y.im, by simp [φ, Algebra.smul_def]⟩

/-- An imaginary quadratic field over which the curve is defined is a minimal field of definition,
since its proper subfields lie in `ℝ`. -/
private lemma isMinimalFieldOfDefinition_gaussianQuintic_closure (hr : r < 0) (hw : w ^ 2 = r)
    (h : Subfield.closure {w} ∈ gaussianQuintic.projModel.fieldsOfDefinition ℂ) :
    gaussianQuintic.projModel.IsMinimalFieldOfDefinition ℂ (Subfield.closure {w}) := by
  refine ⟨h, fun k₀ hk₀ hle ↦ Subfield.closure_le.mpr <| Set.singleton_subset_iff.mpr ?_⟩
  rcases not_le_iff_exists_mem_notMem.mp fun h ↦
    fieldRange_ofRealHom_notMem_fieldsOfDefinition_gaussianQuintic <|
      isUpperSet_fieldsOfDefinition h hk₀ with ⟨z, hz, hz'⟩
  rcases exists_eq_add_mul_of_mem_closure hr hw (hle hz) with ⟨p, q, rfl⟩
  have hq : (q : ℂ) ≠ 0 := by
    intro hq
    exact hz' ⟨p, by simp [hq]⟩
  rw [← mul_div_cancel_left₀ w hq, ← add_sub_cancel_left (p : ℂ) (q * w)]
  exact div_mem (sub_mem hz (SubfieldClass.ratCast_mem k₀ p)) (SubfieldClass.ratCast_mem k₀ q)

/-- **`ℚ(i)` is a minimal field of definition of the genus 2 curve `y² = x(x - 1)(x + 2)(x² - 2i)`
over `ℂ`** (LMFDB `ag.minimal_field`). -/
lemma isMinimalFieldOfDefinition_gaussianQuintic_closure_I :
    gaussianQuintic.projModel.IsMinimalFieldOfDefinition ℂ (Subfield.closure {I}) :=
  isMinimalFieldOfDefinition_gaussianQuintic_closure neg_one_lt_zero (by simp)
    closure_I_mem_fieldsOfDefinition_gaussianQuintic

/-- **`ℚ(√-2)` is a minimal field of definition of the genus 2 curve `y² = x(x - 1)(x + 2)(x² - 2i)`
over `ℂ`** (LMFDB `ag.minimal_field`). -/
lemma isMinimalFieldOfDefinition_gaussianQuintic_closure_sqrt_two_mul_I :
    gaussianQuintic.projModel.IsMinimalFieldOfDefinition ℂ (Subfield.closure {√2 * I}) :=
  isMinimalFieldOfDefinition_gaussianQuintic_closure (neg_lt_zero.mpr two_pos)
    (by simp [sqrt_two_mul_I_sq]) closure_sqrt_two_mul_I_mem_fieldsOfDefinition_gaussianQuintic

private lemma closure_I_ne_closure_sqrt_two_mul_I :
    Subfield.closure {I} ≠ Subfield.closure {√2 * I} := by
  intro h
  have hI : I ∈ Subfield.closure {√2 * I} := h ▸ Subfield.mem_closure_of_mem rfl
  rcases exists_eq_add_mul_of_mem_closure (neg_lt_zero.mpr two_pos)
    (by simp [sqrt_two_mul_I_sq]) hI with ⟨p, q, hpq⟩
  have h1 : q * √2 = 1 := by
    simpa using congr_arg im hpq.symm
  have hq : q ≠ 0 := by
    rintro rfl
    simp at h1
  exact (irrational_sqrt_two.ratCast_mul hq).ne_one h1

/-- **A curve of genus two may have more than one minimal field of definition** (LMFDB
`ag.minimal_field`: "an algebraic variety may have more than one minimal field of definition; … it
does occur for curves of genus 2"): the minimal fields of definition of the genus 2 curve
`y² = x(x - 1)(x + 2)(x² - 2i)` over `ℂ` include `ℚ(i)` and `ℚ(√-2)`, which are different. -/
lemma nontrivial_setOfPred_isMinimalFieldOfDefinition_gaussianQuintic :
    {k₀ | gaussianQuintic.projModel.IsMinimalFieldOfDefinition ℂ k₀}.Nontrivial :=
  ⟨_, isMinimalFieldOfDefinition_gaussianQuintic_closure_I, _,
    isMinimalFieldOfDefinition_gaussianQuintic_closure_sqrt_two_mul_I,
    closure_I_ne_closure_sqrt_two_mul_I⟩

end GenusTwoCurve
