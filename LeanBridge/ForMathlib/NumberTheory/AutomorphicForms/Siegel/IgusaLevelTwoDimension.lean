import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IgusaLevelTwoStructureTheorem

/-!
# The dimensions of the spaces of Siegel modular forms of even weight on `Γ[2]`

This file proves that the Siegel modular forms of weight `2d` on the principal congruence subgroup
`Γ[2]` of `Sp(4, ℤ)` form a space of dimension `C(d + 4, 4) - C(d, 4)`, the number of monomials of
degree `d` in five variables less the number of those of degree `d - 4`. They are the homogeneous
polynomials of degree `d` in the fourth powers `x₁, …, x₅` of theta constants.

The proof is Igusa's induction on the order of vanishing along the diagonal `z = 0`, by
rank–nullity. Let `M^ν` be the forms of weight `k` whose Taylor coefficients `f_i` along the
diagonal vanish for `i < ν`. If `ν = 2r + 4s` with `r ∈ {0, 1}` and `k = 2j + 4r + 2s`, then
`f_ν / (η(τ)¹² η(ω)¹²)^(r + s)` maps `M^ν` onto the span of the `(j + 1)²` Segre monomials
`θ₃⁴(τ)^a θ₄⁴(τ)^(j - a) θ₃⁴(ω)^b θ₄⁴(ω)^(j - b)`, with kernel `M^(ν + 1)`. It lands in this span by
the structure of the leading Taylor coefficient, and it is onto because of the products of
`G^r x₁₀^s`, for the minor `G = x₁x₄ - x₂x₃`, with the monomials in `x₁, …, x₄`. The Segre monomials
are linearly independent, since `θ₃⁴ / θ₄⁴` tends to 1 at `i∞` without taking the value 1. The other
rows vanish, by parity or because `k + ν < 6(r + s)`. So if `k = 2(i + m)`, then
`dim M^(4i) = dim M^(4i + 4) + (m + 1)² + (m - 1)²`, where `(m - 1)²` is read as 0 if `m = 0`, and
the dimension follows by induction on `m`, as `M^ν = 0` once `ν > 2k`. The homogeneous polynomials
of degree `d` give all the forms of weight `2d`, by the structure theorem, as forms of different
weights are linearly independent.

## Main results

* `SiegelUpperHalfSpace.IgusaLevelTwo.finrank_scalarModularForms_two_mul`: the forms of weight `2d`
  on `Γ[2]` form a space of dimension `C(d + 4, 4) - C(d, 4)`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.finrank_scalarModularForms_two`: the forms of weight 2 on
  `Γ[2]` form a space of dimension 5.
* `SiegelUpperHalfSpace.IgusaLevelTwo.map_homogeneousSubmodule_aeval`: the forms of weight `2d` on
  `Γ[2]` are the homogeneous polynomials of degree `d` in `x₁, …, x₅`.

## References

* J.-I. Igusa, *On Siegel modular forms of genus two (II)*, Amer. J. Math. 86 (1964), 392–412.
-/

open Filter Module Real Topology UpperHalfPlane TauCeti

open MvPolynomial (X aeval)

open scoped ModularForm

variable {k : ℤ} {ν ν' i m j r s n d : ℕ} {st : Fin (j + 1) × Fin (j + 1)}

namespace SiegelUpperHalfSpace.IgusaLevelTwo

/-! ### The independence of the Segre monomials -/

/-- A vanishing combination of the functions `θ₃⁴(τ)^s θ₄⁴(τ)^(j - s)` for `s ≤ j` is trivial, as
`θ₃⁴ / θ₄⁴` takes infinitely many values. -/
private lemma eq_zero_of_sum_pow_mul_pow (a : Fin (j + 1) → ℂ) (ha : ∀ τ : ℍ,
    ∑ s, a s * ((jacobiTheta τ ^ 4) ^ (s : ℕ) * (jacobiThetaFour 0 τ ^ 4) ^ (j - s : ℕ)) = 0)
    (t : Fin (j + 1)) : a t = 0 := by
  have hc (τ : ℍ) : jacobiThetaFour 0 τ ^ 4 ≠ 0 :=
    pow_ne_zero 4 (jacobiThetaFour_zero_ne_zero τ.im_pos)
  have hθ : Tendsto (fun τ : ℍ ↦ jacobiTheta τ ^ 4) atImInfty (𝓝 1) := by
    simpa using (tendsto_jacobiTheta_comap_im_atTop.comp tendsto_coe_atImInfty).pow 4
  have h₄ : Tendsto (fun τ : ℍ ↦ jacobiThetaFour 0 τ ^ 4) atImInfty (𝓝 1) := by
    simpa [Ibukiyama.jacobiThetaFour_pow_four] using (tendsto_const_nhds.sub
      (ModularForm.tendsto_modularLambda.comp tendsto_coe_atImInfty)).mul hθ
  have hq : Tendsto (fun τ : ℍ ↦ jacobiTheta τ ^ 4 / jacobiThetaFour 0 τ ^ 4) atImInfty (𝓝 1) :=
    div_one (1 : ℂ) ▸ hθ.div h₄ one_ne_zero
  have hq₁ (τ : ℍ) : jacobiTheta τ ^ 4 / jacobiThetaFour 0 τ ^ 4 ≠ 1 := fun h ↦ by
    rw [div_eq_one_iff_eq (hc τ), Ibukiyama.jacobiThetaFour_pow_four] at h
    have h' : ModularForm.modularLambda τ * jacobiTheta τ ^ 4 = 0 := by
      linear_combination h
    exact pow_ne_zero 4 (jacobiTheta_ne_zero τ.im_pos)
      ((mul_eq_zero.mp h').resolve_left (ModularForm.modularLambda_ne_zero τ.im_pos))
  have hinf : (Set.range fun τ : ℍ ↦ jacobiTheta τ ^ 4 / jacobiThetaFour 0 τ ^ 4).Infinite :=
    fun h ↦ (h.isClosed.mem_of_tendsto hq (Eventually.of_forall Set.mem_range_self)).elim hq₁
  let A : Polynomial ℂ := ∑ s : Fin (j + 1), Polynomial.C (a s) * Polynomial.X ^ (s : ℕ)
  have hA : A = 0 := by
    refine A.eq_zero_of_infinite_isRoot (hinf.mono ?_)
    rintro _ ⟨τ, rfl⟩
    have h : A.eval (jacobiTheta τ ^ 4 / jacobiThetaFour 0 τ ^ 4) * (jacobiThetaFour 0 τ ^ 4) ^ j =
        ∑ s, a s * ((jacobiTheta τ ^ 4) ^ (s : ℕ) * (jacobiThetaFour 0 τ ^ 4) ^ (j - s : ℕ)) := by
      simp only [A, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← pow_mul_pow_sub _ (Nat.lt_succ_iff.mp s.2), mul_assoc, ← mul_assoc (_ ^ (s : ℕ)),
        ← mul_pow, div_mul_cancel₀ _ (hc τ)]
    exact (mul_eq_zero.mp (h.trans (ha τ))).resolve_right (pow_ne_zero j (hc τ))
  simpa [A, Fin.val_inj] using congrArg (fun P : Polynomial ℂ ↦ P.coeff t) hA

variable (j) in
/-- The `(j + 1)²` Segre monomials `θ₃⁴(τ)^s θ₄⁴(τ)^(j - s) θ₃⁴(ω)^t θ₄⁴(ω)^(j - t)` for `s, t ≤ j`
are linearly independent. -/
lemma linearIndependent_segre : LinearIndependent ℂ (fun st : Fin (j + 1) × Fin (j + 1) ↦
    fun τ ω : ℍ ↦ (jacobiTheta τ ^ 4) ^ (st.1 : ℕ) * (jacobiThetaFour 0 τ ^ 4) ^ (j - st.1 : ℕ) *
      ((jacobiTheta ω ^ 4) ^ (st.2 : ℕ) * (jacobiThetaFour 0 ω ^ 4) ^ (j - st.2 : ℕ))) :=
  Fintype.linearIndependent_iff.mpr fun a ha st ↦ eq_zero_of_sum_pow_mul_pow (fun s ↦ a (s, st.2))
    (fun τ ↦ eq_zero_of_sum_pow_mul_pow (fun t ↦ ∑ s, a (s, t) * ((jacobiTheta τ ^ 4) ^ (s : ℕ) *
      (jacobiThetaFour 0 τ ^ 4) ^ (j - s : ℕ))) (fun ω ↦ by
        simpa [Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc] using congr_fun₂ ha τ ω)
      st.2) st.1

variable (j st) in
/-- The Segre monomials `θ₃⁴(τ)^s θ₄⁴(τ)^(j - s) θ₃⁴(ω)^t θ₄⁴(ω)^(j - t)` for `s, t ≤ j`. -/
private noncomputable def segreMonomial : ℍ → ℍ → ℂ :=
  fun τ ω ↦ (jacobiTheta τ ^ 4) ^ (st.1 : ℕ) * (jacobiThetaFour 0 τ ^ 4) ^ (j - st.1 : ℕ) *
    ((jacobiTheta ω ^ 4) ^ (st.2 : ℕ) * (jacobiThetaFour 0 ω ^ 4) ^ (j - st.2 : ℕ))

/-- A homogeneous polynomial of degree `j` in the Segre products is a combination of the Segre
monomials. -/
private lemma aeval_mem_span_segreMonomial {P : MvPolynomial (Fin 4) ℂ} (hP : P.IsHomogeneous j) :
    (fun τ ω ↦ aeval (segre τ ω) P) ∈ Submodule.span ℂ (Set.range (segreMonomial j)) := by
  let Ψ : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] ℍ → ℍ → ℂ :=
    LinearMap.pi fun τ ↦ LinearMap.pi fun ω ↦ (aeval (segre τ ω)).toLinearMap
  refine (?_ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ j ≤
    (Submodule.span ℂ (Set.range (segreMonomial j))).comap Ψ) hP
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨d, hd, rfl⟩
  have hd' : d 0 + d 1 + d 2 + d 3 = j := by
    simpa [Finsupp.degree_eq_sum, Fin.sum_univ_four] using hd
  have h₁ : j - (d 0 + d 1) = d 2 + d 3 := by omega
  have h₂ : j - (d 0 + d 2) = d 1 + d 3 := by omega
  refine Submodule.subset_span ⟨(⟨d 0 + d 1, by omega⟩, ⟨d 0 + d 2, by omega⟩), ?_⟩
  ext τ ω
  simp [Ψ, segreMonomial, MvPolynomial.single_eq_monomial, MvPolynomial.eval_monomial,
    Fin.prod_univ_four, segre, h₁, h₂]
  ring1

variable (st) in
/-- Each Segre monomial is a homogeneous polynomial of degree `j` in the Segre products. -/
private lemma exists_aeval_eq_segreMonomial : ∃ P : MvPolynomial (Fin 4) ℂ, P.IsHomogeneous j ∧
    (fun τ ω ↦ aeval (segre τ ω) P) = segreMonomial j st := by
  rcases st with ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
  have key (a b c e : ℕ) (h₀ : a + b + c + e = j) (h₁ : s = a + b) (h₂ : t = a + c)
      (h₃ : j - s = c + e) (h₄ : j - t = b + e) : ∃ P : MvPolynomial (Fin 4) ℂ, P.IsHomogeneous j ∧
        (fun τ ω ↦ aeval (segre τ ω) P) = segreMonomial j (⟨s, hs⟩, ⟨t, ht⟩) := by
    refine ⟨X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ e, h₀ ▸ (((MvPolynomial.isHomogeneous_X_pow 0 a).mul
      (MvPolynomial.isHomogeneous_X_pow 1 b)).mul (MvPolynomial.isHomogeneous_X_pow 2 c)).mul
      (MvPolynomial.isHomogeneous_X_pow 3 e), ?_⟩
    ext τ ω
    simp only [segreMonomial, h₃, h₄]
    simp [segre, h₁, h₂]
    ring1
  exact key (min s t) (s - min s t) (t - min s t) (j - max s t) (by omega) (by omega) (by omega)
    (by omega) (by omega)

/-! ### Finite dimensionality -/

variable (k) in
/-- The forms of weight `k` on `Γ[2]` form a finite-dimensional space. -/
lemma finiteDimensional_scalarModularForms : FiniteDimensional ℂ (scalarModularForms k principal) :=
  finiteDimensional_modularForms (Fintype.card_fin 2).ge
    (isHolomorphicRep_of_isRationalRep (isRationalRep_detPowerRep k))
    (SymplecticGroup.isArithmetic_map_of_finiteIndex (SymplecticGroup.Gamma (Fin 2) 2))

/-! ### The filtration by the order of vanishing along the diagonal -/

variable (k ν) in
/-- The forms of weight `k` on `Γ[2]` whose Taylor coefficients `f_i` along the diagonal vanish for
`i < ν`. -/
private def filtration : Submodule ℂ (SiegelUpperHalfSpace (Fin 2) → ℂ) where
  carrier := {F | F ∈ scalarModularForms k principal ∧ ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0}
  add_mem' hF hG := ⟨add_mem hF.1 hG.1, fun i hi τ ω ↦ by
    rw [taylorCoeff_add hF.1.1 hG.1.1, hF.2 i hi τ ω, hG.2 i hi τ ω, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun i _ τ ω ↦ by
    simpa using taylorCoeff_const_smul (F := 0) 0⟩
  smul_mem' c F hF := ⟨Submodule.smul_mem _ c hF.1, fun i hi τ ω ↦ by
    rw [taylorCoeff_const_smul, hF.2 i hi τ ω, mul_zero]⟩

/-- The first step of the filtration is the space of all forms of weight `k`. -/
private lemma filtration_zero : filtration k 0 = scalarModularForms k principal :=
  Submodule.ext fun _ ↦ and_iff_left nofun

/-- The filtration decreases. -/
private lemma filtration_succ_le : filtration k (ν + 1) ≤ filtration k ν :=
  fun _ hF ↦ ⟨hF.1, fun i hi ↦ hF.2 i (Nat.lt_succ_of_lt hi)⟩

/-- The filtration vanishes beyond twice the weight. -/
private lemma filtration_eq_bot (h : 2 * k < ν) : filtration k ν = ⊥ :=
  eq_bot_iff.mpr fun _ hF ↦ (Submodule.mem_bot ℂ).mpr (eq_zero_of_two_mul_lt hF.1 hF.2 h)

/-- The filtration does not change at a row where the Taylor coefficients vanish. -/
private lemma filtration_eq (hν : ν' = ν + 1)
    (h : ∀ F ∈ filtration k ν, ∀ τ ω, taylorCoeff F ν τ ω = 0) : filtration k ν' = filtration k ν :=
  hν ▸ le_antisymm filtration_succ_le fun F hF ↦ ⟨hF.1, Nat.forall_lt_succ_right.mpr ⟨hF.2, h F hF⟩⟩

variable (n) in
/-- `(η(τ)¹² η(ω)¹²)ⁿ ≠ 0`. -/
private lemma eta_pow_ne_zero (τ ω : ℍ) : (η τ ^ 12 * η ω ^ 12) ^ n ≠ 0 :=
  pow_ne_zero n (mul_ne_zero (pow_ne_zero 12 (ModularForm.eta_ne_zero τ.im_pos))
    (pow_ne_zero 12 (ModularForm.eta_ne_zero ω.im_pos)))

variable (k ν n) in
/-- The leading Taylor coefficient `f_ν / (η(τ)¹² η(ω)¹²)ⁿ` on the forms with `f_i = 0` for `i < ν`.
-/
private noncomputable def leadingMap : filtration k ν →ₗ[ℂ] ℍ → ℍ → ℂ where
  toFun F τ ω := taylorCoeff F ν τ ω / (η τ ^ 12 * η ω ^ 12) ^ n
  map_add' F G := funext₂ fun _ _ ↦ by simp [taylorCoeff_add F.2.1.1 G.2.1.1, add_div]
  map_smul' c F := funext₂ fun _ _ ↦ by simp [taylorCoeff_const_smul, mul_div_assoc]

variable (n) in
/-- The kernel of the leading Taylor coefficient is the next step of the filtration. -/
private lemma ker_leadingMap :
    (leadingMap k ν n).ker = (filtration k (ν + 1)).comap (filtration k ν).subtype := by
  ext F
  simp only [Submodule.mem_comap, Submodule.coe_subtype]
  refine ⟨fun h ↦ ⟨F.2.1, Nat.forall_lt_succ_right.mpr ⟨F.2.2, fun τ ω ↦ ?_⟩⟩, fun h ↦ ?_⟩
  · exact (div_eq_zero_iff.mp (congr_fun₂ h τ ω)).resolve_right (eta_pow_ne_zero n τ ω)
  · exact funext₂ fun τ ω ↦ by simp [leadingMap, h.2 ν (lt_add_one ν) τ ω]

/-- At the row `ν = 2r + 4s`, for `r < 2` and `k = 2j + 4r + 2s`, the leading Taylor coefficient
maps onto the span of the Segre monomials. -/
private lemma range_leadingMap (hr : r < 2) (hν : ν = r * 2 + s * 4)
    (hk : k = 2 * j + (r * 4 + s * 2)) :
    (leadingMap k ν (r + s)).range = Submodule.span ℂ (Set.range (segreMonomial j)) := by
  subst hν
  have hk₂ : Even k := ⟨j + r * 2 + s, by omega⟩
  have hn : r + s = if Even k then (r * 2 + s * 4 + 3) / 4 else (r * 2 + s * 4 + 6) / 4 := by
    rw [ite_eq_left hk₂]
    omega
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨F, rfl⟩
    rcases exists_taylorCoeff_eq_pow_mul_aeval F.2.1 F.2.2 hn (j := j) (by omega) with ⟨P, hP, hPF⟩
    have h : leadingMap k (r * 2 + s * 4) (r + s) F = fun τ ω ↦ aeval (segre τ ω) P :=
      funext₂ fun τ ω ↦ by simp [leadingMap, hPF, mul_div_cancel_left₀ _ (eta_pow_ne_zero _ τ ω)]
    exact h ▸ aeval_mem_span_segreMonomial hP
  · rintro _ ⟨st, rfl⟩
    rcases exists_aeval_eq_segreMonomial st with ⟨P, hP, hPs⟩
    rcases exists_taylorCoeff_two_minor with ⟨c, hc, hG⟩
    have hE : minor ^ r * x 9 ^ s ∈ scalarModularForms (r * 4 + s * 2) principal :=
      minor_pow_mul_x_nine_pow_mem_scalarModularForms r s
    have hQE : aeval (fun i : Fin 4 ↦ x (Fin.castLE (by norm_num) i)) P * (minor ^ r * x 9 ^ s) ∈
        scalarModularForms k principal := by
      simpa [hk, mul_one (1 : principal →* ℂˣ)] using
        mul_mem_modularForms (aeval_mem_scalarModularForms hP) hE
    refine ⟨⟨(c ^ r * (16 * π ^ 4 : ℂ) ^ s)⁻¹ • _, Submodule.smul_mem _ _ hQE, fun i hi τ ω ↦ ?_⟩,
      funext₂ fun τ ω ↦ ?_⟩
    · rw [taylorCoeff_const_smul, taylorCoeff_mul_eq_zero_of_lt_add (p := 0)
        (aeval_mem_scalarModularForms hP).1 hE.1 nofun
        (fun m hm ↦ taylorCoeff_minor_pow_mul_x_nine_pow_of_lt r s m hm τ ω) (by omega), mul_zero]
    · simp only [leadingMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [taylorCoeff_const_smul, ← zero_add (r * 2 + s * 4), taylorCoeff_mul_add_eq_mul (p := 0)
        (aeval_mem_scalarModularForms hP).1 hE.1 nofun
        fun m hm ↦ taylorCoeff_minor_pow_mul_x_nine_pow_of_lt r s m hm τ ω, taylorCoeff_zero_aeval,
        taylorCoeff_minor_pow_mul_x_nine_pow r s (hG τ ω), ← congr_fun₂ hPs τ ω]
      field_simp [eta_pow_ne_zero (r + s) τ ω]

/-- At the row `ν = 2r + 4s`, for `r < 2` and `k = 2j + 4r + 2s`, the filtration drops by `(j + 1)²`
dimensions. -/
private lemma finrank_filtration_eq_add (hr : r < 2) (hν : ν = r * 2 + s * 4)
    (hk : k = 2 * j + (r * 4 + s * 2)) :
    finrank ℂ (filtration k ν) = finrank ℂ (filtration k (ν + 1)) + (j + 1) ^ 2 := by
  have : FiniteDimensional ℂ (scalarModularForms k principal) :=
    finiteDimensional_scalarModularForms k
  have : FiniteDimensional ℂ (filtration k ν) := Submodule.finiteDimensional_of_le fun _ hF ↦ hF.1
  rw [← (leadingMap k ν (r + s)).finrank_range_add_finrank_ker, range_leadingMap hr hν hk,
    ker_leadingMap, (Submodule.comapSubtypeEquivOfLe filtration_succ_le).finrank_eq,
    finrank_span_eq_card (b := segreMonomial j) (linearIndependent_segre j), add_comm,
    Fintype.card_prod, Fintype.card_fin, sq]

/-- The filtration drops by `(m + 1)² + (m - 1)²` dimensions from `4i` to `4i + 4` in weight
`2(i + m)`. -/
private lemma finrank_filtration_four_mul (hk : k = 2 * (i + m)) :
    finrank ℂ (filtration k (4 * i)) = finrank ℂ (filtration k (4 * (i + 1))) +
      ((m + 1) ^ 2 + (m - 1) ^ 2) := by
  have h₀ : finrank ℂ (filtration k (4 * i)) = finrank ℂ (filtration k (4 * i + 1)) + (m + 1) ^ 2 :=
    finrank_filtration_eq_add (r := 0) (s := i) (by norm_num) (by ring1) (by omega)
  have h₁ : filtration k (4 * i + 2) = filtration k (4 * i + 1) := filtration_eq rfl
    fun F hF τ ω ↦ IgusaLevelTwo.taylorCoeff_eq_zero_of_odd hF.1 ⟨3 * i + m, by omega⟩
  have h₃ : filtration k (4 * (i + 1)) = filtration k (4 * i + 3) := filtration_eq (by ring1)
    fun F hF τ ω ↦ IgusaLevelTwo.taylorCoeff_eq_zero_of_odd hF.1 ⟨3 * i + m + 1, by omega⟩
  have h₂ : finrank ℂ (filtration k (4 * i + 2)) = finrank ℂ (filtration k (4 * i + 3)) +
      (m - 1) ^ 2 := by
    rcases lt_or_ge m 2 with hm | hm
    · rw [filtration_eq (ν := 4 * i + 2) rfl fun F hF τ ω ↦ taylorCoeff_eq_zero_of_lt hF.1 hF.2 rfl
        (by split_ifs <;> omega)]
      interval_cases m <;> rfl
    · have hm' : m - 2 + 1 = m - 1 := by omega
      rw [finrank_filtration_eq_add (r := 1) (s := i) (j := m - 2) (by norm_num) (by ring1)
        (by omega), hm']
  rw [h₀, ← h₁, h₂, ← h₃, add_right_comm, add_assoc]

variable (m) in
/-- The cubic identity `C(m + 4, 3) = C(m, 3) + (m + 2)² + m²`. -/
private lemma choose_three_add_four : (m + 4).choose 3 = m.choose 3 + (m + 2) ^ 2 + m ^ 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [Nat.choose_succ_succ'] at ih ⊢
    linear_combination ih

/-- The filtration has `C(m + 4, 4) - C(m, 4)` dimensions from `4i` on in weight `2(i + m)`. -/
private lemma finrank_filtration_add_choose (hk : k = 2 * (i + m)) :
    finrank ℂ (filtration k (4 * i)) + m.choose 4 = (m + 4).choose 4 := by
  induction m generalizing i with
  | zero =>
    rw [finrank_filtration_four_mul hk, filtration_eq_bot (by omega), finrank_bot]
    rfl
  | succ m ih =>
    have h : finrank ℂ (filtration k (4 * i)) = finrank ℂ (filtration k (4 * (i + 1))) +
        ((m + 2) ^ 2 + m ^ 2) :=
      finrank_filtration_four_mul hk
    linarith [ih (i := i + 1) (by omega), choose_three_add_four m, Nat.choose_succ_succ' m 3,
      Nat.choose_succ_succ' (m + 4) 3]

/-! ### The dimensions -/

variable (d) in
/-- **The dimension of the forms of weight `2d` on `Γ[2]`**: `C(d + 4, 4) - C(d, 4)`. -/
lemma finrank_scalarModularForms_two_mul :
    finrank ℂ (scalarModularForms (2 * d : ℕ) principal) = (d + 4).choose 4 - d.choose 4 :=
  filtration_zero ▸ Nat.eq_sub_of_add_eq (finrank_filtration_add_choose (i := 0) (by omega))

/-- **The dimension of the forms of weight 2 on `Γ[2]`**: 5. -/
lemma finrank_scalarModularForms_two : finrank ℂ (scalarModularForms 2 principal) = 5 :=
  finrank_scalarModularForms_two_mul 1

variable (d) in
/-- **The forms of weight `2d` on `Γ[2]` are the homogeneous polynomials of degree `d` in
`x₁, …, x₅`.** -/
lemma map_homogeneousSubmodule_aeval : (MvPolynomial.homogeneousSubmodule (Fin 5) ℂ d).map
    (aeval fun i : Fin 5 ↦ x (Fin.castLE (by norm_num) i)).toLinearMap =
      scalarModularForms (2 * d : ℕ) principal := by
  have : SetLike.GradedMonoid fun n : ℕ ↦ scalarModularForms (2 * n : ℕ) principal :=
    { one_mem := one_mem_modularForms
      mul_mem _ _ _ _ hf hg := by
        simpa [mul_add, mul_one (1 : principal →* ℂˣ)] using mul_mem_modularForms hf hg }
  have hle (n : ℕ) : (MvPolynomial.homogeneousSubmodule (Fin 5) ℂ n).map
      (aeval fun i : Fin 5 ↦ x (Fin.castLE (by norm_num) i)).toLinearMap ≤
        scalarModularForms (2 * n : ℕ) principal :=
    Submodule.map_le_iff_le_comap.mpr fun P (hP : P.IsHomogeneous n) ↦
      hP.aeval_mem (𝒜 := fun n : ℕ ↦ scalarModularForms (2 * n : ℕ) principal) fun _ ↦
        x_mem_scalarModularForms _
  refine le_antisymm (hle d) fun F hF ↦ ?_
  rcases (Algebra.adjoin_range_eq_range_aeval ℂ _).le
    (IgusaLevelTwo.mem_adjoin_of_even ⟨d, by omega⟩ hF) with ⟨P, rfl⟩
  refine ((SymplecticGroup.isArithmetic_map_of_finiteIndex _).iSupIndep_scalarModularForms.comp
    (mul_right_injective₀ two_ne_zero)).mem_of_mem_iSup hle hF ?_
  rw [← P.sum_homogeneousComponent, map_sum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i
    (Submodule.mem_map_of_mem (MvPolynomial.homogeneousComponent_isHomogeneous i P))

end SiegelUpperHalfSpace.IgusaLevelTwo
