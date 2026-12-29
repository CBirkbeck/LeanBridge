import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.NumberTheory.ModularForms.DirectSum
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Symmetric and antisymmetric families of modular forms of level one

A family `g τ ∈ M_w(SL(2, ℤ))`, for `τ` in the upper half-plane `ℍ`, is symmetric if
`g τ ω = g ω τ`, and antisymmetric if `g τ ω = -g ω τ`. This file shows that the symmetric families
are the polynomials in `E₄(τ) E₄(ω)`, `E₆(τ) E₆(ω)` and `Δ(τ) Δ(ω)`, and that the antisymmetric
families are their multiples by `E₄(τ)³ E₆(ω)² - E₆(τ)² E₄(ω)³`. The three products are
algebraically independent, so the polynomials are unique. If moreover `q ^ j` divides the
`q`-expansion of every `g τ`, then `(Δ(τ) Δ(ω)) ^ j` splits off.

Such families are the leading coefficients of the Taylor expansions of the Siegel modular forms of
degree `2` along the diagonal `diag(τ, ω)`, so this is a step of Igusa's theorem on the ring of
these forms (LMFDB `mf.siegel.family.sp4z`).

The space `M_w(SL(2, ℤ))` is finite-dimensional, so its linear forms are combinations of
evaluations, and for a linear form `φ` the function `φ(g τ) = ∑ c(σ) g τ σ = ± ∑ c(σ) g σ τ` is a
modular form in `τ`. In particular the constant coefficient `A(τ)` of `g τ` is a modular form, so it
is an isobaric polynomial `P(E₄, E₆)`. If `g` is symmetric, then `P(E₄(τ) E₄(ω), E₆(τ) E₆(ω))` is a
symmetric family with the same constant coefficients. The difference is `Δ(τ) Δ(ω)` times a
symmetric family of weight `w - 12`, and one concludes by induction on the weight. If `g` is
antisymmetric, then `A` is a cusp form `Δ Q(E₄, E₆)`, and `E₄³ - E₆² = 1728 Δ` is the constant
coefficient of `E₄(τ)³ E₆(ω)² - E₆(τ)² E₄(ω)³`.

## Main results

* `ModularForm.exists_forall_dual_eq_sum`: the linear forms on a finite-dimensional `M_w(Γ)` are
  combinations of evaluations at points of `ℍ`.
* `ModularForm.exists_forall_apply_eq_dual`: a linear form of the second variable of a family in two
  variables is a modular form in the first variable, on any `Γ` with `M_w(Γ)` finite-dimensional.
* `ModularForm.exists_forall_apply_eq_mul_of_rank_eq_one`: if `M_w(SL(2, ℤ))` is spanned by `f`,
  then a symmetric family of weight `w` is a multiple of `f(τ) f(ω)`.
* `ModularForm.exists_forall_apply_eq_aeval_mul`: for `P` weighted homogeneous of weight `w` for the
  weights `4, 6`, the function `P(a E₄, b E₆)` is a modular form of weight `w` with constant
  coefficient `P(a, b)`.
* `ModularForm.exists_forall_apply_eq_aeval_E₄_E₆`: a modular form of weight `w` on `SL(2, ℤ)` is an
  isobaric polynomial of weight `w` in `E₄` and `E₆`.
* `ModularForm.exists_forall_apply_eq_discriminant_pow_mul`: a modular form of weight `w` on
  `SL(2, ℤ)` whose `q`-expansion is divisible by `q ^ j` is `Δ ^ j` times one of weight `w - 12 j`.
* `ModularForm.eq_zero_of_X_pow_dvd_qExpansion`: a modular form of weight less than `12 j` on
  `SL(2, ℤ)` whose `q`-expansion is divisible by `q ^ j` vanishes.
* `ModularForm.exists_forall_apply_eq_mul_discriminant_pow_mul`: if the `q`-expansions of a
  symmetric or antisymmetric family of weight `w` are divisible by `q ^ j`, then `(Δ(τ) Δ(ω)) ^ j`
  splits off, leaving a family of weight `w - 12 j` with the same symmetry.
* `ModularForm.exists_forall_apply_eq_aeval_of_symm`: the structure of symmetric families.
* `ModularForm.exists_forall_apply_eq_aeval_of_antisymm`: the structure of antisymmetric families.
* `ModularForm.eq_zero_of_antisymm_of_lt`: an antisymmetric family of weight less than `12 j + 12`
  whose `q`-expansions are divisible by `q ^ j` vanishes.
* `ModularForm.eq_zero_of_forall_mul_aeval_eq_zero`: a polynomial `P` is zero if
  `(E₄(τ)³ E₆(ω)² - E₆(τ)² E₄(ω)³) P(E₄(τ) E₄(ω), E₆(τ) E₆(ω), Δ(τ) Δ(ω))` vanishes on `ℍ × ℍ`.
* `ModularForm.algebraicIndependent_E₄_E₆_discriminant_mul`: the functions `E₄(τ) E₄(ω)`,
  `E₆(τ) E₆(ω)` and `Δ(τ) Δ(ω)` on `ℍ × ℍ` are algebraically independent.

## References

* J. Igusa, *On Siegel modular forms of genus two*, Amer. J. Math. 84 (1962), 175–200.
-/

open EisensteinSeries Filter Module MvPolynomial Set UpperHalfPlane

open scoped MatrixGroups Topology

namespace ModularForm

variable {j : ℕ} {ε : ℂ} {w w' : ℤ} {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    [FiniteDimensional ℂ (ModularForm Γ w)] {F : ModularForm Γ w} {G : ℍ → ModularForm Γ w}
    {f : ModularForm 𝒮ℒ w} {g : ℍ → ModularForm 𝒮ℒ w}

/-! ### Linear forms of one of the two variables -/

/-- **The linear forms on a finite-dimensional `M_w(Γ)` are combinations of evaluations** at points
of `ℍ`. -/
lemma exists_forall_dual_eq_sum (φ : Dual ℂ (ModularForm Γ w)) :
    ∃ c : ℍ →₀ ℂ, ∀ f, φ f = c.sum fun τ a ↦ a * f τ := by
  have h : Submodule.span ℂ (range fun τ : ℍ ↦ (LinearMap.proj τ).comp (coeLinearMap Γ w)) = ⊤ :=
    Submodule.span_eq_top_of_ne_zero fun _ hf ↦ by
      rcases DFunLike.ne_iff.1 hf with ⟨τ, hτ⟩
      exact ⟨_, mem_range_self τ, hτ⟩
  rcases Finsupp.mem_span_range_iff_exists_finsupp.1 (h ▸ Submodule.mem_top : φ ∈ _) with ⟨c, rfl⟩
  exact ⟨c, fun _ ↦ by simp⟩

/-- **A linear form of one variable of a family in two variables**: if `G τ ω = G' ω τ` for families
of modular forms `G τ` and `G' ω` on `Γ`, then `φ (G τ)` is a modular form in `τ`, of the weight of
`G'`, for every linear form `φ`. -/
lemma exists_forall_apply_eq_dual {G' : ℍ → ModularForm Γ w'} (hg : ∀ τ ω, G τ ω = G' ω τ)
    (φ : Dual ℂ (ModularForm Γ w)) : ∃ f : ModularForm Γ w', ∀ τ, f τ = φ (G τ) := by
  rcases exists_forall_dual_eq_sum φ with ⟨c, hc⟩
  exact ⟨∑ σ ∈ c.support, c σ • G' σ, fun τ ↦ by simp [hc, hg, Finsupp.sum]⟩

/-- For an antisymmetric family, the modular form `φ (G τ)` is in the kernel of `φ`. -/
lemma dual_eq_zero_of_antisymm (hg : ∀ τ ω, G τ ω = -G ω τ) {φ : Dual ℂ (ModularForm Γ w)}
    (hf : ∀ τ, F τ = φ (G τ)) : φ F = 0 := by
  rcases exists_forall_dual_eq_sum φ with ⟨c, hc⟩
  have h : φ F = ∑ τ ∈ c.support, ∑ ω ∈ c.support, c τ * (c ω * G τ ω) := by
    simp [hc, hf, Finsupp.sum, Finset.mul_sum]
  refine self_eq_neg.1 <| h.trans <| Finset.sum_comm.trans ?_
  simp only [h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [hg ω τ]
  ring1

/-- **Symmetric families in a space of dimension `1`**: if `M_w(SL(2, ℤ))` is spanned by `f`, then a
symmetric family of weight `w` is a multiple of `f(τ) f(ω)`. -/
lemma exists_forall_apply_eq_mul_of_rank_eq_one (hf : f ≠ 0)
    (h : Module.rank ℂ (ModularForm 𝒮ℒ w) = 1) (hg : ∀ τ ω, g τ ω = g ω τ) :
    ∃ c : ℂ, ∀ τ ω, g τ ω = c * (f τ * f ω) := by
  rcases DFunLike.ne_iff.1 hf with ⟨σ, hσ⟩
  have hσ' : f σ ≠ 0 := hσ
  choose a ha using fun τ ↦
    (finrank_eq_one_iff_of_ne_zero' f hf).1 (rank_eq_one_iff_finrank_eq_one.1 h) (g τ)
  have ha' (τ ω : ℍ) : g τ ω = a τ * f ω := (DFunLike.congr_fun (ha τ) ω).symm
  have h₁ (τ : ℍ) : a τ * f σ = a σ * f τ := by
    rw [← ha', hg, ha']
  refine ⟨a σ / f σ, fun τ ω ↦ ?_⟩
  rw [ha', eq_div_of_mul_eq hσ' (h₁ τ)]
  ring1

/-! ### The constant coefficient -/

variable (w) in
/-- The constant coefficient of the `q`-expansion, as a linear form on `M_w(SL(2, ℤ))`. -/
private noncomputable def constCoeff : Dual ℂ (ModularForm 𝒮ℒ w) where
  toFun f := (qExpansion 1 f).coeff 0
  map_add' f g := by
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL, map_add]
  map_smul' c f := by
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, map_smul,
      RingHom.id_apply]

private lemma constCoeff_eq_of_tendsto {a : ℂ} (hf : Tendsto f atImInfty (𝓝 a)) :
    constCoeff w f = a :=
  tendsto_nhds_unique (ModularFormClass.tendsto_atImInfty f one_pos one_mem_strictPeriods_SL) hf

variable (f) in
private lemma constCoeff_mul (h : ModularForm 𝒮ℒ w') :
    constCoeff (w + w') (f.mul h) = constCoeff w f * constCoeff w' h := by
  simp [constCoeff, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL]

private lemma X_pow_one_dvd_qExpansion (hf : constCoeff w f = 0) :
    PowerSeries.X ^ 1 ∣ qExpansion 1 f := by
  rwa [pow_one, PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-! ### Isobaric polynomials in `E₄` and `E₆` -/

private lemma tendsto_E₄ : Tendsto E₄ atImInfty (𝓝 1) :=
  tendsto_E_atImInfty

private lemma tendsto_E₆ : Tendsto E₆ atImInfty (𝓝 1) :=
  tendsto_E_atImInfty

/-- **Isobaric polynomials in multiples of `E₄` and `E₆`**: for `P` weighted homogeneous of weight
`w` for the weights `4, 6`, the function `P(a E₄, b E₆)` is a modular form of weight `w` with
constant coefficient `P(a, b)`. -/
lemma exists_forall_apply_eq_aeval_mul {P : MvPolynomial (Fin 2) ℂ}
    (hP : P.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) w) (a b : ℂ) :
    ∃ f : ModularForm 𝒮ℒ w, (∀ τ, f τ = aeval ![a * E₄ τ, b * E₆ τ] P) ∧
      (qExpansion 1 f).coeff 0 = aeval ![a, b] P := by
  have : SetLike.GradedMonoid fun k : ℤ ↦ (coeLinearMap 𝒮ℒ k).range :=
    { one_mem := ⟨1, rfl⟩
      mul_mem := by
        rintro _ _ _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
        exact ⟨f.mul g, rfl⟩ }
  rcases hP.aeval_mem (𝒜 := fun k : ℤ ↦ (coeLinearMap 𝒮ℒ k).range) (g := ![a • ⇑E₄, b • ⇑E₆]) <|
    Fin.forall_fin_two.2 ⟨LinearMap.mem_range_self _ (a • E₄), LinearMap.mem_range_self _ (b • E₆)⟩
    with ⟨f, hf⟩
  have hf' (τ : ℍ) : f τ = aeval ![a * E₄ τ, b * E₆ τ] P :=
    (congrArg (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) τ) hf).trans <| (comp_aeval_apply _ _ _).trans <|
      congrArg (aeval · P) <| funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have h : Tendsto (fun τ ↦ ![a * E₄ τ, b * E₆ τ]) atImInfty (𝓝 ![a, b]) := by
    refine tendsto_pi_nhds.2 <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simpa using tendsto_E₄.const_mul a
    · simpa using tendsto_E₆.const_mul b
  refine ⟨f, hf', constCoeff_eq_of_tendsto ?_⟩
  rw [funext hf']
  exact (P.continuous_eval.tendsto _).comp h

private lemma evalDirectSumAlgHom_evalE₄E₆ (P : MvPolynomial (Fin 2) ℂ) (τ : ℍ) :
    evalDirectSumAlgHom (evalE₄E₆ P) τ = aeval ![E₄ τ, E₆ τ] P :=
  DFunLike.congr_fun (algHom_ext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩) : ((Pi.evalAlgHom ℂ
    (fun _ ↦ ℂ) τ).comp (evalDirectSumAlgHom.comp evalE₄E₆)) = aeval ![E₄ τ, E₆ τ]) P

variable (f) in
/-- **Every modular form of weight `w` on `SL(2, ℤ)` is an isobaric polynomial of weight `w` in `E₄`
and `E₆`.** -/
lemma exists_forall_apply_eq_aeval_E₄_E₆ : ∃ P : MvPolynomial (Fin 2) ℂ,
    P.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) w ∧ ∀ τ, f τ = aeval ![E₄ τ, E₆ τ] P := by
  rcases evalE₄E₆_surjective (.of _ w f) with ⟨P, hP⟩
  suffices h : ∀ P : MvPolynomial (Fin 2) ℂ, ∃ Q : MvPolynomial (Fin 2) ℂ,
      Q.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) w ∧
        ∀ τ, evalE₄E₆ P w τ = aeval ![E₄ τ, E₆ τ] Q by
    simpa [hP] using h P
  intro P
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have hu :
        (monomial u a).IsWeightedHomogeneous (![4, 6] : Fin 2 → ℤ) (Finsupp.weight ![4, 6] u) :=
      isWeightedHomogeneous_monomial _ _ _ rfl
    rcases exists_forall_apply_eq_aeval_mul hu 1 1 with ⟨F, hF, -⟩
    have hF' : evalE₄E₆ (monomial u a) = .of _ _ F :=
      evalDirectSumAlgHom_injective <| funext fun τ ↦ by
        rw [evalDirectSumAlgHom_evalE₄E₆, evalDirectSumAlgHom_of, hF, one_mul, one_mul]
    rcases eq_or_ne (Finsupp.weight ![4, 6] u) w with rfl | hw
    · exact ⟨_, hu, fun τ ↦ by rw [hF', DirectSum.of_eq_same, hF, one_mul, one_mul]⟩
    · exact ⟨0, isWeightedHomogeneous_zero _ _ _, fun τ ↦ by
        rw [hF', DirectSum.of_eq_of_ne _ _ _ hw.symm, map_zero, zero_apply]⟩
  | add P Q hP hQ =>
    rcases hP with ⟨P', hP', hP⟩
    rcases hQ with ⟨Q', hQ', hQ⟩
    exact ⟨P' + Q', hP'.add hQ', fun τ ↦ by simp [hP, hQ]⟩

/-! ### Division by the discriminant -/

/-- **Division by powers of the discriminant**: a modular form of weight `w` on `SL(2, ℤ)` whose
`q`-expansion is divisible by `q ^ j` is `Δ ^ j` times a modular form of weight `w - 12 j`. -/
lemma exists_forall_apply_eq_discriminant_pow_mul (hf : PowerSeries.X ^ j ∣ qExpansion 1 f) :
    ∃ g : ModularForm 𝒮ℒ (w - 12 * j), ∀ τ, f τ = discriminant τ ^ j * g τ := by
  induction j generalizing w with
  | zero => exact ⟨mcast (by simp) f, fun τ ↦ by simp⟩
  | succ j ih =>
    have h0 : (qExpansion 1 f).coeff 0 = 0 := PowerSeries.X_pow_dvd_iff.1 hf 0 j.succ_pos
    have h : PowerSeries.X ^ j ∣ qExpansion 1 (toCuspForm f h0).discriminantEquiv := by
      rw [PowerSeries.X_pow_dvd_iff, ← PowerSeries.nat_le_order_iff] at hf ⊢
      rw [qExpansion_eq_qExpansion_discriminant_mul f h0, PowerSeries.order_mul,
        discriminant_qExpansion_order, Nat.cast_succ, add_comm] at hf
      exact (ENat.add_le_add_iff_left ENat.one_ne_top).1 hf
    rcases ih h with ⟨g, hg⟩
    exact ⟨mcast (by push_cast; ring1) g, fun τ ↦ by
      rw [mcast_apply, pow_succ', mul_assoc, ← hg, discriminant_mul_discriminantEquiv_apply,
        toCuspForm_apply]⟩

/-- **A modular form of weight less than `12 j` on `SL(2, ℤ)` whose `q`-expansion is divisible by
`q ^ j` vanishes.** -/
lemma eq_zero_of_X_pow_dvd_qExpansion (hf : PowerSeries.X ^ j ∣ qExpansion 1 f) (hw : w < 12 * j) :
    f = 0 := by
  rcases exists_forall_apply_eq_discriminant_pow_mul hf with ⟨g, hg⟩
  exact ext fun τ ↦ by simp [hg, ModularFormClass.levelOne_neg_weight_eq_zero (sub_neg.2 hw) g]

/-- **Division of a family by powers of the discriminant**: if the `q`-expansions of a symmetric or
antisymmetric family `g τ` of modular forms of weight `w` are divisible by `q ^ j`, then
`g τ ω = (Δ(τ) Δ(ω)) ^ j G τ ω` for a family `G` of weight `w - 12 j` with the same symmetry. -/
lemma exists_forall_apply_eq_mul_discriminant_pow_mul
    (hX : ∀ τ, PowerSeries.X ^ j ∣ qExpansion 1 (g τ)) (hg : ∀ τ ω, g τ ω = ε * g ω τ) :
    ∃ G : ℍ → ModularForm 𝒮ℒ (w - 12 * j), (∀ τ ω, G τ ω = ε * G ω τ) ∧
      ∀ τ ω, g τ ω = (discriminant τ * discriminant ω) ^ j * G τ ω := by
  choose G hG using fun τ ↦ exists_forall_apply_eq_discriminant_pow_mul (hX τ)
  have h (τ ω : ℍ) :
      g τ ω = (discriminant τ * discriminant ω) ^ j * ((discriminant τ ^ j)⁻¹ • G τ) ω := by
    rw [hG, smul_apply, smul_eq_mul]
    field [discriminant_ne_zero τ]
  refine ⟨fun τ ↦ (discriminant τ ^ j)⁻¹ • G τ, fun τ ω ↦ ?_, h⟩
  refine mul_left_cancel₀ (pow_ne_zero j <| mul_ne_zero (discriminant_ne_zero τ) <|
    discriminant_ne_zero ω) ?_
  rw [← h, hg, h, mul_comm (discriminant ω)]
  ring1

/-! ### The structure of symmetric and antisymmetric families -/

/-- The induction on the weight, for families with `g τ ω = ε g ω τ`: they are multiples of a family
`s` with the same symmetry, if their constant coefficients are multiples of the one of `s`. -/
private lemma exists_forall_apply_eq_mul_aeval {w₀ : ℤ} {s : ℍ → ModularForm 𝒮ℒ w₀}
    (hs : ∀ τ ω, s τ ω = ε * s ω τ)
    (H : ∀ (w : ℤ) (g : ℍ → ModularForm 𝒮ℒ w), (∀ τ ω, g τ ω = ε * g ω τ) →
      ∃ f : ModularForm 𝒮ℒ (w - w₀), ∀ τ, constCoeff w (g τ) = constCoeff w₀ (s τ) * f τ)
    (hg : ∀ τ ω, g τ ω = ε * g ω τ) : ∃ P : MvPolynomial (Fin 3) ℂ,
      P.IsWeightedHomogeneous (![4, 6, 12] : Fin 3 → ℤ) (w - w₀) ∧ ∀ τ ω, g τ ω =
        s τ ω * aeval ![E₄ τ * E₄ ω, E₆ τ * E₆ ω, discriminant τ * discriminant ω] P := by
  induction w using Int.strongRec (m := 0) with
  | lt w hw =>
    exact ⟨0, isWeightedHomogeneous_zero _ _ _, fun τ ω ↦ by
      simp [ModularFormClass.levelOne_neg_weight_eq_zero hw (g τ)]⟩
  | ge w _ ih =>
    rcases H w g hg with ⟨f, hf⟩
    rcases exists_forall_apply_eq_aeval_E₄_E₆ f with ⟨P, hP, hPf⟩
    choose h hh hh0 using fun τ ↦ exists_forall_apply_eq_aeval_mul hP (E₄ τ) (E₆ τ)
    let g' (τ : ℍ) : ModularForm 𝒮ℒ w := g τ - ((s τ).mul (h τ)).mcast (add_sub_cancel w₀ w)
    have hg' (τ ω : ℍ) : g' τ ω = g τ ω - s τ ω * h τ ω := rfl
    have hsymm (τ ω : ℍ) : g' τ ω = ε * g' ω τ := by
      rw [hg', hg', hg, hs, hh, hh, mul_comm (E₄ ω), mul_comm (E₆ ω)]
      ring1
    have hX (τ : ℍ) : constCoeff w (g' τ) = 0 :=
      (map_sub (constCoeff w) _ _).trans <| sub_eq_zero.2 <| (hf τ).trans <|
        ((constCoeff_mul (s τ) (h τ)).trans <| congrArg _ <| (hh0 τ).trans (hPf τ).symm).symm
    rcases exists_forall_apply_eq_mul_discriminant_pow_mul (fun τ ↦ X_pow_one_dvd_qExpansion (hX τ))
      hsymm with ⟨G, hG, hG'⟩
    rcases ih _ (by simp) hG with ⟨Q, hQ, hQG⟩
    refine ⟨rename Fin.castSucc P + X 2 * Q,
      (hP.rename _ <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩).add ?_,
        fun τ ω ↦ (sub_eq_iff_eq_add'.1 (hg' τ ω).symm).trans ?_⟩
    · convert (isWeightedHomogeneous_X ℂ (![4, 6, 12] : Fin 3 → ℤ) 2).mul hQ using 1
      simp only [Matrix.cons_val]
      ring1
    · have hP' : aeval ![E₄ τ * E₄ ω, E₆ τ * E₆ ω, discriminant τ * discriminant ω]
          (rename Fin.castSucc P) = h τ ω := by
        rw [hh, aeval_rename]
        exact congrArg (aeval · P) (funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      rw [map_add, map_mul, aeval_X, hP', hG', hQG]
      simp only [Matrix.cons_val]
      ring1

/-- **The structure of symmetric families of modular forms of level one** (used in LMFDB
`mf.siegel.family.sp4z`): if `g τ ω = g ω τ` for modular forms `g τ` of weight `w` on `SL(2, ℤ)`
whose `q`-expansions are divisible by `q ^ j`, then `g τ ω` is `(Δ(τ) Δ(ω)) ^ j` times a polynomial
in `E₄(τ) E₄(ω)`, `E₆(τ) E₆(ω)` and `Δ(τ) Δ(ω)`, isobaric of weight `w - 12 j` for the weights
`4, 6, 12`. -/
lemma exists_forall_apply_eq_aeval_of_symm (hX : ∀ τ, PowerSeries.X ^ j ∣ qExpansion 1 (g τ))
    (hg : ∀ τ ω, g τ ω = g ω τ) : ∃ P : MvPolynomial (Fin 3) ℂ,
      P.IsWeightedHomogeneous (![4, 6, 12] : Fin 3 → ℤ) (w - 12 * j) ∧
        ∀ τ ω, g τ ω = (discriminant τ * discriminant ω) ^ j *
          aeval ![E₄ τ * E₄ ω, E₆ τ * E₆ ω, discriminant τ * discriminant ω] P := by
  have H (w : ℤ) (g : ℍ → ModularForm 𝒮ℒ w) (hg : ∀ τ ω, g τ ω = 1 * g ω τ) :
      ∃ f : ModularForm 𝒮ℒ (w - 0),
        ∀ τ, constCoeff w (g τ) = constCoeff 0 (1 : ModularForm 𝒮ℒ 0) * f τ := by
    rcases exists_forall_apply_eq_dual (fun τ ω ↦ (hg τ ω).trans (one_mul _)) (constCoeff w)
      with ⟨f, hf⟩
    exact ⟨mcast (sub_zero w).symm f, fun τ ↦ by
      rw [constCoeff_eq_of_tendsto (f := (1 : ModularForm 𝒮ℒ 0)) (a := 1) tendsto_const_nhds,
        one_mul, mcast_apply, hf]⟩
  rcases exists_forall_apply_eq_mul_discriminant_pow_mul hX
    fun τ ω ↦ (hg τ ω).trans (one_mul _).symm with ⟨G, hG, hG'⟩
  rcases exists_forall_apply_eq_mul_aeval (fun τ ω ↦ by simp) H hG with ⟨P, hP, hPG⟩
  exact ⟨P, by simpa using hP, fun τ ω ↦ by rw [hG', hPG, one_coe_eq_one, Pi.one_apply, one_mul]⟩

/-- The antisymmetric family `E₄(τ)³ E₆(ω)² - E₆(τ)² E₄(ω)³` of modular forms of weight `12`. -/
private noncomputable def antisymmForm (τ : ℍ) : ModularForm 𝒮ℒ 12 :=
  E₄ τ ^ 3 • mcast (by norm_num) (E₆.pow 2) - E₆ τ ^ 2 • mcast (by norm_num) (E₄.pow 3)

private lemma antisymmForm_apply (τ ω : ℍ) :
    antisymmForm τ ω = E₄ τ ^ 3 * E₆ ω ^ 2 - E₆ τ ^ 2 * E₄ ω ^ 3 :=
  rfl

private lemma tendsto_antisymmForm (τ : ℍ) :
    Tendsto (antisymmForm τ) atImInfty (𝓝 (1728 * discriminant τ)) := by
  have h : Tendsto (fun ω ↦ E₄ τ ^ 3 * E₆ ω ^ 2 - E₆ τ ^ 2 * E₄ ω ^ 3) atImInfty
      (𝓝 (E₄ τ ^ 3 * 1 ^ 2 - E₆ τ ^ 2 * 1 ^ 3)) :=
    ((tendsto_E₆.pow 2).const_mul _).sub ((tendsto_E₄.pow 3).const_mul _)
  rw [discriminant_eq_E₄_cube_sub_E₆_sq, mul_div_cancel₀ _ (by norm_num)]
  simpa [← antisymmForm_apply] using h

/-- **The structure of antisymmetric families of modular forms of level one** (used in LMFDB
`mf.siegel.family.sp4z`): if `g τ ω = -g ω τ` for modular forms `g τ` of weight `w` on `SL(2, ℤ)`
whose `q`-expansions are divisible by `q ^ j`, then `g τ ω` is
`(Δ(τ) Δ(ω)) ^ j (E₄(τ)³ E₆(ω)² - E₆(τ)² E₄(ω)³)` times a polynomial in `E₄(τ) E₄(ω)`, `E₆(τ) E₆(ω)`
and `Δ(τ) Δ(ω)`, isobaric of weight `w - 12 j - 12` for the weights `4, 6, 12`. -/
lemma exists_forall_apply_eq_aeval_of_antisymm (hX : ∀ τ, PowerSeries.X ^ j ∣ qExpansion 1 (g τ))
    (hg : ∀ τ ω, g τ ω = -g ω τ) : ∃ P : MvPolynomial (Fin 3) ℂ,
      P.IsWeightedHomogeneous (![4, 6, 12] : Fin 3 → ℤ) (w - 12 * j - 12) ∧
        ∀ τ ω, g τ ω = (discriminant τ * discriminant ω) ^ j *
          (E₄ τ ^ 3 * E₆ ω ^ 2 - E₆ τ ^ 2 * E₄ ω ^ 3) *
            aeval ![E₄ τ * E₄ ω, E₆ τ * E₆ ω, discriminant τ * discriminant ω] P := by
  have H (w : ℤ) (g : ℍ → ModularForm 𝒮ℒ w) (hg : ∀ τ ω, g τ ω = -1 * g ω τ) :
      ∃ f : ModularForm 𝒮ℒ (w - 12),
        ∀ τ, constCoeff w (g τ) = constCoeff 12 (antisymmForm τ) * f τ := by
    have hg' (τ ω : ℍ) : g τ ω = (-g ω) τ := (hg τ ω).trans (neg_one_mul _)
    rcases exists_forall_apply_eq_dual hg' (constCoeff w) with ⟨f, hf⟩
    rcases exists_forall_apply_eq_discriminant_pow_mul <| X_pow_one_dvd_qExpansion <|
      dual_eq_zero_of_antisymm hg' hf with ⟨f', hf'⟩
    refine ⟨mcast (by simp) ((1728⁻¹ : ℂ) • f'), fun τ ↦ ?_⟩
    rw [← hf, hf', constCoeff_eq_of_tendsto (tendsto_antisymmForm τ), mcast_apply, smul_apply,
      smul_eq_mul]
    ring1
  rcases exists_forall_apply_eq_mul_discriminant_pow_mul hX
    fun τ ω ↦ (hg τ ω).trans (neg_one_mul _).symm with ⟨G, hG, hG'⟩
  rcases exists_forall_apply_eq_mul_aeval (fun τ ω ↦ by simp only [antisymmForm_apply]; ring1) H hG
    with ⟨P, hP, hPG⟩
  exact ⟨P, hP, fun τ ω ↦ by rw [hG', hPG, antisymmForm_apply, mul_assoc]⟩

/-- **An antisymmetric family of weight less than `12 j + 12` whose `q`-expansions are divisible by
`q ^ j` vanishes.** -/
lemma eq_zero_of_antisymm_of_lt (hX : ∀ τ, PowerSeries.X ^ j ∣ qExpansion 1 (g τ))
    (hg : ∀ τ ω, g τ ω = -g ω τ) (hw : w < 12 * j + 12) : g = 0 := by
  rcases exists_forall_apply_eq_aeval_of_antisymm hX hg with ⟨P, hP, hPg⟩
  have hP0 : P = 0 := IsWeightedHomogeneous.eq_zero_of_neg hP (by decide) (by lia)
  exact funext fun τ ↦ ext fun ω ↦ by simp [hPg, hP0]

/-! ### Algebraic independence -/

/-- **The products `E₄(τ) E₄(ω)`, `E₆(τ) E₆(ω)` and `Δ(τ) Δ(ω)` satisfy no polynomial relation**,
even after multiplication by `E₄(τ)³ E₆(ω)² - E₆(τ)² E₄(ω)³`. -/
lemma eq_zero_of_forall_mul_aeval_eq_zero {P : MvPolynomial (Fin 3) ℂ}
    (hP : ∀ τ ω, (E₄ τ ^ 3 * E₆ ω ^ 2 - E₆ τ ^ 2 * E₄ ω ^ 3) *
      aeval ![E₄ τ * E₄ ω, E₆ τ * E₆ ω, discriminant τ * discriminant ω] P = 0) : P = 0 := by
  by_contra hP0
  rcases WfDvdMonoid.max_power_factor' hP0 (not_isUnit_X 2) with ⟨n, Q, hQ, rfl⟩
  refine hQ <| (killCompl_eq_zero_iff_X_dvd (Fin.castSucc_injective 2)
    (Set.ext fun i ↦ by fin_cases i <;> simp) Q).1 <| evalE₄E₆_injective <|
      evalDirectSumAlgHom_injective <| funext fun τ ↦ ?_
  have hlim : Tendsto (fun ω ↦ ![E₄ τ * E₄ ω, E₆ τ * E₆ ω, discriminant τ * discriminant ω])
      atImInfty (𝓝 ![E₄ τ, E₆ τ, 0]) := by
    refine tendsto_pi_nhds.2 fun i ↦ ?_
    fin_cases i
    · simpa using tendsto_E₄.const_mul (E₄ τ)
    · simpa using tendsto_E₆.const_mul (E₆ τ)
    · simpa using Tendsto.const_mul (discriminant τ) discriminant_isZeroAtImInfty
  have hQ' (ω : ℍ) : 0 = antisymmForm τ ω *
      eval ![E₄ τ * E₄ ω, E₆ τ * E₆ ω, discriminant τ * discriminant ω] Q := by
    refine ((mul_eq_zero.1 ?_).resolve_left <| pow_ne_zero n <|
      mul_ne_zero (discriminant_ne_zero τ) (discriminant_ne_zero ω)).symm
    rw [mul_left_comm, antisymmForm_apply, ← aeval_eq_eval]
    simpa using hP τ ω
  have h : eval ![E₄ τ, E₆ τ, 0] Q = 0 :=
    (mul_eq_zero.1 <| tendsto_nhds_unique ((tendsto_antisymmForm τ).mul <|
      (Q.continuous_eval.tendsto _).comp hlim) <| tendsto_const_nhds.congr hQ').resolve_left <|
        mul_ne_zero (by norm_num) (discriminant_ne_zero τ)
  have hkill : (aeval ![E₄ τ, E₆ τ]).comp (killCompl (Fin.castSucc_injective 2)) =
      aeval (R := ℂ) ![E₄ τ, E₆ τ, 0] := by
    refine algHom_ext <| Fin.lastCases ?_ fun i ↦ ?_
    · rw [AlgHom.comp_apply, killCompl_X_of_notMem_range _ (by simp), map_zero, aeval_X]
      rfl
    · rw [AlgHom.comp_apply, killCompl_X, aeval_X, aeval_X]
      fin_cases i <;> rfl
  rw [evalDirectSumAlgHom_evalE₄E₆, map_zero, map_zero, Pi.zero_apply, ← h, ← aeval_eq_eval,
    ← hkill, AlgHom.comp_apply]

/-- **`E₄(τ) E₄(ω)`, `E₆(τ) E₆(ω)` and `Δ(τ) Δ(ω)` are algebraically independent**, as functions on
`ℍ × ℍ`. -/
lemma algebraicIndependent_E₄_E₆_discriminant_mul : AlgebraicIndependent ℂ
    ![fun p : ℍ × ℍ ↦ E₄ p.1 * E₄ p.2, fun p ↦ E₆ p.1 * E₆ p.2,
      fun p ↦ discriminant p.1 * discriminant p.2] := by
  refine algebraicIndependent_iff.2 fun P hP ↦ eq_zero_of_forall_mul_aeval_eq_zero fun τ ω ↦
    mul_eq_zero_of_right _ <| Eq.trans ?_ <|
      (comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (τ, ω)) P).symm.trans <| congrFun hP (τ, ω)
  exact congrArg (aeval · P) <| funext fun i ↦ by fin_cases i <;> rfl

end ModularForm
