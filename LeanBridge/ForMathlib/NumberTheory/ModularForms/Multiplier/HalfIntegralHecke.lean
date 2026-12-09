import LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.ShimuraDilate
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.ThetaNonvanishing
import TauCeti.Algebra.GroupAction.CosetRepresentation

/-!
# Shimura's Hecke operators `T(p²)` on forms of half-integral weight

Let `4 ∣ N`, `χ` a Dirichlet character modulo `N`, `k` odd and `p ≥ 1`. Shimura's Hecke operator
`T(p²)` on `M_{k/2}(N, χ)` is the operator of the double coset `Γ₀(N) ξ Γ₀(N)` of the metaplectic
element `ξ = (diag(1, p²), p^{1/2})`. The stabiliser `Γ₀(N) ∩ ξ⁻¹ Γ₀(N) ξ` is the subgroup
`Γ' = Γ₀(N) ∩ Γ⁰(p²)` of the matrices of `Γ₀(N)` whose upper right entry is divisible by `p²`, and
`Γ₀(N) ξ Γ₀(N) = ⊔ Γ₀(N) ξ ρ` over the right cosets `Γ' ρ` of `Γ' \ Γ₀(N)`. With the
normalisation of Shimura (1973), the operator is
`T(p²) g (z) = p⁻² ∑_{ρ ∈ Γ' \ Γ₀(N)} χ(a_ρ) j(ρ, z)^(-k) g(ρ z / p²)`,
where `a_ρ` is the upper left entry of `ρ` and `j` is the theta multiplier. A term does not depend
on the representative `ρ` of its coset, since `w ↦ g(w / p²)` has the law of `g` under `Γ'`, and
right multiplication by `δ ∈ Γ₀(N)` permutes the cosets, which gives the law of `T(p²) g` under
`Γ₀(N)`. Each term satisfies Hecke's bound `|·| ≤ K y^(-k/4)` when `g` is a cusp form, so
`T(p²) g` does too, and it vanishes at every cusp. So `T(p²)` maps `S_{k/2}(N, χ)` to itself, as a
linear map. Its effect on `q`-expansions, Shimura's Theorem 1.7, is in
`LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.HalfIntegralHeckeExpansion`: it is
`T_{p²}` for `p ∤ N` and `U_{p²}` for `p ∣ N`.

## Main definitions

* `ModularForm.halfIntegralHeckeSubgroup`: the subgroup `Γ₀(N) ∩ Γ⁰(p²)` of `Γ₀(N)`.
* `ModularForm.HalfIntegralHeckeCosets`: its right cosets in `Γ₀(N)`.
* `ModularForm.halfIntegralHeckeTerm`: the term `χ(a_ρ) j(ρ, z)^(-k) g(ρ z / p²)`.
* `ModularForm.halfIntegralHeckeFun` (LMFDB `cmf.shimura_correspondence`): the function
  `T(p²) g`.
* `ModularForm.halfIntegralHeckeOperator` (LMFDB `cmf.shimura_correspondence`): Shimura's Hecke
  operator `T(p²)` on `S_{k/2}(N, χ)`.

## Main results

* `ModularForm.halfIntegralHeckeFun_smul`: the law of `T(p²) g` under `Γ₀(N)`.
* `ModularForm.halfIntegralHeckeFun_mem_halfIntegralWeightCuspSpace`: `T(p²)` maps
  `S_{k/2}(N, χ)` to itself.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. 97 (1973), 440–481, §1.
* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., GTM 97, Chapter IV, §3.
-/

open UpperHalfPlane hiding I I_re I_im

open Complex CongruenceSubgroup Filter Matrix SpecialLinearGroup TauCeti

open scoped MatrixGroups Manifold NumberTheorySymbols

namespace ModularForm

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {k : ℤ} {p l : ℕ} {g : ℍ → ℂ} {γ δ ρ : SL(2, ℤ)}
  {x y : Gamma0 N} (z w : ℍ)

variable (N p) in
/-- The subgroup `Γ₀(N) ∩ Γ⁰(p²)` of `Γ₀(N)`, of the matrices whose upper right entry is divisible
by `p²`: the subgroup `Γ₀(N) ∩ ξ⁻¹ Γ₀(N) ξ`, `ξ = diag(1, p²)`, whose right cosets index the double
coset `Γ₀(N) ξ Γ₀(N)` of Shimura's Hecke operator `T(p²)` (LMFDB `cmf.shimura_correspondence`). -/
def halfIntegralHeckeSubgroup : Subgroup (Gamma0 N) where
  carrier := {x | ((p ^ 2 : ℕ) : ℤ) ∣ (x : SL(2, ℤ)) 0 1}
  mul_mem' {a b} ha hb := by
    have e : ((a * b : Gamma0 N) : SL(2, ℤ)) 0 1 = (a : SL(2, ℤ)) 0 0 * (b : SL(2, ℤ)) 0 1 +
        (a : SL(2, ℤ)) 0 1 * (b : SL(2, ℤ)) 1 1 := by
      simp [Matrix.mul_apply]
    rw [Set.mem_ofPred_eq, e]
    exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _)
  one_mem' := by simp
  inv_mem' ha := by simpa using ha

lemma mem_halfIntegralHeckeSubgroup :
    x ∈ halfIntegralHeckeSubgroup N p ↔ ((p ^ 2 : ℕ) : ℤ) ∣ (x : SL(2, ℤ)) 0 1 :=
  Iff.rfl

variable (N p) in
/-- The right cosets `Γ' \ Γ₀(N)` of `Γ' = Γ₀(N) ∩ Γ⁰(p²)`, which index the double coset of
Shimura's Hecke operator `T(p²)` (LMFDB `cmf.shimura_correspondence`). -/
abbrev HalfIntegralHeckeCosets : Type :=
  Quotient (QuotientGroup.rightRel (halfIntegralHeckeSubgroup N p))

private lemma mul_inv_apply_zero_one (A B : SL(2, ℤ)) :
    (A * B⁻¹) 0 1 = A 0 1 * B 0 0 - A 0 0 * B 0 1 := by
  simp [Matrix.mul_apply, adjugate_fin_two, -adjugate_fin_two_eq_trace_smul_one_sub]
  ring1

lemma rightRel_halfIntegralHeckeSubgroup_iff :
    QuotientGroup.rightRel (halfIntegralHeckeSubgroup N p) x y ↔ ((p ^ 2 : ℕ) : ℤ) ∣
      (y : SL(2, ℤ)) 0 1 * (x : SL(2, ℤ)) 0 0 - (y : SL(2, ℤ)) 0 0 * (x : SL(2, ℤ)) 0 1 := by
  rw [QuotientGroup.rightRel_apply, mem_halfIntegralHeckeSubgroup, Subgroup.coe_mul,
    Subgroup.coe_inv, mul_inv_apply_zero_one]

variable [NeZero p] in
instance : Finite (HalfIntegralHeckeCosets N p) := by
  refine Finite.of_injective (fun q : HalfIntegralHeckeCosets N p ↦
    ((((q.out : Gamma0 N) : SL(2, ℤ)) 0 0 : ZMod (p ^ 2)),
      (((q.out : Gamma0 N) : SL(2, ℤ)) 0 1 : ZMod (p ^ 2)))) fun q q' h ↦ ?_
  rcases Prod.mk_inj.mp h with ⟨h0, h1⟩
  refine Quotient.out_equiv_out.mp (rightRel_halfIntegralHeckeSubgroup_iff.mpr ?_)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [← h0, ← h1]
  ring1

variable [NeZero p] in
noncomputable instance : Fintype (HalfIntegralHeckeCosets N p) :=
  Fintype.ofFinite _

variable (χ k p g ρ) in
/-- The term `χ(a) j(ρ, z)^(-k) g(ρ z / p²)` of **Shimura's Hecke operator `T(p²)`** (LMFDB
`cmf.shimura_correspondence`) at `ρ = (a, b; c, d)`, where `j(ρ, z)^k` is the automorphy factor
of weight `k / 2`. -/
noncomputable def halfIntegralHeckeTerm : ℂ :=
  χ (ρ 0 0) * (weightFactor k ρ z)⁻¹ * g (ofComplex (((ρ • z : ℍ) : ℂ) / (p : ℂ) ^ 2))

variable (χ k p g) in
/-- **Shimura's Hecke operator `T(p²)`** (LMFDB `cmf.shimura_correspondence`) on functions of
weight `k / 2` and character `χ` modulo `N`: the operator
`T(p²) g (z) = p⁻² ∑_{ρ ∈ Γ' \ Γ₀(N)} χ(a_ρ) j(ρ, z)^(-k) g(ρ z / p²)` of the double coset
`Γ₀(N) ξ Γ₀(N)`, `ξ = (diag(1, p²), p^{1/2})`, with `Γ' = Γ₀(N) ∩ Γ⁰(p²)`. On `M_{k/2}(N, χ)`
the terms do not depend on the representatives. -/
noncomputable def halfIntegralHeckeFun : ℂ :=
  ((p : ℂ) ^ 2)⁻¹ * ∑ᶠ q : HalfIntegralHeckeCosets N p, halfIntegralHeckeTerm χ k p g q.out z

variable [NeZero p] in
lemma halfIntegralHeckeFun_eq_sum : halfIntegralHeckeFun χ k p g z =
    ((p : ℂ) ^ 2)⁻¹ * ∑ q : HalfIntegralHeckeCosets N p, halfIntegralHeckeTerm χ k p g q.out z := by
  rw [halfIntegralHeckeFun, finsum_eq_sum_of_fintype]

/-! ### The law of `T(p²) g` -/

lemma weightFactor_mul_of_mem (hk : Odd k) (hγ : γ ∈ Gamma0 4) (hδ : δ ∈ Gamma0 4) :
    weightFactor k (γ * δ) z = weightFactor k γ (δ • z) * weightFactor k δ z := by
  rw [weightFactor_eq_div_pow z hk (mul_mem hγ hδ), weightFactor_eq_div_pow (δ • z) hk hγ,
    weightFactor_eq_div_pow z hk hδ, ← mul_zpow, mul_smul,
    div_mul_div_cancel₀ (thetaSeries_apply_ne_zero (δ • z))]

private lemma thetaSeries_smul_div_ne_zero : thetaSeries (γ • z) / thetaSeries z ≠ 0 :=
  div_ne_zero (thetaSeries_apply_ne_zero _) (thetaSeries_apply_ne_zero z)

lemma weightFactor_ne_zero (hk : Odd k) (hγ : γ ∈ Gamma0 4) : weightFactor k γ z ≠ 0 := by
  rw [weightFactor_eq_div_pow z hk hγ]
  exact zpow_ne_zero _ (thetaSeries_smul_div_ne_zero z)

private lemma intCast_mul_apply_zero_zero (hδ : δ ∈ Gamma0 N) :
    (((γ * δ) 0 0 : ℤ) : ZMod N) = (γ 0 0 : ZMod N) * (δ 0 0 : ZMod N) := by
  have h : ((δ 1 0 : ℤ) : ZMod N) = 0 := Gamma0_mem.mp hδ
  simp [Matrix.mul_apply, h]

private lemma apply_zero_zero_mul_apply_one_one (hγ : γ ∈ Gamma0 N) :
    χ (γ 0 0) * χ (γ 1 1) = 1 := by
  rw [← map_mul, intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0 hγ, map_one]

private lemma im_div_sq : ((w : ℂ) / (p : ℂ) ^ 2).im = w.im / (p : ℝ) ^ 2 := by
  rw [← ofReal_natCast, ← ofReal_pow, div_ofReal_im]
  rfl

private lemma im_div_sq_pos (hp : p ≠ 0) : 0 < ((w : ℂ) / (p : ℂ) ^ 2).im := by
  rw [im_div_sq]
  positivity

lemma coe_ofComplex_div_sq (hp : p ≠ 0) :
    ((ofComplex ((w : ℂ) / (p : ℂ) ^ 2) : ℍ) : ℂ) = (w : ℂ) / (p : ℂ) ^ 2 := by
  rw [ofComplex_apply_of_im_pos (im_div_sq_pos w hp)]

lemma apply_ofComplex_smul_div_sq (hg : g ∈ halfIntegralWeightSpace χ k) (hp : p ≠ 0)
    (hγ : γ ∈ Gamma0 N) (hγ01 : ((p ^ 2 : ℕ) : ℤ) ∣ γ 0 1) :
    g (ofComplex (((γ • w : ℍ) : ℂ) / (p : ℂ) ^ 2)) =
      χ (γ 1 1) * weightFactor k γ w * g (ofComplex ((w : ℂ) / (p : ℂ) ^ 2)) := by
  have ht : 0 < p ^ 2 := pow_pos (Nat.pos_of_ne_zero hp) 2
  rcases hγ01 with ⟨b, hb⟩
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := γ.fin_two_mul_sub_mul_eq_one
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, b; (p ^ 2 : ℕ) * γ 1 0, γ 1 1], by
    rw [det_fin_two_of]
    linear_combination hdet + γ 1 0 * hb⟩
  have h00 : γ 0 0 = γ' 0 0 := rfl
  have h01 : γ 0 1 = (p ^ 2 : ℕ) * γ' 0 1 := hb
  have h10 : γ' 1 0 = (p ^ 2 : ℕ) * γ 1 0 := rfl
  have hγ' : γ' ∈ Gamma0 N := by
    rw [Gamma0_mem] at hγ ⊢
    simp [γ', hγ]
  have h1 : IsCoprime ((p ^ 2 : ℕ) : ℤ) (γ 1 1) :=
    ⟨-(b * γ 1 0), γ 0 0, by linear_combination hdet + γ 1 0 * hb⟩
  have hgcd : ((p ^ 2 : ℕ) : ℤ).gcd ((γ 1 1).natAbs : ℤ) = 1 :=
    (Int.isCoprime_iff_gcd_eq_one.mp h1 :)
  have hJ : J(((p ^ 2 : ℕ) : ℤ) | (γ 1 1).natAbs) = 1 := by
    have h2 : IsCoprime (p : ℤ) (γ 1 1) := by
      rw [Nat.cast_pow] at h1
      exact (IsCoprime.pow_left_iff two_pos).mp h1
    rw [Nat.cast_pow]
    exact jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp h2 :)
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hv : natMul ht (ofComplex ((w : ℂ) / (p : ℂ) ^ 2)) = w := by
    ext1
    rw [coe_natMul, coe_ofComplex_div_sq w hp, Nat.cast_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hp')]
  have e1 : γ • w = natMul ht (γ' • ofComplex ((w : ℂ) / (p : ℂ) ^ 2)) := by
    rw [natMul_smul ht h00 h01 h10 rfl, hv]
  have e2 :
      ofComplex (((γ • w : ℍ) : ℂ) / (p : ℂ) ^ 2) = γ' • ofComplex ((w : ℂ) / (p : ℂ) ^ 2) := by
    ext1
    rw [e1, coe_ofComplex_div_sq _ hp, coe_natMul]
    push_cast
    field_simp
  have e3 : weightFactor k γ' (ofComplex ((w : ℂ) / (p : ℂ) ^ 2)) = weightFactor k γ w := by
    have hθ : thetaFactor γ (natMul ht (ofComplex ((w : ℂ) / (p : ℂ) ^ 2))) =
        ((J(((p ^ 2 : ℕ) : ℤ) | (γ 1 1).natAbs) : ℤ) : ℂ) *
            thetaFactor γ' (ofComplex ((w : ℂ) / (p : ℂ) ^ 2)) :=
      thetaFactor_natMul ht h10 rfl hgcd _
    rw [hJ, Int.cast_one, one_mul, hv] at hθ
    have hd : denom γ (natMul ht (ofComplex ((w : ℂ) / (p : ℂ) ^ 2))) =
        denom γ' (ofComplex ((w : ℂ) / (p : ℂ) ^ 2)) :=
      denom_natMul ht h10 rfl _
    rw [hv] at hd
    rw [weightFactor, weightFactor, hθ, hd]
  rw [e2, hg.2.1 γ' hγ', e3]
  rfl

lemma halfIntegralHeckeTerm_mul_left (hg : g ∈ halfIntegralWeightSpace χ k) (hk : Odd k)
    (h4 : 4 ∣ N) (hp : p ≠ 0) (hγ : γ ∈ Gamma0 N) (hγ01 : ((p ^ 2 : ℕ) : ℤ) ∣ γ 0 1)
    (hρ : ρ ∈ Gamma0 N) :
    halfIntegralHeckeTerm χ k p g (γ * ρ) z = halfIntegralHeckeTerm χ k p g ρ z := by
  have hγ4 : γ ∈ Gamma0 4 := Gamma0_le_Gamma0_of_dvd h4 hγ
  have hρ4 : ρ ∈ Gamma0 4 := Gamma0_le_Gamma0_of_dvd h4 hρ
  have hχ : χ (γ 0 0) * χ (γ 1 1) = 1 := apply_zero_zero_mul_apply_one_one hγ
  have hw : (weightFactor k γ (ρ • z))⁻¹ * weightFactor k γ (ρ • z) = 1 :=
    inv_mul_cancel₀ (weightFactor_ne_zero _ hk hγ4)
  rw [halfIntegralHeckeTerm, halfIntegralHeckeTerm, mul_smul,
    apply_ofComplex_smul_div_sq _ hg hp hγ hγ01, weightFactor_mul_of_mem z hk hγ4 hρ4,
    intCast_mul_apply_zero_zero hρ, map_mul, mul_inv]
  linear_combination (χ (ρ 0 0) * (weightFactor k ρ z)⁻¹ *
    g (ofComplex (((ρ • z : ℍ) : ℂ) / (p : ℂ) ^ 2))) * (χ (γ 0 0) * χ (γ 1 1) * hw + hχ)

lemma halfIntegralHeckeTerm_mul_right (hk : Odd k) (h4 : 4 ∣ N) (hρ : ρ ∈ Gamma0 N)
    (hδ : δ ∈ Gamma0 N) : halfIntegralHeckeTerm χ k p g (ρ * δ) z =
      χ (δ 0 0) * (weightFactor k δ z)⁻¹ * halfIntegralHeckeTerm χ k p g ρ (δ • z) := by
  rw [halfIntegralHeckeTerm, halfIntegralHeckeTerm, mul_smul,
    weightFactor_mul_of_mem z hk (Gamma0_le_Gamma0_of_dvd h4 hρ) (Gamma0_le_Gamma0_of_dvd h4 hδ),
    intCast_mul_apply_zero_zero hδ, map_mul, mul_inv]
  ring1

lemma halfIntegralHeckeTerm_eq_of_rel (hg : g ∈ halfIntegralWeightSpace χ k) (hk : Odd k)
    (h4 : 4 ∣ N) (hp : p ≠ 0) (h : QuotientGroup.rightRel (halfIntegralHeckeSubgroup N p) x y) :
    halfIntegralHeckeTerm χ k p g y z = halfIntegralHeckeTerm χ k p g x z := by
  have e : (y : SL(2, ℤ)) = ((y * x⁻¹ : Gamma0 N) : SL(2, ℤ)) * x := by
    simp
  rw [e, halfIntegralHeckeTerm_mul_left z hg hk h4 hp (y * x⁻¹).2
    (QuotientGroup.rightRel_apply.mp h) x.2]

variable [NeZero p] in
/-- **The law of `T(p²) g` under `Γ₀(N)`** (LMFDB `cmf.shimura_correspondence`): for
`g ∈ M_{k/2}(N, χ)` and `δ ∈ Γ₀(N)`, `T(p²) g (δ z) = χ(d_δ) j(δ, z)^k T(p²) g (z)`. Right
multiplication by `δ` permutes the cosets `Γ' \ Γ₀(N)`. -/
lemma halfIntegralHeckeFun_smul (hg : g ∈ halfIntegralWeightSpace χ k) (hk : Odd k) (h4 : 4 ∣ N)
    (hδ : δ ∈ Gamma0 N) : halfIntegralHeckeFun χ k p g (δ • z) =
      χ (δ 1 1) * weightFactor k δ z * halfIntegralHeckeFun χ k p g z := by
  have hp : p ≠ 0 := NeZero.ne p
  have hχ : χ (δ 0 0) * χ (δ 1 1) = 1 := apply_zero_zero_mul_apply_one_one hδ
  have hw : weightFactor k δ z * (weightFactor k δ z)⁻¹ = 1 :=
    mul_inv_cancel₀ (weightFactor_ne_zero _ hk (Gamma0_le_Gamma0_of_dvd h4 hδ))
  have hsum : ∑ q : HalfIntegralHeckeCosets N p, halfIntegralHeckeTerm χ k p g q.out z =
      χ (δ 0 0) * (weightFactor k δ z)⁻¹ *
          ∑ q : HalfIntegralHeckeCosets N p, halfIntegralHeckeTerm χ k p g q.out (δ • z) := by
    rw [← Equiv.sum_comp ((halfIntegralHeckeSubgroup N p).rightCosetPerm ⟨δ, hδ⟩), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Subgroup.rightCosetPerm_out, ← halfIntegralHeckeTerm_eq_of_rel z hg hk h4 hp
      (Quotient.mk_out (s := QuotientGroup.rightRel (halfIntegralHeckeSubgroup N p))
        (q.out * ⟨δ, hδ⟩)), Subgroup.coe_mul]
    exact halfIntegralHeckeTerm_mul_right z hk h4 q.out.2 hδ
  rw [halfIntegralHeckeFun_eq_sum, halfIntegralHeckeFun_eq_sum, hsum]
  linear_combination (-(((p : ℂ) ^ 2)⁻¹ *
    ∑ q : HalfIntegralHeckeCosets N p, halfIntegralHeckeTerm χ k p g q.out (δ • z))) *
      (χ (δ 0 0) * χ (δ 1 1) * hw + hχ)

/-! ### Holomorphy and the cusps -/

private lemma mdifferentiable_comp_ofComplex_div_sq (hp : p ≠ 0) (hg : MDiff g) :
    MDiff fun w : ℍ ↦ g (ofComplex ((w : ℂ) / (p : ℂ) ^ 2)) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hg ⊢
  have h1 : DifferentiableOn ℂ ((g ∘ ofComplex) ∘ fun w : ℂ ↦ w / (p : ℂ) ^ 2) {w : ℂ | 0 < w.im} :=
    hg.comp (by fun_prop) fun w hw ↦ im_div_sq_pos ⟨w, hw⟩ hp
  refine h1.congr fun w hw ↦ ?_
  simp only [Function.comp_apply]
  rw [ofComplex_apply_of_im_pos hw]

private lemma mdifferentiable_halfIntegralHeckeTerm (hg : MDiff g) (h4 : 4 ∣ N) (hp : p ≠ 0)
    (hρ : ρ ∈ Gamma0 N) : MDiff (halfIntegralHeckeTerm χ (2 * l + 1) p g ρ) := by
  have hs : MDiff fun z : ℍ ↦ ρ • z :=
    UpperHalfPlane.mdifferentiable_smul (by simp : (0 : ℝ) < (mapGL ℝ ρ).det.val)
  have hθ : MDiff ((fun z : ℍ ↦ thetaSeries (ρ • z)) / thetaSeries) :=
    (mdifferentiable_thetaSeries.comp hs).div mdifferentiable_thetaSeries thetaSeries_apply_ne_zero
  have e : halfIntegralHeckeTerm χ (2 * l + 1) p g ρ = (fun _ ↦ χ (ρ 0 0)) *
      (((fun z : ℍ ↦ thetaSeries (ρ • z)) / thetaSeries) ^ (2 * l + 1))⁻¹ *
      fun z ↦ g (ofComplex (((ρ • z : ℍ) : ℂ) / (p : ℂ) ^ 2)) := by
    funext z
    rw [halfIntegralHeckeTerm, weightFactor_eq_div_pow z (by simp : Odd (2 * (l : ℤ) + 1))
      (Gamma0_le_Gamma0_of_dvd h4 hρ)]
    norm_cast
  rw [e]
  exact (mdifferentiable_const.mul ((hθ.pow _).inv fun z ↦ pow_ne_zero _
    (thetaSeries_smul_div_ne_zero z))).mul ((mdifferentiable_comp_ofComplex_div_sq hp hg).comp hs)

variable [NeZero p] in
lemma mdifferentiable_halfIntegralHeckeFun (hg : MDiff g) (h4 : 4 ∣ N) :
    MDiff (halfIntegralHeckeFun χ (2 * l + 1) p g) := by
  have e : halfIntegralHeckeFun χ (2 * l + 1) p g = (fun _ ↦ ((p : ℂ) ^ 2)⁻¹) *
      ∑ q : HalfIntegralHeckeCosets N p, halfIntegralHeckeTerm χ (2 * l + 1) p g q.out := by
    funext z
    rw [halfIntegralHeckeFun_eq_sum, Pi.mul_apply, Finset.sum_apply]
  rw [e]
  exact mdifferentiable_const.mul (MDifferentiable.sum fun q _ ↦
    mdifferentiable_halfIntegralHeckeTerm hg h4 (NeZero.ne p) q.out.2)

variable (γ) in
private lemma isZeroAtImInfty_slash_of_norm_mul_rpow_le {F : ℍ → ℂ} {K : ℝ}
    (hF : ∀ w : ℍ, ‖F w‖ * w.im ^ (((2 * l + 1 : ℤ) : ℝ) / 4) ≤ K) :
    IsZeroAtImInfty (halfIntegralWeightSlash (2 * l + 1) γ F) := by
  have hpos : (0 : ℝ) < ((2 * l + 1 : ℤ) : ℝ) / 4 := by
    have h1 : (0 : ℝ) ≤ (l : ℝ) := l.cast_nonneg
    push_cast
    linarith
  have hlim :
      Tendsto (fun z : ℍ ↦ K * z.im ^ (-(((2 * l + 1 : ℤ) : ℝ) / 4))) atImInfty (nhds 0) := by
    rw [← mul_zero K]
    exact ((tendsto_rpow_neg_atTop hpos).comp tendsto_comap).const_mul K
  refine squeeze_zero_norm (fun z ↦ ?_) hlim
  have hJ : 0 < ‖denom γ z‖ := norm_pos_iff.mpr (denom_ne_zero γ z)
  have hy : 0 < z.im := z.im_pos
  have h1 : ‖F (γ • z)‖ * (γ • z).im ^ (((2 * l + 1 : ℤ) : ℝ) / 4) ≤ K := hF (γ • z)
  have him : (γ • z).im = z.im / ‖denom γ z‖ ^ 2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  have e1 : (z.im / ‖denom γ z‖ ^ 2) ^ (((2 * l + 1 : ℤ) : ℝ) / 4) =
      z.im ^ (((2 * l + 1 : ℤ) : ℝ) / 4) / ‖denom γ z‖ ^ (((2 * l + 1 : ℤ) : ℝ) / 2) := by
    rw [Real.div_rpow hy.le (by positivity), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hJ.le]
    congr 2
    push_cast
    ring1
  rw [him, e1] at h1
  have e2 : ‖halfIntegralWeightSlash (2 * l + 1) γ F z‖ =
      ‖denom γ z‖ ^ (-(((2 * l + 1 : ℤ) : ℝ) / 2)) * ‖F (γ • z)‖ := by
    rw [halfIntegralWeightSlash, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  rw [e2, Real.rpow_neg hJ.le, Real.rpow_neg hy.le, ← div_eq_inv_mul, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have e3 : 0 < ‖denom γ z‖ ^ (((2 * l + 1 : ℤ) : ℝ) / 2) := by positivity
  rw [mul_div_assoc', div_le_iff₀ e3] at h1
  linarith

private lemma norm_thetaEpsilon (d : ℤ) : ‖thetaEpsilon d‖ = 1 := by
  rw [thetaEpsilon]
  split_ifs <;> simp

private lemma norm_halfIntegralHeckeTerm_mul_rpow_le (hp : p ≠ 0) {K : ℝ}
    (hK : ∀ w : ℍ, ‖g w‖ * w.im ^ (((2 * l + 1 : ℤ) : ℝ) / 4) ≤ K) :
    ‖halfIntegralHeckeTerm χ (2 * l + 1) p g ρ w‖ * w.im ^ (((2 * l + 1 : ℤ) : ℝ) / 4) ≤
      ((p : ℝ) ^ 2) ^ (((2 * l + 1 : ℤ) : ℝ) / 4) * K := by
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)) 2
  have hA0 : 0 < ‖thetaFactor ρ w * denom ρ w ^ l‖ := by
    refine norm_pos_iff.mpr (mul_ne_zero ?_ (pow_ne_zero _ (denom_ne_zero ρ w)))
    intro h
    have h1 : normSq (thetaFactor ρ w) = ‖denom ρ w‖ := normSq_thetaFactor ρ w
    rw [h, map_zero] at h1
    exact (norm_pos_iff.mpr (denom_ne_zero ρ w)).ne h1
  have hwF : ‖weightFactor (2 * l + 1) ρ w‖ = ‖thetaFactor ρ w * denom ρ w ^ l‖ := by
    simp only [weightFactor_two_mul_add_one, norm_mul, norm_pow, norm_inv, norm_thetaEpsilon,
      inv_one, one_pow, mul_one]
  have hA : ‖thetaFactor ρ w * denom ρ w ^ l‖ * (ρ • w).im ^ (((2 * l + 1 : ℤ) : ℝ) / 4) =
      w.im ^ (((2 * l + 1 : ℤ) : ℝ) / 4) := by
    have e (s : ℝ) (hs : 0 < s) :
        s ^ (((2 * l + 1 : ℤ) : ℝ) / 2) = (s ^ (((2 * l + 1 : ℤ) : ℝ) / 4)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
      congr 1
      push_cast
      ring1
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, ← e _ (ρ • w).im_pos, ← e _ w.im_pos, ← Complex.normSq_eq_norm_sq]
    exact normSq_mul_im_rpow l ρ w
  have hv : (ofComplex (((ρ • w : ℍ) : ℂ) / (p : ℂ) ^ 2)).im = (ρ • w).im / (p : ℝ) ^ 2 := by
    rw [← UpperHalfPlane.coe_im, coe_ofComplex_div_sq _ hp, im_div_sq]
  have hg' : ‖g (ofComplex (((ρ • w : ℍ) : ℂ) / (p : ℂ) ^ 2))‖ *
      (ofComplex (((ρ • w : ℍ) : ℂ) / (p : ℂ) ^ 2)).im ^ (((2 * l + 1 : ℤ) : ℝ) / 4) ≤ K :=
    hK _
  rw [hv, Real.div_rpow (ρ • w).im_pos.le hp2.le] at hg'
  have hχ : ‖χ (ρ 0 0)‖ ≤ 1 := χ.norm_le_one _
  have hA0' : ‖thetaFactor ρ w * denom ρ w ^ l‖ ≠ 0 := hA0.ne'
  have e : ‖halfIntegralHeckeTerm χ (2 * l + 1) p g ρ w‖ * w.im ^ (((2 * l + 1 : ℤ) : ℝ) / 4) =
      ‖χ (ρ 0 0)‖ * (‖g (ofComplex (((ρ • w : ℍ) : ℂ) / (p : ℂ) ^ 2))‖ *
          (ρ • w).im ^ (((2 * l + 1 : ℤ) : ℝ) / 4)) := by
    rw [halfIntegralHeckeTerm, norm_mul, norm_mul, norm_inv, hwF, ← hA]
    field_simp
  have hpr : 0 < ((p : ℝ) ^ 2) ^ (((2 * l + 1 : ℤ) : ℝ) / 4) := by positivity
  rw [mul_div_assoc', div_le_iff₀ hpr] at hg'
  rw [e]
  exact (mul_le_of_le_one_left (by positivity) hχ).trans (hg'.trans_eq (mul_comm _ _))

variable [NeZero N] [NeZero p] in
/-- **`T(p²)` maps `S_{k/2}(N, χ)` to itself** (LMFDB `cmf.shimura_correspondence`): for
`g ∈ S_{k/2}(N, χ)`, `k = 2 l + 1`, `4 ∣ N`, the function `T(p²) g` is holomorphic, has the law
of weight `k / 2` and character `χ` under `Γ₀(N)`, and satisfies Hecke's bound
`|T(p²) g (w)| ≤ K' Im(w)^(-k/4)`, so that it vanishes at every cusp. -/
lemma halfIntegralHeckeFun_mem_halfIntegralWeightCuspSpace
    (hg : g ∈ halfIntegralWeightCuspSpace χ (2 * l + 1)) (h4 : 4 ∣ N) :
    halfIntegralHeckeFun χ (2 * l + 1) p g ∈ halfIntegralWeightCuspSpace χ (2 * l + 1) := by
  rcases exists_norm_mul_rpow_le_of_mem_halfIntegralWeightCuspSpace hg (by simp) h4 with ⟨K, -, hK⟩
  have hT (w : ℍ) :
      ‖halfIntegralHeckeFun χ (2 * l + 1) p g w‖ * w.im ^ (((2 * l + 1 : ℤ) : ℝ) / 4) ≤
        ‖((p : ℂ) ^ 2)⁻¹‖ * (Fintype.card (HalfIntegralHeckeCosets N p) *
            (((p : ℝ) ^ 2) ^ (((2 * l + 1 : ℤ) : ℝ) / 4) * K)) := by
    rw [halfIntegralHeckeFun_eq_sum, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun q _ ↦
      norm_halfIntegralHeckeTerm_mul_rpow_le w (NeZero.ne p) hK).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hzero : ∀ γ : SL(2, ℤ), IsZeroAtImInfty
      (halfIntegralWeightSlash (2 * l + 1) γ (halfIntegralHeckeFun χ (2 * l + 1) p g)) :=
    fun γ ↦ isZeroAtImInfty_slash_of_norm_mul_rpow_le γ hT
  exact ⟨⟨mdifferentiable_halfIntegralHeckeFun hg.1.1 h4,
    fun δ hδ z ↦ halfIntegralHeckeFun_smul z hg.1 (by simp) h4 hδ,
      fun γ ↦ (hzero γ).isBoundedAtImInfty⟩, hzero⟩

variable (χ p) [NeZero N] [NeZero p] in
/-- **Shimura's Hecke operator `T(p²)`** (LMFDB `cmf.shimura_correspondence`) on `S_{k/2}(N, χ)`,
for `k = 2 l + 1`, `4 ∣ N` and `p ≥ 1`, as a linear map: the operator of the double coset
`Γ₀(N) ξ Γ₀(N)`, `ξ = (diag(1, p²), p^{1/2})`, normalised as by Shimura (1973). For a prime
`p ∤ N` it is Shimura's `T_{p²}`, and for `p ∣ N` it is `U_{p²}`. -/
noncomputable def halfIntegralHeckeOperator (h4 : 4 ∣ N) :
    halfIntegralWeightCuspSpace χ (2 * l + 1) →ₗ[ℂ] halfIntegralWeightCuspSpace χ (2 * l + 1) where
  toFun f := ⟨halfIntegralHeckeFun χ (2 * l + 1) p f,
    halfIntegralHeckeFun_mem_halfIntegralWeightCuspSpace f.2 h4⟩
  map_add' f f' := by
    refine Subtype.ext (funext fun z ↦ ?_)
    simp only [Submodule.coe_add, Pi.add_apply, halfIntegralHeckeFun_eq_sum, halfIntegralHeckeTerm]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring1
  map_smul' c f := by
    refine Subtype.ext (funext fun z ↦ ?_)
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      halfIntegralHeckeFun_eq_sum, halfIntegralHeckeTerm]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring1

variable [NeZero N] [NeZero p] in
lemma coe_halfIntegralHeckeOperator (h4 : 4 ∣ N) (f : halfIntegralWeightCuspSpace χ (2 * l + 1)) :
    (halfIntegralHeckeOperator χ p h4 f : ℍ → ℂ) = halfIntegralHeckeFun χ (2 * l + 1) p f :=
  rfl

end ModularForm
