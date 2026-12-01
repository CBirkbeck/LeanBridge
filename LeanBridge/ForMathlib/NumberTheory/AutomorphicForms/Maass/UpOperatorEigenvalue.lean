import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.NewformAtkinLehner
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.UpOperatorNewSpace

/-!
# The coefficient `c(p)` of a Maass newform is its Hecke eigenvalue at every prime

Let `F` be a Maass newform of weight `0` on `Γ₀(N)`, `N ≠ 0`, with trivial character
(`UpperHalfPlane.IsMaassNewform`) and a cosine or sine expansion
`F(x + iy) = ∑_{n ≥ 1} c(n) √y K_{iR}(2πny) cos(2πnx)` (resp. `sin(2πnx)`), as every even (odd)
Maass cusp newform has (LMFDB `mf.maass.mwf.fourierexpansion`). For every prime `p`, `F` is an
eigenfunction of the Hecke operator `T_p` of `UpperHalfPlane.maassHeckeOperatorChar` (with the
trivial character modulo `N`) with eigenvalue `c(p) / c(1)`. This is `c(p)` for the newform
normalised by `c(1) = 1`, whose coefficients are the LMFDB's: "for a prime `p` the coefficient
`c(p)` equals the corresponding Hecke eigenvalue".

For `p ∤ N` this is the Hecke relation of `T_p`, proved before. For `p ∣ N` the nebentypus vanishes
at `p`, so `T_p` is the operator `U_p F(z) = p^{-1/2} ∑_{j < p} F((z + j)/p)`, and:

* the cosine (sine) coefficients of `U_p F` are `c(pn)`;
* `c(pn) c(1) = c(p) c(n)` for every `n` prime to `N`: the sequence `n ↦ c(pn) c(1) - c(p) c(n)`
  satisfies the Hecke recursions of the `T_ℓ`, `ℓ ∤ N`, and vanishes at `1`;
* so the coefficients of `U_p F - (c(p) / c(1)) F` vanish at every index prime to `N`, and it is
  old by the Main Lemma of Atkin and Lehner
  (`UpperHalfPlane.mem_maassOldSpace_of_hasMaassCosineExpansion`);
* it is also new, as `U_p` preserves the new space
  (`UpperHalfPlane.maassUpOperator_mem_maassNewSpace`), hence it is `0`.

No multiplicity one, commutation of Hecke operators or Fricke involution is needed.

## Main results

* `UpperHalfPlane.maassHeckeOperatorChar_one_of_dvd`: for `p ∣ N`, `T_p` is `U_p`.
* `UpperHalfPlane.HasMaassCosineExpansion.maassUpOperator`,
  `UpperHalfPlane.HasMaassSineExpansion.maassUpOperator`: the coefficients of `U_p F`.
* `UpperHalfPlane.IsMaassNewform.smul_maassUpOperator_eq_of_cosine`,
  `UpperHalfPlane.IsMaassNewform.smul_maassUpOperator_eq_of_sine`: `U_p F = (c(p) / c(1)) F` for
  `p ∣ N`.
* `UpperHalfPlane.IsMaassNewform.maassHeckeOperatorChar_eq_of_cosine`,
  `UpperHalfPlane.IsMaassNewform.maassHeckeOperatorChar_eq_of_sine`: `T_p F = (c(p) / c(1)) F` for
  every prime `p`.
* `UpperHalfPlane.IsMaassCuspNewform.exists_hasMaassFourierExpansion`: the Fourier expansion of a
  Maass cusp newform.
* `UpperHalfPlane.IsMaassCuspNewform.maassHeckeOperatorChar_eq_of_even`,
  `UpperHalfPlane.IsMaassCuspNewform.maassHeckeOperatorChar_eq_of_odd`: the same for an even or odd
  cusp newform and its coefficients `maassCoefficients R F`.
* `UpperHalfPlane.IsMaassCuspNewform.maassHeckeOperatorChar_maassNormalisedNewform_of_even`,
  `UpperHalfPlane.IsMaassCuspNewform.maassHeckeOperatorChar_maassNormalisedNewform_of_odd`: the
  coefficient `c(p)` of the normalised even or odd cusp newform is its `T_p`-eigenvalue, for every
  prime `p`.

## References

* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970).
-/

open Real

namespace UpperHalfPlane

variable {N p : ℕ} {eigenvalue r R : ℂ} {F : ℍ → ℂ} {f : ℂ → ℂ} {c : ℕ+ → ℂ} {n : ℕ+} (z : ℍ)

lemma sum_range_cos_two_pi_mul (hp : p ≠ 0) (k : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range p, (cos (2 * π * k * ((x + j) / p)) : ℂ) =
      (if p ∣ k then (p : ℂ) else 0) * cos (2 * π * k * x / p) := by
  have h : ∑ j ∈ Finset.range p, (cos (2 * π * k * (x / p + j / p)) : ℂ) =
      (if p ∣ k then (p : ℂ) else 0) * cos (2 * π * k * (x / p)) :=
    sum_range_cos_two_pi_mul_add hp k (x / p)
  have h1 (j : ℕ) : 2 * π * k * ((x + j) / p) = 2 * π * k * (x / p + j / p) := by
    ring1
  have h2 : 2 * π * k * x / p = 2 * π * k * (x / p) := by
    ring1
  simp only [h1, h2]
  exact h

lemma hasSum_sum_range_comp_div {e : ℝ → ℝ} (hp : p ≠ 0)
    (he : ∀ (k : ℕ) (x : ℝ), ∑ j ∈ Finset.range p, (e (2 * π * k * ((x + j) / p)) : ℂ) =
      (if p ∣ k then (p : ℂ) else 0) * e (2 * π * k * x / p))
    (h : ∀ w : ℍ, HasSum (fun k : ℕ+ ↦ c k * √w.im * (Complex.I * r).besselK (2 * π * k * w.im) *
      e (2 * π * k * w.re)) (f w)) : HasSum (fun m : ℕ+ ↦ √p * c (p.toPNat' * m) * √z.im *
      (Complex.I * r).besselK (2 * π * m * z.im) * e (2 * π * m * z.re))
      (∑ j ∈ Finset.range p, f ((z + j) / p)) := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hinj : Function.Injective fun k : ℕ+ ↦ p.toPNat' * k := mul_right_injective _
  have hpos (j : ℕ) : 0 < ((z + j) / p : ℂ).im := by
    simpa using div_pos z.im_pos hp'
  have hs : HasSum (fun k : ℕ+ ↦ (if p ∣ (k : ℕ) then (p : ℂ) else 0) * (c k * √(z.im / p) *
      (Complex.I * r).besselK (2 * π * k * (z.im / p)) * e (2 * π * k * z.re / p)))
      (∑ j ∈ Finset.range p, f ((z + j) / p)) := by
    convert hasSum_sum fun j (_ : j ∈ Finset.range p) ↦ h (mk _ (hpos j)) using 1
    funext k
    simp only [mk_im, mk_re, Complex.div_natCast_im, Complex.div_natCast_re, Complex.add_im,
      Complex.add_re, Complex.natCast_im, Complex.natCast_re, coe_im, coe_re, add_zero]
    rw [← Finset.mul_sum, he]
    ring1
  refine ((hinj.hasSum_iff fun m hm ↦ ?_).mpr hs).congr_fun fun m ↦ ?_
  · rw [ite_dvd_eq_zero hp hm, zero_mul]
  · have hpm : ((p.toPNat' * m : ℕ+) : ℕ) = p * m := by
      rw [PNat.mul_coe, PNat.toPNat'_coe (Nat.pos_of_ne_zero hp)]
    have hK : 2 * π * (p * m) * (z.im / p) = 2 * π * m * z.im := by
      field_simp
    have hE : 2 * π * (p * m) * z.re / p = 2 * π * m * z.re := by
      field_simp
    have hS : (√(z.im / p) : ℂ) * p = √p * √z.im := by
      have hp2 : (√p : ℂ) * √p = p := by
        exact_mod_cast Real.mul_self_sqrt hp'.le
      have hp0 : (√p : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hp').ne'
      rw [Real.sqrt_div' _ hp'.le]
      push_cast
      field_simp
      linear_combination -√z.im * hp2
    simp only [Function.comp_apply, hpm, dvd_mul_right, ite_true, Nat.cast_mul, hK, hE]
    linear_combination -(c (p.toPNat' * m) * (Complex.I * r).besselK (2 * π * m * z.im) *
      e (2 * π * m * z.re)) * hS

lemma maassUpOperator_apply :
    maassUpOperator p F z = ∑ j ∈ Finset.range p, (F ∘ ofComplex) ((z + j) / p) := by
  simp only [maassUpOperator, maassLevelLower, ModularGroup.coe_T_zpow_smul_eq, Int.cast_natCast,
    Function.comp_apply]

/-- **The cosine coefficients of `U_p F`**: if `F` has the cosine expansion with coefficients
`c(n)`, then `(U F)(z) = ∑_{j < p} F((z + j)/p)` has the cosine expansion with coefficients
`√p c(pn)`, the terms with `p ∤ n` cancelling in the sum over `j`. -/
lemma HasMaassCosineExpansion.maassUpOperator (hp : p ≠ 0)
    (h : HasMaassCosineExpansion (F ∘ ofComplex) r c) :
    HasMaassCosineExpansion (maassUpOperator p F ∘ ofComplex) r fun m ↦ √p * c (p.toPNat' * m) := by
  intro w
  simpa [maassUpOperator_apply] using hasSum_sum_range_comp_div (f := F ∘ ofComplex) w hp
    (sum_range_cos_two_pi_mul hp) fun w ↦ by simpa using h w

/-- **The sine coefficients of `U_p F`**: if `F` has the sine expansion with coefficients `c(n)`,
then `(U F)(z) = ∑_{j < p} F((z + j)/p)` has the sine expansion with coefficients `√p c(pn)`. -/
lemma HasMaassSineExpansion.maassUpOperator (hp : p ≠ 0)
    (h : HasMaassSineExpansion (F ∘ ofComplex) r c) :
    HasMaassSineExpansion (maassUpOperator p F ∘ ofComplex) r fun m ↦ √p * c (p.toPNat' * m) := by
  intro w
  simpa [maassUpOperator_apply] using hasSum_sum_range_comp_div (f := F ∘ ofComplex) w hp
    (sum_range_sin_two_pi_mul hp) fun w ↦ by simpa using h w

lemma coeff_mul_mul_eq_of_coprime (hp : p.Prime) (hpN : p ∣ N)
    (hrec : ∀ ℓ : ℕ, ℓ.Prime → ¬ℓ ∣ N → ∃ e : ℂ, ∀ m : ℕ+, c (ℓ.toPNat' * m) +
      (if ℓ ∣ (m : ℕ) then c ((m : ℕ) / ℓ).toPNat' else 0) = e * c m) (hn : (n : ℕ).Coprime N) :
    c (p.toPNat' * n) * c 1 = c p.toPNat' * c n := by
  refine sub_eq_zero.mp <| coeff_eq_zero_of_coprime
    (c := fun m ↦ c (p.toPNat' * m) * c 1 - c p.toPNat' * c m) (by simp) (fun ℓ hℓ hℓN ↦ ?_) hn
  rcases hrec ℓ hℓ hℓN with ⟨e, he⟩
  refine ⟨e, fun m ↦ ?_⟩
  have hℓp : ¬ℓ ∣ p := fun h ↦ hℓN <| ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp h) ▸ hpN
  have hdvd : ℓ ∣ ((p.toPNat' * m : ℕ+) : ℕ) ↔ ℓ ∣ (m : ℕ) := by
    rw [PNat.mul_coe, PNat.toPNat'_coe hp.pos]
    exact ⟨fun h ↦ (hℓ.dvd_mul.mp h).resolve_left hℓp, fun h ↦ h.mul_left p⟩
  have h1 : c (ℓ.toPNat' * (p.toPNat' * m)) + (if ℓ ∣ ((p.toPNat' * m : ℕ+) : ℕ) then
      c (((p.toPNat' * m : ℕ+) : ℕ) / ℓ).toPNat' else 0) = e * c (p.toPNat' * m) :=
    he (p.toPNat' * m)
  have h2 : c (ℓ.toPNat' * m) + (if ℓ ∣ (m : ℕ) then c ((m : ℕ) / ℓ).toPNat' else 0) = e * c m :=
    he m
  simp only [hdvd] at h1
  rw [mul_left_comm] at h1
  split_ifs at h1 h2 ⊢ with hℓm
  · have hm : 0 < (m : ℕ) / ℓ := Nat.div_pos (Nat.le_of_dvd m.pos hℓm) hℓ.pos
    have hdiv : (((p.toPNat' * m : ℕ+) : ℕ) / ℓ).toPNat' = p.toPNat' * ((m : ℕ) / ℓ).toPNat' := by
      refine PNat.eq ?_
      rw [PNat.mul_coe, PNat.mul_coe, PNat.toPNat'_coe hp.pos, PNat.toPNat'_coe hm,
        Nat.mul_div_assoc _ hℓm, PNat.toPNat'_coe (Nat.mul_pos hp.pos hm)]
    rw [hdiv] at h1
    linear_combination c 1 * h1 - c p.toPNat' * h2
  · linear_combination c 1 * h1 - c p.toPNat' * h2

/-- **For `p ∣ N`, the Hecke operator `T_p` is `U_p`**: the trivial character modulo `N` vanishes at
`p`, so `T_p φ(w) = p^{-1/2} ∑_{j < p} φ((w + j)/p)`. -/
lemma maassHeckeOperatorChar_one_of_dvd (hp : p.Prime) (hpN : p ∣ N) (φ : ℂ → ℂ) (w : ℂ) :
    maassHeckeOperatorChar (1 : DirichletCharacter ℂ N) p φ w =
      ((√p)⁻¹ : ℝ) * ∑ j ∈ Finset.range p, φ ((w + j) / p) := by
  have h : (1 : DirichletCharacter ℂ N) p = 0 := MulChar.map_nonunit _ fun hu ↦
    hp.one_lt.ne' (((ZMod.isUnit_iff_coprime p N).mp hu).eq_one_of_dvd hpN)
  rw [maassHeckeOperatorChar, h, zero_mul, zero_add]

variable [NeZero N]

/-- **For `p ∣ N`, an even Maass newform is an eigenfunction of `U_p` with eigenvalue
`c(p) / c(1)`**: for a Maass newform `F` on `Γ₀(N)`, `N ≠ 0`, with trivial character and the
cosine expansion with coefficients `c(n)`, and a prime `p ∣ N`,
`p^{-1/2} ∑_{j < p} F((z + j)/p) = (c(p) / c(1)) F(z)`. The difference is old by the Main Lemma,
its coefficients `c(pn) - (c(p) / c(1)) c(n)` vanishing at every `n` prime to `N`, and new, as
`U_p` preserves the new space. -/
lemma IsMaassNewform.smul_maassUpOperator_eq_of_cosine (hF : IsMaassNewform N 1 eigenvalue F)
    (hc : HasMaassCosineExpansion (F ∘ ofComplex) r c) (hp : p.Prime) (hpN : p ∣ N) :
    (√p : ℂ)⁻¹ • maassUpOperator p F = (c p.toPNat' / c 1) • F := by
  have : Fact p.Prime := ⟨hp⟩
  have hc1 : c 1 ≠ 0 := hF.coeff_one_ne_zero_of_cosine hc
  have hp0 : (√p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne'
  have hH : HasMaassCosineExpansion
      (((√p : ℂ)⁻¹ • maassUpOperator p F - (c p.toPNat' / c 1) • F) ∘ ofComplex) r
      fun m ↦ c (p.toPNat' * m) - c p.toPNat' / c 1 * c m := fun w ↦ by
    refine ((((hc.maassUpOperator hp.ne_zero) w).mul_left (√p : ℂ)⁻¹).sub
      ((hc w).mul_left (c p.toPNat' / c 1))).congr_fun fun m ↦ ?_
    field_simp
  have hold : (√p : ℂ)⁻¹ • maassUpOperator p F - (c p.toPNat' / c 1) • F ∈
      maassOldSpace N 1 eigenvalue := by
    refine mem_maassOldSpace_of_hasMaassCosineExpansion (sub_mem (Submodule.smul_mem _ _
      (maassUpOperator_mem_maassSpace_of_dvd hpN hF.1.1)) (Submodule.smul_mem _ _ hF.1.1)) hH
      fun n hn ↦ ?_
    have h : c (p.toPNat' * n) * c 1 = c p.toPNat' * c n :=
      coeff_mul_mul_eq_of_coprime hp hpN (fun ℓ hℓ hℓN ↦
        (hF.exists_maassHeckeOperator_eq hℓ hℓN).imp fun _ he ↦ hc.coeff_mul_add_eq hℓ he.2) hn
    field_simp
    linear_combination h
  have hnew :
      (√p : ℂ)⁻¹ • maassUpOperator p F - (c p.toPNat' / c 1) • F ∈ maassNewSpace N 1 eigenvalue :=
    sub_mem (Submodule.smul_mem _ _ (maassUpOperator_mem_maassNewSpace hpN hF.1))
      (Submodule.smul_mem _ _ hF.1)
  exact sub_eq_zero.mp <| Submodule.disjoint_def.mp
    (disjoint_maassOldSpace_maassNewSpace N 1 eigenvalue) _ hold hnew

/-- **For `p ∣ N`, an odd Maass newform is an eigenfunction of `U_p` with eigenvalue
`c(p) / c(1)`**: for a Maass newform `F` on `Γ₀(N)`, `N ≠ 0`, with trivial character and the sine
expansion with coefficients `c(n)`, and a prime `p ∣ N`,
`p^{-1/2} ∑_{j < p} F((z + j)/p) = (c(p) / c(1)) F(z)`. -/
lemma IsMaassNewform.smul_maassUpOperator_eq_of_sine (hF : IsMaassNewform N 1 eigenvalue F)
    (hc : HasMaassSineExpansion (F ∘ ofComplex) r c) (hp : p.Prime) (hpN : p ∣ N) :
    (√p : ℂ)⁻¹ • maassUpOperator p F = (c p.toPNat' / c 1) • F := by
  have : Fact p.Prime := ⟨hp⟩
  have hc1 : c 1 ≠ 0 := hF.coeff_one_ne_zero_of_sine hc
  have hp0 : (√p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne'
  have hH : HasMaassSineExpansion
      (((√p : ℂ)⁻¹ • maassUpOperator p F - (c p.toPNat' / c 1) • F) ∘ ofComplex) r
      fun m ↦ c (p.toPNat' * m) - c p.toPNat' / c 1 * c m := fun w ↦ by
    refine ((((hc.maassUpOperator hp.ne_zero) w).mul_left (√p : ℂ)⁻¹).sub
      ((hc w).mul_left (c p.toPNat' / c 1))).congr_fun fun m ↦ ?_
    field_simp
  have hold : (√p : ℂ)⁻¹ • maassUpOperator p F - (c p.toPNat' / c 1) • F ∈
      maassOldSpace N 1 eigenvalue := by
    refine mem_maassOldSpace_of_hasMaassSineExpansion (sub_mem (Submodule.smul_mem _ _
      (maassUpOperator_mem_maassSpace_of_dvd hpN hF.1.1)) (Submodule.smul_mem _ _ hF.1.1)) hH
      fun n hn ↦ ?_
    have h : c (p.toPNat' * n) * c 1 = c p.toPNat' * c n :=
      coeff_mul_mul_eq_of_coprime hp hpN (fun ℓ hℓ hℓN ↦
        (hF.exists_maassHeckeOperator_eq hℓ hℓN).imp fun _ he ↦ hc.coeff_mul_add_eq hℓ he.2) hn
    field_simp
    linear_combination h
  have hnew :
      (√p : ℂ)⁻¹ • maassUpOperator p F - (c p.toPNat' / c 1) • F ∈ maassNewSpace N 1 eigenvalue :=
    sub_mem (Submodule.smul_mem _ _ (maassUpOperator_mem_maassNewSpace hpN hF.1))
      (Submodule.smul_mem _ _ hF.1)
  exact sub_eq_zero.mp <| Submodule.disjoint_def.mp
    (disjoint_maassOldSpace_maassNewSpace N 1 eigenvalue) _ hold hnew

/-- **`c(p) / c(1)` is the `T_p`-eigenvalue of an even Maass newform at every prime `p`** (LMFDB
`mf.maass.mwf.fourierexpansion`): for a Maass newform `F` on `Γ₀(N)`, `N ≠ 0`, with trivial
character and the cosine expansion with coefficients `c(n)`, `T_p F = (c(p) / c(1)) F` for the
Hecke operator `T_p` of `maassHeckeOperatorChar`, which is `U_p` for `p ∣ N`
(`maassHeckeOperatorChar_one_of_dvd`). -/
lemma IsMaassNewform.maassHeckeOperatorChar_eq_of_cosine (hp : p.Prime)
    (hF : IsMaassNewform N 1 eigenvalue F) (hc : HasMaassCosineExpansion (F ∘ ofComplex) r c) :
    maassHeckeOperatorChar (1 : DirichletCharacter ℂ N) p (F ∘ ofComplex) z =
      c ⟨p, hp.pos⟩ / c 1 * F z := by
  have hpP : p.toPNat' = ⟨p, hp.pos⟩ := PNat.eq (PNat.toPNat'_coe hp.pos)
  by_cases hpN : p ∣ N
  · have h : (√p : ℂ)⁻¹ * maassUpOperator p F z = c p.toPNat' / c 1 * F z :=
      congrFun (hF.smul_maassUpOperator_eq_of_cosine hc hp hpN) z
    rw [maassHeckeOperatorChar_one_of_dvd hp hpN, ← maassUpOperator_apply, Complex.ofReal_inv,
      ← hpP]
    exact h
  · rcases hF.exists_maassHeckeOperator_eq hp hpN with ⟨e, -, he⟩
    rw [maassHeckeOperatorChar_one (hp.coprime_iff_not_dvd.mpr hpN), he z z.im_pos,
      hc.coeff_prime_eq_mul hp he, mul_div_cancel_right₀ _ (hF.coeff_one_ne_zero_of_cosine hc),
      Function.comp_apply, ofComplex_apply]

/-- **`c(p) / c(1)` is the `T_p`-eigenvalue of an odd Maass newform at every prime `p`** (LMFDB
`mf.maass.mwf.fourierexpansion`): for a Maass newform `F` on `Γ₀(N)`, `N ≠ 0`, with trivial
character and the sine expansion with coefficients `c(n)`, `T_p F = (c(p) / c(1)) F` for the Hecke
operator `T_p` of `maassHeckeOperatorChar`, which is `U_p` for `p ∣ N`. -/
lemma IsMaassNewform.maassHeckeOperatorChar_eq_of_sine (hp : p.Prime)
    (hF : IsMaassNewform N 1 eigenvalue F) (hc : HasMaassSineExpansion (F ∘ ofComplex) r c) :
    maassHeckeOperatorChar (1 : DirichletCharacter ℂ N) p (F ∘ ofComplex) z =
      c ⟨p, hp.pos⟩ / c 1 * F z := by
  have hpP : p.toPNat' = ⟨p, hp.pos⟩ := PNat.eq (PNat.toPNat'_coe hp.pos)
  by_cases hpN : p ∣ N
  · have h : (√p : ℂ)⁻¹ * maassUpOperator p F z = c p.toPNat' / c 1 * F z :=
      congrFun (hF.smul_maassUpOperator_eq_of_sine hc hp hpN) z
    rw [maassHeckeOperatorChar_one_of_dvd hp hpN, ← maassUpOperator_apply, Complex.ofReal_inv,
      ← hpP]
    exact h
  · rcases hF.exists_maassHeckeOperator_eq hp hpN with ⟨e, -, he⟩
    rw [maassHeckeOperatorChar_one (hp.coprime_iff_not_dvd.mpr hpN), he z z.im_pos,
      hc.coeff_prime_eq_mul hp he, mul_div_cancel_right₀ _ (hF.coeff_one_ne_zero_of_sine hc),
      Function.comp_apply, ofComplex_apply]

/-- **The Fourier expansion of a Maass cusp newform** (LMFDB `mf.maass.mwf.fourierexpansion`): a
Maass cusp newform `F` of weight `0` on `Γ₀(N)`, `N ≠ 0`, with spectral parameter `R` has the
Fourier expansion `F(x + iy) = ∑_{n ∈ ℤ} a(n) √y K_{iR}(2π|n|y) e^{2πinx}`, with `a(0) = 0`. -/
lemma IsMaassCuspNewform.exists_hasMaassFourierExpansion (hF : IsMaassCuspNewform N R F) :
    ∃ a : ℤ → ℂ, a 0 = 0 ∧ HasMaassFourierExpansion (F ∘ ofComplex) R a :=
  exists_hasMaassFourierExpansion_of_mem_maassSpace hF.1.1.1 fun _ ↦ hF.integral_eq_zero

/-- **`c(p) / c(1)` is the `T_p`-eigenvalue of an even Maass cusp newform at every prime `p`**
(LMFDB `mf.maass.mwf.fourierexpansion`), for its coefficients `c = maassCoefficients R F`. -/
lemma IsMaassCuspNewform.maassHeckeOperatorChar_eq_of_even (hF : IsMaassCuspNewform N R F)
    (hs : IsEvenMaassForm (F ∘ ofComplex)) (hp : p.Prime) :
    letI c : ℕ+ → ℂ := maassCoefficients R (F ∘ ofComplex)
    maassHeckeOperatorChar (1 : DirichletCharacter ℂ N) p (F ∘ ofComplex) z =
      c ⟨p, hp.pos⟩ / c 1 * F z :=
  hF.1.maassHeckeOperatorChar_eq_of_cosine z hp (hF.hasMaassCosineExpansion hs)

/-- **`c(p) / c(1)` is the `T_p`-eigenvalue of an odd Maass cusp newform at every prime `p`**
(LMFDB `mf.maass.mwf.fourierexpansion`), for its coefficients `c = maassCoefficients R F`. -/
lemma IsMaassCuspNewform.maassHeckeOperatorChar_eq_of_odd (hF : IsMaassCuspNewform N R F)
    (hs : IsOddMaassForm (F ∘ ofComplex)) (hp : p.Prime) :
    letI c : ℕ+ → ℂ := maassCoefficients R (F ∘ ofComplex)
    maassHeckeOperatorChar (1 : DirichletCharacter ℂ N) p (F ∘ ofComplex) z =
      c ⟨p, hp.pos⟩ / c 1 * F z :=
  hF.1.maassHeckeOperatorChar_eq_of_sine z hp (hF.hasMaassSineExpansion hs)

/-- **The coefficient `c(p)` of an even Maass cusp newform is its Hecke eigenvalue** (LMFDB
`mf.maass.mwf.fourierexpansion`): for an even Maass cusp newform `F` of weight `0` on `Γ₀(N)`,
`N ≠ 0`, with trivial character, its normalisation `f` by `c(1) = 1` (`maassNormalisedNewform`)
and every prime `p`, `T_p f = c(p) f` for the coefficient `c(p)` of the cosine expansion of `f` and
the Hecke operator `T_p` of `maassHeckeOperatorChar`, which is `U_p` for `p ∣ N`. -/
lemma IsMaassCuspNewform.maassHeckeOperatorChar_maassNormalisedNewform_of_even
    (hF : IsMaassCuspNewform N R F) (hs : IsEvenMaassForm (F ∘ ofComplex)) (hp : p.Prime) :
    letI f : ℍ → ℂ := maassNormalisedNewform R F
    maassHeckeOperatorChar (1 : DirichletCharacter ℂ N) p (f ∘ ofComplex) z =
      maassCoefficients R (f ∘ ofComplex) ⟨p, hp.pos⟩ * f z := by
  have hc : HasMaassCosineExpansion (F ∘ ofComplex) R (maassCoefficients R (F ∘ ofComplex)) :=
    hF.hasMaassCosineExpansion hs
  rw [(hF.normalisedNewform_of_even hs).1.maassHeckeOperatorChar_eq_of_cosine z hp
    hc.normalisedNewform, hc.maassCoefficients_normalisedNewform,
    div_self (hF.maassCoefficients_one_ne_zero_of_even hs), div_one]

/-- **The coefficient `c(p)` of an odd Maass cusp newform is its Hecke eigenvalue** (LMFDB
`mf.maass.mwf.fourierexpansion`): for an odd Maass cusp newform `F` of weight `0` on `Γ₀(N)`,
`N ≠ 0`, with trivial character, its normalisation `f` by `c(1) = 1` (`maassNormalisedNewform`)
and every prime `p`, `T_p f = c(p) f` for the coefficient `c(p)` of the sine expansion of `f` and
the Hecke operator `T_p` of `maassHeckeOperatorChar`, which is `U_p` for `p ∣ N`. -/
lemma IsMaassCuspNewform.maassHeckeOperatorChar_maassNormalisedNewform_of_odd
    (hF : IsMaassCuspNewform N R F) (hs : IsOddMaassForm (F ∘ ofComplex)) (hp : p.Prime) :
    letI f : ℍ → ℂ := maassNormalisedNewform R F
    maassHeckeOperatorChar (1 : DirichletCharacter ℂ N) p (f ∘ ofComplex) z =
      maassCoefficients R (f ∘ ofComplex) ⟨p, hp.pos⟩ * f z := by
  have hc : HasMaassSineExpansion (F ∘ ofComplex) R (maassCoefficients R (F ∘ ofComplex)) :=
    hF.hasMaassSineExpansion hs
  rw [(hF.normalisedNewform_of_odd hs).1.maassHeckeOperatorChar_eq_of_sine z hp
    hc.normalisedNewform, hc.maassCoefficients_normalisedNewform,
    div_self (hF.maassCoefficients_one_ne_zero_of_odd hs), div_one]

end UpperHalfPlane
