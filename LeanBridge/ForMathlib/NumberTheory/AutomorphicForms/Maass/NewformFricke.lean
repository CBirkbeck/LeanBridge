import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.NewformParity

/-!
# The Fricke sign of a Maass newform

Let `F` be a Maass cusp newform of weight `0` on `Γ₀(N)`, `N ≠ 0`, with trivial character
(`UpperHalfPlane.IsMaassCuspNewform`), and suppose that `F` is even or odd. Then the **Fricke
involution** `z ↦ -1/(Nz)`, the action of Tau Ceti's matrix `TauCeti.frickeGL ℝ N`, maps `F` to
`± F`: there is a sign `w = ± 1`, the **Fricke sign** `UpperHalfPlane.maassFrickeSign N F`, with
`F(-1/(Nz)) = w F(z)` for every `z ∈ ℍ`. This is the symmetry behind the functional equation
`s ↦ 1 - s` of the `L`-function of `F`, whose sign is `w` for an even and `-w` for an odd `F`.

The proof is by multiplicity one for a given parity. The function `F(-1/(Nz))` lies in the new space
(`UpperHalfPlane.comp_frickeGL_smul_mem_maassNewSpace`), has the parity of `F` and the same Hecke
eigenvalues at the primes `p ∤ N`, and its constant term at `∞` vanishes, being that of `F` at the
cusp `0`. So both functions have a cosine expansion (a sine expansion), with coefficients `c(n)` of
`F` and `c'(n)` of the other, `c(1) ≠ 0` and `c(1) c'(n) = c'(1) c(n)` for every `n` prime to `N`.
So `c(1) F(-1/(Nz)) - c'(1) F(z)` is old by the Main Lemma of Atkin and Lehner, and new, hence `0`.

For a cusp newform `F` with no hypothesis on the parity, `F(-1/(Nz)) = w⁺ F⁺(z) + w⁻ F⁻(z)` with the
signs of the even and odd parts of `F`, and it is a cusp newform again. One of the two parts is `0`,
as every cusp newform is even or odd. This is proved in a later file
(`UpperHalfPlane.IsMaassCuspNewform.isEvenMaassForm_or_isOddMaassForm`).

## Main definitions

* `UpperHalfPlane.maassFrickeSign`: the Fricke sign, as the quotient `⟨F(-1/(Nz)), F⟩ / ⟨F, F⟩` of
  Petersson inner products.

## Main results

* `UpperHalfPlane.IsMaassCuspNewform.apply_frickeGL_smul`: `F(-1/(Nz)) = w F(z)` for an even or odd
  cusp newform `F` and its Fricke sign `w`.
* `UpperHalfPlane.IsMaassCuspNewform.maassFrickeSign_eq_one_or_neg_one`: `w = 1` or `w = -1`.
* `UpperHalfPlane.maassFrickeSign_eq`: if `F(-1/(Nz)) = w F(z)` for every `z ∈ ℍ`, for a nonzero
  Maass form `F`, then the Fricke sign of `F` is `w`.
* `UpperHalfPlane.maassFrickeSign_smul`: the nonzero multiples of `F` have the Fricke sign of `F`.
* `UpperHalfPlane.IsMaassHeckeEquivalent.coeff_one_smul_eq_of_cosine`,
  `UpperHalfPlane.IsMaassHeckeEquivalent.coeff_one_smul_eq_of_sine`: multiplicity one for a given
  parity, `c(1) G = c'(1) F` for `F` and `G` in the new space with the same Hecke eigenvalues away
  from `N`.
* `UpperHalfPlane.IsMaassNewform.isMaassHeckeEquivalent_comp_frickeGL_smul`,
  `UpperHalfPlane.IsMaassCuspNewform.integral_comp_frickeGL_smul_eq_zero`: `F(-1/(Nz))` has the
  Hecke eigenvalues of `F` away from `N`, and its constant term at `∞` vanishes if `F` is a cusp
  newform.
* `UpperHalfPlane.IsMaassNewform.comp_frickeGL_smul`,
  `UpperHalfPlane.IsMaassCuspNewform.comp_frickeGL_smul`: the Fricke involution maps newforms to
  newforms and cusp newforms to cusp newforms.
* `UpperHalfPlane.IsMaassCuspNewform.comp_frickeGL_smul_eq`: the formula for `F(-1/(Nz))` by the
  even and odd parts of a cusp newform `F` and their Fricke signs.

## References

* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160.
* H. Iwaniec, *Spectral methods of automorphic forms*, second edition, Chapter 8.
-/

open MeasureTheory TauCeti

namespace UpperHalfPlane

variable {N : ℕ} [NeZero N] {F G : ℍ → ℂ} {eigenvalue R a b w : ℂ} {y : ℝ} {c c' : ℕ+ → ℂ}

/-- **Multiplicity one for even forms in the new space**: let `F` and `G` be in the new space of
`M(N, 1, λ)`, `N ≠ 0`, with the same Hecke eigenvalues at the primes `p ∤ N` and with cosine
expansions with coefficients `c(n)` and `c'(n)`. Then `c(1) G = c'(1) F`. -/
lemma IsMaassHeckeEquivalent.coeff_one_smul_eq_of_cosine (h : IsMaassHeckeEquivalent N F G)
    (hF : F ∈ maassNewSpace N 1 eigenvalue) (hG : G ∈ maassNewSpace N 1 eigenvalue)
    (hcF : HasMaassCosineExpansion (F ∘ ofComplex) R c)
    (hcG : HasMaassCosineExpansion (G ∘ ofComplex) R c') : c 1 • G = c' 1 • F :=
  eq_of_mem_maassNewSpace_of_cosine (Submodule.smul_mem _ _ hG) (Submodule.smul_mem _ _ hF)
    (hcG.const_mul (c 1)) (hcF.const_mul (c' 1)) fun _ ↦
      h.coeff_one_mul_eq_of_coprime (.inl hcF) (.inl hcG)

/-- **Multiplicity one for odd forms in the new space**: let `F` and `G` be in the new space of
`M(N, 1, λ)`, `N ≠ 0`, with the same Hecke eigenvalues at the primes `p ∤ N` and with sine
expansions with coefficients `c(n)` and `c'(n)`. Then `c(1) G = c'(1) F`. -/
lemma IsMaassHeckeEquivalent.coeff_one_smul_eq_of_sine (h : IsMaassHeckeEquivalent N F G)
    (hF : F ∈ maassNewSpace N 1 eigenvalue) (hG : G ∈ maassNewSpace N 1 eigenvalue)
    (hcF : HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hcG : HasMaassSineExpansion (G ∘ ofComplex) R c') : c 1 • G = c' 1 • F :=
  eq_of_mem_maassNewSpace_of_sine (Submodule.smul_mem _ _ hG) (Submodule.smul_mem _ _ hF)
    (hcG.const_mul (c 1)) (hcF.const_mul (c' 1)) fun _ ↦
      h.coeff_one_mul_eq_of_coprime (.inr hcF) (.inr hcG)

/-- **The Fricke involution preserves the Hecke eigenvalues** at the primes `p ∤ N`: those of
`F(-1/(Nz))` are those of `F`, for a newform `F`. -/
lemma IsMaassNewform.isMaassHeckeEquivalent_comp_frickeGL_smul
    (hF : IsMaassNewform N 1 eigenvalue F) :
    IsMaassHeckeEquivalent N F fun τ ↦ F (frickeGL ℝ N • τ) := fun p hp hpN ↦ by
  rcases hF.2.2 p hp hpN with ⟨e, he⟩
  rw [maassHeckeOperatorChar_one (hp.coprime_iff_not_dvd.mpr hpN)] at he
  exact ⟨e, fun τ ↦ ⟨he τ, by rw [maassHeckeOperator_comp_frickeGL_smul τ hp hpN hF.1.1, he]⟩⟩

/-- **The Fricke involution of a newform is a newform**: `z ↦ F(-1/(Nz))` is a Maass newform of
weight `0` on `Γ₀(N)` with trivial character, `N ≠ 0`, if `F` is, with the same eigenvalue. -/
lemma IsMaassNewform.comp_frickeGL_smul (hF : IsMaassNewform N 1 eigenvalue F) :
    IsMaassNewform N 1 eigenvalue fun τ ↦ F (frickeGL ℝ N • τ) :=
  hF.isMaassHeckeEquivalent_comp_frickeGL_smul.isMaassNewform
    (comp_frickeGL_smul_mem_maassNewSpace hF.1) fun h ↦ hF.2.1 <| funext fun τ ↦ by
      simpa using congrFun h (frickeGL ℝ N • τ)

/-- **The constant term of `F(-1/(Nz))` at `∞` vanishes** for a cusp newform `F`, being that of `F`
at the cusp `0`: `-1/(Nz) = S(Nz)`. -/
lemma IsMaassCuspNewform.integral_comp_frickeGL_smul_eq_zero (hF : IsMaassCuspNewform N R F)
    (hy : 0 < y) : ∫ t in (0 : ℝ)..1, F (frickeGL ℝ N • ofComplex (t + y * Complex.I)) = 0 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h (t : ℝ) : frickeGL ℝ N • ofComplex (t + y * Complex.I) =
      ModularGroup.S • ofComplex ((N * t : ℝ) + (N * y : ℝ) * Complex.I) := by
    rw [frickeGL_smul_eq_S_smul]
    refine congrArg (ModularGroup.S • ·) ?_
    ext
    simp [coe_ofComplex_of_im_pos, hy, mul_pos hN hy, mul_assoc]
  simp only [h]
  rw [intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦
    F (ModularGroup.S • ofComplex (t + (N * y : ℝ) * Complex.I))) hN.ne', mul_zero, mul_one,
    hF.2 _ _ (mul_pos hN hy), smul_zero]

variable (N F) in
/-- The **Fricke sign** of a function `F` on `ℍ` for the level `N ≠ 0`: the quotient
`⟨F(-1/(Nz)), F⟩ / ⟨F, F⟩` of Petersson inner products for `Γ₀(N)`. If `F` is a nonzero function in
`M(N, 1, λ)` and `F(-1/(Nz)) = w F(z)` for every `z ∈ ℍ`, then it is `w` (`maassFrickeSign_eq`).
There is such a `w` for an even or odd Maass cusp newform
(`IsMaassCuspNewform.apply_frickeGL_smul`), and it is `1` or `-1`
(`IsMaassCuspNewform.maassFrickeSign_eq_one_or_neg_one`). For other functions the quotient is a junk
value, such as `0` for `F = 0`. -/
noncomputable def maassFrickeSign : ℂ :=
  maassPetersson N (fun τ ↦ F (frickeGL ℝ N • τ)) F / maassPetersson N F F

/-- **The Fricke sign does not change if the function is multiplied by a nonzero constant**. -/
lemma maassFrickeSign_smul (ha : a ≠ 0) : maassFrickeSign N (a • F) = maassFrickeSign N F := by
  have h : (fun τ ↦ (a • F) (frickeGL ℝ N • τ)) = a • fun τ ↦ F (frickeGL ℝ N • τ) := rfl
  rw [maassFrickeSign, h, maassPetersson_smul_smul, maassPetersson_smul_smul,
    mul_div_mul_left _ _ <| mul_ne_zero ha <| (map_ne_zero _).mpr ha, maassFrickeSign]

/-- **The Fricke sign is the eigenvalue of the Fricke involution**: if `F(-1/(Nz)) = w F(z)` for
every `z ∈ ℍ`, for a nonzero `F` in `M(N, 1, λ)`, `N ≠ 0`, then `maassFrickeSign N F = w`. -/
lemma maassFrickeSign_eq (hF : F ∈ maassSpace N 1 eigenvalue) (hF0 : F ≠ 0)
    (hw : ∀ τ : ℍ, F (frickeGL ℝ N • τ) = w * F τ) : maassFrickeSign N F = w := by
  have h : maassPetersson N (fun τ ↦ F (frickeGL ℝ N • τ)) F = w * maassPetersson N F F := by
    simp [maassPetersson, hw, mul_assoc, integral_const_mul]
  rw [maassFrickeSign, h, mul_div_cancel_right₀ _ fun h ↦
    hF0 (eq_zero_of_maassPetersson_self_eq_zero hF h)]

lemma apply_frickeGL_smul_of_smul_eq (hF : F ∈ maassSpace N 1 eigenvalue) (ha : a ≠ 0)
    (h : (a • fun τ ↦ F (frickeGL ℝ N • τ)) = b • F) (τ : ℍ) :
    F (frickeGL ℝ N • τ) = maassFrickeSign N F * F τ := by
  rcases eq_or_ne F 0 with rfl | hF0
  · simp
  · have hw (τ : ℍ) : F (frickeGL ℝ N • τ) = b / a * F τ := by
      have h' : a * F (frickeGL ℝ N • τ) = b * F τ := congrFun h τ
      field_simp
      linear_combination h'
    rw [maassFrickeSign_eq hF hF0 hw, hw]

/-- **The Fricke involution acts on an even or odd cusp newform by its Fricke sign**: for a Maass
cusp newform `F` of weight `0` on `Γ₀(N)` with trivial character, `N ≠ 0`, even or odd,
`F(-1/(Nz)) = w F(z)` for every `z ∈ ℍ`, with `w = maassFrickeSign N F`, which is `1` or `-1`
(`IsMaassCuspNewform.maassFrickeSign_eq_one_or_neg_one`). -/
lemma IsMaassCuspNewform.apply_frickeGL_smul (hF : IsMaassCuspNewform N R F)
    (hs : IsEvenMaassForm (F ∘ ofComplex) ∨ IsOddMaassForm (F ∘ ofComplex)) (τ : ℍ) :
    F (frickeGL ℝ N • τ) = maassFrickeSign N F * F τ := by
  have hW : IsMaassNewform N 1 (maassEigenvalue R) fun τ ↦ F (frickeGL ℝ N • τ) :=
    hF.1.comp_frickeGL_smul
  have h0 (y : ℝ) (hy : 0 < y) :
      ∫ t in (0 : ℝ)..1, ((fun τ ↦ F (frickeGL ℝ N • τ)) ∘ ofComplex) (t + y * Complex.I) = 0 :=
    hF.integral_comp_frickeGL_smul_eq_zero hy
  rcases hs with hs | hs
  · have hsW : IsEvenMaassForm ((fun τ ↦ F (frickeGL ℝ N • τ)) ∘ ofComplex) :=
      isEvenMaassForm_comp_ofComplex_iff.mpr fun τ ↦ by
        rw [frickeGL_smul_maassReflection_smul, isEvenMaassForm_comp_ofComplex_iff.mp hs]
    have hc : HasMaassCosineExpansion (F ∘ ofComplex) R (maassCoefficients R (F ∘ ofComplex)) :=
      hF.hasMaassCosineExpansion hs
    exact apply_frickeGL_smul_of_smul_eq hF.1.1.1 (hF.1.coeff_one_ne_zero_of_cosine hc)
      (hF.1.isMaassHeckeEquivalent_comp_frickeGL_smul.coeff_one_smul_eq_of_cosine hF.1.1 hW.1 hc
        (hW.hasMaassCosineExpansion_of_integral_eq_zero h0 hsW)) τ
  · have hsW : IsOddMaassForm ((fun τ ↦ F (frickeGL ℝ N • τ)) ∘ ofComplex) :=
      isOddMaassForm_comp_ofComplex_iff.mpr fun τ ↦ by
        rw [frickeGL_smul_maassReflection_smul, isOddMaassForm_comp_ofComplex_iff.mp hs]
    have hc : HasMaassSineExpansion (F ∘ ofComplex) R (maassCoefficients R (F ∘ ofComplex)) :=
      hF.hasMaassSineExpansion hs
    exact apply_frickeGL_smul_of_smul_eq hF.1.1.1 (hF.1.coeff_one_ne_zero_of_sine hc)
      (hF.1.isMaassHeckeEquivalent_comp_frickeGL_smul.coeff_one_smul_eq_of_sine hF.1.1 hW.1 hc
        (hW.hasMaassSineExpansion_of_integral_eq_zero h0 hsW)) τ

/-- **The Fricke sign is a sign**: `maassFrickeSign N F` is `1` or `-1` for an even or odd Maass
cusp newform `F` of weight `0` on `Γ₀(N)` with trivial character, `N ≠ 0`, the Fricke involution
being an involution. -/
lemma IsMaassCuspNewform.maassFrickeSign_eq_one_or_neg_one (hF : IsMaassCuspNewform N R F)
    (hs : IsEvenMaassForm (F ∘ ofComplex) ∨ IsOddMaassForm (F ∘ ofComplex)) :
    maassFrickeSign N F = 1 ∨ maassFrickeSign N F = -1 := by
  rcases Function.ne_iff.mp hF.1.2.1 with ⟨τ, hτ⟩
  refine mul_self_eq_one_iff.mp <| mul_right_cancel₀ hτ ?_
  rw [mul_assoc, ← hF.apply_frickeGL_smul hs, ← hF.apply_frickeGL_smul hs,
    frickeGL_smul_frickeGL_smul, one_mul]

/-- **The Fricke involution of a cusp newform**, with no hypothesis on its parity: `F(-1/(Nz))` is
`w⁺ F⁺(z) + w⁻ F⁻(z)`, with the Fricke signs `w⁺` and `w⁻` of the even and odd parts `F⁺` and `F⁻`
of `F`. -/
lemma IsMaassCuspNewform.comp_frickeGL_smul_eq (hF : IsMaassCuspNewform N R F) :
    (fun τ ↦ F (frickeGL ℝ N • τ)) = maassFrickeSign N (maassEvenPart F) • maassEvenPart F +
      maassFrickeSign N (maassOddPart F) • maassOddPart F := by
  have hE (τ : ℍ) : maassEvenPart F (frickeGL ℝ N • τ) =
      maassFrickeSign N (maassEvenPart F) * maassEvenPart F τ := by
    rcases eq_or_ne (maassEvenPart F) 0 with h | h
    · simp [h]
    · exact (hF.evenPart h).apply_frickeGL_smul (.inl <| isEvenMaassForm_maassEvenPart F) τ
  have hO (τ : ℍ) : maassOddPart F (frickeGL ℝ N • τ) =
      maassFrickeSign N (maassOddPart F) * maassOddPart F τ := by
    rcases eq_or_ne (maassOddPart F) 0 with h | h
    · simp [h]
    · exact (hF.oddPart h).apply_frickeGL_smul (.inr <| isOddMaassForm_maassOddPart F) τ
  funext τ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hE, ← hO, ← Pi.add_apply, maassEvenPart_add_maassOddPart]

/-- **The Fricke involution of a cusp newform is a cusp newform**: `z ↦ F(-1/(Nz))` is a Maass cusp
newform of weight `0` on `Γ₀(N)` with trivial character, `N ≠ 0`, if `F` is, with the same spectral
parameter. -/
lemma IsMaassCuspNewform.comp_frickeGL_smul (hF : IsMaassCuspNewform N R F) :
    IsMaassCuspNewform N R fun τ ↦ F (frickeGL ℝ N • τ) := by
  have hJ : (fun τ ↦ F (maassReflection • τ)) ∈ maassCuspidalSpace N 1 :=
    hF.comp_maassReflection_smul.mem_maassCuspidalSpace
  have h : (fun τ ↦ F (frickeGL ℝ N • τ)) ∈ maassCuspidalSpace N 1 := by
    rw [hF.comp_frickeGL_smul_eq, maassEvenPart_eq_smul_add_smul, maassOddPart_eq_smul_add_smul]
    exact add_mem (Submodule.smul_mem _ _ <| add_mem
      (Submodule.smul_mem _ _ hF.mem_maassCuspidalSpace) (Submodule.smul_mem _ _ hJ)) <|
        Submodule.smul_mem _ _ <| add_mem
          (Submodule.smul_mem _ _ hF.mem_maassCuspidalSpace) (Submodule.smul_mem _ _ hJ)
  exact ⟨hF.1.comp_frickeGL_smul, h.2.2.2⟩

end UpperHalfPlane
