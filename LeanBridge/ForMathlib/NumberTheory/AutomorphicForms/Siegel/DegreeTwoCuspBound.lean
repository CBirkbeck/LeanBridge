import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoCuspExpansion
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoLeadingFormOrder
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoTaylorSlash
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaChi19NeZero

/-!
# The leading forms of Siegel modular forms of degree 2 on `Γ₀(N)` at the cusps

Let `F` be a Siegel modular form of degree 2 and weight `k` on `Γ₀(N)` with a character `ψ` through
`det D (mod N)` (`SiegelUpperHalfSpace.Ibukiyama.IsDetModCharacter`), with Taylor expansion
`F(τ, z; z, ω) = ∑ f_i(τ, ω) z^i` at `z = 0`, and suppose that `f_i = 0` for every `i < ν`. Let
`σ = (a, b; c, d) ∈ SL(2, ℤ)` and `λ = N / gcd(N, c)`. The function
`Gσ(τ, z; z, ω) = (F ∣_k ι₂(σ))(τ, z; z, λω)` (`SiegelUpperHalfSpace.Ibukiyama.cuspSlash`) has a
Fourier expansion `∑ a(n, r, m) e^{2πi(nτ + rz + mω)}` with Koecher's support and
`a(n + λ(rl + ml²), r + 2ml, m) = a(n, r, m)`, so its Fourier–Jacobi coefficients `φ_m(τ, ·)` are
theta functions of level `2m` for the lattice `ℤλτ + ℤ`. Its Taylor coefficients are those of
`F ∣_k ι₂(σ)` at `λω`, which vanish for `i < ν`, the `ν`-th being `(f_ν(τ, ·) ∣_{k + ν} σ)(λω)`, and
the zero bound for theta functions gives `φ_m = 0` for `2m < ν`. Hence
`(f_ν(τ, ·) ∣_{k + ν} σ)(ω) = O(e^{-2π⌈ν/2⌉ Im(ω)/λ})` as `Im(ω) → ∞`: the expansion of the leading
form `f_ν(τ, ·)` at the cusp `σ∞` in powers of `e^{2πiω/λ}` starts at `⌈ν/2⌉`.

The element `R = (U, 0; 0, U)` of `Γ₀(N)`, `U = diag(1, -1)`, commutes with `ι₂(σ)` and maps
`(τ, z; z, ω)` to `(τ, -z; -z, ω)` with automorphy factor `det U = -1`, so
`Gσ(RZ) = ψ(R) (-1)^k Gσ(Z)`. If `ψ(R) (-1)^k = -1`, as for odd `k` and trivial `ψ`, then
`a(n, -r, m) = -a(n, r, m)`, the `φ_m(τ, ·)` are odd, and the bound for odd theta functions gives
`φ_m = 0` for `2m < ν + 3`: the expansion starts at `⌊ν/2⌋ + 2`. In every case `f_ν(τ, ·)` is
bounded at every cusp, and `F ∣_k ι₂(g) = F` for `g ∈ Γ₁(N)`, so `f_ν(τ, ·)` is a modular form of
weight `k + ν` on `Γ₁(N)`.

## Main results

* `SiegelUpperHalfSpace.Ibukiyama.degreeTwoCoeff_cuspSlash_neg`: `a(n, -r, m) = -a(n, r, m)` if
  `ψ(R) (-1)^k = -1`.
* `SiegelUpperHalfSpace.Ibukiyama.isBigO_taylorCoeff_slash`: the bound `O(e^{-2π⌈ν/2⌉ Im(ω)/λ})` at
  the cusp `σ∞`.
* `SiegelUpperHalfSpace.Ibukiyama.isBigO_taylorCoeff_slash_of_odd`: the bound
  `O(e^{-2π(⌊ν/2⌋ + 2) Im(ω)/λ})` if `ψ(R) (-1)^k = -1`.
* `SiegelUpperHalfSpace.Ibukiyama.leadingFormGamma1`: the leading form `f_ν(τ, ·)`, a modular form
  of weight `k + ν` on `Γ₁(N)`.
-/

open Asymptotics Complex Filter Matrix Real SymplecticGroup Topology

open UpperHalfPlane hiding I

open scoped MatrixGroups ModularForm

namespace SiegelUpperHalfSpace

variable {k : ℤ} {N i l ν : ℕ} [NeZero l] {ψ : Ibukiyama.gamma0 N →* ℂˣ} (σ : SL(2, ℤ))
    {F G : SiegelUpperHalfSpace (Fin 2) → ℂ} {τ ω ω' : ℍ}

/-- The Taylor coefficients of `(τ, z; z, ω) ↦ G(τ, z; z, lω)` along the diagonal are `f_i(τ, lω)`,
for the Taylor coefficients `f_i` of `G`. -/
lemma taylorCoeff_scaleSecond (h : (ω' : ℂ) = l * ω) :
    taylorCoeff (scaleSecond l G) i τ ω = taylorCoeff G i τ ω' := by
  have e : (fun z ↦ extend (scaleSecond l G) !![(τ : ℂ), z; z, ω]) =ᶠ[𝓝 0]
      fun z ↦ extend G !![(τ : ℂ), z; z, ω'] := by
    filter_upwards [(isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by simpa using mul_pos τ.im_pos ω.im_pos : (0 : ℂ) ∈ {z : ℂ | z.im ^ 2 < τ.im * ω.im})]
      with z hz
    rw [← ofEntries_val τ z ω τ.im_pos hz, extend_val, scaleSecond, ← extend_val G]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [ofEntries, h]
  rw [taylorCoeff, e.iteratedDeriv_eq i, taylorCoeff]

/-- If `f(ω) = ∑_{m ≥ 0} d(m) e^{2πimω}` on `ℍ` with `d(m) = 0` for every `m < m₀`, then
`f(ω) = O(e^{-2πm₀ Im(ω)})` as `Im(ω) → ∞`. -/
lemma isBigO_rexp_of_hasSum {d : ℕ → ℂ} {f : ℍ → ℂ} {m₀ : ℕ}
    (hf : ∀ ω : ℍ, HasSum (fun m : ℕ ↦ d m * cexp (2 * π * I * m * ω)) (f ω))
    (hd : ∀ m < m₀, d m = 0) : f =O[atImInfty] fun ω ↦ rexp (-2 * π * m₀ * ω.im) := by
  have hs : Summable fun m : ℕ ↦ ‖d m‖ * rexp (-2 * π * m) :=
    (summable_norm_iff.mpr (hf UpperHalfPlane.I).summable).congr fun m ↦ by
      simp [Complex.norm_exp]
  refine IsBigO.of_bound ((∑' m, ‖d m‖ * rexp (-2 * π * m)) * rexp (2 * π * m₀)) ?_
  filter_upwards [tendsto_comap.eventually_ge_atTop 1] with ω (hω : 1 ≤ ω.im)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  refine (hf ω).norm_le_of_bounded (hs.hasSum.mul_right _) fun m ↦ ?_
  rcases lt_or_ge m m₀ with hm | hm
  · simp [hd m hm]
  rw [norm_mul, Complex.norm_exp, mul_assoc ‖d m‖, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have hre : (2 * π * I * m * ω : ℂ).re = -2 * π * m * ω.im := by
    simp
  have hm' : (m₀ : ℝ) ≤ m := Nat.cast_le.mpr hm
  rw [hre]
  nlinarith [mul_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr hm')) (sub_nonneg.mpr hω)]

namespace Ibukiyama

/-! ### Characters through `det D (mod N)` -/

/-- The value of `γ ↦ det D (mod N)` at `γ = (A, B; C, D) ∈ Γ₀(N)`. -/
lemma coe_gamma0DetMod_mk {γ : symplecticGroup (Fin 2) ℤ} (hγ : γ ∈ Gamma0 (Fin 2) N) :
    (gamma0DetMod N ⟨_, γ, hγ, rfl⟩ : ZMod N) =
      (γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).toBlocks₂₂.det := by
  have e : ((Gamma0 (Fin 2) N).equivMapOfInjective (SymplecticGroup.map (Int.castRingHom ℚ))
      map_intCast_injective).symm ⟨_, γ, hγ, rfl⟩ = ⟨γ, hγ⟩ := by
    rw [MulEquiv.symm_apply_eq]
    exact Subtype.ext rfl
  exact (congrArg (fun y : Gamma0 (Fin 2) N ↦ ((siegelParabolicDet <|
    (SymplecticGroup.map (Int.castRingHom (ZMod N))).subgroupComap
      (siegelParabolic (Fin 2) (ZMod N)) y : (ZMod N)ˣ) : ZMod N)) e).trans
        (RingHom.map_det (Int.castRingHom (ZMod N)) _).symm

/-- A character through `det D (mod N)` takes the same value at `(V, 0; 0, V)`, `V = (0, 1; 1, 0)`,
and at `(U, 0; 0, U)`, `U = diag(1, -1)`, since `det V = det U = -1`. -/
lemma IsDetModCharacter.apply_coordSwapGamma0 (hψ : IsDetModCharacter ψ) :
    ψ (coordSwapGamma0 N) = ψ (reflectionGamma0 N) := by
  have h : gamma0DetMod N (coordSwapGamma0 N) = gamma0DetMod N (reflectionGamma0 N) :=
    Units.ext <| by
      rw [coordSwapGamma0, reflectionGamma0,
        coe_gamma0DetMod_mk (siegelParabolic_le_Gamma0 coordSwap_mem_siegelParabolic),
        coe_gamma0DetMod_mk (siegelParabolic_le_Gamma0 reflection_mem_siegelParabolic)]
      simp [coordSwap, reflection]
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  exact hψ (by rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel])

/-! ### The expansion at the cusp `ι₂(σ)` -/

variable (k N F) in
/-- The function `Gσ(τ, z; z, ω) = (F ∣_k ι₂(σ))(τ, z; z, λω)` on `ℋ₂`, for
`σ = (a, b; c, d) ∈ SL(2, ℤ)` embedded in `Sp(4, ℤ)` in the second coordinate and
`λ = N / gcd(N, c)`: the expansion of `F` at the cusp `ι₂(σ)`. -/
noncomputable def cuspSlash [NeZero N] : SiegelUpperHalfSpace (Fin 2) → ℂ :=
  scaleSecond (cuspPeriod N σ) (slash (TauCeti.detPowerRep ℂ 2 k)
    (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond σ)) F)

/-- The value of `Gσ` at `Z` is that of `F ∣_k ι₂(σ)` at the point `Z'` obtained from `Z` by
multiplying its lower right entry by `λ`. -/
lemma cuspSlash_apply [NeZero N] {Z Z' : SiegelUpperHalfSpace (Fin 2)}
    (h : Z'.val = !![Z.val 0 0, Z.val 0 1; Z.val 0 1, cuspPeriod N σ * Z.val 1 1]) :
    cuspSlash k N σ F Z =
      slash (TauCeti.detPowerRep ℂ 2 k) (map (Int.castRingHom ℝ) (embedSecond σ)) F Z' := by
  rw [cuspSlash, scaleSecond]
  congr 1
  ext a b
  rw [ofEntries_val, h]

private lemma taylorCoeff_cuspSlash_of_lt [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) (hi : i < ν) :
    taylorCoeff (cuspSlash k N σ F) i τ ω = 0 := by
  rw [cuspSlash, taylorCoeff_scaleSecond (ω' := ⟨cuspPeriod N σ * ω,
    by simpa using mul_pos (Nat.cast_pos.mpr (NeZero.pos (cuspPeriod N σ))) ω.im_pos⟩) rfl]
  exact taylorCoeff_slash_embedSecond_of_lt σ (hasKoecherExpansion_of_mem_modularForms hψ hF) hν hi

private lemma val_reflection_smul (Z : SiegelUpperHalfSpace (Fin 2)) :
    (map (Int.castRingHom ℝ) reflection • Z).val =
      !![Z.val 0 0, -Z.val 0 1; -Z.val 0 1, Z.val 1 1] := by
  rw [val_smul_of_mem_siegelParabolic _ reflection_mem_siegelParabolic]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [reflection, Matrix.mul_apply, Z.val_one_zero]

private lemma slash_apply_reflection_smul
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (Z : SiegelUpperHalfSpace (Fin 2)) :
    slash (TauCeti.detPowerRep ℂ 2 k) (map (Int.castRingHom ℝ) (embedSecond σ)) F
      (map (Int.castRingHom ℝ) reflection • Z) = ψ (reflectionGamma0 N) * (-1) ^ k *
        slash (TauCeti.detPowerRep ℂ 2 k) (map (Int.castRingHom ℝ) (embedSecond σ)) F Z := by
  have h₁ : embedSecond σ * reflection = reflection * embedSecond σ := Subtype.ext <| by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [embedSecond, reflection, Matrix.mul_apply]
  have h₂ : (denom (map (Int.castRingHom ℝ) (embedSecond σ))
      (map (Int.castRingHom ℝ) reflection • Z).val).det =
        (denom (map (Int.castRingHom ℝ) (embedSecond σ)) Z.val).det := by
    rw [← coe_denomGL, ← coe_denomGL, coe_denomGL_embedSecond, coe_denomGL_embedSecond,
      val_reflection_smul]
    simp
  have h₃ : (denom (map (Int.castRingHom ℝ) reflection)
      (map (Int.castRingHom ℝ) (embedSecond σ) • Z).val).det = -1 := by
    rw [denom_of_mem_siegelParabolic _ reflection_mem_siegelParabolic]
    simp [reflection, det_fin_two]
  have h₄ : map (Int.castRingHom ℝ) (embedSecond σ) • map (Int.castRingHom ℝ) reflection • Z =
      map (Int.castRingHom ℝ) reflection • map (Int.castRingHom ℝ) (embedSecond σ) • Z := by
    rw [← mul_smul, ← map_mul, h₁, map_mul, mul_smul]
  have hR : ψ ⟨_, reflection, siegelParabolic_le_Gamma0 reflection_mem_siegelParabolic, rfl⟩ =
      ψ (reflectionGamma0 N) :=
    rfl
  rw [slash_detPowerRep_apply, slash_detPowerRep_apply, h₂, h₄, apply_smul_of_mem_modularForms hF
    (siegelParabolic_le_Gamma0 reflection_mem_siegelParabolic), h₃, hR]
  ring1

private lemma cuspSlash_reflection_smul [NeZero N]
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (Z : SiegelUpperHalfSpace (Fin 2)) :
    cuspSlash k N σ F (map (Int.castRingHom ℝ) reflection • Z) =
      ψ (reflectionGamma0 N) * (-1) ^ k * cuspSlash k N σ F Z := by
  rw [cuspSlash, scaleSecond, scaleSecond, ← slash_apply_reflection_smul σ hF]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [ofEntries_val, val_reflection_smul]

/-- **The parity of the Fourier coefficients at the cusps**: for `F` on `Γ₀(N)` with a character `ψ`
through `det D (mod N)` such that `ψ(R) (-1)^k = -1`, where `R = (U, 0; 0, U)` and
`U = diag(1, -1)`, the Fourier coefficients of `Gσ` satisfy `a(n, -r, m) = -a(n, r, m)`, since `R`
commutes with `ι₂(σ)` and `Gσ(RZ) = ψ(R) (-1)^k Gσ(Z)`. -/
lemma degreeTwoCoeff_cuspSlash_neg [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (hodd : (ψ (reflectionGamma0 N) : ℂ) * (-1) ^ k = -1) (n r m : ℤ) :
    degreeTwoCoeff (cuspSlash k N σ F) (n, -r, m) =
      -degreeTwoCoeff (cuspSlash k N σ F) (n, r, m) := by
  have hG : HasKoecherExpansion (cuspSlash k N σ F) := hasKoecherExpansion_scaleSecond_slash σ hψ hF
  have h : degreeTwoCoeff (cuspSlash k N σ F) =
      fun T ↦ -degreeTwoCoeff (cuspSlash k N σ F) (T.1, -T.2.1, T.2.2) :=
    degreeTwoCoeff_eq fun Z ↦ by
      have h₁ :
          cuspSlash k N σ F Z = -cuspSlash k N σ F (map (Int.castRingHom ℝ) reflection • Z) := by
        rw [cuspSlash_reflection_smul σ hF, hodd, neg_one_mul, neg_neg]
      rw [h₁]
      refine ((Equiv.prodCongr (.refl ℤ) (.prodCongr (.neg ℤ) (.refl ℤ))).hasSum_iff.mpr
        (hG.hasSum _).neg).congr_fun fun ⟨n, r, m⟩ ↦ ?_
      simp [liftExp, val_reflection_smul]
  simpa using congrFun h (n, -r, m)

/-! ### The bound at the cusps -/

variable (τ) in
private lemma isBigO_taylorCoeff_slash_of_forall [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) {m₀ : ℕ}
    (h : ∀ m < m₀, fourierJacobiCoeff (cuspSlash k N σ F) m = 0) :
    (taylorCoeff F ν τ ∣[k + ν] σ) =O[atImInfty]
      fun ω ↦ rexp (-2 * π * m₀ * ω.im / cuspPeriod N σ) := by
  have hP : (0 : ℝ) < cuspPeriod N σ := Nat.cast_pos.mpr (NeZero.pos _)
  have hG : HasKoecherExpansion (cuspSlash k N σ F) := hasKoecherExpansion_scaleSecond_slash σ hψ hF
  have hb : taylorCoeff (cuspSlash k N σ F) ν τ =O[atImInfty] fun ω ↦ rexp (-2 * π * m₀ * ω.im) :=
    isBigO_rexp_of_hasSum (fun ω ↦ hasSum_iteratedDeriv_fourierJacobiCoeff ν τ ω hG) fun m hm ↦ by
      simp [h m hm]
  let u : ℍ → ℍ := fun ω ↦ ⟨ω / cuspPeriod N σ, by simpa using div_pos ω.im_pos hP⟩
  have hu : Tendsto u atImInfty atImInfty :=
    tendsto_comap_iff.mpr <| (tendsto_comap.atTop_div_const hP).congr fun ω ↦ by simp [u]
  refine (hb.comp_tendsto hu).congr (fun ω ↦ ?_) fun ω ↦ ?_
  · rw [Function.comp_apply, cuspSlash, taylorCoeff_scaleSecond (ω' := ω)
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))).symm, taylorCoeff_slash_embedSecond σ
      (hasKoecherExpansion_of_mem_modularForms hψ hF) hν]
  · simp [u, neg_div, mul_div_assoc]

variable (τ) in
/-- **The order of the leading form at the cusps of `Γ₀(N)`**: for `F` on `Γ₀(N)` with a character
through `det D (mod N)` and `f_i = 0` for every `i < ν`, `σ = (a, b; c, d) ∈ SL(2, ℤ)` and
`λ = N / gcd(N, c)`, `(f_ν(τ, ·) ∣_{k + ν} σ)(ω) = O(e^{-2π⌈ν/2⌉ Im(ω)/λ})` as `Im(ω) → ∞`. -/
lemma isBigO_taylorCoeff_slash [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) : (taylorCoeff F ν τ ∣[k + ν] σ) =O[atImInfty]
      fun ω ↦ rexp (-2 * π * ((ν + 1) / 2 : ℕ) * ω.im / cuspPeriod N σ) :=
  isBigO_taylorCoeff_slash_of_forall σ τ hψ hF hν fun _ hm ↦
    (hasKoecherExpansion_scaleSecond_slash σ hψ hF).fourierJacobiCoeff_eq_zero
      (degreeTwoCoeff_scaleSecond_slash_shear σ hψ hF)
      (fun _ hi _ _ ↦ taylorCoeff_cuspSlash_of_lt σ hψ hF hν hi) (by omega)

variable (τ) in
/-- **The order of the leading form at the cusps of `Γ₀(N)` in odd parity**: for `F` on `Γ₀(N)` with
a character `ψ` through `det D (mod N)` such that `ψ(R) (-1)^k = -1`, where `R = (U, 0; 0, U)` and
`U = diag(1, -1)`, and `f_i = 0` for every `i < ν`, `σ = (a, b; c, d) ∈ SL(2, ℤ)` and
`λ = N / gcd(N, c)`, `(f_ν(τ, ·) ∣_{k + ν} σ)(ω) = O(e^{-2π(⌊ν/2⌋ + 2) Im(ω)/λ})` as `Im(ω) → ∞`. -/
lemma isBigO_taylorCoeff_slash_of_odd [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (hodd : (ψ (reflectionGamma0 N) : ℂ) * (-1) ^ k = -1)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) : (taylorCoeff F ν τ ∣[k + ν] σ) =O[atImInfty]
      fun ω ↦ rexp (-2 * π * ((ν + 4) / 2 : ℕ) * ω.im / cuspPeriod N σ) :=
  isBigO_taylorCoeff_slash_of_forall σ τ hψ hF hν fun _ hm ↦
    (hasKoecherExpansion_scaleSecond_slash σ hψ hF).fourierJacobiCoeff_eq_zero_of_odd
      (degreeTwoCoeff_scaleSecond_slash_shear σ hψ hF) (degreeTwoCoeff_cuspSlash_neg σ hψ hF hodd)
      (fun _ hi _ _ ↦ taylorCoeff_cuspSlash_of_lt σ hψ hF hν hi) (by omega)

/-! ### The leading form on `Γ₁(N)` -/

private lemma slash_embedSecond_of_mem_Gamma1 (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ) {g : SL(2, ℤ)}
    (hg : g ∈ CongruenceSubgroup.Gamma1 N) :
    slash (TauCeti.detPowerRep ℂ 2 k) (map (Int.castRingHom ℝ) (embedSecond g)) F = F := by
  rcases (CongruenceSubgroup.Gamma1_mem N g).mp hg with ⟨-, hd, hc⟩
  have hγ : embedSecond g ∈ Gamma0 (Fin 2) N := mem_Gamma0_iff.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [embedSecond, (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hc]
  have hψ₁ : ψ ⟨_, _, hγ, rfl⟩ = 1 := MonoidHom.mem_ker.mp <| hψ <| MonoidHom.mem_ker.mpr <|
    Units.ext <| (coe_gamma0DetMod_mk hγ).trans <| by
      simpa [embedSecond] using hd
  have h : slash (TauCeti.detPowerRep ℂ 2 k) (map (algebraMap ℚ ℝ)
      (map (Int.castRingHom ℚ) (embedSecond g))) F = (ψ ⟨_, _, hγ, rfl⟩ : ℂ) • F :=
    ((mem_modularForms_iff_slash _ _ _ _).mp hF).2 ⟨_, _, hγ, rfl⟩
  rw [← map_algebraMap_map_intCast, h, hψ₁, Units.val_one, one_smul]

private lemma slash_taylorCoeff_of_mem_Gamma1 [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) {g : SL(2, ℤ)}
    (hg : g ∈ CongruenceSubgroup.Gamma1 N) : taylorCoeff F ν τ ∣[k + ν] g = taylorCoeff F ν τ := by
  ext ω
  rw [← taylorCoeff_slash_embedSecond g (hasKoecherExpansion_of_mem_modularForms hψ hF) hν,
    slash_embedSecond_of_mem_Gamma1 hψ hF hg]

/-- The **leading form** `ω ↦ f_ν(τ₀, ω)` at `τ₀` of a Siegel modular form `F` of weight `k` on
`Γ₀(N)` with a character through `det D (mod N)` whose Taylor coefficients `f_i` along the diagonal
vanish for `i < ν`: a modular form of weight `k + ν` on `Γ₁(N)`. -/
noncomputable def leadingFormGamma1 [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) (τ₀ : ℍ) :
    ModularForm (CongruenceSubgroup.Gamma1 N) (k + ν) where
  toFun := taylorCoeff F ν τ₀
  slash_action_eq' := by
    rintro _ ⟨g, hg, rfl⟩
    exact slash_taylorCoeff_of_mem_Gamma1 hψ hF hν hg
  holo' := mdifferentiable_taylorCoeff (hasKoecherExpansion_of_mem_modularForms hψ hF)
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono
    (Subgroup.map_le_range _ _))).mpr fun g _ ↦ (isBigO_taylorCoeff_slash_of_forall g τ₀ hψ hF hν
      (m₀ := 0) fun m hm ↦ absurd hm m.not_lt_zero).congr_right fun ω ↦ by simp

/-- The value of the leading form on `Γ₁(N)` at `ω` is the Taylor coefficient `f_ν(τ, ω)`. -/
@[simp]
lemma leadingFormGamma1_apply [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) :
    leadingFormGamma1 hψ hF hν τ ω = taylorCoeff F ν τ ω :=
  rfl

end Ibukiyama

end SiegelUpperHalfSpace
