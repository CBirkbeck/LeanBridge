import LeanBridge.ForMathlib.NumberTheory.ModularForms.Analytic.PeterssonHecke
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Eisenstein.EisensteinNewform
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Eisenstein.SpanModularNewOld
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Depletion
import TauCeti.NumberTheory.ModularForms.Newforms.PeterssonAdjoint
import TauCeti.NumberTheory.ModularForms.Petersson.Eigenbasis

/-!
# The Eisenstein series are Petersson-orthogonal to the cusp forms in every weight

LMFDB `cmf.eisenstein_form` defines the Eisenstein subspace `E_k(N, χ)` of `M_k(N, χ)` as the
orthogonal complement of the cusp forms under the Petersson scalar product
(`ModularForm.eisensteinFormCharSpace`), and states that it is spanned by the Eisenstein series
`E_k^{χ₁, χ₂}(d τ)` with `χ₁ χ₂ = χ` and `d N₁ N₂ ∣ N`, where `E_2^{1, 1}(d τ)` is replaced by
`E_2^{1, 1}(τ) - d E_2^{1, 1}(d τ)` (`ModularForm.eisensteinSpan`, the span of the series
`ModularForm.charIndexSeries`). In weight `k ≥ 3` this is proved in `Eisenstein/SpanPetersson.lean`
by unfolding, which needs the absolute convergence of the series. This file proves it in every
weight `k ≥ 1`, weights `1` and `2` included, by the Hecke operators instead.

Let `E` be the Eisenstein series of an index `(ψ, φ, t)` of character `χ`, and `g` a cusp form of
character `χ`. At every prime `ℓ ∤ N`, `T_ℓ E = (ψ(ℓ) + φ(ℓ) ℓ^{k - 1}) E`: the coefficients of `E`
are combinations of the twisted divisor sums `σ_{k-1}^{ψ, φ}(n)` and `σ_{k-1}^{ψ, φ}(n / t)`, which
satisfy the recurrence of the Hecke operators. For the Petersson product of a modular form and a
cusp form, which converges in every weight, `T_ℓ` is adjoint to `⟨ℓ⟩⁻¹ T_ℓ`
(`ModularForm.peterssonScalarProduct_heckeTNat`). Write `g` in Tau Ceti's Petersson-orthonormal
basis of eigenforms of the `T_ℓ`, `ℓ ∤ N`: if `⟨E, b⟩ ≠ 0` for a vector `b` of the basis, the
adjointness and the relation `λ_ℓ = χ(ℓ) conj λ_ℓ` between its eigenvalues give `b` the eigenvalues
`ψ(ℓ) + φ(ℓ) ℓ^{k - 1}` of `E` at every `ℓ ∤ N`.

No nonzero cusp form of character `χ` has these eigenvalues. Such a form has the coefficients
`aₙ = a₁ σ_{k-1}^{ψ, φ}(n)` at the `n` coprime to `N`, and `E_k(N, χ)` contains a form `G` with the
coefficients `σ_{k-1}^{ψ, φ}(n)`, `n ≥ 1` (for the series `E₂(τ) - t E₂(t τ)`, `G` is a multiple of
`E₂(τ) - q E₂(q τ)` for a prime `q ∣ t`, and `φ` is the trivial character modulo `q`, which has the
same values as the trivial `φ` at the primes `ℓ ∤ N`). Remove from both, prime by prime `p ∣ N`, the
coefficients `aₙ` with `p ∣ n`: from the cusp form by Tau Ceti's depletion
`TauCeti.CuspForm.depletion`, and from `G` by the Euler factor
`G(τ) - (ψ(p) + φ(p) p^{k - 1}) G(p τ) + ψ(p) φ(p) p^{k - 1} G(p² τ)`, still in the span of the
Eisenstein series. This gives a cusp form and `a₁` times an Eisenstein form with the same positive
coefficients. They are equal, so the cusp form is an Eisenstein form, hence zero, and so is its
coefficient `a₁`. The other coefficients vanish by induction on `n`, through the operators `U_p`,
`p ∣ N`, which commute with the `T_ℓ`. So `⟨E, g⟩ = 0`. Finally `E` is the sum of a form of the
Petersson complement and of a cusp form `c` of character `χ`, and `⟨c, c⟩ = ⟨E, c⟩ = 0` gives
`c = 0`.

In weight `2` and character `1` the series `E_2^{1, 1}(t τ)` itself is not a modular form on
`Γ₁(N)`: like `E₂`, it is not invariant under `(1, 0; t N, 1)` (`EisensteinSeries.E2_slash_action`),
which is why the span uses `E_2^{1, 1}(τ) - t E_2^{1, 1}(t τ)` instead.

## Main results

* `ModularForm.heckeTNat_charIndexSeries_of_coprime`: every Eisenstein series `E_k^{ψ, φ}(t τ)` of
  level `N` is an eigenform of `T_p` with eigenvalue `ψ(p) + φ(p) p^{k - 1}` at every prime
  `p ∤ N`.
* `ModularForm.eq_zero_of_forall_heckeRingHomCuspCharSpace`: a cusp form of character `χ` with the
  eigenvalues of an Eisenstein series at all the primes `ℓ ∤ N` is zero.
* `ModularForm.peterssonScalarProduct_charIndexSeries_eq_zero_of_mem`: every Eisenstein series is
  Petersson-orthogonal to the cusp forms of its character.
* `ModularForm.charIndexSeries_mem_eisensteinFormSubmodule_of_ne_zero`: every Eisenstein series of
  weight `k ≥ 1` is Petersson-orthogonal to the cusp forms on `Γ₁(N)`.
* `ModularForm.comap_eisensteinSpan_eq_eisensteinFormCharSpace_of_ne_zero` (LMFDB
  `cmf.eisenstein_form`): in every weight `k ≥ 1`, the span `E_k(N, χ)` of the Eisenstein series
  is the Petersson complement of the cusp forms in `M_k(N, χ)`.
* `ModularForm.eisensteinSpan_eq_eisensteinFormSubmodule_inf_of_ne_zero` (LMFDB
  `cmf.eisenstein_form`): the same, inside `M_k(Γ₁(N))`.
* `ModularForm.coe_ne_charEisensteinSeries_two_one_one_comp_scaleGL_smul` (LMFDB
  `cmf.eisenstein_form`): for `t ≥ 1`, `E_2^{1, 1}(t τ)` is not a modular form of weight `2` on
  `Γ₁(N)`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Sections 5.2, 5.5 and 5.11.
-/

open Matrix SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti EisensteinSeries HeckeRing
  GL2 DirichletCharacter

open scoped ComplexConjugate MatrixGroups

namespace ModularForm

variable {N k p t u v n : ℕ} {χ : (ZMod N)ˣ →* ℂˣ} {α β : ℂ} {ψ : DirichletCharacter ℂ u}
  {φ : DirichletCharacter ℂ v} {G : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
  {g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} {x : cuspFormCharSpace k χ} (a : CharIndex N k)

lemma ite_dvd_prime_mul {h : ℕ → ℂ} (hp : p.Prime) (hpt : p.Coprime t)
    (hh : ∀ m ≠ 0, h (p * m) = α * h m - if p ∣ m then β * h (m / p) else 0) {m : ℕ} (hm : m ≠ 0) :
    (if t ∣ p * m then h (p * m / t) else 0) = α * (if t ∣ m then h (m / t) else 0) -
      if p ∣ m then β * if t ∣ m / p then h (m / p / t) else 0 else 0 := by
  by_cases htm : t ∣ m
  · rcases htm with ⟨m, rfl⟩
    have ht : 0 < t := Nat.pos_of_ne_zero (left_ne_zero_of_mul hm)
    rw [mul_left_comm p t m, ite_eq_left (dvd_mul_right t (p * m)), ite_eq_left (dvd_mul_right t m),
      Nat.mul_div_cancel_left _ ht, Nat.mul_div_cancel_left _ ht, hh m (right_ne_zero_of_mul hm)]
    by_cases hpm : p ∣ m
    · rcases hpm with ⟨m, rfl⟩
      rw [ite_eq_left (dvd_mul_right p m), ite_eq_left (dvd_mul_of_dvd_right (dvd_mul_right p m) t),
        mul_left_comm t p m, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos,
        ite_eq_left (dvd_mul_right t m), Nat.mul_div_cancel_left _ ht]
    · rw [ite_eq_right hpm, ite_eq_right fun hd ↦ hpm (hpt.dvd_mul_left.mp hd)]
  · rw [ite_eq_right fun hd ↦ htm (hpt.symm.dvd_mul_left.mp hd), ite_eq_right htm, mul_zero,
      zero_sub, zero_eq_neg]
    by_cases hpm : p ∣ m
    · rw [ite_eq_left hpm, ite_eq_right fun hd ↦ htm (hd.trans (Nat.div_dvd_of_dvd hpm)), mul_zero]
    · rw [ite_eq_right hpm]

lemma ite_coprime_sub_add {s A : ℕ → ℂ} {P : ℕ} (hp : p.Prime) (hpP : p.Coprime P)
    (hs : ∀ m ≠ 0, s (p * m) = α * s m - if p ∣ m then β * s (m / p) else 0)
    (hA : ∀ n ≠ 0, A n = if n.Coprime P then s n else 0) (hn : n ≠ 0) : A n -
      α * (if p ∣ n then A (n / p) else 0) + β * (if p * p ∣ n then A (n / (p * p)) else 0) =
        if n.Coprime (p * P) then s n else 0 := by
  have hcop (m : ℕ) : (p * m).Coprime P ↔ m.Coprime P :=
    Nat.coprime_mul_iff_left.trans (and_iff_right hpP)
  by_cases hpn : p ∣ n
  · rcases hpn with ⟨m, rfl⟩
    have hm : m ≠ 0 := right_ne_zero_of_mul hn
    simp only [Nat.mul_dvd_mul_iff_left hp.pos, Nat.mul_div_mul_left m p hp.pos]
    rw [ite_eq_left (dvd_mul_right p m), Nat.mul_div_cancel_left m hp.pos,
      ite_eq_right (Nat.not_coprime_of_dvd_of_dvd hp.one_lt ⟨m, rfl⟩ ⟨P, rfl⟩), hA _ hn, hA m hm]
    simp only [hcop]
    by_cases hpm : p ∣ m
    · have hmP : (m / p).Coprime P ↔ m.Coprime P := by rw [← hcop, Nat.mul_div_cancel' hpm]
      rw [ite_eq_left hpm,
        hA _ (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hpm) hp.pos).ne', hs m hm,
        ite_eq_left hpm]
      simp only [hmP]
      split_ifs <;> ring1
    · rw [ite_eq_right hpm, hs m hm, ite_eq_right hpm]
      split_ifs <;> ring1
  · rw [ite_eq_right hpn, ite_eq_right fun hd ↦ hpn (dvd_of_mul_right_dvd hd), hA n hn, mul_zero,
      mul_zero, sub_zero, add_zero]
    exact if_congr (Nat.coprime_mul_iff_right.trans
      (and_iff_right ((Nat.coprime_comm.trans hp.coprime_iff_not_dvd).mpr hpn))).symm rfl rfl

lemma ofUnitHom_nebentypus_apply_of_coprime {ℓ : ℕ} (hℓN : ℓ.Coprime N) :
    MulChar.ofUnitHom a.nebentypus ℓ = a.psi ℓ * a.phi ℓ := by
  rw [CharIndex.nebentypus_def, MulChar.ofUnitHom_eq, MulChar.toUnitHom_eq, Equiv.symm_apply_apply,
    MulChar.mul_apply, changeLevel_natCast_of_coprime a.u_dvd a.psi hℓN,
    changeLevel_natCast_of_coprime a.v_dvd a.phi hℓN]

variable [NeZero N] [NeZero p] in
lemma heckeTNat_charIndexSeries_of_qExpansion_coeff (hk : k ≠ 0) (hp : p.Prime) (hpN : p.Coprime N)
    {c₁ c₂ : ℂ} (hc : ∀ n ≠ 0, (qExpansion 1 (charIndexSeries a)).coeff n =
      c₁ * twistedDivisorSum (k - 1) a.psi a.phi n +
        c₂ * if a.t ∣ n then twistedDivisorSum (k - 1) a.psi a.phi (n / a.t) else 0) :
    heckeTNat k p (charIndexSeries a) = (a.psi p + a.phi p * p ^ (k - 1)) • charIndexSeries a := by
  have hpow : (p : ℂ) ^ ((k : ℤ) - 1) = (p : ℂ) ^ (k - 1) := by
    rw [← zpow_natCast, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk), Nat.cast_one]
  refine (heckeTNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom hp
    (charIndexSeries_mem_modFormCharSpace a) _).mpr fun m ↦ ?_
  rw [ofUnitHom_nebentypus_apply_of_coprime a hpN, hpow]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [mul_zero, ite_eq_left (dvd_zero p), Nat.zero_div]
    linear_combination qExpansion_charIndexSeries_coeff_zero_mul a p
  rw [hc _ (mul_ne_zero hp.ne_zero hm), hc m hm, twistedDivisorSum_prime_mul _ _ _ hp hm,
    ite_dvd_prime_mul hp (hpN.coprime_dvd_right a.t_dvd)
      (fun _ ↦ twistedDivisorSum_prime_mul _ _ _ hp) hm]
  by_cases hpm : p ∣ m
  · simp only [ite_eq_left hpm]
    rw [hc _ (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hpm) hp.pos).ne']
    ring1
  · simp only [ite_eq_right hpm]
    ring1

variable [NeZero N] [NeZero p] in
/-- **The Eisenstein series are eigenforms of the Hecke operators away from the level**: in every
weight `k ≥ 1`, the Eisenstein series `E_k^{ψ, φ}(t τ)` of an index `(ψ, φ, t)` of level `N`
(`ModularForm.charIndexSeries`, LMFDB `cmf.eisenstein_series`), the series `E₂(τ) - t E₂(t τ)`
included, is an eigenform of `T_p` with eigenvalue `ψ(p) + φ(p) p^{k - 1}` at every prime
`p ∤ N`. -/
lemma heckeTNat_charIndexSeries_of_coprime (hk : k ≠ 0) (hp : p.Prime) (hpN : p.Coprime N) :
    heckeTNat k p (charIndexSeries a) = (a.psi p + a.phi p * p ^ (k - 1)) • charIndexSeries a := by
  by_cases ha : k = 2 → a.psi ≠ 1 ∨ a.phi ≠ 1
  · refine heckeTNat_charIndexSeries_of_qExpansion_coeff a hk hp hpN (c₁ := 0) (c₂ := 1)
      fun n hn ↦ ?_
    rw [qExpansion_charIndexSeries_coeff a hk ha hn, zero_mul, zero_add, one_mul]
  rcases not_imp.mp ha with ⟨rfl, hpair⟩
  have hσ (n : ℕ) : twistedDivisorSum (2 - 1) a.psi a.phi n = ArithmeticFunction.sigma 1 n :=
    a.twistedDivisorSum_of_eq_one ((not_or.mp hpair).imp not_not.mp not_not.mp) 1 n
  refine heckeTNat_charIndexSeries_of_qExpansion_coeff a hk hp hpN (c₁ := -24) (c₂ := 24 * a.t)
    fun n hn ↦ ?_
  rw [charIndexSeries_two,
    a.qExpansion_weightTwoForm_coeff_of_eq_one ((not_or.mp hpair).imp not_not.mp not_not.mp) hn]
  simp only [hσ]
  split_ifs <;> ring1

variable [NeZero N] in
lemma qExpansion_coeff_eq_mul_twistedDivisorSum (hk : k ≠ 0)
    (hχ : ∀ ℓ : ℕ, ℓ.Prime → ℓ.Coprime N → MulChar.ofUnitHom χ ℓ = ψ ℓ * φ ℓ)
    (hx : ∀ ℓ : ℕ, ℓ.Prime → ℓ.Coprime N →
      heckeRingHomCuspCharSpace k χ (heckeTGeneratorGamma0 N ℓ) x = (ψ ℓ + φ ℓ * ℓ ^ (k - 1)) • x)
    (hn : n ≠ 0) (hnN : n.Coprime N) :
    (qExpansion 1 x.1).coeff n = (qExpansion 1 x.1).coeff 1 * twistedDivisorSum (k - 1) ψ φ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [twistedDivisorSum_one, mul_one]
    have hp : n.minFac.Prime := Nat.minFac_prime hn1
    have : NeZero n.minFac := ⟨hp.ne_zero⟩
    have hpN : n.minFac.Coprime N := hnN.coprime_dvd_left (Nat.minFac_dvd n)
    have hm : n / n.minFac ≠ 0 := (Nat.div_pos (Nat.minFac_le (Nat.pos_of_ne_zero hn)) hp.pos).ne'
    have hlt : n / n.minFac < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
    have hmN : (n / n.minFac).Coprime N :=
      hnN.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.minFac_dvd n))
    have hpow : (n.minFac : ℂ) ^ ((k : ℤ) - 1) = (n.minFac : ℂ) ^ (k - 1) := by
      rw [← zpow_natCast, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk), Nat.cast_one]
    have hT :
        heckeTCuspNat k n.minFac x.1 = (ψ n.minFac + φ n.minFac * n.minFac ^ (k - 1)) • x.1 := by
      rw [← coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 k χ hp, hx _ hp hpN,
        Submodule.coe_smul]
    rw [← Nat.mul_div_cancel' (Nat.minFac_dvd n),
      (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom hp x.2 _).mp hT,
      ih _ hlt hm hmN, hχ _ hp hpN, hpow, twistedDivisorSum_prime_mul _ _ _ hp hm]
    by_cases hdvd : n.minFac ∣ n / n.minFac
    · simp only [ite_eq_left hdvd]
      rw [ih _ ((Nat.div_le_self _ _).trans_lt hlt)
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd) hp.pos).ne'
        (hmN.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd))]
      ring1
    · simp only [ite_eq_right hdvd]
      ring1

variable [NeZero N] in
lemma qExpansion_coeff_one_eq_zero_of_forall_heckeRingHomCuspCharSpace (hk : k ≠ 0)
    (hχ : ∀ ℓ : ℕ, ℓ.Prime → ℓ.Coprime N → MulChar.ofUnitHom χ ℓ = ψ ℓ * φ ℓ)
    (hG : G ∈ eisensteinSpan k χ)
    (hGc : ∀ n ≠ 0, (qExpansion 1 G).coeff n = twistedDivisorSum (k - 1) ψ φ n)
    (hx : ∀ ℓ : ℕ, ℓ.Prime → ℓ.Coprime N →
      heckeRingHomCuspCharSpace k χ (heckeTGeneratorGamma0 N ℓ) x = (ψ ℓ + φ ℓ * ℓ ^ (k - 1)) • x) :
    (qExpansion 1 x.1).coeff 1 = 0 := by
  have key (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) : ∃ (L : ℕ) (_ : NeZero L) (χ' : (ZMod L)ˣ →* ℂˣ)
      (C : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) (G' : ModularForm ((Gamma1 L).map (mapGL ℝ)) k),
      G' ∈ eisensteinSpan k χ' ∧ ∀ n ≠ 0, (qExpansion 1 C).coeff n =
        (if n.Coprime (∏ q ∈ T, q) then (qExpansion 1 x.1).coeff n else 0) ∧
          (qExpansion 1 G').coeff n =
            if n.Coprime (∏ q ∈ T, q) then twistedDivisorSum (k - 1) ψ φ n else 0 := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨N, inferInstance, χ, x, G, hG, fun n hn ↦ ?_⟩
      simp only [Finset.prod_empty, Nat.coprime_one_right_eq_true, ite_true, hGc n hn, and_self]
    | insert p T hpT ih =>
      have hp : p.Prime := hT p (Finset.mem_insert_self p T)
      have : NeZero p := ⟨hp.ne_zero⟩
      rcases ih fun q hq ↦ hT q (Finset.mem_insert_of_mem hq) with ⟨L, _, χ', C, G', hG', hCG⟩
      have hpP : p.Coprime (∏ q ∈ T, q) := Nat.coprime_prod_right_iff.mpr fun q hq ↦
        (Nat.coprime_primes hp (hT q (Finset.mem_insert_of_mem hq))).mpr
          (ne_of_mem_of_not_mem hq hpT).symm
      have hL : L ≠ L * (p * p) :=
        (lt_mul_of_one_lt_right (NeZero.pos L) (hp.one_lt.trans_le (Nat.le_mul_self p))).ne
      have h₁ : 1 * L ∣ L * (p * p) := ⟨p * p, by rw [one_mul]⟩
      have hₚ : p * L ∣ L * (p * p) := ⟨p, by ring1⟩
      have hₚₚ : p * p * L ∣ L * (p * p) := ⟨1, by ring1⟩
      refine ⟨L * (p * p), inferInstance, χ'.comp (ZMod.unitsMap (dvd_mul_right L (p * p))),
        CuspForm.depletion p (mul_dvd_mul_left L (dvd_mul_right p p)) (dvd_mul_left (p * p) L) C,
        ModularForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd h₁) G' -
          (ψ p + φ p * p ^ (k - 1)) •
            ModularForm.levelRaise p (Gamma1_map_le_conjAct_scaleGL_of_dvd hₚ) G' +
          (ψ p * φ p * p ^ (k - 1)) •
            ModularForm.levelRaise (p * p) (Gamma1_map_le_conjAct_scaleGL_of_dvd hₚₚ) G',
        add_mem (sub_mem (levelRaise_mem_eisensteinSpan h₁ hL hG')
          (Submodule.smul_mem _ _ (levelRaise_mem_eisensteinSpan hₚ hL hG')))
          (Submodule.smul_mem _ _ (levelRaise_mem_eisensteinSpan hₚₚ hL hG')), fun n hn ↦ ⟨?_, ?_⟩⟩
      · rw [CuspForm.qExpansion_depletion_coeff, (hCG n hn).1, Finset.prod_insert hpT]
        by_cases hpn : p ∣ n
        · rw [ite_eq_left hpn,
            ite_eq_right (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpn (dvd_mul_right p _))]
        · rw [ite_eq_right hpn]
          exact if_congr (Nat.coprime_mul_iff_right.trans
            (and_iff_right ((Nat.coprime_comm.trans hp.coprime_iff_not_dvd).mpr hpn))).symm rfl rfl
      · have h1 : (1 : ℝ) ∈ ((Gamma1 (L * (p * p))).map (mapGL ℝ)).strictPeriods :=
          one_mem_strictPeriods_Gamma1_map _
        rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos h1, FunLike.coe_sub,
          ModularForm.qExpansion_sub one_pos h1, FunLike.coe_smul,
          ModularForm.qExpansion_smul one_pos h1, FunLike.coe_smul,
          ModularForm.qExpansion_smul one_pos h1, map_add, map_sub, map_smul, map_smul, smul_eq_mul,
          smul_eq_mul]
        simp only [ModularForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map L)]
        rw [ite_eq_left (one_dvd n), Nat.div_one, Finset.prod_insert hpT]
        exact (ite_coprime_sub_add hp hpP (fun _ ↦ twistedDivisorSum_prime_mul _ _ _ hp)
          (fun j hj ↦ (hCG j hj).2) hn :)
  rcases key N.primeFactors fun q hq ↦ Nat.prime_of_mem_primeFactors hq with
    ⟨L, _, χ', C, G', hG', hCG⟩
  have hcop (n : ℕ) (h : n.Coprime (∏ q ∈ N.primeFactors, q)) : n.Coprime N :=
    Nat.coprime_of_dvd fun q hq hqn hqN ↦ hq.one_lt.ne' <| (h.coprime_dvd_left hqn).eq_one_of_dvd <|
      Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq, hqN, NeZero.ne N⟩)
  have hD :
      (qExpansion 1 x.1).coeff 1 • G' - (C : ModularForm ((Gamma1 L).map (mapGL ℝ)) k) = 0 := by
    refine ModularForm.eq_zero_of_forall_pos_qExpansion_coeff_eq_zero one_pos
      (one_mem_strictPeriods_Gamma1_map L) (Int.natCast_ne_zero.mpr hk) fun n hn ↦ ?_
    rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_Gamma1_map L),
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map L),
      map_sub, map_smul, smul_eq_mul, ModularFormClass.coe_modularForm, (hCG n hn.ne').1,
      (hCG n hn.ne').2]
    by_cases h : n.Coprime (∏ q ∈ N.primeFactors, q)
    · rw [ite_eq_left h, ite_eq_left h,
        qExpansion_coeff_eq_mul_twistedDivisorSum hk hχ hx hn.ne' (hcop n h), sub_self]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, sub_zero]
  have hC : (C : ModularForm ((Gamma1 L).map (mapGL ℝ)) k) ∈ eisensteinSpan k χ' :=
    sub_eq_zero.mp hD ▸ Submodule.smul_mem _ _ hG'
  have hC0 : (C : ModularForm ((Gamma1 L).map (mapGL ℝ)) k) = 0 :=
    Submodule.disjoint_def.mp (disjoint_eisensteinSpan_map_cuspFormCharSpace χ' hk) _ hC
      ⟨C, (coe_mem_modFormCharSpace_iff k χ' C).mp (eisensteinSpan_le_modFormCharSpace χ' hC), rfl⟩
  have h1 : (qExpansion 1 x.1).coeff 1 = (qExpansion 1 C).coeff 1 := by
    rw [(hCG 1 one_ne_zero).1, ite_eq_left (Nat.coprime_one_left _)]
  rw [h1, ← ModularFormClass.coe_modularForm C, hC0, FunLike.coe_zero, qExpansion_zero, map_zero]

variable [NeZero N] in
/-- **No cusp form has the eigenvalues of an Eisenstein series**: in every weight `k ≥ 1`, if a
form of `E_k(N, χ)` (`ModularForm.eisensteinSpan`) has the coefficients `aₙ = σ_{k-1}^{ψ, φ}(n)`,
`n ≥ 1`, then a cusp form of character `χ` that is an eigenform of `T_ℓ` with eigenvalue
`ψ(ℓ) + φ(ℓ) ℓ^{k - 1}` at every prime `ℓ ∤ N` is zero. -/
lemma eq_zero_of_forall_heckeRingHomCuspCharSpace (hk : k ≠ 0)
    (hχ : ∀ ℓ : ℕ, ℓ.Prime → ℓ.Coprime N → MulChar.ofUnitHom χ ℓ = ψ ℓ * φ ℓ)
    (hG : G ∈ eisensteinSpan k χ)
    (hGc : ∀ n ≠ 0, (qExpansion 1 G).coeff n = twistedDivisorSum (k - 1) ψ φ n)
    (hx : ∀ ℓ : ℕ, ℓ.Prime → ℓ.Coprime N →
      heckeRingHomCuspCharSpace k χ (heckeTGeneratorGamma0 N ℓ) x = (ψ ℓ + φ ℓ * ℓ ^ (k - 1)) • x) :
    x = 0 := by
  have hcoeff (n : ℕ) (hn : n ≠ 0) : ∀ y : cuspFormCharSpace k χ, (∀ ℓ : ℕ, ℓ.Prime → ℓ.Coprime N →
      heckeRingHomCuspCharSpace k χ (heckeTGeneratorGamma0 N ℓ) y = (ψ ℓ + φ ℓ * ℓ ^ (k - 1)) • y) →
        (qExpansion 1 y.1).coeff n = 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hy
      by_cases hnN : n.Coprime N
      · rw [qExpansion_coeff_eq_mul_twistedDivisorSum hk hχ hy hn hnN,
          qExpansion_coeff_one_eq_zero_of_forall_heckeRingHomCuspCharSpace hk hχ hG hGc hy,
          zero_mul]
      rcases Nat.exists_prime_and_dvd hnN with ⟨p, hp, hpnN⟩
      rcases Nat.dvd_gcd_iff.mp hpnN with ⟨hpn, hpN⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      rw [← Nat.mul_div_cancel' hpn, ← qExpansion_coeff_heckeTCuspNat_of_primeFactors_subset k p
        (Nat.primeFactors_mono hpN (NeZero.ne N)),
        ← coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 k χ hp y]
      refine ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpn) hp.pos).ne' _ fun ℓ hℓ hℓN ↦ ?_
      rw [← mul_apply_eq_comp, ← map_mul, HeckeCosetModule.mul_comm_of_antiInvolution ℤ
        (atkinLehnerAntiInvolution N) (atkinLehnerAntiInvolution_onHeckeCoset_eq_self N), map_mul,
        mul_apply_eq_comp, hy ℓ hℓ hℓN, map_smul]
  refine Submodule.coe_eq_zero.mp (CuspForm.toModularFormₗ_injective ?_)
  rw [map_zero]
  refine ModularForm.eq_zero_of_forall_pos_qExpansion_coeff_eq_zero one_pos
    (one_mem_strictPeriods_Gamma1_map N) (Int.natCast_ne_zero.mpr hk) fun n hn ↦ ?_
  rw [CuspForm.toModularFormₗ_eq_coe, ModularFormClass.coe_modularForm]
  exact hcoeff n hn.ne' x hx

variable [NeZero N] in
lemma peterssonScalarProduct_charIndexSeries_eq_zero_of_mem_eisensteinSpan (hk : k ≠ 0)
    (hψ : ∀ ℓ : ℕ, ℓ.Prime → ℓ.Coprime N → ψ ℓ = a.psi ℓ)
    (hφ : ∀ ℓ : ℕ, ℓ.Prime → ℓ.Coprime N → φ ℓ = a.phi ℓ) (hG : G ∈ eisensteinSpan k a.nebentypus)
    (hGc : ∀ n ≠ 0, (qExpansion 1 G).coeff n = twistedDivisorSum (k - 1) ψ φ n)
    (hg : g ∈ cuspFormCharSpace k a.nebentypus) :
    peterssonScalarProduct (charIndexSeries a) g = 0 := by
  have hχ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ℓ.Coprime N) :
      MulChar.ofUnitHom a.nebentypus ℓ = ψ ℓ * φ ℓ := by
    rw [hψ ℓ hℓ hℓN, hφ ℓ hℓ hℓN, ofUnitHom_nebentypus_apply_of_coprime a hℓN]
  rcases exists_peterssonOrthonormalBasis_eigenformAwayFromLevel k a.nebentypus with
    ⟨I, b, -, -, -, hb⟩
  have hext : (peterssonScalarProductₛₗ (charIndexSeries a)).comp
      (cuspFormCharSpace k a.nebentypus).subtype = 0 := by
    refine b.ext fun i ↦ ?_
    rw [LinearMap.zero_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      peterssonScalarProductₛₗ_apply_apply]
    by_contra hne
    rcases hb i with ⟨f, hfχ, hf⟩
    refine b.ne_zero i (eq_zero_of_forall_heckeRingHomCuspCharSpace hk hχ hG hGc fun ℓ hℓ hℓN ↦ ?_)
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have hnorm : ‖((a.nebentypus (ZMod.unitOfCoprime ℓ hℓN) : ℂˣ) : ℂ)‖ = 1 :=
      MulChar.ofUnitHom_coe a.nebentypus _ ▸ unit_norm_eq_one _ _
    have hu : conj ((a.nebentypus (ZMod.unitOfCoprime ℓ hℓN)⁻¹ : ℂˣ) : ℂ) =
        a.nebentypus (ZMod.unitOfCoprime ℓ hℓN) := by
      rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀, ← Complex.inv_eq_conj hnorm, inv_inv]
    have heig : conj (f.eigenvalue ⟨ℓ, hℓ.pos⟩ hℓN) * a.nebentypus (ZMod.unitOfCoprime ℓ hℓN) =
        f.eigenvalue ⟨ℓ, hℓ.pos⟩ hℓN := by
      rw [mul_comm, ← hfχ]
      exact (f.eigenvalue_eq_mul_conj hℓ hℓN).symm
    have hT : heckeRingHomCuspCharSpace k a.nebentypus (heckeTGeneratorGamma0 N ℓ) (b i) =
        f.eigenvalue ⟨ℓ, hℓ.pos⟩ hℓN • b i :=
      EigenformAwayFromLevel.heckeRingHomCuspCharSpace_heckeTGeneratorGamma0_eq_smul hfχ hf hℓ hℓN
    rw [hT, hψ ℓ hℓ hℓN, hφ ℓ hℓ hℓN]
    refine congrArg (· • b i) (mul_right_cancel₀ hne ?_).symm
    rw [← peterssonScalarProduct_smul_left, ← heckeTNat_charIndexSeries_of_coprime a hk hℓ hℓN,
      peterssonScalarProduct_heckeTNat hℓN,
      ← coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 k _ hℓ, hT, Submodule.coe_smul,
      map_smul, diamondOpCusp_apply_of_mem_cuspFormCharSpace k _ _ (b i).2,
      ← peterssonScalarProductₛₗ_apply_apply, ← peterssonScalarProductₛₗ_apply_apply, map_smulₛₗ,
      map_smulₛₗ, peterssonScalarProductₛₗ_apply_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, hu,
      heig]
  exact LinearMap.congr_fun hext ⟨g, hg⟩

variable [NeZero N] in
/-- **Every Eisenstein series is orthogonal to the cusp forms of its character**: in every weight
`k ≥ 1`, the Eisenstein series `E_k^{ψ, φ}(t τ)` of an index of character `χ`
(`ModularForm.charIndexSeries`) has Petersson scalar product `0` (LMFDB
`cmf.petersson_scalar_product`) with every cusp form of character `χ`. -/
lemma peterssonScalarProduct_charIndexSeries_eq_zero_of_mem (hk : k ≠ 0)
    (hg : g ∈ cuspFormCharSpace k a.nebentypus) :
    peterssonScalarProduct (charIndexSeries a) g = 0 := by
  by_cases ha : k = 2 → a.psi ≠ 1 ∨ a.phi ≠ 1
  · have h1 : 1 * (a.u * a.v) ∣ N := (one_mul (a.u * a.v)).symm ▸ dvd_of_mul_left_dvd a.level_dvd
    refine peterssonScalarProduct_charIndexSeries_eq_zero_of_mem_eisensteinSpan a hk
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (Submodule.subset_span ⟨charIndexRaise a 1 h1, rfl, rfl⟩)
      (fun n hn ↦ ?_) hg
    rw [qExpansion_charIndexSeries_coeff (charIndexRaise a 1 h1) hk ha hn, charIndexRaise_t,
      ite_eq_left (one_dvd n), Nat.div_one]
    rfl
  by_cases h0 : charIndexSeries a = 0
  · rw [h0, ← zero_smul ℂ (0 : ModularForm ((Gamma1 N).map (mapGL ℝ)) k),
      peterssonScalarProduct_smul_left, zero_mul]
  rcases not_imp.mp ha with ⟨rfl, hpair⟩
  have hpair' : a.psi = 1 ∧ a.phi = 1 := (not_or.mp hpair).imp not_not.mp not_not.mp
  have ht : a.t ≠ 1 := fun ht ↦ h0 ((CharIndex.weightTwoForm_eq_zero_iff a).mpr
    ⟨hpair'.1, hpair'.2, ht⟩)
  have hq : a.t.minFac.Prime := Nat.minFac_prime ht
  have hqN : a.t.minFac ∣ N := (Nat.minFac_dvd a.t).trans a.t_dvd
  have hunit {M : ℕ} (hM : M ∣ N) {ℓ : ℕ} (hℓN : ℓ.Coprime N) :
      (1 : DirichletCharacter ℂ M) ℓ = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime ℓ M).mpr (hℓN.coprime_dvd_right hM))
  let c : CharIndex N 2 := charIndexRaise (CharIndex.one even_two : CharIndex 1 2) a.t.minFac
    (by simpa using hqN)
  refine peterssonScalarProduct_charIndexSeries_eq_zero_of_mem_eisensteinSpan a hk
    (ψ := (1 : DirichletCharacter ℂ 1)) (φ := (1 : DirichletCharacter ℂ a.t.minFac))
    (fun ℓ _ hℓN ↦ ?_) (fun ℓ _ hℓN ↦ ?_) ?_ (fun n hn ↦ ?_) hg
    (G := (-24 : ℂ)⁻¹ • charIndexSeries c)
  · rw [hpair'.1, hunit (one_dvd N) hℓN, hunit a.u_dvd hℓN]
  · rw [hpair'.2, hunit hqN hℓN, hunit a.v_dvd hℓN]
  · rw [CharIndex.nebentypus_eq_one a hpair']
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨c, CharIndex.nebentypus_eq_one c ⟨rfl, rfl⟩, rfl⟩)
  · simp only [Nat.reduceSub]
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map N),
      map_smul, smul_eq_mul, charIndexSeries_two,
      c.qExpansion_weightTwoForm_coeff_of_eq_one ⟨rfl, rfl⟩ hn, twistedDivisorSum_one_one hq n,
      inv_mul_cancel_left₀ (by norm_num)]
    rfl

variable [NeZero N] in
/-- **Every Eisenstein series is Petersson-orthogonal to the cusp forms**: in every weight `k ≥ 1`,
weights `1` and `2` included, at every level `N`, the Eisenstein series `E_k^{ψ, φ}(t τ)` of an
index `(ψ, φ, t)` (`ModularForm.charIndexSeries`, LMFDB `cmf.eisenstein_series`), the series
`E₂(τ) - t E₂(t τ)` included, has Petersson scalar product `0` (LMFDB
`cmf.petersson_scalar_product`) with every cusp form of weight `k` on `Γ₁(N)`. -/
lemma charIndexSeries_mem_eisensteinFormSubmodule_of_ne_zero (hk : k ≠ 0) :
    charIndexSeries a ∈ eisensteinFormSubmodule (Gamma1 N) k := by
  rcases Submodule.codisjoint_iff_exists_add_eq.mp
    (isCompl_eisensteinFormCharSpace_range_cuspToModFormCharSpace a.nebentypus).codisjoint
      ⟨charIndexSeries a, charIndexSeries_mem_modFormCharSpace a⟩ with ⟨e, _, he, ⟨c, rfl⟩, hes⟩
  have he' :
      (e : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) ∈ eisensteinFormSubmodule (Gamma1 N) k := he
  have hE : charIndexSeries a = (e : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) +
      ((c : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
    rw [← coe_cuspToModFormCharSpace, ← Submodule.coe_add, hes]
  have hc : c = 0 := by
    have hcusp : IsCuspForm
        ((c : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
      ⟨c, rfl⟩
    refine Submodule.coe_eq_zero.mp ((peterssonScalarProduct_coe_self_eq_zero _).mp ?_)
    rw [← peterssonScalarProduct_charIndexSeries_eq_zero_of_mem a hk c.2, hE,
      peterssonScalarProduct_add_left _ _ hcusp, mem_eisensteinFormSubmodule_iff.mp he', zero_add]
  rw [hE, hc, Submodule.coe_zero, ← CuspForm.toModularFormₗ_eq_coe, map_zero, add_zero]
  exact he'

variable [NeZero N] (χ) in
/-- **The span of the Eisenstein series is the Petersson complement of the cusp forms** (LMFDB
`cmf.eisenstein_form`): in every weight `k ≥ 1`, weights `1` and `2` included, at every level `N`
and for every character `χ`, the Eisenstein subspace `E_k(N, χ)` spanned by the Eisenstein series
`E_k^{χ₁, χ₂}(d τ)` and, in weight `2` and trivial character, `E₂(τ) - d E₂(d τ)`
(`ModularForm.eisensteinSpan`) is the orthogonal complement of the cusp forms in `M_k(N, χ)` under
the Petersson scalar product (`ModularForm.eisensteinFormCharSpace`). -/
lemma comap_eisensteinSpan_eq_eisensteinFormCharSpace_of_ne_zero (hk : k ≠ 0) :
    (eisensteinSpan k χ).comap (modFormCharSpace k χ).subtype = eisensteinFormCharSpace k χ :=
  (comap_eisensteinSpan_eq_eisensteinFormCharSpace_iff χ hk).mpr fun a _ ↦
    mem_eisensteinFormSubmodule_iff.mp (charIndexSeries_mem_eisensteinFormSubmodule_of_ne_zero a hk)

variable [NeZero N] (χ) in
/-- **The span of the Eisenstein series inside `M_k(Γ₁(N))`** (LMFDB `cmf.eisenstein_form`): in
every weight `k ≥ 1`, the Eisenstein subspace `E_k(N, χ)` spanned by the Eisenstein series
(`ModularForm.eisensteinSpan`) consists of the forms of character `χ` that are Petersson-orthogonal
to the cusp forms on `Γ₁(N)`, the Eisenstein forms of `M_k(N, χ)`. -/
lemma eisensteinSpan_eq_eisensteinFormSubmodule_inf_of_ne_zero (hk : k ≠ 0) :
    eisensteinSpan k χ = eisensteinFormSubmodule (Gamma1 N) k ⊓ modFormCharSpace k χ := by
  rw [← inf_eq_right.mpr (eisensteinSpan_le_modFormCharSpace χ), ← Submodule.map_comap_subtype,
    comap_eisensteinSpan_eq_eisensteinFormCharSpace_of_ne_zero χ hk, eisensteinFormCharSpace,
    Submodule.map_comap_subtype, inf_comm]

variable [NeZero N] [NeZero t] in
/-- **`E_2^{1, 1}(t τ)` is not a modular form** (LMFDB `cmf.eisenstein_form`): for `N, t ≥ 1`, no
modular form of weight `2` on `Γ₁(N)` is the function `E_2^{1, 1}(t τ)` of the trivial characters
modulo `1` (`EisensteinSeries.charEisensteinSeries`). It is holomorphic but, like
`E₂ = -24 E_2^{1, 1}`, not invariant in weight `2` under `(1, 0; t N, 1) ∈ Γ₁(N)`
(`EisensteinSeries.E2_slash_action`), so the span `E_2(N, 1)` (`ModularForm.eisensteinSpan`) uses
`E_2^{1, 1}(τ) - t E_2^{1, 1}(t τ)` instead. -/
lemma coe_ne_charEisensteinSeries_two_one_one_comp_scaleGL_smul
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) 2) : ⇑f ≠ charEisensteinSeries 2
      (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) ∘ (scaleGL t • ·) := by
  intro hf
  let γ : SL(2, ℤ) := ⟨!![1, 0; t * N, 1], by simp⟩
  have hγe (i j : Fin 2) : γ i j = !![(1 : ℤ), 0; t * N, 1] i j := rfl
  have hc : γ 1 0 = t * N := rfl
  have hγ : γ ∈ Gamma1 N := by
    rw [Gamma1_mem]
    simp [hγe]
  have hD :
      denom (conjScale t γ N hc) (scaleGL t • UpperHalfPlane.I : ℍ) = denom γ UpperHalfPlane.I :=
    denom_conjScale_scaleGL_smul γ N hc UpperHalfPlane.I
  have hD0 : denom γ UpperHalfPlane.I ≠ 0 := denom_ne_zero _ _
  have h1 : f (γ • UpperHalfPlane.I) = denom γ UpperHalfPlane.I ^ (2 : ℤ) * f UpperHalfPlane.I :=
    SlashInvariantForm.slash_action_eqn_SL'' f hγ UpperHalfPlane.I
  rw [hf, Function.comp_apply, Function.comp_apply, charEisensteinSeries_two_one_one,
    charEisensteinSeries_two_one_one, zpow_ofNat] at h1
  have ha : E2 (scaleGL t • γ • UpperHalfPlane.I) =
      E2 (scaleGL t • UpperHalfPlane.I) * denom γ UpperHalfPlane.I ^ 2 := by
    linear_combination (-24) * h1
  have h2 : (E2 ∣[(2 : ℤ)] conjScale t γ N hc) (scaleGL t • UpperHalfPlane.I) =
      (E2 - (1 / (2 * riemannZeta 2)) • D2 (conjScale t γ N hc)) (scaleGL t • UpperHalfPlane.I) :=
    congrFun (E2_slash_action _) _
  rw [SL_slash_apply, conjScale_smul_scaleGL_smul, ha, hD, zpow_neg (denom γ UpperHalfPlane.I) 2,
    zpow_ofNat, mul_inv_cancel_right₀ (pow_ne_zero 2 hD0), Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    eq_comm, sub_eq_self] at h2
  simp only [D2] at h2
  rw [hD] at h2
  exact mul_ne_zero (by simp [riemannZeta_two]) (div_ne_zero (by simp [NeZero.ne]) hD0) h2

end ModularForm
