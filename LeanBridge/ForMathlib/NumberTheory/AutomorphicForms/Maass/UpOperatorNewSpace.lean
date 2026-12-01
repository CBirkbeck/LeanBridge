import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.MainLemma

/-!
# The operator `U_p` preserves the new space of Maass forms

For a prime `p` dividing the level `N ≠ 0`, the operator `(U F)(z) = ∑_{j < p} F((z + j)/p)` of
`UpperHalfPlane.maassUpOperator` maps the space `M(N, 1, λ)` of Maass forms of weight `0` on
`Γ₀(N)` with trivial character to itself. This file proves that it also maps the new space
`UpperHalfPlane.maassNewSpace`, the orthogonal complement of the old space for the Petersson inner
product, to itself. This is the step of the theory of Atkin and Lehner that makes a newform an
eigenfunction of `U_p` for `p ∣ N` (LMFDB `mf.maass.mwf.fourierexpansion`), done here without the
Fricke involution.

The proof computes the adjoint of `U`. With `α = diag(p, 1)`, the translations `T^j`, `j` modulo
`p`, represent the right cosets of `Γ₀(N) ∩ Γ⁰(p) = α Γ₀(Np) α⁻¹` in `Γ₀(N)`, and the lower
unipotent matrices `!![1, 0; N i, 1]` those of `Γ₀(Np)` in `Γ₀(N)`. Unfolding the sum over the
first transversal, moving the resulting fundamental domain of `Γ₀(N) ∩ Γ⁰(p)` by `α⁻¹` and folding
it along the second transversal gives `⟨U F, G⟩ = p ⟨F, Tr (G(p ·))⟩`, with `Tr` the trace from
`Γ₀(Np)` to `Γ₀(N)` (`UpperHalfPlane.maassLevelTrace`). The map `G ↦ Tr (G(p ·))` preserves the
old space. For an oldform `G(d ·)` with `G` of level `M` and `N = d M e`, it is:

* the oldform `G(p d ·)` if `p ∣ e`;
* `(Tr_{Mp → M} G(p ·))(d ·)`, with `Tr_{Mp → M} G(p ·)` of level `M`, if `p ∤ e` and `p ∣ M`;
* `p⁻¹ (√p (T_p G)(d ·) - G((d / p) ·))` if `p ∤ e M`, with `T_p` the Hecke operator of level `M`:
  then `p ∣ d`, and `!![1, 0; M e i, 1]`, `i` modulo `p`, together with a matrix of `Γ₀(M)` with
  lower row `(M, p)` represent the right cosets of `Γ₀(Mp)` in `Γ₀(M)`, as the coset
  representatives of `T_p` do.

So `U` maps the new space, which is orthogonal to the old space, to itself.

## Main results

* `UpperHalfPlane.isRightCosetTransversal_lowerUnipotent_mul`,
  `UpperHalfPlane.isRightCosetTransversal_option_lowerUnipotent`: the coset representatives of
  `Γ₀(Mp)` in `Γ₀(M)` that the trace from `Γ₀(Np)` to `Γ₀(N)` uses on an oldform.
* `UpperHalfPlane.maassPetersson_maassUpOperator`: `⟨U F, G⟩ = p ⟨F, Tr (G(p ·))⟩`.
* `UpperHalfPlane.maassLevelTrace_maassLevelRaise_mem_maassOldSpace`: `G ↦ Tr (G(p ·))` preserves
  the old space.
* `UpperHalfPlane.maassUpOperator_mem_maassNewSpace`: `U` preserves the new space.

## References

* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970).
* F. Diamond and J. Shurman, *A first course in modular forms*, Proposition 5.6.2.
-/

open MeasureTheory CongruenceSubgroup ModularGroup Matrix SpecialLinearGroup HeckeRing TauCeti

open scoped MatrixGroups Pointwise ComplexConjugate

namespace UpperHalfPlane

variable {Γ' Γ : Subgroup SL(2, ℤ)} {ι : Type*} {r : ι → SL(2, ℤ)} {S : Set ℍ} {Φ : ℍ → ℂ}
  {N M p d e : ℕ} {eigenvalue : ℂ} {F G : ℍ → ℂ} {z : ℍ} {γ : SL(2, ℤ)} {c : ℤ} (i : ZMod p)

lemma mk_mem_map_iff_of_center_le (hc : Subgroup.center SL(2, ℤ) ≤ Γ') (g : SL(2, ℤ)) :
    (g : PSL(2, ℤ)) ∈ Γ'.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) ↔ g ∈ Γ' :=
  SetLike.ext_iff.mp (Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' _).trans_le hc)) g

lemma IsRightCosetTransversal.isFundamentalDomain_iUnion_smul [Countable ι]
    (hr : IsRightCosetTransversal Γ' Γ r) (hc : Subgroup.center SL(2, ℤ) ≤ Γ') (hΓ : Γ' ≤ Γ)
    (hS : IsFundamentalDomain (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) S volume) :
    IsFundamentalDomain (Γ'.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) (⋃ i, r i • S)
      volume := by
  let r' : ι → Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) :=
    fun i ↦ ⟨_, Subgroup.mem_map_of_mem _ (hr.1 i)⟩
  have h : IsFundamentalDomain (Γ'.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) ⊓
      Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) : Subgroup PSL(2, ℤ)) (⋃ i, r' i • S)
      volume :=
    (hS.iUnion_smul_of_transversal (fun i ↦ hS.nullMeasurableSet.smul (r' i : PSL(2, ℤ)))
      ⟨fun i j hij ↦ ?_, fun q ↦ ?_⟩).of_subgroupOf
  · rwa [inf_of_le_left (Subgroup.map_mono hΓ)] at h
  · rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hij
    simp only [inv_inv] at hij
    exact (hr.2 _ (hr.1 j)).unique ((mk_mem_map_iff_of_center_le hc _).mp hij) (by simp)
  · induction q using QuotientGroup.induction_on with
    | H g =>
      rcases g with ⟨_, γ, hγ, rfl⟩
      rcases (hr.2 γ⁻¹ (inv_mem hγ)).exists with ⟨i, hi⟩
      refine ⟨i, QuotientGroup.eq.mpr ?_⟩
      rw [Subgroup.mem_subgroupOf]
      simp only [inv_inv]
      exact Subgroup.mem_map_of_mem _ (by simpa using hi)

lemma IsRightCosetTransversal.setIntegral_iUnion_smul [Fintype ι]
    (hr : IsRightCosetTransversal Γ' Γ r) (hc : Subgroup.center SL(2, ℤ) ≤ Γ')
    (hS : IsFundamentalDomain (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) S volume)
    (hΦ : ∀ i, IntegrableOn Φ (r i • S)) :
    ∫ u in ⋃ i, r i • S, Φ u = ∑ i, ∫ w in S, Φ (r i • w) := by
  have hdisj : Pairwise fun i j ↦ AEDisjoint volume (r i • S) (r j • S) := by
    intro i j hij
    let r' : ι → Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) :=
      fun i ↦ ⟨_, Subgroup.mem_map_of_mem _ (hr.1 i)⟩
    have hne : r' i ≠ r' j := fun he ↦ hij <| by
      have h : r i / r j ∈ Subgroup.center SL(2, ℤ) :=
        QuotientGroup.eq_iff_div_mem.mp (congrArg Subtype.val he)
      rw [div_eq_mul_inv] at h
      exact (hr.2 _ (hr.1 j)).unique (hc h) (by simp)
    have h : AEDisjoint volume (r' i • S) (r' j • S) := hS.aedisjoint hne
    exact h
  rw [integral_iUnion_ae (fun i ↦ hS.nullMeasurableSet.smul _) hdisj
    (integrableOn_finite_iUnion.mpr hΦ), tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Set.image_smul]
  exact (measurePreserving_smul (r i) volume).setIntegral_image_emb
    (measurableEmbedding_const_smul _) _ _

lemma center_le_gammaZeroUpper : Subgroup.center SL(2, ℤ) ≤ gammaZeroUpper M p := by
  intro y hy
  rcases mem_center_iff_eq_one_or_eq_neg_one.mp hy with rfl | rfl <;>
    simp [mem_gammaZeroUpper_iff]

lemma gammaZeroUpper_le_gamma0 : gammaZeroUpper M p ≤ Gamma0 M :=
  fun _ hy ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy.1

variable (N p) in
lemma conjGL_scaleRep_inv_eq_gammaZeroUpper (hp : p.Prime) :
    conjGL (Gamma0 (N * p)) ((GL2.scaleRep p).map (Rat.castHom ℝ))⁻¹ = gammaZeroUpper N p :=
  Subgroup.ext fun _ ↦ (mem_conjGL_scaleRep_inv_iff hp).trans mem_gammaZeroUpper_iff.symm

lemma maassLevelRaise_maassLevelRaise {a b : ℕ} (ha : 0 < a) :
    maassLevelRaise a (maassLevelRaise b G) = maassLevelRaise (b * a) G := by
  funext w
  have hw : 0 < ((a : ℂ) * w).im := by
    simpa using mul_pos (Nat.cast_pos.mpr ha) w.im_pos
  simp only [maassLevelRaise]
  rw [coe_ofComplex_of_im_pos hw, Nat.cast_mul, mul_assoc]

lemma maassLevelRaise_eq_scaleRep_smul (hp : 0 < p) :
    maassLevelRaise p G z = G ((GL2.scaleRep p).map (Rat.castHom ℝ) • z) := by
  rw [maassLevelRaise, ← coe_scaleRep_map_smul hp, ofComplex_apply]

variable [NeZero N] in
lemma maassLevelRaise_mem_maassSpace_one (hG : G ∈ maassSpace M 1 eigenvalue) (hd : 0 < d)
    (h : d * M ∣ N) : maassLevelRaise d G ∈ maassSpace N 1 eigenvalue := by
  simpa using maassLevelRaise_mem_maassSpace hG hd h

variable [NeZero N] in
lemma integrableOn_mul_conj_of_mem_maassTileSpace {H₁ H₂ : ℍ → ℂ}
    (h₁ : H₁ ∈ maassTileSpace eigenvalue) (h₂ : H₂ ∈ maassTileSpace eigenvalue) (k : SL(2, ℤ)) :
    IntegrableOn (fun z ↦ H₁ z * conj (H₂ z)) (k • gammaZeroDomain N) := by
  rw [gammaZeroDomain, Set.smul_set_iUnion]
  refine integrableOn_finite_iUnion.mpr fun q ↦ ?_
  rw [smul_smul]
  exact (h₁.2.1 _).integrable_mul (h₂.2.1 _).star

lemma lowerUnipotent_mem_gamma0_of_mul : lowerUnipotent ((M * e : ℕ) * i.val) ∈ Gamma0 M :=
  lowerUnipotent_mem_gamma0_iff.mpr <| (Int.natCast_dvd_natCast.mpr (dvd_mul_right M e)).mul_right _

variable [hp : Fact p.Prime]

lemma lowerUnipotent_mul_inv_mem_gamma0_iff (hM : M ≠ 0) (hc : γ 1 0 = M * c) :
    lowerUnipotent ((M * e : ℕ) * i.val) * γ⁻¹ ∈ Gamma0 (M * p) ↔
      (e : ZMod p) * i * ((γ 1 1 : ℤ) : ZMod p) = c := by
  have hM' : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM
  have h : (lowerUnipotent ((M * e : ℕ) * i.val) * γ⁻¹) 1 0 = M * (e * i.val * γ 1 1 - c) := by
    rw [lowerUnipotent_mul_apply_one_zero, inv_apply_zero_zero, inv_apply_one_zero, hc]
    push_cast
    ring1
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, h, Nat.cast_mul, mul_dvd_mul_iff_left hM',
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, sub_eq_zero]

/-- **For a prime `p ∣ M` and `p ∤ e`, the matrices `!![1, 0; M e i, 1]`, `i` modulo `p`,
represent the right cosets of `Γ₀(Mp)` in `Γ₀(M)`**: `!![1, 0; M e i, 1] γ⁻¹ ∈ Γ₀(Mp)` for
`γ = !![a, b; M c, d] ∈ Γ₀(M)` exactly when `e i d ≡ c` modulo `p`, and `d` is prime to `p`. -/
lemma isRightCosetTransversal_lowerUnipotent_mul (hpM : p ∣ M) (hM : M ≠ 0) (he : ¬p ∣ e) :
    IsRightCosetTransversal (Gamma0 (M * p)) (Gamma0 M) fun i : ZMod p ↦
      lowerUnipotent ((M * e : ℕ) * i.val) := by
  refine ⟨lowerUnipotent_mem_gamma0_of_mul, fun γ hγ ↦ ?_⟩
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ with ⟨c, hc⟩
  have hd : ((γ 1 1 : ℤ) : ZMod p) ≠ 0 := right_ne_zero_of_mul_eq_one <|
    intCast_mul_intCast_eq_one <| mul_eq_zero_of_right _ <|
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr <| (Int.natCast_dvd_natCast.mpr hpM).trans ⟨c, hc⟩
  have he' : (e : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr he
  refine ⟨c / ((e : ZMod p) * (γ 1 1 : ℤ)),
    (lowerUnipotent_mul_inv_mem_gamma0_iff _ hM hc).mpr ?_, fun i hi ↦ ?_⟩
  · field_simp
  · exact eq_div_of_mul_eq (mul_ne_zero he' hd) <| by
      linear_combination (lowerUnipotent_mul_inv_mem_gamma0_iff i hM hc).mp hi

/-- **For a prime `p ∤ M e`, the matrix `σ = !![a, b; M, p]` of `Γ₀(M)` and the matrices
`!![1, 0; M e i, 1]`, `i` modulo `p`, represent the right cosets of `Γ₀(Mp)` in `Γ₀(M)`**:
`σ γ⁻¹ ∈ Γ₀(Mp)` for `γ = !![a', b'; M c, d] ∈ Γ₀(M)` exactly when `p ∣ d`, and otherwise
`!![1, 0; M e i, 1] γ⁻¹ ∈ Γ₀(Mp)` exactly when `e i d ≡ c` modulo `p`. -/
lemma isRightCosetTransversal_option_lowerUnipotent (hpM : p.Coprime M) (hM : M ≠ 0) (he : ¬p ∣ e) :
    IsRightCosetTransversal (Gamma0 (M * p)) (Gamma0 M) fun o : Option (ZMod p) ↦
      o.elim (gamma0Twist M p hpM) fun i ↦ lowerUnipotent ((M * e : ℕ) * i.val) := by
  refine ⟨fun o ↦ ?_, fun γ hγ ↦ ?_⟩
  · rcases o with _ | i
    · exact gamma0Twist_mem_Gamma0 hpM
    · exact lowerUnipotent_mem_gamma0_of_mul i
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ with ⟨c, hc⟩
  have hM' : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM
  have key : gamma0Twist M p hpM * γ⁻¹ ∈ Gamma0 (M * p) ↔ ((γ 1 1 : ℤ) : ZMod p) = 0 := by
    have h : (gamma0Twist M p hpM * γ⁻¹) 1 0 = M * (γ 1 1 - p * c) := by
      rw [sl_mul_apply_one_zero, inv_apply_zero_zero, inv_apply_one_zero,
        gamma0Twist_apply_one_zero, gamma0Twist_apply_one_one, hc]
      ring1
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, h, Nat.cast_mul,
      mul_dvd_mul_iff_left hM', ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_self, zero_mul, sub_zero]
  have he' : (e : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr he
  by_cases hd : ((γ 1 1 : ℤ) : ZMod p) = 0
  · have hc0 : (c : ZMod p) ≠ 0 := fun h0 ↦ one_ne_zero <| by
      have h1 : ((γ 0 0 : ℤ) : ZMod p) * (γ 1 1 : ℤ) - (γ 0 1 : ℤ) * (γ 1 0 : ℤ) = 1 :=
        det_intCast_zmod γ p
      rw [hd, hc] at h1
      push_cast at h1
      rw [h0] at h1
      linear_combination -h1
    refine ⟨none, key.mpr hd, ?_⟩
    rintro (_ | i) hi
    · rfl
    · have h : (e : ZMod p) * i * ((γ 1 1 : ℤ) : ZMod p) = c :=
        (lowerUnipotent_mul_inv_mem_gamma0_iff i hM hc).mp hi
      rw [hd, mul_zero] at h
      exact absurd h.symm hc0
  · refine ⟨some (c / ((e : ZMod p) * (γ 1 1 : ℤ))),
      (lowerUnipotent_mul_inv_mem_gamma0_iff _ hM hc).mpr (by field_simp), ?_⟩
    rintro (_ | i) hi
    · exact absurd (key.mp hi) hd
    · exact congrArg some <| eq_div_of_mul_eq (mul_ne_zero he' hd) <| by
        linear_combination (lowerUnipotent_mul_inv_mem_gamma0_iff i hM hc).mp hi

lemma isRightCosetTransversal_heckeCosetRep (hpM : p.Coprime M) :
    IsRightCosetTransversal (Gamma0 (M * p)) (Gamma0 M) (heckeCosetRep hpM) := by
  refine ⟨heckeCosetRep_mem hpM, fun γ hγ ↦ ?_⟩
  rcases exists_heckeCosetRep_mul_mem hpM hp.out (inv_mem hγ) with ⟨i, hi⟩
  refine ⟨i, hi, fun j hj ↦ heckeCosetRep_injective hpM hp.out ?_⟩
  have h : heckeCosetRep hpM j * (heckeCosetRep hpM i)⁻¹ =
      heckeCosetRep hpM j * γ⁻¹ * (heckeCosetRep hpM i * γ⁻¹)⁻¹ := by
    group
  rw [h]
  exact mul_mem hj (inv_mem hi)

lemma sum_maassLevelRaise_lowerUnipotent [NeZero M] (hpM : p.Coprime M) (he : ¬p ∣ e)
    (hG : G ∈ maassSpace M 1 eigenvalue) :
    ∑ i : ZMod p, maassLevelRaise p G (lowerUnipotent ((M * e : ℕ) * i.val) • z) =
      √p * maassHeckeOperator p (G ∘ ofComplex) z - maassLevelLower p G z := by
  have : NeZero (M * p) := ⟨mul_ne_zero (NeZero.ne M) hp.out.ne_zero⟩
  have hH : maassLevelRaise p G ∈ maassSpace (M * p) 1 eigenvalue :=
    maassLevelRaise_mem_maassSpace_one hG hp.out.pos (dvd_of_eq (mul_comm p M))
  have hsum : ∑ o : Option (ZMod p), maassLevelRaise p G
      ((o.elim (gamma0Twist M p hpM) fun i ↦ lowerUnipotent ((M * e : ℕ) * i.val)) • z) =
      ∑ o : Option (Fin p), maassLevelRaise p G (heckeCosetRep hpM o • z) :=
    (isRightCosetTransversal_option_lowerUnipotent hpM (NeZero.ne M) he).sum_eq
      (isRightCosetTransversal_heckeCosetRep hpM)
      (fun δ hδ τ ↦ smul_eq_of_mem_maassSpace_one hH hδ) z
  have hT : maassHeckeOperator p (G ∘ ofComplex) z =
      ((√p)⁻¹ : ℝ) * ∑ o : Option (Fin p), maassLevelRaise p G (heckeCosetRep hpM o • z) := by
    simp only [maassLevelRaise_eq_scaleRep_smul hp.out.pos]
    exact maassHeckeOperator_eq_sum_heckeCosetRep hpM hp.out hG
  have hσ : maassLevelRaise p G (gamma0Twist M p hpM • z) = maassLevelLower p G z := by
    rw [maassLevelRaise_eq_scaleRep_smul hp.out.pos, scaleRep_smul_gamma0Twist_smul hpM hp.out.pos,
      smul_eq_of_mem_maassSpace_one hG (heckeTwistInfty_mem hpM), maassLevelLower,
      ← coe_scaleRep_inv_smul hp.out.pos, ofComplex_apply]
  have hp0 : (√p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.out.pos)).ne'
  rw [Fintype.sum_option, Option.elim_none, hσ] at hsum
  simp only [Option.elim_some] at hsum
  rw [hT, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
  linear_combination hsum

lemma maassLevelTrace_maassLevelRaise_of_coprime [NeZero M] (hpM : p.Coprime M) (he : ¬p ∣ e)
    (hG : G ∈ maassSpace M 1 eigenvalue) : maassLevelTrace (M * e) p (maassLevelRaise p G) z =
      (p : ℂ)⁻¹ * (√p * maassHeckeOperator p (G ∘ ofComplex) z - maassLevelLower p G z) := by
  rw [maassLevelTrace_eq_sum_zmod, sum_maassLevelRaise_lowerUnipotent hpM he hG]

variable [NeZero N]

lemma maassLevelTrace_maassLevelRaise_maassLevelRaise_mem_maassOldSpace (hpN : p ∣ N)
    (hG : G ∈ maassSpace M 1 eigenvalue) (hMN : M ≠ N) (hd : d * M ∣ N) :
    maassLevelTrace N p (maassLevelRaise p (maassLevelRaise d G)) ∈
      maassOldSpace N 1 eigenvalue := by
  rcases hd with ⟨e, he⟩
  have hN : N ≠ 0 := NeZero.ne N
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h ↦ hN (by rw [he, h, zero_mul, zero_mul])
  have hM0 : M ≠ 0 := fun h ↦ hN (by rw [he, h, mul_zero, zero_mul])
  have he0 : e ≠ 0 := fun h ↦ hN (by rw [he, h, mul_zero])
  have : NeZero M := ⟨hM0⟩
  have : NeZero (M * e) := ⟨mul_ne_zero hM0 he0⟩
  have : NeZero (M * p) := ⟨mul_ne_zero hM0 hp.out.ne_zero⟩
  have hold {d' : ℕ} {K : ℍ → ℂ} (hK : K ∈ maassSpace M 1 eigenvalue) (h : d' * M ∣ N) :
      maassLevelRaise d' K ∈ maassOldSpace N 1 eigenvalue := by
    simpa using maassLevelRaise_mem_maassOldSpace hK h hMN
  have htr : maassLevelTrace N p (maassLevelRaise p (maassLevelRaise d G)) =
      maassLevelRaise d (maassLevelTrace (M * e) p (maassLevelRaise p G)) := by
    rw [maassLevelRaise_maassLevelRaise hp.out.pos, mul_comm d p,
      ← maassLevelRaise_maassLevelRaise hd0, he, mul_assoc]
    exact maassLevelTrace_maassLevelRaise hd0
  rw [htr]
  by_cases hpe : p ∣ e
  · have hH : maassLevelRaise p G ∈ maassSpace (M * e) 1 eigenvalue :=
      maassLevelRaise_mem_maassSpace_one hG hp.out.pos <|
        (dvd_of_eq (mul_comm p M)).trans (mul_dvd_mul_left M hpe)
    rw [maassLevelTrace_eq_self hH, maassLevelRaise_maassLevelRaise hd0]
    rcases hpe with ⟨e', rfl⟩
    exact hold hG ⟨e', by rw [he]; ring1⟩
  by_cases hpM : p ∣ M
  · have hH : maassLevelRaise p G ∈ maassSpace (M * p) 1 eigenvalue :=
      maassLevelRaise_mem_maassSpace_one hG hp.out.pos (dvd_of_eq (mul_comm p M))
    have heq : maassLevelTrace (M * e) p (maassLevelRaise p G) =
        maassLevelTrace M p (maassLevelRaise p G) := by
      funext z
      rw [maassLevelTrace_eq_sum_zmod, maassLevelTrace_eq_sum_zmod,
        (isRightCosetTransversal_lowerUnipotent_mul hpM hM0 hpe).sum_eq
          (isRightCosetTransversal_lowerUnipotent hpM hM0)
          (fun δ hδ τ ↦ smul_eq_of_mem_maassSpace_one hH hδ) z]
    rw [heq]
    exact hold (maassLevelTrace_mem_maassSpace hpM hH) ⟨e, he⟩
  have hpM' : p.Coprime M := hp.out.coprime_iff_not_dvd.mpr hpM
  have hpd : p ∣ d := by
    have h : p ∣ d * M * e := he ▸ hpN
    rcases hp.out.dvd_mul.mp h with h | h
    · exact (hp.out.dvd_mul.mp h).resolve_right hpM
    · exact absurd h hpe
  rcases hpd with ⟨d₁, rfl⟩
  let TG : ℍ → ℂ := fun τ ↦ maassHeckeOperator p (G ∘ ofComplex) τ
  have hTG : TG ∈ maassSpace M 1 eigenvalue := maassHeckeOperator_mem_maassSpace hG hp.out hpM'
  have heq : maassLevelRaise (p * d₁) (maassLevelTrace (M * e) p (maassLevelRaise p G)) =
      ((p : ℂ)⁻¹ * √p) • maassLevelRaise (p * d₁) TG - (p : ℂ)⁻¹ • maassLevelRaise d₁ G := by
    funext z
    have hz : 0 < (((p * d₁ : ℕ) : ℂ) * z).im := by
      simpa using mul_pos (Nat.cast_pos.mpr hd0) z.im_pos
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have h1 : ((p * d₁ : ℕ) : ℂ) * z / p = d₁ * z := by
      push_cast
      field_simp
    have h : maassLevelTrace (M * e) p (maassLevelRaise p G) (ofComplex (((p * d₁ : ℕ) : ℂ) * z)) =
        (p : ℂ)⁻¹ * √p * maassHeckeOperator p (G ∘ ofComplex) (ofComplex (((p * d₁ : ℕ) : ℂ) * z)) -
          (p : ℂ)⁻¹ * G (ofComplex (d₁ * z)) := by
      rw [maassLevelTrace_maassLevelRaise_of_coprime hpM' hpe hG, maassLevelLower,
        coe_ofComplex_of_im_pos hz, h1]
      ring1
    exact h
  rw [heq]
  exact sub_mem (Submodule.smul_mem _ _ (hold hTG ⟨e, he⟩))
    (Submodule.smul_mem _ _ (hold hG ⟨p * e, by rw [he]; ring1⟩))

/-- **`G ↦ Tr (G(p ·))` preserves the old space**: for a prime `p ∣ N ≠ 0` and `G` in the old space
of `M(N, 1, λ)`, the trace from `Γ₀(Np)` to `Γ₀(N)` of `z ↦ G(pz)` lies in the old space. On an
oldform `G(d ·)`, `G` of level `M`, `N = d M e`, it is `G(p d ·)` if `p ∣ e`,
`(Tr_{Mp → M} G(p ·))(d ·)` if `p ∤ e` and `p ∣ M`, and `p⁻¹ (√p (T_p G)(d ·) - G((d / p) ·))` if
`p ∤ e M`. -/
lemma maassLevelTrace_maassLevelRaise_mem_maassOldSpace (hpN : p ∣ N)
    (hG : G ∈ maassOldSpace N 1 eigenvalue) :
    maassLevelTrace N p (maassLevelRaise p G) ∈ maassOldSpace N 1 eigenvalue := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨-, M, d, hM, χ', hMN, hd, hχ, G', hG', rfl⟩
    have hχ' : χ' = 1 := DirichletCharacter.changeLevel_injective hM <| by
      rw [hχ, DirichletCharacter.changeLevel_one]
    subst hχ'
    exact maassLevelTrace_maassLevelRaise_maassLevelRaise_mem_maassOldSpace hpN hG' hMN hd
  | zero =>
    have h : maassLevelRaise p (0 : ℍ → ℂ) = 0 := rfl
    rw [h, maassLevelTrace_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    have h : maassLevelRaise p (x + y) = maassLevelRaise p x + maassLevelRaise p y := rfl
    rw [h, maassLevelTrace_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    have h : maassLevelRaise p (a • x) = a • maassLevelRaise p x := rfl
    rw [h, maassLevelTrace_smul]
    exact Submodule.smul_mem _ a hx

lemma maassUpOperator_mem_maassSpace_of_dvd (hpN : p ∣ N) (hF : F ∈ maassSpace N 1 eigenvalue) :
    maassUpOperator p F ∈ maassSpace N 1 eigenvalue := by
  have : NeZero (p * N) := ⟨mul_ne_zero hp.out.ne_zero (NeZero.ne N)⟩
  exact maassUpOperator_mem_maassSpace hpN (maassSpace_le_of_dvd (dvd_mul_left N p) hF)

/-- **The adjoint of `U_p`**: for a prime `p ∣ N ≠ 0` and `F`, `G` in `M(N, 1, λ)`,
`⟨U F, G⟩ = p ⟨F, Tr (G(p ·))⟩` for `(U F)(z) = ∑_{j < p} F((z + j)/p)` and the trace `Tr` from
`Γ₀(Np)` to `Γ₀(N)`. The translations `T^j` represent the cosets of `Γ₀(N) ∩ Γ⁰(p)` in `Γ₀(N)`,
so that `⟨U F, G⟩` is the integral of `F(u / p) conj(G(u))` over a fundamental domain of
`Γ₀(N) ∩ Γ⁰(p) = α Γ₀(Np) α⁻¹`, `α = diag(p, 1)`; the substitution `u = α v` makes it the integral
of `F(v) conj(G(pv))` over a fundamental domain of `Γ₀(Np)`, which the lower unipotent matrices
`!![1, 0; N i, 1]` fold back onto `Γ₀(N) \ ℍ`. -/
lemma maassPetersson_maassUpOperator (hpN : p ∣ N) (hF : F ∈ maassSpace N 1 eigenvalue)
    (hG : G ∈ maassSpace N 1 eigenvalue) : maassPetersson N (maassUpOperator p F) G =
      p * maassPetersson N F (maassLevelTrace N p (maassLevelRaise p G)) := by
  have : NeZero (N * p) := ⟨mul_ne_zero (NeZero.ne N) hp.out.ne_zero⟩
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hD : IsFundamentalDomain ((Gamma0 N).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
      (gammaZeroDomain N) volume :=
    isFundamentalDomain_gammaZeroDomain N
  have htT :
      IsRightCosetTransversal (gammaZeroUpper N p) (Gamma0 N) fun j : ZMod p ↦ T ^ (j.val : ℤ) :=
    isRightCosetTransversal_T_zpow hpN
  have htL : IsRightCosetTransversal (Gamma0 (N * p)) (Gamma0 N) fun i : ZMod p ↦
      lowerUnipotent (N * i.val) :=
    isRightCosetTransversal_lowerUnipotent hpN (NeZero.ne N)
  have hG' : maassLevelRaise p G ∈ maassSpace (N * p) 1 eigenvalue :=
    maassLevelRaise_mem_maassSpace_one hG hp.out.pos (dvd_of_eq (mul_comm p N))
  have hFt : F ∈ maassTileSpace eigenvalue := by
    simpa using comp_sl_smul_mem_maassTileSpace hF 1
  have hGt : G ∈ maassTileSpace eigenvalue := by
    simpa using comp_sl_smul_mem_maassTileSpace hG 1
  have hG't : maassLevelRaise p G ∈ maassTileSpace eigenvalue := by
    simpa using comp_sl_smul_mem_maassTileSpace hG' 1
  have hLt : maassLevelLower p F ∈ maassTileSpace eigenvalue := by
    simpa using maassLevelLower_comp_mem_maassTileSpace hp.out.ne_zero hF 1
  have e1 : maassPetersson N (maassUpOperator p F) G = ∑ j : ZMod p, ∫ z in gammaZeroDomain N,
      maassLevelLower p F (T ^ (j.val : ℤ) • z) * conj (G (T ^ (j.val : ℤ) • z)) := by
    have h (z : ℍ) : maassUpOperator p F z * conj (G z) = ∑ j : ZMod p,
        maassLevelLower p F (T ^ (j.val : ℤ) • z) * conj (G (T ^ (j.val : ℤ) • z)) := by
      rw [maassUpOperator_eq_sum_zmod, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_of_mem_maassSpace_one hG (htT.1 j)]
    simp only [maassPetersson, h]
    refine integral_finsetSum _ fun j _ ↦ ?_
    rw [← one_smul SL(2, ℤ) (gammaZeroDomain N)]
    exact integrableOn_mul_conj_of_mem_maassTileSpace
      (maassLevelLower_comp_mem_maassTileSpace hp.out.ne_zero hF _)
      (comp_sl_smul_mem_maassTileSpace hG _) 1
  have e2 : ∑ j : ZMod p, ∫ z in gammaZeroDomain N,
      maassLevelLower p F (T ^ (j.val : ℤ) • z) * conj (G (T ^ (j.val : ℤ) • z)) =
      ∫ u in ⋃ j : ZMod p, T ^ (j.val : ℤ) • gammaZeroDomain N,
        maassLevelLower p F u * conj (G u) :=
    (htT.setIntegral_iUnion_smul center_le_gammaZeroUpper hD fun _ ↦
      integrableOn_mul_conj_of_mem_maassTileSpace hLt hGt _).symm
  have hA : IsFundamentalDomain
      ((gammaZeroUpper N p).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
      ((GL2.scaleRep p).map (Rat.castHom ℝ) •
        ⋃ i : ZMod p, lowerUnipotent (N * i.val) • gammaZeroDomain N) volume := by
    rw [← conjGL_scaleRep_inv_eq_gammaZeroUpper N p hp.out]
    exact isFundamentalDomain_smul_of_inv_conjAct_eq
      (by rw [← toConjAct_smul_gamma0_eq hp.out.pos (dvd_mul_left p N), map_inv, inv_smul_smul])
      (htL.isFundamentalDomain_iUnion_smul (CongruenceSubgroup.center_le_Gamma0 _)
        (Gamma0_le_Gamma0_of_dvd (dvd_mul_right N p)) hD)
  have hinv (g : (gammaZeroUpper N p).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) (u : ℍ) :
      maassLevelLower p F (g • u) * conj (G (g • u)) = maassLevelLower p F u * conj (G u) := by
    rcases g.2 with ⟨y, hy, hg⟩
    rw [Subgroup.smul_def, ← hg, QuotientGroup.mk'_apply, pslMk_smul,
      maassLevelLower_smul hp.out.ne_zero (fun γ hγ τ ↦ smul_eq_of_mem_maassSpace_one hF
        (Gamma0_le_Gamma0_of_dvd (dvd_mul_left N p) hγ)) hy,
      smul_eq_of_mem_maassSpace_one hG (gammaZeroUpper_le_gamma0 hy)]
  have e3 : ∫ u in ⋃ j : ZMod p, T ^ (j.val : ℤ) • gammaZeroDomain N,
      maassLevelLower p F u * conj (G u) = ∫ u in (GL2.scaleRep p).map (Rat.castHom ℝ) •
        ⋃ i : ZMod p, lowerUnipotent (N * i.val) • gammaZeroDomain N,
        maassLevelLower p F u * conj (G u) :=
    (htT.isFundamentalDomain_iUnion_smul center_le_gammaZeroUpper gammaZeroUpper_le_gamma0
      hD).setIntegral_eq hA hinv
  have e4 : ∫ u in (GL2.scaleRep p).map (Rat.castHom ℝ) •
      ⋃ i : ZMod p, lowerUnipotent (N * i.val) • gammaZeroDomain N,
      maassLevelLower p F u * conj (G u) =
      ∫ v in ⋃ i : ZMod p, lowerUnipotent (N * i.val) • gammaZeroDomain N,
        F v * conj (maassLevelRaise p G v) := by
    rw [← Set.image_smul, (measurePreserving_smul ((GL2.scaleRep p).map (Rat.castHom ℝ))
      volume).setIntegral_image_emb (measurableEmbedding_const_smul _)]
    congr 1
    funext v
    rw [maassLevelLower, coe_scaleRep_map_smul hp.out.pos, mul_div_cancel_left₀ _ hpC,
      ofComplex_apply, maassLevelRaise_eq_scaleRep_smul hp.out.pos]
  have e5 : ∫ v in ⋃ i : ZMod p, lowerUnipotent (N * i.val) • gammaZeroDomain N,
      F v * conj (maassLevelRaise p G v) = ∑ i : ZMod p, ∫ z in gammaZeroDomain N,
        F (lowerUnipotent (N * i.val) • z) *
          conj (maassLevelRaise p G (lowerUnipotent (N * i.val) • z)) :=
    htL.setIntegral_iUnion_smul (CongruenceSubgroup.center_le_Gamma0 _) hD fun _ ↦
      integrableOn_mul_conj_of_mem_maassTileSpace hFt hG't _
  have e6 : ∑ i : ZMod p, ∫ z in gammaZeroDomain N, F (lowerUnipotent (N * i.val) • z) *
      conj (maassLevelRaise p G (lowerUnipotent (N * i.val) • z)) =
      p * maassPetersson N F (maassLevelTrace N p (maassLevelRaise p G)) := by
    simp only [smul_eq_of_mem_maassSpace_one hF (htL.1 _)]
    rw [← integral_finsetSum _ fun i _ ↦ ?_, maassPetersson, ← integral_const_mul]
    · congr 1
      funext z
      rw [maassLevelTrace_eq_sum_zmod, map_mul, map_sum, map_inv₀, Complex.conj_natCast,
        ← Finset.mul_sum]
      field_simp
    · rw [← one_smul SL(2, ℤ) (gammaZeroDomain N)]
      exact integrableOn_mul_conj_of_mem_maassTileSpace hFt
        (comp_sl_smul_mem_maassTileSpace hG' _) 1
  exact e1.trans <| e2.trans <| e3.trans <| e4.trans <| e5.trans e6

/-- **`U_p` preserves the new space** (the step towards LMFDB `mf.maass.mwf.fourierexpansion` at the
primes dividing the level): for a prime `p ∣ N ≠ 0` and `F` in the new space of `M(N, 1, λ)`, the
function `(U F)(z) = ∑_{j < p} F((z + j)/p)` lies in the new space, as
`⟨U F, G⟩ = p ⟨F, Tr (G(p ·))⟩` (`maassPetersson_maassUpOperator`) and `Tr (G(p ·))` is old for
every old `G` (`maassLevelTrace_maassLevelRaise_mem_maassOldSpace`). -/
lemma maassUpOperator_mem_maassNewSpace (hpN : p ∣ N) (hF : F ∈ maassNewSpace N 1 eigenvalue) :
    maassUpOperator p F ∈ maassNewSpace N 1 eigenvalue := by
  refine ⟨maassUpOperator_mem_maassSpace_of_dvd hpN hF.1, fun G hG ↦ ?_⟩
  rw [maassPetersson_maassUpOperator hpN hF.1 (maassOldSpace_le N 1 eigenvalue hG),
    hF.2 _ (maassLevelTrace_maassLevelRaise_mem_maassOldSpace hpN hG), mul_zero]

end UpperHalfPlane
