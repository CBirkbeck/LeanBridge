import LeanBridge.ForMathlib.NumberTheory.ModularForms.Twist.AlmostAllPrimes
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Primes
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Nebentypus

/-!
# The twist of a newform is unique and has its weight

For a newform `f` of level `N` and weight `k` and a primitive Dirichlet character `ψ` of positive
modulus `M`, the twist `f ⊗ ψ` (LMFDB `cmf.twist`) is the newform `g` with `aₙ(g) = ψ(n) aₙ(f)`
for every `n` prime to `N` and `M` (`HeckeRing.GL2.Newform.IsTwistBy`). It exists
(`HeckeRing.GL2.Newform.exists_isTwistBy`). This file proves that it has the weight of `f`, that
it is unique among the newforms of all levels and weights, and that it is Tau Ceti's primitive twist
`HeckeRing.GL2.Newform.primitiveTwist f ψ`. It also proves that LeanBridge's twist equivalence,
defined through `a_p(g) = ψ(p) a_p(f)` at almost all primes
(`HeckeRing.GL2.Newform.IsTwistEquivalent`), is the LMFDB's relation `g = f ⊗ ψ` for some `ψ`
between newforms of the same weight.

A twist has the weight of `f`: at a prime `p` not dividing the levels and `M`, the twist condition
at `p` and at `p²` with the Hecke recurrence `a_{p²} = a_p² - χ(p) p^{k-1}`
(`HeckeRing.GL2.Newform.qExpansion_coeff_prime_sq`) gives `χ_g(p) p^{k'-1} = ψ(p)² χ_f(p) p^{k-1}`,
where the values of the characters have absolute value `1`. Uniqueness is strong multiplicity one
across levels: newforms of the same weight with the same `a_p` at almost all primes have the same
`aₙ` at every `n` prime to their levels
(`HeckeRing.GL2.Newform.qExpansion_coeff_eq_of_eventually_coeff_eq`), so they have the same level
and are the same function
(`HeckeRing.GL2.Newform.level_eq_and_coe_eq_of_forall_notMem_qExpansion_coeff_eq`).

So newforms that are twist equivalent in the LMFDB's sense have the same weight; the LMFDB's twist
equivalence is an equivalence relation on the newforms of all levels and weights
(`HeckeRing.GL2.Newform.equivalence_exists_isTwistBy`), and its classes, the twist classes, are
those of LeanBridge's `HeckeRing.GL2.Newform.twistEquivalence` among the newforms of one weight
(`HeckeRing.GL2.Newform.mem_twistClass_iff_exists_isTwistBy`).

## Main results

* `HeckeRing.GL2.Newform.IsTwistBy.weight_eq`: a twist of `f` has the weight of `f`.
* `HeckeRing.GL2.Newform.isTwistBy_primitiveTwist`: Tau Ceti's primitive twist of `f` by `ψ` is
  the twist `f ⊗ ψ`.
* `HeckeRing.GL2.Newform.IsTwistBy.sigma_eq`: the twist `f ⊗ ψ` is unique among the newforms of
  all levels and weights.
* `HeckeRing.GL2.Newform.isTwistBy_iff_isTwistAtAlmostAllPrimes`: for `g` of the weight of `f`, of
  any level, `g = f ⊗ ψ` exactly when `a_p(g) = ψ(p) a_p(f)` at almost all primes.
* `HeckeRing.GL2.Newform.isTwistEquivalent_iff_exists_isTwistBy`: twist equivalence is the
  LMFDB's relation.
* `HeckeRing.GL2.Newform.mem_twistClass_iff_exists_isTwistBy`: the twist class of `f` is the set of
  the twists of `f`.
* `HeckeRing.GL2.Newform.equivalence_exists_isTwistBy`: the LMFDB's twist equivalence is an
  equivalence relation on the newforms of all levels and weights.

## References

* T. Miyake, *Modular forms*, Springer, 1989, Theorem 4.6.19.
-/

open UpperHalfPlane

namespace HeckeRing.GL2.Newform

variable {N N' N'' M : ℕ} [NeZero N] [NeZero N'] [NeZero N''] {k : ℤ} {f : Newform N k}
    {ψ : DirichletCharacter ℂ M} {g₁ : Newform N' k} {g₂ : Newform N'' k}

lemma sigma_eq_of_eventually_coeff_eq (h : ∀ᶠ p in Filter.cofinite, p.Prime →
    (qExpansion 1 g₂.toCuspForm).coeff p = (qExpansion 1 g₁.toCuspForm).coeff p) :
    (⟨⟨N', NeZero.pos N'⟩, g₁⟩ : Σ L : ℕ+, Newform L k) = ⟨⟨N'', NeZero.pos N''⟩, g₂⟩ := by
  rcases level_eq_and_coe_eq_of_forall_notMem_qExpansion_coeff_eq g₁ g₂ (S := ∅) fun n hn₁ hn₂ _ ↦
    (qExpansion_coeff_eq_of_eventually_coeff_eq h (hn₁.mul_right hn₂)).symm with ⟨rfl, hcoe⟩
  exact Sigma.ext rfl <| heq_of_eq <| Newform.ext <| DFunLike.coe_injective hcoe

lemma coe_eq_of_eventually_coeff_eq (h : ∀ᶠ p in Filter.cofinite, p.Prime →
    (qExpansion 1 g₂.toCuspForm).coeff p = (qExpansion 1 g₁.toCuspForm).coeff p) :
    ⇑g₁.toCuspForm = ⇑g₂.toCuspForm :=
  congrArg (fun y : Σ L : ℕ+, Newform L k ↦ ⇑y.2.toCuspForm) (sigma_eq_of_eventually_coeff_eq h)

private lemma norm_apply_natCast_eq_one {L p : ℕ} (χ : DirichletCharacter ℂ L) (hp : p.Coprime L) :
    ‖χ p‖ = 1 := by
  rw [← ZMod.coe_unitOfCoprime p hp]
  exact χ.unit_norm_eq_one _

/-- **A twist of `f` has the weight of `f`** (LMFDB `cmf.twist`): if the newform `g` of weight `k'`
is the twist `f ⊗ ψ` of the newform `f` of weight `k`, then `k' = k`. At a prime `p` not dividing
`N`, `M` and the level of `g`, the twist condition at `p` and at `p²` and the Hecke recurrence
`a_{p²} = a_p² - χ(p) p^{k-1}` of `f` and of `g` give `χ_g(p) p^{k'-1} = ψ(p)² χ_f(p) p^{k-1}`,
and the character values have absolute value `1`. -/
lemma IsTwistBy.weight_eq {k' : ℤ} {g : Newform N' k'} (hg : f.IsTwistBy ψ g) : k' = k := by
  rcases Nat.exists_infinite_primes (N * M * N' + 1) with ⟨p, hpL, hp⟩
  have hpc : p.Coprime (N * M * N') :=
    Nat.coprime_of_lt_prime (mul_ne_zero (mul_ne_zero (NeZero.ne N) hg.1) (NeZero.ne N')) hpL hp
  have hpNM : p.Coprime (N * M) := hpc.coprime_dvd_right (dvd_mul_right _ _)
  have h₂ : (qExpansion 1 g.toCuspForm).coeff (p ^ 2) =
      ψ (p ^ 2 : ℕ) * (qExpansion 1 f.toCuspForm).coeff (p ^ 2) :=
    hg.2.2 _ (hpNM.pow_left 2)
  rw [qExpansion_coeff_prime_sq g hp, qExpansion_coeff_prime_sq f hp, hg.2.2 p hpNM, Nat.cast_pow,
    map_pow] at h₂
  have hχ :
      g.dirichletLift p * (p : ℂ) ^ (k' - 1) = ψ p ^ 2 * f.dirichletLift p * (p : ℂ) ^ (k - 1) := by
    linear_combination -h₂
  have hn : ‖g.dirichletLift p * (p : ℂ) ^ (k' - 1)‖ =
      ‖ψ p ^ 2 * f.dirichletLift p * (p : ℂ) ^ (k - 1)‖ :=
    congrArg norm hχ
  rw [norm_mul, norm_mul, norm_mul, norm_pow,
    norm_apply_natCast_eq_one _ (hpc.coprime_dvd_right (dvd_mul_left _ _)),
    norm_apply_natCast_eq_one _ (hpNM.coprime_dvd_right (dvd_mul_left _ _)),
    norm_apply_natCast_eq_one _ (hpNM.coprime_dvd_right (dvd_mul_right _ _)), norm_zpow, norm_zpow,
    Complex.norm_natCast, one_pow, one_mul, one_mul, one_mul] at hn
  exact sub_left_injective <|
    zpow_right_injective₀ (Nat.cast_pos.mpr hp.pos) (Nat.one_lt_cast.mpr hp.one_lt).ne' hn

variable [NeZero M] in
/-- **The twist `f ⊗ ψ` is Tau Ceti's primitive twist** (LMFDB `cmf.twist`): for a primitive
character `ψ` of positive modulus, the newform `primitiveTwist f ψ`, of level
`primitiveTwistLevel f ψ`, satisfies `aₙ = ψ(n) aₙ(f)` at every `n` prime to `N` and `M`. -/
lemma isTwistBy_primitiveTwist (hψ : ψ.IsPrimitive) : f.IsTwistBy ψ (f.primitiveTwist ψ) := by
  rcases f.exists_isTwistBy hψ with ⟨R, g', -, hg'⟩
  have hcoe : ⇑g'.toCuspForm = ⇑(f.primitiveTwist ψ).toCuspForm :=
    coe_eq_of_eventually_coeff_eq <|
      (eventually_prime_coprime (mul_ne_zero (NeZero.ne N) (NeZero.ne M))).mono fun p hpNM hp ↦ by
        rw [qExpansion_coeff_primitiveTwist f ψ hp
          ((hpNM hp).coprime_dvd_right (dvd_mul_right N M))
          ((hpNM hp).coprime_dvd_right (dvd_mul_left M N)), hg'.2.2 p (hpNM hp)]
  exact ⟨hg'.1, hg'.2.1, fun n hn ↦ hcoe ▸ hg'.2.2 n hn⟩

/-- **The twist `f ⊗ ψ` is unique** (LMFDB `cmf.twist`): two newforms, of any levels and weights,
that are twists of `f` by `ψ` have the same level and weight and are the same newform. Both have the
weight of `f` (`IsTwistBy.weight_eq`), and newforms of one weight with the same `a_p` at almost all
primes have the same level and are equal, by strong multiplicity one across levels. -/
lemma IsTwistBy.sigma_eq {k₁ k₂ : ℤ} {g : Newform N' k₁} {g' : Newform N'' k₂}
    (hg : f.IsTwistBy ψ g) (hg' : f.IsTwistBy ψ g') :
    (⟨⟨N', NeZero.pos N'⟩, k₁, g⟩ : Σ (L : ℕ+) (k : ℤ), Newform L k) =
      ⟨⟨N'', NeZero.pos N''⟩, k₂, g'⟩ := by
  rcases hg.weight_eq.symm with rfl
  rcases hg'.weight_eq.symm with rfl
  refine congrArg
    (fun x : Σ L : ℕ+, Newform L k ↦ (⟨x.1, k, x.2⟩ : Σ (L : ℕ+) (k : ℤ), Newform L k))
    (sigma_eq_of_eventually_coeff_eq ?_)
  filter_upwards [hg.isTwistAtAlmostAllPrimes, hg'.isTwistAtAlmostAllPrimes] with p hp hp' hpp
  rw [hp hpp, hp' hpp]

/-- **The twist through almost all primes, at every level** (LMFDB `cmf.twist`): for a newform `g`
of the weight of `f` and of any level, and a primitive character `ψ` of positive modulus,
`g = f ⊗ ψ` exactly when `a_p(g) = ψ(p) a_p(f)` at all but finitely many primes `p`. -/
lemma isTwistBy_iff_isTwistAtAlmostAllPrimes (hM : M ≠ 0) (hψ : ψ.IsPrimitive) :
    f.IsTwistBy ψ g₁ ↔ f.IsTwistAtAlmostAllPrimes ψ g₁ := by
  have : NeZero M := ⟨hM⟩
  refine ⟨IsTwistBy.isTwistAtAlmostAllPrimes, fun hg ↦ ?_⟩
  have hf : f.IsTwistBy ψ (f.primitiveTwist ψ) := isTwistBy_primitiveTwist hψ
  have hcoe : ⇑g₁.toCuspForm = ⇑(f.primitiveTwist ψ).toCuspForm := by
    refine coe_eq_of_eventually_coeff_eq ?_
    filter_upwards [hg, hf.isTwistAtAlmostAllPrimes] with p hp₁ hp₂ hp
    rw [hp₁ hp, hp₂ hp]
  exact ⟨hM, hψ, fun n hn ↦ hcoe ▸ hf.2.2 n hn⟩

/-- **Twist equivalence is the LMFDB's** (LMFDB `cmf.twist`): a newform `g` of the weight of `f`
and of any level is twist equivalent to `f` exactly when it is the twist `f ⊗ ψ` of `f` by some
character `ψ`, primitive and of positive modulus as `IsTwistBy` requires. -/
lemma isTwistEquivalent_iff_exists_isTwistBy :
    f.IsTwistEquivalent g₁ ↔ ∃ (L : ℕ) (χ : DirichletCharacter ℂ L), f.IsTwistBy χ g₁ :=
  ⟨fun hfg ↦ by
    rcases isTwistEquivalent_iff_exists_isPrimitive.mp hfg with ⟨L, χ, hχ, hg⟩
    exact ⟨L, χ, (isTwistBy_iff_isTwistAtAlmostAllPrimes L.ne_zero hχ).mpr hg⟩,
    fun ⟨_, _, hg⟩ ↦ hg.isTwistEquivalent⟩

/-- **The twist class of `f` is the set of its twists** (LMFDB `cmf.twist`): a newform of the
weight of `f` lies in the twist class of `f` exactly when it is a twist `f ⊗ ψ` of `f`. Every twist
of `f` has the weight of `f` (`IsTwistBy.weight_eq`). -/
lemma mem_twistClass_iff_exists_isTwistBy {x : Σ L : ℕ+, Newform L k} :
    x ∈ f.twistClass ↔ ∃ (L : ℕ) (χ : DirichletCharacter ℂ L), f.IsTwistBy χ x.2 :=
  mem_twistClass.trans isTwistEquivalent_iff_exists_isTwistBy

/-- **Twist equivalence is an equivalence relation** (LMFDB `cmf.twist`): the relation `g = f ⊗ ψ`
for some character `ψ`, on the newforms of all levels and weights. Its classes lie in one weight
(`IsTwistBy.weight_eq`), where they are the twist classes `twistClass`
(`mem_twistClass_iff_exists_isTwistBy`). -/
lemma equivalence_exists_isTwistBy : Equivalence fun x y : Σ (L : ℕ+) (k : ℤ), Newform L k ↦
    ∃ (M : ℕ) (χ : DirichletCharacter ℂ M), x.2.2.IsTwistBy χ y.2.2 := by
  refine ⟨fun x ↦ ⟨1, 1, isTwistBy_one x.2.2⟩, ?_, ?_⟩
  · rintro ⟨L₁, k₁, f₁⟩ ⟨L₂, k₂, f₂⟩ ⟨M₁, χ₁, h₁₂⟩
    rcases h₁₂.weight_eq with rfl
    exact isTwistEquivalent_iff_exists_isTwistBy.mp h₁₂.isTwistEquivalent.symm
  · rintro ⟨L₁, k₁, f₁⟩ ⟨L₂, k₂, f₂⟩ ⟨L₃, k₃, f₃⟩ ⟨M₁, χ₁, h₁₂⟩ ⟨M₂, χ₂, h₂₃⟩
    rcases h₁₂.weight_eq with rfl
    rcases h₂₃.weight_eq with rfl
    exact isTwistEquivalent_iff_exists_isTwistBy.mp
      (h₁₂.isTwistEquivalent.trans h₂₃.isTwistEquivalent)

end HeckeRing.GL2.Newform
