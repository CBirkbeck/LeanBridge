import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.FourierJacobiCoefficient
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.HeckeEigenbasis
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SaitoKurokawaEigenvalues

/-!
# The Hecke operators on the Maass space

The cuspidal Maass space of weight `k` is the space of the Maass lifts `Vφ` of the Jacobi cusp forms
`φ` of weight `k` and index `1`, a space of Siegel cusp forms of degree `2` on `Sp(4, ℤ)`. This file
proves that the Hecke operator `T(p)` preserves it, for every prime `p`.

* A cusp form `F` of weight `k + 1` lies in the Maass space if and only if its Fourier coefficients
  satisfy the Maass relations: for some function `C` of the discriminant, the coefficient of `F` at
  every positive definite binary quadratic form `[n, r, m]` of discriminant `-N` is
  `∑_{d ∣ (n, r, m)} d^k C(N/d²)` (`SiegelUpperHalfSpace.maassFormCoeff`). Then `F` is the Maass
  lift of its first Fourier–Jacobi coefficient.
* On these coefficients `T(p)` is `C ↦ C ∣ T(p) + (p^{k-1} + p^k) C`, where `C ∣ T(p)` is the action
  `C(p²N) + (-N/p) p^{k-1} C(N) + p^{2k-1} C(N/p²)` of the Hecke operator of index `1` on Jacobi
  forms (Eichler and Zagier, Theorem 4.5). For an eigenvector `C` this is the committed
  `SiegelUpperHalfSpace.heckeTp_maassFormCoeff`, and the proof is the same: both sides are sums over
  the divisors `d p^j` of the content, `d` prime to `p`, and agree for each `d`.

## Main definitions

* `SiegelUpperHalfSpace.heckeDiscrCoeff`: the action of `T(p)` on functions of the discriminant.
* `SiegelUpperHalfSpace.cuspidalMaassSpace`: the cuspidal Maass space.

## Main results

* `SiegelUpperHalfSpace.heckeTp_maassFormCoeff_eq_add`: `T(p)` on the Maass coefficients.
* `SiegelUpperHalfSpace.degreeTwoCoeff_heckeOperator_Tp_maassLift`: the Fourier coefficients of
  `Vφ ∣ T(p)`.
* `SiegelUpperHalfSpace.maassLift_fourierJacobiCoeff_one`: a cusp form whose Fourier coefficients
  satisfy the Maass relations is the Maass lift of its first Fourier–Jacobi coefficient.
* `SiegelUpperHalfSpace.mem_cuspidalMaassSpace_iff_degreeTwoCoeff`: the Maass relations cut out the
  cuspidal Maass space.
* `SiegelUpperHalfSpace.heckeOperator_Tp_mem_cuspidalMaassSpace`: `T(p)` preserves the cuspidal
  Maass space.

## References

* M. Eichler and D. Zagier, *The theory of Jacobi forms*, Birkhäuser, 1985, §4 and §6.
* H. Maass, *Über eine Spezialschar von Modulformen zweiten Grades*, Invent. Math. 52 (1979),
  95–104.
-/

open Finset ModularForm TauCeti BinaryQuadraticForm HeckeRing UpperHalfPlane

namespace SiegelUpperHalfSpace

local notation "Γ₂" => heckeGamma (Fin 2)

variable {p : ℕ} [Fact p.Prime] {k : ℤ} {C C' : ℤ → ℂ} {f : BinaryQuadraticForm ℤ} {φ : ℍ × ℂ → ℂ}
  {F : SiegelUpperHalfSpace (Fin 2) → ℂ}

/-! ### The Hecke operator `T(p)` on the Maass coefficients -/

variable (p k C) in
/-- The **action of `T(p)` on a function `C` of the discriminant**, in weight `k + 1`:
`(C ∣ T(p))(N) = C(p²N) + (-N/p) p^{k-1} C(N) + p^{2k-1} C(N/p²)`, where `(-N/p)` is the Kronecker
symbol (`ModularForm.negKronecker`) and `C(N/p²) = 0` unless `p² ∣ N`. If `C(N)` are the
coefficients by discriminant of a Jacobi form `φ` of index `1`, these are the coefficients of
`φ ∣ T(p)` at the `N ≡ 0, 3 (mod 4)` (Eichler and Zagier, Theorem 4.5). -/
noncomputable def heckeDiscrCoeff (N : ℤ) : ℂ :=
  C ((p : ℤ) ^ 2 * N) + negKronecker p N * (p : ℂ) ^ (k - 1) * C N +
    (p : ℂ) ^ (2 * k - 1) * discrCoeff C N p

private lemma tp_local_identity_add {q t P W χ : ℂ} {u w : ℕ → ℂ} {a : ℕ} (ht : t = q * P)
    (hW : W = P * t) (hrel : ∀ j < a, w (j + 1) = u j + W * u (j + 2))
    (hrela : w (a + 1) = u a + χ * P * u (a + 1) + W * u (a + 2)) :
    W * ∑ j ∈ range a, t ^ j * u (j + 2) + P * ((q + 1) * ∑ j ∈ range a, t ^ j * u (j + 1) +
      (1 + χ) * t ^ a * u (a + 1) + t ^ (a + 1) * u (a + 2)) + ∑ j ∈ range (a + 2), t ^ j * u j =
        ∑ j ∈ range (a + 1), t ^ j * w (j + 1) +
          (P + t) * ∑ j ∈ range (a + 1), t ^ j * u (j + 1) := by
  have hsum : ∑ j ∈ range a, t ^ j * w (j + 1) = ∑ j ∈ range a, t ^ j * u j +
      W * ∑ j ∈ range a, t ^ j * u (j + 2) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j hj ↦ by
      linear_combination t ^ j * hrel j (mem_range.mp hj)
  have e₁ : ∑ j ∈ range (a + 2), t ^ j * u j = ∑ j ∈ range a, t ^ j * u j + t ^ a * u a +
      t ^ (a + 1) * u (a + 1) := by
    rw [sum_range_succ, sum_range_succ]
  have e₂ (v : ℕ → ℂ) : ∑ j ∈ range (a + 1), t ^ j * v (j + 1) = ∑ j ∈ range a, t ^ j * v (j + 1) +
      t ^ a * v (a + 1) :=
    sum_range_succ _ _
  rw [e₁, e₂, e₂]
  linear_combination (-1 : ℂ) * hsum - t ^ a * hrela - (∑ j ∈ range a, t ^ j * u (j + 1)) * ht -
    t ^ a * u (a + 2) * hW

private lemma discrCoeff_heckeDiscrCoeff (hf : 0 < f.a ∧ f.discrim < 0) {d : ℕ}
    (hd : d ∈ (ordCompl[p] f.content).divisors) {j : ℕ} (hj : j ≤ f.content.factorization p) :
    discrCoeff (heckeDiscrCoeff p k C) ((p : ℤ) ^ 2 * -f.discrim) (d * p ^ (j + 1)) =
      discrCoeff C ((p : ℤ) ^ 2 * -f.discrim) (d * p ^ j) +
        negKronecker p (-f.discrim / ((d * p ^ j : ℕ) : ℤ) ^ 2) * (p : ℂ) ^ (k - 1) *
          discrCoeff C ((p : ℤ) ^ 2 * -f.discrim) (d * p ^ (j + 1)) +
        (p : ℂ) ^ (2 * k - 1) * discrCoeff C ((p : ℤ) ^ 2 * -f.discrim) (d * p ^ (j + 2)) := by
  have hp : p.Prime := Fact.out
  have hm : d * p ^ j ∣ f.content := mul_pow_dvd_content hd hj
  have hm₀ : d * p ^ j ≠ 0 := ne_zero_of_dvd_ne_zero (content_ne_zero hf) hm
  have e₀ : (p : ℤ) ^ 2 * -f.discrim =
      ((d * p ^ j : ℕ) : ℤ) ^ 2 * ((p : ℤ) ^ 2 * -(divForm (d * p ^ j : ℕ) f).discrim) := by
    rw [neg_discrim_eq_sq_mul hm]
    ring1
  have hu₀ : discrCoeff C ((p : ℤ) ^ 2 * -f.discrim) (d * p ^ j) =
      C ((p : ℤ) ^ 2 * -(divForm (d * p ^ j : ℕ) f).discrim) := by
    rw [e₀, discrCoeff_of_dvd (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm₀))]
  have hu₁ (E : ℤ → ℂ) : discrCoeff E ((p : ℤ) ^ 2 * -f.discrim) (d * p ^ (j + 1)) =
      E (-(divForm (d * p ^ j : ℕ) f).discrim) := by
    have e : d * p ^ (j + 1) = d * p ^ j * (p * 1) := by ring1
    rw [e₀, e, discrCoeff_mul hm₀, discrCoeff_mul hp.ne_zero, discrCoeff_one]
  have hu₂ : discrCoeff C ((p : ℤ) ^ 2 * -f.discrim) (d * p ^ (j + 2)) =
      discrCoeff C (-(divForm (d * p ^ j : ℕ) f).discrim) p := by
    have e : d * p ^ (j + 2) = d * p ^ j * (p * p) := by ring1
    rw [e₀, e, discrCoeff_mul hm₀, discrCoeff_mul hp.ne_zero]
  rw [neg_discrim_div_sq hm₀ hm, hu₀, hu₁, hu₁, hu₂, heckeDiscrCoeff]

/-- **The Hecke operator `T(p)` on the Maass coefficients**: for the Maass coefficients
`A(f) = ∑_{d ∣ e(f)} d^k C(N/d²)` of a function `C` of the discriminant that vanishes at the
positive `N ≡ 1, 2 (mod 4)`, with `e(f)` the content and `-N` the discriminant of `f`, the
coefficient at `f` of `T(p)` is that of `C ∣ T(p) + (p^{k-1} + p^k) C`
(`SiegelUpperHalfSpace.heckeDiscrCoeff`). For `C ∣ T(p) = a C` it is
`SiegelUpperHalfSpace.heckeTp_maassFormCoeff`. -/
lemma heckeTp_maassFormCoeff_eq_add (h0 : ∀ N : ℤ, 0 < N → (N % 4 = 1 ∨ N % 4 = 2) → C N = 0) :
    (p : ℂ) ^ (2 * k - 1) * (if p ∣ f.content then maassFormCoeff k C (divForm p f) else 0) +
      (p : ℂ) ^ (k - 1) * ∑ ℓ : Option (Fin p), (if p ∣ (f.lineForm p ℓ).content then
        maassFormCoeff k C (divForm p (f.lineForm p ℓ)) else 0) + maassFormCoeff k C ((p : ℤ) • f) =
      maassFormCoeff k (heckeDiscrCoeff p k C) f +
        ((p : ℂ) ^ (k - 1) + (p : ℂ) ^ k) * maassFormCoeff k C f := by
  have hp : p.Prime := Fact.out
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  by_cases hf : 0 < f.a ∧ f.discrim < 0
  · have ht : (p : ℂ) ^ k = p * (p : ℂ) ^ (k - 1) := by
      rw [← zpow_one_add₀ hp₀, add_sub_cancel]
    have hW : (p : ℂ) ^ (2 * k - 1) = (p : ℂ) ^ (k - 1) * (p : ℂ) ^ k := by
      rw [← zpow_add₀ hp₀]
      exact congrArg _ (by ring1)
    rw [ite_maassFormCoeff_divForm hp hf, sum_ite_maassFormCoeff_divForm_lineForm hp hf,
      maassFormCoeff_smul_eq_sum hp hf, maassFormCoeff_eq_sum_self hp hf,
      maassFormCoeff_eq_sum_self hp hf, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun d hd ↦ ?_
    rw [sum_range_lineCount_mul hf h0 hd]
    have hrel (j : ℕ) (hj : j < f.content.factorization p) :
        discrCoeff (heckeDiscrCoeff p k C) ((p : ℤ) ^ 2 * -f.discrim) (d * p ^ (j + 1)) =
          discrCoeff C ((p : ℤ) ^ 2 * -f.discrim) (d * p ^ j) +
            (p : ℂ) ^ (2 * k - 1) * discrCoeff C ((p : ℤ) ^ 2 * -f.discrim) (d * p ^ (j + 2)) := by
      rw [discrCoeff_heckeDiscrCoeff hf hd hj.le, negKronecker_neg_discrim_div_eq_zero hd hj,
        Int.cast_zero, zero_mul, zero_mul, add_zero]
    have hrela : discrCoeff (heckeDiscrCoeff p k C) ((p : ℤ) ^ 2 * -f.discrim)
        (d * p ^ (f.content.factorization p + 1)) =
        discrCoeff C ((p : ℤ) ^ 2 * -f.discrim) (d * p ^ f.content.factorization p) +
          negKronecker p (-(divForm ((p : ℤ) ^ f.content.factorization p) f).discrim) *
            (p : ℂ) ^ (k - 1) *
              discrCoeff C ((p : ℤ) ^ 2 * -f.discrim) (d * p ^ (f.content.factorization p + 1)) +
          (p : ℂ) ^ (2 * k - 1) *
            discrCoeff C ((p : ℤ) ^ 2 * -f.discrim) (d * p ^ (f.content.factorization p + 2)) := by
      rw [← negKronecker_neg_discrim_div_factorization hf hd]
      exact discrCoeff_heckeDiscrCoeff hf hd le_rfl
    linear_combination (d : ℂ) ^ k * tp_local_identity_add
      (u := fun j ↦ discrCoeff C ((p : ℤ) ^ 2 * -f.discrim) (d * p ^ j))
      (w := fun j ↦ discrCoeff (heckeDiscrCoeff p k C) ((p : ℤ) ^ 2 * -f.discrim) (d * p ^ j))
      ht hW hrel hrela
  · have h₁ (ℓ : Option (Fin p)) : (if p ∣ (f.lineForm p ℓ).content then
        maassFormCoeff k C (divForm p (f.lineForm p ℓ)) else 0) = 0 :=
      ite_maassFormCoeff_divForm_eq_zero hp.ne_zero fun h ↦
        hf ((posDef_lineForm_iff hp.ne_zero ℓ).mp h)
    have h₂ : maassFormCoeff k C ((p : ℤ) • f) = 0 :=
      maassFormCoeff_eq_zero fun h ↦ hf ((posDef_smul_iff (Int.natCast_pos.mpr hp.pos)).mp h)
    rw [ite_maassFormCoeff_divForm_eq_zero hp.ne_zero hf, Fintype.sum_eq_zero _ h₁, h₂,
      maassFormCoeff_eq_zero hf, maassFormCoeff_eq_zero hf]
    ring1

lemma maassFormCoeff_add_mul (c : ℂ) : maassFormCoeff k (fun N ↦ C N + c * C' N) f =
    maassFormCoeff k C f + c * maassFormCoeff k C' f := by
  rw [maassFormCoeff, maassFormCoeff, maassFormCoeff]
  split_ifs
  · rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun d _ ↦ by ring1
  · rw [mul_zero, add_zero]

/-- **The Fourier coefficients of `Vφ ∣ T(p)`** (LMFDB `mf.siegel.hecke_operator`), for the Maass
lift `Vφ` of a Jacobi cusp form `φ` of weight `k + 1` and index `1` with coefficients `c(N)` by
discriminant: they are the Maass coefficients of `c ∣ T(p) + (p^{k-1} + p^k) c`
(`SiegelUpperHalfSpace.heckeDiscrCoeff`). -/
lemma degreeTwoCoeff_heckeOperator_Tp_maassLift (hφ : φ ∈ jacobiCuspFormSpace (k + 1) 1)
    (hF : maassLift (k + 1) φ ∈
      slashInvariantsOf (TauCeti.detPowerRep ℂ 2 (k + 1)) (heckeMonoidAt (Fin 2) p) Γ₂)
    (T : ℤ × ℤ × ℤ) :
    degreeTwoCoeff (heckeOperator (TauCeti.detPowerRep ℂ 2 (k + 1)) (heckeCosetDiag p 0 0 1)
      ⟨_, hF⟩).val T = maassFormCoeff k (fun N ↦ heckeDiscrCoeff p k
        (fun N ↦ jacobiDiscrCoeff φ N.toNat) N + ((p : ℂ) ^ (k - 1) + (p : ℂ) ^ k) *
          jacobiDiscrCoeff φ N.toNat) ⟨T.1, T.2.1, T.2.2⟩ := by
  have e₁ : 2 * (k + 1) - 3 = 2 * k - 1 := by ring1
  have e₂ : k + 1 - 2 = k - 1 := by ring1
  rw [degreeTwoCoeff_eq (hasSum_heckeOperator_Tp (F := ⟨_, hF⟩) · (hasSum_maassLift hφ))]
  refine (heckeTpCoeff_eq (f := ⟨T.1, T.2.1, T.2.2⟩) (Fact.out : p.Prime).ne_zero _ _).trans ?_
  rw [e₁, e₂, maassFormCoeff_add_mul]
  exact heckeTp_maassFormCoeff_eq_add fun N _ h4 ↦ jacobiDiscrCoeff_eq_zero_of_emod_four (by omega)

/-! ### The cuspidal Maass space -/

variable (k) in
/-- The **cuspidal Maass space** of weight `k` (LMFDB `mf.siegel.lift.maass`,
`mf.siegel.lift.saito_kurokawa`): the Maass lifts (`SiegelUpperHalfSpace.maassLift`) of the Jacobi
cusp forms of weight `k` and index `1`. -/
noncomputable def cuspidalMaassSpace : Submodule ℂ (SiegelUpperHalfSpace (Fin 2) → ℂ) where
  carrier := maassLift k '' jacobiCuspFormSpace k 1
  add_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    exact ⟨φ + ψ, add_mem hφ hψ,
      congrArg Subtype.val ((maassLiftLinearMap k).map_add ⟨φ, hφ.1⟩ ⟨ψ, hψ.1⟩)⟩
  zero_mem' := ⟨0, zero_mem _, maassLift_zero⟩
  smul_mem' := by
    rintro c _ ⟨φ, hφ, rfl⟩
    exact ⟨c • φ, Submodule.smul_mem _ c hφ,
      congrArg Subtype.val ((maassLiftLinearMap k).map_smul c ⟨φ, hφ.1⟩)⟩

lemma mem_cuspidalMaassSpace_iff :
    F ∈ cuspidalMaassSpace k ↔ ∃ φ ∈ jacobiCuspFormSpace k 1, maassLift k φ = F :=
  Iff.rfl

/-- **The Maass lifts of Jacobi cusp forms are cusp forms** (LMFDB `mf.siegel.lift.maass`), by the
theorem of Maass (`SiegelUpperHalfSpace.maassLiftTheorem`). -/
lemma cuspidalMaassSpace_le_cuspForms : cuspidalMaassSpace k ≤
    cuspForms (TauCeti.detPowerRep ℂ 2 k) (SymplecticGroup.integral (Fin 2)) 1 := by
  rintro _ ⟨φ, hφ, rfl⟩
  exact maassLiftTheorem.mem_cuspForms k φ hφ

/-- **A Siegel cusp form that satisfies the Maass relations is a Maass lift** (LMFDB
`mf.siegel.lift.maass`): if the Fourier coefficients of a cusp form `F` of weight `k + 1` on
`Sp(4, ℤ)` are the Maass coefficients of a function `C` of the discriminant, then `F` is the Maass
lift of its first Fourier–Jacobi coefficient `φ₁`. The coefficients of `φ₁` by discriminant are the
`C(N)`, since every `N ≡ 0, 3 (mod 4)` is `4m - r²` and the form `[m, r, 1]` has content `1`. -/
lemma maassLift_fourierJacobiCoeff_one
    (hF : F ∈ cuspForms (TauCeti.detPowerRep ℂ 2 (k + 1)) (SymplecticGroup.integral (Fin 2)) 1)
    (h : ∀ T : ℤ × ℤ × ℤ, degreeTwoCoeff F T = maassFormCoeff k C ⟨T.1, T.2.1, T.2.2⟩) :
    maassLift (k + 1) (fourierJacobiCoeff F 1) = F := by
  have hφ : fourierJacobiCoeff F 1 ∈ jacobiCuspFormSpace (k + 1) 1 :=
    fourierJacobiCoeff_mem_jacobiCuspFormSpace hF
  have hC (g : BinaryQuadraticForm ℤ) (hg : g.discrim < 0) :
      jacobiDiscrCoeff (fourierJacobiCoeff F 1) (-g.discrim).toNat = C (-g.discrim) := by
    have hbm : ∃ b m : ℤ, 4 * m - b ^ 2 = -g.discrim := by
      rcases neg_discrim_emod_four g with h4 | h4
      · exact ⟨0, -g.discrim / 4, by omega⟩
      · exact ⟨1, (-g.discrim + 1) / 4, by omega⟩
    rcases hbm with ⟨b, m, hbm⟩
    have hd : (⟨m, b, 1⟩ : BinaryQuadraticForm ℤ).discrim = g.discrim := by
      rw [discrim_def, discrim]
      linear_combination -hbm
    have hm : 0 < m := by
      nlinarith
    have hc : (⟨m, b, 1⟩ : BinaryQuadraticForm ℤ).content = 1 :=
      Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (content_dvd_c _))
    have h₁ : degreeTwoCoeff F (m, b, 1) = C (-g.discrim) :=
      (h (m, b, 1)).trans (by simp [maassFormCoeff, hc, hd, hm, hg])
    rw [← h₁, ← jacobiCoeff_eq_jacobiDiscrCoeff _ _ hφ.1 (n := m) (r := b) (by omega)]
    exact jacobiCoeff_fourierJacobiCoeff hF.1 m b
  funext W
  refine (hasSum_maassLift hφ W).unique ((hasSum_degreeTwoCoeff hF.1 W).congr_fun fun T ↦ ?_)
  rw [h, maassFormCoeff, maassFormCoeff]
  split_ifs with hT
  · refine congrArg (· * _) (sum_congr rfl fun d hd ↦ ?_)
    have hd₀ : 0 < d := Nat.pos_of_mem_divisors hd
    have hd₁ : d ∣ BinaryQuadraticForm.content ⟨T.1, T.2.1, T.2.2⟩ := Nat.dvd_of_mem_divisors hd
    rw [neg_discrim_div_sq hd₀.ne' hd₁, hC _ ((posDef_smul_iff (Int.natCast_pos.mpr hd₀)).mp
      ((smul_divForm (m := d) (by simpa using hd₁)).symm ▸ hT)).2]
  · rfl

/-- **The Maass relations cut out the cuspidal Maass space** (LMFDB `mf.siegel.lift.maass`): a cusp
form of weight `k + 1` on `Sp(4, ℤ)` is the Maass lift of a Jacobi cusp form if and only if its
Fourier coefficients are the Maass coefficients of a function of the discriminant. -/
lemma mem_cuspidalMaassSpace_iff_degreeTwoCoeff
    (hF : F ∈ cuspForms (TauCeti.detPowerRep ℂ 2 (k + 1)) (SymplecticGroup.integral (Fin 2)) 1) :
    F ∈ cuspidalMaassSpace (k + 1) ↔ ∃ C : ℤ → ℂ, ∀ T : ℤ × ℤ × ℤ,
      degreeTwoCoeff F T = maassFormCoeff k C ⟨T.1, T.2.1, T.2.2⟩ := by
  refine ⟨?_, fun ⟨C, h⟩ ↦ ⟨_, fourierJacobiCoeff_mem_jacobiCuspFormSpace hF,
    maassLift_fourierJacobiCoeff_one hF h⟩⟩
  rintro ⟨φ, hφ, rfl⟩
  exact ⟨_, congrFun (degreeTwoCoeff_eq (hasSum_maassLift hφ))⟩

/-- **The Hecke operator `T(p)` preserves the cuspidal Maass space** (LMFDB
`mf.siegel.hecke_operator`; Eichler and Zagier, §6): `Vφ ∣ T(p)` is a cusp form that satisfies the
Maass relations (`SiegelUpperHalfSpace.degreeTwoCoeff_heckeOperator_Tp_maassLift`). -/
lemma heckeOperator_Tp_mem_cuspidalMaassSpace
    (hF : F ∈ slashInvariantsOf (TauCeti.detPowerRep ℂ 2 (k + 1)) (heckeMonoidAt (Fin 2) p) Γ₂)
    (h : F ∈ cuspidalMaassSpace (k + 1)) :
    (heckeOperator (TauCeti.detPowerRep ℂ 2 (k + 1)) (heckeCosetDiag p 0 0 1) ⟨F, hF⟩).val ∈
      cuspidalMaassSpace (k + 1) := by
  refine (mem_cuspidalMaassSpace_iff_degreeTwoCoeff (heckeOperator_mem_cuspForms
    (isHolomorphicRep_of_isRationalRep (TauCeti.isRationalRep_detPowerRep (k + 1)))
      (heckeCosetDiag p 0 0 1) (F := ⟨F, hF⟩) (cuspidalMaassSpace_le_cuspForms h))).mpr ?_
  rcases h with ⟨φ, hφ, rfl⟩
  exact ⟨_, degreeTwoCoeff_heckeOperator_Tp_maassLift hφ hF⟩

end SiegelUpperHalfSpace
