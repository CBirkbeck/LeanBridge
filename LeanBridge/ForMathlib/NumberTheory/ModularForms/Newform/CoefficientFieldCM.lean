import LeanBridge.ForMathlib.NumberTheory.ModularForms.Newform.LFunctionSign
import TauCeti.NumberTheory.ModularForms.Newforms.PeterssonAdjoint
import TauCeti.NumberTheory.ModularForms.Newforms.SelfDual

/-!
# Self-dual forms

The dual of a cusp form `f = ∑ aₙ qⁿ` of level `Γ₁(N)` is the form `f̄ = ∑ conj(aₙ) qⁿ`, Tau Ceti's
`CuspForm.conj` (LMFDB `cmf.dualform`), and `f` is self dual if its coefficients are real (LMFDB
`cmf.selfdual`), that is, if `f̄ = f`, or again if the Dirichlet coefficients `aₙ / n^((k-1)/2)` of
its L-function are real, that is, if its L-function is self dual (LMFDB `lfunction.self-dual`).
For a newform, the Dirichlet coefficients of the L-function of `f̄` are the conjugates of those of
`f`, so the L-function of the dual form is the dual of the L-function (LMFDB `lfunction.dual`).

The coefficient field `K = ℚ(f)` of a newform `f` of nebentypus `χ` is totally real if `f` is self
dual, and a CM field otherwise (Ribet, *Galois representations attached to eigenforms with
Nebentypus*, Proposition 3.2): Tau Ceti's
`HeckeRing.GL2.Newform.isTotallyReal_coefficientField_iff` and
`HeckeRing.GL2.Newform.isCMField_coefficientField_iff`.

## Main definitions

* `CuspForm.IsSelfDual` (LMFDB `cmf.selfdual`): self-dual cusp forms of level `Γ₁(N)`.

## Main results

* `CuspForm.isSelfDual_iff_conj_eq` (LMFDB `cmf.selfdual`, `cmf.dualform`): a cusp form is self
  dual exactly when it equals its dual.
* `CuspForm.coeff_conj_div_cpow` (LMFDB `cmf.dualform`): the L-function of the dual of a cusp form
  is the dual of its L-function.
* `CuspForm.isSelfDual_iff_forall_conj_div_cpow` (LMFDB `cmf.selfdual`): a cusp form is self dual
  exactly when the Dirichlet coefficients `aₙ / n^((k-1)/2)` of its L-function are real.
* `HeckeRing.GL2.Newform.analyticCoeff_conj` (LMFDB `cmf.dualform`): the L-function of the dual of a
  newform is the dual of its L-function.
* `HeckeRing.GL2.Newform.isSelfDual_iff_forall_conj_analyticCoeff` (LMFDB `cmf.selfdual`): a newform
  is self dual exactly when its L-function is self dual.
-/

open UpperHalfPlane TauCeti CongruenceSubgroup Matrix SpecialLinearGroup

open scoped ComplexConjugate

lemma Complex.conj_natCast_cpow_sub_one_div_two (n : ℕ) (k : ℤ) :
    conj ((n : ℂ) ^ (((k : ℂ) - 1) / 2)) = (n : ℂ) ^ (((k : ℂ) - 1) / 2) := by
  have hs : conj (((k : ℂ) - 1) / 2) = ((k : ℂ) - 1) / 2 := by
    simp [Complex.conj_ofNat]
  rw [← hs, ← Complex.conj_cpow _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm),
    map_natCast, hs]

namespace CuspForm

variable {N : ℕ} {k : ℤ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)

/-- A cusp form `f = ∑ aₙ qⁿ` of level `Γ₁(N)` is **self dual** (LMFDB `cmf.selfdual`) if the
coefficients `aₙ` of its `q`-expansion are real. Equivalently, `f` equals its dual
`f̄ = ∑ conj(aₙ) qⁿ` (`CuspForm.isSelfDual_iff_conj_eq`), and its L-function
`∑ aₙ n^(-(k-1)/2) n^(-s)` is self dual (`CuspForm.isSelfDual_iff_forall_conj_div_cpow`). -/
def IsSelfDual : Prop :=
  ∀ n : ℕ, conj ((qExpansion 1 f).coeff n) = (qExpansion 1 f).coeff n

/-- **A cusp form is self dual exactly when it equals its dual** (LMFDB `cmf.selfdual`,
`cmf.dualform`), the form `f̄ = ∑ conj(aₙ) qⁿ`. -/
lemma isSelfDual_iff_conj_eq : f.IsSelfDual ↔ f.conj (Gamma1_map_le_conjAct_inv_J N) = f := by
  rw [← (CuspForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1_map N)).eq_iff,
    CuspForm.qExpansion_conj one_pos (one_mem_strictPeriods_Gamma1_map N), PowerSeries.ext_iff]
  simp [IsSelfDual]

/-- **The L-function of the dual form is the dual of the L-function** (LMFDB `cmf.dualform`,
`lfunction.dual`): the Dirichlet coefficients `aₙ / n^((k-1)/2)` of the L-function of the dual
`f̄` of a cusp form `f` are the complex conjugates of those of `f`. -/
lemma coeff_conj_div_cpow (n : ℕ) :
    letI s : ℂ := ((k : ℂ) - 1) / 2
    (qExpansion 1 (f.conj (Gamma1_map_le_conjAct_inv_J N))).coeff n / (n : ℂ) ^ s =
      conj ((qExpansion 1 f).coeff n / (n : ℂ) ^ s) := by
  rw [CuspForm.qExpansion_conj one_pos (one_mem_strictPeriods_Gamma1_map N), PowerSeries.coeff_map,
    map_div₀, Complex.conj_natCast_cpow_sub_one_div_two]

lemma conj_div_cpow_eq_iff (n : ℕ) :
    letI a : ℂ := (qExpansion 1 f).coeff n
    conj (a / (n : ℂ) ^ (((k : ℂ) - 1) / 2)) = a / (n : ℂ) ^ (((k : ℂ) - 1) / 2) ↔ conj a = a := by
  rw [map_div₀, Complex.conj_natCast_cpow_sub_one_div_two]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [CuspFormClass.qExpansion_coeff_zero f one_pos (one_mem_strictPeriods_Gamma1_map N)]
  · exact div_left_inj₀ fun h ↦ hn <| Nat.cast_eq_zero.mp ((Complex.cpow_eq_zero_iff _ _).mp h).1

/-- **A cusp form is self dual exactly when its L-function is self dual** (LMFDB `cmf.selfdual`,
`lfunction.self-dual`): the Dirichlet coefficients `aₙ / n^((k-1)/2)` of its L-function, in the
analytic normalisation, are real. -/
lemma isSelfDual_iff_forall_conj_div_cpow : f.IsSelfDual ↔ ∀ n : ℕ,
    letI a : ℂ := (qExpansion 1 f).coeff n
    conj (a / (n : ℂ) ^ (((k : ℂ) - 1) / 2)) = a / (n : ℂ) ^ (((k : ℂ) - 1) / 2) :=
  forall_congr' fun n ↦ (f.conj_div_cpow_eq_iff n).symm

end CuspForm

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k)

lemma isSelfDual_iff_isSelfDual_toCuspForm : f.IsSelfDual ↔ f.toCuspForm.IsSelfDual :=
  f.isSelfDual_iff_forall_conj_coeff_eq

/-- **The L-function of the dual of a newform is the dual of its L-function** (LMFDB
`cmf.dualform`, `lfunction.dual`): the Dirichlet coefficients of `L(f̄, s)` are the complex
conjugates of those of `L(f, s)`. -/
lemma analyticCoeff_conj (n : ℕ) : f.conj.analyticCoeff n = conj (f.analyticCoeff n) :=
  f.toCuspForm.coeff_conj_div_cpow n

/-- **A newform is self dual exactly when its L-function is self dual** (LMFDB `cmf.selfdual`,
`lfunction.self-dual`): the Dirichlet coefficients `aₙ` of `L(f, s)` are real. -/
lemma isSelfDual_iff_forall_conj_analyticCoeff :
    f.IsSelfDual ↔ ∀ n : ℕ, conj (f.analyticCoeff n) = f.analyticCoeff n :=
  f.isSelfDual_iff_isSelfDual_toCuspForm.trans f.toCuspForm.isSelfDual_iff_forall_conj_div_cpow

end HeckeRing.GL2.Newform
