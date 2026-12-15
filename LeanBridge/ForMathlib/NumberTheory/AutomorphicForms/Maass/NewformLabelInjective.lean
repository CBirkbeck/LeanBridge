import LeanBridge.ForMathlib.Data.String.Digits
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.NewformDichotomy
import Std.Data.String.ToInt

/-!
# The label of a Maass cusp newform determines the form

The label of a Maass newform (LMFDB `mf.maass.label`) is `N.k.a.m.d`, shortened to `N.m` when
`k = 0`, `a = 1` and `d = 1`. Its entries contain no dots, and the number of dots tells the two
shapes apart. So the label determines the level `N`, the weight `k`, the Conrey index `a`, the
spectral index `m` and the index `d`.

For the cusp newforms `F` of weight `0` on `Γ₀(N)` with trivial character, `m` determines the
eigenvalue, and `d` then determines the normalised newform `F / a(1)`. Hence two such newforms,
possibly of different levels, have the same label exactly when they have the same level and the same
normalised newform.

For squarefree `N` it is conjectured that an eigenvalue belongs to only one normalised newform. The
conjecture is stated here, and not proved. It holds exactly when the index `d` is always `1` for
squarefree levels, so that the labels are of the form `N.m`. For `N = 1` it is a conjecture of
Cartier. For a level `N` divisible by the square of an odd prime, the analogous statement is false
(Humphries, Theorem 1.1). For a nontrivial quadratic character it is false too: a newform and its
complex conjugate have the same level, character and eigenvalue, and in general they are different.

## Main definitions

* `UpperHalfPlane.MaassSimpleSpectrumConjecture` (LMFDB `mf.maass.label`): the conjecture that there
  is only one normalised cusp newform for each eigenvalue, for squarefree level.

## Main results

* `UpperHalfPlane.maassLabel_inj` (LMFDB `mf.maass.label`): the label determines its entries.
* `UpperHalfPlane.IsMaassCuspNewform.maassNewformLabel_eq_iff` (LMFDB `mf.maass.label`): two Maass
  cusp newforms have the same label exactly when they have the same level and the same normalised
  newform.
* `UpperHalfPlane.maassSimpleSpectrumConjecture_iff` (LMFDB `mf.maass.label`): the conjecture holds
  exactly when `d = 1` for every cusp newform of squarefree level.

## References

* P. Humphries, *Spectral multiplicity for Maaß newforms of non-squarefree level*, arXiv:1502.06885.
-/

namespace DirichletCharacter

lemma dot_notMem_toList_letterCode (n : ℕ) : '.' ∉ (letterCode n).toList := fun h ↦ by
  rw [toList_letterCode] at h
  split_ifs at h
  · simp at h
  · rcases List.mem_map.mp h with ⟨d, hd, hd'⟩
    have hd₂₆ : d < 26 := Nat.digits_lt_base (by norm_num) <| List.mem_reverse.mp hd
    have key : ∀ d : Fin 26, Char.ofNat (97 + d) ≠ '.' := by
      decide
    exact key ⟨d, hd₂₆⟩ hd'

end DirichletCharacter

namespace UpperHalfPlane

variable {N N' a a' d d' : ℕ} {k k' : ℤ} {m m' : String} {χ : DirichletCharacter ℂ N} {F G : ℍ → ℂ}
  {R R' e e' : ℂ}

lemma splitOn_toList_maassLabel (hm : '.' ∉ m.toList) : (maassLabel N k a m d).toList.splitOn '.' =
    (if k = 0 ∧ a = 1 ∧ d = 1 then [toString N, m] else
      [toString N, toString k, toString a, m, toString d]).map String.toList := by
  have hn (n : ℕ) : '.' ∉ (toString n).toList := fun h ↦ by
    simpa using Nat.isDigit_of_mem_toList_toString h
  have hk : '.' ∉ (toString k).toList := fun h ↦ by
    simpa using Int.eq_or_isDigit_of_mem_toList_toString h
  have h : maassLabel N k a m d = ".".intercalate (if k = 0 ∧ a = 1 ∧ d = 1 then [toString N, m]
      else [toString N, toString k, toString a, m, toString d]) := by
    rw [maassLabel]
    split_ifs <;> rfl
  rw [h, String.toList_intercalate]
  split_ifs <;> exact List.splitOn_intercalate '.' (by grind) (by simp)

/-- **The label of a Maass newform determines its entries** (LMFDB `mf.maass.label`): the level `N`,
the weight `k`, the Conrey index `a`, the spectral index `m`, written without a dot, and the index
`d`. -/
lemma maassLabel_inj (hm : '.' ∉ m.toList) (hm' : '.' ∉ m'.toList) : maassLabel N k a m d =
    maassLabel N' k' a' m' d' ↔ N = N' ∧ k = k' ∧ a = a' ∧ m = m' ∧ d = d' := by
  refine ⟨fun h ↦ ?_, by grind⟩
  apply_fun (·.toList.splitOn '.') at h
  grind [splitOn_toList_maassLabel, String.toList_inj, Nat.repr_inj, Int.toString_eq_repr,
    Int.repr_inj]

lemma dot_notMem_toList_maassSpectralIndexLabel (S : Set ℝ) (x : ℝ) :
    '.' ∉ (maassSpectralIndexLabel S x).toList := by
  rw [maassSpectralIndexLabel]
  split_ifs
  · exact DirichletCharacter.dot_notMem_toList_letterCode _
  · exact fun h ↦ by simpa using Nat.isDigit_of_mem_toList_toString h

lemma maassNormalisedNewform_neg : maassNormalisedNewform (-R) F = maassNormalisedNewform R F := by
  rw [maassNormalisedNewform, maassNormalisedNewform, maassCoefficients_neg]

lemma isMaassCuspNewform_neg_iff : IsMaassCuspNewform N (-R) F ↔ IsMaassCuspNewform N R F := by
  simp [IsMaassCuspNewform, maassEigenvalue]

lemma eigenvalue_eq_of_mem_maassSpace (h : F ∈ maassSpace N χ e) (h' : F ∈ maassSpace N χ e')
    (hF : F ≠ 0) : e = e' := by
  rcases Function.ne_iff.mp hF with ⟨τ, hτ⟩
  have hτ' : (F ∘ ofComplex) τ ≠ 0 := by
    simpa using hτ
  exact mul_right_cancel₀ hτ' <| add_left_cancel <| (h.2.2.2 τ τ.2).trans (h'.2.2.2 τ τ.2).symm

variable [NeZero N] [NeZero N']

lemma maassNewformLabel_inj : maassNewformLabel N R F = maassNewformLabel N' R' G ↔ N = N' ∧
    maassNewformSpectralIndexLabel N 1 (maassEigenvalue R).re =
      maassNewformSpectralIndexLabel N' 1 (maassEigenvalue R').re ∧ maassNewformCoeffIndex N R F =
        maassNewformCoeffIndex N' R' G :=
  (maassLabel_inj (dot_notMem_toList_maassSpectralIndexLabel _ _)
    (dot_notMem_toList_maassSpectralIndexLabel _ _)).trans <| by
      simp [maassNewformSpectralIndexLabel]

/-- **The label determines a Maass cusp newform** (LMFDB `mf.maass.label`): two cusp newforms `F`
and `G` of weight `0` on `Γ₀(N)` and `Γ₀(N')` with trivial character have the same label exactly
when `N = N'` and their normalised newforms `F / a(1)` (`maassNormalisedNewform`) are the same. -/
lemma IsMaassCuspNewform.maassNewformLabel_eq_iff (hF : IsMaassCuspNewform N R F)
    (hG : IsMaassCuspNewform N' R' G) : maassNewformLabel N R F = maassNewformLabel N' R' G ↔
      N = N' ∧ maassNormalisedNewform R F = maassNormalisedNewform R' G := by
  have key {H : ℍ → ℂ} (hH : IsMaassCuspNewform N R H) : maassNewformLabel N R F =
      maassNewformLabel N R H ↔ maassNormalisedNewform R F = maassNormalisedNewform R H := by
    refine ⟨fun h ↦ hF.maassNormalisedNewform_eq hH (maassNewformLabel_inj.mp h).2.2,
      fun h ↦ maassNewformLabel_inj.mpr ⟨rfl, rfl, ?_⟩⟩
    rw [maassNewformCoeffIndex, maassNewformCoeffIndex, h]
  have key' (hG : IsMaassCuspNewform N R' G) (hR : maassEigenvalue R = maassEigenvalue R') :
      maassNewformLabel N R F = maassNewformLabel N R' G ↔ maassNormalisedNewform R F =
        maassNormalisedNewform R' G := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp <| add_left_cancel hR with rfl | rfl
    · exact key hG
    · simpa [maassNewformLabel_neg, maassNormalisedNewform_neg] using
        key <| isMaassCuspNewform_neg_iff.mpr hG
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases maassNewformLabel_inj.mp h with ⟨rfl, hm, -⟩
    refine ⟨rfl, (key' hG ?_).mp h⟩
    rw [← hF.ofReal_re_maassEigenvalue, ← hG.ofReal_re_maassEigenvalue,
      maassNewformSpectralIndexLabel_injOn hF.re_mem_maassNewformSpectrum
        hG.re_mem_maassNewformSpectrum hm]
  · rintro ⟨rfl, h⟩
    have hG' : IsMaassCuspNewform N R' (maassNormalisedNewform R F) := by
      rw [h]
      exact hG.isMaassCuspNewform_normalisedNewform
    exact (key' hG <| eigenvalue_eq_of_mem_maassSpace hF.isMaassCuspNewform_normalisedNewform.1.1.1
      hG'.1.1.1 hG'.1.2.1).mpr h

/-- **The simplicity of the new spectrum of squarefree level** (LMFDB `mf.maass.label`: "For
squarefree level, it is conjectured that there is only one Maass form per eigenvalue `λ`"), as a
statement: for squarefree `N`, two cusp newforms of weight `0` on `Γ₀(N)` with trivial character and
the same spectral parameter have the same normalised newform `F / a(1)`
(`maassNormalisedNewform`). -/
def MaassSimpleSpectrumConjecture : Prop :=
  ∀ (N : ℕ) (R : ℂ) (F G : ℍ → ℂ), Squarefree N → IsMaassCuspNewform N R F →
    IsMaassCuspNewform N R G → maassNormalisedNewform R F = maassNormalisedNewform R G

/-- **The new spectrum of squarefree level is simple exactly when the index `d` is always `1`**
(LMFDB `mf.maass.label`: "hence `d` is (currently) always `1`"): the conjecture
`MaassSimpleSpectrumConjecture` holds if and only if every cusp newform of weight `0` on `Γ₀(N)`
with trivial character and squarefree `N` has the index `d = 1`. -/
lemma maassSimpleSpectrumConjecture_iff : MaassSimpleSpectrumConjecture ↔
    ∀ (N : ℕ) [NeZero N] (R : ℂ) (F : ℍ → ℂ), Squarefree N → IsMaassCuspNewform N R F →
      maassNewformCoeffIndex N R F = 1 := by
  refine ⟨fun h N _ R F hN hF ↦ ?_, fun h N R F G hN hF hG ↦ ?_⟩
  · classical
    rw [maassNewformCoeffIndex, maassCoeffIndex, Nat.add_eq_right, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro b hb hbF
    rcases (finite_maassNewformCoeffSet N R).mem_toFinset.mp hb with ⟨hb₁, G, hG, hGb⟩
    have hb' : maassCoefficients R (maassNormalisedNewform R G ∘ ofComplex) = b := by
      rw [hGb.elim (·.maassCoefficients_normalisedNewform) (·.maassCoefficients_normalisedNewform)]
      simp [hb₁]
    rw [← hb', h N R F G hN hF hG] at hbF
    exact hbF.false
  · have : NeZero N := ⟨hN.ne_zero⟩
    exact hF.maassNormalisedNewform_eq hG <| (h N R F hN hF).trans (h N R G hN hG).symm

end UpperHalfPlane
