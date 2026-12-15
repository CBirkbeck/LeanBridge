import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalized

/-!
# The plus and minus subspaces of a space of cusp forms

The Fricke involution `w_N` of the space `S_k(Γ₀(N))` is the Atkin–Lehner involution `w_Q` at
`Q = N`, here Tau Ceti's normalised operator
`TauCeti.Nat.IsExactDivisor.normalizedAtkinLehnerOperatorCusp`, with
`(w_N f)(z) = (√N z) ^ (-k) f(-1 / (N z))`. The plus and minus subspaces of `S_k(Γ₀(N))` are its
eigenspaces with eigenvalues `1` and `-1`. As `w_N` is an involution, the space is their direct sum,
in every weight.

## Main definitions

* `LeanBridge.frickeInvolution` (LMFDB `cmf.fricke`): the Fricke involution `w_N` of `S_k(Γ₀(N))`.
* `LeanBridge.plusSubspace` (LMFDB `cmf.plus_space`): the plus subspace of `S_k(Γ₀(N))`.
* `LeanBridge.minusSubspace` (LMFDB `cmf.minus_space`): the minus subspace of `S_k(Γ₀(N))`.

## Main results

* `LeanBridge.frickeInvolution_apply`: the formula for `w_N f`.
* `LeanBridge.isCompl_plusSubspace_minusSubspace`: `S_k(Γ₀(N))` is the direct sum of its plus and
  minus subspaces.
-/

open CongruenceSubgroup Matrix SpecialLinearGroup Module TauCeti

open scoped ModularForm UpperHalfPlane

namespace LeanBridge

variable (N : ℕ) [NeZero N] (k : ℤ)

/-- The **Fricke involution** `w_N` of `S_k(Γ₀(N))` (LMFDB `cmf.fricke`): the normalised
Atkin–Lehner operator `w_Q` at `Q = N`, with `(w_N f)(z) = (√N z) ^ (-k) f(-1 / (N z))`
(`frickeInvolution_apply`). -/
noncomputable def frickeInvolution : End ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  (Nat.isExactDivisor_self <| NeZero.ne N).normalizedAtkinLehnerOperatorCusp k

/-- **The Fricke involution is `(w_N f)(z) = (√N z) ^ (-k) f(-1 / (N z))`** (LMFDB `cmf.fricke`),
where `-1 / (N z)` is the image of `z` under the matrix `(0, -1; N, 0)`. -/
lemma frickeInvolution_apply (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) (z : ℍ) :
    frickeInvolution N k f z = (√N * z) ^ (-k) * f (frickeGL ℝ N • z) := by
  have hN₀ : (√N : ℂ) ≠ 0 := by
    simpa using NeZero.ne N
  have hN : (N : ℂ) = √N ^ 2 := mod_cast (Real.sq_sqrt N.cast_nonneg).symm
  rw [frickeInvolution,
    (Nat.isExactDivisor_self <| NeZero.ne N).coe_normalizedAtkinLehnerOperatorCusp_self,
    Pi.smul_apply, ModularForm.slash_apply, atkinLehnerNormalizer_def]
  simp [UpperHalfPlane.denom, NeZero.pos N, hN, mul_zpow, zpow_sub₀ hN₀,
    zpow_sub₀ (pow_ne_zero 2 hN₀)]
  field_simp

/-- The **plus subspace** of `S_k(Γ₀(N))` (LMFDB `cmf.plus_space`): the eigenspace of the Fricke
involution `w_N` with eigenvalue `1`. -/
noncomputable def plusSubspace : Submodule ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  (frickeInvolution N k).eigenspace 1

/-- The **minus subspace** of `S_k(Γ₀(N))` (LMFDB `cmf.minus_space`): the eigenspace of the Fricke
involution `w_N` with eigenvalue `-1`. -/
noncomputable def minusSubspace : Submodule ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  (frickeInvolution N k).eigenspace (-1)

/-- **`S_k(Γ₀(N))` is the direct sum of its plus and minus subspaces** (LMFDB `cmf.plus_space`,
`cmf.minus_space`), in every weight `k`. -/
lemma isCompl_plusSubspace_minusSubspace : IsCompl (plusSubspace N k) (minusSubspace N k) :=
  (Nat.isExactDivisor_self <| NeZero.ne N).isCompl_eigenspace_normalizedAtkinLehnerOperatorCusp k

end LeanBridge
