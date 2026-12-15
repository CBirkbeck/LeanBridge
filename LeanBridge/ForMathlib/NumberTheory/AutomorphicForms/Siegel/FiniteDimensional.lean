import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Jacobi.CoefficientGrowth
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.FourierExistence
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.KoecherPrinciple
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.PeterssonConvergence
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.QuotientSlashRepresentation
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.ReductionTheory
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SlashHolomorphy
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Siegel modular forms of degree at least 2 form finite-dimensional spaces

For `g ≥ 2`, an arithmetic subgroup `Γ` of `Sp(2g, ℚ)` and a holomorphic finite-dimensional
representation `ρ` of `GL(g, ℂ)`, the Siegel modular forms of weight `ρ` on `Γ` form a
finite-dimensional complex vector space `M_ρ(Γ)`. Every rational representation `ρ` is holomorphic
(`SiegelUpperHalfSpace.isHolomorphicRep_of_isRationalRep`). The same holds for the space `M_ρ(Γ, ψ)`
of the forms with a character `ψ` of `Γ` whose kernel has finite index, as a form on `Γ` with
character `ψ` is one on `ker ψ` with trivial character.

The proof for the trivial character has four steps.

* **Boundedness.** By the Koecher principle the Fourier expansion `f(τ) = ∑ a(n) e^{2πi tr(nτ)}` has
  only positive semidefinite `n`, and for these `|e^{2πi tr(nτ)}| ≤ e^{-2πc tr n}` if
  `Im τ ≥ c · 1`. So `f` is bounded on `{Im τ ≥ c · 1}` for every `c > 0`.
* **Contraction.** Choose `N ≥ 1` such that `N (A + Aᵀ)` is in the translation lattice of `Γ` for
  every integral matrix `A`. If `B` bounds `|f|` at the points `N (A + Aᵀ) + i c`, for `A` with
  entries in `[0, 1]`, then `|a(n)| ≤ B e^{2πc tr n}` by the Cauchy bound for Fourier series on a
  torus (`UnitAddTorus.norm_le_of_norm_tsum_mFourier_le`). If moreover `a(n) = 0` for all `n` in a
  finite set `s`, then `|f(τ)| ≤ B ε(s)` for `Im τ ≥ 2c · 1`, where `ε(s)` does not depend on `f`
  and tends to `0` as `s` grows.
* **A Sturm bound.** Let `H` be a normal subgroup of finite index of `Sp(2g, ℤ)`, and let `B` bound
  all the slashes `f ∣_ρ γ`, `γ ∈ Sp(2g, ℤ)`, on `{Im τ ≥ 2c · 1}`. If `c` is small, Siegel's
  reduction theorem (`SiegelUpperHalfSpace.exists_pos_forall_exists_smul_posSemidef`) moves the
  points `N (A + Aᵀ) + i c` into this region, with bounded automorphy factors. So if the Fourier
  coefficients of all the `f ∣_ρ γ` vanish on a large finite set `s`, then `B` can be replaced by
  `B / 2`, and hence `f = 0`. Since `f ∣_ρ γ` depends only on the class of `γ` modulo `H`, finitely
  many Fourier coefficients determine `f`.
* **Arithmetic groups.** Every arithmetic `Γ` contains such an `H`, and `M_ρ(Γ) ⊆ M_ρ(H)`.

## Main definitions

* `SiegelUpperHalfSpace.fourierCoeffMap`: the Fourier coefficients of the Siegel modular forms of
  weight `ρ` on an arithmetic group, as a linear map.

## Main results

* `SymplecticGroup.IsArithmetic.finiteIndex_normalCore_comap`: an arithmetic group contains a normal
  subgroup of finite index of `Sp(2g, ℤ)`, the normal core of its preimage.
* `SymplecticGroup.isArithmetic_map_of_finiteIndex`, `SymplecticGroup.IsArithmetic.map_subtype`: the
  subgroups of finite index of `Sp(2g, ℤ)`, and of an arithmetic group, are arithmetic.
* `SiegelUpperHalfSpace.norm_fourierExp_le_rexp`: `|e^{2πi tr(nτ)}| ≤ e^{-2πc tr n}` for a positive
  semidefinite `n` and `Im τ ≥ c · 1`.
* `SiegelUpperHalfSpace.exists_forall_norm_dual_le`, `SiegelUpperHalfSpace.exists_forall_norm_le`,
  `SiegelUpperHalfSpace.exists_forall_norm_le_of_finiteIndex_ker` (LMFDB `mf.growth_condition`): a
  Siegel modular form of degree at least `2` is bounded on `{Im τ ≥ c · 1}` for every `c > 0`.
* `SiegelUpperHalfSpace.slash_mem_modularForms_of_normal`: the slash operators of `Sp(2g, ℤ)`
  preserve `M_ρ(H)` for a normal subgroup `H` of `Sp(2g, ℤ)`.
* `SiegelUpperHalfSpace.finiteDimensional_modularForms` (LMFDB `mf.siegel`): `M_ρ(Γ)` is
  finite-dimensional.
* `SiegelUpperHalfSpace.finiteDimensional_modularForms_of_finiteIndex_ker`: so is `M_ρ(Γ, ψ)`, if
  the kernel of `ψ` has finite index.

## References

* H. Klingen, *Introductory lectures on Siegel modular forms*, Cambridge Studies in Advanced
  Mathematics 20, Cambridge University Press, 1990.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften 254,
  Springer, 1983.
-/

open Complex Filter Matrix Module Real Subgroup SymplecticGroup TauCeti Topology UnitAddTorus

variable {l : Type*} [DecidableEq l]

namespace SymplecticGroup

variable [Fintype l] {Γ : Subgroup (symplecticGroup l ℚ)}

/-- **An arithmetic subgroup of `Sp(2g, ℚ)` contains a normal subgroup of finite index of
`Sp(2g, ℤ)`**: the normal core of its preimage in `Sp(2g, ℤ)` has finite index. -/
lemma IsArithmetic.finiteIndex_normalCore_comap (hΓ : IsArithmetic Γ) :
    (Γ.comap (map (Int.castRingHom ℚ))).normalCore.FiniteIndex := by
  have : (Γ.comap (map (Int.castRingHom ℚ))).FiniteIndex :=
    isFiniteRelIndex_top_iff.mp <| isFiniteRelIndex_comap_iff.mpr hΓ.1
  infer_instance

/-- **The image in `Sp(2g, ℚ)` of a subgroup of finite index of `Sp(2g, ℤ)` is arithmetic.** -/
lemma isArithmetic_map_of_finiteIndex (H : Subgroup (symplecticGroup l ℤ)) [H.FiniteIndex] :
    IsArithmetic (H.map (map (Int.castRingHom ℚ))) :=
  (Commensurable.top_right_iff.mpr ‹_›).map _

/-- **A subgroup of finite index of an arithmetic group is arithmetic.** -/
lemma IsArithmetic.map_subtype (hΓ : IsArithmetic Γ) (Δ : Subgroup Γ) [Δ.FiniteIndex] :
    IsArithmetic (Δ.map Γ.subtype) := by
  refine .trans ?_ hΓ
  simpa [← MonoidHom.range_eq_map] using
    (Commensurable.top_right_iff.mpr ‹Δ.FiniteIndex›).map Γ.subtype

end SymplecticGroup

namespace SiegelUpperHalfSpace

variable {t : ℝ} (N : ℕ) (ht : 0 < t) (x : l × l → ℝ)

/-! ### The points `N (A + Aᵀ) + i t` and the exponentials of the Fourier expansion -/

/-- The point `N (A + Aᵀ) + i t` of `ℋ_g`, for `t > 0` and a real matrix `A` given by its entries
`x`. -/
private noncomputable def heightPoint : SiegelUpperHalfSpace l where
  val := of (fun i j ↦ ((N * (x (i, j) + x (j, i)) : ℝ) : ℂ)) + (t * I) • 1
  transpose_val := by
    ext i j
    simp [Matrix.one_apply, eq_comm, add_comm]
  posDef_im := by
    convert (PosDef.one (n := l) (R := ℝ)).smul ht
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h]

private lemma map_im_heightPoint : (heightPoint N ht x).val.map im = t • 1 := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [heightPoint]
  · simp [heightPoint, h]

private lemma continuous_heightPoint : Continuous (heightPoint (l := l) N ht) := by
  refine continuous_induced_rng.mpr <| continuous_pi fun s ↦ ?_
  induction s with
  | _ i j =>
    have e : (fun x : l × l → ℝ ↦ (toCoords ∘ heightPoint N ht) x s(i, j)) =
        fun x ↦ ((N * (x (i, j) + x (j, i)) : ℝ) : ℂ) + (t * I) * (1 : Matrix l l ℂ) i j :=
      funext fun x ↦ congrFun (congrFun (ofSymCoords_toCoords (heightPoint N ht x)) i) j
    rw [e]
    fun_prop

variable {N} [Fintype l] {Γ : Subgroup (symplecticGroup l ℚ)} {ψ : Γ →* ℂˣ} {n : dualLattice Γ}
    {τ : SiegelUpperHalfSpace l} {r B c : ℝ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL l ℂ) V} {f : SiegelUpperHalfSpace l → V} {a : dualLattice Γ → V}
    (φ : Dual ℂ V)

private lemma norm_fourierExp_eq :
    ‖fourierExp n τ‖ = rexp (-(2 * π * (n.val.map ((↑) : ℚ → ℝ) * τ.val.map im).trace)) := by
  rw [fourierExp, Complex.norm_exp]
  congr 1
  simp [trace, Matrix.mul_apply]

private lemma trace_map_ratCast_mul_smul_one :
    (n.val.map ((↑) : ℚ → ℝ) * c • 1).trace = c * n.val.trace := by
  rw [Matrix.mul_smul, Matrix.mul_one, trace_smul]
  simp [trace]

private lemma norm_fourierExp_heightPoint :
    ‖fourierExp n (heightPoint N ht x)‖ = rexp (-(2 * π * (t * n.val.trace))) := by
  rw [norm_fourierExp_eq, map_im_heightPoint, trace_map_ratCast_mul_smul_one]

/-- A Siegel modular form on `Γ` is a Siegel modular form on every subgroup `Δ` of `Γ`. -/
lemma modularForms_anti {Δ : Subgroup (symplecticGroup l ℚ)} (h : Δ ≤ Γ) :
    modularForms ρ Γ 1 ≤ modularForms ρ Δ 1 :=
  fun _ hf ↦ ⟨hf.1, fun γ τ ↦ by simpa using hf.2 ⟨γ, h γ.2⟩ τ⟩

/-- A Siegel modular form on `Γ` with character `ψ` has trivial character on the kernel of `ψ`. -/
lemma modularForms_le_modularForms_ker :
    modularForms ρ Γ ψ ≤ modularForms ρ (ψ.ker.map Γ.subtype) 1 := by
  refine fun _ hf ↦ ⟨hf.1, ?_⟩
  rintro ⟨_, γ, hγ, rfl⟩ τ
  simpa [ψ.mem_ker.mp hγ] using hf.2 γ τ

private lemma posSemidef_map_ratCast (hn : n.val.PosSemidef) :
    (n.val.map ((↑) : ℚ → ℝ)).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hn.isHermitian.map _ fun _ ↦ by simp, fun x ↦ ?_⟩
  rw [star_trivial]
  refine (DenseRange.piMap fun _ ↦ Rat.denseRange_cast).induction_on
    (p := fun x : l → ℝ ↦ 0 ≤ x ⬝ᵥ (n.val.map ((↑) : ℚ → ℝ) *ᵥ x)) x
    (isClosed_le continuous_const (by fun_prop)) fun q ↦ ?_
  have h : 0 ≤ q ⬝ᵥ (n.val *ᵥ q) := by
    simpa using hn.dotProduct_mulVec_nonneg q
  simpa [dotProduct, mulVec] using (Rat.cast_nonneg (K := ℝ)).mpr h

/-- **The exponentials of the Fourier expansion on `{Im τ ≥ c · 1}`**: for a positive semidefinite
`n` and `Im τ ≥ c · 1`, `|e^{2πi tr(nτ)}| ≤ e^{-2πc tr n}`, as the trace of the product of the
positive semidefinite matrices `n` and `Im τ - c · 1` is nonnegative. -/
lemma norm_fourierExp_le_rexp (hn : n.val.PosSemidef) (h : (τ.val.map im - c • 1).PosSemidef) :
    ‖fourierExp n τ‖ ≤ rexp (-(2 * π * (c * n.val.trace))) := by
  have h₁ : 0 ≤ (n.val.map ((↑) : ℚ → ℝ) * (τ.val.map im - c • 1)).trace := by
    simpa using (posSemidef_map_ratCast hn).trace_transpose_mul_mul_mul_nonneg h 1
  rw [Matrix.mul_sub, trace_sub, trace_map_ratCast_mul_smul_one, sub_nonneg] at h₁
  rw [norm_fourierExp_eq, Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left h₁ two_pi_pos.le

/-! ### The contraction -/

/-- The integral coordinates `2N n_ij` of the matrices `n ∈ L_Γ^∨`, when `N (E_ij + E_ji) ∈ L_Γ`. -/
private lemma exists_injective_intCast_eq (hN : N ≠ 0)
    (hN' : ∀ i j : l, (N : ℚ) • (single i j 1 + single j i 1) ∈ translationLattice Γ) :
    ∃ k : dualLattice Γ → l × l → ℤ, k.Injective ∧ ∀ n p, (k n p : ℚ) = 2 * N * n.val p.1 p.2 := by
  choose k hk using exists_intCast_eq hN'
  refine ⟨k, fun n m h ↦ Subtype.ext <| ext fun i j ↦ ?_, hk⟩
  have h' : (k n (i, j) : ℚ) = 2 * N * n.val i j := hk n (i, j)
  rw [h, hk m (i, j)] at h'
  exact (mul_right_injective₀ (by positivity : (2 * N : ℚ) ≠ 0) h').symm

private lemma summable_rexp_neg_mul_sum_abs (hN : N ≠ 0)
    (hN' : ∀ i j : l, (N : ℚ) • (single i j 1 + single j i 1) ∈ translationLattice Γ) (hr : 0 < r) :
    Summable fun n : dualLattice Γ ↦ rexp (-(r * ∑ p : l × l, |(n.val p.1 p.2 : ℝ)|)) := by
  rcases exists_injective_intCast_eq hN hN' with ⟨k, hinj, hk⟩
  have hN₀ : (0 : ℝ) < N := mod_cast pos_of_ne_zero hN
  refine ((summable_norm_prod_of_summable_norm fun _ : l × l ↦ (summable_rexp_neg_mul_abs_int
    (by positivity : 0 < r / (2 * N))).norm).comp_injective hinj).congr fun n ↦ ?_
  rw [Function.comp_apply, ← Real.exp_sum, Real.norm_eq_abs, Real.abs_exp, Finset.sum_neg_distrib,
    Finset.mul_sum]
  refine congrArg (rexp <| -·) (Finset.sum_congr rfl fun p _ ↦ ?_)
  have h : (k n p : ℝ) = 2 * N * n.val p.1 p.2 := mod_cast hk n p
  rw [h, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
  field_simp

private lemma fourierExp_heightPoint {k : l × l → ℤ} (hk : ∀ p, (k p : ℚ) = 2 * N * n.val p.1 p.2) :
    fourierExp n (heightPoint N ht x) =
      mFourier k (fun p ↦ (x p : UnitAddCircle)) * cexp (-(2 * π * (t * (n.val.trace : ℝ)))) := by
  have hs (i j : l) : n.val j i = n.val i j :=
    congrFun (congrFun n.2.1 i) j
  have h₁ :
      ∑ i, ∑ j, (n.val i j : ℂ) * (N * x (j, i)) = ∑ i, ∑ j, (n.val i j : ℂ) * (N * x (i, j)) := by
    rw [Finset.sum_comm]
    simp [hs]
  have hk' (p : l × l) :
      (k p : ℂ) * x p = n.val p.1 p.2 * (N * x p) + n.val p.1 p.2 * (N * x p) := by
    have h : (k p : ℂ) = 2 * N * n.val p.1 p.2 := mod_cast hk p
    rw [h]
    ring1
  have h₂ : (n.val.map ((↑) : ℚ → ℂ) * (heightPoint N ht x).val).trace = ∑ p, (k p : ℂ) * x p +
      t * I * (n.val.trace : ℝ) := by
    rw [heightPoint, Matrix.mul_add, trace_add, Matrix.mul_smul, Matrix.mul_one, trace_smul]
    simp [trace, Matrix.mul_apply, Fintype.sum_prod_type, hk', mul_add, Finset.sum_add_distrib, h₁]
  simp only [fourierExp, mFourier, ContinuousMap.coe_mk, AddCircle.fourier_coe_apply,
    ← Complex.exp_sum, ← Complex.exp_add, h₂]
  congr 1
  rw [mul_add, Finset.mul_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun p _ ↦ ?_) ?_
  · simp
    ring1
  · linear_combination 2 * π * t * (n.val.trace : ℝ) * I_mul_I

/-- The Cauchy bound for the Fourier coefficients: if `|φ(f(τ))| ≤ B` at the points
`τ = N (A + Aᵀ) + i t`, `A` in the unit cube, then `|φ(a(n))| ≤ B e^{2πt tr n}`. -/
private lemma norm_dual_le_of_forall_heightPoint (hN : N ≠ 0)
    (hN' : ∀ i j : l, (N : ℚ) • (single i j 1 + single j i 1) ∈ translationLattice Γ)
    (ha : HasSiegelFourierExpansion Γ f a)
    (hB : ∀ x ∈ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1, ‖φ (f (heightPoint N ht x))‖ ≤ B) :
    ‖φ (a n)‖ ≤ B * rexp (2 * π * (t * n.val.trace)) := by
  rcases exists_injective_intCast_eq hN hN' with ⟨k, hinj, hk⟩
  let d : (l × l → ℤ) → ℂ :=
    Function.extend k (fun n ↦ φ (a n) * cexp (-(2 * π * (t * (n.val.trace : ℝ))))) 0
  have hdk (n : dualLattice Γ) : d (k n) = φ (a n) * cexp (-(2 * π * (t * (n.val.trace : ℝ)))) :=
    hinj.extend_apply _ _ n
  have hd (x : l × l → ℝ) : HasSum (fun m ↦ d m * mFourier m (fun p ↦ (x p : UnitAddCircle)))
      (φ (f (heightPoint N ht x))) := by
    refine (hinj.hasSum_iff fun m hm ↦ ?_).mp ((ha (heightPoint N ht x) φ).congr_fun fun n ↦ ?_)
    · have h : d m = 0 := Function.extend_apply' _ _ _ hm
      rw [h, zero_mul]
    · rw [Function.comp_apply, hdk, fourierExp_heightPoint ht x (hk n)]
      ring1
  have hx (z : UnitAddTorus (l × l)) :
      ∃ x ∈ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1, (fun p ↦ (x p : UnitAddCircle)) = z := by
    have h (p : l × l) : z p ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 (0 + 1) := by
      rw [AddCircle.coe_image_Icc_eq]
      trivial
    choose y hy hy' using h
    exact ⟨y, fun p _ ↦ by simpa using hy p, funext hy'⟩
  have h : ‖d (k n)‖ ≤ B := by
    refine norm_le_of_norm_tsum_mFourier_le _ (by simpa [mFourier] using (hd 0).summable) fun z ↦ ?_
    rcases hx z with ⟨x, hx, rfl⟩
    rw [(hd x).tsum_eq]
    exact hB x hx
  have h' : ‖cexp (-(2 * π * (t * (n.val.trace : ℝ))))‖ = (rexp (2 * π * (t * n.val.trace)))⁻¹ := by
    rw [Complex.norm_exp, ← Real.exp_neg]
    simp
  rwa [hdk, norm_mul, h', ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h

private lemma sum_abs_le_card_mul_trace (hn : n.val.PosSemidef) :
    ∑ p : l × l, |(n.val p.1 p.2 : ℝ)| ≤ Fintype.card (l × l) * n.val.trace := by
  have h (i : l) : ‖(n.val i i : ℝ)‖ ≤ n.val.trace := by
    rw [Real.norm_of_nonneg (Rat.cast_nonneg.mpr hn.diag_nonneg)]
    exact Rat.cast_le.mpr <| Finset.single_le_sum (fun _ _ ↦ hn.diag_nonneg) (Finset.mem_univ i)
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun p : l × l ↦ |(n.val p.1 p.2 : ℝ)|) _
    fun p _ ↦ (posSemidef_map_ratCast hn).norm_le_of_norm_apply_self_le h p.1 p.2

/-- The contraction: let the Fourier coefficients `a(n)` of `f` vanish for `n` outside the positive
semidefinite matrices and for `n` in a finite set `s`. If `|φ(f(τ))| ≤ B` at the points
`τ = N (A + Aᵀ) + i t`, `A` in the unit cube, then `|φ(f(τ))| ≤ B ∑_{n ∉ s} e^{-r ∑ |n_ij|}` for
`Im τ ≥ 2t · 1`, if `r g² ≤ 2πt`. -/
private lemma norm_dual_le_mul_tsum (hN : N ≠ 0)
    (hN' : ∀ i j : l, (N : ℚ) • (single i j 1 + single j i 1) ∈ translationLattice Γ)
    (ha : HasSiegelFourierExpansion Γ f a) (ha' : ∀ n, a n ≠ 0 → n.val.PosSemidef)
    {s : Finset (dualLattice Γ)} (hs : ∀ n ∈ s, a n = 0)
    (hB : ∀ x ∈ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1, ‖φ (f (heightPoint N ht x))‖ ≤ B)
    (hr : 0 < r) (hr' : r * Fintype.card (l × l) ≤ 2 * π * t)
    (hτ : (τ.val.map im - (2 * t) • 1).PosSemidef) :
    ‖φ (f τ)‖ ≤ B * ∑' n : {n // n ∉ s}, rexp (-(r * ∑ p : l × l, |(n.1.val p.1 p.2 : ℝ)|)) := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans <| hB 0 fun _ _ ↦ by simp
  have h : HasSum (fun n : {n // n ∉ s} ↦ fourierExp n.1 τ * φ (a n)) (φ (f τ)) :=
    (hasSum_subtype_iff_of_support_subset (s := {n | n ∉ s}) fun n hn hn' ↦
      hn (by simp [hs n hn'])).mpr (ha τ φ)
  rw [← tsum_mul_left]
  refine h.norm_le_of_bounded
    (((summable_rexp_neg_mul_sum_abs hN hN' hr).subtype _).mul_left B).hasSum fun n ↦ ?_
  rcases eq_or_ne (a n) 0 with h₀ | h₀
  · simpa [h₀] using mul_nonneg hB₀ (Real.exp_pos _).le
  have hn : n.1.val.PosSemidef := ha' n h₀
  rw [norm_mul]
  refine (mul_le_mul (norm_fourierExp_le_rexp hn hτ) (norm_dual_le_of_forall_heightPoint ht φ hN hN'
    ha hB) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB₀
  have h₁ : r * ∑ p : l × l, |(n.1.val p.1 p.2 : ℝ)| ≤ r * (Fintype.card (l × l) * n.1.val.trace) :=
    mul_le_mul_of_nonneg_left (sum_abs_le_card_mul_trace hn) hr.le
  have h₂ : r * Fintype.card (l × l) * n.1.val.trace ≤ 2 * π * t * n.1.val.trace :=
    mul_le_mul_of_nonneg_right hr' (Rat.cast_nonneg.mpr hn.trace_nonneg)
  linarith

variable [FiniteDimensional ℂ V] {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {σ : Representation ℂ (GL l ℂ) W} {u : SiegelUpperHalfSpace l → W}
    {c₀ : ℝ} (b : Basis ι ℂ V) {K : Set (SiegelUpperHalfSpace l)}
    {H : Subgroup (symplecticGroup l ℤ)} [H.Normal] (γ : symplecticGroup l ℤ)

/-! ### Boundedness -/

/-- **Siegel modular forms of degree at least `2` are bounded on `{Im τ ≥ c · 1}`** for every
`c > 0`, through every linear form on the space of values: by the Koecher principle, the terms of
the Fourier expansion at `τ` are bounded by those at `i c · 1`. -/
lemma exists_forall_norm_dual_le (hl : 2 ≤ Fintype.card l) (hΓ : IsArithmetic Γ)
    (hf : f ∈ modularForms ρ Γ 1) (hc : 0 < c) :
    ∃ C : ℝ, ∀ τ : SiegelUpperHalfSpace l, (τ.val.map im - c • 1).PosSemidef → ‖φ (f τ)‖ ≤ C := by
  rcases exists_hasSiegelFourierExpansion ρ hΓ hf with ⟨a, ha⟩
  refine ⟨_, fun τ hτ ↦ (ha τ φ).norm_le_of_bounded (ha (heightPoint 0 hc 0) φ).summable.norm.hasSum
    fun n ↦ ?_⟩
  rcases eq_or_ne (a n) 0 with h | h
  · simp [h]
  rw [norm_mul, norm_mul, norm_fourierExp_heightPoint]
  exact mul_le_mul_of_nonneg_right
    (norm_fourierExp_le_rexp (koecherPrinciple ρ hΓ hl f hf a ha n h) hτ) (norm_nonneg _)

/-- **Siegel modular forms of degree at least `2` are bounded on `{Im τ ≥ c · 1}`** for every
`c > 0`, in the norm of a finite-dimensional normed space `W` of values. For `W = ℂ` this is the
bound of a scalar-valued Siegel modular form. -/
lemma exists_forall_norm_le (hl : 2 ≤ Fintype.card l) (hΓ : IsArithmetic Γ)
    (hu : u ∈ modularForms σ Γ 1) (hc : 0 < c) :
    ∃ C : ℝ, ∀ τ : SiegelUpperHalfSpace l, (τ.val.map im - c • 1).PosSemidef → ‖u τ‖ ≤ C := by
  let b : Basis (Fin (finrank ℂ W)) ℂ W := finBasis ℂ W
  choose C hC using fun i ↦ exists_forall_norm_dual_le (b.coord i) hl hΓ hu hc
  refine ⟨∑ i, C i * ‖b i‖, fun τ hτ ↦ ?_⟩
  rw [← b.sum_repr (u τ)]
  refine norm_sum_le_of_le _ fun i _ ↦ ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC i τ hτ) (norm_nonneg _)

/-- **Siegel modular forms with character are bounded on `{Im τ ≥ c · 1}`** for every `c > 0` (LMFDB
`mf.growth_condition`), in degree at least `2`, if the kernel of the character has finite index, as
it has for a character of finite order. -/
lemma exists_forall_norm_le_of_finiteIndex_ker [ψ.ker.FiniteIndex] (hl : 2 ≤ Fintype.card l)
    (hΓ : IsArithmetic Γ) (hu : u ∈ modularForms σ Γ ψ) (hc : 0 < c) :
    ∃ C : ℝ, ∀ τ : SiegelUpperHalfSpace l, (τ.val.map im - c • 1).PosSemidef → ‖u τ‖ ≤ C :=
  exists_forall_norm_le hl (hΓ.map_subtype ψ.ker) (modularForms_le_modularForms_ker hu) hc

/-! ### Halving a bound -/

private lemma continuous_rep_inv_denomGL (hρ : IsHolomorphicRep ρ) (g : symplecticGroup l ℝ)
    (v : V) : Continuous fun τ ↦ φ (ρ (denomGL g τ)⁻¹ v) :=
  ((const_mem_modularForms (Γ := ⊥) v).1.slash_of_isHolomorphicRep g hρ).continuous_dual φ

private lemma eventually_posSemidef_sub (hc : c < c₀) (h : (τ.val.map im - c₀ • 1).PosSemidef) :
    ∀ᶠ τ' in 𝓝 τ, (τ'.val.map im - c • 1).PosSemidef := by
  have hH (τ : SiegelUpperHalfSpace l) : IsSelfAdjoint (τ.val.map im - c • 1) :=
    τ.posDef_im.isHermitian.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  let F : SiegelUpperHalfSpace l → selfAdjoint (Matrix l l ℝ) := fun τ ↦
    ⟨τ.val.map im - c • 1, hH τ⟩
  have hF : Continuous F :=
    ((continuous_matrix continuous_im_apply).sub continuous_const).subtype_mk _
  have h₀ : (F τ : Matrix l l ℝ).PosDef := by
    have e : (F τ : Matrix l l ℝ) = (τ.val.map im - c₀ • 1) + (c₀ - c) • 1 := by
      simp [F, sub_smul]
    rw [e]
    exact h.posDef_add_smul_one (sub_pos.mpr hc)
  filter_upwards [(isOpen_setOfPred_posDef_selfAdjoint.preimage hF).mem_nhds h₀] with τ' hτ'
  exact hτ'.posSemidef

/-- The reduction on a compact set: if every point of `ℋ_g` is equivalent under `Sp(2g, ℤ)` to a
point with imaginary part at least `c₀ · 1`, and `c < c₀`, then every point `τ` of a compact set `K`
has such a transform `γτ` for `c`, with `ρ(Cτ + D)⁻¹` bounded on `K`. -/
private lemma exists_forall_mem_exists_smul (hρ : IsHolomorphicRep ρ) (hc : c < c₀)
    (h₀ : ∀ τ : SiegelUpperHalfSpace l, ∃ γ : symplecticGroup l ℤ,
      ((SymplecticGroup.map (Int.castRingHom ℝ) γ • τ).val.map im - c₀ • 1).PosSemidef)
    (hK : IsCompact K) : ∃ C : ℝ, ∀ τ ∈ K, ∃ γ : symplecticGroup l ℤ,
      ((SymplecticGroup.map (Int.castRingHom ℝ) γ • τ).val.map im - c • 1).PosSemidef ∧ ∀ i j,
        ‖b.coord i (ρ (denomGL (SymplecticGroup.map (Int.castRingHom ℝ) γ) τ)⁻¹ (b j))‖ ≤ C := by
  refine hK.induction_on ⟨0, by simp⟩ (fun _ _ hst ⟨C, hC⟩ ↦ ⟨C, fun τ hτ ↦ hC τ (hst hτ)⟩)
    (fun _ _ ⟨C, hC⟩ ⟨D, hD⟩ ↦ ⟨max C D, ?_⟩) fun τ₀ _ ↦ ?_
  · rintro τ (hτ | hτ)
    · rcases hC τ hτ with ⟨γ, hγ, h⟩
      exact ⟨γ, hγ, fun i j ↦ (h i j).trans (le_max_left _ _)⟩
    · rcases hD τ hτ with ⟨γ, hγ, h⟩
      exact ⟨γ, hγ, fun i j ↦ (h i j).trans (le_max_right _ _)⟩
  · rcases h₀ τ₀ with ⟨γ, hγ⟩
    generalize hg : SymplecticGroup.map (Int.castRingHom ℝ) γ = g at hγ
    let F : ι × ι → SiegelUpperHalfSpace l → ℝ :=
      fun p τ ↦ ‖b.coord p.1 (ρ (denomGL g τ)⁻¹ (b p.2))‖
    have hF : ∀ᶠ τ in 𝓝 τ₀, ∀ p, F p τ < ∑ p, F p τ₀ + 1 := eventually_all.mpr fun p ↦
      (continuous_rep_inv_denomGL _ hρ g _).norm.continuousAt.eventually_lt_const <|
        (Finset.single_le_sum (f := fun p ↦ F p τ₀) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ p)).trans_lt (lt_add_one _)
    have hg' : ∀ᶠ τ in 𝓝 τ₀, ((g • τ).val.map im - c • 1).PosSemidef :=
      (continuous_const_smul g).continuousAt.eventually (eventually_posSemidef_sub hc hγ)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (hg'.and hF), ∑ p, F p τ₀ + 1, fun _ hτ ↦ ⟨γ, ?_⟩⟩
    rw [hg]
    exact ⟨hτ.1, fun i j ↦ (hτ.2 (i, j)).le⟩

variable (B c ρ f) in
/-- The number `B` bounds the coordinates in the basis `b` of all the slashes `f ∣_ρ γ`,
`γ ∈ Sp(2g, ℤ)`, on the set `{Im τ ≥ c · 1}`. -/
private def IsSlashBound : Prop :=
  ∀ (γ : symplecticGroup l ℤ) (i : ι) (τ : SiegelUpperHalfSpace l),
    (τ.val.map im - c • 1).PosSemidef →
      ‖b.coord i (slash ρ (SymplecticGroup.map (Int.castRingHom ℝ) γ) f τ)‖ ≤ B

/-- The slashes of a function on a compact set are bounded by a multiple of a bound for all of them
on `{Im τ ≥ c · 1}`. -/
private lemma exists_forall_mem_norm_slash_le (hρ : IsHolomorphicRep ρ) (hc : c < c₀)
    (h₀ : ∀ τ : SiegelUpperHalfSpace l, ∃ γ : symplecticGroup l ℤ,
      ((SymplecticGroup.map (Int.castRingHom ℝ) γ • τ).val.map im - c₀ • 1).PosSemidef)
    (hK : IsCompact K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : SiegelUpperHalfSpace l → V) (B : ℝ),
      IsSlashBound B c ρ f b → ∀ (γ : symplecticGroup l ℤ) (i : ι), ∀ τ ∈ K,
        ‖b.coord i (slash ρ (SymplecticGroup.map (Int.castRingHom ℝ) γ) f τ)‖ ≤ C * B := by
  rcases exists_forall_mem_exists_smul b hρ hc h₀ hK with ⟨C, hC⟩
  refine ⟨Fintype.card ι * max C 0, by positivity, fun f B hB γ i τ hτ ↦ ?_⟩
  rcases hC τ hτ with ⟨δ, hδ, hδ'⟩
  have e : slash ρ (SymplecticGroup.map (Int.castRingHom ℝ) γ) f τ =
      ∑ j, b.coord j (slash ρ (SymplecticGroup.map (Int.castRingHom ℝ) (γ * δ⁻¹)) f
        (SymplecticGroup.map (Int.castRingHom ℝ) δ • τ)) •
          ρ (denomGL (SymplecticGroup.map (Int.castRingHom ℝ) δ) τ)⁻¹ (b j) := by
    conv_lhs => rw [← inv_mul_cancel_right γ δ, map_mul, slash_mul, slash_apply, ← b.sum_repr
      (slash ρ (SymplecticGroup.map (Int.castRingHom ℝ) (γ * δ⁻¹)) f _), map_sum]
    simp
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 1 i _ hδ)
  rw [e, map_sum]
  refine (norm_sum_le_of_le (n := fun _ ↦ B * max C 0) _ fun j _ ↦ ?_).trans_eq ?_
  · rw [map_smul, norm_smul]
    exact mul_le_mul (hB _ j _ hδ) ((hδ' i j).trans (le_max_left _ _)) (norm_nonneg _) hB₀
  · simp
    ring1

/-- Halving the bound: there is a finite set `s` of indices `n` such that, if all the slashes
`f ∣_ρ γ`, `γ ∈ Sp(2g, ℤ)`, are Siegel modular forms on `Γ` whose Fourier coefficients vanish on
`s`, then every bound `B` for them on `{Im τ ≥ 2c · 1}` can be replaced by `B / 2`. The points
`N (A + Aᵀ) + i c`, `A` in the unit cube, form a compact set, on which the slashes are bounded by
`C B`, and so by `C B ∑_{n ∉ s} e^{-r ∑ |n_ij|}` on `{Im τ ≥ 2c · 1}`, by the contraction. -/
private lemma exists_finset_forall_isSlashBound (hl : 2 ≤ Fintype.card l) (hρ : IsHolomorphicRep ρ)
    (hΓ : IsArithmetic Γ) (hc : 0 < c) (hc' : 2 * c < c₀)
    (h₀ : ∀ τ : SiegelUpperHalfSpace l, ∃ γ : symplecticGroup l ℤ,
      ((SymplecticGroup.map (Int.castRingHom ℝ) γ • τ).val.map im - c₀ • 1).PosSemidef) :
    ∃ s : Finset (dualLattice Γ), ∀ (f : SiegelUpperHalfSpace l → V)
      (a : symplecticGroup l ℤ → dualLattice Γ → V),
        (∀ γ, slash ρ (SymplecticGroup.map (Int.castRingHom ℝ) γ) f ∈ modularForms ρ Γ 1) →
        (∀ γ, HasSiegelFourierExpansion Γ (slash ρ (SymplecticGroup.map (Int.castRingHom ℝ) γ) f)
          (a γ)) → (∀ γ, ∀ n ∈ s, a γ n = 0) → ∀ B : ℝ, IsSlashBound B (2 * c) ρ f b →
            IsSlashBound (B / 2) (2 * c) ρ f b := by
  have hN : (Γ.relIndex (integral l)).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hcard : (0 : ℝ) < Fintype.card (l × l) := by
    rw [Fintype.card_prod]
    positivity
  let r : ℝ := 2 * π * c / Fintype.card (l × l)
  have hr : 0 < r := by
    positivity
  have hK : IsCompact (heightPoint (Γ.relIndex (integral l)).factorial hc ''
      Set.univ.pi fun _ : l × l ↦ Set.Icc (0 : ℝ) 1) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (continuous_heightPoint _ hc)
  rcases exists_forall_mem_norm_slash_le b hρ hc' h₀ hK with ⟨C, hC₀, hC⟩
  rcases (((tendsto_tsum_compl_atTop_zero fun n : dualLattice Γ ↦
    rexp (-(r * ∑ p : l × l, |(n.val p.1 p.2 : ℝ)|))).const_mul C).eventually_lt_const
      (by norm_num : C * 0 < 1 / 2)).exists with ⟨s, hs⟩
  refine ⟨s, fun f _ hf ha has B hB γ i τ hτ ↦ ?_⟩
  refine (norm_dual_le_mul_tsum hc (b.coord i) hN
    (smul_mem_translationLattice_of_isArithmetic · · hΓ) (ha γ)
    (koecherPrinciple ρ hΓ hl _ (hf γ) _ (ha γ)) (has γ) (fun x hx ↦ hC f B hB γ i _ ⟨x, hx, rfl⟩)
    hr (div_mul_cancel₀ _ hcard.ne').le hτ).trans ?_
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB γ i τ hτ)
  nlinarith

/-! ### Finite-dimensionality -/

variable (ρ) in
/-- The **Fourier coefficients** `a(n)`, `n ∈ L_Γ^∨`, of the Siegel modular forms of weight `ρ` on
an arithmetic group `Γ`, as a linear map. -/
noncomputable def fourierCoeffMap (hΓ : IsArithmetic Γ) :
    modularForms ρ Γ 1 →ₗ[ℂ] dualLattice Γ → V where
  toFun f := (exists_hasSiegelFourierExpansion ρ hΓ f.2).choose
  map_add' f g :=
    (exists_hasSiegelFourierExpansion ρ hΓ (f + g).2).choose_spec.unique_of_isArithmetic hΓ <|
      (exists_hasSiegelFourierExpansion ρ hΓ f.2).choose_spec.add _
        (exists_hasSiegelFourierExpansion ρ hΓ g.2).choose_spec
  map_smul' c f :=
    (exists_hasSiegelFourierExpansion ρ hΓ (c • f).2).choose_spec.unique_of_isArithmetic hΓ <|
      (exists_hasSiegelFourierExpansion ρ hΓ f.2).choose_spec.const_smul _ c

lemma hasSiegelFourierExpansion_fourierCoeffMap (hΓ : IsArithmetic Γ) (f : modularForms ρ Γ 1) :
    HasSiegelFourierExpansion Γ (f : SiegelUpperHalfSpace l → V) (fourierCoeffMap ρ hΓ f) :=
  (exists_hasSiegelFourierExpansion ρ hΓ f.2).choose_spec

/-- **The slash operators of `Sp(2g, ℤ)` preserve the Siegel modular forms on a normal subgroup**,
for a holomorphic weight `ρ`. -/
lemma slash_mem_modularForms_of_normal (hρ : IsHolomorphicRep ρ)
    (hf : f ∈ modularForms ρ (H.map (SymplecticGroup.map (Int.castRingHom ℚ))) 1) :
    slash ρ (SymplecticGroup.map (Int.castRingHom ℝ) γ) f ∈
      modularForms ρ (H.map (SymplecticGroup.map (Int.castRingHom ℚ))) 1 := by
  refine (mem_modularForms_iff_slash ρ _ _ 1).mpr ⟨hf.1.slash_of_isHolomorphicRep _ hρ, ?_⟩
  rintro ⟨_, δ, hδ, rfl⟩
  rw [map_algebraMap_map_intCast,
    slash_mem_intSlashInvariants (mem_intSlashInvariants_of_mem_modularForms _ _ hf) γ δ hδ]
  simp

/-- The slash operator `f ↦ f ∣_ρ γ` of `γ ∈ Sp(2g, ℤ)` on the Siegel modular forms of weight `ρ` on
a normal subgroup of `Sp(2g, ℤ)`, as a linear map. -/
private noncomputable def slashMap (hρ : IsHolomorphicRep ρ) :
    modularForms ρ (H.map (SymplecticGroup.map (Int.castRingHom ℚ))) 1 →ₗ[ℂ]
      modularForms ρ (H.map (SymplecticGroup.map (Int.castRingHom ℚ))) 1 where
  toFun f := ⟨slash ρ (SymplecticGroup.map (Int.castRingHom ℝ) γ) f,
    slash_mem_modularForms_of_normal γ hρ f.2⟩
  map_add' f g := Subtype.ext <| slash_add ρ _ f g
  map_smul' c f := Subtype.ext <| slash_smul ρ _ f c

private lemma slashMap_out (hρ : IsHolomorphicRep ρ)
    (F : modularForms ρ (H.map (SymplecticGroup.map (Int.castRingHom ℚ))) 1) :
    slashMap (γ : symplecticGroup l ℤ ⧸ H).out hρ F = slashMap γ hρ F := by
  rcases QuotientGroup.mk_out_eq_mul H γ with ⟨h, hh⟩
  refine Subtype.ext ((congrArg (fun g ↦ slash ρ (SymplecticGroup.map (Int.castRingHom ℝ) g)
    (F : SiegelUpperHalfSpace l → V)) hh).trans ?_)
  rw [map_mul, slash_mul]
  exact mem_intSlashInvariants_of_mem_modularForms _ _ (slashMap γ hρ F).2 h h.2

variable (H) in
/-- A Sturm bound: for a normal subgroup `H` of finite index of `Sp(2g, ℤ)`, `g ≥ 2`, there is a
finite set `s` of indices `n` such that a Siegel modular form `f` on `H` is zero if the Fourier
coefficients of all `f ∣_ρ γ`, `γ ∈ Sp(2g, ℤ)`, vanish on `s`. By the reduction theorem and the
contraction, if `B` bounds the coordinates of all `f ∣_ρ γ` on `{Im τ ≥ c · 1}`, so does `B / 2`. -/
private lemma exists_finset_forall_eq_zero [H.FiniteIndex] (hl : 2 ≤ Fintype.card l)
    (hρ : IsHolomorphicRep ρ) :
    ∃ s : Finset (dualLattice (H.map (SymplecticGroup.map (Int.castRingHom ℚ)))),
      ∀ F : modularForms ρ (H.map (SymplecticGroup.map (Int.castRingHom ℚ))) 1,
        (∀ q : symplecticGroup l ℤ ⧸ H, ∀ n ∈ s, fourierCoeffMap ρ
          (isArithmetic_map_of_finiteIndex H) (slashMap q.out hρ F) n = 0) → F = 0 := by
  have hΓ : IsArithmetic (H.map (SymplecticGroup.map (Int.castRingHom ℚ))) :=
    isArithmetic_map_of_finiteIndex H
  let b : Basis (Fin (finrank ℂ V)) ℂ V := finBasis ℂ V
  rcases exists_pos_forall_exists_smul_posSemidef l with ⟨c₀, hc₀, h₀⟩
  have hc : 2 * (c₀ / 4) < c₀ := by
    linarith
  rcases exists_finset_forall_isSlashBound b hl hρ hΓ (by positivity) hc h₀ with ⟨s, hs⟩
  refine ⟨s, fun F hF ↦ ?_⟩
  have hs' (B : ℝ) :
      IsSlashBound B (2 * (c₀ / 4)) ρ F b → IsSlashBound (B / 2) (2 * (c₀ / 4)) ρ F b :=
    hs F (fun γ ↦ fourierCoeffMap ρ hΓ (slashMap γ hρ F)) (fun γ ↦ (slashMap γ hρ F).2)
      (fun γ ↦ hasSiegelFourierExpansion_fourierCoeffMap hΓ (slashMap γ hρ F)) (fun γ n hn ↦ by
        rw [← slashMap_out]
        exact hF _ n hn) B
  choose C hC using fun p : (symplecticGroup l ℤ ⧸ H) × Fin (finrank ℂ V) ↦
    exists_forall_norm_dual_le (b.coord p.2) hl hΓ (slashMap p.1.out hρ F).2
      (by positivity : 0 < 2 * (c₀ / 4))
  rcases (Set.finite_range C).bddAbove with ⟨B, hB⟩
  have hB' (m : ℕ) : IsSlashBound (B / 2 ^ m) (2 * (c₀ / 4)) ρ F b := by
    induction m with
    | zero =>
      intro γ i τ hτ
      have h : ‖b.coord i ((slashMap γ hρ F : SiegelUpperHalfSpace l → V) τ)‖ ≤ B := by
        rw [← slashMap_out]
        exact (hC (γ, i) τ hτ).trans (hB ⟨_, rfl⟩)
      rwa [pow_zero, div_one]
    | succ _ ih =>
      rw [pow_succ, ← div_div]
      exact hs' _ ih
  refine Subtype.ext <| funext fun τ ↦ ?_
  rcases h₀ τ with ⟨γ, hγ⟩
  have h : slash ρ (SymplecticGroup.map (Int.castRingHom ℝ) γ⁻¹) F
      (SymplecticGroup.map (Int.castRingHom ℝ) γ • τ) = 0 := by
    refine b.forall_coord_eq_zero_iff.mp fun i ↦ norm_le_zero_iff.mp ?_
    exact ge_of_tendsto' (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) fun m ↦
        hB' m γ⁻¹ i _ (eventually_posSemidef_sub hc hγ).self_of_nhds
  have e : (F : SiegelUpperHalfSpace l → V) =
      slash ρ (SymplecticGroup.map (Int.castRingHom ℝ) (γ⁻¹ * γ)) F := by
    rw [inv_mul_cancel, map_one, slash_one]
  rw [e, map_mul, slash_mul, slash_apply, h, map_zero]
  rfl

/-- **The Siegel modular forms of weight `ρ` on an arithmetic group form a finite-dimensional
space**, in every degree `g ≥ 2` and for every holomorphic finite-dimensional representation `ρ` of
`GL(g, ℂ)` (LMFDB `mf.siegel`): a form `f` on a normal subgroup `H` of finite index of `Sp(2g, ℤ)`
is determined by finitely many Fourier coefficients of the finitely many `f ∣_ρ γ`, for `γ` in a set
of representatives of `Sp(2g, ℤ) / H`. -/
lemma finiteDimensional_modularForms (hl : 2 ≤ Fintype.card l) (hρ : IsHolomorphicRep ρ)
    (hΓ : IsArithmetic Γ) : FiniteDimensional ℂ (modularForms ρ Γ 1) := by
  let H : Subgroup (symplecticGroup l ℤ) :=
    (Γ.comap (SymplecticGroup.map (Int.castRingHom ℚ))).normalCore
  have : H.FiniteIndex := hΓ.finiteIndex_normalCore_comap
  have hH : H.map (SymplecticGroup.map (Int.castRingHom ℚ)) ≤ Γ :=
    map_le_iff_le_comap.mpr (normalCore_le _)
  rcases exists_finset_forall_eq_zero H hl hρ with ⟨s, hs⟩
  let T : modularForms ρ (H.map (SymplecticGroup.map (Int.castRingHom ℚ))) 1 →ₗ[ℂ]
      symplecticGroup l ℤ ⧸ H → s → V :=
    .pi fun q ↦ .pi fun n ↦ .proj n.1 ∘ₗ fourierCoeffMap ρ (isArithmetic_map_of_finiteIndex H) ∘ₗ
      slashMap q.out hρ
  have : FiniteDimensional ℂ (modularForms ρ (H.map (SymplecticGroup.map (Int.castRingHom ℚ))) 1) :=
    .of_injective T <| (injective_iff_map_eq_zero T).mpr fun F hF ↦
      hs F fun q n hn ↦ congrFun (congrFun hF q) ⟨n, hn⟩
  exact Submodule.finiteDimensional_of_le (modularForms_anti hH)

/-- **The Siegel modular forms with character `ψ` and weight `ρ` on an arithmetic group form a
finite-dimensional space** `M_ρ(Γ, ψ)`, in every degree `g ≥ 2`, if the kernel of `ψ` has finite
index, as it has for a character of finite order. -/
lemma finiteDimensional_modularForms_of_finiteIndex_ker [ψ.ker.FiniteIndex]
    (hl : 2 ≤ Fintype.card l) (hρ : IsHolomorphicRep ρ) (hΓ : IsArithmetic Γ) :
    FiniteDimensional ℂ (modularForms ρ Γ ψ) := by
  have : FiniteDimensional ℂ (modularForms ρ (ψ.ker.map Γ.subtype) 1) :=
    finiteDimensional_modularForms hl hρ (hΓ.map_subtype ψ.ker)
  exact Submodule.finiteDimensional_of_le modularForms_le_modularForms_ker

end SiegelUpperHalfSpace
