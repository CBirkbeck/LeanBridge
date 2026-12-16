import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SiegelEisensteinModularity
import TauCeti.Data.Matrix.Block

/-!
# The Siegel Eisenstein series as a sum over bottom rows

The LMFDB knowl `mf.siegel.eisenstein_series` defines the Siegel Eisenstein series of degree `g` and
even weight `k > g + 1` as `ψ_k(Z) = ∑_{(C, D)} det(CZ + D)^{-k}`, the sum over the bottom rows
`(C, D)` of the elements `(A, B; C, D)` of `Sp(2g, ℤ)` up to left multiplication by `GL(g, ℤ)`.
`SiegelUpperHalfSpace.siegelEisensteinSeries` sums over the right cosets `Pγ` of the Siegel
parabolic subgroup `P = {(A, B; 0, D)}` instead, and the two agree. Left multiplication by
`(A, B; 0, D) ∈ P` multiplies the bottom row by `D ∈ GL(g, ℤ)`, so `Pγ ↦ (C, D)` is well defined on
the classes of bottom rows, and it is onto. It is injective: if `(C_γ, D_γ) = U (C_δ, D_δ)`, the
lower left block of `δγ⁻¹ = (A_δ, B_δ; C_δ, D_δ)(D_γᵀ, -B_γᵀ; -C_γᵀ, A_γᵀ)` is
`C_δ D_γᵀ - D_δ C_γᵀ = (C_δ D_δᵀ - D_δ C_δᵀ) Uᵀ = 0`. For even `k` the term `det(CZ + D)^{-k}` only
depends on the class of `(C, D)`, as `det U = ±1`.

## Main definitions

* `SymplecticGroup.siegelBottomRows`: the bottom rows `(C, D)` of the elements of `Sp(2g, ℤ)`.
* `SymplecticGroup.SiegelBottomRowClasses`: the bottom rows up to left multiplication by `GL(g, ℤ)`.
* `SymplecticGroup.siegelBottomRow`: the bottom row of an element of `Sp(2g, ℤ)`.
* `SymplecticGroup.siegelParabolicCosetsEquiv` (LMFDB `mf.siegel.eisenstein_series`): the bijection
  from the cosets `P \ Sp(2g, ℤ)` onto the classes of bottom rows.

## Main results

* `SiegelUpperHalfSpace.siegelEisensteinSeries_eq_tsum` (LMFDB `mf.siegel.eisenstein_series`): for
  even `k`, `ψ_k(Z)` is the sum of `det(CZ + D)^{-k}` over the classes of bottom rows.
* `SiegelUpperHalfSpace.summable_norm_det_zpow_siegelBottomRowClasses` (LMFDB
  `mf.siegel.eisenstein_series`): this sum converges absolutely for even `k > g + 1`.

## References

* H. Klingen, *Introductory lectures on Siegel modular forms*, Cambridge Studies in Advanced
  Mathematics 20, Cambridge University Press, 1990, Chapter II.
-/

open Matrix SymplecticGroup

variable {l : Type*} [Fintype l] [DecidableEq l] {k : ℤ} (Z : SiegelUpperHalfSpace l)
    (γ δ : symplecticGroup l ℤ)

namespace SymplecticGroup

variable (l) in
/-- The bottom rows `(C, D)` of the elements `(A, B; C, D)` of `Sp(2g, ℤ)`. -/
def siegelBottomRows : Set (Matrix l l ℤ × Matrix l l ℤ) :=
  Set.range fun x : symplecticGroup l ℤ ↦
    ((x : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₂₁, (x : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₂₂)

variable (l) in
/-- The bottom rows `(C, D)` of the elements of `Sp(2g, ℤ)` up to left multiplication by `GL(g, ℤ)`
(LMFDB `mf.siegel.eisenstein_series`), `U • (C, D) = (UC, UD)`: the orbits of `GL(g, ℤ)` on the
bottom rows. -/
abbrev SiegelBottomRowClasses : Type _ :=
  Quotient ((MulAction.orbitRel (GL l ℤ) (Matrix l l ℤ × Matrix l l ℤ)).comap
    ((↑) : siegelBottomRows l → Matrix l l ℤ × Matrix l l ℤ))

/-- The bottom row `(C, D)` of `γ = (A, B; C, D) ∈ Sp(2g, ℤ)`. -/
def siegelBottomRow : siegelBottomRows l :=
  ⟨((γ : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₂₁, (γ : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₂₂), γ, rfl⟩

private lemma coe_inv_eq_fromBlocks : ((γ⁻¹ : symplecticGroup l ℤ) : Matrix (l ⊕ l) (l ⊕ l) ℤ) =
    fromBlocks (γ : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₂₂ᵀ
      (-(γ : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₁₂ᵀ) (-(γ : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₂₁ᵀ)
      (γ : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₁₁ᵀ := by
  rw [coe_inv]
  conv_lhs => rw [← fromBlocks_toBlocks (γ : Matrix (l ⊕ l) (l ⊕ l) ℤ)]
  simp [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]

private lemma coe_siegelBottomRow_mul {p : symplecticGroup l ℤ} (hp : p ∈ siegelParabolic l ℤ) :
    (siegelBottomRow (p * γ) : Matrix l l ℤ × Matrix l l ℤ) =
      nonsingInvUnit _ (isUnit_det_toBlocks₂₂ ⟨p, hp⟩) •
        (siegelBottomRow γ : Matrix l l ℤ × Matrix l l ℤ) := by
  have hC : (p : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₂₁ = 0 := hp
  simp [siegelBottomRow, toBlocks₂₁_mul, toBlocks₂₂_mul, hC, nonsingInvUnit]

variable {γ δ} in
private lemma mul_inv_mem_siegelParabolic {U : GL l ℤ}
    (h : U • (siegelBottomRow δ : Matrix l l ℤ × Matrix l l ℤ) = siegelBottomRow γ) :
    δ * γ⁻¹ ∈ siegelParabolic l ℤ := by
  have hδ : (δ : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₂₁ * (δ : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₂₂ᵀ =
      (δ : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₂₂ * (δ : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₂₁ᵀ :=
    (mem_iff_toBlocks.mp (transpose_mem δ.2)).2.1
  simp only [siegelBottomRow, Units.smul_def, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
  have h₀ : ((δ * γ⁻¹ : symplecticGroup l ℤ) : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₂₁ = 0 := by
    rw [Submonoid.coe_mul, toBlocks₂₁_mul, coe_inv_eq_fromBlocks, toBlocks_fromBlocks₁₁,
      toBlocks_fromBlocks₂₁, ← h.1, ← h.2, transpose_mul, transpose_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hδ, add_neg_cancel]
  exact h₀

variable (l) in
/-- **The right cosets of the Siegel parabolic subgroup are the classes of bottom rows** (LMFDB
`mf.siegel.eisenstein_series`): the map `Pγ ↦ (C, D)`, for `γ = (A, B; C, D)`, is a bijection from
`P \ Sp(2g, ℤ)` onto the bottom rows of the elements of `Sp(2g, ℤ)` up to left multiplication by
`GL(g, ℤ)`. -/
noncomputable def siegelParabolicCosetsEquiv : SiegelParabolicCosets l ≃ SiegelBottomRowClasses l :=
  Equiv.ofBijective (Quotient.map' siegelBottomRow fun a b h ↦ by
    have hp : a * b⁻¹ ∈ siegelParabolic l ℤ := by
      simpa using inv_mem (QuotientGroup.rightRel_apply.mp h)
    refine (Setoid.comap_rel _ _ _ _).mpr (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨_, (coe_siegelBottomRow_mul b hp).symm.trans ?_⟩))
    rw [inv_mul_cancel_right]) ⟨fun x y ↦ Quotient.inductionOn₂ x y fun a b h ↦ by
      rcases MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
        ((Setoid.comap_rel _ _ _ _).mp (Quotient.exact h))) with ⟨U, hU⟩
      exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (mul_inv_mem_siegelParabolic hU)),
    fun x ↦ Quotient.inductionOn x fun p ↦ ⟨⟦p.2.choose⟧, congrArg _ (Subtype.ext p.2.choose_spec)⟩⟩

private lemma exists_smul_eq_out : ∃ U : GL l ℤ,
    U • (siegelBottomRow γ : Matrix l l ℤ × Matrix l l ℤ) =
      ((⟦siegelBottomRow γ⟧ : SiegelBottomRowClasses l).out : Matrix l l ℤ × Matrix l l ℤ) :=
  MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp ((Setoid.comap_rel _ _ _ _).mp
    (Quotient.mk_out _)))

end SymplecticGroup

namespace SiegelUpperHalfSpace

private lemma denom_map_intCast : denom (SymplecticGroup.map (Int.castRingHom ℝ) γ) Z.val =
    (γ : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₂₁.map (Int.castRingHom ℂ) * Z.val +
      (γ : Matrix (l ⊕ l) (l ⊕ l) ℤ).toBlocks₂₂.map (Int.castRingHom ℂ) := by
  ext i j
  simp [denom, Matrix.mul_apply]

private lemma det_map_mul_add_map_zpow (hk : Even k) (U : GL l ℤ) (C D : Matrix l l ℤ)
    (W : Matrix l l ℂ) : (((U : Matrix l l ℤ) * C).map (Int.castRingHom ℂ) * W +
        ((U : Matrix l l ℤ) * D).map (Int.castRingHom ℂ)).det ^ (-k) =
      (C.map (Int.castRingHom ℂ) * W + D.map (Int.castRingHom ℂ)).det ^ (-k) := by
  have hU : ((U : Matrix l l ℤ).det : ℂ) ^ (-k) = 1 := by
    rcases Int.isUnit_iff.mp ((isUnit_iff_isUnit_det _).mp U.isUnit) with h | h <;>
      simp [h, hk.neg.neg_one_zpow]
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_add, det_mul, mul_zpow,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast, hU, one_mul]

private lemma siegelEisensteinTerm_out_eq (hk : Even k) (c : SiegelParabolicCosets l) :
    siegelEisensteinTerm k Z c.out =
      ((siegelParabolicCosetsEquiv l c).out.1.1.map (Int.castRingHom ℂ) * Z.val +
        (siegelParabolicCosetsEquiv l c).out.1.2.map (Int.castRingHom ℂ)).det ^ (-k) := by
  have e₁ : siegelParabolicCosetsEquiv l c = ⟦siegelBottomRow c.out⟧ := by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  rcases exists_smul_eq_out c.out with ⟨U, hU⟩
  rw [e₁, ← hU, siegelEisensteinTerm, denom_map_intCast]
  simpa [siegelBottomRow] using (det_map_mul_add_map_zpow hk U _ _ _).symm

/-- **The Siegel Eisenstein series is the sum over the bottom rows** (LMFDB
`mf.siegel.eisenstein_series`): for even `k`, `ψ_k(Z) = ∑_{(C, D)} det(CZ + D)^{-k}`, the sum over
the bottom rows `(C, D)` of the elements of `Sp(2g, ℤ)` up to left multiplication by `GL(g, ℤ)`. -/
lemma siegelEisensteinSeries_eq_tsum (hk : Even k) : siegelEisensteinSeries k Z =
    ∑' x : SiegelBottomRowClasses l, (x.out.1.1.map (Int.castRingHom ℂ) * Z.val +
      x.out.1.2.map (Int.castRingHom ℂ)).det ^ (-k) := by
  rw [siegelEisensteinSeries, ← (siegelParabolicCosetsEquiv l).tsum_eq]
  exact tsum_congr (siegelEisensteinTerm_out_eq Z hk)

/-- **The sum over the bottom rows converges absolutely** (LMFDB `mf.siegel.eisenstein_series`), for
even `k > g + 1`. -/
lemma summable_norm_det_zpow_siegelBottomRowClasses (hk : Even k) (hk' : Fintype.card l + 1 < k) :
    Summable fun x : SiegelBottomRowClasses l ↦ ‖(x.out.1.1.map (Int.castRingHom ℂ) * Z.val +
      x.out.1.2.map (Int.castRingHom ℂ)).det ^ (-k)‖ := by
  refine (siegelParabolicCosetsEquiv l).summable_iff.mp
    ((summable_norm_siegelEisensteinTerm_of_injective Z hk' (r := fun c ↦ c.out)
      fun x y h ↦ by simpa using h).congr fun c ↦ ?_)
  rw [Function.comp_apply, siegelEisensteinTerm_out_eq Z hk c]

end SiegelUpperHalfSpace
