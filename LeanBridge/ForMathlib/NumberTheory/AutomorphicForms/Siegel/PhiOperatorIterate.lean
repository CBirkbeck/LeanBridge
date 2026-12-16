import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.KlingenModularity
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.PhiOperatorModularForms

/-!
# The iterated Siegel `Φ` operator and Klingen's Eisenstein series

The `j`-fold iterate `Φ^j` of the Siegel `Φ` operator (LMFDB `mf.siegel.phi`) sends a function on
the Siegel upper half-space `ℋ_{r+j}`, indexed by `l ⊕ Fin j`, to a function on `ℋ_r`, indexed by
`l`: `Φ^{j+1}(F) = Φ^j(Φ(F ∘ e_j))` for the equivalence `e_j : (l ⊕ Fin j) ⊕ Unit ≃ l ⊕ Fin (j + 1)`
that sends `()` to the last index, so that each `Φ` takes the limit in the last diagonal entry.

On a Siegel modular form `G` of degree `r + j` on an arithmetic subgroup, with values in a
finite-dimensional space, `Φ^j(G)(τ)` is the limit of `G(diag(τ, it·1))` as `t → ∞` when these
limits exist for every `τ`: the iterated limits may be exchanged with the joint one. For `j ≥ 2`,
the Fourier coefficients `a(n)` of `G ∘ e_{j-1}` vanish unless `n` is positive semidefinite, by
Koecher's principle, so the terms with `n_{**} ≠ 0` of `G(diag(τ, it·1))`, dominated by their values
at `t = 1`, tend to `0`, and `G(diag(τ, it·1)) - Φ(G ∘ e_{j-1})(diag(τ, it·1))` tends to `0`. As
`Φ(G ∘ e_{j-1})` is again a Siegel modular form on an arithmetic subgroup, induction concludes. For
a form `f` such that `det(Im W)^{k/2} |f(W)|` is bounded on `ℋ_r`, Klingen's Eisenstein series
`E_{n,r}(f)` (LMFDB `mf.siegel.klingen_eisenstein_series`) tends to `f(τ)` along `diag(τ, it·1)`, so
`Φ^{n-r}(E_{n,r}(f)) = f` in every degree `n ≥ r`.

## Main definitions

* `SiegelUpperHalfSpace.sumFinSuccEquiv`: the equivalence `(l ⊕ Fin j) ⊕ Unit ≃ l ⊕ Fin (j + 1)`.
* `SiegelUpperHalfSpace.siegelPhiIter`: the `j`-fold iterate of the Siegel `Φ` operator.

## Main results

* `SiegelUpperHalfSpace.siegelPhiIter_one`: `Φ¹` is the Siegel `Φ` operator.
* `SiegelUpperHalfSpace.reindex_phiPoint_klingenPoint`: `diag(diag(τ, it·1), it) = diag(τ, it·1)`.
* `SiegelUpperHalfSpace.IsHolomorphic.comp_reindex`: holomorphy is preserved by reindexing.
* `SiegelUpperHalfSpace.comp_reindex_mem_modularForms`: Siegel modular forms transported along an
  equivalence of index types.
* `SiegelUpperHalfSpace.comap_reindex_integral`: reindexing preserves `Sp(2g, ℤ)`.
* `SiegelUpperHalfSpace.isArithmetic_comap_reindex`: the transported group is arithmetic.
* `SiegelUpperHalfSpace.siegelPhiIter_eq_of_tendsto`: `Φ^j(G)(τ)` is the limit of `G(diag(τ, it·1))`
  for a Siegel modular form `G`.
* `SiegelUpperHalfSpace.siegelPhiIter_klingenEisensteinSeries`: `Φ^{n-r}(E_{n,r}(f)) = f`.

## References

* H. Klingen, *Zum Darstellungssatz für Siegelsche Modulformen*, Math. Z. 102 (1967), 30–43.
* H. Klingen, *Introductory lectures on Siegel modular forms*, Cambridge University Press, 1990.
-/

open Complex Filter Matrix Module Real SymplecticGroup Topology

namespace SiegelUpperHalfSpace

/-! ### The iterate -/

/-- The equivalence `(l ⊕ Fin j) ⊕ Unit ≃ l ⊕ Fin (j + 1)`, sending `()` to the last index `j`
(`SiegelUpperHalfSpace.finSumUnitEquiv`), along which the iterated Siegel `Φ` operator takes its
limits. -/
def sumFinSuccEquiv (l : Type*) (j : ℕ) : (l ⊕ Fin j) ⊕ Unit ≃ l ⊕ Fin (j + 1) :=
  (Equiv.sumAssoc l (Fin j) Unit).trans ((Equiv.refl l).sumCongr (finSumUnitEquiv j))

/-- The `j`-fold iterate `Φ^j` of the Siegel `Φ` operator (LMFDB `mf.siegel.phi`,
`mf.siegel.klingen_eisenstein_series`), from functions on `ℋ_{r+j}` indexed by `l ⊕ Fin j` to
functions on `ℋ_r` indexed by `l`: `Φ^{j+1}(F) = Φ^j(Φ(F ∘ e_j))` for
`e_j = SiegelUpperHalfSpace.sumFinSuccEquiv l j`, so that each `Φ` takes the limit in the last
diagonal entry, and `Φ^0(F) = F` through `l ⊕ Fin 0 ≃ l`. -/
noncomputable def siegelPhiIter {l : Type*} [Fintype l] {V : Type*} [AddCommGroup V] [Module ℂ V] :
    (j : ℕ) → (SiegelUpperHalfSpace (l ⊕ Fin j) → V) → SiegelUpperHalfSpace l → V
  | 0, F => F ∘ (reindex (Equiv.sumEmpty l (Fin 0))).symm
  | j + 1, F => siegelPhiIter j (siegelPhi (F ∘ reindex (sumFinSuccEquiv l j)))

/-- **`Φ¹` is the Siegel `Φ` operator**: `Φ¹(F) = Φ(F ∘ e)` for `F` on `ℋ_{r+1}` indexed by
`l ⊕ Fin 1`, where `e : l ⊕ Unit ≃ l ⊕ Fin 1` sends `()` to `0`. -/
lemma siegelPhiIter_one {l : Type*} [Fintype l] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : SiegelUpperHalfSpace (l ⊕ Fin 1) → V) :
    siegelPhiIter 1 F = siegelPhi (F ∘ reindex ((Equiv.refl l).sumCongr finOneEquiv.symm)) := by
  classical
  have h (τ : SiegelUpperHalfSpace l) (t : Set.Ioi (0 : ℝ)) : reindex (sumFinSuccEquiv l 0)
      (phiPoint ((reindex (Equiv.sumEmpty l (Fin 0))).symm τ) t) = reindex
      ((Equiv.refl l).sumCongr finOneEquiv.symm) (phiPoint τ t) := by
    ext (a | a) (b | b) <;> (try fin_cases a) <;> (try fin_cases b) <;> rfl
  funext τ
  simp [siegelPhiIter, siegelPhi, h]

/-- **The point `diag(diag(τ, it·1), it)` is `diag(τ, it·1)`** along
`(l ⊕ Fin j) ⊕ Unit ≃ l ⊕ Fin (j + 1)`. -/
lemma reindex_phiPoint_klingenPoint {l : Type*} [Fintype l] (j : ℕ) (τ : SiegelUpperHalfSpace l)
    (t : Set.Ioi (0 : ℝ)) :
    reindex (sumFinSuccEquiv l j) (phiPoint (klingenPoint τ t) t) = klingenPoint τ t := by
  ext a b
  rcases (sumFinSuccEquiv l j).surjective a with ⟨a, rfl⟩
  rcases (sumFinSuccEquiv l j).surjective b with ⟨b, rfl⟩
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
    simp [phiPoint, klingenPoint, sumFinSuccEquiv, diagonal_apply]

/-- The point `diag(τ, it·1)` of `ℋ_r` indexed by `l ⊕ Fin 0` is `τ`. -/
private lemma klingenPoint_fin_zero {l : Type*} (τ : SiegelUpperHalfSpace l) (t : Set.Ioi (0 : ℝ)) :
    klingenPoint τ t = (reindex (Equiv.sumEmpty l (Fin 0))).symm τ := by
  refine (Equiv.eq_symm_apply _).mpr ?_
  ext a b
  simp [klingenPoint]

/-! ### Reindexing Siegel modular forms -/

/-- **Holomorphy is preserved by reindexing**: `F ∘ e` is holomorphic on `ℋ_g` indexed by `l` for
holomorphic `F` on `ℋ_g` indexed by `m` and `e : l ≃ m`, as the extension of `F ∘ e` is that of `F`
composed with the linear map `Z ↦ (Z_{e⁻¹(i), e⁻¹(j)})`. -/
lemma IsHolomorphic.comp_reindex {l m : Type*} [Fintype l] [Fintype m] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (e : l ≃ m) {F : SiegelUpperHalfSpace m → V} (hF : IsHolomorphic F) :
    IsHolomorphic (F ∘ reindex e) := by
  intro φ
  have hmaps : Set.MapsTo (fun (Z : l → l → ℂ) (i j : m) ↦ Z (e.symm i) (e.symm j))
      (symmetrizePreimage l) (symmetrizePreimage m) := fun Z hZ ↦
    (hZ : ((symmetrize Z).map im).PosDef).submatrix e.symm.injective
  refine ((hF φ).comp (by fun_prop : Differentiable ℂ fun (Z : l → l → ℂ) (i j : m) ↦
    Z (e.symm i) (e.symm j)).differentiableOn hmaps).congr fun Z hZ ↦ ?_
  rw [Function.comp_apply, extend_of_mem _ hZ, extend_of_mem _ (hmaps hZ)]
  rfl

variable {l m : Type*} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (e : l ≃ m) (j : ℕ) (τ : SiegelUpperHalfSpace l)

/-- **Siegel modular forms transported along an equivalence of index types**: for `e : l ≃ m` and a
Siegel modular form `F` of weight `ρ` and trivial character on a subgroup `Γ` of `Sp(2g, ℚ)` indexed
by `m ⊕ m`, `F ∘ e` is a Siegel modular form of weight `ρ ∘ e` on `e⁻¹(Γ)`, as reindexing commutes
with the slash operator. -/
lemma comp_reindex_mem_modularForms {ρ : Representation ℂ (GL m ℂ) V}
    {Γ : Subgroup (symplecticGroup m ℚ)} {F : SiegelUpperHalfSpace m → V}
    (hF : F ∈ modularForms ρ Γ 1) : F ∘ reindex e ∈ modularForms
    (ρ.comp (e.reindexGL ℂ).toMonoidHom) (Γ.comap (SymplecticGroup.reindex e).toMonoidHom) 1 := by
  refine (mem_modularForms_iff_slash _ _ _ 1).mpr ⟨hF.1.comp_reindex e, fun γ ↦ ?_⟩
  have h : slash ρ (SymplecticGroup.map (algebraMap ℚ ℝ) (SymplecticGroup.reindex e γ)) F = F := by
    simpa using ((mem_modularForms_iff_slash ρ F Γ 1).mp hF).2 ⟨_, γ.2⟩
  rw [slash_comp_reindex, ← map_reindex, h, MonoidHom.one_apply, Units.val_one, one_smul]

/-- **Reindexing preserves `Sp(2g, ℤ)`**: `e⁻¹(Sp(2g, ℤ)) = Sp(2g, ℤ)` for `e : l ≃ m`. -/
lemma comap_reindex_integral :
    (integral m).comap (SymplecticGroup.reindex e).toMonoidHom = integral l := by
  ext γ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨δ, -, hδ⟩
    refine ⟨(SymplecticGroup.reindex e).symm δ, trivial, (SymplecticGroup.reindex e).injective ?_⟩
    rwa [← map_reindex, MulEquiv.apply_symm_apply]
  · rcases h with ⟨δ, -, rfl⟩
    exact ⟨SymplecticGroup.reindex e δ, trivial, map_reindex _ _ _⟩

/-- **Reindexing preserves arithmeticity**: `e⁻¹(Γ)` is arithmetic for arithmetic `Γ`, as
`e⁻¹(Sp(2g, ℤ)) = Sp(2g, ℤ)` and preimages of commensurable subgroups are commensurable. -/
lemma isArithmetic_comap_reindex {Γ : Subgroup (symplecticGroup m ℚ)} (hΓ : IsArithmetic Γ) :
    IsArithmetic (Γ.comap (SymplecticGroup.reindex e).toMonoidHom) := by
  rw [IsArithmetic, ← comap_reindex_integral e]
  exact hΓ.comap _

/-! ### Exchanging the limits -/

/-- The absolute value of `e^{2πi tr(n diag(τ, it·1, it))}`:
`e^{-2π(tr(n' Im τ) + t(tr n'' + n_{**}))}`, where `n'` and `n''` are the diagonal blocks of `n`
indexed by `l` and `m`. -/
private lemma norm_fourierExp_phiPoint_klingenPoint
    {Γ : Subgroup (symplecticGroup ((l ⊕ m) ⊕ Unit) ℚ)} (n : dualLattice Γ) (t : Set.Ioi (0 : ℝ)) :
    ‖fourierExp n (phiPoint (klingenPoint τ t) t)‖ =
      rexp (-(2 * π * (∑ x, ∑ y, n.val (.inl (.inl x)) (.inl (.inl y)) * (τ.val y x).im +
        t * (∑ k, (n.val (.inl (.inr k)) (.inl (.inr k)) : ℝ) + n.val (.inr ()) (.inr ()))))) := by
  rw [fourierExp, Complex.norm_exp]
  congr 1
  simp [trace, Matrix.mul_apply, phiPoint, klingenPoint, diagonal_apply, ← Finset.sum_mul]
  ring1

variable [FiniteDimensional ℂ V] in
/-- The terms with `n_{**} ≠ 0` of the Fourier expansion of `f` tend to `0` along
`diag(τ, it·1, it)`: `f(diag(τ, it·1, it)) - Φ(f)(diag(τ, it·1))` tends to `0` as `t → ∞`, if the
Fourier coefficients of `f` vanish unless `n` is positive semidefinite, by dominated convergence. -/
private lemma tendsto_dual_sub_siegelPhiSeries {Γ : Subgroup (symplecticGroup ((l ⊕ m) ⊕ Unit) ℚ)}
    {f : SiegelUpperHalfSpace ((l ⊕ m) ⊕ Unit) → V} {a : dualLattice Γ → V} (φ : Dual ℂ V)
    (ha : HasSiegelFourierExpansion Γ f a) (hpsd : ∀ n, a n ≠ 0 → n.val.PosSemidef) : Tendsto
    (fun t ↦ φ (f (phiPoint (klingenPoint τ t) t)) - φ (siegelPhiSeries a (klingenPoint τ t))) atTop
    (𝓝 0) := by
  let d : Set.Ioi (0 : ℝ) → dualLattice Γ → ℂ := fun t n ↦
    if n.val (.inr ()) (.inr ()) = 0 then 0 else
      fourierExp n (phiPoint (klingenPoint τ t) t) * φ (a n)
  have hd (t : Set.Ioi (0 : ℝ)) : Summable (d t) :=
    (ha (phiPoint (klingenPoint τ t) t) φ).summable.norm.of_norm_bounded fun n ↦ by
      by_cases hn : n.val (.inr ()) (.inr ()) = 0
      · simp [d, hn]
        positivity
      · simp [d, hn]
  have hsum (t : Set.Ioi (0 : ℝ)) : φ (f (phiPoint (klingenPoint τ t) t)) -
      φ (siegelPhiSeries a (klingenPoint τ t)) = ∑' n, d t n := by
    have hs (n : dualLattice Γ) : siegelPhiTerm (fun n ↦ φ (a n)) (klingenPoint τ t).val n =
        fourierExp n (phiPoint (klingenPoint τ t) t) * φ (a n) - d t n := by
      by_cases hn : n.val (.inr ()) (.inr ()) = 0
      · simp [siegelPhiTerm, d, hn, fourierExp_phiPoint]
      · simp [siegelPhiTerm, d, hn]
    rw [dual_siegelPhiSeries _ φ ha hpsd, tsum_congr hs, (ha _ φ).summable.tsum_sub (hd t),
      (ha _ φ).tsum_eq, sub_sub_cancel]
  have hB (n : dualLattice Γ) (hn : n.val (.inr ()) (.inr ()) ≠ 0) (hc : φ (a n) ≠ 0) :
      0 < ∑ k, (n.val (.inl (.inr k)) (.inl (.inr k)) : ℝ) + n.val (.inr ()) (.inr ()) := by
    have hN : n.val.PosSemidef := hpsd n fun h ↦ hc (by rw [h, map_zero])
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ ↦ by exact_mod_cast hN.diag_nonneg)
      (by exact_mod_cast hN.diag_nonneg.lt_of_ne hn.symm)
  have hlim (n : dualLattice Γ) : Tendsto (fun t ↦ d t n) atTop (𝓝 0) := by
    by_cases hn : n.val (.inr ()) (.inr ()) = 0
    · simp [d, hn]
    by_cases hc : φ (a n) = 0
    · simp [d, hc]
    have h : Tendsto (fun t ↦ fourierExp n (phiPoint (klingenPoint τ t) t)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| (tendsto_rexp_mul (hB n hn hc)).congr fun t ↦
        (norm_fourierExp_phiPoint_klingenPoint τ n t).symm
    simpa [d, hn] using h.mul_const (φ (a n))
  have hbound : ∀ᶠ t in atTop, ∀ n, ‖d t n‖ ≤
      ‖fourierExp n (phiPoint (klingenPoint τ tOne) tOne) * φ (a n)‖ := by
    refine eventually_atTop.mpr ⟨tOne, fun t ht n ↦ ?_⟩
    by_cases hn : n.val (.inr ()) (.inr ()) = 0
    · simp [d, hn]
      positivity
    by_cases hc : φ (a n) = 0
    · simp [d, hc]
    simp only [d, hn, ↓reduceIte, norm_mul, norm_fourierExp_phiPoint_klingenPoint]
    exact mul_le_mul_of_nonneg_right (rexp_mul_le (hB n hn hc).le ht) (norm_nonneg _)
  simpa [hsum] using tendsto_tsum_of_dominated_convergence (ha _ φ).summable.norm hlim hbound

variable [FiniteDimensional ℂ V] in
/-- **`Φ^j(G)(τ)` is the limit of `G(diag(τ, it·1))`** (LMFDB `mf.siegel.phi`,
`mf.siegel.klingen_eisenstein_series`): for a Siegel modular form `G` of degree `r + j`, weight `ρ`
and trivial character on an arithmetic subgroup of `Sp(2(r + j), ℚ)`, with values in a
finite-dimensional space, `Φ^j(G) = F` as soon as `G(diag(τ, it·1))` tends to `F(τ)` as `t → ∞` for
every `τ ∈ ℋ_r`: the iterated limits are the joint one. For `j ≥ 2`,
`G(diag(τ, it·1)) - Φ(G ∘ e_{j-1})(diag(τ, it·1))` tends to `0`, as the Fourier coefficients of
`G ∘ e_{j-1}` vanish unless `n` is positive semidefinite (Koecher's principle), and `Φ(G ∘ e_{j-1})`
is a Siegel modular form of degree `r + j - 1` on an arithmetic subgroup, so induction applies. -/
lemma siegelPhiIter_eq_of_tendsto {ρ : Representation ℂ (GL (l ⊕ Fin j) ℂ) V}
    {Γ : Subgroup (symplecticGroup (l ⊕ Fin j) ℚ)} (hΓ : IsArithmetic Γ)
    {G : SiegelUpperHalfSpace (l ⊕ Fin j) → V} (hG : G ∈ modularForms ρ Γ 1)
    {F : SiegelUpperHalfSpace l → V}
    (h : ∀ τ (φ : Dual ℂ V), Tendsto (fun t ↦ φ (G (klingenPoint τ t))) atTop (𝓝 (φ (F τ)))) :
    siegelPhiIter j G = F := by
  induction j with
  | zero =>
    funext τ
    refine sub_eq_zero.mp <| (forall_dual_apply_eq_zero_iff ℂ _).mp fun φ ↦ ?_
    rw [map_sub, sub_eq_zero]
    refine tendsto_nhds_unique tendsto_const_nhds <| (h τ φ).congr fun t ↦ ?_
    rw [klingenPoint_fin_zero, siegelPhiIter, Function.comp_apply]
  | succ j ih =>
    rcases j with _ | j
    · have hΦ : HasSiegelPhi (G ∘ reindex (sumFinSuccEquiv l 0))
          (F ∘ reindex (Equiv.sumEmpty l (Fin 0))) := fun τ φ ↦ by
        refine (h (reindex (Equiv.sumEmpty l (Fin 0)) τ) φ).congr fun t ↦ ?_
        rw [Function.comp_apply, ← reindex_phiPoint_klingenPoint, klingenPoint_fin_zero,
          Equiv.symm_apply_apply]
      rw [siegelPhiIter, siegelPhiIter, siegelPhi_eq hΦ]
      funext τ
      simp
    rw [siegelPhiIter]
    have hG' : G ∘ reindex (sumFinSuccEquiv l (j + 1)) ∈ modularForms
        (ρ.comp ((sumFinSuccEquiv l (j + 1)).reindexGL ℂ).toMonoidHom)
        (Γ.comap (SymplecticGroup.reindex (sumFinSuccEquiv l (j + 1))).toMonoidHom) 1 :=
      comp_reindex_mem_modularForms _ hG
    have hΓ' :
        IsArithmetic (Γ.comap (SymplecticGroup.reindex (sumFinSuccEquiv l (j + 1))).toMonoidHom) :=
      isArithmetic_comap_reindex _ hΓ
    refine ih (isArithmetic_phiSubgroup hΓ') (siegelPhi_mem_modularForms _ hΓ' hG') fun τ φ ↦ ?_
    rcases exists_hasSiegelFourierExpansion _ hΓ' hG' with ⟨a, ha⟩
    have hpsd : ∀ n, a n ≠ 0 → n.val.PosSemidef :=
      koecherPrinciple _ hΓ' Fintype.one_lt_card _ hG' a ha
    rw [siegelPhi_eq_siegelPhiSeries ha hpsd]
    simpa [reindex_phiPoint_klingenPoint] using
      (h τ φ).sub <| tendsto_dual_sub_siegelPhiSeries τ φ ha hpsd

/-- **The `(n - r)`-fold iterate of the Siegel `Φ` operator sends Klingen's Eisenstein series
`E_{n,r}(f)` to `f`** (LMFDB `mf.siegel.klingen_eisenstein_series`), in every degree `n ≥ r`: for
even `k > n + r + 1` and a Siegel modular form `f` of weight `det^k` on `Sp(2r, ℤ)` with
`|f(W)| ≤ M det(Im W)^{-k/2}` on `ℋ_r`, `Φ^{n-r}(E_{n,r}(f)) = f`, with `ℋ_n` indexed by
`l ⊕ Fin (n - r)`. The series is a Siegel modular form of weight `det^k` on `Sp(2n, ℤ)` and tends to
`f(τ)` along `diag(τ, it·1)`, so `SiegelUpperHalfSpace.siegelPhiIter_eq_of_tendsto` applies. -/
lemma siegelPhiIter_klingenEisensteinSeries {k : ℤ} {f : SiegelUpperHalfSpace l → ℂ} {M : ℝ}
    (hk : Fintype.card (l ⊕ Fin j) + Fintype.card l + 1 < k) (hk' : Even k)
    (hf : f ∈ modularForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
      (integral l) 1) (hb : ∀ W, ‖f W‖ ≤ M * (W.val.map im).det ^ (-(k : ℝ) / 2)) :
    siegelPhiIter j (fun Z ↦ klingenEisensteinSeries Z k f) = f :=
  siegelPhiIter_eq_of_tendsto j (isArithmetic_integral _)
    (klingenEisensteinSeries_mem_modularForms hk hk' hf hb) fun τ φ ↦
      (φ.continuous_of_finiteDimensional.tendsto (f τ)).comp <|
        tendsto_klingenEisensteinSeries_klingenPoint hk hk' (fun β W ↦ by
          simpa [map_algebraMap_map_intCast] using
            hf.2 ⟨_, Subgroup.mem_map_of_mem _ (Subgroup.mem_top β)⟩ W) hb τ

end SiegelUpperHalfSpace
