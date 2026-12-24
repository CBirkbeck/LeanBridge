import LeanBridge.ForMathlib.GroupTheory.SpecificGroups.OrthogonalHyperbolicPair
import LeanBridge.ForMathlib.GroupTheory.SpecificGroups.OrthogonalOrder
import LeanBridge.ForMathlib.LinearAlgebra.QuadraticForm.DicksonInvariant
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Action

/-!
# The orders of `O⁺(2m + 2, q)` and `O⁻(2m + 2, q)` for every `q`

Let `F` be a finite field with `q` elements, of any characteristic, and write `[0, 0]` for the
binary form `x₀ x₁`. The hyperbolic form `H_{m+1}` of dimension `2m + 2` is `[0, 0] ⊥ H_m`, and the
elliptic form `E_{m+1}` of dimension `2m + 4` is `[0, 0] ⊥ E_m`. For a form `Q'` on `W` with
nondegenerate polar form, `O([0, 0] ⊥ Q')` acts transitively on the hyperbolic pairs, so that its
order is `Z |W| |O(Q')|`, where `Z` is the number of nonzero zeros of `[0, 0] ⊥ Q'`; and counting
the zeros along the decomposition gives `Z` by induction on `m`. The induction starts at
`|O(H₀)| = 1` and `|O(E₀)| = |O(z² + z w + ζ w²)| = 2 (q + 1)`: for odd `q` this is the case `m = 0`
of `QuadraticForm.natCard_orthogonalGroup_ellipticForm_of_invertible_two`, and for even `q` the
orthogonal group acts transitively on the `q + 1` vectors where the anisotropic form takes the value
`1`, with stabiliser `{1, (x, y) ↦ (x + y, -y)}`.

This gives the orders of LMFDB `group.lie_type` for every `q`:
`|O⁺(2m + 2, q)| = 2 q^{m(m+1)} (q^{m+1} - 1) ∏_{i=1}^{m} (q^{2i} - 1)` and
`|O⁻(2m + 2, q)| = 2 q^{m(m+1)} (q^{m+1} + 1) ∏_{i=1}^{m} (q^{2i} - 1)`, the statements of
`QuadraticForm.natCard_orthogonalGroup_hyperbolicForm_of_invertible_two` and
`QuadraticForm.natCard_orthogonalGroup_ellipticForm_of_invertible_two` without their hypothesis
that `2` is invertible. So `O⁺(n, q) ≇ O⁻(n, q)` for every even `n ≥ 2` and every `q`, and so are
`SO⁺(n, q)` and `SO⁻(n, q)`: for even `q`, `SO = O` (`QuadraticForm.specialOrthogonalGroup_eq_orthogonalGroup`).

## Main definitions

* `QuadraticForm.binaryQuadraticFormIsometryEquivLinMulLin`: the coordinates identify `[0, 0]` on
  `F²` with the summand `x y` of the hyperbolic form.
* `QuadraticForm.binaryQuadraticFormProdHyperbolicFormIsometryEquiv`,
  `QuadraticForm.binaryQuadraticFormProdEllipticFormIsometryEquiv`: the isometries
  `[0, 0] ⊥ H_m ≅ H_{m+1}` and `[0, 0] ⊥ E_m ≅ E_{m+1}`.

## Main results

* `QuadraticForm.natCard_orthogonalGroup_anisotropicPlane`: `|O(z² + z w + ζ w²)| = 2 (q + 1)` for
  even `q`.
* `QuadraticForm.natCard_orthogonalGroup_hyperbolicForm`,
  `QuadraticForm.natCard_orthogonalGroup_ellipticForm` (LMFDB `group.lie_type`): the orders of
  `O⁺(2m + 2, q)` and `O⁻(2m + 2, q)` for every `q`.
* `QuadraticForm.isEmpty_orthogonalGroup_hyperbolicForm_mulEquiv_ellipticForm`,
  `QuadraticForm.isEmpty_specialOrthogonalGroup_hyperbolicForm_mulEquiv_ellipticForm` (LMFDB
  `group.lie_type`): `O⁺(n, q) ≇ O⁻(n, q)` and `SO⁺(n, q) ≇ SO⁻(n, q)` for every even `n ≥ 2` and
  every `q`.

## References

* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapter 11.
-/

open MulAction TauCeti QuadraticMap

namespace QuadraticForm

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  (m : ℕ)

variable (F) in
/-- The coordinates `(x₀, x₁)` identify `[0, 0] = x₀ x₁` on `F²` with the summand `x y` of
`QuadraticForm.hyperbolicForm`. -/
def binaryQuadraticFormIsometryEquivLinMulLin : (binaryQuadraticForm F 0 0).IsometryEquiv
    (linMulLin (LinearMap.fst F F F) (LinearMap.snd F F F)) where
  toLinearEquiv := LinearEquiv.finTwoArrow F F
  map_app' _ := by
    simp

/-- The hyperbolic form in dimension `2 m + 2` is `[0, 0] ⊥ H`, `H` the hyperbolic form in dimension
`2 m`. -/
def binaryQuadraticFormProdHyperbolicFormIsometryEquiv :
    ((binaryQuadraticForm F 0 0).prod (hyperbolicForm F m)).IsometryEquiv
      (hyperbolicForm F (m + 1)) :=
  ((binaryQuadraticFormIsometryEquivLinMulLin F).prod (.refl _)).trans
    (IsometryEquiv.consPi fun _ ↦ linMulLin (LinearMap.fst F F F) (LinearMap.snd F F F))

variable [Finite F] in
/-- The elliptic form in dimension `2 m + 4` is `[0, 0] ⊥ E`, `E` the elliptic form in dimension
`2 m + 2`. -/
noncomputable def binaryQuadraticFormProdEllipticFormIsometryEquiv :
    ((binaryQuadraticForm F 0 0).prod (ellipticForm F m)).IsometryEquiv (ellipticForm F (m + 1)) :=
  (IsometryEquiv.prodAssoc _ _ _).symm.trans
    ((binaryQuadraticFormProdHyperbolicFormIsometryEquiv m).prod (.refl _))

private lemma natCard_zeros_congr {Q : QuadraticForm F V} {Q' : QuadraticForm F W}
    (e : Q.IsometryEquiv Q') : Nat.card {v // Q v = 0} = Nat.card {w // Q' w = 0} :=
  Nat.card_congr (e.toLinearEquiv.toEquiv.subtypeEquiv fun _ ↦ by simp)

private lemma natCard_zeros_ne_zero_add_one [Finite V] (Q : QuadraticForm F V) :
    Nat.card {v // Q v = 0 ∧ v ≠ 0} + 1 = Nat.card {v // Q v = 0} := by
  have h : ({v | Q v = 0} \ {0}).ncard + 1 = {v | Q v = 0}.ncard :=
    Set.ncard_sdiff_singleton_add_one (map_zero Q)
  rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h

private lemma natCard_fun_fin_prod (X : Type*) :
    Nat.card (Fin m → X × X) = Nat.card X ^ (2 * m) := by
  simp [Nat.card_fun]
  ring1

variable (W) [Finite F] in
lemma natCard_zeros_binaryQuadraticForm_prod [Finite W] (Q' : QuadraticForm F W) :
    Nat.card {v // ((binaryQuadraticForm F 0 0).prod Q') v = 0} + Nat.card W =
      Nat.card F * (Nat.card W + Nat.card {w // Q' w = 0}) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let N (s : F) : ℕ := Nat.card {y : F × W // s * y.1 + Q' y.2 = 0}
  have hsum : Nat.card {v // ((binaryQuadraticForm F 0 0).prod Q') v = 0} = ∑ s, N s := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr ((Equiv.subtypeEquiv
      (((finTwoArrowEquiv F).prodCongr (Equiv.refl W)).trans (Equiv.prodAssoc F F W))
      fun _ ↦ by simp).trans
        (Equiv.subtypeProdEquivSigmaSubtype fun (s : F) (y : F × W) ↦ s * y.1 + Q' y.2 = 0))
  have hN0 : N 0 = Nat.card F * Nat.card {w // Q' w = 0} := by
    rw [← Nat.card_prod]
    exact Nat.card_congr
      { toFun y := (y.1.1, ⟨y.1.2, by simpa using y.2⟩)
        invFun y := ⟨(y.1, y.2.1), by simpa using y.2.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
  have hN (s : F) (hs : s ≠ 0) : N s = Nat.card W := Nat.card_congr
    { toFun y := y.1.2
      invFun w := ⟨(-Q' w / s, w), by
        field_simp
        ring1⟩
      left_inv y := Subtype.ext (Prod.ext (by
        field_simp
        linear_combination -y.2) rfl)
      right_inv _ := rfl }
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hN0,
    Finset.sum_congr rfl fun s hs ↦ hN s (Finset.ne_of_mem_erase hs), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card]
  have hq : 1 ≤ Nat.card F := Nat.card_pos
  zify [hq]
  ring1

lemma natCard_zeros_hyperbolicForm_zero : Nat.card {v // hyperbolicForm F 0 v = 0} = 1 := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ by simp [hyperbolicForm_apply])]
  exact Nat.card_unique

variable [Finite F] in
lemma natCard_zeros_hyperbolicForm_succ : (Nat.card {v // hyperbolicForm F (m + 1) v = 0} : ℤ) =
    Nat.card F ^ (2 * m + 1) + Nat.card F ^ (m + 1) - Nat.card F ^ m := by
  have h (k : ℕ) : (Nat.card {v // hyperbolicForm F (k + 1) v = 0} : ℤ) + Nat.card F ^ (2 * k) =
      Nat.card F * (Nat.card F ^ (2 * k) + Nat.card {v // hyperbolicForm F k v = 0}) := by
    rw [← Nat.cast_pow, ← natCard_fun_fin_prod k F,
      ← natCard_zeros_congr (binaryQuadraticFormProdHyperbolicFormIsometryEquiv k)]
    exact_mod_cast natCard_zeros_binaryQuadraticForm_prod _ (hyperbolicForm F k)
  induction m with
  | zero =>
    have h0 : (Nat.card {v // hyperbolicForm F 0 v = 0} : ℤ) = 1 := by
      exact_mod_cast natCard_zeros_hyperbolicForm_zero
    linear_combination h 0 + Nat.card F * h0
  | succ m ih => linear_combination h (m + 1) + Nat.card F * ih

lemma natCard_orthogonalGroup_hyperbolicForm_zero :
    Nat.card (orthogonalGroup (hyperbolicForm F 0)) = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun _ _ ↦ Subtype.ext <| LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _⟩, ⟨1⟩⟩

variable [Finite F] in
lemma natCard_orthogonalGroup_hyperbolicForm_succ :
    (Nat.card (orthogonalGroup (hyperbolicForm F (m + 1))) : ℤ) =
      (Nat.card {v // hyperbolicForm F (m + 1) v = 0} - 1) * Nat.card F ^ (2 * m) *
          Nat.card (orthogonalGroup (hyperbolicForm F m)) := by
  rw [← Nat.card_congr
    (binaryQuadraticFormProdHyperbolicFormIsometryEquiv m).orthogonalGroupCongr.toEquiv,
    natCard_orthogonalGroup_binaryQuadraticForm_prod (ker_polarBilin_hyperbolicForm F m),
    natCard_fun_fin_prod,
    ← natCard_zeros_congr (binaryQuadraticFormProdHyperbolicFormIsometryEquiv m),
    ← natCard_zeros_ne_zero_add_one]
  push_cast
  ring1

variable (F) [Finite F] in
/-- **The order of `O⁺(2m + 2, q)`** (LMFDB `group.lie_type`), for every finite field `F` with `q`
elements: `|O(hyperbolicForm F (m + 1))| = 2 q^(m(m+1)) (q^(m+1) - 1) ∏_{i=1}^{m} (q^(2i) - 1)`. -/
lemma natCard_orthogonalGroup_hyperbolicForm :
    (Nat.card (orthogonalGroup (hyperbolicForm F (m + 1))) : ℤ) = 2 * Nat.card F ^ (m * (m + 1)) *
        (Nat.card F ^ (m + 1) - 1) *
        ∏ i ∈ Finset.range m, ((Nat.card F : ℤ) ^ (2 * (i + 1)) - 1) := by
  induction m with
  | zero =>
    rw [natCard_orthogonalGroup_hyperbolicForm_succ, natCard_zeros_hyperbolicForm_succ,
      natCard_orthogonalGroup_hyperbolicForm_zero]
    simp
    ring1
  | succ m ih =>
    rw [natCard_orthogonalGroup_hyperbolicForm_succ, natCard_zeros_hyperbolicForm_succ, ih,
      Finset.prod_range_succ]
    ring1

variable (F) [Finite F] in
lemma ker_polarBilin_ellipticForm : (polarBilin (ellipticForm F m)).ker = ⊥ :=
  ker_polarBilin_prod (ker_polarBilin_hyperbolicForm F m) (ker_polarBilin_anisotropicPlane F)

variable [Finite F] in
private lemma natCard_zeros_anisotropicPlane : Nat.card {v // anisotropicPlane F v = 0} = 1 :=
  Nat.card_eq_one_iff_exists.mpr
    ⟨⟨0, by simp⟩, fun v ↦ Subtype.ext (anisotropic_anisotropicPlane F v.1 v.2)⟩

variable [Finite F] in
lemma natCard_zeros_ellipticForm : (Nat.card {v // ellipticForm F m v = 0} : ℤ) =
    Nat.card F ^ (2 * m + 1) - Nat.card F ^ (m + 1) + Nat.card F ^ m := by
  induction m with
  | zero =>
    rw [ellipticForm,
      natCard_zeros_congr (IsometryEquiv.uniqueProd (hyperbolicForm F 0) (anisotropicPlane F)),
      natCard_zeros_anisotropicPlane]
    simp
  | succ m ih =>
    have hW : Nat.card ((Fin m → F × F) × (F × F)) = Nat.card F ^ (2 * m + 2) := by
      rw [Nat.card_prod, natCard_fun_fin_prod, Nat.card_prod]
      ring1
    have h : (Nat.card {v // ellipticForm F (m + 1) v = 0} : ℤ) + Nat.card F ^ (2 * m + 2) =
        Nat.card F * (Nat.card F ^ (2 * m + 2) + Nat.card {v // ellipticForm F m v = 0}) := by
      rw [← Nat.cast_pow, ← hW,
        ← natCard_zeros_congr (binaryQuadraticFormProdEllipticFormIsometryEquiv m)]
      exact_mod_cast natCard_zeros_binaryQuadraticForm_prod _ (ellipticForm F m)
    linear_combination h + Nat.card F * ih

variable [Finite F] in
lemma natCard_orthogonalGroup_ellipticForm_succ :
    (Nat.card (orthogonalGroup (ellipticForm F (m + 1))) : ℤ) =
      (Nat.card {v // ellipticForm F (m + 1) v = 0} - 1) * Nat.card F ^ (2 * m + 2) *
          Nat.card (orthogonalGroup (ellipticForm F m)) := by
  rw [← Nat.card_congr
    (binaryQuadraticFormProdEllipticFormIsometryEquiv m).orthogonalGroupCongr.toEquiv,
    natCard_orthogonalGroup_binaryQuadraticForm_prod (ker_polarBilin_ellipticForm F m),
    ← natCard_zeros_congr (binaryQuadraticFormProdEllipticFormIsometryEquiv m),
    ← natCard_zeros_ne_zero_add_one, Nat.card_prod, natCard_fun_fin_prod, Nat.card_prod]
  push_cast
  ring1

variable [Finite F] in
private lemma one_sub_four_mul_anisotropicCoeff_ne_zero : 1 - 4 * anisotropicCoeff F ≠ 0 :=
  fun h ↦ sq_add_add_anisotropicCoeff_ne_zero F (-2 * anisotropicCoeff F) <| by
    linear_combination (-anisotropicCoeff F) * h

variable [Finite F] in
private lemma exists_smul_eq_of_anisotropicPlane_eq_one {v : F × F}
    (hv : anisotropicPlane F v = 1) :
    ∃ g : orthogonalGroup (anisotropicPlane F), g • ((1, 0) : F × F) = v := by
  let f : (F × F) →ₗ[F] F × F := v.1 • LinearMap.id + v.2 •
    ((-anisotropicCoeff F) • LinearMap.snd F F F).prod (LinearMap.fst F F F + LinearMap.snd F F F)
  have hf (w : F × F) : anisotropicPlane F (f w) = anisotropicPlane F w := by
    rw [← one_mul (anisotropicPlane F w), ← hv]
    simp [f, anisotropicPlane_apply]
    ring1
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun w hw ↦
    anisotropic_anisotropicPlane F w (by rw [← hf, hw, map_zero])
  refine ⟨⟨LinearEquiv.ofInjectiveEndo f hinj, hf⟩, ?_⟩
  simp [Subgroup.smul_def, f]

variable [Finite F] in
private lemma natCard_stabilizer_anisotropicPlane :
    Nat.card (stabilizer (orthogonalGroup (anisotropicPlane F)) ((1, 0) : F × F)) = 2 := by
  let t : (F × F) →ₗ[F] F × F :=
    (LinearMap.fst F F F + LinearMap.snd F F F).prod (-LinearMap.snd F F F)
  have ht (v : F × F) : anisotropicPlane F (t v) = anisotropicPlane F v := by
    simp [t, anisotropicPlane_apply]
    ring1
  rw [Nat.card_eq_two_iff]
  refine ⟨1, ⟨⟨.ofInvolutive t fun _ ↦ by simp [t], ht⟩, (by simp [t] : t (1, 0) = (1, 0))⟩,
    fun h ↦ ?_, ?_⟩
  · have h' : ((0, 1) : F × F) = t (0, 1) := congrArg (fun g : stabilizer
      (orthogonalGroup (anisotropicPlane F)) ((1, 0) : F × F) ↦ g.1.1 (0, 1)) h
    simp [t] at h'
  · refine Set.eq_univ_of_forall fun g ↦ ?_
    have h₁ : g.1.1 (1, 0) = (1, 0) := g.2
    have h₂ : anisotropicPlane F (g.1.1 (0, 1)) = anisotropicPlane F (0, 1) :=
      map_app_of_mem_orthogonalGroup g.1.2 (0, 1)
    have h₃ : anisotropicPlane F (g.1.1 ((1, 0) + (0, 1))) = anisotropicPlane F ((1, 0) + (0, 1)) :=
      map_app_of_mem_orthogonalGroup g.1.2 _
    rw [map_add, h₁] at h₃
    simp only [anisotropicPlane_apply, Prod.fst_add, Prod.snd_add] at h₂ h₃
    have hd : (g.1.1 (0, 1)).2 = 1 - 2 * (g.1.1 (0, 1)).1 := by linear_combination h₃ - h₂
    rw [hd] at h₂
    have hc : (g.1.1 (0, 1)).1 * (1 - (g.1.1 (0, 1)).1) = 0 :=
      (mul_left_inj' one_sub_four_mul_anisotropicCoeff_ne_zero).mp (by linear_combination h₂)
    rcases mul_eq_zero.mp hc with hc | hc
    · exact Or.inl (Subtype.ext (Subtype.ext (LinearEquiv.toLinearMap_injective (LinearMap.prod_ext
        (LinearMap.ext_ring h₁) (LinearMap.ext_ring
          (Prod.ext hc (by linear_combination hd - 2 * hc : (g.1.1 (0, 1)).2 = 1)))))))
    · exact Or.inr (Subtype.ext (Subtype.ext (LinearEquiv.toLinearMap_injective (LinearMap.prod_ext
        (LinearMap.ext_ring (h₁.trans (by simp [t] : ((1, 0) : F × F) = t (1, 0))))
        (LinearMap.ext_ring ((Prod.ext (by linear_combination -hc : (g.1.1 (0, 1)).1 = 1)
          (by linear_combination hd + 2 * hc : (g.1.1 (0, 1)).2 = -1)).trans
            (by simp [t] : ((1, -1) : F × F) = t (0, 1))))))))

variable [Finite F] [CharP F 2] in
private lemma natCard_anisotropicPlane_eq_one :
    Nat.card {v // anisotropicPlane F v = 1} = Nat.card F + 1 := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have hc (c : F) (hc₀ : c ≠ 0) :
      Nat.card {v // anisotropicPlane F v = c} = Nat.card {v // anisotropicPlane F v = 1} := by
    rcases isSquare_of_charTwo' c with ⟨s, rfl⟩
    have hs : s ≠ 0 := left_ne_zero_of_mul hc₀
    exact Nat.card_congr
      { toFun v := ⟨s⁻¹ • v.1, by
          rw [QuadraticMap.map_smul, v.2, smul_eq_mul]
          field_simp⟩
        invFun v := ⟨s • v.1, by rw [QuadraticMap.map_smul, v.2, smul_eq_mul, mul_one]⟩
        left_inv v := Subtype.ext (smul_inv_smul₀ hs v.1)
        right_inv v := Subtype.ext (inv_smul_smul₀ hs v.1) }
  have hsum : Nat.card (F × F) = ∑ c, Nat.card {v // anisotropicPlane F v = c} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv _).symm
  rw [Nat.card_prod, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), natCard_zeros_anisotropicPlane,
    Finset.sum_congr rfl fun c h ↦ hc c (Finset.ne_of_mem_erase h), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card] at hsum
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have h : ((Nat.card F : ℤ) - 1) * Nat.card {v // anisotropicPlane F v = 1} =
      ((Nat.card F : ℤ) - 1) * (Nat.card F + 1) := by
    zify [hq.le] at hsum
    linear_combination -hsum
  exact_mod_cast mul_left_cancel₀ (by omega) h

variable (F) [Finite F] [CharP F 2] in
/-- **`|O(z² + z w + ζ w²)| = 2 (q + 1)`** for a finite field `F` with `q` elements, `q` even. -/
lemma natCard_orthogonalGroup_anisotropicPlane :
    Nat.card (orthogonalGroup (anisotropicPlane F)) = 2 * (Nat.card F + 1) := by
  have h₀ : ((1, 0) : F × F) ∈ orthogonalLevelSet (anisotropicPlane F) 1 := by
    simp [anisotropicPlane_apply]
  have h : IsPretransitive (orthogonalGroup (anisotropicPlane F))
      (orthogonalLevelSet (anisotropicPlane F) 1) :=
    (isPretransitive_iff_base ⟨_, h₀⟩).mpr fun v ↦
      (exists_smul_eq_of_anisotropicPlane_eq_one v.2).imp fun _ hg ↦ Subtype.ext hg
  rw [← Subgroup.card_mul_index
    (stabilizer _ (⟨_, h₀⟩ : orthogonalLevelSet (anisotropicPlane F) 1)),
    index_stabilizer_of_transitive, SubMulAction.stabilizer_of_subMul,
    natCard_stabilizer_anisotropicPlane]
  exact congrArg (2 * ·) natCard_anisotropicPlane_eq_one

variable [Finite F] in
lemma natCard_orthogonalGroup_ellipticForm_zero :
    Nat.card (orthogonalGroup (ellipticForm F 0)) = 2 * (Nat.card F + 1) := by
  by_cases h2 : (2 : F) = 0
  · have : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    rw [ellipticForm, ← natCard_orthogonalGroup_anisotropicPlane F]
    exact Nat.card_congr (IsometryEquiv.uniqueProd _ _).orthogonalGroupCongr.toEquiv
  · let : Invertible (2 : F) := invertibleOfNonzero h2
    zify
    rw [natCard_orthogonalGroup_ellipticForm_of_invertible_two]
    simp

variable (F) [Finite F] in
/-- **The order of `O⁻(2m + 2, q)`** (LMFDB `group.lie_type`), for every finite field `F` with `q`
elements: `|O(ellipticForm F m)| = 2 q^(m(m+1)) (q^(m+1) + 1) ∏_{i=1}^{m} (q^(2i) - 1)`. -/
lemma natCard_orthogonalGroup_ellipticForm : (Nat.card (orthogonalGroup (ellipticForm F m)) : ℤ) =
    2 * Nat.card F ^ (m * (m + 1)) * (Nat.card F ^ (m + 1) + 1) *
        ∏ i ∈ Finset.range m, ((Nat.card F : ℤ) ^ (2 * (i + 1)) - 1) := by
  induction m with
  | zero =>
    rw [natCard_orthogonalGroup_ellipticForm_zero]
    simp
  | succ m ih =>
    rw [natCard_orthogonalGroup_ellipticForm_succ, natCard_zeros_ellipticForm, ih,
      Finset.prod_range_succ]
    ring1

variable (F) [Finite F] in
lemma natCard_orthogonalGroup_hyperbolicForm_ne_ellipticForm :
    Nat.card (orthogonalGroup (hyperbolicForm F (m + 1))) ≠
      Nat.card (orthogonalGroup (ellipticForm F m)) := by
  intro h
  have hq : (1 : ℤ) < Nat.card F := by exact_mod_cast Finite.one_lt_card
  have hP : ∏ i ∈ Finset.range m, ((Nat.card F : ℤ) ^ (2 * (i + 1)) - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ sub_ne_zero.mpr (one_lt_pow₀ hq (by omega)).ne'
  have h2 : 2 * (Nat.card F : ℤ) ^ (m * (m + 1)) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega))
  have h' : (Nat.card F : ℤ) ^ (m + 1) - 1 = Nat.card F ^ (m + 1) + 1 := by
    refine mul_left_cancel₀ h2 (mul_right_cancel₀ hP ?_)
    rw [← natCard_orthogonalGroup_hyperbolicForm, ← natCard_orthogonalGroup_ellipticForm, h]
  linarith

variable (F) [Finite F] in
/-- **`O⁺(n, q) ≇ O⁻(n, q)`** (LMFDB `group.lie_type`) for every even `n = 2 m + 2` and every `q`:
the orthogonal groups of the hyperbolic and the elliptic forms have different orders. -/
lemma isEmpty_orthogonalGroup_hyperbolicForm_mulEquiv_ellipticForm :
    IsEmpty (orthogonalGroup (hyperbolicForm F (m + 1)) ≃* orthogonalGroup (ellipticForm F m)) :=
  ⟨fun e ↦ natCard_orthogonalGroup_hyperbolicForm_ne_ellipticForm F m (Nat.card_congr e.toEquiv)⟩

variable (F) [Finite F] in
/-- **`SO⁺(n, q) ≇ SO⁻(n, q)`** (LMFDB `group.lie_type`) for every even `n = 2 m + 2` and every `q`:
for odd `q` the special orthogonal groups have index `2` in groups of different orders, and for even
`q` they are the whole orthogonal groups. -/
lemma isEmpty_specialOrthogonalGroup_hyperbolicForm_mulEquiv_ellipticForm :
    IsEmpty (specialOrthogonalGroup (hyperbolicForm F (m + 1)) ≃*
      specialOrthogonalGroup (ellipticForm F m)) := by
  by_cases h2 : (2 : F) = 0
  · have : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    rw [specialOrthogonalGroup_eq_orthogonalGroup (ker_polarBilin_hyperbolicForm F (m + 1)),
      specialOrthogonalGroup_eq_orthogonalGroup (ker_polarBilin_ellipticForm F m)]
    exact isEmpty_orthogonalGroup_hyperbolicForm_mulEquiv_ellipticForm F m
  · let : Invertible (2 : F) := invertibleOfNonzero h2
    exact isEmpty_specialOrthogonalGroup_hyperbolicForm_mulEquiv_ellipticForm_of_invertible_two F m

end QuadraticForm
