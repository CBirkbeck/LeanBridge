import LeanBridge.ForMathlib.LinearAlgebra.Lattice.IndefiniteUnimodular
import TauCeti.LinearAlgebra.IntegralLattice.CoordinatePower
import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.EvenUnimodular
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Decomposition

/-!
# The hyperbolic plane and indefinite even unimodular lattices

The hyperbolic plane `U` is the integral lattice with Gram matrix `!![0, 1; 1, 0]`, Tau Ceti's
`TauCeti.IntegralLattice.hyperbolicPlane` (LMFDB `lattice.hyperbolic_plane`); `U^r` is its
coordinate power `hyperbolicPlane.coordinatePower (Fin r)`, `E₈^s` is Tau Ceti's `e8PowLattice s`,
and `E₈(-1)^s` is its negative `-e8PowLattice s`.

Over a field `K` of characteristic not `2` the hyperbolic plane is the quadratic space
`QuadraticForm.gramHyperbolicPlane K` of the same Gram matrix, and Witt's decomposition writes
every nondegenerate quadratic space as an anisotropic space plus copies of it.

A hyperbolic pair `x, y` (`x · x = y · y = 0`, `x · y = 1`) of a lattice spans a copy of `U` that
splits off orthogonally. Every indefinite even unimodular lattice has one, so it is `U ⊕ L₁` with
`L₁` even unimodular. Two indefinite even unimodular lattices `L = U ⊕ L₁` and `T = U ⊕ T₁` of
the same signature are isometric: `L₁ ⊕ I_{1,1}` and `T₁ ⊕ I_{1,1}` are odd, indefinite and
unimodular with the same signature, hence isometric to the same `I_{p,q}`, and Milnor's
cancellation step turns `L₁ ⊕ I_{1,1} ≅ T₁ ⊕ I_{1,1}` into `L₁ ⊕ U ≅ T₁ ⊕ U`. Hence an indefinite
even unimodular lattice is `U^r ⊕ E₈^s` or `U^r ⊕ E₈(-1)^s`. For lattices in general the
decomposition into an anisotropic lattice and copies of `U` fails: `I_{1,1} = ⟨1⟩ ⊕ ⟨-1⟩` is
isotropic and odd.

Milnor's step: the even vectors of `E ⊕ I_{1,1}`, for `E` even unimodular, form a sublattice with
exactly two even unimodular overlattices, both isometric to `E ⊕ U`; in the coordinates `(s, t)`
of `I_{1,1}` they are given by `s - t ∈ 2ℤ` and by `s + t ∈ 2ℤ`. An isometry
`E ⊕ I_{1,1} ≅ E' ⊕ I_{1,1}` preserves the even vectors, so it carries the first overlattice of
`E ⊕ I_{1,1}` onto one of the two of `E' ⊕ I_{1,1}`.

## Main definitions

* `QuadraticForm.gramHyperbolicPlane`: the hyperbolic plane over a field.

## Main results

* `LeanBridge.nonempty_isometry_orthogonalSum_hyperbolicPlane`: Milnor's cancellation step.
* `LeanBridge.nonempty_isometry_of_isEven_of_isUnimodular_of_isIndefinite`: indefinite even
  unimodular lattices of the same signature are isometric.
* `LeanBridge.isEmpty_isometry_signedUnitLattice_orthogonalSum_coordinatePower`: `I_{1,1}` is not
  an anisotropic lattice plus copies of `U`.
* `TauCeti.IntegralLattice.IsUnimodular.nonempty_isometry_orthogonalSum_e8PowLattice` and
  `TauCeti.IntegralLattice.IsUnimodular.nonempty_isometry_orthogonalSum_neg_e8PowLattice`: an
  indefinite even unimodular lattice is `U^r ⊕ E₈^s` or `U^r ⊕ E₈(-1)^s`.
* `QuadraticForm.exists_equivalent_prod_pi_gramHyperbolicPlane`: Witt's decomposition with the
  hyperbolic plane.

## Implementation notes

The results stated with dot notation on Tau Ceti's predicate `IsUnimodular` are in Tau Ceti's
namespace `TauCeti.IntegralLattice`; the other lattice declarations are in `LeanBridge`.

## References

* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapter II, §4 and §5.
* J.-P. Serre, *A Course in Arithmetic*, Chapter V, §2.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Chapter I, §4.
-/

open LeanBridge LinearMap Module QuadraticMap TauCeti IntegralLattice

open scoped TensorProduct

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {L : IntegralLattice V} {M : IntegralLattice W} (φ : Isometry (L.orthogonalSum
    (signedUnitLattice 1 1)) (M.orthogonalSum (signedUnitLattice 1 1)))
  {m : V × ((Fin 1 → ℚ) × (Fin 1 → ℚ))}

namespace LeanBridge

/-! ### Splitting off a hyperbolic plane -/

private lemma isCompl_span_orthogonal {x y : L} (hx : L.integralForm x x = 0)
    (hxy : L.integralForm x y = 1) : IsCompl (Submodule.span ℤ (Set.range ![x, y]))
      (L.integralForm.orthogonal (Submodule.span ℤ (Set.range ![x, y]))) := by
  have hyx : L.integralForm y x = 1 := (L.isSymm_integralForm.eq y x).trans hxy
  have hspan (z : L) (hz : z ∈ Submodule.span ℤ (Set.range ![x, y])) :
      ∃ a b : ℤ, a • x + b • y = z := by
    rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hz with ⟨c, rfl⟩
    exact ⟨c 0, c 1, by simp⟩
  have hxS : x ∈ Submodule.span ℤ (Set.range ![x, y]) := Submodule.subset_span ⟨0, rfl⟩
  have hyS : y ∈ Submodule.span ℤ (Set.range ![x, y]) := Submodule.subset_span ⟨1, rfl⟩
  refine ⟨Submodule.disjoint_def.mpr fun z hz hz' ↦ ?_,
    codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun z ↦ Submodule.mem_sup.mpr ?_)⟩
  · rcases hspan z hz with ⟨a, b, rfl⟩
    rw [BilinForm.mem_orthogonal_iff] at hz'
    have h1 : L.integralForm x (a • x + b • y) = 0 := hz' x hxS
    have h2 : L.integralForm y (a • x + b • y) = 0 := hz' y hyS
    simp only [map_add, map_zsmul, smul_eq_mul, hx, hxy, hyx] at h1 h2
    have hb : b = 0 := by linarith
    subst hb
    have ha : a = 0 := by linarith
    simp [ha]
  · refine ⟨(L.integralForm y z - L.integralForm y y * L.integralForm x z) • x +
      L.integralForm x z • y, Submodule.add_mem _ (Submodule.smul_mem _ _ hxS)
        (Submodule.smul_mem _ _ hyS), z - ((L.integralForm y z - L.integralForm y y *
          L.integralForm x z) • x + L.integralForm x z • y), ?_, add_sub_cancel _ _⟩
    rw [BilinForm.mem_orthogonal_iff]
    intro n hn
    rcases hspan n hn with ⟨a, b, rfl⟩
    simp only [map_add, map_sub, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, hx, hxy, hyx]
    ring1

private lemma linearIndependent_pair {x y : L} (hx : L.integralForm x x = 0)
    (hxy : L.integralForm x y = 1) : LinearIndependent ℤ ![x, y] := by
  have hyx : L.integralForm y x = 1 := (L.isSymm_integralForm.eq y x).trans hxy
  refine LinearIndependent.pair_iff.mpr fun a b h ↦ ?_
  have h1 : L.integralForm x (a • x + b • y) = L.integralForm x 0 := congrArg _ h
  have h2 : L.integralForm y (a • x + b • y) = L.integralForm y 0 := congrArg _ h
  simp only [map_add, map_zsmul, smul_eq_mul, hx, hxy, hyx, map_zero] at h1 h2
  have hb : b = 0 := by linarith
  subst hb
  exact ⟨by linarith, rfl⟩

private lemma nonempty_isometry_hyperbolicPlane_orthogonalSum {x y : L}
    (hx : L.integralForm x x = 0) (hy : L.integralForm y y = 0) (hxy : L.integralForm x y = 1) :
    Nonempty (Isometry (hyperbolicPlane.orthogonalSum (ofIntegralForm
      (L.integralForm.restrict (L.integralForm.orthogonal (Submodule.span ℤ (Set.range ![x, y]))))
      (L.isSymm_integralForm.restrict _))) L) := by
  have hyx : L.integralForm y x = 1 := (L.isSymm_integralForm.eq y x).trans hxy
  let b : Basis (Fin 2) ℤ (ofIntegralForm
      (L.integralForm.restrict (Submodule.span ℤ (Set.range ![x, y])))
      (L.isSymm_integralForm.restrict _)) :=
    (Basis.span (linearIndependent_pair hx hxy)).map
      (ofIntegralForm.carrierEquiv _ (L.isSymm_integralForm.restrict _))
  have hb :
      hyperbolicPlane.gramMatrix hyperbolicPlaneBasis = (ofIntegralForm _ _).gramMatrix b := by
    rw [gramMatrix_hyperbolicPlaneBasis]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b, hx, hy, hxy, hyx]
  exact ⟨((Isometry.ofGramMatrixEq hyperbolicPlaneBasis b hb).orthogonalSum (Isometry.refl _)).trans
    (L.orthogonalSumIsometryOfIsCompl _ _ (isCompl_span_orthogonal hx hxy) le_rfl)⟩

private lemma exists_hyperbolic_pair (hLe : L.IsEven) (hLu : L.IsUnimodular) (hL : L.IsIndefinite) :
    ∃ x y : L, L.integralForm x x = 0 ∧ L.integralForm y y = 0 ∧ L.integralForm x y = 1 := by
  rcases hLu.exists_integralForm_eq_one_of_isIndefinite hL with ⟨x, y, hx, hxy⟩
  rcases hLe y with ⟨k, hk⟩
  rw [integralNorm_apply] at hk
  have hyx : L.integralForm y x = 1 := (L.isSymm_integralForm.eq y x).trans hxy
  refine ⟨x, y - k • x, hx, ?_, ?_⟩ <;>
    simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, hx, hxy, hyx, hk] <;>
    ring1

/-! ### Milnor's cancellation step -/

/-- The coordinates `s = a/2 + b` and `t = a/2 - b` on `I_{1,1} = ⟨1⟩ ⊕ ⟨-1⟩` of a vector with
coordinates `(a, b)` on the hyperbolic plane. -/
private noncomputable def hyperbolicCoordinates : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 1 → ℚ) × (Fin 1 → ℚ) where
  toFun z := (fun _ ↦ z 0 / 2 + z 1, fun _ ↦ z 0 / 2 - z 1)
  map_add' z z' := by
    refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_) <;> simp <;> ring1
  map_smul' c z := by
    refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_) <;> simp <;> ring1
  invFun w := ![w.1 0 + w.2 0, (w.1 0 - w.2 0) / 2]
  left_inv z := by
    funext i
    fin_cases i <;> simp
  right_inv w := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;> simp <;> ring1

private lemma hyperbolicCoordinates_symm_apply (w : (Fin 1 → ℚ) × (Fin 1 → ℚ)) :
    hyperbolicCoordinates.symm w = ![w.1 0 + w.2 0, (w.1 0 - w.2 0) / 2] :=
  rfl

variable (L) in
/-- The even unimodular overlattice of the even part of `L ⊕ I_{1,1}` given by `s - t ∈ 2ℤ`: the
lattice `L ⊕ U` placed in the ambient space of `L ⊕ I_{1,1}` by `hyperbolicCoordinates`. -/
private noncomputable def evenOverlattice : IntegralLattice (V × ((Fin 1 → ℚ) × (Fin 1 → ℚ))) :=
  (L.orthogonalSum hyperbolicPlane).transport
    ((LinearEquiv.refl ℚ V).prodCongr hyperbolicCoordinates)

variable (L) in
private lemma form_orthogonalSum_signedUnitLattice_apply (z z' : V × ((Fin 1 → ℚ) × (Fin 1 → ℚ))) :
    (L.orthogonalSum (signedUnitLattice 1 1)).form z z' = L.form z.1 z'.1 +
      (z.2.1 0 * z'.2.1 0 - z.2.2 0 * z'.2.2 0) := by
  simp [signedUnitLattice, sub_eq_add_neg]

variable (L) in
private lemma mem_orthogonalSum_signedUnitLattice_carrier_iff
    (z : V × ((Fin 1 → ℚ) × (Fin 1 → ℚ))) : z ∈ (L.orthogonalSum (signedUnitLattice 1 1)).carrier ↔
      z.1 ∈ L.carrier ∧ (∃ a : ℤ, (a : ℚ) = z.2.1 0) ∧ ∃ b : ℤ, (b : ℚ) = z.2.2 0 := by
  simp [signedUnitLattice]

variable (L) in
private lemma form_evenOverlattice :
    (evenOverlattice L).form = (L.orthogonalSum (signedUnitLattice 1 1)).form :=
  LinearMap.ext fun z ↦ LinearMap.ext fun z' ↦ by
    rw [form_orthogonalSum_signedUnitLattice_apply]
    simp [evenOverlattice, hyperbolicCoordinates_symm_apply]
    ring1

variable (L) in
private lemma mem_evenOverlattice_carrier_iff (z : V × ((Fin 1 → ℚ) × (Fin 1 → ℚ))) :
    z ∈ (evenOverlattice L).carrier ↔ z.1 ∈ L.carrier ∧ (∃ a : ℤ, (a : ℚ) = z.2.1 0 + z.2.2 0) ∧
      ∃ b : ℤ, (b : ℚ) = (z.2.1 0 - z.2.2 0) / 2 := by
  rw [evenOverlattice, transport_carrier, Submodule.mem_map_equiv, orthogonalSum_carrier,
    Submodule.mem_prod, mem_hyperbolicPlane_carrier_iff, Fin.forall_fin_two]
  simp [hyperbolicCoordinates_symm_apply]

private lemma isEven_evenOverlattice (hL : L.IsEven) : (evenOverlattice L).IsEven :=
  ((L.orthogonalSum hyperbolicPlane).transportIsometry _).isEven_iff.mp
    ((isEven_orthogonalSum_iff _ _).mpr ⟨hL, isEven_hyperbolicPlane⟩)

private lemma isUnimodular_evenOverlattice (hLu : L.IsUnimodular) :
    (evenOverlattice L).IsUnimodular := by
  refine ((L.orthogonalSum hyperbolicPlane).transportIsometry _).isUnimodular_iff.mp ?_
  rw [isUnimodular_iff_discriminant_eq_one, discriminant_orthogonalSum,
    (isUnimodular_iff_discriminant_eq_one L).mp hLu, hyperbolicPlane_discriminant]

private lemma mem_evenOverlattice_of_even (hL : L.IsEven) {z : V × ((Fin 1 → ℚ) × (Fin 1 → ℚ))}
    (hz : z ∈ (L.orthogonalSum (signedUnitLattice 1 1)).carrier)
    (hev : ∃ k : ℤ, (L.orthogonalSum (signedUnitLattice 1 1)).form z z = 2 * k) :
    z ∈ (evenOverlattice L).carrier := by
  rcases (mem_orthogonalSum_signedUnitLattice_carrier_iff L z).mp hz with ⟨h1, ⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases hev with ⟨k, hk⟩
  rcases hL.exists_norm_eq_two_mul ⟨z.1, h1⟩ with ⟨j, hj⟩
  rw [norm_apply] at hj
  rw [form_orthogonalSum_signedUnitLattice_apply, ← ha, ← hb, hj] at hk
  have hab : ((a : ℚ) - b) * (a + b) = (k - j) + (k - j) := by linear_combination hk
  rcases ((Int.even_mul.mp ⟨k - j, by exact_mod_cast hab⟩).elim id
    fun h ↦ Int.even_sub.mpr (Int.even_add.mp h) : Even (a - b)) with ⟨c, hc⟩
  have hc' : (a : ℚ) - b = c + c := by exact_mod_cast hc
  rw [mem_evenOverlattice_carrier_iff]
  refine ⟨h1, ⟨a + b, by push_cast [ha, hb]; ring1⟩, c, ?_⟩
  rw [← ha, ← hb]
  linear_combination -hc' / 2

private lemma form_apply_mem_one (hL : L.IsEven) (hm : m ∈ (evenOverlattice L).carrier)
    {n : W × ((Fin 1 → ℚ) × (Fin 1 → ℚ))}
    (hn : n ∈ (M.orthogonalSum (signedUnitLattice 1 1)).carrier)
    (hev : ∃ k : ℤ, (M.orthogonalSum (signedUnitLattice 1 1)).form n n = 2 * k) :
    (M.orthogonalSum (signedUnitLattice 1 1)).form (φ m) n ∈ (1 : Submodule ℤ ℚ) := by
  have hn' : φ.symm n ∈ (L.orthogonalSum (signedUnitLattice 1 1)).carrier :=
    (φ.symm.apply_mem_carrier_iff n).mpr hn
  have hev' : ∃ k : ℤ,
      (L.orthogonalSum (signedUnitLattice 1 1)).form (φ.symm n) (φ.symm n) = 2 * k := by
    rwa [← φ.map_app, φ.apply_symm_apply]
  have hmn : (evenOverlattice L).form m (φ.symm n) ∈ (1 : Submodule ℤ ℚ) :=
    (evenOverlattice L).form_mem_one ⟨m, hm⟩ ⟨_, mem_evenOverlattice_of_even hL hn' hev'⟩
  rwa [form_evenOverlattice, ← φ.map_app, φ.apply_symm_apply] at hmn

private lemma fst_apply_mem_carrier (hL : L.IsEven) (hM : M.IsEven) (hMu : M.IsUnimodular)
    (hm : m ∈ (evenOverlattice L).carrier) : (φ m).1 ∈ M.carrier := by
  rw [(isUnimodular_def M).mp hMu, BilinForm.mem_dualSubmodule]
  intro e he
  rcases hM.exists_norm_eq_two_mul ⟨e, he⟩ with ⟨j, hj⟩
  have h : (M.orthogonalSum (signedUnitLattice 1 1)).form (φ m) (e, 0) ∈ (1 : Submodule ℤ ℚ) :=
    form_apply_mem_one φ hL hm
      ((mem_orthogonalSum_signedUnitLattice_carrier_iff M _).mpr ⟨he, ⟨0, by simp⟩, ⟨0, by simp⟩⟩)
      ⟨j, by simpa [norm_apply] using hj⟩
  simpa using h

private lemma exists_intCast_eq_sub (hL : L.IsEven) (hm : m ∈ (evenOverlattice L).carrier) :
    ∃ a : ℤ, (a : ℚ) = (φ m).2.1 0 - (φ m).2.2 0 := by
  have h : (M.orthogonalSum (signedUnitLattice 1 1)).form (φ m) (0, (fun _ ↦ 1, fun _ ↦ 1)) ∈
      (1 : Submodule ℤ ℚ) :=
    form_apply_mem_one φ hL hm ((mem_orthogonalSum_signedUnitLattice_carrier_iff M _).mpr
      ⟨M.carrier.zero_mem, ⟨1, by simp⟩, ⟨1, by simp⟩⟩)
      ⟨0, by rw [form_orthogonalSum_signedUnitLattice_apply]; simp⟩
  rw [form_orthogonalSum_signedUnitLattice_apply] at h
  rcases Submodule.mem_one.mp h with ⟨a, ha⟩
  exact ⟨a, by simpa using ha⟩

private lemma exists_intCast_eq_add (hL : L.IsEven) (hm : m ∈ (evenOverlattice L).carrier) :
    ∃ b : ℤ, (b : ℚ) = (φ m).2.1 0 + (φ m).2.2 0 := by
  have h : (M.orthogonalSum (signedUnitLattice 1 1)).form (φ m) (0, (fun _ ↦ 1, fun _ ↦ -1)) ∈
      (1 : Submodule ℤ ℚ) :=
    form_apply_mem_one φ hL hm ((mem_orthogonalSum_signedUnitLattice_carrier_iff M _).mpr
      ⟨M.carrier.zero_mem, ⟨1, by simp⟩, ⟨-1, by simp⟩⟩)
      ⟨0, by rw [form_orthogonalSum_signedUnitLattice_apply]; simp⟩
  rw [form_orthogonalSum_signedUnitLattice_apply] at h
  rcases Submodule.mem_one.mp h with ⟨b, hb⟩
  exact ⟨b, by simpa using hb⟩

private lemma even_mul_of_intCast_eq (hL : L.IsEven) (hM : M.IsEven) (hMu : M.IsUnimodular)
    (hm : m ∈ (evenOverlattice L).carrier) {a b : ℤ} (ha : (a : ℚ) = (φ m).2.1 0 - (φ m).2.2 0)
    (hb : (b : ℚ) = (φ m).2.1 0 + (φ m).2.2 0) : Even (a * b) := by
  rcases (isEven_evenOverlattice hL).exists_norm_eq_two_mul ⟨m, hm⟩ with ⟨k, hk⟩
  rcases hM.exists_norm_eq_two_mul ⟨(φ m).1, fst_apply_mem_carrier φ hL hM hMu hm⟩ with ⟨j, hj⟩
  rw [norm_apply, form_evenOverlattice, ← φ.map_app, form_orthogonalSum_signedUnitLattice_apply]
    at hk
  rw [norm_apply] at hj
  have hab : ((a * b : ℤ) : ℚ) = ((k - j + (k - j) : ℤ) : ℚ) := by
    push_cast [ha, hb]
    linear_combination hk - hj
  exact ⟨k - j, by exact_mod_cast hab⟩

private lemma mem_evenOverlattice_iff_even {z : W × ((Fin 1 → ℚ) × (Fin 1 → ℚ))}
    (hz : z.1 ∈ M.carrier) {a b : ℤ} (ha : (a : ℚ) = z.2.1 0 - z.2.2 0)
    (hb : (b : ℚ) = z.2.1 0 + z.2.2 0) : z ∈ (evenOverlattice M).carrier ↔ Even a := by
  rw [mem_evenOverlattice_carrier_iff]
  refine ⟨fun ⟨_, _, c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨hz, ⟨b, hb⟩, c, ?_⟩⟩
  · have h : (a : ℚ) = c + c := by
      rw [ha, hc]
      ring1
    exact_mod_cast h
  · have h : (a : ℚ) = c + c := by exact_mod_cast hc
    rw [← ha, h]
    ring1

variable (M) in
/-- The isometry `(e, (s, t)) ↦ (e, (s, -t))` of `M ⊕ I_{1,1}`. -/
private noncomputable def negSnd :
    Isometry (M.orthogonalSum (signedUnitLattice 1 1)) (M.orthogonalSum (signedUnitLattice 1 1)) :=
  (Isometry.refl M).orthogonalSum ((Isometry.refl _).orthogonalSum (Isometry.neg _))

private lemma negSnd_apply (z : W × ((Fin 1 → ℚ) × (Fin 1 → ℚ))) :
    negSnd M z = (z.1, (z.2.1, -z.2.2)) :=
  rfl

private lemma forall_mem_or_forall_mem (hL : L.IsEven) (hM : M.IsEven) (hMu : M.IsUnimodular) :
    (∀ m ∈ (evenOverlattice L).carrier, φ m ∈ (evenOverlattice M).carrier) ∨
      ∀ m ∈ (evenOverlattice L).carrier, negSnd M (φ m) ∈ (evenOverlattice M).carrier := by
  by_contra h
  rw [not_or] at h
  rcases h with ⟨h₁, h₂⟩
  push Not at h₁ h₂
  rcases h₁ with ⟨m₁, hm₁, hn₁⟩
  rcases h₂ with ⟨m₂, hm₂, hn₂⟩
  rcases exists_intCast_eq_sub φ hL hm₁ with ⟨a₁, ha₁⟩
  rcases exists_intCast_eq_add φ hL hm₁ with ⟨b₁, hb₁⟩
  rcases exists_intCast_eq_sub φ hL hm₂ with ⟨a₂, ha₂⟩
  rcases exists_intCast_eq_add φ hL hm₂ with ⟨b₂, hb₂⟩
  have h₁₁ : Even (a₁ * b₁) := even_mul_of_intCast_eq φ hL hM hMu hm₁ ha₁ hb₁
  have h₂₂ : Even (a₂ * b₂) := even_mul_of_intCast_eq φ hL hM hMu hm₂ ha₂ hb₂
  have ha : ((a₁ + a₂ : ℤ) : ℚ) = (φ (m₁ + m₂)).2.1 0 - (φ (m₁ + m₂)).2.2 0 := by
    simp only [map_add, Prod.snd_add, Prod.fst_add, Pi.add_apply]
    push_cast [ha₁, ha₂]
    ring1
  have hb : ((b₁ + b₂ : ℤ) : ℚ) = (φ (m₁ + m₂)).2.1 0 + (φ (m₁ + m₂)).2.2 0 := by
    simp only [map_add, Prod.snd_add, Prod.fst_add, Pi.add_apply]
    push_cast [hb₁, hb₂]
    ring1
  have h₁₂ : Even ((a₁ + a₂) * (b₁ + b₂)) :=
    even_mul_of_intCast_eq φ hL hM hMu ((evenOverlattice L).carrier.add_mem hm₁ hm₂) ha hb
  have ha₁' : ¬Even a₁ := fun h ↦ hn₁ ((mem_evenOverlattice_iff_even
    (fst_apply_mem_carrier φ hL hM hMu hm₁) ha₁ hb₁).mpr h)
  have hb₂' : ¬Even b₂ := fun h ↦ hn₂ ((mem_evenOverlattice_iff_even (z := negSnd M (φ m₂))
    (a := b₂) (b := a₂) (fst_apply_mem_carrier φ hL hM hMu hm₂)
    (by simp [negSnd_apply, hb₂]) (by simp [negSnd_apply, ha₂, sub_eq_add_neg])).mpr h)
  simp only [Int.even_mul, Int.even_add] at h₁₁ h₂₂ h₁₂
  tauto

private lemma eq_of_isUnimodular_of_carrier_le {P Q : IntegralLattice W} (hP : P.IsUnimodular)
    (hform : P.form = Q.form) (hle : P.carrier ≤ Q.carrier) : P = Q := by
  refine IntegralLattice.ext (le_antisymm hle fun z hz ↦ ?_) hform
  rw [(isUnimodular_def P).mp hP, BilinForm.mem_dualSubmodule]
  intro y hy
  rw [hform]
  exact Q.le_dual hz y (hle hy)

/-- **Milnor's cancellation step.** For even unimodular lattices `L` and `M`, an isometry
`L ⊕ I_{1,1} ≅ M ⊕ I_{1,1}` gives an isometry `L ⊕ U ≅ M ⊕ U`. -/
lemma nonempty_isometry_orthogonalSum_hyperbolicPlane (hL : L.IsEven) (hLu : L.IsUnimodular)
    (hM : M.IsEven) (hMu : M.IsUnimodular) (ψ : Isometry (L.orthogonalSum (signedUnitLattice 1 1))
      (M.orthogonalSum (signedUnitLattice 1 1))) :
    Nonempty (Isometry (L.orthogonalSum hyperbolicPlane) (M.orthogonalSum hyperbolicPlane)) := by
  rcases (by
    rcases forall_mem_or_forall_mem ψ hL hM hMu with h | h
    · exact ⟨ψ, h⟩
    · exact ⟨ψ.trans (negSnd M), h⟩ : ∃ χ : Isometry (L.orthogonalSum (signedUnitLattice 1 1))
      (M.orthogonalSum (signedUnitLattice 1 1)),
      ∀ m ∈ (evenOverlattice L).carrier, χ m ∈ (evenOverlattice M).carrier) with ⟨χ, hχ⟩
  have heq : (evenOverlattice L).transport (χ : _ ≃ₗ[ℚ] _) = evenOverlattice M := by
    refine eq_of_isUnimodular_of_carrier_le
      (((evenOverlattice L).transportIsometry _).isUnimodular_iff.mp
        (isUnimodular_evenOverlattice hLu)) (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_) ?_
    · rw [transport_form, BilinForm.comp_apply, form_evenOverlattice, form_evenOverlattice,
        LinearEquiv.coe_toLinearMap, ← Isometry.coe_symm, ← χ.map_app, χ.apply_symm_apply,
        χ.apply_symm_apply]
    · rintro _ ⟨m, hm, rfl⟩
      exact hχ m hm
  exact ⟨(((L.orthogonalSum hyperbolicPlane).transportIsometry _).trans
    ((evenOverlattice L).transportIsometry _)).trans
    ((Isometry.ofEq heq).trans ((M.orthogonalSum hyperbolicPlane).transportIsometry _).symm)⟩

/-! ### Indefinite even unimodular lattices -/

private lemma nonempty_isometry_orthogonalSum_signedUnitLattice_one_one (hMu : M.IsUnimodular) :
    Nonempty (Isometry (M.orthogonalSum (signedUnitLattice 1 1))
      (signedUnitLattice (M.sigPos + 1) (M.sigNeg + 1))) := by
  have hI : (signedUnitLattice 1 1).signature = (1, 0, 1) := signature_signedUnitLattice 1 1
  simp only [Prod.ext_iff] at hI
  have hNu : (M.orthogonalSum (signedUnitLattice 1 1)).IsUnimodular := by
    rw [isUnimodular_iff_discriminant_eq_one, discriminant_orthogonalSum,
      (isUnimodular_iff_discriminant_eq_one M).mp hMu,
      (isUnimodular_iff_discriminant_eq_one _).mp (isUnimodular_signedUnitLattice 1 1)]
  have hNe : ¬(M.orthogonalSum (signedUnitLattice 1 1)).IsEven := by
    rw [isEven_orthogonalSum_iff, isEven_signedUnitLattice_iff]
    omega
  rcases hNu.nonempty_isometry_signedUnitLattice hNe
    ⟨by rw [sigPos_orthogonalSum, hI.1]; omega, by rw [sigNeg_orthogonalSum, hI.2.2]; omega⟩ with
    ⟨f⟩
  rcases nonempty_isometry_signedUnitLattice_of_eq
    (p := (M.orthogonalSum (signedUnitLattice 1 1)).sigPos) (p' := M.sigPos + 1)
    (q := (M.orthogonalSum (signedUnitLattice 1 1)).sigNeg) (q' := M.sigNeg + 1)
    (by rw [sigPos_orthogonalSum, hI.1]) (by rw [sigNeg_orthogonalSum, hI.2.2]) with ⟨c⟩
  exact ⟨f.trans c⟩

/-- **Indefinite even unimodular lattices are classified by their signature.** Two indefinite even
unimodular lattices of the same signature are isometric. -/
lemma nonempty_isometry_of_isEven_of_isUnimodular_of_isIndefinite (hL : L.IsEven)
    (hLu : L.IsUnimodular) (hLi : L.IsIndefinite) (hM : M.IsEven) (hMu : M.IsUnimodular)
    (hMi : M.IsIndefinite) (hsig : L.signature = M.signature) : Nonempty (Isometry L M) := by
  rcases exists_hyperbolic_pair hL hLu hLi with ⟨x, y, hx, hy, hxy⟩
  rcases nonempty_isometry_hyperbolicPlane_orthogonalSum hx hy hxy with ⟨eL⟩
  rcases exists_hyperbolic_pair hM hMu hMi with ⟨x', y', hx', hy', hxy'⟩
  rcases nonempty_isometry_hyperbolicPlane_orthogonalSum hx' hy' hxy' with ⟨eM⟩
  let L₁ : IntegralLattice
      (ℚ ⊗[ℤ] ↥(L.integralForm.orthogonal (Submodule.span ℤ (Set.range ![x, y])))) :=
    ofIntegralForm
      (L.integralForm.restrict (L.integralForm.orthogonal (Submodule.span ℤ (Set.range ![x, y]))))
      (L.isSymm_integralForm.restrict _)
  let M₁ : IntegralLattice
      (ℚ ⊗[ℤ] ↥(M.integralForm.orthogonal (Submodule.span ℤ (Set.range ![x', y'])))) :=
    ofIntegralForm
      (M.integralForm.restrict (M.integralForm.orthogonal (Submodule.span ℤ (Set.range ![x', y']))))
      (M.isSymm_integralForm.restrict _)
  have hL₁ : L₁.IsEven := ((isEven_orthogonalSum_iff _ _).mp (eL.isEven_iff.mpr hL)).2
  have hM₁ : M₁.IsEven := ((isEven_orthogonalSum_iff _ _).mp (eM.isEven_iff.mpr hM)).2
  have hL₁u : L₁.IsUnimodular :=
    isUnimodular_of_isometry_orthogonalSum isUnimodular_hyperbolicPlane eL hLu
  have hM₁u : M₁.IsUnimodular :=
    isUnimodular_of_isometry_orthogonalSum isUnimodular_hyperbolicPlane eM hMu
  have hsL : (hyperbolicPlane.orthogonalSum L₁).signature = L.signature := eL.signature_eq
  have hsM : (hyperbolicPlane.orthogonalSum M₁).signature = M.signature := eM.signature_eq
  have hU : hyperbolicPlane.signature = (1, 0, 1) := hyperbolicPlane_signature
  simp only [signature_orthogonalSum, Prod.ext_iff] at hsL hsM hsig hU
  -- `L₁ ⊕ I_{1,1}` and `M₁ ⊕ I_{1,1}` are both `I_{p,q}`.
  rcases nonempty_isometry_orthogonalSum_signedUnitLattice_one_one hL₁u with ⟨fL⟩
  rcases nonempty_isometry_orthogonalSum_signedUnitLattice_one_one hM₁u with ⟨fM⟩
  rcases nonempty_isometry_signedUnitLattice_of_eq (p := L₁.sigPos + 1) (p' := M₁.sigPos + 1)
    (q := L₁.sigNeg + 1) (q' := M₁.sigNeg + 1) (by omega) (by omega) with ⟨c⟩
  rcases nonempty_isometry_orthogonalSum_hyperbolicPlane hL₁ hL₁u hM₁ hM₁u
    ((fL.trans c).trans fM.symm) with ⟨ψ⟩
  exact ⟨(((eL.symm.trans (Isometry.orthogonalSumComm _ _)).trans ψ).trans
    (Isometry.orthogonalSumComm _ _)).trans eM⟩

private lemma map_carrier_consLinearEquiv_symm (r : ℕ) :
    (hyperbolicPlane.coordinatePower (Fin (r + 1))).carrier.map
      ((Fin.consLinearEquiv ℚ fun _ : Fin (r + 1) ↦ Fin 2 → ℚ).symm.restrictScalars ℤ).toLinearMap =
      (hyperbolicPlane.orthogonalSum (hyperbolicPlane.coordinatePower (Fin r))).carrier := by
  ext z
  rw [Submodule.mem_map_equiv, orthogonalSum_carrier, Submodule.mem_prod]
  simp [Fin.forall_fin_succ]

/-- `U^{r+1} ≅ U ⊕ U^r`, splitting off the first coordinate. -/
private noncomputable def hyperbolicPowerSuccIsometry (r : ℕ) : Isometry
    (hyperbolicPlane.coordinatePower (Fin (r + 1)))
    (hyperbolicPlane.orthogonalSum (hyperbolicPlane.coordinatePower (Fin r))) where
  toIsometryEquiv :=
    { toLinearEquiv := (Fin.consLinearEquiv ℚ fun _ : Fin (r + 1) ↦ Fin 2 → ℚ).symm
      map_app' x y := by
        simp [Fin.sum_univ_succ, Fin.tail] }
  map_carrier := map_carrier_consLinearEquiv_symm r

private lemma signature_hyperbolicPower (r : ℕ) :
    (hyperbolicPlane.coordinatePower (Fin r)).signature = (r, 0, r) := by
  induction r with
  | zero =>
    have h : (hyperbolicPlane.coordinatePower (Fin 0)).sigPos +
        (hyperbolicPlane.coordinatePower (Fin 0)).sigNull +
          (hyperbolicPlane.coordinatePower (Fin 0)).sigNeg = finrank ℚ (Fin 0 → Fin 2 → ℚ) :=
      (hyperbolicPlane.coordinatePower (Fin 0)).signature_sum_eq_finrank
    rw [finrank_zero_of_subsingleton] at h
    simp only [Prod.ext_iff]
    omega
  | succ r ih =>
    have hU : hyperbolicPlane.signature = (1, 0, 1) := hyperbolicPlane_signature
    rw [(hyperbolicPowerSuccIsometry r).signature_eq, signature_orthogonalSum]
    simp only [Prod.ext_iff] at hU ih ⊢
    omega

private lemma isUnimodular_hyperbolicPower (r : ℕ) :
    (hyperbolicPlane.coordinatePower (Fin r)).IsUnimodular := by
  induction r with
  | zero => exact (isUnimodular_def _).mpr (Subsingleton.elim _ _)
  | succ r ih =>
    rw [(hyperbolicPowerSuccIsometry r).isUnimodular_iff, isUnimodular_iff_discriminant_eq_one,
      discriminant_orthogonalSum, hyperbolicPlane_discriminant,
      (isUnimodular_iff_discriminant_eq_one _).mp ih]

/-- **The decomposition does not hold for lattices in general** (LMFDB
`lattice.hyperbolic_plane`). The nondegenerate indefinite lattice `I_{1,1} = ⟨1⟩ ⊕ ⟨-1⟩` is not
the orthogonal sum of an anisotropic lattice, for instance a definite one, and copies of the
hyperbolic plane: it is isotropic and odd, while `U` is even. -/
lemma isEmpty_isometry_signedUnitLattice_orthogonalSum_coordinatePower (hM : M.norm.Anisotropic)
    (k : ℕ) : IsEmpty (Isometry (signedUnitLattice 1 1)
      (M.orthogonalSum (hyperbolicPlane.coordinatePower (Fin k)))) := by
  refine ⟨fun e ↦ ?_⟩
  have hrank : finrank ℤ (signedUnitLattice 1 1) =
      finrank ℤ (M.orthogonalSum (hyperbolicPlane.coordinatePower (Fin k))) :=
    e.finrank_carrier_eq
  have hU : finrank ℤ hyperbolicPlane = 2 := by rw [finrank_carrier, finrank_fin_fun]
  rw [signedUnitLattice, finrank_orthogonalSum, finrank_neg, finrank_unitLattice, Fintype.card_fin,
    finrank_orthogonalSum, IntegralLattice.finrank_pi] at hrank
  simp only [hU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hrank
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · refine not_anisotropic_norm_signedUnitLattice one_ne_zero one_ne_zero
      ((Equivalent.anisotropic_iff ⟨e.normIsometryEquiv⟩).mpr fun z hz ↦ ?_)
    have h2 : z.2 = 0 := Subsingleton.elim _ _
    have h1 : z.1 = 0 := hM z.1 (by simpa [norm_apply] using hz)
    exact Prod.ext h1 h2
  · have : Subsingleton W := subsingleton_of_finrank_eq_zero (L := M) (by omega)
    have hMe : M.IsEven := fun x ↦ by
      have hx : x = 0 := Subtype.ext (Subsingleton.elim _ _)
      rw [hx, integralNorm_zero]
      exact Even.zero
    have hI : ¬(signedUnitLattice 1 1).IsEven := by
      rw [isEven_signedUnitLattice_iff]
      omega
    exact hI (e.isEven_iff.mpr ((isEven_orthogonalSum_iff _ _).mpr
      ⟨hMe, isEven_hyperbolicPlane.coordinatePower _⟩))

end LeanBridge

namespace TauCeti.IntegralLattice

/-- **Indefinite even unimodular lattices, `n₋ ≤ n₊`** (LMFDB `lattice.hyperbolic_plane`). An
indefinite even unimodular lattice of signature `(n₊, n₋)` with `n₋ ≤ n₊` is isometric to
`U^r ⊕ E₈^s` with `r = n₋` and `s = (n₊ - n₋) / 8`; by Milgram's theorem `8` divides `n₊ - n₋`. -/
lemma IsUnimodular.nonempty_isometry_orthogonalSum_e8PowLattice (hLu : L.IsUnimodular)
    (hLe : L.IsEven) (hL : L.IsIndefinite) (h : L.sigNeg ≤ L.sigPos) : Nonempty (Isometry L
      ((hyperbolicPlane.coordinatePower (Fin L.sigNeg)).orthogonalSum
        (e8PowLattice ((L.sigPos - L.sigNeg) / 8)))) := by
  have : L.IsNondegenerate := ⟨hLu.nondegenerate⟩
  have h8 : (8 : ℤ) ∣ L.sigPos - L.sigNeg := L.eight_dvd_sigPos_sub_sigNeg_of_isUnimodular hLe hLu
  have hU : (hyperbolicPlane.coordinatePower (Fin L.sigNeg)).signature = (L.sigNeg, 0, L.sigNeg) :=
    signature_hyperbolicPower L.sigNeg
  have hE : (e8PowLattice ((L.sigPos - L.sigNeg) / 8)).signature =
      (finrank ℤ (e8PowLattice ((L.sigPos - L.sigNeg) / 8)), 0, 0) :=
    (isPosDef_e8PowLattice _).signature_eq
  have hq : 0 < L.sigNeg := hL.2
  rw [finrank_e8PowLattice] at hE
  simp only [Prod.ext_iff] at hU hE
  refine nonempty_isometry_of_isEven_of_isUnimodular_of_isIndefinite hLe hLu hL
    ((isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlane.coordinatePower _,
      isEven_e8PowLattice _⟩) ?_ ?_ ?_
  · rw [isUnimodular_iff_discriminant_eq_one, discriminant_orthogonalSum,
      (isUnimodular_iff_discriminant_eq_one _).mp (isUnimodular_hyperbolicPower _),
      (isUnimodular_iff_discriminant_eq_one _).mp (isUnimodular_e8PowLattice _)]
  · exact ⟨by rw [sigPos_orthogonalSum]; omega, by rw [sigNeg_orthogonalSum]; omega⟩
  · simp only [signature_orthogonalSum, Prod.ext_iff, L.sigNull_eq_zero]
    omega

/-- **Indefinite even unimodular lattices, `n₊ ≤ n₋`** (LMFDB `lattice.hyperbolic_plane`). An
indefinite even unimodular lattice of signature `(n₊, n₋)` with `n₊ ≤ n₋` is isometric to
`U^r ⊕ E₈(-1)^s` with `r = n₊` and `s = (n₋ - n₊) / 8`, where `E₈(-1)^s` is `E₈^s` with its form
negated. -/
lemma IsUnimodular.nonempty_isometry_orthogonalSum_neg_e8PowLattice (hLu : L.IsUnimodular)
    (hLe : L.IsEven) (hL : L.IsIndefinite) (h : L.sigPos ≤ L.sigNeg) : Nonempty (Isometry L
      ((hyperbolicPlane.coordinatePower (Fin L.sigPos)).orthogonalSum
        (-e8PowLattice ((L.sigNeg - L.sigPos) / 8)))) := by
  have : L.IsNondegenerate := ⟨hLu.nondegenerate⟩
  have h8 : (8 : ℤ) ∣ L.sigPos - L.sigNeg := L.eight_dvd_sigPos_sub_sigNeg_of_isUnimodular hLe hLu
  have hU : (hyperbolicPlane.coordinatePower (Fin L.sigPos)).signature = (L.sigPos, 0, L.sigPos) :=
    signature_hyperbolicPower L.sigPos
  have hE : (e8PowLattice ((L.sigNeg - L.sigPos) / 8)).signature =
      (finrank ℤ (e8PowLattice ((L.sigNeg - L.sigPos) / 8)), 0, 0) :=
    (isPosDef_e8PowLattice _).signature_eq
  have hp : 0 < L.sigPos := hL.1
  rw [finrank_e8PowLattice] at hE
  simp only [Prod.ext_iff] at hU hE
  refine nonempty_isometry_of_isEven_of_isUnimodular_of_isIndefinite hLe hLu hL
    ((isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlane.coordinatePower _,
      (isEven_neg_iff _).mpr (isEven_e8PowLattice _)⟩) ?_ ?_ ?_
  · rw [isUnimodular_iff_discriminant_eq_one, discriminant_orthogonalSum, discriminant_neg,
      (isUnimodular_iff_discriminant_eq_one _).mp (isUnimodular_hyperbolicPower _),
      (isUnimodular_iff_discriminant_eq_one _).mp (isUnimodular_e8PowLattice _)]
  · exact ⟨by rw [sigPos_orthogonalSum]; omega, by rw [sigNeg_orthogonalSum, sigNeg_neg]; omega⟩
  · simp only [signature_orthogonalSum, Prod.ext_iff, L.sigNull_eq_zero, sigPos_neg, sigNull_neg,
      sigNeg_neg]
    omega

end TauCeti.IntegralLattice

/-! ### Quadratic spaces over a field -/

namespace QuadraticForm

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]

variable (K) in
/-- The hyperbolic plane over a field `K`: the quadratic space of the Gram matrix `!![0, 1; 1, 0]`
of the hyperbolic plane `U` (LMFDB `lattice.hyperbolic_plane`), with quadratic form
`x ↦ 2 x₀ x₁`. -/
noncomputable def gramHyperbolicPlane : QuadraticForm K (Fin 2 → K) :=
  (Matrix.toBilin' !![(0 : K), 1; 1, 0]).toQuadraticMap

private lemma gramHyperbolicPlane_apply (x : Fin 2 → K) :
    gramHyperbolicPlane K x = 2 * x 0 * x 1 := by
  simp [gramHyperbolicPlane, Matrix.toBilin'_apply]
  ring1

variable [Invertible (2 : K)] in
lemma equivalent_gramHyperbolicPlane :
    (gramHyperbolicPlane K).Equivalent (TauCeti.hyperbolicPlane K) := by
  have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible 2).ne_zero
  let e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
    { toFun := fun x ↦ ![x 0 + x 1 / 2, x 0 - x 1 / 2]
      map_add' := fun x y ↦ by
        funext i
        fin_cases i <;> simp <;> ring1
      map_smul' := fun c x ↦ by
        funext i
        fin_cases i <;> simp <;> ring1
      invFun := fun y ↦ ![(y 0 + y 1) / 2, y 0 - y 1]
      left_inv := fun x ↦ by
        funext i
        fin_cases i <;> simp
      right_inv := fun y ↦ by
        funext i
        fin_cases i <;> simp <;> field_simp <;> ring1 }
  have he (x : Fin 2 → K) : TauCeti.hyperbolicPlane K (e x) = gramHyperbolicPlane K x := by
    simp [e, gramHyperbolicPlane_apply]
    field_simp
    ring1
  exact ⟨{ toLinearEquiv := e, map_app' := he }⟩

private lemma equivalent_pi_succ (H : QuadraticForm K X) (r : ℕ) :
    (QuadraticMap.pi fun _ : Fin (r + 1) ↦ H).Equivalent
      (H.prod (QuadraticMap.pi fun _ : Fin r ↦ H)) :=
  ⟨{ toLinearEquiv := (Fin.consLinearEquiv K fun _ : Fin (r + 1) ↦ X).symm
     map_app' := fun x ↦ by simp [Fin.sum_univ_succ, Fin.tail] }⟩

variable [Invertible (2 : K)] in
private lemma equivalent_presentedForm_hyperbolicPresentation (r : ℕ) :
    (TauCeti.presentedForm (TauCeti.hyperbolicPresentation K r)).Equivalent
      (QuadraticMap.pi fun _ : Fin r ↦ gramHyperbolicPlane K) := by
  induction r with
  | zero =>
    rw [TauCeti.hyperbolicPresentation]
    exact ⟨{ toLinearEquiv := LinearEquiv.ofSubsingleton _ _
             map_app' := fun x ↦ by simp [Subsingleton.elim x 0] }⟩
  | succ r ih =>
    rw [TauCeti.hyperbolicPresentation]
    refine (TauCeti.equivalent_presentedForm_append_prod _ _).trans
      ((Equivalent.prod ?_ ih).trans (equivalent_pi_succ _ r).symm)
    rw [TauCeti.presentedForm_one_neg_one]
    exact equivalent_gramHyperbolicPlane.symm

/-- **Witt decomposition with the hyperbolic plane** (LMFDB `lattice.hyperbolic_plane`). Over a
field of characteristic not `2`, a nondegenerate quadratic space is isometric to the orthogonal
sum of an anisotropic quadratic space and some number of copies of the hyperbolic plane
`U ⊗ K`. -/
lemma exists_equivalent_prod_pi_gramHyperbolicPlane [Invertible (2 : K)] [FiniteDimensional K X]
    (Q : QuadraticForm K X) (hQ : Q.Nondegenerate) : ∃ (n m : ℕ) (A : QuadraticForm K (Fin n → K)),
      A.Anisotropic ∧ Q.Equivalent (A.prod (.pi fun _ : Fin m ↦ gramHyperbolicPlane K)) := by
  rcases Q.exists_equivalent_hyperbolicPresentation_prod hQ with ⟨p, hp, -, hQp⟩
  exact ⟨p.1, _, TauCeti.presentedForm p, hp, hQp.trans
    ((Equivalent.prod (equivalent_presentedForm_hyperbolicPresentation _)
      (Equivalent.refl _)).trans ⟨IsometryEquiv.prodComm _ _⟩)⟩

end QuadraticForm
