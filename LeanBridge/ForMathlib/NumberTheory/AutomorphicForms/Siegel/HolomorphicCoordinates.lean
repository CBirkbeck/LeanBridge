import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.HolomorphicOperations
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaRings
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.InvariantMeasure
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Holomorphic functions on the Siegel upper half-space in coordinates

The coordinates `τ_ij`, `i ≤ j`, of a point `τ`, indexed by `s(i, j) ∈ Sym2 l`
(`SiegelUpperHalfSpace.toCoords`), identify the Siegel upper half-space `ℋ_g` with an open subset of
`ℂ^{g(g + 1)/2}`. In this file the functions on `ℋ_g` are written in these coordinates. A function
is holomorphic (`SiegelUpperHalfSpace.IsHolomorphic`, a condition on its extension to square
matrices) exactly when it is complex differentiable in the coordinates. By Osgood's lemma it is then
analytic, so its partial derivatives are again holomorphic. The determinant of a matrix of
holomorphic functions is holomorphic as well.

## Main definitions

* `SiegelUpperHalfSpace.extendCoords`: a function on `ℋ_g` in the coordinates `τ_ij`, `i ≤ j`.

## Main results

* `SiegelUpperHalfSpace.isHolomorphic_iff_differentiableOn_coordSet`: a function is holomorphic
  exactly when it is complex differentiable in the coordinates.
* `SiegelUpperHalfSpace.IsHolomorphic.directionalDeriv_eq_fderiv`: the derivative in the direction
  of a symmetric matrix is the derivative in the coordinates.
* `SiegelUpperHalfSpace.IsHolomorphic.fderiv_extendCoords`,
  `SiegelUpperHalfSpace.IsHolomorphic.directionalDeriv`: the derivatives of a holomorphic function
  are holomorphic.
* `SiegelUpperHalfSpace.isHolomorphic_det`: the determinant of a matrix of holomorphic functions is
  holomorphic.
-/

open Matrix

namespace SiegelUpperHalfSpace

variable {l : Type*} {F : SiegelUpperHalfSpace l → ℂ} {h : Sym2 l → ℂ} (τ : SiegelUpperHalfSpace l)
    (E : Matrix l l ℂ) (Z : l → l → ℂ) (v : Sym2 l → ℂ)

variable (F h) in
/-- The function `F` on the Siegel upper half-space `ℋ_g` in the coordinates `h` given by the
entries `τ_ij`, `i ≤ j`, of `τ ∈ ℋ_g`, extended by `0` to all `h : Sym2 l → ℂ`. -/
noncomputable def extendCoords : ℂ :=
  extend F fun i j ↦ h s(i, j)

lemma symmetrize_eq_ofSymCoords : symmetrize Z = ofSymCoords (symCoords (of Z)) := by
  ext i j
  simp [symmetrize, ofSymCoords_apply, symCoords_mk]
  ring1

variable (h) in
lemma symmetrize_mk : symmetrize (fun i j ↦ h s(i, j)) = ofSymCoords h :=
  (symmetrize_eq_ofSymCoords _).trans <| congrArg ofSymCoords <| symCoords_ofSymCoords h

lemma mk_mem_symmetrizePreimage_iff :
    (fun i j ↦ h s(i, j)) ∈ symmetrizePreimage l ↔ h ∈ coordSet l := by
  rw [symmetrizePreimage, Set.mem_ofPred_eq, symmetrize_mk, coordSet, Set.mem_ofPred_eq]

/-- The extension of `F` to square matrices in terms of the coordinates of the symmetrisation. -/
lemma extend_eq_extendCoords : extend F Z = extendCoords F (symCoords (of Z)) := by
  have h : symmetrize Z = symmetrize fun i j ↦ symCoords (of Z) s(i, j) :=
    (symmetrize_eq_ofSymCoords Z).trans (symmetrize_mk _).symm
  unfold extendCoords extend
  congr! 3

lemma extendCoords_of_mem (hh : h ∈ coordSet l) : extendCoords F h = F (ofCoords h hh) :=
  (extend_of_mem F <| mk_mem_symmetrizePreimage_iff.2 hh).trans <| congrArg F <|
    SiegelUpperHalfSpace.ext <| symmetrize_mk h

lemma extendCoords_toCoords : extendCoords F τ.toCoords = F τ :=
  (extendCoords_of_mem τ.toCoords_mem_coordSet).trans <| congrArg F <|
    toCoords_injective <| toCoords_ofCoords _ _

variable [Fintype l] in
/-- **A function on the Siegel upper half-space is holomorphic exactly when it is complex
differentiable in the coordinates `τ_ij`, `i ≤ j`.** -/
lemma isHolomorphic_iff_differentiableOn_coordSet :
    IsHolomorphic F ↔ DifferentiableOn ℂ (extendCoords F) (coordSet l) := by
  rw [isHolomorphic_iff_differentiableOn]
  refine ⟨fun hF ↦ hF.comp (by fun_prop) fun _ hh ↦ mk_mem_symmetrizePreimage_iff.2 hh, fun hF ↦
    (hF.comp (differentiable_pi.2 fun s ↦ ?_).differentiableOn fun Z hZ ↦ ?_).congr fun Z _ ↦
      extend_eq_extendCoords Z⟩
  · induction s using Sym2.ind
    simp only [symCoords_mk, of_apply]
    fun_prop
  · rwa [symmetrizePreimage, Set.mem_ofPred_eq, symmetrize_eq_ofSymCoords] at hZ

variable [Fintype l] in
lemma IsHolomorphic.differentiableAt_extendCoords (hF : IsHolomorphic F) :
    DifferentiableAt ℂ (extendCoords F) τ.toCoords :=
  (isHolomorphic_iff_differentiableOn_coordSet.1 hF).differentiableAt <|
    isOpen_coordSet.mem_nhds τ.toCoords_mem_coordSet

variable [Fintype l] in
/-- **The partial derivatives of a holomorphic function on the Siegel upper half-space are
holomorphic**, by Osgood's lemma. -/
lemma IsHolomorphic.fderiv_extendCoords (hF : IsHolomorphic F) :
    IsHolomorphic fun τ ↦ fderiv ℂ (extendCoords F) τ.toCoords v := by
  have hF' : ContDiffOn ℂ 2 (extendCoords F) (coordSet l) :=
    (isHolomorphic_iff_differentiableOn_coordSet.1 hF).contDiffOn_of_finiteDimensional
      isOpen_coordSet
  exact isHolomorphic_iff_differentiableOn_coordSet.2 <| (((hF'.fderiv_of_isOpen (m := 1)
    isOpen_coordSet (by norm_num)).differentiableOn one_ne_zero).clm_apply
      (differentiableOn_const v)).congr fun _ hh ↦ by
        rw [extendCoords_of_mem hh, toCoords_ofCoords]

variable [Fintype l] in
/-- The derivative of a holomorphic function in the direction of a matrix `E` is its derivative in
the coordinates, in the direction of the coordinates of `E`. -/
lemma IsHolomorphic.directionalDeriv_eq_fderiv (hF : IsHolomorphic F) :
    directionalDeriv E F τ = fderiv ℂ (extendCoords F) τ.toCoords (symCoords E) := by
  rw [← (hF.differentiableAt_extendCoords τ).lineDeriv_eq_fderiv, directionalDeriv, lineDeriv]
  congr 1
  exact funext fun _ ↦ (extend_eq_extendCoords _).trans <| congrArg (extendCoords F) <|
    (map_add symCoords _ _).trans <| congrArg _ <| map_smul _ _ _

variable [Fintype l] in
/-- **The directional derivatives of a holomorphic function on the Siegel upper half-space are
holomorphic.** -/
lemma IsHolomorphic.directionalDeriv (hF : IsHolomorphic F) :
    IsHolomorphic (directionalDeriv E F) :=
  funext (hF.directionalDeriv_eq_fderiv · E) ▸ hF.fderiv_extendCoords (symCoords E)

variable [Fintype l] in
/-- **The determinant of a matrix of holomorphic functions on the Siegel upper half-space is
holomorphic.** -/
lemma isHolomorphic_det {n : Type*} [Fintype n] [DecidableEq n]
    {M : SiegelUpperHalfSpace l → Matrix n n ℂ} (hM : ∀ i j, IsHolomorphic fun τ ↦ M τ i j) :
    IsHolomorphic fun τ ↦ (M τ).det := by
  have h : Differentiable ℂ fun M : n → n → ℂ ↦ (of M).det := by
    simp only [det_apply, of_apply]
    fun_prop
  exact isHolomorphic_iff_differentiableOn_coordSet.2 <|
    (h.comp_differentiableOn <| differentiableOn_pi.2 fun i ↦ differentiableOn_pi.2 fun j ↦
      isHolomorphic_iff_differentiableOn_coordSet.1 (hM i j)).congr fun _ hh ↦ by
        simp only [Function.comp_apply, extendCoords_of_mem hh]
        rfl

end SiegelUpperHalfSpace
