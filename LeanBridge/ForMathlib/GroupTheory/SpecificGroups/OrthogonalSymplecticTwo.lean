import LeanBridge.ForMathlib.GroupTheory.SpecificGroups.OmegaGroup
import TauCeti.LinearAlgebra.BilinearForm.Isometry.SymplecticGeneration
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Simple
import TauCeti.LinearAlgebra.QuadraticForm.CharTwo
import TauCeti.LinearAlgebra.SymplecticGroup.Card
import TauCeti.LinearAlgebra.SymplecticGroup.EvenSubset

/-!
# `Ω(2m + 1, q) = SO(2m + 1, q) ≅ Sp(2m, q)` for even `q`

Let `F` be a field of characteristic `2`, `H` the hyperbolic form `x₁ y₁ + ⋯ + x_m y_m` on
`W = (F × F)^m`, and `P = z² + H` the parabolic form on `F × W`. The polar form of `P` is that of
`H` on the second factor, a nondegenerate alternating form, so its radical is the line of `(1, 0)`,
on which `P` takes the values `z²`. Hence an isometry `g` of `P` fixes `(1, 0)` and maps `(z, w)` to
`(z + c(w), s(w))`, where `s` is an isometry of the polar form of `H`, and `g ↦ s` is an injective
homomorphism `O(P) → Sp(W)`. When `F` is perfect it is onto: `s` lifts to
`(z, w) ↦ (z + r(w), s(w))`, where `r(w)` is the square root of `H(w) + H(s(w))`, which is linear in
`w`. As `g` is block triangular, `det g = det s = 1`, so that `SO(P) = O(P)`. In the coordinates
`(x₁, …, x_m, y₁, …, y_m)` the polar form of `H` is the standard alternating form, which identifies
`SO(P)` with Mathlib's `Matrix.symplecticGroup (Fin m) F`.

LeanBridge reads the group `Ω(2m + 1, q)` of LMFDB `group.lie_type` and `group.omega` for even `q`
as `SO(P)`, and `PΩ(2m + 1, q)` as its quotient by the scalars
(`QuadraticForm.projectiveSpecialOrthogonalGroup`). Both have the order
`q^{m²} ∏_{i=1}^{m} (q^{2i} - 1)` of `Sp(2m, q)`, and both are simple for `m ≥ 1` and `(m, q)` other
than `(1, 2)` and `(2, 2)`, by Tau Ceti's simplicity of `PSp(2m, F)`: in characteristic `2` the
centre of `Sp(2m, F)` and the scalar subgroup of `SO(P)` are trivial. So is the centre of `SO(P)`,
so that the knowl's quotient by the centre is `SO(P)` as well. Neither exception is simple: at
`(1, 2)` the group has order `6` (it is `S₃`), and at `(2, 2)` it is isomorphic to `S₆` (Tau Ceti's
`TauCeti.EvenSubset.permMulEquivSymplecticGroup`).

## Main definitions

* `QuadraticForm.orthogonalGroupParabolicFormToIsometryGroup`: the homomorphism `O(P) → Sp(W)` in
  characteristic `2`.
* `QuadraticForm.orthogonalGroupParabolicFormEquiv`: `O(P) ≃* Sp(W)` over a perfect field of
  characteristic `2`.
* `QuadraticForm.specialOrthogonalGroupParabolicFormEquiv` (LMFDB `group.lie_type`):
  `Ω(2m + 1, q) = SO(2m + 1, q) ≃* Sp(2m, q)` for even `q`, over every perfect field of
  characteristic `2`.

## Main results

* `QuadraticForm.specialOrthogonalGroup_parabolicForm`: `SO(2m + 1, F) = O(2m + 1, F)` in
  characteristic `2`.
* `QuadraticForm.center_specialOrthogonalGroup_parabolicForm` (LMFDB `group.lie_type`): the centre
  of `Ω(2m + 1, q) = SO(2m + 1, q)` is trivial for even `q`.
* `QuadraticForm.isSimpleGroup_specialOrthogonalGroup_parabolicForm`,
  `QuadraticForm.isSimpleGroup_projectiveSpecialOrthogonalGroup_parabolicForm` (LMFDB
  `group.lie_type`): `Ω(2m + 1, q)` and `PΩ(2m + 1, q)` are simple for even `q`, `m ≥ 1` and
  `(m, q)` other than `(1, 2)` and `(2, 2)`.
* `QuadraticForm.natCard_specialOrthogonalGroup_parabolicForm` (LMFDB `group.lie_type`): the order
  of `Ω(2m + 1, q) = SO(2m + 1, q)` for even `q`.
* `QuadraticForm.not_isSimpleGroup_projectiveSpecialOrthogonalGroup_parabolicForm_one`,
  `QuadraticForm.not_isSimpleGroup_projectiveSpecialOrthogonalGroup_parabolicForm_two` (LMFDB
  `group.lie_type`): `PΩ(3, 2)` and `PΩ(5, 2)` are not simple.

## References

* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapter 11.
-/

open LinearMap Matrix Module TauCeti QuadraticMap

namespace QuadraticForm

variable {F : Type*} [Field F] [CharP F 2] (m : ℕ)
  {g : (F × (Fin m → F × F)) ≃ₗ[F] F × (Fin m → F × F)}

lemma polar_parabolicForm (x y : F × (Fin m → F × F)) :
    polar (parabolicForm F m) x y = polar (hyperbolicForm F m) x.2 y.2 := by
  have h : polar (QuadraticMap.sq : QuadraticMap F F F) x.1 y.1 = 0 := by
    rw [polar, sq_apply, sq_apply, sq_apply]
    linear_combination (x.1 * y.1) * (CharTwo.two_eq_zero : (2 : F) = 0)
  rw [parabolicForm, polar_prod, h, zero_add]

lemma apply_one_zero_of_mem_orthogonalGroup_parabolicForm
    (hg : g ∈ orthogonalGroup (parabolicForm F m)) : g (1, 0) = (1, 0) := by
  have h₂ : (g (1, 0)).2 = 0 := by
    have h : (g (1, 0)).2 ∈ ker (polarBilin (hyperbolicForm F m)) :=
      mem_ker.mpr <| LinearMap.ext fun w ↦ by
        simpa [polar_parabolicForm] using
          polar_apply_of_mem_orthogonalGroup hg (1, 0) (g.symm (0, w))
    rwa [ker_polarBilin_hyperbolicForm, Submodule.mem_bot] at h
  have h₁ : (g (1, 0)).1 * (g (1, 0)).1 = 1 * 1 := by
    simpa [parabolicForm, h₂] using map_app_of_mem_orthogonalGroup hg (1, 0)
  exact Prod.ext (CharTwo.mul_self_inj.mp h₁) h₂

lemma apply_eq_of_mem_orthogonalGroup_parabolicForm (hg : g ∈ orthogonalGroup (parabolicForm F m))
    (x : F × (Fin m → F × F)) : g x = (x.1 + (g (0, x.2)).1, (g (0, x.2)).2) := by
  have h : x = x.1 • (1, 0) + (0, x.2) := by
    ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul, apply_one_zero_of_mem_orthogonalGroup_parabolicForm m hg]
  ext <;> simp

lemma polar_snd_apply_of_mem_orthogonalGroup_parabolicForm
    (hg : g ∈ orthogonalGroup (parabolicForm F m)) (w w' : Fin m → F × F) :
    polar (hyperbolicForm F m) (g (0, w)).2 (g (0, w')).2 = polar (hyperbolicForm F m) w w' := by
  simpa [polar_parabolicForm] using polar_apply_of_mem_orthogonalGroup hg ((0 : F), w) (0, w')

private lemma isIsometry_snd_comp_comp_inr (hg : g ∈ orthogonalGroup (parabolicForm F m)) :
    BilinForm.IsIsometry (polarBilin (hyperbolicForm F m))
      (snd F F _ ∘ₗ g.toLinearMap ∘ₗ inr F F _) :=
  polar_snd_apply_of_mem_orthogonalGroup_parabolicForm m hg

private lemma nondegenerate_polarBilin_hyperbolicForm (K : Type*) [Field K] :
    (polarBilin (hyperbolicForm K m)).Nondegenerate :=
  (isRefl_polarBilin (hyperbolicForm K m)).nondegenerate_iff_separatingLeft.mpr
    (separatingLeft_iff_ker_eq_bot.mpr (ker_polarBilin_hyperbolicForm K m))

variable (F) in
/-- The action of `O(z² + H)` on the hyperbolic part in characteristic `2`, `H` the hyperbolic form
on `W = (F × F)^m`: an element `g` maps `(z, w)` to `(z + c w, s w)` for a linear form `c` and an
isometry `s` of the polar form of `H`, and `g ↦ s` is a homomorphism. -/
noncomputable def orthogonalGroupParabolicFormToIsometryGroup :
    orthogonalGroup (parabolicForm F m) →* (polarBilin (hyperbolicForm F m)).isometryGroup where
  toFun g := ⟨.ofBijective _ ((isIsometry_snd_comp_comp_inr m g.2).bijective
      (separatingLeft_iff_ker_eq_bot.mpr (ker_polarBilin_hyperbolicForm F m))),
    polar_snd_apply_of_mem_orthogonalGroup_parabolicForm m g.2⟩
  map_one' := Subtype.ext <| LinearEquiv.ext fun _ ↦ rfl
  map_mul' g h := Subtype.ext <| LinearEquiv.ext fun w ↦
    (congrArg Prod.snd (apply_eq_of_mem_orthogonalGroup_parabolicForm m g.2 (h.1 (0, w)))).trans rfl

lemma injective_orthogonalGroupParabolicFormToIsometryGroup :
    Function.Injective (orthogonalGroupParabolicFormToIsometryGroup F m) :=
  (injective_iff_map_eq_one _).mpr fun g hg ↦ Subtype.ext <| LinearEquiv.ext fun _ ↦ by
    have hs (w : Fin m → F × F) : (g.1 (0, w)).2 = w :=
      LinearEquiv.congr_fun (congrArg Subtype.val hg) w
    have hc (w : Fin m → F × F) : (g.1 (0, w)).1 = 0 := by
      simpa [parabolicForm, hs] using map_app_of_mem_orthogonalGroup g.2 ((0 : F), w)
    rw [apply_eq_of_mem_orthogonalGroup_parabolicForm m g.2, hc, hs, add_zero]
    rfl

variable [PerfectRing F 2] in
lemma surjective_orthogonalGroupParabolicFormToIsometryGroup :
    Function.Surjective (orthogonalGroupParabolicFormToIsometryGroup F m) := by
  intro s
  let r : (Fin m → F × F) →ₗ[F] F :=
    { toFun w := (frobeniusEquiv F 2).symm (hyperbolicForm F m w + hyperbolicForm F m (s.1 w))
      map_add' w w' := by
        have h : polar (hyperbolicForm F m) (s.1 w) (s.1 w') = polar (hyperbolicForm F m) w w' :=
          s.2 w w'
        rw [← map_add (frobeniusEquiv F 2).symm, map_add s.1,
          QuadraticMap.map_add (hyperbolicForm F m), QuadraticMap.map_add (hyperbolicForm F m), h]
        congr 1
        linear_combination polar (hyperbolicForm F m) w w' * (CharTwo.two_eq_zero : (2 : F) = 0)
      map_smul' a w := by
        rw [map_smul s.1, QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul,
          ← mul_add, map_mul, ← pow_two, frobeniusEquiv_symm_pow, RingHom.id_apply,
          smul_eq_mul] }
  have hr (w : Fin m → F × F) : r w ^ 2 = hyperbolicForm F m w + hyperbolicForm F m (s.1 w) :=
    frobeniusEquiv_symm_pow_p F 2 _
  let f : (F × (Fin m → F × F)) →ₗ[F] F × (Fin m → F × F) :=
    (fst F F _ + r ∘ₗ snd F F _).prod (s.1.toLinearMap ∘ₗ snd F F _)
  have hf (x : F × (Fin m → F × F)) : parabolicForm F m (f x) = parabolicForm F m x := by
    simp only [f, LinearMap.prod_apply, Function.prod_apply, LinearMap.coe_add, Pi.add_apply,
      coe_fst, coe_comp, Function.comp_apply, coe_snd, parabolicForm, QuadraticMap.prod_apply,
      sq_apply]
    rw [CharTwo.add_mul_self, ← pow_two (r x.2), hr]
    linear_combination hyperbolicForm F m (s.1 x.2) * (CharTwo.two_eq_zero : (2 : F) = 0)
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx ↦ by
    have h₂ : x.2 = 0 := s.1.map_eq_zero_iff.mp (congrArg Prod.snd hx : s.1 x.2 = 0)
    have h₁ : x.1 + r x.2 = 0 := congrArg Prod.fst hx
    rw [h₂, map_zero, add_zero] at h₁
    exact Prod.ext h₁ h₂
  exact ⟨⟨.ofInjectiveEndo f hinj, hf⟩, Subtype.ext <| LinearEquiv.ext fun _ ↦ rfl⟩

variable (F) [PerfectRing F 2] in
/-- **`O(z² + H) ≃* Sp(W)`** over a perfect field of characteristic `2`, `H` the hyperbolic form on
`W = (F × F)^m` and `Sp(W)` the isometry group of its polar form. -/
noncomputable def orthogonalGroupParabolicFormEquiv :
    orthogonalGroup (parabolicForm F m) ≃* (polarBilin (hyperbolicForm F m)).isometryGroup :=
  MulEquiv.ofBijective _ ⟨injective_orthogonalGroupParabolicFormToIsometryGroup m,
    surjective_orthogonalGroupParabolicFormToIsometryGroup m⟩

/-- **`SO(2m + 1, F) = O(2m + 1, F)` in characteristic `2`**: an isometry of `z² + H` is block
triangular, with diagonal blocks `1` and a symplectic isometry, of determinant `1`. -/
lemma specialOrthogonalGroup_parabolicForm :
    specialOrthogonalGroup (parabolicForm F m) = orthogonalGroup (parabolicForm F m) := by
  refine le_antisymm (specialOrthogonalGroup_le_orthogonalGroup _) fun g hg ↦
    mem_specialOrthogonalGroup_iff.mpr ⟨hg, Units.ext ?_⟩
  have h : (g : (F × (Fin m → F × F)) →ₗ[F] F × (Fin m → F × F)) = End.blockTriangular 1
      (snd F F _ ∘ₗ g.toLinearMap ∘ₗ inr F F _) (fst F F _ ∘ₗ g.toLinearMap ∘ₗ inr F F _) :=
    LinearMap.ext (apply_eq_of_mem_orthogonalGroup_parabolicForm m hg)
  rw [LinearEquiv.coe_det, h, End.det_blockTriangular, map_one, one_mul,
    (isIsometry_snd_comp_comp_inr m hg).det_eq_one_of_isAlt (isAlt_polarBilin (hyperbolicForm F m))
      (nondegenerate_polarBilin_hyperbolicForm m F), Units.val_one]

/-- The coordinates `(x₁, …, x_m, y₁, …, y_m)` of `(R × R)^m`. -/
private def hyperbolicCoordinates (R : Type*) [Semiring R] :
    (Fin m → R × R) ≃ₗ[R] Fin (m + m) → R where
  toFun x := Fin.append (fun i ↦ (x i).1) (fun i ↦ (x i).2)
  map_add' _ _ := funext fun i ↦ by induction i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
  map_smul' _ _ := funext fun i ↦ by induction i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
  invFun v i := (v (Fin.castAdd m i), v (Fin.natAdd m i))
  left_inv _ := funext fun _ ↦ by simp [-Fin.natAdd_eq_addNat]
  right_inv _ := Fin.append_castAdd_natAdd

private lemma polarBilin_hyperbolicForm_eq_dotProduct (x y : Fin m → F × F) :
    polarBilin (hyperbolicForm F m) x y =
      hyperbolicCoordinates m F x ⬝ᵥ (JFin m F *ᵥ hyperbolicCoordinates m F y) := by
  have h : polar (hyperbolicForm F m) x y = ∑ i, (x i).1 * (y i).2 + ∑ i, (x i).2 * (y i).1 := by
    rw [polar, hyperbolicForm_apply, hyperbolicForm_apply, hyperbolicForm_apply,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp
    ring1
  simp [h, hyperbolicCoordinates, dotProduct, mulVec, Fin.sum_univ_add, JFin, J, Matrix.one_apply,
    CharTwo.neg_eq, -Fin.natAdd_eq_addNat]

variable (F) [PerfectRing F 2] in
/-- **`Ω(2m + 1, q) = SO(2m + 1, q) ≃* Sp(2m, q)` for even `q`** (LMFDB `group.lie_type`), over
every perfect field `F` of characteristic `2`: `SO(z² + H) = O(z² + H)` is isomorphic to the
isometry group of the polar form of the hyperbolic form `H`, which is the standard alternating form
in the coordinates `(x₁, …, x_m, y₁, …, y_m)`. -/
noncomputable def specialOrthogonalGroupParabolicFormEquiv :
    specialOrthogonalGroup (parabolicForm F m) ≃* symplecticGroup (Fin m) F :=
  (MulEquiv.subgroupCongr (specialOrthogonalGroup_parabolicForm m)).trans <|
    (orthogonalGroupParabolicFormEquiv F m).trans <| (BilinForm.isometryGroupEquivGLSymplecticFin
      (polarBilin_hyperbolicForm_eq_dotProduct m)).trans <|
        (GLSymplecticFin.mulEquivGLSymplectic m F).trans (GLSymplectic.mulEquivSymplecticGroup _ F)

private lemma center_GLSymplecticFin_eq_bot : Subgroup.center (GLSymplecticFin m F) = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ by
    rcases (GLSymplecticFin.mem_center_iff g).mp hg with ⟨_, hgc, hc⟩
    rw [CharTwo.sq_inj.mp (hc.trans (one_pow 2).symm), map_one] at hgc
    exact Subtype.ext (Units.ext hgc)

variable [PerfectRing F 2] in
/-- **The centre of `Ω(2m + 1, q) = SO(2m + 1, q)` is trivial for even `q`** (LMFDB
`group.lie_type`), as is that of `Sp(2m, q)`, so that the knowl's `PΩ(2m + 1, q)`, the quotient by
the centre, is `Ω(2m + 1, q)` too; more generally over every perfect field of characteristic `2`. -/
lemma center_specialOrthogonalGroup_parabolicForm :
    Subgroup.center (specialOrthogonalGroup (parabolicForm F m)) = ⊥ := by
  let e : specialOrthogonalGroup (parabolicForm F m) ≃* GLSymplecticFin m F :=
    (specialOrthogonalGroupParabolicFormEquiv F m).trans <|
      (GLSymplectic.mulEquivSymplecticGroup _ F).symm.trans <|
        (GLSymplecticFin.mulEquivGLSymplectic m F).symm
  exact (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ e.map_eq_one_iff.mp <|
    (Subgroup.eq_bot_iff_forall _).mp (center_GLSymplecticFin_eq_bot m) _
      (MulEquivClass.apply_mem_center e hg)

variable [PerfectRing F 2] in
/-- **`Ω(2m + 1, q) = SO(2m + 1, q)` is simple for even `q`** (LMFDB `group.lie_type`), for `m ≥ 1`
and `(m, q)` other than `(1, 2)` and `(2, 2)`, and more generally over every perfect field of
characteristic `2`. -/
lemma isSimpleGroup_specialOrthogonalGroup_parabolicForm (hm : m ≠ 0)
    (hmq : 3 ≤ m ∨ Nat.card F ≠ 2) :
    IsSimpleGroup (specialOrthogonalGroup (parabolicForm F m)) := by
  refine ((specialOrthogonalGroupParabolicFormEquiv F m).trans <|
    (GLSymplectic.mulEquivSymplecticGroup _ F).symm.trans <|
      (GLSymplecticFin.mulEquivGLSymplectic m F).symm.trans <|
        ((QuotientGroup.quotientMulEquivOfEq (center_GLSymplecticFin_eq_bot m)).trans
          QuotientGroup.quotientBot).symm).isSimpleGroup_congr.mpr ?_
  rcases hmq with hm₃ | hq
  · exact GLSymplecticFin.isSimpleGroup_quotient_center_of_two_le (by omega) (Or.inl hm₃)
  · have ha : ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
      by_contra h
      push Not at h
      exact hq (Nat.card_eq_two_iff.mpr ⟨0, 1, zero_ne_one,
        Set.eq_univ_of_forall fun a ↦ (eq_or_ne a 0).imp id (h a)⟩)
    rcases ha with ⟨_, ha₀, ha₁⟩
    have : NeZero m := ⟨hm⟩
    exact GLSymplecticFin.isSimpleGroup_quotient_center_of_sq_ne_one ha₀
      fun h ↦ ha₁ (CharTwo.sq_inj.mp (h.trans (one_pow 2).symm))

lemma scalarSubgroup_subgroupOf_specialOrthogonalGroup_parabolicForm_eq_bot :
    (LinearEquiv.scalarSubgroup F (F × (Fin m → F × F))).subgroupOf
      (specialOrthogonalGroup (parabolicForm F m)) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_
  rw [Subgroup.mem_subgroupOf] at hg
  rcases hg with ⟨a, ha⟩
  have h : g.1 (1, 0) = (1, 0) := apply_one_zero_of_mem_orthogonalGroup_parabolicForm m
    (specialOrthogonalGroup_le_orthogonalGroup _ g.2)
  rw [← ha] at h
  have ha₁ : a = 1 := Units.ext (by simpa [Units.smul_def] using congrArg Prod.fst h)
  rw [ha₁, map_one] at ha
  exact Subtype.ext ha.symm

variable [PerfectRing F 2] in
/-- **`PΩ(2m + 1, q)` is simple for even `q`** (LMFDB `group.lie_type`), for `m ≥ 1` and `(m, q)`
other than `(1, 2)` and `(2, 2)`, and more generally over every perfect field of characteristic
`2`. -/
lemma isSimpleGroup_projectiveSpecialOrthogonalGroup_parabolicForm (hm : m ≠ 0)
    (hmq : 3 ≤ m ∨ Nat.card F ≠ 2) :
    IsSimpleGroup (projectiveSpecialOrthogonalGroup (parabolicForm F m)) :=
  ((QuotientGroup.quotientMulEquivOfEq
    (scalarSubgroup_subgroupOf_specialOrthogonalGroup_parabolicForm_eq_bot m)).trans
      QuotientGroup.quotientBot).isSimpleGroup_congr.mpr
    (isSimpleGroup_specialOrthogonalGroup_parabolicForm m hm hmq)

variable (F) [Finite F] in
/-- **The order of `Ω(2m + 1, q) = SO(2m + 1, q) = O(2m + 1, q)` for even `q`** (LMFDB
`group.lie_type`): it is the order `q^(m²) ∏_{i=1}^{m} (q^(2i) - 1)` of `Sp(2m, q)`. -/
lemma natCard_specialOrthogonalGroup_parabolicForm :
    Nat.card (specialOrthogonalGroup (parabolicForm F m)) =
      Nat.card F ^ (m ^ 2) * ∏ i ∈ Finset.range m, (Nat.card F ^ (2 * (i + 1)) - 1) := by
  rw [Nat.card_congr (specialOrthogonalGroupParabolicFormEquiv F m).toEquiv,
    card_symplecticGroup_field, Fintype.card_fin]

private lemma not_isSimpleGroup_of_natCard_eq_six {G : Type*} [Group G] (h : Nat.card G = 6) :
    ¬IsSimpleGroup G := by
  intro _
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  rcases exists_prime_orderOf_dvd_card' 3 ⟨2, h⟩ with ⟨x, hx⟩
  have hx₃ : Nat.card (Subgroup.zpowers x) = 3 := (Nat.card_zpowers x).trans hx
  have hi : (Subgroup.zpowers x).index = 2 := by
    have hc : 3 * (Subgroup.zpowers x).index = 6 := by
      rw [← hx₃, ← h, Subgroup.card_mul_index]
    omega
  rcases (Subgroup.normal_of_index_eq_two hi).eq_bot_or_eq_top with hx₁ | hx₁
  · simp [hx₁] at hx₃
  · simp [hx₁, h] at hx₃

variable (F) [Finite F] in
/-- **`PΩ(3, 2)` is not simple** (LMFDB `group.lie_type`): `PΩ(3, 2) ≅ SO(3, 2) ≅ Sp(2, 2)` has
order `6`, so that its subgroup of order `3` has index `2`. -/
lemma not_isSimpleGroup_projectiveSpecialOrthogonalGroup_parabolicForm_one (hF : Nat.card F = 2) :
    ¬IsSimpleGroup (projectiveSpecialOrthogonalGroup (parabolicForm F 1)) := by
  rw [((QuotientGroup.quotientMulEquivOfEq
    (scalarSubgroup_subgroupOf_specialOrthogonalGroup_parabolicForm_eq_bot 1)).trans
      QuotientGroup.quotientBot).isSimpleGroup_congr]
  exact not_isSimpleGroup_of_natCard_eq_six <| by
    rw [natCard_specialOrthogonalGroup_parabolicForm, hF]
    simp

/-- **`PΩ(5, 2)` is not simple** (LMFDB `group.lie_type`): `PΩ(5, 2) ≅ SO(5, 2) ≅ Sp(4, 2)` is
isomorphic to `S₆` (Tau Ceti's `TauCeti.EvenSubset.permMulEquivSymplecticGroup`), in which the
alternating group is a normal subgroup of index `2`. -/
lemma not_isSimpleGroup_projectiveSpecialOrthogonalGroup_parabolicForm_two :
    ¬IsSimpleGroup (projectiveSpecialOrthogonalGroup (parabolicForm (ZMod 2) 2)) := by
  rw [((QuotientGroup.quotientMulEquivOfEq
    (scalarSubgroup_subgroupOf_specialOrthogonalGroup_parabolicForm_eq_bot 2)).trans
      QuotientGroup.quotientBot).isSimpleGroup_congr,
    ((specialOrthogonalGroupParabolicFormEquiv (ZMod 2) 2).trans
      EvenSubset.permMulEquivSymplecticGroup.symm).isSimpleGroup_congr]
  intro h
  rcases h.eq_bot_or_eq_top_of_normal (alternatingGroup (Fin 6)) with h₁ | h₁
  · exact (Subgroup.nontrivial_iff_ne_bot _).mp inferInstance h₁
  · exact absurd (h₁ ▸ Subgroup.mem_top (Equiv.swap (0 : Fin 6) 1)) (by simp)

end QuadraticForm
