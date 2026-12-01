import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferentialScalar
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel

/-!
# The endomorphism ring of an elliptic curve in characteristic zero

Let `W` be an elliptic curve over a field `F` of characteristic zero. The constant `c(f)` by which
an endomorphism `f` scales the invariant differential is an injective ring homomorphism
`End(W) → F` (`WeierstrassCurve.Affine.invariantDifferentialScalarHom_injective`), so `End(W)` is
commutative, and an endomorphism whose constant is rational is an integer, the constant being an
algebraic integer. If some endomorphism `w` is not an integer, then `End(W)` lies
in `ℚ + ℚ w`. Indeed, for an endomorphism `f` with trace `t`, the endomorphism `u = 2 f - t` is
anti-self-dual, so `u² = -deg u` is an integer; with `v = 2 w - t(w)`, the same holds for `v` and
`u + v`, so `2 u v = e` is an integer, and `4 deg v • f = 2 deg v t - e v` (Silverman III.9.4, the
argument of Tau Ceti's
`WeierstrassCurve.exists_zsmul_mem_adjoin_ofIsogeny_frobeniusIsogeny_of_isOrdinary` for ordinary
curves over finite fields). So `End(W)` is a finitely generated `ℤ`-module, free as it is
torsion-free in every characteristic (Tau Ceti's `IsDomain` and `CharZero` instances), of rank `2`
when some endomorphism is not an integer: then it is an order in an imaginary quadratic field.

Over a separably closed field of characteristic zero, an endomorphism `f` that kills the `n`-torsion
is `n` times an endomorphism: the kernel of `[n]` has `deg [n] = n²` points and lies in the kernel
of `f`, so `f` factors through `[n]` (Silverman III.4.11, Tau Ceti's
`TauCeti.Isogeny.existsUnique_comp_eq_iff_ker_le`). So `End(W)/n End(W)` acts faithfully on `E[n]`.

## Main results

* `WeierstrassCurve.Affine.mem_range_intCast_of_invariantDifferentialScalar_eq_ratCast`: an
  endomorphism scaling the invariant differential by a rational number is an integer.
* `WeierstrassCurve.Affine.four_mul_degree_zsmul_mem_span`: if `w` is an endomorphism, then
  `4 deg (2 w - t(w))` times every endomorphism lies in `ℤ + ℤ w`.
* `WeierstrassCurve.Affine.finrank_hom_eq_two`: the endomorphism ring has rank `2` over `ℤ` when
  some endomorphism is not an integer.
* `WeierstrassCurve.Affine.exists_eq_nsmul_of_forall_pointMap_eq_zero`: over a separably closed
  field of characteristic zero, an endomorphism killing `E[n]` is `n` times an endomorphism.
* The instances `IsMulCommutative (Hom W W)` and `Module.Finite ℤ (Hom W W)` in characteristic
  zero, which make `Hom W W` a free `ℤ`-module.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.11, III.6.2 and III.9.4.
-/

open TauCeti Isogeny

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] [CharZero F] {W : Affine F} [W.IsElliptic] (f w : Hom W W)

instance : IsMulCommutative (Hom W W) :=
  ⟨⟨fun f g ↦ invariantDifferentialScalarHom_injective W <| by rw [map_mul, map_mul, mul_comm]⟩⟩

/-- **An endomorphism scaling the invariant differential by a rational number is an integer**: the
constant `c(f)` is an algebraic integer, so a rational value of it is an integer `m`, and
`c(f) = c(m)` gives `f = m`. -/
lemma mem_range_intCast_of_invariantDifferentialScalar_eq_ratCast {q : ℚ}
    (h : invariantDifferentialScalar f = q) : f ∈ Set.range ((↑) : ℤ → Hom W W) := by
  have hq : q ∈ integralClosure ℤ ℚ := by
    rw [mem_integralClosure_iff, ← isIntegral_algebraMap_iff (B := F), eq_ratCast, ← h]
    exact invariantDifferentialScalar_mem_integralClosure f
  rcases IsIntegrallyClosed.isIntegral_iff.mp hq with ⟨m, rfl⟩
  refine ⟨m, invariantDifferentialScalarHom_injective W ?_⟩
  rw [map_intCast, invariantDifferentialScalarHom_apply, h, algebraMap_int_eq, eq_intCast,
    Rat.cast_intCast]

/-- **Four times the degree of `2 w - t(w)` multiplies every endomorphism into `ℤ + ℤ w`**
(Silverman III.9.4): for `u = 2 f - t(f)` and `v = 2 w - t(w)`, which are anti-self-dual, `u²`,
`v²` and `(u + v)²` are integers, hence so is `2 u v = e` (the endomorphism ring is commutative),
and multiplying by `v` gives `4 deg v • f = 2 deg v t(f) - e v`. -/
lemma four_mul_degree_zsmul_mem_span : (4 * ((2 • w -
    QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) w 1 • 1 : Hom W W).degree : ℤ)) • f ∈
      Submodule.span ℤ {1, w} := by
  set a : ℤ := QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) w 1
  set v : Hom W W := 2 • w - a • 1
  have hv : v.dual = -v := Hom.dual_two_nsmul_sub_polar_smul_one w
  set t : ℤ := QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1
  set u : Hom W W := 2 • f - t • 1 with hu_def
  have hu : u.dual = -u := Hom.dual_two_nsmul_sub_polar_smul_one f
  have h2 : (u + v) * (u + v) = -(((u + v).degree : ℤ) • 1) :=
    Hom.mul_self_eq_neg_degree_of_dual_eq_neg (by rw [Hom.dual_add, hu, hv, neg_add])
  rw [add_mul, mul_add, mul_add, IsMulCommutative.is_comm.comm v u,
    Hom.mul_self_eq_neg_degree_of_dual_eq_neg hu, Hom.mul_self_eq_neg_degree_of_dual_eq_neg hv]
    at h2
  set e : ℤ := u.degree + v.degree - (u + v).degree
  have he : 2 • (u * v) = e • 1 := by
    rw [two_nsmul, sub_smul, add_smul]
    linear_combination (norm := abel_nf) h2
  have key : (2 * (v.degree : ℤ)) • u = -(e • v) := by
    have h3 : 2 • (u * v) * v = e • 1 * v := congrArg (· * v) he
    simp only [smul_mul_assoc, mul_assoc, Hom.mul_self_eq_neg_degree_of_dual_eq_neg hv, mul_neg,
      mul_smul_comm, mul_one, one_mul] at h3
    rw [← h3, smul_neg, neg_neg, mul_smul, two_zsmul, two_nsmul]
  have hf : (4 * (v.degree : ℤ)) • f = (2 * v.degree * t) • 1 - e • v := by
    rw [sub_eq_add_neg, ← key, hu_def]
    module
  rw [hf]
  have h1 : (1 : Hom W W) ∈ Submodule.span ℤ {1, w} := Submodule.subset_span (by simp)
  have hw : w ∈ Submodule.span ℤ {1, w} := Submodule.subset_span (by simp)
  exact sub_mem (zsmul_mem h1 _) (zsmul_mem (sub_mem (nsmul_mem hw 2) (zsmul_mem h1 _)) _)

variable {w}

lemma two_nsmul_sub_polar_smul_one_ne_zero (hw : w ∉ Set.range ((↑) : ℤ → Hom W W)) :
    2 • w - QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) w 1 • 1 ≠ 0 := by
  intro h
  refine hw (mem_range_intCast_of_invariantDifferentialScalar_eq_ratCast w
    (q := QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) w 1 / 2) ?_)
  have h' : invariantDifferentialScalarHom W (2 • w -
      QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) w 1 • 1) = 0 := by
    rw [h, map_zero]
  rw [map_sub, map_nsmul, map_zsmul, map_one, invariantDifferentialScalarHom_apply] at h'
  push_cast
  linear_combination h' / 2

variable (w) in
/-- The injective `ℤ`-linear map `f ↦ N f` from the endomorphism ring into `ℤ + ℤ w`, for
`N = 4 deg (2 w - t(w))`. -/
noncomputable def zsmulSpanLinearMap : Hom W W →ₗ[ℤ] Submodule.span ℤ {(1 : Hom W W), w} :=
  ((4 * ((2 • w - QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) w 1 • 1 :
    Hom W W).degree : ℤ)) • LinearMap.id).codRestrict _ fun f ↦ four_mul_degree_zsmul_mem_span f w

lemma zsmulSpanLinearMap_injective (hw : w ∉ Set.range ((↑) : ℤ → Hom W W)) :
    Function.Injective (zsmulSpanLinearMap w) :=
  fun _ _ h ↦ smul_right_injective (Hom W W) (mul_ne_zero four_ne_zero <| Nat.cast_ne_zero.mpr <|
    (Hom.degree_eq_zero_iff _).not.mpr (two_nsmul_sub_polar_smul_one_ne_zero hw))
    (congrArg Subtype.val h)

instance : Module.Finite ℤ (Hom W W) := by
  by_cases h : ∀ f : Hom W W, f ∈ Set.range ((↑) : ℤ → Hom W W)
  · have : IsNoetherian ℤ (Hom W W) := isNoetherian_of_surjective (Algebra.linearMap ℤ (Hom W W))
      (LinearMap.range_eq_top.mpr fun f ↦ (h f).imp fun n hn ↦ by
        rw [Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast, hn])
    infer_instance
  · rcases not_forall.mp h with ⟨w, hw⟩
    have : IsNoetherian ℤ (Submodule.span ℤ {(1 : Hom W W), w}) :=
      isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.toFinite _))
    have : IsNoetherian ℤ (Hom W W) := isNoetherian_of_injective _ (zsmulSpanLinearMap_injective hw)
    infer_instance

/-- **The endomorphism ring has rank `2` over `ℤ` when some endomorphism `w` is not an integer**
(Silverman III.9.4): `1` and `w` are linearly independent, since a rational constant `c(w)` would
make `w` an integer, and `f ↦ 4 deg (2 w - t(w)) f` embeds the endomorphism ring in `ℤ + ℤ w`. -/
lemma finrank_hom_eq_two (hw : w ∉ Set.range ((↑) : ℤ → Hom W W)) :
    Module.finrank ℤ (Hom W W) = 2 := by
  refine le_antisymm ?_ ?_
  · refine (LinearMap.finrank_le_finrank_of_injective (zsmulSpanLinearMap_injective hw)).trans ?_
    rw [← Matrix.range_cons_cons_empty 1 w ![]]
    exact (finrank_range_le_card _).trans_eq (Fintype.card_fin 2)
  · have hli : LinearIndependent ℤ ![1, w] := by
      refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_
      have h :
          invariantDifferentialScalarHom W (s • 1 + t • w) = invariantDifferentialScalarHom W 0 :=
        congrArg _ hst
      rw [map_add, map_zsmul, map_zsmul, map_one, map_zero, invariantDifferentialScalarHom_apply,
        zsmul_eq_mul, zsmul_eq_mul, mul_one] at h
      by_cases ht : t = 0
      · subst ht
        exact ⟨by simpa using h, rfl⟩
      · refine absurd (mem_range_intCast_of_invariantDifferentialScalar_eq_ratCast w
          (q := -s / t) ?_) hw
        rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast,
          eq_div_iff (Int.cast_ne_zero.mpr ht)]
        linear_combination h
    simpa using hli.fintype_card_le_finrank

variable [IsSepClosed F] [DecidableEq F] {f} in
/-- **An endomorphism killing the `n`-torsion is `n` times an endomorphism**, over a separably
closed field of characteristic zero (Silverman III.4.11): the kernel of `[n]` has `deg [n]` points
and lies in the kernel of the endomorphism, which therefore factors through `[n]`. -/
lemma exists_eq_nsmul_of_forall_pointMap_eq_zero {n : ℕ} (hn : n ≠ 0)
    (hf : ∀ P : W.Point, n • P = 0 → f.pointMap P = 0) : ∃ g : Hom W W, f = n • g := by
  rcases Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨ψ, rfl⟩
  · exact ⟨0, (smul_zero _).symm⟩
  have hn' : ((n : ℤ) : F) ≠ 0 := by exact_mod_cast hn
  have hker : (mulByIntIsogeny W (psiFunctionField_ne_zero W hn')).ker ≤ ψ.ker := by
    intro P hP
    rw [mem_ker_mulByIntIsogeny_iff] at hP
    rw [← (Point.equivBaseChangeSelf W).apply_symm_apply P, mem_ker_iff_toPointHom_eq_zero,
      ← Hom.pointMap_ofIsogeny_eq_toPointHom]
    refine hf _ ?_
    rw [← natCast_zsmul, ← map_zsmul, hP, map_zero]
  rcases (existsUnique_comp_eq_iff_ker_le (card_ker_mulByIntIsogeny_eq_degree W hn') ψ).mpr hker
    with ⟨χ, hχ, -⟩
  refine ⟨Hom.ofIsogeny χ, ?_⟩
  rw [← hχ, ← Hom.ofIsogeny_comp_ofIsogeny, ofIsogeny_mulByIntIsogeny, Hom.comp_zsmul, Hom.comp_id,
    natCast_zsmul]

end WeierstrassCurve.Affine
