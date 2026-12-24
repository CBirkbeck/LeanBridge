import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.Simple
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Coefficient
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension

/-!
# An abelian variety whose endomorphism algebra is a division algebra is simple

Let `A` be an abelian variety over a field `K` of characteristic zero whose rational endomorphism
algebra `End0 A = ℚ ⊗ End(A)` is a division algebra. Then `A` is simple in the sense of LMFDB
`ag.simple` (`LeanBridge.AbelianVariety.IsSimple`): it is not isogenous, in either direction, to a
product of abelian varieties of lower dimension. An isogeny becomes an isomorphism with rational
coefficients, so the endomorphism algebra of such a product would be a division algebra too. Up to
factors of dimension zero, the product is `B × C` with `B` and `C` of positive dimension, and the
projections onto `B` and `C`, followed by the inclusions, give two endomorphisms of `B × C` whose
composite is zero. Neither is zero with rational coefficients, since `End0 B` and `End0 C` are
nonzero in characteristic zero (`TauCeti.AlgebraicGeometry.AbelianVariety.nontrivial_end0`).

This is the converse of the first half of the fourth sentence of LMFDB `g2c.end_alg`: the cases
`ℚ` and the quadratic fields occur only for simple abelian surfaces. The other direction, that a
simple abelian variety has a division endomorphism algebra, needs Poincaré's complete
reducibility for this notion of simplicity. In characteristic `p > 0` the argument above needs
`End0 B` to be nonzero for every nonzero abelian variety `B`, which needs multiplication by `p` to
be an isogeny, a consequence of the theorem of the cube.

## Main results

* `LeanBridge.AbelianVariety.isSimple_of_isUnit_of_ne_zero` (LMFDB `g2c.end_alg`,
  `g2c.geom_end_alg`): over a field of characteristic zero, an abelian variety whose endomorphism
  algebra is a division algebra is simple.

## References

* J. S. Milne, *Abelian Varieties*, Chapter I, §10.
-/

open Algebra CategoryTheory TauCeti AlgebraicGeometry AbelianVariety

open scoped Hom

namespace LeanBridge.AbelianVariety

variable {K : Type*} [Field K] {A B C : AbelianVariety K}

variable [Nontrivial (End0 A)] in
private lemma not_isZero_of_nontrivial_end0 : ¬Limits.IsZero A := by
  intro h
  have h1 : (1 : A.End) = 0 := End.toHom_injective (h.eq_of_src _ _)
  have h2 : (1 : End0 A) = 0 := by
    rw [TensorProduct.one_def, h1, TensorProduct.tmul_zero]
  exact not_subsingleton (End0 A) (subsingleton_of_zero_eq_one h2.symm)

variable [CharZero K] in
private lemma not_forall_isUnit_of_iso (hB : B.dim ≠ 0) (hC : C.dim ≠ 0)
    (φ : (coefficientFunctor ℚ).obj A ≅ (coefficientFunctor ℚ).obj (B.prod C)) :
    ¬∀ x : End0 A, x ≠ 0 → IsUnit x := by
  intro hA
  let F : AbelianVariety K ⥤ WithCoefficients ℚ K := coefficientFunctor ℚ
  have key {D : AbelianVariety K} (hD : D.dim ≠ 0) {i : F.obj D ⟶ F.obj (B.prod C)}
      {p : F.obj (B.prod C) ⟶ F.obj D} (hip : i ≫ p = 𝟙 _) : φ.hom ≫ p ≫ i ≫ φ.inv ≠ 0 := by
    intro h
    have hpi : p ≫ i = 0 := by
      simpa using congrArg (φ.inv ≫ · ≫ φ.hom) h
    have h0 : 𝟙 (F.obj D) = 0 := by
      rw [← hip, ← Category.comp_id p, ← hip, reassoc_of% hpi, Limits.zero_comp, Limits.comp_zero]
    have : Nontrivial (End0 D) := nontrivial_end0 hD
    have h1 : (1 : End0 D) = 0 := by
      rw [← CoefficientHom.endEquiv_id D, ← coefficientFunctorHomLinearEquiv_id, h0, map_zero,
        map_zero]
    exact not_subsingleton (End0 D) (subsingleton_of_zero_eq_one h1.symm)
  have hB' : F.map (prod.lift (𝟙 B) 1) ≫ F.map (prod.fst B C) = 𝟙 _ := by
    rw [← F.map_comp, prod.lift_fst, F.map_id]
  have hC' : F.map (prod.lift 1 (𝟙 C)) ≫ F.map (prod.snd B C) = 𝟙 _ := by
    rw [← F.map_comp, prod.lift_snd, F.map_id]
  let a : F.obj A ⟶ F.obj A := φ.hom ≫ F.map (prod.fst B C) ≫ F.map (prod.lift (𝟙 B) 1) ≫ φ.inv
  have : IsIso a := by
    have hu : IsUnit ((F.obj A).endAlgEquiv (End.of a)) :=
      hA _ <| (map_ne_zero_iff _ (WithCoefficients.endAlgEquiv _).injective).mpr fun h ↦
        key hB hB' (congrArg End.asHom h)
    exact (isUnit_iff_isIso (End.of a)).mp ((isUnit_map_iff _ _).mp hu)
  refine key hC hC' <| (cancel_epi a).mp ?_
  have h : F.map (prod.lift (𝟙 B) 1) ≫ F.map (prod.snd B C) = 0 := by
    rw [← F.map_comp, prod.lift_snd]
    exact CoefficientHom.ofHom_one
  simp [a, reassoc_of% h]

variable [CharZero K] [Nontrivial (End0 A)] in
private lemma not_nonempty_iso_listProd (hA : ∀ x : End0 A, x ≠ 0 → IsUnit x) :
    ∀ l : List (AbelianVariety K), (∀ B ∈ l, B.dim < A.dim) → (listProd K l).dim = A.dim →
      ¬Nonempty ((coefficientFunctor ℚ).obj A ≅ (coefficientFunctor ℚ).obj (listProd K l))
  | [], _, h, _ =>
    not_isZero_of_nontrivial_end0 <| (isZero_iff_dim_eq_zero A).mpr <| h.symm.trans <| dim_trivial K
  | D :: l, hl, h, ⟨φ⟩ => by
    rw [listProd_cons, dim_prod] at h
    rcases eq_or_ne D.dim 0 with hD | hD
    · exact not_nonempty_iso_listProd hA l (fun B hB ↦ hl B (List.mem_cons_of_mem D hB))
        (by rwa [hD, zero_add] at h) ⟨φ ≪≫ (coefficientFunctor ℚ).mapIso
          { hom := prod.snd D (listProd K l)
            inv := prod.lift 1 (𝟙 _)
            hom_inv_id := prod.hom_ext (((isZero_iff_dim_eq_zero D).mpr hD).eq_of_tgt _ _) (by simp)
            inv_hom_id := prod.lift_snd 1 (𝟙 _) }⟩
    · refine not_forall_isUnit_of_iso hD (fun hl0 ↦ (hl D List.mem_cons_self).ne ?_) φ hA
      rwa [hl0, add_zero] at h

variable [CharZero K] [Nontrivial (End0 A)] in
/-- **An abelian variety whose endomorphism algebra is a division algebra is simple** (LMFDB
`g2c.end_alg`, `g2c.geom_end_alg`), over a field of characteristic zero: it is not isogenous, in
either direction, to a product of abelian varieties of lower dimension. In particular an abelian
surface over `ℚ` whose endomorphism algebra is `ℚ` or a quadratic field, one of the first three
cases of LMFDB `g2c.end_alg`, is simple. -/
lemma isSimple_of_isUnit_of_ne_zero (hA : ∀ x : End0 A, x ≠ 0 → IsUnit x) : IsSimple A := by
  refine ⟨not_isZero_of_nontrivial_end0, fun l hl ↦ ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩⟩
  · have : IsIso ((coefficientFunctor ℚ).map f) := hf.isIso_coefficientFunctor_map ℚ
    exact not_nonempty_iso_listProd hA l hl hf.dim_eq.symm ⟨asIso ((coefficientFunctor ℚ).map f)⟩
  · have : IsIso ((coefficientFunctor ℚ).map g) := hg.isIso_coefficientFunctor_map ℚ
    exact not_nonempty_iso_listProd hA l hl hg.dim_eq ⟨(asIso ((coefficientFunctor ℚ).map g)).symm⟩

end LeanBridge.AbelianVariety
