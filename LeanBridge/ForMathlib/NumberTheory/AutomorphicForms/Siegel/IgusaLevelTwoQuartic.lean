import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IgusaLevelTwoChiFiveSquare
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IgusaLevelTwoDimension
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Igusa's structure theorem on `Γ[2]`

This file proves Igusa's structure theorem on the principal congruence subgroup `Γ[2]` of `Sp(4, ℤ)`
(`SiegelUpperHalfSpace.IgusaLevelTwo.IgusaLevelTwoStructure`). The part proved here is the quartic
relation: the polynomials `P` in five variables with `P(x₁, …, x₅) = 0`, for the fourth powers
`x₁, …, x₅` of theta constants, are the multiples of one nonzero homogeneous quartic `f`, the Igusa
quartic, so that the ring of Siegel modular forms of even weight on `Γ[2]` is
`R^ev ≅ ℂ[x₁, …, x₅]/(f)`. The other parts are proved in earlier files: the modularity of the `xᵢ`
and of `χ₅ = ϑ₁ ⋯ ϑ₁₀`, the generation of `R^ev` by `x₁, …, x₅` and the decomposition
`R = R^ev ⊕ χ₅R^ev` by the induction along the diagonal `z = 0`, and the relation `χ₅² = -2¹⁴χ₁₀`.

The proof is by dimensions. The relations form an ideal `I`, and its homogeneous components are
relations, as forms of distinct weights on `Γ[2]` are independent. The homogeneous polynomials of
degree `d` form a space of dimension `C(d + 4, 4)`, which maps onto the forms of weight `2d`, a
space of dimension `C(d + 4, 4) - C(d, 4)`, so by rank–nullity the relations of degree `d` form a
space `I_d` of dimension `C(d, 4)`. In degree 4 it is a line, spanned by a nonzero quartic `f`. If
`d ≥ 4`, multiplication by `f` maps the polynomials of degree `d - 4`, a space of dimension
`C(d, 4)`, injectively into `I_d`, so `I_d` consists of the multiples of `f` of degree `d`; and
`I_d = 0` if `d < 4`. So `I = (f)`.

## Main results

* `SiegelUpperHalfSpace.IgusaLevelTwo.igusaLevelTwoStructure` (LMFDB `mf.siegel.family.gamma_2`):
  Igusa's structure theorem on `Γ[2]`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.exists_quartic` (LMFDB `mf.siegel.family.gamma_2`): the
  relations among `x₁, …, x₅` are the multiples of one nonzero homogeneous quartic.

## References

* J.-I. Igusa, *On Siegel modular forms of genus two (II)*, Amer. J. Math. 86 (1964), 392–412.
-/

open Module MvPolynomial

variable {f P : MvPolynomial (Fin 5) ℂ} {d : ℕ}

namespace SiegelUpperHalfSpace.IgusaLevelTwo

/-- The evaluation `P ↦ P(x₁, …, x₅)` of the polynomials in five variables at the forms `xᵢ`. -/
private noncomputable abbrev aevalX :
    MvPolynomial (Fin 5) ℂ →ₐ[ℂ] SiegelUpperHalfSpace (Fin 2) → ℂ :=
  aeval fun i : Fin 5 ↦ x (Fin.castLE (by norm_num) i)

variable (d) in
/-- The evaluation at `x₁, …, x₅` of the homogeneous polynomials of degree `d` in five variables. -/
private noncomputable abbrev aevalHom :
    homogeneousSubmodule (Fin 5) ℂ d →ₗ[ℂ] SiegelUpperHalfSpace (Fin 2) → ℂ :=
  aevalX.toLinearMap.domRestrict _

variable (d) in
/-- The homogeneous polynomials of degree `d` in five variables have dimension `C(d + 4, 4)`. -/
private lemma finrank_homogeneousSubmodule_fin_five :
    finrank ℂ (homogeneousSubmodule (Fin 5) ℂ d) = (d + 4).choose 4 := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq,
    show 5 + d - 1 = d + 4 by omega, Nat.choose_symm_add]

variable (d) in
/-- The relations of degree `d` among `x₁, …, x₅` form a space of dimension `C(d, 4)`, by
rank–nullity, as the homogeneous polynomials of degree `d` map onto the forms of weight `2d`. -/
private lemma finrank_ker_aevalHom : finrank ℂ (aevalHom d).ker = d.choose 4 := by
  rw [Nat.eq_sub_of_add_eq' (aevalHom d).finrank_range_add_finrank_ker, LinearMap.range_domRestrict,
    map_homogeneousSubmodule_aeval, finrank_scalarModularForms_two_mul,
    finrank_homogeneousSubmodule_fin_five, Nat.sub_sub_self (Nat.choose_le_choose 4 (by omega))]

variable (d) in
/-- The homogeneous components of a relation among `x₁, …, x₅` are relations, as forms of distinct
weights on `Γ[2]` are independent. -/
private lemma aevalX_homogeneousComponent_eq_zero (hP : aevalX P = 0) :
    aevalX (homogeneousComponent d P) = 0 := by
  by_cases hd : d ≤ P.totalDegree
  · refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      ((SymplecticGroup.isArithmetic_map_of_finiteIndex _).iSupIndep_scalarModularForms.comp
        (mul_right_injective₀ two_ne_zero)) _ (fun n ↦ aevalX (homogeneousComponent n P))
      (fun n _ ↦ (map_homogeneousSubmodule_aeval n).le
        (Submodule.mem_map_of_mem (homogeneousComponent_mem n P))) ?_ d
      (Finset.mem_range_succ_iff.mpr hd)
    rw [← map_sum, sum_homogeneousComponent, hP]
  · rw [homogeneousComponent_eq_zero _ _ (not_le.mp hd), map_zero]

/-- A relation of degree `d` among `x₁, …, x₅` is a multiple of a nonzero quartic relation `f`, as
the multiples of `f` of degree `d` form a space of dimension `C(d, 4)` too. -/
private lemma mem_span_of_mem_homogeneousSubmodule (hf : f ≠ 0) (hf₄ : f.IsHomogeneous 4)
    (hf₀ : aevalX f = 0) (hP : P ∈ homogeneousSubmodule (Fin 5) ℂ d) (hP₀ : aevalX P = 0) :
    P ∈ Ideal.span {f} := by
  have hmem : (⟨P, hP⟩ : homogeneousSubmodule (Fin 5) ℂ d) ∈ (aevalHom d).ker := hP₀
  rcases lt_or_ge d 4 with hd | hd
  · rw [Submodule.finrank_eq_zero.mp ((finrank_ker_aevalHom _).trans (Nat.choose_eq_zero_of_lt hd)),
      Submodule.mem_bot, Submodule.mk_eq_zero] at hmem
    exact hmem ▸ zero_mem _
  rcases Nat.exists_eq_add_of_le hd with ⟨e, rfl⟩
  let μ : homogeneousSubmodule (Fin 5) ℂ e →ₗ[ℂ] homogeneousSubmodule (Fin 5) ℂ (4 + e) :=
    (LinearMap.mulLeft ℂ f).restrict fun _ ↦ hf₄.mul
  have hμ : Function.Injective μ := fun _ _ h ↦
    Subtype.ext (mul_left_cancel₀ hf (congrArg Subtype.val h))
  have hle : μ.range ≤ (aevalHom (4 + e)).ker := by
    rintro _ ⟨g, rfl⟩
    exact (map_mul aevalX f g).trans (mul_eq_zero_of_left hf₀ _)
  have h : finrank ℂ (aevalHom (4 + e)).ker ≤ finrank ℂ μ.range := by
    rw [finrank_ker_aevalHom, LinearMap.finrank_range_of_inj hμ,
      finrank_homogeneousSubmodule_fin_five, add_comm]
  rcases (Submodule.eq_of_le_of_finrank_le hle h).ge hmem with ⟨g, hg⟩
  exact Ideal.mem_span_singleton.mpr ⟨g, (congrArg Subtype.val hg).symm⟩

/-- **The relations among `x₁, …, x₅` are the multiples of one nonzero homogeneous quartic `f`**
(LMFDB `mf.siegel.family.gamma_2`), the Igusa quartic: the field `exists_quartic` of
`IgusaLevelTwoStructure`. The relations of degree 4 form a line, by rank–nullity, and `f` spans it.
The knowl does not give `f`. -/
lemma exists_quartic : ∃ f : MvPolynomial (Fin 5) ℂ, f ≠ 0 ∧ f.IsHomogeneous 4 ∧
    (aeval fun i : Fin 5 ↦ x (Fin.castLE (by norm_num) i)).toRingHom.ker = Ideal.span {f} := by
  have h : (aevalHom 4).ker ≠ ⊥ := fun h ↦ (Nat.choose_pos le_rfl).ne'
    ((finrank_ker_aevalHom _).symm.trans (Submodule.finrank_eq_zero.mpr h))
  rcases Submodule.exists_mem_ne_zero_of_ne_bot h with ⟨⟨f, hf₄⟩, hf₀, hf⟩
  have hf' : f ≠ 0 := fun h ↦ hf (Subtype.ext h)
  refine ⟨f, hf', hf₄, le_antisymm (fun P hP ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr hf₀)⟩
  rw [← P.sum_homogeneousComponent]
  exact Ideal.sum_mem _ fun d _ ↦ mem_span_of_mem_homogeneousSubmodule hf' hf₄ hf₀
    (homogeneousComponent_mem d P) (aevalX_homogeneousComponent_eq_zero d hP)

/-- **Igusa's structure theorem on `Γ[2]`** (LMFDB `mf.siegel.family.gamma_2`): the `xᵢ = ϑᵢ⁴` are
Siegel modular forms of weight 2 and `χ₅ = ϑ₁ ⋯ ϑ₁₀` one of weight 5 on the principal congruence
subgroup `Γ[2]` of `Sp(4, ℤ)`, the ring of forms of even weight is `R^ev ≅ ℂ[x₁, …, x₅]/(f)` for a
nonzero homogeneous quartic `f`, and the ring of all forms is
`R = R^ev[χ₅]/(χ₅² + 2¹⁴χ₁₀) = R^ev ⊕ χ₅R^ev`. Beyond this theorem, the knowl decomposes the
Eisenstein subspace `E_{k,j}(Γ[2])` into `S₆`-isotypic parts, which needs its stability under `S₆`,
and gives the rule, which depends on the choice of the isomorphism `Sp(4, ℤ)/Γ[2] ≅ S₆`, by which an
`S₆`-representation contributes an `S₃`-representation to `M_{k,j}(Γ₁[2])` and a term to the
dimension of `M_{k,j}(Γ₀[2])`; neither the stability nor the rule is proved here. -/
lemma igusaLevelTwoStructure : IgusaLevelTwoStructure where
  x_mem := x_mem_scalarModularForms
  chi5_mem := Ibukiyama.chi5_mem_scalarModularForms
  adjoin_eq := adjoin_eq
  exists_quartic := exists_quartic
  chi5_sq := chi5_sq
  sup_eq := sup_eq
  disjoint := disjoint

/-- Multiplication by `χ₅` is injective on the holomorphic functions on `ℋ₂`: `χ₅ ≠ 0`, and these
functions have no zero divisors. -/
lemma injOn_chi5_mul : Set.InjOn (Ibukiyama.chi5 * ·) {F | IsHolomorphic F} :=
  fun _ hF _ hG h ↦ sub_eq_zero.mp <|
    (Ibukiyama.isHolomorphic_chi5.eq_zero_or_eq_zero_of_mul_eq_zero (IsHolomorphic.sub hF hG)
      (by rwa [mul_sub, sub_eq_zero])).resolve_left Ibukiyama.chi5_ne_zero

end SiegelUpperHalfSpace.IgusaLevelTwo
