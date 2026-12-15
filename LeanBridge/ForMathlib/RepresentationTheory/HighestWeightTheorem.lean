import LeanBridge.ForMathlib.LinearAlgebra.Matrix.BigCell
import LeanBridge.ForMathlib.RepresentationTheory.HighestWeight
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Classification

/-!
# The theorem of the highest weight for `GL(n, ℂ)`

An irreducible rational representation `ρ` of `GL(n, ℂ)` has a highest weight vector: a nonzero
weight vector fixed by the upper unitriangular matrices (`Representation.IsGLHighestWeightVector`).
The LMFDB knowls `repn.highest.weight` and `repn.irrep.gl` rest on the theorem of the highest
weight: the line of such a vector and its weight are unique, the weight `λ` is dominant, and `ρ` is
isomorphic to the rational Weyl module `V_λ` (Tau Ceti's `TauCeti.rationalWeylRep`) for a unique
dominant `λ`. That classification is Tau Ceti's
`TauCeti.IsRationalRep.existsUnique_nonempty_equiv_rationalWeylRep`; this file proves that the
dominant weight `λ` with `ρ ≅ V_λ` is the highest weight of `ρ`, and that the upper unitriangular
matrices fix exactly one line, the line of every highest weight vector. So this line and the weight
are unique.

The proof is algebraic. The lower unitriangular, invertible diagonal and upper unitriangular
matrices multiply to the big cell `B⁻ B`, which is Zariski dense
(`Matrix.eq_zero_of_forall_eval_mul_diagonal_mul`), so a rational function on `GL(n, ℂ)` vanishing
on it is zero. A highest weight vector `v` of weight `λ` is fixed by every upper unitriangular
matrix, and if `ψ` is the coordinate of the `λ`-weight component with `ψ(v) = 1`, then
`ψ(ρ(L t U) v) = λ(t)` on the big cell: conjugating a lower unitriangular `L` by the torus contracts
it to `1` along a polynomial curve. So if `L'` is lower unitriangular, then the rational functions
`ψ(ρ(L' g) v)` and `ψ(ρ(g) v)` of `g` agree, and `ψ ∘ ρ(L') = ψ`, because the vectors `ρ(g) v` span
the space of `ρ`. Now let `w` be fixed by the upper unitriangular matrices. Then so is
`w' = w - ψ(w) v`, and `ψ(ρ(L t U) w') = λ(t) ψ(w') = 0`. Hence `ψ(ρ(g) w') = 0` for all `g`. If
`w'` were not zero, the vectors `ρ(g) w'` would span the space, and `ψ` would be zero. So
`w = ψ(w) v`.

As stated in the LMFDB, the uniqueness in `repn.highest.weight` fails, and the bijection in
`repn.irrep.gl` is wrong: `ρ` must be rational or, equivalently, holomorphic
(`SiegelUpperHalfSpace.isHolomorphicRep_iff_isRationalRep`), since `|det|` is irreducible with no
weight at all, and `v₀` must be fixed by the upper unitriangular matrices (in `Sym²(ℂ²)`, `e₁²` and
`e₁e₂` both satisfy the knowl's condition, with the dominant weights `(2, 0)` and `(1, 1)`).

## Main results

* `Matrix.GeneralLinearGroup.eq_zero_of_forall_mul_diagGL_mul`: a rational function on `GL(n, ℂ)`
  vanishing on the big cell is zero.
* `Representation.apply_eq_self_of_isUpperTriangular`: a vector fixed by the upper unitriangular
  transvections is fixed by every upper unitriangular matrix.
* `Representation.nonempty_equiv_rationalWeylRep_iff_eq_highestWeight` (LMFDB `repn.irrep.gl`): an
  irreducible rational representation is isomorphic to `V_λ` exactly for `λ` its highest weight, so
  the dominant weight of Tau Ceti's classification is the highest weight.
* `Representation.IsGLHighestWeightVector.mem_span_singleton_iff` (LMFDB `repn.highest.weight`): in
  an irreducible rational representation, the vectors fixed by the upper unitriangular matrices are
  the multiples of a highest weight vector.
* `Representation.IsGLHighestWeightVector.mem_span_singleton` and
  `Representation.IsGLHighestWeightVector.eq_highestWeight` (LMFDB `repn.highest.weight`): the
  highest weight vectors of an irreducible rational representation span a single line, of weight
  `Representation.highestWeight`; together, `Representation.existsUnique_isGLHighestWeightVector`:
  the line and the weight exist and are unique.
* `Representation.isIrreducible_stdRep`: the standard representation is irreducible, so the theorem
  of the highest weight applies to it.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, Springer GTM 21, 1975, §31.
-/

open TauCeti Matrix GeneralLinearGroup

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GL (Fin n) ℂ) W}
  {l l' : Fin n → ℤ} {μ : DominantWeight n} {φ ψ : W →ₗ[ℂ] ℂ} {v w : W} {g : GL (Fin n) ℂ}

namespace TauCeti.IsRationalRep

lemma apply_apply_eq_of_isLowerTriangular (h : IsRationalRep ρ) (hv : v ∈ weightSpace ρ l)
    (hψ : ∀ t y, ψ (ρ (GeneralLinearGroup.diagonal t) y) = (weightChar ℂ l t : ℂ) * ψ y)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ).IsLowerTriangular)
    (hg1 : ∀ i, (g : Matrix (Fin n) (Fin n) ℂ) i i = 1) : ψ (ρ g v) = ψ v := by
  rcases mem_rationalFunctions_iff_inv.1 (h.dual_apply_mem_rationalFunctions ψ v) with ⟨P, m, hP⟩
  let N : ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun s ↦ of fun i j ↦ s ^ ((i : ℕ) - j) * (g : Matrix (Fin n) (Fin n) ℂ) i j
  have hN (s : ℂ) (hs : s ≠ 0) : MvPolynomial.eval (fun p ↦ N s p.1 p.2) P = ψ (ρ g v) := by
    let t : Fin n → ℂˣ := fun i ↦ Units.mk0 s hs ^ (i : ℕ)
    have hc : ((GeneralLinearGroup.diagonal t * g * (GeneralLinearGroup.diagonal t)⁻¹ :
        GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = N s := by
      ext i j
      rw [← map_inv, Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply,
        GeneralLinearGroup.coe_diagonal_apply, mul_diagonal, diagonal_mul]
      rcases le_or_gt j i with hji | hij
      · simp [N, t, pow_sub₀ s hs (Fin.le_def.1 hji)]
        ring1
      · simp [N, hg hij]
    have hdet : (N s).det = 1 := by
      rw [det_of_isLowerTriangular (N s) fun i j hij ↦ ?_]
      · simp [N, hg1]
      · simp [N, hg hij]
    have h1 : ψ (ρ (GeneralLinearGroup.diagonal t * g * (GeneralLinearGroup.diagonal t)⁻¹) v) =
        MvPolynomial.eval (fun p ↦ N s p.1 p.2) P := by
      rw [hP, hc, hdet, one_pow, inv_one, one_mul]
    rw [← h1, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hψ, ← map_inv,
      apply_of_mem_weightSpace hv, map_smul, map_smul, smul_eq_mul, ← mul_assoc, ← Units.val_mul,
      map_inv, mul_inv_cancel, Units.val_one, one_mul]
  have hc : Continuous fun s ↦ MvPolynomial.eval (fun p ↦ N s p.1 p.2) P :=
    (MvPolynomial.continuous_eval P).comp <| continuous_pi fun p ↦
      (continuous_pow _).mul continuous_const
  have h0 : MvPolynomial.eval (fun p ↦ N 0 p.1 p.2) P = ψ (ρ g v) :=
    congrFun (hc.ext_on (dense_compl_singleton 0) continuous_const fun s hs ↦ hN s hs) 0
  have hN0 : N 0 = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [N, hg hij, one_apply_ne hij.ne]
    · simp [N, hg1]
    · simp [N, one_apply_ne hij.ne', Nat.sub_ne_zero_of_lt (Fin.lt_def.1 hij)]
  have h1 : ψ v = MvPolynomial.eval (fun p ↦ N 0 p.1 p.2) P := by
    simpa [hN0] using hP 1
  rw [← h0, h1]

lemma exists_apply_eq_one_forall_apply_diagGL (h : IsRationalRep ρ) (hv : v ∈ weightSpace ρ l)
    (hv0 : v ≠ 0) : ∃ ψ : W →ₗ[ℂ] ℂ, ψ v = 1 ∧
      ∀ t y, ψ (ρ (GeneralLinearGroup.diagonal t) y) = (weightChar ℂ l t : ℂ) * ψ y := by
  let K : Submodule ℂ W := ⨆ (μ) (_ : μ ≠ l), weightSpace ρ μ
  have hvK : v ∉ K := fun hK ↦ hv0 <|
    Submodule.disjoint_def.1 (iSupIndep_weightSpace weightChar_injective ρ l) v hv hK
  rcases K.exists_dual_map_eq_bot_of_notMem hvK inferInstance with ⟨f, hf, hfK⟩
  have hfK' (y : W) (hy : y ∈ K) : f y = 0 :=
    (Submodule.mem_bot ℂ).1 (hfK ▸ Submodule.mem_map_of_mem hy)
  refine ⟨(f v)⁻¹ • f, by simp [hf], fun t y ↦ ?_⟩
  have hy : y ∈ weightSpace ρ l ⊔ K := by
    rw [← iSup_split_single (weightSpace ρ) l, h.iSup_weightSpace_eq_top]
    trivial
  rcases Submodule.mem_sup.1 hy with ⟨a, ha, b, hb, rfl⟩
  have hKt : K ≤ K.comap (ρ (GeneralLinearGroup.diagonal t)) :=
    iSup₂_le fun μ hμ y hy ↦ Submodule.mem_comap.2 <| (apply_of_mem_weightSpace hy t).symm ▸
      le_iSup₂ (f := fun μ (_ : μ ≠ l) ↦ weightSpace ρ μ) μ hμ (Submodule.smul_mem _ _ hy)
  simp [apply_of_mem_weightSpace ha, hfK' b hb, hfK' _ (hKt hb)]
  ring1

lemma toRepresentation (h : IsRationalRep ρ) (ρ' : Subrepresentation ρ) :
    IsRationalRep ρ'.toRepresentation := by
  have : Module.Finite ℂ W := h.finite
  refine isRationalRep_iff_forall_dual_apply_mem_rationalFunctions.mpr fun f w ↦ ?_
  rcases f.exists_extend with ⟨φ, rfl⟩
  exact h.dual_apply_mem_rationalFunctions φ w

lemma charTwist (h : IsRationalRep ρ) (m : ℤ) :
    IsRationalRep (ρ.charTwist (GeneralLinearGroup.det ^ m)) := by
  have : Module.Finite ℂ W := h.finite
  refine isRationalRep_iff_forall_dual_apply_mem_rationalFunctions.mpr fun f w ↦ ?_
  simpa [Pi.mul_def] using mul_mem (det_zpow_mem_rationalFunctions m)
    (h.dual_apply_mem_rationalFunctions f w)

end TauCeti.IsRationalRep

namespace Matrix.GeneralLinearGroup

/-- **A rational function on `GL(n, ℂ)` vanishing on the big cell is zero**: its numerator vanishes
on every product `L * diagonal d * U` of a lower unitriangular, an invertible diagonal and an upper
unitriangular matrix, and these products are Zariski dense
(`Matrix.eq_zero_of_forall_eval_mul_diagonal_mul`). -/
lemma eq_zero_of_forall_mul_diagGL_mul {f : GL (Fin n) ℂ → ℂ} (hf : f ∈ rationalFunctions ℂ n)
    (h : ∀ gL gU : GL (Fin n) ℂ, (gL : Matrix (Fin n) (Fin n) ℂ).IsLowerTriangular →
      (∀ i, (gL : Matrix (Fin n) (Fin n) ℂ) i i = 1) →
        (gU : Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular →
          (∀ i, (gU : Matrix (Fin n) (Fin n) ℂ) i i = 1) →
            ∀ t, f (gL * GeneralLinearGroup.diagonal t * gU) = 0) : f = 0 := by
  rcases mem_rationalFunctions_iff_inv.1 hf with ⟨P, m, hP⟩
  have hP0 : P = 0 := by
    refine eq_zero_of_forall_eval_mul_diagonal_mul fun L U hL hL1 hU hU1 d hd ↦ ?_
    have hLdet : L.det ≠ 0 := by
      rw [det_of_isLowerTriangular L hL]
      simp [hL1]
    have hUdet : U.det ≠ 0 := by
      rw [det_of_isUpperTriangular hU]
      simp [hU1]
    let t : Fin n → ℂˣ := fun i ↦ Units.mk0 (d i) (hd i)
    have hg : ((mkOfDetNeZero L hLdet * GeneralLinearGroup.diagonal t * mkOfDetNeZero U hUdet :
        GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = L * diagonal d * U := by
      rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply]
      rfl
    have h1 : ((L * diagonal d * U).det ^ m)⁻¹ *
        MvPolynomial.eval (fun p ↦ (L * diagonal d * U) p.1 p.2) P = 0 := by
      rw [← hg, ← hP, h _ _ hL hL1 hU hU1 t]
    refine (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (pow_ne_zero _ ?_))
    rw [det_mul, det_mul, det_diagonal]
    exact mul_ne_zero (mul_ne_zero hLdet (Finset.prod_ne_zero_iff.2 fun i _ ↦ hd i)) hUdet
  funext g
  rw [hP g, hP0, map_zero, mul_zero, Pi.zero_apply]

end Matrix.GeneralLinearGroup

namespace Representation

/-- **A vector fixed by the upper unitriangular transvections is fixed by every upper unitriangular
matrix.** Left multiplication by the transvection `xᵢⱼ(-gᵢⱼ)`, for `i` the lowest row of `g` with a
nonzero entry above the diagonal, clears that entry and changes no other, so `g` is a product of
upper unitriangular transvections. -/
lemma apply_eq_self_of_isUpperTriangular
    (hv : ∀ (i j : Fin n) (hij : i < j) (c : ℂ), ρ (transvectionUnit hij.ne c) v = v)
    (hg : (g : Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular)
    (hg1 : ∀ i, (g : Matrix (Fin n) (Fin n) ℂ) i i = 1) : ρ g v = v := by
  classical
  induction hk : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ (g : Matrix (Fin n) (Fin n) ℂ) p.1 p.2 ≠ 0).card using Nat.strong_induction_on
      generalizing g with
  | _ k ih =>
    rcases (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ (g : Matrix (Fin n) (Fin n) ℂ) p.1 p.2 ≠ 0).eq_empty_or_nonempty with hS | hS
    · have h1 (i j : Fin n) : (g : Matrix (Fin n) (Fin n) ℂ) i j = (1 : GL (Fin n) ℂ) i j := by
        rcases lt_trichotomy i j with hij | rfl | hij
        · by_contra hne
          exact Finset.eq_empty_iff_forall_notMem.1 hS (i, j)
            (by simpa [hij, one_apply_ne hij.ne] using hne)
        · simp [hg1]
        · simp [hg hij, one_apply_ne hij.ne']
      rw [GeneralLinearGroup.ext h1, map_one, one_apply_eq_self]
    · rcases Finset.exists_max_image _ Prod.fst hS with ⟨⟨i, j⟩, hij, hmax⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      have hrow (b : Fin n) :
          (g : Matrix (Fin n) (Fin n) ℂ) j b = (1 : Matrix (Fin n) (Fin n) ℂ) j b := by
        rcases lt_trichotomy b j with hb | rfl | hb
        · simp [hg hb, one_apply_ne hb.ne']
        · simp [hg1]
        · by_contra hne
          have hjb : j ≤ i := hmax (j, b) (by simpa [hb, one_apply_ne hb.ne] using hne)
          exact absurd hij.1 (not_lt.2 hjb)
      let g' : GL (Fin n) ℂ :=
        transvectionUnit hij.1.ne (-(g : Matrix (Fin n) (Fin n) ℂ) i j) * g
      have hg' (a b : Fin n) : (g' : Matrix (Fin n) (Fin n) ℂ) a b =
          if a = i ∧ b = j then 0 else (g : Matrix (Fin n) (Fin n) ℂ) a b := by
        rw [Units.val_mul, coe_transvectionUnit]
        by_cases ha : a = i
        · subst ha
          rw [transvection_mul_apply_same, hrow]
          by_cases hb : b = j
          · subst hb
            simp
          · simp [hb, one_apply_ne (Ne.symm hb)]
        · simp [ha]
      have hgg' : g = transvectionUnit hij.1.ne ((g : Matrix (Fin n) (Fin n) ℂ) i j) * g' := by
        rw [← mul_assoc, ← transvectionUnit_add, add_neg_cancel, transvectionUnit_zero, one_mul]
      have hrec : ρ g' v = v := ih _ ?_ ?_ ?_ rfl
      · rw [hgg', map_mul, mul_apply_eq_comp, hrec, hv i j hij.1]
      · have hS' : (Finset.univ.filter fun p : Fin n × Fin n ↦
            p.1 < p.2 ∧ (g' : Matrix (Fin n) (Fin n) ℂ) p.1 p.2 ≠ 0) =
            (Finset.univ.filter fun p : Fin n × Fin n ↦
              p.1 < p.2 ∧ (g : Matrix (Fin n) (Fin n) ℂ) p.1 p.2 ≠ 0).erase (i, j) := by
          ext ⟨a, b⟩
          by_cases hab : a = i ∧ b = j
          · rcases hab with ⟨rfl, rfl⟩
            simp [hg']
          · simp [hg', hab]
            exact fun _ _ ha hb ↦ hab ⟨ha, hb⟩
        rw [hS', ← hk]
        exact Finset.card_erase_lt_of_mem (by simpa using hij)
      · intro a b hab
        rw [hg']
        split_ifs
        · rfl
        · exact hg hab
      · intro a
        rw [hg']
        split_ifs with h
        · exact absurd (h.1.symm.trans h.2) hij.1.ne
        · exact hg1 a

variable (φ) in
lemma IsGLHighestWeightVector.apply_mul_diagGL_mul (hv : ρ.IsGLHighestWeightVector v l)
    (gL : GL (Fin n) ℂ) {gU : GL (Fin n) ℂ} (hU : (gU : Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular)
    (hU1 : ∀ i, (gU : Matrix (Fin n) (Fin n) ℂ) i i = 1) (t : Fin n → ℂˣ) :
    φ (ρ (gL * GeneralLinearGroup.diagonal t * gU) v) = weightChar ℂ l t * φ (ρ gL v) := by
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    apply_eq_self_of_isUpperTriangular hv.2.2 hU hU1, apply_of_mem_weightSpace hv.2.1, map_smul,
    map_smul, smul_eq_mul]

variable [IsIrreducible ρ]

variable (μ) in
/-- **The theorem of the highest weight** (LMFDB `repn.irrep.gl`): an irreducible rational
representation of `GL(n, ℂ)` is isomorphic to the rational Weyl module `V_μ` of a dominant weight
`μ` exactly when `μ` is its highest weight. By Tau Ceti's classification it is isomorphic to some
`V_ν`, whose highest weight is `ν`. -/
lemma nonempty_equiv_rationalWeylRep_iff_eq_highestWeight (h : IsRationalRep ρ) :
    Nonempty (ρ.Equiv (rationalWeylRep ℂ n μ)) ↔ μ.1 = ρ.highestWeight := by
  refine ⟨fun ⟨e⟩ ↦ (highestWeight_rationalWeylRep μ).symm.trans (highestWeight_eq_of_equiv e).symm,
    fun hμ ↦ ?_⟩
  rcases h.exists_nonempty_equiv_rationalWeylRep with ⟨ν, ⟨e⟩⟩
  have hν : μ = ν := Subtype.ext <| hμ.trans <| (highestWeight_eq_of_equiv e).trans <|
    highestWeight_rationalWeylRep ν
  exact hν ▸ ⟨e⟩

lemma eq_zero_of_forall_apply_apply_eq_zero (hv0 : v ≠ 0) (hφ : ∀ g, φ (ρ g v) = 0) : φ = 0 := by
  let S : Subrepresentation ρ := ⟨Submodule.span ℂ (Set.range fun g ↦ ρ g v), fun g x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨h, rfl⟩
      exact Submodule.subset_span ⟨g * h, by simp⟩
    | zero => simp
    | add y z _ _ hy hz => simpa using Submodule.add_mem _ hy hz
    | smul c y _ hy => simpa using Submodule.smul_mem _ c hy⟩
  have hS : Submodule.span ℂ (Set.range fun g ↦ ρ g v) ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hφ)
  rcases eq_bot_or_eq_top S with hS' | hS'
  · have hS'' : Submodule.span ℂ (Set.range fun g ↦ ρ g v) = ⊥ :=
      congrArg Subrepresentation.toSubmodule hS'
    have hv : v ∈ Submodule.span ℂ (Set.range fun g ↦ ρ g v) :=
      Submodule.subset_span ⟨1, by simp⟩
    rw [hS''] at hv
    exact absurd ((Submodule.mem_bot ℂ).1 hv) hv0
  · have hS'' : Submodule.span ℂ (Set.range fun g ↦ ρ g v) = ⊤ :=
      congrArg Subrepresentation.toSubmodule hS'
    rwa [hS'', top_le_iff, LinearMap.ker_eq_top] at hS

/-- **The line of the highest weight is the line fixed by the upper unitriangular matrices** (LMFDB
`repn.highest.weight`): if `v` is a highest weight vector of an irreducible rational representation
of `GL(n, ℂ)`, then the vectors fixed by the upper unitriangular transvections, and so by all upper
unitriangular matrices (`Representation.apply_eq_self_of_isUpperTriangular`), are the multiples of
`v`. -/
lemma IsGLHighestWeightVector.mem_span_singleton_iff (h : IsRationalRep ρ)
    (hv : ρ.IsGLHighestWeightVector v l) :
    w ∈ ℂ ∙ v ↔ ∀ (i j : Fin n) (hij : i < j) (c : ℂ), ρ (transvectionUnit hij.ne c) w = w := by
  refine ⟨fun hw i j hij c ↦ ?_, fun hw ↦ ?_⟩
  · rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
    rw [map_smul, hv.2.2 i j hij]
  · rcases h.exists_apply_eq_one_forall_apply_diagGL hv.2.1 hv.1 with ⟨ψ, hψv, hψ⟩
    have hψ' {L : GL (Fin n) ℂ} (hL : L.val.IsLowerTriangular) (hL1 : ∀ i, L.val i i = 1) (x : W) :
        ψ (ρ L x) = ψ x := by
      have hφ : ψ ∘ₗ ρ L - ψ = 0 :=
        eq_zero_of_forall_apply_apply_eq_zero hv.1 <| congrFun <| eq_zero_of_forall_mul_diagGL_mul
          (h.dual_apply_mem_rationalFunctions _ v) fun L' U hL' hL1' hU hU1 t ↦ by
            have hLL' (i : Fin n) : (L * L').val i i = 1 := by
              simp [mul_apply_diag_of_isLowerTriangular hL hL', hL1, hL1']
            rw [LinearMap.sub_apply, LinearMap.comp_apply, ← mul_apply_eq_comp, ← map_mul,
              ← mul_assoc, ← mul_assoc, hv.apply_mul_diagGL_mul ψ _ hU hU1,
              hv.apply_mul_diagGL_mul ψ _ hU hU1,
              h.apply_apply_eq_of_isLowerTriangular hv.2.1 hψ (hL.mul hL') hLL',
              h.apply_apply_eq_of_isLowerTriangular hv.2.1 hψ hL' hL1', sub_self]
      exact sub_eq_zero.mp <| LinearMap.congr_fun hφ x
    by_contra hw'
    have hw₀ : w - ψ w • v ≠ 0 := fun h0 ↦
      hw' <| Submodule.mem_span_singleton.mpr ⟨ψ w, (sub_eq_zero.mp h0).symm⟩
    have hψ₀ : ψ = 0 := eq_zero_of_forall_apply_apply_eq_zero hw₀ <| congrFun <|
      eq_zero_of_forall_mul_diagGL_mul (h.dual_apply_mem_rationalFunctions ψ _)
        fun L U hL hL1 hU hU1 t ↦ by
          simp [apply_eq_self_of_isUpperTriangular hw hU hU1,
            apply_eq_self_of_isUpperTriangular hv.2.2 hU hU1, hψ' hL hL1, hψ, hψv, mul_comm]
    simp [hψ₀] at hψv

/-- **The highest weight line is unique** (LMFDB `repn.highest.weight`): any two highest weight
vectors of an irreducible rational representation of `GL(n, ℂ)` are proportional, since the upper
unitriangular matrices fix both. -/
lemma IsGLHighestWeightVector.mem_span_singleton (h : IsRationalRep ρ)
    (hv : ρ.IsGLHighestWeightVector v l) (hw : ρ.IsGLHighestWeightVector w l') : w ∈ ℂ ∙ v :=
  (hv.mem_span_singleton_iff h).mpr hw.2.2

/-- **The weight of a highest weight vector of an irreducible rational representation is its highest
weight** (LMFDB `repn.highest.weight`): the weight `λ` of `ρ` is unique. The vector is proportional
to a highest weight vector of weight `Representation.highestWeight`, and a nonzero vector has at
most one weight. -/
lemma IsGLHighestWeightVector.eq_highestWeight (h : IsRationalRep ρ)
    (hv : ρ.IsGLHighestWeightVector v l) : l = ρ.highestWeight := by
  have : Nontrivial W := IsIrreducible.nontrivial ‹_›
  rcases exists_isGLHighestWeightVector_highestWeight h with ⟨v₀, hv₀⟩
  rcases Submodule.mem_span_singleton.mp (hv₀.mem_span_singleton h hv) with ⟨c, rfl⟩
  by_contra hne
  exact hv.1 <| Submodule.disjoint_def.mp
    ((iSupIndep_weightSpace weightChar_injective ρ).pairwiseDisjoint hne) _ hv.2.1 <|
      Submodule.smul_mem _ c hv₀.2.1

/-- **The theorem of the highest weight, in the form of LMFDB `repn.highest.weight`**: an
irreducible rational representation of `GL(n, ℂ)` has a unique line `⟨v₀⟩` and a unique weight `λ`
such that `v₀` is a highest weight vector of weight `λ`. This `λ` is `ρ.highestWeight`
(`Representation.IsGLHighestWeightVector.eq_highestWeight`), which is dominant
(`Representation.antitone_highestWeight`), so it is the knowl's `λ₁ ≥ ⋯ ≥ λₙ`. -/
lemma existsUnique_isGLHighestWeightVector (h : IsRationalRep ρ) :
    ∃! L : Submodule ℂ W × (Fin n → ℤ), ∃ v, L.1 = ℂ ∙ v ∧ ρ.IsGLHighestWeightVector v L.2 := by
  have : Nontrivial W := IsIrreducible.nontrivial ‹_›
  rcases exists_isGLHighestWeightVector_highestWeight h with ⟨v₀, hv₀⟩
  refine ⟨(ℂ ∙ v₀, ρ.highestWeight), ⟨v₀, rfl, hv₀⟩, ?_⟩
  rintro ⟨L, l'⟩ ⟨v', rfl, hv'⟩
  refine Prod.ext (le_antisymm ?_ ?_) (hv'.eq_highestWeight h)
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (hv₀.mem_span_singleton h hv')
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (hv'.mem_span_singleton h hv₀)

/-- **The standard representation is irreducible**, over every field `k`, since `GL(n, k)` acts
transitively on the nonzero vectors. So the theorem of the highest weight applies to the second
example of LMFDB `repn.highest.weight`, whose highest weight is `(1, 0, …, 0)`
(`Representation.highestWeight_stdRep`). -/
lemma isIrreducible_stdRep {k : Type*} [Field k] : (stdRep k (n + 1)).IsIrreducible where
  eq_bot_or_eq_top S := or_iff_not_imp_left.mpr fun hS ↦ by
    rcases S.toSubmodule.exists_mem_ne_zero_of_ne_bot
      fun h ↦ hS (Subrepresentation.toSubmodule_injective h) with ⟨v, hv, hv₀⟩
    refine Subrepresentation.toSubmodule_injective <| Submodule.eq_top_iff'.mpr fun w ↦ ?_
    rcases eq_or_ne w 0 with rfl | hw
    · exact zero_mem _
    · rcases exists_smul_eq_of_ne_zero hv₀ hw with ⟨g, rfl⟩
      exact S.apply_mem_toSubmodule g hv

end Representation
