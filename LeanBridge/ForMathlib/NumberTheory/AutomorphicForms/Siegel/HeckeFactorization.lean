import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.HeckeCoprime
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SatakeElementaryDivisors
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis.Unimodular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
import TauCeti.LinearAlgebra.SymplecticGroup
import TauCeti.NumberTheory.HeckeRing.Commutativity

/-!
# Factorisation of integral symplectic similitudes, and the commutativity of the Hecke algebra

Let `Γ = Sp(2g, ℤ)` and `S = GSp(2g, ℚ)⁺ ∩ M(2g, ℤ)`. An element `x ∈ S` whose multiplier is `rs`,
with `r` and `s` coprime, is a product `x = yz` with `y, z ∈ S` of multipliers `r` and `s`. In terms
of the matrix `M` of `x`, let `L = Mℤ^{2g} + rℤ^{2g}`, the lattice of the `v` with `sv ∈ Mℤ^{2g}`.
The standard symplectic form `ω` is divisible by `r` on `L`, and `ω/r` is unimodular there: a linear
form `φ` on `L` gives linear forms `φ(r·)` and `φ(M·)` on `ℤ^{2g}`, that is vectors `m` and `d` with
`φ(rx) = ω(m, x)` and `φ(Mx) = ω(d, x)`, and these satisfy `Md = sm`, so that `m ∈ L` represents
`φ`. By the symplectic basis theorem for unimodular alternating lattices (Tau Ceti), `L` has a
symplectic basis for `ω/r`. The matrix `A` of its columns has multiplier `r`, and `M = AB` with `B`
integral of multiplier `s`.

Hence every double coset of `Γ` in `S` is represented by a product of elements of `S` of prime power
multipliers, and so by a diagonal matrix, by the symplectic elementary divisor theorem at each prime
(`SiegelUpperHalfSpace.exists_eq_elementaryCoset`). As transposition fixes the diagonal matrices and
preserves `Γ`, it fixes every double coset, and Shimura's argument with anti-involutions shows that
the Hecke algebra of `Γ` is commutative, in every degree `g` and over every commutative ring `R` of
coefficients: it is the instance `CommRing (HeckeRing (heckeMonoid (Fin n)) (heckeGamma (Fin n)) R)`
(LMFDB `mf.siegel.hecke_operator`).

## Main definitions

* `SiegelUpperHalfSpace.transposeAntiInvolution`: transposition, as an anti-involution of `S` that
  preserves `Γ`.

## Main results

* `SiegelUpperHalfSpace.exists_intMatrix_mul_eq_of_coprime`,
  `SiegelUpperHalfSpace.HasMultiplier.exists_mul_eq`: the factorisation of integral similitudes, for
  integral matrices and for elements of `S`.
* `SiegelUpperHalfSpace.HasMultiplier.exists_diagonal`: every double coset of `Γ` in `S` has a
  diagonal representative.
* `SiegelUpperHalfSpace.transposeAntiInvolution_onHeckeCoset`: transposition fixes every double
  coset of `Γ` in `S`.

## References

* A. N. Andrianov, *Quadratic forms and Hecke operators*, Grundlehren 286 (1987), §3.3.
* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton University
  Press (1971), Propositions 3.8 and 3.16.
-/

open DoubleCoset Matrix Module SiegelUpperHalfSpace

open LinearMap (BilinForm)

open scoped Pointwise

variable {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ} {r s : ℕ} {x : GL (Fin n ⊕ Fin n) ℚ}

local notation "Γₙ" => heckeGamma (Fin n)

namespace SiegelUpperHalfSpace

private lemma isPerfPair_toBilin'_J : (J (Fin n) ℤ).toBilin'.IsPerfPair := by
  refine BilinForm.isPerfPair_of_toMatrix_eq_J (b := Pi.basisFun ℤ _) ?_
  rw [BilinForm.toMatrix_basisFun, BilinForm.toMatrix'_toBilin']

private lemma toBilin'_J_mulVec {c : ℤ} (hM : Mᵀ * J (Fin n) ℤ * M = c • J (Fin n) ℤ)
    (v w : Fin n ⊕ Fin n → ℤ) :
    (J (Fin n) ℤ).toBilin' (M *ᵥ v) (M *ᵥ w) = c * (J (Fin n) ℤ).toBilin' v w := by
  have h : (J (Fin n) ℤ).toBilin'.comp M.mulVecLin M.mulVecLin = c • (J (Fin n) ℤ).toBilin' := by
    rw [toBilin'_comp, hM, map_smul]
  exact LinearMap.congr_fun₂ h v w

private lemma mulVec_sympAdj_mulVec (hr : r ≠ 0) (hs : s ≠ 0)
    (hM : Mᵀ * J (Fin n) ℤ * M = ((r * s : ℕ) : ℤ) • J (Fin n) ℤ) (v : Fin n ⊕ Fin n → ℤ) :
    M *ᵥ sympAdj M *ᵥ v = (s : ℤ) • (r : ℤ) • v := by
  rw [mulVec_mulVec, mul_sympAdj (by exact_mod_cast mul_ne_zero hr hs) hM, smul_mulVec, one_mulVec,
    Nat.cast_mul, mul_comm, mul_smul]

variable (M s) in
/-- The lattice `Mℤ^{2g} + rℤ^{2g}` of an integral similitude `M` of multiplier `rs`, with `r` and
`s` coprime, described as the lattice of the `v` with `sv ∈ Mℤ^{2g}`. -/
private def factorLattice : Submodule ℤ (Fin n ⊕ Fin n → ℤ) :=
  M.mulVecLin.range.comap ((s : ℤ) • LinearMap.id)

variable (M s) in
/-- The map `x ↦ Mx` into the lattice `Mℤ^{2g} + rℤ^{2g}`. -/
private def factorMulVec : (Fin n ⊕ Fin n → ℤ) →ₗ[ℤ] factorLattice M s :=
  M.mulVecLin.codRestrict _ fun x ↦ ⟨(s : ℤ) • x, mulVec_smul M (s : ℤ) x⟩

/-- The map `x ↦ rx` into the lattice `Mℤ^{2g} + rℤ^{2g}`. -/
private def factorSMul (hr : r ≠ 0) (hs : s ≠ 0)
    (hM : Mᵀ * J (Fin n) ℤ * M = ((r * s : ℕ) : ℤ) • J (Fin n) ℤ) :
    (Fin n ⊕ Fin n → ℤ) →ₗ[ℤ] factorLattice M s :=
  ((r : ℤ) • LinearMap.id).codRestrict _ fun x ↦ ⟨_, mulVec_sympAdj_mulVec hr hs hM x⟩

/-- The standard symplectic form is divisible by `r` on the lattice `Mℤ^{2g} + rℤ^{2g}`, and its
quotient by `r` is unimodular there. -/
private lemma exists_isPerfPair_factorLattice (hr : r ≠ 0) (hs : s ≠ 0) (h : r.Coprime s)
    (hM : Mᵀ * J (Fin n) ℤ * M = ((r * s : ℕ) : ℤ) • J (Fin n) ℤ) :
    ∃ C : BilinForm ℤ (factorLattice M s), C.IsAlt ∧ C.IsPerfPair ∧
      ∀ v w, r * C v w = (J (Fin n) ℤ).toBilin' v.val w.val := by
  have hr' : (r : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hs' : (s : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hs
  let ω : BilinForm ℤ (Fin n ⊕ Fin n → ℤ) := (J (Fin n) ℤ).toBilin'
  have hω : ω.IsPerfPair := isPerfPair_toBilin'_J
  have hωM (x y : Fin n ⊕ Fin n → ℤ) : ω (M *ᵥ x) (M *ᵥ y) = r * s * ω x y := by
    rw [toBilin'_J_mulVec hM, Nat.cast_mul]
  have hdvd (v w : factorLattice M s) : (r : ℤ) ∣ ω.restrict (factorLattice M s) v w := by
    rcases v with ⟨v, x, hx⟩
    rcases w with ⟨w, y, hy⟩
    refine (Nat.isCoprime_iff_coprime.mpr h).dvd_of_dvd_mul_left (Dvd.intro (ω x y) ?_)
    refine mul_left_cancel₀ hs' ?_
    have h' : ω ((s : ℤ) • v) ((s : ℤ) • w) = r * s * ω x y := by
      rw [← hωM]
      exact congrArg₂ (ω · ·) hx.symm hy.symm
    rw [BilinForm.smul_left, BilinForm.smul_right] at h'
    simp only [BilinForm.restrict_apply, LinearMap.domRestrict_apply]
    linear_combination -h'
  rcases BilinForm.exists_smul_eq_of_forall_dvd (IsRegular.of_ne_zero hr').left hdvd with ⟨C, hC⟩
  have hC' (v w : factorLattice M s) : r * C v w = ω v.val w.val := LinearMap.congr_fun₂ hC v w
  refine ⟨C, fun v ↦ (mul_eq_zero.mp <| (hC' v v).trans <| isAlt_toBilin'_J _ _ _).resolve_left hr',
    .of_bijective C ⟨(injective_iff_map_eq_zero C).mpr fun v hv ↦ ?_, fun φ ↦ ?_⟩, hC'⟩
  · refine Subtype.ext <| hω.bijective_left.injective <| LinearMap.ext fun x ↦ ?_
    refine mul_left_cancel₀ hr' ?_
    rw [← BilinForm.smul_right]
    refine (hC' v (factorSMul hr hs hM x)).symm.trans ?_
    simp [hv]
  · rcases hω.bijective_left.surjective (φ ∘ₗ factorSMul hr hs hM) with ⟨m, hm⟩
    rcases hω.bijective_left.surjective (φ ∘ₗ factorMulVec M s) with ⟨d, hd⟩
    have hmd : M *ᵥ d = (s : ℤ) • m := by
      refine hω.bijective_left.injective <| LinearMap.ext fun y ↦ ?_
      have h₁ : factorMulVec M s (sympAdj M *ᵥ y) = (s : ℤ) • factorSMul hr hs hM y :=
        Subtype.ext <| mulVec_sympAdj_mulVec hr hs hM y
      have h₂ : ω d (sympAdj M *ᵥ y) = s * ω m y := by
        rw [hd, hm, LinearMap.comp_apply, h₁, map_smul]
        rfl
      have h₃ : s * (r * ω (M *ᵥ d) y) = r * s * ω d (sympAdj M *ᵥ y) := by
        rw [← hωM, mulVec_sympAdj_mulVec hr hs hM, BilinForm.smul_right, BilinForm.smul_right]
      rw [BilinForm.smul_left]
      refine mul_left_cancel₀ (mul_ne_zero hs' hr') ?_
      linear_combination h₃ + r * s * h₂
    refine ⟨⟨m, d, hmd⟩, LinearMap.ext fun v ↦ mul_left_cancel₀ hr' ?_⟩
    rw [hC', ← smul_eq_mul, ← map_smul]
    exact LinearMap.congr_fun hm v.val

/-- **An integral symplectic similitude of multiplier `rs`, with `r` and `s` coprime, is the product
of one of multiplier `r` and one of multiplier `s`** (LMFDB `mf.siegel.hecke_operator`): the columns
of the first factor are a symplectic basis of the lattice `Mℤ^{2g} + rℤ^{2g}` for the standard
symplectic form divided by `r`, which is unimodular there. -/
lemma exists_intMatrix_mul_eq_of_coprime (hr : r ≠ 0) (hs : s ≠ 0) (h : r.Coprime s)
    (hM : Mᵀ * J (Fin n) ℤ * M = ((r * s : ℕ) : ℤ) • J (Fin n) ℤ) :
    ∃ A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ, A * B = M ∧
      Aᵀ * J (Fin n) ℤ * A = (r : ℤ) • J (Fin n) ℤ ∧
      Bᵀ * J (Fin n) ℤ * B = (s : ℤ) • J (Fin n) ℤ := by
  have hr' : (r : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rcases exists_isPerfPair_factorLattice hr hs h hM with ⟨C, hC, hC', hCω⟩
  rcases hC.exists_basis_toMatrix_eq_J_of_isPerfPair with ⟨m, b, hb⟩
  have hmn : m = n := by
    have h₁ : finrank ℤ (factorLattice M s) ≤ finrank ℤ (Fin n ⊕ Fin n → ℤ) :=
      LinearMap.finrank_le_finrank_of_injective (factorLattice M s).injective_subtype
    have h₂ : finrank ℤ (Fin n ⊕ Fin n → ℤ) ≤ finrank ℤ (factorLattice M s) := by
      refine LinearMap.finrank_le_finrank_of_injective (f := factorSMul hr hs hM) fun x y hxy ↦ ?_
      exact smul_right_injective _ hr' (congrArg Subtype.val hxy)
    simp only [finrank_eq_card_basis b, finrank_eq_card_basis (Pi.basisFun ℤ (Fin n ⊕ Fin n)),
      Fintype.card_sum, Fintype.card_fin] at h₁ h₂
    omega
  subst hmn
  let A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ := of fun i j ↦ (b j).val i
  let B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ :=
    of fun i j ↦ b.repr (factorMulVec M s (Pi.single j 1)) i
  have hAB : A * B = M := by
    ext i j
    have h' : ∑ k, B k j • (b k).val = M *ᵥ Pi.single j 1 := by
      have hsum : (factorLattice M s).subtype (∑ k, B k j • b k) = M *ᵥ Pi.single j 1 :=
        congrArg Subtype.val (b.sum_repr (factorMulVec M s (Pi.single j 1)))
      rw [map_sum] at hsum
      exact hsum
    rw [Matrix.mul_apply, ← M.col_apply, ← mulVec_single_one, ← h', Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hA : Aᵀ * J (Fin m) ℤ * A = (r : ℤ) • J (Fin m) ℤ := by
    have h' (j : Fin m ⊕ Fin m) : A.mulVecLin (Pi.single j 1) = (b j).val := A.mulVec_single_one j
    ext i j
    rw [← toBilin'_single (Aᵀ * J (Fin m) ℤ * A), ← toBilin'_comp, BilinForm.comp_apply, h', h',
      ← hCω, Matrix.smul_apply, ← hb, BilinForm.toMatrix_apply, smul_eq_mul]
  have hB : (A * B)ᵀ * J (Fin m) ℤ * (A * B) = Bᵀ * (Aᵀ * J (Fin m) ℤ * A) * B :=
    transpose_mul_mul_mul A B _
  rw [hA, hAB, hM, Matrix.mul_smul, Matrix.smul_mul, Nat.cast_mul, mul_smul] at hB
  exact ⟨A, B, hAB, hA, (smul_right_injective _ hr' hB).symm⟩

private lemma transpose_map_mul_J_mul_map (hM : Mᵀ * J (Fin n) ℤ * M = (r : ℤ) • J (Fin n) ℤ) :
    (M.map (Int.castRingHom ℚ))ᵀ * J (Fin n) ℚ * M.map (Int.castRingHom ℚ) =
      (r : ℚ) • J (Fin n) ℚ := by
  rw [← map_J (Fin n) (Int.castRingHom ℚ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hM]
  ext i j
  simp only [Matrix.smul_apply, map_apply, smul_eq_mul, map_mul, map_natCast]

private lemma det_map_intCast_ne_zero (hr : r ≠ 0)
    (hM : Mᵀ * J (Fin n) ℤ * M = (r : ℤ) • J (Fin n) ℤ) : (M.map (Int.castRingHom ℚ)).det ≠ 0 := by
  have h : (sympAdj (M.map (Int.castRingHom ℚ))).det * (M.map (Int.castRingHom ℚ)).det ≠ 0 := by
    rw [← det_mul, sympAdj_mul (transpose_map_mul_J_mul_map hM), det_smul, det_one, mul_one]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hr)
  exact right_ne_zero_of_mul h

private lemma hasMultiplier_mkOfDetNeZero (hr : r ≠ 0)
    (hM : Mᵀ * J (Fin n) ℤ * M = (r : ℤ) • J (Fin n) ℤ) :
    HasMultiplier (.mkOfDetNeZero _ (det_map_intCast_ne_zero hr hM)) r :=
  ⟨⟨⟨r, Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr), transpose_map_mul_J_mul_map hM⟩, M, rfl⟩,
    Nat.pos_of_ne_zero hr, transpose_map_mul_J_mul_map hM⟩

/-- **An element of `S` of multiplier `rs`, with `r` and `s` coprime, is the product of one of
multiplier `r` and one of multiplier `s`** (LMFDB `mf.siegel.hecke_operator`). -/
lemma HasMultiplier.exists_mul_eq (hx : HasMultiplier x (r * s)) (h : r.Coprime s) :
    ∃ y z, HasMultiplier y r ∧ HasMultiplier z s ∧ y * z = x := by
  rcases mul_ne_zero_iff.mp hx.pos.ne' with ⟨hr, hs⟩
  rcases hx.exists_intMatrix with ⟨M, hMx, hM⟩
  rcases exists_intMatrix_mul_eq_of_coprime hr hs h hM with ⟨A, B, hAB, hA, hB⟩
  refine ⟨_, _, hasMultiplier_mkOfDetNeZero hr hA, hasMultiplier_mkOfDetNeZero hs hB, Units.ext ?_⟩
  rw [← hMx, ← hAB, Matrix.map_mul]
  rfl

/-- **Every double coset of `Γ = Sp(2g, ℤ)` in `S` has a diagonal representative** (LMFDB
`mf.siegel.hecke_operator`): for a multiplier that is a prime power this is the symplectic
elementary divisor theorem, and in general the representatives of coprime factors are multiplied. -/
lemma HasMultiplier.exists_diagonal (hx : HasMultiplier x r) :
    ∃ (y : GL (Fin n ⊕ Fin n) ℚ) (d : Fin n ⊕ Fin n → ℚ), y.val = diagonal d ∧
      x ∈ doubleCoset y Γₙ Γₙ := by
  induction r using Nat.recOnPrimeCoprime generalizing x with
  | zero => exact (hx.pos.ne' rfl).elim
  | prime_pow p k hp =>
    have hp' : Fact p.Prime := ⟨hp⟩
    rcases exists_eq_elementaryCoset (.mk _ _ ⟨x, (mem_heckeMonoidAt_iff hp).mpr ⟨k, hx⟩⟩) with
      ⟨δ, a, ha, -, -, h⟩
    exact ⟨_, _, coe_elementaryDiag ha, (HeckeCoset.eq_iff.mp h).le (mem_doubleCoset_self _ _ _)⟩
  | coprime a b _ _ hab ha hb =>
    rcases hx.exists_mul_eq hab with ⟨y, z, hy, hz, rfl⟩
    rcases ha hy with ⟨y', d, hd, hy'⟩
    rcases hb hz with ⟨z', e, he, hz'⟩
    have hy'a : HasMultiplier y' a :=
      hy.of_mem_doubleCoset ((doubleCoset_eq_of_mem hy').ge (mem_doubleCoset_self _ _ _))
    have hz'b : HasMultiplier z' b :=
      hz.of_mem_doubleCoset ((doubleCoset_eq_of_mem hz').ge (mem_doubleCoset_self _ _ _))
    exact ⟨y' * z', fun i ↦ d i * e i, by rw [Units.val_mul, hd, he, diagonal_mul_diagonal],
      hy'a.doubleCoset_mul_doubleCoset_subset hz'b hab ⟨y, hy', z, hz', rfl⟩⟩

private lemma transpose_mem_heckeGamma (hx : x ∈ Γₙ) :
    (GeneralLinearGroup.transposeMulEquiv _ x).unop ∈ Γₙ := by
  rcases hx with ⟨γ, -, rfl⟩
  refine ⟨⟨γ.valᵀ, SymplecticGroup.transpose_mem γ.2⟩, trivial, Units.ext ?_⟩
  rw [GeneralLinearGroup.coe_unop_transposeMulEquiv]
  exact transpose_map

private lemma transpose_mem_doubleCoset (hx : x ∈ heckeMonoid (Fin n)) :
    (GeneralLinearGroup.transposeMulEquiv _ x).unop ∈ doubleCoset x Γₙ Γₙ := by
  rcases exists_hasMultiplier hx with ⟨r, hr⟩
  rcases hr.exists_diagonal with ⟨y, d, hd, hxy⟩
  have hy : (GeneralLinearGroup.transposeMulEquiv _ y).unop = y := by
    refine Units.ext ?_
    rw [GeneralLinearGroup.coe_unop_transposeMulEquiv, hd, diagonal_transpose]
  rw [doubleCoset_eq_of_mem hxy]
  rcases mem_doubleCoset.mp hxy with ⟨a, ha, b, hb, rfl⟩
  refine mem_doubleCoset.mpr ⟨_, transpose_mem_heckeGamma hb, _, transpose_mem_heckeGamma ha, ?_⟩
  rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, hy, mul_assoc]

variable (n) in
/-- **Transposition** as an anti-involution of `S = GSp(2g, ℚ)⁺ ∩ M(2g, ℤ)` that preserves
`Γ = Sp(2g, ℤ)` (LMFDB `mf.siegel.hecke_operator`). -/
noncomputable def transposeAntiInvolution : HeckeAntiInvolution (heckeMonoid (Fin n)) Γₙ :=
  .ofAmbient (GeneralLinearGroup.transposeMulEquiv (Fin n ⊕ Fin n)).toMonoidHom
    GeneralLinearGroup.transposeMulEquiv_transposeMulEquiv (fun _ ↦ transpose_mem_heckeGamma)
    fun _ hx ↦ by
      rcases exists_hasMultiplier hx with ⟨r, hr⟩
      exact (hr.of_mem_doubleCoset (transpose_mem_doubleCoset hx)).mem_heckeMonoid

/-- **Transposition fixes every double coset of `Γ = Sp(2g, ℤ)` in `S`** (LMFDB
`mf.siegel.hecke_operator`), as each has a diagonal representative. So the Hecke algebra of `Γ` is
commutative. -/
lemma transposeAntiInvolution_onHeckeCoset (D : HeckeCoset (heckeMonoid (Fin n)) Γₙ Γₙ) :
    (transposeAntiInvolution n).onHeckeCoset D = D := by
  induction D using HeckeCoset.induction with
  | h g =>
    rw [HeckeAntiInvolution.onHeckeCoset_mk]
    exact HeckeCoset.mk_eq_mk_of_mem (transpose_mem_doubleCoset g.2)

noncomputable instance (R : Type*) [CommRing R] : CommRing (HeckeRing (heckeMonoid (Fin n)) Γₙ R) :=
  { (inferInstance : Ring (HeckeRing (heckeMonoid (Fin n)) Γₙ R)) with
    mul_comm := HeckeCosetModule.mul_comm_of_antiInvolution R (transposeAntiInvolution n)
      transposeAntiInvolution_onHeckeCoset }

end SiegelUpperHalfSpace
