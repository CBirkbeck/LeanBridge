import LeanBridge.ForMathlib.LinearAlgebra.Lattice.NeighborAdjacency
import TauCeti.LinearAlgebra.IntegralLattice.Neighbor.BasisChange
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import TauCeti.NumberTheory.IntegralLattice.Binary.Determinant23.Genus

/-!
# The `3`-neighbour adjacency matrix of the genus of determinant `23`

The genus of the even binary lattice `L₂ = !![4, 1; 1, 6]` (Tau Ceti's
`TauCeti.IntegralLattice.binaryDeterminant23`) consists of two classes, those of `L₂` and of
`L₁ = !![2, 1; 1, 12]` (`TauCeti.IntegralLattice.binaryDeterminant23Principal`), by Tau Ceti's
`TauCeti.IntegralLattice.genusClasses_binaryDeterminant23`. Its `3`-neighbour adjacency matrix
(LMFDB `lattice.pneighbor_adjacency`), with the classes ordered `L₁, L₂`, is `!![0, 2; 1, 1]`. So
it is not symmetric, and it has a self-edge at `L₂`: this is the example behind the knowl's remark
that the matrix need not be symmetric and can contain self-edges.

The computation lists the `3`-neighbours of both lattices, whose carriers are `ℤ²`. Since `3` is
odd and prime to `23`, a `3`-neighbour `M` of `L` is determined by any vector `y ∈ M` outside `L`
up to adding vectors of `L` and multiplying by an integer
(`TauCeti.IntegralLattice.IsNeighbor.eq_of_sub_zsmul_mem`). Writing `3 y = (a, b)`, the
integrality of the norm of `y` puts `(a, b)` on one of two lines modulo `3`:
* for `L₂`, of norm `4x² + 2xy + 6y²`, on `a ≡ 0` or `a ≡ b`, giving the neighbours spanned by
  `(-1, 1/3), (0, 1)`, with Gram matrix `!![4, 1; 1, 6]`, and by `(2/3, -1/3), (-1/3, -4/3)`, with
  Gram matrix `!![2, 1; 1, 12]`;
* for `L₁`, of norm `2x² + 2xy + 12y²`, on `a ≡ 0` or `a ≡ -b`, giving the neighbours spanned by
  `(1, 1/3), (-1, 2/3)` and by `(4/3, -1/3), (-1/3, -2/3)`, both with Gram matrix
  `!![4, 1; 1, 6]`.

## Main results

* `TauCeti.IntegralLattice.neighborAdjacencyMatrix_binaryDeterminant23_principal_principal`,
  `TauCeti.IntegralLattice.neighborAdjacencyMatrix_binaryDeterminant23_principal_det23`,
  `TauCeti.IntegralLattice.neighborAdjacencyMatrix_binaryDeterminant23_det23_principal` and
  `TauCeti.IntegralLattice.neighborAdjacencyMatrix_binaryDeterminant23_det23_det23` (LMFDB
  `lattice.pneighbor_adjacency`): the entries `0`, `2`, `1` and `1` of the `3`-neighbour adjacency
  matrix of the genus of `!![4, 1; 1, 6]`; the last one is a self-edge.
* `TauCeti.IntegralLattice.not_isSymm_neighborAdjacencyMatrix_binaryDeterminant23` (LMFDB
  `lattice.pneighbor_adjacency`): this matrix is not symmetric.

## References

* M. Kneser, *Klassenzahlen definiter quadratischer Formen*, Arch. Math. 8 (1957), 241--250.
* J. Voight, *Kneser's method of neighbors*, arXiv:2308.11566, §3.
-/

open Module

open LinearMap (BilinForm)

namespace TauCeti.IntegralLattice

/-! ### Lattices spanned by the columns of a rational matrix -/

private noncomputable def colBasis (A : Matrix (Fin 2) (Fin 2) ℚ) (hA : A.det ≠ 0) :
    Basis (Fin 2) ℚ (Fin 2 → ℚ) :=
  (Pi.basisFun ℚ (Fin 2)).map (A.toLinearEquiv' (A.invertibleOfIsUnitDet hA.isUnit))

private lemma colBasis_apply (A : Matrix (Fin 2) (Fin 2) ℚ) (hA : A.det ≠ 0) (i j : Fin 2) :
    colBasis A hA i j = A j i := by
  have h : colBasis A hA i = A.mulVec (Pi.single i 1) := by
    rw [colBasis, Basis.map_apply, Pi.basisFun_apply]
    rfl
  rw [h, Matrix.mulVec_single_one, Matrix.col_apply]

private noncomputable def latticeOfCols (A : Matrix (Fin 2) (Fin 2) ℚ) (hA : A.det ≠ 0)
    (G : Matrix (Fin 2) (Fin 2) ℤ) (hG : G.IsSymm) : IntegralLattice (Fin 2 → ℚ) :=
  ofGramMatrix (colBasis A hA) G hG

variable {A : Matrix (Fin 2) (Fin 2) ℚ} {hA : A.det ≠ 0} {G : Matrix (Fin 2) (Fin 2) ℤ}
  {hG : G.IsSymm} {L M : IntegralLattice (Fin 2 → ℚ)} {c d : binaryDeterminant23.genusClasses}

private lemma colBasis_mem_latticeOfCols (i : Fin 2) :
    colBasis A hA i ∈ (latticeOfCols A hA G hG).carrier := by
  rw [latticeOfCols, ofGramMatrix_carrier]
  exact Submodule.subset_span ⟨i, rfl⟩

private lemma form_latticeOfCols
    (hform : ∀ i j, L.form (colBasis A hA i) (colBasis A hA j) = G i j) :
    L.form = (latticeOfCols A hA G hG).form := by
  refine BilinForm.ext_basis (colBasis A hA) fun i j ↦ (hform i j).trans ?_
  rw [← integralForm_ofGramMatrix_apply (colBasis A hA) G hG i j, integralForm_cast,
    ofGramMatrix.coe_basis, ofGramMatrix.coe_basis]
  rfl

private lemma isNeighbor_latticeOfCols
    (hL : L.carrier = Submodule.span ℤ (Set.range (Pi.basisFun ℚ (Fin 2))))
    (hform : ∀ i j, L.form (colBasis A hA i) (colBasis A hA j) = G i j)
    (h3 : A.IsNeighborBasisChange 3) : L.IsNeighbor (latticeOfCols A hA G hG) 3 := by
  have hA' : (Pi.basisFun ℚ (Fin 2)).toMatrix (colBasis A hA) = A := by
    ext i j
    rw [Basis.toMatrix_apply, Pi.basisFun_repr, colBasis_apply]
  refine (isNeighbor_iff_isNeighborBasisChange (Pi.basisFun ℚ (Fin 2)) (colBasis A hA) hL
    (ofGramMatrix_carrier _ _ _) (form_latticeOfCols hform)).mpr ?_
  rw [hA']
  exact h3

private lemma nonempty_isometry_latticeOfCols {K : IntegralLattice (Fin 2 → ℚ)}
    (b : Basis (Fin 2) ℤ K) (hb : K.gramMatrix b = G) :
    Nonempty (Isometry (latticeOfCols A hA G hG) K) :=
  ⟨Isometry.ofGramMatrixEq (ofGramMatrix.basis (colBasis A hA) G hG) b
    ((gramMatrix_ofGramMatrix _ _ _).trans hb.symm)⟩

/-! ### The two lattices of the genus in coordinates -/

private def det23Gram : Matrix (Fin 2) (Fin 2) ℤ := !![4, 1; 1, 6]

private def principalGram : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 12]

private lemma det23Gram_isSymm : det23Gram.IsSymm :=
  .ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

private lemma principalGram_isSymm : principalGram.IsSymm :=
  .ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

private lemma binaryDeterminant23Principal_form_apply (x y : Fin 2 → ℚ) :
    binaryDeterminant23Principal.form x y =
      2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 12 * x 1 * y 1 := by
  have h : binaryDeterminant23Principal.form =
      (ofGramMatrix (Pi.basisFun ℚ (Fin 2)) principalGram principalGram_isSymm).form := by
    refine BilinForm.ext_basis (Pi.basisFun ℚ (Fin 2)) fun i j ↦ ?_
    rw [form_ofGramMatrix_basisFun_basisFun, Pi.basisFun_apply, Pi.basisFun_apply,
      ← coe_binaryDeterminant23PrincipalBasis, ← coe_binaryDeterminant23PrincipalBasis,
      ← integralForm_cast, ← gramMatrix_apply, gramMatrix_binaryDeterminant23PrincipalBasis]
    fin_cases i <;> fin_cases j <;> rfl
  rw [h, form_ofGramMatrix_basisFun_apply]
  simp [principalGram]
  ring1

private lemma binaryDeterminant23Principal_carrier : binaryDeterminant23Principal.carrier =
    Submodule.span ℤ (Set.range (Pi.basisFun ℚ (Fin 2))) := by
  ext x
  rw [mem_binaryDeterminant23Principal_carrier_iff, ← ofGramMatrix_carrier _ principalGram
    principalGram_isSymm, mem_ofGramMatrix_basisFun_carrier_iff]

private lemma coprime_three_discriminant_binaryDeterminant23 :
    (3 : ℕ).Coprime binaryDeterminant23.discriminant := by
  rw [discriminant_def, binaryDeterminant23_determinant]
  norm_num

private lemma coprime_three_discriminant_binaryDeterminant23Principal :
    (3 : ℕ).Coprime binaryDeterminant23Principal.discriminant := by
  rw [discriminant_def, binaryDeterminant23Principal_determinant]
  norm_num

-- A `3`-neighbour of a lattice with carrier `ℤ²` has a vector `y` outside it, with `3 y = (a, b)`
-- integral and the norm of `y` integral.
private lemma exists_coords_of_isNeighbor (hL : ∀ x, x ∈ L.carrier ↔ ∀ i, ∃ n : ℤ, (n : ℚ) = x i)
    (h : L.IsNeighbor M 3) :
    ∃ y ∈ M.carrier, y ∉ L.carrier ∧ ∃ a b n : ℤ, (a : ℚ) = 3 * y 0 ∧ (b : ℚ) = 3 * y 1 ∧
      L.form y y = n := by
  rcases h.exists_mem_notMem (by norm_num) with ⟨y, hyM, hyL⟩
  have h3 : 3 • y ∈ L.carrier := (Submodule.mem_inf.mp (h.nsmul_mem_right hyM)).1
  rcases (hL _).mp h3 0 with ⟨a, ha⟩
  rcases (hL _).mp h3 1 with ⟨b, hb⟩
  simp only [nsmul_eq_mul] at ha hb
  exact ⟨y, hyM, hyL, a, b, M.integralForm ⟨y, hyM⟩ ⟨y, hyM⟩, ha, hb,
    by rw [h.form_eq, integralForm_cast]⟩

private lemma notMem_carrier_of_three_mul {x : Fin 2 → ℚ}
    (hL : ∀ x, x ∈ L.carrier ↔ ∀ i, ∃ n : ℤ, (n : ℚ) = x i) {i : Fin 2} {m : ℤ}
    (hx : 3 * x i = m) (hm : ¬(3 : ℤ) ∣ m) : x ∉ L.carrier := by
  intro h
  rcases (hL x).mp h i with ⟨n, hn⟩
  refine hm ⟨n, ?_⟩
  have h' : (m : ℚ) = 3 * n := by rw [← hx, ← hn]
  exact_mod_cast h'

/-! ### The `3`-neighbours of `!![4, 1; 1, 6]` -/

private lemma det_ne_zero₁ : (!![-1, 0; 1 / 3, 1] : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by
  norm_num

private lemma det_ne_zero₂ :
    (!![2 / 3, -1 / 3; -1 / 3, -4 / 3] : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by
  norm_num

/-- The `3`-neighbour of `L₂` along `a ≡ 0`, isometric to `L₂`. -/
private noncomputable def det23Neighbor₁ : IntegralLattice (Fin 2 → ℚ) :=
  latticeOfCols _ det_ne_zero₁ det23Gram det23Gram_isSymm

/-- The `3`-neighbour of `L₂` along `a ≡ b`, isometric to `L₁`. -/
private noncomputable def det23Neighbor₂ : IntegralLattice (Fin 2 → ℚ) :=
  latticeOfCols _ det_ne_zero₂ principalGram principalGram_isSymm

private lemma isNeighbor_det23Neighbor₁ : binaryDeterminant23.IsNeighbor det23Neighbor₁ 3 :=
  isNeighbor_latticeOfCols binaryDeterminant23_carrier
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [binaryDeterminant23_form_apply, colBasis_apply, det23Gram] <;> norm_num)
    (by decide +kernel)

private lemma isNeighbor_det23Neighbor₂ : binaryDeterminant23.IsNeighbor det23Neighbor₂ 3 :=
  isNeighbor_latticeOfCols binaryDeterminant23_carrier
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [binaryDeterminant23_form_apply, colBasis_apply, principalGram] <;> norm_num)
    (by decide +kernel)

private lemma det23_cases :
    ∀ r s n : ZMod 3, 4 * r ^ 2 + 2 * r * s + 6 * s ^ 2 = 9 * n → r = 0 ∨ r = s := by
  decide

private lemma eq_or_eq_of_isNeighbor_binaryDeterminant23 (h : binaryDeterminant23.IsNeighbor M 3) :
    M = det23Neighbor₁ ∨ M = det23Neighbor₂ := by
  rcases exists_coords_of_isNeighbor mem_binaryDeterminant23_carrier_iff h with
    ⟨y, hyM, hyL, a, b, n, ha, hb, hn⟩
  rw [binaryDeterminant23_form_apply] at hn
  have heq : 4 * a ^ 2 + 2 * a * b + 6 * b ^ 2 = 9 * n := by
    have h' : ((4 * a ^ 2 + 2 * a * b + 6 * b ^ 2 : ℤ) : ℚ) = ((9 * n : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, ← hn]
      ring1
    exact_mod_cast h'
  have hmod : (4 * a ^ 2 + 2 * a * b + 6 * b ^ 2 : ZMod 3) = 9 * n := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) heq
  rcases det23_cases _ _ _ hmod with h0 | h1
  · rcases (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h0 with ⟨c, rfl⟩
    refine Or.inl (isNeighbor_det23Neighbor₁.eq_of_sub_zsmul_mem h Nat.prime_three (by norm_num)
      coprime_three_discriminant_binaryDeterminant23 (colBasis_mem_latticeOfCols 0)
      (notMem_carrier_of_three_mul mem_binaryDeterminant23_carrier_iff (i := 1) (m := 1)
        (by norm_num [colBasis_apply]) (by norm_num)) hyM hyL (k := b) ?_).symm
    refine (mem_binaryDeterminant23_carrier_iff _).mpr fun i ↦ ?_
    push_cast at ha
    fin_cases i
    · exact ⟨c + b, by simp [colBasis_apply]; linarith⟩
    · exact ⟨0, by simp [colBasis_apply]; linarith⟩
  · rcases (ZMod.intCast_eq_intCast_iff_dvd_sub a b 3).mp h1 with ⟨c, hc⟩
    refine Or.inr (isNeighbor_det23Neighbor₂.eq_of_sub_zsmul_mem h Nat.prime_three (by norm_num)
      coprime_three_discriminant_binaryDeterminant23 (colBasis_mem_latticeOfCols 1)
      (notMem_carrier_of_three_mul mem_binaryDeterminant23_carrier_iff (i := 0) (m := -1)
        (by norm_num [colBasis_apply]) (by norm_num)) hyM hyL (k := -a) ?_).symm
    refine (mem_binaryDeterminant23_carrier_iff _).mpr fun i ↦ ?_
    have hc' : (b : ℚ) - a = 3 * c := by exact_mod_cast hc
    fin_cases i
    · exact ⟨0, by simp [colBasis_apply]; linarith⟩
    · exact ⟨c - a, by simp [colBasis_apply]; linarith⟩

/-! ### The `3`-neighbours of `!![2, 1; 1, 12]` -/

private lemma det_ne_zero₃ : (!![1, -1; 1 / 3, 2 / 3] : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by
  norm_num

private lemma det_ne_zero₄ :
    (!![4 / 3, -1 / 3; -1 / 3, -2 / 3] : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by
  norm_num

/-- The `3`-neighbour of `L₁` along `a ≡ 0`, isometric to `L₂`. -/
private noncomputable def principalNeighbor₁ : IntegralLattice (Fin 2 → ℚ) :=
  latticeOfCols _ det_ne_zero₃ det23Gram det23Gram_isSymm

/-- The `3`-neighbour of `L₁` along `a ≡ -b`, isometric to `L₂`. -/
private noncomputable def principalNeighbor₂ : IntegralLattice (Fin 2 → ℚ) :=
  latticeOfCols _ det_ne_zero₄ det23Gram det23Gram_isSymm

private lemma isNeighbor_principalNeighbor₁ :
    binaryDeterminant23Principal.IsNeighbor principalNeighbor₁ 3 :=
  isNeighbor_latticeOfCols binaryDeterminant23Principal_carrier
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [binaryDeterminant23Principal_form_apply, colBasis_apply, det23Gram] <;> norm_num)
    (by decide +kernel)

private lemma isNeighbor_principalNeighbor₂ :
    binaryDeterminant23Principal.IsNeighbor principalNeighbor₂ 3 :=
  isNeighbor_latticeOfCols binaryDeterminant23Principal_carrier
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [binaryDeterminant23Principal_form_apply, colBasis_apply, det23Gram] <;> norm_num)
    (by decide +kernel)

private lemma principal_cases :
    ∀ r s n : ZMod 3, 2 * r ^ 2 + 2 * r * s + 12 * s ^ 2 = 9 * n → r = 0 ∨ r = -s := by
  decide

private lemma eq_or_eq_of_isNeighbor_binaryDeterminant23Principal
    (h : binaryDeterminant23Principal.IsNeighbor M 3) :
    M = principalNeighbor₁ ∨ M = principalNeighbor₂ := by
  rcases exists_coords_of_isNeighbor mem_binaryDeterminant23Principal_carrier_iff h with
    ⟨y, hyM, hyL, a, b, n, ha, hb, hn⟩
  rw [binaryDeterminant23Principal_form_apply] at hn
  have heq : 2 * a ^ 2 + 2 * a * b + 12 * b ^ 2 = 9 * n := by
    have h' : ((2 * a ^ 2 + 2 * a * b + 12 * b ^ 2 : ℤ) : ℚ) = ((9 * n : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, ← hn]
      ring1
    exact_mod_cast h'
  have hmod : (2 * a ^ 2 + 2 * a * b + 12 * b ^ 2 : ZMod 3) = 9 * n := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) heq
  rcases principal_cases _ _ _ hmod with h0 | h1
  · rcases (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h0 with ⟨c, rfl⟩
    refine Or.inl (isNeighbor_principalNeighbor₁.eq_of_sub_zsmul_mem h Nat.prime_three
      (by norm_num) coprime_three_discriminant_binaryDeterminant23Principal
      (colBasis_mem_latticeOfCols 0) (notMem_carrier_of_three_mul
        mem_binaryDeterminant23Principal_carrier_iff (i := 1) (m := 1)
        (by norm_num [colBasis_apply]) (by norm_num)) hyM hyL (k := b) ?_).symm
    refine (mem_binaryDeterminant23Principal_carrier_iff _).mpr fun i ↦ ?_
    push_cast at ha
    fin_cases i
    · exact ⟨c - b, by simp [colBasis_apply]; linarith⟩
    · exact ⟨0, by simp [colBasis_apply]; linarith⟩
  · have h1' : (a : ZMod 3) = ((-b : ℤ) : ZMod 3) := by
      push_cast
      exact h1
    rcases (ZMod.intCast_eq_intCast_iff_dvd_sub a (-b) 3).mp h1' with ⟨c, hc⟩
    refine Or.inr (isNeighbor_principalNeighbor₂.eq_of_sub_zsmul_mem h Nat.prime_three
      (by norm_num) coprime_three_discriminant_binaryDeterminant23Principal
      (colBasis_mem_latticeOfCols 0) (notMem_carrier_of_three_mul
        mem_binaryDeterminant23Principal_carrier_iff (i := 0) (m := 4)
        (by norm_num [colBasis_apply]) (by norm_num)) hyM hyL (k := -b) ?_).symm
    refine (mem_binaryDeterminant23Principal_carrier_iff _).mpr fun i ↦ ?_
    have hc' : -(b : ℚ) - a = 3 * c := by exact_mod_cast hc
    fin_cases i
    · exact ⟨b - c, by simp [colBasis_apply]; linarith⟩
    · exact ⟨0, by simp [colBasis_apply]; linarith⟩

-- The vectors `(1, 1/3)` of the first neighbour and `(4/3, -1/3)` of the second pair to `13/9`,
-- so they do not lie in one integral lattice.
private lemma principalNeighbor₁_ne_principalNeighbor₂ :
    principalNeighbor₁ ≠ principalNeighbor₂ := by
  intro h
  have h₁ : colBasis _ det_ne_zero₃ 0 ∈ principalNeighbor₁.carrier := colBasis_mem_latticeOfCols 0
  have h₂ : colBasis _ det_ne_zero₄ 0 ∈ principalNeighbor₂.carrier := colBasis_mem_latticeOfCols 0
  rw [h] at h₁
  have hval : binaryDeterminant23Principal.form (colBasis _ det_ne_zero₃ 0)
      (colBasis _ det_ne_zero₄ 0) = 13 / 9 := by
    rw [binaryDeterminant23Principal_form_apply]
    norm_num [colBasis_apply]
  have hform : (principalNeighbor₂.integralForm ⟨_, h₁⟩ ⟨_, h₂⟩ : ℚ) = 13 / 9 := by
    rw [integralForm_cast, ← isNeighbor_principalNeighbor₂.form_eq]
    exact hval
  have h9 : ((9 * principalNeighbor₂.integralForm ⟨_, h₁⟩ ⟨_, h₂⟩ : ℤ) : ℚ) = 13 := by
    push_cast
    rw [hform]
    norm_num
  have h9' : 9 * principalNeighbor₂.integralForm ⟨_, h₁⟩ ⟨_, h₂⟩ = 13 := by exact_mod_cast h9
  omega

/-! ### The adjacency matrix -/

private lemma neighborCount_det23_det23 :
    neighborCount binaryDeterminant23 binaryDeterminant23 3 = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨det23Neighbor₁, isNeighbor_det23Neighbor₁,
    nonempty_isometry_latticeOfCols binaryDeterminant23Basis gramMatrix_binaryDeterminant23Basis⟩,
    fun ⟨M, hM, ⟨f⟩⟩ ↦ Subtype.ext ?_⟩
  rcases eq_or_eq_of_isNeighbor_binaryDeterminant23 hM with rfl | rfl
  · rfl
  · rcases nonempty_isometry_latticeOfCols (A := !![2 / 3, -1 / 3; -1 / 3, -4 / 3])
      (hA := det_ne_zero₂) (hG := principalGram_isSymm) binaryDeterminant23PrincipalBasis
      gramMatrix_binaryDeterminant23PrincipalBasis with ⟨g⟩
    exact isEmptyElim (g.symm.trans f)

private lemma neighborCount_det23_principal :
    neighborCount binaryDeterminant23 binaryDeterminant23Principal 3 = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨det23Neighbor₂, isNeighbor_det23Neighbor₂,
    nonempty_isometry_latticeOfCols binaryDeterminant23PrincipalBasis
      gramMatrix_binaryDeterminant23PrincipalBasis⟩, fun ⟨M, hM, ⟨f⟩⟩ ↦ Subtype.ext ?_⟩
  rcases eq_or_eq_of_isNeighbor_binaryDeterminant23 hM with rfl | rfl
  · rcases nonempty_isometry_latticeOfCols (A := !![-1, 0; 1 / 3, 1]) (hA := det_ne_zero₁)
      (hG := det23Gram_isSymm) binaryDeterminant23Basis gramMatrix_binaryDeterminant23Basis
      with ⟨g⟩
    exact isEmptyElim (f.symm.trans g)
  · rfl

private lemma neighborCount_principal_det23 :
    neighborCount binaryDeterminant23Principal binaryDeterminant23 3 = 2 := by
  refine Nat.card_eq_two_iff.mpr ⟨⟨principalNeighbor₁, isNeighbor_principalNeighbor₁,
    nonempty_isometry_latticeOfCols binaryDeterminant23Basis gramMatrix_binaryDeterminant23Basis⟩,
    ⟨principalNeighbor₂, isNeighbor_principalNeighbor₂,
      nonempty_isometry_latticeOfCols binaryDeterminant23Basis
        gramMatrix_binaryDeterminant23Basis⟩,
    fun h ↦ principalNeighbor₁_ne_principalNeighbor₂ (congrArg Subtype.val h), ?_⟩
  ext ⟨M, hM, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true, Subtype.ext_iff]
  exact eq_or_eq_of_isNeighbor_binaryDeterminant23Principal hM

private lemma neighborCount_principal_principal :
    neighborCount binaryDeterminant23Principal binaryDeterminant23Principal 3 = 0 := by
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨M, hM, ⟨f⟩⟩ ↦ ?_⟩)
  rcases eq_or_eq_of_isNeighbor_binaryDeterminant23Principal hM with rfl | rfl
  · rcases nonempty_isometry_latticeOfCols (A := !![1, -1; 1 / 3, 2 / 3]) (hA := det_ne_zero₃)
      (hG := det23Gram_isSymm) binaryDeterminant23Basis gramMatrix_binaryDeterminant23Basis
      with ⟨g⟩
    exact isEmptyElim (f.symm.trans g)
  · rcases nonempty_isometry_latticeOfCols (A := !![4 / 3, -1 / 3; -1 / 3, -2 / 3])
      (hA := det_ne_zero₄) (hG := det23Gram_isSymm) binaryDeterminant23Basis
      gramMatrix_binaryDeterminant23Basis with ⟨g⟩
    exact isEmptyElim (f.symm.trans g)

/-- **The `3`-neighbour adjacency matrix of the genus of `!![4, 1; 1, 6]`, entry `(L₁, L₁)`**
(LMFDB `lattice.pneighbor_adjacency`): no `3`-neighbour of `!![2, 1; 1, 12]` is isometric to it. -/
lemma neighborAdjacencyMatrix_binaryDeterminant23_principal_principal
    (hc : binaryDeterminant23Principal.isometryClass = c)
    (hd : binaryDeterminant23Principal.isometryClass = d) :
    binaryDeterminant23.neighborAdjacencyMatrix 3 c d = 0 :=
  (neighborAdjacencyMatrix_apply c d hc hd).trans neighborCount_principal_principal

/-- **The `3`-neighbour adjacency matrix of the genus of `!![4, 1; 1, 6]`, entry `(L₁, L₂)`**
(LMFDB `lattice.pneighbor_adjacency`): `!![2, 1; 1, 12]` has two `3`-neighbours isometric to
`!![4, 1; 1, 6]`. -/
lemma neighborAdjacencyMatrix_binaryDeterminant23_principal_det23
    (hc : binaryDeterminant23Principal.isometryClass = c)
    (hd : binaryDeterminant23.isometryClass = d) :
    binaryDeterminant23.neighborAdjacencyMatrix 3 c d = 2 :=
  (neighborAdjacencyMatrix_apply c d hc hd).trans neighborCount_principal_det23

/-- **The `3`-neighbour adjacency matrix of the genus of `!![4, 1; 1, 6]`, entry `(L₂, L₁)`**
(LMFDB `lattice.pneighbor_adjacency`): `!![4, 1; 1, 6]` has one `3`-neighbour isometric to
`!![2, 1; 1, 12]`. -/
lemma neighborAdjacencyMatrix_binaryDeterminant23_det23_principal
    (hc : binaryDeterminant23.isometryClass = c)
    (hd : binaryDeterminant23Principal.isometryClass = d) :
    binaryDeterminant23.neighborAdjacencyMatrix 3 c d = 1 :=
  (neighborAdjacencyMatrix_apply c d hc hd).trans neighborCount_det23_principal

/-- **The `3`-neighbour adjacency matrix of the genus of `!![4, 1; 1, 6]` has a self-edge**
(LMFDB `lattice.pneighbor_adjacency`): its entry `(L₂, L₂)` is `1`, as `!![4, 1; 1, 6]` has one
`3`-neighbour isometric to itself. -/
lemma neighborAdjacencyMatrix_binaryDeterminant23_det23_det23
    (hc : binaryDeterminant23.isometryClass = c) (hd : binaryDeterminant23.isometryClass = d) :
    binaryDeterminant23.neighborAdjacencyMatrix 3 c d = 1 :=
  (neighborAdjacencyMatrix_apply c d hc hd).trans neighborCount_det23_det23

/-- **The `3`-neighbour adjacency matrix of the genus of `!![4, 1; 1, 6]` is not symmetric**
(LMFDB `lattice.pneighbor_adjacency`): its entries `(L₁, L₂)` and `(L₂, L₁)` are `2` and `1`. -/
lemma not_isSymm_neighborAdjacencyMatrix_binaryDeterminant23 :
    ¬(binaryDeterminant23.neighborAdjacencyMatrix 3).IsSymm := by
  intro h
  let c₁ : binaryDeterminant23.genusClasses := ⟨_, isometryClass_mem_genusClasses_iff.mpr
    sameGenus_binaryDeterminant23_binaryDeterminant23Principal⟩
  let c₂ : binaryDeterminant23.genusClasses :=
    ⟨_, binaryDeterminant23.isometryClass_mem_genusClasses⟩
  have h₁ : binaryDeterminant23.neighborAdjacencyMatrix 3 c₁ c₂ = 2 :=
    neighborAdjacencyMatrix_binaryDeterminant23_principal_det23 rfl rfl
  have h₂ : binaryDeterminant23.neighborAdjacencyMatrix 3 c₂ c₁ = 1 :=
    neighborAdjacencyMatrix_binaryDeterminant23_det23_principal rfl rfl
  rw [← h.apply, h₂] at h₁
  omega

end TauCeti.IntegralLattice
