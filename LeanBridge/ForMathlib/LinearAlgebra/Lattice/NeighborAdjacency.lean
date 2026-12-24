import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
import TauCeti.LinearAlgebra.IntegralLattice.Neighbor.Basic
import TauCeti.NumberTheory.IntegralLattice.ClassNumber

/-!
# The `p`-neighbour adjacency matrix of a genus

Let `𝒢` be the genus of an integral lattice `L`, with classes `L₁, …, L_h`. The `p`-neighbour
adjacency graph of `𝒢` (LMFDB `lattice.pneighbor_adjacency`) is the weighted directed graph on
these classes with an edge from `L_i` to `L_j` weighted by the number of `p`-neighbours of `L_i`
(LMFDB `lattice.pneighbor`, Tau Ceti's `TauCeti.IntegralLattice.IsNeighbor`) isometric to `L_j`;
its adjacency matrix is the `p`-neighbour adjacency matrix. Here the classes are Tau Ceti's
`TauCeti.IntegralLattice.genusClasses`, the isometry classes of the lattices in the ambient space
of `L` with the genus of `L`, and the weighted graph is its matrix of weights, indexed by them.

The weights are finite: a `p`-neighbour `M` of `L` satisfies `p L ⊆ L ∩ M ⊆ M ⊆ p⁻¹ L`, and only
finitely many lattices lie between `p L` and `p⁻¹ L`. They do not depend on the representatives of
the classes: an isometry `L ≅ L'` carries the `p`-neighbours of `L` to those of `L'`, by transport
along its ambient equivalence.

At an odd prime `p` not dividing the discriminant of `L`, a `p`-neighbour `M` is determined by any
of its vectors `y` outside `L`: a vector `x ∈ L` lies in `M` exactly when `B(y, x)` is an integer,
and `M` is spanned by `L ∩ M` and `y`. Two `p`-neighbours with vectors `y`, `y'` outside `L` such
that `y' - k y ∈ L` for an integer `k` are then equal, since `2 k B(y, y' - k y)` and
`p B(y, y' - k y)` are integers; this is the uniqueness of the neighbour along an isotropic line of
`L / p L`, and it bounds the number of neighbours in computations.

## Main definitions

* `TauCeti.IntegralLattice.neighborCount`: the number of `p`-neighbours of `L` isometric to `N`.
* `TauCeti.IntegralLattice.neighborAdjacencyMatrix` (LMFDB `lattice.pneighbor_adjacency`): the
  `p`-neighbour adjacency matrix of the genus of `L`.

## Main results

* `TauCeti.IntegralLattice.finite_setOfPred_isNeighbor` (LMFDB `lattice.pneighbor_adjacency`): a
  lattice has finitely many `p`-neighbours.
* `TauCeti.IntegralLattice.neighborCount_congr_left` and
  `TauCeti.IntegralLattice.neighborCount_congr_right`: the counts depend only on isometry classes.
* `TauCeti.IntegralLattice.neighborAdjacencyMatrix_apply` (LMFDB `lattice.pneighbor_adjacency`):
  the entries of the matrix, for any representatives of the classes.
* `TauCeti.IntegralLattice.IsNeighbor.mem_carrier_iff`,
  `TauCeti.IntegralLattice.IsNeighbor.exists_add_zsmul_eq` and
  `TauCeti.IntegralLattice.IsNeighbor.eq_of_sub_zsmul_mem`: at an odd prime not dividing the
  discriminant, a `p`-neighbour is spanned by `L ∩ M` and any of its vectors outside `L`, and is
  determined by such a vector up to `L` and to multiplication by an integer.

## References

* M. Kneser, *Klassenzahlen definiter quadratischer Formen*, Arch. Math. 8 (1957), 241--250.
* J. Voight, *Kneser's method of neighbors*, arXiv:2308.11566, §3.
-/

open Module

open Submodule (IsFullLattice)

open scoped Pointwise

namespace TauCeti.IntegralLattice

variable {G V : Type*} [AddCommGroup V] [Module ℚ V] {L L' M M' N N' : IntegralLattice V} {p : ℕ}
  {x y : V}

/-! ### Finiteness of the set of neighbours -/

private lemma finite_setOfPred_le_le [AddCommGroup G] {A B : Submodule ℤ G}
    (h : A.toAddSubgroup.relIndex B.toAddSubgroup ≠ 0) :
    {P : Submodule ℤ G | A ≤ P ∧ P ≤ B}.Finite := by
  let A' : AddSubgroup B.toAddSubgroup := A.toAddSubgroup.addSubgroupOf B.toAddSubgroup
  have : A'.FiniteIndex := ⟨h⟩
  let φ : Submodule ℤ G → Set (B.toAddSubgroup ⧸ A') := fun P ↦
    (QuotientAddGroup.mk : B.toAddSubgroup → B.toAddSubgroup ⧸ A') '' {b | (b : G) ∈ P}
  have key (P P' : Submodule ℤ G) (hP : P ≤ B) (hP' : A ≤ P') (hφ : φ P = φ P') : P ≤ P' := by
    intro x hx
    have hmem : (QuotientAddGroup.mk ⟨x, hP hx⟩ : B.toAddSubgroup ⧸ A') ∈ φ P' :=
      hφ ▸ ⟨⟨x, hP hx⟩, hx, rfl⟩
    rcases hmem with ⟨b, hb, hbx⟩
    have hA : -(b : G) + x ∈ A := (QuotientAddGroup.eq.mp hbx : -b + ⟨x, hP hx⟩ ∈ A')
    simpa using P'.add_mem hb (hP' hA)
  exact (Set.toFinite _).of_finite_image fun P hP P' hP' hφ ↦
    le_antisymm (key P P' hP.2 hP'.1 hφ) (key P' P hP'.2 hP.1 hφ.symm)

lemma IsNeighbor.nsmul_mem_left (h : L.IsNeighbor M p) (hx : x ∈ L.carrier) :
    p • x ∈ L.carrier ⊓ M.carrier :=
  h.relIndex_inf_left ▸ AddSubgroup.nsmul_relIndex_mem (L.carrier ⊓ M.carrier).toAddSubgroup
    ((Submodule.mem_toAddSubgroup _).mpr hx)

lemma IsNeighbor.nsmul_mem_right (h : L.IsNeighbor M p) (hy : y ∈ M.carrier) :
    p • y ∈ L.carrier ⊓ M.carrier :=
  h.relIndex_inf_right ▸ AddSubgroup.nsmul_relIndex_mem (L.carrier ⊓ M.carrier).toAddSubgroup
    ((Submodule.mem_toAddSubgroup _).mpr hy)

variable (L p) in
/-- **A lattice has finitely many `p`-neighbours** (LMFDB `lattice.pneighbor_adjacency`): a
`p`-neighbour `M` of `L` lies between `p L` and `p⁻¹ L`, as `p L ⊆ L ∩ M` and `p M ⊆ L ∩ M`, and
only finitely many lattices with the form of `L` do. -/
lemma finite_setOfPred_isNeighbor : {M : IntegralLattice V | L.IsNeighbor M p}.Finite := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact Set.finite_empty.subset fun M hM ↦ hM.ne_zero rfl
  let a : ℚˣ := Units.mk0 p (Nat.cast_ne_zero.mpr hp)
  refine ((finite_setOfPred_le_le (A := a • L.carrier) (B := a⁻¹ • L.carrier)
    AddSubgroup.relIndex_ne_zero).subset ?_).of_finite_image
      fun M hM M' hM' hMM' ↦ IntegralLattice.ext hMM' (hM.form_eq.symm.trans hM'.form_eq)
  rintro _ ⟨M, hM, rfl⟩
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx with ⟨x', hx', rfl⟩
    have h : p • x' ∈ M.carrier := (Submodule.mem_inf.mp (hM.nsmul_mem_left hx')).2
    rwa [← Nat.cast_smul_eq_nsmul ℚ] at h
  · refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨p • y, (Submodule.mem_inf.mp (hM.nsmul_mem_right hy)).1, ?_⟩
    rw [Units.smul_def, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Units.val_inv_eq_inv_val,
      Units.val_mk0, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp), one_smul]

/-! ### Counting neighbours in an isometry class -/

variable (L N p) in
/-- The number of `p`-neighbours of `L` that are isometric to `N`: the weight of the edge from the
class of `L` to the class of `N` in the `p`-neighbour adjacency graph (LMFDB
`lattice.pneighbor_adjacency`). -/
noncomputable def neighborCount : ℕ :=
  Nat.card {M : IntegralLattice V // L.IsNeighbor M p ∧ Nonempty (Isometry M N)}

variable (L N p) in
lemma finite_setOfPred_isNeighbor_isometry :
    {M : IntegralLattice V | L.IsNeighbor M p ∧ Nonempty (Isometry M N)}.Finite :=
  (finite_setOfPred_isNeighbor L p).subset fun _ hM ↦ hM.1

private lemma transport_transport_symm (e : V ≃ₗ[ℚ] V) : (M.transport e).transport e.symm = M :=
  (M.transportIsometry e).transport_symm_eq

/-- **The counts depend only on the isometry class of the source**: an isometry `L ≅ L'` carries
the `p`-neighbours of `L` isometric to `N` bijectively to those of `L'`, by transport along its
ambient equivalence. -/
lemma neighborCount_congr_left (e : Isometry L L') :
    neighborCount L N p = neighborCount L' N p := by
  let E : IntegralLattice V ≃ IntegralLattice V :=
    ⟨(·.transport e), (·.transport (e : V ≃ₗ[ℚ] V).symm), fun _ ↦ transport_transport_symm _,
      fun _ ↦ transport_transport_symm (e : V ≃ₗ[ℚ] V).symm⟩
  refine Nat.card_congr (E.subtypeEquiv fun M ↦ ⟨fun ⟨h, ⟨f⟩⟩ ↦ ⟨?_, ⟨?_⟩⟩, fun ⟨h, ⟨f⟩⟩ ↦
    ⟨?_, ⟨(M.transportIsometry (e : V ≃ₗ[ℚ] V)).trans f⟩⟩⟩)
  · simpa only [E, Equiv.coe_fn_mk, e.transport_eq] using h.transport (e : V ≃ₗ[ℚ] V)
  · exact (M.transportIsometry (e : V ≃ₗ[ℚ] V)).symm.trans f
  · simpa only [E, Equiv.coe_fn_mk, e.transport_symm_eq, transport_transport_symm] using
      h.transport (e : V ≃ₗ[ℚ] V).symm

/-- **The counts depend only on the isometry class of the target.** -/
lemma neighborCount_congr_right (f : Isometry N N') : neighborCount L N p = neighborCount L N' p :=
  Nat.card_congr <| Equiv.subtypeEquivRight fun _ ↦
    and_congr_right fun _ ↦ ⟨fun ⟨g⟩ ↦ ⟨g.trans f⟩, fun ⟨g⟩ ↦ ⟨g.trans f.symm⟩⟩

/-! ### The adjacency matrix -/

variable (L p) in
/-- The **`p`-neighbour adjacency matrix** (LMFDB `lattice.pneighbor_adjacency`) of the genus of
`L`: indexed by the classes of the genus (`TauCeti.IntegralLattice.genusClasses`), its entry at
`(c, d)` is the number of `p`-neighbours of a representative of `c` that are isometric to a
representative of `d`. As a matrix of weights it is the `p`-neighbour adjacency graph, a weighted
directed graph on the classes; the entries do not depend on the representatives
(`TauCeti.IntegralLattice.neighborAdjacencyMatrix_apply`). -/
noncomputable def neighborAdjacencyMatrix : Matrix L.genusClasses L.genusClasses ℕ :=
  Matrix.of fun c d ↦ neighborCount c.1.out d.1.out p

/-- **The entries of the `p`-neighbour adjacency matrix, for any representatives** (LMFDB
`lattice.pneighbor_adjacency`): the entry at the classes of `M` and `N` is the number of
`p`-neighbours of `M` isometric to `N`. -/
lemma neighborAdjacencyMatrix_apply (c d : L.genusClasses) (hM : M.isometryClass = c)
    (hN : N.isometryClass = d) : L.neighborAdjacencyMatrix p c d = neighborCount M N p := by
  rcases isometryClass_eq_isometryClass_iff.mp ((isometryClass_out c.1).trans hM.symm) with ⟨e⟩
  rcases isometryClass_eq_isometryClass_iff.mp ((isometryClass_out d.1).trans hN.symm) with ⟨f⟩
  exact (neighborCount_congr_left e).trans (neighborCount_congr_right f)

/-! ### Neighbours at an odd prime not dividing the discriminant -/

private lemma eq_or_eq_of_relIndex_prime [AddGroup G] {H K J : AddSubgroup G} (hHK : H ≤ K)
    (hKJ : K ≤ J) (hp : (H.relIndex J).Prime) : K = H ∨ K = J := by
  rw [← AddSubgroup.relIndex_mul_relIndex H K J hHK hKJ, Nat.prime_mul_iff] at hp
  rcases hp with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inr (le_antisymm hKJ (AddSubgroup.relIndex_eq_one.mp h))
  · exact Or.inl (le_antisymm (AddSubgroup.relIndex_eq_one.mp h) hHK)

private lemma exists_form_eq_intCast {K : IntegralLattice V} (hx : x ∈ K.carrier)
    (hy : y ∈ K.carrier) : ∃ n : ℤ, K.form x y = n :=
  ⟨K.integralForm ⟨x, hx⟩ ⟨y, hy⟩, (K.integralForm_cast ⟨x, hx⟩ ⟨y, hy⟩).symm⟩

lemma IsNeighbor.exists_mem_notMem (h : L.IsNeighbor M p) (hp : p ≠ 1) :
    ∃ y ∈ M.carrier, y ∉ L.carrier := by
  by_contra! hML
  refine hp (h.relIndex_inf_right.symm.trans (AddSubgroup.relIndex_eq_one.mpr fun y hy ↦ ?_))
  exact ⟨hML y hy, hy⟩

/-- **Membership in a neighbour** (LMFDB `lattice.pneighbor_adjacency`): if `M` is a `p`-neighbour
of `L` for a prime `p` coprime to the discriminant of `L`, and `y ∈ M` lies outside `L`, then a
vector `x ∈ L` lies in `M` exactly when `B(y, x)` is an integer. -/
lemma IsNeighbor.mem_carrier_iff (h : L.IsNeighbor M p) (hp : p.Prime)
    (hd : p.Coprime L.discriminant) (hyM : y ∈ M.carrier) (hyL : y ∉ L.carrier)
    (hx : x ∈ L.carrier) : x ∈ M.carrier ↔ ∃ n : ℤ, L.form y x = n := by
  refine ⟨fun hxM ↦ h.form_eq ▸ exists_form_eq_intCast hyM hxM, fun ⟨n, hn⟩ ↦ ?_⟩
  let K : Submodule ℤ V := L.carrier ⊓ (1 : Submodule ℤ ℚ).comap ((L.form y).restrictScalars ℤ)
  have hK : L.carrier ⊓ M.carrier ≤ K := fun w hw ↦ ⟨hw.1, by
    rcases h.form_eq ▸ exists_form_eq_intCast hyM hw.2 with ⟨m, hm⟩
    exact Submodule.mem_one.mpr ⟨m, by simpa using hm.symm⟩⟩
  have hprime : ((L.carrier ⊓ M.carrier).toAddSubgroup.relIndex L.carrier.toAddSubgroup).Prime :=
    h.relIndex_inf_left ▸ hp
  rcases eq_or_eq_of_relIndex_prime (Submodule.toAddSubgroup_mono hK)
    (Submodule.toAddSubgroup_mono inf_le_left) hprime with hK' | hK'
  · have hxK : x ∈ K.toAddSubgroup := ⟨hx, Submodule.mem_one.mpr ⟨n, by simpa using hn.symm⟩⟩
    exact (hK' ▸ hxK).2
  · have : NeZero p := ⟨hp.ne_zero⟩
    refine (hyL ?_).elim
    have hv : (p : ℚ)⁻¹ • p • y ∈ L.carrier :=
      L.inv_smul_mem_carrier_of_forall_dvd hd (v := ⟨p • y, (h.nsmul_mem_right hyM).1⟩) fun w ↦ ?_
    · simpa [← Nat.cast_smul_eq_nsmul ℚ, hp.ne_zero] using hv
    · have hw : (w : V) ∈ K.toAddSubgroup := hK' ▸ w.2
      rcases Submodule.mem_one.mp hw.2 with ⟨m, hm⟩
      refine ⟨m, Int.cast_injective (α := ℚ) ?_⟩
      rw [integralForm_cast]
      simp only [map_nsmul, LinearMap.smul_apply, Int.cast_mul]
      simpa using congrArg ((p : ℚ) * ·) hm.symm

/-- **A neighbour is spanned by `L ∩ M` and any of its vectors outside `L`**: if `M` is a
`p`-neighbour of `L` for a prime `p` and `y ∈ M` lies outside `L`, then every `z ∈ M` is `k + n y`
with `k ∈ L ∩ M` and `n ∈ ℤ`. -/
lemma IsNeighbor.exists_add_zsmul_eq (h : L.IsNeighbor M p) (hp : p.Prime) (hyM : y ∈ M.carrier)
    (hyL : y ∉ L.carrier) {z : V} (hz : z ∈ M.carrier) :
    ∃ k ∈ L.carrier ⊓ M.carrier, ∃ n : ℤ, k + n • y = z := by
  have hle : L.carrier ⊓ M.carrier ⊔ ℤ ∙ y ≤ M.carrier :=
    sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).mpr hyM)
  have hprime : ((L.carrier ⊓ M.carrier).toAddSubgroup.relIndex M.carrier.toAddSubgroup).Prime :=
    h.relIndex_inf_right ▸ hp
  rcases eq_or_eq_of_relIndex_prime (Submodule.toAddSubgroup_mono le_sup_left)
    (Submodule.toAddSubgroup_mono hle) hprime with hK | hK
  · have hy : y ∈ (L.carrier ⊓ M.carrier ⊔ ℤ ∙ y).toAddSubgroup :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
    exact (hyL (hK ▸ hy).1).elim
  · have hz' : z ∈ (L.carrier ⊓ M.carrier ⊔ ℤ ∙ y).toAddSubgroup := hK ▸ hz
    rcases Submodule.mem_sup.mp hz' with ⟨k, hk, w, hw, rfl⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨n, rfl⟩
    exact ⟨k, hk, n, rfl⟩

/-- **Two neighbours through the same line of `L / p L` are equal** (LMFDB
`lattice.pneighbor_adjacency`): let `p` be an odd prime coprime to the discriminant of `L`, and
`M`, `M'` two `p`-neighbours of `L` with vectors `y ∈ M` and `y' ∈ M'` outside `L` such that
`y' - k y ∈ L` for an integer `k`. Then `M = M'`. -/
lemma IsNeighbor.eq_of_sub_zsmul_mem (h : L.IsNeighbor M p) (h' : L.IsNeighbor M' p) (hp : p.Prime)
    (hp₂ : p ≠ 2) (hd : p.Coprime L.discriminant) (hyM : y ∈ M.carrier) (hyL : y ∉ L.carrier)
    {y' : V} (hyM' : y' ∈ M'.carrier) (hyL' : y' ∉ L.carrier) {k : ℤ}
    (hk : y' - k • y ∈ L.carrier) : M = M' := by
  rcases (⟨y' - k • y, hk, add_sub_cancel _ _⟩ : ∃ l ∈ L.carrier, k • y + l = y') with
    ⟨l, hl, rfl⟩
  have hpy : (p : ℤ) • y ∈ L.carrier := by
    simpa only [natCast_zsmul] using (Submodule.mem_inf.mp (h.nsmul_mem_right hyM)).1
  -- `k` is prime to `p`, as `k y + l` lies outside `L`.
  have hkp : IsCoprime k p := by
    refine isCoprime_comm.mp ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr ?_)
    rintro ⟨m, rfl⟩
    refine hyL' (L.carrier.add_mem ?_ hl)
    rw [mul_comm, mul_smul]
    exact L.carrier.smul_mem m hpy
  -- The pairing of `y` with `l` is an integer: `2 k` and `p` times it are.
  have hyl : ∃ n : ℤ, L.form y l = n := by
    rcases h'.form_eq ▸ exists_form_eq_intCast hyM' hyM' with ⟨n₁, hn₁⟩
    rcases h.form_eq ▸ exists_form_eq_intCast hyM hyM with ⟨n₂, hn₂⟩
    rcases exists_form_eq_intCast hl hl with ⟨n₃, hn₃⟩
    rcases exists_form_eq_intCast hpy hl with ⟨n₄, hn₄⟩
    rcases (Odd.isCoprime_two (by exact_mod_cast (hp.odd_of_ne_two hp₂).natCast)).symm.mul_left hkp
      with ⟨a, b, hab⟩
    have hab' : (a : ℚ) * (2 * k) + b * p = 1 := by exact_mod_cast hab
    have hsymm : L.form l y = L.form y l := L.isSymm.eq l y
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul]
      at hn₁ hn₄
    refine ⟨a * (n₁ - k ^ 2 * n₂ - n₃) + b * n₄, ?_⟩
    push_cast
    linear_combination (-L.form y l) * hab' + a * hn₁ - a * k ^ 2 * hn₂ - a * hn₃ -
      a * k * hsymm + b * hn₄
  have hlM : l ∈ M.carrier := (h.mem_carrier_iff hp hd hyM hyL hl).mpr hyl
  have hy'M : k • y + l ∈ M.carrier := M.carrier.add_mem (M.carrier.smul_mem k hyM) hlM
  have hlM' : l ∈ M'.carrier := by
    refine (h'.mem_carrier_iff hp hd hyM' hyL' hl).mpr ?_
    rcases hyl with ⟨n, hn⟩
    rcases exists_form_eq_intCast hl hl with ⟨n₃, hn₃⟩
    exact ⟨k * n + n₃, by simp [hn, hn₃]⟩
  have hyinM' : y ∈ M'.carrier := by
    have hpyM' : (p : ℤ) • y ∈ M'.carrier := by
      refine (h'.mem_carrier_iff hp hd hyM' hyL' hpy).mpr ?_
      rcases h.form_eq ▸ exists_form_eq_intCast hy'M hyM with ⟨n, hn⟩
      exact ⟨p * n, by rw [map_zsmul, hn, zsmul_eq_mul, Int.cast_mul]⟩
    have hkyM' : k • y ∈ M'.carrier := by
      simpa using M'.carrier.sub_mem hyM' hlM'
    rcases hkp with ⟨a, b, hab⟩
    have hy : y = a • k • y + b • (p : ℤ) • y := by
      rw [smul_smul, smul_smul, ← add_smul, hab, one_smul]
    exact hy ▸ M'.carrier.add_mem (M'.carrier.smul_mem a hkyM') (M'.carrier.smul_mem b hpyM')
  refine IntegralLattice.ext (le_antisymm (fun z hz ↦ ?_) fun z hz ↦ ?_)
    (h.form_eq.symm.trans h'.form_eq)
  · rcases h.exists_add_zsmul_eq hp hyM hyL hz with ⟨k₀, hk₀, n, rfl⟩
    refine M'.carrier.add_mem ((h'.mem_carrier_iff hp hd hyM' hyL' hk₀.1).mpr ?_)
      (M'.carrier.smul_mem n hyinM')
    exact h.form_eq ▸ exists_form_eq_intCast hy'M hk₀.2
  · rcases h'.exists_add_zsmul_eq hp hyM' hyL' hz with ⟨k₀, hk₀, n, rfl⟩
    refine M.carrier.add_mem ((h.mem_carrier_iff hp hd hyM hyL hk₀.1).mpr ?_)
      (M.carrier.smul_mem n hy'M)
    exact h'.form_eq ▸ exists_form_eq_intCast hyinM' hk₀.2

end TauCeti.IntegralLattice
