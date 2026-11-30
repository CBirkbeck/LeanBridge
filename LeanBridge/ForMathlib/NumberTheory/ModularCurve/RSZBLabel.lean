import LeanBridge.ForMathlib.NumberTheory.DirichletCharacter.LmfdbConreyIndex
import LeanBridge.ForMathlib.NumberTheory.ModularCurve.AdelicPreimage
import LeanBridge.ForMathlib.NumberTheory.ModularCurve.GenusOfOpenSubgroup
import Mathlib.LinearAlgebra.Matrix.Unique

/-!
# RSZB labels of open subgroups of `GL₂(ℤ̂)`

Rouse, Sutherland and Zureick-Brown label an open subgroup `H ≤ GL₂(ℤ̂)` with `det(H) = ℤ̂ˣ` by
`N.i.g.n` (LMFDB `gl2.label`), where `N`, `i` and `g` are the level, the index and the genus of
`H`, and `n` distinguishes the nonconjugate subgroups with the same level, index and genus. When
`det(H) ≠ ℤ̂ˣ`, the label is `M.d.m-N.i.g.n`: `M` and `d` are the level and the index of the open
subgroup `det(H) ≤ GL₁(ℤ̂) = ℤ̂ˣ`, and `m` is the position of `det(H)` among the open subgroups of
`GL₁(ℤ̂)` of level `M` and index `d`, ordered lexicographically by the lists of Conrey labels
`M.a` of the Dirichlet characters `χ_M(a, ·)` of modulus `M` whose kernels contain them; then `N`
and `i` are the level and the index of `H` relative to the inverse image of `det(H)` in `GL₂(ℤ̂)`
([RSZB], Remark 2.4.2). Subgroups of `GL₂(ℤ_ℓ)` and of `GL₂(ℤ/nℤ)` are labelled by their inverse
images in `GL₂(ℤ̂)`.

As in `LeanBridge.ForMathlib.LinearAlgebra.Matrix.GL2.Level`, `GL_n(ℤ̂)` is the product
`∏_ℓ GL_n(ℤ_ℓ)`; `GL₁(ℤ̂) = ∏_ℓ GL₁(ℤ_ℓ)` is identified with `ℤ̂ˣ = ∏_ℓ ℤ_ℓˣ` by taking the entry
of a `1 × 1` matrix, its determinant (`Matrix.GeneralLinearGroup.adelicGLOneEquiv`), so that the
levels of subgroups of `GL₁(ℤ̂)` are those of `Matrix.GeneralLinearGroup.adelicLevel`. The Conrey
labels are Tau Ceti's `TauCeti.conreyCharacter`, written with the LMFDB's indices
(`DirichletCharacter.lmfdbConreyIndex`). Neither the knowl nor the text of [RSZB] says how the
labels `M.a` of each list are ordered and compared; the code of [RSZB] (`GL1Characters` and
`GL1Label` in `groups/gl2.m`) sorts the indices `a` increasingly and orders the lists
lexicographically, among the subgroups of `(ℤ/Mℤ)ˣ` of index `d` and level `M`, and so do we. The
genus is the rational number `Matrix.GeneralLinearGroup.adelicGenus` given by the genus formula.

The tiebreaker `n` follows the ordering of [RSZB, §2.4] of the subgroups of `GL₂(ℤ/Nℤ)` with
the same level, index and genus, through their parents, orbit and class signatures and minimal
conjugates. Like the integers `c`, `m` and `n` of the labels of modular curves
(`LeanBridge.ForMathlib.NumberTheory.ModularCurve.Label`), it is a database numbering and is not
formalised.

## Main definitions

* `Matrix.GeneralLinearGroup.adelicDetSubgroup`: the subgroup `det(H)` of `GL₁(ℤ̂)`.
* `Matrix.GeneralLinearGroup.detPreimage`: the inverse image of `det(H)` in `GL₂(ℤ̂)`.
* `Matrix.GeneralLinearGroup.kernelConreyIndices`: the Conrey labels of the characters of
  modulus `M` whose kernels contain a subgroup of `GL₁(ℤ̂)`.
* `Matrix.GeneralLinearGroup.glOneOrdinal`: the ordinal `m` of an open subgroup of `GL₁(ℤ̂)`.
* `Matrix.GeneralLinearGroup.GLOneLabel`, `Matrix.GeneralLinearGroup.glOneLabel` (LMFDB
  `gl2.label`): the label `M.d.m` of an open subgroup of `GL₁(ℤ̂)`.
* `Matrix.GeneralLinearGroup.RSZBLabel`, `Matrix.GeneralLinearGroup.rszbLabel` (LMFDB
  `gl2.label`): the mathematically defined part of the RSZB label of an open subgroup of
  `GL₂(ℤ̂)`.
* `Matrix.GeneralLinearGroup.rszbLabelOfZMod`, `Matrix.GeneralLinearGroup.rszbLabelOfPadic`
  (LMFDB `gl2.label`): those of subgroups of `GL₂(ℤ/nℤ)` and of `GL₂(ℤ_ℓ)`.

## Main results

* `Matrix.GeneralLinearGroup.isOpen_adelicDetSubgroup`: the determinant of an open subgroup of
  `GL₂(ℤ̂)` is an open subgroup of `GL₁(ℤ̂)`.
* `Matrix.GeneralLinearGroup.finite_glOneSubgroups`: there are finitely many open subgroups of
  `GL₁(ℤ̂)` of a given level and index.
* `Matrix.GeneralLinearGroup.injOn_kernelConreyIndices`: the lists of Conrey labels tell the open
  subgroups of `GL₁(ℤ̂)` of level `M` apart.
* `Matrix.GeneralLinearGroup.injOn_glOneLabel`: the label `M.d.m` identifies an open subgroup of
  `GL₁(ℤ̂)`.
* `Matrix.GeneralLinearGroup.glOneLabel_top`: the label of `GL₁(ℤ̂)` is `1.1.1`.
* `Matrix.GeneralLinearGroup.glOneLabel_adelicPreimage_three_bot`: the label of the units of `ℤ̂`
  congruent to `1` modulo `3` is `3.2.1`.
* `Matrix.GeneralLinearGroup.level_rszbLabel_of_eq_top`,
  `Matrix.GeneralLinearGroup.index_rszbLabel_of_eq_top`: when `det(H) = ℤ̂ˣ`, the entries `N` and
  `i` are the level and the index of `H`.
* `Matrix.GeneralLinearGroup.index_rszbLabel_mul_index`: in general `i d = [GL₂(ℤ̂) : H]`.

## References

* [J. Rouse, A. V. Sutherland, D. Zureick-Brown, *ℓ-adic images of Galois for elliptic curves
  over ℚ*][RSZB], arXiv:2106.11141, §2.4.
* J. Rouse, A. V. Sutherland, D. Zureick-Brown, the code of [RSZB], `groups/gl2.m`,
  <https://github.com/AndrewVSutherland/ell-adic-galois-images>.
-/

open TauCeti

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R] (u : Rˣ) (H : Subgroup (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]))
  (D D' : Subgroup (∀ ℓ : Nat.Primes, GL (Fin 1) ℤ_[ℓ])) (M d : ℕ)

/-! ### `GL₁(ℤ̂)` and the determinant -/

variable (R) in
/-- The isomorphism `GL₁(R) ≃* Rˣ` taking a `1 × 1` matrix to its entry, which is its determinant
(`glOneEquiv_apply`). -/
def glOneEquiv : GL (Fin 1) R ≃* Rˣ :=
  Units.mapEquiv uniqueRingEquiv.toMulEquiv

lemma glOneEquiv_apply (g : GL (Fin 1) R) : glOneEquiv R g = det g :=
  Units.ext (det_unique (g : Matrix (Fin 1) (Fin 1) R)).symm

/-- The isomorphism `GL₁(ℤ̂) ≃* ℤ̂ˣ`, from `∏_ℓ GL₁(ℤ_ℓ)` to `∏_ℓ ℤ_ℓˣ`, taking a `1 × 1` matrix to
its entry, which is its determinant. -/
noncomputable def adelicGLOneEquiv :
    (∀ ℓ : Nat.Primes, GL (Fin 1) ℤ_[ℓ]) ≃* ∀ ℓ : Nat.Primes, ℤ_[ℓ]ˣ :=
  MulEquiv.piCongrRight fun ℓ ↦ glOneEquiv ℤ_[ℓ]

/-- The **determinant** `det(H)` of a subgroup `H ≤ GL₂(ℤ̂)`, as a subgroup of `GL₁(ℤ̂)`: the image
of `H` under the determinant `GL₂(ℤ̂) → ℤ̂ˣ` (`adelicDet`), read in `GL₁(ℤ̂)` through
`adelicGLOneEquiv`. It is open when `H` is (`isOpen_adelicDetSubgroup`). -/
noncomputable def adelicDetSubgroup : Subgroup (∀ ℓ : Nat.Primes, GL (Fin 1) ℤ_[ℓ]) :=
  (H.map adelicDet).comap adelicGLOneEquiv.toMonoidHom

/-- The **inverse image of `det(H)`** in `GL₂(ℤ̂)`: the subgroup of the `g ∈ GL₂(ℤ̂)` with
`det(g) ∈ det(H)`, which contains `H`. -/
noncomputable def detPreimage : Subgroup (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]) :=
  (H.map adelicDet).comap adelicDet

lemma adelicDetSubgroup_eq_top_iff : adelicDetSubgroup H = ⊤ ↔ H.map adelicDet = ⊤ := by
  rw [adelicDetSubgroup, ← Subgroup.comap_top adelicGLOneEquiv.toMonoidHom]
  exact (Subgroup.comap_injective adelicGLOneEquiv.surjective).eq_iff

lemma index_adelicDetSubgroup : (adelicDetSubgroup H).index = (H.map adelicDet).index :=
  (H.map adelicDet).index_comap_of_surjective adelicGLOneEquiv.surjective

lemma le_detPreimage : H ≤ detPreimage H :=
  H.le_comap_map adelicDet

lemma detPreimage_eq_top (h : H.map adelicDet = ⊤) : detPreimage H = ⊤ := by
  rw [detPreimage, h, Subgroup.comap_top]

/-- The matrix `diag(u, 1)` of `GL₂(R)`. -/
private noncomputable def diagUnitOne : GL (Fin 2) R :=
  mk'' (diagonal ![(u : R), 1]) (by simp)

private lemma det_diagUnitOne : det (diagUnitOne u) = u :=
  Units.ext <| by simp [diagUnitOne]

variable {u} in
private lemma map_diagUnitOne {S : Type*} [CommRing S] (f : R →+* S) (hu : f u = 1) :
    map f (diagUnitOne u) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagUnitOne, hu]

lemma adelicDet_surjective : Function.Surjective adelicDet :=
  fun u ↦ ⟨fun ℓ ↦ diagUnitOne (u ℓ), funext fun ℓ ↦ det_diagUnitOne (u ℓ)⟩

lemma index_detPreimage : (detPreimage H).index = (H.map adelicDet).index :=
  (H.map adelicDet).index_comap_of_surjective adelicDet_surjective

lemma map_adelicDet_top : (⊤ : Subgroup (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])).map adelicDet = ⊤ :=
  Subgroup.map_top_of_surjective _ adelicDet_surjective

/-- **The determinant of an open subgroup of `GL₂(ℤ̂)` is open** in `GL₁(ℤ̂)`: if `H` contains the
matrices congruent to `1` modulo its level `N`, then `det(H)` contains the units congruent to `1`
modulo `N`, the determinants of the matrices `diag(u, 1)`. -/
lemma isOpen_adelicDetSubgroup (hH : IsOpen (H : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]))) :
    IsOpen (adelicDetSubgroup H : Set (∀ ℓ : Nat.Primes, GL (Fin 1) ℤ_[ℓ])) := by
  have : NeZero (adelicLevel ⊤ H) :=
    ⟨(adelicLevel_pos ⊤ le_top (hH.preimage continuous_subtype_val)).ne'⟩
  have hker : (adelicReduction (adelicLevel ⊤ H)).ker ≤ H := fun g hg ↦
    (Subgroup.inf_comap_map_eq_iff le_top).mp
      (inf_comap_map_adelicReduction_adelicLevel ⊤ le_top (hH.preimage continuous_subtype_val))
      ⟨Subgroup.mem_top g, hg⟩
  refine Subgroup.isOpen_mono (fun g hg ↦ ?_) (isOpen_ker_adelicReduction (adelicLevel ⊤ H))
  rw [adelicDetSubgroup, Subgroup.mem_comap, Subgroup.mem_map]
  refine ⟨fun ℓ ↦ diagUnitOne (adelicGLOneEquiv g ℓ), hker (funext fun ℓ ↦ ?_),
    funext fun ℓ ↦ det_diagUnitOne _⟩
  have hgℓ : PadicInt.toZModPow ((adelicLevel ⊤ H).factorization ℓ) ((g ℓ).val 0 0) = 1 := by
    simpa [adelicReduction, padicReduction] using
      congr_arg (fun x : GL (Fin 1) (ZMod _) ↦ x.val 0 0)
        (congr_fun (MonoidHom.mem_ker.mp hg) ℓ)
  exact map_diagUnitOne _ hgℓ

/-! ### Open subgroups of `GL₁(ℤ̂)` and their labels -/

variable [NeZero M] in
open scoped Classical in
/-- The **Conrey labels of the characters of modulus `M` trivial on** a subgroup `D ≤ GL₁(ℤ̂)`, as
a finite set: the Conrey indices `a` (`DirichletCharacter.lmfdbConreyIndex`) of the Dirichlet
characters `χ_M(a, ·)` of modulus `M` whose kernels contain the reduction of `D` modulo `M`. -/
noncomputable def kernelConreyIndexSet : Finset ℕ :=
  (Finset.univ.filter fun a : (ZMod M)ˣ ↦ ∀ g ∈ D,
    conreyCharacter M a (det (adelicReductionZMod M g)) = 1).image
      fun a ↦ (conreyCharacter M a).lmfdbConreyIndex

/-- The **Conrey labels of the characters of modulus `M` trivial on** a subgroup `D ≤ GL₁(ℤ̂)`:
the increasing list of the Conrey indices `a` (`DirichletCharacter.lmfdbConreyIndex`) of the
Dirichlet characters `χ_M(a, ·)` of modulus `M` whose kernels contain the reduction of `D` modulo
`M`, the group of Dirichlet characters of modulus `M` that corresponds to `D`. It is empty for
`M = 0`. -/
noncomputable def kernelConreyIndices : List ℕ :=
  if h : M = 0 then [] else
    haveI : NeZero M := ⟨h⟩
    (kernelConreyIndexSet D M).sort

/-- The **open subgroups of `GL₁(ℤ̂)` of level `M` and index `d`**, which the ordinal `m` of a label
`M.d.m` numbers. They are finitely many (`finite_glOneSubgroups`). -/
def glOneSubgroups : Set (Subgroup (∀ ℓ : Nat.Primes, GL (Fin 1) ℤ_[ℓ])) :=
  {D | IsOpen (D : Set (∀ ℓ : Nat.Primes, GL (Fin 1) ℤ_[ℓ])) ∧ adelicLevel ⊤ D = M ∧ D.index = d}

/-- The **ordinal** `m` (LMFDB `gl2.label`) of an open subgroup `D ≤ GL₁(ℤ̂)` of level `M` and
index `d`: its position, counted from `1`, among the open subgroups of `GL₁(ℤ̂)` of level `M` and
index `d` (`glOneSubgroups`) ordered lexicographically by their lists of Conrey labels
(`kernelConreyIndices`), that is, one more than the number of those whose list comes before that
of `D`. -/
noncomputable def glOneOrdinal : ℕ :=
  {D' ∈ glOneSubgroups (adelicLevel ⊤ D) D.index |
    kernelConreyIndices D' (adelicLevel ⊤ D) < kernelConreyIndices D (adelicLevel ⊤ D)}.ncard + 1

/-- The **label** `M.d.m` (LMFDB `gl2.label`) of an open subgroup `D ≤ GL₁(ℤ̂) = ℤ̂ˣ`: its level
`M`, its index `d` and its ordinal `m` among the open subgroups of level `M` and index `d`. -/
structure GLOneLabel where
  /-- The level `M`. -/
  level : ℕ
  /-- The index `d`. -/
  index : ℕ
  /-- The ordinal `m`. -/
  ordinal : ℕ

/-- The **label** `M.d.m` (LMFDB `gl2.label`) of an open subgroup `D ≤ GL₁(ℤ̂)`: its level `M`
(`adelicLevel`), its index `d` and its ordinal `m` (`glOneOrdinal`). It identifies `D`
(`injOn_glOneLabel`). -/
noncomputable def glOneLabel : GLOneLabel where
  level := adelicLevel ⊤ D
  index := D.index
  ordinal := glOneOrdinal D

lemma adelicLevel_ne_zero (hD : IsOpen (D : Set (∀ ℓ : Nat.Primes, GL (Fin 1) ℤ_[ℓ]))) :
    adelicLevel ⊤ D ≠ 0 :=
  (adelicLevel_pos ⊤ le_top (hD.preimage continuous_subtype_val)).ne'

lemma adelicLevel_top {n : Type*} [Fintype n] [DecidableEq n] :
    adelicLevel ⊤ (⊤ : Subgroup (∀ ℓ : Nat.Primes, GL n ℤ_[ℓ])) = 1 := by
  have h : adelicPreimage 1 (⊤ : Subgroup (GL n (ZMod 1))) = ⊤ := Subgroup.comap_top _
  refine le_antisymm ?_ (adelicLevel_pos ⊤ le_top (isOpen_univ.preimage continuous_subtype_val))
  simpa only [h] using adelicLevel_adelicPreimage_le 1 (⊤ : Subgroup (GL n (ZMod 1)))

variable {D M} [NeZero M] in
lemma comap_map_adelicReductionZMod (hD : IsOpen (D : Set (∀ ℓ : Nat.Primes, GL (Fin 1) ℤ_[ℓ])))
    (hM : adelicLevel ⊤ D = M) :
    (D.map (adelicReductionZMod M)).comap (adelicReductionZMod M) = D := by
  subst hM
  refine Subgroup.comap_map_eq_self fun g hg ↦ (Subgroup.inf_comap_map_eq_iff le_top).mp
    (inf_comap_map_adelicReduction_adelicLevel ⊤ le_top (hD.preimage continuous_subtype_val))
    ⟨Subgroup.mem_top g, MonoidHom.mem_ker.mpr ?_⟩
  rw [← chineseRemainder_adelicReductionZMod, MonoidHom.mem_ker.mp hg, map_one]

/-- **There are finitely many open subgroups of `GL₁(ℤ̂)` of a given level and index**: an open
subgroup of level `M` is the inverse image of its reduction modulo `M`, a subgroup of the finite
group `GL₁(ℤ/Mℤ)`. -/
lemma finite_glOneSubgroups : (glOneSubgroups M d).Finite := by
  rcases eq_or_ne M 0 with rfl | hM
  · exact Set.finite_empty.subset fun D hD ↦ adelicLevel_ne_zero D hD.1 hD.2.1
  have : NeZero M := ⟨hM⟩
  have : Finite (Subgroup (GL (Fin 1) (ZMod M))) := Finite.of_injective _ SetLike.coe_injective
  refine Set.finite_univ.of_injOn (f := fun D ↦ D.map (adelicReductionZMod M))
    (fun _ _ ↦ Set.mem_univ _) fun D hD D' hD' h ↦ ?_
  rw [← comap_map_adelicReductionZMod hD.1 hD.2.1, ← comap_map_adelicReductionZMod hD'.1 hD'.2.1]
  exact congr_arg (Subgroup.comap (adelicReductionZMod M)) h

private lemma det_injective_finOne : Function.Injective (det : GL (Fin 1) R → Rˣ) :=
  fun g g' h ↦ (glOneEquiv R).injective <| by rw [glOneEquiv_apply, glOneEquiv_apply, h]

private lemma exists_dirichletCharacter_ne_one {A : Subgroup (ZMod M)ˣ} {x : (ZMod M)ˣ}
    (hx : x ∉ A) : ∃ χ : DirichletCharacter ℂ M, (∀ a ∈ A, χ a = 1) ∧ χ x ≠ 1 := by
  have hx' : QuotientGroup.mk' A x ≠ 1 := by
    rwa [ne_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have : NeZero (Monoid.exponent ((ZMod M)ˣ ⧸ A)) :=
    ⟨Monoid.exponent_ne_zero_of_finite (G := (ZMod M)ˣ ⧸ A)⟩
  rcases CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity ((ZMod M)ˣ ⧸ A) ℂ hx' with
    ⟨φ, hφ⟩
  refine ⟨MulChar.ofUnitHom (φ.comp (QuotientGroup.mk' A)), fun a ha ↦ ?_, fun h ↦ hφ ?_⟩
  · rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff a).mpr ha, map_one, Units.val_one]
  · rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply] at h
    exact Units.ext h

variable [NeZero M] in
lemma kernelConreyIndices_eq : kernelConreyIndices D M = (kernelConreyIndexSet D M).sort := by
  rw [kernelConreyIndices, dite_eq_right (NeZero.ne M)]

variable [NeZero M] in
lemma toFinset_kernelConreyIndices :
    (kernelConreyIndices D M).toFinset = kernelConreyIndexSet D M := by
  rw [kernelConreyIndices_eq, Finset.sort_toFinset]

variable [NeZero M] in
lemma mem_kernelConreyIndexSet {χ : DirichletCharacter ℂ M} :
    χ.lmfdbConreyIndex ∈ kernelConreyIndexSet D M ↔
      ∀ g ∈ D, χ (det (adelicReductionZMod M g)) = 1 := by
  classical
  rw [kernelConreyIndexSet, Finset.mem_image]
  refine ⟨fun ⟨a, ha, haχ⟩ ↦ ?_, fun h ↦ ⟨(conreyCharacter M).symm χ,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩, by simp⟩⟩
  rw [← DirichletCharacter.lmfdbConreyIndex_injective haχ]
  exact (Finset.mem_filter.mp ha).2

variable [NeZero M] in
lemma map_adelicReductionZMod_le_of_subset
    (h : kernelConreyIndexSet D M ⊆ kernelConreyIndexSet D' M) :
    D'.map (adelicReductionZMod M) ≤ D.map (adelicReductionZMod M) := by
  intro y hy
  by_contra hyD
  have hyA : det y ∉ (D.map (adelicReductionZMod M)).map det := by
    rintro ⟨z, hz, hzy⟩
    exact hyD (det_injective_finOne hzy ▸ hz)
  rcases exists_dirichletCharacter_ne_one M hyA with ⟨χ, hχA, hχy⟩
  have hχ : ∀ g ∈ D', χ (det (adelicReductionZMod M g)) = 1 :=
    (mem_kernelConreyIndexSet D' M).mp <| h <| (mem_kernelConreyIndexSet D M).mpr fun g hg ↦
      hχA _ (Subgroup.mem_map_of_mem det (Subgroup.mem_map_of_mem _ hg))
  rcases hy with ⟨g', hg', rfl⟩
  exact hχy (hχ g' hg')

/-- **The lists of Conrey labels tell the open subgroups of `GL₁(ℤ̂)` of level `M` apart**: two of
them with the same characters of modulus `M` trivial on them are equal. -/
lemma injOn_kernelConreyIndices : Set.InjOn (kernelConreyIndices · M) (glOneSubgroups M d) := by
  intro D hD D' hD' h
  have : NeZero M := ⟨hD.2.1 ▸ adelicLevel_ne_zero D hD.1⟩
  have h' : kernelConreyIndices D M = kernelConreyIndices D' M := h
  have hS : kernelConreyIndexSet D M = kernelConreyIndexSet D' M := by
    rw [← toFinset_kernelConreyIndices, h', toFinset_kernelConreyIndices]
  rw [← comap_map_adelicReductionZMod hD.1 hD.2.1, ← comap_map_adelicReductionZMod hD'.1 hD'.2.1,
    (map_adelicReductionZMod_le_of_subset D' D M hS.ge).antisymm
      (map_adelicReductionZMod_le_of_subset D D' M hS.le)]

variable {D M d} in
lemma glOneOrdinal_eq (hD : D ∈ glOneSubgroups M d) : glOneOrdinal D =
    {D' ∈ glOneSubgroups M d | kernelConreyIndices D' M < kernelConreyIndices D M}.ncard + 1 := by
  rw [glOneOrdinal, hD.2.1, hD.2.2]

lemma injOn_glOneOrdinal : Set.InjOn glOneOrdinal (glOneSubgroups M d) := by
  have hlt {D D'} (hD : D ∈ glOneSubgroups M d) (hD' : D' ∈ glOneSubgroups M d)
      (h : kernelConreyIndices D M < kernelConreyIndices D' M) :
      glOneOrdinal D < glOneOrdinal D' := by
    rw [glOneOrdinal_eq hD, glOneOrdinal_eq hD', add_lt_add_iff_right]
    exact Set.ncard_lt_ncard
      ⟨fun E hE ↦ ⟨hE.1, hE.2.trans h⟩, fun hsub ↦ (hsub ⟨hD, h⟩).2.false⟩
      ((finite_glOneSubgroups M d).subset fun _ hE ↦ hE.1)
  intro D hD D' hD' h
  rcases lt_trichotomy (kernelConreyIndices D M) (kernelConreyIndices D' M) with hl | he | hg
  · exact absurd h (hlt hD hD' hl).ne
  · exact injOn_kernelConreyIndices M d hD hD' he
  · exact absurd h (hlt hD' hD hg).ne'

/-- **The label `M.d.m` identifies an open subgroup of `GL₁(ℤ̂)`**: two open subgroups with the
same level, index and ordinal are equal. -/
lemma injOn_glOneLabel :
    Set.InjOn glOneLabel {D | IsOpen (D : Set (∀ ℓ : Nat.Primes, GL (Fin 1) ℤ_[ℓ]))} := by
  intro D hD D' hD' h
  exact injOn_glOneOrdinal (adelicLevel ⊤ D) D.index ⟨hD, rfl, rfl⟩
    ⟨hD', (congr_arg GLOneLabel.level h).symm, (congr_arg GLOneLabel.index h).symm⟩
    (congr_arg GLOneLabel.ordinal h)

/-- **The label of `GL₁(ℤ̂)` itself is `1.1.1`**: it has level `1` and index `1`, and it is the
only open subgroup of level `1`. -/
lemma glOneLabel_top : glOneLabel ⊤ = ⟨1, 1, 1⟩ := by
  have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  have htop : (⊤ : Subgroup (∀ ℓ : Nat.Primes, GL (Fin 1) ℤ_[ℓ])) ∈ glOneSubgroups 1 1 :=
    ⟨isOpen_univ, adelicLevel_top, Subgroup.index_top⟩
  have hS : {D' ∈ glOneSubgroups 1 1 | kernelConreyIndices D' 1 < kernelConreyIndices ⊤ 1} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun D' ⟨hD', hlt⟩ ↦ hlt.ne ?_
    have hmap : D'.map (adelicReductionZMod 1) = ⊤ := (Subgroup.eq_top_iff' _).mpr fun x ↦
      (Units.ext (Matrix.ext fun _ _ ↦ Subsingleton.elim _ _) : (1 : GL (Fin 1) (ZMod 1)) = x) ▸
        one_mem _
    rw [← comap_map_adelicReductionZMod hD'.1 hD'.2.1, hmap, Subgroup.comap_top]
  rw [glOneLabel, glOneOrdinal_eq htop, hS, Set.ncard_empty, adelicLevel_top, Subgroup.index_top]

/-- **The units of `ℤ̂` congruent to `1` modulo `3` have label `3.2.1`**: they form the inverse
image of the trivial subgroup of `GL₁(ℤ/3ℤ)`, of level `3` (the unit `-1` of `ℤ₃` shows that the
level is a multiple of `3`) and of index `φ(3) = 2`, and it is the only open subgroup of `GL₁(ℤ̂)`
of level `3` and index `2`. -/
lemma glOneLabel_adelicPreimage_three_bot :
    glOneLabel (adelicPreimage 3 (⊥ : Subgroup (GL (Fin 1) (ZMod 3)))) = ⟨3, 2, 1⟩ := by
  let D₃ : Subgroup (∀ ℓ : Nat.Primes, GL (Fin 1) ℤ_[ℓ]) := adelicPreimage 3 ⊥
  let three : Nat.Primes := ⟨3, Nat.prime_three⟩
  have hopen : IsOpen (D₃ : Set (∀ ℓ : Nat.Primes, GL (Fin 1) ℤ_[ℓ])) := isOpen_adelicPreimage 3 ⊥
  have hindex : D₃.index = 2 := by
    rw [index_adelicPreimage, Subgroup.index_bot, Nat.card_congr (glOneEquiv (ZMod 3)).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Nat.prime_three]
  let g : ∀ ℓ : Nat.Primes, GL (Fin 1) ℤ_[ℓ] := Pi.mulSingle three (-1)
  have hnot : g ∉ D₃ := by
    intro h
    have h1 : adelicReductionZMod 3 g = 1 := Subgroup.mem_bot.mp (Subgroup.mem_comap.mp h)
    have h3 : adelicReduction 3 g three = 1 := by
      rw [← chineseRemainder_adelicReductionZMod, h1, map_one]
      rfl
    have h3' : (-1 : ZMod (3 ^ Nat.factorization 3 3)) = 1 := by
      simpa [adelicReduction, g, padicReduction] using
        congr_arg (fun x : GL (Fin 1) (ZMod _) ↦ x.val 0 0) h3
    rw [Nat.prime_three.factorization_self] at h3'
    exact absurd h3' (by decide)
  have hlevel : adelicLevel ⊤ D₃ = 3 := by
    refine (adelicLevel_adelicPreimage_le 3 ⊥).antisymm (Nat.le_of_dvd
      (adelicLevel_pos ⊤ le_top (hopen.preimage continuous_subtype_val)) ?_)
    by_contra h3
    refine hnot ((Subgroup.inf_comap_map_eq_iff le_top).mp
      (inf_comap_map_adelicReduction_adelicLevel ⊤ le_top (hopen.preimage continuous_subtype_val))
      ⟨Subgroup.mem_top _, funext fun ℓ ↦ ?_⟩)
    rcases eq_or_ne ℓ three with rfl | hℓ
    · have : Subsingleton (ZMod ((three : ℕ) ^ (adelicLevel ⊤ D₃).factorization three)) :=
        subsingleton_zmod_of_not_dvd _ h3
      exact Units.ext (Matrix.ext fun _ _ ↦ Subsingleton.elim _ _)
    · simp [adelicReduction, g, Pi.mulSingle_eq_of_ne hℓ]
  have hS :
      {D' ∈ glOneSubgroups 3 2 | kernelConreyIndices D' 3 < kernelConreyIndices D₃ 3} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun D' ⟨hD', hlt⟩ ↦ hlt.ne ?_
    have hle : D₃ ≤ D' := by
      rw [← comap_map_adelicReductionZMod hD'.1 hD'.2.1]
      exact Subgroup.comap_mono bot_le
    have h : D₃.relIndex D' * D'.index = D₃.index := D₃.relIndex_mul_index hle
    rw [hindex, hD'.2.2] at h
    rw [(Subgroup.relIndex_eq_one.mp (by omega)).antisymm hle]
  rw [glOneLabel, glOneOrdinal_eq (D := D₃) ⟨hopen, hlevel, hindex⟩, hS, Set.ncard_empty, hlevel,
    hindex]

/-! ### The labels of open subgroups of `GL₂(ℤ̂)` -/

/-- The mathematically defined part of the **RSZB label** (LMFDB `gl2.label`) of an open subgroup
`H ≤ GL₂(ℤ̂)`: the part `N.i.g` of the label `N.i.g.n` when `det(H) = ℤ̂ˣ`, and the part
`M.d.m-N.i.g` of the label `M.d.m-N.i.g.n` otherwise. The tiebreaker `n` is a database
numbering. -/
structure RSZBLabel where
  /-- The label `M.d.m` of `det(H) ≤ GL₁(ℤ̂)` when `det(H) ≠ ℤ̂ˣ`, and `none` when
  `det(H) = ℤ̂ˣ`. -/
  detLabel : Option GLOneLabel
  /-- The level `N` of `H`, relative to the inverse image of `det(H)` in `GL₂(ℤ̂)`. -/
  level : ℕ
  /-- The index `i` of `H` in the inverse image of `det(H)` in `GL₂(ℤ̂)`. -/
  index : ℕ
  /-- The genus `g` of `H`. -/
  genus : ℚ

open scoped Classical in
/-- The mathematically defined part of the **RSZB label** (LMFDB `gl2.label`) of a subgroup `H` of
`GL₂(ℤ̂)`: when `det(H) ≠ ℤ̂ˣ`, the label `M.d.m` of `det(H)` (`glOneLabel`); the level `N` and the
index `i` of `H` relative to the inverse image `G` of `det(H)` in `GL₂(ℤ̂)` (`detPreimage`), that
is, the least `N > 0` with `H = G ∩ π_N⁻¹(π_N(H))` and `[G : H]`, which are the level and the index
of `H` when `det(H) = ℤ̂ˣ`; and the genus `g` of `H` (`adelicGenus`). -/
noncomputable def rszbLabel : RSZBLabel where
  detLabel := if H.map adelicDet = ⊤ then none else some (glOneLabel (adelicDetSubgroup H))
  level := adelicLevel (detPreimage H) H
  index := H.relIndex (detPreimage H)
  genus := adelicGenus H

/-- The **RSZB label** (LMFDB `gl2.label`) of a subgroup `K ≤ GL₂(ℤ/nℤ)`: the label `rszbLabel` of
its inverse image in `GL₂(ℤ̂)` (`adelicPreimage`), an open subgroup (`isOpen_adelicPreimage`). -/
noncomputable def rszbLabelOfZMod (n : ℕ) [NeZero n] (K : Subgroup (GL (Fin 2) (ZMod n))) :
    RSZBLabel :=
  rszbLabel (adelicPreimage n K)

/-- The **RSZB label** (LMFDB `gl2.label`) of a subgroup `K ≤ GL₂(ℤ_ℓ)`: the label `rszbLabel` of
its inverse image in `GL₂(ℤ̂) = ∏_p GL₂(ℤ_p)` under the projection to the factor at `ℓ`, an open
subgroup when `K` is open (`isOpen_comap_evalMonoidHom`). -/
noncomputable def rszbLabelOfPadic (ℓ : Nat.Primes) (K : Subgroup (GL (Fin 2) ℤ_[ℓ])) : RSZBLabel :=
  rszbLabel (K.comap (Pi.evalMonoidHom (fun p : Nat.Primes ↦ GL (Fin 2) ℤ_[p]) ℓ))

lemma isOpen_comap_evalMonoidHom (ℓ : Nat.Primes) {K : Subgroup (GL (Fin 2) ℤ_[ℓ])}
    (hK : IsOpen (K : Set (GL (Fin 2) ℤ_[ℓ]))) :
    IsOpen (K.comap (Pi.evalMonoidHom (fun p : Nat.Primes ↦ GL (Fin 2) ℤ_[p]) ℓ) :
      Set (∀ p : Nat.Primes, GL (Fin 2) ℤ_[p])) :=
  hK.preimage (continuous_pi_iff.mp continuous_id ℓ)

lemma detLabel_rszbLabel_of_eq_top (h : H.map adelicDet = ⊤) : (rszbLabel H).detLabel = none :=
  ite_eq_left h

lemma detLabel_rszbLabel_of_ne_top (h : H.map adelicDet ≠ ⊤) :
    (rszbLabel H).detLabel = some (glOneLabel (adelicDetSubgroup H)) :=
  ite_eq_right h

/-- **When `det(H) = ℤ̂ˣ`, the entry `N` of the label is the level of `H`.** -/
lemma level_rszbLabel_of_eq_top (h : H.map adelicDet = ⊤) : (rszbLabel H).level = adelicLevel ⊤ H :=
  congr_arg (adelicLevel · H) (detPreimage_eq_top H h)

/-- **When `det(H) = ℤ̂ˣ`, the entry `i` of the label is the index of `H`.** -/
lemma index_rszbLabel_of_eq_top (h : H.map adelicDet = ⊤) : (rszbLabel H).index = H.index :=
  (congr_arg H.relIndex (detPreimage_eq_top H h)).trans H.relIndex_top_right

/-- **`i d = [GL₂(ℤ̂) : H]`**: the index `i` of the label of `H`, relative to the inverse image of
`det(H)`, times the index `d` of `det(H)` in `ℤ̂ˣ` is the index of `H`. -/
lemma index_rszbLabel_mul_index : (rszbLabel H).index * (H.map adelicDet).index = H.index := by
  rw [← index_detPreimage]
  exact H.relIndex_mul_index (le_detPreimage H)

end Matrix.GeneralLinearGroup
