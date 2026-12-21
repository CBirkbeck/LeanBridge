import LeanBridge.ForMathlib.RepresentationTheory.FiniteFieldSpecialisation
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.NumberTheory.MulChar.Injective
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.VirtualCharacter
import TauCeti.RepresentationTheory.Charpoly
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Artin
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Invariants

/-!
# The Brauer lift of a representation over a finite field

Let `ρ` be a representation of a group `G` on a finite-dimensional vector space `V` over a field
`k`, let `F` be an extension of `k` and `χ : F → ℂ` a multiplicative character. The *Brauer lift* of
`ρ` along `χ` is the function on `G` whose value at `g` is the sum of `χ(λ)` over the eigenvalues
`λ` of `ρ(g)` in `F`, counted with multiplicity.

If `k` is finite and `F` is algebraically closed, the Brauer lift is a virtual character of `G`, a
difference of characters of complex representations: this is Green's theorem on the general linear
groups over finite fields, which Tau Ceti proves. If `χ` is injective, `G` is finite and its order
is nonzero in `k`, the values of the Brauer lift add up to `|G| dim V^G`, as those of the character
of a complex representation do. For cyclic `G` this is a computation with the eigenvalues of a
generator, and Artin's induction theorem in the Grothendieck group of `k[G]`-modules reduces the
general case to the cyclic subgroups of `G`.

So for a finite group `G` and a finite field `k` there are complex representations `A` and `B` of
`G` with `dim V^H + dim B^H = dim A^H` for every subgroup `H` of `G` whose order is nonzero in `k`.
The same holds over every field `k`, as `ρ` specialises to a finite field without changing the
dimensions `dim V^H` (`Representation.finrank_invariants_specialisation`). This carries the
integrality of the Artin conductor from complex representations to mod-`ℓ` Galois representations
(LMFDB `modlgal.conductor`, `Representation.natCast_floor_conductorExponent`).

## Main definitions

* `Representation.brauerLift`: the Brauer lift of `ρ` along `χ`.

## Main results

* `Representation.brauerLift_mem_virtualCharacters`: over a finite field, the Brauer lift is a
  virtual character.
* `Representation.sum_brauerLift_of_isCyclic`: for cyclic `G` of order nonzero in `k`, the values of
  the Brauer lift along an injective character add up to `|G| dim V^G`.
* `Representation.natCard_mul_finrank_invariants_eq_finsum`: Artin's induction theorem for the
  dimensions of invariants, `|G| dim V^G = ∑_C a(C) |C| dim V^C` for `G` of order nonzero in `k`.
* `Representation.sum_brauerLift`: the values of the Brauer lift along an injective character add up
  to `|G| dim V^G` for every finite `G` of order nonzero in `k`.
* `Representation.exists_fdRep_finrank_invariants_add_eq`: over any field, the dimensions `dim V^H`,
  for the subgroups `H` of order nonzero in `k`, are the differences of those of two complex
  representations.

## References

* J. A. Green, *The characters of the finite general linear groups*, Transactions of the American
  Mathematical Society 80 (1955), 402–447.
* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42, Springer
  (1977), Chapters 9 and 18.
-/

open Module Polynomial TauCeti

open scoped MonoidAlgebra

universe u

namespace Representation

variable {k Γ : Type u} {F G V : Type*} [Field k] [Field F] [Algebra k F] [Group G] [Group Γ]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] {χ : MulChar F ℂ} (ρ : Representation k G V)
  (W : FDRep k Γ)

variable (χ) in
/-- The **Brauer lift** of a representation `ρ` of a group `G` over a field `k`, along a
multiplicative character `χ : F → ℂ` of an extension `F` of `k`: the function on `G` whose value at
`g` is the sum of `χ(λ)` over the roots `λ` in `F` of the characteristic polynomial of `ρ(g)`,
counted with multiplicity. -/
noncomputable def brauerLift (g : G) : ℂ :=
  (((ρ g).charpoly.aroots F).map χ).sum

variable (χ) in
/-- **Green's theorem**: the Brauer lift of a representation over a finite field is a virtual
character, an integral combination of characters of complex representations. In a basis of `V` it is
the pullback along `G → GL_n(k)` of a class function which Tau Ceti shows to be a virtual character
of `GL_n(k)`. -/
lemma brauerLift_mem_virtualCharacters [Finite k] [IsAlgClosed F] :
    ρ.brauerLift χ ∈ virtualCharacters ℂ G := by
  let φ : G →* Matrix.GeneralLinearGroup (Fin (finrank k V)) k :=
    ((LinearMap.toMatrixAlgEquiv (finBasis k V)).toMonoidHom.comp ρ).toHomUnits
  have h : ρ.brauerLift χ =
      ((HallAlgebra.eigenvalueSum F χ).toClassFunction (Fin (finrank k V))).val ∘ φ := by
    funext g
    rw [Function.comp_apply, HallAlgebra.toClassFunction_apply, HallAlgebra.eigenvalueSum_ofEnd,
      Matrix.toLin'_apply', Matrix.charpoly_mulVecLin]
    exact congrArg (fun P : k[X] ↦ ((P.aroots F).map χ).sum)
      (LinearMap.charpoly_toMatrix (ρ g) (finBasis k V)).symm
  rw [h]
  exact comp_mem_virtualCharacters φ
    (HallAlgebra.toClassFunction_mem_virtualCharacters χ.eigenvalueSum_mem_virtualCharSubring _)

/-- **The sum of the Brauer lift over a cyclic group**: if `χ` is injective and the order `n` of the
cyclic group `G` is nonzero in `k`, the values of the Brauer lift add up to `n dim V^G`. The
eigenvalues `λ` of `ρ(c)`, for a generator `c`, are `n`-th roots of unity, so `∑_i χ(λ)^i` vanishes
unless `λ = 1`, and the multiplicity of the eigenvalue `1` is `dim V^G` as `ρ(c)` is semisimple. -/
lemma sum_brauerLift_of_isCyclic [IsAlgClosed F] [Fintype G] [IsCyclic G]
    (hχ : Function.Injective χ) (hG : (Nat.card G : k) ≠ 0) :
    ∑ g, ρ.brauerLift χ g = Nat.card G * finrank k ρ.invariants := by
  classical
  rcases IsCyclic.exists_generator (α := G) with ⟨c, hc⟩
  have hρ : ρ c ^ Nat.card G = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
  let s : Multiset F := (ρ c).charpoly.aroots F
  have hcount : s.count 1 = finrank k ρ.invariants := by
    have hinv : ρ.invariants = End.eigenspace (ρ c) 1 := by
      ext v
      rw [ρ.mem_invariants_iff_of_forall_mem_zpowers c hc, End.mem_eigenspace_iff, one_smul]
    rw [hinv,
      ← (End.isSemisimple_of_pow_eq_one hG hρ).isFinitelySemisimple.rootMultiplicity_charpoly,
      eq_rootMultiplicity_map (algebraMap k F).injective, map_one, ← count_roots, ← aroots_def]
  have hsum (x : F) (hx1 : x ≠ 1) (hx : x ∈ s) : ∑ i ∈ Finset.range (Nat.card G), χ x ^ i = 0 := by
    have h : aeval x (X ^ Nat.card G - 1 : k[X]) = 0 :=
      LinearMap.aeval_eq_zero_of_mem_aroots_of_aeval_eq_zero _
        (by rw [map_sub, map_pow, aeval_X, hρ, map_one, sub_self]) hx
    rw [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at h
    rw [geom_sum_eq fun h1 ↦ hx1 (hχ (h1.trans χ.map_one.symm)), ← map_pow, h, map_one, sub_self,
      zero_div]
  have hlift (i : ℕ) : ρ.brauerLift χ (c ^ i) = (s.map fun x ↦ χ x ^ i).sum := by
    simp [brauerLift, LinearMap.aroots_charpoly_pow _ (IsAlgClosed.splits _), s]
  rw [← sum_range_orderOf_eq_sum c hc, orderOf_eq_card_of_forall_mem_zpowers hc,
    Finset.sum_congr rfl fun i _ ↦ hlift i]
  refine (Multiset.sum_map_sum_map _ s).trans ((Multiset.sum_map_eq_nsmul_single 1 hsum).trans ?_)
  simp [hcount, mul_comm]

/-- **Artin's induction theorem for the dimensions of invariants**: for a representation `W` of a
finite group `Γ` whose order is nonzero in `k`, `|Γ| dim W^Γ = ∑_C a(C) |C| dim W^C`, where the
Artin coefficient `a(C)` vanishes unless the subgroup `C` is cyclic. It is Artin's induction
identity in the Grothendieck group of `k[Γ]`-modules, as a representation induced from `C` has the
invariants of `C`. -/
lemma natCard_mul_finrank_invariants_eq_finsum [Finite Γ] (hΓ : (Nat.card Γ : k) ≠ 0) :
    (Nat.card Γ : ℤ) * finrank k (invariants W.ρ) = ∑ᶠ C : Subgroup Γ,
      C.artinCoeff * Nat.card C * finrank k (invariants (W.ρ.comp C.subtype)) := by
  let _ : Fintype (Subgroup Γ) := Fintype.ofFinite _
  let _ : Module.Finite k[Γ] (asModule W.ρ) := .of_restrictScalars_finite k k[Γ] _
  have : NeZero (Nat.card Γ : k) := ⟨hΓ⟩
  rw [← finrankInvariantsK0_of, ← nsmul_eq_mul, ← map_nsmul,
    natCard_nsmul_eq_sum_artinCoeff_indK0_resK0, finsum_eq_sum_of_fintype, map_sum,
    finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have : NeZero (Nat.card C : k) := .of_dvd (Nat.cast_dvd_cast C.card_subgroup_dvd_card)
  rw [map_zsmul, finrankInvariantsK0_indK0, resK0_of_asModule]
  exact congrArg _ (finrankInvariantsK0_of (FDRep.of (W.ρ.comp C.subtype)))

/-- `Representation.sum_brauerLift` for a group in the universe of the field: both sides are
combinations of those of the cyclic subgroups `C`, with the coefficients `a(C)` of Artin's induction
theorem, as `∑_{C ∋ g} a(C) = 1` for every `g`. -/
private lemma sum_brauerLift_fdRep [IsAlgClosed F] [Fintype Γ] (hχ : Function.Injective χ)
    (hΓ : (Nat.card Γ : k) ≠ 0) :
    ∑ g, brauerLift χ W.ρ g = Nat.card Γ * finrank k (invariants W.ρ) := by
  classical
  let _ : Fintype (Subgroup Γ) := Fintype.ofFinite _
  have hone (g : Γ) : ∑ C : Subgroup Γ, (if g ∈ C then (C.artinCoeff : ℂ) else 0) = 1 := by
    have h : ∑ C : Subgroup Γ, (if g ∈ C then C.artinCoeff else 0) = 1 := by
      simpa [finsum_eq_sum_of_fintype, finsum_eq_if] using sum_artinCoeff_of_mem g
    exact_mod_cast h
  have hC (C : Subgroup Γ) : ∑ g, (if g ∈ C then (C.artinCoeff : ℂ) else 0) * brauerLift χ W.ρ g =
      C.artinCoeff * Nat.card C * finrank k (invariants (W.ρ.comp C.subtype)) := by
    by_cases h : IsCyclic C
    · have hcard : (Nat.card C : k) ≠ 0 := fun h0 ↦
        hΓ (zero_dvd_iff.mp (h0 ▸ Nat.cast_dvd_cast C.card_subgroup_dvd_card))
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter, Finset.sum_subtype _ (p := (· ∈ C)) (fun g ↦ by simp),
        ← Finset.mul_sum, mul_assoc, ← sum_brauerLift_of_isCyclic _ hχ hcard]
      rfl
    · simp [C.artinCoeff_eq_zero_of_not_isCyclic h]
  have h : (Nat.card Γ : ℂ) * finrank k (invariants W.ρ) = ∑ C : Subgroup Γ,
      (C.artinCoeff : ℂ) * Nat.card C * finrank k (invariants (W.ρ.comp C.subtype)) := by
    exact_mod_cast (natCard_mul_finrank_invariants_eq_finsum W hΓ).trans
      (finsum_eq_sum_of_fintype _)
  rw [h, ← Finset.sum_congr rfl fun C _ ↦ hC C, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Finset.sum_mul, hone, one_mul]

/-- **The sum of the Brauer lift**: if `χ` is injective and the order of the finite group `G` is
nonzero in `k`, the values of the Brauer lift of `ρ` add up to `|G| dim V^G`, as those of the
character of a complex representation do. -/
lemma sum_brauerLift [IsAlgClosed F] [Fintype G] (hχ : Function.Injective χ)
    (hG : (Nat.card G : k) ≠ 0) : ∑ g, ρ.brauerLift χ g = Nat.card G * finrank k ρ.invariants := by
  let f : Shrink.{u} G ≃* G := Shrink.mulEquiv
  let b : V ≃ₗ[k] (Fin (finrank k V) → k) := (finBasis k V).equivFun
  let σ : Representation k G (Fin (finrank k V) → k) := (b.conjAlgEquiv k).toMonoidHom.comp ρ
  let e : ρ.Equiv σ := .mk b fun g ↦ by
    ext v
    simp [σ]
  have hcard : Nat.card (Shrink.{u} G) = Nat.card G := Nat.card_congr f.toEquiv
  rw [e.invariantsLinearEquiv.finrank_eq, ← hcard,
    ← invariants_comp_of_surjective σ f.toMonoidHom f.surjective, ← f.toEquiv.sum_comp]
  exact (Finset.sum_congr rfl fun g _ ↦ congrArg (fun P : k[X] ↦ ((P.aroots F).map χ).sum)
    (e.charpoly_apply_eq (f g))).trans
      (sum_brauerLift_fdRep (FDRep.of (σ.comp f.toMonoidHom)) hχ (hcard ▸ hG))

/-- `Representation.exists_fdRep_finrank_invariants_add_eq` over a finite field: the Brauer lift of
`ρ` is the difference of the characters of two complex representations `A` and `B`, and the values
of each of the three functions on `H` add up to `|H|` times the dimension of the invariants of `H`.
-/
private lemma exists_fdRep_finrank_invariants_add_eq_of_finite [Finite k] [Finite G] :
    ∃ A B : FDRep ℂ G, ∀ H : Subgroup G, (Nat.card H : k) ≠ 0 →
      finrank k (invariants (ρ.comp H.subtype)) + finrank ℂ (invariants (B.ρ.comp H.subtype)) =
        finrank ℂ (invariants (A.ρ.comp H.subtype)) := by
  rcases MulChar.exists_injective_algebraicClosure k ℂ with ⟨χ, hχ⟩
  rcases exists_eq_character_sub_character (ρ.brauerLift_mem_virtualCharacters χ) with ⟨A, B, h⟩
  refine ⟨A, B, fun H hH ↦ ?_⟩
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Invertible (Nat.card H : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hchar (W : FDRep ℂ G) :
      ∑ h : H, W.character h = Nat.card H * finrank ℂ (invariants (W.ρ.comp H.subtype)) := by
    rw [← card_inv_mul_sum_char_eq_finrank (W.ρ.comp H.subtype), ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
    rfl
  have hsum : (Nat.card H : ℂ) * finrank k (invariants (ρ.comp H.subtype)) =
      Nat.card H * (finrank ℂ (invariants (A.ρ.comp H.subtype)) -
        finrank ℂ (invariants (B.ρ.comp H.subtype))) := by
    rw [mul_sub, ← hchar, ← hchar, ← Finset.sum_sub_distrib, ← sum_brauerLift _ hχ hH]
    exact Finset.sum_congr rfl fun h' _ ↦ congrFun h h'
  exact_mod_cast eq_sub_iff_add_eq.mp
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hsum)

/-- **The dimensions of the invariants of a representation over any field are those of a virtual
complex representation**: for a representation `ρ` of a finite group `G` on a finite-dimensional
vector space `V` over a field `k` there are complex representations `A` and `B` of `G` with
`dim V^H + dim B^H = dim A^H` for every subgroup `H` whose order is nonzero in `k`. Over a finite
field the Brauer lift of `ρ` is the difference of the characters of `A` and `B`, and every `ρ`
specialises to a finite field without changing the dimensions of these invariants. -/
lemma exists_fdRep_finrank_invariants_add_eq [Finite G] : ∃ A B : FDRep ℂ G, ∀ H : Subgroup G,
    (Nat.card H : k) ≠ 0 → finrank k (invariants (ρ.comp H.subtype)) +
      finrank ℂ (invariants (B.ρ.comp H.subtype)) =
        finrank ℂ (invariants (A.ρ.comp H.subtype)) := by
  rcases Ideal.exists_maximal ρ.coefficientRing with ⟨𝔪, h𝔪⟩
  rcases (ρ.specialisation 𝔪).exists_fdRep_finrank_invariants_add_eq_of_finite with ⟨A, B, h⟩
  exact ⟨A, B, fun H hH ↦ ρ.finrank_invariants_specialisation 𝔪 hH ▸
    h H (ρ.natCast_card_residueField_ne_zero 𝔪 hH)⟩

end Representation
