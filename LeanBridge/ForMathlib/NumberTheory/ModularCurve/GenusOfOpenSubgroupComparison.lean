import LeanBridge.ForMathlib.GroupTheory.ModularGroupEulerCharacteristic
import LeanBridge.ForMathlib.NumberTheory.ModularCurve.GammaZeroOneGroups
import LeanBridge.ForMathlib.NumberTheory.ModularCurve.GenusOfOpenSubgroup
import TauCeti.GroupTheory.QuotientGroup.Congr
import TauCeti.NumberTheory.ModularForms.WithCenter

/-!
# The genus of a subgroup of `GL₂(ℤ̂)` is the genus of a Riemann surface

The genus `g(H)` (LMFDB `gl2.genus`) of a subgroup `H` of `GL₂(ℤ̂)` or `GL₂(ℤ_ℓ)` of level `N` is
defined by the formula `1 + i/12 - ν₂/4 - ν₃/3 - ν_∞/2` for `Γ_H = ±H_N ∩ SL₂(ℤ/Nℤ)` in `SL₂(ℤ/Nℤ)`
(`Matrix.GeneralLinearGroup.adelicGenus`, `Matrix.GeneralLinearGroup.padicGenus`). We show that it
is the genus `ModularGroup.genus Γ` of the inverse image `Γ` of `Γ_H` in `SL₂(ℤ)`, a natural number,
and hence the genus of the compact Riemann surface `X(Γ)` obtained by adjoining the cusps to `Γ \ ℍ`
(`ModularGroup.riemannSurfaceGenus`).

The comparison is general. Let `Γ` be a subgroup of finite index of `SL₂(ℤ)` that contains `-1`. As
`S² = (S T)³ = -1`, the matrix `S` acts on the `μ` cosets of `Γ` as an involution and `S T` with
order three, so the orbit counts in the Riemann–Hurwitz formula `2 - 2 g = c(S) + c(S T) + c(T) - μ`
(`ModularGroup.two_sub_two_mul_genus`) are `c(S) = (μ + ν₂) / 2`, `c(S T) = (μ + 2 ν₃) / 3` and
`c(T) = ν_∞`, which gives the formula. Here the right cosets of the formula, with the right action,
become left cosets with the left action through `g ↦ g⁻¹`, and the double cosets `Γ \ G / ⟨δ⟩`
become the orbits of `δ` on the left cosets. The terms of the formula do not change under the
inverse image along a surjective morphism (through Tau Ceti's bijection
`TauCeti.QuotientGroup.congrComapOfSurjectiveMk` of the cosets), and the reductions
`SL₂(ℤ) → SL₂(ℤ/Nℤ)` are surjective (strong approximation, Tau Ceti's
`Matrix.SpecialLinearGroup.map_intCast_zmod_surjective`, with the Chinese remainder theorem for
`GL₂(ℤ̂)`). No openness is needed: for a subgroup `H` that is not open, the level is `0`, so `Γ_H`
is the trivial group, `g(H) = 0` and `Γ = SL₂(ℤ)`. For an open subgroup `H` of `GL₂(ℤ̂)`,
`Γ = ±(H ∩ SL₂(ℤ))`.

## Main definitions

* `Matrix.GeneralLinearGroup.reductionGamma`: the inverse image in `SL₂(ℤ)` of `±K ∩ L` under a
  morphism `SL₂(ℤ) → L`.
* `Matrix.GeneralLinearGroup.adelicGamma`, `Matrix.GeneralLinearGroup.padicGamma`: the inverse image
  `Γ` in `SL₂(ℤ)` of `Γ_H`, for a subgroup `H` of `GL₂(ℤ̂)` or of `GL₂(ℤ_ℓ)`.

## Main results

* `Subgroup.modularGenusFormula_comap`: the genus formula does not change under the inverse image
  along a surjective morphism.
* `ModularGroup.modularGenusFormula_eq_genus`: for a subgroup of finite index of `SL₂(ℤ)` containing
  `-1`, the genus formula is the genus.
* `Matrix.GeneralLinearGroup.reductionGenus_eq_genus`: the genus formula of a surjective reduction
  is the genus of the inverse image.
* `Matrix.GeneralLinearGroup.adelicGenus_eq_genus`, `Matrix.GeneralLinearGroup.padicGenus_eq_genus`
  (LMFDB `gl2.genus`): `g(H)` is a nonnegative integer, the genus of `Γ`.
* `Matrix.GeneralLinearGroup.adelicGenus_eq_riemannSurfaceGenus`,
  `Matrix.GeneralLinearGroup.padicGenus_eq_riemannSurfaceGenus` (LMFDB `gl2.genus`): `g(H)` is the
  genus of the Riemann surface `X(Γ)`.
* `Matrix.GeneralLinearGroup.adelicGamma_eq_adjoinNegOne`: for an open subgroup `H` of `GL₂(ℤ̂)`,
  `Γ = ±(H ∩ SL₂(ℤ))`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  228, Springer, 2005, §3.1.
-/

open Equiv Matrix GeneralLinearGroup ModularGroup MulAction Subgroup TauCeti

open scoped Finset MatrixGroups

variable {G G' : Type*} [Group G] [Group G'] (Λ : Subgroup G) {f : G' →* G} (Γ : Subgroup SL(2, ℤ))
  {R : Type*} [Group R] [HasDistribNeg R] (L : Subgroup R) (ρ : SL(2, ℤ) →* L) (K : Subgroup R)
  (ℓ : ℕ) [Fact ℓ.Prime] (N : ℕ) (H : Subgroup (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]))
  (Hℓ : Subgroup (GL (Fin 2) ℤ_[ℓ]))

namespace Subgroup

lemma numFixedRightCosets_eq_natCard_fixedBy (σ : G) :
    Λ.numFixedRightCosets σ = Nat.card (fixedBy (G ⧸ Λ) σ) := by
  refine Nat.card_congr <| (QuotientGroup.quotientRightRelEquivQuotientLeftRel Λ).subtypeEquiv
    fun x ↦ Quotient.inductionOn x fun g ↦ ?_
  have he : QuotientGroup.quotientRightRelEquivQuotientLeftRel Λ (Quotient.mk _ g) =
      ((g⁻¹ : G) : G ⧸ Λ) :=
    rfl
  rw [he, mem_fixedBy, Quotient.smul_coe, QuotientGroup.eq]
  refine ⟨fun ⟨g', hg', hσ⟩ ↦ ?_, fun h ↦ ⟨g, rfl, by simpa [mul_assoc] using inv_mem h⟩⟩
  have h : g * g'⁻¹ ∈ Λ := QuotientGroup.rightRel_apply.mp (Quotient.exact hg')
  simpa [mul_assoc] using mul_mem (mul_mem h (inv_mem hσ)) (inv_mem h)

lemma natCard_doubleCosetQuotient_zpowers (δ : G) :
    Nat.card (DoubleCoset.Quotient Λ (zpowers δ : Set G)) = orbitCount (toPerm δ : Perm (G ⧸ Λ)) :=
  (Nat.card_congr (doubleCosetQuotientEquivOrbitRelQuotient Λ (zpowers δ))).trans
    (card_orbitRel_zpowers δ)

/-- **The genus formula does not change under the inverse image along a surjective morphism**
`f : G' →* G`: the cosets of `f⁻¹(Λ)` and of `Λ` correspond, compatibly with the actions (Tau Ceti's
`TauCeti.QuotientGroup.congrComapOfSurjectiveMk`). -/
lemma modularGenusFormula_comap (hf : Function.Surjective f) (σ₂ σ₃ δ : G') :
    (Λ.comap f).modularGenusFormula σ₂ σ₃ δ = Λ.modularGenusFormula (f σ₂) (f σ₃) (f δ) := by
  let e : G' ⧸ Λ.comap f ≃ G ⧸ Λ :=
    QuotientGroup.congrComapOfSurjectiveMk f Λ (QuotientGroup.mk_surjective.comp hf)
  have hfix (σ : G') : (Λ.comap f).numFixedRightCosets σ = Λ.numFixedRightCosets (f σ) := by
    rw [numFixedRightCosets_eq_natCard_fixedBy, numFixedRightCosets_eq_natCard_fixedBy]
    exact Nat.card_congr <| e.subtypeEquiv fun _ ↦ by
      rw [mem_fixedBy, mem_fixedBy, ← QuotientGroup.congrComapOfSurjectiveMk_smul,
        e.injective.eq_iff]
  have hδ : (toPerm (f δ) : Perm (G ⧸ Λ)) = e.permCongr (toPerm δ) :=
    Equiv.ext fun _ ↦ by
      rw [permCongr_apply, toPerm_apply, toPerm_apply, QuotientGroup.congrComapOfSurjectiveMk_smul,
        apply_symm_apply]
  rw [modularGenusFormula, modularGenusFormula, Λ.index_comap_of_surjective hf, hfix, hfix,
    natCard_doubleCosetQuotient_zpowers, natCard_doubleCosetQuotient_zpowers, hδ,
    orbitCount_permCongr]

end Subgroup

namespace ModularGroup

lemma neg_one_smul_cosets (x : Cosets Γ) : (-1 : SL(2, ℤ)) • x = x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [Quotient.smul_coe, QuotientGroup.eq]
    simpa using mem_sup_right (mem_center_iff.mpr fun _ ↦ by simp : (-1 : SL(2, ℤ)) ∈ center _)

variable [Γ.FiniteIndex] in
/-- **For a subgroup of finite index of `SL₂(ℤ)` containing `-1`, the genus formula is the genus**:
`1 + μ/12 - ν₂/4 - ν₃/3 - ν_∞/2 = g`, where `μ` is the index, `ν₂` and `ν₃` count the right cosets
fixed by `[[0, 1], [-1, 0]]` and `[[0, 1], [-1, -1]]`, and `ν_∞` the orbits of `T` on the right
cosets (Diamond–Shurman, Theorem 3.1.1). -/
lemma modularGenusFormula_eq_genus (hΓ : -1 ∈ Γ) :
    Γ.modularGenusFormula S⁻¹ sl2zOrderThree T = genus Γ := by
  classical
  let _ : Fintype (Cosets Γ) := Fintype.ofFinite _
  have hfix (g : SL(2, ℤ)) :
      (#{x | (toPerm g : Perm (Cosets Γ)) x = x} : ℕ) = Nat.card (fixedBy (Cosets Γ) g) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    rfl
  have hS : (2 : ℚ) * orbitCount (toPerm S : Perm (Cosets Γ)) = Nat.card (Cosets Γ) +
      Nat.card (fixedBy (Cosets Γ) S) := by
    have h : (toPerm S : Perm (Cosets Γ)) ^ 2 = 1 := by
      rw [← toPermHom_apply, ← map_pow, sq, S_mul_S_eq]
      exact Equiv.ext (neg_one_smul_cosets Γ)
    rw [← hfix, Nat.card_eq_fintype_card]
    exact_mod_cast (Perm.mul_orbitCount_of_pow_prime_eq_one h).trans (by norm_num)
  have hR : (3 : ℚ) * orbitCount (toPerm (S * T) : Perm (Cosets Γ)) = Nat.card (Cosets Γ) +
      2 * Nat.card (fixedBy (Cosets Γ) (S * T)) := by
    have h : (S * T) ^ 3 = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have h' : (toPerm (S * T) : Perm (Cosets Γ)) ^ 3 = 1 := by
      rw [← toPermHom_apply, ← map_pow, h]
      exact Equiv.ext (neg_one_smul_cosets Γ)
    rw [← hfix, Nat.card_eq_fintype_card]
    exact_mod_cast (Perm.mul_orbitCount_of_pow_prime_eq_one h').trans (by norm_num)
  have h₃ : fixedBy (Cosets Γ) sl2zOrderThree = fixedBy (Cosets Γ) (S * T) := by
    have h : sl2zOrderThree = -1 * (S * T) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    ext x
    rw [mem_fixedBy, mem_fixedBy, h, mul_smul, neg_one_smul_cosets]
  have hg : (2 : ℚ) - 2 * genus Γ = orbitCount (toPerm S : Perm (Cosets Γ)) +
      orbitCount (toPerm (S * T) : Perm (Cosets Γ)) + orbitCount (toPerm T : Perm (Cosets Γ)) -
        Nat.card (Cosets Γ) :=
    mod_cast two_sub_two_mul_genus Γ
  have hc : Γ ⊔ center SL(2, ℤ) = Γ :=
    Γ.withCenter_eq_adjoinNegOne.trans (adjoinNegOne_eq_self_iff.mpr hΓ)
  conv_lhs => rw [← hc]
  rw [modularGenusFormula, numFixedRightCosets_eq_natCard_fixedBy,
    numFixedRightCosets_eq_natCard_fixedBy, natCard_doubleCosetQuotient_zpowers, fixedBy_inv, h₃,
    index]
  linear_combination hg / 2 + hS / 4 + hR / 6

end ModularGroup

namespace Matrix.GeneralLinearGroup

/-- The **inverse image in `SL₂(ℤ)`** of `±K ∩ L` under a morphism `ρ : SL₂(ℤ) → L`, for subgroups
`L` and `K` of a group `R` with a negation: for `R = GL₂(ℤ/Nℤ)`, `L = SL₂(ℤ/Nℤ)`, the reduction `ρ`
modulo `N` and the reduction `K = H_N` of a subgroup `H` of `GL₂(ℤ̂)`, it is the group `Γ` of LMFDB
`gl2.genus`, the inverse image of `Γ_H` (see `reductionGenus`). -/
abbrev reductionGamma : Subgroup SL(2, ℤ) :=
  (K.adjoinNegOne.comap L.subtype).comap ρ

/-- **The genus formula of a surjective reduction is the genus of the inverse image** (LMFDB
`gl2.genus`): for a surjective morphism `ρ : SL₂(ℤ) → L` sending `-1` into `±K`, as when it sends
`-1` to `-1`, the genus formula `reductionGenus L ρ K` for `Γ_K = ±K ∩ L` in `L` is the genus of its
inverse image `Γ` in `SL₂(ℤ)`. -/
lemma reductionGenus_eq_genus (hρ : Function.Surjective ρ) (hneg : (ρ (-1) : R) ∈ K.adjoinNegOne)
    [(reductionGamma L ρ K).FiniteIndex] : reductionGenus L ρ K = genus (reductionGamma L ρ K) := by
  rw [reductionGenus, ← modularGenusFormula_comap _ hρ]
  exact modularGenusFormula_eq_genus _ hneg

lemma sl2zPadicReduction_surjective : Function.Surjective (sl2zPadicReduction ℓ N) := by
  rintro ⟨g, hg⟩
  rcases SpecialLinearGroup.map_intCast_zmod_surjective (n := Fin 2) (d := ℓ ^ N.factorization ℓ)
    ⟨g.val, by simpa [Units.ext_iff] using hg⟩ with ⟨γ, hγ⟩
  refine ⟨γ, Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ ?_⟩
  simpa [sl2zPadicReduction, padicReduction] using congrArg (fun A : SL(2, ZMod _) ↦ A i j) hγ

lemma sl2zAdelicReduction_surjective : Function.Surjective (sl2zAdelicReduction N) := by
  rcases eq_or_ne N 0 with rfl | hN
  · refine fun g ↦ ⟨1, Subtype.ext <| funext fun ℓ ↦ Units.ext <| Matrix.ext fun i j ↦ ?_⟩
    have : Subsingleton (ZMod ((ℓ : ℕ) ^ (0 : ℕ).factorization ℓ)) :=
      ZMod.subsingleton_iff.mpr (by simp)
    exact Subsingleton.elim _ _
  have : NeZero N := ⟨hN⟩
  rintro ⟨g, hg⟩
  rcases chineseRemainder_surjective (n := Fin 2) N g with ⟨M, rfl⟩
  have hdet : M.val.det = 1 := sub_eq_zero.mp <| eq_zero_of_forall_castHom_eq_zero N fun ℓ ↦ by
    have h : det (chineseRemainder N M ℓ) = 1 := congr_fun (MonoidHom.mem_ker.mp hg) ℓ
    rw [map_sub, map_one, sub_eq_zero, RingHom.map_det]
    simpa [chineseRemainder, Units.ext_iff] using h
  rcases SpecialLinearGroup.map_intCast_zmod_surjective (n := Fin 2) (d := N) ⟨M.val, hdet⟩ with
    ⟨γ, hγ⟩
  refine ⟨γ, Subtype.ext <| funext fun ℓ ↦ Units.ext <| Matrix.ext fun i j ↦ ?_⟩
  simpa [sl2zAdelicReduction, adelicReduction, padicReduction, sl2zToAdelic, chineseRemainder] using
    congrArg (fun A : SL(2, ZMod N) ↦ ZMod.castHom (Nat.ordProj_dvd N ℓ)
      (ZMod ((ℓ : ℕ) ^ N.factorization ℓ)) (A i j)) hγ

lemma sl2zPadicReduction_neg_one : (sl2zPadicReduction ℓ N (-1)).val = -1 :=
  Units.ext <| Matrix.ext fun _ _ ↦ by simp [sl2zPadicReduction, padicReduction]

lemma sl2zAdelicReduction_neg_one : (sl2zAdelicReduction N (-1)).val = -1 :=
  funext fun _ ↦ Units.ext <| Matrix.ext fun _ _ ↦ by
    simp [sl2zAdelicReduction, adelicReduction, padicReduction, sl2zToAdelic]

instance : Finite (∀ ℓ : Nat.Primes, GL (Fin 2) (ZMod ((ℓ : ℕ) ^ N.factorization ℓ))) := by
  rcases eq_or_ne N 0 with rfl | hN
  · have : Subsingleton (∀ ℓ : Nat.Primes, GL (Fin 2) (ZMod ((ℓ : ℕ) ^ (0 : ℕ).factorization ℓ))) :=
      ⟨fun _ _ ↦ funext fun ℓ ↦ Units.ext <| Matrix.ext fun _ _ ↦ by
        have : Subsingleton (ZMod ((ℓ : ℕ) ^ (0 : ℕ).factorization ℓ)) :=
          ZMod.subsingleton_iff.mpr (by simp)
        exact Subsingleton.elim _ _⟩
    exact Finite.of_subsingleton
  have : NeZero N := ⟨hN⟩
  exact Finite.of_surjective _ (chineseRemainder_surjective (n := Fin 2) N)

/-- The **inverse image `Γ` in `SL₂(ℤ)` of `Γ_H = ±H_N ∩ SL₂(ℤ/Nℤ)`** (LMFDB `gl2.genus`), for a
subgroup `H` of `GL₂(ℤ̂)` of level `N`: the matrices of `SL₂(ℤ)` whose reduction modulo `N` lies in
`±H_N`. For an open `H` it is `±(H ∩ SL₂(ℤ))` (`adelicGamma_eq_adjoinNegOne`). -/
noncomputable abbrev adelicGamma : Subgroup SL(2, ℤ) :=
  reductionGamma _ (sl2zAdelicReduction (adelicLevel ⊤ H)) (H.map (adelicReduction _))

/-- The **inverse image `Γ` in `SL₂(ℤ)` of `Γ_H = ±H_N ∩ SL₂(ℤ/Nℤ)`** (LMFDB `gl2.genus`), for a
subgroup `H` of `GL₂(ℤ_ℓ)` of level `N`, a power of `ℓ`: the matrices of `SL₂(ℤ)` whose reduction
modulo `N` lies in `±H_N`. -/
noncomputable abbrev padicGamma : Subgroup SL(2, ℤ) :=
  reductionGamma _ (sl2zPadicReduction ℓ (padicLevel ℓ ⊤ Hℓ)) (Hℓ.map (padicReduction ℓ _))

/-- **The genus of a subgroup `H` of `GL₂(ℤ̂)` is a nonnegative integer** (LMFDB `gl2.genus`): it is
the genus of the inverse image `Γ` in `SL₂(ℤ)` of `Γ_H`, for every `H`. -/
lemma adelicGenus_eq_genus : adelicGenus H = genus (adelicGamma H) :=
  reductionGenus_eq_genus _ _ _ (sl2zAdelicReduction_surjective _)
    (sl2zAdelicReduction_neg_one _ ▸ neg_one_mem_adjoinNegOne _)

/-- **The genus of a subgroup `H` of `GL₂(ℤ_ℓ)` is a nonnegative integer** (LMFDB `gl2.genus`): it
is the genus of the inverse image `Γ` in `SL₂(ℤ)` of `Γ_H`, for every `H`. -/
lemma padicGenus_eq_genus : padicGenus ℓ Hℓ = genus (padicGamma ℓ Hℓ) :=
  reductionGenus_eq_genus _ _ _ (sl2zPadicReduction_surjective ℓ _)
    (sl2zPadicReduction_neg_one ℓ _ ▸ neg_one_mem_adjoinNegOne _)

/-- **The genus of a subgroup `H` of `GL₂(ℤ̂)` is the genus of the Riemann surface `X(Γ) = Γ \ ℍ*`**
(LMFDB `gl2.genus`), for the inverse image `Γ` in `SL₂(ℤ)` of `Γ_H`. -/
lemma adelicGenus_eq_riemannSurfaceGenus : adelicGenus H = riemannSurfaceGenus (adelicGamma H) := by
  rw [adelicGenus_eq_genus, riemannSurfaceGenus_eq_genus]

/-- **The genus of a subgroup `H` of `GL₂(ℤ_ℓ)` is the genus of the Riemann surface
`X(Γ) = Γ \ ℍ*`** (LMFDB `gl2.genus`), for the inverse image `Γ` in `SL₂(ℤ)` of `Γ_H`. -/
lemma padicGenus_eq_riemannSurfaceGenus :
    padicGenus ℓ Hℓ = riemannSurfaceGenus (padicGamma ℓ Hℓ) := by
  rw [padicGenus_eq_genus, riemannSurfaceGenus_eq_genus]

/-- **For an open subgroup `H` of `GL₂(ℤ̂)`, the inverse image `Γ` of `Γ_H` in `SL₂(ℤ)` is
`±(H ∩ SL₂(ℤ))`**, as `H` is the inverse image of its reduction modulo its level. -/
lemma adelicGamma_eq_adjoinNegOne (hH : IsOpen (H : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]))) :
    adelicGamma H = (modularGamma H).adjoinNegOne := by
  have h (x : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]) :
      adelicReduction (adelicLevel ⊤ H) x ∈ H.map (adelicReduction (adelicLevel ⊤ H)) ↔ x ∈ H := by
    rw [← mem_comap, ← top_inf_eq ((H.map _).comap _),
      inf_comap_map_adelicReduction_adelicLevel ⊤ le_top (hH.preimage continuous_subtypeVal)]
  have hg (g : SL(2, ℤ)) :
      (sl2zAdelicReduction (adelicLevel ⊤ H) g).val = adelicReduction _ (sl2zToAdelic g) :=
    rfl
  ext g
  simp only [mem_comap, mem_adjoinNegOne_iff, coe_subtype, hg, ← adelicReduction_neg,
    ← sl2zToAdelic_neg, h, modularGamma]

end Matrix.GeneralLinearGroup
