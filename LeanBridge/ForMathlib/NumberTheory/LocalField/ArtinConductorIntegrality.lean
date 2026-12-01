import LeanBridge.ForMathlib.NumberTheory.Artin.Conductor
import LeanBridge.ForMathlib.NumberTheory.LocalField.ArtinConductorCharacter
import LeanBridge.ForMathlib.RepresentationTheory.BrauerInductionLinear
import TauCeti.NumberTheory.LocalField.Different.Hilbert
import TauCeti.NumberTheory.LocalField.Different.Tower

/-!
# Integrality of the Artin conductor of a local Galois representation

Let `L/K` be a finite Galois extension of nonarchimedean local fields with group `G`, lower
ramification groups `G_i` of orders `g_i`, and let `ρ` be a representation of `G` on a
finite-dimensional complex vector space `V`. The exponent of the Artin conductor of `ρ` (LMFDB
`artin.conductor`) is

`f(ρ) = ∑_{i ≥ 0} (g_i / g_0) (dim V - dim V^{G_i})`.

**Artin's theorem** says that `f(ρ)` is a natural number. We prove it by Serre's argument
(*Local Fields*, VI §2). The exponent extends to an additive function of functions `θ` on `G`,
`f(θ) = (1 / g_0) ∑_σ (θ(1) - θ(σ)) i(σ)` with `i(σ)` Serre's lower index, whose value at the
character of `ρ` is `f(ρ)`. By Brauer's induction theorem with linear characters, the character of
`ρ` is an integral combination of characters `Ind_H^G ψ` induced from linear characters `ψ` of
subgroups `H`, so it suffices that `f(Ind_H^G ψ)` is an integer. For the fixed field `K' = L^H` this
is the induction formula

`f(Ind_H^G ψ) = [G : H G_0] (d(K'/K) + f(ψ))`,

where `d(K'/K)` is the different exponent of `K'/K` and `f(ψ)` the Artin conductor exponent of `ψ`
as a character of `Gal(L/K') = H`. It comes from
`∑_{σ ∈ G_i} Ind_H^G ψ(σ) = [G : H] ∑_{τ ∈ H_i} ψ(τ)`, where `H_i = H ∩ G_i` (the lower filtration
of `L/K'`) and `G_i` is normal in `G`; from Hilbert's
formula for the different and the different of a tower, which give `∑_i (g_i - h_i) = h_0 d(K'/K)`
for `h_i = |H_i|`; and from Serre's formula `f(ψ) h_0 = ∑_{ψ(H_i) ≠ 1} h_i` for the character `ψ`
(`LeanBridge.ForMathlib.NumberTheory.LocalField.ArtinConductorCharacter`).

## Main definitions

* `Representation.localArtinConductorExponent` (LMFDB `artin.conductor`): the exponent `f(ρ)` of the
  Artin conductor of a representation of the Galois group of a finite extension of local fields.
* `IsNonarchimedeanLocalField.artinConductorFunctional`: its additive extension `θ ↦ f(θ)` to the
  functions on the Galois group.

## Main results

* `Representation.character_mem_closure_indClassFun`: Brauer's induction theorem with linear
  characters, for a finite group in any universe.
* `IsNonarchimedeanLocalField.artinConductorFunctional_indClassFun`: the induction formula
  `f(Ind_H^G ψ) = [G : H G_0] (d(L^H/K) + f(ψ))`.
* `Representation.natCast_floor_localArtinConductorExponent` (LMFDB `artin.conductor`): Artin's
  theorem, the exponent of the Artin conductor of a local Galois representation is a natural
  number.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter IV,
  §1–§3, and Chapter VI, §2.
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), §10.
-/

open IntermediateField Module TauCeti LocalFieldsRamification ValuativeRel

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]

namespace Subgroup

lemma sum_ite_mem_eq_sum_subtype (H : Subgroup G) [DecidablePred (· ∈ H)] [Fintype H]
    (f : G → ℂ) : ∑ g, (if g ∈ H then f g else 0) = ∑ h : H, f h := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun g ↦ by simp) f

lemma sum_ite_mem_sub (T : Subgroup G) [DecidablePred (· ∈ T)] (a : ℂ) (b : G → ℂ) :
    ∑ g, (if g ∈ T then a - b g else 0) = Nat.card T * a - ∑ g, if g ∈ T then b g else 0 := by
  classical
  have h (g : G) : (if g ∈ T then a - b g else 0) =
      (if g ∈ T then a else 0) - (if g ∈ T then b g else 0) := by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun g _ ↦ h g, Finset.sum_sub_distrib, sum_ite_mem_eq_sum_subtype,
    Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul]

lemma sum_ite_mem_indClassFun (S N : Subgroup G) [N.Normal] [DecidablePred (· ∈ N)] [Fintype S]
    {f : S → ℂ} (hf : ∀ y s, f (s * y * s⁻¹) = f y) :
    ∑ g, (if g ∈ N then S.indClassFun f g else 0) =
      S.index * ∑ s : S, if (s : G) ∈ N then f s else 0 := by
  classical
  let F : G → ℂ := fun y ↦ if h : y ∈ S then f ⟨y, h⟩ else 0
  have hF : ∑ s : S, (if (s : G) ∈ N then f s else 0) = ∑ y, if y ∈ N then F y else 0 := by
    have h (y : G) :
        (if y ∈ N then F y else 0) = if y ∈ S then (if y ∈ N then F y else 0) else 0 := by
      by_cases hy : y ∈ S <;> simp [F, hy]
    rw [Finset.sum_congr rfl fun y _ ↦ h y, sum_ite_mem_eq_sum_subtype]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [F]
  have hconj (x : G) :
      ∑ g, (if g ∈ N then F (x⁻¹ * g * x) else 0) = ∑ g, if g ∈ N then F g else 0 := by
    refine Fintype.sum_equiv (MulAut.conj x⁻¹).toEquiv _ _ fun g ↦ ?_
    have hiff : x⁻¹ * g * x ∈ N ↔ g ∈ N := by
      refine ⟨fun h ↦ ?_, fun h ↦ (inferInstance : N.Normal).conj_mem' _ h x⟩
      simpa [mul_assoc] using (inferInstance : N.Normal).conj_mem _ h x
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, inv_inv, hiff]
  have hind (g : G) : (Nat.card S : ℂ) * (if g ∈ N then S.indClassFun f g else 0) =
      ∑ x, if g ∈ N then F (x⁻¹ * g * x) else 0 := by
    split_ifs
    · rw [← nsmul_eq_mul, S.natCard_nsmul_indClassFun hf]
    · simp
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card S : ℂ) ≠ 0) ?_
  rw [Finset.mul_sum, hF, ← mul_assoc, ← Nat.cast_mul, card_mul_index,
    Finset.sum_congr rfl fun g _ ↦ hind g, Finset.sum_comm, Finset.sum_congr rfl fun x _ ↦ hconj x,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]

open scoped Classical in
lemma sum_ite_mem_coe_units (ψ : G →* ℂˣ) (T : Subgroup G) :
    ∑ g, (if g ∈ T then (ψ g : ℂ) else 0) = if T ≤ ψ.ker then (Nat.card T : ℂ) else 0 := by
  rw [sum_ite_mem_eq_sum_subtype, ← Fintype.card_eq_nat_card]
  split_ifs with h
  · rw [← Finset.card_univ, ← nsmul_one, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [MonoidHom.mem_ker.mp (h t.2), Units.val_one]
  · refine sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (ψ.comp T.subtype)) fun hf ↦
      h fun g hg ↦ ?_
    rw [MonoidHom.mem_ker, ← Units.val_inj]
    exact DFunLike.congr_fun hf ⟨g, hg⟩

lemma index_mul_card_subgroupOf (H N : Subgroup G) [N.Normal] :
    H.index * Nat.card (N.subgroupOf H) = (H ⊔ N).index * Nat.card N := by
  have h1 : N.relIndex H * (H ⊔ N).index = N.index := by
    rw [← relIndex_sup_right, relIndex_mul_index le_sup_right]
  have h2 : N.relIndex H * Nat.card (N.subgroupOf H) = Nat.card H :=
    (N.subgroupOf H).index_mul_card
  refine Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero (left_ne_zero_of_mul (by rw [h2]; exact Nat.card_pos.ne'))) ?_
  rw [mul_left_comm, h2, mul_comm, card_mul_index, ← mul_assoc, h1, index_mul_card]

end Subgroup

namespace Representation

variable (ρ : Representation ℂ G V) [FiniteDimensional ℂ V]

lemma sum_character_eq_natCard_mul_finrankInvariants (H : Subgroup G) [Fintype H] :
    ∑ h : H, ρ.character h = Nat.card H * ρ.finrankInvariants H := by
  let _ : Invertible (Nat.card H : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [finrankInvariants, ← card_inv_mul_sum_char_eq_finrank (ρ.comp H.subtype), ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
  rfl

/-- **Brauer's induction theorem with linear characters, in any universe**: the character of a
representation of a finite group `G` on a finite-dimensional complex vector space is an integral
combination of characters `Ind_H^G ψ` induced from linear characters `ψ : H →* ℂˣ` of subgroups `H`.
LeanBridge's `FDRep.character_mem_closure_indClassFun_linear_isElementary` states it for groups and
spaces in the universe of `ℂ`; we transport `G` to `Shrink G` and `V` to `Fin (dim V) → ℂ`. -/
lemma character_mem_closure_indClassFun : ρ.character ∈ AddSubgroup.closure
    {θ | ∃ (H : Subgroup G) (ψ : H →* ℂˣ), H.indClassFun (fun h ↦ (ψ h : ℂ)) = θ} := by
  let f : Shrink.{0} G ≃* G := Shrink.mulEquiv
  let b : V ≃ₗ[ℂ] (Fin (finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFun
  let ρ₀ : Representation ℂ (Shrink.{0} G) (Fin (finrank ℂ V) → ℂ) :=
    ((b.conjAlgEquiv ℂ).toMonoidHom.comp ρ).comp f.toMonoidHom
  let φ : (Shrink.{0} G → ℂ) →+ (G → ℂ) :=
    { toFun θ := θ ∘ f.symm, map_zero' := rfl, map_add' _ _ := rfl }
  have hρ : ρ.character = φ (FDRep.of ρ₀).character := funext fun g ↦
    (congrArg (fun x ↦ LinearMap.trace ℂ V (ρ x)) (f.apply_symm_apply g)).symm.trans
      (LinearMap.trace_conj' (ρ (f (f.symm g))) b).symm
  rw [hρ]
  refine (AddSubgroup.closure_le ((AddSubgroup.closure _).comap φ)).mpr ?_
    (FDRep.character_mem_closure_indClassFun_linear_isElementary _)
  rintro _ ⟨H₀, ψ₀, -, rfl⟩
  refine AddSubgroup.subset_closure ⟨H₀.comap f.symm.toMonoidHom,
    ψ₀.comp ((f.symm.toMonoidHom.comp (H₀.comap f.symm.toMonoidHom).subtype).codRestrict H₀
      fun h ↦ h.2), funext fun g ↦ ?_⟩
  exact (Subgroup.indClassFun_mulEquiv _ f.symm (fun g ↦ Iff.rfl)
    (ClassFunction.mem_iff.mp (MonoidHom.comp_mem_classFunction ψ₀ Units.val)) g).symm

end Representation

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

namespace Representation

variable (ρ : Representation ℂ (L ≃ₐ[K] L) V)

/-- The **exponent of the Artin conductor** of a representation `ρ` of the Galois group of a
finite Galois extension `L/K` of nonarchimedean local fields (LMFDB `artin.conductor`):
`f(ρ) = ∑_{i ≥ 0} (g_i / g_0) (dim V - dim V^{G_i})`, where `G_i` is the `i`-th lower ramification
group of `L/K` and `g_i` its order. -/
noncomputable def localArtinConductorExponent : ℚ :=
  ∑ᶠ i : ℕ, (Nat.card (lowerRamificationGroup K L i) : ℚ) /
    Nat.card (lowerRamificationGroup K L 0) *
      (finrank ℂ V - ρ.finrankInvariants (lowerRamificationGroup K L i))

lemma localArtinConductorExponent_nonneg [FiniteDimensional ℂ V] :
    0 ≤ ρ.localArtinConductorExponent :=
  finsum_nonneg fun _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (sub_nonneg.mpr (Nat.cast_le.mpr (ρ.finrankInvariants_le _)))

end Representation

namespace IsNonarchimedeanLocalField

variable (K L) in
/-- The **Artin conductor of a function** `θ` on the Galois group of a finite extension `L/K` of
nonarchimedean local fields: `f(θ) = (1 / g_0) ∑_σ (θ(1) - θ(σ)) i(σ)`, where `i(σ)` is Serre's
lower index of `σ` (read as `0` at `σ = 1`, where it is infinite) and `g_0` is the order of the
inertia group. It is Serre's pairing `(θ, a_G)` of `θ` with the Artin character `a_G`; at the
character of a representation it is the exponent of its Artin conductor. -/
noncomputable def artinConductorFunctional : ((L ≃ₐ[K] L) → ℂ) →+ ℂ where
  toFun θ := (Nat.card (lowerRamificationGroup K L 0) : ℂ)⁻¹ *
    ∑ σ, (θ 1 - θ σ) * ((IsLocalRing.lowerIndex 𝒪[L] σ).toNat : ℂ)
  map_zero' := by simp
  map_add' θ₁ θ₂ := by
    simp only [Pi.add_apply, add_sub_add_comm, add_mul, Finset.sum_add_distrib, mul_add]

open scoped Classical in
lemma natCard_mul_artinConductorFunctional (θ : (L ≃ₐ[K] L) → ℂ) {N : ℕ}
    (hN : lowerRamificationGroup K L N = ⊥) :
    Nat.card (lowerRamificationGroup K L 0) * artinConductorFunctional K L θ =
      ∑ i ∈ Finset.range N, ∑ σ, if σ ∈ lowerRamificationGroup K L i then θ 1 - θ σ else 0 := by
  rw [artinConductorFunctional, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rcases eq_or_ne σ 1 with rfl | hσ
  · simp
  congr 2
  rcases ENat.ne_top_iff_exists.mp
    ((IsLocalRing.lowerIndex_eq_top_iff (S := 𝒪[L])).not.mpr hσ) with ⟨m, hm⟩
  have hmem (a : ℕ) : σ ∈ lowerRamificationGroup K L a ↔ a < m := by
    rw [lowerRamificationGroup_def, IsLocalRing.mem_ramificationGroup_iff_of_lowerIndex_eq hm.symm]
    omega
  have hmN : m ≤ N := not_lt.1 fun h ↦ hσ (by simpa [hN] using (hmem N).2 h)
  have hfilter : (Finset.range N).filter (fun a : ℕ ↦ σ ∈ lowerRamificationGroup K L a) =
      Finset.range m := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, hmem]
    omega
  rw [← hm, ENat.toNat_natCast, hfilter, Finset.card_range]

lemma artinConductorFunctional_character [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    artinConductorFunctional K L ρ.character = ρ.localArtinConductorExponent := by
  classical
  rcases exists_forall_lowerRamificationGroup_natCast_eq_bot K L with ⟨N, hN⟩
  have h0 : (Nat.card (lowerRamificationGroup K L 0) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine mul_left_cancel₀ h0 ?_
  rw [natCard_mul_artinConductorFunctional _ (hN N le_rfl),
    Representation.localArtinConductorExponent,
    finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_]
  · push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Subgroup.sum_ite_mem_eq_sum_subtype, Finset.sum_sub_distrib,
      ρ.sum_character_eq_natCard_mul_finrankInvariants, Finset.sum_const, Finset.card_univ,
      Fintype.card_eq_nat_card, nsmul_eq_mul, Representation.char_one, ← mul_assoc,
      mul_div_assoc', mul_div_cancel_left₀ _ h0, mul_sub]
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    refine Function.mem_support.mp hi ?_
    rw [hN i (by omega), Representation.finrankInvariants_bot, sub_self, mul_zero]

variable (H : Subgroup (L ≃ₐ[K] L)) [ValuativeRel (fixedField H)]
  [TopologicalSpace (fixedField H)] [IsNonarchimedeanLocalField (fixedField H)]
  [ValuativeExtension K (fixedField H)]

lemma map_subgroupEquivAlgEquiv_lowerRamificationGroup (i : ℤ) :
    ((lowerRamificationGroup K L i).subgroupOf H).map (subgroupEquivAlgEquiv H).toMonoidHom =
      lowerRamificationGroup (fixedField H) L i := by
  rw [← comap_restrictScalarsHom_lowerRamificationGroup K L (fixedField H) i]
  ext σ
  rw [Subgroup.mem_map_equiv, Subgroup.mem_comap, Subgroup.mem_subgroupOf]
  convert Iff.rfl using 2
  exact AlgEquiv.ext fun x ↦ (congrFun (coe_subgroupEquivAlgEquiv_symm_apply H σ) x).symm

variable [IsGalois K L] in
/-- **The Artin conductor of an induced character** (Serre, *Local Fields*, VI §2): for a subgroup
`H` of `G = Gal(L/K)` with fixed field `K' = L^H` and a linear character `ψ` of `H = Gal(L/K')`,
`f(Ind_H^G ψ) = [G : H G_0] (d(K'/K) + f(ψ))`, where `d(K'/K)` is the different exponent of
`K'/K` and `f(ψ)` the Artin conductor exponent of `ψ`. In particular it is a natural number. -/
lemma artinConductorFunctional_indClassFun (ψ : H →* ℂˣ) :
    artinConductorFunctional K L (H.indClassFun fun h ↦ (ψ h : ℂ)) =
      ((H ⊔ lowerRamificationGroup K L 0).index * (differentExponent K (fixedField H) +
        artinConductorExponent (fixedField H) L
          (ψ.comp (subgroupEquivAlgEquiv H).symm.toMonoidHom)) : ℕ) := by
  classical
  let ψ' : (L ≃ₐ[fixedField H] L) →* ℂˣ := ψ.comp (subgroupEquivAlgEquiv H).symm.toMonoidHom
  rcases exists_forall_lowerRamificationGroup_natCast_eq_bot K L with ⟨N, hN⟩
  have hcard (i : ℕ) : Nat.card (lowerRamificationGroup (fixedField H) L i) =
      Nat.card ((lowerRamificationGroup K L i).subgroupOf H) := by
    rw [← map_subgroupEquivAlgEquiv_lowerRamificationGroup,
      Subgroup.card_map_of_injective (subgroupEquivAlgEquiv H).injective]
  have hcard0 : Nat.card (lowerRamificationGroup (fixedField H) L 0) =
      Nat.card ((lowerRamificationGroup K L 0).subgroupOf H) := by
    exact_mod_cast hcard 0
  have hker (i : ℕ) : lowerRamificationGroup (fixedField H) L i ≤ ψ'.ker ↔
      (lowerRamificationGroup K L i).subgroupOf H ≤ ψ.ker := by
    have h : ψ'.ker.comap (subgroupEquivAlgEquiv H).toMonoidHom = ψ.ker := by
      ext x
      simp [ψ']
    rw [← map_subgroupEquivAlgEquiv_lowerRamificationGroup, Subgroup.map_le_iff_le_comap, h]
  have hbot : lowerRamificationGroup (fixedField H) L N = ⊥ := by
    rw [← map_subgroupEquivAlgEquiv_lowerRamificationGroup, hN N le_rfl, Subgroup.bot_subgroupOf,
      Subgroup.map_bot]
  have hdiff : ∑ i ∈ Finset.range N, ((Nat.card (lowerRamificationGroup K L i) : ℂ) -
      Nat.card ((lowerRamificationGroup K L i).subgroupOf H)) =
        Nat.card ((lowerRamificationGroup K L 0).subgroupOf H) *
          differentExponent K (fixedField H) := by
    have h : differentExponent K L = differentExponent (fixedField H) L +
        ramificationIndex (fixedField H) L * differentExponent K (fixedField H) :=
      differentExponent_tower K (fixedField H) L
    rw [differentExponent_eq_sum_range_lowerRamificationGroup K L (hN N le_rfl),
      differentExponent_eq_sum_range_lowerRamificationGroup (fixedField H) L hbot,
      ← natCard_lowerRamificationGroup_zero (fixedField H) L,
      Finset.sum_tsub_distrib _ fun i _ ↦ Nat.card_pos,
      Finset.sum_tsub_distrib _ fun i _ ↦ Nat.card_pos] at h
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
    have hge (f : ℕ → ℕ) (hf : ∀ i, 0 < f i) : N ≤ ∑ i ∈ Finset.range N, f i := by
      simpa using Finset.card_nsmul_le_sum (Finset.range N) f 1 fun i _ ↦ hf i
    have h' : ∑ i ∈ Finset.range N, Nat.card (lowerRamificationGroup K L i) =
        ∑ i ∈ Finset.range N, Nat.card (lowerRamificationGroup (fixedField H) L i) +
          Nat.card (lowerRamificationGroup (fixedField H) L 0) *
            differentExponent K (fixedField H) := by
      have h1 : N ≤ ∑ i ∈ Finset.range N, Nat.card (lowerRamificationGroup K L i) :=
        hge _ fun i ↦ Nat.card_pos
      have h2 : N ≤ ∑ i ∈ Finset.range N, Nat.card (lowerRamificationGroup (fixedField H) L i) :=
        hge _ fun i ↦ Nat.card_pos
      omega
    simp only [hcard, hcard0] at h'
    rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add']
    exact_mod_cast h'
  have hserre : ∑ i ∈ Finset.range N, (if (lowerRamificationGroup K L i).subgroupOf H ≤ ψ.ker
      then 0 else (Nat.card ((lowerRamificationGroup K L i).subgroupOf H) : ℂ)) =
        artinConductorExponent (fixedField H) L ψ' *
          Nat.card ((lowerRamificationGroup K L 0).subgroupOf H) := by
    have h : artinConductorExponent (fixedField H) L ψ' *
        Nat.card (lowerRamificationGroup (fixedField H) L 0) = ∑ i ∈ Finset.range N,
          if lowerRamificationGroup (fixedField H) L i ≤ ψ'.ker then 0
            else Nat.card (lowerRamificationGroup (fixedField H) L i) :=
      artinConductorExponent_mul_card_eq_sum_range_of_commGroup ψ' (hbot ▸ bot_le)
    simp only [hker, hcard, hcard0] at h
    exact_mod_cast h.symm
  have hf : ∀ y s : H, (ψ (s * y * s⁻¹) : ℂ) = ψ y :=
    ClassFunction.mem_iff.mp (MonoidHom.comp_mem_classFunction ψ Units.val)
  have hind1 : H.indClassFun (fun h ↦ (ψ h : ℂ)) 1 = H.index := by
    have h : ∑ g, (if g ∈ (⊥ : Subgroup (L ≃ₐ[K] L)) then H.indClassFun (fun h ↦ (ψ h : ℂ)) g
        else 0) = H.index * ∑ s : H, if (s : L ≃ₐ[K] L) ∈ (⊥ : Subgroup (L ≃ₐ[K] L)) then
          (ψ s : ℂ) else 0 :=
      Subgroup.sum_ite_mem_indClassFun H ⊥ hf
    simp only [Subgroup.mem_bot, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [h]
    simp
  have hindi (i : ℕ) : ∑ σ, (if σ ∈ lowerRamificationGroup K L i then
      H.indClassFun (fun h ↦ (ψ h : ℂ)) σ else 0) = H.index *
        (if (lowerRamificationGroup K L i).subgroupOf H ≤ ψ.ker then
          (Nat.card ((lowerRamificationGroup K L i).subgroupOf H) : ℂ) else 0) := by
    rw [Subgroup.sum_ite_mem_indClassFun H _ hf, ← Subgroup.sum_ite_mem_coe_units ψ]
    simp only [Subgroup.mem_subgroupOf]
  have hsplit : ∑ i ∈ Finset.range N, ((Nat.card (lowerRamificationGroup K L i) : ℂ) * H.index -
      H.index * (if (lowerRamificationGroup K L i).subgroupOf H ≤ ψ.ker then
        (Nat.card ((lowerRamificationGroup K L i).subgroupOf H) : ℂ) else 0)) =
      H.index * (∑ i ∈ Finset.range N, ((Nat.card (lowerRamificationGroup K L i) : ℂ) -
        Nat.card ((lowerRamificationGroup K L i).subgroupOf H)) +
          ∑ i ∈ Finset.range N, if (lowerRamificationGroup K L i).subgroupOf H ≤ ψ.ker then 0
            else (Nat.card ((lowerRamificationGroup K L i).subgroupOf H) : ℂ)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring1
  have hidx : (H.index : ℂ) * Nat.card ((lowerRamificationGroup K L 0).subgroupOf H) =
      (H ⊔ lowerRamificationGroup K L 0).index * Nat.card (lowerRamificationGroup K L 0) := by
    exact_mod_cast Subgroup.index_mul_card_subgroupOf H (lowerRamificationGroup K L 0)
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne' :
    (Nat.card (lowerRamificationGroup K L 0) : ℂ) ≠ 0) ?_
  rw [natCard_mul_artinConductorFunctional _ (hN N le_rfl)]
  simp only [Subgroup.sum_ite_mem_sub, hind1, hindi]
  rw [hsplit, hdiff, hserre]
  push_cast
  linear_combination (differentExponent K (fixedField H) +
    artinConductorExponent (fixedField H) L ψ' : ℂ) * hidx

end IsNonarchimedeanLocalField

namespace Representation

variable [IsGalois K L] [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[K] L) V)

/-- **Artin's theorem: the exponent of the Artin conductor of a local Galois representation is a
natural number** (LMFDB `artin.conductor`; Serre, *Local Fields*, VI §2): for a finite Galois
extension `L/K` of nonarchimedean local fields and a representation `ρ` of `Gal(L/K)` on a
finite-dimensional complex vector space, `f(ρ) = ∑_{i ≥ 0} (g_i / g_0) (dim V - dim V^{G_i})` is a
natural number. -/
lemma natCast_floor_localArtinConductorExponent :
    (⌊ρ.localArtinConductorExponent⌋₊ : ℚ) = ρ.localArtinConductorExponent := by
  classical
  have hmem : ρ.character ∈ (Int.castAddHom ℂ).range.comap
      (IsNonarchimedeanLocalField.artinConductorFunctional K L) := by
    refine (AddSubgroup.closure_le _).mpr ?_ ρ.character_mem_closure_indClassFun
    rintro _ ⟨H, ψ, rfl⟩
    let _ : ValuativeRel (fixedField H) := finiteIntermediateFieldValuativeRel K L (fixedField H)
    let _ : TopologicalSpace (fixedField H) := finiteIntermediateFieldTopology K L (fixedField H)
    have _ : IsNonarchimedeanLocalField (fixedField H) :=
      finiteIntermediateField_isNonarchimedeanLocalField K L (fixedField H)
    have _ : ValuativeExtension K (fixedField H) :=
      finiteIntermediateField_valuativeExtension K L (fixedField H)
    rw [SetLike.mem_coe, AddSubgroup.mem_comap,
      IsNonarchimedeanLocalField.artinConductorFunctional_indClassFun]
    exact ⟨_, Int.cast_natCast _⟩
  rcases hmem with ⟨z, hz⟩
  simp only [Int.coe_castAddHom, IsNonarchimedeanLocalField.artinConductorFunctional_character]
    at hz
  have hq : (z : ℚ) = ρ.localArtinConductorExponent := by exact_mod_cast hz
  have hz0 : 0 ≤ z := by exact_mod_cast hq ▸ ρ.localArtinConductorExponent_nonneg
  lift z to ℕ using hz0
  rw [← hq, Int.cast_natCast, Nat.floor_natCast]

end Representation
