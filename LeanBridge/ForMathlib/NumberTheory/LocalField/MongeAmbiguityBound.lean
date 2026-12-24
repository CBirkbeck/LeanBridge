import LeanBridge.ForMathlib.NumberTheory.LocalField.MongeCount
import LeanBridge.ForMathlib.NumberTheory.LocalField.MongeRepresentationProof
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The ambiguity bounds the number of semicanonical polynomials of an extension

Let `K` be a `p`-adic field, `I = (r_1, …, r_w)_ε^f` a Herbrand invariant, `K_f` the unramified
extension of `K` of degree `f` inside `K̄` and `q = #𝓀[K] ^ f` the order of its residue field, and
fix a uniformiser `ϖ` of `K_f` and Monge's choices of representatives. This file proves the closing
sentence of LMFDB `lf.family_polynomial`: for each extension in the family `I / K`, at most
`Amb(I / K) = f · gcd(ε, q - 1) · ∏_j gcd(p ^ ρ_j, q)` semicanonical polynomials over `𝒪_{K_f}` have
a root generating an extension in its `K`-isomorphism class, where `Amb(I / K)` is the ambiguity of
LMFDB `lf.family_ambiguity`, the product running over the distinct integral rams of `I` with their
multiplicities `ρ_j`.

The proof follows Monge's count of the reduced polynomials of a totally ramified extension
(arXiv:1109.4617, §2.3, pp. 9–11, with the product `B_{L/K}` on p. 10), as an inequality. Over
`K_f`, fix a totally ramified extension `L` and a root `y_g ∈ 𝒪_L` generating `L` of each
semicanonical polynomial `g` with such a root. The classes of the `y_g` modulo the powers of the
maximal ideal form a tree. There are at most `gcd(ε, q - 1)` classes modulo the square of the
maximal ideal: if `y_g = t y_{g₀}`, the uniqueness of the digit `d_0` in its set of representatives
of `λ^× / (λ^×)^ε` (Monge's Definition 1, p. 6) makes the residue of `t` an `e`-th root of unity,
`e = ε p ^ w`. A class modulo the `(m + 1)`-th power, `m ≥ 1`, meets at most `gcd(p ^ ρ, q)` classes
modulo the next power, `ρ` being the multiplicity of `m` among the rams: for two of its roots `y`
and `y + y ^ (m + 1) z`, the residue `z̄` is a root of Monge's additive polynomial `S_m` (§2.3,
p. 9), and the roots of `S_m` are counted in
`LeanBridge.ForMathlib.NumberTheory.LocalField.MongeCount`, by a bound that the paper does not
state. Far enough down, the classes separate the polynomials, whose digits agree below the level of
`m` (Lemma 3 and the discussion after it, p. 6). Inside `K̄`, the same bound holds for the
semicanonical polynomials with a root `α` such that `K_f(α)` is a given field. Finally, a field
`K`-isomorphic to a given one `E` is, through an automorphism of `K̄` fixing `K_f`, one of the `f`
conjugates of `E` by the automorphisms of `K_f / K`, hence the factor `f`. This passage from `K_f`
to `K` is not in the paper, which treats totally ramified extensions only.

Neither the statement of LMFDB `lf.family_ambiguity`, that the number of semicanonical polynomials
of `L / K` divides `Amb(I / K) / |Aut(L / K)|`, nor Monge's count of the reduced polynomials as an
equality (LMFDB `lf.eisenstein_diagram`) is proved here.

## Main results

* `IsNonarchimedeanLocalField.HerbrandInvariant.pow_ramificationIndex_sub_one_mem_maximalIdeal`: the
  residue of the quotient of two reduced uniformisers is an `e`-th root of unity.
* `IsNonarchimedeanLocalField.HerbrandInvariant.eq_of_pow_succ_dvd_sub`: reduced uniformisers
  congruent far enough down are roots of the same semicanonical polynomial.
* `IsNonarchimedeanLocalField.HerbrandInvariant.encard_setOfPred_mem_mongeSemicanonicalPolynomials_le`
  (LMFDB `lf.family_polynomial`): the bound `gcd(ε, q - 1) · ∏_j gcd(p ^ ρ_j, q)` for a totally
  ramified extension of `K_f`.
* `IsNonarchimedeanLocalField.HerbrandInvariant.encard_le_ambiguity` (LMFDB `lf.family_polynomial`):
  the ambiguity bounds the number of semicanonical polynomials of each class in `I / K`.

## References

* M. Monge, *A family of Eisenstein polynomials generating totally ramified extensions,
  identification of extensions and construction of class fields*, Int. J. Number Theory 10 (2014),
  doi:10.1142/S1793042114500511; arXiv:1109.4617v2, Definition 1 and Lemma 3 (p. 6) and §2.3
  (pp. 9–11).
-/

open Algebra Finset Ideal IntermediateField IsDiscreteValuationRing IsLocalRing Polynomial TauCeti
  ValuativeRel LocalFieldsRamification

namespace IsNonarchimedeanLocalField.HerbrandInvariant

variable {p : ℕ} {I : HerbrandInvariant p} {K F L M : Type*} [Field K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Algebra K F] [ValuativeExtension K F]
  [Module.Finite K F] [IsGalois K F] [IsUnramified K F] [Field M] [ValuativeRel M]
  [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra K M] [ValuativeExtension K M]
  [Module.Finite K M] [IsGalois K M] [Algebra F M] [ValuativeExtension F M] [Module.Finite F M]
  [IsScalarTower K F M] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Algebra F L]
  [ValuativeExtension F L] [IsScalarTower K F L] [Algebra L M] [ValuativeExtension L M]
  [Module.Finite L M] [IsScalarTower K L M] [IsScalarTower F L M] {ϖ : 𝒪[F]}
  {D : I.MongeChoice 𝓂[F]} {q q' : 𝒪[F][X]} {y y' : 𝒪[L]} {e₀ m N : ℕ}
  {Kf : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K Kf] [IsGalois K Kf]
  {α β γ : Type*} [DecidableEq β] {s : Finset α} {c : α → β}

lemma card_image_le_ncard_of_mapsTo (ζ : α → γ) {R : Set γ} (hR : R.Finite) (hζ : Set.MapsTo ζ s R)
    (h : ∀ a ∈ s, ∀ a' ∈ s, ζ a = ζ a' → c a = c a') : #(s.image c) ≤ R.ncard := by
  rw [R.ncard_eq_toFinset_card hR]
  refine card_le_card_of_forall_subsingleton (fun b x ↦ ∃ a ∈ s, c a = b ∧ ζ a = x)
    (fun b hb ↦ ?_) fun x _ ↦ ?_
  · rcases mem_image.mp hb with ⟨a, ha, rfl⟩
    exact ⟨ζ a, hR.mem_toFinset.mpr (hζ ha), a, ha, rfl, rfl⟩
  · rintro _ ⟨-, a, ha, rfl, rfl⟩ _ ⟨-, a', ha', rfl, h'⟩
    exact h a ha a' ha' h'.symm

variable (s c) [DecidableEq γ] in
lemma card_image_le_card_image_mul {d : α → γ} {n : ℕ}
    (h : ∀ b, #((s.filter (c · = b)).image d) ≤ n) : #(s.image d) ≤ #(s.image c) * n := by
  refine (card_le_card fun x hx ↦ ?_).trans (card_biUnion_le_card_mul _ _ n fun b _ ↦ h b)
  rcases mem_image.mp hx with ⟨a, ha, rfl⟩
  exact mem_biUnion.mpr ⟨c a, mem_image_of_mem c ha, mem_image_of_mem d (mem_filter.mpr ⟨ha, rfl⟩)⟩

variable [Fact p.Prime] in
lemma ncard_setOfPred_pow_ramificationIndex_eq_one_le {k : Type*} [Field k] [Finite k] [CharP k p] :
    {x : k | x ^ I.ramificationIndex = 1}.ncard ≤ I.ε.gcd (Nat.card k - 1) := by
  classical
  have hg : 0 < I.ε.gcd (Nat.card k - 1) :=
    Nat.gcd_pos_of_pos_left _ I.ε_pos
  have hsub : {x : k | x ^ I.ramificationIndex = 1} ⊆
      (nthRoots (I.ε.gcd (Nat.card k - 1)) (1 : k)).toFinset := by
    intro x hx
    have h₁ : x ^ I.ε = 1 := by
      have h₂ : (x ^ I.ε - 1) ^ p ^ I.w = 0 := by
        rw [sub_pow_char_pow, one_pow, ← pow_mul]
        exact sub_eq_zero.mpr hx
      exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).mp h₂)
    have hx₀ : x ≠ 0 := by
      rintro rfl
      rw [zero_pow I.ε_pos.ne'] at h₁
      exact zero_ne_one h₁
    let fk : Fintype k :=
      Fintype.ofFinite k
    have h₃ : x ^ (Nat.card k - 1) = 1 := by
      rw [← Fintype.card_eq_nat_card]
      exact FiniteField.pow_card_sub_one_eq_one x hx₀
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_nthRoots hg]
    exact pow_gcd_eq_one.mpr ⟨h₁, h₃⟩
  exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_coe_finset _).trans_le
    ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _)))

lemma prod_filter_den_eq_one_gcd_eq_prod_Icc {Q k : ℕ} (hk : I.ram I.w ≤ k) :
    ∏ b ∈ ((Icc 1 I.w).image I.ram).filter (·.den = 1), (p ^ I.ramMultiplicity b).gcd Q =
      ∏ j ∈ Icc 1 k, (p ^ I.ramMultiplicity j).gcd Q := by
  have hS : ((Icc 1 I.w).image I.ram).filter (·.den = 1) =
      ((Icc 1 k).filter fun j : ℕ ↦ (j : ℚ) ∈ (Icc 1 I.w).image I.ram).image Nat.cast := by
    ext b
    refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · rcases mem_filter.mp hb with ⟨hb, hden⟩
      have hpos : 0 < b :=
        I.pos_of_mem_image_ram hb
      have hbw : b ≤ I.ram I.w := by
        rcases mem_image.mp hb with ⟨i, hi, rfl⟩
        exact I.monotone_ram (mem_Icc.mp hi).2
      have hj : ((b.num.toNat : ℕ) : ℚ) = b := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hpos.le),
          Rat.intCast_num_of_den_eq_one hden]
      refine mem_image.mpr ⟨b.num.toNat, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hj ▸ hb⟩, hj⟩
      · exact Nat.cast_pos.mp (hj ▸ hpos)
      · exact Nat.cast_le.mp ((hj.trans_le hbw).trans hk)
    · rcases mem_image.mp hb with ⟨j, hj, rfl⟩
      exact mem_filter.mpr ⟨(mem_filter.mp hj).2, Rat.den_natCast j⟩
  rw [hS, prod_image fun j _ j' _ h ↦ Nat.cast_injective h, prod_filter_of_ne fun j _ hj ↦ ?_]
  by_contra hj'
  have h₀ : I.ramMultiplicity j = 0 :=
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i hi hij ↦ hj' (hij ▸ mem_image_of_mem I.ram hi))
  rw [h₀, pow_zero, Nat.gcd_one_left] at hj
  exact hj rfl

variable [Fact p.Prime] in
lemma add_le_of_mongeLevel_eq (he₀ : addVal 𝒪[F] (p : 𝒪[F]) = e₀) (h : IsMongeRoot q y p)
    (hP : I.IsRamificationPolygon q y) (hN : mongeLevel q y m = N) :
    m + I.ramificationIndex ≤ N := by
  rcases I.exists_isVertex (Nat.cast_nonneg m : (0 : ℚ) ≤ m) with ⟨k, hk, hv, h₁, h₂⟩
  rcases exists_natCast_eq_mul_mean he₀ h hP hk hv with ⟨σ, hσ, -⟩
  have h' : N = σ + p ^ (I.w - k) * m + I.ramificationIndex :=
    ENat.natCast_inj.mp (hN.symm.trans (mongeLevel_eq_add h hP hk hv h₁ (fun hlt ↦ (h₂ hlt).le) hσ))
  have hm : m ≤ p ^ (I.w - k) * m :=
    Nat.le_mul_of_pos_left m (pow_pos (Fact.out : p.Prime).pos _)
  omega

lemma dvd_algebraMap_of_mem_maximalIdeal (h : IsMongeRoot q y p) (hϖ : Irreducible ϖ) {x : 𝒪[F]}
    (hx : x ∈ 𝓂[F]) : y ∣ algebraMap 𝒪[F] 𝒪[L] x := by
  have hϖy : y ^ 1 ∣ algebraMap 𝒪[F] 𝒪[L] ϖ := by
    rw [pow_dvd_iff_le_addVal h.irreducible, h.addVal_algebraMap, addVal_uniformizer hϖ, nsmul_one]
    exact_mod_cast h.natDegree_pos
  rw [pow_one] at hϖy
  rw [hϖ.maximalIdeal_eq, mem_span_singleton] at hx
  exact hϖy.trans (map_dvd _ hx)

lemma natCard_quotient_span_eq (htr : IsTotallyRamified F L) (hy : Irreducible y) :
    Nat.card (𝒪[L] ⧸ span {y}) = Nat.card 𝓀[F] := by
  rw [← hy.maximalIdeal_eq]
  exact (natCard_residueField F L).trans (by rw [htr.inertiaDegree_eq_one, pow_one])

variable [Fact p.Prime] [CharP 𝓀[L] p] in
lemma exists_pow_ramificationIndex_eq_mul (hϖ : Irreducible ϖ) (hy : F⟮(y : L)⟯ = ⊤)
    (hq : q ∈ I.mongeSemicanonicalPolynomials ϖ y D) {a : ℕ → 𝒪[F]}
    (ha : I.specialisation ϖ a = q) : ∃ v : 𝒪[L], y ^ I.ramificationIndex =
      algebraMap 𝒪[F] 𝒪[L] ϖ * v ∧ y ∣ v + algebraMap 𝒪[F] 𝒪[L] (a 0) := by
  have hst : IsMongeStage q y :=
    isMongeStage_of_mem_mongeSemicanonicalPolynomials hϖ hy hq
  have hn : q.natDegree = I.ramificationIndex :=
    ha ▸ natDegree_specialisation ϖ a
  have hpos : 0 < q.natDegree :=
    hn ▸ I.ramificationIndex_pos
  rcases exists_digits hst.isEisensteinAt hϖ with ⟨b, hb⟩
  have h₁ : ϖ ^ 2 ∣ q.coeff 0 - ϖ * a 0 := by
    simpa [ha, coeff_specialisation_of_lt ϖ 0 I.ramificationIndex_pos, I.zero_mem_genericIndices]
      using pow_dvd_coeff_specialisation_sub I ϖ (f := a) (f' := 0)
        fun τ _ hτ ↦ absurd hτ τ.not_lt_zero
  rw [hb 0 hpos, ← mul_sub, pow_two, mul_dvd_mul_iff_left hϖ.ne_zero] at h₁
  have h₂ : y ∣ algebraMap 𝒪[F] 𝒪[L] (b 0 - a 0) :=
    dvd_algebraMap_of_mem_maximalIdeal hst.isMongeRoot hϖ
      (hϖ.maximalIdeal_eq ▸ mem_span_singleton.mpr h₁)
  refine ⟨-∑ i ∈ range q.natDegree, algebraMap 𝒪[F] 𝒪[L] (b i) * y ^ i, ?_, ?_⟩
  · rw [← hn]
    exact pow_natDegree_eq_mul_neg_sum hst.monic hb hq.1
  · rw [← sub_sub_cancel (algebraMap 𝒪[F] 𝒪[L] (b 0)) (algebraMap 𝒪[F] 𝒪[L] (a 0)), ← map_sub,
      ← add_sub_assoc]
    exact dvd_sub (mem_span_singleton.mp (neg_sum_add_mem_span_singleton hpos)) h₂

variable [Fact p.Prime] [CharP 𝓀[L] p] in
/-- **The residue of the quotient of two reduced uniformisers is an `e`-th root of unity** (cf.
Monge, arXiv:1109.4617, Definition 1 (p. 6), the paragraph after Algorithm 1 (p. 7) and the case
`t_i = 0` of §2.3 (p. 10); a step towards the closing sentence of LMFDB `lf.family_polynomial`): if
semicanonical polynomials `q` and `q'` have roots `y` and `y' = y t` generating `L` over `K_f`, and
`θ ∈ 𝒪_{K_f}` is congruent to `t` modulo `y`, then `θ ^ e ≡ 1` modulo the maximal ideal,
`e = ε p ^ w`. Writing `y ^ e = ϖ v` with `v ≡ -d_0`, and `y' ^ e = ϖ v'` with `v' ≡ -d_0'`, gives
`d_0' ≡ d_0 θ ^ e`, and `θ ^ e` is an `ε`-th power, so `d_0' = d_0` by the uniqueness of the
representatives of `λ^× / (λ^×)^ε`. -/
lemma pow_ramificationIndex_sub_one_mem_maximalIdeal (hϖ : Irreducible ϖ) (hy : F⟮(y : L)⟯ = ⊤)
    (hy' : F⟮(y' : L)⟯ = ⊤) (hq : q ∈ I.mongeSemicanonicalPolynomials ϖ y D)
    (hq' : q' ∈ I.mongeSemicanonicalPolynomials ϖ y' D) {t : 𝒪[L]} (ht : y' = y * t) {θ : 𝒪[F]}
    (hθ : y ∣ algebraMap 𝒪[F] 𝒪[L] θ - t) : θ ^ I.ramificationIndex - 1 ∈ 𝓂[F] := by
  have hst : IsMongeStage q y :=
    isMongeStage_of_mem_mongeSemicanonicalPolynomials hϖ hy hq
  have htu : IsUnit t :=
    ((isMongeStage_of_mem_mongeSemicanonicalPolynomials hϖ hy' hq').irreducible.isUnit_or_isUnit
      ht).resolve_left hst.irreducible.not_isUnit
  rcases hq.2 with ⟨a, ha, hqa⟩
  rcases hq'.2 with ⟨a', ha', hqa'⟩
  rcases exists_pow_ramificationIndex_eq_mul hϖ hy hq hqa with ⟨v, hv, hvy⟩
  rcases exists_pow_ramificationIndex_eq_mul hϖ hy' hq' hqa' with ⟨v', hv', hvy'⟩
  have hϖ₀ : algebraMap 𝒪[F] 𝒪[L] ϖ ≠ 0 := fun h ↦ hst.irreducible.ne_zero <|
    (pow_eq_zero_iff I.ramificationIndex_pos.ne').mp (by rw [hv, h, zero_mul])
  have hvv : v' = v * t ^ I.ramificationIndex := by
    refine mul_left_cancel₀ hϖ₀ ?_
    rw [← hv', ht, mul_pow, hv, mul_assoc]
  have h₁ : y ∣ algebraMap 𝒪[F] 𝒪[L] (a' 0 - a 0 * θ ^ I.ramificationIndex) := by
    have h₂ : algebraMap 𝒪[F] 𝒪[L] (a' 0 - a 0 * θ ^ I.ramificationIndex) = v' +
        algebraMap 𝒪[F] 𝒪[L] (a' 0) - (v + algebraMap 𝒪[F] 𝒪[L] (a 0)) * t ^ I.ramificationIndex -
          algebraMap 𝒪[F] 𝒪[L] (a 0) *
              (algebraMap 𝒪[F] 𝒪[L] θ ^ I.ramificationIndex - t ^ I.ramificationIndex) := by
      rw [hvv, map_sub, map_mul, map_pow]
      ring1
    rw [h₂]
    exact dvd_sub (dvd_sub ((Dvd.intro t ht.symm).trans hvy') (hvy.mul_right _))
      ((hθ.trans (sub_dvd_pow_sub_pow _ _ _)).mul_left _)
  have hθu : IsUnit θ := notMem_maximalIdeal.mp fun hθm ↦ hst.irreducible.not_isUnit <|
    isUnit_of_dvd_unit
      ((dvd_sub_right (dvd_algebraMap_of_mem_maximalIdeal hst.isMongeRoot hϖ hθm)).mp hθ) htu
  have hau : IsUnit (a 0) :=
    notMem_maximalIdeal.mp <| SemicanonicalChoice.notMem_of_mem_unitReps _ <|
      (D.toSemicanonicalChoice _).coeffSet_zero ▸ ha 0 I.zero_mem_genericIndices
  have h₃ : a' 0 - a 0 * θ ^ I.ramificationIndex ∈ 𝓂[F] :=
    mem_maximalIdeal_of_dvd_algebraMap hst.irreducible h₁
  have heq : a' 0 = a 0 := by
    refine (D.existsUnique_mem_unitReps (hau.map (algebraMap 𝒪[F] (𝒪[F] ⧸ 𝓂[F]))).unit).unique
      ⟨(D.toSemicanonicalChoice _).coeffSet_zero.subset (ha' 0 I.zero_mem_genericIndices),
        ((hθu.pow (p ^ I.w)).map (algebraMap 𝒪[F] (𝒪[F] ⧸ 𝓂[F]))).unit, ?_⟩
      ⟨(D.toSemicanonicalChoice _).coeffSet_zero.subset (ha 0 I.zero_mem_genericIndices), 1, ?_⟩
    · rw [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec, IsUnit.unit_spec, ← map_pow,
        ← pow_mul, ← map_mul, Quotient.algebraMap_eq, Ideal.Quotient.eq]
      rwa [ramificationIndex, mul_comm I.ε] at h₃
    · rw [one_pow, mul_one, IsUnit.unit_spec]
  rw [heq] at h₃
  rw [← neg_sub, neg_mem_iff, ← unit_mul_mem_iff_mem _ hau, mul_sub, mul_one]
  exact h₃

variable [Fact p.Prime] [CharP 𝓀[L] p] in
/-- **Reduced uniformisers congruent far enough down are roots of the same polynomial** (cf. Monge,
arXiv:1109.4617, Lemma 3 and the discussion after it, p. 6; a step towards the closing sentence of
LMFDB `lf.family_polynomial`): if semicanonical polynomials `q` and `q'` have roots `y` and `y'`
with `y` generating `L` over `K_f` and `y ^ (m + 1) ∣ y' - y`, for an `m ≥ 1` above every index of
the generic polynomial, and `L` has the ramification polygon of `I`, then `q = q'`: their digits
agree below the level of `m`, which is at least `m + e`. -/
lemma eq_of_pow_succ_dvd_sub
    (hub : ∀ {g : 𝒪[F][X]} {π : 𝒪[L]}, IsMongeStage g π → I.IsRamificationPolygon g π)
    (hϖ : Irreducible ϖ) (he₀ : addVal 𝒪[F] (p : 𝒪[F]) = e₀) (hy : F⟮(y : L)⟯ = ⊤)
    (hq : q ∈ I.mongeSemicanonicalPolynomials ϖ y D)
    (hq' : q' ∈ I.mongeSemicanonicalPolynomials ϖ y' D) (hm : 1 ≤ m)
    (hσ : ∀ σ ∈ I.genericIndices, σ < m) (hdvd : y ^ (m + 1) ∣ y' - y) : q = q' := by
  rcases hdvd with ⟨z, hz⟩
  have hst : IsMongeStage q y :=
    isMongeStage_of_mem_mongeSemicanonicalPolynomials hϖ hy hq
  rcases exists_mongeLevel_eq m he₀ hst.isMongeRoot (hub hst) with ⟨N, hN⟩
  have hle : m + I.ramificationIndex ≤ N :=
    add_le_of_mongeLevel_eq he₀ hst.isMongeRoot (hub hst) hN
  rcases hq.2 with ⟨a, ha, hqa⟩
  rcases hq'.2 with ⟨a', ha', hqa'⟩
  rw [← hqa, ← hqa']
  exact specialisation_congr ϖ fun σ hσ' ↦ eq_of_add_lt_mongeLevel hϖ hy hq hq' hm
    (eq_add_of_sub_eq' hz) hN (fun τ hτ ↦ SemicanonicalChoice.coeffSet_subset_reps _ (ha τ hτ))
    (fun τ hτ ↦ SemicanonicalChoice.coeffSet_subset_reps _ (ha' τ hτ)) hqa hqa' hσ'
    ((Nat.add_lt_add_right (hσ σ hσ') _).trans_le hle)

variable [Fact p.Prime] [CharP 𝓀[L] p] in
/-- **The ambiguity bound over `K_f`** (LMFDB `lf.family_polynomial`, the closing sentence over
`K_f`; cf. Monge, arXiv:1109.4617, §2.3, pp. 9–11: his count `B_{L/K}` of p. 10 as an inequality,
with a bound on the roots of `S_m` that the paper does not state): let `L / K_f` be totally
ramified, all of whose stages have the ramification polygon of `I`, with Monge's subgroups invariant
under `π ↦ π + O(π ^ 2)`. Then at most `gcd(ε, q - 1) · ∏_j gcd(p ^ ρ_j, q)` semicanonical
polynomials have a root generating `L`, for the order `q` of the residue field of `K_f` and the
multiplicities `ρ_j` of the distinct integral rams. -/
lemma encard_setOfPred_mem_mongeSemicanonicalPolynomials_le (htr : IsTotallyRamified F L)
    (hub : ∀ {g : 𝒪[F][X]} {π : 𝒪[L]}, IsMongeStage g π → I.IsRamificationPolygon g π)
    (hinv : ∀ {g g' : 𝒪[F][X]} {π π' : 𝒪[L]}, IsMongeStage g π → IsMongeStage g' π' →
      π ^ 2 ∣ π' - π → mongeSubgroup ϖ 𝓂[F] g' π' = mongeSubgroup ϖ 𝓂[F] g π) (hϖ : Irreducible ϖ)
    (he₀ : addVal 𝒪[F] (p : 𝒪[F]) = e₀) :
    {q | ∃ y : 𝒪[L], F⟮(y : L)⟯ = ⊤ ∧ q ∈ I.mongeSemicanonicalPolynomials ϖ y D}.encard ≤
      (I.ε.gcd (Nat.card 𝓀[F] - 1) *
          ∏ b ∈ ((Icc 1 I.w).image I.ram).filter (·.den = 1),
            (p ^ I.ramMultiplicity b).gcd (Nat.card 𝓀[F]) : ℕ) := by
  classical
  have hcF : CharP 𝓀[F] p :=
    ((algebraMap 𝓀[F] 𝓀[L]).charP_iff (algebraMap 𝓀[F] 𝓀[L]).injective p).mpr ‹_›
  have hR : Finite D.reps :=
    D.finite_reps.to_subtype
  have hfin :
      {q | ∃ y : 𝒪[L], F⟮(y : L)⟯ = ⊤ ∧ q ∈ I.mongeSemicanonicalPolynomials ϖ y D}.Finite := by
    refine (Set.finite_range fun v : I.genericIndices → D.reps ↦ I.specialisation ϖ fun σ ↦
      if h : σ ∈ I.genericIndices then (v ⟨σ, h⟩ : 𝒪[F]) else 0).subset ?_
    rintro _ ⟨_, -, -, a, ha, rfl⟩
    exact ⟨fun σ ↦ ⟨a σ, SemicanonicalChoice.coeffSet_subset_reps _ (ha σ σ.2)⟩,
      specialisation_congr ϖ fun σ hσ ↦ dite_eq_left hσ⟩
  choose! r hr using fun q (hq : ∃ y : 𝒪[L], F⟮(y : L)⟯ = ⊤ ∧
    q ∈ I.mongeSemicanonicalPolynomials ϖ y D) ↦ hq
  have hr' (q : 𝒪[F][X]) (hq : q ∈ hfin.toFinset) :
      F⟮(r q : L)⟯ = ⊤ ∧ q ∈ I.mongeSemicanonicalPolynomials ϖ (r q) D :=
    hr q (hfin.mem_toFinset.mp hq)
  have hst (q : 𝒪[F][X]) (hq : q ∈ hfin.toFinset) : IsMongeStage q (r q) :=
    isMongeStage_of_mem_mongeSemicanonicalPolynomials hϖ (hr' q hq).1 (hr' q hq).2
  have hcls (n : ℕ) {π : 𝒪[L]} (hπ : Irreducible π) (q₁ q₂ : 𝒪[F][X]) :
      Ideal.Quotient.mk (𝓂[L] ^ n) (r q₁) = Ideal.Quotient.mk (𝓂[L] ^ n) (r q₂) ↔
        π ^ n ∣ r q₁ - r q₂ := by
    rw [Ideal.Quotient.eq, hπ.maximalIdeal_eq, span_singleton_pow, mem_span_singleton]
  have hind (k : ℕ) : #(hfin.toFinset.image fun q ↦ Ideal.Quotient.mk (𝓂[L] ^ (k + 2)) (r q)) ≤
      I.ε.gcd (Nat.card 𝓀[F] - 1) *
          ∏ j ∈ Icc 1 k, (p ^ I.ramMultiplicity j).gcd (Nat.card 𝓀[F]) := by
    induction k with
    | zero =>
      rw [Icc_eq_empty_of_lt zero_lt_one, prod_empty, mul_one]
      rcases hfin.toFinset.eq_empty_or_nonempty with h | ⟨q₀, hq₀⟩
      · rw [h, image_empty, card_empty]
        exact Nat.zero_le _
      have hirr : Irreducible (r q₀) :=
        (hst q₀ hq₀).irreducible
      choose! t ht using fun q (hq : q ∈ hfin.toFinset) ↦
        associated_of_irreducible 𝒪[L] hirr (hst q hq).irreducible
      choose θ hθ using fun q ↦ exists_dvd_sub_of_surjective htr hirr (t q : 𝒪[L])
      refine (card_image_le_ncard_of_mapsTo (fun q ↦ residue 𝒪[F] (θ q))
        {x : 𝓀[F] | x ^ I.ramificationIndex = 1}.toFinite (fun q hq ↦ ?_)
        fun q hq q' hq' h ↦ ?_).trans ncard_setOfPred_pow_ramificationIndex_eq_one_le
      · rw [Set.mem_ofPred_eq, ← map_pow, ← sub_eq_zero, ← map_one (residue 𝒪[F]), ← map_sub,
          residue_eq_zero_iff]
        exact pow_ramificationIndex_sub_one_mem_maximalIdeal hϖ (hr' q₀ hq₀).1 (hr' q hq).1
          (hr' q₀ hq₀).2 (hr' q hq).2 (ht q hq).symm (hθ q)
      · rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff] at h
        have h₁ : r q₀ ∣ (t q : 𝒪[L]) - t q' := by
          have h₂ : (t q : 𝒪[L]) - t q' = algebraMap 𝒪[F] 𝒪[L] (θ q - θ q') -
              (algebraMap 𝒪[F] 𝒪[L] (θ q) - t q) + (algebraMap 𝒪[F] 𝒪[L] (θ q') - t q') := by
            rw [map_sub]
            ring1
          rw [h₂]
          exact dvd_add (dvd_sub (dvd_algebraMap_of_mem_maximalIdeal (hst q₀ hq₀).isMongeRoot hϖ h)
            (hθ q)) (hθ q')
        refine (hcls 2 hirr q q').mpr ?_
        rw [← ht q hq, ← ht q' hq', ← mul_sub, pow_two]
        exact mul_dvd_mul_left _ h₁
    | succ k ih =>
      rw [prod_Icc_succ_top (Nat.le_add_left 1 k), ← mul_assoc]
      refine (card_image_le_card_image_mul hfin.toFinset
        (fun q ↦ Ideal.Quotient.mk (𝓂[L] ^ (k + 2)) (r q)) fun b ↦ ?_).trans
        (Nat.mul_le_mul_right _ ih)
      rcases (hfin.toFinset.filter fun q ↦
        Ideal.Quotient.mk (𝓂[L] ^ (k + 2)) (r q) = b).eq_empty_or_nonempty with h | ⟨q₀, hq⟩
      · rw [h, image_empty, card_empty]
        exact Nat.zero_le _
      rcases mem_filter.mp hq with ⟨hq₀, rfl⟩
      have hirr : Irreducible (r q₀) :=
        (hst q₀ hq₀).irreducible
      have hfq : Finite (𝒪[L] ⧸ span {r q₀}) := by
        rw [← hirr.maximalIdeal_eq]
        exact inferInstanceAs (Finite 𝓀[L])
      choose! z hz using fun q (hq : q ∈ hfin.toFinset.filter fun q ↦
          Ideal.Quotient.mk (𝓂[L] ^ (k + 2)) (r q) = Ideal.Quotient.mk (𝓂[L] ^ (k + 2)) (r q₀)) ↦
        (hcls (k + 2) hirr q q₀).mp (mem_filter.mp hq).2
      refine (card_image_le_ncard_of_mapsTo (fun q ↦ algebraMap 𝒪[L] (𝒪[L] ⧸ span {r q₀}) (z q))
        {x | (mongePolynomial q₀ (r q₀) (k + 1)).eval x = 0}.toFinite (fun q hq ↦ ?_)
        fun q hq q' hq' h ↦ ?_).trans ?_
      · exact eval_mongePolynomial_eq_zero htr hub hinv hϖ he₀ (hr' q₀ hq₀).1 (hr' q₀ hq₀).2
          (hr' q (mem_filter.mp hq).1).2 (Nat.le_add_left 1 k) (eq_add_of_sub_eq' (hz q hq))
      · rw [Quotient.algebraMap_eq, Ideal.Quotient.eq, mem_span_singleton] at h
        refine (hcls (k + 2 + 1) hirr q q').mpr ?_
        rw [← sub_sub_sub_cancel_right (r q) (r q') (r q₀), hz q hq, hz q' hq', ← mul_sub,
          pow_succ (r q₀) (k + 2)]
        exact mul_dvd_mul_left _ h
      · have hp : r q₀ ∣ (p : 𝒪[L]) := by
          rw [← mem_span_singleton, ← hirr.maximalIdeal_eq, ← residue_eq_zero_iff, map_natCast,
            CharP.cast_eq_zero]
        refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos (Fact.out : p.Prime).pos _)) ?_
        rw [← natCard_quotient_span_eq htr hirr]
        exact ncard_setOfPred_eval_mongePolynomial_eq_zero_dvd he₀ (hst q₀ hq₀).isMongeRoot
          (hub (hst q₀ hq₀)) hp (Nat.le_add_left 1 k)
  have hw : I.ram I.w ≤ (I.genericIndices.sup id + ⌈I.ram I.w⌉₊ : ℕ) := by
    push_cast
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_le, prod_filter_den_eq_one_gcd_eq_prod_Icc hw]
  refine (card_image_of_injOn fun q hq q' hq' h ↦ ?_).symm.trans_le (hind _)
  exact eq_of_pow_succ_dvd_sub hub hϖ he₀ (hr' q hq).1 (hr' q hq).2 (hr' q' hq').2
    (Nat.le_add_left 1 _) (fun σ hσ ↦ Nat.lt_succ_of_le ((le_sup (f := id) hσ).trans
      (Nat.le_add_right _ _))) ((hcls _ (hst q hq).irreducible q' q).mp h.symm)

variable (K L M) in
lemma encard_setOfPred_mem_mongeSemicanonicalPolynomials_le_of_hasSameRams
    (hI : I.HasSameRams (herbrandInvariantOfTower K M L))
    (hf : inertiaDegree K L = Module.finrank K F) (hϖ : Irreducible ϖ) :
    {q | ∃ y : 𝒪[L], F⟮(y : L)⟯ = ⊤ ∧ q ∈ I.mongeSemicanonicalPolynomials ϖ y D}.encard ≤
      (I.ε.gcd (Nat.card 𝓀[F] - 1) *
          ∏ b ∈ ((Icc 1 I.w).image I.ram).filter (·.den = 1),
            (p ^ I.ramMultiplicity b).gcd (Nat.card 𝓀[F]) : ℕ) := by
  have hF : IsGalois F M :=
    IsGalois.tower_top_of_isGalois K F M
  have htr : IsTotallyRamified F L :=
    (IsUnramified.isTotallyRamified_iff_finrank_eq K F L).mpr hf.symm
  rcases hI.prime_eq with rfl
  have hfact : Fact (ringChar 𝓀[K]).Prime :=
    ⟨CharP.prime_ringChar _⟩
  have hcL : CharP 𝓀[L] (ringChar 𝓀[K]) :=
    charP_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[L]).injective _
  rcases exists_addVal_natCast_eq K F (Fact.out : (ringChar 𝓀[K]).Prime).ne_zero with ⟨e₀, he₀⟩
  exact encard_setOfPred_mem_mongeSemicanonicalPolynomials_le htr
    (IsMongeStage.isRamificationPolygon_of_hasSameRams K M hI)
    (fun hst hst' hdvd ↦ funext fun σ ↦ mongeSubgroup_eq_of_pow_two_dvd_sub M 𝓂[F] σ hst.monic
      hst.isEisensteinAt hst.isRoot hst.adjoin_eq_top hst'.monic hst'.isEisensteinAt hst'.isRoot
      hst'.adjoin_eq_top hϖ hdvd) hϖ he₀

lemma encard_setOfPred_eq_restrictScalars_adjoin_le (hp : ringChar 𝓀[K] = p)
    {E : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K E] (hFE : Kf ≤ E)
    (hfin : Module.finrank K Kf = I.f)
    (hur : letI : ValuativeRel Kf := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) Kf
      letI : TopologicalSpace Kf := finiteIntermediateFieldTopology K (AlgebraicClosure K) Kf
      haveI : IsNonarchimedeanLocalField Kf :=
        finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) Kf
      haveI : ValuativeExtension K Kf :=
        finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) Kf
      IsUnramified K Kf) (hI : I.IsInvariantOf K E) :
    letI : ValuativeRel Kf := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) Kf
    letI : Algebra 𝒪[Kf] (AlgebraicClosure K) :=
      ((algebraMap Kf (AlgebraicClosure K)).comp (algebraMap 𝒪[Kf] Kf)).toAlgebra
    ∀ ϖ : 𝒪[Kf], Irreducible ϖ → ∀ C : I.MongeChoice 𝓂[Kf],
      {q | ∃ α : AlgebraicClosure K, E = (IntermediateField.adjoin Kf {α}).restrictScalars K ∧
        q ∈ I.mongeSemicanonicalPolynomials ϖ
          (⟨α, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin 𝒪[Kf] {α}) C}.encard ≤
        (I.ε.gcd (Nat.card 𝓀[Kf] - 1) *
            ∏ b ∈ ((Icc 1 I.w).image I.ram).filter (·.den = 1),
              (p ^ I.ramMultiplicity b).gcd (Nat.card 𝓀[Kf]) : ℕ) := by
  subst hp
  let vF : ValuativeRel Kf :=
    finiteIntermediateFieldValuativeRel K _ Kf
  let tF : TopologicalSpace Kf :=
    finiteIntermediateFieldTopology K _ Kf
  have hF : IsNonarchimedeanLocalField Kf :=
    finiteIntermediateField_isNonarchimedeanLocalField K _ Kf
  have hKF : ValuativeExtension K Kf :=
    finiteIntermediateField_valuativeExtension K _ Kf
  have hur' : IsUnramified K Kf :=
    hur
  let vE : ValuativeRel E :=
    finiteIntermediateFieldValuativeRel K _ E
  let tE : TopologicalSpace E :=
    finiteIntermediateFieldTopology K _ E
  have hE : IsNonarchimedeanLocalField E :=
    finiteIntermediateField_isNonarchimedeanLocalField K _ E
  have hKE : ValuativeExtension K E :=
    finiteIntermediateField_valuativeExtension K _ E
  let vM : ValuativeRel (galoisClosure K E) :=
    finiteIntermediateFieldValuativeRel K _ _
  let tM : TopologicalSpace (galoisClosure K E) :=
    finiteIntermediateFieldTopology K _ _
  have hM : IsNonarchimedeanLocalField (galoisClosure K E) :=
    finiteIntermediateField_isNonarchimedeanLocalField K _ _
  have hKM : ValuativeExtension K (galoisClosure K E) :=
    finiteIntermediateField_valuativeExtension K _ _
  have hEM : E ≤ galoisClosure K E :=
    le_galoisClosure E
  let aFE : Algebra Kf E :=
    (inclusion hFE).toAlgebra
  let aFM : Algebra Kf (galoisClosure K E) :=
    (inclusion (hFE.trans hEM)).toAlgebra
  let aEM : Algebra E (galoisClosure K E) :=
    (inclusion hEM).toAlgebra
  have sFE : IsScalarTower K Kf E :=
    .of_algebraMap_eq fun _ ↦ rfl
  have sFM : IsScalarTower K Kf (galoisClosure K E) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have sEM : IsScalarTower K E (galoisClosure K E) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have sFEM : IsScalarTower Kf E (galoisClosure K E) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have vFE : ValuativeExtension Kf E :=
    (inclusion hFE).valuativeExtension
  have vFM : ValuativeExtension Kf (galoisClosure K E) :=
    (inclusion (hFE.trans hEM)).valuativeExtension
  have vEM : ValuativeExtension E (galoisClosure K E) :=
    (inclusion hEM).valuativeExtension
  have fFM : Module.Finite Kf (galoisClosure K E) :=
    .of_restrictScalars_finite K Kf _
  have fEM : Module.Finite E (galoisClosure K E) :=
    .of_restrictScalars_finite K E _
  have hfact : Fact (ringChar 𝓀[K]).Prime :=
    ⟨CharP.prime_ringChar _⟩
  have hs : I.HasSameRams (herbrandInvariantOfTower K (galoisClosure K E) E) := by
    rw [← visibleHerbrandInvariant_eq_herbrandInvariantOfTower E]
    exact hasSameRams_of_isInvariantOf hI (isInvariantOf_visibleHerbrandInvariant E)
  let aOK : Algebra 𝒪[Kf] (AlgebraicClosure K) :=
    ((algebraMap Kf (AlgebraicClosure K)).comp (algebraMap 𝒪[Kf] Kf)).toAlgebra
  intro ϖ hϖ C
  refine (Set.encard_le_encard fun q hq ↦ ?_).trans
    (encard_setOfPred_mem_mongeSemicanonicalPolynomials_le_of_hasSameRams K E (galoisClosure K E) hs
      (hI.1.trans hfin.symm) hϖ (D := C))
  rcases hq with ⟨α, hEα, hq⟩
  have hαE : α ∈ E := by
    rw [hEα]
    exact IntermediateField.mem_adjoin_simple_self Kf α
  rcases hq.2 with ⟨f, -, hqf⟩
  have hq₀ : aeval α q = 0 := by
    have h₁ : aeval (⟨α, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin 𝒪[Kf] {α}) q = 0 :=
      hq.1
    rwa [← Subalgebra.coe_eq_zero, aeval_subalgebra_coe] at h₁
  have halg : Algebra.IsAlgebraic Kf E :=
    .tower_top (K := K) Kf
  have hmem : (⟨α, hαE⟩ : E) ∈ 𝒪[E] := by
    rw [integerRing_eq_integralClosure Kf E, Subalgebra.mem_toSubring, mem_integralClosure_iff]
    refine ⟨q, hqf ▸ monic_specialisation ϖ f, (algebraMap E (AlgebraicClosure K)).injective ?_⟩
    rw [hom_eval₂, map_zero]
    exact hq₀
  have hgen : Kf⟮((⟨⟨α, hαE⟩, hmem⟩ : 𝒪[E]) : E)⟯ = ⊤ :=
    adjoin_eq_top_of_eq_restrictScalars hFE hEα
  let φ : 𝒪[E] →ₐ[𝒪[Kf]] AlgebraicClosure K :=
    { (algebraMap E (AlgebraicClosure K)).comp (algebraMap 𝒪[E] E) with
      commutes' := fun r ↦ by
        have h₁ : ((algebraMap 𝒪[Kf] 𝒪[E] r : 𝒪[E]) : E) = algebraMap Kf E (r : Kf) :=
          rfl
        exact congrArg (algebraMap E (AlgebraicClosure K)) h₁ }
  have hφ : Function.Injective φ := fun a b hab ↦
    Subtype.ext ((algebraMap E (AlgebraicClosure K)).injective hab)
  have hroot : (q.map (algebraMap 𝒪[Kf] 𝒪[E])).IsRoot ⟨⟨α, hαE⟩, hmem⟩ := by
    rw [IsRoot, eval_map, ← aeval_def]
    refine hφ ?_
    rw [map_zero, ← aeval_algHom_apply]
    exact hq₀
  rcases exists_algEquiv_adjoin φ hφ (algebra_adjoin_eq_top_of_eisenstein_adjoin_eq_top
    (isEisensteinAt_of_mem_mongeSemicanonicalPolynomials hϖ hq) hroot hgen) with ⟨e, he⟩
  refine ⟨⟨⟨α, hαE⟩, hmem⟩, hgen, ?_⟩
  rw [← mongeSemicanonicalPolynomials_algEquiv ϖ _ C e, he]
  exact hq

lemma encard_le_ambiguity_of_forall_le (hp : ringChar 𝓀[K] = p) (hfin : Module.finrank K Kf = I.f)
    (hur : letI : ValuativeRel Kf := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) Kf
      letI : TopologicalSpace Kf := finiteIntermediateFieldTopology K (AlgebraicClosure K) Kf
      haveI : IsNonarchimedeanLocalField Kf :=
        finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) Kf
      haveI : ValuativeExtension K Kf :=
        finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) Kf
      IsUnramified K Kf)
    (hle : ∀ (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E],
      I.IsInvariantOf K E → Kf ≤ E) :
    letI : ValuativeRel Kf := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) Kf
    letI : Algebra 𝒪[Kf] (AlgebraicClosure K) :=
      ((algebraMap Kf (AlgebraicClosure K)).comp (algebraMap 𝒪[Kf] Kf)).toAlgebra
    ∀ ϖ : 𝒪[Kf], Irreducible ϖ → ∀ C : I.MongeChoice 𝓂[Kf], ∀ c ∈ I.family K,
      {q | ∃ α : AlgebraicClosure K, ∃ E : FiniteExtension K,
        E.1 = (IntermediateField.adjoin Kf {α}).restrictScalars K ∧ Quotient.mk _ E = c ∧
          q ∈ I.mongeSemicanonicalPolynomials ϖ
            (⟨α, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin 𝒪[Kf] {α}) C}.encard ≤
        I.ambiguity K := by
  let vF : ValuativeRel Kf :=
    finiteIntermediateFieldValuativeRel K _ Kf
  let tF : TopologicalSpace Kf :=
    finiteIntermediateFieldTopology K _ Kf
  have hF : IsNonarchimedeanLocalField Kf :=
    finiteIntermediateField_isNonarchimedeanLocalField K _ Kf
  have hKF : ValuativeExtension K Kf :=
    finiteIntermediateField_valuativeExtension K _ Kf
  have hur' : IsUnramified K Kf :=
    hur
  have hcard : Nat.card 𝓀[Kf] = Nat.card 𝓀[K] ^ I.f := by
    rw [natCard_residueField K, IsUnramified.inertiaDegree_eq_finrank, hfin]
  let aOK : Algebra 𝒪[Kf] (AlgebraicClosure K) :=
    ((algebraMap Kf (AlgebraicClosure K)).comp (algebraMap 𝒪[Kf] Kf)).toAlgebra
  let fG : Fintype Gal(Kf/K) :=
    Fintype.ofFinite _
  intro ϖ hϖ C c hc
  rcases hc with ⟨E₀, hE₀, rfl⟩
  have hfd₀ : FiniteDimensional K E₀.1 :=
    E₀.2
  have hI (σ : Gal(Kf/K)) :
      I.IsInvariantOf K (E₀.1.map (σ.liftNormal (AlgebraicClosure K)).symm.toAlgHom) :=
    IsInvariantOf.of_algEquiv (E₀.1.equivMap _) hE₀
  refine (Set.encard_le_encard fun q hq ↦ ?_).trans ((Set.encard_iUnion_le_of_fintype _).trans
    ((sum_le_sum fun σ _ ↦ encard_setOfPred_eq_restrictScalars_adjoin_le hp (hle _ (hI σ)) hfin hur
      (hI σ) ϖ hϖ C).trans_eq ?_))
  · rcases hq with ⟨α, E, hE, hEc, hqα⟩
    rcases Quotient.exact hEc with ⟨φ⟩
    let ψ : Gal(AlgebraicClosure K/K) :=
      φ.liftNormal (AlgebraicClosure K)
    let τ : Gal(AlgebraicClosure K/K) :=
      (ψ.restrictNormal Kf).liftNormal (AlgebraicClosure K)
    let χ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K :=
      τ.symm.toAlgHom.comp ψ.toAlgHom
    have hχ : Set.EqOn χ id Kf := fun x hx ↦
      τ.symm_apply_eq.mpr <| (ψ.restrictNormal_commutes Kf ⟨x, hx⟩).symm.trans
        ((ψ.restrictNormal Kf).liftNormal_commutes (AlgebraicClosure K) ⟨x, hx⟩).symm
    refine Set.mem_iUnion.mpr ⟨ψ.restrictNormal Kf, χ α, ?_, ?_⟩
    · have hE₀ : E.1.map ψ.toAlgHom = E₀.1 := by
        ext x
        refine ⟨?_, fun hx ↦ ⟨φ.symm ⟨x, hx⟩, (φ.symm ⟨x, hx⟩).2, ?_⟩⟩
        · rintro ⟨x, hx, rfl⟩
          exact (congrArg (· ∈ E₀.1) (φ.liftNormal_commutes (AlgebraicClosure K) ⟨x, hx⟩)).mpr
            (φ ⟨x, hx⟩).2
        · exact (φ.liftNormal_commutes (AlgebraicClosure K) _).trans
            (congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩))
      have h₁ : ((IntermediateField.adjoin Kf {α}).restrictScalars K).map χ =
          (IntermediateField.adjoin Kf {χ α}).restrictScalars K := by
        rw [IntermediateField.restrictScalars_adjoin, adjoin_map,
          IntermediateField.restrictScalars_adjoin, Set.image_union, Set.image_singleton,
          hχ.image_eq_self]
      exact (congrArg (IntermediateField.map τ.symm.toAlgHom) hE₀.symm).trans <|
        (E.1.map_map _ _).trans <| (congrArg (IntermediateField.map χ) hE).trans h₁
    · let χ' : AlgebraicClosure K ≃ₐ[𝒪[Kf]] AlgebraicClosure K :=
        AlgEquiv.ofCommutes (ψ.trans τ.symm).toRingEquiv fun r ↦ hχ (r : Kf).2
      have h₁ : (Algebra.adjoin 𝒪[Kf] {α}).map (χ' : AlgebraicClosure K →ₐ[𝒪[Kf]]
          AlgebraicClosure K) = Algebra.adjoin 𝒪[Kf] {χ' α} := by
        rw [AlgHom.map_adjoin, Set.image_singleton]
        rfl
      let e : Algebra.adjoin 𝒪[Kf] {α} ≃ₐ[𝒪[Kf]] Algebra.adjoin 𝒪[Kf] {χ' α} :=
        (χ'.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ h₁)
      have he : e ⟨α, Algebra.subset_adjoin rfl⟩ = ⟨χ' α, Algebra.subset_adjoin rfl⟩ :=
        rfl
      rw [← mongeSemicanonicalPolynomials_algEquiv ϖ _ C e, he] at hqα
      exact hqα
  · rw [sum_const, card_univ, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, hfin,
      nsmul_eq_mul, hcard, ← Nat.cast_mul, ambiguity, mul_assoc]
    rfl

variable (I K) in
/-- **The ambiguity bounds the number of semicanonical polynomials of each extension in the family**
(LMFDB `lf.family_polynomial`, the closing sentence; over `K_f`, Monge's count of arXiv:1109.4617,
§2.3, pp. 9–11, as an inequality): if `K` has residue characteristic `p`, then for every uniformiser
`ϖ` of the unramified extension `K_f` of `K` of degree `f` inside `K̄`, all choices `C` of
representatives and every class `c` in the family `I / K`, at most `Amb(I / K)` semicanonical
polynomials over `𝒪_{K_f}` have a root `α ∈ K̄` such that `K_f(α)` lies in `c`, where `Amb(I / K)`
is the ambiguity of LMFDB `lf.family_ambiguity`. A `K`-isomorphism from `K_f(α)` onto a fixed
extension `E₀` in `c` extends to an automorphism `ψ` of `K̄`; for an extension `τ` to `K̄` of the
restriction of `ψ` to `K_f`, the automorphism `τ⁻¹ ψ` fixes `K_f`, so the polynomial is
semicanonical at `τ⁻¹ ψ α`, which generates `τ⁻¹ E₀`, one of `f` conjugates of `E₀`. This passage to
`K` is not in Monge's paper. -/
lemma encard_le_ambiguity (hp : ringChar 𝓀[K] = p) :
    letI Kf : IntermediateField K (AlgebraicClosure K) :=
      unramifiedExtension K (AlgebraicClosure K) I.f
    letI : ValuativeRel Kf := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) Kf
    letI : Algebra 𝒪[Kf] (AlgebraicClosure K) :=
      ((algebraMap Kf (AlgebraicClosure K)).comp (algebraMap 𝒪[Kf] Kf)).toAlgebra
    ∀ ϖ : 𝒪[Kf], Irreducible ϖ → ∀ C : I.MongeChoice 𝓂[Kf], ∀ c ∈ I.family K,
      {q | ∃ α : AlgebraicClosure K, ∃ E : FiniteExtension K,
        E.1 = (IntermediateField.adjoin Kf {α}).restrictScalars K ∧ Quotient.mk _ E = c ∧
          q ∈ I.mongeSemicanonicalPolynomials ϖ
            (⟨α, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin 𝒪[Kf] {α}) C}.encard ≤
        I.ambiguity K := by
  let vF : ValuativeRel (unramifiedExtension K (AlgebraicClosure K) I.f) :=
    finiteIntermediateFieldValuativeRel K _ _
  let tF : TopologicalSpace (unramifiedExtension K (AlgebraicClosure K) I.f) :=
    finiteIntermediateFieldTopology K _ _
  have hF : IsNonarchimedeanLocalField (unramifiedExtension K (AlgebraicClosure K) I.f) :=
    finiteIntermediateField_isNonarchimedeanLocalField K _ _
  have hKF : ValuativeExtension K (unramifiedExtension K (AlgebraicClosure K) I.f) :=
    finiteIntermediateField_valuativeExtension K _ _
  exact encard_le_ambiguity_of_forall_le hp (finrank_unramifiedExtension I.f_pos.ne')
    isUnramified_unramifiedExtension fun _ _ hE ↦ unramifiedExtension_le_of_isInvariantOf hE

end IsNonarchimedeanLocalField.HerbrandInvariant
