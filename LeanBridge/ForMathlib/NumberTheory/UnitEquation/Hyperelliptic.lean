import TauCeti.FieldTheory.IntermediateField.Adjoin.Roots
import TauCeti.NumberTheory.UnitEquation.TwoVariables
import TauCeti.RingTheory.DedekindDomain.SInteger.FiniteSupport
import TauCeti.RingTheory.DedekindDomain.SInteger.IntegralClosure
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.NumberField

/-!
# Siegel's theorem on the equation `y² = f(x)`

Let `K` be a number field, `S` a finite set of primes of `𝓞 K`, and `f ∈ K[X]` a polynomial with
three distinct roots of odd multiplicity, for instance a separable polynomial of degree at least
`3`. Siegel's theorem states that `f(x)` is a square in `K` for only finitely many `S`-integers `x`,
so that the equation `y² = f(x)` has only finitely many solutions `(x, y)` with `x` an `S`-integer
and `y ∈ K`.

The proof, as in Silverman's book, deduces this from the finiteness of the solutions in `S`-units of
`u + v = 1` (Tau Ceti's `TauCeti.NumberField.finite_setOf_unit_add_unit_eq_one`).

* After adjoining the three roots `e₁`, `e₂`, `e₃` to `K` and replacing `S` by the primes above it,
  they lie in `K`. As `eᵢ` is a root of odd multiplicity, the class of `x - eᵢ` modulo squares lies
  in the Selmer group `K(S, 2)` once `S` is large enough. This group is finite, so its elements all
  become squares in one finite extension `L` of `K`, and so do the `x - eᵢ`.
* If `x - eᵢ = zᵢ²` in `L` for an `S`-integer `x`, then `(zᵢ - zⱼ)(zᵢ + zⱼ) = eⱼ - eᵢ`, so the
  `zᵢ ± zⱼ` are `S`-units once `S` is large enough. Siegel's identity
  `(z₁ - z₂) + (z₂ - z₃) = z₁ - z₃`, for both signs of `z₂`, gives two solutions of `u + v = 1` in
  `S`-units, and these two solutions determine `x`.

## Main results

* `NumberField.finite_setOfPred_forall_isSquare_sub`: given three distinct elements `e₁`, `e₂`, `e₃`
  of `K`, the three `x - eᵢ` are all squares for only finitely many `S`-integers `x`.
* `Polynomial.exists_finset_forall_sub_mem_selmerGroup`: if `n` is prime to the multiplicity of `e`
  as a root of `f`, then for all large enough `S` and every `S`-integer `x` such that `f(x)` is an
  `n`-th power, the class of `x - e` modulo `n`-th powers lies in the Selmer group `K(S, n)`.
* `Polynomial.finite_setOfPred_isSquare_eval`: **Siegel's theorem**, if `f` has three distinct roots
  of odd multiplicity, then `f(x)` is a square for only finitely many `S`-integers `x`.
* `Polynomial.Separable.finite_setOfPred_sq_eq_eval`: **Siegel's theorem** for a separable `f` of
  degree at least `3`, the equation `y² = f(x)` has only finitely many solutions with `x` an
  `S`-integer.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IX.4.
-/

open Function IsDedekindDomain HeightOneSpectrum NumberField TauCeti

variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

namespace NumberField

/-- Given three distinct elements `e₁`, `e₂`, `e₃` of a number field `K` and a finite set `S` of
primes of `𝓞 K`, the elements `x - e₁`, `x - e₂` and `x - e₃` are all squares in `K` for only
finitely many `S`-integers `x`. -/
lemma finite_setOfPred_forall_isSquare_sub (hS : S.Finite) {e : Fin 3 → K} (he : e.Injective) :
    {x | x ∈ S.integer K ∧ ∀ i, IsSquare (x - e i)}.Finite := by
  classical
  let A : Finset K :=
    Finset.univ.image e ∪ Finset.univ.image fun p : Fin 3 × Fin 3 ↦ (e p.2 - e p.1)⁻¹
  rcases A.exists_finset_forall_subset_integer (R := 𝓞 K) with ⟨S₀, hS₀⟩
  let T : Finset (HeightOneSpectrum (𝓞 K)) := hS.toFinset ∪ S₀
  let O : Subalgebra (𝓞 K) K := (T : Set (HeightOneSpectrum (𝓞 K))).integer K
  let U : Subgroup Kˣ := (T : Set (HeightOneSpectrum (𝓞 K))).unit K
  have hA : (A : Set K) ⊆ O := hS₀ T (by simp [T])
  let P : Set (Kˣ × Kˣ) :=
    {p | p.1 ∈ U ∧ p.2 ∈ U ∧ ((1 : Kˣ) : K) * p.1 + ((1 : Kˣ) : K) * p.2 = 1}
  have hP : P.Finite := NumberField.finite_setOf_unit_add_unit_eq_one T 1 1
  refine ((hP.prod hP).image fun q ↦ e 0 + ((e 1 - e 0) / (q.1.1 * q.2.1) + 2 * (e 2 - e 0) +
    (e 2 - e 0) ^ 2 * (q.1.1 * q.2.1) / (e 1 - e 0)) / 4).subset ?_
  rintro x ⟨hx, hsq⟩
  have hxO : x ∈ O := Set.integer_mono K (by simp [T]) hx
  have hO {s : K} {i : Fin 3} (hs : x - e i = s ^ 2) : s ∈ O := fun v hv ↦ by
    refine (pow_le_one_iff_of_nonneg zero_le two_ne_zero).mp ?_
    rw [← map_pow, ← hs]
    exact sub_mem hxO (hA <| by simp [A]) v hv
  have hU {s t : K} {i j : Fin 3} (hij : i ≠ j) (hs : x - e i = s ^ 2) (ht : x - e j = t ^ 2) :
      ∃ u ∈ U, (u : K) = s - t := by
    have hst : (s - t) * ((s + t) * (e j - e i)⁻¹) = 1 := by
      field_simp [sub_ne_zero.mpr <| he.ne hij.symm]
      linear_combination ht - hs
    have he' : (e j - e i)⁻¹ ∈ O := hA <| by simp [A]
    refine ⟨.mk0 _ <| left_ne_zero_of_mul_eq_one hst, fun v hv ↦ ?_, rfl⟩
    refine eq_one_of_one_le_mul_left (sub_mem (hO hs) (hO ht) v hv)
      (mul_mem (add_mem (hO hs) (hO ht)) he' v hv) ?_
    rw [Units.val_mk0, ← map_mul, hst, map_one]
  have hsol {a b c : K} (ha : x - e 0 = a ^ 2) (hb : x - e 1 = b ^ 2) (hc : x - e 2 = c ^ 2) :
      ∃ p ∈ P, (p.1 : K) = (a - b) / (a - c) := by
    rcases hU (by simp) ha hb with ⟨u, hu, hu'⟩
    rcases hU (by simp) hb hc with ⟨v, hv, hv'⟩
    rcases hU (by simp) ha hc with ⟨w, hw, hw'⟩
    refine ⟨(u / w, v / w), ⟨div_mem hu hw, div_mem hv hw, ?_⟩, by simp [hu', hw']⟩
    simp only [Units.val_div_eq_div_val, Units.val_one]
    field_simp
    linear_combination hu' + hv' - hw'
  rcases (hsq 0).exists_sq with ⟨a, ha⟩
  rcases (hsq 1).exists_sq with ⟨b, hb⟩
  rcases (hsq 2).exists_sq with ⟨c, hc⟩
  rcases hsol ha hb hc with ⟨p, hp, hp'⟩
  rcases hsol ha (hb.trans (neg_sq b).symm) hc with ⟨q, hq, hq'⟩
  have hac : a - c ≠ 0 := fun h ↦ p.1.ne_zero <| by simp [hp', h]
  have he₁ : e 1 - e 0 ≠ 0 := sub_ne_zero.mpr <| he.ne <| by simp
  have he₂ : e 2 - e 0 = (a - c) * (a + c) := by
    linear_combination ha - hc
  have hpq : (p.1 * q.1 : K) = (e 1 - e 0) / (a - c) ^ 2 := by
    rw [hp', hq']
    field_simp
    linear_combination hb - ha
  refine ⟨(p, q), ⟨hp, hq⟩, ?_⟩
  simp only [hpq, he₂]
  field_simp
  linear_combination -4 * ha

end NumberField

namespace Polynomial

/-- Let `F` be the fraction field of a Dedekind domain `R`, let `f ∈ F[X]` be nonzero, and let
`e ∈ F` be such that `n` is prime to the multiplicity of `e` as a root of `f`. Then there is a
finite set `S₀` of primes of `R` such that, for every set `S` of primes containing `S₀` and every
`S`-integer `x` for which `f(x)` is an `n`-th power, the class of `x - e` modulo `n`-th powers lies
in the Selmer group `F(S, n)`. -/
lemma exists_finset_forall_sub_mem_selmerGroup {R F : Type*} [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] {f : F[X]} (hf : f ≠ 0) {e : F} {n : ℕ}
    (hn : n.Coprime (f.rootMultiplicity e)) : ∃ S₀ : Finset (HeightOneSpectrum R),
    ∀ S : Set (HeightOneSpectrum R), (S₀ : Set (HeightOneSpectrum R)) ⊆ S → ∀ x ∈ S.integer F,
    ∀ y : F, y ^ n = f.eval x → ∀ u : Fˣ, (u : F) = x - e → (u : Units.ModPow F n) ∈ F⟮S,n⟯ := by
  classical
  rcases f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf e with ⟨g, hfg, hge⟩
  rcases (insert e (insert (g.eval e)⁻¹ g.coeffs)).exists_finset_forall_subset_integer (R := R) with
    ⟨S₀, hS₀⟩
  refine ⟨S₀, fun S hS x hx y hy u hu ↦ mk_mem_selmerGroup_iff.mpr fun v hv ↦ ?_⟩
  have he : e ∈ S.integer F := hS₀ S hS (by simp)
  have hle : v.valuation F u ≤ 1 := hu ▸ sub_mem hx he v hv
  rcases hle.eq_or_lt with h1 | hlt
  · simp [h1]
  rcases (mem_lifts (f := algebraMap (S.integer F) F) g).mp ((lifts_iff_coeffs_subset_range g).mpr
    fun c hc ↦ ⟨⟨c, hS₀ S hS (by simp [hc])⟩, rfl⟩) with ⟨G, hG⟩
  have hGg (a : F) (ha : a ∈ S.integer F) : g.eval a = G.eval ⟨a, ha⟩ :=
    hG ▸ G.eval_map_apply (f := algebraMap (S.integer F) F) ⟨a, ha⟩
  have hge1 : v.valuation F (g.eval e) = 1 := by
    refine eq_one_of_one_le_mul_left (hGg e he ▸ S.integer_valuation_le_one F _ hv)
      (hS₀ S hS (a := (g.eval e)⁻¹) (by simp) v hv) ?_
    rw [← map_mul, mul_inv_cancel₀ (dvd_iff_isRoot.not.mp hge), map_one]
  have hgx : v.valuation F (g.eval x) = 1 := by
    rcases G.sub_dvd_eval_sub ⟨x, hx⟩ ⟨e, he⟩ with ⟨t, ht⟩
    have hsub : g.eval x - g.eval e = u * t := by
      rw [hu, hGg x hx, hGg e he]
      exact congrArg Subtype.val ht
    have hlt' : v.valuation F (g.eval x - g.eval e) < v.valuation F (g.eval e) := by
      rw [hsub, hge1, map_mul]
      exact mul_lt_one_of_lt_of_le hlt (S.integer_valuation_le_one F t hv)
    exact ((v.valuation F).map_eq_of_sub_lt hlt').trans hge1
  have hyu : y ^ n = u ^ f.rootMultiplicity e * g.eval x := by
    rw [hy, hu]
    simpa using congrArg (eval x) hfg
  have hlog : (n : ℤ) * WithZero.log (v.valuation F y) =
      f.rootMultiplicity e * WithZero.log (v.valuation F u) := by
    simpa [hgx] using congrArg (WithZero.log <| v.valuation F ·) hyu
  exact (Nat.isCoprime_iff_coprime.mpr hn).dvd_of_dvd_mul_left ⟨_, hlog.symm⟩

private lemma finite_setOfPred_isSquare_eval_of_injective (hS : S.Finite) {f : K[X]} {e : Fin 3 → K}
    (he : e.Injective) (hodd : ∀ i, Odd (f.rootMultiplicity (e i))) :
    {x | x ∈ S.integer K ∧ IsSquare (f.eval x)}.Finite := by
  classical
  have hf : f ≠ 0 := by
    rintro rfl
    simpa using hodd 0
  choose S₀ hS₀ using fun i ↦
    exists_finset_forall_sub_mem_selmerGroup (R := 𝓞 K) hf (Nat.coprime_two_left.mpr (hodd i))
  let T : Set (HeightOneSpectrum (𝓞 K)) := S ∪ ⋃ i, S₀ i
  have hT : T.Finite := hS.union <| Set.finite_iUnion fun i ↦ (S₀ i).finite_toSet
  have hT2 : (K⟮T,2⟯ : Set (Units.ModPow K 2)).Finite := finite_selmerGroup_of_numberField K T 2 hT
  rcases exists_finiteDimensional_forall_exists_pow_eq K
    (hT2.toFinset.image fun c ↦ ((c.out : Kˣ) : K)) two_pos with ⟨L, _, _, _, hL⟩
  have : NumberField L := .of_module_finite K L
  have hfin : {x | x ∈ (primesAbove (𝓞 K) (𝓞 L) T).integer L ∧
      ∀ i, IsSquare (x - algebraMap K L (e i))}.Finite :=
    finite_setOfPred_forall_isSquare_sub (primesAbove_finite (𝓞 K) (𝓞 L) hT)
      ((algebraMap K L).injective.comp he)
  refine ((finite_setOfPred_isRoot hf).union <|
    hfin.preimage (algebraMap K L).injective.injOn).subset ?_
  rintro x ⟨hx, y, hy⟩
  by_cases hx0 : f.eval x = 0
  · exact .inl hx0
  have hxT : x ∈ T.integer K := Set.integer_mono K Set.subset_union_left hx
  refine .inr ⟨algebraMap_mem_integer_primesAbove L T ⟨x, hxT⟩, fun i ↦ ?_⟩
  have hxi : x - e i ≠ 0 := fun h ↦ hx0 <| by
    rw [sub_eq_zero.mp h]
    exact (rootMultiplicity_pos hf).mp (hodd i).pos
  have hu : (Units.mk0 _ hxi : Units.ModPow K 2) ∈ K⟮T,2⟯ :=
    hS₀ i T (fun v hv ↦ .inr <| Set.mem_iUnion_of_mem i hv) x hxT y (by rw [hy, sq]) _ rfl
  rcases QuotientGroup.mk_out_eq_mul (powMonoidHom 2 : Kˣ →* Kˣ).range (.mk0 _ hxi) with
    ⟨⟨_, w, rfl⟩, hw⟩
  rcases hL _ <| Finset.mem_image_of_mem _ <| hT2.mem_toFinset.mpr hu with ⟨d, hd⟩
  simp only [hw, Units.val_mul, Units.val_mk0, powMonoidHom_apply, Units.val_pow_eq_pow_val,
    map_mul, map_sub, map_pow] at hd
  refine ⟨d * (algebraMap K L w)⁻¹, ?_⟩
  field_simp
  linear_combination -hd

/-- **Siegel's theorem**: let `K` be a number field, `S` a finite set of primes of `𝓞 K`, and
`f ∈ K[X]` a polynomial with three distinct roots of odd multiplicity in some extension of `K`. Then
`f(x)` is a square in `K` for only finitely many `S`-integers `x`. -/
lemma finite_setOfPred_isSquare_eval (hS : S.Finite) {f : K[X]} {E : Type*} [Field E] [Algebra K E]
    {e : Fin 3 → E} (he : e.Injective)
    (hodd : ∀ i, Odd ((f.map (algebraMap K E)).rootMultiplicity (e i))) :
    {x | x ∈ S.integer K ∧ IsSquare (f.eval x)}.Finite := by
  let F : IntermediateField K E := IntermediateField.adjoin K (Set.range e)
  have hroot (i : Fin 3) : f.map (algebraMap K E) ≠ 0 ∧ (f.map (algebraMap K E)).IsRoot (e i) :=
    rootMultiplicity_pos'.mp (hodd i).pos
  have : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin <| by
    rintro _ ⟨i, rfl⟩
    refine IsAlgebraic.isIntegral ⟨f, ?_, ?_⟩
    · exact fun h ↦ (hroot i).1 (by simp [h])
    · simpa using (hroot i).2
  have : NumberField F := .of_module_finite K F
  let e' (i : Fin 3) : F := ⟨e i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have hmap : (f.map (algebraMap K F)).map (algebraMap F E) = f.map (algebraMap K E) := by
    rw [map_map, ← IsScalarTower.algebraMap_eq]
  have hfin : {x | x ∈ (primesAbove (𝓞 K) (𝓞 F) S).integer F ∧
      IsSquare ((f.map (algebraMap K F)).eval x)}.Finite :=
    finite_setOfPred_isSquare_eval_of_injective (primesAbove_finite (𝓞 K) (𝓞 F) hS)
      (e := e') (fun i j hij ↦ he congr(($hij : E))) fun i ↦ by
        rw [eq_rootMultiplicity_map (algebraMap F E).injective, hmap]
        exact hodd i
  refine (hfin.preimage (algebraMap K F).injective.injOn).subset fun x ⟨hx, hsq⟩ ↦
    ⟨algebraMap_mem_integer_primesAbove F S ⟨x, hx⟩, ?_⟩
  rw [eval_map_apply]
  exact hsq.map (algebraMap K F)

/-- **Siegel's theorem** (Silverman, IX.4.3; LMFDB `ec.q.integral_points`): let `K` be a number
field, `S` a finite set of primes of `𝓞 K`, and `f ∈ K[X]` a separable polynomial of degree at least
`3`. Then the equation `y² = f(x)` has only finitely many solutions `(x, y)` with `x` an `S`-integer
and `y ∈ K`. -/
lemma Separable.finite_setOfPred_sq_eq_eval {f : K[X]} (hf : f.Separable) (hdeg : 3 ≤ f.natDegree)
    (hS : S.Finite) : {p : K × K | p.1 ∈ S.integer K ∧ p.2 ^ 2 = f.eval p.1}.Finite := by
  have hcard : Fintype.card (Fin 3) ≤ Fintype.card (f.rootSet (AlgebraicClosure K)) := by
    rwa [Fintype.card_fin, card_rootSet_eq_natDegree hf (IsAlgClosed.splits _)]
  rcases Embedding.nonempty_of_card_le hcard with ⟨e⟩
  have hodd (i : Fin 3) : Odd ((f.map (algebraMap K _)).rootMultiplicity (e i).1) := by
    have hroot : (f.map (algebraMap K (AlgebraicClosure K))).IsRoot (e i) := by
      simpa using aeval_eq_zero_of_mem_rootSet (e i).2
    rw [(rootMultiplicity_le_one_of_separable hf.map _).antisymm <|
      (rootMultiplicity_pos hf.map.ne_zero).mpr hroot]
    exact odd_one
  refine .of_finite_fibers Prod.fst ((finite_setOfPred_isSquare_eval hS
    (Subtype.val_injective.comp e.injective) hodd).subset ?_) fun x _ ↦ ?_
  · rintro _ ⟨p, ⟨hp, hsq⟩, rfl⟩
    exact ⟨hp, p.2, by rw [← hsq, sq]⟩
  · refine ((Set.finite_singleton x).prod <| finite_setOfPred_isRoot <|
      X_pow_sub_C_ne_zero two_pos <| f.eval x).subset ?_
    rintro ⟨_, y⟩ ⟨⟨-, hy⟩, rfl⟩
    exact ⟨rfl, by simp [hy]⟩

end Polynomial
