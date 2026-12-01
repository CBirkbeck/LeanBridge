import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.UniformRing
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.NumberTheory.LocalField.NormedField

/-!
# Local fields: fields with a locally compact absolute value

A local field (LMFDB `lf.local_field`) is a field `K` with a nontrivial absolute value `v` (LMFDB
`nf.absolute_value`, Mathlib's `AbsoluteValue K ℝ`) for which `K` is locally compact in the
topology of the distance `d(x, y) = v (x - y)`, that is, Mathlib's `WithAbs v` is locally compact.
It is archimedean or nonarchimedean as `v` is (Mathlib's `IsNonarchimedean`). A local field is
complete, being a locally compact normed field.

A nonarchimedean local field is a nonarchimedean local field in Mathlib's sense
(`IsNonarchimedeanLocalField`) for the valuative relation `v x ≤ v y`. Its ring of integers
`𝒪[WithAbs v]` consists of the `x` with `v x ≤ 1` (LMFDB `lf.ring_of_integers`), its maximal ideal
of those with `v x < 1` (LMFDB `lf.maximal_ideal`), and its residue field `𝓀[WithAbs v]` (LMFDB
`lf.residue_field`) has characteristic `p` for the primes `p` with `v p < 1`: the residue
characteristic itself, and every prime `q` of norm less than `1` in a normed field mapping
continuously to `K`, such as `ℚ_q`. Conversely, a nonarchimedean local field in Mathlib's sense is
a local field for its normalized absolute value, which induces its topology and its valuative
relation, and Riesz's theorem holds over it.

The classification of local fields goes through Riesz's theorem (Mathlib's
`FiniteDimensional.of_locallyCompactSpace`). When the restriction of `v` to `ℚ` is equivalent to
an absolute value `u`, the map `ℚ → K` extends to a continuous ring homomorphism from the
completion `E` of `ℚ` at `u` (`ℝ` or `ℚ_p`), and `K` is a finite-dimensional vector space over `E`
whose topology is the module topology: `K` is a finite extension of `E` as a topological field.
The archimedean case (`ℝ` or `ℂ`), the case of characteristic zero (finite extensions of `ℚ_p`)
and the case of characteristic `p` (finite extensions of `𝔽_p((t))`) are in
`LeanBridge.ForMathlib.NumberTheory.LocalField.LocallyCompactArchimedean`,
`LeanBridge.ForMathlib.NumberTheory.LocalField.LocallyCompactPadic` and
`LeanBridge.ForMathlib.NumberTheory.LocalField.LocallyCompactLaurent`.

## Main definitions

* `AbsoluteValue.IsLocalField` (LMFDB `lf.local_field`): `v` is nontrivial and `WithAbs v` is
  locally compact.
* `AbsoluteValue.valuativeRel`: the valuative relation `v x ≤ v y` of a nonarchimedean `v`.
* `AbsoluteValue.IsLocalField.ratExtension`: the continuous ring homomorphism `E → K` extending
  `ℚ → K`.
* `IsNonarchimedeanLocalField.absoluteValue`: the normalized absolute value of a nonarchimedean
  local field in Mathlib's sense, and `IsNonarchimedeanLocalField.withAbsHomeomorph`: its topology
  is the topology of the field.

## Main results

* `AbsoluteValue.IsLocalField.completeSpace`: a local field is complete.
* `AbsoluteValue.IsLocalField.isNonarchimedeanLocalField`: a nonarchimedean local field is one in
  Mathlib's sense.
* `AbsoluteValue.mem_integer_iff`, `AbsoluteValue.mem_maximalIdeal_iff`: the ring of integers and
  the maximal ideal of a nonarchimedean absolute value.
* `AbsoluteValue.ringChar_residueField_eq`,
  `AbsoluteValue.ringChar_residueField_eq_of_continuous`,
  `AbsoluteValue.IsLocalField.prime_ringChar_residueField`,
  `AbsoluteValue.apply_ringChar_residueField_lt_one`: the residue characteristic.
* `AbsoluteValue.isLocalField_toAbsoluteValue`: a locally compact nontrivially normed field, such
  as `ℝ`, `ℂ` or `ℚ_p`, is a local field.
* `AbsoluteValue.IsLocalField.finiteDimensional_ratExtension`: `K` is finite-dimensional over `E`.
* `IsNonarchimedeanLocalField.isLocalField_absoluteValue`,
  `IsNonarchimedeanLocalField.absoluteValue_le_absoluteValue_iff`: a nonarchimedean local field in
  Mathlib's sense is a local field, for an absolute value that recovers its valuative relation.
* `IsNonarchimedeanLocalField.finiteDimensional_of_locallyCompactSpace`,
  `IsNonarchimedeanLocalField.isModuleTopology_of_finiteDimensional`: Riesz's theorem over a
  nonarchimedean local field, and the uniqueness of the topology of a finite-dimensional space.

## References

* J. W. S. Cassels, *Local Fields*, Cambridge University Press, 1986.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §§4–5.
-/

open Filter Valuation

open scoped NNReal Topology ValuativeRel

namespace AbsoluteValue

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} (hna : IsNonarchimedean v) (F : Type*)
  [NontriviallyNormedField F]

variable (v) in
/-- A **local field** (LMFDB `lf.local_field`): a field `K` with a nontrivial absolute value `v`
such that `K` is locally compact in the topology of the distance `d(x, y) = v (x - y)`, the
topology of `WithAbs v`. It is archimedean or nonarchimedean as `v` is. -/
structure IsLocalField : Prop where
  isNontrivial : v.IsNontrivial
  locallyCompactSpace : LocallyCompactSpace (WithAbs v)

/-- The field `WithAbs v` as a nontrivially normed field, for a nontrivial absolute value `v`. -/
@[instance_reducible]
noncomputable def nontriviallyNormedField (hn : v.IsNontrivial) :
    NontriviallyNormedField (WithAbs v) where
  __ := WithAbs.normedField v
  non_trivial := by
    rcases hn.exists_abv_gt_one with ⟨x, hx⟩
    exact ⟨WithAbs.toAbs v x, hx⟩

lemma IsLocalField.properSpace (hv : v.IsLocalField) : ProperSpace (WithAbs v) := by
  let _ : NontriviallyNormedField (WithAbs v) := nontriviallyNormedField hv.isNontrivial
  have : LocallyCompactSpace (WithAbs v) := hv.locallyCompactSpace
  exact .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace (WithAbs v)

/-- **A local field is complete.** -/
lemma IsLocalField.completeSpace (hv : v.IsLocalField) : CompleteSpace (WithAbs v) := by
  have : ProperSpace (WithAbs v) := hv.properSpace
  infer_instance

/-- The valuation `x ↦ v x` of `WithAbs v`, with values in `ℝ≥0`, of a nonarchimedean absolute
value `v`. -/
noncomputable def valuation : Valuation (WithAbs v) ℝ≥0 :=
  haveI : IsUltrametricDist (WithAbs v) := hna.isUltrametricDist_withAbs
  NormedField.valuation

lemma coe_valuation_apply (x : WithAbs v) : (valuation hna x : ℝ) = v x.ofAbs :=
  rfl

/-- The valuative relation `v x ≤ v y` on `WithAbs v`, for a nonarchimedean absolute value `v`.
For it, `WithAbs v` of a nonarchimedean local field is a nonarchimedean local field in Mathlib's
sense, with residue field `𝓀[WithAbs v]` (LMFDB `lf.residue_field`). -/
@[instance_reducible]
noncomputable def valuativeRel : ValuativeRel (WithAbs v) :=
  .ofValuation (valuation hna)

lemma vle_iff {x y : WithAbs v} :
    letI : ValuativeRel (WithAbs v) := valuativeRel hna
    x ≤ᵥ y ↔ v x.ofAbs ≤ v y.ofAbs :=
  NNReal.coe_le_coe

lemma compatible_valuation :
    letI : ValuativeRel (WithAbs v) := valuativeRel hna
    (valuation hna).Compatible :=
  .ofValuation _

lemma isValuativeTopology :
    letI : ValuativeRel (WithAbs v) := valuativeRel hna
    IsValuativeTopology (WithAbs v) := by
  let _ : ValuativeRel (WithAbs v) := valuativeRel hna
  have : IsUltrametricDist (WithAbs v) := hna.isUltrametricDist_withAbs
  have : (valuation hna).Compatible := compatible_valuation hna
  exact .of_mem_nhds_zero_iff_vle (valuation hna) fun {s} ↦
    NormedField.toValued.is_topological_valuation s

lemma isNontrivial_valuativeRel (hn : v.IsNontrivial) :
    letI : ValuativeRel (WithAbs v) := valuativeRel hna
    ValuativeRel.IsNontrivial (WithAbs v) := by
  let _ : ValuativeRel (WithAbs v) := valuativeRel hna
  have : (valuation hna).Compatible := compatible_valuation hna
  rcases hn.exists_abv_lt_one with ⟨x, hx0, hx1⟩
  refine (ValuativeRel.isNontrivial_iff_isNontrivial (valuation hna)).2
    ⟨⟨WithAbs.toAbs v x, ?_, ?_⟩⟩
  · simpa using hx0
  · simpa [← NNReal.coe_inj, coe_valuation_apply] using hx1.ne

/-- **A nonarchimedean local field is a nonarchimedean local field in Mathlib's sense**
(`IsNonarchimedeanLocalField`), for the valuative relation `v x ≤ v y`. -/
lemma IsLocalField.isNonarchimedeanLocalField (hv : v.IsLocalField) :
    letI : ValuativeRel (WithAbs v) := valuativeRel hna
    IsNonarchimedeanLocalField (WithAbs v) := by
  let _ : ValuativeRel (WithAbs v) := valuativeRel hna
  have : IsValuativeTopology (WithAbs v) := isValuativeTopology hna
  have : LocallyCompactSpace (WithAbs v) := hv.locallyCompactSpace
  have : ValuativeRel.IsNontrivial (WithAbs v) := isNontrivial_valuativeRel hna hv.isNontrivial
  exact {}

/-- **The ring of integers of a nonarchimedean absolute value** (LMFDB `lf.ring_of_integers`)
consists of the `x` with `v x ≤ 1`. -/
lemma mem_integer_iff (x : WithAbs v) :
    letI : ValuativeRel (WithAbs v) := valuativeRel hna
    x ∈ 𝒪[WithAbs v] ↔ v x.ofAbs ≤ 1 := by
  let _ : ValuativeRel (WithAbs v) := valuativeRel hna
  have : (valuation hna).Compatible := compatible_valuation hna
  rw [Valuation.mem_integer_iff, ← (ValuativeRel.valuation (WithAbs v)).vle_one_iff,
    (valuation hna).vle_one_iff, ← NNReal.coe_le_coe, coe_valuation_apply, NNReal.coe_one]

/-- **The maximal ideal of a nonarchimedean absolute value** (LMFDB `lf.maximal_ideal`) consists of
the integers `x` with `v x < 1`. -/
lemma mem_maximalIdeal_iff (x : letI : ValuativeRel (WithAbs v) := valuativeRel hna; 𝒪[WithAbs v]) :
    letI : ValuativeRel (WithAbs v) := valuativeRel hna
    x ∈ 𝓂[WithAbs v] ↔ v (x : WithAbs v).ofAbs < 1 := by
  let _ : ValuativeRel (WithAbs v) := valuativeRel hna
  have : (valuation hna).Compatible := compatible_valuation hna
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Integer.not_isUnit_iff_valuation_lt_one,
    ← (ValuativeRel.valuation (WithAbs v)).vlt_one_iff, (valuation hna).vlt_one_iff,
    ← NNReal.coe_lt_coe, coe_valuation_apply, NNReal.coe_one]

/-- **The residue field of a nonarchimedean absolute value has characteristic `p`** for every
prime `p` with `v p < 1`. -/
lemma ringChar_residueField_eq {p : ℕ} (hp : p.Prime) (h : v p < 1) :
    letI : ValuativeRel (WithAbs v) := valuativeRel hna
    ringChar 𝓀[WithAbs v] = p := by
  let _ : ValuativeRel (WithAbs v) := valuativeRel hna
  refine CharP.ringChar_of_prime_eq_zero hp ?_
  rw [← map_natCast (IsLocalRing.residue 𝒪[WithAbs v]), IsLocalRing.residue_eq_zero_iff,
    mem_maximalIdeal_iff hna]
  simpa [← WithAbs.equiv_apply] using h

/-- **The residue characteristic of a nonarchimedean local field is a prime.** -/
lemma IsLocalField.prime_ringChar_residueField (hv : v.IsLocalField) :
    letI : ValuativeRel (WithAbs v) := valuativeRel hna
    (ringChar 𝓀[WithAbs v]).Prime := by
  let _ : ValuativeRel (WithAbs v) := valuativeRel hna
  have : IsNonarchimedeanLocalField (WithAbs v) := hv.isNonarchimedeanLocalField hna
  exact CharP.prime_ringChar 𝓀[WithAbs v]

/-- **The residue characteristic `p` of a nonarchimedean absolute value has `v p < 1`**, so that it
is one of the primes of `AbsoluteValue.ringChar_residueField_eq`. -/
lemma apply_ringChar_residueField_lt_one :
    letI : ValuativeRel (WithAbs v) := valuativeRel hna
    v (ringChar 𝓀[WithAbs v]) < 1 := by
  let _ : ValuativeRel (WithAbs v) := valuativeRel hna
  have h : ((ringChar 𝓀[WithAbs v] : ℕ) : 𝒪[WithAbs v]) ∈ 𝓂[WithAbs v] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  simpa [← WithAbs.equiv_apply] using (mem_maximalIdeal_iff hna _).1 h

/-- **The prime of a continuous embedding is the residue characteristic**: for a continuous ring
homomorphism `E → K` from a normed field `E` in which a prime `q` has norm less than `1`, such as
`ℚ_q`, the residue field of `K` has characteristic `q`. -/
lemma ringChar_residueField_eq_of_continuous {E : Type*} [NormedField E] {φ : E →+* WithAbs v}
    (hφ : Continuous φ) {q : ℕ} (hq : q.Prime) (hq1 : ‖(q : E)‖ < 1) :
    letI : ValuativeRel (WithAbs v) := valuativeRel hna
    ringChar 𝓀[WithAbs v] = q := by
  refine ringChar_residueField_eq hna hq ?_
  have h : Tendsto (fun n : ℕ ↦ φ ((q : E) ^ n)) atTop (𝓝 0) :=
    map_zero φ ▸ (hφ.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1)
  simp_rw [map_pow] at h
  simpa [WithAbs.norm_eq_apply_ofAbs, ← WithAbs.equiv_apply] using
    tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 h

lemma isNontrivial_toAbsoluteValue : (NormedField.toAbsoluteValue F).IsNontrivial := by
  rcases NormedField.exists_one_lt_norm F with ⟨x, hx⟩
  exact ⟨x, norm_pos_iff.1 (one_pos.trans hx), hx.ne'⟩

/-- **A locally compact nontrivially normed field is a local field** for its norm, such as `ℝ`,
`ℂ` and `ℚ_p`. -/
lemma isLocalField_toAbsoluteValue [LocallyCompactSpace F] :
    (NormedField.toAbsoluteValue F).IsLocalField where
  isNontrivial := isNontrivial_toAbsoluteValue F
  locallyCompactSpace :=
    (AddMonoidHomClass.isometry_iff_norm (WithAbs.equiv (NormedField.toAbsoluteValue F))).2
      (fun _ ↦ rfl) |>.isEmbedding.isOpenEmbedding_of_surjective (WithAbs.equiv _).surjective
      |>.locallyCompactSpace

variable [CharZero K] {E : Type*} [NontriviallyNormedField E] [CharZero E] {u : AbsoluteValue ℚ ℝ}

lemma uniformContinuous_map_ratCast (h : u.IsEquiv (v.comp (Rat.castHom K).injective)) :
    UniformContinuous (WithAbs.map u v (Rat.castHom K)) := by
  have h1 : Continuous (WithAbs.congr u (v.comp (Rat.castHom K).injective) (.refl ℚ)) :=
    ((isEquiv_iff_isHomeomorph _ _).1 h).continuous
  have h2 : Isometry (WithAbs.map (v.comp (Rat.castHom K).injective) v (Rat.castHom K)) :=
    (AddMonoidHomClass.isometry_iff_norm _).2 fun _ ↦ rfl
  exact uniformContinuous_addMonoidHom_of_continuous (h2.continuous.comp h1)

lemma isUniformInducing_ratCast_comp (hu : ∀ q : ℚ, ‖(q : E)‖ = u q) :
    IsUniformInducing ((Rat.castHom E).comp (WithAbs.equiv u).toRingHom) :=
  ((AddMonoidHomClass.isometry_iff_norm _).2 fun x ↦ hu x.ofAbs).isUniformInducing

lemma denseRange_ratCast_comp (hd : DenseRange ((↑) : ℚ → E)) :
    DenseRange ((Rat.castHom E).comp (WithAbs.equiv u).toRingHom) := by
  simpa [DenseRange] using hd

variable (hv : v.IsLocalField) (hu : ∀ q : ℚ, ‖(q : E)‖ = u q) (hd : DenseRange ((↑) : ℚ → E))
  (h : u.IsEquiv (v.comp (Rat.castHom K).injective))

/-- The continuous ring homomorphism `E → K` extending `ℚ → K`, for a local field `K` and the
completion `E` of `ℚ` at an absolute value `u` equivalent to the restriction of `v` to `ℚ`, such
as `ℝ` or `ℚ_p`. -/
noncomputable def IsLocalField.ratExtension : E →+* WithAbs v :=
  haveI : CompleteSpace (WithAbs v) := hv.completeSpace
  IsDenseInducing.extendRingHom (isUniformInducing_ratCast_comp hu) (denseRange_ratCast_comp hd)
    (uniformContinuous_map_ratCast h)

lemma IsLocalField.continuous_ratExtension : Continuous (hv.ratExtension hu hd h) := by
  have : CompleteSpace (WithAbs v) := hv.completeSpace
  exact (uniformContinuous_uniformly_extend (isUniformInducing_ratCast_comp hu)
    (denseRange_ratCast_comp hd) (uniformContinuous_map_ratCast h)).continuous

variable [CompleteSpace E] in
/-- **A local field is finite-dimensional over the completion `E` of `ℚ`** at an absolute value
equivalent to the restriction of `v`, by Riesz's theorem. -/
lemma IsLocalField.finiteDimensional_ratExtension :
    letI : Algebra E (WithAbs v) := (hv.ratExtension hu hd h).toAlgebra
    FiniteDimensional E (WithAbs v) := by
  let _ : Algebra E (WithAbs v) := (hv.ratExtension hu hd h).toAlgebra
  have : ContinuousSMul E (WithAbs v) :=
    continuousSMul_of_algebraMap _ _ (hv.continuous_ratExtension hu hd h)
  have : LocallyCompactSpace (WithAbs v) := hv.locallyCompactSpace
  exact .of_locallyCompactSpace E

variable [CompleteSpace E] in
lemma IsLocalField.isModuleTopology_ratExtension :
    letI : Algebra E (WithAbs v) := (hv.ratExtension hu hd h).toAlgebra
    IsModuleTopology E (WithAbs v) := by
  let _ : Algebra E (WithAbs v) := (hv.ratExtension hu hd h).toAlgebra
  have : ContinuousSMul E (WithAbs v) :=
    continuousSMul_of_algebraMap _ _ (hv.continuous_ratExtension hu hd h)
  have : FiniteDimensional E (WithAbs v) := hv.finiteDimensional_ratExtension hu hd h
  exact isModuleTopologyOfFiniteDimensional

end AbsoluteValue

namespace IsNonarchimedeanLocalField

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (E : Type*) [AddCommGroup E] [Module F E] [TopologicalSpace E] [ContinuousSMul F E]

/-- The normalized absolute value `x ↦ q ^ (-v(x))` of a nonarchimedean local field `F` in
Mathlib's sense, `q` the cardinality of the residue field: Tau Ceti's
`TauCeti.normalizedAbsoluteValue`, as a real absolute value. -/
noncomputable def absoluteValue : AbsoluteValue F ℝ :=
  letI : NormedField F := TauCeti.normalizedNormedField F
  NormedField.toAbsoluteValue F

lemma isNonarchimedean_absoluteValue : IsNonarchimedean (absoluteValue F) := by
  let _ : NormedField F := TauCeti.normalizedNormedField F
  have : IsUltrametricDist F := TauCeti.normalizedNormedField_isUltrametricDist F
  exact IsUltrametricDist.norm_add_le_max

/-- **The normalized absolute value of a nonarchimedean local field recovers its valuative
relation.** -/
lemma absoluteValue_le_absoluteValue_iff (x y : F) :
    absoluteValue F x ≤ absoluteValue F y ↔ x ≤ᵥ y := by
  rw [(ValuativeRel.valuation F).vle_iff_le,
    ← TauCeti.normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff]
  exact NNRat.cast_le

lemma continuous_withAbsEquiv : Continuous (WithAbs.equiv (absoluteValue F)) := by
  let _ : NormedField F := TauCeti.normalizedNormedField F
  have h :
      Continuous[_, TauCeti.normalizedNormedFieldTopology F] (WithAbs.equiv (absoluteValue F)) :=
    ((AddMonoidHomClass.isometry_iff_norm (WithAbs.equiv (absoluteValue F))).2
      fun _ ↦ rfl).continuous
  rwa [TauCeti.normalizedNormedField_topology_eq] at h

lemma continuous_withAbsEquiv_symm : Continuous (WithAbs.equiv (absoluteValue F)).symm := by
  let _ : NormedField F := TauCeti.normalizedNormedField F
  have h : Continuous[TauCeti.normalizedNormedFieldTopology F, _]
      (WithAbs.equiv (absoluteValue F)).symm :=
    ((AddMonoidHomClass.isometry_iff_norm (WithAbs.equiv (absoluteValue F)).symm).2
      fun _ ↦ rfl).continuous
  rwa [TauCeti.normalizedNormedField_topology_eq] at h

/-- The topology of the normalized absolute value of a nonarchimedean local field `F` is the
topology of `F`. -/
noncomputable def withAbsHomeomorph : WithAbs (absoluteValue F) ≃ₜ F where
  toEquiv := (WithAbs.equiv (absoluteValue F)).toEquiv
  continuous_toFun := continuous_withAbsEquiv F
  continuous_invFun := continuous_withAbsEquiv_symm F

/-- **A nonarchimedean local field in Mathlib's sense is a local field** (LMFDB `lf.local_field`)
for its normalized absolute value, whose topology is the topology of `F`
(`IsNonarchimedeanLocalField.withAbsHomeomorph`). -/
lemma isLocalField_absoluteValue : (absoluteValue F).IsLocalField where
  isNontrivial := by
    let _ : NontriviallyNormedField F := TauCeti.normalizedNontriviallyNormedField F
    exact AbsoluteValue.isNontrivial_toAbsoluteValue F
  locallyCompactSpace := (withAbsHomeomorph F).isOpenEmbedding.locallyCompactSpace

lemma continuousSMul_withAbs : ContinuousSMul (WithAbs (absoluteValue F)) E :=
  ⟨(continuous_smul : Continuous fun x : F × E ↦ x.1 • x.2).comp
    ((continuous_withAbsEquiv F).prodMap continuous_id)⟩

variable [T2Space E] [IsTopologicalAddGroup E] in
/-- **Riesz's theorem over a nonarchimedean local field**: a locally compact Hausdorff topological
vector space over a nonarchimedean local field `F` in Mathlib's sense is finite-dimensional. -/
lemma finiteDimensional_of_locallyCompactSpace [LocallyCompactSpace E] : FiniteDimensional F E := by
  let _ : NontriviallyNormedField (WithAbs (absoluteValue F)) :=
    AbsoluteValue.nontriviallyNormedField (isLocalField_absoluteValue F).isNontrivial
  have : CompleteSpace (WithAbs (absoluteValue F)) := (isLocalField_absoluteValue F).completeSpace
  have : ContinuousSMul (WithAbs (absoluteValue F)) E := continuousSMul_withAbs F E
  have : FiniteDimensional (WithAbs (absoluteValue F)) E := .of_locallyCompactSpace _
  exact .of_restrictScalars_finite (WithAbs (absoluteValue F)) F E

variable [T2Space E] [IsTopologicalAddGroup E] in
/-- **A finite-dimensional Hausdorff topological vector space over a nonarchimedean local field
carries the module topology**: its topology is the canonical one. -/
lemma isModuleTopology_of_finiteDimensional [FiniteDimensional F E] : IsModuleTopology F E := by
  let _ : NontriviallyNormedField (WithAbs (absoluteValue F)) :=
    AbsoluteValue.nontriviallyNormedField (isLocalField_absoluteValue F).isNontrivial
  have : CompleteSpace (WithAbs (absoluteValue F)) := (isLocalField_absoluteValue F).completeSpace
  have : ContinuousSMul (WithAbs (absoluteValue F)) E := continuousSMul_withAbs F E
  have : FiniteDimensional (WithAbs (absoluteValue F)) E :=
    .of_restrictScalars_finite F (WithAbs (absoluteValue F)) E
  have : IsModuleTopology (WithAbs (absoluteValue F)) E := isModuleTopologyOfFiniteDimensional
  have : RingHomInvPair (WithAbs.equiv (absoluteValue F) : WithAbs (absoluteValue F) →+* F)
      (WithAbs.equiv (absoluteValue F)).symm :=
    .of_ringEquiv _
  have : RingHomInvPair ((WithAbs.equiv (absoluteValue F)).symm : F →+* WithAbs (absoluteValue F))
      (WithAbs.equiv (absoluteValue F)) :=
    .of_ringEquiv_symm _
  let e : E ≃SL[(WithAbs.equiv (absoluteValue F) : WithAbs (absoluteValue F) →+* F)] E :=
    { toFun := id
      invFun := id
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  exact .isoₛₗ (continuous_withAbsEquiv F) (continuous_withAbsEquiv_symm F) e

end IsNonarchimedeanLocalField
