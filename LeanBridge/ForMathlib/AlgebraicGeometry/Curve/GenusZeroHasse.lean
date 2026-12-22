import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.GenusZeroConic
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.LocallySolvable
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.ResidueField
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.SerreDuality
import TauCeti.GroupTheory.Subgroup.ConjugatesOfSet
import TauCeti.NumberTheory.Chebotarev.Density.ResidueDegree
import TauCeti.NumberTheory.QuadraticForm.Global.Isotropy

/-!
# The Hasse principle for curves of genus zero

Let `X` be a curve of genus `0` over a number field `k`, in Tau Ceti's setting: integral, proper and
of dimension one over `k`, with discrete valuation rings as local rings at its closed points. If `X`
has a point over the completion of `k` at every finite place and at every real place, then `X` is
isomorphic over `k` to the projective line, and in particular has a `k`-point. So a smooth proper
curve of genus `0` is locally solvable (LMFDB `g2c.locally_solvable`) exactly when it has a rational
point. Over `ℚ`, whose completions are `ℝ` and the fields `ℚ_p`, a scheme is locally solvable
exactly when it has no local obstruction (LMFDB `modcurve.local_obstruction`,
`shimcurve.local_obstruction`), so a smooth proper curve of genus `0` over `ℚ` has a rational point
exactly when it has no local obstruction.

The genus of `X` is `dim_k H¹(X, 𝒪_X)`. For a smooth proper geometrically connected curve this is
`dim_k H⁰(X, Ω_X)` (LMFDB `ag.curve.genus`), by Tau Ceti's
`TauCeti.AlgebraicGeometry.finrank_cohomology_zero_relativeDifferentials_of_smooth`. The curves are
not assumed to be geometrically connected, as some modular curves are not: for a smooth proper
curve, `H¹(X, 𝒪_X) = 0` says that every geometric component has genus `0` (LMFDB `modcurve.genus`,
`shimcurve.genus`).

A point of `X` over a completion `k_v` gives a `k`-algebra homomorphism to `k_v` from the local ring
of `X` at its image (`AlgebraicGeometry.Scheme.exists_algHom_stalk_of_hasPointIn`), a valuation ring
of the function field `k(X)`. This is used twice.

* The field `k` is algebraically closed in `k(X)`
  (`AlgebraicGeometry.Scheme.isIntegrallyClosedIn_functionField_of_hasPointIn`). Indeed the
  valuation ring contains the field of constants `K` of `X`, the algebraic closure of `k` in `k(X)`,
  so the finite extension `K` of `k` embeds into `k_v` for every finite place `v`
  (`AlgebraicGeometry.Scheme.nonempty_algHom_algebraicClosure_of_hasPointIn`), and `v` has a prime
  of residue degree one over it in `K` (`NumberField.exists_inertiaDeg_eq_one_of_algHom`). Then
  `K = k` by Chebotarev's density theorem and a theorem of Jordan
  (`NumberField.finrank_eq_one_of_eventually_nonempty_algHom`).
* The function field `k(X)` is that of a plane conic
  (`LeanBridge.exists_degree_eq_one_of_forall_not_anisotropic`): three functions in the Riemann–Roch
  space of an effective divisor of degree `2` satisfy a ternary quadratic relation `Q = 0` over `k`,
  and a nontrivial zero of `Q` over `k` gives a divisor of degree one on `k(X)`. The valuation ring
  turns the relation into a nontrivial zero of `Q` over `k_v`
  (`AlgebraicGeometry.Scheme.not_anisotropic_toQuadraticForm'_map_of_hasPointIn`), so `Q` is
  isotropic at every finite and every real place
  (`AlgebraicGeometry.Scheme.isLocallyIsotropic_of_hasPointIn`), and hence over `k` by the
  Hasse–Minkowski theorem (Tau Ceti's `QuadraticForm.not_anisotropic_of_isLocallyIsotropic`).

A function field of genus `0` with a divisor of degree one is rational, so `X` is the projective
line.

## Main results

* `NumberField.finrank_eq_one_of_eventually_nonempty_algHom`: a finite extension of a number field
  `k` that embeds over `k` into almost all completions of `k` is `k` itself.
* `AlgebraicGeometry.Scheme.exists_iso_projectiveLine_of_genus_eq_zero_of_hasPointIn`: a curve of
  genus `0` over a number field with points at all finite and real places is the projective line.
* `AlgebraicGeometry.Scheme.nonempty_pointOver_of_genus_eq_zero_of_hasPointIn`: the Hasse principle
  for curves of genus `0` over a number field.
* `AlgebraicGeometry.Scheme.nonempty_pointOver_iff_isLocallySolvable_of_genus_eq_zero`: a smooth
  proper curve of genus `0` over a number field has a rational point if and only if it is locally
  solvable.
* `AlgebraicGeometry.Scheme.not_hasLocalObstruction_iff_isLocallySolvable`: a scheme over `ℚ` has no
  local obstruction if and only if it is locally solvable.
* `AlgebraicGeometry.Scheme.not_hasLocalObstruction_iff_nonempty_pointOver_of_genus_eq_zero`: a
  smooth proper curve of genus `0` over `ℚ` has no local obstruction if and only if it has a
  rational point.

## References

* J.-P. Serre, *A Course in Arithmetic*, GTM 7, Springer, 1973, Chapter IV, §3.2, Theorem 8.
* J.-P. Serre, *On a theorem of Jordan*, Bull. Amer. Math. Soc. 40 (2003), 429–440.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 1.6.3.
-/

universe u

open CategoryTheory Rat IsDedekindDomain Matrix NumberField InfinitePlace TauCeti AlgebraicGeometry
  Scheme Filter IntermediateField HeightOneSpectrum Chebotarev IsLocalRing

variable {k : Type u} [Field k] {K : Type*} [Field K] [Algebra k K] {L : Type u} [Field L]
  [Algebra k L] {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk x.1)]
  [Y.Over (Spec (.of k))] {Z : Scheme.{0}} [Z.Over (Spec (.of ℚ))] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {M : Matrix ι ι k}

namespace NumberField

variable [NumberField k] in
/-- An embedding over `k` of an extension `K` of `k` into the completion `k_v` of `k` at a finite
place `v` gives a prime of `K` over `v` of residue degree one: the kernel of the map from `𝓞 K` to
the residue field of `k_v`, onto which already `𝓞 k` maps. -/
lemma exists_inertiaDeg_eq_one_of_algHom {v : HeightOneSpectrum (𝓞 k)}
    (φ : K →ₐ[k] v.adicCompletion k) :
    ∃ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 k) = v ∧ w.asIdeal.inertiaDeg (𝓞 k) = 1 := by
  let ψ : 𝓞 K →+* v.adicCompletionIntegers k :=
    (φ.toRingHom.comp (algebraMap (𝓞 K) K)).codRestrict _ fun x ↦
      ValuationSubring.mem_of_isIntegral_int _ (map_isIntegral_int φ x.isIntegral_coe)
  let : Algebra (𝓞 K) (ResidueField (v.adicCompletionIntegers k)) :=
    ((IsLocalRing.residue _).comp ψ).toAlgebra
  have : IsScalarTower (𝓞 k) (𝓞 K) (ResidueField (v.adicCompletionIntegers k)) :=
    .of_algebraMap_eq fun x ↦ congrArg (IsLocalRing.residue _) (Subtype.ext (φ.commutes x).symm)
  let P : Ideal (𝓞 K) := (⊥ : Ideal (ResidueField (v.adicCompletionIntegers k))).under (𝓞 K)
  have hP : P.LiesOver v.asIdeal := ⟨by
    rw [Ideal.under_under, ← v.under_maximalIdeal_adicCompletionIntegers (K := k), ← ker_residue]
    rfl⟩
  exact ⟨⟨P, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩,
    under_eq_iff_liesOver.mpr hP, Nat.dvd_one.mp <| Ideal.inertiaDeg_eq_one_of_surjective
      v.residue_algebraMap_adicCompletionIntegers_surjective
        (⊥ : Ideal (ResidueField (v.adicCompletionIntegers k))) ▸ P.inertiaDeg_below_dvd _⟩

variable [NumberField k] in
/-- **A finite extension of a number field that embeds into almost all completions is trivial.** If
a finite extension `K` of a number field `k` embeds over `k` into the completion of `k` at all but
finitely many finite places, then `K = k`. Let `N` be a Galois closure of `K / k`. By Chebotarev's
density theorem every conjugacy class of `Gal(N/k)` is the Frobenius class of infinitely many primes
of `k`, so of one for which `K` has a prime of residue degree one over it, and then the class meets
the subgroup that fixes `K`. By a theorem of Jordan this subgroup is all of `Gal(N/k)`. For `k = ℚ`
this is Tau Ceti's `TauCeti.finrank_eq_one_of_embeddings_padic`. -/
lemma finrank_eq_one_of_eventually_nonempty_algHom [FiniteDimensional k K]
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, Nonempty (K →ₐ[k] v.adicCompletion k)) :
    Module.finrank k K = 1 := by
  let N : IntermediateField k (AlgebraicClosure k) := normalClosure k K (AlgebraicClosure k)
  have : NumberField N := .of_module_finite k N
  let f : K →ₐ[k] N := (normalClosure.algHomEquiv k K (AlgebraicClosure k)).symm IsAlgClosed.lift
  rw [f.equivFieldRange.toLinearEquiv.finrank_eq, IntermediateField.finrank_eq_one_iff,
    ← fixingSubgroup_eq_top_iff, ← Subgroup.conjugatesOfSet_eq_univ_iff]
  refine Set.eq_univ_of_forall fun σ ↦ ?_
  rcases ((infinite_frobeniusPrimeSet k N (ConjClasses.mk σ)).frequently_cofinite.and_eventually
    h).exists with ⟨v, hv, ⟨φ⟩⟩
  rcases (exists_inertiaDeg_eq_one_iff_exists_mem_fixingSubgroup_of_mem_frobeniusPrimeSet hv).mp
    (exists_inertiaDeg_eq_one_of_algHom (φ.comp f.equivFieldRange.symm.toAlgHom)) with ⟨τ, hτ, hfτ⟩
  exact Group.mem_conjugatesOfSet_iff.mpr
    ⟨τ, hfτ, ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hτ)⟩

end NumberField

namespace AlgebraicGeometry.Scheme

/-- A point of a scheme `Y` over `k` with values in a field `L` gives a `k`-algebra homomorphism to
`L` from the local ring of `Y` at the image of the point. -/
lemma exists_algHom_stalk_of_hasPointIn (hY : Y.HasPointIn k L) :
    ∃ y : Y, Nonempty (Y.presheaf.stalk y →ₐ[k] L) := by
  rcases hY with ⟨f, hf⟩
  let y : Y := f (closedPoint L)
  exact ⟨y, ⟨((Y.residueFieldPointEquiv y).symm ⟨⟨f, hf⟩, rfl⟩).comp
    (IsScalarTower.toAlgHom k _ _)⟩⟩

/-- The field of constants of a curve `X` over `k`, the algebraic closure of `k` in `k(X)`, embeds
over `k` into every field `L` over which `X` has a point: it lies in the local ring of `X` at the
image of the point, which is a valuation ring and has a `k`-algebra homomorphism to `L`. -/
lemma nonempty_algHom_algebraicClosure_of_hasPointIn (hX : X.HasPointIn k L) :
    Nonempty (algebraicClosure k X.functionField →ₐ[k] L) := by
  rcases exists_algHom_stalk_of_hasPointIn hX with ⟨x, ⟨φ⟩⟩
  have : ValuationRing (X.presheaf.stalk x) := IsCurveOver.valuationRing_stalk k X x
  let i : X.presheaf.stalk x →ₐ[k] X.functionField := IsScalarTower.toAlgHom k _ _
  have hi : (algebraicClosure k X.functionField).toSubalgebra ≤ i.range := fun _ ha ↦
    IsIntegrallyClosed.isIntegral_iff.mp (mem_algebraicClosure_iff'.mp ha).tower_top
  exact ⟨φ.comp <| (AlgEquiv.ofInjective i (IsFractionRing.injective _ _)).symm.toAlgHom.comp <|
    Subalgebra.inclusion hi⟩

variable [NumberField k] in
/-- **A curve with points over almost all completions has no new constants.** If a curve `X` over a
number field `k` has a point over the completion of `k` at all but finitely many finite places, then
`k` is algebraically closed in the function field of `X`. -/
lemma isIntegrallyClosedIn_functionField_of_hasPointIn
    (hX : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, X.HasPointIn k (v.adicCompletion k)) :
    IsIntegrallyClosedIn k X.functionField :=
  isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mpr <|
    finrank_eq_one_of_eventually_nonempty_algHom <| hX.mono fun _ ↦
      nonempty_algHom_algebraicClosure_of_hasPointIn

/-- A quadratic form over `k` that is isotropic over the function field of a curve `X` over `k` is
isotropic over every field `L` over which `X` has a point: the local ring of `X` at the image of the
point is a valuation ring of `k(X)` with a `k`-algebra homomorphism to `L`. -/
lemma not_anisotropic_toQuadraticForm'_map_of_hasPointIn
    (hM : ¬(M.map (algebraMap k X.functionField)).toQuadraticForm'.Anisotropic)
    (hX : X.HasPointIn k L) : ¬(M.map (algebraMap k L)).toQuadraticForm'.Anisotropic := by
  rcases exists_algHom_stalk_of_hasPointIn hX with ⟨x, ⟨φ⟩⟩
  have : ValuationRing (X.presheaf.stalk x) := IsCurveOver.valuationRing_stalk k X x
  exact not_anisotropic_toQuadraticForm'_map_of_valuationRing φ hM

variable [NumberField k] in
/-- A quadratic form over a number field `k` that is isotropic over the function field of a curve
`X` over `k` is locally isotropic if `X` has a point over the completion of `k` at every finite and
every real place. -/
lemma isLocallyIsotropic_of_hasPointIn
    (hM : ¬(M.map (algebraMap k X.functionField)).toQuadraticForm'.Anisotropic)
    (hfin : ∀ v : HeightOneSpectrum (𝓞 k), X.HasPointIn k (v.adicCompletion k))
    (hreal : ∀ w : InfinitePlace k, w.IsReal → X.HasPointIn k w.Completion) :
    M.toQuadraticForm'.IsLocallyIsotropic := by
  refine M.toQuadraticForm'.isLocallyIsotropic_iff.mpr ⟨fun v ↦
    not_anisotropic_baseChange_toQuadraticForm' <|
      not_anisotropic_toQuadraticForm'_map_of_hasPointIn hM (hfin v), fun w ↦ ?_⟩
  let : Algebra k ℝ := (embedding_of_isReal w.2).toAlgebra
  let σ : w.1.Completion →ₐ[k] ℝ :=
    { toRingHom := Completion.extensionEmbeddingOfIsReal w.2
      commutes' := Completion.extensionEmbeddingOfIsReal_algebraMap w.2 }
  exact not_anisotropic_baseChange_toQuadraticForm' <|
    not_anisotropic_toQuadraticForm'_map_of_valuationRing σ <|
      not_anisotropic_toQuadraticForm'_map_of_hasPointIn hM (hreal w.1 w.2)

variable [NumberField k] in
/-- **A curve of genus zero with points everywhere locally is the projective line.** A curve `X` of
genus `0` over a number field `k` that has a point over the completion of `k` at every finite place
and at every real place is isomorphic over `k` to the projective line `ℙ¹_k`. -/
lemma exists_iso_projectiveLine_of_genus_eq_zero_of_hasPointIn (hg : X.genus k = 0)
    (hfin : ∀ v : HeightOneSpectrum (𝓞 k), X.HasPointIn k (v.adicCompletion k))
    (hreal : ∀ w : InfinitePlace k, w.IsReal → X.HasPointIn k w.Completion) :
    ∃ e : X ≅ projectiveLine k, e.hom.IsOver (Spec (.of k)) := by
  have hF : IsFunctionField k X.functionField := IsCurveOver.isFunctionField
  have hk : IsIntegrallyClosedIn k X.functionField :=
    isIntegrallyClosedIn_functionField_of_hasPointIn (.of_forall hfin)
  have : IsNoetherian X := IsCurveOver.isNoetherian k X
  have : X.IsSeparated := .of_isSeparated (X ↘ Spec (.of k))
  have hgF : TauCeti.genus k X.functionField = 0 := (SchemeWeilDivisor.genus_eq_genus_functionField
    (IsCurveOver.valuativeCriterion_existence k X) (IsCurveOver.coheight_le_one (k := k)) hF
      hk).symm.trans hg
  rcases nonempty_algEquiv_ratFunc_of_genus_eq_zero_of_divisor_degree_eq_one hF hgF <|
    LeanBridge.exists_degree_eq_one_of_forall_not_anisotropic hF hk hgF fun _ hQ ↦
      QuadraticForm.not_anisotropic_of_isLocallyIsotropic
        (isLocallyIsotropic_of_hasPointIn hQ hfin hreal) with ⟨e⟩
  exact ⟨X.isoProjectiveLine e.symm, inferInstance⟩

variable [NumberField k] in
/-- **The Hasse principle for curves of genus zero.** A curve `X` of genus `0` over a number field
`k` that has a point over the completion of `k` at every finite place and at every real place has a
`k`-point. -/
lemma nonempty_pointOver_of_genus_eq_zero_of_hasPointIn (hg : X.genus k = 0)
    (hfin : ∀ v : HeightOneSpectrum (𝓞 k), X.HasPointIn k (v.adicCompletion k))
    (hreal : ∀ w : InfinitePlace k, w.IsReal → X.HasPointIn k w.Completion) :
    Nonempty (X.PointOver k k) := by
  rcases exists_iso_projectiveLine_of_genus_eq_zero_of_hasPointIn hg hfin hreal with ⟨e, _⟩
  exact ⟨projectiveLine.infinitySection k ≫ e.inv, by simp⟩

variable [NumberField k] in
/-- **A curve of genus zero is locally solvable exactly when it has a rational point** (LMFDB
`g2c.locally_solvable`): a smooth proper curve `Y` over a number field `k` with `H¹(Y, 𝒪_Y) = 0`,
that is of genus `0` (LMFDB `ag.curve.genus`), has a `k`-point if and only if it has a point over
every completion of `k`. -/
lemma nonempty_pointOver_iff_isLocallySolvable_of_genus_eq_zero [IsIntegral Y]
    [IsProper (Y ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))]
    (hg : Module.finrank k (Modules.Cohomology (InvertibleSheaf.trivial Y).obj 1) = 0) :
    Nonempty (Y.PointOver k k) ↔ IsLocallySolvable k Y := by
  have : Y.IsCurveOver k := .of_smooth k Y
  have : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have (y : CodimensionOnePoint Y) : IsDiscreteValuationRing (Y.presheaf.stalk y.1) :=
    isDiscreteValuationRing_stalk_of_smooth k y
  exact ⟨isLocallySolvable_of_nonempty, fun h ↦ nonempty_pointOver_of_genus_eq_zero_of_hasPointIn hg
    h.1 fun w _ ↦ h.2 w⟩

/-- **Over `ℚ`, a scheme is locally solvable exactly when it has no local obstruction** (LMFDB
`g2c.locally_solvable`, `modcurve.local_obstruction`): it has a point over every completion of `ℚ`
if and only if it has a real point and a `ℚ_p`-point for every prime `p`. -/
lemma not_hasLocalObstruction_iff_isLocallySolvable :
    ¬Z.HasLocalObstruction ↔ IsLocallySolvable ℚ Z := by
  have hZ {E E' : Type} [Field E] {_ : Algebra ℚ E} [Field E'] {_ : Algebra ℚ E'} (e : E ≃+* E') :
      Z.HasPointIn ℚ E ↔ Z.HasPointIn ℚ E' :=
    ⟨fun ⟨f, hf⟩ ↦ ⟨_, (PointOver.map e.toRingHom.toRatAlgHom ⟨f, hf⟩).2⟩,
      fun ⟨f, hf⟩ ↦ ⟨_, (PointOver.map e.symm.toRingHom.toRatAlgHom ⟨f, hf⟩).2⟩⟩
  simp only [HasLocalObstruction, not_or, not_not, not_exists]
  exact and_comm.trans <| and_congr
    (primesEquiv.forall_congr fun v ↦ hZ (.ofClass (adicCompletion.padicEquiv v))).symm
    (Unique.forall_iff.trans (hZ (Completion.ringEquivRealOfIsReal isReal_infinitePlace))).symm

/-- **The Hasse principle for curves of genus zero over `ℚ`** (LMFDB `modcurve.local_obstruction`,
`shimcurve.local_obstruction`): a smooth proper curve `Z` over `ℚ` with `H¹(Z, 𝒪_Z) = 0`, that is of
genus `0`, has no local obstruction if and only if it has a rational point. -/
lemma not_hasLocalObstruction_iff_nonempty_pointOver_of_genus_eq_zero [IsIntegral Z]
    [IsProper (Z ↘ Spec (.of ℚ))] [SmoothOfRelativeDimension 1 (Z ↘ Spec (.of ℚ))]
    (hg : Module.finrank ℚ (Modules.Cohomology (InvertibleSheaf.trivial Z).obj 1) = 0) :
    ¬Z.HasLocalObstruction ↔ Nonempty (Z.PointOver ℚ ℚ) :=
  not_hasLocalObstruction_iff_isLocallySolvable.trans
    (nonempty_pointOver_iff_isLocallySolvable_of_genus_eq_zero hg).symm

end AlgebraicGeometry.Scheme
