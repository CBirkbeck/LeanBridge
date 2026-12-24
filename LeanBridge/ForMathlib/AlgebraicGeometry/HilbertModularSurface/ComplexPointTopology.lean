import LeanBridge.ForMathlib.AlgebraicGeometry.HilbertModularSurface.EulerNumber
import TauCeti.AlgebraicGeometry.Scheme.SectionValue
import TauCeti.Topology.Algebra.PointTopology.Presentation
import TauCeti.Topology.Algebra.PointTopology.Scheme.Functor

/-!
# The topology of the complex points of a scheme

Let `X` be a scheme over a field `k` with an embedding `k → ℂ`. Its complex points `X(ℂ)`
(`AlgebraicGeometry.Scheme.ComplexPoint`), the morphisms `Spec ℂ ⟶ X` over `Spec k`, carry the
coarsest topology for which the complex points of every open subscheme `U` form an open set on
which the regular functions on `U` are continuous. Tau Ceti's `ℂ`-points of `X` over `Spec k`
(`TauCeti.SchemePointTopology.Points`), the same morphisms, carry the chart topology
(`TauCeti.SchemePointTopology.topology`): the finest topology for which every affine open chart
`Spec A ⟶ X` over `Spec k` is continuous on points, where the points `A →ₐ[k] ℂ` of `Spec A` have
the topology of pointwise convergence. Each chart is then an open embedding, and the points of
`Spec A` are the zero set in `ℂ^ι` of the relations of any presentation of the `k`-algebra `A` with
generators indexed by `ι`. This is the usual analytic topology of `X(ℂ)`, glued from the
topologies of the zero sets of affine charts.

The two topologies agree, for every scheme `X` over `k`, without finiteness or separation
hypotheses: the identity on the underlying morphisms is a homeomorphism. Through it, the complex
points of an affine open chart form an open subspace of `X(ℂ)` homeomorphic to the zero set of a
presentation, and the Betti numbers and the topological Euler number (LMFDB
`hmsurface.euler_number`) of `X` are those of the space of `ℂ`-points given by Tau Ceti's point
functor `TauCeti.SchemePointTopology.pointsFunctor k ℂ`. The Euler number of a smooth projective
variety does not depend on the embedding `k → ℂ`, by comparison with étale cohomology, although
the space `X(ℂ)` may; this is not formalised.

## Main definitions

* `AlgebraicGeometry.Scheme.ComplexPoint.equivPoints`: the complex points of `X` are Tau Ceti's
  `ℂ`-points of `X` over `Spec k`.
* `AlgebraicGeometry.Scheme.ComplexPoint.homeomorphPoints`: this identification is a homeomorphism
  from `X(ℂ)` to Tau Ceti's `ℂ`-points with the chart topology.

## Main results

* `AlgebraicGeometry.Scheme.ComplexPoint.isOpenEmbedding_of_presentation`: the complex points of
  an affine open chart `Spec A ⟶ X` form an open subspace of `X(ℂ)`, homeomorphic to the zero set
  of the relations of a presentation of `A`.
* `AlgebraicGeometry.Scheme.bettiNumber_eq_finrank_pointsFunctor` and
  `AlgebraicGeometry.Scheme.topologicalEulerNumber_eq_sum_pointsFunctor`: the Betti numbers and the
  topological Euler number of `X` are those of Tau Ceti's space of `ℂ`-points.

## Implementation notes

The values of regular functions at complex points are Tau Ceti's values of sections at ring-valued
points (`AlgebraicGeometry.Scheme.Hom.sectionValue`). At the point of an affine open chart
`Spec A ⟶ X` given by `φ : A →ₐ[k] ℂ`, a regular function on an open subscheme containing the image
of the chart takes the value of `φ` at its pull-back to `A`, so the regular functions are continuous
for the chart topology on the points where they are defined. Conversely, every element of `A` is a
regular function on the image of the chart, so the inverse of each chart is continuous on the open
set of complex points lying in its image.

## References

* A. Grothendieck, M. Raynaud, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
  §1.1, p. 239.
* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Prop. 2.1 and Prop. 3.1.
-/

open CategoryTheory IsLocalRing Topology TauCeti SchemePointTopology

open scoped PointTopology

namespace AlgebraicGeometry.Scheme

variable {k : Type} [Field k] [Algebra k ℂ] {X : Scheme.{0}} [X.Over (Spec (.of k))] {U : X.Opens}
  (f : Γ(X, U)) (x : X.ComplexPoint k) (A : CommAlgCat k) (i : Spec (.of A) ⟶ X)
  (hi : i ≫ X ↘ Spec (.of k) = Spec.algebraMap k A)

namespace ComplexPoint

/-- The complex points of `X` are Tau Ceti's `ℂ`-points of `X` over `Spec k`: the same morphisms
`Spec ℂ ⟶ X`, with the condition of lying over `Spec k` written as an equation. -/
def equivPoints : X.ComplexPoint k ≃ Points (R := ℂ) (X ↘ Spec (.of k)) :=
  Equiv.subtypeEquivRight fun _ ↦ Hom.isOver_iff _

/-- The value of a regular function at a complex point is Tau Ceti's value
`AlgebraicGeometry.Scheme.Hom.sectionValue` at the underlying morphism. -/
lemma eval_eq_sectionValue (h : ⊤ ≤ x.1 ⁻¹ᵁ U) : x.eval U f h = x.1.sectionValue f :=
  (x.1.sectionValue_of_preimage_eq_top (top_le_iff.mp h) f).symm

/-- At the point of an affine chart `i : Spec A ⟶ X` given by `φ : A →ₐ[k] ℂ`, a regular function
on an open subscheme containing the image of the chart takes the value of `φ` at its pull-back. -/
private lemma sectionValue_chartPoint (hU : i ⁻¹ᵁ U = ⊤) (φ : A →ₐ[k] ℂ) :
    (chartPoint _ A i hi φ).val.sectionValue f = φ (i.sectionValue f) :=
  i.sectionValue_specMap_comp _ hU f

/-- A function on `Spec R` carried to the image of an open immersion `g : Spec R ⟶ X` takes the
value of the function at `g`. -/
private lemma sectionValue_appIso_inv {R : CommRingCat} (g : Spec R ⟶ X) [IsOpenImmersion g]
    (a : R) : g.sectionValue ((g.appIso ⊤).inv ((ΓSpecIso R).inv a)) = a := by
  rw [g.sectionValue_of_preimage_eq_top (g.preimage_image_eq ⊤), ← Hom.appIso_hom']
  simp

/-- The `ℂ`-points of `X` lying in an open subscheme `U` form an open set for the chart topology. -/
private lemma isOpen_setOfPred_closedPoint_mem :
    IsOpen {p : Points (R := ℂ) (X ↘ Spec (.of k)) | p.val (closedPoint ℂ) ∈ U} := by
  have h : Set.range (map (fY := X ↘ Spec (.of k)) U.ι rfl) = {p | p.val (closedPoint ℂ) ∈ U} :=
    Set.ext fun p ↦ by rw [mem_range_map_iff_closedPoint, Opens.opensRange_ι, Set.mem_ofPred_eq]
  exact h ▸ (isOpenEmbedding_of_isOpenImmersion U.ι rfl).isOpen_range

/-- A regular function on an open subscheme `U` is continuous, for the chart topology, at every
`ℂ`-point lying in `U`. -/
private lemma continuousAt_sectionValue {p : Points (R := ℂ) (X ↘ Spec (.of k))}
    (hp : p.val (closedPoint ℂ) ∈ U) : ContinuousAt (fun q ↦ q.val.sectionValue f) p := by
  rcases (mem_range_map_iff_closedPoint U.ι rfl p).2 (by rwa [Opens.opensRange_ι]) with ⟨p, rfl⟩
  rcases exists_mem_range_chartPoint _ p with ⟨A, i, hi, _, φ, rfl⟩
  have hU : (i ≫ U.ι) ⁻¹ᵁ U = ⊤ := by
    rw [Hom.comp_preimage, Opens.ι_preimage_self, Hom.preimage_top]
  rw [map_chartPoint]
  exact (isOpenEmbedding_chartPoint _ A _ _).continuousAt_iff.1 <|
    (PointTopology.continuous_eval _).congr (fun ψ ↦ (sectionValue_chartPoint f A _ _ hU ψ).symm)
      |>.continuousAt

/-- The sets generating the topology of `X(ℂ)` are open for the chart topology. -/
private lemma isOpen_preimage_equivPoints_symm {W : Set ℂ} (hW : IsOpen W) :
    IsOpen (equivPoints.symm ⁻¹' {x : X.ComplexPoint k | ∃ h, x.eval U f h ∈ W}) := by
  have h : equivPoints.symm ⁻¹' {x : X.ComplexPoint k | ∃ h, x.eval U f h ∈ W} =
      {p | p.val (closedPoint ℂ) ∈ U} ∩ (fun p ↦ p.val.sectionValue f) ⁻¹' W :=
    Set.ext fun p ↦ ⟨fun ⟨h, hf⟩ ↦ ⟨h trivial,
      Set.mem_preimage.2 (Set.mem_of_eq_of_mem (eval_eq_sectionValue f _ h).symm hf)⟩,
      fun ⟨hU, hf⟩ ↦ ⟨(preimage_eq_top_of_closedPoint_mem p.val hU).ge,
        Set.mem_of_eq_of_mem (eval_eq_sectionValue f _ _) (Set.mem_preimage.1 hf)⟩⟩
  exact h ▸ ContinuousOn.isOpen_inter_preimage
    (fun p hp ↦ (continuousAt_sectionValue f hp).continuousWithinAt)
    isOpen_setOfPred_closedPoint_mem hW

/-- The identification of the complex points of `X` with Tau Ceti's `ℂ`-points is continuous for
the chart topology. -/
private lemma continuousAt_equivPoints : ContinuousAt equivPoints x := by
  rcases exists_mem_range_chartPoint _ (equivPoints x) with ⟨A, i, hi, _, φ, hφ⟩
  have : Nonempty (A →ₐ[k] ℂ) := ⟨φ⟩
  have hmem (y : {y : X.ComplexPoint k | ⊤ ≤ y.1 ⁻¹ᵁ i ''ᵁ ⊤}) :
      ∃ ψ, chartPoint _ A i hi ψ = equivPoints y.1 :=
    (mem_range_chartPoint_iff_closedPoint _ A i hi _).2 (i.image_top_eq_opensRange ▸ y.2 trivial)
  have hψ : Continuous fun y : {y : X.ComplexPoint k | ⊤ ≤ y.1 ⁻¹ᵁ i ''ᵁ ⊤} ↦
      Function.invFun (chartPoint _ A i hi) (equivPoints y.1) := by
    refine PointTopology.continuous_iff.2 fun a ↦
      (continuous_eval _ ((i.appIso ⊤).inv ((ΓSpecIso _).inv a))).congr fun y ↦ ?_
    have e : y.1.1 =
        (chartPoint _ A i hi (Function.invFun (chartPoint _ A i hi) (equivPoints y.1))).val :=
      congrArg Subtype.val (Function.invFun_eq (hmem y)).symm
    rw [eval_eq_sectionValue, e, sectionValue_chartPoint _ A i hi (i.preimage_image_eq ⊤),
      sectionValue_appIso_inv]
  have hx : {y : X.ComplexPoint k | ⊤ ≤ y.1 ⁻¹ᵁ i ''ᵁ ⊤} ∈ 𝓝 x :=
    (isOpen_setOfPred_le_preimage _).mem_nhds (preimage_eq_top_of_closedPoint_mem x.1
      (i.image_top_eq_opensRange ▸ (mem_range_chartPoint_iff_closedPoint _ A i hi _).1 ⟨φ, hφ⟩)).ge
  exact continuousOn_iff_continuous_domRestrict.2 (((continuous_chartPoint _ A i hi).comp hψ).congr
    fun y ↦ Function.invFun_eq (hmem y)) |>.continuousAt hx

/-- **The topology of the complex points `X(ℂ)` is the analytic topology** (LMFDB
`hmsurface.euler_number`): the complex points of a scheme `X` over `k`, with the coarsest topology
making the complex points of every open subscheme open and its regular functions continuous on
them, are homeomorphic, through the identity on the underlying morphisms `Spec ℂ ⟶ X`, to Tau
Ceti's `ℂ`-points of `X` over `Spec k` with the chart topology, glued from the zero sets of affine
charts. -/
def homeomorphPoints : X.ComplexPoint k ≃ₜ Points (R := ℂ) (X ↘ Spec (.of k)) where
  toEquiv := equivPoints
  continuous_toFun := continuous_iff_continuousAt.2 continuousAt_equivPoints
  continuous_invFun := continuous_generateFrom_iff.2 fun _ ⟨_, f, _, hW, h⟩ ↦
    h ▸ isOpen_preimage_equivPoints_symm f hW

/-- **The complex points of an affine open chart are the zero set of a presentation** (LMFDB
`hmsurface.euler_number`): for an affine open chart `i : Spec A ⟶ X` over `Spec k` and a
presentation of the `k`-algebra `A` with generators indexed by `ι`, the zero set in `ℂ^ι` of its
relations, paired with the unique `k`-algebra map `k → ℂ`, is an open subspace of `X(ℂ)` through
the values of the generators. -/
lemma isOpenEmbedding_of_presentation [IsOpenImmersion i] {ι σ : Type*}
    (P : Algebra.Presentation k A ι σ) :
    IsOpenEmbedding (homeomorphPoints.symm ∘ chartPoint _ A i hi ∘ P.pointsHomeomorph.symm) :=
  homeomorphPoints.symm.isOpenEmbedding.comp <|
    (isOpenEmbedding_chartPoint _ A i hi).comp P.pointsHomeomorph.symm.isOpenEmbedding

end ComplexPoint

/-- **The Betti numbers of `X(ℂ)` are those of Tau Ceti's space of `ℂ`-points** (LMFDB
`hmsurface.euler_number`): the rank of `Hⁿ(X(ℂ), ℤ)` is that of the singular cohomology of the
`ℂ`-points of `X` over `Spec k` with the chart topology, the space that Tau Ceti's point functor
gives `X`. -/
lemma bettiNumber_eq_finrank_pointsFunctor (n : ℕ) : X.bettiNumber k n = Module.finrank ℤ
    (((pointsFunctor k ℂ).obj (.mk (X ↘ Spec (.of k)))).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) n) :=
  asIso (TopCat.singularCohomologyMap (TopCat.isoOfHomeo ComplexPoint.homeomorphPoints).inv n)
    |>.toLinearEquiv.finrank_eq

/-- **The topological Euler number is that of Tau Ceti's space of `ℂ`-points** (LMFDB
`hmsurface.euler_number`): `χ = ∑_{n = 0}^{2 dim X} (-1)ⁿ rank Hⁿ(X(ℂ), ℤ)`, where `X(ℂ)` is the
space of `ℂ`-points of `X` over `Spec k` with Tau Ceti's chart topology. -/
lemma topologicalEulerNumber_eq_sum_pointsFunctor : X.topologicalEulerNumber k =
    ∑ n ∈ Finset.range (2 * ((topologicalKrullDim X).unbotD 0).toNat + 1), (-1) ^ n *
        (Module.finrank ℤ (((pointsFunctor k ℂ).obj (.mk (X ↘ Spec (.of k)))).singularCohomology
          (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n) : ℤ) := by
  simp only [topologicalEulerNumber, bettiNumber_eq_finrank_pointsFunctor]

end AlgebraicGeometry.Scheme
