import LeanBridge.ForMathlib.GroupTheory.ModularGroupRamification
import TauCeti.Analysis.Complex.Fuchsian.Compactification.FreeLocus
import TauCeti.Analysis.Complex.Fuchsian.Compactification.RiemannHurwitz
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Signature
import TauCeti.Geometry.Manifold.Complex.FiniteCWType
import TauCeti.Geometry.Manifold.Complex.FundamentalClass
import TauCeti.Geometry.Manifold.Triangulation.Puncture
import TauCeti.Topology.Triangulable.Sphere

/-!
# The genus of `X(Γ)` from its Euler characteristic

Let `Γ` be a subgroup of finite index of `SL(2, ℤ)`, and `X(Γ)` the compact Riemann surface obtained
by adjoining the cusps of `Γ` to `Γ \ ℍ` (Tau Ceti's `Subgroup.CompactifiedQuotient` of the image of
`Γ` in `PSL(2, ℝ)`). Its topological genus, read off its Euler characteristic as `(2 - χ(X(Γ))) / 2`
(Tau Ceti's `TauCeti.RiemannSurface.genus`), is the combinatorial genus `ModularGroup.genus` of the
action of `S`, `S T` and `T` on the cosets of `±Γ`, and `χ(X(Γ)) = 2 - 2 g` holds exactly, so the
value involves no truncation.

The proof applies Tau Ceti's Riemann–Hurwitz formula for Fuchsian groups to the covering
`X(Γ) → X(1)`, of degree the number `μ` of cosets of `±Γ`. Its finite-CW-type hypotheses hold:
`X(Γ)` and `X(1)` are compact Riemann surfaces, and the quotient of the free locus of the level-one
group is `X(1)` punctured at its elliptic orbits and its cusp, finitely many points of a surface
that the modular invariant `j` identifies with the triangulable Riemann sphere. With `χ(X(1)) = 2`
this gives `χ(X(Γ)) = 2 μ - R`, where `R` is the ramification degree, while
`ModularGroup.two_mul_genus_sub_two` gives `2 g - 2 = R - 2 μ`. The canonical homological
orientation of a Riemann surface then shows that `H₁(X(Γ); ℚ)` has dimension `2 g`. As a check,
`SL(2, ℤ)` itself has genus `0`.

## Main definitions

* `ModularGroup.riemannSurfaceGenus` (LMFDB `group.sl2z.genus_subgroup`): the genus of `X(Γ)`.

## Main results

* `ModularGroup.finiteCWType_compl_of_finite`: `X(1)` minus finitely many points has finite CW
  type. Hence the instance `FiniteCWType` on the quotient of the free locus of the level-one group.
* `ModularGroup.eulerChar_compactifiedQuotient_eq_two_mul_sub_ramificationDegree`: the
  Riemann–Hurwitz formula `χ(X(Γ)) = 2 μ - R` for `X(Γ) → X(1)`.
* `ModularGroup.eulerChar_compactifiedQuotient_eq_two_sub_two_mul_genus`: `χ(X(Γ)) = 2 - 2 g`.
* `ModularGroup.riemannSurfaceGenus_eq_genus`: the genus of `X(Γ)` is the combinatorial genus.
* `ModularGroup.finrank_singularHomology_one_compactifiedQuotient`: `H₁(X(Γ); ℚ)` has dimension
  `2 g`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  228, Springer, 2005, §3.1.
-/

open AlgebraicTopology MulAction Module TauCeti Subgroup CompactifiedQuotient

open scoped Manifold MatrixGroups UpperHalfPlane

namespace ModularGroup

/-- **The level-one modular curve `X(1)` minus finitely many points has finite CW type**: the
modular invariant `j` identifies `X(1)` with the Riemann sphere, so `X(1)` is triangulable, and a
compact triangulable Riemann surface minus finitely many points has finite CW type. -/
lemma finiteCWType_compl_of_finite {S : Set psl2zToPSL2R.range.CompactifiedQuotient}
    (hS : S.Finite) : FiniteCWType ↥Sᶜ := by
  have : IsManifold 𝓘(ℝ, ℂ) 2 psl2zToPSL2R.range.CompactifiedQuotient :=
    (inferInstance : IsManifold 𝓘(ℂ) 1 _).restrictScalars_of_ne_zero 2 one_ne_zero
  exact hS.finiteCWType_compl_of_isTriangulable (Complex.rank_real_complex ▸ Cardinal.one_lt_two)
    (ModularGroup.jBiholomorph.toHomeomorph.isTriangulable_iff.mpr isTriangulable_onePoint.{0, 0})

instance : FiniteCWType (orbitRel.Quotient psl2zToPSL2R.range (freeLocus psl2zToPSL2R.range ℍ)) :=
  (freeLocusQuotientHomeomorph _).toHomotopyEquiv.finiteCWType_iff.mpr
    (finiteCWType_compl_of_finite finite_ellipticOrbits_union_cusps)

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

/-- **The Riemann–Hurwitz formula for `X(Γ) → X(1)`**: `χ(X(Γ)) = 2 μ - R`, where `μ` is the number
of cosets of `±Γ`, the degree of the covering, and `R` its ramification degree, the sphere `X(1)`
having Euler characteristic `2`. -/
lemma eulerChar_compactifiedQuotient_eq_two_mul_sub_ramificationDegree :
    eulerChar (Γ.map sl2zToPSL2R).CompactifiedQuotient = 2 * Nat.card (Cosets Γ) -
      RiemannSurface.ramificationDegree (levelOneMap Γ) := by
  rw [Fuchsian.eulerChar_compactifiedQuotient_eq_index_mul_sub_ramificationDegree
    Γ.map_sl2zToPSL2R_le_range_psl2zToPSL2R, ← relIndex, Subgroup.relIndex_map_sl2zToPSL2R,
    ModularGroup.eulerChar_compactifiedQuotient, mul_comm]
  rfl

/-- **The Euler characteristic of `X(Γ)` is `2 - 2 g`**, where `g` is the combinatorial genus
`ModularGroup.genus`. -/
lemma eulerChar_compactifiedQuotient_eq_two_sub_two_mul_genus :
    eulerChar (Γ.map sl2zToPSL2R).CompactifiedQuotient = 2 - 2 * genus Γ := by
  rw [eulerChar_compactifiedQuotient_eq_two_mul_sub_ramificationDegree]
  linear_combination two_mul_genus_sub_two Γ

/-- The **genus** (LMFDB `group.sl2z.genus_subgroup`) of a subgroup `Γ` of finite index of the
modular group: the genus of the compact Riemann surface `X(Γ)` obtained by adjoining the cusps of
`Γ` to `Γ \ ℍ` (compact by `Subgroup.compactSpace_compactifiedQuotient_map_sl2zToPSL2R`), its
topological genus, read off its Euler characteristic as `(2 - χ(X(Γ))) / 2` (Tau Ceti's
`TauCeti.RiemannSurface.genus`). The identity `χ(X(Γ)) = 2 - 2 g` holds exactly
(`ModularGroup.eulerChar_compactifiedQuotient_eq_two_sub_two_mul_genus`), `H₁(X(Γ); ℚ)` has
dimension `2 g` (`ModularGroup.finrank_singularHomology_one_compactifiedQuotient`), and `g` is the
combinatorial genus `ModularGroup.genus` (`ModularGroup.riemannSurfaceGenus_eq_genus`). -/
noncomputable def riemannSurfaceGenus : ℕ :=
  RiemannSurface.genus (Γ.map sl2zToPSL2R).CompactifiedQuotient

/-- **The genus of `X(Γ)` is the combinatorial genus** `ModularGroup.genus`, computed from the
action of `S`, `S T` and `T` on the cosets of `±Γ`. -/
lemma riemannSurfaceGenus_eq_genus : riemannSurfaceGenus Γ = genus Γ :=
  RiemannSurface.genus_eq_of_eulerChar_eq <|
    eulerChar_compactifiedQuotient_eq_two_sub_two_mul_genus Γ

/-- **The first rational Betti number of `X(Γ)` is `2 g`**, where `g` is its genus: by the
canonical homological orientation of the Riemann surface `X(Γ)`, `χ(X(Γ)) = 2 - dim H₁(X(Γ); ℚ)`. -/
lemma finrank_singularHomology_one_compactifiedQuotient : finrank ℚ
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of (Γ.map sl2zToPSL2R).CompactifiedQuotient)) = 2 * riemannSurfaceGenus Γ := by
  rw [riemannSurfaceGenus_eq_genus]
  zify
  linear_combination (complexHomologicalOrientation (Γ.map sl2zToPSL2R).CompactifiedQuotient
    |>.eulerChar_eq_two_sub_finrank_singularHomology_one Complex.finrank_real_complex) -
    eulerChar_compactifiedQuotient_eq_two_sub_two_mul_genus Γ

lemma riemannSurfaceGenus_top : riemannSurfaceGenus ⊤ = 0 :=
  (riemannSurfaceGenus_eq_genus ⊤).trans genus_top

end ModularGroup
