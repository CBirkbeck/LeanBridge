import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.Invariants
import TauCeti.FieldTheory.FunctionField.Belyi.Invariants

/-!
# The ramification of a Belyi map over `ℂ` and its permutation triple

The local data of an algebraic Belyi pair over the marked place numbered `i` of `ℂ(t)` are the
pairs `(e, f)` of ramification indices and relative degrees at the places above it
(`TauCeti.AlgebraicBelyiPair.IsoClass.localData`). This file shows that, for an algebraic Belyi
pair over `ℂ`, they are the cycle lengths of the permutation numbered `i` of any of its
permutation triples, each with relative degree `1`. For the field of meromorphic functions of an
analytic Belyi pair, the places above the marked place are the places at the points of the fibre
over the marked point `0`, `1` or `∞`, with ramification index the local multiplicity of the Belyi
map there, and these local multiplicities are the cycle lengths of the monodromy.

## Main definitions

* `TauCeti.AlgebraicBelyiPair.markedPoint`: the marked points `0`, `1` and `∞` of the sphere.

## Main results

* `TauCeti.AlgebraicBelyiPair.IsoClass.localData_mk_toAlgebraicBelyiPair`: the local data of the
  field of meromorphic functions of an analytic Belyi pair are the local multiplicities of its
  Belyi map.
* `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple.localData_eq`: the local data of a class
  of algebraic Belyi pairs over `ℂ` are the cycle lengths of its permutation triples.
* `TauCeti.AlgebraicBelyiPair.IsoClass.IsMonodromyTriple.cycleData_eq`: classes with the same local
  data have permutation triples with the same cycle types.
* `TauCeti.AlgebraicBelyiPair.IsoClass.orderTriple_eq_lcm_localData`: the `(a, b, c)` triple of a
  Belyi map consists of the least common multiples of its ramification indices (LMFDB
  `belyi.abc`).

## References

* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, LMS Student Texts 79, Cambridge University Press, 2012, §1.3 and §4.2.
-/

open Equiv Function Set TauCeti RiemannSurface MeromorphicFunction ThricePuncturedSphere

namespace TauCeti.AlgebraicBelyiPair

variable {c d : IsoClass ℂ} {n : ℕ} {t s : PermutationTriple n} (i : Fin 3)

/-- The **marked point** of the sphere numbered `i`: `0`, `1` and `∞`, below the marked places of
`ℂ(t)`. -/
def markedPoint : Fin 3 → OnePoint ℂ :=
  ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty]

/-- The place of the sphere at the marked point numbered `i` is the marked place numbered `i`. -/
lemma map_place_markedPoint :
    (place (markedPoint i)).map ratFuncEquiv.symm = Place.markedPlace ℂ i := by
  fin_cases i
  · simp [markedPoint, map_place_coe]
  · simp [markedPoint, map_place_coe]
  · simp [markedPoint, map_place_infty]

namespace IsoClass

/-- **The local data of an analytic Belyi pair are the local multiplicities of its Belyi map**: the
places of its field of meromorphic functions above the marked place numbered `i` are the places at
the points over the marked point numbered `i`, with ramification index the local multiplicity of
the Belyi map and relative degree `1`. -/
lemma localData_mk_toAlgebraicBelyiPair (P : AnalyticBelyiPair.{0}) :
    (mk P.toAlgebraicBelyiPair).localData i = ((P.β.finite_fiber (markedPoint i)).toFinset.val.map
      (localMultiplicity P.β)).map fun e ↦ (e, 1) := by
  let : Algebra (RatFunc ℂ) (MeromorphicFunction P.X) :=
    ((comap P.β P.β.holomorphic P.β.nonconstant).comp ratFuncEquiv.toAlgHom).toRingHom.toAlgebra
  have : IsScalarTower ℂ (RatFunc ℂ) (MeromorphicFunction P.X) := isScalarTower_ratFunc P.β rfl
  have : FiniteDimensional (RatFunc ℂ) (MeromorphicFunction P.X) :=
    finiteDimensional_ratFunc P.β rfl
  rw [localData_mk,
    ← Place.localData_markedPlace_of_mapRingEquiv (RingEquiv.refl ℂ)
      P.toAlgebraicBelyiPairEquiv.toRingEquiv (fun r ↦ by simp [RatFunc.mapRingEquiv_refl]; rfl) i,
    Place.localData_def]
  have hs : (Place.finite_setOf_restrict_eq (k' := ℂ) (F' := MeromorphicFunction P.X) ℂ (RatFunc ℂ)
      (Place.markedPlace ℂ i)).toFinset = (P.β.finite_fiber (markedPoint i)).toFinset.map
        ⟨place, place_injective⟩ := by
    ext Q
    simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_map, Embedding.coeFn_mk,
      Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hQ
      rcases place_surjective Q with ⟨x, rfl⟩
      refine ⟨x, place_injective ?_, rfl⟩
      have h : ((place (P.β x)).map ratFuncEquiv.symm).map ratFuncEquiv.symm.symm =
          ((place (markedPoint i)).map ratFuncEquiv.symm).map ratFuncEquiv.symm.symm :=
        congrArg (Place.map ratFuncEquiv.symm.symm) ((restrict_place P.β rfl x).symm.trans
          (hQ.trans (map_place_markedPoint i).symm))
      rwa [Place.map_symm_map, Place.map_symm_map] at h
    · rintro ⟨x, hx, rfl⟩
      rw [restrict_place P.β rfl x, hx, map_place_markedPoint]
  rw [hs, Finset.map_val, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ ↦ ?_
  have hdeg : (place x).degree = ((place x).restrict ℂ (RatFunc ℂ)).degree *
      Place.relativeDegree ℂ (RatFunc ℂ) (place x) :=
    Place.degree_eq_degree_restrict_mul_relativeDegree ℂ (RatFunc ℂ) (place x)
  rw [degree_place] at hdeg
  simp [ramificationIdx_place P.β rfl x, (mul_eq_one.mp hdeg.symm).2]

/-- **The ramification of a Belyi map over `ℂ` is the cycle structure of its permutation triple**:
the ramification indices at the places above the marked place numbered `i` are the cycle lengths
of the permutation numbered `i` of any permutation triple of the class, fixed points included, and
the relative degrees are `1`. -/
lemma IsMonodromyTriple.localData_eq (h : c.IsMonodromyTriple t) :
    c.localData i = (![t.σ0, t.σ1, t.σinf] i).fullCycleType.map fun e ↦ (e, 1) := by
  rcases h.exists_analytic with ⟨P, ν, rfl, rfl⟩
  rw [localData_mk_toAlgebraicBelyiPair]
  fin_cases i
  · exact congrArg (Multiset.map _) (P.map_localMultiplicity_fiber_zero ν)
  · exact congrArg (Multiset.map _) (P.map_localMultiplicity_fiber_one ν)
  · exact congrArg (Multiset.map _) (P.map_localMultiplicity_fiber_inf ν)

/-- **The local data of a class determine the cycle types of its permutation triples.** -/
lemma IsMonodromyTriple.cycleData_eq (ht : c.IsMonodromyTriple t) (hs : d.IsMonodromyTriple s)
    (h : ∀ i, c.localData i = d.localData i) : t.cycleData = s.cycleData := by
  have key (i : Fin 3) :
      (![t.σ0, t.σ1, t.σinf] i).fullCycleType = (![s.σ0, s.σ1, s.σinf] i).fullCycleType :=
    Multiset.map_injective (Prod.mk_left_injective 1) <| by
      rw [← ht.localData_eq, ← hs.localData_eq, h]
  have h0 : t.σ0.fullCycleType = s.σ0.fullCycleType := key 0
  have h1 : t.σ1.fullCycleType = s.σ1.fullCycleType := key 1
  have h2 : t.σinf.fullCycleType = s.σinf.fullCycleType := key 2
  simp only [Perm.fullCycleType_def] at h0 h1 h2
  exact Prod.ext (by simpa using h0) (Prod.ext (by simpa using h1) (by simpa using h2))

variable (c) in
/-- **The `(a, b, c)` triple of a Belyi map over `ℂ` consists of the least common multiples of its
ramification indices** above `0`, `1` and `∞` (LMFDB `belyi.abc`). -/
lemma orderTriple_eq_lcm_localData : c.orderTriple = (((c.localData 0).map Prod.fst).lcm,
    ((c.localData 1).map Prod.fst).lcm, ((c.localData 2).map Prod.fst).lcm) := by
  rcases c.exists_isMonodromyTriple with ⟨t, ht⟩
  rw [ht.orderTriple_eq, t.orderTriple_eq_lcm_cycleData]
  simp [ht.localData_eq, Perm.fullCycleType_def]

end IsoClass

end TauCeti.AlgebraicBelyiPair
