import LeanBridge.ForMathlib.NumberTheory.QuadraticForm.Representation
import TauCeti.LinearAlgebra.IntegralLattice.Neighbor.Isotropic
import TauCeti.LinearAlgebra.IntegralLattice.Unit

/-!
# Embeddings of integral lattices in unimodular lattices

Every positive definite integral lattice of rank `n` embeds in a positive definite unimodular
lattice of rank `m`, for every `m ≥ n + 3` (Conway and Sloane). For `n = 1` and `m = 4` this is
Lagrange's four squares theorem, as every positive definite unimodular lattice of rank `4` is
isometric to `I₄`. The bound `n + 3` is best possible for every `n ≥ 1` (not proved here): the
lattice `Iₙ₋₁ ⊕ ⟨7⟩` does not embed in a positive definite unimodular lattice of rank `n + 2`, as
`7` is not a sum of three squares.

More generally, let `L` be a nondegenerate integral lattice of rank `n`, and `U` a unimodular
lattice of rank at least `n + 3` whose indices of inertia are at least those of `L`. Then `L` embeds
in a unimodular lattice on the rational quadratic space of `U`. The proof has two steps.

* The rational quadratic space of `L` embeds in that of `U`, by the theorem of Hasse and Minkowski
  (`QuadraticForm.isRepresentedBy_iff_sigPos_le_and_sigNeg_le`).
* Let `S` be the image of `L`, and `S^#` the group of the vectors that pair integrally with `S`.
  Then `(S^# ∩ U) + S` is a unimodular lattice: `S^# ∩ U` is the dual of `U + S`, so the dual of
  `(S^# ∩ U) + S` is `(U + S) ∩ S^#`, which is `(S^# ∩ U) + S` by the modular law, as `S ⊆ S^#`.
  This step holds for every integral lattice `L` whose rational quadratic space embeds in that of
  `U`, also for a degenerate one.

This lattice is the neighbour of `U` along `S`. For `S = ℤ(v / p)`, where `p²` divides the norm of
`v ∈ U`, it is Kneser's neighbour of `U` along `v`, Tau Ceti's `TauCeti.IntegralLattice.neighbor`
(`TauCeti.IntegralLattice.IsUnimodular.neighbor_span_singleton`).

## Main definitions

* `TauCeti.IntegralLattice.IsUnimodular.neighbor`: the neighbour `(S^# ∩ U) + S` of a unimodular
  lattice `U` along a finitely generated `ℤ`-module `S` on which the form of `U` is integral.

## Main results

* `TauCeti.IntegralLattice.IsUnimodular.isUnimodular_neighbor`: the neighbour is unimodular.
* `TauCeti.IntegralLattice.IsUnimodular.exists_isUnimodular_of_isRepresentedBy`: if the rational
  quadratic space of an integral lattice `L` embeds in that of a unimodular lattice `U`, then `L`
  embeds in a unimodular lattice on the rational quadratic space of `U`.
* `TauCeti.IntegralLattice.IsUnimodular.exists_isUnimodular_of_finrank_add_three_le`: this holds for
  every nondegenerate integral lattice `L` of rank `n`, if `U` has rank at least `n + 3` and at
  least the indices of inertia of `L`.
* `TauCeti.IntegralLattice.IsPosDef.exists_isUnimodular_of_finrank_add_three_le`: a positive
  definite integral lattice of rank `n` embeds in a positive definite unimodular lattice of rank
  `m`, for every `m ≥ n + 3`.

## References

* J. H. Conway and N. J. A. Sloane, *Low-dimensional lattices. V. Integral coordinates for integral
  lattices*, Proc. Roy. Soc. London Ser. A 426 (1989), 211--232.
* M. Kneser, *Klassenzahlen definiter quadratischer Formen*, Arch. Math. 8 (1957), 241--250.
-/

open LinearMap (BilinForm)

open Module QuadraticForm QuadraticMap TauCeti

open Submodule (IsLattice)

variable {R K M V W : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup M] [Module R M]
  [Module K M] [IsScalarTower R K M] [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {L : IntegralLattice V} {U : IntegralLattice W} {S : Submodule ℤ W}

namespace LinearMap.BilinForm

/-- The dual of a sum of submodules is the intersection of their duals. -/
lemma dualSubmodule_sup (B : BilinForm K M) (N₁ N₂ : Submodule R M) :
    B.dualSubmodule (N₁ ⊔ N₂) = B.dualSubmodule N₁ ⊓ B.dualSubmodule N₂ :=
  eq_of_forall_le_iff fun N ↦ by simp [← B.le_flip_dualSubmodule]

/-- A vector lies in the dual of the submodule spanned by `y` exactly when it pairs integrally with
`y`. -/
lemma mem_dualSubmodule_span_singleton (B : BilinForm K M) {x y : M} :
    x ∈ B.dualSubmodule (R ∙ y) ↔ B x y ∈ (1 : Submodule R K) :=
  Submodule.span_singleton_le_iff_mem y <| .comap ((B x).restrictScalars R) 1

end LinearMap.BilinForm

namespace TauCeti.IntegralLattice

/-- For a unimodular lattice `U`, the dual of `U + S` is `S^# ∩ U`, where `S^#` is the dual of
`S`. -/
lemma IsUnimodular.dualSubmodule_carrier_sup (hU : U.IsUnimodular) :
    U.form.dualSubmodule (U.carrier ⊔ S) = U.form.dualSubmodule S ⊓ U.carrier := by
  rw [BilinForm.dualSubmodule_sup, inf_comm, ← dualCarrier, ← hU]

/-- For a unimodular lattice `U` and a finitely generated `ℤ`-module `S` with dual `S^#`, the dual
of `S^# ∩ U` is `U + S`. -/
lemma IsUnimodular.dualSubmodule_dualSubmodule_inf (hU : U.IsUnimodular) (hS : S.FG) :
    U.form.dualSubmodule (U.form.dualSubmodule S ⊓ U.carrier) = U.carrier ⊔ S := by
  have : S.IsLattice ℚ := .of_fg ℚ hS
  have : Module.Free ℤ (U.carrier ⊔ S : Submodule ℤ W) := IsLattice.free ℚ _
  simpa [hU.dualSubmodule_carrier_sup] using
    U.form.dualSubmodule_flip_dualSubmodule hU.nondegenerate (U.carrier ⊔ S)

/-- For a unimodular lattice `U` and a finitely generated `ℤ`-module `S` with dual `S^#`, the group
`(S^# ∩ U) + S` is a full lattice. -/
lemma IsUnimodular.isFullLattice_dualSubmodule_inf_sup (hU : U.IsUnimodular) (hS : S.FG) :
    (U.form.dualSubmodule S ⊓ U.carrier ⊔ S).IsFullLattice ℚ := by
  have : S.IsLattice ℚ := .of_fg ℚ hS
  have : Module.Free ℤ (U.carrier ⊔ S : Submodule ℤ W) := IsLattice.free ℚ _
  have : (U.form.dualSubmodule S ⊓ U.carrier).IsFullLattice ℚ :=
    hU.dualSubmodule_carrier_sup ▸ U.form.isFullLattice_dualSubmodule hU.nondegenerate _
  infer_instance

/-- **For a unimodular lattice `U` and a finitely generated `ℤ`-module `S` that lies in its dual
`S^#`, the lattice `(S^# ∩ U) + S` is its own dual**: the dual is `(U + S) ∩ S^#`. -/
lemma IsUnimodular.dualSubmodule_dualSubmodule_inf_sup (hU : U.IsUnimodular) (hS : S.FG)
    (hSU : S ≤ U.form.dualSubmodule S) : U.form.dualSubmodule
      (U.form.dualSubmodule S ⊓ U.carrier ⊔ S) = U.form.dualSubmodule S ⊓ U.carrier ⊔ S := by
  rw [BilinForm.dualSubmodule_sup, hU.dualSubmodule_dualSubmodule_inf hS, inf_comm,
    inf_sup_assoc_of_le _ hSU]

/-- **The neighbour `(S^# ∩ U) + S` of a unimodular lattice `U` along a finitely generated
`ℤ`-module `S`** on which the form of `U` is integral, that is, which lies in its dual `S^#`. -/
noncomputable def IsUnimodular.neighbor (hU : U.IsUnimodular) (hS : S.FG)
    (hSU : S ≤ U.form.dualSubmodule S) : IntegralLattice W where
  carrier := U.form.dualSubmodule S ⊓ U.carrier ⊔ S
  form := U.form
  isFullLattice := hU.isFullLattice_dualSubmodule_inf_sup hS
  isSymm := U.isSymm
  le_dual := (hU.dualSubmodule_dualSubmodule_inf_sup hS hSU).ge

/-- The neighbour of a unimodular lattice `U` along `S` is the group `(S^# ∩ U) + S`. -/
@[simp]
lemma IsUnimodular.neighbor_carrier (hU : U.IsUnimodular) (hS : S.FG)
    (hSU : S ≤ U.form.dualSubmodule S) :
    (hU.neighbor hS hSU).carrier = U.form.dualSubmodule S ⊓ U.carrier ⊔ S :=
  rfl

/-- The neighbour of a unimodular lattice `U` along `S` carries the form of `U`. -/
@[simp]
lemma IsUnimodular.neighbor_form (hU : U.IsUnimodular) (hS : S.FG)
    (hSU : S ≤ U.form.dualSubmodule S) : (hU.neighbor hS hSU).form = U.form :=
  rfl

/-- **The neighbour of a unimodular lattice `U` along `S` is unimodular.** -/
lemma IsUnimodular.isUnimodular_neighbor (hU : U.IsUnimodular) (hS : S.FG)
    (hSU : S ≤ U.form.dualSubmodule S) : (hU.neighbor hS hSU).IsUnimodular :=
  (hU.dualSubmodule_dualSubmodule_inf_sup hS hSU).symm

/-- The neighbour of a unimodular lattice `U` along `ℤ(v / p)`, where `p²` divides the norm of
`v ∈ U`, is Kneser's neighbour of `U` along `v`. -/
lemma IsUnimodular.neighbor_span_singleton (hU : U.IsUnimodular) {p : ℕ} [NeZero p] {v : U}
    (hv : (p : ℤ) ^ 2 ∣ U.integralNorm v) (hS : (ℤ ∙ ((p : ℚ)⁻¹ • (v : W))).FG)
    (hSU : ℤ ∙ ((p : ℚ)⁻¹ • (v : W)) ≤ U.form.dualSubmodule (ℤ ∙ ((p : ℚ)⁻¹ • (v : W)))) :
    hU.neighbor hS hSU = U.neighbor p v hv := by
  have hp : (p : ℚ) ≠ 0 := NeZero.ne _
  have h : U.form.dualSubmodule (ℤ ∙ ((p : ℚ)⁻¹ • (v : W))) ⊓ U.carrier = U.neighborKernel p v := by
    ext x
    rw [Submodule.mem_inf, BilinForm.mem_dualSubmodule_span_singleton, mem_neighborKernel_iff,
      Submodule.mem_one]
    constructor
    · rintro ⟨⟨k, hk⟩, hx⟩
      have h : (U.integralForm v ⟨x, hx⟩ : ℚ) = p * k := by
        rw [U.integralForm_cast, U.isSymm.eq, ← eq_intCast (algebraMap ℤ ℚ), hk, map_smul,
          smul_eq_mul, mul_inv_cancel_left₀ hp]
      exact ⟨⟨x, hx⟩, rfl, k, mod_cast h⟩
    · rintro ⟨y, rfl, k, hk⟩
      refine ⟨⟨k, ?_⟩, y.property⟩
      rw [map_smul, smul_eq_mul, U.isSymm.eq, ← U.integralForm_cast, hk]
      simp [hp]
  exact IntegralLattice.ext (by simp [h, IntegralLattice.neighbor_carrier]) (by simp)

/-- **If the rational quadratic space of an integral lattice `L` embeds in that of a unimodular
lattice `U`, then `L` embeds in a unimodular lattice on the rational quadratic space of `U`**: the
neighbour of `U` along the image of `L`. -/
lemma IsUnimodular.exists_isUnimodular_of_isRepresentedBy (hU : U.IsUnimodular)
    (h : L.norm.IsRepresentedBy U.norm) : ∃ (N : IntegralLattice W) (f : V →ₗ[ℚ] W),
      N.form = U.form ∧ N.IsUnimodular ∧ Function.Injective f ∧
        (∀ x y, N.form (f x) (f y) = L.form x y) ∧ ∀ x ∈ L.carrier, f x ∈ N.carrier := by
  rcases (isRepresentedBy_iff _ _).mp h with ⟨f, hinj, hf⟩
  have hform (x y : V) : U.form (f x) (f y) = L.form x y := by
    linarith [map_add f x y ▸ hf (x + y), U.norm_add (f x) (f y), L.norm_add x y, hf x, hf y]
  let S : Submodule ℤ W := L.carrier.map (f.restrictScalars ℤ)
  have hS : S.FG := (IsLattice.fg ℚ L.carrier).map _
  have hSU : S ≤ U.form.dualSubmodule S := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa [hform] using L.le_dual hx y hy
  exact ⟨hU.neighbor hS hSU, f, rfl, hU.isUnimodular_neighbor hS hSU, hinj, hform, fun x hx ↦
    Submodule.mem_sup_right <| Submodule.mem_map_of_mem hx⟩

/-- **A nondegenerate integral lattice `L` of rank `n` embeds in a unimodular lattice on the
rational quadratic space of a given unimodular lattice `U`**, if `U` has rank at least `n + 3` and
at least the indices of inertia of `L`, so that the rational quadratic space of `L` embeds in that
of `U`. -/
lemma IsUnimodular.exists_isUnimodular_of_finrank_add_three_le [L.IsNondegenerate]
    (hU : U.IsUnimodular) (hLU : finrank ℤ L + 3 ≤ finrank ℤ U) (hpos : L.sigPos ≤ U.sigPos)
    (hneg : L.sigNeg ≤ U.sigNeg) : ∃ (N : IntegralLattice W) (f : V →ₗ[ℚ] W), N.form = U.form ∧
      N.IsUnimodular ∧ Function.Injective f ∧ (∀ x y, N.form (f x) (f y) = L.form x y) ∧
        ∀ x ∈ L.carrier, f x ∈ N.carrier := by
  have : FiniteDimensional ℚ V := L.finiteDimensional
  have : U.IsNondegenerate := ⟨hU.nondegenerate⟩
  rw [finrank_carrier, finrank_carrier] at hLU
  exact hU.exists_isUnimodular_of_isRepresentedBy <| (isRepresentedBy_iff_sigPos_le_and_sigNeg_le
    L.nondegenerate_norm U.nondegenerate_norm hLU).mpr ⟨hpos, hneg⟩

/-- **A positive definite integral lattice of rank `n` embeds in a positive definite unimodular
lattice of rank `m`, for every `m ≥ n + 3`**: a neighbour of the unit lattice `I_m`. -/
lemma IsPosDef.exists_isUnimodular_of_finrank_add_three_le (hL : L.IsPosDef) {m : ℕ}
    (hm : finrank ℤ L + 3 ≤ m) : ∃ (U : IntegralLattice (Fin m → ℚ)) (f : V →ₗ[ℚ] Fin m → ℚ),
      U.IsPosDef ∧ U.IsUnimodular ∧ (∀ x y, U.form (f x) (f y) = L.form x y) ∧ ∀ x ∈ L.carrier,
        f x ∈ U.carrier := by
  have : FiniteDimensional ℚ V := L.finiteDimensional
  have hI : (unitLattice (Fin m)).IsPosDef := isPosDef_unitLattice _
  rcases (isUnimodular_unitLattice (Fin m)).exists_isUnimodular_of_isRepresentedBy <|
    isRepresentedBy_of_posDef hL hI (by rwa [finrank_fin_fun, ← L.finrank_carrier]) with
    ⟨U, f, hUI, hU, -, hf, hfL⟩
  exact ⟨U, f, by rwa [IsPosDef, hUI], hU, hf, hfL⟩

end TauCeti.IntegralLattice
