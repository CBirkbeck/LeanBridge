import LeanBridge.ForMathlib.NumberTheory.Artin.ConductorIntegrality
import LeanBridge.ForMathlib.NumberTheory.Artin.LFunction
import LeanBridge.ForMathlib.NumberTheory.LocalField.ArtinConductorInflation

/-!
# Independence of the Artin conductor from the Galois field

The knowl `artin.conductor` defines the conductor of an Artin representation through a finite
Galois extension `K/ℚ` through whose Galois group it factors. We prove that the conductor does not
depend on that choice. For number fields `K₁ ⊆ K₂` Galois over `ℚ` and a representation `ρ` of
`Gal(K₁/ℚ)`, the inflation `ρ ∘ (σ ↦ σ|_{K₁})` to `Gal(K₂/ℚ)` has the same exponents `f(ρ, p)`,
hence the same conductor. At primes `w₂ ∣ w₁ ∣ p` of `K₂ ⊇ K₁ ⊇ ℚ`, restriction carries the
decomposition group of `w₂` to that of `w₁`, and on the completions it is the restriction
`Gal(K₂_{w₂}/ℚ_p) → Gal(K₁_{w₁}/ℚ_p)`, both being the unique continuous extensions of the same
automorphisms of `K₁`. So the local representation at `w₂` is the inflation of the one at `w₁`, and
the local Artin conductor exponent is invariant under inflation
(`Representation.localArtinConductorExponent_comp_restrictNormalHom`).

For an Artin representation `ρ` of `Gal(ℚ̄/ℚ)` this gives the exponents and the conductor as
invariants of `ρ`: for every finite Galois `K ⊆ ℚ̄` and every representation `ρ'` of `Gal(K/ℚ)`
through which `ρ` factors, they are those computed in the Artin field of `ρ`, the smallest such
field.

## Main results

* `Representation.artinConductorExponent_comp_restrictNormalHom` and
  `Representation.artinConductor_comp_restrictNormalHom` (LMFDB `artin.conductor`): the exponents
  and the conductor are invariant under inflation along a tower of Galois number fields.
* `Representation.IsArtin.artinConductorExponent_eq_artinConductorExponent_galoisFactor` and
  `Representation.IsArtin.artinConductor_eq_artinConductor_galoisFactor` (LMFDB
  `artin.conductor`): the exponents and the conductor of an Artin representation, computed in any
  finite Galois `K ⊆ ℚ̄` through which it factors, are those computed in its Artin field.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter VI, §2.
* J. Neukirch, *Algebraic Number Theory*, Springer (1999), Chapter VII, §11.
-/

open IsDedekindDomain Module NumberField Rat TauCeti LocalFieldsRamification HeightOneSpectrum

open scoped AdicCompletionExtension Pointwise

variable {K₁ K₂ V : Type*} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] [Algebra K₁ K₂]
  [AddCommGroup V] [Module ℂ V] (v : HeightOneSpectrum (𝓞 ℚ)) {w₁ : HeightOneSpectrum (𝓞 K₁)}
  {w₂ : HeightOneSpectrum (𝓞 K₂)} [w₁.asIdeal.LiesOver v.asIdeal] [w₂.asIdeal.LiesOver w₁.asIdeal]
  [w₂.asIdeal.LiesOver v.asIdeal]

namespace IsDedekindDomain.HeightOneSpectrum

variable [IsGalois ℚ K₁] in
lemma restrictNormalHom_mem_stabilizer {σ : Gal(K₂/ℚ)}
    (hσ : σ ∈ MulAction.stabilizer Gal(K₂/ℚ) w₂.asIdeal) :
    AlgEquiv.restrictNormalHom K₁ σ ∈ MulAction.stabilizer Gal(K₁/ℚ) w₁.asIdeal := by
  have hmem (y : 𝓞 K₁) : y ∈ w₁.asIdeal ↔ algebraMap (𝓞 K₁) (𝓞 K₂) y ∈ w₂.asIdeal := by
    rw [Ideal.over_def w₂.asIdeal w₁.asIdeal, Ideal.mem_under]
  have hcomm (y : 𝓞 K₁) : algebraMap (𝓞 K₁) (𝓞 K₂) ((AlgEquiv.restrictNormalHom K₁ σ)⁻¹ • y) =
      σ⁻¹ • algebraMap (𝓞 K₁) (𝓞 K₂) y := by
    rw [← map_inv]
    exact algebraMap_restrictNormal_smul σ⁻¹ y
  rw [MulAction.mem_stabilizer_iff] at hσ ⊢
  ext y
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hmem, hmem, hcomm,
    ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hσ]

lemma isScalarTower_adicCompletion :
    IsScalarTower (v.adicCompletion ℚ) (w₁.adicCompletion K₁) (w₂.adicCompletion K₂) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [algebraMap_eq_completionAlgHom, algebraMap_eq_completionAlgHom,
      algebraMap_eq_completionAlgHom]
    exact (DFunLike.congr_fun (completionAlgHom_comp v w₁ w₂) x).symm

variable [IsGalois ℚ K₁] in
lemma restrictNormalHom_decompositionHom
    [IsScalarTower (v.adicCompletion ℚ) (w₁.adicCompletion K₁) (w₂.adicCompletion K₂)]
    (σ : MulAction.stabilizer Gal(K₂/ℚ) w₂.asIdeal) :
    AlgEquiv.restrictNormalHom (F := v.adicCompletion ℚ) (K₁ := w₂.adicCompletion K₂)
        (w₁.adicCompletion K₁) (decompositionHom v w₂ σ) =
      decompositionHom v w₁ ⟨AlgEquiv.restrictNormalHom K₁ (σ : Gal(K₂/ℚ)),
        restrictNormalHom_mem_stabilizer σ.2⟩ := by
  refine AlgEquiv.ext fun y ↦
    (algebraMap (w₁.adicCompletion K₁) (w₂.adicCompletion K₂)).injective ?_
  rw [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, AlgEquiv.restrictNormal_commutes]
  have hι : Continuous (algebraMap (w₁.adicCompletion K₁) (w₂.adicCompletion K₂)) := by
    rw [algebraMap_eq_completionAlgHom]
    exact continuous_completionAlgHom w₁ w₂
  have hιx (x : K₁) : algebraMap (w₁.adicCompletion K₁) (w₂.adicCompletion K₂)
      (algebraMap K₁ (w₁.adicCompletion K₁) x) =
        algebraMap K₂ (w₂.adicCompletion K₂) (algebraMap K₁ K₂ x) := by
    rw [algebraMap_eq_completionAlgHom, ← IsScalarTower.algebraMap_apply]
    exact (completionAlgHom w₁ w₂).commutes x
  refine congrFun ((denseRange_algebraMap K₁ w₁).equalizer
    (g := fun y ↦ decompositionHom v w₂ σ (algebraMap _ (w₂.adicCompletion K₂) y))
    (h := fun y ↦ algebraMap _ (w₂.adicCompletion K₂) (decompositionHom v w₁
      ⟨AlgEquiv.restrictNormalHom K₁ (σ : Gal(K₂/ℚ)), restrictNormalHom_mem_stabilizer σ.2⟩ y))
    ((continuous_decompositionHom v σ).comp hι) (hι.comp (continuous_decompositionHom v _))
    (funext fun x ↦ ?_)) y
  simp only [Function.comp_apply, hιx, decompositionHom_algebraMap]
  rw [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, AlgEquiv.restrictNormal_commutes]

end IsDedekindDomain.HeightOneSpectrum

namespace Representation

variable [IsGalois ℚ K₁] [IsGalois ℚ K₂] (ρ : Representation ℂ Gal(K₁/ℚ) V)

variable (w₁ w₂) in
lemma localRestriction_comp_restrictNormalHom
    [IsScalarTower (v.adicCompletion ℚ) (w₁.adicCompletion K₁) (w₂.adicCompletion K₂)] :
    localRestriction v w₂ (ρ.comp (AlgEquiv.restrictNormalHom K₁)) =
      (ρ.localRestriction v w₁).comp (AlgEquiv.restrictNormalHom (F := v.adicCompletion ℚ)
        (K₁ := w₂.adicCompletion K₂) (w₁.adicCompletion K₁)) := by
  refine MonoidHom.ext fun τ ↦ ?_
  rcases (decompositionEquiv v w₂).surjective τ with ⟨σ, rfl⟩
  simp only [localRestriction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Subgroup.coe_subtype, MulEquiv.symm_apply_apply]
  rw [coe_decompositionEquiv, restrictNormalHom_decompositionHom v σ,
    ← coe_decompositionEquiv, MulEquiv.symm_apply_apply]

variable [FiniteDimensional ℂ V]

/-- **The exponents of the Artin conductor do not depend on the Galois field** (LMFDB
`artin.conductor`): for number fields `K₁ ⊆ K₂` Galois over `ℚ` and a representation `ρ` of
`Gal(K₁/ℚ)` on a finite-dimensional complex vector space, the inflation of `ρ` to `Gal(K₂/ℚ)` has
the same exponent `f(ρ, p)` at every prime number `p`. -/
lemma artinConductorExponent_comp_restrictNormalHom (p : Nat.Primes) :
    artinConductorExponent (ρ.comp (AlgEquiv.restrictNormalHom (K₁ := K₂) K₁)) p =
      ρ.artinConductorExponent p := by
  rcases HeightOneSpectrum.exists_absNorm_eq p.prop with ⟨u, hu⟩
  rcases Ideal.nonempty_primesOver (S := 𝓞 K₁) u.asIdeal with ⟨Q₁, hQ₁, hQ₁u⟩
  rcases (⟨⟨Q₁, hQ₁, Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot Q₁⟩, rfl⟩ :
    ∃ x : HeightOneSpectrum (𝓞 K₁), x.asIdeal = Q₁) with ⟨x₁, rfl⟩
  rcases Ideal.nonempty_primesOver (S := 𝓞 K₂) x₁.asIdeal with ⟨Q₂, hQ₂, hQ₂x⟩
  rcases (⟨⟨Q₂, hQ₂, Ideal.ne_bot_of_liesOver_of_ne_bot x₁.ne_bot Q₂⟩, rfl⟩ :
    ∃ x : HeightOneSpectrum (𝓞 K₂), x.asIdeal = Q₂) with ⟨x₂, rfl⟩
  have _ : x₂.asIdeal.LiesOver u.asIdeal := .trans x₂.asIdeal x₁.asIdeal u.asIdeal
  have _ : x₁.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
    hu ▸ HeightOneSpectrum.liesOver_span_absNorm u x₁.asIdeal
  have _ : x₂.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
    hu ▸ HeightOneSpectrum.liesOver_span_absNorm u x₂.asIdeal
  have _ : IsScalarTower (u.adicCompletion ℚ) (x₁.adicCompletion K₁) (x₂.adicCompletion K₂) :=
    isScalarTower_adicCompletion u
  rw [artinConductorExponent_eq_localArtinConductorExponent u x₂ _ p,
    ρ.artinConductorExponent_eq_localArtinConductorExponent u x₁ p,
    ρ.localRestriction_comp_restrictNormalHom u x₁ x₂,
    localArtinConductorExponent_comp_restrictNormalHom]

/-- **The Artin conductor does not depend on the Galois field** (LMFDB `artin.conductor`): for
number fields `K₁ ⊆ K₂` Galois over `ℚ` and a representation `ρ` of `Gal(K₁/ℚ)` on a
finite-dimensional complex vector space, the inflation of `ρ` to `Gal(K₂/ℚ)` has the same
conductor. -/
lemma artinConductor_comp_restrictNormalHom :
    artinConductor (ρ.comp (AlgEquiv.restrictNormalHom (K₁ := K₂) K₁)) = ρ.artinConductor := by
  simp only [artinConductor, artinConductorExponent_comp_restrictNormalHom]

end Representation

namespace Representation.IsArtin

variable {ρ : Representation ℂ Gal(AlgebraicClosure ℚ/ℚ) V} (h : ρ.IsArtin)
  {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K] [IsGalois ℚ K]
  {ρ' : Representation ℂ Gal(K/ℚ) V}

/-- **The exponents of the Artin conductor of an Artin representation are well defined** (LMFDB
`artin.conductor`): for every finite Galois extension `K ⊆ ℚ̄` of `ℚ` and every representation
`ρ'` of `Gal(K/ℚ)` through which the Artin representation `ρ` factors, the exponent `f(ρ', p)` is
the exponent computed in the Artin field of `ρ`, whatever `K`. -/
lemma artinConductorExponent_eq_artinConductorExponent_galoisFactor
    (hρ' : ∀ σ, ρ' (AlgEquiv.restrictNormalHom K σ) = ρ σ) (p : Nat.Primes) :
    haveI : FiniteDimensional ℚ ρ.artinField := h.finiteDimensional
    haveI : NumberField ρ.artinField := ⟨⟩
    ρ'.artinConductorExponent p = h.galoisFactor.artinConductorExponent p := by
  have _ : FiniteDimensional ℚ ρ.artinField := h.finiteDimensional
  have _ : NumberField ρ.artinField := ⟨⟩
  have _ : IsGalois ℚ ρ.artinField := h.isGalois
  have _ : FiniteDimensional ℂ V := h.finiteDimensional_space
  have hle : ρ.artinField ≤ K := (h.artinField_le_iff K).mpr fun σ hσ ↦ by
    have hσ' : AlgEquiv.restrictNormalHom K σ = 1 := by
      rwa [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker]
    rw [MonoidHom.mem_ker, ← hρ', hσ', map_one]
  let _ : Algebra ρ.artinField K := (IntermediateField.inclusion hle).toAlgebra
  have hρ'' : ρ' = h.galoisFactor.comp (AlgEquiv.restrictNormalHom (K₁ := K) ρ.artinField) := by
    refine MonoidHom.ext fun σ ↦ ?_
    rcases AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) σ with ⟨σ', rfl⟩
    rw [hρ', MonoidHom.comp_apply, ← h.galoisFactor_restrictNormalHom σ']
    refine congrArg h.galoisFactor (AlgEquiv.ext fun x ↦ Subtype.ext ?_)
    exact (AlgEquiv.restrictNormal_commutes σ' ρ.artinField x).trans
      ((AlgEquiv.restrictNormal_commutes σ' K (algebraMap ρ.artinField K x)).symm.trans
        (congrArg (algebraMap K (AlgebraicClosure ℚ)) (AlgEquiv.restrictNormal_commutes
          (AlgEquiv.restrictNormalHom K σ') ρ.artinField x).symm))
  rw [hρ'', artinConductorExponent_comp_restrictNormalHom]

/-- **The conductor of an Artin representation is well defined** (LMFDB `artin.conductor`): for
every finite Galois extension `K ⊆ ℚ̄` of `ℚ` and every representation `ρ'` of `Gal(K/ℚ)` through
which the Artin representation `ρ` factors, the conductor of `ρ'` is the conductor computed in the
Artin field of `ρ`, whatever `K`. -/
lemma artinConductor_eq_artinConductor_galoisFactor
    (hρ' : ∀ σ, ρ' (AlgEquiv.restrictNormalHom K σ) = ρ σ) :
    haveI : FiniteDimensional ℚ ρ.artinField := h.finiteDimensional
    haveI : NumberField ρ.artinField := ⟨⟩
    ρ'.artinConductor = h.galoisFactor.artinConductor := by
  simp only [artinConductor, h.artinConductorExponent_eq_artinConductorExponent_galoisFactor hρ']

end Representation.IsArtin
