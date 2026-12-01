import LeanBridge.ForMathlib.NumberTheory.LocalField.GaloisSplittingModelWang
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.LocalField.Teichmuller
import TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Wang's theorem: `2` is not inert in a Galois extension of `ℚ` of degree `8`

Let `L` be a Galois extension of `ℚ` of degree `8` and `P` a prime of `𝓞 L` above `2`. Wang's
theorem, his counterexample to Grunwald's theorem, says that `P` does not have residue degree `8`
over `2`: the prime `2` is not inert in `L`.

The `2`-adic form of the theorem is
`IntermediateField.not_unramifiedExtension_le_adjoin_of_finrank_eq`: for a Galois extension
`E ⊆ ℚ̄₂` of `ℚ` of degree `8`, the field `ℚ₂ E` does not contain the unramified extension `K₈` of
`ℚ₂` of degree `8`. This file derives the form with primes through the completion `L_P` of `L` at
`P`. If `P` has residue degree `8`, the residue field of `L_P` has `2 ^ 8` elements (Tau Ceti's
`IsDedekindDomain.HeightOneSpectrum.natCard_residueField_adicCompletion_eq_pow_inertiaDeg`), so
`L_P` contains a primitive `255`-th root of unity `ζ` (Tau Ceti's Teichmüller lifts,
`TauCeti.exists_isPrimitiveRoot_natCard_residueField_sub_one`). Embed `L_P` in `ℚ̄₂` over the
completion of `ℚ` at `2`, identified with `ℚ₂` by Mathlib's `Padic.adicCompletionEquiv`, and let
`E` be the image of `L`. Every element of `L_P` is a sum of products `a x` with `a` in the
completion of `ℚ` and `x ∈ L` (Tau Ceti's
`IsDedekindDomain.HeightOneSpectrum.adicCompletionSemilocalHom_surjective`), so the image of `ζ`
lies in `ℚ₂ E`, and `K₈ = ℚ₂(ζ) ⊆ ℚ₂ E`, against the `2`-adic form.

## Main results

* `NumberField.inertiaDeg_ne_eight_of_finrank_eq_eight`: **Wang's theorem**: in a Galois extension
  of `ℚ` of degree `8`, no prime above `2` has residue degree `8`.

## References

* S. Wang, *A counter-example to Grunwald's theorem*, Annals of Mathematics 49 (1948), 1008–1009.
* E. Artin and J. Tate, *Class Field Theory*, Chapter X.
-/

open IntermediateField IsDedekindDomain NumberField Rat TauCeti HeightOneSpectrum

open scoped AdicCompletionExtension ValuativeRel

local notation "Ω" => AlgebraicClosure ℚ_[2]

/-- **Wang's theorem**: `2` is not inert in a Galois extension `L` of `ℚ` of degree `8`, that is,
no prime of `𝓞 L` above `2` has residue degree `8 = [L : ℚ]`. Otherwise the completion of `L` at
that prime would contain a primitive `255`-th root of unity, and the image of `L` in `ℚ̄₂` would
contradict `IntermediateField.not_unramifiedExtension_le_adjoin_of_finrank_eq`. -/
lemma NumberField.inertiaDeg_ne_eight_of_finrank_eq_eight {L : Type*} [Field L] [NumberField L]
    [IsGalois ℚ L] (hL : Module.finrank ℚ L = 8) (P : Ideal (𝓞 L)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(2 : ℤ)})] : P.inertiaDeg ℤ ≠ 8 := by
  intro h8
  set v : HeightOneSpectrum ℤ := (primesEquiv (R := ℤ)).symm ⟨2, Nat.prime_two⟩
  have hgen : natGenerator v = 2 :=
    congrArg Subtype.val ((primesEquiv (R := ℤ)).apply_symm_apply _)
  have hv : v.asIdeal = Ideal.span {2} := by
    have h : Ideal.span {(natGenerator v : ℤ)} = v.asIdeal.map (IsIntegralClosure.intEquiv ℤ) :=
      span_natGenerator v
    have he : IsIntegralClosure.intEquiv ℤ = RingEquiv.refl ℤ :=
      RingEquiv.toRingHom_injective (Subsingleton.elim _ _)
    rw [hgen, he] at h
    exact (Ideal.map_id v.asIdeal).symm.trans (h.symm.trans (by norm_num))
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, ‹_›, Ideal.ne_bot_of_liesOver_of_ne_bot
    (Ideal.span_singleton_eq_bot.not.mpr two_ne_zero : Ideal.span {(2 : ℤ)} ≠ ⊥) P⟩
  have : w.asIdeal.LiesOver v.asIdeal := by
    rw [hv]
    infer_instance
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  have hcardv : Nat.card 𝓀[v.adicCompletion ℚ] = 2 := by
    rw [natCard_residueField_adicCompletion_eq_absNorm, hv, Ideal.absNorm_span_singleton,
      Algebra.norm_self]
    rfl
  have hcard : Nat.card 𝓀[w.adicCompletion L] = 2 ^ 8 := by
    rw [natCard_residueField_adicCompletion_eq_pow_inertiaDeg (K := ℚ) (L := L) v w, hcardv, ← h8]
  rcases exists_isPrimitiveRoot_natCard_residueField_sub_one (w.adicCompletion L) with ⟨ζ, hζ⟩
  rw [hcard] at hζ
  let e : v.adicCompletion ℚ →+* ℚ_[2] :=
    (RingEquivClass.toRingEquiv (Padic.adicCompletionEquiv ℤ ⟨2, Nat.prime_two⟩)).symm
  let _ : Algebra (v.adicCompletion ℚ) Ω := ((algebraMap ℚ_[2] Ω).comp e).toAlgebra
  let φ : w.adicCompletion L →ₐ[v.adicCompletion ℚ] Ω := IsAlgClosed.lift
  let ι : L →ₐ[ℚ] Ω := (φ.toRingHom.comp (algebraMap L (w.adicCompletion L))).toRatAlgHom
  have : Normal ℚ ι.fieldRange := Normal.of_algEquiv (AlgEquiv.ofInjectiveField ι)
  have hfin : Module.finrank ℚ ι.fieldRange = 8 :=
    (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finrank_eq.symm.trans hL
  have hmem : ∀ t, φ (v.adicCompletionSemilocalHom ℚ (𝓞 L) L t ⟨w, ‹_›⟩) ∈
      adjoin ℚ_[2] (ι.fieldRange : Set Ω) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a y =>
      rw [adicCompletionSemilocalHom_tmul, map_mul, AlgHom.commutes]
      exact mul_mem (IntermediateField.algebraMap_mem _ (e a))
        (subset_adjoin _ _ (AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩))
    | add s t hs ht =>
      rw [map_add, Pi.add_apply, map_add]
      exact add_mem hs ht
  classical
  rcases v.adicCompletionSemilocalHom_surjective (K := ℚ) (B := 𝓞 L) (L := L)
    (Pi.single ⟨w, ‹_›⟩ ζ) with ⟨t, ht⟩
  have hζΩ : IsPrimitiveRoot (φ ζ) (Nat.card 𝓀[ℚ_[2]] ^ 8 - 1) := by
    rw [Padic.natCard_residueField]
    exact hζ.map_of_injective φ.injective
  refine ι.fieldRange.not_unramifiedExtension_le_adjoin_of_finrank_eq hfin ?_
  rw [unramifiedExtension_eq_adjoin_simple (by norm_num) hζΩ, adjoin_simple_le_iff]
  simpa [ht] using hmem t
