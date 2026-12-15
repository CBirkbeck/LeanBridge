import LeanBridge.ForMathlib.LinearAlgebra.Lattice.DiscriminantForm
import LeanBridge.ForMathlib.LinearAlgebra.Lattice.DiscriminantGaussSum
import TauCeti.NumberTheory.IntegralLattice.Localization.Discriminant.Classification

/-!
# The discriminant form and the signature determine the genus of an even lattice

Nikulin's theorem for even lattices: two nondegenerate even integral lattices with the same
signature and isometric discriminant quadratic forms lie in the same genus. With the genus
invariance of the discriminant form (Tau Ceti's
`TauCeti.IntegralLattice.SameGenus.nonempty_isometry_discriminantQuadraticModule`), two
nondegenerate even lattices lie in the same genus exactly when they have the same signature and
isometric discriminant forms, either Tau Ceti's half-norm forms with values in `ℚ / ℤ` or the
LMFDB's torsion quadratic forms `Q_L : L^∨ / L → ℚ / 2ℤ` (LMFDB `lattice.discriminant_group`).

Tau Ceti reduces the genus to the signature, the discriminant bilinear form and the localization at
`2`. For an even lattice, `DiscriminantGaussSum.lean` reads the localization at `2` off the
signature, the order and the torsion of the discriminant group and the Gauss sums of the
discriminant quadratic form, and an isometry of the discriminant quadratic forms preserves all of
these. `DiscriminantGenusBilinear.lean` proves the stronger theorem that the signature, the parity
and the discriminant bilinear form determine the genus, for odd lattices too.

## Main results

* `TauCeti.IntegralLattice.sameGenus_of_isometry_discriminantQuadraticModule` (LMFDB
  `lattice.discriminant_group`): two nondegenerate even lattices with the same signature and
  isometric discriminant quadratic forms lie in the same genus.
* `TauCeti.IntegralLattice.sameGenus_iff_nonempty_isometry_discriminantQuadraticModule` (LMFDB
  `lattice.discriminant_group`): the equivalence, with Tau Ceti's discriminant quadratic forms.
* `TauCeti.IntegralLattice.sameGenus_iff_exists_torsionQuadraticForm_apply_eq` (LMFDB
  `lattice.discriminant_group`): the equivalence, with the torsion quadratic forms
  `Q_L : L^∨ / L → ℚ / 2ℤ`.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, Math. USSR Izv.
  14 (1980), 103–167, Corollary 1.9.4.
-/

open LeanBridge IntegralLattice

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {L : IntegralLattice V} {M : IntegralLattice W} [L.IsNondegenerate] [M.IsNondegenerate]

/-- **Nikulin's theorem for even lattices** (LMFDB `lattice.discriminant_group`; Nikulin, Corollary
1.9.4): two nondegenerate even lattices with the same signature and isometric discriminant quadratic
forms lie in the same genus. -/
lemma sameGenus_of_isometry_discriminantQuadraticModule (hL : L.IsEven) (hM : M.IsEven)
    (hsig : L.signature = M.signature)
    (f : FiniteQuadraticModule.Isometry (L.discriminantQuadraticModule hL)
      (M.discriminantQuadraticModule hM)) : L.SameGenus M :=
  sameGenus_iff_nonempty_isometry_and_localIntegralForm_two_equivalent.mpr
    ⟨hsig, ⟨f.toFiniteBilinearModule⟩,
      localIntegralForm_two_equivalent_of_scaledGaussSum_eq hL hM hsig
        (Nat.card_congr f.toLinearEquiv.toEquiv)
        (fun _ ↦ Nat.card_congr (f.toLinearEquiv.toAddEquiv.torsionByCongr _).toEquiv)
        fun m ↦ (f.restrictPrimaryComponent 2).scaledGaussSum_eq (2 ^ m)⟩

/-- **Nikulin's theorem for even lattices**, as an equivalence (LMFDB `lattice.discriminant_group`;
Nikulin, Corollary 1.9.4): two nondegenerate even lattices lie in the same genus exactly when they
have the same signature and isometric discriminant quadratic forms. -/
lemma sameGenus_iff_nonempty_isometry_discriminantQuadraticModule (hL : L.IsEven) (hM : M.IsEven) :
    L.SameGenus M ↔ L.signature = M.signature ∧ Nonempty (FiniteQuadraticModule.Isometry
      (L.discriminantQuadraticModule hL) (M.discriminantQuadraticModule hM)) :=
  ⟨fun h ↦ ⟨h.signature_eq, h.nonempty_isometry_discriminantQuadraticModule hL⟩,
    fun ⟨hsig, ⟨f⟩⟩ ↦ sameGenus_of_isometry_discriminantQuadraticModule hL hM hsig f⟩

/-- **Nikulin's theorem for even lattices** with the torsion quadratic forms
`Q_L : L^∨ / L → ℚ / 2ℤ`, `u + L ↦ B(u, u) + 2ℤ` (LMFDB `lattice.discriminant_group`; Nikulin,
Corollary 1.9.4): two nondegenerate even lattices lie in the same genus exactly when they have the
same signature and an isomorphism of their discriminant groups carries one torsion quadratic form to
the other. -/
lemma sameGenus_iff_exists_torsionQuadraticForm_apply_eq (hL : L.IsEven) (hM : M.IsEven) :
    L.SameGenus M ↔ L.signature = M.signature ∧ ∃ e : L.DiscriminantGroup ≃+ M.DiscriminantGroup,
      ∀ x, M.torsionQuadraticForm hM (e x) = L.torsionQuadraticForm hL x := by
  rw [sameGenus_iff_nonempty_isometry_discriminantQuadraticModule hL hM]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨f⟩
    refine ⟨f.toLinearEquiv.toAddEquiv, fun x ↦ ?_⟩
    rw [torsionQuadraticForm, torsionQuadraticForm, LinearMap.compQuadraticMap_apply,
      LinearMap.compQuadraticMap_apply]
    exact congrArg _ (f.map_app x)
  · rintro ⟨e, he⟩
    have hq (x : L.DiscriminantGroup) :
        M.discriminantQuadraticMap hM (e x) = L.discriminantQuadraticMap hL x := by
      have hx : M.torsionQuadraticForm hM (e x) = L.torsionQuadraticForm hL x := he x
      rw [torsionQuadraticForm, torsionQuadraticForm, LinearMap.compQuadraticMap_apply,
        LinearMap.compQuadraticMap_apply, LinearEquiv.coe_toLinearMap,
        AddEquiv.coe_toIntLinearEquiv] at hx
      exact (AddCircle.equivAddCircle 1 2 one_ne_zero two_ne_zero).injective hx
    exact ⟨{ e.toIntLinearEquiv with map_app' := hq }⟩

end TauCeti.IntegralLattice
