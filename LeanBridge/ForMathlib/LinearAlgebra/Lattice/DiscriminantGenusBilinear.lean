import LeanBridge.ForMathlib.LinearAlgebra.Lattice.DiscriminantGaussSum
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Dual.Scaling
import TauCeti.LinearAlgebra.IntegralLattice.Milgram
import TauCeti.NumberTheory.IntegralLattice.Localization.Discriminant.Classification
import TauCeti.NumberTheory.IntegralLattice.Localization.Operations

/-!
# The signature, the parity and the discriminant bilinear form determine the genus of a lattice

Nikulin's theorem: two nondegenerate integral lattices, odd or even, lie in the same genus exactly
when they have the same signature, the same parity and isometric discriminant bilinear forms
`B_L : L^∨ / L × L^∨ / L → ℚ / ℤ` (LMFDB `lattice.discriminant_group`). The parity has to be given:
`ℤ⁸` and `E₈` are unimodular of signature `(8, 0)`, the first odd and the second even. For even
lattices the discriminant quadratic form may take the place of the bilinear form
(`DiscriminantGenus.lean`).

Tau Ceti reduces the genus to the signature, the discriminant bilinear form and the localization at
`2`. By `DiscriminantGaussSum.lean` the localization at `2` of an even lattice is determined by its
signature, the order and the torsion of its discriminant group `A` and the Gauss sums `S₂(2 ^ m)`.
Here `S(n)` is the sum of `e(n q(x))` over `A`, for the half-norm `q`, and `S₂(n)` is the same sum
over the `2`-primary part of `A`. Let `N` be the order of `A`, and let `c` and `d` be natural
numbers with `c + d ≡ 1` modulo `N` that act as zero on the part of `A` of odd order and on its
`2`-primary part respectively.

* The map `x ↦ c x` from `A` onto its `2`-primary part shows that `S₂(n)` is the product of
  `S(n c²)` and a factor that depends only on `N`.
* The map `(x, y) ↦ c x + d y` from `A × A` onto `A` shows that `S(c²) S(d²) = N S(1)`. Milgram's
  formula computes `S(1)`, which is not zero, from `N` and the signature. So `S(d²)`, where `d` may
  be taken even, determines `S(c²)` and with it `S₂(1)`.

If `L` is even, then `S(2n)` is the sum of `e(n B_L(x, x))` over `L^∨ / L`. So `B_L` determines `S`
at every even number, and hence every `S₂(2 ^ m)`. If `L` is odd, the same is done for the even
lattice `2L`, that is `L` with the form `2B`, whose localization at `2` determines that of `L`. Its
discriminant group is `½L^∨ / L`, with the half-norm `q(x) = B(x, x)` modulo `1`, and `x ↦ 2x` maps
it onto `L^∨ / L` with `4 q(x) = B_L(2x, 2x)`. So `B_L` and the rank determine its order, its
torsion and `S` at every multiple of `4`, and hence `S₂(2 ^ m)` for `m ≠ 1`. The remaining sum
`S₂(2)` is zero: if `B(l, l)` is odd, then the translation `x ↦ x + l / 2` changes the sign of every
term.

## Main results

* `LeanBridge.IntegralLattice.sameGenus_of_isometry_discriminantBilinearModule` (LMFDB
  `lattice.discriminant_group`): two nondegenerate lattices with the same signature, the same parity
  and isometric discriminant bilinear forms lie in the same genus.
* `LeanBridge.IntegralLattice.sameGenus_iff_nonempty_isometry_discriminantBilinearModule` (LMFDB
  `lattice.discriminant_group`): the equivalence.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, Math. USSR Izv.
  14 (1980), 103–167, Corollary 1.16.3.
-/

open AddSubgroup TauCeti IntegralLattice FiniteQuadraticModule

open LinearMap (BilinForm)

namespace LeanBridge.IntegralLattice

variable {A B : FiniteQuadraticModule} {c d : ℕ} (n : ℕ) {V W : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] {L : IntegralLattice V} {M : IntegralLattice W}
  (h2L : ((2 : ℤ) • L).IsEven)

/-- The sum of `g ∘ ψ` over a finite group `G`, for a surjective homomorphism `ψ : G → H`, is
`#G / #H` times the sum of `g` over `H`. -/
private lemma natCard_mul_finsum_comp {G H : Type*} [AddCommGroup G] [Finite G] [AddCommGroup H]
    [Finite H] {ψ : G →+ H} (hψ : Function.Surjective ψ) (g : H → ℂ) :
    Nat.card H * ∑ᶠ x, g (ψ x) = Nat.card G * ∑ᶠ y, g y := by
  rcases nonempty_fintype G with ⟨_⟩
  rcases nonempty_fintype H with ⟨_⟩
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ψ.sum_comp_of_surjective hψ,
    ← card_ker_mul_card_of_surjective hψ, nsmul_eq_mul]
  push_cast
  ring1

/-- For `N = 2 ^ K u` with `u` odd there are natural numbers `c` and `d` with `u ∣ c`, `2 ^ K ∣ 2 d`
and `c + 2 d ≡ 1` modulo `N`. -/
private lemma exists_add_two_mul_modEq_one {N : ℕ} (hN : N ≠ 0) :
    ∃ c d : ℕ, ordCompl[2] N ∣ c ∧ ordProj[2] N ∣ 2 * d ∧ c + 2 * d ≡ 1 [MOD N] := by
  have h : (2 ^ (N.factorization 2 + 1)).Coprime (ordCompl[2] N) :=
    (Nat.coprime_ordCompl Nat.prime_two hN).pow_left _
  have hN' : N ∣ 2 ^ (N.factorization 2 + 1) * ordCompl[2] N :=
    (N.ordProj_mul_ordCompl_eq_self 2).symm.dvd.trans <|
      mul_dvd_mul_right (pow_dvd_pow 2 (Nat.le_succ _)) _
  rcases Nat.chineseRemainder h 1 0 with ⟨c, hc, hc'⟩
  rcases Nat.chineseRemainder h 0 1 with ⟨e, he, he'⟩
  have he2 : 2 ^ (N.factorization 2 + 1) ∣ e := Nat.modEq_zero_iff_dvd.mp he
  rcases (dvd_pow_self 2 (Nat.succ_ne_zero _)).trans he2 with ⟨d, rfl⟩
  exact ⟨c, d, Nat.modEq_zero_iff_dvd.mp hc', (pow_dvd_pow 2 (Nat.le_succ _)).trans he2,
    ((Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨hc.add he, hc'.add he'⟩).of_dvd hN'⟩

/-- **The Gauss sum as a product**: if `c` and `d` act on `A` as zero on the part of odd order and
on the `2`-primary part respectively and `c + d` acts as `1`, then `(x, y) ↦ c x + d y` maps `A × A`
onto `A` and carries `q` to `c² q(x) + d² q(y)`, so that `S(c²) S(d²) = #A S(1)` for the Gauss sums
`S(n) = Σ_x e(n q(x))`. -/
private lemma scaledGaussSum_sq_mul_scaledGaussSum_sq (hc : ordCompl[2] (Nat.card A) ∣ c)
    (hd : ordProj[2] (Nat.card A) ∣ d) (h1 : c + d ≡ 1 [MOD Nat.card A]) :
    A.scaledGaussSum (c ^ 2) * A.scaledGaussSum (d ^ 2) = Nat.card A * A.gaussSum := by
  have hq (x y : A) :
      A.quadratic (c • x + d • y) = c ^ 2 • A.quadratic x + d ^ 2 • A.quadratic y := by
    have hdc : (d * c) • x = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp <| (addOrderOf_dvd_natCard x).trans <|
        (Nat.ordProj_mul_ordCompl_eq_self _ 2).symm.dvd.trans (mul_dvd_mul hd hc)
    rw [QuadraticMap.map_add A.quadratic, A.polar_eq_pairing, map_nsmul (A.pairing (c • x)),
      ← A.pairing_nsmul_left, smul_smul, hdc, A.pairing_zero_left, add_zero,
      A.quadratic.map_smul_of_tower, A.quadratic.map_smul_of_tower, sq, sq]
  have hS : A.scaledGaussSum (c ^ 2) * A.scaledGaussSum (d ^ 2) =
      ∑ᶠ x : A × A, expCircle (A.quadratic (c • x.1 + d • x.2)) := by
    rcases nonempty_fintype A with ⟨_⟩
    simp [scaledGaussSum_eq_sum, Finset.sum_mul_sum, finsum_eq_sum_of_fintype,
      Fintype.sum_prod_type, hq, AddChar.map_add_eq_mul]
  have hψ : Function.Surjective ((nsmulAddMonoidHom c : A →+ A).coprod (nsmulAddMonoidHom d)) :=
    fun x ↦ ⟨(x, x), (add_nsmul x c d).symm.trans <|
      (nsmul_eq_nsmul_of_modEq h1 card_nsmul_eq_zero').trans (one_nsmul x)⟩
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card A : ℂ) ≠ 0) ?_
  rw [hS, ← mul_assoc, ← Nat.cast_mul, ← Nat.card_prod]
  exact natCard_mul_finsum_comp hψ fun x ↦ expCircle (A.quadratic x)

/-- **The Gauss sums over the `2`-primary part**: if `c` and `d` act on `A` as zero on the part of
odd order and on the `2`-primary part `A₂` respectively and `c + d` acts as `1`, then `x ↦ c x` maps
`A` onto `A₂`, so that `#A₂ S(n c²) = #A S₂(n)` for the Gauss sums `S(n) = Σ_x e(n q(x))` over `A`
and `S₂(n)` over `A₂`. -/
private lemma natCard_primaryComponent_mul_scaledGaussSum (hc : ordCompl[2] (Nat.card A) ∣ c)
    (hd : ordProj[2] (Nat.card A) ∣ d) (h1 : c + d ≡ 1 [MOD Nat.card A]) :
    Nat.card (A.primaryComponent 2) * A.scaledGaussSum (n * c ^ 2) =
      Nat.card A * (A.primaryComponent 2).scaledGaussSum n := by
  have hcA (x : A) : c • x ∈ AddCommGroup.primaryComponent A 2 := by
    rcases hc with ⟨t, rfl⟩
    refine AddCommGroup.mem_primaryComponent.mpr ⟨(Nat.card A).factorization 2, ?_⟩
    rw [smul_smul, ← mul_assoc, Nat.ordProj_mul_ordCompl_eq_self, mul_smul, card_nsmul_eq_zero']
  have hcx (x : A) (hx : x ∈ AddCommGroup.primaryComponent A 2) : c • x = x := by
    have hdx : d • x = 0 := by
      rcases hd with ⟨t, rfl⟩
      rw [mul_comm, mul_smul, AddCommMonoid.pow_nsmul_eq_zero_of_mem_primaryComponent
        (Nat.coprime_ordCompl Nat.prime_two Nat.card_pos.ne')
        (by rw [Nat.ordProj_mul_ordCompl_eq_self, card_nsmul_eq_zero']) hx, smul_zero]
    simpa [add_nsmul, hdx] using nsmul_eq_nsmul_of_modEq h1 (card_nsmul_eq_zero' (x := x))
  have hψ : Function.Surjective ((nsmulAddMonoidHom c : A →+ A).codRestrict _ hcA) :=
    fun y ↦ ⟨y, Subtype.ext (hcx y y.2)⟩
  refine (congrArg _ (finsum_congr fun x ↦ ?_)).trans
    (natCard_mul_finsum_comp hψ fun y ↦ expCircle (n • A.quadratic y))
  rw [mul_smul, sq, ← A.quadratic.map_smul_of_tower]
  rfl

variable {n} in
/-- **The Gauss sums over the `2`-primary parts** of two finite quadratic modules `A` and `B` of the
same order, the first nondegenerate: if the Gauss sums over the whole of `A` and `B` agree at `1`
and at the multiples of a divisor `k` of `4`, then so do those over the `2`-primary parts. -/
private lemma scaledGaussSum_primaryComponent_eq (hA : A.IsNondegenerate)
    (hcard : Nat.card A = Nat.card B) (h1 : A.gaussSum = B.gaussSum) {k : ℕ} (hk : k ∣ 4)
    (h : ∀ n, k ∣ n → A.scaledGaussSum n = B.scaledGaussSum n) (hn : n = 1 ∨ k ∣ n) :
    (A.primaryComponent 2).scaledGaussSum n = (B.primaryComponent 2).scaledGaussSum n := by
  rcases exists_add_two_mul_modEq_one (Nat.card_pos (α := A)).ne' with ⟨c, d, hc, hd, hcd⟩
  have hA0 : (Nat.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcard2 : Nat.card (A.primaryComponent 2) = Nat.card (B.primaryComponent 2) :=
    AddCommGroup.natCard_primaryComponent_eq_of_natCard_eq hcard 2
  have hS : A.scaledGaussSum (n * c ^ 2) = B.scaledGaussSum (n * c ^ 2) := by
    rcases hn with rfl | hn
    · have hA1 : A.gaussSum ≠ 0 := norm_ne_zero_iff.mp <|
        hA.norm_gaussSum.trans_ne (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Nat.card_pos))
      have hSA :
          A.scaledGaussSum (c ^ 2) * A.scaledGaussSum ((2 * d) ^ 2) = Nat.card A * A.gaussSum :=
        scaledGaussSum_sq_mul_scaledGaussSum_sq hc hd hcd
      have hSB :
          B.scaledGaussSum (c ^ 2) * B.scaledGaussSum ((2 * d) ^ 2) = Nat.card B * B.gaussSum :=
        scaledGaussSum_sq_mul_scaledGaussSum_sq (hcard ▸ hc) (hcard ▸ hd) (hcard ▸ hcd)
      refine mul_right_cancel₀ (right_ne_zero_of_mul (hSA.trans_ne (mul_ne_zero hA0 hA1))) ?_
      rw [one_mul, hSA, h1, hcard, ← hSB, h _ (hk.trans ⟨d ^ 2, mul_pow 2 d 2⟩)]
    · exact h _ (hn.mul_right _)
  refine mul_left_cancel₀ hA0 ?_
  rw [← natCard_primaryComponent_mul_scaledGaussSum n hc hd hcd, hS, hcard2, hcard,
    natCard_primaryComponent_mul_scaledGaussSum n (hcard ▸ hc) (hcard ▸ hd) (hcard ▸ hcd)]

variable {n} in
/-- **A Gauss sum vanishes by translation**: if `n h = 0` but `n q(h) ≠ 0`, then the translation by
`h` multiplies every term of `Σ_x e(n q(x))` by `e(n q(h)) ≠ 1`. -/
private lemma scaledGaussSum_eq_zero_of_nsmul_eq_zero {h : A} (h0 : n • h = 0)
    (hq : n • A.quadratic h ≠ 0) : A.scaledGaussSum n = 0 := by
  have hS : expCircle (n • A.quadratic h) * A.scaledGaussSum n = A.scaledGaussSum n := by
    rcases nonempty_fintype A with ⟨_⟩
    rw [scaledGaussSum_eq_sum, Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.addRight h) _ _ fun x ↦ by
      rw [Equiv.coe_addRight, QuadraticMap.map_add A.quadratic, A.polar_eq_pairing, smul_add,
        smul_add, ← map_nsmul (A.pairing x), h0, map_zero, add_zero, add_comm,
        AddChar.map_add_eq_mul]
  by_contra hne
  exact hq (expCircle_eq_one_iff.mp ((mul_eq_right₀ hne).mp hS))

/-- `S(2n) = Σ_x e(n b(x, x))` for the Gauss sums `S(n) = Σ_x e(n q(x))` of a finite quadratic
module with bilinear form `b`. -/
private lemma scaledGaussSum_two_mul :
    A.scaledGaussSum (2 * n) = ∑ᶠ x : A, expCircle (n • A.pairing x x) :=
  finsum_congr fun x ↦ by rw [mul_comm, mul_smul, ← QuadraticMap.polar_self, A.polar_eq_pairing]

variable (L) in
/-- The homomorphism `x ↦ 2x` from the discriminant group `½L^∨ / L` of the lattice `2L` to the
discriminant group `L^∨ / L` of `L`. -/
private noncomputable def doublingHom : ((2 : ℤ) • L).DiscriminantGroup →+ L.DiscriminantGroup :=
  (Submodule.mapQ _ _ (L.dualCarrierScaleEquiv two_ne_zero).toLinearMap fun x hx ↦ by
    rw [Submodule.mem_comap, mem_carrierInDual_iff, LinearEquiv.coe_toLinearMap,
      coe_dualCarrierScaleEquiv_apply, Int.cast_smul_eq_zsmul]
    exact L.carrier.smul_mem 2 ((mem_carrierInDual_iff _ _).mp hx)).toAddMonoidHom

/-- The homomorphism `x ↦ 2x` from `½L^∨ / L` to `L^∨ / L` on representatives. -/
private lemma doublingHom_mk (x : ((2 : ℤ) • L).dualCarrier) :
    doublingHom L (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (L.dualCarrierScaleEquiv two_ne_zero x) :=
  rfl

/-- The homomorphism `x ↦ 2x` from `½L^∨ / L` to `L^∨ / L` is surjective. -/
private lemma doublingHom_surjective : Function.Surjective (doublingHom L) := fun y ↦ by
  rcases Submodule.Quotient.mk_surjective _ y with ⟨y, rfl⟩
  exact ⟨Submodule.Quotient.mk ((L.dualCarrierScaleEquiv two_ne_zero).symm y),
    congrArg _ (LinearEquiv.apply_symm_apply _ y)⟩

/-- The class of `2x` in `L^∨ / L` is killed by `n` exactly when that of `x` in `½L^∨ / L` is killed
by `2n`. -/
private lemma nsmul_doublingHom_eq_zero_iff (x : ((2 : ℤ) • L).DiscriminantGroup) :
    n • doublingHom L x = 0 ↔ (2 * n) • x = 0 := by
  rcases Submodule.Quotient.mk_surjective _ x with ⟨x, rfl⟩
  rw [doublingHom_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    discriminantGroup_mk_eq_zero_iff, discriminantGroup_mk_eq_zero_iff, Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower, coe_dualCarrierScaleEquiv_apply, Int.cast_smul_eq_zsmul, mul_comm,
    mul_smul, ofNat_zsmul]
  rfl

/-- `#(L^∨ / L) #(½L^∨ / L)[2n] = #(½L^∨ / L) #(L^∨ / L)[n]` for the numbers of torsion elements. -/
private lemma natCard_mul_natCard_torsionBy :
    Nat.card L.DiscriminantGroup * Nat.card ((2 : ℤ) • L).DiscriminantGroup[(2 * n : ℕ)] =
      Nat.card ((2 : ℤ) • L).DiscriminantGroup * Nat.card L.DiscriminantGroup[n] := by
  have h : ((2 : ℤ) • L).DiscriminantGroup[(2 * n : ℕ)] =
      L.DiscriminantGroup[n].comap (doublingHom L) := by
    ext x
    rw [mem_comap, torsionBy.nsmul_iff, torsionBy.nsmul_iff, nsmul_doublingHom_eq_zero_iff]
  have hcard : Nat.card (L.DiscriminantGroup[n].comap (doublingHom L)) =
      Nat.card L.DiscriminantGroup[n] * Nat.card (doublingHom L).ker :=
    (doublingHom L).natCard_preimage_of_surjective doublingHom_surjective _
  rw [h, hcard, ← card_ker_mul_card_of_surjective doublingHom_surjective]
  ring1

/-- The half-norm of the lattice `2L` on `½L^∨ / L` is `q(x) = B(x, x)` modulo `1`. -/
private lemma discriminantQuadraticMap_two_smul_mk (x : ((2 : ℤ) • L).dualCarrier) :
    ((2 : ℤ) • L).discriminantQuadraticMap h2L (Submodule.Quotient.mk x) =
      (L.form x x : AddCircle (1 : ℚ)) := by
  rw [discriminantQuadraticMap_mk, smul_form, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, Int.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]

/-- `4 q(x) = B_L(2x, 2x)` for the half-norm `q` of `½L^∨ / L` and the discriminant bilinear form
`B_L` of `L^∨ / L`. -/
private lemma four_nsmul_discriminantQuadraticMap (x : ((2 : ℤ) • L).DiscriminantGroup) :
    4 • ((2 : ℤ) • L).discriminantQuadraticMap h2L x =
      L.discriminantPairing (doublingHom L x) (doublingHom L x) := by
  rcases Submodule.Quotient.mk_surjective _ x with ⟨x, rfl⟩
  rw [doublingHom_mk, discriminantQuadraticMap_two_smul_mk, discriminantPairing_mk,
    ← AddCircle.coe_nsmul, coe_dualCarrierScaleEquiv_apply, BilinForm.smul_left,
    BilinForm.smul_right, nsmul_eq_mul, ← mul_assoc]
  norm_num

variable [L.IsNondegenerate] in
/-- `#(L^∨ / L) S(4n) = #(½L^∨ / L) Σ_x e(n B_L(x, x))`, the sum over `L^∨ / L`, for the Gauss sums
`S(n) = Σ_x e(n q(x))` of the half-norm `q` over `½L^∨ / L`. -/
private lemma natCard_mul_scaledGaussSum_four_mul : Nat.card L.DiscriminantGroup *
    (((2 : ℤ) • L).discriminantQuadraticModule h2L).scaledGaussSum (4 * n) =
      Nat.card ((2 : ℤ) • L).DiscriminantGroup *
        ∑ᶠ x, expCircle (n • L.discriminantPairing x x) := by
  refine (congrArg _ (finsum_congr fun x ↦ ?_)).trans
    (natCard_mul_finsum_comp doublingHom_surjective fun y ↦
      expCircle (n • L.discriminantPairing y y))
  rw [mul_comm, mul_smul]
  exact congrArg (fun t ↦ expCircle (n • t)) (four_nsmul_discriminantQuadraticMap h2L x)

variable [L.IsNondegenerate] in
/-- **The Gauss sum at `2` of an odd lattice**: if `L` is odd, then the sum `Σ_x e(2 q(x))` of the
half-norm `q(x) = B(x, x)` over the `2`-primary part of `½L^∨ / L` vanishes, as the translation by
`l / 2` changes the sign of every term for `l` in `L` with `B(l, l)` odd. -/
private lemma scaledGaussSum_primaryComponent_two_eq_zero (hL : ¬L.IsEven) :
    ((((2 : ℤ) • L).discriminantQuadraticModule h2L).primaryComponent 2).scaledGaussSum 2 = 0 := by
  rcases not_forall.mp hL with ⟨l, hl⟩
  let h : ((2 : ℤ) • L).dualCarrier :=
    (L.dualCarrierScaleEquiv two_ne_zero).symm ⟨l, L.le_dualCarrier l.2⟩
  have h0 : 2 • (Submodule.Quotient.mk h : ((2 : ℤ) • L).DiscriminantGroup) = 0 := by
    refine (nsmul_doublingHom_eq_zero_iff 1 _).mp ?_
    rw [one_smul, doublingHom_mk, LinearEquiv.apply_symm_apply, discriminantGroup_mk_eq_zero_iff]
    exact l.2
  refine scaledGaussSum_eq_zero_of_nsmul_eq_zero
    (h := ⟨Submodule.Quotient.mk h, AddCommGroup.mem_primaryComponent.mpr ⟨1, h0⟩⟩)
    (Subtype.ext h0) fun hq ↦ hl ((L.even_integralNorm_iff l).mpr ?_)
  have hq' : ((2 • L.form h h : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    rw [AddCircle.coe_nsmul, ← discriminantQuadraticMap_two_smul_mk h2L]
    exact hq
  rcases (AddCircle.coe_eq_zero_iff 1).mp hq' with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [coe_dualCarrierScaleEquiv_symm_apply, BilinForm.smul_left, BilinForm.smul_right, ← norm_apply,
    zsmul_one, nsmul_eq_mul] at hn
  push_cast at hn
  linear_combination -2 * hn

variable [L.IsNondegenerate] [M.IsNondegenerate] in
/-- **Milgram's formula** determines the Gauss sum of the discriminant form of a nondegenerate even
lattice from its signature and the order of its discriminant group. -/
private lemma gaussSum_discriminantQuadraticModule_eq (hL : L.IsEven) (hM : M.IsEven)
    (hsig : L.signature = M.signature)
    (hcard : Nat.card L.DiscriminantGroup = Nat.card M.DiscriminantGroup) :
    (L.discriminantQuadraticModule hL).gaussSum = (M.discriminantQuadraticModule hM).gaussSum := by
  have hcard' :
      Nat.card (L.discriminantQuadraticModule hL) = Nat.card (M.discriminantQuadraticModule hM) :=
    hcard
  have hpos : L.sigPos = M.sigPos := congrArg (·.1) hsig
  have hneg : L.sigNeg = M.sigNeg := congrArg (·.2.2) hsig
  rw [(L.isNondegenerate_discriminantQuadraticModule hL).gaussSum_eq,
    (M.isNondegenerate_discriminantQuadraticModule hM).gaussSum_eq, hcard',
    L.gaussSign_discriminantQuadraticModule_eq_sigPos_sub_sigNeg hL,
    M.gaussSign_discriminantQuadraticModule_eq_sigPos_sub_sigNeg hM, hpos, hneg]

variable [L.IsNondegenerate] [M.IsNondegenerate] in
/-- Lattices with isometric discriminant bilinear forms have the same sums `Σ_x e(n B_L(x, x))`. -/
private lemma finsum_expCircle_discriminantPairing_eq
    (f : FiniteBilinearModule.Isometry L.discriminantBilinearModule M.discriminantBilinearModule) :
    ∑ᶠ x, expCircle (n • L.discriminantPairing x x) =
      ∑ᶠ x, expCircle (n • M.discriminantPairing x x) :=
  finsum_eq_of_bijective f f.toAddEquiv.bijective fun x ↦
    congrArg (fun t ↦ expCircle (n • t)) (f.map_pairing x x).symm

variable [L.IsNondegenerate] [M.IsNondegenerate] in
/-- **The localization at `2` of an even lattice** is determined by the signature and the
discriminant bilinear form. -/
private lemma localIntegralForm_two_equivalent_of_isEven (hL : L.IsEven) (hM : M.IsEven)
    (hsig : L.signature = M.signature)
    (f : FiniteBilinearModule.Isometry L.discriminantBilinearModule M.discriminantBilinearModule) :
    (L.localIntegralForm 2).Equivalent (M.localIntegralForm 2) := by
  have hcard : Nat.card L.DiscriminantGroup = Nat.card M.DiscriminantGroup :=
    Nat.card_congr f.toAddEquiv.toEquiv
  refine localIntegralForm_two_equivalent_of_scaledGaussSum_eq hL hM hsig hcard
    (fun m ↦ Nat.card_congr (f.toAddEquiv.torsionByCongr _).toEquiv) fun m ↦
      scaledGaussSum_primaryComponent_eq (L.isNondegenerate_discriminantQuadraticModule hL) hcard
        (gaussSum_discriminantQuadraticModule_eq hL hM hsig hcard) (by norm_num : 2 ∣ 4) ?_
        (by rcases m with _ | m <;> simp)
  rintro _ ⟨n, rfl⟩
  rw [scaledGaussSum_two_mul, scaledGaussSum_two_mul]
  exact finsum_expCircle_discriminantPairing_eq n f

variable [L.IsNondegenerate] [M.IsNondegenerate] in
/-- **The localization at `2` of an odd lattice** is determined by the signature and the
discriminant bilinear form. -/
private lemma localIntegralForm_two_equivalent_of_not_isEven (hL : ¬L.IsEven) (hM : ¬M.IsEven)
    (hsig : L.signature = M.signature)
    (f : FiniteBilinearModule.Isometry L.discriminantBilinearModule M.discriminantBilinearModule) :
    (L.localIntegralForm 2).Equivalent (M.localIntegralForm 2) := by
  have h2L : ((2 : ℤ) • L).IsEven := L.isEven_smul_of_even even_two
  have h2M : ((2 : ℤ) • M).IsEven := M.isEven_smul_of_even even_two
  have hsig2 : ((2 : ℤ) • L).signature = ((2 : ℤ) • M).signature := by
    rw [signature_smul_of_pos two_pos, signature_smul_of_pos two_pos, hsig]
  have hcard : Nat.card L.DiscriminantGroup = Nat.card M.DiscriminantGroup :=
    Nat.card_congr f.toAddEquiv.toEquiv
  have hcard2 :
      Nat.card ((2 : ℤ) • L).DiscriminantGroup = Nat.card ((2 : ℤ) • M).DiscriminantGroup := by
    rw [natCard_discriminantGroup, natCard_discriminantGroup, discriminant_smul, discriminant_smul,
      L.finrank_eq_of_signature_eq hsig, ← L.natCard_discriminantGroup,
      ← M.natCard_discriminantGroup, hcard]
  have h2 : (((2 : ℤ) • L).localIntegralForm 2).Equivalent (((2 : ℤ) • M).localIntegralForm 2) := by
    refine localIntegralForm_two_equivalent_of_scaledGaussSum_eq h2L h2M hsig2 hcard2
      (fun m ↦ ?_) fun m ↦ ?_
    · rcases m with _ | m
      · simp
      · have hT :
            Nat.card L.DiscriminantGroup[(2 ^ m : ℕ)] = Nat.card M.DiscriminantGroup[(2 ^ m : ℕ)] :=
          Nat.card_congr (f.toAddEquiv.torsionByCongr _).toEquiv
        refine Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := L.DiscriminantGroup)) ?_
        rw [pow_succ', natCard_mul_natCard_torsionBy, hcard2, hT, hcard,
          natCard_mul_natCard_torsionBy]
    · rcases eq_or_ne m 1 with rfl | hm
      · rw [pow_one, scaledGaussSum_primaryComponent_two_eq_zero h2L hL,
          scaledGaussSum_primaryComponent_two_eq_zero h2M hM]
      · refine scaledGaussSum_primaryComponent_eq
          (((2 : ℤ) • L).isNondegenerate_discriminantQuadraticModule h2L) hcard2
          (gaussSum_discriminantQuadraticModule_eq h2L h2M hsig2 hcard2) dvd_rfl ?_ ?_
        · rintro _ ⟨n, rfl⟩
          refine mul_left_cancel₀
            (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card L.DiscriminantGroup : ℂ) ≠ 0) ?_
          rw [natCard_mul_scaledGaussSum_four_mul, finsum_expCircle_discriminantPairing_eq n f,
            hcard2, hcard, natCard_mul_scaledGaussSum_four_mul]
        · rcases m with _ | _ | m
          · exact .inl rfl
          · exact absurd rfl hm
          · exact .inr ⟨2 ^ m, by ring1⟩
  rwa [localIntegralForm_smul, localIntegralForm_smul,
    BilinForm.equivalent_smul_iff (IsRegular.of_ne_zero (by norm_num))] at h2

variable [L.IsNondegenerate] [M.IsNondegenerate] in
/-- **Nikulin's theorem** (LMFDB `lattice.discriminant_group`; Nikulin, Corollary 1.16.3): two
nondegenerate integral lattices with the same signature, the same parity and isometric discriminant
bilinear forms lie in the same genus. -/
lemma sameGenus_of_isometry_discriminantBilinearModule (hsig : L.signature = M.signature)
    (hpar : L.IsEven ↔ M.IsEven)
    (f : FiniteBilinearModule.Isometry L.discriminantBilinearModule M.discriminantBilinearModule) :
    L.SameGenus M := by
  refine sameGenus_iff_nonempty_isometry_and_localIntegralForm_two_equivalent.mpr ⟨hsig, ⟨f⟩, ?_⟩
  by_cases hL : L.IsEven
  · exact localIntegralForm_two_equivalent_of_isEven hL (hpar.mp hL) hsig f
  · exact localIntegralForm_two_equivalent_of_not_isEven hL (hpar.not.mp hL) hsig f

variable [L.IsNondegenerate] [M.IsNondegenerate] in
/-- **Nikulin's theorem**, as an equivalence (LMFDB `lattice.discriminant_group`; Nikulin, Corollary
1.16.3): two nondegenerate integral lattices lie in the same genus exactly when they have the same
signature, the same parity and isometric discriminant bilinear forms. -/
lemma sameGenus_iff_nonempty_isometry_discriminantBilinearModule : L.SameGenus M ↔
    L.signature = M.signature ∧ (L.IsEven ↔ M.IsEven) ∧ Nonempty
      (FiniteBilinearModule.Isometry L.discriminantBilinearModule M.discriminantBilinearModule) :=
  ⟨fun h ↦ ⟨h.signature_eq, h.isEven_iff, h.nonempty_isometry_discriminantBilinearModule⟩,
    fun ⟨hsig, hpar, ⟨f⟩⟩ ↦ sameGenus_of_isometry_discriminantBilinearModule hsig hpar f⟩

end LeanBridge.IntegralLattice
