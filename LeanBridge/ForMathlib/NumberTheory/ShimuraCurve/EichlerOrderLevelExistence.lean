import TauCeti.LinearAlgebra.QuadraticForm.FiniteField
import LeanBridge.ForMathlib.NumberTheory.ShimuraCurve.QuaternionRamifiedNorm
import LeanBridge.ForMathlib.NumberTheory.ShimuraCurve.Standard

/-!
# Every Eichler order over `ℚ` has a level

Let `B` be a quaternion algebra over `ℚ`, a central simple `ℚ`-algebra of dimension `4`, and `O`
an Eichler order of `B`, an intersection of two maximal orders (LMFDB `shimcurve.eichler`). Its
reduced discriminant is `discrd(O) = disc(B) M` with `M` coprime to `disc(B)`: `O` is Eichler of
level `M`, and `M` is unique. As `disc(B)` is the product of the primes at which `B` ramifies, this
means that every ramified prime `p` divides `discrd(O)` exactly once
(`Subalgebra.exists_isEichlerOrderOfLevel_iff`), which is proved here.

* `p ∣ discrd(O)`, for every order `O`. By the Chevalley–Warning theorem (Tau Ceti's
  `QuadraticForm.not_anisotropic_of_finite`) the reduced norm, a quadratic form in four variables,
  has a nontrivial zero modulo `p` on `O`: some `x ∈ O ∖ p O` has `p ∣ nrd(x)`. Then
  `|trd(x y)|_p² ≤ |nrd(x y)|_p < 1` for every `y ∈ O`, so `x` lies in the kernel of the reduced
  trace form modulo `p`, whose Gram determinant `± disc(O) = ± discrd(O)²` is therefore divisible
  by `p`.
* `p² ∤ discrd(O)` for an Eichler order `O`, which is saturated at `p`
  (`Subalgebra.IsEichlerOrder.mem_of_padicNorm_le_one`). The element `x` above has `p² ∤ nrd(x)`,
  since otherwise `x / p` would lie in `O`; so it is a uniformiser `π`, with `nrd(π) = p m` and
  `p ∤ m`. There is also `ζ ∈ O` with `p ∤ trd(ζ)² - 4 nrd(ζ)`, which lifts a generator of the
  residue field `𝔽_{p²}`: otherwise every element of `O` would be congruent to an integer modulo
  the elements of reduced norm divisible by `p`, and applying this twice, through the conjugate
  `π̄ = trd(π) - π`, saturation and Bézout's identity for `nrd(π) / p`, would give
  `O = ℤ + ℤ π + p O`, too small for the rank `4` of `O`. The Gram determinant of the reduced trace
  form on `1, ζ, π, ζ π` is `-Δ²` with `Δ = c² - t s c + n s² + p m (t² - 4 n)`, where
  `t = trd(ζ)`, `n = nrd(ζ)`, `s = trd(π)` and `c = trd(ζ π)`, the last two divisible by `p`. So
  `p ∥ Δ`, and `discrd(O)` divides `Δ`.

The level of an Eichler order is then the function `Subalgebra.eichlerLevel`, `discrd(O) / disc(B)`.
The level of a Shimura curve is the level of its Eichler order (LMFDB `sh.level`). The Shimura
curves themselves are not formalised, and a curve is recorded by the data it is built from
(`LeanBridge.ForMathlib.NumberTheory.ShimuraCurve.Standard`); for the standard curve `X(D,M;1)`,
built from an Eichler order of level `M`, the level is `M`.

## Main definitions

* `Subalgebra.eichlerLevel` (LMFDB `shimcurve.eichler`, `sh.level`): the level of an Eichler order.

## Main results

* `Subalgebra.dvd_of_quaternionDiscrd_eq`: a ramified prime divides the reduced discriminant of
  every order.
* `Subalgebra.IsEichlerOrder.exists_reducedNorm_eq_mul`: an Eichler order contains an element of
  reduced norm `p m` with `p ∤ m`, for a ramified prime `p`.
* `Subalgebra.IsEichlerOrder.exists_not_dvd_sq_sub`: an Eichler order contains an element `ζ` with
  `p ∤ trd(ζ)² - 4 nrd(ζ)`, for a ramified prime `p`.
* `Subalgebra.IsEichlerOrder.not_sq_dvd_of_quaternionDiscrd_eq`: a ramified prime divides the
  reduced discriminant of an Eichler order only once.
* `Subalgebra.IsEichlerOrderOfLevel.eichlerLevel_eq` (LMFDB `shimcurve.eichler`): the level of an
  Eichler order of level `M` is `M`.
* `Subalgebra.IsEichlerOrder.isEichlerOrderOfLevel_eichlerLevel` (LMFDB `shimcurve.eichler`):
  every Eichler order of a quaternion algebra over `ℚ` is Eichler of level `eichlerLevel`.
* `PolarizedQuaternionOrder.IsStandardShimuraCurve.eichlerLevel_eq` (LMFDB `sh.level`): the level
  of the Eichler order of the Shimura curve `X(D,M;1)` is `M`.

## References

* J. Voight, *Quaternion algebras*, Graduate Texts in Mathematics 288, Springer (2021): Eichler
  orders and their discriminants.
-/

open Module QuaternionAlgebra

open LinearMap (BilinMap)

namespace QuaternionAlgebra

variable {B : Type*} [Ring B] [Algebra ℚ B] (ζ π : B)

lemma reducedNorm_sum_fin_four (x : Fin 4 → B) (c : Fin 4 → ℚ) : reducedNorm B (∑ i, c i • x i) =
    ∑ i, ∑ j, c i * c j * if i = j then reducedNorm B (x i) else if i < j then
      ratReducedTrace B (x i) * ratReducedTrace B (x j) - ratReducedTrace B (x i * x j) else 0 := by
  simp only [Fin.sum_univ_four, reducedNorm_add, ratReducedTrace_add, add_mul, reducedNorm_smul,
    ratReducedTrace_smul, smul_mul_smul_comm]
  simp
  ring1

lemma reducedNorm_sub_intCast (h4 : finrank ℚ B = 4) (a : ℤ) :
    reducedNorm B (ζ - a) = reducedNorm B ζ - a * ratReducedTrace B ζ + a ^ 2 := by
  rw [← map_intCast (algebraMap ℚ B), sub_eq_add_neg, ← map_neg, reducedNorm_add,
    reducedNorm_algebraMap _ h4, ratReducedTrace_algebraMap _ h4, ← Algebra.commutes,
    ← Algebra.smul_def, ratReducedTrace_smul]
  ring1

lemma ratReducedTrace_mul_self (x : B) :
    ratReducedTrace B (x * x) = ratReducedTrace B x ^ 2 - 2 * reducedNorm B x := by
  rw [reducedNorm, ← sq]
  ring1

variable [Algebra.IsCentral ℚ B] [IsSimpleRing B]

lemma det_traceGram (h4 : finrank ℚ B = 4) :
    (Matrix.of fun i j ↦ ratReducedTrace B (![1, ζ, π, ζ * π] i * ![1, ζ, π, ζ * π] j)).det =
      -(ratReducedTrace B (ζ * π) ^ 2 -
        ratReducedTrace B ζ * ratReducedTrace B π * ratReducedTrace B (ζ * π) +
          reducedNorm B ζ * ratReducedTrace B π ^ 2 +
            reducedNorm B π * (ratReducedTrace B ζ ^ 2 - 4 * reducedNorm B ζ)) ^ 2 := by
  have h0 : ratReducedTrace B 1 = 2 := by
    rw [← map_one (algebraMap ℚ B), ratReducedTrace_algebraMap _ h4, mul_one]
  have h1 : ratReducedTrace B (ζ * (ζ * π)) = ratReducedTrace B ζ * ratReducedTrace B (ζ * π) -
      reducedNorm B ζ * ratReducedTrace B π := by
    rw [← mul_assoc, mul_self_eq_ratReducedTrace_smul_sub ζ h4, sub_mul, smul_mul_assoc,
      ← Algebra.smul_def, ratReducedTrace_sub, ratReducedTrace_smul, ratReducedTrace_smul]
  have h2 : ratReducedTrace B (π * (ζ * π)) = ratReducedTrace B π * ratReducedTrace B (ζ * π) -
      reducedNorm B π * ratReducedTrace B ζ := by
    rw [ratReducedTrace_mul_comm, mul_assoc, mul_self_eq_ratReducedTrace_smul_sub π h4, mul_sub,
      mul_smul_comm, ← Algebra.commutes, ← Algebra.smul_def, ratReducedTrace_sub,
      ratReducedTrace_smul, ratReducedTrace_smul]
  have h5 : ratReducedTrace B (π * ζ) = ratReducedTrace B (ζ * π) := ratReducedTrace_mul_comm π ζ
  have h6 : ratReducedTrace B (ζ * π * ζ) = ratReducedTrace B (ζ * (ζ * π)) :=
    ratReducedTrace_mul_comm _ _
  have h7 : ratReducedTrace B (ζ * π * π) = ratReducedTrace B (π * (ζ * π)) :=
    ratReducedTrace_mul_comm _ _
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove, h0, h1, h2, h5, h6, h7, ratReducedTrace_mul_self, reducedNorm_mul _ _ h4]
  ring1

end QuaternionAlgebra

namespace Subalgebra

variable {B : Type*} [Ring B] {p : ℕ} [Fact p.Prime] {O : Subalgebra ℤ B}

private lemma exists_dvd_sq_sub_mul_add {t n : ℤ} (h : (p : ℤ) ∣ t ^ 2 - 4 * n) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - t * a + n := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  rcases (Fact.out : p.Prime).eq_two_or_odd' with hp2 | ⟨k, hk⟩
  · subst hp2
    have ht : (2 : ℤ) ∣ t := by
      refine Int.prime_two.dvd_of_dvd_pow (n := 2) ?_
      have h' : (2 : ℤ) ∣ t ^ 2 - 4 * n + 4 * n := dvd_add h (dvd_mul_of_dvd_left (by norm_num) n)
      rwa [sub_add_cancel] at h'
    rcases ht with ⟨s, rfl⟩
    rcases Int.even_mul_succ_self n with ⟨r, hr⟩
    exact ⟨n, r - s * n, by push_cast; linear_combination hr⟩
  · refine ⟨t * (k + 1), (hp'.dvd_or_dvd (a := 4) ?_).resolve_left fun h4 ↦ ?_⟩
    · have e : 4 * ((t * (k + 1)) ^ 2 - t * (t * (k + 1)) + n) =
          (p : ℤ) * (t ^ 2 * p) - (t ^ 2 - 4 * n) := by
        rw [hk]
        push_cast
        ring1
      rw [e]
      exact dvd_sub (dvd_mul_right _ _) h
    · have h2 : (p : ℤ) ∣ 2 := hp'.dvd_of_dvd_pow (n := 2) (h4.trans (by norm_num))
      have hp2 : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp (by exact_mod_cast h2)
      omega

lemma not_forall_exists_eq_add (b : Basis (Fin 4) ℤ O) (π : O) :
    ¬∀ x : O, ∃ a k : ℤ, ∃ y : O, x = a • 1 + k • π + (p : ℤ) • y := by
  intro H
  let R : O →+ (Fin 4 → ZMod p) :=
    AddMonoidHom.pi fun i ↦ (Int.castAddHom (ZMod p)).comp (b.coord i).toAddMonoidHom
  have hR (x : O) (i : Fin 4) : R x i = (b.repr x i : ZMod p) := rfl
  have hsurj : Function.Surjective fun ak : ZMod p × ZMod p ↦ ak.1 • R 1 + ak.2 • R π := by
    intro v
    rcases H (∑ i, ((v i).val : ℤ) • b i) with ⟨a, k, y, hy⟩
    refine ⟨(a, k), ?_⟩
    have hv : R (∑ i, ((v i).val : ℤ) • b i) = v := by
      ext i
      rw [hR, b.repr_sum_self]
      simp
    rw [← hv, hy, map_add, map_add, map_zsmul, map_zsmul, map_zsmul]
    simp [← Int.cast_smul_eq_zsmul (ZMod p)]
  have hcard : p ^ 4 ≤ p * p := by simpa using Fintype.card_le_of_surjective _ hsurj
  have hq : 4 ≤ p * p := Nat.mul_le_mul (Fact.out : p.Prime).two_le (Fact.out : p.Prime).two_le
  have hp4 : p ^ 4 = p * p * (p * p) := by ring1
  nlinarith

variable [Algebra ℚ B]

variable (O) in
/-- The **level** of an Eichler order `O` of a quaternion algebra `B` over `ℚ` (LMFDB
`shimcurve.eichler`, `sh.level`): the integer `M` such that `discrd(O) = disc(B) M`, which exists
and is coprime to `disc(B)` (`Subalgebra.IsEichlerOrder.isEichlerOrderOfLevel_eichlerLevel`). It
is defined as the floor of `discrd(O) / disc(B)`, a value without meaning when `O` is not an
Eichler order. -/
noncomputable def eichlerLevel : ℕ :=
  ⌊O.quaternionDiscrd / discriminant B⌋₊

/-- **The level of an Eichler order of level `M` is `M`** (LMFDB `shimcurve.eichler`), as
`discrd(O) = disc(B) M` with `disc(B) ≠ 0`. -/
lemma IsEichlerOrderOfLevel.eichlerLevel_eq {M : ℕ} (h : O.IsEichlerOrderOfLevel M) :
    O.eichlerLevel = M := by
  rw [eichlerLevel, h.2.1, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (discriminant_ne_zero B)),
    Nat.floor_natCast]

variable [Algebra.IsCentral ℚ B] [IsSimpleRing B] (b : Basis (Fin 4) ℤ O) {d : ℕ}

lemma exists_padicNorm_reducedNorm_sum_lt_one (h4 : finrank ℚ B = 4) (hO : O.IsQuaternionOrder) :
    ∃ c : Fin 4 → ℤ, (∃ i, ¬(p : ℤ) ∣ c i) ∧
      padicNorm p (reducedNorm B (∑ i, (c i : ℚ) • (b i : B))) < 1 := by
  choose nz hnz using fun i ↦ exists_reducedNorm_eq_intCast h4 hO (b i).2
  choose tz htz using fun i ↦ exists_ratReducedTrace_eq_intCast h4 hO (b i).2
  choose gz hgz using fun i j ↦ exists_ratReducedTrace_eq_intCast h4 hO (mul_mem (b i).2 (b j).2)
  let U : Matrix (Fin 4) (Fin 4) ℤ := fun i j ↦
    if i = j then nz i else if i < j then tz i * tz j - gz i j else 0
  let Q : QuadraticForm (ZMod p) (Fin 4 → ZMod p) :=
    BilinMap.toQuadraticMap (Matrix.toLinearMap₂' (ZMod p) (U.map (Int.castRingHom (ZMod p))))
  rcases (QuadraticMap.not_anisotropic_iff_exists Q).mp
    (QuadraticForm.not_anisotropic_of_finite Q (by simp)) with ⟨v, hv0, hv⟩
  refine ⟨fun i ↦ ((v i).val : ℤ), ?_, ?_⟩
  · rcases Function.ne_iff.mp hv0 with ⟨i, hi⟩
    refine ⟨i, fun h ↦ hi ?_⟩
    rw [← ZMod.natCast_zmod_val (v i)]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  have hU (i j : Fin 4) : (if i = j then reducedNorm B (b i) else if i < j then
      ratReducedTrace B (b i) * ratReducedTrace B (b j) - ratReducedTrace B (b i * b j) else 0) =
        ((U i j : ℤ) : ℚ) := by
    simp only [U]
    split_ifs <;> simp [hnz, htz, hgz]
  rw [reducedNorm_sum_fin_four]
  simp_rw [hU]
  have hN : (p : ℤ) ∣ ∑ i, ∑ j, ((v i).val : ℤ) * ((v j).val : ℤ) * U i j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hv]
    simp [Q, Matrix.toLinearMap₂'_apply, mul_assoc]
  rw [← padicNorm.int_lt_one_iff] at hN
  exact_mod_cast hN

lemma sq_eq_abs_det_of_quaternionDiscrd_eq (h4 : finrank ℚ B = 4) (hO : O.IsQuaternionOrder)
    {g : Fin 4 → Fin 4 → ℤ} (hg : ∀ i j, ratReducedTrace B ((b i : B) * b j) = g i j)
    (hd : O.quaternionDiscrd = d) : (d : ℤ) ^ 2 = |(Matrix.of g).det| := by
  have h : (d : ℚ) ^ 2 = |(((Matrix.of g).det : ℤ) : ℚ)| := by
    rw [← hd, quaternionDiscrd_sq h4 hO, quaternionDisc_eq_quaternionDiscOfBasis h4 hO b,
      quaternionDiscOfBasis, Int.cast_det]
    congr 2
    ext i j
    simp [hg]
  exact_mod_cast h

/-- **A ramified prime divides the reduced discriminant of every order**: for an order `O` of a
quaternion algebra `B` over `ℚ` and a prime `p` at which `B` ramifies, `p ∣ discrd(O)`. Some
`x ∈ O ∖ p O` has `p ∣ nrd(x)` (Chevalley–Warning), and then `p ∣ trd(x y)` for every `y ∈ O`, so
the Gram determinant of the reduced trace form on `O`, `± discrd(O)²`, is divisible by `p`. -/
lemma dvd_of_quaternionDiscrd_eq (h4 : finrank ℚ B = 4) (hp : IsRamifiedAt B ⟨p, Fact.out⟩)
    (hO : O.IsQuaternionOrder) (hd : O.quaternionDiscrd = d) : p ∣ d := by
  rcases nonempty_basis_of_isQuaternionOrder h4 hO with ⟨b⟩
  rcases exists_padicNorm_reducedNorm_sum_lt_one (p := p) b h4 hO with ⟨c, ⟨i, hi⟩, hc⟩
  choose g hg using fun i j ↦ exists_ratReducedTrace_eq_intCast h4 hO (mul_mem (b i).2 (b j).2)
  have hcol (j : Fin 4) : (p : ℤ) ∣ ∑ i, c i * g i j := by
    have h1 :
        ratReducedTrace B ((∑ i, (c i : ℚ) • (b i : B)) * b j) = ((∑ i, c i * g i j : ℤ) : ℚ) := by
      rw [Finset.sum_mul, ← ratReducedTraceₗ_apply, map_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_mul_assoc, map_smul, ratReducedTraceₗ_apply, hg, smul_eq_mul]
    rw [← padicNorm.int_lt_one_iff, ← h1]
    refine (sq_lt_one_iff₀ (padicNorm.nonneg _)).mp
      ((padicNorm_ratReducedTrace_sq_le _ h4 hp).trans_lt ?_)
    rcases exists_reducedNorm_eq_intCast h4 hO (b j).2 with ⟨n, hn⟩
    rw [reducedNorm_mul _ _ h4, padicNorm.mul, hn]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int n)).trans_lt hc
  have hdet : (p : ℤ) ∣ (Matrix.of g).det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_det]
    refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨fun i ↦ (c i : ZMod p), ?_, ?_⟩
    · exact Function.ne_iff.mpr ⟨i, fun h ↦ hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)⟩
    · ext j
      have h : ∑ i, (c i : ZMod p) * (g i j : ZMod p) = 0 := by
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hcol j)
      simpa [Matrix.vecMul, dotProduct] using h
  have hd2 : (d : ℤ) ^ 2 = |(Matrix.of g).det| :=
    sq_eq_abs_det_of_quaternionDiscrd_eq b h4 hO hg hd
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  exact Int.natCast_dvd_natCast.mp (hp'.dvd_of_dvd_pow (hd2 ▸ (dvd_abs _ _).mpr hdet))

/-- **An Eichler order contains a uniformiser at a ramified prime** `p`: an element of reduced
norm `p m` with `p ∤ m`. The element `x ∈ O ∖ p O` with `p ∣ nrd(x)` given by the
Chevalley–Warning theorem has `p² ∤ nrd(x)`, as otherwise `x / p` would lie in `O`, which is
saturated at `p`. -/
lemma IsEichlerOrder.exists_reducedNorm_eq_mul (h4 : finrank ℚ B = 4)
    (hp : IsRamifiedAt B ⟨p, Fact.out⟩) (hO : O.IsEichlerOrder) :
    ∃ π ∈ O, ∃ m : ℤ, reducedNorm B π = p * m ∧ ¬(p : ℤ) ∣ m := by
  have hOq : O.IsQuaternionOrder := hO.isQuaternionOrder h4
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rcases nonempty_basis_of_isQuaternionOrder h4 hOq with ⟨b⟩
  rcases exists_padicNorm_reducedNorm_sum_lt_one (p := p) b h4 hOq with ⟨c, ⟨i, hi⟩, hc⟩
  have hmem : ∑ i, (c i : ℚ) • (b i : B) ∈ O := sum_mem fun i _ ↦ by
    rw [Int.cast_smul_eq_zsmul]
    exact zsmul_mem (b i).2 _
  rcases exists_reducedNorm_eq_intCast h4 hOq hmem with ⟨z, hz⟩
  rw [hz, padicNorm.int_lt_one_iff] at hc
  rcases hc with ⟨m, rfl⟩
  refine ⟨_, hmem, m, by rw [hz]; push_cast; ring1, fun hm ↦ hi ?_⟩
  rcases hm with ⟨m', rfl⟩
  have hx : (p : ℚ)⁻¹ • ∑ i, (c i : ℚ) • (b i : B) ∈ O := by
    refine hO.mem_of_padicNorm_le_one h4 hp ?_ (k := 1) ?_
    · have h : (p : ℚ)⁻¹ ^ 2 * ((p * (p * m') : ℤ) : ℚ) = m' := by
        push_cast
        field_simp
      rw [reducedNorm_smul, hz, h]
      exact padicNorm.of_int m'
    · rw [pow_one, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hp0, one_smul]
      exact hmem
  have hsum : (⟨_, hmem⟩ : O) = ∑ i, c i • b i := Subtype.ext (by simp [Int.cast_smul_eq_zsmul])
  have hpx : (⟨_, hmem⟩ : O) = (p : ℤ) • ⟨_, hx⟩ := by
    refine Subtype.ext ?_
    simp only [SetLike.val_smul]
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, mul_inv_cancel₀ hp0, one_smul]
  have hrepr : b.repr (∑ i, c i • b i) i = b.repr ((p : ℤ) • ⟨_, hx⟩) i := by
    rw [← hsum, hpx]
  rw [b.repr_sum_self, map_zsmul, Finsupp.smul_apply, smul_eq_mul] at hrepr
  exact ⟨_, hrepr⟩

private lemma padicNorm_natCast_mul_le (m : ℤ) : padicNorm p ((p : ℚ) * m) ≤ (p : ℚ)⁻¹ := by
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) (padicNorm.of_int m)

lemma IsEichlerOrder.exists_eq_intCast_add (h4 : finrank ℚ B = 4)
    (hp : IsRamifiedAt B ⟨p, Fact.out⟩) (hO : O.IsEichlerOrder) {π : B} (hπ : π ∈ O) {m : ℤ}
    (hm : reducedNorm B π = p * m) (hpm : ¬(p : ℤ) ∣ m)
    (H : ∀ ζ ∈ O, ∃ a : ℤ, padicNorm p (reducedNorm B (ζ - a)) < 1) {x : B} (hx : x ∈ O) :
    ∃ a k : ℤ, ∃ y ∈ O, x = a + k • π + (p : ℤ) • y := by
  have hOq : O.IsQuaternionOrder := hO.isQuaternionOrder h4
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hle (u : B) (hu : u ∈ O) (hlt : padicNorm p (reducedNorm B u) < 1) :
      padicNorm p (reducedNorm B u) ≤ (p : ℚ)⁻¹ := by
    rcases exists_reducedNorm_eq_intCast h4 hOq hu with ⟨z, hz⟩
    rw [hz] at hlt ⊢
    have h : ((p ^ 1 : ℕ) : ℤ) ∣ z := by simpa using (padicNorm.int_lt_one_iff z).mp hlt
    simpa using padicNorm.dvd_iff_norm_le.mp h
  have hmul (u v : B) (hu : u ∈ O) (hv : v ∈ O) (hu' : padicNorm p (reducedNorm B u) ≤ (p : ℚ)⁻¹)
      (hv' : padicNorm p (reducedNorm B v) ≤ (p : ℚ)⁻¹) : (p : ℚ)⁻¹ • (u * v) ∈ O := by
    refine hO.mem_of_padicNorm_le_one h4 hp ?_ (k := 1) ?_
    · have hpn : padicNorm p ((p : ℚ)⁻¹ ^ 2) = (p : ℚ) ^ 2 := by
        rw [IsAbsoluteValue.abv_pow (padicNorm p), IsAbsoluteValue.abv_inv (padicNorm p),
          padicNorm.padicNorm_p_of_prime, inv_inv]
      rw [reducedNorm_smul, reducedNorm_mul _ _ h4, padicNorm.mul, padicNorm.mul, hpn]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul hu' hv' (padicNorm.nonneg _)
        (inv_nonneg.mpr (Nat.cast_nonneg p))) (sq_nonneg _)).trans_eq ?_
      field_simp
    · rw [pow_one, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hp0, one_smul]
      exact mul_mem hu hv
  rcases exists_ratReducedTrace_eq_intCast h4 hOq hπ with ⟨s, hs⟩
  have hπbar : algebraMap ℚ B (ratReducedTrace B π) - π ∈ O := by
    rw [hs, map_intCast]
    exact sub_mem (intCast_mem _ s) hπ
  have hπbarπ :
      (algebraMap ℚ B (ratReducedTrace B π) - π) * π = algebraMap ℚ B (reducedNorm B π) := by
    rw [sub_mul, mul_self_eq_ratReducedTrace_smul_sub π h4, Algebra.smul_def]
    abel
  have hπn : padicNorm p (reducedNorm B π) ≤ (p : ℚ)⁻¹ := hm ▸ padicNorm_natCast_mul_le m
  have hπbarn :
      padicNorm p (reducedNorm B (algebraMap ℚ B (ratReducedTrace B π) - π)) ≤ (p : ℚ)⁻¹ := by
    rw [reducedNorm_algebraMap_ratReducedTrace_sub _ h4]
    exact hπn
  rcases H x hx with ⟨a, ha⟩
  have hu : x - a ∈ O := sub_mem hx (intCast_mem _ a)
  have hy₁ : (p : ℚ)⁻¹ • ((x - a) * (algebraMap ℚ B (ratReducedTrace B π) - π)) ∈ O :=
    hmul _ _ hu hπbar (hle _ hu ha) hπbarn
  rcases H _ hy₁ with ⟨a₁, ha₁⟩
  have hu₁ : (p : ℚ)⁻¹ • ((x - a) * (algebraMap ℚ B (ratReducedTrace B π) - π)) - a₁ ∈ O :=
    sub_mem hy₁ (intCast_mem _ a₁)
  have hy₂ : (p : ℚ)⁻¹ •
      (((p : ℚ)⁻¹ • ((x - a) * (algebraMap ℚ B (ratReducedTrace B π) - π)) - a₁) * π) ∈ O :=
    hmul _ _ hu₁ hπ (hle _ hu₁ ha₁) hπn
  set u : B := x - a with hu_def
  set y₁ : B := (p : ℚ)⁻¹ • (u * (algebraMap ℚ B (ratReducedTrace B π) - π)) with hy₁_def
  set y₂ : B := (p : ℚ)⁻¹ • ((y₁ - a₁) * π) with hy₂_def
  have h1 : y₁ * π = m • u := by
    rw [hy₁_def, smul_mul_assoc, mul_assoc, hπbarπ, hm, ← Algebra.commutes, ← Algebra.smul_def,
      smul_smul, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul, Int.cast_smul_eq_zsmul]
  have h2 : (y₁ - a₁) * π = (p : ℤ) • y₂ := by
    rw [hy₂_def, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, mul_inv_cancel₀ hp0,
      one_smul]
  have hkey : m • u = a₁ • π + (p : ℤ) • y₂ := by
    rw [← h1, ← h2, sub_mul, zsmul_eq_mul]
    abel
  rcases ((Nat.prime_iff_prime_int.mp Fact.out).irreducible.coprime_iff_not_dvd.mpr hpm).symm with
    ⟨α, β, hαβ⟩
  refine ⟨a, α * a₁, α • y₂ + β • u, add_mem (zsmul_mem hy₂ α) (zsmul_mem hu β), ?_⟩
  have h3 : α • (m • u) + β • ((p : ℤ) • u) = u := by
    rw [smul_smul, smul_smul, ← add_smul, hαβ, one_smul]
  have hu' : u = (α * a₁) • π + (p : ℤ) • (α • y₂ + β • u) := by
    conv_lhs => rw [← h3, hkey]
    module
  rw [add_assoc, ← hu', hu_def, add_sub_cancel]

/-- **An Eichler order contains a lift of a generator of the residue field `𝔽_{p²}`** at a
ramified prime `p`: an element `ζ` with `p ∤ trd(ζ)² - 4 nrd(ζ)`. Otherwise every element of `O`
would be an integer modulo the elements of reduced norm divisible by `p`, and then, for the
uniformiser `π`, `O = ℤ + ℤ π + p O`, too small for an order of rank `4`. -/
lemma IsEichlerOrder.exists_not_dvd_sq_sub (h4 : finrank ℚ B = 4)
    (hp : IsRamifiedAt B ⟨p, Fact.out⟩) (hO : O.IsEichlerOrder) : ∃ ζ ∈ O, ∃ t n : ℤ,
      ratReducedTrace B ζ = t ∧ reducedNorm B ζ = n ∧ ¬(p : ℤ) ∣ t ^ 2 - 4 * n := by
  have hOq : O.IsQuaternionOrder := hO.isQuaternionOrder h4
  by_contra hne
  rcases hO.exists_reducedNorm_eq_mul h4 hp with ⟨π, hπ, m, hm, hpm⟩
  have H (ζ : B) (hζ : ζ ∈ O) : ∃ a : ℤ, padicNorm p (reducedNorm B (ζ - a)) < 1 := by
    rcases exists_ratReducedTrace_eq_intCast h4 hOq hζ with ⟨t, ht⟩
    rcases exists_reducedNorm_eq_intCast h4 hOq hζ with ⟨n, hn⟩
    rcases exists_dvd_sq_sub_mul_add (by_contra fun h ↦ hne ⟨ζ, hζ, t, n, ht, hn, h⟩) with
      ⟨a, ha⟩
    have h : reducedNorm B ζ - a * ratReducedTrace B ζ + a ^ 2 = ((a ^ 2 - t * a + n : ℤ) : ℚ) := by
      rw [ht, hn]
      push_cast
      ring1
    exact ⟨a, by rwa [reducedNorm_sub_intCast _ h4, h, padicNorm.int_lt_one_iff]⟩
  rcases nonempty_basis_of_isQuaternionOrder h4 hOq with ⟨b⟩
  refine not_forall_exists_eq_add (p := p) b ⟨π, hπ⟩ fun x ↦ ?_
  rcases hO.exists_eq_intCast_add h4 hp hπ hm hpm H x.2 with ⟨a, k, y, hy, hxy⟩
  exact ⟨a, k, ⟨y, hy⟩, Subtype.ext (by simp [hxy])⟩

lemma natCast_dvd_of_det_eq (h4 : finrank ℚ B = 4) (hO : O.IsQuaternionOrder)
    (hd : O.quaternionDiscrd = d) {e : Fin 4 → B} (he : ∀ i, e i ∈ O) {Δ : ℤ}
    (hΔ : (Matrix.of fun i j ↦ ratReducedTrace B (e i * e j)).det = -(Δ : ℚ) ^ 2) :
    (d : ℤ) ∣ Δ := by
  rcases nonempty_basis_of_isQuaternionOrder h4 hO with ⟨b⟩
  choose g hg using fun i j ↦ exists_ratReducedTrace_eq_intCast h4 hO (mul_mem (b i).2 (b j).2)
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun k i ↦ b.repr ⟨e i, he i⟩ k
  have he' (i : Fin 4) : e i = ∑ k, ((M k i : ℤ) : ℚ) • (b k : B) := by
    have h : ∑ k, b.repr ⟨e i, he i⟩ k • (b k : B) = e i := by
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨e i, he i⟩)
    conv_lhs => rw [← h]
    simp [M, Int.cast_smul_eq_zsmul]
  have hG : (Matrix.of fun i j ↦ ratReducedTrace B (e i * e j)) =
      (M.map ((↑) : ℤ → ℚ)).transpose * (Matrix.of g).map ((↑) : ℤ → ℚ) * M.map ((↑) : ℤ → ℚ) := by
    ext i j
    rw [Matrix.of_apply, he' i, he' j, Finset.sum_mul_sum, ← ratReducedTraceₗ_apply, map_sum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_mul_smul_comm, map_smul, ratReducedTraceₗ_apply, hg, smul_eq_mul]
    ring1
  have hdet : M.det ^ 2 * (Matrix.of g).det = -Δ ^ 2 := by
    rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← Int.cast_det,
      ← Int.cast_det] at hΔ
    have h : ((M.det ^ 2 * (Matrix.of g).det : ℤ) : ℚ) = ((-Δ ^ 2 : ℤ) : ℚ) := by
      rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_pow, ← hΔ]
      ring1
    exact_mod_cast h
  have hd2 : (d : ℤ) ^ 2 = |(Matrix.of g).det| :=
    sq_eq_abs_det_of_quaternionDiscrd_eq b h4 hO hg hd
  have habs : |M.det ^ 2 * (Matrix.of g).det| = |-Δ ^ 2| := congrArg abs hdet
  rw [abs_neg, abs_mul, abs_pow, abs_pow, sq_abs, sq_abs, ← hd2] at habs
  exact (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨M.det ^ 2, by rw [← habs]; ring1⟩

/-- **A ramified prime divides the reduced discriminant of an Eichler order only once**: for an
Eichler order `O` of a quaternion algebra `B` over `ℚ` and a prime `p` at which `B` ramifies,
`p² ∤ discrd(O)`. The Gram determinant of the reduced trace form on `1, ζ, π, ζ π`, for the
uniformiser `π` and the lift `ζ` of a generator of the residue field, is `-Δ²` with `p ∥ Δ`, and
`discrd(O)` divides `Δ`. -/
lemma IsEichlerOrder.not_sq_dvd_of_quaternionDiscrd_eq (h4 : finrank ℚ B = 4)
    (hp : IsRamifiedAt B ⟨p, Fact.out⟩) (hO : O.IsEichlerOrder) (hd : O.quaternionDiscrd = d) :
    ¬p ^ 2 ∣ d := by
  have hOq : O.IsQuaternionOrder := hO.isQuaternionOrder h4
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hp1 : (p : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  rcases hO.exists_reducedNorm_eq_mul h4 hp with ⟨π, hπ, m, hm, hpm⟩
  rcases hO.exists_not_dvd_sq_sub h4 hp with ⟨ζ, hζ, t, n, ht, hn, htn⟩
  rcases exists_ratReducedTrace_eq_intCast h4 hOq hπ with ⟨s, hs⟩
  rcases exists_ratReducedTrace_eq_intCast h4 hOq (mul_mem hζ hπ) with ⟨c, hc⟩
  have hdvd (x : B) {z : ℤ} (hz : ratReducedTrace B x = z)
      (hx : padicNorm p (reducedNorm B x) ≤ (p : ℚ)⁻¹) : (p : ℤ) ∣ z := by
    rw [← padicNorm.int_lt_one_iff, ← hz]
    exact (sq_lt_one_iff₀ (padicNorm.nonneg _)).mp
      ((padicNorm_ratReducedTrace_sq_le x h4 hp).trans_lt (hx.trans_lt hp1))
  have hpn : padicNorm p (reducedNorm B π) ≤ (p : ℚ)⁻¹ := hm ▸ padicNorm_natCast_mul_le m
  have hps : (p : ℤ) ∣ s := hdvd π hs hpn
  have hpc : (p : ℤ) ∣ c := by
    refine hdvd (ζ * π) hc ?_
    rw [reducedNorm_mul _ _ h4, padicNorm.mul, hn]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int n)).trans hpn
  have he (i : Fin 4) : ![1, ζ, π, ζ * π] i ∈ O := by
    fin_cases i
    exacts [one_mem O, hζ, hπ, mul_mem hζ hπ]
  have hΔ :
      (Matrix.of fun i j ↦ ratReducedTrace B (![1, ζ, π, ζ * π] i * ![1, ζ, π, ζ * π] j)).det =
        -((c ^ 2 - t * s * c + n * s ^ 2 + p * m * (t ^ 2 - 4 * n) : ℤ) : ℚ) ^ 2 := by
    rw [det_traceGram _ _ h4, hc, ht, hs, hn, hm]
    push_cast
    ring1
  have hdΔ : (d : ℤ) ∣ c ^ 2 - t * s * c + n * s ^ 2 + p * m * (t ^ 2 - 4 * n) :=
    natCast_dvd_of_det_eq h4 hOq hd he hΔ
  intro hd2
  have hp2 : (p : ℤ) ^ 2 ∣ (d : ℤ) := by exact_mod_cast hd2
  rcases hps with ⟨s', rfl⟩
  rcases hpc with ⟨c', rfl⟩
  have hsum : (p : ℤ) * p * (c' ^ 2 - t * s' * c' + n * s' ^ 2) + p * (m * (t ^ 2 - 4 * n)) =
      (p * c') ^ 2 - t * (p * s') * (p * c') + n * (p * s') ^ 2 + p * m * (t ^ 2 - 4 * n) := by
    ring1
  have hp2' : (p : ℤ) * p ∣ p * (m * (t ^ 2 - 4 * n)) := by
    refine (dvd_add_right (dvd_mul_right ((p : ℤ) * p) (c' ^ 2 - t * s' * c' + n * s' ^ 2))).mp ?_
    rw [hsum, ← sq]
    exact hp2.trans hdΔ
  rcases hp'.dvd_or_dvd (Int.dvd_of_mul_dvd_mul_left hp'.ne_zero hp2') with h | h
  exacts [hpm h, htn h]

/-- **Every Eichler order of a quaternion algebra over `ℚ` has a level** (LMFDB
`shimcurve.eichler`): its reduced discriminant is `disc(B) M` with `M = eichlerLevel O` coprime to
`disc(B)`, as every prime at which `B` ramifies divides it exactly once. -/
lemma IsEichlerOrder.isEichlerOrderOfLevel_eichlerLevel (h4 : finrank ℚ B = 4)
    (hO : O.IsEichlerOrder) : O.IsEichlerOrderOfLevel O.eichlerLevel := by
  have hOq : O.IsQuaternionOrder := hO.isQuaternionOrder h4
  rcases exists_quaternionDiscrd_eq_natCast h4 hOq with ⟨d, hd⟩
  have hlev : ∃ M : ℕ, O.IsEichlerOrderOfLevel M :=
    (exists_isEichlerOrderOfLevel_iff h4 hO hd).mpr fun q hq ↦ by
      have : Fact (q : ℕ).Prime := ⟨q.prop⟩
      exact ⟨dvd_of_quaternionDiscrd_eq h4 hq hOq hd, hO.not_sq_dvd_of_quaternionDiscrd_eq h4 hq hd⟩
  rcases hlev with ⟨M, hM⟩
  rwa [hM.eichlerLevel_eq]

end Subalgebra

namespace PolarizedQuaternionOrder.IsStandardShimuraCurve

variable {B : Type*} [Ring B] [Algebra ℚ B] {O : PolarizedQuaternionOrder B} {M : ℕ+} {D : ℕ}
  {H : Subgroup (O.order.EnhancedGroup O.polarization)}

/-- **The level of the Shimura curve `X(D,M;1)` is `M`** (LMFDB `sh.level`): the level of a Shimura
curve is the level `Subalgebra.eichlerLevel` of its Eichler order, and the order of `X(D,M;1)` is
Eichler of level `M`. -/
lemma eichlerLevel_eq (h : O.IsStandardShimuraCurve (.eichler M) D H) : O.order.eichlerLevel = M :=
  (h.isOrder : O.order.IsEichlerOrderOfLevel M).eichlerLevel_eq

end PolarizedQuaternionOrder.IsStandardShimuraCurve
