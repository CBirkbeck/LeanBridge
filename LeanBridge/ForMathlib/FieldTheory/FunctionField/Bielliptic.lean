import LeanBridge.ForMathlib.FieldTheory.FunctionField.AutomorphismSignature
import TauCeti.FieldTheory.Frobenius.Range
import TauCeti.FieldTheory.FunctionField.Elliptic.Basic
import TauCeti.FieldTheory.FunctionField.Frobenius
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-!
# Bielliptic function fields

A function field `F / k` of genus at least two, the function field of a curve `X`, is bielliptic if
it contains an elliptic function field `E` of index two, the function field of an elliptic curve
onto which `X` maps 2-to-1. An involution `w` of `F / k` whose fixed field `F^w`, the function field
of the quotient curve `X / ⟨w⟩`, is an elliptic function field is a bielliptic involution.

The two notions agree over a perfect field: the fixed field of an involution has index two by
Artin's theorem, and conversely an elliptic subfield `E` of index two is the fixed field of the
nontrivial automorphism of `F / E`, since `F / E` is separable, hence Galois. Separability is
automatic away from characteristic two; in characteristic `p` an inseparable subextension `F / E` of
prime degree is purely inseparable, so `E` is the subfield `F^p` of `p`-th powers, which is
isomorphic to `F` through the Frobenius map and so has the genus of `F`, not genus one.

Over an algebraically closed field, the places of `F` fixed by an involution `w` are exactly those
that ramify over `F^w`, of index two, so they are finitely many: they form the support of the tame
different of `F / F^w`. In characteristic other than two they are tamely ramified, and `w` has
`2g + 2 - 4g'` fixed places, `g` and `g'` being the genera of `F` and `F^w`: this is the
Riemann–Hurwitz formula (Tau Ceti's `TauCeti.two_mul_genus_sub_two_eq_iff_forall_isTame`). So `F^w`
has genus one exactly when `w` has `2g - 2` fixed places, the third condition of the LMFDB knowl.
In characteristic two every fixed place is wildly ramified and contributes at least two to the
different, so an involution has at most `g + 1 - 2g'` fixed places, and a bielliptic involution at
most `g - 1`, fewer than `2g - 2` when `g ≥ 2`.

## Main definitions

* `LeanBridge.IsBiellipticFunctionField` (LMFDB `ag.bielliptic_curve`).
* `LeanBridge.IsBiellipticInvolution` (LMFDB `ag.bielliptic_curve`).

## Main results

* `LeanBridge.IsBiellipticInvolution.isBiellipticFunctionField`: the fixed field of a bielliptic
  involution is an elliptic subfield of index two.
* `LeanBridge.isSeparable_of_genus_ne`: over a perfect field, a subfield of prime index whose genus
  differs from that of `F` lies below a separable extension.
* `LeanBridge.IsBiellipticFunctionField.exists_isBiellipticInvolution`: over a perfect field, an
  elliptic subfield of index two is the fixed field of a bielliptic involution.
* `LeanBridge.isBiellipticFunctionField_iff_exists_isBiellipticInvolution` (LMFDB
  `ag.bielliptic_curve`): over a perfect field, the first two conditions of the knowl are
  equivalent.
* `LeanBridge.ncard_fixedBy_add_four_mul_genus`: the Riemann–Hurwitz count of the fixed places of an
  involution, over an algebraically closed field of characteristic other than two.
* `LeanBridge.isBiellipticInvolution_iff_ncard_fixedBy` (LMFDB `ag.bielliptic_curve`): an involution
  is bielliptic if and only if it has exactly `2g - 2` fixed places.
* `LeanBridge.isBiellipticFunctionField_iff_exists_ncard_fixedBy` (LMFDB `ag.bielliptic_curve`): the
  first and third conditions of the knowl are equivalent.
* `LeanBridge.two_mul_ncard_fixedBy_add_four_mul_genus_le`: in characteristic two, an involution has
  at most `g + 1 - 2g'` fixed places.
* `LeanBridge.IsBiellipticInvolution.encard_fixedBy_add_one_le`: in characteristic two, a
  bielliptic involution has at most `g - 1` fixed places.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorems 3.4.13 and 3.5.1.
-/

namespace LeanBridge

open TauCeti IntermediateField MulAction

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {w : F ≃ₐ[k] F}

variable (k F) in
/-- A field extension `F / k`, such as the function field of a curve over an algebraically closed
field `k`, is **bielliptic** (LMFDB `ag.bielliptic_curve`) if it has genus at least two and contains
an elliptic function field `E` over `k` of index two, the function field of an elliptic curve onto
which the curve maps 2-to-1. -/
def IsBiellipticFunctionField : Prop :=
  2 ≤ genus k F ∧ ∃ E : IntermediateField k F, IsEllipticFunctionField k E ∧ Module.finrank E F = 2

variable (k w) in
/-- A **bielliptic involution** (LMFDB `ag.bielliptic_curve`) of a field extension `F / k`, such as
the function field of a curve `X` over `k`: an automorphism `w` of `F / k` of order two whose fixed
field, the function field of the quotient curve `X / ⟨w⟩`, is an elliptic function field over `k`
(genus one with a rational place). -/
def IsBiellipticInvolution : Prop :=
  orderOf w = 2 ∧ IsEllipticFunctionField k (fixedField (Subgroup.zpowers w))

lemma finrank_fixedField_zpowers_of_orderOf_eq_two (hw : orderOf w = 2) :
    Module.finrank (fixedField (Subgroup.zpowers w)) F = 2 := by
  rw [Subgroup.finrank_fixedField_eq_card, Nat.card_zpowers, hw]

/-- **The fixed field of a bielliptic involution is an elliptic subfield of index two**, by Artin's
theorem, so a function field of genus at least two with a bielliptic involution is bielliptic (LMFDB
`ag.bielliptic_curve`, the second condition implies the first). -/
lemma IsBiellipticInvolution.isBiellipticFunctionField (hw : IsBiellipticInvolution k w)
    (hg : 2 ≤ genus k F) : IsBiellipticFunctionField k F :=
  ⟨hg, _, hw.2, finrank_fixedField_zpowers_of_orderOf_eq_two hw.1⟩

variable [PerfectField k] in
/-- **A subfield of prime index of another genus lies below a separable extension**: over a perfect
field `k`, if `E` is a subfield of the function field `F` with `[F : E]` prime and `g(E) ≠ g(F)`,
then `F / E` is separable. Otherwise `F / E` would be purely inseparable of degree the
characteristic `p`, so that `E` would contain, hence be, the subfield `F^p` of `p`-th powers, which
is isomorphic to `F` through the Frobenius map and has the genus of `F`. -/
lemma isSeparable_of_genus_ne (hF : IsFunctionField k F) {E : IntermediateField k F}
    (hE : genus k E ≠ genus k F) (hprime : (Module.finrank E F).Prime) :
    Algebra.IsSeparable E F := by
  have : FiniteDimensional E F := Module.finite_of_finrank_pos hprime.pos
  rcases ExpChar.exists F with ⟨p, hp⟩
  by_contra hsep
  cases (inferInstance : ExpChar F p) with
  | zero => exact hsep inferInstance
  | prime hpp =>
    have : ExpChar k p := (algebraMap k F).expChar (algebraMap k F).injective p
    have : ExpChar E p := (algebraMap E F).expChar (algebraMap E F).injective p
    have hmul : (Field.finSepDegree E F * Field.finInsepDegree E F).Prime := by
      rwa [Field.finSepDegree_mul_finInsepDegree]
    rcases Nat.prime_mul_iff.mp hmul with ⟨-, h⟩ | ⟨-, h⟩
    · exact hsep ((isSeparable_iff_finInsepDegree_eq_one E F).mpr h)
    have : IsPurelyInseparable E F := isPurelyInseparable_of_finSepDegree_eq_one h
    rcases IsPurelyInseparable.finrank_eq_pow E F p with ⟨n, hn⟩
    have hpE : Module.finrank E F = p := (hprime.pow_eq_iff.mp hn.symm).1.symm
    have hpow (x : F) : x ^ p ∈ E := by
      rcases IsPurelyInseparable.minpoly_eq_X_pow_sub_C E p x with ⟨m, y, hm⟩
      have hle : p ^ m ≤ p := by
        have h : (minpoly E x).natDegree ≤ Module.finrank E F := minpoly.natDegree_le x
        rwa [hm, Polynomial.natDegree_X_pow_sub_C, hpE] at h
      have hx : x ^ p ^ m = algebraMap E F y := by
        have h : Polynomial.aeval x (minpoly E x) = 0 := minpoly.aeval E x
        rwa [hm, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
        ((Nat.pow_le_pow_iff_right hpp.one_lt).mp (hle.trans_eq (pow_one p).symm)) with rfl | rfl
      · rw [pow_zero, pow_one] at hx
        rw [hx]
        exact pow_mem y.2 p
      · rw [pow_one] at hx
        rw [hx]
        exact y.2
    have hle : frobeniusPowers k F p 1 ≤ E := fun z hz ↦ by
      rcases (mem_frobeniusPowers k F p 1 z).mp hz with ⟨x, rfl⟩
      rw [pow_one]
      exact hpow x
    have hfin : Module.finrank (frobeniusPowers k F p 1) F = p := by
      have h : Module.finrank (frobenius F p).fieldRange F = p := hF.finrank_fieldRange_frobenius p
      rwa [← iterateFrobenius_one, ← frobeniusPowers_toSubfield k F p 1] at h
    have : FiniteDimensional (frobeniusPowers k F p 1) F :=
      Module.finite_of_finrank_pos (hfin.symm ▸ hpp.pos)
    exact hE (eq_of_le_of_finrank_eq' hle (hfin.trans hpE.symm) ▸ genus_eq_of_ringEquiv
      (iterateFrobeniusEquiv k p 1) (iterateFrobeniusEquivPowers k F p 1)
      (iterateFrobeniusEquivPowers_algebraMap k F p 1))

variable [PerfectField k] in
/-- **An elliptic subfield of index two is the fixed field of a bielliptic involution** over a
perfect field (LMFDB `ag.bielliptic_curve`, the first condition implies the second): `F / E` is
separable since `E` has genus one and `F` genus at least two, so it is a quadratic Galois extension,
and its nontrivial automorphism has fixed field `E` by Artin's theorem. -/
lemma IsBiellipticFunctionField.exists_isBiellipticInvolution (hF : IsFunctionField k F)
    (h : IsBiellipticFunctionField k F) : ∃ w : F ≃ₐ[k] F, IsBiellipticInvolution k w := by
  rcases h with ⟨hg, E, hE, hEF⟩
  have : FiniteDimensional E F := Module.finite_of_finrank_pos (hEF ▸ two_pos)
  have : Algebra.IsSeparable E F :=
    isSeparable_of_genus_ne hF (hE.genus_eq_one.trans_ne (by omega)) (hEF ▸ Nat.prime_two)
  have : Algebra.IsQuadraticExtension E F := ⟨hEF⟩
  have hcard : Nat.card (F ≃ₐ[E] F) = 2 := (IsGalois.card_aut_eq_finrank E F).trans hEF
  have : Nontrivial (F ≃ₐ[E] F) := Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ one_lt_two)
  rcases exists_ne (1 : F ≃ₐ[E] F) with ⟨σ, hσ⟩
  have hσ₂ : orderOf (σ.restrictScalars k) = 2 := by
    rw [← AlgEquiv.restrictScalarsHom_apply, orderOf_injective _
      (AlgEquiv.restrictScalarsHom_injective k) σ]
    exact orderOf_eq_prime (hcard ▸ pow_card_eq_one') hσ
  refine ⟨σ.restrictScalars k, hσ₂, ?_⟩
  have hle : E ≤ fixedField (Subgroup.zpowers (σ.restrictScalars k)) := fun x hx ↦
    (mem_fixedField_zpowers_iff _ x).mpr (σ.commutes ⟨x, hx⟩)
  exact eq_of_le_of_finrank_eq' hle
    (hEF.trans (finrank_fixedField_zpowers_of_orderOf_eq_two hσ₂).symm) ▸ hE

variable [PerfectField k] in
/-- **The first two conditions for a bielliptic curve are equivalent** (LMFDB `ag.bielliptic_curve`)
over a perfect field: a function field of genus at least two is bielliptic, that is contains an
elliptic subfield of index two, if and only if it has a bielliptic involution. -/
lemma isBiellipticFunctionField_iff_exists_isBiellipticInvolution (hF : IsFunctionField k F) :
    IsBiellipticFunctionField k F ↔ 2 ≤ genus k F ∧ ∃ w : F ≃ₐ[k] F, IsBiellipticInvolution k w :=
  ⟨fun h ↦ ⟨h.1, h.exists_isBiellipticInvolution hF⟩, fun ⟨hg, _, hw⟩ ↦
    hw.isBiellipticFunctionField hg⟩

variable [IsAlgClosed k] in
lemma isBiellipticInvolution_iff (hF : IsFunctionField k F) :
    IsBiellipticInvolution k w ↔ orderOf w = 2 ∧ genus k (fixedField (Subgroup.zpowers w)) = 1 :=
  ⟨fun h ↦ ⟨h.1, h.2.genus_eq_one⟩, fun ⟨hw, hg⟩ ↦
    have : Finite (Subgroup.zpowers w) := finite_zpowers.mpr (orderOf_pos_iff.mp (hw ▸ two_pos))
    ⟨hw, isEllipticFunctionField_of_genus_eq_one (hF.fixedField _) hg⟩⟩

variable [IsAlgClosed k] in
lemma ramificationIdx_fixedField_zpowers_dvd_two (hF : IsFunctionField k F) (hw : orderOf w = 2)
    (P : Place k F) : P.ramificationIdx (fixedField (Subgroup.zpowers w)) ∣ 2 := by
  have : Finite (Subgroup.zpowers w) := finite_zpowers.mpr (orderOf_pos_iff.mp (hw ▸ two_pos))
  rw [← Place.ramificationIdxIn_eq_ramificationIdx rfl,
    ← Subgroup.natCard_stabilizer_eq_ramificationIdxIn P hF, ← hw,
    ← w.card_algEquiv_fixedField_zpowers]
  exact Subgroup.card_subgroup_dvd_card _

variable [IsAlgClosed k] in
lemma ramificationIdx_fixedField_zpowers_eq_two_iff (hF : IsFunctionField k F) (hw : orderOf w = 2)
    (P : Place k F) : P.ramificationIdx (fixedField (Subgroup.zpowers w)) = 2 ↔ w • P = P := by
  have : Finite (Subgroup.zpowers w) := finite_zpowers.mpr (orderOf_pos_iff.mp (hw ▸ two_pos))
  rw [← Place.ramificationIdxIn_eq_ramificationIdx rfl,
    ← Subgroup.natCard_stabilizer_eq_ramificationIdxIn P hF, ← hw,
    ← w.card_algEquiv_fixedField_zpowers, Subgroup.card_eq_iff_eq_top, ← top_le_iff,
    ← w.zpowers_toFixedFieldAlgEquiv_eq_top, Subgroup.zpowers_le, mem_stabilizer_iff]
  rfl

variable [IsAlgClosed k] [Finite (Subgroup.zpowers w)] in
lemma fixedBy_eq_support_tameDifferent (hF : IsFunctionField k F) (hw : orderOf w = 2) :
    fixedBy (Place k F) w =
      (Divisor.tameDifferent k F (hF.fixedField (Subgroup.zpowers w))).support := by
  ext P
  have hcoeff : Divisor.tameDifferent k F (hF.fixedField (Subgroup.zpowers w)) P =
      (P.ramificationIdx (fixedField (Subgroup.zpowers w)) : ℤ) - 1 :=
    Divisor.coeff_tameDifferent k F _ P
  rw [mem_fixedBy, Finset.mem_coe, Finsupp.mem_support_iff, hcoeff,
    ← ramificationIdx_fixedField_zpowers_eq_two_iff hF hw P]
  rcases (Nat.dvd_prime Nat.prime_two).mp (ramificationIdx_fixedField_zpowers_dvd_two hF hw P)
    with he | he <;> simp [he]

variable [IsAlgClosed k] in
lemma finite_fixedBy (hF : IsFunctionField k F) (hw : orderOf w = 2) :
    (fixedBy (Place k F) w).Finite :=
  have : Finite (Subgroup.zpowers w) := finite_zpowers.mpr (orderOf_pos_iff.mp (hw ▸ two_pos))
  (fixedBy_eq_support_tameDifferent hF hw).symm ▸ Finset.finite_toSet _

variable [IsAlgClosed k] [Finite (Subgroup.zpowers w)] in
lemma degree_tameDifferent_fixedField_zpowers (hF : IsFunctionField k F) (hw : orderOf w = 2) :
    Divisor.degree (Divisor.tameDifferent k F (hF.fixedField (Subgroup.zpowers w))) =
      (fixedBy (Place k F) w).ncard := by
  rw [Divisor.degree_apply_of_isAlgClosed hF, fixedBy_eq_support_tameDifferent hF hw,
    Set.ncard_coe_finset, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine Finset.sum_congr rfl fun P hP ↦ (Divisor.coeff_tameDifferent k F _ P).trans ?_
  rw [(ramificationIdx_fixedField_zpowers_eq_two_iff hF hw P).mpr
    ((Set.ext_iff.mp (fixedBy_eq_support_tameDifferent hF hw) P).mpr hP)]
  norm_num

variable [IsAlgClosed k] in
/-- **The Riemann–Hurwitz count of the fixed places of an involution**: over an algebraically closed
field of characteristic other than two, an automorphism `w` of order two of a function field `F` of
genus `g`, whose fixed field `F^w` has genus `g'`, fixes exactly `2g + 2 - 4g'` places of `F`. The
ramification of `F / F^w` is tame of index two at the fixed places and trivial elsewhere, so the
Hurwitz genus formula reads `2g - 2 = 2(2g' - 2) + r` for `r` fixed places. -/
lemma ncard_fixedBy_add_four_mul_genus (hk : ringChar k ≠ 2) (hF : IsFunctionField k F)
    (hw : orderOf w = 2) : (fixedBy (Place k F) w).ncard +
      4 * genus k (fixedField (Subgroup.zpowers w)) = 2 * genus k F + 2 := by
  have : Finite (Subgroup.zpowers w) := finite_zpowers.mpr (orderOf_pos_iff.mp (hw ▸ two_pos))
  have hFw : IsFunctionField k (fixedField (Subgroup.zpowers w)) := hF.fixedField _
  have htame (P : Place k F) : P.IsTame k (fixedField (Subgroup.zpowers w)) := by
    refine (P.isTame_iff_not_dvd_ramificationIdx k _ hFw (ringChar k)).mpr fun h ↦ ?_
    rcases (Nat.dvd_prime Nat.prime_two).mp
      (h.trans (ramificationIdx_fixedField_zpowers_dvd_two hF hw P)) with h₁ | h₂
    · exact CharP.ringChar_ne_one h₁
    · exact hk h₂
  have h : 2 * (genus k F : ℤ) - 2 = geometricDegree (fixedField (Subgroup.zpowers w)) k F *
      (2 * genus k (fixedField (Subgroup.zpowers w)) - 2) +
        Divisor.degree (Divisor.tameDifferent k F hFw) :=
    (two_mul_genus_sub_two_eq_iff_forall_isTame hFw hF isIntegrallyClosedIn_of_isAlgClosed
      isIntegrallyClosedIn_of_isAlgClosed).mpr htame
  rw [geometricDegree_eq_finrank, finrank_fixedField_zpowers_of_orderOf_eq_two hw,
    degree_tameDifferent_fixedField_zpowers hF hw] at h
  omega

variable [IsAlgClosed k] in
/-- **An involution is bielliptic if and only if it has exactly `2g - 2` fixed places** (LMFDB
`ag.bielliptic_curve`, the second and third conditions), over an algebraically closed field of
characteristic other than two, for a function field of genus `g`: by the Riemann–Hurwitz count, the
fixed field has genus one exactly when there are `2g - 2` fixed places. -/
lemma isBiellipticInvolution_iff_ncard_fixedBy (hk : ringChar k ≠ 2) (hF : IsFunctionField k F)
    (hw : orderOf w = 2) :
    IsBiellipticInvolution k w ↔ (fixedBy (Place k F) w).ncard = 2 * genus k F - 2 := by
  have h : (fixedBy (Place k F) w).ncard + 4 * genus k (fixedField (Subgroup.zpowers w)) =
      2 * genus k F + 2 :=
    ncard_fixedBy_add_four_mul_genus hk hF hw
  rw [isBiellipticInvolution_iff hF, and_iff_right hw]
  omega

variable [IsAlgClosed k] in
/-- **The first and third conditions for a bielliptic curve are equivalent** (LMFDB
`ag.bielliptic_curve`) over an algebraically closed field of characteristic other than two: a
function field of genus `g ≥ 2` is bielliptic if and only if it has an automorphism of order two
with exactly `2g - 2` fixed places. -/
lemma isBiellipticFunctionField_iff_exists_ncard_fixedBy (hk : ringChar k ≠ 2)
    (hF : IsFunctionField k F) : IsBiellipticFunctionField k F ↔ 2 ≤ genus k F ∧
      ∃ w : F ≃ₐ[k] F, orderOf w = 2 ∧ (fixedBy (Place k F) w).ncard = 2 * genus k F - 2 :=
  (isBiellipticFunctionField_iff_exists_isBiellipticInvolution hF).trans <| and_congr_right fun _ ↦
    exists_congr fun _ ↦ ⟨fun h ↦ ⟨h.1, (isBiellipticInvolution_iff_ncard_fixedBy hk hF h.1).mp h⟩,
      fun h ↦ (isBiellipticInvolution_iff_ncard_fixedBy hk hF h.1).mpr h.2⟩

variable [IsAlgClosed k] in
/-- **An involution in characteristic two has at most `g + 1 - 2g'` fixed places**: over an
algebraically closed field of characteristic two, an automorphism `w` of order two of a function
field `F` of genus `g`, whose fixed field has genus `g'`, fixes `r` places with `2r + 4g' ≤ 2g + 2`.
Each fixed place is wildly ramified of index two, so it contributes at least two to the different of
`F / F^w`, and the Hurwitz genus formula gives `2g - 2 ≥ 2(2g' - 2) + 2r`. -/
lemma two_mul_ncard_fixedBy_add_four_mul_genus_le (hk : ringChar k = 2) (hF : IsFunctionField k F)
    (hw : orderOf w = 2) : 2 * (fixedBy (Place k F) w).ncard +
      4 * genus k (fixedField (Subgroup.zpowers w)) ≤ 2 * genus k F + 2 := by
  have : Finite (Subgroup.zpowers w) := finite_zpowers.mpr (orderOf_pos_iff.mp (hw ▸ two_pos))
  have hFw : IsFunctionField k (fixedField (Subgroup.zpowers w)) := hF.fixedField _
  have : CharP k 2 := ringChar.of_eq hk
  have hle : 2 • Divisor.tameDifferent k F hFw ≤ Divisor.different k F hFw := by
    refine Finsupp.le_def.mpr fun P ↦ ?_
    have h₀ : Divisor.tameDifferent k F hFw P =
        (P.ramificationIdx (fixedField (Subgroup.zpowers w)) : ℤ) - 1 :=
      Divisor.coeff_tameDifferent k F hFw P
    have h₁ : (P.ramificationIdx (fixedField (Subgroup.zpowers w)) : ℤ) ≤
        Divisor.different k F hFw P + 1 :=
      Divisor.ramificationIdx_le_coeff_different_add_one k F hFw P
    rw [Finsupp.smul_apply, h₀, nsmul_eq_mul]
    rcases (Nat.dvd_prime Nat.prime_two).mp (ramificationIdx_fixedField_zpowers_dvd_two hF hw P)
      with he | he
    · rw [he] at h₁ ⊢
      omega
    · have h₂ :
          (P.ramificationIdx (fixedField (Subgroup.zpowers w)) : ℤ) ≤ Divisor.different k F hFw P :=
        (Divisor.ramificationIdx_le_coeff_different_iff hFw P).mpr fun h ↦
          (P.isTame_iff_not_dvd_ramificationIdx k _ hFw 2).mp h (he ▸ dvd_rfl)
      rw [he] at h₂ ⊢
      omega
  have hdeg : Divisor.degree (2 • Divisor.tameDifferent k F hFw) ≤
      Divisor.degree (Divisor.different k F hFw) :=
    Divisor.degree_le_of_le hle
  rw [map_nsmul, degree_tameDifferent_fixedField_zpowers hF hw, nsmul_eq_mul] at hdeg
  have h : 2 * (genus k F : ℤ) - 2 = geometricDegree (fixedField (Subgroup.zpowers w)) k F *
      (2 * genus k (fixedField (Subgroup.zpowers w)) - 2) +
        Divisor.degree (Divisor.different k F hFw) :=
    hurwitz_genus_formula_geometricDegree hFw hF isIntegrallyClosedIn_of_isAlgClosed
      isIntegrallyClosedIn_of_isAlgClosed
  rw [geometricDegree_eq_finrank, finrank_fixedField_zpowers_of_orderOf_eq_two hw] at h
  omega

variable [IsAlgClosed k] in
/-- **In characteristic two a bielliptic involution has at most `g - 1` fixed places**: over an
algebraically closed field of characteristic two, a bielliptic involution of a function field of
genus `g` fixes finitely many places, at most `g - 1`, so that for `g ≥ 2` it has fewer than the
`2g - 2` fixed places of the LMFDB's third condition (`ag.bielliptic_curve`). -/
lemma IsBiellipticInvolution.encard_fixedBy_add_one_le (hk : ringChar k = 2)
    (hF : IsFunctionField k F) (hw : IsBiellipticInvolution k w) :
    (fixedBy (Place k F) w).encard + 1 ≤ genus k F := by
  have h : 2 * (fixedBy (Place k F) w).ncard + 4 * genus k (fixedField (Subgroup.zpowers w)) ≤
      2 * genus k F + 2 :=
    two_mul_ncard_fixedBy_add_four_mul_genus_le hk hF hw.1
  rw [hw.2.genus_eq_one] at h
  rw [← (finite_fixedBy hF hw.1).cast_ncard_eq]
  norm_cast
  omega

end LeanBridge
