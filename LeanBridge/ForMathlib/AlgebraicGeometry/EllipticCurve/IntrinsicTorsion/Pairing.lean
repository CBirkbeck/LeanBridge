import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.IntrinsicTorsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Sum
import TauCeti.FieldTheory.FunctionField.Divisor.WeilReciprocity

/-!
# The intrinsic pairing of an elliptic curve

For torsion points `P` and `Q` of an elliptic curve `E` over a field `k`, the intrinsic pairing of
Yamazaki et al. (arXiv:2512.00787) is `⟨P, Q⟩ = f(D) ⊗ 1/n` in `kˣ ⊗ ℚ/ℤ`, for admissible data: a
nonzero integer `n` with `nP = O`, a function `f` with divisor `n(P) - n(O)` and a divisor `D`
linearly equivalent to `(Q) - (O)` whose support avoids `P` and `O`
(`WeierstrassCurve.Affine.IsIntrinsicPairingDatum`). This file proves, with Weil reciprocity on the
function field of `E` (Tau Ceti's `TauCeti.Divisor.eval_principal_comm`), that the value does not
depend on the data and that the pairing is symmetric and biadditive, so that the intrinsic subgroup
is a subgroup.

*Independence of `D`.* For admissible `D` and `D'`, the divisor `D - D'` is that of a function `g`
whose divisor avoids `P` and `O`, the support of the divisor of `f`. So
`f(D) / f(D') = f(div g) = g(div f) = g((P) - (O)) ^ n` by Weil reciprocity, which vanishes in
`kˣ ⊗ ℚ/ℤ` after `⊗ 1/n`.

*Symmetry.* Take `n` killing `P` and `Q`, functions `f` and `g` with divisors `n(P) - n(O)` and
`n(Q) - n(O)`, and divisors `D ~ (Q) - (O)` and `D' ~ (P) - (O)` with disjoint supports, avoiding
`P, O` and `Q, O`. If `D' = (P) - (O) + div z` and `D = (Q) - (O) + div z'`, the functions
`F = f z ^ n` and `G = g z' ^ n` have divisors `n D'` and `n D`, with disjoint supports, so
`F(D) ^ n = G(D') ^ n` by Weil reciprocity. As `F(D) = f(D) z(D) ^ n`, this gives
`f(D) ⊗ 1/n = g(D') ⊗ 1/n`, the torsion of `kˣ` vanishing in `kˣ ⊗ ℚ/ℤ`.

*Biadditivity.* If `D` and `D'` are admissible for `⟨P, Q⟩` and `⟨P, R⟩` with the same `n` and `f`,
then `D + D'` is admissible for `⟨P, Q + R⟩`, as `(Q + R) - (Q) - (R) + (O)` is principal; and
`f(D + D') = f(D) f(D')`. Additivity in `P` follows by symmetry.

## Main definitions

* `WeierstrassCurve.Affine.intrinsicPairing` (LMFDB `ec.intrinsic_torsion`): the intrinsic pairing
  `⟨P, Q⟩` of two torsion points.
* `WeierstrassCurve.Affine.intrinsicPairingHom` (LMFDB `ec.intrinsic_torsion`): the intrinsic
  pairing, as a biadditive map.
* `WeierstrassCurve.Affine.intrinsicSubgroup` (LMFDB `ec.intrinsic_torsion`): the intrinsic
  subgroup, the torsion points pairing trivially with all torsion points.

## Main results

* `WeierstrassCurve.Affine.IsIntrinsicPairingDatum.intrinsicPairingValue_congr`: the value of the
  intrinsic pairing does not depend on the data `n`, `f` and `D`.
* `WeierstrassCurve.Affine.IsIntrinsicPairingDatum.intrinsicPairing_eq`: the intrinsic pairing is
  its value at any admissible data.
* `WeierstrassCurve.Affine.intrinsicPairing_comm`: the intrinsic pairing is symmetric.
* `WeierstrassCurve.Affine.intrinsicPairing_add_right` and
  `WeierstrassCurve.Affine.intrinsicPairing_add_left`: it is biadditive.
* `WeierstrassCurve.Affine.mem_intrinsicTorsion_iff`: a torsion point is in the set
  `WeierstrassCurve.Affine.intrinsicTorsion` if and only if it pairs trivially with all torsion
  points.
* `WeierstrassCurve.Affine.coe_intrinsicSubgroup`: the intrinsic subgroup is the set
  `WeierstrassCurve.Affine.intrinsicTorsion`.

## References

* T. Yamazaki et al., arXiv:2512.00787, for the intrinsic pairing.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.3.5 and Exercise 2.11.
-/

open TauCeti TensorProduct

variable {G : Type*} [CommGroup G] {x y : G} {F : Type*} [Field F] [DecidableEq F]
  {W : WeierstrassCurve.Affine F} [W.IsElliptic] {P Q R : W.Point} {n : ℤ}
  {f g z : W.FunctionFieldˣ} {D D' : Divisor F W.FunctionField}
  (S T U : AddCommGroup.torsion W.Point)

lemma Additive.ofMul_tmul_eq_of_zpow_eq (hn : n ≠ 0) (h : x ^ n = y ^ n) (t : AddCircle (1 : ℚ)) :
    Additive.ofMul x ⊗ₜ[ℤ] t = Additive.ofMul y ⊗ₜ[ℤ] t := by
  rcases QuotientAddGroup.mk_surjective t with ⟨q, rfl⟩
  have hq : (q : AddCircle (1 : ℚ)) = n • ((q / n : ℚ) : AddCircle (1 : ℚ)) := by
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ q (Int.cast_ne_zero.mpr hn)]
  rw [← sub_eq_zero, ← sub_tmul, ← ofMul_div, hq, ← smul_tmul, ← ofMul_zpow, div_zpow, h,
    div_self', ofMul_one, zero_tmul]

variable (x) in
lemma Additive.ofMul_zpow_tmul_inv_eq_zero (hn : n ≠ 0) :
    Additive.ofMul (x ^ n) ⊗ₜ[ℤ] (((n : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ)) = 0 := by
  rw [ofMul_zpow, smul_tmul, ← AddCircle.coe_zsmul, zsmul_eq_mul,
    mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn), AddCircle.coe_period, tmul_zero]

namespace WeierstrassCurve.Affine

variable (Q) in
lemma exists_isIntrinsicPairingDatum_of_principal_eq (hn : n ≠ 0) (hP : n • P = 0)
    (hf : Divisor.principal W.isFunctionField f = n • W.ofPointSubInfinity P)
    (s : Finset (Place F W.FunctionField)) :
    ∃ D, IsIntrinsicPairingDatum P Q n f D ∧ Disjoint D.support s := by
  classical
  rcases Divisor.exists_linearlyEquivalent_disjoint_support W.isFunctionField
    (W.ofPointSubInfinity Q) (insert (W.pointEquivDegreeOnePlace P).1 (insert (Place.infinity W) s))
    with ⟨D, hD, hdisj⟩
  rw [Finset.disjoint_insert_right, Finset.disjoint_insert_right] at hdisj
  rcases (Divisor.linearlyEquivalent_iff W.isFunctionField).mp hD with ⟨z, hz⟩
  exact ⟨D, ⟨hn, hP, hf, ⟨z⁻¹, by rw [Divisor.principal_inv, hz, neg_sub]⟩, hdisj.1, hdisj.2.1⟩,
    hdisj.2.2⟩

namespace IsIntrinsicPairingDatum

/-- **The value of the intrinsic pairing does not depend on the data** `(n, f, D)` (LMFDB
`ec.intrinsic_torsion`). It does not depend on `n` and `f`
(`WeierstrassCurve.Affine.IsIntrinsicPairingDatum.intrinsicPairingValue_eq`), nor on `D`, by Weil
reciprocity: for `(n, f, D)` and `(n, f, D')` admissible, `D - D'` is the divisor of a function `g`
whose divisor avoids that of `f`, and `f(D) / f(D') = f(div g) = g(div f) = g((P) - (O)) ^ n`, which
vanishes after `⊗ 1/n`. -/
lemma intrinsicPairingValue_congr (h : IsIntrinsicPairingDatum P Q n f D) {n' : ℤ}
    {f' : W.FunctionFieldˣ} (h' : IsIntrinsicPairingDatum P Q n' f' D') :
    W.intrinsicPairingValue n f D = W.intrinsicPairingValue n' f' D' := by
  have h'' : IsIntrinsicPairingDatum P Q n f D' := ⟨h.ne_zero, h.zsmul_eq_zero, h.principal_eq,
    h'.exists_principal_eq, h'.notMem_support, h'.infinity_notMem_support⟩
  rcases h.exists_principal_eq with ⟨z, hz⟩
  rcases h'.exists_principal_eq with ⟨z', hz'⟩
  have hg : Divisor.principal W.isFunctionField (z / z') = D - D' := by
    rw [Divisor.principal_div, hz, hz', sub_sub_sub_cancel_right]
  have hdisj : Disjoint (Divisor.principal W.isFunctionField f).support
      (Divisor.principal W.isFunctionField (z / z')).support :=
    hg ▸ ((Divisor.isUnitAtSupport_iff_disjoint W.isFunctionField _ f).mp
      (h.isUnitAtSupport.sub h''.isUnitAtSupport)).symm
  have hval : D.eval f = D'.eval f * (W.ofPointSubInfinity P).eval (z / z') ^ n := by
    rw [← Divisor.eval_zsmul, ← h.principal_eq,
      ← Divisor.eval_principal_comm W.isFunctionField hdisj, hg, Divisor.eval_sub, mul_div_cancel]
  rw [← h''.intrinsicPairingValue_eq h', intrinsicPairingValue, intrinsicPairingValue, hval,
    ofMul_mul, add_tmul, Additive.ofMul_zpow_tmul_inv_eq_zero _ h.ne_zero, add_zero]

lemma principal_mul_zpow (h : IsIntrinsicPairingDatum P Q n f D)
    (hz : Divisor.principal W.isFunctionField z = D' - W.ofPointSubInfinity P) :
    Divisor.principal W.isFunctionField (f * z ^ n) = n • D' := by
  rw [Divisor.principal_mul, Divisor.principal_zpow, h.principal_eq, hz, ← smul_add,
    add_sub_cancel]

lemma intrinsicPairingValue_mul_zpow (h : IsIntrinsicPairingDatum P Q n f D)
    (hz : Divisor.principal W.isFunctionField z = D' - W.ofPointSubInfinity P)
    (hD : Disjoint D.support D'.support) :
    W.intrinsicPairingValue n (f * z ^ n) D = W.intrinsicPairingValue n f D := by
  have hu : D.IsUnitAtSupport (f * z ^ n) :=
    (Divisor.isUnitAtSupport_iff_disjoint W.isFunctionField D _).mpr <|
      hD.mono_right (h.principal_mul_zpow hz ▸ Finsupp.support_smul)
  have hz' : D.IsUnitAtSupport (z ^ n) := mul_div_cancel_left f (z ^ n) ▸ hu.div h.isUnitAtSupport
  rw [intrinsicPairingValue, intrinsicPairingValue, Divisor.eval_mul h.isUnitAtSupport hz',
    Divisor.eval_zpow, ofMul_mul, add_tmul, Additive.ofMul_zpow_tmul_inv_eq_zero _ h.ne_zero,
    add_zero]

lemma intrinsicPairingValue_comm (h : IsIntrinsicPairingDatum P Q n f D)
    (h' : IsIntrinsicPairingDatum Q P n g D') (hD : Disjoint D.support D'.support) :
    W.intrinsicPairingValue n f D = W.intrinsicPairingValue n g D' := by
  rcases h'.exists_principal_eq with ⟨z, hz⟩
  rcases h.exists_principal_eq with ⟨z', hz'⟩
  have hw : D.eval (f * z ^ n) ^ n = D'.eval (g * z' ^ n) ^ n := by
    rw [← Divisor.eval_zsmul, ← Divisor.eval_zsmul, ← h.principal_mul_zpow hz,
      ← h'.principal_mul_zpow hz']
    refine Divisor.eval_principal_comm W.isFunctionField ?_
    rw [h.principal_mul_zpow hz, h'.principal_mul_zpow hz']
    exact (hD.symm.mono_left Finsupp.support_smul).mono_right Finsupp.support_smul
  rw [← h.intrinsicPairingValue_mul_zpow hz hD, ← h'.intrinsicPairingValue_mul_zpow hz' hD.symm,
    intrinsicPairingValue, intrinsicPairingValue]
  exact Additive.ofMul_tmul_eq_of_zpow_eq h.ne_zero hw _

lemma add_right (h : IsIntrinsicPairingDatum P Q n f D) (h' : IsIntrinsicPairingDatum P R n f D') :
    IsIntrinsicPairingDatum P (Q + R) n f (D + D') := by
  classical
  rcases h.exists_principal_eq with ⟨z, hz⟩
  rcases h'.exists_principal_eq with ⟨z', hz'⟩
  rcases W.exists_principal_eq_ofPoint_add_sub Q R with ⟨w, hw⟩
  refine ⟨h.ne_zero, h.zsmul_eq_zero, h.principal_eq, ⟨z * z' / w, ?_⟩, fun hP ↦ ?_, fun hO ↦ ?_⟩
  · rw [Divisor.principal_div, Divisor.principal_mul, hz, hz', hw, ofPointSubInfinity,
      ofPointSubInfinity, ofPointSubInfinity]
    abel
  · exact (Finset.mem_union.mp (Finsupp.support_add hP)).elim h.notMem_support h'.notMem_support
  · exact (Finset.mem_union.mp (Finsupp.support_add hO)).elim h.infinity_notMem_support
      h'.infinity_notMem_support

end IsIntrinsicPairingDatum

variable (W) in
/-- The **intrinsic pairing** `⟨P, Q⟩` (LMFDB `ec.intrinsic_torsion`) of two torsion points `P` and
`Q` of an elliptic curve `E` over a field `k`, in `kˣ ⊗ ℚ/ℤ`: the value `f(D) ⊗ 1/n` at data
`(n, f, D)` admissible for `P` and `Q` (`WeierstrassCurve.Affine.IsIntrinsicPairingDatum`), which
exist (`WeierstrassCurve.Affine.exists_isIntrinsicPairingDatum`). The value does not depend on the
data chosen (`WeierstrassCurve.Affine.IsIntrinsicPairingDatum.intrinsicPairing_eq`). -/
noncomputable def intrinsicPairing : Additive Fˣ ⊗[ℤ] AddCircle (1 : ℚ) :=
  W.intrinsicPairingValue (exists_isIntrinsicPairingDatum T.1 S.2).choose
    (exists_isIntrinsicPairingDatum T.1 S.2).choose_spec.choose
    (exists_isIntrinsicPairingDatum T.1 S.2).choose_spec.choose_spec.choose

variable {S T} in
/-- **The intrinsic pairing is its value at any admissible data** (LMFDB `ec.intrinsic_torsion`), as
the value does not depend on the data. -/
lemma IsIntrinsicPairingDatum.intrinsicPairing_eq (h : IsIntrinsicPairingDatum S T n f D) :
    W.intrinsicPairing S T = W.intrinsicPairingValue n f D :=
  (exists_isIntrinsicPairingDatum T.1 S.2).choose_spec.choose_spec.choose_spec
    |>.intrinsicPairingValue_congr h

/-- **The intrinsic pairing is symmetric** (LMFDB `ec.intrinsic_torsion`), by Weil reciprocity: for
`n` killing `P` and `Q` and admissible data `(n, f, D)` and `(n, g, D')` for `⟨P, Q⟩` and `⟨Q, P⟩`
with `D` and `D'` of disjoint supports, `f(D) ⊗ 1/n = g(D') ⊗ 1/n`. -/
lemma intrinsicPairing_comm : W.intrinsicPairing S T = W.intrinsicPairing T S := by
  rcases exists_isIntrinsicPairingDatum T.1 S.2 with ⟨m, u, E, h⟩
  rcases exists_isIntrinsicPairingDatum S.1 T.2 with ⟨m', v, E', h'⟩
  have hm : m * m' ≠ 0 := mul_ne_zero h.ne_zero h'.ne_zero
  have hS : (m * m') • S.1 = 0 := by rw [mul_comm, mul_zsmul, h.zsmul_eq_zero, zsmul_zero]
  have hT : (m * m') • T.1 = 0 := by rw [mul_zsmul, h'.zsmul_eq_zero, zsmul_zero]
  have hu : Divisor.principal W.isFunctionField (u ^ m') = (m * m') • W.ofPointSubInfinity S.1 := by
    rw [Divisor.principal_zpow, h.principal_eq, smul_smul, mul_comm]
  have hv : Divisor.principal W.isFunctionField (v ^ m) = (m * m') • W.ofPointSubInfinity T.1 := by
    rw [Divisor.principal_zpow, h'.principal_eq, smul_smul]
  rcases exists_isIntrinsicPairingDatum_of_principal_eq T.1 hm hS hu ∅ with ⟨D₁, h₁, -⟩
  rcases exists_isIntrinsicPairingDatum_of_principal_eq S.1 hm hT hv D₁.support with ⟨D₂, h₂, hD⟩
  rw [h₁.intrinsicPairing_eq, h₂.intrinsicPairing_eq]
  exact h₁.intrinsicPairingValue_comm h₂ hD.symm

/-- **The intrinsic pairing is additive in the second point** (LMFDB `ec.intrinsic_torsion`): if
`(n, f, D)` and `(n, f, D')` are admissible for `⟨P, Q⟩` and `⟨P, R⟩`, then `(n, f, D + D')` is
admissible for `⟨P, Q + R⟩`, and `f(D + D') = f(D) f(D')`. -/
lemma intrinsicPairing_add_right :
    W.intrinsicPairing S (T + U) = W.intrinsicPairing S T + W.intrinsicPairing S U := by
  rcases exists_isIntrinsicPairingDatum T.1 S.2 with ⟨m, u, E, h⟩
  rcases exists_isIntrinsicPairingDatum_of_principal_eq U.1 h.ne_zero h.zsmul_eq_zero
    h.principal_eq ∅ with ⟨E', h', -⟩
  rw [(h.add_right h').intrinsicPairing_eq, h.intrinsicPairing_eq, h'.intrinsicPairing_eq,
    intrinsicPairingValue, intrinsicPairingValue, intrinsicPairingValue, Divisor.eval_add,
    ofMul_mul, add_tmul]

/-- **The intrinsic pairing is additive in the first point** (LMFDB `ec.intrinsic_torsion`), by
symmetry. -/
lemma intrinsicPairing_add_left :
    W.intrinsicPairing (S + T) U = W.intrinsicPairing S U + W.intrinsicPairing T U := by
  rw [intrinsicPairing_comm (S + T), intrinsicPairing_add_right, intrinsicPairing_comm U,
    intrinsicPairing_comm U]

variable (W) in
/-- The **intrinsic pairing** `E(k)_tors × E(k)_tors → kˣ ⊗ ℚ/ℤ` (LMFDB `ec.intrinsic_torsion`) of
an elliptic curve `E` over a field `k`, as a biadditive map. -/
noncomputable def intrinsicPairingHom : AddCommGroup.torsion W.Point →+
    AddCommGroup.torsion W.Point →+ Additive Fˣ ⊗[ℤ] AddCircle (1 : ℚ) :=
  AddMonoidHom.mk' (fun S ↦ AddMonoidHom.mk' (W.intrinsicPairing S) (intrinsicPairing_add_right S))
    fun S T ↦ AddMonoidHom.ext <| intrinsicPairing_add_left S T

variable (W) in
/-- The **intrinsic subgroup** `E(k)_torsⁱˢ` (LMFDB `ec.intrinsic_torsion`) of an elliptic curve `E`
over a field `k`: the torsion points pairing trivially with all torsion points, the kernel of the
intrinsic pairing, as a subgroup of `E(k)`. Its points are those of the set
`WeierstrassCurve.Affine.intrinsicTorsion` (`WeierstrassCurve.Affine.coe_intrinsicSubgroup`). -/
noncomputable def intrinsicSubgroup : AddSubgroup W.Point :=
  W.intrinsicPairingHom.ker.map (AddCommGroup.torsion W.Point).subtype

/-- **A torsion point is in the intrinsic subgroup if and only if it pairs trivially with all
torsion points** (LMFDB `ec.intrinsic_torsion`): `WeierstrassCurve.Affine.intrinsicTorsion` asks for
the value to vanish at all admissible data, and the value does not depend on the data. -/
lemma mem_intrinsicTorsion_iff : S.1 ∈ W.intrinsicTorsion ↔ ∀ T, W.intrinsicPairing S T = 0 := by
  refine ⟨fun h T ↦ ?_, fun h ↦ ⟨S.2, fun Q hQ m u E hd ↦ ?_⟩⟩
  · rcases exists_isIntrinsicPairingDatum T.1 S.2 with ⟨m, u, E, hd⟩
    exact hd.intrinsicPairing_eq.trans (h.2 T.1 T.2 m u E hd)
  · exact hd.intrinsicPairing_eq.symm.trans (h ⟨Q, hQ⟩)

/-- **The intrinsic subgroup is the set `WeierstrassCurve.Affine.intrinsicTorsion`** (LMFDB
`ec.intrinsic_torsion`), the torsion points at which the value of the intrinsic pairing vanishes at
all admissible data, which is thus a subgroup. -/
lemma coe_intrinsicSubgroup : (W.intrinsicSubgroup : Set W.Point) = W.intrinsicTorsion := by
  ext P
  refine ⟨?_, fun hP ↦ ⟨⟨P, hP.1⟩, AddMonoidHom.mem_ker.mpr <| AddMonoidHom.ext <|
    (mem_intrinsicTorsion_iff ⟨P, hP.1⟩).mp hP, rfl⟩⟩
  rintro ⟨S, hS, rfl⟩
  exact (mem_intrinsicTorsion_iff S).mpr <| DFunLike.congr_fun <| AddMonoidHom.mem_ker.mp hS

end WeierstrassCurve.Affine
