import LeanBridge.ForMathlib.GroupTheory.SpecificGroups.Orthogonal
import LeanBridge.ForMathlib.GroupTheory.SpecificGroups.Unitary

/-!
# Conformal orthogonal and unitary groups

A similitude of a quadratic form `Q` on a vector space `V` over a field `F` is a linear automorphism
`g` of `V` that multiplies `Q` by a unit `c`, its multiplier: `Q (g v) = c Q v` for all `v`. The
similitudes form the conformal orthogonal group `GO(Q)`, and those of determinant `1` its subgroup
`GSO(Q)`. For `Q ≠ 0` the multiplier is unique, and it is a homomorphism `GO(Q) → Fˣ` whose kernel
is the orthogonal group `O(Q)` (Tau Ceti's `TauCeti.QuadraticMap.orthogonalGroup`); the scalar `a`
is a similitude of multiplier `a²`. In the same way, for a ring endomorphism `σ` of a field `K`, a
matrix `g ∈ GL_n(K)` is a `σ`-unitary similitude if `g (g.map σ)ᵀ = c • 1` for a unit `c`, which is
unique for `n ≥ 1`; over `𝔽_{q²}`, with `σ x = x ^ q`, these form `GU(n, q)`.

In LMFDB `group.lie_type`, with its recorded corrections, `GO(n, q)` is the conformal orthogonal
group of the standard quadratic form of dimension `n` over `𝔽_q` (Magma's `CO(n, q)`) and `GU(n, q)`
the conformal unitary group: `GO(2m + 1, q)`, `GO⁺(2m, q)` and `GO⁻(2m + 2, q)` are the groups `GO`
of `QuadraticForm.parabolicForm F m`, `QuadraticForm.hyperbolicForm F m` and
`QuadraticForm.ellipticForm F m`. The knowl defines `GSO(n, q)` only "in similar manner"; the
reading as the similitudes of determinant `1` is the LMFDB's: its `GSO(3, 3)`, `GSO(3, 5)` and
`GSO⁺(2, 5)` are `S₄`, `S₅` and `Q₈`, of orders `24`, `120` and `8`, while the scalars times
`SO(3, 5)` form a group of order `480`. The knowls `group.orthogonal` and `group.unitary` use the
names `GO(n, q)` and `GU(n, q)` for the groups of isometries themselves, as LeanBridge's orthogonal
and unitary groups do. Tau Ceti's similitude groups consist of pairs `(g, c)` of a matrix or an
automorphism and its multiplier (`TauCeti.QuadraticSimilitude.pointsSubgroup`,
`LinearMap.similitudeGroup`, `Matrix.similitudeGroupOf`); the knowl's groups consist of the `g`.

## Main definitions

* `QuadraticForm.conformalOrthogonalGroup` (LMFDB `group.lie_type`): `GO(Q)`.
* `QuadraticForm.conformalSpecialOrthogonalGroup` (LMFDB `group.lie_type`): `GSO(Q)`.
* `QuadraticForm.conformalOrthogonalMultiplier` (LMFDB `group.lie_type`): the multiplier
  `GO(Q) → Fˣ` of a nonzero quadratic form.
* `Matrix.conformalSesquiUnitaryGroup`: the `σ`-unitary similitudes in `GL_n(K)`.
* `Matrix.conformalSesquiUnitaryMultiplier`: their multiplier, for `n ≥ 1`.
* `Matrix.conformalUnitaryGroup` (LMFDB `group.lie_type`): `GU(n, q)`.

## Main results

* `QuadraticForm.conformalOrthogonalMultiplier_spec`: `Q (g v)` is the multiplier of `g` times
  `Q v`.
* `QuadraticForm.ker_conformalOrthogonalMultiplier`: the kernel of the multiplier is `O(Q)`.
* `QuadraticForm.conformalOrthogonalMultiplier_eq_sq`: the scalar `a` has multiplier `a²`.
* `Matrix.conformalSesquiUnitaryMultiplier_spec`: `g (g.map σ)ᵀ` is the multiplier of `g` times `1`.
* `Matrix.ker_conformalSesquiUnitaryMultiplier`: the kernel of the multiplier is the `σ`-unitary
  group.
-/

open TauCeti QuadraticMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {K : Type*}
  [Field K] {σ : K →+* K} {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace QuadraticForm

variable (Q) in
/-- The **conformal orthogonal group** `GO(Q)` (LMFDB `group.lie_type`): the similitudes of `Q`, the
linear automorphisms `g` of `V` with `Q (g v) = c Q v` for all `v`, for a unit `c`. -/
def conformalOrthogonalGroup : Subgroup (V ≃ₗ[F] V) where
  carrier := {g | ∃ c : Fˣ, ∀ v, Q (g v) = c * Q v}
  one_mem' := ⟨1, fun v ↦ (one_mul (Q v)).symm⟩
  mul_mem' := by
    rintro g h ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, fun v ↦ (hc (h v)).trans <| by rw [hd, Units.val_mul, mul_assoc]⟩
  inv_mem' := by
    rintro g ⟨c, hc⟩
    exact ⟨c⁻¹, fun v ↦ c.eq_inv_mul_iff_mul_eq.mpr <| (hc _).symm.trans <| congrArg Q <|
      g.apply_symm_apply v⟩

variable (Q) in
/-- The **conformal special orthogonal group** `GSO(Q)` (LMFDB `group.lie_type`): the similitudes of
`Q` of determinant `1`. -/
noncomputable def conformalSpecialOrthogonalGroup : Subgroup (V ≃ₗ[F] V) :=
  conformalOrthogonalGroup Q ⊓ LinearEquiv.det.ker

/-- Membership in the conformal orthogonal group. -/
lemma mem_conformalOrthogonalGroup_iff {g : V ≃ₗ[F] V} :
    g ∈ conformalOrthogonalGroup Q ↔ ∃ c : Fˣ, ∀ v, Q (g v) = c * Q v :=
  Iff.rfl

/-- Membership in the conformal special orthogonal group. -/
lemma mem_conformalSpecialOrthogonalGroup_iff {g : V ≃ₗ[F] V} :
    g ∈ conformalSpecialOrthogonalGroup Q ↔ g ∈ conformalOrthogonalGroup Q ∧ g.det = 1 :=
  Iff.rfl

/-- The isometries of `Q` are its similitudes of multiplier `1`. -/
lemma orthogonalGroup_le_conformalOrthogonalGroup :
    orthogonalGroup Q ≤ conformalOrthogonalGroup Q :=
  fun _ hg ↦ ⟨1, fun v ↦ (hg v).trans (one_mul (Q v)).symm⟩

/-- The special isometries of `Q` are similitudes of determinant `1`. -/
lemma specialOrthogonalGroup_le_conformalSpecialOrthogonalGroup :
    specialOrthogonalGroup Q ≤ conformalSpecialOrthogonalGroup Q :=
  fun _ hg ↦ ⟨orthogonalGroup_le_conformalOrthogonalGroup hg.1, hg.2⟩

/-- The scalar automorphisms of `V` are similitudes of `Q`. -/
lemma scalarSubgroup_le_conformalOrthogonalGroup :
    LinearEquiv.scalarSubgroup F V ≤ conformalOrthogonalGroup Q := by
  rintro - ⟨a, rfl⟩
  exact ⟨a ^ 2, fun v ↦ by simp [Units.smul_def, QuadraticMap.map_smul, pow_two]⟩

private lemma eq_of_forall_apply_eq_mul (hQ : Q ≠ 0) {g : V ≃ₗ[F] V} {c d : Fˣ}
    (hc : ∀ v, Q (g v) = c * Q v) (hd : ∀ v, Q (g v) = d * Q v) : c = d := by
  rcases DFunLike.ne_iff.mp hQ with ⟨v, hv⟩
  exact Units.ext <| mul_right_cancel₀ hv <| (hc v).symm.trans (hd v)

variable (Q) in
/-- The **multiplier** `GO(Q) → Fˣ` (LMFDB `group.lie_type`) of a nonzero quadratic form `Q`: the
unit `c` with `Q (g v) = c Q v` for all `v`, which is unique as `Q ≠ 0`. -/
noncomputable def conformalOrthogonalMultiplier (hQ : Q ≠ 0) : conformalOrthogonalGroup Q →* Fˣ :=
  MonoidHom.mk' (fun g ↦ (mem_conformalOrthogonalGroup_iff.mp g.2).choose) fun g h ↦
    eq_of_forall_apply_eq_mul hQ (mem_conformalOrthogonalGroup_iff.mp (g * h).2).choose_spec
      fun v ↦ by
        rw [Units.val_mul, mul_assoc, ← (mem_conformalOrthogonalGroup_iff.mp h.2).choose_spec,
          ← (mem_conformalOrthogonalGroup_iff.mp g.2).choose_spec]
        rfl

/-- **A similitude multiplies `Q` by its multiplier** (LMFDB `group.lie_type`). -/
lemma conformalOrthogonalMultiplier_spec (hQ : Q ≠ 0) (g : conformalOrthogonalGroup Q) (v : V) :
    Q ((g : V ≃ₗ[F] V) v) = conformalOrthogonalMultiplier Q hQ g * Q v :=
  (mem_conformalOrthogonalGroup_iff.mp g.2).choose_spec v

/-- The multiplier of a similitude `g` is the unit `c` with `Q (g v) = c Q v` for all `v`. -/
lemma conformalOrthogonalMultiplier_eq_iff (hQ : Q ≠ 0) {g : conformalOrthogonalGroup Q} {c : Fˣ} :
    conformalOrthogonalMultiplier Q hQ g = c ↔ ∀ v, Q ((g : V ≃ₗ[F] V) v) = c * Q v :=
  ⟨fun h ↦ h ▸ conformalOrthogonalMultiplier_spec hQ g, eq_of_forall_apply_eq_mul hQ
    (conformalOrthogonalMultiplier_spec hQ g)⟩

/-- **The kernel of the multiplier is the orthogonal group** (LMFDB `group.lie_type`). -/
lemma ker_conformalOrthogonalMultiplier (hQ : Q ≠ 0) : (conformalOrthogonalMultiplier Q hQ).ker =
    (orthogonalGroup Q).subgroupOf (conformalOrthogonalGroup Q) := by
  ext g
  simp [conformalOrthogonalMultiplier_eq_iff hQ, Subgroup.mem_subgroupOf]

/-- **The scalar `a` is a similitude of multiplier `a²`** (LMFDB `group.lie_type`). -/
lemma conformalOrthogonalMultiplier_eq_sq (hQ : Q ≠ 0) {g : conformalOrthogonalGroup Q} {a : Fˣ}
    (hg : (g : V ≃ₗ[F] V) = DistribMulAction.toModuleAut F V a) :
    conformalOrthogonalMultiplier Q hQ g = a ^ 2 :=
  (conformalOrthogonalMultiplier_eq_iff hQ).mpr fun v ↦ by
    simp [hg, Units.smul_def, QuadraticMap.map_smul, pow_two]

end QuadraticForm

namespace Matrix

private lemma mul_mul_map_transpose {a b : GL ι K} {c d : K}
    (ha : (a : Matrix ι ι K) * ((a : Matrix ι ι K).map σ)ᵀ = c • 1)
    (hb : (b : Matrix ι ι K) * ((b : Matrix ι ι K).map σ)ᵀ = d • 1) :
    ((a * b : GL ι K) : Matrix ι ι K) * (((a * b : GL ι K) : Matrix ι ι K).map σ)ᵀ =
      (c * d) • 1 := by
  rw [Units.val_mul, Matrix.map_mul, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (b : Matrix ι ι K), hb, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    ha, smul_smul, mul_comm]

variable (σ ι) in
/-- The **conformal `σ`-unitary group**: the invertible matrices `g` over `K` with
`g * (g.map σ)ᵀ = c • 1` for a unit `c`, the `σ`-unitary similitudes. -/
def conformalSesquiUnitaryGroup : Subgroup (GL ι K) where
  carrier := {g | ∃ c : Kˣ, (g : Matrix ι ι K) * ((g : Matrix ι ι K).map σ)ᵀ = (c : K) • 1}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, (mul_mul_map_transpose hc hd).trans <| by rw [Units.val_mul]⟩
  inv_mem' := by
    rintro a ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    have h : ((a : Matrix ι ι K).map σ)ᵀ * (((a⁻¹ : GL ι K) : Matrix ι ι K).map σ)ᵀ = 1 := by
      rw [← transpose_mul, ← Matrix.map_mul, Units.inv_mul]
      simp
    have e : ((a⁻¹ : GL ι K) : Matrix ι ι K) * ((a : Matrix ι ι K) * ((a : Matrix ι ι K).map σ)ᵀ *
        (((a⁻¹ : GL ι K) : Matrix ι ι K).map σ)ᵀ) = 1 := by
      rw [Matrix.mul_assoc (a : Matrix ι ι K), ← Matrix.mul_assoc _ (a : Matrix ι ι K),
        Units.inv_mul, Matrix.one_mul, h]
    rw [hc, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul] at e
    rw [← e, smul_smul, Units.inv_mul, one_smul]

/-- The **conformal unitary group** `GU(n, q)`, `q = p ^ r` (LMFDB `group.lie_type`): the `n × n`
matrices `g` over `𝔽_{q²} = GaloisField p (2 r)` that preserve the standard hermitian form up to a
nonzero scalar, `g * (g.map σ)ᵀ = c • 1`, the conjugate of an entry `x` being `σ x = x ^ q`. -/
noncomputable abbrev conformalUnitaryGroup (n p r : ℕ) [Fact p.Prime] :
    Subgroup (GL (Fin n) (GaloisField p (2 * r))) :=
  conformalSesquiUnitaryGroup (iterateFrobenius (GaloisField p (2 * r)) p r) (Fin n)

/-- Membership in the conformal `σ`-unitary group. -/
lemma mem_conformalSesquiUnitaryGroup_iff {g : GL ι K} : g ∈ conformalSesquiUnitaryGroup σ ι ↔
    ∃ c : Kˣ, (g : Matrix ι ι K) * ((g : Matrix ι ι K).map σ)ᵀ = (c : K) • 1 :=
  Iff.rfl

/-- The `σ`-unitary matrices are the `σ`-unitary similitudes of multiplier `1`. -/
lemma sesquiUnitaryGroup_le_conformalSesquiUnitaryGroup :
    sesquiUnitaryGroup σ ι ≤ conformalSesquiUnitaryGroup σ ι :=
  fun _ hg ↦ ⟨1, by rw [Units.val_one, one_smul]; exact hg⟩

variable [Nonempty ι] in
private lemma eq_of_mul_map_transpose_eq {g : GL ι K} {c d : Kˣ}
    (hc : (g : Matrix ι ι K) * ((g : Matrix ι ι K).map σ)ᵀ = (c : K) • 1)
    (hd : (g : Matrix ι ι K) * ((g : Matrix ι ι K).map σ)ᵀ = (d : K) • 1) : c = d :=
  Units.ext <| smul_left_injective K one_ne_zero <| hc.symm.trans hd

variable (σ ι) [Nonempty ι] in
/-- The **multiplier** of a `σ`-unitary similitude `g` of `n × n` matrices, `n ≥ 1`: the unit `c`
with `g * (g.map σ)ᵀ = c • 1`. -/
noncomputable def conformalSesquiUnitaryMultiplier : conformalSesquiUnitaryGroup σ ι →* Kˣ :=
  MonoidHom.mk' (fun g ↦ (mem_conformalSesquiUnitaryGroup_iff.mp g.2).choose) fun g h ↦
    eq_of_mul_map_transpose_eq (mem_conformalSesquiUnitaryGroup_iff.mp (g * h).2).choose_spec <|
      (mul_mul_map_transpose (mem_conformalSesquiUnitaryGroup_iff.mp g.2).choose_spec
        (mem_conformalSesquiUnitaryGroup_iff.mp h.2).choose_spec).trans <| by rw [Units.val_mul]

variable [Nonempty ι] in
/-- **A `σ`-unitary similitude `g` satisfies `g * (g.map σ)ᵀ = c • 1` for its multiplier `c`**
(LMFDB `group.lie_type`). -/
lemma conformalSesquiUnitaryMultiplier_spec (g : conformalSesquiUnitaryGroup σ ι) :
    ((g : GL ι K) : Matrix ι ι K) * (((g : GL ι K) : Matrix ι ι K).map σ)ᵀ =
      (conformalSesquiUnitaryMultiplier σ ι g : K) • 1 :=
  (mem_conformalSesquiUnitaryGroup_iff.mp g.2).choose_spec

variable [Nonempty ι] in
/-- **The kernel of the multiplier is the `σ`-unitary group** (LMFDB `group.lie_type`). -/
lemma ker_conformalSesquiUnitaryMultiplier : (conformalSesquiUnitaryMultiplier σ ι).ker =
    (sesquiUnitaryGroup σ ι).subgroupOf (conformalSesquiUnitaryGroup σ ι) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  exact ⟨fun h ↦ (conformalSesquiUnitaryMultiplier_spec g).trans <| by
    rw [h, Units.val_one, one_smul], fun h ↦ eq_of_mul_map_transpose_eq
      (conformalSesquiUnitaryMultiplier_spec g) (h.trans (one_smul K 1).symm)⟩

end Matrix
