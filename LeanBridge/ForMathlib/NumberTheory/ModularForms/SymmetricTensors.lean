import LeanBridge.ForMathlib.NumberTheory.ModularForms.LevelOne.SymmetricPair

/-!
# Families of modular forms in two generators

Let `Γ` be a group for which `M_w(Γ)` is finite-dimensional, and let `p` and `c` be functions on
`ℍ`, of weights `w_p > 0` and `w_c = e w_p`, such that every modular form of weight `w` on `Γ` is a
combination of the monomials `p^a c^i` with `w_p a + w_c i = w`, as for the two generators of the
modular forms on `Γ₁(N)` for `N = 2, 3, 4` (`ModularForm.mem_span_pow_mul_pow`). Let `g τ ∈ M_w(Γ)`
be a family of modular forms, for `τ ∈ ℍ`. If it is symmetric, `g τ ω = g ω τ`, then `g τ ω` is a
polynomial in `p(τ) p(ω)`, `c(τ) c(ω)` and `p(τ)^e c(ω) + c(τ) p(ω)^e`, weighted homogeneous of
weight `w` for the weights `w_p, w_c, w_c`. If it is antisymmetric, `g τ ω = -g ω τ`, then `g τ ω`
is `p(τ)^e c(ω) - c(τ) p(ω)^e` times such a polynomial of weight `w - w_c`. If `e = 1` and `g` is
modular in `τ` as well, so that `τ ↦ g τ ω` is a modular form of weight `w` for every `ω`, then
`g τ ω` is a homogeneous polynomial of degree `w / w_p` in the four Segre products `p(τ) p(ω)`,
`p(τ) c(ω)`, `c(τ) p(ω)` and `c(τ) c(ω)`.

A linear form of the second variable of `g` is a modular form in the first
(`ModularForm.exists_forall_apply_eq_dual`), so in a basis `(b_k)` of `M_w(Γ)` one has
`g τ ω = ∑_k f_k(τ) b_k(ω)` with `f_k, b_k ∈ M_w(Γ)`. Hence `g τ ω` is a combination of products
`p(τ)^a c(τ)^i p(ω)^b c(ω)^j` of two monomials of weight `w`, and so is `g τ ω ± g ω τ = 2 g τ ω`.
For `i ≤ j = i + n` one has `a = b + e n`, and with `x = p(τ)^e c(ω)` and `y = c(τ) p(ω)^e` the
symmetrised product is `(p(τ) p(ω))^b (c(τ) c(ω))^i (x^n ± y^n)`. Since
`x y = (p(τ) p(ω))^e c(τ) c(ω)`, the sum `x^n + y^n` is a polynomial in `x + y` and `x y`, and the
difference `x^n - y^n` is `x - y` times one. A family `g` that is modular in `τ` as well is half the
sum of the symmetric family `g τ ω + g ω τ` and the antisymmetric family `g τ ω - g ω τ`. For
`e = 1` the symmetrised products `(p(τ) p(ω))^b (c(τ) c(ω))^i (x^n ± y^n)` are homogeneous
polynomials of degree `b + i + n` in the four Segre products, two of which are `x` and `y`, and so
are both families.

## Main results

* `ModularForm.exists_isWeightedHomogeneous_forall_apply_eq_aeval_of_symm`: the symmetric families.
* `ModularForm.exists_isWeightedHomogeneous_forall_apply_eq_mul_aeval_of_antisymm`: the
  antisymmetric families.
* `ModularForm.exists_isHomogeneous_forall_apply_eq_aeval_segre`: the families that are modular in
  both variables, for `e = 1`.
-/

open Module MvPolynomial Submodule UpperHalfPlane

namespace ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {wp wc w e : ℕ} {p c : ℍ → ℂ} {u v x y : ℂ}
    [FiniteDimensional ℂ (ModularForm Γ w)] {g : ℍ → ModularForm Γ w} (r : ℂ) (n : ℕ)

variable (e) in
/-- The polynomials `R r n` with `R r 0 = r`, `R r 1 = X₂` and
`R r (n + 2) = X₂ R r (n + 1) - X₀^e X₁ R r n`. At `X₂ = x + y` and `X₀^e X₁ = x y`, `R 2 n` is
`x^n + y^n`, and `(x - y) R 1 n` is `x^(n + 1) - y^(n + 1)`. -/
private noncomputable def powRec : ℕ → MvPolynomial (Fin 3) ℂ
  | 0 => C r
  | 1 => X 2
  | m + 2 => X 2 * powRec (m + 1) - X 0 ^ e * X 1 * powRec m

variable (p c e) in
/-- The evaluation `P ↦ ((τ, ω) ↦ P(p(τ) p(ω), c(τ) c(ω), p(τ)^e c(ω) + c(τ) p(ω)^e))`. -/
private noncomputable def evalDiag : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] ℍ → ℍ → ℂ :=
  LinearMap.pi fun τ ↦ LinearMap.pi fun ω ↦
    (aeval ![p τ * p ω, c τ * c ω, p τ ^ e * c ω + c τ * p ω ^ e]).toLinearMap

private lemma isWeightedHomogeneous_powRec (he : wc = wp * e) :
    (powRec e r n).IsWeightedHomogeneous ![wp, wc, wc] (n * wc) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [powRec] using isWeightedHomogeneous_C ![wp, wc, wc] r
  | one => simpa [powRec] using isWeightedHomogeneous_X ℂ ![wp, wc, wc] 2
  | more n h₀ h₁ =>
    have h : (n + 2) * wc = wc + (n + 1) * wc := by ring1
    have h' : (n + 2) * wc = e * wp + wc + n * wc := by linear_combination he
    rw [powRec]
    exact (h ▸ (isWeightedHomogeneous_X ℂ ![wp, wc, wc] 2).mul h₁).sub
      (h' ▸ (((isWeightedHomogeneous_X ℂ ![wp, wc, wc] 0).pow e).mul
        (isWeightedHomogeneous_X ℂ ![wp, wc, wc] 1)).mul h₀)

private lemma isWeightedHomogeneous_X_pow_mul_powRec (he : wc = wp * e) (b i : ℕ) :
    (X 0 ^ b * X 1 ^ i * powRec e r n).IsWeightedHomogeneous ![wp, wc, wc]
      (wp * b + wc * (i + n)) :=
  (by ring1 : b * wp + i * wc + n * wc = wp * b + wc * (i + n)) ▸
    ((((isWeightedHomogeneous_X ℂ _ 0).pow b).mul ((isWeightedHomogeneous_X ℂ _ 1).pow i)).mul
      (isWeightedHomogeneous_powRec r n he))

private lemma mul_aeval_powRec (t : ℂ) (f : ℕ → ℂ) (h : u ^ e * v = x * y) (h₀ : t * r = f 0)
    (h₁ : t * (x + y) = f 1) (hf : ∀ m, f (m + 2) = (x + y) * f (m + 1) - x * y * f m) :
    t * aeval ![u, v, x + y] (powRec e r n) = f n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [powRec] using h₀
  | one => simpa [powRec] using h₁
  | more n ih₀ ih₁ =>
    rw [hf, ← ih₀, ← ih₁, powRec, ← h]
    simp only [map_sub, map_mul, map_pow, aeval_X, Matrix.cons_val]
    ring1

private lemma aeval_powRec_two (h : u ^ e * v = x * y) :
    aeval ![u, v, x + y] (powRec e 2 n) = x ^ n + y ^ n :=
  (one_mul _).symm.trans <| mul_aeval_powRec 2 n 1 (fun m ↦ x ^ m + y ^ m) h (by norm_num)
    (by ring1) fun _ ↦ by ring1

private lemma mul_aeval_powRec_one (h : u ^ e * v = x * y) :
    (x - y) * aeval ![u, v, x + y] (powRec e 1 n) = x ^ (n + 1) - y ^ (n + 1) :=
  mul_aeval_powRec 1 n (x - y) (fun m ↦ x ^ (m + 1) - y ^ (m + 1)) h (by ring1) (by ring1)
    fun _ ↦ by ring1

/-- A family with `g τ ω = ε g ω τ` and `ε² = 1` lies in a space `W` of functions on `ℍ × ℍ` as soon
as `W` contains `u(τ) v(ω) + ε u(ω) v(τ)` for the monomials `u = p^(b + e n) c^i` and
`v = p^b c^(i + n)` of weight `w`, if the monomials of weight `w` span `M_w(Γ)`. -/
private lemma mem_of_forall_mem {W : Submodule ℂ (ℍ → ℍ → ℂ)} {ε : ℂ} (hwp : 0 < wp)
    (he : wc = wp * e) (hW : ∀ b i n : ℕ, wp * b + wc * (i + n) = w →
      (fun τ ω ↦ (p ^ (b + e * n) * c ^ i) τ * (p ^ b * c ^ (i + n)) ω +
        ε * ((p ^ (b + e * n) * c ^ i) ω * (p ^ b * c ^ (i + n)) τ)) ∈ W)
    (hS : ∀ f : ModularForm Γ w, ⇑f ∈ span ℂ {h | ∃ a i, wp * a + wc * i = w ∧ h = p ^ a * c ^ i})
    (hg : ∀ τ ω, g τ ω = ε * g ω τ) (hε : ε * ε = 1) : (fun τ ω ↦ g τ ω) ∈ W := by
  let T : (ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ) →ₗ[ℂ] ℍ → ℍ → ℂ :=
    LinearMap.mk₂ ℂ (fun u v τ ω ↦ u τ * v ω + ε * (u ω * v τ))
      (fun _ _ _ ↦ by ext; simp only [Pi.add_apply]; ring1)
      (fun _ _ _ ↦ by ext; simp only [Pi.smul_apply]; ring1)
      (fun _ _ _ ↦ by ext; simp only [Pi.add_apply]; ring1)
      (fun _ _ _ ↦ by ext; simp only [Pi.smul_apply]; ring1)
  have hT (a i b j : ℕ) (ha : wp * a + wc * i = w) (hb : wp * b + wc * j = w) (hij : i ≤ j) :
      T (p ^ a * c ^ i) (p ^ b * c ^ j) ∈ W := by
    rcases Nat.exists_eq_add_of_le hij with ⟨n, rfl⟩
    rcases Nat.eq_of_mul_eq_mul_left hwp (by rw [he] at ha hb; linarith :
      wp * a = wp * (b + e * n)) with rfl
    exact hW b i n hb
  have hT' : map₂ T (span ℂ {h | ∃ a i, wp * a + wc * i = w ∧ h = p ^ a * c ^ i})
      (span ℂ {h | ∃ a i, wp * a + wc * i = w ∧ h = p ^ a * c ^ i}) ≤ W := by
    rw [map₂_span_span]
    refine span_le.mpr ?_
    rintro _ ⟨_, ⟨a, i, ha, rfl⟩, _, ⟨b, j, hb, rfl⟩, rfl⟩
    rcases le_total i j with hij | hij
    · exact hT a i b j ha hb hij
    · have h : T (p ^ a * c ^ i) (p ^ b * c ^ j) = ε • T (p ^ b * c ^ j) (p ^ a * c ^ i) := by
        ext τ ω
        simp only [T, LinearMap.mk₂_apply, Pi.smul_apply]
        linear_combination -((p ^ a * c ^ i) τ * (p ^ b * c ^ j) ω) * hε
      exact (congrArg (· ∈ W) h).mpr (W.smul_mem ε (hT b j a i hb ha hij))
  let B : Basis (Fin (finrank ℂ (ModularForm Γ w))) ℂ (ModularForm Γ w) :=
    finBasis ℂ (ModularForm Γ w)
  choose F hF using fun k ↦
    exists_forall_apply_eq_dual (G' := fun σ ↦ ε • g σ) hg (B.coord k)
  have h₁ (τ ω : ℍ) : ∑ k, F k τ * B k ω = g τ ω := by
    rw [← B.sum_repr (g τ)]
    simp only [sum_apply, smul_apply, smul_eq_mul, hF, Basis.coord_apply]
  have h : (fun τ ω ↦ g τ ω) = (2⁻¹ : ℂ) • ∑ k, T (F k) (B k) := by
    ext τ ω
    simp only [T, Pi.smul_apply, Finset.sum_apply, LinearMap.mk₂_apply, Finset.sum_add_distrib,
      ← Finset.mul_sum, h₁, hg ω τ]
    linear_combination -(2⁻¹ * g τ ω) * hε
  rw [h]
  exact smul_mem _ _ (sum_mem fun k _ ↦ hT' (apply_mem_map₂ T (hS (F k)) (hS (B k))))

/-- **Symmetric families of modular forms in two generators**: if the monomials `p^a c^i` of weight
`w_p a + w_c i = w` span `M_w(Γ)`, `w_p > 0` and `w_c = e w_p`, then a symmetric family `g τ ω` of
modular forms of weight `w` is a polynomial in `p(τ) p(ω)`, `c(τ) c(ω)` and
`p(τ)^e c(ω) + c(τ) p(ω)^e`, weighted homogeneous of weight `w` for the weights `w_p, w_c, w_c`. -/
lemma exists_isWeightedHomogeneous_forall_apply_eq_aeval_of_symm (hwp : 0 < wp) (he : wc = wp * e)
    (hg : ∀ τ ω, g τ ω = g ω τ)
    (hS : ∀ f : ModularForm Γ w, ⇑f ∈ span ℂ {h | ∃ a i, wp * a + wc * i = w ∧ h = p ^ a * c ^ i}) :
    ∃ P : MvPolynomial (Fin 3) ℂ, P.IsWeightedHomogeneous ![wp, wc, wc] w ∧
      ∀ τ ω, g τ ω = aeval ![p τ * p ω, c τ * c ω, p τ ^ e * c ω + c τ * p ω ^ e] P := by
  have hW (b i n : ℕ) (hb : wp * b + wc * (i + n) = w) :
      (fun τ ω ↦ (p ^ (b + e * n) * c ^ i) τ * (p ^ b * c ^ (i + n)) ω +
        1 * ((p ^ (b + e * n) * c ^ i) ω * (p ^ b * c ^ (i + n)) τ)) ∈
          (weightedHomogeneousSubmodule ℂ ![wp, wc, wc] w).map (evalDiag e p c) := by
    refine ⟨X 0 ^ b * X 1 ^ i * powRec e 2 n,
      hb ▸ isWeightedHomogeneous_X_pow_mul_powRec 2 n he b i, ?_⟩
    ext τ ω
    simp only [evalDiag, LinearMap.pi_apply, AlgHom.toLinearMap_apply, map_mul, map_pow, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.mul_apply, Pi.pow_apply]
    rw [aeval_powRec_two n (by ring1)]
    ring1
  rcases mem_map.mp (mem_of_forall_mem hwp he hW hS (fun τ ω ↦ (hg τ ω).trans (one_mul _).symm)
    (one_mul 1)) with ⟨P, hP, hPg⟩
  exact ⟨P, hP, fun τ ω ↦ (congrFun (congrFun hPg τ) ω).symm⟩

/-- **Antisymmetric families of modular forms in two generators**: if the monomials `p^a c^i` of
weight `w_p a + w_c i = w` span `M_w(Γ)`, `w_p > 0` and `w_c = e w_p`, then an antisymmetric family
`g τ ω` of modular forms of weight `w` is `p(τ)^e c(ω) - c(τ) p(ω)^e` times a polynomial in
`p(τ) p(ω)`, `c(τ) c(ω)` and `p(τ)^e c(ω) + c(τ) p(ω)^e`, weighted homogeneous of weight `w - w_c`
for the weights `w_p, w_c, w_c`. -/
lemma exists_isWeightedHomogeneous_forall_apply_eq_mul_aeval_of_antisymm (hwp : 0 < wp)
    (he : wc = wp * e) (hg : ∀ τ ω, g τ ω = -g ω τ)
    (hS : ∀ f : ModularForm Γ w, ⇑f ∈ span ℂ {h | ∃ a i, wp * a + wc * i = w ∧ h = p ^ a * c ^ i}) :
    ∃ P : MvPolynomial (Fin 3) ℂ, P.IsWeightedHomogeneous ![wp, wc, wc] (w - wc) ∧
      ∀ τ ω, g τ ω = (p τ ^ e * c ω - c τ * p ω ^ e) *
          aeval ![p τ * p ω, c τ * c ω, p τ ^ e * c ω + c τ * p ω ^ e] P := by
  have hW (b i n : ℕ) (hb : wp * b + wc * (i + n) = w) :
      (fun τ ω ↦ (p ^ (b + e * n) * c ^ i) τ * (p ^ b * c ^ (i + n)) ω +
        -1 * ((p ^ (b + e * n) * c ^ i) ω * (p ^ b * c ^ (i + n)) τ)) ∈
          (weightedHomogeneousSubmodule ℂ ![wp, wc, wc] (w - wc)).map
            (LinearMap.mulLeft ℂ (fun τ ω ↦ p τ ^ e * c ω - c τ * p ω ^ e) ∘ₗ evalDiag e p c) := by
    rcases n with _ | n
    · refine ⟨0, zero_mem _, ?_⟩
      ext τ ω
      simp only [map_zero, Pi.zero_apply, Pi.mul_apply, Pi.pow_apply]
      ring1
    refine ⟨X 0 ^ b * X 1 ^ i * powRec e 1 n,
      (by rw [← hb, ← add_assoc, mul_add_one]; omega : wp * b + wc * (i + n) = w - wc) ▸
        isWeightedHomogeneous_X_pow_mul_powRec 1 n he b i, ?_⟩
    ext τ ω
    simp only [evalDiag, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      Pi.mul_apply, LinearMap.pi_apply, AlgHom.toLinearMap_apply, map_mul, map_pow, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.pow_apply]
    rw [mul_left_comm, mul_aeval_powRec_one n (by ring1)]
    ring1
  rcases mem_map.mp (mem_of_forall_mem hwp he hW hS (fun τ ω ↦ (hg τ ω).trans (neg_one_mul _).symm)
    (by norm_num)) with ⟨P, hP, hPg⟩
  exact ⟨P, hP, fun τ ω ↦ (congrFun (congrFun hPg τ) ω).symm⟩

/-- **Families of modular forms in two generators that are modular in both variables**: if the
monomials `p^a c^i` of weight `w_p a + w_p i = w` span `M_w(Γ)` and `w_p > 0`, then a family `g τ ω`
of modular forms of weight `w` in `ω` that is a modular form of weight `w` in `τ` as well is a
homogeneous polynomial of degree `w / w_p` in the Segre products `p(τ) p(ω)`, `p(τ) c(ω)`,
`c(τ) p(ω)` and `c(τ) c(ω)`. -/
lemma exists_isHomogeneous_forall_apply_eq_aeval_segre (hwp : 0 < wp)
    (hS : ∀ f : ModularForm Γ w, ⇑f ∈ span ℂ {h | ∃ a i, wp * a + wp * i = w ∧ h = p ^ a * c ^ i})
    (hg : ∀ ω, ∃ f : ModularForm Γ w, ∀ τ, f τ = g τ ω) : ∃ P : MvPolynomial (Fin 4) ℂ,
      P.IsHomogeneous (w / wp) ∧
        ∀ τ ω, g τ ω = aeval ![p τ * p ω, p τ * c ω, c τ * p ω, c τ * c ω] P := by
  choose G hG using hg
  let W : Submodule ℂ (ℍ → ℍ → ℂ) := (homogeneousSubmodule (Fin 4) ℂ (w / wp)).map
    (LinearMap.pi fun τ ↦ LinearMap.pi fun ω ↦
      (aeval ![p τ * p ω, p τ * c ω, c τ * p ω, c τ * c ω]).toLinearMap)
  have hW (ε : ℂ) (b i n : ℕ) (hb : wp * b + wp * (i + n) = w) :
      (fun τ ω ↦ (p ^ (b + 1 * n) * c ^ i) τ * (p ^ b * c ^ (i + n)) ω +
        ε * ((p ^ (b + 1 * n) * c ^ i) ω * (p ^ b * c ^ (i + n)) τ)) ∈ W := by
    have hd : w / wp = b + i + n := Nat.div_eq_of_eq_mul_left hwp (by rw [← hb]; ring1)
    refine ⟨X 0 ^ b * X 3 ^ i * (X 1 ^ n + C ε * X 2 ^ n), hd ▸ ((isHomogeneous_X_pow 0 b).mul
      (isHomogeneous_X_pow 3 i)).mul ((isHomogeneous_X_pow 1 n).add
        (isHomogeneous_C_mul_X_pow ε 2 n)), ?_⟩
    ext τ ω
    simp
    ring1
  have h (ε : ℂ) (hε : ε * ε = 1) : (fun τ ω ↦ (g τ + ε • G τ) ω) ∈ W :=
    mem_of_forall_mem hwp (mul_one wp).symm (hW ε) hS (fun τ ω ↦ by
      simp [hG]
      linear_combination -g τ ω * hε) hε
  have h₁ : (fun τ ω ↦ g τ ω) =
      (2⁻¹ : ℂ) • ((fun τ ω ↦ (g τ + (1 : ℂ) • G τ) ω) + fun τ ω ↦ (g τ + (-1 : ℂ) • G τ) ω) := by
    ext τ ω
    simp
    ring1
  rcases mem_map.mp (h₁ ▸ W.smul_mem 2⁻¹ (add_mem (h 1 (one_mul 1)) (h (-1) (by norm_num))))
    with ⟨P, hP, hPg⟩
  exact ⟨P, hP, fun τ ω ↦ (congrFun (congrFun hPg τ) ω).symm⟩

end ModularForm
