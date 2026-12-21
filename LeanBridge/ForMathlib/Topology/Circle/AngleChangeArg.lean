import TauCeti.Topology.Circle.Degree

/-!
# The angle swept by a path in the circle, read off the argument

A path in the unit circle that avoids `-1` sweeps the difference of the arguments of its endpoints,
since the argument is then a continuous lift of the path through `Circle.exp`; a path that avoids
`1` sweeps the difference of the arguments of the opposites of its endpoints. So four paths through
the open lower, right, upper and left half-planes, in this order, sweep `2π` together. Read through
the direction `(f z - p) / ‖f z - p‖` seen from a point `p`, four such paths are the sides of a
rectangle about `p` travelled counterclockwise, and the loop they make has degree `1` about `p`.

## Main results

* `LeanBridge.angleChange_eq_arg_sub`: a path in the circle avoiding `-1` sweeps the difference of
  the arguments of its endpoints.
* `LeanBridge.angleChange_eq_arg_neg_sub`: a path in the circle avoiding `1` sweeps the difference
  of the arguments of the opposites of its endpoints.
* `LeanBridge.angleChange_add_add_add_eq_two_pi`: four paths in the circle through the open lower,
  right, upper and left half-planes in turn sweep `2π` together.
* `LeanBridge.angleChange_map_add_add_add_eq_two_pi`: the same for the directions, seen from a
  point `p`, of four paths below, to the right of, above and to the left of `p`.
* `LeanBridge.degree_eq_one_of_angleChange_eq`: a loop in the circle that sweeps `2π` has degree
  `1`.
-/

open Circle Complex

open scoped Real

namespace LeanBridge

variable {x y : Circle}

/-- A path in the circle that avoids `-1` sweeps the difference of the arguments of its endpoints:
the argument is a continuous lift of the path through `Circle.exp`. -/
lemma angleChange_eq_arg_sub (γ : Path x y) (hγ : ∀ t, (γ t : ℂ) ∈ slitPlane) :
    angleChange γ = arg y - arg x := by
  have hc : Continuous fun t ↦ (γ t : ℂ) := by fun_prop
  rw [angleChange_eq_sub γ (continuous_im.comp (hc.clog hγ)) fun t ↦ by simp [log_im]]
  simp [log_im]

/-- A path in the circle that avoids `1` sweeps the difference of the arguments of the opposites of
its endpoints. -/
lemma angleChange_eq_arg_neg_sub (γ : Path x y) (hγ : ∀ t, -(γ t : ℂ) ∈ slitPlane) :
    angleChange γ = arg (-(y : ℂ)) - arg (-(x : ℂ)) := by
  have hc : Continuous fun t ↦ -(γ t : ℂ) := by fun_prop
  rw [angleChange_eq_sub γ ((continuous_im.comp (hc.clog hγ)).add_const π) fun t ↦ ?_]
  · simp [log_im]
  · rw [Function.comp_apply, log_im, ← coe_neg, Circle.exp_add, exp_arg]
    ext1
    simp

/-- **Four paths about the origin sweep a full turn.** Four paths in the circle, through the open
lower, right, upper and left half-planes in turn, sweep `2π` together. -/
lemma angleChange_add_add_add_eq_two_pi {a b c e : Circle} (γ₁ : Path a b) (γ₂ : Path b c)
    (γ₃ : Path c e) (γ₄ : Path e a) (h₁ : ∀ t, (γ₁ t : ℂ).im < 0) (h₂ : ∀ t, 0 < (γ₂ t : ℂ).re)
    (h₃ : ∀ t, 0 < (γ₃ t : ℂ).im) (h₄ : ∀ t, (γ₄ t : ℂ).re < 0) :
    angleChange γ₁ + angleChange γ₂ + angleChange γ₃ + angleChange γ₄ = 2 * π := by
  have ha : (a : ℂ).im < 0 := by simpa using h₁ 0
  have he : 0 < (e : ℂ).im := by simpa using h₃ 1
  rw [angleChange_eq_arg_sub γ₁ fun t ↦ mem_slitPlane_iff.2 (.inr (h₁ t).ne),
    angleChange_eq_arg_sub γ₂ fun t ↦ mem_slitPlane_iff.2 (.inl (h₂ t)),
    angleChange_eq_arg_sub γ₃ fun t ↦ mem_slitPlane_iff.2 (.inr (h₃ t).ne'),
    angleChange_eq_arg_neg_sub γ₄ fun t ↦ mem_slitPlane_iff.2 (.inl (by simpa using h₄ t)),
    arg_neg_eq_arg_add_pi_of_im_neg ha, arg_neg_eq_arg_sub_pi_of_im_pos he]
  ring1

/-- **The boundary of a rectangle makes a full turn.** If `d` is the direction
`(f z - p) / ‖f z - p‖` of `f` seen from `p`, four paths along which `f` stays below, to the right
of, above and to the left of `p` in turn have directions that sweep `2π` together. -/
lemma angleChange_map_add_add_add_eq_two_pi {Z : Type*} [TopologicalSpace Z] {d : C(Z, Circle)}
    {f : Z → ℂ} {p : ℂ} (hd : ∀ z, (d z : ℂ) = (f z - p) / ‖f z - p‖) {z₁ z₂ z₃ z₄ : Z}
    (γ₁ : Path z₁ z₂) (γ₂ : Path z₂ z₃) (γ₃ : Path z₃ z₄) (γ₄ : Path z₄ z₁)
    (h₁ : ∀ t, (f (γ₁ t)).im < p.im) (h₂ : ∀ t, p.re < (f (γ₂ t)).re)
    (h₃ : ∀ t, p.im < (f (γ₃ t)).im) (h₄ : ∀ t, (f (γ₄ t)).re < p.re) :
    angleChange (γ₁.map d.continuous) + angleChange (γ₂.map d.continuous) +
      angleChange (γ₃.map d.continuous) + angleChange (γ₄.map d.continuous) = 2 * π := by
  have hpos {z : Z} (hz : f z ≠ p) : 0 < ‖f z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  refine angleChange_add_add_add_eq_two_pi _ _ _ _ (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_) fun t ↦ ?_
  · rw [Path.map_coe, Function.comp_apply, hd, div_ofReal_im, sub_im]
    exact div_neg_of_neg_of_pos (sub_neg.2 (h₁ t)) (hpos fun h ↦ (h₁ t).ne (congrArg im h))
  · rw [Path.map_coe, Function.comp_apply, hd, div_ofReal_re, sub_re]
    exact div_pos (sub_pos.2 (h₂ t)) (hpos fun h ↦ (h₂ t).ne' (congrArg re h))
  · rw [Path.map_coe, Function.comp_apply, hd, div_ofReal_im, sub_im]
    exact div_pos (sub_pos.2 (h₃ t)) (hpos fun h ↦ (h₃ t).ne' (congrArg im h))
  · rw [Path.map_coe, Function.comp_apply, hd, div_ofReal_re, sub_re]
    exact div_neg_of_neg_of_pos (sub_neg.2 (h₄ t)) (hpos fun h ↦ (h₄ t).ne (congrArg re h))

/-- A loop in the circle that sweeps `2π` has degree `1`. -/
lemma degree_eq_one_of_angleChange_eq (γ : Path x x) (h : angleChange γ = 2 * π) :
    degree γ = 1 := by
  have h' : (degree γ : ℝ) * (2 * π) = 1 * (2 * π) := by
    rw [← angleChange_eq_degree_mul, h, one_mul]
  exact_mod_cast mul_right_cancel₀ (by positivity) h'

end LeanBridge
