import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.TrivialCharacter
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.Weight
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.Basic

/-!
# The space of Maass forms of real weight with a multiplier system

Let `Γ` be a countable subgroup of `GL(2, ℝ)` whose image in `PGL(2, ℝ)` has a fundamental domain in
`ℍ`, such as the image of any subgroup of `SL(2, ℤ)`. For a weight `k ∈ ℝ`, a multiplier
`v : Γ → S¹` and `λ ∈ ℂ`, the Maass forms of weight `k` and multiplier `v` on `Γ` with eigenvalue
`λ` (`UpperHalfPlane.IsMaassFormOfWeight`) form a complex vector space: a smooth function `f` on `ℍ`
with `exp(-ik Arg(cz + d)) f(γz) = v(γ) f(z)` for `γ ∈ Γ` has a `Γ`-invariant absolute value, so the
integral of `|f|²` does not depend on the fundamental domain, and the sum of two square-integrable
functions is square-integrable.

The eigenvalue has to be fixed: if `F` and `G` are nonzero Maass forms of the same weight and
multiplier on the same group with different eigenvalues, then `F + G` is not a Maass form for any
eigenvalue. The LMFDB's knowl on modular forms (LMFDB `mf`), which lists the Maass forms among them,
says that the "modular forms of the same weight and multiplier system that are defined over the same
group form a `ℂ`-vector space"; for Maass forms this holds one eigenvalue at a time. Such `F` and
`G` exist on `SL(2, ℤ)` in weight `18`: see the file `WeightRaising.lean`.

In weight `0`, for `Γ = Γ₀(N)` and the multiplier of a Dirichlet character `χ`, this is the space
`M(N, χ, λ)` of `UpperHalfPlane.maassSpace`.

## Main definitions

* `UpperHalfPlane.maassSpaceOfWeight` (LMFDB `mf`): the space of Maass forms of weight `k`,
  multiplier `v` and eigenvalue `λ` on `Γ`.

## Main results

* `UpperHalfPlane.isFundamentalDomain_map_mk_iff`: the images of a subgroup of `SL(2, ℤ)` in
  `PSL(2, ℤ)` and in `PGL(2, ℝ)` have the same fundamental domains.
* `UpperHalfPlane.IsMaassFormOfWeight.integrableOn`: square-integrability does not depend on the
  fundamental domain.
* `UpperHalfPlane.comp_coe_mem_maassSpaceOfWeight_iff`: the space consists of the restrictions to
  `ℍ` of all functions on `ℂ` that satisfy `UpperHalfPlane.IsMaassFormOfWeight`.
* `UpperHalfPlane.apply_smul_of_mem_maassSpaceOfWeight` (LMFDB `mf.transformation_property`): the
  transformation law, as a formula for `F(γz)`.
* `UpperHalfPlane.disjoint_maassSpaceOfWeight`: the spaces of two different eigenvalues meet in `0`.
* `UpperHalfPlane.add_notMem_maassSpaceOfWeight` (LMFDB `mf`): a sum of two nonzero Maass forms of
  different eigenvalues is not a Maass form.
* `UpperHalfPlane.mem_maassSpaceOfWeight_zero_one_iff`: in weight `0` with the trivial multiplier,
  the space consists of the Maass forms of `UpperHalfPlane.IsMaassForm`.
* `UpperHalfPlane.maassSpaceOfWeight_zero_eq_maassSpace`: in weight `0` with a character on `Γ₀(N)`,
  the space is `UpperHalfPlane.maassSpace`.
-/

open CongruenceSubgroup Matrix MeasureTheory ModularGroup SpecialLinearGroup

open scoped ContDiff MatrixGroups

instance {G H : Type*} [Group G] [Group H] (K : Subgroup G) [Countable K] (φ : G →* H) :
    Countable (K.map φ) :=
  (φ.subgroupMap_surjective K).countable

instance {G H : Type*} [Group G] [Countable G] [Group H] (φ : G →* H) : Countable φ.range :=
  φ.rangeRestrict_surjective.countable

namespace UpperHalfPlane

instance : SMulInvariantMeasure PGL(2, ℝ) ℍ volume where
  measure_preimage_smul g s hs := by
    rcases ProjGenLinGroup.mk_surjective g with ⟨g, rfl⟩
    exact (measurePreserving_smul g volume).measure_preimage hs.nullMeasurableSet

variable {Δ : Subgroup SL(2, ℤ)} {Γ : Subgroup (GL (Fin 2) ℝ)} {D : Set ℍ} {k : ℝ} {f g : ℂ → ℂ}
  {v : Γ → Circle} {eigenvalue a b : ℂ} {F G : ℍ → ℂ} {w : ℂ} {N : ℕ} (c : ℂ) (γ : Γ) (z : ℍ)
  (χ : DirichletCharacter ℂ N)

/-- **The images of a subgroup of `SL(2, ℤ)` in `PGL(2, ℝ)` and in `PSL(2, ℤ)` have the same
fundamental domains** in `ℍ`, for the invariant measure: the map `PSL(2, ℤ) → PGL(2, ℝ)` is
injective and compatible with the actions on `ℍ`. For `Γ₀(N)` this is
`isFundamentalDomain_pgl_iff`. -/
lemma isFundamentalDomain_map_mk_iff :
    IsFundamentalDomain ((Δ.map (mapGL ℝ)).map ProjGenLinGroup.mk) D ↔
      IsFundamentalDomain (Δ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) D := by
  have h : (Δ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))).map pslToPGL =
      (Δ.map (mapGL ℝ)).map ProjGenLinGroup.mk := by
    rw [Subgroup.map_map, Subgroup.map_map]
    rfl
  let e : Δ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) ≃*
      (Δ.map (mapGL ℝ)).map ProjGenLinGroup.mk :=
    ((Δ.map _).equivMapOfInjective pslToPGL pslToPGL_injective).trans (MulEquiv.subgroupCongr h)
  have he (g : Δ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) (z : ℍ) : e g • z = g • z :=
    pslToPGL_smul g z
  refine ⟨fun hD ↦ ?_, fun hD ↦ ?_⟩
  · simpa using hD.preimage_of_equiv (QuasiMeasurePreserving.id volume) e.symm.bijective
      fun g z ↦ (he _ z).symm.trans <| congrArg (· • z) (e.apply_symm_apply g)
  · simpa using hD.preimage_of_equiv (QuasiMeasurePreserving.id volume) e.bijective he

instance : HasFundamentalDomain ((Δ.map (mapGL ℝ)).map ProjGenLinGroup.mk) ℍ :=
  ⟨_, isFundamentalDomain_map_mk_iff.mpr <|
    isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter Δ⟩

instance : HasFundamentalDomain ((𝒮ℒ).map ProjGenLinGroup.mk) ℍ := by
  rw [MonoidHom.range_eq_map]
  infer_instance

variable (k f) in
lemma norm_maassSlash (α : GL (Fin 2) ℝ) : ‖maassSlash k f α z‖ = ‖f ↑(α • z)‖ := by
  simp [maassSlash, Complex.norm_exp]

lemma maassLaplacian_congr (h : f =ᶠ[nhds w] g) : maassLaplacian k f w = maassLaplacian k g w := by
  rw [maassLaplacian, hyperbolicLaplacian_congr h, h.fderiv_eq, maassLaplacian]

lemma maassLaplacian_add (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) :
    maassLaplacian k (fun u ↦ f u + g u) w = maassLaplacian k f w + maassLaplacian k g w := by
  rw [maassLaplacian, hyperbolicLaplacian_add hf hg,
    fderiv_fun_add (hf.differentiableAt two_ne_zero) (hg.differentiableAt two_ne_zero), add_apply,
    maassLaplacian, maassLaplacian]
  ring1

lemma maassLaplacian_const_mul (hf : ContDiffAt ℝ 2 f w) :
    maassLaplacian k (fun u ↦ c * f u) w = c * maassLaplacian k f w := by
  rw [maassLaplacian, hyperbolicLaplacian_const_mul c hf,
    fderiv_const_mul (hf.differentiableAt two_ne_zero), smul_apply, maassLaplacian, smul_eq_mul]
  ring1

lemma IsMaassFormOfWeight.congr (hf : IsMaassFormOfWeight Γ k f eigenvalue v)
    (h : Set.EqOn f g {z | 0 < z.im}) : IsMaassFormOfWeight Γ k g eigenvalue v := by
  refine ⟨hf.1.congr h.symm, ?_, fun γ z ↦ ?_, fun z hz ↦ ?_⟩
  · rcases hf.2.1 with ⟨D, hD, hfD⟩
    exact ⟨D, hD, by simpa [h (im_pos _)] using hfD⟩
  · rw [maassSlash, ← h (im_pos _), ← h z.im_pos]
    exact hf.2.2.1 γ z
  · rw [← maassLaplacian_congr <| h.eventuallyEq_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz),
      ← h hz]
    exact hf.2.2.2 z hz

lemma IsMaassFormOfWeight.norm_smul (hf : IsMaassFormOfWeight Γ k f eigenvalue v) :
    ‖f ↑((γ : GL (Fin 2) ℝ) • z)‖ = ‖f z‖ := by
  rw [← norm_maassSlash k, hf.2.2.1 γ z, norm_mul, Circle.norm_coe, one_mul]

lemma IsMaassFormOfWeight.norm_map_mk_smul (hf : IsMaassFormOfWeight Γ k f eigenvalue v)
    (h : Γ.map ProjGenLinGroup.mk) : ‖f ↑(h • z)‖ = ‖f z‖ := by
  rcases h with ⟨_, γ, hγ, rfl⟩
  exact hf.norm_smul ⟨γ, hγ⟩ z

lemma IsMaassFormOfWeight.const_mul (hf : IsMaassFormOfWeight Γ k f eigenvalue v) :
    IsMaassFormOfWeight Γ k (fun z ↦ c * f z) eigenvalue v := by
  rcases hf.2.1 with ⟨D, hD, h⟩
  refine ⟨contDiffOn_const.mul hf.1, ⟨D, hD, ?_⟩, fun γ z ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [norm_mul, mul_pow]
    exact h.const_mul _
  · have hf1 : maassSlash k f γ z = v γ * f z := hf.2.2.1 γ z
    rw [maassSlash] at hf1 ⊢
    linear_combination c * hf1
  · rw [maassLaplacian_const_mul c (contDiffAt_two_of_contDiffOn hf.1 hz)]
    linear_combination c * hf.2.2.2 z hz

variable (k v eigenvalue) [HasFundamentalDomain (Γ.map ProjGenLinGroup.mk) ℍ] in
lemma isMaassFormOfWeight_fun_zero : IsMaassFormOfWeight Γ k (fun _ ↦ 0) eigenvalue v := by
  rcases ‹HasFundamentalDomain (Γ.map ProjGenLinGroup.mk) ℍ›.ExistsIsFundamentalDomain with ⟨D, hD⟩
  refine ⟨contDiffOn_const, ⟨D, hD, by simp⟩, fun γ z ↦ by simp [maassSlash], fun z _ ↦ ?_⟩
  simp [maassLaplacian, hyperbolicLaplacian]

variable [Countable Γ]

/-- **Square-integrability does not depend on the fundamental domain**: for a Maass form `f` of
weight `k` on a countable group `Γ`, `|f|²` is integrable on every fundamental domain of the image
of `Γ` in `PGL(2, ℝ)`, as it is `Γ`-invariant, the multiplier being unitary. -/
lemma IsMaassFormOfWeight.integrableOn (hf : IsMaassFormOfWeight Γ k f eigenvalue v)
    (hD : IsFundamentalDomain (Γ.map ProjGenLinGroup.mk) D) :
    IntegrableOn (fun z : ℍ ↦ ‖f z‖ ^ 2) D := by
  rcases hf.2.1 with ⟨D', hD', h⟩
  exact (hD'.integrableOn_iff hD fun g z ↦ by rw [hf.norm_map_mk_smul]).mp h

lemma IsMaassFormOfWeight.add (hf : IsMaassFormOfWeight Γ k f eigenvalue v)
    (hg : IsMaassFormOfWeight Γ k g eigenvalue v) :
    IsMaassFormOfWeight Γ k (fun z ↦ f z + g z) eigenvalue v := by
  have hfg : ContDiffOn ℝ ∞ (fun z ↦ f z + g z) {z | 0 < z.im} := hf.1.add hg.1
  rcases hf.2.1 with ⟨D, hD, h⟩
  refine ⟨hfg, ⟨D, hD, ?_⟩, fun γ z ↦ ?_, fun z hz ↦ ?_⟩
  · exact (memLp_two_iff_integrable_sq_norm (continuous_comp_coe hfg).aestronglyMeasurable).mp <|
      (memLp_two_of_integrableOn hf.1 h).add <| memLp_two_of_integrableOn hg.1 (hg.integrableOn hD)
  · have hf1 : maassSlash k f γ z = v γ * f z := hf.2.2.1 γ z
    have hg1 : maassSlash k g γ z = v γ * g z := hg.2.2.1 γ z
    rw [maassSlash] at hf1 hg1 ⊢
    linear_combination hf1 + hg1
  · rw [maassLaplacian_add (contDiffAt_two_of_contDiffOn hf.1 hz)
      (contDiffAt_two_of_contDiffOn hg.1 hz)]
    linear_combination hf.2.2.2 z hz + hg.2.2.2 z hz

variable [HasFundamentalDomain (Γ.map ProjGenLinGroup.mk) ℍ]

variable (Γ k v eigenvalue) in
/-- The space of **Maass forms** (LMFDB `mf`, `mf.maass.mwf`) of weight `k ∈ ℝ`, multiplier `v` and
eigenvalue `λ` on a subgroup `Γ` of `GL(2, ℝ)`, as a complex subspace of the functions on `ℍ`: those
`F` whose extension `F ∘ ofComplex` to `ℂ` satisfies `IsMaassFormOfWeight`. The LMFDB fixes only the
weight, the multiplier system and the group, but the forms of all eigenvalues together are not
closed under addition (`add_notMem_maassSpaceOfWeight`).

The LMFDB speaks of any subgroup `Γ` of `GL(2, ℝ)`. Here `Γ` has to be countable, as every discrete
subgroup is, and to have a fundamental domain, as the image of every subgroup of `SL(2, ℤ)` does. As
in `IsMaassFormOfWeight`, the multiplier is any function `v : Γ → S¹`, since those of non-integral
weight are not homomorphisms in general. If `Γ` lies in `SL(2, ℝ)` and has a multiplier system of
weight `k` (`ModularForm.IsMultiplierSystemOfWeight`), as every subgroup of `SL(2, ℤ)` does, then
`v` has to be one too for the space to be nonzero. -/
def maassSpaceOfWeight : Submodule ℂ (ℍ → ℂ) where
  carrier := {F | IsMaassFormOfWeight Γ k (F ∘ ofComplex) eigenvalue v}
  add_mem' hF hG := hF.add hG
  zero_mem' := isMaassFormOfWeight_fun_zero k v eigenvalue
  smul_mem' c _ hF := hF.const_mul c

/-- **The space consists of all Maass forms of `IsMaassFormOfWeight`**, restricted to `ℍ`: a
function `f` on `ℂ` is a Maass form if and only if its restriction to `ℍ` is in the space, as its
values outside `ℍ` do not matter. For instance, the space of weight `k ≥ 0` on `SL(2, ℤ)` with the
eta multiplier contains the nonzero function `y^(k/2) η(z)^{2k}`, for `λ = (k/2)(1 - k/2)`. -/
lemma comp_coe_mem_maassSpaceOfWeight_iff : (fun z : ℍ ↦ f z) ∈
    maassSpaceOfWeight Γ k v eigenvalue ↔ IsMaassFormOfWeight Γ k f eigenvalue v := by
  have h : Set.EqOn ((fun z : ℍ ↦ f z) ∘ ofComplex) f {z | 0 < z.im} := fun z hz ↦ by
    simp [ofComplex_apply_of_im_pos hz]
  exact ⟨fun hf ↦ hf.congr h, fun hf ↦ hf.congr h.symm⟩

/-- **The transformation property of Maass forms** (LMFDB `mf.transformation_property`): a Maass
form `F` of weight `k ∈ ℝ` and multiplier `v` on `Γ` satisfies
`F(γz) = v(γ) exp(ik Arg(cz + d)) F(z)` for all `z ∈ ℍ` and `γ = (a, b; c, d) ∈ Γ`. -/
lemma apply_smul_of_mem_maassSpaceOfWeight (hF : F ∈ maassSpaceOfWeight Γ k v eigenvalue) :
    F ((γ : GL (Fin 2) ℝ) • z) = v γ * Complex.exp (Complex.I * k * (denom γ z).arg) * F z := by
  have h : maassSlash k (F ∘ ofComplex) γ z = v γ * (F ∘ ofComplex) z := hF.2.2.1 γ z
  rw [maassSlash, Function.comp_apply, Function.comp_apply, ofComplex_apply, ofComplex_apply,
    Complex.exp_neg, inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)] at h
  rw [h]
  ring1

/-- **The spaces of Maass forms of two different eigenvalues meet in `0`**, for the same weight,
multiplier and group: `(Δ_k + a) F = 0 = (Δ_k + b) F` gives `(a - b) F = 0`. -/
lemma disjoint_maassSpaceOfWeight (hab : a ≠ b) :
    Disjoint (maassSpaceOfWeight Γ k v a) (maassSpaceOfWeight Γ k v b) := by
  refine Submodule.disjoint_def.mpr fun F hF hF' ↦ funext fun z ↦ ?_
  have h : (a - b) * (F ∘ ofComplex) z = 0 := by
    linear_combination hF.2.2.2 z z.im_pos - hF'.2.2.2 z z.im_pos
  simpa [sub_ne_zero.mpr hab] using h

/-- **A sum of two nonzero Maass forms of different eigenvalues is not a Maass form** (LMFDB `mf`),
for the same weight, multiplier and group, whatever the eigenvalue `c`: so the Maass forms of a
given weight and multiplier system on a given group do not form a vector space as soon as two
eigenvalues occur. If `F + G` had the eigenvalue `c`, then `(c - a) F = (b - c) G` would have both
eigenvalues `a` and `b`, hence be `0`, and `a = c = b`. -/
lemma add_notMem_maassSpaceOfWeight (hF : F ∈ maassSpaceOfWeight Γ k v a)
    (hG : G ∈ maassSpaceOfWeight Γ k v b) (hF0 : F ≠ 0) (hG0 : G ≠ 0) (hab : a ≠ b) :
    F + G ∉ maassSpaceOfWeight Γ k v c := by
  intro hFG
  have h : (c - a) • F = (b - c) • G := funext fun z ↦ by
    have h1 : maassLaplacian k (fun u ↦ (F ∘ ofComplex) u + (G ∘ ofComplex) u) z +
        c * ((F ∘ ofComplex) z + (G ∘ ofComplex) z) = 0 := hFG.2.2.2 z z.im_pos
    rw [maassLaplacian_add (contDiffAt_two_of_contDiffOn hF.1 z.im_pos)
      (contDiffAt_two_of_contDiffOn hG.1 z.im_pos)] at h1
    have h2 : (c - a) * (F ∘ ofComplex) z = (b - c) * (G ∘ ofComplex) z := by
      linear_combination h1 - hF.2.2.2 z z.im_pos - hG.2.2.2 z z.im_pos
    simpa using h2
  have h0 : (c - a) • F = 0 := Submodule.disjoint_def.mp (disjoint_maassSpaceOfWeight hab) _
    (Submodule.smul_mem _ _ hF) (h ▸ Submodule.smul_mem _ _ hG)
  rw [h0, eq_comm, smul_eq_zero_iff_left hG0, sub_eq_zero] at h
  rw [smul_eq_zero_iff_left hF0, sub_eq_zero] at h0
  exact hab <| h0.symm.trans h.symm

/-- **Weight `0` with the trivial multiplier**: the space consists of the Maass forms of weight `0`
on `Γ` of `IsMaassForm`. -/
lemma mem_maassSpaceOfWeight_zero_one_iff :
    F ∈ maassSpaceOfWeight Γ 0 1 eigenvalue ↔ IsMaassForm Γ (F ∘ ofComplex) eigenvalue :=
  isMaassFormOfWeight_zero_iff _

lemma isMaassFormOfWeight_zero_nebentypusMultiplier_iff : IsMaassFormOfWeight
    ((Gamma0 N).map (mapGL ℝ)) 0 f eigenvalue (nebentypusMultiplier χ.toUnitHom) ↔
      IsMaassFormWithCharacter N χ f eigenvalue := by
  have hχ (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 N) :
      (nebentypusMultiplier χ.toUnitHom ⟨mapGL ℝ γ, Subgroup.mem_map_of_mem _ hγ⟩ : ℂ) =
        χ (γ 1 1 : ℤ) := by
    rw [coe_nebentypusMultiplier_apply_mapGL χ.toUnitHom ⟨γ, hγ⟩]
    simp [Gamma0Map_apply]
  have h0 (γ : SL(2, ℤ)) (z : ℍ) : maassSlash 0 f (mapGL ℝ γ) z = f ↑(γ • z) := by
    rw [maassSlash, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
    rfl
  have hD :
      IsFundamentalDomain (((Gamma0 N).map (mapGL ℝ)).map ProjGenLinGroup.mk) (gammaZeroDomain N) :=
    isFundamentalDomain_pgl_iff.mpr (isFundamentalDomain_gammaZeroDomain N)
  refine ⟨fun hf ↦ ⟨hf.1, hf.integrableOn hD, fun γ hγ z ↦ ?_, by simpa [maassLaplacian] using
    hf.2.2.2⟩, fun hf ↦ ⟨hf.1, ⟨_, hD, hf.2.1⟩, ?_, by simpa [maassLaplacian] using hf.2.2.2⟩⟩
  · rw [← h0, ← hχ γ hγ]
    exact hf.2.2.1 ⟨_, Subgroup.mem_map_of_mem _ hγ⟩ z
  · rintro ⟨_, γ, hγ, rfl⟩ z
    rw [h0, hf.2.2.1 γ hγ z, hχ γ hγ]

/-- **Weight `0` with a character on `Γ₀(N)`**: for the multiplier `γ ↦ χ(d)` of a Dirichlet
character `χ` modulo `N`, the space is the space `M(N, χ, λ)` of `maassSpace`. -/
lemma maassSpaceOfWeight_zero_eq_maassSpace : maassSpaceOfWeight ((Gamma0 N).map (mapGL ℝ)) 0
    (nebentypusMultiplier χ.toUnitHom) eigenvalue = maassSpace N χ eigenvalue :=
  Submodule.ext fun _ ↦ isMaassFormOfWeight_zero_nebentypusMultiplier_iff χ

end UpperHalfPlane
