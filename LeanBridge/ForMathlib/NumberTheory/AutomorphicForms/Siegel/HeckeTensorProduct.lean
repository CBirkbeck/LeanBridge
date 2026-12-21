import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.HeckeFactorization
import LeanBridge.ForMathlib.RingTheory.PiTensorProduct.RestrictedProductMap
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import TauCeti.NumberTheory.HeckeRing.Algebra
import TauCeti.NumberTheory.HeckeRing.Map.Submonoid

/-!
# The Hecke algebra of `Sp(2g, ℤ)` is the restricted tensor product of its local Hecke algebras

Let `Γ = Sp(2g, ℤ)` and `S = GSp(2g, ℚ)⁺ ∩ M(2g, ℤ)`, and for a prime `p` let `S_p` be the semigroup
of the elements of `S` whose multiplier is a power of `p`, which is `heckeMonoidAt (Fin g) p` by
`SiegelUpperHalfSpace.mem_heckeMonoidAt_iff`. The Hecke algebra `𝓗` of `Γ` has the double cosets
`ΓxΓ` with `x ∈ S` as a basis, and its local Hecke algebra `𝓗_p` those with `x ∈ S_p`. The LMFDB
(`mf.siegel.hecke_operator`) states that `𝓗` is the tensor product of the `𝓗_p` over all primes `p`.
A tensor product of infinitely many algebras has to be read as the restricted one with respect to
their identities, here the double cosets `Γ` in the `𝓗_p`: the direct limit of the tensor products
`⨂_{p ∈ T} 𝓗_p` over the finite sets `T` of primes, along the maps which adjoin identities
(`TauCeti.RestrictedTensorAlgebra`). It is spanned by the pure tensors `⨂ f_p` with `f_p = 1` for
all but finitely many `p`.

The isomorphism is `⨂ f_p ↦ ∏ f_p`, which is multiplicative since `𝓗` is commutative. It is
surjective: every `x ∈ S` is a product of elements `x_p ∈ S_p` for finitely many primes `p`
(`SiegelUpperHalfSpace.HasMultiplier.exists_mul_eq`), and the double cosets of the `x_p` multiply to
the one of `x` (`SiegelUpperHalfSpace.single_mul_single_of_coprime`). It is injective: on the tensor
product over a finite set of primes it maps the basis of the `⨂ Γx_pΓ` to the double cosets of the
`∏ x_p`, which are distinct since the double coset of `∏ x_p` determines those of the `x_p`
(`SiegelUpperHalfSpace.mk_eq_mk_of_coprime`). This holds in every degree `g` and over every
commutative ring `R` of coefficients.

The instances `SMulCommClass R (HeckeRing Δ H R) (HeckeRing Δ H R)` and
`IsScalarTower R (HeckeRing Δ H R) (HeckeRing Δ H R)`, for every Hecke triple, let the restricted
tensor product of a family of Hecke algebras be formed, as instance search does not find them for a
family. The instance `Fact (SymplecticGroup.IsArithmetic (SymplecticGroup.integral l))` records that
`Sp(2g, ℤ)` is arithmetic, for its Hecke algebras `SiegelUpperHalfSpace.siegelHeckeRingOf` and
`SiegelUpperHalfSpace.localSiegelHeckeRingOf`.

## Main definitions

* `SiegelUpperHalfSpace.localHeckeHom` (LMFDB `mf.siegel.hecke_operator`): the inclusion `𝓗_p → 𝓗`.
* `SiegelUpperHalfSpace.heckeTensorEquiv` (LMFDB `mf.siegel.hecke_operator`): the isomorphism
  `⨂'_p 𝓗_p ≅ 𝓗` over a commutative ring `R`; over `ℂ` these are the algebras
  `SiegelUpperHalfSpace.localSiegelHeckeRing` and `SiegelUpperHalfSpace.siegelHeckeRing`.
* `SiegelUpperHalfSpace.siegelHeckeTensorEquiv` (LMFDB `mf.siegel.hecke_operator`): the isomorphism
  `⨂'_p 𝓗_p(Γ) ≅ 𝓗(Γ)` for `Γ = Sp(2g, ℤ)` as a subgroup of `Sp(2g, ℚ)`, between the algebras
  `SiegelUpperHalfSpace.localSiegelHeckeRingOf` and `SiegelUpperHalfSpace.siegelHeckeRingOf`.

## Main results

* `SiegelUpperHalfSpace.heckeTensorEquiv_tprod`: the isomorphism is `⨂ f_p ↦ ∏ f_p`.
* `SiegelUpperHalfSpace.siegelHeckeTensorEquiv_restrictedSingleHom`: on every factor `𝓗_p(Γ)` the
  second isomorphism is the inclusion in `𝓗(Γ)`.

## References

* A. N. Andrianov, *Quadratic forms and Hecke operators*, Grundlehren 286 (1987), §3.3.
* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton University
  Press (1971), Proposition 3.16 (for `GL_n`).
-/

open Module PiTensorProduct SiegelUpperHalfSpace TauCeti

open HeckeCosetModule (single)

open scoped TensorProduct

variable (R : Type*) [CommRing R] (n : ℕ)

local notation "Γₙ" => heckeGamma (Fin n)

local notation "𝓗" => HeckeRing (heckeMonoid (Fin n)) Γₙ R

local notation "𝓗_[" p "]" => HeckeRing (heckeMonoidAt (Fin n) p) Γₙ R

namespace SiegelUpperHalfSpace

instance {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G} [IsHeckeTriple Δ H H] :
    SMulCommClass R (HeckeRing Δ H R) (HeckeRing Δ H R) :=
  Algebra.to_smulCommClass

instance {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G} [IsHeckeTriple Δ H H] :
    IsScalarTower R (HeckeRing Δ H R) (HeckeRing Δ H R) :=
  .right

/-- The **inclusion `𝓗_p → 𝓗` of the local Hecke algebra at `p` of `Γ = Sp(2g, ℤ)` in its Hecke
algebra** (LMFDB `mf.siegel.hecke_operator`), `ΓxΓ ↦ ΓxΓ` for `x ∈ S_p`. -/
noncomputable def localHeckeHom (p : ℕ) : 𝓗_[p] →ₐ[R] 𝓗 :=
  .mk' (HeckeCosetModule.mapSubmonoidRingHom R (heckeMonoidAt_le_heckeMonoid p)) fun c f ↦
    map_smul (HeckeCosetModule.mapSubmonoid R (heckeMonoidAt_le_heckeMonoid p)) c f

lemma localHeckeHom_single (p : ℕ) (D : HeckeCoset (heckeMonoidAt (Fin n) p) Γₙ Γₙ) (a : R) :
    localHeckeHom R n p (single R D a) =
      single R (D.map (heckeMonoidAt_le_heckeMonoid p) le_rfl le_rfl) a :=
  HeckeCosetModule.mapSubmonoidRingHom_single R (heckeMonoidAt_le_heckeMonoid p) D a

lemma localHeckeHom_injective (p : ℕ) : Function.Injective (localHeckeHom R n p) :=
  HeckeCosetModule.mapSubmonoidRingHom_injective R (heckeMonoidAt_le_heckeMonoid p)

variable {n} in
private lemma exists_localHeckeHom_single {p : Nat.Primes}
    (D : HeckeCoset (heckeMonoidAt (Fin n) p) Γₙ Γₙ) : ∃ (α : heckeMonoid (Fin n)) (k : ℕ),
    HasMultiplier α.val (p.val ^ k) ∧
      D.map (heckeMonoidAt_le_heckeMonoid p) le_rfl le_rfl = .mk _ _ α := by
  induction D using HeckeCoset.induction with
  | h x =>
    rcases (mem_heckeMonoidAt_iff p.2).mp x.2 with ⟨k, hk⟩
    exact ⟨⟨x, hk.mem_heckeMonoid⟩, k, hk, HeckeCoset.map_mk _ _ _ _⟩

private lemma exists_prod_localHeckeHom_single {S : Finset Nat.Primes} (T : Finset S)
    (D : ∀ p : S, HeckeCoset (heckeMonoidAt (Fin n) p) Γₙ Γₙ) : ∃ (α : heckeMonoid (Fin n)) (r : ℕ),
    HasMultiplier α.val r ∧ (∀ p ∉ T, p.val.val.Coprime r) ∧
      ∏ p ∈ T, localHeckeHom R n p (single R (D p) 1) = single R (.mk _ _ α) 1 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, 1, hasMultiplier_of_mem_heckeGamma (one_mem _), by simp, rfl⟩
  | insert q T hq ih =>
    rcases ih with ⟨α, r, hα, hr, h⟩
    rcases exists_localHeckeHom_single (D q) with ⟨β, k, hβ, hD⟩
    refine ⟨β * α, q.val.val ^ k * r, hβ.mul hα, fun p hp ↦ ?_, ?_⟩
    · rw [Finset.mem_insert, not_or] at hp
      refine .mul_right (.pow_right k ?_) (hr p hp.2)
      exact (Nat.coprime_primes p.val.2 q.val.2).mpr fun h ↦ hp.1 (Subtype.ext (Subtype.ext h))
    · rw [Finset.prod_insert hq, h, localHeckeHom_single, hD,
        single_mul_single_of_coprime R hβ hα ((hr q hq).pow_left k)]

variable [Nontrivial R] in
private lemma eq_of_prod_localHeckeHom_single_eq {S : Finset Nat.Primes}
    {D D' : ∀ p : S, HeckeCoset (heckeMonoidAt (Fin n) p) Γₙ Γₙ}
    (h : ∏ p : S, localHeckeHom R n p (single R (D p) 1) =
      ∏ p : S, localHeckeHom R n p (single R (D' p) 1)) : D = D' := by
  funext q
  have hq : q ∉ Finset.univ.erase q := Finset.notMem_erase q _
  rcases exists_localHeckeHom_single (D q) with ⟨β, k, hβ, hD⟩
  rcases exists_localHeckeHom_single (D' q) with ⟨β', k', hβ', hD'⟩
  rcases exists_prod_localHeckeHom_single R n (.erase .univ q) D with ⟨α, r, hα, hr, hDα⟩
  rcases exists_prod_localHeckeHom_single R n (.erase .univ q) D' with ⟨α', r', hα', hr', hDα'⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), hDα, localHeckeHom_single, hD,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), hDα', localHeckeHom_single, hD',
    single_mul_single_of_coprime R hβ hα ((hr q hq).pow_left k),
    single_mul_single_of_coprime R hβ' hα' ((hr' q hq).pow_left k')] at h
  refine HeckeCoset.map_injective_of_le _ (hD.trans (Eq.trans ?_ hD'.symm))
  exact mk_eq_mk_of_coprime hβ hα hβ' hα' ((hr' q hq).pow_left k) ((hr q hq).pow_left k')
    (Finsupp.single_left_injective one_ne_zero h)

private lemma productMap_localHeckeHom_injective (S : Finset Nat.Primes) :
    Function.Injective (productMap fun p : S ↦ localHeckeHom R n p) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have h : Subsingleton (⨂[R] p : S, 𝓗_[p]) := Module.subsingleton R _
    exact Function.injective_of_subsingleton _
  · let b (p : S) : Basis (HeckeCoset (heckeMonoidAt (Fin n) p) Γₙ Γₙ) R 𝓗_[p] :=
      Finsupp.basisSingleOne
    let c : Basis (HeckeCoset (heckeMonoid (Fin n)) Γₙ Γₙ) R 𝓗 := Finsupp.basisSingleOne
    have h (D : ∀ p : S, HeckeCoset (heckeMonoidAt (Fin n) p) Γₙ Γₙ) :
        productMap (fun p : S ↦ localHeckeHom R n p) (Basis.piTensorProduct b D) =
          ∏ p : S, localHeckeHom R n p (single R (D p) 1) := by
      rw [Basis.piTensorProduct_apply, productMap_tprod]
      rfl
    have hE (D : ∀ p : S, HeckeCoset (heckeMonoidAt (Fin n) p) Γₙ Γₙ) :
        ∃ E, productMap (fun p : S ↦ localHeckeHom R n p) (Basis.piTensorProduct b D) = c E := by
      rcases exists_prod_localHeckeHom_single R n Finset.univ D with ⟨α, -, -, -, hα⟩
      exact ⟨.mk _ _ α, (h D).trans hα⟩
    choose E hE using hE
    have hE' : Function.Injective E := fun D D' hD ↦
      eq_of_prod_localHeckeHom_single_eq R n <| by rw [← h, ← h, hE, hE, hD]
    refine LinearMap.injective_of_linearIndependent (R := R) (v := Basis.piTensorProduct b)
      (f := (productMap fun p : S ↦ localHeckeHom R n p).toLinearMap)
      (Basis.piTensorProduct b).span_eq ?_
    rw [(funext hE : (productMap fun p : S ↦ localHeckeHom R n p).toLinearMap ∘
      Basis.piTensorProduct b = c ∘ E)]
    exact c.linearIndependent.comp E hE'

private lemma exists_restrictedProductMap_eq_single {r : ℕ} {α : heckeMonoid (Fin n)}
    (hα : HasMultiplier α.val r) : ∃ x,
    restrictedProductMap (fun p : Nat.Primes ↦ localHeckeHom R n p) x = single R (.mk _ _ α) 1 := by
  induction r using Nat.recOnPrimeCoprime generalizing α with
  | zero => exact (hα.pos.ne' rfl).elim
  | prime_pow p k hp =>
    let β : heckeMonoidAt (Fin n) p := ⟨α, (mem_heckeMonoidAt_iff hp).mpr ⟨k, hα⟩⟩
    exact ⟨_, (restrictedProductMap_restrictedSingleHom (fun p : Nat.Primes ↦ localHeckeHom R n p)
      ⟨p, hp⟩ (single R (.mk _ _ β) 1)).trans (localHeckeHom_single ..)⟩
  | coprime a b _ _ hab ha hb =>
    rcases hα.exists_mul_eq hab with ⟨y, z, hy, hz, hyz⟩
    rcases ha (α := ⟨y, hy.mem_heckeMonoid⟩) hy with ⟨u, hu⟩
    rcases hb (α := ⟨z, hz.mem_heckeMonoid⟩) hz with ⟨v, hv⟩
    refine ⟨u * v, ?_⟩
    rw [map_mul, hu, hv, single_mul_single_of_coprime R hy hz hab]
    exact congrArg (single R · 1) (HeckeCoset.mk_congr_val hyz)

private lemma restrictedProductMap_localHeckeHom_bijective :
    Function.Bijective (restrictedProductMap fun p : Nat.Primes ↦ localHeckeHom R n p) := by
  refine ⟨restrictedProductMap_injective _ (productMap_localHeckeHom_injective R n), fun f ↦ ?_⟩
  induction f using HeckeCosetModule.induction_linear with
  | h0 => exact ⟨0, map_zero _⟩
  | hadd f g hf hg =>
    rcases hf with ⟨x, rfl⟩
    rcases hg with ⟨y, rfl⟩
    exact ⟨x + y, map_add _ x y⟩
  | hsingle D a =>
    induction D using HeckeCoset.induction with
    | h α =>
      rcases exists_hasMultiplier α.2 with ⟨r, hr⟩
      rcases exists_restrictedProductMap_eq_single R n hr with ⟨x, hx⟩
      exact ⟨a • x, by rw [map_smul, hx, HeckeCosetModule.smul_single_one]⟩

/-- **The Hecke algebra `𝓗` of `Γ = Sp(2g, ℤ)` is the restricted tensor product of its local Hecke
algebras `𝓗_p`** (LMFDB `mf.siegel.hecke_operator`): `⨂'_p 𝓗_p ≅ 𝓗`, `⨂ f_p ↦ ∏ f_p`, in every
degree `g` and over every commutative ring `R` of coefficients. The tensor product over the
infinitely many primes `p` is restricted with respect to the identities of the `𝓗_p`: it is the
direct limit of the tensor products over the finite sets of primes. -/
noncomputable def heckeTensorEquiv :
    RestrictedTensorAlgebra R (fun p : Nat.Primes ↦ 𝓗_[p]) (fun _ ↦ 1) (fun _ ↦ .one) ≃ₐ[R] 𝓗 :=
  { Equiv.ofBijective _ (restrictedProductMap_localHeckeHom_bijective R n) with
    map_mul' := map_mul (restrictedProductMap fun p : Nat.Primes ↦ localHeckeHom R n p)
    map_add' := map_add (restrictedProductMap fun p : Nat.Primes ↦ localHeckeHom R n p)
    map_smul' := map_smul (restrictedProductMap fun p : Nat.Primes ↦ localHeckeHom R n p) }

lemma heckeTensorEquiv_restrictedSingleHom (p : Nat.Primes) (f : 𝓗_[p]) :
    heckeTensorEquiv R n (restrictedSingleHom R _ p f) = localHeckeHom R n p f :=
  restrictedProductMap_restrictedSingleHom (fun p : Nat.Primes ↦ localHeckeHom R n p) p f

/-- **The isomorphism `⨂'_p 𝓗_p ≅ 𝓗` maps `⨂ f_p` to `∏ f_p`** (LMFDB `mf.siegel.hecke_operator`),
where `f_p = 1` for all but finitely many primes `p`. -/
lemma heckeTensorEquiv_tprod (f : ∀ p : Nat.Primes, 𝓗_[p]) (hf : {p | f p ≠ 1}.Finite) :
    heckeTensorEquiv R n (RestrictedTensorAlgebra.tprod R _ f hf) =
      ∏ p ∈ hf.toFinset, localHeckeHom R n p (f p) :=
  restrictedProductMap_tprod (fun p : Nat.Primes ↦ localHeckeHom R n p) f hf

variable {n} in
/-- The isomorphism `⨂'_p 𝓗_p ≅ 𝓗` for Hecke pairs equal to those of `Γ = Sp(2g, ℤ)`. -/
private noncomputable def heckeTensorEquivOfEq {H : Subgroup (GL (Fin n ⊕ Fin n) ℚ)}
    {Δ : Submonoid (GL (Fin n ⊕ Fin n) ℚ)} {Δ' : ℕ → Submonoid (GL (Fin n ⊕ Fin n) ℚ)}
    [IsHeckeTriple Δ H H] [∀ p, IsHeckeTriple (Δ' p) H H] (hH : H = Γₙ)
    (hΔ : Δ = heckeMonoid (Fin n)) (hΔ' : Δ' = heckeMonoidAt (Fin n)) : RestrictedTensorAlgebra R
    (fun p : Nat.Primes ↦ HeckeRing (Δ' p) H R) (fun _ ↦ 1) (fun _ ↦ .one) ≃ₐ[R]
    HeckeRing Δ H R := by
  subst hH hΔ hΔ'
  exact heckeTensorEquiv R n

variable {n} in
private lemma heckeTensorEquivOfEq_restrictedSingleHom {H : Subgroup (GL (Fin n ⊕ Fin n) ℚ)}
    {Δ : Submonoid (GL (Fin n ⊕ Fin n) ℚ)} {Δ' : ℕ → Submonoid (GL (Fin n ⊕ Fin n) ℚ)}
    [IsHeckeTriple Δ H H] [∀ p, IsHeckeTriple (Δ' p) H H] (hH : H = Γₙ)
    (hΔ : Δ = heckeMonoid (Fin n)) (hΔ' : Δ' = heckeMonoidAt (Fin n)) (h : ∀ p, Δ' p ≤ Δ)
    (p : Nat.Primes) (f : HeckeRing (Δ' p) H R) :
    heckeTensorEquivOfEq R hH hΔ hΔ' (restrictedSingleHom R _ p f) =
      HeckeCosetModule.mapSubmonoid R (h p) f := by
  subst hH hΔ hΔ'
  exact heckeTensorEquiv_restrictedSingleHom R n p f

instance {l : Type*} [Fintype l] [DecidableEq l] :
    Fact (SymplecticGroup.IsArithmetic (SymplecticGroup.integral l)) :=
  ⟨SymplecticGroup.isArithmetic_integral l⟩

/-- **The Hecke algebra `𝓗(Γ)` of `Γ = Sp(2g, ℤ)`, as a subgroup of `Sp(2g, ℚ)`, is the restricted
tensor product of its local Hecke algebras `𝓗_p(Γ)`** (LMFDB `mf.siegel.hecke_operator`): this is
`SiegelUpperHalfSpace.heckeTensorEquiv` over `ℂ`, for the definitions of the Hecke algebras of
arithmetic subgroups of `Sp(2g, ℚ)`. -/
noncomputable def siegelHeckeTensorEquiv : RestrictedTensorAlgebra ℂ
    (fun p : Nat.Primes ↦ localSiegelHeckeRingOf (SymplecticGroup.integral (Fin n)) p) (fun _ ↦ 1)
    (fun _ ↦ .one) ≃ₐ[ℂ] siegelHeckeRingOf (SymplecticGroup.integral (Fin n)) :=
  heckeTensorEquivOfEq ℂ (heckeGammaOf_integral _) (heckeMonoidOf_eq_of_le le_rfl) <| funext <|
    heckeMonoidAtOf_eq_of_le le_rfl

/-- **On every factor, the isomorphism `⨂'_p 𝓗_p(Γ) ≅ 𝓗(Γ)` is the inclusion of `𝓗_p(Γ)` in `𝓗(Γ)`**
(LMFDB `mf.siegel.hecke_operator`), `ΓxΓ ↦ ΓxΓ`. This determines it, since the factors generate the
restricted tensor product. -/
lemma siegelHeckeTensorEquiv_restrictedSingleHom (p : Nat.Primes)
    (f : localSiegelHeckeRingOf (SymplecticGroup.integral (Fin n)) p) :
    siegelHeckeTensorEquiv n (restrictedSingleHom ℂ _ p f) =
      HeckeCosetModule.mapSubmonoid ℂ (heckeMonoidAtOf_le_heckeMonoidOf _ p) f :=
  heckeTensorEquivOfEq_restrictedSingleHom ℂ _ _ _ (heckeMonoidAtOf_le_heckeMonoidOf _) p f

end SiegelUpperHalfSpace
