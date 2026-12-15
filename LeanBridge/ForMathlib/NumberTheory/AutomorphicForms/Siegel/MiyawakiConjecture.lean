import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SiegelLift

/-!
# Miyawaki's conjecture of type II

Let `k` be even. Miyawaki's conjecture of type II (LMFDB `mf.siegel.lift.miyawaki2`) asserts that
every pair of normalised Hecke eigenforms `f ∈ S_{2k-2}(SL(2, ℤ))` and `g ∈ S_{k-2}(SL(2, ℤ))` has a
Miyawaki lift of type II (`SiegelUpperHalfSpace.IsMiyawakiLiftTypeII`): a Siegel Hecke cusp
eigenform `F ∈ S_k(Sp(6, ℤ))` with

`L^st(F, s) = L(f, s + k - 1) L(f, s + k - 2) L^st(g, s)` and
`L^spin(F, s) = L(g, s - k + 1) L(g, s - k + 2) L(f ⊗ g, s)`,

stated for the Euler factors at every prime. Miyawaki predicted it from Hecke eigenvalues of the
cusp form of weight `14`, the first weight with such a pair `(f, g)`, and Heim gave the general
form.

The conjecture is stated here and not proved. In the literature, Atobe deduces from Arthur's
multiplicity formula that there is an `F` with this standard L-function (Theorem 1.1 and Remark 1.2
(2)), and Theorem 7.15 of Chenevier and Gan determines the spinor L-function of an `F` with this
standard L-function. Both rest on Arthur's endoscopic classification, which Chenevier and Gan use
under the hypothesis of the twisted weighted fundamental lemma.

## Main definitions

* `SiegelUpperHalfSpace.MiyawakiConjectureTypeII` (LMFDB `mf.siegel.lift.miyawaki2`): Miyawaki's
  conjecture of type II.

## References

* I. Miyawaki, *Numerical examples of Siegel cusp forms of degree 3 and their zeta-functions*, Mem.
  Fac. Sci. Kyushu Univ. Ser. A 46 (1992), 307–339.
* B. Heim, *On the modularity of the GL₂-twisted spinor L-function*, Abh. Math. Semin. Univ. Hambg.
  80 (2010), 71–86.
* H. Atobe, *Applications of Arthur's multiplicity formula to Siegel modular forms*,
  arXiv:1810.09089.
* G. Chenevier and W. T. Gan, *Triality and functoriality*, arXiv:2510.21169.
-/

open HeckeRing GL2

/-- **Miyawaki's conjecture of type II** (LMFDB `mf.siegel.lift.miyawaki2`), as a statement: for
every even `k` and all normalised Hecke eigenforms `f ∈ S_{2k-2}(SL(2, ℤ))` and
`g ∈ S_{k-2}(SL(2, ℤ))` there is a Miyawaki lift of type II
(`SiegelUpperHalfSpace.IsMiyawakiLiftTypeII`), a Siegel Hecke cusp eigenform `F ∈ S_k(Sp(6, ℤ))`
whose Euler factors at every prime `p` are
`Q_p^st(F, X) = Q_p(f, p^{1-k} X) Q_p(f, p^{2-k} X) Q_p^st(g, X)` and
`Q_p^spin(F, X) = Q_p(g, p^{k-1} X) Q_p(g, p^{k-2} X) Q_p(f ⊗ g, X)`. -/
def SiegelUpperHalfSpace.MiyawakiConjectureTypeII : Prop :=
  ∀ k : ℤ, Even k → ∀ (f : Newform 1 (2 * k - 2)) (g : Newform 1 (k - 2)),
    ∃ F, IsMiyawakiLiftTypeII f g F
