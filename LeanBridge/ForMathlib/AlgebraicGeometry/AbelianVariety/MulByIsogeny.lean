import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.TangentSpace

/-!
# Multiplication by a nonzero integer is an isogeny in characteristic zero

Let `A` be an abelian variety over a field `K` and `n` an integer. Multiplication by `n` on `A`,
`A.mulBy n` (Tau Ceti's `TauCeti.AlgebraicGeometry.AbelianVariety.mulBy`), is an isogeny when `n`
is invertible in `K` (Tau Ceti's
`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_mulBy_of_ne_zero`): its differential at the
identity is multiplication by `n` on the tangent space of `A`, which is injective. In
characteristic zero this covers every `n ≠ 0`.

When the characteristic `p` of `K` divides `n`, the differential of `[n]` is zero, and that `[n]` is
an isogeny then needs the theorem of the cube, which is not formalised. Neither is the degree
`n ^ (2 * dim A)` of `[n]`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_mulBy_of_charZero` (LMFDB `av.isogeny`): in
  characteristic zero, `[n]` is an isogeny for every `n ≠ 0`.

## References

* J. S. Milne, *Abelian Varieties*, Chapter I, Theorem 7.2.
-/

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] [CharZero K] (A : AbelianVariety K) {n : ℤ}

/-- **In characteristic zero, multiplication by a nonzero integer is an isogeny** (LMFDB
`av.isogeny`). -/
lemma isIsogeny_mulBy_of_charZero (hn : n ≠ 0) : IsIsogeny (A.mulBy n) :=
  A.isIsogeny_mulBy_of_ne_zero <| Int.cast_ne_zero.mpr hn

end TauCeti.AlgebraicGeometry.AbelianVariety
