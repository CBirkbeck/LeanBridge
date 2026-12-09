import TauCeti.RingTheory.Invariant.Profinite.Inertia

/-!
# Inertia groups under a quotient by a profinite group

Let a group `G` act on a ring `S` and a group `G'` on a ring `R ⊆ S`, compatibly along a surjection
`f : G → G'` whose kernel contains a subgroup `H` with `R = S^H`. Mathlib's
`Ideal.map_inertia_of_surjective` shows that `f` maps the inertia group of a prime `q` of `S` onto
that of the prime `q ∩ R`, when `H` is finite. The same holds when `G` is a topological group
acting continuously on the discrete ring `S` and `H` is compact and totally disconnected: these are
Tau Ceti's `Ideal.map_stabilizer_of_surjective_of_profinite` and
`Ideal.map_inertia_of_surjective_of_profinite`, for decomposition and inertia groups, which this
file imports.
-/
