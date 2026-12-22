import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.Matrix

/-!
# Cyclic isogenies between isogenous elliptic curves

Every isogeny of elliptic curves over a field `K` is a cyclic isogeny followed by a multiplication
map (`TauCeti.Isogeny.exists_isCyclic_mulByIntIsogenyOfNeZero_comp_eq`). So any two isogenous
elliptic curves are related by a cyclic isogeny, and the entries of the isogeny matrix are least
degrees of cyclic isogenies, never the infimum of an empty set.

## Main results

* `TauCeti.Isogeny.exists_isCyclic`: there is a cyclic isogeny between two elliptic curves as soon
  as there is an isogeny between them.
* `WeierstrassCurve.IsIsogenous.exists_isCyclic`: two isogenous elliptic curves are related by a
  cyclic isogeny.
* `WeierstrassCurve.isLeast_isogenyMatrix`: every entry of the isogeny matrix is the least degree of
  a cyclic isogeny between curves in the two classes.
* `WeierstrassCurve.exists_isCyclic_degree_eq_isogenyMatrix`: the entry at the classes of two curves
  is the degree of a cyclic isogeny between them.
-/

open TauCeti

variable {K : Type*} [Field K] {W W₁ W₂ : WeierstrassCurve K} [W.IsElliptic] [W₁.IsElliptic]
  [W₂.IsElliptic]

namespace TauCeti.Isogeny

/-- **There is a cyclic isogeny between two elliptic curves as soon as there is an isogeny** (LMFDB
`ec.isogeny_matrix`): every isogeny is a cyclic isogeny followed by a multiplication map. -/
lemma exists_isCyclic (h : Nonempty (Isogeny W₁.toAffine W₂.toAffine)) :
    ∃ ψ : Isogeny W₁.toAffine W₂.toAffine, ψ.IsCyclic := by
  rcases h with ⟨φ⟩
  rcases φ.exists_isCyclic_mulByIntIsogenyOfNeZero_comp_eq with ⟨-, -, ψ, hψ, -⟩
  exact ⟨ψ, hψ⟩

end TauCeti.Isogeny

namespace WeierstrassCurve

/-- **Two isogenous elliptic curves are related by a cyclic isogeny** (LMFDB `ec.isogeny`). -/
lemma IsIsogenous.exists_isCyclic (h : W₁.IsIsogenous W₂) :
    ∃ φ : Isogeny W₁.toAffine W₂.toAffine, φ.IsCyclic :=
  Isogeny.exists_isCyclic h

lemma IsomorphismClass.cyclicIsogenyDegrees_nonempty (c c' : W.isogenyClass) :
    (c.1.cyclicIsogenyDegrees c'.1).Nonempty := by
  rcases exists_isElliptic_of_mem_isogenyClass c.2 with ⟨V₁, _, h₁⟩
  rcases exists_isElliptic_of_mem_isogenyClass c'.2 with ⟨V₂, _, h₂⟩
  rcases ((mk_mem_isogenyClass_iff.mp (h₁ ▸ c.2)).symm.trans
    (mk_mem_isogenyClass_iff.mp (h₂ ▸ c'.2))).exists_isCyclic with ⟨φ, hφ⟩
  exact ⟨φ.degree, V₁, V₂, ‹_›, ‹_›, h₁, h₂, φ, hφ, rfl⟩

/-- **Every entry of the isogeny matrix is the least degree of a cyclic isogeny** (LMFDB
`ec.isogeny_matrix`) between curves in the two classes: such cyclic isogenies exist. -/
lemma isLeast_isogenyMatrix (c c' : W.isogenyClass) :
    IsLeast (c.1.cyclicIsogenyDegrees c'.1) (W.isogenyMatrix c c') :=
  ⟨Nat.sInf_mem (IsomorphismClass.cyclicIsogenyDegrees_nonempty c c'), fun _ ↦ Nat.sInf_le⟩

/-- **The entry of the isogeny matrix at the classes of two curves is the degree of a cyclic isogeny
between them** (LMFDB `ec.isogeny_matrix`). -/
lemma exists_isCyclic_degree_eq_isogenyMatrix (h₁ : (⟦W₁⟧ : IsomorphismClass K) ∈ W.isogenyClass)
    (h₂ : (⟦W₂⟧ : IsomorphismClass K) ∈ W.isogenyClass) : ∃ φ : Isogeny W₁.toAffine W₂.toAffine,
    φ.IsCyclic ∧ φ.degree = W.isogenyMatrix ⟨_, h₁⟩ ⟨_, h₂⟩ :=
  IsomorphismClass.mk_mem_cyclicIsogenyDegrees_iff.mp (isLeast_isogenyMatrix ⟨_, h₁⟩ ⟨_, h₂⟩).1

end WeierstrassCurve
