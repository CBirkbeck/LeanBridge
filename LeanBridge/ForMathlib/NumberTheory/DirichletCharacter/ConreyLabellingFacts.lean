import TauCeti.NumberTheory.DirichletCharacter.Conrey

/-!
# Facts about the Conrey labelling

Tau Ceti's Conrey labelling `TauCeti.conreyCharacter q : (ℤ/q)ˣ ≃* DirichletCharacter ℂ q`,
`m ↦ χ_q(m, ·)` (LMFDB `character.dirichlet.conrey`), names the Dirichlet characters modulo `q` by
the units modulo `q`. Being an isomorphism, it gives `χ_q(1, ·) = 1` and shows that every character
is some `χ_q(n, ·)`, and Tau Ceti proves the symmetry `χ_q(m, n) = χ_q(n, m)`. This file proves the
other facts that the knowl states about the labelling.

* The LMFDB label `q.n`, with `1 ≤ n < max(q, 2)` and `n` coprime to `q`, identifies the character
  `χ_q(n, ·)`: the map `n ↦ χ_q(n, ·)` is a bijection from these `n` onto the characters
  modulo `q`.
* `χ_q(m, ·)` is real when `m ^ 2 ≡ 1 mod q`: it is quadratic, so its values lie in `{0, ±1}`.
* `χ_4(3, ·)` is the unique nontrivial character modulo `4`.
* For an odd prime `p`, the Conrey generator `g_p` is the least positive integer that is a
  primitive root modulo every power of `p`.

## Main results

* `DirichletCharacter.bijective_conreyCharacter_unitOfCoprime`: the labels `q.n` identify the
  characters.
* `DirichletCharacter.isQuadratic_conreyCharacter`,
  `DirichletCharacter.range_conreyCharacter_subset`: `χ_q(m, ·)` is quadratic, hence real, when
  `m ^ 2 = 1`.
* `DirichletCharacter.ne_one_iff_eq_conreyCharacter_four_three`: the nontrivial character modulo `4`
  is `χ_4(3, ·)`.
* `DirichletCharacter.isLeast_conreyGenerator`: the Conrey generator is the least positive integer
  that is a primitive root modulo every power of `p`.

## References

* B. Conrey, as described by the LMFDB Collaboration, *Conrey labels for Dirichlet characters*,
  <https://www.lmfdb.org/knowledge/show/character.dirichlet.conrey>.
-/

open TauCeti

namespace DirichletCharacter

variable {q : ℕ} [NeZero q] {m : (ZMod q)ˣ}

/-- **The Conrey labels identify the characters** (LMFDB `character.dirichlet.conrey`): the map
`n ↦ χ_q(n, ·)` is a bijection from the natural numbers `n` with `1 ≤ n < max(q, 2)` coprime to `q`
onto the Dirichlet characters modulo `q`. -/
lemma bijective_conreyCharacter_unitOfCoprime : Function.Bijective
    fun n : {n : ℕ // 1 ≤ n ∧ n < max q 2 ∧ n.Coprime q} ↦
    conreyCharacter q (ZMod.unitOfCoprime n.1 n.2.2.2) := by
  refine (conreyCharacter q).bijective.comp ⟨?_, fun u ↦ ?_⟩
  · rintro ⟨n, hn1, hnq, _⟩ ⟨n', hn1', hnq', _⟩ h
    have h' : (n : ZMod q) = n' := congrArg Units.val h
    rw [ZMod.natCast_eq_natCast_iff'] at h'
    rw [Subtype.mk.injEq]
    rcases eq_or_ne q 1 with rfl | hq
    · omega
    · have hq2 : max q 2 = q := max_eq_left <| (Nat.two_le_iff q).mpr ⟨NeZero.ne q, hq⟩
      rwa [Nat.mod_eq_of_lt (hnq.trans_eq hq2), Nat.mod_eq_of_lt (hnq'.trans_eq hq2)] at h'
  · rcases eq_or_ne q 1 with rfl | hq
    · exact ⟨⟨1, le_rfl, by norm_num, Nat.coprime_one_left 1⟩, Subsingleton.elim _ _⟩
    · refine ⟨⟨(u : ZMod q).val, Nat.pos_of_ne_zero fun h0 ↦ hq ?_,
        (ZMod.val_lt _).trans_le (le_max_left q 2), ZMod.val_coe_unit_coprime u⟩,
        Units.ext <| ZMod.natCast_zmod_val _⟩
      exact Nat.coprime_zero_left q |>.mp (h0 ▸ ZMod.val_coe_unit_coprime u)

/-- **A Conrey character with `m ^ 2 = 1` is quadratic** (LMFDB `character.dirichlet.conrey`):
`χ_q(m, ·) ^ 2 = χ_q(m ^ 2, ·) = 1`. -/
lemma isQuadratic_conreyCharacter (hm : m ^ 2 = 1) : (conreyCharacter q m).IsQuadratic :=
  MulChar.isQuadratic_iff_sq_eq_one.mpr <| by rw [← map_pow, hm, map_one]

/-- **A Conrey character with `m ^ 2 = 1` is real** (LMFDB `character.dirichlet.conrey`): the
values of `χ_q(m, ·)` lie in `ℝ`. -/
lemma range_conreyCharacter_subset (hm : m ^ 2 = 1) :
    Set.range (conreyCharacter q m) ⊆ Set.range ((↑) : ℝ → ℂ) := by
  rintro _ ⟨a, rfl⟩
  rcases isQuadratic_conreyCharacter hm a with h | h | h
  exacts [⟨0, by rw [h, Complex.ofReal_zero]⟩, ⟨1, by rw [h, Complex.ofReal_one]⟩,
    ⟨-1, by rw [h, Complex.ofReal_neg, Complex.ofReal_one]⟩]

/-- **`χ_4(3, ·)` is the unique nontrivial character modulo `4`** (LMFDB
`character.dirichlet.conrey`). -/
lemma ne_one_iff_eq_conreyCharacter_four_three (χ : DirichletCharacter ℂ 4) :
    χ ≠ 1 ↔ χ = conreyCharacter 4 (ZMod.unitOfCoprime 3 (by norm_num)) := by
  rcases (conreyCharacter 4).surjective χ with ⟨u, rfl⟩
  rw [Ne, MulEquiv.map_eq_one_iff, (conreyCharacter 4).injective.eq_iff]
  revert u
  decide

/-- **The Conrey generator is the least positive primitive root modulo every power of `p`**
(LMFDB `character.dirichlet.conrey`), for an odd prime `p`. -/
lemma isLeast_conreyGenerator {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : IsLeast
    {g : ℕ | 0 < g ∧ ∀ e, orderOf (g : ZMod (p ^ e)) = (p ^ e).totient} (conreyGenerator p) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, orderOf_conreyGenerator hp hp2⟩,
    fun g hg ↦ conreyGenerator_le (hg.2 2)⟩
  have h : orderOf (conreyGenerator p : ZMod (p ^ 1)) = (p ^ 1).totient :=
    orderOf_conreyGenerator hp hp2 1
  rw [pow_one, h0, Nat.cast_zero, orderOf_eq_zero_iff'.mpr fun n hn ↦ ?_] at h
  · exact (Nat.totient_pos.mpr hp.pos).ne h
  · rw [zero_pow hn.ne']
    exact zero_ne_one

end DirichletCharacter
