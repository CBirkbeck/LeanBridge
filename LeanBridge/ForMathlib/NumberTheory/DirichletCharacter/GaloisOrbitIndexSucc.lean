import LeanBridge.ForMathlib.NumberTheory.DirichletCharacter.GaloisOrbitLabel
import Mathlib.Order.Fin.Tuple
import TauCeti.NumberTheory.DirichletCharacter.GaloisOrbitLabel

/-!
# The orbit index of a Dirichlet character and Tau Ceti's index of its Galois orbit

The LMFDB numbers the Galois orbits of the Dirichlet characters of modulus `q` from `1`, in the
lexicographic order of the trace vectors `(ord χ, tr χ(1), …, tr χ(q - 1))` (LMFDB
`character.dirichlet.galois_orbit_index`): this is LeanBridge's `DirichletCharacter.orbitIndex`.
Tau Ceti numbers the same orbits from `0` (`DirichletCharacter.galoisOrbitIndex`), in the order of
the keys `(ord χ, (tr χ(1), …, tr χ(q)))`, compared lexicographically, the traces being the sums
`MulChar.galoisTrace` over the orbit, read as real numbers. The traces are the same numbers
(`DirichletCharacter.valueTrace_eq_sum_galoisOrbit`), and the extra entry `tr χ(q) = tr χ(0)` of
Tau Ceti's key vanishes for `q ≥ 2`, as `0` is not a unit, while for `q = 1` there is a single
character. So the two orders of the characters agree, and Tau Ceti's index is the orbit index minus
one. In particular the character component of Tau Ceti's label prefix `N.k.a` of a newform
(`HeckeRing.GL2.Newform.labelPrefix`) is written `a` exactly as in the LMFDB label `N.a` of the
Galois orbit of its nebentypus (LMFDB `character.dirichlet.galois_orbit_label`).

## Main results

* `List.ofFn_lt_ofFn_iff`: tuples compare lexicographically as the lists of their entries.
* `DirichletCharacter.galoisOrbitKey_lt_galoisOrbitKey_iff_galoisOrbitTraceVector_lt`: Tau Ceti's
  sort key and the trace vector order the characters of modulus `q` in the same way.
* `DirichletCharacter.orbitIndex_eq_galoisOrbitIndex_add_one`: the orbit index is Tau Ceti's index
  plus one.
* `DirichletCharacter.galoisOrbitLabel_eq_letterCode_galoisOrbitIndex`: the label `q.a` of the
  Galois orbit of `χ` is written with the letter code of Tau Ceti's index.
-/

namespace List

variable {α : Type*} [LinearOrder α]

/-- **Tuples compare lexicographically as the lists of their entries.** -/
lemma ofFn_lt_ofFn_iff : ∀ {n : ℕ} {v w : Fin n → α}, ofFn v < ofFn w ↔ toLex v < toLex w
  | 0, v, w => by
    rw [Subsingleton.elim v w]
    exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  | n + 1, v, w => by
    rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail w, ofFn_succ, ofFn_succ, Fin.cons_zero,
      Fin.cons_zero, cons_lt_cons_iff, ofFn_lt_ofFn_iff]
    exact (Fin.pi_lex_lt_cons_cons fun {_} ↦ (· < ·)).symm

end List

namespace DirichletCharacter

variable {q : ℕ} {χ ψ : DirichletCharacter ℂ q}

variable (χ) in
lemma re_galoisTrace (x : ZMod q) : (χ.galoisTrace x).re = χ.valueTrace x := by
  rw [MulChar.galoisTrace_def, ← valueTrace_eq_sum_galoisOrbit, Complex.ratCast_re]

variable (χ) in
lemma ofFn_re_galoisTrace (hq : 2 ≤ q) :
    List.ofFn (fun i : Fin q ↦ (χ.galoisTrace (((i : ℕ) + 1 : ℕ) : ZMod q)).re) =
      ((List.range (q - 1)).map fun i ↦ χ.valueTrace ((i + 1 : ℕ) : ZMod q)).map (↑) ++ [0] := by
  rcases Nat.exists_eq_add_of_le' hq with ⟨m, rfl⟩
  have : Nontrivial (ZMod (m + 2)) := ZMod.nontrivial_iff.mpr (by omega)
  rw [List.ofFn_succ_last]
  congr 1
  · refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
    simp only [List.getElem_ofFn, Fin.val_castSucc, re_galoisTrace, List.getElem_map,
      List.getElem_range]
  · simp [MulChar.galoisTrace_def, MulChar.map_zero]

variable [NeZero q]

/-- **Tau Ceti's sort key and the trace vector order the characters in the same way.** -/
lemma galoisOrbitKey_lt_galoisOrbitKey_iff_galoisOrbitTraceVector_lt :
    ψ.galoisOrbitKey < χ.galoisOrbitKey ↔ ψ.galoisOrbitTraceVector < χ.galoisOrbitTraceVector := by
  rcases lt_or_ge q 2 with hq | hq
  · rcases (Nat.lt_succ_iff.mp hq).antisymm NeZero.one_le with rfl
    rw [level_one ψ, level_one χ]
    exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  rw [galoisOrbitKey_lt_galoisOrbitKey_iff, galoisOrbitTraceVector, galoisOrbitTraceVector,
    List.cons_lt_cons_iff, Nat.cast_lt, Nat.cast_inj, ← List.ofFn_lt_ofFn_iff,
    ofFn_re_galoisTrace ψ hq, ofFn_re_galoisTrace χ hq,
    List.append_lt_append_iff_lt_of_prefix (fun h ↦ h.eq_of_length (by simp))
      (fun h ↦ h.eq_of_length (by simp)),
    List.map_lt_map_iff _ fun _ _ h ↦ Rat.cast_lt.mpr h]
  simp

/-- **The orbit index is Tau Ceti's index of the Galois orbit plus one**: LeanBridge's orbit index
(LMFDB `character.dirichlet.galois_orbit_index`) counts from `1`, Tau Ceti's from `0`, and both
list the Galois orbits in the same order. -/
lemma orbitIndex_eq_galoisOrbitIndex_add_one : χ.orbitIndex = χ.galoisOrbitIndex + 1 := by
  have hfac : (galoisOrbitIndex (N := q)).FactorsThrough galoisOrbitTraceVector := fun _ _ h ↦
    galoisOrbitIndex_eq_galoisOrbitIndex_iff.mpr (galoisOrbitTraceVector_eq_iff.mp h)
  let G : List ℚ → ℕ := Function.extend (galoisOrbitTraceVector (q := q)) galoisOrbitIndex 0
  have hG (ρ : DirichletCharacter ℂ q) : G ρ.galoisOrbitTraceVector = ρ.galoisOrbitIndex :=
    hfac.extend_apply 0 ρ
  let A : Set (DirichletCharacter ℂ q) := {ρ | ρ.galoisOrbitTraceVector < χ.galoisOrbitTraceVector}
  have hset : {t | t ∈ Set.range (galoisOrbitTraceVector (q := q)) ∧
      t < χ.galoisOrbitTraceVector} = galoisOrbitTraceVector '' A := by
    ext t
    constructor
    · rintro ⟨⟨ρ, rfl⟩, h⟩
      exact ⟨ρ, h, rfl⟩
    · rintro ⟨ρ, h, rfl⟩
      exact ⟨⟨ρ, rfl⟩, h⟩
  have hχ : χ.galoisOrbitIndex ∈ Set.range galoisOrbitIndex := Set.mem_range_self χ
  rw [range_galoisOrbitIndex, Set.mem_Iio] at hχ
  have himage : G '' (galoisOrbitTraceVector '' A) = Set.Iio χ.galoisOrbitIndex := by
    rw [Set.image_image]
    ext m
    refine ⟨?_, fun hm ↦ ?_⟩
    · rintro ⟨ρ, hρ, rfl⟩
      exact (hG ρ).trans_lt <| galoisOrbitIndex_lt_galoisOrbitIndex_iff.mpr
        (galoisOrbitKey_lt_galoisOrbitKey_iff_galoisOrbitTraceVector_lt.mpr hρ)
    · have hm' : m ∈ Set.range (galoisOrbitIndex (N := q)) := by
        rw [range_galoisOrbitIndex]
        exact (Set.mem_Iio.mp hm).trans hχ
      rcases hm' with ⟨ρ, rfl⟩
      exact ⟨ρ, galoisOrbitKey_lt_galoisOrbitKey_iff_galoisOrbitTraceVector_lt.mp
        (galoisOrbitIndex_lt_galoisOrbitIndex_iff.mp hm), hG ρ⟩
  have hinj : Set.InjOn G (galoisOrbitTraceVector '' A) := by
    rintro _ ⟨ρ, -, rfl⟩ _ ⟨ρ', -, rfl⟩ h
    rw [hG, hG] at h
    exact galoisOrbitTraceVector_eq_iff.mpr (galoisOrbitIndex_eq_galoisOrbitIndex_iff.mp h)
  rw [orbitIndex, hset, ← hinj.ncard_image, himage, Set.ncard_Iio_nat]

variable (χ) in
/-- **The label of the Galois orbit of `χ` is written with Tau Ceti's index** (LMFDB
`character.dirichlet.galois_orbit_label`): it is `q.a`, where `a` is the letter code of Tau Ceti's
index of the orbit, counted from `0`. -/
lemma galoisOrbitLabel_eq_letterCode_galoisOrbitIndex :
    χ.galoisOrbitLabel = toString q ++ "." ++ letterCode χ.galoisOrbitIndex := by
  rw [galoisOrbitLabel, orbitIndex_eq_galoisOrbitIndex_add_one, Nat.add_sub_cancel]

end DirichletCharacter
