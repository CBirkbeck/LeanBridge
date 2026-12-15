import LeanBridge.ForMathlib.Data.List.OfFn
import LeanBridge.ForMathlib.NumberTheory.DirichletCharacter.GaloisOrbitLabel
import TauCeti.NumberTheory.DirichletCharacter.Galois.OrbitLabel

/-!
# The orbit index of a Dirichlet character and Tau Ceti's index of its Galois orbit

The LMFDB numbers the Galois orbits of the Dirichlet characters of modulus `q` from `1`, in the
lexicographic order of the trace vectors `(ord χ, tr χ(1), …, tr χ(q - 1))` (LMFDB
`character.dirichlet.galois_orbit_index`): this is LeanBridge's `DirichletCharacter.orbitIndex`.
Tau Ceti numbers the same orbits from `0` (`DirichletCharacter.galoisOrbitIndex`), in the order of
the keys `DirichletCharacter.galoisOrbitKey`: the trivial character first, then the others in the
lexicographic order of the vectors `(tr χ(1), …, tr χ(q))`, without `ord χ`. The traces are the same
numbers (`DirichletCharacter.valueTrace_eq_sum_galoisOrbit`), Tau Ceti's being the sums
`MulChar.galoisTrace` over the orbit, read as real numbers, and the extra entry
`tr χ(q) = tr χ(0)` vanishes for `q ≥ 2`, as `0` is not a unit. So the two numberings list the
orbits with the same value of `ord χ` in the same order.

They differ in general. Modulo `31` there is one Galois orbit for each divisor `d` of `30`, that of
the characters with `ord χ = d`, and `tr χ(1) = φ(d)` is `4` for `d = 5` and `2` for `d = 6`: the
orbit for `d = 5` comes before the orbit for `d = 6` in the LMFDB and after it in Tau Ceti. The
labels in LeanBridge are written with `DirichletCharacter.orbitIndex`, as in the LMFDB.

## Main results

* `DirichletCharacter.galoisOrbitKey_lt_galoisOrbitKey_iff_galoisOrbitTraceVector_lt`: Tau Ceti's
  sort key and the trace vector compare two characters `χ` and `ψ` of modulus `q` with
  `ord χ = ord ψ` in the same way.
-/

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

/-- **Tau Ceti's sort key and the trace vector compare two characters `χ` and `ψ` with
`ord χ = ord ψ` in the same way.** Without this assumption they need not, for example modulo `31`
with `ord χ = 5` and `ord ψ = 6`. -/
lemma galoisOrbitKey_lt_galoisOrbitKey_iff_galoisOrbitTraceVector_lt [NeZero q]
    (h : orderOf ψ = orderOf χ) :
    ψ.galoisOrbitKey < χ.galoisOrbitKey ↔ ψ.galoisOrbitTraceVector < χ.galoisOrbitTraceVector := by
  rcases eq_or_ne χ 1 with rfl | hχ
  · rw [orderOf_eq_one_iff.mp <| h.trans orderOf_one]
    exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  rcases lt_or_ge q 2 with hq | hq
  · rcases (Nat.lt_succ_iff.mp hq).antisymm NeZero.one_le with rfl
    exact absurd (level_one χ) hχ
  have hψ : ψ ≠ 1 := mt (fun hψ ↦ by rwa [hψ, orderOf_one, eq_comm, orderOf_eq_one_iff] at h) hχ
  rw [galoisOrbitKey_lt_galoisOrbitKey_iff_of_ne_one hψ hχ, galoisOrbitTraceVector,
    galoisOrbitTraceVector, h, List.cons_lt_cons_iff, ← List.ofFn_lt_ofFn_iff,
    ofFn_re_galoisTrace ψ hq, ofFn_re_galoisTrace χ hq,
    List.append_lt_append_iff_lt_of_prefix (fun h ↦ h.eq_of_length (by simp))
      (fun h ↦ h.eq_of_length (by simp)),
    List.map_lt_map_iff _ fun _ _ h ↦ Rat.cast_lt.mpr h]
  simp

end DirichletCharacter
