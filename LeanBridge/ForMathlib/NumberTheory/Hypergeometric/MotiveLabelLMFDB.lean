import LeanBridge.ForMathlib.NumberTheory.Hypergeometric.MotiveLabel
import Mathlib.Data.List.MinMax
import Std.Data.String.ToInt

/-!
# The labels of hypergeometric families and motives, as the LMFDB computes them

The knowl (LMFDB `hgm.field.label`) gives the labels of the hypergeometric families `H(A, B)` and
motives `H(A, B, t)` only through one example, the label `A3.3_B2.2.4_t-1.3` of
`H([3, 3], [2, 2, 4], -1/3)`. The LMFDB's code, `lmfdb/hypergm/main.py`, settles the rule, and its
label of that motive is `A3.3_B4.2.2_t-1.3`.

* `ab_label` writes `A`, the entries of `A` in decimal separated by dots, `_B` and the entries of
  `B`, and `make_abt_label` appends `_t` and `t = n / k` in lowest terms with `k > 0`, written
  `n.k`: `Hypergeometric.abLabel` and `Hypergeometric.abtLabel`. These strings determine what they
  encode: `Hypergeometric.parseFamilyLabel` and `Hypergeometric.parseMotiveLabel` read it back.
* The normalisers `normalize_family` and `normalize_motive` of the site sort the entries of `A`
  and of `B` in decreasing order, keep `(A, B, t)` if `1 ∈ B` or `max A < max B`
  (`Hypergeometric.Parameters.IsNormal`), and replace it by `(B, A, 1 / t)` otherwise:
  `Hypergeometric.Parameters.normalize` and `Hypergeometric.normalizeMotive`.

So the label of a family or a motive is the encoding of the normal form of its parameters, the
entries in decreasing order: `Hypergeometric.Parameters.lmfdbLabel` and
`Hypergeometric.Parameters.lmfdbMotiveLabel`. The parameters `([3, 3], [2, 2, 4], -1/3)` of the
knowl's example are normal, and their labels are `A3.3_B4.2.2_t-1.3` and `A3.3_B4.2.2`, while the
labels `Hypergeometric.Parameters.motiveLabel` and `Hypergeometric.Parameters.label`, which write
the entries in the increasing order of the cusp-indices, give the knowl's `A3.3_B2.2.4_t-1.3` and
`A3.3_B2.2.4`.

The normal form is canonical when `1` is not an entry: `(A, B)` and `(B, A)` then have the same
normal form. Otherwise both may be normal: the parameters `([2, 2], [1, 1])` of the family of the
site's jump example `A2.2_B1.1_t1.2` and their swap `([1, 1], [2, 2])` both are, so the site keeps
the label `A1.1_B2.2`, while the import scripts (`orderAB` of `scripts/hypergm/import_hgm.py` and
`scripts/hypergm/import_hgmfam.py`) put an entry `1` in `B`. The families have positive degree
(LMFDB `hgm.familes`), and the motives `t ≠ 0` (LMFDB `hgm.defining_parameters`): for `t = 0` and
`(A, B)` not normal, `normalize_motive` writes `t1.0` where `Hypergeometric.normalizeMotive` keeps
`t = 0`.

## Main definitions

* `Hypergeometric.abLabel`, `Hypergeometric.abtLabel` (LMFDB `hgm.field.label`): the strings
  `A⟨a⟩_B⟨b⟩` and `A⟨a⟩_B⟨b⟩_t⟨n⟩.⟨k⟩` of `ab_label` and `make_abt_label`.
* `Hypergeometric.parseFamilyLabel`, `Hypergeometric.parseMotiveLabel`: their inverses.
* `Hypergeometric.Parameters.IsNormal`: `1 ∈ B` or `max A < max B`.
* `Hypergeometric.Parameters.normalize`, `Hypergeometric.normalizeMotive`: the normal forms of the
  parameters of a family and of a motive, as `normalize_family` and `normalize_motive` compute them.
* `Hypergeometric.Parameters.lmfdbLabel`, `Hypergeometric.Parameters.lmfdbMotiveLabel` (LMFDB
  `hgm.field.label`): the labels of a family and of a motive.
* `Hypergeometric.exampleParameters`, `Hypergeometric.jumpExampleParameters`: the parameters
  `([3, 3], [2, 2, 4])` of the knowl's example and `([2, 2], [1, 1])` of the site's jump example.

## Main results

* `Hypergeometric.parseFamilyLabel_abLabel`, `Hypergeometric.parseMotiveLabel_abtLabel`: the
  strings determine the lists and the parameter `t` that they encode.
* `Hypergeometric.Parameters.normalize_normalize`, `Hypergeometric.normalizeMotive_normalizeMotive`:
  the normal forms are idempotent.
* `Hypergeometric.Parameters.lmfdbMotiveLabel_eq`: the label of a motive starts with that of its
  family.
* `Hypergeometric.Parameters.lmfdbLabel_eq_lmfdbLabel_iff`,
  `Hypergeometric.Parameters.lmfdbMotiveLabel_eq_lmfdbMotiveLabel_iff`: the labels determine the
  normal forms.
* `Hypergeometric.Parameters.normalize_swap`: the normal form is canonical when `1` is not an
  entry.
* `Hypergeometric.normalizeMotive_exampleParameters`: the knowl's example is in normal form.
* `Hypergeometric.lmfdbMotiveLabel_exampleParameters`,
  `Hypergeometric.lmfdbLabel_exampleParameters`: its labels are `A3.3_B4.2.2_t-1.3` and
  `A3.3_B4.2.2`.
* `Hypergeometric.motiveLabel_exampleParameters`, `Hypergeometric.label_exampleParameters`: the
  increasing order gives the knowl's `A3.3_B2.2.4_t-1.3` and `A3.3_B2.2.4`.
* `Hypergeometric.lmfdbLabel_swap_jumpExampleParameters`: the swap of `([2, 2], [1, 1])` is
  normal, with label `A1.1_B2.2`.

## References

* The LMFDB's code: `normalize_family`, `normalize_motive`, `ab_label` and `make_abt_label` in
  `lmfdb/hypergm/main.py`, and `orderAB` in `scripts/hypergm/import_hgm.py` and
  `scripts/hypergm/import_hgmfam.py`, at commit `f753c9a4` of <https://github.com/LMFDB/lmfdb>.
-/

namespace List

lemma mem_of_mem_intercalate {α : Type*} {c : α} {sep : List α} {ls : List (List α)}
    (h : c ∈ sep.intercalate ls) : c ∈ sep ∨ ∃ l ∈ ls, c ∈ l := by
  induction ls with
  | nil => simp at h
  | cons l ls ih =>
    cases ls with
    | nil => exact .inr ⟨l, by simp, by simpa using h⟩
    | cons l' ls =>
      rw [intercalate_cons_cons] at h
      simp only [mem_append] at h
      rcases h with (h | h) | h
      · exact .inr ⟨l, by simp, h⟩
      · exact .inl h
      · rcases ih h with h | ⟨l'', hl'', h⟩
        · exact .inl h
        · exact .inr ⟨l'', mem_cons_of_mem _ hl'', h⟩

end List

variable {c : Char}

lemma Nat.isDigit_of_mem_toList_toString {n : ℕ} (h : c ∈ (toString n).toList) : c.isDigit := by
  rw [toString_eq_repr, toList_repr] at h
  exact isDigit_of_mem_toDigits (by decide) (by decide) h

lemma Int.eq_or_isDigit_of_mem_toList_toString {m : ℤ} (h : c ∈ (toString m).toList) :
    c = '-' ∨ c.isDigit := by
  rw [Int.toString_eq_repr] at h
  cases m with
  | ofNat n =>
    simp only [Int.repr, Nat.toList_repr] at h
    exact .inr <| Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  | negSucc n =>
    simp only [Int.repr, String.toList_append, List.mem_append, Nat.toList_repr] at h
    rcases h with h | h
    · exact .inl (by simpa using h)
    · exact .inr <| Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

namespace Hypergeometric

variable {d : ℕ} (a b l : List ℕ) (P Q : Parameters d) (t t' : ℚ) (x : Parameters d × ℚ)

/-- The entries of a list of natural numbers in decimal, separated by dots, as in `ab_label` of the
LMFDB's `lmfdb/hypergm/main.py`. -/
def entriesLabel : String :=
  ".".intercalate (l.map toString)

/-- The string `A⟨a⟩_B⟨b⟩` (LMFDB `hgm.field.label`) of two lists `a` and `b` of natural numbers,
as `ab_label` of the LMFDB's `lmfdb/hypergm/main.py` writes it: `A` followed by the entries of `a`
in decimal, separated by dots, then `_B` followed by the entries of `b`. -/
def abLabel : String :=
  "A" ++ entriesLabel a ++ "_B" ++ entriesLabel b

/-- The string `A⟨a⟩_B⟨b⟩_t⟨n⟩.⟨k⟩` (LMFDB `hgm.field.label`) of two lists `a` and `b` of natural
numbers and a rational number `t`, as `make_abt_label` of the LMFDB's `lmfdb/hypergm/main.py`
writes it: `abLabel a b`, then `_t` followed by `t = n / k` in lowest terms with `k > 0`, written
`n.k` in decimal. -/
def abtLabel : String :=
  abLabel a b ++ "_t" ++ toString t.num ++ "." ++ toString t.den

/-- The list of natural numbers written in decimal and separated by dots in a list of characters,
if it is one, and the empty list for the empty list: it reads back `entriesLabel`. -/
def parseEntries (s : List Char) : Option (List ℕ) :=
  if s = [] then some [] else ((s.splitOn '.').map String.ofList).mapM String.toNat?

/-- The lists `a` and `b` of a string `A⟨a⟩_B⟨b⟩`, if it is one: it reads back `abLabel`. -/
def parseFamilyLabel (s : String) : Option (List ℕ × List ℕ) :=
  match s.toList.splitOn '_' with
  | ['A' :: u, 'B' :: v] => (parseEntries u).bind fun A ↦ (parseEntries v).map (A, ·)
  | _ => none

/-- The lists `a` and `b` and the number `n / k` of a string `A⟨a⟩_B⟨b⟩_t⟨n⟩.⟨k⟩`, if it is one:
it reads back `abtLabel`. -/
def parseMotiveLabel (s : String) : Option (List ℕ × List ℕ × ℚ) :=
  match s.toList.splitOn '_' with
  | ['A' :: u, 'B' :: v, 't' :: w] =>
    match w.splitOn '.' with
    | [n, k] => (parseEntries u).bind fun A ↦ (parseEntries v).bind fun B ↦
        (String.ofList n).toInt?.bind fun z ↦ (String.ofList k).toNat?.map fun m : ℕ ↦ (A, B, z / m)
    | _ => none
  | _ => none

lemma toList_entriesLabel :
    (entriesLabel l).toList = ['.'].intercalate (l.map fun n ↦ (toString n).toList) := by
  rw [entriesLabel, String.toList_intercalate, List.map_map]
  rfl

variable {l} in
lemma toList_entriesLabel_ne_nil (hl : l ≠ []) : (entriesLabel l).toList ≠ [] := by
  rcases l with _ | ⟨n, l⟩
  · exact absurd rfl hl
  · rcases List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil : Nat.toDigits 10 n ≠ []) with ⟨_, _, h⟩
    rw [toList_entriesLabel, List.map_cons, Nat.toString_eq_repr, Nat.toList_repr, h,
      List.intercalate_cons_cons_left]
    exact List.cons_ne_nil _ _

lemma parseEntries_entriesLabel : parseEntries (entriesLabel l).toList = some l := by
  rcases eq_or_ne l [] with rfl | hl
  · rfl
  · rw [parseEntries, ite_eq_right (toList_entriesLabel_ne_nil hl), toList_entriesLabel,
      List.splitOn_intercalate]
    · simp only [List.mapM_map, Function.comp_def, String.ofList_toList]
      clear hl
      induction l <;> simp_all
    · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun n _ h ↦ by simpa using Nat.isDigit_of_mem_toList_toString h
    · simpa using hl

lemma underscore_notMem_toList_entriesLabel : '_' ∉ (entriesLabel l).toList := fun h ↦ by
  rw [toList_entriesLabel] at h
  rcases List.mem_of_mem_intercalate h with h | ⟨_, hw, h⟩
  · simp at h
  · rcases List.mem_map.mp hw with ⟨n, -, rfl⟩
    simpa using Nat.isDigit_of_mem_toList_toString h

lemma toList_abLabel : (abLabel a b).toList = 'A' :: (entriesLabel a).toList ++
    '_' :: 'B' :: (entriesLabel b).toList := by
  simp [abLabel]

lemma splitOn_toList_abLabel : (abLabel a b).toList.splitOn '_' = ['A' :: (entriesLabel a).toList,
    'B' :: (entriesLabel b).toList] := by
  rw [toList_abLabel, List.splitOn_append_cons_self_of_not_mem, List.splitOn_eq_singleton]
  all_goals simpa using underscore_notMem_toList_entriesLabel _

/-- **The string `A⟨a⟩_B⟨b⟩` determines the lists `a` and `b`**: `parseFamilyLabel` reads them
back. -/
lemma parseFamilyLabel_abLabel : parseFamilyLabel (abLabel a b) = some (a, b) := by
  rw [parseFamilyLabel, splitOn_toList_abLabel]
  simp [parseEntries_entriesLabel]

lemma toList_abtLabel : (abtLabel a b t).toList = 'A' :: (entriesLabel a).toList ++ '_' ::
    ('B' :: (entriesLabel b).toList ++ '_' :: 't' :: ((toString t.num).toList ++ '.' ::
      (toString t.den).toList)) := by
  simp [abtLabel, abLabel]

lemma splitOn_toList_abtLabel : (abtLabel a b t).toList.splitOn '_' =
    ['A' :: (entriesLabel a).toList, 'B' :: (entriesLabel b).toList,
      't' :: ((toString t.num).toList ++ '.' :: (toString t.den).toList)] := by
  rw [toList_abtLabel, List.splitOn_append_cons_self_of_not_mem,
    List.splitOn_append_cons_self_of_not_mem, List.splitOn_eq_singleton]
  · simp only [List.mem_cons, List.mem_append, not_or]
    exact ⟨by decide, fun h ↦ by simpa using Int.eq_or_isDigit_of_mem_toList_toString h, by decide,
      fun h ↦ by simpa using Nat.isDigit_of_mem_toList_toString h⟩
  all_goals simpa using underscore_notMem_toList_entriesLabel _

/-- **The string `A⟨a⟩_B⟨b⟩_t⟨n⟩.⟨k⟩` determines the lists `a` and `b` and the number `t`**:
`parseMotiveLabel` reads them back. -/
lemma parseMotiveLabel_abtLabel : parseMotiveLabel (abtLabel a b t) = some (a, b, t) := by
  rw [parseMotiveLabel, splitOn_toList_abtLabel]
  simp only
  rw [List.splitOn_append_cons_self_of_not_mem, List.splitOn_eq_singleton]
  · simp only [parseEntries_entriesLabel, Option.bind_some, String.ofList_toList,
      Int.toString_eq_repr, Int.toInt?_repr, Nat.toString_eq_repr, Nat.toNat?_repr, Option.map_some,
      Rat.num_div_den]
  · exact fun h ↦ by simpa using Nat.isDigit_of_mem_toList_toString h
  · exact fun h ↦ by simpa using Int.eq_or_isDigit_of_mem_toList_toString h

lemma CuspIndex.toList_ne_nil (A : CuspIndex d) (hd : d ≠ 0) : A.toList ≠ [] :=
  fun h ↦ hd <| A.sum_totient ▸ by simp [h]

/-- The swap `(B, A)` of the defining parameters `(A, B)` of a hypergeometric family. -/
def Parameters.swap : Parameters d :=
  ⟨P.B, P.A, P.disjoint.symm⟩

lemma Parameters.swap_swap : P.swap.swap = P :=
  rfl

/-- The defining parameters `(A, B)` of a hypergeometric family are **normal** if `1 ∈ B` or
`max A < max B`: the test `1 in b or b[0] > a[0]` of `normalize_family` and `normalize_motive` of
the LMFDB's `lmfdb/hypergm/main.py`, whose lists `a` and `b` are sorted in decreasing order. -/
def Parameters.IsNormal : Prop :=
  1 ∈ P.B.toList ∨ P.A.toList.maximum < P.B.toList.maximum

instance : Decidable P.IsNormal :=
  inferInstanceAs <| Decidable (_ ∨ _)

/-- The **normal form** of the defining parameters `(A, B)` of a hypergeometric family, as
`normalize_family` of the LMFDB's `lmfdb/hypergm/main.py` computes it: `(A, B)` if it is normal,
and `(B, A)` otherwise. -/
def Parameters.normalize : Parameters d :=
  if P.IsNormal then P else P.swap

lemma Parameters.maximum_ne (hd : d ≠ 0) : P.A.toList.maximum ≠ P.B.toList.maximum := fun h ↦ by
  rcases WithBot.ne_bot_iff_exists.mp <| List.maximum_ne_bot_of_ne_nil <| P.A.toList_ne_nil hd
    with ⟨m, hm⟩
  exact P.disjoint (List.maximum_eq_coe_iff.mp hm.symm).1
    (List.maximum_eq_coe_iff.mp (hm.trans h).symm).1

lemma Parameters.isNormal_swap_of_not_isNormal (hd : d ≠ 0) (h : ¬P.IsNormal) : P.swap.IsNormal :=
  .inr <| (not_lt.mp (not_or.mp h).2).lt_of_ne (P.maximum_ne hd).symm

lemma Parameters.isNormal_normalize (hd : d ≠ 0) : P.normalize.IsNormal := by
  rw [normalize]
  split_ifs with h
  · exact h
  · exact P.isNormal_swap_of_not_isNormal hd h

lemma Parameters.normalize_of_isNormal (h : P.IsNormal) : P.normalize = P :=
  ite_eq_left h

/-- **The normal form of the parameters of a family is idempotent**, in positive degree. -/
lemma Parameters.normalize_normalize (hd : d ≠ 0) : P.normalize.normalize = P.normalize :=
  P.normalize.normalize_of_isNormal <| P.isNormal_normalize hd

/-- **The normal form is canonical when `1` is not an entry**: `(A, B)` and `(B, A)` then have the
same normal form, in positive degree. -/
lemma Parameters.normalize_swap (hd : d ≠ 0) (hA : 1 ∉ P.A.toList) (hB : 1 ∉ P.B.toList) :
    P.swap.normalize = P.normalize := by
  by_cases h : P.IsNormal
  · have h' : ¬P.swap.IsNormal := fun h' ↦ h'.elim hA (h.resolve_left hB).asymm
    rw [normalize, ite_eq_right h', swap_swap, normalize, ite_eq_left h]
  · rw [normalize, ite_eq_left (P.isNormal_swap_of_not_isNormal hd h), normalize, ite_eq_right h]

/-- The **normal form** of the defining parameters `(A, B, t)` of a hypergeometric motive, as
`normalize_motive` of the LMFDB's `lmfdb/hypergm/main.py` computes it for `t ≠ 0`: `(A, B, t)` if
`(A, B)` is normal, and `(B, A, 1 / t)` otherwise. -/
def normalizeMotive : Parameters d × ℚ :=
  if x.1.IsNormal then x else (x.1.swap, x.2⁻¹)

lemma fst_normalizeMotive : (normalizeMotive x).1 = x.1.normalize := by
  rw [normalizeMotive, Parameters.normalize]
  split_ifs <;> rfl

/-- **The normal form of the parameters of a motive is idempotent**, in positive degree. -/
lemma normalizeMotive_normalizeMotive (hd : d ≠ 0) :
    normalizeMotive (normalizeMotive x) = normalizeMotive x := by
  by_cases h : x.1.IsNormal
  · simp [normalizeMotive, h]
  · simp [normalizeMotive, h, x.1.isNormal_swap_of_not_isNormal hd h]

/-- The **label** (LMFDB `hgm.field.label`) of the hypergeometric family `H(A, B)`, as the LMFDB
computes it: `abLabel` of the normal form of `(A, B)`, the entries in decreasing order, as in
`A3.3_B4.2.2` for `H([3, 3], [2, 2, 4])`. -/
def Parameters.lmfdbLabel : String :=
  abLabel P.normalize.A.toList.reverse P.normalize.B.toList.reverse

/-- The **label** (LMFDB `hgm.field.label`) of the hypergeometric motive `H(A, B, t)`, as the LMFDB
computes it: `abtLabel` of the normal form of `(A, B, t)`, the entries in decreasing order, as in
`A3.3_B4.2.2_t-1.3` for `H([3, 3], [2, 2, 4], -1/3)`. -/
def Parameters.lmfdbMotiveLabel : String :=
  abtLabel (normalizeMotive (P, t)).1.A.toList.reverse (normalizeMotive (P, t)).1.B.toList.reverse
    (normalizeMotive (P, t)).2

lemma Parameters.lmfdbLabel_of_isNormal (h : P.IsNormal) :
    P.lmfdbLabel = abLabel P.A.toList.reverse P.B.toList.reverse := by
  rw [lmfdbLabel, P.normalize_of_isNormal h]

lemma Parameters.lmfdbMotiveLabel_of_isNormal (h : P.IsNormal) :
    P.lmfdbMotiveLabel t = abtLabel P.A.toList.reverse P.B.toList.reverse t := by
  rw [lmfdbMotiveLabel, normalizeMotive, ite_eq_left h]

/-- **The label of a motive starts with the label of its family**, which `_t` and the parameter `t`
of the normal form of `(A, B, t)` follow. -/
lemma Parameters.lmfdbMotiveLabel_eq : P.lmfdbMotiveLabel t = P.lmfdbLabel ++ "_t" ++
    toString (normalizeMotive (P, t)).2.num ++ "." ++ toString (normalizeMotive (P, t)).2.den := by
  rw [lmfdbMotiveLabel, fst_normalizeMotive]
  rfl

variable {P Q} in
/-- **The label of a family determines the normal form of its parameters.** -/
lemma Parameters.lmfdbLabel_eq_lmfdbLabel_iff :
    P.lmfdbLabel = Q.lmfdbLabel ↔ P.normalize = Q.normalize := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [lmfdbLabel, lmfdbLabel, h]⟩
  simpa [lmfdbLabel, parseFamilyLabel_abLabel, Parameters.ext_iff, CuspIndex.ext_iff] using
    congrArg parseFamilyLabel h

variable {P Q t t'} in
/-- **The label of a motive determines the normal form of its parameters.** -/
lemma Parameters.lmfdbMotiveLabel_eq_lmfdbMotiveLabel_iff : P.lmfdbMotiveLabel t =
    Q.lmfdbMotiveLabel t' ↔ normalizeMotive (P, t) = normalizeMotive (Q, t') := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [lmfdbMotiveLabel, lmfdbMotiveLabel, h]⟩
  simpa [lmfdbMotiveLabel, parseMotiveLabel_abtLabel, Prod.ext_iff, Parameters.ext_iff,
    CuspIndex.ext_iff, and_assoc] using congrArg parseMotiveLabel h

lemma Parameters.label_eq_abLabel : P.label = abLabel P.A.toList P.B.toList :=
  rfl

lemma Parameters.motiveLabel_eq_abtLabel : P.motiveLabel t = abtLabel P.A.toList P.B.toList t :=
  rfl

/-! ### Examples -/

/-- The defining parameters `([3, 3], [2, 2, 4])` of the family of the knowl's example
`H([3, 3], [2, 2, 4], -1/3)` (LMFDB `hgm.field.label`). -/
def exampleParameters : Parameters 4 :=
  ⟨⟨[3, 3], by decide, by decide, by decide⟩, ⟨[2, 2, 4], by decide, by decide, by decide⟩, by simp⟩

/-- **The parameters of the knowl's example are in normal form.** -/
lemma normalizeMotive_exampleParameters :
    normalizeMotive (exampleParameters, -1 / 3) = (exampleParameters, -1 / 3) :=
  ite_eq_left <| by decide

/-- **The label of the knowl's example is `A3.3_B4.2.2_t-1.3`**, not `A3.3_B2.2.4_t-1.3`. -/
lemma lmfdbMotiveLabel_exampleParameters :
    exampleParameters.lmfdbMotiveLabel (-1 / 3) = "A3.3_B4.2.2_t-1.3" := by
  rw [exampleParameters.lmfdbMotiveLabel_of_isNormal _ (by decide), abtLabel]
  simp only [neg_div, Rat.neg_num, Rat.neg_den, one_div, Rat.inv_ofNat_num, Rat.inv_ofNat_den]
  decide

/-- **The label of the family of the knowl's example is `A3.3_B4.2.2`**, not `A3.3_B2.2.4`. -/
lemma lmfdbLabel_exampleParameters : exampleParameters.lmfdbLabel = "A3.3_B4.2.2" := by
  decide

/-- **The labels in increasing order give the knowl's `A3.3_B2.2.4_t-1.3`.** -/
lemma motiveLabel_exampleParameters :
    exampleParameters.motiveLabel (-1 / 3) = "A3.3_B2.2.4_t-1.3" := by
  rw [Parameters.motiveLabel]
  simp only [neg_div, Rat.neg_num, Rat.neg_den, one_div, Rat.inv_ofNat_num, Rat.inv_ofNat_den]
  decide

/-- **The labels in increasing order give the knowl's `A3.3_B2.2.4`.** -/
lemma label_exampleParameters : exampleParameters.label = "A3.3_B2.2.4" := by
  decide

/-- The defining parameters `([2, 2], [1, 1])` of the family of the jump example `A2.2_B1.1_t1.2`
of the LMFDB's pages of hypergeometric motives. -/
def jumpExampleParameters : Parameters 2 :=
  ⟨⟨[2, 2], by decide, by decide, by decide⟩, ⟨[1, 1], by decide, by decide, by decide⟩, by simp⟩

lemma lmfdbLabel_jumpExampleParameters : jumpExampleParameters.lmfdbLabel = "A2.2_B1.1" := by
  decide

/-- **The normal form is not canonical when `1` is an entry**: the parameters `([2, 2], [1, 1])` of
the family `A2.2_B1.1` are normal, as `1 ∈ B`, and so is their swap `([1, 1], [2, 2])`, as
`max A = 1 < 2 = max B`, so that its label is `A1.1_B2.2`, not `A2.2_B1.1`. -/
lemma lmfdbLabel_swap_jumpExampleParameters :
    jumpExampleParameters.swap.lmfdbLabel = "A1.1_B2.2" := by
  decide

end Hypergeometric
