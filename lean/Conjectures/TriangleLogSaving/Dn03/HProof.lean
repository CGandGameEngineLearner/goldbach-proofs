import Conjectures.TriangleLogSaving.Dn03.HCore
import Conjectures.TriangleLogSaving.Dn03.HData
import Conjectures.TriangleLogSaving.Dn03.Rows
import Conjectures.TriangleLogSaving.Dn03.Tables
import Conjectures.TriangleLogSaving.Dn03.Triples

namespace DN03

def readCols (f : Rows) (neg : Bool) (i : ℕ) : ℕ :=
  if (word neg).testBit i then
    if neg then (f (15014-i)).back else (f i).front
  else 0

lemma read_enabled (f : Rows) : Enabled (readCols f) := by
  intro b r _ hr
  by_contra hn
  exact hr (by simp [readCols,hn])

lemma read_apt {L : ℕ → List ℕ → Bool} {f : Rows} (hf : GoodBlock L 0 15015 f) :
    Apt (readCols f) := by
  intro j hj
  obtain ⟨a,b,_⟩ := readBits hf hj
  have hr : j % 15015 < 15015 := Nat.mod_lt _ (by decide)
  obtain ⟨wf,wb⟩ := onWord hr (wheelA hj)
  constructor
  · simpa only [readCols,wf,↓reduceIte,Bool.false_eq_true] using a
  · simpa only [readCols,wb,↓reduceIte,show 15014-(15014-j % 15015) = j % 15015 from by omega] using b

def tripleTest (z : ℕ) : Bool :=
  testThree (readCols allRows) choices (z / 18446744073709551616)
    ((z / 4294967296) % 4294967296) (z % 4294967296)

def labelsOK (a : ℕ) : Bool :=
  [false,true].all fun rev =>
    (choices rev a).all fun x => beneficiary rev (hxCode rev a x) == a

lemma label_matches {a x : ℕ} {rev : Bool} (h : labelsOK a = true)
    (hx : x ∈ choices rev a) : beneficiary rev (hxCode rev a x) = a := by
  exact eq_of_beq (List.all_eq_true.mp
    (List.all_eq_true.mp h rev (by cases rev <;> simp)) x hx)

lemma unpack {a r l : ℕ} (hr : r < k) (hl : l < k) :
    tripleTest (tripleKey a r l) = testThree (readCols allRows) choices a r l := by
  change r < 3486784401 at hr
  change l < 3486784401 at hl
  unfold tripleTest tripleKey
  congr 1 <;> omega

end DN03

namespace DN03
def targets : List ℕ := endList.map fun z => z % 4294967296

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 32000 in
lemma all_labels : targets.all labelsOK = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 32000 in
lemma label_keys :
    (triples.all fun z => targets.contains (z / 18446744073709551616)) = true := by
  decide +kernel

lemma owner_ok {L : ℕ → List ℕ → Bool} (hf : GoodBlock L 0 15015 allRows)
    (hall : triples.all tripleTest = true)
    (a r l : ℕ) (_ : a < k) (hr : r < k) (hl : l < k)
    (hm : tripleKey a r l ∈ triples) (rev : Bool) (h : ℕ) (hh : h < k)
    (ma : Live rev h a) (mr : Live rev h r) (ml : Live rev h l) :
    beneficiary rev (normH rev h) = a := by
  have htest := List.all_eq_true.mp hall _ hm
  rw [unpack hr hl] at htest
  obtain ⟨x,hx,eq⟩ := testThree_sound (read_apt hf) (read_enabled _) a r l htest
    rev h hh ma mr ml
  have hlabel : labelsOK (tripleKey a r l / 18446744073709551616) = true :=
    List.all_eq_true.mp all_labels _ (List.contains_iff_mem.mp (List.all_eq_true.mp label_keys _ hm))
  have eq' : tripleKey a r l / 18446744073709551616 = a := by
    unfold tripleKey
    change r < 3486784401 at hr
    change l < 3486784401 at hl
    omega
  rw [eq'] at hlabel
  rw [eq]
  exact label_matches hlabel hx

end DN03
