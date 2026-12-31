import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSix.Engine

/-! Comparing two ways of labelling two alternating octagons. -/

namespace Sts19Six

def tone (x y d : Nat) : Nat := if d % 2 = 0 then x else y

/-- Label after the edge out of i+1 on an eight-cycle. -/
def around (i : Nat) : Nat := 8 * (i / 8) + (i+1) % 8 + 1

/-- A code in [0,256) selects a first vertex, a vertex on the opposite
cycle, and whether the two link colours are exchanged. -/
def origin (u i : Nat) : Nat :=
  let r := (u / 8) % 16
  if i < 8 then r else (if r < 8 then 8 else 0) + u % 8

def slot (u i : Nat) : Nat :=
  let v := origin u i
  8 * (v / 8) + (v + (if v % 2 = u / 128 then i % 8 else 8 - i % 8)) % 8 + 1

def Minimum (G : Table) : Prop :=
  ∀ {u n w}, u < 256 → n < 16 → Out w →
    w < G.f 19 (n+1) →
    (∀ j < n, G.f 19 (slot u j) = slot u (G.f 19 (j+1) - 1)) →
    G.f 19 (slot u n) ≠ slot u (w - 1)

variable {F : Table} {t m x y u j n w : Nat}

theorem slot_out (u i : Nat) : Out (slot u i) := by
  have hv : origin u i < 16 := by
    unfold origin
    dsimp only
    split
    · omega
    · split <;> omega
  unfold Out slot
  dsimp only
  omega

def agree (t u i k : Nat) : Bool :=
  read t 19 (slot u i) == slot u (k-1)

def tie (t u n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i acc =>
    let k := read t 19 (i+1)
    acc && k != 0 && agree t u i k) n

def first (t u n w : Nat) : Bool :=
  decide (w < read t 19 (n+1)) && agree t u n w && tie t u n

theorem agree_ok (ht : Fits F t) (ha : agree t u j w = true) :
    F.f 19 (slot u j) = slot u (w-1) := by
  have h := ht 19 (slot u j) (by decide) (slot_out u j).pt.2
  have hh : read t 19 (slot u j) = slot u (w-1) := beq_iff_eq.mp ha
  exact (h.resolve_left (by rw [hh]; exact Nat.ne_of_gt (slot_out _ _).1)).symm.trans hh

theorem tie_ok (ht : Fits F t) (hn : n < 16) (ha : tie t u n = true) :
    ∀ i < n, F.f 19 (slot u i) = slot u (F.f 19 (i+1) - 1) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    change (tie t u n && read t 19 (n+1) != 0 && agree t u n (read t 19 (n+1))) = true at ha
    simp only [Bool.and_eq_true, bne_iff_ne] at ha
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl | rfl
    · exact ih (by omega) ha.1.1 i hl
    · have he := (ht 19 (i+1) (by decide) (by omega)).resolve_left ha.1.2
      rw [← he]
      exact agree_ok ht ha.2

theorem first_no (hmin : Minimum F) (ht : Fits F t) (hu : u < 256)
    (hn : n < 16) (hw : Out w) : first t u n w = false := by
  by_contra he0
  have he : first t u n w = true := by simpa using he0
  simp only [first, Bool.and_eq_true, decide_eq_true_eq] at he
  have hc := (ht 19 (n+1) (by decide) (by omega)).resolve_left
    (Nat.ne_of_gt (Nat.zero_lt_of_lt he.1.1))
  exact hmin hu hn hw (hc ▸ he.1.1) (tie_ok ht hn he.2) (agree_ok ht he.1.2)

def earlier (t z : Nat) : Bool :=
  first t (z &&& 255) ((z >>> 8) &&& 15) (((z >>> 12) &&& 15) + 1)

theorem earlier_no (hmin : Minimum F) (ht : Fits F t) (z : Nat) :
    earlier t z = false :=
  first_no hmin ht (Nat.lt_succ_of_le Nat.and_le_right)
    (Nat.lt_succ_of_le Nat.and_le_right) (nibble _)

def BoundC (M : Nat) : Prop := ∀ {i}, Pt i → Clear M 19 i → Out i

def PartialDead (s : Nat × Nat) : Prop :=
  ∀ G : Table, Minimum G → Fits G s.1 → Closed G s.2 → BoundC s.2 → False

def Reduced (l : List (Nat × Nat)) : Prop := ∀ s ∈ l, PartialDead s

theorem Dead.weaken {s : Nat × Nat} (h : Dead s) : PartialDead s :=
  fun G _ ht hm _ => h G ht hm

theorem reduced_nil : Reduced [] := by simp [Reduced]

theorem reduced_cons {s : Nat × Nat} {l : List (Nat × Nat)} (h : PartialDead s)
    (hs : Reduced l) : Reduced (s :: l) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | h'
  · exact h
  · exact hs _ h'

def leaf (l : List (Nat × Nat)) (t m data : Nat) : Nat :=
  match l[data &&& 1023]? with
  | none => 0
  | some q => if q.1 == t && q.2 == m then data >>> 10 else 0

def prune (l : List (Nat × Nat)) (fuel : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0)
    (fun _ child t m c =>
      let d := c >>> 2
      if c &&& 3 == 0 then (if earlier t d then d >>> 16 else 0)
      else if c &&& 3 == 1 then leaf l t m d else
      let i := (d &&& 15) + 1
      if m.testBit (pos 19 i) then 0 else
      sweep child t m 19 i 16 (cand m 19 i) (d >>> 4)) fuel


variable {l : List (Nat × Nat)}

theorem BoundC.add (hm : BoundC m) (u : Nat) : BoundC (m ||| u) :=
  fun hp hc => hm hp (clear_union.mp hc).1

def LocalSound (G : Table) (run : Nat → Nat → Nat → Nat) : Prop :=
  ∀ {u v}, Fits G u → Closed G v → BoundC v → ∀ data, run u v data = 0

theorem reject_list (hl : Reduced l) (hmin : Minimum F) (ht : Fits F t)
    (hm : Closed F m) (hf : BoundC m) (data : Nat) : leaf l t m data = 0 := by
  unfold leaf
  split
  · rfl
  next q hq =>
    split
    next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact (hl q (List.mem_of_getElem? hq) F hmin (h.1.symm ▸ ht)
        (h.2.symm ▸ hm) (h.2.symm ▸ hf)).elim
    · rfl

theorem local_sweep {run : Nat → Nat → Nat → Nat} (hv : LocalSound F run)
    (ht : Fits F t) (hm : Closed F m) (hf : BoundC m) (h : Tri F 19 x y)
    (n s data : Nat) (hs : s.testBit y = true) : sweep run t m 19 x n s data = 0 := by
  induction n generalizing s data with
  | zero => rfl
  | succ n ih =>
    have hn : s ≠ 0 := by rintro rfl; simp at hs
    simp only [sweep_succ, cond_eq_ite, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true,
      ↓reduceIte]
    by_cases hk : top s = y
    · rw [hk]
      simp only [h.no_block ht, Bool.false_eq_true, ↓reduceIte,
        hv (ht.add h.fits) (hm.add h) (hf.add _), ite_self, beq_self_eq_true]
    · exact ite_eq_left_iff.mpr (fun _ => ih _ _ (keep_bit hs hk))

theorem prune_zero (hl : Reduced l) (hmin : Minimum F) (fuel : Nat) :
    LocalSound F (prune l fuel) := by
  induction fuel with
  | zero => intro t m _ _ _ data; rfl
  | succ n ih =>
    intro t m ht hm hf data
    let x := ((data >>> 2) &&& 15) + 1
    have hx : Out x := nibble _
    have hz : Pt 19 := ⟨by decide, by decide⟩
    simp only [prune]
    split
    · simp [earlier_no hmin ht]
    split
    · exact reject_list hl hmin ht hm hf _
    split
    · rfl
    next hn =>
      have he : Clear m 19 x := Bool.eq_false_iff.mpr hn
      obtain ⟨hne,hxk,hyk⟩ := hm hz hx.pt he
      have hp := (F.pair hz hx.pt hne).1
      exact local_sweep ih ht hm hf ⟨hz, hx.pt, hp, hne, rfl⟩ _ _ _
        (cand_ok hxk hyk (hf hp hxk))

theorem reduced_check {s : Nat × Nat} (l : List (Nat × Nat)) (hl : Reduced l)
    (data : Nat) (hh : prune l 10 s.1 s.2 data = 1) : PartialDead s := by
  intro G hmin ht hm hf
  have hn := prune_zero hl hmin 10 ht hm hf data
  exact Nat.zero_ne_one (hn.symm.trans hh)


structure Canon (G : Table) : Prop where
  min : Minimum G
  abc : Tri G 17 18 19
  edge : ∀ i, i < 16 → Tri G (tone 17 18 i) (i+1) (around i)

def diag : Nat :=
  0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000

theorem diag_clear {i k : Nat} (hi : Pt i) (hk : Pt k) : Clear diag i k ↔ i ≠ k := by
  have calcDiag : ∀ a b : Fin 20,
      diag.testBit (pos a.val b.val) = decide (a.val = b.val ∧ a.val ≠ 0) := by decide +kernel
  have h := calcDiag ⟨i, Nat.lt_succ_of_le hi.2⟩ ⟨k, Nat.lt_succ_of_le hk.2⟩
  change diag.testBit (pos i k) = decide (i = k ∧ i ≠ 0) at h
  simp [Clear, h, Nat.ne_of_gt hi.1]

theorem diag_closed (G : Table) : Closed G diag := by
  intro i k hi hk hc
  have hn := (diag_clear hi hk).mp hc
  have h := G.pair hi hk hn
  exact ⟨hn, (diag_clear hi h.1).mpr h.2.1.symm, (diag_clear hk h.1).mpr h.2.2.1.symm⟩

def insertRow (s : Nat × Nat) (a b c : Nat) : Nat × Nat :=
  (s.1 ||| link a b c, s.2 ||| mark a b c)

def initRows (n : Nat) : Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat)
    (insertRow (0, diag) 17 18 19)
    (fun i s => insertRow s (tone 17 18 i) (i+1) (around i)) n

theorem initial_ok (hc : Canon F) {n : Nat} (hn : n ≤ 16) :
    Fits F (initRows n).1 ∧ Closed F (initRows n).2 := by
  induction n with
  | zero =>
    have ht : Fits F 0 := by
      intro i j _ _
      left
      simp [read_eq]
    exact ⟨ht.add hc.abc.fits, Closed.add (diag_closed F) hc.abc⟩
  | succ i ih =>
    obtain ⟨ht,hm⟩ := ih (by omega)
    exact ⟨ht.add (hc.edge i hn).fits, hm.add (hc.edge i hn)⟩

theorem initial_bound : BoundC (initRows 16).2 := by
  intro i hi h
  refine ⟨hi.1, ?_⟩
  by_contra! hl
  have h19 := hi.2
  interval_cases i <;> revert h <;> unfold Clear <;> decide +kernel

theorem eliminate (h : PartialDead (initRows 16)) (hc : Canon F) : False :=
  h F hc.min (initial_ok hc le_rfl).1 (initial_ok hc le_rfl).2 initial_bound

end Sts19Six
