import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSeven.Engine

/-! Comparing two ways of labelling the alternating circuit. -/

namespace Sts19

def Colour (x : Nat) : Prop := 17 ≤ x ∧ x ≤ 19

structure Order3 (x y z : Nat) : Prop where
  a : Colour x
  b : Colour y
  c : Colour z
  ab : x ≠ y
  ac : x ≠ z
  bc : y ≠ z

def order (u : Nat) : Nat × Nat × Nat :=
  match u with
  | 0 => (17,18,19)
  | 1 => (17,19,18)
  | 2 => (18,17,19)
  | 3 => (18,19,17)
  | 4 => (19,17,18)
  | _ => (19,18,17)

def tone (x y d : Nat) : Nat := if d % 2 = 0 then x else y

def walk (f : Nat → Nat → Nat) (x y r n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) r (fun j p => f (tone x y j) p) n

def Minimum (G : Table) : Prop :=
  ∀ {x y z r n w}, Order3 x y z → Out r → n < 16 → Out w →
    w < G.f 19 (n+1) →
    (∀ j < n, G.f z (walk G.f x y r j) = walk G.f x y r (G.f 19 (j+1) - 1)) →
    G.f z (walk G.f x y r n) ≠ walk G.f x y r (w - 1)


variable {F : Table} {t m x y z r j n w : Nat}

theorem Colour.pt (h : Colour x) : Pt x := by unfold Colour at h; unfold Pt; omega

theorem order_ok (u : Nat) : Order3 (order u).1 (order u).2.1 (order u).2.2 := by
  unfold order
  split <;> constructor <;> first | decide | exact ⟨by decide, by decide⟩

theorem tone_pt (hx : Colour x) (hy : Colour y) (d : Nat) : Pt (tone x y d) := by
  unfold tone
  split
  · exact hx.pt
  · exact hy.pt

theorem walk_succ (f : Nat → Nat → Nat) (x y r n : Nat) :
    walk f x y r (n+1) = f (tone x y n) (walk f x y r n) := rfl

theorem walk_le (G : Table) (hx : Colour x) (hy : Colour y) (hr : Out r) (i : Nat) :
    walk G.f x y r i ≤ 19 := by
  induction i with
  | zero => exact hr.pt.2
  | succ i ih => exact G.range _ _ (tone_pt hx hy i).2 ih

theorem walk_get (ht : Fits F t) (hx : Colour x) (hy : Colour y) (hr : Out r) (i : Nat) :
    walk (read t) x y r i = 0 ∨ walk (read t) x y r i = walk F.f x y r i := by
  induction i with
  | zero => exact Or.inr rfl
  | succ i ih => exact ht.get (tone_pt hx hy i) (walk_le F hx hy hr i) ih

def agree (u a b c d i l : Nat) : Bool :=
  let q := walk (read u) a b d (l-1)
  q != 0 && read u c (walk (read u) a b d i) == q

def tie (u a b c d l : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i acc =>
    let k := read u 19 (i+1)
    acc && k != 0 && agree u a b c d i k) l

def first (u a b c d l p : Nat) : Bool :=
  decide (p < read u 19 (l+1)) && agree u a b c d l p && tie u a b c d l

theorem agree_ok (ht : Fits F t) (ho : Order3 x y z) (hr : Out r)
    (ha : agree t x y z r j w = true) :
    F.f z (walk F.f x y r j) = walk F.f x y r (w-1) := by
  simp only [agree, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ha
  have h1 := ht.get ho.c.pt (walk_le F ho.a ho.b hr j) (walk_get ht ho.a ho.b hr j)
  have h2 := (walk_get ht ho.a ho.b hr (w-1)).resolve_left ha.1
  exact ((h1.resolve_left (ha.2.symm ▸ ha.1)).symm.trans ha.2).trans h2

theorem tie_ok (ht : Fits F t) (ho : Order3 x y z) (hr : Out r) (hn : n < 16)
    (ha : tie t x y z r n = true) :
    ∀ i < n, F.f z (walk F.f x y r i) = walk F.f x y r (F.f 19 (i+1) - 1) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    change (tie t x y z r n && read t 19 (n+1) != 0 &&
      agree t x y z r n (read t 19 (n+1))) = true at ha
    simp only [Bool.and_eq_true, bne_iff_ne] at ha
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl | rfl
    · exact ih (by omega) ha.1.1 i hl
    · have he := (ht 19 (i+1) (by decide) (by omega)).resolve_left ha.1.2
      rw [← he]
      exact agree_ok ht ho hr ha.2

theorem first_no (hmin : Minimum F) (ht : Fits F t) (ho : Order3 x y z) (hr : Out r)
    (hn : n < 16) (hw : Out w) : first t x y z r n w = false := by
  by_contra he0
  have he : first t x y z r n w = true := by simpa using he0
  simp only [first, Bool.and_eq_true, decide_eq_true_eq] at he
  have hc := (ht 19 (n+1) (by decide) (by omega)).resolve_left
    (Nat.ne_of_gt (Nat.zero_lt_of_lt he.1.1))
  exact hmin ho hr hn hw (hc ▸ he.1.1) (tie_ok ht ho hr hn he.2) (agree_ok ht ho hr he.1.2)


def earlier (t u : Nat) : Bool :=
  let ord := order (u &&& 7)
  let r := ((u >>> 3) &&& 15) + 1
  let n := (u >>> 7) &&& 15
  let w := ((u >>> 11) &&& 15) + 1
  first t ord.1 ord.2.1 ord.2.2 r n w

theorem earlier_no (hmin : Minimum F) (ht : Fits F t) (u : Nat) :
    earlier t u = false :=
  first_no hmin ht (order_ok _) (nibble _) (Nat.lt_succ_of_le Nat.and_le_right) (nibble _)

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
      if c &&& 3 == 0 then (if earlier t d then d >>> 15 else 0)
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
  edge : ∀ i, i < 16 → Tri G (tone 17 18 i) (i+1) ((i+1) % 16+1)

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
    (fun i s => insertRow s (tone 17 18 i) (i+1) ((i+1) % 16+1)) n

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

end Sts19
