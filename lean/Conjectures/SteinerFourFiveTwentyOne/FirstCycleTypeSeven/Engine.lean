import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases

/-!
An alternating cycle certificate for incomplete Steiner triple systems.

Points are numbered from 1 to 19. For each ordered pair we keep a used bit
and a five-bit label of the third point. Zero is reserved for unknown labels.
A record selects a free pair among 1 through 16. Each candidate either opens
a child record or gives an orientation and a second colour witnessing a
short alternating cycle. The least-bit lookup is just a heuristic. Soundness
only uses that removing another bit leaves the true choice available.

The key assertion is verify_zero: in the presence of a compatible completion
a record cannot return success. All decoding uses elementary arithmetic.
-/

namespace Sts19

def pos (a b : Nat) : Nat := Nat.add (Nat.mul 20 a) b

def flag (a b : Nat) : Nat := Nat.shiftLeft 1 (pos a b)

def mark (a b c : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (flag a b) (flag b a))
    (flag a c)) (flag c a)) (flag b c)) (flag c b)

def read (t a b : Nat) : Nat := Nat.land (Nat.shiftRight t (Nat.mul 5 (pos a b))) 31

def entry (a b c : Nat) : Nat := Nat.shiftLeft c (Nat.mul 5 (pos a b))

def link (a b c : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (entry a b c) (entry b a c))
    (entry a c b)) (entry c a b)) (entry b c a)) (entry c b a)

def path (t x d q : Nat) : Nat := read t d (read t x q)

def bad (t x a b d : Nat) : Bool :=
  let u := path t x d (read t d a)
  let v := path t x d u
  !(Nat.beq d x) && !(Nat.beq d a) && !(Nat.beq d b) &&
    (Nat.beq u b || Nat.beq v b || Nat.beq (path t x d v) b)

def block (t i j k w : Nat) : Bool :=
  let d := Nat.add (Nat.mod w 19) 1
  bif Nat.ble w 18 then bad t i j k d else
  bif Nat.ble w 37 then bad t j i k d else bad t k i j d

def rest (s : Nat) : Nat := Nat.land s (Nat.sub s 1)

def top (s : Nat) : Nat :=
  Nat.land (Nat.shiftRight 11533576353709293743022441472
    (Nat.mul 5 (Nat.mod (Nat.sub s (rest s)) 19))) 31

def cand (m i j : Nat) : Nat :=
  Nat.xor 131070 (Nat.land (Nat.lor (Nat.shiftRight m (Nat.mul 20 i))
    (Nat.shiftRight m (Nat.mul 20 j))) 131070)

/-- Consume the alternatives of a single pair, returning the unused suffix. -/
def sweep (recCheck : Nat → Nat → Nat → Nat) (t m i j : Nat) (fuel : Nat) :
    Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
   (fun _ loop s c =>
    bif Nat.beq s 0 then c else
    let k := top s
    let r := bif Nat.beq (Nat.land c 1) 0 then
       recCheck (Nat.lor t (link i j k)) (Nat.lor m (mark i j k)) (Nat.shiftRight c 1)
      else bif block t i j k (Nat.land (Nat.shiftRight c 1) 63) then Nat.shiftRight c 7 else 0
    bif Nat.beq r 0 then 0 else loop (Nat.xor s (Nat.shiftLeft 1 k)) r) fuel

/-- A zero result indicates failure. An accepted record must leave the terminator 1. -/
def verify (fuel : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0)
    (fun _ child t m c =>
     let i := Nat.add (Nat.land c 15) 1
     let j := Nat.add (Nat.land (Nat.shiftRight c 4) 15) 1
     bif m.testBit (pos i j) then 0 else
       sweep child t m i j 16 (cand m i j) (Nat.shiftRight c 8)
     ) fuel

theorem pos_eq (a b : Nat) : pos a b = 20*a+b := rfl

theorem flag_eq (a b : Nat) : flag a b = 1 <<< pos a b := rfl

theorem read_eq (t a b : Nat) : read t a b = (t >>> (5 * pos a b)) &&& 31 := rfl

theorem entry_eq (a b c : Nat) : entry a b c = c <<< (5 * pos a b) := rfl

theorem mark_eq (a b c : Nat) : mark a b c =
    flag a b ||| flag b a ||| flag a c ||| flag c a ||| flag b c ||| flag c b := rfl

theorem bad_eq (t x a b d : Nat) : bad t x a b d =
    (d != x && d != a && d != b &&
      (let u := path t x d (read t d a)
       let v := path t x d u
       u == b || v == b || path t x d v == b)) := rfl

theorem cand_eq (m i j : Nat) : cand m i j =
    131070 ^^^ (((m >>> (20*i)) ||| (m >>> (20*j))) &&& 131070) := rfl

theorem sweep_succ (run : Nat → Nat → Nat → Nat) (t m i j n s c : Nat) :
    sweep run t m i j (n+1) s c =
    (bif s == 0 then c else
     let k := top s
     let r := bif c &&& 1 == 0 then
        run (t ||| link i j k) (m ||| mark i j k) (c >>> 1)
       else bif block t i j k ((c >>> 1) &&& 63) then c >>> 7 else 0
     bif r == 0 then 0 else sweep run t m i j n (s ^^^ (1 <<< k)) r) := rfl

theorem verify_succ (n t m c : Nat) : verify (n+1) t m c =
    (let i := (c &&& 15) + 1
     let j := ((c >>> 4) &&& 15) + 1
     bif m.testBit (pos i j) then 0 else
       sweep (verify n) t m i j 16 (cand m i j) (c >>> 8)) := rfl

def Pt (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 19
def Out (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 16

theorem Out.pt {i : Nat} (hi : Out i) : Pt i := ⟨hi.1, le_trans hi.2 (by decide)⟩

structure Table where
  f : Nat → Nat → Nat
  range : ∀ i j, i ≤ 19 → j ≤ 19 → f i j ≤ 19
  zero : ∀ i, f i 0 = 0
  symm : ∀ {i j}, Pt i → Pt j → f i j = f j i
  pair : ∀ {i j}, Pt i → Pt j → i ≠ j →
    Pt (f i j) ∧ f i j ≠ i ∧ f i j ≠ j ∧ f i (f i j) = j
  long : ∀ {x a b d}, Pt x → Pt a → Pt b → f x a = b → x ≠ a →
    Pt d → d ≠ x → d ≠ a → d ≠ b →
    let step := fun u => f d (f x u)
    let u := step (f d a)
    u ≠ b ∧ step u ≠ b ∧ step (step u) ≠ b

structure Tri (F : Table) (a b c : Nat) : Prop where
  fst : Pt a
  snd : Pt b
  thd : Pt c
  ne : a ≠ b
  eq : F.f a b = c

variable {F : Table} {a b c i j k t m : Nat}

theorem Tri.sw (h : Tri F a b c) : Tri F b a c :=
  ⟨h.snd, h.fst, h.thd, h.ne.symm, (F.symm h.snd h.fst).trans h.eq⟩

theorem Tri.flip (h : Tri F a b c) : Tri F a c b := by
  have hp := F.pair h.fst h.snd h.ne
  exact ⟨h.fst, h.thd, h.snd, by rw [← h.eq]; exact hp.2.1.symm,
    by rw [← h.eq]; exact hp.2.2.2⟩

def Fits (G : Table) (T : Nat) : Prop :=
  ∀ x y, x ≤ 19 → y ≤ 19 → read T x y = 0 ∨ read T x y = G.f x y

def Clear (M x y : Nat) : Prop := M.testBit (pos x y) = false

def Closed (G : Table) (M : Nat) : Prop :=
  ∀ {x y}, Pt x → Pt y → Clear M x y →
    x ≠ y ∧ Clear M x (G.f x y) ∧ Clear M y (G.f x y)

def Full (M : Nat) : Prop := ∀ {x y}, Out x → Pt y → Clear M x y → Out y

theorem pos_inj {x y : Nat} (hb : b ≤ 19) (hy : y ≤ 19) :
    pos a b = pos x y ↔ a = x ∧ b = y := by simp only [pos_eq]; omega

theorem read_or (u v x y : Nat) :
    read (u ||| v) x y = read u x y ||| read v x y := by
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [read_eq, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or]
  cases u.testBit (5 * pos x y + bit) <;> simp

theorem Fits.add {u v : Nat} (hu : Fits F u) (hv : Fits F v) : Fits F (u ||| v) := by
  intro x y hx hy
  rw [read_or]
  rcases hu x y hx hy with h | h <;> rcases hv x y hx hy with g | g <;>
    simp [h, g, Nat.or_self]

theorem testBit31 (n : Nat) : (31 : Nat).testBit n = decide (n < 5) := by
  rw [show (31 : Nat) = 2^5-1 by decide, Nat.testBit_two_pow_sub_one]

theorem read_entry (x y : Nat) (hc : c ≤ 19) :
    read (entry a b c) x y = if pos a b = pos x y then c else 0 := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [read_eq, Nat.testBit_and, Nat.testBit_shiftRight, entry_eq, Nat.testBit_shiftLeft,
    testBit31]
  have hz : ∀ r, 5 ≤ r → c.testBit r = false := by
    intro r hr
    apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le (show c < 2^5 by omega) (Nat.pow_le_pow_right (by decide) hr)
  split
  next h =>
    rw [h, Nat.add_sub_cancel_left]
    by_cases hn : n < 5
    · simp [hn]
    · simp [hn, hz n (by omega)]
  next h =>
    by_cases hn : n < 5
    · rcases lt_or_gt_of_ne h with h' | h'
      · simp [hz (5 * pos x y + n - 5 * pos a b) (by omega)]
      · simp [show ¬5 * pos x y + n ≥ 5 * pos a b by omega]
    · simp [hn]

theorem Tri.single (h : Tri F a b c) : Fits F (entry a b c) := by
  intro x y hx hy
  simp only [read_entry x y h.thd.2, pos_inj h.snd.2 hy]
  split
  next he => right; rw [← he.1, ← he.2]; exact h.eq.symm
  next => exact Or.inl rfl

theorem Tri.fits (h : Tri F a b c) : Fits F (link a b c) :=
  ((((h.single.add h.sw.single).add h.flip.single).add h.flip.sw.single).add
    h.sw.flip.single).add h.sw.flip.sw.single


theorem clear_union {u v : Nat} : Clear (u ||| v) i j ↔ Clear u i j ∧ Clear v i j := by
  simp [Clear, Nat.testBit_or]

theorem clear_flag (hb : Pt b) (hj : Pt j) :
    Clear (flag a b) i j ↔ ¬(a = i ∧ b = j) := by
  simp only [Clear, flag_eq, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false_iff_not,
    pos_inj hb.2 hj.2]

theorem Tri.open_mark (h : Tri F a b c) (hi : Pt i) (hj : Pt j) (hne : i ≠ j)
    (hl : Clear (mark a b c) i j) :
    Clear (mark a b c) i (F.f i j) ∧ Clear (mark a b c) j (F.f i j) := by
  have p := F.pair hi hj hne
  have hj' := (F.pair hj hi hne.symm).2.2.2
  rw [F.symm hj hi] at hj'
  have hi' := p.2.2.2
  have h1 := h.eq
  have h2 := h.sw.eq
  have h3 := h.flip.eq
  have h4 := h.flip.sw.eq
  have h5 := h.sw.flip.eq
  have h6 := h.sw.flip.sw.eq
  simp only [mark_eq, clear_union, clear_flag h.fst hj, clear_flag h.snd hj,
    clear_flag h.thd hj] at hl
  simp only [mark_eq, clear_union, clear_flag h.fst p.1, clear_flag h.snd p.1,
    clear_flag h.thd p.1]
  constructor <;> grind

theorem Closed.add (hm : Closed F m) (h : Tri F a b c) : Closed F (m ||| mark a b c) := by
  intro x y hx hy hc
  obtain ⟨hu, hv⟩ := clear_union.mp hc
  obtain ⟨hn, h1, h2⟩ := hm hx hy hu
  obtain ⟨h3, h4⟩ := h.open_mark hx hy hn hv
  exact ⟨hn, clear_union.mpr ⟨h1,h3⟩, clear_union.mpr ⟨h2,h4⟩⟩

theorem Full.add {u : Nat} (hm : Full m) : Full (m ||| u) :=
  fun hx hy hc => hm hx hy (clear_union.mp hc).1

theorem Fits.get (h : Fits F t) {u v : Nat} (hi : Pt i) (hv : v ≤ 19)
    (hu : u = 0 ∨ u = v) : read t i u = 0 ∨ read t i u = F.f i v := by
  rcases hu with h0 | rfl
  · rw [h0]
    left
    simpa [F.zero] using h i 0 hi.2 (by decide)
  · exact h i u hi.2 hv

theorem Fits.step (h : Fits F t) {u v x d : Nat} (hx : Pt x) (hd : Pt d)
    (hv : v ≤ 19) (hu : u = 0 ∨ u = v) :
    path t x d u = 0 ∨ path t x d u = F.f d (F.f x v) :=
  h.get hd (F.range _ _ hx.2 hv) (h.get hx hv hu)

theorem Tri.no_bad (h : Tri F a b c) (ht : Fits F t) {d : Nat} (hd : Pt d) :
    bad t a b c d = false := by
  by_contra hf
  have hb : bad t a b c d = true := by simpa using hf
  simp only [bad_eq, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨hda,hdb⟩,hdc⟩,hh⟩ := hb
  have hn := F.long h.fst h.snd h.thd h.eq h.ne hd hda hdb hdc
  have h0 := ht d b hd.2 h.snd.2
  have v0 := F.range d b hd.2 h.snd.2
  have h1 := ht.step h.fst hd v0 h0
  have v1 := F.range d _ hd.2 (F.range a _ h.fst.2 v0)
  have h2 := ht.step h.fst hd v1 h1
  have v2 := F.range d _ hd.2 (F.range a _ h.fst.2 v1)
  have h3 := ht.step h.fst hd v2 h2
  have hc : c ≠ 0 := Nat.ne_of_gt h.thd.1
  rcases hh with (e | e) | e
  · exact hn.1 ((h1.resolve_left (by rw [e]; exact hc)).symm.trans e)
  · exact hn.2.1 ((h2.resolve_left (by rw [e]; exact hc)).symm.trans e)
  · exact hn.2.2 ((h3.resolve_left (by rw [e]; exact hc)).symm.trans e)

theorem Tri.no_block (h : Tri F a b c) (ht : Fits F t) (w : Nat) :
    block t a b c w = false := by
  have hd : Pt (Nat.add (Nat.mod w 19) 1) := by change Pt (w % 19 + 1); unfold Pt; omega
  simp only [block, h.no_bad ht hd, h.sw.no_bad ht hd, h.flip.sw.no_bad ht hd, cond_eq_ite, ite_self]


theorem cand_ok (hi : Clear m i k) (hj : Clear m j k) (hk : Out k) :
    (cand m i j).testBit k = true := by
  have h : (131070 : Nat).testBit k = true := by
    obtain ⟨h1,h2⟩ := hk
    interval_cases k <;> decide
  simp only [Clear, pos_eq] at hi hj
  simp [cand_eq, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, h, hi, hj]

theorem keep_bit {s : Nat} (hs : s.testBit k = true) (hd : i ≠ k) :
    (s ^^^ (1 <<< i)).testBit k = true := by
  simp [Nat.testBit_xor, Nat.one_shiftLeft, hd, hs]

def Sound (G : Table) (run : Nat → Nat → Nat → Nat) : Prop :=
  ∀ {u v}, Fits G u → Closed G v → Full v → ∀ data, run u v data = 0

theorem sweep_zero {run : Nat → Nat → Nat → Nat} (hv : Sound F run)
    (ht : Fits F t) (hm : Closed F m) (hf : Full m) (h : Tri F i j k)
    (n s data : Nat) (hs : s.testBit k = true) : sweep run t m i j n s data = 0 := by
  induction n generalizing s data with
  | zero => rfl
  | succ n ih =>
    have hn : s ≠ 0 := by rintro rfl; simp at hs
    simp only [sweep_succ, cond_eq_ite, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, ↓reduceIte]
    by_cases hk : top s = k
    · rw [hk]
      simp only [h.no_block ht, Bool.false_eq_true, ↓reduceIte,
        hv (ht.add h.fits) (hm.add h) hf.add, ite_self, beq_self_eq_true]
    · exact ite_eq_left_iff.mpr (fun _ => ih _ _ (keep_bit hs hk))

theorem nibble (x : Nat) : Out ((x &&& 15) + 1) :=
  ⟨Nat.succ_pos _, Nat.succ_le_succ Nat.and_le_right⟩

theorem verify_zero (G : Table) (n : Nat) : Sound G (verify n) := by
  induction n with
  | zero => intros t m _ _ _ data; rfl
  | succ n ih =>
    intro t m ht hm hf data
    let x := (data &&& 15) + 1
    let y := ((data >>> 4) &&& 15) + 1
    have hx : Out x := nibble _
    have hy : Out y := nibble _
    simp only [verify_succ, cond_eq_ite]
    split
    · rfl
    next hn =>
      have he : Clear m x y := Bool.eq_false_iff.mpr hn
      obtain ⟨hne,hxk,hyk⟩ := hm hx.pt hy.pt he
      have hp := (G.pair hx.pt hy.pt hne).1
      exact sweep_zero ih ht hm hf ⟨hx.pt, hy.pt, hp, hne, rfl⟩ _ _ _
        (cand_ok hxk hyk (hf hx hp hxk))


/-- Positions with an outside row and a column in the distinguished triple. -/
def border : Nat := 0xe0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e000000000

theorem border_bit (hi : Out i) (hj : Pt j) (hl : 16 < j) :
    border.testBit (pos i j) = true := by
  obtain ⟨h1,h2⟩ := hi
  obtain ⟨_,h4⟩ := hj
  interval_cases i <;> interval_cases j <;> decide

theorem full_of_border (h : m &&& border = border) : Full m := by
  intro x y hx hy hxy
  refine ⟨hy.1, ?_⟩
  by_contra! hgt
  have w := congrArg (fun u => Nat.testBit u (pos x y)) h
  simp [Nat.testBit_and, border_bit hx hy hgt, show m.testBit (pos x y) = false from hxy] at w

def Dead (s : Nat × Nat) : Prop :=
  ∀ G : Table, Fits G s.1 → Closed G s.2 → False

def replay (s : Nat × Nat) (data : Nat) : Bool :=
  Nat.beq (Nat.land s.2 border) border && Nat.beq (verify 34 s.1 s.2 data) 1

theorem certified {s : Nat × Nat} (data : Nat) (check : replay s data = true) : Dead s := by
  intro G ht hm
  change ((s.2 &&& border == border) && (verify 34 s.1 s.2 data == 1)) = true at check
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at check
  have h := verify_zero G 34 ht hm (full_of_border check.1) data
  exact Nat.zero_ne_one (h.symm.trans check.2)

end Sts19
