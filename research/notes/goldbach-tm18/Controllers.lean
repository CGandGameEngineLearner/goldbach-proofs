import Mathlib

/-!
# Separate partial witnesses for the 18-state Goldbach behaviour challenge

The tables in the namespaces below are distinct machines.
The final sufficient criterion requires one and the same machine.
The mirrored trial-division proof adapts Daniel Veljjanoski's Core12.
Its original copyright and modification notice are retained in the FastCore section.
-/

/-! ## Partial -/

/-! A single 18-state table, exact positive traces, boundary and halt for all inputs,
    and a direct certificate of a failed right-composite case. -/
namespace GoldbachPartial

abbrev Config (k : ℕ) := Fin k × (ℤ → Bool)
abbrev Move (k : ℕ) := Bool × Bool × Fin k
abbrev Row (k : ℕ) := Option (Move k) × Option (Move k)
abbrev Machine (k : ℕ) := Fin k → Row k

variable {k : ℕ}

def step (M : Machine k) (c : Config k) : Option (Config k) :=
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)

def run (M : Machine k) (c : Config k) (t : ℕ) : Option (Config k) :=
  Nat.rec (motive := fun _ => Option (Config k)) (some c)
    (fun _ previous => previous.bind (step M)) t

def blank (start : Fin k) : Config k := (start, fun _ => false)

def pair (entry : Fin k) (p q : ℕ) : Config k :=
  (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))

def output (stop : Fin k) (n : ℕ) : Config k :=
  (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))

def reaches (M : Machine k) (c d : Config k) : Prop :=
  ∃ t : ℕ, 0 < t ∧ run M c t = some d

def pairRules (M : Machine k) (entry : Fin k) : Prop :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
    (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))

structure Spec (M : Machine k) (start entry stop : Fin k) : Prop where
  sep : entry ≠ stop
  boot : reaches M (blank start) (pair entry 2 2)
  rules : pairRules M entry
  boundary : ∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))
  halt : ∀ n : ℕ, step M (output stop n) = none

variable {M : Machine k} {start e z : Fin k} {c d f : Config k} {p q r a b : ℕ}

theorem run_add (M : Machine k) (c : Config k) (a b : ℕ) :
    run M c (a + b) = (run M c a).bind (fun x => run M x b) := by
  induction b with
  | zero =>
    change run M c a = (run M c a).bind (fun x => some x)
    cases run M c a <;> rfl
  | succ b ih =>
    change (run M c (a + b)).bind (step M) =
      (run M c a).bind (fun x => (run M x b).bind (step M))
    rw [ih]
    cases run M c a <;> rfl

theorem reaches.trans (h : reaches M c d) (g : reaches M d f) : reaches M c f := by
  obtain ⟨a, ha, had⟩ := h
  obtain ⟨b, _, hbf⟩ := g
  refine ⟨a + b, by omega, ?_⟩
  rw [run_add, had]
  exact hbf

theorem run_tail (hd : run M c a = some d) (hf : run M c b = some f) (h : a ≤ b) :
    run M d (b - a) = some f := by
  rw [← Nat.add_sub_of_le h, run_add, hd] at hf
  exact hf

theorem before_halt (hd : run M c a = some d) (hf : run M c b = some f)
    (ht : step M f = none) : a ≤ b := by
  by_contra! lt
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show b + 1 ≤ a from lt)
  have hn : run M c (b + 1) = none := by
    change (run M c b).bind (step M) = none
    rw [hf]
    exact ht
  rw [run_add, hn] at hd
  contradiction

theorem unique_halt (hd : run M c a = some d) (hf : run M c b = some f)
    (ht : step M d = none) (hu : step M f = none) : a = b ∧ d = f := by
  have eq := le_antisymm (before_halt hd hf hu) (before_halt hf hd ht)
  subst b
  exact ⟨rfl, Option.some.inj (hd.symm.trans hf)⟩

def machine : Machine 18 := ![
  (some (true, true, 5), some (false, false, 16)), -- 0 P 1RE0LQ
  (some (false, true, 10), some (true, true, 1)), -- 1 A 0RK1RA
  (some (false, false, 12), some (false, true, 2)), -- 2 B 0LM0RB
  (none, some (false, true, 2)), -- 3 C ---0RB
  (some (false, true, 15), some (true, true, 14)), -- 4 D 0RX1RO
  (some (true, true, 9), some (true, true, 15)), -- 5 E 1RI1RX
  (some (true, false, 12), some (false, true, 6)), -- 6 F 1LM0RF
  (some (true, false, 7), some (false, false, 8)), -- 7 G 1LG0LH
  (some (true, false, 9), some (true, false, 8)), -- 8 H 1LI1LH
  (some (false, true, 1), some (false, true, 11)), -- 9 I 0RA0RL
  (some (true, false, 0), some (true, true, 13)), -- 10 K 1LP1RN
  (some (true, true, 6), some (true, true, 11)), -- 11 L 1RF1RL
  (some (false, false, 7), some (true, true, 3)), -- 12 M 0LG1RC
  (some (false, true, 2), some (false, true, 13)), -- 13 N 0RB0RN
  (some (true, false, 17), some (false, true, 12)), -- 14 O 1LY0RM
  (some (false, true, 14), some (true, true, 17)), -- 15 X 0RO1RY
  (some (false, false, 4), some (true, false, 16)), -- 16 Q 0LD1LQ
  (some (true, false, 0), some (true, true, 17))] -- 17 Y 1LP1RY

/- A finite zipper. The two lists start at the cells immediately next to the head.
   Everything outside the lists is zero. -/
structure Tape (k : ℕ) where
  s : Fin k
  left : List Bool
  here : Bool
  right : List Bool
  deriving DecidableEq

def view (x : Tape k) : Config k :=
  (x.s, fun i => match i with
  | .ofNat 0 => x.here
  | .ofNat (j+1) => x.right[j]?.getD false
  | .negSucc j => x.left[j]?.getD false)

def moveTape (x : Tape k) (m : Move k) : Tape k :=
  if m.2.1 then
    ⟨m.2.2, m.1 :: x.left, x.right[0]?.getD false, x.right.tail⟩
  else
    ⟨m.2.2, x.left.tail, x.left[0]?.getD false, m.1 :: x.right⟩


def finiteStep (M : Machine k) (x : Tape k) : Option (Tape k) :=
  ((if x.here then (M x.s).2 else (M x.s).1)).map (moveTape x)

def iterate (M : Machine k) (x : Tape k) (n : ℕ) : Option (Tape k) :=
  Nat.rec (motive := fun _ => Option (Tape k)) (some x)
    (fun _ prev => prev.bind (finiteStep M)) n

theorem moveTape_view (x : Tape k) (m : Move k) :
    view (moveTape x m) =
    (m.2.2, fun i : ℤ =>
      let j := i + (if m.2.1 then (1 : ℤ) else -1)
      if j = 0 then m.1 else (view x).2 j) := by
  obtain ⟨bit,dir,s⟩ := m
  cases dir <;> apply Prod.ext
  · rfl
  · funext i
    cases i with
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j =>
        have eq : (Int.ofNat (j + 1)) + (-1) = Int.ofNat j := by
          change ((j+1 : ℕ) : ℤ) + (-1) = (j : ℤ)
          omega
        change (bit :: x.right)[j]?.getD false =
          (if Int.ofNat (j+1) + (-1) = 0 then bit else (view x).2 (Int.ofNat (j+1) + (-1)))
        rw [eq]
        cases j with
        | zero => rfl
        | succ j =>
          have ne : Int.ofNat (j+1) ≠ 0 := by
            change ((j+1 : ℕ) : ℤ) ≠ 0
            omega
          rw [ite_eq_right ne, List.getElem?_cons_succ]
          rfl
    | negSucc j =>
      have eq : Int.negSucc j + (-1) = Int.negSucc (j+1) := by omega
      simp [view, moveTape, eq, List.getElem?_tail]
  · rfl
  · funext i
    cases i with
    | ofNat j =>
      change _ = (if Int.ofNat (j+1) = 0 then bit else (view x).2 (Int.ofNat (j+1)))
      have ne : Int.ofNat (j+1) ≠ 0 := by
        change ((j+1 : ℕ) : ℤ) ≠ 0
        omega
      rw [ite_eq_right ne]
      cases j with
      | zero => rfl
      | succ j =>
        change x.right.tail[j]?.getD false = x.right[j+1]?.getD false
        rw [List.getElem?_tail]
    | negSucc j =>
      cases j with
      | zero => rfl
      | succ j =>
        have eq : Int.negSucc (j+1) + 1 = Int.negSucc j := by omega
        simp [view, moveTape, eq]

theorem iterate_sound {T : Machine k} {x y : Tape k} {n : ℕ}
    (h : iterate T x n = some y) : run T (view x) n = some (view y) := by
  induction n generalizing y with
  | zero =>
    change some x = some y at h
    cases h
    rfl
  | succ n ih =>
    change (iterate T x n).bind (finiteStep T) = some y at h
    change (run T (view x) n).bind (step T) = some (view y)
    cases hx : iterate T x n with
    | none => rw [hx] at h; contradiction
    | some x' =>
      rw [hx] at h
      rw [ih hx]
      change finiteStep T x' = some y at h
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      change step T (view x') = some (view (moveTape x' m))
      unfold step
      apply Option.map_eq_some_iff.mpr
      exact ⟨m, hm, (moveTape_view x' m).symm⟩

theorem bounded_view (x : Tape k) (f : Config k)
    (state : x.s = f.1) (hl : x.left.length ≤ 16) (hr : x.right.length ≤ 16)
    (off : ∀ i : ℤ, ¬(-16 ≤ i ∧ i ≤ 16) → f.2 i = false)
    (test : ∀ i : Fin 33, (view x).2 ((i.val : ℤ) - 16) =
      f.2 ((i.val : ℤ) - 16)) :
    view x = f := by
  apply Prod.ext
  · exact state
  funext i
  by_cases small : -16 ≤ i ∧ i ≤ 16
  · let j : Fin 33 := ⟨(i + 16).toNat, by omega⟩
    have eq : (j.val : ℤ) - 16 = i := by unfold j; simp; omega
    have g := test j
    rw [eq] at g
    exact g
  rw [off i small]
  cases i with
  | ofNat j =>
    cases j with
    | zero => exact (small (by decide)).elim
    | succ j =>
      change ¬(-16 ≤ ((j+1 : ℕ) : ℤ) ∧ ((j+1 : ℕ) : ℤ) ≤ 16) at small
      change x.right[j]?.getD false = false
      rw [List.getElem?_eq_none (by omega : x.right.length ≤ j)]
      rfl
  | negSucc j =>
    change x.left[j]?.getD false = false
    rw [List.getElem?_eq_none (by omega : x.left.length ≤ j)]
    rfl


theorem two_step {M : Machine k} {e m z : Fin k}
    (h₁ : (M e).2 = some (false, true, m)) (h₂ : (M m).2 = some (true, true, z))
    (q : ℕ) : run M (pair e 1 q) 2 = some (output z (q + 1)) := by
  let mid : Config k := (m, fun i => if i + 1 = 0 then false else (pair e 1 q).2 (i+1))
  have first : step M (pair e 1 q) = some mid := by
    have r : (pair e 1 q).2 0 = true := by apply decide_eq_true; omega
    unfold step
    rw [r]
    change (M e).2.map _ = _
    rw [h₁]
    rfl
  have second : step M mid = some (output z (q+1)) := by
    have r : mid.2 0 = true := by
      change (pair e 1 q).2 1 = true
      apply decide_eq_true
      omega
    unfold step
    rw [r]
    change (M m).2.map _ = _
    rw [h₂]
    apply congrArg some
    apply Prod.ext
    · rfl
    funext i
    change (if i + 1 = 0 then true else
        if i + 1 + 1 = 0 then false else (pair e 1 q).2 (i+1+1)) =
        (output z (q+1)).2 i
    simp only [pair, output]
    split
    · symm
      apply decide_eq_true
      omega
    split
    · symm
      apply decide_eq_false
      omega
    rw [decide_eq_decide]
    omega
  change (step M (pair e 1 q)).bind (step M) = _
  rw [first]
  exact second

theorem output_halt {M : Machine k} {z : Fin k} (h : (M z).1 = none) (n : ℕ) :
    step M (output z n) = none := by
  simp [step, output, h]


theorem boundary (q : ℕ) : run machine (pair 14 1 q) 2 = some (output 3 (q + 1)) :=
  two_step (m := 12) rfl rfl q

theorem halt (n : ℕ) : step machine (output 3 n) = none := output_halt rfl n

def wrongTape : Config 18 :=
  (3, fun i : ℤ => decide ((-11 ≤ i ∧ i ≤ -4) ∨ i = -1))

def inputboot : Tape 18 := ⟨0, [], false, []⟩
theorem inputboot_view : view inputboot = blank 0 := by
  apply bounded_view <;> try decide +kernel
  intro i hi
  rfl

def ready : Tape 18 := ⟨14, [false,false], true, [true,true,false,true,true,true]⟩
theorem ready_view : view ready = pair 14 2 2 := by
  apply bounded_view <;> try decide +kernel
  intro i hi
  apply decide_eq_false
  omega

def inputpair22 : Tape 18 := ⟨14, [], true, [true,true,false,true,true,true]⟩
theorem inputpair22_view : view inputpair22 = pair 14 2 2 := by
  apply bounded_view <;> try decide +kernel
  intro i hi
  apply decide_eq_false
  omega

def afterpair22 : Tape 18 := ⟨14, [false,false], true, [true,true,true,true,false,true,true,true]⟩
theorem afterpair22_view : view afterpair22 = pair 14 4 2 := by
  apply bounded_view <;> try decide +kernel
  intro i hi
  apply decide_eq_false
  omega

def inputpair35 : Tape 18 := ⟨14, [], true, [true,true,true,false,true,true,true,true,true,true]⟩
theorem inputpair35_view : view inputpair35 = pair 14 3 5 := by
  apply bounded_view <;> try decide +kernel
  intro i hi
  apply decide_eq_false
  omega

def afterpair35 : Tape 18 := ⟨14, [false,false], true, [true,true,true,true,true,true,true,true,false,true,true,true]⟩
theorem afterpair35_view : view afterpair35 = pair 14 8 2 := by
  apply bounded_view <;> try decide +kernel
  intro i hi
  apply decide_eq_false
  omega

def inputpair42 : Tape 18 := ⟨14, [], true, [true,true,true,true,false,true,true,true]⟩
theorem inputpair42_view : view inputpair42 = pair 14 4 2 := by
  apply bounded_view <;> try decide +kernel
  intro i hi
  apply decide_eq_false
  omega

def afterpair42 : Tape 18 := ⟨14, [false,false], true, [true,true,true,false,true,true,true,true]⟩
theorem afterpair42_view : view afterpair42 = pair 14 3 3 := by
  apply bounded_view <;> try decide +kernel
  intro i hi
  apply decide_eq_false
  omega

def inputpair44 : Tape 18 := ⟨14, [], true, [true,true,true,true,false,true,true,true,true,true]⟩
theorem inputpair44_view : view inputpair44 = pair 14 4 4 := by
  apply bounded_view <;> try decide +kernel
  intro i hi
  apply decide_eq_false
  omega

def afterpair44 : Tape 18 := ⟨14, [false,false], true, [true,true,true,false,true,true,true,true,true,true]⟩
theorem afterpair44_view : view afterpair44 = pair 14 3 5 := by
  apply bounded_view <;> try decide +kernel
  intro i hi
  apply decide_eq_false
  omega

def inputpair34 : Tape 18 := ⟨14, [], true, [true,true,true,false,true,true,true,true,true]⟩
theorem inputpair34_view : view inputpair34 = pair 14 3 4 := by
  apply bounded_view <;> try decide +kernel
  intro i hi
  apply decide_eq_false
  omega

def wrong : Tape 18 := ⟨3, [true,false,false,true,true,true,true,true,true,true,true,false,false], false, []⟩
theorem wrong_view : view wrong = wrongTape := by
  apply bounded_view <;> try decide +kernel
  intro i hi
  apply decide_eq_false
  omega

def detour : Tape 18 := ⟨14, [false,false], true, [true,true,true,true,true,true,true,false,true,true]⟩
theorem detour_view : view detour = pair 14 7 1 := by
  apply bounded_view <;> try decide +kernel
  intro i hi
  apply decide_eq_false
  omega


theorem boot : run machine (blank 0) 26 = some (pair 14 2 2) := by
  rw [← inputboot_view, ← ready_view]
  exact iterate_sound (show iterate machine inputboot 26 = some ready by decide +kernel)

theorem pair22 : run machine (pair 14 2 2) 50 = some (pair 14 4 2) := by
  rw [← inputpair22_view, ← afterpair22_view]
  exact iterate_sound (show iterate machine inputpair22 50 = some afterpair22 by decide +kernel)

theorem pair35 : run machine (pair 14 3 5) 202 = some (pair 14 8 2) := by
  rw [← inputpair35_view, ← afterpair35_view]
  exact iterate_sound (show iterate machine inputpair35 202 = some afterpair35 by decide +kernel)

theorem pair42 : run machine (pair 14 4 2) 48 = some (pair 14 3 3) := by
  rw [← inputpair42_view, ← afterpair42_view]
  exact iterate_sound (show iterate machine inputpair42 48 = some afterpair42 by decide +kernel)

theorem pair44 : run machine (pair 14 4 4) 48 = some (pair 14 3 5) := by
  rw [← inputpair44_view, ← afterpair44_view]
  exact iterate_sound (show iterate machine inputpair44 48 = some afterpair44 by decide +kernel)

theorem detour104 : run machine (pair 14 3 4) 104 = some (pair 14 7 1) := by
  rw [← inputpair34_view, ← detour_view]
  exact iterate_sound (show iterate machine inputpair34 104 = some detour by decide +kernel)

/- At O the requested target has relative bits 2 and 3 equal to 1 and 0.
   Abort a run whenever that necessary pattern appears. -/
def guardedStep (x : Tape 18) : Option (Tape 18) :=
  if x.s = 14 ∧ (view x).2 2 = true ∧ (view x).2 3 = false then none
  else finiteStep machine x

def guardedRun (x : Tape 18) (n : ℕ) : Option (Tape 18) :=
  Nat.rec (motive := fun _ => Option (Tape 18)) (some x)
    (fun _ prev => prev.bind guardedStep) n

theorem guarded_sound {x y : Tape 18} {n : ℕ} (h : guardedRun x n = some y) :
    run machine (view x) n = some (view y) ∧
    ∀ t < n, run machine (view x) t ≠ some (pair 14 2 5) := by
  induction n generalizing y with
  | zero =>
    change some x = some y at h
    cases h
    exact ⟨rfl, by intro t ht; omega⟩
  | succ n ih =>
    change (guardedRun x n).bind guardedStep = some y at h
    cases hx : guardedRun x n with
    | none => rw [hx] at h; contradiction
    | some u =>
      rw [hx] at h
      change guardedStep u = some y at h
      unfold guardedStep at h
      split at h
      · contradiction
      rename_i hgood
      obtain ⟨prev, safe⟩ := ih hx
      constructor
      · change (run machine (view x) n).bind (step machine) = _
        rw [prev]
        exact iterate_sound (show iterate machine u 1 = some y from h)
      · intro t ht
        by_cases eq : t = n
        · subst t
          rw [prev]
          intro bad
          have same := Option.some.inj bad
          apply hgood
          change (view u).1 = 14 ∧ (view u).2 2 = true ∧ (view u).2 3 = false
          rw [same]
          decide +kernel
        exact safe t (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem failure423 :
    run machine (pair 14 3 4) 423 = some wrongTape ∧
    ∀ t < 423, run machine (pair 14 3 4) t ≠ some (pair 14 2 5) := by
  rw [← inputpair34_view, ← wrong_view]
  exact guarded_sound (show guardedRun inputpair34 423 = some wrong by decide +kernel)

theorem premature : step machine wrongTape = none := by
  have read : wrongTape.2 0 = false := by decide
  unfold step
  rw [read]
  rfl

theorem misses : ¬ reaches machine (pair 14 3 4) (pair 14 2 5) := by
  rintro ⟨t, _, hit⟩
  obtain ⟨atEnd, safe⟩ := failure423
  have le := before_halt hit atEnd premature
  rcases lt_or_eq_of_le le with lt | eq
  · exact safe t lt hit
  · subst t
    have same := Option.some.inj (atEnd.symm.trans hit)
    have eqs := congrArg Prod.fst same
    exact (by decide : (3 : Fin 18) ≠ 14) eqs

theorem fails_rules : ¬ pairRules machine 14 := by
  intro h
  exact misses ((h 3 4 (by decide) (by decide)).2 (by decide))

theorem no_spec (s z : Fin 18) : ¬ Spec machine s 14 z :=
  fun h => fails_rules h.rules

theorem verified_subset :
    (14 : Fin 18) ≠ 3 ∧
    reaches machine (blank 0) (pair 14 2 2) ∧
    (∀ q : ℕ, 2 ≤ q → reaches machine (pair 14 1 q) (output 3 (q+1))) ∧
    (∀ n : ℕ, step machine (output 3 n) = none) ∧
    ¬ pairRules machine 14 :=
  ⟨by decide, ⟨26, by decide, boot⟩, fun q _ => ⟨2, by decide, boundary q⟩, halt, fails_rules⟩

/- The text between the two markers is the exact frozen statement, SHA-256
   cc7582eb931341ebb0646ff4eae47217e23c850d330dc96aa3d97f8628ad215c. -/
def Frozen18 : Prop := (
-- BEGIN FROZEN
let Config := fun k : ℕ => Fin k × (ℤ → Bool)
let Move := fun k : ℕ => Bool × Bool × Fin k
let Row := fun k : ℕ => Option (Move k) × Option (Move k)
let Machine := fun k : ℕ => Fin k → Row k
let step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)
let run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
  Nat.rec (motive := fun _ => Option (Config k)) (some c)
    (fun _ previous => previous.bind (step M)) t
let blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)
let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
  (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
let output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
  (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
let reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
  ∃ t : ℕ, 0 < t ∧ run M c t = some d
let pairRules := fun {k : ℕ} (M : Machine k) (entry : Fin k) =>
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
    (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))
∃ (M : Machine 18) (entry stop : Fin 18),
  entry ≠ stop ∧
  reaches M (blank (0 : Fin 18)) (pair entry 2 2) ∧
  pairRules M entry ∧
  (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
  ∀ n : ℕ, step M (output stop n) = none
-- END FROZEN
)

def FrozenWitness (M : Machine 18) (entry stop : Fin 18) : Prop :=
  entry ≠ stop ∧
  reaches M (blank (0 : Fin 18)) (pair entry 2 2) ∧
  pairRules M entry ∧
  (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
  ∀ n : ℕ, step M (output stop n) = none

/- Kernel definitional equality checks the complete local machine semantics. -/
theorem frozen_by_witness :
    Frozen18 = (∃ (M : Machine 18) (entry stop : Fin 18), FrozenWitness M entry stop) := rfl

theorem witness_spec (M : Machine 18) (entry stop : Fin 18) :
    FrozenWitness M entry stop ↔ Spec M 0 entry stop := by
  constructor
  · rintro ⟨a, b, c, d, f⟩
    exact ⟨a, b, c, d, f⟩
  · intro S
    exact ⟨S.sep, S.boot, S.rules, S.boundary, S.halt⟩

theorem frozen_spec :
    Frozen18 ↔ ∃ (M : Machine 18) (entry stop : Fin 18), Spec M 0 entry stop := by
  rw [frozen_by_witness]
  simp only [witness_spec]

theorem frozen_candidate_excluded (stop : Fin 18) : ¬ FrozenWitness machine 14 stop :=
  fun h => no_spec 0 stop ((witness_spec _ _ _).mp h)

/- Uniform right tails. Stop the checker before it can inspect the final
   right-hand cell, so the verified trace works for every appended suffix. -/
namespace Tail

def extend (c : Config k) (i n : ℕ) : Config k :=
  (c.1, fun x => if (i : ℤ) < x ∧ x ≤ (i : ℤ) + n then true else c.2 x)

theorem extend_pair (e : Fin k) (p q n : ℕ) :
    extend (pair e p q) (p + q + 2) n = pair e p (q + n) := by
  apply Prod.ext
  · rfl
  · funext x
    simp only [extend, pair]
    split
    · symm
      apply decide_eq_true
      omega
    · rw [decide_eq_decide]
      omega

def shortStep (x : Tape 18) : Option (Tape 18) :=
  if x.right = [] then none else finiteStep machine x

def shortRun (x : Tape 18) (n : ℕ) : Option (Tape 18) :=
  Nat.rec (motive := fun _ => Option (Tape 18)) (some x)
    (fun _ prev => prev.bind shortStep) n

theorem extend_step {x y : Tape 18} (h : shortStep x = some y) (n : ℕ) :
    step machine (extend (view x) x.right.length n) =
      some (extend (view y) y.right.length n) := by
  unfold shortStep at h
  split at h
  · contradiction
  rename_i nonempty
  have pos : 0 < x.right.length := List.length_pos_iff.mpr nonempty
  obtain ⟨⟨bit,dir,s⟩, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  let δ : ℤ := if dir then 1 else -1
  let i := x.right.length
  let r := (moveTape x (bit,dir,s)).right.length
  have hr : (r : ℤ) + δ = i := by
    cases dir <;> simp [r, i, δ, moveTape]
    omega
  have read : (extend (view x) i n).2 0 = (view x).2 0 := by simp [extend]
  rw [moveTape_view]
  unfold step
  apply Option.map_eq_some_iff.mpr
  refine ⟨(bit,dir,s), ?_, ?_⟩
  · rw [read]
    exact hm
  apply Prod.ext
  · rfl
  funext j
  change (if j + δ = 0 then bit else
            if (i : ℤ) < j + δ ∧ j + δ ≤ (i : ℤ) + n then true else (view x).2 (j + δ)) =
    (if (r : ℤ) < j ∧ j ≤ (r : ℤ) + n then true else
      if j + δ = 0 then bit else (view x).2 (j + δ))
  split_ifs <;> first | rfl | omega

theorem extend_run {x y : Tape 18} {t : ℕ} (h : shortRun x t = some y) (n : ℕ) :
    run machine (extend (view x) x.right.length n) t =
      some (extend (view y) y.right.length n) := by
  induction t generalizing y with
  | zero =>
    change some x = some y at h
    cases h
    rfl
  | succ t ih =>
    change (shortRun x t).bind shortStep = some y at h
    change (run machine (extend (view x) x.right.length n) t).bind (step machine) = _
    cases h' : shortRun x t with
    | none => rw [h'] at h; contradiction
    | some u =>
      rw [h'] at h
      rw [ih h']
      exact extend_step h n

def sample (p q : ℕ) : Tape 18 :=
  ⟨14, [false,false], true, List.replicate p true ++ [false] ++ List.replicate (q+1) true⟩

theorem sample_length (p q : ℕ) : (sample p q).right.length = p + q + 2 := by
  simp [sample]
  omega

theorem family {p t : ℕ} (h₁ : view (sample p 0) = pair 14 p 0)
    (h₂ : view (sample (p-1) 1) = pair 14 (p-1) 1)
    (h : shortRun (sample p 0) t = some (sample (p-1) 1)) (q : ℕ) :
    run machine (pair 14 p q) t = some (pair 14 (p-1) (q+1)) := by
  have g := extend_run h q
  rw [h₁, h₂, sample_length, sample_length, extend_pair, extend_pair,
    Nat.zero_add, Nat.add_comm 1 q] at g
  exact g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem left4 (q : ℕ) :
    run machine (pair 14 4 q) 48 = some (pair 14 3 (q+1)) := by
  apply family (p := 4)
  · apply bounded_view <;> try decide +kernel
    intro i hi
    apply decide_eq_false
    omega
  · apply bounded_view <;> try decide +kernel
    intro i hi
    apply decide_eq_false
    omega
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem left6 (q : ℕ) :
    run machine (pair 14 6 q) 100 = some (pair 14 5 (q+1)) := by
  apply family (p := 6)
  · apply bounded_view <;> try decide +kernel
    intro i hi
    apply decide_eq_false
    omega
  · apply bounded_view <;> try decide +kernel
    intro i hi
    apply decide_eq_false
    omega
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem left8 (q : ℕ) :
    run machine (pair 14 8 q) 184 = some (pair 14 7 (q+1)) := by
  apply family (p := 8)
  · apply bounded_view <;> try decide +kernel
    intro i hi
    apply decide_eq_false
    omega
  · apply bounded_view <;> try decide +kernel
    intro i hi
    apply decide_eq_false
    omega
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem left9 (q : ℕ) :
    run machine (pair 14 9 q) 378 = some (pair 14 8 (q+1)) := by
  apply family (p := 9)
  · apply bounded_view <;> try decide +kernel
    intro i hi
    apply decide_eq_false
    omega
  · apply bounded_view <;> try decide +kernel
    intro i hi
    apply decide_eq_false
    omega
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem left10 (q : ℕ) :
    run machine (pair 14 10 q) 308 = some (pair 14 9 (q+1)) := by
  apply family (p := 10)
  · apply bounded_view <;> try decide +kernel
    intro i hi
    apply decide_eq_false
    omega
  · apply bounded_view <;> try decide +kernel
    intro i hi
    apply decide_eq_false
    omega
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem left12 (q : ℕ) :
    run machine (pair 14 12 q) 480 = some (pair 14 11 (q+1)) := by
  apply family (p := 12)
  · apply bounded_view <;> try decide +kernel
    intro i hi
    apply decide_eq_false
    omega
  · apply bounded_view <;> try decide +kernel
    intro i hi
    apply decide_eq_false
    omega
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem left14 (q : ℕ) :
    run machine (pair 14 14 q) 708 = some (pair 14 13 (q+1)) := by
  apply family (p := 14)
  · apply bounded_view <;> try decide +kernel
    intro i hi
    apply decide_eq_false
    omega
  · apply bounded_view <;> try decide +kernel
    intro i hi
    apply decide_eq_false
    omega
  · decide +kernel

theorem all_composites_through14 (p q : ℕ) (hp : 2 ≤ p) (hle : p ≤ 14)
    (nonprime : ¬ Nat.Prime p) :
    ∃ t, 0 < t ∧ t ≤ 708 ∧
      run machine (pair 14 p q) t = some (pair 14 (p-1) (q+1)) := by
  interval_cases p
  · exact (nonprime (by decide)).elim
  · exact (nonprime (by decide)).elim
  · exact ⟨48, by decide, by decide, left4 q⟩
  · exact (nonprime (by decide)).elim
  · exact ⟨100, by decide, by decide, left6 q⟩
  · exact (nonprime (by decide)).elim
  · exact ⟨184, by decide, by decide, left8 q⟩
  · exact ⟨378, by decide, by decide, left9 q⟩
  · exact ⟨308, by decide, by decide, left10 q⟩
  · exact (nonprime (by decide)).elim
  · exact ⟨480, by decide, by decide, left12 q⟩
  · exact (nonprime (by decide)).elim
  · exact ⟨708, by decide, by decide, left14 q⟩

end Tail

#print axioms Tail.left4
#print axioms Tail.left6
#print axioms Tail.left8
#print axioms Tail.left9
#print axioms Tail.left10
#print axioms Tail.left12
#print axioms Tail.left14
#print axioms Tail.all_composites_through14
#print axioms boot
#print axioms boundary
#print axioms halt
#print axioms pair22
#print axioms pair35
#print axioms pair42
#print axioms pair44
#print axioms detour104
#print axioms failure423
#print axioms premature
#print axioms misses
#print axioms verified_subset
#print axioms frozen_spec
#print axioms frozen_candidate_excluded

end GoldbachPartial

/-! ## FastCore -/

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


/-!
Modified from Cryptids/Core12.lean (Google LLC, Apache 2.0), copied from
Core12.upstream.txt. Original downward-divisor proof by Daniel Veljjanoski
with Claude (Anthropic), based on Teruhashisama's Goldbach kernel.

Changes in this version: local Turing machine types for Lean 4.36, fast
A0/K1 transition, O/M/C entry, revised wrap, and K0/X0 exits. State names
match the sixteen-state table, with all directions reversed.
-/
namespace FastCore
open Turing

structure Machine (n b : ℕ) where
  transition : Fin n → Fin b → Option (Fin b × Dir × Fin n)

structure Cfg (n b : ℕ) [NeZero b] where
  q : Fin n
  tape : Tape (Fin b)

def step {n : ℕ} (M : Machine n 2) (c : Cfg n 2) : Option (Cfg n 2) :=
  (M.transition c.q c.tape.head).map fun (b,d,q) =>
    ⟨q,(c.tape.write b).move d⟩

variable {n : ℕ}

/-! ## Tape and step helpers -/

/-- The all-blank half tape. -/
def B0 : ListBlank (Fin 2) := ListBlank.mk []

theorem B0_cons_zero : B0.cons 0 = B0 := ListBlank.cons_head_tail B0

/-- Head on the first cell of `L`. -/
def mkL (L R : ListBlank (Fin 2)) : Tape (Fin 2) := ⟨L.head, L.tail, R⟩

@[simp] theorem mkL_cons (a : Fin 2) (L R : ListBlank (Fin 2)) : mkL (L.cons a) R = ⟨a, L, R⟩ := by
  simp [mkL]

@[simp] theorem mk'_cons (a : Fin 2) (L R : ListBlank (Fin 2)) :
    Tape.mk' L (R.cons a) = ⟨a, L, R⟩ := by
  simp [Tape.mk']

@[simp] theorem mk'_B0 (L : ListBlank (Fin 2)) : Tape.mk' L B0 = ⟨0, L, B0⟩ := rfl

theorem mkL_B0 (R : ListBlank (Fin 2)) : mkL B0 R = ⟨0, B0, R⟩ := rfl

/-- `k` steps of `M` from `c`, or `none` if `M` halts first. -/
def nSteps (M : Machine n 2) (k : ℕ) : Cfg n 2 → Option (Cfg n 2) :=
  Nat.rec (motive := fun _ => Cfg n 2 → Option (Cfg n 2))
    (fun c => some c)
    (fun _ ih c => (step M c).bind ih)
    k

@[simp] theorem nSteps_zero (M : Machine n 2) (c : Cfg n 2) : nSteps M 0 c = some c := rfl

@[simp] theorem nSteps_succ (M : Machine n 2) (k : ℕ) (c : Cfg n 2) :
    nSteps M (k + 1) c = (step M c).bind (nSteps M k) := rfl

theorem nSteps_add {M : Machine n 2} (j k : ℕ) (c : Cfg n 2) :
    nSteps M (j + k) c = (nSteps M j c).bind (nSteps M k) := by
  induction j generalizing c with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add, nSteps_succ, nSteps_succ]
    cases step M c <;> simp [ih]

theorem nSteps_bind_eq {M : Machine n 2} {j k : ℕ} {c c₁ c₂ : Cfg n 2}
    (h₁ : nSteps M j c = some c₁) (h₂ : nSteps M k c₁ = some c₂) :
    nSteps M (j + k) c = some c₂ := by
  rw [nSteps_add, h₁, Option.bind_some, h₂]

theorem nSteps_cons {M : Machine n 2} {k : ℕ} {c c₁ c₂ : Cfg n 2}
    (h₁ : step M c = some c₁) (h₂ : nSteps M k c₁ = some c₂) :
    nSteps M (k + 1) c = some c₂ := by
  rw [nSteps_succ, h₁, Option.bind_some, h₂]

theorem step_one {M : Machine n 2} {c c₁ : Cfg n 2} (h : step M c = some c₁) :
    nSteps M 1 c = some c₁ := by
  rw [nSteps_succ, h]; rfl

/-- A cell that writes `b` and moves right. -/
theorem stepR {M : Machine n 2} {q q' : Fin n} {a b : Fin 2}
    (h : M.transition q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

/-- A cell that writes `b` and moves left. -/
theorem stepL {M : Machine n 2} {q q' : Fin n} {a b : Fin 2}
    (h : M.transition q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

/-- An undefined cell: the machine halts. -/
theorem stepN {M : Machine n 2} {q : Fin n} {a : Fin 2}
    (h : M.transition q a = none) (L R : ListBlank (Fin 2)) :
    step M ⟨q, ⟨a, L, R⟩⟩ = none := by
  simp only [step, h, Option.map_none]

/-! ## Blocks -/

/-- `k` cells holding `a` in front of `L` (nearest first). -/
def rep (a : Fin 2) (k : ℕ) (L : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ListBlank.append (List.replicate k a) L

theorem rep_zero (a : Fin 2) (L : ListBlank (Fin 2)) : rep a 0 L = L := rfl

theorem rep_succ (a : Fin 2) (k : ℕ) (L : ListBlank (Fin 2)) :
    rep a (k + 1) L = (rep a k L).cons a :=
  rfl

theorem rep_succ' (a : Fin 2) (k : ℕ) (L : ListBlank (Fin 2)) :
    rep a (k + 1) L = rep a k (L.cons a) := by
  rw [rep, List.replicate_succ', ListBlank.append_assoc]
  rfl

theorem rep_add (a : Fin 2) (j k : ℕ) (L : ListBlank (Fin 2)) :
    rep a (j + k) L = rep a j (rep a k L) := by
  rw [rep, List.replicate_add, ListBlank.append_assoc]
  rfl

/-! ## Sweeps and chained runs -/

/-- A state that reads `a`, writes `b` and moves right to itself crosses `k` cells `a`. -/
theorem sweepR {M : Machine n 2} {q : Fin n} {a b : Fin 2}
    (h : ∀ L R, step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons b) R⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨q, Tape.mk' L (rep a k R)⟩ = some ⟨q, Tape.mk' (rep b k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, rep_succ, mk'_cons, h, Option.bind_some, ih, rep_succ']

/-- A state that reads `a`, writes `b` and moves left to itself crosses `k` cells `a`. -/
theorem sweepL {M : Machine n 2} {q : Fin n} {a b : Fin 2}
    (h : ∀ L R, step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q, mkL L (R.cons b)⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨q, mkL (rep a k L) R⟩ = some ⟨q, mkL L (rep b k R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, rep_succ, mkL_cons, h, Option.bind_some, ih, rep_succ']

/-- `c` reaches `c'` in some number of steps of `M`. -/
def Run (M : Machine n 2) (c c' : Cfg n 2) : Prop := ∃ k, nSteps M k c = some c'

theorem Run.refl {M : Machine n 2} (c : Cfg n 2) : Run M c c := ⟨0, rfl⟩

theorem Run.trans {M : Machine n 2} {c c₁ c₂ : Cfg n 2} (h₁ : Run M c c₁) (h₂ : Run M c₁ c₂) :
    Run M c c₂ := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, nSteps_bind_eq h₁ h₂⟩

theorem Run.step {M : Machine n 2} {c c₁ c₂ : Cfg n 2} (h₁ : step M c = some c₁)
    (h₂ : Run M c₁ c₂) : Run M c c₂ :=
  Run.trans ⟨1, step_one h₁⟩ h₂

theorem Run.sweep {M : Machine n 2} {k : ℕ} {c c₁ c₂ : Cfg n 2} (h₁ : nSteps M k c = some c₁)
    (h₂ : Run M c₁ c₂) : Run M c c₂ :=
  Run.trans ⟨k, h₁⟩ h₂

theorem Run.eq {M : Machine n 2} {c c₁ : Cfg n 2} (h : c = c₁) : Run M c c₁ := h ▸ Run.refl c

/-- `c` reaches `c'` in at least one step of `M`. -/
def Run1 (M : Machine n 2) (c c' : Cfg n 2) : Prop := ∃ k, 1 ≤ k ∧ nSteps M k c = some c'

theorem Run1.run {M : Machine n 2} {c c' : Cfg n 2} (h : Run1 M c c') : Run M c c' := by
  obtain ⟨k, _, hk⟩ := h
  exact ⟨k, hk⟩

theorem Run1.of_step {M : Machine n 2} {c c₁ c₂ : Cfg n 2} (h₁ : step M c = some c₁)
    (h₂ : Run M c₁ c₂) : Run1 M c c₂ := by
  obtain ⟨k, hk⟩ := h₂
  exact ⟨k + 1, by omega, nSteps_cons h₁ hk⟩

theorem Run1.trans_run {M : Machine n 2} {c c₁ c₂ : Cfg n 2} (h₁ : Run1 M c c₁)
    (h₂ : Run M c₁ c₂) : Run1 M c c₂ := by
  obtain ⟨k₁, hk, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, by omega, nSteps_bind_eq h₁ h₂⟩

theorem Run.trans_run1 {M : Machine n 2} {c c₁ c₂ : Cfg n 2} (h₁ : Run M c c₁)
    (h₂ : Run1 M c₁ c₂) : Run1 M c c₂ := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, hk, h₂⟩ := h₂
  exact ⟨k₁ + k₂, by omega, nSteps_bind_eq h₁ h₂⟩

/-! ## The core inside a machine -/

/-- Required transitions. Other cells may be chosen by the controller. -/
structure Core (M : Machine n 2) where
  /-- pass start; wrap check -/
  qM : Fin n
  /-- rebuild the counter, erase the marker -/
  qG : Fin n
  /-- scan right, refill the split -/
  qH : Fin n
  /-- take one unit of the dividend, or see its end -/
  qI : Fin n
  /-- scan back, restore the marker -/
  qL : Fin n
  /-- erase back through the counter -/
  qF : Fin n
  /-- erase the counter on a wrap -/
  qB : Fin n
  /-- end of the dividend: scan back, keep the marker at zero -/
  qA : Fin n
  /-- read the counter cell left of the marker: divisible or not -/
  qK : Fin n
  /-- erase the old counter -/
  qN : Fin n
  qC : Fin n
  qO : Fin n
  qX : Fin n
  cO1 : M.transition qO 1 = some (0, .left, qM)
  cC1 : M.transition qC 1 = some (0, .left, qB)
  cX0 : M.transition qX 0 = some (0, .left, qO)
  cK0 : M.transition qK 0 = some (1, .left, qX)
  cM0 : M.transition qM 0 = some (0, .right, qG)
  cM1 : M.transition qM 1 = some (1, .left, qC)
  cG0 : M.transition qG 0 = some (1, .right, qG)
  cG1 : M.transition qG 1 = some (0, .right, qH)
  cH0 : M.transition qH 0 = some (1, .right, qI)
  cH1 : M.transition qH 1 = some (1, .right, qH)
  cI0 : M.transition qI 0 = some (0, .left, qA)
  cI1 : M.transition qI 1 = some (0, .left, qL)
  cL0 : M.transition qL 0 = some (1, .left, qF)
  cL1 : M.transition qL 1 = some (1, .left, qL)
  cF0 : M.transition qF 0 = some (1, .right, qM)
  cF1 : M.transition qF 1 = some (0, .left, qF)
  cB0 : M.transition qB 0 = some (0, .right, qM)
  cB1 : M.transition qB 1 = some (0, .left, qB)
  cA0 : M.transition qA 0 = some (0, .left, qK)
  cA1 : M.transition qA 1 = some (1, .left, qA)
  cK1 : M.transition qK 1 = some (1, .left, qN)
  cN0 : M.transition qN 0 = some (0, .left, qB)
  cN1 : M.transition qN 1 = some (0, .left, qN)

namespace Core

variable {M : Machine n 2} (c : Core M)

/-! ### One step lemma per cell of the core -/

theorem sM0 (L R) : step M ⟨c.qM, ⟨0, L, R⟩⟩ = some ⟨c.qG, Tape.mk' (L.cons 0) R⟩ := stepR c.cM0 L R
theorem sM1 (L R) : step M ⟨c.qM, ⟨1, L, R⟩⟩ = some ⟨c.qC, mkL L (R.cons 1)⟩ := stepL c.cM1 L R
theorem sG0 (L R) : step M ⟨c.qG, ⟨0, L, R⟩⟩ = some ⟨c.qG, Tape.mk' (L.cons 1) R⟩ := stepR c.cG0 L R
theorem sG1 (L R) : step M ⟨c.qG, ⟨1, L, R⟩⟩ = some ⟨c.qH, Tape.mk' (L.cons 0) R⟩ := stepR c.cG1 L R
theorem sH0 (L R) : step M ⟨c.qH, ⟨0, L, R⟩⟩ = some ⟨c.qI, Tape.mk' (L.cons 1) R⟩ := stepR c.cH0 L R
theorem sH1 (L R) : step M ⟨c.qH, ⟨1, L, R⟩⟩ = some ⟨c.qH, Tape.mk' (L.cons 1) R⟩ := stepR c.cH1 L R
theorem sI0 (L R) : step M ⟨c.qI, ⟨0, L, R⟩⟩ = some ⟨c.qA, mkL L (R.cons 0)⟩ := stepL c.cI0 L R
theorem sI1 (L R) : step M ⟨c.qI, ⟨1, L, R⟩⟩ = some ⟨c.qL, mkL L (R.cons 0)⟩ := stepL c.cI1 L R
theorem sL0 (L R) : step M ⟨c.qL, ⟨0, L, R⟩⟩ = some ⟨c.qF, mkL L (R.cons 1)⟩ := stepL c.cL0 L R
theorem sL1 (L R) : step M ⟨c.qL, ⟨1, L, R⟩⟩ = some ⟨c.qL, mkL L (R.cons 1)⟩ := stepL c.cL1 L R
theorem sF0 (L R) : step M ⟨c.qF, ⟨0, L, R⟩⟩ = some ⟨c.qM, Tape.mk' (L.cons 1) R⟩ := stepR c.cF0 L R
theorem sF1 (L R) : step M ⟨c.qF, ⟨1, L, R⟩⟩ = some ⟨c.qF, mkL L (R.cons 0)⟩ := stepL c.cF1 L R
theorem sB0 (L R) : step M ⟨c.qB, ⟨0, L, R⟩⟩ = some ⟨c.qM, Tape.mk' (L.cons 0) R⟩ := stepR c.cB0 L R
theorem sB1 (L R) : step M ⟨c.qB, ⟨1, L, R⟩⟩ = some ⟨c.qB, mkL L (R.cons 0)⟩ := stepL c.cB1 L R
theorem sA0 (L R) : step M ⟨c.qA, ⟨0, L, R⟩⟩ = some ⟨c.qK, mkL L (R.cons 0)⟩ := stepL c.cA0 L R
theorem sA1 (L R) : step M ⟨c.qA, ⟨1, L, R⟩⟩ = some ⟨c.qA, mkL L (R.cons 1)⟩ := stepL c.cA1 L R
theorem sK1 (L R) : step M ⟨c.qK, ⟨1, L, R⟩⟩ = some ⟨c.qN, mkL L (R.cons 1)⟩ := stepL c.cK1 L R
theorem sN0 (L R) : step M ⟨c.qN, ⟨0, L, R⟩⟩ = some ⟨c.qB, mkL L (R.cons 0)⟩ := stepL c.cN0 L R
theorem sN1 (L R) : step M ⟨c.qN, ⟨1, L, R⟩⟩ = some ⟨c.qN, mkL L (R.cons 0)⟩ := stepL c.cN1 L R
theorem sO1 (L R) : step M ⟨c.qO, ⟨1, L, R⟩⟩ = some ⟨c.qM, mkL L (R.cons 0)⟩ := stepL c.cO1 L R
theorem sC1 (L R) : step M ⟨c.qC, ⟨1, L, R⟩⟩ = some ⟨c.qB, mkL L (R.cons 0)⟩ := stepL c.cC1 L R
theorem sK0 (L R) : step M ⟨c.qK, ⟨0, L, R⟩⟩ = some ⟨c.qX, mkL L (R.cons 1)⟩ := stepL c.cK0 L R
theorem sX0 (L R) : step M ⟨c.qX, ⟨0, L, R⟩⟩ = some ⟨c.qO, mkL L (R.cons 0)⟩ := stepL c.cX0 L R

/-! ### The core's seven scans -/

/-- `H` runs right over `k` ones. -/
theorem H_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨c.qH, Tape.mk' L (rep 1 k R)⟩ = some ⟨c.qH, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR c.sH1 k L R

/-- `G` runs right over `k` zeros and fills them. -/
theorem G_zeros (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨c.qG, Tape.mk' L (rep 0 k R)⟩ = some ⟨c.qG, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR c.sG0 k L R

/-- `L` runs left over `k` ones. -/
theorem L_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨c.qL, mkL (rep 1 k L) R⟩ = some ⟨c.qL, mkL L (rep 1 k R)⟩ :=
  sweepL c.sL1 k L R

/-- `A` runs left over `k` ones. -/
theorem A_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨c.qA, mkL (rep 1 k L) R⟩ = some ⟨c.qA, mkL L (rep 1 k R)⟩ :=
  sweepL c.sA1 k L R

/-- `F` runs left over `k` ones and erases them. -/
theorem F_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨c.qF, mkL (rep 1 k L) R⟩ = some ⟨c.qF, mkL L (rep 0 k R)⟩ :=
  sweepL c.sF1 k L R

/-- `B` runs left over `k` ones and erases them. -/
theorem B_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨c.qB, mkL (rep 1 k L) R⟩ = some ⟨c.qB, mkL L (rep 0 k R)⟩ :=
  sweepL c.sB1 k L R

/-- `N` runs left over `k` ones and erases them. -/
theorem N_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨c.qN, mkL (rep 1 k L) R⟩ = some ⟨c.qN, mkL L (rep 0 k R)⟩ :=
  sweepL c.sN1 k L R

/-! ## The test: configurations

The first input is a block of b+3 ones with a zero on each side.
The number tested is b+2. The two outside half-tapes are arbitrary. -/

/-- The counter seen from the marker, nearest cell first: `b` ones, the a-zero, `a` ones, the `0` on
cell `-1`, then `Lc`. -/
def ctr (a b : ℕ) (Lc : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  rep 1 b ((rep 1 a (Lc.cons 0)).cons 0)

/-- Left of the head during a pass, nearest first: `s` ones, the marker `0`, the counter. -/
def passL (a b s : ℕ) (Lc : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  rep 1 s ((ctr a b Lc).cons 0)

/-- Pass configuration: state `I` on the next cell of the dividend. Left of it `s` ones, the marker,
the counter with `a` ones left and `b` ones right of the a-zero (so the divisor is `a + b + 1`);
from the head on, `t` ones and the `0` that ends the block. -/
def passCfg (a b s t : ℕ) (Lc R : ListBlank (Fin 2)) : Cfg n 2 :=
  ⟨c.qI, Tape.mk' (passL a b s Lc) (rep 1 t (R.cons 0))⟩

/-- Round start after erasure, just before the B0 step. -/
def roundCfg (a b t : ℕ) (Lc R : ListBlank (Fin 2)) : Cfg n 2 :=
  ⟨c.qB, ⟨0,Lc,(rep 0 (a+b) (((rep 1 t (R.cons 0)).cons 0).cons 1)).cons 0⟩⟩

/-- Entry via O on the rightmost one, in the unreflected coordinates. -/
def entry (b : ℕ) (Lc R : ListBlank (Fin 2)) : Cfg n 2 :=
  ⟨c.qO, ⟨1,rep 1 (b+2) (Lc.cons 0),R.cons 0⟩⟩

theorem entry_run (b : ℕ) (Lc R : ListBlank (Fin 2)) :
    Run1 M (c.entry b Lc R) (c.roundCfg 0 b 0 Lc R) := by
  unfold entry roundCfg
  refine Run1.of_step (c.sO1 _ _) ?_
  rw [rep_succ 1 (b+1),mkL_cons]
  refine Run.step (c.sM1 _ _) ?_
  rw [rep_succ 1 b,mkL_cons]
  refine Run.step (c.sC1 _ _) ?_
  refine Run.sweep (c.B_ones b _ _) ?_
  rw [mkL_cons,←rep_succ' 0 b,rep_succ 0 b,Nat.zero_add]
  exact Run.eq rfl

theorem rep_zero_cons_zero (a b : ℕ) (X : ListBlank (Fin 2)) :
    rep 0 a ((rep 0 b X).cons 0) = (rep 0 (a + b) X).cons 0 := by
  have h : a + (b + 1) = a + b + 1 := rfl
  rw [← rep_succ 0 b X, ← rep_add 0 a (b + 1) X, h, rep_succ]

/-! ## The test: round setup -/

theorem round_setup (a b t : ℕ) (Lc R : ListBlank (Fin 2)) :
    Run M (c.roundCfg a b t Lc R) (c.passCfg 0 (a + b) 1 t Lc R) := by
  unfold roundCfg passCfg passL ctr
  refine Run.step (c.sB0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (c.sM0 _ _) ?_
  refine Run.sweep (c.G_zeros (a + b) _ _) ?_
  rw [mk'_cons]
  refine Run.step (c.sG1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (c.sH0 _ _) ?_
  exact Run.eq rfl

/-! ## The test: passes

One pass takes one unit of the dividend: `I` erases the cell under the head (the new split), `L`
runs back and restores the marker, `F` erases the ones right of the a-zero and fills the a-zero, `M`
and `G` rebuild them one cell further right and reopen the marker, `H` runs right and refills the
split. So the a-zero moves one cell right. When it stands next to the marker (`b = 0`), `F` fills it
at once, `M` reads the restored marker, `B` wipes the whole counter and the a-zero starts again on
cell `0`. -/

/-- One pass, the a-zero not next to the marker: it moves one cell right. -/
theorem pass_step (a b s t : ℕ) (Lc R : ListBlank (Fin 2)) :
    Run M (c.passCfg a (b + 1) s (t + 1) Lc R) (c.passCfg (a + 1) b (s + 1) t Lc R) := by
  unfold passCfg passL ctr
  rw [rep_succ 1 t, mk'_cons]
  refine Run.step (c.sI1 _ _) ?_
  refine Run.sweep (c.L_ones s _ _) ?_
  rw [mkL_cons]
  refine Run.step (c.sL0 _ _) ?_
  refine Run.sweep (c.F_ones (b + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (c.sF0 _ _) ?_
  rw [rep_succ 0 b, mk'_cons]
  refine Run.step (c.sM0 _ _) ?_
  refine Run.sweep (c.G_zeros b _ _) ?_
  rw [mk'_cons]
  refine Run.step (c.sG1 _ _) ?_
  refine Run.sweep (c.H_ones s _ _) ?_
  rw [mk'_cons]
  refine Run.step (c.sH0 _ _) ?_
  exact Run.eq rfl

/-- One pass, the a-zero next to the marker: the counter wraps, the a-zero is back on cell `0`. -/
theorem pass_wrap (a s t : ℕ) (Lc R : ListBlank (Fin 2)) :
    Run M (c.passCfg a 0 s (t + 1) Lc R) (c.passCfg 0 a (s + 1) t Lc R) := by
  unfold passCfg passL ctr
  rw [rep_succ 1 t, mk'_cons]
  refine Run.step (c.sI1 _ _) ?_
  refine Run.sweep (c.L_ones s _ _) ?_
  rw [mkL_cons]
  refine Run.step (c.sL0 _ _) ?_
  rw [rep_zero 1 ((rep 1 a (Lc.cons 0)).cons 0), mkL_cons]
  refine Run.step (c.sF0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (c.sM1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (c.sC1 _ _) ?_
  refine Run.sweep (c.B_ones a _ _) ?_
  rw [mkL_cons]
  refine Run.step (c.sB0 _ _) ?_
  rw [←rep_succ' 0 a,rep_succ 0 a,mk'_cons]
  refine Run.step (c.sM0 _ _) ?_
  refine Run.sweep (c.G_zeros a _ _) ?_
  rw [mk'_cons]
  refine Run.step (c.sG1 _ _) ?_
  refine Run.sweep (c.H_ones s _ _) ?_
  rw [mk'_cons]
  refine Run.step (c.sH0 _ _) ?_
  exact Run.eq rfl

theorem succ_mod_lt {k e : ℕ} (h : k % e + 1 < e) : (k + 1) % e = k % e + 1 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < e by omega), Nat.mod_eq_of_lt h]

theorem succ_mod_eq {k e : ℕ} (h : k % e + 1 = e) : (k + 1) % e = 0 := by
  rcases Nat.lt_or_ge 1 e with h1 | h1
  · rw [Nat.add_mod, Nat.mod_eq_of_lt h1, h, Nat.mod_self]
  · have he : e = 1 := by omega
    subst he
    exact Nat.mod_one _

/-- `k` passes of the divisor `e + 1`, from a counter with the a-zero on cell `0`: the a-zero is
then on cell `k % (e + 1)`, the head `k` cells further right. -/
theorem passes (e s : ℕ) (Lc R : ListBlank (Fin 2)) (k : ℕ) : ∀ t,
    Run M (c.passCfg 0 e s (t + k) Lc R)
      (c.passCfg (k % (e + 1)) (e - k % (e + 1)) (s + k) t Lc R) := by
  induction k with
  | zero =>
    intro t
    exact Run.eq (by simp)
  | succ k ih =>
    intro t
    have ht : t + (k + 1) = t + 1 + k := by omega
    rw [ht]
    refine Run.trans (ih (t + 1)) ?_
    have hlt : k % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    rcases Nat.lt_or_ge (k % (e + 1)) e with h | h
    · have hb : e - k % (e + 1) = (e - k % (e + 1) - 1) + 1 := by omega
      have hm : (k + 1) % (e + 1) = k % (e + 1) + 1 := succ_mod_lt (by omega)
      have e1 : e - (k % (e + 1) + 1) = e - k % (e + 1) - 1 := by omega
      rw [hm, e1, hb]
      exact c.pass_step (k % (e + 1)) (e - k % (e + 1) - 1) (s + k) t Lc R
    · have he : k % (e + 1) = e := by omega
      have hm : (k + 1) % (e + 1) = 0 := succ_mod_eq (by omega)
      rw [hm, he, Nat.sub_self, Nat.sub_zero]
      exact c.pass_wrap e (s + k) t Lc R

/-! ## The test: end check and the full round

A0 leaves the marker zero. On K1 the N scan starts immediately.
On K0 the a-zero will be filled, leaving the marker as the only hole. -/

def exitCfg (a s : ℕ) (Lc R : ListBlank (Fin 2)) : Cfg n 2 :=
  ⟨c.qK, ⟨0, rep 1 a (Lc.cons 0), (rep 1 s (R.cons 0)).cons 0⟩⟩

/-- End check, the a-zero next to the marker: `K` reads it. -/
theorem end_exit (a s : ℕ) (Lc R : ListBlank (Fin 2)) :
    Run M (c.passCfg a 0 s 0 Lc R) (c.exitCfg a s Lc R) := by
  unfold passCfg passL ctr exitCfg
  rw [rep_zero 1 (R.cons 0), mk'_cons]
  refine Run.step (c.sI0 _ _) ?_
  refine Run.sweep (c.A_ones s _ _) ?_
  rw [mkL_cons]
  refine Run.step (c.sA0 _ _) ?_
  rw [rep_zero 1 ((rep 1 a (Lc.cons 0)).cons 0), mkL_cons]
  exact Run.eq rfl

theorem end_next (a b s : ℕ) (Lc R : ListBlank (Fin 2)) :
    Run M (c.passCfg a (b + 1) s 0 Lc R) (c.roundCfg a b s Lc R) := by
  unfold roundCfg passCfg passL ctr
  rw [rep_zero 1 (R.cons 0), mk'_cons]
  refine Run.step (c.sI0 _ _) ?_
  refine Run.sweep (c.A_ones s _ _) ?_
  rw [mkL_cons]
  refine Run.step (c.sA0 _ _) ?_
  rw [rep_succ 1 b ((rep 1 a (Lc.cons 0)).cons 0), mkL_cons]
  refine Run.step (c.sK1 _ _) ?_
  refine Run.sweep (c.N_ones b _ _) ?_
  rw [mkL_cons]
  refine Run.step (c.sN0 _ _) ?_
  refine Run.sweep (c.B_ones a _ _) ?_
  rw [mkL_cons,rep_zero_cons_zero]
  exact Run.eq rfl

/-- A full round of the divisor `a + b + 1`, on a block of `a + b + t + 2` ones, when the a-zero
ends next to the marker: the test exits with the hole on cell `a + b`. -/
theorem round_exit (a b t : ℕ) (Lc R : ListBlank (Fin 2)) (h : t % (a + b + 1) = a + b) :
    Run M (c.roundCfg a b t Lc R) (c.exitCfg (a + b) (t + 1) Lc R) := by
  refine Run.trans (c.round_setup a b t Lc R) ?_
  have hp := c.passes (a + b) 1 Lc R t 0
  rw [Nat.zero_add, h, Nat.sub_self, Nat.add_comm 1 t] at hp
  exact Run.trans hp (c.end_exit (a + b) (t + 1) Lc R)

/-- A full round of the divisor `a + b + 1` when the a-zero does not end next to the marker: the
round start of the divisor `a + b`, one cell further left, the same block. -/
theorem round_next (a b t : ℕ) (Lc R : ListBlank (Fin 2)) (h : t % (a + b + 1) < a + b) :
    Run M (c.roundCfg a b t Lc R)
      (c.roundCfg (t % (a + b + 1)) (a + b - t % (a + b + 1) - 1) (t + 1) Lc R) := by
  refine Run.trans (c.round_setup a b t Lc R) ?_
  have hp := c.passes (a + b) 1 Lc R t 0
  have hb : a + b - t % (a + b + 1) = (a + b - t % (a + b + 1) - 1) + 1 := by omega
  rw [Nat.zero_add, hb, Nat.add_comm 1 t] at hp
  exact Run.trans hp (c.end_next _ _ _ Lc R)

end Core

/-! ## The arithmetic of a round

In the round of the divisor `e + 1` the block has `e + t + 2` ones, `t` of them right of the split
when the round starts, and the round makes `t` passes. -/

/-- The divisor `e + 1` divides the block of `e + t + 2` ones iff after `t` passes the a-zero stands
next to the marker (on cell `e`). -/
theorem dvd_iff_mod (e t : ℕ) : (e + 1) ∣ (e + t + 2) ↔ t % (e + 1) = e := by
  have h1 : e + t + 2 = (t + 1) + (e + 1) := by omega
  rw [h1, Nat.dvd_add_self_right]
  have hlt : t % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  constructor
  · intro h
    have h0 : (t + 1) % (e + 1) = 0 := Nat.mod_eq_zero_of_dvd h
    rcases Nat.lt_or_ge (t % (e + 1)) e with hl | hl
    · have hm : (t + 1) % (e + 1) = t % (e + 1) + 1 := Core.succ_mod_lt (by omega)
      omega
    · omega
  · intro h
    exact Nat.dvd_of_mod_eq_zero (Core.succ_mod_eq (by omega))

/-- If the divisor `e + 1` does not divide, the a-zero ends left of cell `e`. -/
theorem mod_lt_of_not_dvd (e t : ℕ) (h : ¬ (e + 1) ∣ (e + t + 2)) : t % (e + 1) < e := by
  have hlt : t % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  have hne : t % (e + 1) ≠ e := fun h' => h ((dvd_iff_mod e t).2 h')
  omega

namespace Core

variable {M : Machine n 2} (c : Core M)

/-! ## The test as a whole

The rounds run down from the entry divisor. Each round either exits (its divisor divides) or hands
to the round of the divisor one lower, on the same block; the divisor `1` always divides, so the
test ends. -/

/-- The rounds from the divisor `e + 1` down. From a round start of the divisor `e + 1` (whatever
the old counter holds) on a block of `e + t + 2` ones, the test exits with the hole on cell `j`,
where `j + 1` is the largest divisor of `e + t + 2` that is at most `e + 1`. -/
theorem rounds (e : ℕ) : ∀ (a b t : ℕ) (Lc R : ListBlank (Fin 2)), a + b = e →
    ∃ j, j ≤ e ∧ (j + 1) ∣ (e + t + 2) ∧ (∀ i, j < i → i ≤ e → ¬ (i + 1) ∣ (e + t + 2)) ∧
      Run M (c.roundCfg a b t Lc R) (c.exitCfg j (e + t + 1 - j) Lc R) := by
  induction e with
  | zero =>
    intro a b t Lc R hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    refine ⟨0, Nat.le_refl 0, Nat.one_dvd _, fun i h1 h2 => absurd h1 (by omega), ?_⟩
    have h := c.round_exit 0 0 t Lc R (Nat.mod_one t)
    have hs : 0 + t + 1 - 0 = t + 1 := by omega
    rw [hs]
    exact h
  | succ e ih =>
    intro a b t Lc R hab
    by_cases hd : (e + 1 + 1) ∣ (e + 1 + t + 2)
    · have hmod : t % (a + b + 1) = a + b := by
        rw [hab]
        exact (dvd_iff_mod (e + 1) t).1 hd
      have h := c.round_exit a b t Lc R hmod
      rw [hab] at h
      refine ⟨e + 1, Nat.le_refl _, hd, fun i h1 h2 => absurd h1 (by omega), ?_⟩
      have hs : e + 1 + t + 1 - (e + 1) = t + 1 := by omega
      rw [hs]
      exact h
    · have hlt : t % (a + b + 1) < a + b := by
        rw [hab]
        exact mod_lt_of_not_dvd (e + 1) t hd
      have h := c.round_next a b t Lc R hlt
      rw [hab] at h hlt
      obtain ⟨j, hj, hjd, hmax, hrun⟩ :=
        ih (t % (e + 1 + 1)) (e + 1 - t % (e + 1 + 1) - 1) (t + 1) Lc R (by omega)
      have hm : e + (t + 1) + 2 = e + 1 + t + 2 := by omega
      have hs : e + (t + 1) + 1 - j = e + 1 + t + 1 - j := by omega
      rw [hm] at hjd hmax
      rw [hs] at hrun
      refine ⟨j, by omega, hjd, ?_, Run.trans h hrun⟩
      intro i h1 h2
      rcases Nat.lt_or_ge i (e + 1) with h3 | h3
      · exact hmax i h1 (by omega)
      · have hi : i = e + 1 := by omega
        subst hi
        exact hd

theorem test (b : ℕ) (Lc R : ListBlank (Fin 2)) :
    ∃ j, j ≤ b ∧ (j + 1) ∣ (b + 2) ∧ (∀ i, j < i → i ≤ b → ¬ (i + 1) ∣ (b + 2)) ∧
      Run M (c.roundCfg 0 b 0 Lc R) (c.exitCfg j (b + 1 - j) Lc R) := by
  obtain ⟨j, hj, hjd, hmax, hrun⟩ := c.rounds b 0 b 0 Lc R (Nat.zero_add b)
  exact ⟨j, hj, hjd, hmax, hrun⟩

theorem test_prime (b : ℕ) (hp : (b + 2).Prime) (Lc R : ListBlank (Fin 2)) :
    Run M (c.roundCfg 0 b 0 Lc R) (c.exitCfg 0 (b + 1) Lc R) := by
  obtain ⟨j, hj, hjd, -, hrun⟩ := c.test b Lc R
  have h1 : j + 1 = 1 ∨ j + 1 = b + 2 := (Nat.dvd_prime hp).1 hjd
  have hj0 : j = 0 := by omega
  subst hj0
  exact hrun

theorem test_composite (b : ℕ) (hc : ¬ (b + 2).Prime) (Lc R : ListBlank (Fin 2)) :
    ∃ j s, j + s = b ∧ Run M (c.roundCfg 0 b 0 Lc R) (c.exitCfg (j + 1) s Lc R) := by
  obtain ⟨j, hj, hjd, hmax, hrun⟩ := c.test b Lc R
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · exfalso
    apply hc
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun k hk hkd => ?_⟩
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · have hk0 : k ≠ 0 := by
        rintro rfl
        have := Nat.eq_zero_of_zero_dvd hkd
        omega
      omega
    · exfalso
      have hk1 : k - 1 + 1 = k := by omega
      exact hmax (k - 1) (by omega) (by omega) (by rw [hk1]; exact hkd)
  · obtain ⟨j1, rfl⟩ : ∃ j1, j = j1 + 1 := ⟨j - 1, by omega⟩
    have hs : b + 1 - (j1 + 1) = b - j1 := by omega
    rw [hs] at hrun
    exact ⟨j1, b - j1, by omega, hrun⟩


def atX (j s : ℕ) (Lc R : ListBlank (Fin 2)) : Cfg n 2 :=
  ⟨c.qX, mkL (rep 1 j (Lc.cons 0)) (((rep 1 s (R.cons 0)).cons 0).cons 1)⟩

theorem toX (j s : ℕ) (Lc R : ListBlank (Fin 2)) :
    Run M (c.exitCfg j s Lc R) (c.atX j s Lc R) :=
  ⟨1,step_one (c.sK0 _ _)⟩

theorem fast (b : ℕ) (Lc R : ListBlank (Fin 2)) :
    ∃ j, j ≤ b ∧ (j+1) ∣ (b+2) ∧ (∀ i, j < i → i ≤ b → ¬ (i+1) ∣ (b+2)) ∧
      Run1 M (c.entry b Lc R) (c.atX j (b+1-j) Lc R) := by
  obtain ⟨j,hj,hd,hm,run⟩ := c.test b Lc R
  exact ⟨j,hj,hd,hm,(c.entry_run b Lc R).trans_run (run.trans (c.toX ..))⟩

theorem prime (b : ℕ) (hp : (b+2).Prime) (Lc R : ListBlank (Fin 2)) :
    Run1 M (c.entry b Lc R)
      ⟨c.qO,mkL Lc ((((rep 1 (b+1) (R.cons 0)).cons 0).cons 1).cons 0)⟩ := by
  refine (c.entry_run b Lc R).trans_run ((c.test_prime b hp Lc R).trans ?_)
  refine (c.toX ..).trans ?_
  unfold atX
  rw [rep_zero,mkL_cons]
  exact ⟨1,step_one (c.sX0 _ _)⟩

theorem composite (b : ℕ) (hc : ¬(b+2).Prime) (Lc R : ListBlank (Fin 2)) :
    ∃ j s, j+s=b ∧ Run1 M (c.entry b Lc R) (c.atX (j+1) s Lc R) := by
  obtain ⟨j,s,he,run⟩ := c.test_composite b hc Lc R
  exact ⟨j,s,he,(c.entry_run b Lc R).trans_run (run.trans (c.toX ..))⟩

#print axioms fast
#print axioms prime
#print axioms composite
end Core
end FastCore

/-! ## FastChain -/

/-!
Two successive trial divisions before reflection. The input parameters
are p = a + 2 and q = b + 2. On a composite the surviving suffix contains
at least two ones. This follows from the proper divisor, not just a count
of cells in the final block.
-/
namespace FastCore.Core
open Turing

variable {n : ℕ} {M : Machine n 2} (c : Core M)

/-- The first block behind its separator after a prime test. -/
def Rprime (a : ℕ) : ListBlank (Fin 2) :=
  ((rep 1 (a+1) (B0.cons 0)).cons 0).cons 1

theorem leftPrime (a b : ℕ) (hp : (a+2).Prime) :
    Run1 M (c.entry a (rep 1 (b+3) (B0.cons 0)) B0)
      (c.entry b B0 (Rprime a)) := by
  have h := c.prime a hp (rep 1 (b+3) (B0.cons 0)) B0
  rw [rep_succ 1 (b+2),mkL_cons] at h
  exact h

theorem bothPrime (a b : ℕ) (hp : (a+2).Prime) (hq : (b+2).Prime) :
    Run1 M (c.entry a (rep 1 (b+3) (B0.cons 0)) B0)
      ⟨c.qO,mkL B0 ((((rep 1 (b+1) ((Rprime a).cons 0)).cons 0).cons 1).cons 0)⟩ :=
  (c.leftPrime a b hp).trans_run (c.prime b hq B0 (Rprime a)).run

/-- At the composite exit the divisor is j+2. Its largest possible value is
    half of b+2, leaving at least j+2 ones on the other side of the hole. -/
theorem compositeDivisor (b : ℕ) (hc : ¬(b+2).Prime) (Lc R : ListBlank (Fin 2)) :
    ∃ j s, j+s=b ∧ j+2 ≤ s ∧ (j+2) ∣ (b+2) ∧
      Run1 M (c.entry b Lc R) (c.atX (j+1) s Lc R) := by
  obtain ⟨i,hi,hd,hmax,r⟩ := c.fast b Lc R
  have pos : 0 < i := by
    by_contra h
    apply hc
    rw [Nat.prime_def_lt]
    refine ⟨by omega,fun k hk hkd => ?_⟩
    have kn : k ≠ 0 := by
      rintro rfl
      have := Nat.eq_zero_of_zero_dvd hkd
      omega
    by_contra ne
    apply hmax (k-1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  have le : (j+2)*2 ≤ b+2 := by
    obtain ⟨m,hm⟩ := hd
    have hm2 : 2 ≤ m := by
      by_contra h
      interval_cases m <;> simp at hm
      omega
    have := Nat.mul_le_mul_left (j+2) hm2
    exact le_trans this hm.ge
  exact ⟨j,b+1-(j+1),by omega,by omega,hd,r⟩

theorem rightComposite (a b : ℕ) (hp : (a+2).Prime) (hc : ¬(b+2).Prime) :
    ∃ j s, j+s=b ∧ 2 ≤ s ∧
      Run1 M (c.entry a (rep 1 (b+3) (B0.cons 0)) B0)
        (c.atX (j+1) s B0 (Rprime a)) := by
  obtain ⟨j,s,e,l,_,r⟩ := c.compositeDivisor b hc B0 (Rprime a)
  exact ⟨j,s,e,by omega,(c.leftPrime a b hp).trans_run r.run⟩

theorem leftComposite (a b : ℕ) (hc : ¬(a+2).Prime) :
    ∃ j s, j+s=a ∧ 2 ≤ s ∧
      Run1 M (c.entry a (rep 1 (b+3) (B0.cons 0)) B0)
        (c.atX (j+1) s (rep 1 (b+3) (B0.cons 0)) B0) := by
  obtain ⟨j,s,e,l,_,r⟩ := c.compositeDivisor a hc (rep 1 (b+3) (B0.cons 0)) B0
  exact ⟨j,s,e,by omega,r⟩

#print axioms leftPrime
#print axioms bothPrime
#print axioms compositeDivisor
#print axioms rightComposite
#print axioms leftComposite
end FastCore.Core

/-! ## TapeBridge -/

/-! Reflect FastCore's two-symbol, head-relative tape. A positive coordinate in
GoldbachPartial denotes a cell on the **left** of FastCore's tape. -/
namespace GoldbachPartial.TapeBridge
open Turing (ListBlank Dir)

variable {k : ℕ}

def digit (b : Bool) : Fin 2 := if b then 1 else 0
def readBit (a : Fin 2) : Bool := decide (a = 1)

@[simp] theorem read_digit (b : Bool) : readBit (digit b) = b := by cases b <;> rfl

def flipDir (right : Bool) : Dir := if right then .left else .right

def reflect (M : Machine k) : FastCore.Machine k 2 where
  transition q a :=
    (if readBit a then (M q).2 else (M q).1).map fun (b,d,r) => (digit b, flipDir d, r)

def bits (t : Turing.Tape (Fin 2)) (i : ℤ) : Bool := readBit (t.nth (-i))
def cfg (c : FastCore.Cfg k 2) : Config k := (c.q, bits c.tape)

@[simp] theorem bits_zero (t : Turing.Tape (Fin 2)) : bits t 0 = readBit t.head := rfl

theorem bits_move (t : Turing.Tape (Fin 2)) (b d : Bool) (i : ℤ) :
    bits ((t.write (digit b)).move (flipDir d)) i =
      let j := i + if d then 1 else -1
      if j = 0 then b else bits t j := by
  cases d
  · simp only [bits,flipDir,Bool.false_eq_true,↓reduceIte,Turing.Tape.move_right_nth,
      Turing.Tape.write_nth]
    simp only [show -i + 1 = -(i + -1) by omega, neg_eq_zero]
    split <;> simp
  · simp only [bits,flipDir,↓reduceIte,Turing.Tape.move_left_nth,Turing.Tape.write_nth]
    simp only [show -i - 1 = -(i + 1) by omega, neg_eq_zero]
    split <;> simp

theorem step_cfg (M : Machine k) (c : FastCore.Cfg k 2) :
    (FastCore.step (reflect M) c).map cfg = step M (cfg c) := by
  simp only [FastCore.step, reflect]
  change _ = (if readBit c.tape.head then (M c.q).2 else (M c.q).1).map
    (fun (b,d,q) => (q, fun i : ℤ =>
      let j := i + if d then 1 else -1
      if j = 0 then b else bits c.tape j))
  cases h : (if readBit c.tape.head then (M c.q).2 else (M c.q).1) with
  | none => rfl
  | some a =>
    rcases a with ⟨b,d,q⟩
    apply congrArg some
    apply Prod.ext
    · rfl
    funext i
    exact bits_move c.tape b d i

theorem run_cfg (M : Machine k) (c : FastCore.Cfg k 2) (n : ℕ) :
    run M (cfg c) n = (FastCore.nSteps (reflect M) n c).map cfg := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run M (cfg c) n).bind (step M) = _
    rw [ih, FastCore.nSteps_add]
    cases FastCore.nSteps (reflect M) n c with
    | none => rfl
    | some u =>
      change step M (cfg u) = (FastCore.nSteps (reflect M) 1 u).map cfg
      rw [FastCore.nSteps_succ, ← step_cfg]
      cases FastCore.step (reflect M) u <;> rfl

variable {M : Machine k} {c d : FastCore.Cfg k 2} {n : ℕ}

theorem of_nSteps (h : FastCore.nSteps (reflect M) n c = some d) :
    run M (cfg c) n = some (cfg d) := by rw [run_cfg,h]; rfl

theorem of_Run1 (h : FastCore.Run1 (reflect M) c d) : reaches M (cfg c) (cfg d) := by
  obtain ⟨j,hj,e⟩ := h
  exact ⟨j,hj,of_nSteps e⟩

#print axioms run_cfg
#print axioms of_Run1
end GoldbachPartial.TapeBridge

/-! ## TapeView -/

/-! Arithmetic ports of the reflected trial division. The equalities below
describe the whole tape, not just the cells visited during the test. -/
namespace GoldbachPartial.TapeBridge
open Turing (ListBlank)
open FastCore (mkL rep B0)
open FastCore.Core (Rprime)

variable {k : ℕ} {N : FastCore.Machine k 2}

def lit (L : ListBlank (Fin 2)) (n : ℕ) : Prop := L.nth n = 1

theorem lit_B0 (n : ℕ) : ¬ lit B0 n := by
  induction n with
  | zero => change (0 : Fin 2) ≠ 1; decide
  | succ n ih => exact ih

theorem lit_zero (L : ListBlank (Fin 2)) (n : ℕ) :
    lit (L.cons 0) n ↔ 0 < n ∧ lit L (n-1) := by
  cases n <;> simp [lit, ListBlank.nth_succ]

theorem lit_one (L : ListBlank (Fin 2)) (n : ℕ) :
    lit (L.cons 1) n ↔ n = 0 ∨ lit L (n-1) := by
  cases n <;> simp [lit, ListBlank.nth_succ]

theorem lit_rep (L : ListBlank (Fin 2)) (m n : ℕ) :
    lit (rep 1 m L) n ↔ n < m ∨ lit L (n-m) := by
  induction m generalizing n with
  | zero => simp [FastCore.rep_zero]
  | succ m ih =>
    cases n with
    | zero => simp [FastCore.rep_succ, lit_one]
    | succ n => simp [FastCore.rep_succ, lit_one, ih]

theorem lit_mkL_nat (L R : ListBlank (Fin 2)) (n : ℕ) :
    bits (mkL L R) (n : ℤ) = true ↔ lit L n := by
  simp only [bits,readBit,decide_eq_true_eq,lit]
  cases n with
  | zero => exact (ListBlank.nth_zero L).symm ▸ Iff.rfl
  | succ n => rw [ListBlank.nth_succ]; rfl

theorem lit_mkL_neg (L R : ListBlank (Fin 2)) (n : ℕ) :
    bits (mkL L R) (Int.negSucc n) = true ↔ lit R n := by
  simp only [bits,readBit,decide_eq_true_eq,lit]
  rfl

private theorem coord (i : ℤ) :
    (∃ n : ℕ, i = (n : ℤ)) ∨ (∃ n, i = Int.negSucc n) := by
  cases i with
  | ofNat n => exact Or.inl ⟨n,rfl⟩
  | negSucc n => exact Or.inr ⟨n,rfl⟩

theorem cfg_pair (c : FastCore.Core N) (a b : ℕ) :
    cfg (c.entry a (rep 1 (b+3) (B0.cons 0)) B0) = pair c.qO (a+2) (b+2) := by
  have h : c.entry a (rep 1 (b+3) (B0.cons 0)) B0 =
      ⟨c.qO,mkL ((rep 1 (a+2) ((rep 1 (b+3) (B0.cons 0)).cons 0)).cons 1)
        (B0.cons 0)⟩ := by rw [FastCore.mkL_cons]; rfl
  rw [h]
  apply Prod.ext
  · rfl
  funext i
  rw [Bool.eq_iff_iff]
  rcases coord i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · simp only [cfg, lit_mkL_nat, pair, lit_one, lit_zero, lit_rep, lit_B0, decide_eq_true_eq]
    simp only [and_false, or_false]
    omega
  · simp only [cfg, lit_mkL_neg, pair, lit_zero, lit_B0, decide_eq_true_eq]
    simp only [and_false, false_iff]
    omega

/-- Both blocks passed. The head is two positions past the last one. -/
def exit (state : Fin k) (p q : ℕ) : Config k :=
  (state, fun i =>
    let z := i + ((p : ℤ) + q + 4)
    decide (0 ≤ z ∧ z ≤ (p : ℤ) + q + 2 ∧ z ≠ (p : ℤ) - 1 ∧
      z ≠ (p : ℤ) + 1 ∧ z ≠ (p : ℤ) + q + 1))

/-- The left block passed and the right block has a proper divisor. -/
def port (state : Fin k) (p q h : ℕ) : Config k :=
  (state, fun i =>
    let z := i + (h : ℤ)
    decide (0 ≤ z ∧ z ≤ (p : ℤ) + q + 2 ∧ z ≠ (p : ℤ) - 1 ∧
      z ≠ (p : ℤ) + 1 ∧ z ≠ (h : ℤ) - 2))

/-- A left-block divisor was found before starting the second trial. -/
def leftPort (state : Fin k) (p q h : ℕ) : Config k :=
  (state, fun i =>
    let z := i + (h : ℤ)
    decide (0 ≤ z ∧ z ≤ (p : ℤ) + q + 2 ∧ z ≠ (p : ℤ) + 1 ∧ z ≠ (h : ℤ) - 2))

set_option maxHeartbeats 1200000

theorem cfg_exit (qO : Fin k) (a b : ℕ) :
    cfg ⟨qO,mkL B0 ((((rep 1 (b+1) ((Rprime a).cons 0)).cons 0).cons 1).cons 0)⟩ =
      exit qO (a+2) (b+2) := by
  apply Prod.ext
  · rfl
  funext i
  rw [Bool.eq_iff_iff]
  rcases coord i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · simp only [cfg, exit, lit_mkL_nat, lit_B0, decide_eq_true_eq]
    simp only [false_iff]
    omega
  · simp only [cfg, exit, Rprime, lit_mkL_neg, lit_zero, lit_one, lit_rep,
      lit_B0, decide_eq_true_eq]
    simp only [and_false, or_false]
    omega

theorem cfg_right (c : FastCore.Core N) (a b j s : ℕ) (hj : j+s=b) :
    cfg (c.atX (j+1) s B0 (Rprime a)) = port c.qX (a+2) (b+2) (a+2+s+4) := by
  apply Prod.ext
  · rfl
  funext i
  rw [Bool.eq_iff_iff]
  rcases coord i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · simp only [cfg, FastCore.Core.atX, port, lit_mkL_nat, lit_rep, lit_zero, lit_B0,
      decide_eq_true_eq]
    simp only [and_false, or_false]
    omega
  · simp only [cfg, FastCore.Core.atX, port, Rprime, lit_mkL_neg, lit_zero, lit_one, lit_rep,
      lit_B0, decide_eq_true_eq]
    simp only [and_false, or_false]
    omega

theorem cfg_left (c : FastCore.Core N) (a b j s : ℕ) (hj : j+s=a) :
    cfg (c.atX (j+1) s (rep 1 (b+3) (B0.cons 0)) B0) =
      leftPort c.qX (a+2) (b+2) (s+2) := by
  apply Prod.ext
  · rfl
  funext i
  rw [Bool.eq_iff_iff]
  rcases coord i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · simp only [cfg, FastCore.Core.atX, leftPort, lit_mkL_nat, lit_rep, lit_zero, lit_B0,
      decide_eq_true_eq]
    simp only [and_false, or_false]
    omega
  · simp only [cfg, FastCore.Core.atX, leftPort, lit_mkL_neg, lit_zero, lit_one, lit_rep,
      lit_B0, decide_eq_true_eq]
    simp only [and_false, or_false]
    omega

variable {M : Machine k} (c : FastCore.Core (reflect M))

theorem reaches_both (a b : ℕ) (hp : (a+2).Prime) (hq : (b+2).Prime) :
    reaches M (pair c.qO (a+2) (b+2)) (exit c.qO (a+2) (b+2)) := by
  have r := of_Run1 (c.bothPrime a b hp hq)
  rw [cfg_pair, cfg_exit] at r
  exact r

theorem reaches_right (a b : ℕ) (hp : (a+2).Prime) (hc : ¬(b+2).Prime) :
    ∃ h, a+2+6 ≤ h ∧ h ≤ a+2+(b+2)+2 ∧
      reaches M (pair c.qO (a+2) (b+2)) (port c.qX (a+2) (b+2) h) := by
  obtain ⟨j,s,eq,hs,r⟩ := c.rightComposite a b hp hc
  have g := of_Run1 r
  rw [cfg_pair, cfg_right c a b j s eq] at g
  exact ⟨_,by omega,by omega,g⟩

theorem reaches_left (a b : ℕ) (hc : ¬(a+2).Prime) :
    ∃ h, 4 ≤ h ∧ h ≤ a+2 ∧
      reaches M (pair c.qO (a+2) (b+2)) (leftPort c.qX (a+2) (b+2) h) := by
  obtain ⟨j,s,eq,hs,r⟩ := c.leftComposite a b hc
  have g := of_Run1 r
  rw [cfg_pair, cfg_left c a b j s eq] at g
  exact ⟨_,by omega,by omega,g⟩

#print axioms reaches_both
#print axioms reaches_right
#print axioms reaches_left
end GoldbachPartial.TapeBridge

/-! ## Sixteen -/

/-! Sixteen states. This file proves the initialization, the full boundary,
and the arithmetic-exit controller. No claim that the composite path works. -/
namespace GoldbachPartial.Sixteen
def T : Machine 16 := ![
  (some (true, false, 8), some (true, false, 0)), -- H 1LI1LH
  (some (false, true, 10), some (true, true, 1)), -- A 0RK1RA
  (some (false, false, 12), some (false, true, 2)), -- B 0LM0RB
  (none, some (false, true, 2)), -- C ---0RB
  (some (true, false, 15), some (true, false, 4)), -- D 1LX1LD
  (some (true, false, 9), some (true, false, 5)), -- E 1LJ1LE
  (some (true, false, 12), some (false, true, 6)), -- F 1LM0RF
  (some (true, false, 7), some (false, false, 0)), -- G 1LG0LH
  (some (false, true, 1), some (false, true, 11)), -- I 0RA0RL
  (some (true, false, 4), some (true, false, 9)), -- J 1LD1LJ
  (some (true, true, 15), some (true, true, 13)), -- K 1RX1RN
  (some (true, true, 6), some (true, true, 11)), -- L 1RF1RL
  (some (false, false, 7), some (true, true, 3)), -- M 0LG1RC
  (some (false, true, 2), some (false, true, 13)), -- N 0RB0RN
  (some (false, false, 9), some (false, true, 12)), -- O 0LJ0RM
  (some (false, true, 14), some (false, false, 5))] -- X 0RO0LE

theorem boundary (q : ℕ) : run T (pair 14 1 q) 2 = some (output 3 (q + 1)) :=
  two_step (m := 12) rfl rfl q

theorem halt (n : ℕ) : step T (output 3 n) = none := output_halt rfl n

def emptyTape : Tape 16 := ⟨0, [], false, []⟩
def initTape : Tape 16 := ⟨14, [false], true, [true,true,false,true,true,true,false]⟩

theorem boot : run T (blank 0) 15 = some (pair 14 2 2) := by
  have he : view emptyTape = blank 0 := by
    apply bounded_view <;> try decide +kernel
    intro i _
    rfl
  have hi : view initTape = pair 14 2 2 := by
    apply bounded_view <;> try decide +kernel
    intro i h
    apply decide_eq_false
    omega
  rw [← he, ← hi]
  apply iterate_sound
  decide +kernel

abbrev Bits := ℤ → Bool
def atHead (s : Fin 16) (h : ℤ) (w : Bits) : Config 16 :=
  (s, fun i => w (i+h))
def put (w : Bits) (h : ℤ) (b : Bool) : Bits :=
  fun i => if i = h then b else w i

variable {s u : Fin 16} {h : ℤ} {w : Bits} {b r d : Bool}
  {c : Config 16} {t : ℕ}

theorem tick (prev : run T c t = some (atHead s h w))
    (read : w h = b)
    (cell : (if b then (T s).2 else (T s).1) = some (r,d,u)) :
    run T c (t+1) = some (atHead u (h + if d then 1 else -1) (put w h r)) := by
  change (run T c t).bind (step T) = _
  rw [prev]
  simp only [Option.bind_some, step, atHead, zero_add, read, cell, Option.map_some]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  simp only [put]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem tickKeep (prev : run T c t = some (atHead s h w))
    (read : w h = b)
    (cell : (if b then (T s).2 else (T s).1) = some (b,d,u)) :
    run T c (t+1) = some (atHead u (h + if d then 1 else -1) w) := by
  have e : put w h b = w := by
    funext i
    unfold put
    split
    · subst i; exact read.symm
    · rfl
  rw [← e] -- rewrite only the goal
  exact tick prev read cell

theorem sweep (prev : run T c t = some (atHead s h w))
    (cell : (T s).2 = some (true,false,s)) (n : ℕ)
    (read : ∀ i, h - n < i → i ≤ h → w i = true) :
    run T c (t+n) = some (atHead s (h-n) w) := by
  induction n with
  | zero => simpa using prev
  | succ n ih =>
    have b := ih (by intro i hi hi'; exact read i (by omega) hi')
    have z := tickKeep (u := s) (d := false) b (read _ (by omega) (by omega)) cell
    rw [show h - (↑(n+1) : ℤ) = h - n + (-1) by omega]
    exact z

/- Holes at p−1 and e−1, old separator p+1, e=p+q+2. -/
def holes (p q : ℕ) : Bits := fun i =>
  decide (0 ≤ i ∧ i ≤ (p : ℤ) + q + 2 ∧ i ≠ (p : ℤ) - 1 ∧
    i ≠ (p : ℤ) + 1 ∧ i ≠ (p : ℤ) + q + 1)
def exitCfg (p q : ℕ) : Config 16 := atHead 14 ((p : ℤ)+q+4) (holes p q)

set_option maxHeartbeats 1500000 in
theorem controller (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    run T (exitCfg p q) (p+q+7) = some (pair 14 (p+q) 2) := by
  have a : run T (exitCfg p q) 0 = some (atHead 14 ((p : ℤ)+q+4) (holes p q)) := rfl
  have b := tickKeep (b:=false) (d:=false) (u:=9) a
    (by apply decide_eq_false; omega) rfl
  have c := tick (b:=false) (r:=true) (d:=false) (u:=4) b
    (by apply decide_eq_false; omega) rfl
  have d := tickKeep (b:=true) (d:=false) (u:=4) c
    (by simp [put, holes]; omega) rfl
  have e := tick (b:=false) (r:=true) (d:=false) (u:=15) d
    (by simp [put, holes]; omega) rfl
  have f := tick (b:=true) (r:=false) (d:=false) (u:=5) e
    (by simp [put, holes]; omega) rfl
  have g := sweep f rfl (q-2)
    (by intro i hi hi'; simp only [Bool.false_eq_true, ↓reduceIte] at hi hi'; simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | (simp; omega))
  have j := tick (b:=false) (r:=true) (d:=false) (u:=9) g
    (by simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | (simp; omega)) rfl
  have l := tickKeep (b:=true) (d:=false) (u:=9) j
    (by simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | (simp; omega)) rfl
  have m := tick (b:=false) (r:=true) (d:=false) (u:=4) l
    (by simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | (simp; omega)) rfl
  have n := sweep m rfl (p-1)
    (by intro i hi hi'; simp only [Bool.false_eq_true, ↓reduceIte] at hi hi'; simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | (simp; omega))
  have v := tick (b:=false) (r:=true) (d:=false) (u:=15) n
    (by simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | (simp; omega)) rfl
  have z := tickKeep (b:=false) (d:=true) (u:=14) v
    (by simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | (simp; omega)) rfl
  rw [show p+q+7 = 5+(q-2)+1+1+1+(p-1)+1+1 by omega, z]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  simp only [atHead, put, holes, pair, Bool.false_eq_true, ↓reduceIte]
  rw [Bool.eq_iff_iff]
  split_ifs <;> simp only [decide_eq_true_eq, true_iff, false_iff] <;> omega

theorem merge_of_exit {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hit : run T (pair 14 p q) n = some (exitCfg p q)) :
    run T (pair 14 p q) (n+(p+q+7)) = some (pair 14 (p+q) 2) := by
  rw [run_add, hit]
  exact controller p q hp hq

#print axioms boot
#print axioms boundary
#print axioms halt
#print axioms controller
#print axioms merge_of_exit
end GoldbachPartial.Sixteen

/-! ## Restoring -/

/-! Eighteen states. This file proves the initialization, the full boundary,
and the arithmetic-exit controller. No claim that the composite path works. -/
namespace GoldbachPartial.Restoring
def T : Machine 18 := ![
  (some (true, false, 8), some (true, false, 0)), -- H 1LI1LH
  (some (false, true, 10), some (true, true, 1)), -- A 0RK1RA
  (some (false, false, 12), some (false, true, 2)), -- B 0LM0RB
  (none, some (false, true, 2)), -- C ---0RB
  (some (true, false, 15), some (true, false, 4)), -- D 1LX1LD
  (some (true, false, 9), some (true, false, 5)), -- E 1LJ1LE
  (some (true, false, 12), some (false, true, 6)), -- F 1LM0RF
  (some (true, false, 7), some (false, false, 0)), -- G 1LG0LH
  (some (false, true, 1), some (false, true, 11)), -- I 0RA0RL
  (some (true, false, 4), some (true, false, 16)), -- J 1LD1LY
  (some (true, true, 15), some (true, true, 13)), -- K 1RX1RN
  (some (true, true, 6), some (true, true, 11)), -- L 1RF1RL
  (some (false, false, 7), some (true, true, 3)), -- M 0LG1RC
  (some (false, true, 2), some (false, true, 13)), -- N 0RB0RN
  (some (false, false, 9), some (false, true, 12)), -- O 0LJ0RM
  (some (false, true, 14), some (false, false, 5)), -- X 0RO0LE
  (some (false, false, 17), some (true, true, 16)), -- Y 0LQ1RY
  (some (false, true, 15), some (false, true, 5))] -- Q 0RX0RE

theorem boundary (q : ℕ) : run T (pair 14 1 q) 2 = some (output 3 (q + 1)) :=
  two_step (m := 12) rfl rfl q

theorem halt (n : ℕ) : step T (output 3 n) = none := output_halt rfl n

def emptyTape : Tape 18 := ⟨0, [], false, []⟩
def initTape : Tape 18 := ⟨14, [false], true, [true,true,false,true,true,true,false]⟩

theorem boot : run T (blank 0) 15 = some (pair 14 2 2) := by
  have he : view emptyTape = blank 0 := by
    apply bounded_view <;> try decide +kernel
    intro i _
    rfl
  have hi : view initTape = pair 14 2 2 := by
    apply bounded_view <;> try decide +kernel
    intro i h
    apply decide_eq_false
    omega
  rw [← he, ← hi]
  apply iterate_sound
  decide +kernel

abbrev Bits := ℤ → Bool
def atHead (s : Fin 18) (h : ℤ) (w : Bits) : Config 18 :=
  (s, fun i => w (i+h))
def put (w : Bits) (h : ℤ) (b : Bool) : Bits :=
  fun i => if i = h then b else w i

variable {s u : Fin 18} {h : ℤ} {w : Bits} {b r d : Bool}
  {c : Config 18} {t : ℕ}

theorem tick (prev : run T c t = some (atHead s h w))
    (read : w h = b)
    (cell : (if b then (T s).2 else (T s).1) = some (r,d,u)) :
    run T c (t+1) = some (atHead u (h + if d then 1 else -1) (put w h r)) := by
  change (run T c t).bind (step T) = _
  rw [prev]
  simp only [Option.bind_some, step, atHead, zero_add, read, cell, Option.map_some]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  simp only [put]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem tickKeep (prev : run T c t = some (atHead s h w))
    (read : w h = b)
    (cell : (if b then (T s).2 else (T s).1) = some (b,d,u)) :
    run T c (t+1) = some (atHead u (h + if d then 1 else -1) w) := by
  have e : put w h b = w := by
    funext i
    unfold put
    split
    · subst i; exact read.symm
    · rfl
  rw [← e] -- rewrite only the goal
  exact tick prev read cell

theorem sweep (prev : run T c t = some (atHead s h w))
    (cell : (T s).2 = some (true,false,s)) (n : ℕ)
    (read : ∀ i, h - n < i → i ≤ h → w i = true) :
    run T c (t+n) = some (atHead s (h-n) w) := by
  induction n with
  | zero => simpa using prev
  | succ n ih =>
    have b := ih (by intro i hi hi'; exact read i (by omega) hi')
    have z := tickKeep (u := s) (d := false) b (read _ (by omega) (by omega)) cell
    rw [show h - (↑(n+1) : ℤ) = h - n + (-1) by omega]
    exact z

/- Holes at p−1 and e−1, old separator p+1, e=p+q+2. -/
def holes (p q : ℕ) : Bits := fun i =>
  decide (0 ≤ i ∧ i ≤ (p : ℤ) + q + 2 ∧ i ≠ (p : ℤ) - 1 ∧
    i ≠ (p : ℤ) + 1 ∧ i ≠ (p : ℤ) + q + 1)
def exitCfg (p q : ℕ) : Config 18 := atHead 14 ((p : ℤ)+q+4) (holes p q)

set_option maxHeartbeats 3200000 in
theorem controller (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    run T (exitCfg p q) (p+q+9) = some (pair 14 (p+q) 2) := by
  have a : run T (exitCfg p q) 0 = some (atHead 14 ((p : ℤ)+q+4) (holes p q)) := rfl
  have b := tickKeep (b:=false) (d:=false) (u:=9) a
    (by apply decide_eq_false; omega) rfl
  have c := tick (b:=false) (r:=true) (d:=false) (u:=4) b
    (by apply decide_eq_false; omega) rfl
  have d := tickKeep (b:=true) (d:=false) (u:=4) c
    (by simp [put, holes]; omega) rfl
  have e := tick (b:=false) (r:=true) (d:=false) (u:=15) d
    (by simp [put, holes]; omega) rfl
  have f := tick (b:=true) (r:=false) (d:=false) (u:=5) e
    (by simp [put, holes]; omega) rfl
  have g := sweep f rfl (q-2)
    (by intro i hi hi'; simp only [Bool.false_eq_true, ↓reduceIte] at hi hi'; simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | (simp; omega))
  have j := tick (b:=false) (r:=true) (d:=false) (u:=9) g
    (by simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | (simp; omega)) rfl
  have l := tickKeep (b:=true) (d:=false) (u:=16) j
    (by simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | (simp; omega)) rfl
  have y := tickKeep (b:=false) (d:=false) (u:=17) l
    (by simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | (simp; omega)) rfl
  have z := tick (b:=true) (r:=false) (d:=true) (u:=5) y
    (by simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | (simp; omega)) rfl
  have z' := tick (b:=false) (r:=true) (d:=false) (u:=9) z
    (by simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | (simp; omega)) rfl
  have m := tick (b:=false) (r:=true) (d:=false) (u:=4) z'
    (by simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | simp) rfl
  have n := sweep m rfl (p-2)
    (by intro i hi hi'; simp only [Bool.false_eq_true, ↓reduceIte] at hi hi'; simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | (simp; omega))
  have v := tick (b:=false) (r:=true) (d:=false) (u:=15) n
    (by simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | (simp; omega)) rfl
  have zz := tickKeep (b:=false) (d:=true) (u:=14) v
    (by simp only [put, holes, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | omega | (simp; omega)) rfl
  rw [show p+q+9 = 5+(q-2)+1+1+1+1+1+1+(p-2)+1+1 by omega, zz]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  simp only [atHead, put, holes, pair, Bool.false_eq_true, ↓reduceIte]
  rw [Bool.eq_iff_iff]
  split_ifs <;> simp only [decide_eq_true_eq, true_iff, false_iff] <;> omega

theorem merge_of_exit {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hit : run T (pair 14 p q) n = some (exitCfg p q)) :
    run T (pair 14 p q) (n+(p+q+9)) = some (pair 14 (p+q) 2) := by
  rw [run_add, hit]
  exact controller p q hp hq

theorem hop (prev : run T c t = some (atHead s h w))
    (read : w h = b)
    (cell : (if b then (T s).2 else (T s).1) = some (r,d,u))
    {x : ℤ} {v : Bits} (location : h + (if d then 1 else -1) = x)
    (write : ∀ i, (if i = h then r else w i) = v i) :
    run T c (t+1) = some (atHead u x v) := by
  have z := tick prev read cell
  rw [location, show put w h r = v from funext write] at z
  exact z
/- The complete write phase for any prime left parameter and composite
right parameter. The port assumptions are purely geometric. -/
def rightHoles (p q h : ℕ) : Bits := fun i =>
  decide (0 ≤ i ∧ i ≤ (p : ℤ) + q + 2 ∧ i ≠ (p : ℤ) - 1 ∧
    i ≠ (p : ℤ) + 1 ∧ i ≠ (h : ℤ) - 2)
def readyBits (p q : ℕ) : Bits := fun i =>
  decide (0 ≤ i ∧ i ≤ (p : ℤ) + q + 2 ∧ i ≠ (p : ℤ))
def port (p q h : ℕ) : Config 18 := atHead 15 h (rightHoles p q h)
def turnaround (p q : ℕ) : Config 18 := atHead 16 ((p : ℤ) - 3) (readyBits p q)

set_option maxHeartbeats 2000000 in
theorem restore (p q h : ℕ) (hp : 2 ≤ p) (lo : p + 6 ≤ h) (hi : h ≤ p+q+2) :
    run T (port p q h) (h-p+13) = some (turnaround p q) := by
  let c := port p q h
  let a := rightHoles p q h
  let b : Bits := fun i => decide (0 ≤ i ∧ i ≤ (p : ℤ) + q + 2 ∧ i ≠ (p : ℤ)-1 ∧ i ≠ (p : ℤ)+1 ∧ i ≠ (h : ℤ)-2 ∧ i ≠ (h : ℤ))
  let d : Bits := fun i => decide (0 ≤ i ∧ i ≤ (p : ℤ) + q + 2 ∧ i ≠ (p : ℤ)-1 ∧ i ≠ (p : ℤ)+1 ∧ i ≠ (h : ℤ))
  let e : Bits := fun i => decide (0 ≤ i ∧ i ≤ (p : ℤ) + q + 2 ∧ i ≠ (p : ℤ)-1 ∧ i ≠ (p : ℤ)+1 ∧ i ≠ (h : ℤ) ∧ i ≠ (h : ℤ)-1)
  let f : Bits := fun i => decide (0 ≤ i ∧ i ≤ (p : ℤ) + q + 2 ∧ i ≠ (p : ℤ)-1 ∧ i ≠ (p : ℤ)+1 ∧ i ≠ (h : ℤ)-1)
  let g : Bits := fun i => decide (0 ≤ i ∧ i ≤ (p : ℤ) + q + 2 ∧ i ≠ (p : ℤ)-1 ∧ i ≠ (p : ℤ)+1)
  let k : Bits := fun i => decide (0 ≤ i ∧ i ≤ (p : ℤ) + q + 2 ∧ i ≠ (p : ℤ)-1)
  let l : Bits := fun i => decide (0 ≤ i ∧ i ≤ (p : ℤ) + q + 2 ∧ i ≠ (p : ℤ)-1 ∧ i ≠ (p : ℤ))
  let m : Bits := fun i => decide (0 ≤ i ∧ i ≤ (p : ℤ) + q + 2 ∧ i ≠ (p : ℤ))
  have z0 : run T c 0 = some (atHead 15 h a) := rfl
  have z1 : run T c (0 + 1) = some (atHead 5 ((h:ℤ)-1) b) := by
    refine hop z0 (b := true) (r := false) (d := false) ?_ rfl (by change (h:ℤ) + (-1) = ((h:ℤ)-1); omega) ?_
    · apply decide_eq_true; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [a, rightHoles, b]; split_ifs <;> simp only [decide_eq_true_eq, false_iff] <;> omega
  have z2 : run T c (0 + 1 + 1) = some (atHead 5 ((h:ℤ)-2) b) := by
    refine hop z1 (b := true) (r := true) (d := false) ?_ rfl (by change ((h:ℤ)-1) + (-1) = ((h:ℤ)-2); omega) ?_
    · apply decide_eq_true; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [b]; split_ifs <;> simp only [decide_eq_true_eq, true_iff]; omega
  have z3 : run T c (0 + 1 + 1 + 1) = some (atHead 9 ((h:ℤ)-3) d) := by
    refine hop z2 (b := false) (r := true) (d := false) ?_ rfl (by change ((h:ℤ)-2) + (-1) = ((h:ℤ)-3); omega) ?_
    · apply decide_eq_false; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [b, d]; split_ifs <;> simp only [decide_eq_true_eq, true_iff] <;> omega
  have z4 : run T c (0 + 1 + 1 + 1 + 1) = some (atHead 16 ((h:ℤ)-4) d) := by
    refine hop z3 (b := true) (r := true) (d := false) ?_ rfl (by change ((h:ℤ)-3) + (-1) = ((h:ℤ)-4); omega) ?_
    · apply decide_eq_true; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [d]; split_ifs <;> simp only [decide_eq_true_eq, true_iff]; omega
  have z5 : run T c (0 + 1 + 1 + 1 + 1 + 1) = some (atHead 16 ((h:ℤ)-3) d) := by
    refine hop z4 (b := true) (r := true) (d := true) ?_ rfl (by change ((h:ℤ)-4) + 1 = ((h:ℤ)-3); omega) ?_
    · apply decide_eq_true; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [d]; split_ifs <;> simp only [decide_eq_true_eq, true_iff]; omega
  have z6 : run T c (0 + 1 + 1 + 1 + 1 + 1 + 1) = some (atHead 16 ((h:ℤ)-2) d) := by
    refine hop z5 (b := true) (r := true) (d := true) ?_ rfl (by change ((h:ℤ)-3) + 1 = ((h:ℤ)-2); omega) ?_
    · apply decide_eq_true; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [d]; split_ifs <;> simp only [decide_eq_true_eq, true_iff]; omega
  have z7 : run T c (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (atHead 16 ((h:ℤ)-1) d) := by
    refine hop z6 (b := true) (r := true) (d := true) ?_ rfl (by change ((h:ℤ)-2) + 1 = ((h:ℤ)-1); omega) ?_
    · apply decide_eq_true; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [d]; split_ifs <;> simp only [decide_eq_true_eq, true_iff]; omega
  have z8 : run T c (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (atHead 16 ((h:ℤ)) d) := by
    refine hop z7 (b := true) (r := true) (d := true) ?_ rfl (by change ((h:ℤ)-1) + 1 = ((h:ℤ)); omega) ?_
    · apply decide_eq_true; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [d]; split_ifs <;> simp only [decide_eq_true_eq, true_iff]; omega
  have z9 : run T c (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (atHead 17 ((h:ℤ)-1) d) := by
    refine hop z8 (b := false) (r := false) (d := false) ?_ rfl (by change ((h:ℤ)) + (-1) = ((h:ℤ)-1); omega) ?_
    · apply decide_eq_false; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [d]; split_ifs <;> simp only [decide_eq_true_eq, false_iff]; omega
  have z10 : run T c (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (atHead 5 ((h:ℤ)) e) := by
    refine hop z9 (b := true) (r := false) (d := true) ?_ rfl (by change ((h:ℤ)-1) + 1 = ((h:ℤ)); omega) ?_
    · apply decide_eq_true; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [d, e]; split_ifs <;> simp only [decide_eq_true_eq, false_iff] <;> omega
  have z11 : run T c (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (atHead 9 ((h:ℤ)-1) f) := by
    refine hop z10 (b := false) (r := true) (d := false) ?_ rfl (by change ((h:ℤ)) + (-1) = ((h:ℤ)-1); omega) ?_
    · apply decide_eq_false; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [e, f]; split_ifs <;> simp only [decide_eq_true_eq, true_iff] <;> omega
  have z12 : run T c (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (atHead 4 ((h:ℤ)-2) g) := by
    refine hop z11 (b := false) (r := true) (d := false) ?_ rfl (by change ((h:ℤ)-1) + (-1) = ((h:ℤ)-2); omega) ?_
    · apply decide_eq_false; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [f, g]; split_ifs <;> simp only [decide_eq_true_eq, true_iff] <;> omega
  have z13 : run T c (12 + (h-p-3)) = some (atHead 4 ((p:ℤ)+1) g) := by
    have s := sweep z12 rfl (h-p-3) (by intro i u v; simp [g]; omega)
    rw [show (h:ℤ) - 2 - ↑(h-p-3) = (p:ℤ)+1 by omega] at s
    exact s
  have z14 : run T c (12 + (h-p-3) + 1) = some (atHead 15 ((p:ℤ)) k) := by
    refine hop z13 (b := false) (r := true) (d := false) ?_ rfl (by change ((p:ℤ)+1) + (-1) = ((p:ℤ)); omega) ?_
    · apply decide_eq_false; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [g, k]; split_ifs <;> simp only [decide_eq_true_eq, true_iff] <;> omega
  have z15 : run T c (12 + (h-p-3) + 1 + 1) = some (atHead 5 ((p:ℤ)-1) l) := by
    refine hop z14 (b := true) (r := false) (d := false) ?_ rfl (by change ((p:ℤ)) + (-1) = ((p:ℤ)-1); omega) ?_
    · apply decide_eq_true; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [k, l]; split_ifs <;> simp only [decide_eq_true_eq, false_iff] <;> omega
  have z16 : run T c (12 + (h-p-3) + 1 + 1 + 1) = some (atHead 9 ((p:ℤ)-2) m) := by
    refine hop z15 (b := false) (r := true) (d := false) ?_ rfl (by change ((p:ℤ)-1) + (-1) = ((p:ℤ)-2); omega) ?_
    · apply decide_eq_false; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [l, m]; split_ifs <;> simp only [decide_eq_true_eq, true_iff] <;> omega
  have z17 : run T c (12 + (h-p-3) + 1 + 1 + 1 + 1) = some (atHead 16 ((p:ℤ)-3) m) := by
    refine hop z16 (b := true) (r := true) (d := false) ?_ rfl (by change ((p:ℤ)-2) + (-1) = ((p:ℤ)-3); omega) ?_
    · apply decide_eq_true; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [m]; split_ifs <;> simp only [decide_eq_true_eq, true_iff]; omega
  rw [show h-p+13 = 12 + (h-p-3) + 1 + 1 + 1 + 1 by omega]
  exact z17

theorem right_two (q h : ℕ) (lo : 8 ≤ h) (hi : h ≤ 2+q+2) :
    run T (port 2 q h) (h+14) = some (pair 14 1 (q+1)) := by
  have a : run T (port 2 q h) (h-2+13) =
      some (atHead 16 (-1) (readyBits 2 q)) := restore 2 q h (by decide) lo hi
  have b := tickKeep (b:=false) (d:=false) (u:=17) a (by exact decide_eq_false (fun e => by have u := e.1; norm_num at u)) rfl
  have d := tickKeep (b:=false) (d:=true) (u:=15) b (by exact decide_eq_false (fun e => by have u := e.1; norm_num at u)) rfl
  have e := tickKeep (b:=false) (d:=true) (u:=14) d (by exact decide_eq_false (fun e => by have u := e.1; norm_num at u)) rfl
  rw [show h+14 = h-2+13+1+1+1 by omega, e]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  simp only [atHead, readyBits, pair, Bool.false_eq_true, ↓reduceIte, decide_eq_decide]
  omega

#print axioms restore
#print axioms right_two
#print axioms boot
#print axioms boundary
#print axioms halt
#print axioms controller
#print axioms merge_of_exit
end GoldbachPartial.Restoring

/-! ## Composite -/

/-! Complementary eighteen-state machine. Both composite cases only. -/
namespace GoldbachPartial.Composite
def T : Machine 18 := ![
  (some (true, false, 8), some (true, false, 0)), -- H 1LI1LH
  (some (false, true, 10), some (true, true, 1)), -- A 0RK1RA
  (some (false, false, 12), some (false, true, 2)), -- B 0LM0RB
  (none, some (false, true, 2)), -- C ---0RB
  (some (true, false, 5), some (true, false, 4)), -- D 1LE1LD
  (some (false, false, 15), some (true, false, 5)), -- E 0LX1LE
  (some (true, false, 12), some (false, true, 6)), -- F 1LM0RF
  (some (true, false, 7), some (false, false, 0)), -- G 1LG0LH
  (some (false, true, 1), some (false, true, 11)), -- I 0RA0RL
  (some (true, false, 16), some (true, true, 9)), -- J 1LY1RJ
  (some (true, true, 15), some (true, true, 13)), -- K 1RX1RN
  (some (true, true, 6), some (true, true, 11)), -- L 1RF1RL
  (some (false, false, 7), some (true, true, 3)), -- M 0LG1RC
  (some (false, true, 2), some (false, true, 13)), -- N 0RB0RN
  (some (false, true, 9), some (false, true, 12)), -- O 0RJ0RM
  (some (false, true, 14), some (true, false, 4)), -- X 0RO1LD
  (some (false, false, 17), some (false, false, 17)), -- Y 0LQ0LQ
  (some (false, true, 14), some (true, false, 17))] -- Q 0RO1LQ

theorem boundary (q : ℕ) : run T (pair 14 1 q) 2 = some (output 3 (q + 1)) :=
  two_step (m := 12) rfl rfl q

theorem halt (n : ℕ) : step T (output 3 n) = none := output_halt rfl n

abbrev Bits := ℤ → Bool
def atHead (s : Fin 18) (h : ℤ) (w : Bits) : Config 18 :=
  (s, fun i => w (i+h))
def put (w : Bits) (h : ℤ) (b : Bool) : Bits :=
  fun i => if i = h then b else w i

variable {s u : Fin 18} {h : ℤ} {w : Bits} {b r d : Bool}
  {c : Config 18} {t : ℕ}

theorem tick (prev : run T c t = some (atHead s h w))
    (read : w h = b)
    (cell : (if b then (T s).2 else (T s).1) = some (r,d,u)) :
    run T c (t+1) = some (atHead u (h + if d then 1 else -1) (put w h r)) := by
  change (run T c t).bind (step T) = _
  rw [prev]
  simp only [Option.bind_some, step, atHead, zero_add, read, cell, Option.map_some]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  simp only [put]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem tickKeep (prev : run T c t = some (atHead s h w))
    (read : w h = b)
    (cell : (if b then (T s).2 else (T s).1) = some (b,d,u)) :
    run T c (t+1) = some (atHead u (h + if d then 1 else -1) w) := by
  have e : put w h b = w := by
    funext i
    unfold put
    split
    · subst i; exact read.symm
    · rfl
  rw [← e] -- rewrite only the goal
  exact tick prev read cell

theorem sweep (prev : run T c t = some (atHead s h w))
    (cell : (T s).2 = some (true,false,s)) (n : ℕ)
    (read : ∀ i, h - n < i → i ≤ h → w i = true) :
    run T c (t+n) = some (atHead s (h-n) w) := by
  induction n with
  | zero => simpa using prev
  | succ n ih =>
    have b := ih (by intro i hi hi'; exact read i (by omega) hi')
    have z := tickKeep (u := s) (d := false) b (read _ (by omega) (by omega)) cell
    rw [show h - (↑(n+1) : ℤ) = h - n + (-1) by omega]
    exact z

theorem sweepR (prev : run T c t = some (atHead s h w))
    (cell : (T s).2 = some (true,true,s)) (n : ℕ)
    (read : ∀ i, h ≤ i → i < h + n → w i = true) :
    run T c (t+n) = some (atHead s (h+n) w) := by
  induction n with
  | zero => simpa using prev
  | succ n ih =>
    have b := ih (by intro i hi hi'; exact read i hi (by omega))
    have z := tickKeep (u := s) (d := true) b (read _ (by omega) (by omega)) cell
    rw [show h + (↑(n+1) : ℤ) = h + n + 1 by omega]
    exact z

theorem hop (prev : run T c t = some (atHead s h w))
    (read : w h = b)
    (cell : (if b then (T s).2 else (T s).1) = some (r,d,u))
    {x : ℤ} {v : Bits} (location : h + (if d then 1 else -1) = x)
    (write : ∀ i, (if i = h then r else w i) = v i) :
    run T c (t+1) = some (atHead u x v) := by
  have z := tick prev read cell
  rw [location, show put w h r = v from funext write] at z
  exact z

def clean (p q : ℕ) : Bits := fun i => decide
  (0 ≤ i ∧ i ≤ (p:ℤ)+q+2 ∧ i ≠ (p:ℤ)+1)
def leftPort (p q h : ℕ) : Config 18 := atHead 15 h fun i => decide
  (0 ≤ i ∧ i ≤ (p:ℤ)+q+2 ∧ i ≠ (p:ℤ)+1 ∧ i ≠ (h:ℤ)-2)
def rightPort (p q h : ℕ) : Config 18 := atHead 15 h fun i => decide
  (0 ≤ i ∧ i ≤ (p:ℤ)+q+2 ∧ i ≠ (p:ℤ)-1 ∧ i ≠ (p:ℤ)+1 ∧ i ≠ (h:ℤ)-2)

/- After all holes have been restored, scan to the left, turn back and
move the separator one cell. The length of the final left run is p. -/
theorem finish {p q v : ℕ} (hp : 2 ≤ p) (hv : v ≤ p)
    (prev : run T c t = some (atHead 5 v (clean p q))) :
    reaches T c (pair 14 (p-1) (q+1)) := by
  have e := sweep prev rfl (v+1) (by intro i h₁ h₂; apply decide_eq_true; omega)
  rw [show (v:ℤ) - ↑(v+1) = -1 by omega] at e
  have x := tickKeep (b:=false) (d:=false) (u:=15) e (by apply decide_eq_false; omega) rfl
  have o := tickKeep (b:=false) (d:=true) (u:=14) x (by apply decide_eq_false; norm_num) rfl
  have j : run T c (t+(v+1)+1+1+1) = some (atHead 9 0 (clean p q)) :=
    tickKeep (b:=false) (d:=true) (u:=9) o (by apply decide_eq_false; norm_num) rfl
  have r := sweepR j rfl (p+1) (by intro i h₁ h₂; apply decide_eq_true; omega)
  let f : Bits := fun i => decide (0 ≤ i ∧ i ≤ (p:ℤ)+q+2)
  let g : Bits := fun i => decide (0 ≤ i ∧ i ≤ (p:ℤ)+q+2 ∧ i ≠ (p:ℤ))
  have y : run T c (t+(v+1)+1+1+1+(p+1)+1) = some (atHead 16 p f) := by
    refine hop r (b:=false) (r:=true) (d:=false) ?_ rfl (by simp) ?_
    · apply decide_eq_false; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [clean, f]
      split_ifs <;> simp only [decide_eq_true_eq, true_iff] <;> omega
  have w : run T c (t+(v+1)+1+1+1+(p+1)+1+1) = some (atHead 17 ((p:ℤ)-1) g) := by
    refine hop y (b:=true) (r:=false) (d:=false) ?_ rfl rfl ?_
    · apply decide_eq_true; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [f,g]
      split_ifs <;> simp only [decide_eq_true_eq, false_iff] <;> omega
  have z := sweep w rfl p (by intro i h₁ h₂; apply decide_eq_true; omega)
  rw [show (p:ℤ)-1-p = -1 by omega] at z
  have h := tickKeep (b:=false) (d:=true) (u:=14) z (by apply decide_eq_false; omega) rfl
  refine ⟨t+(v+1)+1+1+1+(p+1)+1+1+p+1, Nat.zero_lt_succ _, ?_⟩
  refine h.trans ?_
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  simp only [atHead,g,pair,decide_eq_decide,↓reduceIte]
  omega

theorem left (p q h : ℕ) (lo : 4 ≤ h) (hi : h ≤ p) :
    reaches T (leftPort p q h) (pair 14 (p-1) (q+1)) := by
  let v : Bits := fun i => decide (0 ≤ i ∧ i ≤ (p:ℤ)+q+2 ∧ i ≠ (p:ℤ)+1 ∧ i ≠ (h:ℤ)-2)
  have a : run T (leftPort p q h) 0 = some (atHead 15 h v) := rfl
  have b := tickKeep (b:=true) (d:=false) (u:=4) a (by apply decide_eq_true; omega) rfl
  have d : run T (leftPort p q h) 2 = some (atHead 4 ((h:ℤ)-2) v) := by
    have k := tickKeep (b:=true) (d:=false) (u:=4) b (by apply decide_eq_true; simp; omega) rfl
    rw [show (h:ℤ)-2 = ((h:ℤ) + -1) + -1 by omega]
    exact k
  apply finish (t:=3) (v:=h-3) (by omega) (by omega)
  refine hop d (b:=false) (r:=true) (d:=false) ?_ rfl (by simp; omega) ?_
  · apply decide_eq_false; omega
  · intro i; rw [Bool.eq_iff_iff]; simp only [v,clean]
    split_ifs <;> simp only [decide_eq_true_eq, true_iff] <;> omega

theorem right (p q h : ℕ) (hp : 2 ≤ p) (lo : p+6 ≤ h) (hi : h ≤ p+q+2) :
    reaches T (rightPort p q h) (pair 14 (p-1) (q+1)) := by
  let v : Bits := fun i => decide
    (0 ≤ i ∧ i ≤ (p:ℤ)+q+2 ∧ i ≠ (p:ℤ)-1 ∧ i ≠ (p:ℤ)+1 ∧ i ≠ (h:ℤ)-2)
  let u : Bits := fun i => decide
    (0 ≤ i ∧ i ≤ (p:ℤ)+q+2 ∧ i ≠ (p:ℤ)-1 ∧ i ≠ (p:ℤ)+1)
  have a : run T (rightPort p q h) 0 = some (atHead 15 h v) := rfl
  have b := tickKeep (b:=true) (d:=false) (u:=4) a (by apply decide_eq_true; omega) rfl
  have d : run T (rightPort p q h) 2 = some (atHead 4 ((h:ℤ)-2) v) := by
    have k := tickKeep (b:=true) (d:=false) (u:=4) b (by apply decide_eq_true; simp; omega) rfl
    rw [show (h:ℤ)-2 = ((h:ℤ) + -1) + -1 by omega]
    exact k
  have e : run T (rightPort p q h) 3 = some (atHead 5 ((h:ℤ)-3) u) := by
    refine hop d (b:=false) (r:=true) (d:=false) ?_ rfl (by simp; omega) ?_
    · apply decide_eq_false; omega
    · intro i; rw [Bool.eq_iff_iff]; simp only [u,v]
      split_ifs <;> simp only [decide_eq_true_eq, true_iff] <;> omega
  have g := sweep e rfl (h-p-4) (by intro i h₁ h₂; apply decide_eq_true; omega)
  rw [show (h:ℤ)-3-↑(h-p-4) = (p:ℤ)+1 by omega] at g
  have x := tickKeep (b:=false) (d:=false) (u:=15) g (by apply decide_eq_false; omega) rfl
  have k := tickKeep (b:=true) (d:=false) (u:=4) x (by apply decide_eq_true; simp; omega) rfl
  apply finish (t:=3+(h-p-4)+1+1+1) (v:=p-2) hp (by omega)
  refine hop k (b:=false) (r:=true) (d:=false) ?_ rfl (by simp; omega) ?_
  · apply decide_eq_false; simp; omega
  · intro i; rw [Bool.eq_iff_iff]; simp only [u, clean, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp only [decide_eq_true_eq, true_iff] <;> omega

#print axioms finish
#print axioms left
#print axioms right
end GoldbachPartial.Composite

/-! ## PortCheck -/

/-! Conversion at the concrete endpoints uses only definitional equality. -/
namespace GoldbachPartial.TapeBridge
example (p q : ℕ) : exit 14 p q = Sixteen.exitCfg p q := rfl
example (p q : ℕ) : exit 14 p q = Restoring.exitCfg p q := rfl
example (p q h : ℕ) : port 15 p q h = Restoring.port p q h := rfl
example (p q h : ℕ) : port 15 p q h = Composite.rightPort p q h := rfl
example (p q h : ℕ) : leftPort 15 p q h = Composite.leftPort p q h := rfl
end GoldbachPartial.TapeBridge

/-! ## Tables -/

/-! Three partial witnesses for the same configuration convention.
The table in each theorem is explicit. No composition across machines. -/
namespace GoldbachPartial.Tables
open TapeBridge

def coreS : FastCore.Core (reflect Sixteen.T) where
  qM := 12
  qG := 7
  qH := 0
  qI := 8
  qL := 11
  qF := 6
  qB := 2
  qA := 1
  qK := 10
  qN := 13
  qC := 3
  qO := 14
  qX := 15
  cO1 := rfl
  cC1 := rfl
  cX0 := rfl
  cK0 := rfl
  cM0 := rfl
  cM1 := rfl
  cG0 := rfl
  cG1 := rfl
  cH0 := rfl
  cH1 := rfl
  cI0 := rfl
  cI1 := rfl
  cL0 := rfl
  cL1 := rfl
  cF0 := rfl
  cF1 := rfl
  cB0 := rfl
  cB1 := rfl
  cA0 := rfl
  cA1 := rfl
  cK1 := rfl
  cN0 := rfl
  cN1 := rfl

def coreU : FastCore.Core (reflect Restoring.T) where
  qM := 12
  qG := 7
  qH := 0
  qI := 8
  qL := 11
  qF := 6
  qB := 2
  qA := 1
  qK := 10
  qN := 13
  qC := 3
  qO := 14
  qX := 15
  cO1 := rfl
  cC1 := rfl
  cX0 := rfl
  cK0 := rfl
  cM0 := rfl
  cM1 := rfl
  cG0 := rfl
  cG1 := rfl
  cH0 := rfl
  cH1 := rfl
  cI0 := rfl
  cI1 := rfl
  cL0 := rfl
  cL1 := rfl
  cF0 := rfl
  cF1 := rfl
  cB0 := rfl
  cB1 := rfl
  cA0 := rfl
  cA1 := rfl
  cK1 := rfl
  cN0 := rfl
  cN1 := rfl

def coreV : FastCore.Core (reflect Composite.T) where
  qM := 12
  qG := 7
  qH := 0
  qI := 8
  qL := 11
  qF := 6
  qB := 2
  qA := 1
  qK := 10
  qN := 13
  qC := 3
  qO := 14
  qX := 15
  cO1 := rfl
  cC1 := rfl
  cX0 := rfl
  cK0 := rfl
  cM0 := rfl
  cM1 := rfl
  cG0 := rfl
  cG1 := rfl
  cH0 := rfl
  cH1 := rfl
  cI0 := rfl
  cI1 := rfl
  cL0 := rfl
  cL1 := rfl
  cF0 := rfl
  cF1 := rfl
  cB0 := rfl
  cB1 := rfl
  cA0 := rfl
  cA1 := rfl
  cK1 := rfl
  cN0 := rfl
  cN1 := rfl

theorem prime16 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    reaches Sixteen.T (pair 14 p q) (pair 14 (p+q) 2) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq.two_le
  have h : reaches Sixteen.T (pair 14 (a+2) (b+2)) (Sixteen.exitCfg (a+2) (b+2)) :=
    reaches_both coreS a b hp hq
  exact h.trans ⟨_, by omega, Sixteen.controller _ _ hp.two_le hq.two_le⟩

theorem prime18 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    reaches Restoring.T (pair 14 p q) (pair 14 (p+q) 2) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq.two_le
  have h : reaches Restoring.T (pair 14 (a+2) (b+2)) (Restoring.exitCfg (a+2) (b+2)) :=
    reaches_both coreU a b hp hq
  exact h.trans ⟨_, by omega, Restoring.controller _ _ hp.two_le hq.two_le⟩

theorem tape18 {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (hc : ¬q.Prime) :
    reaches Restoring.T (pair 14 p q) (Restoring.turnaround p q) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq
  obtain ⟨h, lo, hi, r⟩ := reaches_right coreU a b hp hc
  have f : reaches Restoring.T (pair 14 (a+2) (b+2)) (Restoring.port (a+2) (b+2) h) := r
  exact f.trans ⟨_, by omega, Restoring.restore _ _ _ hp.two_le lo hi⟩

theorem two18 {q : ℕ} (hq : 2 ≤ q) :
    reaches Restoring.T (pair 14 2 q)
      (if q.Prime then pair 14 (2+q) 2 else pair 14 1 (q+1)) := by
  split
  · exact prime18 Nat.prime_two ‹_›
  · rename_i hc
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' hq
    obtain ⟨h,lo,hi,r⟩ := reaches_right coreU 0 b Nat.prime_two hc
    have f : reaches Restoring.T (pair 14 2 (b+2)) (Restoring.port 2 (b+2) h) := r
    exact f.trans ⟨_, by omega, Restoring.right_two _ _ lo hi⟩

theorem composite18 {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : ¬(p.Prime ∧ q.Prime)) :
    reaches Composite.T (pair 14 p q) (pair 14 (p-1) (q+1)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' hq
  by_cases hl : (a+2).Prime
  · obtain ⟨x,lo,hi,r⟩ := reaches_right coreV a b hl (fun u => h ⟨hl,u⟩)
    have f : reaches Composite.T (pair 14 (a+2) (b+2)) (Composite.rightPort (a+2) (b+2) x) := r
    exact f.trans (Composite.right _ _ _ hp lo hi)
  · obtain ⟨x,lo,hi,r⟩ := reaches_left coreV a b hl
    have f : reaches Composite.T (pair 14 (a+2) (b+2)) (Composite.leftPort (a+2) (b+2) x) := r
    exact f.trans (Composite.left _ _ _ lo hi)

#print axioms prime16
#print axioms prime18
#print axioms tape18
#print axioms two18
#print axioms composite18
end GoldbachPartial.Tables

/-! ## Fifteen -/

/-! A fifteen-state partial Goldbach machine with two full primality tests.
The merger requires q ≥ 3. This table does not solve the complete problem. -/
namespace GoldbachPartial.Fifteen
open TapeBridge
def T : Machine 15 := ![
  (some (true, false, 8), some (true, false, 0)), -- H 1LI1LH
  (some (false, true, 10), some (true, true, 1)), -- A 0RK1RA
  (some (false, false, 12), some (false, true, 2)), -- B 0LM0RB
  (none, some (false, true, 2)), -- C ---0RB
  (some (true, false, 9), some (true, false, 4)), -- D 1LX1LD
  (some (true, true, 5), some (true, false, 4)), -- E 1RE1LD
  (some (true, false, 12), some (false, true, 6)), -- F 1LM0RF
  (some (true, false, 7), some (false, false, 0)), -- G 1LG0LH
  (some (false, true, 1), some (false, true, 11)), -- I 0RA0RL
  (some (false, true, 14), some (false, false, 5)), -- X 0RO0LE
  (some (true, true, 9), some (true, true, 13)), -- K 1RX1RN
  (some (true, true, 6), some (true, true, 11)), -- L 1RF1RL
  (some (false, false, 7), some (true, true, 3)), -- M 0LG1RC
  (some (false, true, 2), some (false, true, 13)), -- N 0RB0RN
  (some (true, false, 10), some (false, true, 12))] -- O 1LK0RM

theorem boundary (q : ℕ) : run T (pair 14 1 q) 2 = some (output 3 (q + 1)) :=
  two_step (m := 12) rfl rfl q

theorem halt (n : ℕ) : step T (output 3 n) = none := output_halt rfl n

abbrev Bits := ℤ → Bool
def atHead (s : Fin 15) (h : ℤ) (w : Bits) : Config 15 :=
  (s, fun i => w (i+h))
def put (w : Bits) (h : ℤ) (b : Bool) : Bits :=
  fun i => if i = h then b else w i

variable {s u : Fin 15} {h : ℤ} {w : Bits} {b r d : Bool}
  {c : Config 15} {t : ℕ}

theorem tick (prev : run T c t = some (atHead s h w))
    (read : w h = b)
    (cell : (if b then (T s).2 else (T s).1) = some (r,d,u)) :
    run T c (t+1) = some (atHead u (h + if d then 1 else -1) (put w h r)) := by
  change (run T c t).bind (step T) = _
  rw [prev]
  simp only [Option.bind_some, step, atHead, zero_add, read, cell, Option.map_some]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  simp only [put]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem tickKeep (prev : run T c t = some (atHead s h w))
    (read : w h = b)
    (cell : (if b then (T s).2 else (T s).1) = some (b,d,u)) :
    run T c (t+1) = some (atHead u (h + if d then 1 else -1) w) := by
  have e : put w h b = w := by
    funext i
    unfold put
    split
    · subst i; exact read.symm
    · rfl
  rw [← e] -- rewrite only the goal
  exact tick prev read cell

theorem sweep (prev : run T c t = some (atHead s h w))
    (cell : (T s).2 = some (true,false,s)) (n : ℕ)
    (read : ∀ i, h - n < i → i ≤ h → w i = true) :
    run T c (t+n) = some (atHead s (h-n) w) := by
  induction n with
  | zero => simpa using prev
  | succ n ih =>
    have b := ih (by intro i hi hi'; exact read i (by omega) hi')
    have z := tickKeep (u := s) (d := false) b (read _ (by omega) (by omega)) cell
    rw [show h - (↑(n+1) : ℤ) = h - n + (-1) by omega]
    exact z

/- Holes at p−1 and e−1, old separator p+1, e=p+q+2. -/
def holes (p q : ℕ) : Bits := fun i =>
  decide (0 ≤ i ∧ i ≤ (p : ℤ) + q + 2 ∧ i ≠ (p : ℤ) - 1 ∧
    i ≠ (p : ℤ) + 1 ∧ i ≠ (p : ℤ) + q + 1)
def exitCfg (p q : ℕ) : Config 15 := atHead 14 ((p : ℤ)+q+4) (holes p q)

theorem hop (prev : run T c t = some (atHead s h w))
    (read : w h = b)
    (cell : (if b then (T s).2 else (T s).1) = some (r,d,u))
    {x : ℤ} {v : Bits} (location : h + (if d then 1 else -1) = x)
    (write : ∀ i, (if i = h then r else w i) = v i) :
    run T c (t+1) = some (atHead u x v) := by
  have z := tick prev read cell
  rw [location, show put w h r = v from funext write] at z
  exact z



def coreS : FastCore.Core (reflect T) where
  qM := 12
  qG := 7
  qH := 0
  qI := 8
  qL := 11
  qF := 6
  qB := 2
  qA := 1
  qK := 10
  qN := 13
  qC := 3
  qO := 14
  qX := 9
  cO1 := rfl
  cC1 := rfl
  cX0 := rfl
  cK0 := rfl
  cM0 := rfl
  cM1 := rfl
  cG0 := rfl
  cG1 := rfl
  cH0 := rfl
  cH1 := rfl
  cI0 := rfl
  cI1 := rfl
  cL0 := rfl
  cL1 := rfl
  cF0 := rfl
  cF1 := rfl
  cB0 := rfl
  cB1 := rfl
  cA0 := rfl
  cA1 := rfl
  cK1 := rfl
  cN0 := rfl
  cN1 := rfl


set_option maxHeartbeats 1800000 in
theorem left1 {s u : Fin 15} {h : ℤ} {w : Bits} {c : Config 15} {t : ℕ}
    (prev : run T c t = some (atHead s h w))
    (read : w h = true) (cell : (T s).2 = some (true, false, u)) :
    run T c (t+1) = some (atHead u (h-1) w) := by
  simpa [sub_eq_add_neg] using
    tickKeep (b:=true) (d:=false) (u:=u) prev read cell

set_option maxHeartbeats 2000000 in
theorem controller (p q : ℕ) (hp : 2 ≤ p) (hq : 3 ≤ q) :
    run T (exitCfg p q) (p+q+13) = some (pair 14 (p+q) 2) := by
  let e : ℤ := (p:ℤ) + q + 2
  have a : run T (exitCfg p q) 0 = some (atHead 14 ((p : ℤ)+q+4) (holes p q)) := rfl
  have k1 := hop (b:=false) (d:=false) (u:=10) (r:=true) (x:=e+1)
    (v:=fun i => decide (0 ≤ i ∧ i ≤ e+2 ∧ i ≠ p-1 ∧ i ≠ p+1 ∧ i ≠ e-1 ∧ i ≠ e+1))
    a (by apply decide_eq_false; omega) rfl (by simp [e]; omega) (by
      intro i
      unfold holes
      rw [Bool.eq_iff_iff]
      split_ifs <;> simp only [decide_eq_true_eq, true_iff] <;> omega)
  have x1 := hop (b:=false) (d:=true) (u:=9) (r:=true) (x:=e+2)
    (v:=fun i => decide (0 ≤ i ∧ i ≤ e+2 ∧ i ≠ p-1 ∧ i ≠ p+1 ∧ i ≠ e-1))
    k1 (by apply decide_eq_false; omega) rfl (by simp [e]; omega) (by
      intro i
      rw [Bool.eq_iff_iff]
      split_ifs <;> simp only [decide_eq_true_eq, true_iff] <;> omega)
  have e1 := hop (b:=true) (d:=false) (u:=5) (r:=false) (x:=e+1)
    (v:=fun i => decide (0 ≤ i ∧ i ≤ e+1 ∧ i ≠ p-1 ∧ i ≠ p+1 ∧ i ≠ e-1))
    x1 (by apply decide_eq_true; omega) rfl (by simp [e]; omega) (by
      intro i
      rw [Bool.eq_iff_iff]
      split_ifs <;> simp only [decide_eq_true_eq, false_iff] <;> omega)
  have d1 := left1 (u:=4) e1 (by apply decide_eq_true; omega) rfl
  have d2 := left1 (u:=4) d1 (by apply decide_eq_true; omega) rfl
  have x2 := hop (b:=false) (d:=false) (u:=9) (r:=true) (x:=e-2)
    (v:=fun i => decide (0 ≤ i ∧ i ≤ e+1 ∧ i ≠ p-1 ∧ i ≠ p+1))
    d2 (by apply decide_eq_false; omega) rfl (by simp [e]; omega) (by
      intro i
      rw [Bool.eq_iff_iff]
      split_ifs <;> simp only [decide_eq_true_eq, true_iff] <;> omega)
  have e2 := hop (b:=true) (d:=false) (u:=5) (r:=false) (x:=e-3)
    (v:=fun i => decide (0 ≤ i ∧ i ≤ e+1 ∧ i ≠ p-1 ∧ i ≠ p+1 ∧ i ≠ e-2))
    x2 (by apply decide_eq_true; omega) rfl (by simp [e]; omega) (by
      intro i
      rw [Bool.eq_iff_iff]
      split_ifs <;> simp only [decide_eq_true_eq, false_iff] <;> omega)
  have d3 := left1 (u:=4) e2 (by apply decide_eq_true; omega) rfl
  have s1 := sweep d3 rfl (q-3)
    (by intro i hi hix; apply decide_eq_true; omega)
  have x3 := hop (b:=false) (d:=false) (u:=9) (r:=true) (x:=p)
    (v:=fun i => decide (0 ≤ i ∧ i ≤ e+1 ∧ i ≠ p-1 ∧ i ≠ e-2))
    s1 (by apply decide_eq_false; omega) rfl (by simp [e]; omega) (by
      intro i
      rw [Bool.eq_iff_iff]
      split_ifs <;> simp only [decide_eq_true_eq, true_iff] <;> omega)
  have e3 := hop (b:=true) (d:=false) (u:=5) (r:=false) (x:=p-1)
    (v:=fun i => decide (0 ≤ i ∧ i ≤ e+1 ∧ i ≠ p-1 ∧ i ≠ p ∧ i ≠ e-2))
    x3 (by apply decide_eq_true; omega) rfl (by simp; omega) (by
      intro i
      rw [Bool.eq_iff_iff]
      split_ifs <;> simp only [decide_eq_true_eq, false_iff] <;> omega)
  have e4 := hop (b:=false) (d:=true) (u:=5) (r:=true) (x:=p)
    (v:=fun i => decide (0 ≤ i ∧ i ≤ e+1 ∧ i ≠ p ∧ i ≠ e-2))
    e3 (by apply decide_eq_false; omega) rfl (by simp) (by
      intro i
      rw [Bool.eq_iff_iff]
      split_ifs <;> simp only [decide_eq_true_eq, true_iff] <;> omega)
  have e5 := hop (b:=false) (d:=true) (u:=5) (r:=true) (x:=p+1)
    (v:=fun i => decide (0 ≤ i ∧ i ≤ e+1 ∧ i ≠ e-2))
    e4 (by apply decide_eq_false; omega) rfl (by simp) (by
      intro i
      rw [Bool.eq_iff_iff]
      split_ifs <;> simp only [decide_eq_true_eq, true_iff] <;> omega)
  have d4 := left1 (u:=4) e5 (by apply decide_eq_true; omega) rfl
  have s2 := sweep d4 rfl (p+1)
    (by intro i hi hix; apply decide_eq_true; omega)
  have x4 := hop (b:=false) (d:=false) (u:=9) (r:=true) (x:=-2)
    (v:=fun i => decide (-1 ≤ i ∧ i ≤ e+1 ∧ i ≠ e-2))
    s2 (by apply decide_eq_false; omega) rfl (by simp) (by
      intro i
      rw [Bool.eq_iff_iff]
      split_ifs <;> simp only [decide_eq_true_eq, true_iff] <;> omega)
  have last := tickKeep (b:=false) (d:=true) (u:=14) x4 (by apply decide_eq_false; omega) rfl
  rw [show p+q+13 = 0+1+1+1+1+1+1+1+1+(q-3)+1+1+1+1+1+(p+1)+1+1 by omega, last]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  simp only [atHead, pair, ↓reduceIte]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  omega

theorem prime15 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q) :
    reaches T (pair 14 p q) (pair 14 (p+q) 2) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq.two_le
  have h : reaches T (pair 14 (a+2) (b+2)) (exitCfg (a+2) (b+2)) :=
    reaches_both coreS a b hp hq
  exact h.trans ⟨_, by omega, controller _ _ hp.two_le hq3⟩

#print axioms prime15
#print axioms boundary
#print axioms halt
end GoldbachPartial.Fifteen

/-! ## Ports -/

/-! Sufficient controller interface for the original frozen statement.
There is no assumption about successful primality tests in this interface.
The three phases below are obligations on a *single* concrete table. -/
namespace GoldbachPartial.Ports
open TapeBridge
variable {k : ℕ} {M : Machine k} (c : FastCore.Core (reflect M))

structure Controller (c : FastCore.Core (reflect M)) (start : Fin k) : Prop where
  stop : (M c.qC).1 = none
  boot : reaches M (blank start) (pair c.qO 2 2)
  prime : ∀ p q : ℕ, p.Prime → q.Prime →
    reaches M (exit c.qO p q) (pair c.qO (p+q) 2)
  left : ∀ p q h : ℕ, 2 ≤ p → 2 ≤ q → ¬p.Prime → 4 ≤ h → h ≤ p →
    reaches M (leftPort c.qX p q h) (pair c.qO (p-1) (q+1))
  right : ∀ p q h : ℕ, p.Prime → 2 ≤ q → ¬q.Prime → p+6 ≤ h → h ≤ p+q+2 →
    reaches M (port c.qX p q h) (pair c.qO (p-1) (q+1))

theorem from_cell {s t : Fin k} {r : Bool} (h :
    (reflect M).transition s 1 = some (digit r, .left, t)) :
    (M s).2 = some (r,true,t) := by
  change (M s).2.map (fun (b,d,z) => (digit b,flipDir d,z)) = _ at h
  obtain ⟨⟨b,d,z⟩, e, u⟩ := Option.map_eq_some_iff.mp h
  rw [e]
  cases b <;> cases d <;> cases r <;> simp [digit,flipDir] at u ⊢ <;> exact u

theorem sep : c.qO ≠ c.qC := by
  intro e
  have h := c.cO1
  rw [e,c.cC1] at h
  have g : c.qB = c.qM := by simpa using h
  have h' := c.cB1
  rw [g,c.cM1] at h'
  simp at h'

theorem boundary (q : ℕ) : run M (pair c.qO 1 q) 2 = some (output c.qC (q+1)) :=
  two_step (m:=c.qM) (from_cell (r:=false) c.cO1) (from_cell (r:=true) c.cM1) q

theorem assemble {start : Fin k} (h : Controller c start) : Spec M start c.qO c.qC where
  sep := sep c
  boot := h.boot
  halt := output_halt h.stop
  boundary q _ := ⟨2,by decide,boundary c q⟩
  rules p q hp hq := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' hp
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' hq
    constructor
    · rintro ⟨x,y⟩
      exact (reaches_both c a b x y).trans (h.prime _ _ x y)
    · intro bad
      by_cases x : (a+2).Prime
      · have y : ¬(b+2).Prime := fun y => bad ⟨x,y⟩
        obtain ⟨v,lo,hi,r⟩ := reaches_right c a b x y
        exact r.trans (h.right _ _ _ x hq y lo hi)
      · obtain ⟨v,lo,hi,r⟩ := reaches_left c a b x
        exact r.trans (h.left _ _ _ hp hq x lo hi)

/- Original task verbatim, as a definition. -/
def Frozen18 : Prop :=
  let Config := fun k : ℕ => Fin k × (ℤ → Bool)
  let Move := fun k : ℕ => Bool × Bool × Fin k
  let Row := fun k : ℕ => Option (Move k) × Option (Move k)
  let Machine := fun k : ℕ => Fin k → Row k
  let step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
    let row := M c.1
    ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
      let displacement : ℤ := if right then 1 else -1
      (q, fun i =>
        let j := i + displacement
        if j = 0 then bit else c.2 j)
  let run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
    Nat.rec (motive := fun _ => Option (Config k)) (some c)
      (fun _ previous => previous.bind (step M)) t
  let blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)
  let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
    (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
      ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
  let output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
    (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
  let reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
    ∃ t : ℕ, 0 < t ∧ run M c t = some d
  let pairRules := fun {k : ℕ} (M : Machine k) (entry : Fin k) =>
    ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
      (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
      (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))
  ∃ (M : Machine 18) (entry stop : Fin 18),
    entry ≠ stop ∧
    reaches M (blank (0 : Fin 18)) (pair entry 2 2) ∧
    pairRules M entry ∧
    (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
    ∀ n : ℕ, step M (output stop n) = none

theorem sufficient {A : Machine 18} (d : FastCore.Core (reflect A))
    (sol : Controller d 0) : Frozen18 := by
  have s := assemble d sol
  exact ⟨A,d.qO,d.qC,s.sep,s.boot,s.rules,s.boundary,s.halt⟩

#print axioms assemble
#print axioms sufficient
end GoldbachPartial.Ports
