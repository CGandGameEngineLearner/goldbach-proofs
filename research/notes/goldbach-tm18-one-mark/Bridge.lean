import Desk
import IntegerTape

/-!
From the one-mark machine to the relative, integer-indexed semantics of
L-goldbach-tm-goldbach18-behavior-challenge. The state numbering exchanges
A and R, so the designated start is 0. No transition is changed.
See README.md for pinned inputs and reproduction.
-/

namespace Mark18

-- The two configurations that differ from the challenge.
def mark : Config 18 := (0, fun i => decide (i = -8))

def tagged (stop : Fin 18) (n : ℕ) : Config 18 :=
  (stop, fun i => decide (i = -2 ∨ i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))

open GoldbachMark (State)
open GoldbachMark.State

def number : State → Fin 18
  | R => 0 | B => 1 | C => 2 | D => 3 | E => 4 | F => 5
  | G => 6 | H => 7 | I => 8 | J => 9 | K => 10 | L => 11
  | M => 12 | N => 13 | O => 14 | P => 15 | Q => 16 | A => 17

def letter (s : Fin 18) : State :=
  match s.val with
  | 0 => R | 1 => B | 2 => C | 3 => D | 4 => E | 5 => F
  | 6 => G | 7 => H | 8 => I | 9 => J | 10 => K | 11 => L
  | 12 => M | 13 => N | 14 => O | 15 => P | 16 => Q | _ => A

@[simp] theorem letter_number (s : State) : letter (number s) = s := by cases s <;> rfl
theorem number_letter : ∀ s : Fin 18, number (letter s) = s := by decide

def action (a : IntegerTape.Action) : Move 18 :=
  (a.write, match a.move with | .right => true | .left => false, number a.nextState)

abbrev Instructions := State → Bool → Option IntegerTape.Action

def machine (T : Instructions) : Machine 18 := fun s =>
  ((T (letter s) false).map action,(T (letter s) true).map action)

def instructionStep (T : Instructions) (c : GoldbachMark.Config) :=
  (T c.state (c.right.headD false)).map (IntegerTape.shift c)

def table : Machine 18 := machine IntegerTape.rule

abbrev entry : Fin 18 := 14
abbrev stop : Fin 18 := 4

def view (c : GoldbachMark.Config) : Config 18 :=
  (number c.state, IntegerTape.symbol c.left c.right)

theorem step_machine (T : Instructions) (c : GoldbachMark.Config) :
    step (machine T) (view c) = (instructionStep T c).map view := by
  unfold instructionStep
  have aux : (if (view c).2 0 then (machine T (view c).1).2 else (machine T (view c).1).1) =
      (T c.state (c.right.headD false)).map action := by
    change (if c.right.headD false then (machine T (number c.state)).2
            else (machine T (number c.state)).1) = _
    simp only [machine, letter_number]
    cases c.right.headD false <;> rfl
  unfold step
  simp only [aux]
  cases T c.state (c.right.headD false) with
  | none => rfl
  | some a =>
    rcases a with ⟨w,dir,s⟩
    cases dir
    · apply congrArg some
      refine Prod.ext rfl (funext fun i => ?_)
      change (if i + (-1) = 0 then w else IntegerTape.symbol c.left c.right (i + (-1))) =
        IntegerTape.symbol c.left.tail (c.left.headD false :: w :: c.right.tail) i
      have h := IntegerTape.left_cells c.left c.right w (i + (-1))
      rw [show i + (-1) + 1 = i by omega] at h
      exact h.symm
    · apply congrArg some
      refine Prod.ext rfl (funext fun i => ?_)
      change (if i + 1 = 0 then w else IntegerTape.symbol c.left c.right (i+1)) =
        IntegerTape.symbol (w :: c.left) c.right.tail i
      have h := IntegerTape.right_cells c.left c.right w (i+1)
      rw [show i + 1 - 1 = i by omega] at h
      exact h.symm

theorem step_view (c : GoldbachMark.Config) :
    step table (view c) = (GoldbachMark.step c).map view := by
  rw [IntegerTape.table_agrees]
  exact step_machine IntegerTape.rule c

theorem run_succ {k} (T : Machine k) (c : Config k) (t : ℕ) :
    run T c (t+1) = (run T c t).bind (step T) := rfl

theorem run_view (c : GoldbachMark.Config) (t : ℕ) :
    run table (view c) t = (GoldbachMark.run c t).map view := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, ih, GoldbachMark.run_add]
    cases GoldbachMark.run c t with
    | none => rfl
    | some d =>
      change step table (view d) = (GoldbachMark.run d 1).map view
      rw [step_view, GoldbachMark.run]
      cases GoldbachMark.step d <;> rfl

theorem view_seed : view GoldbachMark.seed = mark := by
  refine Prod.ext rfl (funext fun i => ?_)
  have h := congrArg (fun m : IntegerTape.Machine => m.cell i) IntegerTape.seed_eq
  change decide (i = -8) =
    IntegerTape.symbol GoldbachMark.seed.left GoldbachMark.seed.right (i - 0) at h
  rw [Int.sub_zero] at h
  exact h.symm

theorem read_ones (m n : ℕ) (tail : GoldbachMark.Tape) :
    IntegerTape.read (GoldbachMark.ones m tail) n =
      if n < m then true else IntegerTape.read tail (n-m) := by
  induction m generalizing n with
  | zero => simp [GoldbachMark.ones]
  | succ m ih =>
    rw [GoldbachMark.one]
    cases n with
    | zero => simp [IntegerTape.read]
    | succ n =>
      change IntegerTape.read (GoldbachMark.ones m tail) n = _
      simp only [ih, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]

@[simp] theorem read_zero (n : ℕ) : IntegerTape.read [false] n = false := by
  cases n <;> simp [IntegerTape.read]

theorem view_pair (p q : ℕ) : view (GoldbachMark.pair p q) = pair entry p q := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | negSucc n =>
    change IntegerTape.read [false,false] n = decide _
    rw [decide_eq_false (by omega)]
    cases n <;> simp [IntegerTape.read]
  | ofNat n =>
    change IntegerTape.read (GoldbachMark.ones (p+1) (false :: GoldbachMark.ones (q+1) [false])) n =
      decide ((0 ≤ (n : ℤ) ∧ (n : ℤ) ≤ p) ∨
        ((p : ℤ) + 2 ≤ n ∧ (n : ℤ) ≤ (p : ℤ) + q + 2))
    rw [read_ones]
    split
    · exact (decide_eq_true (by omega)).symm
    · cases h : n - (p+1) with
      | zero => exact (decide_eq_false (by omega)).symm
      | succ t =>
        change IntegerTape.read (GoldbachMark.ones (q+1) [false]) t = _
        rw [read_ones, read_zero]
        split
        · exact (decide_eq_true (by omega)).symm
        · exact (decide_eq_false (by omega)).symm

theorem boot : run table mark 435 = some (pair entry 8 2) := by
  rw [← view_seed, run_view, GoldbachMark.boot, Option.map_some, view_pair]

theorem transfer_pair {p q a b : ℕ} (hne : p ≠ a)
    (h : GoldbachMark.Goes (GoldbachMark.pair p q) (GoldbachMark.pair a b)) :
    reaches table (pair entry p q) (pair entry a b) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t, ?_, ?_⟩
  · cases t with
    | zero =>
      have eq := congrArg view (Option.some.inj ht)
      rw [view_pair, view_pair] at eq
      have check := congrArg (fun v : Config 18 => v.2 ((min p a : ℕ) + 1 : ℤ)) eq
      simp only [pair, decide_eq_decide] at check
      omega
    | succ => omega
  · rw [← view_pair, run_view, ht, Option.map_some, view_pair]

theorem prime_iff (n : ℕ) : GoldbachMark.IsPrime n ↔ n.Prime := Nat.prime_def_lt'.symm

theorem pair_rules : pairRules table entry := by
  intro p q hp hq
  rcases GoldbachMark.testPair p q hp hq with ⟨hl,hr,go⟩ | ⟨hn,go⟩
  · exact ⟨fun _ => transfer_pair (by omega) go,
      fun no => (no ⟨(prime_iff p).mp hl, (prime_iff q).mp hr⟩).elim⟩
  · exact ⟨fun yes => (hn ⟨(prime_iff p).mpr yes.1, (prime_iff q).mpr yes.2⟩).elim,
      fun _ => transfer_pair (by omega) go⟩

theorem two_steps (q : ℕ) : run table (pair entry 1 q) 2 = some (tagged stop (q+1)) := by
  apply congrArg some
  refine Prod.ext rfl (funext fun i => ?_)
  change (if i + 1 = 0 then true else if i + 1 + 1 = 0 then true
          else (pair entry 1 q).2 (i + 1 + 1)) = _
  simp only [pair, tagged]
  split_ifs <;> simp only [decide_eq_decide, true_eq_decide_iff] <;> omega

theorem tagged_halt (n : ℕ) : step table (tagged stop n) = none := rfl
theorem standard_halt (n : ℕ) : step table (output stop n) = none := rfl

end Mark18
