import Bridge

/-!
The last two families in the two-cell exclusion. The finite filter is
external. This file checks the remaining infinite runs on C(1,2) using
the same relative-tape semantics as the other notes.
-/

namespace Mark18.Exceptions
open GoldbachMark (State Tape zeros lookL)
open GoldbachMark.State

abbrev Cfg := GoldbachMark.Config

-- B0 = 0RM, H0 = 1RA
def right : Instructions
  | B, false => some ⟨false,.right,M⟩
  | H, false => some ⟨true,.right,A⟩
  | s, b => IntegerTape.rule s b

-- B1 = 1LB, G1 = 0LK
def left : Instructions
  | B, true => some ⟨true,.left,B⟩
  | G, true => some ⟨false,.left,K⟩
  | s, b => IntegerTape.rule s b

def trace (T : Instructions) (c : Cfg) : ℕ → Option Cfg
  | 0 => some c
  | n+1 => (instructionStep T c).bind fun z => trace T z n

theorem trace_add (T : Instructions) (c : Cfg) (a b : ℕ) :
    trace T c (a+b) = (trace T c a).bind (fun d => trace T d b) := by
  induction a generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add,trace,trace]
    cases instructionStep T c with
    | none => rfl
    | some d => exact ih d

theorem chain {T : Instructions} {x y z : Cfg} {a b : ℕ}
    (h : trace T x a = some y) (g : trace T y b = some z) :
    trace T x (a+b) = some z := by
  rw [trace_add,h]
  exact g

theorem transfer (T : Instructions) (c : Cfg) (t : ℕ) :
    run (machine T) (view c) t = (trace T c t).map view := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ,ih,trace_add]
    cases trace T c t with
    | none => rfl
    | some d =>
      change step (machine T) (view d) = (trace T d 1).map view
      rw [step_machine,trace]
      cases instructionStep T d <;> rfl

theorem sweepR {T : Instructions} {s : State}
    (h : T s false = some ⟨false,.right,s⟩) (k : ℕ) (l r : Tape) :
    trace T ⟨s,l,zeros k r⟩ k = some ⟨s,zeros k l,r⟩ := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [GoldbachMark.zero,trace]
    have one : instructionStep T ⟨s,l,false::zeros k r⟩ = some ⟨s,false::l,zeros k r⟩ := by
      simp only [instructionStep,List.headD_cons,h]
      rfl
    rw [one,Option.bind_some,ih,GoldbachMark.zeroEnd]

theorem sweepL {T : Instructions} {s : State}
    (h : T s false = some ⟨false,.left,s⟩) (k : ℕ) (l r : Tape) :
    trace T (lookL s (zeros k l) r) k = some (lookL s l (zeros k r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [GoldbachMark.zero,trace]
    have one : instructionStep T (lookL s (false::zeros k l) r) = some (lookL s (zeros k l) (false::r)) := by
      simp only [instructionStep,lookL,List.headD_cons,h]
      rfl
    rw [one,Option.bind_some,ih,GoldbachMark.zeroEnd]

def start (s : State) : Cfg := ⟨s,[],[true,true,false,true,true,true]⟩

def span (l : Tape) (k : ℕ) : Cfg :=
  ⟨H,l,false::true::zeros (k+1) [true,true]⟩

theorem right_cycle (k : ℕ) (l : Tape) :
    ∃ t, 0 < t ∧ trace right (span l k) t = some (span (true::l) (k+1)) := by
  let u := true::true::true::l
  have a : trace right (span l k) 3 = some ⟨N,u,zeros k [true,true]⟩ := by
    unfold span
    rw [GoldbachMark.zero]
    rfl
  have b := sweepR (T := right) (s := N) rfl k u [true,true]
  have c : trace right ⟨N,zeros k u,[true,true]⟩ 4 =
      some (lookL G (zeros (k+3) u) [true]) := by
    rw [GoldbachMark.zero,GoldbachMark.zero,GoldbachMark.zero]
    rfl
  have d := sweepL (T := right) (s := G) rfl (k+3) u [true]
  have e : trace right (lookL G u (zeros (k+3) [true])) 5 =
      some ⟨F,true::false::true::l,zeros (k+3) [true]⟩ := rfl
  have f := sweepR (T := right) (s := F) rfl (k+3) (true::false::true::l) [true]
  have g : trace right ⟨F,zeros (k+3) (true::false::true::l),[true]⟩ 2 =
      some (lookL G (zeros (k+2) (true::false::true::l)) [true,true]) := by
    rw [GoldbachMark.zero]
    rfl
  have j := sweepL (T := right) (s := G) rfl (k+2) (true::false::true::l) [true,true]
  have m : trace right (lookL G (true::false::true::l) (zeros (k+2) [true,true])) 1 =
      some (span (true::l) (k+1)) := rfl
  exact ⟨_,by omega,chain a (chain b (chain c (chain d (chain e (chain f (chain g (chain j m)))))))⟩

def grow (k : ℕ) : Cfg :=
  ⟨G,[],true::zeros k [true,false,true,true,true]⟩

theorem left_cycle (k : ℕ) :
    ∃ t, 0 < t ∧ trace left (grow k) t = some (grow (k+1)) := by
  have a : trace left (grow k) 2 = some ⟨N,[true],zeros (k+1) [true,false,true,true,true]⟩ := by
    rw [GoldbachMark.zero]
    rfl
  have b := sweepR (T := left) (s := N) rfl (k+1) [true] [true,false,true,true,true]
  have c : trace left ⟨N,zeros (k+1) [true],[true,false,true,true,true]⟩ 3 =
      some (lookL G (zeros (k+1) [true]) [true,false,true,true,true]) := rfl
  have d := sweepL (T := left) (s := G) rfl (k+1) [true] [true,false,true,true,true]
  exact ⟨_,by omega,chain a (chain b (chain c d))⟩

theorem forever {T : Instructions} {α : Type} {f : α → Cfg} {next : α → α}
    (cycle : ∀ a, ∃ t, 0 < t ∧ trace T (f a) t = some (f (next a)))
    (a : α) (n : ℕ) : trace T (f a) n ≠ none := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    intro fail
    obtain ⟨t,ht,run⟩ := cycle a
    by_cases le : t ≤ n
    · rw [show n = t + (n-t) by omega,trace_add,run,Option.bind_some] at fail
      exact ih _ (by omega) _ fail
    · rw [show t = n+(t-n) by omega, trace_add,fail] at run
      contradiction

theorem start_view (s : State) : view (start s) = pair (number s) 1 2 := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | negSucc n =>
    change IntegerTape.read [] n = decide _
    rw [IntegerTape.read_nil,decide_eq_false (by omega)]
  | ofNat n =>
    change IntegerTape.read [true,true,false,true,true,true] n =
      decide ((0 ≤ (n : ℤ) ∧ n ≤ (1 : ℤ)) ∨ ((1:ℤ)+2 ≤ n ∧ n ≤ (1:ℤ)+2+2))
    rcases n with _|(_|(_|(_|(_|(_|n)))))
    all_goals first | rfl | (simp [IntegerTape.read]; omega)

theorem never_stop {T : Instructions} {s : State} {t : ℕ} {v : Cfg}
    (prefixRun : trace T (start s) t = some v)
    (always : ∀ n, trace T v n ≠ none) :
    ∀ n, run (machine T) (pair (number s) 1 2) n ≠ none := by
  intro n
  rw [← start_view,transfer,ne_eq,Option.map_eq_none_iff]
  intro fail
  by_cases ht : t ≤ n
  · rw [show n = t+(n-t) by omega,trace_add,prefixRun,Option.bind_some] at fail
    exact always _ fail
  · rw [show t = n+(t-n) by omega,trace_add,fail] at prefixRun
    contradiction

theorem no_right (s : State) (h : s=L ∨ s=M ∨ s=R) :
    ∀ n, run (machine right) (pair (number s) 1 2) n ≠ none := by
  have always (l : Tape) (k n : ℕ) : trace right (span l k) n ≠ none :=
    forever (f := fun a : ℕ × Tape => span a.2 a.1)
      (next := fun a => (a.1+1,true::a.2)) (fun a => right_cycle a.1 a.2) (k,l) n
  rcases h with rfl|rfl|rfl
  · apply never_stop (t := 41) (v := span [true,false,true] 2) _ (always _ _)
    decide +kernel
  · apply never_stop (t := 39) (v := span [true,false,true] 2) _ (always _ _)
    decide +kernel
  · apply never_stop (t := 43) (v := span [true,false,true,true,false] 2) _ (always _ _)
    decide +kernel

theorem no_left : ∀ n, run (machine left) (pair (number G) 1 2) n ≠ none :=
  never_stop (T := left) (s := G) (t := 0) (v := grow 0) rfl
    (forever (f := grow) (next := Nat.succ) left_cycle 0)

end Mark18.Exceptions
