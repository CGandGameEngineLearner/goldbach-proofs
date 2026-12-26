import Conjectures.TriangleLogSaving.Or02.CellRules

namespace OR02.Sweep

/- At a leaf, either two required colors overlap, or we know all
colors on one parity law and the observed parity is odd. -/
def leaf (w : ℕ) (s : State) : Bool :=
  (s.1 &&& s.2 &&& (2^171 - 1)) != 0 ||
  ((w &&& (2^171 - 1)) == w && (w &&& (s.1 ||| s.2)) == w && OL.Law.dot s.1 w)

private lemma leaf_false {w d : ℕ} {s : State} (h : Known d s)
    (hw : OL.Law.dot d w = false) (ok : leaf w s = true) : False := by
  simp only [leaf,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
  rcases ok with nz | ⟨⟨bound,cov⟩,odd⟩
  · exact nz (known_disjoint h)
  have eq : s.1 &&& w = d &&& w := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_and]
    cases bit : w.testBit i
    · simp
    · have small := congrArg (fun n : ℕ => n.testBit i) bound
      simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,bit,Bool.true_and,
        decide_eq_true_eq] at small
      have occ := congrArg (fun n : ℕ => n.testBit i) cov
      simp only [Nat.testBit_and,Nat.testBit_or,bit,Bool.true_and,Bool.or_eq_true] at occ
      rcases occ with a | b
      · rw [(h i small).1 a,a]
      · have x : s.1.testBit i = false := Bool.eq_false_iff.mpr fun a =>
          Bool.false_ne_true (((h i small).2 b).symm.trans ((h i small).1 a))
        rw [(h i small).2 b,x]
  unfold OL.Law.dot at hw odd
  rw [eq,hw] at odd
  contradiction

inductive Trace where
  | stop (j : List ℕ)
  | split (j : List ℕ) (i : ℕ) (yes no : Trace)

def run (w : ℕ) : Trace → State → Bool
  | .stop js, s => leaf w (js.foldl step s)
  | .split js i l r, s =>
    let u := js.foldl step s
    run w l (u.1 ||| 2^i,u.2) && run w r (u.1,u.2 ||| 2^i)

private lemma preserve {C : Finset ℕ} (hc : C ∈ E) {s : State}
    (h : Known (mark C) s) (js : List ℕ) : Known (mark C) (js.foldl step s) := by
  induction js generalizing s with
  | nil => exact h
  | cons j js ih => exact ih (step_known hc h j)

private lemma impossible {C : Finset ℕ} (hc : C ∈ E) {w : ℕ}
    (hw : OL.Law.dot (mark C) w = false) {t : Trace} {s : State}
    (h : Known (mark C) s) (ok : run w t s = true) : False := by
  induction t generalizing s with
  | stop js => exact leaf_false (preserve hc h js) hw ok
  | split js i l r il ir =>
    rw [run] at ok
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    rcases branch (i := i) (preserve hc h js) with hs|hs
    · exact il hs hl
    · exact ir hs hr

def check (w : ℕ) : List State → List Trace → Bool
  | [], _ => true
  | _ :: _, [] => false
  | s :: ss, t :: ts => run w t s && check w ss ts

private lemma known_of {C : Finset ℕ} {s : State} (h : respects C s.1 s.2) :
    Known (mark C) s := by
  intro i _
  constructor
  · intro hi
    have z := congrArg (fun n : ℕ => n.testBit i) h.1
    simpa only [Nat.testBit_and,hi,Bool.true_and] using z
  · intro hi
    have z := congrArg (fun n : ℕ => n.testBit i) h.2
    simpa only [Nat.testBit_and,hi,Bool.true_and,Nat.zero_testBit] using z

theorem exclude {C : Finset ℕ} (hc : C ∈ E) {w : ℕ}
    (hw : OL.Law.dot (mark C) w = false) {ss : List State} {ts : List Trace}
    (ok : check w ss ts = true) : ∀ s ∈ ss, ¬ respects C s.1 s.2 := by
  induction ss generalizing ts with
  | nil => simp
  | cons s ss ih =>
    cases ts with
    | nil => simp [check] at ok
    | cons t ts =>
      obtain ⟨hs,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact fun e => impossible hc hw (t := t) (known_of (s := x) e) hs
      · exact ih rest x hx

end OR02.Sweep
