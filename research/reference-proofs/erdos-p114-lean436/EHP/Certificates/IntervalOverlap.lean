module

public import EHP.Certificates.IntegerRectangle
public import EHP.Certificates.IntegerEndpointSort

@[expose] public section

namespace EHP.Certificates.IntervalOverlap

/-- An ending strictly before a starting point makes the two events
disjoint even when closed intervals share other endpoints. -/
def earlier : List ℤ → List ℤ → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, b::bs => decide (b<a) && earlier as bs

def check (k : ℕ) (xs : List IntSpan) : Bool :=
  if xs.length ≤ k then true else
    let starts := sortedEndpoints (xs.map IntSpan.lo)
    let ends := sortedEndpoints (xs.map IntSpan.hi)
    xs.all (fun s => decide (s.lo≤s.hi)) && earlier (starts.drop k) ends

noncomputable def active (t : ℝ) (s : IntSpan) : Bool :=
  decide ((s.lo:ℝ)≤t) && decide (t≤(s.hi:ℝ))

theorem active_iff (t : ℝ) (s : IntSpan) : active t s = true ↔ s.Contains t := by
  simp [active, IntSpan.Contains]

private theorem earlier_count (t : ℝ) (starts ends : List ℤ)
    (ok : earlier starts ends = true) :
    starts.countP (fun a : ℤ => decide ((a:ℝ)≤t)) ≤
      ends.countP (fun b : ℤ => decide ((b:ℝ)<t)) := by
  induction starts generalizing ends with
  | nil => simp
  | cons a starts ih =>
    cases ends with
    | nil => simp [earlier] at ok
    | cons b ends =>
      obtain ⟨lt,tail⟩ := Bool.and_eq_true_iff.mp ok
      have lt' : (b:ℝ)<(a:ℝ) := by exact_mod_cast of_decide_eq_true lt
      have rest := ih ends tail
      simp only [List.countP_cons]
      by_cases ha : (a:ℝ)≤t
      · simpa only [ha, lt'.trans_le ha, decide_true, ite_true, Nat.add_le_add_iff_right] using rest
      · by_cases hb : (b:ℝ)<t <;>
          simp only [ha, hb, decide_true, decide_false, Bool.false_eq_true,
            ite_true, ite_false, Nat.add_zero] <;> omega

private theorem one_balance (t : ℝ) (s : IntSpan) (hs : s.lo ≤ s.hi) :
    (if active t s then 1 else 0 : ℕ) + (if decide ((s.hi:ℝ)<t) then 1 else 0) =
      (if decide ((s.lo:ℝ)≤t) then 1 else 0) := by
  have order : (s.lo:ℝ) ≤ (s.hi:ℝ) := by exact_mod_cast hs
  by_cases started : (s.lo:ℝ) ≤ t
  · by_cases ended : (s.hi:ℝ) < t
    · simp [active, started, ended, not_le.mpr ended]
    · simp [active, started, ended, le_of_not_gt ended]
  · have survives : ¬ (s.hi:ℝ) < t := fun h => started (order.trans h.le)
    simp [active, started, survives]

private theorem balance (t : ℝ) (xs : List IntSpan)
    (ok : xs.all (fun s => decide (s.lo≤s.hi)) = true) :
    xs.countP (active t) + (xs.map IntSpan.hi).countP (fun b : ℤ => decide ((b:ℝ)<t)) =
      (xs.map IntSpan.lo).countP (fun a : ℤ => decide ((a:ℝ)≤t)) := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    have both := Bool.and_eq_true_iff.mp ok
    have rest := ih both.2
    have step := one_balance t s (of_decide_eq_true both.1)
    simp only [List.map_cons, List.countP_cons]
    omega

/-- No real parameter belongs to more than k of these closed intervals.
Sorting supplies a matching of all but k starting points to earlier ends.
Only the permutation property of the two sorted lists is used. -/
theorem count_le (k : ℕ) (xs : List IntSpan) (ok : check k xs = true) (t : ℝ) :
    xs.countP (active t) ≤ k := by
  by_cases short : xs.length ≤ k
  · exact List.countP_le_length.trans short
  rw [check, ite_eq_right short] at ok
  let a := sortedEndpoints (xs.map IntSpan.lo)
  let b := sortedEndpoints (xs.map IntSpan.hi)
  let start (u : ℤ) := decide ((u:ℝ)≤t)
  let stop (u : ℤ) := decide ((u:ℝ)<t)
  obtain ⟨valid,hmatch⟩ := Bool.and_eq_true_iff.mp ok
  have counted := balance t xs valid
  have sa : a.countP start = (xs.map IntSpan.lo).countP start :=
    sortedEndpoints_count start _
  have sb : b.countP stop = (xs.map IntSpan.hi).countP stop :=
    sortedEndpoints_count stop _
  have tail : (a.drop k).countP start ≤ b.countP stop := earlier_count t _ _ hmatch
  have head : (a.take k).countP start ≤ k := List.countP_le_length.trans (List.length_take_le k a)
  have parts : (a.take k).countP start + (a.drop k).countP start = a.countP start := by
    rw [← List.countP_append, List.take_append_drop]
  change xs.countP (active t) + (xs.map IntSpan.hi).countP stop =
    (xs.map IntSpan.lo).countP start at counted
  omega

end EHP.Certificates.IntervalOverlap
