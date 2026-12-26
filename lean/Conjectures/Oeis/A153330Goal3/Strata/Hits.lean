import Conjectures.Oeis.A153330Goal3.Strata.Path

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

/-!
Adjacent first hitting times. We use the residue comparison from
Nikzad, Frinkle, and Bagherzadeh, On Bounds for Reciprocal Sums and
Residues in Collatz Orbits, and Their Consequences, Section 3.
https://hexagonmath.org/pdf/2611.00033v1
The natural-number version with a unit subtracted is convenient because
the same common factor n bounds both neighbors on both sides.
-/
namespace Strata

def C (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3*n+1

def H (x t : ℕ) : Prop := C^[t] x = 1 ∧ ∀ j < t, C^[j] x ≠ 1

theorem H.unique {n t s} (ht : H n t) (hs : H n s) : t = s := by
  rcases lt_trichotomy t s with h | h | h
  · exact False.elim (hs.2 t h ht.1)
  · exact h
  · exact False.elim (ht.2 s h hs.1)

theorem H.shift {n t} (h : H n (t+1)) : H (C n) t := by
  constructor
  · simpa only [Function.iterate_succ_apply] using h.1
  · intro j hj
    simpa only [Function.iterate_succ_apply] using h.2 (j+1) (by omega)

theorem H.cons {n t} (hn : n ≠ 1) (h : H (C n) t) : H n (t+1) := by
  constructor
  · simpa only [Function.iterate_succ_apply] using h.1
  · rintro (_ | j) hj
    · exact hn
    · simpa only [Function.iterate_succ_apply] using h.2 j (by omega)

theorem H.seg {n t} (hn : 0 < n) (h : H n t) :
    ∃ xs e u, Segment n 1 xs e u ∧ t = e + u := by
  induction t using Nat.strong_induction_on generalizing n with
  | ind t ih =>
    cases t with
    | zero =>
      have h1 : n = 1 := h.1
      subst n
      exact ⟨[], 0, 0, .nil _, rfl⟩
    | succ t =>
      have hn1 : n ≠ 1 := h.2 0 (by omega)
      have hn2 : 1 < n := by omega
      by_cases he : n % 2 = 0
      · have h' := h.shift
        rw [C, ite_eq_left he] at h'
        obtain ⟨xs, e, u, s, ht⟩ := ih t (by omega) (by omega) h'
        have hno : ¬ isOdd n := by unfold isOdd; omega
        refine ⟨n :: xs, e + 1, _, .cons hn2 ?_ s, ?_⟩
        · rw [ite_eq_right hno]
          omega
        · rw [ite_eq_right hno]
          omega
      · have h' := h.shift
        rw [C, ite_eq_right he] at h'
        cases t with
        | zero =>
          have hn' : 3*n+1 = 1 := h'.1
          omega
        | succ t =>
          have h'' := h'.shift
          rw [C, ite_eq_left (by omega : (3*n+1) % 2 = 0)] at h''
          obtain ⟨xs, e, u, s, ht⟩ := ih t (by omega) (by omega) h''
          have ho : isOdd n := by unfold isOdd; omega
          refine ⟨n :: xs, e + 1, _, .cons hn2 ?_ s, ?_⟩
          · rw [ite_eq_left ho]
            omega
          · rw [ite_eq_left ho]
            omega

def Window (n a : ℕ) : Prop :=
  ∃ u : ℕ, 6^u * n ≤ 2^a ∧ 3 * 2^a < 4 * (6^u * n)

theorem H.window (wide : Wide) {x n a : ℕ} (hn : 17 ≤ n) (hx : n ≤ x) (hx' : x ≤ n+1)
    (h : H x a) : Window n a := by
  obtain ⟨xs, e, u, s, rfl⟩ := H.seg (by omega) h
  have h₁ : 3^u * x ≤ 2^e := by simpa using s.affine_lower
  have h₂ := wide s (by omega)
  have h₃ := (Nat.mul_le_mul_left (3^u) hx).trans h₁
  have h₄ := h₂.trans_le (Nat.mul_le_mul_left (4*3^u) (by omega : x-1 ≤ n))
  refine ⟨u, ?_, ?_⟩
  · rw [show 6 = 2*3 by rfl, mul_pow, pow_add]
    simpa only [mul_assoc, mul_comm (2^e)] using Nat.mul_le_mul_left (2^u) h₃
  · rw [show 6 = 2*3 by rfl, mul_pow, pow_add]
    convert Nat.mul_lt_mul_of_pos_left h₄ (by positivity : 0 < 2^u) using 1 <;> ring

def Rep (d : ℕ) : Prop := ∃ x y : ℕ, d = 5*x+8*y

theorem rep_add5 {n} (h : Rep n) : Rep (n+5) := by
  obtain ⟨x,y,rfl⟩ := h
  exact ⟨x+1,y,by omega⟩

theorem rep_large (d : ℕ) (hd : 28 ≤ d) : Rep d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h : 33 ≤ d
    · have hh := rep_add5 (ih (d-5) (by omega) (by omega))
      rwa [Nat.sub_add_cancel (by omega : 5 ≤ d)] at hh
    interval_cases d
    · exact ⟨4,1,rfl⟩
    · exact ⟨1,3,rfl⟩
    · exact ⟨6,0,rfl⟩
    · exact ⟨3,2,rfl⟩
    · exact ⟨0,4,rfl⟩

def Regular (d : ℕ) : Prop := Rep d ∧ d ≠ 16

def smallTest (d j : ℕ) : Prop :=
  (3 * 6^j < 4 * 2^d ∧ 3 * 2^d < 4 * 6^j) →
    (d = 0 ∨ d = 5 ∨ d = 8 ∨ d = 10 ∨ d = 13 ∨ d = 18 ∨ d = 21 ∨ d = 23 ∨ d = 26)

instance (d j : ℕ) : Decidable (smallTest d j) := by
  unfold smallTest
  infer_instance

private theorem small_check : ∀ d : Fin 28, ∀ j : Fin 12, smallTest d j := by
  decide +kernel

theorem near_powers {d j : ℕ} (h₁ : 3 * 6^j < 4 * 2^d) (h₂ : 3 * 2^d < 4 * 6^j) :
    Regular d := by
  by_cases h : 28 ≤ d
  · exact ⟨rep_large _ h, by omega⟩
  have hj : j < 12 := by
    by_contra! hj
    have h₃ : 6^12 ≤ 6^j := Nat.pow_le_pow_right (by decide) hj
    have h₄ : 2^d ≤ 2^27 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h' := small_check ⟨d, by omega⟩ ⟨j, hj⟩ ⟨h₁, h₂⟩
  simp only at h'
  refine ⟨?_, by omega⟩
  rcases h' with h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst d
  · exact ⟨0,0,rfl⟩
  · exact ⟨1,0,rfl⟩
  · exact ⟨0,1,rfl⟩
  · exact ⟨2,0,rfl⟩
  · exact ⟨1,1,rfl⟩
  · exact ⟨2,1,rfl⟩
  · exact ⟨1,2,rfl⟩
  · exact ⟨3,1,rfl⟩
  · exact ⟨2,2,rfl⟩

theorem windows_regular {n a d : ℕ} (ha : Window n a) (hb : Window n (a+d)) :
    Regular d := by
  obtain ⟨u,ha₁,ha₂⟩ := ha
  obtain ⟨v,hb₁,hb₂⟩ := hb
  by_cases hv : v < u
  · have h : 6^v * n * 6 ≤ 6^u * n := by
      rw [mul_right_comm, ← pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hv)
    have h' : 2^a ≤ 2^(a+d) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : u ≤ v)
  rw [pow_add, mul_right_comm] at hb₁
  rw [pow_add (6 : ℕ), mul_right_comm (6^u)] at hb₂
  rw [pow_add] at hb₁ hb₂
  apply near_powers (j := j)
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ 6^u*n by omega)
    calc
      6^u*n*(3*6^j) = 3*(6^u*n*6^j) := by ring
      _ ≤ 3*(2^a*2^d) := Nat.mul_le_mul_left _ hb₁
      _ = 3*2^a*2^d := by ring
      _ < 4*(6^u*n)*2^d := Nat.mul_lt_mul_of_pos_right ha₂ (by positivity)
      _ = 6^u*n*(4*2^d) := by ring
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ 6^u*n by omega)
    calc
      6^u*n*(3*2^d) = 3*(6^u*n*2^d) := by ring
      _ ≤ 3*(2^a*2^d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha₁)
      _ < 4*(6^u*n*6^j) := hb₂
      _ = 6^u*n*(4*6^j) := by ring

theorem adjacent_regular (wide : Wide) {n a b : ℕ} (hn : 17 ≤ n) (ha : H n a)
    (hb : H (n+1) b) : Regular ((b : ℤ) - a).natAbs := by
  have h₁ := ha.window wide hn le_rfl (by omega)
  have h₂ := hb.window wide hn (by omega) le_rfl
  rcases le_total a b with h | h
  · apply windows_regular h₁
    convert h₂ using 2
    omega
  · apply windows_regular h₂
    convert h₁ using 2
    omega

end Strata

namespace Strata

def Small (n a b : ℕ) : Prop :=
    ((b = a+1) ↔ n=1) ∧ ((b = a+6) ↔ n=2) ∧
    ((b = a+16) ↔ n=8) ∧ ((b = a+3) ↔ (n=4 ∨ n=5))

def Cases (n a b : ℕ) : Prop :=
    Small n a b ∧
    (b ≠ a + 1 → b ≠ a + 3 → b ≠ a + 6 → Rep ((b : ℤ) - a).natAbs)

def table : ℕ → ℕ
  | 1 => 0
  | 2 => 1
  | 3 => 7
  | 4 => 2
  | 5 => 5
  | 6 => 8
  | 7 => 16
  | 8 => 3
  | 9 => 19
  | 10 => 6
  | 11 => 14
  | 12 => 9
  | 13 => 9
  | 14 => 17
  | 15 => 17
  | 16 => 4
  | _ => 12

private theorem short_check : ∀ i : Fin 17, C^[table (i.val+1)] (i.val+1) = 1 ∧
    ∀ j : Fin (table (i.val+1)), C^[j.val] (i.val+1) ≠ 1 := by
  decide +kernel

theorem short_hit {n : ℕ} (hn : 0 < n) (hn' : n ≤ 17) : H n (table n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := short_check ⟨m, by omega⟩
  exact ⟨h.1, fun j hj => h.2 ⟨j,hj⟩⟩

private theorem short_cases {n : ℕ} (hn : 0 < n) (hn' : n < 17) :
    Cases n (table n) (table (n+1)) := by
  have h : ∀ i : Fin 16, let a := table (i.val+1)
                         let b := table (i.val+2)
                         (((b = a+1) ↔ i.val+1 = 1) ∧ ((b = a+6) ↔ i.val+1=2) ∧
                           ((b = a+16) ↔ i.val+1=8) ∧ ((b = a+3) ↔ (i.val+1=4 ∨ i.val+1=5))) ∧
                         (b ≠ a+1 → b ≠ a+3 → b ≠ a+6 →
                            ∃ x y : Fin 4, ((b : ℤ)-a).natAbs = 5*x.val+8*y.val) := by
    decide +kernel
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  specialize h ⟨m, by omega⟩
  refine ⟨h.1, fun h1 h3 h6 => ?_⟩
  obtain ⟨x,y,hxy⟩ := h.2 h1 h3 h6
  exact ⟨x,y,hxy⟩

theorem classify (wide : Wide) {n a b : ℕ} (hn : 0 < n) (ha : H n a) (hb : H (n+1) b) :
    Cases n a b := by
  rcases lt_or_ge n 17 with h|h
  · rw [ha.unique (short_hit hn (by omega)), hb.unique (short_hit (by omega) (by omega))]
    exact short_cases hn h
  obtain ⟨hr,h16⟩ := adjacent_regular wide h ha hb
  refine ⟨?_,fun _ _ _ => hr⟩
  obtain ⟨x,y,hxy⟩ := hr
  unfold Small
  omega

noncomputable def attempts (n : ℕ) : Option ℕ := by
  classical
  exact if n = 0 then none
    else if ∃ k : ℕ, C^[k] n = 1 then some (sInf {k : ℕ | C^[k] n = 1}) else none

noncomputable def diff (n : ℕ) : Option ℤ :=
  if n = 0 then none
  else match attempts (n+1), attempts n with
       | some b, some a => some ((b : ℤ) - a)
       | _, _ => none

theorem inf_hit {n : ℕ} (h : ∃ k, C^[k] n = 1) :
    H n (sInf {k : ℕ | C^[k] n = 1}) := by
  let s := {k : ℕ | C^[k] n = 1}
  refine ⟨Nat.sInf_mem (s := s) h, fun j hj he => ?_⟩
  exact (not_le.mpr hj) (Nat.sInf_le (s := s) he)

theorem attempts_eq {n a : ℕ} (hn : 0 < n) : attempts n = some a ↔ H n a := by
  classical
  unfold attempts
  rw [ite_eq_right hn.ne']
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ inf_hit h, fun h' => (inf_hit h).unique h'⟩
  next h => exact ⟨by simp, fun hh => (h ⟨a,hh.1⟩).elim⟩

theorem diff_hits {n : ℕ} {v : ℤ} (hn : 0 < n) (h : diff n = some v) :
    ∃ a b, H n a ∧ H (n+1) b ∧ v = (b : ℤ) - a := by
  unfold diff at h
  rw [ite_eq_right hn.ne'] at h
  cases ha : attempts n <;> cases hb : attempts (n+1) <;> simp [ha,hb] at h
  exact ⟨_,_,(attempts_eq hn).mp ha,(attempts_eq (by omega)).mp hb,h.symm⟩

theorem short_diff {n : ℕ} (hn : 0 < n) (hs : n < 17) :
    diff n = some ((table (n+1) : ℤ) - table n) := by
  have h₁ := (attempts_eq hn).mpr (short_hit hn (by omega))
  have h₂ := (attempts_eq (Nat.succ_pos n)).mpr (short_hit (by omega) (by omega))
  unfold diff
  rw [ite_eq_right hn.ne',h₁,h₂]

theorem goal_three (wide : Wide) :
    ∀ n : ℕ, ∀ v : ℤ, 0 < n → diff n = some v → (v ≠ 1 ∧ v ≠ 3 ∧ v ≠ 6) →
      ∃ x y : ℕ, v.natAbs = 5*x+8*y := by
  intro n v hn hv he
  obtain ⟨a,b,ha,hb,rfl⟩ := diff_hits hn hv
  exact (classify wide hn ha hb).2 (by omega) (by omega) (by omega)

def indices (v : ℤ) : Set ℕ := {n | 0 < n ∧ diff n = some v}

theorem goal_two (wide : Wide) :
    indices 1 = {1} ∧ indices 6 = {2} ∧ indices 16 = {8} ∧ indices 3 = {4,5} := by
  have exc (n : ℕ) (v : ℤ) (hv : n ∈ indices v) :
      (v = 1 → n = 1) ∧ (v = 6 → n = 2) ∧ (v = 16 → n = 8) ∧ (v = 3 → n = 4 ∨ n = 5) := by
    obtain ⟨a,b,ha,hb,rfl⟩ := diff_hits hv.1 hv.2
    have hc := (classify wide hv.1 ha hb).1
    unfold Small at hc
    omega
  refine ⟨Set.ext (fun n => ⟨fun hv => (exc n 1 hv).1 rfl, ?_⟩),
    Set.ext (fun n => ⟨fun hv => (exc n 6 hv).2.1 rfl, ?_⟩),
    Set.ext (fun n => ⟨fun hv => (exc n 16 hv).2.2.1 rfl, ?_⟩),
    Set.ext (fun n => ⟨fun hv => (exc n 3 hv).2.2.2 rfl, ?_⟩)⟩
  all_goals
    simp only [Set.mem_singleton_iff,Set.mem_insert_iff]
    intro he
    first | subst n | rcases he with rfl | rfl
    all_goals exact ⟨by decide,short_diff (by decide) (by decide)⟩

def run (k x : ℕ) : ℕ := Nat.rec x (fun _ y => C y) k

theorem run_eq (k x : ℕ) : run k x = C^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

theorem adjacent (wide : Wide) :
    ∀ n a b : ℕ, 0 < n → (run a n = 1 ∧ ∀ j < a, run j n ≠ 1) →
      (run b (n+1) = 1 ∧ ∀ j < b, run j (n+1) ≠ 1) →
      (((b = a+1) ↔ n=1) ∧ ((b = a+6) ↔ n=2) ∧ ((b = a+16) ↔ n=8) ∧
        ((b = a+3) ↔ (n=4 ∨ n=5))) := by
  simp only [run_eq]
  intro n a b hn ha hb
  exact (classify wide hn ha hb).1

end Strata

end A153330Goal3Proof
