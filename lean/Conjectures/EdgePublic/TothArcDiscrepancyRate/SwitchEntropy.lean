import Mathlib

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy

open scoped BigOperators Matrix
open Finset Function

/-!
# Finite Bernoulli Switch Networks, Relative Entropy Bounds, and Discrete-Time Dirichlet Dissipation

Pure Mathlib formalization (finite sums and finite-dimensional matrices only):
1. Finite port-wired Bernoulli switch circuits, Section 1 relative entropy bounds (4), (3), (5),
   and layered discrete-time torus instantiation with soft and hard pins.
2. Discrete-time Dirichlet dissipation: L2 swap-step identity, convex truncation dissipation (Q6),
   and Section 2 hitting/Dirichlet identities (6) and (7).
-/

abbrev Cfg (M : ℕ) := Fin M → Bool
abbrev Assgn (M : ℕ) := Fin M → Option Bool

section BernoulliWeights

def bitProb (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

def prodWeight {M : ℕ} (p : Fin M → ℝ) (ω : Cfg M) : ℝ :=
  ∏ k : Fin M, bitProb (p k) (ω k)

def flipBit {M : ℕ} (ω : Cfg M) (k : Fin M) : Cfg M := update ω k (!ω k)

def cyl {M : ℕ} (a : Assgn M) : Finset (Cfg M) :=
  univ.filter (fun ω => ∀ k b, a k = some b → ω k = b)

lemma bitProb_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (b : Bool) : 0 ≤ bitProb q b := by
  cases b <;> simp [bitProb] <;> linarith

lemma bitProb_sum (q : ℝ) : bitProb q false + bitProb q true = 1 := by simp [bitProb]

lemma prodWeight_nonneg {M : ℕ} {p : Fin M → ℝ}
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (ω : Cfg M) : 0 ≤ prodWeight p ω :=
  prod_nonneg (fun k _ => bitProb_nonneg (hp k).1 (hp k).2 (ω k))

lemma flipBit_self {M : ℕ} (ω : Cfg M) (k : Fin M) : flipBit ω k k = !ω k := by simp [flipBit]

lemma flipBit_ne {M : ℕ} (ω : Cfg M) {k j : Fin M} (h : j ≠ k) : flipBit ω k j = ω j := by
  simp [flipBit, h]

lemma flipBit_involutive {M : ℕ} (k : Fin M) : Involutive (fun ω : Cfg M => flipBit ω k) := by
  intro ω; funext j; by_cases h : j = k
  · subst h; simp [flipBit]
  · simp [flipBit, h]

lemma prodWeight_flipBit_mul {M : ℕ} (p : Fin M → ℝ) (ω : Cfg M) (k : Fin M) :
    prodWeight p (flipBit ω k) * bitProb (p k) (ω k) =
      prodWeight p ω * bitProb (p k) (!ω k) := by
  unfold prodWeight
  rw [← mul_prod_erase univ _ (mem_univ k), ← mul_prod_erase univ _ (mem_univ k)]
  have hr : ∏ x ∈ univ.erase k, bitProb (p x) (flipBit ω k x) =
      ∏ x ∈ univ.erase k, bitProb (p x) (ω x) :=
    prod_congr rfl (fun x hx => by rw [flipBit_ne ω (ne_of_mem_erase hx)])
  rw [flipBit_self, hr]; ring

lemma mem_cyl_iff {M : ℕ} {a : Assgn M} {ω : Cfg M} :
    ω ∈ cyl a ↔ ∀ k b, a k = some b → ω k = b := by simp [cyl]

lemma cyl_none {M : ℕ} : cyl (fun _ : Fin M => (none : Option Bool)) = univ := by ext ω; simp [cyl]

lemma flipBit_mem_cyl_iff {M : ℕ} {a : Assgn M} {k : Fin M} (hk : a k = none) (ω : Cfg M) :
    flipBit ω k ∈ cyl a ↔ ω ∈ cyl a := by
  simp only [mem_cyl_iff]
  refine ⟨fun h j b hj => ?_, fun h j b hj => ?_⟩
  · have hjk : j ≠ k := fun e => by subst e; simp [hk] at hj
    rw [← flipBit_ne ω hjk]; exact h j b hj
  · have hjk : j ≠ k := fun e => by subst e; simp [hk] at hj
    rw [flipBit_ne ω hjk]; exact h j b hj

lemma cyl_update {M : ℕ} (a : Assgn M) {k : Fin M} (hk : a k = none) (b : Bool) :
    cyl (update a k (some b)) = (cyl a).filter (fun ω => ω k = b) := by
  ext ω; simp only [mem_cyl_iff, mem_filter]
  refine ⟨fun h => ⟨fun j b' hj => ?_, h k b (by simp)⟩, fun ⟨h1, h2⟩ j b' hj => ?_⟩
  · have hjk : j ≠ k := fun e => by subst e; simp [hk] at hj
    exact h j b' (by simp [hjk, hj])
  · by_cases hjk : j = k
    · subst hjk; simp only [update_self, Option.some.injEq] at hj; exact hj ▸ h2
    · simp only [update_of_ne hjk] at hj; exact h1 j b' hj

lemma sum_cyl_prodWeight : ∀ {M : ℕ} (p : Fin M → ℝ) (a : Assgn M),
    ∑ ω ∈ cyl a, prodWeight p ω =
      ∏ k : Fin M, match a k with | none => (1 : ℝ) | some b => bitProb (p k) b
  | 0, p, a => by
    have h : cyl a = univ := by ext ω; simp [cyl]
    rw [h]; simp [prodWeight]
  | M + 1, p, a => by
    let e : (Bool × Cfg M) ≃ Cfg (M + 1) :=
      { toFun := fun x => Fin.cons x.1 x.2, invFun := fun ω => (ω 0, fun i => ω i.succ),
        left_inv := fun ⟨_, _⟩ => by ext <;> simp,
        right_inv := fun ω => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    let a' : Assgn M := fun i => a i.succ; let p' : Fin M → ℝ := fun i => p i.succ
    have hsplit : ∑ ω ∈ cyl a, prodWeight p ω =
        ∑ x : Bool × Cfg M, if e x ∈ cyl a then prodWeight p (e x) else 0 := by
      have h1 : ∑ ω ∈ cyl a, prodWeight p ω = ∑ ω : Cfg (M + 1), if ω ∈ cyl a then prodWeight p ω else 0 := by
        rw [sum_ite_mem univ (cyl a), univ_inter]
      rw [h1]; exact Fintype.sum_equiv e.symm _ _ (fun ω => by rw [e.apply_symm_apply])
    rw [hsplit, Fintype.sum_prod_type]
    have hterm : ∀ b t, (if e (b, t) ∈ cyl a then prodWeight p (e (b, t)) else 0) =
        (match a 0 with | none => bitProb (p 0) b | some b0 => if b = b0 then bitProb (p 0) b else 0) *
        (if t ∈ cyl a' then prodWeight p' t else 0) := by
      intro b t
      have hpw : prodWeight p (e (b, t)) = bitProb (p 0) b * prodWeight p' t := by
        unfold prodWeight; rw [Fin.prod_univ_succ]; simp [e, p']
      have hm : e (b, t) ∈ cyl a ↔ (∀ b0, a 0 = some b0 → b = b0) ∧ t ∈ cyl a' := by
        simp only [mem_cyl_iff]
        exact ⟨fun h => ⟨fun b0 h0 => h 0 b0 h0, fun i bi hi => h i.succ bi hi⟩,
          fun ⟨h0, ht⟩ k bk hk => Fin.cases (fun h' => h0 bk h') (fun i hi => ht i bk hi) k hk⟩
      cases h0 : a 0 with
      | none =>
        have h' : e (b, t) ∈ cyl a ↔ t ∈ cyl a' := by rw [hm]; simp [h0]
        by_cases ht : t ∈ cyl a' <;> simp [h', ht, hpw]
      | some b0 =>
        have h' : e (b, t) ∈ cyl a ↔ b = b0 ∧ t ∈ cyl a' := by rw [hm]; simp [h0]
        dsimp only; by_cases hb : b = b0
        · subst hb; by_cases ht : t ∈ cyl a' <;> simp [h', ht, hpw]
        · have hn : e (b, t) ∉ cyl a := fun h => hb (h'.mp h).1
          simp [hn, hb]
    simp_rw [hterm, ← mul_sum]
    rw [show ∑ t : Cfg M, (if t ∈ cyl a' then prodWeight p' t else 0) = ∑ t ∈ cyl a', prodWeight p' t by
      rw [sum_ite_mem univ (cyl a'), univ_inter], sum_cyl_prodWeight p' a', Fin.prod_univ_succ]
    cases h0 : a 0 with
    | none =>
      simp only [one_mul, Fintype.sum_bool, a', p']
      linear_combination (∏ x : Fin M, match a x.succ with | none => (1 : ℝ) | some b => bitProb (p x.succ) b) * bitProb_sum (p 0)
    | some b0 => cases b0 <;> simp [a', p']

lemma sum_prodWeight_eq_one {M : ℕ} (p : Fin M → ℝ) : ∑ ω : Cfg M, prodWeight p ω = 1 := by
  have h := sum_cyl_prodWeight p (fun _ => none); rw [cyl_none] at h; simpa using h

end BernoulliWeights

section EntropyBasics

noncomputable def klDiv {α : Type*} [Fintype α] (ν μ : α → ℝ) : ℝ :=
  ∑ x : α, ν x * Real.log (ν x / μ x)

def pushforward {α β : Type*} [Fintype α] [DecidableEq β] (ν : α → ℝ) (f : α → β) : β → ℝ :=
  fun y => ∑ x ∈ univ.filter (fun x => f x = y), ν x

lemma pushforward_nonneg {α β : Type*} [Fintype α] [DecidableEq β]
    {ν : α → ℝ} (hν : ∀ x, 0 ≤ ν x) (f : α → β) (y : β) : 0 ≤ pushforward ν f y :=
  sum_nonneg (fun x _ => hν x)

lemma sum_pushforward {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (ν : α → ℝ) (f : α → β) : ∑ y : β, pushforward ν f y = ∑ x : α, ν x := by
  unfold pushforward; rw [← sum_fiberwise_of_maps_to (g := f) (t := univ) (fun _ _ => mem_univ _)]

lemma pushforward_abs_cont {α β : Type*} [Fintype α] [DecidableEq β]
    {ν μ : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hac : ∀ x, μ x = 0 → ν x = 0)
    (f : α → β) (y : β) (h0 : pushforward μ f y = 0) : pushforward ν f y = 0 :=
  sum_eq_zero (fun x hx => hac x ((sum_eq_zero_iff_of_nonneg (fun z _ => hμ z)).mp h0 x hx))

noncomputable def stepKLTerm (N0 N1 D0 D1 : ℝ) : ℝ :=
  N0 * Real.log ((N0 / (N0 + N1)) / (D0 / (D0 + D1))) +
  N1 * Real.log ((N1 / (N0 + N1)) / (D1 / (D0 + D1)))

lemma log_sum_ineq {α : Type*} (S : Finset α) {ν μ : α → ℝ}
    (hν : ∀ x ∈ S, 0 ≤ ν x) (hμ : ∀ x ∈ S, 0 ≤ μ x) (hac : ∀ x ∈ S, μ x = 0 → ν x = 0) :
    (∑ x ∈ S, ν x) * Real.log ((∑ x ∈ S, ν x) / (∑ x ∈ S, μ x)) ≤
      ∑ x ∈ S, ν x * Real.log (ν x / μ x) := by
  set A := ∑ x ∈ S, ν x; set B := ∑ x ∈ S, μ x
  have hA0 : 0 ≤ A := sum_nonneg hν; have hB0 : 0 ≤ B := sum_nonneg hμ
  by_cases hAz : A = 0
  · rw [hAz, zero_mul, sum_eq_zero (fun x hx => by simp [(sum_eq_zero_iff_of_nonneg hν).mp hAz x hx])]
  · have hAp : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAz)
    have hBp : 0 < B := lt_of_le_of_ne hB0 (Ne.symm fun hBz =>
      hAz (sum_eq_zero (fun x hx => hac x hx ((sum_eq_zero_iff_of_nonneg hμ).mp hBz x hx))))
    suffices h : ∑ x ∈ S, (ν x * Real.log (A / B) - ν x * Real.log (ν x / μ x)) ≤ 0 by
      rw [sum_sub_distrib, ← sum_mul] at h; linarith
    calc ∑ x ∈ S, (ν x * Real.log (A / B) - ν x * Real.log (ν x / μ x))
        ≤ ∑ x ∈ S, ((A / B) * μ x - ν x) := sum_le_sum (fun x hx => by
          by_cases hz : ν x = 0
          · simp only [hz, zero_mul, sub_zero]; exact mul_nonneg (div_nonneg hA0 hB0) (hμ x hx)
          · have hνp : 0 < ν x := lt_of_le_of_ne (hν x hx) (Ne.symm hz)
            have hμp : 0 < μ x := lt_of_le_of_ne (hμ x hx) (Ne.symm fun h => hz (hac x hx h))
            rw [← mul_sub, ← Real.log_div (div_pos hAp hBp).ne' (div_pos hνp hμp).ne']
            calc ν x * Real.log ((A / B) / (ν x / μ x))
                ≤ ν x * ((A / B) / (ν x / μ x) - 1) :=
                  mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (div_pos hAp hBp) (div_pos hνp hμp))) hνp.le
              _ = (A / B) * μ x - ν x := by field_simp [hνp.ne', hμp.ne', hBp.ne'])
      _ = (A / B) * B - A := by rw [sum_sub_distrib, ← mul_sum]
      _ = 0 := by field_simp [hBp.ne']; ring

lemma two_term_kl_eq {N0 N1 D0 D1 : ℝ} (hN0 : 0 ≤ N0) (hN1 : 0 ≤ N1) (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1)
    (hac0 : D0 = 0 → N0 = 0) (hac1 : D1 = 0 → N1 = 0) :
    N0 * Real.log (N0 / D0) + N1 * Real.log (N1 / D1) =
      (N0 + N1) * Real.log ((N0 + N1) / (D0 + D1)) + stepKLTerm N0 N1 D0 D1 := by
  unfold stepKLTerm
  have hp : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → (c = 0 → a = 0) →
      a * Real.log (a / c) = a * Real.log ((a + b) / (c + d)) + a * Real.log ((a / (a + b)) / (c / (c + d))) := by
    intro a b c d ha hb hc hd hac
    by_cases hz : a = 0
    · simp [hz]
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
      have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm fun h => hz (hac h))
      have hab : 0 < a + b := by linarith
      have hcd : 0 < c + d := by linarith
      rw [← mul_add, ← Real.log_mul (div_pos hab hcd).ne' (div_pos (div_pos hap hab) (div_pos hcp hcd)).ne']
      congr 2; field_simp [hab.ne', hcd.ne', hcp.ne']
  have h0 := hp N0 N1 D0 D1 hN0 hN1 hD0 hD1 hac0
  have h1 := hp N1 N0 D1 D0 hN1 hN0 hD1 hD0 hac1
  rw [add_comm N1 N0, add_comm D1 D0] at h1; linarith

lemma stepKLTerm_nonneg {N0 N1 D0 D1 : ℝ} (hN0 : 0 ≤ N0) (hN1 : 0 ≤ N1) (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1)
    (hac0 : D0 = 0 → N0 = 0) (hac1 : D1 = 0 → N1 = 0) : 0 ≤ stepKLTerm N0 N1 D0 D1 := by
  have hls := log_sum_ineq (univ : Finset Bool) (ν := fun b => if b then N1 else N0)
    (μ := fun b => if b then D1 else D0) (fun b _ => by cases b <;> simpa)
    (fun b _ => by cases b <;> simpa) (fun b _ h => by cases b <;> simp at h ⊢; exact hac0 h; exact hac1 h)
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] at hls
  rw [add_comm N1 N0, add_comm D1 D0] at hls
  linarith [two_term_kl_eq hN0 hN1 hD0 hD1 hac0 hac1]

lemma bernoulli_cross_nonpos {p r0 r1 : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1)
    (hrsum : r0 + r1 = 1) (h0 : 0 < 1 - p → 0 < r0) (h1 : 0 < p → 0 < r1) :
    (1 - p) * Real.log (r0 / (1 - p)) + p * Real.log (r1 / p) ≤ 0 := by
  have ht : ∀ q r : ℝ, 0 ≤ q → 0 ≤ r → (0 < q → 0 < r) → q * Real.log (r / q) ≤ r - q := by
    intro q r hq hr hqr; by_cases hz : q = 0
    · simp [hz, hr]
    · have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
      calc q * Real.log (r / q) ≤ q * (r / q - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hqr hqp) hqp)) hqp.le
        _ = r - q := by field_simp [hqp.ne']
  linarith [ht (1 - p) r0 (by linarith) hr0 h0, ht p r1 hp0 hr1 h1]

lemma gibbs_variational_ineq {α : Type*} [Fintype α] {ν μ w : α → ℝ}
    (hν : ∀ x, 0 ≤ ν x) (hμ : ∀ x, 0 ≤ μ x) (hw : ∀ x, 0 ≤ w x) (hνsum : ∑ x : α, ν x = 1)
    (hac : ∀ x, μ x = 0 → ν x = 0) (hwpos : ∀ x, 0 < ν x → 0 < w x) :
    (∑ x : α, ν x * Real.log (w x)) - klDiv ν μ ≤ Real.log (∑ x : α, μ x * w x) := by
  set E := ∑ x : α, μ x * w x
  have hEp : 0 < E := by
    have hex : ∃ x : α, 0 < ν x := by
      by_contra h; push Not at h; linarith [sum_eq_zero (s := univ) (fun x _ => le_antisymm (h x) (hν x))]
    rcases hex with ⟨x0, hx0⟩
    exact lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (hμ x0) (Ne.symm fun h => hx0.ne' (hac x0 h))) (hwpos x0 hx0))
      (single_le_sum (fun x _ => mul_nonneg (hμ x) (hw x)) (mem_univ x0))
  unfold klDiv
  suffices h : ∑ x : α, (ν x * Real.log (w x) - ν x * Real.log (ν x / μ x) - ν x * Real.log E) ≤ 0 by
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, hνsum, one_mul] at h; linarith
  calc ∑ x : α, (ν x * Real.log (w x) - ν x * Real.log (ν x / μ x) - ν x * Real.log E)
      ≤ ∑ x : α, ((μ x * w x) / E - ν x) := sum_le_sum (fun x _ => by
        by_cases hz : ν x = 0
        · simp only [hz, zero_mul, sub_zero]; exact div_nonneg (mul_nonneg (hμ x) (hw x)) hEp.le
        · have hνp : 0 < ν x := lt_of_le_of_ne (hν x) (Ne.symm hz)
          have hμp : 0 < μ x := lt_of_le_of_ne (hμ x) (Ne.symm fun h => hz (hac x h))
          have hwp : 0 < w x := hwpos x hνp
          have hlog : Real.log (w x) - Real.log (ν x / μ x) - Real.log E = Real.log ((μ x * w x) / (E * ν x)) := by
            rw [Real.log_div hνp.ne' hμp.ne', Real.log_div (mul_pos hμp hwp).ne' (mul_pos hEp hνp).ne',
                Real.log_mul hμp.ne' hwp.ne', Real.log_mul hEp.ne' hνp.ne']; ring
          rw [← mul_sub, ← mul_sub, hlog]
          calc ν x * Real.log ((μ x * w x) / (E * ν x))
              ≤ ν x * ((μ x * w x) / (E * ν x) - 1) :=
                mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (mul_pos hμp hwp) (mul_pos hEp hνp))) hνp.le
            _ = (μ x * w x) / E - ν x := by field_simp [hνp.ne', hEp.ne'])
    _ = (∑ x : α, μ x * w x) / E - ∑ x : α, ν x := by rw [sum_sub_distrib, ← sum_div]
    _ = 0 := by rw [div_self hEp.ne', hνsum, sub_self]

end EntropyBasics

section FirstReturn

variable {Port : Type*} [Fintype Port] [DecidableEq Port]

omit [DecidableEq Port] in
lemma exists_first_return (σ : Equiv.Perm Port) (P : Finset Port) (i : P) :
    ∃ n : ℕ, 0 < n ∧ (σ^[n] i.1) ∈ P := by
  rcases isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite σ) with ⟨n, hn0, hpow⟩
  refine ⟨n, hn0, ?_⟩
  have hEq : (σ^[n]) i.1 = (σ ^ n) i.1 := by rw [Equiv.Perm.coe_pow]
  rw [hEq, hpow]; exact i.2

noncomputable def hitTime (σ : Equiv.Perm Port) (P : Finset Port) (i : P) : ℕ :=
  Nat.find (exists_first_return σ P i)

lemma hitTime_pos (σ : Equiv.Perm Port) (P : Finset Port) (i : P) : 0 < hitTime σ P i :=
  (Nat.find_spec (exists_first_return σ P i)).1

lemma hitTime_mem (σ : Equiv.Perm Port) (P : Finset Port) (i : P) : (σ^[hitTime σ P i] i.1) ∈ P :=
  (Nat.find_spec (exists_first_return σ P i)).2

lemma not_mem_of_lt_hitTime (σ : Equiv.Perm Port) (P : Finset Port) (i : P)
    {r : ℕ} (hr0 : 0 < r) (hr : r < hitTime σ P i) : (σ^[r] i.1) ∉ P := fun hmem =>
  Nat.not_lt_of_ge (Nat.find_min' (exists_first_return σ P i) ⟨hr0, hmem⟩) hr

lemma hitTime_eq_of_spec (σ : Equiv.Perm Port) (P : Finset Port) (i : P) {n : ℕ}
    (hn0 : 0 < n) (hn : (σ^[n] i.1) ∈ P) (hmin : ∀ r, 0 < r → r < n → (σ^[r] i.1) ∉ P) :
    hitTime σ P i = n :=
  le_antisymm (Nat.find_min' (exists_first_return σ P i) ⟨hn0, hn⟩)
    (le_of_not_gt fun hlt => hmin _ (hitTime_pos σ P i) hlt (hitTime_mem σ P i))

lemma iterate_injOn_hitTime (σ : Equiv.Perm Port) (P : Finset Port) (i : P) :
    Set.InjOn (fun r : ℕ => σ^[r] i.1) (Set.Iio (hitTime σ P i)) := by
  intro r hr s hs heq
  wlog hle : r ≤ s generalizing r s
  · exact (this hs hr heq.symm (le_of_not_ge hle)).symm
  by_contra hne
  have hlt : r < s := lt_of_le_of_ne hle hne
  have hstep : σ^[s - r] i.1 = i.1 := by
    apply σ.injective.iterate r
    rw [← iterate_add_apply, Nat.add_sub_cancel' hle]; exact heq.symm
  have hnot := not_mem_of_lt_hitTime σ P i (Nat.sub_pos_of_lt hlt) (by change s < _ at hs; omega)
  rw [hstep] at hnot; exact hnot i.2

lemma hitTime_le_card (σ : Equiv.Perm Port) (P : Finset Port) (i : P) :
    hitTime σ P i ≤ Fintype.card Port := by
  have hc : ((range (hitTime σ P i)).image (fun r => σ^[r] i.1)).card = hitTime σ P i := by
    rw [card_image_of_injOn (fun r hr s hs => iterate_injOn_hitTime σ P i (mem_range.mp hr) (mem_range.mp hs)), card_range]
  rw [← hc]; exact card_le_univ _

noncomputable def firstReturnFun (σ : Equiv.Perm Port) (P : Finset Port) (i : P) : P :=
  ⟨σ^[hitTime σ P i] i.1, hitTime_mem σ P i⟩

lemma firstReturnFun_injective (σ : Equiv.Perm Port) (P : Finset Port) :
    Injective (firstReturnFun σ P) := by
  intro i j hij
  wlog hle : hitTime σ P i ≤ hitTime σ P j generalizing i j
  · exact (this hij.symm (le_of_not_ge hle)).symm
  have hcancel : i.1 = σ^[hitTime σ P j - hitTime σ P i] j.1 := by
    apply σ.injective.iterate (hitTime σ P i)
    rw [← iterate_add_apply, Nat.add_sub_cancel' hle]; exact congrArg Subtype.val hij
  by_cases hlt : hitTime σ P i < hitTime σ P j
  · exfalso
    have hnot := not_mem_of_lt_hitTime σ P j (Nat.sub_pos_of_lt hlt) (Nat.sub_lt (hitTime_pos σ P j) (hitTime_pos σ P i))
    rw [← hcancel] at hnot; exact hnot i.2
  · rw [le_antisymm hle (le_of_not_gt hlt), Nat.sub_self] at hcancel; exact Subtype.ext hcancel

noncomputable def firstReturnPerm (σ : Equiv.Perm Port) (P : Finset Port) : Equiv.Perm P :=
  Equiv.ofBijective (firstReturnFun σ P) ((Finite.injective_iff_bijective).mp (firstReturnFun_injective σ P))

@[simp]
lemma firstReturnPerm_apply_val (σ : Equiv.Perm Port) (P : Finset Port) (i : P) :
    (firstReturnPerm σ P i).1 = σ^[hitTime σ P i] i.1 := rfl

noncomputable def arcPortSet (σ : Equiv.Perm Port) (P : Finset Port) (i : P) : Finset Port :=
  (range (hitTime σ P i)).image (fun r => σ^[r] i.1)

lemma arcPortSet_disjoint (σ : Equiv.Perm Port) (P : Finset Port) {i j : P} (hij : i ≠ j) :
    Disjoint (arcPortSet σ P i) (arcPortSet σ P j) := by
  rw [disjoint_left]; intro x hxi hxj
  rcases mem_image.mp hxi with ⟨r, hr, rfl⟩; rcases mem_image.mp hxj with ⟨s, hs, hEq⟩
  rw [mem_range] at hr hs
  have haux : ∀ (a b : P) (u v : ℕ), a ≠ b → u < hitTime σ P a → v < hitTime σ P b →
      u ≤ v → σ^[v] b.1 = σ^[u] a.1 → False := by
    intro a b u v hab _ hv huv heq
    have hcancel : a.1 = σ^[v - u] b.1 := by
      apply σ.injective.iterate u; rw [← iterate_add_apply, Nat.add_sub_cancel' huv]; exact heq.symm
    by_cases hlt : u < v
    · have hnot := not_mem_of_lt_hitTime σ P b (Nat.sub_pos_of_lt hlt) (by omega)
      rw [← hcancel] at hnot; exact hnot a.2
    · rw [le_antisymm huv (le_of_not_gt hlt), Nat.sub_self] at hcancel; exact hab (Subtype.ext hcancel)
  rcases le_total r s with hle | hle
  · exact haux i j r s hij hr hs hle hEq
  · exact haux j i s r hij.symm hs hr hle hEq.symm

end FirstReturn

section SwitchNetworkDef

structure SwitchNetwork (Port : Type*) [Fintype Port] [DecidableEq Port] (M : ℕ) where
  sw : Fin M → Port × Port
  sw_ne : ∀ k, (sw k).1 ≠ (sw k).2
  sw_disjoint : ∀ k₁ k₂, k₁ ≠ k₂ →
    (sw k₁).1 ≠ (sw k₂).1 ∧ (sw k₁).1 ≠ (sw k₂).2 ∧ (sw k₁).2 ≠ (sw k₂).1 ∧ (sw k₁).2 ≠ (sw k₂).2
  wire : Equiv.Perm Port
  pins : Finset Port
  pins_nonempty : pins.Nonempty

namespace SwitchNetwork

variable {Port : Type*} [Fintype Port] [DecidableEq Port] {M : ℕ}

def portSwitch (N : SwitchNetwork Port M) (x : Port) : Option (Fin M) :=
  (List.finRange M).find? (fun k => decide (x = (N.sw k).1 ∨ x = (N.sw k).2))

def otherPort (N : SwitchNetwork Port M) (k : Fin M) (x : Port) : Port :=
  if x = (N.sw k).1 then (N.sw k).2 else if x = (N.sw k).2 then (N.sw k).1 else x

lemma portSwitch_eq_some_iff (N : SwitchNetwork Port M) (x : Port) (k : Fin M) :
    N.portSwitch x = some k ↔ x = (N.sw k).1 ∨ x = (N.sw k).2 := by
  unfold portSwitch
  refine ⟨fun h => by simpa using List.find?_some h, fun hmem => ?_⟩
  have his : ((List.finRange M).find? (fun k => decide (x = (N.sw k).1 ∨ x = (N.sw k).2))).isSome = true :=
    List.find?_isSome.mpr ⟨k, List.mem_finRange k, by simpa using hmem⟩
  rcases Option.isSome_iff_exists.mp his with ⟨j, hj⟩
  have hj_mem : x = (N.sw j).1 ∨ x = (N.sw j).2 := by simpa using List.find?_some hj
  have hjk : j = k := by
    by_contra hne; have hd := N.sw_disjoint j k hne
    rcases hj_mem with rfl | rfl <;> rcases hmem with h1 | h2 <;> tauto
  simpa [hjk] using hj

lemma otherPort_involutive (N : SwitchNetwork Port M) (k : Fin M) (x : Port) :
    N.otherPort k (N.otherPort k x) = x := by
  unfold otherPort; by_cases h1 : x = (N.sw k).1
  · subst h1; simp [Ne.symm (N.sw_ne k)]
  · by_cases h2 : x = (N.sw k).2
    · subst h2; simp
    · simp [h1, h2]

lemma portSwitch_otherPort (N : SwitchNetwork Port M) {k : Fin M} {x : Port}
    (hx : N.portSwitch x = some k) : N.portSwitch (N.otherPort k x) = some k := by
  rw [portSwitch_eq_some_iff] at hx ⊢; unfold otherPort
  rcases hx with rfl | rfl <;> simp [Ne.symm (N.sw_ne k)]

def switchStepFun (N : SwitchNetwork Port M) (ω : Cfg M) (x : Port) : Port :=
  match N.portSwitch x with
  | none => x
  | some k => if ω k then N.otherPort k x else x

lemma switchStepFun_involutive (N : SwitchNetwork Port M) (ω : Cfg M) :
    Involutive (N.switchStepFun ω) := by
  intro x; unfold switchStepFun
  cases hx : N.portSwitch x with
  | none => simp [hx]
  | some k =>
    by_cases hω : ω k = true
    · simp only [hω, ↓reduceIte, N.portSwitch_otherPort hx]; exact N.otherPort_involutive k x
    · simp [hω, hx]

def switchStep (N : SwitchNetwork Port M) (ω : Cfg M) : Equiv.Perm Port :=
  (N.switchStepFun_involutive ω).toPerm

def stepPerm (N : SwitchNetwork Port M) (ω : Cfg M) : Equiv.Perm Port :=
  (N.switchStep ω).trans N.wire

lemma stepPerm_apply (N : SwitchNetwork Port M) (ω : Cfg M) (x : Port) :
    N.stepPerm ω x = N.wire (N.switchStepFun ω x) := rfl

lemma stepPerm_flipBit_fst (N : SwitchNetwork Port M) (ω : Cfg M) (k : Fin M) :
    N.stepPerm (flipBit ω k) (N.sw k).1 = N.stepPerm ω (N.sw k).2 := by
  have h1 := (N.portSwitch_eq_some_iff (N.sw k).1 k).mpr (Or.inl rfl)
  have h2 := (N.portSwitch_eq_some_iff (N.sw k).2 k).mpr (Or.inr rfl)
  simp only [stepPerm_apply, switchStepFun, h1, h2, flipBit_self, otherPort, Ne.symm (N.sw_ne k), ↓reduceIte]
  cases ω k <;> simp

lemma stepPerm_flipBit_snd (N : SwitchNetwork Port M) (ω : Cfg M) (k : Fin M) :
    N.stepPerm (flipBit ω k) (N.sw k).2 = N.stepPerm ω (N.sw k).1 := by
  have h1 := (N.portSwitch_eq_some_iff (N.sw k).1 k).mpr (Or.inl rfl)
  have h2 := (N.portSwitch_eq_some_iff (N.sw k).2 k).mpr (Or.inr rfl)
  simp only [stepPerm_apply, switchStepFun, h1, h2, flipBit_self, otherPort, Ne.symm (N.sw_ne k), ↓reduceIte]
  cases ω k <;> simp

lemma stepPerm_flipBit_other (N : SwitchNetwork Port M) (ω : Cfg M) (k : Fin M) {x : Port}
    (h1 : x ≠ (N.sw k).1) (h2 : x ≠ (N.sw k).2) : N.stepPerm (flipBit ω k) x = N.stepPerm ω x := by
  simp only [stepPerm_apply, switchStepFun]
  cases hx : N.portSwitch x with
  | none => rfl
  | some j =>
    have hjk : j ≠ k := fun e => by
      subst e; rcases (N.portSwitch_eq_some_iff x j).mp hx with rfl | rfl <;> [exact h1 rfl; exact h2 rfl]
    dsimp only; rw [flipBit_ne ω hjk]

noncomputable def nextPin (N : SwitchNetwork Port M) (ω : Cfg M) : Equiv.Perm N.pins :=
  firstReturnPerm (N.stepPerm ω) N.pins

noncomputable def pathLen (N : SwitchNetwork Port M) (ω : Cfg M) (i : N.pins) : ℕ :=
  hitTime (N.stepPerm ω) N.pins i

noncomputable def pathPortSet (N : SwitchNetwork Port M) (ω : Cfg M) (i : N.pins) : Finset Port :=
  arcPortSet (N.stepPerm ω) N.pins i

noncomputable def usedSwitches (N : SwitchNetwork Port M) (ω : Cfg M) (i : N.pins) : Finset (Fin M) :=
  univ.filter (fun k => (N.sw k).1 ∈ N.pathPortSet ω i ∨ (N.sw k).2 ∈ N.pathPortSet ω i)

noncomputable def trace (N : SwitchNetwork Port M) (ω : Cfg M) (i : N.pins) : Assgn M :=
  fun k => if k ∈ N.usedSwitches ω i then some (ω k) else none

noncomputable def visitCount (N : SwitchNetwork Port M) (T : Finset N.pins) (ω : Cfg M) (k : Fin M) : ℕ :=
  (T.filter (fun i => k ∈ N.usedSwitches ω i)).card

lemma mem_usedSwitches_iff (N : SwitchNetwork Port M) (ω : Cfg M) (i : N.pins) (k : Fin M) :
    k ∈ N.usedSwitches ω i ↔ (N.sw k).1 ∈ N.pathPortSet ω i ∨ (N.sw k).2 ∈ N.pathPortSet ω i := by
  simp [usedSwitches]

lemma portSwitch_mem_usedSwitches (N : SwitchNetwork Port M) (ω : Cfg M) (i : N.pins)
    {x : Port} {k : Fin M} (hx : x ∈ N.pathPortSet ω i) (hk : N.portSwitch x = some k) :
    k ∈ N.usedSwitches ω i := by
  rw [mem_usedSwitches_iff]; rcases (N.portSwitch_eq_some_iff x k).mp hk with rfl | rfl <;> tauto

lemma visitCount_le_two (N : SwitchNetwork Port M) (T : Finset N.pins) (ω : Cfg M) (k : Fin M) :
    N.visitCount T ω k ≤ 2 := by
  unfold visitCount
  let S1 := T.filter (fun i => (N.sw k).1 ∈ N.pathPortSet ω i)
  let S2 := T.filter (fun i => (N.sw k).2 ∈ N.pathPortSet ω i)
  have hsub : T.filter (fun i => k ∈ N.usedSwitches ω i) ⊆ S1 ∪ S2 := by
    intro i hi; simp only [mem_filter, mem_usedSwitches_iff] at hi
    simp only [mem_union, mem_filter, S1, S2]; tauto
  have hle1 : ∀ p : Port, (T.filter (fun i => p ∈ N.pathPortSet ω i)).card ≤ 1 := fun p =>
    card_le_one.mpr fun i hi j hj => by
      by_contra hne
      exact disjoint_left.mp (arcPortSet_disjoint (N.stepPerm ω) N.pins hne)
        (mem_filter.mp hi).2 (mem_filter.mp hj).2
  calc (T.filter (fun i => k ∈ N.usedSwitches ω i)).card ≤ (S1 ∪ S2).card := card_le_card hsub
    _ ≤ S1.card + S2.card := card_union_le S1 S2
    _ ≤ 2 := by linarith [hle1 (N.sw k).1, hle1 (N.sw k).2]

lemma agree_on_usedSwitches_spec (N : SwitchNetwork Port M) {ω₁ ω₂ : Cfg M} (i : N.pins)
    (h : ∀ k ∈ N.usedSwitches ω₁ i, ω₂ k = ω₁ k) :
    N.pathLen ω₂ i = N.pathLen ω₁ i ∧ N.nextPin ω₂ i = N.nextPin ω₁ i ∧
    N.usedSwitches ω₂ i = N.usedSwitches ω₁ i ∧ N.trace ω₂ i = N.trace ω₁ i := by
  have hiter : ∀ r ≤ N.pathLen ω₁ i, (N.stepPerm ω₂)^[r] i.1 = (N.stepPerm ω₁)^[r] i.1 := by
    intro r; induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      rw [iterate_succ_apply', iterate_succ_apply', ih (Nat.le_of_succ_le hr)]
      simp only [stepPerm_apply, switchStepFun]
      cases hx : N.portSwitch ((N.stepPerm ω₁)^[r] i.1) with
      | none => rfl
      | some k =>
        dsimp only; rw [h k (N.portSwitch_mem_usedSwitches ω₁ i (mem_image.mpr ⟨r, mem_range.mpr hr, rfl⟩) hx)]
  have hlen : N.pathLen ω₂ i = N.pathLen ω₁ i := by
    unfold pathLen; apply hitTime_eq_of_spec _ _ _ (hitTime_pos (N.stepPerm ω₁) N.pins i)
    · change (N.stepPerm ω₂)^[N.pathLen ω₁ i] i.1 ∈ N.pins
      rw [hiter _ le_rfl]; exact hitTime_mem (N.stepPerm ω₁) N.pins i
    · intro r hr0 hr; rw [hiter r hr.le]; exact not_mem_of_lt_hitTime (N.stepPerm ω₁) N.pins i hr0 hr
  have hnp : N.nextPin ω₂ i = N.nextPin ω₁ i := Subtype.ext <| by
    simp only [nextPin, firstReturnPerm_apply_val]
    change (N.stepPerm ω₂)^[N.pathLen ω₂ i] i.1 = (N.stepPerm ω₁)^[N.pathLen ω₁ i] i.1
    rw [hlen, hiter _ le_rfl]
  have hps : N.pathPortSet ω₂ i = N.pathPortSet ω₁ i := by
    unfold pathPortSet arcPortSet
    change (range (N.pathLen ω₂ i)).image _ = (range (N.pathLen ω₁ i)).image _
    rw [hlen]; exact image_congr (fun r hr => hiter r (mem_range.mp hr).le)
  have hus : N.usedSwitches ω₂ i = N.usedSwitches ω₁ i := by unfold usedSwitches; rw [hps]
  refine ⟨hlen, hnp, hus, funext fun k => ?_⟩
  unfold trace; rw [hus]; by_cases hk : k ∈ N.usedSwitches ω₁ i <;> simp [hk, h]

lemma nextPin_eq_of_trace_eq (N : SwitchNetwork Port M) {ω₁ ω₂ : Cfg M} {i : N.pins}
    (h : N.trace ω₁ i = N.trace ω₂ i) : N.nextPin ω₁ i = N.nextPin ω₂ i :=
  (N.agree_on_usedSwitches_spec i (fun k hk => by
    have hk' := congrFun h k; unfold trace at hk'; simp only [hk, ↓reduceIte] at hk'
    split_ifs at hk'; exact (Option.some.inj hk').symm)).2.1.symm

lemma trace_fiber_eq_cyl (N : SwitchNetwork Port M) (ω₀ : Cfg M) (i : N.pins) :
    univ.filter (fun ω => N.trace ω i = N.trace ω₀ i) = cyl (N.trace ω₀ i) := by
  ext ω; simp only [mem_filter, mem_univ, true_and, mem_cyl_iff]
  refine ⟨fun h k b hkb => ?_, fun h => (N.agree_on_usedSwitches_spec i
    (fun k hk => h k (ω₀ k) (by simp [trace, hk]))).2.2.2⟩
  have hk := congrFun h k; rw [hkb] at hk; unfold trace at hk; split_ifs at hk; exact Option.some.inj hk

lemma flipBit_swap_two_paths (N : SwitchNetwork Port M) (ω : Cfg M) (k : Fin M)
    {i₁ i₂ : N.pins} (hne : i₁ ≠ i₂)
    (h1 : (N.sw k).1 ∈ N.pathPortSet ω i₁) (h2 : (N.sw k).2 ∈ N.pathPortSet ω i₂) :
    N.nextPin (flipBit ω k) i₁ = N.nextPin ω i₂ ∧ N.nextPin (flipBit ω k) i₂ = N.nextPin ω i₁ ∧
    k ∈ N.usedSwitches (flipBit ω k) i₁ ∧ k ∈ N.usedSwitches (flipBit ω k) i₂ := by
  set σ := N.stepPerm ω; set σ' := N.stepPerm (flipBit ω k)
  have hd := arcPortSet_disjoint σ N.pins hne
  have hb1 : (N.sw k).2 ∉ N.pathPortSet ω i₁ := fun hb => disjoint_left.mp hd hb h2
  have ha2 : (N.sw k).1 ∉ N.pathPortSet ω i₂ := fun ha => disjoint_left.mp hd h1 ha
  rcases mem_image.mp h1 with ⟨r₁, hr₁, hEq1⟩; rcases mem_image.mp h2 with ⟨r₂, hr₂, hEq2⟩
  rw [mem_range] at hr₁ hr₂
  have hsplice : ∀ (p₁ p₂ : N.pins) (u v : Port) (s₁ s₂ : ℕ),
      s₁ < hitTime σ N.pins p₁ → s₂ < hitTime σ N.pins p₂ →
      σ^[s₁] p₁.1 = u → σ^[s₂] p₂.1 = v → v ∉ arcPortSet σ N.pins p₁ → u ∉ arcPortSet σ N.pins p₂ →
      σ' u = σ v → (∀ x, x ≠ u → x ≠ v → σ' x = σ x) →
      N.nextPin (flipBit ω k) p₁ = N.nextPin ω p₂ ∧ u ∈ N.pathPortSet (flipBit ω k) p₁ := by
    intro p₁ p₂ u v s₁ s₂ hs₁ hs₂ hu hv hv1 hu2 huv hoth
    have hpre : ∀ t ≤ s₁, σ'^[t] p₁.1 = σ^[t] p₁.1 := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht; have htlt : t < hitTime σ N.pins p₁ := lt_trans (Nat.lt_of_succ_le ht) hs₁
        rw [iterate_succ_apply', iterate_succ_apply', ih (Nat.le_of_succ_le ht)]
        exact hoth _ (fun heq => by have := iterate_injOn_hitTime σ N.pins p₁ htlt hs₁ (heq.trans hu.symm); omega)
          (fun heq => hv1 (heq ▸ mem_image.mpr ⟨t, mem_range.mpr htlt, rfl⟩))
    have hstep1 : σ'^[s₁ + 1] p₁.1 = σ^[s₂ + 1] p₂.1 := by
      rw [iterate_succ_apply', iterate_succ_apply', hpre s₁ le_rfl, hu, huv, ← hv]
    have hpost : ∀ d ≤ hitTime σ N.pins p₂ - (s₂ + 1), σ'^[s₁ + 1 + d] p₁.1 = σ^[s₂ + 1 + d] p₂.1 := by
      intro d; induction d with
      | zero => intro _; simpa using hstep1
      | succ d ih =>
        intro hd; have hlt2 : s₂ + 1 + d < hitTime σ N.pins p₂ := by omega
        rw [show s₁ + 1 + (d + 1) = (s₁ + 1 + d) + 1 by omega,
            show s₂ + 1 + (d + 1) = (s₂ + 1 + d) + 1 by omega,
            iterate_succ_apply', iterate_succ_apply', ih (Nat.le_of_succ_le hd)]
        exact hoth _ (fun heq => hu2 (heq ▸ mem_image.mpr ⟨s₂ + 1 + d, mem_range.mpr hlt2, rfl⟩))
          (fun heq => by have := iterate_injOn_hitTime σ N.pins p₂ hlt2 hs₂ (heq.trans hv.symm); omega)
    set L' := s₁ + (hitTime σ N.pins p₂ - s₂)
    have hL' : L' = s₁ + 1 + (hitTime σ N.pins p₂ - (s₂ + 1)) := by omega
    have hhit' : hitTime σ' N.pins p₁ = L' := by
      apply hitTime_eq_of_spec _ _ _ (by omega)
      · rw [hL', hpost _ le_rfl, show s₂ + 1 + (hitTime σ N.pins p₂ - (s₂ + 1)) = hitTime σ N.pins p₂ by omega]
        exact hitTime_mem σ N.pins p₂
      · intro r hr0 hr; by_cases hle : r ≤ s₁
        · rw [hpre r hle]; exact not_mem_of_lt_hitTime σ N.pins p₁ hr0 (by omega)
        · rw [show r = s₁ + 1 + (r - (s₁ + 1)) by omega, hpost (r - (s₁ + 1)) (by omega)]
          exact not_mem_of_lt_hitTime σ N.pins p₂ (by omega) (by omega)
    refine ⟨Subtype.ext ?_, mem_image.mpr ⟨s₁, mem_range.mpr (by rw [hhit']; omega), (hpre s₁ le_rfl).trans hu⟩⟩
    simp only [nextPin, firstReturnPerm_apply_val]
    change σ'^[hitTime σ' N.pins p₁] p₁.1 = σ^[hitTime σ N.pins p₂] p₂.1
    rw [hhit', hL', hpost _ le_rfl, show s₂ + 1 + (hitTime σ N.pins p₂ - (s₂ + 1)) = hitTime σ N.pins p₂ by omega]
  have hA := hsplice i₁ i₂ _ _ r₁ r₂ hr₁ hr₂ hEq1 hEq2 hb1 ha2
    (N.stepPerm_flipBit_fst ω k) (fun _ h1 h2 => N.stepPerm_flipBit_other ω k h1 h2)
  have hB := hsplice i₂ i₁ _ _ r₂ r₁ hr₂ hr₁ hEq2 hEq1 ha2 hb1
    (N.stepPerm_flipBit_snd ω k) (fun _ h1 h2 => N.stepPerm_flipBit_other ω k h2 h1)
  exact ⟨hA.1, hB.1, (N.mem_usedSwitches_iff _ _ _).mpr (Or.inl hA.2), (N.mem_usedSwitches_iff _ _ _).mpr (Or.inr hB.2)⟩

lemma flipBit_invariance_of_visitCount_eq_two (N : SwitchNetwork Port M) (T : Finset N.pins)
    (ω : Cfg M) (k : Fin M) (h2 : N.visitCount T ω k = 2) :
    N.visitCount T (flipBit ω k) k = 2 ∧ T.image (N.nextPin (flipBit ω k)) = T.image (N.nextPin ω) := by
  have hex : ∃ i₁ i₂, i₁ ∈ T ∧ i₂ ∈ T ∧ i₁ ≠ i₂ ∧
      (N.sw k).1 ∈ N.pathPortSet ω i₁ ∧ (N.sw k).2 ∈ N.pathPortSet ω i₂ := by
    rcases card_eq_two.mp h2 with ⟨x, y, hxy, hset⟩
    have hx : x ∈ T.filter (fun i => k ∈ N.usedSwitches ω i) := by rw [hset]; simp
    have hy : y ∈ T.filter (fun i => k ∈ N.usedSwitches ω i) := by rw [hset]; simp
    simp only [mem_filter, mem_usedSwitches_iff] at hx hy
    have hd := arcPortSet_disjoint (N.stepPerm ω) N.pins hxy
    rcases hx.2 with hx1 | hx2 <;> rcases hy.2 with hy1 | hy2
    · exact absurd hy1 (disjoint_left.mp hd hx1)
    · exact ⟨x, y, hx.1, hy.1, hxy, hx1, hy2⟩
    · exact ⟨y, x, hy.1, hx.1, hxy.symm, hy1, hx2⟩
    · exact absurd hy2 (disjoint_left.mp hd hx2)
  rcases hex with ⟨i₁, i₂, hi₁T, hi₂T, hne, ha1, hb2⟩
  have hsw := N.flipBit_swap_two_paths ω k hne ha1 hb2
  have hother : ∀ j ∈ T, j ≠ i₁ → j ≠ i₂ →
      N.nextPin (flipBit ω k) j = N.nextPin ω j ∧ k ∉ N.usedSwitches (flipBit ω k) j := by
    intro j _ hj1 hj2
    have hkj : k ∉ N.usedSwitches ω j := by
      rw [mem_usedSwitches_iff]; rintro (ha | hb)
      · exact disjoint_left.mp (arcPortSet_disjoint (N.stepPerm ω) N.pins hj1) ha ha1
      · exact disjoint_left.mp (arcPortSet_disjoint (N.stepPerm ω) N.pins hj2) hb hb2
    have hsp := N.agree_on_usedSwitches_spec j (fun m hm => by
      have hmk : m ≠ k := fun e => hkj (e ▸ hm)
      exact flipBit_ne ω hmk)
    exact ⟨hsp.2.1, hsp.2.2.1 ▸ hkj⟩
  refine ⟨?_, ?_⟩
  · unfold visitCount
    have hfilt : T.filter (fun i => k ∈ N.usedSwitches (flipBit ω k) i) = {i₁, i₂} := by
      ext j; simp only [mem_filter, mem_insert, mem_singleton]
      exact ⟨fun ⟨hjT, hkj⟩ => by by_contra hnot; push Not at hnot; exact (hother j hjT hnot.1 hnot.2).2 hkj,
        by rintro (rfl | rfl) <;> [exact ⟨hi₁T, hsw.2.2.1⟩; exact ⟨hi₂T, hsw.2.2.2⟩]⟩
    rw [hfilt, card_pair hne]
  · ext y; simp only [mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hjT, rfl⟩; by_cases hj1 : j = i₁
      · subst hj1; exact ⟨i₂, hi₂T, hsw.1.symm⟩
      · by_cases hj2 : j = i₂
        · subst hj2; exact ⟨i₁, hi₁T, hsw.2.1.symm⟩
        · exact ⟨j, hjT, (hother j hjT hj1 hj2).1.symm⟩
    · rintro ⟨j, hjT, rfl⟩; by_cases hj1 : j = i₁
      · subst hj1; exact ⟨i₂, hi₂T, hsw.2.1⟩
      · by_cases hj2 : j = i₂
        · subst hj2; exact ⟨i₁, hi₁T, hsw.1⟩
        · exact ⟨j, hjT, (hother j hjT hj1 hj2).1⟩

end SwitchNetwork

end SwitchNetworkDef

section DecisionTreeEntropy

inductive DTree (M : ℕ) : Type
  | leaf : DTree M
  | branch (k : Fin M) (lo hi : DTree M) : DTree M

namespace DTree

variable {M : ℕ}

def WellFormed (a : Assgn M) : DTree M → Prop
  | leaf => True
  | branch k lo hi => a k = none ∧ WellFormed (update a k (some false)) lo ∧ WellFormed (update a k (some true)) hi

noncomputable def leafKL (ν₁ ν₂ : Cfg M → ℝ) : Assgn M → DTree M → ℝ
  | a, leaf => (∑ ω ∈ cyl a, ν₁ ω) * Real.log ((∑ ω ∈ cyl a, ν₁ ω) / (∑ ω ∈ cyl a, ν₂ ω))
  | a, branch k lo hi => leafKL ν₁ ν₂ (update a k (some false)) lo + leafKL ν₁ ν₂ (update a k (some true)) hi

noncomputable def stepKLSum (ν₁ ν₂ : Cfg M → ℝ) : Assgn M → DTree M → ℝ
  | _, leaf => 0
  | a, branch k lo hi =>
      stepKLTerm (∑ ω ∈ cyl (update a k (some false)), ν₁ ω) (∑ ω ∈ cyl (update a k (some true)), ν₁ ω)
        (∑ ω ∈ cyl (update a k (some false)), ν₂ ω) (∑ ω ∈ cyl (update a k (some true)), ν₂ ω) +
      stepKLSum ν₁ ν₂ (update a k (some false)) lo + stepKLSum ν₁ ν₂ (update a k (some true)) hi

def nodeSum (f : Assgn M → Fin M → ℝ) : Assgn M → DTree M → ℝ
  | _, leaf => 0
  | a, branch k lo hi => f a k + nodeSum f (update a k (some false)) lo + nodeSum f (update a k (some true)) hi

noncomputable def nodeCondProb (ν : Cfg M → ℝ) (a : Assgn M) (k : Fin M) (b : Bool) : ℝ :=
  (∑ ω ∈ cyl (update a k (some b)), ν ω) / (∑ ω ∈ cyl a, ν ω)

noncomputable def logRatio (p : Fin M → ℝ) (ν : Cfg M → ℝ) (a : Assgn M) (k : Fin M) (ω : Cfg M) : ℝ :=
  ν ω * Real.log (nodeCondProb ν a k (ω k) / bitProb (p k) (ω k))

lemma nodeSum_sum {ι : Type*} (s : Finset ι) (f : ι → Assgn M → Fin M → ℝ) (a : Assgn M) (t : DTree M) :
    ∑ i ∈ s, nodeSum (f i) a t = nodeSum (fun a k => ∑ i ∈ s, f i a k) a t := by
  induction t generalizing a with
  | leaf => simp [nodeSum]
  | branch k lo hi ih0 ih1 => simp only [nodeSum, sum_add_distrib, ih0, ih1]

lemma nodeSum_add (f g : Assgn M → Fin M → ℝ) (a : Assgn M) (t : DTree M) :
    nodeSum (fun a k => f a k + g a k) a t = nodeSum f a t + nodeSum g a t := by
  induction t generalizing a with
  | leaf => simp [nodeSum]
  | branch k lo hi ih0 ih1 => simp only [nodeSum, ih0, ih1]; ring

lemma nodeSum_congr {f g : Assgn M → Fin M → ℝ} (a : Assgn M) (t : DTree M) (h : ∀ a k, f a k = g a k) :
    nodeSum f a t = nodeSum g a t := by
  induction t generalizing a with
  | leaf => rfl
  | branch k lo hi ih0 ih1 => simp only [nodeSum, h a k, ih0, ih1]

lemma nodeSum_eq_zero_of_wf {f : Assgn M → Fin M → ℝ} (a : Assgn M) (t : DTree M) (hwf : WellFormed a t)
    (h : ∀ a k, a k = none → f a k = 0) : nodeSum f a t = 0 := by
  induction t generalizing a with
  | leaf => rfl
  | branch k lo hi ih0 ih1 => simp only [nodeSum, h a k hwf.1, ih0 _ hwf.2.1, ih1 _ hwf.2.2, add_zero]

lemma sum_cyl_split {f : Cfg M → ℝ} (a : Assgn M) {k : Fin M} (hk : a k = none) :
    ∑ ω ∈ cyl (update a k (some false)), f ω + ∑ ω ∈ cyl (update a k (some true)), f ω = ∑ ω ∈ cyl a, f ω := by
  rw [cyl_update a hk false, cyl_update a hk true]
  have heq : (cyl a).filter (fun ω => ¬ ω k = false) = (cyl a).filter (fun ω => ω k = true) := by
    ext ω; simp only [mem_filter]; cases ω k <;> simp
  rw [← heq]; exact sum_filter_add_sum_filter_not (cyl a) _ f

lemma leafKL_eq_root_add_stepKLSum {ν₁ ν₂ : Cfg M → ℝ} (h1 : ∀ ω, 0 ≤ ν₁ ω) (h2 : ∀ ω, 0 ≤ ν₂ ω)
    (hac : ∀ ω, ν₂ ω = 0 → ν₁ ω = 0) (a : Assgn M) (t : DTree M) (hwf : WellFormed a t) :
    leafKL ν₁ ν₂ a t =
      (∑ ω ∈ cyl a, ν₁ ω) * Real.log ((∑ ω ∈ cyl a, ν₁ ω) / (∑ ω ∈ cyl a, ν₂ ω)) + stepKLSum ν₁ ν₂ a t := by
  induction t generalizing a with
  | leaf => simp [leafKL, stepKLSum]
  | branch k lo hi ih0 ih1 =>
    rcases hwf with ⟨hk, hwf0, hwf1⟩
    have hacb : ∀ b, (∑ ω ∈ cyl (update a k (some b)), ν₂ ω) = 0 → (∑ ω ∈ cyl (update a k (some b)), ν₁ ω) = 0 :=
      fun b hz => sum_eq_zero (fun ω hω => hac ω ((sum_eq_zero_iff_of_nonneg (fun x _ => h2 x)).mp hz ω hω))
    have htwo := two_term_kl_eq (sum_nonneg fun ω _ => h1 ω) (sum_nonneg fun ω _ => h1 ω)
      (sum_nonneg fun ω _ => h2 ω) (sum_nonneg fun ω _ => h2 ω) (hacb false) (hacb true)
    simp only [leafKL, stepKLSum]; rw [ih0 _ hwf0, ih1 _ hwf1]
    rw [← sum_cyl_split (f := ν₁) a hk, ← sum_cyl_split (f := ν₂) a hk]; linarith

lemma leafKL_le_sum_cyl {ν₁ ν₂ : Cfg M → ℝ} (h1 : ∀ ω, 0 ≤ ν₁ ω) (h2 : ∀ ω, 0 ≤ ν₂ ω)
    (hac : ∀ ω, ν₂ ω = 0 → ν₁ ω = 0) (a : Assgn M) (t : DTree M) (hwf : WellFormed a t) :
    leafKL ν₁ ν₂ a t ≤ ∑ ω ∈ cyl a, ν₁ ω * Real.log (ν₁ ω / ν₂ ω) := by
  induction t generalizing a with
  | leaf => exact log_sum_ineq (cyl a) (fun ω _ => h1 ω) (fun ω _ => h2 ω) (fun ω _ => hac ω)
  | branch k lo hi ih0 ih1 =>
    rcases hwf with ⟨hk, hwf0, hwf1⟩; simp only [leafKL]
    linarith [ih0 _ hwf0, ih1 _ hwf1, sum_cyl_split (f := fun ω => ν₁ ω * Real.log (ν₁ ω / ν₂ ω)) a hk]

def Resolves (C : Finset (Cfg M)) (a : Assgn M) : DTree M → Prop
  | leaf => (∀ ω ∈ cyl a, ω ∈ C) ∨ (∀ ω ∈ cyl a, ω ∉ C)
  | branch k lo hi => Resolves C (update a k (some false)) lo ∧ Resolves C (update a k (some true)) hi

lemma leafKL_restrict_eq_zero_of_resolves {ν : Cfg M → ℝ} {C : Finset (Cfg M)}
    (a : Assgn M) (t : DTree M) (hres : Resolves C a t) :
    leafKL (fun ω => if ω ∈ C then ν ω else 0) ν a t = 0 := by
  induction t generalizing a with
  | leaf =>
    simp only [leafKL]; rcases hres with hin | hout
    · have hs : ∑ ω ∈ cyl a, (if ω ∈ C then ν ω else 0) = ∑ ω ∈ cyl a, ν ω :=
        sum_congr rfl (fun ω hω => by simp [hin ω hω])
      rw [hs]; by_cases hz : ∑ ω ∈ cyl a, ν ω = 0
      · simp [hz]
      · simp [div_self hz]
    · have hs : ∑ ω ∈ cyl a, (if ω ∈ C then ν ω else 0) = 0 :=
        sum_eq_zero (fun ω hω => by simp [hout ω hω])
      simp [hs]
  | branch k lo hi ih0 ih1 => simp only [leafKL, ih0 _ hres.1, ih1 _ hres.2, add_zero]

lemma stepKLSum_restrict_ge {ν : Cfg M → ℝ} (hν : ∀ ω, 0 ≤ ν ω)
    (lam : Assgn M) (a : Assgn M) (t : DTree M) (hwf : WellFormed a t) :
    nodeSum (fun a k => if (lam k).isSome then
      ∑ ω ∈ cyl a, (if ω ∈ cyl lam then ν ω * (- Real.log (nodeCondProb ν a k (ω k))) else 0) else 0) a t ≤
    stepKLSum (fun ω => if ω ∈ cyl lam then ν ω else 0) ν a t := by
  induction t generalizing a with
  | leaf => simp [nodeSum, stepKLSum]
  | branch k lo hi ih0 ih1 =>
    rcases hwf with ⟨hk, hwf0, hwf1⟩; simp only [nodeSum, stepKLSum]
    set νC : Cfg M → ℝ := fun ω => if ω ∈ cyl lam then ν ω else 0
    have hνC : ∀ ω, 0 ≤ νC ω := fun ω => by dsimp [νC]; split_ifs <;> [exact hν ω; exact le_rfl]
    have hacb : ∀ b, (∑ ω ∈ cyl (update a k (some b)), ν ω) = 0 → (∑ ω ∈ cyl (update a k (some b)), νC ω) = 0 :=
      fun b hz => sum_eq_zero (fun ω hω => by
        dsimp [νC]; split_ifs <;> [exact (sum_eq_zero_iff_of_nonneg (fun x _ => hν x)).mp hz ω hω; rfl])
    have hhead :
        (if (lam k).isSome then ∑ ω ∈ cyl a, (if ω ∈ cyl lam then ν ω * (- Real.log (nodeCondProb ν a k (ω k))) else 0) else 0) ≤
        stepKLTerm (∑ ω ∈ cyl (update a k (some false)), νC ω) (∑ ω ∈ cyl (update a k (some true)), νC ω)
          (∑ ω ∈ cyl (update a k (some false)), ν ω) (∑ ω ∈ cyl (update a k (some true)), ν ω) := by
      cases hlamk : lam k with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact stepKLTerm_nonneg (sum_nonneg fun ω _ => hνC ω) (sum_nonneg fun ω _ => hνC ω)
          (sum_nonneg fun ω _ => hν ω) (sum_nonneg fun ω _ => hν ω) (hacb false) (hacb true)
      | some b =>
        simp only [Option.isSome_some, ↓reduceIte]
        have hsD := sum_cyl_split (f := ν) a hk; have hsN := sum_cyl_split (f := νC) a hk
        have hsum_eq : ∑ ω ∈ cyl a, (if ω ∈ cyl lam then ν ω * (- Real.log (nodeCondProb ν a k (ω k))) else 0) =
            (∑ ω ∈ cyl a, νC ω) * (- Real.log (nodeCondProb ν a k b)) := by
          rw [sum_mul]; exact sum_congr rfl (fun ω _ => by
            dsimp [νC]; split_ifs with hm <;> [rw [(mem_cyl_iff.mp hm) k b hlamk]; simp])
        rw [hsum_eq]
        have hz0 : ∑ ω ∈ cyl (update a k (some (!b))), νC ω = 0 := sum_eq_zero (fun ω hω => by
          rw [cyl_update a hk (!b), mem_filter] at hω
          have hnot : ω ∉ cyl lam := fun hm => by
            have h1 := (mem_cyl_iff.mp hm) k b hlamk; rw [hω.2] at h1; cases b <;> cases h1
          simp [νC, hnot])
        cases b
        · simp only [Bool.not_false] at hz0
          rw [show ∑ ω ∈ cyl a, νC ω = ∑ ω ∈ cyl (update a k (some false)), νC ω by linarith]
          unfold stepKLTerm nodeCondProb; rw [hz0, add_zero, zero_mul, add_zero]
          by_cases hz : ∑ ω ∈ cyl (update a k (some false)), νC ω = 0 <;> [simp [hz]; rw [div_self hz, hsD, one_div, Real.log_inv]]
        · simp only [Bool.not_true] at hz0
          rw [show ∑ ω ∈ cyl a, νC ω = ∑ ω ∈ cyl (update a k (some true)), νC ω by linarith]
          unfold stepKLTerm nodeCondProb; rw [hz0, zero_add, zero_mul, zero_add]
          by_cases hz : ∑ ω ∈ cyl (update a k (some true)), νC ω = 0 <;> [simp [hz]; rw [div_self hz, hsD, one_div, Real.log_inv]]
    linarith [ih0 _ hwf0, ih1 _ hwf1]

def QueriesAllOn (C : Finset (Cfg M)) (J : Finset (Fin M)) (a : Assgn M) : DTree M → Prop
  | leaf => (∃ ω ∈ cyl a, ω ∈ C) → ∀ k ∈ J, (a k).isSome
  | branch k lo hi => QueriesAllOn C J (update a k (some false)) lo ∧ QueriesAllOn C J (update a k (some true)) hi

lemma nodeSum_indicator_cyl_eq_of_on {f : Fin M → Cfg M → ℝ} (J : Finset (Fin M)) (C : Finset (Cfg M))
    (a : Assgn M) (t : DTree M) (hwf : WellFormed a t) (hqa : QueriesAllOn C J a t) :
    nodeSum (fun a k => if k ∈ J then ∑ ω ∈ cyl a, if ω ∈ C then f k ω else 0 else 0) a t =
      ∑ ω ∈ cyl a, if ω ∈ C then ∑ k ∈ J.filter (fun k => a k = none), f k ω else 0 := by
  induction t generalizing a with
  | leaf =>
    simp only [nodeSum]; symm; refine sum_eq_zero (fun ω hω => ?_)
    split_ifs with hωC
    · refine sum_eq_zero (fun k hk => ?_)
      have his := hqa ⟨ω, hω, hωC⟩ k (mem_filter.mp hk).1
      rw [(mem_filter.mp hk).2] at his; cases his
    · rfl
  | branch k lo hi ih0 ih1 =>
    rcases hwf with ⟨hk, hwf0, hwf1⟩
    simp only [nodeSum]; rw [ih0 _ hwf0 hqa.1, ih1 _ hwf1 hqa.2]
    have hfilt : ∀ b : Bool, J.filter (fun j => update a k (some b) j = none) = (J.filter (fun j => a j = none)).erase k :=
      fun b => by
        ext j; simp only [mem_filter, mem_erase]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk]
    rw [hfilt false, hfilt true, add_assoc, sum_cyl_split a hk]
    by_cases hkJ : k ∈ J
    · simp only [hkJ, ↓reduceIte]; rw [← sum_add_distrib]
      exact sum_congr rfl (fun ω _ => by
        split_ifs <;> [exact add_sum_erase _ (fun j => f j ω) (mem_filter.mpr ⟨hkJ, hk⟩); simp])
    · simp only [hkJ, ↓reduceIte, zero_add]
      exact sum_congr rfl (fun ω _ => by split_ifs <;> [rw [erase_eq_of_notMem (by simp [hkJ])]; rfl])

lemma stepKLSum_prodWeight_eq_nodeSum {p : Fin M → ℝ} {ν : Cfg M → ℝ}
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (hac : ∀ ω, prodWeight p ω = 0 → ν ω = 0)
    (a : Assgn M) (t : DTree M) (hwf : WellFormed a t) :
    stepKLSum ν (prodWeight p) a t = nodeSum (fun a k => ∑ ω ∈ cyl a, logRatio p ν a k ω) a t := by
  induction t generalizing a with
  | leaf => simp [stepKLSum, nodeSum]
  | branch k lo hi ih0 ih1 =>
    rcases hwf with ⟨hk, hwf0, hwf1⟩
    simp only [stepKLSum, nodeSum]; rw [ih0 _ hwf0, ih1 _ hwf1]; congr 2
    have hDb : ∀ b : Bool, ∑ ω ∈ cyl (update a k (some b)), prodWeight p ω =
        bitProb (p k) b * ∑ ω ∈ cyl a, prodWeight p ω := fun b => by
      rw [sum_cyl_prodWeight, sum_cyl_prodWeight,
          ← mul_prod_erase univ _ (mem_univ k), ← mul_prod_erase univ _ (mem_univ k)]
      have hr : ∏ x ∈ univ.erase k, (match update a k (some b) x with | none => (1 : ℝ) | some c => bitProb (p x) c) =
          ∏ x ∈ univ.erase k, (match a x with | none => (1 : ℝ) | some c => bitProb (p x) c) :=
        prod_congr rfl (fun x hx => by simp [update_of_ne (ne_of_mem_erase hx)])
      rw [hr, update_self, hk]; dsimp only; ring
    have hbeq : ∀ b : Bool, ∑ ω ∈ cyl (update a k (some b)), logRatio p ν a k ω =
        (∑ ω ∈ cyl (update a k (some b)), ν ω) * Real.log (nodeCondProb ν a k b / bitProb (p k) b) := fun b => by
      rw [sum_mul]; refine sum_congr rfl (fun ω hω => ?_)
      rw [cyl_update a hk b, mem_filter] at hω; simp [logRatio, hω.2]
    rw [← sum_cyl_split (f := logRatio p ν a k) a hk, hbeq false, hbeq true]
    unfold stepKLTerm nodeCondProb
    rw [sum_cyl_split (f := ν) a hk, sum_cyl_split (f := prodWeight p) a hk]
    by_cases hDz : ∑ ω ∈ cyl a, prodWeight p ω = 0
    · have hμ0 := (sum_eq_zero_iff_of_nonneg (fun ω _ => prodWeight_nonneg hp ω)).mp hDz
      have hNz : ∀ b : Bool, ∑ ω ∈ cyl (update a k (some b)), ν ω = 0 := fun b =>
        sum_eq_zero (fun ω hω => by rw [cyl_update a hk b, mem_filter] at hω; exact hac ω (hμ0 ω hω.1))
      simp [hNz false, hNz true]
    · rw [hDb false, hDb true, mul_div_cancel_right₀ _ hDz, mul_div_cancel_right₀ _ hDz]

end DTree

end DecisionTreeEntropy

section SectionOneBounds

variable {Port : Type*} [Fintype Port] [DecidableEq Port] {M : ℕ}

namespace SwitchNetwork

def stepAssgn (N : SwitchNetwork Port M) (a : Assgn M) (x : Port) : Fin M ⊕ Port :=
  match N.portSwitch x with
  | none => Sum.inr (N.wire x)
  | some k => match a k with
    | none => Sum.inl k
    | some b => Sum.inr (N.wire (if b then N.otherPort k x else x))

def findNextQueryWalk (N : SwitchNetwork Port M) (a : Assgn M) : ℕ → Port → Option (Fin M)
  | 0, _ => none
  | fuel + 1, x => match N.stepAssgn a x with
    | Sum.inl k => some k
    | Sum.inr x' => if x' ∈ N.pins then none else N.findNextQueryWalk a fuel x'

def findNextQueryPin (N : SwitchNetwork Port M) (a : Assgn M) (i : N.pins) : Option (Fin M) :=
  N.findNextQueryWalk a (Fintype.card Port) i.1

def findNextQuery (N : SwitchNetwork Port M) (ord : List N.pins) (a : Assgn M) : Option (Fin M) :=
  ord.findSome? (N.findNextQueryPin a)

def unseenCount (a : Assgn M) : ℕ := (univ.filter (fun k => a k = none)).card

def buildTreeAux (N : SwitchNetwork Port M) (ord : List N.pins) : ℕ → Assgn M → DTree M
  | 0, _ => DTree.leaf
  | fuel + 1, a => match N.findNextQuery ord a with
    | none => DTree.leaf
    | some k => DTree.branch k (N.buildTreeAux ord fuel (update a k (some false)))
        (N.buildTreeAux ord fuel (update a k (some true)))

def globalTree (N : SwitchNetwork Port M) (ord : List N.pins) : DTree M :=
  N.buildTreeAux ord M (fun _ => none)

lemma stepAssgn_spec (N : SwitchNetwork Port M) (a : Assgn M) (x : Port) :
    (∀ k, N.stepAssgn a x = Sum.inl k → N.portSwitch x = some k ∧ a k = none) ∧
    (∀ ω ∈ cyl a, ∀ x', N.stepAssgn a x = Sum.inr x' →
      x' = N.stepPerm ω x ∧ ∀ k, N.portSwitch x = some k → (a k).isSome) := by
  unfold stepAssgn
  refine ⟨fun k hk => ?_, fun ω hω x' hx' => ?_⟩
  · cases hps : N.portSwitch x with
    | none => rw [hps] at hk; cases hk
    | some j =>
      rw [hps] at hk; dsimp only at hk
      cases haj : a j with
      | none => rw [haj] at hk; cases hk; exact ⟨rfl, haj⟩
      | some b => rw [haj] at hk; cases hk
  · cases hps : N.portSwitch x with
    | none =>
      rw [hps] at hx'; cases hx'
      exact ⟨by simp [stepPerm_apply, switchStepFun, hps], fun k hk => by cases hk⟩
    | some j =>
      rw [hps] at hx'; dsimp only at hx'
      cases haj : a j with
      | none => rw [haj] at hx'; cases hx'
      | some b =>
        rw [haj] at hx'; cases hx'
        refine ⟨?_, fun k hk => by rw [← Option.some.inj hk]; simp [haj]⟩
        simp only [stepPerm_apply, switchStepFun, hps, (mem_cyl_iff.mp hω) j b haj]

lemma findNextQueryWalk_some (N : SwitchNetwork Port M) (a : Assgn M)
    (i : N.pins) (ω : Cfg M) (hω : ω ∈ cyl a) :
    ∀ (fuel r : ℕ) (k : Fin M), r < N.pathLen ω i →
      N.findNextQueryWalk a fuel ((N.stepPerm ω)^[r] i.1) = some k →
      a k = none ∧ k ∈ N.usedSwitches ω i := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ h; simp [findNextQueryWalk] at h
  | succ fuel ih =>
    intro r k hr hw; simp only [findNextQueryWalk] at hw
    cases hs : N.stepAssgn a ((N.stepPerm ω)^[r] i.1) with
    | inl j =>
      rw [hs] at hw; have hjk : j = k := Option.some.inj hw; subst hjk
      have hsp := (N.stepAssgn_spec a _).1 j hs
      exact ⟨hsp.2, N.portSwitch_mem_usedSwitches ω i (mem_image.mpr ⟨r, mem_range.mpr hr, rfl⟩) hsp.1⟩
    | inr x' =>
      rw [hs] at hw; dsimp only at hw
      have hx' : x' = (N.stepPerm ω)^[r + 1] i.1 := by
        rw [iterate_succ_apply']; exact (N.stepAssgn_spec a _).2 ω hω x' hs |>.1
      rw [hx'] at hw
      by_cases hmem : (N.stepPerm ω)^[r + 1] i.1 ∈ N.pins
      · simp only [hmem, ↓reduceIte] at hw; cases hw
      · simp only [hmem, ↓reduceIte] at hw
        exact ih (r + 1) k (by by_contra hge; exact hmem ((show r + 1 = N.pathLen ω i by omega) ▸ hitTime_mem (N.stepPerm ω) N.pins i)) hw

lemma findNextQueryWalk_none (N : SwitchNetwork Port M) (a : Assgn M)
    (i : N.pins) (ω : Cfg M) (hω : ω ∈ cyl a) :
    ∀ (fuel r : ℕ), r < N.pathLen ω i → N.pathLen ω i - r ≤ fuel →
      N.findNextQueryWalk a fuel ((N.stepPerm ω)^[r] i.1) = none →
      ∀ t, r ≤ t → t < N.pathLen ω i → ∀ k, N.portSwitch ((N.stepPerm ω)^[t] i.1) = some k → (a k).isSome := by
  intro fuel; induction fuel with
  | zero => intro r hr hle; omega
  | succ fuel ih =>
    intro r hr hle hw t hrt ht k hk; simp only [findNextQueryWalk] at hw
    cases hs : N.stepAssgn a ((N.stepPerm ω)^[r] i.1) with
    | inl j => rw [hs] at hw; cases hw
    | inr x' =>
      rw [hs] at hw; dsimp only at hw
      have hsp := (N.stepAssgn_spec a _).2 ω hω x' hs
      by_cases htr : t = r
      · subst htr; exact hsp.2 k hk
      · have hx' : x' = (N.stepPerm ω)^[r + 1] i.1 := by rw [iterate_succ_apply']; exact hsp.1
        rw [hx'] at hw
        have hr1 : r + 1 < N.pathLen ω i := by omega
        have hnot := not_mem_of_lt_hitTime (N.stepPerm ω) N.pins i (Nat.succ_pos r) hr1
        simp only [hnot, ↓reduceIte] at hw
        exact ih (r + 1) hr1 (by omega) hw t (by omega) ht k hk

lemma findNextQueryWalk_none_eq (N : SwitchNetwork Port M) (a : Assgn M) (k : Fin M) :
    ∀ (fuel : ℕ) (x : Port), N.findNextQueryWalk a fuel x = some k → a k = none := by
  intro fuel; induction fuel with
  | zero => intro _ h; simp [findNextQueryWalk] at h
  | succ fuel ih =>
    intro x h; simp only [findNextQueryWalk] at h
    cases hs : N.stepAssgn a x with
    | inl j => rw [hs] at h; exact Option.some.inj h ▸ (N.stepAssgn_spec a x).1 j hs |>.2
    | inr x' =>
      rw [hs] at h; dsimp only at h
      by_cases hm : x' ∈ N.pins
      · simp only [hm, ↓reduceIte] at h; cases h
      · simp only [hm, ↓reduceIte] at h; exact ih x' h

lemma unseenCount_update_lt (a : Assgn M) {k : Fin M} (hk : a k = none) (b : Bool) :
    unseenCount (update a k (some b)) + 1 = unseenCount a := by
  unfold unseenCount
  have hf : univ.filter (fun j => update a k (some b) j = none) = (univ.filter (fun j => a j = none)).erase k := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  rw [hf]; exact card_erase_add_one (mem_filter.mpr ⟨mem_univ k, hk⟩)

def AllNodesVisited (N : SwitchNetwork Port M) (T : Finset N.pins) (a : Assgn M) : DTree M → Prop
  | DTree.leaf => True
  | DTree.branch k lo hi => (∀ ω ∈ cyl a, 1 ≤ N.visitCount T ω k) ∧
      AllNodesVisited N T (update a k (some false)) lo ∧ AllNodesVisited N T (update a k (some true)) hi

lemma buildTreeAux_props (N : SwitchNetwork Port M) (T : Finset N.pins) (ord : List N.pins)
    (hord : ∀ i, i ∈ ord ↔ i ∈ T) :
    ∀ (fuel : ℕ) (a : Assgn M), unseenCount a ≤ fuel →
      let t := N.buildTreeAux ord fuel a
      DTree.WellFormed a t ∧ AllNodesVisited N T a t ∧
      (∀ i ∈ T, ∀ ω₀ : Cfg M,
        DTree.Resolves (cyl (N.trace ω₀ i)) a t ∧ DTree.QueriesAllOn (cyl (N.trace ω₀ i)) (N.usedSwitches ω₀ i) a t) := by
  intro fuel; induction fuel with
  | zero =>
    intro a hle
    have hfull : ∀ k, (a k).isSome := fun k => by
      have hm : k ∉ univ.filter (fun j => a j = none) := by rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)]; simp
      simp only [mem_filter, mem_univ, true_and] at hm
      cases hak : a k with | none => exact absurd hak hm | some _ => rfl
    refine ⟨trivial, trivial, fun i _ ω₀ => ⟨?_, fun _ k _ => hfull k⟩⟩
    by_cases hex : ∃ ω ∈ cyl a, ω ∈ cyl (N.trace ω₀ i)
    · left; rcases hex with ⟨ω₁, hω₁a, hω₁c⟩; intro ω hωa
      have heq : ω = ω₁ := funext fun k => by
        cases hak : a k with
        | none => have h := hfull k; rw [hak] at h; cases h
        | some b => rw [(mem_cyl_iff.mp hωa) k b hak, (mem_cyl_iff.mp hω₁a) k b hak]
      exact heq ▸ hω₁c
    · right; push Not at hex; exact hex
  | succ fuel ih =>
    intro a hle; simp only [buildTreeAux]
    cases hq : N.findNextQuery ord a with
    | none =>
      have hall_fn : ∀ i ∈ T, ∀ ω₁ ∈ cyl a, ∀ k ∈ N.usedSwitches ω₁ i, (a k).isSome := by
        intro i hi ω₁ hω₁ k hk
        have hpin := List.findSome?_eq_none_iff.mp hq i ((hord i).mpr hi)
        rw [mem_usedSwitches_iff] at hk
        have hex : ∃ t < N.pathLen ω₁ i, N.portSwitch ((N.stepPerm ω₁)^[t] i.1) = some k := by
          rcases hk with h1 | h2
          · rcases mem_image.mp h1 with ⟨t, ht, hEq⟩
            exact ⟨t, mem_range.mp ht, (N.portSwitch_eq_some_iff _ k).mpr (Or.inl hEq)⟩
          · rcases mem_image.mp h2 with ⟨t, ht, hEq⟩
            exact ⟨t, mem_range.mp ht, (N.portSwitch_eq_some_iff _ k).mpr (Or.inr hEq)⟩
        rcases hex with ⟨t, ht, htk⟩
        exact N.findNextQueryWalk_none a i ω₁ hω₁ (Fintype.card Port) 0
          (hitTime_pos (N.stepPerm ω₁) N.pins i)
          (by unfold pathLen; simpa using hitTime_le_card (N.stepPerm ω₁) N.pins i) hpin t (Nat.zero_le t) ht k htk
      have htr_mem : ∀ i ω₀ ω₁, ω₁ ∈ cyl (N.trace ω₀ i) → ∀ k ∈ N.usedSwitches ω₀ i, k ∈ N.usedSwitches ω₁ i := by
        intro i ω₀ ω₁ hω₁c k hk0
        have hm : ω₁ ∈ univ.filter (fun ω => N.trace ω i = N.trace ω₀ i) := by rw [N.trace_fiber_eq_cyl]; exact hω₁c
        have h1 := congrFun (mem_filter.mp hm).2 k; unfold trace at h1; simp only [hk0, ↓reduceIte] at h1
        split_ifs at h1 with hmem; exact hmem
      refine ⟨trivial, trivial, fun i hi ω₀ => ⟨?_, fun ⟨ω₁, hω₁a, hω₁c⟩ k hk0 => hall_fn i hi ω₁ hω₁a k (htr_mem i ω₀ ω₁ hω₁c k hk0)⟩⟩
      by_cases hex : ∃ ω ∈ cyl a, ω ∈ cyl (N.trace ω₀ i)
      · left; rcases hex with ⟨ω₁, hω₁a, hω₁c⟩; intro ω hωa; rw [mem_cyl_iff]; intro k b hkb
        have hk0 : k ∈ N.usedSwitches ω₀ i := by unfold trace at hkb; split_ifs at hkb with hm; exact hm
        have his := hall_fn i hi ω₁ hω₁a k (htr_mem i ω₀ ω₁ hω₁c k hk0)
        cases hak : a k with
        | none => rw [hak] at his; cases his
        | some b' => rw [(mem_cyl_iff.mp hωa) k b' hak, ← (mem_cyl_iff.mp hω₁a) k b' hak, (mem_cyl_iff.mp hω₁c) k b hkb]
      · right; push Not at hex; exact hex
    | some k =>
      rcases List.findSome?_eq_some_iff.mp hq with ⟨_, i₀, _, hord_eq, hpin, _⟩
      have hk : a k = none := N.findNextQueryWalk_none_eq a k (Fintype.card Port) _ hpin
      have h0 := ih (update a k (some false)) (by have := unseenCount_update_lt a hk false; omega)
      have h1 := ih (update a k (some true)) (by have := unseenCount_update_lt a hk true; omega)
      refine ⟨⟨hk, h0.1, h1.1⟩, ⟨fun ω hω => ?_, h0.2.1, h1.2.1⟩,
        fun i hi ω₀ => ⟨⟨(h0.2.2 i hi ω₀).1, (h1.2.2 i hi ω₀).1⟩, ⟨(h0.2.2 i hi ω₀).2, (h1.2.2 i hi ω₀).2⟩⟩⟩
      exact card_pos.mpr ⟨i₀, mem_filter.mpr ⟨(hord i₀).mp (by rw [hord_eq]; simp),
        (N.findNextQueryWalk_some a i₀ ω hω (Fintype.card Port) 0 k (hitTime_pos (N.stepPerm ω) N.pins i₀) hpin).2⟩⟩

lemma node_excess_nonpos (N : SwitchNetwork Port M) (T : Finset N.pins)
    {p : Fin M → ℝ} (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) {ν : Cfg M → ℝ} (hν : ∀ ω, 0 ≤ ν ω)
    {g : Finset N.pins → ℝ} (htilt : ∀ ω, ν ω = g (T.image (N.nextPin ω)) * prodWeight p ω)
    (a : Assgn M) (k : Fin M) (hk : a k = none) (hvis : ∀ ω ∈ cyl a, 1 ≤ N.visitCount T ω k) :
    ∑ ω ∈ cyl a, (N.visitCount T ω k : ℝ) * DTree.logRatio p ν a k ω ≤
    ∑ ω ∈ cyl a, DTree.logRatio p ν a k ω := by
  set A2 := (cyl a).filter (fun ω => N.visitCount T ω k = 2)
  have hdiff : ∑ ω ∈ cyl a, (N.visitCount T ω k : ℝ) * DTree.logRatio p ν a k ω -
      ∑ ω ∈ cyl a, DTree.logRatio p ν a k ω = ∑ ω ∈ A2, DTree.logRatio p ν a k ω := by
    rw [← sum_sub_distrib, sum_filter]
    refine sum_congr rfl (fun ω hω => ?_)
    have hlo := hvis ω hω; have hhi := N.visitCount_le_two T ω k
    rcases (show N.visitCount T ω k = 1 ∨ N.visitCount T ω k = 2 by omega) with h1 | h2 <;> [simp [h1]; (simp [h2]; ring)]
  suffices hA2 : ∑ ω ∈ A2, DTree.logRatio p ν a k ω ≤ 0 by linarith
  set A20 := A2.filter (fun ω => ω k = false); set A21 := A2.filter (fun ω => ω k = true)
  set W0 := ∑ ω ∈ A20, ν ω; set W1 := ∑ ω ∈ A21, ν ω; set W := W0 + W1
  have hA2_split : ∑ ω ∈ A2, DTree.logRatio p ν a k ω =
      W0 * Real.log (DTree.nodeCondProb ν a k false / bitProb (p k) false) +
      W1 * Real.log (DTree.nodeCondProb ν a k true / bitProb (p k) true) := by
    have hnot : A2.filter (fun ω => ¬ ω k = false) = A21 := by ext ω; simp only [mem_filter, A21]; cases ω k <;> simp
    rw [← sum_filter_add_sum_filter_not A2 (fun ω => ω k = false), hnot, sum_mul, sum_mul]
    congr 1 <;> exact sum_congr rfl (fun ω hω => by simp [DTree.logRatio, (mem_filter.mp hω).2])
  rw [hA2_split]
  have hflip_eq : W0 * p k = W1 * (1 - p k) := by
    have hbij : image (fun ω => flipBit ω k) A20 = A21 := by
      ext ω; simp only [mem_image, mem_filter, A20, A21, A2]
      refine ⟨?_, ?_⟩
      · rintro ⟨ω', ⟨⟨hc, h2⟩, hf⟩, rfl⟩
        exact ⟨⟨(flipBit_mem_cyl_iff hk ω').mpr hc, (N.flipBit_invariance_of_visitCount_eq_two T ω' k h2).1⟩, by rw [flipBit_self, hf]; rfl⟩
      · rintro ⟨⟨hc, h2⟩, ht⟩
        exact ⟨flipBit ω k, ⟨⟨(flipBit_mem_cyl_iff hk ω).mpr hc, (N.flipBit_invariance_of_visitCount_eq_two T ω k h2).1⟩,
          by rw [flipBit_self, ht]; rfl⟩, flipBit_involutive k ω⟩
    calc W0 * p k = ∑ ω ∈ A20, ν ω * bitProb (p k) (!ω k) := by
          rw [sum_mul]; exact sum_congr rfl (fun ω hω => by rw [(mem_filter.mp hω).2]; simp [bitProb])
      _ = ∑ ω ∈ A20, ν (flipBit ω k) * bitProb (p k) (ω k) := sum_congr rfl (fun ω hω => by
          have hinv := N.flipBit_invariance_of_visitCount_eq_two T ω k (mem_filter.mp (mem_filter.mp hω).1).2
          rw [htilt ω, htilt (flipBit ω k), hinv.2, mul_assoc, mul_assoc, prodWeight_flipBit_mul])
      _ = (∑ ω ∈ A20, ν (flipBit ω k)) * (1 - p k) := by
          rw [sum_mul]; exact sum_congr rfl (fun ω hω => by rw [(mem_filter.mp hω).2]; simp [bitProb])
      _ = W1 * (1 - p k) := by dsimp only [W1]; rw [← hbij, sum_image (fun _ _ _ _ h => (flipBit_involutive k).injective h)]
  have hW0 : W0 = W * (1 - p k) := by linarith
  have hW1 : W1 = W * p k := by linarith
  by_cases hWz : W = 0
  · rw [hW0, hW1, hWz]; simp
  · have hWp : 0 < W := lt_of_le_of_ne (add_nonneg (sum_nonneg fun ω _ => hν ω) (sum_nonneg fun ω _ => hν ω)) (Ne.symm hWz)
    have hle_b : ∀ b : Bool, (∑ ω ∈ A2.filter (fun ω => ω k = b), ν ω) ≤ ∑ ω ∈ cyl (update a k (some b)), ν ω := fun b =>
      sum_le_sum_of_subset_of_nonneg (fun ω hω => by
        rw [cyl_update a hk b, mem_filter]; exact ⟨(mem_filter.mp (mem_filter.mp hω).1).1, (mem_filter.mp hω).2⟩) (fun _ _ _ => hν _)
    have hsD := DTree.sum_cyl_split (f := ν) a hk
    have hDp : 0 < ∑ ω ∈ cyl a, ν ω := by linarith [hle_b false, hle_b true]
    have hcr := bernoulli_cross_nonpos (hp k).1 (hp k).2 (r0 := DTree.nodeCondProb ν a k false)
      (r1 := DTree.nodeCondProb ν a k true)
      (div_nonneg (sum_nonneg fun ω _ => hν ω) hDp.le) (div_nonneg (sum_nonneg fun ω _ => hν ω) hDp.le)
      (by unfold DTree.nodeCondProb; rw [← add_div, hsD, div_self hDp.ne'])
      (fun hq => div_pos (lt_of_lt_of_le (by change 0 < W0; rw [hW0]; exact mul_pos hWp hq) (hle_b false)) hDp)
      (fun hq => div_pos (lt_of_lt_of_le (by change 0 < W1; rw [hW1]; exact mul_pos hWp hq) (hle_b true)) hDp)
    rw [hW0, hW1]; simp only [bitProb, Bool.false_eq_true, ↓reduceIte]; nlinarith

/-- Section 1 Eq (4): Sum of single-path trace relative entropies is bounded by full KL divergence. -/
theorem kl_trace_sum_le (N : SwitchNetwork Port M) (T : Finset N.pins)
    {p : Fin M → ℝ} (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    {ν : Cfg M → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (hνsum : ∑ ω, ν ω = 1)
    {g : Finset N.pins → ℝ} (htilt : ∀ ω, ν ω = g (T.image (N.nextPin ω)) * prodWeight p ω) :
    ∑ i ∈ T, klDiv (pushforward ν (fun ω => N.trace ω i))
      (pushforward (prodWeight p) (fun ω => N.trace ω i)) ≤ klDiv ν (prodWeight p) := by
  have hac : ∀ ω, prodWeight p ω = 0 → ν ω = 0 := fun ω h => by rw [htilt ω, h, mul_zero]
  set ord := T.toList; have hord : ∀ i, i ∈ ord ↔ i ∈ T := fun _ => mem_toList
  set t := N.globalTree ord
  have hprops := N.buildTreeAux_props T ord hord M (fun _ => none) (by unfold unseenCount; simp)
  have hwf := hprops.1; have hvis := hprops.2.1
  have hsingle : ∀ i ∈ T,
      klDiv (pushforward ν (fun ω => N.trace ω i)) (pushforward (prodWeight p) (fun ω => N.trace ω i)) ≤
      DTree.nodeSum (fun a k => ∑ ω ∈ cyl a, if k ∈ N.usedSwitches ω i then DTree.logRatio p ν a k ω else 0)
        (fun _ => none) t := by
    intro i hi; unfold klDiv
    let pν := pushforward ν (fun ω => N.trace ω i)
    let pμ := pushforward (prodWeight p) (fun ω => N.trace ω i)
    let img := univ.image (fun ω => N.trace ω i)
    have hkl_img : ∑ tr : Assgn M, pν tr * Real.log (pν tr / pμ tr) = ∑ tr ∈ img, pν tr * Real.log (pν tr / pμ tr) := by
      symm; refine sum_subset (subset_univ img) (fun tr _ hnot => ?_)
      have hf : univ.filter (fun ω => N.trace ω i = tr) = ∅ :=
        filter_eq_empty_iff.mpr (fun ω _ heq => hnot (mem_image.mpr ⟨ω, mem_univ ω, heq⟩))
      simp [pν, pushforward, hf]
    rw [show ∑ tr : Assgn M, pushforward ν (fun ω => N.trace ω i) tr *
          Real.log (pushforward ν (fun ω => N.trace ω i) tr / pushforward (prodWeight p) (fun ω => N.trace ω i) tr) =
        ∑ tr ∈ img, pν tr * Real.log (pν tr / pμ tr) from hkl_img]
    have hterm : ∀ tr ∈ img, pν tr * Real.log (pν tr / pμ tr) ≤
        DTree.nodeSum (fun a k => if (tr k).isSome then
          ∑ ω ∈ cyl a, if ω ∈ cyl tr then DTree.logRatio p ν a k ω else 0 else 0) (fun _ => none) t := by
      intro tr htr; rcases mem_image.mp htr with ⟨ω₀, _, rfl⟩
      set C := cyl (N.trace ω₀ i)
      simp only [pν, pμ, pushforward, N.trace_fiber_eq_cyl ω₀ i]
      by_cases hνCz : ∑ ω ∈ C, ν ω = 0
      · have hνC0 := (sum_eq_zero_iff_of_nonneg (fun ω _ => hν ω)).mp hνCz
        rw [hνCz, zero_mul, DTree.nodeSum_eq_zero_of_wf _ t hwf (fun a k _ => by
          split_ifs <;> [exact sum_eq_zero (fun ω _ => by split_ifs with hC <;> [simp [DTree.logRatio, hνC0 ω hC]; rfl]); rfl])]
      · have hνCp : 0 < ∑ ω ∈ C, ν ω := lt_of_le_of_ne (sum_nonneg fun ω _ => hν ω) (Ne.symm hνCz)
        have hμCp : 0 < ∑ ω ∈ C, prodWeight p ω :=
          lt_of_le_of_ne (sum_nonneg fun ω _ => prodWeight_nonneg hp ω) (Ne.symm fun hz =>
            hνCz (sum_eq_zero fun ω hω => hac ω ((sum_eq_zero_iff_of_nonneg fun x _ => prodWeight_nonneg hp x).mp hz ω hω)))
        have hchain := DTree.leafKL_eq_root_add_stepKLSum (ν₁ := fun ω => if ω ∈ C then ν ω else 0) (ν₂ := ν)
          (fun ω => by split_ifs <;> [exact hν ω; exact le_rfl]) hν (fun ω h => by split_ifs <;> [exact h; rfl])
          (fun _ => none) t hwf
        rw [DTree.leafKL_restrict_eq_zero_of_resolves _ t (hprops.2.2 i hi ω₀).1, cyl_none, hνsum, div_one,
            sum_ite_mem univ C, univ_inter] at hchain
        have hge := DTree.stepKLSum_restrict_ge hν (N.trace ω₀ i) (fun _ => none) t hwf
        have hμCp_eq : ∑ ω ∈ C, prodWeight p ω = ∏ k ∈ N.usedSwitches ω₀ i, bitProb (p k) (ω₀ k) := by
          rw [sum_cyl_prodWeight, ← univ_inter (N.usedSwitches ω₀ i), ← prod_ite_mem]
          exact prod_congr rfl (fun k _ => by unfold trace; split_ifs <;> rfl)
        have hbp : ∀ k ∈ N.usedSwitches ω₀ i, 0 < bitProb (p k) (ω₀ k) := fun k hk =>
          lt_of_le_of_ne (bitProb_nonneg (hp k).1 (hp k).2 (ω₀ k))
            (Ne.symm fun hz => hμCp.ne' (hμCp_eq.trans (prod_eq_zero hk hz)))
        have hlogμ := DTree.nodeSum_indicator_cyl_eq_of_on (f := fun k ω => ν ω * Real.log (bitProb (p k) (ω k)))
          (N.usedSwitches ω₀ i) C (fun _ => none) t hwf (hprops.2.2 i hi ω₀).2
        have hrhs : (∑ ω ∈ cyl (fun _ => none), if ω ∈ C then
            ∑ k ∈ (N.usedSwitches ω₀ i).filter (fun _ => (none : Option Bool) = none), ν ω * Real.log (bitProb (p k) (ω k)) else 0) =
            (∑ ω ∈ C, ν ω) * Real.log (∑ ω ∈ C, prodWeight p ω) := by
          have hft : (N.usedSwitches ω₀ i).filter (fun _ => (none : Option Bool) = none) = N.usedSwitches ω₀ i := by simp
          rw [cyl_none, hft, hμCp_eq, Real.log_prod (fun k hk => (hbp k hk).ne'), sum_mul, sum_ite_mem univ C, univ_inter]
          exact sum_congr rfl (fun ω hω => by
            rw [← mul_sum]; congr 1; exact sum_congr rfl (fun k hk => by rw [(mem_cyl_iff.mp hω) k (ω₀ k) (by simp [trace, hk])]))
        rw [hrhs] at hlogμ; rw [Real.log_div hνCp.ne' hμCp.ne', mul_sub]
        have hsum0 : DTree.nodeSum (fun a k =>
            (if (N.trace ω₀ i k).isSome then ∑ ω ∈ cyl a, if ω ∈ C then DTree.logRatio p ν a k ω else 0 else 0) +
            ((if (N.trace ω₀ i k).isSome then ∑ ω ∈ cyl a, if ω ∈ C then ν ω * (- Real.log (DTree.nodeCondProb ν a k (ω k))) else 0 else 0) +
             (if k ∈ N.usedSwitches ω₀ i then ∑ ω ∈ cyl a, if ω ∈ C then ν ω * Real.log (bitProb (p k) (ω k)) else 0 else 0)))
            (fun _ => none) t = 0 := by
          refine DTree.nodeSum_eq_zero_of_wf _ t hwf (fun a k hk => ?_)
          have his_iff : (N.trace ω₀ i k).isSome = true ↔ k ∈ N.usedSwitches ω₀ i := by unfold trace; split_ifs with hm <;> simp [hm]
          by_cases hk0 : k ∈ N.usedSwitches ω₀ i
          · simp only [his_iff.mpr hk0, hk0, ↓reduceIte]; rw [← sum_add_distrib, ← sum_add_distrib]
            refine sum_eq_zero (fun ω hωa => ?_); split_ifs with hωC
            · by_cases hνz : ν ω = 0
              · simp [DTree.logRatio, hνz]
              · have hνp : 0 < ν ω := lt_of_le_of_ne (hν ω) (Ne.symm hνz)
                have hbp' : 0 < bitProb (p k) (ω k) := ((mem_cyl_iff.mp hωC) k (ω₀ k) (by simp [trace, hk0])).symm ▸ hbp k hk0
                have hmu : ω ∈ cyl (update a k (some (ω k))) := by rw [cyl_update a hk (ω k), mem_filter]; exact ⟨hωa, rfl⟩
                have hrp : 0 < DTree.nodeCondProb ν a k (ω k) :=
                  div_pos (lt_of_lt_of_le hνp (single_le_sum (fun x _ => hν x) hmu)) (lt_of_lt_of_le hνp (single_le_sum (fun x _ => hν x) hωa))
                unfold DTree.logRatio; rw [Real.log_div hrp.ne' hbp'.ne']; ring
            · simp
          · have hnf : (N.trace ω₀ i k).isSome = false := by cases hc : (N.trace ω₀ i k).isSome <;> [rfl; exact absurd (his_iff.mp hc) hk0]
            simp [hnf, hk0]
        rw [DTree.nodeSum_add, DTree.nodeSum_add] at hsum0; linarith
    refine le_trans (sum_le_sum hterm) ?_
    rw [DTree.nodeSum_sum]
    refine le_of_eq (DTree.nodeSum_congr _ t (fun a k => ?_))
    trans ∑ ω ∈ cyl a, ∑ tr ∈ img, if (tr k).isSome ∧ ω ∈ cyl tr then DTree.logRatio p ν a k ω else 0
    · rw [← sum_comm]; exact sum_congr rfl (fun tr _ => by by_cases hs : (tr k).isSome = true <;> simp [hs])
    · refine sum_congr rfl (fun ω _ => ?_)
      have huniq : ∀ tr ∈ img, ω ∈ cyl tr ↔ tr = N.trace ω i := fun tr htr => by
        rcases mem_image.mp htr with ⟨ω₀, _, rfl⟩; rw [← N.trace_fiber_eq_cyl ω₀ i, mem_filter]; simp [eq_comm]
      rw [sum_eq_single (N.trace ω i)]
      · have hmem := (huniq _ (mem_image.mpr ⟨ω, mem_univ ω, rfl⟩)).mpr rfl
        have his : (N.trace ω i k).isSome = true ↔ k ∈ N.usedSwitches ω i := by unfold trace; split_ifs with hm <;> simp [hm]
        by_cases hk : k ∈ N.usedSwitches ω i
        · simp [his.mpr hk, hmem, hk]
        · have hnf : ¬ ((N.trace ω i k).isSome = true) := fun h => hk (his.mp h); simp [hnf, hk]
      · intro tr htr hne; simp [show ω ∉ cyl tr from fun h => hne ((huniq tr htr).mp h)]
      · intro hnot; exact absurd (mem_image.mpr ⟨ω, mem_univ ω, rfl⟩) hnot
  have hsumT : ∑ i ∈ T, klDiv (pushforward ν (fun ω => N.trace ω i)) (pushforward (prodWeight p) (fun ω => N.trace ω i)) ≤
      DTree.nodeSum (fun a k => ∑ ω ∈ cyl a, (N.visitCount T ω k : ℝ) * DTree.logRatio p ν a k ω) (fun _ => none) t := by
    have hle := sum_le_sum hsingle; rw [DTree.nodeSum_sum] at hle
    have hrew : DTree.nodeSum (fun a k => ∑ i ∈ T, ∑ ω ∈ cyl a,
          if k ∈ N.usedSwitches ω i then DTree.logRatio p ν a k ω else 0) (fun _ => none) t =
        DTree.nodeSum (fun a k => ∑ ω ∈ cyl a, (N.visitCount T ω k : ℝ) * DTree.logRatio p ν a k ω) (fun _ => none) t :=
      DTree.nodeSum_congr _ t (fun a k => by
        rw [sum_comm]; exact sum_congr rfl (fun ω _ => by rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]; rfl))
    rw [hrew] at hle; exact hle
  have hnode_le : ∀ (a : Assgn M) (tr0 : DTree M), DTree.WellFormed a tr0 → AllNodesVisited N T a tr0 →
      DTree.nodeSum (fun a k => ∑ ω ∈ cyl a, (N.visitCount T ω k : ℝ) * DTree.logRatio p ν a k ω) a tr0 ≤
      DTree.nodeSum (fun a k => ∑ ω ∈ cyl a, DTree.logRatio p ν a k ω) a tr0 := by
    intro a tr0 hwf' hvis'; induction tr0 generalizing a with
    | leaf => simp [DTree.nodeSum]
    | branch k lo hi ih0 ih1 =>
      simp only [DTree.nodeSum]
      linarith [N.node_excess_nonpos T hp hν htilt a k hwf'.1 hvis'.1, ih0 _ hwf'.2.1 hvis'.2.1, ih1 _ hwf'.2.2 hvis'.2.2]
  have hstep := hnode_le (fun _ => none) t hwf hvis
  rw [← DTree.stepKLSum_prodWeight_eq_nodeSum hp hac (fun _ => none) t hwf] at hstep
  have hch := DTree.leafKL_eq_root_add_stepKLSum hν (prodWeight_nonneg hp) hac (fun _ => none) t hwf
  rw [cyl_none, hνsum, sum_prodWeight_eq_one, div_one, Real.log_one, mul_zero, zero_add] at hch
  have hlf := DTree.leafKL_le_sum_cyl hν (prodWeight_nonneg hp) hac (fun _ => none) t hwf
  rw [cyl_none] at hlf; exact le_trans hsumT (le_trans hstep (hch ▸ hlf))

/-- Section 1 Eq (3): Negative correlation inequality for products of nonnegative weights. -/
theorem expect_prod_le_prod_expect (N : SwitchNetwork Port M) (T : Finset N.pins)
    {p : Fin M → ℝ} (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) {w : N.pins → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑ ω : Cfg M, prodWeight p ω * (∏ i ∈ T, w (N.nextPin ω i)) ≤
      ∏ i ∈ T, (∑ ω : Cfg M, prodWeight p ω * w (N.nextPin ω i)) := by
  set Z := ∑ ω : Cfg M, prodWeight p ω * (∏ i ∈ T, w (N.nextPin ω i))
  have hZ0 : 0 ≤ Z := sum_nonneg fun ω _ => mul_nonneg (prodWeight_nonneg hp ω) (prod_nonneg fun _ _ => hw _)
  by_cases hZz : Z = 0
  · rw [hZz]; exact prod_nonneg fun _ _ => sum_nonneg fun ω _ => mul_nonneg (prodWeight_nonneg hp ω) (hw _)
  · have hZp : 0 < Z := lt_of_le_of_ne hZ0 (Ne.symm hZz)
    set g : Finset N.pins → ℝ := fun S => (∏ y ∈ S, w y) / Z
    set ν : Cfg M → ℝ := fun ω => g (T.image (N.nextPin ω)) * prodWeight p ω
    have hν_eq : ∀ ω, ν ω = (∏ i ∈ T, w (N.nextPin ω i)) / Z * prodWeight p ω := fun ω => by
      dsimp [ν, g]; rw [prod_image (fun _ _ _ _ h => (N.nextPin ω).injective h)]
    have hν_nn : ∀ ω, 0 ≤ ν ω := fun ω => by
      rw [hν_eq ω]; exact mul_nonneg (div_nonneg (prod_nonneg fun _ _ => hw _) hZp.le) (prodWeight_nonneg hp ω)
    have hν_sum : ∑ ω, ν ω = 1 := by
      rw [show ∑ ω, ν ω = Z / Z by dsimp [Z]; rw [sum_div]; exact sum_congr rfl fun ω _ => by rw [hν_eq ω]; ring, div_self hZp.ne']
    have hac : ∀ ω, prodWeight p ω = 0 → ν ω = 0 := fun ω h => by rw [hν_eq ω, h, mul_zero]
    have hwi : ∀ {ω}, 0 < ν ω → ∀ i ∈ T, 0 < w (N.nextPin ω i) := fun {ω} hω i hi =>
      lt_of_le_of_ne (hw _) (Ne.symm fun h0 => by rw [hν_eq ω, prod_eq_zero hi h0, zero_div, zero_mul] at hω; exact hω.ne' rfl)
    have hkl : klDiv ν (prodWeight p) = (∑ i ∈ T, ∑ ω, ν ω * Real.log (w (N.nextPin ω i))) - Real.log Z := by
      unfold klDiv; rw [sum_comm]
      have hsub : ∑ ω, ν ω * Real.log (ν ω / prodWeight p ω) =
          ∑ ω, (∑ i ∈ T, ν ω * Real.log (w (N.nextPin ω i)) - ν ω * Real.log Z) :=
        sum_congr rfl (fun ω _ => by
          by_cases hνz : ν ω = 0
          · simp [hνz]
          · have hνp : 0 < ν ω := lt_of_le_of_ne (hν_nn ω) (Ne.symm hνz)
            have hμp : 0 < prodWeight p ω := lt_of_le_of_ne (prodWeight_nonneg hp ω) (Ne.symm fun h => hνz (hac ω h))
            rw [show ν ω / prodWeight p ω = (∏ i ∈ T, w (N.nextPin ω i)) / Z by rw [hν_eq ω, mul_div_cancel_right₀ _ hμp.ne'],
                Real.log_div (prod_pos (hwi hνp)).ne' hZp.ne', Real.log_prod (fun i hi => (hwi hνp i hi).ne'), mul_sub, mul_sum])
      rw [hsub, sum_sub_distrib, ← sum_mul, hν_sum, one_mul]
    have h4 := N.kl_trace_sum_le T hp hν_nn hν_sum (g := g) (fun _ => rfl)
    have hEi : ∀ i ∈ T, 0 < ∑ ω : Cfg M, prodWeight p ω * w (N.nextPin ω i) := fun i hi => by
      have hex : ∃ ω, 0 < ν ω := by
        by_contra h; push Not at h; linarith [sum_eq_zero (s := univ) (fun ω _ => le_antisymm (h ω) (hν_nn ω))]
      rcases hex with ⟨ω0, hω0⟩
      exact lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (prodWeight_nonneg hp ω0) (Ne.symm fun h => hω0.ne' (hac ω0 h))) (hwi hω0 i hi))
        (single_le_sum (fun ω _ => mul_nonneg (prodWeight_nonneg hp ω) (hw _)) (mem_univ ω0))
    have hgibbs : ∀ i ∈ T, (∑ ω, ν ω * Real.log (w (N.nextPin ω i))) -
        klDiv (pushforward ν (fun ω => N.trace ω i)) (pushforward (prodWeight p) (fun ω => N.trace ω i)) ≤
        Real.log (∑ ω, prodWeight p ω * w (N.nextPin ω i)) := by
      intro i hi; classical
      let wTr : Assgn M → ℝ := fun tr => if h : ∃ ω, N.trace ω i = tr then w (N.nextPin h.choose i) else 0
      have hwTr : ∀ ω, wTr (N.trace ω i) = w (N.nextPin ω i) := fun ω => by
        have hex : ∃ ω', N.trace ω' i = N.trace ω i := ⟨ω, rfl⟩
        simp only [wTr, hex, ↓reduceDIte]; exact congrArg w (N.nextPin_eq_of_trace_eq hex.choose_spec)
      have hg := gibbs_variational_ineq (w := wTr)
        (pushforward_nonneg hν_nn (fun ω => N.trace ω i))
        (pushforward_nonneg (prodWeight_nonneg hp) (fun ω => N.trace ω i))
        (fun tr => by dsimp only [wTr]; split_ifs <;> [exact hw _; exact le_rfl])
        (by rw [sum_pushforward, hν_sum])
        (pushforward_abs_cont (prodWeight_nonneg hp) hac (fun ω => N.trace ω i))
        (fun tr hpos => by
          have hex : ∃ ω ∈ univ.filter (fun ω => N.trace ω i = tr), 0 < ν ω := by
            by_contra h; push Not at h
            have h0 : pushforward ν (fun ω => N.trace ω i) tr = 0 :=
              sum_eq_zero (fun ω hω => le_antisymm (h ω hω) (hν_nn ω))
            linarith
          rcases hex with ⟨ω, hωf, hωp⟩
          rw [← (mem_filter.mp hωf).2, hwTr ω]; exact hwi hωp i hi)
      have hpf : ∀ (q : Cfg M → ℝ) (F : ℝ → ℝ),
          ∑ tr, pushforward q (fun ω => N.trace ω i) tr * F (wTr tr) = ∑ ω, q ω * F (w (N.nextPin ω i)) := fun q F => by
        unfold pushforward; simp_rw [sum_mul]
        rw [← sum_fiberwise_of_maps_to (g := fun ω => N.trace ω i) (t := univ) (fun _ _ => mem_univ _)
          (f := fun ω => q ω * F (w (N.nextPin ω i)))]
        exact sum_congr rfl (fun _ _ => sum_congr rfl (fun ω hω => by rw [← (mem_filter.mp hω).2, hwTr ω]))
      rw [hpf ν Real.log, hpf (prodWeight p) (fun x => x)] at hg; exact hg
    have hlog : Real.log Z ≤ Real.log (∏ i ∈ T, (∑ ω : Cfg M, prodWeight p ω * w (N.nextPin ω i))) := by
      rw [Real.log_prod (fun i hi => (hEi i hi).ne')]
      have hsg := sum_le_sum hgibbs; rw [sum_sub_distrib] at hsg; linarith
    exact (Real.log_le_log_iff hZp (prod_pos hEi)).mp hlog

/-- Section 1 Eq (5): Probability that all test pins `T` map back into `T` is at most `r_T ^ m`. -/
theorem prob_avoid_pins_le (N : SwitchNetwork Port M) (T : Finset N.pins) (hT : T.Nonempty)
    {p : Fin M → ℝ} (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) :
    (∑ ω : Cfg M, if ∀ i ∈ T, N.nextPin ω i ∈ T then prodWeight p ω else 0) ≤
      ((1 / (T.card : ℝ)) *
        ∑ i ∈ T, ∑ ω : Cfg M, if N.nextPin ω i ∈ T then prodWeight p ω else 0) ^ T.card := by
  let w : N.pins → ℝ := fun x => if x ∈ T then 1 else 0
  have h3 := N.expect_prod_le_prod_expect T hp (w := w) (fun x => by dsimp only [w]; split_ifs <;> norm_num)
  have hlhs : ∑ ω : Cfg M, prodWeight p ω * (∏ i ∈ T, w (N.nextPin ω i)) =
      ∑ ω : Cfg M, if ∀ i ∈ T, N.nextPin ω i ∈ T then prodWeight p ω else 0 :=
    sum_congr rfl (fun ω _ => by
      split_ifs with hall
      · rw [prod_eq_one (fun i hi => by dsimp only [w]; simp [hall i hi]), mul_one]
      · push Not at hall; rcases hall with ⟨i, hi, hnot⟩
        rw [prod_eq_zero hi (by dsimp only [w]; simp [hnot]), mul_zero])
  have hpeq : ∏ i ∈ T, (∑ ω : Cfg M, prodWeight p ω * w (N.nextPin ω i)) =
      ∏ i ∈ T, (∑ ω : Cfg M, if N.nextPin ω i ∈ T then prodWeight p ω else 0) :=
    prod_congr rfl (fun i _ => sum_congr rfl (fun ω _ => by dsimp only [w]; split_ifs <;> ring))
  rw [hlhs, hpeq] at h3
  set m := T.card; have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hT.card_pos
  let z : N.pins → ℝ := fun i => ∑ ω : Cfg M, if N.nextPin ω i ∈ T then prodWeight p ω else 0
  have hz : ∀ i ∈ T, 0 ≤ z i := fun i _ => sum_nonneg fun ω _ => by split_ifs <;> [exact prodWeight_nonneg hp ω; exact le_rfl]
  have hamgm := Real.geom_mean_le_arith_mean_weighted T (fun _ => 1 / (m : ℝ)) z
    (fun _ _ => div_nonneg zero_le_one hm.le) (by rw [sum_const, nsmul_eq_mul, mul_one_div_cancel hm.ne']) hz
  rw [← mul_sum] at hamgm
  have hpow := pow_le_pow_left₀ (prod_nonneg fun i hi => Real.rpow_nonneg (hz i hi) _) hamgm m
  rw [← prod_pow, prod_congr rfl (fun i hi => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hz i hi), one_div_mul_cancel hm.ne', Real.rpow_one])] at hpow
  exact le_trans h3 hpow

/-- Section 1 Eq (5) with disjoint `E, T` covering `pins`. -/
theorem prob_avoid_disjoint_pins_le (N : SwitchNetwork Port M) (E T : Finset N.pins)
    (hdisj : Disjoint E T) (hcov : E ∪ T = univ) (hT : T.Nonempty)
    {p : Fin M → ℝ} (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) :
    (∑ ω : Cfg M, if ∀ i ∈ T, N.nextPin ω i ∉ E then prodWeight p ω else 0) ≤
      ((1 / (T.card : ℝ)) *
        ∑ i ∈ T, ∑ ω : Cfg M, if N.nextPin ω i ∉ E then prodWeight p ω else 0) ^ T.card := by
  have hiff : ∀ x : N.pins, x ∉ E ↔ x ∈ T := fun x =>
    ⟨fun hnot => (mem_union.mp (hcov ▸ mem_univ x)).resolve_left hnot, fun hxT hxE => disjoint_left.mp hdisj hxE hxT⟩
  simpa only [hiff] using N.prob_avoid_pins_le T hT hp

end SwitchNetwork

end SectionOneBounds

section TorusInstantiation

/-- Layered discrete-time switch network on `α` with `K` sequential swap layers,
per-layer bijections `R`, seam soft-pin switches `aux x ∈ E`, and hard pins `T₀` at layer `s₀`. -/
noncomputable def layeredSwitchNetwork {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {K : ℕ} (edges : Fin K → α × α) (hedges : ∀ s, (edges s).1 ≠ (edges s).2)
    (R : Fin (K + 1) → Equiv.Perm α) (s₀ : Fin (K + 1)) (T₀ : Finset α) :
    SwitchNetwork ((Fin (K + 1) × α) ⊕ α) (K + Fintype.card α) :=
  let eα : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let swFn : Fin (K + Fintype.card α) → ((Fin (K + 1) × α) ⊕ α) × ((Fin (K + 1) × α) ⊕ α) :=
    fun k => if h : k.1 < K then
      let s : Fin K := ⟨k.1, h⟩; (Sum.inl (s.castSucc, (edges s).1), Sum.inl (s.castSucc, (edges s).2))
    else let x : α := eα ⟨k.1 - K, by omega⟩; (Sum.inl (Fin.last K, x), Sum.inr x)
  let layerShift : Equiv.Perm (Fin (K + 1)) :=
    { toFun := fun s => if h : s.1 < K then ⟨s.1 + 1, by omega⟩ else 0
      invFun := fun s => if h : 0 < s.1 then ⟨s.1 - 1, by omega⟩ else Fin.last K
      left_inv := fun s => by
        ext; by_cases h : s.1 < K
        · simp only [h, ↓reduceDIte, Nat.succ_pos, Fin.val_mk]; omega
        · simp only [h, ↓reduceDIte, Fin.val_zero, lt_self_iff_false, Fin.val_last]; omega
      right_inv := fun s => by
        ext; by_cases h : 0 < s.1
        · have h1 : s.1 - 1 < K := by omega
          simp only [h, ↓reduceDIte, h1, Fin.val_mk]; omega
        · simp only [h, ↓reduceDIte, Fin.val_last, lt_self_iff_false, Fin.val_zero]; omega }
  let wirePerm : Equiv.Perm ((Fin (K + 1) × α) ⊕ α) :=
    { toFun := fun p => match p with | Sum.inl (s, x) => Sum.inl (layerShift s, R s x) | Sum.inr x => Sum.inr x
      invFun := fun p => match p with
        | Sum.inl (s, x) => Sum.inl (layerShift.symm s, (R (layerShift.symm s)).symm x) | Sum.inr x => Sum.inr x
      left_inv := fun p => by
        cases p with
        | inl sx =>
          change Sum.inl (layerShift.symm (layerShift sx.1), (R (layerShift.symm (layerShift sx.1))).symm (R sx.1 sx.2)) = Sum.inl sx
          rw [layerShift.symm_apply_apply, (R sx.1).symm_apply_apply]
        | inr _ => rfl
      right_inv := fun p => by
        cases p with
        | inl sx =>
          change Sum.inl (layerShift (layerShift.symm sx.1), R (layerShift.symm sx.1) ((R (layerShift.symm sx.1)).symm sx.2)) = Sum.inl sx
          rw [layerShift.apply_symm_apply, (R (layerShift.symm sx.1)).apply_symm_apply]
        | inr _ => rfl }
  { sw := swFn
    sw_ne := fun k => by
      dsimp [swFn]; split_ifs with h
      · exact fun heq => hedges ⟨k.1, h⟩ (congrArg Prod.snd (Sum.inl.inj heq))
      · simp
    sw_disjoint := fun k₁ k₂ hne => by
      dsimp [swFn]; split_ifs with h1 h2
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
          exact hne (Fin.ext (congrArg (fun z : Fin (K + 1) × α => z.1.1) (Sum.inl.inj heq)))
      · refine ⟨?_, by simp, ?_, by simp⟩ <;> intro heq <;>
          · have hfst := congrArg (fun z : Fin (K + 1) × α => z.1.1) (Sum.inl.inj heq); simp at hfst; omega
      · refine ⟨?_, ?_, by simp, by simp⟩ <;> intro heq <;>
          · have hfst := congrArg (fun z : Fin (K + 1) × α => z.1.1) (Sum.inl.inj heq); simp at hfst; omega
      · refine ⟨?_, by simp, by simp, ?_⟩
        · intro heq; have hv := congrArg Fin.val (eα.injective (congrArg Prod.snd (Sum.inl.inj heq))); dsimp at hv; exact hne (Fin.ext (by omega))
        · intro heq; have hv := congrArg Fin.val (eα.injective (Sum.inr.inj heq)); dsimp at hv; exact hne (Fin.ext (by omega))
    wire := wirePerm
    pins := (univ.image Sum.inr) ∪ (T₀.image (fun x => Sum.inl (s₀, x)))
    pins_nonempty := by
      rcases ‹Nonempty α› with ⟨x₀⟩
      exact ⟨Sum.inr x₀, mem_union_left _ (mem_image.mpr ⟨x₀, mem_univ x₀, rfl⟩)⟩ }

/-- Auxiliary soft-pin set `E` inside `pins` of `layeredSwitchNetwork`. -/
noncomputable def layeredAuxPins {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {K : ℕ} (edges : Fin K → α × α) (hedges : ∀ s, (edges s).1 ≠ (edges s).2)
    (R : Fin (K + 1) → Equiv.Perm α) (s₀ : Fin (K + 1)) (T₀ : Finset α) :
    Finset (layeredSwitchNetwork edges hedges R s₀ T₀).pins :=
  univ.filter (fun p => Sum.isRight p.1 = true)

/-- Hard test-pin set `T` at layer `s₀` inside `pins` of `layeredSwitchNetwork`. -/
noncomputable def layeredHardPins {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {K : ℕ} (edges : Fin K → α × α) (hedges : ∀ s, (edges s).1 ≠ (edges s).2)
    (R : Fin (K + 1) → Equiv.Perm α) (s₀ : Fin (K + 1)) (T₀ : Finset α) :
    Finset (layeredSwitchNetwork edges hedges R s₀ T₀).pins :=
  univ.filter (fun p => Sum.isLeft p.1 = true)

lemma layeredAuxPins_disjoint_hardPins {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {K : ℕ} (edges : Fin K → α × α) (hedges : ∀ s, (edges s).1 ≠ (edges s).2)
    (R : Fin (K + 1) → Equiv.Perm α) (s₀ : Fin (K + 1)) (T₀ : Finset α) :
    Disjoint (layeredAuxPins edges hedges R s₀ T₀) (layeredHardPins edges hedges R s₀ T₀) := by
  rw [disjoint_left]; intro ⟨p, _⟩ h1 h2
  cases p <;> simp [layeredAuxPins, layeredHardPins] at h1 h2

lemma layeredAuxPins_union_hardPins {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {K : ℕ} (edges : Fin K → α × α) (hedges : ∀ s, (edges s).1 ≠ (edges s).2)
    (R : Fin (K + 1) → Equiv.Perm α) (s₀ : Fin (K + 1)) (T₀ : Finset α) :
    layeredAuxPins edges hedges R s₀ T₀ ∪ layeredHardPins edges hedges R s₀ T₀ = univ := by
  ext ⟨p, _⟩; cases p <;> simp [layeredAuxPins, layeredHardPins]

lemma card_layeredHardPins {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {K : ℕ} (edges : Fin K → α × α) (hedges : ∀ s, (edges s).1 ≠ (edges s).2)
    (R : Fin (K + 1) → Equiv.Perm α) (s₀ : Fin (K + 1)) (T₀ : Finset α) :
    (layeredHardPins edges hedges R s₀ T₀).card = T₀.card := by
  refine card_bij (fun p _ => match p.1 with | Sum.inl (_, x) => x | Sum.inr x => x) ?_ ?_ ?_
  · rintro ⟨p, hp⟩ hmem
    cases p with
    | inl sx =>
      simp only [layeredSwitchNetwork, mem_union, mem_image, mem_univ, true_and] at hp
      rcases hp with ⟨_, h⟩ | ⟨x, hx, h⟩
      · cases h
      · cases h; exact hx
    | inr _ => simp [layeredHardPins] at hmem
  · rintro ⟨p₁, hp₁⟩ h1 ⟨p₂, hp₂⟩ h2 heq
    cases p₁ with
    | inr _ => simp [layeredHardPins] at h1
    | inl sx₁ =>
      cases p₂ with
      | inr _ => simp [layeredHardPins] at h2
      | inl sx₂ =>
        simp only [layeredSwitchNetwork, mem_union, mem_image, mem_univ, true_and] at hp₁ hp₂
        rcases hp₁ with ⟨_, h⟩ | ⟨x₁, _, h₁⟩; · cases h
        rcases hp₂ with ⟨_, h⟩ | ⟨x₂, _, h₂⟩; · cases h
        cases h₁; cases h₂; dsimp only at heq; subst heq; rfl
  · intro x hx
    have hmem : Sum.inl (s₀, x) ∈ (layeredSwitchNetwork edges hedges R s₀ T₀).pins :=
      mem_union_right _ (mem_image.mpr ⟨x, hx, rfl⟩)
    exact ⟨⟨Sum.inl (s₀, x), hmem⟩, by simp [layeredHardPins], rfl⟩

end TorusInstantiation

section DiscreteDissipation

variable {α : Type*} [Fintype α] [DecidableEq α]

def swapStepOp (u v : α) (δ : ℝ) (Y : α → ℝ) : α → ℝ :=
  fun x => if x = u then (1 - δ) * Y u + δ * Y v else if x = v then (1 - δ) * Y v + δ * Y u else Y x

/-- L2 dissipation identity for a single Bernoulli(`δ`) swap step on `u ≠ v`. -/
theorem l2_dissipation_swapStep {u v : α} (huv : u ≠ v) (δ : ℝ) (Y : α → ℝ) :
    (∑ x : α, (Y x) ^ 2) - (∑ x : α, (swapStepOp u v δ Y x) ^ 2) =
      2 * δ * (1 - δ) * (Y u - Y v) ^ 2 := by
  rw [← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ u),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨huv.symm, mem_univ v⟩),
      sum_eq_zero (fun x hx => by simp [swapStepOp, ne_of_mem_erase (mem_of_mem_erase hx), ne_of_mem_erase hx]), add_zero]
  simp only [swapStepOp, ↓reduceIte, huv.symm]; ring

omit [DecidableEq α] in
lemma l2_norm_perm_invariant (R : Equiv.Perm α) (Y : α → ℝ) :
    ∑ x : α, (Y (R x)) ^ 2 = ∑ x : α, (Y x) ^ 2 :=
  Fintype.sum_equiv R _ _ (fun _ => rfl)

/-- Convex truncation function `Ψ_h(z) = ∫_0^z (u ∧ h) du`. -/
noncomputable def psiTrunc (h z : ℝ) : ℝ := if z ≤ h then z ^ 2 / 2 else h * z - h ^ 2 / 2

lemma psiTrunc_eq_shift (h z : ℝ) :
    psiTrunc h z = h ^ 2 / 2 + h * (z - h) + (min (z - h) 0) ^ 2 / 2 := by
  unfold psiTrunc; by_cases hz : z ≤ h
  · simp only [hz, ↓reduceIte, min_eq_left (show z - h ≤ 0 by linarith)]; ring
  · simp only [hz, ↓reduceIte, min_eq_right (show 0 ≤ z - h by linarith)]; ring

lemma psiTrunc_mono {h a b : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) (hab : a ≤ b) :
    psiTrunc h a ≤ psiTrunc h b := by
  unfold psiTrunc; by_cases ha' : a ≤ h <;> by_cases hb' : b ≤ h <;> simp only [ha', hb', ↓reduceIte] <;> nlinarith

/-- Two-point convex truncation dissipation inequality for eq (Q6). -/
theorem psiTrunc_swap_two_point (h a b δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    psiTrunc h a + psiTrunc h b - psiTrunc h ((1 - δ) * a + δ * b) -
      psiTrunc h ((1 - δ) * b + δ * a) ≥ δ * (1 - δ) * (min a h - min b h) ^ 2 := by
  set x := a - h; set y := b - h
  have hmin : min a h - min b h = min x 0 - min y 0 := by
    have h1 : min (a - h) 0 + h = min a h := by rw [← min_add_add_right]; simp
    have h2 : min (b - h) 0 + h = min b h := by rw [← min_add_add_right]; simp
    linarith
  rw [psiTrunc_eq_shift h a, psiTrunc_eq_shift h b, psiTrunc_eq_shift h _, psiTrunc_eq_shift h _,
      show (1 - δ) * a + δ * b - h = (1 - δ) * x + δ * y by ring,
      show (1 - δ) * b + δ * a - h = (1 - δ) * y + δ * x by ring, hmin]
  have hcore : ∀ u v : ℝ, u ≤ v →
      (min u 0) ^ 2 / 2 + (min v 0) ^ 2 / 2 - (min ((1 - δ) * u + δ * v) 0) ^ 2 / 2 -
        (min ((1 - δ) * v + δ * u) 0) ^ 2 / 2 ≥ δ * (1 - δ) * (min u 0 - min v 0) ^ 2 := by
    intro u v huv; by_cases hu : 0 ≤ u
    · rw [min_eq_right hu, min_eq_right (le_trans hu huv), min_eq_right (by nlinarith), min_eq_right (by nlinarith)]; norm_num
    · push Not at hu; by_cases hv : v ≤ 0
      · rw [min_eq_left hu.le, min_eq_left hv, min_eq_left (by nlinarith), min_eq_left (by nlinarith)]; nlinarith
      · push Not at hv; rw [min_eq_left hu.le, min_eq_right hv.le, sub_zero]
        have h1 : (1 - δ) * u ≤ min ((1 - δ) * u + δ * v) 0 := le_min (by nlinarith) (by nlinarith)
        have h2 : δ * u ≤ min ((1 - δ) * v + δ * u) 0 := le_min (by nlinarith) (by nlinarith)
        have h3 := min_le_right ((1 - δ) * u + δ * v) 0
        have h4 := min_le_right ((1 - δ) * v + δ * u) 0
        nlinarith
  rcases le_total x y with hxy | hyx
  · linarith [hcore x y hxy]
  · have hsq : (min y 0 - min x 0) ^ 2 = (min x 0 - min y 0) ^ 2 := by ring
    linarith [hcore y x hyx]

/-- Single swap-step convex truncation dissipation over `α` (eq (Q6)). -/
theorem psiTrunc_dissipation_swapStep (h : ℝ) {u v : α} (huv : u ≠ v) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (Y : α → ℝ) :
    δ * (1 - δ) * (min (Y u) h - min (Y v) h) ^ 2 ≤
      (∑ z : α, psiTrunc h (Y z)) - (∑ z : α, psiTrunc h (swapStepOp u v δ Y z)) := by
  rw [← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ u),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨huv.symm, mem_univ v⟩),
      sum_eq_zero (fun z hz => by simp [swapStepOp, ne_of_mem_erase (mem_of_mem_erase hz), ne_of_mem_erase hz]), add_zero]
  simp only [swapStepOp, ↓reduceIte, huv.symm]; linarith [psiTrunc_swap_two_point h (Y u) (Y v) δ hδ0 hδ1]

def trajStep {K : ℕ} (edges : Fin K → α × α) (δ : Fin K → ℝ) (R : Fin K → Equiv.Perm α)
    (Y₀ : α → ℝ) : (k : ℕ) → k ≤ K → (α → ℝ)
  | 0, _ => Y₀
  | k + 1, hk =>
    let s : Fin K := ⟨k, hk⟩
    fun x => swapStepOp (edges s).1 (edges s).2 (δ s) (trajStep edges δ R Y₀ k (Nat.le_of_succ_le hk)) (R s x)

/-- Full period convex truncation dissipation bound (eq (Q6)). -/
theorem psiTrunc_dissipation_period {K : ℕ} (edges : Fin K → α × α)
    (hedges : ∀ s, (edges s).1 ≠ (edges s).2) (δ : Fin K → ℝ) (hδ : ∀ s, 0 ≤ δ s ∧ δ s ≤ 1)
    (R : Fin K → Equiv.Perm α) (h : ℝ) (Y₀ : α → ℝ) :
    ∑ s : Fin K, δ s * (1 - δ s) *
      (min (trajStep edges δ R Y₀ s.1 s.2.le (edges s).1) h -
       min (trajStep edges δ R Y₀ s.1 s.2.le (edges s).2) h) ^ 2 ≤
      (∑ z : α, psiTrunc h (Y₀ z)) - (∑ z : α, psiTrunc h (trajStep edges δ R Y₀ K le_rfl z)) := by
  have htele : ∀ (m : ℕ) (hm : m ≤ K),
      ∑ s : Fin m, δ ⟨s.1, lt_of_lt_of_le s.2 hm⟩ * (1 - δ ⟨s.1, lt_of_lt_of_le s.2 hm⟩) *
        (min (trajStep edges δ R Y₀ s.1 (le_trans s.2.le hm) (edges ⟨s.1, lt_of_lt_of_le s.2 hm⟩).1) h -
         min (trajStep edges δ R Y₀ s.1 (le_trans s.2.le hm) (edges ⟨s.1, lt_of_lt_of_le s.2 hm⟩).2) h) ^ 2 ≤
        (∑ z : α, psiTrunc h (Y₀ z)) - (∑ z : α, psiTrunc h (trajStep edges δ R Y₀ m hm z)) := by
    intro m; induction m with
    | zero => intro _; simp [trajStep]
    | succ m ih =>
      intro hm; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      have hstep := psiTrunc_dissipation_swapStep h (hedges ⟨m, hm⟩) (hδ ⟨m, hm⟩).1 (hδ ⟨m, hm⟩).2
        (trajStep edges δ R Y₀ m (Nat.le_of_succ_le hm))
      have hperm : ∑ z : α, psiTrunc h (trajStep edges δ R Y₀ (m + 1) hm z) =
          ∑ z : α, psiTrunc h (swapStepOp (edges ⟨m, hm⟩).1 (edges ⟨m, hm⟩).2 (δ ⟨m, hm⟩)
            (trajStep edges δ R Y₀ m (Nat.le_of_succ_le hm)) z) :=
        Fintype.sum_equiv (R ⟨m, hm⟩) _ _ (fun _ => rfl)
      rw [hperm]; linarith [ih (Nat.le_of_succ_le hm)]
  exact htele K le_rfl

/-- Endpoint bound `∑_z (Ψ_h(v_start z) - Ψ_h(v_end z)) ≤ h` of eq (Q6) for single hard pin `x`. -/
theorem psiTrunc_period_le_h {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (x : α) (v_start v_end : α → ℝ)
    (hvs0 : ∀ z, 0 ≤ v_start z) (hvsx : v_start x ≤ 1)
    (hve0 : 0 ≤ v_end x) (hle : ∀ z, z ≠ x → v_start z ≤ v_end z) :
    (∑ z : α, psiTrunc h (v_start z)) - (∑ z : α, psiTrunc h (v_end z)) ≤ h := by
  rw [← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ x)]
  have hrest : ∑ z ∈ univ.erase x, (psiTrunc h (v_start z) - psiTrunc h (v_end z)) ≤ 0 :=
    sum_nonpos (fun z hz => by linarith [psiTrunc_mono hh0 (hvs0 z) (hle z (ne_of_mem_erase hz))])
  have h1 := psiTrunc_mono hh0 (hvs0 x) hvsx
  have h2 : 0 ≤ psiTrunc h (v_end x) := by
    have := psiTrunc_mono hh0 le_rfl hve0; have h0 : psiTrunc h 0 = 0 := by unfold psiTrunc; simp [hh0]
    linarith
  have h3 : psiTrunc h 1 = h - h ^ 2 / 2 := by
    unfold psiTrunc; by_cases h1le : (1 : ℝ) ≤ h
    · have heq : h = 1 := le_antisymm hh1 h1le; subst heq; simp; ring
    · simp [h1le]
  nlinarith [sq_nonneg h]

noncomputable def dirichletForm (U : Matrix α α ℝ) (v : α → ℝ) : ℝ :=
  dotProduct v (((1 : Matrix α α ℝ) - (1 / 2 : ℝ) • (U + Uᵀ)).mulVec v)

lemma dirichletForm_eq_sub (U : Matrix α α ℝ) (v : α → ℝ) :
    dirichletForm U v = (∑ x : α, (v x) ^ 2) - dotProduct v (U.mulVec v) := by
  unfold dirichletForm
  have hsym : dotProduct v (Uᵀ.mulVec v) = dotProduct v (U.mulVec v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, mul_sum]
    rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul, hsym]
  rw [show dotProduct v v = ∑ x : α, (v x) ^ 2 from sum_congr rfl (fun x _ => (sq (v x)).symm)]; ring

lemma dirichletForm_transpose (U : Matrix α α ℝ) (v : α → ℝ) :
    dirichletForm Uᵀ v = dirichletForm U v := by
  unfold dirichletForm; rw [Matrix.transpose_transpose, add_comm]

/-- Coercivity `q ‖v‖₂² ≤ 𝒟(v)` for `U = a • K` with `K` doubly stochastic and `q = 1 - a`. -/
theorem dirichletForm_ge_q_mul_l2 {K : Matrix α α ℝ}
    (hKnn : ∀ i j, 0 ≤ K i j) (hKrow : ∀ i, ∑ j, K i j = 1) (hKcol : ∀ j, ∑ i, K i j = 1)
    {a : ℝ} (ha0 : 0 ≤ a) (v : α → ℝ) :
    (1 - a) * (∑ x : α, (v x) ^ 2) ≤ dirichletForm (a • K) v := by
  rw [dirichletForm_eq_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hle : dotProduct v (K.mulVec v) ≤ ∑ x : α, (v x) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, mul_sum]
    calc ∑ i, ∑ j, v i * (K i j * v j)
        ≤ ∑ i, ∑ j, K i j * ((v i) ^ 2 + (v j) ^ 2) / 2 := sum_le_sum fun i _ => sum_le_sum fun j _ => by
          have := mul_nonneg (hKnn i j) (sq_nonneg (v i - v j)); linarith
      _ = (∑ i, (v i) ^ 2 * (∑ j, K i j)) / 2 + (∑ j, (v j) ^ 2 * (∑ i, K i j)) / 2 := by
          simp_rw [mul_add, add_div, sum_add_distrib, ← sum_div]
          congr 1
          · congr 1; exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
          · congr 1; rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = ∑ x : α, (v x) ^ 2 := by simp only [hKrow, hKcol, mul_one]; ring
  nlinarith

/-- Section 2 Eq (6): Hitting-probability and Dirichlet-form identities. -/
theorem eq6_hitting_dirichlet_identities (U : Matrix α α ℝ) (T : Finset α) (f : α → ℝ)
    (hfT : ∀ x ∈ T, f x = 1) (hfOut : ∀ x ∉ T, f x = (Uᵀ.mulVec f) x) :
    let η : α → ℝ := fun x => if x ∈ T then 1 else 0
    let g : α → ℝ := fun x => f x - η x
    dotProduct (U.mulVec η) f = (T.card : ℝ) - dirichletForm U f ∧
    (T.card : ℝ) - dirichletForm U f =
      dotProduct (U.mulVec η) η + dotProduct ((U + Uᵀ).mulVec η) g - dirichletForm U g := by
  intro η g
  have hU : ∀ u v : α → ℝ, dotProduct (U.mulVec u) v = dotProduct u (Uᵀ.mulVec v) := fun u v => by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, sum_mul, mul_sum]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h1 : dotProduct (U.mulVec η) f = (T.card : ℝ) - dirichletForm U f := by
    rw [dirichletForm_eq_sub, hU]
    have hD : (∑ x : α, (f x) ^ 2) - dotProduct f (U.mulVec f) = dotProduct f (f - Uᵀ.mulVec f) := by
      rw [dotProduct_sub, ← hU, dotProduct_comm (U.mulVec f) f]; simp [dotProduct, sq]
    rw [hD]
    have hsupp : dotProduct f (f - Uᵀ.mulVec f) = ∑ x ∈ T, (1 - (Uᵀ.mulVec f) x) := by
      unfold dotProduct
      rw [← sum_subset (subset_univ T) (fun x _ hx => by simp [Pi.sub_apply, hfOut x hx])]
      exact sum_congr rfl (fun x hx => by simp [Pi.sub_apply, hfT x hx])
    have hηd : dotProduct η (Uᵀ.mulVec f) = ∑ x ∈ T, (Uᵀ.mulVec f) x := by
      unfold dotProduct
      rw [← sum_subset (subset_univ T) (fun x _ hx => by simp [η, hx])]
      exact sum_congr rfl (fun x hx => by simp [η, hx])
    rw [hsupp, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hηd]; ring
  refine ⟨h1, ?_⟩
  rw [dirichletForm_eq_sub, dirichletForm_eq_sub]
  have hf_eq : f = η + g := funext fun x => by simp [g]
  have hηg : dotProduct η g = 0 := sum_eq_zero fun x _ => by
    dsimp only [η, g]; split_ifs with hx <;> [rw [hfT x hx]; skip] <;> ring
  have hηsq : ∑ x : α, (η x) ^ 2 = (T.card : ℝ) := by
    rw [← sum_subset (subset_univ T) (fun x _ hx => by simp [η, hx])]; simp [η]
  have hfsq : ∑ x : α, (f x) ^ 2 = (T.card : ℝ) + ∑ x : α, (g x) ^ 2 := by
    have h2 : ∑ x : α, (f x) ^ 2 = (∑ x : α, (η x) ^ 2) + 2 * dotProduct η g + ∑ x : α, (g x) ^ 2 := by
      simp only [dotProduct, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by dsimp only [g]; ring
    rw [h2, hηsq, hηg]; ring
  have hUf : dotProduct f (U.mulVec f) =
      dotProduct η (U.mulVec η) + dotProduct ((U + Uᵀ).mulVec η) g + dotProduct g (U.mulVec g) := by
    rw [hf_eq, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, Matrix.add_mulVec, add_dotProduct]
    have c1 : dotProduct η (U.mulVec g) = dotProduct (Uᵀ.mulVec η) g := by
      rw [dotProduct_comm η, hU, dotProduct_comm]
    have c2 : dotProduct g (U.mulVec η) = dotProduct (U.mulVec η) g := dotProduct_comm _ _
    rw [c1, c2]; ring
  rw [hfsq, hUf, dotProduct_comm (U.mulVec η) η]; ring

/-- Section 2 Eq (7) algebraic identity: `‖g‖₂² - ‖V g‖₂² = 2 𝒟_V(g) - ‖g - V g‖₂²`. -/
theorem eq7_l2_diff_identity (V : Matrix α α ℝ) (g : α → ℝ) :
    (∑ x : α, (g x) ^ 2) - (∑ x : α, (V.mulVec g x) ^ 2) =
      2 * dirichletForm V g - ∑ x : α, (g x - V.mulVec g x) ^ 2 := by
  rw [dirichletForm_eq_sub]; unfold dotProduct
  have h : (∑ x : α, (g x) ^ 2) - (∑ x : α, (V.mulVec g x) ^ 2) + ∑ x : α, (g x - V.mulVec g x) ^ 2 =
      2 * ((∑ x : α, (g x) ^ 2) - ∑ x : α, g x * V.mulVec g x) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  linarith

/-- Discrete-time period version of Section 2 Eq (7). -/
theorem eq7_discrete_period_dissipation {K : ℕ} (edges : Fin K → α × α)
    (hedges : ∀ s, (edges s).1 ≠ (edges s).2) (δ : Fin K → ℝ) (R : Fin K → Equiv.Perm α)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (K_mat : Matrix α α ℝ) (g : α → ℝ)
    (hK_act : K_mat.mulVec g = trajStep edges δ R g K le_rfl) :
    ∑ s : Fin K, δ s * (1 - δ s) *
      (trajStep edges δ R g s.1 s.2.le (edges s).1 -
       trajStep edges δ R g s.1 s.2.le (edges s).2) ^ 2 ≤ dirichletForm (a • K_mat) g := by
  have htele : ∀ (m : ℕ) (hm : m ≤ K),
      2 * ∑ s : Fin m, δ ⟨s.1, lt_of_lt_of_le s.2 hm⟩ * (1 - δ ⟨s.1, lt_of_lt_of_le s.2 hm⟩) *
        (trajStep edges δ R g s.1 (le_trans s.2.le hm) (edges ⟨s.1, lt_of_lt_of_le s.2 hm⟩).1 -
         trajStep edges δ R g s.1 (le_trans s.2.le hm) (edges ⟨s.1, lt_of_lt_of_le s.2 hm⟩).2) ^ 2 =
        (∑ x : α, (g x) ^ 2) - (∑ x : α, (trajStep edges δ R g m hm x) ^ 2) := by
    intro m; induction m with
    | zero => intro _; simp [trajStep]
    | succ m ih =>
      intro hm; rw [Fin.sum_univ_castSucc, mul_add]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hm)]
      have hstep := l2_dissipation_swapStep (hedges ⟨m, hm⟩) (δ ⟨m, hm⟩) (trajStep edges δ R g m (Nat.le_of_succ_le hm))
      have hperm := l2_norm_perm_invariant (R ⟨m, hm⟩)
        (swapStepOp (edges ⟨m, hm⟩).1 (edges ⟨m, hm⟩).2 (δ ⟨m, hm⟩) (trajStep edges δ R g m (Nat.le_of_succ_le hm)))
      change ∑ x, trajStep edges δ R g (m + 1) hm x ^ 2 = _ at hperm
      change _ + 2 * _ = _; linarith
  have hper := htele K le_rfl; rw [← hK_act] at hper
  have habs : ∑ x : α, ((a • K_mat).mulVec g x) ^ 2 ≤ ∑ x : α, (K_mat.mulVec g x) ^ 2 :=
    sum_le_sum fun x _ => by
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow]
      have : a ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (K_mat.mulVec g x)]
  linarith [eq7_l2_diff_identity (a • K_mat) g, sum_nonneg (s := univ) (fun x _ => sq_nonneg (g x - (a • K_mat).mulVec g x))]

end DiscreteDissipation

end Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
