import Conjectures.EdgePublic.FerroDisjointBlockDeficit.Window

noncomputable section
namespace FTOD.EndWindow
open Finset Equiv
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I] {τ : I → Perm A}
  {g f w : Perm A → ℝ} {d c : ℝ}

private lemma omit_step (J : Finset I) (hw : ∀ x, 0 ≤ w x)
    (hg : ∀ x, g x ≤ f x + d*w x) (hd : 0 ≤ d)
    (hc : 0 ≤ c) (hf : ∀ i u v, -c * w (u*v) ≤ f (u * τ i * v))
    (n : ℕ) (u : Perm A) :
    wordSum (fun i : J => τ i.val) g u n ≤ wordSum τ f u n +
      d * wordSum τ w u n + c*Jᶜ.card*n * wordSum τ w u (n-1) := by
  induction n generalizing u with
  | zero =>
    simpa [wordSum,FSM.net] using hg u
  | succ n ih =>
    have hb : ∑ i ∈ J, wordSum τ f (u * τ i) n ≤
        wordSum τ f u (n+1) + c*Jᶜ.card * wordSum τ w u n := by
      have hle : ∑ _ ∈ Jᶜ, -c * wordSum τ w u n ≤ ∑ i ∈ Jᶜ, wordSum τ f (u * τ i) n := by
        refine sum_le_sum fun i _ => ?_
        rw [wordSum,mul_sum,wordSum]
        exact sum_le_sum fun j _ => hf i u _
      rw [sum_const,nsmul_eq_mul] at hle
      rw [wordSum_succ,← sum_add_sum_compl J]
      linarith only [hle]
    have hd' (j : ℕ) : ∑ i ∈ J, wordSum τ w (u * τ i) j ≤ wordSum τ w u (j+1) := by
      rw [wordSum_succ]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => wordSum_nonneg _ hw _ _
    have hi : c*Jᶜ.card*n * (∑ i ∈ J, wordSum τ w (u * τ i) (n-1)) ≤
        c*Jᶜ.card*n * wordSum τ w u n := by
      cases n with
      | zero => simp
      | succ n => exact mul_le_mul_of_nonneg_left (hd' n) (by positivity)
    rw [wordSum_succ]
    refine (sum_le_sum (fun i _ => ih (u * τ i.val))).trans ?_
    simp only [sum_add_distrib,← mul_sum, univ_eq_attach,Nat.add_sub_cancel,
      Nat.cast_add,Nat.cast_one]
    rw [J.sum_attach (fun i => wordSum τ f (u * τ i) n),
      J.sum_attach (fun i => wordSum τ w (u * τ i) n),
      J.sum_attach (fun i => wordSum τ w (u * τ i) (n-1))]
    linarith only [hb,mul_le_mul_of_nonneg_left (hd' n) hd,hi]

lemma omit_total (J : Finset I) (hw : ∀ x, 0 ≤ w x)
    (hg : ∀ x, g x ≤ f x + d*w x) (hd : 0 ≤ d)
    (hc : 0 ≤ c) (hf : ∀ i u v, -c * w (u*v) ≤ f (u * τ i * v))
    {t : ℝ} (ht : 0 ≤ t) :
    FSM.totf (fun i : J => τ i.val) t g ≤ FSM.totf τ t f +
      (d + t*c*Jᶜ.card) * FSM.totf τ t w := by
  let a (n : ℕ) := t^n/(n.factorial:ℝ)
  let H (n : ℕ) := a n * (c*Jᶜ.card*n * wordSum τ w 1 (n-1))
  have he (n : ℕ) : H (n+1) = (t*c*Jᶜ.card) * (a n * wordSum τ w 1 n) := by
    simp only [H,a,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,pow_succ]
    field_simp
  have s (v : Perm A → ℝ) : HasSum (fun n => a n * wordSum τ v 1 n) (FSM.totf τ t v) := by
    simpa only [wordSum,one_mul,a,FSM.totf] using (FSM.tot_summable τ t v).hasSum
  have hh : HasSum H (t*c*Jᶜ.card * FSM.totf τ t w) := by
    have h1 : HasSum (fun n => H (n+1)) (t*c*Jᶜ.card * FSM.totf τ t w) := by
      simp_rw [he]
      exact (s w).mul_left _
    rw [← hasSum_nat_add_iff' 1]
    simpa only [sum_range_one,show H 0 = 0 by simp [H], sub_zero] using h1
  rw [add_mul,←add_assoc]
  let τ' := fun i : J => τ i.val
  have hsg : HasSum (fun n => a n * wordSum τ' g 1 n) (FSM.totf τ' t g) := by
    simpa only [wordSum,one_mul,a,FSM.totf] using (FSM.tot_summable τ' t g).hasSum
  refine hasSum_le ?_ hsg (((s f).add ((s w).mul_left d)).add hh)
  intro n
  have h := mul_le_mul_of_nonneg_left (omit_step J hw hg hd hc hf n 1)
    (show 0 ≤ a n by unfold a; positivity)
  simp only [H]
  exact h.trans_eq (by ring)

end FTOD.EndWindow
