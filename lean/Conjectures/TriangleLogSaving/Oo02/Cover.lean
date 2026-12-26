import Conjectures.TriangleLogSaving.Oo02.Scan
import Conjectures.TriangleLogSaving.Oo02.Geometry

namespace OO02
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

private lemma negTrue {b : Bool} (h : b ≠ true) : (!b) = true := by
  cases b <;> simp_all

lemma walk_sound (p : Pattern) (P : Item → Prop)
    (joint : ∀ e, P e → ∀ f, P f → together p e f = true)
    (k : ℕ) (l : List Item) (a : ℕ) (h : walk p k l a = true) :
    ∃ i, a.testBit i = true ∧ ∀ e ∈ l, P e → e.2.testBit i = true := by
  have done (m : List Item) (b : ℕ) (h : common m b ≠ 0) :
      ∃ i, b.testBit i = true ∧ ∀ e ∈ m, P e → e.2.testBit i = true := by
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero h
    obtain ⟨hb,hm⟩ := common_iff.mp hi
    exact ⟨i,hb,fun e he _ => hm e he⟩
  induction k generalizing l a with
  | zero => exact done l a (bne_iff_ne.mp h)
  | succ k ih =>
    cases l with
    | nil => exact done [] a (bne_iff_ne.mp h)
    | cons e l =>
      rw [walk,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne] at h
      rcases h with h|⟨h₀,h₁⟩
      · exact done _ _ h
      by_cases he : P e
      · obtain ⟨i,hi,hf⟩ := ih _ _ h₁
        rw [Nat.testBit_and,Bool.and_eq_true] at hi
        refine ⟨i,hi.1,?_⟩
        intro f fm fp
        rcases List.mem_cons.mp fm with rfl | fm
        · exact hi.2
        exact hf f (List.mem_filter.mpr ⟨fm,joint _ he _ fp⟩) fp
      · obtain ⟨i,hi,hf⟩ := ih _ _ h₀
        refine ⟨i,hi,?_⟩
        intro f fm fp
        rcases List.mem_cons.mp fm with rfl | fm
        · exact (he fp).elim
        exact hf f fm fp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem cover (t : Bool) (H : Family) (hV : H ⊆ V t) (hsize : 2 ≤ H.card)
    (hbad : ¬ works t H) : ∃ i < size t, H ⊆ block t i := by
  obtain ⟨p,hp,hm,hj⟩ := geometry hV hsize hbad
  let P : Item → Prop := fun e => e ∈ items t ∧ pairSet e.1 ∈ H ∧ flat p e.1 ≠ true
  have joint : ∀ e, P e → ∀ f, P f → together p e f = true := by
    rintro e ⟨he,he',ef⟩ f ⟨hf,hf',ff⟩
    by_cases h : e.1 = f.1
    · simp only [together,h,beq_self_eq_true,Bool.true_or]
    obtain ⟨ha,hs⟩ := hj _ (in_candidates he) he' _ (in_candidates hf) hf' h ef ff
    apply Bool.or_eq_true_iff.mpr
    right
    have h0 : (apart e.1 f.1 || (special p e.1 && special p f.1)) ≠ true := by
      rw [ne_eq,Bool.or_eq_true,Bool.and_eq_true]
      exact not_or.mpr ⟨ha,hs⟩
    exact negTrue h0
  have h := List.all_eq_true.mp (scanned t) p hp
  unfold scan at h
  obtain ⟨i,hi,hw⟩ := walk_sound p P joint _ _ _ h
  obtain ⟨hi,hs⟩ := common_iff.mp hi
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hi
  refine ⟨i,hi,?_⟩
  intro C hc
  obtain ⟨e,he,rfl⟩ := included (hV hc)
  apply (has_bit he).mpr
  by_cases hf : flat p e.1 = true
  · exact hs e (List.mem_filter.mpr ⟨he,hf⟩)
  have hsoft : soft t p e = true :=
    Bool.and_eq_true_iff.mpr ⟨negTrue hf,
      hm _ (in_candidates he) hc⟩
  exact hw e (keep_order (List.mem_filter.mpr ⟨he,hsoft⟩) p) ⟨he,hc,hf⟩
end
end OO02
