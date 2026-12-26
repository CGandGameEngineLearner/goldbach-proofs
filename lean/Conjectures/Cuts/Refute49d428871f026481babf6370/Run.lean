import Conjectures.Cuts.Refute49d428871f026481babf6370.Branches
namespace RH.Search
open Finset OE OI OI.Search
open scoped Classical

lemma failed {α : Type} (g : ℕ → α → ℕ) (hz : ∀ s, g 0 s = 0) (l : List α) :
    l.foldl g 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons,hz,ih]

lemma passed {α : Type} (g : ℕ → α → ℕ) (hz : ∀ s, g 0 s = 0)
    {pc : ℕ} {l : List α} (hs : l.foldl g pc ≠ 0) : ∀ s ∈ l, ∃ k, g k s ≠ 0 := by
  induction l generalizing pc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons] at hs
    intro s h
    rcases List.mem_cons.mp h with rfl|h
    · refine ⟨pc,fun he => hs ?_⟩
      rw [he,failed g hz]
    · exact ih hs s h

variable {U : Finset ℕ} {R : Rules} {instr : ℕ → ℕ} {accept : ℕ → ℕ → ℕ → Bool}

lemma run_zero (fuel u v : ℕ) : run R instr accept fuel 0 u v = 0 := by
  cases fuel <;> simp [run]

theorem complete (rule : Implication) {fuel pc a c : ℕ}
    (h : U ∈ pool)
    (ha : bits a ⊆ U) (hc : bits c ⊆ D \ U)
    (hr : run R instr accept fuel pc a c ≠ 0) :
    ∃ op u v, bits u ⊆ U ∧ bits v ⊆ D \ U ∧ accept op u v = true := by
  induction fuel generalizing pc a c with
  | zero => simp [run] at hr
  | succ n ih =>
    have hp : pc ≠ 0 := by rintro rfl; exact hr (run_zero _ _ _)
    have he : OI.Search.hit (a &&& c) ≠ true := by
      rw [ne_eq,hit_iff,bits_inter]
      rintro ⟨x,hx⟩
      exact (mem_sdiff.mp (hc (mem_inter.mp hx).2)).2 (ha (mem_inter.mp hx).1)
    have hd : pop a ≤ 85 := by
      rw [←card_bits]
      exact (card_le_card ha).trans (props h).2
    have hf : (OI.Search.hit (a &&& c) || decide (85 < pop a)) ≠ true := by
      rw [ne_eq,Bool.or_eq_true,decide_eq_true_eq]
      exact not_or.mpr ⟨he,not_lt.mpr hd⟩
    rw [run,ite_eq_right hp,ite_eq_right hf] at hr
    by_cases hop : instr pc < 1195
    · rw [ite_eq_left hop] at hr
      have hn : branches R (instr pc) a c ≠ [] := by
        intro hs
        simp [hs] at hr
      have hi : (branches R (instr pc) a c).isEmpty ≠ true := by simpa using hn
      rw [ite_eq_right hi] at hr
      obtain ⟨s,hs,fs⟩ := branches_sound rule h (u:=a) (v:=c) ⟨ha,hc⟩ hop hn
      obtain ⟨j,hj⟩ := passed (fun k (s : State) => run R instr accept n k s.1 s.2)
        (fun _ => run_zero _ _ _) hr s hs
      exact ih fs.1 fs.2 hj
    · rw [ite_eq_right hop] at hr
      split at hr
      next hgood =>
        exact ⟨_,a,c,ha,hc,hgood⟩
      exact (hr rfl).elim

end RH.Search
