import Conjectures.TriangleLogSaving.Oh04.WideBranches
namespace OI.Search
open Finset OE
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

variable {U : Finset ℕ} {mode : Bool} {R : Rules} {instr : ℕ → ℕ} {accept : ℕ → Bool}

lemma run_zero (fuel u v : ℕ) : run mode R instr accept fuel 0 u v = 0 := by
  cases fuel <;> simp [run]

lemma conclude {a c : ℕ} (h : U ∈ pool) (ha : bits a ⊆ U) (hc : bits c ⊆ D \ U)
    (he : a ||| c = world) : U = bits a := by
  apply Subset.antisymm _ ha
  intro x hx
  have hd := (props h).1 hx
  rw [←bits_world,←he,bits_union,mem_union] at hd
  exact hd.resolve_right (fun he' => (mem_sdiff.mp (hc he')).2 hx)

theorem complete (rule : Implication) {fuel pc a c : ℕ}
    (h : U ∈ pool) (hw : mode = true → U ∈ wide)
    (ha : bits a ⊆ U) (hc : bits c ⊆ D \ U)
    (hr : run mode R instr accept fuel pc a c ≠ 0) :
    ∃ u, U = bits u ∧ accept u = true := by
  induction fuel generalizing pc a c with
  | zero => simp [run] at hr
  | succ n ih =>
    have hp : pc ≠ 0 := by rintro rfl; exact hr (run_zero _ _ _)
    have he : hit (a &&& c) ≠ true := by
      rw [ne_eq,hit_iff,bits_inter]
      rintro ⟨x,hx⟩
      exact (mem_sdiff.mp (hc (mem_inter.mp hx).2)).2 (ha (mem_inter.mp hx).1)
    have hd : pop a ≤ 85 := by
      rw [←card_bits]
      exact (card_le_card ha).trans (props h).2
    have hf : (hit (a &&& c) || decide (85 < pop a)) ≠ true := by
      rw [ne_eq,Bool.or_eq_true,decide_eq_true_eq]
      exact not_or.mpr ⟨he,not_lt.mpr hd⟩
    rw [run,if_neg hp,if_neg hf] at hr
    by_cases hop : instr pc < 1195
    · rw [if_pos hop] at hr
      have hn : branches mode R (instr pc) a c ≠ [] := by
        intro hs
        simp [hs] at hr
      have hi : (branches mode R (instr pc) a c).isEmpty ≠ true := by simpa using hn
      rw [if_neg hi] at hr
      obtain ⟨s,hs,fs⟩ := branches_sound rule h hw (u:=a) (v:=c) ⟨ha,hc⟩ hop hn
      obtain ⟨j,hj⟩ := passed (fun k (s : State) => run mode R instr accept n k s.1 s.2)
        (fun _ => run_zero _ _ _) hr s hs
      exact ih fs.1 fs.2 hj
    · rw [if_neg hop] at hr
      split at hr
      next hgood =>
        rw [Bool.and_eq_true,beq_iff_eq] at hgood
        exact ⟨a,conclude h ha hc hgood.1,hgood.2⟩
      exact (hr rfl).elim

end OI.Search

