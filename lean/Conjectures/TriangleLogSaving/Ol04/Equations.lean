import Conjectures.TriangleLogSaving.Ol04.Bans
import Conjectures.TriangleLogSaving.Ol04.Masks
namespace OL
open Finset Bans
open scoped Classical

private theorem ban_rule (f : ℕ → ℕ) (hf : ∀ i ∈ L, f i ∈ opts i)
    (hp : passes I (row f)) (d v : ℕ) (h : hasRule d v)
    (hg : ∀ i ∈ L, Bans.guard d v i (f i)) : False := by
  obtain ⟨w, hw, rfl, rfl⟩ := h
  obtain ⟨hx,hy,hz,hxy,hxz,hyz,hsmall⟩ := Bans.checked w hw
  have hbig := (hp w.x hx w.y hy w.z hz hxy hxz hyz).1
  apply Nat.not_le_of_gt hsmall (hbig.trans (Finset.card_le_card ?_))
  intro i hi
  obtain ⟨hiI, ha, hb⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hiI, ?_⟩
  let M := if i ∈ L then RR i (f i) else R i
  have bit (x : ℕ) (hxd : x ∈ D) : M.testBit x = true ↔ x ∈ row f i := by
    by_cases hil : i ∈ L
    · simp only [M, row, hil, ite_true, RR, Nat.testBit_or, Bool.or_eq_true,
        Nat.testBit_two_pow, decide_eq_true_eq, R_eq i hiI x hxd, Finset.mem_insert]
      rw [or_comm, eq_comm]
    · simp [M, hil, row, R_eq i hiI x hxd]
  have diff (a b : Bool) : (a != b) = true ↔ (a = true ↔ ¬ b = true) := by
    cases a <;> cases b <;> decide
  have hhit : hits w M = true := by
    simp only [hits, Bool.and_eq_true, diff, bit _ hx, bit _ hy, bit _ hz]
    exact ⟨ha, hb⟩
  by_cases hil : i ∈ L
  · rw [possible, ite_eq_left hil]
    refine List.any_eq_true.mpr ⟨f i, hf i hil, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true (hg i hil), ?_⟩
    simpa only [M, ite_eq_left hil] using hhit
  · simpa only [possible, M, ite_eq_right hil] using hhit

theorem necessary (f : ℕ → ℕ) (hf : ∀ i ∈ L, f i ∈ opts i)
    (hp : passes I (row f)) : shape f := by
  have first (d : ℕ) (hd : d ∈ L) (hpre : d ≠ 21 → f 21 ∈ allowed 21) :
      f d ∈ allowed d := by
    by_contra hbad
    apply ban_rule f hf hp d (f d) (coverage.1 d hd _ (hf d hd) hbad)
    have hlt : d < 175 := by
      simp [L] at hd
      omega
    intro i hi
    unfold Bans.guard
    rw [ite_eq_right (by omega : d ≠ 175), ite_eq_right (by omega : d ≠ 176)]
    exact ⟨fun h he => he.symm ▸ hpre h, fun he => congrArg f he⟩
  have h21 := first 21 (by decide) fun h => (h rfl).elim
  refine ⟨fun i hi => first i hi (fun _ => h21), ?_, ?_⟩
  · intro h22
    by_contra hbad
    apply ban_rule f hf hp 175 0 coverage.2.1
    intro i hi
    unfold Bans.guard
    rw [ite_eq_left rfl]
    exact ⟨fun _ he => he.symm ▸ h21, fun he => he.symm ▸ h22, fun he => he.symm ▸ hbad⟩
  · intro h22
    by_contra hbad
    apply ban_rule f hf hp 176 0 coverage.2.2
    intro i hi
    unfold Bans.guard
    rw [ite_eq_right (by decide : 176 ≠ 175), ite_eq_left rfl]
    refine ⟨fun _ he => he.symm ▸ h21, fun he => he.symm ▸ h22, ?_⟩
    intro h1 h2 h3
    simp [L] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact hbad (Or.inl h3)
    · exact hbad (Or.inr (Or.inl h3))
    · exact hbad (Or.inr (Or.inr (Or.inl h3)))
    · exact hbad (Or.inr (Or.inr (Or.inr h3)))

end OL
