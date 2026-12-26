import Mathlib

theorem partDefect1 (A B C : Finset ℕ) :
    (A ∪ B ∪ C).card + ((A ∩ B).card + (B ∩ C).card) + ((A ∩ C) \ B).card =
      A.card + B.card + C.card := by
  have h : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by ext x; simp; tauto
  have h' : (A ∩ C) ∩ (B ∩ C) = (A ∩ C) ∩ B := by ext x; simp; tauto
  have h₁ := Finset.card_union_add_card_inter A B
  have h₂ := Finset.card_union_add_card_inter (A ∪ B) C
  have h₃ := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have h₄ := Finset.card_sdiff_add_card_inter (A ∩ C) B
  rw [h] at h₂
  rw [h'] at h₃
  omega



theorem partDefect2 (n x : ℕ) (hn : 40003 ≤ n) (hx : n < 3*x) (hx' : 3*x < 2*n)
    (h : 1 < n-x) : (¬ (n-x).Prime ↔ ∃ r ∈ (n-x).primeFactors, r^2 ≤ n) := by
  constructor
  · intro hc
    exact ⟨(n-x).minFac, Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩,
      (Nat.minFac_sq_le_self (by omega) hc).trans (Nat.sub_le _ _)⟩
  · rintro ⟨r, hr, hs⟩ hp
    have hq : r = n-x := by
      rw [hp.primeFactors] at hr
      exact Finset.mem_singleton.mp hr
    have h3 : 3 ≤ r := by omega
    have hle : 3*r ≤ r^2 := by rw [pow_two]; exact Nat.mul_le_mul_right r h3
    omega



theorem Conjectures.Goldbach.FocusThreeBandDefect : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let H (n : ℕ) := Nat.sqrt n
  let l (n : ℕ) := Real.log n
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let C (n : ℕ) := (Finset.range n).filter fun x => x.Prime ∧ n < 3*x ∧ 3*x < 2*n ∧ 1 < n-x ∧ n < (n-x).minFac^5
  let hit (n i x : ℕ) := ∃ r ∈ (n-x).primeFactors, r^2 ≤ n ∧
    (if r^4 ≤ n then 0 else if r^3 ≤ n then 1 else 2 : ℕ) = i
  let B (n i : ℕ) := (C n).filter (hit n i)
  let cost (n : ℕ) := (B n 0).card + (B n 1).card + (B n 2).card
  let credit (n : ℕ) := (B n 0 ∩ B n 1).card + (B n 1 ∩ B n 2).card
  exact Ev fun n =>
    let gap := (B n 0 ∩ B n 2) \ B n 1
    let pairs := (C n).filter fun x => (n-x).Prime
    (C n).card + credit n + gap.card = cost n + pairs.card ∧
      (cost n < (C n).card + credit n → (S n).Nonempty)) := by
  classical
  refine ⟨40003, le_rfl, ?_⟩
  intro n hn _ gap pairs
  let A := (Finset.range n).filter fun x => x.Prime ∧ n < 3*x ∧ 3*x < 2*n ∧ 1 < n-x ∧ n < (n-x).minFac^5
  let hit (i x : ℕ) := ∃ r ∈ (n-x).primeFactors, r^2 ≤ n ∧
    (if r^4 ≤ n then 0 else if r^3 ≤ n then 1 else 2 : ℕ) = i
  let B (i : ℕ) := A.filter (hit i)
  have he : B 0 ∪ B 1 ∪ B 2 = A.filter (fun x => ¬ (n-x).Prime) := by
    ext x
    simp only [Finset.mem_union, B, Finset.mem_filter]
    by_cases ha : x ∈ A
    · obtain ⟨_,_,h1,h2,h3,_⟩ := Finset.mem_filter.mp ha
      have e := partDefect2 n x hn h1 h2 h3
      simp only [show x ∈ Finset.range n from (Finset.mem_filter.mp ha).1, ha, true_and, e]
      constructor
      · rintro ((⟨r,hr,h,_⟩|⟨r,hr,h,_⟩)|⟨r,hr,h,_⟩) <;> exact ⟨r,hr,h⟩
      · rintro ⟨r,hr,h⟩
        by_cases h4 : r^4 ≤ n
        · exact Or.inl (Or.inl ⟨r,hr,h,if_pos h4⟩)
        by_cases h5 : r^3 ≤ n
        · exact Or.inl (Or.inr ⟨r,hr,h,by simp [h4,h5]⟩)
        exact Or.inr ⟨r,hr,h,by simp [h4,h5]⟩
    · simp [ha]
  have hc := partDefect1 (B 0) (B 1) (B 2)
  rw [he] at hc
  have ht := Finset.card_filter_add_card_filter_not (s := A) (fun x => (n-x).Prime)
  change A.card + ((B 0 ∩ B 1).card + (B 1 ∩ B 2).card) + ((B 0 ∩ B 2) \ B 1).card =
    (B 0).card + (B 1).card + (B 2).card + (A.filter (fun x => (n-x).Prime)).card ∧ _
  constructor
  · omega
  intro hh
  change (B 0).card + (B 1).card + (B 2).card < A.card + ((B 0 ∩ B 1).card + (B 1 ∩ B 2).card) at hh
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (A.filter (fun x => (n-x).Prime)).card by omega)
  obtain ⟨ha, hq⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,hp,h1,h2,_⟩ := Finset.mem_filter.mp ha
  exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hp,hq⟩⟩

