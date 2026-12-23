import Mathlib

theorem Conjectures.InfoInequalities.IngletonViolation : (by
  classical
  exact
    let H : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Finset (Fin n) → ℝ :=
      fun n k p S => ∑ x : Fin n → Fin k,
        -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y))
    let Dist : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Prop :=
      fun n k p => (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
    let I : (k : ℕ) → ((Fin 4 → Fin k) → ℝ) → Finset (Fin 4) → Finset (Fin 4) → Finset (Fin 4) → ℝ :=
      fun k p X Y Z => H 4 k p (X ∪ Z) + H 4 k p (Y ∪ Z) - H 4 k p (X ∪ Y ∪ Z) - H 4 k p Z
    let V : (k : ℕ) → ((Fin 4 → Fin k) → ℝ) → ℝ :=
      fun k p => I k p {0} {1} ∅ - I k p {0} {1} {2} - I k p {0} {1} {3} - I k p {2} {3} ∅
    ∃ (k : ℕ) (p : (Fin 4 → Fin k) → ℝ), Dist 4 k p ∧ 0 < V k p) := by

  classical
  dsimp only
  let a : Fin 4 → Fin 2 := ![0,0,0,0]
  let b : Fin 4 → Fin 2 := ![0,1,0,1]
  let c : Fin 4 → Fin 2 := ![0,1,1,0]
  let d : Fin 4 → Fin 2 := ![1,1,1,1]
  let supp : Finset (Fin 4 → Fin 2) := {a,b,c,d}
  let p : (Fin 4 → Fin 2) → ℝ := fun x => if x ∈ supp then 1/4 else 0
  let count (S : Finset (Fin 4)) (x : Fin 4 → Fin 2) : ℕ :=
    (supp.filter (fun y => ∀ i ∈ S, y i = x i)).card
  let entropy (S : Finset (Fin 4)) : ℝ := ∑ x : Fin 4 → Fin 2,
    -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin 4 → Fin 2 => ∀ i ∈ S, y i = x i), p y))
  have hcard : supp.card = 4 := by decide +kernel
  have ha : a ∉ ({b,c,d} : Finset (Fin 4 → Fin 2)) := by decide +kernel
  have hb : b ∉ ({c,d} : Finset (Fin 4 → Fin 2)) := by decide +kernel
  have hc : c ∉ ({d} : Finset (Fin 4 → Fin 2)) := by decide +kernel
  have marg (S : Finset (Fin 4)) (x : Fin 4 → Fin 2) :
      (∑ y ∈ Finset.univ.filter (fun y : Fin 4 → Fin 2 => ∀ i ∈ S, y i = x i), p y) =
      (count S x : ℝ)/4 := by
    calc
      _ = ∑ y ∈ supp.filter (fun y : Fin 4 → Fin 2 => ∀ i ∈ S, y i = x i), p y := by
        symm
        apply Finset.sum_subset
        · intro y hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
        · intro y hy hn
          have hns : y ∉ supp := fun h => hn (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hy).2⟩)
          simp [p,hns]
      _ = ∑ y ∈ supp.filter (fun y : Fin 4 → Fin 2 => ∀ i ∈ S, y i = x i), (1/4:ℝ) := by
        apply Finset.sum_congr rfl
        intro y hy
        simp [p,(Finset.mem_filter.mp hy).1]
      _ = _ := by simp [count, div_eq_mul_inv]
  have hs (S : Finset (Fin 4)) :
      entropy S = -(1/4 * Real.log (count S a / 4 : ℝ)) +
        -(1/4 * Real.log (count S b / 4 : ℝ)) +
        -(1/4 * Real.log (count S c / 4 : ℝ)) +
        -(1/4 * Real.log (count S d / 4 : ℝ)) := by
    calc
      _ = ∑ x ∈ supp, -(p x * Real.log (∑ y ∈ Finset.univ.filter
          (fun y : Fin 4 → Fin 2 => ∀ i ∈ S, y i = x i), p y)) := by
        unfold entropy
        symm
        apply Finset.sum_subset (Finset.subset_univ supp)
        intro y hy hn
        simp [p,hn]
      _ = ∑ x ∈ supp, -(1/4 * Real.log (count S x / 4 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [marg]
        simp [p,hx]
      _ = _ := by
        simp only [supp, Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc, Finset.sum_singleton]
        ring
  refine ⟨2, p, ⟨?_, ?_⟩, ?_⟩
  · intro x
    unfold p
    split <;> norm_num
  · calc
      _ = ∑ x ∈ supp, p x := by
        symm
        apply Finset.sum_subset (Finset.subset_univ supp)
        intro x hx hn
        simp [p,hn]
      _ = ∑ x ∈ supp, (1/4:ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [p,hx]
      _ = 1 := by simp [hcard]
  · change entropy ({0} ∪ ∅) + entropy ({1} ∪ ∅) - entropy ({0} ∪ {1} ∪ ∅) - entropy ∅ -
      (entropy ({0} ∪ {2}) + entropy ({1} ∪ {2}) - entropy ({0} ∪ {1} ∪ {2}) - entropy {2}) -
      (entropy ({0} ∪ {3}) + entropy ({1} ∪ {3}) - entropy ({0} ∪ {1} ∪ {3}) - entropy {3}) -
      (entropy ({2} ∪ ∅) + entropy ({3} ∪ ∅) - entropy ({2} ∪ {3} ∪ ∅) - entropy ∅) > 0
    simp only [Finset.union_empty]
    have he0 : entropy (∅) = -(1/4 * Real.log (4 / 4 : ℝ)) + -(1/4 * Real.log (4 / 4 : ℝ)) + -(1/4 * Real.log (4 / 4 : ℝ)) + -(1/4 * Real.log (4 / 4 : ℝ)) := by
      rw [hs]
      have ha : count (∅) a = 4 := by decide +kernel
      have hb : count (∅) b = 4 := by decide +kernel
      have hc : count (∅) c = 4 := by decide +kernel
      have hd : count (∅) d = 4 := by decide +kernel
      rw [ha, hb, hc, hd]
      norm_num
    have he1 : entropy ({0}) = -(1/4 * Real.log (3 / 4 : ℝ)) + -(1/4 * Real.log (3 / 4 : ℝ)) + -(1/4 * Real.log (3 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) := by
      rw [hs]
      have ha : count ({0}) a = 3 := by decide +kernel
      have hb : count ({0}) b = 3 := by decide +kernel
      have hc : count ({0}) c = 3 := by decide +kernel
      have hd : count ({0}) d = 1 := by decide +kernel
      rw [ha, hb, hc, hd]
      norm_num
    have he2 : entropy ({1}) = -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (3 / 4 : ℝ)) + -(1/4 * Real.log (3 / 4 : ℝ)) + -(1/4 * Real.log (3 / 4 : ℝ)) := by
      rw [hs]
      have ha : count ({1}) a = 1 := by decide +kernel
      have hb : count ({1}) b = 3 := by decide +kernel
      have hc : count ({1}) c = 3 := by decide +kernel
      have hd : count ({1}) d = 3 := by decide +kernel
      rw [ha, hb, hc, hd]
      norm_num
    have he3 : entropy ({0} ∪ {1}) = -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (2 / 4 : ℝ)) + -(1/4 * Real.log (2 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) := by
      rw [hs]
      have ha : count ({0} ∪ {1}) a = 1 := by decide +kernel
      have hb : count ({0} ∪ {1}) b = 2 := by decide +kernel
      have hc : count ({0} ∪ {1}) c = 2 := by decide +kernel
      have hd : count ({0} ∪ {1}) d = 1 := by decide +kernel
      rw [ha, hb, hc, hd]
      norm_num
    have he4 : entropy ({0} ∪ {2}) = -(1/4 * Real.log (2 / 4 : ℝ)) + -(1/4 * Real.log (2 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) := by
      rw [hs]
      have ha : count ({0} ∪ {2}) a = 2 := by decide +kernel
      have hb : count ({0} ∪ {2}) b = 2 := by decide +kernel
      have hc : count ({0} ∪ {2}) c = 1 := by decide +kernel
      have hd : count ({0} ∪ {2}) d = 1 := by decide +kernel
      rw [ha, hb, hc, hd]
      norm_num
    have he5 : entropy ({1} ∪ {2}) = -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (2 / 4 : ℝ)) + -(1/4 * Real.log (2 / 4 : ℝ)) := by
      rw [hs]
      have ha : count ({1} ∪ {2}) a = 1 := by decide +kernel
      have hb : count ({1} ∪ {2}) b = 1 := by decide +kernel
      have hc : count ({1} ∪ {2}) c = 2 := by decide +kernel
      have hd : count ({1} ∪ {2}) d = 2 := by decide +kernel
      rw [ha, hb, hc, hd]
      norm_num
    have he6 : entropy ({0} ∪ {1} ∪ {2}) = -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) := by
      rw [hs]
      have ha : count ({0} ∪ {1} ∪ {2}) a = 1 := by decide +kernel
      have hb : count ({0} ∪ {1} ∪ {2}) b = 1 := by decide +kernel
      have hc : count ({0} ∪ {1} ∪ {2}) c = 1 := by decide +kernel
      have hd : count ({0} ∪ {1} ∪ {2}) d = 1 := by decide +kernel
      rw [ha, hb, hc, hd]
      norm_num
    have he7 : entropy ({2}) = -(1/4 * Real.log (2 / 4 : ℝ)) + -(1/4 * Real.log (2 / 4 : ℝ)) + -(1/4 * Real.log (2 / 4 : ℝ)) + -(1/4 * Real.log (2 / 4 : ℝ)) := by
      rw [hs]
      have ha : count ({2}) a = 2 := by decide +kernel
      have hb : count ({2}) b = 2 := by decide +kernel
      have hc : count ({2}) c = 2 := by decide +kernel
      have hd : count ({2}) d = 2 := by decide +kernel
      rw [ha, hb, hc, hd]
      norm_num
    have he8 : entropy ({0} ∪ {3}) = -(1/4 * Real.log (2 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (2 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) := by
      rw [hs]
      have ha : count ({0} ∪ {3}) a = 2 := by decide +kernel
      have hb : count ({0} ∪ {3}) b = 1 := by decide +kernel
      have hc : count ({0} ∪ {3}) c = 2 := by decide +kernel
      have hd : count ({0} ∪ {3}) d = 1 := by decide +kernel
      rw [ha, hb, hc, hd]
      norm_num
    have he9 : entropy ({1} ∪ {3}) = -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (2 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (2 / 4 : ℝ)) := by
      rw [hs]
      have ha : count ({1} ∪ {3}) a = 1 := by decide +kernel
      have hb : count ({1} ∪ {3}) b = 2 := by decide +kernel
      have hc : count ({1} ∪ {3}) c = 1 := by decide +kernel
      have hd : count ({1} ∪ {3}) d = 2 := by decide +kernel
      rw [ha, hb, hc, hd]
      norm_num
    have he10 : entropy ({0} ∪ {1} ∪ {3}) = -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) := by
      rw [hs]
      have ha : count ({0} ∪ {1} ∪ {3}) a = 1 := by decide +kernel
      have hb : count ({0} ∪ {1} ∪ {3}) b = 1 := by decide +kernel
      have hc : count ({0} ∪ {1} ∪ {3}) c = 1 := by decide +kernel
      have hd : count ({0} ∪ {1} ∪ {3}) d = 1 := by decide +kernel
      rw [ha, hb, hc, hd]
      norm_num
    have he11 : entropy ({3}) = -(1/4 * Real.log (2 / 4 : ℝ)) + -(1/4 * Real.log (2 / 4 : ℝ)) + -(1/4 * Real.log (2 / 4 : ℝ)) + -(1/4 * Real.log (2 / 4 : ℝ)) := by
      rw [hs]
      have ha : count ({3}) a = 2 := by decide +kernel
      have hb : count ({3}) b = 2 := by decide +kernel
      have hc : count ({3}) c = 2 := by decide +kernel
      have hd : count ({3}) d = 2 := by decide +kernel
      rw [ha, hb, hc, hd]
      norm_num
    have he12 : entropy ({2} ∪ {3}) = -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) + -(1/4 * Real.log (1 / 4 : ℝ)) := by
      rw [hs]
      have ha : count ({2} ∪ {3}) a = 1 := by decide +kernel
      have hb : count ({2} ∪ {3}) b = 1 := by decide +kernel
      have hc : count ({2} ∪ {3}) c = 1 := by decide +kernel
      have hd : count ({2} ∪ {3}) d = 1 := by decide +kernel
      rw [ha, hb, hc, hd]
      norm_num
    rw [he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12]

    have logq1 : Real.log (1/4:ℝ) = -(2 * Real.log 2) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    have logq2 : Real.log (2/4:ℝ) = -Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      ring
    have logq3 : Real.log (3/4:ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    have logq4 : Real.log (4/4:ℝ) = 0 := by norm_num
    rw [logq1, logq2, logq3, logq4]
    have hlog : Real.log (3^3:ℝ) < Real.log (2^5:ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num at hlog
    linarith only [hlog]

