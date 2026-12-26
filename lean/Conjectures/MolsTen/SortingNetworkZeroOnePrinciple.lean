import Mathlib

theorem Conjectures.MolsTen.SortingNetworkZeroOnePrinciple : ∀ (n : ℕ) (net : List (Fin n × Fin n)) (x : Fin n → ℝ), (∀ y : Fin n → ℝ, (∀ i, y i = 0 ∨ y i = 1) → ∀ i j, i ≤ j → List.foldl (fun v c => Function.update (Function.update v c.1 (min (v c.1) (v c.2))) c.2 (max (v c.1) (v c.2))) y net i ≤ List.foldl (fun v c => Function.update (Function.update v c.1 (min (v c.1) (v c.2))) c.2 (max (v c.1) (v c.2))) y net j) → ∀ i j, i ≤ j → List.foldl (fun v c => Function.update (Function.update v c.1 (min (v c.1) (v c.2))) c.2 (max (v c.1) (v c.2))) x net i ≤ List.foldl (fun v c => Function.update (Function.update v c.1 (min (v c.1) (v c.2))) c.2 (max (v c.1) (v c.2))) x net j := by
  intro n net x hbin i j hij
  set step : (Fin n → ℝ) → Fin n × Fin n → Fin n → ℝ :=
    fun v c => Function.update (Function.update v c.1 (min (v c.1) (v c.2)))
      c.2 (max (v c.1) (v c.2)) with hstep
  have hthresh_step : ∀ (v : Fin n → ℝ) (c : Fin n × Fin n) (t : ℝ),
      (fun i => if t < step v c i then (1 : ℝ) else 0)
        = step (fun i => if t < v i then (1 : ℝ) else 0) c := by
    intro v c t
    funext i
    by_cases hi2 : i = c.2
    · subst hi2
      simp only [hstep, Function.update_self, lt_max_iff]
      by_cases h1 : t < v c.1 <;> by_cases h2 : t < v c.2 <;>
        simp [h1, h2]
    · by_cases hi1 : i = c.1
      · subst hi1
        simp only [hstep, Function.update_of_ne hi2, Function.update_self, lt_min_iff]
        by_cases h1 : t < v c.1 <;> by_cases h2 : t < v c.2 <;>
          simp [h1, h2]
      · simp only [hstep, Function.update_of_ne hi2, Function.update_of_ne hi1]
  have hthresh : ∀ (net : List (Fin n × Fin n)) (v : Fin n → ℝ) (t : ℝ),
      (fun i => if t < List.foldl step v net i then (1 : ℝ) else 0)
        = List.foldl step (fun i => if t < v i then (1 : ℝ) else 0) net := by
    intro net
    induction net with
    | nil => intro v t; rfl
    | cons c net ih =>
      intro v t
      calc (fun i => if t < List.foldl step v (c :: net) i then (1 : ℝ) else 0)
          = (fun i => if t < List.foldl step (step v c) net i then (1 : ℝ) else 0) := rfl
        _ = List.foldl step (fun i => if t < step v c i then (1 : ℝ) else 0) net :=
            ih (step v c) t
        _ = List.foldl step (step (fun i => if t < v i then (1 : ℝ) else 0) c) net := by
            rw [hthresh_step v c t]
        _ = List.foldl step (fun i => if t < v i then (1 : ℝ) else 0) (c :: net) := rfl
  by_contra hcon
  push_neg at hcon
  set out := List.foldl step x net with hout
  have hsorted := hbin (fun i => if out j < x i then (1 : ℝ) else 0)
    (fun i => if h : out j < x i then Or.inr (by rw [if_pos h]) else Or.inl (by rw [if_neg h])) i j hij
  have hcomm := hthresh net x (out j)
  have hi1 : List.foldl step (fun i => if out j < x i then (1 : ℝ) else 0) net i = 1 := by
    rw [← hcomm]
    show (if out j < List.foldl step x net i then (1 : ℝ) else 0) = 1
    rw [← hout]
    simp [hcon]
  have hj0 : List.foldl step (fun i => if out j < x i then (1 : ℝ) else 0) net j = 0 := by
    rw [← hcomm]
    show (if out j < List.foldl step x net j then (1 : ℝ) else 0) = 0
    rw [← hout]
    simp
  rw [hi1, hj0] at hsorted
  norm_num at hsorted
