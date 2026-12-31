import Conjectures.TriangleLogSaving.Db10.Defs

open Finset
namespace PathB

def gain (i : ℕ → ℕ) (e : ℕ) : ℝ := if i e = 0 then 1 else 0

def incidence (i a b : ℕ → ℕ) (e : ℕ) (z : ℕ × ℕ) : ℝ :=
  (if (i e, a e) = z then 1 else 0) - (if (i e + 1, b e) = z then 1 else 0)

theorem gain_eq (E : Finset ℕ) (i : ℕ → ℕ) :
    (∑ e ∈ E, gain i e) = score E i := by
  simp [score, gain]

theorem start_eq (E : Finset ℕ) (i : ℕ → ℕ) (w : ℕ → ℝ) :
    (∑ e ∈ E, w e * gain i e) = ∑ e ∈ E.filter (fun e => i e = 0), w e := by
  simp [gain, sum_filter]

theorem delta_eq (E : Finset ℕ) (i a b : ℕ → ℕ) (j v : ℕ) :
    (∑ e ∈ E, incidence i a b e (j,v)) = diff E i a b j v := by
  simp [incidence, diff, sum_sub_distrib]

theorem flow_eq (E : Finset ℕ) (i a b : ℕ → ℕ) (w : ℕ → ℝ) (j v : ℕ) :
    (∑ e ∈ E, w e * incidence i a b e (j,v)) =
    (∑ e ∈ E.filter (fun e => i e = j ∧ a e = v), w e) -
    (∑ e ∈ E.filter (fun e => i e+1 = j ∧ b e = v), w e) := by
  simp [incidence, mul_sub, sum_sub_distrib, sum_filter]

private theorem one_sum (J : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    (∑ z ∈ J, if p = z then (1:ℝ) else 0) ≤ 1 := by
  simp only [sum_ite_eq]
  split <;> norm_num

theorem price (E : Finset ℕ) (J : Finset (ℕ × ℕ)) (i a b : ℕ → ℕ) (w : ℕ → ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w e) :
    (∑ e ∈ E, w e * (∑ z ∈ J, (incidence i a b e z)^2)) ≤ 2 * ∑ e ∈ E, w e := by
  rw [mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (hw e he)
  have hh := add_le_add (one_sum J (i e, a e)) (one_sum J (i e+1, b e))
  rw [← sum_add_distrib, one_add_one_eq_two] at hh
  refine le_trans (sum_le_sum fun z _ => ?_) hh
  unfold incidence
  split_ifs <;> norm_num

theorem loss_diff (s : ℕ) (S E V : Finset ℕ) (i a b : ℕ → ℕ) (w : ℕ → ℝ) :
    loss s S V i a b ≤
     (∑ j ∈ Ico 1 s, ∑ v ∈ V,
        |(∑ e ∈ E.filter (fun e => i e = j ∧ a e = v), w e) -
         (∑ e ∈ E.filter (fun e => i e+1 = j ∧ b e = v), w e)|) +
     ∑ z ∈ Ico 1 s ×ˢ V, |(∑ e ∈ S, incidence i a b e z) -
        ∑ e ∈ E, w e * incidence i a b e z| := by
  rw [loss, sum_product, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [delta_eq, flow_eq, add_comm]
  exact le_trans (by rw [sub_add_cancel]) (abs_add_le _ _)

end PathB
