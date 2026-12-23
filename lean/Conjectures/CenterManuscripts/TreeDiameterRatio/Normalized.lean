import Conjectures.CenterManuscripts.TreeDiameterRatio.Radius
import Conjectures.CenterManuscripts.TreeDiameterRatio.Dissymmetry
import Conjectures.CenterManuscripts.TreeDiameterRatio.Convolution

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Finset

namespace TreeRatio
noncomputable section

def mass (ρ : ℝ) (n : ℕ) : ℝ := rn n * ρ^n

theorem mass_zero (ρ : ℝ) : mass ρ 0 = 0 := by simp [mass,rn_zero]

theorem mass_sq (ρ : ℝ) (n : ℕ) : cv (mass ρ) (mass ρ) n =
    ((∑ i ∈ range (n+1), rn i * rn (n-i) : ℕ) : ℝ) * ρ^n := by
  unfold cv mass
  rw [Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_mul]
  have he := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
  have hp : ρ^i * ρ^(n-i) = ρ^n := by rw [← pow_add,he]
  rw [← hp]
  ring

theorem normalized_free (ρ : ℝ) (n : ℕ) :
    2 * total n * ρ^n = remainder (mass ρ) n + diagonal n * ρ^n := by
  have h : 2*((count n 0 : ℝ)+count n 1) +
      ((∑ i ∈ range (n+1), rn i * rn (n-i) : ℕ) : ℝ) =
      2*rn n + (diagonal n : ℝ) := by exact_mod_cast dissymmetry n
  rw [remainder,Pi.sub_apply,Pi.add_apply,mass_sq]
  unfold mass total
  linarith only [congrArg (fun x : ℝ => x * ρ^n) h]

theorem tree_rec (n : ℕ) :
    n*rn n = rn n + ∑ d ∈ range (n+1), d * rn d *
      ∑ j ∈ range (n+1), rn (n-(j+1)*d) := by
  have he := height_recurrence n n (n+1) (by omega)
  rw [small_stable (by omega)] at he
  have eq : n*rn n = rn n + (n-1)*rn n := by
    cases n with
    | zero => simp [rn_zero]
    | succ n => rw [Nat.succ_sub_one,Nat.succ_mul,add_comm]
  rw [eq,he]
  congr 1
  apply sum_congr rfl
  intro d hd
  rw [small_stable (by have := mem_range.mp hd; omega)]
  simp_rw [show ∀ j, small (n-(j+1)*d) (n+1) = rn (n-(j+1)*d) from
    fun j => small_stable (by omega)]

def cycles (k : ℕ) : ℕ := ∑ d ∈ range (k+1), ∑ j ∈ range (k+1),
  if (j+1)*d = k then d*rn d else 0

theorem cycles_extend {k n : ℕ} (h : k ≤ n) :
    cycles k = ∑ d ∈ range (n+1), ∑ j ∈ range (n+1),
      if (j+1)*d = k then d*rn d else 0 := by
  let f := fun d j : ℕ => if (j+1)*d = k then d*rn d else 0
  have sub := range_mono (Nat.succ_le_succ h)
  have hz (d j : ℕ) (h' : k < d ∨ k < j) : f d j = 0 := by
    unfold f
    split
    next he =>
      by_cases hd : d = 0
      · simp [hd]
      have h1 : d ≤ (j+1)*d := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : j+1 ≤ (j+1)*d := Nat.le_mul_of_pos_right _ (by omega)
      omega
    next => rfl
  trans ∑ d ∈ range (k+1), ∑ j ∈ range (n+1), f d j
  · apply sum_congr rfl
    intro d _
    apply sum_subset sub
    intro j _ hj
    exact hz d j (Or.inr (by rw [mem_range] at hj; omega))
  · apply sum_subset sub
    intro d _ hd
    exact sum_eq_zero fun j _ => hz d j (Or.inl (by rw [mem_range] at hd; omega))

theorem cycles_rec (n : ℕ) :
    n*rn n = rn n + ∑ k ∈ range (n+1), cycles k * rn (n-k) := by
  rw [tree_rec]
  congr 1
  have hx : (∑ k ∈ range (n+1), cycles k * rn (n-k)) =
      ∑ k ∈ range (n+1), ∑ d ∈ range (n+1), ∑ j ∈ range (n+1),
        (if (j+1)*d = k then d*rn d else 0) * rn (n-k) := by
    refine sum_congr rfl fun k hk => ?_
    rw [cycles_extend (Nat.le_of_lt_succ (mem_range.mp hk))]
    simp only [sum_mul]
  rw [hx,sum_comm (s := range (n+1)) (t := range (n+1))]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_range]
  split
  · rfl
  next h =>
    have h0 : n-(j+1)*d = 0 := by omega
    rw [h0,rn_zero,mul_zero]

def extra (k : ℕ) : ℕ := ∑ d ∈ range (k+1), ∑ j ∈ range k,
  if (j+2)*d = k then d*rn d else 0

theorem cycle_parts (k : ℕ) : cycles k = k*rn k + extra k := by
  unfold cycles extra
  simp_rw [show ∀ d, (∑ j ∈ range (k+1), if (j+1)*d = k then d*rn d else 0) =
    (∑ j ∈ range k, if (j+2)*d = k then d*rn d else 0) + (if d=k then d*rn d else 0) from
      fun d => by rw [sum_range_succ']; simp]
  rw [sum_add_distrib,sum_ite_eq_of_mem' _ _ _ (mem_range.mpr (Nat.lt_succ_self k)),add_comm]

def bonus (ρ : ℝ) (k : ℕ) : ℝ := (extra k : ℝ)*ρ^k

theorem bonus_zero (ρ : ℝ) : bonus ρ 0 = 0 := by simp [bonus,extra]

theorem euler (ρ : ℝ) :
    derivSeq (mass ρ) = cv (derivSeq (mass ρ)) (mass ρ) + cv (unitSeq + bonus ρ) (mass ρ) := by
  rw [cv_add,cv_unit]
  funext n
  simp only [Pi.add_apply,cv]
  rw [add_left_comm,← add_assoc]
  have h : ((n:ℝ)*rn n)*ρ^n = (rn n : ℝ)*ρ^n +
      ∑ i ∈ range (n+1), (cycles i : ℝ)*rn (n-i)*ρ^n := by
    rw [← sum_mul,← add_mul]
    congr 1
    exact_mod_cast cycles_rec n
  change (n:ℝ)*((rn n:ℝ)*ρ^n) = _
  rw [← mul_assoc,h]
  unfold derivSeq mass bonus
  simp only [add_assoc,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hp : ρ^i * ρ^(n-i) = ρ^n := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [cycle_parts,Nat.cast_add,Nat.cast_mul,← hp]
  ring

theorem derivative_remainder (ρ : ℝ) :
    derivSeq (remainder (mass ρ)) = cv (unitSeq+bonus ρ) (mass ρ) +
      cv (unitSeq+bonus ρ) (mass ρ) := by
  funext n
  have hd := congrFun (euler ρ) n
  have hs := congrFun (cv_deriv (mass ρ) (mass ρ)) n
  simp only [remainder,derivSeq,Pi.add_apply,Pi.sub_apply] at hd hs ⊢
  linarith

end
end TreeRatio
