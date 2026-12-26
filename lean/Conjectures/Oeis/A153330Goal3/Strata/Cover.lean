import Conjectures.Oeis.A153330Goal3.Strata.Block
import Conjectures.Oeis.A153330Goal3.Strata.Coeff

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Drift
open Finset
variable {k x a d p n K : ℕ} {b : ℕ → ℕ → ℕ}

theorem density_max (p : ℕ) (g : ℕ → ℕ) : density p g ≤ 31/10 := by
  unfold density
  have hu : ∑ r ∈ residues, avg p (g r) r ≤ 729 := by
    apply le_trans _ sum_width
    apply sum_le_sum
    intro r _
    apply sum_le_sum
    intro j _
    exact mul_le_of_le_one_right (δ_nonneg ..) (P_le ..)
  apply (mul_le_mul_of_nonneg_left hu (by have := sigma_pos; positivity : 0 ≤ σ/(3*81))).trans
  norm_num [σ]

def stub : ℚ := 31/10*size 6+31*22

theorem block_stub (h : Above x k) (hd : Distinct x k) (hd' : d ≤ size 6) (a : ℕ) :
    block x k a d ≤ stub := by
  have ht : block x k a d ≤ block x k a (size 6) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      rw [inside_iff] at hi ⊢
      omega
    · intro i _ _; apply mass_ge
  apply ht.trans
  apply (block_bound h hd (by decide : 1 ≤ 6) a).trans
  have he := mul_le_mul_of_nonneg_left (density_max 6 (startsAt a)) (Nat.cast_nonneg (size 6) (α := ℚ))
  unfold stub
  push_cast
  linarith

def fringe (p : ℕ) := ((p:ℚ)+25)*22/size p

theorem fringe_ge (p : ℕ) : 0 ≤ fringe p := by unfold fringe; positivity

noncomputable def tariff (b : ℕ → ℕ → ℕ) (p : ℕ) := density p (b p) + fringe p

theorem tariff_ge (b : ℕ → ℕ → ℕ) (p : ℕ) : 0 ≤ tariff b p :=
  by exact add_nonneg (density_ge ..) (fringe_ge ..)

def Prices (x k a : ℕ) (b : ℕ → ℕ → ℕ) := ∀ p, 6 ≤ p →
  ∀ d < size p, block x k (a+d) (size p) ≤ (size p:ℚ)*tariff b p

theorem pick_prices (h : Above x k) (hd : Distinct x k) (a : ℕ) :
    ∃ b, (∀ p, Starts (b p)) ∧ Prices x k a b := by
  have he (p : ℕ) := exists_max_image (range (size p))
    (fun d => block x k (a+d) (size p)) (nonempty_range_iff.mpr (size_pos _).ne')
  choose m hm using he
  refine ⟨fun p => startsAt (a+m p), fun p => startsAt_ok _, ?_⟩
  intro p hp d hdp
  apply ((hm p).2 d (mem_range.mpr hdp)).trans
  apply (block_bound h hd (by omega : 1 ≤ p) (a+m p)).trans
  rw [tariff,fringe,mul_add,mul_div_cancel₀ _ (by exact_mod_cast (size_pos p).ne' : (size p:ℚ)≠0)]

noncomputable def item (b : ℕ → ℕ → ℕ) (t p : ℕ) : ℚ :=
  if 6 ≤ p then (size p:ℚ) * gate p t * tariff b p else 0

theorem item_ge (b : ℕ → ℕ → ℕ) (t p : ℕ) : 0 ≤ item b t p := by
  unfold item
  split
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (gate_ge ..)) (tariff_ge ..)
  · exact le_rfl

theorem cover_mod (h : Above x k) (hd : Distinct x k) (hb : Prices x k a b)
    (t : ℕ) (hK : 6 ≤ K) :
    block x k a (t % size K) ≤ stub + ∑ p ∈ range K, item b t p := by
  induction K, hK using Nat.le_induction with
  | base =>
    exact (block_stub h hd (Nat.mod_lt t (size_pos _)).le a).trans
      (le_add_of_nonneg_right (sum_nonneg (fun _ _ => item_ge ..)))
  | succ K hK ih =>
    rw [size_step,Nat.mod_mul,sum_range_succ,← add_assoc]
    rcases Nat.mod_two_eq_zero_or_one (t/size K) with he|he
    · rw [he,mul_zero,add_zero]
      exact ih.trans (le_add_of_nonneg_right (item_ge ..))
    · rw [he,mul_one,block_add]
      apply add_le_add ih
      rw [item,ite_eq_left hK,gate,ite_eq_left he,mul_one]
      exact hb K hK _ (Nat.mod_lt t (size_pos _))

theorem cover (h : Above x k) (hd : Distinct x k) (hb : Prices x k a b)
    (ht : d < n) :
    block x k a d ≤ stub + ∑ p ∈ range (n+6), item b d p := by
  have hN : n ≤ size (n+6) :=
    (show n ≤ 10+(n+6) by omega).trans ((Nat.lt_two_pow_self (n := 10+(n+6))).le.trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 81)))
  have he := cover_mod h hd hb d (by omega : 6 ≤ n+6)
  rwa [Nat.mod_eq_of_lt (ht.trans_le hN)] at he

end Strata.Drift

namespace Strata.Drift
open Finset

variable {k x a n p K : ℕ} {b : ℕ → ℕ → ℕ}

def fixedCost (p : ℕ) := 44*((p:ℚ)+26)/size p

def loss (p : ℕ) := if 6 ≤ p then fringe p else 0

theorem fixed_ge (p : ℕ) : 0 ≤ fixedCost p := by unfold fixedCost; positivity

theorem fixed_step (hp : 6 ≤ p) : fixedCost (p+1)+loss p = fixedCost p := by
  rw [fixedCost,fixedCost,loss,ite_eq_left hp,fringe,size_step]
  have := size_pos p
  push_cast
  field_simp
  ring

theorem sum_loss (hK : 6 ≤ K) : ∑ p ∈ range K, loss p ≤ fixedCost 6 := by
  have ht : fixedCost K + ∑ p ∈ range K, loss p = fixedCost 6 := by
    induction K, hK using Nat.le_induction with
    | base =>
      rw [sum_eq_zero,add_zero]
      intro p hp
      rw [loss,ite_eq_right (not_le.mpr (mem_range.mp hp))]
    | succ K hK ih =>
      rw [sum_range_succ,add_comm (∑ p ∈ range K, loss p),← add_assoc,fixed_step hK,ih]
  exact (le_add_of_nonneg_left (fixed_ge _)).trans ht.le

theorem fee_one (b : ℕ → ℕ → ℕ) (n p : ℕ) :
    ∑ t ∈ range n, item b t p * diff t ≤ α p*density p (b p) + loss p := by
  by_cases hp : 6 ≤ p
  · have he : ∑ t ∈ range n, item b t p * diff t =
        (∑ t ∈ range n, (size p:ℚ)*gate p t*diff t) * tariff b p := by
      rw [sum_mul]
      apply sum_congr rfl
      intro t _
      rw [item,ite_eq_left hp]
      ring
    rw [he]
    apply (mul_le_mul_of_nonneg_right (gate_cost hp n) (tariff_ge ..)).trans
    rw [loss,ite_eq_left hp,tariff,mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (fringe_ge _) (alpha_le _))
  · simp only [loss,item,ite_eq_right hp,zero_mul,sum_const_zero,add_zero]
    exact mul_nonneg (alpha_ge _) (density_ge ..)

theorem fees (ap : AP) (hb : ∀ p, Starts (b p)) (hK : 6 ≤ K) (n : ℕ) :
    ∑ t ∈ range n, (∑ p ∈ range K, item b t p) * diff t ≤ 18/100 + fixedCost 6 := by
  simp only [sum_mul]
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun p _ => fee_one b n p))
  rw [sum_add_distrib]
  exact add_le_add (density_bound ap b hb K) (sum_loss hK)

theorem prefix_value : stub * (1/(M:ℚ)) + (18/100 + fixedCost 6) ≤ 361/2000 := by
  decide +kernel

theorem abel (ap : AP) (h : Above x k) (hd : Distinct x k) (a n : ℕ) :
    ∑ t ∈ range n, block x k a t * diff t ≤ 361/2000 := by
  obtain ⟨b,hb,hp⟩ := pick_prices h hd a
  have ht := sum_le_sum (s := range n)
    (fun t hi => mul_le_mul_of_nonneg_right (cover h hd hp (mem_range.mp hi)) (diff_ge t))
  apply ht.trans
  simp only [add_mul,sum_add_distrib]
  rw [← mul_sum]
  apply le_trans _ prefix_value
  exact add_le_add (mul_le_mul_of_nonneg_left (diff_sum n) (by unfold stub; positivity))
    (fees ap hb (by omega) n)

end Strata.Drift

namespace Strata.Drift
open Finset

variable {x k n y u : ℕ} {xs : List ℕ}

theorem reciprocal (hx : M < x) (n : ℕ) :
    1/(x:ℚ) ≤ inverse n +
      ∑ t ∈ range n, (if x ∈ Ico (M+1) (M+1+t) then (1:ℚ) else 0) * diff t := by
  have hm := M_pos
  induction n with
  | zero =>
    rw [sum_range_zero,add_zero,inverse,Nat.cast_zero,add_zero]
    exact one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast hx.le)
  | succ n ih =>
    rw [sum_range_succ]
    split
    · rw [one_mul,diff]
      linarith
    next h =>
      rw [mem_Ico] at h
      have hn : M+(n+1) ≤ x := by omega
      apply le_trans _ (le_add_of_nonneg_right
        (add_nonneg (sum_nonneg (fun t _ => mul_nonneg (by split <;> norm_num) (diff_ge t)))
          (by rw [zero_mul])))
      rw [inverse]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)

theorem finite_upper (ap : AP) (h : Above x k) (hd : Distinct x k) (n : ℕ) :
    oddRecipPrefix x k ≤ (∑ i ∈ range k, mass x k i) * inverse n + 361/2000 := by
  have hh (i : ℕ) (hi : i ∈ range k) :
      mass x k i / shortcutOrbit x i ≤ mass x k i * inverse n +
      ∑ t ∈ range n, (if shortcutOrbit x i ∈ Ico (M+1) (M+1+t) then mass x k i else 0) * diff t := by
    have hh := mul_le_mul_of_nonneg_left (reciprocal (h i (mem_range.mp hi)).1 n) (mass_ge x k i)
    rw [← mul_div_assoc,mul_one,mul_add,mul_sum] at hh
    apply hh.trans
    apply add_le_add le_rfl
    apply sum_le_sum
    intro t _
    split <;> simp
  have ht := sum_le_sum hh
  rw [score_sum h,sum_add_distrib, ← sum_mul,sum_comm (t := range n)] at ht
  simp only [← sum_mul,← block_eq] at ht
  have he := ht.trans (add_le_add le_rfl (abel ap h hd (M+1) n))
  linarith only [he,score_nonpos x k]

theorem upper (ap : AP) (h : Above x k) (hd : Distinct x k) :
    oddRecipPrefix x k ≤ 361/2000 := by
  by_contra! hu
  let z := oddRecipPrefix x k - 361/2000
  let b := ∑ i ∈ range k, mass x k i
  have hz : 0 < z := sub_pos.mpr hu
  obtain ⟨n,hn⟩ := exists_nat_gt (b/z)
  have hm : (0:ℚ) < M := by exact_mod_cast M_pos
  have hl : b/z < (M:ℚ)+n := hn.trans (lt_add_of_pos_left _ hm)
  rw [div_lt_iff₀ hz] at hl
  have ht : b*inverse n < z := by
    rw [inverse,← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),mul_comm z]
    exact hl
  have he : oddRecipPrefix x k ≤ b*inverse n + 361/2000 := finite_upper ap h hd n
  unfold z at ht
  linarith

theorem high_prefix (ap : AP) (seg : Segment x y xs k u)
    (hd : xs.Nodup) (hh : ∀ j ∈ xs, M < j ∧ j % 3 ≠ 0) :
    oddRecipPrefix x k ≤ 361/2000 :=
  upper ap (fun _ hi => hh _ (segment_orbit_mem seg hi))
    (fun _ hi _ hj he => segment_orbit_inj seg hd (mem_range.mp hi) (mem_range.mp hj) he)

end Strata.Drift

end A153330Goal3Proof
