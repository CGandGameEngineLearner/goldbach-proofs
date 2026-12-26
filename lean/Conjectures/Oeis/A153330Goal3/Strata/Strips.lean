import Conjectures.Oeis.A153330Goal3.Strata.Weighted
import Conjectures.Oeis.A153330Goal3.Strata.Cost

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Drift
open Strata.Packed Strata.Grid Strata.Term Finset
variable {i j r : ℕ}

def residues := (range 128).filter (fun r => r < 81 ∧ r % 3 ≠ 0)
def strips := range 2048

theorem mem_r : r ∈ residues ↔ UnitR r := by
  simp only [residues,mem_filter,mem_range,UnitR]
  omega

theorem strip_bound (hj : j ∈ strips) : j+1 < N := by
  have : j < 2048 := mem_range.mp hj
  change j+1 < 8000
  omega

def roof (r : ℕ) := 3*(C r+1)/2
def layer (r i : ℕ) := min (roof r) (G i)
def δ (r j : ℕ) : ℚ := (width r j:ℚ)/(200*H)

theorem layer_scale (r i : ℕ) :
    layer r i = (min (3*H*(cents r + 100)) (200*level i):ℕ) / (200*(H:ℚ)) := by
  unfold layer roof C G
  push_cast
  rw [show H = 320 from rfl]
  push_cast
  rw [← min_div_div_right (by norm_num : (0:ℚ) ≤ 200*320)]
  congr 1 <;> ring

theorem width_eq (r j : ℕ) (hj : j ∈ strips) :
    δ r j = layer r (j+1) - layer r j := by
  have hh := level_mono (Nat.le_succ j) (strip_bound hj)
  rw [layer_scale,layer_scale,← sub_div,δ,width,Nat.cast_sub]
  exact min_le_min_left _ (Nat.mul_le_mul_left _ hh)

theorem δ_nonneg (r j : ℕ) : 0 ≤ δ r j := by unfold δ; positivity

theorem layer_top (hr : UnitR r) : layer r 2048 = roof r := by
  have hu := (weight_bounds hr).2
  rw [layer,min_eq_left]
  norm_num [roof,G,level,H]
  linarith

theorem layer_base (hr : UnitR r) : layer r 0 = 2 := by
  have hl := (weight_bounds hr).1
  rw [layer,grid_start,min_eq_right]
  unfold roof
  linarith

theorem strips_sum (hr : UnitR r) : ∑ j ∈ strips, δ r j = roof r-2 := by
  calc
    _ = ∑ j ∈ range 2048, (layer r (j+1) - layer r j) :=
      sum_congr rfl (fun j hj => width_eq r j hj)
    _ = _ := by rw [sum_range_sub,layer_top hr,layer_base hr]

theorem tree_sum (v : ℕ → ℕ) (k i : ℕ) :
    tree v k i = ∑ a ∈ range (2^k), v (i+a) := by
  induction k generalizing i with
  | zero => simp [tree]
  | succ k ih =>
    rw [tree, ih, ih, pow_succ, mul_two, sum_range_add]
    simp only [add_assoc]

def roofMass (r : ℕ) := if r < 81 ∧ r % 3 ≠ 0 then 3*(cents r + 100) else 0

theorem roof_check : tree roofMass 7 0 ≤ 729*200 := by decide +kernel

theorem sum_roof : ∑ r ∈ residues, roof r ≤ 729 := by
  have hu := roof_check
  rw [tree_sum] at hu
  have hv : ((∑ r ∈ range 128, roofMass r:ℕ):ℚ) ≤ 729*200 := by
    simp only [zero_add] at hu
    exact_mod_cast hu
  have he : (∑ r ∈ residues, roof r)*200 = ((∑ r ∈ range 128, roofMass r:ℕ):ℚ) := by
    rw [residues,sum_mul,sum_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro r _
    rw [roofMass]
    split
    · unfold roof C
      push_cast
      ring
    · simp
  linarith

theorem sum_width : ∑ r ∈ residues, ∑ j ∈ strips, δ r j ≤ 729 := by
  apply le_trans _ sum_roof
  apply sum_le_sum
  intro r hr
  rw [strips_sum (mem_r.mp hr)]
  linarith

theorem later_eq (k : ℕ) {u : ℕ} (hu : UnitR u) : later k u = value (52+k) u := by
  induction k generalizing u with
  | zero =>
    rw [later]
    exact bridge_ok ⟨u,hu.1⟩ hu.2
  | succ k ih =>
    rw [← Nat.add_assoc, later, value,ite_eq_right (show ¬ 52+k < 10 by omega)]
    simp only [both,force_eq,ih (e_good hu),ih (o_good u)]

theorem ordinate_eq (hj : j ∈ strips) (hr : UnitR r) :
    ordinate r j = width r j * X 104 (o r) (j+1) := by
  have ht := tip_ok ⟨r,hr.1⟩ hr.2
  simp only [force_eq,later_eq 52 (o_good _)] at ht
  change tip (o r) = clipped (value 104 (o r)) at ht
  have hj' : j+1 < 2049 := by
    have : j < 2048 := mem_range.mp hj
    omega
  simp only [ordinate,beq_iff_eq,force_eq]
  split
  next h => rw [h,zero_mul]
  next =>
    rw [ht,read_eq,clipped,← Nat.and_two_pow_sub_one_eq_mod,← oneShift,lane_lo,
      ite_eq_left hj',(value_h (show 104 ≤ 104 from le_rfl) (o_good r)).get (strip_bound hj)]

theorem area_eq :
    area = ∑ r ∈ residues, ∑ j ∈ strips, width r j * X 104 (o r) (j+1) := by
  rw [area,tree_sum,residues,sum_filter]
  change ∑ r ∈ range 128, bandArea (0+r) = _
  apply sum_congr rfl
  intro r _
  rw [zero_add,bandArea]
  split
  next h =>
    rw [tree_sum]
    exact sum_congr rfl (fun j hj => by rw [zero_add,ordinate_eq hj h])
  · rfl

theorem area_estimate :
    ∑ r ∈ residues, ∑ j ∈ strips, δ r j * D 104 (o r) (j+1) ≤ 1793/10000*(3*81) := by
  have he : ∑ r ∈ residues, ∑ j ∈ strips, δ r j * D 104 (o r) (j+1) =
      (area:ℚ) / (200*H*fac) := by
    rw [area_eq,Nat.cast_sum,Finset.sum_div]
    apply sum_congr rfl
    intro r _
    rw [Nat.cast_sum,Finset.sum_div]
    apply sum_congr rfl
    intro j _
    rw [δ,D,Nat.cast_mul,div_mul_div_comm]
  have hc : 10000*(area:ℚ) ≤ 1793*(3*81*200*(H:ℚ)*fac) := by exact_mod_cast certificate
  rw [he]
  rw [show H = 320 from rfl,show fac = 2097152 from rfl] at hc ⊢
  push_cast at hc ⊢
  linarith only [hc]

end Strata.Drift

namespace Strata.Drift
open Strata.Grid Strata.Term Finset

def horizon (p : ℕ) := depth 1 (p-1)
def bits (p : ℕ) := 10+(p-1)
def size (p : ℕ) := 81*2^(10+p)

theorem size_step (p : ℕ) : size (p+1) = size p * 2 := by
  rw [size,size,← add_assoc,pow_succ,← mul_assoc]

theorem size_pos (p : ℕ) : 0 < size p := by unfold size; positivity

theorem horizon_le (p : ℕ) : horizon p + 1 ≤ p+25 := by
  unfold horizon depth extra
  split <;> omega

noncomputable def avg (p x r : ℕ) :=
  ∑ j ∈ strips, δ r j * P (horizon p) (bits p) 5 x (G (j+1))

noncomputable def density (p : ℕ) (b : ℕ → ℕ) :=
  σ/(3*81) * ∑ r ∈ residues, avg p (b r) r

def Starts (b : ℕ → ℕ) := ∀ r ∈ residues, b r % 81 = o r

theorem density_ge (p : ℕ) (b : ℕ → ℕ) : 0 ≤ density p b :=
  mul_nonneg (div_nonneg sigma_pos.le (by norm_num))
    (sum_nonneg (fun r _ => sum_nonneg fun j _ => mul_nonneg (δ_nonneg ..) (P_nonneg ..)))

theorem weighted_avg (L r : ℕ) (b : ℕ → ℕ → ℕ) :
    ∑ d ∈ range L, α (d+1) * avg (d+1) (b (d+1) r) r =
      ∑ j ∈ strips, δ r j * totalMean 1 L 5 (fun d => b (d+1) r) (G (j+1)) := by
  simp only [avg,totalMean,mul_sum,bits,horizon,Nat.add_sub_cancel]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro d _
  rw [show 1+d=d+1 by omega,mul_left_comm]

theorem avg_bound (ap : AP) (b : ℕ → ℕ → ℕ) (hb : ∀ p, Starts (b p))
    (L r : ℕ) (hr : r ∈ residues) :
    ∑ d ∈ range L, α (d+1) * avg (d+1) (b (d+1) r) r ≤
    (∑ j ∈ strips, δ r j * D 104 (o r) (j+1)) + (∑ j ∈ strips, δ r j) * (1/10000) := by
  rw [weighted_avg,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [← mul_add]
  have hf : Fits (fun d => b (d+1) r) (o r) := fun d => hb _ r hr
  exact mul_le_mul_of_nonneg_left (mean_bound ap (o_good r) hf (strip_bound hj) L) (δ_nonneg ..)

theorem density_bound (ap : AP) (b : ℕ → ℕ → ℕ) (hb : ∀ p, Starts (b p)) (L : ℕ) :
    ∑ p ∈ range L, α p * density p (b p) ≤ 18/100 := by
  cases L with
  | zero => norm_num
  | succ L =>
    rw [sum_range_succ',show α 0=0 by decide +kernel,zero_mul,add_zero]
    have he : ∑ d ∈ range L, α (d+1) * density (d+1) (b (d+1)) =
        σ/(3*81) * ∑ r ∈ residues, ∑ d ∈ range L, α (d+1) * avg (d+1) (b (d+1) r) r := by
      rw [sum_comm (s := residues),mul_sum]
      apply sum_congr rfl
      intro d _
      rw [density,mul_left_comm,← mul_sum]
    rw [he]
    have ht := sum_le_sum (s := residues) (avg_bound ap b hb L)
    rw [sum_add_distrib,← sum_mul] at ht
    apply (mul_le_mul_of_nonneg_left ht
      (show 0 ≤ σ/(3*81) from div_nonneg sigma_pos.le (by norm_num))).trans
    unfold σ
    linarith only [area_estimate,sum_width]

end Strata.Drift

end A153330Goal3Proof
