import Conjectures.Oeis.A153330Goal3.Strata.MeansGrid
import Conjectures.Oeis.A153330Goal3.Strata.Risk

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Drift
open Strata.Packed Strata.Grid Strata.Term Finset
variable {i s r k p n L : ℕ} {a : ℕ → ℕ} {t : ℚ}

def β : ℚ := 1422/2048
def α (p : ℕ) : ℚ := if p < 28 then (coef p:ℚ)/2048 else β
def D (k r i : ℕ) : ℚ := (X k r i:ℚ)/fac
def oddD (k r i : ℕ) : ℚ := if next i < N then D k r (next i) else 615
def error (k s : ℕ) : ℚ := (risk k s:ℚ) / 2^k

theorem beta_bounds : 0 ≤ β ∧ β ≤ 1 := by norm_num [β]

theorem alpha_ge (p : ℕ) : 0 ≤ α p := by
  unfold α
  split
  · positivity
  · exact beta_bounds.1

theorem alpha_le (p : ℕ) : α p ≤ 1 := by
  unfold α
  split
  next h =>
    have hh : (coef p:ℚ) ≤ 1422 := by exact_mod_cast (show coef p ≤ 1422 from coef_limits ⟨p,by omega⟩)
    linarith
  next => exact beta_bounds.2

theorem coef_large : ∀ i : Fin 95, 28 ≤ i.val → coef i.val = 1422 := by decide +kernel

theorem alpha_eq (hp : p ≤ 94) : α p = (coef p:ℚ)/2048 := by
  rw [α]
  split
  · rfl
  next h =>
    have he : coef p = 1422 := coef_large ⟨p,by omega⟩ (by dsimp; omega)
    rw [he]
    norm_num [β]

theorem error_nonneg (k s : ℕ) : 0 ≤ error k s := by unfold error; positivity

theorem error_step (k s : ℕ) : error (k+1) s =
    (if 70 < s then 1 else 0) + (error k s + error k (s+1))/2 := by
  simp only [error,risk,force_eq,Nat.cast_add]
  split <;> push_cast <;> rw [pow_succ] <;> field_simp <;> ring

theorem error_small : error 94 5 ≤ 1/10000 := by
  rw [error,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact_mod_cast rare

theorem D_pos (k r i : ℕ) : 0 ≤ D k r i := by unfold D; positivity

theorem X_active (hk : initial r ≤ i) (k : ℕ) :
    X (k+1) r i = (branch (X k) (615*fac) r i + 1)/2 + Q r i * factor k := by
  rw [X,active,ite_eq_left hk]

theorem X_zero (hr : UnitR r) (k : ℕ) : X k r 0 = 0 := by
  have hh := (param hr).1
  cases k <;> rw [X,active,ite_eq_right (not_le.mpr hh)]

theorem branch_eq (hr : UnitR r) (k i : ℕ) :
    (branch (X k) (615*fac) r i:ℚ)/fac = D k (e r) (i-H) + oddD k (o r) i := by
  have e0 : left (X k (e r)) i = X k (e r) (i-H) := by
    rw [left]
    split
    next h => rw [Nat.sub_eq_zero_of_le h.le,X_zero (e_good hr)]
    next => rfl
  rw [branch,e0,Nat.cast_add,add_div,right,oddD]
  split
  · rfl
  · rw [Nat.cast_mul]
    norm_num [D,fac]

theorem D_step (hr : UnitR r) (hi : initial r ≤ i) (k : ℕ) :
    (factor k:ℚ)/2048 * ((Q r i:ℚ)/1024) +
      (D k (e r) (i-H)+oddD k (o r) i)/2 ≤ D (k+1) r i := by
  rw [← branch_eq hr,D,X_active hi]
  let v := branch (X k) (615*fac) r i
  have ht : (v:ℚ) ≤ 2*(((v+1)/2:ℕ):ℚ) := by exact_mod_cast (show v ≤ 2*((v+1)/2) by omega)
  change _ + (v:ℚ)/fac/2 ≤ (((v+1)/2 + Q r i * factor k : ℕ):ℚ)/fac
  rw [show fac = 2097152 from rfl,Nat.cast_add,Nat.cast_mul]
  push_cast
  linarith only [ht]

theorem plain_X (hr : UnitR r) (ha : Fits a r) (hs : 4 ≤ s) (hi : i < N)
    (L k : ℕ) : β * Plain k L s a (G i) ≤ D k r i := by
  induction k generalizing i r s a with
  | zero =>
    by_cases h : initial r ≤ i
    · have hh := mul_le_mul_of_nonneg_left ((lifetime L).1 hr ha hs hi) beta_bounds.1
      rw [D,X,active,ite_eq_left h]
      apply hh.trans
      rw [Nat.cast_mul]
      norm_num [fac,β]
      linarith
    · rw [plain_zero hs ha (not_lt.mp (mt (grid_active hr hi).mpr h)),mul_zero]
      apply D_pos
  | succ k ih =>
    by_cases h : initial r ≤ i
    · have he := ih (e_good hr) (ha.east hs) hs (by omega : i-H<N)
      have ho : β * Plain k L (s+1) (west s a) (across i) ≤ oddD k (o r) i := by
        unfold across oddD
        split
        next h' => exact ih (o_good r) (ha.west hs) (by omega) h'
        next =>
          exact (mul_le_mul_of_nonneg_left
            (plain_edge (o_good r) (ha.west hs) (by omega : 4 ≤ s+1) k L) beta_bounds.1).trans
            (by linarith [beta_bounds.2])
      have hd := D_step hr h k
      have hn : 0 ≤ (factor k:ℚ)/2048 * ((Q r i:ℚ)/1024) := by positivity
      apply (mul_le_mul_of_nonneg_left (plain_split (grid_push hi) k L s a) beta_bounds.1).trans
      linarith only [he,ho,hd,hn]
    · rw [plain_zero hs ha (not_lt.mp (mt (grid_active hr hi).mpr h)),mul_zero]
      apply D_pos

end Strata.Drift

namespace Strata.Drift
open Strata.Packed Strata.Grid Strata.Term Finset
variable {i s r k p n L x : ℕ} {a : ℕ → ℕ} {z ze zo : ℚ}

def extra (p : ℕ) := if p ≤ 94 then 24 else 10
def depth (p j : ℕ) := j + extra (p+j)

noncomputable def totalMean (p L s : ℕ) (a : ℕ → ℕ) (z : ℚ) :=
  ∑ j ∈ range L, α (p+j) * P (depth p j) (10+j) s (a j) z

theorem total_zero (hs : 4 ≤ s) (ha : Fits a r) (hz : z ≤ C r) :
    totalMean p L s a z = 0 := by
  apply sum_eq_zero
  intro j _
  rw [P_zero hs (ha j) hz,mul_zero]

theorem total_le_plain (p L s : ℕ) (a : ℕ → ℕ) (z : ℚ) :
    totalMean p L s a z ≤ Plain 10 L s a z := by
  apply sum_le_sum
  intro j _
  have h : 10+j ≤ depth p j := by unfold depth extra; split <;> omega
  exact (mul_le_of_le_one_left (P_nonneg ..) (alpha_le _)).trans (P_mono h le_rfl)

theorem total_final (L s : ℕ) (a : ℕ → ℕ) (z : ℚ) :
    totalMean 95 L s a z = β * Plain 10 L s a z := by
  rw [Plain,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [depth,extra,α,ite_eq_right (show ¬95+j≤94 by omega),
      ite_eq_right (show ¬95+j<28 by omega),add_comm j 10]

theorem total_split (hp : p ≤ 94) (ht : Transfer z ze zo) (L s : ℕ) (a : ℕ → ℕ) :
    totalMean p (L+1) s a z ≤ α p * P 24 10 s (a 0) z +
      (totalMean (p+1) L s (east s (rest a)) ze +
        totalMean (p+1) L (s+1) (west s (rest a)) zo)/2 := by
  rw [totalMean,totalMean,totalMean,sum_range_succ',add_comm,
      show depth p 0 = 24 by simp [depth,extra,hp], add_zero,add_zero,
      ← sum_add_distrib,Finset.sum_div]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j _
  rw [show depth p (j+1)=depth (p+1) j + 1 by
        unfold depth; rw [show p+(j+1)=p+1+j by omega]; omega,
      show 10+(j+1)=10+j+1 by omega,show p+(j+1)=p+1+j by omega]
  have h := mul_le_mul_of_nonneg_left (P_split ht (depth (p+1) j) (10+j) s (a (j+1)))
    (alpha_ge (p+1+j))
  rw [← mul_add, mul_div_assoc]
  exact h

theorem pay (ap : AP) (hr : UnitR r) (hs : 5 ≤ s) (hx : x % 81 = r)
    (hi : i < N) (hk : k < 94) :
    α (94-k) * P 24 10 s x (G i) ≤
      (factor (10+k):ℚ)/2048 * ((Q r i:ℚ)/1024) + (if 70 < s then 1 else 0) := by
  have hf : (factor (10+k):ℚ)/2048 = α (94-k) := by
    rw [factor,ite_eq_right (by omega : ¬10+k<10),show 104-(10+k)=94-k by omega,
      alpha_eq (by omega)]
  rw [hf]
  split
  · have ht := mul_le_of_le_one_left (P_nonneg 24 10 s x (G i)) (alpha_le (94-k))
    exact (ht.trans (P_le ..)).trans (le_add_of_nonneg_left (mul_nonneg (alpha_ge _) (by positivity)))
  next he =>
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (P_Q ap hr hi hs (by omega) hx) (alpha_ge _)

theorem total_X (ap : AP) (hr : UnitR r) (ha : Fits a r) (hs : 5 ≤ s) (hi : i < N)
    (L : ℕ) (hk : k ≤ 94) :
    totalMean (95-k) L s a (G i) ≤ D (10+k) r i + error k s := by
  induction k generalizing L i r s a with
  | zero =>
    rw [Nat.sub_zero,total_final]
    exact (plain_X hr ha (by omega) hi L 10).trans (le_add_of_nonneg_right (error_nonneg 0 s))
  | succ k ih =>
    have hn := add_nonneg (D_pos (10+(k+1)) r i) (error_nonneg (k+1) s)
    have hs' : 4 ≤ s := by omega
    by_cases h : initial r ≤ i
    · cases L with
      | zero => simpa only [totalMean,range_zero,sum_empty] using hn
      | succ L =>
        have he := ih (e_good hr) (ha.rest.east hs') hs (by omega : i-H < N) L (by omega)
        have ho : totalMean (95-k) L (s+1) (west s (rest a)) (across i) ≤
            oddD (10+k) (o r) i + error k (s+1) := by
          unfold oddD across
          split
          next hi' => exact ih (o_good r) (ha.rest.west hs') (by omega) hi' L (by omega)
          next =>
            exact (total_le_plain ..).trans
              ((plain_edge (o_good r) (ha.rest.west hs') (by omega) 10 L).trans
                (le_add_of_nonneg_right (error_nonneg ..)))
        have hstep := total_split (show 94-k ≤ 94 by omega) (grid_push hi) L s a
        rw [show 94-k+1=95-k by omega] at hstep
        have hpay := pay ap hr hs (ha 0) hi hk
        have hd := D_step hr h (10+k)
        rw [show 95-(k+1)=94-k by omega,show 10+(k+1)=10+k+1 by omega,error_step]
        linarith only [hstep,hpay,he,ho,hd]
    · rw [total_zero hs' ha (not_lt.mp (mt (grid_active hr hi).mpr h))]
      exact hn

theorem mean_bound (ap : AP) (hr : UnitR r) (ha : Fits a r) (hi : i < N) (L : ℕ) :
    totalMean 1 L 5 a (G i) ≤ D 104 r i + 1/10000 :=
  (total_X ap hr ha le_rfl hi L (show 94 ≤ 94 from le_rfl)).trans
    (add_le_add le_rfl error_small)

end Strata.Drift

end A153330Goal3Proof
