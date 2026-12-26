import Mathlib

/- At depth i, cancellation can use at most the number of constrained
coordinates, the number of remaining free coordinates plus one, and L.
The two geometric tails and the middle plateau are estimated separately. -/
noncomputable section
namespace IEB
open Finset

def coeff (r : ℕ) : ℝ := 3 ^ (r*(r+1)/2)
def term (x : ℝ) (r : ℕ) := coeff r * x ^ r
def depth (k L i : ℕ) := min (min (i+1) (k-i)) L

def edge (x e : ℝ) : ℕ → ℝ
  | 0 => e
  | j+1 => 27 * x^2 * (1/8:ℝ)^j

variable {x e : ℝ} {L k : ℕ}

private theorem grow (r : ℕ) : coeff (r+1) = coeff r * 3^(r+1) := by
  have he : (r+1)*(r+1+1)/2 = r*(r+1)/2 + (r+1) := by
    have h : (r+1)*(r+1+1) = r*(r+1) + 2*(r+1) := by ring
    omega
  rw [coeff,coeff,he,pow_add]

private theorem shrink (hx : 0 ≤ x) (hs : 3^(L+4) * x ≤ 1)
    {r : ℕ} (h : r < L) : term x (r+1) ≤ term x r * (1/8) := by
  have hg : (3:ℝ)^(r+1) * 8 ≤ 3^(L+4) := by
    rw [pow_add (3:ℝ) L 4]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show r+1 ≤ L from h))
      (by norm_num : (8:ℝ) ≤ 3^4) (by norm_num) (by positivity)
  have hh : (3:ℝ)^(r+1) * x ≤ 1/8 := by
    linarith only [hs,mul_le_mul_of_nonneg_right hg hx]
  rw [term,grow,pow_succ x,term,mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left hh (by unfold coeff; positivity)

private theorem edge_bound (hx : 0 ≤ x) (hs : 3^(L+4) * x ≤ 1)
    (j : ℕ) (hj : j+1 ≤ L) (hj0 : j = 0 → 3*x ≤ e) :
    term x (j+1) ≤ edge x e j := by
  cases j with
  | zero => simpa [term,coeff,edge] using hj0 rfl
  | succ j =>
    clear hj0
    induction j with
    | zero => norm_num [term,coeff,edge]
    | succ j ih =>
      have hh := shrink hx hs (show j+1+1 < L by omega)
      apply hh.trans
      rw [edge,pow_succ (1/8:ℝ) j,← mul_assoc]
      change _ ≤ edge x e (j+1) * ((1:ℝ)/8)
      exact mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num)

private theorem edge_pos (he : 0 ≤ e) (x : ℝ) (i : ℕ) : 0 ≤ edge x e i := by
  cases i with
  | zero => exact he
  | succ => rw [edge]; positivity

private theorem edge_sum (x e : ℝ) (he : 0 ≤ e) (n : ℕ) :
    (∑ i ∈ range n, edge x e i) ≤ e + 32 * x^2 := by
  cases n with
  | zero => simp; positivity
  | succ n =>
    rw [sum_range_succ',edge]
    simp only [edge,← mul_sum]
    have hh : (∑ i ∈ range n, (1/8:ℝ)^i) ≤ 8/7 := by
      rw [geom_sum_eq (by norm_num : (1/8:ℝ) ≠ 1)]
      rw [div_le_iff_of_neg (by norm_num : (1/8:ℝ)-1 < 0)]
      linarith only [show 0 ≤ (1/8:ℝ)^n by positivity]
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg x),sq_nonneg x]

private theorem plateau (hx : 0 ≤ x) (hs : 3^(L+4) * x ≤ 1)
    (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2)) :
    (k:ℝ) * term x L ≤ 81 * x^2 := by
  have hc' : (k:ℝ) ≤ coeff L := by unfold coeff; exact_mod_cast hc
  have hh : L*(L+1)/2 + L*(L+1)/2 ≤ 4 + (L+4)*(L-2) := by
    have he : (L+4)*(L-2) + 2*(L+4) = L*(L+1)+3*L := by
      have hm : (L+4)*(L-2+2) = (L+4)*L := by rw [Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_add] at hm
      nlinarith only [hm]
    omega
  have hc2 : (k:ℝ) * coeff L ≤ 81 * (3^(L+4):ℝ)^(L-2) := by
    apply (mul_le_mul_of_nonneg_right hc' (by unfold coeff; positivity)).trans
    rw [coeff,← pow_add,← pow_mul,show (81:ℝ) = 3^4 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hh
  have hxL : x^L = x^(L-2)*x^2 := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  calc
    _ = ((k:ℝ) * coeff L) * x^(L-2) * x^2 := by rw [term,hxL]; ring
    _ ≤ 81 * (3^(L+4):ℝ)^(L-2) * x^(L-2) * x^2 := by gcongr
    _ = 81 * (3^(L+4) * x)^(L-2) * x^2 := by rw [mul_pow]; ring
    _ ≤ _ := by
      have ht := pow_le_one₀ (show 0 ≤ 3^(L+4) * x by positivity) hs (n:=L-2)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) ht) (sq_nonneg _)

theorem total (hx : 0 ≤ x) (hs : 3^(L+4) * x ≤ 1)
    (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2))
    (he : 0 ≤ e) (A : Finset ℕ) (ha : ∀ i ∈ A, i < k)
    (hed : ∀ i ∈ A, i = 0 ∨ i+1 = k → 3*x ≤ e) :
    (∑ i ∈ A, term x (depth k L i)) ≤ 2 * e + 145 * x^2 := by
  let g := fun i => edge x e i + edge x e (k-1-i) + term x L
  have hg (i : ℕ) : 0 ≤ g i :=
    by
      have ha := edge_pos he x i
      have hb := edge_pos he x (k-1-i)
      have hc : 0 ≤ term x L := by unfold term coeff; positivity
      unfold g
      linarith only [ha,hb,hc]
  have hu (i : ℕ) (hi : i ∈ A) : term x (depth k L i) ≤ g i := by
    have hik := ha i hi
    have h1 := edge_pos he x i
    have h2 := edge_pos he x (k-1-i)
    have h3 : 0 ≤ term x L := by unfold term coeff; positivity
    unfold g depth
    by_cases hmin : L ≤ min (i+1) (k-i)
    · rw [min_eq_right hmin]
      linarith
    rw [min_eq_left (le_of_not_ge hmin)]
    rcases le_total (i+1) (k-i) with ht|ht
    · rw [min_eq_left ht]
      have h := edge_bound hx hs i (by omega) (fun h => hed i hi (Or.inl h))
      linarith
    · rw [min_eq_right ht,show k-i = k-1-i+1 by omega]
      have h := edge_bound hx hs (k-1-i) (by omega) (fun h => hed i hi (Or.inr (by omega)))
      linarith
  calc
    _ ≤ ∑ i ∈ A, g i := sum_le_sum hu
    _ ≤ ∑ i ∈ range k, g i :=
      sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (ha i hi)) (fun i _ _ => hg i)
    _ ≤ _ := by
      unfold g
      rw [sum_add_distrib,sum_add_distrib,sum_range_reflect,sum_const,card_range,nsmul_eq_mul]
      linarith only [edge_sum x e he k,plateau hx hs hl hc]

end IEB
end
