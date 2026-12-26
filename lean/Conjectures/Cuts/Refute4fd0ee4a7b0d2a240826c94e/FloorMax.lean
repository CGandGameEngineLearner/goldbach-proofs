import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.BernMax

noncomputable section
namespace Quarter
open Finset BH04
open scoped Classical

lemma floor_expand {n d : ℕ} {Y u : ℝ} (hY : 0 < Y)
    (hm : Y ≤ (d:ℝ)) (hn : (n:ℝ) ≤ u * Y) :
    (⌊(n:ℝ)/d⌋₊:ℝ) = ∑ j ∈ Icc 1 ⌊u⌋₊, if j*d ≤ n then (1:ℝ) else 0 := by
  have hd := lt_of_lt_of_le hY hm
  have hu : 0 ≤ u := (le_of_mul_le_mul_right (by rw [zero_mul]; exact (Nat.cast_nonneg n).trans hn) hY)
  have hbound : ⌊(n:ℝ)/d⌋₊ ≤ ⌊u⌋₊ :=
    Nat.floor_mono ((div_le_iff₀ hd).mpr (hn.trans (mul_le_mul_of_nonneg_left hm hu)))
  have he : (Icc 1 ⌊u⌋₊).filter (fun j => j*d ≤ n) = Icc 1 ⌊(n:ℝ)/d⌋₊ := by
    ext j
    have hj : j ≤ ⌊(n:ℝ)/d⌋₊ ↔ j * d ≤ n := by
      rw [Nat.le_floor_iff (by positivity),le_div_iff₀ hd]
      exact_mod_cast Iff.rfl
    simp only [mem_filter,mem_Icc,←hj]
    omega
  rw [←sum_filter,he,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]

lemma thresh_sq {a t y n : ℝ} (hy : 0 < y) (hn : y ≤ n) (ht : 0 < t)
    (ha : t ≤ n ^ (-(1:ℝ)/4) * |a|) :
    t^2 * y^((1:ℝ)/2) ≤ a^2 := by
  have hn0 := hy.trans_le hn
  have hs : t * n^((1:ℝ)/4) ≤ |a| := by
    rw [mul_comm,←le_div_iff₀' (Real.rpow_pos_of_pos hn0 _), div_eq_inv_mul,←Real.rpow_neg hn0.le]
    exact ha.trans_eq (by ring_nf)
  have hp := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow, sq_abs, ←Real.rpow_natCast (n^((1:ℝ)/4)) 2,
    ←Real.rpow_mul hn0.le, show (1:ℝ)/4 * ((2:ℕ):ℝ)=1/2 by norm_num] at hp
  exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le hn (by norm_num))
    (sq_nonneg _)) hp

variable {E : Type} [Fintype E]
theorem floor_max (q : E → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (l : ℕ)
    (c : Finset E → ℝ) (hc : ∀ J ∈ (univ : Finset E).powersetCard l, |c J| ≤ 1)
    (m : Finset E → ℕ) {Y u t : ℝ} (hY : 0 < Y) (hu : 0 ≤ u) (ht : 0 < t)
    (hm : ∀ J ∈ (univ : Finset E).powersetCard l, Y ≤ (m J : ℝ)) :
    probE q (fun x => if ∃ n ∈ Icc 1 ⌊u * Y⌋₊, t ≤ (n:ℝ)^(-(1:ℝ)/4) *
      |∑ J ∈ (univ : Finset E).powersetCard l, c J * (⌊(n:ℝ)/(m J : ℝ)⌋₊ : ℝ) *
        ∏ i ∈ J, etaE q i x| then 1 else 0) ≤
      u^2 * (32 * (6 * ∑ i, q i)^l) / (t^2 * Y^((1:ℝ)/2)) := by
  let S := (univ : Finset E).powersetCard l
  let T := Icc 1 ⌊u⌋₊
  let Z := fun (n : ℕ) (x : E → Bool) => ∑ J ∈ S, c J * (⌊(n:ℝ)/(m J : ℝ)⌋₊ : ℝ) *
    ∏ i ∈ J, etaE q i x
  let P := fun (x : E → Bool) (n : ℕ) => n ∈ Icc 1 ⌊u * Y⌋₊ ∧
    t ≤ (n:ℝ)^(-(1:ℝ)/4) * |Z n x|
  let n := fun x => Classical.epsilon (P x)
  let sumAt := fun (j : ℕ) (x : E → Bool) =>
    ∑ J ∈ initial S (fun J => j*m J) (n x), c J * ∏ i ∈ J, etaE q i x
  have hn (x : E → Bool) (he : ∃ m, P x m) : (n x:ℝ) ≤ u*Y :=
    (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp (Classical.epsilon_spec he).1).2
  have hsum (x : E → Bool) (he : ∃ m, P x m) : Z (n x) x = ∑ j ∈ T, sumAt j x := by
    unfold Z sumAt initial
    simp_rw [sum_filter]
    rw [sum_comm (s := T)]
    refine sum_congr rfl fun J hJ => ?_
    rw [floor_expand hY (hm J hJ) (hn x he),mul_sum,sum_mul]
    exact sum_congr rfl fun j _ => by split <;> simp
  have hpoint (x : E → Bool) :
      (t^2 * Y^((1:ℝ)/2)) * (if ∃ m, P x m then (1:ℝ) else 0) ≤
        T.card * ∑ j ∈ T, sumAt j x ^ 2 := by
    split
    · rename_i he
      rw [mul_one]
      have ht' := (Classical.epsilon_spec he).2
      change t ≤ (n x : ℝ)^(-(1:ℝ)/4) * |Z (n x) x| at ht'
      have hny : Y ≤ (n x:ℝ) := by
        by_contra! hn
        have he : Z (n x) x = 0 := by
          refine sum_eq_zero fun J hJ => ?_
          have hlt : (n x:ℝ)/(m J:ℝ) < 1 :=
            (div_lt_one (hY.trans_le (hm J hJ))).mpr (hn.trans_le (hm J hJ))
          simp [Nat.floor_eq_zero.mpr hlt]
        rw [he,abs_zero,mul_zero] at ht'
        exact ht.not_ge ht'
      refine (thresh_sq hY hny ht ht').trans ?_
      rw [hsum x he]
      exact sq_sum_le_card_mul_sum_sq
    · rw [mul_zero]; positivity
  rw [le_div_iff₀' (by positivity),←probE_const_mul]
  change probE q (fun x => t^2 * Y^((1:ℝ)/2) * (if ∃ m, P x m then (1:ℝ) else 0)) ≤ _
  refine (probE_mono hq hpoint).trans ?_
  rw [probE_const_mul,probE_sum q T (fun j x => sumAt j x ^ 2)]
  have hcard : (T.card:ℝ) ≤ u := by
    unfold T
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le hu
  have h0 : 0 ≤ ∑ i, q i := sum_nonneg fun i _ => (hq i).1
  calc _ ≤ T.card * ∑ _j ∈ T, 32 * (6 * ∑ i, q i)^l := by
            exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
              bern_prefix q hq l c hc (fun J => j*m J) n) (by positivity)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,←mul_assoc,←sq]; gcongr
end Quarter
