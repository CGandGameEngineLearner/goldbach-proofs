import Conjectures.Collatz.InverseSublinearBias.Count

noncomputable section
open Finset
namespace SubBias

def baseConst (r : ℕ) : ℝ := 20+3*(3:ℝ)^r+27*3^r*r

lemma baseConst_pos (r : ℕ) : 0 < baseConst r := by unfold baseConst; positivity

lemma b_eq {k : ℕ} (hk : 1 ≤ k) (n z : ℕ) :
    (2:ℝ)/3 * B k n z =
      ((2*3^(k-1)*FourthLift.size (fun _ => True) k n z:ℕ):ℝ) := by
  unfold B
  push_cast
  have e : (3:ℝ)^k = 3^(k-1)*3 := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [e]
  ring

lemma mid_bound {r k n z : ℕ} (hkr : k ≤ r) (hk : 2 ≤ k) (hz : z % 3 ≠ 0) :
    |(MX.F (k-1) 1 n z:ℝ) - MX.F 1 (k-1) n z| ≤
      27 * 3^r * r * ((n-2).choose (k-2):ℝ) := by
  have h := MX.telescope (K:=k) (n:=n) (z:=z) (by decide : 0 < 2) (Nat.le_succ k) hk
  rw [show k-(k-1)=1 by omega] at h
  refine h.trans ?_
  let A := ((n-2).choose (k-2):ℝ)
  calc
    _ ≤ ∑ _i ∈ Ico 2 k, 27 * 3^r * A := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      have e := MX.shortError (s:=k-i) (k:=i-1) (by decide : 0 < 2)
        (by omega) (by omega) n z hz
      rw [show i-1+1-2=i-2 by omega] at e
      have b := F_le (i-2) (k-i) (n-2) z
      rw [show k-i+(i-2)=k-2 by omega] at b
      have t : |MX.E (i-1) (k-i) n z| ≤ 27 * (3:ℤ)^r * ((n-2).choose (k-2):ℤ) := by
        refine e.trans ?_
        have hp : (3:ℤ)^(i-2) ≤ 3^r := pow_le_pow_right₀ (by decide) (by omega)
        rw [mul_assoc (27:ℤ)]
        exact mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_right hp
          (by positivity))) (by decide : (0:ℤ) ≤ 27)
      unfold MX.charge A
      exact_mod_cast t
    _ = 27 * 3^r * (↑(k-2:ℕ):ℝ) * A := by
      rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have e : (↑(k-2:ℕ):ℝ) ≤ (r:ℝ) := by exact_mod_cast (show k-2 ≤ r by omega)
      unfold A
      gcongr

lemma initial {r k n z : ℕ} (hkr : k ≤ r) (hk : 2 ≤ k) (hn : k ≤ n)
    (hz : z % 3 ≠ 0) :
    |err k n z| ≤ baseConst r * ((n-2).choose (k-2):ℝ) := by
  obtain ⟨a,b,ha,hab,hb,h1,h2,hg⟩ := pair hz
  have hf := MX.firstBias hn hk hz ha hab hb h1 h2
  rw [MX.E,zero_add, Nat.sub_add_cancel (show 1≤k by omega),
    show MX.F 0 k n z = (n.choose k:ℤ) by rfl, Int.cast_sub,Int.cast_natCast,← hg] at hf
  have hm := mid_bound (n:=n) hkr hk hz
  have hl := MX.lastError (k-2) n z hz (by omega)
  rw [show k-2+1=k-1 by omega, Nat.sub_add_cancel hk] at hl
  have hu := F_le (k-2) 0 (n-2) z
  rw [zero_add] at hu
  have hp : (3:ℤ)^(k-2) ≤ 3^r := pow_le_pow_right₀ (by decide) (by omega)
  have u := hu.trans (mul_le_mul_of_nonneg_right hp (by positivity))
  have t : |2/3 * B k n z - MX.F (k-1) 1 n z| ≤
      3 * (3^r * ((n-2).choose (k-2):ℝ)) := by
    rw [b_eq (by omega)]
    exact_mod_cast hl.trans (mul_le_mul_of_nonneg_left u (by decide : (0:ℤ) ≤ 3))
  unfold err baseConst
  rw [abs_le] at hf hm t ⊢
  constructor <;> linarith only [hf,hm,t]

end SubBias
