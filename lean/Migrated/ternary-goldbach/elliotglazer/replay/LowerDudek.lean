import FiniteBridge
open Real TernaryGoldbach
namespace GoldbachFinite
theorem width_at_two_e19 {x : ℝ} (hx : 2 ≤ x) (ht : x ≤ (2*10^19)) :
    (4/Real.pi)*Real.sqrt x*Real.log x ≤ 254000000000-4 := by
  have hlog := Real.log_le_log (show 0 < x by linarith) ht
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow, Real.log_ten_eq] at hlog
  have hL : Real.log x ≤ 44.45 := by
    push_cast at hlog; linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have hs : Real.sqrt x ≤ 4472135955 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith only [ht]⟩
  have hpi : 4/Real.pi ≤ (1.274 : ℝ) := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d6]
  calc (4/Real.pi)*Real.sqrt x*Real.log x ≤ 1.274*(4472135955)*44.45 := by
         have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
         gcongr
       _ ≤ _ := by norm_num

theorem through_two_e19_of_dudek (gap : BackwardGap) (bg : BinaryGoldbachUpTo 254000000000) :
    TernaryGoldbachUpTo ((2*10^19)) := by
  intro n hn h5 htop
  by_cases h : n ≤ 254000000000+3
  · have hev : Even (n-3) := Nat.Odd.sub_odd hn (by decide : Odd 3)
    obtain ⟨q,r,hq,hr,hs⟩ := bg (n-3) hev (by obtain ⟨k,hk⟩ := hn; omega) (by omega)
    exact ⟨3,q,r,Nat.prime_three,hq,hr,by omega⟩
  · let x : ℝ := (n:ℝ)-4
    have hn' : (254000000003:ℝ) < n := by exact_mod_cast (show 254000000003<n by omega)
    have hx : 2 ≤ x := by dsimp [x]; linarith
    have ht : x ≤ (2*10^19) := by
      have hh : (n:ℝ) ≤ (2*10^19) := by exact_mod_cast htop
      dsimp [x]; linarith
    obtain ⟨p,hp,hpl,hpu⟩ := gap x hx
    have hd := width_at_two_e19 hx ht
    have low : n ≤ p+254000000000 := by
      have : (n:ℝ) ≤ (p:ℝ)+254000000000 := by dsimp [x] at *; linarith
      exact_mod_cast this
    have high : p+4 ≤ n := by
      have : (p:ℝ)+4 ≤ n := by dsimp [x] at hpu; linarith
      exact_mod_cast this
    have po := hp.odd_of_ne_two (by omega)
    have hev : Even (n-p) := Nat.Odd.sub_odd hn po
    obtain ⟨q,r,hq,hr,hs⟩ := bg (n-p) hev (by omega) (by omega)
    exact ⟨p,q,r,hp,hq,hr,by omega⟩

#print axioms through_two_e19_of_dudek
end GoldbachFinite
