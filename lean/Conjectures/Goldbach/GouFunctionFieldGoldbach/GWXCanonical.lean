import Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_DiscrIncidenceCodimPart01
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAxisSquare
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRationalRetract
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSMkAffine
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAmplitude
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ZetaSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGlobalBalance
section
section
namespace PolynomialGoldbach.Balance
open Polynomial
noncomputable section
open scoped Classical

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem five_cost {q : ℕ} (hq : 10^200 < q) (H : ℕ) :
    (5:ℝ)^H ≤ (q:ℝ)^((7:ℝ)/2000*H) := by
  have hqR : (10 : ℝ)^200 < q := by exact_mod_cast hq
  have hpos : 0 < (q:ℝ) := lt_trans (by positivity) hqR
  have h5 : (5:ℝ)^2000 ≤ (q:ℝ)^7 := by
    calc
      _ = ((5:ℝ)^10)^200 := by rw [←pow_mul]
      _ ≤ ((10:ℝ)^7)^200 := by gcongr; norm_num
      _ = ((10:ℝ)^200)^7 := by rw [←pow_mul, ←pow_mul]
      _ ≤ _ := by gcongr
  have hb := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0:ℝ) ≤ 1/2000)
  rw [←Real.rpow_natCast (5:ℝ) 2000, ←Real.rpow_mul (by norm_num),
    ←Real.rpow_natCast (q:ℝ) 7, ←Real.rpow_mul hpos.le] at hb
  norm_num at hb
  rw [Real.rpow_mul hpos.le, Real.rpow_natCast]
  exact pow_le_pow_left₀ (by norm_num) hb H



set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem short_exp {q n j t : ℕ} (hq : 10^200 < q) (hj : j ≤ 39*n/50)
    (ht : n-j+2 ≤ t) (ht' : t ≤ n) :
    let h := ((n-j:ℕ) : ℝ)
    (5:ℝ)^(n+j+4*t) * (q:ℝ)^(max ((h+1)/2) (h-(t:ℝ)/4+3)) ≤
      (q:ℝ)^3 * (q:ℝ)^((239:ℝ)*(n+1)/250-j) := by
  intro h
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : 0 < (q:ℝ) := by linarith
  have hj' : 50*(j:ℝ) ≤ 39*n := by exact_mod_cast (show 50*j ≤ 39*n by omega)
  have he : h+(j:ℝ) = n := by unfold h; exact_mod_cast (show n-j+j=n by omega)
  have hl : h+2 ≤ (t:ℝ) := by unfold h; exact_mod_cast ht
  have hu : (t:ℝ) ≤ n := by exact_mod_cast ht'
  refine (mul_le_mul_of_nonneg_right (five_cost hq _) (by positivity)).trans ?_
  rw [← Real.rpow_natCast (q:ℝ) 3, ←Real.rpow_add hq0, ←Real.rpow_add hq0]
  apply Real.rpow_le_rpow_of_exponent_le hq1
  push_cast
  rcases max_choice ((h+1)/2) (h-(t:ℝ)/4+3) with e|e <;> rw [e] <;> linarith


set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem long_exp {q d j k r s β : ℕ} (hq : 10^200 < q) (hd : 33 ≤ d)
    (hj : 39*(d-1)/50+1 ≤ j) (hk : k ≤ (d-1)/2)
    (hr : r ≤ d + (j-k-1))
    (hb : β ≤ (1 + 6 * 5^((j-k-1) + 2*(2*r-s+d))) * 2) :
    let L := j-k-1
    (β:ℝ) * (q:ℝ)^((L:ℝ)-((L/2-5:ℕ):ℝ)/2) ≤
      (q:ℝ)^((L:ℝ)-11*(d:ℝ)/250+4) := by
  intro L
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : 0 < (q:ℝ) := by linarith
  have hq14 : (14:ℝ) ≤ (q:ℝ)^((1:ℝ)/2) := by
    rw [←Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast (show 14^2 ≤ q by omega))
  have h1 : (1:ℝ) ≤ 5^(6*d+5*L) := one_le_pow₀ (by norm_num)
  have bet : (β:ℝ) ≤ (q:ℝ)^((1:ℝ)/2) * 5^(6*d+5*L) := by
    have h2 : ((1:ℝ)+6*5^(L + 2*(2*r-s+d))) * 2 ≤ (1+6*5^(6*d+5*L))*2 := by
      have ll : L + 2*(2*r-s+d) ≤ 6*d+5*L := by unfold L; omega
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ll) (by norm_num))) (by norm_num)
    have h3 : (β:ℝ) ≤ ((1:ℝ)+6*5^(L + 2*(2*r-s+d))) * 2 := by exact_mod_cast hb
    exact h3.trans (h2.trans ((show ((1:ℝ)+6*5^(6*d+5*L))*2 ≤ 14*5^(6*d+5*L) by linarith).trans
      (mul_le_mul_of_nonneg_right hq14 (by positivity))))
  have h4 := bet.trans (mul_le_mul_of_nonneg_left (five_cost hq _) (by positivity))
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
  rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]
  apply Real.rpow_le_rpow_of_exponent_le hq1
  have hl : 7*(d:ℝ) ≤ 25*L + 32 := by
    exact_mod_cast (show 7*d ≤ 25*L+32 by unfold L; omega)
  have hκ : (L:ℝ) ≤ 2*((L/2-5:ℕ):ℝ)+11 := by
    exact_mod_cast (show L ≤ 2*(L/2-5)+11 by omega)
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) d]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem absorb_fine {q : ℕ} (hq : 10^200 < q) (d : ℕ) (h25 : 25 ≤ d) :
    (d : ℝ)^4 * (1:ℝ) * (q : ℝ)^((239 : ℝ)*d/250) ≤
      (q : ℝ)^((23 : ℝ)*d/24) := by
  have hqR : (10 : ℝ)^200 < q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := lt_trans (by positivity) hqR
  have hdNat : d^4 ≤ 2^d := by
    induction d, h25 using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h : (n+1)^4 ≤ 2*n^4 := by
        have h' : (25 * (n+1))^4 ≤ (26*n)^4 :=
          Nat.pow_le_pow_left (by omega) _
        rw [mul_pow,mul_pow] at h'
        norm_num at h'
        omega
      rw [pow_succ (2:ℕ)]
      exact h.trans (by rw [Nat.mul_comm (2^n) 2]; exact Nat.mul_le_mul_left 2 ih)
  have hd : (d : ℝ)^4 ≤ (2 : ℝ)^d := by exact_mod_cast hdNat
  have ht : (2:ℝ) ≤ (q:ℝ)^((1:ℝ)/600) := by
    have hh : (2:ℝ)^600 ≤ q := by
      calc
        _ = ((2:ℝ)^3)^200 := by rw [←pow_mul]
        _ ≤ (10:ℝ)^200 := by gcongr; norm_num
        _ ≤ _ := hqR.le
    have H := Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 1/600)
    rw [←Real.rpow_natCast (2:ℝ) 600, ←Real.rpow_mul (by norm_num)] at H
    norm_num at H
    exact H
  rw [mul_one]
  refine (mul_le_mul_of_nonneg_right (hd.trans (pow_le_pow_left₀ (by norm_num) ht d)) (by positivity)).trans ?_
  rw [←Real.rpow_natCast _ d, ←Real.rpow_mul hq0.le, ←Real.rpow_add hq0]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) d])


set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
def FineLong : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ (d j k : ℕ), 33 ≤ d → 39 * (d-1) / 50 + 1 ≤ j → j ≤ d → k ≤ (d-1)/2 →
  ∀ (N B Q b₁ b₂ : F[X]), N ∈ monics F d → B ∈ monics F (d-j) → Q ∈ monics F k →
    b₁ ∈ monics F j → b₂ ∈ monics F (d-1-k) →
    IsCoprime Q b₁ → IsCoprime Q (-B) → IsCoprime (Q * (-B)) N →
    Q * b₂ - (-B) * b₁ = N →
    let L := j-k-1
    (|∑ w ∈ polyDegLt F L,
        if IsCoprime (Q * w + b₁) N then polyMu (Q * w + b₁) else 0| ≤
      (1:ℝ) * (q : ℝ) ^ ((L:ℝ)-11*(d:ℝ)/250+4)) ∧
    |∑ w ∈ polyDegLt F L,
        if IsCoprime (Q * w + b₁) N ∧ IsCoprime (-B * w + b₂) N then
          polyMu (Q * w + b₁) * polyMu (-B * w + b₂) else 0| ≤
      (1:ℝ) * (q : ℝ) ^ ((L:ℝ)-11*(d:ℝ)/250+4)
end
end PolynomialGoldbach.Balance




end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLaneMu
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLaneSum
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLaneSwitch
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGlobalLong
section
section
namespace PolynomialGoldbach.Balance
open Polynomial
noncomputable section
noncomputable local instance (pg : Prop) : Decidable pg := Classical.propDecidable pg
noncomputable local instance (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem long_lane_sum_bound
    (hMob : FineLong)
    (F : Type) [Field F] [Fintype F] (hodd : Odd (Fintype.card F)) (hq : 10^200 < Fintype.card F)
    {d : ℕ} (hd : 33 ≤ d) {N : Polynomial F} (hN : N ∈ monics F d) :
    let n := d - 1
    let K := 39 * n / 50
    let q := (Fintype.card F : ℝ)
    |∑ j ∈ Finset.Icc (K + 1) d, (j : ℝ) *
        ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
          polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N),
            weight f| ≤
      2 * q ^ 3 * q ^ ((23 : ℝ) * d / 24) := by
  intro n K q
  obtain ⟨hNm, hNd⟩ := (mem_monics N d).mp hN
  have hqR : (10 : ℝ) ^ 200 < q := by dsimp [q]; exact_mod_cast hq
  have hq0 : 0 < q := lt_trans (by positivity) hqR
  have hq1 : 1 ≤ q := by linarith
  have hMobF := hMob F hodd hq

  have hblock : ∀ (j k : ℕ), K + 1 ≤ j → j ≤ d → k ≤ n / 2 →
      let pairs := ((monics F (d - j) ×ˢ monics F k).filter
        (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N))
      (∑ BQ ∈ pairs, |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
          (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
          polyMu CZ.1| ≤
        q ^ 3 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250)) ∧
      (∑ BQ ∈ pairs, |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
          (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
          polyMu CZ.1 * polyMu CZ.2| ≤
        q ^ 3 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250)) := by
    intro j k hjlo hjhi hkle pairs
    have hjk : k + 1 ≤ j := by dsimp [K, n] at *; omega
    let L := j - k - 1
    have hcards : (pairs.card : ℝ) ≤ q ^ (d - j + k) := by
      have h1 : pairs.card ≤ (monics F (d - j) ×ˢ monics F k).card := Finset.card_filter_le _ _
      rw [Finset.card_product, card_monics, card_monics, ← pow_add] at h1
      dsimp [q]; exact_mod_cast h1
    have h_exp_L : q ^ (d - j + k) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4) ≤ q ^ 3 * q ^ ((239 : ℝ) * d / 250) := by
      rw [← Real.rpow_natCast q (d - j + k), ← Real.rpow_add hq0,
        show q ^ 3 * q ^ ((239 : ℝ) * d / 250) = q ^ ((3 : ℝ) + (239 : ℝ) * d / 250) by
          rw [← Real.rpow_natCast q 3, ← Real.rpow_add hq0]; norm_num]
      apply Real.rpow_le_rpow_of_exponent_le hq1
      have hsum_nat : d - j + k + L = n := by dsimp [n, L]; omega
      have hsum_R : ((d - j + k : ℕ) : ℝ) + (L : ℝ) = (n : ℝ) := by exact_mod_cast hsum_nat
      have hn_R : (n : ℝ) + 1 = (d : ℝ) := by dsimp [n]; exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ d)
      linarith
    have hper : ∀ BQ ∈ pairs,
        (|∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), polyMu CZ.1| ≤
          (1:ℝ) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4)) ∧
        (|∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
            polyMu CZ.1 * polyMu CZ.2| ≤
          (1:ℝ) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4)) := by
      intro BQ hBQ
      obtain ⟨hBQm, hBQcop, hBQN⟩ := Finset.mem_filter.mp hBQ
      obtain ⟨hB, hQ⟩ := Finset.mem_product.mp hBQm
      obtain ⟨hBm, hBd⟩ := (mem_monics BQ.1 (d - j)).mp hB
      obtain ⟨hQm, hQd⟩ := (mem_monics BQ.2 k).mp hQ
      obtain ⟨b₁, b₂, hb₁, hb₂, hbez, hQb₁, hfwd, hbij⟩ :=
        affine_goldbach_parameterization (by omega) hjk hjhi hN hB hQ hBQcop hBQN
      obtain ⟨hb₁m, hb₁d⟩ := (mem_monics b₁ j).mp hb₁
      obtain ⟨hb₂m, hb₂d⟩ := (mem_monics b₂ (n - k)).mp hb₂

      have hreindex (g : Polynomial F → Polynomial F → ℝ) :
          (∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), g CZ.1 CZ.2) =
          ∑ w ∈ polyDegLt F L,
            if IsCoprime (BQ.2 * w + b₁) N then g (BQ.2 * w + b₁) (-BQ.1 * w + b₂) else 0 := by
        rw [← Finset.sum_filter]
        symm
        apply Finset.sum_bij (fun w _ => (BQ.2 * w + b₁, -BQ.1 * w + b₂))
        · intro w hw
          obtain ⟨hwL, hcop1⟩ := Finset.mem_filter.mp hw
          obtain ⟨hCm, hZm, hrel, hiff⟩ := hfwd w hwL
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hCm, hZm⟩, hrel, hiff.mp hcop1⟩
        · intro w1 _ w2 _ heq
          have h1 : BQ.2 * w1 + b₁ = BQ.2 * w2 + b₁ := congrArg Prod.fst heq
          exact mul_left_cancel₀ hQm.ne_zero (add_right_cancel h1)
        · intro CZ hCZ
          obtain ⟨hCZm, hrel, hcop2⟩ := Finset.mem_filter.mp hCZ
          obtain ⟨hC, hZ⟩ := Finset.mem_product.mp hCZm
          obtain ⟨w, ⟨hwL, hCeq, hZeq⟩, _⟩ := hbij CZ.1 hC CZ.2 hZ hrel
          have hcop1 : IsCoprime (BQ.2 * w + b₁) N := (hfwd w hwL).2.2.2.mpr (hZeq.symm ▸ hcop2)
          exact ⟨w, Finset.mem_filter.mpr ⟨hwL, hcop1⟩, Prod.ext hCeq hZeq⟩
        · intro _ _; rfl
      have hcop12 : IsCoprime BQ.2 (-BQ.1) := by
        obtain ⟨u, v, huv⟩ := hBQcop
        exact ⟨v, -u, by linear_combination huv⟩
      have hcop12N : IsCoprime (BQ.2 * (-BQ.1)) N := by
        have h1 : IsCoprime (-BQ.1 * BQ.2) N := by
          obtain ⟨u, v, huv⟩ := hBQN
          exact ⟨-u, v, by linear_combination huv⟩
        simpa [mul_comm] using h1
      have hdet : BQ.2 * b₂ - (-BQ.1) * b₁ = N := by linear_combination hbez
      have hM := hMobF d j k hd hjlo hjhi hkle N BQ.1 BQ.2 b₁ b₂ hN hB hQ hb₁ hb₂
        hQb₁ hcop12 hcop12N hdet
      constructor
      · rw [hreindex (fun C _ => polyMu C)]
        exact hM.1
      · have h2eq : (∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
            polyMu CZ.1 * polyMu CZ.2) =
            ∑ w ∈ polyDegLt F L,
              if IsCoprime (BQ.2 * w + b₁) N ∧ IsCoprime (-BQ.1 * w + b₂) N then
                polyMu (BQ.2 * w + b₁) * polyMu (-BQ.1 * w + b₂) else 0 := by
          rw [hreindex (fun C Z => polyMu C * polyMu Z)]
          apply Finset.sum_congr rfl
          intro w hw
          have hiff := (hfwd w hw).2.2.2
          by_cases h1 : IsCoprime (BQ.2 * w + b₁) N
          · simp only [h1, hiff.mp h1, and_self, ↓reduceIte]
          · simp only [h1, false_and, ↓reduceIte]
        rw [h2eq]
        exact hM.2
    constructor
    · calc ∑ BQ ∈ pairs, |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), polyMu CZ.1|
          ≤ ∑ _BQ ∈ pairs, (1:ℝ) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4) :=
            Finset.sum_le_sum (fun BQ hBQ => (hper BQ hBQ).1)
        _ = (pairs.card : ℝ) * ((1:ℝ) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4)) := by simp
        _ ≤ q ^ (d - j + k) * ((1:ℝ) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4)) := by gcongr
        _ = (1:ℝ) * (q ^ (d - j + k) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4)) := by ring
        _ ≤ (1:ℝ) * (q ^ 3 * q ^ ((239 : ℝ) * d / 250)) := by gcongr
        _ = q ^ 3 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250) := by ring
    · calc ∑ BQ ∈ pairs, |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
            polyMu CZ.1 * polyMu CZ.2|
          ≤ ∑ _BQ ∈ pairs, (1:ℝ) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4) :=
            Finset.sum_le_sum (fun BQ hBQ => (hper BQ hBQ).2)
        _ = (pairs.card : ℝ) * ((1:ℝ) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4)) := by simp
        _ ≤ q ^ (d - j + k) * ((1:ℝ) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4)) := by gcongr
        _ = (1:ℝ) * (q ^ (d - j + k) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4)) := by ring
        _ ≤ (1:ℝ) * (q ^ 3 * q ^ ((239 : ℝ) * d / 250)) := by gcongr
        _ = q ^ 3 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250) := by ring

  have hj_bound : ∀ j ∈ Finset.Icc (K + 1) d,
      |∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
        polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f| ≤
      2 * (d : ℝ) ^ 2 * q ^ 3 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250) := by
    intro j hj
    obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj

    have hreindex_half (M : ℕ) (hMle : M ≤ n / 2) (wfn : Polynomial F → Polynomial F → Polynomial F → ℝ)
        (hwfn_mul : ∀ Q C Z, wfn Q C Z = wfn Q C Z) :
        (∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
          polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N),
            ∑ Q ∈ (monicDivisors f).filter (fun Q => Q.natDegree ≤ M), wfn Q C (f /ₘ Q)) =
        ∑ k ∈ Finset.range (M + 1),
          ∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
            (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
            ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
              (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
              polyMu CZ.1 * wfn BQ.2 CZ.1 CZ.2 := by

      let LHS_set := ((monics F j).filter (fun C => IsCoprime C N)).sigma (fun C =>
        ((monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N)).sigma (fun f =>
          (monicDivisors f).filter (fun Q => Q.natDegree ≤ M)))
      let RHS_set := (Finset.range (M + 1)).sigma (fun k =>
        ((monics F (d - j) ×ˢ monics F k).filter
          (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)).sigma (fun BQ =>
            (monics F j ×ˢ monics F (n - k)).filter
              (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N)))
      have hL : (∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
          polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N),
            ∑ Q ∈ (monicDivisors f).filter (fun Q => Q.natDegree ≤ M), wfn Q C (f /ₘ Q)) =
          ∑ x ∈ LHS_set, polyMu x.1 * wfn x.2.2 x.1 (x.2.1 /ₘ x.2.2) := by
        dsimp [LHS_set]
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro C _
        rw [Finset.mul_sum, Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro f _
        rw [Finset.mul_sum]
      have hR : (∑ k ∈ Finset.range (M + 1),
          ∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
            (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
            ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
              (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
              polyMu CZ.1 * wfn BQ.2 CZ.1 CZ.2) =
          ∑ y ∈ RHS_set, polyMu y.2.2.1 * wfn y.2.1.2 y.2.2.1 y.2.2.2 := by
        dsimp [RHS_set]
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_sigma]
      rw [hL, hR]
      apply Finset.sum_bij (fun x _ =>
        ⟨x.2.2.natDegree, ⟨((N - x.2.1) /ₘ x.1, x.2.2), (x.1, x.2.1 /ₘ x.2.2)⟩⟩)
      · intro x hx
        rcases x with ⟨C, f, Q⟩
        simp only [LHS_set, Finset.mem_sigma, Finset.mem_filter] at hx
        obtain ⟨⟨hC, hCN⟩, ⟨⟨hf, hCdiv, hfN⟩, ⟨hQdiv, hQle⟩⟩⟩ := hx
        obtain ⟨hCm, hCd⟩ := (mem_monics C j).mp hC
        obtain ⟨hfm, hfd⟩ := (mem_monics f n).mp hf
        have hQ' := (mem_monicDivisors hfm.ne_zero).mp hQdiv
        have hlt : f.natDegree < N.natDegree := by rw [hfd, hNd]; dsimp [n]; omega
        have hgm : (N - f).Monic := hNm.sub_of_left (degree_lt_degree hlt)
        have hgd : (N - f).natDegree = d := (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hNd
        have hBinfo := monic_divByMonic_of_dvd hgm hCm hCdiv
        have hZinfo := monic_divByMonic_of_dvd hfm hQ'.1 hQ'.2
        have hBmem : (N - f) /ₘ C ∈ monics F (d - j) := (mem_monics _ _).mpr ⟨hBinfo.1, by omega⟩
        have hQmem : Q ∈ monics F Q.natDegree := (mem_monics _ _).mpr ⟨hQ'.1, rfl⟩
        have hZmem : f /ₘ Q ∈ monics F (n - Q.natDegree) := (mem_monics _ _).mpr ⟨hZinfo.1, by omega⟩
        have hBC : ((N - f) /ₘ C) * C = N - Q * (f /ₘ Q) := by
          rw [mul_comm, hBinfo.2.1, hZinfo.2.1]
        have hQN : IsCoprime Q N := by
          obtain ⟨u, v, huv⟩ := hfN
          obtain ⟨r, hr⟩ := hQ'.2
          exact ⟨u * r, v, by linear_combination huv - u * hr⟩
        have hZN : IsCoprime (f /ₘ Q) N := by
          obtain ⟨u, v, huv⟩ := hfN
          exact ⟨u * Q, v, by linear_combination huv + u * hZinfo.2.1⟩
        have hBN : IsCoprime ((N - f) /ₘ C) N := by
          obtain ⟨u, v, huv⟩ := hfN
          exact ⟨-u * C, u + v, by linear_combination huv - u * hBinfo.2.1⟩
        have hBQ : IsCoprime ((N - f) /ₘ C) Q := by
          obtain ⟨u, v, huv⟩ := hQN
          exact ⟨v * C, u + v * (f /ₘ Q), by linear_combination huv + v * hBC⟩
        simp only [RHS_set, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product]
        exact ⟨by omega, ⟨⟨⟨hBmem, hQmem⟩, hBQ, hBN.mul_left hQN⟩, ⟨⟨hC, hZmem⟩, hBC, hZN⟩⟩⟩
      · intro x1 hx1 x2 hx2 heq
        rcases x1 with ⟨C1, f1, Q1⟩
        rcases x2 with ⟨C2, f2, Q2⟩
        simp only [LHS_set, Finset.mem_sigma, Finset.mem_filter] at hx1 hx2
        have hfm1 := ((mem_monics f1 n).mp hx1.2.1.1).1
        have hfm2 := ((mem_monics f2 n).mp hx2.2.1.1).1
        have hQ1 := (mem_monicDivisors hfm1.ne_zero).mp hx1.2.2.1
        have hQ2 := (mem_monicDivisors hfm2.ne_zero).mp hx2.2.2.1
        have hZ1 := (monic_divByMonic_of_dvd hfm1 hQ1.1 hQ1.2).2.1
        have hZ2 := (monic_divByMonic_of_dvd hfm2 hQ2.1 hQ2.2).2.1
        have hQeq : Q1 = Q2 := by
          have := congrArg (fun y : Σ _ : ℕ, Σ BQ : Polynomial F × Polynomial F, Polynomial F × Polynomial F => y.2.1.2) heq
          exact this
        have hCeq : C1 = C2 := by
          have := congrArg (fun y : Σ _ : ℕ, Σ BQ : Polynomial F × Polynomial F, Polynomial F × Polynomial F => y.2.2.1) heq
          exact this
        have hZeq : f1 /ₘ Q1 = f2 /ₘ Q2 := by
          have := congrArg (fun y : Σ _ : ℕ, Σ BQ : Polynomial F × Polynomial F, Polynomial F × Polynomial F => y.2.2.2) heq
          exact this
        have hfeq : f1 = f2 := by rw [← hZ1, ← hZ2, hZeq, hQeq]
        subst hCeq hQeq hfeq
        rfl
      · intro y hy
        rcases y with ⟨k, ⟨B, Q⟩, ⟨C, Z⟩⟩
        simp only [RHS_set, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product] at hy
        obtain ⟨hk, ⟨⟨⟨hB, hQ⟩, hBQ, hBQN⟩, ⟨⟨hC, hZ⟩, hBC, hZN⟩⟩⟩ := hy
        obtain ⟨hBm, hBd⟩ := (mem_monics B (d - j)).mp hB
        obtain ⟨hQm, hQd⟩ := (mem_monics Q k).mp hQ
        obtain ⟨hCm, hCd⟩ := (mem_monics C j).mp hC
        obtain ⟨hZm, hZd⟩ := (mem_monics Z (n - k)).mp hZ
        let f := Q * Z
        have hfm : f.Monic := hQm.mul hZm
        have hfd : f.natDegree = n := by
          rw [natDegree_mul hQm.ne_zero hZm.ne_zero, hQd, hZd]; omega
        have hfmem : f ∈ monics F n := (mem_monics f n).mpr ⟨hfm, hfd⟩
        have hQN : IsCoprime Q N := (IsCoprime.mul_left_iff.mp hBQN).2
        have hBN : IsCoprime B N := (IsCoprime.mul_left_iff.mp hBQN).1
        have hfN : IsCoprime f N := hQN.mul_left hZN
        have hCdiv : C ∣ N - f := ⟨B, by linear_combination -hBC⟩
        have hCN : IsCoprime C N := by
          obtain ⟨u, v, huv⟩ := hfN
          exact ⟨-u * B, u + v, by linear_combination huv - u * hBC⟩
        have hQdiv : Q ∈ (monicDivisors f).filter (fun Q => Q.natDegree ≤ M) :=
          Finset.mem_filter.mpr ⟨(mem_monicDivisors hfm.ne_zero).mpr ⟨hQm, dvd_mul_right Q Z⟩, by omega⟩
        have hZ_div : f /ₘ Q = Z := by
          have hinfo := (monic_divByMonic_of_dvd hfm hQm (dvd_mul_right Q Z)).2.1
          exact mul_left_cancel₀ hQm.ne_zero hinfo
        have hB_div : (N - f) /ₘ C = B := by
          have hlt : f.natDegree < N.natDegree := by rw [hfd, hNd]; dsimp [n]; omega
          have hgm : (N - f).Monic := hNm.sub_of_left (degree_lt_degree hlt)
          have hinfo := (monic_divByMonic_of_dvd hgm hCm hCdiv).2.1
          exact mul_left_cancel₀ hCm.ne_zero (hinfo.trans (by linear_combination -hBC))
        refine ⟨⟨C, f, Q⟩, ?_, ?_⟩
        · simp only [LHS_set, Finset.mem_sigma, Finset.mem_filter]
          exact ⟨⟨hC, hCN⟩, ⟨⟨hfmem, hCdiv, hfN⟩, Finset.mem_filter.mp hQdiv⟩⟩
        · simp only [hQd, hB_div, hZ_div]
      · intro _ _; rfl

    have hswitch : (∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
        polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) =
        - (∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N),
              ∑ Q ∈ (monicDivisors f).filter (fun Q => Q.natDegree ≤ n / 2),
                polyMu Q * (Q.natDegree : ℝ))
        - (∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N),
              ∑ Q ∈ (monicDivisors f).filter (fun Q => Q.natDegree ≤ (n - 1) / 2),
                polyMu (f /ₘ Q) * ((n - Q.natDegree : ℕ) : ℝ)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro C _
      rw [← mul_neg, ← mul_sub, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro f hf
      obtain ⟨hfm, hfd⟩ := (mem_monics f n).mp (Finset.mem_filter.mp hf).1
      have hsw := weight_divisor_switch hfm hfd (by dsimp [n]; omega)
      linarith
    rw [hswitch]
    rw [hreindex_half (n / 2) le_rfl (fun Q _ _ => polyMu Q * (Q.natDegree : ℝ)) (fun _ _ _ => rfl)]
    rw [hreindex_half ((n - 1) / 2) (by omega) (fun Q _ Z => polyMu Z * ((n - Q.natDegree : ℕ) : ℝ)) (fun _ _ _ => rfl)]

    have hS1 : |∑ k ∈ Finset.range (n / 2 + 1),
        ∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
          (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
          ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
            polyMu CZ.1 * (polyMu BQ.2 * (BQ.2.natDegree : ℝ))| ≤
        (d : ℝ) ^ 2 * q ^ 3 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range (n / 2 + 1),
            |∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
              (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
              ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                polyMu CZ.1 * (polyMu BQ.2 * (BQ.2.natDegree : ℝ))|
          ≤ ∑ _k ∈ Finset.range (n / 2 + 1),
              (d : ℝ) * (q ^ 3 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkle : k ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hinner : ∀ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
                (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
                |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                  (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                  polyMu CZ.1 * (polyMu BQ.2 * (BQ.2.natDegree : ℝ))| ≤
                (d : ℝ) * |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                  (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), polyMu CZ.1| := by
              intro BQ hBQ
              have hQd : BQ.2.natDegree = k :=
                ((mem_monics BQ.2 k).mp (Finset.mem_product.mp (Finset.mem_filter.mp hBQ).1).2).2
              rw [← Finset.sum_mul, abs_mul, abs_mul, hQd, show |(k : ℝ)| = (k : ℝ) from abs_of_nonneg (Nat.cast_nonneg k)]
              calc |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                      (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), polyMu CZ.1| *
                    (|polyMu BQ.2| * (k : ℝ))
                  ≤ |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                      (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), polyMu CZ.1| *
                    (1 * (d : ℝ)) := by
                    gcongr
                    · exact abs_polyMu_le_one BQ.2
                    · exact_mod_cast (show k ≤ d by dsimp [n] at *; omega)
                _ = _ := by ring
            refine (Finset.sum_le_sum hinner).trans ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hblock j k hjlo hjhi hkle).1 (by positivity)
        _ = ((n / 2 + 1 : ℕ) : ℝ) * ((d : ℝ) * (q ^ 3 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250))) := by simp
        _ ≤ (d : ℝ) * ((d : ℝ) * (q ^ 3 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250))) := by
            gcongr; exact_mod_cast (show n / 2 + 1 ≤ d by dsimp [n]; omega)
        _ = _ := by ring
    have hS2 : |∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        ∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
          (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
          ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
            polyMu CZ.1 * (polyMu CZ.2 * ((n - BQ.2.natDegree : ℕ) : ℝ))| ≤
        (d : ℝ) ^ 2 * q ^ 3 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
            |∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
              (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
              ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                polyMu CZ.1 * (polyMu CZ.2 * ((n - BQ.2.natDegree : ℕ) : ℝ))|
          ≤ ∑ _k ∈ Finset.range ((n - 1) / 2 + 1),
              (d : ℝ) * (q ^ 3 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkle : k ≤ n / 2 := by
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hinner : ∀ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
                (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
                |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                  (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                  polyMu CZ.1 * (polyMu CZ.2 * ((n - BQ.2.natDegree : ℕ) : ℝ))| ≤
                (d : ℝ) * |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                  (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                  polyMu CZ.1 * polyMu CZ.2| := by
              intro BQ hBQ
              have hQd : BQ.2.natDegree = k :=
                ((mem_monics BQ.2 k).mp (Finset.mem_product.mp (Finset.mem_filter.mp hBQ).1).2).2
              have hfactor : (∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                  (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                  polyMu CZ.1 * (polyMu CZ.2 * ((n - BQ.2.natDegree : ℕ) : ℝ))) =
                  ((n - k : ℕ) : ℝ) * ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                    (fun CZ => BQ.1 * CZ.1 = N - BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                    polyMu CZ.1 * polyMu CZ.2 := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro CZ _; rw [hQd]; ring
              rw [hfactor, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              gcongr
              exact_mod_cast (show n - k ≤ d by dsimp [n]; omega)
            refine (Finset.sum_le_sum hinner).trans ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hblock j k hjlo hjhi hkle).2 (by positivity)
        _ = (((n - 1) / 2 + 1 : ℕ) : ℝ) * ((d : ℝ) * (q ^ 3 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250))) := by simp
        _ ≤ (d : ℝ) * ((d : ℝ) * (q ^ 3 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250))) := by
            gcongr; exact_mod_cast (show (n - 1) / 2 + 1 ≤ d by dsimp [n]; omega)
        _ = _ := by ring
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add hS1 hS2).trans_eq (by ring)

  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.Icc (K + 1) d, |(j : ℝ) *
          ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f|
      ≤ ∑ _j ∈ Finset.Icc (K + 1) d,
          (d : ℝ) * (2 * (d : ℝ) ^ 2 * q ^ 3 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250)) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        exact mul_le_mul (by exact_mod_cast (Finset.mem_Icc.mp hj).2) (hj_bound j hj)
          (abs_nonneg _) (by positivity)
    _ = ((Finset.Icc (K + 1) d).card : ℝ) *
          ((d : ℝ) * (2 * (d : ℝ) ^ 2 * q ^ 3 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250))) := by simp
    _ ≤ (d : ℝ) * ((d : ℝ) * (2 * (d : ℝ) ^ 2 * q ^ 3 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250))) := by
        gcongr
        exact_mod_cast (show (Finset.Icc (K + 1) d).card ≤ d by rw [Nat.card_Icc]; omega)
    _ = 2 * q ^ 3 * ((d : ℝ) ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250)) := by ring
    _ ≤ 2 * q ^ 3 * q ^ ((23 : ℝ) * d / 24) := by
        gcongr
        exact absorb_fine hq d (by omega)

end
end PolynomialGoldbach.Balance



end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGlobalTarget
section
section
namespace PolynomialGoldbach.Balance
open Polynomial
noncomputable section
noncomputable local instance (pg : Prop) : Decidable pg := Classical.propDecidable pg
noncomputable local instance (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def FineShort : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ d : ℕ, 33 ≤ d → ∀ N ∈ monics F d,
    let n := d - 1
    let K := 39 * n / 50
    ∀ j : ℕ, 1 ≤ j → j ≤ K → ∀ C ∈ monics F j,
      IsCoprime C N → Squarefree C →
      |(∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f) -
        (q : ℝ) ^ n / polyPhi C| ≤
        C₁ * (d:ℝ)^2 * (q : ℝ) ^ ((239:ℝ)*d/250-j)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem target_of_tail_and_long_lane
    (hSawin : FineShort)
    (hMob : FineLong) : Target := by
  classical
  intro F instF instFin q hodd hq
  obtain ⟨C₁, hC₁pos, hSawinF⟩ := hSawin F hodd hq
  let C : ℝ := max (((32 : ℝ) ^ 2 + (2 : ℝ) ^ 32) * (q:ℝ)) (1 + 1 + C₁ + 16 + 2 * (q : ℝ) ^ 3)
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hCpos, ?_⟩
  intro d hd N hN
  have hN' : N ∈ monics F d := hN
  obtain ⟨hNm, hNd⟩ := (mem_monics N d).mp hN'
  have hq3 : 3 ≤ Fintype.card F := by omega
  have hq9 : 9 ≤ Fintype.card F := by omega
  have hqR : (10 : ℝ) ^ 200 < (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := lt_trans (by positivity) hqR
  have hq1 : 1 ≤ (q : ℝ) := by linarith

  change |(∑ f ∈ monics F (d - 1), weight f * weight (N - f)) -
      (q : ℝ) ^ (d - 1) * ∏' p : Polynomial F, localFactor N p| ≤
    C * (q : ℝ) ^ ((23 : ℝ) * d / 24)
  by_cases hd32 : d ≤ 32
  ·                                                                                   
    have hq_small : (q : ℝ) ^ (d - 1) ≤ (q : ℝ) * (q : ℝ) ^ ((23 : ℝ) * d / 24) := by
      rw [← Real.rpow_natCast, mul_comm (q:ℝ), ←Real.rpow_add_one hq0.ne']
      apply Real.rpow_le_rpow_of_exponent_le hq1
      have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ d)
      have h2 : (d : ℝ) ≤ 32 := by exact_mod_cast hd32
      linarith
    have hsum_le : |∑ f ∈ monics F (d - 1), weight f * weight (N - f)| ≤ (32 : ℝ) ^ 2 * (q : ℝ) ^ (d - 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ f ∈ monics F (d - 1), |weight f * weight (N - f)|
          ≤ ∑ _f ∈ monics F (d - 1), (32 : ℝ) ^ 2 := by
            apply Finset.sum_le_sum
            intro f hf
            obtain ⟨hfm, hfd⟩ := (mem_monics f (d - 1)).mp hf
            have hlt : f.natDegree < N.natDegree := by omega
            have hgd : (N - f).natDegree = d := (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hNd
            have hw (g : Polynomial F) : 0 ≤ weight g ∧ weight g ≤ g.natDegree := by
              unfold weight
              split_ifs with h
              · obtain ⟨k, _, _, hk, he⟩ := Classical.choose_spec h
                refine ⟨by positivity, ?_⟩
                have hdeg := congrArg natDegree he
                rw [natDegree_pow] at hdeg
                exact_mod_cast (show (Classical.choose h).natDegree ≤ g.natDegree by
                  calc (Classical.choose h).natDegree = 1 * (Classical.choose h).natDegree := by simp
                    _ ≤ k * (Classical.choose h).natDegree := Nat.mul_le_mul_right _ hk
                    _ = g.natDegree := hdeg.symm)
              · simp
            obtain ⟨hf0, hfu⟩ := hw f
            obtain ⟨hg0, hgu⟩ := hw (N - f)
            rw [abs_of_nonneg (mul_nonneg hf0 hg0), sq]
            exact mul_le_mul (hfu.trans (by rw [hfd]; exact_mod_cast (show d - 1 ≤ 32 by omega)))
              (hgu.trans (by rw [hgd]; exact_mod_cast hd32)) hg0 (by norm_num)
        _ = ((monics F (d - 1)).card : ℝ) * (32 : ℝ) ^ 2 := by simp
        _ = (32 : ℝ) ^ 2 * (q : ℝ) ^ (d - 1) := by rw [card_monics]; push_cast; ring
    have hsing_le : |(q : ℝ) ^ (d - 1) * ∏' p : Polynomial F, localFactor N p| ≤
        (2 : ℝ) ^ 32 * (q : ℝ) ^ (d - 1) := by
      have hpos := singular_positive hNm.ne_zero hq3
      rw [abs_of_nonneg (mul_nonneg (by positivity) hpos.le)]
      have hS_le : ∏' p : Polynomial F, localFactor N p ≤ (2 : ℝ) ^ d := by
        rw [(singular_hasProd hNm.ne_zero hq3).tprod_eq]
        have hbase_le : ∏' p : Polynomial F, baseFactor p ≤ 1 := by
          apply le_of_tendsto (baseFactor_hasProd hq3).multipliable.hasProd
          filter_upwards with s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert p s hp ih =>
            rw [Finset.prod_insert hp]
            have hbp : 0 ≤ baseFactor p := (baseFactor_pos hq3 p).le
            have hb1 : baseFactor p ≤ 1 := by
              unfold baseFactor; split_ifs; exact sub_le_self _ (by positivity); rfl
            exact (mul_le_mul_of_nonneg_left ih hbp).trans (by simpa using hb1)
        have hboost_le : ∏ p ∈ primeDivisors N, divisorBoost p ≤ (2 : ℝ) ^ d := by
          have h1 : ∏ p ∈ primeDivisors N, divisorBoost p ≤ (2 : ℝ) ^ (primeDivisors N).card := by
            have hbound : ∀ p ∈ primeDivisors N, 0 ≤ divisorBoost p ∧ divisorBoost p ≤ 2 := by
              intro p hp
              have hpi := ((mem_primeDivisors hNm.ne_zero).mp hp).2.1
              have hpdeg : 1 ≤ p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpi)
              have hx : (3 : ℝ) ≤ (Fintype.card F : ℝ) ^ p.natDegree := by
                calc (3 : ℝ) ≤ (Fintype.card F : ℝ) ^ 1 := by simpa using (show (3 : ℝ) ≤ q by linarith)
                  _ ≤ _ := pow_le_pow_right₀ hq1 hpdeg
              unfold divisorBoost
              exact ⟨div_nonneg (by linarith) (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
            clear hbase_le
            generalize primeDivisors N = S at hbound ⊢
            induction S using Finset.induction_on with
            | empty => simp
            | @insert p s hp ih =>
              rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, pow_succ']
              have hps := hbound p (Finset.mem_insert_self p s)
              have ih' := ih (fun r hr => hbound r (Finset.mem_insert_of_mem hr))
              have hnn : 0 ≤ ∏ r ∈ s, divisorBoost r :=
                Finset.prod_nonneg (fun r hr => (hbound r (Finset.mem_insert_of_mem hr)).1)
              exact mul_le_mul hps.2 ih' hnn (by norm_num)
          exact h1.trans (pow_le_pow_right₀ (by norm_num) ((card_primeDivisors_le hNm.ne_zero).trans hNd.le))
        have hboost_nonneg : 0 ≤ ∏ p ∈ primeDivisors N, divisorBoost p := by
          apply Finset.prod_nonneg
          intro p hp
          have hpi := ((mem_primeDivisors hNm.ne_zero).mp hp).2.1
          have hpdeg : 1 ≤ p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpi)
          have hx : (3 : ℝ) ≤ (Fintype.card F : ℝ) ^ p.natDegree := by
            calc (3 : ℝ) ≤ (Fintype.card F : ℝ) ^ 1 := by simpa using (show (3 : ℝ) ≤ q by linarith)
              _ ≤ _ := pow_le_pow_right₀ hq1 hpdeg
          unfold divisorBoost
          exact div_nonneg (by linarith) (by linarith)
        exact (mul_le_mul_of_nonneg_right hbase_le hboost_nonneg).trans (by simpa using hboost_le)
      calc (q : ℝ) ^ (d - 1) * ∏' p : Polynomial F, localFactor N p
          ≤ (q : ℝ) ^ (d - 1) * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_left hS_le (by positivity)
        _ ≤ (q : ℝ) ^ (d - 1) * (2 : ℝ) ^ 32 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hd32) (by positivity)
        _ = (2 : ℝ) ^ 32 * (q : ℝ) ^ (d - 1) := by ring
    calc |(∑ f ∈ monics F (d - 1), weight f * weight (N - f)) -
            (q : ℝ) ^ (d - 1) * ∏' p : Polynomial F, localFactor N p|
        ≤ |∑ f ∈ monics F (d - 1), weight f * weight (N - f)| +
            |(q : ℝ) ^ (d - 1) * ∏' p : Polynomial F, localFactor N p| := abs_sub _ _
      _ ≤ (32 : ℝ) ^ 2 * (q : ℝ) ^ (d - 1) + (2 : ℝ) ^ 32 * (q : ℝ) ^ (d - 1) := add_le_add hsum_le hsing_le
      _ = ((32 : ℝ) ^ 2 + (2 : ℝ) ^ 32) * (q : ℝ) ^ (d - 1) := by ring
      _ ≤ ((32:ℝ)^2+2^32) * ((q:ℝ) * (q:ℝ)^((23:ℝ)*d/24)) := mul_le_mul_of_nonneg_left hq_small (by positivity)
      _ = (((32:ℝ)^2+2^32) * (q:ℝ)) * (q:ℝ)^((23:ℝ)*d/24) := by ring
      _ ≤ C * (q : ℝ) ^ ((23 : ℝ) * d / 24) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  ·                                                         
    have hd33 : 33 ≤ d := by omega
    let n := d - 1
    let K := 39 * n / 50
    have hK_le : K ≤ d := by dsimp [K, n]; omega

    have hnoncop : |(∑ f ∈ monics F n, weight f * weight (N - f)) - coprimeGoldbachSum N n| ≤
        (q : ℝ) ^ ((23 : ℝ) * d / 24) := by
      have hsplit_cop : ∑ f ∈ monics F n, weight f * weight (N - f) =
          coprimeGoldbachSum N n +
            ∑ f ∈ (monics F n).filter (fun f => ¬IsCoprime f N), weight f * weight (N - f) := by
        unfold coprimeGoldbachSum
        exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit_cop, add_sub_cancel_left]
      have hfilt_eq : (monics F n).filter (fun f => ¬IsCoprime f N) =
          (monics F n).filter (fun f => ¬IsCoprime f (N - f)) := by
        ext f
        simp only [Finset.mem_filter]
        refine and_congr_right (fun _ => not_congr ?_)
        constructor
        · rintro ⟨u, v, huv⟩; exact ⟨u + v, v, by linear_combination huv⟩
        · rintro ⟨u, v, huv⟩; exact ⟨u - v, v, by linear_combination huv⟩
      rw [hfilt_eq]
      have hnn : 0 ≤ ∑ f ∈ (monics F n).filter (fun f => ¬IsCoprime f (N - f)), weight f * weight (N - f) := by
        apply Finset.sum_nonneg
        intro f _
        have hw0 (g : Polynomial F) : 0 ≤ weight g := by unfold weight; split_ifs <;> positivity
        exact mul_nonneg (hw0 f) (hw0 (N - f))
      rw [abs_of_nonneg hnn]
      have hle1 := noncoprime_contribution_le_one (n := n) (by dsimp [n]; omega)
        (by rw [hNd]; dsimp [n]; omega) (monics F n) (fun f hf => ((mem_monics f n).mp hf).2)
      exact hle1.trans (Real.one_le_rpow hq1 (by positivity))

    have hsplit_K : coprimeGoldbachSum N n =
        (- ∑ j ∈ Finset.Icc 1 K, (j : ℝ) *
            ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
              polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
        (∑ j ∈ Finset.Icc (K + 1) d, (j : ℝ) *
            ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
              polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) := by
      rw [coprime_goldbach_eq_divisor_sum hd hN']
      have hIcc_union : Finset.Icc 1 d = Finset.Icc 1 K ∪ Finset.Icc (K + 1) d := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hIcc_disj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) d) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
      rw [hIcc_union, Finset.sum_union hIcc_disj]
      ring

    let shortSum : ℝ := - ∑ j ∈ Finset.Icc 1 K, (j : ℝ) *
      ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
        polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f
    let mainApprox : ℝ := (q : ℝ) ^ n * (- ∑ j ∈ Finset.Icc 1 K, (j : ℝ) * coprimeMuPhiSum N j)
    have hshort_err : |shortSum - mainApprox| ≤ (1 + C₁) * (q : ℝ) ^ ((23 : ℝ) * d / 24) := by
      have hdiff_eq : shortSum - mainApprox =
          - ∑ j ∈ Finset.Icc 1 K, (j : ℝ) *
              ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
                polyMu C *
                  ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
                    (q : ℝ) ^ n / polyPhi C) := by
        dsimp [shortSum, mainApprox, coprimeMuPhiSum]
        rw [mul_neg, Finset.mul_sum]
        rw [show -(∑ j ∈ Finset.Icc 1 K, (j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
            -(∑ j ∈ Finset.Icc 1 K, (q : ℝ) ^ n * ((j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
              polyMu C / polyPhi C)) =
            -(∑ j ∈ Finset.Icc 1 K, ((j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
              polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f -
              (q : ℝ) ^ n * ((j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
                polyMu C / polyPhi C))) by rw [Finset.sum_sub_distrib]; ring]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [show (q : ℝ) ^ n * ((j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C / polyPhi C) =
            (j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
              polyMu C * ((q : ℝ) ^ n / polyPhi C) by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro C _; ring]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro C _; ring
      rw [hdiff_eq, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hj_short : ∀ j ∈ Finset.Icc 1 K,
          |(j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
              (q : ℝ) ^ n / polyPhi C)| ≤
          (1 + C₁) * ((d : ℝ) ^ 3 * (1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250)) := by
        intro j hj
        obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.mp hj
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        have hC_bound : ∀ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            |polyMu C * ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
              (q : ℝ) ^ n / polyPhi C)| ≤
            (d : ℝ) ^ 2 + C₁ * (d:ℝ)^2 * (q : ℝ) ^ ((239:ℝ)*d/250-j) := by
          intro C hC
          obtain ⟨hCm, hCN⟩ := Finset.mem_filter.mp hC
          by_cases hsq : Squarefree C
          · rw [abs_mul]
            have hmu1 : |polyMu C| ≤ 1 := abs_polyMu_le_one C
            have hres_split : (∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) =
                (∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f) -
                  ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ ¬IsCoprime f N), weight f := by
              have h1 : ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f =
                  (∑ f ∈ ((monics F n).filter (fun f => C ∣ N - f)).filter (fun f => IsCoprime f N), weight f) +
                  ∑ f ∈ ((monics F n).filter (fun f => C ∣ N - f)).filter (fun f => ¬IsCoprime f N), weight f :=
                (Finset.sum_filter_add_sum_filter_not _ _ _).symm
              have hf1 : ((monics F n).filter (fun f => C ∣ N - f)).filter (fun f => IsCoprime f N) =
                  (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N) := by
                ext f; simp only [Finset.mem_filter]; tauto
              have hf2 : ((monics F n).filter (fun f => C ∣ N - f)).filter (fun f => ¬IsCoprime f N) =
                  (monics F n).filter (fun f => C ∣ N - f ∧ ¬IsCoprime f N) := by
                ext f; simp only [Finset.mem_filter]; tauto
              rw [hf1, hf2] at h1
              linarith
            have htrim_nn : 0 ≤ ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ ¬IsCoprime f N), weight f :=
              Finset.sum_nonneg (fun f _ => by unfold weight; split_ifs <;> positivity)
            have htrim := noncoprime_residue_weight_le hd hN' C
            have hsaw := hSawinF d hd33 N hN' j hj1 hjK C hCm hCN hsq
            have herr : |(∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
                (q : ℝ) ^ n / polyPhi C| ≤
                (d : ℝ) ^ 2 + C₁ * (d:ℝ)^2 * (q : ℝ) ^ ((239:ℝ)*d/250-j) := by
              rw [hres_split]
              have hre : (∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f) -
                  (∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ ¬IsCoprime f N), weight f) -
                  (q : ℝ) ^ n / polyPhi C =
                  ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f) - (q : ℝ) ^ n / polyPhi C) -
                  (∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ ¬IsCoprime f N), weight f) := by ring
              rw [hre]
              calc |_ - _| ≤ |_| + |_| := abs_sub _ _
                _ = |_| + (∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ ¬IsCoprime f N), weight f) := by
                    rw [abs_of_nonneg htrim_nn]
                _ ≤ C₁ * (d:ℝ)^2 * (q : ℝ) ^ ((239:ℝ)*d/250-j) + (d : ℝ) ^ 2 :=
                    (add_le_add hsaw htrim)
                _ = _ := by ring
            exact (mul_le_mul_of_nonneg_right hmu1 (abs_nonneg _)).trans (by simpa using herr)
          · rw [polyMu_eq_zero_of_not_squarefree hsq, zero_mul, abs_zero]
            positivity
        have hsumC : |∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
              (q : ℝ) ^ n / polyPhi C)| ≤
            (q : ℝ) ^ j * ((d : ℝ) ^ 2 + C₁ * (d:ℝ)^2 * (q : ℝ) ^ ((239:ℝ)*d/250-j)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc _ ≤ ∑ _C ∈ (monics F j).filter (fun C => IsCoprime C N),
                ((d : ℝ) ^ 2 + C₁ * (d:ℝ)^2 * (q : ℝ) ^ ((239:ℝ)*d/250-j)) :=
                Finset.sum_le_sum hC_bound
            _ = (((monics F j).filter (fun C => IsCoprime C N)).card : ℝ) *
                  ((d : ℝ) ^ 2 + C₁ * (d:ℝ)^2 * (q : ℝ) ^ ((239:ℝ)*d/250-j)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (q : ℝ) ^ j * _ := by
                gcongr
                have hc : ((monics F j).filter (fun C => IsCoprime C N)).card ≤ Fintype.card F ^ j :=
                  (Finset.card_filter_le _ _).trans (card_monics_le j)
                exact_mod_cast hc
        have hqj_le : (q : ℝ) ^ j ≤ (q : ℝ) ^ ((239:ℝ)*d/250) := by
          rw [← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_le hq1
          have : 12 * j ≤ 11 * d := by dsimp [K, n] at *; omega
          have : 12 * (j : ℝ) ≤ 11 * (d : ℝ) := by exact_mod_cast this
          linarith
        have hqnj_le : (q : ℝ) ^ j * (q : ℝ) ^ ((239:ℝ)*d/250-j) ≤ (q : ℝ) ^ ((239:ℝ)*d/250) := by
          rw [← Real.rpow_natCast (q : ℝ) j, ← Real.rpow_add hq0]
          apply Real.rpow_le_rpow_of_exponent_le hq1
          linarith
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        calc (j : ℝ) * |∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
              polyMu C * ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
                (q : ℝ) ^ n / polyPhi C)|
            ≤ (d : ℝ) * ((q : ℝ) ^ j * ((d : ℝ) ^ 2 + C₁ * (d:ℝ)^2 * (q : ℝ) ^ ((239:ℝ)*d/250-j))) := by
              exact mul_le_mul (by exact_mod_cast (hjK.trans hK_le)) hsumC (abs_nonneg _) (by positivity)
          _ = (d : ℝ) ^ 3 * (q : ℝ) ^ j +
              C₁ * ((d : ℝ) ^ 3 * (1 : ℝ) * ((q : ℝ) ^ j * (q : ℝ) ^ ((239:ℝ)*d/250-j))) := by ring
          _ ≤ (d : ℝ) ^ 3 * ((1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250)) +
              C₁ * ((d : ℝ) ^ 3 * (1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250)) := by
              apply add_le_add
              · calc (d : ℝ) ^ 3 * (q : ℝ) ^ j
                    ≤ (d : ℝ) ^ 3 * (q : ℝ) ^ ((239:ℝ)*d/250) := mul_le_mul_of_nonneg_left hqj_le (by positivity)
                  _ = (d : ℝ) ^ 3 * (1 * (q : ℝ) ^ ((239:ℝ)*d/250)) := by ring
                  _ ≤ (d : ℝ) ^ 3 * ((1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250)) := by gcongr
              · apply mul_le_mul_of_nonneg_left _ hC₁pos.le
                exact mul_le_mul_of_nonneg_left hqnj_le (by positivity)
          _ = (1 + C₁) * ((d : ℝ) ^ 3 * (1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250)) := by ring
      calc ∑ j ∈ Finset.Icc 1 K, |(j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
              polyMu C * ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) -
                (q : ℝ) ^ n / polyPhi C)|
          ≤ ∑ _j ∈ Finset.Icc 1 K, (1 + C₁) * ((d : ℝ) ^ 3 * (1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250)) :=
            Finset.sum_le_sum hj_short
        _ = ((Finset.Icc 1 K).card : ℝ) * ((1 + C₁) * ((d : ℝ) ^ 3 * (1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250))) := by simp
        _ ≤ (d : ℝ) * ((1 + C₁) * ((d : ℝ) ^ 3 * (1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250))) := by
            gcongr; exact_mod_cast (show (Finset.Icc 1 K).card ≤ d by rw [Nat.card_Icc]; omega)
        _ = (1 + C₁) * ((d : ℝ) ^ 4 * (1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250)) := by ring
        _ ≤ (1 + C₁) * (q : ℝ) ^ ((23 : ℝ) * d / 24) := by gcongr; exact absorb_fine hq d (by omega)

    have hmain_err : |mainApprox - (q : ℝ) ^ n * ∏' p : Polynomial F, localFactor N p| ≤
        16 * (q : ℝ) ^ ((23 : ℝ) * d / 24) := by
      dsimp [mainApprox]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) ^ n)]
      have hss := singular_series_main_term_error hNm.ne_zero hq9 K
      rw [hNd] at hss
      have hq_exp : (q : ℝ) ^ n * (Real.sqrt (q : ℝ))⁻¹ ^ K ≤ (q : ℝ) ^ ((11 : ℝ) * d / 12) := by
        have hsqrt : (Real.sqrt (q : ℝ))⁻¹ ^ K = (q : ℝ) ^ (-(K : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hq0.le, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
          congr 1; ring
        rw [hsqrt, ← Real.rpow_natCast (q : ℝ) n, ← Real.rpow_add hq0]
        apply Real.rpow_le_rpow_of_exponent_le hq1
        have hK_lo : 12 * n - 6 * K ≤ 11 * d := by dsimp [K, n]; omega
        have hK_lo_R : 12 * (n : ℝ) - 6 * (K : ℝ) ≤ 11 * (d : ℝ) := by
          have : 12 * n ≤ 11 * d + 6 * K := by dsimp [K, n]; omega
          have h' : 12 * (n : ℝ) ≤ 11 * (d : ℝ) + 6 * (K : ℝ) := by exact_mod_cast this
          linarith
        linarith
      have h2d : ((K : ℝ) + 1) * (2 : ℝ) ^ d ≤ (d : ℝ) ^ 4 * (10 : ℝ) ^ (6 * d) := by
        have hK1 : (K : ℝ) + 1 ≤ (d : ℝ) ^ 4 := by
          have h1 : (K : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show K + 1 ≤ d by dsimp [K, n]; omega)
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
          calc (K : ℝ) + 1 ≤ (d : ℝ) := h1
            _ = (d : ℝ) ^ 1 := by simp
            _ ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1 (by decide)
        have h2 : (2 : ℝ) ^ d ≤ (10 : ℝ) ^ (6 * d) := by
          calc (2 : ℝ) ^ d ≤ ((10 : ℝ) ^ 6) ^ d := by gcongr; norm_num
            _ = (10 : ℝ) ^ (6 * d) := (pow_mul _ _ _).symm
        exact mul_le_mul hK1 h2 (by positivity) (by positivity)
      calc (q : ℝ) ^ n * |(-∑ j ∈ Finset.Icc 1 K, (j : ℝ) * coprimeMuPhiSum N j) -
            ∏' p : Polynomial F, localFactor N p|
          ≤ (q : ℝ) ^ n * (16 * ((K : ℝ) + 1) * (2 : ℝ) ^ d * (Real.sqrt (q : ℝ))⁻¹ ^ K) :=
            mul_le_mul_of_nonneg_left hss (by positivity)
        _ = 16 * (((K : ℝ) + 1) * (2 : ℝ) ^ d) * ((q : ℝ) ^ n * (Real.sqrt (q : ℝ))⁻¹ ^ K) := by ring
        _ ≤ 16 * ((d : ℝ) ^ 4 * (10 : ℝ) ^ (6 * d)) * (q : ℝ) ^ ((11 : ℝ) * d / 12) := by gcongr
        _ = 16 * ((d : ℝ) ^ 4 * (10 : ℝ) ^ (6 * d) * (q : ℝ) ^ ((11 : ℝ) * d / 12)) := by ring
        _ ≤ 16 * (q : ℝ) ^ ((23 : ℝ) * d / 24) := by gcongr; exact absorb_prefactors hq d

    have hlong_err := long_lane_sum_bound hMob F hodd hq hd33 hN'

    have htotal : (∑ f ∈ monics F n, weight f * weight (N - f)) -
        (q : ℝ) ^ n * ∏' p : Polynomial F, localFactor N p =
        ((∑ f ∈ monics F n, weight f * weight (N - f)) - coprimeGoldbachSum N n) +
        (shortSum - mainApprox) +
        (mainApprox - (q : ℝ) ^ n * ∏' p : Polynomial F, localFactor N p) -
        (∑ j ∈ Finset.Icc (K + 1) d, (j : ℝ) *
          ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f ∧ IsCoprime f N), weight f) := by
      dsimp [shortSum] at *; linarith [hsplit_K]
    rw [htotal]
    have htri : ∀ a b c e : ℝ, |a + b + c - e| ≤ |a| + |b| + |c| + |e| := by
      intro a b c e
      calc |a + b + c - e| ≤ |a + b + c| + |e| := abs_sub _ _
        _ ≤ |a + b| + |c| + |e| := by linarith [abs_add_le (a + b) c]
        _ ≤ |a| + |b| + |c| + |e| := by linarith [abs_add_le a b]
    refine (htri _ _ _ _).trans ?_
    have hsum_le : (1 + (1 + C₁) + 16 + 2 * (q : ℝ) ^ 3) * (q : ℝ) ^ ((23 : ℝ) * d / 24) ≤
        C * (q : ℝ) ^ ((23 : ℝ) * d / 24) := by
      gcongr
      exact (show 1 + (1 + C₁) + 16 + 2 * (q : ℝ) ^ 3 = 1 + 1 + C₁ + 16 + 2 * (q : ℝ) ^ 3 by ring).le.trans
        (le_max_right _ _)
    linarith


end
end PolynomialGoldbach.Balance




end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSOfficialFineShortNumeric
section
section
noncomputable section
open Polynomial PolynomialGoldbach PolynomialGoldbach.Balance
open scoped Classical
noncomputable local instance (pg : Prop) : Decidable pg := Classical.propDecidable pg
noncomputable local instance (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg


namespace AstraSOfficialFineShort


set_option maxRecDepth 4096 in
def OriginalPositiveDegreeAP : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10 ^ 200 < q →
    ∃ B : ℝ, 0 < B ∧
      ∀ (n j : ℕ), 1 ≤ j → j ≤ 5 * n / 6 →
      ∀ (C a : Polynomial F), C ∈ monics F j → IsCoprime C a → Squarefree C →
      |(∑ f ∈ (monics F n).filter (fun f => C ∣ a - f), weight f) -
        (q : ℝ) ^ n / polyPhi C| ≤
        B * (q : ℝ) ^ (((n - j : ℕ) : ℝ) *
          (1 - ((1 : ℝ) / 2 - Real.logb (q : ℝ) (352 * Real.exp 1))))

set_option maxRecDepth 4096 in
lemma official_logb_le_twentieth {q : ℕ} (hq : 10 ^ 200 < q) :
    Real.logb (q : ℝ) (352 * Real.exp 1) ≤ (1 : ℝ) / 20 := by
  have hqR : (10 : ℝ) ^ (200 : ℕ) < (q : ℝ) := by
    exact_mod_cast hq
  have hq1 : (1 : ℝ) < (q : ℝ) :=
    lt_trans (by norm_num : (1 : ℝ) < (10 : ℝ) ^ (200 : ℕ)) hqR
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hc : 352 * Real.exp 1 ≤ (10 : ℝ) ^ (10 : ℕ) := by
    calc
      _ ≤ (352 : ℝ) * 3 := mul_le_mul_of_nonneg_left hexp.le (by norm_num)
      _ ≤ _ := by norm_num
  have hcpos : 0 < 352 * Real.exp 1 := by positivity
  have hlc := Real.log_le_log hcpos hc
  have hlq := Real.log_lt_log (by positivity : (0 : ℝ) < (10 : ℝ) ^ (200 : ℕ)) hqR
  rw [Real.log_pow] at hlc hlq
  unfold Real.logb
  apply (div_le_iff₀ (Real.log_pos hq1)).2
  norm_num at hlc hlq ⊢
  linarith

set_option maxRecDepth 4096 in
lemma official_exponent_le_fineShort {q d j : ℕ} (hq : 10 ^ 200 < q)
    (hd : 33 ≤ d) (hj : j ≤ 39 * (d - 1) / 50) :
    (((d - 1 - j : ℕ) : ℝ) *
      (1 - ((1 : ℝ) / 2 - Real.logb (q : ℝ) (352 * Real.exp 1)))) ≤
        (239 : ℝ) * (d : ℝ) / 250 - (j : ℝ) := by
  have hlog := official_logb_le_twentieth hq
  have hr : ((d - 1 - j : ℕ) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (show d - 1 - j ≤ d by omega)
  have hmult := mul_le_mul_of_nonneg_left hlog
    (Nat.cast_nonneg (α := ℝ) (d - 1 - j))
  have hjBound : 50 * j ≤ 39 * (d - 1) := by omega
  have hjNat : j ≤ d - 1 := by omega
  have hjR : (50 : ℝ) * (j : ℝ) ≤ 39 * ((d : ℝ) - 1) := by
    have h := (show (50 : ℝ) * (j : ℝ) ≤ 39 * ((d - 1 : ℕ) : ℝ) by exact_mod_cast hjBound)
    rwa [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h
  have hrEq : ((d - 1 - j : ℕ) : ℝ) = (d : ℝ) - 1 - (j : ℝ) := by
    rw [Nat.cast_sub hjNat, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hmid : (((d - 1 - j : ℕ) : ℝ) * ((1 : ℝ) / 2 + Real.logb (q : ℝ) (352 * Real.exp 1))) ≤
      ((d - 1 - j : ℕ) : ℝ) / 2 + (d : ℝ) / 20 := by
    nlinarith
  rw [hrEq] at hmid
  nlinarith

set_option maxRecDepth 4096 in
theorem fineShort_of_original_positive (hAP : OriginalPositiveDegreeAP) : FineShort := by
  intro F _ _ q hodd hq
  obtain ⟨B, hB, hAPF⟩ := hAP F hodd hq
  refine ⟨B, hB, ?_⟩
  intro d hd N _hN n K j hj1 hjK C hC hcop hsq
  have hjK' : j ≤ 39 * n / 50 := hjK
  have hjL : j ≤ 5 * n / 6 := by omega
  have hmain := hAPF n j hj1 hjL C N hC hcop hsq
  have hqR : (10 : ℝ) ^ (200 : ℕ) < (q : ℝ) := by
    exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) :=
    le_trans (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)) hqR.le
  have hExp : (((n - j : ℕ) : ℝ) *
      (1 - ((1 : ℝ) / 2 - Real.logb (q : ℝ) (352 * Real.exp 1)))) ≤
      (239 : ℝ) * (d : ℝ) / 250 - (j : ℝ) :=
    official_exponent_le_fineShort hq hd hjK
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (show 1 ≤ d by omega)
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  calc
    _ ≤ B * (q : ℝ) ^ (((n - j : ℕ) : ℝ) *
        (1 - ((1 : ℝ) / 2 - Real.logb (q : ℝ) (352 * Real.exp 1)))) := hmain
    _ ≤ B * (q : ℝ) ^ ((239 : ℝ) * (d : ℝ) / 250 - (j : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hExp) hB.le
    _ = B * 1 * (q : ℝ) ^ ((239 : ℝ) * (d : ℝ) / 250 - (j : ℝ)) := by ring
    _ ≤ B * (d : ℝ) ^ 2 * (q : ℝ) ^ ((239 : ℝ) * (d : ℝ) / 250 - (j : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 hB.le) (by positivity)

set_option maxRecDepth 4096 in
theorem target_of_original_positive_and_fineLong (hAP : OriginalPositiveDegreeAP)
    (hFineLong : FineLong) : PolynomialGoldbach.Target :=
  target_of_tail_and_long_lane (fineShort_of_original_positive hAP) hFineLong

end AstraSOfficialFineShort





end
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSOfficialPositiveAdapter
section
section
noncomputable section
open Polynomial PolynomialGoldbach PolynomialGoldbach.Balance
open scoped Classical
noncomputable local instance (pg : Prop) : Decidable pg := Classical.propDecidable pg
noncomputable local instance (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg


namespace AstraSOfficialFineShort

variable {F : Type} [Field F] [Fintype F]


set_option maxRecDepth 4096 in
def officialLow (j : ℕ) (c : Fin j → F) : Polynomial F :=
  ∑ i : Fin j, monomial i.val (c i)

set_option maxRecDepth 4096 in
def officialMon (n : ℕ) (c : Fin n → F) : Polynomial F :=
  X ^ n + officialLow n c

set_option maxRecDepth 4096 in
noncomputable def officialWeight (f : Polynomial F) : ℝ := by
  classical
  exact if h : ∃ (p : Polynomial F) (k : ℕ),
      p.Monic ∧ Irreducible p ∧ 0 < k ∧ f = p ^ k then
    ((Classical.choose h).natDegree : ℝ) else 0

set_option maxRecDepth 4096 in
def officialPhi (j : ℕ) (g : Polynomial F) : ℝ :=
  ((Finset.univ : Finset (Fin j → F)).filter
    (fun c => IsCoprime (officialLow j c) g)).card


set_option maxRecDepth 4096 in
def OfficialPositiveDegreeAP : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], let q : ℝ := Fintype.card K
  Odd (Fintype.card K) → 10 ^ 200 < Fintype.card K →
    ∃ B : ℝ, 0 < B ∧
      ∀ (n j : ℕ) (g a : Polynomial K), 1 ≤ j → j ≤ 5 * n / 6 →
        g.Monic → g.natDegree = j → Squarefree g → IsCoprime a g →
        |(∑ c : Fin n → K, if g ∣ officialMon n c - a then
            officialWeight (officialMon n c) else 0) -
          q ^ n / officialPhi j g| ≤
          B * q ^ (((n - j : ℕ) : ℝ) *
            (1 - ((1 : ℝ) / 2 - Real.logb q (352 * Real.exp 1))))

omit [Fintype F] in
set_option maxRecDepth 4096 in
lemma officialLow_injective (j : ℕ) : Function.Injective (officialLow (F := F) j) :=
  Subtype.val_injective.comp (degreeLTEquiv F j).symm.injective

omit [Fintype F] in
set_option maxRecDepth 4096 in
lemma officialMon_injective (n : ℕ) : Function.Injective (officialMon (F := F) n) :=
  fun _ _ h => officialLow_injective n (add_left_cancel h)

omit [Fintype F] in
set_option maxRecDepth 4096 in
lemma officialWeight_eq (f : Polynomial F) : officialWeight f = weight f := by
  rfl

set_option maxRecDepth 4096 in
lemma official_sum_eq_original (n : ℕ) (C a : Polynomial F) :
    (∑ c : Fin n → F, if C ∣ officialMon n c - a then
        officialWeight (officialMon n c) else 0) =
      ∑ f ∈ (monics F n).filter (fun f => C ∣ a - f), weight f := by
  classical
  change (∑ c : Fin n → F, if C ∣ officialMon n c - a then
        officialWeight (officialMon n c) else 0) =
    ∑ f ∈ ((Finset.univ : Finset (Fin n → F)).image (officialMon n)).filter
      (fun f => C ∣ a - f), weight f
  rw [Finset.sum_filter, Finset.sum_image (officialMon_injective n).injOn]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hdiv : C ∣ officialMon n c - a ↔ C ∣ a - officialMon n c := by
    constructor <;> intro h
    · simpa only [neg_sub] using dvd_neg.mpr h
    · simpa only [neg_sub] using dvd_neg.mpr h
  simp only [officialWeight_eq, hdiv]


set_option maxRecDepth 4096 in
def coprimeRepresentativesEquivUnits {C : Polynomial F} (hCm : C.Monic) :
    {r // r ∈ (polyDegLt F C.natDegree).filter (fun r => IsCoprime r C)} ≃
      (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ := by
  classical
  let Q := F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))
  let S := (polyDegLt F C.natDegree).filter (fun r => IsCoprime r C)
  let e := polyQuotEquivPolyDegLt hCm
  let mk := Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F)))
  have hu (r : S) : IsUnit (mk r.1) :=
    isUnit_quotient_mk_iff_isCoprime.mpr (Finset.mem_filter.mp r.2).2
  have hc (u : Qˣ) : IsCoprime (e (u : Q)).1 C := by
    apply isUnit_quotient_mk_iff_isCoprime.mp
    have hq : mk (e (u : Q)).1 = (u : Q) := e.symm_apply_apply (u : Q)
    change IsUnit (mk (e (u : Q)).1)
    rw [hq]
    exact u.isUnit
  let toU : S → Qˣ := fun r => (hu r).unit
  let fromU : Qˣ → S := fun u =>
    ⟨(e (u : Q)).1, Finset.mem_filter.mpr ⟨(e (u : Q)).2, hc u⟩⟩
  refine ⟨toU, fromU, ?_, ?_⟩
  · intro r
    apply Subtype.ext
    change (e ((hu r).unit : Q)).1 = r.1
    rw [(hu r).unit_spec]
    exact congrArg Subtype.val
      (e.apply_symm_apply ⟨r.1, (Finset.mem_filter.mp r.2).1⟩)
  · intro u
    apply Units.ext
    change ((hu (fromU u)).unit : Q) = (u : Q)
    rw [(hu (fromU u)).unit_spec]
    exact e.symm_apply_apply (u : Q)

set_option maxRecDepth 4096 in
lemma officialPhi_eq_polyPhi {j : ℕ} {C : Polynomial F}
    (hCm : C.Monic) (hdeg : C.natDegree = j) (hsq : Squarefree C) :
    officialPhi j C = polyPhi C := by
  classical
  have himg : polyDegLt F j = (Finset.univ : Finset (Fin j → F)).image (officialLow j) := rfl
  have hcard :
      ((Finset.univ : Finset (Fin j → F)).filter
        (fun c => IsCoprime (officialLow j c) C)).card =
      ((polyDegLt F j).filter (fun r => IsCoprime r C)).card := by
    rw [himg, Finset.filter_image, Finset.card_image_of_injective _ (officialLow_injective j)]
  unfold officialPhi
  rw [hcard, ← hdeg]
  let S := (polyDegLt F C.natDegree).filter (fun r => IsCoprime r C)
  have he := Nat.card_congr (coprimeRepresentativesEquivUnits hCm)
  change Nat.card {r // r ∈ S} = Nat.card (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ at he
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at he
  calc
    _ = (Nat.card (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ : ℝ) := by
      exact_mod_cast he
    _ = _ := card_units_polyQuot_eq_polyPhi hCm hsq

set_option maxRecDepth 4096 in
theorem original_positive_of_official (hAP : OfficialPositiveDegreeAP) :
    OriginalPositiveDegreeAP := by
  intro K _ _ q hodd hq
  obtain ⟨B,hB,hBF⟩ := hAP K hodd hq
  refine ⟨B,hB,?_⟩
  intro n j hj1 hjL C a hC hcop hsq
  obtain ⟨hCm, hdeg⟩ := (mem_monics C j).mp hC
  have hmain := hBF n j C a hj1 hjL hCm hdeg hsq hcop.symm
  rw [official_sum_eq_original, officialPhi_eq_polyPhi hCm hdeg hsq] at hmain
  exact hmain

set_option maxRecDepth 4096 in
theorem fineShort_of_official (hAP : OfficialPositiveDegreeAP) : FineShort :=
  fineShort_of_original_positive (original_positive_of_official hAP)

set_option maxRecDepth 4096 in
theorem target_of_official_and_fineLong (hAP : OfficialPositiveDegreeAP)
    (hFineLong : FineLong) : PolynomialGoldbach.Target :=
  target_of_tail_and_long_lane (fineShort_of_official hAP) hFineLong

end AstraSOfficialFineShort








end
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPelletCount
section
section
open Polynomial PolynomialGoldbach AstraOdd
open scoped Classical
namespace AstraPellet
noncomputable section

variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L : ℕ)
     (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)

set_option maxHeartbeats 900000 in
def f (w : k[X]) (i : Fin s) := a i * w + b i
set_option maxHeartbeats 900000 in
def eps (n : ℕ) : k := (-1 : k) ^ (n * (n - 1) / 2)
set_option maxHeartbeats 900000 in
def sign (b : Fin s → k[X]) : ℝ :=
  ∏ i, (-1 : ℝ)^(b i).natDegree * (quadraticChar k (eps (b i).natDegree) : ℝ)
set_option maxHeartbeats 900000 in
def good (w : k[X]) : Prop :=
  IsCoprime (f a b w ⟨0,hs⟩) D ∧ ∀ i, Squarefree (f a b w i)
set_option maxHeartbeats 900000 in
def U : Finset (Fin L → k) := Finset.univ.filter fun w => good a b D hs (vv w)
set_option maxHeartbeats 900000 in
def muSum : ℝ :=
  ∑ w ∈ polyDegLt k L, if IsCoprime (f a b w ⟨0,hs⟩) D then ∏ i, polyMu (f a b w i) else 0
set_option maxHeartbeats 900000 in
abbrev Points (δ : (Fin L → k) → k) :=
  Σ w : ↥(U L a b D hs), {z : k // z ^ 2 = δ w.val}

set_option maxHeartbeats 900000 in
theorem sign_abs : |sign b| = 1 := by
  unfold sign
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  have hn : (eps (k:=k) (b i).natDegree) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rcases quadraticChar_dichotomy hn with h|h <;> simp [abs_pow,h]

set_option maxHeartbeats 900000 in
theorem fieldCount (ho : Odd (Fintype.card k)) (δ : (Fin L → k) → k) :
    (Nat.card (Points L a b D hs δ) : ℝ) - (U L a b D hs).card =
      ∑ w ∈ U L a b D hs, (quadraticChar k (δ w) : ℝ) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  have h (x : k) : (Fintype.card {z : k // z^2 = x} : ℝ) = (quadraticChar k x : ℝ) + 1 := by
    have e := quadraticChar_card_sqrts (ringChar_ne_two_of_odd_card ho) x
    rw [Set.toFinset_card] at e
    exact_mod_cast e
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
      nsmul_eq_mul,mul_one,add_sub_cancel_right]
  exact Finset.sum_attach _ (fun w => (quadraticChar k (δ w) : ℝ))

set_option maxHeartbeats 900000 in
lemma vvmem (w : Fin L → k) : vv w ∈ polyDegLt k L :=
  Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩

set_option maxHeartbeats 900000 in
theorem monicF (hb : ∀ i, (b i).Monic)
    (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (w : Fin L → k) (i : Fin s) :
    (f a b (vv w) i).Monic ∧ (f a b (vv w) i).natDegree = (b i).natDegree := by
  unfold f
  rcases hd i with h|h
  · simpa [h] using hb i
  · exact ⟨(monic_affine_iff h (vvmem L w)).mpr (hb i),natDegree_affine_eq h (vvmem L w)⟩

set_option maxHeartbeats 900000 in
theorem monicCount (ho : Odd (Fintype.card k)) (hb : ∀ i, (b i).Monic)
    (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (δ : (Fin L → k) → k)
    (hδ : ∀ w, δ w = ∏ i, eps (b i).natDegree * (f a b (vv w) i).discr) :
    muSum L a b D hs = sign b *
      ((Nat.card (Points L a b D hs δ) : ℝ) - (U L a b D hs).card) := by
  rw [fieldCount L a b D hs ho,Finset.mul_sum,muSum,polyDegLt,Finset.sum_image]
  · rw [U, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    change (if IsCoprime (f a b (vv w) ⟨0,hs⟩) D then ∏ i, polyMu (f a b (vv w) i) else 0) = _
    by_cases hc : IsCoprime (f a b (vv w) ⟨0,hs⟩) D
    · rw [ite_eq_left hc]
      by_cases hsq : ∀ i, Squarefree (f a b (vv w) i)
      · rw [ite_eq_left (show good a b D hs (vv w) from ⟨hc,hsq⟩), hδ, map_prod, Int.cast_prod,
           sign, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        obtain ⟨hm,he⟩ := monicF L a b hb hd w i
        have hn : (eps (k:=k) (b i).natDegree) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
        rw [polyMu_eq_pellet ho hm, he, map_mul, Int.cast_mul]
        rcases quadraticChar_dichotomy hn with h|h <;> simp [h]
      · rw [ite_eq_right (show ¬ good a b D hs (vv w) from fun h => hsq h.2)]
        obtain ⟨i,hi⟩ := not_forall.mp hsq
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right fun h => hi h.2)
    · rw [ite_eq_right hc,ite_eq_right (show ¬ good a b D hs (vv w) from fun h => hc h.1)]
  · intro w _ v _ h
    funext i
    exact (vvc w i).symm.trans ((congrArg (fun p : k[X] => p.coeff i) h).trans (vvc v i))

set_option maxHeartbeats 900000 in
theorem nonmonic_zero (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hn : ¬ ∀ i, (b i).Monic) : muSum L a b D hs = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hn
  apply Finset.sum_eq_zero
  intro w hw
  split
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply polyMu_eq_zero_of_not_monic
    unfold f
    rcases hd i with h|h
    · simpa [h]
    · exact fun e => hi ((monic_affine_iff h hw).mp e)
  · rfl


end
end AstraPellet

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPelletDisc
section
section
open Polynomial PolynomialGoldbach AstraOdd AstraK2 AstraGWX AstraHermite
open scoped Classical
namespace AstraPellet
noncomputable section

variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
     (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)

set_option maxHeartbeats 1500000 in
def delta (w : Fin L → k) : k := AstraIncZero.slice L r (MvPolynomial.eval w) (disc L r a b)

omit [Fintype k] in
set_option maxHeartbeats 1500000 in
lemma evalF (w : Fin L → k) (i : Fin s) :
    (GouGWXOnePointRealJ.FpolyBase L a b i).map (MvPolynomial.eval w) = f a b (vv w) i := by
  have hc : (MvPolynomial.eval w).comp MvPolynomial.C = RingHom.id k := by ext; simp
  simp [GouGWXOnePointRealJ.FpolyBase,GouGWXOnePointRealJ.WpolyBase,Polynomial.map_map,
    Polynomial.map_sum,hc,vv,f]

set_option maxHeartbeats 1500000 in
theorem delta_eq (hb : ∀ i, (b i).Monic)
    (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree) (w : Fin L → k) :
    delta L r a b w = ∏ i, eps (b i).natDegree * (f a b (vv w) i).discr := by
  rw [delta,disc,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  let e := AstraIncZero.slice L r (MvPolynomial.eval w)
  have Hm : (mon L r a b i).Monic :=
    AstraIncJ.monic_scale_FpolyBase (L,r) a b i (hb i).ne_zero (hd i)
  have Em : (mon L r a b i).map e = f a b (vv w) i := by
    unfold mon e
    rw [(hb i).leadingCoeff,inv_one,map_one,map_one,one_mul,AstraIncZero.sliceF,evalF]
  have Eg : (AstraIncJ.GpolyBase (L,r) a b i).map e = (f a b (vv w) i).derivative := by
    rw [AstraIncZero.sliceG,evalF]
  obtain ⟨hm,he⟩ := monicF L a b hb hd w i
  have hn : (f a b (vv w) i).derivative.natDegree ≤ (AstraIncJ.GpolyBase (L,r) a b i).natDegree := by rw [← Eg]; exact natDegree_map_le
  unfold fac
  dsimp only
  rw [← resultant_map_map, ← Hm.natDegree_map e, Em, Eg]
  conv_lhs => arg 4; rw [← Nat.add_sub_of_le hn]
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl,hm.coeff_natDegree,one_pow,one_mul,
      ← hm.resultant_derivative_degree_bounds,hm.resultant_deriv,he]
  rfl

set_option maxHeartbeats 1500000 in
theorem delta_count (ho : Odd (Fintype.card k))
    (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree) :
    muSum L a b D hs =
      if ∀ i, (b i).Monic then sign b *
        ((Nat.card (Points L a b D hs (delta L r a b)) : ℝ) - (U L a b D hs).card)
      else 0 := by
  split
  · rename_i hm
    exact monicCount L a b D hs ho hm hd _ (delta_eq L r a b hm hd)
  · exact nonmonic_zero L a b D hs hd ‹_›

end
end AstraPellet

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPelletOpen
section
section
open Polynomial PolynomialGoldbach AstraOdd AstraK2 AstraGWX AstraHermite
open CategoryTheory AlgebraicGeometry
open scoped Classical
namespace AstraPellet
noncomputable section

variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
     (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
     (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
     (hD : D ≠ 0)





set_option maxHeartbeats 1600000 in
theorem memO (w : Fin L → k) (p : sp k) :
    sm (MvPolynomial.eval w) p ∈ ((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD)) ↔ w ∈ ((U L a b D hs)) := by
  let K := AlgebraicClosure k
  let e := algebraMap k K
  let y := e.comp (MvPolynomial.eval w)
  let p' := IsLocalRing.closedPoint K
  have E : sm y p' = sm (MvPolynomial.eval w) p := by
    rw [sm_comp]
    exact congrArg (sm (MvPolynomial.eval w)) (Subsingleton.elim (sm e p') p)
  have E' : y.comp MvPolynomial.C = e := by ext; simp [y]
  have H (i : Fin s) :
      (GouGWXOnePointRealJ.FpolyBase L a b i).map y = (f a b (vv w) i).map e := by
    rw [← evalF,Polynomial.map_map]
  rw [← E,sm,memU L r a b D hs hb hd hD y p',Finset.eq_empty_iff_forall_notMem,U,Finset.mem_filter,
      and_iff_right (Finset.mem_univ _)]
  simp only [GouGWXOnePointRealJ.mem_badRootsFinset L a b D hs y hb hd hD,
    GouGWXOnePointRealJ.IsBadRoot,E',H,derivative_map,e,eval_map_algebraMap,good,
    ← PerfectField.separable_iff_squarefree,separable_def,
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k:=k) K]
  constructor
  · intro h
    refine ⟨fun z => ?_,fun i z => ?_⟩
    · by_contra! q
      exact h z (Or.inr ⟨q.2,q.1⟩)
    · by_contra! q
      exact h z (Or.inl ⟨i,q.1,q.2⟩)
  · rintro ⟨h,h'⟩ z (⟨i,h₁,h₂⟩|⟨h₁,h₂⟩)
    · exact (h' i z).elim (· h₁) (· h₂)
    · exact (h z).elim (· h₂) (· h₁)

set_option maxHeartbeats 1600000 in
lemma lands (w : ↥((U L a b D hs))) :
    Set.range (sm (MvPolynomial.eval w.val)).base ⊆ Set.range (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)).base := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨p,rfl⟩
  exact (memO L r a b D hs hb hd hD w.val p).mpr w.property

set_option maxHeartbeats 1600000 in
def uPt (w : ↥((U L a b D hs))) : RP (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ aC k (Fin L))) :=
  ⟨IsOpenImmersion.lift ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι) (sm (MvPolynomial.eval w.val)) (lands L r a b D hs hb hd hD w),by
    rw [← Category.assoc,IsOpenImmersion.lift_fac]
    change sm (MvPolynomial.eval w.val) ≫ sm MvPolynomial.C = _
    rw [← sm_comp, show (MvPolynomial.eval w.val).comp MvPolynomial.C = RingHom.id k from by ext; simp]
    exact Spec.map_id _⟩
set_option maxHeartbeats 1600000 in
lemma uPt_eq (w : ↥((U L a b D hs))) :
    (uPt L r a b D hs hb hd hD w).val ≫ ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι) = sm (MvPolynomial.eval w.val) :=
  IsOpenImmersion.lift_fac _ _ _

set_option maxHeartbeats 1600000 in
def baseEquiv : ↥((U L a b D hs)) ≃ RP (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ aC k (Fin L))) := by
  refine Equiv.ofBijective (uPt L r a b D hs hb hd hD) ⟨?_,?_⟩
  · intro w v h
    have e := congrArg (fun y : RP (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ aC k (Fin L))) => y.val ≫ ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) h
    rw [uPt_eq,uPt_eq] at e
    apply Subtype.ext
    funext i
    simpa using DFunLike.congr_fun (AstraK2.inj e) (MvPolynomial.X i)
  · intro u
    let y := ev (u.val ≫ ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι))
    let w := fun i : Fin L => y (MvPolynomial.X i)
    have e : y.comp MvPolynomial.C = RingHom.id k := by
      apply AstraK2.inj
      rw [sm_comp, sm_ev, Category.assoc]
      exact u.property.trans (Spec.map_id _).symm
    have h : MvPolynomial.eval w = y := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [MvPolynomial.eval_C]
        exact (DFunLike.congr_fun e c).symm
      · intro i
        exact MvPolynomial.eval_X _
    have E : sm (MvPolynomial.eval w) = u.val ≫ ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι) := by rw [h,sm_ev]
    have hw : w ∈ ((U L a b D hs)) := by
      rw [← memO L r a b D hs hb hd hD w (IsLocalRing.closedPoint k), E]
      exact (u.val (IsLocalRing.closedPoint k)).property
    refine ⟨⟨w,hw⟩,Subtype.ext ((cancel_mono ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)).mp ?_)⟩
    exact (uPt_eq L r a b D hs hb hd hD _).trans E

end
end AstraPellet

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPelletR7
section
section
open Polynomial PolynomialGoldbach
open scoped Classical
namespace AstraPellet
noncomputable section




set_option maxHeartbeats 1000000 in
theorem coprimeTransfer {F : Type} [Field F]
    {a₁ b₁ a₂ b₂ D : Polynomial F}
    (hdet : a₁ * b₂ - a₂ * b₁ = D) (hcop : IsCoprime (a₁ * a₂) D) (w : Polynomial F) :
    IsCoprime (a₁ * w + b₁) D ↔ IsCoprime (a₂ * w + b₂) D := by
  have ha₁ : IsCoprime a₁ D := hcop.of_mul_left_left
  have ha₂ : IsCoprime a₂ D := hcop.of_mul_left_right
  have hid : a₁ * (a₂ * w + b₂) - a₂ * (a₁ * w + b₁) = D := by
    linear_combination hdet
  constructor
  · intro h1
    obtain ⟨u, v, huv⟩ := ha₂.mul_left h1
    have h3 : IsCoprime (a₁ * (a₂ * w + b₂)) D := ⟨u, v - u, by linear_combination huv + u * hid⟩
    exact h3.of_mul_left_right
  · intro h2
    obtain ⟨u, v, huv⟩ := ha₁.mul_left h2
    have h3 : IsCoprime (a₂ * (a₁ * w + b₁)) D := ⟨u, v + u, by linear_combination huv - u * hid⟩
    exact h3.of_mul_left_right
variable {k : Type} [Field k] [Fintype k] (L : ℕ) (D : k[X])
set_option maxHeartbeats 1000000 in
theorem one (a b : Fin 1 → k[X]) :
    (∑ w ∈ polyDegLt k L,
      if IsCoprime (a 0 * w + b 0) D then polyMu (a 0 * w + b 0) else 0) =
    muSum L a b D (le_refl 1) := by
  unfold muSum
  simp only [Fin.prod_univ_one, f]
  rfl
set_option maxHeartbeats 1000000 in
theorem two (a b : Fin 2 → k[X]) (hdet : a 0 * b 1 - a 1 * b 0 = D)
    (hcop : IsCoprime (a 0 * a 1) D) :
    (∑ w ∈ polyDegLt k L,
      if IsCoprime (a 0 * w + b 0) D ∧ IsCoprime (a 1 * w + b 1) D then
        polyMu (a 0 * w + b 0) * polyMu (a 1 * w + b 1) else 0) =
    muSum L a b D (by decide) := by
  unfold muSum
  apply Finset.sum_congr rfl
  intro w _
  simp only [Fin.prod_univ_two, f, ← coprimeTransfer hdet hcop w, and_self]
  rfl


end
end AstraPellet

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPelletScheme
section
section
open Polynomial PolynomialGoldbach AstraOdd AstraK2 AstraGWX AstraHermite
open CategoryTheory AlgebraicGeometry
open scoped Classical
namespace AstraPellet
noncomputable section

variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
     (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
     (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
     (hD : D ≠ 0)







set_option maxHeartbeats 1600000 in
lemma overEval (w : ↥((U L a b D hs))) :
    ev ((baseEquiv L r a b D hs hb hd hD w).val ≫ (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ zeroMap k L r))) (disc L r a b) =
      delta L r a b w := by
  change ev ((uPt L r a b D hs hb hd hD w).val ≫ (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ zeroMap k L r))) _ = _
  rw [← Category.assoc,uPt_eq]
  have he : ev (sm (MvPolynomial.eval w.val) ≫ zeroMap k L r) =
      AstraIncZero.slice L r (MvPolynomial.eval w.val) := by
    unfold sm zeroMap ev
    rw [← Spec.map_comp]
    erw [Scheme.Spec.preimage_map]
    apply MvPolynomial.ringHom_ext <;> intro i
    · simp [AstraIncZero.slice]
    · cases i <;> simp [AstraIncZero.slice]
  rw [he]
  rfl

set_option maxHeartbeats 1600000 in
def totalEquiv : Points L a b D hs (delta L r a b) ≃ RP ((π (disc L r a b) (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ zeroMap k L r)) ≫ (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ aC k (Fin L))))) := by
  refine Equiv.trans ?_ (coverEquiv (disc L r a b) (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ zeroMap k L r)) (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ aC k (Fin L)))).symm
  refine Equiv.sigmaCongr (baseEquiv L r a b D hs hb hd hD) ?_
  intro w
  rw [overEval]

set_option maxHeartbeats 1600000 in
def deviation : ℝ :=
    (Nat.card (RP ((π (disc L r a b) (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ zeroMap k L r)) ≫ (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ aC k (Fin L)))))) : ℝ) - (Nat.card (RP (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ aC k (Fin L)))) : ℝ)

set_option maxHeartbeats 1600000 in
theorem schemeCount (ho : Odd (Fintype.card k)) :
    muSum L a b D hs = if ∀ i, (b i).Monic then sign b * deviation L r a b D hs hb hd hD
      else 0 := by
  have h₁ : Nat.card (RP (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ aC k (Fin L)))) = (U L a b D hs).card := by
    rw [← Nat.card_congr (baseEquiv L r a b D hs hb hd hD), Nat.card_eq_fintype_card,
      Fintype.card_coe]
  rw [deviation, h₁, ← Nat.card_congr (totalEquiv L r a b D hs hb hd hD)]
  exact delta_count L r a b D hs ho hd

set_option maxHeartbeats 1600000 in
theorem abs_schemeCount (ho : Odd (Fintype.card k)) :
    |muSum L a b D hs| ≤ |deviation L r a b D hs hb hd hD| := by
  rw [schemeCount L r a b D hs hb hd hD ho]
  split
  · rw [abs_mul,sign_abs,one_mul]
  · rw [abs_zero]; exact abs_nonneg _


end
end AstraPellet

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPelletGeoSum
section
section
open Polynomial PolynomialGoldbach AstraOdd AstraK2 AstraGWX AstraHermite
open CategoryTheory AlgebraicGeometry
open scoped Classical
namespace AstraPellet
noncomputable section

variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
     (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
     (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
     (hD : D ≠ 0)






set_option maxHeartbeats 1600000 in
def geoSum (C : Type) [CommRing C] : C :=
  letI := Fintype.ofEquiv _ (baseEquiv L r a b D hs hb hd hD)
  ∑ y : RP (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ aC k (Fin L))), localDiff (disc L r a b) (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ zeroMap k L r)) y.val C

set_option maxHeartbeats 1600000 in
theorem geoSum_is_deviation :
    geoSum L r a b D hs hb hd hD ℝ = deviation L r a b D hs hb hd hD := by
  letI := Fintype.ofEquiv _ (baseEquiv L r a b D hs hb hd hD)
  exact signed_trace (disc L r a b) (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ zeroMap k L r)) ℝ (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ aC k (Fin L)))

set_option maxHeartbeats 1600000 in
theorem muSum_eq_geometric_trace (ho : Odd (Fintype.card k)) :
    muSum L a b D hs = if ∀ i, (b i).Monic
    then sign b * geoSum L r a b D hs hb hd hD ℝ else 0 := by
  rw [geoSum_is_deviation];exact schemeCount L r a b D hs hb hd hD ho


end
end AstraPellet

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPelletPointCount
section
section
open Polynomial PolynomialGoldbach AstraOdd AstraK2 AstraGWX AstraHermite
open CategoryTheory AlgebraicGeometry
open scoped Classical
namespace AstraPellet
noncomputable section

variable {k : Type} [Field k] [Fintype k]
set_option maxHeartbeats 1600000 in
theorem pcGeo {T : Scheme} (f : T ⟶ sp k) :
    f.pointCount 1 = Nat.card (RP f) := by
  obtain ⟨e⟩ := Module.nonempty_algEquiv_iff_finrank_eq_one.mpr
    (FiniteField.finrank_galoisExtension k 1 (by decide))
  refine (f.nat_card_fieldPoints_congr e.symm).trans ?_
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  change x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k k)) ↔ x ≫ f = 𝟙 _
  rw [show CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) from rfl, Spec.map_id]
variable  {s : ℕ} (L r : ℕ)
     (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
     (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
     (hD : D ≠ 0)









set_option maxHeartbeats 1600000 in
theorem geoSum_is_pointCount (C : Type) [CommRing C] :
    geoSum L r a b D hs hb hd hD C = ((((π (disc L r a b) (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ zeroMap k L r)) ≫ (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ aC k (Fin L)))))).pointCount 1 : C) - (((((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ aC k (Fin L)))).pointCount 1 : C) := by
  letI := Fintype.ofEquiv _ (baseEquiv L r a b D hs hb hd hD)
  rw [pcGeo,pcGeo]
  exact signed_trace (disc L r a b) (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ zeroMap k L r)) C (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ aC k (Fin L)))

end
end AstraPellet


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFineLongSmall
section
section
namespace PolynomialGoldbach.Balance
open Polynomial PolynomialGoldbach
noncomputable section
open scoped Classical

set_option maxHeartbeats 1800000 in
def FineLongLarge : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ (d j k : ℕ), 91 ≤ d → 39 * (d-1) / 50 + 1 ≤ j → j ≤ d → k ≤ (d-1)/2 →
  ∀ (N B Q b₁ b₂ : F[X]), N ∈ monics F d → B ∈ monics F (d-j) → Q ∈ monics F k →
    b₁ ∈ monics F j → b₂ ∈ monics F (d-1-k) →
    IsCoprime Q b₁ → IsCoprime Q (-B) → IsCoprime (Q * (-B)) N →
    Q * b₂ - (-B) * b₁ = N →
    let L := j-k-1
    (|∑ w ∈ polyDegLt F L,
        if IsCoprime (Q * w + b₁) N then polyMu (Q * w + b₁) else 0| ≤
      (1:ℝ) * (q : ℝ) ^ ((L:ℝ)-11*(d:ℝ)/250+4)) ∧
    |∑ w ∈ polyDegLt F L,
        if IsCoprime (Q * w + b₁) N ∧ IsCoprime (-B * w + b₂) N then
          polyMu (Q * w + b₁) * polyMu (-B * w + b₂) else 0| ≤
      (1:ℝ) * (q : ℝ) ^ ((L:ℝ)-11*(d:ℝ)/250+4)

set_option maxHeartbeats 1800000 in
theorem fineLong_of_large (h : FineLongLarge) : FineLong := by
  intro F _ _ q ho hq d j k hd hj hj' hk N B Q b₁ b₂ hN hB hQ hb₁ hb₂ h1 h2 h3 hdet L
  by_cases hd91 : 91 ≤ d
  · exact h F ho hq d j k hd91 hj hj' hk N B Q b₁ b₂ hN hB hQ hb₁ hb₂ h1 h2 h3 hdet
  · have hd90 : (d : ℝ) ≤ 90 := by exact_mod_cast (show d ≤ 90 by omega)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have hpow : ((polyDegLt F L).card : ℝ) ≤ (1 : ℝ) * (q : ℝ) ^ ((L : ℝ) - 11 * (d : ℝ) / 250 + 4) := by
      rw [one_mul, card_polyDegLt, Nat.cast_pow, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    constructor
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ w ∈ polyDegLt F L, |if IsCoprime (Q * w + b₁) N then polyMu (Q * w + b₁) else 0|
          ≤ ∑ _w ∈ polyDegLt F L, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro w _
            split_ifs
            · exact abs_polyMu_le_one _
            · simp
        _ = ((polyDegLt F L).card : ℝ) := by simp
        _ ≤ _ := hpow
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ w ∈ polyDegLt F L, |if IsCoprime (Q * w + b₁) N ∧ IsCoprime (-B * w + b₂) N then
              polyMu (Q * w + b₁) * polyMu (-B * w + b₂) else 0|
          ≤ ∑ _w ∈ polyDegLt F L, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro w _
            split_ifs
            · rw [abs_mul]
              exact mul_le_one₀ (abs_polyMu_le_one _) (abs_nonneg _) (abs_polyMu_le_one _)
            · simp
        _ = ((polyDegLt F L).card : ℝ) := by simp
        _ ≤ _ := hpow

set_option maxHeartbeats 1800000 in
theorem target_of_short_and_large_long (s : FineShort) (h : FineLongLarge) :
    PolynomialGoldbach.Target :=
  target_of_tail_and_long_lane s (fineLong_of_large h)

end
end PolynomialGoldbach.Balance

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXCanonical
section
section
open Polynomial PolynomialGoldbach AstraK2 AstraGWX AstraHermite
open CategoryTheory AlgebraicGeometry
open scoped Classical
namespace AstraPellet
noncomputable section

variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
     (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
     (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
     (hD : D ≠ 0)






include hb hd hD in
set_option maxHeartbeats 1600000 in
theorem finitePoints : Finite (RP (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ aC k (Fin L)))) ∧ Finite (RP ((π (disc L r a b) (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ zeroMap k L r)) ≫ (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι)) ≫ aC k (Fin L)))))) :=
  ⟨Finite.of_equiv _ (baseEquiv L r a b D hs hb hd hD),
    Finite.of_equiv _ (totalEquiv L r a b D hs hb hd hD)⟩

set_option maxHeartbeats 1600000 in
theorem abs_monic (ho : Odd (Fintype.card k)) (hm : ∀ i, (b i).Monic) :
    |muSum L a b D hs| = |deviation L r a b D hs hb hd hD| := by
  rw [schemeCount L r a b D hs hb hd hD ho, ite_eq_left hm, abs_mul, sign_abs, one_mul]

set_option maxHeartbeats 1600000 in
theorem onePoint (a b : Fin 1 → k[X]) (hb : ∀ i, b i ≠ 0)
    (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (ho : Odd (Fintype.card k)) :
    (∑ w ∈ polyDegLt k L,
      if IsCoprime (a 0 * w + b 0) D then polyMu (a 0 * w + b 0) else 0) =
      if ∀ i, (b i).Monic then sign b * deviation L r a b D (le_refl 1) hb hd hD
      else 0 := by
  rw [one]
  exact schemeCount L r a b D (le_refl 1) hb hd hD ho

set_option maxHeartbeats 1600000 in
theorem twoPoint (a b : Fin 2 → k[X]) (hb : ∀ i, b i ≠ 0)
    (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (ho : Odd (Fintype.card k)) (hdet : a 0 * b 1 - a 1 * b 0 = D)
    (hcop : IsCoprime (a 0 * a 1) D) :
    (∑ w ∈ polyDegLt k L,
      if IsCoprime (a 0 * w + b 0) D ∧ IsCoprime (a 1 * w + b 1) D then
        polyMu (a 0 * w + b 0) * polyMu (a 1 * w + b 1) else 0) =
      if ∀ i, (b i).Monic then sign b * deviation L r a b D (by decide) hb hd hD
      else 0 := by
  rw [two L D a b hdet hcop]
  exact schemeCount L r a b D (by decide) hb hd hD ho




end
end AstraPellet



namespace AstraLane
open Polynomial AstraPellet
open scoped Classical
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
def TracePacket {F : Type} [Field F] [Fintype F] {s : ℕ}
    (L r : ℕ) (a b : Fin s → F[X]) (N : F[X]) (hs : 1 ≤ s) : Prop :=
  ∀ (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
      (hN : N ≠ 0),
    ∃ β : ℕ, β ≤ (1 + 6 * 5^(L + 2*(2*r-s+N.natDegree))) * 2 ∧
      |deviation L r a b N hs hb hd hN| ≤ (β : ℝ) *
        (Fintype.card F : ℝ)^((L : ℝ) - ((L/2-5 : ℕ) : ℝ) / 2)


end AstraLane
open Polynomial PolynomialGoldbach AstraPellet AstraLane
open scoped Classical
namespace PolynomialGoldbach.Balance
noncomputable section



set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
def BalancedTrace : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ (d j k : ℕ), 91 ≤ d → 39 * (d-1) / 50 + 1 ≤ j → j ≤ d → k ≤ (d-1)/2 →
  ∀ (N B Q b₁ b₂ : F[X]), N ∈ monics F d → B ∈ monics F (d-j) → Q ∈ monics F k →
    b₁ ∈ monics F j → b₂ ∈ monics F (d-1-k) →
    IsCoprime Q b₁ → IsCoprime Q (-B) → IsCoprime (Q * (-B)) N →
    Q * b₂ - (-B) * b₁ = N →
    let L := j-k-1
    TracePacket L j ![Q] ![b₁] N (by decide) ∧
    TracePacket L (d+L) ![Q,-B] ![b₁,b₂] N (by decide)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
theorem of_balanced (g : BalancedTrace) : FineLongLarge := by
  intro F _ _ q ho hq d j k hd hj hj' hk N B Q b₁ b₂ hN hB hQ hb₁ hb₂ hc hpair hn hdet L
  obtain ⟨g₁,g₂⟩ := g F ho hq d j k hd hj hj' hk N B Q b₁ b₂ hN hB hQ hb₁ hb₂ hc hpair hn hdet
  obtain ⟨mN,eN⟩ := (mem_monics _ _).mp hN
  have eQ := ((mem_monics _ _).mp hQ).2
  have eB := ((mem_monics _ _).mp hB).2
  obtain ⟨m₁,e₁⟩ := (mem_monics _ _).mp hb₁
  obtain ⟨m₂,e₂⟩ := (mem_monics _ _).mp hb₂
  have e₁' : Q.natDegree + L ≤ b₁.natDegree := by dsimp [L]; omega
  have e₂' : (-B).natDegree + L ≤ b₂.natDegree := by rw [natDegree_neg]; dsimp [L]; omega
  constructor
  · have hb : ∀ i, ![b₁] i ≠ 0 := by simp [m₁.ne_zero]
    have hdeg : ∀ i, ![Q] i = 0 ∨ (![Q] i).natDegree + L ≤ (![b₁] i).natDegree :=
      by simp [e₁']
    have hm : ∀ i, (![b₁] i).Monic := by simp [m₁]
    obtain ⟨β,hβ,hw⟩ := g₁ hb hdeg mN.ne_zero
    have hit := onePoint L j N mN.ne_zero ![Q] ![b₁] hb hdeg ho
    rw [ite_eq_left hm] at hit
    change |∑ w ∈ polyDegLt F L,
        if IsCoprime (![Q] 0 * w + ![b₁] 0) N then polyMu (![Q] 0 * w + ![b₁] 0) else 0| ≤ _
    rw [hit,abs_mul,sign_abs,one_mul]
    rw [eN] at hβ
    rw [one_mul]
    exact hw.trans (long_exp (s:=1) hq (by omega) hj hk (by omega : j ≤ d + (j-k-1)) hβ)
  · have hb : ∀ i, ![b₁,b₂] i ≠ 0 := by simp [Fin.forall_fin_two,m₁.ne_zero,m₂.ne_zero]
    have hdeg : ∀ i, ![Q,-B] i = 0 ∨ (![Q,-B] i).natDegree + L ≤ (![b₁,b₂] i).natDegree :=
      by simp only [Fin.forall_fin_two]; exact ⟨Or.inr e₁',Or.inr e₂'⟩
    have hm : ∀ i, (![b₁,b₂] i).Monic := by simp [Fin.forall_fin_two,m₁,m₂]
    obtain ⟨β,hβ,hw⟩ := g₂ hb hdeg mN.ne_zero
    have hit := twoPoint L (d+L) N mN.ne_zero ![Q,-B] ![b₁,b₂] hb hdeg ho hdet hn
    rw [ite_eq_left hm] at hit
    change |∑ w ∈ polyDegLt F L,
        if IsCoprime (![Q,-B] 0 * w + ![b₁,b₂] 0) N ∧ IsCoprime (![Q,-B] 1 * w + ![b₁,b₂] 1) N then
          polyMu (![Q,-B] 0 * w + ![b₁,b₂] 0) * polyMu (![Q,-B] 1 * w + ![b₁,b₂] 1) else 0| ≤ _
    rw [hit,abs_mul,sign_abs,one_mul]
    rw [eN] at hβ
    rw [one_mul]
    exact hw.trans (long_exp (s:=2) hq (by omega) hj hk (by omega : d+L ≤ d + (j-k-1)) hβ)


set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
def BalancedGeometry : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ (s : ℕ) (hs : 1 ≤ s), s ≤ 2 → ∀ (a b : Fin s → F[X]) (N : F[X]) (L r : ℕ),
   N.Monic → 91 ≤ N.natDegree → 8 ≤ L → L ≤ N.natDegree → N.natDegree ≤ 4 * L + 5 →
   (∀ i, a i ≠ 0) → (∀ i, (b i).Monic) →
   (∀ i, (b i).natDegree ≤ N.natDegree) →
   (∀ i, (a i).natDegree + L ≤ (b i).natDegree) →
   (∀ i, IsCoprime (a i) (b i)) → IsCoprime (∏ i, a i) N →
   (∀ t, t ≠ ⟨0,hs⟩ → a ⟨0,hs⟩ * b t - a t * b ⟨0,hs⟩ = N) →
   (∑ i, (b i).natDegree) = r →
   TracePacket L r a b N hs

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
theorem trace_of_geometric (g : BalancedGeometry) : BalancedTrace := by
  intro F _ _ q ho hq d j k hd hj hj' hk N B Q b₁ b₂ hN hB hQ hb₁ hb₂ hc _ hn hdet L
  obtain ⟨mN,eN⟩ := (mem_monics _ _).mp hN
  obtain ⟨mQ,eQ⟩ := (mem_monics _ _).mp hQ
  obtain ⟨mB,eB⟩ := (mem_monics _ _).mp hB
  obtain ⟨m₁,e₁⟩ := (mem_monics _ _).mp hb₁
  obtain ⟨m₂,e₂⟩ := (mem_monics _ _).mp hb₂
  have hL : 8 ≤ L := by dsimp [L]; omega
  have e₁' : Q.natDegree + L ≤ b₁.natDegree := by dsimp [L]; omega
  have e₂' : (-B).natDegree + L ≤ b₂.natDegree := by rw [natDegree_neg]; dsimp [L]; omega
  have hc₂ : IsCoprime (-B) b₂ := by
    obtain ⟨u,v,hu⟩ := hn.of_mul_left_right
    exact ⟨u-v*b₁,v*Q,by linear_combination hu + v * hdet⟩
  constructor
  · refine g F ho hq 1 (by decide) (by decide) ![Q] ![b₁] N L j mN (by omega) hL
      (by dsimp [L]; omega) (by dsimp [L]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Fin.forall_fin_one]; exact mQ.ne_zero
    · rw [Fin.forall_fin_one]; exact m₁
    · rw [Fin.forall_fin_one]; exact e₁.le.trans (hj'.trans eN.ge)
    · rw [Fin.forall_fin_one]; exact e₁'
    · rw [Fin.forall_fin_one]; exact hc
    · rw [Fin.prod_univ_one]; exact hn.of_mul_left_left
    · intro t ht; exact (ht (Subsingleton.elim _ _)).elim
    · rw [Fin.sum_univ_one]; exact e₁
  · refine g F ho hq 2 (by decide) (by decide) ![Q,-B] ![b₁,b₂] N L (d+L) mN (by omega) hL
      (by dsimp [L]; omega) (by dsimp [L]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Fin.forall_fin_two]; exact ⟨mQ.ne_zero,neg_ne_zero.mpr mB.ne_zero⟩
    · rw [Fin.forall_fin_two]; exact ⟨m₁,m₂⟩
    · rw [Fin.forall_fin_two]
      exact ⟨(show b₁.natDegree ≤ N.natDegree by omega),(show b₂.natDegree ≤ N.natDegree by omega)⟩
    · rw [Fin.forall_fin_two]; exact ⟨e₁',e₂'⟩
    · rw [Fin.forall_fin_two]; exact ⟨hc,hc₂⟩
    · rw [Fin.prod_univ_two]; exact hn
    · rw [Fin.forall_fin_two]; exact ⟨fun he => (he rfl).elim,fun _ => hdet⟩
    · rw [Fin.sum_univ_two]
      change b₁.natDegree + b₂.natDegree = d + L
      dsimp [L]; omega


end
end PolynomialGoldbach.Balance




end
end
