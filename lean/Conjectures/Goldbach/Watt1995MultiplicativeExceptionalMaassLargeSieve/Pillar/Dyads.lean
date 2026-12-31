import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Short
-- SPDX-License-Identifier: Apache-2.0

/-! ### Exchange -/

/-! Finite descent for the level average. Use height (L/A)^2 / P in the
exchange, with A fixed throughout the induction. The cost of rescaling
to L^2/P cancels the change in the size of each new level interval. -/

noncomputable section
namespace WattMean
open Erdos287.ClassicalDI.IntervalMean

variable {L P U A B T X : ℝ}

def relief (L P : ℝ) (hL : 0 < L) (hP : 0 < P) :=
  intervalSup L (L^2/P) P (by positivity)

lemma height_ge (hP : 1 ≤ P) (h : P ≤ L) : 1 ≤ L^2/P := by
  have hp := one_pos.trans_le hP
  exact (one_le_div hp).mpr (h.trans (le_self_pow₀ (hP.trans h) (by decide : (2:ℕ) ≠ 0)))

lemma change_height (hP : 0 < P) (hU : 0 < U) (h : U ≤ L) (M : ℝ) :
    intervalSup M (L^2/P) P (by have := hU.trans_le h; positivity) ≤
      L/U * intervalSup M (U^2/P) P (by positivity) := by
  have hL := hU.trans_le h
  have h' : U^2/P ≤ L^2/P := by gcongr
  refine (intervalSup_scale_of_le M hP (by positivity) h').trans_eq ?_
  rw [← Real.sqrt_eq_rpow, show L^2/P/(U^2/P) = (L/U)^2 by field_simp,
    Real.sqrt_sq (by positivity)]

lemma fallback (h : Budget X T) (ha : 1 ≤ A) (hp : 1 ≤ P) (hpl : P ≤ L)
    (hlx : L ≤ X) (hl : L ≤ A^2*P) :
    relief L P (one_pos.trans_le (hp.trans hpl)) (one_pos.trans_le hp) ≤
      3*init*A^2*T^4 * L * P := by
  have hL := hp.trans hpl
  have hY := height_ge hp hpl
  have h₁ : P*(L^2/P) ≤ X^2 := by rw [mul_div_cancel₀ _ (by positivity)]; gcongr
  have h₂ : L^2/P ≤ A^2*L := by
    rw [div_le_iff₀ (by positivity),sq L]
    exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ L)).trans_eq (by ring)
  have h₃ : L+P+L^2/P ≤ 3*(A^2*L) := by
    linarith only [le_mul_of_one_le_left (show 0 ≤ L by positivity) (one_le_pow₀ ha (n:=2)),h₂,hpl]
  refine (entry h hL hp hY h₁).trans ?_
  have := init_pos
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ init*T^4*P)).trans_eq (by ring)

lemma new_levels (ha : (2:ℝ)^17 ≤ A) (hp : 1 ≤ P) (hl : A^2*P ≤ L)
    (hL : 0 < L) (i : Fin 18) :
    P ≤ (2:ℝ)^i.val*(P*((L/A)^2/P)/L) ∧ (2:ℝ)^i.val*(P*((L/A)^2/P)/L) ≤ L/A := by
  have ha' : 0 < A := by positivity
  have h₁ : (2:ℝ)^i.val ≤ A :=
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (by omega : i.val ≤ 17)).trans ha
  have h₂ : P*((L/A)^2/P)/L = L/A^2 := by field_simp
  rw [h₂]
  exact ⟨((le_div_iff₀' (by positivity)).mpr hl).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))),
    (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ L/A^2)).trans_eq (by field_simp)⟩

lemma one_new_level (hp : 0 < P) (hu : 0 < U) (hu' : U ≤ L) (h : relief U P hu hp ≤ B*U*P) :
    intervalSup U (L^2/P) P (by have := hu.trans_le hu'; positivity) ≤ B*L*P := by
  have h₁ := hu.trans_le hu'
  refine (change_height hp hu hu' U).trans ?_
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ L/U)).trans_eq (by field_simp)

lemma step (h : Budget X T) (ha : (2:ℝ)^17 ≤ A) (hp : 1 ≤ P) (hpl : P ≤ L)
    (hlx : L ≤ X) (hl : A^2*P ≤ L) (hb : A ≤ B)
    (ih : ∀ U : ℝ, P ≤ U → U ≤ L/A → ∀ hu : 0 < U,
      relief U P hu (one_pos.trans_le hp) ≤ B*U*P) :
    relief L P (one_pos.trans_le (hp.trans hpl)) (one_pos.trans_le hp) ≤
      (1+4*exchangeConstant)*T*B*L*P := by
  have hL := hp.trans hpl
  have hp' := one_pos.trans_le hp
  have hL' := one_pos.trans_le hL
  have ha₁ : 1 ≤ A := (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))).trans ha
  have ha' := one_pos.trans_le ha₁
  have hl' : P ≤ L/A :=
    (le_div_iff₀' ha').mpr ((mul_le_mul_of_nonneg_right (le_self_pow₀ ha₁
      (by decide : (2:ℕ) ≠ 0)) hp'.le).trans hl)
  have hli := div_le_self hL'.le ha₁
  let Y := (L/A)^2/P
  have hy : 1 ≤ Y := height_ge hp hl'
  have hy' := one_pos.trans_le hy
  have hY : Y ≤ X^2 := (div_le_self (sq_nonneg _) hp).trans
    (pow_le_pow_left₀ (by positivity) (hli.trans hlx) 2)
  have hx : exchangeIntervalSup (P*Y/L) Y P hy' ≤ B*(L/A)*P := by
    apply exchangeIntervalSup_le
    intro i
    obtain ⟨h₁,h₂⟩ := new_levels ha hp hl hL' i
    exact one_new_level hp' (hp'.trans_le h₁) h₂ (ih _ h₁ h₂ (hp'.trans_le h₁))
  have hpay : (L+P+P*Y/L)*P ≤ 3*(L*P) := by
    have hm : P*Y/L ≤ L := by
      unfold Y
      rw [mul_div_cancel₀ _ hp'.ne',div_le_iff₀ hL',←sq]
      exact pow_le_pow_left₀ (by positivity) hli 2
    linarith only [mul_le_mul_of_nonneg_right hm hp'.le,mul_le_mul_of_nonneg_right hpl hp'.le]
  have h₀ := exchangeConstant_pos
  have h₁ := h.pos
  have h₂ := ha'.trans_le hb
  have he : relief L P hL' hp' ≤ A*intervalSup L Y P hy' := by
    refine (change_height hp' (by positivity) hli L).trans_eq ?_
    rw [show L/(L/A) = A by field_simp]
  have h₃ := Real.log_nonneg (show 1 ≤ 2*Y by linarith)
  have h₄ : 0 ≤ exchangeIntervalSup (P*Y/L) Y P hy' := exchangeIntervalSup_nonneg ..
  refine (he.trans (mul_le_mul_of_nonneg_left (interval_once_exchange hL hp hy) ha'.le)).trans ?_
  calc
    _ ≤ A*(exchangeConstant*T*(3*(L*P)+B*(L/A)*P)) := by
      have := h.log_Y hy hY
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left this h₀.le) (add_le_add hpay hx) (by positivity) (by positivity)) ha'.le
    _ = exchangeConstant*T*(3*A+B)*L*P := by field_simp
    _ ≤ exchangeConstant*T*(4*B)*L*P := by gcongr; linarith
    _ ≤ _ := by
      linarith only [show 0 ≤ T*B*L*P by positivity]

def capital (T A : ℝ) (n : ℕ) :=
  (1+3*init)*A^2*T^4 * ((1+4*exchangeConstant)*T)^n

lemma rate (ht : 1 ≤ T) : 1 ≤ (1+4*exchangeConstant)*T :=
  one_le_mul_of_one_le_of_one_le (by linarith only [exchangeConstant_pos]) ht

lemma capital_ge (ht : 1 ≤ T) (ha : 1 ≤ A) (n : ℕ) :
    (1+3*init)*A^2 ≤ capital T A n := by
  have := init_pos
  exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (rate ht)))

lemma capital_base (ht : 1 ≤ T) (A : ℝ) (n : ℕ) :
    3*init*A^2*T^4 ≤ capital T A n := by
  have := init_pos
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ (1+3*init)*A^2*T^4)
    (one_le_pow₀ (rate ht) (n:=n)))
  gcongr
  linarith

theorem descent (h : Budget X T) (ha : (2:ℝ)^17 ≤ A) (hp : 1 ≤ P) (n : ℕ)
    (hpl : P ≤ L) (hlx : L ≤ X) (hl : L ≤ A^n) :
    relief L P (one_pos.trans_le (hp.trans hpl)) (one_pos.trans_le hp) ≤
      capital T A n * L * P := by
  have ha' : 1 ≤ A := (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))).trans ha
  have hbase (n : ℕ) (hb : L ≤ A^2*P) :
      relief L P (one_pos.trans_le (hp.trans hpl)) (one_pos.trans_le hp) ≤
        capital T A n * L * P := by
    have hL := hp.trans hpl
    exact (fallback h ha' hp hpl hlx hb).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (capital_base h.one A n) (by positivity)) (by positivity))
  induction n generalizing L with
  | zero => exact hbase 0 ((hl.trans_eq (pow_zero _)).trans
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha') hp))
  | succ n ih =>
    rcases le_or_gt L (A^2*P) with hb|hb
    · exact hbase _ hb
    have hb' : A ≤ capital T A n :=
      ((le_self_pow₀ ha' (by decide : (2:ℕ) ≠ 0)).trans
        (le_mul_of_one_le_left (sq_nonneg _) (show 1 ≤ 1+3*init by linarith only [init_pos]))).trans
        (capital_ge h.one ha' n)
    have hL := hp.trans hpl
    have he : ∀ U : ℝ, P ≤ U → U ≤ L/A → ∀ hu : 0 < U,
        relief U P hu (one_pos.trans_le hp) ≤ capital T A n * U * P := by
      intro U hu hu' _
      have hU := hp.trans hu
      have hUx := (hu'.trans (div_le_self (by positivity) ha')).trans hlx
      have hUn : U ≤ A^n := hu'.trans ((div_le_iff₀ (by positivity)).mpr (hl.trans_eq (pow_succ A n)))
      exact ih hu hUx hUn (fun _ hn =>
        (fallback h ha' hp hu hUx hn).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (capital_base h.one A _) (by positivity)) (by positivity)))
    refine (step h ha hp hpl hlx hb.le hb' he).trans_eq ?_
    unfold capital
    ring

end WattMean
end

/-! ### Mean -/

/-! The Deshouillers–Iwaniec interval estimate with arbitrary epsilon, for
all frequency and level scales. -/

noncomputable section
namespace WattMean
open WattEnergy Erdos287.ClassicalDI.IntervalMean

variable {L P X Y T ε : ℝ}

lemma grants (he : 0 < ε) (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
    ∃ T : ℝ, Budget X T ∧ T^n ≤ C * X^ε := by
  let β := ε/(4*n)
  have hb : 0 < β := by unfold β; positivity
  obtain ⟨C,hC,h⟩ := allowance_exists hb
  let W := (5:ℝ)*2000000^2/4
  have hW : 1 ≤ W := by unfold W; norm_num
  refine ⟨(C*W^β)^n,by positivity,fun X hx => ?_⟩
  have hx' := one_pos.trans_le hx
  obtain ⟨T,hT,hk⟩ := h (W*X^4) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ hx))
  rw [show 4*(W*X^4) = reserve X by unfold W reserve; ring] at hT
  refine ⟨T,⟨hx,hT⟩,?_⟩
  refine (pow_le_pow_right₀ hT.one (show n ≤ 4*n by omega)).trans_eq ?_
  rw [pow_mul,hk,Real.mul_rpow (by positivity) (by positivity),←mul_assoc,mul_pow,
    ←Real.rpow_natCast_mul hx'.le,←Real.rpow_mul_natCast hx'.le]
  congr 2
  unfold β
  push_cast
  field_simp

lemma large_frequency (h : Budget X T) (hL : 1 ≤ L) (hp : 1 ≤ P) (hxp : P ≤ X)
    (hy : 0 < Y) (hy' : Y ≤ P) :
    intervalSup L Y P hy ≤ 2*init*T^4 * (L+P)*P := by
  have hp' := one_pos.trans_le hp
  refine (intervalSup_scale L hp' hp' hy).trans ?_
  rw [max_eq_left ((div_le_one hp').mpr hy'),Real.one_rpow,one_mul]
  have h₁ : P*P ≤ X^2 := by rw [←sq]; gcongr
  refine (entry h hL hp hp h₁).trans ?_
  have := init_pos
  refine (mul_le_mul_of_nonneg_left (show L+P+P ≤ 2*(L+P) by linarith)
    (by positivity : 0 ≤ init*T^4*P)).trans_eq (by ring)

lemma capped (h : Budget X T) {A : ℝ} (ha : (2:ℝ)^17 ≤ A) (n : ℕ) (hX : X ≤ A^n)
    (hL : 1 ≤ L) (hlx : L ≤ X) (hp : 1 ≤ P) (hpx : P ≤ X)
    (hy : 0 < Y) (hy' : Y ≤ max P (L^2/P)) :
    intervalSup L Y P hy ≤ capital T A n * (L+P)*P := by
  have h₁ := one_pos.trans_le hp
  have h₂ := one_pos.trans_le hL
  have h₃ := init_pos
  have ha₁ : 1 ≤ A := (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))).trans ha
  have hb : 0 ≤ capital T A n :=
    le_trans (by positivity) (capital_ge h.one ha₁ n)
  rcases le_or_gt P L with hl|hl
  · have hz : 0 < L^2/P := by positivity
    have hY : Y ≤ L^2/P := hy'.trans (max_le ((le_div_iff₀ h₁).mpr
      (by rw [sq]; gcongr)) le_rfl)
    refine (intervalSup_scale L h₁ hz hy).trans ?_
    rw [max_eq_left ((div_le_one hz).mpr hY),Real.one_rpow,one_mul]
    exact (descent h ha hp n hl hlx (hlx.trans hX)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right h₁.le) hb) h₁.le)
  · have hY : Y ≤ P := hy'.trans (max_le le_rfl
      ((div_le_iff₀ h₁).mpr (by rw [sq]; gcongr)))
    refine (large_frequency h hL hp hpx hy hY).trans ?_
    have hh : 2*init*T^4 ≤ capital T A n := by
      refine le_trans ?_ (capital_base h.one _ _)
      have hh : 2*init ≤ 3*init*A^2 :=
        (show 2*init ≤ 3*init by linarith).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha₁))
      gcongr
    gcongr

theorem uniform (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X L P Y : ℝ, 1 ≤ L → L ≤ X → 1 ≤ P → P ≤ X →
      ∀ hy : 0 < Y, Y ≤ max P (L^2/P) →
      intervalSup L Y P hy ≤ C*X^ε * (L+P)*P := by
  let n := ⌈4/ε⌉₊
  obtain ⟨K,hK,h⟩ := grants (by positivity : 0 < ε/2) (4+n) (by omega)
  let J := (1+3*init)*(((2:ℝ)^17)^2) * (1+4*exchangeConstant)^n
  have hj : 0 < J := by have := init_pos; have := exchangeConstant_pos; unfold J; positivity
  refine ⟨J*K,by positivity,fun X L P Y hL hlx hp hpx hy hy' => ?_⟩
  have hx := hL.trans hlx
  have hx' := one_pos.trans_le hx
  obtain ⟨T,hT,ht⟩ := h X hx
  let A := 2^17*X^(ε/4)
  have ha : (2:ℝ)^17 ≤ A := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx (by positivity))
  have hX : X ≤ A^n := by
    have hn : 1 ≤ (ε/4)*(n:ℝ) := by
      have h' := (div_le_iff₀ he).mp (Nat.le_ceil (4/ε))
      unfold n
      linarith
    have h₁ : X ≤ (X^(ε/4))^n := by
      rw [←Real.rpow_mul_natCast hx'.le]
      exact Real.self_le_rpow_of_one_le hx hn
    exact h₁.trans (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) n)
  refine (capped hT ha n hX hL hlx hp hpx hy hy').trans ?_
  have hc : capital T A n ≤ J*K*X^ε := by
    calc
      _ = J*(X^(ε/2)*T^(4+n)) := by
        unfold capital A J
        rw [mul_pow _ T n]
        rw [mul_pow _ (X^_),←Real.rpow_mul_natCast hx'.le,
          show ε/4*(↑(2:ℕ):ℝ) = ε/2 by push_cast; ring]
        ring
      _ ≤ J*(X^(ε/2)*(K*X^(ε/2))) := by gcongr
      _ = _ := by
        rw [mul_left_comm (X^_) K,←Real.rpow_add hx',add_halves]
        ring
  gcongr

theorem interval (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L P Y : ℝ, 1 ≤ L → 1 ≤ P → ∀ hy : 0 < Y,
      Y ≤ max P (L^2/P) → intervalSup L Y P hy ≤ C*(L*P)^ε * (L+P)*P := by
  obtain ⟨C,hC,h⟩ := uniform he
  exact ⟨C,hC,fun L P Y hl hp => h (L*P) L P Y hl (le_mul_of_one_le_right
    (by positivity) hp) hp (le_mul_of_one_le_left (by positivity) hl)⟩

end WattMean
end

/-! ### ShortCost -/

/-! Improved right-hand height for coefficient blocks shorter than the square root of the level. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open BesselTransform Finset DIBilinear WattSpec WattEnergy
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate

variable {q r s m n c M N : ℕ} {I J : Finset ℕ} {X K Y T Z : ℝ}

open IntervalMean SpectralProbe MaassPoincare KuznetsovRadial ExchangeBudget Filter
open scoped Topology

lemma reach_upper : reach ≤ 2000000 := by
  have he : Real.exp 10 ≤ 3^10 := by
    have h : Real.exp 10 = Real.exp 1 ^ 10 := by rw [←Real.exp_nat_mul]; norm_num
    rw [h]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  unfold reach
  exact le_trans (mul_le_mul he (mul_le_mul_of_nonneg_left Real.pi_lt_four.le
    (by norm_num : (0:ℝ) ≤ 8)) (by positivity) (by positivity)) (by norm_num)

def singleC (K : ℝ) := Real.exp 301000 +
  16 * (2 * Real.exp 301200 * 10000000000000 + shortC K)

lemma singleC_pos (hk : 0 < K) : 0 < singleC K := by
  have := shortC_pos hk
  unfold singleC
  positivity

lemma short_cost (hq : 0 < q) (hy : 1 ≤ Y) (hI : Slot I M)
    (a : ℕ → ℂ) (hk : 0 < K) (hK : ∀ x, ‖(Tests.logTest Y hy).physical x‖ ≤ K)
    (ht : Budget ((M:ℝ)*q) T) (hs : Y*M^3 ≤ (q:ℝ)^2) :
    price hq M Y I a hI.pos ≤ singleC K * T^2 * ((1+(M:ℝ)/q) * coeffSq I a) := by
  let D := (M:ℝ)*q
  have hM : 1 ≤ (M:ℝ) := by exact_mod_cast hI.one
  have hp : 0 < (M:ℝ) := one_pos.trans_le hM
  have hy0 := one_pos.trans_le hy
  have hl : Y*M ≤ D^2 := by
    refine le_trans ?_ (hs.trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hM) 2))
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hM (by decide : (3:ℕ) ≠ 0)) hy0.le
  have hg : reach * (Y*M) ≤ reserve D :=
    (mul_le_mul reach_upper hl (by positivity) (by positivity)).trans ht.room
  have hA : Allowance (reach * (Y*M)) T :=
    ⟨ht.one,fun m hm hu => ht.grant.divisors m hm (hu.trans hg),
      fun m hm hu => ht.grant.logarithms m hm (hu.trans hg)⟩
  have hlog := ht.log_Y hy ((le_mul_of_one_le_right hy0.le hM).trans hl)
  have ho := one_level ⟨q,hq⟩ hp hy (natCarrier I) (natCoefficient a)
    (positive_at hI.pos) (natCarrier_length _ (slot_bound hI)) (natCarrier_nonzero _ hI.pos)
  rw [raw_formula hq hy a hI.pos,coefficientMass,natCoefficient_energy] at ho
  have hs' := short_raw hq hy hI (fun n => conj (a n)) hk hK hA hs
  rw [show coeffSq I (fun n => conj (a n)) = coeffSq I a by simp [coeffSq]] at hs'
  have ha := coeffSq_nonneg I a
  have hU : 1 ≤ 1+(M:ℝ)/q := by simp; positivity
  have hT := ht.pos
  have hT' : T ≤ T^2 := le_self_pow₀ ht.one (by decide)
  have hJ : 1 ≤ T^2 := ht.one.trans hT'
  have h₀ := shortC_pos hk
  unfold price WattMean.cost
  rw [natCoefficient_energy]
  calc
    _ ≤ Real.exp 301000 * (1+(M:ℝ)/q) * coeffSq I a +
        16 * (panel Y M q (coeffSq I a) + shortC K * T^2 * coeffSq I a) := add_le_add le_rfl (ho.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs') (by norm_num)))
    _ ≤ Real.exp 301000 * (1+(M:ℝ)/q) * coeffSq I a * T^2 +
        16 * (2 * Real.exp 301200 * T^2 * 10000000000000 * (1+(M:ℝ)/q) * coeffSq I a +
          shortC K * T^2 * coeffSq I a * (1+(M:ℝ)/q)) := by
      refine add_le_add (le_mul_of_one_le_right (by positivity) hJ)
        (mul_le_mul_of_nonneg_left (add_le_add ?_ (le_mul_of_one_le_right (by positivity) hU))
          (by norm_num))
      unfold panel
      have := hlog.trans hT'
      gcongr
    _ = _ := by unfold singleC; ring

def boost (q M : ℕ) := max (height q M) ((q:ℝ)^2/M^3)
lemma boost_one (q M : ℕ) : 1 ≤ boost q M := (height_one ..).trans (le_max_left ..)
lemma boost_pos (q M : ℕ) : 0 < boost q M := one_pos.trans_le (boost_one ..)

theorem boost_sieve {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q M : ℕ} {I : Finset ℕ} (hq : 0 < q) (hI : Slot I M)
    (a : ℕ → ℂ), price hq M (boost q M) I a hI.pos ≤ C * WattSpec.cost δ q M I a := by
  obtain ⟨K,hk,hK⟩ := test_size
  obtain ⟨B,hb,hB⟩ := grants hd 2 (by decide)
  refine ⟨max fixedC (singleC K * B),fixedC_pos.trans_le (le_max_left ..),?_⟩
  intro q M I hq hI a
  have hm := hI.one
  have ha := coeffSq_nonneg I a
  have hf := fee_one hq hm hd.le
  rw [WattSpec.cost,mul_assoc _ (1+_),←mul_assoc]
  rcases le_total ((q:ℝ)^2 / M^3) (height q M) with h|h
  · rw [boost,max_eq_left h]
    exact (fixed hq hI a).trans (mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans (le_mul_of_one_le_right
        (fixedC_pos.trans_le (le_max_left ..)).le hf)) (by positivity))
  rw [boost,max_eq_right h]
  obtain ⟨T,ht,hT⟩ := hB ((M:ℝ)*q) (by exact_mod_cast (show 1 ≤ M*q from Nat.mul_pos hm hq))
  have hy := (height_one ..).trans h
  have s := short_cost hq hy hI a hk (hK hy) ht
    (le_of_eq (div_mul_cancel₀ _ (by positivity)))
  refine s.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (mul_le_mul_of_nonneg_left hT (singleC_pos hk).le).trans
    (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end WattMean
end

/-! ### BoostTrace -/

/-! Weighted Kuznetsov with the short-block improvement. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI DIBilinear BesselTransform Finset WattSpec
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate

variable {q r s M N : ℕ} {I J : Finset ℕ} {X K A B C δ : ℝ} {φ : ℝ → ℂ}
  {ε : ℤ} {c d : ℕ → ℂ}


def Boosted (δ U : ℝ) := ∀ {q M : ℕ} {I : Finset ℕ} (hq : 0 < q) (hI : Slot I M)
    (a : ℕ → ℂ), price hq M (boost q M) I a hI.pos ≤ U * WattSpec.cost δ q M I a

lemma boost_sqrt {U : ℝ} (hU : 0 < U) (h : Boosted δ U)
    (hq : 0 < q) (hI : Slot I M) (a : ℕ → ℂ) :
    Real.sqrt (price hq M (boost q M) I (fun n => conj (a n)) hI.pos) ≤
      Real.sqrt U * Real.sqrt (WattSpec.cost δ q M I a) := by
  rw [←Real.sqrt_mul hU.le]
  have he : coeffSq I (fun n => conj (a n)) = coeffSq I a := by simp [coeffSq]
  have hr := h hq hI (fun n => conj (a n))
  rw [WattSpec.cost,he] at hr
  exact Real.sqrt_le_sqrt hr

def boostWeight (δ : ℝ) (hq : 0 < q) (A X : ℝ) (hI : Slot I M) (hJ : Slot J N)
    (ε : ℤ) (c d : ℕ → ℂ) :=
  front X * loss (1/X) A (boost q N) * Real.sqrt (bill δ hq A hI ε c) *
    Real.sqrt (WattSpec.cost δ q N J d)

lemma boostWeight_nn (δ : ℝ) (hq : 0 < q) (A X : ℝ) (hI : Slot I M) (hJ : Slot J N)
    (ε : ℤ) (c d : ℕ → ℂ) :
    0 ≤ boostWeight δ hq A X hI hJ ε c d :=
  mul_nonneg (mul_nonneg (mul_nonneg (front_nn _) (zero_le_one.trans (loss_one ..)))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

set_option maxHeartbeats 800000 in
theorem small_boost {U : ℝ} (hu0 : 0 < U) (hu1 : Boosted δ U) (hd : 0 ≤ δ) (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s)
    (he : |ε| = 1) (hx : 0 < X) (hx' : Small X) (ha : 0 < A)
    (hI : Slot I M) (hJ : Slot J N) (c d : ℕ → ℂ) (ht : Test6 φ K) :
    ‖trace r s ε X φ I J c d‖ ≤ K * (testC * Real.sqrt U) *
      boostWeight δ (Nat.mul_pos hr hs) A X hI hJ ε c d := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hI.one
  have hn : 0 < (N:ℝ) := by exact_mod_cast hJ.one
  have hq := Nat.mul_pos hr hs
  let g := ht.shifted hx hx'
  have hb := boost_pos (r*s) N
  have hh := raw_bound hr hs hrs he hm hn ha hb c d hI.pos hJ.pos
    (slot_bound hI) (slot_bound hJ) g (hx'.one hx)
  have eq : trace r s ε X φ I J c d = raw r s ε g.physical I J c d := by
    apply sum_congr rfl
    intro m hm'
    apply sum_congr rfl
    intro n hn'
    rw [show g = ht.shifted hx hx' from rfl,ht.phys hx hx' hr hs (hI.pos _ hm') (hJ.pos _ hn')]
  rw [eq]
  have hleft : price hq M A I (face ε c) hI.pos ≤ bill δ hq A hI ε c :=
    le_mul_of_one_le_left (price_nn hq hm ha _ _ _) (fee_one hq hI.one hd)
  have hb' := barrier_le ht hx hx' A (boost (r*s) N)
  have hu := barrier_nn g (hx'.one hx) A (boost (r*s) N)
  have hv := boost_sqrt hu0 hu1 hq hJ d
  refine hh.trans (le_trans (mul_le_mul (mul_le_mul hb' (Real.sqrt_le_sqrt hleft)
    (Real.sqrt_nonneg _) (hu.trans hb')) hv (Real.sqrt_nonneg _)
    (mul_nonneg (hu.trans hb') (Real.sqrt_nonneg _))) ?_)
  unfold boostWeight
  exact le_of_eq (by ring)

def BoostUniform (δ C : ℝ) : Prop :=
  ∀ {r s : ℕ} (hr : 0 < r) (hs : 0 < s), r.Coprime s →
    ∀ {ε : ℤ}, |ε| = 1 → ∀ {X A : ℝ}, 0 < X → 0 < A →
    ∀ {M N : ℕ} {I J : Finset ℕ} (hI : Slot I M) (hJ : Slot J N),
    ∀ (c d : ℕ → ℂ) {φ : ℝ → ℂ} {K : ℝ}, Test6 φ K →
    ‖trace r s ε X φ I J c d‖ ≤ K * C * boostWeight δ (Nat.mul_pos hr hs) A X hI hJ ε c d

theorem uniform_boost (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ BoostUniform δ C := by
  obtain ⟨C,hC,h⟩ := WattSpec.selberg.matrix_bound (by norm_num) hd hd'
  obtain ⟨U,hu0,hu1⟩ := boost_sieve hd
  let K₀ := testC * Real.sqrt U
  have hk₀ : 0 < K₀ := mul_pos testC_pos (Real.sqrt_pos.mpr hu0)
  refine ⟨max K₀ (C*threshold),hk₀.trans_le (le_max_left ..),?_⟩
  intro r s hr hs hrs ε he X A hx ha M N I J hI hJ c d φ K ht
  have hq := Nat.mul_pos hr hs
  have hw := boostWeight_nn δ hq A X hI hJ ε c d
  by_cases hx' : Small X
  · exact (small_boost hu0 hu1 hd.le hr hs hrs he hx hx' ha hI hJ c d ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.nn) hw)
  refine (h hr hs hrs he hx hI hJ c d ht.toTest).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.nn) hw))
  have hk := ht.nn
  have hf := front_nn X
  have hl := loss_one (1/X) A (boost (r*s) N)
  have hb := fee_lower hq hI ha ε c δ
  have ho := one_pos.trans_le threshold_one
  calc
    _ ≤ K*C*front X*threshold*Real.sqrt (bill δ hq A hI ε c) *
        Real.sqrt (WattSpec.cost δ (r*s) N J d) := by
      have hb' : WattSpec.cost δ (r*s) M I c ≤ bill δ hq A hI ε c := hb
      have he' := excess_le hx hx' (r*s) M N
      gcongr
    _ ≤ _ := (le_mul_of_one_le_right (by positivity) hl).trans_eq (by unfold boostWeight; ring)

end WattMean
end

/-! ### Partial -/

/-! A quadratic summation by parts inequality. The right hand side is
a fixed combination of interval masses, independent of the modulation. -/

noncomputable section
namespace WattMean
open Finset Erdos287 Erdos287.ClassicalDI.IntervalMean WattSpec
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {L M : ℕ} {K : ℝ}

theorem abel (hm : 0 < M) (hl : L ≤ M) (hk : 0 ≤ K)
    (c : ℕ → ℂ) (v : ℕ → E) (hc : ∀ i, ‖c i‖ ≤ K)
    (hd : ∀ i, ‖c (i+1) - c i‖ ≤ K/M) :
    ‖∑ i ∈ range L, c i • v i‖^2 ≤
      2*K^2 * (‖∑ i ∈ range L, v i‖^2 +
        (∑ j ∈ range (L-1), ‖∑ i ∈ range (j+1), v i‖^2) / M) := by
  let S := range (L-1)
  let f (j : ℕ) := ‖∑ i ∈ range (j+1), v i‖
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  have ht : (∑ i ∈ S, f i)^2 ≤ M * ∑ i ∈ S, f i ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
    have hc : (S.card:ℝ) ≤ M :=
      by exact_mod_cast (show S.card ≤ M by rw [show S.card = L-1 by exact card_range _]; omega)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => sq_nonneg _))
  have h₁ : ‖∑ j ∈ S, (c (j+1)-c j) • ∑ i ∈ range (j+1), v i‖ ≤ K/M * ∑ j ∈ S, f j := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro j hj
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _)
  have h₂ : (K/M * ∑ j ∈ S, f j)^2 ≤ K^2 * ((∑ j ∈ S, f j ^ 2) / M) := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left ht (sq_nonneg (K/(M:ℝ)))).trans_eq (by field_simp)
  have h₃ : ‖c (L-1) • ∑ i ∈ range L, v i‖ ≤ K * ‖∑ i ∈ range L, v i‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)
  rw [sum_range_by_parts]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h₃ h₁)) _).trans ?_
  change _ ≤ 2*K^2 * (‖∑ i ∈ range L, v i‖^2 + (∑ j ∈ S, f j ^ 2) / M)
  linarith only [h₂,sq_nonneg (K*‖∑ i ∈ range L, v i‖ - K/M * ∑ j ∈ S, f j)]

def phase (M : ℕ) (ξ : ℝ) (m : ℕ) := wave (ξ*shift M m)

lemma phase_norm (M : ℕ) (ξ : ℝ) (m : ℕ) : ‖phase M ξ m‖ = 1 := norm_wave _

lemma phase_eq (M : ℕ) (ξ : ℝ) (m : ℕ) :
    phase M ξ m = logPhase (Real.pi*ξ) ((m:ℝ)/M) := by
  rw [phase,shift,Real.log_sqrt (by positivity),wave,logPhase,unitPhase]
  apply congrArg Complex.exp
  push_cast
  ring

lemma phase_sub {m : ℕ} (hm : 0 < M) (h : M ≤ m) (ξ : ℝ) :
    ‖phase M ξ (m+1) - phase M ξ m‖ ≤ 4*(1+|ξ|)/M := by
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm.trans_le h
  have hx : 0 < (m:ℝ)/M := by positivity
  rw [phase_eq,phase_eq,Nat.cast_add,Nat.cast_one]
  refine (norm_logPhase_sub_le _ hx (by gcongr; linarith)).trans ?_
  rw [abs_mul,abs_of_pos Real.pi_pos,Real.log_div (by positivity) hm'.ne',
    Real.log_div hp.ne' hm'.ne',sub_sub_sub_cancel_right,
    ←Real.log_div (by positivity) hp.ne',div_eq_mul_one_div (4*_)]
  have hr : Real.log (((m:ℝ)+1)/m) ≤ 1/(M:ℝ) := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_div,div_self hp.ne']
    simpa using (one_div_le_one_div_of_le hm' (show (M:ℝ) ≤ m by exact_mod_cast h))
  exact mul_le_mul (mul_le_mul Real.pi_le_four (by linarith : |ξ| ≤ 1+|ξ|)
    (abs_nonneg _) (by norm_num)) hr
    (Real.log_nonneg ((one_le_div hp).mpr (by linarith))) (by positivity)

lemma face_sub (ε : ℤ) (a : ℕ → ℂ) (i j : ℕ) :
    ‖face ε a i - face ε a j‖ = ‖a i - a j‖ := by
  unfold face
  split
  · rw [←map_sub,Complex.norm_conj]
  · rfl

end WattMean
end

/-! ### Pieces -/

/-! Removing the continuous frequency before averaging over levels. -/

noncomputable section
namespace WattMean
open Finset Erdos287 Erdos287.ClassicalDI.IntervalMean Erdos287.DIBilinear WattSpec
open scoped ComplexConjugate

def piece (M L : ℕ) := Ico M (M+L)

variable {q M L N : ℕ} {A P : ℝ}

lemma piece_pos (hm : 0 < M) (L : ℕ) : ∀ m ∈ piece M L, 0 < m :=
  fun _ h => hm.trans_le (mem_Ico.mp h).1

lemma piece_slot (hm : 0 < M) (hl : L ≤ M) : Slot (piece M L) M :=
  ⟨hm,Ico_subset_Ico le_rfl (by omega)⟩

lemma piece_interval (M L : ℕ) : IsInterval (natCarrier (piece M L)) := by
  refine ⟨M,(M:ℤ)+L-1,?_⟩
  ext i
  rw [natCarrier,piece,mem_image,mem_Icc]
  constructor
  · rintro ⟨n,hn,rfl⟩
    rw [mem_Ico] at hn
    change (M:ℤ) ≤ (n:ℤ) ∧ (n:ℤ) ≤ (M:ℤ)+L-1
    omega
  · intro hi
    exact ⟨i.toNat,mem_Ico.mpr (by omega),by change (i.toNat:ℤ) = i; omega⟩

lemma piece_window (hl : L ≤ M) : InWindow (natCarrier (piece M L)) M := by
  intro n hn
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm
  change (M:ℝ) ≤ ((m:ℤ):ℝ) ∧ ((m:ℤ):ℝ) ≤ 2*M
  exact_mod_cast (show M ≤ m ∧ m ≤ 2*M from ⟨h₁,by omega⟩)

def amount (hq : 0 < q) (hm : 0 < M) (A : ℝ) (L : ℕ) :=
  surfaceMass hq A (natCarrier (piece M L)) (fun _ => 1)
    (natCarrier_nonzero _ (piece_pos hm L))

lemma amount_nn (hq : 0 < q) (hm : 0 < M) (ha : 0 < A) (L : ℕ) :
    0 ≤ amount hq hm A L := surfaceMass_nonneg hq ha.le _ _ _

lemma growth_piece (hq : 0 < q) (hm : 0 < M) (ha : 0 < A) (L : ℕ) (c : ℕ → ℂ) :
    surfaceMass hq A (natCarrier (piece M L)) (natCoefficient c)
      (natCarrier_nonzero _ (piece_pos hm L)) =
      ‖∑ i ∈ range L, star (c (M+i)) • growthColumn hq A ha ((M+i:ℕ):ℤ)‖^2 := by
  rw [←growthVector_norm_sq hq A ha,growthVector_eq_sum,natCarrier_sum,
    piece,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  simp only [natCoefficient,Int.toNat_natCast]

lemma growth_one (hq : 0 < q) (hm : 0 < M) (ha : 0 < A) (L : ℕ) :
    ‖∑ i ∈ range L, growthColumn hq A ha ((M+i:ℕ):ℤ)‖^2 = amount hq hm A L := by
  simpa only [star_one,one_smul,show natCoefficient (fun _ => 1) = fun _ => 1 from rfl,amount] using
    (growth_piece hq hm ha L (fun _ => 1)).symm

def mix (hq : 0 < q) (hm : 0 < M) (A : ℝ) (L : ℕ) :=
  amount hq hm A L + (∑ j ∈ range (L-1), amount hq hm A (j+1)) / M

lemma mix_nn (hq : 0 < q) (hm : 0 < M) (ha : 0 < A) (L : ℕ) :
    0 ≤ mix hq hm A L := add_nonneg (amount_nn hq hm ha _) (div_nonneg
    (sum_nonneg fun _ _ => amount_nn hq hm ha _) (Nat.cast_nonneg _))

lemma phase_cost (hq : 0 < q) (hm : 0 < M) (ha : 0 < A) (hl : L ≤ M)
    (ε : ℤ) (ξ : ℝ) :
    surfaceMass hq A (natCarrier (piece M L)) (natCoefficient (face ε (phase M ξ)))
      (natCarrier_nonzero _ (piece_pos hm L)) ≤ 32*(1+|ξ|)^2 * mix hq hm A L := by
  let c := face ε (phase M ξ)
  have hc (i : ℕ) : ‖star (c (M+i))‖ ≤ 4*(1+|ξ|) := by
    unfold c
    rw [norm_star,face_norm,phase_norm]; linarith [abs_nonneg ξ]
  have hd (i : ℕ) : ‖star (c (M+(i+1))) - star (c (M+i))‖ ≤ 4*(1+|ξ|)/M := by
    unfold c
    rw [←star_sub,norm_star,face_sub,←Nat.add_assoc]
    exact phase_sub hm (Nat.le_add_right _ _) _
  have h := abel hm hl (by positivity : 0 ≤ 4*(1+|ξ|))
    (fun i => star (c (M+i))) (fun i => growthColumn hq A ha ((M+i:ℕ):ℤ)) hc hd
  simp_rw [growth_one hq hm ha] at h
  rw [growth_piece hq hm ha]
  refine h.trans_eq ?_
  unfold mix
  ring

def base (q M : ℕ) := (1+(M:ℝ)/q)*M
def intervalRate (hq : 0 < q) (hm : 0 < M) (A : ℝ) (L : ℕ) :=
  Real.exp 301000 * base q M + mix hq hm A L

lemma base_nn (q M : ℕ) : 0 ≤ base q M := by unfold base; positivity

lemma intervalRate_nn (hq : 0 < q) (hm : 0 < M) (ha : 0 < A) (L : ℕ) :
    0 ≤ intervalRate hq hm A L := add_nonneg (mul_nonneg (Real.exp_pos _).le (base_nn ..)) (mix_nn hq hm ha _)

lemma phase_price (hq : 0 < q) (hm : 0 < M) (ha : 0 < A) (hl : L ≤ M)
    (ε : ℤ) (ξ : ℝ) :
    price hq M A (piece M L) (face ε (phase M ξ)) (piece_pos hm L) ≤
      32*(1+|ξ|)^2 * intervalRate hq hm A L := by
  rw [price,cost,natCoefficient_energy,intervalRate,mul_add (32*_) ]
  refine add_le_add ?_ (phase_cost hq hm ha hl ε ξ)
  simp only [face_norm,phase_norm,one_pow,sum_const,nsmul_eq_mul,mul_one]
  have hh : ((piece M L).card:ℝ) ≤ M := by exact_mod_cast (piece_slot hm hl).card
  have ht : 1 ≤ 32*(1+|ξ|)^2 := one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (by linarith [abs_nonneg ξ]))
  refine le_trans ?_ (le_mul_of_one_le_left
    (mul_nonneg (Real.exp_pos _).le (base_nn _ _)) ht)
  rw [base,←mul_assoc]; gcongr

end WattMean
end

/-! ### Windows -/

/-! The interval average extended to the full range of product levels,
including the lower endpoints from integer parts. -/

noncomputable section
namespace WattMean
open Finset Erdos287 Erdos287.ClassicalDI.IntervalMean Erdos287.DIBilinear

variable {q M L : ℕ} {A P C X δ D U W : ℝ}

def bottom (U : ℝ) := max 1 (U/9)
def elevation (U : ℝ) (M : ℕ) := max (M:ℝ) ((bottom U)^2/M)

lemma elevation_pos (U : ℝ) (hm : 0 < M) : 0 < elevation U M :=
  (Nat.cast_pos.mpr hm).trans_le (le_max_left ..)

lemma bottom_one (U : ℝ) : 1 ≤ bottom U := le_max_left ..
lemma bottom_pos (U : ℝ) : 0 < bottom U := one_pos.trans_le (bottom_one _)
lemma bottom_le (hu : 1 ≤ U) : bottom U ≤ U := max_le hu (by linarith)

lemma partition (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) (hu : 0 < U)
    (k : ℕ) (hd : ∀ w, U ≤ w → w ≤ 2^k*U → ∑ q ∈ levelWindow w, f q ≤ D)
    (S : Finset ℕ) (hS : ∀ q ∈ S, 0 < q ∧ U ≤ (q:ℝ) ∧ (q:ℝ) < 2^k*U) :
    ∑ q ∈ S, f q ≤ k*D := by
  induction k generalizing U S with
  | zero =>
    have hs : S = ∅ := eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨_,h₁,h₂⟩ := hS q hq
      simp only [pow_zero,one_mul] at h₂
      exact h₂.not_ge h₁
    simp [hs]
  | succ k ih =>
    let p := fun q : ℕ => (q:ℝ) < 2*U
    have h₁ : ∑ q ∈ S.filter p, f q ≤ D := by
      refine (sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => hf q)).trans
        (hd U le_rfl (le_mul_of_one_le_left hu.le (one_le_pow₀ (by norm_num))))
      intro q hq
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
      obtain ⟨hq,hl,_⟩ := hS q h₁
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,Nat.le_floor (le_of_lt h₂)⟩,hl,h₂⟩
    have he : (2:ℝ)^k*(2*U) = 2^(k+1)*U := by ring
    have h₂ : ∑ q ∈ S.filter (fun q => ¬p q), f q ≤ k*D := by
      refine ih (by positivity : 0 < 2*U) (fun w hw hw' => hd w (by linarith) (hw'.trans_eq he))
        _ (fun q hq => ?_)
      obtain ⟨h,h'⟩ := mem_filter.mp hq
      exact ⟨(hS q h).1,le_of_not_gt h',(hS q h).2.2.trans_eq he.symm⟩
    rw [←sum_filter_add_sum_filter_not S p]
    exact (add_le_add h₁ h₂).trans_eq (by push_cast; ring)

def amountAt (hm : 0 < M) (A : ℝ) (L q : ℕ) :=
  if hq : 0 < q then amount hq hm A L else 0

lemma amountAt_nn (hm : 0 < M) (ha : 0 < A) (L q : ℕ) :
    0 ≤ amountAt hm A L q := by
  unfold amountAt
  split
  · exact amount_nn _ _ ha _
  · exact le_rfl

lemma sum_window (hm : 0 < M) (hl : L ≤ M) (ha : 0 < A) (U : ℝ) :
    ∑ q ∈ levelWindow U, amountAt hm A L q ≤ intervalSup U A M ha := by
  rw [←sum_coe_sort]
  have he := intervalMean_le_sup U A ha (piece_interval M L) (piece_window hl)
    (natCarrier_nonzero _ (piece_pos hm L))
  refine le_trans (le_of_eq ?_) he
  unfold mean
  refine sum_congr rfl fun q _ => ?_
  rw [amountAt,dite_eq_left (levelWindow_pos q.property)]
  rfl

def Standard (δ C : ℝ) :=
  ∀ X L P Y : ℝ, 1 ≤ L → L ≤ X → 1 ≤ P → P ≤ X →
    ∀ hy : 0 < Y, Y ≤ max P (L^2/P) → intervalSup L Y P hy ≤ C*X^δ * (L+P)*P

lemma sum_single (hC : 0 < C) (h : Standard δ C)
    (hm : 0 < M) (hl : L ≤ M) (hu : 1 ≤ U)
    (hwu : 64*U ≤ W) (hwm : (M:ℝ) ≤ W)
    (S : Finset ℕ) (hS : ∀ q ∈ S, bottom U ≤ (q:ℝ) ∧ (q:ℝ) ≤ 4*U) :
    ∑ q ∈ S, amountAt hm (elevation U M) L q ≤
      384*C*W^δ * (U+M)*M := by
  have ha := elevation_pos U hm
  have hb := bottom_one U
  have h₀ : 0 < W := (Nat.cast_pos.mpr hm).trans_le hwm
  let D := C*W^δ * (64*(U+M))*M
  have hd (w : ℝ) (hw : bottom U ≤ w) (hw' : w ≤ 2^6*bottom U) :
      ∑ q ∈ levelWindow w, amountAt hm (elevation U M) L q ≤ D := by
    have hwu' : w ≤ 64*U := by linarith only [hw',bottom_le hu]
    have he : elevation U M ≤ max (M:ℝ) (w^2/M) := by
      unfold elevation
      gcongr
    refine (sum_window hm hl ha w).trans ((h W w M _ (hb.trans hw)
      (hwu'.trans hwu) (by exact_mod_cast hm) hwm ha he).trans ?_)
    unfold D
    gcongr
    linarith only [hwu',Nat.cast_nonneg (α:=ℝ) M]
  refine (partition _ (amountAt_nn hm ha L) (bottom_pos U) 6 hd S ?_).trans_eq ?_
  · intro q hq
    obtain ⟨h₁,h₂⟩ := hS q hq
    exact ⟨Nat.cast_pos.mp ((bottom_pos _).trans_le h₁),h₁,by
      linarith only [h₂,show U/9 ≤ bottom U from le_max_right ..,hb]⟩
  · unfold D
    push_cast
    ring

end WattMean
end

/-! ### Normalized -/

/-! Factoring out the fixed-level size of a block. -/

noncomputable section
namespace WattMean
open Finset WattSpec

variable {q M L : ℕ} {A C W U δ : ℝ}

def share (hm : 0 < M) (U : ℝ) (L q : ℕ) :=
  let A := elevation U M
  amountAt hm A L q + (∑ j ∈ range (L-1), amountAt hm A (j+1) q) / M

lemma share_nn (hm : 0 < M) (U : ℝ) (L q : ℕ) : 0 ≤ share hm U L q := add_nonneg (amountAt_nn hm (elevation_pos _ hm) _ _) (div_nonneg
    (sum_nonneg fun _ _ => amountAt_nn hm (elevation_pos _ hm) _ _) (Nat.cast_nonneg _))

lemma share_eq (hm : 0 < M) (U : ℝ) (L : ℕ) (hq : 0 < q) :
    share hm U L q = mix hq hm (elevation U M) L := by
  simp only [share,mix,amountAt,dite_eq_left hq]

def debit (hm : 0 < M) (U : ℝ) (L q : ℕ) :=
  Real.exp 301000 + 4*U/((U+M)*M) * share hm U L q

lemma debit_nn (hm : 0 < M) (hU : 0 < U) (L q : ℕ) : 0 ≤ debit hm U L q := add_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (share_nn ..))

lemma debit_ge (hm : 0 < M) (hU : 0 < U) (L : ℕ) (hq : 0 < q) (hu : (q:ℝ) ≤ 4*U) :
    intervalRate hq hm (elevation U M) L ≤ debit hm U L q * base q M := by
  rw [intervalRate,debit,add_mul,share_eq _ _ _ hq]
  refine add_le_add le_rfl ?_
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have h : 1 ≤ 4*U/((U+M)*M)*base q M := by
    unfold base
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) M)]
  exact (le_mul_of_one_le_left (mix_nn hq hm (elevation_pos _ hm) _) h).trans_eq (by ring)

lemma debit_sqrt (hm : 0 < M) (hU : 0 < U) (hl : L ≤ M) (hq : 0 < q) (hu : (q:ℝ) ≤ 4*U)
    (ε : ℤ) (ξ δ : ℝ) :
    Real.sqrt (bill δ hq (elevation U M) (piece_slot hm hl) ε (phase M ξ)) ≤
      6*(1+|ξ|)*Real.sqrt (debit hm U L q) * size δ q M := by
  have hd := debit_nn hm hU L q
  have hf := fee_nn δ q M
  have hb := base_nn q M
  have hp := phase_price hq hm (elevation_pos U hm) hl ε ξ
  have he := debit_ge hm hU L hq hu
  have hs : size δ q M = Real.sqrt (fee δ q M * base q M) := by
    rw [size,fee,base,mul_assoc]
  rw [hs]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt hd,Real.sq_sqrt (mul_nonneg hf hb)]
  calc
    _ ≤ fee δ q M * (32*(1+|ξ|)^2 * (debit hm U L q * base q M)) :=
      mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left he (by positivity))) hf
    _ ≤ fee δ q M * (36*(1+|ξ|)^2 * (debit hm U L q * base q M)) := by gcongr; norm_num
    _ = _ := by ring

lemma sum_share (hC : 0 < C) (h : Standard δ C)
    (hm : 0 < M) (hl : L ≤ M) (hu : 1 ≤ U)
    (hwu : 64*U ≤ W) (hwm : (M:ℝ) ≤ W)
    (S : Finset ℕ) (hS : ∀ q ∈ S, bottom U ≤ (q:ℝ) ∧ (q:ℝ) ≤ 4*U) :
    ∑ q ∈ S, share hm U L q ≤ 768*C*W^δ * (U+M)*M := by
  have h₀ : 0 < W := (Nat.cast_pos.mpr hm).trans_le hwm
  have hu' := one_pos.trans_le hu
  let D := 384*C*W^δ * (U+M)*M
  have hd : 0 ≤ D := by unfold D; positivity
  have hh : ∀ k ≤ M, ∑ q ∈ S, amountAt hm (elevation U M) k q ≤ D :=
    fun k hk => sum_single hC h hm hk hu hwu hwm S hS
  simp only [share,sum_add_distrib,←sum_div]
  rw [sum_comm (s := S) (t := range (L-1))]
  refine (add_le_add (hh L hl) (show _ ≤ D from (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr ?_)).trans_eq
    (by unfold D; ring)
  refine (sum_le_card_nsmul _ _ D (fun i hi => hh _ (by have := mem_range.mp hi; omega))).trans ?_
  rw [nsmul_eq_mul,card_range,mul_comm D]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show L-1 ≤ M by omega)) hd

def levelC (C : ℝ) := 4*Real.exp 301000 + 3072*C
lemma levelC_pos (hc : 0 < C) : 0 < levelC C := by unfold levelC; positivity

theorem sum_debit (hC : 0 < C) (h : Standard δ C) (hd : 0 ≤ δ)
    (hm : 0 < M) (hl : L ≤ M) (hu : 1 ≤ U)
    (hwu : 64*U ≤ W) (hwm : (M:ℝ) ≤ W)
    (S : Finset ℕ) (hS : ∀ q ∈ S, bottom U ≤ (q:ℝ) ∧ (q:ℝ) ≤ 4*U) :
    ∑ q ∈ S, debit hm U L q ≤ levelC C * W^δ * U := by
  have hu' := one_pos.trans_le hu
  have hw : 1 ≤ W := by linarith
  have hs : (S.card:ℝ) ≤ 4*U := by
    apply WattEnergy.range_card (by positivity)
    intro q hq
    obtain ⟨h₁,h₂⟩ := hS q hq
    exact mem_Icc.mpr ⟨by exact_mod_cast ((bottom_one _).trans h₁),Nat.le_floor h₂⟩
  simp only [debit,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  calc
    _ ≤ 4*U * Real.exp 301000 * W^δ +
        4*U/((U+M)*M) * (768*C*W^δ*(U+M)*M) := add_le_add ((mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hw hd)))
        (mul_le_mul_of_nonneg_left (sum_share hC h hm hl hu hwu hwm S hS) (by positivity))
    _ = _ := by unfold levelC; field_simp; ring

end WattMean
end

/-! ### Decay -/

/-! Fourier bounds uniform in the variables of the original test family. -/

noncomputable section
namespace WattSum
open MeasureTheory Filter
open scoped FourierTransform ContDiff SchwartzMap Topology

variable {B : ℕ → ℝ}

lemma norm_integral_test {f : ℝ → ℂ} {K : ℝ}
    (h : ∀ y, y ∉ Set.Icc (1/2:ℝ) (5/2) → f y = 0) (hk : ∀ y, ‖f y‖ ≤ K) :
    (∫ y, ‖f y‖) ≤ 2*K := by
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Icc (1/2:ℝ) (5/2))
    (fun y hy => by rw [h y hy,norm_zero])]
  refine (le_abs_self _).trans ?_
  rw [←Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C:=K)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_).trans_eq ?_
  · intro y _
    simpa only [norm_norm] using hk y
  · rw [Real.volume_real_Icc]
    norm_num
    ring

lemma deriv_outside {f : ℝ → ℂ} {I : Set ℝ} (hi : IsClosed I) (h : ∀ y, y ∉ I → f y = 0)
    (j : ℕ) (x : ℝ) (hx : x ∉ I) : iteratedDeriv j f x = 0 := by
  have hh : f =ᶠ[𝓝 x] (0:ℝ → ℂ) :=
    (hi.isOpen_compl.eventually_mem hx).mono fun y hy => h y hy
  rw [(hh.iteratedDeriv j).eq_of_nhds,iteratedDeriv_const_zero]

def decayCost (B : ℕ → ℝ) (j : ℕ) :=
  2*B 0 + ((2*Real.pi)^j)⁻¹*(2*B j)

lemma decay_pos (hB : ∀ j, 0 < B j) (j : ℕ) : 0 < decayCost B j := by
  have := hB 0
  have := hB j
  unfold decayCost
  positivity

namespace Data
variable (a : Data B) (r s : ℕ) (x z : ℝ)

lemma d_integral (j : ℕ) :
    (∫ y, ‖iteratedDeriv j (a.slice r s x z : ℝ → ℂ) y‖) ≤ 2*B j := by
  apply norm_integral_test (deriv_outside isClosed_Icc (a.d_supp r s x z) j)
  intro y
  simpa using (a.mixedBound.2.2.2 r s 0 j 0).2 x y z

lemma d_norm_integral : (∫ y, ‖a.slice r s x z y‖) ≤ 2*B 0 := by
  simpa using a.d_integral r s x z 0

lemma hat_bound (u : ℝ) : ‖𝓕 (a.slice r s x z : ℝ → ℂ) u‖ ≤ 2*B 0 :=
  (Real.norm_fourier_le_integral_norm _ _).trans (a.d_norm_integral r s x z)

lemma hat_decay (j : ℕ) (u : ℝ) :
    (1+|u|^j) * ‖𝓕 (a.slice r s x z : ℝ → ℂ) u‖ ≤ decayCost B j := by
  have h : ContDiff ℝ j (a.slice r s x z : ℝ → ℂ) := (a.slice r s x z).smooth _
  have hint (k : ℕ) (hk : k ≤ j) : Integrable (iteratedDeriv k (a.slice r s x z : ℝ → ℂ)) := by
    apply (h.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a:=(1/2:ℝ)) (b:=(5/2:ℝ)))
    intro t ht
    exact by_contra fun hh => ht (deriv_outside isClosed_Icc (a.d_supp r s x z) k t hh)
  refine (Real.one_add_pow_mul_norm_fourier_le h hint u).trans ?_
  exact add_le_add (a.d_norm_integral r s x z)
    (mul_le_mul_of_nonneg_left (a.d_integral r s x z j) (by positivity))

end Data
end WattSum
end

/-! ### Zero -/

/-! Ramanujan sums account for the diagonal term of the Watt estimate. -/

noncomputable section
namespace WattSum
open Finset WattEnergy Goldbach.Dyadic2k.HighModulus MaynardPascadi.Smooth
open scoped Classical FourierTransform

variable {B : ℕ → ℝ} {m n r s c : ℕ} {T : ℝ}

lemma ram_gcd [NeZero m] (hr : r.Coprime m) {u : ℤ} (hu : u ≠ 0) :
    ‖kloostermanSum m 0 ((↑(ZMod.unitOfCoprime r hr)⁻¹ : ZMod m) * (u:ZMod m))‖ ≤
        tau u.natAbs * gfac u.natAbs m := by
  refine (norm_kloostermanSum_zero_unit_le hr hu).trans ?_
  calc
    _ ≤ ∑ _d ∈ u.natAbs.divisors, gfac u.natAbs m := by
      refine sum_le_sum fun d hd => ?_
      split
      · rename_i hm
        exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (NeZero.pos m))
          (Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd) hm)
      · exact gcd_nn ..
    _ = _ := by rw [sum_const,nsmul_eq_mul]

namespace Box
variable (p : Box)

lemma tau_n (a : Data B) (ht : Allowance (27*p.X) T) (hn : n ∈ small p.nLen) :
    tau n ≤ T := by
  have hu := ((p.param a).numerator hn).2
  rw [Int.natAbs_mul,a.abs,one_mul,Int.natAbs_natCast] at hu
  exact (p.adm a ht).divisors n (mem_Icc.mp hn).1 hu

lemma zero_each (a : Data B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T)
    (hn : n ∈ small p.nLen) (hs : s ∈ band p.S) (hc : c ∈ active 1 0 p.cLen) (r : ℕ) :
    ‖p.term a n r s c 0‖ ≤ (p.D/(p.S*p.cLen/12) * (2*B 0*(T*gfac n s))) * gfac n c := by
  have h₁ := p.sp
  have h₂ := p.dp
  have h₃ := (p.param a).basic.1
  have h₄ := hB 0
  have h₅ := ht.pos
  have hsc := (sc_range h₃ h₁ hs hc).1
  have hm := (show 0 < p.S*p.cLen/12 by positivity).trans_le hsc
  let : NeZero (s*c) := ⟨(Nat.cast_pos.mp hm).ne'⟩
  by_cases hr : r.Coprime (s*c)
  · have h := ram_gcd hr ((p.param a).numerator hn).1
    rw [Int.natAbs_mul,a.abs,one_mul,Int.natAbs_natCast] at h
    have hh := h.trans (mul_le_mul (p.tau_n a ht hn) (gcd_prod (mem_Icc.mp hn).1 s c)
      (gcd_nn ..) ht.pos.le)
    have hns := gcd_nn n s
    have hnc := gcd_nn n c
    rw [term,harmonic_of_coprime hr,Int.cast_zero,Int.cast_zero,norm_mul,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul (div_le_div_of_nonneg_left h₂.le (by positivity) hsc)
      (mul_le_mul (a.hat_bound ..) hh (norm_nonneg _) (by positivity)) (by positivity)
        (by positivity)).trans_eq ?_
    ring
  · have hns := gcd_nn n s
    have hnc := gcd_nn n c
    rw [term,harmonic,dite_eq_right (fun h => hr h.1),norm_zero]
    positivity

lemma zero_column (a : Data B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T)
    (hn : n ∈ small p.nLen) (hs : s ∈ band p.S) (r : ℕ) :
    ‖p.column a 0 n r s‖ ≤ (48*B 0*T^2*p.D/p.S)*gfac n s := by
  have h₁ := p.sp
  have h₂ := p.dp
  have h₃ := (p.param a).basic.1
  have h₄ := hB 0
  have h₅ := ht.pos
  have hns := gcd_nn n s
  rw [p.col_active]
  refine (norm_sum_le ..).trans ((sum_le_sum fun c hc => p.zero_each a hB ht hn hs hc r).trans ?_)
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (gcd_sum (mem_Icc.mp hn).1 (p.tau_n a ht hn) h₃.le (active_sub ..))
      (by positivity)).trans_eq ?_
  field_simp
  ring

lemma zero_row (a : Data B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T)
    (hn : n ∈ small p.nLen) (r : ℕ) :
    ∑ s ∈ band p.S, ‖p.column a 0 n r s‖^2 ≤ 9216*(B 0)^2*T^5*p.D^2 := by
  have h := gcd_sq_sum (mem_Icc.mp hn).1 (p.tau_n a ht hn) p.sp.le (band_sub p.S)
  have h₁ := p.sp
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h
    (sq_nonneg (48*B 0*T^2*p.D/p.S))).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun s hs => ?_
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (p.zero_column a hB ht hn hs r) 2
  · field_simp
    ring

theorem zero_energy (a : Data B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T) :
    energy p.nLen p.R p.S (p.column a 0) ≤ (loss B T)^2 * p.diagonal := by
  have hn := (p.param a).basic.2.2.1
  have hr := p.rp
  have hd := p.dp
  have ht' := ht.pos
  have h₀ := hB 0
  have h₁ := hB 1
  have h : (192 * lineCost (ctrl B) * T^4)^2 ≥ 55296*(B 0)^2*T^5 := by
    rw [mul_pow _ (T^4),←pow_mul]
    refine mul_le_mul ?_ (pow_le_pow_right₀ ht.one (by norm_num)) (by positivity) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right (show (55296:ℝ) ≤ 576^2 by norm_num)
      (sq_nonneg (B 0))).trans ?_
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by unfold lineCost ctrl; linarith) _
  have hp : 0 ≤ 9216*(B 0)^2*T^5*p.D^2 := by positivity
  refine (upper_sum (range_card hn.le (Subset.rfl : small p.nLen ⊆ Icc 1 ⌊p.nLen⌋₊))
    (mul_nonneg (by positivity : 0 ≤ 2*p.R) hp) (fun _ hnn =>
      upper_sum (range_card (by positivity) (band_sub p.R)) hp
        (fun r _ => p.zero_row a hB ht hnn r))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h p.diag_pos.le)
  rw [nLen_eq,diagonal]
  ring

end Box
end WattSum
end
