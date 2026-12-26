import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band23A

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section PerronPrice. -/
section
namespace FiveCycle.PerronPrice

set_option maxHeartbeats 850000 in
set_option maxRecDepth 8192 in
private theorem powers {B : ℝ} (hb : 2 ≤ B) :
    384*B^704+72*B^304+9984*B^701+79872*B^702+480*B^300 ≤ B^758 := by
  have hb₁ : 1 ≤ B := (by norm_num : (1:ℝ) ≤ 2).trans hb
  have hB : 0 ≤ B := zero_le_one.trans hb₁
  have h₁ : B^304 ≤ B^704 := pow_le_pow_right₀ hb₁ (by decide)
  have h₂ : B^701 ≤ B^704 := pow_le_pow_right₀ hb₁ (by decide)
  have h₃ : B^702 ≤ B^704 := pow_le_pow_right₀ hb₁ (by decide)
  have h₄ : B^300 ≤ B^704 := pow_le_pow_right₀ hb₁ (by decide)
  have hC : (90792:ℝ) ≤ B^20 :=
    (by norm_num : (90792:ℝ) ≤ (2:ℝ)^20).trans (pow_le_pow_left₀ (by norm_num) hb _)
  calc
    _ ≤ 384*B^704+72*B^704+9984*B^704+79872*B^704+480*B^704 := add_le_add (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by norm_num)))
        (mul_le_mul_of_nonneg_left h₂ (by norm_num))) (mul_le_mul_of_nonneg_left h₃ (by norm_num)))
        (mul_le_mul_of_nonneg_left h₄ (by norm_num))
    _ = 90792*B^704 := by ring
    _ ≤ B^20*B^704 := mul_le_mul_of_nonneg_right hC (pow_nonneg hB _)
    _ = B^(20+704) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hb₁ (by decide)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 8192 in
theorem bound {b H : ℕ} (hb : 2 ≤ b) :
    let T := (b:ℝ)^300
    2*(2*(3*(b:ℝ)^4*32*H/T) +
        (3*(b:ℝ)^4*(3*H/(b:ℝ)^1000)*2)*(2*T) +
        ((26*(32*(H:ℝ))/T)*(6*b) + (4*(b:ℝ)*(104*(3*(H:ℝ))/T))*(32*b) +
          12*T*(20*H/(b:ℝ)^1000))) ≤ (H:ℝ)/(b:ℝ)^242 := by
  let B : ℝ := b
  let T := B^300
  have hb₂ : 2 ≤ B := by dsimp [B]; exact_mod_cast hb
  have hB : 0 < B := (by norm_num : (0:ℝ) < 2).trans_le hb₂
  have hR : ((H:ℝ)/B^242)*B^1000 = (H:ℝ)*B^758 := by
    rw [show B^1000 = B^242*B^758 from pow_add B 242 758,
      ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hB.ne')]
  change
    2*(2*(3*B^4*32*H/T) + (3*B^4*(3*H/B^1000)*2)*(2*T) +
        ((26*(32*(H:ℝ))/T)*(6*B) + (4*B*(104*(3*(H:ℝ))/T))*(32*B) +
          12*T*(20*H/B^1000))) ≤ (H:ℝ)/B^242
  apply le_of_mul_le_mul_right _ (pow_pos hB 1000)
  rw [hR]
  calc
    _ = (H:ℝ)*(384*B^704+72*B^304+9984*B^701+79872*B^702+480*B^300) := by
      dsimp only [T]
      field_simp [hB.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (powers hb₂) (Nat.cast_nonneg _)

end FiveCycle.PerronPrice
end

/- Upstream section PerronExtract. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PerronExtract

open FiveCycle.PerronRight FiveCycle.PerronDistance FiveCycle.PerronRect FiveCycle.PerronEnvelope
variable {b H A C y : ℕ} {w : ℕ → ℂ} {B : ℂ → ℂ} {δ : ℝ} {e : ℕ → ℝ}

set_option maxHeartbeats 850000 in
structure Setup (b H : ℕ) (δ : ℝ) (w : ℕ → ℂ) (B : ℂ → ℂ) (e : ℕ → ℝ) : Prop where
  data : Data b H (1+1/(b:ℝ)) w B e
  box : PerronMove.Box B (1-δ) (1+1/(b:ℝ)) ((b:ℝ)^300) (3*(b:ℝ)^4)
  size : 2 ≤ b
  range : 0 < H
  top : 2*H ≤ 2^b
  width : 1/(b:ℝ) ≤ δ
  width' : δ ≤ 1/4
  saving : 1000*Real.log b ≤ δ*Real.log H

set_option maxHeartbeats 850000 in
theorem initial (h : Setup b H δ w B e) (hlo : H ≤ y) (hhi : y ≤ 2*H) :
    2*‖∑ n ∈ Finset.Icc 1 y, w n‖ ≤ (H:ℝ)/(b:ℝ)^242 := by
  let c := 1+1/(b:ℝ)
  let T := (b:ℝ)^300
  have hb := h.size
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have hc' : c ≤ 2 := by unfold c; linarith only [h.width,h.width']
  have ht : 2*c ≤ T := by
    have hh : (4:ℝ) ≤ (b:ℝ)^2 := by nlinarith
    exact (by linarith : 2*c ≤ (b:ℝ)^2).trans (pow_le_pow_right₀ (by linarith) (by decide))
  have hd : 0 ≤ δ := (by positivity : 0 ≤ 1/(b:ℝ)).trans h.width
  obtain ⟨hl,hu,hr,hlog⟩ := PerronHeight.bounds hb h.range h.top hlo hhi
  have hs := PerronHeight.left (by omega : 0 < b) h.range hlo hhi hd h.saving
  have hm := PerronMove.bound h.box (by linarith only [h.width'])
    (by linarith only [hd,show 1 ≤ 1+1/(b:ℝ) from hc])
    (by linarith only [h.width,h.width']) (by positivity) (by positivity) hl hs hr
  have he := total h.data hc hc' ht hu hr hlog
  let v := vert (line B y) c T
  let s := ∑ n ∈ Finset.Icc 1 y, w n
  let p := (2:ℂ)*↑Real.pi
  have hi : ‖s‖ ≤ ‖v‖ + ‖v - s*p‖ := by
    have hh := norm_sub_le v (v-s*p)
    rw [sub_sub_cancel,norm_mul] at hh
    refine le_trans (le_mul_of_one_le_right (norm_nonneg _) ?_) hh
    unfold p
    rw [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
    linarith only [Real.two_le_pi]
  refine le_trans ?_ (PerronPrice.bound (H := H) hb)
  refine mul_le_mul_of_nonneg_left (hi.trans (add_le_add (hm.trans_eq ?_) he)) (by norm_num)
  rw [← mul_assoc (3*(b:ℝ)^4) 32]

set_option maxHeartbeats 850000 in
theorem bound (h : Setup b H δ w B e) (hlo : H ≤ A) (hac : A < C) (hhi : C ≤ 2*H) :
    ‖∑ n ∈ Finset.Ioc A C, w n‖ ≤ (H:ℝ)/(b:ℝ)^242 := by
  have he : Finset.Ioc A C = Finset.Icc 1 C \ Finset.Icc 1 A := by
    ext n
    simp only [Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_Ioc]
    omega
  have hu : Finset.Icc 1 A ⊆ Finset.Icc 1 C := Finset.Icc_subset_Icc le_rfl hac.le
  rw [he,Finset.sum_sdiff_eq_sub hu]
  refine (norm_sub_le _ _).trans ?_
  linarith only [initial h (hlo.trans hac.le) hhi,initial h hlo (hac.le.trans hhi)]

end FiveCycle.PerronExtract
end

/- Upstream section PerronTime. -/
section
open Filter

namespace FiveCycle.PerronTime

set_option maxHeartbeats 850000 in
noncomputable def time (b : ℕ) (k : ℤ) : ℝ :=
  2 * Real.pi * (k : ℝ) / (ArcTask.period b : ℝ)

set_option maxHeartbeats 850000 in
theorem eventual : ∀ᶠ b : ℕ in atTop, ∀ k ∈ ArcGrid.freq (ArcTask.degree b),
    (b : ℝ)^300 + |time b k| ≤ TwistTarget.height b := by
  filter_upwards [SieveDyadic.dominates 8 288, SieveDyadic.dominates 1 300] with b hb hT
  intro k hk
  let X : ℝ := (2 : ℝ)^b
  have hX : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  have hP : (0 : ℝ) < ArcTask.period b := by
    unfold ArcTask.period
    positivity
  have hπ : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_le_four]
  have hkZ : |k| ≤ (ArcTask.degree b : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
  have hkR : |(k : ℝ)| ≤ (ArcTask.degree b : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast hkZ
  have htime : |time b k| ≤ X^2 := calc
    _ = (2 * Real.pi) * |(k : ℝ)| / (ArcTask.period b : ℝ) := by
      rw [time, abs_div, abs_of_pos hP, abs_mul,
        abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
    _ ≤ 8 * (ArcTask.degree b : ℝ) / (ArcTask.period b : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul hπ hkR (abs_nonneg _) (by norm_num)) hP.le
    _ = X * (8 * (b : ℝ)^288) := by
      apply (div_eq_iff hP.ne').2
      unfold ArcTask.degree X
      push_cast
      ring
    _ ≤ X^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hb hX₀
  have hT' : (b : ℝ)^300 ≤ X := by simpa only [one_mul] using hT
  have hTx : (b : ℝ)^300 ≤ X^2 :=
    hT'.trans (by rw [pow_two]; exact le_mul_of_one_le_right hX₀ hX)
  change (b : ℝ)^300 + |time b k| ≤ 2 * X^2
  exact (add_le_add hTx htime).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem rot {H n : ℕ} (hH : 0 < H) (hn : 0 < n) (b : ℕ) (k : ℤ) :
    SignalPhase.rot (ArcTask.period b) H k n =
      TwistSeries.spin (time b k) H * TwistSeries.spin (-(time b k)) n := by
  have hHR : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold SignalPhase.rot ArcNode.e TwistSeries.spin time
  rw [← Complex.exp_add, Real.log_div hnR hHR]
  congr 1
  push_cast
  ring

end FiveCycle.PerronTime
end

/- Upstream section SievePowers. -/
section
open scoped Classical

namespace FiveCycle.SievePowers

theorem count {a b Y k : ℕ} (hb : b ≤ Y) (hk : Y ≤ 2^k) :
    ((Finset.Ioc a b).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤ Nat.sqrt Y * k := by
  let S := (Finset.Ioc 0 (Nat.sqrt Y)) ×ˢ (Finset.Ioc 0 k)
  let power (x : ℕ × ℕ) := x.1 ^ x.2
  have hsub : ((Finset.Ioc a b).filter fun n => IsPrimePow n ∧ ¬ n.Prime) ⊆ S.image power := by
    intro n hn
    obtain ⟨hnI, hnp, hnPrime⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, j, hp, hj, he⟩ := (isPrimePow_nat_iff n).mp hnp
    have hj2 : 2 ≤ j := by
      by_contra! h
      have hj1 : j = 1 := by omega
      apply hnPrime
      rwa [← he, hj1, pow_one]
    have hbound : p ^ j ≤ Y := he ▸ ((Finset.mem_Ioc.mp hnI).2.trans hb)
    have hbase : p ≤ Nat.sqrt Y :=
      Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hp.one_lt.le hj2).trans hbound)
    have hexp : j ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hp.two_le j).trans (hbound.trans hk))
    exact Finset.mem_image.mpr ⟨(p,j),
      Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos,hbase⟩,
        Finset.mem_Ioc.mpr ⟨hj,hexp⟩⟩, he⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp [S, Finset.card_product]

end FiveCycle.SievePowers
end

/- Upstream section PerronPower. -/
section
open scoped BigOperators Classical ArithmeticFunction
open ArithmeticFunction

namespace FiveCycle.PerronPower

set_option maxHeartbeats 850000 in
private theorem root_le {b H : ℕ} (hb : 2 ≤ b) (hsize : b^1000 ≤ H) :
    Nat.sqrt (2*H) * b^244 ≤ H := by
  have hb₁ : 1 ≤ b := by omega
  have hroom : 2*b^(244*2) ≤ H := calc
    _ ≤ b * b^(244*2) := Nat.mul_le_mul_right _ hb
    _ = b^(1+244*2) := by rw [pow_add, pow_one]
    _ ≤ b^1000 := Nat.pow_le_pow_right hb₁ (by decide)
    _ ≤ H := hsize
  apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
  rw [mul_pow, ← pow_mul]
  calc
    _ ≤ (2*H) * b^(244*2) := Nat.mul_le_mul_right _ (Nat.sqrt_le' _)
    _ = H * (2*b^(244*2)) := by ring
    _ ≤ H^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ hroom

set_option maxHeartbeats 850000 in
theorem bound {b H A C w : ℕ} (hb : 2 ≤ b) (hsize : b^1000 ≤ H) (hw : w < H)
    (ha : H ≤ A) (hc : C ≤ 2*H) (htop : 2*H ≤ 2^b) :
    (∑ n ∈ Finset.Ioc A C, |Λ n - MassConvolution.P w n|) ≤ (H : ℝ)/(b : ℝ)^242 := by
  let T := (Finset.Ioc A C).filter (fun n => IsPrimePow n ∧ ¬n.Prime)
  have he : (∑ n ∈ Finset.Ioc A C, |Λ n - MassConvolution.P w n|) = ∑ n ∈ T, Λ n := by
    unfold T
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hwin : w < n := hw.trans (ha.trans_lt (Finset.mem_Ioc.mp hn).1)
    by_cases hprime : n.Prime
    · simp [MassConvolution.P, hprime, hwin, vonMangoldt_apply_prime hprime]
    · by_cases hpow : IsPrimePow n
      · simp [MassConvolution.P, hprime, hpow, abs_of_nonneg vonMangoldt_nonneg]
      · simp [MassConvolution.P, hprime, hpow, vonMangoldt_eq_zero_iff.mpr hpow]
  have hb₀ : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hcount : (T.card : ℝ) ≤ (Nat.sqrt (2*H) : ℝ) * b := by
    exact_mod_cast (SievePowers.count (a := A) hc htop)
  have hroot : (Nat.sqrt (2*H) : ℝ) * (b : ℝ)^244 ≤ H := by
    exact_mod_cast root_le hb hsize
  rw [he]
  calc
    _ ≤ ∑ _n ∈ T, (b : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
      have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le A).trans_lt hl
      have hu' : (n : ℝ) ≤ (2 : ℝ)^b := by exact_mod_cast (hu.trans (hc.trans htop))
      exact vonMangoldt_le_log.trans (calc
        Real.log n ≤ Real.log ((2 : ℝ)^b) := Real.log_le_log hn₀ hu'
        _ = (b : ℝ) * Real.log 2 := Real.log_pow _ _
        _ ≤ b := mul_le_of_le_one_right hb₀.le SieveDyadic.log_bounds.2)
    _ = (T.card : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.sqrt (2*H) : ℝ) * b) * b := mul_le_mul_of_nonneg_right hcount hb₀.le
    _ ≤ (H : ℝ) / (b : ℝ)^242 := by
      apply (le_div_iff₀ (pow_pos hb₀ _)).2
      calc
        _ = (Nat.sqrt (2*H) : ℝ) * (b : ℝ)^244 := by ring
        _ ≤ H := hroot

end FiveCycle.PerronPower
end

/- Upstream section PerronReplace. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PerronReplace

open scoped ArithmeticFunction
open FiveCycle.MassConvolution FiveCycle.TwistSeries FiveCycle.PerronTime

variable {b H A C w f : ℕ} {δ : ℝ} {B : ℂ → ℂ} {g : ℕ → ℝ}
  {χ : DirichletCharacter ℂ f} {k : ℤ}

set_option maxHeartbeats 850000 in
noncomputable def coeff (g : ℕ → ℝ) (χ : DirichletCharacter ℂ f) (t : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ↑(Λ n - g n) * χ n * spin (-t) n

set_option maxHeartbeats 850000 in
noncomputable def error (w : ℕ) (g : ℕ → ℝ) (n : ℕ) :=
  |g n - U w n (SlotPrice.C w)|

set_option maxHeartbeats 850000 in
theorem point {n : ℕ} (hH : 0 < H) (hn : 0 < n) :
    ‖(ShiftTriangle.delta w (SlotPrice.C w) n:ℂ) * SignalPhase.rot (ArcTask.period b) H k n *
      χ n - spin (time b k) H * coeff g χ (time b k) n‖ ≤ |Λ n - P w n| + error w g n := by
  let r := (P w n - Λ n) + (g n - U w n (SlotPrice.C w))
  rw [PerronTime.rot hH hn,coeff,if_neg hn.ne']
  simp only [ShiftTriangle.delta,Pi.sub_apply]
  rw [show (↑(P w n - U w n (SlotPrice.C w)):ℂ) * (spin (time b k) H * spin (-time b k) n) *
        χ n - spin (time b k) H * (↑(Λ n - g n) * χ n * spin (-time b k) n) =
      (r:ℂ) * χ n * spin (time b k) H * spin (-time b k) n by unfold r; push_cast; ring]
  rw [norm_mul,norm_mul,norm_mul,norm_spin,norm_spin,mul_one,mul_one,Complex.norm_real,
    Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans ?_
  unfold r error
  rw [abs_sub_comm (Λ n)]
  exact abs_add_le _ _

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
private theorem price (hb : 2 ≤ b) :
    H/(b:ℝ)^242 + 20*H/(b:ℝ)^1000 + H/(b:ℝ)^242 ≤ H/(b:ℝ)^240 := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0:ℝ) < b := by linarith
  have h : (20:ℝ) ≤ (b:ℝ)^758 :=
    (by norm_num : (20:ℝ) ≤ 2^5).trans ((pow_le_pow_left₀ (by norm_num) hb' 5).trans
      (pow_le_pow_right₀ (by linarith) (by decide)))
  have he : 20*H/(b:ℝ)^1000 ≤ H/(b:ℝ)^242 := by
    rw [show 1000 = 758+242 by decide,pow_add,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
      (by rw [mul_comm (H:ℝ)]; exact mul_le_mul_of_nonneg_right h (by positivity))) (by positivity)
  have hc : 3*(H/(b:ℝ)^242) ≤ H/(b:ℝ)^240 := by
    rw [show 242 = 2+240 by decide,pow_add,← div_div,← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
      (by rw [mul_comm (H:ℝ)]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)))
      (by positivity)
  linarith only [he,hc]

set_option maxHeartbeats 850000 in
theorem bound (h : PerronExtract.Setup b H δ (coeff g χ (time b k)) B (error w g))
    (hsize : b^1000 ≤ H) (hw : w < H) (ha : H ≤ A) (hac : A < C) (hc : C ≤ 2*H) :
    ‖∑ n ∈ Finset.Ioc A C, (ShiftTriangle.delta w (SlotPrice.C w) n:ℂ) *
        SignalPhase.rot (ArcTask.period b) H k n * χ n‖ ≤ H/(b:ℝ)^240 := by
  let S := Finset.Ioc A C
  let F (n : ℕ) := (ShiftTriangle.delta w (SlotPrice.C w) n:ℂ) *
        SignalPhase.rot (ArcTask.period b) H k n * χ n
  let G := coeff g χ (time b k)
  let u := spin (time b k) H
  have he : ∑ n ∈ S, error w g n ≤ 20*H/(b:ℝ)^1000 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => h.data.pos n)) h.data.sum
    intro n hn
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have h₁ : ‖(∑ n ∈ S, F n) - u * ∑ n ∈ S, G n‖ ≤ H/(b:ℝ)^242 + 20*H/(b:ℝ)^1000 := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n hn =>
      point (w:=w) (g:=g) (χ:=χ) (k:=k) (b:=b) h.range
        (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1))).trans ?_)
    rw [Finset.sum_add_distrib]
    exact add_le_add (PerronPower.bound h.size hsize hw ha hc h.top) he
  have h₂ : ‖u * ∑ n ∈ S, G n‖ ≤ H/(b:ℝ)^242 := by
    rw [norm_mul,norm_spin,one_mul]
    exact PerronExtract.bound h ha hac hc
  have hi := norm_add_le ((∑ n ∈ S, F n) - u * ∑ n ∈ S, G n) (u * ∑ n ∈ S, G n)
  rw [sub_add_cancel] at hi
  exact hi.trans ((add_le_add h₁ h₂).trans (price h.size))

end FiveCycle.PerronReplace
end

/- Upstream section BalanceInput. -/
section
open scoped BigOperators Classical

namespace FiveCycle.BalanceInput

open scoped ArithmeticFunction
open FiveCycle.PerronReplace FiveCycle.PerronRight FiveCycle.BalanceWave FiveCycle.BalanceStrip FiveCycle.BalanceMass
open DirichletCharacter

variable {b D q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
  {t : ℝ} {g : ℕ → ℝ} {A : ℂ → ℂ}

omit [NeZero q] in
set_option maxHeartbeats 850000 in
theorem mass (hg : ∀ n, 0 ≤ g n) (n : ℕ) :
    PerronRight.mass (coeff g χ t) (1+1/(b:ℝ)) n ≤ adm b g n := by
  by_cases hn : n = 0
  · simp [hn,PerronRight.mass,coeff,adm]
  simp only [PerronRight.mass,coeff,adm,if_neg hn,norm_mul,TwistSeries.norm_spin,
    mul_one,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
    ?_) (by positivity)
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    abs_of_nonneg (hg n)])

set_option maxHeartbeats 850000 in
theorem identity (hχ : χ.IsPrimitive) (hA : Poly D b χ A) (he : Expands χ g A)
    (t : ℝ) {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun n => coeff g χ t n * Complex.exp (-z * ↑(Real.log n)))
      (series χ A (z-t*Complex.I)) := by
  have ht : 1 < (z-t*Complex.I).re := by simpa using hz
  rw [right hχ hA ht]
  refine ((mangoldt χ ht).sub (he _ ht)).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn,coeff,wave]
  simp only [coeff,wave,if_neg hn,TwistSeries.spin,Complex.ofReal_neg,Complex.ofReal_sub]
  rw [show -(z-t*Complex.I) * (Real.log n:ℂ) =
    -↑(Real.log n) * (-↑t*Complex.I) + -z * (Real.log n:ℂ) by ring,Complex.exp_add]
  ring

set_option maxHeartbeats 850000 in
theorem input {P : ℂ → ℂ} (hb : 2 ≤ b) (hw : 1/(b:ℝ) ≤ TwistPrice.width D b)
    (hr : Radius b) (hg : ∀ n, 0 ≤ g n)
    (hp : Poly D b (1 : DirichletCharacter ℂ 1) P)
    (hpe : Expands (1 : DirichletCharacter ℂ 1) g P)
    (hχ : χ.IsPrimitive) (hA : Poly D b χ A) (he : Expands χ g A) (t : ℝ) :
    Input (coeff g χ t) (fun z => series χ A (z-t*Complex.I)) (1+1/(b:ℝ)) ∧
    (∑' n, PerronRight.mass (coeff g χ t) (1+1/(b:ℝ)) n) ≤ 6*(b:ℝ) := by
  obtain ⟨R,hR,hle⟩ := major hb hw hr hp hpe
  have hh := mass (χ:=χ) (t:=t) (b:=b) hg
  have hs := Summable.of_nonneg_of_le (fun n => by unfold PerronRight.mass; positivity) hh hR.summable
  refine ⟨⟨by simp [coeff],hs,?_⟩,(hs.tsum_le_tsum hh hR.summable).trans (hR.tsum_eq.le.trans hle)⟩
  intro u
  apply identity hχ hA he
  simp
  omega

end FiveCycle.BalanceInput
end

/- Upstream section BalanceCount. -/
section
open scoped BigOperators Classical
open FiveCycle.ShortJoin FiveCycle.ShortPair FiveCycle.ShortCount FiveCycle.PrimeModel

namespace FiveCycle.BalanceCount

set_option maxHeartbeats 850000 in
theorem interval {w D u v : ℕ} (F : Family) (hi : inside F (PrimeMask.mask 1 w))
    (hl : level F D) (huv : u ≤ v) :
    |(∑ n ∈ Finset.Ioc u v, eval F (test Nat.primeFactors n)) -
      ((v : ℝ)-u) * eval F inv| ≤ D := by
  let a : Pack (PrimeMask.mask 1 w) D w :=
    ⟨F, ∅, hi, by simp [inside], by simp, hl, by simp [level]⟩
  have he := PrimeSift.error 0 a huv (by decide : 0 < (1 : ℕ))
  have hbase : PrimeSift.base u v 1 0 = Finset.Ioc u v := by
    ext n
    simp [PrimeSift.base, Nat.ModEq, Nat.mod_one]
  simp only [hbase, PrimeSift.scale, Nat.cast_one, div_one] at he
  have h := (ShortCount.discrepancy F (price (Finset.Ioc u v) (fun _ => 1) Nat.primeFactors)
    inv ((v : ℝ)-u)).trans he
  simpa only [ShortCount.expand, one_mul] using h

set_option maxHeartbeats 850000 in
theorem upto {w D : ℕ} (F : Family) (hi : inside F (PrimeMask.mask 1 w))
    (hl : level F D) (L : ℕ) :
    |(∑ n ∈ Finset.Icc 1 L, eval F (test Nat.primeFactors n)) - (L : ℝ) * eval F inv| ≤ D := by
  have h : Finset.Ioc 0 L = Finset.Icc 1 L := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  simpa only [h, Nat.cast_zero, sub_zero] using interval F hi hl (Nat.zero_le L)

end FiveCycle.BalanceCount
end

/- Upstream section BalancePack. -/
section
open scoped BigOperators Classical
open FiveCycle.ShortJoin FiveCycle.ShortPair FiveCycle.ShortCount FiveCycle.PrimeModel

namespace FiveCycle.BalancePack

variable {w M : ℕ} (a : Pack (PrimeMask.mask 1 w) M w)

set_option maxHeartbeats 850000 in
noncomputable def smooth (n : ℕ) : ℝ :=
  eval a.U (test Nat.primeFactors n) / eval a.U inv

set_option maxHeartbeats 850000 in
private theorem inv_sandwich (ha : ShortRange.Valid a) : Sandwich a inv :=
  ha inv (fun _ hi => ⟨(PrimeMask.limits hi).1, (PrimeMask.limits hi).2.1.trans (by norm_num)⟩)

set_option maxHeartbeats 850000 in
private theorem test_sandwich (ha : ShortRange.Valid a) (n : ℕ) :
    Sandwich a (test Nat.primeFactors n) :=
  ha _ (fun i _ => by unfold test; split <;> norm_num)

set_option maxHeartbeats 850000 in
private theorem mask_eq (w : ℕ) : PrimeMask.mask 1 w = MassRough.small w := by
  ext p
  rw [PrimeMask.mem, MassRough.small, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hw, _⟩
    exact ⟨⟨hp.pos, hw⟩, hp⟩
  · rintro ⟨⟨_, hw⟩, hp⟩
    exact ⟨hp, hw, fun h => hp.ne_one (Nat.eq_one_of_dvd_one h)⟩

set_option maxHeartbeats 850000 in
theorem lower (ha : ShortRange.Valid a) : MassClass.V w ≤ eval a.U inv :=
  (inv_sandwich a ha).hi

set_option maxHeartbeats 850000 in
theorem nonneg (ha : ShortRange.Valid a) (n : ℕ) : 0 ≤ smooth a n := by
  have hs := test_sandwich a ha n
  have hi := inv_sandwich a ha
  exact div_nonneg (hs.pos.trans hs.hi) (hi.pos.trans hi.hi)

set_option maxHeartbeats 850000 in
theorem bound (hw : 1 < w) (ha : ShortRange.Valid a) {e : ℝ} (he : Error a inv e)
    (he₀ : 0 ≤ e) (he₁ : e ≤ 1/2) (L : ℕ) :
    (∑ n ∈ Finset.Icc 1 L, |smooth a n - MassConvolution.U w n (SlotPrice.C w)|) ≤
      3 * e * L + 2 * ((M : ℝ)*w/MassClass.V w) := by
  let V := MassClass.V w
  let Q := eval a.U inv
  let E := (M : ℝ)*w/V
  let f (n : ℕ) := test Nat.primeFactors n
  let R (n : ℕ) := model (PrimeMask.mask 1 w) (f n)
  let eu (n : ℕ) := eval a.U (f n)
  let eb (n : ℕ) := eval a.B (f n)
  have hV : 0 < V := (SlotEuler.upper hw).1
  have hVQ : V ≤ Q := lower a ha
  have hQ : 0 < Q := hV.trans_le hVQ
  have he' : -eval a.B inv ≤ e*Q := he
  have hgap : (Q-V)/Q ≤ e :=
    (div_le_iff₀ hQ).2 ((inv_sandwich a ha).lo.trans he')
  have hQ₂ : Q ≤ 2*V := by
    have hg : Q-V ≤ e*Q := (inv_sandwich a ha).lo.trans he'
    have hm := mul_le_mul_of_nonneg_right he₁ hQ.le
    linarith only [hg, hm]
  have hR (n : ℕ) : MassConvolution.U w n (SlotPrice.C w) = R n / V := by
    unfold MassConvolution.U SlotPrice.C R f
    rw [← mask_eq, ShortCount.avoid]
    split <;> simp [V]
  have hpoint (n : ℕ) :
      |smooth a n - MassConvolution.U w n (SlotPrice.C w)| ≤ -eb n/Q + e*(eu n/V) := by
    have hs := test_sandwich a ha n
    have hu : 0 ≤ (eu n - R n)/Q := div_nonneg (sub_nonneg.mpr hs.hi) hQ.le
    have hv : 0 ≤ ((Q-V)/Q)*(R n/V) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hVQ) hQ.le) (div_nonneg hs.pos hV.le)
    rw [hR]
    change |eu n/Q - R n/V| ≤ _
    have hid : eu n/Q - R n/V = (eu n - R n)/Q - ((Q-V)/Q)*(R n/V) := by
      field_simp [hQ.ne', hV.ne']
      ring
    rw [hid]
    refine (abs_le.mpr ⟨?_, ?_⟩).trans (add_le_add
      (div_le_div_of_nonneg_right hs.lo hQ.le) (mul_le_mul hgap
        (div_le_div_of_nonneg_right hs.hi hV.le) (div_nonneg hs.pos hV.le) he₀))
    · linarith only [hu]
    · linarith only [hv]
  have hwnd : (1 : ℝ) ≤ w := by exact_mod_cast hw.le
  have hmassU : (∑ n ∈ Finset.Icc 1 L, eu n) ≤ 2*(L : ℝ)*V + (M : ℝ)*w := by
    have h := (abs_le.mp (BalanceCount.upto a.U a.iu a.lu L)).2
    change (∑ n ∈ Finset.Icc 1 L, eu n) - (L : ℝ)*Q ≤ M at h
    have hm := mul_le_mul_of_nonneg_left hQ₂ (Nat.cast_nonneg L)
    have hMw := le_mul_of_one_le_right (Nat.cast_nonneg M) hwnd
    linarith only [h, hm, hMw]
  have hmassB : -(∑ n ∈ Finset.Icc 1 L, eb n) ≤ e*Q*L + (M : ℝ)*w := by
    have h := (abs_le.mp (BalanceCount.upto a.B a.ib a.lb L)).1
    push_cast at h
    change -((M : ℝ)*w) ≤ (∑ n ∈ Finset.Icc 1 L, eb n) - (L : ℝ)*eval a.B inv at h
    have hm := mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg L)
    linarith only [h, hm]
  have hsumU : (∑ n ∈ Finset.Icc 1 L, e*(eu n/V)) ≤ 2*e*L + e*E := by
    rw [← Finset.mul_sum, ← Finset.sum_div]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmassU hV.le) he₀).trans_eq ?_
    dsimp only [E]
    field_simp [hV.ne']
  have hsumB : (∑ n ∈ Finset.Icc 1 L, -eb n/Q) ≤ e*L + E := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    calc
      _ ≤ (e*Q*L + (M : ℝ)*w)/Q := div_le_div_of_nonneg_right hmassB hQ.le
      _ = e*L + (M : ℝ)*w/Q := by
        field_simp [hQ.ne']
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg w)) hV hVQ)
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 L, (-eb n/Q + e*(eu n/V)) :=
      Finset.sum_le_sum fun n _ => hpoint n
    _ ≤ (e*L + E) + (2*e*L + e*E) := by
      rw [Finset.sum_add_distrib]
      exact add_le_add hsumB hsumU
    _ ≤ 3*e*L + 2*E := by
      have hE : 0 ≤ E := div_nonneg (by positivity) hV.le
      have hm := mul_le_mul_of_nonneg_right (show e ≤ 1 by linarith only [he₁]) hE
      linarith only [hm]

end FiveCycle.BalancePack
end

/- Upstream section BalanceLocal. -/
section
open scoped BigOperators Classical ArithmeticFunction
open ArithmeticFunction

namespace FiveCycle.BalanceLocal

set_option maxHeartbeats 850000 in
private theorem log_le {b H n : ℕ} (hb : 2 ≤ b) (ht : 2*H ≤ 2^b)
    (hn : 0 < n) (hu : n ≤ 6*H) : Real.log (n : ℝ) ≤ 3*(b : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have htop : n ≤ 3*2^b := by
    exact hu.trans ((show 6*H = 3*(2*H) by ring).trans_le (Nat.mul_le_mul_left 3 ht))
  have htopR : (n : ℝ) ≤ 3*(2 : ℝ)^b := by exact_mod_cast htop
  calc
    _ ≤ Real.log (3*(2 : ℝ)^b) := Real.log_le_log hnR htopR
    _ = Real.log 3 + (b : ℝ)*Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    _ ≤ 3*(b : ℝ) := by
      have h₃ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      have h₂ := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) b) SieveDyadic.log_bounds.2
      linarith only [hbR, h₃, h₂]

set_option maxHeartbeats 850000 in
theorem data {b H M w q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {t e : ℝ} {B : ℂ → ℂ} (a : ShortPair.Pack (PrimeMask.mask 1 w) M w)
    (hb : 2 ≤ b) (hw : 1 < w) (ha : ShortRange.Valid a)
    (he : ShortPair.Error a PrimeModel.inv e) (he₀ : 0 ≤ e)
    (he₁ : e ≤ 1/(b : ℝ)^1000) (ht : 2*H ≤ 2^b)
    (hc : 1/MassClass.V w ≤ (b : ℝ))
    (hm : (M : ℝ)*w/MassClass.V w ≤ (H : ℝ)/(b : ℝ)^1000)
    (hi : PerronRight.Input (PerronReplace.coeff (BalancePack.smooth a) χ t) B (1+1/(b : ℝ)))
    (hs : (∑' n, PerronRight.mass (PerronReplace.coeff (BalancePack.smooth a) χ t)
      (1+1/(b : ℝ)) n) ≤ 6*(b : ℝ)) :
    PerronEnvelope.Data b H (1+1/(b : ℝ)) (PerronReplace.coeff (BalancePack.smooth a) χ t) B
      (PerronReplace.error w (BalancePack.smooth a)) := by
  refine ⟨hi, hs, fun n => abs_nonneg _, ?_, ?_⟩
  · intro n hn
    obtain ⟨hn₀, hn₁⟩ := Finset.mem_Icc.mp hn
    have hΛ₀ : 0 ≤ Λ n := vonMangoldt_nonneg
    have hΛ : Λ n ≤ 3*(b : ℝ) := vonMangoldt_le_log.trans (log_le hb ht hn₀ hn₁)
    have hU : MassConvolution.U w n (SlotPrice.C w) ≤ (b : ℝ) := by
      unfold MassConvolution.U
      split
      · exact hc
      · positivity
    have hSmooth : BalancePack.smooth a n ≤ (b : ℝ) +
        PerronReplace.error w (BalancePack.smooth a) n := by
      unfold PerronReplace.error
      linarith only [hU, le_abs_self (BalancePack.smooth a n -
        MassConvolution.U w n (SlotPrice.C w))]
    have hSmooth₀ := BalancePack.nonneg a ha n
    rw [PerronReplace.coeff, if_neg (Nat.ne_of_gt hn₀), norm_mul, TwistSeries.norm_spin,
      mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans ?_
    exact abs_le.mpr ⟨by linarith only [hΛ₀, hSmooth],
      by linarith only [hΛ, hSmooth₀, show 0 ≤ PerronReplace.error w (BalancePack.smooth a) n
        from abs_nonneg _, Nat.cast_nonneg (α := ℝ) b]⟩
  · have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have hpow : (2 : ℝ) ≤ (b : ℝ)^1000 := hbR.trans (by
      simpa only [pow_one] using (pow_le_pow_right₀ (by linarith only [hbR] : (1 : ℝ) ≤ b)
        (by decide : 1 ≤ 1000)))
    have he₂ : e ≤ 1/2 := he₁.trans (one_div_le_one_div_of_le (by norm_num) hpow)
    have heSum := BalancePack.bound a hw ha he he₀ he₂ (6*H)
    push_cast at heSum
    have hE := mul_le_mul_of_nonneg_right he₁ (show 0 ≤ 18*(H : ℝ) by positivity)
    change (∑ n ∈ Finset.Icc 1 (6*H), |BalancePack.smooth a n -
      MassConvolution.U w n (SlotPrice.C w)|) ≤ _
    refine heSum.trans (calc
      _ = e*(18*(H : ℝ)) + 2*((M : ℝ)*w/MassClass.V w) := by ring
      _ ≤ (1/(b : ℝ)^1000)*(18*(H : ℝ)) + 2*((H : ℝ)/(b : ℝ)^1000) := add_le_add hE (mul_le_mul_of_nonneg_left hm (by norm_num))
      _ = _ := by ring)

end FiveCycle.BalanceLocal
end

/- Upstream section BalanceDepth. -/
section
namespace FiveCycle.BalanceDepth

set_option maxHeartbeats 850000 in
def depth (v : ℕ) : ℕ := 216 + 2000*v

set_option maxHeartbeats 850000 in
theorem depth_even (v : ℕ) : Even (depth v) := by
  refine ⟨108 + 1000*v, ?_⟩
  unfold depth
  omega

set_option maxHeartbeats 850000 in
theorem log_cutoff (v : ℕ) : Real.log (↑(2^v : ℕ) : ℝ) ≤ v := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg v) SieveDyadic.log_bounds.2

set_option maxHeartbeats 850000 in
theorem fee {b v : ℕ} (hb : 0 < b) (hhi : b ≤ 2^(4*v)) :
    ShortTail.fee (depth v) ≤ 1/(b : ℝ)^1000 := by
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast hb
  have hhiR : (b : ℝ) ≤ (2 : ℝ)^(4*v) := by exact_mod_cast hhi
  have hpow : (b : ℝ)^1000 ≤ (4 : ℝ)^(2000*v) := calc
    _ ≤ ((2 : ℝ)^(4*v))^1000 := pow_le_pow_left₀ hb₀.le hhiR _
    _ = ((2 : ℝ)^2)^(2000*v) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega
    _ = _ := by norm_num
  have h216 : Real.exp 216 ≤ (4 : ℝ)^216 := calc
    _ = (Real.exp 1)^216 := by
      rw [← Real.exp_nat_mul]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le SieveDyadic.exp_bounds.2 _
  unfold ShortTail.fee
  apply (div_le_div_iff₀ (by positivity) (pow_pos hb₀ _)).2
  calc
    _ ≤ (4 : ℝ)^216 * (4 : ℝ)^(2000*v) :=
      mul_le_mul h216 hpow (pow_nonneg hb₀.le _) (by positivity)
    _ = _ := by rw [depth, pow_add, one_mul]

set_option maxHeartbeats 850000 in
theorem width {b d v : ℕ} (hv : 1 ≤ v) (hvD : 10^9*d ≤ v) (hlo : v^4 ≤ b)
    (hhi : b ≤ 2^(4*v)) :
    2 * TwistPrice.width (10000*d) b *
      Real.log (↑((2^v)^(2*depth v+4) : ℕ) : ℝ) ≤ Real.log 2 := by
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hb : 1 ≤ b := (Nat.one_le_pow _ _ hv).trans hlo
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hloR : (v : ℝ)^4 ≤ b := by exact_mod_cast hlo
  have hvDR : (720000000 : ℝ)*d ≤ v := by
    exact_mod_cast (show 720000000*d ≤ v from
      (Nat.mul_le_mul_right d (by decide : 720000000 ≤ 10^9)).trans hvD)
  have hhiR : (b : ℝ) ≤ (2 : ℝ)^(4*v) := by exact_mod_cast hhi
  have hlogB₀ : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb)
  have hlogB : Real.log b ≤ 4*(v : ℝ) := calc
    _ ≤ Real.log ((2 : ℝ)^(4*v)) := Real.log_le_log hb₀ hhiR
    _ = (4*(v : ℝ))*Real.log 2 := by rw [Real.log_pow]; push_cast; norm_num
    _ ≤ _ := mul_le_of_le_one_right (by positivity) SieveDyadic.log_bounds.2
  let J := Real.log (↑((2^v)^(2*depth v+4) : ℕ) : ℝ)
  have hJ₀ : 0 ≤ J := by
    unfold J
    push_cast
    apply Real.log_nonneg
    exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hr : (↑(2*depth v+4 : ℕ) : ℝ) ≤ 4500*(v : ℝ) := by
    exact_mod_cast (show 2*depth v+4 ≤ 4500*v by unfold depth; omega)
  have hJ : J ≤ 4500*(v : ℝ)^2 := calc
    _ = (↑(2*depth v+4 : ℕ) : ℝ) * Real.log (↑(2^v : ℕ) : ℝ) := by
      unfold J
      rw [Nat.cast_pow, Real.log_pow]
    _ ≤ (4500*(v : ℝ)) * v :=
      mul_le_mul hr (log_cutoff v) (Real.log_nonneg (by
        exact_mod_cast (Nat.one_le_pow v 2 (by decide)))) (by positivity)
    _ = _ := by ring
  have hm : 2*(10000*(d : ℝ))*(4*(v : ℝ))*(4500*(v : ℝ)^2) ≤ (b : ℝ)/2 := calc
    _ = ((720000000*(d : ℝ))*(v : ℝ)^3)/2 := by ring
    _ ≤ ((v : ℝ)^4)/2 := by
      rw [show (v : ℝ)^4 = v*(v : ℝ)^3 by rw [pow_succ']]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hvDR (by positivity)) (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_right hloR (by norm_num)
  change 2 * TwistPrice.width (10000*d) b * J ≤ Real.log 2
  unfold TwistPrice.width
  push_cast
  calc
    _ = (2 * (10000*(d : ℝ)) * Real.log b * J) / b := by ring
    _ ≤ (2 * (10000*(d : ℝ)) * (4*(v : ℝ)) * (4500*(v : ℝ)^2)) / b := by
      apply div_le_div_of_nonneg_right _ hb₀.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlogB (by positivity)) hJ hJ₀ (by positivity)
    _ ≤ 1/2 := (div_le_iff₀ hb₀).2 (by linarith only [hm])
    _ ≤ _ := SieveDyadic.log_bounds.1

set_option maxHeartbeats 850000 in
theorem size {b d v : ℕ} (hd : 0 < d) (hv : 1 ≤ v) (hvD : 10^9*d ≤ v)
    (hlo : v^4 ≤ b) (hhi : b ≤ 2^(4*v)) :
    2^v < 2^(b/d) ∧ (2^v)^(2*depth v+5)*(196*v)*b^1000 ≤ 2^(b/d) := by
  have hroom : 8633*v^2 ≤ b/d := (Nat.le_div_iff_mul_le hd).2 (calc
    _ = (8633*d)*v^2 := by ring
    _ ≤ v*v^2 := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right d (by decide : 8633 ≤ 10^9)).trans hvD)
    _ = v^3 := by ring
    _ ≤ v^4 := Nat.pow_le_pow_right hv (by decide)
    _ ≤ _ := hlo)
  have hsmall : v < 8633*v^2 := by
    have hv₂ : v ≤ v^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact hv₂.trans_lt (by nlinarith only [show 1 ≤ v^2 by exact Nat.one_le_pow _ _ hv])
  refine ⟨(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (hsmall.trans_le hroom), ?_⟩
  have hb' : b^1000 ≤ 2^(4000*v) := calc
    _ ≤ (2^(4*v))^1000 := Nat.pow_le_pow_left hhi _
    _ = _ := by rw [← pow_mul]; congr 1; omega
  calc
    _ ≤ (2^v)^(2*depth v+5) * 2^(196*v) * 2^(4000*v) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) hb'
    _ = 2^(v*(2*depth v+5)+196*v+4000*v) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2^(8633*v^2) := by
      apply Nat.pow_le_pow_right (by decide)
      unfold depth
      have hv₂ : v ≤ v^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      nlinarith only [hv₂]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hroom

end FiveCycle.BalanceDepth
end

/- Upstream section BalanceScale. -/
section
open Filter

namespace FiveCycle.BalanceScale

set_option maxHeartbeats 850000 in
theorem eventual {s d : ℕ} (hs : 100 ≤ s) (hd : 8 ≤ d) :
    ∀ᶠ m : ℕ in atTop,
      let b := BoxDyadic.bits s m
      let v := SlotCut.index s m
      let w := SlotCut.W s m
      ∃ r : ℕ, Even r ∧ 1 < w ∧ 10^6 ≤ v ∧
        ShortTail.fee r ≤ 1/(b : ℝ)^1000 ∧
        2 * TwistPrice.width (10000*d) b * Real.log (↑(w^(2*r+4) : ℕ) : ℝ) ≤ Real.log 2 ∧
        ∀ H : ℕ, 2^(b/d) ≤ H →
          w < H ∧ (↑(w^(2*r+4) : ℕ) : ℝ)*w/MassClass.V w ≤ (H : ℝ)/(b : ℝ)^1000 := by
  let T := max (10^6 : ℕ) (10^9*d)
  filter_upwards [eventually_ge_atTop (T^4)] with m hm
  let b := BoxDyadic.bits s m
  let v := SlotCut.index s m
  let w := SlotCut.W s m
  let r := BalanceDepth.depth v
  have hs₀ : 0 < s := by omega
  have hmb : m ≤ b := Nat.le_mul_of_pos_left _ (show 0 < 24*s*s by positivity)
  have hT : T ≤ v := (SlotCut.root s m T).mpr (hm.trans hmb)
  have hvM : 10^6 ≤ v := (le_max_left _ _).trans hT
  have hvD : 10^9*d ≤ v := (le_max_right _ _).trans hT
  have hv : 1 ≤ v := by omega
  have hlo : v^4 ≤ b := (SlotCut.root s m v).mp le_rfl
  have hhi' : b < (v+1)^4 := by
    apply lt_of_not_ge
    intro hh
    have hv' : v+1 ≤ v := (SlotCut.root s m (v+1)).mpr hh
    omega
  have hhi : b ≤ 2^(4*v) := hhi'.le.trans (by
    rw [mul_comm 4 v, pow_mul]
    exact Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _)
  have hb : 0 < b := (Nat.pow_pos (by omega : 0 < v)).trans_le hlo
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hw : 1 < w := by
    change 1 < 2^v
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (by omega : 0 < v)
  refine ⟨r, BalanceDepth.depth_even v, hw, hvM, BalanceDepth.fee hb hhi,
    BalanceDepth.width hv hvD hlo hhi, ?_⟩
  intro H hH
  obtain ⟨hwH, hsize⟩ := BalanceDepth.size (by omega : 0 < d) hv hvD hlo hhi
  refine ⟨hwH.trans_le hH, ?_⟩
  have hnum : w^(2*r+4)*w*(196*v)*b^1000 ≤ H := by
    rw [← pow_succ]
    exact hsize.trans hH
  have hnumR : (↑(w^(2*r+4) : ℕ) : ℝ)*w*(196*(v : ℝ))*(b : ℝ)^1000 ≤ H := by
    exact_mod_cast hnum
  have hVinv : 1/MassClass.V w ≤ 196*(v : ℝ) := by
    have h := (SlotEuler.upper hw).2
    have hlog : Real.log (w : ℝ) ≤ v := BalanceDepth.log_cutoff v
    have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
    linarith only [h, hlog, hvR]
  calc
    _ = ((↑(w^(2*r+4) : ℕ) : ℝ)*w)*(1/MassClass.V w) := by ring
    _ ≤ ((↑(w^(2*r+4) : ℕ) : ℝ)*w)*(196*(v : ℝ)) :=
      mul_le_mul_of_nonneg_left hVinv (by positivity)
    _ ≤ _ := (le_div_iff₀ (pow_pos hbR _)).2 hnumR

end FiveCycle.BalanceScale
end

/- Upstream section BalanceTerms. -/
section
open scoped BigOperators Classical

namespace FiveCycle.BalanceTerms

open FiveCycle.BalanceWave FiveCycle.ShortJoin FiveCycle.MasterCrt

variable {q M : ℕ} {χ : DirichletCharacter ℂ q} {A : Family} {δ : ℝ} {z : ℂ}

set_option maxHeartbeats 850000 in
private theorem wave_diff {n : ℕ} (hn : 0 < n) :
    HasDerivAt (fun y => wave χ y n) (wave χ z n * -↑(Real.log n)) z := by
  simp only [wave,if_neg hn.ne']
  have h := ((((hasDerivAt_id' z).neg).mul_const (↑(Real.log n):ℂ)).cexp).const_mul
    (χ (n : ZMod q))
  simpa only [Pi.neg_apply,neg_one_mul,mul_assoc] using! h

set_option maxHeartbeats 850000 in
theorem diff (hp : ∀ F ∈ A, Primes F) :
    HasDerivAt (poly A χ)
      (∑ F ∈ A, (-1:ℂ)^F.card * (wave χ z (modulus F) * -↑(Real.log (modulus F)))) z := by
  exact HasDerivAt.fun_sum (A := fun F y => (-1:ℂ)^F.card * wave χ y (modulus F))
    (fun F hF => (wave_diff (Finset.prod_pos fun i hi => (hp F hF i hi).pos)).const_mul _)

set_option maxHeartbeats 850000 in
private theorem atom {n : ℕ} (hn : 0 < n) (hu : n ≤ M) (hd : 0 ≤ δ)
    (hm : 2*δ*Real.log M ≤ Real.log 2) (hz : |z.re-1| ≤ 2*δ) :
    ‖wave χ z n‖ ≤ 2*(1/(n:ℝ)) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have he : (1-z.re)*Real.log n ≤ Real.log 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hl) (le_trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log hn' (Nat.cast_le.mpr hu))
        (by positivity : 0 ≤ 2*δ)) hm)
    linarith only [(abs_le.mp hz).1]
  rw [wave,if_neg hn.ne',norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Complex.neg_re,mul_one_div,le_div_iff₀ hn']
  calc
    _ = Real.exp ((1-z.re)*Real.log n) := by
      rw [show (1-z.re)*Real.log n = -z.re*Real.log n + Real.log n by ring,
        Real.exp_add,Real.exp_log hn']
    _ ≤ _ := (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log (by norm_num))

set_option maxHeartbeats 850000 in
theorem bound (hp : ∀ F ∈ A, Primes F) (hu : level A M) (hd : 0 ≤ δ)
    (hm : 2*δ*Real.log M ≤ Real.log 2) (hz : |z.re-1| ≤ 2*δ) :
    ‖poly A χ z‖ ≤ 2*∑ F ∈ A, 1/(modulus F:ℝ) ∧
    ‖deriv (poly A χ) z‖ ≤ 2*∑ F ∈ A, ShortLogMoment.value F := by
  have ha (F) (hF : F ∈ A) := atom (χ:=χ) (n:=modulus F)
    (Finset.prod_pos fun i hi => (hp F hF i hi).pos) (hu F hF) hd hm hz
  constructor
  · rw [poly,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun F hF => ?_)
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact ha F hF
  rw [(diff hp).deriv,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun F hF => ?_)
  have hf : 0 < modulus F := Finset.prod_pos fun i hi => (hp F hF i hi).pos
  have hl := Real.log_nonneg (show (1:ℝ) ≤ modulus F by exact_mod_cast hf)
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_mul,norm_neg,
    Complex.norm_real,Real.norm_of_nonneg hl,ShortLogMoment.value]
  exact (mul_le_mul_of_nonneg_right (ha F hF) hl).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem slope {g : ℂ → ℂ} {B : ℝ} (hg : Differentiable ℂ g)
    (hu : ∀ x : ℂ, |x.re-1| ≤ 2*δ → ‖deriv g x‖ ≤ B) (hz : |z.re-1| ≤ 2*δ) :
    ‖dslope g 1 z‖ ≤ B := by
  by_cases hn : z = 1
  · subst z
    rw [dslope_same]
    exact hu _ hz
  let S := {x : ℂ | |x.re-1| ≤ 2*δ}
  have hs : Convex ℝ S := by
    intro x hx y hy a b ha hb he
    change |x.re-1| ≤ 2*δ at hx
    change |y.re-1| ≤ 2*δ at hy
    change |(a • x + b • y).re - 1| ≤ 2*δ
    rw [Complex.add_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul,
      show a*x.re+b*y.re-1 = a*(x.re-1)+b*(y.re-1) by linarith]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,he,one_mul])
  have ho : (1:ℂ) ∈ S := by
    simpa [S] using (abs_nonneg _).trans hz
  rw [dslope_of_ne _ hn,slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))]
  exact hs.norm_image_sub_le_of_norm_deriv_le (fun x _ => hg x) hu ho hz

end FiveCycle.BalanceTerms
end

/- Upstream section BalanceMoments. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt

namespace FiveCycle.BalanceMoments

variable {b v w M : ℕ} (a : ShortPair.Pack (PrimeMask.mask 1 w) M w)

set_option maxHeartbeats 850000 in
theorem raw (hv : 1 ≤ v) (hw : w = 2^v) :
    1/MassClass.V w ≤ 196*(v : ℝ) ∧
    (∑ F ∈ a.U, 1/(modulus F : ℝ)) ≤ 98*(v : ℝ) ∧
    (∑ F ∈ a.U, ShortLogMoment.value F) ≤ 2352*(v : ℝ)^2 := by
  let S := PrimeMask.mask 1 w
  have hw₁ : 1 < w := by
    rw [hw]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (show 0 < v from hv)
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hv₀ : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hlog : Real.log w ≤ v := by
    rw [hw, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact mul_le_of_le_one_right hv₀ SieveDyadic.log_bounds.2
  have hp : Primes S := PrimeMask.prime 1 w
  have hle (p : ℕ) (h : p ∈ S) : p ≤ w := (PrimeMask.mem.mp h).2.1
  have hsubset : a.U ⊆ S.powerset := fun _ h => Finset.mem_powerset.mpr (a.iu _ h)
  have hV : 1/MassClass.V w ≤ 196*(v : ℝ) := by
    linarith only [(SlotEuler.upper hw₁).2, hlog, hvR]
  have hmass : ShortLogMoment.mass S ≤ 98*(v : ℝ) := by
    linarith only [ShortTruncate.mertens hw₁ hp hle, hlog, hvR]
  have hcost : ShortLogMoment.cost S ≤ 24*(v : ℝ) :=
    (ShortLogSum.bound w hw₁.le S hp hle).trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
  refine ⟨hV, ?_, ?_⟩
  · rw [ShortLogMoment.total] at hmass
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)).trans hmass
  · calc
      _ ≤ ∑ F ∈ S.powerset, ShortLogMoment.value F := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsubset fun F hF _ => ?_
        have hprod : 1 ≤ modulus F :=
          Finset.prod_pos fun p hp' => (hp p (Finset.mem_powerset.mp hF hp')).pos
        unfold ShortLogMoment.value
        exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hprod)) (by positivity)
      _ ≤ ShortLogMoment.cost S * ShortLogMoment.mass S := ShortLogMoment.moment hp
      _ ≤ (24*(v : ℝ)) * (98*(v : ℝ)) :=
        mul_le_mul hcost hmass (ShortLogMoment.pos _) (by positivity)
      _ = _ := by ring

set_option maxHeartbeats 850000 in
theorem bounds (hv : 10^6 ≤ v) (hb : v^4 ≤ b) (hw : w = 2^v) :
    1/MassClass.V w ≤ (b : ℝ) ∧
    (2 * (∑ F ∈ a.U, 1/(modulus F : ℝ))) / MassClass.V w ≤ (b : ℝ) ∧
    (2 * (∑ F ∈ a.U, ShortLogMoment.value F)) / MassClass.V w ≤ (b : ℝ) := by
  have hv₁ : 1 ≤ v := by omega
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv₁
  have hvL : (921984 : ℝ) ≤ v := by exact_mod_cast (show 921984 ≤ v by omega)
  have hv₀ : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hbR : (v : ℝ)^4 ≤ b := by exact_mod_cast hb
  obtain ⟨hV, hmass, hlog⟩ := raw a hv₁ hw
  have hw₁ : 1 < w := by
    rw [hw]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (show 0 < v from hv₁)
  have hV₀ : 0 ≤ 1/MassClass.V w := div_nonneg zero_le_one (SlotEuler.upper hw₁).1.le
  have hbig : 921984*(v : ℝ)^3 ≤ b := by
    exact (mul_le_mul_of_nonneg_right hvL (by positivity)).trans
      (by rw [← pow_succ']; exact hbR)
  have hsmall : (v : ℝ) ≤ (v : ℝ)^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hvR (by decide : 1 ≤ 3))
  have hmiddle : (v : ℝ)^2 ≤ (v : ℝ)^3 := pow_le_pow_right₀ hvR (by decide : 2 ≤ 3)
  refine ⟨hV.trans ((mul_le_mul (by norm_num) hsmall hv₀ (by norm_num)).trans hbig), ?_, ?_⟩
  · calc
      _ = (2 * (∑ F ∈ a.U, 1/(modulus F : ℝ))) * (1/MassClass.V w) := by ring
      _ ≤ (2*(98*(v : ℝ)))*(196*(v : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmass (by norm_num)) hV hV₀ (by positivity)
      _ = 38416*(v : ℝ)^2 := by ring
      _ ≤ 921984*(v : ℝ)^3 := mul_le_mul (by norm_num) hmiddle (by positivity) (by norm_num)
      _ ≤ _ := hbig
  · calc
      _ = (2 * (∑ F ∈ a.U, ShortLogMoment.value F)) * (1/MassClass.V w) := by ring
      _ ≤ (2*(2352*(v : ℝ)^2))*(196*(v : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog (by norm_num)) hV hV₀ (by positivity)
      _ = 921984*(v : ℝ)^3 := by ring
      _ ≤ _ := hbig

end FiveCycle.BalanceMoments
end

/- Upstream section BalancePoly. -/
section
open scoped BigOperators Classical

namespace FiveCycle.BalancePoly

open FiveCycle.BalanceWave FiveCycle.ShortJoin FiveCycle.MasterCrt FiveCycle.ShortPair FiveCycle.BalancePack
open FiveCycle.PrimeModel FiveCycle.BalanceStrip FiveCycle.BalanceMass DirichletCharacter

variable {b D q v w M : ℕ} [NeZero q] (a : Pack (PrimeMask.mask 1 w) M w)
  {χ : DirichletCharacter ℂ q}

set_option maxHeartbeats 850000 in
noncomputable def A (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  BalanceWave.poly a.U χ z / (eval a.U inv:ℂ)

set_option maxHeartbeats 850000 in
private theorem primes (F) (hF : F ∈ a.U) : Primes F :=
  fun i hi => PrimeMask.prime 1 w i (a.iu F hF hi)

set_option maxHeartbeats 850000 in
theorem eval_one (hχ : χ.IsPrimitive) (he : χ = 1) :
    BalanceWave.poly a.U χ 1 = (eval a.U inv:ℂ) := by
  have hq : q = 1 := hχ.symm.trans (eq_one_iff_conductor_eq_one.mp he)
  subst q
  rw [BalanceWave.poly,eval,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hd : 0 < modulus F := Finset.prod_pos fun i hi => (primes a F hF i hi).pos
  have ht : (∏ i ∈ F, inv i) = 1/(modulus F:ℝ) := by
    change (∏ i ∈ F, 1/(i:ℝ)) = _
    rw [Finset.prod_div_distrib,Finset.prod_const_one,modulus,Nat.cast_prod]
  rw [Finset.prod_neg,ht,wave,if_neg hd.ne',Subsingleton.eq_one (modulus F:ZMod 1),
    map_one,one_mul,neg_one_mul,Complex.exp_neg,← Complex.ofReal_exp,
    Real.exp_log (by positivity)]
  push_cast
  ring

set_option maxHeartbeats 850000 in
theorem expands (χ : DirichletCharacter ℂ q) :
    Expands χ (smooth a) (A a χ) := by
  intro z hz
  have h := (BalanceWave.finite χ (primes a) hz).mul_right (eval a.U inv:ℂ)⁻¹
  rw [show A a χ z * LFunction χ z =
    BalanceWave.poly a.U χ z * LFunction χ z * (eval a.U inv:ℂ)⁻¹ by unfold A; ring]
  refine h.congr_fun ?_
  intro n
  unfold smooth
  rw [Complex.ofReal_div]
  ring

set_option maxHeartbeats 850000 in
theorem poly (hχ : χ.IsPrimitive) (ha : ShortRange.Valid a) (hw : 1 < w)
    (hv : 10^6 ≤ v) (hb : v^4 ≤ b) (hw' : w = 2^v)
    (hd : 0 ≤ TwistPrice.width D b)
    (hm : 2*TwistPrice.width D b*Real.log M ≤ Real.log 2) :
    Poly D b χ (A a χ) := by
  have hV := (SlotEuler.upper hw).1
  have hl := lower a ha
  have hQ := hV.trans_le hl
  have hQ' : (eval a.U inv:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  obtain ⟨_,h₁,h₂⟩ := BalanceMoments.bounds a hv hb hw'
  have hu {x Y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ Y) (hy : Y/MassClass.V w ≤ (b:ℝ)) :
      x / ‖(eval a.U inv:ℂ)‖ ≤ (b:ℝ) := by
    rw [Complex.norm_real,Real.norm_of_nonneg hQ.le]
    exact (div_le_div_of_nonneg_left hx hV hl).trans
      ((div_le_div_of_nonneg_right hxy hV.le).trans hy)
  have he (z : ℂ) := (BalanceTerms.diff (χ:=χ) (z:=z) (primes a)).div_const (eval a.U inv:ℂ)
  have hf : Differentiable ℂ (A a χ) := fun z => (he z).differentiableAt
  refine ⟨hf,fun h => ?_,fun z hz => ?_,fun z hz => ?_⟩
  · rw [A,eval_one a hχ h,div_self hQ']
  · rw [A,norm_div]
    exact hu (norm_nonneg _) (BalanceTerms.bound (primes a) a.lu hd hm hz).1 h₁
  refine BalanceTerms.slope hf (fun z hz => ?_) hz
  change ‖deriv (fun y => BalanceWave.poly a.U χ y / (eval a.U inv:ℂ)) z‖ ≤ _
  rw [(he z).deriv,← (BalanceTerms.diff (χ:=χ) (z:=z) (primes a)).deriv,norm_div]
  exact hu (norm_nonneg _) (BalanceTerms.bound (primes a) a.lu hd hm hz).2 h₂

end FiveCycle.BalancePoly
end

/- Upstream section PerronScale. -/
section
open Filter

namespace FiveCycle.PerronScale

set_option maxHeartbeats 850000 in
private theorem log_height {b d H : ℕ} (hd : 0 < d) (hb : 2*d ≤ b)
    (hH : 2^(b/d) ≤ H) : (b:ℝ)/(4*(d:ℝ)) ≤ Real.log H := by
  let k := b/d
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hrem : b < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  have hbk : b ≤ 2*d*k := calc
    _ ≤ (k+1)*d := hrem.le
    _ ≤ (2*k)*d := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hbkR : (b:ℝ) ≤ 2*(d:ℝ)*(k:ℝ) := by exact_mod_cast hbk
  calc
    _ ≤ (k:ℝ)/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hbkR]
    _ = (k:ℝ)*(1/2) := by ring
    _ ≤ (k:ℝ)*Real.log 2 := mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.1 (Nat.cast_nonneg _)
    _ = Real.log (↑((2:ℕ)^k):ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    _ ≤ _ := Real.log_le_log (by positivity) (by exact_mod_cast hH)

set_option maxHeartbeats 850000 in
theorem eventual {d : ℕ} (hd : 8 ≤ d) :
    ∀ᶠ b : ℕ in atTop,
      let δ := TwistPrice.width (10000*d) b
      2 ≤ b ∧ 1/(b:ℝ) ≤ δ ∧ δ ≤ 1/4 ∧
        ∀ H : ℕ, 2^(b/d) ≤ H → 1000*Real.log b ≤ δ*Real.log H ∧ b^1000 ≤ H := by
  let D := 10000*d
  have hd₀ : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hd₀
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hDR : (1:ℝ) ≤ D := by exact_mod_cast hD
  filter_upwards [TwistBudget.eventual D hD, eventually_ge_atTop (2*d)] with b hbudget hbD
  have hb : 2 ≤ b := by omega
  have hbR : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  change 2 ≤ Real.log b ∧ (TwistPrice.radius D b)^2*(b:ℝ) ≤ 1 at hbudget
  obtain ⟨hl, hRcap⟩ := hbudget
  let δ := TwistPrice.width D b
  let R := TwistPrice.radius D b
  change 2 ≤ b ∧ 1/(b:ℝ) ≤ δ ∧ δ ≤ 1/4 ∧
    ∀ H : ℕ, 2^(b/d) ≤ H → 1000*Real.log b ≤ δ*Real.log H ∧ b^1000 ≤ H
  obtain ⟨hδ₀, hRlo, _, _, _⟩ := TwistPrice.size hD hb hl
  change 0 < δ at hδ₀
  change 101*(2000*δ) < R at hRlo
  have h4 : 4*δ ≤ R := by linarith only [hRlo, hδ₀]
  have hR₀ : 0 ≤ R := (mul_nonneg (by norm_num) hδ₀.le).trans h4
  have hRsq : R^2 ≤ 1 := (le_mul_of_one_le_right (sq_nonneg R) hb₁).trans hRcap
  have hR₁ : R ≤ 1 := (sq_le_sq₀ hR₀ (show (0:ℝ) ≤ 1 by norm_num)).mp (by simpa only [one_pow] using hRsq)
  have hδ₁ : δ ≤ 1/4 := by linarith only [h4, hR₁]
  have hl₀ : 0 ≤ Real.log b := (by norm_num : (0:ℝ) ≤ 2).trans hl
  have hδlo : 1/(b:ℝ) ≤ δ := by
    apply (div_le_iff₀ hbR).mpr
    calc
      _ ≤ Real.log b := by linarith only [hl]
      _ ≤ (D:ℝ)*Real.log b := le_mul_of_one_le_left hl₀ hDR
      _ = δ*(b:ℝ) := (div_mul_cancel₀ _ hbR.ne').symm
  refine ⟨hb, hδlo, hδ₁, ?_⟩
  intro H hH
  have hlog := log_height hd₀ hbD hH
  have hscale : δ*((b:ℝ)/(4*(d:ℝ))) = 2500*Real.log b := calc
    _ = ((D:ℝ)*Real.log b)/(4*(d:ℝ)) := by
      unfold δ TwistPrice.width
      rw [← mul_div_assoc, div_mul_cancel₀ _ hbR.ne']
    _ = _ := by
      apply (div_eq_iff (by positivity : 4*(d:ℝ) ≠ 0)).mpr
      dsimp [D]
      push_cast
      ring
  have hdec : 1000*Real.log b ≤ δ*Real.log H := calc
    _ ≤ 2500*Real.log b := mul_le_mul_of_nonneg_right (by norm_num) hl₀
    _ = δ*((b:ℝ)/(4*(d:ℝ))) := hscale.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog hδ₀.le
  refine ⟨hdec, ?_⟩
  have hlog₀ : 0 ≤ Real.log H := (div_nonneg hbR.le (by positivity)).trans hlog
  have hH₀ : (0:ℝ) < H := by exact_mod_cast (show 0 < H from (Nat.pow_pos (by decide : 0 < 2)).trans_le hH)
  have he := Real.exp_le_exp.mpr (hdec.trans
    (mul_le_of_le_one_left hlog₀ (hδ₁.trans (by norm_num : (1:ℝ)/4 ≤ 1))))
  rw [show (1000:ℝ) = ↑(1000:ℕ) by norm_num, Real.exp_nat_mul,
    Real.exp_log hbR, Real.exp_log hH₀] at he
  exact_mod_cast he

end FiveCycle.PerronScale
end

/- Upstream section SignedClass. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SignedClass

open DirichletCharacter

set_option maxHeartbeats 850000 in
theorem bound {q : ℕ} [NeZero q] (S : Finset ℕ) (w : ℕ → ℂ) (x : ZMod q)
    (hu : ∀ n ∈ S, w n ≠ 0 → n.Coprime q) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ f : ℕ, ∀ [NeZero f], f ∣ q → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive →
      ‖∑ n ∈ S, w n * χ n‖ ≤ R) :
    ‖∑ n ∈ S with (↑(n:ℕ):ZMod q) = x, w n‖ ≤ R := by
  by_cases hx : IsUnit x
  · have hb (χ : DirichletCharacter ℂ q) : ‖∑ n ∈ S, w n * χ n‖ ≤ R := by
      have hd := χ.conductor_dvd_level
      haveI : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne'⟩
      refine le_trans (le_of_eq ?_) (h χ.conductor hd _ χ.primitiveCharacter_isPrimitive)
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hw : w n = 0
      · simp [hw]
      have he := χ.primitiveCharacter_apply_of_isCoprime
        (Nat.isCoprime_iff_coprime.mpr (hu n hn hw))
      simp only [Int.cast_natCast] at he
      rw [he]
    have he : (q.totient:ℂ) * (∑ n ∈ S with (↑(n:ℕ):ZMod q) = x, w n) =
        ∑ χ : DirichletCharacter ℂ q, χ x⁻¹ * ∑ n ∈ S, w n * χ n := by
      simp only [Finset.sum_filter,Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      have he' := sum_char_inv_mul_char_eq ℂ hx (↑(n:ℕ):ZMod q)
      calc
        _ = w n * (∑ χ : DirichletCharacter ℂ q, χ x⁻¹ * χ n) := by
          simp only [he',show (x = (n:ZMod q)) ↔ (↑n = x) from eq_comm]
          split <;> ring
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun χ _ => by ring
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)) :
      (0:ℝ) < q.totient)
    rw [← Complex.norm_natCast (q.totient),← norm_mul,he]
    refine (norm_sum_le _ _).trans ?_
    have ht (χ : DirichletCharacter ℂ q) :
        ‖χ x⁻¹ * ∑ n ∈ S, w n * χ n‖ ≤ R := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hb χ)
    refine (Finset.sum_le_sum fun χ _ => ht χ).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← Nat.card_eq_fintype_card,
      card_eq_totient_of_hasEnoughRootsOfUnity,Complex.norm_natCast]
  · have hz (n : ℕ) (hn : n ∈ S.filter (fun n => (↑(n:ℕ):ZMod q) = x)) : w n = 0 := by
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hn
      by_contra ht
      exact hx (he ▸ (ZMod.isUnit_iff_coprime n q).mpr (hu n hs ht))
    rw [Finset.sum_eq_zero hz,norm_zero]
    exact hR

end FiveCycle.SignedClass
end
