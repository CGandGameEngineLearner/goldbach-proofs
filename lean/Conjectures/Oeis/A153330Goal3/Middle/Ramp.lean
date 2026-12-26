import Conjectures.Oeis.A153330Goal3.Middle.Fields
import Conjectures.Oeis.A153330Goal3.Middle.Engine

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Mid
open Strata.Packed

variable {w k n i x : ℕ}

theorem ramp_ok (hw : 0 < w) (hh : 2^k ≤ 2^w) : Enc w (2^k) (ramp w k) (fun i => i) := by
  induction k with
  | zero =>
    rw [ramp,pow_zero]
    exact (enc_zero _ _).congr (by intro i hi; omega)
  | succ k ih =>
    rw [pow_succ,mul_two] at hh
    rw [ramp,pow_succ,mul_two,oneShift]
    have hp := Nat.two_pow_pos k
    have hl := ih (by omega)
    exact hl.join (hl.add (enc_rep hw _ (2^k) (by omega)) (by intro i hi; omega))
      (fun _ _ => rfl) (fun i _ => Nat.add_comm _ _)

theorem spread_ok (hi : i < 1024) : Enc W span (spreadRow (span*i+1))
    (fun j => span*i+1+j) := by
  have h : Enc W span (ramp W 14) (fun i => i) := ramp_ok (k:=14) wp (by decide)
  unfold span at *
  exact (const _ _ (by rw [wp_eq]; omega)).add h (by
    intro j hj
    rw [wp_eq]
    omega)

def needed (n : ℕ) : Bool :=
  n % 3 != 0 && n % 9 != 2 && n % 9 != 8 && n % 27 != 13 && n % 27 != 22

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem entries : ∀ i : Fin 27,
    origin i.val < 2^(W*10) ∧
    (∀ j : Fin 10, lane W (origin i.val) j.val < 27) ∧
    ∀ q : Fin 27, needed (i.val + pow*q.val) = true →
      ∃ j : Fin 10, lane W (origin i.val) j.val = q.val := by
  decide +kernel

theorem entry_small (hi : i < 27) {j : ℕ} (hj : j < 10) :
    lane W (origin i) j < 27 := (entries ⟨i,hi⟩).2.1 ⟨j,hj⟩

theorem entry_enc (hi : i < 27) : Enc W 10 (origin i) (lane W (origin i)) := by
  apply enc' wp (fun _ _ => rfl)
  intro j hj
  have h := (entries ⟨i,hi⟩).1
  have he : origin i < 2^(W*j) := h.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left W hj))
  rw [lane,Nat.div_eq_of_lt he,Nat.zero_mod]

def coeff (i j : ℕ) := 27*(j/10) + lane W (origin i) (j % 10)

theorem coeff_lt (hi : i < 27) {j : ℕ} (hj : j < N) : coeff i j < 41472 := by
  have := entry_small hi (show j % 10 < 10 by omega)
  unfold N at hj
  unfold coeff
  omega

theorem coeff_surj (hx : x < 41472) (hn : needed (i+pow*x) = true) :
    ∃ j < N, coeff (i % 27) j = x := by
  have h : needed (i % 27 + pow*(x % 27)) = true := by
    simp only [needed,pow,Bool.and_eq_true,bne_iff_ne] at hn ⊢
    norm_num at hn ⊢
    omega
  obtain ⟨j,hj⟩ := (entries ⟨i % 27,by omega⟩).2.2 ⟨x % 27,by omega⟩ h
  change lane W (origin (i % 27)) j.val = x % 27 at hj
  refine ⟨10*(x/27)+j.val,by unfold N; omega,?_⟩
  rw [coeff,show (10*(x/27)+j.val)/10=x/27 by omega,
    show (10*(x/27)+j.val) % 10=j.val by omega,hj]
  omega

end Strata.Mid

namespace Strata.Mid
open Strata.Packed
variable {w n i j x y k s : ℕ} {f : ℕ → ℕ}

theorem bounded (hp : 0 < w) (h : Enc w n x f) : x < 2^(w*n) := by
  have hd : x >>> (w*n) = 0 := by
    apply lane_ext hp
    intro j
    rw [lane_drop,h.out (by omega),lane_zero]
  rw [Nat.shiftRight_eq_div_pow] at hd
  by_contra! he
  have := Nat.div_pos he (Nat.two_pow_pos _)
  omega

theorem small_block (hi : i < 27) (hj : j < 1536) :
    Enc W 10 (j*rep W 10 27 + origin i) (fun r => 27*j+lane W (origin i) r) := by
  rw [Nat.mul_comm j]
  apply ((const 10 27 (by decide)).mul j (by
    intro _ _
    rw [wp_eq]
    omega)).add (entry_enc hi)
  intro r hr
  have := entry_small hi hr
  rw [wp_eq]
  omega

theorem broad (hi : i < 27) : Enc (W*10) 1536 (qrow i)
    (fun j => j*rep W 10 27 + origin i) := by
  have hp : 0 < W*10 := by decide
  have hm : Enc (W*10) 1536 (ramp (W*10) 11 &&& full N) (fun i => i) := by
    have hr := ramp_ok (k:=11) hp (Nat.pow_le_pow_right (by decide) (by decide))
    apply enc hp
    intro j
    rw [show full N = (1 <<< ((W*10)*1536))-1 from rfl,lane_lo]
    split
    next h => exact hr.get (by omega)
    next => rfl
  have hh (j : ℕ) (hj : j < 1536) := bounded wp (small_block hi hj)
  exact (hm.mul (rep W 10 27) (by
    intro j hj; have := hh j hj; omega)).add
    (enc_rep hp 1536 (origin i) (entries ⟨i,hi⟩).1) hh

theorem qrow_ok (hi : i < 27) : Enc W N (qrow i) (coeff i) := by
  have h := broad hi
  apply enc wp
  intro j
  have e := lane_chunk' (x:=qrow i) (w:=W) (t:=j/10) (r:=j % 10) (B:=10) (by omega)
  rw [show 10*(j/10)+j % 10=j by omega] at e
  rw [← e]
  unfold N
  split
  next hj =>
    have hj' : j/10 < 1536 := by omega
    rw [h.get hj',(small_block hi hj').get (by omega)]
    rfl
  next hj => rw [h.out (by omega),lane_zero]

theorem seed_ok (hi : i < 27) (hx : x < k) (hk : k ≤ 3^21) :
    Enc W N (unit N x + qrow i*k) (fun j => x+coeff i j*k) := by
  have hp (j : ℕ) (hj : j < N) : coeff i j*k ≤ 41472*3^21 :=
    Nat.mul_le_mul (coeff_lt hi hj).le hk
  exact (const N _ (by rw [wp_eq]; omega)).add ((qrow_ok hi).mul k (by
    intro j hj; have := hp j hj; rw [wp_eq]; omega))
    (by intro j hj; have := hp j hj; rw [wp_eq]; omega)

theorem targ_ok (hi : i < 27) (hx : x < pow) :
    Enc W N ((((unit N x + qrow i*pow)*3) >>> 2) &&& unit N ((1 <<< 44)-1))
      (fun j => (x+pow*coeff i j)*3/4) := by
  have hf (j : ℕ) (hj : j < N) : (x+coeff i j*pow)*3 < 2^44 := by
    have := coeff_lt hi hj
    unfold pow at *
    norm_num at *
    omega
  have h := (seed_ok hi hx (by decide)).mul 3 (by
    intro j hj
    exact (hf j hj).trans_le (by decide))
  apply (h.shr_mask wp (show 2+44 ≤ W by decide)
    (by intro j hj; exact (hf j hj).trans_le (by decide))).congr
  intro j _
  rw [Nat.mul_comm (coeff _ _)]
  rfl

theorem leaf_ok (hx : x < pow) (hy : y < 3^s) (hs : s ≤ 21) (hk : k < 41472)
    (hn : needed (x+pow*k) = true) (hl : leaf x y s = true) :
    Visit (y+3^s*k) ((x+pow*k)*3/4) 552 := by
  obtain ⟨j,hj,he⟩ := coeff_surj hk hn
  have hi : x % 27 < 27 := by omega
  rw [leaf,force_eq] at hl
  have h := stages_ok (targ_ok hi hx) (by
    intro r hr
    have := coeff_lt hi hr
    unfold pow at *
    norm_num at *
    omega) (seed_ok hi hy (Nat.pow_le_pow_right (by decide) hs)) hl hj
  rw [he,Nat.mul_comm k] at h
  exact h

end Strata.Mid

end A153330Goal3Proof
