import Conjectures.Oeis.A153330Goal3.Middle.Ramp
import Conjectures.Oeis.A153330Goal3.Middle.Zones
import Conjectures.Oeis.A153330Goal3.Middle.Inverse

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Mid
open Strata.Packed

variable {x y k u d : ℕ} {b : ℚ}

def reserve : ℚ := 240/65536 + 552/1048576

def SafePrefix (x k : ℕ) : Prop := ∀ i < k, 65536 < shortcutOrbit x i

def Budget (x : ℕ) (b : ℚ) : Prop :=
  ∀ k, SafePrefix x k → oddRecipPrefix x k ≤ b

theorem term_nonneg (x : ℕ) : 0 ≤ oddRecipTerm x := by
  unfold oddRecipTerm
  split <;> positivity

theorem term_cap (x : ℕ) : oddRecipTerm x ≤ 1/(x:ℚ) := by
  unfold oddRecipTerm
  split <;> first | exact le_rfl | positivity

theorem prefix_nonneg (x k : ℕ) : 0 ≤ oddRecipPrefix x k :=
  Finset.sum_nonneg (fun _ _ => term_nonneg _)

theorem Budget.mono (hb : Budget x b) {z : ℚ} (hz : b ≤ z) : Budget x z :=
  fun k h => (hb k h).trans hz

theorem below (hx : x ≤ 65536) : Budget x 0 := by
  intro k hk
  by_cases h : k = 0
  · rw [h,oddRecipPrefix_zero]
  · have := hk 0 (by omega)
    simp only [shortcutOrbit_zero] at this
    omega

theorem extend (hu : 0 < u) (h : Visit x u d) (hb : 0 ≤ b)
    (ha : ∀ z ≤ u, Budget z b) : Budget x ((d:ℚ)/u+b) := by
  induction d generalizing x with
  | zero =>
    obtain ⟨e,he,hl⟩ := h
    rw [show e = 0 by omega,shortcutOrbit_zero] at hl
    simpa using ha x hl
  | succ d ih =>
    by_cases hx : x ≤ u
    · exact (ha x hx).mono (le_add_of_nonneg_left (by positivity))
    have hv : Visit (shortcutStep x) u d := by
      obtain ⟨e,he,hl⟩ := h
      cases e with
      | zero => exact absurd hl hx
      | succ e =>
        rw [shortcutOrbit_succ] at hl
        exact ⟨e,by omega,hl⟩
    intro k hk
    cases k with
    | zero => rw [oddRecipPrefix_zero]; positivity
    | succ k =>
      have hm : oddRecipTerm x ≤ 1/(u:ℚ) :=
        (term_cap _).trans (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (le_of_not_ge hx)))
      have hh := ih hv k (by
        intro i hi
        have hh := hk (i+1) (by omega)
        rwa [shortcutOrbit_succ] at hh)
      rw [oddRecipPrefix_shift,Nat.cast_succ,add_div]
      linarith only [hm,hh]

theorem initial {x : ℕ} (hx : 0 < x) (hx' : x ≤ 16777216) :
    if x ≤ 1048576 then Visit x 65536 240 else Visit x 1048576 552 := by
  let i := (x-1)/16384
  let j := (x-1) % 16384
  have hi : i < 1024 := by unfold i; omega
  have hj : j < span := by unfold span j; omega
  have he : span*i+1+j = x := by unfold span i j; omega
  have hr := row_ok i hi
  rw [baseRow] at hr
  split
  next h =>
    rw [ite_eq_left (show i < 64 by unfold i; omega)] at hr
    have hp := stages_ok (const _ 65536 (by decide))
      (fun _ _ => by decide) (spread_ok hi) hr hj
    rw [he] at hp
    exact hp
  next h =>
    rw [ite_eq_right (show ¬ i < 64 by unfold i; omega)] at hr
    have hp := stages_ok (const _ 1048576 (by decide))
      (fun _ _ => by decide) (spread_ok hi) hr hj
    rw [he] at hp
    exact hp

theorem first_band (hx : x ≤ 1048576) : Budget x (240/65536) := by
  by_cases h : x ≤ 65536
  · exact (below h).mono (by norm_num)
  have hv := initial (x:=x) (by omega) (by omega)
  rw [ite_eq_left hx] at hv
  apply (extend (by decide) hv (le_refl 0) (fun _ he => below he)).mono
  norm_num

theorem base_band (hx : x ≤ 16777216) : Budget x reserve := by
  by_cases h : x ≤ 1048576
  · exact (first_band h).mono (by norm_num [reserve])
  have hv := initial (x:=x) (by omega) hx
  rw [ite_eq_right h] at hv
  apply (extend (by decide) hv (by norm_num : (0:ℚ) ≤ 240/65536)
    (fun _ he => first_band he)).mono
  norm_num [reserve]

end Strata.Mid

namespace Strata.Mid
variable {d x p z k : ℕ}

theorem rise (x k : ℕ) : 2^k*(shortcutOrbit x k + 1) ≤ 3^k*(x+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : 2*(shortcutStep (shortcutOrbit x k)+1) ≤ 3*(shortcutOrbit x k+1) := by
      unfold shortcutStep
      split <;> omega
    rw [shortcutOrbit_succ',pow_succ,pow_succ',mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left (2^k) hs).trans
      (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ ih)

theorem cannot_rise (hx : x ≤ 65536) (hk : k ≤ 9) :
    2*shortcutOrbit x k ≤ 16777216 := by
  have ht : ∀ j : Fin 10, 3^j.val ≤ 40*2^j.val := by decide
  have hh : 3^k ≤ 40*2^k := ht ⟨k,by omega⟩
  have h : shortcutOrbit x k + 1 ≤ 40*(x+1) := by
    apply le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
    rw [← mul_assoc (2^k) 40,mul_comm (2^k) 40]
    exact (rise _ _).trans (Nat.mul_le_mul_right _ hh)
  omega

def Link (x : ℕ) : Prop :=
  ∃ d ≤ 600, ∃ p ≤ 9, ∃ z, z % 3 ≠ 0 ∧ z < x ∧ shortcutOrbit x d = shortcutOrbit z p ∧
    (8192+2*d)*z ≤ 8192*x ∧
    (∀ i < d, x < 2*shortcutOrbit x i) ∧ SafePrefix z p

theorem Merge.link (hm : Merge x) (hx : 16777216 < x) (hu : x % 3 ≠ 0) : Link x := by
  obtain ⟨d,hd,p,hp,z,hz,hl,he,hr⟩ := hm
  by_cases hdip : ∃ i ≤ d, 2*shortcutOrbit x i ≤ x
  · let i := Nat.find hdip
    have hh : i ≤ d ∧ 2*shortcutOrbit x i ≤ x := Nat.find_spec hdip
    refine ⟨i,by omega,0,by omega,shortcutOrbit x i,orbit_unit hu _,by omega,rfl,?_,?_,?_⟩
    · exact (Nat.mul_le_mul_right _ (show 8192+2*i ≤ 9392 by omega)).trans (by omega)
    · intro j hj
      by_contra! hc
      exact Nat.find_min hdip hj ⟨by omega,hc⟩
    · intro j hj; omega
  · push Not at hdip
    refine ⟨d,hd,p,hp,z,hz,hl,he,hr,(fun _ hi => hdip _ hi.le),?_⟩
    intro i hi
    by_contra! h
    have hb := cannot_rise h (by omega : p-i ≤ 9)
    rw [← shortcutOrbit_add,Nat.add_sub_of_le hi.le,← he] at hb
    have := hdip d le_rfl
    omega

theorem prefix_lip (hx : 0 < x) (h : ∀ i < d, x < 2*shortcutOrbit x i) :
    oddRecipPrefix x d ≤ 2*(d:ℚ)/x := by
  induction d with
  | zero => simp [oddRecipPrefix_zero]
  | succ d ih =>
    have hd := h d (Nat.lt_succ_self _)
    have ho : 0 < shortcutOrbit x d := by omega
    have hs : 1/(shortcutOrbit x d:ℚ) ≤ 2/(x:ℚ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast hd.le
    have hp := ih (fun i hi => h i (by omega))
    have ht := (term_cap _).trans hs
    rw [oddRecipPrefix_succ,Nat.cast_succ,mul_add,mul_one,add_div]
    exact add_le_add hp ht

theorem splice (h : SafePrefix x k) (hd : d ≤ k) (he : shortcutOrbit x d = shortcutOrbit z p)
    (hp : SafePrefix z p) {b : ℚ} (hb : Budget z b) :
    oddRecipPrefix (shortcutOrbit x d) (k-d) ≤ b := by
  have hk : SafePrefix z (p+(k-d)) := by
    intro i hi
    by_cases hlt : i < p
    · exact hp i hlt
    · have ht := h (d+(i-p)) (by omega)
      rw [shortcutOrbit_add,he,← shortcutOrbit_add,Nat.add_sub_of_le (by omega)] at ht
      exact ht
  have hh := hb _ hk
  rw [oddRecipPrefix_add] at hh
  rw [he]
  exact (le_add_of_nonneg_left (prefix_nonneg z p)).trans hh

end Strata.Mid

namespace Strata.Mid
variable {d x p z k : ℕ}

def allowance (x : ℕ) : ℚ :=
  if x ≤ 16777216 then reserve else reserve+1/1024-8192/x

theorem carry (hx : 16777216 < x) (hd : d ≤ 600)
    (hc : (8192+2*d)*z ≤ 8192*x) :
    2*(d:ℚ)/x + allowance z ≤ allowance x := by
  have hp : 0 < x := by omega
  rw [allowance,allowance,ite_eq_right (not_le_of_gt hx)]
  split
  next =>
    have ht : (8192+2*(d:ℚ))/x ≤ 1/1024 := by
      rw [div_le_iff₀ (by positivity)]
      have ha : (16777216:ℚ) < x := by exact_mod_cast hx
      have hb : (d:ℚ) ≤ 600 := by exact_mod_cast hd
      linarith only [ha,hb]
    rw [add_div] at ht
    linarith only [ht]
  next h =>
    have hz : 0 < z := by omega
    have ht : (8192+2*(d:ℚ))/x ≤ 8192/(z:ℚ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast hc
    rw [add_div] at ht
    linarith only [ht]

theorem Link.accept (h : Link x) (hx : 16777216 < x)
    (ih : ∀ z < x, z % 3 ≠ 0 → Budget z (allowance z)) : Budget x (allowance x) := by
  obtain ⟨d,hd,p,_,z,hz,hl,he,hr,hh,hs⟩ := h
  have hp : 0 < x := by omega
  have ha := carry hx hd hr
  have hb := ih z hl hz
  intro k hk
  apply le_trans _ ha
  by_cases hc : d ≤ k
  · have ht := splice hk hc he hs hb
    rw [← Nat.add_sub_of_le hc,oddRecipPrefix_add]
    exact add_le_add (prefix_lip hp hh) ht
  · have ht := prefix_lip hp (d:=k) (fun i hi => hh i (by omega))
    have hz' : 0 ≤ allowance z := by
      have hu := hb 0 (by intro i hi; omega)
      rwa [oddRecipPrefix_zero] at hu
    apply ht.trans
    apply le_add_of_le_of_nonneg _ hz'
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hl : k ≤ d := by omega
    gcongr

theorem middle (hc : inspect 21 ⟨0,0,0,0⟩ = true)
    (hx : x ≤ 86973087744) (hu : x % 3 ≠ 0) : Budget x (allowance x) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hb : x ≤ 16777216
    · rw [allowance,ite_eq_left hb]
      exact base_band hb
    have hh : 16777216 < x := by omega
    exact ((tree_ok hc hh hu hx).link hh hu).accept hh (fun z hz h => ih z hz (by omega) h)

theorem middle_prefix (hc : inspect 21 ⟨0,0,0,0⟩ = true)
    (hx : x ≤ 86973087744) (hk : SafePrefix x k)
    (hu : ∀ i < k, shortcutOrbit x i % 3 ≠ 0) :
    oddRecipPrefix x k ≤ 11/2000 := by
  by_cases hl : k = 0
  · rw [hl,oddRecipPrefix_zero]; norm_num
  have ht : x % 3 ≠ 0 := hu 0 (by omega)
  apply (middle hc hx ht k hk).trans
  rw [allowance]
  split
  · norm_num [reserve]
  · exact (sub_le_self _ (by positivity)).trans (by norm_num [reserve])

end Strata.Mid

end A153330Goal3Proof
