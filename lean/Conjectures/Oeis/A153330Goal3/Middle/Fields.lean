import Conjectures.Oeis.A153330Goal3.Middle.Engine
import Conjectures.Oeis.A153330Goal3.Strata.GridFacts
import Conjectures.Oeis.A153330Goal3.Strata.Path

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Mid
open Strata.Packed

variable {n x y i j a b c : ℕ} {f : ℕ → ℕ}

theorem wp : 0 < W := by decide
theorem gp : g = 2^83 := by rfl
theorem fp : flag = 2^60 := by rfl
theorem wp_eq : 2^W = 19342813113834066795298816 := rfl

theorem const (n c : ℕ) (hc : c < 2^W) : Enc W n (unit n c) (fun _ => c) :=
  enc_rep wp _ c hc

theorem cut_word (n x : ℕ) : Enc W n (x &&& full n) (lane W x) := by
  apply enc wp
  exact fun i => lane_lo _ _ _ i

theorem field_word (x n : ℕ) (hab : a+b ≤ W) :
    Enc W n ((x >>> a) &&& unit n (2^b-1)) (fun i => lane W x i / 2^a % 2^b) := by
  have hb : 2^b ≤ 2^W := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := const n (2^b-1) (by have := Nat.two_pow_pos b; omega)
  apply enc wp
  intro i
  rw [lane_land,hm.atLane]
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
      lane_bit,lane_bit,Nat.testBit_shiftRight]
    by_cases hj : j < b
    · rw [show a+(W*i+j)=W*i+(j+a) by omega]
      simp [hj,show j<W by omega,show j+a<W by omega]
    · simp [hj]
  · simp

theorem field_enc (h : Enc W n x f) (hab : a+b ≤ W) :
    Enc W n ((x >>> a) &&& unit n (2^b-1)) (fun i => f i / 2^a % 2^b) := by
  apply (field_word x n hab).congr
  intro i hi
  rw [h.get hi]

theorem agnostic (x n b : ℕ) (hb : b ≤ W) : Enc W n (x &&& unit n (2^b-1))
    (fun i => lane W x i % 2^b) := by
  simpa using field_word x n (show 0+b ≤ W by omega)

theorem upper_zero {x : ℕ} (hx : x < 2^W)
    (hh : x &&& ((1 <<< W) - (1 <<< 75)) = 0) : x < 2^75 := by
  have h : ((1 <<< W) - (1 <<< 75)) ||| (2^75-1) = 2^W-1 := by decide
  have he : x = x % 2^75 := by
    calc
      x = x &&& (2^W-1) := by rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hx]
      _ = x % 2^75 := by
        rw [← h,Nat.and_or_distrib_left,hh,Nat.zero_or,Nat.and_two_pow_sub_one_eq_mod]
  exact he.trans_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem safe_h (h : Enc W n y f) (hs : safe n y = true) (hi : i < n) :
    f i < 2^75 := by
  rw [safe,beq_iff_eq] at hs
  have hu := const n ((1 <<< W) - (1 <<< 75)) (by decide)
  have he := (h.land hu wp).get hi
  rw [hs,lane_zero] at he
  exact upper_zero (h.fit i hi) he.symm

theorem halves (h : Enc W n x f) :
    Enc W n ((x >>> 1) &&& unit n (g-1)) (fun i => f i / 2) :=
  h.shr_mask wp (by decide : 1+83 ≤ W) h.fit

theorem marks (h : Enc W n x f) :
    Enc W n (x &&& unit n 1) (fun i => f i % 2) := by
  apply (h.land (const n 1 (by decide)) wp).congr
  intro i _
  exact Nat.and_two_pow_sub_one_eq_mod (f i) 1

theorem drop_high (h : Enc W n x f) (a : ℕ) :
    Enc W n (x >>> (W*a)) (fun i => lane W x (i+a)) := by
  apply enc' wp (fun i _ => lane_drop _ _ _ i)
  intro i hi
  rw [lane_drop,h.out (by omega)]

theorem mono_length (x : ℕ) (hi : i < n) (he : lane W x i ≠ 0) (k : ℕ) :
    i < shorter x k n := by
  induction k generalizing n with
  | zero => exact hi
  | succ k ih =>
    rw [shorter]
    split
    next hl =>
      rw [beq_iff_eq] at hl
      apply ih
      by_contra! h
      have ht := lane_drop W x (n/2) (i-n/2)
      rw [Nat.sub_add_cancel h,hl,lane_zero] at ht
      exact he ht.symm
    next => exact hi

end Strata.Mid

namespace Strata.Mid
open Strata.Packed
variable {x u y a i n k : ℕ} {f h v : ℕ → ℕ}

theorem shortcut_le (x : ℕ) : shortcutStep x ≤ 2*x := by
  unfold shortcutStep
  split <;> omega

theorem orbit_max (hx : x < 2^75) (k : ℕ) : shortcutOrbit x k < 2^(75+k) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [shortcutOrbit_succ',← add_assoc,pow_succ']
    exact (shortcut_le _).trans_lt (Nat.mul_lt_mul_of_pos_left ih (by decide))

theorem odd_add (h : x < g) :
    x/2 + (x &&& (g-x % 2)) + x % 2 = shortcutStep x := by
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · rw [he,Nat.sub_zero,gp,and_bit,Nat.testBit_lt_two_pow (show x < 2^83 from h)]
    simp [shortcutStep,he]
  · rw [ho,gp,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (show x < 2^83 from h),
      shortcutStep,ite_eq_left ho]
    omega

theorem step_ok (hy : Enc W n y v) (hh : ∀ i < n, v i < g) :
    Enc W n (step n y) (fun i => shortcutStep (v i)) := by
  have hn := marks hy
  have hm := (const n g (by decide)).sub hn (by intro i _; rw [gp]; omega)
  have hb := hy.land hm wp
  have ht := (halves hy).add hb (by
    intro i hi
    have := hh i hi
    have : v i &&& (g-v i % 2) ≤ v i := Nat.and_le_left
    rw [gp] at *
    rw [wp_eq]
    omega)
  refine (ht.add hn ?_).congr (fun i hi => odd_add (hh i hi))
  intro i hi
  rw [odd_add (hh _ hi)]
  exact (shortcut_le (v i)).trans_lt
    ((Nat.mul_lt_mul_of_pos_left (hh _ hi) (by decide : 0 < 2)).trans_le (by decide))

theorem walk_ok (hy : Enc W n y v) (hs : safe n y = true) (hk : k ≤ 8) :
    Enc W n (walk n k y) (fun i => shortcutOrbit (v i) k) := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    rw [walk]
    have hh : ∀ i < n, shortcutOrbit (v i) k < g := by
      intro i hi
      apply lt_of_lt_of_le (orbit_max (safe_h hy hs hi) k)
      rw [gp]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply (step_ok (ih (by omega)) hh).congr
    exact fun i _ => (shortcutOrbit_succ' _ _).symm

theorem reached_ok (hu : Enc W n u f) (hy : Enc W n y v) (hf : ∀ i < n, f i < 2^44)
    (hv : ∀ i < n, v i < g) :
    Enc W n (reached n u y) (fun i => if v i ≤ f i then g else 0) := by
  have ht := const n g (by decide)
  have hd := (ht.add hu (by
    intro i hi
    have := hf i hi
    rw [gp,wp_eq]
    omega)).sub hy (by intro i hi; exact (hv i hi).le.trans (Nat.le_add_right _ _))
  apply (hd.land ht wp).congr
  intro i hi
  rw [gp,guard_bit]
  · have := hv i hi
    rw [gp] at this
    split <;> split <;> omega
  · have := hf i hi
    omega

def Visit (y u k : ℕ) : Prop := ∃ d ≤ k, shortcutOrbit y d ≤ u

theorem Visit.weaken (h : Visit y u k) {m : ℕ} (hm : k ≤ m) : Visit y u m := by
  obtain ⟨d,hd,he⟩ := h
  exact ⟨d,hd.trans hm,he⟩

theorem Visit.prepend {q m : ℕ} (h : Visit (shortcutOrbit y q) u k) (hm : q+k ≤ m) :
    Visit y u m := by
  obtain ⟨d,hd,he⟩ := h
  exact ⟨q+d,by omega,by rw [shortcutOrbit_add]; exact he⟩

theorem tag_or (ha : x = 0 ∨ x = g) (hb : y = 0 ∨ y = g) :
    x ||| y = 0 ∨ x ||| y = g := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

def Accept (s : State) (n u k y a : ℕ) : Prop :=
  ∀ i < n, lane W a i = 0 →
    Visit (lane W y i) (lane W u i) (8*k) ∨
      (lane W s.mark i = 0 ∧ lane W s.y i = shortcutOrbit (lane W y i) (8*k))

theorem stage_ok (hu : Enc W n u f) (hf : ∀ i < n, f i < 2^44)
    (hy : Enc W n y v) (ha : Enc W n a h) (hh : ∀ i < n, h i = 0 ∨ h i = g)
    (hs : (stage n u k y a).ok = true) :
    Accept (stage n u k y a) n u k y a ∧ ∃ c, Enc W n (stage n u k y a).mark c ∧
      ∀ i < n, c i = 0 ∨ c i = g := by
  induction k generalizing y a v h with
  | zero =>
    refine ⟨?_,h,ha,hh⟩
    intro i hi hl
    exact .inr ⟨hl,by simp [stage]⟩
  | succ k ih =>
    rw [stage] at hs ⊢
    split
    next ht =>
      refine ⟨?_,h,ha,hh⟩
      intro i hi hl
      rw [beq_iff_eq] at ht
      rw [ht,(const n g (by decide)).get hi] at hl
      exact absurd hl (by decide : g ≠ 0)
    next ht =>
      rw [ite_eq_right ht] at hs
      split
      next hy' =>
        rw [ite_eq_left hy'] at hs
        have hw := walk_ok hy hy' (by decide : 8 ≤ 8)
        have hc := reached_ok hu hw hf (by
          intro i hi
          exact orbit_max (safe_h hy hy' hi) 8)
        have hb := ha.lor hc wp
        have hz (i : ℕ) (hi : i < n) : (h i ||| (if shortcutOrbit (v i) 8 ≤ f i then g else 0)) = 0 ∨
            (h i ||| (if shortcutOrbit (v i) 8 ≤ f i then g else 0)) = g :=
          tag_or (hh i hi) (by split <;> simp)
        obtain ⟨hr,hm⟩ := ih hw hb hz hs
        refine ⟨?_,hm⟩
        intro i hi hl
        rw [hu.get hi,hy.get hi]
        by_cases he : shortcutOrbit (v i) 8 ≤ f i
        · exact .inl ⟨8,by omega,he⟩
        · rw [ha.get hi] at hl
          have hri := hr i hi (by rw [hb.get hi,hl,ite_eq_right he]; rfl)
          rw [hw.get hi,hu.get hi] at hri
          rcases hri with hv' | ⟨h0,h1⟩
          · exact .inl (hv'.prepend (by omega))
          · refine .inr ⟨h0,?_⟩
            rw [h1,← shortcutOrbit_add,show 8+8*k=8*(k+1) by omega]
      next hh' => simp [hh'] at hs

end Strata.Mid

namespace Strata.Mid
open Strata.Packed
variable {n x m t y d i k j : ℕ} {f : ℕ → ℕ}

def Uniform (n m : ℕ) : Prop :=
  ∃ f, Enc W n m f ∧ ∀ i < n, f i = 0 ∨ f i = 2^W-1

theorem repeat_mask (h : Enc W n x f) (hb : ∀ i < n, f i ≤ 1) :
    Uniform n (x*((1 <<< W)-1)) ∧
    Enc W n (x*((1 <<< W)-1)) (fun i => f i*(2^W-1)) := by
  rw [oneShift]
  have hc (i : ℕ) (hi : i < n) : f i*(2^W-1) = 0 ∨ f i*(2^W-1) = 2^W-1 := by
    have := hb i hi
    rcases (show f i = 0 ∨ f i = 1 by omega) with h0|h1 <;> simp [*]
  have hw := h.mul (2^W-1) (by
    intro i hi
    have := Nat.two_pow_pos W
    rcases hc i hi with he|he <;> omega)
  exact ⟨⟨_,hw,hc⟩,hw⟩

theorem pick_uniform (n t j : ℕ) : Uniform n (pick n t j) := by
  have hr := agnostic (t >>> j) n 1 (by decide)
  exact (repeat_mask hr (by intro i _; omega)).1

theorem mask_eq (x : ℕ) (hx : x < 2^W) : x &&& (2^W-1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hx]

theorem flag_eq (h : flag ≤ x) (hu : x < 2*flag) : x &&& flag = flag := by
  rw [fp] at *
  rw [guard_bit (by omega),ite_eq_left h]

theorem move_preserves (hm : Uniform n m) (ht : moveOk n m d t = true)
    (hi : i < n) (hl : flag ≤ lane W t i) (hu : lane W t i < 2*flag) :
    ∃ j < n, ∀ x, lane W (move n m d x) j = lane W x i := by
  obtain ⟨f,he,hf⟩ := hm
  have hon (j : ℕ) : lane W m j = 0 ∨ lane W m j = 2^W-1 := by
    rw [he.atLane]
    split
    · exact hf _ ‹_›
    · exact .inl rfl
  have all : Enc W n (full n) (fun _ => 2^W-1) := maskAll wp n
  have hsub := all.sub he (fun j hj => Nat.le_pred_of_lt (he.fit _ hj))
  have hm' := he.lor (drop_high he d) wp
  have hkeep := all.sub hm' (fun j hj => Nat.le_pred_of_lt (hm'.fit _ hj))
  have ekeep (j : ℕ) (hj : j < n) :
      lane W (full n - (m ||| (m >>> (W*d)))) j =
        2^W-1-(lane W m j ||| lane W m (j+d)) := by
    rw [hkeep.get hj,he.get hj]
  simp only [moveOk,Bool.and_eq_true,beq_iff_eq] at ht
  obtain ⟨hz,hcheck⟩ := ht
  rcases hon i with h0|h1
  · refine ⟨i,hi,?_⟩
    have h2 : lane W m (i+d) = 0 := by
      rcases hon (i+d) with h|h
      · exact h
      have a := congrArg (fun z => lane W z i) hcheck
      rw [lane_land,lane_land,lane_land,lane_drop,h,hsub.get hi,
        ← he.get hi,h0,Nat.sub_zero,Nat.and_self,(const n flag (by decide)).get hi,
        Nat.and_comm _ (lane W t i),mask_eq _ (lane_lt _ _ _),flag_eq hl hu,lane_zero] at a
      exact absurd a (by decide : flag ≠ 0)
    intro x
    rw [move,lane_lor,lane_land,ekeep _ hi,lane_drop,lane_land,h0,h2]
    simp [mask_eq _ (lane_lt _ _ _)]
  · have hd : d ≤ i := by
      by_contra! hh
      have a := congrArg (fun z => lane W z i) hz
      dsimp only [full] at a
      rw [lane_lo,ite_eq_left hh,h1,lane_zero] at a
      exact absurd a (by decide : 2^W-1 ≠ 0)
    refine ⟨i-d,by omega,?_⟩
    intro x
    rw [move,lane_lor,lane_land,ekeep _ (by omega),lane_drop,lane_land,Nat.sub_add_cancel hd,h1]
    rcases hon (i-d) with h|h <;> simp [h,mask_eq _ (lane_lt _ _ _)]

theorem scatter_preserves (hs : (scatter n k j t y).ok = true)
    (hi : i < n) (hl : flag ≤ lane W t i) (hu : lane W t i < 2*flag) :
    ∃ r < n, lane W (scatter n k j t y).mark r = lane W t i ∧
      lane W (scatter n k j t y).y r = lane W y i := by
  induction k generalizing j t y i with
  | zero => exact ⟨i,hi,rfl,rfl⟩
  | succ k ih =>
    rw [scatter] at hs ⊢
    split
    next h =>
      rw [ite_eq_left h] at hs
      obtain ⟨r,hr,he⟩ := move_preserves (pick_uniform n t j) h hi hl hu
      obtain ⟨s,hs',ha,hb⟩ := ih hs hr (by rwa [he]) (by rwa [he])
      exact ⟨s,hs',ha.trans (he t),hb.trans (he y)⟩
    next h => simp [h] at hs

end Strata.Mid

namespace Strata.Mid
open Strata.Packed

variable {n x m t u y a i k j : ℕ} {f h v : ℕ → ℕ}

theorem contract_ok (hu : Enc W n u f) (hf : ∀ i < n, f i < 2^44)
    (ha : Enc W n a h) (hh : ∀ i < n, h i = 0 ∨ h i = g)
    (hs : (contract n k u a y).ok = true) (hi : i < n) (he : lane W a i = 0) :
    ∃ r < shorter (contract n k u a y).mark 9 n,
      lane W (contract n k u a y).mark r / 2^16 % 2^44 = f i ∧
      lane W (contract n k u a y).y r = lane W y i := by
  let c (i : ℕ) := if h i = 0 then 0 else 1
  have hc : Enc W n (a >>> 83) c := ha.shr_exact wp (by
    intro i hi
    rcases hh i hi with h0|h1
    · simp [c,h0]
    · simp [c,h1,gp])
  have hb (i : ℕ) : c i ≤ 1 := by unfold c; split <;> decide
  have he' : c i = 0 := by simp [c,← ha.get hi,he]
  have hk := (repeat_mask ((const n 1 (by decide)).sub hc (fun i _ => hb i))
    (by intro l _; omega)).2
  let r := ranks n (a >>> 83) k
  have hr := agnostic r n 16 (by decide)
  have hl := hu.ushl 16 (by
    intro l hl
    have := hf l hl
    rw [wp_eq]
    omega)
  have hq := (hr.add hl (by
    intro l hl
    have := hf l hl
    rw [wp_eq]
    omega)).add (const n flag (by decide)) (by
      intro l hl
      have := hf l hl
      rw [wp_eq,fp]
      omega)
  let z := lane W r i % 2^16 + f i*2^16 + flag
  have hz : lane W (((r &&& unit n 65535) + (u <<< 16) + unit n flag) &&&
      ((unit n 1 - (a >>> 83))*((1 <<< W)-1))) i = z := by
    rw [lane_land,hk.get hi,he',Nat.sub_zero,one_mul,mask_eq _ (lane_lt _ _ _)]
    exact hq.get hi
  have hi' := hf i hi
  have hz' : flag ≤ z ∧ z < 2*flag ∧ z / 2^16 % 2^44 = f i := by
    unfold z
    rw [fp]
    omega
  unfold contract at hs ⊢
  dsimp only at hs ⊢
  obtain ⟨l,hl,ht,hy⟩ := scatter_preserves hs hi (by rw [hz]; exact hz'.1)
    (by rw [hz]; exact hz'.2.1)
  rw [hz] at ht
  refine ⟨l,mono_length _ hl ?_ 9,by rw [ht]; exact hz'.2.2,?_⟩
  · rw [ht]
    exact (lt_of_lt_of_le (by decide : 0 < flag) hz'.1).ne'
  · rw [hy,lane_land,hk.get hi,he',Nat.sub_zero,one_mul,mask_eq _ (lane_lt _ _ _)]

def fuel : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (l,_)::ls => 8*l + fuel ls

theorem stages_ok {ls : List (ℕ × ℕ)} (hu : Enc W n u f) (hf : ∀ i < n, f i < 2^44)
    (hy : Enc W n y v) (hs : stages ls n u y = true) (hi : i < n) :
    Visit (v i) (f i) (fuel ls) := by
  induction ls generalizing n u f y v i with
  | nil => simp [stages] at hs
  | cons p ls ih =>
    obtain ⟨l,j⟩ := p
    simp only [stages,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,force_eq] at hs
    obtain ⟨hok,ha,henc,htag⟩ := stage_ok hu hf hy (enc_zero W n) (fun _ _ => .inl rfl) hs.1
    have hw := hok i hi (lane_zero _ _)
    rw [hy.get hi,hu.get hi] at hw
    rw [fuel]
    rcases hw with hh|⟨hl,hv⟩
    · exact hh.weaken (Nat.le_add_right _ _)
    rcases hs.2 with hall|⟨hb,ht⟩
    · rw [hall,(const n g (by decide)).get hi] at hl
      exact absurd hl (by decide : g ≠ 0)
    · obtain ⟨r,hr,hh,he⟩ := contract_ok hu hf henc htag hb hi hl
      have hm := ih (field_word _ _ (show 16+44 ≤ W by decide))
        (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)) (cut_word _ _) ht hr
      rw [hh,he,hv] at hm
      exact hm.prepend (le_refl _)

end Strata.Mid

end A153330Goal3Proof
