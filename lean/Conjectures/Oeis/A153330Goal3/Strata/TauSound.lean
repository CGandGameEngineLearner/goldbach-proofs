import Conjectures.Oeis.A153330Goal3.Strata.Lookup
import Conjectures.Oeis.A153330Goal3.Strata.Threshold
import Conjectures.Oeis.A153330Goal3.Strata.Fast
import Conjectures.Oeis.A153330Goal3.Strata.Survive
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Term
open Strata.Packed

variable {k u q r x n y : ℕ} {f : ℕ → ℕ}

theorem W_pos : 0 < W := by decide
theorem inner_eq : inner = 2^22 := by rfl
theorem guard_eq : guard = 2^20 := by rfl

theorem encConst (n a : ℕ) (ha : a < 4294967296) :
    Enc W n (rep W n a) (fun _ => a) := enc_rep W_pos _ _ ha

theorem cut_small (hq : q ≤ 4) (hr : r < m q) : cut q r ≤ 320 := by
  apply (cut_le hq hr).trans
  interval_cases q <;> decide

theorem adjust_sound (b d : ℕ) (a : Enc W (band k) x f) (bd : d ≤ b)
    (hb : b < inner) (hf : ∀ i < band k, f i < inner) :
    Enc W (band k) (adjust k x b d) (fun i => max (b-d) (f i-d)) := by
  let t := ((x + rep W (band k) (inner-b)) &&& rep W (band k) inner) >>> 22
  let bit := fun i => if b ≤ f i then 1 else 0
  have hw : 2^W = 4294967296 := rfl
  have hg : inner = 4194304 := rfl
  have hs := a.add (encConst _ (inner-b) (by omega)) (by
    intro i hi
    have := hf i hi
    omega)
  have ht : Enc W (band k) t bit := by
    apply (hs.land (encConst _ inner (by omega)) W_pos).shr_exact W_pos
    intro i hi
    have h := hf i hi
    have hu : f i + (inner-b) < 2^22 * 2 := by omega
    nth_rw 2 [inner_eq]
    rw [guard_bit hu]
    unfold bit
    split <;> split <;> omega
  have hbit (i : ℕ) : bit i ≤ 1 := by unfold bit; split <;> omega
  have ha := ht.mul (inner-1) (by
    intro i _
    have := Nat.mul_le_mul_right (inner-1) (hbit i)
    rw [one_mul] at this
    omega)
  have hv := ht.mul b (by
    intro i _
    have := Nat.mul_le_mul_right b (hbit i)
    rw [one_mul] at this
    omega)
  have htmp (i : ℕ) (hi : i < band k) :
      (f i &&& bit i*(inner-1)) = if b ≤ f i then f i else 0 := by
    unfold bit
    split
    · rw [one_mul,inner_eq,Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (show f i < 2^22 from hf _ hi)]
    · simp
  have hd := (a.land ha W_pos).sub hv (by
    intro i hi
    rw [htmp i hi]
    unfold bit
    split <;> simp <;> omega)
  have he (i : ℕ) (hi : i < band k) :
      b-d + ((f i &&& bit i*(inner-1)) - bit i*b) = max (b-d) (f i-d) := by
    rw [htmp i hi]
    unfold bit
    split <;> simp <;> omega
  exact ((encConst _ (b-d) (by omega)).add hd (by
    intro i hi
    rw [he i hi]
    have := hf i hi
    omega)).congr he

theorem even_sound (hq : q ≤ 4) (hr : r < m q)
    (a : Enc W (band k) x f) (hf : ∀ i < band k, f i < guard) :
    Enc W (band k) (adjust k (x <<< 1) (cut q r) 0)
      (fun i => max (cut q r) (f i * 2)) := by
  have h := cut_small hq hr
  have hb (i : ℕ) (hi : i < band k) : f i * 2 < inner :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (hf _ hi) (by decide : 0 < 2)) (by decide)
  have he := a.ushl 1 (fun i hi => (hb _ hi).trans (by decide : inner < 2^W))
  have hx := adjust_sound (cut q r) 0 he (Nat.zero_le _)
    (h.trans_lt (by decide : 320 < inner)) hb
  simpa using hx

theorem odd_sound (hq : q ≤ 4) (hr : r < m q)
    (a : Enc W (band k) x f) (hf : ∀ i < band k, f i < guard) :
    Enc W (band k)
      (adjust k (((x * 341) >>> 9) &&& rep W (band k) (inner-1)) (cut q r + 16) 16)
      (fun i => max (cut q r) (f i * 341 / 512 - 16)) := by
  have h := cut_small hq hr
  have hf' (i : ℕ) (hi : i < band k) : f i*341 < 2^(9+22) :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (hf _ hi) (by decide : 0 < 341)) (by decide)
  have h' := a.mul 341 (fun i hi => (hf' _ hi).trans (by decide : 2^(9+22) < 2^W))
  have he := h'.shr_mask W_pos (by decide : 9+22 ≤ W) hf'
  have hb (i : ℕ) (hi : i < band k) : f i*341/2^9 < inner := by
    have := hf' i hi
    rw [inner_eq]
    omega
  have hx := adjust_sound (cut q r+16) 16 he (by omega)
    (by rw [inner_eq]; omega) hb
  simp only [Nat.add_sub_cancel] at hx
  exact hx

theorem tau_sound (u : ℕ) (hq : q ≤ 4) (hr : r < m q) (hk : k ≤ 14) (h : k+q ≤ 15) :
    Enc W (band k) (tau k u q r) (fun i => need k q r (3^u*i)) := by
  induction k generalizing q r u with
  | zero =>
    exact enc_single W_pos ((cut_small hq hr).trans_lt (by decide : 320 < 2^W))
  | succ k ih =>
    have hq' : min 4 (q+1) ≤ 4 := by omega
    have he := even_sound hq hr (ih u hq (rho_lt q r) (by omega) (by omega))
      (fun _ _ => need_bound hq (rho_lt q r) (by omega : k ≤ 14) (by omega) _)
    have ho := odd_sound hq hr (ih (u+1) hq' (om_lt q r) (by omega) (by omega))
      (fun _ _ => need_bound hq' (om_lt q r) (by omega : k ≤ 14) (by omega) _)
    have hrot := ho.rot W_pos (show off k u < band k from Nat.mod_lt _ (band_pos _))
    rw [tau]
    simp only [force_eq]
    rw [band_eq k] at he hrot
    rw [band_eq (k+1),band_eq k]
    apply (Enc.weave W_pos he hrot).congr
    intro i _
    rcases Nat.even_or_odd i with ⟨i,hi⟩|⟨i,hi⟩
    · subst_vars
      rw [← two_mul, ite_eq_left (by omega : (2*i) % 2=0), show 2*i/2=i by omega]
      rw [need,show 3^u*(2*i)=2*(3^u*i) by ring]
      rw [ite_eq_left (by omega : 2*(3^u*i) % 2=0),show 2*(3^u*i)/2=3^u*i by omega]
    · subst_vars
      have hodd : 3^u*(2*i+1) % 2 = 1 :=
        Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul (show Odd (2*i+1) from ⟨_,rfl⟩))
      rw [ite_eq_right (by omega : ¬ (2*i+1) % 2=0), show (2*i+1)/2=i by omega,need,
          ite_eq_right (by omega : ¬3^u*(2*i+1) % 2=0)]
      rw [← band_eq k, need_congr (odd_mod k u i)]

theorem sheet (hu : u ≤ 10) (hr : u = 0 ∨ r % 3 ≠ 0) :
    fast u (r % m (min 1 u)) = tau 14 u (min 1 u) (r % m (min 1 u)) := by
  have h := verified ⟨u, by omega⟩
  simp only [tabTest,lookup,force_eq, beq_iff_eq] at h
  rcases hr with rfl|hr
  · simp only [ite_true, beq_iff_eq] at h
    rw [show r % m (min 1 0) = 0 by exact Nat.mod_one r]
    exact h
  by_cases he : u = 0
  · subst u
    simp only [ite_true, beq_iff_eq] at h
    rw [show r % m (min 1 0) = 0 by exact Nat.mod_one r]
    exact h
  have hq : min 1 u = 1 := by omega
  rw [ite_eq_right he] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [hq] at h ⊢
  have hm : m 1 = 3 := by decide
  rw [hm] at h ⊢
  rcases (by omega : r % 3=1 ∨ r % 3=2) with h'|h'
  · rw [h']; exact h.1
  · rw [h']; exact h.2

end Strata.Term

namespace Strata.Term
open Strata.Packed Finset

variable {k n q r u j b x y z st i a : ℕ}

theorem mod_three (hu : u ≠ 0) (n : ℕ) : n % m u % 3 = n % 3 := by
  apply Nat.mod_mod_of_dvd
  exact dvd_pow_self _ (show min 4 u ≠ 0 by omega)

theorem front_ok (x n : ℕ) :
    (front x n).u ≤ n ∧ ((front x n).u = 0 ∨ (front x n).r % 3 ≠ 0) := by
  induction n with
  | zero => exact ⟨le_rfl, .inl rfl⟩
  | succ n ih =>
    simp only [front,upd,beq_iff_eq]
    generalize front x n = p at ih ⊢
    split
    · refine ⟨by dsimp; omega, ?_⟩
      simp only [rho]
      rcases ih.2 with he|he
      · exact .inl he
      by_cases hu : p.u = 0
      · exact .inl hu
      rw [mod_three hu]
      omega
    · refine ⟨by dsimp; omega, .inr ?_⟩
      simp only [om,mod_three (Nat.succ_ne_zero _)]
      omega

def needAt (p : Info) (a : ℕ) :=
  need 14 (min 1 p.u) (p.r % m (min 1 p.u)) (p.y + 3^p.u*a)

theorem needAt_small (p : Info) (a : ℕ) : needAt p a < guard :=
  need_bound (by omega : min 1 p.u ≤ 4) (Nat.mod_lt _ (ternary _))
    (by decide : 14 ≤ 14) (by omega) _

theorem finish_ok (p : Info) (hu : p.u ≤ 10) (hr : p.u = 0 ∨ p.r % 3 ≠ 0) :
    Enc W (band 14) (finish 14 p) (needAt p) := by
  unfold finish
  rw [sheet hu hr]
  let j := ((inv3 14)^p.u * p.y) % band 14
  have he := tau_sound p.u (by omega : min 1 p.u ≤ 4) (Nat.mod_lt p.r (ternary _))
    (by decide : 14 ≤ 14) (by omega)
  apply (he.rot W_pos (show j < band 14 from Nat.mod_lt _ (band_pos _))).congr
  intro a _
  apply need_congr
  refine ((Nat.mod_modEq _ _).mul_left _).trans ?_
  rw [mul_add, add_comm]
  apply Nat.ModEq.add_right
  refine ((Nat.mod_modEq _ _).mul_left _).trans ?_
  rw [← mul_assoc]
  simpa using (inv3_pow 14 p.u).mul_right p.y

def vote (st z i a : ℕ) :=
  let p := front (st*i) 10
  if z < p.h then 0
  else if needAt p a ≤ (3^p.u * z + p.b) / 1024 then 1 else 0

theorem vote_le (st z i a : ℕ) : vote st z i a ≤ 1 := by
  simp only [vote]
  split <;> [omega; split <;> omega]

theorem row_ok (st z i : ℕ) :
    Enc W (band 14) (row 14 st z i) (fun a => vote st z i a * guard) := by
  have ho := front_ok (st*i) 10
  simp only [row,vote]
  generalize front (st*i) 10 = p at ho ⊢
  split
  · simpa only [zero_mul] using enc_zero W (band 14)
  let y := min (guard-1) ((3^p.u*z+p.b)/1024)
  have hg : guard = 1048576 := rfl
  have hy : y < guard := by unfold y; omega
  have ht := (encConst (band 14) (guard+y) (by omega)).sub
    (finish_ok p ho.1 ho.2) (by intro a _; have := needAt_small p a; omega)
  apply (ht.land (encConst _ guard (by omega)) W_pos).congr
  intro a _
  have ha := needAt_small p a
  have hb : guard+y-needAt p a < 2^20 * 2 := by omega
  nth_rw 2 [guard_eq]
  rw [guard_bit hb]
  unfold y
  split <;> split <;> simp <;> omega

end Strata.Term

namespace Strata.Term

variable {n k x a z st i y : ℕ} {p : Info}

structure Within (a z n k : ℕ) (p : Info) (x : ℕ) : Prop where
  low : p.h ≤ z
  rem : p.r = x % m p.u
  off : x ≡ p.y + (3^p.u*a)*band n [MOD band (n+14)]
  valid : Passed (n+14) x (3^p.u*z + p.b) (band k)

private theorem pass_bound (x w z b d : ℕ) (hw : 0 < w) (h : x*d ≤ w*z+b) :
    (x*d+(w-1)-b)/w ≤ z := by
  rw [Nat.div_le_iff_le_mul hw, mul_comm z]
  omega

theorem Within.advance (h : Within a z (n+1) k p x) :
    Within a z n (k+1) (upd k p) (shortcutStep x) := by
  have hc := h.valid.here p.u
  rw [← h.rem] at hc
  have be := pass_bound _ _ _ _ _ (Nat.pow_pos (by decide)) hc
  have bh := max_le h.low be
  have hoff := h.off
  have hp := h.valid
  rw [show n+1+14=n+14+1 by omega,band_succ (n+14),band_succ n, mul_comm 2 (band n),
      ← mul_assoc] at hoff
  have hpar : x % 2 = p.y % 2 := by
    have h2 : x % 2 = (p.y + 3^p.u*a*band n*2) % 2 := hoff.of_mul_right _
    omega
  rw [show n+1+14=n+14+1 by omega, Passed] at hp
  have hs := hp.2.2
  simp only [upd,beq_iff_eq]
  split
  next he =>
    have he' := hpar.trans he
    rw [ite_eq_left he'] at hs
    refine ⟨bh, ?_, ?_, ?_⟩
    · dsimp only
      rw [h.rem,rho_mod _ _ he',step_even he']
    · dsimp only
      rw [step_even he']
      exact advance_even _ _ _ _ hoff
    · rw [band_succ]
      exact hs
  next he =>
    have ho : x % 2 = 1 := by omega
    rw [ite_eq_right (by omega : ¬x % 2 = 0)] at hs
    refine ⟨bh, ?_, ?_, ?_⟩
    · dsimp only
      rw [h.rem,om_mod _ _ ho,step_odd ho]
    · dsimp only
      rw [step_odd ho,show 3^(p.u+1)*a*band n = 3*(3^p.u*a*band n) by ring]
      exact advance_odd _ _ _ _ hoff
    · dsimp only
      rw [band_succ,show 3^(p.u+1)*z + 3*(p.b + 16*band k) =
          3*(3^p.u*z+p.b+16*band k) by ring]
      exact hs

theorem Within.iterate (h : Within a z n k (front y k) x) :
    ∃ v, Within a z 0 (k+n) (front y (k+n)) v := by
  induction n generalizing k x with
  | zero => exact ⟨x,h⟩
  | succ n ih =>
    rw [show k+(n+1)=k+1+n by omega]
    exact ih h.advance

theorem survived_vote (h : Passed 24 x z 1)
    (he : x ≡ st*i + a*1024 [MOD band 24]) : vote st z i a = 1 := by
  have ht : Within a z 10 0 (front (st*i) 0) x := by
    refine ⟨Nat.zero_le _, ?_, ?_, ?_⟩
    · change 0 = x % 1
      exact (Nat.mod_one _).symm
    · simp only [front, pow_zero, one_mul]; exact he
    · simp only [front,pow_zero,one_mul,add_zero]; exact h
  obtain ⟨v,hv⟩ := ht.iterate
  have he' : v ≡ (front (st*i) 10).y + 3^(front (st*i) 10).u*a [MOD band 14] := by
    simpa only [show band 0 = 1 from rfl, mul_one] using hv.off
  let p := front (st*i) 10
  have hr : p.r % m (min 1 p.u) = v % m (min 1 p.u) := by
    rw [show p.r = v % m p.u from hv.rem]
    exact Nat.mod_mod_of_dvd _ (m_mono (min_le_right 1 _))
  have hh : needAt p a ≤ (3^p.u*z+p.b)/1024 := by
    rw [needAt, hr, ← need_congr he']
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 1024)).2
    exact hv.valid.need_le _
  simp only [vote]
  rw [ite_eq_right (not_lt.mpr hv.low),ite_eq_left hh]

end Strata.Term

/-! Exact running sums and padded windows for the 24-bit progression table. -/
namespace Strata.Term
open Strata.Packed Finset

variable {k n m' r u j b x y z st i a : ℕ}

def total (st z a n : ℕ) := ∑ i ∈ range n, vote st z i a

theorem zero_total (st z a : ℕ) : total st z a 0 = 0 := by simp [total]

theorem total_succ (st z a n : ℕ) :
    total st z a (n+1) = total st z a n + vote st z n a := sum_range_succ _ _

theorem total_le (st z a n : ℕ) : total st z a n ≤ n := by
  unfold total
  exact (sum_le_sum (g := fun _ => 1) (fun _ _ => vote_le _ _ _ _)).trans (by simp)

theorem total_mono (st z a : ℕ) {m n : ℕ} (h : m ≤ n) :
    total st z a m ≤ total st z a n :=
  sum_le_sum_of_subset (range_mono h)

theorem total_diff (st z a i n : ℕ) : total st z a (i+n) - total st z a i ≤ n := by
  unfold total
  rw [sum_range_add, Nat.add_sub_cancel_left]
  exact (sum_le_sum (g := fun _ => 1) (fun _ _ => vote_le _ _ _ _)).trans (by simp)

theorem block_ok (st z i : ℕ) (hb : b ≤ 3) :
    Enc W (band 14) (rowBlock 14 st z b i)
      (fun a => (total st z a (i + band b) - total st z a i) * guard) := by
  induction b generalizing i with
  | zero =>
    rw [rowBlock]
    apply (row_ok st z i).congr
    intro a _
    rw [show band 0 = 1 from rfl, total_succ, Nat.add_sub_cancel_left]
  | succ b ih =>
    have he (a : ℕ) :
        (total st z a (i + band b) - total st z a i) * guard +
        (total st z a (i + band b + band b) - total st z a (i + band b)) * guard =
        (total st z a (i + band (b+1)) - total st z a i) * guard := by
      rw [← add_mul, band_succ, two_mul, ← add_assoc]
      congr 1
      have := total_mono st z a (Nat.le_add_right i (band b))
      have := total_mono st z a (Nat.le_add_right (i+band b) (band b))
      omega
    rw [rowBlock]
    refine ((ih i (by omega)).add (ih (i+band b) (by omega)) ?_).congr (fun a _ => he a)
    intro a _
    rw [he]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (total_diff _ _ _ _ _))
    have hb' : band (b+1) ≤ 8 := by rw [band_eq]; exact Nat.pow_le_pow_right (by decide : 0<2) hb
    exact lt_of_le_of_lt (Nat.mul_le_mul_right guard hb') (by decide)

theorem part_ok (st z : ℕ) (hb : b ≤ 128) :
    Enc W (band 14) (part 14 st z b) (fun a => total st z a (8*b) * guard) := by
  induction b with
  | zero =>
    rw [part]
    simpa only [mul_zero,zero_total,zero_mul] using enc_zero W (band 14)
  | succ b ih =>
    have he (a : ℕ) : total st z a (8*b) * guard +
        (total st z a (8*b+band 3) - total st z a (8*b)) * guard =
        total st z a (8*(b+1)) * guard := by
      rw [← add_mul, Nat.add_sub_of_le (total_mono st z a (Nat.le_add_right _ _)), mul_add,
          mul_one,show band 3 = 8 from rfl]
    rw [part]
    refine ((ih (by omega)).add (block_ok st z (8*b) (show 3≤3 from le_rfl)) ?_).congr
      (fun a _ => he a)
    intro a _
    rw [he]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (total_le _ _ _ _))
    exact lt_of_le_of_lt (Nat.mul_le_mul_right guard (by omega : 8*(b+1) ≤ 1024)) (by decide)

def window (st z a i : ℕ) :=
  total st z a 1024 - total st z a i + total st z ((a+st) % band 14) i

def padded (st z a b : ℕ) :=
  total st z a 1024 - total st z a (8*b) + total st z ((a+st) % band 14) (8*(b+1))

theorem padded_le (st z a b : ℕ) (hb : b < 128) : padded st z a b ≤ 1032 := by
  have := total_diff st z a (8*b) (1024-8*b)
  rw [Nat.add_sub_of_le (by omega : 8*b ≤ 1024)] at this
  have := total_le st z ((a+st) % band 14) (8*(b+1))
  unfold padded
  omega

theorem padding (st z a : ℕ) : window st z a i ≤ padded st z a (i/8) := by
  have := total_mono st z a (by omega : 8*(i/8) ≤ i)
  have := total_mono st z ((a+st) % band 14) (by omega : i ≤ 8*(i/8+1))
  unfold window padded
  omega

end Strata.Term

namespace Strata.Term
open Strata.Packed Finset

variable {k n u j b c x y z st i a s : ℕ}

theorem padded_ok (st z : ℕ) (hb : b < 128) :
    Enc W (band 14)
      ((part 14 st z 128 - part 14 st z b) +
        rot W (band 14) (part 14 st z (b+1)) (st % band 14))
      (fun a => padded st z a b * guard) := by
  have hx := (part_ok st z (b := 128) le_rfl).sub (part_ok st z hb.le)
    (fun a _ => Nat.mul_le_mul_right guard (total_mono st z a (by omega)))
  have hy := (part_ok st z hb).rot W_pos (Nat.mod_lt st (band_pos 14))
  have he (a : ℕ) :
      total st z a (8*128)*guard - total st z a (8*b)*guard +
        total st z ((a+st % band 14) % band 14) (8*(b+1))*guard = padded st z a b * guard := by
    rw [Nat.add_mod_mod,← Nat.sub_mul,← add_mul]
    rfl
  refine (hx.add hy ?_).congr (fun a _ => he a)
  intro a _
  rw [he]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right guard (padded_le _ _ _ _ hb)) (by decide)

theorem test_one {f : ℕ → ℕ} (hf : Enc W (band 14) x (fun a => f a * guard))
    (hb : ∀ i, f i ≤ 1032) (hc : c ≤ 1024)
    (h : (rep W (band 14) (hbit+c*guard) - x) &&& rep W (band 14) hbit =
          rep W (band 14) hbit)
    (ha : a < band 14) : f a ≤ c := by
  have hg : guard = 1048576 := rfl
  have hj : hbit = 2147483648 := rfl
  have hq := (encConst (band 14) (hbit+c*guard) (by rw [hg,hj]; omega)).sub hf (by
    intro i _
    have := hb i
    rw [hg,hj]
    omega)
  have ht := encConst (band 14) hbit (by omega)
  have hm := (hq.land ht W_pos).get ha
  rw [h, ht.get ha] at hm
  have hu : hbit+c*guard-f a*guard < 2^31 * 2 := by rw [hg,hj]; omega
  nth_rw 3 [show hbit = 2^31 from rfl] at hm
  rw [guard_bit hu] at hm
  rw [hg,hj] at hm
  split at hm <;> omega

theorem test_ok (hc : c ≤ 1024) (h : testWindows 14 st z c n = true)
    (hn : n ≤ 128) (hb : b < n) (ha : a < band 14) : padded st z a b ≤ c := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [testWindows,Bool.and_eq_true,beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl|h'
    · exact test_one (f := fun i => padded st z i b) (padded_ok st z (b := b) hn)
        (fun i => padded_le st z i b hn) hc h.1 ha
    · exact ih h.2 (by omega) h'

theorem caps_bounded : caps.all (fun p => decide (p.2 ≤ 1024)) = true := by decide +kernel

theorem windows_ok (h : portion s caps = true) (hz : (z,c) ∈ caps) (ha : a < band 14)
    (hi : i < 1024) : window (3^s) z a i ≤ c := by
  have hc : c ≤ 1024 := of_decide_eq_true (List.all_eq_true.mp caps_bounded _ hz)
  simp only [portion,force_eq,List.all_eq_true] at h
  have ht := h _ hz
  exact (padding _ _ _).trans (test_ok hc ht le_rfl (by omega) ha)

end Strata.Term

/-!
A progression of 1024 inputs can wrap at an arbitrary row. Its step is
invertible modulo 2^24. Split it at the wrap and use the corresponding
final and initial parts of consecutive columns in the table.
-/
namespace Strata.Term
open Finset

variable {st s a z i x c : ℕ}

theorem column (x s : ℕ) :
    ∃ i a, i < 1024 ∧ a < band 14 ∧ x ≡ 3^s*i+a*1024 [MOD band 24] := by
  let t := (inv3 24)^s * x
  let q := 3^s * (t/1024)
  refine ⟨t % 1024, q % band 14, Nat.mod_lt _ (by decide), Nat.mod_lt _ (band_pos _), ?_⟩
  have he : x ≡ 3^s*t [MOD band 24] := by
    unfold t
    rw [← mul_assoc]
    simpa only [one_mul] using ((inv3_pow 24 s).mul_right x).symm
  have hq : q ≡ q % band 14 [MOD band 14] := (Nat.mod_modEq _ _).symm
  refine he.trans ?_
  have ht : 3^s*t = 3^s*(t % 1024)+q*1024 := by
    unfold q
    rw [mul_assoc, mul_comm (t/1024), ← mul_add,Nat.mod_add_div]
  rw [ht]
  exact (hq.mul_right' 1024).add_left _

theorem rolled {j : ℕ} (h : x ≡ st*i+a*1024 [MOD band 24]) (hi : i < 1024) :
    x+st*(1024-i+j) ≡ st*j+((a+st) % band 14)*1024 [MOD band 24] := by
  refine (h.add_right _).trans ?_
  rw [show st*i+a*1024+st*(1024-i+j) = st*j+(a+st)*1024 by
    rw [mul_add, Nat.mul_sub, add_mul]
    have := Nat.mul_le_mul_left st hi.le
    omega]
  exact ((Nat.mod_modEq (a+st) (band 14)).symm.mul_right' 1024).add_left _

theorem window_count (v : ℕ → ℕ) (hv : ∀ j < 1024, v j ≤ 1)
    (hp : ∀ j < 1024, v j ≠ 0 → Passed 24 (x+st*j) z 1)
    (h : x ≡ st*i+a*1024 [MOD band 24]) (hi : i < 1024) :
    ∑ j ∈ range 1024, v j ≤ window st z a i := by
  have h₁ : ∑ j ∈ range (1024-i), v j ≤ total st z a 1024 - total st z a i := by
    have ht : total st z a 1024 = total st z a i +
        ∑ j ∈ range (1024-i), vote st z (i+j) a := by
      unfold total
      rw [← sum_range_add, Nat.add_sub_of_le hi.le]
    rw [ht,Nat.add_sub_cancel_left]
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    by_cases hz : v j = 0
    · exact hz.le.trans (Nat.zero_le _)
    have he : x+st*j ≡ st*(i+j)+a*1024 [MOD band 24] := by
      rw [mul_add,add_right_comm (st*i)]
      exact h.add_right _
    rw [survived_vote (hp j (by omega) hz) he]
    exact hv j (by omega)
  have h₂ : ∑ j ∈ range i, v (1024-i+j) ≤ total st z ((a+st) % band 14) i := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    by_cases hz : v (1024-i+j) = 0
    · exact hz.le.trans (Nat.zero_le _)
    rw [survived_vote (hp _ (by omega) hz) (rolled h hi)]
    exact hv _ (by omega)
  have ha := add_le_add h₁ h₂
  rw [← sum_range_add,Nat.sub_add_cancel hi.le] at ha
  exact ha

theorem bounded_count (h : portion s caps = true) (hz : (z,c) ∈ caps)
    (v : ℕ → ℕ) (hv : ∀ j < 1024, v j ≤ 1)
    (hp : ∀ j < 1024, v j ≠ 0 → Passed 24 (x+3^s*j) z 1) :
    ∑ j ∈ range 1024, v j ≤ c := by
  obtain ⟨i,a,hi,ha,he⟩ := column x s
  exact (window_count v hv hp he hi).trans (windows_ok h hz ha hi)

end Strata.Term

end A153330Goal3Proof
