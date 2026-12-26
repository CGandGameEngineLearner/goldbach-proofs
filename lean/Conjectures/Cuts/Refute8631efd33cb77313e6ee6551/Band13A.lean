import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band12
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Index
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.LinearCombination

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


/- Upstream section ScoreClass. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.ScoreModel FiveCycle.ScoreSieve FiveCycle.ScoreCrt FiveCycle.ScoreMask

namespace FiveCycle.ScoreClass

variable {F V R : Finset ℕ} {w : ℕ → ℝ} {m q b d : ℕ} {E : ℝ}

set_option maxHeartbeats 650000 in
theorem prime_out (hp : Primes V) (hq : q.Prime) (hn : q ∉ V) :
    q.Coprime (modulus V) :=
  Nat.coprime_prod_right_iff.mpr fun p h =>
    (Nat.coprime_primes hq (hp p h)).mpr (fun he => hn (he.symm ▸ h))

set_option maxHeartbeats 650000 in
theorem tot (hp : Primes V) :
    (modulus V).totient = ∏ p ∈ V, p.totient := by
  induction V using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p V hn ih =>
    have hv : Primes V := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hm : modulus (insert p V) = p * modulus V := Finset.prod_insert hn
    rw [hm,Nat.totient_mul (prime_out hv (hp _ (Finset.mem_insert_self _ _)) hn),
      Finset.prod_insert hn,ih hv]

set_option maxHeartbeats 650000 in
theorem compare (R : Finset ℕ) (hp : Primes V) (hc : m.Coprime (modulus V))
    (hw : ∀ u ∈ F, w u ≠ 0 → u.Coprime m) :
    cost R V * avg F w (m * modulus V) =
      ∑ u ∈ F, w u * ((∏ q ∈ V, mask R u q) / (m.totient:ℝ)) := by
  rw [avg,Finset.sum_filter,Finset.sum_div,Finset.mul_sum,
    Nat.totient_mul hc,Nat.cast_mul,tot hp,Nat.cast_prod]
  refine Finset.sum_congr rfl fun u hu => ?_
  by_cases hn : w u = 0
  · simp [hn]
  have hm := hw u hu hn
  by_cases hv : u.Coprime (modulus V)
  · have hh (q) (hq : q ∈ V) : ¬q ∣ u :=
      (hp q hq).coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mp hv q hq).symm
    rw [if_pos (Nat.coprime_mul_iff_right.mpr ⟨hm,hv⟩),
      show (∏ q ∈ V, mask R u q) = ∏ q ∈ V, scale R q from
        Finset.prod_congr rfl fun q hq => if_neg (hh q hq)]
    simp only [scale,half,
      Finset.prod_div_distrib,cost]
    ring
  have hh : ¬∀ q ∈ V, u.Coprime q := fun hf => hv (Nat.coprime_prod_right_iff.mpr hf)
  push Not at hh
  obtain ⟨q,hq,hnq⟩ := hh
  have hd : q ∣ u := by
    by_contra he
    exact hnq ((hp q hq).coprime_iff_not_dvd.mpr he).symm
  have hz : (∏ q ∈ V, mask R u q) = 0 :=
    Finset.prod_eq_zero hq (if_pos hd)
  rw [hz,if_neg (fun h => hv (Nat.coprime_mul_iff_right.mp h).2)]
  simp

set_option maxHeartbeats 650000 in
theorem difference (R : Finset ℕ) (hp : Primes V) (hs : ∀ q ∈ V, 5 ≤ q)
    (hc : m.Coprime (modulus V)) (hb : b.Coprime m)
    (hw : ∀ u ∈ F, w u ≠ 0 → u.Coprime m) (h : Dist F w (m * modulus V) E) :
    |(∑ u ∈ F, w u * ((if m ∣ u+b then ∏ q ∈ V, -hit R (u+1) q else 0) -
      (∏ q ∈ V, -mask R u q) / (m.totient:ℝ)))| ≤ cost R V * E := by
  have ha := expand R hp hs (Nat.coprime_prod_right_iff.mp hc) hb rfl h
  rw [compare R hp hc hw,side,Finset.sum_filter,← Finset.sum_sub_distrib] at ha
  have hh := mul_le_mul_of_nonneg_left ha (abs_nonneg ((-1:ℝ)^V.card))
  rw [← abs_mul,Finset.mul_sum,abs_pow,abs_neg,abs_one,one_pow,one_mul] at hh
  refine le_trans (le_of_eq (congrArg (fun t : ℝ => |t|) (Finset.sum_congr rfl ?_))) hh
  intro u _
  rw [Finset.prod_neg,Finset.prod_neg]
  split <;> ring

end FiveCycle.ScoreClass
end

/- Upstream section ScoreError. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.ScoreModel FiveCycle.ScoreSieve FiveCycle.ScoreCrt FiveCycle.ScoreMask
open FiveCycle.ScoreClass FiveCycle.ShortJoin FiveCycle.ShortPair FiveCycle.PrimeInput FiveCycle.ScoreMiddle

namespace FiveCycle.ScoreError

variable {F V R S : Finset ℕ} {w : ℕ → ℝ} {M z r Q : ℕ} {E : ℕ → ℝ}

set_option maxHeartbeats 650000 in
def boxes (S : Finset ℕ) (Q : ℕ) := S.powerset.filter fun V => modulus V ≤ Q

set_option maxHeartbeats 650000 in
structure Control (F : Finset ℕ) (w : ℕ → ℝ) (S : Finset ℕ) (Q : ℕ) (E : ℕ → ℝ) : Prop where
  hp : Primes S
  hs : ∀ q ∈ S, 5 ≤ q
  pos : ∀ V ∈ boxes S Q, 0 ≤ E (modulus V)
  dist : ∀ V ∈ boxes S Q, Dist F w (modulus V) (E (modulus V))

set_option maxHeartbeats 650000 in
theorem mem_box : V ∈ boxes S Q ↔ V ⊆ S ∧ modulus V ≤ Q := by
  simp [boxes]

set_option maxHeartbeats 650000 in
noncomputable def budget (S : Finset ℕ) (Q : ℕ) (E : ℕ → ℝ) :=
  ∑ V ∈ boxes S Q, (2:ℝ)^V.card * E (modulus V)

set_option maxHeartbeats 650000 in
noncomputable def due (S : Finset ℕ) (Q : ℕ) (E : ℕ → ℝ) (r : ℕ) :=
  ∑ V ∈ boxes S Q with r ∈ V, E (modulus V)

set_option maxHeartbeats 650000 in
noncomputable def err (F : Finset ℕ) (w : ℕ → ℝ) (R : Finset ℕ) (U : Family) :=
  ∑ u ∈ F, w u * (eval U (hit R (u+1)) - eval U (mask R u))

set_option maxHeartbeats 650000 in
noncomputable def mark (F : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) (U : Family) :=
  ∑ u ∈ F, w u * ((if r ∣ u+2 then eval U (hit ∅ (u+1)) else 0) -
    eval U (strike r u) / (r.totient:ℝ))

set_option maxHeartbeats 650000 in
theorem plain (h : Control F w S Q E) (a : Pack S M z) (hm : M ≤ Q) (R : Finset ℕ) :
    err F w R a.U ≤ budget S Q E := by
  have hh (V) (hv : V ∈ a.U) : V ∈ boxes S Q :=
    mem_box.mpr ⟨a.iu V hv,(a.lu V hv).trans hm⟩
  simp only [err,eval,← Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ V ∈ a.U, (2:ℝ)^V.card * E (modulus V)) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hv => hh _ hv)
      (fun V hv _ => mul_nonneg (by positivity) (h.pos _ hv)))
  refine Finset.sum_le_sum fun V hv => ?_
  have hi := a.iu V hv
  have hp : Primes V := fun q hq => h.hp q (hi hq)
  have he : Dist F w (1 * modulus V) (E (modulus V)) := by
    simpa using h.dist V (hh V hv)
  have hd := difference R hp (fun q hq => h.hs q (hi hq))
    (Nat.coprime_one_left _) (Nat.coprime_one_right 1)
    (fun u _ _ => Nat.coprime_one_right u) he
  have hc : cost R V ≤ (2:ℝ)^V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀ <;> intro q _ <;> unfold half <;> split <;> norm_num
  apply le_trans (le_abs_self _)
  simpa using hd.trans (mul_le_mul_of_nonneg_right hc (h.pos _ (hh V hv)))

set_option maxHeartbeats 650000 in
private theorem term (h : Control F w S Q E) (hr : r ∈ S)
    (hw : ∀ u ∈ F, w u ≠ 0 → u.Coprime r) (hi : V ⊆ S) (hm : r * modulus V ≤ Q) :
    (∑ u ∈ F, w u * ((if r ∣ u+2 then ∏ q ∈ V, -hit ∅ (u+1) q else 0) -
      (∏ q ∈ V, -strike r u q) / (r.totient:ℝ))) ≤
        if r ∉ V then E (modulus (insert r V)) else 0 := by
  have hp := h.hp r hr
  by_cases hn : r ∈ V
  · rw [if_neg (not_not.mpr hn)]
    refine Finset.sum_nonpos fun u _ => ?_
    have he : (∏ q ∈ V, -strike r u q) = 0 := Finset.prod_eq_zero hn (by simp [strike])
    rw [he,zero_div,sub_zero]
    split
    · rename_i hd
      have hh : ¬r ∣ u+1 :=
        fun hx => hp.not_dvd_one ((Nat.dvd_add_right hx).mp hd)
      rw [Finset.prod_eq_zero hn (by simp [hit,hh]),mul_zero]
    rw [mul_zero]
  have hid : modulus (insert r V) = r * modulus V := Finset.prod_insert hn
  have hg : insert r V ∈ boxes S Q :=
    mem_box.mpr ⟨Finset.insert_subset hr hi,hid.le.trans hm⟩
  have hh : Dist F w (r * modulus V) (E (modulus (insert r V))) := by
    rw [← hid]; exact h.dist _ hg
  have hpv : Primes V := fun q hq => h.hp q (hi hq)
  have hc : Nat.Coprime 2 r := (hp.coprime_iff_not_dvd.mpr (fun he => by
    have := Nat.le_of_dvd (by decide : 0 < 2) he
    have := h.hs r hr
    omega)).symm
  have hd := difference ∅ hpv (fun q hq => h.hs q (hi hq)) (prime_out hpv hp hn) hc hw hh
  have he (u) : (∏ q ∈ V, -strike r u q) = ∏ q ∈ V, -mask ∅ u q := by
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [strike,if_neg (show q ≠ r from fun e => hn (e ▸ hq))]
  simp only [he,if_pos hn]
  exact (le_abs_self _).trans (by simpa [cost,half] using hd)

set_option maxHeartbeats 650000 in
theorem marked_sum (h : Control F w S Q E) (a : Pack S M z)
    (hr : r ∈ S) (hm : r*M ≤ Q) (hw : ∀ u ∈ F, w u ≠ 0 → u.Coprime r) :
    mark F w r a.U ≤ due S Q E r := by
  let A := a.U.filter fun V => r ∉ V
  have he (u) : (if r ∣ u+2 then eval a.U (hit ∅ (u+1)) else 0) =
      ∑ V ∈ a.U, if r ∣ u+2 then ∏ q ∈ V, -hit ∅ (u+1) q else 0 := by
    by_cases hh : r ∣ u+2 <;> simp [eval,hh]
  simp only [mark,he]
  simp only [eval,Finset.sum_div,← Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ V ∈ A, E (modulus (insert r V))) ?_ ?_
  · unfold A
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum fun V hv => term h hr hw (a.iu _ hv)
      ((Nat.mul_le_mul_left _ (a.lu V hv)).trans hm)
  have hj : Set.InjOn (insert r) (A : Set (Finset ℕ)) := by
    intro V hv W hw' hh
    simpa [(Finset.mem_filter.mp hv).2,(Finset.mem_filter.mp hw').2]
      using congrArg (fun U : Finset ℕ => U.erase r) hh
  have hs : A.image (insert r) ⊆ (boxes S Q).filter fun V => r ∈ V := by
    intro U hu
    obtain ⟨V,hv,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hv,hn⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨mem_box.mpr
      ⟨Finset.insert_subset hr (a.iu V hv),?_⟩,Finset.mem_insert_self _ _⟩
    rw [modulus,Finset.prod_insert hn]
    exact (Nat.mul_le_mul_left _ (a.lu V hv)).trans hm
  rw [← Finset.sum_image (f := fun V => E (modulus V)) hj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun V hv _ => h.pos _ (Finset.mem_filter.mp hv).1)

end FiveCycle.ScoreError
end

/- Upstream section ScoreResidual. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.ScoreModel FiveCycle.ScoreSieve FiveCycle.ScoreCrt FiveCycle.ScoreMask
open FiveCycle.ScoreClass FiveCycle.ShortJoin FiveCycle.ShortPair FiveCycle.PrimeInput FiveCycle.ScoreMiddle
open FiveCycle.ScoreError FiveCycle.ScoreEstimate

namespace FiveCycle.ScoreResidual

variable {F V R S : Finset ℕ} {w : ℕ → ℝ} {M z r Q T Z B X K H : ℕ} {E : ℕ → ℝ}

set_option maxHeartbeats 650000 in
theorem charge (hp : Primes V) (hv : modulus V ≤ Q) (ht : 3 ≤ T) (hb : 1 < B) (Z : ℕ) :
    (∑ r ∈ mid T Z with r ∈ V, toll T B r) ≤ Real.log Q / Real.log B := by
  have hh (r) (hr : r ∈ V) : 0 < (r:ℝ) := Nat.cast_pos.mpr (hp r hr).pos
  have hm : 0 < (modulus V:ℝ) := by
    rw [modulus,Nat.cast_prod]; exact Finset.prod_pos hh
  have hs : Real.log (modulus V) ≤ Real.log Q :=
    Real.log_le_log hm (Nat.cast_le.mpr hv)
  rw [modulus,Nat.cast_prod,Real.log_prod (fun r hr => (hh r hr).ne')] at hs
  unfold toll
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ hs)
    (Real.log_nonneg (by exact_mod_cast hb.le))
  refine le_trans (Finset.sum_le_sum (g := fun r : ℕ => Real.log (r:ℝ)) fun _ _ =>
    sub_le_self _ (Real.log_nonneg (x := (T:ℝ)) (by exact_mod_cast (show 1 ≤ T by omega)))) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hr => (Finset.mem_filter.mp hr).2)
    (fun r hr _ => Real.log_nonneg (by exact_mod_cast (hp r hr).pos))

set_option maxHeartbeats 650000 in
theorem combined (h : Control F w S Q E) (hq : 1 ≤ Q) (ht : 3 ≤ T) (hb : 1 < B) (Z : ℕ) :
    (∑ r ∈ mid T Z, toll T B r * due S Q E r) ≤ Real.log Q / Real.log B * budget S Q E := by
  simp only [due,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm,budget,Finset.mul_sum]
  refine Finset.sum_le_sum fun V hv => ?_
  have hi := mem_box.mp hv
  have hp : Primes V := fun q hq => h.hp q (hi.1 hq)
  have hc := mul_le_mul_of_nonneg_right (charge hp hi.2 ht hb Z) (h.pos _ hv)
  refine le_trans (le_trans (le_of_eq ?_) hc) (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (h.pos _ hv) (one_le_pow₀ (by norm_num)))
    (div_nonneg (Real.log_nonneg (by exact_mod_cast hq))
      (Real.log_nonneg (by exact_mod_cast hb.le))))
  rw [Finset.sum_mul,Finset.sum_filter]
  exact Finset.sum_congr rfl fun r _ => by split <;> simp

variable (b : ScoreRaw.Source X T Z B H K S R) (a : Pack S M z)

set_option maxHeartbeats 650000 in
theorem identity :
    residual b a = 2^K * err b.F b.w R a.U +
      ∑ r ∈ mid T Z, toll T B r * mark b.F b.w r a.U := by
  simp only [mark,err,Finset.mul_sum]
  rw [Finset.sum_comm (s := mid T Z),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hi : medium T Z (u+1) = (mid T Z).filter fun r => r ∣ u+2 := by
    ext r
    rw [ScoreMiddle.mem b.ht,mid,Finset.mem_filter,Finset.mem_filter,mem_low]
    exact ⟨fun ⟨p,t,z,d⟩ => ⟨⟨⟨p,b.ht.trans t.le,z⟩,t⟩,d⟩,
      fun ⟨⟨⟨p,_,z⟩,t⟩,d⟩ => ⟨p,t,z,d⟩⟩
  rw [score,predicted,ScoreMiddle.total,hi,Finset.sum_filter,Finset.mul_sum]
  rw [show ∀ x y v s t : ℝ, x * (y+v-(s+t)) = x*y-x*s + x*(v-t) by intros; ring,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  · ring
  exact Finset.sum_congr rfl fun r _ => by split <;> ring

set_option maxHeartbeats 650000 in
theorem upper (h : Control b.F b.w S Q E) (hq : 1 ≤ Q) (hl : Z*M ≤ Q)
    (hs : mid T Z ⊆ S) :
    residual b a ≤ (2^K + Real.log Q / Real.log B) * budget S Q E := by
  rw [identity,add_mul]
  have hm : M ≤ Q := (Nat.le_mul_of_pos_left M (by have := b.ht; have := b.hz; omega :
    0 < Z)).trans hl
  refine add_le_add (mul_le_mul_of_nonneg_left (plain h a hm R) (by positivity))
    (le_trans ?_ (combined h hq b.ht b.hb Z))
  refine Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ (toll_pos b.ht b.hb r hr)
  obtain ⟨hlow,ht⟩ := Finset.mem_filter.mp hr
  have hp := mem_low.mp hlow
  refine marked_sum h a (hs hr) ((Nat.mul_le_mul_right M hp.2.2).trans hl) ?_
  intro u hu hn
  exact (hp.1.coprime_iff_not_dvd.mpr fun hd =>
    ht.not_ge (b.smooth u hu (lt_of_le_of_ne (b.pos _ hu) (Ne.symm hn)) r hp.1 hd)).symm

end FiveCycle.ScoreResidual
end

/- Upstream section ScoreInverse. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.ShortLogMoment

namespace FiveCycle.ScoreInverse

variable {S : Finset ℕ} {y : ℕ}

set_option maxHeartbeats 650000 in
noncomputable def euler (S : Finset ℕ) := ∏ p ∈ S, (1 - 1/(p:ℝ))
set_option maxHeartbeats 650000 in
noncomputable def top (y : ℕ) := 4 * (1 + 48 * Real.log y)

set_option maxHeartbeats 650000 in
theorem pos (hp : Primes S) : 0 < euler S :=
  Finset.prod_pos fun p h => sub_pos.mpr (by
    have hh : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
    rw [div_lt_iff₀ (by linarith),one_mul]
    exact hh)

set_option maxHeartbeats 650000 in
theorem square (hp : Primes S) (hs : ∀ p ∈ S, p ≤ y) :
    (1:ℝ)/2 ≤ mass S * euler S := by
  let f (i : ℕ) := 1 - 1/((i:ℝ)+2)^2
  have hh (n : ℕ) : (∏ i ∈ Finset.range n, f i) =
      ((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.prod_range_succ,ih]
      unfold f
      push_cast
      field_simp
      ring
  have hg (p) (h : p ∈ S) : 2 ≤ p := (hp p h).two_le
  have he : mass S * euler S = ∏ i ∈ S.image (fun p => p-2), f i := by
    rw [mass,euler,← Finset.prod_mul_distrib,Finset.prod_image]
    · refine Finset.prod_congr rfl fun p h => ?_
      unfold f
      rw [Nat.cast_sub (hg p h),Nat.cast_ofNat,sub_add_cancel]
      ring
    intro p h q k hq
    have := hg p h
    have := hg q k
    dsimp at hq
    omega
  have hi : S.image (fun p => p-2) ⊆ Finset.range y := by
    intro i h
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_range.mpr (by have := hg p hp'; have := hs p hp'; omega)
  rw [he]
  refine le_trans (b := ∏ i ∈ Finset.range y, f i) ?_
    (Finset.prod_le_prod_of_subset_of_le_one₀ hi ?_ (fun _ _ _ => sub_le_self _ (by positivity)))
  · rw [hh,le_div_iff₀ (by positivity)]
    linarith
  intro i _
  unfold f
  rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]
  exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])

set_option maxHeartbeats 650000 in
theorem lower (hy : 1 < y) (hp : Primes S) (hs : ∀ p ∈ S, p ≤ y) :
    1 ≤ top y * euler S := by
  have hh := mul_le_mul_of_nonneg_right (ShortTruncate.mertens hy hp hs) (pos hp).le
  have he := square hp hs
  unfold top
  linarith only [hh,he]

end FiveCycle.ScoreInverse
end

/- Upstream section ScoreEuler. -/
section
open scoped BigOperators

namespace FiveCycle.ScoreEuler

private def supported (y : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter (fun n => n.primeFactors ⊆ S)

private noncomputable def inv (n : ℕ) : ℝ := 1 / (n : ℝ)

private noncomputable def mass (y : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ n ∈ supported y S, inv n

private theorem multiples (y : ℕ) (S : Finset ℕ) (p : ℕ) :
    (∑ n ∈ (supported y S).filter (fun n => p ∣ n), inv n) ≤ inv p * mass y S := by
  let V := (supported y S).filter (fun n => p ∣ n)
  have he (n : ℕ) (hn : n ∈ V) : p * (n/p) = n :=
    Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  have hsub : V.image (fun n => n/p) ⊆ supported y S := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hI, hs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
    have hpos : 0 < n/p := by
      by_contra! hzero
      have h := he n hn
      rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at h
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hpos, (Nat.div_le_self _ _).trans hhi⟩, ?_⟩
    exact (Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Finset.mem_filter.mp hn).2)
      (by omega)).trans hs
  have hinj : Set.InjOn (fun n => n/p) (V : Set ℕ) := by
    intro m hm n hn h
    exact (he m hm).symm.trans ((congrArg (p * ·) h).trans (he n hn))
  rw [mass, Finset.mul_sum]
  refine Eq.trans_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun _ _ _ => by unfold inv; positivity)
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro n hn
  unfold inv
  rw [div_mul_div_comm, one_mul, ← Nat.cast_mul, he n hn]

private theorem step (y p : ℕ) (S : Finset ℕ) :
    (1 - inv p) * mass y (insert p S) ≤ mass y S := by
  have hsplit : (supported y (insert p S)).filter (fun n => ¬ p ∣ n) =
      (supported y S).filter (fun n => ¬ p ∣ n) := by
    ext n
    simp only [supported, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hI, hs⟩, hn⟩
      refine ⟨⟨hI, ?_⟩, hn⟩
      intro q hq
      rcases Finset.mem_insert.mp (hs hq) with rfl | hqS
      · exact (hn (Nat.mem_primeFactors.mp hq).2.1).elim
      · exact hqS
    · rintro ⟨⟨hI, hs⟩, hn⟩
      exact ⟨⟨hI, hs.trans (Finset.subset_insert p S)⟩, hn⟩
  have hp0 (q : ℕ) : 0 ≤ inv q := by unfold inv; positivity
  have hle :
      (∑ n ∈ (supported y (insert p S)).filter (fun n => ¬ p ∣ n), inv n) ≤ mass y S := by
    rw [hsplit, mass]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun q _ _ => hp0 q)
  have hsum := Finset.sum_filter_add_sum_filter_not (supported y (insert p S)) (fun n => p ∣ n) inv
  have hmul := multiples y (insert p S) p
  change _ + _ = mass y (insert p S) at hsum
  rw [sub_mul, one_mul]
  linarith only [hmul, hle, hsum]

private theorem factor_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ 1 - inv p := by
  unfold inv
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp.pos), one_mul]
  exact_mod_cast hp.one_le

private theorem prod_mass (y : ℕ) (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, (1 - inv p)) * mass y S ≤ 1 := by
  induction S using Finset.induction_on with
  | empty =>
    have hsub : supported y ∅ ⊆ {1} := by
      intro n hn
      obtain ⟨hI, hs⟩ := Finset.mem_filter.mp hn
      have hpos := (Finset.mem_Icc.mp hI).1
      have he := Nat.primeFactors_eq_empty.mp (Finset.subset_empty.mp hs)
      exact Finset.mem_singleton.mpr (he.resolve_left (by omega))
    rw [Finset.prod_empty, one_mul, mass]
    calc
      _ ≤ ∑ n ∈ ({1} : Finset ℕ), inv n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by unfold inv; positivity)
      _ = _ := by simp [inv]
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS, mul_comm (1 - inv p), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (step y p S)
      (Finset.prod_nonneg fun q hq => factor_nonneg (hp q (Finset.mem_insert_of_mem hq)))).trans
        (ih fun q hq => hp q (Finset.mem_insert_of_mem hq))

theorem bound (y : ℕ) :
    (∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, (1 - 1/(p : ℝ))) *
      Real.log ((y : ℝ) + 1) ≤ 1 := by
  let S := (Finset.Icc 1 y).filter Nat.Prime
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime := (Finset.mem_filter.mp hp).2
  have hfull : supported y S = Finset.Icc 1 y := by
    ext n
    refine Finset.mem_filter.trans ⟨fun h => h.1, fun hn => ⟨hn, ?_⟩⟩
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpos : 0 < n := (Finset.mem_Icc.mp hn).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hpp.one_le, (Nat.le_of_dvd hpos hd).trans (Finset.mem_Icc.mp hn).2⟩, hpp⟩
  have hsum : mass y S = (harmonic y : ℝ) := by
    rw [mass, hfull, harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [inv, Rat.cast_inv, Rat.cast_natCast, one_div]
  have hlog : Real.log ((y : ℝ) + 1) ≤ mass y S := by
    rw [hsum]
    simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic y
  have hprod : 0 ≤ ∏ p ∈ S, (1 - inv p) :=
    Finset.prod_nonneg fun p hp => factor_nonneg (hS p hp)
  exact (mul_le_mul_of_nonneg_left hlog hprod).trans (prod_mass y S hS)

end FiveCycle.ScoreEuler
end

/- Upstream section ScoreRate. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.ShortPair FiveCycle.ScoreModel

namespace FiveCycle.ScoreRate

set_option maxHeartbeats 600000 in
private theorem scale_empty {q : ℕ} (hp : q.Prime) :
    scale ∅ q = 1 / ((q : ℝ) - 1) := by
  simp [scale, Nat.totient_prime hp, Nat.cast_sub hp.one_le]

set_option maxHeartbeats 600000 in
private theorem marked_sq {x : ℝ} (hx : 5 ≤ x) :
    (1 - (3/2)/(x-1))^2 ≤ (1 - 1/(x-1))^2 * (1 - 1/x) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  calc
    _ = (x * (x-5/2)^2) / ((x-1)^2 * x) := by
      field_simp [hx0.ne', hx1.ne']
      ring
    _ ≤ ((x-2)^2 * (x-1)) / ((x-1)^2 * x) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hd : (x-2)^2 * (x-1) - x * (x-5/2)^2 = (7/4)*x - 4 := by ring
      linarith
    _ = _ := by
      field_simp [hx0.ne', hx1.ne']
      ring

set_option maxHeartbeats 600000 in
private theorem loss_nonneg {q : ℕ} (hq : 5 ≤ q) :
    0 ≤ 1 - 1 / (q : ℝ) := by
  have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have h : 1 / (q : ℝ) ≤ 1 / 1 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact sub_nonneg.mpr (h.trans_eq (by norm_num))

set_option maxHeartbeats 600000 in
theorem discount_subset {S R R' : Finset ℕ} (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q)
    (hR' : R' ⊆ R ∩ S) :
    model S (scale R) ≤ model S (scale ∅) * Real.sqrt (∏ q ∈ R', (1 - 1/(q : ℝ))) := by
  have hR'S : R' ⊆ S := fun q hq => (Finset.mem_inter.mp (hR' hq)).2
  have hR'R : R' ⊆ R := fun q hq => (Finset.mem_inter.mp (hR' hq)).1
  have hmodel (A : Finset ℕ) : 0 ≤ model S (scale A) :=
    Finset.prod_nonneg fun q hq => sub_nonneg.mpr
      ((point A (hp q hq) (hS q hq)).2.1.trans (by norm_num))
  have hloss : 0 ≤ ∏ q ∈ R', (1 - 1 / (q : ℝ)) :=
    Finset.prod_nonneg fun q hq => loss_nonneg (hS q (hR'S hq))
  have hfilter : S.filter (fun q => q ∈ R') = R' := by
    ext q
    exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hR'S h, h⟩⟩
  have hprod :
      (model S (scale R))^2 ≤ (model S (scale ∅))^2 * ∏ q ∈ R', (1 - 1/(q : ℝ)) := by
    rw [model, model, ← Finset.prod_pow, ← Finset.prod_pow, ← hfilter,
      Finset.prod_filter, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun q _ => sq_nonneg _)
    intro q hq
    have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hS q hq
    have hqp := hp q hq
    rw [scale_empty hqp]
    by_cases hqR' : q ∈ R'
    · simpa only [if_pos hqR', scale, if_pos (hR'R hqR'), Nat.totient_prime hqp,
        Nat.cast_sub hqp.one_le, Nat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using
        marked_sq hq'
    · rw [if_neg hqR', mul_one]
      have hscale : 1 / ((q : ℝ) - 1) ≤ scale R q := by
        rw [← scale_empty hqp]
        simp only [scale, Finset.notMem_empty, if_false, add_zero]
        exact div_le_div_of_nonneg_right (by split <;> norm_num) (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (sub_nonneg.mpr
        ((point R hqp (hS q hq)).2.1.trans (by norm_num))) (sub_le_sub_left hscale 1) _
  apply (sq_le_sq₀ (hmodel R) (mul_nonneg (hmodel ∅) (Real.sqrt_nonneg _))).mp
  rwa [mul_pow, Real.sq_sqrt hloss]

set_option maxHeartbeats 600000 in
theorem discount {S R : Finset ℕ} (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (hR : R ⊆ S) :
    model S (scale R) ≤ model S (scale ∅) * Real.sqrt (∏ q ∈ R, (1 - 1/(q : ℝ))) :=
  discount_subset hp hS (fun _ hq => Finset.mem_inter.mpr ⟨hq, hR hq⟩)

set_option maxHeartbeats 600000 in
theorem base {S : Finset ℕ} (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) :
    model S (scale ∅) ≤ ∏ q ∈ S, (1 - 1/(q : ℝ)) := by
  unfold model
  apply Finset.prod_le_prod₀
  · intro q hq
    exact sub_nonneg.mpr ((point ∅ (hp q hq) (hS q hq)).2.1.trans (by norm_num))
  · intro q hq
    have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hS q hq
    rw [scale_empty (hp q hq)]
    apply sub_le_sub_left
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

end FiveCycle.ScoreRate
end

/- Upstream section ScoreToll. -/
section
open scoped BigOperators Classical
open ArithmeticFunction

namespace FiveCycle.ScoreToll

set_option maxHeartbeats 600000 in
private theorem mid_data {T Z r : ℕ} (hr : r ∈ PrimeInput.mid T Z) :
    r.Prime ∧ T < r ∧ r ≤ Z := by
  obtain ⟨hl, hT⟩ := Finset.mem_filter.mp hr
  obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hl
  exact ⟨hp, hT, (Finset.mem_Icc.mp hI).2⟩

set_option maxHeartbeats 600000 in
theorem bound {T Z B j : ℕ} (ht : 3 ≤ T) (hb : 1 < B) (hz : Z ≤ 2^j) :
    (∑ r ∈ PrimeInput.mid T Z, ScoreMiddle.toll T B r / ((r : ℝ) - 2)) ≤
      96 * (j : ℝ) / Real.log B := by
  have hB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast hb)
  have hT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega))
  have hs : (∑ r ∈ PrimeInput.mid T Z, vonMangoldt r / (r : ℝ)) ≤ 12 * (j : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 1 (2^j)) ?_ ?_)
      (PoolDyadic.first j)
    · intro r hr
      have h := mid_data hr
      exact Finset.mem_Icc.mpr ⟨h.1.one_le, h.2.2.trans hz⟩
    · intro r _ _
      exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ r ∈ PrimeInput.mid T Z, 2 * (vonMangoldt r / (r : ℝ)) / Real.log B := by
      apply Finset.sum_le_sum
      intro r hr
      have h := mid_data hr
      have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by have := h.2.1; omega)
      have hr2 : 0 < (r : ℝ) - 2 := by linarith
      have hr0 : 0 < (r : ℝ) := by linarith
      have hinv : 1 / ((r : ℝ) - 2) ≤ 2 / (r : ℝ) := by
        apply (div_le_div_iff₀ hr2 hr0).2
        linarith
      rw [ScoreMiddle.toll, show (Real.log r - Real.log T) / Real.log B / ((r : ℝ) - 2) =
        (Real.log r - Real.log T) / ((r : ℝ) - 2) / Real.log B by ring,
        vonMangoldt_apply_prime h.1]
      apply div_le_div_of_nonneg_right _ hB.le
      calc
        _ ≤ Real.log r / ((r : ℝ) - 2) :=
          div_le_div_of_nonneg_right (sub_le_self _ hT) hr2.le
        _ = Real.log r * (1 / ((r : ℝ) - 2)) := by ring
        _ ≤ Real.log r * (2 / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (Real.log_nonneg (by linarith))
        _ = _ := by ring
    _ = (2 * ∑ r ∈ PrimeInput.mid T Z, vonMangoldt r / (r : ℝ)) / Real.log B := by
      rw [Finset.mul_sum, Finset.sum_div]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hB.le
      have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
      linarith

end FiveCycle.ScoreToll
end

/- Upstream section ScoreBand. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.ScoreModel FiveCycle.ShortPair FiveCycle.ScoreInverse FiveCycle.PrimeInput
open FiveCycle.ScoreEstimate

namespace FiveCycle.ScoreBand

variable {T Y Z z B j K : ℕ} {S R : Finset ℕ}

set_option maxHeartbeats 650000 in
def init (y : ℕ) := (Finset.Icc 1 y).filter Nat.Prime

set_option maxHeartbeats 650000 in
theorem mem_init {p : ℕ} : p ∈ init Y ↔ p.Prime ∧ p ≤ Y := by
  simp only [init,Finset.mem_filter,Finset.mem_Icc]
  exact ⟨fun ⟨⟨_,h⟩,hp⟩ => ⟨hp,h⟩,fun ⟨hp,h⟩ => ⟨⟨hp.pos,h⟩,hp⟩⟩

set_option maxHeartbeats 650000 in
theorem band {p : ℕ} (ht : 3 ≤ T) : p ∈ mid T Y ↔ p.Prime ∧ T < p ∧ p ≤ Y := by
  simp only [mid,Finset.mem_filter,mem_low]
  exact ⟨fun ⟨⟨h,_,l⟩,k⟩ => ⟨h,k,l⟩,fun ⟨h,k,l⟩ => ⟨⟨h,ht.trans k.le,l⟩,k⟩⟩

set_option maxHeartbeats 650000 in
theorem start (z : ℕ) : Primes (mid 3 z) ∧ ∀ q ∈ mid 3 z, 5 ≤ q := by
  refine ⟨fun _ h => ((band le_rfl).mp h).1,?_⟩
  intro q hq
  obtain ⟨hp,hl,_⟩ := (band le_rfl).mp hq
  have hh : q ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  omega

set_option maxHeartbeats 650000 in
theorem times (ht : 3 ≤ T) (hy : T ≤ Y) :
    euler (init T) * euler (mid T Y) = euler (init Y) := by
  have he : init Y = init T ∪ mid T Y := by
    ext p
    rw [Finset.mem_union,mem_init,mem_init,band ht]
    constructor
    · rintro ⟨hp,hp'⟩
      rcases le_or_gt p T with h|h
      · exact Or.inl ⟨hp,h⟩
      exact Or.inr ⟨hp,h,hp'⟩
    rintro (⟨hp,h⟩|⟨hp,_,h⟩)
    · exact ⟨hp,h.trans hy⟩
    exact ⟨hp,h⟩
  have hd : Disjoint (init T) (mid T Y) := Finset.disjoint_left.mpr
    fun _ h h' => ((band ht).mp h').2.1.not_ge (mem_init.mp h).2
  rw [he,euler,euler,euler,Finset.prod_union hd]

set_option maxHeartbeats 650000 in
theorem price_band (ht : 3 ≤ T) (hy : T ≤ Y) :
    euler (mid T Y) ≤ top T / Real.log ((Y:ℝ)+1) := by
  have hp : Primes (init T) := fun _ h => (mem_init.mp h).1
  have hh := lower (by omega : 1 < T) hp (fun _ h => (mem_init.mp h).2)
  have he : Primes (mid T Y) := fun _ h => ((band ht).mp h).1
  have hk : 0 < (Y:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := Real.log_pos (by linarith : 1 < (Y:ℝ)+1)
  have hx : 0 ≤ top T := by
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega) : (1:ℝ) ≤ T)
    unfold top
    positivity
  have hm : euler (init Y) * Real.log ((Y:ℝ)+1) ≤ 1 := ScoreEuler.bound Y
  rw [le_div_iff₀ hl]
  refine (le_mul_of_one_le_left (mul_nonneg (pos he).le hl.le) hh).trans ?_
  rw [mul_assoc,← mul_assoc (euler _),times ht hy]
  exact mul_le_of_le_one_right hx hm

set_option maxHeartbeats 650000 in
noncomputable def fee (T Y z B K j : ℕ) :=
  top 3 / Real.log ((z:ℝ)+1) *
    (2^K * Real.sqrt (top T / Real.log ((Y:ℝ)+1)) + 96*(j:ℝ)/Real.log B)

set_option maxHeartbeats 650000 in
theorem bound (ht : 3 ≤ T) (hy : T ≤ Y) (hz : Y ≤ Z) (hs : Z ≤ z)
    (hb : 1 < B) (hj : Z ≤ 2^j) (K : ℕ) :
    rate T Z B K (mid 3 z) (mid T Y) ≤ fee T Y z B K j := by
  obtain ⟨hp,hq⟩ := start z
  have hi : mid T Y ⊆ mid 3 z := by
    intro q h
    obtain ⟨h,lo,up⟩ := (band ht).mp h
    exact (band le_rfl).mpr ⟨h,ht.trans_lt lo,up.trans (hz.trans hs)⟩
  have hn : 0 ≤ model (mid 3 z) (scale ∅) :=
    Finset.prod_nonneg fun q h => sub_nonneg.mpr
      ((point ∅ (hp q h) (hq q h)).2.1.trans (by norm_num))
  have hl := (ScoreRate.base hp hq).trans (price_band (T := 3) le_rfl
    (ht.trans (hy.trans (hz.trans hs))))
  have hu := (ScoreRate.discount hp hq hi).trans (mul_le_mul hl
    (Real.sqrt_le_sqrt (price_band ht hy)) (Real.sqrt_nonneg _) (hn.trans hl))
  have hd : 0 ≤ 96 * (j:ℝ) / Real.log B :=
    div_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hb.le))
  rw [rate,fee,mul_add,mul_left_comm _ ((2:ℝ)^K)]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
    ((mul_le_mul_of_nonneg_left (ScoreToll.bound ht hb hj) hn).trans
      (mul_le_mul_of_nonneg_right hl hd))

end FiveCycle.ScoreBand
end

/- Upstream section ScoreCertificate. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.ScoreModel FiveCycle.ScoreSieve FiveCycle.ScoreCrt FiveCycle.ScoreMask
open FiveCycle.ScoreClass FiveCycle.ShortJoin FiveCycle.ShortPair FiveCycle.PrimeInput FiveCycle.ScoreMiddle
open FiveCycle.ScoreError FiveCycle.ScoreEstimate

namespace FiveCycle.ScoreCertificate

variable {X T Y Z z B H K j Q : ℕ} {S R : Finset ℕ} {E : ℕ → ℝ}

set_option maxHeartbeats 650000 in
set_option maxRecDepth 20000 in
theorem bulk_pos (b : ScoreRaw.Source X T Z B H K S R) : 0 ≤ bulk b := by
  refine Finset.sum_nonneg fun u hu => mul_nonneg (b.pos u hu) ?_
  exact Finset.prod_nonneg fun q _ => by unfold factor; split <;> positivity

set_option maxHeartbeats 650000 in
set_option maxRecDepth 20000 in
theorem fee_pos (T : ℕ) (hb : 1 < B) (Y z K j : ℕ) :
    0 ≤ ScoreBand.fee T Y z B K j := by
  have hh := Real.log_nonneg (by exact_mod_cast hb.le : (1:ℝ) ≤ B)
  have hz := Real.log_nonneg (show (1:ℝ) ≤ (z:ℝ)+1 by
    linarith [Nat.cast_nonneg (α := ℝ) z])
  have hg := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
  unfold ScoreBand.fee ScoreInverse.top
  push_cast
  positivity

set_option maxHeartbeats 650000 in
set_option maxRecDepth 20000 in
set_option maxRecDepth 4096 in
theorem supply (b : ScoreRaw.Source X T Z B H K (mid 3 z) (mid T Y))
    (hy : T ≤ Y) (hz : Y ≤ Z) (hs : Z ≤ z) (hj : Z ≤ 2^j)
    (h : Control b.F b.w (mid 3 z) Q E) (hl : Z*z^440 ≤ Q)
    (hv : 0 < b.V) {N : ℝ} (hc :
      (2^K + Real.log Q / Real.log B) * budget (mid 3 z) Q E +
      2 * bulk b * ScoreBand.fee T Y z B K j + N*b.V ≤ ScoreRaw.lower b) :
    ∃ c : CleanSupply.Raw X T Z B H, N ≤ (c.I.card:ℝ) := by
  have ht := b.ht
  have h0 : 1 ≤ z := by omega
  have hq : 1 ≤ Q := le_trans (by
    exact Nat.mul_pos (by omega) (pow_pos h0 _)) hl
  have hi : mid T Z ⊆ mid 3 z := by
    intro q h'
    obtain ⟨hp,lo,up⟩ := (ScoreBand.band ht).mp h'
    exact (ScoreBand.band le_rfl).mpr ⟨hp,ht.trans_lt lo,up.trans hs⟩
  obtain ⟨a,ha,hu⟩ := ScoreMask.uniform b.hp h.hs h0
    (fun q hq => ((ScoreBand.band le_rfl).mp hq).2.2) 218 ⟨109,rfl⟩ (mid T Y)
  have he := SieveMain.fee_le (by decide : 217 ≤ 218)
  have hd : bulk b / (1 - ShortTail.fee 218) ≤ 2 * bulk b := by
    rw [div_le_iff₀ (by linarith only [he])]
    nlinarith only [mul_le_mul_of_nonneg_right he (bulk_pos b)]
  refine ⟨ScoreRaw.raw b ha,ScoreEstimate.size b h.hs ha hu (by linarith only [he]) hi hv ?_⟩
  refine le_trans (add_le_add (add_le_add
    (ScoreResidual.upper b a h hq hl hi) ?_) le_rfl) hc
  exact (mul_le_mul_of_nonneg_left (ScoreBand.bound ht hy hz hs b.hb hj K)
    (div_nonneg (bulk_pos b) (by linarith only [he]))).trans
    (mul_le_mul_of_nonneg_right hd (fee_pos T b.hb Y z K j))

end FiveCycle.ScoreCertificate
end

/- Upstream section BoxWeight. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt

namespace FiveCycle.BoxWeight

set_option maxHeartbeats 650000 in
abbrev Slots (A : Finset ℕ) (k : ℕ) := Fin k → ↥A
set_option maxHeartbeats 650000 in
def base {A : Finset ℕ} {k : ℕ} (a : Slots A k) : ℕ := ∏ i, (a i).val
set_option maxHeartbeats 650000 in
def reps (A : Finset ℕ) (k u : ℕ) := Finset.univ.filter fun a : Slots A k => base a ∣ u
set_option maxHeartbeats 650000 in
noncomputable def weight (A : Finset ℕ) (k u : ℕ) := ((reps A k u).card:ℝ)
set_option maxHeartbeats 650000 in
noncomputable def mass (A : Finset ℕ) (k : ℕ) := ∑ a : Slots A k, 1/(base a:ℝ)

variable {A : Finset ℕ} {k T x L u C : ℕ}

set_option maxHeartbeats 650000 in
theorem formula (A : Finset ℕ) (k u : ℕ) :
    weight A k u = ∑ a : Slots A k, if base a ∣ u then (1:ℝ) else 0 := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

set_option maxHeartbeats 650000 in
theorem power (A : Finset ℕ) (k : ℕ) :
    mass A k = (∑ p ∈ A, 1/(p:ℝ))^k := by
  have he := Fintype.prod_sum (fun (_ : Fin k) (p : ↥A) => 1/(p.val:ℝ))
  have hs : (∑ p : ↥A, 1/(p.val:ℝ)) = ∑ p ∈ A, 1/(p:ℝ) :=
    Finset.sum_attach A (fun p => 1/(p:ℝ))
  simp only [hs,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  rw [he,mass]
  exact Finset.sum_congr rfl fun a _ => by simp [base]

set_option maxHeartbeats 650000 in
theorem support (hp : Primes A) (hl : ∀ q ∈ A, L ≤ q) (ht : ∀ q ∈ A, q ≤ T)
    (hx : x ≤ L^k*T) (hu : 1 ≤ u) (hu' : u ≤ x) (hw : 0 < weight A k u)
    (r : ℕ) (hr : r.Prime) (hd : r ∣ u) : r ≤ T := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hw)
  obtain ⟨v,hv⟩ := (Finset.mem_filter.mp ha).2
  rw [hv] at hd
  rcases hr.dvd_mul.mp hd with h|h
  · obtain ⟨i,_,hi⟩ := (hr.prime.dvd_finsetProd_iff (fun i => (a i).val)).mp h
    exact (Nat.le_of_dvd (hp _ (a i).property).pos hi).trans (ht _ (a i).property)
  have he : L^k ≤ base a := by
    simpa [base] using (Finset.prod_le_prod' (s := Finset.univ) (f := fun _ : Fin k => L)
      (g := fun i => (a i).val) fun i _ => hl _ (a i).property)
  have hv' : 0 < v := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hv; omega
  have hb : 0 < base a := Finset.prod_pos fun i _ => (hp _ (a i).property).pos
  exact (Nat.le_of_dvd hv' h).trans (Nat.le_of_mul_le_mul_left
    (hv.ge.trans (hu'.trans (hx.trans (Nat.mul_le_mul_right T he)))) hb)

set_option maxHeartbeats 650000 in
theorem cap (hp : Primes A) (hl : ∀ q ∈ A, L ≤ q) (hl' : 1 < L)
    (hx : x < L^(C+1)) (hu : 1 ≤ u) (hu' : u ≤ x) (k : ℕ) :
    weight A k u ≤ ((C:ℝ)^k) := by
  let V := A ∩ u.primeFactors
  have hh : V.card ≤ C := by
    have hm : L^V.card ≤ modulus V := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod' fun p h => hl p (Finset.mem_inter.mp h).1
    have hd : modulus V ∣ u :=
      (Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right).trans
        (Nat.prod_primeFactors_dvd u)
    by_contra! he
    exact (not_le_of_gt hx) ((Nat.pow_le_pow_right (by omega : 0 < L) he).trans
      (hm.trans ((Nat.le_of_dvd hu hd).trans hu')))
  have hi (a : ↥(reps A k u)) (i : Fin k) : (a.val i).val ∈ V := by
    have hd : base a.val ∣ u := (Finset.mem_filter.mp a.property).2
    exact Finset.mem_inter.mpr ⟨(a.val i).property,Nat.mem_primeFactors.mpr
      ⟨hp _ (a.val i).property,(Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hd,by omega⟩⟩
  let f (a : ↥(reps A k u)) : Slots V k := fun i => ⟨(a.val i).val,hi a i⟩
  have hf : Function.Injective f := by
    intro a b he
    exact Subtype.ext (funext fun i => Subtype.ext (congrArg (fun v : ↥V => v.val) (congrFun he i)))
  have hb := Fintype.card_le_of_injective f hf
  simp only [Slots,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hb
  unfold weight
  exact_mod_cast hb.trans (Nat.pow_le_pow_left hh k)

end FiveCycle.BoxWeight
end

/- Upstream section BoxMass. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.BoxWeight

namespace FiveCycle.BoxMass

set_option maxHeartbeats 650000 in
def band (L U : ℕ) := (Finset.Ioc L U).filter Nat.Prime
set_option maxHeartbeats 650000 in
noncomputable def lower (k t : ℕ) := (1 / (4*(t:ℝ)))^k

set_option maxHeartbeats 650000 in
theorem blocks : ∃ T₀ : ℕ, ∀ L n : ℕ, T₀ ≤ L →
    (n:ℝ)*(Real.log 2/4) ≤ ∑ p ∈ band L (8^n*L), Real.log p / (p:ℝ) := by
  obtain ⟨T₀,hT⟩ := SieveChebyshev.block
  refine ⟨T₀,?_⟩
  intro L n hL
  induction n with
  | zero => simp [band]
  | succ n ih =>
    have hh : L ≤ 8^n*L := Nat.le_mul_of_pos_left L (by positivity)
    have hu := add_le_add ih (hT _ (hL.trans hh))
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ',mul_assoc]
    simp only [band,Finset.sum_filter] at hu ⊢
    rw [Finset.sum_Ioc_consecutive _ hh (by omega)] at hu
    exact hu

set_option maxHeartbeats 650000 in
theorem positive {k t : ℕ} (ht : 0 < t) : 0 < lower k t := by unfold lower; positivity

set_option maxHeartbeats 650000 in
theorem mass_lower : ∃ T₀ : ℕ, ∀ L n t k : ℕ, T₀ ≤ L → 0 < n → 0 < t →
    8^n*L ≤ 2^(n*t) → lower k t ≤ mass (band L (2^(n*t))) k := by
  obtain ⟨T₀,hT⟩ := blocks
  refine ⟨T₀,?_⟩
  intro L n t k hL hn ht he
  have hh := hT L n hL
  rw [power,lower]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hg (p) (h : p ∈ band L (8^n*L)) :
      Real.log p / (p:ℝ) ≤ ((n:ℝ)*t * Real.log 2) * (1/(p:ℝ)) := by
    obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp h
    have hu := Real.log_le_log (Nat.cast_pos.mpr hp'.pos)
      (Nat.cast_le.mpr ((Finset.mem_Ioc.mp hi).2.trans he))
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_mul] at hu
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)
  have hi := hh.trans (Finset.sum_le_sum hg)
  rw [← Finset.mul_sum] at hi
  have hs : band L (8^n*L) ⊆ band L (2^(n*t)) :=
    fun _ h => Finset.mem_filter.mpr ⟨Finset.Ioc_subset_Ioc le_rfl he (Finset.mem_filter.mp h).1,
      (Finset.mem_filter.mp h).2⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) hi)
    (by positivity : 0 < (n:ℝ)*t * Real.log 2)
  field_simp

end FiveCycle.BoxMass
end

/- Upstream section BoxRange. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.BoxWeight FiveCycle.PrimeInput FiveCycle.NeighbourFullNeighbours

namespace FiveCycle.BoxRange

set_option maxHeartbeats 650000 in
structure Data (x T Y Z z B H K : ℕ) where
  A : Finset ℕ
  k : ℕ
  C : ℕ
  L : ℕ
  hp : Primes A
  lo : ∀ q ∈ A, L ≤ q
  hi : ∀ q ∈ A, q ≤ T
  hl : 1 < L
  cap : x < L^(C+1)
  hc : 0 < C
  hx : x ≤ L^k*T
  ht : 3 ≤ T
  hy : T ≤ Y
  hz : Y ≤ Z
  hs : Z ≤ z
  hb : 1 < B
  hk : x+1 ≤ H*T^K
  room : 13 ≤ x/2
  small : z ≤ x/2

set_option maxHeartbeats 650000 in
noncomputable def primes (x : ℕ) :=
  (Finset.Ioc (x/2) x).filter fun i => i.Prime ∧ Residues i

variable {x T Y Z z B H K : ℕ}

set_option maxHeartbeats 650000 in
theorem mem {i : ℕ} : i ∈ primes x ↔ x/2 < i ∧ i ≤ x ∧ i.Prime ∧ Residues i := by
  simp only [primes,Finset.mem_filter,Finset.mem_Ioc,and_assoc]

variable (b : Data x T Y Z z B H K)

set_option maxHeartbeats 650000 in
noncomputable def source : ScoreRaw.Source (x+1) T Z B H K (mid 3 z) (mid T Y) where
  I := primes x
  F := Finset.Icc 1 x
  w := weight b.A b.k
  V := (b.C:ℝ)^b.k
  ht := b.ht
  hz := b.hy.trans b.hz
  hx := b.hs.trans (b.small.trans (by omega))
  hb := b.hb
  hk := b.hk
  prime _ hi := (mem.mp hi).2.2.1
  signs _ hi := ⟨b.room.trans_lt (mem.mp hi).1,(mem.mp hi).2.2.2⟩
  interval i hi := by
    obtain ⟨lo,up,_⟩ := mem.mp hi
    omega
  small i hi _ hq := (((ScoreBand.band le_rfl).mp hq).2.2.trans b.small).trans_lt (mem.mp hi).1
  hp := (ScoreBand.start z).1
  hr := by
    intro q hq
    obtain ⟨hp,lo,up⟩ := (ScoreBand.band b.ht).mp hq
    exact (ScoreBand.band b.ht).mpr ⟨hp,lo,up.trans b.hz⟩
  pred i hi := by
    obtain ⟨lo,up,_⟩ := mem.mp hi
    have := b.room
    exact Finset.mem_Icc.mpr (by omega)
  pos _ _ := Nat.cast_nonneg _
  cap _ hu := BoxWeight.cap b.hp b.lo b.hl b.cap (Finset.mem_Icc.mp hu).1
    (Finset.mem_Icc.mp hu).2 _
  smooth _ hu := BoxWeight.support b.hp b.lo b.hi b.hx (Finset.mem_Icc.mp hu).1
    (Finset.mem_Icc.mp hu).2

set_option maxHeartbeats 650000 in
theorem positive : 0 < (source b).V := pow_pos (Nat.cast_pos.mpr b.hc) _

end FiveCycle.BoxRange
end

/- Upstream section ScoreFree. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt

namespace FiveCycle.ScoreFree

set_option maxHeartbeats 600000 in
private theorem multiples (Y d : ℕ) (hd : 0 < d) :
    (((Finset.Icc 1 Y).filter (fun v => d ∣ v)).card : ℝ) ≤ (Y : ℝ) / d := by
  have hc : ((Finset.Icc 1 Y).filter (fun v => d ∣ v)).card ≤ Y / d := by
    calc
      _ ≤ (Finset.Icc 1 (Y / d)).card := by
        apply Finset.card_le_card_of_injOn (fun v => v / d)
        · intro v hv
          obtain ⟨hI, hvd⟩ := Finset.mem_filter.mp hv
          obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hI
          exact Finset.mem_Icc.mpr
            ⟨Nat.div_pos (Nat.le_of_dvd hl hvd) hd, Nat.div_le_div_right hh⟩
        · intro v hv w hw he
          simpa only [Nat.div_mul_cancel (Finset.mem_filter.mp hv).2,
            Nat.div_mul_cancel (Finset.mem_filter.mp hw).2] using
            congrArg (fun t => t * d) he
      _ = _ := by simp
  refine (Nat.cast_le.mpr hc).trans ?_
  apply (le_div_iff₀ (Nat.cast_pos.mpr hd)).2
  exact_mod_cast Nat.div_mul_le_self Y d

set_option maxHeartbeats 600000 in
private theorem modulus_dvd {V : Finset ℕ} (hp : Primes V) {v : ℕ}
    (hv : ∀ q ∈ V, q ∣ v) : modulus V ∣ v := by
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro p hP q hQ hn
    exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hp p hP) (hp q hQ)).mpr hn)
  · intro q hQ
    exact Int.natCast_dvd_natCast.mpr (hv q hQ)

set_option maxHeartbeats 600000 in
private noncomputable def piece (v q : ℕ) : ℝ :=
  if q ∣ v then 6 / (q : ℝ) else 0

set_option maxHeartbeats 600000 in
private theorem piece_prod {V : Finset ℕ} (hp : Primes V) (v : ℕ) :
    (∏ q ∈ V, piece v q) = if modulus V ∣ v then ∏ q ∈ V, 6 / (q : ℝ) else 0 := by
  by_cases hv : modulus V ∣ v
  · rw [if_pos hv]
    apply Finset.prod_congr rfl
    intro q hq
    have hqd : q ∣ v := (Finset.dvd_prod_of_mem id hq).trans hv
    simp [piece, hqd]
  · rw [if_neg hv]
    have hn : ∃ q ∈ V, ¬ q ∣ v := by
      by_contra! h
      exact hv (modulus_dvd hp h)
    obtain ⟨q, hq, hn⟩ := hn
    exact Finset.prod_eq_zero hq (by simp [piece, hn])

set_option maxHeartbeats 600000 in
private theorem subset_sum {V : Finset ℕ} (hp : Primes V) (Y : ℕ) :
    (∑ v ∈ Finset.Icc 1 Y, ∏ q ∈ V, piece v q) ≤
      (Y : ℝ) * ∏ q ∈ V, 6 / (q : ℝ)^2 := by
  have hpos : 0 < modulus V := Finset.prod_pos fun q hq => (hp q hq).pos
  have hweight : 0 ≤ ∏ q ∈ V, 6 / (q : ℝ) := Finset.prod_nonneg fun _ _ => by positivity
  calc
    _ = (((Finset.Icc 1 Y).filter (fun v => modulus V ∣ v)).card : ℝ) *
        ∏ q ∈ V, 6 / (q : ℝ) := by
      simp_rw [piece_prod hp]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Y : ℝ) / (modulus V : ℝ)) * ∏ q ∈ V, 6 / (q : ℝ) :=
      mul_le_mul_of_nonneg_right (multiples Y (modulus V) hpos) hweight
    _ = (Y : ℝ) * ((∏ q ∈ V, 6 / (q : ℝ)) / (modulus V : ℝ)) := by ring
    _ = _ := by
      congr 1
      rw [Nat.cast_prod, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun q _ => by ring

set_option maxHeartbeats 600000 in
private theorem reciprocal_sum (n : ℕ) :
    (∑ q ∈ Finset.Ioc 1 (n+1), (1 : ℝ) / (q : ℝ)^2) ≤ 1 - 1 / (↑(n+1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (show 1 ≤ n+1 by omega)]
    let x := (↑(n+1 : ℕ) : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hx' : 0 < x+1 := by positivity
    have hstep : 1 / (x+1)^2 ≤ 1 / x - 1 / (x+1) := by
      calc
        _ ≤ 1 / (x*(x+1)) := by
          apply one_div_le_one_div_of_le (mul_pos hx hx')
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (by linarith) hx'.le
        _ = _ := by
          field_simp
          ring
    change (∑ q ∈ Finset.Ioc 1 (n+1), (1 : ℝ)/(q : ℝ)^2) ≤ 1 - 1 / x at ih
    rw [show (↑(n+1+1 : ℕ) : ℝ) = x+1 by simp [x]]
    linarith only [ih, hstep]

set_option maxHeartbeats 600000 in
private theorem euler {S : Finset ℕ} (hp : Primes S) :
    (∏ q ∈ S, (1 + 6 / (q : ℝ)^2)) ≤ Real.exp 6 := by
  let n := S.sup id
  have hsub : S ⊆ Finset.Ioc 1 (n+1) :=
    fun q hq => Finset.mem_Ioc.mpr
      ⟨(hp q hq).one_lt, (Finset.le_sup (f := id) hq).trans (Nat.le_succ n)⟩
  have hs : (∑ q ∈ S, 1 / (q : ℝ)^2) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      ((reciprocal_sum n).trans (sub_le_self _ (by positivity)))
  refine (Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)).trans ?_
  apply Real.exp_le_exp.mpr
  rw [show (∑ q ∈ S, 6 / (q : ℝ)^2) = 6 * ∑ q ∈ S, 1 / (q : ℝ)^2 by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring]
  linarith

set_option maxHeartbeats 600000 in
theorem bound {S : Finset ℕ} (hp : Primes S) (Y : ℕ) :
    (∑ v ∈ Finset.Icc 1 Y, ScoreModel.price S v) ≤ (Y : ℝ) * Real.exp 6 := by
  have hexpand (v : ℕ) : ScoreModel.price S v = ∑ V ∈ S.powerset, ∏ q ∈ V, piece v q := by
    calc
      _ = ∏ q ∈ S, (1 + piece v q) := by
        exact Finset.prod_congr rfl fun q _ => by
          unfold ScoreModel.factor piece
          split_ifs <;> simp
      _ = _ := Finset.prod_one_add S
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ V ∈ S.powerset, (Y : ℝ) * ∏ q ∈ V, 6 / (q : ℝ)^2 :=
      Finset.sum_le_sum fun V hV => subset_sum (fun q hq => hp q (Finset.mem_powerset.mp hV hq)) Y
    _ = (Y : ℝ) * ∏ q ∈ S, (1 + 6 / (q : ℝ)^2) := by
      rw [Finset.prod_one_add, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (euler hp) (Nat.cast_nonneg _)

end FiveCycle.ScoreFree
end

/- Upstream section BoxBulk. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.BoxWeight FiveCycle.ScoreModel

namespace FiveCycle.BoxBulk

variable {S A : Finset ℕ} {u v L k x : ℕ}

set_option maxHeartbeats 650000 in
theorem one (S : Finset ℕ) (u : ℕ) : 1 ≤ price S u :=
  Finset.one_le_prod₀ fun _ _ => by unfold factor; split <;> simp; positivity

set_option maxHeartbeats 650000 in
theorem submul (hp : Primes S) (u v : ℕ) :
    price S (u*v) ≤ price S u * price S v := by
  rw [price,price,price,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun p _ => by unfold factor; split <;> positivity) fun p h => ?_
  have hi (n) : 1 ≤ factor n p := by unfold factor; split <;> simp; positivity
  by_cases hd : p ∣ u*v
  · rcases (hp p h).dvd_mul.mp hd with ha|ha
    · refine le_trans (le_of_eq ?_) (le_mul_of_one_le_right (zero_le_one.trans (hi u)) (hi v))
      simp [factor,ha,hd]
    refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left (zero_le_one.trans (hi v)) (hi u))
    simp [factor,ha,hd]
  rw [factor,if_neg hd]
  exact one_le_mul_of_one_le_of_one_le (hi u) (hi v)

set_option maxHeartbeats 650000 in
theorem single (hp : Primes S) {p : ℕ} (hq : p.Prime) :
    price S p ≤ 1 + 6/(p:ℝ) := by
  by_cases h : p ∈ S
  · rw [price,Finset.prod_eq_single_of_mem p h]
    · simp [factor]
    intro q hq' hn
    simp [factor,show ¬ q ∣ p from fun hd => hn ((Nat.prime_dvd_prime_iff_eq (hp q hq') hq).mp hd)]
  have he : price S p = 1 := Finset.prod_eq_one fun q hh => if_neg
    (fun hd => h (((Nat.prime_dvd_prime_iff_eq (hp q hh) hq).mp hd) ▸ hh))
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

set_option maxHeartbeats 650000 in
theorem tuple (hp : Primes S) (ha : Primes A) (hl : ∀ q ∈ A, L ≤ q)
    (hL : 0 < L) (hk : 6*k ≤ L) (a : Slots A k) : price S (base a) ≤ Real.exp 1 := by
  let c := Real.exp (6/(L:ℝ))
  have hi (V : Finset (Fin k)) : price S (∏ i ∈ V, (a i).val) ≤ c^V.card := by
    induction V using Finset.induction_on with
    | empty =>
      have he : price S 1 = 1 :=
        Finset.prod_eq_one fun p h => if_neg (hp p h).not_dvd_one
      simp [he]
    | @insert i V hn ih =>
      rw [Finset.prod_insert hn,Finset.card_insert_of_notMem hn,pow_succ']
      refine (submul hp _ _).trans (mul_le_mul ?_ ih (zero_le_one.trans (one _ _))
        (Real.exp_pos _).le)
      refine (single hp (ha _ (a i).property)).trans ?_
      rw [add_comm]
      exact (add_le_add (div_le_div_of_nonneg_left (by norm_num)
        (Nat.cast_pos.mpr hL) (Nat.cast_le.mpr (hl _ (a i).property))) le_rfl).trans
          (Real.add_one_le_exp _)
  refine (hi Finset.univ).trans ?_
  rw [Finset.card_univ,Fintype.card_fin]
  unfold c
  rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hL),
    one_mul,mul_comm]
  exact_mod_cast hk

set_option maxHeartbeats 650000 in
theorem multiples {α : Type*} [AddCommMonoid α] {d : ℕ} (hd : 0 < d)
    (x : ℕ) (g : ℕ → α) :
    (∑ u ∈ Finset.Icc 1 x with d ∣ u, g u) =
      ∑ v ∈ Finset.Icc 1 (x/d), g (d*v) := by
  have he : ((Finset.Icc 1 x).filter fun u => d ∣ u) =
      (Finset.Icc 1 (x/d)).image (fun v => d*v) := by
    ext u
    rw [Finset.mem_filter,Finset.mem_Icc,Finset.mem_image]
    constructor
    · rintro ⟨⟨hl,hh⟩,⟨v,rfl⟩⟩
      refine ⟨v,Finset.mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hd).mpr
        (by rwa [Nat.mul_comm])⟩,rfl⟩
      by_contra! h
      rw [show v = 0 by omega,mul_zero] at hl
      omega
    rintro ⟨v,hv,rfl⟩
    obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hv
    exact ⟨⟨Nat.mul_pos hd hl,by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hh⟩,
      dvd_mul_right _ _⟩
  rw [he,Finset.sum_image]
  exact fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left hd hh

set_option maxHeartbeats 650000 in
theorem total (hp : Primes S) (ha : Primes A) (hl : ∀ q ∈ A, L ≤ q)
    (hL : 0 < L) (hk : 6*k ≤ L) (x : ℕ) :
    (∑ u ∈ Finset.Icc 1 x, weight A k u * price S u) ≤
      Real.exp 7 * x * mass A k := by
  simp only [formula,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm,mass,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hd : 0 < base a := Finset.prod_pos fun i _ => (ha _ (a i).property).pos
  rw [← Finset.sum_filter,multiples hd]
  refine le_trans (b := ∑ v ∈ Finset.Icc 1 (x/base a), Real.exp 1 * price S v)
    (Finset.sum_le_sum fun v _ => (submul hp _ _).trans
      (mul_le_mul_of_nonneg_right (tuple hp ha hl hL hk a) (zero_le_one.trans (one _ _)))) ?_
  rw [← Finset.mul_sum]
  have hb : (↑(x/base a : ℕ):ℝ) ≤ (x:ℝ)/(base a:ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]
    exact_mod_cast Nat.div_mul_le_self x (base a)
  refine (mul_le_mul_of_nonneg_left ((ScoreFree.bound hp _).trans
    (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq ?_
  rw [show (7:ℝ) = 1+6 by norm_num,Real.exp_add]
  ring

end FiveCycle.BoxBulk
end

/- Upstream section BoxCount. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.BoxWeight FiveCycle.BoxRange FiveCycle.PrimeInput FiveCycle.ScoreError

namespace FiveCycle.BoxCount

variable {x T Y Z z B H K : ℕ} (b : Data x T Y Z z B H K)

set_option maxHeartbeats 650000 in
noncomputable def lower := ∑ p ∈ primes x, weight b.A b.k (p-1)
set_option maxHeartbeats 650000 in
noncomputable def bulk := Real.exp 7 * x * mass b.A b.k

set_option maxHeartbeats 650000 in
theorem upper (hk : 6*b.k ≤ b.L) :
    ScoreEstimate.bulk (source b) ≤ bulk b :=
  BoxBulk.total (ScoreBand.start z).1 b.hp b.lo (by have := b.hl; omega) hk x

set_option maxHeartbeats 650000 in
theorem supply {Q j : ℕ} {E : ℕ → ℝ} (hk : 6*b.k ≤ b.L) (hj : Z ≤ 2^j)
    (h : Control (Finset.Icc 1 x) (weight b.A b.k) (mid 3 z) Q E) (hl : Z*z^440 ≤ Q)
    {N : ℝ} (hc :
      (2^K + Real.log Q / Real.log B) * budget (mid 3 z) Q E +
      2 * bulk b * ScoreBand.fee T Y z B K j + N*(b.C:ℝ)^b.k ≤ lower b) :
    ∃ c : CleanSupply.Raw (x+1) T Z B H, N ≤ (c.I.card:ℝ) := by
  refine ScoreCertificate.supply (source b) b.hy b.hz b.hs hj h hl (positive b) ?_
  exact le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (upper b hk) (by norm_num))
      (ScoreCertificate.fee_pos T b.hb Y z K j))) le_rfl) hc

end FiveCycle.BoxCount
end

/- Upstream section BoxPrice. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.ScoreError

namespace FiveCycle.BoxPrice

set_option maxHeartbeats 650000 in
noncomputable def fee (a : ℕ) (V : Finset ℕ) := ∏ p ∈ V, (a:ℝ)/p
set_option maxHeartbeats 650000 in
noncomputable def C := (4:ℝ)^16
set_option maxHeartbeats 650000 in
noncomputable def top (z : ℕ) := 2 * (1 + 48 * Real.log z)

variable {S V : Finset ℕ} {a z f : ℕ}

set_option maxHeartbeats 650000 in
theorem pos (a : ℕ) (V : Finset ℕ) : 0 ≤ fee a V :=
  Finset.prod_nonneg fun _ _ => by positivity

set_option maxHeartbeats 650000 in
theorem shift (V : Finset ℕ) : fee 4 V * (2:ℝ)^V.card = fee 8 V := by
  rw [fee,fee,← Finset.prod_const,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by push_cast; ring

set_option maxHeartbeats 650000 in
theorem total (hp : Primes S) (hz : 1 < z) (hs : ∀ p ∈ S, p ≤ z) (a : ℕ) :
    (∑ V ∈ S.powerset, fee a V) ≤ top z ^ a := by
  simp only [fee,← Finset.prod_one_add]
  refine le_trans ?_ (pow_le_pow_left₀ (ShortLogMoment.pos S)
    (ShortTruncate.mertens hz hp hs) a)
  rw [ShortLogMoment.mass,← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p _ => ?_
  simpa only [← mul_div_assoc,mul_one] using
    (one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(p:ℝ) by
      exact (by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)) a)

set_option maxHeartbeats 650000 in
theorem weight (hp : Primes V) :
    (2:ℝ)^V.card / (modulus V).totient ≤ fee 4 V := by
  rw [ScoreClass.tot hp,Nat.cast_prod,← Finset.prod_const,← Finset.prod_div_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p h => ?_
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
  rw [Nat.totient_prime (hp p h),Nat.cast_sub (hp p h).pos,Nat.cast_one,Nat.cast_ofNat,
    div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

set_option maxHeartbeats 650000 in
theorem root (hp : Primes V) :
    fee 4 V ≤ C / Real.sqrt (modulus V) := by
  have hm : 0 < modulus V := Finset.prod_pos fun p h => (hp p h).pos
  have he : (V.filter fun p => p < 16).card ≤ 16 := by
    refine le_trans (Finset.card_le_card (t := Finset.range 16) ?_) (Finset.card_range _).le
    exact fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) he)
  rw [← Finset.prod_const,Finset.prod_filter,fee,modulus,Nat.cast_prod,
    Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _),← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p h => ?_
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast (hp p h).one_le
  have h0 : (0:ℝ) < p := by linarith
  have hh : 1 ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt h1
  rw [Nat.cast_ofNat,div_mul_eq_mul_div,div_le_iff₀ h0]
  have hs := Real.sq_sqrt h0.le
  split
  · nlinarith
  rename_i h
  have h4 : 4 ≤ Real.sqrt p := (Real.le_sqrt (by norm_num) h0.le).mpr
    (by norm_num; exact_mod_cast (le_of_not_gt h))
  nlinarith

end FiveCycle.BoxPrice
end
