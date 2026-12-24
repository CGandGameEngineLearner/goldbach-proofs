import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part012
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
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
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

/- Adapted from BPSW.ScoreClass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreModel BPSW.ScoreSieve BPSW.ScoreCrt BPSW.ScoreMask

namespace BPSW.ScoreClass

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

end BPSW.ScoreClass
end

/- Adapted from BPSW.ScoreError in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreModel BPSW.ScoreSieve BPSW.ScoreCrt BPSW.ScoreMask
open BPSW.ScoreClass BPSW.ShortJoin BPSW.ShortPair BPSW.PrimeInput BPSW.ScoreMiddle

namespace BPSW.ScoreError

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

end BPSW.ScoreError
end

/- Adapted from BPSW.ScoreResidual in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreModel BPSW.ScoreSieve BPSW.ScoreCrt BPSW.ScoreMask
open BPSW.ScoreClass BPSW.ShortJoin BPSW.ShortPair BPSW.PrimeInput BPSW.ScoreMiddle
open BPSW.ScoreError BPSW.ScoreEstimate

namespace BPSW.ScoreResidual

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

end BPSW.ScoreResidual
end

/- Adapted from BPSW.ScoreInverse in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ShortLogMoment

namespace BPSW.ScoreInverse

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

end BPSW.ScoreInverse
end

/- Adapted from BPSW.ScoreEuler in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.ScoreEuler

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

end BPSW.ScoreEuler
end

/- Adapted from BPSW.ScoreRate in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ShortPair BPSW.ScoreModel

namespace BPSW.ScoreRate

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

end BPSW.ScoreRate
end

/- Adapted from BPSW.ScoreToll in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open ArithmeticFunction

namespace BPSW.ScoreToll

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

end BPSW.ScoreToll
end

/- Adapted from BPSW.ScoreBand in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreModel BPSW.ShortPair BPSW.ScoreInverse BPSW.PrimeInput
open BPSW.ScoreEstimate

namespace BPSW.ScoreBand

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

end BPSW.ScoreBand
end

/- Adapted from BPSW.ScoreCertificate in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreModel BPSW.ScoreSieve BPSW.ScoreCrt BPSW.ScoreMask
open BPSW.ScoreClass BPSW.ShortJoin BPSW.ShortPair BPSW.PrimeInput BPSW.ScoreMiddle
open BPSW.ScoreError BPSW.ScoreEstimate

namespace BPSW.ScoreCertificate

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

end BPSW.ScoreCertificate
end

/- Adapted from BPSW.BoxWeight in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.BoxWeight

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

end BPSW.BoxWeight
end

/- Adapted from BPSW.BoxMass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.BoxWeight

namespace BPSW.BoxMass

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

end BPSW.BoxMass
end

/- Adapted from BPSW.BoxRange in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.BoxWeight BPSW.PrimeInput BPSW.NegFifteenFullNeighbours

namespace BPSW.BoxRange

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

end BPSW.BoxRange
end

/- Adapted from BPSW.ScoreFree in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.ScoreFree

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

end BPSW.ScoreFree
end

/- Adapted from BPSW.BoxBulk in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.BoxWeight BPSW.ScoreModel

namespace BPSW.BoxBulk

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

end BPSW.BoxBulk
end

/- Adapted from BPSW.BoxCount in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.BoxWeight BPSW.BoxRange BPSW.PrimeInput BPSW.ScoreError

namespace BPSW.BoxCount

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

end BPSW.BoxCount
end

/- Adapted from BPSW.BoxPrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreError

namespace BPSW.BoxPrice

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

end BPSW.BoxPrice
end

/- Adapted from BPSW.ScoreFourier in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveFourier BPSW.SievePrimitive

namespace BPSW.ScoreFourier

set_option maxHeartbeats 600000 in
theorem reduce (F : Finset ℕ) (w : ℕ → ℝ) {d : ℕ} (i : Packet) (hf : i.1 ∣ d) :
    SievePrimitive.sum (F.filter fun u => u.Coprime d) w i =
      SievePrimitive.sum (F.filter fun u => u.Coprime (d/i.1)) w i := by
  simp only [SievePrimitive.sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  have hc : u.Coprime d ↔ u.Coprime (d/i.1) ∧ u.Coprime i.1 := by
    rw [← Nat.coprime_mul_iff_right, Nat.div_mul_cancel hf]
  by_cases hu : u.Coprime i.1
  · by_cases hv : u.Coprime (d / i.1)
    · rw [if_pos (hc.mpr ⟨hv, hu⟩), if_pos hv]
    · rw [if_neg (fun h => hv (hc.mp h).1), if_neg hv]
  · have hz := i.2.map_nonunit (fun h => hu ((ZMod.isUnit_iff_coprime u i.1).mp h))
    simp [hc, hu, hz]

set_option maxHeartbeats 600000 in
theorem dist (F : Finset ℕ) (w : ℕ → ℝ) {d : ℕ} (hd : 0 < d) (P : Finset Packet)
    (hp : ∀ i : Packet, 1 < i.1 → i.1 ∣ d → i.2.IsPrimitive → i ∈ P) :
    ScoreCrt.Dist F w d
      ((∑ i ∈ P, ‖SievePrimitive.sum (F.filter fun u => u.Coprime d) w i‖) / (d.totient : ℝ)) := by
  letI : NeZero d := ⟨hd.ne'⟩
  let F' := F.filter fun u => u.Coprime d
  let π := MonoidHom.id (ZMod d)ˣ
  have hπ : Function.Surjective π := fun x => ⟨x, rfl⟩
  let value := fun i : Packet => ‖SievePrimitive.sum F' w i‖
  let C := (Finset.univ : Finset (Dual (ZMod d)ˣ)).erase 1
  have hsub : C.image (key π) ⊆ P := by
    intro i hi
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h₁, h₂, h₃⟩ := valid π hπ χ (Finset.mem_erase.mp hχ).1
    exact hp _ h₁ h₂ h₃
  have hs : (∑ χ ∈ C, value (key π χ)) ≤ ∑ i ∈ P, value i := by
    rw [← Finset.sum_image (injective π hπ).injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
  intro b hb
  let y : (ZMod d)ˣ := -ZMod.unitOfCoprime b hb
  have hy : (y : ZMod d) = -(b : ZMod d) := by simp [y, ZMod.coe_unitOfCoprime]
  let uval (u : ℕ) : (ZMod d)ˣ := if hu : u.Coprime d then ZMod.unitOfCoprime u hu else 1
  have huval (u : ℕ) (hu : u.Coprime d) : (uval u : ZMod d) = u := by
    rw [show uval u = ZMod.unitOfCoprime u hu from dif_pos hu, ZMod.coe_unitOfCoprime]
  have hres (u : ℕ) : d ∣ u+b ↔ (u : ZMod d) = y := by
    rw [hy, ← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  have hmem (u : ℕ) (hu : u.Coprime d) : uval u ∈ ({y} : Finset (ZMod d)ˣ) ↔ d ∣ u+b := by
    rw [Finset.mem_singleton, hres, ← huval u hu, Units.val_inj]
  have hcount :
      count F' w uval {y} = ∑ u ∈ F with d ∣ u+b, w u := by
    simp only [count, F', Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : d ∣ u+b
    · have hcu := (ZMod.isUnit_iff_coprime u d).mp ((hres u).mp h ▸ y.isUnit)
      simp [hcu, (hmem u hcu).mpr h, h]
    · by_cases hcu : u.Coprime d
      · simp [(hmem u hcu).not.mpr h, h]
      · simp [hcu, h]
  have hraw (χ : Dual (ZMod d)ˣ) :
      raw F' w uval χ = SievePrimitive.sum F' w (key π χ) := by
    apply eq_sum π
    intro u hu _
    exact ⟨uval u, huval u (Finset.mem_filter.mp hu).2, rfl⟩
  have hdisc := discrepancy F' w uval {y} (fun χ => value (key π χ))
    (fun _ _ => norm_nonneg _) (fun χ _ _ => by rw [hraw])
  simp only [Finset.card_singleton, Nat.cast_one, one_mul, ZMod.card_units_eq_totient, hcount] at hdisc
  have htot : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  apply (le_div_iff₀ htot).mpr
  rw [← abs_of_nonneg htot.le, ← abs_mul, sub_mul, ScoreCrt.avg,
    div_mul_cancel₀ _ htot.ne', mul_comm (∑ u ∈ F with d ∣ u+b, w u)]
  exact hdisc.trans hs

end BPSW.ScoreFourier
end

/- Adapted from BPSW.SieveMoment in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ComplexConjugate
open BPSW.MasterDiagonal

namespace BPSW.SieveMoment

variable {α ι : Type*} [Fintype ι]

private theorem phase (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · exact ⟨0, by simp, by simp [h]⟩
  refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ h⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

theorem amplify (b : ι → ℕ) (S : Finset α) (f : α → ℕ →* ℂ)
    (t : ι → ℂ) (j : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hlarge : ∀ a ∈ S, H ≤ ‖∑ i, t i * f a (b i)‖) :
    ∃ c : α → ℂ, (∀ a, ‖c a‖ ≤ 1) ∧
      ((S.card : ℝ) * H ^ j) ^ 2 ≤ (∑ i, ‖t i‖ ^ 2) ^ j *
        ∑ u : Fin j → ι, ‖∑ a ∈ S, c a * f a (integerTupleProduct b u)‖ ^ 2 := by
  let z (a : α) := (∑ i, t i * f a (b i)) ^ j
  let w (u : Fin j → ι) := ∏ k, t (u k)
  choose c hc he using fun a => phase (z a)
  refine ⟨c, hc, ?_⟩
  let g (u : Fin j → ι) := ∑ a ∈ S, c a * f a (integerTupleProduct b u)
  have expand (a : α) :
      z a = ∑ u : Fin j → ι, w u * f a (integerTupleProduct b u) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib, w, integerTupleProduct, map_prod] using
      Fintype.prod_sum (fun (_ : Fin j) i => t i * f a (b i))
  have eq : (↑(∑ a ∈ S, ‖z a‖) : ℂ) = ∑ u, w u * g u := by
    rw [Complex.ofReal_sum]
    simp_rw [← he, expand, g, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro a _
    ring
  have h : (S.card : ℝ) * H ^ j ≤ ∑ u, ‖w u‖ * ‖g u‖ := by
    calc
      _ ≤ ∑ a ∈ S, ‖z a‖ := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro a ha
        unfold z
        rw [norm_pow]
        exact pow_le_pow_left₀ hH (hlarge a ha) _
      _ = ‖∑ u, w u * g u‖ := by
        rw [← eq, Complex.norm_real, Real.norm_of_nonneg
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      _ ≤ ∑ u, ‖w u * g u‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul]
  have hweight : (∑ u : Fin j → ι, ‖w u‖ ^ 2) = (∑ i, ‖t i‖ ^ 2) ^ j := by
    calc
      _ = ∑ u : Fin j → ι, ∏ k, ‖t (u k)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro u _
        change ‖∏ k, t (u k)‖ ^ 2 = _
        rw [norm_prod, Finset.prod_pow]
      _ = ∏ _ : Fin j, ∑ i, ‖t i‖ ^ 2 :=
        (Fintype.prod_sum (fun (_ : Fin j) i => ‖t i‖ ^ 2)).symm
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  rw [← hweight]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun u => ‖w u‖) (fun u => ‖g u‖)

theorem count_le (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x)
    (S : Finset α) (f : α → ℕ →* ℂ) (t : ι → ℂ)
    (j : ℕ) {H D : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hlarge : ∀ a ∈ S, H ≤ ‖∑ i, t i * f a (b i)‖)
    (hf : ∀ a ∈ S, ∀ n : ℕ, ‖f a n‖ ≤ 1)
    (hpair : ∀ a ∈ S, ∀ d ∈ S, a ≠ d →
      ‖∑ n ∈ Finset.range (x ^ j + 1), f a n * conj (f d n)‖ ≤ D) :
    (S.card : ℝ) * (H ^ j) ^ 2 ≤
      (∑ i, ‖t i‖ ^ 2) ^ j * j.factorial * (↑(x ^ j + 1 : ℕ) + S.card * D) := by
  obtain ⟨c, hc, h⟩ := amplify b S f t j hH hlarge
  have he := ConductorGram.energy_le S (Finset.range (x ^ j + 1)) (fun a n => f a n)
    c hD (fun a _ => hc a) (fun a ha n _ => hf a ha n) hpair
  rw [Finset.card_range] at he
  have hu := ConductorMoment.tuple_sum_le b hinj hp hx j
    (fun n => ‖∑ a ∈ S, c a * f a n‖ ^ 2) (fun _ => sq_nonneg _)
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst S
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    positivity
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ((S.card : ℝ) * H ^ j) ^ 2 := by ring
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (Nat.cast_nonneg j.factorial)) (by positivity)
    _ = _ := by ring

end BPSW.SieveMoment
end

/- Adapted from BPSW.SieveMask in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveCrt BPSW.SieveFourier BPSW.SievePrimitive BPSW.SieveProject

namespace BPSW.SieveMask

variable {P m j : ℕ} {V : Type} [CommGroup V]

set_option maxHeartbeats 560000 in
def accept (C : Finset (U P)) (a : ℕ) := ∃ x ∈ C, (x : ZMod P) = a

set_option maxHeartbeats 560000 in
noncomputable def masked (C : Finset (U P)) (w : ℕ → ℝ) (a : ℕ) :=
  if accept C a then w a else 0

set_option maxHeartbeats 560000 in
def Cancel (C : Finset (U P)) (except : Packet → Prop) : Prop :=
  ∀ (m : ℕ), P.Coprime m → ∀ i : Packet, except i → ∀ hd : i.1 ∣ P*m,
  ∀ f : U P → U (P*m),
    (∀ x, ZMod.unitsMap (dvd_mul_right P m) (f x) = x⁻¹) →
    (∀ x, ZMod.unitsMap (dvd_mul_left m P) (f x) = 1) →
    (∑ x ∈ C, i.2 (ZMod.unitsMap hd (f x))) = 0

set_option maxHeartbeats 560000 in
theorem unit_iff (C : Finset (U P)) (x : U P) {a : ℕ} (hx : (x : ZMod P) = a) :
    x ∈ C ↔ accept C a := by
  refine ⟨fun h => ⟨x,h,hx⟩,?_⟩
  rintro ⟨y,hy,he⟩
  exact (show y = x from Units.ext (he.trans hx.symm)) ▸ hy

set_option maxHeartbeats 560000 in
theorem killed [NeZero P] [NeZero m] (C : Finset (U P)) (x : V)
    (g : U m →* V) (hc : P.Coprime m) {except : Packet → Prop} (hz : Cancel C except)
    (χ : Dual (U P × V))
    (h : except (key (join (MonoidHom.id (U P)) g) χ)) :
    target (C ×ˢ ({x} : Finset V)) χ = 0 := by
  let π := join (MonoidHom.id (U P)) g
  let i := key π χ
  choose f hf hg using fun y : U P => combine hc y⁻¹ 1
  have hd : i.1 ∣ P*m := (lift π χ).conductor_dvd_level
  have hh := hz m hc i h hd f hf hg
  have he (y : U P) : i.2 (ZMod.unitsMap hd (f y)) =
      χ (Additive.ofMul (y⁻¹, (1:V))) := by
    have hu : π (f y) = (y⁻¹, (1:V)) := Prod.ext (hf y) ((congrArg g (hg y)).trans (map_one g))
    rw [← hu,← unit]
    have hl : DirichletCharacter.changeLevel hd i.2 = lift π χ :=
      (lift π χ).changeLevel_primitiveCharacter
    exact (by rw [← hl]; simp [DirichletCharacter.changeLevel_def])
  simp_rw [he] at hh
  rw [target,Finset.sum_product]
  simp only [Finset.sum_singleton]
  let b := χ (Additive.ofMul ((1:U P),x⁻¹))
  refine Eq.trans ?_ (show (∑ y ∈ C, χ (Additive.ofMul (y⁻¹,(1:V)))) * b = 0 by rw [hh,zero_mul])
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold b
  rw [← AddChar.map_add_eq_mul]
  change χ (Additive.ofMul (y,x)⁻¹) = χ (Additive.ofMul ((y⁻¹,(1:V)) * (1,x⁻¹)))
  simp

end BPSW.SieveMask
end

/- Adapted from BPSW.SieveRealize in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveCrt BPSW.SieveFourier BPSW.SievePrimitive BPSW.SieveProject BPSW.SieveMask

namespace BPSW.SieveRealize

variable {P m j : ℕ} [NeZero P] [NeZero m] {T : Finset ℕ}
    {C : Finset (U P)} {except : Packet → Prop} {w : ℕ → ℝ} {F : ℕ → Prop}

set_option maxHeartbeats 600000 in
theorem project (hc : P.Coprime m) (hz : Cancel C except)
    (ht : ∀ a ∈ T, w a ≠ 0 → 1 < a ∧ a.Coprime (P*m))
    (hf : Class m j F) {δ : ℝ} (hd : (Nat.totient P : ℝ) * j * δ = C.card)
    (v : ℕ → ℝ)
    (hv : ∀ a ∈ T, v a = if F a then masked C w a else 0) :
    Projects T w (P*m) C.card except δ (∑ a ∈ T, v a) := by
  obtain ⟨V,hV,hvV,g,x,hs,rfl,hx⟩ := hf
  let π := join (MonoidHom.id (U P)) g
  let y (a : ℕ) := if h : a.Coprime (P*m) then ZMod.unitOfCoprime a h else (1 : U (P*m))
  have hy (a : ℕ) (h : a.Coprime (P*m)) : (y a : ZMod (P*m)) = a := by
    unfold y
    rw [dif_pos h,ZMod.coe_unitOfCoprime]
  refine ⟨U P × V,inferInstance,inferInstance,π,fun a => π (y a),C ×ˢ {x},
    onto hc Function.surjective_id hs,?_,killed C x g hc hz,?_,?_,?_⟩
  · exact fun a ha ho => ⟨y a,hy a (ht a ha ho).2,rfl⟩
  · simp
  · simpa only [Finset.card_product, Finset.card_singleton,mul_one,Fintype.card_prod,
      Nat.cast_mul, U,ZMod.card_units_eq_totient] using hd
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hv a ha,masked]
  by_cases hw : w a = 0
  · simp [hw]
  obtain ⟨hl,hu⟩ := ht a ha hw
  have he : π (y a) ∈ C ×ˢ ({x} : Finset V) ↔ accept C a ∧ F a := by
    rw [Finset.mem_product, Finset.mem_singleton]
    exact and_congr (unit_iff C _ (reduce (dvd_mul_right P m) _ (hy a hu)))
      (hx a hl _ (reduce (dvd_mul_left m P) _ (hy a hu)))
  simp only [he]
  by_cases h : F a <;> simp [h]

end BPSW.SieveRealize
end

/- Adapted from BPSW.SieveKernel in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical

namespace BPSW.SieveKernel

variable {Q r : ℕ}

theorem square_dvd (hd : r ∣ Q) : r ^ 2 ∣ Q * r := by
  simpa only [pow_two] using (mul_dvd_mul hd (dvd_refl r) : r * r ∣ Q * r)

abbrev reduce (Q r : ℕ) : (ZMod (Q * r))ˣ →* (ZMod Q)ˣ :=
  ZMod.unitsMap (dvd_mul_right Q r)

abbrev reduceSquare (hd : r ∣ Q) : (ZMod (Q * r))ˣ →* (ZMod (r ^ 2))ˣ :=
  ZMod.unitsMap (square_dvd hd)

def joint (hd : r ∣ Q) (H : Subgroup (ZMod Q)ˣ) : Subgroup (ZMod (Q * r))ˣ :=
  H.comap (reduce Q r) ⊓ (reduceSquare hd).ker

private theorem lcm_eq (hd : r ∣ Q) (hs : Squarefree Q) :
    Nat.lcm Q (r ^ 2) = Q * r := by
  obtain ⟨q, hq⟩ := hd
  have hc : r.Coprime q := Nat.coprime_of_squarefree_mul (hq ▸ hs)
  rw [hq, pow_two, Nat.lcm_mul_left, hc.symm.lcm_eq_mul, Nat.mul_assoc]

theorem eq_of_reductions [NeZero Q] (hr : r.Prime) (hd : r ∣ Q) (hs : Squarefree Q)
    {x y : (ZMod (Q * r))ˣ} (hQ : reduce Q r x = reduce Q r y)
    (hr2 : reduceSquare hd x = reduceSquare hd y) : x = y := by
  letI : NeZero (Q * r) := ⟨mul_ne_zero (NeZero.ne Q) hr.ne_zero⟩
  let a := (x : ZMod (Q * r)).val
  let b := (y : ZMod (Q * r)).val
  have ha : (x : ZMod (Q * r)) = a := (ZMod.natCast_zmod_val _).symm
  have hb : (y : ZMod (Q * r)) = b := (ZMod.natCast_zmod_val _).symm
  have hModQ : a ≡ b [MOD Q] := by
    apply (ZMod.natCast_eq_natCast_iff a b Q).mp
    have h := congrArg (fun u : (ZMod Q)ˣ => (u : ZMod Q)) hQ
    simpa only [reduce, ZMod.unitsMap_val, ha, hb, ZMod.cast_natCast (dvd_mul_right Q r)] using h
  have hModSquare : a ≡ b [MOD r ^ 2] := by
    apply (ZMod.natCast_eq_natCast_iff a b (r ^ 2)).mp
    have h := congrArg (fun u : (ZMod (r ^ 2))ˣ => (u : ZMod (r ^ 2))) hr2
    simpa only [reduceSquare, ZMod.unitsMap_val, ha, hb, ZMod.cast_natCast (square_dvd hd)] using h
  apply Units.ext
  rw [ha, hb, ZMod.natCast_eq_natCast_iff, ← lcm_eq hd hs]
  exact Nat.mod_lcm hModQ hModSquare

theorem index_le [NeZero Q] (hr : r.Prime) (hd : r ∣ Q) (hs : Squarefree Q)
    (H : Subgroup (ZMod Q)ˣ) : r * H.index ≤ (joint hd H).index := by
  letI : NeZero (Q * r) := ⟨mul_ne_zero (NeZero.ne Q) hr.ne_zero⟩
  let J := joint hd H
  let f (x : J) : H := ⟨reduce Q r x.val, x.property.1⟩
  have hf : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    have h1 : reduce Q r x.val = reduce Q r y.val := congrArg (fun u : H => u.val) heq
    have hx : reduceSquare hd x.val = 1 := x.property.2
    have hy : reduceSquare hd y.val = 1 := y.property.2
    exact eq_of_reductions hr hd hs h1 (hx.trans hy.symm)
  have hc : Nat.card J ≤ Nat.card H := Nat.card_le_card_of_injective f hf
  have hUnit : Nat.card (ZMod (Q * r))ˣ = r * Nat.card (ZMod Q)ˣ := by
    simp only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    letI : Fact r.Prime := ⟨hr⟩
    rw [Nat.mul_comm Q r, Nat.totient_mul_of_dvd hd]
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := ↥H))
  calc
    Nat.card H * (r * H.index) = r * Nat.card (ZMod Q)ˣ := by rw [← H.card_mul_index]; ac_rfl
    _ = Nat.card (ZMod (Q * r))ˣ := hUnit.symm
    _ = Nat.card J * J.index := J.card_mul_index.symm
    _ ≤ _ := Nat.mul_le_mul_right J.index hc

theorem quotient_eq_iff (hd : r ∣ Q) (H : Subgroup (ZMod Q)ˣ) (x y : (ZMod (Q * r))ˣ) :
    QuotientGroup.mk' (joint hd H) x = QuotientGroup.mk' (joint hd H) y ↔
      QuotientGroup.mk' H (reduce Q r x) = QuotientGroup.mk' H (reduce Q r y) ∧
        reduceSquare hd x = reduceSquare hd y := by
  simp only [QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem]
  change (reduce Q r (x / y) ∈ H ∧ reduceSquare hd (x / y) = 1) ↔ _
  rw [map_div, map_div, div_eq_one]

end BPSW.SieveKernel
end

/- Adapted from BPSW.SieveTarget in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveCrt BPSW.SieveCoset BPSW.SieveKernel

namespace BPSW.SieveTarget

variable {Q r a A : ℕ}

set_option maxHeartbeats 560000 in
noncomputable def center (x : U Q) (A : ℕ) := (-1 : U Q) / x^A

set_option maxHeartbeats 560000 in
theorem meets_iff (H : Subgroup (U Q)) (x u : U Q) (hu : (u : ZMod Q) = a) :
    QuotientGroup.mk' H u = QuotientGroup.mk' H (center x A) ↔ meets a H x A := by
  have hc : center x A / u = (-1 : U Q) / (u * x^A) := by
    simp only [center,div_eq_mul_inv,mul_inv_rev,mul_assoc]
  rw [eq_comm,QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,
    QuotientGroup.eq_iff_div_mem,hc,meets]
  constructor
  · intro h
    refine ⟨_,h,?_⟩
    rw [← hu, ← Units.val_mul, ← mul_assoc, mul_div_cancel, Units.val_neg, Units.val_one, neg_add_cancel]
  · rintro ⟨y,hy,he⟩
    have hh : u * (x ^ A * y) = -1 := by
      apply Units.ext
      rw [Units.val_mul,hu]
      exact eq_neg_of_add_eq_zero_left he
    rw [← hh,← mul_assoc,mul_comm (u * x^A) y,mul_div_cancel_right]
    exact hy

set_option maxHeartbeats 560000 in
theorem card {m : ℕ} [NeZero m] (H : Subgroup (U m)) :
    Fintype.card (U m ⧸ H) = H.index := by
  rw [← Nat.card_eq_fintype_card,Subgroup.index_eq_card]

set_option maxHeartbeats 560000 in
theorem high [NeZero Q] (H : Subgroup (U Q)) (x : U Q) (A : ℕ) :
    Class Q H.index (fun a => meets a H x A) := by
  refine ⟨U Q ⧸ H,inferInstance,inferInstance,QuotientGroup.mk' H,
    QuotientGroup.mk' H (center x A),QuotientGroup.mk'_surjective H,card H,?_⟩
  exact fun _ _ u hu => meets_iff H x u hu

set_option maxHeartbeats 560000 in
theorem square_iff (u : U (r^2)) (hu : (u : ZMod (r^2)) = a) :
    u = -1 ↔ r^2 ∣ a+1 := by
  rw [← Units.val_inj, hu, Units.val_neg, Units.val_one, ← add_eq_zero_iff_eq_neg,
    ← Nat.cast_one (R := ZMod (r^2)), ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

set_option maxHeartbeats 560000 in
theorem lifted [NeZero Q] (hr : r.Prime) (hd : r ∣ Q)
    (H : Subgroup (U Q)) (x : U Q) (A : ℕ) :
    (∀ a : ℕ, 1 < a → a.Coprime (Q*r) → ¬(meets a H x A ∧ r^2 ∣ a+1)) ∨
    Class (Q*r) (joint hd H).index (fun a => meets a H x A ∧ r^2 ∣ a+1) := by
  letI : NeZero (Q*r) := ⟨mul_ne_zero (NeZero.ne Q) hr.ne_zero⟩
  by_cases hh : ∃ a : ℕ, 1 < a ∧ a.Coprime (Q*r) ∧ meets a H x A ∧ r^2 ∣ a+1
  · right
    obtain ⟨a,_,ha,hm,hl⟩ := hh
    let u := ZMod.unitOfCoprime a ha
    have hu : (u : ZMod (Q*r)) = a := ZMod.coe_unitOfCoprime _ _
    have h1 := (meets_iff (A := A) H x (SieveKernel.reduce Q r u)
      (SieveCrt.reduce (dvd_mul_right Q r) u hu)).mpr hm
    have h2 := (square_iff (reduceSquare hd u) (SieveCrt.reduce (square_dvd hd) u hu)).mpr hl
    let J := joint hd H
    refine ⟨U (Q*r) ⧸ J,inferInstance,inferInstance,QuotientGroup.mk' J,
      QuotientGroup.mk' J u,QuotientGroup.mk'_surjective J,card J,?_⟩
    intro b _ v hv
    rw [quotient_eq_iff hd H,h1,h2]
    exact and_congr (meets_iff H x _ (SieveCrt.reduce (dvd_mul_right Q r) v hv))
      (square_iff _ (SieveCrt.reduce (square_dvd hd) v hv))
  · exact Or.inl fun a h1 ha h => hh ⟨a,h1,ha,h⟩

end BPSW.SieveTarget
end

/- Adapted from BPSW.SieveSigns in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.SieveSigns

set_option maxHeartbeats 600000 in
def signs (m : ℕ) : Subgroup (ZMod m)ˣ where
  carrier := {x | x ^ 2 = 1}
  one_mem' := one_pow _
  mul_mem' {x y} hx hy := by
    change x ^ 2 = 1 at hx
    change y ^ 2 = 1 at hy
    change (x * y) ^ 2 = 1
    rw [mul_pow, hx, hy, mul_one]
  inv_mem' {x} hx := by
    change x ^ 2 = 1 at hx
    change x⁻¹ ^ 2 = 1
    rw [inv_pow, hx, inv_one]

set_option maxHeartbeats 600000 in
@[simp] theorem mem_signs {m : ℕ} (x : (ZMod m)ˣ) :
    x ∈ signs m ↔ x ^ 2 = 1 := Iff.rfl

set_option maxHeartbeats 600000 in
private theorem split_iff {W : Finset ℕ} (hW : Primes W) (x : (ZMod (modulus W))ˣ) :
    x ∈ signs (modulus W) ↔ ∀ p : ↥W, split hW x p ∈ signs p.val := by
  simp only [mem_signs]
  constructor
  · intro hx p
    have h := congrFun (congrArg (split hW) hx) p
    rw [map_pow, map_one] at h
    exact h
  · intro h
    apply (split hW).injective
    rw [map_pow, map_one]
    exact funext h

set_option maxHeartbeats 600000 in
private theorem card_signs_prime {p : ℕ} (hp : p.Prime) (h2 : 2 < p) :
    Nat.card (signs p) = 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact (2 < p) := ⟨h2⟩
  let T : Finset (ZMod p)ˣ := {1, -1}
  have e : ↥(signs p) ≃ ↥T := Equiv.subtypeEquivRight fun x => by
    rw [mem_signs]
    change x ^ 2 = 1 ↔ x ∈ ({1, -1} : Finset (ZMod p)ˣ)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      exact Units.eq_or_eq_neg_of_sq_eq_sq x 1 (by simpa only [one_pow] using hx)
    · rintro (rfl | rfl) <;> simp
  have hn : (1 : (ZMod p)ˣ) ≠ -1 := by
    intro he
    exact ZMod.neg_one_ne_one (congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) he.symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp [T, hn]

set_option maxHeartbeats 600000 in
theorem index_mul_g {W : Finset ℕ} (hW : Primes W) (h2 : ∀ p ∈ W, 2 < p) :
    ((signs (modulus W)).index : ℝ) * SieveLoss.g W = 1 := by
  let e : ↥(signs (modulus W)) ≃ (∀ p : ↥W, ↥(signs p.val)) :=
    ((split hW).toEquiv.subtypeEquiv (split_iff hW)).trans Equiv.subtypePiEquivPi
  have hSigns : Nat.card (signs (modulus W)) = ∏ p ∈ W, (2 : ℕ) := by
    rw [Nat.card_congr e, Nat.card_pi]
    calc
      _ = ∏ _ : ↥W, (2 : ℕ) := Finset.prod_congr rfl fun p _ =>
        card_signs_prime (hW p.val p.property) (h2 p.val p.property)
      _ = _ := Finset.prod_coe_sort W (fun _ => 2)
  have hUnits : Nat.card (ZMod (modulus W))ˣ = ∏ p ∈ W, (p - 1) := by
    rw [Nat.card_congr (split hW).toEquiv, Nat.card_pi]
    calc
      _ = ∏ p : ↥W, (p.val - 1) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        letI : NeZero p.val := ⟨(hW p.val p.property).ne_zero⟩
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (hW p.val p.property)]
      _ = _ := Finset.prod_coe_sort W (fun p => p - 1)
  have he := (signs (modulus W)).card_mul_index
  rw [hSigns, hUnits] at he
  have hreal : (∏ p ∈ W, (2 : ℝ)) * ((signs (modulus W)).index : ℝ) =
      ∏ p ∈ W, ((p : ℝ) - 1) := by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) he
    push_cast at hh
    rw [hh]
    exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (hW p hp).one_le, Nat.cast_one]
  have hpos : 0 < ∏ p ∈ W, ((p : ℝ) - 1) := by
    exact Finset.prod_pos fun p hp => sub_pos.mpr (by exact_mod_cast (hW p hp).one_lt)
  change ((signs (modulus W)).index : ℝ) * (∏ p ∈ W, 2 / ((p : ℝ) - 1)) = 1
  rw [Finset.prod_div_distrib, ← mul_div_assoc,
    mul_comm ((signs (modulus W)).index : ℝ), hreal, div_self hpos.ne']

set_option maxHeartbeats 600000 in
theorem quotient_eq_one_iff {W : Finset ℕ} (hW : Primes W) {a : ℕ} (ha : 1 < a)
    (x : (ZMod (modulus W))ˣ) (hx : (x : ZMod (modulus W)) = a) :
    QuotientGroup.mk' (signs (modulus W)) x = 1 ↔ W ⊆ SieveSubtract.hits a := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, split_iff hW]
  have ha2 : 1 < a ^ 2 := one_lt_pow₀ ha (by decide)
  have hOne (p : ↥W) : split hW x p ∈ signs p.val ↔ p.val ∈ SieveSubtract.hits a := by
    rw [mem_signs, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, split_nat hW x a hx]
    rw [SieveSubtract.hits, Nat.mem_primeFactors]
    have hd : p.val ∣ a ^ 2 - 1 ↔ (a : ZMod p.val) ^ 2 = 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha2.le, Nat.cast_pow, Nat.cast_one, sub_eq_zero]
    exact ⟨fun h => ⟨hW p.val p.property, hd.mpr h, (Nat.sub_pos_of_lt ha2).ne'⟩,
      fun h => hd.mp h.2.1⟩
  exact ⟨fun h p hp => (hOne ⟨p,hp⟩).mp (h ⟨p,hp⟩),
    fun h p => (hOne p).mpr (h p.property)⟩

end BPSW.SieveSigns
end

/- Adapted from BPSW.SieveActual in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveProject BPSW.SieveMask
open BPSW.SieveSigns BPSW.SieveLoss BPSW.SieveSubtract BPSW.ShortCount BPSW.SieveScreen

namespace BPSW.SieveActual

variable {P d b A : ℕ} [NeZero P] [NeZero d] {T Q W : Finset ℕ}
    {C : Finset (U P)} {except : Packet → Prop} {w : ℕ → ℝ}

set_option maxHeartbeats 670000 in
noncomputable def scale (C : Finset (U P)) (d j : ℕ) : ℝ :=
  C.card / ((Nat.totient P : ℝ) * (Nat.totient (d^2) * (j:ℝ)))

set_option maxHeartbeats 670000 in
theorem scale_eq (C : Finset (U P)) (d j : ℕ) [NeZero d] (hj : 0 < j) :
    (Nat.totient P : ℝ) * (Nat.totient (d^2) * (j:ℝ)) * scale C d j = C.card := by
  have hp := Nat.totient_pos.mpr (NeZero.pos P)
  have hd := Nat.totient_pos.mpr (pow_pos (NeZero.pos d) 2)
  exact mul_div_cancel₀ _ (by positivity)

set_option maxHeartbeats 670000 in
theorem main (hQ : Primes Q) (hW : Primes W) (h2 : ∀ p ∈ W, 2 < p)
    (hp : P.Coprime (d^2 * modulus Q * modulus W))
    (hd : (d^2).Coprime (modulus Q)) (hc : (d^2 * modulus Q).Coprime (modulus W))
    (hz : Cancel C except)
    (ht : ∀ a ∈ T, w a ≠ 0 → 1 < a ∧ a.Coprime (P*(d^2*modulus Q*modulus W)))
    (hb : b.Coprime d) (H : Subgroup (U (modulus Q))) (x : U (modulus Q)) (A : ℕ) :
    Projects T w (P*d^2*modulus Q*modulus W) C.card except
      (scale C d H.index * g W) (price T (weight (masked C w) b d A H x) hits W) := by
  letI : NeZero (modulus Q) := ⟨(MasterLaw.squarefree hQ).ne_zero⟩
  letI : NeZero (modulus W) := ⟨(MasterLaw.squarefree hW).ne_zero⟩
  have hh : Class (modulus W) (signs (modulus W)).index (fun a => W ⊆ hits a) := by
    let J := signs (modulus W)
    refine ⟨U (modulus W) ⧸ J,inferInstance,inferInstance,QuotientGroup.mk' J,
      1,QuotientGroup.mk'_surjective J,SieveTarget.card J,?_⟩
    exact fun _ ha u hu => quotient_eq_one_iff hW ha u hu
  have hj : 0 < H.index := by
    rw [← SieveTarget.card H]
    exact Fintype.card_pos
  have hf := product hc (product hd (paid b (hb.pow_right 2)) (SieveTarget.high H x A)) hh
  rw [mul_assoc P (d^2),mul_assoc P]
  refine SieveRealize.project hp hz ht hf ?_
    (fun a => if W ⊆ hits a then weight (masked C w) b d A H x a else 0) ?_
  · push_cast
    rw [← scale_eq C d H.index hj,← mul_one ((Nat.totient P:ℝ) * _ * scale C d H.index),
      ← index_mul_g hW h2]
    ring
  · intro a _
    unfold weight
    by_cases h : W ⊆ hits a <;> simp [h]

end BPSW.SieveActual
end

/- Adapted from BPSW.SieveForbidden in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveProject BPSW.SieveMask
open BPSW.SieveLoss BPSW.SieveScreen BPSW.SieveActual BPSW.SieveKernel BPSW.SieveTarget

namespace BPSW.SieveForbidden

variable {P d b A r : ℕ} [NeZero P] [NeZero d] {T Q : Finset ℕ}
    {C : Finset (U P)} {except : Packet → Prop} {w : ℕ → ℝ}

set_option maxHeartbeats 670000 in
theorem bound (C : Finset (U P)) {j k : ℕ} (hj : r*j ≤ k)
    (hr : 0 < r) (hj' : 0 < j) : scale C d k ≤ scale C d j * (1/(r:ℝ)) := by
  have hp := Nat.totient_pos.mpr (NeZero.pos P)
  have hd := Nat.totient_pos.mpr (pow_pos (NeZero.pos d) 2)
  unfold scale
  rw [div_mul_div_comm,mul_one,mul_assoc (Nat.totient P : ℝ),
    mul_assoc (Nat.totient (d^2):ℝ),mul_comm (j:ℝ) (r:ℝ)]
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by positivity)) (by positivity)

set_option maxHeartbeats 670000 in
theorem project (hQ : Primes Q) (hr : r ∈ Q)
    (hp : P.Coprime (d^2 * (modulus Q*r)))
    (hd : (d^2).Coprime (modulus Q*r)) (hz : Cancel C except)
    (ht : ∀ a ∈ T, w a ≠ 0 → 1 < a ∧ a.Coprime (P*(d^2*(modulus Q*r))))
    (hb : b.Coprime d) (H : Subgroup (U (modulus Q))) (x : U (modulus Q)) (A : ℕ) :
    liftPrice T (weight (masked C w) b d A H x) r = 0 ∨
    ∃ α, α ≤ scale C d H.index * (1/(r:ℝ)) ∧
      Projects T w (P*d^2*modulus Q*r) C.card except α
        (liftPrice T (weight (masked C w) b d A H x) r) := by
  have hs := MasterLaw.squarefree hQ
  letI : NeZero (modulus Q) := ⟨hs.ne_zero⟩
  letI : NeZero r := ⟨(hQ r hr).ne_zero⟩
  have hdiv : r ∣ modulus Q := Finset.dvd_prod_of_mem _ hr
  rcases lifted (hQ r hr) hdiv H x A with hu | hu
  · left
    refine Finset.sum_eq_zero fun a ha => ?_
    by_cases hw : w a = 0
    · simp [weight,masked,hw]
    obtain ⟨hl,ha'⟩ := ht a ha hw
    have hc : a.Coprime (modulus Q*r) :=
      (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp ha').2).2
    by_cases h : r^2 ∣ a+1
    · have hn := fun hm => hu a hl hc ⟨hm,h⟩
      rw [if_pos h,weight,if_neg (fun he => hn he.2)]
    · simp [h]
  · right
    have hi := index_le (hQ r hr) hdiv hs H
    have hj : 0 < H.index := by rw [← SieveTarget.card H]; exact Fintype.card_pos
    have hk := (mul_pos (hQ r hr).pos hj).trans_le hi
    refine ⟨_,bound C hi (hQ r hr).pos hj,?_⟩
    rw [mul_assoc (P*d^2),mul_assoc P]
    refine SieveRealize.project hp hz ht (product hd (paid b (hb.pow_right 2)) hu)
      ?_ (fun a => if r^2 ∣ a+1 then weight (masked C w) b d A H x a else 0) ?_
    · rw [Nat.cast_mul]
      exact scale_eq C d _ hk
    · intro a _
      by_cases h : r^2 ∣ a+1 <;> simp [h,weight]

end BPSW.SieveForbidden
end

/- Adapted from BPSW.SieveShape in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveMask
open BPSW.SieveTransition BPSW.SieveScreen BPSW.SieveActual

namespace BPSW.SieveShape

variable {P d b A z : ℕ} [NeZero P] [NeZero d] {T Q : Finset ℕ}
    {C : Finset (U P)} {except : Packet → Prop} {w : ℕ → ℝ}

set_option maxHeartbeats 650000 in
structure Data (T Q : Finset ℕ) (P d z : ℕ) (w : ℕ → ℝ) : Prop where
  primes : Primes Q
  hp : P = 1 ∨ P.Prime
  pd : P.Coprime d
  pq : P.Coprime (modulus Q)
  dq : d.Coprime (modulus Q)
  small : SievePaid.small ∣ d
  supp : ∀ a ∈ T, w a ≠ 0 → a.Prime ∧ z < a ∧ a.Coprime P ∧ a.Coprime d ∧ a.Coprime (modulus Q)

omit [NeZero P] [NeZero d] in
set_option maxHeartbeats 650000 in
theorem off (h : Data T Q P d z w) {p : ℕ} (hm : p ∈ primes d P z Q) :
    p.Coprime P ∧ p.Coprime d ∧ p.Coprime (modulus Q) ∧ 2 < p := by
  obtain ⟨_,hp,hd,hq,hp'⟩ := Finset.mem_filter.mp hm
  refine ⟨?_,hp.coprime_iff_not_dvd.mpr hd,hp.coprime_iff_not_dvd.mpr hq,?_⟩
  · rcases h.hp with he | hpr
    · rw [he]; exact Nat.coprime_one_right _
    · exact (Nat.coprime_primes hp hpr).mpr hp'
  · refine lt_of_le_of_ne hp.two_le ?_
    intro he
    exact hd (he ▸ ((by decide : 2 ∣ SievePaid.small).trans h.small))

set_option maxHeartbeats 650000 in
theorem shape (h : Data T Q P d z w) (hc : Cancel C except)
    (hb : b.Coprime d) (H : Subgroup (U (modulus Q))) (x : U (modulus Q)) (A : ℕ) :
    Shape T Q (P*d^2) d P z C.card w (weight (masked C w) b d A H x)
      except (scale C d H.index) := by
  refine ⟨by unfold scale; positivity,?_,?_⟩
  · intro W hw
    have hs := Finset.mem_powerset.mp (Finset.mem_filter.mp hw).1
    have hW : Primes W := fun i hi => (Finset.mem_filter.mp (hs hi)).2.1
    have hu : P.Coprime (modulus W) :=
      Nat.coprime_prod_right_iff.mpr fun i hi => (off h (hs hi)).1.symm
    have hv : (d^2 * modulus Q).Coprime (modulus W) := by
      refine Nat.coprime_prod_right_iff.mpr fun i hi => ?_
      obtain ⟨_,hd,hq,_⟩ := off h (hs hi)
      exact ((hd.pow_right 2).mul_right hq).symm
    refine main h.primes hW (fun i hi => (off h (hs hi)).2.2.2)
      (((h.pd.pow_right 2).mul_right h.pq).mul_right hu) (h.dq.pow_left 2) hv hc ?_ hb H x A
    intro a ha hw'
    obtain ⟨hp,hl,hP,hd,hq⟩ := h.supp a ha hw'
    have hcr : a.Coprime (modulus W) := by
      refine Nat.coprime_prod_right_iff.mpr fun i hi => ?_
      have he := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (hs hi)).1)
      exact (Nat.coprime_primes hp (hW i hi)).mpr (lt_of_le_of_lt he hl).ne'
    exact ⟨hp.one_lt,hP.mul_right (((hd.pow_right 2).mul_right hq).mul_right hcr)⟩
  · intro r hr
    have hrq : r ∣ modulus Q := Finset.dvd_prod_of_mem _ hr
    refine SieveForbidden.project h.primes hr ((h.pd.pow_right 2).mul_right
      (h.pq.mul_right (h.pq.of_dvd_right hrq)))
      ((h.dq.mul_right (h.dq.of_dvd_right hrq)).pow_left 2) hc ?_ hb H x A
    intro a ha hw
    obtain ⟨hp,_,hP,hd,hq⟩ := h.supp a ha hw
    exact ⟨hp.one_lt,hP.mul_right ((hd.pow_right 2).mul_right
      (hq.mul_right (hq.of_dvd_right hrq)))⟩

end BPSW.SieveShape
end

/- Adapted from BPSW.SieveFrame in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveLower BPSW.SieveScreen BPSW.SieveLoss
open BPSW.SieveTransition BPSW.SieveShape

namespace BPSW.SieveFrame

variable {T Q S : Finset ℕ} {P d z N X K : ℕ} {w : ℕ → ℝ}

set_option maxHeartbeats 600000 in
theorem count (U : Finset ℕ) (hu : Primes U) (z : ℕ) :
    (indices U z).card ≤ z^441 := by
  let A := indices U z
  have he (W) (hw : W ∈ A) : (modulus W).primeFactors = W :=
    Nat.primeFactors_prod fun _ h => hu _ (Finset.mem_powerset.mp (Finset.mem_filter.mp hw).1 h)
  have hi : Set.InjOn modulus ↑A := by
    intro W hw V hv h
    exact (he W hw).symm.trans ((congrArg Nat.primeFactors h).trans (he V hv))
  have hs : A.image modulus ⊆ Finset.Icc 1 (z^441) := by
    intro m hm
    obtain ⟨W,hw,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_Icc.mpr
      ⟨Finset.prod_pos fun p hp => (hu p (Finset.mem_powerset.mp ha hp)).pos,hb⟩
  have hh := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hi,Nat.card_Icc] at hh
  simpa using hh

set_option maxHeartbeats 600000 in
theorem inv_le {x : ℕ} (hx : 0 < x) (h : ∀ p ∈ Q, x ≤ p) (hK : Q.card ≤ K) :
    invSum Q ≤ (K:ℝ) / x := by
  calc
    _ ≤ ∑ _p ∈ Q, 1/(x:ℝ) := Finset.sum_le_sum fun p hp =>
      one_div_le_one_div_of_le (by exact_mod_cast hx) (Nat.cast_le.mpr (h p hp))
    _ = (Q.card:ℝ) / x := by rw [Finset.sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hK) (Nat.cast_nonneg _)

set_option maxHeartbeats 600000 in
theorem frame [NeZero P] [NeZero d] (h : Data T Q P d z w) (hX : 1 ≤ X)
    (hx : ∀ p ∈ Q, p ≤ X) (hK : Q.card ≤ K)
    (hn : (P*d^2) * X^K * max (z^441) X ≤ N) : Frame Q (P*d^2) d P z N := by
  have hu : modulus Q ≤ X^K := by
    refine le_trans (Finset.prod_le_prod' hx) ?_
    rw [Finset.prod_const]
    exact Nat.pow_le_pow_right hX hK
  have hb (m : ℕ) (hm : m ≤ max (z^441) X) : P*d^2 * modulus Q * m ≤ N :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hm).trans hn
  refine ⟨mul_pos (NeZero.pos P) (pow_pos (NeZero.pos d) _),h.primes,?_,?_,hb _ (le_max_left _ _),
    fun r hr => hb _ ((hx r hr).trans (le_max_right _ _))⟩
  · intro p hp
    have hh : p ∣ modulus Q := Finset.dvd_prod_of_mem _ hp
    exact (h.primes p hp).coprime_iff_not_dvd.mp
      ((h.pq.of_dvd_right hh).symm.mul_right ((h.dq.of_dvd_right hh).symm.pow_right 2))
  · intro p hp
    obtain ⟨ha,hb,_,_⟩ := off h hp
    exact (Finset.mem_filter.mp hp).2.1.coprime_iff_not_dvd.mp (ha.mul_right (hb.pow_right 2))

end BPSW.SieveFrame
end

/- Adapted from BPSW.SieveGeometry in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveLower BPSW.SieveScreen BPSW.SieveLoss
open BPSW.SieveTransition BPSW.SieveShape BPSW.SieveMain BPSW.SieveFrame
open BPSW.SieveMask BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveActual

namespace BPSW.SieveGeometry

variable {T Q : Finset ℕ} {P d z N X K x E L Y n : ℕ} {w : ℕ → ℝ}
    {C : Finset (U P)} {except : Packet → Prop} {e t M : ℝ}

set_option maxHeartbeats 650000 in
structure Terms (P d z K x E L n Y : ℕ) (Q : Finset ℕ) (C : Finset (U P))
    (μ e t M : ℝ) : Prop where
  size : M * ((n:ℝ) + 2 * ((Y:ℝ)+1) / z) ≤
    scale C d (L^2 * Nat.card {y : U (modulus Q) // y^E = 1}) * μ / (4 * factor z)
  err : t + μ * ((K:ℝ) / x) ≤ μ / (8 * factor z)
  cap : ((↑(z^441 : ℕ) : ℝ) + K) * (C.card * e) ≤
    scale C d (L^2 * Nat.card {y : U (modulus Q) // y^E = 1}) * μ / (8 * factor z)

set_option maxHeartbeats 650000 in
theorem mono [NeZero P] [NeZero d] {i j : ℕ} (C : Finset (U P)) (h : i ≤ j) (hi : 0 < i) :
    scale C d j ≤ scale C d i := by
  have hp := Nat.totient_pos.mpr (NeZero.pos P)
  have hd := Nat.totient_pos.mpr (pow_pos (NeZero.pos d) 2)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

set_option maxHeartbeats 650000 in
theorem geometry [NeZero P] [NeZero d] (A : ℕ)
    (h : Data T Q P d z w) (hc : Cancel C except)
    (hx : 0 < x) (hX : 1 ≤ X) (hlo : ∀ p ∈ Q, x ≤ p) (hhi : ∀ p ∈ Q, p ≤ X)
    (hK : Q.card ≤ K) (hn : (P*d^2) * X^K * max (z^441) X ≤ N)
    (hz : 1 < z) (hw : ∀ a ∈ T, 0 ≤ w a) (he : 0 ≤ e)
    (ht : Terms P d z K x E L n Y Q C (∑ a ∈ T, w a) e t M) :
    SieveSupply.Geometry T Q (P*d^2) d P z N C.card E A L n Y w (masked C w) except t e M := by
  refine ⟨frame h hX hhi hK hn,?_⟩
  intro b hb _ _ H _ hi u
  have hh := shape h hc hb H u A
  have hμ := Finset.sum_nonneg hw
  letI : NeZero (modulus Q) := ⟨(MasterLaw.squarefree h.primes).ne_zero⟩
  have hj : 0 < H.index := by rw [← SieveTarget.card H]; exact Fintype.card_pos
  have hf := factor_pos hz
  have hm := mul_le_mul_of_nonneg_right (mono (d := d) C hi hj) hμ
  refine ⟨_,hh,ht.size.trans (div_le_div_of_nonneg_right hm (by positivity)),?_⟩
  have h1 := mul_le_mul_of_nonneg_left ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (inv_le hx hlo hK) hμ)).trans ht.err) hh.pos
  have hcard := SieveFrame.count (primes d P z Q)
    (fun p hp => (Finset.mem_filter.mp hp).2.1) z
  have h2 := (mul_le_mul_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr hcard) (Nat.cast_le.mpr hK))
    (mul_nonneg (Nat.cast_nonneg C.card) he)).trans
      (ht.cap.trans (div_le_div_of_nonneg_right hm (by positivity)))
  exact (add_le_add h1 h2).trans_eq (by ring)

end BPSW.SieveGeometry
end

/- Adapted from BPSW.SieveBalance in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SieveBalance

private theorem exists_ne_one {U : Type*} [Monoid U] (ψ : U →* ℂ) (hψ : ψ ≠ 1) :
    ∃ x, ψ x ≠ 1 := by
  by_contra! h
  exact hψ (DFunLike.ext _ _ fun x => h x)

private theorem sum_nontrivial {U : Type*} [Group U] [Fintype U]
    (ψ : U →* ℂ) (hψ : ψ ≠ 1) : (∑ x : U, ψ x) = 0 := by
  obtain ⟨t, ht⟩ := exists_ne_one ψ hψ
  have he : (∑ x : U, ψ (t * x)) = ∑ x : U, ψ x :=
    Equiv.sum_comp (Equiv.mulLeft t) ψ
  simp only [map_mul, ← Finset.mul_sum] at he
  have hz : (ψ t - 1) * (∑ x : U, ψ x) = 0 := by
    rw [sub_mul, one_mul, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht)

private theorem sum_compl_nontrivial {U : Type*} [Group U] [Fintype U] [DecidableEq U]
    (Z : Finset U) (ψ : U →* ℂ) (hψ : ψ ≠ 1) :
    (∑ v ∈ Zᶜ, ψ v) = -(∑ v ∈ Z, ψ v) := by
  have h := Finset.sum_add_sum_compl Z ψ
  rw [sum_nontrivial ψ hψ] at h
  linear_combination h

private theorem norm_character {U : Type*} [Group U] [Fintype U] (ψ : U →* ℂ) (x : U) :
    ‖ψ x‖ = 1 :=
  ((AddChar.toMonoidHomEquiv (A := Additive U) (M := ℂ)).symm ψ).norm_apply (Additive.ofMul x)

variable {P : ℕ}

noncomputable def forbidden (u : (ZMod P)ˣ) : Finset (ZMod P)ˣ := {1, -1, u, -u}

private theorem one_ne_neg_one (hP : 17 ≤ P) : (1 : (ZMod P)ˣ) ≠ -1 := by
  intro h
  have he : (1 : ZMod P) = -1 := congrArg (fun x : (ZMod P)ˣ => (x : ZMod P)) h
  have hTwo : (2 : ZMod P) = 0 := calc
    _ = (1 : ZMod P) + 1 := by norm_num
    _ = (1 : ZMod P) + -1 := congrArg (fun y : ZMod P => (1 : ZMod P) + y) he
    _ = 0 := by simp
  have hDvd : P ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P).mp (by simpa using hTwo)
  have hLe := Nat.le_of_dvd (by decide : 0 < 2) hDvd
  omega

private theorem neg_one_mul_unit (v : (ZMod P)ˣ) : (-1 : (ZMod P)ˣ) * v = -v := by
  apply Units.ext
  simp

variable [Fact P.Prime]

private theorem card_units_lower (hP : 17 ≤ P) : 16 ≤ Fintype.card (ZMod P)ˣ := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : P.Prime)]
  omega

private theorem choose_negative (hP : 17 ≤ P) (χ : (ZMod P)ˣ →* ℂ) (hχ : χ ≠ 1)
    (hχ2 : χ ^ 2 = 1) : ∃ u : (ZMod P)ˣ, χ u = -1 ∧ u ≠ 1 ∧ u ≠ -1 := by
  have hChoice (x : (ZMod P)ˣ) : χ x = 1 ∨ χ x = -1 := by
    have hSquare : (χ x) ^ 2 = 1 := congrArg (fun ψ : (ZMod P)ˣ →* ℂ => ψ x) hχ2
    have hZero : (χ x - 1) * (χ x + 1) = 0 := by linear_combination hSquare
    exact (mul_eq_zero.mp hZero).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  obtain ⟨x, hx⟩ := exists_ne_one χ hχ
  have hxNeg := (hChoice x).resolve_left hx
  by_cases hxOne : x = -1
  · let A : Finset (ZMod P)ˣ := {1, -1}
    have hCard : A.card = 2 := by
      unfold A
      rw [Finset.card_insert_of_notMem (by simpa using one_ne_neg_one hP), Finset.card_singleton]
    have hSize : 0 < Aᶜ.card := by
      rw [Finset.card_compl, hCard]
      have hN := card_units_lower hP
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hSize
    have hv' : v ≠ 1 ∧ v ≠ -1 := by simpa [A] using hv
    rcases hChoice v with hvPos | hvNeg
    · refine ⟨-v, ?_, ?_, ?_⟩
      · rw [← neg_one_mul_unit v, map_mul, hvPos, mul_one, ← hxOne, hxNeg]
      · intro he
        exact hv'.2 (by simpa using congrArg Neg.neg he)
      · intro he
        exact hv'.1 (by simpa using congrArg Neg.neg he)
    · exact ⟨v, hvNeg, hv'.1, hv'.2⟩
  · exact ⟨x, hxNeg, fun he => hx (by simp [he]), hxOne⟩

theorem exists_balanced (hP : 17 ≤ P) (χ : (ZMod P)ˣ →* ℂ) (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    ∃ u : (ZMod P)ˣ, χ u = -1 ∧ u ≠ 1 ∧ u ≠ -1 ∧
      (forbidden u).card = 4 ∧
      (∑ v ∈ forbidden u, χ v) = 0 ∧ (∑ v ∈ (forbidden u)ᶜ, χ v) = 0 ∧
      (∀ ψ : (ZMod P)ˣ →* ℂ, ψ ≠ 1 → ‖∑ v ∈ (forbidden u)ᶜ, ψ v‖ ≤ 4) ∧
      (3 / 4 : ℝ) * Fintype.card (ZMod P)ˣ ≤ ((forbidden u)ᶜ.card : ℝ) := by
  obtain ⟨u, hu, hu1, huN⟩ := choose_negative hP χ hχ hχ2
  have h1 := one_ne_neg_one hP
  have hNu1 : -u ≠ 1 := fun h => huN (by simpa using congrArg Neg.neg h)
  have hNuN : -u ≠ -1 := fun h => hu1 (by simpa using congrArg Neg.neg h)
  have huNu : u ≠ -u := by
    intro he
    exact h1 (mul_right_cancel (by rw [one_mul, neg_one_mul_unit]; exact he))
  have hi1 : (1 : (ZMod P)ˣ) ∉ ({-1, u, -u} : Finset (ZMod P)ˣ) := by
    simp [h1, hu1.symm, hNu1.symm]
  have hi2 : (-1 : (ZMod P)ˣ) ∉ ({u, -u} : Finset (ZMod P)ˣ) := by
    simp [huN.symm, hNuN.symm]
  have hi3 : u ∉ ({-u} : Finset (ZMod P)ˣ) := by simp [huNu]
  have hCard : (forbidden u).card = 4 := by
    unfold forbidden
    rw [Finset.card_insert_of_notMem hi1, Finset.card_insert_of_notMem hi2,
      Finset.card_insert_of_notMem hi3, Finset.card_singleton]
  have hSum : (∑ v ∈ forbidden u, χ v) = 0 := by
    unfold forbidden
    rw [Finset.sum_insert hi1, Finset.sum_insert hi2, Finset.sum_insert hi3, Finset.sum_singleton,
      ← neg_one_mul_unit u, map_mul, hu, map_one]
    ring
  refine ⟨u, hu, hu1, huN, hCard, hSum, ?_, ?_, ?_⟩
  · rw [sum_compl_nontrivial (forbidden u) χ hχ, hSum, neg_zero]
  · intro ψ hψ
    rw [sum_compl_nontrivial (forbidden u) ψ hψ, norm_neg]
    calc
      _ ≤ ∑ v ∈ forbidden u, ‖ψ v‖ := norm_sum_le _ _
      _ = _ := by simp [norm_character, hCard]
  · have hN := card_units_lower hP
    have hAdd : (forbidden u)ᶜ.card + 4 = Fintype.card (ZMod P)ˣ := by
      rw [Finset.card_compl, hCard]
      omega
    have hAddR : ((forbidden u)ᶜ.card : ℝ) + 4 = Fintype.card (ZMod P)ˣ := by
      exact_mod_cast hAdd
    have hNR : (16 : ℝ) ≤ Fintype.card (ZMod P)ˣ := by exact_mod_cast hN
    linarith only [hAddR, hNR]

end BPSW.SieveBalance
end

/- Adapted from BPSW.SieveExceptional in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveMask

namespace BPSW.SieveExceptional

variable {P q : ℕ} [NeZero P] [NeZero q]

set_option maxHeartbeats 630000 in
theorem unique (hc : P.Coprime q) {x y : U (P*q)}
    (hp : ZMod.unitsMap (dvd_mul_right P q) x = ZMod.unitsMap (dvd_mul_right P q) y)
    (hq : ZMod.unitsMap (dvd_mul_left q P) x = ZMod.unitsMap (dvd_mul_left q P) y) :
    x = y := by
  let a := (x : ZMod (P*q)).val
  let b := (y : ZMod (P*q)).val
  have ha : (x : ZMod (P*q)) = a := (ZMod.natCast_zmod_val _).symm
  have hb : (y : ZMod (P*q)) = b := (ZMod.natCast_zmod_val _).symm
  have he (m : ℕ) (h : m ∣ P*q) (hh : ZMod.unitsMap h x = ZMod.unitsMap h y) :
      a ≡ b [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff a b m).mp
    rw [← reduce h _ ha,hh,reduce h _ hb]
  apply Units.ext
  rw [ha,hb,ZMod.natCast_eq_natCast_iff,← Nat.modEq_and_modEq_iff_modEq_mul hc]
  exact ⟨he _ _ hp,he _ _ hq⟩

set_option maxHeartbeats 630000 in
theorem component (hp : P.Prime) (hc : P.Coprime q)
    (χ : DirichletCharacter ℂ (P*q)) (hi : χ.IsPrimitive) (hχ : χ^2 = 1) :
    ∃ ψ : U P →* ℂ, ψ ≠ 1 ∧ ψ^2 = 1 ∧
      ∀ x : U (P*q), ZMod.unitsMap (dvd_mul_left q P) x = 1 →
        χ x = ψ (ZMod.unitsMap (dvd_mul_right P q) x)⁻¹ := by
  choose f hf hg using fun y : U P => combine hc y⁻¹ 1
  have h1 : f 1 = 1 := unique hc (by rw [hf,inv_one,map_one]) (by rw [hg,map_one])
  have hm (x y) : f (x*y) = f x * f y :=
    unique hc (by rw [hf,map_mul,hf,hf,mul_inv]) (by rw [hg,map_mul,hg,hg,one_mul])
  let ψ : U P →* ℂ := {
    toFun := fun y => χ (f y)
    map_one' := by rw [h1,Units.val_one,map_one]
    map_mul' := fun x y => by rw [hm,Units.val_mul,map_mul]
  }
  have he (x : U (P*q)) (hx : ZMod.unitsMap (dvd_mul_left q P) x = 1) :
      χ x = ψ (ZMod.unitsMap (dvd_mul_right P q) x)⁻¹ := by
    change χ x = χ ↑(f _)
    rw [show f (ZMod.unitsMap (dvd_mul_right P q) x)⁻¹ = x from
      unique hc (by rw [hf,inv_inv]) (by rw [hg,hx])]
  refine ⟨ψ,?_,?_,he⟩
  · have hd : P ∣ P*q := dvd_mul_right _ _
    obtain ⟨x,hx,hne⟩ :=
      (PrimitiveSupport.isPrimitive_iff_prime_kernel_witnesses χ).mp hi P hp hd
    have hu : ZMod.unitsMap (dvd_mul_left q P) x = 1 := by
      have hh : P*q / P = q := Nat.mul_div_cancel_left _ hp.pos
      have heq : ∀ (m : ℕ) (hm : m ∣ P*q), m = q → ZMod.unitsMap hm x = 1 →
          ZMod.unitsMap (dvd_mul_left q P) x = 1 := by
        intro m hm hm'
        subst m
        exact id
      exact heq _ _ hh hx
    intro hh
    exact hne ((he x hu).trans (by rw [hh]; rfl))
  · apply DFunLike.ext
    intro y
    have hh := congrArg (fun ξ : DirichletCharacter ℂ (P*q) => ξ (f y)) hχ
    simpa [pow_two,ψ,MulChar.mul_apply] using hh

end BPSW.SieveExceptional
end

/- Adapted from BPSW.SieveCancel in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveMask BPSW.SieveExceptional

namespace BPSW.SieveCancel

set_option maxHeartbeats 600000 in
theorem transit {m n d : ℕ} (ha : m ∣ n) (hb : n ∣ d) (x : U d) :
    ZMod.unitsMap ha (ZMod.unitsMap hb x) = ZMod.unitsMap (ha.trans hb) x := by
  rw [← MonoidHom.comp_apply,ZMod.unitsMap_comp]

set_option maxHeartbeats 600000 in
theorem single {P q : ℕ} [Fact P.Prime] [NeZero q] (hp : 17 ≤ P) (hc : P.Coprime q)
    (χ : DirichletCharacter ℂ (P*q)) (hi : χ.IsPrimitive) (hχ : χ^2 = 1) :
    ∃ C : Finset (U P), 1 ∉ C ∧ -1 ∉ C ∧ (3/4:ℝ) * Nat.totient P ≤ C.card ∧
      Cancel C (fun i => i = ⟨P*q,χ⟩) := by
  obtain ⟨ψ,hne,he,hu⟩ := component (Fact.out : P.Prime) hc χ hi hχ
  obtain ⟨u,_,_,_,_,_,hs,_,hsize⟩ := SieveBalance.exists_balanced hp ψ hne he
  refine ⟨(SieveBalance.forbidden u)ᶜ,by simp [SieveBalance.forbidden],
    by simp [SieveBalance.forbidden],?_,?_⟩
  · simpa only [U,ZMod.card_units_eq_totient] using hsize
  rintro m _ i rfl hd f hf hg
  change P*q ∣ P*m at hd
  have hd' : q ∣ m := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos P) hd
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) hs
  have h1 : ZMod.unitsMap (dvd_mul_left q P) (ZMod.unitsMap hd (f y)) = 1 := by
    rw [transit]
    have h2 := congrArg (ZMod.unitsMap hd') (hg y)
    rw [transit,map_one] at h2
    exact h2
  change χ (ZMod.unitsMap hd (f y)) = ψ y
  rw [hu _ h1,transit,hf,inv_inv]

end BPSW.SieveCancel
end

/- Adapted from BPSW.SieveRaw in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveMask BPSW.SieveScreen

namespace BPSW.SieveRaw

variable {P : ℕ} {C : Finset (U P)} {except : Packet → Prop} {T : Finset ℕ}
    {w : ℕ → ℝ} {M : ℝ}

set_option maxHeartbeats 560000 in
structure Balanced (C : Finset (U P)) (except : Packet → Prop) : Prop where
  cancel : Cancel C except
  omitSigns : P.Prime → 1 ∉ C ∧ -1 ∉ C
  density : (3/4:ℝ) * Nat.totient P ≤ C.card

set_option maxHeartbeats 560000 in
theorem trivial : Balanced (Finset.univ : Finset (U 1)) (fun _ => False) := by
  refine ⟨fun _ _ _ h => False.elim h,fun h => False.elim (Nat.not_prime_one h),?_⟩
  rw [Finset.card_univ,ZMod.card_units_eq_totient,Nat.totient_one]
  norm_num

set_option maxHeartbeats 560000 in
theorem single {q : ℕ} [Fact P.Prime] [NeZero q] (hp : 17 ≤ P) (hc : P.Coprime q)
    (χ : DirichletCharacter ℂ (P*q)) (hi : χ.IsPrimitive) (hχ : χ^2 = 1) :
    ∃ C : Finset (U P), Balanced C (fun i => i = ⟨P*q,χ⟩) := by
  obtain ⟨C,h1,h2,hs,hz⟩ := SieveCancel.single hp hc χ hi hχ
  exact ⟨C,hz,fun _ => ⟨h1,h2⟩,hs⟩

set_option maxHeartbeats 560000 in
theorem raw (hc : Balanced C except) (hm : 0 < M) (hw : ∀ a ∈ T, 0 ≤ w a ∧ w a ≤ M)
    (ht : ∀ a ∈ T, w a ≠ 0 → a.Prime) : Raw T P (masked C w) M := by
  refine ⟨hm,?_,?_⟩
  · intro a ha
    unfold masked
    split
    · exact hw a ha
    · exact ⟨le_rfl,hm.le⟩
  intro a ha hh
  unfold masked at hh
  split at hh
  · next hu =>
    have hp := ht a ha hh.ne'
    refine ⟨hp,?_⟩
    intro hP hd
    letI : Fact P.Prime := ⟨hP⟩
    obtain ⟨x,hx,he⟩ := hu
    have hz : ((a^2-1 : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub (one_le_pow₀ hp.one_le), Nat.cast_pow, Nat.cast_one, ← he,sub_eq_zero] at hz
    rcases sq_eq_one_iff.mp hz with h | h
    · exact (hc.omitSigns hP).1 ((show x = 1 from Units.ext h) ▸ hx)
    · exact (hc.omitSigns hP).2 ((show x = -1 from Units.ext h) ▸ hx)
  · exact False.elim (lt_irrefl _ hh)

end BPSW.SieveRaw
end

/- Adapted from BPSW.SieveInput in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveMask
open BPSW.SieveShape BPSW.SieveMain BPSW.SieveSpectral BPSW.SieveAverage
open BPSW.SieveRaw BPSW.SieveGeometry BPSW.HitDesign BPSW.MasterAverage BPSW.SieveSample

namespace BPSW.SieveInput

variable {ι : Type*} [Fintype ι] {d P z N E L n Y : ℕ} (G : Pool ι d)
    {T B Q S : Finset ℕ} {I : Finset Packet} {u : Packet → ℝ}
    {w : ℕ → ℝ} {e t M : ℝ} {except : Packet → Prop} {C : Finset (U P)}

set_option maxHeartbeats 630000 in
theorem restrict (h : Data T S P d z w) (hs : Q ⊆ S) : Data T Q P d z w := by
  have hd : modulus Q ∣ modulus S := Finset.prod_dvd_prod_of_subset _ _ _ hs
  refine ⟨fun p hp => h.primes p (hs hp),h.hp,h.pd,h.pq.of_dvd_right hd,
    h.dq.of_dvd_right hd,h.small,?_⟩
  intro a ha hw
  obtain ⟨hp,hl,hP,hc,hq⟩ := h.supp a ha hw
  exact ⟨hp,hl,hP,hc,hq.of_dvd_right hd⟩

set_option maxHeartbeats 630000 in
theorem supply [NeZero d] [NeZero P] (A : ℕ) (hz : 1 < z)
    (h : Data T G.S P d z w) (hc : Balanced C except)
    (hM : 0 < M) (hw : ∀ a ∈ T, 0 ≤ w a ∧ w a ≤ M)
    (hn : (P*d^2) * G.X^G.K * max (z^441) G.X ≤ N)
    (hu : ∀ i ∈ I, 0 ≤ u i) (he : 0 ≤ e) (ht : 0 < t)
    (hi : ∀ i ∈ I, feasible (P*d^2) i.1) (hb : ∀ j ∈ B, feasible (P*d^2) j)
    (hr : RawBound T w (P*d^2) N I u B e except)
    (hm : budget (P*d^2) I Sigma.fst (fun i => (factor z + G.K) / t * u i) +
      budget (P*d^2) B id (fun _ => (↑(z^441 : ℕ) : ℝ)) ≤ 1/100)
    (hg : ∀ Q ⊆ G.S, Q.card ≤ G.K →
      Terms P d z G.K G.z E L n Y Q C (∑ a ∈ T, w a) e t M) :
    99/100 ≤ chance G.S G.p (event G T z E A L n Y) := by
  have hd : SievePaid.small ∣ P*d^2 :=
    dvd_mul_of_dvd_right (h.small.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _
  have hv := raw hc hM hw (fun a ha hne => (h.supp a ha hne).1)
  have hw' (a) (ha : a ∈ T) := (hw a ha).1
  refine SieveSupply.supply G (h := C.card) h.small hz
    (mul_pos (NeZero.pos P) (pow_pos (NeZero.pos d) _)) hd hw' hv hu he ht hi hb hr hm ?_
  intro Q hs hk
  exact geometry A (restrict h hs) hc.cancel G.hz G.hX.le
    (fun p hp => (G.hs p (hs hp)).1) (fun p hp => (G.hs p (hs hp)).2)
    hk hn hz hw' he (hg Q hs hk)

end BPSW.SieveInput
end

/- Adapted from BPSW.SieveHigh in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace BPSW.SieveHigh

variable {ι : Type*} [Fintype ι]

theorem count_le (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x)
    (S : Finset ℕ) {Q : ℕ} (hS : ∀ m ∈ S, 0 < m ∧ m ≤ Q)
    (t : ι → ℂ) (j : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hlarge : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
      H ≤ ‖∑ i, t i * χ (b i : ZMod m)‖) :
    (S.card : ℝ) * (H ^ j) ^ 2 ≤ (∑ i, ‖t i‖ ^ 2) ^ j * j.factorial *
      (↑(x ^ j + 1 : ℕ) + S.card * ((Q:ℝ) ^ 2)) := by
  choose χ hprim hχ using fun a : S => hlarge a.val a.property
  let f (a : S) : ℕ →* ℂ :=
    { toFun := fun n => χ a (n : ZMod a.val)
      map_one' := by simp
      map_mul' := by intros; rw [Nat.cast_mul, map_mul] }
  have nz (a : S) : NeZero a.val := ⟨(hS _ a.property).1.ne'⟩
  have hn (a : S) (_ : a ∈ Finset.univ) (n : ℕ) : ‖f a n‖ ≤ 1 := by
    letI := nz a
    exact (χ a).norm_le_one _
  have pairs (a : S) (_ : a ∈ Finset.univ) (d : S) (_ : d ∈ Finset.univ) (had : a ≠ d) :
      ‖∑ n ∈ Finset.range (x ^ j + 1), f a n * conj (f d n)‖ ≤ (Q:ℝ) ^ 2 := by
    letI := nz a
    letI := nz d
    refine (PrimitivePair.partial_le (χ a) (χ d) (hprim a) (hprim d)
      (fun he => had (Subtype.ext he)) _).trans ?_
    rw [← Nat.cast_pow,pow_two]
    exact Nat.cast_le.mpr (Nat.mul_le_mul (hS a a.property).2 (hS d d.property).2)
  simpa only [Finset.card_univ, Fintype.card_coe] using
    SieveMoment.count_le b hinj hp hx Finset.univ f t j hH
      (by positivity : 0 ≤ (Q:ℝ) ^ 2) (fun a _ => hχ a) hn pairs

theorem band {T S : Finset ℕ} {x Q : ℕ} {w : ℕ → ℝ} {e : ℝ}
    (hp : MasterCrt.Primes T) (hx : ∀ a ∈ T, a ≤ x) (hX : 0 < x)
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ Q) (he : 0 < e)
    (hl : ∀ n ∈ S, ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧
      e < ‖SievePrimitive.sum T w ⟨n,χ⟩‖)
    (j : ℕ) (hj : Q^3 ≤ x^j) :
    (S.card:ℝ) ≤ (∑ a ∈ T, (w a)^2)^j * j.factorial * (3*(x:ℝ)^j) / (e^j)^2 := by
  let t (a : T) : ℂ := w a
  have hh (n) (hn : n ∈ S) : ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧
      e ≤ ‖∑ i : T, t i * χ (i.val : ZMod n)‖ := by
    obtain ⟨χ,hχ,h⟩ := hl n hn
    refine ⟨χ,hχ,?_⟩
    have heq : (∑ i : T, t i * χ (i.val : ZMod n)) = SievePrimitive.sum T w ⟨n,χ⟩ :=
      Finset.sum_attach T (fun a => (w a:ℂ) * χ (a : ZMod n))
    rw [heq]
    exact h.le
  have ht : (∑ i : T, ‖t i‖ ^ 2) = ∑ a ∈ T, (w a)^2 := by
    simp only [t,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact Finset.sum_attach T (fun a => (w a)^2)
  have h := count_le (fun a : T => a.val) Subtype.val_injective
    (fun a => hp _ a.property) (fun a => hx _ a.property) S hs t j he.le hh
  rw [ht] at h
  have hc : S.card ≤ Q := by
    have hu : S ⊆ Finset.Icc 1 Q := fun n hn => Finset.mem_Icc.mpr (hs n hn)
    simpa [Nat.card_Icc] using Finset.card_le_card hu
  have hv : x^j + 1 + S.card * Q^2 ≤ 3 * x^j := by
    have hh' : S.card * Q^2 ≤ x^j :=
      (Nat.mul_le_mul_right _ hc).trans (by rw [← pow_succ']; exact hj)
    have := pow_pos hX j
    omega
  apply (le_div_iff₀ (by positivity)).mpr
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hv) (by positivity))

end BPSW.SieveHigh
end

