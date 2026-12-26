import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band15A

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


/- Upstream section MarkFiber. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt FiveCycle.ShortCount

namespace FiveCycle.MarkFiber

open FiveCycle.MarkSplit FiveCycle.PrimeModel

variable {V T : Finset ℕ} {u v A B : ℕ}

set_option maxHeartbeats 850000 in
theorem bound (hab : A ≤ B) (hp : Primes V) (ht : T ⊆ V)
    (hv : ∀ p ∈ T, ¬p ∣ v) :
    |cost (Finset.Ioc A B) v V T - ((B:ℝ)-A) * ∏ p ∈ V, inv p| ≤ 1 := by
  have hpt : Primes T := fun p h => hp p (ht h)
  have hd : 0 < modulus T := Finset.prod_pos fun p h => (hpt p h).pos
  obtain ⟨r,hr⟩ := MarkResidue.inverse_class hd (MarkResidue.coprime_product hpt hv)
  have he : cost (Finset.Ioc A B) v V T =
      price ((Finset.Ioc A B).filter (fun n => n ≡ r [MOD modulus T]))
        (fun _ => 1) Nat.primeFactors (V \ T) := by
    rw [price,Finset.sum_filter,cost]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hf : Fiber v u V T ↔ (u ≡ r [MOD modulus T] ∧ V \ T ⊆ u.primeFactors) :=
      and_congr_left' ((MarkResidue.product_iff hpt u v).trans (hr u))
    simp only [hf,ite_and]
  have hi : ∏ p ∈ T, inv p = 1/(modulus T:ℝ) := by
    simp only [inv,Finset.prod_div_distrib,Finset.prod_const_one,modulus,Nat.cast_prod]
  have hx : ((B:ℝ)-A) * ∏ p ∈ V, inv p =
      (((B:ℝ)-A)/modulus T) * ∏ p ∈ V \ T, inv p := by
    rw [← Finset.prod_sdiff ht,hi]
    ring
  rw [he,hx]
  refine PrimeClassPrice.bound r hab hd (fun p h => hp p (Finset.mem_sdiff.mp h).1) ?_
  intro p h hdv
  obtain ⟨hl,hu⟩ := Finset.mem_sdiff.mp h
  have hh : p ∈ (modulus T).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp p hl,hdv,hd.ne'⟩
  rw [modulus,Nat.primeFactors_prod hpt] at hh
  exact hu hh

end FiveCycle.MarkFiber
end

/- Upstream section MassClass. -/
section
open scoped BigOperators Classical
open FiveCycle.ShortJoin FiveCycle.ShortPair FiveCycle.ShortSieve FiveCycle.ShortCount
open FiveCycle.PrimeModel FiveCycle.PrimeMask FiveCycle.PrimeSift FiveCycle.MassRough FiveCycle.ShortTail

namespace FiveCycle.MassClass

variable {m z r n a : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def V (z : ℕ) := model (mask 1 z) inv

set_option maxHeartbeats 850000 in
def slice (n z m a : ℕ) := (rough n z).filter fun i => Nat.ModEq m i a

set_option maxHeartbeats 850000 in
private theorem eq_count (ha : Nat.Coprime a m) :
    count (base n (2*n) m a) (fun _ => 1) Nat.primeFactors (mask m z) =
    ((slice n z m a).card:ℝ) := by
  rw [count,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext i
  simp only [base,slice,rough,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hi,hc⟩,hd⟩
    refine ⟨⟨hi,Finset.disjoint_left.mpr ?_⟩,hc⟩
    intro p hp h
    obtain ⟨hl,hp⟩ := Finset.mem_filter.mp hp
    refine Finset.disjoint_left.mp hd (mem.mpr ⟨hp,(Finset.mem_Icc.mp hl).2,?_⟩) h
    intro hm
    have hu := (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
    have hh := Nat.modEq_zero_iff_dvd.mp ((hc.of_dvd hm).symm.trans hu)
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes ha hh hm)
  · rintro ⟨⟨hi,hd⟩,hc⟩
    refine ⟨⟨hi,hc⟩,hd.mono_left ?_⟩
    intro p hp
    obtain ⟨hp,hl,_⟩ := mem.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,hl⟩,hp⟩

set_option maxHeartbeats 850000 in
theorem bounds (hz : 1 ≤ z) (hm : 0 < m) (ha : Nat.Coprime a m)
    (hr : Even r) (he : fee r < 1) (n : ℕ) :
    n/(m:ℝ) * ((1-fee r) * model (mask m z) inv) - (z:ℝ)^(2*r+5) ≤
      ((slice n z m a).card:ℝ) ∧
    ((slice n z m a).card:ℝ) ≤
      n/(m:ℝ) * (model (mask m z) inv / (1-fee r)) + (z:ℝ)^(2*r+5) := by
  obtain ⟨s,h,herr⟩ := uniform z hz (mask m z) (prime m z) (fun _ hi => (mem.mp hi).2.1)
    r hr inv (fun _ hi => limits hi)
  have hg (p) (hp : p ∈ mask m z) : 0 ≤ inv p ∧ inv p ≤ 1 :=
    ⟨(limits hp).1,(limits hp).2.1.trans (by norm_num)⟩
  have hh : n ≤ 2*n := by omega
  have hs : scale n (2*n) m = n/(m:ℝ) := by
    unfold scale
    push_cast
    ring
  have hn : 0 ≤ scale n (2*n) m := by rw [hs]; positivity
  obtain ⟨hl,hu⟩ := estimate s h herr he hg hn (base n (2*n) m a)
    (fun _ => 1) (fun _ _ => zero_le_one) Nat.primeFactors
  let t : Pack (mask m z) (z^(2*r+4)*z) z :=
    ⟨lower s,∅,fun U hU => (Finset.mem_union.mp hU).elim (s.iu U) (s.ib U),
      by simp [inside],by simp,lower_level s hz,by simp [level]⟩
  have ht := PrimeSift.error a t hh hm
  have hb := PrimeSift.error a s hh hm
  rw [← eq_count ha,← hs]
  refine ⟨le_trans (sub_le_sub_left ?_ _) hl,hu.trans (add_le_add le_rfl ?_)⟩
  · simpa only [t,Nat.cast_mul,Nat.cast_pow,show 2*r+5 = 2*r+4+1 by omega,
      pow_succ (z:ℝ) (2*r+4)] using ht
  · rw [Nat.cast_pow] at hb
    exact hb.trans (pow_le_pow_right₀ (by exact_mod_cast hz) (by omega))

set_option maxHeartbeats 850000 in
theorem plain (hz : 1 ≤ z) (hr : Even r) (he : fee r < 1) (n : ℕ) :
    n * ((1-fee r) * V z) - (z:ℝ)^(2*r+5) ≤ ((rough n z).card:ℝ) ∧
    ((rough n z).card:ℝ) ≤ n * (V z / (1-fee r)) + (z:ℝ)^(2*r+5) := by
  have hh : slice n z 1 1 = rough n z := by
    ext i
    simp [slice,Nat.ModEq,Nat.mod_one]
  simpa only [hh,Nat.cast_one,div_one,V] using
    bounds hz (by decide : 0 < 1) (by decide : Nat.Coprime 1 1) hr he n

end FiveCycle.MassClass
end

/- Upstream section MarkModel. -/
section
open scoped BigOperators Classical
open FiveCycle.PrimeMask FiveCycle.PrimeModel FiveCycle.ShortPair

namespace FiveCycle.MarkModel

set_option maxHeartbeats 650000 in
noncomputable def g (P : Finset ℕ) (p : ℕ) : ℝ :=
  (if p ∈ P then 2 else 1) * inv p

set_option maxHeartbeats 650000 in
noncomputable def E (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - 1/((p:ℝ)-1))

set_option maxHeartbeats 650000 in
private theorem factor (p : ℕ) (hp : 5 ≤ p) :
    1 - 2*inv p = (1 - inv p)*(1 - 1/((p:ℝ)-1)) := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (p:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have h1 : (p:ℝ)-1 ≠ 0 := ne_of_gt (by linarith)
  unfold inv
  field_simp [h0, h1]
  ring

set_option maxHeartbeats 650000 in
theorem model_eq {P : Finset ℕ} {z : ℕ} (hsub : P ⊆ mask 1 z)
    (hP : ∀ p ∈ P, 5 ≤ p) :
    model (mask 1 z) (g P) = MassClass.V z * E P := by
  let S := mask 1 z
  let f (p : ℕ) := if p ∈ P then 1 - 1/((p:ℝ)-1) else 1
  have hfilter : S.filter (fun p => p ∈ P) = P := by
    ext p
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hp => ⟨hsub hp, hp⟩⟩
  have he : E P = ∏ p ∈ S, f p := by
    unfold f
    rw [← Finset.prod_filter, hfilter, E]
  change model S (g P) = model S inv * E P
  rw [he, model, model, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ P
  · simpa only [g, f, if_pos hp] using factor p (hP p hp)
  · simp only [g, f, if_neg hp, one_mul, mul_one]

set_option maxHeartbeats 650000 in
theorem limits {P : Finset ℕ} {z p : ℕ} (hP : ∀ q ∈ P, 5 ≤ q) (hp : p ∈ mask 1 z) :
    0 ≤ g P p ∧ g P p ≤ 1/2 ∧ g P p ≤ 3/(p:ℝ) := by
  by_cases h : p ∈ P
  · have hp5 : (5:ℝ) ≤ p := by exact_mod_cast (hP p h)
    have hp0 : (0:ℝ) < p := by linarith
    rw [g, if_pos h, inv, ← mul_div_assoc, mul_one]
    exact ⟨div_nonneg (by norm_num) hp0.le,
      (div_le_iff₀ hp0).mpr (by linarith),
      div_le_div_of_nonneg_right (by norm_num) hp0.le⟩
  · simpa only [g, if_neg h, one_mul] using PrimeMask.limits hp

set_option maxHeartbeats 650000 in
theorem E_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, 5 ≤ p) : 0 ≤ E P := by
  unfold E
  refine Finset.prod_nonneg fun p hp => ?_
  have h : (5:ℝ) ≤ p := by exact_mod_cast (hP p hp)
  exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))

end FiveCycle.MarkModel
end

/- Upstream section MarkCost. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt FiveCycle.ShortCount

namespace FiveCycle.MarkCost

open FiveCycle.MarkSplit FiveCycle.PrimeModel FiveCycle.MarkModel

variable {V P : Finset ℕ} {v A B : ℕ}

set_option maxHeartbeats 850000 in
theorem identity (V P : Finset ℕ) (d : ℝ) :
    d * (∏ p ∈ V, g P p) =
      ∑ _T ∈ (V ∩ P).powerset, d * ∏ p ∈ V, inv p := by
  have he : V.filter (fun p => p ∈ P) = V ∩ P := by ext; simp
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  unfold g
  rw [Finset.prod_mul_distrib,← Finset.prod_filter,he,Finset.prod_const]
  ring

set_option maxHeartbeats 850000 in
theorem bound (hab : A ≤ B) (hp : Primes V) (hv : ∀ p ∈ P, ¬p ∣ v) :
    |price (Finset.Ioc A B) (fun _ => 1) (bad P v) V -
      ((B:ℝ)-A) * ∏ p ∈ V, g P p| ≤ (modulus V:ℝ) := by
  rw [MarkSplit.split,identity,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (T : Finset ℕ) (ht : T ∈ (V ∩ P).powerset) :
      |cost (Finset.Ioc A B) v V T - ((B:ℝ)-A) * ∏ p ∈ V, inv p| ≤ 1 := by
    have hh := Finset.mem_powerset.mp ht
    exact MarkFiber.bound hab hp (fun _ h => (Finset.mem_inter.mp (hh h)).1)
      (fun p h => hv p (Finset.mem_inter.mp (hh h)).2)
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_powerset,Nat.cast_le]
  have hl : (V ∩ P).card ≤ V.card := Finset.card_le_card Finset.inter_subset_left
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p h => (hp p h).two_le

end FiveCycle.MarkCost
end

/- Upstream section MarkSieve. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt FiveCycle.ShortCount

namespace FiveCycle.MarkSieve

open FiveCycle.ShortJoin FiveCycle.ShortPair FiveCycle.ShortSieve FiveCycle.PrimeMask FiveCycle.MarkSplit FiveCycle.MarkModel

variable {P : Finset ℕ} {v A B z M : ℕ}

set_option maxHeartbeats 850000 in
theorem error (s : Pack (mask 1 z) M z) (hab : A ≤ B) (hv : ∀ p ∈ P, ¬p ∣ v) :
    err s.U (price (Finset.Ioc A B) (fun _ => 1) (bad P v))
      (g P) ((B:ℝ)-A) ≤ (M:ℝ)^2 := by
  calc
    _ ≤ ∑ _V ∈ s.U, (M:ℝ) := by
      refine Finset.sum_le_sum fun V hV => ?_
      have hp : Primes V := fun p h => (prime 1 z) p (s.iu _ hV h)
      exact (MarkCost.bound hab hp hv).trans (Nat.cast_le.mpr (s.lu _ hV))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (PrimeSift.length s (prime 1 z))) (Nat.cast_nonneg _)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
theorem bound (hab : A ≤ B) (hz : 1 ≤ z) (hsub : P ⊆ mask 1 z)
    (hP : ∀ p ∈ P, 5 ≤ p) (hv : ∀ p ∈ P, ¬p ∣ v) :
    count (Finset.Ioc A B) (fun _ => 1) (bad P v) (mask 1 z) ≤
      2 * ((B:ℝ)-A) * MassClass.V z * E P + (z:ℝ)^880 := by
  obtain ⟨s,h,herr⟩ := uniform z hz (mask 1 z) (prime 1 z) (fun _ hr => (mem.mp hr).2.1)
    218 ⟨109,rfl⟩ (g P) (fun _ hr => MarkModel.limits hP hr)
  have he := SieveMain.fee_le (by decide : 217 ≤ 218)
  have hn := sub_nonneg.mpr (Nat.cast_le.mpr hab : (A:ℝ) ≤ B)
  have hg (r) (hr : r ∈ mask 1 z) : 0 ≤ g P r ∧ g P r ≤ 1 :=
    ⟨(MarkModel.limits hP hr).1,(MarkModel.limits hP hr).2.1.trans (by norm_num)⟩

  have hh := (estimate s h herr (by linarith only [he]) hg hn
    (Finset.Ioc A B) (fun _ => 1) (fun _ _ => zero_le_one) (bad P v)).2
  have hp : 0 ≤ model (mask 1 z) (g P) :=
    Finset.prod_nonneg fun r hr => sub_nonneg.mpr (hg r hr).2
  have hdiv : model (mask 1 z) (g P) / (1 - ShortTail.fee 218) ≤ 2 * model (mask 1 z) (g P) := by
    rw [div_le_iff₀ (by linarith only [he])]
    nlinarith only [mul_le_mul_of_nonneg_right he hp]
  refine hh.trans (add_le_add ((mul_le_mul_of_nonneg_left hdiv hn).trans_eq ?_)
    ((error s hab hv).trans_eq ?_))
  · rw [MarkModel.model_eq hsub hP]
    ring
  · rw [Nat.cast_pow,← pow_mul]

end FiveCycle.MarkSieve
end

/- Upstream section MassGrid. -/
section
open FiveCycle.BoxDyadic

namespace FiveCycle.MassGrid

set_option maxHeartbeats 650000 in
theorem widths {s m u p L : ℕ} (hs : 100 ≤ s) (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hu : 1 ≤ u) (hm : 4*p*L*u ≤ m) :
    m ≤ left s m ∧ 3*m + left s m ≤ right s m ∧
      bits s m < left s m * (4*s+1) ∧
      right s m * (2*s) + m + u + 1 ≤ bits s m ∧
      (p*u+u)*L ≤ m ∧ m + 1 ≤ bits s m := by
  have hw : (p*u+u)*L ≤ m := calc
    _ = (p+1)*u*L := by ring
    _ ≤ (4*p)*u*L :=
      Nat.mul_le_mul_right L (Nat.mul_le_mul_right u (show p+1 ≤ 4*p by omega))
    _ = 4*p*L*u := by ring
    _ ≤ m := hm
  have hum : u ≤ m := calc
    _ ≤ p*u+u := Nat.le_add_left _ _
    _ ≤ (p*u+u)*L := Nat.le_mul_of_pos_right _ hL
    _ ≤ m := hw
  have hmpos : 0 < m := hu.trans hum
  have hsm : m ≤ s*m := Nat.le_mul_of_pos_left _ (by omega)
  have hssm : 100 * (s*m) ≤ s*s*m := by
    rw [mul_assoc s]
    exact Nat.mul_le_mul_right _ hs
  have hleft : left s m + 9*m = 12*s*m := by
    unfold left
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hright : right s m + 3*m = 12*s*m := by
    unfold right
    rw [mul_comm m, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hslack : right s m * (2*s) + 6*(s*m) = bits s m := by
    unfold bits
    nlinarith only [congrArg (fun x => x*s) hright]
  refine ⟨?_, ?_, ?_, ?_, hw, ?_⟩
  · linarith only [hsm, hleft]
  · linarith only [hleft, hright]
  · unfold bits
    nlinarith only [hleft, congrArg (fun x => x*s) hleft, hssm, hsm, hmpos]
  · omega
  · calc
      m + 1 ≤ 24 * (s*s*m) := by omega
      _ = bits s m := by unfold bits; ring

set_option maxHeartbeats 650000 in
theorem ramp {K w p u m : ℕ} (hK : 1 ≤ K) (hw : 1 ≤ w) (hu : 4*p+3 ≤ u)
    (hl : w*u ≤ m) (hh : m < w*(u+1)) :
    4*K*w*(p*u) ≤ (4*p+1)*(K*m-1) ∧
      (4*p+3)*(K*m) ≤ 4*K*w*(p*u+u) := by
  have hfloor := Nat.mul_le_mul_left K hl
  have huK : u ≤ K*(w*u) :=
    (Nat.le_mul_of_pos_left u hw).trans (Nat.le_mul_of_pos_left _ hK)
  have hKm : 1 ≤ K*m := by omega
  have hpay : 4*K*w*(p*u) + (4*p+1) ≤ (4*p+1)*(K*m) := calc
    _ ≤ 4*K*w*(p*u) + K*(w*u) := Nat.add_le_add_left (by omega) _
    _ = (4*p+1)*(K*(w*u)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hfloor
  have hsub : (4*p+1)*(K*m-1) + (4*p+1) = (4*p+1)*(K*m) := by
    simpa only [mul_add, mul_one] using congrArg (fun x => (4*p+1)*x) (Nat.sub_add_cancel hKm)
  refine ⟨by omega, ?_⟩
  calc
    _ ≤ (4*p+3)*(K*(w*(u+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh.le)
    _ = K*w*((4*p+3)*u + (4*p+3)) := by ring
    _ ≤ K*w*((4*p+3)*u + u) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hu _)
    _ = _ := by ring

end FiveCycle.MassGrid
end

/- Upstream section MassProgression. -/
section
open scoped BigOperators Classical
open FiveCycle.ShortPair FiveCycle.PrimeModel FiveCycle.PrimeMask FiveCycle.MassClass
open FiveCycle.MassRough FiveCycle.ShortTail

namespace FiveCycle.MassProgression

variable {q d z r a : ℕ}

set_option maxHeartbeats 850000 in
theorem convert (hq : 0 < q) (hz : q ≤ z)
    (hd : ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ d) :
    model (mask (q*d) z) inv * q.totient = q * V z := by
  have he : mask 1 z = mask (q*d) z ∪ q.primeFactors := by
    ext p
    rw [Finset.mem_union,mem,mem,Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp,hl,_⟩
      by_cases h : p ∣ q
      · exact Or.inr ⟨hp,h,hq.ne'⟩
      exact Or.inl ⟨hp,hl,fun hm => (hp.dvd_mul.mp hm).elim h (hd p hp hl)⟩
    · rintro (⟨hp,hl,_⟩|⟨hp,hu,_⟩)
      · exact ⟨hp,hl,hp.not_dvd_one⟩
      exact ⟨hp,(Nat.le_of_dvd hq hu).trans hz,hp.not_dvd_one⟩
  have hs : Disjoint (mask (q*d) z) q.primeFactors := Finset.disjoint_left.mpr
    fun _ h hh => (mem.mp h).2.2 (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hh) _)
  rw [totient,V,he,model,model,model,Finset.prod_union hs]
  ring

set_option maxHeartbeats 850000 in
noncomputable def hits (n z q a d : ℕ) :=
  ∑ i ∈ rough n z, if Nat.ModEq q i a ∧ d ∣ i-1 then (1:ℝ) else 0

set_option maxHeartbeats 850000 in
theorem bounds (hq : 0 < q) (hz : q ≤ z) (ha : Nat.Coprime a q)
    (hd : ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ d) (hd' : 0 < d)
    (hr : Even r) (he : fee r < 1) (n : ℕ) :
    n/(q.totient:ℝ) * (1/(d:ℝ)) * ((1-fee r) * V z) - (z:ℝ)^(2*r+5) ≤
      hits n z q a d ∧
    hits n z q a d ≤
      n/(q.totient:ℝ) * (1/(d:ℝ)) * (V z / (1-fee r)) + (z:ℝ)^(2*r+5) := by
  have hc : Nat.Coprime q d := by
    by_contra hf
    obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hf
    exact hd p hp ((Nat.le_of_dvd hq h1).trans hz) h2
  obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder hc a 1
  have hcop : Nat.Coprime b (q*d) :=
    Nat.Coprime.mul_right (hb.gcd_eq.trans ha) (hb'.gcd_eq.trans (Nat.gcd_one_left _))
  have hs : hits n z q a d = ((slice n z (q*d) b).card:ℝ) := by
    rw [hits,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    congr 2
    ext i
    simp only [slice,Finset.mem_filter]
    refine and_congr_right fun hi => ?_
    have hl := (Nat.zero_le n).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1).1
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc,← Nat.modEq_iff_dvd' hl]
    exact and_congr ⟨fun h => h.trans hb.symm,fun h => h.trans hb⟩
      ⟨fun h => h.symm.trans hb'.symm,fun h => (h.trans hb').symm⟩
  have ht := Nat.totient_pos.mpr hq
  have hf : n/(↑(q*d:ℕ):ℝ) * model (mask (q*d) z) inv =
      n/(q.totient:ℝ) * (1/(d:ℝ)) * V z := by
    rw [Nat.cast_mul]
    field_simp
    linarith only [congrArg (fun x : ℝ => n*x) (convert hq hz hd)]
  have hw := MassClass.bounds (hq.trans_le hz) (Nat.mul_pos hq hd') hcop hr he n
  rw [mul_left_comm (↑n / ↑(q*d:ℕ):ℝ), hf,← mul_div_assoc _ _ (1-fee r),hf] at hw
  rw [hs,mul_left_comm _ (1-fee r),← mul_div_assoc _ _ (1-fee r)]
  exact hw

end FiveCycle.MassProgression
end

/- Upstream section MassSlots. -/
section
open scoped BigOperators Classical
open FiveCycle.BoxDyadic FiveCycle.BoxWeight FiveCycle.MassClass FiveCycle.MassRough
open FiveCycle.MassProgression FiveCycle.MassBox FiveCycle.ShortTail

namespace FiveCycle.MassSlots

variable {s m z r : ℕ}

set_option maxHeartbeats 850000 in
theorem sum_hits (s m n z : ℕ) :
    (∑ i ∈ rough n z, F s m i) =
      ∑ v : Slots (choices s m) (2*s), hits n z 240240 116117 (base v) := by
  unfold hits
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F,formula]
  by_cases h : i % 240240 = 116117
  · have hh : Nat.ModEq 240240 i 116117 := h
    simp only [if_pos h,hh,true_and]
  have hh : ¬ Nat.ModEq 240240 i 116117 := h
  simp [hh,h]

set_option maxHeartbeats 850000 in
theorem bounds (hz : 240240 ≤ z) (hu : z ≤ 2^left s m) (hr : Even r)
    (he : fee r < 1) (n : ℕ) :
    n * center s m * ((1-fee r) * V z) - BoxPrime.mass s m * D s m * (z:ℝ)^(2*r+5)
      ≤ (∑ i ∈ rough n z, F s m i) ∧
    (∑ i ∈ rough n z, F s m i) ≤
      n * center s m * (V z / (1-fee r)) + BoxPrime.mass s m * D s m * (z:ℝ)^(2*r+5) := by
  let A := choices s m
  let k := 2*s
  have hc (v : Slots A k) : 0 < base v :=
    Finset.prod_pos fun i _ => (Finset.mem_filter.mp (v i).property).2.pos
  have hD (v : Slots A k) : base v ≤ D s m := by
    have hh : base v ≤ ∏ _i : Fin k, 2^right s m :=
      Finset.prod_le_prod' fun i _ =>
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp (v i).property).1).2
    simpa [k,D,pow_mul] using hh
  have hd (v : Slots A k) (p : ℕ) (hp : p.Prime) (hl : p ≤ z) : ¬p ∣ base v := by
    intro hh
    obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => (v i).val)).mp hh
    obtain ⟨hb,hp'⟩ := Finset.mem_filter.mp (v i).property
    rw [(Nat.prime_dvd_prime_iff_eq hp hp').mp hi] at hl
    exact (not_lt.mpr (hl.trans hu)) (Finset.mem_Ioc.mp hb).1
  have hh (v : Slots A k) :=
    MassProgression.bounds (by decide : 0 < 240240) hz
      (by decide : Nat.Coprime 116117 240240) (hd v) (hc v) hr he n
  have hcost (v : Slots A k) : (z:ℝ)^(2*r+5) ≤
      1/(base v:ℝ) * D s m * (z:ℝ)^(2*r+5) := by
    apply le_mul_of_one_le_left (by positivity)
    rw [one_div,inv_mul_eq_div,one_le_div (by exact_mod_cast hc v)]
    exact_mod_cast hD v
  have heq : n * center s m = n/(↑(Nat.totient 240240):ℝ) * BoxPrime.mass s m := by
    rw [MassBox.phi,center]; push_cast; ring
  rw [heq,sum_hits]
  unfold BoxPrime.mass mass
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact ⟨Finset.sum_le_sum fun v _ => (sub_le_sub_left (hcost v) _).trans (hh v).1,
    Finset.sum_le_sum fun v _ => (hh v).2.trans (add_le_add le_rfl (hcost v))⟩

end FiveCycle.MassSlots
end

/- Upstream section MassBand. -/
section
open scoped BigOperators Classical
open FiveCycle.PrimeMask FiveCycle.ShortPair FiveCycle.PrimeModel

namespace FiveCycle.MassBand

set_option maxHeartbeats 650000 in
private theorem product_loss {S : Finset ℕ} {f : ℕ → ℝ}
    (h : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1) :
    1 - model S f ≤ ∑ p ∈ S, f p := by
  induction S using Finset.induction_on with
  | empty => simp [model]
  | @insert p S hp ih =>
    have hp0 := (h p (Finset.mem_insert_self _ _)).1
    have hs (q : ℕ) (hq : q ∈ S) := h q (Finset.mem_insert_of_mem hq)
    have hprod : model S f ≤ 1 := by
      unfold model
      calc
        _ ≤ ∏ _q ∈ S, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun q hq => sub_nonneg.mpr (hs q hq).2)
            (fun q hq => sub_le_self _ (hs q hq).1)
        _ = 1 := Finset.prod_const_one
    rw [model, Finset.prod_insert hp, Finset.sum_insert hp]
    change 1 - (1 - f p) * model S f ≤ f p + ∑ q ∈ S, f q
    calc
      _ = f p * model S f + (1 - model S f) := by ring
      _ ≤ f p * 1 + ∑ q ∈ S, f q := add_le_add (mul_le_mul_of_nonneg_left hprod hp0) (ih hs)
      _ = _ := by rw [mul_one]

set_option maxHeartbeats 650000 in
theorem upper (t j : ℕ) (ht : 1 < t) :
    model (mask 1 t) inv - model (mask 1 (t * 2^j)) inv ≤
      model (mask 1 t) inv * ((j : ℝ) * (3528 / Real.log t)) := by
  let A := mask 1 t
  let B := mask 1 (t * 2^j)
  have htB : t ≤ t * 2^j := Nat.le_mul_of_pos_right _ (by positivity)
  have hab : A ⊆ B := by
    intro p hp
    obtain ⟨hpp, hpt, hp1⟩ := PrimeMask.mem.mp hp
    exact PrimeMask.mem.mpr ⟨hpp, hpt.trans htB, hp1⟩
  have hmodel : model B inv = model A inv * model (B \ A) inv := by
    calc
      _ = model (A ∪ (B \ A)) inv := by rw [Finset.union_comm, Finset.sdiff_union_of_subset hab]
      _ = _ := by simp only [model, Finset.prod_union Finset.disjoint_sdiff]
  have hBounds : ∀ p ∈ B \ A, 0 ≤ inv p ∧ inv p ≤ 1 := fun p hp =>
    ⟨(limits (Finset.mem_sdiff.mp hp).1).1,
      (limits (Finset.mem_sdiff.mp hp).1).2.1.trans (by norm_num)⟩
  have hSeries : (∑ p ∈ B \ A, inv p) ≤ (j : ℝ) * (3528 / Real.log t) := by
    have h := PrimeBand.upper (Z := t) (m := 1) (S := B \ A) 0 ht (by decide)
      (by simpa using ht.le) j (by
        intro p hp
        obtain ⟨hpB, hpA⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hpp, hpt, hp1⟩ := PrimeMask.mem.mp hpB
        have hlt : t < p := lt_of_not_ge fun h => hpA (PrimeMask.mem.mpr ⟨hpp, h, hp1⟩)
        exact ⟨hpp, hlt, hpt, Nat.modEq_one⟩)
    simpa [inv] using h
  have hA : 0 ≤ model A inv := by
    unfold model
    exact Finset.prod_nonneg fun p hp =>
      sub_nonneg.mpr ((limits hp).2.1.trans (by norm_num))
  change model A inv - model B inv ≤ _
  calc
    _ = model A inv * (1 - model (B \ A) inv) := by rw [hmodel]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((product_loss hBounds).trans hSeries) hA

end FiveCycle.MassBand
end

/- Upstream section MassDyad. -/
section
open scoped BigOperators Classical
open Filter

namespace FiveCycle.MassDyad

set_option maxHeartbeats 650000 in
private def interval (n : ℕ) : Finset ℕ := (Finset.Ioc n (2*n)).filter Nat.Prime

set_option maxHeartbeats 650000 in
private theorem central_bound {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^Nat.sqrt (2*n) * 4^(2*n/3) * (2*n)^(interval n).card := by
  let S := (Finset.range (2*n/3+1)).filter Nat.Prime
  let T := interval n
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  have hn₀ : 0 < 2*n := by omega
  have hS : S ⊆ Finset.range (2*n+1) := by
    intro p hp
    have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_range.mpr (by omega)
  have hT : T ⊆ Finset.range (2*n+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
  have hdis : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hpt
    have hs := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have ht := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpt).1).1
    omega
  have hsplit : n.centralBinom = (∏ p ∈ S, f p) * ∏ p ∈ T, f p := by
    rw [← Finset.prod_union hdis, ← n.prod_pow_factorization_centralBinom]
    symm
    apply Finset.prod_subset (Finset.union_subset hS hT)
    intro q hq hnot
    by_cases hqp : q.Prime
    · have hqsmall : q ≤ n := by
        by_contra! h
        exact hnot (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨h, Nat.le_of_lt_succ (Finset.mem_range.mp hq)⟩, hqp⟩)))
      have hqlarge : 2*n < 3*q := by
        by_contra! h
        have hle : q ≤ 2*n/3 := by omega
        exact hnot (Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hqp⟩)))
      simp only [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hqsmall hqlarge,
        pow_zero]
    · simp [f, Nat.factorization_eq_zero_of_not_prime n.centralBinom hqp]
  have hsmall : (∏ p ∈ S, f p) ≤ (2*n)^Nat.sqrt (2*n) * 4^(2*n/3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2*n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' (fun p _ => show f p ≤ 2*n from
        Nat.pow_factorization_choose_le hn₀)).trans ?_
      have hsub : S.filter (fun p => p ≤ Nat.sqrt (2*n)) ⊆ Finset.Icc 1 (Nat.sqrt (2*n)) := by
        intro p hp
        obtain ⟨hs, hle⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hs).2.one_le, hle⟩
      have hc : (S.filter fun p => p ≤ Nat.sqrt (2*n)).card ≤ Nat.sqrt (2*n) :=
        (Finset.card_le_card hsub).trans_eq (by simp)
      rw [Finset.prod_const]
      exact Nat.pow_le_pow_right hn₀ hc
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (Finset.prod_le_prod' (g := fun p : ℕ => p) (fun p hp => ?_)).trans ?_
      · obtain ⟨hs, hgt⟩ := Finset.mem_filter.mp hp
        have hp' := (Finset.mem_filter.mp hs).2
        have he := Nat.factorization_choose_le_one (k := n) (Nat.sqrt_lt'.mp (not_le.mp hgt))
        exact (Nat.pow_le_pow_right hp'.pos he).trans_eq (pow_one _)
      · exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
          (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
  have hlarge : (∏ p ∈ T, f p) ≤ (2*n)^T.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    obtain ⟨hpI, hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hpI
    have he : 2*n < p^2 := by
      rw [pow_two]
      have hh := Nat.mul_le_mul (show 2 ≤ p by omega) (show n+1 ≤ p by omega)
      omega
    exact ((Nat.pow_le_pow_right hp'.pos (Nat.factorization_choose_le_one he)).trans_eq
      (pow_one _)).trans hhi
  rw [hsplit]
  exact Nat.mul_le_mul hsmall hlarge

set_option maxHeartbeats 650000 in
private theorem log_error {n : ℕ} (hn : (200 : ℕ)^4 ≤ n) :
    Real.log (n : ℝ) + (Nat.sqrt (2*n) : ℝ)*Real.log (↑(2*n : ℕ) : ℝ) ≤ (n : ℝ)/12 := by
  let q : ℝ := ↑(2*n : ℕ)
  let z := Real.sqrt (Real.sqrt q)
  have hq : q = 2*(n : ℝ) := by dsimp [q]; push_cast; rfl
  have hn₁ : (200 : ℝ)^4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hq₁ : (200 : ℝ)^4 ≤ q := by rw [hq]; linarith
  have hz₀ : 0 ≤ z := Real.sqrt_nonneg _
  have hz₂ : z^2 = Real.sqrt q := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hz₄ : z^4 = q := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hz₂, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hz : (200 : ℝ) ≤ z :=
    (pow_le_pow_iff_left₀ (by norm_num) hz₀ (by decide : (4 : ℕ) ≠ 0)).mp (hq₁.trans_eq hz₄.symm)
  have hlogq : Real.log q ≤ 4*z := by
    rw [← hz₄, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show 0 < z by linarith)]
  have hlogn : Real.log (n : ℝ) ≤ 4*z :=
    (Real.log_le_log (by linarith : 0 < (n : ℝ)) (by rw [hq]; linarith)).trans hlogq
  have hsqrt : (Nat.sqrt (2*n) : ℝ) ≤ z^2 := by
    rw [hz₂]
    exact Real.nat_sqrt_le_real_sqrt
  have hqlog₀ : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hz₃ : z ≤ z^3 := le_self_pow₀ (by linarith) (by decide)
  have hlarge : 8*z^3 ≤ (n : ℝ)/12 := by
    have h := mul_le_mul_of_nonneg_right hz (pow_nonneg hz₀ 3)
    rw [← pow_succ', hz₄, hq] at h
    linarith only [h, pow_nonneg hz₀ 3]
  change Real.log (n : ℝ) + (Nat.sqrt (2*n) : ℝ)*Real.log q ≤ _
  calc
    _ ≤ 4*z+z^2*(4*z) := add_le_add hlogn (mul_le_mul hsqrt hlogq hqlog₀ (sq_nonneg _))
    _ = 4*z+4*z^3 := by ring
    _ ≤ 8*z^3 := by linarith only [hz₃]
    _ ≤ _ := hlarge

set_option maxHeartbeats 650000 in
theorem lower : ∀ᶠ n : ℕ in atTop,
    (n : ℝ)/4 ≤ Real.log (↑(2*n : ℕ) : ℝ)*(((Finset.Ioc n (2*n)).filter Nat.Prime).card : ℝ) := by
  filter_upwards [eventually_ge_atTop ((200 : ℕ)^4)] with n hn
  have hn' : 2 < n := (by norm_num : 2 < (200 : ℕ)^4).trans_le hn
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc₀ : (0 : ℝ) < n.centralBinom := Nat.cast_pos.mpr (Nat.centralBinom_pos n)
  have hq₀ : (0 : ℝ) < (↑(2*n : ℕ) : ℝ) := by positivity
  have hlo : (4 : ℝ)^n ≤ (n : ℝ)*(n.centralBinom : ℝ) := by
    exact_mod_cast (Nat.four_pow_lt_mul_centralBinom n (by omega)).le
  have hloglo := Real.log_le_log (by positivity) hlo
  rw [Real.log_pow, Real.log_mul hn₀.ne' hc₀.ne'] at hloglo
  have hup : (n.centralBinom : ℝ) ≤ (↑(2*n : ℕ) : ℝ)^Nat.sqrt (2*n) *
      (4 : ℝ)^(2*n/3 : ℕ) * (↑(2*n : ℕ) : ℝ)^(interval n).card := by
    exact_mod_cast central_bound hn'
  have hlogup := Real.log_le_log hc₀ hup
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    at hlogup
  simp only [Real.log_pow] at hlogup
  have h4 : 1 ≤ Real.log 4 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num at h ⊢
    linarith
  have hdiv : (↑(2*n/3 : ℕ) : ℝ) ≤ 2*(n : ℝ)/3 := by
    calc
      _ ≤ (↑(2*n : ℕ) : ℝ)/3 := Nat.cast_div_le
      _ = _ := by push_cast; rfl
  have hc := mul_le_mul_of_nonneg_right hdiv (show 0 ≤ Real.log 4 by linarith)
  have hmargin := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (n : ℝ)/3 by positivity)
  have he := log_error hn
  change _ ≤ Real.log (↑(2*n : ℕ) : ℝ)*((interval n).card : ℝ)
  linarith only [hloglo, hlogup, hc, hmargin, he]

end FiveCycle.MassDyad
end

/- Upstream section MassCriterion. -/
section
open scoped BigOperators Classical
open Filter
open FiveCycle.BoxDyadic (X)

namespace FiveCycle.MassCriterion

open FiveCycle.MassBox FiveCycle.MassRough

variable {s m n z t : ℕ} {M : ℝ} {G : ℕ → ℝ}

set_option maxHeartbeats 850000 in
def Gap (s m n z t : ℕ) :=
  -(center s m/64) ≤ scale n*((∑ p ∈ rough n z, F s m p) - center s m*(rough n t).card)

set_option maxHeartbeats 850000 in
def Price (s m n z : ℕ) (M : ℝ) :=
  scale n * (2*((↑(2*n+1:ℕ):ℝ)+1)/z*M) ≤ center s m/64

set_option maxHeartbeats 850000 in
structure Smooth (s m n z t : ℕ) (G : ℕ → ℝ) : Prop where
  range : ∀ i ∈ rough n t \ primes n, 0 ≤ G i ∧ G i ≤ 1
  full : ∀ i ∈ rough n z \ primes n, Squarefree i → G i = 1
  signed : scale n*(∑ i ∈ rough n t \ primes n, G i*(F s m i-center s m)) ≤ center s m/16

set_option maxHeartbeats 850000 in
structure Ready (s m n z t : ℕ) (M : ℝ) : Prop where
  dyad : X s m = 2*n
  large : 0 < n
  lo : 2 ≤ t
  order : t ≤ z
  hi : z ≤ n
  pos : 0 ≤ M
  cap : ∀ i ∈ rough n z, F s m i ≤ M
  square : Price s m n z M
  sieve : Gap s m n z t

set_option maxHeartbeats 850000 in
theorem lower (h : Ready s m n z t M) (hg : Smooth s m n z t G)
    (hp : (n:ℝ)/4 ≤ Real.log (↑(2*n:ℕ):ℝ)*((primes n).card:ℝ)) :
    BoxPrime.Lower (1/737280) s m := by
  have hn := h.large
  have hc : 0 ≤ center s m := by
    unfold center BoxPrime.mass BoxWeight.mass
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  have hw (i) (_hi : i ∈ rough n t) : 0 ≤ F s m i := by
    unfold F BoxWeight.weight
    split <;> positivity
  have hu := MassRough.bound (h.lo.trans h.order) h.order hw h.pos h.cap
    (fun i hi => (hg.range i hi).1) hg.full
  have hs : 0 ≤ scale n := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega))) (Nat.cast_nonneg _)
  apply MassBox.lower hn h.dyad
  refine MassSqueeze.bound (prime_subset h.hi) (prime_subset (h.order.trans h.hi))
    hc ?_ h.sieve ?_ (fun i hi => (hg.range i hi).2) hg.signed le_rfl
  · rw [scale,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hp]
  · have hh := mul_le_mul_of_nonneg_left hu hs
    rw [mul_add] at hh
    exact hh.trans (add_le_add le_rfl h.square)

set_option maxHeartbeats 850000 in
theorem eventual (s : ℕ) :
    ∀ᶠ m : ℕ in atTop, 0 < s → ∀ {n z t M G}, Ready s m n z t M →
      Smooth s m n z t G → BoxPrime.Lower (1/737280) s m := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 MassDyad.lower
  filter_upwards [eventually_ge_atTop (2*N)] with m hm
  intro hs n z t M G h hg
  have hl : m ≤ BoxDyadic.bits s m := Nat.le_mul_of_pos_left _ (by positivity)
  have hu : BoxDyadic.bits s m < 2*n := by rw [← h.dyad]; exact Nat.lt_two_pow_self
  exact lower h hg (hN n (by omega))

end FiveCycle.MassCriterion
end

/- Upstream section MassGap. -/
section
open scoped BigOperators Classical
open FiveCycle.MassClass FiveCycle.MassRough FiveCycle.MassBox FiveCycle.ShortTail
open FiveCycle.BoxDyadic (D left)

namespace FiveCycle.MassGap

variable {s n m z r j t : ℕ}

set_option maxHeartbeats 850000 in
theorem loss (ht : 1 < t) (hz : z = t * 2^j) (he : fee r ≤ 1/2) :
    Real.log t * (V t/(1-fee r) - (1-fee r)*V z) ≤
      3 * fee r + (j:ℝ)*(3528 / Real.log t) := by
  have hp : 0 ≤ V t := Finset.prod_nonneg fun p h =>
    sub_nonneg.mpr (le_trans (PrimeMask.limits h).2.1 (by norm_num))
  have hl := Real.log_pos (show (1:ℝ) < t by exact_mod_cast ht)
  have hc : Real.log t * V t ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (Real.log_le_log (by positivity) (show (t:ℝ) ≤ t+1 by linarith)) hp)
      (PrimeMask.full ht.le (PrimeMask.prime 1 t) ?_)
    exact fun p h h' => PrimeMask.mem.mpr ⟨h,h',h.not_dvd_one⟩
  have hu : V t/(1-fee r) ≤ (1+2*fee r)*V t := by
    rw [div_le_iff₀ (by linarith)]
    have hh : 1 ≤ (1+2*fee r)*(1-fee r) := by
      nlinarith only [mul_nonneg (show 0 ≤ fee r by unfold fee; positivity)
        (sub_nonneg.mpr he)]
    linarith only [mul_le_mul_of_nonneg_right hh hp]
  let b := (j:ℝ)*(3528 / Real.log t)
  have hb : 0 ≤ b := by unfold b; positivity
  have hf : 0 ≤ fee r := by unfold fee; positivity
  have hd : V t - V z ≤ V t*b := by rw [hz]; exact MassBand.upper t j ht
  have hh : V t/(1-fee r) - (1-fee r)*V z ≤ V t*(3*fee r + b) := by
    linarith only [hu,mul_le_mul_of_nonneg_left hd
      (show 0 ≤ 1-fee r by linarith),mul_nonneg hf (mul_nonneg hp hb)]
  refine le_trans (mul_le_mul_of_nonneg_left hh hl.le) ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hc

set_option maxHeartbeats 850000 in
theorem finite {u x c a b e v w p q : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c)
    (ha : x*c*((1-e)*v) - c*p ≤ a) (hb : b ≤ x*(w/(1-e)) + q)
    (hl : u*x*(w/(1-e)-(1-e)*v) ≤ 1/128) (hd : u*(p+q) ≤ 1/128) :
    -(c/64) ≤ u*(a-c*b) := by
  have h := mul_le_mul_of_nonneg_left (sub_le_sub ha (mul_le_mul_of_nonneg_left hb hc)) hu
  linarith only [h,mul_le_mul_of_nonneg_left hl hc,mul_le_mul_of_nonneg_left hd hc]

set_option maxHeartbeats 850000 in
theorem gap (ht : 1 < t) (hz : z = t * 2^j) (hz' : 240240 ≤ z)
    (hu : z ≤ 2^left s m) (hr : Even r) (he : fee r ≤ 1/2) (hn : 0 < n)
    (hl : Real.log (↑(2*n:ℕ):ℝ) * (3 * fee r + (j:ℝ)*(3528 / Real.log t)) ≤
      Real.log t / 128)
    (hd : scale n * (46080 * D s m * (z:ℝ)^(2*r+5) + (t:ℝ)^(2*r+5)) ≤ 1/128) :
    MassCriterion.Gap s m n z t := by
  have he' : fee r < 1 := by linarith
  have ha := (MassSlots.bounds hz' hu hr he' n).1
  have hb := (MassClass.plain ht.le hr he' n).2
  have hc : 0 ≤ center s m := by
    unfold center BoxPrime.mass BoxWeight.mass
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  have hh := Real.log_nonneg (show (1:ℝ) ≤ ↑(2*n:ℕ) by exact_mod_cast (show 1 ≤ 2*n by omega))
  have hs : 0 ≤ scale n := div_nonneg hh (Nat.cast_nonneg _)
  refine finite hs hc (e := fee r) (v := V z) ?_ hb ?_ hd
  · rw [show center s m * (46080 * D s m * (z:ℝ)^(2*r+5)) =
        BoxPrime.mass s m * D s m * (z:ℝ)^(2*r+5) by unfold center; ring]
    exact ha
  · apply le_of_mul_le_mul_left _ (Real.log_pos (show (1:ℝ) < t by exact_mod_cast ht))
    rw [scale,div_mul_cancel₀ _ (by positivity),mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (loss ht hz he) hh).trans (by linarith only [hl])

end FiveCycle.MassGap
end

/- Upstream section MassFee. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.ShortTail

namespace FiveCycle.MassFee

set_option maxHeartbeats 850000 in
structure Choice (K r p : ℕ) : Prop where
  pos : 1 ≤ p
  even : Even r
  small : fee r ≤ 1/2
  cost : 8*(K:ℝ)*(↑(2*r+5:ℕ):ℝ)*(3*fee r+7056/p) ≤ 1/128

variable {K r p u m t n : ℕ}

set_option maxHeartbeats 850000 in
theorem choose (hK : 1 ≤ K) : ∃ r p : ℕ, Choice K r p := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (SieveDyadic.dominates (70000*K*Real.exp 216) 1)
  let r := 2*(N+1)
  let L := 2*r+5
  let p := 100000000*K*L
  have hr : 1 ≤ r := by unfold r; omega
  have hL : 1 ≤ L := by unfold L; omega
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hp : 1 ≤ p := by unfold p; exact Nat.mul_pos (Nat.mul_pos (by decide) hK) hL
  have h : 10000*(K:ℝ)*L*fee r ≤ 1 := by
    rw [fee,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    have hh := (hN r (by unfold r; omega)).trans
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) r)
    rw [pow_one] at hh
    have hu : (L:ℝ) ≤ 7*r := by exact_mod_cast (show L ≤ 7*r by unfold L; omega)
    linarith only [hh,mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ 10000*K*Real.exp 216)]
  have he : 0 ≤ fee r := by unfold fee; positivity
  have hf : 1 ≤ (K:ℝ)*L := one_le_mul_of_one_le_of_one_le hk hl
  refine ⟨r,p,hp,⟨N+1,two_mul _⟩,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hf he,h]
  · have hh : 8*(K:ℝ)*L*(7056/p) ≤ 1/256 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      unfold p
      push_cast
      linarith only [hf]
    change 8*(K:ℝ)*L*(3*fee r+7056/p) ≤ _
    linarith only [h,hh]

set_option maxHeartbeats 850000 in
theorem main (c : Choice K r p) (hu : 1 ≤ u)
    (hm : m ≤ 2*(4*p*(2*r+5))*u) (ht : t = 2^(p*u)) (hn : 2*n = 2^(K*m)) :
    Real.log (↑(2*n:ℕ):ℝ) * (3 * fee r + (u:ℝ)*(3528 / Real.log t)) ≤
      Real.log t / 128 := by
  let L := 2*r+5
  have hp := c.pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.log t = (p:ℝ)*u*Real.log 2 := by
    rw [ht,Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  have hpos : 0 < Real.log t := by rw [he]; positivity
  have hh : (u:ℝ)*(3528 / Real.log t) ≤ 7056/p := by
    rw [← mul_div_assoc,div_le_div_iff₀ hpos (by positivity),he]
    linarith only [mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.1
      (by positivity : 0 ≤ (p:ℝ)*u)]
  have hx : Real.log (↑(2*n:ℕ):ℝ) ≤ 8*(K:ℝ)*L*Real.log t := by
    rw [hn,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,he]
    have h : (m:ℝ) ≤ 2*(4*(p:ℝ)*L)*u := by exact_mod_cast hm
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ K*Real.log 2)]
  have hf : 0 ≤ fee r := by unfold fee; positivity
  refine le_trans (mul_le_mul hx (add_le_add le_rfl hh)
    (by positivity) (by positivity)) ?_
  have h : 8*(K:ℝ)*L*(3*fee r+7056/p) ≤ 1/128 := c.cost
  linarith only [mul_le_mul_of_nonneg_left h hpos.le]

end FiveCycle.MassFee
end

/- Upstream section MassData. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.MassBox FiveCycle.MassRough

namespace FiveCycle.MassData

set_option maxHeartbeats 850000 in
def K (s : ℕ) := 24*s*s
set_option maxHeartbeats 850000 in
def step (r p : ℕ) := 4*p*(2*r+5)
set_option maxHeartbeats 850000 in
def N (s m : ℕ) := 2^(bits s m-1)
set_option maxHeartbeats 850000 in
def lo (p u : ℕ) := 2^(p*u)
set_option maxHeartbeats 850000 in
def hi (p u : ℕ) := lo p u * 2^u
set_option maxHeartbeats 850000 in
noncomputable def capValue (s : ℕ) := (↑(4*s:ℕ):ℝ)^(2*s)

variable {s m u p r : ℕ}

set_option maxHeartbeats 850000 in
structure Facts (s m u p r : ℕ) : Prop where
  pos : 0 < N s m
  equal : X s m = 2*N s m
  zmin : 240240 ≤ hi p u
  tmin : 1 < lo p u
  order : lo p u ≤ hi p u
  zmax : hi p u ≤ N s m
  fits : hi p u ≤ 2^left s m
  exp : 2^u ≤ hi p u
  size : D s m * (hi p u)^(2*r+5) * 2^u ≤ N s m
  slots : m ≤ left s m
  width : 3*m + left s m ≤ right s m
  count : bits s m < left s m * (4*s+1)

set_option maxHeartbeats 850000 in
theorem bounds (hs : 100 ≤ s) (hp : 1 ≤ p) (hu : 18 ≤ u) (hm : step r p*u ≤ m) :
    Facts s m u p r := by
  obtain ⟨hl,hw,hc,hd,hz,hb⟩ :=
    MassGrid.widths hs hp (by omega : 1 ≤ 2*r+5) (by omega : 1 ≤ u) hm
  have he : hi p u = 2^(p*u+u) := by rw [hi,lo,pow_add]
  have hx : p*u+u ≤ m := (Nat.le_mul_of_pos_right _ (by omega : 0 < 2*r+5)).trans hz
  have hu' : 2^u ≤ hi p u := he.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u ≤ p*u+u)
  have ht : 1 < lo p u := one_lt_pow₀ (by decide : 1 < (2:ℕ))
    (Nat.mul_pos hp (by omega : 0 < u)).ne'
  refine ⟨by unfold N; positivity,?_,?_,ht,Nat.le_mul_of_pos_right _ (by positivity),
    ?_,?_,hu',?_,hl,hw,hc⟩
  · rw [X,N,mul_comm,← pow_succ,Nat.sub_add_cancel (by omega)]
  · exact le_trans (by decide : 240240 ≤ 2^18)
      ((Nat.pow_le_pow_right (by decide) hu).trans hu')
  · rw [he,N]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [he]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [D,N,he,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 850000 in
theorem cap (h : Facts s m u p r) (hm : 1 ≤ m)
    (i : ℕ) (hi' : i ∈ rough (N s m) (hi p u)) : F s m i ≤ capValue s := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hi').1
  rw [← h.equal] at hu
  have hn := h.pos
  have he : 1 < 2^left s m := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.ne_of_gt (hm.trans h.slots))
  have hx : X s m < (2^left s m)^(4*s+1) := by
    rw [X,← pow_mul]; exact Nat.pow_lt_pow_right (by decide) h.count
  rw [F]
  split
  · exact BoxWeight.cap (fun _ hp => (Finset.mem_filter.mp hp).2)
      (fun _ hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le) he hx
      (by omega) (by omega) _
  · unfold capValue; positivity

end FiveCycle.MassData
end

/- Upstream section MassCost. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MassBox
open FiveCycle.BoxDyadic (D)

namespace FiveCycle.MassCost

variable {K w m n s t z u L : ℕ} {M μ : ℝ}

set_option maxHeartbeats 850000 in
theorem costs (hn : 0 < n) (hu : 2^u ≤ z) (ht : t ≤ z)
    (hd : D s m * z^L * 2^u ≤ n)
    (ha : 128*46081*Real.log (↑(2*n:ℕ):ℝ) ≤ (2:ℝ)^u)
    (hb : 512*M*Real.log (↑(2*n:ℕ):ℝ) ≤ (2:ℝ)^u * μ) (hc : μ ≤ center s m) (hM : 0 ≤ M) (hμ : 0 < μ) :
    scale n * (46080 * D s m * (z:ℝ)^L + (t:ℝ)^L) ≤ 1/128 ∧
    MassCriterion.Price s m n z M := by
  let h := Real.log (↑(2*n:ℕ):ℝ)
  let Y := (D s m:ℝ) * (z:ℝ)^L
  have hh : 0 ≤ h := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega))
  have hz : (2:ℝ)^u ≤ z := by exact_mod_cast hu
  have hz' : 0 < (z:ℝ) := lt_of_lt_of_le (by positivity) hz
  have hD : 1 ≤ D s m := by unfold D; exact Nat.pow_pos (by decide)
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hd' : Y*(2:ℝ)^u ≤ n := by unfold Y; exact_mod_cast hd
  have hu' : (t:ℝ)^L ≤ Y := by
    unfold Y
    exact_mod_cast (Nat.pow_le_pow_left ht L).trans (Nat.le_mul_of_pos_left _ hD)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  change 128*46081*h ≤ _ at ha
  change 512*M*h ≤ _ at hb
  constructor
  · rw [scale,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    change h * _ ≤ _
    have hr : h * (t:ℝ)^L ≤ h*Y := mul_le_mul_of_nonneg_left hu' hh
    have hc' := mul_le_mul_of_nonneg_right ha hy
    unfold Y at *
    linarith only [hr,hc',hd']
  · have h1 := hb.trans (mul_le_mul hz hc hμ.le (by positivity))
    rw [MassCriterion.Price,scale,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    change h * _ ≤ _
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ hz']
    push_cast
    linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hn' (mul_nonneg hh hM)]

set_option maxHeartbeats 850000 in
theorem eventual (K w : ℕ) (hM : 0 ≤ M) (hμ : 0 < μ) :
    ∀ᶠ u : ℕ in atTop, ∀ {m n : ℕ}, m ≤ 2*w*u → 2*n = 2^(K*m) →
      128*46081*Real.log (↑(2*n:ℕ):ℝ) ≤ (2:ℝ)^u ∧
      512*M*Real.log (↑(2*n:ℕ):ℝ) ≤ (2:ℝ)^u * μ := by
  filter_upwards [SieveDyadic.dominates (128*46081*K*2*w) 1,
    SieveDyadic.dominates (512*M*K*2*w/μ) 1] with u ha hb
  intro m n hm hn
  have hh : Real.log (↑(2*n:ℕ):ℝ) ≤ (K:ℝ)*(2*w*u) := by
    rw [hn,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul]
    exact (mul_le_of_le_one_right (by positivity) SieveDyadic.log_bounds.2).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity))
  rw [pow_one] at ha hb
  rw [div_mul_eq_mul_div,div_le_iff₀ hμ] at hb
  constructor
  · linarith only [hh,ha]
  · linarith only [mul_le_mul_of_nonneg_left hh hM,hb]

end FiveCycle.MassCost
end

/- Upstream section MassReady. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.MassBox FiveCycle.MassData FiveCycle.MassCriterion

namespace FiveCycle.MassReady

variable {s r p : ℕ}

set_option maxHeartbeats 850000 in
theorem ready (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p) :
    ∀ᶠ m : ℕ in atTop, Ready s m (N s m) (hi p (m/step r p)) (lo p (m/step r p)) (capValue s) := by
  let w := step r p
  have hp := c.pos
  have hw : 0 < w := by unfold w step; positivity
  have hM : 0 ≤ capValue s := by unfold capValue; positivity
  have hμ : 0 < BoxPrime.mu s / 46080 := div_pos (BoxPrime.mu_pos hs) (by norm_num)
  obtain ⟨T₀,hT⟩ := BoxMass.mass_lower
  obtain ⟨U,hU⟩ := eventually_atTop.1 (MassCost.eventual (K s) w hM hμ)
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop 1,
    eventually_ge_atTop (18*w),eventually_ge_atTop (U*w)] with m hT' hm hu' hU'
  let u := m/w
  have hu : 18 ≤ u := (Nat.le_div_iff_mul_le hw).mpr hu'
  have hu₀ : U ≤ u := (Nat.le_div_iff_mul_le hw).mpr hU'
  have hh : w*u ≤ m := Nat.mul_div_le m w
  have he : m ≤ 2*w*u := by
    have hz : m < w*(u+1) := by
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self u)
    have hb : w ≤ w*u := Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_add,mul_one] at hz
    rw [mul_assoc]
    omega
  have b : Facts s m u p r := MassData.bounds hs hp hu hh
  have hc : BoxPrime.mu s / 46080 ≤ center s m := by
    have ht : T₀ ≤ 2^left s m := (hT'.trans b.slots).trans (Nat.lt_two_pow_self.le)
    have hx : 8^m * 2^left s m ≤ 2^right s m := by
      rw [show 8 = (2:ℕ)^3 by decide,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) b.width
    exact div_le_div_of_nonneg_right (hT _ m (12*s-3) (2*s) ht hm (by omega) hx) (by norm_num)
  obtain ⟨ha,hb⟩ := hU u hu₀ he (n := N s m) b.equal.symm
  obtain ⟨hd,hq⟩ := MassCost.costs b.pos b.exp b.order b.size ha hb hc hM hμ
  exact ⟨b.equal,b.pos,b.tmin,b.order,b.zmax,hM,MassData.cap b hm,hq,
    MassGap.gap b.tmin (j := u) rfl b.zmin b.fits c.even c.small b.pos
      (MassFee.main c (by omega : 1 ≤ u) he rfl b.equal.symm) hd⟩

set_option maxHeartbeats 850000 in
def Signed (s r p m : ℕ) :=
  ∃ G : ℕ → ℝ, Smooth s m (N s m) (hi p (m/step r p)) (lo p (m/step r p)) G

set_option maxHeartbeats 850000 in
theorem reduction (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p)
    (h : ∃ᶠ m : ℕ in atTop, Signed s r p m) :
    ∃ᶠ m : ℕ in atTop, BoxPrime.Lower (1/737280) s m := by
  apply (h.and_eventually ((ready hs c).and (MassCriterion.eventual s))).mono
  rintro m ⟨⟨G,hG⟩,h1,h2⟩
  exact h2 (by omega) h1 hG

end FiveCycle.MassReady
end

/- Upstream section MassRamp. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.MassData

namespace FiveCycle.MassRamp

set_option maxHeartbeats 850000 in
noncomputable def cut (p R : ℕ) (x : ℝ) : ℝ :=
  min 1 (max 0 ((R*x - (↑(4*p+1:ℕ):ℝ))/2))

set_option maxHeartbeats 850000 in
noncomputable def ramp (p R i q : ℕ) := cut p R (Real.log q / Real.log i)

set_option maxHeartbeats 850000 in
theorem range (p R i q : ℕ) : 0 ≤ ramp p R i q ∧ ramp p R i q ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

variable {i q R p s m r u a b : ℕ}

set_option maxHeartbeats 850000 in
theorem zero (hi : 1 < i) (hq : 1 ≤ q) (hl : 2^a ≤ i) (hu : q ≤ 2^b)
    (h : R*b ≤ (4*p+1)*a) : ramp p R i q = 0 := by
  have hh : 0 < Real.log i := Real.log_pos (by exact_mod_cast hi)
  have he := Real.log_le_log (by positivity : 0 < (↑(2^a:ℕ):ℝ)) (Nat.cast_le.mpr hl)
  have hf := Real.log_le_log (by exact_mod_cast (show 0 < q from hq) : 0 < (q:ℝ))
    (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at he hf
  have hh' : R * (Real.log q / Real.log i) ≤ (↑(4*p+1:ℕ):ℝ) := by
    rw [← mul_div_assoc,div_le_iff₀ hh]
    have h' : (R:ℝ)*b ≤ (↑(4*p+1:ℕ):ℝ)*a := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right h' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (4*p+1)),
      mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) R)]
  rw [ramp,cut,max_eq_left (by linarith only [hh']),min_eq_right zero_le_one]

set_option maxHeartbeats 850000 in
theorem one (hi : 1 < i) (hl : i ≤ 2^a) (hu : 2^b ≤ q)
    (h : (4*p+3)*a ≤ R*b) : ramp p R i q = 1 := by
  have hh : 0 < Real.log i := Real.log_pos (by exact_mod_cast hi)
  have he := Real.log_le_log (by positivity : 0 < (↑(2^b:ℕ):ℝ)) (Nat.cast_le.mpr hu)
  have hf := Real.log_le_log (by exact_mod_cast (show 0 < i by omega) : 0 < (i:ℝ))
    (Nat.cast_le.mpr hl)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at he hf
  have hh' : (↑(4*p+3:ℕ):ℝ) ≤ R * (Real.log q / Real.log i) := by
    rw [← mul_div_assoc,le_div_iff₀ hh]
    have h' : (↑(4*p+3:ℕ):ℝ)*a ≤ (R:ℝ)*b := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right h' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) R),
      mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) (4*p+3))]
  rw [ramp,cut,min_eq_left]
  apply le_max_of_le_right
  push_cast at hh' ⊢
  linarith only [hh']

set_option maxHeartbeats 850000 in
def denom (s r p : ℕ) := 4*K s*step r p

set_option maxHeartbeats 850000 in
theorem both (hs : 100 ≤ s) (hp : 1 ≤ p) (hu : 4*p+3 ≤ u)
    (hu' : u = m/step r p) (hi : i ∈ Finset.Ioc (N s m) (2*N s m))
    (he : X s m = 2*N s m) :
    (∀ q : ℕ, 1 ≤ q → q ≤ lo p u → ramp p (denom s r p) i q = 0) ∧
    (∀ q : ℕ, MassData.hi p u ≤ q → ramp p (denom s r p) i q = 1) := by
  have hw : 0 < step r p := by unfold step; positivity
  have hK : 1 ≤ K s := by unfold K; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hl : step r p*u ≤ m := by rw [hu']; exact Nat.mul_div_le _ _
  have hh : m < step r p*(u+1) := by
    rw [mul_comm]; apply (Nat.div_lt_iff_lt_mul hw).mp; omega
  obtain ⟨hl',hh'⟩ := MassGrid.ramp hK hw hu hl hh
  obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hi
  rw [← he] at h2
  have hi' : 1 < i := lt_of_le_of_lt (by unfold N; exact Nat.pow_pos (by decide)) h1
  refine ⟨fun q hq h => zero hi' hq h1.le h hl',fun q hq => ?_⟩
  rw [MassData.hi,lo,← pow_add] at hq
  exact one hi' h2 hq hh'

end FiveCycle.MassRamp
end

/- Upstream section MassFilter. -/
section
open scoped BigOperators Classical
open FiveCycle.MassRamp FiveCycle.MassRough

namespace FiveCycle.MassFilter

set_option maxHeartbeats 850000 in
def orders (i : ℕ) := i.primeFactorsList.permutations.toFinset

set_option maxHeartbeats 850000 in
noncomputable def piece (p R i : ℕ) (l : List ℕ) :=
  (l.map (ramp p R i)).prod / (l.length.factorial:ℝ)

set_option maxHeartbeats 850000 in
noncomputable def weight (p R i : ℕ) :=
  ∑ l ∈ orders i, piece p R i l

variable {p R i n t z : ℕ}

set_option maxHeartbeats 850000 in
private theorem perm {l : List ℕ} (h : l ∈ orders i) :
    l.Perm i.primeFactorsList := List.mem_permutations.mp (List.mem_toFinset.mp h)

set_option maxHeartbeats 850000 in
private theorem eq_piece {l : List ℕ} (h : l ∈ orders i) :
    piece p R i l = piece p R i i.primeFactorsList := by
  rw [piece,piece,(perm h).length_eq,((perm h).map _).prod_eq]

set_option maxHeartbeats 850000 in
theorem range (p R i : ℕ) : 0 ≤ weight p R i ∧ weight p R i ≤ 1 := by
  have hb (l : List ℕ) : 0 ≤ (l.map (ramp p R i)).prod ∧ (l.map (ramp p R i)).prod ≤ 1 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.prod_cons]
      obtain ⟨hl,hu⟩ := MassRamp.range p R i a
      exact ⟨mul_nonneg hl ih.1,(mul_le_of_le_one_left ih.1 hu).trans ih.2⟩
  have hc : (orders i).card ≤ i.primeFactorsList.length.factorial :=
    (List.toFinset_card_le _).trans_eq (List.length_permutations _)
  have he : weight p R i = (orders i).card * piece p R i i.primeFactorsList := by
    rw [weight,Finset.sum_congr rfl (fun l h => eq_piece (p := p) (R := R) h),
      Finset.sum_const,nsmul_eq_mul]
  have hf : 0 < (i.primeFactorsList.length.factorial:ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [he,piece,← mul_div_assoc]
  exact ⟨div_nonneg (mul_nonneg (by positivity) (hb _).1) hf.le,
    (div_le_one hf).mpr ((mul_le_of_le_one_right (Nat.cast_nonneg _) (hb _).2).trans
      (Nat.cast_le.mpr hc))⟩

set_option maxHeartbeats 850000 in
theorem full (hi : i ∈ rough n z) (hs : Squarefree i)
    (hu : ∀ q : ℕ, z ≤ q → ramp p R i q = 1) : weight p R i = 1 := by
  have hh : (i.primeFactorsList.map (ramp p R i)).prod = 1 := by
    refine List.prod_eq_one fun v hv => ?_
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    have hp := Nat.prime_of_mem_primeFactorsList hq
    apply hu
    by_contra! h
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,h.le⟩,hp⟩)
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq)
  have hc : (orders i).card = i.primeFactorsList.length.factorial := by
    rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations _
      hs.nodup_primeFactorsList),List.length_permutations]
  rw [weight,Finset.sum_congr rfl (fun l h => eq_piece (p := p) (R := R) h),
    Finset.sum_const,nsmul_eq_mul,hc,piece,hh,mul_one_div,div_self]
  exact (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'

set_option maxHeartbeats 850000 in
theorem vanish (hi : i ∈ Finset.Ioc n (2*n)) (ht : i ∉ rough n t)
    (hl : ∀ q : ℕ, 1 ≤ q → q ≤ t → ramp p R i q = 0) : weight p R i = 0 := by
  have hd : ¬Disjoint (small t) i.primeFactors := fun h =>
    ht (Finset.mem_filter.mpr ⟨hi,h⟩)
  obtain ⟨q,hq,h⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨hl',hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  have hh : (i.primeFactorsList.map (ramp p R i)).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨q,Nat.mem_primeFactors_iff_mem_primeFactorsList.mp h,
      hl q hl' hu⟩)
  exact Finset.sum_eq_zero fun l h => by rw [eq_piece h,piece,hh,zero_div]

end FiveCycle.MassFilter
end

/- Upstream section MassTarget. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MassBox FiveCycle.MassRough FiveCycle.MassRamp FiveCycle.MassData

namespace FiveCycle.MassTarget

set_option maxHeartbeats 850000 in
def composites (n : ℕ) := Finset.Ioc n (2*n) \ primes n

set_option maxHeartbeats 850000 in
noncomputable def total (s r p m : ℕ) :=
  scale (N s m) * ∑ i ∈ composites (N s m),
    MassFilter.weight p (denom s r p) i * (F s m i - center s m)

set_option maxHeartbeats 850000 in
def Correlation (s r p m : ℕ) := total s r p m ≤ center s m / 16

variable {s r p m u : ℕ}

set_option maxHeartbeats 850000 in
theorem sufficient (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p)
    (hu : 4*p+3 ≤ u) (hu' : u = m / step r p)
    (a : MassCriterion.Ready s m (N s m) (hi p u) (lo p u) (capValue s))
    (h : Correlation s r p m) : MassReady.Signed s r p m := by
  let G := MassFilter.weight p (denom s r p)
  unfold MassReady.Signed
  rw [← hu']
  refine ⟨G,fun i _ => MassFilter.range _ _ i,?_,?_⟩
  · intro i hi' hi
    have hh := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi').1).1
    exact MassFilter.full (Finset.mem_sdiff.mp hi').1 hi
      (MassRamp.both hs c.pos hu hu' hh a.dyad).2
  · refine le_trans (le_of_eq ?_) h
    unfold total
    congr 1
    refine Finset.sum_subset (fun i hi => ?_) (fun i hi ht => ?_)
    · obtain ⟨hl,hh⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hl).1,hh⟩
    obtain ⟨hl,hh⟩ := Finset.mem_sdiff.mp hi
    have hv := MassFilter.vanish hl (fun he => ht (Finset.mem_sdiff.mpr ⟨he,hh⟩))
      (MassRamp.both hs c.pos hu hu' hl a.dyad).1
    unfold G
    rw [hv,zero_mul]

set_option maxHeartbeats 850000 in
theorem reduction (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p)
    (h : ∃ᶠ m : ℕ in atTop, Correlation s r p m) :
    ∃ᶠ m : ℕ in atTop, BoxPrime.Lower (1/737280) s m := by
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  apply MassReady.reduction hs c
  apply (h.and_eventually ((MassReady.ready hs c).and
    (eventually_ge_atTop ((4*p+3)*step r p)))).mono
  rintro m ⟨hc,ha,hm⟩
  exact sufficient hs c ((Nat.le_div_iff_mul_le hw).mpr hm) rfl ha hc

end FiveCycle.MassTarget
end
