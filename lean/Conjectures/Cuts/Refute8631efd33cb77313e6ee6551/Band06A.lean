import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band05
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.Ring.Periodic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.Order.Floor.Semiring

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


/- Upstream section ShortRange. -/
section
open scoped BigOperators Classical
open Real FiveCycle.ShortPair FiveCycle.ShortJoin FiveCycle.ShortTail FiveCycle.ShortLocal

namespace FiveCycle.ShortRange

variable {S : Finset ℕ} {M N z y r : ℕ} {g : ℕ → ℝ}

set_option maxHeartbeats 600000 in
def relax (a : Pack S M y) (hm : M ≤ N) (hy : y ≤ z) : Pack S N z where
  U := a.U
  B := a.B
  iu := a.iu
  ib := a.ib
  dis := a.dis
  lu := fun W hw => (a.lu W hw).trans hm
  lb := fun W hw => (a.lb W hw).trans (Nat.mul_le_mul hm hy)

set_option maxHeartbeats 600000 in
theorem adjust (a : Pack S M y) (hm : M ≤ N) (hy : y ≤ z)
    (h : Sandwich a g) : Sandwich (relax a hm hy) g := ⟨h.pos,h.hi,h.lo⟩

set_option maxHeartbeats 600000 in
theorem step (r : ℕ) : fee (r+1) + fee (r+2) ≤ fee r := by
  unfold fee
  rw [pow_add,pow_add]
  rw [← div_div,← div_div]
  linarith [show 0 < exp 216 / 4^r by positivity]

set_option maxHeartbeats 600000 in
theorem support (z r : ℕ) :
    z^r * (Nat.sqrt z)^(2*(r+2)+4) ≤ z^(2*r+4) := by
  rw [show 2*(r+2)+4 = 2*(r+4) by omega,pow_mul,show 2*r+4 = r+(r+4) by omega,pow_add z r]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sqrt_le' z) _)

set_option maxHeartbeats 600000 in
def Valid (a : Pack S M z) := ∀ f : ℕ → ℝ,
  (∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) → Sandwich a f

set_option maxHeartbeats 600000 in
theorem build (z : ℕ) (hz : 1 ≤ z) (S : Finset ℕ) (hs : ∀ i ∈ S, 1 < i ∧ i ≤ z)
    (r : ℕ) (hr : Even r) (g : ℕ → ℝ) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1/2)
    (hband : ∀ y : ℕ, 1 ≤ y → ∀ A ⊆ S, (∀ i ∈ A, y < i ∧ i ≤ (y+1)^2) →
      (∑ i ∈ A, g i) ≤ 36) :
    ∃ a : Pack S (z^(2*r+4)) z, Valid a ∧ Error a g (fee r) := by
  induction z using Nat.strong_induction_on generalizing S r with
  | ind z ih =>
    have hg' (i) (hi : i ∈ S) : 0 ≤ g i ∧ g i ≤ 1 :=
      ⟨(hg i hi).1,(hg i hi).2.trans (by norm_num)⟩
    by_cases h : z = 1
    · have hsize (i) (hi : i ∈ S) := (hs i hi).2
      have hm : z^r ≤ z^(2*r+4) := Nat.pow_le_pow_right hz (by omega)
      refine ⟨relax (block hz hsize r) hm le_rfl,
        fun f hf => adjust _ _ _ (sandwich hz hsize hr hf),?_⟩
      have hsum : (∑ i ∈ S, g i) ≤ 36 :=
        hband 1 le_rfl S Finset.Subset.rfl fun i hi => ⟨(hs i hi).1,by have := hsize i hi; omega⟩
      exact le_trans (ShortLocal.error hz hsize hr hg hsum)
        (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right
          (by unfold fee; positivity : 0 ≤ fee (r+2))).trans (step r))
          (let t := sandwich hz hsize hr hg'; t.pos.trans t.hi))
    let y := Nat.sqrt z
    let A := S.filter fun i => y < i
    let B := S.filter fun i => ¬ y < i
    have hy : 1 ≤ y := Nat.sqrt_pos.mpr hz
    have hlt : y < z := Nat.sqrt_lt_self (by omega)
    have ha : A ⊆ S := Finset.filter_subset _ _
    have hb : B ⊆ S := Finset.filter_subset _ _
    have hab : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
    have he : A ∪ B = S := Finset.filter_union_filter_not_eq _ _
    have ba (i) (hi : i ∈ A) := (hs i (ha hi)).2
    have ga (i) (hi : i ∈ A) := hg i (ha hi)
    have gb (i) (hi : i ∈ B) := hg i (hb hi)
    have hu : (∑ i ∈ A, g i) ≤ 36 :=
      hband y hy A ha fun i hi => ⟨(Finset.mem_filter.mp hi).2,
        (ba i hi).trans (Nat.lt_succ_sqrt' z).le⟩
    obtain ⟨b,vb,eb⟩ := ih y hlt hy B
      (fun i hi => ⟨(hs i (hb hi)).1,le_of_not_gt (Finset.mem_filter.mp hi).2⟩)
      (r+2) (hr.add (by decide)) gb (fun t ht C hc => hband t ht C (hc.trans hb))
    let a := block hz ba r
    let b' := relax b le_rfl hlt.le
    have va : Valid a := fun _ h => sandwich hz ba hr h
    have vb' : Valid b' := fun f h => adjust b le_rfl hlt.le (vb f h)
    have ea : Error a g (fee (r+1)) := ShortLocal.error hz ba hr ga hu
    have eb' : Error b' g (fee (r+2)) := eb
    let c := merge a b' hab
    have vc : Valid c := by
      intro f hf
      exact combine a b' hab (va f (fun i hi => hf i (Finset.mem_union_left _ hi)))
        (vb' f (fun i hi => hf i (Finset.mem_union_right _ hi)))
    have ec : Error c g (fee (r+1) + fee (r+2)) :=
      errors a b' hab (va g (fun i hi => hg' i (ha hi))) (vb' g (fun i hi => hg' i (hb hi))) ea eb'
    have v := vc g (fun i hi => hg' i (he ▸ hi))
    suffices ∃ d : Pack (A ∪ B) (z^(2*r+4)) z, Valid d ∧ Error d g (fee r) by
      rwa [he] at this
    exact ⟨relax c (support z r) le_rfl,
      fun f hf => adjust _ _ _ (vc f hf),
      le_trans ec (mul_le_mul_of_nonneg_right (step r) (v.pos.trans v.hi))⟩

end FiveCycle.ShortRange
end

/- Upstream section ShortCount. -/
section
open scoped BigOperators Classical
open FiveCycle.ShortPair FiveCycle.ShortJoin FiveCycle.ShortRange

namespace FiveCycle.ShortCount

variable {α : Type*} {M z : ℕ} {S : Finset ℕ}

set_option maxHeartbeats 480000 in
noncomputable def test (F : α → Finset ℕ) (x : α) (i : ℕ) : ℝ :=
  if i ∈ F x then 1 else 0

set_option maxHeartbeats 480000 in
noncomputable def price (X : Finset α) (w : α → ℝ) (F : α → Finset ℕ) (S : Finset ℕ) :=
  ∑ x ∈ X, if S ⊆ F x then w x else 0

set_option maxHeartbeats 480000 in
noncomputable def count (X : Finset α) (w : α → ℝ) (F : α → Finset ℕ) (S : Finset ℕ) :=
  ∑ x ∈ X, if Disjoint S (F x) then w x else 0

set_option maxHeartbeats 480000 in
noncomputable def total (A : Family) (v : Finset ℕ → ℝ) :=
  ∑ U ∈ A, (-1 : ℝ)^U.card * v U

set_option maxHeartbeats 480000 in
theorem indicator (F : α → Finset ℕ) (x : α) (S : Finset ℕ) :
    (∏ i ∈ S, test F x i) = if S ⊆ F x then 1 else 0 := by
  split
  · next h => exact Finset.prod_eq_one fun i hi => if_pos (h hi)
  · next h =>
      obtain ⟨i,hi,hu⟩ := Finset.not_subset.mp h
      exact Finset.prod_eq_zero hi (if_neg hu)

set_option maxHeartbeats 480000 in
theorem avoid (F : α → Finset ℕ) (x : α) (S : Finset ℕ) :
    model S (test F x) = if Disjoint S (F x) then 1 else 0 := by
  split
  · next h =>
      exact Finset.prod_eq_one fun i hi => by
        simp [test,Finset.disjoint_left.mp h hi]
  · next h =>
      obtain ⟨i,hi,hu⟩ := Finset.not_disjoint_iff.mp h
      exact Finset.prod_eq_zero hi (by simp [test,hu])

set_option maxHeartbeats 480000 in
theorem expand (A : Family) (X : Finset α) (w : α → ℝ) (F : α → Finset ℕ) :
    total A (price X w F) = ∑ x ∈ X, w x * eval A (test F x) := by
  simp only [total,price,Finset.mul_sum,eval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.prod_neg,indicator]
  split <;> ring

set_option maxHeartbeats 480000 in
theorem envelope (a : Pack S M z) (ha : Valid a) (X : Finset α)
    (w : α → ℝ) (hw : ∀ x ∈ X, 0 ≤ w x) (F : α → Finset ℕ) :
    total (lower a) (price X w F) ≤ count X w F S ∧
    count X w F S ≤ total a.U (price X w F) := by
  have he : count X w F S = ∑ x ∈ X, w x * model S (test F x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [avoid]
    split <;> simp
  rw [he,expand,expand]
  have h (x : α) := ha (test F x) (fun i _ => by unfold test; split <;> norm_num)
  constructor
  · refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hw x hx)
    rw [lower,ShortJoin.add a.dis]
    linarith only [(h x).lo]
  · exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x).hi (hw x hx)

set_option maxHeartbeats 480000 in
theorem discrepancy (A : Family) (v : Finset ℕ → ℝ) (g : ℕ → ℝ) (m : ℝ) :
    |total A v - m * eval A g| ≤ ∑ U ∈ A, |v U - m * ∏ i ∈ U, g i| := by
  rw [total,eval,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.prod_neg,mul_left_comm m,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

end FiveCycle.ShortCount
end

/- Upstream section ShortSieve. -/
section
open scoped BigOperators Classical
open FiveCycle.ShortPair FiveCycle.ShortJoin FiveCycle.ShortTail FiveCycle.ShortRange
open FiveCycle.ShortCount FiveCycle.MasterCrt

namespace FiveCycle.ShortSieve

set_option maxHeartbeats 540000 in
theorem uniform (z : ℕ) (hz : 1 ≤ z) (S : Finset ℕ) (hp : Primes S)
    (hs : ∀ i ∈ S, i ≤ z) (r : ℕ) (hr : Even r)
    (g : ℕ → ℝ) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1/2 ∧ g i ≤ 3/i) :
    ∃ a : Pack S (z^(2*r+4)) z, Valid a ∧ Error a g (fee r) := by
  refine build z hz S (fun i hi => ⟨(hp i hi).one_lt,hs i hi⟩) r hr g
    (fun i hi => ⟨(hg i hi).1,(hg i hi).2.1⟩) ?_
  intro y hy A ha h
  have hh := ShortHarmonic.bound A y hy (fun i hi => ⟨hp i (ha hi),h i hi⟩)
  calc
    _ ≤ ∑ i ∈ A, 3 * (1/(i:ℝ)) := Finset.sum_le_sum fun i hi => by
      rw [← mul_div_assoc,mul_one]
      exact (hg i (ha hi)).2.2
    _ ≤ 36 := by rw [← Finset.mul_sum]; linarith

variable {α : Type*} {M z : ℕ} {S : Finset ℕ} {g : ℕ → ℝ} {e m : ℝ}

set_option maxHeartbeats 540000 in
noncomputable def err (A : Family) (v : Finset ℕ → ℝ) (g : ℕ → ℝ) (m : ℝ) :=
  ∑ U ∈ A, |v U - m * ∏ i ∈ U, g i|

set_option maxHeartbeats 540000 in
theorem estimate (a : Pack S M z) (ha : Valid a) (hu : Error a g e) (he : e < 1)
    (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) (hm : 0 ≤ m)
    (X : Finset α) (w : α → ℝ) (hw : ∀ x ∈ X, 0 ≤ w x) (F : α → Finset ℕ) :
    m * ((1-e) * model S g) - err (lower a) (price X w F) g m ≤ count X w F S ∧
    count X w F S ≤ m * (model S g / (1-e)) + err a.U (price X w F) g m := by
  obtain ⟨hl,_,_,hh⟩ := controls a (ha g hg) hu he
  obtain ⟨hlo,hhi⟩ := envelope a ha X w hw F
  have hb (A : Family) := abs_le.mp (discrepancy A (price X w F) g m)
  unfold err
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hm,(hb (lower a)).1,hlo]
  · linarith only [mul_le_mul_of_nonneg_left hh hm,(hb a.U).2,hhi]

end FiveCycle.ShortSieve
end

/- Upstream section PrimeModel. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.ShortPair

namespace FiveCycle.PrimeModel

variable {z p : ℕ} {S : Finset ℕ}

set_option maxHeartbeats 650000 in
noncomputable def inv (p : ℕ) := 1/(p:ℝ)

set_option maxHeartbeats 650000 in
def free (z : ℕ) (S : Finset ℕ) :=
  (Finset.Icc 1 z).filter fun n => ∀ p ∈ S, ¬p ∣ n

set_option maxHeartbeats 650000 in
noncomputable def mass (z : ℕ) (S : Finset ℕ) := ∑ n ∈ free z S, inv n

set_option maxHeartbeats 650000 in
theorem removed (p : ℕ) :
    (∑ n ∈ (free z S).filter (fun n => p ∣ n), inv n) ≤ inv p * mass z S := by
  let V := (free z S).filter (fun n => p ∣ n)
  have he (n) (hn : n ∈ V) : p * (n/p) = n := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  have ha (n) (hn : n ∈ V) := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
  have hsub : V.image (fun n => n/p) ⊆ free z S := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (ha n hn).1
    have hh : 0 < n/p := by
      have h := he n hn
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0,mul_zero] at h
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hh,(Nat.div_le_self _ _).trans hu⟩,?_⟩
    intro q hq hd
    exact (ha n hn).2 q hq ((he n hn) ▸ dvd_mul_of_dvd_right hd p)
  have hinj : Set.InjOn (fun n => n/p) (V : Set ℕ) := by
    intro m hm n hn h
    exact (he m hm).symm.trans ((congrArg (p * ·) h).trans (he n hn))
  rw [mass,Finset.mul_sum]
  refine Eq.trans_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun _ _ _ => by unfold inv; positivity)
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun n hn => ?_
  unfold inv
  rw [div_mul_div_comm,one_mul,← Nat.cast_mul,he n hn]

set_option maxHeartbeats 650000 in
theorem step (p : ℕ) :
    (1-inv p) * mass z S ≤ mass z (insert p S) := by
  have he : free z (insert p S) = (free z S).filter fun n => ¬p ∣ n := by
    ext n
    simp only [free,Finset.mem_filter,Finset.forall_mem_insert]
    tauto
  have hh := removed (z := z) (S := S) p
  have ha := Finset.sum_filter_add_sum_filter_not (free z S) (fun n => p ∣ n) inv
  unfold mass at hh ⊢
  rw [he]
  linarith only [hh,ha]

set_option maxHeartbeats 650000 in
theorem lower (z : ℕ) (hs : Primes S) :
    Real.log ((z:ℝ)+1) * model S inv ≤ mass z S := by
  induction S using Finset.induction_on with
  | empty =>
    have h : free z ∅ = Finset.Icc 1 z := by ext; simp [free]
    rw [mass,h,model,Finset.prod_empty,mul_one]
    have he : (harmonic z:ℝ) = ∑ n ∈ Finset.Icc 1 z, inv n := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      simp only [Rat.cast_inv,Rat.cast_natCast,inv,one_div]
    rw [← he]
    simpa only [Nat.cast_add,Nat.cast_one] using log_add_one_le_harmonic z
  | @insert p S hp ih =>
    have h := hs p (Finset.mem_insert_self _ _)
    have hh : 0 ≤ 1 - inv p := sub_nonneg.mpr (div_le_one_of_le₀
      (by exact_mod_cast h.one_lt.le) (Nat.cast_nonneg _))
    rw [model,Finset.prod_insert hp,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (ih fun _ h => hs _ (Finset.mem_insert_of_mem h))
      hh).trans (step p)

end FiveCycle.PrimeModel
end

/- Upstream section PrimeClassPrice. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt

namespace FiveCycle.PrimeClassPrice

set_option maxHeartbeats 600000 in
theorem bound {A B m : ℕ} (a : ℕ) {V : Finset ℕ} (hab : A ≤ B) (hm : 0 < m)
    (hp : MasterCrt.Primes V) (hu : ∀ p ∈ V, ¬p ∣ m) :
    |ShortCount.price ((Finset.Ioc A B).filter (fun n => Nat.ModEq m n a))
      (fun _ => 1) Nat.primeFactors V - (((B : ℝ)-A)/m) * ∏ p ∈ V, PrimeModel.inv p| ≤ 1 := by
  let d := modulus V
  let S := Finset.Ioc A B
  let X := S.filter fun n => Nat.ModEq m n a
  have hd : 0 < d := Finset.prod_pos fun p hpV => (hp p hpV).pos
  have hcop : m.Coprime d := Nat.coprime_prod_right_iff.mpr fun p hpV =>
    ((hp p hpV).coprime_iff_not_dvd.mpr (hu p hpV)).symm
  obtain ⟨c,hc₁,hc₂⟩ := Nat.chineseRemainder hcop a 0
  have hDiv (n : ℕ) (hn : 0 < n) : V ⊆ n.primeFactors ↔ d ∣ n := by
    have h := Nat.prod_primeFactors_dvd_iff (n := d) hn.ne'
    have hFactors : d.primeFactors = V := Nat.primeFactors_prod hp
    rw [hFactors] at h
    exact h.symm
  have hFilter : X.filter (fun n => V ⊆ n.primeFactors) =
      S.filter (fun n => Nat.ModEq (m*d) n c) := by
    ext n
    simp only [X, Finset.mem_filter, and_assoc]
    refine and_congr_right fun hn => ?_
    have hn' := (Nat.zero_le A).trans_lt (Finset.mem_Ioc.mp hn).1
    rw [hDiv n hn', ← Nat.modEq_zero_iff_dvd, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    exact and_congr ⟨fun h => h.trans hc₁.symm, fun h => h.trans hc₁⟩
      ⟨fun h => h.trans hc₂.symm, fun h => h.trans hc₂⟩
  have hPrice : ShortCount.price X (fun _ => 1) Nat.primeFactors V =
      ((S.filter (fun n => Nat.ModEq (m*d) n c)).card : ℝ) := by
    rw [ShortCount.price, ← Finset.sum_filter, hFilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hProd : (∏ p ∈ V, PrimeModel.inv p) = 1/(d : ℝ) := by
    change (∏ p ∈ V, 1/(p : ℝ)) = 1/(↑(modulus V) : ℝ)
    rw [Finset.prod_div_distrib, Finset.prod_const_one, modulus, Nat.cast_prod]
  have hNorm : (((B : ℝ)-A)/m) * (∏ p ∈ V, PrimeModel.inv p) = ((B : ℝ)-A)/(↑(m*d : ℕ) : ℝ) := by
    rw [hProd, div_mul_div_comm, mul_one, Nat.cast_mul]
  change |ShortCount.price X (fun _ => 1) Nat.primeFactors V -
    (((B : ℝ)-A)/m) * ∏ p ∈ V, PrimeModel.inv p| ≤ 1
  rw [hPrice,hNorm]
  exact PrimeInterval.count c hab (Nat.mul_pos hm hd)

end FiveCycle.PrimeClassPrice
end

/- Upstream section MarkSplit. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt FiveCycle.ShortCount

namespace FiveCycle.MarkSplit

variable {V P T : Finset ℕ} {u v : ℕ}

set_option maxHeartbeats 850000 in
def hits (P : Finset ℕ) (v u : ℕ) := P.filter (fun p => u*v ≡ 1 [MOD p])
set_option maxHeartbeats 850000 in
def bad (P : Finset ℕ) (v u : ℕ) := u.primeFactors ∪ hits P v u

set_option maxHeartbeats 850000 in
def Fiber (v u : ℕ) (V T : Finset ℕ) : Prop :=
  (∀ p ∈ T, u*v ≡ 1 [MOD p]) ∧ V \ T ⊆ u.primeFactors

set_option maxHeartbeats 850000 in
theorem exclusive {p : ℕ} (h : p ∈ u.primeFactors) : ¬u*v ≡ 1 [MOD p] := by
  intro he
  have hp := Nat.prime_of_mem_primeFactors h
  have hd := dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors h) v
  have hz : 1 ≡ 0 [MOD p] := he.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hz)

set_option maxHeartbeats 850000 in
theorem fiber (ht : T ⊆ V ∩ P) :
    Fiber v u V T ↔ V ⊆ bad P v u ∧ T = V ∩ hits P v u := by
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · intro p hp
      by_cases he : p ∈ T
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨(Finset.mem_inter.mp (ht he)).2,h1 p he⟩)
      exact Finset.mem_union_left _ (h2 (Finset.mem_sdiff.mpr ⟨hp,he⟩))
    · ext p
      constructor
      · intro hp
        obtain ⟨hv,hh⟩ := Finset.mem_inter.mp (ht hp)
        exact Finset.mem_inter.mpr ⟨hv,Finset.mem_filter.mpr ⟨hh,h1 p hp⟩⟩
      intro hp
      obtain ⟨hv,hh⟩ := Finset.mem_inter.mp hp
      by_contra h
      exact exclusive (h2 (Finset.mem_sdiff.mpr ⟨hv,h⟩)) (Finset.mem_filter.mp hh).2
  · rintro ⟨h,rfl⟩
    refine ⟨fun p hp => (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2,?_⟩
    intro p hp
    obtain ⟨hv,hh⟩ := Finset.mem_sdiff.mp hp
    exact (Finset.mem_union.mp (h hv)).resolve_right fun he => hh (Finset.mem_inter.mpr ⟨hv,he⟩)

set_option maxHeartbeats 850000 in
theorem indicator (u v : ℕ) (V P : Finset ℕ) :
    (if V ⊆ bad P v u then (1:ℝ) else 0) =
      ∑ T ∈ (V ∩ P).powerset, if Fiber v u V T then (1:ℝ) else 0 := by
  have he : V ∩ hits P v u ∈ (V ∩ P).powerset := by
    refine Finset.mem_powerset.mpr ?_
    intro p hp
    obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_inter.mpr ⟨hl,(Finset.mem_filter.mp hr).1⟩
  rw [Finset.sum_eq_single_of_mem _ he]
  · simp [fiber (Finset.mem_powerset.mp he)]
  · intro T ht hn
    simp [fiber (Finset.mem_powerset.mp ht),hn]

set_option maxHeartbeats 850000 in
noncomputable def cost (X : Finset ℕ) (v : ℕ) (V T : Finset ℕ) :=
  ∑ u ∈ X, if Fiber v u V T then (1:ℝ) else 0

set_option maxHeartbeats 850000 in
theorem split (X : Finset ℕ) (v : ℕ) (V P : Finset ℕ) :
    price X (fun _ => 1) (bad P v) V = ∑ T ∈ (V ∩ P).powerset, cost X v V T := by
  simp only [price,indicator,cost]
  exact Finset.sum_comm

end FiveCycle.MarkSplit
end

/- Upstream section SieveChebyshev. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SieveChebyshev

set_option maxHeartbeats 650000 in
private theorem theta_lower {x : ℕ} (hx : 64^4 ≤ x) :
    Real.log 2 * (x : ℝ) / 2 ≤ Chebyshev.theta (x : ℝ) := by
  let z := Real.sqrt (Real.sqrt (x : ℝ))
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z^2 = Real.sqrt (x : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hz4 : z^4 = (x : ℝ) := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hz2, Real.sq_sqrt (Nat.cast_nonneg x)]
  have hxR : (64 : ℝ)^4 ≤ (x : ℝ) := by exact_mod_cast hx
  have hz : (64 : ℝ) ≤ z :=
    (pow_le_pow_iff_left₀ (by norm_num) hz0 (by decide : (4 : ℕ) ≠ 0)).mp (hxR.trans_eq hz4.symm)
  have hzPos : 0 < z := by linarith
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hlog : Real.log (x : ℝ) ≤ 4*z := by
    rw [← hz4, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hzPos]
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  have hlog2Upper : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogAdd : Real.log ((x : ℝ)+1) ≤ 1+4*z := by
    have h := Real.log_le_log (by linarith : 0 < (x : ℝ) + 1)
      (by linarith : (x : ℝ)+1 ≤ 2*x)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : (x : ℝ) ≠ 0)] at h
    linarith only [h,hlog,hlog2Upper]
  have hLogSqrt : 2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) ≤ 8*z^3 := by
    rw [← hz2]
    calc
      _ ≤ 2*z^2*(4*z) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  have hLarge : 8*z^3 ≤ (x : ℝ)/8 := by
    have h := mul_le_mul_of_nonneg_left hz (pow_nonneg hz0 3)
    rw [← pow_succ, hz4] at h
    linarith
  have hSmall : 1+4*z ≤ (x : ℝ)/8 := by
    have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64) hz 3
    have h := mul_le_mul_of_nonneg_left h3 hz0
    rw [← pow_succ', hz4] at h
    norm_num at h
    linarith
  have hScaled := mul_le_mul_of_nonneg_right hlog2 (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
  linarith only [Chebyshev.theta_ge x, hScaled, hLarge, hSmall, hlogAdd, hLogSqrt]

set_option maxHeartbeats 650000 in
private theorem theta_add {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta (a : ℝ) + (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log p) =
      Chebyshev.theta (b : ℝ) := by
  simp only [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
  exact Finset.sum_Ioc_consecutive _ (Nat.zero_le a) hab

set_option maxHeartbeats 650000 in
theorem block : ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
    Real.log 2 / 4 ≤ ∑ p ∈ (Finset.Ioc T (8*T)).filter Nat.Prime, Real.log p / (p : ℝ) := by
  refine ⟨64^4, fun T hT => ?_⟩
  let S := (Finset.Ioc T (8*T)).filter Nat.Prime
  have hT8 : T ≤ 8*T := by omega
  have hpos : (0 : ℝ) < (↑(8*T : ℕ) : ℝ) := by exact_mod_cast (show 0 < 8*T by omega)
  have hLower := theta_lower (hT.trans hT8)
  have hUpper := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg T : (0 : ℝ) ≤ T)
  have hLog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  rw [hLog4] at hUpper
  have hAdd := theta_add hT8
  have hMass : Real.log 2 / 4 * (↑(8*T : ℕ) : ℝ) ≤ ∑ p ∈ S, Real.log p := by
    change Chebyshev.theta (T : ℝ) + (∑ p ∈ S, Real.log p) =
      Chebyshev.theta (↑(8*T : ℕ) : ℝ) at hAdd
    rw [← hAdd] at hLower
    push_cast at hLower ⊢
    linarith only [hLower,hUpper]
  calc
    _ ≤ (∑ p ∈ S, Real.log p) / (↑(8*T : ℕ) : ℝ) := (le_div_iff₀ hpos).mpr hMass
    _ = ∑ p ∈ S, Real.log p / (↑(8*T : ℕ) : ℝ) := Finset.sum_div ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpI, hpPrime⟩ := Finset.mem_filter.mp hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpPrime.one_le
      exact div_le_div_of_nonneg_left (Real.log_nonneg hp1) hp0
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hpI).2)

end FiveCycle.SieveChebyshev
end

/- Upstream section ScoreAffine. -/
section
open scoped BigOperators Classical
open FiveCycle.ShortJoin FiveCycle.ShortPair FiveCycle.ShortRange

namespace FiveCycle.ScoreAffine

variable {S : Finset ℕ} {M z q : ℕ} {a : Pack S M z} {f g : ℕ → ℝ} {e : ℝ}

set_option maxHeartbeats 650000 in
theorem shift (U : Family) (g : ℕ → ℝ) (q : ℕ) (b : ℝ) :
    (1-b) * eval U g - (1-g q) * eval U (Function.update g q b) =
    (g q-b) * eval U (Function.update g q 1) := by
  unfold eval
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun F _ => ?_
  have h (x : ℝ) (V : Finset ℕ) (hn : q ∉ V) :
      (∏ i ∈ V, -Function.update g q x i) = ∏ i ∈ V, -g i :=
    Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (show i ≠ q by rintro rfl; exact hn hi)]
  by_cases hq : q ∈ F
  · have hh (u : ℕ → ℝ) :
        (∏ i ∈ F, -u i) = -u q * ∏ i ∈ F.erase q, -u i :=
      (Finset.mul_prod_erase _ (fun i => -u i) hq).symm
    rw [hh g,hh (Function.update g q b),hh (Function.update g q 1),
      h _ _ (Finset.notMem_erase _ _),h _ _ (Finset.notMem_erase _ _),
      Function.update_self,Function.update_self]
    ring
  rw [h _ _ hq,h _ _ hq]
  ring

set_option maxHeartbeats 650000 in
theorem down (ha : Valid a) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i < 1)
    (hq : q ∈ S) {b C : ℝ} (hb : b ≤ g q) (h : eval a.U g ≤ C * model S g) :
    eval a.U (Function.update g q b) ≤ C * model S (Function.update g q b) := by
  have hh := ha (Function.update g q 1) (by
    intro i hi
    by_cases h : i = q
    · simp [h]
    rw [Function.update_of_ne h]
    exact ⟨(hg _ hi).1,(hg _ hi).2.le⟩)
  have he := mul_nonneg (sub_nonneg.mpr hb) (hh.pos.trans hh.hi)
  rw [← shift] at he
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hg q hq).2)
  refine (sub_nonneg.mp he).trans ((mul_le_mul_of_nonneg_left h
    (sub_nonneg.mpr (hb.trans (hg q hq).2.le))).trans_eq ?_)
  have hf (u : ℕ → ℝ) :
      model S u = (1-u q) * ∏ i ∈ S.erase q, (1-u i) :=
    (Finset.mul_prod_erase _ (fun i => 1-u i) hq).symm
  have hs : (∏ i ∈ S.erase q, (1-Function.update g q b i)) =
      ∏ i ∈ S.erase q, (1-g i) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hf g,hf (Function.update g q b),hs,Function.update_self]
  ring

set_option maxHeartbeats 650000 in
theorem lower_coordinates (ha : Valid a) {C : ℝ} (hf : ∀ i ∈ S, 0 ≤ f i)
    (T : Finset ℕ) (ht : T ⊆ S) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i < 1)
    (hle : ∀ i ∈ S, f i ≤ g i) (hs : ∀ i ∈ S, i ∉ T → g i = f i)
    (h : eval a.U g ≤ C * model S g) : eval a.U f ≤ C * model S f := by
  induction T using Finset.induction_on generalizing g with
  | empty =>
    have he (i) (hi : i ∈ S) := hs i hi (Finset.notMem_empty _)
    have hu : eval a.U g = eval a.U f :=
      Finset.sum_congr rfl fun F hF => Finset.prod_congr rfl fun i hi => by
        rw [he i (a.iu F hF hi)]
    have hm : model S g = model S f :=
      Finset.prod_congr rfl fun i hi => by rw [he i hi]
    rwa [hu,hm] at h
  | @insert q T hq ih =>
    have hq' := ht (Finset.mem_insert_self _ _)
    refine ih (Finset.Subset.trans (Finset.subset_insert _ _) ht) ?_ ?_ ?_
      (down ha hg hq' (hle q hq') h)
    · intro i hi
      by_cases hh : i = q
      · subst i
        rw [Function.update_self]
        exact ⟨hf q hq',(hle q hq').trans_lt (hg _ hq').2⟩
      rw [Function.update_of_ne hh]
      exact hg i hi
    · intro i hi
      by_cases hh : i = q
      · simp [hh]
      rw [Function.update_of_ne hh]
      exact hle i hi
    intro i hi hn
    by_cases hh : i = q
    · simp [hh]
    rw [Function.update_of_ne hh]
    exact hs i hi (by simp [hh,hn])

set_option maxHeartbeats 650000 in
theorem control (ha : Valid a) (hu : Error a g e) (he : e < 1)
    (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i < 1)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ g i) :
    eval a.U f ≤ model S f / (1-e) := by
  have h := (controls a (ha g (fun i hi => ⟨(hg _ hi).1,(hg _ hi).2.le⟩)) hu he).2.2.2
  rw [div_eq_inv_mul] at h ⊢
  exact lower_coordinates ha (fun _ hi => (hf _ hi).1) S Finset.Subset.rfl hg
    (fun _ hi => (hf _ hi).2) (fun _ hi hn => (hn hi).elim) h

end FiveCycle.ScoreAffine
end

/- Upstream section CleanLarge. -/
section
namespace FiveCycle.CleanLarge

private theorem card_multiples {I : Finset ℕ} {X m : ℕ} (hm : 0 < m) (f : ℕ → ℕ)
    (hf : Set.InjOn f (↑I : Set ℕ)) (hi : ∀ i ∈ I, 0 < f i ∧ f i ≤ X) :
    (I.filter fun i => m ∣ f i).card ≤ X / m := by
  calc
    _ ≤ (Finset.Icc 1 (X / m)).card := by
      apply Finset.card_le_card_of_injOn (fun i => f i / m)
      · intro i hi'
        obtain ⟨hiI, hdvd⟩ := Finset.mem_filter.mp hi'
        exact Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd (hi i hiI).1 hdvd) hm, Nat.div_le_div_right (hi i hiI).2⟩
      · intro i hi' j hj' he
        obtain ⟨hiI, hdi⟩ := Finset.mem_filter.mp hi'
        obtain ⟨hjI, hdj⟩ := Finset.mem_filter.mp hj'
        apply hf hiI hjI
        simpa only [Nat.div_mul_cancel hdi, Nat.div_mul_cancel hdj] using
          congrArg (fun q => q * m) he
    _ = _ := by simp

theorem bound {I : Finset ℕ} {X m : ℕ} (hm : 0 < m) (hi : ∀ i ∈ I, 1 < i ∧ i+1 ≤ X) :
    ((I.filter fun i => m ∣ i-1 ∨ m ∣ i+1).card : ℝ) ≤ 2 * (X : ℝ) / m := by
  have hminus := card_multiples hm (I := I) (X := X) (fun i => i-1)
    (by
      intro i hi' j hj' he
      have hi₀ := (hi i hi').1
      have hj₀ := (hi j hj').1
      change i - 1 = j - 1 at he
      omega)
    (fun i hi' => by have h := hi i hi'; omega)
  have hplus := card_multiples hm (I := I) (X := X) (fun i => i+1)
    (fun _ _ _ _ he => Nat.add_right_cancel he)
    (fun i hi' => ⟨Nat.succ_pos _, (hi i hi').2⟩)
  have hfilter : (I.filter fun i => m ∣ i-1 ∨ m ∣ i+1) =
      (I.filter fun i => m ∣ i-1) ∪ (I.filter fun i => m ∣ i+1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, and_or_left]
  have hcount : (I.filter fun i => m ∣ i-1 ∨ m ∣ i+1).card ≤ 2 * (X / m) := by
    rw [hfilter, two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hminus hplus)
  have hdiv : ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / m := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hm)).2
    exact_mod_cast Nat.div_mul_le_self X m
  calc
    _ ≤ (2 : ℝ) * ((X / m : ℕ) : ℝ) := by exact_mod_cast hcount
    _ ≤ 2 * ((X : ℝ) / m) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ = _ := (mul_div_assoc _ _ _).symm

end FiveCycle.CleanLarge
end

/- Upstream section PrimeMask. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.ShortPair FiveCycle.PrimeModel

namespace FiveCycle.PrimeMask

variable {z m : ℕ} {S : Finset ℕ}

set_option maxHeartbeats 650000 in
def mask (m z : ℕ) := (Finset.Icc 1 z).filter fun r => r.Prime ∧ ¬r ∣ m

set_option maxHeartbeats 650000 in
theorem mem {r : ℕ} : r ∈ mask m z ↔ r.Prime ∧ r ≤ z ∧ ¬r ∣ m := by
  simp only [mask,Finset.mem_filter,Finset.mem_Icc]
  exact ⟨fun h => ⟨h.2.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.pos,h.2.1⟩,h.1,h.2.2⟩⟩

set_option maxHeartbeats 650000 in
theorem prime (m z : ℕ) : Primes (mask m z) := fun _ h => (mem.mp h).1

set_option maxHeartbeats 650000 in
theorem full (hz : 1 ≤ z) (hp : Primes S) (hc : ∀ r : ℕ, r.Prime → r ≤ z → r ∈ S) :
    Real.log ((z:ℝ)+1) * model S inv ≤ 1 := by
  have he : free z S = {1} := by
    ext n
    rw [free,Finset.mem_filter,Finset.mem_Icc,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hl,hu⟩,h⟩
      by_contra hn
      obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hn
      exact h r (hc r hr ((Nat.le_of_dvd hl hd).trans hu)) hd
    · rintro rfl
      exact ⟨⟨le_rfl,hz⟩,fun p h hd => (hp p h).ne_one (Nat.eq_one_of_dvd_one hd)⟩
  refine (PrimeModel.lower z hp).trans ?_
  simp [mass,he,inv]

set_option maxHeartbeats 650000 in
theorem totient (m : ℕ) :
    (Nat.totient m:ℝ) = m * model m.primeFactors inv := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors m)
  simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,
    Rat.cast_inv,model,inv,one_div] using h

set_option maxHeartbeats 650000 in
theorem bound (hz : 1 ≤ z) (hm : 0 < m) :
    model (mask m z) inv * m.totient * Real.log ((z:ℝ)+1) ≤ m := by
  let S := mask m z ∪ m.primeFactors
  have hp : Primes S := fun p h =>
    (Finset.mem_union.mp h).elim (prime m z p) Nat.prime_of_mem_primeFactors
  have hs : Disjoint (mask m z) m.primeFactors := Finset.disjoint_left.mpr
    fun _ h hh => (mem.mp h).2.2 (Nat.dvd_of_mem_primeFactors hh)
  have hc (p) (hr : Nat.Prime p) (hu : p ≤ z) : p ∈ S := by
    by_cases h : p ∣ m
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hr,h,hm.ne'⟩)
    exact Finset.mem_union_left _ (mem.mpr ⟨hr,hu,h⟩)
  have hh := mul_le_mul_of_nonneg_left (full hz hp hc) (Nat.cast_nonneg (α := ℝ) m)
  rw [mul_one,model,Finset.prod_union hs] at hh
  rw [totient,model,model]
  exact le_trans (le_of_eq (by ring)) hh

set_option maxHeartbeats 650000 in
theorem limits {p : ℕ} (h : p ∈ mask m z) :
    0 ≤ inv p ∧ inv p ≤ 1/2 ∧ inv p ≤ 3/p := by
  have hh := (mem.mp h).1.two_le
  unfold inv
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hh),
    div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)⟩

end FiveCycle.PrimeMask
end

/- Upstream section ShortLogSum. -/
section
open scoped BigOperators Classical
open Real FiveCycle.MasterCrt

namespace FiveCycle.ShortLogSum

set_option maxHeartbeats 480000 in
theorem bound (z : ℕ) (hz : 1 ≤ z) (S : Finset ℕ) (hp : Primes S) (hs : ∀ i ∈ S, i ≤ z) :
    (∑ p ∈ S, log p * (1/(p:ℝ))) ≤ 24 * log z := by
  induction z using Nat.strong_induction_on generalizing S with
  | ind z ih =>
    by_cases h : z = 1
    · have he : S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun p hh => (not_lt.mpr ((hs p hh).trans_eq h)) (hp p hh).one_lt
      simp [he,h]
    let y := Nat.sqrt z
    let A := S.filter fun i => y < i
    let B := S.filter fun i => ¬ y < i
    have hy : 1 ≤ y := Nat.sqrt_pos.mpr hz
    have hlt : y < z := Nat.sqrt_lt_self (by omega)
    have ha : A ⊆ S := Finset.filter_subset _ _
    have hb : B ⊆ S := Finset.filter_subset _ _
    have hab : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
    have he : A ∪ B = S := Finset.filter_union_filter_not_eq _ _
    have hu := ShortHarmonic.bound A y hy fun i hi => ⟨hp i (ha hi),
      (Finset.mem_filter.mp hi).2,(hs i (ha hi)).trans (Nat.lt_succ_sqrt' z).le⟩
    have hlo := ih y hlt hy B (fun p h => hp p (hb h))
      (fun p h => le_of_not_gt (Finset.mem_filter.mp h).2)
    have hy' : (0 : ℝ) < y := Nat.cast_pos.mpr hy
    have hx : (y : ℝ)^2 ≤ z := by exact_mod_cast Nat.sqrt_le' z
    have hy2 := Real.log_le_log (by positivity) hx
    rw [Real.log_pow,Nat.cast_ofNat] at hy2
    have hhi : (∑ p ∈ A, log p * (1/(p:ℝ))) ≤ log z * 12 := by
      have hn : 0 ≤ log z := log_nonneg (by exact_mod_cast hz)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hn)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hh => mul_le_mul_of_nonneg_right
        (Real.log_le_log (Nat.cast_pos.mpr (hp p (ha hh)).pos)
          (Nat.cast_le.mpr (hs p (ha hh)))) (by positivity)
    rw [← he,Finset.sum_union hab]
    linarith only [hhi,hlo,hy2]

end FiveCycle.ShortLogSum
end

/- Upstream section ShortLogMoment. -/
section
open scoped BigOperators Classical
open Real FiveCycle.MasterCrt

namespace FiveCycle.ShortLogMoment

variable {S : Finset ℕ}

set_option maxHeartbeats 480000 in
noncomputable def mass (S : Finset ℕ) := ∏ p ∈ S, (1 + 1/(p:ℝ))
set_option maxHeartbeats 480000 in
noncomputable def cost (S : Finset ℕ) := ∑ p ∈ S, log p * (1/(p:ℝ))
set_option maxHeartbeats 480000 in
noncomputable def value (U : Finset ℕ) := log (modulus U) * (1/(modulus U : ℝ))

set_option maxHeartbeats 480000 in
theorem total (S : Finset ℕ) :
    mass S = ∑ U ∈ S.powerset, 1/(modulus U : ℝ) := by
  rw [mass,Finset.prod_one_add]
  exact Finset.sum_congr rfl fun U _ => by
    rw [Finset.prod_div_distrib,Finset.prod_const_one,modulus,Nat.cast_prod]

set_option maxHeartbeats 480000 in
theorem pos (S : Finset ℕ) : 0 ≤ mass S := by
  unfold mass
  exact Finset.prod_nonneg fun _ _ => by positivity

set_option maxHeartbeats 480000 in
private theorem next (hp : Primes S) {p : ℕ} (h : p ∉ S) (hpr : p.Prime) :
    (∑ U ∈ S.powerset, value (insert p U)) =
      (1 / (p:ℝ)) * (∑ U ∈ S.powerset, value U) + (log p * (1/(p:ℝ))) * mass S := by
  rw [total,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U hu => ?_
  have hi := Finset.mem_powerset.mp hu
  have hh : 0 < modulus U := Finset.prod_pos fun i h => (hp i (hi h)).pos
  have hE : modulus (insert p U) = p * modulus U :=
    Finset.prod_insert (fun h' => h (hi h'))
  rw [value,hE,Nat.cast_mul,Real.log_mul (by exact_mod_cast hpr.ne_zero)
    (by exact_mod_cast hh.ne'),value]
  ring

set_option maxHeartbeats 480000 in
theorem moment (hp : Primes S) :
    (∑ U ∈ S.powerset, value U) ≤ cost S * mass S := by
  induction S using Finset.induction_on with
  | empty => simp [value,modulus,cost]
  | @insert p S h ih =>
    have hpr := hp p (Finset.mem_insert_self _ _)
    have hs : Primes S := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hc : cost (insert p S) = log p * (1/(p:ℝ)) + cost S := Finset.sum_insert h
    have hm : mass (insert p S) = (1 + 1/(p:ℝ))*mass S := Finset.prod_insert h
    rw [Finset.sum_powerset_insert h,next hs h hpr,hc,hm]
    have hn : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hpr.one_le)
    have ha := mul_le_mul_of_nonneg_left (ih hs) (by positivity : 0 ≤ 1/(p:ℝ))
    have hb := mul_nonneg (mul_nonneg hn (sq_nonneg (1/(p:ℝ)))) (pos S)
    linarith only [ih hs,ha,hb]

end FiveCycle.ShortLogMoment
end

/- Upstream section ShortTruncate. -/
section
open scoped BigOperators Classical
open Real FiveCycle.MasterCrt FiveCycle.ShortLogMoment

namespace FiveCycle.ShortTruncate

variable {S : Finset ℕ}

set_option maxHeartbeats 480000 in
theorem small (hp : Primes S) (N : ℕ) :
    (∑ U ∈ S.powerset, if modulus U ≤ N then 1/(modulus U : ℝ) else 0) ≤
      1 + log N := by
  let V := S.powerset.filter fun U => modulus U ≤ N
  have he (U) (h : U ∈ V) : (modulus U).primeFactors = U :=
    Nat.primeFactors_prod fun _ hi => hp _ (Finset.mem_powerset.mp (Finset.mem_filter.mp h).1 hi)
  have hi : Set.InjOn modulus ↑V := by
    intro U hu W hw h
    exact (he U hu).symm.trans ((congrArg Nat.primeFactors h).trans (he W hw))
  have hs : V.image modulus ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hh,hN⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_Icc.mpr ⟨Finset.prod_pos fun i h => (hp i (Finset.mem_powerset.mp hh h)).pos,hN⟩
  have hh := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  rw [← Finset.sum_filter]
  refine le_trans ?_ hh
  have hu := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (i:ℝ)⁻¹)
    hs (fun i _ _ => by positivity)
  rw [Finset.sum_image hi] at hu
  simpa only [one_div] using hu

set_option maxHeartbeats 480000 in
theorem mertens {z : ℕ} (hz : 1 < z) (hp : Primes S) (hs : ∀ i ∈ S, i ≤ z) :
    mass S ≤ 2 * (1 + 48 * log z) := by
  let L := 48 * log z
  have ht : 0 < L := mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hz))
  have hl : log (↑(z^48 : ℕ) : ℝ) = L := by
    rw [Nat.cast_pow,Real.log_pow]
    norm_num [L]
  have hi : L * mass S ≤ L * (1+L) + (∑ U ∈ S.powerset, value U) := by
    have hh := small hp (z^48)
    rw [hl] at hh
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hh ht.le) le_rfl)
    rw [total,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun U hu => ?_
    have hpos : 0 < modulus U :=
      Finset.prod_pos fun i h => (hp i (Finset.mem_powerset.mp hu h)).pos
    split
    · exact le_add_of_nonneg_right (mul_nonneg (Real.log_nonneg
        (by exact_mod_cast hpos : (1:ℝ) ≤ modulus U)) (by positivity))
    · next hn =>
      rw [mul_zero,zero_add]
      have hR : 0 < (↑(z^48 : ℕ) : ℝ) := by
        have : 0 < z := by omega
        positivity
      have hh' := Real.log_le_log hR (Nat.cast_le.mpr (le_of_not_ge hn))
      rw [hl] at hh'
      exact mul_le_mul_of_nonneg_right hh' (by positivity)
  have hc : cost S ≤ 24 * log z := ShortLogSum.bound z hz.le S hp hs
  have hm := (moment hp).trans (mul_le_mul_of_nonneg_right hc (ShortLogMoment.pos S))
  apply le_of_mul_le_mul_left _ ht
  unfold L at *
  linarith only [hi,hm]

end FiveCycle.ShortTruncate
end

/- Upstream section OldGap. -/
section
open scoped BigOperators Classical
namespace FiveCycle.OldGap

open NeighbourClass OldProjection NeighbourPhysical

private theorem scale (L : ℕ) {u V : ℝ} (hv : 0 < V)
    (h : ((L : ℝ) + 1) * Real.log (2*V) < u) :
    2*V * Real.exp (-u) < (1 / (2*V)) ^ L := by
  have hh : (2*V)^(L+1) < Real.exp u := by
    rw [← Real.log_lt_iff_lt_exp (by positivity), Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_pow, one_pow, div_lt_div_iff₀
    (Real.exp_pos _) (by positivity), one_mul]
  rwa [pow_succ'] at hh

private theorem retention (t : ℕ) {C q : ℝ} (hq : q ≤ 1/2) (hc : 2^t ≤ C) :
    1 ≤ C * (1-q)^t := by
  calc
    _ = (2:ℝ)^t * (1/2)^t := by rw [← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul hc (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      (by positivity) (le_trans (by positivity) hc)

private theorem loss (s : ℕ) {p q e : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 1/2) (he : 0 ≤ e) (hes : e ≤ s) :
    (1-q)^s + Real.exp (-(q*(1-q)*e)/2) ≤ 2 * Real.exp (-(p*e/4)) := by
  rw [two_mul]
  apply add_le_add
  · have hh : 1-q ≤ Real.exp (-q) := by
      convert Real.add_one_le_exp (-q) using 1
      ring
    refine (pow_le_pow_left₀ (by linarith) hh s).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hb := mul_le_mul hpq hes he (hp.trans hpq)
    nlinarith
  · rw [Real.exp_le_exp]
    have hb : p * (1/2) ≤ q * (1-q) :=
      mul_le_mul hpq (by linarith) (by norm_num) (hp.trans hpq)
    linarith [mul_le_mul_of_nonneg_right hb he]

theorem fourier_gap (s L t : ℕ) {p q e G H V : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 1/2) (he : 0 ≤ e) (hes : e ≤ s)
    (hg : 2^t ≤ G) (hh : 1 ≤ H) (hv : G * H ≤ V)
    (hlog : ((L : ℝ) + 1) * Real.log (2*V) < p*e/4) :
    V * ((1-q)^s + Real.exp (-(q*(1-q)*e)/2)) <
      G * H * ((1-q)^t * (1 / G / H / 2) ^ L) := by
  have hgh : 2^t ≤ G * H := hg.trans (le_mul_of_one_le_right
    (le_trans (by positivity) hg) hh)
  have hpos : 0 < G * H := lt_of_lt_of_le (by positivity) hgh
  have hvpos := hpos.trans_le hv
  calc
    _ ≤ V * (2 * Real.exp (-(p*e/4))) :=
      mul_le_mul_of_nonneg_left (loss s hp hpq hq he hes) hvpos.le
    _ = 2*V * Real.exp (-(p*e/4)) := by ring
    _ < (1/(2*V))^L := scale L hvpos hlog
    _ ≤ (1/(2*(G*H)))^L := pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by linarith)) _
    _ ≤ _ := by
      rw [← mul_assoc (G*H), div_div, div_div, ← mul_assoc G H 2, mul_comm (G * H) (2 : ℝ)]
      exact le_mul_of_one_le_left (by positivity) (retention t hq hgh)

theorem gap_of_bounds {d Q R : ℕ} [NeZero d] [NeZero Q] [NeZero R]
    (B : Finset ℕ) (K : Subgroup (ZMod Q)ˣ) (L t E : ℕ) {p q e : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1/2) (he : 0 ≤ e)
    (hs : 0 < B.card) (hes : e ≤ B.card)
    (ht : 2^t ≤ Fintype.card (oldGroup (ZMod d)ˣ K E))
    (hcoll : 64 * L * (B.card : ℝ) * (p * Fintype.card (lateGroup (ZMod R)ˣ E))^2 ≤ 1)
    (hlog : ((L : ℝ) + 1) * Real.log (2 * Fintype.card (V d Q R)) < p*e/4) :
    Gap B p q e L t E R K d := by
  let G := oldGroup (ZMod d)ˣ K E
  let H := lateGroup (ZMod R)ˣ E
  have hh : 0 < Fintype.card H := Fintype.card_pos
  constructor
  · refine ⟨4 * (B.card : ℝ) * (2*p*Fintype.card H), by positivity, ?_, ?_⟩
    · exact le_of_eq (by ring)
    · change 64 * L * (B.card : ℝ) * (p * Fintype.card H)^2 ≤ 1 at hcoll
      linarith
  · have hc : Fintype.card G * Fintype.card H ≤ Fintype.card (V d Q R) := by
      rw [← Fintype.card_prod]
      exact Fintype.card_le_of_surjective (project K E) (project_onto K E)
    rw [Fintype.card_prod (α := G) (β := H), Nat.cast_mul]
    exact fourier_gap B.card L t (G := Fintype.card G) (H := Fintype.card H) hp.le hpq hq he hes (by exact_mod_cast ht)
      (by exact_mod_cast (show 1 ≤ Fintype.card H from hh)) (by exact_mod_cast hc) hlog

end FiveCycle.OldGap
end

/- Upstream section OldLateCard. -/
section
open scoped BigOperators Classical

namespace FiveCycle.OldLateCard

open OldPowerImage OldProjection LocalImage

variable {ι U : Type*} {G : ι → Type*} [CommGroup U] [∀ i, CommGroup (G i)]

theorem localImage_eq_powerImage_top (ρ : (∀ i, G i) ≃* U) (E : ℕ) :
    localImage ρ (fun _ => E) = powerImage (⊤ : Subgroup U) E := by
  ext z
  rw [mem_localImage_iff, mem_powerImage_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨ρ x, Subgroup.mem_top _, (map_pow ρ x E).symm.trans hx⟩
  · rintro ⟨y, _, hy⟩
    obtain ⟨x, rfl⟩ := ρ.surjective y
    exact ⟨x, (map_pow ρ x E).trans hy⟩

private theorem index_powerImage_top_eq_card_torsion [Finite U] (E : ℕ) :
    (powerImage (⊤ : Subgroup U) E).index = Nat.card {z : U // z ^ E = 1} := by
  let e : {z : ↥(⊤ : Subgroup U) // (z : U) ^ E = 1} ≃ {z : U // z ^ E = 1} :=
    { toFun := fun z => ⟨z.val.val, z.property⟩
      invFun := fun z => ⟨⟨z.val, Subgroup.mem_top _⟩, z.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  rw [index_powerImage, Subgroup.index_top, one_mul, Nat.card_congr e]

variable [Fintype ι] [∀ i, Finite (G i)]

theorem card_lateGroup_eq_prod_roots [Fintype U] (ρ : (∀ i, G i) ≃* U) (E : ℕ) :
    Fintype.card (lateGroup U E) = ∏ i, Nat.card {z : G i // z ^ E = 1} := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (U ⧸ powerImage (⊤ : Subgroup U) E) = _
  rw [← Subgroup.index_eq_card, ← localImage_eq_powerImage_top ρ E]
  exact index_eq_prod_card_roots ρ (fun _ => E)

theorem card_torsion_eq_prod_roots [Finite U] (ρ : (∀ i, G i) ≃* U) (E : ℕ) :
    Nat.card {z : U // z ^ E = 1} = ∏ i, Nat.card {z : G i // z ^ E = 1} := by
  rw [← index_powerImage_top_eq_card_torsion, ← localImage_eq_powerImage_top ρ E]
  exact index_eq_prod_card_roots ρ (fun _ => E)

theorem card_lateGroup_le [Fintype U] [∀ i, IsCyclic (G i)]
    (ρ : (∀ i, G i) ≃* U) {E : ℕ} (hE : 0 < E) :
    Fintype.card (lateGroup U E) ≤ E ^ Fintype.card ι := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (U ⧸ powerImage (⊤ : Subgroup U) E) ≤ _
  rw [← Subgroup.index_eq_card, ← localImage_eq_powerImage_top ρ E]
  simpa only [Finset.prod_const, Finset.card_univ] using index_le ρ (fun _ => E) (fun _ => hE)

end FiveCycle.OldLateCard
end

/- Upstream section RoughSize. -/
section
open scoped BigOperators Classical
namespace FiveCycle.RoughSize

open MasterCrt OldProjection OldLateCard NeighbourPhysical

theorem unit_card (r : ℕ) [NeZero r] : Fintype.card (ZMod r)ˣ ≤ r := by
  rw [ZMod.card_units_eq_totient]
  exact Nat.totient_le _

theorem ambient_card (d Q R : ℕ) [NeZero d] [NeZero Q] [NeZero R] :
    Fintype.card (V d Q R) ≤ d * (Q * R) := by
  unfold V
  rw [Fintype.card_prod, Fintype.card_prod]
  exact Nat.mul_le_mul (unit_card d) (Nat.mul_le_mul (unit_card Q) (unit_card R))

theorem late_card {R E k : ℕ} [NeZero R] (hs : Squarefree R)
    (hk : R.primeFactors.card ≤ k) (hE : 0 < E) :
    Fintype.card (lateGroup (ZMod R)ˣ E) ≤ E^k := by
  have hp : Primes R.primeFactors := fun _ h => (Nat.mem_primeFactors.mp h).1
  letI : ∀ i : ↥R.primeFactors, Fact (Nat.Prime i.val) := fun i => ⟨hp i.val i.property⟩
  let e := (split hp).symm.trans (Units.mapEquiv
    (ZMod.ringEquivCongr (Nat.prod_primeFactors_of_squarefree hs)).toMulEquiv)
  refine (card_lateGroup_le (G := fun i : ↥R.primeFactors => (ZMod i.val)ˣ) e hE).trans ?_
  rw [Fintype.card_coe]
  exact Nat.pow_le_pow_right hE hk

end FiveCycle.RoughSize
end

/- Upstream section OldPrimeList. -/
section
open scoped BigOperators Classical
namespace FiveCycle.OldPrimeList

open NeighbourClass NeighbourSupport NeighbourPhysical OldProjection OldPowerImage
open LocalImage OldGap RoughSize

theorem union_bounds {p : ℝ} {L : ℕ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hL : 0 < L) :
    p ≤ 1 - (1-p)^L ∧ 1 - (1-p)^L ≤ (L : ℝ)*p := by
  have hh : ∀ i : ℕ, 1 - (1-p)^i ≤ (i : ℝ)*p := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hu : (1-p)^i ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1) (show 1-p ≤ 1 by linarith)
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right hu hp]
  refine ⟨?_, hh L⟩
  have h := pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (show 1-p ≤ 1 by linarith)
    (show 1 ≤ L from hL)
  rw [pow_one] at h
  linarith

variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, CommGroup (G i)] {d Q : ℕ}
  [NeZero d] [NeZero Q]

theorem of_eligible (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B T : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (R : ℕ → ℕ) [∀ a, NeZero (R a)] (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (t E L W total k Y : ℕ) (p q e : ℝ)
    (he : 0 ≤ e) (hes : e ≤ B.card) (hs : 0 < B.card)
    (hp : 0 < p) (hp1 : p ≤ 1) (hL : 0 < L) (hE : 0 < E)
    (heq : q = 1 - (1-p)^L) (hpL : (L : ℝ)*p ≤ 1/2)
    (hcoll : 64 * L * (B.card : ℝ) * (p * (E : ℝ)^k)^2 ≤ 1)
    (hlog : ((L : ℝ) + 1) * Real.log (2 * ((d * (Q * Y) : ℕ) : ℝ)) < p*e/4)
    (hrough : ∀ a ∈ T, Squarefree (R a) ∧ (R a).primeFactors.card ≤ k ∧ R a ≤ Y)
    (hlift : ∀ a ∈ T, ∀ i ∈ B, (r a i : ZMod (R a)) = i)
    (hlists : ∀ (m : ι → ℕ), (∀ i, 0 < m i) → (∏ i, m i) ≤ W^2 →
      let K := localImage ρ m
      (powerImage K E).index ≤ W^2 * Nat.card {z : (ZMod Q)ˣ // z ^ E = 1} →
      ∀ g : oldGroup (ZMod d)ˣ K E, Odd (orderOf (g ^ L)) →
        (∃ J ⊆ B, (∏ i ∈ J, labels K E u v i) = g) →
        ∃ U ⊆ T, total ≤ U.card ∧ ∀ a ∈ U, Eligible B t a (R a) K E (g ^ L)) :
    primeLists ρ B T u v R r t E L W total p q e := by
  intro m hm hmW K hindex g t₀ hodd hrep hloss
  obtain ⟨U, hU, hnum, ha⟩ := hlists m hm hmW hindex g hodd hrep
  obtain ⟨hpq, hq⟩ := union_bounds hp.le hp1 hL
  rw [← heq] at hpq hq
  refine ⟨U, hU, hnum, ?_⟩
  intro a hin
  obtain ⟨hsq, hk, hy⟩ := hrough a (hU hin)
  refine ⟨hlift a (hU hin), ha a hin, gap_of_bounds B K L t₀ E hp hpq (hq.trans hpL)
    he hs hes hloss ?_ ?_⟩
  · have hc : (Fintype.card (lateGroup (ZMod (R a))ˣ E) : ℝ) ≤ (E : ℝ)^k := by
      exact_mod_cast late_card hsq hk hE
    refine le_trans ?_ hcoll
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hc hp.le) _) (by positivity)
  · have hc : Fintype.card (V d Q (R a)) ≤ d * (Q * Y) :=
      (ambient_card d Q (R a)).trans (Nat.mul_le_mul_left d (Nat.mul_le_mul_left Q hy))
    have hc' : (Fintype.card (V d Q (R a)) : ℝ) ≤ ((d * (Q * Y) : ℕ) : ℝ) := by
      exact_mod_cast hc
    have hpos : 0 < Fintype.card (V d Q (R a)) := Fintype.card_pos
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hc' (by norm_num))) (by positivity)) hlog

end FiveCycle.OldPrimeList
end

/- Upstream section MasterDiagonal. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MasterDiagonal

variable {ι : Type*}

def integerTupleProduct (b : ι → ℕ) {j : ℕ} (u : Fin j → ι) : ℕ :=
  ∏ k, b (u k)

variable [Fintype ι]

noncomputable def diagonalFiber (b : ι → ℕ) {j : ℕ} (u : Fin j → ι) : Finset (Fin j → ι) :=
  Finset.univ.filter fun v => integerTupleProduct b u = integerTupleProduct b v

noncomputable def diagonalCount (b : ι → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun uv : (Fin j → ι) × (Fin j → ι) =>
    integerTupleProduct b uv.1 = integerTupleProduct b uv.2).card

theorem card_diagonalFiber_le_factorial (b : ι → ℕ) (hb : Function.Injective b)
    (hPrime : ∀ i, (b i).Prime) {j : ℕ} (u : Fin j → ι) :
    (diagonalFiber b u).card ≤ j.factorial := by
  let labels (v : Fin j → ι) := List.ofFn (fun k : Fin j => b (v k))
  have hProd (v : Fin j → ι) : (labels v).prod = integerTupleProduct b v :=
    List.prod_ofFn
  have hFactors (v : Fin j → ι) : (labels v).Perm (integerTupleProduct b v).primeFactorsList := by
    apply Nat.primeFactorsList_unique (hProd v)
    intro p hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    exact hPrime (v k)
  have hInj : Function.Injective labels := by
    intro v w h
    have hab := List.ofFn_injective h
    exact funext fun k => hb (congrFun hab k)
  calc
    _ ≤ (labels u).permutations.toFinset.card := by
      apply Finset.card_le_card_of_injOn labels _ hInj.injOn
      intro v hv
      have hEq : integerTupleProduct b u = integerTupleProduct b v :=
        (Finset.mem_filter.mp hv).2
      have hPerm : (labels v).Perm (labels u) :=
        (hFactors v).trans (hEq ▸ (hFactors u).symm)
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr hPerm)
    _ ≤ (labels u).permutations.length := List.toFinset_card_le _
    _ = _ := by simp only [List.length_permutations, labels, List.length_ofFn]

theorem diagonalCount_le_card_pow_mul_factorial (b : ι → ℕ) (hb : Function.Injective b)
    (hPrime : ∀ i, (b i).Prime) (j : ℕ) :
    diagonalCount b j ≤ (Fintype.card ι) ^ j * j.factorial := by
  let weight (uv : (Fin j → ι) × (Fin j → ι)) : ℕ :=
    if integerTupleProduct b uv.1 = integerTupleProduct b uv.2 then 1 else 0
  have hCount : diagonalCount b j = ∑ u : Fin j → ι, (diagonalFiber b u).card := by
    calc
      _ = ∑ uv, weight uv := by
        unfold diagonalCount weight
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      _ = ∑ u : Fin j → ι, ∑ v : Fin j → ι, weight (u, v) := Fintype.sum_prod_type weight
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u _
        unfold diagonalFiber weight
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
  rw [hCount]
  calc
    _ ≤ ∑ _u : Fin j → ι, j.factorial :=
      Finset.sum_le_sum (fun u _ => card_diagonalFiber_le_factorial b hb hPrime u)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ, Fintype.card_pi_const]

omit [Fintype ι] in

theorem unit_tupleProduct_eq_iff_dvd_natAbs_sub {W j : ℕ} (b : ι → ℕ)
    (b' : ι → (ZMod W)ˣ) (hb' : ∀ i, ((b' i : (ZMod W)ˣ) : ZMod W) = (b i : ZMod W))
    (u v : Fin j → ι) :
    MasterEnergy.tupleProduct b' u = MasterEnergy.tupleProduct b' v ↔
      W ∣ Int.natAbs ((integerTupleProduct b u : ℤ) - (integerTupleProduct b v : ℤ)) := by
  have hCast (w : Fin j → ι) :
      ((MasterEnergy.tupleProduct b' w : (ZMod W)ˣ) : ZMod W) =
        (integerTupleProduct b w : ZMod W) := by
    change Units.coeHom (ZMod W) (∏ k, b' (w k)) = (integerTupleProduct b w : ZMod W)
    rw [map_prod]
    simp only [Units.coeHom_apply, integerTupleProduct, Nat.cast_prod, hb']
  rw [← Units.val_inj, hCast u, hCast v, eq_comm, ZMod.natCast_eq_natCast_iff,
    Nat.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]

noncomputable def residualCount (b : ι → ℕ) (W j : ℕ) : ℕ :=
  (Finset.univ.filter fun uv : (Fin j → ι) × (Fin j → ι) =>
    integerTupleProduct b uv.1 ≠ integerTupleProduct b uv.2 ∧
      W ∣ Int.natAbs ((integerTupleProduct b uv.1 : ℤ) - (integerTupleProduct b uv.2 : ℤ))).card

theorem collisionCount_eq_diagonalCount_add_residualCount {W : ℕ} (b : ι → ℕ)
    (b' : ι → (ZMod W)ˣ) (hb' : ∀ i, ((b' i : (ZMod W)ˣ) : ZMod W) = (b i : ZMod W))
    (j : ℕ) :
    MasterEnergy.collisionCount b' j = diagonalCount b j + residualCount b W j := by
  let P (uv : (Fin j → ι) × (Fin j → ι)) :=
    integerTupleProduct b uv.1 = integerTupleProduct b uv.2
  let R (uv : (Fin j → ι) × (Fin j → ι)) :=
    W ∣ Int.natAbs ((integerTupleProduct b uv.1 : ℤ) - (integerTupleProduct b uv.2 : ℤ))
  have hImp (uv : (Fin j → ι) × (Fin j → ι)) (h : P uv) : R uv := by
    dsimp [P] at h
    simp [R, h]
  unfold MasterEnergy.collisionCount diagonalCount residualCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext uv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      unit_tupleProduct_eq_iff_dvd_natAbs_sub b b' hb']
    change R uv ↔ P uv ∨ ¬ P uv ∧ R uv
    by_cases h : P uv
    · simp [h, hImp uv h]
    · simp [h]
  · exact Finset.disjoint_left.mpr fun uv h₁ h₂ =>
      (Finset.mem_filter.mp h₂).2.1 (Finset.mem_filter.mp h₁).2

end FiveCycle.MasterDiagonal
end

/- Upstream section PeriodRemainder. -/
section
open scoped BigOperators ComplexConjugate

namespace FiveCycle.PeriodRemainder

theorem sum_range_eq_remainder {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (P : ℕ) (hper : Function.Periodic f P)
    (hzero : ∑ i ∈ Finset.range P, f i = 0) (N : ℕ) :
    (∑ i ∈ Finset.range N, f i) = ∑ i ∈ Finset.range (N % P), f i := by
  have shift (k i : ℕ) : f (P * k + i) = f i := by
    rw [Nat.add_comm, Nat.mul_comm P k]
    exact hper.nat_mul k i
  have whole (k : ℕ) : (∑ i ∈ Finset.range (P * k), f i) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
      exact (Finset.sum_congr rfl (fun i _ => shift k i)).trans hzero
  calc
    (∑ i ∈ Finset.range N, f i) =
        ∑ i ∈ Finset.range (P * (N / P) + N % P), f i := by
      rw [Nat.add_comm, Nat.mod_add_div]
    _ = ∑ i ∈ Finset.range (N % P), f (P * (N / P) + i) := by
      rw [Finset.sum_range_add, whole, zero_add]
    _ = _ := Finset.sum_congr rfl (fun i _ => shift (N / P) i)

theorem partial_le (f : ℕ → ℂ) (P : ℕ) (hP : 0 < P)
    (hper : ∀ i, f (i + P) = f i)
    (hzero : ∑ i ∈ Finset.range P, f i = 0)
    (hnorm : ∀ i, ‖f i‖ ≤ 1) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, f i‖ ≤ (P : ℝ) := by
  rw [sum_range_eq_remainder f P hper hzero N]
  calc
    ‖∑ i ∈ Finset.range (N % P), f i‖ ≤ ∑ i ∈ Finset.range (N % P), ‖f i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (N % P), (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ => hnorm i)
    _ = ((N % P : ℕ) : ℝ) := by simp
    _ ≤ (P : ℝ) := by exact_mod_cast (Nat.mod_lt N hP).le

theorem pair_le (f g : ℕ → ℂ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hf : ∀ i, f (i + m) = f i) (hg : ∀ i, g (i + n) = g i)
    (hzero : ∑ i ∈ Finset.range (m * n), f i * conj (g i) = 0)
    (hfn : ∀ i, ‖f i‖ ≤ 1) (hgn : ∀ i, ‖g i‖ ≤ 1) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, f i * conj (g i)‖ ≤ ((m * n : ℕ) : ℝ) := by
  have hf' : Function.Periodic f m := hf
  have hg' : Function.Periodic g n := hg
  have hfmn : Function.Periodic f (m * n) := by
    rw [Nat.mul_comm]
    exact hf'.nat_mul n
  have hgmn : Function.Periodic g (m * n) := hg'.nat_mul m
  refine partial_le (fun i => f i * conj (g i)) (m * n) (Nat.mul_pos hm hn)
    (fun i => by rw [hfmn i, hgmn i]) hzero ?_ N
  intro i
  rw [norm_mul, Complex.norm_conj]
  simpa only [mul_one] using mul_le_mul (hfn i) (hgn i) (norm_nonneg _) zero_le_one

end FiveCycle.PeriodRemainder
end
