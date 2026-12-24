import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part005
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

/- Adapted from BPSW.ShortRange in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Real BPSW.ShortPair BPSW.ShortJoin BPSW.ShortTail BPSW.ShortLocal

namespace BPSW.ShortRange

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

end BPSW.ShortRange
end

/- Adapted from BPSW.ShortCount in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.ShortPair BPSW.ShortJoin BPSW.ShortRange

namespace BPSW.ShortCount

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

end BPSW.ShortCount
end

/- Adapted from BPSW.ShortSieve in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.ShortPair BPSW.ShortJoin BPSW.ShortTail BPSW.ShortRange
open BPSW.ShortCount BPSW.MasterCrt

namespace BPSW.ShortSieve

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

end BPSW.ShortSieve
end

/- Adapted from BPSW.PrimeModel in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ShortPair

namespace BPSW.PrimeModel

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

end BPSW.PrimeModel
end

/- Adapted from BPSW.PrimeClassPrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.PrimeClassPrice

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

end BPSW.PrimeClassPrice
end

/- Adapted from BPSW.MarkSplit in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkSplit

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

end BPSW.MarkSplit
end

/- Adapted from BPSW.SieveChebyshev in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SieveChebyshev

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

end BPSW.SieveChebyshev
end

/- Adapted from BPSW.ScoreAffine in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortRange

namespace BPSW.ScoreAffine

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

end BPSW.ScoreAffine
end

/- Adapted from BPSW.CleanLarge in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.CleanLarge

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

end BPSW.CleanLarge
end

/- Adapted from BPSW.PrimeMask in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ShortPair BPSW.PrimeModel

namespace BPSW.PrimeMask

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

end BPSW.PrimeMask
end

/- Adapted from BPSW.ShortLogSum in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Real BPSW.MasterCrt

namespace BPSW.ShortLogSum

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

end BPSW.ShortLogSum
end

/- Adapted from BPSW.ShortLogMoment in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Real BPSW.MasterCrt

namespace BPSW.ShortLogMoment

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

end BPSW.ShortLogMoment
end

/- Adapted from BPSW.ShortTruncate in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Real BPSW.MasterCrt BPSW.ShortLogMoment

namespace BPSW.ShortTruncate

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

end BPSW.ShortTruncate
end

/- Adapted from BPSW.OldGap in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.OldGap

open NegFifteenClass OldProjection NegFifteenPhysical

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

end BPSW.OldGap
end

/- Adapted from BPSW.OldLateCard in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.OldLateCard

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

end BPSW.OldLateCard
end

/- Adapted from BPSW.RoughSize in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.RoughSize

open MasterCrt OldProjection OldLateCard NegFifteenPhysical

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

end BPSW.RoughSize
end

/- Adapted from BPSW.OldPrimeList in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.OldPrimeList

open NegFifteenClass NegFifteenSupport NegFifteenPhysical OldProjection OldPowerImage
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

end BPSW.OldPrimeList
end

/- Adapted from BPSW.MasterDiagonal in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MasterDiagonal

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

end BPSW.MasterDiagonal
end

/- Adapted from BPSW.PeriodRemainder in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators ComplexConjugate

namespace BPSW.PeriodRemainder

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

end BPSW.PeriodRemainder
end

/- Adapted from BPSW.PrimitivePair in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators ComplexConjugate Classical

namespace BPSW.PrimitivePair

private theorem inv_eq_conj {m : ℕ} (f : DirichletCharacter ℂ m) (x : ZMod m) :
    f⁻¹ x = conj (f x) := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases hx : IsUnit x
  · apply Complex.inv_eq_conj
    rw [← hx.unit_spec]
    exact f.unit_norm_eq_one hx.unit
  · rw [f.map_nonunit hx, inv_zero, map_zero]

private theorem sum_range_eq_sum_zmod {M : ℕ} [NeZero M] (w : ZMod M → ℂ) :
    (∑ i ∈ Finset.range M, w (i : ZMod M)) = ∑ z : ZMod M, w z := by
  let e : Fin M ≃ ZMod M :=
    { toFun := fun i => (i.val : ZMod M)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e (fun i => w (i.val : ZMod M)) w (fun _ => rfl)

theorem sum_full_eq_zero {m n : ℕ} [NeZero m] [NeZero n]
    (f : DirichletCharacter ℂ m) (g : DirichletCharacter ℂ n)
    (hf : f.IsPrimitive) (hg : g.IsPrimitive) (hne : m ≠ n) :
    (∑ i ∈ Finset.range (m * n), f (i : ZMod m) * conj (g (i : ZMod n))) = 0 := by
  letI : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let dm : m ∣ m * n := dvd_mul_right m n
  let dn : n ∣ m * n := dvd_mul_left n m
  let F : DirichletCharacter ℂ (m * n) := DirichletCharacter.changeLevel dm f
  let G : DirichletCharacter ℂ (m * n) := DirichletCharacter.changeLevel dn g
  have hF : F.conductor = m := (f.conductor_changeLevel dm).trans hf
  have hG : G.conductor = n := (g.conductor_changeLevel dn).trans hg
  have hFG : F ≠ G := fun h => hne (hF.symm.trans ((congrArg DirichletCharacter.conductor h).trans hG))
  let w := F * G⁻¹
  have hSum : (∑ z : ZMod (m * n), w z) = 0 :=
    MulChar.sum_eq_zero_of_ne_one (fun h => hFG (mul_inv_eq_one.mp h))
  have hAt (i : ℕ) : f (i : ZMod m) * conj (g (i : ZMod n)) = w (i : ZMod (m * n)) := by
    by_cases hi : IsUnit (i : ZMod (m * n))
    · have hCoprime : IsCoprime (i : ℤ) ((m * n : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime _ _).mp hi)
      have hfi : F (i : ZMod (m * n)) = f (i : ZMod m) := by
        simpa only [Int.cast_natCast] using f.changeLevel_eq_cast_of_dvd' dm hCoprime
      have hgi : G (i : ZMod (m * n)) = g (i : ZMod n) := by
        simpa only [Int.cast_natCast] using g.changeLevel_eq_cast_of_dvd' dn hCoprime
      change _ = (F * G⁻¹) (i : ZMod (m * n))
      rw [MulChar.mul_apply, inv_eq_conj, hfi, hgi]
    · rw [w.map_nonunit hi]
      by_cases him : i.Coprime m
      · have hin : ¬ i.Coprime n := fun h =>
          hi ((ZMod.isUnit_iff_coprime _ _).mpr (him.mul_right h))
        rw [g.map_nonunit (fun h => hin ((ZMod.isUnit_iff_coprime _ _).mp h)), map_zero, mul_zero]
      · rw [f.map_nonunit (fun h => him ((ZMod.isUnit_iff_coprime _ _).mp h)), zero_mul]
  calc
    _ = ∑ i ∈ Finset.range (m * n), w (i : ZMod (m * n)) :=
      Finset.sum_congr rfl fun i _ => hAt i
    _ = ∑ z : ZMod (m * n), w z := sum_range_eq_sum_zmod _
    _ = _ := hSum

theorem partial_le {m n : ℕ} [NeZero m] [NeZero n]
    (f : DirichletCharacter ℂ m) (g : DirichletCharacter ℂ n)
    (hf : f.IsPrimitive) (hg : g.IsPrimitive) (hne : m ≠ n) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, f (i : ZMod m) * conj (g (i : ZMod n))‖ ≤ ((m * n : ℕ) : ℝ) := by
  refine PeriodRemainder.pair_le (fun i => f (i : ZMod m)) (fun i => g (i : ZMod n)) m n
    (NeZero.pos m) (NeZero.pos n) ?_ ?_ (sum_full_eq_zero f g hf hg hne)
    (fun i => f.norm_le_one _) (fun i => g.norm_le_one _) N
  · intro i
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  · intro i
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]

end BPSW.PrimitivePair
end

/- Adapted from BPSW.PrimitiveSupport in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.PrimitiveSupport

theorem isPrimitive_iff_prime_kernel_witnesses {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) :
    χ.IsPrimitive ↔ ∀ p : ℕ, p.Prime → ∀ hp : p ∣ m,
      ∃ u : (ZMod m)ˣ, ZMod.unitsMap (Nat.div_dvd_of_dvd hp) u = 1 ∧ χ u ≠ 1 := by
  constructor
  · intro hPrim p hPrime hp
    have hd : m / p ∣ m := Nat.div_dvd_of_dvd hp
    by_contra hNoWitness
    have hFactor : χ.FactorsThrough (m / p) := by
      apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr
      intro u hu
      have hVal : χ u = 1 := by
        by_contra hNontrivial
        exact hNoWitness ⟨u, MonoidHom.mem_ker.mp hu, hNontrivial⟩
      apply MonoidHom.mem_ker.mpr
      exact Units.ext (by simpa only [MulChar.coe_toUnitHom, Units.val_one] using hVal)
    have hCond : χ.conductor ∣ m / p :=
      (χ.mem_conductorSet_iff_conductor_dvd hd).mp hFactor
    rw [show χ.conductor = m from hPrim] at hCond
    have hDivPos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hp) hPrime.pos
    exact (Nat.not_le_of_lt (Nat.div_lt_self (NeZero.pos m) hPrime.one_lt))
      (Nat.le_of_dvd hDivPos hCond)
  · intro hWitness
    by_contra hNotPrimitive
    obtain ⟨c, hc⟩ := χ.conductor_dvd_level
    have hcOne : c ≠ 1 := by
      intro h
      apply hNotPrimitive
      change χ.conductor = m
      simpa only [h, mul_one] using hc.symm
    obtain ⟨p, hPrime, a, ha⟩ := Nat.exists_prime_and_dvd hcOne
    have hm : m = (χ.conductor * a) * p := by
      refine hc.trans ?_
      rw [ha]
      ac_rfl
    have hp : p ∣ m := ⟨χ.conductor * a, hm.trans (Nat.mul_comm _ _)⟩
    have hQuot : m / p = χ.conductor * a := by
      calc
        m / p = ((χ.conductor * a) * p) / p := congrArg (· / p) hm
        _ = χ.conductor * a := Nat.mul_div_cancel _ hPrime.pos
    have hd : m / p ∣ m := Nat.div_dvd_of_dvd hp
    have hFactor : χ.FactorsThrough (m / p) :=
      χ.factorsThrough_conductor.mono χ ⟨a, hQuot⟩ hd
    obtain ⟨u, hu, hNontrivial⟩ := hWitness p hPrime hp
    have hUnit : χ.toUnitHom u = 1 := MonoidHom.mem_ker.mp
      ((DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mp hFactor
        (MonoidHom.mem_ker.mpr hu))
    apply hNontrivial
    simpa only [MulChar.coe_toUnitHom, Units.val_one] using
      congrArg (fun z : ℂˣ => (z : ℂ)) hUnit

theorem isPrimitive_of_prime_kernel_witnesses {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m)
    (h : ∀ p : ℕ, p.Prime → ∀ hp : p ∣ m,
      ∃ u : (ZMod m)ˣ, ZMod.unitsMap (Nat.div_dvd_of_dvd hp) u = 1 ∧ χ u ≠ 1) :
    χ.IsPrimitive :=
  (isPrimitive_iff_prime_kernel_witnesses χ).mpr h

end BPSW.PrimitiveSupport
end

/- Adapted from BPSW.PrimitiveCrt in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.PrimitiveCrt

variable {S : Finset ℕ}

theorem mem_of_dvd (h : Primes S) {p : ℕ} (hp : p.Prime) (hd : p ∣ modulus S) :
    p ∈ S := by
  obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
  exact ((Nat.prime_dvd_prime_iff_eq hp (h q hq)).mp hdiv).symm ▸ hq

theorem drop (h : Primes S) (p : S) (x : (ZMod p.val)ˣ)
    (hd : modulus S / p.val ∣ modulus S) :
    ZMod.unitsMap hd (includeAt h p.val x) = 1 := by
  have he : modulus S / p.val = modulus (S.erase p.val) := by
    have hh : modulus (S.erase p.val) * p.val = modulus S :=
      Finset.prod_erase_mul S (fun r => r) p.property
    exact (Nat.div_eq_of_eq_mul_left (h _ p.property).pos hh.symm)
  suffices hh : ∀ (T : Finset ℕ) (ht : Primes T) (hts : T ⊆ S) (hp : p.val ∉ T)
      (hd' : modulus T ∣ modulus S),
      ZMod.unitsMap hd' (includeAt h p.val x) = 1 by
    revert hd
    rw [he]
    exact hh _ (fun q hq => h q (Finset.mem_of_mem_erase hq))
      (Finset.erase_subset _ _) (Finset.notMem_erase _ _)
  intro T ht hts hp hd'
  letI : NeZero (modulus S) := ⟨(Finset.prod_pos fun i hi => (h i hi).pos).ne'⟩
  let u := includeAt h p.val x
  let n := (u : ZMod (modulus S)).val
  have hn : (u : ZMod (modulus S)) = n := (ZMod.natCast_zmod_val _).symm
  have hn' : (ZMod.unitsMap hd' u : ZMod (modulus T)) = n := by
    rw [ZMod.unitsMap_val, hn, ZMod.cast_natCast hd']
  apply (split ht).injective
  rw [map_one]
  funext q
  apply Units.ext
  rw [split_nat ht _ n hn']
  have hnq : q.val ≠ p.val := fun hq => hp (hq ▸ q.property)
  have heq := split_nat h u n hn ⟨q.val, hts q.property⟩
  rw [show u = includeAt h p.val x from rfl, other h _ x _ hnq] at heq
  exact heq.symm

abbrev Word := ∀ p : ℕ, AddChar (Additive (ZMod p)ˣ) ℂ

noncomputable def value (h : Primes S) (z : Word) : (ZMod (modulus S))ˣ →* ℂ where
  toFun u := ∏ p : S, z p.val (Additive.ofMul (split h u p))
  map_one' := by simp
  map_mul' u v := by
    rw [map_mul, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    exact (z p.val).map_add_eq_mul (Additive.ofMul (split h u p)) (Additive.ofMul (split h v p))

noncomputable def character (h : Primes S) (z : Word) : DirichletCharacter ℂ (modulus S) :=
  MulChar.ofUnitHom (value h z).toHomUnits

theorem unit_value (h : Primes S) (z : Word) (u : (ZMod (modulus S))ˣ) :
    character h z u = ∏ p : S, z p.val (Additive.ofMul (split h u p)) := by
  change character h z u = value h z u
  simp [character]

theorem primitive (h : Primes S) (z : Word) (hz : ∀ p ∈ S, z p ≠ 1) :
    (character h z).IsPrimitive := by
  letI : NeZero (modulus S) :=
    ⟨(Finset.prod_pos fun i hi => (h i hi).pos).ne'⟩
  apply PrimitiveSupport.isPrimitive_of_prime_kernel_witnesses
  intro p hp hd
  have hm := mem_of_dvd h hp hd
  have hne : ∃ x : (ZMod p)ˣ, z p (Additive.ofMul x) ≠ 1 := by
    by_contra! hno
    exact hz p hm (DFunLike.ext _ _ fun x => hno x.toMul)
  obtain ⟨x,hx⟩ := hne
  refine ⟨includeAt h p x, drop h ⟨p,hm⟩ x _, ?_⟩
  rw [unit_value, Finset.prod_eq_single (⟨p,hm⟩ : S)]
  · rw [same h ⟨p,hm⟩ x]
    exact hx
  · intro q _ hq
    have hn : q.val ≠ p := fun e => hq (Subtype.ext e)
    rw [other h _ _ q hn]
    exact (z q.val).map_zero_eq_one
  · simp

end BPSW.PrimitiveCrt
end

/- Adapted from BPSW.PrimitivePower in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt

namespace BPSW.PrimitivePower

variable {S : Finset ℕ}

theorem unit_of_coordinates (n : ℕ) (u : ∀ p : ℕ, (ZMod p)ˣ)
    (hu : ∀ p ∈ S, (u p : ZMod p) = n) :
    ∃ a : (ZMod (modulus S))ˣ, (a : ZMod (modulus S)) = n := by
  have hc : n.Coprime (modulus S) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply (ZMod.isUnit_iff_coprime _ _).mp
    exact ⟨u p,hu p hp⟩
  exact (ZMod.isUnit_iff_coprime _ _).mpr hc

theorem at_nat (h : Primes S) (z : Word) (n : ℕ) (u : ∀ p : ℕ, (ZMod p)ˣ)
    (hu : ∀ p ∈ S, (u p : ZMod p) = n) :
    character h z (n : ZMod (modulus S)) =
      ∏ p ∈ S, z p (Additive.ofMul (u p)) := by
  obtain ⟨a,ha⟩ := unit_of_coordinates n u hu
  rw [← ha, unit_value, ← Finset.prod_coe_sort S (fun p => z p (Additive.ofMul (u p)))]
  apply Finset.prod_congr rfl
  intro p _
  rw [show split h a p = u p.val from Units.ext
    ((split_nat h a n ha p).trans (hu p.val p.property).symm)]

noncomputable def active (S : Finset ℕ) (z : Word) (j : ℕ) : Finset ℕ :=
  S.filter fun p => (z p) ^ j ≠ 1

theorem exists_character (h : Primes S) (z : Word) (j : ℕ) :
    ∃ χ : DirichletCharacter ℂ (modulus (active S z j)), χ.IsPrimitive ∧
      ∀ (n : ℕ) (u : ∀ p : ℕ, (ZMod p)ˣ), (∀ p ∈ S, (u p : ZMod p) = n) →
        χ (n : ZMod (modulus (active S z j))) =
          (∏ p ∈ S, z p (Additive.ofMul (u p))) ^ j := by
  have sub : active S z j ⊆ S := Finset.filter_subset _ _
  have ht : Primes (active S z j) := fun p hp => h p (sub hp)
  let y : Word := fun p => (z p) ^ j
  refine ⟨character ht y, primitive ht y (fun _ hp => (Finset.mem_filter.mp hp).2), ?_⟩
  intro n u hu
  rw [at_nat ht y n u (fun p hp => hu p (sub hp)), ← Finset.prod_pow]
  simp_rw [← AddChar.pow_apply]
  apply Finset.prod_subset sub
  intro p hp hnot
  have he : z p ^ j = 1 := by
    by_contra hn
    exact hnot (Finset.mem_filter.mpr ⟨hp,hn⟩)
  unfold y
  rw [he, AddChar.one_apply]

theorem transfer {ι : Type*} [Fintype ι] (h : Primes S) (z : Word) (j : ℕ)
    (b : ι → ℕ) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (hu : ∀ p ∈ S, ∀ i, (u p i : ZMod p) = b i)
    (t : ι → ℂ) {H : ℝ}
    (hlarge : H ≤ ‖∑ i, (t i * ∏ p ∈ S, z p (Additive.ofMul (u p i))) ^ j‖) :
    ∃ χ : DirichletCharacter ℂ (modulus (active S z j)), χ.IsPrimitive ∧
      H ≤ ‖∑ i, t i ^ j * χ (b i : ZMod (modulus (active S z j)))‖ := by
  obtain ⟨χ,hχ,he⟩ := exists_character h z j
  refine ⟨χ,hχ,?_⟩
  have eq (i : ι) := he (b i) (fun p => u p i) (fun p hp => hu p hp i)
  simp_rw [eq, ← mul_pow]
  exact hlarge

end BPSW.PrimitivePower
end

/- Adapted from BPSW.MasterBernoulli in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterBernoulli

open JointBernoulli
variable {ι : Type*}

noncomputable def expectation (S : Finset ι) (p : ι → ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ A ∈ S.powerset, bernoulliWeight S p A * f A

theorem expectation_insert {x : ι} {S : Finset ι} (hx : x ∉ S) (p : ι → ℝ) (f : Finset ι → ℝ) :
    expectation (insert x S) p f = (1-p x) * expectation S p f + p x * expectation S p (fun A => f (insert x A)) := by
  unfold expectation
  rw [Finset.sum_powerset_insert hx, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun A hA => ?_
    have ha := Finset.notMem_mono (Finset.mem_powerset.mp hA) hx
    have hs : insert x S \ A = insert x (S \ A) := by
      ext y
      by_cases hy : y = x <;> simp [hy, ha]
    rw [bernoulliWeight, hs, Finset.prod_insert (by simp [hx]), bernoulliWeight]
    ring
  · refine Finset.sum_congr rfl fun A hA => ?_
    have ha := Finset.notMem_mono (Finset.mem_powerset.mp hA) hx
    have hs : insert x S \ insert x A = S \ A := by
      ext y
      by_cases hy : y = x <;> simp [hy, hx]
    rw [bernoulliWeight, hs, Finset.prod_insert ha, bernoulliWeight]
    ring

private theorem expectation_combo (S : Finset ι) (p : ι → ℝ) (u v : ℝ) (f g : Finset ι → ℝ) :
    expectation S p (fun A => u * f A + v * g A) = u * expectation S p f + v * expectation S p g := by
  simp only [expectation, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem thin (S : Finset ι) (p q : ι → ℝ) (f : Finset ι → ℝ) :
    expectation S p (fun A => expectation A q f) =
    expectation S (fun i => p i * q i) f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [expectation, bernoulliWeight]
  | @insert x S hx ih =>
    rw [expectation_insert hx, expectation_insert hx, ih]
    have he : expectation S p (fun A => expectation (insert x A) q f) =
        expectation S p (fun A => (1-q x) * expectation A q f +
          q x * expectation A q (fun J => f (insert x J))) := by
      unfold expectation
      refine Finset.sum_congr rfl fun A hA => ?_
      exact congrArg (fun z => bernoulliWeight S p A * z)
        (expectation_insert (Finset.notMem_mono (Finset.mem_powerset.mp hA) hx) q f)
    rw [he, expectation_combo, ih, ih]
    ring

theorem total (S : Finset ι) (p : ι → ℝ) :
    (∑ A ∈ S.powerset, bernoulliWeight S p A) = 1 := by
  unfold bernoulliWeight
  rw [← Finset.prod_add]
  simp

theorem positive {S : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1)
    (A : Finset ι) (hA : A ∈ S.powerset) :
    0 ≤ bernoulliWeight S p A :=
  mul_nonneg (Finset.prod_nonneg (fun i hi => (hp i (Finset.mem_powerset.mp hA hi)).1))
    (Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hp i (Finset.mem_sdiff.mp hi).1).2))

theorem mean_card (S : Finset ι) (p : ι → ℝ) :
    expectation S p (fun A => (A.card : ℝ)) = ∑ i ∈ S, p i := by
  induction S using Finset.induction_on with
  | empty => simp [expectation]
  | @insert x S hx ih =>
    rw [expectation_insert hx, ih, Finset.sum_insert hx]
    have he : expectation S p (fun A => ((insert x A).card : ℝ)) =
        expectation S p (fun A => (A.card : ℝ)) + 1 := by
      unfold expectation
      rw [← total S p, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A hA => ?_
      dsimp only
      rw [Finset.card_insert_of_notMem (Finset.notMem_mono (Finset.mem_powerset.mp hA) hx),
        Nat.cast_succ, mul_add, mul_one]
    rw [he, ih]
    ring

end BPSW.MasterBernoulli
end

/- Adapted from BPSW.TestOverlap in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TestOverlap

open JointBernoulli

variable {β : Type*}

theorem fixed_overlap_le (M a : Finset β) (ha : a ⊆ M) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) {δ : ℝ}
    (hpδ : ∀ i ∈ M, p i ≤ δ) (l : ℕ) :
    (∑ b ∈ M.powerset, bernoulliWeight M p b * (if l ≤ (a ∩ b).card then 1 else 0)) ≤
      (a.card.choose l : ℝ) * δ ^ l := by
  let S := a.powersetCard l
  let I (b U : Finset β) : ℝ := if U ⊆ b then bernoulliWeight M p b else 0
  have hI (b : Finset β) (hb : b ∈ M.powerset) (U : Finset β) : 0 ≤ I b U :=
    ite_nonneg (MasterBernoulli.positive hp b hb) le_rfl
  have hCover (b : Finset β) (hb : b ∈ M.powerset) :
      bernoulliWeight M p b * (if l ≤ (a ∩ b).card then 1 else 0) ≤ ∑ U ∈ S, I b U := by
    by_cases h : l ≤ (a ∩ b).card
    · obtain ⟨U, hU, hSize⟩ := Finset.exists_subset_card_eq h
      have hUA : U ⊆ a := hU.trans Finset.inter_subset_left
      have hUB : U ⊆ b := hU.trans Finset.inter_subset_right
      have hUS : U ∈ S := Finset.mem_powersetCard.mpr ⟨hUA, hSize⟩
      calc
        _ = I b U := by simp [I, h, hUB]
        _ ≤ _ := Finset.single_le_sum (fun V _ => hI b hb V) hUS
    · rw [if_neg h, mul_zero]
      exact Finset.sum_nonneg fun U _ => hI b hb U
  have hOne (U : Finset β) (hU : U ∈ S) : (∑ b ∈ M.powerset, I b U) ≤ δ ^ l := by
    obtain ⟨hUA, hCard⟩ := Finset.mem_powersetCard.mp hU
    have hUM : U ⊆ M := hUA.trans ha
    unfold I
    rw [← Finset.sum_filter, MasterThinning.sum_containing_eq_prod M U p hUM, ← hCard,
      ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i hi => (hp i (hUM hi)).1) (fun i hi => hpδ i (hUM hi))
  calc
    _ ≤ ∑ b ∈ M.powerset, ∑ U ∈ S, I b U := Finset.sum_le_sum hCover
    _ = ∑ U ∈ S, ∑ b ∈ M.powerset, I b U := Finset.sum_comm
    _ ≤ ∑ _U ∈ S, δ ^ l := Finset.sum_le_sum hOne
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]

theorem overlap_le (M : Finset β) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpδ : ∀ i ∈ M, p i ≤ δ) (k l : ℕ) :
    (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a * bernoulliWeight M p b *
      (if a.card ≤ k ∧ l ≤ (a ∩ b).card then (1 : ℝ) else 0)) ≤
      (2 : ℝ) ^ k * δ ^ l := by
  have hFirst (a : Finset β) (ha : a ∈ M.powerset) :
      (∑ b ∈ M.powerset, bernoulliWeight M p b *
        (if a.card ≤ k ∧ l ≤ (a ∩ b).card then (1 : ℝ) else 0)) ≤
        (2 : ℝ) ^ k * δ ^ l := by
    by_cases hCard : a.card ≤ k
    · have hChoose : a.card.choose l ≤ 2 ^ a.card := by
        rw [← Finset.card_powersetCard l a, ← Finset.card_powerset a]
        exact Finset.card_le_card fun U hU =>
          Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hU).1
      have hCount : (a.card.choose l : ℝ) ≤ (2 : ℝ) ^ a.card := by exact_mod_cast hChoose
      simp only [hCard, true_and]
      exact (fixed_overlap_le M a (Finset.mem_powerset.mp ha) p hp hpδ l).trans
        (mul_le_mul_of_nonneg_right
          (hCount.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hCard)) (pow_nonneg hδ _))
    · simp [hCard, mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ k) (pow_nonneg hδ l)]
  calc
    _ = ∑ a ∈ M.powerset, bernoulliWeight M p a * ∑ b ∈ M.powerset,
        bernoulliWeight M p b * (if a.card ≤ k ∧ l ≤ (a ∩ b).card then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ a ∈ M.powerset, bernoulliWeight M p a * ((2 : ℝ) ^ k * δ ^ l) :=
      Finset.sum_le_sum fun a ha =>
        mul_le_mul_of_nonneg_left (hFirst a ha) (MasterBernoulli.positive hp a ha)
    _ = _ := by rw [← Finset.sum_mul, MasterBernoulli.total, one_mul]

end BPSW.TestOverlap
end

/- Adapted from BPSW.ConductorGram in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace BPSW.ConductorGram

variable {α β : Type*}

private theorem gram (S : Finset α) (T : Finset β) (f : α → β → ℂ) (c : α → ℂ) :
    (↑(∑ i ∈ T, ‖∑ a ∈ S, c a * f a i‖ ^ 2) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, c a * conj (c b) * ∑ i ∈ T, f a i * conj (f b i) := by
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem energy_le (S : Finset α) (T : Finset β) (f : α → β → ℂ) (c : α → ℂ)
    {D : ℝ} (hD : 0 ≤ D) (hc : ∀ a ∈ S, ‖c a‖ ≤ 1)
    (hf : ∀ a ∈ S, ∀ i ∈ T, ‖f a i‖ ≤ 1)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ‖∑ i ∈ T, f a i * conj (f b i)‖ ≤ D) :
    (∑ i ∈ T, ‖∑ a ∈ S, c a * f a i‖ ^ 2) ≤
      (S.card : ℝ) * (T.card + S.card * D) := by
  have c1 (u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u * conj v‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj]
    simpa only [one_mul] using mul_le_mul hu hv (norm_nonneg _) zero_le_one
  have hnon : 0 ≤ ∑ i ∈ T, ‖∑ a ∈ S, c a * f a i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg hnon, ← Complex.norm_real, gram]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a ha
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ b ∈ S, ((if b = a then (T.card : ℝ) else 0) + D) := by
      apply Finset.sum_le_sum
      intro b hb
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (c1 _ _ (hc a ha) (hc b hb))).trans ?_
      by_cases h : a = b
      · subst b
        rw [if_pos rfl]
        refine le_add_of_le_of_nonneg ?_ hD
        refine (norm_sum_le _ _).trans ?_
        simpa using Finset.sum_le_sum (s := T)
          (fun i hi => c1 _ _ (hf a ha i hi) (hf a ha i hi))
      · rw [if_neg (Ne.symm h), zero_add]
        exact hpair a ha b hb h
    _ = _ := by simp [Finset.sum_add_distrib, ha]

end BPSW.ConductorGram
end

/- Adapted from BPSW.ConductorMoment in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ComplexConjugate
open BPSW.MasterDiagonal

namespace BPSW.ConductorMoment

variable {α ι : Type*} [Fintype ι]

theorem tuple_sum_le (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x) (j : ℕ)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (∑ u : Fin j → ι, w (integerTupleProduct b u)) ≤
      (j.factorial : ℝ) * ∑ n ∈ Finset.range (x ^ j + 1), w n := by
  let U := (Finset.univ : Finset (Fin j → ι))
  let p : (Fin j → ι) → ℕ := integerTupleProduct b
  have maps (u) (_ : u ∈ U) : p u ∈ Finset.range (x ^ j + 1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∏ _k : Fin j, x := Finset.prod_le_prod' (fun k _ => hx (u k))
      _ = _ := by simp
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun u => w (p u)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  let V := U.filter (fun u => p u = n)
  have size : V.card ≤ j.factorial := by
    rcases V.eq_empty_or_nonempty with hv | ⟨u, hu⟩
    · simp [hv]
    refine le_trans (Finset.card_le_card ?_) (card_diagonalFiber_le_factorial b hinj hp u)
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm⟩
  calc
    _ = ∑ _u ∈ V, w n :=
      Finset.sum_congr rfl fun _ h => congrArg w (Finset.mem_filter.mp h).2
    _ = (V.card : ℝ) * w n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast size) (hw _)

private theorem cauchy {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    (∑ i, g i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, g i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) g

private theorem phase (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · exact ⟨0, by simp, by simp [h]⟩
  refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ h⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

theorem amplify (b : ι → ℕ) (S : Finset α) (f : α → ℕ →* ℂ)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) (j : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hlarge : ∀ a ∈ S, H ≤ ‖∑ i, t i * f a (b i)‖) :
    ∃ c : α → ℂ, (∀ a, ‖c a‖ ≤ 1) ∧
      ((S.card : ℝ) * H ^ j) ^ 2 ≤ (Fintype.card ι : ℝ) ^ j *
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
  have h : (S.card : ℝ) * H ^ j ≤ ∑ u, ‖g u‖ := by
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
      _ = _ := by simp [w, norm_prod, ht]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using cauchy (fun u => ‖g u‖)

theorem count_le (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x)
    (S : Finset α) (f : α → ℕ →* ℂ) (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1)
    (j : ℕ) {H D : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hlarge : ∀ a ∈ S, H ≤ ‖∑ i, t i * f a (b i)‖)
    (hf : ∀ a ∈ S, ∀ n : ℕ, ‖f a n‖ ≤ 1)
    (hpair : ∀ a ∈ S, ∀ d ∈ S, a ≠ d →
      ‖∑ n ∈ Finset.range (x ^ j + 1), f a n * conj (f d n)‖ ≤ D) :
    (S.card : ℝ) * (H ^ j) ^ 2 ≤
      (Fintype.card ι : ℝ) ^ j * j.factorial * (↑(x ^ j + 1 : ℕ) + S.card * D) := by
  obtain ⟨c, hc, h⟩ := amplify b S f t ht j hH hlarge
  have he := ConductorGram.energy_le S (Finset.range (x ^ j + 1)) (fun a n => f a n)
    c hD (fun a _ => hc a) (fun a ha n _ => hf a ha n) hpair
  rw [Finset.card_range] at he
  have hu := tuple_sum_le b hinj hp hx j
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

end BPSW.ConductorMoment
end

/- Adapted from BPSW.ConductorLarge in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace BPSW.ConductorLarge

variable {ι : Type*} [Fintype ι]

theorem count_le (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x)
    (S : Finset ℕ) {F : ℝ} (hS : ∀ m ∈ S, 0 < m ∧ (m : ℝ) ≤ 2 * F)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) (j : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hlarge : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
      H ≤ ‖∑ i, t i * χ (b i : ZMod m)‖) :
    (S.card : ℝ) * (H ^ j) ^ 2 ≤ (Fintype.card ι : ℝ) ^ j * j.factorial *
      (↑(x ^ j + 1 : ℕ) + S.card * (4 * F ^ 2)) := by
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
      ‖∑ n ∈ Finset.range (x ^ j + 1), f a n * conj (f d n)‖ ≤ 4 * F ^ 2 := by
    letI := nz a
    letI := nz d
    refine (PrimitivePair.partial_le (χ a) (χ d) (hprim a) (hprim d)
      (fun he => had (Subtype.ext he)) _).trans ?_
    rw [Nat.cast_mul]
    have ha := (hS a a.property).2
    have hd := (hS d d.property).2
    exact (mul_le_mul ha hd (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha)).trans
      (by apply le_of_eq; ring)
  simpa only [Finset.card_univ, Fintype.card_coe] using
    ConductorMoment.count_le b hinj hp hx Finset.univ f t ht j hH
      (by positivity : 0 ≤ 4 * F ^ 2) (fun a _ => hχ a) hn pairs

private theorem absorb {n A D X B : ℝ} (hn : 0 ≤ n)
    (h : n ≤ A * (X + n * D)) (hd : 2 * A * D ≤ 1) (hx : 2 * A * X ≤ B) :
    n ≤ B := by
  have hh := mul_le_mul_of_nonneg_left hd hn
  linarith

theorem dyadic [Nonempty ι] (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x)
    (S : Finset ℕ) {F : ℝ} (hS : ∀ m ∈ S, 0 < m ∧ (m : ℝ) ≤ 2 * F)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) (j : ℕ) {J B : ℝ} (hJ : 0 < J)
    (hlarge : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
      (Fintype.card ι : ℝ) / J ^ 2 ≤ ‖∑ i, t i * χ (b i : ZMod m)‖)
    (hD : 2 * (J ^ (4 * j) * j.factorial / (Fintype.card ι : ℝ) ^ j) * (4 * F ^ 2) ≤ 1)
    (hX : 2 * (J ^ (4 * j) * j.factorial / (Fintype.card ι : ℝ) ^ j) *
      ↑(x ^ j + 1 : ℕ) ≤ B) :
    (S.card : ℝ) ≤ B := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := count_le b hinj hp hx S hS t ht j
    (by positivity : 0 ≤ (Fintype.card ι : ℝ) / J ^ 2) hlarge
  refine absorb (Nat.cast_nonneg _) ?_ hD hX
  have he : J ^ (4 * j) = ((J ^ 2) ^ j) ^ 2 := by
    rw [← pow_mul, ← pow_mul, show 2 * (j * 2) = 4 * j by omega]
  rw [he]
  rw [div_pow, div_pow] at h
  field_simp at h ⊢
  linarith

end BPSW.ConductorLarge
end

/- Adapted from BPSW.ConductorScale in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Real

namespace BPSW.ConductorScale

theorem bounds {x j : ℕ} {N J F : ℝ} (hx : 1 ≤ x) (hj : 0 < j) (hN : 0 < N)
    (hJ : 0 < J) (hF : 1 ≤ F)
    (hscale : 100 * log 2 ≤ log F / 3)
    (hpop : 93 * log x ≤ 100 * log N)
    (hjmax : 200 * log j ≤ log x)
    (hJmax : 1000 * log J ≤ log x)
    (hlo : 23 * log F ≤ 10 * j * log x)
    (hhi : 100 * j * log x ≤ 231 * log F) :
    2 * (J ^ (4 * j) * j.factorial / N ^ j) * (4 * F ^ 2) ≤ 1 ∧
    2 * (J ^ (4 * j) * j.factorial / N ^ j) * ↑(x ^ j + 1 : ℕ) ≤
      F ^ (21 / 100 : ℝ) := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hF' : 0 < F := zero_lt_one.trans_le hF
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
  have hlf : log j.factorial ≤ (j : ℝ) * log j := by
    rw [← log_pow]
    exact log_le_log hfac (by exact_mod_cast j.factorial_le_pow)
  let A := J ^ (4 * j) * j.factorial / N ^ j
  have ha : 0 < A := by unfold A; positivity
  have hlog : 100 * log A ≤ -211 * log F := by
    have h1 := mul_le_mul_of_nonneg_left hpop hj'.le
    have h2 := mul_le_mul_of_nonneg_left hjmax hj'.le
    have h3 := mul_le_mul_of_nonneg_left hJmax hj'.le
    unfold A
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) hfac.ne',
      log_pow, log_pow, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h1,h2,h3,hlf,hlo,log_nonneg hF]
  have hx0 := zero_lt_one.trans_le hx'
  change 2 * A * (4 * F ^ 2) ≤ 1 ∧ 2 * A * _ ≤ _
  constructor
  · apply (log_le_log_iff (by positivity) zero_lt_one).mp
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by positivity) (by positivity),
      log_mul (by positivity) ha.ne', log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_one, Nat.cast_ofNat]
    linarith only [hlog, hscale, log_nonneg hF]
  · have hh : (↑(x ^ j + 1 : ℕ) : ℝ) ≤ 2 * (x : ℝ) ^ j := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, two_mul]
      exact add_le_add le_rfl (one_le_pow₀ hx')
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * A)).trans ?_
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) ha.ne',
      log_mul (by positivity) (by positivity), log_pow, log_rpow hF']
    linarith only [hlog, hhi, hscale, log_nonneg hF]

theorem card_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : ι → ℕ) (hinj : Function.Injective b) (hp : ∀ i, (b i).Prime)
    {x : ℕ} (hx : ∀ i, b i ≤ x) (S : Finset ℕ) {F : ℝ}
    (hS : ∀ m ∈ S, 0 < m ∧ (m : ℝ) ≤ 2 * F)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) {j : ℕ} {J : ℝ}
    (hj : 0 < j) (hJ : 0 < J) (hF : 1 ≤ F)
    (hscale : 100 * log 2 ≤ log F / 3)
    (hpop : 93 * log x ≤ 100 * log (Fintype.card ι))
    (hjmax : 200 * log j ≤ log x)
    (hJmax : 1000 * log J ≤ log x)
    (hlo : 23 * log F ≤ 10 * j * log x)
    (hhi : 100 * j * log x ≤ 231 * log F)
    (hlarge : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
      (Fintype.card ι : ℝ) / J ^ 2 ≤ ‖∑ i, t i * χ (b i : ZMod m)‖) :
    (S.card : ℝ) ≤ F ^ (21 / 100 : ℝ) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hx' := (hp i).pos.trans_le (hx i)
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨hD,hX⟩ := bounds hx' hj hN hJ hF hscale hpop hjmax hJmax hlo hhi
  exact ConductorLarge.dyadic b hinj hp hx S hS t ht j hJ hlarge hD hX

end BPSW.ConductorScale
end

/- Adapted from BPSW.TestUnion in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.JointBernoulli BPSW.MasterBernoulli

namespace BPSW.TestUnion

variable {β : Type*}

private theorem combo (S : Finset β) (p : β → ℝ) (u v : ℝ) (f g : Finset β → ℝ) :
    expectation S p (fun A => u * f A + v * g A) =
      u * expectation S p f + v * expectation S p g := by
  simp only [expectation, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem union (M : Finset β) (p q : β → ℝ) (f : Finset β → ℝ) :
    expectation M p (fun a => expectation M q (fun b => f (a ∪ b))) =
      expectation M (fun i => 1 - (1 - p i) * (1 - q i)) f := by
  induction M using Finset.induction_on generalizing f with
  | empty => simp [expectation, bernoulliWeight]
  | @insert x S hx ih =>
    have h₁ (A B : Finset β) : insert x A ∪ B = insert x (A ∪ B) := by
      ext; simp
    have h₂ (A B : Finset β) : A ∪ insert x B = insert x (A ∪ B) := by
      ext; simp
    simp only [expectation_insert hx, h₁, h₂, Finset.insert_idem, combo]
    rw [ih f, ih (fun A => f (insert x A))]
    ring

theorem contains (M U : Finset β) (p : β → ℝ) (hu : U ⊆ M) :
    (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p b * (if U ⊆ a ∪ b then (1 : ℝ) else 0)) =
      ∏ i ∈ U, (1 - (1 - p i) * (1 - p i)) := by
  have he := union M p p (fun c => if U ⊆ c then (1 : ℝ) else 0)
  rw [← MasterThinning.sum_containing_eq_prod M U _ hu]
  simpa only [expectation, Finset.mul_sum, mul_assoc, Finset.sum_filter, mul_ite, mul_one,
    mul_zero] using he

theorem family {α : Type*} (M : Finset β) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (S : Finset α) (U : α → Finset β)
    (hu : ∀ d ∈ S, U d ⊆ M) {C : ℝ}
    (hc : ∀ d ∈ S, (∏ i ∈ U d, (2 * p i)) ≤ C) :
    (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p b * (if ∃ d ∈ S, U d ⊆ a ∪ b then (1 : ℝ) else 0)) ≤
      S.card * C := by
  let w := bernoulliWeight M p
  let I (a b : Finset β) (d : α) : ℝ := if U d ⊆ a ∪ b then 1 else 0
  calc
    _ ≤ ∑ a ∈ M.powerset, ∑ b ∈ M.powerset, ∑ d ∈ S, w a * w b * I a b d := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (positive hp a ha) (positive hp b hb))
      have nn (d) (_ : d ∈ S) : 0 ≤ I a b d := by unfold I; split <;> simp
      split
      · next h =>
          obtain ⟨d,hd,hsub⟩ := h
          simpa [I,hsub] using Finset.single_le_sum nn hd
      · exact Finset.sum_nonneg nn
    _ = ∑ d ∈ S, ∑ a ∈ M.powerset, ∑ b ∈ M.powerset, w a * w b * I a b d := by
      rw [Finset.sum_comm (s := S)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ _ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro d hd
      unfold I w
      rw [contains M _ p (hu d hd)]
      refine le_trans ?_ (hc d hd)
      apply Finset.prod_le_prod₀
      · intro i hi
        obtain ⟨hl,hr⟩ := hp i (hu d hd hi)
        nlinarith
      · intro i _
        nlinarith [sq_nonneg (p i)]

end BPSW.TestUnion
end

/- Adapted from BPSW.TestBand in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.JointBernoulli Real

namespace BPSW.TestBand

variable {ι β : Type*} [Fintype ι] [Nonempty ι]

theorem rare (M : Finset β) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (r : β → ℕ)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hp' : ∀ i, (b i).Prime)
    {x : ℕ} (hx : ∀ i, b i ≤ x) (S : Finset ℕ) {F : ℝ}
    (hS : ∀ m ∈ S, F ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * F)
    (U : ℕ → Finset β) (hu : ∀ m ∈ S, U m ⊆ M)
    (hprod : ∀ m ∈ S, (∏ i ∈ U m, r i) = m)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) {j : ℕ} {J : ℝ}
    (hj : 0 < j) (hJ : 0 < J) (hF : 1 ≤ F)
    (hscale : 100 * log 2 ≤ log F / 3)
    (hpop : 93 * log x ≤ 100 * log (Fintype.card ι))
    (hjmax : 200 * log j ≤ log x)
    (hJmax : 1000 * log J ≤ log x)
    (hlo : 23 * log F ≤ 10 * j * log x)
    (hhi : 100 * j * log x ≤ 231 * log F)
    (hlarge : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
      (Fintype.card ι : ℝ) / J ^ 2 ≤ ‖∑ i, t i * χ (b i : ZMod m)‖) :
    (∑ a ∈ M.powerset, ∑ d ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p d * (if ∃ m ∈ S, U m ⊆ a ∪ d then (1 : ℝ) else 0)) ≤
        F ^ (-68 / 100 : ℝ) := by
  have hf : 0 < F := zero_lt_one.trans_le hF
  have hc (m) (hm : m ∈ S) : (∏ i ∈ U m, (2 * p i)) ≤ F ^ (-89 / 100 : ℝ) := by
    calc
      _ ≤ ∏ i ∈ U m, (r i : ℝ) ^ (-89 / 100 : ℝ) :=
        Finset.prod_le_prod₀ (fun i hi => mul_nonneg (by norm_num) (hp i (hu m hm hi)).1)
          (fun i hi => hsmall i (hu m hm hi))
      _ = (m : ℝ) ^ (-89 / 100 : ℝ) := by
        rw [Real.finsetProd_rpow _ _ (fun i _ => Nat.cast_nonneg (r i)), ← Nat.cast_prod, hprod m hm]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hf (hS m hm).1 (by norm_num)
  have hc' (m) (hm : m ∈ S) : 0 < m ∧ (m : ℝ) ≤ 2 * F :=
    ⟨by exact_mod_cast hf.trans_le (hS m hm).1, (hS m hm).2⟩
  have bound := ConductorScale.card_le b hinj hp' hx S hc' t ht hj hJ hF
    hscale hpop hjmax hJmax hlo hhi hlarge
  refine (TestUnion.family M p hp S U hu hc).trans ?_
  refine (mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg hf.le _)).trans ?_
  rw [← Real.rpow_add hf]
  norm_num

end BPSW.TestBand
end

/- Adapted from BPSW.TestBands in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.JointBernoulli Real

namespace BPSW.TestBands

variable {ι β δ : Type*} [Fintype ι]

structure Band (M : Finset β) (U : ℕ → Finset β) (r : β → ℕ)
    (b : ι → ℕ) (x : ℕ) (J : ℝ) where
  F : ℝ
  S : Finset ℕ
  j : ℕ
  t : ι → ℂ
  mem_interval : ∀ m ∈ S, F ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * F
  support_subset : ∀ m ∈ S, U m ⊆ M
  support_product : ∀ m ∈ S, (∏ i ∈ U m, r i) = m
  twist_norm : ∀ i, ‖t i‖ = 1
  moment_pos : 0 < j
  scale_one_le : 1 ≤ F
  scale_log_lower : 100 * log 2 ≤ log F / 3
  moment_log_upper : 200 * log j ≤ log x
  scale_comparison_lower : 23 * log F ≤ 10 * j * log x
  scale_comparison_upper : 100 * j * log x ≤ 231 * log F
  large_mean : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
    (Fintype.card ι : ℝ) / J ^ 2 ≤ ‖∑ i, t i * χ (b i : ZMod m)‖

variable [Nonempty ι]

theorem rare_sum (M : Finset β) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (r : β → ℕ)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hprime : ∀ i, (b i).Prime)
    {x : ℕ} (hx : ∀ i, b i ≤ x) (U : ℕ → Finset β) {J : ℝ}
    (hJ : 0 < J) (hpop : 93 * log x ≤ 100 * log (Fintype.card ι))
    (hJmax : 1000 * log J ≤ log x) (D : Finset δ)
    (bands : δ → Band M U r b x J) (bad : Finset β → Finset β → Prop)
    (hcover : ∀ a ∈ M.powerset, ∀ c ∈ M.powerset, bad a c →
      ∃ d ∈ D, ∃ m ∈ (bands d).S, U m ⊆ a ∪ c) :
    (∑ a ∈ M.powerset, ∑ c ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p c * (if bad a c then (1 : ℝ) else 0)) ≤
      ∑ d ∈ D, (bands d).F ^ (-68 / 100 : ℝ) := by
  let w := bernoulliWeight M p
  let I (a c : Finset β) (d : δ) : ℝ :=
    if ∃ m ∈ (bands d).S, U m ⊆ a ∪ c then 1 else 0
  calc
    _ ≤ ∑ a ∈ M.powerset, ∑ c ∈ M.powerset, ∑ d ∈ D, w a * w c * I a c d := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro c hc
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (MasterBernoulli.positive hp a ha) (MasterBernoulli.positive hp c hc))
      have hn (d : δ) (_ : d ∈ D) : 0 ≤ I a c d := by
        unfold I
        split <;> simp
      split
      · next h =>
          obtain ⟨d, hd, hm⟩ := hcover a ha c hc h
          simpa only [I, if_pos hm] using Finset.single_le_sum hn hd
      · exact Finset.sum_nonneg hn
    _ = ∑ d ∈ D, ∑ a ∈ M.powerset, ∑ c ∈ M.powerset, w a * w c * I a c d := by
      rw [Finset.sum_comm (s := D)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d _
      let band := bands d
      exact TestBand.rare M p hp r hsmall b hinj hprime hx band.S band.mem_interval U
        band.support_subset band.support_product band.t band.twist_norm band.moment_pos hJ
        band.scale_one_le band.scale_log_lower hpop band.moment_log_upper hJmax
        band.scale_comparison_lower band.scale_comparison_upper band.large_mean

theorem rare (M : Finset β) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (r : β → ℕ)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hprime : ∀ i, (b i).Prime)
    {x : ℕ} (hx : ∀ i, b i ≤ x) (U : ℕ → Finset β) {J : ℝ}
    (hJ : 0 < J) (hpop : 93 * log x ≤ 100 * log (Fintype.card ι))
    (hJmax : 1000 * log J ≤ log x) (D : Finset δ)
    (bands : δ → Band M U r b x J) {F₀ : ℝ}
    (hF₀ : 0 < F₀) (hscale : ∀ d ∈ D, F₀ ≤ (bands d).F)
    (bad : Finset β → Finset β → Prop)
    (hcover : ∀ a ∈ M.powerset, ∀ c ∈ M.powerset, bad a c →
      ∃ d ∈ D, ∃ m ∈ (bands d).S, U m ⊆ a ∪ c) :
    (∑ a ∈ M.powerset, ∑ c ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p c * (if bad a c then (1 : ℝ) else 0)) ≤
      D.card * F₀ ^ (-68 / 100 : ℝ) := by
  refine (rare_sum M p hp r hsmall b hinj hprime hx U hJ hpop hJmax D bands bad hcover).trans ?_
  calc
    _ ≤ ∑ _d ∈ D, F₀ ^ (-68 / 100 : ℝ) :=
      Finset.sum_le_sum fun d hd =>
        Real.rpow_le_rpow_of_nonpos hF₀ (hscale d hd) (by norm_num)
    _ = _ := by simp

end BPSW.TestBands
end

/- Adapted from BPSW.TestSpectrum in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower
open BPSW.TestBands Real

namespace BPSW.TestSpectrum

variable {ι β : Type*} [Fintype ι]

structure Labels (M : Finset β) where
  S : Finset ℕ
  prime : Primes S
  tag : ℕ → β
  r : β → ℕ
  left : Function.LeftInverse r tag
  mem : ∀ p ∈ S, tag p ∈ M

variable {M : Finset β}

noncomputable def support (l : Labels M) (m : ℕ) := m.primeFactors.image l.tag

theorem support_eq (l : Labels M) (T : Finset ℕ) (ht : T ⊆ l.S) :
    support l (modulus T) = T.image l.tag := by
  have he : (modulus T).primeFactors = T := Nat.primeFactors_prod fun p hp => l.prime p (ht hp)
  rw [support, he]

structure Window (x : ℕ) where
  F : ℝ
  j : ℕ
  pos : 0 < j
  one : 1 ≤ F
  lower : 100 * log 2 ≤ log F / 3
  max : 200 * log j ≤ log x
  lo : 23 * log F ≤ 10 * j * log x
  hi : 100 * j * log x ≤ 231 * log F

variable {x : ℕ}

noncomputable def spectrum (l : Labels M) (b : ι → ℕ) (J : ℝ) (v : Window x)
    (t : ι → ℂ) : Finset ℕ :=
  (l.S.powerset.image modulus).filter fun m =>
    (v.F ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * v.F) ∧
    ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧ (Fintype.card ι : ℝ) / J ^ 2 ≤
      ‖∑ i, t i * χ (b i : ZMod m)‖

noncomputable def band (l : Labels M) (b : ι → ℕ) (J : ℝ) (v : Window x)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) : Band M (support l) l.r b x J where
  F := v.F
  S := spectrum l b J v t
  j := v.j
  t := t
  mem_interval := fun _ h => (Finset.mem_filter.mp h).2.1
  support_subset := by
    intro m hm
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
    rw [support_eq l T (Finset.mem_powerset.mp hT)]
    exact Finset.image_subset_iff.mpr fun p hp => l.mem p (Finset.mem_powerset.mp hT hp)
  support_product := by
    intro m hm
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
    rw [support_eq l T (Finset.mem_powerset.mp hT), Finset.prod_image l.left.injective.injOn]
    exact Finset.prod_congr rfl fun p _ => l.left p
  twist_norm := ht
  moment_pos := v.pos
  scale_one_le := v.one
  scale_log_lower := v.lower
  moment_log_upper := v.max
  scale_comparison_lower := v.lo
  scale_comparison_upper := v.hi
  large_mean := fun _ h => (Finset.mem_filter.mp h).2.2

theorem covered (l : Labels M) (b : ι → ℕ) (J : ℝ) (v : Window x)
    (t : ι → ℂ) (z : Word) (j : ℕ) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (hu : ∀ p ∈ l.S, ∀ i, (u p i : ZMod p) = b i)
    (hv : v.F ≤ (modulus (active l.S z j) : ℝ) ∧ (modulus (active l.S z j) : ℝ) ≤ 2 * v.F)
    (hlarge : (Fintype.card ι : ℝ) / J ^ 2 ≤
      ‖∑ i, (t i * ∏ p ∈ l.S, z p (Additive.ofMul (u p i))) ^ j‖) :
    modulus (active l.S z j) ∈ spectrum l b J v (fun i => t i ^ j) := by
  refine Finset.mem_filter.mpr ⟨?_, hv, transfer l.prime z j b u hu t hlarge⟩
  exact Finset.mem_image.mpr ⟨active l.S z j,
    Finset.mem_powerset.mpr (Finset.filter_subset _ _),rfl⟩

end BPSW.TestSpectrum
end

/- Adapted from BPSW.TestWindow in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Real

namespace BPSW.TestWindow

noncomputable def of_scale {x : ℕ} (hx : 1 < x) (F : ℝ)
    (hF : 1 ≤ F) (hlower : 100 * log 2 ≤ log F / 3)
    (hsep : 100 * log x ≤ log F)
    (hcap : 23 * log F / (10 * log x) + 1 ≤ (x : ℝ) ^ (1 / 200 : ℝ)) :
    TestSpectrum.Window x := by
  let L : ℝ := 23 * log F / (10 * log x)
  let j : ℕ := ⌈L⌉₊
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have hlogx : 0 < log x := Real.log_pos hx'
  have hDen : 0 < 10 * log x := by positivity
  have hlogF : 0 < log F := by linarith only [hlogx, hsep]
  have hL : 0 < L := by
    dsimp [L]
    positivity
  have hj : 0 < j := Nat.ceil_pos.mpr hL
  have hjLower : L ≤ (j : ℝ) := Nat.le_ceil L
  have hjUpper : (j : ℝ) < L + 1 := Nat.ceil_lt_add_one hL.le
  refine ⟨F, j, hj, hF, hlower, ?_, ?_, ?_⟩
  · have hjReal : 0 < (j : ℝ) := by exact_mod_cast hj
    have hlog := Real.log_le_log hjReal (hjUpper.le.trans hcap)
    rw [Real.log_rpow (zero_lt_one.trans hx')] at hlog
    linarith only [hlog]
  · have h := (div_le_iff₀ hDen).mp hjLower
    nlinarith only [h]
  · have hSub : (j : ℝ) - 1 < L := by linarith only [hjUpper]
    have h := (lt_div_iff₀ hDen).mp hSub
    nlinarith only [h, hsep]

@[simp]
theorem of_scale_F {x : ℕ} (hx : 1 < x) (F : ℝ)
    (hF : 1 ≤ F) (hlower : 100 * log 2 ≤ log F / 3)
    (hsep : 100 * log x ≤ log F)
    (hcap : 23 * log F / (10 * log x) + 1 ≤ (x : ℝ) ^ (1 / 200 : ℝ)) :
    (of_scale hx F hF hlower hsep hcap).F = F := rfl

theorem dyadic_cover {F₀ m : ℝ} (hF₀ : 0 ≤ F₀) (hlo : F₀ ≤ m)
    (k : ℕ) (hhi : m ≤ (2 : ℝ) ^ k * F₀) :
    ∃ i : Fin (k + 1), (2 : ℝ) ^ i.val * F₀ ≤ m ∧
      m ≤ 2 * ((2 : ℝ) ^ i.val * F₀) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    change (2 : ℝ) ^ 0 * F₀ ≤ m ∧ m ≤ 2 * ((2 : ℝ) ^ 0 * F₀)
    simp only [pow_zero, one_mul] at hhi ⊢
    exact ⟨hlo, hhi.trans (by linarith only [hF₀])⟩
  | succ k ih =>
    by_cases h : m ≤ (2 : ℝ) ^ k * F₀
    · obtain ⟨i, hi⟩ := ih h
      exact ⟨i.castSucc, hi⟩
    · have hNext : (2 : ℝ) ^ (k + 1) * F₀ = 2 * ((2 : ℝ) ^ k * F₀) := by
        rw [pow_succ]
        ring
      exact ⟨⟨k, by omega⟩, (lt_of_not_ge h).le, hhi.trans_eq hNext⟩

theorem exists_dyadic {x : ℕ} (hx : 1 < x) {F₀ : ℝ} (hF₀ : 1 ≤ F₀)
    (hlower : 100 * log 2 ≤ log F₀ / 3)
    (hsep : 100 * log x ≤ log F₀) (k : ℕ)
    (hcap : 23 * log ((2 : ℝ) ^ k * F₀) / (10 * log x) + 1 ≤
      (x : ℝ) ^ (1 / 200 : ℝ)) :
    ∃ v : Fin (k + 1) → TestSpectrum.Window x,
      (∀ i, (v i).F = (2 : ℝ) ^ i.val * F₀) ∧
      ∀ m : ℝ, F₀ ≤ m → m ≤ (2 : ℝ) ^ k * F₀ →
        ∃ i, (v i).F ≤ m ∧ m ≤ 2 * (v i).F := by
  have hpos : 0 < F₀ := zero_lt_one.trans_le hF₀
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have hDen : 0 < 10 * log x := by
    have hlogx := Real.log_pos hx'
    positivity
  let scale (i : Fin (k + 1)) := (2 : ℝ) ^ i.val * F₀
  have hMin (i : Fin (k + 1)) : F₀ ≤ scale i := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hpos.le
  have hMax (i : Fin (k + 1)) : scale i ≤ (2 : ℝ) ^ k * F₀ :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ i.isLt)) hpos.le
  have hCap (i : Fin (k + 1)) :
      23 * log (scale i) / (10 * log x) + 1 ≤ (x : ℝ) ^ (1 / 200 : ℝ) := by
    refine (add_le_add ?_ le_rfl).trans hcap
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.log_le_log (hpos.trans_le (hMin i)) (hMax i))
        (by norm_num : (0 : ℝ) ≤ 23)) hDen.le
  let v (i : Fin (k + 1)) : TestSpectrum.Window x :=
    of_scale hx (scale i) (hF₀.trans (hMin i))
      (hlower.trans (div_le_div_of_nonneg_right (Real.log_le_log hpos (hMin i)) (by norm_num)))
      (hsep.trans (Real.log_le_log hpos (hMin i))) (hCap i)
  have heq (i : Fin (k + 1)) : (v i).F = (2 : ℝ) ^ i.val * F₀ := rfl
  refine ⟨v, heq, ?_⟩
  intro m hm hm'
  obtain ⟨i, hi⟩ := dyadic_cover hpos.le hm k hm'
  exact ⟨i, by simpa only [heq] using hi⟩

end BPSW.TestWindow
end

/- Adapted from BPSW.ArcLower in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators ComplexConjugate

namespace BPSW.ArcLower

private theorem norm_pow_sub_one_le (u : ℂ) (hu : ‖u‖ = 1) (j : ℕ) :
    ‖u ^ j - 1‖ ≤ (j : ℝ) * ‖u - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show u ^ j.succ - 1 = (u ^ j - 1) * u + (u - 1) by rw [pow_succ]; ring]
    calc
      _ ≤ ‖(u ^ j - 1) * u‖ + ‖u - 1‖ := norm_add_le _ _
      _ = ‖u ^ j - 1‖ + ‖u - 1‖ := by rw [norm_mul, hu, mul_one]
      _ ≤ (j : ℝ) * ‖u - 1‖ + ‖u - 1‖ := add_le_add_left ih _
      _ = (j.succ : ℝ) * ‖u - 1‖ := by rw [Nat.cast_succ, add_mul, one_mul]

theorem lower {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {q : ℕ}
    (hnear : (q : ℝ) * ‖z - w‖ ≤ 1 / 10) :
    (q : ℝ) ^ 2 / 2 ≤ ‖∑ j ∈ Finset.range q, conj w ^ j * z ^ j‖ ^ 2 := by
  let u := conj w * z
  have hu : ‖u‖ = 1 := by
    change ‖conj w * z‖ = 1
    rw [norm_mul, Complex.norm_conj, hz, hw, one_mul]
  have hwOne : conj w * w = 1 := by simp [Complex.conj_mul', hw]
  have hDist : ‖u - 1‖ = ‖z - w‖ := by
    change ‖conj w * z - 1‖ = _
    rw [← hwOne, ← mul_sub, norm_mul, Complex.norm_conj, hw, one_mul]
  have hTerm (j : ℕ) (hj : j ∈ Finset.range q) : ‖u ^ j - 1‖ ≤ 1 / 10 := by
    have hjq : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
    rw [← hDist] at hnear
    exact (norm_pow_sub_one_le u hu j).trans
      ((mul_le_mul_of_nonneg_right hjq (norm_nonneg _)).trans hnear)
  let S : ℂ := ∑ j ∈ Finset.range q, u ^ j
  have hError : ‖S - (q : ℂ)‖ ≤ (q : ℝ) * (1 / 10) := by
    change ‖(∑ j ∈ Finset.range q, u ^ j) - (q : ℂ)‖ ≤ _
    rw [show (q : ℂ) = ∑ _j ∈ Finset.range q, (1 : ℂ) by simp, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range q, ‖u ^ j - 1‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range q, (1 / 10 : ℝ) := Finset.sum_le_sum hTerm
      _ = _ := by simp
  have hTriangle := norm_add_le S ((q : ℂ) - S)
  rw [show S + ((q : ℂ) - S) = (q : ℂ) by ring, Complex.norm_natCast, norm_sub_rev] at hTriangle
  have hLower : (9 / 10 : ℝ) * q ≤ ‖S‖ := by linarith only [hError, hTriangle]
  simp_rw [← mul_pow]
  change (q : ℝ) ^ 2 / 2 ≤ ‖S‖ ^ 2
  calc
    _ ≤ ((9 / 10 : ℝ) * q) ^ 2 := by nlinarith only [sq_nonneg (q : ℝ)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hLower 2

theorem power_pair (z : ℂ) (hz : ‖z‖ = 1) {i j : ℕ} (hij : j ≤ i) :
    z ^ i * conj (z ^ j) = z ^ (i - j) := by
  have hOne : z ^ j * conj (z ^ j) = 1 := by
    rw [Complex.mul_conj', norm_pow, hz]
    simp
  calc
    _ = z ^ (i - j) * (z ^ j * conj (z ^ j)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
    _ = _ := by rw [hOne, mul_one]

end BPSW.ArcLower
end

/- Adapted from BPSW.ArcMass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace BPSW.ArcMass

variable {ι : Type*} [Fintype ι]

private theorem pair (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) {q : ℕ} {D : ℝ}
    (h : ∀ l : ℕ, 0 < l → l < q → ‖∑ i, z i ^ l‖ ≤ D)
    {a b : ℕ} (ha : a < q) (hb : b < q) (hne : a ≠ b) :
    ‖∑ i, z i ^ a * conj (z i ^ b)‖ ≤ D := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hh := h (b - a) (by omega) (by omega)
    rw [← Complex.norm_conj, map_sum]
    simp_rw [map_mul, starRingEnd_self_apply]
    have eq (i : ι) : conj (z i ^ a) * z i ^ b = z i ^ (b - a) :=
      (mul_comm _ _).trans (ArcLower.power_pair _ (hz i) hab.le)
    simp_rw [eq]
    exact hh
  · have eq (i : ι) := ArcLower.power_pair _ (hz i) hba.le
    simp_rw [eq]
    exact h (a - b) (by omega) (by omega)

theorem card_le (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) {q : ℕ}
    (hq : 0 < q) (h : ∀ l : ℕ, 0 < l → l < q →
      ‖∑ i, z i ^ l‖ ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2)
    (w : ℂ) (hw : ‖w‖ = 1) (U : Finset ι)
    (hu : ∀ i ∈ U, (q : ℝ) * ‖z i - w‖ ≤ 1 / 10) :
    (U.card : ℝ) * q ≤ 4 * (Fintype.card ι : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have upper := ConductorGram.energy_le (Finset.range q) Finset.univ
    (fun j i => z i ^ j) (fun j => conj w ^ j)
    (by positivity : 0 ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2)
    (fun j _ => by simp [norm_pow, hw])
    (fun j _ i _ => by simp [norm_pow, hz])
    (fun _ ha _ hb he => pair z hz h (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) he)
  rw [Finset.card_range, Finset.card_univ] at upper
  have lo : (U.card : ℝ) * ((q : ℝ) ^ 2 / 2) ≤
      ∑ i, ‖∑ j ∈ Finset.range q, conj w ^ j * z i ^ j‖ ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum (s := U)
      (fun i hi => ArcLower.lower (hz i) hw (hu i hi))) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      sq_nonneg _
  have aux : (q : ℝ) * ((Fintype.card ι : ℝ) / (q : ℝ) ^ 2) ≤ Fintype.card ι := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), sq, ← mul_assoc, mul_comm (q : ℝ)]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hq)
  have he := (lo.trans upper).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl aux) hq'.le)
  apply le_of_mul_le_mul_right _ hq'
  linarith

end BPSW.ArcMass
end

