import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletNear
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletProjection
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger080
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletFar
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletReduction
-- SPDX-License-Identifier: Apache-2.0

/- Yinvoice -/
section
/- MyrtleCap -/
section
namespace Linnik2.Butternut.Myrtle.Violet
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
def billOne (q : ℕ) :=
  (∑ j ∈ openNumerators q, Butternut.Violet.Near.dueOne (oddOrbitLimit q j)) / (q.totient:ℝ)^2

lemma separate (q : ℕ) : billOne q = 55*tailMoment q 1 + 1796*tailMoment q 2 := by
  simp only [billOne,Butternut.Violet.Near.dueOne,Linden.size,sum_add_distrib,←mul_sum,tailMoment,prim,pow_mul,pow_one]
  ring

lemma covered (w : Wide Q n) (hr : 3*r ∣ Q) (hc : Nat.Coprime 3 r) :
    Butternut.Violet.block n Q r ≤ billOne r + 4*billOne (3*r) := by
  have h := sum_le_sum (s:=openNumerators r) fun i _ => Butternut.Violet.Near.bound (at_lift w hr i)
  rw [sum_add_distrib] at h
  refine (div_le_div_of_nonneg_right h (sq_nonneg (r.totient:ℝ))).trans ?_
  rw [billOne,billOne,split_sum hc,Nat.totient_mul hc,show Nat.totient 3 = 2 by decide]
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,add_div]
  apply le_of_eq
  ring

def ceiling (r : ℕ) := 55*tailMoment r 1 + 1796*tailMoment r 2 +
  4*(55*tailMoment (3*r) 1 + 1796*tailMoment (3*r) 2)

lemma cap (w : Wide (3*Q) n) (hr : r ∣ Q) (hc : Nat.Coprime 3 r) :
    Locust.Violet.piece (finRotate n) Q r ≤ ceiling r := by
  refine (Locust.Violet.piece_le _ w hr).trans ((covered w (Nat.mul_dvd_mul_left 3 hr) hc).trans ?_)
  rw [separate,separate,ceiling]


end
end Linnik2.Butternut.Myrtle.Violet
end
/- MyrtleGroup -/
section
namespace Linnik2.Butternut.Myrtle.Violet
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
lemma ceiling_eq (hc : Nat.Coprime 3 r) :
    ceiling r = (55*both r 1+1796*both r 2)/(r.totient:ℝ)^2 := by
  simp only [ceiling,both,tailMoment,Nat.totient_mul hc,show Nat.totient 3 = 2 by decide,
    Nat.cast_mul,Nat.cast_ofNat]
  ring


end
end Linnik2.Butternut.Myrtle.Violet
end
/- MyrtleBillable -/
section
namespace Linnik2.Butternut.Myrtle.Violet
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)
def invoice (r : ℕ) := 55 * seed true r * stride r ^ 3 + 1796 * adj4 r
def dueAt (r : ℕ) := invoice r * 1000000000000 / denom r + 1

lemma bound_invoice (w : Wide (3*Q) n) (hq : r ∣ Q) (hr : legit r) :
    Locust.Violet.piece (finRotate n) Q r * denom r ≤ invoice r := by
  have hx := second_bound w (Nat.mul_dvd_mul_left 3 hq) hr
  have ht : 0 < (r.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr ((good_iff _).mp hr.1).2.1.pos
  refine le_trans (mul_le_mul_of_nonneg_right (cap w hq hr.2) (Nat.cast_nonneg _)) ?_
  rw [ceiling_eq hr.2,denom,←tot_eq hr.1,Nat.cast_mul,Nat.cast_pow,
    mul_comm (step4 r:ℝ),←mul_assoc,div_mul_cancel₀ _ (by positivity),add_mul,invoice]
  push_cast
  apply add_le_add
  · rw [←seed_true hr,step4,Nat.cast_pow]
    exact le_of_eq (by ring)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (by norm_num)

theorem dueAt_bound (w : Wide (3*Q) n) (hq : r ∣ Q) (hr : legit r) :
    Locust.Violet.piece (finRotate n) Q r ≤ (dueAt r:ℝ)/1000000000000 := by
  have h₀ : 0 < (denom r:ℝ) := Nat.cast_pos.mpr (denom_pos hr)
  have he : (invoice r:ℝ)*1000000000000 ≤ (denom r:ℝ)*dueAt r := by
    exact_mod_cast (Nat.lt_mul_div_succ (invoice r * 1000000000000) (denom_pos hr)).le
  refine ((le_div_iff₀ h₀).mpr (bound_invoice w hq hr)).trans ?_
  rw [div_le_div_iff₀ h₀ (by norm_num),mul_comm (dueAt r:ℝ)]
  exact he


end
end Linnik2.Butternut.Myrtle.Violet
end
end

/- Yextra -/
section
namespace Linnik2.Butternut.Violet
open Finset Arcade GBLin.Alias GBLin.AliasPack GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Myrtle (partB stride stride_pos legit scaledB)
open scoped BigOperators Classical
noncomputable section
variable {S : Finset ℕ} {r : ℕ}

def floorB (r : ℕ) := partB r * 100000000000000 / (stride r*(2*tot r)^2)
def lost (r : ℕ) := if r % 3 ≠ 0 ∧ 5462 ≤ r then floorB r else 0

theorem lost_bill : 28995520000 ≤ Sumac.test lost := by decide +kernel

lemma lowB (h : legit r) : (floorB r:ℝ) ≤ tailMoment (3*r) 1 * 100000000000000 := by
  have hp : 0 < (r.totient:ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr ((good_iff r).mp h.1).2.1.pos)
  have hs : 0 < (stride r:ℝ) := Nat.cast_pos.mpr (stride_pos h.1)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < stride r * (2*(r.totient:ℝ))^2 from by positivity)
  have hm : (floorB r:ℝ) * (stride r*(2*(r.totient:ℝ))^2) ≤ (partB r:ℝ)*100000000000000 := by
    rw [tot_eq h.1]
    unfold floorB
    exact_mod_cast Nat.div_mul_le_self (partB r * 100000000000000) (stride r*(2*tot r)^2)
  refine hm.trans_eq ?_
  rw [←scaledB h,tailMoment,Nat.totient_mul h.2,show Nat.totient 3=2 by decide,
    Nat.cast_mul,Nat.cast_ofNat]
  field_simp

def extra := (oddSquarefreeDenominators 16383).filter (fun r => r % 3 ≠ 0 ∧ 5462 ≤ r)

lemma in_extra (hr : r ∈ extra) : legit r ∧ 5462 ≤ r := by
  obtain ⟨hm,hn,hl⟩ := mem_filter.mp hr
  rw [head_eq] at hm
  exact ⟨⟨(mem_filter.mp hm).2,Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun h => hn (Nat.mod_eq_zero_of_dvd h))⟩,hl⟩

theorem more_floor : 0.0002899552 ≤ ∑ r ∈ more extra, tailMoment r 1 := by
  have hh : Set.InjOn (fun r : ℕ => 3*r) extra :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) he
  rw [more,sum_image hh]
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 100000000000000)
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum (s:=extra) fun _ hr => lowB (in_extra hr).1)
  rw [←Nat.cast_sum]
  have h := lost_bill
  rw [Sumac.test_eq,lost_as_sum] at h
  exact (show (0.0002899552:ℝ)*100000000000000 ≤ (28995520000:ℕ) by norm_num).trans
    (Nat.cast_le.mpr h)
where
  lost_as_sum : (∑ r ∈ oddSquarefreeDenominators 16383, lost r) = ∑ r ∈ extra, floorB r := by
    rw [extra,sum_filter]
    rfl

lemma disjoint_more (h : ∀ r ∈ S, Nat.Coprime 3 r) (hl : ∀ r ∈ S, 16384 ≤ r) :
    Disjoint (S ∪ more S) (more extra) := by
  refine disjoint_left.mpr fun q hq hq' => ?_
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hq'
  rcases mem_union.mp hq with hm|hm
  · exact Nat.prime_three.coprime_iff_not_dvd.mp (h _ hm) (dvd_mul_right 3 r)
  obtain ⟨a,ha,he⟩ := mem_image.mp hm
  have he' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) he
  have ht := ((good_iff r).mp (in_extra hr).1.1).1
  exact ht.not_ge (he' ▸ hl a ha)

theorem sharp_tail (h : ∀ r ∈ S, Nat.Coprime 3 r) (hl : ∀ r ∈ S, 16384 ≤ r)
    (hs : ∀ r ∈ S ∪ more S, Odd r ∧ Squarefree r) (ht : ∀ r ∈ S ∪ more S, 16384 ≤ r) :
    (∑ r ∈ S ∪ more S, tailMoment r 1) ≤ 0.00161029106749 := by
  have he : ∀ q ∈ more extra, (Odd q ∧ Squarefree q) ∧ 16384 ≤ q := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
    obtain ⟨⟨hg,hc⟩,hu⟩ := in_extra hr
    obtain ⟨_,ho,hf⟩ := (good_iff r).mp hg
    exact ⟨⟨(by decide : Odd 3).mul ho,(Nat.squarefree_mul hc).mpr
      ⟨Nat.prime_three.squarefree,hf⟩⟩,by omega⟩
  have a := Avenue.tail (S:=(S ∪ more S) ∪ more extra)
    (fun q hq => (mem_union.mp hq).elim (hs q) (fun e => (he q e).1))
    (fun q hq => (mem_union.mp hq).elim (ht q) (fun e => (he q e).2))
  rw [sum_union (disjoint_more h hl)] at a
  linarith only [a,more_floor]

end
end Linnik2.Butternut.Violet
end

/- Ylimit -/
section
/- ButternutBlock -/
section
namespace Linnik2.Butternut.Violet
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
open scoped ComplexConjugate
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack

def batch (q : ℕ) :=
  (∑ j ∈ openNumerators q, Far.dueOne (oddOrbitLimit q j)) / (q.totient:ℝ)^2

lemma convert (q : ℕ) : batch q = 695*tailMoment q 1 + 1750*g q := by
  simp only [batch,Far.dueOne,Linden.size,sum_add_distrib,←mul_sum,tailMoment,g,prim,pow_mul,pow_one]
  ring

lemma charge_block (w : Wide Q n) (hr : 3*r ∣ Q) (hc : Nat.Coprime 3 r) :
    block n Q r ≤ batch r + batch (3*r) := by
  have h := sum_le_sum (s:=openNumerators r) fun i _ => Far.bound (at_lift w hr i)
  rw [sum_add_distrib,←sum_div] at h
  refine (div_le_div_of_nonneg_right h (sq_nonneg (r.totient:ℝ))).trans ?_
  rw [batch,batch,split_sum hc,Nat.totient_mul hc,show Nat.totient 3 = 2 by decide]
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,add_div]
  apply le_of_eq
  ring

end
end Linnik2.Butternut.Violet
end
/- ButternutTail -/
section
namespace Linnik2.Butternut.Violet
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
open scoped ComplexConjugate
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack

lemma applied (w : Wide Q n) (hd : ∀ r ∈ S, 3*r ∣ Q) (h : ∀ r ∈ S, Nat.Coprime 3 r) :
    ∑ r ∈ S, block n Q r ≤ ∑ r ∈ S ∪ more S, batch r := by
  have hh : Set.InjOn (fun r : ℕ => 3*r) S :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) he
  rw [sum_union (disjoint h),more,sum_image hh,←sum_add_distrib]
  exact sum_le_sum fun r hr => charge_block w (hd r hr) (h r hr)

theorem tail (w : Wide Q n) (hd : ∀ r ∈ S, 3*r ∣ Q) (h : ∀ r ∈ S, Nat.Coprime 3 r)
    (hl : ∀ r ∈ S, 16384 ≤ r) :
    ∑ r ∈ S, block n Q r ≤ 2.11672229190555 := by
  have hw (r) (hr : r ∈ S ∪ more S) : r ∣ Q ∧ 16384 ≤ r := by
    rcases mem_union.mp hr with hh|hh
    · exact ⟨(dvd_mul_left _ _).trans (hd r hh),hl r hh⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
    exact ⟨hd a ha,(hl a ha).trans (by omega)⟩
  have hs := fun r hr => And.intro (w.odd.of_dvd_nat (hw r hr).1)
    (w.sq.squarefree_of_dvd (hw r hr).1)
  have ht := fun r hr => (hw r hr).2
  apply (applied w hd h).trans
  simp only [convert,sum_add_distrib,←mul_sum]
  linarith only [sharp_tail h hl hs ht,Marjoram.main hs ht]

end
end Linnik2.Butternut.Violet
end
/- ButternutScale -/
section
namespace Linnik2.Butternut.Violet
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
open scoped ComplexConjugate
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
open Redwood (core core_std core_set smallPrimes small_sub at_least)

theorem limit (w : Wide Q n) (hd : ∀ r ∈ S, 3*r ∣ Q) (h : ∀ r ∈ S, Nat.Coprime 3 r)
    (hl : ∀ r ∈ S, 16384 ≤ r) :
    (core:ℝ) / core.totient * Linnik2.Violet.gain^2 / 512 * (∑ r ∈ S, block n Q r) ≤ 0.00889040 := by
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ratio (sq_nonneg Linnik2.Violet.gain)) (by norm_num : (0:ℝ) ≤ 512))
    (tail w hd h hl) (sum_nonneg fun _ _ => block_nn _ _ _) (by positivity)).trans ?_
  norm_num [Linnik2.Violet.gain]

end
end Linnik2.Butternut.Violet
end
/- LocustSplitCost -/
section
namespace Linnik2.Locust.Violet
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp window)
open Aster Juniper
open Redwood (modulus project full diluted newWindow erase)
variable (w : Plot)
open scoped ComplexConjugate
variable {a : ℕ}
open Linden (letter dot size single double third)
variable (p q f g : Row n)
variable [NeZero n]
variable {S : Finset ℕ} {U V : Point n → ℝ}
variable (σ : Equiv.Perm (Fin n))
open Redwood (core)

theorem tail_cap (hw : Wide (3*Q) n) (hd : ∀ r ∈ S, r ∣ Q) (hl : ∀ r ∈ S, 16384 ≤ r) :
    Kiln.cost core * Linnik2.Violet.gain^2 / 512 * (∑ r ∈ S, piece σ Q r) ≤ 0.00889040 := by
  have hh := Nat.coprime_of_squarefree_mul hw.sq
  have ha := Butternut.Violet.limit hw (S:=S) (fun r hr => Nat.mul_dvd_mul_left 3 (hd r hr))
    (fun r hr => hh.of_dvd_right (hd r hr)) hl
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=S) fun r hr => piece_le σ hw (hd r hr)) ?_) ha
  unfold Kiln.cost
  positivity

end
end Linnik2.Locust.Violet
end
end

/- Yhead -/
section
/- MyrtleDebit -/
section
namespace Linnik2.Butternut.Myrtle.Violet
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)
variable {L : ℕ → ℕ}
def roundUp (L : ℕ → ℕ) (r : ℕ) :=
  if L r = 0 then dueAt r else L r * 1000000000000 / (scale r * tot r ^ 2) + 1

def chargeAt (L : ℕ → ℕ) (r : ℕ) :=
  if r % 3 ≠ 0 ∧ 35 % r ≠ 0 then roundUp L r else 0

lemma roundUp_bound (h : Certified L 0 16384) (w : Wide (3*Q) n) (hq : r ∣ Q) (hr : legit r) :
    Locust.Violet.piece (finRotate n) Q r ≤ (roundUp L r:ℝ)/1000000000000 := by
  unfold roundUp
  split
  · exact dueAt_bound w hq hr
  rename_i he
  let a := scale r * tot r ^ 2
  have ha : 0 < a := by
    rw [show a = scale r * tot r ^ 2 by rfl,←tot_eq hr.1]
    exact Nat.mul_pos (pos_scale hr) (pow_pos (Nat.totient_pos.mpr ((good_iff _).mp hr.1).2.1.pos) _)
  have ha' : 0 < (a:ℝ) := Nat.cast_pos.mpr ha
  have hx : (L r:ℝ)*1000000000000 ≤ (a:ℝ)*↑(L r * 1000000000000 / a + 1) := by
    exact_mod_cast (Nat.lt_mul_div_succ (L r * 1000000000000) ha).le
  refine ((le_div_iff₀ ha').mpr (exact_piece h w hq ⟨hr,he⟩).le).trans ?_
  rw [div_le_div_iff₀ ha' (by norm_num),mul_comm _ (a:ℝ)]
  exact hx

lemma charge_bound (h : Certified L 0 16384) (w : Wide (3*Q) n) (hq : r ∣ Q)
    (hl : r < 16384) (he : ¬r ∣ 35) :
    Locust.Violet.piece (finRotate n) Q r ≤ (chargeAt L r:ℝ)/1000000000000 := by
  have hx := hq.trans (dvd_mul_left Q 3)
  have hg := (good_iff r).mpr ⟨hl,w.odd.of_dvd_nat hx,w.sq.squarefree_of_dvd hx⟩
  have hc := (Nat.coprime_of_squarefree_mul w.sq).of_dvd_right hq
  have hn : r % 3 ≠ 0 := fun z => (Nat.prime_three.coprime_iff_not_dvd.mp hc)
    (Nat.dvd_of_mod_eq_zero z)
  rw [chargeAt,ite_eq_left ⟨hn,fun z => he (Nat.dvd_of_mod_eq_zero z)⟩]
  exact roundUp_bound h w hq ⟨hg,hc⟩


end
end Linnik2.Butternut.Myrtle.Violet
end
/- MyrtleHead -/
section
namespace Linnik2.Butternut.Myrtle.Violet
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)
variable {L : ℕ → ℕ}
open Redwood (core)
def debit (L : ℕ → ℕ) := Sumac.test (chargeAt L)

lemma head (h : Certified L 0 16384) (w : Wide (3*Q) n)
    (hd : ∀ r ∈ S, r ∣ Q) (hl : ∀ r ∈ S, r < 16384) (he : ∀ r ∈ S, ¬r ∣ 35) :
    (∑ r ∈ S, Locust.Violet.piece (finRotate n) Q r) ≤ (debit L:ℝ)/1000000000000 := by
  have hm : S ⊆ oddSquarefreeDenominators 16383 := by
    rw [head_eq]
    intro r hr
    have hx := (hd r hr).trans (dvd_mul_left Q 3)
    exact mem_filter.mpr ⟨mem_range.mpr (hl r hr),(good_iff r).mpr
      ⟨hl r hr,w.odd.of_dvd_nat hx,w.sq.squarefree_of_dvd hx⟩⟩
  have hb := sum_le_sum (s:=S) fun r hr => charge_bound h w (hd r hr) (hl r hr) (he r hr)
  rw [←sum_div,←Nat.cast_sum] at hb
  rw [debit,Sumac.test_eq]
  exact hb.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => Nat.zero_le _))) (by norm_num))

lemma sum_upper (h : Certified L 0 16384) (w : Wide (3*Q) n) :
    Kiln.cost core * Linnik2.Violet.gain^2 / 512 *
      (∑ r ∈ Q.divisors \ Nat.divisors 35, Locust.Violet.piece (finRotate n) Q r) ≤
    2.92741 * Linnik2.Violet.gain^2 / 512 * ((debit L:ℝ)/1000000000000) + 0.00889040 := by
  let S := Q.divisors \ Nat.divisors 35
  have hd (r : ℕ) (hr : r ∈ S) := Nat.dvd_of_mem_divisors (mem_sdiff.mp hr).1
  have he (r : ℕ) (hr : r ∈ S) : ¬ r ∣ 35 :=
    fun e => (mem_sdiff.mp hr).2 (Nat.mem_divisors.mpr ⟨e,by decide⟩)
  rw [←sum_filter_add_sum_filter_not S (· < 16384),mul_add]
  refine add_le_add ?_ (Locust.Violet.tail_cap _ w
    (fun _ t => hd _ (mem_filter.mp t).1) (fun _ t => le_of_not_gt (mem_filter.mp t).2))
  have ha := head h w (S:=S.filter (· < 16384))
    (fun _ t => hd _ (mem_filter.mp t).1) (fun _ t => (mem_filter.mp t).2)
    (fun _ t => he _ (mem_filter.mp t).1)
  refine (mul_le_mul_of_nonneg_left ha (by unfold Kiln.cost; positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right Butternut.ratio (sq_nonneg Linnik2.Violet.gain)) (by norm_num)) (by positivity)


end
end Linnik2.Butternut.Myrtle.Violet
end
end

/- Ybenefit -/
section
/- MesquiteBenefit -/
section
namespace Linnik2.Meranti.Violet
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]
variable {D T : Type} [Add T] [Sub T]
variable {b₀ b₁ b₂ : D}
open Briar (Point)
open Caper (disp)
open Redwood (core core_full core_std core_set)
open Butternut (under equal_set any_phi)
def correction (Q n : ℕ) [NeZero Q] :=
  Linnik2.Violet.gain^2/512 * ∑ i : Fin 8, scaled (finRotate n)
    (fun A => (Locust.Violet.read A).removed 35 (places i))

def expense (Q n : ℕ) [NeZero Q] :=
  Linnik2.Violet.gain^2/512 * 𝔼 a, 𝔼 t, scaled (finRotate n)
    (fun A => Locust.Violet.bill (Redwood.extras Q core) prime_list.1 A a t^2)

omit [NeZero n] in
theorem benefit (hw : Wide (3*Q) n) (hd : core ∣ Q)
    (ht : Kiln.cost core * Linnik2.Violet.gain^2/512 *
      (∑ r ∈ Q.divisors \ Nat.divisors 35, Locust.Violet.piece (finRotate n) Q r) ≤ 0.05538503)
    (hr : 0.0032875978 ≤ correction Q n) : expense Q n ≤ 0.04576094 := by
  have e := Locust.Violet.smooth_bound (finRotate n) hw hd prime_list.1 places prime_list.2 away_list disjoint_list
  have ha := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ Linnik2.Violet.gain^2/512)
  have h := mul_le_mul scale_floor hr (by norm_num) (by unfold Kiln.cost; positivity)
  unfold correction at h
  unfold expense
  exact ha.trans (by linarith only [ht,h])


end
end Linnik2.Meranti.Violet
end
end

/- Ydebit -/
section
namespace Linnik2.Butternut.Myrtle.Violet
noncomputable section
theorem debit_book : debit rateBook = sumBook := by decide +kernel
end
end Linnik2.Butternut.Myrtle.Violet
end

/- Yregister -/
section
/- SequoiaBook -/
section
namespace Linnik2.Sequoia.Violet
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}
open Butternut.Myrtle
open Meranti (places prime_list away_list disjoint_list)
open Redwood (core)

structure Entry where
  c : ℕ
  a : ℕ
  r : ℕ

def due (m : ℕ) : ℚ := (Butternut.Myrtle.Violet.roundUp Butternut.Myrtle.Violet.rateBook m:ℚ)/1000000000000

namespace Entry
variable (e : Entry)

def valid (p : ℕ) : Prop :=
    e.c.Prime ∧ p.Coprime e.c ∧ e.c.Coprime 35 ∧ e.c ∣ core ∧
    p*e.c < 16384 ∧ e.r ≠ 0 ∧ e.r ≤ 20000

instance (p : ℕ) : Decidable (e.valid p) := by unfold valid; infer_instance

def a₀ := (e.a:ℚ)/1000
def r₀ := (e.r:ℚ)/10000
def wt := e.a₀/e.c
def fee := e.a₀^2 * (1/(e.c:ℚ) - (1/(e.c:ℚ))^2)
def mark (p : ℕ) := e.a₀ *
  ((2-e.r₀)*((due p - 1/1000000000000)/e.c) - due (p*e.c)/e.r₀)

end Entry

structure Book where
  line : List Entry
  rank : ℕ
  rate : ℕ
  cap : ℕ
  lower : ℕ

namespace Book
variable (B : Book)

def level := (B.rate:ℚ)/1000
def weight := (B.line.map Entry.wt).sum
def amount := (B.line.map Entry.fee).sum+(1-11/35)*B.weight^2
def tax := (B.cap:ℚ)/1000000000000
def value (p : ℕ) :=
  (B.line.map (fun e => e.mark p)).sum -
    B.weight*(B.level*B.tax + 11/35*due p/B.level) - B.amount*due p

def sane (p : ℕ) : Prop := p.Prime ∧ chosen Butternut.Myrtle.Violet.rateBook p ∧ B.rate ≠ 0 ∧
  (∀ i : Fin B.line.length, (B.line.get i).valid p) ∧
  Pairwise (fun i j => (B.line.get i).c.Coprime (B.line.get j).c)

instance (p : ℕ) : Decidable (B.sane p) := by
  unfold sane chosen legit Pairwise;infer_instance

def profitable (p : ℕ) := (B.lower:ℚ)/1000000000 ≤ B.value p

instance (p : ℕ) : Decidable (B.profitable p) := by unfold profitable; infer_instance

end Book

end
end Linnik2.Sequoia.Violet
end
/- SequoiaFill -/
section
namespace Linnik2.Sequoia.Violet
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}
open Butternut.Myrtle
open Meranti (places prime_list away_list disjoint_list)
open Redwood (core)

namespace Book
variable (B : Book) (h : B.sane p)
lemma expand (L : List Entry) (f : Entry → ℚ) :
    ((L.map f).sum:ℝ) = ∑ i : Fin L.length, (f (L.get i):ℝ) := by
  have t : (L.map f).sum = ∑ i : Fin L.length, f (L.get i) := by
    rw [←List.sum_ofFn]
    change _ = (List.ofFn (f ∘ L.get)).sum
    rw [←List.map_ofFn,List.ofFn_get]
  rw [t,Rat.cast_sum]

def fill {p : ℕ} (h : B.sane p) : Rack p 35 (Fin B.line.length) where
  atPrime i := (B.line.get i).c
  valid i := (h.2.2.2.1 i).1
  diff := h.2.2.2.2
  away i := (h.2.2.2.1 i).2.1
  base i := (h.2.2.2.1 i).2.2.1
  amount i := ((B.line.get i).a₀:ℝ)
  amount_nn i := by unfold Entry.a₀; positivity
  rate i := ((B.line.get i).r₀:ℝ)
  rate_pos i := by
    have := Nat.pos_of_ne_zero (h.2.2.2.1 i).2.2.2.2.2.1
    unfold Entry.r₀; positivity

omit [NeZero p] in
lemma fill_fits : (B.fill h).fits core :=
  fun i => (h.2.2.2.1 i).2.2.2.1

omit [NeZero p] in
lemma fill_weight : (B.fill h).weight = (B.weight:ℝ) := by
  rw [weight,expand]
  simp only [Rack.weight,fill,Entry.wt,Rat.cast_div,Rat.cast_natCast]

omit [NeZero p] in
lemma fill_pos (h : B.sane p) : 0 < (B.level:ℝ) := by
  have := Nat.pos_of_ne_zero h.2.2.1
  unfold level
  positivity

end Book

end
end Linnik2.Sequoia.Violet
end
/- SequoiaMass -/
section
namespace Linnik2.Sequoia.Violet
open GBLin GBLin.Alias GoldbachLiLiuFourier
open Finset Arcade Locust GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
variable {Q d b p c l n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero p] [NeZero c] [NeZero l]
variable {I J : Type} [Fintype I] [Fintype J]
variable {F G : ZMod Q → ℝ} {hd : d ∣ Q} {U V : Point n → ℝ}
variable (A : Coherent)
variable (σ : Equiv.Perm (Fin n))
variable {S T : Finset ℕ}
open Butternut.Myrtle
open Meranti (places prime_list away_list disjoint_list)
open Redwood (core)

namespace Book
variable (B : Book) (h : B.sane p)
omit [NeZero p] in
lemma fill_amount : (B.fill h).levy = (B.amount:ℝ) := by
  rw [Rack.levy,share_eq,B.fill_weight h,amount,Rat.cast_add,expand]
  simp only [Rack.cost,fill,Entry.fee,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,
    Rat.cast_sub,Rat.cast_natCast,Rat.cast_ofNat]

omit [NeZero p] in
lemma fill_nn : 0 ≤ (B.fill h).levy := by
  rw [Rack.levy,share_eq]
  refine add_nonneg (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) ?_)
    (mul_nonneg (by norm_num) (sq_nonneg _))
  have hc : (1:ℝ) ≤ ((B.fill h).atPrime i:ℝ) := by exact_mod_cast (B.fill h).valid i |>.one_lt.le
  rw [sq]
  exact sub_nonneg.mpr (mul_le_of_le_one_right (by positivity) ((div_le_iff₀ (by linarith : (0:ℝ) <
    ((B.fill h).atPrime i:ℝ))).mpr (by linarith)))

end Book

end
end Linnik2.Sequoia.Violet
end
end
