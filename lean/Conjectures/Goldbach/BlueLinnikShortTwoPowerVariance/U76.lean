import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U75
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger076 for the common LinnikFiveUnconditional environment.

/- RedwoodFinish -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Blue Kiln Blue.Lathe Arcade Filter
open Linnik2.Finch.Gannet.Canopy
variable {A ε : ℝ} {q d : ℕ}

variable [NeZero d]

def Bound (d : ℕ) [NeZero d] (B : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ (Q : ℕ) [NeZero Q], Shell (rack q) Q →
    Reserve (extras Q d) q.factorial d B ε

lemma Bound.ready (h : Bound d A) (hs : standard d) (hd : All127 d) :
    Estimate d A 0.0007485 0.00134 := by
  intro ε hε
  filter_upwards [eventually_ge_atTop d,eventually_ge_atTop 2520,h ε hε] with q hq hn ht
  intro Q _ s
  have hw := Weave.wide s
  have hz := divides hs hq s
  have hi := shifted hw hd hz
  have hl := scaled_floor (subwide hw (Nat.mul_dvd_mul_left 3 hz)) hd
    (Nat.dvd_factorial (by decide : 0 < 2520) hn)
  refine ⟨?_,min_level _ (extras_high hw hd hz),ht Q s⟩
  unfold Caper.gain at hl
  linarith only [hl,hi]

theorem goal (h : Bound core 0.8670972) :
(
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 ≠ 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
) :=
  (h.ready core_std core_full).frozen core_std (by norm_num) (by norm_num)

end
end Linnik2.Redwood

end

/- ButternutJoin -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section

structure Place where
  x : ℝ
  y : ℝ
  u : ℝ
  v : ℝ

variable (z : Place)

def spin (a : Key) := z.x ^ a.1 * z.y ^ a.2.1 * z.u ^ a.2.2.1 * z.v ^ a.2.2.2
def single (a : Bit) : ℝ := a.2 * spin z a.1
def bill : Sheet → ℝ
  | [] => 0
  | a :: s => single z a + bill s

lemma spin_shift (a b : Key) : spin z (shift a b) = spin z a * spin z b := by
  simp only [spin,shift,pow_add]
  ring

lemma bill_front (a : Bit) (f : Sheet → Sheet) (b : ℝ)
    (h : ∀ q, bill z (f q) = b + bill z q) (q : Sheet) :
    bill z (front a f q) = single z a + (b + bill z q) := by
  induction q with
  | nil => simp only [front,bill,h]
  | cons c t ih =>
    rw [front]
    split
    · rw [bill,h]
    split
    · next he =>
        simp only [bill,single,h,he,Int.cast_add]
        ring
    · simp only [bill,ih]
      ring

lemma bill_join (s t : Sheet) : bill z (join s t) = bill z s + bill z t := by
  induction s generalizing t with
  | nil => simp only [join,bill,zero_add]
  | cons a s ih => rw [join,bill_front z a _ _ ih,bill,add_assoc]

end
end Linnik2.Butternut

end

/- ButternutGrid -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section

def sq (p : Sheet) := prod p p

variable (z : Place)

lemma bill_fixed (a : ℤ) : bill z (fixed a) = a := by simp [fixed,bill,single,spin]
lemma bill_digit (a : Key) : bill z (digit a) = spin z a := by simp [digit,bill,single]
lemma single_times (a b : Bit) : single z (times a b) = single z a * single z b := by
  simp only [single,times,spin_shift,Int.cast_mul]
  ring
lemma bill_line (a : Bit) (p : Sheet) : bill z (line a p) = single z a * bill z p := by
  induction p with
  | nil => simp only [line,bill,mul_zero]
  | cons b p ih => simp only [line,bill,ih,single_times,mul_add]
lemma bill_prod (p q : Sheet) : bill z (prod p q) = bill z p * bill z q := by
  induction p with
  | nil => simp only [prod,bill,zero_mul]
  | cons b p ih => simp only [prod,bill_join,bill_line,ih,bill,add_mul]
lemma bill_fee (a : ℤ) (p : Sheet) : bill z (fee a p) = a * bill z p := by
  simp [fee,bill_line,single,spin]
lemma bill_diff (p q : Sheet) : bill z (diff p q) = bill z p - bill z q := by
  simp [diff,bill_join,bill_fee,sub_eq_add_neg]
lemma bill_sq (p : Sheet) : bill z (sq p) = (bill z p)^2 := by
  rw [sq,bill_prod,pow_two]
lemma zero {p : Sheet} (h : ok p = true) : bill z p = 0 := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    simp only [ok,Bool.and_eq_true,beq_iff_eq] at h
    simp only [bill,single,h.1,Int.cast_zero,zero_mul,zero_add,ih h.2]

lemma confirm (p q : Sheet) (h : ok (diff p q) = true) : bill z p = bill z q := by
  apply sub_eq_zero.mp
  rw [← bill_diff]
  exact zero z h
end
end Linnik2.Butternut

end

/- ButternutTable -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section

variable (z : Place)
lemma bill_tally (p : ℕ → Sheet) (n : ℕ) :
    bill z (tally p n) = ∑ i ∈ range n, bill z (p i) := by
  induction n with
  | zero => simp only [tally,bill,range_zero,sum_empty]
  | succ n ih => rw [tally,bill_join,ih,sum_range_succ,add_comm]

lemma positive (p : List Key) (h : List (List ℤ))
    (hn : symOK p.length h = true ∧ bpsd p.length 1 h = true) :
    0 ≤ bill z (form p h) := by
  simp only [form,bill_tally,bill,single,spin_shift,add_zero,←mul_assoc]
  exact bpsd_sound p.length 1 h (by decide) hn.1 hn.2 (fun i => spin z (readKey p i))

lemma bill_rad : bill z rad = 3*(1-z.x^2-z.y^2)-z.u^2-z.v^2 := by
  simp [rad,bill_diff,bill_fixed,bill_fee,bill_join,bill_digit,spin]
  ring

def release (s : Sheet) := ∀ z : Place, 0 ≤ bill z rad → 0 ≤ bill z s

lemma release.add {s t : Sheet} (a : release s) (b : release t) : release (join s t) := by
  intro z h
  rw [bill_join]
  exact add_nonneg (a z h) (b z h)

lemma release.bound {s : Sheet} (a : release s) : release (prod rad s) := by
  intro z h
  rw [bill_prod]
  exact mul_nonneg h (a z h)
end
end Linnik2.Butternut

end

/- ButternutData -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
noncomputable section

lemma check0 : symOK row0.length gram0 = true ∧ bpsd row0.length 1 gram0 = true := by
  decide +kernel
lemma part0_nn : release part0 := fun z _ => positive z _ _ check0

lemma check1 : symOK row1.length gram1 = true ∧ bpsd row1.length 1 gram1 = true := by
  decide +kernel
lemma part1_nn : release part1 := fun z _ => positive z _ _ check1

lemma check2 : symOK row2.length gram2 = true ∧ bpsd row2.length 1 gram2 = true := by
  decide +kernel
lemma part2_nn : release part2 := fun z _ => positive z _ _ check2

lemma check3 : symOK row3.length gram3 = true ∧ bpsd row3.length 1 gram3 = true := by
  decide +kernel
lemma part3_nn : release part3 := fun z _ => positive z _ _ check3

lemma check4 : symOK row4.length gram4 = true ∧ bpsd row4.length 1 gram4 = true := by
  decide +kernel
lemma part4_nn : release part4 := fun z _ => positive z _ _ check4

lemma check5 : symOK row5.length gram5 = true ∧ bpsd row5.length 1 gram5 = true := by
  decide +kernel
lemma part5_nn : release part5 := fun z _ => positive z _ _ check5

lemma check6 : symOK row6.length gram6 = true ∧ bpsd row6.length 1 gram6 = true := by
  decide +kernel
lemma part6_nn : release part6 := fun z _ => positive z _ _ check6

lemma check7 : symOK row7.length gram7 = true ∧ bpsd row7.length 1 gram7 = true := by
  decide +kernel
lemma part7_nn : release part7 := fun z _ => positive z _ _ check7

lemma spread_nn : release spread := by
  exact ((part0_nn.add part1_nn).add (part2_nn.add part3_nn)).add
    (((part4_nn.add part5_nn).add (part6_nn.add part7_nn)).bound)

end
end Linnik2.Butternut

end

/- ButternutWord -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section

namespace Word
def val (z : Place) (p : Word) := bill z p
variable (z : Place)

lemma plus (p q : Word) : val z (p + q) = val z p + val z q := bill_join z p q
lemma minus (p q : Word) : val z (p - q) = val z p - val z q := bill_diff z p q
lemma mul (p q : Word) : val z (p * q) = val z p * val z q := bill_prod z p q
lemma neg (p : Word) : val z (-p) = - val z p := by
  have h (s : Sheet) : bill z (fee (-1) s) = - bill z s := by simp [bill_fee]
  exact h p
lemma num (n : ℕ) : val z (OfNat.ofNat n) = (n : ℝ) := by
  change bill z (fixed n) = _
  rw [bill_fixed,Int.cast_natCast]

lemma xx : val z x = z.x := by simp [val,x,bill_digit,spin]
lemma yy : val z y = z.y := by simp [val,y,bill_digit,spin]
lemma uu : val z u = z.u := by simp [val,u,bill_digit,spin]
lemma vv : val z v = z.v := by simp [val,v,bill_digit,spin]

lemma criterion (p : Word) (h : ok (diff spread p) = true)
    (hz : 0 ≤ 3*(1-z.x^2-z.y^2)-z.u^2-z.v^2) : 0 ≤ val z p := by
  rw [val,← confirm z _ _ h]
  exact spread_nn z ((bill_rad z).symm ▸ hz)
end Word
end
end Linnik2.Butternut

end

/- ButternutMetric -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section

open Scaling (apply)
instance : Scaling ℝ := ⟨fun n v => n * v⟩
lemma Word.scale (z : Place) (n : ℕ) (p : Word) :
    Word.val z (apply n  p) = apply n (Word.val z p) := by
  have h (s : Sheet) : bill z (fee n s) = (n:ℝ) * bill z s := by
    rw [bill_fee,Int.cast_natCast]
  exact h p

variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]

end
end Linnik2.Butternut

end

/- ButternutCheck -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section

end
end Linnik2.Butternut

end

/- ButternutVal -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section

namespace Word
variable (z : Place)
def vec (p : Duo Word) : Duo ℝ := (val z p.1,val z p.2)
def mat2 (g : Array2 Word) : Array2 ℝ := (vec z g.1,vec z g.2)
lemma vpair (p q : Duo Word) : val z (pair p q) = pair (vec z p) (vec z q) := by
  simp only [pair,vec,plus,mul]
lemma vact (g : Array2 Word) (p : Duo Word) : vec z (act g p) = act (mat2 z g) (vec z p) := by
  unfold act
  exact Prod.ext (vpair z g.1 p) (vpair z g.2 p)
lemma vtrans (g : Array2 Word) : mat2 z (trans g) = trans (mat2 z g) := rfl
lemma vmass (g : Array2 Word) : val z (mass g) = mass (mat2 z g) := by
  simp only [mass,mat2,plus,vpair]
lemma vcov (p q r : Duo Word) (b : Word) :
    mat2 z (cov p q r b) = cov (vec z p) (vec z q) (vec z r) (val z b) := by
  simp only [mat2,vec,cov,minus,plus,mul]
lemma vpoly (p q : Duo Word) (g : Array2 Word) :
    val z (poly p q g) = poly (vec z p) (vec z q) (mat2 z g) := by
  simp only [poly,plus,mul,scale,vpair,vact,vmass,vtrans]
lemma vrate (p : Duo Word) : val z (rate p) = rate (vec z p) := by
  simp only [rate,plus,mul,scale,vpair]
lemma unit : val z 1 = 1 := by
  change bill z (fixed 1) = 1
  rw [bill_fixed,Int.cast_one]
lemma vtax (a b c d : Word) :
    val z (tax a b c d) = tax (val z a) (val z b) (val z c) (val z d) := by
  simp only [tax,charge,wedge,face,plus,minus,scale,neg,vrate,vpoly,vcov,unit]
  simp only [vec,scale,minus,neg]
lemma shape : val z sought = tax z.x z.y z.u z.v := by
  rw [sought,vtax,xx,yy,uu,vv]
end Word
end
end Linnik2.Butternut

end

/- ButternutCertified -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section

theorem paid (x y u v : ℝ) (h : 0 ≤ 3*(1-x^2-y^2)-u^2-v^2) :
    0 ≤ tax x y u v := by
  let z := Place.mk x y u v
  exact (Word.criterion z sought checked h).trans_eq (Word.shape z)

end
end Linnik2.Butternut

end

/- ButternutBeam -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}

def Beam (u v : I → Duo ℝ) (g : Array2 ℝ) :=
  ∀ p q, (𝔼 i, pair p (u i) * pair q (v i)) = pair p (act g q)

lemma Beam.eq (h : Beam u v g) (p q : Duo ℝ) :
    (𝔼 i, pair p (u i) * pair q (v i)) = pair p (act g q) := h p q

lemma turn (a b : Duo ℝ) : pair a b = pair b a := by
  unfold pair
  ring
lemma adjoint (p q : Duo ℝ) (g : Array2 ℝ) : pair p (act g q) = pair (act (trans g) p) q := by
  unfold act trans pair
  ring
lemma Beam.flip (h : Beam u v g) : Beam v u (trans g) := by
  intro p q
  simp_rw [mul_comm (pair p (v _)),h.eq,adjoint (g:=g),turn (act (trans g) q)]

def read (p q : Duo ℝ) (g : Array2 ℝ) := pair p (act g q)
lemma Beam.scan (h : Beam u v g) :
    (𝔼 i, pair (u i) (act g (v i))) = mass g := by
  have eq (i : I) : pair (u i) (act g (v i)) =
      pair (1,0) (u i) * pair g.1 (v i) + pair (0,1) (u i) * pair g.2 (v i) := by
    simp [act,pair]
  simp only [eq,expect_add_distrib,h.eq]
  simp [act,mass,pair]
lemma Beam.squared (h : Beam u v g) :
    (𝔼 i, 𝔼 j, pair (u i) (u j) * pair (v i) (v j)) = mass g := by
  simp only [h.eq,h.scan]
lemma Beam.left (h : Beam u v g) (p : Duo ℝ) :
    (𝔼 i, 𝔼 j, pair p (u i) * pair p (u j) * pair (v i) (v j)) =
    pair (act (trans g) p) (act (trans g) p) := by
  simp only [mul_assoc,←mul_expect,h.eq,adjoint (g:=g)]
lemma Beam.right (h : Beam u v g) (q : Duo ℝ) :
    (𝔼 i, 𝔼 j, pair (u i) (u j) * (pair q (v i) * pair q (v j))) =
    pair (act g q) (act g q) := by
  simp_rw [mul_comm (pair (u _) (u _))]
  exact h.flip.left q

end
end Linnik2.Butternut

end

/- ButternutTwo -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}

def point1 (p x : Duo ℝ) := pair p p * pair p x
def point2 (p x y : Duo ℝ) := 2*(pair p x * pair p y) + pair p p * pair x y

lemma Beam.first (h : Beam u v g) (p q : Duo ℝ) :
    (𝔼 i, point1 p (u i) * point1 q (v i)) = pair p p * pair q q * pair p (act g q) := by
  simp only [point1,mul_mul_mul_comm (pair p p) _ (pair q q),←mul_expect,h.eq]

lemma Beam.fold (h : Beam u v g) (p q : Duo ℝ) :
    (𝔼 i, 𝔼 j, (pair p (u i) * pair p (u j)) * (pair q (v i) * pair q (v j))) =
    pair p (act g q) * pair p (act g q) := by
  have e (i j : I) : (pair p (u i) * pair p (u j)) * (pair q (v i) * pair q (v j)) =
      (pair p (u i) * pair q (v i)) * (pair p (u j) * pair q (v j)) := mul_mul_mul_comm _ _ _ _
  simp only [e,←mul_expect,h.eq,←expect_mul]

def bin (p q : Duo ℝ) (g : Array2 ℝ) : ℝ :=
  let X := act (trans g) p
  let Y := act g q
  let a := pair p Y
  4*(a*a) + 2*(pair q q * pair X X) + 2*(pair p p * pair Y Y) + pair p p * pair q q * mass g

lemma Beam.second (h : Beam u v g) (p q : Duo ℝ) :
    (𝔼 i, 𝔼 j, point2 p (u i) (u j) * point2 q (v i) (v j)) = bin p q g := by
  have eq (i j : I) : point2 p (u i) (u j) * point2 q (v i) (v j) =
      4 * ((pair p (u i)*pair p (u j))*(pair q (v i)*pair q (v j))) +
      (2 * pair q q) * (pair p (u i) * pair p (u j) * pair (v i) (v j)) +
      (2 * pair p p) * (pair (u i) (u j) * (pair q (v i)*pair q (v j))) +
      (pair p p * pair q q) * (pair (u i) (u j)*pair (v i) (v j)) := by
    unfold point2
    ring
  simp only [eq,expect_add_distrib,←mul_expect,h.fold,h.left,h.right,h.squared]
  unfold bin
  ring

end
end Linnik2.Butternut

end

/- ButternutCross -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}

def spoke (p : Duo ℝ) (u : I → Duo ℝ) (i j k : I) :=
  pair p (u i) * pair (u j) (u k)
def middle (p q : Duo ℝ) (g : Array2 ℝ) :=
  pair (act (trans g) p) (act (trans g) (act g q))

lemma Beam.matching (h : Beam u v g) (p q : Duo ℝ) :
    (𝔼 i, 𝔼 j, 𝔼 k, spoke p u i j k * spoke q v i j k) = pair p (act g q) * mass g := by
  have he (i j k : I) : spoke p u i j k * spoke q v i j k =
      (pair p (u i)*pair q (v i)) * (pair (u j) (u k)*pair (v j) (v k)) :=
    mul_mul_mul_comm _ _ _ _
  simp only [he,←mul_expect,h.scan,←expect_mul,h.eq]

lemma Beam.crossed (h : Beam u v g) (p q : Duo ℝ) :
    (𝔼 i, 𝔼 j, 𝔼 k, spoke p u i j k * spoke q v j i k) = middle p q g := by
  have he (i j k : I) : spoke p u i j k * spoke q v j i k =
      (pair p (u i)*pair q (v j)) * (pair (u j) (u k)*pair (v i) (v k)) :=
    mul_mul_mul_comm _ _ _ _
  have mid (i j : I) : (pair p (u i)*pair q (v j)) * pair (u j) (act g (v i)) =
      pair p (u i) * (pair (act g (v i)) (u j) * pair q (v j)) := by
    rw [turn (u j)]
    ring
  have edge (i : I) : pair (act g (v i)) (act g q) = pair (act (trans g) (act g q)) (v i) := by
    rw [turn,adjoint]
  simp only [he,←mul_expect,h.eq,mid,edge]
  exact adjoint _ _ _

omit [Fintype I] in
lemma swing (p : Duo ℝ) (u : I → Duo ℝ) (i j k : I) : spoke p u i j k = spoke p u i k j := by
  rw [spoke,spoke,turn (u j)]

lemma Beam.reversed (h : Beam u v g) (p q : Duo ℝ) :
    (𝔼 i, 𝔼 j, 𝔼 k, spoke p u i j k * spoke q v k i j) = middle p q g := by
  rw [← h.crossed]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun j _ => expect_congr rfl fun k _ =>
    congrArg (· * spoke q v j i k) (swing p u i k j)

end
end Linnik2.Butternut

end

/- ButternutThree -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}

def point3 (p : Duo ℝ) (u : I → Duo ℝ) (i j k : I) : ℝ :=
  spoke p u i j k + spoke p u j i k + spoke p u k i j

omit [Fintype I] in
lemma three_turn (p : Duo ℝ) (u : I → Duo ℝ) (i j k : I) :
    point3 p u i j k = point3 p u j i k := by
  rw [point3,point3,swing p u k i j,add_comm (spoke p u i j k)]

omit [Fintype I] in
lemma three_roll (p : Duo ℝ) (u : I → Duo ℝ) (i j k : I) :
    point3 p u i j k = point3 p u i k j := by
  rw [point3,point3,swing p u i j k]
  ring

def tri (p q : Duo ℝ) (g : Array2 ℝ) := pair p (act g q)*mass g + 2*middle p q g

lemma Beam.spokes (h : Beam u v g) (p q : Duo ℝ) :
    (𝔼 i, 𝔼 j, 𝔼 k, spoke p u i j k * point3 q v i j k) = tri p q g := by
  simp only [point3,mul_add,expect_add_distrib,h.matching,h.crossed,h.reversed]
  unfold tri
  ring

lemma Beam.other (h : Beam u v g) (p q : Duo ℝ) :
    (𝔼 i, 𝔼 j, 𝔼 k, spoke p u j i k * point3 q v i j k) = tri p q g := by
  rw [←h.spokes,expect_comm]
  exact expect_congr rfl fun i _ => expect_congr rfl fun j _ => expect_congr rfl fun k _ =>
    congrArg (spoke p u i j k * ·) (three_turn q v j i k)

lemma Beam.last (h : Beam u v g) (p q : Duo ℝ) :
    (𝔼 i, 𝔼 j, 𝔼 k, spoke p u k i j * point3 q v i j k) = tri p q g := by
  rw [←h.other]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun j _ => expect_congr rfl fun k _ =>
    congrArg (spoke p u j i k * ·) (three_roll q v i k j)

lemma Beam.third (h : Beam u v g) (p q : Duo ℝ) :
    (𝔼 i, 𝔼 j, 𝔼 k, point3 p u i j k * point3 q v i j k) = 3 * tri p q g := by
  have eq (i j k : I) : point3 p u i j k =
      spoke p u i j k + spoke p u j i k + spoke p u k i j := rfl
  simp only [eq,add_mul,expect_add_distrib,h.last,h.spokes,h.other]
  ring

end
end Linnik2.Butternut

end

/- ButternutDuo -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}
open Linden (dot size double third)
def twice (z : ℂ) : Duo ℝ := (2*z.re,2*z.im)
def field (e : I → ℂ) (z : ℂ) (i : I) := twice (e i-z)

lemma twice_dot (z w : ℂ) : pair (twice z) (twice w) = 4 * dot z w := by
  simp only [twice,pair,dot,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring
lemma twice_size (z : ℂ) : pair (twice z) (twice z) = 4 * size z := by
  rw [twice_dot,Linden.dot_self]

lemma point_one (z p : ℂ) :
    point1 (twice z) (twice p) = 16 * Linden.single z p := by
  rw [point1,twice_size,twice_dot,Linden.single]
  ring
lemma point_two (z p q : ℂ) :
    point2 (twice z) (twice p) (twice q) = 48 * double z p q := by
  simp only [point2,twice_size,twice_dot,double]
  ring

omit [Fintype I] in
lemma point_three (e : I → ℂ) (z : ℂ) (i j k : I) :
    point3 (twice z) (field e z) i j k = 48 * third z (e i-z) (e j-z) (e k-z) := by
  simp only [point3,field,spoke,twice_dot,third]
  ring

lemma scaled (n : ℕ) (x : ℝ) : Scaling.apply n x = n*x := rfl

lemma real_poly (p q : Duo ℝ) (g : Array2 ℝ) :
    poly p q g = 31680*((pair p p*pair p p)*(pair q q*pair q q)) +
      195840*(pair p p*pair q q*pair p (act g q)) +
      41040*bin p q g + 8160*tri p q g := by
  norm_num [poly,scaled,bin,tri,middle]

lemma real_rate (z : ℂ) :
    rate (twice z) = 5760 * (520*size z + 1500 *
      (0.00035*size z+0.235*size z^2+4.5*size z^3)) := by
  norm_num [rate,twice_size,scaled]
  ring

end
end Linnik2.Butternut

end

/- ButternutMixed -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}
open Linden (dot size double third)
def mix (e f : I → ℂ) (z w : ℂ) :=
  352*(size z^2*size w^2) +
  2176*(𝔼 i, Linden.single z (e i-z)*Linden.single w (f i-w)) +
  4104*(𝔼 i, 𝔼 j, double z (e i-z) (e j-z)*double w (f i-w) (f j-w)) +
  272*(𝔼 i, 𝔼 j, 𝔼 k, third z (e i-z) (e j-z) (e k-z) *
    third w (f i-w) (f j-w) (f k-w))

lemma Beam.amount (h : Beam (field e z) (field f w) g) :
    poly (twice z) (twice w) g = 23040 * mix e f z w := by
  have h₁ := h.first (twice z) (twice w)
  have h₂ := h.second (twice z) (twice w)
  have h₃ := h.third (twice z) (twice w)
  have same (a b c : ℝ) : a*b*(a*c) = a^2*(b*c) := by ring
  simp only [field,point_one,point_two,same,←mul_expect] at h₁ h₂
  simp only [point_three,same,←mul_expect] at h₃
  rw [real_poly,←h₁,←h₂,twice_size,twice_size]
  unfold mix
  linarith only [h₃]

lemma mix_swap (e f : I → ℂ) (z w : ℂ) : mix e f z w = mix f e w z := by
  unfold mix
  simp_rw [mul_comm (size z ^ 2),mul_comm (Linden.single z _),
    mul_comm (double z _ _),mul_comm (third z _ _ _)]

end
end Linnik2.Butternut

end

/- ButternutGram -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}
open Linden (dot size double third)
variable [Nonempty I]
lemma center_mean (he : (𝔼 i, e i) = z) (hf : (𝔼 i, f i) = w) :
    (𝔼 i, (e i-z)*(f i-w)) = (𝔼 i, e i*f i)-z*w := by
  simp only [sub_mul,mul_sub,expect_sub_distrib,←mul_expect,←expect_mul,
    he,hf,expect_const univ_nonempty,sub_self,sub_zero]

omit [Nonempty I] in
lemma gram_of (u v : I → Duo ℝ) (g : Array2 ℝ)
    (h₁ : (𝔼 i, (u i).1 * (v i).1) = g.1.1)
    (h₂ : (𝔼 i, (u i).1 * (v i).2) = g.1.2)
    (h₃ : (𝔼 i, (u i).2 * (v i).1) = g.2.1)
    (h₄ : (𝔼 i, (u i).2 * (v i).2) = g.2.2) :
    Beam u v g := by
  intro p q
  have step (i : I) : pair p (u i) * pair q (v i) =
      (p.1*q.1)*((u i).1*(v i).1) + (p.1*q.2)*((u i).1*(v i).2) +
      (p.2*q.1)*((u i).2*(v i).1) + (p.2*q.2)*((u i).2*(v i).2) := by
    unfold pair
    ring
  simp only [step,expect_add_distrib,←mul_expect,h₁,h₂,h₃,h₄]
  unfold pair act
  simp only [pair]
  ring

lemma beams {r : ℂ} {b : ℝ} (he : (𝔼 i, e i) = z) (hf : (𝔼 i, f i) = w)
    (h : (𝔼 i, e i*f i) = r) (h' : (𝔼 i, e i * conj (f i)) = b / (2:ℂ)) :
    Beam (field e z) (field f w) (cov (twice z) (twice w) (twice r) b) := by
  have hp := center_mean he hf
  have hm := center_mean he (f:=fun i => conj (f i)) (w:=conj w) (by
    rw [←hf]
    apply Complex.ext <;> simp only [Linden.re_avg,Linden.im_avg,Complex.conj_re,
      Complex.conj_im,expect_neg_distrib])
  rw [h] at hp
  rw [h'] at hm
  have a := congrArg Complex.re hp
  have c := congrArg Complex.im hp
  have d := congrArg Complex.re hm
  have g := congrArg Complex.im hm
  simp only [Linden.re_avg,Linden.im_avg,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.conj_re,Complex.conj_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.ofReal_re,Complex.ofReal_im,
    show ∀ a b : ℝ, -a - -b = -(a-b) from fun a b => by ring,
    mul_neg,expect_add_distrib,expect_sub_distrib,expect_neg_distrib] at a c d g
  apply gram_of <;>
    simp only [field,twice,cov,mul_mul_mul_comm (2:ℝ) _ 2,←mul_expect,
      Complex.sub_re,Complex.sub_im] <;>
    linarith only [a,c,d,g]

end
end Linnik2.Butternut

end

/- ButternutAngle -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}
open Linden (dot size double third)

def bracket (e f : I → ℂ) : ℂ := 𝔼 i, e i * conj (f i)

lemma sym (e f : I → ℂ) : bracket f e = conj (bracket e f) := by
  have h (x : I → ℂ) : (𝔼 i, conj (x i)) = conj (𝔼 i, x i) := by
    apply Complex.ext <;> simp only [Linden.re_avg,Linden.im_avg,Complex.conj_re,
      Complex.conj_im,expect_neg_distrib]
  rw [bracket,bracket,←h]
  refine expect_congr rfl fun i _ => ?_
  rw [map_mul,starRingEnd_self_apply,mul_comm]

lemma first_sub (e f d : I → ℂ) :
    bracket (fun i => e i - f i) d = bracket e d - bracket f d := by
  simp [bracket,sub_mul,expect_sub_distrib]

lemma second_sub (e f d : I → ℂ) :
    bracket d (fun i => e i - f i) = bracket d e - bracket d f := by
  simp [bracket,mul_sub,expect_sub_distrib]

lemma first_mul (a : ℂ) (e f : I → ℂ) :
    bracket (fun i => a * e i) f = a * bracket e f := by
  simp only [bracket,mul_assoc,←mul_expect]

lemma second_mul (a : ℂ) (e f : I → ℂ) :
    bracket f (fun i => a * e i) = conj a * bracket f e := by
  rw [sym,first_mul,map_mul,←sym]

lemma pos_bracket (e : I → ℂ) : 0 ≤ (bracket e e).re := by
  rw [bracket,Linden.re_avg]
  exact expect_nonneg fun i _ => by
    rw [mul_comm,← Linden.parts,Complex.ofReal_re]
    exact sq_nonneg _

variable [Nonempty I]

lemma unit_frame (h : Linden.Frame e z) : bracket e e = 1 := by
  have h₁ (i : I) : e i * conj (e i) = 1 := by
    rw [mul_comm,←Linden.parts,size,h.unit]
    norm_num
  simp only [bracket,h₁,expect_const univ_nonempty]

omit [Nonempty I] in
lemma axis (e : I → ℂ) : bracket e (fun _ => 1) = 𝔼 i, e i := by simp [bracket]
end
end Linnik2.Butternut

end

/- ButternutDisk -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}
open Linden (dot size double third)
variable {k : I → ℂ} {t : ℂ}
variable [Nonempty I]
lemma disk_aux (he : (𝔼 i, e i) = z) (hf : (𝔼 i, f i) = w)
    (he' : bracket e e = 1) (hf' : bracket f f = 3) (h : bracket e f = 0) :
    0 ≤ 3*(1-z.re^2-z.im^2)-w.re^2-w.im^2 := by
  let a := fun _ : I => (1:ℂ)
  have aa : bracket a a = 1 := by rw [axis,expect_const univ_nonempty]
  have ea : bracket e a = z := (axis _).trans he
  have fa : bracket f a = w := (axis _).trans hf
  have ae : bracket a e = conj z := by rw [sym,ea]
  have af : bracket a f = conj w := by rw [sym,fa]
  have fe : bracket f e = 0 := by rw [sym,h,map_zero]
  have hp := pos_bracket (fun i => 3*a i - (3*conj z)*e i - conj w * f i)
  simp only [first_sub,second_sub,first_mul,second_mul,aa,ea,fa,ae,af,he',hf',h,fe,
    map_mul,starRingEnd_self_apply,mul_zero] at hp
  norm_num [Complex.mul_re,Complex.mul_im] at hp
  linarith only [hp]

def angled (e f : I → ℂ) := bracket e f = -1/2
omit [Nonempty I] in
lemma angled.flip (h : angled e f) : angled f e := by
  unfold angled at *
  rw [sym,h]
  rw [map_div₀,map_neg,map_one,map_ofNat]

lemma disk (he : Linden.Frame e z) (hf : Linden.Frame f w) (hk : Linden.Frame k t)
    (ef : angled e f) (fk : angled f k) (ke : angled k e) :
    0 ≤ 3*(1-z.re^2-z.im^2)-(w.re-t.re)^2-(w.im-t.im)^2 := by
  have hh : (𝔼 i, (f i - k i)) = w - t := by rw [expect_sub_distrib,hf.first,hk.first]
  rw [←Complex.sub_re,←Complex.sub_im]
  refine disk_aux he.first hh (unit_frame he) ?_ ?_
  · have kf := fk.flip
    unfold angled at *
    rw [first_sub,second_sub,second_sub,fk,kf,unit_frame hf,unit_frame hk]
    ring
  · have ek := ke.flip
    unfold angled at *
    rw [second_sub,ef,ek,sub_self]
end
end Linnik2.Butternut

end

/- ButternutWedge -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}
open Linden (dot size double third)
variable {k : I → ℂ} {t : ℂ}
variable [Nonempty I]

lemma face_amount (he : Linden.Frame e z) (hf : Linden.Frame f w) (ef : angled e f)
    (h : (𝔼 i, e i*f i) = t) :
    face (twice z) (twice w) (twice t) (-1) = 23040 * mix e f z w := by
  unfold face
  exact (beams he.first hf.first h (b:=-1) (by
    rw [Complex.ofReal_neg,Complex.ofReal_one]
    exact ef)).amount

lemma diagonal_amount (he : Linden.Frame e z) :
    face (twice z) (twice z) (twice z) (Scaling.apply 2 1) = 23040 * mix e e z z := by
  have h : (𝔼 i, e i * e i) = z := by simpa only [pow_two] using he.second
  unfold face
  exact (beams he.first he.first h (b:=Scaling.apply 2 1) (by
    rw [show (𝔼 i, e i * conj (e i)) = 1 from unit_frame he]
    norm_num [scaled])).amount

lemma wedge_amount (he : Linden.Frame e z) (hf : Linden.Frame f w) (ef : angled e f)
    (h : (𝔼 i, e i*f i) = t) :
    wedge (twice z) (twice w) (twice t) = 23040 * (mix e f z w - mix e e z z) := by
  rw [wedge,face_amount he hf ef h,diagonal_amount he,mul_sub]

lemma due (he : Linden.Frame e z) (hf : Linden.Frame f w) (hk : Linden.Frame k t)
    (ef : angled e f) (fk : angled f k) (ke : angled k e) (h : z+w+t=0) :
    0 ≤ charge (twice z) (twice w) (twice t) := by
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  simp only [Complex.add_re,Complex.add_im,Complex.zero_re,Complex.zero_im] at h₁ h₂
  have hp := paid _ _ _ _ (disk he hf hk ef fk ke)
  have q : ((w.re-t.re)-z.re,(w.im-t.im)-z.im) = twice w :=
    Prod.ext (by simp only [twice]; linarith only [h₁]) (by simp only [twice]; linarith only [h₂])
  have r : (-z.re-(w.re-t.re),-z.im-(w.im-t.im)) = twice t :=
    Prod.ext (by simp only [twice]; linarith only [h₁]) (by simp only [twice]; linarith only [h₂])
  rw [tax,q,r] at hp
  norm_num [scaled] at hp
  exact hp

end
end Linnik2.Butternut

end

/- ButternutCost -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}
open Linden (dot size double third)
variable {k : I → ℂ} {t : ℂ}

structure Three (e f k : I → ℂ) (z w t : ℂ) : Prop where
  left : Linden.Frame e z
  mid : Linden.Frame f w
  right : Linden.Frame k t
  ef : angled e f
  fk : angled f k
  ke : angled k e
  ef' : (𝔼 i, e i*f i) = t
  fk' : (𝔼 i, f i*k i) = z
  ke' : (𝔼 i, k i*e i) = w
  total : z+w+t = 0

def penalty (z : ℂ) := 520*size z+1500*(0.00035*size z+0.235*size z^2+4.5*size z^3)
def signed (e f k : I → ℂ) (z w t : ℂ) :=
  mix e e z z+mix f f w w+mix k k t t - mix e f z w-mix f k w t-mix k e t z

theorem Three.bound [Nonempty I] (h : Three e f k z w t) :
    signed e f k z w t ≤ penalty z + (penalty w + penalty t)/4 := by
  have hp := due h.left h.mid h.right h.ef h.fk h.ke h.total
  rw [charge,wedge_amount h.left h.mid h.ef h.ef',wedge_amount h.mid h.right h.fk h.fk',
    wedge_amount h.right h.left h.ke h.ke',real_rate,real_rate,real_rate,scaled] at hp
  norm_num only [Nat.cast_ofNat] at hp
  unfold signed penalty
  linarith only [hp]

def delta (x y z : ℝ) := x^2+y^2+z^2-x*y-y*z-z*x

lemma delta_nn (x y z : ℝ) : 0 ≤ delta x y z := by
  unfold delta
  linarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]

end
end Linnik2.Butternut

end

/- ButternutSigned -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}
open Linden (dot size double third)
variable {k : I → ℂ} {t : ℂ}

def flow (e f k : I → ℂ) (z w t : ℂ) :=
  352 * delta (size z^2) (size w^2) (size t^2) +
  2176 * (𝔼 i, delta (Linden.single z (e i-z)) (Linden.single w (f i-w)) (Linden.single t (k i-t))) +
  4104 * (𝔼 i, 𝔼 j, delta (double z (e i-z) (e j-z)) (double w (f i-w) (f j-w))
      (double t (k i-t) (k j-t))) +
  272 * (𝔼 i, 𝔼 j, 𝔼 l, delta (third z (e i-z) (e j-z) (e l-z))
      (third w (f i-w) (f j-w) (f l-w)) (third t (k i-t) (k j-t) (k l-t)))

lemma signed_eq : signed e f k z w t = flow e f k z w t := by
  unfold signed mix flow delta
  simp only [pow_two,expect_add_distrib,expect_sub_distrib]
  ring

lemma flow_nn : 0 ≤ flow e f k z w t := by
  unfold flow
  refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (delta_nn _ _ _))
    (mul_nonneg (by norm_num) (expect_nonneg fun _ _ => delta_nn _ _ _)))
    (mul_nonneg (by norm_num) (expect_nonneg fun _ _ => expect_nonneg fun _ _ => delta_nn _ _ _)))
    (mul_nonneg (by norm_num) (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => delta_nn _ _ _))

theorem Three.cost [Nonempty I] (h : Three e f k z w t) :
    flow e f k z w t ≤ penalty z + (penalty w + penalty t)/4 := by
  rw [←signed_eq]
  exact h.bound
end
end Linnik2.Butternut

end

/- ButternutRoots -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}
open Linden (dot size double third)
variable {k : I → ℂ} {t : ℂ}
structure Roots (a : I → ℂ) : Prop where
  vanish : ∀ i, (a i)^2+a i+1 = 0
  cycle : ∀ i, (a i)^3 = 1
  star : ∀ i, conj (a i) = (a i)^2
  mean : (𝔼 i, (a i)^2) = -1/2
variable {a : I → ℂ}

lemma unit_sum (h : Linden.Frame e z) (i : I) : e i * conj (e i) = 1 := by
  rw [mul_comm,←Linden.parts,size,h.unit]
  norm_num

lemma Roots.lead (h : Roots a) (he : Linden.Frame e z) (hf : ∀ i, f i = e i*a i) :
    angled e f := by
  unfold angled bracket
  rw [← h.mean]
  refine expect_congr rfl fun i _ => ?_
  rw [hf,map_mul,←mul_assoc,unit_sum he,one_mul,h.star]

lemma Roots.knot (h : Roots a) (hf : ∀ i, f i = e i*a i) (hk : ∀ i, k i = e i*(a i)^2) :
    (∀ i, k i = f i*a i) ∧ (∀ i, e i = k i*a i) := by
  constructor
  · intro i
    rw [hf,hk,pow_two,mul_assoc]
  · intro i
    rw [hk,mul_assoc,←pow_succ,h.cycle,mul_one]

lemma Roots.rotate (h : Roots a) (he : Linden.Frame e z) (hf : ∀ i, f i = e i*a i)
    (hk : ∀ i, k i = f i*a i) : (𝔼 i, f i*k i) = z := by
  rw [←he.second]
  refine expect_congr rfl fun i _ => ?_
  rw [hk,hf]
  linear_combination (e i)^2*h.cycle i

lemma Roots.combine [Nonempty I] (h : Roots a) (E : Linden.Frame e z) (F : Linden.Frame f w)
    (K : Linden.Frame k t) (hf : ∀ i, f i = e i*a i) (hk : ∀ i, k i = e i*(a i)^2) :
    Three e f k z w t := by
  obtain ⟨fk,ke⟩ := h.knot hf hk
  refine ⟨E,F,K,h.lead E hf,h.lead F fk,h.lead K ke,
    h.rotate K ke hf,h.rotate E hf fk,h.rotate F fk ke,?_⟩
  rw [←E.first,←F.first,←K.first,←expect_add_distrib,←expect_add_distrib,
    ←expect_const (univ_nonempty : (univ : Finset I).Nonempty) (0:ℂ)]
  refine expect_congr rfl fun i _ => ?_
  rw [hf,hk]
  linear_combination e i*h.vanish i

end
end Linnik2.Butternut

end

/- ButternutCube -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
open scoped ComplexConjugate
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}

lemma cube_slot (h : 3 ∣ Q) (p : ZMod Q) : (slotChar 3 1 p)^3 = 1 := by
  rw [slotChar_std h,←AddChar.map_nsmul_eq_pow]
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]

omit [NeZero n] in
lemma runs (h : 3 ∣ Q) (i : Fin n) : letter n Q 3 1 i ≠ 1 := by
  rw [letter,slotChar_std h,spark,map_pow,map_ofNat,Nat.cast_one,one_mul,
    ←AddChar.map_zero_eq_one (ZMod.stdAddChar (N:=3)),ne_eq,ZMod.injective_stdAddChar.eq_iff]
  exact pow_ne_zero _ (by decide)

lemma cycle (w : Wide Q n) (h : 3 ∣ Q) : Roots (letter n Q 3 1) := by
  let a := letter n Q 3 1
  have hc (i : Fin n) : (a i)^3 = 1 := cube_slot h _
  have hv (i : Fin n) : (a i)^2+a i+1 = 0 := by
    apply (mul_eq_zero.mp (show (a i - 1)*((a i)^2+a i+1) = 0 by
      linear_combination hc i)).resolve_left (sub_ne_zero.mpr (runs h i))
  have hz := orbit w h 1
  refine ⟨hv,hc,?_,?_⟩
  · intro i
    have hn : a i ≠ 0 := by
      intro e
      have j := hc i
      simp [e] at j
    apply mul_left_cancel₀ hn
    exact (unit_sum hz i).trans (by rw [←pow_succ',hc])
  · have hm : (𝔼 i, ((a i)^2+a i+1)) = 0 := by simp only [hv,expect_const univ_nonempty]
    change (𝔼 i, (a i)^2) = _
    rw [expect_add_distrib,expect_add_distrib,expect_const univ_nonempty,hz.first,hz.second] at hm
    rw [hz.second]
    linear_combination hm/2
end
end Linnik2.Butternut

end

/- ButternutTurn -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
open scoped ComplexConjugate
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
def lift (r l s : ℕ) := (3*l+s*r) % (3*r)

lemma reduce (hr : r ∣ Q) (a : ℕ) (x : ZMod Q) :
    slotChar r (a % r) x = slotChar r a x := by
  let : NeZero r := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) hr⟩
  rw [slotChar_std hr,slotChar_std hr,ZMod.natCast_mod]

lemma split (hr : 3*r ∣ Q) (a s : ℕ) (x : ZMod Q) :
    slotChar (3*r) (lift r a s) x = slotChar r a x * slotChar 3 s x := by
  have hp : 0 < r := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (NeZero.ne Q)
    (dvd_trans (dvd_mul_left r 3) hr))
  have hm : (x.val:ℝ) * (↑(3*a+s*r) / ↑(3*r)) =
      (x.val:ℝ)*((a:ℝ)/r) + (x.val:ℝ)*((s:ℝ)/3) := by
    push_cast
    have hr' : (r:ℝ) ≠ 0 := by positivity
    field_simp
  rw [lift,reduce hr]
  simp only [slotChar,hm,phase,←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem at_lift (w : Wide Q n) (hr : 3*r ∣ Q) (a : ℕ) :
    Three (letter n Q r a) (letter n Q (3*r) (lift r a 1))
      (letter n Q (3*r) (lift r a 2)) (oddOrbitLimit r a)
      (oddOrbitLimit (3*r) (lift r a 1)) (oddOrbitLimit (3*r) (lift r a 2)) := by
  have ht := (dvd_mul_right 3 r).trans hr
  refine (cycle w ht).combine (orbit w ((dvd_mul_left r 3).trans hr) a)
    (orbit w hr _) (orbit w hr _) ?_ ?_
  · intro i
    exact split hr _ _ _
  · intro i
    simp only [letter,split hr,Linden.repeat_slot ht]

end
end Linnik2.Butternut

end

/- ButternutPrimes -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
open scoped ComplexConjugate
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}

lemma rest {d : ℕ} (h : d ∣ 3*r) (a s : ℕ) :
    (lift r a s : ZMod d) = 3 * a + s * r := by
  have hh : lift r a s ≡ 3*a+s*r [MOD d] :=
    (Nat.mod_modEq _ (3*r)).of_dvd h
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh

lemma stay (a : ℕ) (s : ℕ) : (lift r a s : ZMod r) = 3 * a := by
  rw [rest (dvd_mul_left r 3),ZMod.natCast_self,mul_zero,add_zero]

lemma apart (a : ℕ) (s : ℕ) : (lift r a s : ZMod 3) = s * r := by
  rw [rest (dvd_mul_right 3 r),show (3:ZMod 3) = 0 by decide,zero_mul,zero_add]

lemma good {a s : ℕ} (hr : Nat.Coprime 3 r) (ha : a ∈ openNumerators r)
    (hs : s ∈ openNumerators 3) : lift r a s ∈ openNumerators (3*r) := by
  have hp : 0 < r := (Nat.zero_le a).trans_lt (mem_range.mp (mem_filter.mp ha).1)
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
  rw [Nat.coprime_mul_iff_right,← ZMod.isUnit_iff_coprime,← ZMod.isUnit_iff_coprime,apart,stay]
  constructor
  · exact ((ZMod.isUnit_iff_coprime _ _).mpr (mem_filter.mp hs).2).mul
      ((ZMod.isUnit_iff_coprime _ _).mpr hr.symm)
  · exact (show IsUnit (3:ZMod r) by
      simpa using (ZMod.isUnit_iff_coprime 3 r).mpr hr).mul
        ((ZMod.isUnit_iff_coprime _ _).mpr (mem_filter.mp ha).2)
end
end Linnik2.Butternut

end

/- ButternutBij -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
open scoped ComplexConjugate
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
def box (r : ℕ) := (openNumerators r) ×ˢ (openNumerators 3)
def emb (r : ℕ) (a : ℕ × ℕ) := lift r a.1 a.2

lemma neat {a b : ℕ} (ha : a ∈ openNumerators r) (hb : b ∈ openNumerators r)
    (h : (a : ZMod r) = b) : a = b :=
  ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt
    (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)

lemma unique (hr : Nat.Coprime 3 r) : Set.InjOn (emb r) (box r) := by
  intro p hp q hq eq
  have h₁ := congrArg (fun j : ℕ => (j : ZMod r)) eq
  have h₂ := congrArg (fun j : ℕ => (j : ZMod 3)) eq
  simp only [emb,stay] at h₁
  simp only [emb,apart] at h₂
  have hu : IsUnit (3:ZMod r) := by simpa using (ZMod.isUnit_iff_coprime 3 r).mpr hr
  have hv := (ZMod.isUnit_iff_coprime r 3).mpr hr.symm
  have ep := mem_product.mp hp
  have eq' := mem_product.mp hq
  exact Prod.ext (neat ep.1 eq'.1 (hu.mul_left_cancel h₁))
    (neat ep.2 eq'.2 (hv.mul_right_cancel h₂))

lemma onto (hr : Nat.Coprime 3 r) : (box r).image (emb r) = openNumerators (3*r) := by
  apply eq_of_subset_of_card_le
  · intro l hl
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
    exact good hr (mem_product.mp hp).1 (mem_product.mp hp).2
  · rw [card_image_of_injOn (unique hr),box,card_product]
    have num (q : ℕ) : (openNumerators q).card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      exact congrArg Finset.card (filter_congr fun _ _ => Nat.coprime_comm)
    rw [num,num,num,Nat.totient_mul hr,Nat.mul_comm]

lemma split_sum {α : Type} [AddCommMonoid α] (hr : Nat.Coprime 3 r) (F : ℕ → α) :
    ∑ j ∈ openNumerators (3*r), F j =
      ∑ i ∈ openNumerators r, (F (lift r i 1) + F (lift r i 2)) := by
  rw [←onto hr,sum_image (unique hr),box,sum_product]
  simp only [show openNumerators 3 = {1,2} by decide,emb,sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)),
    sum_singleton]
end
end Linnik2.Butternut

end

/- ButternutBlock -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
open scoped ComplexConjugate
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack

def batch (q : ℕ) :=
  (∑ j ∈ openNumerators q, penalty (oddOrbitLimit q j)) / (q.totient:ℝ)^2

lemma convert (q : ℕ) : batch q = 520*tailMoment q 1 + 1500*g q := by
  simp only [batch,penalty,Linden.size,sum_add_distrib,←mul_sum,tailMoment,g,prim,pow_mul,pow_one]
  ring

def factor (n Q : ℕ) [NeZero Q] (r a : ℕ) :=
  flow (letter n Q r a) (letter n Q (3*r) (lift r a 1)) (letter n Q (3*r) (lift r a 2))
    (oddOrbitLimit r a) (oddOrbitLimit (3*r) (lift r a 1)) (oddOrbitLimit (3*r) (lift r a 2))

def block (n Q : ℕ) [NeZero Q] (r : ℕ) :=
  (∑ a ∈ openNumerators r, factor n Q r a) / (r.totient:ℝ)^2

lemma block_nn (n Q : ℕ) [NeZero Q] (r : ℕ) : 0 ≤ block n Q r :=
  div_nonneg (sum_nonneg fun _ _ => flow_nn) (sq_nonneg _)

lemma charge_block (w : Wide Q n) (hr : 3*r ∣ Q) (hc : Nat.Coprime 3 r) :
    block n Q r ≤ batch r + batch (3*r) := by
  have h := sum_le_sum (s:=openNumerators r) fun i _ => (at_lift w hr i).cost
  rw [sum_add_distrib,←sum_div] at h
  refine (div_le_div_of_nonneg_right h (sq_nonneg (r.totient:ℝ))).trans ?_
  rw [batch,batch,split_sum hc,Nat.totient_mul hc,show Nat.totient 3 = 2 by decide]
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,add_div]
  apply le_of_eq
  ring

end
end Linnik2.Butternut

end

/- ButternutTail -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
open scoped ComplexConjugate
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack

def more (S : Finset ℕ) := S.image (fun r => 3*r)

lemma disjoint (h : ∀ r ∈ S, Nat.Coprime 3 r) : Disjoint S (more S) := by
  refine disjoint_left.mpr fun r hr hm => ?_
  obtain ⟨s,_,rfl⟩ := mem_image.mp hm
  exact (by decide : (3:ℕ).Prime).not_dvd_one ((h _ hr).dvd_of_dvd_mul_left
    (show 3 ∣ (3*s)*1 by simp))

lemma applied (w : Wide Q n) (hd : ∀ r ∈ S, 3*r ∣ Q) (h : ∀ r ∈ S, Nat.Coprime 3 r) :
    ∑ r ∈ S, block n Q r ≤ ∑ r ∈ S ∪ more S, batch r := by
  have hh : Set.InjOn (fun r : ℕ => 3*r) S :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) he
  rw [sum_union (disjoint h),more,sum_image hh,←sum_add_distrib]
  exact sum_le_sum fun r hr => charge_block w (hd r hr) (h r hr)

theorem tail (w : Wide Q n) (hd : ∀ r ∈ S, 3*r ∣ Q) (h : ∀ r ∈ S, Nat.Coprime 3 r)
    (hl : ∀ r ∈ S, 16384 ≤ r) :
    ∑ r ∈ S, block n Q r ≤ 1.8431880590948 := by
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
  linarith only [Avenue.tail hs ht,Marjoram.main hs ht]

end
end Linnik2.Butternut

end

/- ButternutScale -/
section
namespace Linnik2.Butternut
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
open scoped ComplexConjugate
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
open Redwood (core core_std core_set smallPrimes small_sub at_least)

def under := (Icc 5 127).filter Nat.Prime
lemma equal_set : smallPrimes = under := by
  ext p
  rw [under,mem_filter,mem_Icc]
  constructor
  · intro h
    have hh := Nat.mem_primeFactors.mp (small_sub h)
    rw [smallPrimes,mem_erase,mem_erase] at h
    exact ⟨⟨at_least hh.1 h.2.1 h.1,hh.1.dvd_factorial.mp hh.2.1⟩,hh.1⟩
  · rintro ⟨⟨hl,hu⟩,hp⟩
    rw [smallPrimes,mem_erase,mem_erase]
    exact ⟨by omega,by omega,Nat.mem_primeFactors.mpr
      ⟨hp,hp.dvd_factorial.mpr hu,(Nat.factorial_pos _).ne'⟩⟩

lemma any_phi {d : ℕ} (hp : 0 < d) (hf : d.primeFactors = under)
    (he : (∏ p ∈ under, p) = d) : d.totient = ∏ p ∈ under, (p-1) := by
  have hh := Nat.totient_mul_prod_primeFactors d
  rw [hf,he,Nat.mul_comm d.totient] at hh
  exact Nat.eq_of_mul_eq_mul_left hp hh

lemma any_ratio {d a : ℕ} (hn : 0 < a) (h : d * 100000 ≤ 292741 * a) :
    (d : ℝ)/a ≤ 2.92741 := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast hn
  have h' : (d:ℝ) * 100000 ≤ 292741 * a := by exact_mod_cast h
  exact (div_le_iff₀ hp).mpr (by linarith)

lemma ratio : (core : ℝ)/core.totient ≤ 2.92741 := by
  have hn := Nat.pos_of_ne_zero core_std.1.ne_zero
  have he : (∏ p ∈ under, p) = core := by rw [←equal_set]; rfl
  have ha := any_phi hn (core_set.trans equal_set) he
  apply any_ratio (Nat.totient_pos.mpr hn)
  rw [ha,←he]
  decide +kernel

theorem limit (w : Wide Q n) (hd : ∀ r ∈ S, 3*r ∣ Q) (h : ∀ r ∈ S, Nat.Coprime 3 r)
    (hl : ∀ r ∈ S, 16384 ≤ r) :
    (core:ℝ) / core.totient * Caper.gain^2 / 512 * (∑ r ∈ S, block n Q r) ≤ 0.01217307 := by
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ratio (sq_nonneg Caper.gain)) (by norm_num : (0:ℝ) ≤ 512))
    (tail w hd h hl) (sum_nonneg fun _ _ => block_nn _ _ _) (by positivity)).trans ?_
  norm_num [Caper.gain]

end
end Linnik2.Butternut

end

/- LocustLower -/
section
namespace Linnik2.Locust
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]

abbrev down (h : d ∣ Q) := ZMod.castHom h (ZMod d)

omit [NeZero d] [NeZero r] in
lemma chain (h : d ∣ Q) (k : r ∣ d) (x : ZMod Q) :
    down k (down h x) = down (k.trans h) x := by
  rw [←ZMod.natCast_zmod_val x,map_natCast,map_natCast,map_natCast]

lemma hom_avg {A B : Type} [Fintype A] [Fintype B] [AddGroup A] [AddGroup B]
    (π : A →+ B) (hs : Function.Surjective π) (F : B → ℝ) :
    (𝔼 x, F (π x)) = 𝔼 y, F y := by
  have hu (b : B) : (𝔼 x, F (π x+b)) = 𝔼 x, F (π x) := by
    obtain ⟨a,rfl⟩ := hs b
    exact Fintype.expect_equiv (Equiv.addRight a) _ _ (fun x => by simp)
  have hv (a : A) : (𝔼 b, F (π a+b)) = 𝔼 b, F b :=
    Fintype.expect_equiv (Equiv.addLeft (π a)) _ _ (fun _ => rfl)
  calc
    _ = 𝔼 b, 𝔼 x, F (π x+b) := by simp only [hu,expect_const univ_nonempty]
    _ = _ := by rw [expect_comm]; simp only [hv,expect_const univ_nonempty]

lemma lower (h : d ∣ Q) (F : ZMod d → ℝ) :
    (𝔼 x, F (down h x)) = 𝔼 y, F y := by
  refine hom_avg (down h).toAddMonoidHom ?_ F
  intro y
  exact ⟨y.val,(map_natCast (down h) _).trans (ZMod.natCast_zmod_val y)⟩

def Lands (h : d ∣ Q) (F : ZMod Q → ℝ) (G : ZMod d → ℝ) :=
  ∀ T : ZMod d → ℝ, (𝔼 x, T (down h x)*F x) = 𝔼 a, T a * G a

lemma weighted (h : d ∣ Q) : Lands h (baseWeight Q) (baseWeight d) := by
  intro T
  simp only [mul_comm _ (baseWeight _ _)]
  change (𝔼 x, white x*T (down h x)) = 𝔼 y, white y*T y
  rw [←restrict_units (fun x => T (down h x)),←restrict_units]
  apply Complex.ofReal_injective
  simp only [Arcade.real_mean]
  exact sum_fibres _ (ZMod.unitsMap_surjective h) (fun y => (T y.val:ℂ))

end
end Linnik2.Locust

end

/- LocustImage -/
section
namespace Linnik2.Locust
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}

lemma Lands.shift (h : Lands hd F G) (a : ZMod Q) :
    Lands hd (fun x => F (x+a)) (fun y => G (y+down hd a)) := by
  intro T
  refine Eq.trans (b:=𝔼 x, T (down hd x-down hd a)*F x) ?_ ?_
  · exact Fintype.expect_equiv (Equiv.addRight a) _ _ (by
      intro x
      change _ = T (down hd (x+a)-down hd a)*F (x+a)
      rw [map_add,add_sub_cancel_right])
  rw [h (fun y => T (y-down hd a))]
  symm
  exact Fintype.expect_equiv (Equiv.addRight (down hd a)) _ _ (by intro y; simp)

lemma Lands.mul (h : Lands hd F G) (c : ℝ) :
    Lands hd (fun x => c*F x) (fun x => c*G x) := by
  intro T
  simp only [mul_left_comm (T _) c,←mul_expect,h T]

lemma Lands.sub {f : ZMod Q → ℝ} {g : ZMod d → ℝ} (h : Lands hd F G) (e : Lands hd f g) :
    Lands hd (fun x => F x-f x) (fun x => G x-g x) := by
  intro T
  simp only [mul_sub,expect_sub_distrib,h T,e T]

lemma averaged {f : I → ZMod Q → ℝ} {g : I → ZMod d → ℝ} (hs : ∀ i, Lands hd (f i) (g i)) :
    Lands hd (fun x => 𝔼 i, f i x) (fun y => 𝔼 i, g i y) := by
  intro T
  simp only [mul_expect]
  rw [expect_comm,expect_comm (f:=fun y i => T y*g i y)]
  exact expect_congr rfl fun i _ => hs i T

lemma Lands.project (hd : d ∣ Q) (G : ZMod d → ℝ) :
    Lands hd (fun x => G (down hd x)) G := by
  intro T
  exact lower hd (fun a => T a * G a)

lemma Lands.twice (h : Lands hd F G) (hr : r ∣ d) {H : ZMod r → ℝ} (e : Lands hr G H) :
    Lands (hr.trans hd) F H := by
  intro T
  have a := h (fun x => T (down hr x))
  simp only [chain] at a
  exact a.trans (e T)

end
end Linnik2.Locust

end

/- LocustSplit -/
section
namespace Linnik2.Locust
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}

variable (hc : b.Coprime r)
lemma left (b r : ℕ) : b ∣ b*r := dvd_mul_right _ _
lemma right (b r : ℕ) : r ∣ b*r := dvd_mul_left _ _
def join (hc : b.Coprime r) (u : ZMod b) (v : ZMod r) :=
  (ZMod.chineseRemainder hc).symm (u,v)

lemma splitting (x : ZMod (b*r)) (hc : b.Coprime r) :
    ZMod.chineseRemainder hc x = (down (left b r) x,down (right b r) x) := by
  rw [←ZMod.natCast_zmod_val x,map_natCast,map_natCast,map_natCast]
  rfl

lemma joined (u : ZMod b) (v : ZMod r) (hc : b.Coprime r) :
    down (left b r) (join hc u v) = u ∧ down (right b r) (join hc u v) = v := by
  have h := splitting (join hc u v) hc
  rw [join,RingEquiv.apply_symm_apply] at h
  exact Prod.mk.inj h.symm

lemma recover (hr : b*r ∣ Q) (hc : b.Coprime r) (x : ZMod Q) :
    down hr x = join hc (down ((left b r).trans hr) x) (down ((right b r).trans hr) x) := by
  apply (ZMod.chineseRemainder hc).injective
  rw [splitting _ hc,chain,chain,join,RingEquiv.apply_symm_apply]

lemma on_product (hb : b ∣ Q) (hr : r ∣ Q) (hc : b.Coprime r)
    (f : ZMod b → ZMod r → ℝ) :
    (𝔼 x, f (down hb x) (down hr x)) = 𝔼 y, 𝔼 z, f y z := by
  let h := hc.mul_dvd_of_dvd_of_dvd hb hr
  have hu : (𝔼 x : ZMod Q, f (down hb x) (down hr x)) =
      𝔼 u : ZMod (b*r), f (down (left b r) u) (down (right b r) u) := by
    rw [← lower h (fun u => f (down (left b r) u) (down (right b r) u))]
    simp only [chain]
  refine hu.trans ?_
  refine Eq.trans (b:=𝔼 i : ZMod b × ZMod r, f i.1 i.2) ?_ (by
    rw [←univ_product_univ,expect_product])
  exact Fintype.expect_equiv (ZMod.chineseRemainder hc).toEquiv _ _ fun x =>
    by
      change _ = f (ZMod.chineseRemainder hc x).1 (ZMod.chineseRemainder hc x).2
      rw [splitting]

end
end Linnik2.Locust

end

/- LocustSeparate -/
section
namespace Linnik2.Locust
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}

variable {hb : b ∣ Q}

def lift (h : d ∣ Q) (G : ZMod d → ℝ) (x : ZMod Q) := G (down h x)

lemma separate (hr : b*r ∣ Q) (ht : b*t ∣ Q) (hb : b ∣ Q)
    (hc : b.Coprime t) (h₂ : r.Coprime t)
    (f : ZMod (b*r) → ℝ) (g : ZMod (b*t) → ℝ) (w : ZMod b → ℝ)
    (hz : Lands (left b r) f 0) :
    (𝔼 x, w (down hb x) * lift hr f x * lift ht g x) = 0 := by
  let test (a : ZMod (b*r)) (v : ZMod t) :=
    w (down (left b r) a)*f a*g (join hc (down (left b r) a) v)
  have he := on_product hr ((right b t).trans ht) (hc.mul_left h₂) test
  simp only [test,chain,←recover ht hc] at he
  unfold lift
  rw [he]
  let T (u : ZMod b) := w u*(𝔼 v, g (join hc u v))
  have h := hz T
  simpa only [T,Pi.zero_apply,mul_zero,expect_const univ_nonempty,←mul_expect,mul_right_comm (w _) _ (f _)] using h

lemma pull (hr : b*r ∣ Q) (hb : b ∣ Q)
    (f : ZMod (b*r) → ℝ) (w : ZMod b → ℝ) (he : Lands hr F f) :
    (𝔼 x, w (down hb x)*lift hr f x*F x) =
      𝔼 a, w (down (left b r) a) * f a ^ 2 := by
  have h := he (fun a => w (down (left b r) a) * f a)
  simp only [chain,sq,←mul_assoc,lift] at *
  exact h

lemma undo (hr : b*r ∣ Q) (hb : b ∣ Q)
    (f : ZMod (b*r) → ℝ) (w : ZMod b → ℝ) :
    (𝔼 x, w (down hb x)*lift hr f x*lift hr f x) =
      𝔼 a, w (down (left b r) a) * f a ^ 2 :=
  pull hr hb f w (Lands.project hr f)

end
end Linnik2.Locust

end

/- LocustBessel -/
section
namespace Linnik2.Locust
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}

lemma extract (w f : I → ℝ) (X : J → I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ j, (𝔼 i, w i*X j i*f i) = 𝔼 i, w i*X j i*X j i)
    (hb : ∀ j k, j ≠ k → (𝔼 i, w i*X j i*X k i) = 0) :
    (∑ j, 𝔼 i, w i*X j i*X j i) ≤ 𝔼 i, w i*f i^2 := by
  let Y (i : I) := ∑ j, X j i
  have he (j : J) : (𝔼 i, w i*X j i*Y i) = 𝔼 i, w i*X j i*X j i := by
    simp only [Y,mul_sum,expect_sum_comm]
    rw [sum_eq_single j]
    · exact fun k _ h => hb j k h.symm
    simp
  have hx : (𝔼 i, w i*Y i*f i) = ∑ j, 𝔼 i, w i*X j i*X j i := by
    simp only [Y,mul_sum,sum_mul,expect_sum_comm,ha]
  have hy : (𝔼 i, w i*Y i*Y i) = ∑ j, 𝔼 i, w i*X j i*X j i := by
    simp_rw [←he]
    simp only [←expect_sum_comm,←sum_mul,←mul_sum,Y]
  have h := expect_le_expect (s:=univ) fun i _ =>
    show 2*(w i*Y i*f i) ≤ w i*f i^2 + w i*Y i*Y i by
      nlinarith only [mul_nonneg (hw i) (sq_nonneg (f i-Y i))]
  rw [←mul_expect,expect_add_distrib,hx,hy] at h
  linarith only [h]

def off (x : ZMod b) : ℝ := if IsUnit x then 0 else 1

lemma off_nn (x : ZMod b) : 0 ≤ off x := by unfold off;split <;> norm_num

end
end Linnik2.Locust

end

/- LocustProjection -/
section
namespace Linnik2.Locust
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}

structure Coherent where
  val : ∀ q : ℕ, [NeZero q] → ZMod q → ℝ
  map : ∀ {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n), Lands h (val n) (val m)

namespace Coherent
variable (A : Coherent)

def drop (hb : b ∣ Q) (x : ZMod Q) := A.val Q x - A.val b (down hb x)

lemma zero (hb : b ∣ Q) : Lands hb (A.drop hb) 0 := by
  have h := (A.map hb).sub (Lands.project hb (A.val b))
  simp only [sub_self] at h
  exact h

lemma project_down (hb : b ∣ Q) (hr : b*r ∣ Q) :
    Lands hr (A.drop hb) (A.drop (left b r)) := by
  have hv := Lands.project hr (lift (left b r) (A.val b))
  simp only [lift,chain] at hv
  exact (A.map hr).sub hv

def removed (b r : ℕ) [NeZero b] [NeZero r] :=
  𝔼 x, off (down (left b r) x) * A.drop (left b r) x ^ 2

lemma removed_cross (hb : b ∣ Q) (hr : b*r ∣ Q) :
    (𝔼 x, off (down hb x) * lift hr (A.drop (left b r)) x * A.drop hb x) =
      A.removed b r :=
  pull hr hb _ _ (A.project_down hb hr)

lemma removed_self (hb : b ∣ Q) (hr : b*r ∣ Q) :
    (𝔼 x, off (down hb x) * lift hr (A.drop (left b r)) x * lift hr (A.drop (left b r)) x) =
      A.removed b r :=
  undo hr hb _ _

lemma discarded (hb : b ∣ Q) (R : J → ℕ) [∀ j, NeZero (R j)]
    (hR : ∀ j, b * R j ∣ Q) (hc : ∀ j, b.Coprime (R j))
    (hp : Pairwise fun i j => (R i).Coprime (R j)) :
    (∑ j, A.removed b (R j)) ≤ 𝔼 x, off (down hb x) * A.drop hb x ^ 2 := by
  let X (j : J) := lift (hR j) (A.drop (left b (R j)))
  have h := extract (fun x => off (down hb x)) (A.drop hb) X (fun x => off_nn _)
    (fun j => (A.removed_cross hb (hR j)).trans (A.removed_self hb (hR j)).symm)
    (fun i j hij => separate (hR i) (hR j) hb (hc j) (hp hij) _ _ off (A.zero _))
  simpa only [X,A.removed_self hb] using h

end Coherent

end
end Linnik2.Locust

end

/- LocustUnits -/
section
namespace Linnik2.Locust
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}

lemma shrink (hd : d ∣ Q) (hb : b ∣ d) (x : ZMod Q) :
    white (down hd x) ≤ Kiln.cost d * (1-off (down (hb.trans hd) x)) := by
  rw [←chain hd hb,white]
  by_cases h : IsUnit (down hd x)
  · simp only [h,off,IsUnit.map (down hb) h,ite_true,sub_zero,mul_one,le_refl]
  rw [ite_eq_right h]
  unfold off Kiln.cost
  split <;> simp only [sub_self,sub_zero,mul_one,mul_zero] <;> positivity

lemma discard (hd : d ∣ Q) (hb : b ∣ d) (F : ZMod Q → ℝ) :
    (𝔼 x, baseWeight d (down hd x) * F x^2) ≤ Kiln.cost d *
      ((𝔼 x, F x^2) - (𝔼 x, off (down (hb.trans hd) x)*F x^2)) := by
  rw [←expect_sub_distrib,mul_expect]
  refine expect_le_expect fun x _ => ?_
  change white _ * F x^2 ≤ _
  exact (mul_le_mul_of_nonneg_right (shrink hd hb x) (sq_nonneg _)).trans_eq (by ring)

namespace Coherent
variable (A : Coherent)

def residual (hb : b ∣ Q) := 𝔼 x, A.drop hb x ^ 2

theorem restrict (hd : d ∣ Q) (hb : b ∣ d) (R : J → ℕ) [∀ j, NeZero (R j)]
    (hR : ∀ j, b * R j ∣ Q) (hc : ∀ j, b.Coprime (R j))
    (hp : Pairwise fun i j => (R i).Coprime (R j)) :
    (𝔼 x, baseWeight d (down hd x) * A.drop (hb.trans hd) x^2) ≤
    Kiln.cost d * (A.residual (hb.trans hd) - ∑ j, A.removed b (R j)) := by
  refine (discard hd hb (A.drop _)).trans ?_
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (A.discarded _ R hR hc hp) _)
    (by unfold Kiln.cost;positivity)

end Coherent

end
end Linnik2.Locust

end

/- LocustWindow -/
section
namespace Linnik2.Locust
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

def wideWindow (x : ZMod Q) : Point n :=
  fun i j k l => if disp (Q:=3) i j k l = 1 then 3*baseWeight Q (x+disp i j k l) else 0

lemma same (a : (ZMod Q)ˣ) : wideWindow (n:=n) a.val = window a := rfl

omit [NeZero Q] [NeZero d] in
lemma down_disp (hd : d ∣ Q) (i j k l : Fin n) :
    down hd (disp i j k l) = disp i j k l := by
  simp only [disp,spark,map_add,map_sub,map_pow,map_ofNat]

lemma lands_window (hd : d ∣ Q) (i j k l : Fin n) :
    Lands hd (fun x => wideWindow x i j k l) (fun y => wideWindow y i j k l) := by
  have h := (weighted hd).shift (disp i j k l)
  rw [down_disp] at h
  unfold wideWindow
  by_cases hc : disp (Q:=3) i j k l = 1
  · simp only [hc,ite_true]
    exact h.mul 3
  simp only [ite_eq_right hc]
  exact Lands.project hd (fun _ => 0)

def read (A : Point n) : Coherent where
  val _ _ x := Redwood.cost (wideWindow x) A
  map h := by
    unfold Redwood.cost Cinnamon.avg4
    apply averaged
    intro i
    apply averaged
    intro j
    apply averaged
    intro k
    apply averaged
    intro l
    exact (lands_window h i j k l).mul (A i j k l)

lemma over_a (h : b ∣ d) (A : Point n) (a : (ZMod d)ˣ) :
    (read A).drop h a.val = Redwood.cost (window a) A -
      Redwood.cost (window (ZMod.unitsMap h a)) A := rfl

end
end Linnik2.Locust

end

/- LocustJoin -/
section
namespace Linnik2.Locust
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

lemma joint_window (hd : d ∣ Q) (hr : r ∣ Q)
    (hc : d.Coprime r) (he : Q = d*r) (x : ZMod Q) (i j k l : Fin n) :
    wideWindow x i j k l = wideWindow (down hd x) i j k l *
      baseWeight r (down hr x + disp i j k l) := by
  subst Q
  have h := WheelCRT.baseWeight_mul hc (x + disp i j k l)
  change baseWeight _ _ = baseWeight d (down hd (x+disp i j k l)) *
    baseWeight r (down hr (x+disp i j k l)) at h
  rw [map_add,map_add,down_disp,down_disp] at h
  simp only [wideWindow,h]
  split <;> ring

def unpack (hc : d.Coprime (modulus w)) (a : ZMod d) (u : Juniper.Keys w) :=
  join hc a ((Redwood.split w).symm u)

lemma unpack_window (hc : d.Coprime (modulus w)) (a : ZMod d) (u : Juniper.Keys w)
    (i j k l : Fin n) :
    wideWindow (unpack w hc a u) i j k l =
      wideWindow a i j k l * full w (Redwood.drift w n i j k l) u := by
  rw [joint_window (left d (modulus w)) (right d (modulus w)) hc rfl,unpack,
    (joined _ _ _).1,(joined _ _ _).2,add_comm _ (disp i j k l),Redwood.split_weight,map_add]
  simp only [RingEquiv.apply_symm_apply,Pi.add_apply,Redwood.full,Redwood.drift]

omit [NeZero b] in
lemma old_point (hb : b ∣ d) (hc : d.Coprime (modulus w)) (a : ZMod d)
    (u : Juniper.Keys w) :
    down (hb.trans (left d (modulus w))) (unpack w hc a u) = down hb a := by
  rw [←chain (left d (modulus w)) hb,unpack,(joined _ _ _).1]

end
end Linnik2.Locust

end

/- LocustTransfer -/
section
namespace Linnik2.Locust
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

lemma project_mul (f : Keys w → ℝ) (c : ℝ) (t : w.Space) :
    project w (fun x => c*f x) t = c * project w f t := by
  simp only [project,mul_expect]

lemma project_avg (f : I → Keys w → ℝ) (t : w.Space) :
    project w (fun x => 𝔼 i, f i x) t = 𝔼 i, project w (f i) t := by
  simp only [project]
  rw [expect_comm]

lemma subtract (f : Keys w → ℝ) (c : ℝ) (t : w.Space) :
    project w (fun x => f x-c) t = project w f t - c := by
  simp only [project,expect_sub_distrib,expect_const univ_nonempty]

lemma project_cost (F : Keys w → Point n) (A : Point n) (t : w.Space) :
    project w (fun x => Redwood.cost (F x) A) t =
      Redwood.cost (fun i j k l => project w (fun x => F x i j k l) t) A := by
  simp only [Redwood.cost,Cinnamon.avg4]
  rw [project_avg w (fun i x => 𝔼 j, 𝔼 k, 𝔼 l, A i j k l * F x i j k l)]
  refine expect_congr rfl fun i _ => ?_
  rw [project_avg w (fun j x => 𝔼 k, 𝔼 l, A i j k l * F x i j k l)]
  refine expect_congr rfl fun j _ => ?_
  rw [project_avg w (fun k x => 𝔼 l, A i j k l * F x i j k l)]
  refine expect_congr rfl fun k _ => ?_
  rw [project_avg w (fun l x => A i j k l * F x i j k l)]
  exact expect_congr rfl fun l _ => project_mul ..

lemma pointwise (hc : d.Coprime (modulus w)) (a : (ZMod d)ˣ) (t : w.Space) :
    newWindow w n a t = fun i j k l =>
      project w (fun x => wideWindow (unpack w hc a.val x) i j k l) t := by
  funext i j k l
  simp only [unpack_window, project_mul, same]
  rfl

end
end Linnik2.Locust

end

/- LocustCompare -/
section
namespace Linnik2.Locust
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

lemma average_mix (hc : d.Coprime (modulus w)) (F : ZMod (d*modulus w) → ℝ) :
    (𝔼 a : (ZMod d)ˣ, 𝔼 x, F (unpack w hc a.val x)) =
      𝔼 z, baseWeight d (down (left d (modulus w)) z)*F z := by
  rw [restrict_units (fun x => 𝔼 u, F (unpack w hc x u))]
  let T (x : ZMod d) (y : ZMod (modulus w)) := white x * F (join hc x y)
  have hu := on_product (Q:=d*modulus w) (left d (modulus w)) (right d (modulus w)) hc T
  refine Eq.trans ?_ (hu.symm.trans ?_)
  · refine expect_congr rfl fun x _ => ?_
    rw [mul_expect]
    exact (Fintype.expect_equiv (Redwood.split w).toEquiv _ _ fun y => by
      simp only [T,unpack]
      change white x * F (join hc x y) =
        white x * F (join hc x ((Redwood.split w).symm ((Redwood.split w) y)))
      rw [RingEquiv.symm_apply_apply]).symm
  refine expect_congr rfl fun x _ => ?_
  unfold T
  rw [←recover (dvd_refl _) hc]
  rw [show down (dvd_refl (d*modulus w)) x = x from by
    rw [←ZMod.natCast_zmod_val x,map_natCast] ]
  rfl

def bill (hb : b ∣ d) (A : Point n) (a : (ZMod d)ˣ) (t : w.Space) :=
  Redwood.cost (newWindow w n a t) A - Redwood.cost (window (ZMod.unitsMap hb a)) A

lemma project_drop (hc : d.Coprime (modulus w)) (hb : b ∣ d)
    (A : Point n) (a : (ZMod d)ˣ) (t : w.Space) :
    project w (fun x => (read A).drop (hb.trans (left d (modulus w))) (unpack w hc a.val x)) t =
      bill w hb A a t := by
  unfold Coherent.drop
  simp only [old_point w hb hc a.val,read]
  rw [subtract w (fun x => Redwood.cost (wideWindow (unpack w hc a.val x)) A),
    project_cost w (fun x => wideWindow (unpack w hc a.val x)),bill,pointwise w hc]
  rfl

end
end Linnik2.Locust

end

/- LocustSavings -/
section
namespace Linnik2.Locust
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

lemma reduces (hc : d.Coprime (modulus w)) (hb : b ∣ d) (A : Point n) :
    (𝔼 a, 𝔼 t, bill w hb A a t^2) ≤
      𝔼 z, baseWeight d (down (left d (modulus w)) z) *
        (read A).drop (hb.trans (left d (modulus w))) z^2 := by
  rw [←average_mix w hc (fun z => (read A).drop (hb.trans (left d (modulus w))) z^2)]
  refine expect_le_expect fun a _ => ?_
  simp_rw [←project_drop w hc hb A a]
  exact Redwood.contraction ..

theorem reduction (hd : d ∣ Q) (hb : b ∣ d) (hs : Squarefree Q)
    (R : J → ℕ) [∀ j, NeZero (R j)]
    (hR : ∀ j, b * R j ∣ d) (hc : ∀ j, b.Coprime (R j))
    (hp : Pairwise fun i j => (R i).Coprime (R j)) (A : Point n) :
    (𝔼 a, 𝔼 t, bill (Redwood.extras Q d) hb A a t^2) ≤
      Kiln.cost d * ((read A).residual (hb.trans hd) - ∑ j, (read A).removed b (R j)) := by
  suffices ∀ (v : Plot), Q = d*modulus v →
      (𝔼 a, 𝔼 t, bill v hb A a t^2) ≤
        Kiln.cost d * ((read A).residual (hb.trans hd) - ∑ j, (read A).removed b (R j)) from
      this _ (Redwood.extras_eq hd hs)
  intro v he
  subst Q
  exact (reduces v (Nat.coprime_of_squarefree_mul hs) hb A).trans
    ((read A).restrict hd hb R (fun i => (hR i).trans hd) hc hp)

end
end Linnik2.Locust

end

/- LocustStripe -/
section
namespace Linnik2.Locust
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

def flagged (A : Point n) : Point n := fun i j k l =>
  if disp (Q:=3) i j k l = 1 then A i j k l * 3 else 0

def band (Q : ℕ) [NeZero Q] (A : Point n) (r a : ℕ) :=
  𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, (A i j k l:ℂ) * slotChar r a (disp (Q:=Q) i j k l)

lemma read_eq (A : Point n) (x : ZMod Q) :
    (read A).val Q x =
    𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, flagged A i j k l * baseWeight Q (x+disp i j k l) := by
  simp only [read,Redwood.cost,Cinnamon.avg4,wideWindow,flagged,ite_mul,mul_ite,zero_mul,
    mul_zero,mul_assoc]

lemma band_point (A : Point n) (h : b ∣ Q) (x : ZMod Q) :
    (((read A).drop h x:ℝ):ℂ) =
      𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, (flagged A i j k l:ℂ) * (residual h (x+disp i j k l):ℂ) := by
  have he (i j k l : Fin n) : residual h (x+disp i j k l) =
      baseWeight Q (x+disp i j k l) - baseWeight b (down h x + disp i j k l) := by
    unfold Arcade.residual
    rw [map_add,down_disp]
  simp only [Coherent.drop,read_eq,he,Complex.ofReal_sub,Arcade.real_mean,Complex.ofReal_mul,
    mul_sub,expect_sub_distrib]

lemma residual_eq (h : b ∣ Q) (hs : Squarefree Q) (x : ZMod Q) :
    (residual h x : ℂ) = compose Q (Q.divisors \ b.divisors) (tone 0 0) x := by
  rw [Arcade.residual,Complex.ofReal_sub,crop_sub (Nat.divisors_subset_of_dvd (NeZero.ne Q) h),
    complete hs,crop_base h (hs.squarefree_of_dvd h)]

end
end Linnik2.Locust

end

/- LocustExpansion -/
section
namespace Linnik2.Locust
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

lemma band_rep (h : b ∣ Q) (hs : Squarefree Q) (A : Point n) (x : ZMod Q) :
    (((read A).drop h x:ℝ):ℂ) =
      compose Q (Q.divisors \ b.divisors) (band Q (flagged A)) x := by
  rw [band_point]
  have hd : Q.divisors \ b.divisors ⊆ Q.divisors := sdiff_subset
  simp only [residual_eq h hs,crop hd,mul_sum,expect_sum_comm]
  refine sum_congr rfl fun r hr => sum_congr rfl fun a _ => ?_
  simp only [Arcade.tone,pow_zero,mul_one,slotChar_add (Nat.dvd_of_mem_divisors (hd hr)),
    band,mul_expect,expect_mul]
  exact expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
    expect_congr rfl fun k _ => expect_congr rfl fun l _ => by ring

theorem exact_sum (h : b ∣ Q) (hs : Squarefree Q) (A : Point n) :
    (read A).residual h = ∑ r ∈ Q.divisors \ b.divisors, energy (band Q (flagged A)) r := by
  have he := exact_energy (S:=Q.divisors \ b.divisors) hs sdiff_subset (band Q (flagged A))
  simp only [←band_rep h hs,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  exact he

end
end Linnik2.Locust

end

/- LocustColor -/
section
namespace Linnik2.Locust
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

def root := ZMod.stdAddChar (1:ZMod 3)

lemma add_inverse (x : ZMod 3) :
    ZMod.stdAddChar (-x) = conj (ZMod.stdAddChar x) := AddChar.map_neg_eq_conj _ _

lemma cancel_color (x : ZMod 3) (hx : x ≠ 0) :
    1 + ZMod.stdAddChar x + conj (ZMod.stdAddChar x) = 0 := by
  have hh : ZMod.stdAddChar x ≠ 1 := fun h => hx <| ZMod.injective_stdAddChar
    (h.trans (AddChar.map_zero_eq_one _).symm)
  have he : 1 + ZMod.stdAddChar x + conj (ZMod.stdAddChar x) =
      (1 + ZMod.stdAddChar x + conj (ZMod.stdAddChar x))*ZMod.stdAddChar x := by
    rw [←add_inverse,add_mul,add_mul,one_mul,←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul,
      neg_add_cancel,AddChar.map_zero_eq_one,show x+x = -x by fin_cases x <;> decide]
    ring
  exact (mul_eq_zero.mp (show (1+ZMod.stdAddChar x+conj (ZMod.stdAddChar x)) *
    (ZMod.stdAddChar x - 1) = 0 by rw [mul_sub,mul_one,←he,sub_self])).resolve_right
    (sub_ne_zero.mpr hh)

lemma root_pair : root + conj root = -1 := by
  have h := cancel_color 1 one_ne_zero
  unfold root
  linear_combination h

lemma root_unit : root * conj root = 1 := by
  rw [root,←add_inverse,←AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]

lemma color_filter (x : ZMod 3) :
    (if x = 1 then (3:ℂ) else 0) =
      1 + conj root * ZMod.stdAddChar x + root * ZMod.stdAddChar ((2:ZMod 3)*x) := by
  rw [two_mul,show x+x = -x by fin_cases x <;> decide,add_inverse]
  have h : conj root * ZMod.stdAddChar x = ZMod.stdAddChar (x-1) := by
    rw [root,←add_inverse,mul_comm,←AddChar.map_add_eq_mul,sub_eq_add_neg]
  rw [show root * conj (ZMod.stdAddChar x) = conj (ZMod.stdAddChar (x-1)) by
    rw [←h,map_mul,starRingEnd_self_apply],h]
  by_cases he : x = 1
  · simp [he]
    norm_num
  rw [ite_eq_right he,cancel_color _ (sub_ne_zero.mpr he)]

end
end Linnik2.Locust

end

/- LocustBand -/
section
namespace Linnik2.Locust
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
omit [NeZero r] in
lemma flag_point (hr : r ∣ Q) (a : ℕ) (A : Point n) (i j k l : Fin n) :
    (flagged A i j k l:ℂ) * slotChar r a (disp (Q:=Q) i j k l) =
      (A i j k l:ℂ) * slotChar r a (disp (Q:=3*Q) i j k l) +
      conj root * ((A i j k l:ℂ) * slotChar (3*r) (Butternut.lift r a 1) (disp (Q:=3*Q) i j k l)) +
      root * ((A i j k l:ℂ) * slotChar (3*r) (Butternut.lift r a 2) (disp (Q:=3*Q) i j k l)) := by
  have hg := Nat.mul_dvd_mul_left 3 hr
  have hv : (flagged A i j k l:ℂ) = (A i j k l:ℂ) *
      (if disp (Q:=3) i j k l = 1 then (3:ℂ) else 0) := by
    unfold flagged
    split <;> simp
  have hc := slot_cast (right 3 Q) hr a (disp (Q:=3*Q) i j k l)
  change slotChar r a (down (right 3 Q) (disp i j k l)) = _ at hc
  rw [down_disp] at hc
  have he (s : ℕ) : slotChar 3 s (disp (Q:=3*Q) i j k l) =
      ZMod.stdAddChar ((s:ZMod 3)*disp i j k l) := by
    rw [slotChar_std (left 3 Q),←down_disp (left 3 Q)]
  rw [hv,color_filter,hc,Butternut.split hg,Butternut.split hg,he,he,Nat.cast_one,
    one_mul,Nat.cast_ofNat]
  ring

omit [NeZero r] in
lemma flag_band (hr : r ∣ Q) (a : ℕ) (A : Point n) :
    band Q (flagged A) r a = band (3*Q) A r a +
      conj root * band (3*Q) A (3*r) (Butternut.lift r a 1) +
      root * band (3*Q) A (3*r) (Butternut.lift r a 2) := by
  simp only [band,flag_point hr,expect_add_distrib,mul_expect]

end
end Linnik2.Locust

end

/- LocustDelta -/
section
namespace Linnik2.Locust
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
lemma phase_delta (x y z : ℝ) :
    ‖(x:ℂ) + conj root * y + root * z‖ ^ 2 = Butternut.delta x y z := by
  apply Complex.ofReal_injective
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  simp only [Butternut.delta,map_add,map_mul,starRingEnd_self_apply,Complex.conj_ofReal,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow]
  have hs : root^2 + (conj root)^2 = -1 := by
    linear_combination (root + conj root - 1) * root_pair - 2 * root_unit
  linear_combination (x*y+x*z)*root_pair + (y^2+z^2)*root_unit + (y*z)*hs

end
end Linnik2.Locust

end

/- LocustProduct -/
section
namespace Linnik2.Locust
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
open Linden (letter)
abbrev Row (n : ℕ) := Fin n → ℝ
variable (p q f g : Row n)

def tensor : Point n := fun i j k l => p i * q j * f k * g l
def line (e : Fin n → ℂ) (p : Row n) := 𝔼 i, (p i:ℂ)*e i

omit [NeZero r] in
lemma at_tensor (hr : r ∣ Q) (a : ℕ) :
    band Q (tensor p q f g) r a = let e := letter n Q r a
      line e p * line e q * conj (line e f) * conj (line e g) := by
  have hn (x : ZMod Q) : slotChar r a (-x) = conj (slotChar r a x) := by
    let : NeZero r := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) hr⟩
    rw [slotChar_std hr,map_neg,mul_neg,AddChar.map_neg_eq_conj,slotChar_std hr]
  have hm (v : Fin n → ℂ) : conj (𝔼 i, v i) = 𝔼 i, conj (v i) := by
    simp only [expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]
  dsimp only
  rw [show line (letter n Q r a) p * line (letter n Q r a) q * conj (line (letter n Q r a) f) *
      conj (line (letter n Q r a) g) = conj (line (letter n Q r a) g) *
      conj (line (letter n Q r a) f) * line (letter n Q r a) q * line (letter n Q r a) p by ring]
  simp only [band,tensor,disp,sub_eq_add_neg,slotChar_add hr,hn,line,letter,Complex.ofReal_mul,
    hm,map_mul,Complex.conj_ofReal,expect_mul,mul_expect]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
    expect_congr rfl fun k _ => expect_congr rfl fun l _ => ?_
  ring

end
end Linnik2.Locust

end

/- LocustPolar -/
section
namespace Linnik2.Locust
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
def sym : Point n := fun i j k l =>
  (tensor p q f g i j k l + tensor f g p q i j k l + tensor p f q g i j k l +
   tensor q g p f i j k l + tensor p g q f i j k l + tensor q f p g i j k l)/6

def polar (u v w x : ℂ) := (dot u v*dot w x + dot u w*dot v x + dot u x*dot v w)/3

lemma dot_formula (x y : ℂ) : (dot x y:ℂ) = (conj x*y+x*conj y)/2 := by
  rw [dot,Complex.re_eq_add_conj,map_mul,starRingEnd_self_apply]

lemma polar_eq (x y z w : ℂ) :
    (x*y*conj z*conj w + z*w*conj x*conj y + x*z*conj y*conj w +
      y*w*conj x*conj z + x*w*conj y*conj z + y*z*conj x*conj w)/6 =
      (polar x y z w:ℂ) := by
  simp only [polar,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat,Complex.ofReal_mul,
    dot_formula]
  ring

end
end Linnik2.Locust

end

/- LocustSym -/
section
namespace Linnik2.Locust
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
omit [NeZero r] in
lemma at_sym (hr : r ∣ Q) (a : ℕ) :
    band Q (sym p q f g) r a = let e := letter n Q r a
      (polar (line e p) (line e q) (line e f) (line e g):ℂ) := by
  dsimp only
  rw [←polar_eq]
  have h (p q f g : Row n) := (at_tensor p q f g hr a).symm
  simp only [h,band,sym,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_add, add_mul,div_mul_eq_mul_div,expect_add_distrib,←expect_div]

lemma dot_comm (x y : ℂ) : dot x y = dot y x := by
  apply Complex.ofReal_injective
  rw [dot_formula,dot_formula]
  ring

lemma polar_one (z p : ℂ) : polar p z z z = single z p := by
  rw [polar,dot_comm p,Linden.dot_self,single]
  ring

lemma polar_two (z p q : ℂ) : polar p q z z = double z p q := by
  rw [polar,dot_comm p z,dot_comm q z,Linden.dot_self,double]
  ring

lemma polar_three (z p q r : ℂ) : polar p q r z = third z p q r := by
  rw [polar,dot_comm p z,dot_comm q z,dot_comm r z,third]
  ring

end
end Linnik2.Locust

end

/- LocustAtom -/
section
namespace Linnik2.Locust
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
def atom (i : Fin n) : Row n := fun j => (if j = i then (n:ℝ) else 0) - 1

lemma one_line (e : Fin n → ℂ) : line e 1 = 𝔼 i, e i := by
  simp [line]

lemma line_atom (e : Fin n → ℂ) (i : Fin n) : line e (atom i) = e i - 𝔼 j, e j := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt)
  have hh (j : Fin n) :
      Complex.ofReal (if j = i then (n:ℝ) else 0) * e j = if j = i then (n:ℂ)*e j else 0 := by
    split <;> simp
  simp only [line,atom,Complex.ofReal_sub,sub_mul,hh,Complex.ofReal_one,one_mul,expect_sub_distrib]
  congr 1
  simp [expect_eq_sum_div_card,hn]

def probe0 (n : ℕ) := sym (n:=n) 1 1 1 1
def probe1 (i : Fin n) := sym (atom i) 1 1 1
def probe2 (i j : Fin n) := sym (atom i) (atom j) 1 1
def probe3 (i j k : Fin n) := sym (atom i) (atom j) (atom k) 1

end
end Linnik2.Locust

end

/- LocustRate -/
section
namespace Linnik2.Locust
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
def weigh (F : Point n → ℝ) : ℝ :=
  352 * F (probe0 n) +
  2176 * (𝔼 i, F (probe1 i)) +
  4104 * (𝔼 i, 𝔼 j, F (probe2 i j)) +
  272 * (𝔼 i, 𝔼 j, 𝔼 k, F (probe3 i j k))

lemma polar_zero (z : ℂ) : polar z z z z = size z ^ 2 := by
  rw [polar_one,single,Linden.dot_self,pow_two]

omit [NeZero r] in
theorem weigh_rate (hw : Wide (3*Q) n) (hr : r ∣ Q) (a : ℕ) :
    weigh (n:=n) (fun A => ‖band Q (flagged A) r a‖^2) = Butternut.factor n (3*Q) r a := by
  have he := Nat.mul_dvd_mul_left 3 hr
  have hq := hr.trans (right 3 Q)
  have h := Butternut.at_lift hw he a
  have ee (p q f g : Row n) (s : ℕ) := at_sym p q f g he s
  have ez (p q f g : Row n) := at_sym p q f g hq a
  simp only [weigh,probe0,probe1,probe2,probe3,flag_band hr,ez,ee,one_line,
    line_atom,h.left.first,h.mid.first,h.right.first,polar_zero,Butternut.factor,Butternut.flow]
  simp only [polar_one]
  simp only [polar_two]
  simp only [polar_three,phase_delta]

end
end Linnik2.Locust

end

/- LocustLedger -/
section
namespace Linnik2.Locust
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
omit [NeZero n] in
lemma weigh_mono (h : ∀ A, U A ≤ V A) : weigh U ≤ weigh V := by
  unfold weigh
  gcongr <;> exact h _

omit [NeZero n] in
lemma weigh_sum {α : Type} (s : Finset α) (T : α → Point n → ℝ) :
    weigh (fun A => ∑ i ∈ s, T i A) = ∑ i ∈ s, weigh (T i) := by
  simp only [weigh,expect_sum_comm,mul_sum,sum_add_distrib]

omit [NeZero n] in
lemma weigh_mul (x : ℝ) (U : Point n → ℝ) :
    weigh (fun A => x*U A) = x*weigh U := by
  simp only [weigh,←mul_expect]
  ring

omit [NeZero n] in
lemma weigh_sub (U V : Point n → ℝ) :
    weigh (fun A => U A-V A) = weigh U-weigh V := by
  simp only [weigh,expect_sub_distrib]
  ring

omit [NeZero n] in
lemma weigh_avg {α : Type} [Fintype α] (T : α → Point n → ℝ) :
    weigh (fun A => 𝔼 i, T i A) = 𝔼 i, weigh (T i) := by
  simp only [expect_eq_sum_div_card,div_eq_inv_mul,weigh_mul,weigh_sum]

end
end Linnik2.Locust

end

/- LocustBalance -/
section
namespace Linnik2.Locust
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
omit [NeZero r] in
lemma weigh_energy (hw : Wide (3*Q) n) (hr : r ∣ Q) :
    weigh (n:=n) (fun A => energy (band Q (flagged A)) r) =
      Butternut.block n (3*Q) r := by
  unfold Arcade.energy Butternut.block
  simp only [div_eq_inv_mul,weigh_mul,weigh_sum,weigh_rate hw hr]

theorem weigh_residual (hw : Wide (3*Q) n) (hb : b ∣ Q) :
    weigh (n:=n) (fun A => (read A).residual hb) =
      ∑ r ∈ Q.divisors \ b.divisors, Butternut.block n (3*Q) r := by
  have hs := hw.sq.squarefree_of_dvd (right 3 Q)
  simp only [exact_sum hb hs,weigh_sum]
  exact sum_congr rfl fun _ hr => weigh_energy hw (Nat.dvd_of_mem_divisors (mem_sdiff.mp hr).1)

theorem row_bound (hw : Wide (3*Q) n) (hd : d ∣ Q) (hb : b ∣ d)
    (R : J → ℕ) [∀ j, NeZero (R j)]
    (hR : ∀ j, b * R j ∣ d) (hc : ∀ j, b.Coprime (R j))
    (hp : Pairwise fun i j => (R i).Coprime (R j)) :
    (𝔼 a, 𝔼 t, weigh (n:=n) (fun A => bill (Redwood.extras Q d) hb A a t^2)) ≤
    Kiln.cost d * ((∑ r ∈ Q.divisors \ b.divisors, Butternut.block n (3*Q) r) -
      ∑ j, weigh (n:=n) (fun A => (read A).removed b (R j))) := by
  have hs := hw.sq.squarefree_of_dvd (right 3 Q)
  have he := weigh_mono (n:=n) (reduction hd hb hs R hR hc hp)
  simpa only [weigh_mul,weigh_sub,weigh_avg,weigh_sum,weigh_residual hw] using he

end
end Linnik2.Locust

end

/- LocustAxis -/
section
namespace Linnik2.Locust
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
def axis1 : Row n →ₗ[ℝ] Point n where
  toFun v := sym v q f 1
  map_add' v w := by
    funext i j k l
    simp only [sym,tensor,Pi.add_apply,Pi.one_apply]
    ring
  map_smul' c v := by
    funext i j k l
    simp only [sym,tensor,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Pi.one_apply]
    ring

def axis2 : Row n →ₗ[ℝ] Point n where
  toFun v := sym p v f 1
  map_add' v w := by
    funext i j k l
    simp only [sym,tensor,Pi.add_apply,Pi.one_apply]
    ring
  map_smul' c v := by
    funext i j k l
    simp only [sym,tensor,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Pi.one_apply]
    ring

def axis3 : Row n →ₗ[ℝ] Point n where
  toFun v := sym p q v 1
  map_add' v w := by
    funext i j k l
    simp only [sym,tensor,Pi.add_apply,Pi.one_apply]
    ring
  map_smul' c v := by
    funext i j k l
    simp only [sym,tensor,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Pi.one_apply]
    ring

end
end Linnik2.Locust

end

/- LocustRinse -/
section
namespace Linnik2.Locust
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
def wash (i : Fin n) : Row n :=
  (40:ℝ)⁻¹ • ((27:ℝ) • atom i + (9:ℝ) • atom (σ.symm i) +
    (3:ℝ) • atom (σ.symm (σ.symm i)) + atom (σ.symm (σ.symm (σ.symm i))))

omit [NeZero n] in
lemma at_wash (L : Row n →ₗ[ℝ] ℝ) (i : Fin n) :
    L (wash σ i) = Tamarack.mask σ.symm (fun j => L (atom j)) i := by
  simp only [wash,map_smul,map_add,smul_eq_mul,Tamarack.mask,LinearMap.coe_mk,AddHom.coe_mk]
  ring

omit [NeZero n] in
lemma wash_sq (L : Row n →ₗ[ℝ] ℝ) :
    (𝔼 i, (L (wash σ i))^2) ≤ 𝔼 i, (L (atom i))^2 := by
  simp only [at_wash]
  refine le_trans ?_ (Tamarack.mask_gain σ (fun j => L (atom j)))
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (expect_nonneg fun _ _ => sq_nonneg _))

omit [NeZero n] in
lemma wash_norm (L : Row n →ₗ[ℝ] ℂ) :
    (𝔼 i, ‖L (wash σ i)‖^2) ≤ 𝔼 i, ‖L (atom i)‖^2 := by
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,←pow_two,expect_add_distrib]
  exact add_le_add (wash_sq σ (Complex.reCLM.toLinearMap.comp L))
    (wash_sq σ (Complex.imCLM.toLinearMap.comp L))

end
end Linnik2.Locust

end

/- LocustSoft -/
section
namespace Linnik2.Locust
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
def soft2 (i j : Fin n) := sym (wash σ i) (wash σ j) 1 1
def soft3 (i j k : Fin n) := sym (wash σ i) (wash σ j) (wash σ k) 1

omit [NeZero n] in
lemma first_wash (L : Point n →ₗ[ℝ] ℝ) (i : Fin n) :
    L (sym (wash σ i) q f 1) =
    Tamarack.mask σ.symm (fun j => L (sym (atom j) q f 1)) i :=
  at_wash σ (L.comp (axis1 q f)) i

omit [NeZero n] in
lemma second_wash (L : Point n →ₗ[ℝ] ℝ) (i : Fin n) :
    L (sym p (wash σ i) f 1) =
    Tamarack.mask σ.symm (fun j => L (sym p (atom j) f 1)) i :=
  at_wash σ (L.comp (axis2 p f)) i

omit [NeZero n] in
lemma third_wash (L : Point n →ₗ[ℝ] ℝ) (i : Fin n) :
    L (sym p q (wash σ i) 1) =
    Tamarack.mask σ.symm (fun j => L (sym p q (atom j) 1)) i :=
  at_wash σ (L.comp (axis3 p q)) i

omit [NeZero n] in
lemma soft_two (L : Point n →ₗ[ℝ] ℝ) (i j : Fin n) :
    L (soft2 σ i j) = Tamarack.pair σ (fun p => L (probe2 p.1 p.2)) (i,j) := by
  rw [soft2,first_wash]
  simp only [second_wash,Tamarack.pair,probe2]

omit [NeZero n] in
lemma soft_three (L : Point n →ₗ[ℝ] ℝ) (i j k : Fin n) :
    L (soft3 σ i j k) = Tamarack.triple σ (fun p => L (probe3 p.1.1 p.1.2 p.2)) ((i,j),k) := by
  rw [soft3,first_wash]
  simp only [second_wash]
  simp only [third_wash,Tamarack.triple,Tamarack.pair,probe3]

end
end Linnik2.Locust

end

/- LocustShort -/
section
namespace Linnik2.Locust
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
omit [NeZero n] in
lemma soft_two_part (L : Point n →ₗ[ℝ] ℂ) :
    (𝔼 i, 𝔼 j, ‖L (sym (wash σ i) (wash σ j) f 1)‖^2) ≤
      𝔼 i, 𝔼 j, ‖L (sym (atom i) (atom j) f 1)‖^2 := by
  refine le_trans (b:=𝔼 i, 𝔼 j, ‖L (sym (wash σ i) (atom j) f 1)‖^2)
    (expect_le_expect fun i _ => wash_norm σ (L.comp (axis2 (wash σ i) f))) ?_
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  exact expect_le_expect fun j _ => wash_norm σ (L.comp (axis1 (atom j) f))

omit [NeZero n] in
lemma soft_three_part (L : Point n →ₗ[ℝ] ℂ) :
    (𝔼 i, 𝔼 j, 𝔼 k, ‖L (soft3 σ i j k)‖^2) ≤
      𝔼 i, 𝔼 j, 𝔼 k, ‖L (probe3 i j k)‖^2 := by
  refine le_trans (b:=𝔼 i, 𝔼 j, 𝔼 k, ‖L (sym (wash σ i) (wash σ j) (atom k) 1)‖^2)
    (expect_le_expect fun i _ => expect_le_expect fun j _ =>
      wash_norm σ (L.comp (axis3 (wash σ i) (wash σ j)))) ?_
  have turn (v : Fin n → Fin n → Fin n → ℝ) :
      (𝔼 i, 𝔼 j, 𝔼 k, v i j k) = 𝔼 k, 𝔼 i, 𝔼 j, v i j k := by
    conv_lhs => arg 2; ext; rw [expect_comm]
    rw [expect_comm]
  rw [turn]
  conv_rhs => rw [turn]
  exact expect_le_expect fun k _ => soft_two_part (atom k) σ L

end
end Linnik2.Locust

end

/- LocustMix -/
section
namespace Linnik2.Locust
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
def scaled (F : Point n → ℝ) : ℝ :=
  352 * F (probe0 n) +
  2176 * (𝔼 i, F (probe1 i)) +
  1296 * (𝔼 i, 𝔼 j, F (probe2 i j)) +
  80 * (𝔼 i, 𝔼 j, 𝔼 k, F (probe3 i j k)) +
  2808 * (𝔼 i, 𝔼 j, F (soft2 σ i j)) +
  192 * (𝔼 i, 𝔼 j, 𝔼 k, F (soft3 σ i j k))

omit [NeZero n] in
lemma scale_mono (h : ∀ A, U A ≤ V A) : scaled σ U ≤ scaled σ V := by
  unfold scaled
  gcongr <;> exact h _

omit [NeZero n] in
lemma scale_sum {α : Type} (s : Finset α) (T : α → Point n → ℝ) :
    scaled σ (fun A => ∑ i ∈ s, T i A) = ∑ i ∈ s, scaled σ (T i) := by
  simp only [scaled,expect_sum_comm,mul_sum,sum_add_distrib]

omit [NeZero n] in
lemma scale_mul (x : ℝ) (U : Point n → ℝ) :
    scaled σ (fun A => x*U A) = x*scaled σ U := by
  simp only [scaled,←mul_expect]
  ring

omit [NeZero n] in
lemma scale_sub (U V : Point n → ℝ) :
    scaled σ (fun A => U A-V A) = scaled σ U-scaled σ V := by
  simp only [scaled,expect_sub_distrib]
  ring

omit [NeZero n] in
lemma scale_avg {α : Type} [Fintype α] (T : α → Point n → ℝ) :
    scaled σ (fun A => 𝔼 i, T i A) = 𝔼 i, scaled σ (T i) := by
  simp only [expect_eq_sum_div_card,div_eq_inv_mul,scale_mul,scale_sum]

omit [NeZero n] in
lemma scaled_le (L : Point n →ₗ[ℝ] ℂ) :
    scaled σ (fun A => ‖L A‖^2) ≤ weigh (fun A => ‖L A‖^2) := by
  have e : (𝔼 i, 𝔼 j, ‖L (soft2 σ i j)‖^2) ≤ 𝔼 i, 𝔼 j, ‖L (probe2 i j)‖^2 :=
    soft_two_part 1 σ L
  unfold scaled weigh
  linarith only [e,soft_three_part σ L]

end
end Linnik2.Locust

end

/- LocustFrequency -/
section
namespace Linnik2.Locust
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
def channel (Q n : ℕ) [NeZero Q] (r a : ℕ) : Point n →ₗ[ℝ] ℂ where
  toFun A := band Q (flagged A) r a
  map_add' A B := by
    have he (i j k l : Fin n) : flagged (A+B) i j k l =
        flagged A i j k l + flagged B i j k l := by
      unfold flagged
      split <;> simp [add_mul]
    simp only [band,he,Complex.ofReal_add,add_mul,expect_add_distrib]
  map_smul' x A := by
    have he (i j k l : Fin n) : flagged (x • A) i j k l =
        x*flagged A i j k l := by
      unfold flagged
      split <;> simp [mul_assoc]
    simp only [band,he,Complex.ofReal_mul,Complex.real_smul,RingHom.id_apply,mul_assoc,
      ←mul_expect]

def piece (Q : ℕ) [NeZero Q] (r : ℕ) :=
  scaled σ (fun A => Arcade.energy (band Q (flagged A)) r)

omit [NeZero r] in
lemma piece_le (hw : Wide (3*Q) n) (hr : r ∣ Q) :
    piece σ Q r ≤ Butternut.block n (3*Q) r := by
  rw [piece,←weigh_energy hw hr]
  simp only [Arcade.energy,div_eq_inv_mul,scale_mul,scale_sum,weigh_mul,weigh_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => scaled_le σ (channel Q n r a))
    (by positivity)

end
end Linnik2.Locust

end

/- LocustSplitCost -/
section
namespace Linnik2.Locust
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

omit [NeZero n] in
lemma scale_residual (hw : Wide (3*Q) n) (hb : b ∣ Q) :
    scaled σ (fun A => (read A).residual hb) =
      ∑ r ∈ Q.divisors \ b.divisors, piece σ Q r := by
  have hs := hw.sq.squarefree_of_dvd (right 3 Q)
  simp only [exact_sum hb hs,scale_sum,piece]

omit [NeZero n] in
theorem smooth_bound (hw : Wide (3*Q) n) (hd : d ∣ Q) (hb : b ∣ d)
    (R : J → ℕ) [∀ j, NeZero (R j)]
    (hR : ∀ j, b * R j ∣ d) (hc : ∀ j, b.Coprime (R j))
    (hp : Pairwise fun i j => (R i).Coprime (R j)) :
    (𝔼 a, 𝔼 t, scaled σ (fun A => bill (Redwood.extras Q d) hb A a t^2)) ≤
    Kiln.cost d * ((∑ r ∈ Q.divisors \ b.divisors, piece σ Q r) -
      ∑ j, scaled σ (fun A => (read A).removed b (R j))) := by
  have hs := hw.sq.squarefree_of_dvd (right 3 Q)
  have he := scale_mono σ (reduction hd hb hs R hR hc hp)
  simpa only [scale_mul,scale_sub,scale_avg,scale_sum,scale_residual σ hw] using he

theorem tail_cap (hw : Wide (3*Q) n) (hd : ∀ r ∈ S, r ∣ Q) (hl : ∀ r ∈ S, 16384 ≤ r) :
    Kiln.cost core * Caper.gain^2 / 512 * (∑ r ∈ S, piece σ Q r) ≤ 0.01217307 := by
  have hh := Nat.coprime_of_squarefree_mul hw.sq
  have ha := Butternut.limit hw (S:=S) (fun r hr => Nat.mul_dvd_mul_left 3 (hd r hr))
    (fun r hr => hh.of_dvd_right (hd r hr)) hl
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=S) fun r hr => piece_le σ hw (hd r hr)) ?_) ha
  unfold Kiln.cost
  positivity

end
end Linnik2.Locust

end

/- MerantiBase -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]

lemma radix_eq (w : ℕ) : radix w = 2^w := by
  change (1:ℕ) <<< w = _
  rw [Nat.shiftLeft_eq,one_mul]
lemma ceiling_eq (k : ℕ) : ceiling k = 2^k-1 := by
  simp only [ceiling,radix_eq,Nat.sub_eq]

lemma ceiling_add (k : ℕ) : ceiling k + 1 = 2^k := by
  rw [ceiling_eq,Nat.sub_add_cancel (Nat.one_le_two_pow)]

lemma small_cut (h : x ≤ m+m) : cut m x ≤ m := by
  unfold cut
  cases he : Nat.ble m x
  · have hh : ¬m ≤ x := fun hi => Bool.false_ne_true (he.symm.trans (Nat.ble_eq.mpr hi))
    exact le_of_not_ge hh
  · change x-m ≤ m
    omega

lemma cut_val (m x : ℕ) : (cut m x : ZMod m) = (x:ZMod m) := by
  unfold cut
  cases he : Nat.ble m x
  · rfl
  · change ((x-m:ℕ) : ZMod m) = _
    rw [Nat.cast_sub (Nat.ble_eq.mp he),ZMod.natCast_self,sub_zero]

lemma fold_eq (k x : ℕ) : foldAt k (ceiling k) x =
    cut (ceiling k) (x % 2^k+x/2^k) := by
  change cut (ceiling k) ((x &&& ceiling k) + (x >>> k)) = _
  rw [ceiling_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]

end
end Linnik2.Meranti

end

/- MerantiWrap -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
lemma window_unit (k : ℕ) : (2 : ZMod (ceiling k))^k = 1 := by
  rw [←Nat.cast_ofNat,←Nat.cast_pow,←ceiling_add,Nat.cast_add,ZMod.natCast_self,
    Nat.cast_one,zero_add]

lemma fold_small (hx : x ≤ ceiling k * ceiling k) :
    foldAt k (ceiling k) x ≤ ceiling k := by
  rw [fold_eq]
  have he := ceiling_add k
  apply small_cut
  have hp : 0 < 2^k := by positivity
  refine Nat.add_le_add (by have := Nat.mod_lt x hp; omega) ?_
  have hh : x / 2^k < ceiling k + 1 := by
    rw [Nat.div_lt_iff_lt_mul hp]
    exact hx.trans_lt <| Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  exact Nat.le_of_lt_succ hh

lemma fold_val (k x : ℕ) :
    (foldAt k (ceiling k) x : ZMod (ceiling k)) = (x:ZMod (ceiling k)) := by
  rw [fold_eq,cut_val,Nat.cast_add]
  have ht := congrArg (fun u : ℕ => (u:ZMod (ceiling k))) (Nat.mod_add_div x (2^k))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,window_unit,one_mul] at ht
  exact ht

lemma shelf_eq (w m : ℕ) : shelf w m + 1 = radix w ^ m := by
  rw [shelf,ceiling_add,pow_mul,radix_eq]

lemma rad_unit (w m : ℕ) : (radix w : ZMod (shelf w m)) ^ m = 1 := by
  rw [←Nat.cast_pow,←shelf_eq,Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add]

end
end Linnik2.Meranti

end

/- MerantiStore -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
def char (j t : ZMod m) := ZMod.stdAddChar (j*t)

lemma char_add (i j t : ZMod m) : char (i+j) t = char i t * char j t := by
  rw [char,add_mul,AddChar.map_add_eq_mul,char,char]

def digit (w : ℕ) (j : ZMod m) := (radix w:ZMod (shelf w m)) ^ j.val

omit [NeZero m] in
lemma digit_nat (w n : ℕ) :
    digit w (n : ZMod m) = (radix w:ZMod (shelf w m)) ^ n := by
  rw [digit,ZMod.val_natCast]
  conv_rhs => rw [←Nat.mod_add_div n m,pow_add,pow_mul,rad_unit,one_pow,mul_one]

lemma digit_add (i j : ZMod m) :
    digit w (i+j) = digit w i * digit w j := by
  rw [←ZMod.natCast_zmod_val i,←ZMod.natCast_zmod_val j,←Nat.cast_add,digit_nat,digit_nat,
    digit_nat,pow_add]

def pack (w : ℕ) (u : I → ZMod m) (c : I → ℤ) := ∑ i, (c i : ZMod (shelf w m))*digit w (u i)
def tune (u : I → ZMod m) (c : I → ℤ) (t : ZMod m) := ∑ i, (c i : ℂ)*char (u i) t
def weight (c : I → ℤ) := ∑ i, (c i).natAbs

structure Stores (w : ℕ) (x a : ℕ) (F : ZMod m → ℂ) : Prop where
  small : x ≤ shelf w m
  series : ∃ (ι : Type) (_ : Fintype ι) (u : ι → ZMod m) (c : ι → ℤ),
    weight c ≤ a ∧ (x:ZMod (shelf w m)) = pack w u c ∧ F = tune u c

end
end Linnik2.Meranti

end

/- MerantiAdd -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}

lemma Stores.raise (h : Stores w x a F) (hab : a ≤ b) : Stores w x b F := by
  obtain ⟨hs,ι,hi,u,c,hc,hp,ht⟩ := h
  exact ⟨hs,ι,hi,u,c,hc.trans hab,hp,ht⟩

lemma Stores.add (h : Stores w x a F) (h' : Stores w y b G) :
    Stores w (plus (shelf w m) x y) (a+b) (fun t => F t+G t) := by
  refine ⟨small_cut (Nat.add_le_add h.small h'.small),?_⟩
  obtain ⟨ι,hi,u,c,hc,hp,rfl⟩ := h.series
  obtain ⟨κ,hj,v,d,hd,hq,rfl⟩ := h'.series
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim u v,Sum.elim c d,?_,?_,?_⟩
  · simpa only [weight,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using
      Nat.add_le_add hc hd
  · change (cut (shelf w m) (x+y) : ZMod (shelf w m)) = _
    rw [cut_val,Nat.cast_add,hp,hq]
    simp only [pack,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  · funext t
    simp only [tune,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

lemma Stores.neg (h : Stores w x a F) :
    Stores w (opp (shelf w m) x) a (fun t => -F t) := by
  refine ⟨Nat.sub_le _ _,?_⟩
  obtain ⟨ι,hi,u,c,hc,hp,rfl⟩ := h.series
  refine ⟨ι,hi,u,fun i => -c i,?_,?_,?_⟩
  · simpa only [weight,Int.natAbs_neg] using hc
  · change ((shelf w m - x:ℕ) : ZMod (shelf w m)) = _
    rw [Nat.cast_sub h.small,ZMod.natCast_self,zero_sub,hp]
    simp only [pack,Int.cast_neg,neg_mul,sum_neg_distrib]
  · funext t
    simp only [tune,Int.cast_neg,neg_mul,sum_neg_distrib]

lemma Stores.sub (h : Stores w x a F) (h' : Stores w y b G) :
    Stores w (minus (shelf w m) x y) (a+b) (fun t => F t-G t) := by
  simp only [sub_eq_add_neg]
  exact h.add h'.neg

end
end Linnik2.Meranti

end

/- MerantiMul -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
lemma Stores.mul (h : Stores w x a F) (h' : Stores w y b G) :
    Stores w (cross (w*m) (shelf w m) x y) (a*b) (fun t => F t*G t) := by
  refine ⟨fold_small (Nat.mul_le_mul h.small h'.small),?_⟩
  obtain ⟨ι,hi,u,c,hc,hp,rfl⟩ := h.series
  obtain ⟨κ,hj,v,d,hd,hq,rfl⟩ := h'.series
  refine ⟨κ × ι,inferInstance,fun i => u i.2+v i.1,fun i => c i.2*d i.1,?_,?_,?_⟩
  · simpa only [weight,Fintype.sum_prod_type,Int.natAbs_mul,mul_sum,sum_mul] using
      Nat.mul_le_mul hc hd
  · change (foldAt (w*m) (ceiling (w*m)) (x*y) : ZMod (ceiling (w*m))) = _
    rw [fold_val,Nat.cast_mul]
    change (x:ZMod (shelf w m))*y = _
    rw [hp,hq]
    simp only [pack,Fintype.sum_prod_type,Int.cast_mul,digit_add,mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  · funext t
    simp only [tune,Fintype.sum_prod_type,Int.cast_mul,char_add,mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

lemma constant (hx : x ≤ shelf w m) :
    Stores (m:=m) w x x (fun _ => (x:ℂ)) := by
  refine ⟨hx,Unit,inferInstance,fun _ => 0,fun _ => x,?_,?_,?_⟩
  · simp [weight]
  · simp [pack,digit]
  · funext i
    simp [tune,char]

lemma empty (w m : ℕ) [NeZero m] : Stores (m:=m) w 0 0 (fun _ => (0:ℂ)) := by
  simpa only [Nat.cast_zero] using constant (w:=w) (m:=m) (Nat.zero_le _)

end
end Linnik2.Meranti

end

/- MerantiRoot -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}

lemma radix_pos (w : ℕ) : 0 < radix w := by rw [radix_eq]; positivity

lemma bead_eq (w a : ℕ) : bead w a = radix w ^ a := by
  change radix (w*a) = _
  rw [radix_eq,radix_eq,pow_mul]

lemma unit_bead (hw : 0 < w) (ha : a < m) :
    Stores (m:=m) w (bead w a) 1 (char a) := by
  constructor
  · have hh : bead w a < radix w ^ m := by
      rw [bead_eq,radix_eq]
      exact Nat.pow_lt_pow_right (Nat.one_lt_two_pow hw.ne') ha
    rw [←shelf_eq] at hh
    omega
  · refine ⟨Unit,inferInstance,fun _ => a,fun _ => 1,?_,?_,?_⟩
    · simp [weight]
    · simp [pack,digit_nat,bead_eq]
    · funext i
      simp [tune]

omit [NeZero m] in
lemma center_eq {u v : ℤ} (h : (u:ZMod m) = (v:ZMod m)) (hv : 2*|v| < (m:ℤ)) :
    center m u = v := by
  have he := (ZMod.intCast_eq_intCast_iff' (u+(m:ℤ)/2) (v+(m:ℤ)/2) m).mp
    (by rw [Int.cast_add,h,Int.cast_add])
  have h₁ := le_abs_self v
  have h₂ := neg_le_abs v
  rw [center,he,Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]

end
end Linnik2.Meranti

end

/- MerantiRaw -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
def raw (w : ℕ) := ∑ i, d i * ((radix w:ℤ) ^ (u i).val)

def low := ∑ i, if u i = 0 then d i else 0

omit [NeZero m] in
lemma raw_cast (w : ℕ) : (raw u d w : ZMod (shelf w m)) = pack w u d := by
  simp only [raw,pack,digit,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

lemma raw_bound (w : ℕ) :
    |raw u d w| ≤ (weight d:ℤ) * ((radix w:ℤ) ^ (m-1)) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [weight,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,Int.natCast_natAbs,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (radix w:ℤ))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast radix_pos w)
    (Nat.le_sub_one_of_lt (u i).val_lt)) (abs_nonneg _)

omit [NeZero m] in
lemma low_bound : |low u d| ≤ (weight d:ℤ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [weight,Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  split <;> simp

lemma raw_low (w : ℕ) : (raw u d w:ZMod (radix w)) = (low u d:ZMod (radix w)) := by
  simp only [raw,low,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,ZMod.natCast_self]
  refine sum_congr rfl fun i _ => ?_
  split
  · rename_i h
    rw [h,ZMod.val_zero,pow_zero,mul_one]
  · rename_i h
    rw [zero_pow (fun hz => h <| by rw [←ZMod.natCast_zmod_val (u i),hz,Nat.cast_zero]),mul_zero,Int.cast_zero]

end
end Linnik2.Meranti

end

/- MerantiRead -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)

lemma safe (h : 2*a+2 ≤ radix w) :
    2*(a*(radix w)^(m-1)) < shelf w m := by
  have hm := NeZero.pos m
  have hp : 0 < (radix w)^(m-1) := pow_pos (radix_pos _) _
  have he := Nat.mul_le_mul_right ((radix w)^(m-1)) h
  rw [add_mul,mul_assoc,←pow_succ',Nat.sub_add_cancel hm,←shelf_eq w m] at he
  omega

lemma recover (hw : 2*weight d+2 ≤ radix w) (hx : (x:ZMod (shelf w m)) = pack w u d) :
    extract w m x = low u d := by
  have h₁ : center (shelf w m) (x:ℤ) = raw u d w := by
    refine center_eq (by rw [Int.cast_natCast,hx,raw_cast]) ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (raw_bound u d w) (by norm_num)) ?_
    exact_mod_cast safe (m:=m) hw
  rw [extract,h₁]
  refine center_eq (raw_low u d w) ?_
  have he := low_bound u d
  omega

lemma char_sum (j : ZMod m) :
    ∑ t, char j t = if j = 0 then (m:ℂ) else 0 := by
  split
  · rename_i h
    simp [h,char,ZMod.card]
  · rename_i h
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m h)

lemma tune_sum : ∑ t, tune u d t = (m:ℂ)*(low u d:ℂ) := by
  simp only [tune,low,Int.cast_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←mul_sum,char_sum]
  split <;> simp [mul_comm]

end
end Linnik2.Meranti

end

/- MerantiTrace -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
lemma Stores.sum (h : Stores w x a F) (hw : 2*a+2 ≤ radix w) :
    ∑ t, F t = (m:ℂ)*(extract w m x:ℂ) := by
  obtain ⟨ι,hi,u,c,hc,hp,rfl⟩ := h.series
  rw [tune_sum,recover u c (by omega) hp]

lemma Stores.mean (h : Stores w x a F) (hw : 2*a+2 ≤ radix w) :
    (𝔼 t, F t) = (extract w m x:ℂ) := by
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [expect_eq_sum_div_card,card_univ,ZMod.card,h.sum hw,mul_comm,mul_div_cancel_right₀ _ hm]

lemma Stores.real_sum {g : ZMod m → ℝ}
    (h : Stores w x a (fun t => (g t:ℂ))) (hw : 2*a+2 ≤ radix w) :
    ∑ t, g t = m*(extract w m x:ℝ) := by
  apply Complex.ofReal_injective
  simpa using h.sum hw

end
end Linnik2.Meranti

end

/- MerantiBar -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]

namespace Bar
instance : Neg (Bar w m) where
  neg p := ⟨opp (shelf w m) p.x,p.b⟩
def lamp (a : ℕ) : Bar w m := ⟨bead w (Nat.mod a m),1⟩
end Bar

def Holds (p : Bar w m) (F : ZMod m → ℂ) := Stores w p.x p.b F

variable {p q : Bar w m}
omit [NeZero w] in
lemma Holds.add (h : Holds p F) (h' : Holds q G) : Holds (p+q) (F+G) := Stores.add h h'

omit [NeZero w] in
lemma Holds.sub (h : Holds p F) (h' : Holds q G) : Holds (p-q) (F-G) := Stores.sub h h'

omit [NeZero w] in
lemma Holds.mul (h : Holds p F) (h' : Holds q G) : Holds (p*q) (F*G) := Stores.mul h h'

omit [NeZero w] in
lemma Holds.neg (h : Holds p F) : Holds (-p) (-F) := Stores.neg h

lemma holds_num (a : ℕ) :
    Holds (m:=m) (w:=w) (Bar.num a) (a:ZMod m → ℂ) := by
  have ht : 0 < shelf w m := by
    have hp : 1 < 2^(w*m) := Nat.one_lt_two_pow (Nat.mul_ne_zero (NeZero.ne w) (NeZero.ne m))
    rw [←ceiling_add] at hp
    exact Nat.lt_of_succ_lt_succ hp
  refine ⟨(Nat.mod_lt a ht).le,Unit,inferInstance,fun _ => 0,fun _ => a,?_,?_,?_⟩
  · simp [weight,Bar.num]
  · change ((a % shelf w m:ℕ):ZMod (shelf w m)) = _
    simp [pack,digit]
  · funext i
    simp [tune,char]

lemma holds_lamp (a : ℕ) : Holds (w:=w) (Bar.lamp a) (char (m:=m) a) := by
  change Stores w (bead w (a % m)) 1 (char (m:=m) a)
  simpa only [ZMod.natCast_mod] using unit_bead (m:=m) (NeZero.pos w) (Nat.mod_lt a (NeZero.pos m))

omit [NeZero w] in
lemma Holds.mean (h : Holds p F) (hc : p.valid) : (𝔼 t, F t) = (p.value:ℂ) :=
  Stores.mean h (Nat.ble_eq.mp hc)

end
end Linnik2.Meranti

end

/- MerantiOrbit -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
def walk (a : ZMod m) (n : ℕ) (t : ZMod m) :=
  ∑ i ∈ range n, char (2^(i+1)*a) t

def run : ℕ → ℕ → Bar w m
  | 0, _ => Bar.num 0
  | j+1, b => Bar.lamp (dub m b) + run j (dub m b)

omit [NeZero w] [NeZero m] in
lemma dub_eq (a : ℕ) : (dub m a:ZMod m) = 2*(a:ZMod m) := by
  change (( (a+a) % m : ℕ) : ZMod m) = _
  rw [ZMod.natCast_mod,Nat.cast_add,two_mul]

omit [NeZero w] in
lemma walk_step (a : ZMod m) (n : ℕ) :
    walk a (n+1) = char (2*a) + walk (2*a) n := by
  funext t
  rw [walk,Pi.add_apply,walk,sum_range_succ',add_comm]
  simp only [zero_add,pow_one,←mul_assoc,←pow_succ]

lemma holds_run (n a : ℕ) :
    Holds (w:=w) (run n a) (walk (m:=m) a n) := by
  induction n generalizing a with
  | zero =>
    rw [run,show walk (m:=m) a 0 = 0 by funext t; simp [walk] ]
    simpa only [Nat.cast_zero]
      using holds_num (w:=w) (m:=m) 0
  | succ n ih =>
    rw [run,walk_step,←dub_eq]
    exact (holds_lamp _).add (ih _)

end
end Linnik2.Meranti

end

/- MerantiPort -/
section
namespace Linnik2.Meranti
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}

structure Port (w m : ℕ) [NeZero m] where
  born : Bar w m
  tone : ZMod m → ℂ
  ok : Holds born tone

instance : Add (Port w m) := ⟨fun A B => ⟨A.born+B.born,A.tone+B.tone,A.ok.add B.ok⟩⟩
instance : Sub (Port w m) := ⟨fun A B => ⟨A.born-B.born,A.tone-B.tone,A.ok.sub B.ok⟩⟩
instance : Mul (Port w m) := ⟨fun A B => ⟨A.born*B.born,A.tone*B.tone,A.ok.mul B.ok⟩⟩
instance : Neg (Port w m) := ⟨fun A => ⟨-A.born,-A.tone,A.ok.neg⟩⟩
instance : NatCast (Port w m) := ⟨fun a => ⟨a,a,holds_num a⟩⟩

def packet (h a : ℕ) : Port w m := ⟨run h a,walk a h,holds_run h a⟩

variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]

end
end Linnik2.Meranti

end

/- MerantiMatrix -/
section
namespace Linnik2.Meranti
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

end
end Linnik2.Meranti

end

/- MerantiPair -/
section
namespace Linnik2.Meranti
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

def corr (m h a b : ℕ) : Bar w m :=
  common m h (run h) a b

def exactCorr (m h a b : ℕ) [NeZero m] (t : ZMod m) :=
  common m h (fun v => walk v h t) a b

end
end Linnik2.Meranti

end

/- MerantiRules -/
section
namespace Linnik2.Meranti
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
structure Law (f : α → β) : Prop where
  add : ∀ a b, f (a+b) = f a + f b
  sub : ∀ a b, f (a-b) = f a - f b
  mul : ∀ a b, f (a*b) = f a * f b
  num : ∀ a : ℕ, f a = (a:β)

def vec (f : α → β) (p : Vec α) : Vec β := (f p.1,f p.2)
def mat (f : α → β) (g : Mat α) : Mat β := (vec f g.1,vec f g.2)

namespace Law
variable {f : α → β} (h : Law f) (P Q : Vec α) (M : Mat α)
include h

lemma ip_eq : f (ip P Q) = ip (vec f P) (vec f Q) := by
  simp only [ip,vec,h.sub,h.mul]
lemma mv_eq : vec f (mv M P) = mv (mat f M) (vec f P) := by
  simp only [mv,vec,mat,h.ip_eq]
lemma vol_eq : f (volume M) = volume (mat f M) := by
  simp only [volume,mat,h.sub,h.ip_eq]
lemma swap_eq : mat f (swap M) = swap (mat f M) := by
  exact (congrArg (fun _ : Law f => mat f (swap M)) (rfl : h = h))
lemma quad_eq (a d e b : α) :
    f (quad a d e b P Q) = quad (f a) (f d) (f e) (f b) (vec f P) (vec f Q) := by
  simp only [quad,scale,h.add,h.mul,h.num,h.ip_eq]
lemma third_eq (a b : α) :
    f (third a b M P Q) = third (f a) (f b) (mat f M) (vec f P) (vec f Q) := by
  simp only [third,scale,h.add,h.mul,h.num,h.ip_eq,h.mv_eq,h.swap_eq]

end Law

end
end Linnik2.Meranti

end
