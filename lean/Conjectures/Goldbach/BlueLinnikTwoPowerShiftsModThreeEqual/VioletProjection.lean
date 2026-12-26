import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletPlanes
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletReduction
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger080
-- SPDX-License-Identifier: Apache-2.0

/- Ypiece -/
section
namespace Linnik2.Locust.Violet
lemma phase_delta (x y z : ℝ) :
    ‖(x:ℂ) + y + z‖ ^ 2 = Butternut.Violet.delta x y z := by
  rw [←Complex.ofReal_add,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  unfold Butternut.Violet.delta
  ring
end Linnik2.Locust.Violet
/- LocustRate -/
section
namespace Linnik2.Locust.Violet
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)
open scoped ComplexConjugate
variable {a : ℕ}
open Linden (letter dot size single double third)
variable (p q f g : Row n)
variable [NeZero n]
omit [NeZero r] in
theorem weigh_rate (hw : Wide (3*Q) n) (hr : r ∣ Q) (a : ℕ) :
    weigh (n:=n) (fun A => ‖band Q (flagged A) r a‖^2) = Butternut.Violet.factor n (3*Q) r a := by
  have he := Nat.mul_dvd_mul_left 3 hr
  have hq := hr.trans (right 3 Q)
  have h := Butternut.at_lift hw he a
  have ee (p q f g : Row n) (s : ℕ) := at_sym p q f g he s
  have ez (p q f g : Row n) := at_sym p q f g hq a
  simp only [weigh,probe0,probe1,probe2,probe3,flag_band hr,ez,ee,one_line,
    line_atom,h.left.first,h.mid.first,h.right.first,polar_zero,Butternut.Violet.factor,Butternut.Violet.flow]
  simp only [polar_one]
  simp only [polar_two]
  simp only [polar_three,phase_delta]

end
end Linnik2.Locust.Violet
end
/- LocustBalance -/
section
namespace Linnik2.Locust.Violet
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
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
      Butternut.Violet.block n (3*Q) r := by
  unfold Arcade.energy Butternut.Violet.block
  simp only [div_eq_inv_mul,weigh_mul,weigh_sum,weigh_rate hw hr]

end
end Linnik2.Locust.Violet
end
/- LocustFrequency -/
section
namespace Linnik2.Locust.Violet
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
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
    piece σ Q r ≤ Butternut.Violet.block n (3*Q) r := by
  rw [piece,←weigh_energy hw hr]
  simp only [Arcade.energy,div_eq_inv_mul,scale_mul,scale_sum,weigh_mul,weigh_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => scaled_le σ (channel Q n r a))
    (by positivity)

end
end Linnik2.Locust.Violet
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
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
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

end
end Linnik2.Locust.Violet
end
end

/- Yrun -/
section
/- MerantiTriple -/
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
def valueAt (f : ℕ → ℕ → α) (r : ℕ) :=
  ((f 3 3 + (f 3 (3+r) + f 3 (3+r))) +
   (f (3+r) (3+r) + (f (3+r) (3+2*r) + f (3+r) (3+2*r))) +
   (f (3+2*r) (3+2*r) + (f (3+2*r) 3 + f (3+2*r) 3))) -
   (f 3 3 + f 3 3 + f 3 3)

def target (r h : ℕ) [NeZero r] (t : ZMod (3*r)) :=
  valueAt (fun a b => exactCorr (3*r) h a b t) r

end
end Linnik2.Meranti.Violet
end
/- MerantiQuick -/
section
namespace Linnik2.Meranti.Violet
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable {v : ℕ} {R : Finset I} {i : I → ℕ}
variable [NeZero w] [NeZero m]
def quick (w r h : ℕ) : Bar w (3*r) := valueAt (fastCorr (3*r) h) r

lemma holds_quick [NeZero r] (h : ℕ) :
    Holds (quick w r h) (target r h) :=
  let a := fun x y => fast_corr (w:=w) (m:=3*r) h x y
  let b := fun x y => (a x x).add ((a x y).add (a x y))
  (((b 3 (3+r)).add (b (3+r) (3+2*r))).add (b (3+2*r) 3)).sub
    (((a 3 3).add (a 3 3)).add (a 3 3))

theorem quick_eq [NeZero r] (h : ℕ) (hv : (quick w r h).valid) :
    (𝔼 t, target r h t) = ((quick w r h).value:ℂ) :=
  (holds_quick h).mean hv


end
end Linnik2.Meranti.Violet
end
/- MerantiThread -/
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
def thread (w r h : ℕ) := valueAt (common (3*r) h (orderRun (w:=w) (m:=3*r) h)) r
omit [NeZero w] in
lemma version [NeZero r] (h : ℕ) :
    thread w r h = quick w r h := by
  have e : orderRun (w:=w) (m:=3*r) h = leanRun h := by
    funext a
    rw [orderRun,snap_eq,exactRun_eq]
  rw [thread,e]
  rfl

end
end Linnik2.Meranti.Violet
end
end

/- Ytrace -/
section
/- MerantiDuo -/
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
def Δ (n : ℕ) (e f g : Fin n → ℂ) :=
  (toll n e e + 2*toll n e f) + (toll n f f + 2*toll n f g) + (toll n g g + 2*toll n g e)

omit [NeZero n] in
lemma Δ_swap (e f g : Fin n → ℂ) : Δ n e f g = Δ n e g f := by
  unfold Δ
  rw [toll_swap e f,toll_swap f g,toll_swap g e]
  ring

omit [NeZero n] in
lemma Δ_same (e : Fin n → ℂ) : Δ n e e e = 9 * toll n e e := by unfold Δ; ring

lemma exact_target [NeZero r] (hc : (2:ZMod (3*r))^h = 1) (hd : h ∣ n) (t : ZMod (3*r)) :
    target r h t = (normal h:ℂ)*Complex.ofReal (Δ n (wave n 3 t)
      (wave n (3+(r:ZMod (3*r))) t) (wave n (3+2*(r:ZMod (3*r))) t) - 3*toll n (wave n 3 t) (wave n 3 t)) := by
  simp only [target,valueAt,exact_pair hc hd,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  unfold Δ
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]
  unfold metric toll meanAt
  ring

end
end Linnik2.Meranti.Violet
end
/- MerantiPriced -/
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
def rate (n Q : ℕ) [NeZero Q] (r a : ℕ) :=
  Δ n (letter n (3*Q) r a) (letter n (3*Q) (3*r) (Butternut.lift r a 1))
    (letter n (3*Q) (3*r) (Butternut.lift r a 2))

omit [NeZero n] in
lemma scaled_rate (hr : r ∣ Q) (a : ℕ) :
    scaled (finRotate n) (fun A => ‖band Q (Locust.Violet.flagged A) r a‖^2) = rate n Q r a := by
  have he := Nat.mul_dvd_mul_left 3 hr
  have hq := hr.trans (right 3 Q)
  have ee (p q f g : Row n) (s : ℕ) := at_sym p q f g he s
  have ez (p q f g : Row n) := at_sym p q f g hq a
  simp only [scaled,probe0,probe1,probe2,probe3,soft2,soft3,Locust.Violet.flag_band hr,ez,ee,one_line,
    line_atom,line_wash,polar_zero]
  simp only [polar_one]
  simp only [polar_two]
  simp only [polar_three,Locust.Violet.phase_delta]
  unfold rate Δ toll mainMix filterMix Butternut.Violet.delta
  simp only [pow_two,expect_add_distrib,←mul_expect]
  ring


end
end Linnik2.Meranti.Violet
end
/- MerantiLift -/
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
omit [NeZero n] in
theorem priced (hr : r ∣ Q) :
    Locust.Violet.piece (finRotate n) Q r =
      (∑ a ∈ openNumerators r, rate n Q r a) / (r.totient:ℝ)^2 := by
  simp only [Locust.Violet.piece,Arcade.energy,div_eq_inv_mul,scale_mul,scale_sum,scaled_rate hr]


end
end Linnik2.Meranti.Violet
end
end

/- Ygross -/
section
/- MerantiRotate -/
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
def plain (n Q : ℕ) [NeZero Q] (r a : ℕ) :=
  toll n (letter n (3*Q) r a) (letter n (3*Q) r a)

def collect (n r : ℕ) [NeZero r] (t : ZMod (3*r)) :=
  Δ n (wave n 3 t) (wave n (3+(r:ZMod (3*r))) t) (wave n (3+2*(r:ZMod (3*r))) t) -
    3*toll n (wave n 3 t) (wave n 3 t)

omit [NeZero n] in
lemma rotate_rule [NeZero r] (hr : r ∣ Q) (t : ZMod (3*r)) :
    collect n r t =
    let a := (down (right 3 r) t).val
    if (down (left 3 r) t).val = 0 then 6*plain n Q r a else rate n Q r a - 3*plain n Q r a := by
  dsimp only [plain]
  have t0 := tap_rule (n:=n) hr t 0
  have t1 := tap_rule (n:=n) hr t 1
  have t2 := tap_rule (n:=n) hr t 2
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_one,one_mul,Nat.cast_ofNat] at t0 t1 t2
  rw [collect,t0,t1,t2,rate,spell hr,spell hr]
  have hg := ZMod.val_lt (down (left 3 r) t)
  generalize (down (left 3 r) t).val = j at *
  interval_cases j
  · simp only [ite_true,show 0 % 3=0 by rfl,duo_zero,Δ_same]
    ring
  · simp only [show 1 % 3 = 1 by rfl,show 2*1 % 3 = 2 by rfl,show 0 % 3 = 0 by rfl,duo_zero,
      ite_eq_right (by decide : ¬1=0)]
  · simp only [show 2 % 3 = 2 by rfl,show 2*2 % 3 = 1 by rfl,show 0 % 3 = 0 by rfl,duo_zero,
      ite_eq_right (by decide : ¬2=0)]
    rw [Δ_swap]


end
end Linnik2.Meranti.Violet
end
/- MerantiShare -/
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
def gross (n Q : ℕ) [NeZero Q] (r : ℕ) := ∑ a ∈ range r, rate n Q r a

omit [NeZero n] in
lemma share [NeZero r] (hr : r ∣ Q) (hp : Nat.Coprime 3 r) :
    (𝔼 t, collect n r t) = 2*gross n Q r/(3*r) := by
  simp only [rotate_rule hr]
  rw [on_product (left 3 r) (right 3 r) hp
    (fun v u => if v.val=0 then 6*plain n Q r u.val else rate n Q r u.val - 3*plain n Q r u.val)]
  rw [zavg (fun j => 𝔼 u : ZMod r, if j = 0 then 6*plain n Q r u.val else rate n Q r u.val - 3*plain n Q r u.val)]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.succ_ne_zero,
    ↓reduceIte, expect_sub_distrib, ←mul_expect, Nat.cast_ofNat]
  rw [zavg (rate n Q r)]
  unfold gross
  ring


end
end Linnik2.Meranti.Violet
end
/- MerantiGross -/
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
theorem gross_eq [NeZero r] (hr : r ∣ Q) (hp : Nat.Coprime 3 r)
    (hc : (2:ZMod (3*r))^h = 1) (hd : h ∣ n)
    (v : ℤ) (hv : (𝔼 t, target r h t) = (v:ℂ)) :
    gross n Q r = (3*r)*(v:ℝ)/(2*normal h) := by
  have e : (normal h:ℝ) * (𝔼 t, collect n r t) = (v:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_intCast,←hv]
    rw [show ((𝔼 t, collect n r t : ℝ):ℂ) =
      𝔼 t, (collect n r t:ℂ) from RCLike.ofReal_expect (K:=ℂ) _ _]
    rw [mul_expect]
    exact expect_congr rfl fun t _ => (exact_target hc hd t).symm
  rw [share hr hp] at e
  have hh := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have hz : (normal h:ℝ) ≠ 0 := by unfold normal; positivity
  have hx : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [←e]
  field_simp


end
end Linnik2.Meranti.Violet
end
/- MerantiFibers -/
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
omit [NeZero n] in
lemma rate_reduce (hr : k*r ∣ Q) (a : ℕ) :
    rate n Q (k*r) (k*a) = rate n Q r a := by
  have hk := Nat.pos_of_dvd_of_pos ((left k r).trans hr) (NeZero.pos Q)
  have hj := (right k r).trans hr
  have ed : letter n (3*Q) (k*r) (k*a) = letter n (3*Q) r a := by
    ext i : 1
    simp only [letter,slotChar,Nat.cast_mul]
    rw [mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk.ne')]
  simp only [rate,spell hr,spell hj,ed]
  unfold duo
  rw [ed]

def prim (n Q : ℕ) [NeZero Q] (r : ℕ) := ∑ a ∈ openNumerators r, rate n Q r a

omit [NeZero n] in
lemma via_gcd (hr : r ∣ Q) (hk : k ∈ r.divisors) :
    prim n Q (r/k) = ∑ a ∈ range r with r.gcd a = k, rate n Q r a := by
  obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hk
  have hf := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hp)
  obtain ⟨s,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left s hf]
  refine sum_bij (fun a _ => k*a) ?_ ?_ ?_ (fun a _ => (rate_reduce hr a).symm)
  · simp only [openNumerators,mem_filter,mem_range,and_imp]
    intro a ha hc
    exact ⟨by gcongr,by rw [Nat.gcd_mul_left,hc.symm.gcd_eq_one,mul_one]⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hf he
  · simp only [mem_filter,mem_range,and_imp]
    intro a ha he
    have hd : k ∣ a := by rw [←he]; exact Nat.gcd_dvd_right _ _
    obtain ⟨b,rfl⟩ := hd
    rw [Nat.gcd_mul_left,Nat.mul_eq_left hf.ne'] at he
    refine ⟨b,?_,rfl⟩
    exact mem_filter.mpr ⟨mem_range.mpr ((mul_lt_mul_iff_right₀ hf).mp ha),
      (show s.Coprime b from he).symm⟩

omit [NeZero n] in
theorem via_divisors (hr : r ∣ Q) :
    gross n Q r = ∑ k ∈ r.divisors, prim n Q k := by
  have hm (a : ℕ) (_ : a ∈ range r) : r.gcd a ∈ r.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,ne_zero_of_dvd_ne_zero (NeZero.ne Q) hr⟩
  rw [gross,←sum_fiberwise_of_maps_to hm,←Nat.sum_div_divisors r (prim n Q)]
  exact sum_congr rfl fun k hk => (via_gcd hr hk).symm


end
end Linnik2.Meranti.Violet
end
end

/- Ycoupon -/
section
/- MyrtleTicket -/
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
def width (r : ℕ) := Nat.log2 (stride r ^ 8)+72
def full (r : ℕ) := Meranti.Violet.thread (width r) r (stride r)

lemma full_mean [NeZero r] (hv : (full r).valid) :
    (𝔼 t, Meranti.Violet.target r (stride r) t) = ((full r).value:ℂ) := by
  let : NeZero (width r) := ⟨by unfold width; omega⟩
  have e : full r = Meranti.Violet.quick (width r) r (stride r) := Meranti.Violet.version _
  rw [e] at hv ⊢
  exact Meranti.Violet.quick_eq _ hv

end
end Linnik2.Butternut.Myrtle.Violet
end
/- MyrtleTicketSum -/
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
lemma proof_sum (w : Wide (3*Q) n) (hq : r ∣ Q) (hr : legit r) (hv : (full r).valid) :
    (∑ d ∈ r.divisors, Meranti.Violet.prim n Q d) * (scale r:ℝ) =
      ((3*r:ℕ):ℝ) * ((full r).value:ℝ) := by
  have ho := ((good_iff _).mp hr.1).2.1
  let : NeZero r := ⟨ho.pos.ne'⟩
  have hc : (2:ZMod (3*r))^(stride r) = 1 := by
    rw [←ord_group hr.1 hr.2,pow_orderOf_eq_one]
  have he : stride r ∣ n := by
    rw [←ord_group hr.1 hr.2]
    apply orderOf_dvd_of_pow_eq_one
    have h := w.cycle.of_dvd (Nat.mul_dvd_mul_left 3 hq)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [←Meranti.Violet.via_divisors hq,Meranti.Violet.gross_eq hq hr.2 hc he _ (full_mean hv)]
  rw [scale,Nat.cast_mul,Nat.cast_ofNat] 
  have hs : 2*(Meranti.normal (stride r):ℝ) ≠ 0 := by
    have := stride_pos hr.1
    unfold Meranti.normal
    positivity
  rw [div_mul_cancel₀ _ hs,Nat.cast_mul,Nat.cast_ofNat]


end
end Linnik2.Butternut.Myrtle.Violet
end
/- MyrtleCondition -/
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
def matched (L : ℕ → ℕ) (r : ℕ) :=
  (full r).valid && (((3*r:ℕ):ℤ) * (full r).value == (tally scale L r:ℤ)) &&
    (GBLin.AliasPack.divs r).all (fun d => L d != 0)

def flag (L : ℕ → ℕ) (r : ℕ) :=
  if GBLin.AliasPack.good r && (r % 3 != 0) && (L r != 0) then
    if matched L r then 0 else 1
  else 0

def Certified (L : ℕ → ℕ) (s t : ℕ) : Prop := ∀ r, s ≤ r → r < t → flag L r = 0
lemma glue {s t u : ℕ} (a : Certified L s t) (b : Certified L t u) : Certified L s u :=
  fun r hr hr' => (lt_or_ge r t).elim (a r hr) (fun h => b r h hr')
lemma pass (s t : ℕ) (h : Avenue.run (fun i => flag L (s+i)) (t-s) = 0) :
    Certified L s t := by
  rw [Avenue.run_sum] at h
  intro x hx hy
  have hm : x-s ∈ range (t-s) := mem_range.mpr (by omega)
  have hb := (single_le_sum (f:=fun i => flag L (s+i)) (fun _ _ => Nat.zero_le _) hm).trans_eq h
  rw [Nat.add_sub_of_le hx] at hb
  exact Nat.eq_zero_of_le_zero hb

lemma matched_of (h : Certified L 0 16384) (hr : chosen L r) : matched L r = true := by
  have hn : r % 3 ≠ 0 := fun z => (Nat.prime_three.coprime_iff_not_dvd.mp hr.1.2)
    (Nat.dvd_of_mod_eq_zero z)
  have he := h r (Nat.zero_le r) ((good_iff _).mp hr.1.1).1
  rw [flag,ite_eq_left (by
    simp only [bne_iff_ne,Bool.and_eq_true]
    exact ⟨⟨hr.1.1,hn⟩,hr.2⟩)] at he
  split at he
  · assumption
  exact False.elim (Nat.one_ne_zero he)


end
end Linnik2.Butternut.Myrtle.Violet
end
/- MyrtleKnown -/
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
lemma all_valid (h : Certified L 0 16384) (hr : chosen L r) :
    ((full r).valid = true ∧ ((3*r:ℕ):ℤ) * (full r).value = (tally scale L r:ℤ)) ∧
      ∀ d ∈ r.divisors, L d ≠ 0 := by
  have he := matched_of h hr
  simp only [matched,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,bne_iff_ne] at he
  refine ⟨he.1,fun d hd => he.2 d ?_⟩
  rwa [←List.mem_toFinset,divs_eq hr.1.1]

lemma known (h : Certified L 0 16384) (w : Wide (3*Q) n) (hq : r ∣ Q) (hr : chosen L r) :
    Meranti.Violet.prim n Q r * (scale r:ℝ) = L r := by
  let P (t : ℕ) := chosen L t ∧ t ∣ Q
  refine restore (P:=P) (M:=scale) (K:=L) (F:=Meranti.Violet.prim n Q)
    ?_ (fun _ g => ((good_iff _).mp g.1.1.1).2.1.pos) (fun _ g => pos_scale g.1.1)
    (fun _ g _ hd => step_scale g.1.1 hd) ?_ ⟨hr,hq⟩
  · intro s hs d hd
    have hn := ((good_iff _).mp hs.1.1.1).2.1.pos.ne'
    exact ⟨⟨inherited hs.1.1 hd,(all_valid h hs.1).2 d (Nat.mem_divisors.mpr ⟨hd,hn⟩)⟩,hd.trans hs.2⟩
  intro s hs
  obtain ⟨hv,he⟩ := (all_valid h hs.1).1
  rw [proof_sum w hs.2 hs.1.1 hv,←tally_eq hs.1.1 scale L]
  exact_mod_cast he

lemma exact_piece (h : Certified L 0 16384) (w : Wide (3*Q) n) (hq : r ∣ Q) (hr : chosen L r) :
    Locust.Violet.piece (finRotate n) Q r * (scale r * tot r ^ 2:ℕ) = L r := by
  have ho := ((good_iff _).mp hr.1.1).2.1.pos
  have ht : 0 < (r.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr ho)
  rw [Meranti.Violet.priced hq,←tot_eq hr.1.1,Nat.cast_mul,Nat.cast_pow,
    mul_comm (scale r:ℝ),←mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact known h w hq hr


end
end Linnik2.Butternut.Myrtle.Violet
end
end

/- Ybook -/
section
namespace Linnik2.Butternut.Myrtle.Violet
noncomputable section
def dispatchBookBlock (t : ℕ) : ℕ :=
  if t < 43 then
    if t < 21 then
    if t < 10 then
    if t < 5 then
    if t < 2 then
    if t < 1 then
    0xe8390e0370d8000d4000d0330c8310c02f0b82d0b02b0a8290a027000000982509023088210801f0781d0701b06819060170581505013048110400003c0e0340c02c0a0240002007018050100300801
  else 0x1d0731c8711c06f1b8001b46c1ac6a1a4001a067198651900018c621846017c5e1745c16c5a1640016057158550005414c521445013c4e1344c0004b12849120471184511043108411003f0f83d0f03b
  else if t < 3 then
    0xa92a0a7000a6000a52900028c00000a2284002800027c9e2749c0009b26899260972589525093248002449023c8e2348c22c8a2248821c862148420c82000812007f1f87d1f07b1e8791e0771d875
  else if t < 4 then
    0xcf3380033400000cc000cb000ca324c8000c7000c631400000c4000c3308c1300bf2f8bd000bc2ec002e800000b900000000b82dc002d8b52d0002cc002c8002c400000b0000af2b8ad000ac2acaa
  else 0x39c00398e500000000e438c0000000000e20000038400380df37800000dd0000037000000db000da00000000000000000000000000000000000000d9000d8000d7358d5000d434c00348d13400000000
  else if t < 7 then
    if t < 6 then
    0x3f8fd000000000000000000003f0fb000fa3e4f83dc00000003d800000000000000000000f5000003d000000003ccf2000f100000000f03bc00000003b800000003b4ec000eb000ea3a4003a000
  else 0x1140000000113000000000000000000004480000111000000011043d0e0010d0010c0010b429094200041c00000000000041800000004140000000001040000040c000000000102405003fc00
  else if t < 8 then
    0x123000004880000121000000000000000000004800047c0000000000000011e0011d0011c000000011b000000011a00000465180011745800000000000000000000000011500000
  else if t < 9 then
    0x13000000000000012f4b8000000000000000004b52c4ad2a4a400000000000000000000000012849c00000000000000000000000000000000000004980000000000004940049000
  else 0x1390013800000000000000000000000004dc0000000000000000000000000000000000000001364d4000000000000001340000000133000000013200000000000000000131
  else if t < 15 then
    if t < 12 then
    if t < 11 then
    0x1410000000000001400000000000000000013f00000000000000000000000004f800000000000000000000004f40000000000000013c000004ec00000000000000000000000013a
  else 0x52c000000000000000005280052400000000000000000000000000000000000000000052000000000000000000000000000051c005180000145001440000050c00000000000000142
  else if t < 13 then
    0x5440000000000000000000000000000000000000000000000054000000000000053c000000000000000000014e0000053400000000000000000000000014c0000000000
  else if t < 14 then
    0x15500000000000000000000001540000000000000000000000000000000000000000000000000000000000000000054c00000000000000000000000000000000000000000054800
  else 0x15a00000000000000000000564000000000000000000000000158000000000000000000000015700000000000000000000001560000000000
  else if t < 18 then
    if t < 16 then
    0x15b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else if t < 17 then
    0x15e00000000000000000000000000000000000000000000000000000000015d0000000000000000000000000000000015c000000000000000
  else 0x165000000000000000590000000000000000000016358800001610000000000580000000000000000000000000000000000000000000000000015f0000000000
  else if t < 19 then
    0x5a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059c00000000000000000000005980000000000000000000000
  else if t < 20 then
    0x5ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a8000000000000000000016900000
  else 0x0
  else if t < 32 then
    if t < 26 then
    if t < 23 then
    if t < 22 then
    0x5b8000000000000000000000000000000000016d00000000000016c
  else 0x16f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else if t < 24 then
    0x5c00000000000000000000000
  else if t < 25 then
    0x5c80000000000000000000000000000000000000000000000000171000000000000000000000000000000000000000000000000000000000000
  else 0x174000000000000000000000000000000000000000000000000005cc00000000000000000000000000000000000000000000000
  else if t < 29 then
    if t < 27 then
    0x0
  else if t < 28 then
    0x0
  else 0x1750000000000000000000000000000000000000000000000000000000000000000000000
  else if t < 30 then
    0x0
  else if t < 31 then
    0x0
  else 0x0
  else if t < 37 then
    if t < 34 then
    if t < 33 then
    0x176000000000000000000000000000000000000000000000000000000000000000000000000000
  else 0x177000000000000000
  else if t < 35 then
    0x0
  else if t < 36 then
    0x0
  else 0x0
  else if t < 40 then
    if t < 38 then
    0x0
  else if t < 39 then
    0x0
  else 0x0
  else if t < 41 then
    0x178000000000000000000000000000000000000000000000
  else if t < 42 then
    0x0
  else 0x0
  else if t < 64 then
    if t < 53 then
    if t < 48 then
    if t < 45 then
    if t < 44 then
    0x0
  else 0x0
  else if t < 46 then
    0x0
  else if t < 47 then
    0x0
  else 0x0
  else if t < 50 then
    if t < 49 then
    0x0
  else 0x0
  else if t < 51 then
    0x0
  else if t < 52 then
    0x0
  else 0x0
  else if t < 58 then
    if t < 55 then
    if t < 54 then
    0x0
  else 0x0
  else if t < 56 then
    0x0
  else if t < 57 then
    0x0
  else 0x0
  else if t < 61 then
    if t < 59 then
    0x0
  else if t < 60 then
    0x0
  else 0x0
  else if t < 62 then
    0x0
  else if t < 63 then
    0x0
  else 0x0
  else if t < 75 then
    if t < 69 then
    if t < 66 then
    if t < 65 then
    0x0
  else 0x0
  else if t < 67 then
    0x0
  else if t < 68 then
    0x0
  else 0x0
  else if t < 72 then
    if t < 70 then
    0x0
  else if t < 71 then
    0x0
  else 0x0
  else if t < 73 then
    0x0
  else if t < 74 then
    0x0
  else 0x0
  else if t < 80 then
    if t < 77 then
    if t < 76 then
    0x0
  else 0x0
  else if t < 78 then
    0x0
  else if t < 79 then
    0x0
  else 0x0
  else if t < 83 then
    if t < 81 then
    0x0
  else if t < 82 then
    0x0
  else 0x0
  else if t < 84 then
    0x0
  else if t < 85 then
    0x0
  else 0x0

def dispatchBook (t : ℕ) :=
  (dispatchBookBlock (t/64) >>> (10*(t % 64))) &&& 1023
def stampBookBlock (t : ℕ) : ℕ :=
  if t < 6 then
    if t < 3 then
    if t < 1 then
    0x5f9ff2c8f7bacaa6a8000000000000001fe8b9c50c475f2fb40000000000000000f8a0389efb3127e0000000000000017fe58be7fc037ee81900000000000000054781efbc29b4200000000000032b43dd539567f762f31200000000000fe2a778d2c28e8220a6f80000000000001ba345e440ac6837567000000000000022f86a504e8502cb2e00000000000dac945f262ad9772642c000000000004c73fa99bebc005a535c8000000000000004a282a7c8f2e992600000000000089e63638d6294f731a800000000000038ace6758cd3f794698600000000000000334f6271c16cdc7e20000000000005d036ce091aa9d18ab0000000000000112dd18336a6a85713400000000000000046e38f0286f87845ac00000000000008c878e9200e18a40000000000000005af908efd3295ff840000000000000000054a88a4da887b8d8000000000000000388c1912ef60b61f80000000000001b2a90bf438743c1400000000000000020fe2f98917f7c22f00000000000000050095e88f9dbba0d400000000000000004dcfdada5e77c000000000000000000e0e542314bdec800000000000000000280a576d198a30440000000000000000053ee55d13219690000000000000000003418eda8d8080000000000000000000002744c072ac00000000000000000000000000000000000000
  else if t < 2 then
    0xc383e6520f3bc79be000000000004a6e304788d77614e3394000000005ba8e1ca22db92cbd813f95800000002af2370e74220b5be5d887000000000003c638e25f1d8fc8caa800000000000843ea238b0f843e8f000aa0000000000000555809d25e2d510f6c00000000000002848bb9220afc97e641000000000af24d3ee4b0a24598dbf5800000000051b7b7b9685a5d8aa42e215000000001eba0b02f0ad3f8be0386a0000000000b6449d197ae3adced348ed0000000004e6affd5d2fda427175c05200000000000bbbfafeae93f83289237000000000004b218f701181f4f44748000000000000009e1ce9320798a54c100000000000007f204f8eb5b0c51265c0000000012d018167c65b4c226efe8000000000000011be59137e3d23983ee000000000001552073703c2f9153dcf000000000164eb2303b3aa9d2d7e593c0000000000233d21babc1a476f83f1c00000000000001294dd94da89ecd21ee000000001bfe297c29226d5651a1cc8000000000000016ae8b018ff1a570bc000000000000040301591578edcd64000000000000046f71e8914194fc0820000000000000092ff534ab4bcff17fb0000000000001078aebe9332d0f1b94000000000016f8da29f2b212504fe6bd0000000000807f32fb1931fb084882b8000000000382ca6d767b5081328620000000
  else 0x31a97c290177310c7eeea69e800000000057ca8a9031deb516c3b36f00000000001067e77dbbe30caaeeb1e0000000000008c30f46dad1de2b446740000000011d79153bc80cd8354ba5800000000004072576bfbfd86038ed3e000000007d0668b205cd2223816365e000000000000440ad6c8b8f9ec9bf6ee0000000000ad16d27d0f2f49f0cced47800000000071753c94dd7dec10e4dd78000000001836914143b1edc537541400000002142d0348f6cdab76e80356fc0000000fd37fe5b71e65602ffb3b10000000000000b55c302c4c11b1316b4000000003458d825b53cf12c5c1d9a4200000000000048eabc31ed8ea51175900000000000000676285159157bb600000000000022a33dce3e42fec0cae2bf8000000000077ec10cc5b4d93e10cb7a000000000004094e4a8e90f4ea2c200000000000000452ca3e049550c18b00000000030fb9c1c4fc54bd94bccc00800000000005301137c46bbfa70f3c900000000000070e8126d83ec5b7ba251a00000000013525ba6f17aebfc2794f00000000218d1b670ae7bd28055c8eca00000000005f01b4be8fc43eeb582c38000000000000463f3c8c4354d49b4000000000000005b76786adb94177c8c600000000000022935aa4aee10c62b140000000095dc731ac98e79d22d876f280000000001ff110ccb0e03094e7667c00000
  else if t < 4 then
    0x7af3313d57e466a7c7f8cc00000000056422252ed660dadd59ebdfc00000015dabe97efc6a659ada4129e000000001a5838c85dbd182857668c5000000000003627efbd0ec9682a63d38000000025bcb3cba48bff93c19698800000000000065e23b9df0d6e6521d66000000000a3e1aa9fdead66e6b4dda5000000000021d0a9f095a3973c6042000000009475243b63dfadb51eec424800000000000043908a81875fbc491d52000000208bb3014ce5ca71661fa417e0000000f366f8a5e232be4ca92518fd200000000016cb1a13dbbff224eaf0bc0000003536c2baa040355c5db12e58000000000093f718e64349e02e287f230000000b9a5bb02a429991038ce42c16000000000000ec105399dbd030ccb3400000026e7604dc927b3768587278ce00000000045942318ec7ae1460ecb9000000000004dc270bc52dadfe29033000000003e9dcfb685aa7cb698a28a7400000001e41f9cf51e044badbc2d8b2a800000000000000cf7fc9e3b2651c1fa00000000000cee67fb9527b84714f76000000000b29d2c35acfb135778c944000000000000cc29c37ca9f7ced3c8620000000038d925ebe7e99ea3d0682d8000000000072e3b1559ec9715dec600000000000ea9353b79ad1a95b76d0cc0000000e9ab8722c4fff9e197da422000000000177f068e5500db70f3989bb000000
  else if t < 5 then
    0x251f2e63b245fc5ee7f947bc000000002cae473a56e2c118db1ee21d00000000ab0f9964171592aa1de53aa00000000000003a9844b5fcd383f6bdc000000000efe22b7dc4aa27bbc2d1e800000475ecdfc2e90a2ad208317cbcc00000000a237c0eadace525b44b1ead8000000060af666040c9372621fc4f54000000000054e1c218a02d6dadabf00000003b9e481460ea46f4a9fd5b1d41000001b9c6d801e86b4be56380b590b800000000003df654cd0f180ae8da0000000000000098bf4f8c67cd349bdfc800000305b66adef1863e8899a6b7390000000000039bb08ce9d8eea2326a7c20000000001d3c145d0ef1cbbb260735000005034593e31b833a6372537d8a40000024eaa2e44d7ee1c30c611fc27b0000011ed0025e65a04e874dc94f04000000000005c2786fab4166d3c111290000000000000015d7b0aee8a173e6b000000000000012840426e2c6e8d435c00000002dc2e67190f47b37095e90000000000000014ce213443c75ac368f900000034aedb603b205e55d1621ff38a000000006d48fa8647a08aa26062dc50000000068e79e10c5a08ac8d6104f200000000004151c5d990b4b8f036c60000000000090504b28ae9935d22e694b0000000000419c465b354ecc9fe46b40000008b392a15c885b5e930e783ae00000004397911d16f7a7043fffbecc8800000
  else 0x1d0b234720962a61c2d7900000000000006b330061aff3d48c51f40000000000bf8022ec008379795800000000000007524033f062c0cc1c18000000000000eae7a8e8eb83a8c72e240000000000001bee37b3af7b7bce32cc0000000492d206bee90a0252fb589e000000001b03e5eb26bb29520008dc76c0000000001e01a6ee51564cfd68000000000000000072c987bea88568a364c000000000389e7930f44e4bef460b262000000000381be256b34ff369688c000000000000ce3241f360ba7de13323800000000e9c40c254328147621537db00000005cafbc03435ca706d88d6b600000000000088ed14929fdf2f9133f6f00000000000030a8f1f2904ec9979800000000096d799286c98924abfb3aac0000000001277cc4885c1801790557860000001de0838d6f68bf48ad8df7dd00000000a70ea54287503b9ad8f886ea80000000861252bd8958a6c2417d2000000000013701931d0350e8154fd5f180000009b739c58236e480e3eeb9275000000000000154342ad27fc6a72d568000000000187766cf8b74541352b4bc0000000000df8a79e439616c7298d19e00000016441130edee0898f464f9c00000000000009a296bdeddf2bda977d800000001d24bbed7c6437fdf7d29cc4000000000024cabf5dca8ce9dfd5d68000000000000f0e936007411b35ffb0000000
  else if t < 9 then
    if t < 7 then
    0x1f4d171816987170a0ffd8000000000449d5e31ff3e80b8d34a92c0000000000040d8865268428c9baf40000000000852948db836ee9cd5eeccc200000000a16e5e37c67e014b74b80c800000001da7504c2ef9a5ae6e3c50900000000011d9e7d7944d9a5f7d10f7c6000000f6549021fb00bd34b800c9bc3000000001e3a8990d045dbb540e8f8000000000033233011fa6522b3a86ab140000000a83f8e92d0e8ccd5eb7728000000000002d5302f74fa9b738cf9f0000000000045a4088fd2355a9842fb9000000000002d26ba057168572a842740000000000ad3d5d101fa3da21ab0c7c00000004ad2c1537e23b189a927a8e00000000000091ca789ac6627b85b970000001786ee678f82b6ea0e3810836000000000001ef310a508fd514ef6a820000000024d600c30f08c4597110891000000029215905da2d6a4febc49a0d8800000165dd9776752dd9780f5d1d2000000000001a9dd84e38e7b24fad7e000000004e0f128cd6dd9bfd6336db35b000000001a1331f16c96f46b41748e08000000000267ec302f13475d6b42e400000000054f53a04b334dd69dd62788000000000013696594ed98036bf2fb000000000000da3678ff9d466c46e6800000000eb3173a01d06ffc4a5aa690000000006b33826e06d8a2282df2b532a00000002ed94a7088a41f270098ef5000000
  else if t < 8 then
    0x8648d7e0a788286369aa4680000000003c452dee99111711ac4ed000000000db9ce6ff588dc0e0b420adb4000000029823f430db21990e58c767000000000237980f45960e1a04ef16200000000000004973a6be11e0624b98000000000006493e8045493249a69ec96000000030b42535b54c90b97386ce6000000089526d04a7e90609b0f47a46600000000002b50c97462dee03457548000000000001710a23c35813b5396a8c000000bfdf13033bf09c46caca3c672000000005ea9b12060af33e339b15000000002f7366462c15601d01bf5f6e9000000008c4242eb51a29b63cd9ca8c00000000007f780ccf78adb17a338bc00000000019692854d5fe5a8e9283e1000000000003fd1e0cf1e52cbd25f0fc000000004a770eee973959ad30020514000000113a653dfaf1ecc66a6011e0000000000218e2f4f0312bc72bfa85ea8000000079da960f37402c9bc293e3c80000004112dc637dbf97884147e9cea000000003182968a6a2833b620e8000000000078c53cc90fc3c3b4d1dfedd000000000022ffe03d82398d3b921890000000000002e53eaf9f4b6e18c6592000000052fbdf5b9bed319c7c661abf80000000000089d4a200258ff94f010000000088f3dec623bb45fffdc39773ec00000029bef049719236a6354d01da80000000aa07805c2f3b5f2724a877f000000
  else 0xb56a51c5b7804d3612abc700000000a93c30cc581e38e563e156740000000002d573d2989e47233fac3600000000028b381a4ac8cba89310a450000000000015f39890137e67c3ee04000000000833a44049ac86058259bbe40000000000ae3cad27b7b4d916b93a4a00000027a715342d8ba78ee2b6b81e1000000000000459fbc26f1bed9e1e81000000000c04406f804801f08b9a140000000000918c3102fc6a4f81de8800000000000097bf669229acba6c5057dd0000000002bbaff1549be277d8477980000000000070f8ef78a36856589b1400000000000006833a2eb6266f7600000000001cbe3ddba83caffb3e3c2ee4c0000000000007200a56018a66b81cc000000004287be15aea918a76986bfb8000000000019277e4de840888cd12000000000003496c7f030dad6458af025000000004dc6185c174edc3f5e6d4d28000000000001992f9bd5dd43a4c71cc0000000036ee9f27ac605d94f2388960000000000668cb1b284589cf94d9c0000000000000c8e51df38a6abe2c894000000001a748f8be61814c2deba758000000000000053c8b0c37b68ae4bdc0000000002600c21448d15594f4ff49c00000003e70c7c58c8434da739905f28000000001e9fd23d1333fcebe71a2a40000000214e9cb022af4cfdcf71d20220000000f2ec71f12d7b2d166ad2ac5000000
  else if t < 10 then
    0x1d0c72c345e48496450e8000000000d5b5335247ced63f2fe1c0000000000223a28d29157d3f95306200000000004fa32da91d9c18da492c50000000000b13a92d369448256239a000000000000c2d36e8fbd4f5d7bbb9c0000000000099a52a63b1180c2a966d20000000001532c8113881ec87f8b52f0000000000a14b054130e905cb20c88000000000008095c102e8a42917d1402800000000012d7043878da855bef10000000000019e4326d7ed74e2924f2d07000000001c8201701699fd0a9ea530000000001e4037429ae4a01b62c2a3f600000000000354dbe1004198e77b35000000000000008dcf64c37bb92968fe0000000000001cba6bf61b6bd004f2000000000005e1a268200d0384e250710000000000001d85e5ccf77d2c8cf12a600000000577a7b2d99107cfc9347c300000000001a0cc6ee2b1bf16ebb16d800000000050c82d6229fe9d4c85ac04000000000021564929c76ba011f22000000000000539483f7223709016b460000000000015a24d8d26d26f1db3ee9000000001c84c38b2ec54692c3c42e8c0000000000005b842f7d549e9c1178000000000007c57375935f0dd9766f95400000000116d3f5d3acf35d6baf05000000000002649ee0f5e82d81ab8a218000000001d916e11d8a9dc0dffa67a80000000001f5ec73b4d539ce47bd665000000
  else if t < 11 then
    0xc082e6ca0cb65796fac800000000030dff50875a002a4d28000000000000000e827c006e8943b349600000000001f8811c82c901879445d589000000000d09f3300bdd4cdb4b0bb8000000000015874878c50ccd2d70e93000000000061eb8fcfcaec7d5e1d2c3a00000000003d05e1493c06ae763a5cd0000000000009ae4c68d37a169da392880000000001385b66dbe9c21484fb2400000000007ed97ac3ec5cba534df4c00000000000643f01f15224ca0828700000000000011cd9c12a139e3f1b22d000000000027e75f9013e52f2076f94800000000004926b9e1d5712ce8279e000000000000336788d4097c558ba31c000000000000404ac86f3091e9f410e6000000000034f0c914bac7a00a3c2fa00000000178bf71a78e6a89ad7cff0e200000000001196bd6064b4d90c13f6400000000136cc9d0a60d98281ba31480000000002ef3cda3bb3858194dc0800000000000002a82f07d2c8ac7e4edc00000000012470bad99575fca8b326ff00000000079deab77b56cdd51e0bb000000000000b1e3c139a34d08b76d2400000000014f1f382a173e8ec818ee5a200000000e1bfa923b709e4ab651d4d7000000000255e821b9ca39987b61ae80000000000598d8d93b67d8318e24500000000000d07fc203f650a502d9954000000000003b89260dc212d87a2f74000000
  else 0xabb4ebe1a3b48db77000000000000001fd0617438716bc3a39000000000000817012ffdbf0d346bc580000000000000e905ee571c092130b76000000000077d8606362e800d34965000000000000f5364015973c4e2cf30000000000001e05af4b37ee8ad31b060000000000007565a04299b6492a09ed0000000002049b5ec5549f9ca1edf0b00000000000006805fadca3b652f6800000000000002c5327c733543d542d000000000000c3e47479cea627d60696c20000000000990e9a1c61e3b836da7400000000000271459dc10d6873a8245000000000000531637c30c4994d8b6040000000000c47374aed3413a72a16e00000000000037d10c6f510894a2607ce00000000002c38c7d38a05db3e757e800000000001c2b6073d270a1805ea8000000000001b79f1ffd28c6435fc45200000000001b698419ce3f675d51500000000000002226b30a7ddd991114c100000000000891d09da9dab0812936000000000000eef704859a6c1c43a226600000000001aee08fafed7957a63400000000

def stampBook (t : ℕ) :=
  (stampBookBlock (t/32) >>> (125*(t % 32))) &&& 42535295865117307932921825928971026431

def rateBook (r : ℕ) := stampBook (dispatchBook (r/3))
def sumBook : ℕ := 11069947455928

end
end Linnik2.Butternut.Myrtle.Violet
end

/- Ymatch -/
section
/- MesquiteGate -/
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
def slotPair (g : D → D → T) (x y z s t u : D) :=
  let v := (g x s + g x t + g x u) + (g y s + g y t + g y u) + (g z s + g z t + g z u)
  v+v

def sumPair (g : ℕ → ℕ → T) (r a b : ℕ) :=
  let e := g (3*a) (3*b) + g (3*a) (3*b) + g (3*a) (3*b)
  slotPair g (3*a) (3*a+r) (3*a+2*r) (3*b) (3*b+r) (3*b+2*r) - (e+e)

def gridPair (w r h a b : ℕ) :=
  sumPair (common (3*r) h (orderRun (w:=w) (m:=3*r) h)) r a b

def readPair (r h a b : ℕ) [NeZero r] (t : ZMod (3*r)) :=
  sumPair (fun c d => exactCorr (3*r) h c d t) r a b

lemma grid_hold [NeZero r] (h a b : ℕ) :
    Holds (gridPair w r h a b) (readPair r h a b) := by
  have ho := corr_order (m:=3*r) (w:=w) h
  let c (x : ℕ) := ((ho x (3*b)).add (ho x (3*b+r))).add (ho x (3*b+2*r))
  let v := ((c (3*a)).add (c (3*a+r))).add (c (3*a+2*r))
  let t := ho (3*a) (3*b)
  let e := (t.add t).add t
  exact (v.add v).sub (e.add e)

theorem grid_mean [NeZero r] (a b : ℕ) (hv : (gridPair w r h a b).valid) :
    (𝔼 t, readPair r h a b t) = ((gridPair w r h a b).value:ℂ) :=
  (grid_hold h a b).mean hv


end
end Linnik2.Meranti.Violet
end
/- MesquiteCross -/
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
lemma phase_slot (x y z s t u : ℝ) :
    dot2 ((x:ℂ) + y + z) ((s:ℂ) + t + u) =
      slotPair (· * ·) x y z s t u := by
  apply Complex.ofReal_injective
  rw [cross_re]
  simp only [slotPair,map_add,Complex.conj_ofReal,Complex.ofReal_add,Complex.ofReal_mul]
  ring

end
end Linnik2.Meranti.Violet
end
/- MesquiteScaled -/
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
def ratePair (n Q : ℕ) [NeZero Q] (r a b : ℕ) :=
  slotPair (toll n)
    (letter n (3*Q) r a) (letter n (3*Q) (3*r) (Butternut.lift r a 1))
    (letter n (3*Q) (3*r) (Butternut.lift r a 2))
    (letter n (3*Q) r b) (letter n (3*Q) (3*r) (Butternut.lift r b 1))
    (letter n (3*Q) (3*r) (Butternut.lift r b 2))

omit [NeZero n] in
lemma scaled_pair (hr : r ∣ Q) (a b : ℕ) :
    scaled (finRotate n) (fun A => dot2 (band Q (Locust.Violet.flagged A) r a)
      (band Q (Locust.Violet.flagged A) r b)) = ratePair n Q r a b := by
  have he := Nat.mul_dvd_mul_left 3 hr
  have hq := hr.trans (right 3 Q)
  have ee (p q f g : Row n) (s : ℕ) := at_sym p q f g he s
  have ez (p q f g : Row n) (s : ℕ) := at_sym p q f g hq s
  simp only [scaled,probe0,probe1,probe2,probe3,soft2,soft3,Locust.Violet.flag_band hr,ez,ee,one_line,
    line_atom,line_wash,polar_zero]
  simp only [polar_one]
  simp only [polar_two]
  simp only [polar_three,phase_slot]
  unfold ratePair slotPair toll mainMix filterMix
  simp only [expect_add_distrib]
  ring


end
end Linnik2.Meranti.Violet
end
end

/- Ycharge -/
section
/- MesquiteTurn -/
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
def gather (n r a b : ℕ) [NeZero r] (t : ZMod (3*r)) :=
  sumPair (fun i j => toll n (wave n (i:ℕ) t) (wave n (j:ℕ) t)) r a b

lemma gather_eq [NeZero r] (hc : (2:ZMod (3*r))^h = 1) (hd : h ∣ n)
    (a b : ℕ) (t : ZMod (3*r)) :
    readPair r h a b t = (normal h:ℂ)*Complex.ofReal (gather n r a b t) := by
  simp only [readPair,gather,sumPair,slotPair,exact_pair hc hd,Complex.ofReal_add,
    Complex.ofReal_sub,mul_sub,mul_add]
  rfl


end
end Linnik2.Meranti.Violet
end
/- MesquiteRotation -/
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
def sumAt (n Q r a b : ℕ) [NeZero Q] [NeZero r] (u : ZMod r) (j : ℕ) :=
  let x := ((a:ZMod r)*u).val
  let y := ((b:ZMod r)*u).val
  let z := toll n (letter n (3*Q) r x) (letter n (3*Q) r y)
  if j=0 then 12*z else ratePair n Q r x y - 6*z

omit [NeZero n] in
theorem gathering [NeZero r] (hr : r ∣ Q) (t : ZMod (3*r)) (a b : ℕ) :
    gather n r a b t =
    sumAt n Q r a b (down (right 3 r) t) (down (left 3 r) t).val := by
  have t0 (c : ℕ) := tap_gen (n:=n) hr t c 0
  have t1 (c : ℕ) := tap_gen (n:=n) hr t c 1
  have t2 (c : ℕ) := tap_gen (n:=n) hr t c 2
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_one,one_mul,Nat.cast_ofNat] at t0 t1 t2
  simp only [sumAt,gather,sumPair,slotPair,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,t2,t1,t0,
    ratePair,spell hr]
  have hg := ZMod.val_lt (down (left 3 r) t)
  generalize (down (left 3 r) t).val = j at *
  interval_cases j
  · simp only [ite_true,show 0 % 3 = 0 by rfl,duo_zero]
    ring
  · simp only [show 1 % 3 = 1 by rfl,show 2*1 % 3 = 2 by rfl,show 0 % 3 = 0 by rfl,duo_zero,
      ite_eq_right (by decide : ¬1=0)]
    ring
  · simp only [show 2 % 3 = 2 by rfl,show 2*2 % 3 = 1 by rfl,show 0 % 3 = 0 by rfl,duo_zero,
      ite_eq_right (by decide : ¬2=0)]
    ring


end
end Linnik2.Meranti.Violet
end
/- MesquiteCharged -/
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
def fee (Q r a b : ℕ) [NeZero Q] [NeZero r] (A : Point n) : ℝ :=
  𝔼 u : ZMod r, dot2 (band Q (Locust.Violet.flagged A) r ((a:ZMod r)*u).val)
    (band Q (Locust.Violet.flagged A) r ((b:ZMod r)*u).val)

omit [NeZero n] in
lemma fee_mean [NeZero r] (hr : r ∣ Q) (hp : Nat.Coprime 3 r) (a b : ℕ) :
    (𝔼 t, gather n r a b t) = 2*scaled (finRotate n) (fee Q r a b)/3 := by
  unfold fee
  simp only [gathering hr,scale_avg,scaled_pair hr]
  rw [on_product (left 3 r) (right 3 r) hp
    (fun v u => sumAt n Q r a b u v.val)]
  rw [zavg (fun j => 𝔼 u : ZMod r, sumAt n Q r a b u j)]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.succ_ne_zero,sumAt,
    ↓reduceIte,expect_sub_distrib,←mul_expect,Nat.cast_ofNat]
  ring

theorem fee_eq [NeZero r] (hr : r ∣ Q) (hp : Nat.Coprime 3 r)
    (hc : (2:ZMod (3*r))^h = 1) (hd : h ∣ n) (a b : ℕ)
    (hv : (gridPair w r h a b).valid) :
    scaled (finRotate n) (fee Q r a b) = 3*((gridPair w r h a b).value:ℝ)/(2*normal h) := by
  have e : (normal h:ℝ) * (𝔼 t, gather n r a b t) = ((gridPair w r h a b).value:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_intCast,←grid_mean a b hv]
    rw [show ((𝔼 t, gather n r a b t : ℝ):ℂ) =
      𝔼 t, (gather n r a b t:ℂ) from RCLike.ofReal_expect (K:=ℂ) _ _]
    rw [mul_expect]
    exact expect_congr rfl fun t _ => (gather_eq hc hd a b t).symm
  rw [fee_mean hr hp] at e
  have hh := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have hz : (normal h:ℝ) ≠ 0 := by unfold normal; positivity
  rw [←e]
  field_simp


end
end Linnik2.Meranti.Violet
end
end

/- Ycoin -/
section
/- MesquiteStamp -/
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
def stamp (A : Point n) (u : Note n) := Locust.Violet.flagged A u.1 u.2.1 u.2.2.1 u.2.2.2

omit [NeZero n] in
lemma stamp_band [NeZero r] (hr : r ∣ Q) (A : Point n) (a : ℕ) (t : ZMod r) :
    band Q (Locust.Violet.flagged A) r ((a:ZMod r)*t).val =
      𝔼 i, (stamp A i:ℂ)*char ((a:ZMod r)*distance r i) t := by
  simp only [Note,←univ_product_univ,expect_product]
  simp only [Locust.band,stamp,distance,char,slotChar_std hr,ZMod.natCast_zmod_val,down_disp]
  simp only [mul_right_comm (a:ZMod r) t]

end
end Linnik2.Meranti.Violet
end
/- MesquiteTransit -/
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
omit [NeZero n] in
lemma fee_transit [NeZero r] (hr : r ∣ Q) (a b : ℕ) (A : Point n) :
    fee Q r a b A =
    2*(𝔼 i, 𝔼 j, stamp A i * stamp A j *
      mark ((a:ZMod r)*distance r i) ((b:ZMod r)*distance r j)) := by
  simp only [fee,stamp_band hr,both_dot]
  rw [expect_comm]
  simp only [mul_expect]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm]
  simp only [dot_mark,mul_assoc]


end
end Linnik2.Meranti.Violet
end
/- MesquiteSplice -/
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
def sliced (A : Point n) (x : ZMod Q) (y : ZMod m) :=
  𝔼 i, stamp A i * baseWeight Q (x+distance Q i) * impulse (distance m i) y

omit [NeZero n] in
lemma stamp_read (A : Point n) (x : ZMod Q) :
    (Locust.Violet.read A).val Q x = 𝔼 i, stamp A i * baseWeight Q (x+distance Q i) := by
  rw [Locust.Violet.read_eq]
  simp only [Note,←univ_product_univ,expect_product,stamp,distance]

omit [NeZero n] in
lemma drop_slice (hc : Q.Coprime m) (A : Point n) (z : ZMod (Q*m)) :
    (Locust.Violet.read A).drop (left Q m) z = sliced A (down (left Q m) z) (down (right Q m) z) := by
  rw [Coherent.drop,stamp_read,stamp_read,←expect_sub_distrib,sliced]
  refine expect_congr rfl fun i _ => ?_
  have h := WheelCRT.baseWeight_mul hc (z+distance (Q*m) i)
  change baseWeight _ _ = baseWeight Q (down (left Q m) (z+distance _ i)) *
    baseWeight m (down (right Q m) (z+distance _ i)) at h
  rw [h,impulse,map_add,map_add,down_dist,down_dist]
  ring

omit [NeZero n] in
lemma removed_slice (hc : Q.Coprime m) (A : Point n) :
    (Locust.Violet.read A).removed Q m = 𝔼 x : ZMod Q, 𝔼 y : ZMod m, Locust.off x * sliced A x y ^ 2 := by
  simp only [Coherent.removed,drop_slice hc]
  exact on_product (left Q m) (right Q m) hc (fun x y => Locust.off x * sliced A x y ^ 2)


end
end Linnik2.Meranti.Violet
end
/- MesquiteConvert -/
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
omit [NeZero n] in
lemma removed_pair (hc : Q.Coprime m) (A : Point n) :
    (Locust.Violet.read A).removed Q m =
      𝔼 i, 𝔼 j, stamp A i * stamp A j * gapMass (distance Q i) (distance Q j) *
        primesMass (distance m i) (distance m j) := by
  rw [removed_slice hc]
  simp only [sliced,pow_two,expect_mul,mul_expect]
  rw [commute4]
  simp only [primesMass,gapMass,expect_mul,mul_expect]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun y _ => expect_congr rfl fun x _ => ?_
  ring


end
end Linnik2.Meranti.Violet
end
/- MesquiteFares -/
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
omit [NeZero n] in
lemma fee_mix [NeZero r] (hr : r ∣ Q) (a b : ℕ) (A : Point n) :
    fee Q r a b A = 𝔼 i, 𝔼 j, stamp A i * stamp A j * mix2 r a b i j := by
  rw [fee_transit hr,two_mul]
  simp only [mix2,mul_add,expect_add_distrib]
  congr 1
  rw [expect_comm]
  exact expect_congr rfl fun i _ => expect_congr rfl fun j _ => by
    rw [mul_comm (stamp A j)]
    rfl

end
end Linnik2.Meranti.Violet
end
/- MesquiteCoin -/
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
def coin (Q m : ℕ) [NeZero Q] [NeZero m] (e : Label) (A : Point n) : ℝ :=
  (e.coeff:ℝ)*((m:ℝ)*fee Q (e.modn*m) (e.fst*m+e.modn) (e.snd*m+e.modn) A -
    fee Q e.modn e.fst e.snd A)

omit [NeZero n] in
lemma coin_eq (hc : Nat.Coprime 35 m) (hq : 35*m ∣ Q) (e : Label) (A : Point n) :
    coin Q m e A = 𝔼 i, 𝔼 j, stamp A i*stamp A j*
      (twin e (distance 35 i) (distance 35 j)*((m:ℝ)*mark (distance m i) (distance m j)-1)) := by
  have hd := Nat.dvd_trans (Nat.mul_dvd_mul e.dvd (dvd_refl m)) hq
  have he := (left e.modn m).trans hd
  rw [coin,fee_mix hd,fee_mix he]
  simp only [mul_expect,←expect_sub_distrib,fused hc]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  ring

omit [NeZero n] in
theorem removed_total (hp : m.Prime) (hc : Nat.Coprime 35 m) (hq : 35*m ∣ Q) (A : Point n) :
    (1152*(m-1:ℝ)^2)*(Locust.Violet.read A).removed 35 m =
      ∑ j ∈ range 36, coin Q m (key j) A := by
  have hm : 1 < (m:ℝ) := by exact_mod_cast hp.one_lt
  simp only [removed_pair hc,coin_eq hc hq,←expect_sum_comm,mul_expect]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  rw [prime_eq hp,←mul_sum,←sum_mul,←grant]
  field_simp


end
end Linnik2.Meranti.Violet
end
end

/- Yticket -/
section
/- MesquiteAlign -/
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
open Butternut.Myrtle (stride legit ord_group)
structure Aligned (m h : ℕ) : Prop where
  prime : m.Prime
  away : Nat.Coprime 35 m
  good : GBLin.AliasPack.good (35*m) = true
  third : Nat.Coprime 3 (35*m)
  period : stride (35*m) = h

def bits (h : ℕ) := Nat.log2 (h^8)+74

omit [NeZero m] in
lemma Aligned.cleared (ha : Aligned m h) (hw : Wide (3*Q) n)
    (hq : 35*m ∣ Q) [NeZero r] (hr : r ∣ 35*m)
    (a b : ℕ) (hv : (gridPair (bits h) r h a b).valid) :
    2*(normal h:ℝ)*scaled (finRotate n) (fee Q r a b) =
      3*((gridPair (bits h) r h a b).value:ℝ) := by
  let : NeZero (bits h) := ⟨by unfold bits; omega⟩
  have e := (ord_group ha.good ha.third).trans ha.period
  have hh : h ∣ n := by
    rw [←e]
    apply orderOf_dvd_of_pow_eq_one
    have h₁ := hw.cycle.of_dvd (Nat.mul_dvd_mul_left 3 hq)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h₁
  have ht : (2:ZMod (3*r))^h = 1 := by
    have hf : (2:ZMod (3*(35*m)))^h = 1 := by rw [←e,pow_orderOf_eq_one]
    simpa only [map_pow,map_ofNat,map_one] using
      congrArg (down (Nat.mul_dvd_mul_left 3 hr)) hf
  have hp := Nat.pos_of_dvd_of_pos hh (NeZero.pos n)
  rw [fee_eq (hr.trans hq) (ha.third.of_dvd_right hr) ht hh a b hv,mul_div_cancel₀ _ (by
    unfold normal; positivity)]


end
end Linnik2.Meranti.Violet
end
/- MesquiteRedeem -/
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
def margin (h : ℕ) (e : Label) := gridPair (bits h) e.modn h e.fst e.snd
def joinedRate (m h : ℕ) (e : Label) :=
  gridPair (bits h) (e.modn*m) h (e.fst*m+e.modn) (e.snd*m+e.modn)
def sound (m h : ℕ) (e : Label) := (joinedRate m h e).valid && (margin h e).valid
def units (m h : ℕ) (e : Label) :=
  e.coeff * ((m:ℤ)*(joinedRate m h e).value - (margin h e).value)

lemma Aligned.redeem (ha : Aligned m h) (hw : Wide (3*Q) n) (hq : 35*m ∣ Q)
    (e : Label) (hs : sound m h e) :
    2*(normal h:ℝ)*scaled (finRotate n) (coin Q m e) = 3*(units m h e:ℝ) := by
  have he := Bool.and_eq_true _ _ |>.mp hs
  have hd := Nat.mul_dvd_mul e.dvd (dvd_refl m)
  have h₁ := ha.cleared hw hq hd (e.fst*m+e.modn) (e.snd*m+e.modn) he.1
  have h₂ := ha.cleared hw hq ((left e.modn m).trans hd) e.fst e.snd he.2
  unfold coin
  simp only [scale_mul,scale_sub,units,joinedRate,margin,Int.cast_mul,Int.cast_sub,
    Int.cast_natCast]
  linear_combination ((e.coeff:ℝ)*m)*h₁ - (e.coeff:ℝ)*h₂


end
end Linnik2.Meranti.Violet
end
/- MesquiteSpan -/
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
def Interval (m h i j : ℕ) (v : ℤ) : Prop :=
  ∀ F : Label → ℝ, (∀ e, sound m h e → F e = 3*(units m h e:ℝ)) →
    (∑ t ∈ range j, F (key (i+t))) = 3*(v:ℝ)

omit [NeZero m] in
lemma ticket (m h i : ℕ) (v : ℤ)
    (hv : (sound m h (key i) && (units m h (key i) == v)) = true) :
    Interval m h i 1 v := by
  obtain ⟨hs,he⟩ := (Bool.and_eq_true _ _).mp hv
  intro F hf
  rw [sum_range_one,add_zero,hf _ hs,beq_iff_eq.mp he]

omit [NeZero m] in
lemma stackTickets {i j k : ℕ} {a b : ℤ}
    (ha : Interval m h i j a) (hb : Interval m h (i+j) k b) :
    Interval m h i (j+k) (a+b) := by
  intro F hf
  rw [sum_range_add,ha F hf]
  simp only [←Nat.add_assoc i j,hb F hf,Int.cast_add,mul_add]

lemma Aligned.close {v : ℤ} (ha : Aligned m h) (hv : Interval m h 0 36 v)
    (hw : Wide (3*Q) n) (hq : 35*m ∣ Q) :
    scaled (finRotate n) (fun A => (Locust.Violet.read A).removed 35 m) =
      3*(v:ℝ)/(2304*(normal h:ℝ)*(m-1:ℝ)^2) := by
  have e := hv (fun e => 2*(normal h:ℝ)*scaled (finRotate n) (coin Q m e))
    (ha.redeem hw hq)
  have hh' := Butternut.Myrtle.stride_pos ha.good
  rw [ha.period] at hh'
  have hm : 1 < (m:ℝ) := by exact_mod_cast ha.prime.one_lt
  have hn : 0 < (normal h:ℝ) := by unfold normal; positivity
  have hi := congrArg (scaled (finRotate n)) (funext (removed_total ha.prime ha.away hq (n:=n)))
  simp only [scale_mul,scale_sum] at hi
  simp only [zero_add,←mul_sum,←hi] at e
  apply (eq_div_iff (by positivity)).mpr
  rw [←e]
  ring


end
end Linnik2.Meranti.Violet
end
end
