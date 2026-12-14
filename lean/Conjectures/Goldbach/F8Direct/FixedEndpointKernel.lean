import Conjectures.Goldbach.F8Direct.EMPowerTrig
import Conjectures.Goldbach.F8Direct.FixedSqrtTable
import Conjectures.Goldbach.F8Direct.FixedAutoIntervals

namespace F8Direct.FixedEndpoint
open FixedPoint
noncomputable section

structure Box where
  re : Bounds
  im : Bounds
deriving DecidableEq

def Encloses (b : Box) (z : ℂ) : Prop :=
  Contains FixedConstants.scale b.re z.re ∧ Contains FixedConstants.scale b.im z.im

def boxAdd (a b : Box) : Box :=
  ⟨FixedAutoIntervals.addBounds a.re b.re,FixedAutoIntervals.addBounds a.im b.im⟩
def boxNeg (b : Box) : Box :=
  ⟨FixedTrigReduction.negate b.re,FixedTrigReduction.negate b.im⟩
def boxSub (a b : Box) : Box := boxAdd a (boxNeg b)

theorem box_add_sound {a b : Box} {z w : ℂ} (hz : Encloses a z) (hw : Encloses b w) :
    Encloses (boxAdd a b) (z+w) := by
  exact ⟨add_sound hz.1 hw.1 ⟨le_rfl,le_rfl⟩,add_sound hz.2 hw.2 ⟨le_rfl,le_rfl⟩⟩

theorem box_neg_sound {b : Box} {z : ℂ} (hz : Encloses b z) : Encloses (boxNeg b) (-z) := by
  exact ⟨neg_sound hz.1,neg_sound hz.2⟩

theorem box_sub_sound {a b : Box} {z w : ℂ} (hz : Encloses a z) (hw : Encloses b w) :
    Encloses (boxSub a b) (z-w) := by
  simpa only [boxSub,sub_eq_add_neg] using box_add_sound hz (box_neg_sound hw)

def boxMul (a b : Box) : Box :=
  ⟨FixedAutoIntervals.addBounds (FixedAutoIntervals.mulBounds a.re b.re)
      (FixedTrigReduction.negate (FixedAutoIntervals.mulBounds a.im b.im)),
    FixedAutoIntervals.addBounds (FixedAutoIntervals.mulBounds a.re b.im)
      (FixedAutoIntervals.mulBounds a.im b.re)⟩

def BoxMulCheck (a b : Box) : Prop :=
  MulCheck FixedConstants.scale a.re b.re (FixedAutoIntervals.mulBounds a.re b.re) ∧
  MulCheck FixedConstants.scale a.im b.im (FixedAutoIntervals.mulBounds a.im b.im) ∧
  MulCheck FixedConstants.scale a.re b.im (FixedAutoIntervals.mulBounds a.re b.im) ∧
  MulCheck FixedConstants.scale a.im b.re (FixedAutoIntervals.mulBounds a.im b.re)

instance (a b : Box) : Decidable (BoxMulCheck a b) := by
  unfold BoxMulCheck
  infer_instance

theorem box_mul_sound {a b : Box} {z w : ℂ} (hz : Encloses a z) (hw : Encloses b w)
    (hc : BoxMulCheck a b) : Encloses (boxMul a b) (z*w) := by
  have hrr := mul_sound FixedConstants.scale_pos hz.1 hw.1 hc.1
  have hii := mul_sound FixedConstants.scale_pos hz.2 hw.2 hc.2.1
  have hri := mul_sound FixedConstants.scale_pos hz.1 hw.2 hc.2.2.1
  have hir := mul_sound FixedConstants.scale_pos hz.2 hw.1 hc.2.2.2
  constructor
  · simpa only [Complex.mul_re,sub_eq_add_neg] using
      add_sound hrr (neg_sound hii) (c := (boxMul a b).re) ⟨le_rfl,le_rfl⟩
  · exact add_sound hri hir ⟨le_rfl,le_rfl⟩

theorem sqrt_from_checked_block {es : List (Nat × Bounds)} {n : Nat} {b : Bounds}
    (checked : es.all (fun e => decide (InvSqrtCheck FixedConstants.scale e.1 e.2)) = true)
    (member : (n,b) ∈ es) : Contains FixedConstants.scale b (Real.sqrt (n:ℝ))⁻¹ := by
  have h := List.all_eq_true.mp checked (n,b) member
  exact inverse_sqrt_sound FixedConstants.scale_pos (of_decide_eq_true h)

theorem endpoint_power_box {n : Nat} (hn : 0 < n) {root c s re prod : Bounds}
    (hroot : Contains FixedConstants.scale root (Real.sqrt (n:ℝ))⁻¹)
    (hcos : Contains FixedConstants.scale c (Real.cos (1000*Real.log (n:ℝ))))
    (hsin : Contains FixedConstants.scale s (Real.sin (1000*Real.log (n:ℝ))))
    (hr : MulCheck FixedConstants.scale root c re)
    (hi : MulCheck FixedConstants.scale root s prod) :
    Encloses ⟨re,FixedTrigReduction.negate prod⟩ (EM10.horizontalPower (n:ℝ) (1/2)) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [EM10.horizontalPower_endpoint_re hnR]
    exact mul_sound FixedConstants.scale_pos hroot hcos hr
  · rw [EM10.horizontalPower_endpoint_im hnR]
    exact neg_sound (mul_sound FixedConstants.scale_pos hroot hsin hi)

def value (n : Nat) : ℂ := EM10.horizontalPower (n:ℝ) (1/2)

def paired (m : Nat) : ℂ := value (3*m+1)-value (3*m+2)

def blockValue (start count : Nat) : ℂ :=
  ((List.range' start count).map paired).sum

def sumBoxes : List Box → Box
  | [] => ⟨⟨0,0⟩,⟨0,0⟩⟩
  | b::bs => boxAdd b (sumBoxes bs)

theorem zero_box : Encloses (sumBoxes []) 0 := by simp [Encloses,Contains,sumBoxes]

theorem sum_sound {bs : List Box} {zs : List ℂ}
    (h : List.Forall₂ Encloses bs zs) : Encloses (sumBoxes bs) zs.sum := by
  induction h with
  | nil => exact zero_box
  | cons h hs ih => exact box_add_sound h ih

theorem block_append (a b start : Nat) :
    blockValue start (a+b) = blockValue start a + blockValue (start+a) b := by
  simp only [blockValue,← List.range'_append_1,List.map_append,List.sum_append]

theorem range_sum (f : Nat → ℂ) (n : Nat) :
    ((List.range n).map f).sum = ∑ m ∈ Finset.range n, f m := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ,Finset.sum_range_succ,ih]

theorem finite_eq_block : EM10.finiteCharacter (1/2) = blockValue 0 400 := by
  unfold EM10.finiteCharacter blockValue paired value
  rw [← List.range_eq_range',range_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]

end
end F8Direct.FixedEndpoint
