import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega

open Conjectures.Bsd.RcSqVfMega
open Conjectures.Bsd.RcSqVfMega.NSA
open Conjectures.Bsd.RcSqVfMega.Growth
open Conjectures.Bsd.RcSqVfMega.Pas
open Filter

private theorem close_gaps {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {g x y a b r s : K} (h : AlmostEq g a x) (k : AlmostEq g b y)
    (l : AlmostLE g r s) (e : a-b ≤ r-s) : AlmostLE g x y := by
  let c := max 2 |g|
  have hc : 2 ≤ c := le_max_left _ _
  have hp : 0 < c := by linarith
  rintro ⟨n,hn⟩
  have hu {v : K} (hv : Much g v 1) : c^n*|v| < 1/3 := by
    have h' : c^(n+2)*|v| < 1 :=
      lt_of_not_ge fun h₀ => hv ⟨n+2,by rw [abs_one]; exact h₀⟩
    rw [pow_add,mul_right_comm] at h'
    have ht : 3 ≤ c^2 := by nlinarith
    linarith only [h',mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ c^n*|v|)]
  have bound : |max (x-y) 0| ≤ |a-x| + |b-y| + |max (r-s) 0| := by
    rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg (le_max_right (r-s) (0:K))]
    apply max_le
    · linarith only [e,neg_le_abs (a-x),le_abs_self (b-y),le_max_left (r-s) (0:K)]
    · exact add_nonneg (by positivity) (le_max_right _ _)
  have hs := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ c^n)
  rw [abs_one] at hn
  change 1 ≤ c^n * _ at hn
  linarith only [hn,hs,hu h,hu k,hu l]

private theorem arcAdd (a b : HInt) : ofHInt (a+b) = ofHInt a + ofHInt b := by
  induction a using Germ.inductionOn with | _ a =>
  induction b using Germ.inductionOn with | _ b =>
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun n => Int.cast_add (R := ℝ) (a n) (b n)

private theorem arcMul (a b : HInt) : ofHInt (a*b) = ofHInt a * ofHInt b := by
  induction a using Germ.inductionOn with | _ a =>
  induction b using Germ.inductionOn with | _ b =>
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun n => Int.cast_mul (α := ℝ) (a n) (b n)

private theorem arcNeg (a : HInt) : ofHInt (-a) = -ofHInt a := by
  induction a using Germ.inductionOn with | _ a =>
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun n => Int.cast_neg (R := ℝ) (a n)

private theorem arcRoot {a : HInt} (ha : 0 < a) :
    hsqrt (ofHInt a) * hsqrt (ofHInt a) = ofHInt a := by
  induction a using Germ.inductionOn with | _ a =>
  have h : ∀ᶠ n in filt, 0 < a n := Germ.coe_lt.mp ha
  apply Germ.coe_eq.mpr
  filter_upwards [h] with n hn
  exact Real.mul_self_sqrt (show (0:ℝ) ≤ (a n : ℝ) by exact_mod_cast hn.le)

theorem Conjectures.Bsd.ClosureRcPasDeltaSpanRecurrence : (
∀ [Conjectures.Bsd.RcSqVfMega.Pas.DeltaSpanAPI], Conjectures.Bsd.RcSqVfMega.Pas.DeltaEnergyTheory ∧ Conjectures.Bsd.RcSqVfMega.Pas.SpanDeepenTheory ∧ Conjectures.Bsd.RcSqVfMega.Pas.RotorRecurrenceTheory
) := by
  intro _
  refine ⟨fun D _ _ h k => D.slice_eq h k,?_,?_⟩
  · intro G S
    obtain ⟨T,U,ha,hb,_,hle,hgap⟩ := S.steep_gap
    apply close_gaps S.climbedIn S.climbedOut hle
    rw [← ha,← hb,← sub_div]
    rw [← ha,← hb] at hgap
    exact hgap
  · intro X r h
    constructor
    · intro j _ k l
      simp only [Rotor.arc,arcAdd,arcNeg,add_mul,neg_mul,and_self]
    · intro j hj k
      have hj' : r.has (j+1) := hj.imp_left fun h => by omega
      unfold Rotor.arc
      rw [show j+2 = j+1+1 by ring,h.step_next (j+1) hj',h.step_next j hj,
        ← mul_assoc (hsqrt _) (hsqrt _),arcRoot h.p_pos,arcMul]
      ring
