import Mathlib
import Conjectures.Bsd.ClosurePatchUpperBalletAirV4
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests

/- The required conjunction fails already at its first component.
Adapted from King-ty's earlier two-point counterexample to
L-bsd-upper-ss-ballet-run-v4, included here since the allowed imports
for this composite task do not include that result. This argument
does not disprove the separate AirBudget implication. -/

namespace KingTyV4Stitch

/- Counterexample to the exported run statement. There is no constraint
linking PlayV4.vote to the prescribed play increments. Choose the zero
increments and a nonzero vote in a two-point space with the discrete
metric. Reachability preserves the first component, contradicting approach
at tolerance 1/2. We also construct a large scale, so Fit is inhabited. -/

namespace BK

open Conjectures.Bsd.ErUpperMegaA.NSA
open Conjectures.Bsd.ErUpperMegaA.Growth
open Conjectures.Bsd.PatchUpperBalletAirV4.NSA

set_option maxHeartbeats 2000000 in
theorem stdle {x y : ℝ} (h : x ≤ y) : (std x : HReal) ≤ std y := by
  change Scale.stdRingHom x ≤ Scale.stdRingHom y
  rw [← sub_nonneg, ← map_sub, ← Real.sq_sqrt (sub_nonneg.mpr h), map_pow]
  exact sq_nonneg _

set_option maxHeartbeats 2000000 in
theorem stdlt {x y : ℝ} (h : x < y) : (std x : HReal) < std y :=
  lt_of_le_of_ne (stdle h.le) (fun he => h.ne (Scale.stdRingHom.injective he))

set_option maxHeartbeats 2000000 in
theorem res_abs (G : Scale) (x : HReal) : 0 ≤ (resV4 G |x|).val := by
  have key (h : ∃ z ∈ G.coefficient, AlmostEq G.v |x| z) : 0 ≤ h.choose := by
    by_contra! hn
    obtain ⟨n, hle⟩ := (G.coefficientChoice.property.2.1 h.choose
      h.choose_spec.1).2.resolve_left hn.ne
    refine h.choose_spec.2 ⟨n, hle.trans (mul_le_mul_of_nonneg_left ?_ ?_)⟩
    · rw [abs_of_neg hn]
      exact (show -h.choose ≤ |x| - h.choose by
        rw [sub_eq_add_neg]
        exact le_add_of_nonneg_left (abs_nonneg x)).trans (le_abs_self _)
    · exact pow_nonneg (le_trans (by norm_num : (0 : HReal) ≤ 2) (le_max_left _ _)) _
  unfold resV4
  by_cases h : ModV4 G |x|
  · erw [dite_eq_left h]
    exact key _
  · erw [dite_eq_right h]
    exact le_refl _

end BK

namespace BK

open Conjectures.Bsd.ErUpperMegaA.NSA
open Conjectures.Bsd.ErUpperMegaA.Growth
open Conjectures.Bsd.ErUpperMegaA.ScaleSeq
open Conjectures.Bsd.PatchUpperBalletAirV4.NSA
open Conjectures.Bsd.PatchUpperBalletAirV4.BalletV4

noncomputable section

/- The metric is discrete. The play starts at false and all applied increments
   vanish. The vote, which is independent of those increments, is true. -/
def sig (G : Scale) : Conjectures.Bsd.ErUpperMegaA.HX.Sig G :=
  ⟨std Unit, 1, zero_lt_one⟩

def space (G : Scale) : SpaceObjV4 G (sig G) where
  Carrier := std Unit
  dim := max 0 (resV4 G G.v⁻¹)
  dim_nonneg := le_max_left _ _
  volumeUnit := 0
  mass := 0
  Sub := Unit
  Flag := Bool
  Aut := Unit
  cut _ _ := ()
  subDim _ := 0
  subLe _ _ := True
  subInf _ _ := ()
  subTop := ()
  subBot := ()
  subDelta _ _ := 0
  subLeak _ _ := 0
  box _ _ := True
  nd a b := if a = b then 0 else 1
  npair _ _ := 0
  ntail _ _ _ := 0
  ntr _ := 0
  fits _ _ := True
  scaleFlag t b := if t = 0 then false else b
  addFlag a b := a || b
  segFlag a _ _ := a
  moveAut _ b := b
  autOne := ()
  autMul _ _ := ()
  autInv _ := ()
  zeroFlag := false
  unitPt _ := (0,0)
  zero_box _ _ := trivial
  box_mono _ _ _ _ _ := trivial
  nd_nonneg a b := by
    change (0 : G.R) ≤ (if a = b then 0 else 1)
    split <;> simp
  nd_self f := by rw [if_pos rfl]; rfl
  nd_eq_zero a b := by
    by_cases h : a = b
    · exact fun _ => h
    · rw [if_neg h]
      exact fun e => (one_ne_zero (show (1:HReal) = 0 from e)).elim
  nd_symm a b := by cases a <;> cases b <;> rfl
  nd_triangle a b c := by
    change (if a = c then 0 else 1 : G.R) ≤
      (if a = b then 0 else 1 : G.R) + (if b = c then 0 else 1 : G.R)
    cases a <;> cases b <;> cases c <;> norm_num
  moveAut_one _ := rfl
  moveAut_mul _ _ _ := rfl
  moveAut_inv_left _ _ := rfl
  moveAut_inv_right _ _ := rfl
  moveAut_nd _ _ _ := rfl
  addFlag_zero a := by cases a <;> rfl
  zero_addFlag a := by cases a <;> rfl
  addFlag_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  scaleFlag_one a := if_neg one_ne_zero
  scaleFlag_zero _ := if_pos rfl
  segFlag_self _ _ := rfl
  subDim_nonneg _ := le_rfl
  subDim_bot := rfl
  subLe_refl _ := trivial
  subLe_trans _ _ _ _ _ := trivial
  subLe_antisymm _ _ _ _ := Subsingleton.elim _ _
  subBot_le _ := trivial
  le_subTop _ := trivial
  cut_antitone _ _ _ _ := trivial

def recp : RecipeV4 :=
  ⟨false, 1, 1/10, le_rfl, fun _ => rfl, by norm_num, le_rfl, 5, by norm_num⟩

def strip : StripV4 :=
  ⟨0, 1/10, 1, 1, 2000, 1, by norm_num, le_rfl, by norm_num,
    by norm_num, by norm_num, Or.inl rfl⟩

def play (G : Scale) : PlayV4 recp strip 0 (space G) where
  P := false
  y := ⟨false, fun _ => false⟩
  x := ⟨false, fun _ => false⟩
  M _ := ()
  vote _ := true
  sorted _ _ := (false, false)
  setting _ _ _ _ := False
  shake _ _ := (false, false)
  dip _ _ _ _ := (false, false)
  rampAmt _ := 0
  dip_cancel _ _ _ _ := rfl

set_option maxHeartbeats 2000000 in
theorem tiny_zero : Much (2:HReal) 0 1 := by
  rintro ⟨n,h⟩
  rw [abs_one, abs_zero, mul_zero] at h
  exact (not_le.mpr zero_lt_one) h

set_option maxHeartbeats 2000000 in
theorem gate (G : Scale) (j : ℕ) :
    (play G).Gate j (false, false) := by
  refine ⟨⟨trivial,trivial⟩, fun _ => ?_, fun _ _ _ _ h _ => False.elim h⟩
  change Much (2:HReal) (max (((0:G.R)+0).val - ((0:G.R)+0).val) 0) 1
  rw [sub_self, max_self]
  exact tiny_zero

set_option maxHeartbeats 2000000 in
theorem fit (G : Scale) (hG : Scale.lt (QS 400000) G) :
    FitV4 (play G) (1 : G.R) 1 := by
  have hd : 0 ≤ deltaV4 strip recp := by
    unfold deltaV4
    positivity
  have eq : AlmostEq (2:HReal) 0 0 := by
    unfold AlmostEq
    rw [sub_zero]
    exact tiny_zero
  have le {w : HReal} (h : 0 ≤ w) : AlmostLE 2 0 w := by
    unfold AlmostLE
    rw [max_eq_right (sub_nonpos.mpr h)]
    exact tiny_zero
  refine ⟨⟨0, by simp⟩, hG,
    (show resV4 G G.v⁻¹ ≤ max 0 _ from le_max_right _ _), ?_, ?_, le_rfl⟩
  · exact ⟨trivial, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => tiny_zero,
      fun _ _ => tiny_zero, (show (0:HReal) < 1 from zero_lt_one)⟩
  · refine ⟨⟨0, le_rfl, zero_le_one, ?_⟩, ?_, ?_, ?_⟩
    · intro u v _ _
      rw [zero_mul]
      change AlmostEq (2:HReal) 0 ((0:HReal) * _)
      rw [zero_mul]
      exact eq
    · intro s c hs hc
      have h : (0:HReal) ≤ std (deltaV4 strip recp * (1 / (1 + c)^2)) :=
        stdle (x := 0) (by positivity)
      exact ⟨h,h⟩
    · intro u v _ _
      exact le (mul_nonneg (stdle (x := 0) (by positivity)) (res_abs G (u-v)))
    · intro j hj
      change (0:HReal) ^ 2 - 0 ^ 2 ≤ std (1 * deltaV4 strip recp ^ 2)
      rw [sub_self]
      exact stdle (x := 0) (by positivity)

set_option maxHeartbeats 2000000 in
theorem impossible (G : Scale) (hG : Scale.lt (QS 400000) G)
    (h : BalletRunTheoremV4) : False := by
  obtain ⟨S,hs⟩ := h (play G) (fit G hG)
  let r : RunIdxV4 recp := ⟨0, Nat.zero_lt_one⟩
  let reach : ℝ → (prodObjV4 (space G) (space G)).Flag → Prop :=
    fun _ X => X.1 = (false : Bool)
  have ho : reach 0 (openingV4 (play G) S r) := by
    change (false || (if (std (0:ℝ) : HReal) = 0 then false else false)) = false
    simp
  have hz : SpanV4 (prodObjV4 (space G) (space G))
      (openingV4 (play G) S r) (openingV4 (play G) S r) 0 := by
    unfold SpanV4
    rw [SpaceObjV4.nd_self]
    exact le_rfl
  have ht (t d : ℝ) (_ : 0 ≤ t) (_ : 0 < d) (_ : t+d ≤ strip.C)
      (X : (prodObjV4 (space G) (space G)).Flag) (hx : reach t X) :
      reach (t+d) ((play G).tick r (false,false) t d X) := by
    change ((((X.1 || (if _ then false else false)) || false) ||
        (if _ then false else false)) || false) = false
    change (X.1 : Bool) = false at hx
    simp [hx]
  obtain ⟨X,hx,he⟩ := hs.approach r (false,false) (gate G _) reach
    ⟨_,ho,hz⟩ (fun _ _ _ _ he => he) ht (1/2) (by norm_num)
  have hd := (space G).nd_nonneg X.2 (endingV4 (play G) S r).2
  have hl : ((space G).nd X.1 (endingV4 (play G) S r).1).val ≤ std (1/2 : ℝ) :=
    le_trans (le_add_of_nonneg_right hd) he
  have hf : (show Bool from X.1) ≠ true := by
    exact fun e => Bool.false_ne_true ((show (show Bool from X.1) = false from hx).symm.trans e)
  change (if (show Bool from X.1) = true then (0:G.R) else 1).val ≤ _ at hl
  rw [if_neg hf] at hl
  exact (not_le.mpr (stdlt (x := 1/2) (y := 1) (by norm_num))) hl

end
end BK

open Conjectures.Bsd.ErUpperMegaA.NSA
open Conjectures.Bsd.ErUpperMegaA.Growth
open Conjectures.Bsd.ErUpperMegaA.ScaleSeq

namespace LargeScale64

open Filter ShelfModel

private noncomputable def mid (a b : ℝ) : ℝ :=
  a ^ Nat.findGreatest (fun k => a ^ (k*k) < b) ⌊b⌋₊

set_option maxHeartbeats 2000000 in
private theorem mid_spec {a b : ℝ} (ha : 2 ≤ a) (n : ℕ)
    (h : a ^ ((n+1)*(n+1)) < b) :
    a ^ n < mid a b ∧ (mid a b)^n < b := by
  have ha' : 1 < a := by linarith
  have hlt : ((n+1 : ℕ) : ℝ) ≤ 2 ^ (n+1) := by
    exact_mod_cast (show n+1 < 2 ^ (n+1) from Nat.lt_two_pow_self).le
  have hbound : n+1 ≤ ⌊b⌋₊ := by
    apply Nat.le_floor
    exact hlt.trans ((pow_le_pow_left₀ (by norm_num) ha _).trans
      ((pow_le_pow_right₀ ha'.le (Nat.le_mul_of_pos_right _ (by omega))).trans h.le))
  let k := Nat.findGreatest (fun i => a ^ (i*i) < b) ⌊b⌋₊
  have hk : n + 1 ≤ k := Nat.le_findGreatest hbound h
  have hk' : a ^ (k*k) < b := Nat.findGreatest_spec (P := fun i => a ^ (i*i) < b) hbound h
  change a ^ n < a ^ k ∧ (a ^ k)^n < b
  refine ⟨pow_lt_pow_right₀ ha' hk, ?_⟩
  rw [← pow_mul]
  exact lt_of_le_of_lt (pow_le_pow_right₀ ha'.le (Nat.mul_le_mul_left k (by omega))) hk'

set_option maxHeartbeats 2000000 in
private theorem pow_lt {a b : HReal} {f g : World → ℝ}
    (ha : hyVal a = ↑f) (hb : hyVal b = ↑g) (n : ℕ) :
    a ^ n < b ↔ ∀ᶠ w in full, f w ^ n < g w := by
  have hrev : b ≤ a ^ n ↔ ∀ᶠ w in full, g w ≤ f w ^ n := by
    change hyVal b ≤ hyVal (hyLift1 (fun t : ℝ => t ^ n) a) ↔ _
    rw [hyVal_lift1, ha, hb, Germ.map_coe]
    exact Germ.coe_le
  rw [← not_le, hrev]
  refine ⟨fun h => ?_, fun h hn => ?_⟩
  · have hn : ∀ᶠ w in full, ¬ g w ≤ f w ^ n :=
      (uf.mem_or_compl_mem {w | g w ≤ f w ^ n}).resolve_left h
    exact hn.mono fun _ => lt_of_not_ge
  · obtain ⟨w, hw, hw'⟩ := (h.and hn).exists
    exact hw.not_ge hw'

set_option maxHeartbeats 2000000 in
private theorem interpolate (a b : HReal) (ha : 2 ≤ a)
    (hab : ∀ n : ℕ, a ^ n < b) :
    ∃ y : HReal, ∀ n : ℕ, a ^ n < y ∧ y ^ n < b := by
  let y := hyLift2 mid a b
  refine ⟨y, ?_⟩
  induction hf : hyVal a using Germ.inductionOn with
  | _ f =>
    induction hg : hyVal b using Germ.inductionOn with
    | _ g =>
      have hy : hyVal y = ↑(fun w => mid (f w) (g w)) := by
        unfold y
        rw [hyVal_lift2, hf, hg]
        rfl
      have ha' : ∀ᶠ w in full, (2 : ℝ) ≤ f w := by
        change hyVal (std (2 : ℝ)) ≤ hyVal a at ha
        rw [hf] at ha
        exact Germ.coe_le.mp ha
      intro n
      have hm := (pow_lt hf hg ((n+1)*(n+1))).mp (hab _)
      rw [pow_lt hf hy, pow_lt hy hg]
      exact ⟨(ha'.and hm).mono fun _ h => (mid_spec h.1 n h.2).1,
        (ha'.and hm).mono fun _ h => (mid_spec h.1 n h.2).2⟩

set_option maxHeartbeats 2000000 in
private theorem trans {x y z : HReal} (h : Grow x y 1) (h' : Grow y z 1) :
    Grow x z 1 := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  refine ⟨(m+1)*n, ?_⟩
  rw [abs_one, mul_one] at hm hn ⊢
  have hx : (2 : HReal) ≤ max 2 |x| := le_max_left _ _
  have hx' : (1 : HReal) ≤ max 2 |x| := by linarith
  rw [pow_mul]
  apply hn.trans
  apply pow_le_pow_left₀ (by positivity)
  exact max_le (hx.trans (le_self_pow₀ hx' (Nat.succ_ne_zero _)))
    (hm.trans (pow_le_pow_right₀ hx' (Nat.le_succ _)))

set_option maxHeartbeats 2000000 in
private theorem out_v (A : Scale) : Grow A.cls.out A.v 1 := by
  refine ⟨1, ?_⟩
  rw [abs_one, mul_one, pow_one, Scale.v]
  split
  · rw [abs_of_pos (by norm_num : 0 < (2 : HReal))]
    exact le_max_left _ _
  · rw [abs_of_nonneg (by positivity)]

set_option maxHeartbeats 2000000 in
private theorem v_out (A : Scale) : Grow A.v A.cls.out 1 := by
  unfold Scale.v
  split
  next h =>
    exact (Quotient.exact ((Quotient.out_eq A.cls).trans h)).1
  next =>
    refine ⟨1, ?_⟩
    rw [abs_one, mul_one, pow_one, abs_of_nonneg (by positivity : (0 : HReal) ≤ max 2 |A.cls.out|)]
    exact (le_max_right _ _).trans (le_max_right _ _)

set_option maxHeartbeats 2000000 in
theorem larger (A : Scale) : ∃ G : Scale, Scale.lt A G := by
  have hb : ∀ n : ℕ, (max 2 |A.cls.out|)^n < |horizonH| := by
    intro n
    exact lt_of_not_ge fun hn => A.bound ⟨n, by simpa only [abs_one, mul_one] using hn⟩
  obtain ⟨y, hy⟩ := interpolate (max 2 |A.cls.out|) |horizonH| (le_max_left _ _) hb
  have hy2 : (2 : HReal) ≤ y := by
    have ht := (hy 1).1
    rw [pow_one] at ht
    exact (le_max_left _ _).trans ht.le
  have hyabs : |y| = y := abs_of_nonneg (by linarith)
  have hyh : BelowHorizon y := by
    rintro ⟨n, hn⟩
    rw [abs_one, mul_one, hyabs, max_eq_right hy2] at hn
    exact (hy n).2.not_ge hn
  let c := Quotient.mk scaleSetoid y
  have hc : Grow y c.out 1 ∧ Grow c.out y 1 := Quotient.exact (Quotient.out_eq c)
  let G : Scale := ⟨c, fun hg => hyh (trans hc.1 hg)⟩
  refine ⟨G, ?_⟩
  intro h
  obtain ⟨n, hn⟩ := trans (trans (trans (out_v A) h) (v_out G)) hc.2
  rw [abs_one, mul_one, hyabs] at hn
  exact (hy n).1.not_ge hn

end LargeScale64

set_option maxHeartbeats 2000000 in
theorem Large64 : ∃ G : Scale, Scale.lt (QS 400000) G :=
  LargeScale64.larger _


theorem obstruction (P : Prop) :
    ¬ (Conjectures.Bsd.PatchUpperBalletAirV4.BalletV4.BalletRunTheoremV4 ∧ P) := by
  obtain ⟨G, hG⟩ := Large64
  exact fun hb => BK.impossible G hG hb.1

end KingTyV4Stitch

theorem Conjectures.Cuts.Refute66f12cd1fd853070d3a1ca2d : ¬ (Conjectures.Bsd.PatchUpperBalletAirV4.Stitch.BalletAndAirBudgetV4) := by
  unfold Conjectures.Bsd.PatchUpperBalletAirV4.Stitch.BalletAndAirBudgetV4
  exact KingTyV4Stitch.obstruction _
