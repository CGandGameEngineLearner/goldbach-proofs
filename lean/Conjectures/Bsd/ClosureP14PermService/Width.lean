import Mathlib
import Conjectures.Bsd.ClosureP14PermService.Estimates
import Conjectures.Bsd.ClosureP14PermService.Decomposition

noncomputable section

/- Relate sign displacement to width and obtain a common lower bound after soft projection. -/

section P14Majorant

namespace Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

variable [LinearOrder ι] [C.Length] [C.Complete]

theorem via_gradeFlag (i : ι) :
    Via 1 (fun U => s.gradeCut U i) (fun x => s.gradeFlag x i) where
  nonneg := zero_le_one
  bot := s.gradeCut_bot i
  top := s.gradeCut_full i
  gap_f _ _ := (s.gap_gradeCut_le ..).trans (one_mul _).ge
  eq _ := rfl

theorem atCut_gradeFlag (x : s.total.Flag) (i : ι) (t : ℝ) :
    (s.gradeFlag x i).atCut t = s.gradeCut (x.atCut t) i :=
  (s.via_gradeFlag i).cut x t

theorem atCut_gradedFlag (x : s.total.Flag) (t : ℝ) :
    (s.gradedFlag x).atCut t = s.gradedCut (x.atCut t) := by
  rw [gradedFlag, atCut_boxFlag, gradedCut]
  exact congrArg s.box (funext fun i => s.atCut_gradeFlag x i t)

theorem via_gradedFlag :
    ViaGrade 1 s.gradedCut s.gradedFlag where
  nonneg := zero_le_one
  bot := by rw [← s.box_bot, gradedCut_box]
  top := by rw [← s.box_full, gradedCut_box]
  gap_f h _ := (s.gap_gradedCut h _).trans (one_mul _).ge
  eq x := (Cut.ofCuts_eq fun t => (s.atCut_gradedFlag x t).symm).symm
  len_f h := (s.len_gradedCut h).trans (one_mul _).symm

theorem gradeFlag_boxFlag (x : ∀ i, (s.part i).Flag) :
    s.gradeFlag (s.boxFlag x) = x :=
  funext fun i => atCut_ext fun t => by
    rw [atCut_gradeFlag, atCut_boxFlag]
    exact s.gradeCut_box (fun i => (cut (x i) t).2) i

theorem gradedFlag_boxFlag (x : ∀ i, (s.part i).Flag) :
    s.gradedFlag (s.boxFlag x) = s.boxFlag x := by
  rw [gradedFlag, gradeFlag_boxFlag]

theorem gradedFlag_chargeFlag (c : ι → ℝ) :
    s.gradedFlag (s.chargeFlag c) = s.chargeFlag c :=
  s.gradedFlag_boxFlag _

theorem pair_charge_le (x : s.total.Flag) (c : ι → ℝ) :
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair x (s.chargeFlag c) ≤ Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (s.gradedFlag x) (s.chargeFlag c) := by
  simpa only [gradedFlag_chargeFlag, one_mul] using
    s.via_gradedFlag.le_pair_map x (s.chargeFlag c)

theorem displ_gradedFlag_charge (x : s.total.Flag) {c : ι → ℝ} (hc : Antitone c) :
    displ (s.gradedFlag x) (s.chargeFlag c) = displ x (s.chargeFlag c) := by
  refine strike_ext (displ_int ..) (displ_int ..) fun a => ?_
  rw [displ_call, displ_call, call, call, ← integral_gap_cut, ← integral_gap_cut]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [cut_shift, cut_shift]
  change gap ((s.chargeFlag c).atCut t) ((s.gradedFlag x).atCut (t - a)) =
    gap ((s.chargeFlag c).atCut t) (x.atCut (t - a))
  have lo : IsLowerSet {i | t ≤ c i} := fun _ _ h hi => le_trans hi (hc h)
  rw [atCut_chargeFlag, atCut_gradedFlag, gap_eq, gap_eq, inf_comm,
    s.len_gradedCut_inf_mask _ lo, inf_comm]

theorem dist_gradedFlag_charge (x : s.total.Flag) {c : ι → ℝ} (hc : Antitone c) :
    dist (s.gradedFlag x) (s.chargeFlag c) = dist x (s.chargeFlag c) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← area_bt, ← displ_area,
    s.displ_gradedFlag_charge x hc, displ_area, area_bt]

theorem pair_gradedFlag_charge (x : s.total.Flag) {c : ι → ℝ} (hc : Antitone c) :
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (s.gradedFlag x) (s.chargeFlag c) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair x (s.chargeFlag c) := by
  have h := congrArg (· ^ 2) (s.dist_gradedFlag_charge x hc)
  rw [dist_sq_eq, dist_sq_eq, s.via_gradedFlag.size_map_sq] at h
  linarith

theorem gradedFlag_cadd (x : s.total.Flag) {c : ι → ℝ} (hc : Antitone c) :
    s.gradedFlag (cadd x (s.chargeFlag c)) = cadd (s.gradedFlag x) (s.chargeFlag c) := by
  rw [s.via_gradedFlag.map_cadd, gradedFlag_chargeFlag]
  rw [gradedFlag_chargeFlag, s.dist_gradedFlag_charge x hc, one_mul]

theorem gradeFlag_reindex {κ : Type*} [Finite κ] [LinearOrder κ]
    (e : κ ≃o ι) (x : s.total.Flag) (i : κ) :
    (s.reindex e.toEquiv).gradeFlag x i = s.gradeFlag x (e i) :=
  atCut_ext fun t => ((s.reindex e.toEquiv).atCut_gradeFlag x i t).trans
    ((s.gradeCut_reindex e (x.atCut t) i).trans (s.atCut_gradeFlag x (e i) t).symm)

theorem gradeFlag_cadd (x : s.total.Flag) {c : ι → ℝ} (hc : Antitone c) (i : ι) :
    s.gradeFlag (cadd x (s.chargeFlag c)) i = shift (s.gradeFlag x i) (c i) := by
  rw [← cadd_anchor]
  have h := s.gradedFlag_cadd x hc
  unfold gradedFlag chargeFlag at h
  rw [← boxFlag_cadd, boxFlag_inj] at h
  exact h i

end Conjectures.Bsd.SeedC03.Sheet.Stack

namespace Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*}

variable [Fintype ι] (s : C.Stack ι) [LinearOrder ι] [C.Length] [C.Complete]

def toGr (A : Set.Iic s.total.full) : s.Gr :=
  fun i => ⟨s.gradeCut A i, s.gradeCut_le_full ..⟩

theorem grade_toGr : Grade 1 s.toGr where
  nonneg := zero_le_one
  top := funext fun i => Subtype.ext (s.gradeCut_full i)
  mono := fun _ _ h => s.gradeCut_mono h
  len_eq A := by
    have h : len (s.ungrade (s.toGr A)) = len A := s.len_gradedCut A.2
    rw [s.embed_ungrade.len_eq, one_mul] at h
    rw [h, one_mul]

theorem pushF_toGr (x : s.total.Flag) :
    pushF s.toGr x = WProd.join (s.gradeFlag x) :=
  cut_ext fun t => by
    rw [s.grade_toGr.toPush.cut_pushF, WProd.cut_join]
    exact funext fun i => Subtype.ext (s.atCut_gradeFlag x i t).symm

variable (x y : s.total.Flag)

theorem pair_chargeFlag_eq {c : ι → ℝ} (hc : Antitone c) :
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair x (s.chargeFlag c) = ∑ i, c i * len (s.gradeFlag x i) := by
  rw [← s.pair_gradedFlag_charge x hc, gradedFlag, pair_chargeFlag]

theorem sum_len_gradeFlag : ∑ i, len (s.gradeFlag x i) = len x := by
  simpa only [gradedFlag, len_boxFlag, one_mul] using s.via_gradedFlag.len_map x

theorem pair_chargeFlag_le (c : ι → ℝ) :
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair x (s.chargeFlag c) ≤ ∑ i, c i * len (s.gradeFlag x i) := by
  simpa only [gradedFlag, pair_chargeFlag] using s.pair_charge_le x c

theorem le_sum_pair_gradeFlag : Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair x y ≤ ∑ i, Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (s.gradeFlag x i) (s.gradeFlag y i) := by
  simpa only [gradedFlag, pair_boxFlag, one_mul] using s.via_gradedFlag.le_pair_map x y

theorem sum_dist_gradeFlag :
    ∑ i, dist (s.gradeFlag x i) (s.gradeFlag y i) ^ 2 ≤ dist x y ^ 2 := by
  simpa only [gradedFlag, dist_boxFlag_sq, one_mul] using s.via_gradedFlag.dist_map_sq_le x y

theorem sum_size_gradeFlag : ∑ i, size (s.gradeFlag x i) ^ 2 = size x ^ 2 := by
  simpa only [gradedFlag, size_boxFlag_sq, one_mul] using s.via_gradedFlag.size_map_sq x

theorem sum_displ_gradeFlag : ∑ i, displ 0 (s.gradeFlag x i) = displ 0 x := by
  rw [← displ_boxFlag, boxFlag_zero, ← gradedFlag,
    s.via_gradedFlag.marginal_map, ENNReal.ofReal_one, one_smul]

theorem blocks_grade_eq (A : Set.Iic s.total.full) :
    s.blocks.grade A = s.ungrade (s.toGr A) :=
  eq_of_forall_ge_iff fun B => by
    rw [Blocks.grade, Blocks.glue, iSup_le_iff]
    change _ ↔ s.box (s.gradeCut A) ≤ B
    rw [box_le_iff]
    refine forall_congr' fun i => ?_
    change (s.blocks.block i : C.Cut) ⊓
      ((s.blocks.mask (Set.Iio i) : C.Cut) ⊔ (A : C.Cut)) ≤ B ↔ _
    rw [coe_block, mask_singleton, coe_mask, map_inc_gradeCut]

theorem coe_blocks_grade (A : Set.Iic s.total.full) :
    (s.blocks.grade A : C.Cut) = s.gradedCut A := by
  rw [blocks_grade_eq]
  rfl

theorem cut_gradedFlag (t : ℝ) :
    cut (s.gradedFlag x) t = s.blocks.grade (cut x t) :=
  Subtype.ext ((s.atCut_gradedFlag x t).trans (s.coe_blocks_grade _).symm)

end Conjectures.Bsd.SeedC03.Sheet.Stack

namespace Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*}

variable [Fintype ι] (s : C.Stack ι) [C.Length] [C.Complete]

theorem width_dil {a : ℝ} (ha : 0 ≤ a) (x : s.total.Flag) (c : ι → ℝ) :
    s.width (dil a x) c = a * s.width x c := by
  rw [width, width, pair_dil_left ha, pair_dil_left ha]
  ring

theorem sum_d1_gradeFlag [LinearOrder ι] (x y : s.total.Flag) :
    ∑ i, d1 (s.gradeFlag x i) (s.gradeFlag y i) ≤ d1 x y := by
  simpa only [gradedFlag, d1_eq, gap_boxFlag, one_mul, Finset.sum_add_distrib]
    using s.via_gradedFlag.d1_map_le x y

def gradeForm [LinearOrder ι] (x : s.total.Flag) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun c := ∑ i, c i * len (s.gradeFlag x i)
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_assoc, Finset.mul_sum]

private theorem majorant (c : ι → ℝ) :
    ∃ L : s.total.Flag → (ι → ℝ) →ₗ[ℝ] ℝ,
      (∀ x, L x c = Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair x (s.chargeFlag c)) ∧
      (∀ x r, Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair x (s.chargeFlag r) ≤ L x r) ∧
      (∀ x y r, |L x r - L y r| ≤ ‖r‖ * d1 x y) := by
  let f (i : ι) := toLex (-c i, Fintype.equivFin ι i)
  let : LinearOrder ι := LinearOrder.lift' f (fun i j e =>
    (Fintype.equivFin ι).injective (congrArg (fun z => (ofLex z).2) e))
  have anti : Antitone c := by
    intro i j h
    change f i ≤ f j at h
    by_contra! k
    exact not_lt.mpr h (Prod.Lex.left _ _ (neg_lt_neg k))
  refine ⟨s.gradeForm, fun x => (s.pair_chargeFlag_eq x anti).symm,
    s.pair_chargeFlag_le, fun x y r => ?_⟩
  change |∑ i, r i * _ - ∑ i, r i * _| ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.sum_d1_gradeFlag x y) (norm_nonneg r))
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, ← Real.norm_eq_abs (r i)]
  exact mul_le_mul (norm_le_pi_norm r i) (abs_sub_le_d1 ..) (abs_nonneg _) (norm_nonneg r)

theorem exists_width_support (c : ι → ℝ) :
    ∃ L : s.total.Flag → (ι → ℝ) →ₗ[ℝ] ℝ,
      (∀ x, L x c = s.width x c) ∧
      (∀ x r, L x r ≤ s.width x r) ∧
      (∀ x y r, |L x r - L y r| ≤ 2 * ‖r‖ * d1 x y) := by
  obtain ⟨A, ea, a, la⟩ := s.majorant c
  obtain ⟨B, eb, b, lb⟩ := s.majorant (-c)
  refine ⟨fun x => B x - A x, fun x => ?_, fun x r => ?_, fun x y r => ?_⟩
  · rw [LinearMap.sub_apply, width, ← ea, ← eb, map_neg]
    ring
  · rw [LinearMap.sub_apply, width]
    have h := b x (-r)
    rw [map_neg] at h
    linarith [a x r]
  · rw [LinearMap.sub_apply, LinearMap.sub_apply]
    exact abs_le.mpr ⟨by linarith [abs_le.mp (la x y r), abs_le.mp (lb x y r)],
      by linarith [abs_le.mp (la x y r), abs_le.mp (lb x y r)]⟩

theorem width_d1 (x y : s.total.Flag) (c : ι → ℝ) :
    |s.width x c - s.width y c| ≤ 2 * ‖c‖ * d1 x y := by
  obtain ⟨_, e, _, h⟩ := s.exists_width_support c
  rw [← e, ← e]
  exact h x y c

open scoped BigOperators NNRat

theorem width_expect (x : s.total.Flag) {κ : Type*} (A : Finset κ) (c : κ → ι → ℝ) :
    s.width x (𝔼 k ∈ A, c k) ≤ 𝔼 k ∈ A, s.width x (c k) := by
  obtain ⟨L,e,l,_⟩ := s.exists_width_support (𝔼 k ∈ A, c k)
  rw [← e]
  exact le_trans (map_expect ((L x).restrictScalars ℚ≥0) c A).le
    (Finset.expect_le_expect fun k _ => l x (c k))

end Conjectures.Bsd.SeedC03.Sheet.Stack

end P14Majorant

section P14SignAction

namespace Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

variable [C.Length] [C.Complete]

def signFlag (a : ι → ZMod 2) (x : s.total.Flag) : s.total.Flag :=
  (s.diagSign a).pushFlag s.total x

variable (x y : s.total.Flag) (a b : ι → ZMod 2)

theorem dispSign_eq : s.dispSign x a = dist x (s.signFlag a x) := rfl

theorem via_signFlag : ViaEmbed 1 (s.diagSign a).map (s.signFlag a) :=
  (s.iso_diagSign a).via (s.diagSign_on a)

@[simp] theorem signFlag_zero : s.signFlag 0 x = x := by
  rw [signFlag, diagSign_zero, Arr.pushFlag_id]

theorem signFlag_add : s.signFlag (a + b) x = s.signFlag a (s.signFlag b x) := by
  simp only [signFlag, diagSign_add, Arr.pushFlag_comp (s.diagSign_on b) (s.iso_diagSign b).epi]

theorem signFlag_comm :
    s.signFlag a (s.signFlag b x) = s.signFlag b (s.signFlag a x) := by
  rw [← signFlag_add, add_comm, signFlag_add]

@[simp] theorem signFlag_self : s.signFlag a (s.signFlag a x) = x := by
  have h : a + a = 0 := funext fun i =>
    (show ∀ x : ZMod 2, x + x = 0 by decide) (a i)
  rw [← signFlag_add, h, signFlag_zero]

theorem signFlag_box (f : ∀ i, (s.part i).Flag) :
    s.signFlag a (s.boxFlag f) = s.boxFlag f :=
  atCut_ext fun t => by rw [(s.via_signFlag a).cut, atCut_boxFlag, map_diagSign_box]

theorem signFlag_chargeFlag (c : ι → ℝ) :
    s.signFlag a (s.chargeFlag c) = s.chargeFlag c :=
  s.signFlag_box ..

theorem dispSign_nonneg : 0 ≤ s.dispSign x a := dist_nonneg

@[simp] theorem dispSign_zero : s.dispSign x 0 = 0 := by simp [dispSign_eq]

theorem dispSign_add_le : s.dispSign x (a + b) ≤ s.dispSign x a + s.dispSign x b := by
  rw [dispSign_eq, signFlag_add, dispSign_eq, dispSign_eq,
    ← (s.via_signFlag a).dist_map x (s.signFlag b x)]
  exact dist_triangle ..

theorem dispSign_le : s.dispSign x a ≤ s.dispSign y a + 2 * dist x y := by
  rw [dispSign_eq, dispSign_eq]
  have h := dist_triangle y (s.signFlag a y) (s.signFlag a x)
  rw [(s.via_signFlag a).dist_map, dist_comm y x] at h
  linarith [dist_triangle x y (s.signFlag a x)]

theorem dispSign_congr {a b : ι → ZMod 2} (h : ∀ i, 0 < (s.part i).rk → a i = b i) :
    s.dispSign x a = s.dispSign x b := by
  rw [dispSign, dispSign, s.diagSign_congr h]

end Conjectures.Bsd.SeedC03.Sheet.Stack

end P14SignAction

section P14SignWidth

namespace Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*}

section
variable [Finite ι] (s : C.Stack ι)

variable [C.Length] [C.Complete] (g : C.NoTwo)
include g
variable (x : s.total.Flag) (a : ι → ZMod 2)

theorem width_indicator_sign :
    s.width x (({i | a i = 0} : Set ι).indicator 1) =
      gap x (s.signFlag a x) := by
  let := Fintype.ofFinite ι
  rw [width_eq, ← Blocks.integral_width, ← integral_gap_cut]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Blocks.width_indicator]
  change len (x.atCut t) - (len (x.atCut t ⊓ ↑(s.blocks.mask _)) +
    len (x.atCut t ⊓ ↑(s.blocks.mask _))) = gap (x.atCut t) ((s.signFlag a x).atCut t)
  rw [coe_mask, coe_mask, (s.via_signFlag a).cut, gap_eq,
    s.len_inf_map_diagSign a g (x.atCut_le t)]

omit g in
theorem width_add_const (c : ι → ℝ) (r : ℝ) :
    s.width x (fun i => c i + r) = s.width x c := by
  let := Fintype.ofFinite ι
  rw [width_eq, Blocks.width_add_const, width_eq]

theorem width_sign :
    s.width x (fun i => if a i = 0 then 1 else -1) = d1 x (s.signFlag a x) := by
  rw [show (fun i => if a i = 0 then (1:ℝ) else -1) =
      fun i => ((2:ℝ) • ({i | a i = 0} : Set ι).indicator (1 : ι → ℝ)) i + -1 by
      ext i; by_cases a i = 0 <;> norm_num [*],
    width_add_const, width_smul, s.width_indicator_sign g, d1_eq,
    gap_eq, gap_eq, (s.via_signFlag a).len_map, inf_comm]
  norm_num; ring

theorem signFlag_le_shift {r : ℝ} (hr : 0 ≤ r) :
    s.signFlag a x ≤ shift x r ↔
      ∀ t, (s.diagInd {i | a i = 0}).map (x.atCut t) ≤ x.atCut (t - r) := by
  rw [le_iff_atCut]
  refine forall_congr' fun t => ?_
  rw [(s.via_signFlag a).cut, atCut_shift,
    s.map_diagSign_le_iff a g (x.atCut_le t) (atCut_antitone x (sub_le_self _ hr))]

omit g in
theorem signFlag_eq_iff : s.signFlag a x = x ↔ s.signFlag a x ≤ x :=
  ⟨Eq.le, fun h => h.antisymm (by simpa using (s.via_signFlag a).map_mono h)⟩

theorem signFlag_eq_iff_splitInd :
    s.signFlag a x = x ↔ ∀ t, s.SplitInd (x.atCut t) {i | a i = 0} := by
  rw [signFlag_eq_iff, le_iff_atCut]
  refine forall_congr' fun t => ?_
  rw [(s.via_signFlag a).cut, s.splitInd_iff_diagSign a g (x.atCut_le t)]

theorem splitInd_of_separates {A : Set ι}
    (h : ∀ i ∈ A, ∀ j ∉ A, ∃ b, b i ≠ b j ∧ s.signFlag b x = x)
    (t : ℝ) :
    s.SplitInd (x.atCut t) A := by
  refine SplitInd.of_separates (x.atCut_le t) fun i hi j hj => ?_
  obtain ⟨b,ne,e⟩ := h i hi j hj
  have k := (s.signFlag_eq_iff_splitInd g x b).mp e t
  rcases (show ∀ v w : ZMod 2, v ≠ w → v = 0 ∨ w = 0 by decide) _ _ ne with e|e
  · exact ⟨_, e, fun f => ne (e.trans (Eq.symm f)), k⟩
  · exact ⟨{i | b i = 0}ᶜ, fun f => ne (Eq.trans f e.symm), fun f => f e, k.compl⟩

theorem signFlag_of_separates
    (h : ∀ i j, a i ≠ a j → ∃ b, b i ≠ b j ∧ s.signFlag b x = x) :
    s.signFlag a x = x :=
  (s.signFlag_eq_iff_splitInd g x a).mpr
    (s.splitInd_of_separates g x fun i hi j hj => h i j fun e => hj (e.symm.trans hi))

omit g [C.Length] [C.Complete] in
theorem sum_diagInd_apply {κ : Type*} [Fintype κ] (p : ι → κ)
    {y : C.El} (hy : y ∈ s.total.full) :
    ∑ k, s.diagInd {i | p i = k} y = y :=
  s.el_ext (Cut.sum_mem _ fun _ _ => (s.diagInd_on _).apply_mem _) hy fun i => by simp [pr_diagInd_apply]

end

variable [Fintype ι] (s : C.Stack ι) [C.Length] [C.Complete]
variable {κ : Type*} [Fintype κ]

theorem coarsen_split (p : ι → κ) (U : Set.Iic s.total.full)
    (h : ∀ k, s.SplitInd U {i | p i = k}) : (s.blocks.coarsen p).Split U := by
  let b := s.blocks.coarsen p
  refine le_antisymm (b.glue_le fun _ => inf_le_right) ?_
  intro y hy
  rw [← s.sum_diagInd_apply p (U.2 hy)]
  refine Cut.sum_mem _ fun k _ => ?_
  have e : U ⊓ b.block k ≤ b.glue fun _ => U := by
    rw [inf_comm]; exact le_iSup (fun j => b.block j ⊓ U) k
  apply e
  change _ ∈ (U : C.Cut) ⊓ ↑((s.blocks.coarsen p).block k)
  rw [Blocks.coarsen_block, coe_mask]
  exact (h k).mem hy

theorem coarsen_split_of_separates (g : C.NoTwo) (x : s.total.Flag) (p : ι → κ)
    (h : ∀ i j, p i ≠ p j → ∃ b, b i ≠ b j ∧ s.signFlag b x = x)
    (t : ℝ) : (s.blocks.coarsen p).Split (cut x t) :=
  s.coarsen_split p _ fun _ =>
    s.splitInd_of_separates g x (fun i hi j hj => h i j fun e => hj (e.symm.trans hi)) t

end Conjectures.Bsd.SeedC03.Sheet.Stack

namespace Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

open scoped BigOperators unitInterval
variable [C.Length] [C.Complete] (x : s.total.Flag)

section
variable {G : Type*} [AddGroup G] [Fintype G] (a : G → ι → ZMod 2)

theorem exists_signFixed (ha : ∀ g h, a (g + h) = a g + a h) :
    ∃ y, dist x y ^ 2 ≤ 𝔼 g, s.dispSign x (a g) ^ 2 ∧
      ∀ g, s.signFlag (a g) y = y := by
  let L (y : s.total.Flag) := 𝔼 g, dist (s.signFlag (a g) x) y ^ 2
  have inv (g : G) (y) : L y = L (s.signFlag (a g) y) := by
    refine Fintype.expect_equiv (Equiv.addLeft g) _ _ fun h => ?_
    change _ = dist (s.signFlag (a (g + h)) x) _ ^ 2
    rw [ha, signFlag_add, (s.via_signFlag _).dist_map]
  have step (g : G) (y) : L (halfChord y (s.signFlag (a g) y)) ≤ L y := by
    conv_rhs => rw [show L y = (L y + L (s.signFlag (a g) y)) / 2 by rw [← inv]; ring]
    unfold L
    rw [← Finset.expect_add_distrib, Finset.expect_div]
    exact Finset.expect_le_expect fun _ _ =>
      (half_cn ..).trans (sub_le_self _ (by positivity))
  have exist (t : Finset G) : ∃ y, L y ≤ L x ∧ ∀ g ∈ t, s.signFlag (a g) y = y := by
    induction t using Finset.induction with
    | empty => exact ⟨x, le_rfl, by simp⟩
    | insert g t _ ih =>
      obtain ⟨y, hy, f⟩ := ih
      refine ⟨_, (step g y).trans hy, fun h hh => ?_⟩
      rw [halfChord_eq, (s.via_signFlag _).map_chord]

      rcases Finset.mem_insert.mp hh with rfl | h'
      · rw [signFlag_self]; exact halfChord_comm ..
      · rw [signFlag_comm, f h h']
  obtain ⟨y, hy, f⟩ := exist Finset.univ
  replace f := fun g => f g (Finset.mem_univ _)
  refine ⟨y, ?_, f⟩
  have d (g) : dist (s.signFlag (a g) x) y = dist x y := by
    conv_lhs => rhs; rw [← f g]
    rw [(s.via_signFlag _).dist_map]
  unfold L at hy
  simp_rw [d, dist_comm _ x] at hy
  rw [Finset.expect_const Finset.univ_nonempty] at hy
  exact hy

end

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem exists_signFixed_bits (b : ι → κ → ZMod 2) :
    ∃ y, dist x y ^ 2 ≤ 𝔼 u : κ → ZMod 2, s.dispSign x (fun i => ∑ j, u j * b i j) ^ 2 ∧
      ∀ i j, b i ≠ b j → ∃ a, a i ≠ a j ∧ s.signFlag a y = y := by
  obtain ⟨y, d, f⟩ := s.exists_signFixed x (fun u i => ∑ j, (u : κ → ZMod 2) j * b i j)
    (fun _ _ => funext fun i => by simp [add_mul, Finset.sum_add_distrib])
  refine ⟨y, d, fun i j h => ?_⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  refine ⟨_, ?_, f (Pi.single k 1)⟩
  simpa [Pi.single_apply]

theorem exists_splitInd_bits (g : C.NoTwo) (b : ι → κ → ZMod 2) :
    ∃ y, dist x y ^ 2 ≤ 𝔼 u : κ → ZMod 2, s.dispSign x (fun i => ∑ j, u j * b i j) ^ 2 ∧
      ∀ A : Set (κ → ZMod 2), ∀ t, s.SplitInd (y.atCut t) (b ⁻¹' A) := by
  obtain ⟨y, d, f⟩ := s.exists_signFixed_bits x b
  exact ⟨y, d, fun _ => s.splitInd_of_separates g y
    fun i hi j hj => f i j fun e => hj (Set.mem_preimage.mpr (e ▸ Set.mem_preimage.mp hi))⟩

end Conjectures.Bsd.SeedC03.Sheet.Stack

end P14SignWidth

section P14SignSoft

namespace Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

variable [C.Length] [C.Complete]
section
variable (a : ι → ZMod 2) (r : ℝ)

def soft (x : s.total.Flag) : s.total.Flag :=
  halfChord (x ⊓ shift (s.signFlag a x) r) (x ⊔ shift (s.signFlag a x) (-r))

theorem simple_soft {x} (h : Simple x) : Simple (s.soft a r x) :=
  let k := (s.via_signFlag a).simple h
  (h.inf (k.shift _)).chord (h.sup (k.shift _)) _

theorem soft_mono : Monotone (s.soft a r) :=
  fun _ _ h =>
    let k := (s.via_signFlag a).map_mono h
    chord_mono (inf_le_inf h (shift_le_shift k le_rfl))
      (sup_le_sup h (shift_le_shift k le_rfl)) _

variable (x y : s.total.Flag)

theorem signFlag_soft (b : ι → ZMod 2) :
    s.signFlag b (s.soft a r x) = s.soft a r (s.signFlag b x) := by
  let g := s.via_signFlag b
  simp only [soft, halfChord_eq, g.map_chord, g.map_inf, g.map_sup, g.map_shift,
    s.signFlag_comm x b a]

private theorem half_shift (t : ℝ) :
    shift (halfChord x y) t = halfChord (shift x t) (shift y t) := by
  rw [halfChord_eq, halfChord_eq, chord_shift]
  congr 1
  ring

theorem soft_shift (t : ℝ) :
    s.soft a r (shift x t) = shift (s.soft a r x) t := by
  rw [soft, (s.via_signFlag a).map_shift, soft, half_shift]
  simp only [shift_inf, shift_sup, shift_shift, add_comm]

theorem soft_preserves {b : ι → ZMod 2} {t}
    (h : s.signFlag b x ≤ shift x t) :
    s.signFlag b (s.soft a r x) ≤ shift (s.soft a r x) t := by
  rw [signFlag_soft, ← soft_shift]
  exact s.soft_mono a r h

private theorem sort_sup :
    x ⊔ shift (s.signFlag a x) r =
      shift (s.signFlag a (x ⊔ shift (s.signFlag a x) (-r))) r := by
  let g := s.via_signFlag a
  rw [g.map_sup, g.map_shift, signFlag_self, shift_sup, shift_shift, neg_add_cancel,
    shift_zero, sup_comm]

theorem len_soft : len (s.soft a r x) = len x := by
  have h := len_val x (shift (s.signFlag a x) r)
  rw [sort_sup, len_shift, len_shift, (s.via_signFlag a).len_map,
    (s.via_signFlag a).len_map] at h
  rw [soft, len_halfChord]
  linarith

theorem gap_soft : gap (s.soft a r x) (s.soft a r y) ≤ gap x y := by
  rw [gap_eq, gap_eq, len_soft]
  refine sub_le_sub_left ?_ _
  exact (s.len_soft a r (x ⊓ y)).ge.trans (len_mono
    (le_inf (s.soft_mono a r inf_le_left) (s.soft_mono a r inf_le_right)))

theorem d1_soft : d1 (s.soft a r x) (s.soft a r y) ≤ d1 x y := by
  rw [d1_eq, d1_eq]
  exact add_le_add (s.gap_soft ..) (s.gap_soft ..)

theorem dist_soft : dist (s.soft a r x) (s.soft a r y) ≤ dist x y := by
  have h := dist_sq_sort x (shift (s.signFlag a x) r) y (shift (s.signFlag a y) r)
  rw [sort_sup, s.sort_sup a r y, dist_shift, dist_shift,
    (s.via_signFlag a).dist_map, (s.via_signFlag a).dist_map] at h
  refine (dist_halfChord_le ..).trans ?_
  have avg {u v w : ℝ} (hw : 0 ≤ w) (h : u^2 + v^2 ≤ w^2 + w^2) :
      (u+v)/2 ≤ w := le_of_sq_le_sq (by linarith [sq_nonneg (u-v)]) hw
  exact avg dist_nonneg h

private theorem d1_move :
    d1 x (s.soft a r x) ≤ len (x ⊔ shift (s.signFlag a x) (-r)) - len x := by
  let p := x ⊓ shift (s.signFlag a x) r
  let q := x ⊔ shift (s.signFlag a x) (-r)
  have pq : p ≤ x := inf_le_left
  have k := gap_chord_le p q x x halfTime
  rw [show chord p q halfTime = s.soft a r x from rfl, chord_same, coe_halfTime, gap_eq, gap_eq,
    inf_of_le_left pq, gap_eq, inf_of_le_right (show x ≤ q from le_sup_left), len_soft] at k
  change _ ≤ len q - len x
  rw [d1_eq, gap_eq, gap_eq, inf_comm, len_soft]
  linarith

variable {r}

theorem soft_cost (hr : 0 ≤ r) :
    r * d1 x (s.soft a r x) ≤ size x ^ 2 - size (s.soft a r x) ^ 2 := by
  apply (mul_le_mul_of_nonneg_left (s.d1_move a r x) hr).trans
  have h := dist_sq_sort x (shift (s.signFlag a x) r) 0 0
  rw [inf_idem, sup_idem, sort_sup] at h

  simp only [dist_origin, size_sq_shift, (s.via_signFlag a).size_map_sq,
    (s.via_signFlag a).len_map, one_mul] at h
  rw [le_sub_comm, soft, halfChord_eq]
  apply (size_sq_chord_le ..).trans
  rw [coe_halfTime]
  exact (sub_le_self _ (by positivity)).trans (by linarith)

theorem signFlag_soft_le (hr : 0 ≤ r) :
    s.signFlag a (s.soft a r x) ≤ shift (s.soft a r x) r := by
  rw [signFlag_soft, soft, signFlag_self, soft, half_shift, shift_inf, shift_sup,
    shift_shift, shift_shift, neg_add_cancel, shift_zero, inf_comm, sup_comm]
  refine chord_mono (inf_le_inf le_rfl ?_) (sup_le_sup ?_ le_rfl) _
  · simpa using (shift_le_shift (le_refl (s.signFlag a x)) (add_nonneg hr hr))
  · exact shift_le_shift le_rfl (by linarith)

theorem soft_fix (h : s.signFlag a x ≤ shift x r) : s.soft a r x = x := by
  have h₁ := (s.via_signFlag a).map_mono h
  have h₂ := shift_le_shift h (le_refl (-r))
  rw [signFlag_self, (s.via_signFlag a).map_shift] at h₁
  rw [shift_shift, add_neg_cancel, shift_zero] at h₂
  rw [soft, inf_of_le_left h₁, sup_of_le_left h₂, halfChord_self]

theorem soft_fix' (hr : 0 ≤ r) (h : s.signFlag a x = x) :
    s.soft a r x = x :=
  s.soft_fix a x (by rw [h]; simpa using shift_le_shift (le_refl x) hr)

theorem soft_anchor (hr : 0 ≤ r) (l : ℝ) : s.soft a r (anchor l) = anchor l :=
  s.soft_fix' a _ hr ((s.via_signFlag a).map_anchor _)

theorem soft_inCap (hr : 0 ≤ r) {l h} (hx : InCap l h x) :
    InCap l h (s.soft a r x) :=
  ⟨(s.soft_anchor a hr _).ge.trans (s.soft_mono a _ hx.1),
    (s.soft_mono a _ hx.2).trans (s.soft_anchor a hr _).le⟩

theorem dispSign_soft (r) (b) :
    s.dispSign (s.soft a r x) b ≤ s.dispSign x b := by
  rw [dispSign_eq, signFlag_soft]
  exact s.dist_soft ..

end

variable {κ : Type*} (r : ℝ)

def soften (p : κ → ι → ZMod 2) (ks : List κ) (x : s.total.Flag) : s.total.Flag :=
  ks.foldl (fun y k => s.soft (p k) r y) x

variable (p : κ → ι → ZMod 2) (ks : List κ) (x y : s.total.Flag)

theorem soften_nil : s.soften r p [] x = x := rfl

theorem soften_cons (k) :
    s.soften r p (k :: ks) x = s.soften r p ks (s.soft (p k) r x) := rfl

theorem soften_congr (q) (h : ∀ k ∈ ks, p k = q k) :
    s.soften r p ks x = s.soften r q ks x := by
  induction ks generalizing x with
  | nil => rw [soften_nil, soften_nil]
  | cons k ks ih =>
    rw [soften_cons, soften_cons, h k (by simp)]
    exact ih _ fun _ h' => h _ (List.mem_cons_of_mem _ h')

theorem simple_soften (hx : Simple x) : Simple (s.soften r p ks x) := by
  induction ks generalizing x with
  | nil => exact hx
  | cons k ks ih => rw [soften_cons]; exact ih _ (s.simple_soft _ _ hx)

theorem d1_soften :
    d1 (s.soften r p ks x) (s.soften r p ks y) ≤ d1 x y := by
  induction ks generalizing x y with
  | nil => exact le_rfl
  | cons k ks ih => rw [soften_cons, soften_cons]; exact (ih ..).trans (s.d1_soft ..)

theorem dist_soften :
    dist (s.soften r p ks x) (s.soften r p ks y) ≤ dist x y := by
  induction ks generalizing x y with
  | nil => exact le_rfl
  | cons k ks ih => rw [soften_cons, soften_cons]; exact (ih ..).trans (s.dist_soft ..)

theorem dispSign_soften (a) :
    s.dispSign (s.soften r p ks x) a ≤ s.dispSign x a := by
  induction ks generalizing x with
  | nil => exact le_rfl
  | cons k ks ih => rw [soften_cons]; exact (ih ..).trans (s.dispSign_soft ..)

theorem soften_preserves {a} {t} (h : s.signFlag a x ≤ shift x t) :
    s.signFlag a (s.soften r p ks x) ≤ shift (s.soften r p ks x) t := by
  induction ks generalizing x with
  | nil => exact h
  | cons k ks ih => rw [soften_cons]; exact ih _ (s.soft_preserves _ _ _ h)

variable {r} (hr : 0 ≤ r)
include hr

theorem signFlag_soften_le {k} (h : k ∈ ks) :
    s.signFlag (p k) (s.soften r p ks x) ≤ shift (s.soften r p ks x) r := by
  induction ks generalizing x with
  | nil => simp at h
  | cons j ks ih =>
    rw [soften_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact s.soften_preserves _ _ _ _ (s.signFlag_soft_le _ _ hr)
    · exact ih _ h

theorem soften_fix (h : ∀ k ∈ ks, s.signFlag (p k) x = x) :
    s.soften r p ks x = x := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [soften_cons, s.soft_fix' _ _ hr (h k (by simp))]
    exact ih fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem soften_inCap {l h} (hx : InCap l h x) : InCap l h (s.soften r p ks x) := by
  induction ks generalizing x with
  | nil => exact hx
  | cons k ks ih => rw [soften_cons]; exact ih _ (s.soft_inCap _ _ hr hx)

theorem soften_deletion {G : Type*} [Fintype G] [DecidableEq G] (g : κ → G) :
    r * ∑ i, d1 (s.soften r p ks x)
      (s.soften r p (ks.filter (fun k => g k != i)) x) ≤
      size x ^ 2 - size (s.soften r p ks x) ^ 2 := by
  induction ks generalizing x with
  | nil => simp [soften]
  | cons k ks ih =>
    let y := s.soft (p k) r x
    let t (l : List κ) (x : s.total.Flag) (i : G) :=
      d1 (s.soften r p l x) (s.soften r p (l.filter (fun k => g k != i)) x)
    have step (i : G) :
        t (k :: ks) x i ≤ t ks y i + if g k = i then d1 x y else 0 := by
      unfold t
      rw [soften_cons]
      by_cases e : g k = i
      · rw [ite_eq_left e, List.filter_cons_of_neg (by simp [e]), d1_comm x]
        exact (d1_triangle ..).trans (add_le_add le_rfl (s.d1_soften ..))
      · rw [ite_eq_right e, List.filter_cons_of_pos (by simp [e]), add_zero]
        exact le_rfl
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => step i) hr).trans
    rw [Finset.sum_add_distrib,
      show (∑ i, if g k = i then d1 x y else 0) = d1 x y by simp,
      mul_add, soften_cons]
    exact (add_le_add (ih y) (s.soft_cost (p k) x hr)).trans (by dsimp [y]; linarith)

end Conjectures.Bsd.SeedC03.Sheet.Stack

end P14SignSoft

section P14WidthMean

namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open Sheet Conjectures.Bsd.SeedC05.PermCharge
open scoped BigOperators

variable {C : Sheet} [C.Length] [C.Complete]
variable {ι I : Type*} [Finite ι] [Fintype I]

namespace Sheet.Stack

variable (s : C.Stack ι) {J : Type*} [Fintype J]

theorem expect_size_chargeFlag_sq_le (a : J → ι → ℝ) {B : ℝ}
    (h : ∀ i, 𝔼 j, a j i ^ 2 ≤ B) :
    𝔼 j, size (s.chargeFlag (a j)) ^ 2 ≤ s.total.rk * B := by
  let := Fintype.ofFinite ι
  simp_rw [size_chargeFlag_sq, Finset.expect_sum_comm, ← Finset.mul_expect]
  rw [rk_total, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (s.part i).rk_nonneg

theorem expect_size_chargeFlag_le [Nonempty J] (a : J → ι → ℝ) {B : ℝ}
    (h : ∀ i, 𝔼 j, a j i ^ 2 ≤ B) :
    𝔼 j, size (s.chargeFlag (a j)) ≤ Real.sqrt s.total.rk * Real.sqrt B := by
  rw [← Real.sqrt_mul s.total.rk_nonneg]
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (s.expect_size_chargeFlag_sq_le a h)
  simpa using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => size (s.chargeFlag (a j))) (fun _ => 1)

theorem expect_width_le [Nonempty J] {x : s.total.Flag} {L : ℝ}
    (hx : InCap (-L) L x) (a : J → ι → ℝ) {B : ℝ}
    (h : ∀ i, 𝔼 j, a j i ^ 2 ≤ B) :
    𝔼 j, s.width x (a j) ≤ 2 * L * Real.sqrt B * s.total.rk := by
  have hsize := hx.size_le_sqrt
  rw [Ob.rate_flag] at hsize
  calc
    _ ≤ 𝔼 j, 2 * size x * size (s.chargeFlag (a j)) :=
      Finset.expect_le_expect fun j _ => s.width_le ..
    _ ≤ 2 * (L * Real.sqrt s.total.rk) * (Real.sqrt s.total.rk * Real.sqrt B) := by
      rw [← Finset.mul_expect]
      have h2 := s.expect_size_chargeFlag_le a h
      exact mul_le_mul_of_nonneg (mul_le_mul_of_nonneg_left hsize (by norm_num)) h2
        (mul_nonneg (by norm_num) (size_nonneg _)) (by positivity)
    _ = _ := by
      linear_combination 2 * L * Real.sqrt B * Real.sq_sqrt s.total.rk_nonneg

end Sheet.Stack

end Conjectures.Bsd.SeedC03

end P14WidthMean

end

/-
Adapted from OpenAI, openai/math, Apache-2.0.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory
BSD/RADCOM/C05/Geom/GradeFlag.lean
BSD/RADCOM/C05/Geom/GradeFlagSum.lean
BSD/RADCOM/C05/Geom/WidthSupport.lean
BSD/RADCOM/C05/Geom/SignAction.lean
BSD/RADCOM/C05/Geom/SignWidth.lean
BSD/RADCOM/C05/Geom/OrbitSign.lean
BSD/RADCOM/C05/Geom/SignSoft.lean
BSD/RADCOM/C05/Perm/WidthMean.lean
This version uses the verified BSD definitions and replaces project operators and tactics
with explicit terms and proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
