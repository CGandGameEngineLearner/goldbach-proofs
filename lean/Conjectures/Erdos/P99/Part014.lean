import Mathlib
import Conjectures.Erdos.P99.Part013

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- Reduction.Core01#s1
section EstablishedExternalResults
open scoped BigOperators Real
open Set Metric Complex
noncomputable section
open Classical
namespace EstablishedExternalResults
section Components
variable {X : Type*} [TopologicalSpace X]
def comps (S : Set X) : Set (Set X) := connectedComponentIn S '' S
lemma connectedComponentIn_diff_of_mem {S A : Set X} {p x : X}
    (hx : x ∈ connectedComponentIn S p) (hxA : x ∉ A) :
    connectedComponentIn (S \ A) x = connectedComponentIn (connectedComponentIn S p \ A) x := by
  apply le_antisymm
  · apply (isPreconnected_connectedComponentIn).subset_connectedComponentIn
    · exact mem_connectedComponentIn ⟨connectedComponentIn_subset _ _ hx, hxA⟩
    · intro y hy
      have hy' := connectedComponentIn_subset _ _ hy
      refine ⟨?_, hy'.2⟩
      have h1 : connectedComponentIn (S \ A) x ⊆ connectedComponentIn S x :=
        connectedComponentIn_mono _ diff_subset
      rw [connectedComponentIn_eq hx]
      exact h1 hy
  · exact connectedComponentIn_mono _ (diff_subset_diff_left (connectedComponentIn_subset _ _))
lemma connectedComponentIn_diff_of_not_mem {S A : Set X} {p x : X}
    (hA : A ⊆ connectedComponentIn S p) (hxS : x ∈ S) (hx : x ∉ connectedComponentIn S p) :
    connectedComponentIn (S \ A) x = connectedComponentIn S x := by
  have hdisj : ∀ y ∈ connectedComponentIn S x, y ∉ A := by
    intro y hy hyA
    apply hx
    rw [connectedComponentIn_eq (hA hyA), ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hxS
  apply le_antisymm
  · exact connectedComponentIn_mono _ diff_subset
  · apply (isPreconnected_connectedComponentIn).subset_connectedComponentIn
      (mem_connectedComponentIn hxS)
    intro y hy
    exact ⟨connectedComponentIn_subset _ _ hy, hdisj y hy⟩
lemma encard_comps_diff {S A : Set X} {p : X} (hp : p ∈ S)
    (hA : A ⊆ connectedComponentIn S p) :
    (comps (S \ A)).encard + 1 =
      (comps S).encard + (comps (connectedComponentIn S p \ A)).encard := by
  set U := connectedComponentIn S p with hU
  have hUmem : U ∈ comps S := ⟨p, hp, rfl⟩
  have heq : comps (S \ A) = (comps S \ {U}) ∪ comps (U \ A) := by
    ext C
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxU : x ∈ U
      · right
        exact ⟨x, ⟨hxU, hx.2⟩, (connectedComponentIn_diff_of_mem hxU hx.2).symm⟩
      · left
        refine ⟨⟨x, hx.1, (connectedComponentIn_diff_of_not_mem hA hx.1 hxU).symm⟩, ?_⟩
        intro h
        simp only [mem_singleton_iff] at h
        rw [connectedComponentIn_diff_of_not_mem hA hx.1 hxU] at h
        exact hxU (h ▸ mem_connectedComponentIn hx.1)
    · rintro (⟨⟨x, hx, rfl⟩, hne⟩ | ⟨x, hx, rfl⟩)
      · have hxU : x ∉ U := by
          intro hxU
          apply hne
          simp only [mem_singleton_iff]
          rw [hU, connectedComponentIn_eq hxU]
        have hxA : x ∉ A := fun h => hxU (hA h)
        exact ⟨x, ⟨hx, hxA⟩, connectedComponentIn_diff_of_not_mem hA hx hxU⟩
      · exact ⟨x, ⟨connectedComponentIn_subset _ _ hx.1, hx.2⟩,
          connectedComponentIn_diff_of_mem hx.1 hx.2⟩
  have hdisj : Disjoint (comps S \ {U}) (comps (U \ A)) := by
    rw [Set.disjoint_left]
    rintro C ⟨⟨x, hx, rfl⟩, hne⟩ ⟨y, hy, hyC⟩
    apply hne
    simp only [mem_singleton_iff]
    have hyx : y ∈ connectedComponentIn S x := by
      rw [← hyC]
      exact mem_connectedComponentIn hy
    rw [connectedComponentIn_eq hyx, hU, connectedComponentIn_eq hy.1]
  rw [heq, encard_union_eq hdisj, ← encard_diff_singleton_add_one hUmem]
  ring
lemma comps_eq_singleton {S : Set X} {x : X} (hx : x ∈ S)
    (h : ∀ y ∈ S, y ∈ connectedComponentIn S x) :
    comps S = {connectedComponentIn S x} := by
  ext C
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (connectedComponentIn_eq (h y hy)).symm
  · rintro rfl; exact ⟨x, hx, rfl⟩
lemma comps_eq_pair {S : Set X} {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (h : ∀ z ∈ S, z ∈ connectedComponentIn S x ∨ z ∈ connectedComponentIn S y) :
    comps S = {connectedComponentIn S x, connectedComponentIn S y} := by
  ext C
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases h z hz with h1 | h1
    · left; exact (connectedComponentIn_eq h1).symm
    · right; exact (connectedComponentIn_eq h1).symm
  · rintro (rfl | rfl)
    · exact ⟨x, hx, rfl⟩
    · exact ⟨y, hy, rfl⟩
end Components
section Winding
def windSum (x : ℂ) : List ℂ → ℝ
  | u :: v :: l => arg ((v - x) / (u - x)) + windSum x (v :: l)
  | _ => 0
def polyline : List ℂ → Set ℂ
  | u :: v :: l => segment ℝ u v ∪ polyline (v :: l)
  | [u] => {u}
  | [] => ∅
lemma head_mem_polyline (u : ℂ) (l : List ℂ) : u ∈ polyline (u :: l) := by
  cases l with
  | nil => simp [polyline]
  | cons v l => exact Or.inl (left_mem_segment ℝ u v)
def unitDir (x z : ℂ) : ℂ := (z - x) / (‖z - x‖ : ℂ)
lemma exp_windSum (x : ℂ) : ∀ (u : ℂ) (l : List ℂ), x ∉ polyline (u :: l) →
    cexp (windSum x (u :: l) * I) * unitDir x u = unitDir x ((u :: l).getLast (by simp))
  | u, [], _ => by simp [windSum]
  | u, v :: l, h => by
    have hu : u - x ≠ 0 := by
      intro h0; apply h; left; rw [sub_eq_zero.mp h0]; exact left_mem_segment ℝ x v
    have hv : v - x ≠ 0 := by
      intro h0; apply h; left; rw [sub_eq_zero.mp h0]; exact right_mem_segment ℝ u x
    have ih := exp_windSum x v l (fun h' => h (Or.inr h'))
    have key : cexp (arg ((v - x) / (u - x)) * I) * unitDir x u = unitDir x v := by
      have hq := norm_mul_exp_arg_mul_I ((v - x) / (u - x))
      have hn : (‖(v - x) / (u - x)‖ : ℂ) ≠ 0 := by
        rw [ofReal_ne_zero, norm_ne_zero_iff]; exact div_ne_zero hv hu
      have he : cexp (↑(arg ((v - x) / (u - x))) * I) =
          (v - x) / (u - x) / ‖(v - x) / (u - x)‖ := by
        rw [eq_div_iff hn, mul_comm]; exact hq
      rw [he]
      simp only [unitDir, norm_div]
      have h1 : (‖u - x‖ : ℂ) ≠ 0 := by rw [ofReal_ne_zero, norm_ne_zero_iff]; exact hu
      have h2 : (‖v - x‖ : ℂ) ≠ 0 := by rw [ofReal_ne_zero, norm_ne_zero_iff]; exact hv
      push_cast
      field_simp
    rw [List.getLast_cons_cons, ← ih]
    simp only [windSum]
    rw [ofReal_add, add_mul, Complex.exp_add, mul_comm (cexp _) (cexp _), mul_assoc, key]
lemma windSum_mem_int (x u : ℂ) (l : List ℂ) (hx : x ∉ polyline (u :: l))
    (hc : (u :: l).getLast (by simp) = u) : ∃ n : ℤ, windSum x (u :: l) = 2 * π * n := by
  have h := exp_windSum x u l hx
  rw [hc] at h
  have hu : u - x ≠ 0 := by
    intro h0; apply hx; rw [sub_eq_zero.mp h0]; exact head_mem_polyline _ _
  have hd : unitDir x u ≠ 0 := by
    rw [unitDir]; refine div_ne_zero hu ?_
    rw [ofReal_ne_zero, norm_ne_zero_iff]; exact hu
  have h1 : cexp (windSum x (u :: l) * I) = 1 :=
    mul_right_cancel₀ hd (h.trans (one_mul _).symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  refine ⟨n, ?_⟩
  have : ((windSum x (u :: l) : ℝ) : ℂ) = ((2 * π * n : ℝ) : ℂ) := by
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    apply mul_right_cancel₀ hI
    rw [hn]; push_cast; ring
  exact_mod_cast this
lemma mem_slitPlane_of_not_mem_segment {u v x : ℂ} (h : x ∉ segment ℝ u v) :
    (v - x) / (u - x) ∈ slitPlane := by
  have hu : u - x ≠ 0 := by
    intro h0; apply h; rw [sub_eq_zero.mp h0]; exact left_mem_segment ℝ x v
  by_contra hq
  rw [mem_slitPlane_iff] at hq
  push_neg at hq
  obtain ⟨hre, him⟩ := hq
  set q := (v - x) / (u - x) with hqdef
  have hqr : q = ((q.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
  have hvx : v - x = q * (u - x) := by rw [hqdef]; field_simp
  set s := -q.re with hs
  have hs0 : 0 ≤ s := by linarith
  apply h
  rw [segment_eq_image]
  refine ⟨1 / (1 + s), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · have h1s : (1 + (s:ℂ)) ≠ 0 := by
      have : (0:ℝ) < 1 + s := by linarith
      exact_mod_cast this.ne'
    rw [hqr] at hvx
    have hv : v = x + (-(s:ℂ)) * (u - x) := by
      rw [hs]; push_cast; linear_combination hvx
    simp only [Complex.real_smul]
    rw [hv]
    push_cast
    field_simp
    ring
lemma continuousAt_windSum (x : ℂ) : ∀ (u : ℂ) (l : List ℂ), x ∉ polyline (u :: l) →
    ContinuousAt (fun y => windSum y (u :: l)) x
  | u, [], _ => by simp only [windSum]; exact continuousAt_const
  | u, v :: l, h => by
    have hu : u - x ≠ 0 := by
      intro h0; apply h; left; rw [sub_eq_zero.mp h0]; exact left_mem_segment ℝ x v
    have ih := continuousAt_windSum x v l (fun h' => h (Or.inr h'))
    simp only [windSum]
    refine ContinuousAt.add ?_ ih
    have hnum : ContinuousAt (fun y : ℂ => v - y) x := continuousAt_const.sub continuousAt_id
    have hden : ContinuousAt (fun y : ℂ => u - y) x := continuousAt_const.sub continuousAt_id
    have hf : ContinuousAt (fun y : ℂ => (v - y) / (u - y)) x :=
      (hnum.mul (hden.inv₀ hu)).congr (Filter.Eventually.of_forall fun y => (div_eq_mul_inv (v - y) (u - y)).symm)
    have hg : ContinuousAt arg ((v - x) / (u - x)) :=
      continuousAt_arg (mem_slitPlane_of_not_mem_segment (fun h' => h (Or.inl h')))
    exact ContinuousAt.comp (g := arg) (f := fun y : ℂ => (v - y) / (u - y)) hg hf
lemma windSum_eq_of_isPreconnected {C : Set ℂ} (hC : IsPreconnected C) (u : ℂ) (l : List ℂ)
    (hc : (u :: l).getLast (by simp) = u) (hCp : ∀ y ∈ C, y ∉ polyline (u :: l))
    {y z : ℂ} (hy : y ∈ C) (hz : z ∈ C) : windSum y (u :: l) = windSum z (u :: l) := by
  have hd : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    Topology.IsInducing.isDiscrete_range Int.isClosedEmbedding_coe_real.isEmbedding.isInducing
  have hcont : ContinuousOn (fun w => windSum w (u :: l) / (2 * π)) C := by
    intro w hw
    exact ((continuousAt_windSum w u l (hCp w hw)).div_const _).continuousWithinAt
  have hmaps : MapsTo (fun w => windSum w (u :: l) / (2 * π)) C (range ((↑) : ℤ → ℝ)) := by
    intro w hw
    obtain ⟨n, hn⟩ := windSum_mem_int w u l (hCp w hw) hc
    refine ⟨n, ?_⟩
    simp only [hn]
    field_simp
  have := hC.constant_of_mapsTo hd hcont hmaps hy hz
  have hpi : (2 * π) ≠ 0 := by positivity
  field_simp at this
  exact this
end Winding
section Sides
def wc (a b z : ℂ) : ℂ := (z - a) / (b - a)
variable {a b : ℂ}
lemma wc_param (hab : a ≠ b) (w : ℂ) : wc a b (a + (b - a) * w) = w := by
  have : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [wc]; field_simp; ring
lemma eq_param (hab : a ≠ b) (z : ℂ) : z = a + (b - a) * wc a b z := by
  have : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [wc]; field_simp; ring
lemma wc_sub (z p : ℂ) : wc a b z - wc a b p = (z - p) / (b - a) := by
  simp only [wc]; ring
lemma norm_wc_sub (hab : a ≠ b) (z p : ℂ) :
    ‖wc a b z - wc a b p‖ * ‖b - a‖ = dist z p := by
  have : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [wc_sub, norm_div, dist_eq_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr this)]
lemma dist_param (w w' : ℂ) :
    dist (a + (b - a) * w) (a + (b - a) * w') = ‖b - a‖ * ‖w - w'‖ := by
  rw [dist_eq_norm, ← norm_mul]; congr 1; ring
lemma wc_swap (hab : a ≠ b) (z : ℂ) : wc b a z = 1 - wc a b z := by
  have : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have : a - b ≠ 0 := sub_ne_zero.mpr hab
  simp only [wc]; field_simp; ring
lemma wc_combo (x y : ℂ) (s t : ℝ) (hst : s + t = 1) :
    wc a b (s • x + t • y) = (s : ℂ) * wc a b x + (t : ℂ) * wc a b y := by
  have ht : (s : ℂ) + t = 1 := by exact_mod_cast hst
  have : s • x + t • y - a = (s : ℂ) * (x - a) + (t : ℂ) * (y - a) := by
    simp only [Complex.real_smul]; linear_combination a * ht
  rw [wc, this, add_div, mul_div_assoc, mul_div_assoc]
  rfl
lemma mem_openSegment_iff_wc (hab : a ≠ b) (z : ℂ) :
    z ∈ openSegment ℝ a b ↔ (wc a b z).im = 0 ∧ 0 < (wc a b z).re ∧ (wc a b z).re < 1 := by
  rw [openSegment_eq_image]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    have : (1 - θ) • a + θ • b = a + (b - a) * (θ : ℂ) := by
      simp only [Complex.real_smul]; push_cast; ring
    dsimp only
    rw [this, wc_param hab]
    exact ⟨ofReal_im θ, by rw [ofReal_re]; exact h0, by rw [ofReal_re]; exact h1⟩
  · rintro ⟨him, h0, h1⟩
    refine ⟨(wc a b z).re, ⟨h0, h1⟩, ?_⟩
    have hw : ((wc a b z).re : ℂ) = wc a b z := Complex.ext (by simp) (by simp [him])
    conv_rhs => rw [eq_param hab z]
    simp only [Complex.real_smul]; push_cast; rw [hw]; ring
def leftHalf (a b : ℂ) : Set ℂ := {z | 0 < (wc a b z).im}
lemma convex_leftHalf : Convex ℝ (leftHalf a b) := by
  intro x hx y hy s t hs ht hst
  have hx' : 0 < (wc a b x).im := hx
  have hy' : 0 < (wc a b y).im := hy
  show 0 < (wc a b (s • x + t • y)).im
  rw [wc_combo x y s t hst, add_im, im_ofReal_mul, im_ofReal_mul]
  have h1 := mul_nonneg hs hx'.le
  have h2 := mul_nonneg ht hy'.le
  by_cases hs0 : s = 0
  · have : t = 1 := by linarith
    rw [this, one_mul]; linarith
  · have := mul_pos (lt_of_le_of_ne hs (Ne.symm hs0)) hx'
    linarith
lemma mem_leftHalf_swap (hab : a ≠ b) (z : ℂ) : z ∈ leftHalf b a ↔ (wc a b z).im < 0 := by
  show 0 < (wc b a z).im ↔ _
  rw [wc_swap hab, sub_im, one_im]
  constructor <;> intro h <;> linarith
lemma exists_ball_local {H : Set ℂ} (hab : a ≠ b) (hH : IsClosed H) {p : ℂ}
    (hp : p ∈ openSegment ℝ a b) (hpH : p ∉ H) :
    ∃ r > 0, ball p r ⊆ Hᶜ ∧ ∀ z ∈ ball p r, (wc a b z).im = 0 → z ∈ openSegment ℝ a b := by
  obtain ⟨r1, hr1, hball⟩ := Metric.isOpen_iff.mp hH.isOpen_compl p hpH
  rw [mem_openSegment_iff_wc hab] at hp
  obtain ⟨_, h0, h1⟩ := hp
  have hba : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hm : 0 < min (wc a b p).re (1 - (wc a b p).re) := lt_min h0 (by linarith)
  refine ⟨min r1 (min (wc a b p).re (1 - (wc a b p).re) * ‖b - a‖),
    lt_min hr1 (mul_pos hm hba), (ball_subset_ball (min_le_left _ _)).trans hball, ?_⟩
  intro z hz him
  rw [mem_openSegment_iff_wc hab]
  have hd := norm_wc_sub hab z p
  rw [mem_ball] at hz
  have hlt : ‖wc a b z - wc a b p‖ < min (wc a b p).re (1 - (wc a b p).re) := by
    have := lt_of_lt_of_le hz (min_le_right _ _)
    rw [← hd] at this
    exact lt_of_mul_lt_mul_right this hba.le
  have hre := (abs_re_le_norm (wc a b z - wc a b p)).trans_lt hlt
  rw [sub_re, abs_lt] at hre
  have := min_le_left (wc a b p).re (1 - (wc a b p).re)
  have := min_le_right (wc a b p).re (1 - (wc a b p).re)
  exact ⟨him, by linarith, by linarith⟩
lemma exists_strip {H : Set ℂ} (hab : a ≠ b) (hH : IsClosed H)
    (hseg : ∀ z ∈ openSegment ℝ a b, z ∉ H) {t1 t2 : ℝ} (h1 : t1 ∈ Ioo (0:ℝ) 1)
    (h2 : t2 ∈ Ioo (0:ℝ) 1) :
    ∃ ε > 0, ∀ t ∈ uIcc t1 t2, ∀ s : ℝ, |s| < ε → a + (b - a) * (t + s * I) ∉ H := by
  set K := (fun t : ℝ => a + (b - a) * t) '' uIcc t1 t2 with hK
  have hKc : IsCompact K := isCompact_uIcc.image (by fun_prop)
  have hKH : K ⊆ Hᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    apply hseg
    have ht' := (ordConnected_Ioo.uIcc_subset h1 h2) ht
    rw [mem_openSegment_iff_wc hab, wc_param hab]
    exact ⟨ofReal_im t, by rw [ofReal_re]; exact ht'.1, by rw [ofReal_re]; exact ht'.2⟩
  obtain ⟨δ, hδ, hth⟩ := hKc.exists_thickening_subset_open hH.isOpen_compl hKH
  have hba : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  refine ⟨δ / ‖b - a‖, div_pos hδ hba, ?_⟩
  intro t ht s hs
  apply hth
  rw [mem_thickening_iff]
  refine ⟨a + (b - a) * t, ⟨t, ht, rfl⟩, ?_⟩
  rw [dist_param]
  have : (t : ℂ) + s * I - t = s * I := by ring
  rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  rw [lt_div_iff₀ hba] at hs
  linarith
def box (a b : ℂ) (T S : Set ℝ) : Set ℂ :=
  (fun q : ℝ × ℝ => a + (b - a) * (q.1 + q.2 * I)) '' (T ×ˢ S)
lemma isPreconnected_box {T S : Set ℝ} (hT : IsPreconnected T) (hS : IsPreconnected S) :
    IsPreconnected (box a b T S) :=
  (hT.prod hS).image _ (by fun_prop)
lemma mem_box {T S : Set ℝ} {t s : ℝ} (ht : t ∈ T) (hs : s ∈ S) :
    a + (b - a) * (t + s * I) ∈ box a b T S := ⟨(t, s), ⟨ht, hs⟩, rfl⟩
lemma ball_subset_comp {H : Set ℂ} {p0 p : ℂ} {r : ℝ} (hr : ball p r ⊆ Hᶜ)
    (hp : p ∈ connectedComponentIn Hᶜ p0) (hr0 : 0 < r) :
    ball p r ⊆ connectedComponentIn Hᶜ p0 := by
  rw [connectedComponentIn_eq hp]
  exact (convex_ball p r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr0) hr
lemma openSegment_subset_comp {H : Set ℂ} {p0 : ℂ} (hseg : ∀ z ∈ openSegment ℝ a b, z ∉ H)
    (hp0 : p0 ∈ openSegment ℝ a b) : openSegment ℝ a b ⊆ connectedComponentIn Hᶜ p0 :=
  (convex_openSegment a b).isPreconnected.subset_connectedComponentIn hp0 hseg
lemma exists_left_comp {H A : Set ℂ} (hab : a ≠ b) (hH : IsClosed H)
    (hseg : ∀ z ∈ openSegment ℝ a b, z ∉ H) (hA : ∀ z ∈ A, (wc a b z).im = 0) {p0 : ℂ}
    (hp0 : p0 ∈ openSegment ℝ a b) :
    ∃ xL ∈ connectedComponentIn Hᶜ p0 \ A, ∀ p ∈ openSegment ℝ a b, ∃ r > 0,
      ball p r ⊆ connectedComponentIn Hᶜ p0 ∧
      (∀ z ∈ ball p r, (wc a b z).im = 0 → z ∈ openSegment ℝ a b) ∧
      ball p r ∩ leftHalf a b ⊆ connectedComponentIn (connectedComponentIn Hᶜ p0 \ A) xL := by
  set U := connectedComponentIn Hᶜ p0 with hU
  have hsegU := openSegment_subset_comp (H := H) hseg hp0
  have hba : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hloc : ∀ p ∈ openSegment ℝ a b, ∃ r > 0, ball p r ⊆ U ∧
      ∀ z ∈ ball p r, (wc a b z).im = 0 → z ∈ openSegment ℝ a b := by
    intro p hp
    obtain ⟨r, hr, hrH, hline⟩ := exists_ball_local hab hH hp (hseg p hp)
    exact ⟨r, hr, ball_subset_comp hrH (hsegU hp) hr, hline⟩
  have hDsub : ∀ p ∈ openSegment ℝ a b, ∀ r > 0, ball p r ⊆ U →
      ball p r ∩ leftHalf a b ⊆ U \ A := by
    intro p _ r _ hr z hz
    refine ⟨hr hz.1, fun hzA => ?_⟩
    have := hA z hzA
    have h2 : 0 < (wc a b z).im := hz.2
    linarith
  set m := a + (b - a) * ((1/2 : ℝ) : ℂ) with hm
  have hmseg : m ∈ openSegment ℝ a b := by
    rw [mem_openSegment_iff_wc hab, hm, wc_param hab]
    norm_num
  obtain ⟨rm, hrm, hrmU, _⟩ := hloc m hmseg
  set s0 := rm / (2 * ‖b - a‖) with hs0
  have hs0pos : 0 < s0 := by positivity
  set xL := a + (b - a) * (((1/2 : ℝ) : ℂ) + s0 * I) with hxL
  have hxLball : xL ∈ ball m rm := by
    rw [mem_ball, hxL, hm, dist_param]
    have : ((1/2 : ℝ) : ℂ) + s0 * I - ((1/2 : ℝ) : ℂ) = s0 * I := by ring
    rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hs0pos.le, hs0]
    field_simp
    linarith
  have hxLleft : xL ∈ leftHalf a b := by
    show 0 < (wc a b xL).im
    rw [hxL, wc_param hab]; simpa using hs0pos
  have hxLUA : xL ∈ U \ A := hDsub m hmseg rm hrm hrmU ⟨hxLball, hxLleft⟩
  refine ⟨xL, hxLUA, ?_⟩
  intro p hp
  obtain ⟨r, hr, hrU, hline⟩ := hloc p hp
  refine ⟨r, hr, hrU, hline, ?_⟩
  have hpw := (mem_openSegment_iff_wc hab p).mp hp
  set τ := (wc a b p).re with hτ
  have hpτ : p = a + (b - a) * (τ : ℂ) := by
    conv_lhs => rw [eq_param hab p]
    congr 2
    exact Complex.ext (by simp [hτ]) (by simp [hpw.1])
  obtain ⟨ε, hε, hstrip⟩ := exists_strip hab hH hseg (t1 := τ) (t2 := 1/2)
    ⟨hpw.2.1, hpw.2.2⟩ (by norm_num)
  set Q := box a b (uIcc τ (1/2)) (Ioo 0 ε) with hQ
  set Q' := box a b (uIcc τ (1/2)) (Ico 0 ε) with hQ'
  have hQ'H : Q' ⊆ Hᶜ := by
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    exact hstrip t ht s (by rw [abs_of_nonneg hs.1]; exact hs.2)
  have hQ'U : Q' ⊆ U := by
    rw [hU, connectedComponentIn_eq (hsegU hp)]
    refine (isPreconnected_box isPreconnected_uIcc (convex_Ico 0 ε).isPreconnected
      ).subset_connectedComponentIn ?_ hQ'H
    rw [hpτ]
    have := mem_box (a := a) (b := b) (left_mem_uIcc (a := τ) (b := 1/2))
      (show (0:ℝ) ∈ Ico 0 ε from ⟨le_rfl, hε⟩)
    simpa using this
  have hQUA : Q ⊆ U \ A := by
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    refine ⟨hQ'U (mem_box ht ⟨hs.1.le, hs.2⟩), fun hzA => ?_⟩
    have := hA _ hzA
    rw [wc_param hab] at this
    simp at this
    exact hs.1.ne' this
  have hDp : IsPreconnected (ball p r ∩ leftHalf a b) :=
    ((convex_ball p r).inter convex_leftHalf).isPreconnected
  have hDm : IsPreconnected (ball m rm ∩ leftHalf a b) :=
    ((convex_ball m rm).inter convex_leftHalf).isPreconnected
  have hQc : IsPreconnected Q :=
    isPreconnected_box isPreconnected_uIcc (convex_Ioo 0 ε).isPreconnected
  have hmeet : ∀ (t : ℝ) (c : ℂ) (ρ : ℝ), 0 < ρ → t ∈ uIcc τ (1/2) →
      c = a + (b - a) * (t : ℂ) →
      ∃ z, z ∈ ball c ρ ∩ leftHalf a b ∧ z ∈ Q := by
    intro t c ρ hρ ht hc
    set s := min (ε / 2) (ρ / (2 * ‖b - a‖)) with hsdef
    have hspos : 0 < s := lt_min (by positivity) (by positivity)
    refine ⟨a + (b - a) * (t + s * I), ⟨?_, ?_⟩, mem_box ht ⟨hspos, ?_⟩⟩
    · rw [mem_ball, hc, dist_param]
      have : (t : ℂ) + s * I - t = s * I := by ring
      rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hspos.le]
      have h1 : s ≤ ρ / (2 * ‖b - a‖) := min_le_right _ _
      calc ‖b - a‖ * s ≤ ‖b - a‖ * (ρ / (2 * ‖b - a‖)) := by gcongr
        _ = ρ / 2 := by field_simp
        _ < ρ := by linarith
    · show 0 < (wc a b _).im
      rw [wc_param hab]; simpa using hspos
    · have : s ≤ ε / 2 := min_le_left _ _
      linarith
  obtain ⟨z1, hz1D, hz1Q⟩ := hmeet τ p r hr left_mem_uIcc hpτ
  obtain ⟨z2, hz2D, hz2Q⟩ := hmeet (1/2) m rm hrm right_mem_uIcc (by rw [hm])
  have hU1 : IsPreconnected ((ball m rm ∩ leftHalf a b) ∪ Q) :=
    hDm.union z2 hz2D hz2Q hQc
  have hU2 : IsPreconnected (((ball m rm ∩ leftHalf a b) ∪ Q) ∪ (ball p r ∩ leftHalf a b)) :=
    hU1.union z1 (Or.inr hz1Q) hz1D hDp
  have hsub : ((ball m rm ∩ leftHalf a b) ∪ Q) ∪ (ball p r ∩ leftHalf a b) ⊆ U \ A := by
    refine union_subset (union_subset (hDsub m hmseg rm hrm hrmU) hQUA)
      (hDsub p hp r hr hrU)
  have := hU2.subset_connectedComponentIn (Or.inl (Or.inl ⟨hxLball, hxLleft⟩)) hsub
  exact fun z hz => this (Or.inr hz)
end Sides
section Cutting
variable {a b : ℂ}
lemma isClosed_segment' (a b : ℂ) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed
lemma cover_two {U A : Set ℂ} (hUc : IsPreconnected U) (hUA : IsOpen (U \ A))
    {xL xR : ℂ} (hxL : xL ∈ U \ A)
    (hloc : ∀ p ∈ A, ∃ r > 0, ball p r ⊆
      connectedComponentIn (U \ A) xL ∪ connectedComponentIn (U \ A) xR ∪ A) :
    ∀ z ∈ U \ A, z ∈ connectedComponentIn (U \ A) xL ∨ z ∈ connectedComponentIn (U \ A) xR := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨z, hz, hzL, hzR⟩ := hcon
  choose! r hr hrsub using hloc
  set CL := connectedComponentIn (U \ A) xL with hCL
  set CR := connectedComponentIn (U \ A) xR with hCR
  set Z := {y | y ∈ U \ A ∧ y ∉ CL ∧ y ∉ CR} with hZ
  set O := CL ∪ CR ∪ ⋃ p ∈ A, ball p (r p) with hO
  have hZo : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    apply Filter.mem_of_superset ((hUA.connectedComponentIn (x := y)).mem_nhds
      (mem_connectedComponentIn hy.1))
    intro w hw
    refine ⟨connectedComponentIn_subset _ _ hw, ?_, ?_⟩
    · intro hwL; apply hy.2.1
      rw [hCL, connectedComponentIn_eq hwL, ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hy.1
    · intro hwR; apply hy.2.2
      rw [hCR, connectedComponentIn_eq hwR, ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hy.1
  have hOo : IsOpen O :=
    ((hUA.connectedComponentIn).union hUA.connectedComponentIn).union
      (isOpen_biUnion fun _ _ => isOpen_ball)
  have hcov : U ⊆ Z ∪ O := by
    intro y hy
    by_cases hyA : y ∈ A
    · right; right
      exact mem_biUnion hyA (mem_ball_self (hr y hyA))
    · by_cases hyL : y ∈ CL
      · right; left; left; exact hyL
      · by_cases hyR : y ∈ CR
        · right; left; right; exact hyR
        · left; exact ⟨⟨hy, hyA⟩, hyL, hyR⟩
  obtain ⟨y, _, hyZ, hyO⟩ := hUc Z O hZo hOo hcov ⟨z, hz.1, hz, hzL, hzR⟩
    ⟨xL, hxL.1, Or.inl (Or.inl (mem_connectedComponentIn hxL))⟩
  rcases hyO with (hyL | hyR) | hyB
  · exact hyZ.2.1 hyL
  · exact hyZ.2.2 hyR
  · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hyB
    rcases hrsub p hp hyp with (h1 | h1) | h1
    · exact hyZ.2.1 h1
    · exact hyZ.2.2 h1
    · exact hyZ.1.2 h1
lemma div_param_eq (hab : a ≠ b) {w : ℂ} (hw : w ≠ 0) :
    (b - (a + (b - a) * w)) / (a - (a + (b - a) * w)) = (w - 1) / w := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [div_eq_div_iff (by
    intro h; apply hw
    have : (b - a) * w = 0 := by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_left hba) hw]
  ring
lemma arg_jump_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    π / 2 < arg ((((1/2 : ℝ) : ℂ) + s * I - 1) / (((1/2 : ℝ) : ℂ) + s * I)) := by
  set q := (((1/2 : ℝ) : ℂ) + s * I - 1) / (((1/2 : ℝ) : ℂ) + s * I) with hq
  have hn : 0 < normSq (((1/2 : ℝ) : ℂ) + s * I) := by
    rw [normSq_pos]; intro h
    have := congrArg Complex.re h; simp at this
  have hre : q.re < 0 := by
    rw [hq, div_re]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, one_re, sub_im, add_im,
      mul_im, one_im]
    rw [← add_div]
    apply div_neg_of_neg_of_pos _ hn
    nlinarith
  have him : 0 < q.im := by
    rw [hq, div_im]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, one_re, sub_im, add_im,
      mul_im, one_im]
    rw [← sub_div]
    apply div_pos _ hn
    nlinarith
  have h1 : ¬ |arg q| ≤ π / 2 := by rw [abs_arg_le_pi_div_two_iff]; linarith
  have h2 : 0 ≤ arg q := arg_nonneg_iff.mpr him.le
  rw [abs_of_nonneg h2] at h1
  linarith
lemma arg_jump_neg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    arg ((((1/2 : ℝ) : ℂ) + ((-s : ℝ) : ℂ) * I - 1) / (((1/2 : ℝ) : ℂ) + ((-s : ℝ) : ℂ) * I))
      < -(π / 2) := by
  set q := (((1/2 : ℝ) : ℂ) + ((-s : ℝ) : ℂ) * I - 1) / (((1/2 : ℝ) : ℂ) + ((-s : ℝ) : ℂ) * I)
    with hq
  have hn : 0 < normSq (((1/2 : ℝ) : ℂ) + ((-s : ℝ) : ℂ) * I) := by
    rw [normSq_pos]; intro h
    have := congrArg Complex.re h; simp at this
  have hre : q.re < 0 := by
    rw [hq, div_re]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, one_re, sub_im, add_im,
      mul_im, one_im]
    rw [← add_div]
    apply div_neg_of_neg_of_pos _ hn
    nlinarith
  have him : q.im < 0 := by
    rw [hq, div_im]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, one_re, sub_im, add_im,
      mul_im, one_im]
    rw [← sub_div]
    apply div_neg_of_neg_of_pos _ hn
    nlinarith
  have h1 : ¬ |arg q| ≤ π / 2 := by rw [abs_arg_le_pi_div_two_iff]; linarith
  have h2 : arg q < 0 := arg_neg_iff.mpr him
  rw [abs_of_neg h2] at h1
  linarith
lemma polyline_subset {H : Set ℂ} : ∀ (u : ℂ) (l : List ℂ),
    List.IsChain (fun x y => segment ℝ x y ⊆ H) (u :: l) → u ∈ H → polyline (u :: l) ⊆ H
  | u, [], _, hu => by simpa [polyline] using hu
  | u, v :: l, h, _ => by
    rw [List.isChain_cons_cons] at h
    refine union_subset h.1 (polyline_subset v l h.2 (h.1 (right_mem_segment ℝ u v)))
lemma encard_comps_cut_cycle {H : Set ℂ} (hH : IsClosed H) (hab : a ≠ b) (ha : a ∈ H)
    (hb : b ∈ H) (hseg : ∀ z ∈ openSegment ℝ a b, z ∉ H) {l : List ℂ}
    (hchain : List.IsChain (fun x y => segment ℝ x y ⊆ H) (b :: l))
    (hlast : (b :: l).getLast (by simp) = a) {p0 : ℂ} (hp0 : p0 ∈ openSegment ℝ a b) :
    (comps (connectedComponentIn Hᶜ p0 \ openSegment ℝ a b)).encard = 2 := by
  set U := connectedComponentIn Hᶜ p0 with hU
  set A := openSegment ℝ a b with hAdef
  have hA : ∀ z ∈ A, (wc a b z).im = 0 := fun z hz => ((mem_openSegment_iff_wc hab z).mp hz).1
  have hA' : ∀ z ∈ A, (wc b a z).im = 0 := by
    intro z hz; rw [wc_swap hab, sub_im, one_im, hA z hz]; ring
  have hseg' : ∀ z ∈ openSegment ℝ b a, z ∉ H := by rw [openSegment_symm]; exact hseg
  have hp0' : p0 ∈ openSegment ℝ b a := by rw [openSegment_symm]; exact hp0
  obtain ⟨xL, hxL, hL⟩ := exists_left_comp hab hH hseg hA hp0
  obtain ⟨xR, hxR, hR⟩ := exists_left_comp hab.symm hH hseg' hA' hp0'
  set CL := connectedComponentIn (U \ A) xL with hCL
  set CR := connectedComponentIn (U \ A) xR with hCR
  have hUH : U ⊆ Hᶜ := connectedComponentIn_subset _ _
  have hUA : IsOpen (U \ A) := by
    have : U \ A = U ∩ (segment ℝ a b)ᶜ := by
      ext z
      simp only [mem_diff, mem_inter_iff, mem_compl_iff, hAdef,
        ← insert_endpoints_openSegment, mem_insert_iff, not_or]
      constructor
      · rintro ⟨hz, hzA⟩
        exact ⟨hz, fun h => hUH hz (h ▸ ha), fun h => hUH hz (h ▸ hb), hzA⟩
      · rintro ⟨hz, _, _, hzA⟩; exact ⟨hz, hzA⟩
    rw [this]
    exact (hH.isOpen_compl.connectedComponentIn).inter (isClosed_segment' a b).isOpen_compl
  have hloc : ∀ p ∈ A, ∃ r > 0, ball p r ⊆ CL ∪ CR ∪ A := by
    intro p hp
    obtain ⟨r1, hr1, -, hline, hsub1⟩ := hL p hp
    obtain ⟨r2, hr2, -, -, hsub2⟩ := hR p (by rw [openSegment_symm]; exact hp)
    refine ⟨min r1 r2, lt_min hr1 hr2, ?_⟩
    intro z hz
    have hz1 : z ∈ ball p r1 := ball_subset_ball (min_le_left _ _) hz
    have hz2 : z ∈ ball p r2 := ball_subset_ball (min_le_right _ _) hz
    rcases lt_trichotomy (wc a b z).im 0 with h | h | h
    · left; right; exact hsub2 ⟨hz2, (mem_leftHalf_swap hab z).mpr h⟩
    · right; exact hline z hz1 h
    · left; left; exact hsub1 ⟨hz1, h⟩
  have hcov := cover_two isPreconnected_connectedComponentIn hUA hxL hloc
  rw [comps_eq_pair hxL hxR hcov]
  apply encard_pair
  intro hLR
  have hba : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  set m := a + (b - a) * ((1/2 : ℝ) : ℂ) with hm
  have hmseg : m ∈ A := by
    rw [hAdef, mem_openSegment_iff_wc hab, hm, wc_param hab]
    norm_num
  obtain ⟨r1, hr1, -, -, hsub1⟩ := hL m hmseg
  obtain ⟨r2, hr2, -, -, hsub2⟩ := hR m (by rw [openSegment_symm]; exact hmseg)
  have hmH : m ∉ H := hseg m hmseg
  have hpolyH : polyline (b :: l) ⊆ H := polyline_subset b l hchain hb
  have hgc := continuousAt_windSum m b l (fun h => hmH (hpolyH h))
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp hgc (π / 2) (by positivity)
  set r0 := min (min r1 r2) (min δ (‖b - a‖ / 2)) with hr0
  have hr0pos : 0 < r0 := lt_min (lt_min hr1 hr2) (lt_min hδ (by positivity))
  set s := r0 / (2 * ‖b - a‖) with hs
  have hspos : 0 < s := by positivity
  have hs_half : s < 1 / 2 := by
    rw [hs, div_lt_iff₀ (by positivity)]
    have : r0 ≤ ‖b - a‖ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hdist : ∀ σ : ℝ, |σ| = s →
      dist (a + (b - a) * (((1/2 : ℝ) : ℂ) + σ * I)) m = r0 / 2 := by
    intro σ hσ
    rw [hm, dist_param]
    have : ((1/2 : ℝ) : ℂ) + σ * I - ((1/2 : ℝ) : ℂ) = σ * I := by ring
    rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, hσ, hs]
    field_simp
  set xL' := a + (b - a) * (((1/2 : ℝ) : ℂ) + s * I) with hxL'
  set xR' := a + (b - a) * (((1/2 : ℝ) : ℂ) + ((-s : ℝ) : ℂ) * I) with hxR'
  have hdL : dist xL' m < r0 := by rw [hdist s (abs_of_pos hspos)]; linarith
  have hdR : dist xR' m < r0 := by rw [hdist (-s) (by rw [abs_neg, abs_of_pos hspos])]; linarith
  have hr0r1 : r0 ≤ r1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr0r2 : r0 ≤ r2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr0δ : r0 ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hxL'C : xL' ∈ CL := by
    refine hsub1 ⟨lt_of_lt_of_le hdL hr0r1, ?_⟩
    show 0 < (wc a b xL').im
    rw [hxL', wc_param hab]; simpa using hspos
  have hxR'C : xR' ∈ CR := by
    refine hsub2 ⟨lt_of_lt_of_le hdR hr0r2, ?_⟩
    rw [mem_leftHalf_swap hab, hxR', wc_param hab]; simpa using hspos
  have hclosed : (a :: b :: l).getLast (by simp) = a := by
    rw [List.getLast_cons_cons]; exact hlast
  have havoid : ∀ y ∈ CL, y ∉ polyline (a :: b :: l) := by
    intro y hy hpoly
    have hyUA : y ∈ U \ A := connectedComponentIn_subset _ _ hy
    rcases hpoly with hy1 | hy1
    · rw [← insert_endpoints_openSegment] at hy1
      rcases hy1 with rfl | rfl | hy1
      · exact hUH hyUA.1 ha
      · exact hUH hyUA.1 hb
      · exact hyUA.2 hy1
    · exact hUH hyUA.1 (hpolyH hy1)
  have heq := windSum_eq_of_isPreconnected isPreconnected_connectedComponentIn a (b :: l)
    hclosed havoid hxL'C (by show xR' ∈ connectedComponentIn (U \ A) xL; rw [hLR]; exact hxR'C)
  simp only [windSum] at heq
  have hw1 : (((1/2 : ℝ) : ℂ) + s * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hw2 : (((1/2 : ℝ) : ℂ) + ((-s : ℝ) : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [hxL', hxR', div_param_eq hab hw1, div_param_eq hab hw2] at heq
  have hj1 := arg_jump_pos hspos hs_half
  have hj2 := arg_jump_neg hspos hs_half
  have hgL := hδg (lt_of_lt_of_le hdL hr0δ)
  have hgR := hδg (lt_of_lt_of_le hdR hr0δ)
  rw [Real.dist_eq, abs_lt] at hgL hgR
  rw [← hxL', ← hxR'] at heq
  linarith
lemma convex_re_gt (c : ℝ) : Convex ℝ {z | c < (wc a b z).re} := by
  intro x hx y hy s t hs ht hst
  have hx' : c < (wc a b x).re := hx
  have hy' : c < (wc a b y).re := hy
  show c < (wc a b (s • x + t • y)).re
  rw [wc_combo x y s t hst, add_re, re_ofReal_mul, re_ofReal_mul]
  by_cases hs0 : s = 0
  · have : t = 1 := by linarith
    rw [this, hs0]; simp; linarith
  · have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have h1 := mul_pos hs' (sub_pos.mpr hx')
    have h2 := mul_nonneg ht (sub_pos.mpr hy').le
    have key : s * (wc a b x).re + t * (wc a b y).re - c =
        s * ((wc a b x).re - c) + t * ((wc a b y).re - c) := by linear_combination c * hst
    linarith
lemma encard_comps_cut_leaf {H : Set ℂ} (hH : IsClosed H) (hab : a ≠ b) (ha : a ∈ H)
    (hb : b ∉ H) (hseg : ∀ z ∈ openSegment ℝ a b, z ∉ H) {p0 : ℂ}
    (hp0 : p0 ∈ openSegment ℝ a b) :
    (comps (connectedComponentIn Hᶜ p0 \ insert b (openSegment ℝ a b))).encard = 1 := by
  set U := connectedComponentIn Hᶜ p0 with hU
  set A := insert b (openSegment ℝ a b) with hAdef
  have hwb : wc a b b = 1 := by
    have : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    simp [wc, this]
  have hA : ∀ z ∈ A, (wc a b z).im = 0 := by
    rintro z (rfl | hz)
    · rw [hwb]; simp
    · exact ((mem_openSegment_iff_wc hab z).mp hz).1
  have hA' : ∀ z ∈ A, (wc b a z).im = 0 := by
    intro z hz; rw [wc_swap hab, sub_im, one_im, hA z hz]; ring
  have hseg' : ∀ z ∈ openSegment ℝ b a, z ∉ H := by rw [openSegment_symm]; exact hseg
  have hp0' : p0 ∈ openSegment ℝ b a := by rw [openSegment_symm]; exact hp0
  obtain ⟨xL, hxL, hL⟩ := exists_left_comp hab hH hseg hA hp0
  obtain ⟨xR, hxR, hR⟩ := exists_left_comp hab.symm hH hseg' hA' hp0'
  set CL := connectedComponentIn (U \ A) xL with hCL
  set CR := connectedComponentIn (U \ A) xR with hCR
  have hUH : U ⊆ Hᶜ := connectedComponentIn_subset _ _
  have hsegU : openSegment ℝ a b ⊆ U := openSegment_subset_comp hseg hp0
  have hUA : IsOpen (U \ A) := by
    have : U \ A = U ∩ (segment ℝ a b)ᶜ := by
      ext z
      simp only [mem_diff, mem_inter_iff, mem_compl_iff, hAdef,
        ← insert_endpoints_openSegment, mem_insert_iff, not_or]
      constructor
      · rintro ⟨hz, hzb, hzA⟩
        exact ⟨hz, fun h => hUH hz (h ▸ ha), hzb, hzA⟩
      · rintro ⟨hz, _, hzb, hzA⟩; exact ⟨hz, hzb, hzA⟩
    rw [this]
    exact (hH.isOpen_compl.connectedComponentIn).inter (isClosed_segment' a b).isOpen_compl
  have hba : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  obtain ⟨r0, hr0, hr0H⟩ := Metric.isOpen_iff.mp hH.isOpen_compl b hb
  set ρ := min r0 (‖b - a‖ / 2) with hρ
  have hρpos : 0 < ρ := lt_min hr0 (by positivity)
  set σ := ρ / (4 * ‖b - a‖) with hσ
  have hσpos : 0 < σ := by positivity
  have hσρ : σ * ‖b - a‖ = ρ / 4 := by rw [hσ]; field_simp
  have hσ1 : σ < 1 / 2 := by
    have : ρ ≤ ‖b - a‖ / 2 := min_le_right _ _
    rw [hσ, div_lt_iff₀ (by positivity)]; linarith
  set p1 := a + (b - a) * (((1 - σ : ℝ)) : ℂ) with hp1
  have hp1seg : p1 ∈ openSegment ℝ a b := by
    rw [mem_openSegment_iff_wc hab, hp1, wc_param hab]
    simp only [ofReal_im, ofReal_re, true_and]
    constructor <;> linarith
  have hbeq : b = a + (b - a) * ((1 : ℝ) : ℂ) := by push_cast; ring
  have hdist_b : ∀ w : ℂ, dist (a + (b - a) * w) b = ‖b - a‖ * ‖w - 1‖ := by
    intro w; rw [dist_eq_norm, ← norm_mul]; congr 1; ring
  have hp1ball : p1 ∈ ball b ρ := by
    rw [mem_ball, hp1, hdist_b]
    have : ((1 - σ : ℝ) : ℂ) - 1 = ((-σ : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hσpos, mul_comm, hσρ]
    linarith
  have hballH : ball b ρ ⊆ Hᶜ := (ball_subset_ball (min_le_left _ _)).trans hr0H
  have hballU : ball b ρ ⊆ U := by
    rw [hU, connectedComponentIn_eq (hsegU hp1seg)]
    exact (convex_ball b ρ).isPreconnected.subset_connectedComponentIn hp1ball hballH
  have hnotA : ∀ z, (wc a b z).im ≠ 0 ∨ 1 < (wc a b z).re → z ∉ A := by
    intro z hz hzA
    rcases hzA with rfl | hzA
    · rw [hwb] at hz; simp at hz
    · rw [mem_openSegment_iff_wc hab] at hzA
      rcases hz with hz | hz
      · exact hz hzA.1
      · linarith [hzA.2.2]
  set BL := ball b ρ ∩ leftHalf a b with hBL
  set BR := ball b ρ ∩ leftHalf b a with hBR
  set BK := ball b ρ ∩ {z | 1 < (wc a b z).re} with hBK
  have hBLsub : BL ⊆ U \ A := fun z hz =>
    ⟨hballU hz.1, hnotA z (Or.inl (ne_of_gt hz.2))⟩
  have hBRsub : BR ⊆ U \ A := fun z hz =>
    ⟨hballU hz.1, hnotA z (Or.inl (ne_of_lt ((mem_leftHalf_swap hab z).mp hz.2)))⟩
  have hBKsub : BK ⊆ U \ A := fun z hz => ⟨hballU hz.1, hnotA z (Or.inr hz.2)⟩
  have hBLc : IsPreconnected BL := ((convex_ball b ρ).inter convex_leftHalf).isPreconnected
  have hBRc : IsPreconnected BR := ((convex_ball b ρ).inter convex_leftHalf).isPreconnected
  have hBKc : IsPreconnected BK := ((convex_ball b ρ).inter (convex_re_gt 1)).isPreconnected
  have hnear : ∀ w : ℂ, ‖w - 1‖ * ‖b - a‖ < ρ → a + (b - a) * w ∈ ball b ρ := by
    intro w hw; rw [mem_ball, hdist_b, mul_comm]; exact hw
  obtain ⟨r1, hr1, -, -, hsub1⟩ := hL p1 hp1seg
  obtain ⟨r2, hr2, -, -, hsub2⟩ := hR p1 (by rw [openSegment_symm]; exact hp1seg)
  set τ := min σ (min r1 r2 / (2 * ‖b - a‖)) with hτ
  have hτpos : 0 < τ := lt_min hσpos (by have := lt_min hr1 hr2; positivity)
  have hτσ : τ ≤ σ := min_le_left _ _
  have hτr : τ * ‖b - a‖ ≤ min r1 r2 / 2 := by
    have : τ ≤ min r1 r2 / (2 * ‖b - a‖) := min_le_right _ _
    calc τ * ‖b - a‖ ≤ min r1 r2 / (2 * ‖b - a‖) * ‖b - a‖ := by gcongr
      _ = min r1 r2 / 2 := by field_simp
  have hnorm2 : ∀ x y : ℝ, ‖((x : ℂ) + y * I)‖ ≤ |x| + |y| := by
    intro x y
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hpt : ∀ ε : ℝ, |ε| = τ → a + (b - a) * (((1 - σ : ℝ) : ℂ) + ε * I) ∈ ball b ρ ∧
      a + (b - a) * (((1 - σ : ℝ) : ℂ) + ε * I) ∈ ball p1 r1 ∧
      a + (b - a) * (((1 - σ : ℝ) : ℂ) + ε * I) ∈ ball p1 r2 := by
    intro ε hε
    have hd1 : dist (a + (b - a) * (((1 - σ : ℝ) : ℂ) + ε * I)) p1 = τ * ‖b - a‖ := by
      rw [hp1, dist_param]
      have : ((1 - σ : ℝ) : ℂ) + ε * I - ((1 - σ : ℝ) : ℂ) = ε * I := by ring
      rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, hε, mul_comm]
    have hm1 : min r1 r2 ≤ r1 := min_le_left _ _
    have hm2 : min r1 r2 ≤ r2 := min_le_right _ _
    have hmpos : 0 < min r1 r2 := lt_min hr1 hr2
    refine ⟨hnear _ ?_, ?_, ?_⟩
    · have : ((1 - σ : ℝ) : ℂ) + ε * I - 1 = ((-σ : ℝ) : ℂ) + ε * I := by push_cast; ring
      rw [this]
      calc ‖((-σ : ℝ) : ℂ) + ε * I‖ * ‖b - a‖ ≤ (|-σ| + |ε|) * ‖b - a‖ := by
            gcongr; exact hnorm2 _ _
        _ = σ * ‖b - a‖ + τ * ‖b - a‖ := by rw [abs_neg, abs_of_pos hσpos, hε]; ring
        _ ≤ σ * ‖b - a‖ + σ * ‖b - a‖ := by gcongr
        _ < ρ := by rw [hσρ]; linarith
    · rw [mem_ball, hd1]; linarith
    · rw [mem_ball, hd1]; linarith
  set zL := a + (b - a) * (((1 - σ : ℝ) : ℂ) + τ * I) with hzL
  set zR := a + (b - a) * (((1 - σ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I) with hzR
  obtain ⟨hzLb, hzL1, -⟩ := hpt τ (abs_of_pos hτpos)
  obtain ⟨hzRb, -, hzR2⟩ := hpt (-τ) (by rw [abs_neg, abs_of_pos hτpos])
  have hzLleft : zL ∈ leftHalf a b := by
    show 0 < (wc a b zL).im; rw [hzL, wc_param hab]; simpa using hτpos
  have hzRright : zR ∈ leftHalf b a := by
    rw [mem_leftHalf_swap hab, hzR, wc_param hab]; simpa using hτpos
  have hzLC : zL ∈ CL := hsub1 ⟨hzL1, hzLleft⟩
  have hzRC : zR ∈ CR := hsub2 ⟨hzR2, hzRright⟩
  have hBL_CL : BL ⊆ CL := by
    rw [hCL, connectedComponentIn_eq hzLC]
    exact hBLc.subset_connectedComponentIn ⟨hzLb, hzLleft⟩ hBLsub
  have hBR_CR : BR ⊆ CR := by
    rw [hCR, connectedComponentIn_eq hzRC]
    exact hBRc.subset_connectedComponentIn ⟨hzRb, hzRright⟩ hBRsub
  set κ := ρ / (4 * ‖b - a‖) with hκ
  have hκpos : 0 < κ := by positivity
  have hback : ∀ ε : ℝ, |ε| = κ → a + (b - a) * (((1 + κ : ℝ) : ℂ) + ε * I) ∈ BK := by
    intro ε hε
    refine ⟨hnear _ ?_, ?_⟩
    · have : ((1 + κ : ℝ) : ℂ) + ε * I - 1 = ((κ : ℝ) : ℂ) + ε * I := by push_cast; ring
      rw [this]
      calc ‖((κ : ℝ) : ℂ) + ε * I‖ * ‖b - a‖ ≤ (|κ| + |ε|) * ‖b - a‖ := by
            gcongr; exact hnorm2 _ _
        _ = 2 * (κ * ‖b - a‖) := by rw [abs_of_pos hκpos, hε]; ring
        _ = ρ / 2 := by rw [hκ]; field_simp; ring
        _ < ρ := by linarith
    · show 1 < (wc a b _).re
      rw [wc_param hab]; simp; linarith
  set kL := a + (b - a) * (((1 + κ : ℝ) : ℂ) + κ * I) with hkLdef
  set kR := a + (b - a) * (((1 + κ : ℝ) : ℂ) + ((-κ : ℝ) : ℂ) * I) with hkRdef
  have hkL : kL ∈ BK := hback κ (abs_of_pos hκpos)
  have hkR : kR ∈ BK := hback (-κ) (by rw [abs_neg, abs_of_pos hκpos])
  have hkLleft : kL ∈ BL := ⟨hkL.1, by
    show 0 < (wc a b kL).im; rw [hkLdef, wc_param hab]; simpa using hκpos⟩
  have hkRright : kR ∈ BR := ⟨hkR.1, by
    rw [mem_leftHalf_swap hab, hkRdef, wc_param hab]; simpa using hκpos⟩
  have hBK_CL : BK ⊆ CL := by
    rw [hCL, connectedComponentIn_eq (hBL_CL hkLleft)]
    exact hBKc.subset_connectedComponentIn hkL hBKsub
  have hCLR : CR = CL := by
    rw [hCR, connectedComponentIn_eq (hBR_CR hkRright), hCL,
      connectedComponentIn_eq (hBK_CL hkR)]
  have hloc : ∀ p ∈ A, ∃ r > 0, ball p r ⊆ CL ∪ CR ∪ A := by
    intro p hp
    rcases hp with hpb | hp
    · rw [hpb]
      refine ⟨ρ, hρpos, ?_⟩
      intro z hz
      rcases lt_trichotomy (wc a b z).im 0 with h | h | h
      · left; right; exact hBR_CR ⟨hz, (mem_leftHalf_swap hab z).mpr h⟩
      · rcases lt_or_ge 1 (wc a b z).re with h1 | h1
        · left; left; exact hBK_CL ⟨hz, h1⟩
        · right
          have hdz : ‖wc a b z - 1‖ * ‖b - a‖ < ‖b - a‖ / 2 := by
            have h' := norm_wc_sub hab z b
            rw [hwb] at h'
            rw [h']; exact lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _)
          have hdz' : ‖wc a b z - 1‖ < 1 / 2 := by
            rw [← lt_div_iff₀ hba] at hdz
            calc ‖wc a b z - 1‖ < ‖b - a‖ / 2 / ‖b - a‖ := hdz
              _ = 1 / 2 := by field_simp
          have hre := (abs_re_le_norm (wc a b z - 1)).trans_lt hdz'
          rw [sub_re, one_re, abs_lt] at hre
          rcases h1.lt_or_eq with h1 | h1
          · right
            rw [mem_openSegment_iff_wc hab]
            exact ⟨h, by linarith, h1⟩
          · left
            have : wc a b z = 1 := Complex.ext (by simp [h1]) (by simp [h])
            rw [eq_param hab z, this]; ring
      · left; left; exact hBL_CL ⟨hz, h⟩
    · obtain ⟨r1, hr1, -, hline, hsub1⟩ := hL p hp
      obtain ⟨r2, hr2, -, -, hsub2⟩ := hR p (by rw [openSegment_symm]; exact hp)
      refine ⟨min r1 r2, lt_min hr1 hr2, ?_⟩
      intro z hz
      have hz1 : z ∈ ball p r1 := ball_subset_ball (min_le_left _ _) hz
      have hz2 : z ∈ ball p r2 := ball_subset_ball (min_le_right _ _) hz
      rcases lt_trichotomy (wc a b z).im 0 with h | h | h
      · left; right; exact hsub2 ⟨hz2, (mem_leftHalf_swap hab z).mpr h⟩
      · right; right; exact hline z hz1 h
      · left; left; exact hsub1 ⟨hz1, h⟩
  have hcov := cover_two isPreconnected_connectedComponentIn hUA hxL hloc
  rw [comps_eq_singleton hxL (fun z hz => by
    rcases hcov z hz with h | h
    · exact h
    · rw [← hCR, hCLR] at h; exact h)]
  exact encard_singleton _
end Cutting
section AddEdge
variable {a b : ℂ}
lemma exists_mem_openSegment (hab : a ≠ b) : ∃ p, p ∈ openSegment ℝ a b :=
  ⟨a + (b - a) * ((1/2 : ℝ) : ℂ), by rw [mem_openSegment_iff_wc hab, wc_param hab]; norm_num⟩
lemma encard_comps_add_cycle_edge {H : Set ℂ} (hH : IsClosed H) (hab : a ≠ b) (ha : a ∈ H)
    (hb : b ∈ H) (hseg : ∀ z ∈ openSegment ℝ a b, z ∉ H) {l : List ℂ}
    (hchain : List.IsChain (fun x y => segment ℝ x y ⊆ H) (b :: l))
    (hlast : (b :: l).getLast (by simp) = a) :
    (comps (H ∪ segment ℝ a b)ᶜ).encard = (comps Hᶜ).encard + 1 := by
  obtain ⟨p0, hp0⟩ := exists_mem_openSegment hab
  have hcompl : (H ∪ segment ℝ a b)ᶜ = Hᶜ \ openSegment ℝ a b := by
    ext z
    simp only [mem_compl_iff, mem_union, mem_diff, ← insert_endpoints_openSegment,
      mem_insert_iff, not_or]
    constructor
    · rintro ⟨h1, _, _, h4⟩; exact ⟨h1, h4⟩
    · rintro ⟨h1, h4⟩
      exact ⟨h1, fun h => h1 (h ▸ ha), fun h => h1 (h ▸ hb), h4⟩
  have h1 := encard_comps_diff (S := Hᶜ) (A := openSegment ℝ a b) (hseg p0 hp0)
    (openSegment_subset_comp hseg hp0)
  rw [encard_comps_cut_cycle hH hab ha hb hseg hchain hlast hp0] at h1
  rw [hcompl]
  apply ENat.add_left_injective_of_ne_top (n := 1) (by simp)
  convert h1 using 1 <;> norm_num [add_assoc]
lemma encard_comps_add_leaf_edge {H : Set ℂ} (hH : IsClosed H) (hab : a ≠ b) (ha : a ∈ H)
    (hb : b ∉ H) (hseg : ∀ z ∈ openSegment ℝ a b, z ∉ H) :
    (comps (H ∪ segment ℝ a b)ᶜ).encard = (comps Hᶜ).encard := by
  obtain ⟨p0, hp0⟩ := exists_mem_openSegment hab
  have hcompl : (H ∪ segment ℝ a b)ᶜ = Hᶜ \ insert b (openSegment ℝ a b) := by
    ext z
    simp only [mem_compl_iff, mem_union, mem_diff, ← insert_endpoints_openSegment,
      mem_insert_iff, not_or]
    constructor
    · rintro ⟨h1, _, h3, h4⟩; exact ⟨h1, h3, h4⟩
    · rintro ⟨h1, h3, h4⟩
      exact ⟨h1, fun h => h1 (h ▸ ha), h3, h4⟩
  have hA : insert b (openSegment ℝ a b) ⊆ connectedComponentIn Hᶜ p0 := by
    have hconv : IsPreconnected (insert b (openSegment ℝ a b)) := by
      have : insert b (openSegment ℝ a b) = (fun t : ℝ => a + (b - a) * t) '' Ioc 0 1 := by
        ext z
        simp only [mem_insert_iff, mem_image, mem_Ioc]
        constructor
        · rintro (rfl | hz)
          · exact ⟨1, ⟨one_pos, le_rfl⟩, by push_cast; ring⟩
          · rw [mem_openSegment_iff_wc hab] at hz
            refine ⟨(wc a b z).re, ⟨hz.2.1, hz.2.2.le⟩, ?_⟩
            conv_rhs => rw [eq_param hab z]
            congr 2
            exact Complex.ext (by simp) (by simp [hz.1])
        · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
          rcases h1.lt_or_eq with h1 | rfl
          · right
            rw [mem_openSegment_iff_wc hab, wc_param hab]
            exact ⟨ofReal_im t, by rw [ofReal_re]; exact h0, by rw [ofReal_re]; exact h1⟩
          · left; push_cast; ring
      rw [this]
      exact isPreconnected_Ioc.image _ (by fun_prop)
    refine hconv.subset_connectedComponentIn (Or.inr hp0) ?_
    rintro z (rfl | hz)
    · exact hb
    · exact hseg z hz
  have h1 := encard_comps_diff (S := Hᶜ) (A := insert b (openSegment ℝ a b)) (hseg p0 hp0) hA
  rw [encard_comps_cut_leaf hH hab ha hb hseg hp0] at h1
  rw [hcompl]
  exact ENat.add_left_injective_of_ne_top (n := 1) (by simp) h1
end AddEdge
section PlaneGraph
def edgeSeg (e : Sym2 ℂ) : Set ℂ :=
  Sym2.lift ⟨fun a b => segment ℝ a b, fun a b => segment_symm ℝ a b⟩ e
@[simp] lemma edgeSeg_mk (a b : ℂ) : edgeSeg s(a, b) = segment ℝ a b := rfl
structure IsPlaneGraph (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : Prop where
  mem_V : ∀ e ∈ E, ∀ v ∈ e, v ∈ V
  not_diag : ∀ e ∈ E, ¬ e.IsDiag
  vertex_mem : ∀ e ∈ E, ∀ v ∈ V, v ∈ edgeSeg e → v ∈ e
  inter : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ∀ z ∈ edgeSeg e, z ∈ edgeSeg e' → z ∈ e
def drawing (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : Set ℂ :=
  (V : Set ℂ) ∪ ⋃ e ∈ E, edgeSeg e
def faces (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : Set (Set ℂ) :=
  comps (drawing V E)ᶜ
def GraphConnected (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : Prop :=
  V.Nonempty ∧ ∀ u ∈ V, ∀ v ∈ V, Relation.ReflTransGen (fun x y => s(x, y) ∈ E) u v
lemma isClosed_edgeSeg (e : Sym2 ℂ) : IsClosed (edgeSeg e) := by
  induction e using Sym2.ind with
  | _ a b => exact isClosed_segment' a b
lemma isClosed_drawing (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : IsClosed (drawing V E) :=
  V.finite_toSet.isClosed.union (E.finite_toSet.isClosed_biUnion fun e _ => isClosed_edgeSeg e)
lemma drawing_insert_edge (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (e : Sym2 ℂ) :
    drawing V (insert e E) = drawing V E ∪ edgeSeg e := by
  simp only [drawing, Finset.set_biUnion_insert]
  ext z; simp only [mem_union]; tauto
lemma drawing_insert_vertex (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (v w : ℂ) :
    drawing (insert v V) (insert s(w, v) E) = drawing V E ∪ segment ℝ w v := by
  rw [drawing_insert_edge, edgeSeg_mk]
  simp only [drawing, Finset.coe_insert]
  ext z
  simp only [mem_union, mem_insert_iff]
  constructor
  · rintro (((rfl | h) | h) | h)
    · right; exact right_mem_segment ℝ w z
    · left; left; exact h
    · left; right; exact h
    · right; exact h
  · rintro ((h | h) | h)
    · left; left; right; exact h
    · left; right; exact h
    · right; exact h
lemma openSegment_not_mem_drawing {V V' : Finset ℂ} {E E' : Finset (Sym2 ℂ)} {a b : ℂ}
    (hP : IsPlaneGraph V' E') (he : s(a, b) ∈ E') (hV : V ⊆ V') (hE : E ⊆ E'.erase s(a, b)) :
    ∀ z ∈ openSegment ℝ a b, z ∉ drawing V E := by
  have hab : a ≠ b := fun h => hP.not_diag _ he (by simp [h])
  intro z hz hzd
  have hend : z ∈ s(a, b) := by
    rcases hzd with hzV | hzE
    · exact hP.vertex_mem _ he z (hV hzV) (openSegment_subset_segment ℝ a b hz)
    · obtain ⟨e', he', hze'⟩ := mem_iUnion₂.mp hzE
      have he'E := hE he'
      rw [Finset.mem_erase] at he'E
      exact hP.inter _ he e' he'E.2 (Ne.symm he'E.1) z (openSegment_subset_segment ℝ a b hz) hze'
  rcases Sym2.mem_iff.mp hend with rfl | rfl
  · exact hab ((left_mem_openSegment_iff).mp hz)
  · exact hab ((right_mem_openSegment_iff).mp hz)
lemma IsPlaneGraph.mono {V V' : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (hP : IsPlaneGraph V' E')
    (hV : V ⊆ V') (hE : E ⊆ E') (hEV : ∀ e ∈ E, ∀ v ∈ e, v ∈ V) : IsPlaneGraph V E where
  mem_V := hEV
  not_diag e he := hP.not_diag e (hE he)
  vertex_mem e he v hv := hP.vertex_mem e (hE he) v (hV hv)
  inter e he e' he' := hP.inter e (hE he) e' (hE he')
lemma encard_faces_insert_cycle {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {a b : ℂ}
    (hP : IsPlaneGraph V (insert s(a, b) E)) (heE : s(a, b) ∉ E)
    (hreach : Relation.ReflTransGen (fun x y => s(x, y) ∈ E) b a) (ha : a ∈ V) :
    (faces V (insert s(a, b) E)).encard = (faces V E).encard + 1 := by
  have hab : a ≠ b := fun h => hP.not_diag _ (Finset.mem_insert_self _ _) (by simp [h])
  have hb : b ∈ V := hP.mem_V _ (Finset.mem_insert_self _ _) b (by simp)
  have hseg := openSegment_not_mem_drawing hP (Finset.mem_insert_self _ _) subset_rfl
    (by intro e he; rw [Finset.mem_erase]; exact ⟨fun h => heE (h ▸ he), Finset.mem_insert_of_mem he⟩)
  obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hreach
  have hchain : List.IsChain (fun x y => segment ℝ x y ⊆ drawing V E) (b :: l) := by
    refine hl.imp ?_
    intro x y hxy z hz
    right
    exact mem_iUnion₂.mpr ⟨_, hxy, hz⟩
  unfold faces
  rw [drawing_insert_edge, edgeSeg_mk]
  exact encard_comps_add_cycle_edge (isClosed_drawing V E) hab (Or.inl ha) (Or.inl hb) hseg
    hchain hlast
lemma encard_faces_insert_leaf {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v w : ℂ}
    (hP : IsPlaneGraph (insert v V) (insert s(w, v) E)) (hv : v ∉ V) (hw : w ∈ V)
    (hEV : ∀ e ∈ E, ∀ x ∈ e, x ∈ V) :
    (faces (insert v V) (insert s(w, v) E)).encard = (faces V E).encard := by
  have hwv : w ≠ v := fun h => hP.not_diag _ (Finset.mem_insert_self _ _) (by simp [h])
  have heE : s(w, v) ∉ E := fun h => hv (hEV _ h v (by simp))
  have hseg := openSegment_not_mem_drawing hP (Finset.mem_insert_self _ _)
    (Finset.subset_insert _ _)
    (by intro e he; rw [Finset.mem_erase]; exact ⟨fun h => heE (h ▸ he), Finset.mem_insert_of_mem he⟩)
  have hvd : v ∉ drawing V E := by
    rintro (h | h)
    · exact hv h
    · obtain ⟨e', he', hve'⟩ := mem_iUnion₂.mp h
      exact hv (hEV e' he' v (hP.vertex_mem e' (Finset.mem_insert_of_mem he') v
        (Finset.mem_insert_self _ _) hve'))
  unfold faces
  rw [drawing_insert_vertex]
  exact encard_comps_add_leaf_edge (isClosed_drawing V E) hwv (Or.inl hw) hvd hseg
end PlaneGraph
section Euler
lemma exists_noncut_vertex {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hEV : ∀ e ∈ E, ∀ x ∈ e, x ∈ V) (hnd : ∀ e ∈ E, ¬ e.IsDiag) (hC : GraphConnected V E)
    (h2 : 2 ≤ V.card) :
    ∃ v ∈ V, GraphConnected (V.erase v) (E.filter (fun e => v ∉ e)) := by
  let G : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ s(x.1, y.1) ∈ E
      symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have hreach : ∀ u w, Relation.ReflTransGen (fun x y => s(x, y) ∈ E) u w →
      ∀ (hu : u ∈ V) (hw : w ∈ V), G.Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
    intro u w h
    induction h with
    | refl => intro hu hw; rfl
    | @tail b c _ hbc ih =>
      intro hu hc
      have hb : b ∈ V := hEV _ hbc b (Sym2.mem_mk_left _ _)
      refine (ih hu hb).trans (SimpleGraph.Adj.reachable ⟨?_, hbc⟩)
      intro h
      have : b = c := congrArg Subtype.val h
      exact hnd _ hbc (Sym2.mk_isDiag_iff.mpr this)
  obtain ⟨x0, hx0⟩ := hC.1
  haveI : Nonempty V := ⟨⟨x0, hx0⟩⟩
  have hGc : G.Connected :=
    SimpleGraph.Connected.mk fun x y => hreach _ _ (hC.2 x.1 x.2 y.1 y.2) x.2 y.2
  haveI : Nontrivial V := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < V.card)
    exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h)⟩⟩
  obtain ⟨v, hv⟩ := hGc.exists_connected_induce_compl_singleton_of_finite_nontrivial
  refine ⟨v.1, v.2, ?_, ?_⟩
  · rw [← Finset.card_pos, Finset.card_erase_of_mem v.2]; omega
  · intro u hu w hw
    rw [Finset.mem_erase] at hu hw
    have hu' : (⟨u, hu.2⟩ : V) ∈ ({v}ᶜ : Set V) := by
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h; exact hu.1 (congrArg Subtype.val h)
    have hw' : (⟨w, hw.2⟩ : V) ∈ ({v}ᶜ : Set V) := by
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h; exact hw.1 (congrArg Subtype.val h)
    have hr := hv.preconnected ⟨_, hu'⟩ ⟨_, hw'⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    refine hr.lift (fun x => x.1.1) ?_
    intro x y hxy
    rw [SimpleGraph.induce_adj] at hxy
    change s(x.1.1, y.1.1) ∈ E.filter (fun e => v.1 ∉ e)
    rw [Finset.mem_filter]
    refine ⟨hxy.2, ?_⟩
    have hx : x.1 ≠ v := x.2
    have hy : y.1 ≠ v := y.2
    rw [Sym2.mem_iff, not_or]
    exact ⟨fun h => hx (Subtype.ext h.symm), fun h => hy (Subtype.ext h.symm)⟩
lemma encard_faces_singleton (v : ℂ) : (faces {v} ∅).encard = 1 := by
  have hd : drawing {v} ∅ = {v} := by simp [drawing]
  have hconn : IsConnected ({v}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) v
  have hx : v + 1 ∈ ({v}ᶜ : Set ℂ) := by simp
  unfold faces
  rw [hd, comps_eq_singleton hx (fun y hy => by
    rw [hconn.isPreconnected.connectedComponentIn hx]; exact hy)]
  exact encard_singleton _
theorem euler_formula_encard : ∀ (n : ℕ) (V : Finset ℂ) (E : Finset (Sym2 ℂ)), V.card = n →
    IsPlaneGraph V E → GraphConnected V E → (faces V E).encard + V.card = E.card + 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V E hn hP hC
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain ⟨v, hV⟩ : ∃ v, V = {v} := Finset.card_eq_one.mp (by have := hC.1.card_pos; omega)
    have hE : E = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      induction e using Sym2.ind with
      | _ x y =>
        have hx := hP.mem_V _ he x (Sym2.mem_mk_left _ _)
        have hy := hP.mem_V _ he y (Sym2.mem_mk_right _ _)
        rw [hV, Finset.mem_singleton] at hx hy
        exact hP.not_diag _ he (Sym2.mk_isDiag_iff.mpr (hx.trans hy.symm))
    subst hV hE
    rw [encard_faces_singleton]
    simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero, zero_add]
    rfl
  · obtain ⟨v, hv, hC'⟩ := exists_noncut_vertex hP.mem_V hP.not_diag hC (hn ▸ h)
    set E0 := E.filter (fun e => v ∉ e) with hE0
    set S := E.filter (fun e => v ∈ e) with hS
    have hE0V : ∀ e ∈ E0, ∀ x ∈ e, x ∈ V.erase v := by
      intro e he x hx
      rw [hE0, Finset.mem_filter] at he
      rw [Finset.mem_erase]
      exact ⟨fun h => he.2 (h ▸ hx), hP.mem_V e he.1 x hx⟩
    have hP0 : IsPlaneGraph (V.erase v) E0 :=
      hP.mono (Finset.erase_subset _ _) (Finset.filter_subset _ _) hE0V
    have ih0 := ih (n - 1) (by omega) (V.erase v) E0
      (by rw [Finset.card_erase_of_mem hv, hn]) hP0 hC'
    have hSform : ∀ e ∈ S, ∃ w ∈ V.erase v, e = s(v, w) := by
      intro e he
      rw [hS, Finset.mem_filter] at he
      refine ⟨Sym2.Mem.other he.2, ?_, (Sym2.other_spec he.2).symm⟩
      rw [Finset.mem_erase]
      constructor
      · intro hw
        apply hP.not_diag e he.1
        rw [← Sym2.other_spec he.2, Sym2.mk_isDiag_iff]; exact hw.symm
      · exact hP.mem_V e he.1 _ (Sym2.other_mem he.2)
    have hstar : ∀ T : Finset (Sym2 ℂ), T ⊆ S → T.Nonempty →
        (faces V (E0 ∪ T)).encard + 1 = (faces (V.erase v) E0).encard + T.card := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _ h; exact absurd h Finset.not_nonempty_empty
      | @insert e T heT ihT =>
        intro hsub _
        have he : e ∈ S := hsub (Finset.mem_insert_self _ _)
        have hTS : T ⊆ S := (Finset.subset_insert _ _).trans hsub
        obtain ⟨w, hw, rfl⟩ := hSform _ he
        have hPsub : ∀ T' ⊆ S, IsPlaneGraph V (E0 ∪ T') := fun T' hT' =>
          hP.mono subset_rfl (Finset.union_subset (Finset.filter_subset _ _)
            (hT'.trans (Finset.filter_subset _ _)))
            (fun e he x hx => hP.mem_V e ((Finset.union_subset (Finset.filter_subset _ _)
              (hT'.trans (Finset.filter_subset _ _))) he) x hx)
        have hnotE0 : s(v, w) ∉ E0 := by
          rw [hE0, Finset.mem_filter]; intro h; exact h.2 (Sym2.mem_mk_left _ _)
        rcases T.eq_empty_or_nonempty with hT | hT
        · subst hT
          have hEq : E0 ∪ insert s(v, w) ∅ = insert s(w, v) E0 := by
            rw [Sym2.eq_swap]; ext x; simp
          have hVeq : V = insert v (V.erase v) := (Finset.insert_erase hv).symm
          have hP1 : IsPlaneGraph (insert v (V.erase v)) (insert s(w, v) E0) := by
            rw [← hEq, ← hVeq]; exact hPsub _ hsub
          rw [hEq, hVeq, encard_faces_insert_leaf hP1 (Finset.notMem_erase v V) hw hE0V]
          simp
        · have ihT' := ihT hTS hT
          have heq : E0 ∪ insert s(v, w) T = insert s(v, w) (E0 ∪ T) := by
            ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
          have hnot : s(v, w) ∉ E0 ∪ T := by
            rw [Finset.mem_union, not_or]; exact ⟨hnotE0, heT⟩
          obtain ⟨t, htT⟩ := hT
          obtain ⟨w', hw', rfl⟩ := hSform _ (hTS htT)
          have hreach : Relation.ReflTransGen (fun x y => s(x, y) ∈ E0 ∪ T) w v := by
            have h1 : Relation.ReflTransGen (fun x y => s(x, y) ∈ E0 ∪ T) w w' :=
              Relation.ReflTransGen.mono (fun x y hxy => Finset.mem_union_left _ hxy) _ _ (hC'.2 w hw w' hw')
            exact h1.tail (by rw [Sym2.eq_swap]; exact Finset.mem_union_right _ htT)
          have hP2 : IsPlaneGraph V (insert s(v, w) (E0 ∪ T)) := by
            rw [← heq]; exact hPsub _ hsub
          rw [heq, encard_faces_insert_cycle hP2 hnot hreach hv,
            Finset.card_insert_of_notMem heT, add_right_comm, ihT']
          push_cast; ring
    have hSne : S.Nonempty := by
      obtain ⟨u, hu, huv⟩ : ∃ u ∈ V, u ≠ v := by
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < V.card)
        by_cases hxv : x = v
        · exact ⟨y, hy, fun h => hxy (hxv.trans h.symm)⟩
        · exact ⟨x, hx, hxv⟩
      rcases (hC.2 v hv u hu).cases_head with h | ⟨c, hc, _⟩
      · exact absurd h.symm huv
      · exact ⟨s(v, c), by rw [hS, Finset.mem_filter]; exact ⟨hc, Sym2.mem_mk_left _ _⟩⟩
    have hfin := hstar S subset_rfl hSne
    have hES : E0 ∪ S = E := by
      ext e; simp only [hE0, hS, Finset.mem_union, Finset.mem_filter]; tauto
    have hcard : E0.card + S.card = E.card := by
      rw [hE0, hS, add_comm]; exact Finset.card_filter_add_card_filter_not _
    rw [hES] at hfin
    rw [Finset.card_erase_of_mem hv] at ih0
    have hf' : (faces (V.erase v) E0).encard ≠ ⊤ := by
      intro htop; rw [htop, top_add] at ih0; exact (ENat.coe_ne_top _) (by exact_mod_cast ih0.symm)
    obtain ⟨f', hf'eq⟩ := ENat.ne_top_iff_exists.mp hf'
    have hf : (faces V E).encard ≠ ⊤ := by
      intro htop; rw [htop, top_add, ← hf'eq] at hfin
      exact (ENat.coe_ne_top (f' + S.card)) (by exact_mod_cast hfin.symm)
    obtain ⟨f, hfeq⟩ := ENat.ne_top_iff_exists.mp hf
    rw [← hfeq, ← hf'eq] at hfin
    rw [← hf'eq] at ih0
    rw [← hfeq, ← hcard]
    have e1 : f + 1 = f' + S.card := by exact_mod_cast hfin
    have e2 : f' + (V.card - 1) = E0.card + 2 := by exact_mod_cast ih0
    have : 1 ≤ S.card := hSne.card_pos
    have : 2 ≤ V.card := hn ▸ h
    norm_cast
    omega
theorem euler_formula {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : IsPlaneGraph V E)
    (hC : GraphConnected V E) :
    (faces V E).Finite ∧ V.card + (faces V E).ncard = E.card + 2 := by
  have h := euler_formula_encard _ V E rfl hP hC
  have hf : (faces V E).encard ≠ ⊤ := by
    intro htop; rw [htop, top_add] at h
    exact (ENat.coe_ne_top (E.card + 2)) (by exact_mod_cast h.symm)
  have hfin : (faces V E).Finite := Set.encard_ne_top_iff.mp hf
  refine ⟨hfin, ?_⟩
  rw [← hfin.cast_ncard_eq] at h
  have : (faces V E).ncard + V.card = E.card + 2 := by exact_mod_cast h
  omega
end Euler
section Oler
def edgeLen (σ : Sym2 ℂ) : ℝ := Sym2.lift ⟨fun a b => dist a b, fun a b => dist_comm a b⟩ σ
lemma edgeLen_mk (a b : ℂ) : edgeLen s(a, b) = dist a b := rfl
end Oler
end EstablishedExternalResults
end
end EstablishedExternalResults
section PlaneFaces
open scoped BigOperators Real
open Set Metric Complex
noncomputable section
open Classical
namespace EstablishedExternalResults
section Puncture
lemma isPreconnected_ball_diff_singleton (v : ℂ) (r : ℝ) :
    IsPreconnected (ball v r \ {v}) := by
  have : ball v r \ {v} =
      (fun q : ℝ × ℝ => v + (q.1 : ℂ) * cexp (q.2 * I)) '' (Ioo 0 r ×ˢ univ) := by
    ext z
    simp only [mem_diff, mem_ball, mem_singleton_iff, mem_image, mem_prod, mem_Ioo, mem_univ,
      and_true, Prod.exists]
    constructor
    · rintro ⟨hz, hne⟩
      refine ⟨‖z - v‖, arg (z - v), ⟨norm_pos_iff.2 (sub_ne_zero.2 hne), ?_⟩, ?_⟩
      · rwa [← dist_eq_norm]
      · rw [Complex.norm_mul_exp_arg_mul_I]; ring
    · rintro ⟨s, θ, ⟨hs0, hsr⟩, rfl⟩
      have hn : ‖(s : ℂ) * cexp (θ * I)‖ = s := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hs0.le]
      refine ⟨?_, ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, hn]; exact hsr
      · intro h
        have : (s : ℂ) * cexp (θ * I) = 0 := by linear_combination h
        rw [← hn, this, norm_zero] at hs0
        exact lt_irrefl _ hs0
  rw [this]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
lemma diff_singleton_aux {U P Q : Set ℂ} {v : ℂ} {r : ℝ} (hP : IsOpen P) (hQ : IsOpen Q)
    (hvU : v ∈ U) (hc : IsPreconnected U) (hr : 0 < r)
    (hUPQ : U \ {v} ⊆ P ∪ Q) (hdis : (U \ {v}) ∩ (P ∩ Q) = ∅) (hBP : ball v r \ {v} ⊆ P) :
    U \ {v} ⊆ P := by
  have hP' : IsOpen (P ∪ ball v r) := hP.union isOpen_ball
  have hQ' : IsOpen (Q \ {v}) := hQ.sdiff isClosed_singleton
  have hcov : U ⊆ (P ∪ ball v r) ∪ (Q \ {v}) := by
    intro x hx
    by_cases hxv : x = v
    · left; right; rw [hxv]; exact mem_ball_self hr
    · rcases hUPQ ⟨hx, hxv⟩ with h | h
      · left; left; exact h
      · right; exact ⟨h, hxv⟩
  have hdis' : U ∩ ((P ∪ ball v r) ∩ (Q \ {v})) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_union, mem_diff, mem_empty_iff_false, iff_false, not_and]
    intro hx hPB hxQ hxv
    have hxP : x ∈ P := by
      rcases hPB with h | h
      · exact h
      · exact hBP ⟨h, hxv⟩
    have : x ∈ (U \ {v}) ∩ (P ∩ Q) := ⟨⟨hx, hxv⟩, hxP, hxQ⟩
    rw [hdis] at this; exact this
  rcases (isPreconnected_iff_subset_of_disjoint.1 hc) _ _ hP' hQ' hcov hdis' with h | h
  · intro x hx
    rcases h hx.1 with h1 | h1
    · exact h1
    · exact hBP ⟨h1, hx.2⟩
  · exact absurd rfl (h hvU).2
lemma isPreconnected_diff_singleton {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) (v : ℂ) :
    IsPreconnected (U \ {v}) := by
  by_cases hvU : v ∈ U
  · obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hU v hvU
    rw [isPreconnected_iff_subset_of_disjoint]
    intro P Q hP hQ hUPQ hdis
    have hBsub : ball v r \ {v} ⊆ P ∪ Q := fun x hx => hUPQ ⟨hB hx.1, hx.2⟩
    have hBdis : (ball v r \ {v}) ∩ (P ∩ Q) = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]
      intro hx
      have : x ∈ (U \ {v}) ∩ (P ∩ Q) := ⟨⟨hB hx.1.1, hx.1.2⟩, hx.2⟩
      rw [hdis] at this; exact this
    rcases (isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_ball_diff_singleton v r))
      P Q hP hQ hBsub hBdis with h | h
    · exact Or.inl (diff_singleton_aux hP hQ hvU hc hr hUPQ hdis h)
    · refine Or.inr (diff_singleton_aux hQ hP hvU hc hr (by rwa [union_comm]) ?_ h)
      rwa [inter_comm Q P]
  · rwa [diff_singleton_eq_self hvU]
lemma isPreconnected_diff_finset {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (S : Finset ℂ) : IsPreconnected (U \ (S : Set ℂ)) := by
  induction S using Finset.induction_on with
  | empty => simpa using hc
  | insert a S _ ih =>
    rw [Finset.coe_insert, insert_eq, union_comm, ← diff_diff]
    exact isPreconnected_diff_singleton (hU.sdiff S.finite_toSet.isClosed) ih a
end Puncture
section Forest
def IsForestE (E : Finset (Sym2 ℂ)) : Prop :=
  ∀ a b, s(a, b) ∈ E → ¬ Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) a b
lemma IsForestE.mono {E E' : Finset (Sym2 ℂ)} (h : IsForestE E) (h' : E' ⊆ E) :
    IsForestE E' := by
  intro a b hab hr
  exact h a b (h' hab) (Relation.ReflTransGen.mono (fun x y hxy => Finset.erase_subset_erase _ h' hxy) _ _ hr)
lemma reach_symm {E : Finset (Sym2 ℂ)} {u w : ℂ}
    (h : Relation.ReflTransGen (fun x y => s(x, y) ∈ E) u w) :
    Relation.ReflTransGen (fun x y => s(x, y) ∈ E) w u :=
  Erdos99Migration.reflTransGenSymmetric (fun x y hxy => by rwa [Sym2.eq_swap]) h
lemma reach_of_mem {E : Finset (Sym2 ℂ)} {z u : ℂ} {f : Sym2 ℂ} (hf : f ∈ E) (hu : u ∈ f)
    (hz : Relation.ReflTransGen (fun x y => s(x, y) ∈ E) z u) :
    ∀ t ∈ f, Relation.ReflTransGen (fun x y => s(x, y) ∈ E) z t := by
  intro t ht
  have hfe : f = s(u, Sym2.Mem.other hu) := (Sym2.other_spec hu).symm
  rw [hfe] at ht hf
  rcases Sym2.mem_iff.1 ht with rfl | rfl
  · exact hz
  · exact hz.tail hf
lemma exists_leaf : ∀ (k : ℕ) {E : Finset (Sym2 ℂ)}, E.card = k → (∀ e ∈ E, ¬ e.IsDiag) →
    IsForestE E → E.Nonempty → ∀ a : ℂ,
    ∃ v w, v ≠ a ∧ s(w, v) ∈ E ∧ ∀ e ∈ E, v ∈ e → e = s(w, v) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro E hk hnd hF hne a
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ x y =>
  set R := E.erase s(x, y) with hR
  have hxy := hF x y he
  obtain ⟨z, z', hez, hza⟩ : ∃ z z', s(x, y) = s(z', z) ∧
      ¬ Relation.ReflTransGen (fun u w => s(u, w) ∈ R) a z := by
    by_cases h1 : Relation.ReflTransGen (fun u w => s(u, w) ∈ R) a y
    · refine ⟨x, y, Sym2.eq_swap, fun h2 => hxy ?_⟩
      exact (reach_symm h2).trans h1
    · exact ⟨y, x, rfl, h1⟩
  have hzz' : ¬ Relation.ReflTransGen (fun u w => s(u, w) ∈ R) z z' := by
    intro h
    rcases Sym2.eq_iff.1 hez with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy (reach_symm h)
    · exact hxy h
  set B := R.filter (fun f => ∀ u ∈ f, Relation.ReflTransGen (fun x y => s(x, y) ∈ R) z u)
    with hB
  have hRE : R ⊆ E := Finset.erase_subset _ _
  have hBR : B ⊆ R := Finset.filter_subset _ _
  have hinB : ∀ f ∈ R, ∀ u ∈ f, Relation.ReflTransGen (fun x y => s(x, y) ∈ R) z u → f ∈ B :=
    fun f hf u hu hz => Finset.mem_filter.2 ⟨hf, reach_of_mem hf hu hz⟩
  have heE : s(z', z) ∈ E := hez ▸ he
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · refine ⟨z, z', fun h => hza (h ▸ Relation.ReflTransGen.refl), heE, ?_⟩
    intro f hf hzf
    by_contra hne
    have hfR : f ∈ R := Finset.mem_erase.2 ⟨fun h => hne (h.trans hez), hf⟩
    have := hinB f hfR z hzf Relation.ReflTransGen.refl
    rw [hBe] at this; exact absurd this (Finset.notMem_empty _)
  · have hcard : B.card < k := by
      rw [← hk]
      exact lt_of_le_of_lt (Finset.card_le_card hBR) (Finset.card_erase_lt_of_mem he)
    obtain ⟨v, w, hvz, hwv, hleaf⟩ := ih _ hcard rfl (fun f hf => hnd f (hRE (hBR hf)))
      (hF.mono (hBR.trans hRE)) hBne z
    have hvreach : Relation.ReflTransGen (fun x y => s(x, y) ∈ R) z v :=
      (Finset.mem_filter.1 hwv).2 v (Sym2.mem_mk_right _ _)
    refine ⟨v, w, fun h => hza (h ▸ reach_symm hvreach), hRE (hBR hwv), ?_⟩
    intro f hf hvf
    by_cases hfe : f = s(x, y)
    · exfalso
      rw [hfe, hez] at hvf
      rcases Sym2.mem_iff.1 hvf with rfl | rfl
      · exact hzz' hvreach
      · exact hvz rfl
    · exact hleaf f (hinB f (Finset.mem_erase.2 ⟨hfe, hf⟩) v hvf hvreach) hvf
lemma encard_faces_empty {V : Finset ℂ} : (faces V ∅).encard = 1 := by
  have hd : drawing V ∅ = (V : Set ℂ) := by simp [drawing]
  have hconn : IsConnected ((V : Set ℂ)ᶜ) :=
    Set.Countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) V.finite_toSet.countable
  obtain ⟨x, hx⟩ := hconn.nonempty
  unfold faces
  rw [hd, comps_eq_singleton hx (fun y hy => by
    rw [hconn.isPreconnected.connectedComponentIn hx]; exact hy)]
  exact encard_singleton _
lemma leaf_data {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hEV : ∀ e ∈ E, ∀ v ∈ e, v ∈ V)
    (hnd : ∀ e ∈ E, ¬ e.IsDiag) {v w : ℂ} (hwv : s(w, v) ∈ E)
    (hleaf : ∀ e ∈ E, v ∈ e → e = s(w, v)) :
    v ∈ V ∧ w ∈ V.erase v ∧ (∀ e ∈ E.erase s(w, v), ∀ x ∈ e, x ∈ V.erase v) ∧
      V = insert v (V.erase v) ∧ E = insert s(w, v) (E.erase s(w, v)) := by
  have hvw : w ≠ v := fun h => hnd _ hwv (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
  have hv : v ∈ V := hEV _ hwv v (Sym2.mem_mk_right _ _)
  refine ⟨hv, Finset.mem_erase.2 ⟨hvw, hEV _ hwv w (Sym2.mem_mk_left _ _)⟩, ?_,
    (Finset.insert_erase hv).symm, (Finset.insert_erase hwv).symm⟩
  intro e he x hx
  obtain ⟨hne, heE⟩ := Finset.mem_erase.1 he
  refine Finset.mem_erase.2 ⟨?_, hEV e heE x hx⟩
  rintro rfl
  exact hne (hleaf e heE hx)
lemma encard_faces_forest : ∀ (k : ℕ) {V : Finset ℂ} {E : Finset (Sym2 ℂ)}, E.card = k →
    IsPlaneGraph V E → IsForestE E → (faces V E).encard = 1 := by
  intro k
  induction k with
  | zero =>
    intro V E hk _ _
    rw [Finset.card_eq_zero.1 hk]; exact encard_faces_empty
  | succ k ih =>
    intro V E hk hP hF
    obtain ⟨v, w, -, hwv, hleaf⟩ := exists_leaf _ rfl hP.not_diag hF
      (Finset.card_pos.1 (by omega)) 0
    obtain ⟨hv, hw, hE0V, hVeq, hEeq⟩ := leaf_data hP.mem_V hP.not_diag hwv hleaf
    have hP0 : IsPlaneGraph (V.erase v) (E.erase s(w, v)) :=
      hP.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hE0V
    have hP' : IsPlaneGraph (insert v (V.erase v)) (insert s(w, v) (E.erase s(w, v))) := by
      rw [← hVeq, ← hEeq]; exact hP
    rw [hVeq, hEeq, encard_faces_insert_leaf hP' (Finset.notMem_erase v V) hw hE0V]
    exact ih (by rw [Finset.card_erase_of_mem hwv, hk]; rfl) hP0
      (hF.mono (Finset.erase_subset _ _))
lemma card_forest : ∀ (k : ℕ) {V : Finset ℂ} {E : Finset (Sym2 ℂ)}, E.card = k →
    (∀ e ∈ E, ∀ v ∈ e, v ∈ V) → (∀ e ∈ E, ¬ e.IsDiag) → IsForestE E → V.Nonempty →
    E.card + 1 ≤ V.card := by
  intro k
  induction k with
  | zero =>
    intro V E hk _ _ _ hV
    rw [hk]; exact hV.card_pos
  | succ k ih =>
    intro V E hk hEV hnd hF _
    obtain ⟨v, w, -, hwv, hleaf⟩ := exists_leaf _ rfl hnd hF (Finset.card_pos.1 (by omega)) 0
    obtain ⟨hv, hw, hE0V, -, -⟩ := leaf_data hEV hnd hwv hleaf
    have := ih (by rw [Finset.card_erase_of_mem hwv, hk]; rfl) hE0V
      (fun e he => hnd e (Finset.mem_erase.1 he).2) (hF.mono (Finset.erase_subset _ _)) ⟨w, hw⟩
    rw [Finset.card_erase_of_mem hwv, Finset.card_erase_of_mem hv] at this
    have := Finset.card_pos.2 ⟨v, hv⟩
    have := Finset.card_pos.2 ⟨_, hwv⟩
    omega
theorem euler_ineq : ∀ (k : ℕ) {V : Finset ℂ} {E : Finset (Sym2 ℂ)}, E.card = k →
    IsPlaneGraph V E → V.Nonempty → ((E.card : ℕ∞) + 2 ≤ (faces V E).encard + V.card) := by
  intro k
  induction k with
  | zero =>
    intro V E hk hP hV
    rw [Finset.card_eq_zero.1 hk, encard_faces_empty]
    have : 1 ≤ V.card := hV.card_pos
    simp only [Finset.card_empty, Nat.cast_zero, zero_add]
    have : (1 : ℕ∞) ≤ V.card := by exact_mod_cast this
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ 1 + V.card := add_le_add le_rfl this
  | succ k ih =>
    intro V E hk hP hV
    by_cases hcyc : ∃ a b, s(a, b) ∈ E ∧
        Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) a b
    · obtain ⟨a, b, hab, hr⟩ := hcyc
      have hEeq : E = insert s(a, b) (E.erase s(a, b)) := (Finset.insert_erase hab).symm
      have hP' : IsPlaneGraph V (insert s(a, b) (E.erase s(a, b))) := by rw [← hEeq]; exact hP
      have hcard : E.card = (E.erase s(a, b)).card + 1 := (Finset.card_erase_add_one hab).symm
      have ih0 := ih (by rw [Finset.card_erase_of_mem hab, hk]; rfl)
        (hP.mono subset_rfl (Finset.erase_subset _ _)
          (fun e he => hP.mem_V e (Finset.mem_erase.1 he).2)) hV
      rw [hEeq, encard_faces_insert_cycle hP' (Finset.notMem_erase _ _) (reach_symm hr)
        (hP.mem_V _ hab a (Sym2.mem_mk_left _ _)), ← hEeq, hcard]
      push_cast
      calc ((E.erase s(a, b)).card : ℕ∞) + 1 + 2 = ((E.erase s(a, b)).card + 2) + 1 := by
            rw [add_right_comm]
        _ ≤ ((faces V (E.erase s(a, b))).encard + V.card) + 1 := add_le_add ih0 le_rfl
        _ = (faces V (E.erase s(a, b))).encard + 1 + V.card := by rw [add_right_comm]
    · push_neg at hcyc
      have hF : IsForestE E := fun a b hab => hcyc a b hab
      rw [encard_faces_forest _ rfl hP hF]
      have h := card_forest _ rfl hP.mem_V hP.not_diag hF hV
      have h' : ((E.card + 1 : ℕ) : ℕ∞) ≤ V.card := by exact_mod_cast h
      push_cast at h'
      calc (E.card : ℕ∞) + 2 = (E.card + 1) + 1 := by rw [add_assoc]; norm_num
        _ ≤ V.card + 1 := add_le_add h' le_rfl
        _ = 1 + V.card := add_comm _ _
end Forest
section Boundary
def edgeOpenSeg (e : Sym2 ℂ) : Set ℂ :=
  Sym2.lift ⟨fun a b => openSegment ℝ a b, fun a b => openSegment_symm ℝ a b⟩ e
@[simp] lemma edgeOpenSeg_mk (a b : ℂ) : edgeOpenSeg s(a, b) = openSegment ℝ a b := rfl
def bdryEdges (E : Finset (Sym2 ℂ)) (f : Set ℂ) : Finset (Sym2 ℂ) :=
  E.filter (fun e => (edgeOpenSeg e ∩ closure f).Nonempty)
lemma mem_faces_iff {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {f : Set ℂ} :
    f ∈ faces V E ↔ ∃ x ∈ (drawing V E)ᶜ, f = connectedComponentIn (drawing V E)ᶜ x := by
  unfold faces comps
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
lemma isOpen_face {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {f : Set ℂ} (hf : f ∈ faces V E) :
    IsOpen f := by
  obtain ⟨x, -, rfl⟩ := mem_faces_iff.1 hf
  exact (isClosed_drawing V E).isOpen_compl.connectedComponentIn
lemma mem_face_of_mem_closure {S : Set ℂ} (hS : IsOpen S) {x z : ℂ}
    (hz : z ∈ closure (connectedComponentIn S x)) (hzS : z ∈ S) :
    z ∈ connectedComponentIn S x := by
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hz _ hS.connectedComponentIn
    (mem_connectedComponentIn hzS)
  rw [connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
  exact mem_connectedComponentIn hzS
lemma drawing_mono {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (h : E' ⊆ E) :
    drawing V E' ⊆ drawing V E := by
  intro z hz
  rcases hz with hz | hz
  · exact Or.inl hz
  · obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
    exact Or.inr (mem_iUnion₂.2 ⟨e, h he, hze⟩)
lemma mem_faces_bdryEdges {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : IsPlaneGraph V E)
    {f : Set ℂ} (hf : f ∈ faces V E) : f ∈ faces V (bdryEdges E f) := by
  have hsub : drawing V (bdryEdges E f) ⊆ drawing V E := drawing_mono (Finset.filter_subset _ _)
  obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hf
  set S := (drawing V E)ᶜ
  set f := connectedComponentIn S x with hfdef
  have hS : IsOpen S := (isClosed_drawing V E).isOpen_compl
  have hxS' : x ∈ (drawing V (bdryEdges E f))ᶜ := fun h => hx (hsub h)
  refine mem_faces_iff.2 ⟨x, hxS', le_antisymm ?_ ?_⟩
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) ((connectedComponentIn_subset _ _).trans
        (compl_subset_compl.2 hsub))
  · refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      hS.connectedComponentIn ⟨x, mem_connectedComponentIn hxS', mem_connectedComponentIn hx⟩ ?_
    rintro z ⟨hzc, hz'⟩
    have hzB : z ∉ drawing V (bdryEdges E f) := connectedComponentIn_subset _ _ hz'
    by_cases hzd : z ∈ drawing V E
    · exfalso
      rcases hzd with hzV | hzE
      · exact hzB (Or.inl hzV)
      · obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hzE
        induction e using Sym2.ind with
        | _ a b =>
        have ha : a ∈ V := hP.mem_V _ he a (Sym2.mem_mk_left _ _)
        have hb : b ∈ V := hP.mem_V _ he b (Sym2.mem_mk_right _ _)
        rw [edgeSeg_mk, ← insert_endpoints_openSegment] at hze
        rcases hze with rfl | rfl | hzo
        · exact hzB (Or.inl ha)
        · exact hzB (Or.inl hb)
        · apply hzB
          refine Or.inr (mem_iUnion₂.2 ⟨s(a, b), ?_, ?_⟩)
          · exact Finset.mem_filter.2 ⟨he, z, hzo, hzc⟩
          · rw [edgeSeg_mk]; exact openSegment_subset_segment ℝ a b hzo
    · exact mem_face_of_mem_closure hS hzc hzd
lemma side_face {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : IsPlaneGraph V E) {a b : ℂ}
    (he : s(a, b) ∈ E) :
    ∃ F, ∀ z ∈ openSegment ℝ a b, ∃ ρ > 0, ∀ f ∈ faces V E, ∀ y ∈ ball z ρ ∩ f,
      (wc a b y).im > 0 → f = F := by
  have hab : a ≠ b := fun h => hP.not_diag _ he (by simp [h])
  set H := drawing V (E.erase s(a, b)) with hH
  have hHc : IsClosed H := isClosed_drawing _ _
  have hseg : ∀ z ∈ openSegment ℝ a b, z ∉ H :=
    openSegment_not_mem_drawing hP he subset_rfl subset_rfl
  have hA : ∀ z ∈ openSegment ℝ a b, (wc a b z).im = 0 := fun z hz =>
    ((mem_openSegment_iff_wc hab z).1 hz).1
  obtain ⟨p0, hp0⟩ := exists_mem_openSegment hab
  obtain ⟨xL, hxL, hloc⟩ := exists_left_comp hab hHc hseg hA hp0
  set U := connectedComponentIn Hᶜ p0
  have ha : a ∈ H := Or.inl (hP.mem_V _ he a (Sym2.mem_mk_left _ _))
  have hb : b ∈ H := Or.inl (hP.mem_V _ he b (Sym2.mem_mk_right _ _))
  have hdr : (drawing V E)ᶜ = Hᶜ \ openSegment ℝ a b := by
    have : drawing V E = H ∪ segment ℝ a b := by
      rw [hH, ← edgeSeg_mk, ← drawing_insert_edge, Finset.insert_erase he]
    rw [this]
    ext z
    simp only [mem_compl_iff, mem_union, mem_diff, ← insert_endpoints_openSegment,
      mem_insert_iff, not_or]
    constructor
    · rintro ⟨h1, _, _, h4⟩; exact ⟨h1, h4⟩
    · rintro ⟨h1, h4⟩
      exact ⟨h1, fun h => h1 (h ▸ ha), fun h => h1 (h ▸ hb), h4⟩
  have hcomp : ∀ y ∈ U \ openSegment ℝ a b, connectedComponentIn (drawing V E)ᶜ y =
      connectedComponentIn (U \ openSegment ℝ a b) y := fun y hy => by
    rw [hdr]; exact connectedComponentIn_diff_of_mem hy.1 hy.2
  refine ⟨connectedComponentIn (drawing V E)ᶜ xL, ?_⟩
  intro z hz
  obtain ⟨ρ, hρ, hρU, hline, hleft⟩ := hloc z hz
  refine ⟨ρ, hρ, ?_⟩
  rintro f hf y ⟨hyb, hyf⟩ hyim
  have hyL : y ∈ connectedComponentIn (U \ openSegment ℝ a b) xL :=
    hleft ⟨hyb, hyim⟩
  have hyUA : y ∈ U \ openSegment ℝ a b := connectedComponentIn_subset _ _ hyL
  obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hf
  rw [connectedComponentIn_eq hyf, hcomp y hyUA, hcomp xL hxL,
    connectedComponentIn_eq hyL]
lemma encard_faces_bdry_le_two {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : IsPlaneGraph V E)
    {e : Sym2 ℂ} (he : e ∈ E) : {f ∈ faces V E | e ∈ bdryEdges E f}.encard ≤ 2 := by
  induction e using Sym2.ind with
  | _ a b =>
  have hab : a ≠ b := fun h => hP.not_diag _ he (by simp [h])
  obtain ⟨F1, hF1⟩ := side_face hP he
  obtain ⟨F2, hF2⟩ := side_face hP (by rwa [Sym2.eq_swap] at he)
  have hsub : {f ∈ faces V E | s(a, b) ∈ bdryEdges E f} ⊆ {F1, F2} := by
    rintro f ⟨hf, hfe⟩
    obtain ⟨-, z, hz, hzc⟩ := Finset.mem_filter.1 hfe
    rw [edgeOpenSeg_mk] at hz
    set H := drawing V (E.erase s(a, b))
    have hseg : ∀ z ∈ openSegment ℝ a b, z ∉ H :=
      openSegment_not_mem_drawing hP he subset_rfl subset_rfl
    obtain ⟨ρ, hρ, -, hline⟩ := exists_ball_local hab (isClosed_drawing _ _) hz (hseg z hz)
    have hfo : ∀ y ∈ ball z ρ ∩ f, (wc a b y).im ≠ 0 := by
      rintro y ⟨hyb, hyf⟩ him
      have hyo := hline y hyb him
      have : y ∈ drawing V E := by
        refine Or.inr (mem_iUnion₂.2 ⟨s(a, b), he, ?_⟩)
        rw [edgeSeg_mk]; exact openSegment_subset_segment ℝ a b hyo
      obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hf
      exact connectedComponentIn_subset _ _ hyf this
    obtain ⟨ρ1, hρ1, h1⟩ := hF1 z hz
    obtain ⟨ρ2, hρ2, h2⟩ := hF2 z (by rwa [openSegment_symm])
    obtain ⟨y, hyb, hyf⟩ := mem_closure_iff.1 hzc _ isOpen_ball
      (mem_ball_self (lt_min hρ (lt_min hρ1 hρ2)))
    have hyb0 : y ∈ ball z ρ := ball_subset_ball (min_le_left _ _) hyb
    have hyb1 : y ∈ ball z ρ1 := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hyb
    have hyb2 : y ∈ ball z ρ2 :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hyb
    rcases lt_or_gt_of_ne (hfo y ⟨hyb0, hyf⟩) with hneg | hpos
    · right
      refine h2 f hf y ⟨hyb2, hyf⟩ ?_
      rw [wc_swap hab, sub_im, one_im]; linarith
    · left
      exact h1 f hf y ⟨hyb1, hyf⟩ hpos
  calc {f ∈ faces V E | s(a, b) ∈ bdryEdges E f}.encard ≤ ({F1, F2} : Set (Set ℂ)).encard :=
        encard_le_encard hsub
    _ ≤ 2 := by
        refine (encard_insert_le _ _).trans ?_
        rw [encard_singleton]; norm_num
lemma exists_not_mem_drawing (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : ∃ p, p ∉ drawing V E := by
  have hc : IsCompact (drawing V E) := by
    refine V.finite_toSet.isCompact.union (E.finite_toSet.isCompact_biUnion fun e _ => ?_)
    induction e using Sym2.ind with
    | _ a b => rw [edgeSeg_mk, segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  by_contra h
  push_neg at h
  exact hc.ne_univ (eq_univ_of_forall h)
lemma not_forest_bdryEdges {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : IsPlaneGraph V E)
    {f : Set ℂ} (hf : f ∈ faces V E) {p : ℂ} (hp : p ∉ drawing V E) (hpf : p ∉ f) :
    ¬ IsForestE (bdryEdges E f) := by
  intro hF
  have hPB : IsPlaneGraph V (bdryEdges E f) := hP.mono subset_rfl (Finset.filter_subset _ _)
    (fun e he => hP.mem_V e (Finset.mem_filter.1 he).1)
  have h1 := encard_faces_forest _ rfl hPB hF
  have hfB := mem_faces_bdryEdges hP hf
  have hpB : p ∈ (drawing V (bdryEdges E f))ᶜ :=
    fun h => hp (drawing_mono (Finset.filter_subset _ _) h)
  have hgB : connectedComponentIn (drawing V (bdryEdges E f))ᶜ p ∈ faces V (bdryEdges E f) :=
    mem_faces_iff.2 ⟨p, hpB, rfl⟩
  have := Set.encard_le_one_iff.1 h1.le _ _ hfB hgB
  exact hpf (this ▸ mem_connectedComponentIn hpB)
lemma faces_finite {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : IsPlaneGraph V E) :
    (faces V E).Finite := by
  obtain ⟨p, hp⟩ := exists_not_mem_drawing V E
  have hsub : faces V E ⊆ {connectedComponentIn (drawing V E)ᶜ p} ∪
      ⋃ e ∈ E, {f ∈ faces V E | e ∈ bdryEdges E f} := by
    intro f hf
    by_cases hpf : p ∈ f
    · left
      obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hf
      exact connectedComponentIn_eq hpf
    · right
      have hnf := not_forest_bdryEdges hP hf hp hpf
      obtain ⟨e, he⟩ : (bdryEdges E f).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro h
        rw [h] at hnf
        exact hnf (fun a b hab => absurd hab (Finset.notMem_empty _))
      exact mem_iUnion₂.2 ⟨e, (Finset.mem_filter.1 he).1, hf, he⟩
  refine Set.Finite.subset ((Set.finite_singleton _).union
    (E.finite_toSet.biUnion fun e he => ?_)) hsub
  exact Set.encard_lt_top_iff.1 ((encard_faces_bdry_le_two hP he).trans_lt (by decide))
lemma reach_cycle4 {a b c d : ℂ} {C : Finset (Sym2 ℂ)}
    (hC : C = {s(a, b), s(b, c), s(c, d), s(d, a)}) :
    ∀ u ∈ ({a, b, c, d} : Finset ℂ), ∀ v ∈ ({a, b, c, d} : Finset ℂ),
      Relation.ReflTransGen (fun x y => s(x, y) ∈ C) u v := by
  have h1 : Relation.ReflTransGen (fun x y => s(x, y) ∈ C) a b :=
    Relation.ReflTransGen.single (by rw [hC]; simp)
  have h2 : Relation.ReflTransGen (fun x y => s(x, y) ∈ C) a c :=
    h1.tail (by rw [hC]; simp)
  have h3 : Relation.ReflTransGen (fun x y => s(x, y) ∈ C) a d :=
    h2.tail (by rw [hC]; simp)
  have hfrom : ∀ u ∈ ({a, b, c, d} : Finset ℂ), Relation.ReflTransGen (fun x y => s(x, y) ∈ C) a u := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact h1
    · exact h2
    · exact h3
  intro u hu v hv
  exact (reach_symm (hfrom u hu)).trans (hfrom v hv)
lemma eq_of_bdryEdges_cycle4 {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : IsPlaneGraph V E)
    {f f' : Set ℂ} (hf : f ∈ faces V E) (hf' : f' ∈ faces V E) {p : ℂ} (hp : p ∉ drawing V E)
    (hpf : p ∉ f) (hpf' : p ∉ f') {a b c d : ℂ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hB : bdryEdges E f = {s(a, b), s(b, c), s(c, d), s(d, a)})
    (hB' : bdryEdges E f' = {s(a, b), s(b, c), s(c, d), s(d, a)}) : f = f' := by
  set C : Finset (Sym2 ℂ) := {s(a, b), s(b, c), s(c, d), s(d, a)} with hCdef
  set W : Finset ℂ := {a, b, c, d} with hWdef
  have hCE : C ⊆ E := hB ▸ Finset.filter_subset _ _
  have hab' : s(a, b) ∈ E := hCE (by simp [hCdef])
  have hcd' : s(c, d) ∈ E := hCE (by simp [hCdef])
  have hWV : W ⊆ V := by
    intro x hx
    simp only [hWdef, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hP.mem_V _ hab' _ (Sym2.mem_mk_left _ _)
    · exact hP.mem_V _ hab' _ (Sym2.mem_mk_right _ _)
    · exact hP.mem_V _ hcd' _ (Sym2.mem_mk_left _ _)
    · exact hP.mem_V _ hcd' _ (Sym2.mem_mk_right _ _)
  have hCW : ∀ e ∈ C, ∀ v ∈ e, v ∈ W := by
    intro e he v hv
    simp only [hCdef, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hv with rfl | rfl <;>
      simp [hWdef]
  have hPW : IsPlaneGraph W C := hP.mono hWV hCE hCW
  have hconn : GraphConnected W C := ⟨⟨a, by simp [hWdef]⟩, reach_cycle4 hCdef⟩
  obtain ⟨hfin, heul⟩ := euler_formula hPW hconn
  have hWc : W.card = 4 := by
    rw [hWdef, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
  have hCc : C.card = 4 := by
    rw [hCdef, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hcd, had.symm, hac.symm]
    · simp [hbc, hbd, hab.symm]
    · simp [hab, hac, had, hbc, hbd, hab.symm]
  have hF2 : (faces W C).ncard = 2 := by omega
  have hdr : (drawing V C)ᶜ = (drawing W C)ᶜ \ (V : Set ℂ) := by
    ext z
    simp only [drawing, mem_compl_iff, mem_union, mem_diff, Finset.mem_coe, not_or]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => h1 (hWV h), h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
  have key : ∀ g ∈ faces V E, bdryEdges E g = C →
      ∃ x ∈ (drawing W C)ᶜ, g = connectedComponentIn (drawing W C)ᶜ x \ (V : Set ℂ) := by
    intro g hg hgB
    have hgC := mem_faces_bdryEdges hP hg
    rw [hgB] at hgC
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hgC
    have hx' : x ∈ (drawing W C)ᶜ \ (V : Set ℂ) := hdr ▸ hx
    refine ⟨x, hx'.1, le_antisymm ?_ ?_⟩
    · intro y hy
      have hy' := connectedComponentIn_subset _ _ hy
      rw [hdr] at hy'
      refine ⟨?_, hy'.2⟩
      rw [hdr] at hy
      exact connectedComponentIn_mono _ diff_subset hy
    · rw [hdr]
      refine (isPreconnected_diff_finset
        (isClosed_drawing W C).isOpen_compl.connectedComponentIn
        isPreconnected_connectedComponentIn V).subset_connectedComponentIn
        ⟨mem_connectedComponentIn hx'.1, hx'.2⟩ ?_
      exact diff_subset_diff_left (connectedComponentIn_subset _ _)
  obtain ⟨x, hx, hfx⟩ := key f hf hB
  obtain ⟨x', hx', hfx'⟩ := key f' hf' hB'
  have hpW : p ∈ (drawing W C)ᶜ := fun h => hp (drawing_mono hCE
    (show p ∈ drawing V C from by
      rcases h with h | h
      · exact Or.inl (hWV h)
      · exact Or.inr h))
  have hpV : p ∉ (V : Set ℂ) := fun h => hp (Or.inl h)
  set g := connectedComponentIn (drawing W C)ᶜ x
  set g' := connectedComponentIn (drawing W C)ᶜ x'
  set g0 := connectedComponentIn (drawing W C)ᶜ p
  have hg : g ∈ faces W C := mem_faces_iff.2 ⟨x, hx, rfl⟩
  have hg' : g' ∈ faces W C := mem_faces_iff.2 ⟨x', hx', rfl⟩
  have hg0 : g0 ∈ faces W C := mem_faces_iff.2 ⟨p, hpW, rfl⟩
  have hne : g ≠ g0 := fun h => hpf (hfx ▸ ⟨h ▸ mem_connectedComponentIn hpW, hpV⟩)
  have hne' : g' ≠ g0 := fun h => hpf' (hfx' ▸ ⟨h ▸ mem_connectedComponentIn hpW, hpV⟩)
  have hgg : g = g' := by
    by_contra hgg
    have : ({g, g', g0} : Set (Set ℂ)).ncard ≤ (faces W C).ncard :=
      Set.ncard_le_ncard (by
        intro h hh
        simp only [mem_insert_iff, mem_singleton_iff] at hh
        rcases hh with rfl | rfl | rfl
        · exact hg
        · exact hg'
        · exact hg0) hfin
    rw [Set.ncard_insert_of_notMem (by simp [hgg, hne]), Set.ncard_pair hne', hF2] at this
    omega
  rw [hfx, hfx', hgg]
end Boundary
section UnitGraph
def unitPairs (X : Finset ℂ) : Finset (Sym2 ℂ) :=
  X.sym2.filter (fun e => edgeLen e = 1)
def unitRhombi (X : Finset ℂ) : Finset (Finset ℂ) :=
  (X.powersetCard 4).filter (fun S => ∃ a b c d : ℂ, S = {a, b, c, d} ∧
    dist a b = 1 ∧ dist b c = 1 ∧ dist c d = 1 ∧ dist d a = 1)
lemma mem_unitPairs {X : Finset ℂ} {a b : ℂ} :
    s(a, b) ∈ unitPairs X ↔ a ∈ X ∧ b ∈ X ∧ dist a b = 1 := by
  simp [unitPairs, Finset.mem_sym2_iff, edgeLen_mk, and_assoc]
lemma seg_inter_common {a b d z : ℂ} (hab : dist a b = 1) (had : dist a d = 1)
    (hz1 : z ∈ segment ℝ a b) (hz2 : z ∈ segment ℝ a d) (hbd : b ≠ d) : z = a := by
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := (segment_eq_image_lineMap ℝ a b ▸ hz1 :)
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := (segment_eq_image_lineMap ℝ a d ▸ hz2 :)
  simp only [AffineMap.lineMap_apply_module'] at hs ⊢
  have hn1 : ‖b - a‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hab
  have hn2 : ‖d - a‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact had
  have hts : s = t := by
    have := congrArg (fun w => ‖w - a‖) hs
    simp only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, hn1, hn2, mul_one,
      abs_of_nonneg ht0, abs_of_nonneg hs0] at this
    exact this
  subst hts
  by_cases hs0' : s = 0
  · subst hs0'; simp
  · exfalso; apply hbd
    have : s • (d - a) = s • (b - a) := by linear_combination (exp := 1) hs
    have := smul_right_injective ℂ hs0' this
    linear_combination -this
lemma seg_inter_disjoint {X : Finset ℂ} (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    {a b c d : ℂ} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) {p : ℂ}
    (hp1 : p ∈ segment ℝ a b) (hp2 : p ∈ segment ℝ c d) : False := by
  have e1 := dist_add_dist_of_mem_segment hp1
  have e2 := dist_add_dist_of_mem_segment hp2
  rw [dist_comm c p] at e2
  have h1 := hX a ha c hc hac
  have h2 := hX a ha d hd had
  have h3 := hX b hb c hc hbc
  have h4 := hX b hb d hd hbd
  have t1 := dist_triangle a p c
  have t2 := dist_triangle a p d
  have t3 := dist_triangle b p c
  have t4 := dist_triangle b p d
  rw [dist_comm b p] at t3 t4
  have s1 : dist a p = 1/2 := by linarith
  have s2 : dist p b = 1/2 := by linarith
  have s3 : dist p c = 1/2 := by linarith
  have hpb : p - a = b - p := by
    have hr : SameRay ℝ (p - a) (b - p) := by
      rw [sameRay_iff_norm_add]
      simp only [sub_add_sub_cancel', ← dist_eq_norm]
      rw [dist_comm p a, dist_comm b p, dist_comm b a]; linarith
    exact hr.eq_of_norm_eq
      (by rw [← dist_eq_norm, ← dist_eq_norm, dist_comm p a, dist_comm b p]; linarith)
  have hpc : p - a = c - p := by
    have hr : SameRay ℝ (p - a) (c - p) := by
      rw [sameRay_iff_norm_add]
      simp only [sub_add_sub_cancel', ← dist_eq_norm]
      rw [dist_comm p a, dist_comm c p, dist_comm c a]; linarith
    exact hr.eq_of_norm_eq
      (by rw [← dist_eq_norm, ← dist_eq_norm, dist_comm p a, dist_comm c p]; linarith)
  exact hbc (by rw [hpb] at hpc; linear_combination hpc)
lemma isPlaneGraph_unitPairs {X : Finset ℂ} (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) :
    IsPlaneGraph X (unitPairs X) where
  mem_V e he v hv := by
    unfold unitPairs at he
    exact Finset.mem_sym2_iff.1 (Finset.mem_filter.1 he).1 v hv
  not_diag e he := by
    induction e using Sym2.ind with
    | _ a b =>
    intro h
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    have := (mem_unitPairs.1 he).2.2
    simp at this
  vertex_mem e he v hv hve := by
    induction e using Sym2.ind with
    | _ a b =>
    obtain ⟨ha, hb, hab⟩ := mem_unitPairs.1 he
    rw [edgeSeg_mk] at hve
    have h := dist_add_dist_of_mem_segment hve
    by_contra hne
    simp only [Sym2.mem_iff, not_or] at hne
    have := hX a ha v hv (Ne.symm hne.1)
    have := hX v hv b hb hne.2
    linarith
  inter e he e' he' hne z hz hz' := by
    induction e using Sym2.ind with
    | _ a b =>
    induction e' using Sym2.ind with
    | _ c d =>
    obtain ⟨ha, hb, hab⟩ := mem_unitPairs.1 he
    obtain ⟨hc, hd, hcd⟩ := mem_unitPairs.1 he'
    rw [edgeSeg_mk] at hz hz'
    have hdc : dist d c = 1 := by rw [dist_comm]; exact hcd
    have hba : dist b a = 1 := by rw [dist_comm]; exact hab
    by_cases hac : a = c
    · subst hac
      have hbd : b ≠ d := fun h => hne (by rw [h])
      rw [seg_inter_common hab hcd hz hz' hbd]; exact Sym2.mem_mk_left _ _
    by_cases had : a = d
    · subst had
      have hbc : b ≠ c := fun h => hne (by rw [h, Sym2.eq_swap])
      rw [segment_symm] at hz'
      rw [seg_inter_common hab hdc hz hz' hbc]; exact Sym2.mem_mk_left _ _
    by_cases hbc : b = c
    · subst hbc
      rw [segment_symm] at hz
      rw [seg_inter_common hba hcd hz hz' had]; exact Sym2.mem_mk_right _ _
    by_cases hbd : b = d
    · subst hbd
      rw [segment_symm] at hz hz'
      rw [seg_inter_common hba hdc hz hz' hac]; exact Sym2.mem_mk_right _ _
    exact (seg_inter_disjoint hX ha hb hc hd hab hcd hac had hbc hbd hz hz').elim
lemma cycle_of_not_forest {X : Finset ℂ} {B : Finset (Sym2 ℂ)} (hB : B ⊆ unitPairs X)
    (htri : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y = 1 → dist y z = 1 → dist z x ≠ 1)
    (hnf : ¬ IsForestE B) :
    4 ≤ B.card ∧ (B.card = 4 → ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      B = {s(a, b), s(b, c), s(c, d), s(d, a)}) := by
  unfold IsForestE at hnf
  push_neg at hnf
  obtain ⟨a, b, hab, hr⟩ := hnf
  set R := B.erase s(a, b) with hR
  have hRu : ∀ x y, s(x, y) ∈ R → x ∈ X ∧ y ∈ X ∧ dist x y = 1 := fun x y h =>
    mem_unitPairs.1 (hB (Finset.mem_of_mem_erase h))
  obtain ⟨ha, hb, hdab⟩ := mem_unitPairs.1 (hB hab)
  have hane : a ≠ b := fun h => by rw [h, dist_self] at hdab; norm_num at hdab
  let G : SimpleGraph ℂ := SimpleGraph.fromEdgeSet (R : Set (Sym2 ℂ))
  have hadj : ∀ x y, G.Adj x y ↔ s(x, y) ∈ R ∧ x ≠ y := fun x y => by
    simp [G, SimpleGraph.fromEdgeSet_adj]
  have key : ∀ y, Relation.ReflTransGen (fun x y => s(x, y) ∈ R) a y → G.Reachable a y := by
    intro y hy
    induction hy with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail x y _ hxy ih =>
      refine SimpleGraph.Reachable.trans ih (SimpleGraph.Adj.reachable ((hadj x y).2 ⟨hxy, ?_⟩))
      intro h; have := (hRu x y hxy).2.2; rw [h, dist_self] at this; norm_num at this
  have hreach : G.Reachable a b := key b hr
  obtain ⟨⟨w, hw⟩⟩ : Nonempty (G.Path a b) := ⟨hreach.some.toPath⟩
  have hedges : ∀ e ∈ w.edges, e ∈ R := by
    intro e he
    have := w.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ x y => exact ((hadj x y).1 this).1
  have hlen : w.length ≤ R.card := by
    rw [← SimpleGraph.Walk.length_edges, ← List.toFinset_card_of_nodup hw.isTrail.edges_nodup]
    exact Finset.card_le_card (fun e he => hedges e (List.mem_toFinset.1 he))
  have hBc : B.card = R.card + 1 := (Finset.card_erase_add_one hab).symm
  have hunit : ∀ x y, G.Adj x y → dist x y = 1 ∧ x ∈ X ∧ y ∈ X := fun x y h =>
    let h' := hRu x y ((hadj x y).1 h).1; ⟨h'.2.2, h'.1, h'.2.1⟩
  cases w with
  | nil => exact absurd rfl hane
  | cons h1 w1 =>
    rename_i c
    cases w1 with
    | nil => exact absurd ((hadj _ _).1 h1).1 (Finset.notMem_erase _ _)
    | cons h2 w2 =>
      rename_i d
      cases w2 with
      | nil =>
        obtain ⟨u1, -, hc⟩ := hunit _ _ h1
        obtain ⟨u2, -, -⟩ := hunit _ _ h2
        exact absurd (by rw [dist_comm]; exact hdab) (htri a ha c hc b hb u1 u2)
      | cons h3 w3 =>
        rename_i e
        simp only [SimpleGraph.Walk.length_cons] at hlen
        refine ⟨by omega, fun h4 => ?_⟩
        have hw3 : w3.length = 0 := by omega
        have hw3' := SimpleGraph.Walk.eq_of_length_eq_zero hw3
        subst hw3'
        rw [SimpleGraph.Walk.length_eq_zero_iff] at hw3
        rw [SimpleGraph.Walk.nil_iff_eq_nil] at hw3
        subst w3
        have hsupp := hw.support_nodup
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsupp
        obtain ⟨⟨hac, had, hab'⟩, ⟨hcd, hcb⟩, hdb, -⟩ := hsupp
        have hRe : R = {s(a, c), s(c, d), s(d, e)} := by
          have hsub : ({s(a, c), s(c, d), s(d, e)} : Finset (Sym2 ℂ)) ⊆ R := by
            intro f hf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl | rfl
            · exact ((hadj _ _).1 h1).1
            · exact ((hadj _ _).1 h2).1
            · exact ((hadj _ _).1 h3).1
          symm
          apply Finset.eq_of_subset_of_card_le hsub
          rw [Finset.card_insert_of_notMem (by simp [hac, had, hcd]),
            Finset.card_insert_of_notMem (by simp [hcd, hcb]),
            Finset.card_singleton]
          omega
        refine ⟨a, e, d, c, hab', had, hac, Ne.symm hdb, Ne.symm hcb, Ne.symm hcd, ?_⟩
        rw [← Finset.insert_erase hab, ← hR, hRe]
        ext f
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h) <;> subst h <;> simp [Sym2.eq_swap]
        · rintro (h | h | h | h) <;> subst h <;> simp [Sym2.eq_swap]
lemma unit_pair_in_cycle {X : Finset ℂ}
    (htri : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y = 1 → dist y z = 1 → dist z x ≠ 1)
    {a b c d : ℂ} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d)
    (hab : dist a b = 1) (hbc : dist b c = 1) (hcd : dist c d = 1) (hda : dist d a = 1)
    {x y : ℂ} (hx : x ∈ ({a, b, c, d} : Finset ℂ)) (hy : y ∈ ({a, b, c, d} : Finset ℂ))
    (hxy : dist x y = 1) :
    s(x, y) ∈ ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 ℂ)) := by
  have t1 : dist c a ≠ 1 := htri a ha b hb c hc hab hbc
  have t2 : dist d b ≠ 1 := htri b hb c hc d hd hbc hcd
  have t1' : dist a c ≠ 1 := by rwa [dist_comm]
  have t2' : dist b d ≠ 1 := by rwa [dist_comm]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp_all [Sym2.eq_swap]
theorem unit_graph_counts {X : Finset ℂ} (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (htri : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y = 1 → dist y z = 1 → dist z x ≠ 1)
    (hne : X.Nonempty) :
    (unitPairs X).card + 2 ≤ 2 * X.card ∧
      3 * (unitPairs X).card + 5 ≤ 5 * X.card + (unitRhombi X).card := by
  set E := unitPairs X with hEdef
  have hP := isPlaneGraph_unitPairs hX
  obtain ⟨p, hp⟩ := exists_not_mem_drawing X E
  have hfin := faces_finite hP
  set F := hfin.toFinset with hFdef
  set f0 := connectedComponentIn (drawing X E)ᶜ p with hf0def
  have hf0 : f0 ∈ F := hfin.mem_toFinset.2 (mem_faces_iff.2 ⟨p, hp, rfl⟩)
  set F' := F.erase f0 with hF'def
  have hfaces : ∀ f ∈ F', f ∈ faces X E := fun f hf =>
    hfin.mem_toFinset.1 (Finset.mem_of_mem_erase hf)
  have hpf : ∀ f ∈ F', p ∉ f := by
    intro f hf hpf
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 (hfaces f hf)
    exact (Finset.mem_erase.1 hf).1 (connectedComponentIn_eq hpf)
  have hcyc : ∀ f ∈ F', 4 ≤ (bdryEdges E f).card ∧ ((bdryEdges E f).card = 4 →
      ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        bdryEdges E f = {s(a, b), s(b, c), s(c, d), s(d, a)}) := fun f hf =>
    cycle_of_not_forest (Finset.filter_subset _ _) htri
      (not_forest_bdryEdges hP (hfaces f hf) hp (hpf f hf))
  have heul := euler_ineq _ rfl hP hne
  rw [hfin.encard_eq_coe_toFinset_card] at heul
  have heul' : E.card + 2 ≤ F.card + X.card := by exact_mod_cast heul
  have hF'c : F'.card + 1 = F.card := Finset.card_erase_add_one hf0
  have hsum : ∑ f ∈ F', (bdryEdges E f).card ≤ 2 * E.card := by
    calc ∑ f ∈ F', (bdryEdges E f).card
        = ∑ f ∈ F', ∑ e ∈ E, if e ∈ bdryEdges E f then 1 else 0 := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext e
          simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨Finset.mem_of_mem_filter _ h, h⟩, fun h => h.2⟩
      _ = ∑ e ∈ E, (F'.filter (fun f => e ∈ bdryEdges E f)).card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
      _ ≤ ∑ e ∈ E, 2 := by
          refine Finset.sum_le_sum fun e he => ?_
          have h2 := encard_faces_bdry_le_two hP he
          have hsub : ((F'.filter (fun f => e ∈ bdryEdges E f) : Finset (Set ℂ)) : Set (Set ℂ)) ⊆
              {f ∈ faces X E | e ∈ bdryEdges E f} := by
            intro f hf
            rw [Finset.coe_filter] at hf
            exact ⟨hfaces f hf.1, hf.2⟩
          have := (encard_le_encard hsub).trans h2
          rw [Set.encard_coe_eq_coe_finsetCard] at this
          exact_mod_cast this
      _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  set F4 := F'.filter (fun f => (bdryEdges E f).card = 4) with hF4def
  have hsplit : 4 * F4.card + 5 * (F'.card - F4.card) ≤ ∑ f ∈ F', (bdryEdges E f).card := by
    rw [← Finset.sum_filter_add_sum_filter_not F' (fun f => (bdryEdges E f).card = 4)]
    have h1 : ∑ f ∈ F4, (bdryEdges E f).card = 4 * F4.card := by
      rw [Finset.sum_congr rfl (fun f hf => (Finset.mem_filter.1 hf).2), Finset.sum_const,
        smul_eq_mul, mul_comm]
    have h2 : 5 * (F'.filter (fun f => ¬ (bdryEdges E f).card = 4)).card ≤
        ∑ f ∈ F'.filter (fun f => ¬ (bdryEdges E f).card = 4), (bdryEdges E f).card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun f hf => ?_
      obtain ⟨hf, hne4⟩ := Finset.mem_filter.1 hf
      have := (hcyc f hf).1
      omega
    have h3 := Finset.card_filter_add_card_filter_not
      (s := F') (fun f => (bdryEdges E f).card = 4)
    rw [← hF4def] at h3 ⊢
    rw [h1]
    have : F'.card - F4.card = (F'.filter (fun f => ¬ (bdryEdges E f).card = 4)).card := by
      omega
    rw [this]
    omega
  have hq : F4.card ≤ (unitRhombi X).card := by
    let g : Set ℂ → Finset ℂ := fun f => X.filter (fun x => ∃ e ∈ bdryEdges E f, x ∈ e)
    have hdata : ∀ f ∈ F4, ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        bdryEdges E f = {s(a, b), s(b, c), s(c, d), s(d, a)} ∧ a ∈ X ∧ b ∈ X ∧ c ∈ X ∧
        d ∈ X ∧ dist a b = 1 ∧ dist b c = 1 ∧ dist c d = 1 ∧ dist d a = 1 ∧
        g f = {a, b, c, d} := by
      intro f hf
      obtain ⟨hf', h4⟩ := Finset.mem_filter.1 hf
      obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hB⟩ := (hcyc f hf').2 h4
      have hu : ∀ x y, s(x, y) ∈ bdryEdges E f → x ∈ X ∧ y ∈ X ∧ dist x y = 1 :=
        fun x y h => mem_unitPairs.1 (Finset.mem_of_mem_filter _ h)
      obtain ⟨ha, hb, h1⟩ := hu a b (by rw [hB]; simp)
      obtain ⟨-, hc, h2⟩ := hu b c (by rw [hB]; simp)
      obtain ⟨-, hd, h3⟩ := hu c d (by rw [hB]; simp)
      obtain ⟨-, -, h4'⟩ := hu d a (by rw [hB]; simp)
      refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hB, ha, hb, hc, hd, h1, h2, h3, h4', ?_⟩
      ext x
      simp only [g, Finset.mem_filter, hB, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨-, e, he, hxe⟩
        rcases he with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hxe with rfl | rfl <;>
          simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨ha, s(x, b), Or.inl rfl, Sym2.mem_mk_left _ _⟩
        · exact ⟨hb, s(a, x), Or.inl rfl, Sym2.mem_mk_right _ _⟩
        · exact ⟨hc, s(x, d), Or.inr (Or.inr (Or.inl rfl)), Sym2.mem_mk_left _ _⟩
        · exact ⟨hd, s(c, x), Or.inr (Or.inr (Or.inl rfl)), Sym2.mem_mk_right _ _⟩
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro f hf
      obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, -, ha, hb, hc, hd, h1, h2, h3, h4,
        hg⟩ := hdata f hf
      rw [Finset.mem_coe, hg]
      refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩,
        a, b, c, d, rfl, h1, h2, h3, h4⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]),
          Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
    · intro f hf f' hf' hgg
      obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hB, ha, hb, hc, hd, h1, h2, h3, h4,
        hg⟩ := hdata f hf
      obtain ⟨a', b', c', d', -, -, -, -, -, -, hB', -, -, -, -, -, -, -, -, hg'⟩ :=
        hdata f' hf'
      have hsub : bdryEdges E f' ⊆ bdryEdges E f := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
        have hxy := mem_unitPairs.1 (Finset.mem_of_mem_filter _ he)
        have hxg : x ∈ g f' := Finset.mem_filter.2 ⟨hxy.1, _, he, Sym2.mem_mk_left _ _⟩
        have hyg : y ∈ g f' := Finset.mem_filter.2 ⟨hxy.2.1, _, he, Sym2.mem_mk_right _ _⟩
        have hgg' : g f' = g f := hgg.symm
        rw [hgg', hg] at hxg hyg
        rw [hB]
        exact unit_pair_in_cycle htri ha hb hc hd hab hac had hbc hbd hcd h1 h2 h3 h4 hxg hyg
          hxy.2.2
      have hBB : bdryEdges E f' = bdryEdges E f := Finset.eq_of_subset_of_card_le hsub
        (by rw [(Finset.mem_filter.1 hf).2, (Finset.mem_filter.1 hf').2])
      have hff := Finset.mem_of_mem_filter _ hf
      have hff' := Finset.mem_of_mem_filter _ hf'
      exact eq_of_bdryEdges_cycle4 hP (hfaces f hff) (hfaces f' hff') hp (hpf f hff)
        (hpf f' hff') hab hac had hbc hbd hcd hB (hBB.trans hB)
  have hF4le : F4.card ≤ F'.card := Finset.card_filter_le _ _
  constructor
  · omega
  · omega
end UnitGraph
end EstablishedExternalResults
end
end PlaneFaces
section FaceCount
open scoped BigOperators Real
open EstablishedExternalResults
noncomputable section
open Classical
namespace Erdos99
def toC : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
lemma dist_toC (x y : Plane) : dist (toC x) (toC y) = dist x y := toC.dist_map x y
lemma mem_unitEdges {X : Finset Plane} {a b : Plane} :
    s(a, b) ∈ unitEdges X ↔ a ∈ X ∧ b ∈ X ∧ dist a b = 1 := by
  unfold unitEdges
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, he⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy, hxy⟩
    · exact ⟨hy, hx, by rw [dist_comm]; exact hxy⟩
  · rintro ⟨ha, hb, hab⟩
    exact ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
lemma unitPairs_image (X : Finset Plane) :
    unitPairs (X.image toC) = (unitEdges X).image (Sym2.map toC) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
  rw [mem_unitPairs]
  constructor
  · rintro ⟨hu, hv, huv⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_image.2 ⟨s(x, y), mem_unitEdges.2 ⟨hx, hy, by rwa [dist_toC] at huv⟩, rfl⟩
  · intro h
    obtain ⟨e', he', hmap⟩ := Finset.mem_image.1 h
    induction e' using Sym2.ind with
    | _ x y =>
    obtain ⟨hx, hy, hxy⟩ := mem_unitEdges.1 he'
    rw [Sym2.map_mk] at hmap
    rcases Sym2.eq_iff.1 hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy, by rwa [dist_toC]⟩
    · exact ⟨Finset.mem_image_of_mem _ hy, Finset.mem_image_of_mem _ hx,
        by rw [dist_toC, dist_comm]; exact hxy⟩
lemma card_unitRhombi_image_le (X : Finset Plane) :
    (unitRhombi (X.image toC)).card ≤ (rhombi X).card := by
  refine Finset.card_le_card_of_injOn (fun S => S.image toC.symm) ?_ ?_
  · intro S hS
    rw [Finset.mem_coe] at hS ⊢
    obtain ⟨hP, a, b, c, d, rfl, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hS
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hP
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩, toC.symm a, toC.symm b,
      toC.symm c, toC.symm d, by simp [Finset.image_insert], ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (hsub hy)
      simpa using hz
    · rw [Finset.card_image_of_injective _ toC.symm.injective, hcard]
    all_goals rw [LinearIsometryEquiv.dist_map]; assumption
  · intro S _ T _ h
    exact Finset.image_injective toC.symm.injective h
theorem unitEdges_rhombi_counts {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) (hne : X.Nonempty) :
    (unitEdges X).card + 2 ≤ 2 * X.card ∧
      3 * (unitEdges X).card + 5 ≤ 5 * X.card + (rhombi X).card := by
  set Y := X.image toC
  have hY : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 1 ≤ dist x y := by
    intro x' hx' y' hy' hxy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    rw [dist_toC]; exact hX x hx y hy (fun h => hxy (by rw [h]))
  have htriY : ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, dist x y = 1 → dist y z = 1 → dist z x ≠ 1 := by
    intro x' hx' y' hy' z' hz' h1 h2 h3
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
    rw [dist_toC] at h1 h2 h3
    exact htri ⟨x, hx, y, hy, z, hz, h1, h2, by rw [dist_comm]; exact h3⟩
  obtain ⟨c1, c2⟩ := unit_graph_counts hY htriY (hne.image _)
  have hYc : Y.card = X.card := Finset.card_image_of_injective _ toC.injective
  have hm : (unitPairs Y).card = (unitEdges X).card := by
    rw [unitPairs_image, Finset.card_image_of_injective _ (Sym2.map.injective toC.injective)]
  have hq : (unitRhombi Y).card ≤ (rhombi X).card := card_unitRhombi_image_le X
  rw [hm, hYc] at c1 c2
  exact ⟨c1, by omega⟩
end Erdos99
end
end FaceCount
end
