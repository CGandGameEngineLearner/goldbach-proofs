import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part035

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

section -- Erdos99Lean.Sides
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem wc_shift {a b : ℂ} (hab : a ≠ b) (z w : ℂ) :
    EstablishedExternalResults.wc a b (z + (b - a) * w) = EstablishedExternalResults.wc a b z + w := by
  have h : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  unfold EstablishedExternalResults.wc
  field_simp
  ring
theorem dist_shift (z d w : ℂ) : dist (z + d * w) z = ‖d‖ * ‖w‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul]
theorem exists_side_points {a b z : ℂ} (hab : a ≠ b) (hz : z ∈ openSegment ℝ a b) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ s : ℝ, 0 < s ∧ z + (b - a) * ((s : ℂ) * Complex.I) ∈ Metric.ball z ρ ∧
      z + (b - a) * (-((s : ℂ) * Complex.I)) ∈ Metric.ball z ρ ∧
      (EstablishedExternalResults.wc a b (z + (b - a) * ((s : ℂ) * Complex.I))).im = s ∧
      (EstablishedExternalResults.wc a b (z + (b - a) * (-((s : ℂ) * Complex.I)))).im = -s := by
  have hba : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hz' := (EstablishedExternalResults.mem_openSegment_iff_wc hab z).1 hz
  set s : ℝ := ρ / (2 * ‖b - a‖) with hs
  have hspos : 0 < s := by positivity
  have hnorm : ‖b - a‖ * ‖(s : ℂ) * Complex.I‖ < ρ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hspos.le, hs]
    field_simp
    linarith
  refine ⟨s, hspos, ?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_shift]
    exact hnorm
  · rw [Metric.mem_ball, dist_shift, norm_neg]
    exact hnorm
  · rw [wc_shift hab, Complex.add_im, hz'.1]
    simp
  · rw [wc_shift hab, Complex.add_im, hz'.1]
    simp
theorem exists_left_point {a b z : ℂ} (hab : a ≠ b) (hz : z ∈ openSegment ℝ a b) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ y ∈ Metric.ball z ρ, 0 < (EstablishedExternalResults.wc a b y).im := by
  obtain ⟨s, hs, h1, -, h3, -⟩ := exists_side_points hab hz hρ
  exact ⟨_, h1, by rw [h3]; exact hs⟩
theorem face_subset_compl' {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) :
    f ⊆ (EstablishedExternalResults.drawing V E)ᶜ := by
  obtain ⟨x, -, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hf
  exact connectedComponentIn_subset _ _
theorem face_eq_of_mem {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {f g : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) (hg : g ∈ EstablishedExternalResults.faces V E)
    {y : ℂ} (hyf : y ∈ f) (hyg : y ∈ g) : f = g := by
  obtain ⟨x, -, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hf
  obtain ⟨x', -, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hg
  rw [connectedComponentIn_eq hyf, connectedComponentIn_eq hyg]
theorem face_nonempty {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) : f.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hf
  exact ⟨x, mem_connectedComponentIn hx⟩
theorem mem_drawing_of_mem_segment {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {a b : ℂ}
    (he : s(a, b) ∈ E) {z : ℂ} (hz : z ∈ segment ℝ a b) :
    z ∈ EstablishedExternalResults.drawing V E := by
  refine Or.inr (Set.mem_iUnion₂.2 ⟨s(a, b), he, ?_⟩)
  rw [EstablishedExternalResults.edgeSeg_mk]
  exact hz
theorem drawing_eq_erase_union {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {a b : ℂ} (he : s(a, b) ∈ E) :
    EstablishedExternalResults.drawing V E =
      EstablishedExternalResults.drawing V (E.erase s(a, b)) ∪ segment ℝ a b := by
  rw [← EstablishedExternalResults.edgeSeg_mk, ← EstablishedExternalResults.drawing_insert_edge,
    Finset.insert_erase he]
theorem ne_of_mem_edges {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) : a ≠ b :=
  fun h => hP.not_diag _ he (by simp [h])
theorem swap_mem_edges {E : Finset (Sym2 ℂ)} {a b : ℂ} (he : s(a, b) ∈ E) : s(b, a) ∈ E := by
  rwa [Sym2.eq_swap]
theorem exists_face_left {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) {z : ℂ}
    (hz : z ∈ openSegment ℝ a b) :
    ∃ ρ > 0, ∃ f ∈ EstablishedExternalResults.faces V E,
      ∀ y ∈ Metric.ball z ρ, 0 < (EstablishedExternalResults.wc a b y).im → y ∈ f := by
  have hab := ne_of_mem_edges hP he
  have hseg : ∀ w ∈ openSegment ℝ a b,
      w ∉ EstablishedExternalResults.drawing V (E.erase s(a, b)) :=
    EstablishedExternalResults.openSegment_not_mem_drawing hP he subset_rfl subset_rfl
  obtain ⟨ρ, hρ, hρH, -⟩ := EstablishedExternalResults.exists_ball_local hab
    (EstablishedExternalResults.isClosed_drawing V (E.erase s(a, b))) hz (hseg z hz)
  set B := Metric.ball z ρ ∩ EstablishedExternalResults.leftHalf a b with hB
  have hBc : B ⊆ (EstablishedExternalResults.drawing V E)ᶜ := by
    rintro y ⟨hy1, hy2⟩ hyd
    rw [drawing_eq_erase_union he] at hyd
    rcases hyd with h | h
    · exact hρH hy1 h
    · have h0 := Erdos99.wc_im_of_mem_segment h
      have h2 : 0 < (EstablishedExternalResults.wc a b y).im := hy2
      linarith
  obtain ⟨y0, hy0, hy0l⟩ := exists_left_point hab hz hρ
  have hy0B : y0 ∈ B := ⟨hy0, hy0l⟩
  refine ⟨ρ, hρ, connectedComponentIn (EstablishedExternalResults.drawing V E)ᶜ y0,
    EstablishedExternalResults.mem_faces_iff.2 ⟨y0, hBc hy0B, rfl⟩, fun y hy hyl => ?_⟩
  have hconv : Convex ℝ B :=
    (convex_ball z ρ).inter (EstablishedExternalResults.convex_leftHalf (a := a) (b := b))
  exact hconv.isPreconnected.subset_connectedComponentIn hy0B hBc ⟨hy, hyl⟩
def IsLeftFace (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (a b : ℂ) (f : Set ℂ) : Prop :=
  f ∈ EstablishedExternalResults.faces V E ∧
    ∃ z ∈ openSegment ℝ a b, ∃ ρ > 0, ∀ y ∈ Metric.ball z ρ, 0 < ((y - a) / (b - a)).im → y ∈ f
noncomputable def leftFace (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (a b : ℂ) : Set ℂ :=
  Classical.epsilon (IsLeftFace V E a b)
theorem exists_isLeftFace {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) :
    ∃ f, IsLeftFace V E a b f := by
  obtain ⟨z, hz⟩ := EstablishedExternalResults.exists_mem_openSegment (ne_of_mem_edges hP he)
  obtain ⟨ρ, hρ, f, hf, hsub⟩ := exists_face_left hP he hz
  exact ⟨f, hf, z, hz, ρ, hρ, hsub⟩
theorem IsLeftFace.local {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) {f : Set ℂ}
    (hf : IsLeftFace V E a b f) :
    ∀ z ∈ openSegment ℝ a b, ∃ ρ > 0, ∀ g ∈ EstablishedExternalResults.faces V E,
      ∀ y ∈ Metric.ball z ρ, y ∈ g → 0 < (EstablishedExternalResults.wc a b y).im → g = f := by
  have hab := ne_of_mem_edges hP he
  obtain ⟨F, hF⟩ := EstablishedExternalResults.side_face hP he
  obtain ⟨hff, z0, hz0, ρ0, hρ0, hsub⟩ := hf
  have hfF : f = F := by
    obtain ⟨ρ1, hρ1, h1⟩ := hF z0 hz0
    obtain ⟨y, hy, hyl⟩ := exists_left_point hab hz0 (lt_min hρ0 hρ1)
    exact h1 f hff y ⟨Metric.ball_subset_ball (min_le_right _ _) hy,
      hsub y (Metric.ball_subset_ball (min_le_left _ _) hy) hyl⟩ hyl
  rw [hfF]
  intro z hz
  obtain ⟨ρ, hρ, h⟩ := hF z hz
  exact ⟨ρ, hρ, fun g hg y hy hyg hyl => h g hg y ⟨hy, hyg⟩ hyl⟩
theorem IsLeftFace.unique {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) {f g : Set ℂ}
    (hf : IsLeftFace V E a b f) (hg : IsLeftFace V E a b g) : g = f := by
  have hab := ne_of_mem_edges hP he
  obtain ⟨hgF, z, hz, ρ, hρ, hsub⟩ := hg
  obtain ⟨ρ1, hρ1, h1⟩ := hf.local hP he z hz
  obtain ⟨y, hy, hyl⟩ := exists_left_point hab hz (lt_min hρ hρ1)
  exact h1 g hgF y (Metric.ball_subset_ball (min_le_right _ _) hy)
    (hsub y (Metric.ball_subset_ball (min_le_left _ _) hy) hyl) hyl
theorem isLeftFace_leftFace {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) :
    IsLeftFace V E a b (leftFace V E a b) :=
  Classical.epsilon_spec (exists_isLeftFace hP he)
theorem leftFace_eq_iff {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) {f : Set ℂ} :
    leftFace V E a b = f ↔ IsLeftFace V E a b f :=
  ⟨fun h => h ▸ isLeftFace_leftFace hP he,
    fun h => h.unique hP he (isLeftFace_leftFace hP he)⟩
theorem leftFace_mem_faces {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) :
    leftFace V E a b ∈ EstablishedExternalResults.faces V E :=
  (isLeftFace_leftFace hP he).1
theorem leftFace_local {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) {z : ℂ}
    (hz : z ∈ openSegment ℝ a b) :
    ∃ ρ > 0, ∀ y ∈ Metric.ball z ρ, 0 < (EstablishedExternalResults.wc a b y).im →
      y ∈ leftFace V E a b := by
  obtain ⟨ρ, hρ, f, hf, hsub⟩ := exists_face_left hP he hz
  have hL : leftFace V E a b = f := (leftFace_eq_iff hP he).2 ⟨hf, z, hz, ρ, hρ, hsub⟩
  rw [hL]
  exact ⟨ρ, hρ, hsub⟩
theorem leftFace_local_swap {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) {z : ℂ}
    (hz : z ∈ openSegment ℝ a b) :
    ∃ ρ > 0, ∀ y ∈ Metric.ball z ρ, (EstablishedExternalResults.wc a b y).im < 0 →
      y ∈ leftFace V E b a := by
  have hab := ne_of_mem_edges hP he
  obtain ⟨ρ, hρ, h⟩ := leftFace_local hP (swap_mem_edges he) (by rwa [openSegment_symm] at hz)
  refine ⟨ρ, hρ, fun y hy hyl => h y hy ?_⟩
  rw [EstablishedExternalResults.wc_swap hab, Complex.sub_im, Complex.one_im]
  linarith
theorem mem_bdryEdges_iff {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) :
    s(a, b) ∈ EstablishedExternalResults.bdryEdges E f ↔
      leftFace V E a b = f ∨ leftFace V E b a = f := by
  have hab := ne_of_mem_edges hP he
  have he' := swap_mem_edges he
  constructor
  · intro hb
    obtain ⟨-, z, hz, hzc⟩ := Finset.mem_filter.1 hb
    rw [EstablishedExternalResults.edgeOpenSeg_mk] at hz
    obtain ⟨ρ, hρ, -, hline⟩ := EstablishedExternalResults.exists_ball_local hab
      (EstablishedExternalResults.isClosed_drawing V (E.erase s(a, b))) hz
      (EstablishedExternalResults.openSegment_not_mem_drawing hP he subset_rfl subset_rfl z hz)
    obtain ⟨ρ1, hρ1, h1⟩ := (isLeftFace_leftFace hP he).local hP he z hz
    obtain ⟨ρ2, hρ2, h2⟩ := (isLeftFace_leftFace hP he').local hP he' z
      (by rwa [openSegment_symm] at hz)
    obtain ⟨y, hyb, hyf⟩ := mem_closure_iff.1 hzc _ Metric.isOpen_ball
      (Metric.mem_ball_self (lt_min hρ (lt_min hρ1 hρ2)))
    have hy0 : y ∈ Metric.ball z ρ := Metric.ball_subset_ball (min_le_left _ _) hyb
    have hy1 : y ∈ Metric.ball z ρ1 :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hyb
    have hy2 : y ∈ Metric.ball z ρ2 :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hyb
    have hne : (EstablishedExternalResults.wc a b y).im ≠ 0 := by
      intro him
      exact face_subset_compl' hf hyf
        (mem_drawing_of_mem_segment he (openSegment_subset_segment ℝ a b (hline y hy0 him)))
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · right
      refine (h2 f hf y hy2 hyf ?_).symm
      rw [EstablishedExternalResults.wc_swap hab, Complex.sub_im, Complex.one_im]
      linarith
    · left
      exact (h1 f hf y hy1 hyf hpos).symm
  · intro h
    obtain ⟨z, hz⟩ := EstablishedExternalResults.exists_mem_openSegment hab
    refine Finset.mem_filter.2 ⟨he, z, by rw [EstablishedExternalResults.edgeOpenSeg_mk]; exact hz, ?_⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases h with h | h
    · obtain ⟨ρ, hρ, hsub⟩ := leftFace_local hP he hz
      obtain ⟨y, hy, hyl⟩ := exists_left_point hab hz (lt_min hρ hε)
      refine ⟨y, h ▸ hsub y (Metric.ball_subset_ball (min_le_left _ _) hy) hyl, ?_⟩
      rw [dist_comm]
      exact lt_of_lt_of_le hy (min_le_right _ _)
    · obtain ⟨ρ, hρ, hsub⟩ := leftFace_local_swap hP he hz
      obtain ⟨s, hs, -, h2, -, h4⟩ := exists_side_points hab hz (lt_min hρ hε)
      refine ⟨_, h ▸ hsub _ (Metric.ball_subset_ball (min_le_left _ _) h2) (by rw [h4]; linarith), ?_⟩
      rw [dist_comm]
      exact lt_of_lt_of_le h2 (min_le_right _ _)
noncomputable def edgeSides (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (e : Sym2 ℂ) (f : Set ℂ) : ℕ :=
  Sym2.lift ⟨fun a b => (if leftFace V E a b = f then 1 else 0) +
    (if leftFace V E b a = f then 1 else 0), fun _ _ => add_comm _ _⟩ e
noncomputable def sideLen (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (f : Set ℂ) : ℕ :=
  ∑ e ∈ E, edgeSides V E e f
theorem edgeSides_mk (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (a b : ℂ) (f : Set ℂ) :
    edgeSides V E s(a, b) f =
      (if leftFace V E a b = f then 1 else 0) + (if leftFace V E b a = f then 1 else 0) :=
  rfl
theorem edgeSides_le_two (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (e : Sym2 ℂ) (f : Set ℂ) :
    edgeSides V E e f ≤ 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [edgeSides_mk]
    split_ifs <;> omega
theorem sum_edgeSides (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (Fs : Finset (Set ℂ)) (a b : ℂ) :
    ∑ f ∈ Fs, edgeSides V E s(a, b) f =
      (if leftFace V E a b ∈ Fs then 1 else 0) + (if leftFace V E b a ∈ Fs then 1 else 0) := by
  simp only [edgeSides_mk, Finset.sum_add_distrib, Finset.sum_ite_eq]
theorem one_le_edgeSides_iff {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {e : Sym2 ℂ} (he : e ∈ E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) :
    1 ≤ edgeSides V E e f ↔ e ∈ EstablishedExternalResults.bdryEdges E f := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_bdryEdges_iff hP he hf, edgeSides_mk]
    split_ifs with h1 h2 h2 <;> simp_all
theorem sideLen_eq_sum_bdryEdges {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) :
    sideLen V E f = ∑ e ∈ EstablishedExternalResults.bdryEdges E f, edgeSides V E e f := by
  unfold sideLen
  symm
  apply Finset.sum_subset (bdryEdges_subset E f)
  intro e heE hnb
  have h := (one_le_edgeSides_iff hP heE hf).not.2 hnb
  omega
theorem card_bdryEdges_le_sideLen {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) :
    (EstablishedExternalResults.bdryEdges E f).card ≤ sideLen V E f := by
  rw [sideLen_eq_sum_bdryEdges hP hf, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun e he =>
    (one_le_edgeSides_iff hP (bdryEdges_subset E f he) hf).2 he
theorem sideLen_le_two_mul_card_bdryEdges {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) :
    sideLen V E f ≤ 2 * (EstablishedExternalResults.bdryEdges E f).card := by
  rw [sideLen_eq_sum_bdryEdges hP hf, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun e _ => edgeSides_le_two V E e f
theorem sideLen_eq_card_add_card_both {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) :
    sideLen V E f = (EstablishedExternalResults.bdryEdges E f).card +
      ((EstablishedExternalResults.bdryEdges E f).filter (fun e => edgeSides V E e f = 2)).card := by
  rw [sideLen_eq_sum_bdryEdges hP hf, Finset.card_filter, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  have h1 := (one_le_edgeSides_iff hP (bdryEdges_subset E f he) hf).2 he
  have h2 := edgeSides_le_two V E e f
  split_ifs <;> omega
theorem sideLen_eq_sum_weights {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) :
    sideLen V E f = ∑ e ∈ EstablishedExternalResults.bdryEdges E f,
      (if ∀ g ∈ EstablishedExternalResults.faces V E,
        e ∈ EstablishedExternalResults.bdryEdges E g → g = f then 2 else 1) := by
  rw [sideLen_eq_sum_bdryEdges hP hf]
  refine Finset.sum_congr rfl fun e he => ?_
  have heE := bdryEdges_subset E f he
  induction e using Sym2.ind with
  | _ a b =>
    have hb := (mem_bdryEdges_iff hP heE hf).1 he
    have hL1 := leftFace_mem_faces hP heE
    have hL2 := leftFace_mem_faces hP (swap_mem_edges heE)
    have hb1 : s(a, b) ∈ EstablishedExternalResults.bdryEdges E (leftFace V E a b) :=
      (mem_bdryEdges_iff hP heE hL1).2 (Or.inl rfl)
    have hb2 : s(a, b) ∈ EstablishedExternalResults.bdryEdges E (leftFace V E b a) :=
      (mem_bdryEdges_iff hP heE hL2).2 (Or.inr rfl)
    rw [edgeSides_mk]
    by_cases hall : ∀ g ∈ EstablishedExternalResults.faces V E,
        s(a, b) ∈ EstablishedExternalResults.bdryEdges E g → g = f
    · rw [if_pos hall, if_pos (hall _ hL1 hb1), if_pos (hall _ hL2 hb2)]
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨g, hg, hgb, hgf⟩ := hall
      rcases (mem_bdryEdges_iff hP heE hg).1 hgb with h | h
      · have : leftFace V E a b ≠ f := by rw [h]; exact hgf
        rcases hb with h' | h'
        · exact absurd h' this
        · rw [if_neg this, if_pos h']
      · have : leftFace V E b a ≠ f := by rw [h]; exact hgf
        rcases hb with h' | h'
        · rw [if_pos h', if_neg this]
        · exact absurd h' this
theorem sum_sideLen_le (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (Fs : Finset (Set ℂ)) :
    ∑ f ∈ Fs, sideLen V E f ≤ 2 * E.card := by
  unfold sideLen
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e _ => ?_
  induction e using Sym2.ind with
  | _ a b =>
    rw [sum_edgeSides]
    split_ifs <;> omega
theorem sum_sideLen_faces {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) :
    ∑ f ∈ (EstablishedExternalResults.faces_finite hP).toFinset, sideLen V E f = 2 * E.card := by
  unfold sideLen
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
    rw [sum_edgeSides, if_pos ((EstablishedExternalResults.faces_finite hP).mem_toFinset.2
        (leftFace_mem_faces hP he)),
      if_pos ((EstablishedExternalResults.faces_finite hP).mem_toFinset.2
        (leftFace_mem_faces hP (swap_mem_edges he)))]
theorem edgeSides_le_one_of_convex {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (he : s(a, b) ∈ E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) (hc : Convex ℝ f) :
    edgeSides V E s(a, b) f ≤ 1 := by
  have hab := ne_of_mem_edges hP he
  rw [edgeSides_mk]
  split_ifs with h1 h2 <;> try omega
  exfalso
  obtain ⟨z, hz⟩ := EstablishedExternalResults.exists_mem_openSegment hab
  obtain ⟨ρ1, hρ1, hs1⟩ := leftFace_local hP he hz
  obtain ⟨ρ2, hρ2, hs2⟩ := leftFace_local_swap hP he hz
  obtain ⟨s, hs, hy1, hy2, him1, him2⟩ := exists_side_points hab hz (lt_min hρ1 hρ2)
  have hf1 : z + (b - a) * ((s : ℂ) * Complex.I) ∈ f :=
    h1 ▸ hs1 _ (Metric.ball_subset_ball (min_le_left _ _) hy1) (by rw [him1]; exact hs)
  have hf2 : z + (b - a) * (-((s : ℂ) * Complex.I)) ∈ f :=
    h2 ▸ hs2 _ (Metric.ball_subset_ball (min_le_right _ _) hy2) (by rw [him2]; linarith)
  have hmid := hc hf1 hf2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have heq : (1 / 2 : ℝ) • (z + (b - a) * ((s : ℂ) * Complex.I)) +
      (1 / 2 : ℝ) • (z + (b - a) * (-((s : ℂ) * Complex.I))) = z := by
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [heq] at hmid
  exact face_subset_compl' hf hmid
    (mem_drawing_of_mem_segment he (openSegment_subset_segment ℝ a b hz))
theorem sideLen_eq_card_bdryEdges_of_convex {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) (hc : Convex ℝ f) :
    sideLen V E f = (EstablishedExternalResults.bdryEdges E f).card := by
  refine le_antisymm ?_ (card_bdryEdges_le_sideLen hP hf)
  rw [sideLen_eq_sum_bdryEdges hP hf, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun e he => ?_
  have heE := bdryEdges_subset E f he
  induction e using Sym2.ind with
  | _ a b => exact edgeSides_le_one_of_convex hP heE hf hc
theorem leftFace_subset {V V' : Finset ℂ} {E E' : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hP' : EstablishedExternalResults.IsPlaneGraph V' E') (hV : V' ⊆ V) (hE : E' ⊆ E) {a b : ℂ}
    (he : s(a, b) ∈ E') : leftFace V E a b ⊆ leftFace V' E' a b := by
  have heE := hE he
  have hab := ne_of_mem_edges hP heE
  obtain ⟨hLf, z, hz, ρ, hρ, hsub⟩ := isLeftFace_leftFace hP heE
  obtain ⟨ρ', hρ', h'⟩ := leftFace_local hP' he hz
  obtain ⟨y, hy, hyl⟩ := exists_left_point hab hz (lt_min hρ hρ')
  have hyL : y ∈ leftFace V E a b := hsub y (Metric.ball_subset_ball (min_le_left _ _) hy) hyl
  have hyL' : y ∈ leftFace V' E' a b := h' y (Metric.ball_subset_ball (min_le_right _ _) hy) hyl
  have hdsub := drawing_subset hV hE
  obtain ⟨x, -, hxeq⟩ := EstablishedExternalResults.mem_faces_iff.1 hLf
  have hpre : IsPreconnected (leftFace V E a b) := by
    rw [hxeq]
    exact isPreconnected_connectedComponentIn
  have hc : leftFace V E a b ⊆ (EstablishedExternalResults.drawing V' E')ᶜ :=
    fun w hw hwd => face_subset_compl' hLf hw (hdsub hwd)
  obtain ⟨x', -, hx'eq⟩ := EstablishedExternalResults.mem_faces_iff.1 (leftFace_mem_faces hP' he)
  rw [hx'eq, connectedComponentIn_eq (hx'eq ▸ hyL')]
  exact hpre.subset_connectedComponentIn hyL hc
theorem leftFace_eq_of_subset {V V' : Finset ℂ} {E E' : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hP' : EstablishedExternalResults.IsPlaneGraph V' E') (hV : V' ⊆ V) (hE : E' ⊆ E) {a b : ℂ}
    (he : s(a, b) ∈ E') {Φ : Set ℂ} (hΦ : Φ ∈ EstablishedExternalResults.faces V' E')
    (hsub : leftFace V E a b ⊆ Φ) : leftFace V' E' a b = Φ := by
  obtain ⟨y, hy⟩ := face_nonempty (leftFace_mem_faces hP (hE he))
  exact face_eq_of_mem (leftFace_mem_faces hP' he) hΦ (leftFace_subset hP hP' hV hE he hy) (hsub hy)
noncomputable def compOf (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (v : ℂ) : Finset ℂ :=
  V.filter (fun w => Relation.ReflTransGen (fun x y => s(x, y) ∈ E) v w)
noncomputable def compsOf (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : Finset (Finset ℂ) :=
  V.image (compOf V E)
noncomputable def numComps (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : ℕ := (compsOf V E).card
theorem mem_compOf {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v w : ℂ} :
    w ∈ compOf V E v ↔ w ∈ V ∧ Relation.ReflTransGen (fun x y => s(x, y) ∈ E) v w := by
  unfold compOf
  rw [Finset.mem_filter]
theorem self_mem_compOf {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v : ℂ} (hv : v ∈ V) :
    v ∈ compOf V E v :=
  mem_compOf.2 ⟨hv, Relation.ReflTransGen.refl⟩
theorem compOf_eq_iff {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v w : ℂ} (hw : w ∈ V) :
    compOf V E v = compOf V E w ↔ Relation.ReflTransGen (fun x y => s(x, y) ∈ E) v w := by
  constructor
  · intro h
    have hw' : w ∈ compOf V E w := self_mem_compOf hw
    rw [← h] at hw'
    exact (mem_compOf.1 hw').2
  · intro h
    ext u
    rw [mem_compOf, mem_compOf]
    constructor
    · rintro ⟨hu, hvu⟩
      exact ⟨hu, (EstablishedExternalResults.reach_symm h).trans hvu⟩
    · rintro ⟨hu, hwu⟩
      exact ⟨hu, h.trans hwu⟩
theorem compsOf_eq_of_mem {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {K K' : Finset ℂ}
    (hK : K ∈ compsOf V E) (hK' : K' ∈ compsOf V E) {u : ℂ} (hu : u ∈ K) (hu' : u ∈ K') :
    K = K' := by
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hK
  obtain ⟨v', -, rfl⟩ := Finset.mem_image.1 hK'
  obtain ⟨huV, hvu⟩ := mem_compOf.1 hu
  obtain ⟨-, hv'u⟩ := mem_compOf.1 hu'
  rw [(compOf_eq_iff huV).2 hvu, (compOf_eq_iff huV).2 hv'u]
theorem exists_mem_compsOf {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v : ℂ} (hv : v ∈ V) :
    ∃ K ∈ compsOf V E, v ∈ K :=
  ⟨compOf V E v, Finset.mem_image_of_mem _ hv, self_mem_compOf hv⟩
theorem mem_compOf_of_edge {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v x y : ℂ}
    (hx : x ∈ compOf V E v) (he : s(x, y) ∈ E) (hy : y ∈ V) : y ∈ compOf V E v :=
  mem_compOf.2 ⟨hy, (mem_compOf.1 hx).2.tail he⟩
theorem compOf_empty {V : Finset ℂ} {v : ℂ} (hv : v ∈ V) : compOf V ∅ v = {v} := by
  ext w
  rw [mem_compOf, Finset.mem_singleton,
    Relation.reflTransGen_iff_eq (fun b h => Finset.notMem_empty _ h)]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨hv, rfl⟩
theorem numComps_empty (V : Finset ℂ) : numComps V ∅ = V.card := by
  unfold numComps compsOf
  refine Finset.card_image_of_injOn fun v hv w hw h => ?_
  have h' : ({v} : Finset ℂ) = {w} := (compOf_empty hv).symm.trans (h.trans (compOf_empty hw))
  exact Finset.singleton_injective h'
noncomputable def coarsen (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (K : Finset ℂ) : Finset ℂ :=
  V.filter (fun w => ∃ x ∈ K, Relation.ReflTransGen (fun x y => s(x, y) ∈ E) x w)
theorem coarsen_compOf {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (h : E' ⊆ E) {v : ℂ} (hv : v ∈ V) :
    coarsen V E (compOf V E' v) = compOf V E v := by
  ext w
  unfold coarsen
  rw [Finset.mem_filter, mem_compOf]
  constructor
  · rintro ⟨hw, x, hx, hxw⟩
    have hvx := (mem_compOf.1 hx).2
    exact ⟨hw, (Relation.ReflTransGen.mono (fun a b hab => h hab) _ _ hvx).trans hxw⟩
  · rintro ⟨hw, hvw⟩
    exact ⟨hw, v, self_mem_compOf hv, hvw⟩
theorem compsOf_eq_image_coarsen {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (h : E' ⊆ E) :
    compsOf V E = (compsOf V E').image (coarsen V E) := by
  unfold compsOf
  rw [Finset.image_image]
  exact Finset.image_congr fun v hv => (coarsen_compOf h (Finset.mem_coe.1 hv)).symm
theorem numComps_le_of_subset {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (h : E' ⊆ E) :
    numComps V E ≤ numComps V E' := by
  unfold numComps
  rw [compsOf_eq_image_coarsen h]
  exact Finset.card_image_le
theorem numComps_add_one_le_erase {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {a b : ℂ} (ha : a ∈ V)
    (hb : b ∈ V) (he : s(a, b) ∈ E)
    (hr : ¬ Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) a b) :
    numComps V E + 1 ≤ numComps V (E.erase s(a, b)) := by
  unfold numComps
  have hsub : E.erase s(a, b) ⊆ E := Finset.erase_subset _ _
  rw [compsOf_eq_image_coarsen hsub]
  have hle := Finset.card_image_le (s := compsOf V (E.erase s(a, b))) (f := coarsen V E)
  have hne : ((compsOf V (E.erase s(a, b))).image (coarsen V E)).card ≠
      (compsOf V (E.erase s(a, b))).card := by
    intro hc
    have hinj := Finset.card_image_iff.1 hc
    have hKa : compOf V (E.erase s(a, b)) a ∈ compsOf V (E.erase s(a, b)) :=
      Finset.mem_image_of_mem _ ha
    have hKb : compOf V (E.erase s(a, b)) b ∈ compsOf V (E.erase s(a, b)) :=
      Finset.mem_image_of_mem _ hb
    have hab : compOf V E a = compOf V E b := (compOf_eq_iff hb).2 (Relation.ReflTransGen.single he)
    have := hinj hKa hKb (by rw [coarsen_compOf hsub ha, coarsen_compOf hsub hb, hab])
    exact hr ((compOf_eq_iff hb).1 this)
  omega
theorem card_add_numComps_le_of_forest : ∀ (k : ℕ) {V : Finset ℂ} {E : Finset (Sym2 ℂ)},
    E.card = k → (∀ e ∈ E, ∀ v ∈ e, v ∈ V) → EstablishedExternalResults.IsForestE E →
    E.card + numComps V E ≤ V.card := by
  intro k
  induction k with
  | zero =>
    intro V E hk _ _
    rw [Finset.card_eq_zero.1 hk, numComps_empty, Finset.card_empty, zero_add]
  | succ k ih =>
    intro V E hk hEV hF
    obtain ⟨e, he⟩ : E.Nonempty := Finset.card_pos.1 (by omega)
    induction e using Sym2.ind with
    | _ a b =>
      have hr := hF a b he
      have h1 := ih (E := E.erase s(a, b)) (by rw [Finset.card_erase_of_mem he, hk]; rfl)
        (fun e' he' v hv => hEV e' (Finset.mem_erase.1 he').2 v hv)
        (hF.mono (Finset.erase_subset _ _))
      have h2 := numComps_add_one_le_erase (hEV _ he a (Sym2.mem_mk_left a b))
        (hEV _ he b (Sym2.mem_mk_right a b)) he hr
      rw [Finset.card_erase_of_mem he] at h1
      omega
theorem numComps_erase_of_reach {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {a b : ℂ}
    (hr : Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) a b) :
    numComps V (E.erase s(a, b)) = numComps V E := by
  have hstep : ∀ x y, s(x, y) ∈ E →
      Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) x y := by
    intro x y hxy
    by_cases h : s(x, y) = s(a, b)
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr
      · exact EstablishedExternalResults.reach_symm hr
    · exact Relation.ReflTransGen.single (Finset.mem_erase.2 ⟨h, hxy⟩)
  have hlift : ∀ v w, Relation.ReflTransGen (fun x y => s(x, y) ∈ E) v w →
      Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) v w := by
    intro v w h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hyz ih => exact ih.trans (hstep _ _ hyz)
  have hcomp : compOf V (E.erase s(a, b)) = compOf V E := by
    funext v
    ext w
    rw [mem_compOf, mem_compOf]
    constructor
    · rintro ⟨hw, h⟩
      exact ⟨hw, Relation.ReflTransGen.mono (fun x y hxy => Finset.mem_of_mem_erase hxy) _ _ h⟩
    · rintro ⟨hw, h⟩
      exact ⟨hw, hlift v w h⟩
  unfold numComps compsOf
  rw [hcomp]
theorem numComps_erase_leaf {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v w : ℂ}
    (hV : ∀ e ∈ E, ∀ x ∈ e, x ∈ V) (hvw : v ≠ w) (he : s(v, w) ∈ E)
    (hleaf : ∀ e ∈ E, v ∈ e → e = s(v, w)) :
    numComps (V.erase v) (E.erase s(v, w)) = numComps V E := by
  have hw : w ∈ V := hV _ he w (Sym2.mem_mk_right v w)
  have hwV' : w ∈ V.erase v := Finset.mem_erase.2 ⟨hvw.symm, hw⟩
  have hkey : ∀ u, u ≠ v → ∀ x, Relation.ReflTransGen (fun x y => s(x, y) ∈ E) u x →
      (x ≠ v → Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(v, w)) u x) ∧
      (x = v → Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(v, w)) u w) := by
    intro u hu x h
    induction h with
    | refl => exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => absurd h hu⟩
    | @tail b c _ hbc ih =>
      constructor
      · intro hc
        by_cases hb : b = v
        · rw [hb] at hbc
          rcases Sym2.eq_iff.1 (hleaf _ hbc (Sym2.mem_mk_left v c)) with ⟨-, h1⟩ | ⟨h1, -⟩
          · rw [h1]
            exact ih.2 hb
          · exact absurd h1 hvw
        · have hne : s(b, c) ≠ s(v, w) := by
            intro h
            have hvm : v ∈ s(b, c) := by rw [h]; exact Sym2.mem_mk_left v w
            rcases Sym2.mem_iff.1 hvm with h' | h'
            · exact hb h'.symm
            · exact hc h'.symm
          exact (ih.1 hb).tail (Finset.mem_erase.2 ⟨hne, hbc⟩)
      · intro hc
        rw [hc] at hbc
        rcases Sym2.eq_iff.1 (hleaf _ hbc (Sym2.mem_mk_right b v)) with ⟨-, h1⟩ | ⟨h1, -⟩
        · exact absurd h1 hvw
        · have hbv : b ≠ v := by rw [h1]; exact hvw.symm
          have h2 := ih.1 hbv
          rw [h1] at h2
          exact h2
  have hcomp : ∀ u ∈ V.erase v, compOf (V.erase v) (E.erase s(v, w)) u = (compOf V E u).erase v := by
    intro u hu
    have hu' := Finset.mem_erase.1 hu
    ext x
    rw [mem_compOf, Finset.mem_erase, Finset.mem_erase, mem_compOf]
    constructor
    · rintro ⟨⟨hxv, hxV⟩, h⟩
      exact ⟨hxv, hxV, Relation.ReflTransGen.mono (fun a b hab => Finset.mem_of_mem_erase hab) _ _ h⟩
    · rintro ⟨hxv, hxV, h⟩
      exact ⟨⟨hxv, hxV⟩, (hkey u hu'.1 x h).1 hxv⟩
  have hvw_comp : compOf V E v = compOf V E w :=
    (compOf_eq_iff hw).2 (Relation.ReflTransGen.single he)
  have himg : compsOf V E = (V.erase v).image (compOf V E) := by
    unfold compsOf
    ext K
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      by_cases huv : u = v
      · exact ⟨w, hwV', by rw [huv, hvw_comp]⟩
      · exact ⟨u, Finset.mem_erase.2 ⟨huv, hu⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, Finset.mem_of_mem_erase hu, rfl⟩
  have himg2 : (V.erase v).image (compOf (V.erase v) (E.erase s(v, w))) =
      ((V.erase v).image (compOf V E)).image (fun K => K.erase v) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun u hu => hcomp u hu
  unfold numComps
  rw [himg]
  unfold compsOf
  rw [himg2]
  apply Finset.card_image_of_injOn
  rintro K1 hK1 K2 hK2 h12
  rw [Finset.mem_coe, Finset.mem_image] at hK1 hK2
  obtain ⟨u1, hu1, rfl⟩ := hK1
  obtain ⟨u2, hu2, rfl⟩ := hK2
  have hu1' := Finset.mem_erase.1 hu1
  have hu2' := Finset.mem_erase.1 hu2
  have h1 : u1 ∈ (compOf V E u1).erase v := Finset.mem_erase.2 ⟨hu1'.1, self_mem_compOf hu1'.2⟩
  have h12' : (compOf V E u1).erase v = (compOf V E u2).erase v := h12
  rw [h12'] at h1
  exact compsOf_eq_of_mem (Finset.mem_image_of_mem _ hu1'.2) (Finset.mem_image_of_mem _ hu2'.2)
    (self_mem_compOf hu1'.2) (Finset.mem_of_mem_erase h1)
theorem ncard_faces_erase_cycle {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ} (hab : s(a, b) ∈ E)
    (hr : Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) a b) :
    (EstablishedExternalResults.faces V E).ncard =
      (EstablishedExternalResults.faces V (E.erase s(a, b))).ncard + 1 := by
  have hEeq : E = insert s(a, b) (E.erase s(a, b)) := (Finset.insert_erase hab).symm
  have hP' : EstablishedExternalResults.IsPlaneGraph V (insert s(a, b) (E.erase s(a, b))) := by
    rw [← hEeq]
    exact hP
  have h := EstablishedExternalResults.encard_faces_insert_cycle hP' (Finset.notMem_erase _ _)
    (EstablishedExternalResults.reach_symm hr) (hP.mem_V _ hab a (Sym2.mem_mk_left _ _))
  rw [← hEeq] at h
  have hP0 : EstablishedExternalResults.IsPlaneGraph V (E.erase s(a, b)) :=
    hP.mono subset_rfl (Finset.erase_subset _ _) (fun e he => hP.mem_V e (Finset.mem_erase.1 he).2)
  rw [← (EstablishedExternalResults.faces_finite hP).cast_ncard_eq,
    ← (EstablishedExternalResults.faces_finite hP0).cast_ncard_eq] at h
  exact_mod_cast h
theorem euler_ineq_comps : ∀ (k : ℕ) {V : Finset ℂ} {E : Finset (Sym2 ℂ)}, E.card = k →
    EstablishedExternalResults.IsPlaneGraph V E →
    E.card + 1 + numComps V E ≤ (EstablishedExternalResults.faces V E).ncard + V.card := by
  intro k
  induction k with
  | zero =>
    intro V E hk hP
    obtain rfl := Finset.card_eq_zero.1 hk
    have h := EstablishedExternalResults.encard_faces_empty (V := V)
    rw [← (EstablishedExternalResults.faces_finite hP).cast_ncard_eq] at h
    have h1 : (EstablishedExternalResults.faces V ∅).ncard = 1 := by exact_mod_cast h
    rw [numComps_empty, h1, Finset.card_empty]
  | succ k ih =>
    intro V E hk hP
    by_cases hcyc : ∃ a b, s(a, b) ∈ E ∧
        Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) a b
    · obtain ⟨a, b, hab, hr⟩ := hcyc
      have hP0 : EstablishedExternalResults.IsPlaneGraph V (E.erase s(a, b)) :=
        hP.mono subset_rfl (Finset.erase_subset _ _)
          (fun e he => hP.mem_V e (Finset.mem_erase.1 he).2)
      have ih0 := ih (by rw [Finset.card_erase_of_mem hab, hk]; rfl) hP0
      have hF := ncard_faces_erase_cycle hP hab hr
      have hc := numComps_le_of_subset (V := V) (Finset.erase_subset s(a, b) E)
      have hcard := Finset.card_erase_add_one hab
      omega
    · push Not at hcyc
      have hF : EstablishedExternalResults.IsForestE E := fun a b hab => hcyc a b hab
      have h1 : (EstablishedExternalResults.faces V E).ncard = 1 := by
        have h := EstablishedExternalResults.encard_faces_forest _ rfl hP hF
        rw [← (EstablishedExternalResults.faces_finite hP).cast_ncard_eq] at h
        exact_mod_cast h
      have h2 := card_add_numComps_le_of_forest _ rfl hP.mem_V hF
      omega
theorem euler_ineq_of_numComps_eq_one {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) (hc : numComps V E = 1) :
    E.card + 2 ≤ (EstablishedExternalResults.faces V E).ncard + V.card := by
  have h := euler_ineq_comps _ rfl hP
  omega
theorem numComps_eq_one_of_connected {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hC : EstablishedExternalResults.GraphConnected V E) : numComps V E = 1 := by
  obtain ⟨⟨v, hv⟩, hall⟩ := hC
  unfold numComps
  rw [Finset.card_eq_one]
  refine ⟨compOf V E v, ?_⟩
  ext K
  rw [Finset.mem_singleton]
  constructor
  · intro hK
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (show K ∈ V.image (compOf V E) from hK)
    exact ((compOf_eq_iff hv).2 (hall w hw v hv))
  · rintro rfl
    exact Finset.mem_image_of_mem _ hv
theorem four_le_sideLen_of_ne (X : Finset ℂ) (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (htri : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y = 1 → dist y z = 1 → dist z x ≠ 1)
    {f0 f : Set ℂ}
    (hf0 : f0 ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X))
    (hf : f ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X))
    (hne : f ≠ f0) : 4 ≤ sideLen X (EstablishedExternalResults.unitPairs X) f :=
  (four_le_bdryEdges_of_ne X hX htri hf0 hf hne).trans
    (card_bdryEdges_le_sideLen (EstablishedExternalResults.isPlaneGraph_unitPairs hX) hf)
theorem plane_unit_count_sides (X : Finset ℂ) (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (htri : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y = 1 → dist y z = 1 → dist z x ≠ 1)
    (f0 : Set ℂ)
    (hf0 : f0 ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X))
    (Fs : Finset (Set ℂ))
    (hFs : ∀ f ∈ Fs,
      f ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X) ∧ f ≠ f0) :
    2 * ((EstablishedExternalResults.unitPairs X).card : ℤ) +
        4 * (numComps X (EstablishedExternalResults.unitPairs X) : ℤ) +
        (sideLen X (EstablishedExternalResults.unitPairs X) f0 : ℤ) +
        ∑ f ∈ Fs, ((sideLen X (EstablishedExternalResults.unitPairs X) f : ℤ) - 4) ≤
      4 * (X.card : ℤ) := by
  have hP := EstablishedExternalResults.isPlaneGraph_unitPairs hX
  have hfin := EstablishedExternalResults.faces_finite hP
  have heul := euler_ineq_comps _ rfl hP
  rw [Set.ncard_eq_toFinset_card _ hfin] at heul
  have hsum := sum_sideLen_le X (EstablishedExternalResults.unitPairs X) hfin.toFinset
  have hf0F : f0 ∈ hfin.toFinset := hfin.mem_toFinset.2 hf0
  have hFsub : Fs ⊆ hfin.toFinset.erase f0 := by
    intro f hf
    exact Finset.mem_erase.2 ⟨(hFs f hf).2, hfin.mem_toFinset.2 (hFs f hf).1⟩
  have hsplit1 := Finset.add_sum_erase hfin.toFinset
    (sideLen X (EstablishedExternalResults.unitPairs X)) hf0F
  have hsplit2 := Finset.sum_sdiff hFsub (f := sideLen X (EstablishedExternalResults.unitPairs X))
  have hR4 : 4 * (hfin.toFinset.erase f0 \ Fs).card ≤
      ∑ f ∈ hfin.toFinset.erase f0 \ Fs, sideLen X (EstablishedExternalResults.unitPairs X) f := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun f hf => ?_
    have hf' := Finset.mem_sdiff.1 hf
    have hf'' := Finset.mem_erase.1 hf'.1
    exact four_le_sideLen_of_ne X hX htri hf0 (hfin.mem_toFinset.1 hf''.2) hf''.1
  have hRc : (hfin.toFinset.erase f0 \ Fs).card + Fs.card = (hfin.toFinset.erase f0).card :=
    Finset.card_sdiff_add_card_eq_card hFsub
  have hEc : (hfin.toFinset.erase f0).card + 1 = hfin.toFinset.card :=
    Finset.card_erase_add_one hf0F
  have hsumZ : ∑ f ∈ Fs, ((sideLen X (EstablishedExternalResults.unitPairs X) f : ℤ) - 4) =
      ((∑ f ∈ Fs, sideLen X (EstablishedExternalResults.unitPairs X) f : ℕ) : ℤ) -
        4 * (Fs.card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
    ring
  rw [hsumZ]
  omega
noncomputable def unitComp (S : Finset R2d) (p : R2d) : Finset R2d :=
  S.filter (fun q => Relation.ReflTransGen (fun x y => s(x, y) ∈ Erdos99.cUnitEdges S)
    (Erdos99.toC p) (Erdos99.toC q))
noncomputable def unitComps (S : Finset R2d) : Finset (Finset R2d) := S.image (unitComp S)
noncomputable def numUnitComps (S : Finset R2d) : ℕ :=
  numComps (Erdos99.cVerts S) (Erdos99.cUnitEdges S)
theorem reach_toC_iff (S : Finset R2d) (p q : R2d) :
    Relation.ReflTransGen (fun x y => s(x, y) ∈ Erdos99.cUnitEdges S)
        (Erdos99.toC p) (Erdos99.toC q) ↔
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) p q := by
  constructor
  · intro h
    suffices H : ∀ w, Relation.ReflTransGen (fun x y => s(x, y) ∈ Erdos99.cUnitEdges S)
        (Erdos99.toC p) w →
        Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) p (Erdos99.toC.symm w) by
      have := H _ h
      rwa [LinearIsometryEquiv.symm_apply_apply] at this
    intro w hw
    induction hw with
    | refl => rw [LinearIsometryEquiv.symm_apply_apply]
    | @tail b c _ hbc ih =>
      refine ih.tail ((mk_mem_cUnitEdges S _ _).1 ?_)
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
      exact hbc
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih => exact ih.tail ((mk_mem_cUnitEdges S b c).2 hbc)
theorem mem_unitComp {S : Finset R2d} {p q : R2d} :
    q ∈ unitComp S p ↔ q ∈ S ∧ Relation.ReflTransGen (fun x y => s(x, y) ∈ Erdos99.cUnitEdges S)
      (Erdos99.toC p) (Erdos99.toC q) := by
  unfold unitComp
  rw [Finset.mem_filter]
theorem mem_unitComp_iff {S : Finset R2d} {p q : R2d} :
    q ∈ unitComp S p ↔ q ∈ S ∧ Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) p q := by
  rw [mem_unitComp, reach_toC_iff]
theorem unitComp_subset {S : Finset R2d} {p : R2d} : unitComp S p ⊆ S := Finset.filter_subset _ _
theorem self_mem_unitComp {S : Finset R2d} {p : R2d} (hp : p ∈ S) : p ∈ unitComp S p :=
  mem_unitComp.2 ⟨hp, Relation.ReflTransGen.refl⟩
theorem unitComp_eq_of_mem {S : Finset R2d} {p q : R2d} (hq : q ∈ unitComp S p) :
    unitComp S q = unitComp S p := by
  obtain ⟨-, hpq⟩ := mem_unitComp.1 hq
  ext u
  rw [mem_unitComp, mem_unitComp]
  constructor
  · rintro ⟨hu, hqu⟩
    exact ⟨hu, hpq.trans hqu⟩
  · rintro ⟨hu, hpu⟩
    exact ⟨hu, (EstablishedExternalResults.reach_symm hpq).trans hpu⟩
theorem mem_unitComp_of_dist {S : Finset R2d} {p x y : R2d} (hx : x ∈ unitComp S p) (hy : y ∈ S)
    (hxy : dist x y = 1) : y ∈ unitComp S p := by
  obtain ⟨hxS, hpx⟩ := mem_unitComp.1 hx
  exact mem_unitComp.2 ⟨hy, hpx.tail ((mk_mem_cUnitEdges S x y).2 ⟨hxS, hy, hxy⟩)⟩
theorem unitComp_eq_of_mem_both {S : Finset R2d} {p p' u : R2d} (hu : u ∈ unitComp S p)
    (hu' : u ∈ unitComp S p') : unitComp S p = unitComp S p' :=
  (unitComp_eq_of_mem hu).symm.trans (unitComp_eq_of_mem hu')
theorem compOf_toC (S : Finset R2d) (p : R2d) :
    compOf (Erdos99.cVerts S) (Erdos99.cUnitEdges S) (Erdos99.toC p) =
      (unitComp S p).image Erdos99.toC := by
  ext w
  rw [mem_compOf, Finset.mem_image]
  constructor
  · rintro ⟨hw, hpw⟩
    refine ⟨Erdos99.toC.symm w, mem_unitComp.2 ⟨Erdos99.mem_cVerts.1 hw, ?_⟩,
      LinearIsometryEquiv.apply_symm_apply _ _⟩
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hpw
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hqS, hpq⟩ := mem_unitComp.1 hq
    exact ⟨Finset.mem_image_of_mem _ hqS, hpq⟩
theorem card_unitComps (S : Finset R2d) : (unitComps S).card = numUnitComps S := by
  unfold numUnitComps numComps compsOf unitComps Erdos99.cVerts
  rw [Finset.image_image]
  have h : (compOf (S.image Erdos99.toC) (Erdos99.cUnitEdges S)) ∘ Erdos99.toC =
      (fun K => K.image Erdos99.toC) ∘ unitComp S := by
    funext p
    exact compOf_toC S p
  rw [h, ← Finset.image_image, Finset.card_image_of_injective _
    (Finset.image_injective Erdos99.toC.injective)]
theorem numUnitComps_pos {S : Finset R2d} (hne : S.Nonempty) : 0 < numUnitComps S := by
  rw [← card_unitComps]
  exact Finset.card_pos.2 (hne.image _)
theorem biUnion_unitComps (S : Finset R2d) : (unitComps S).biUnion id = S := by
  ext q
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨K, hK, hqK⟩
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hK
    exact unitComp_subset hqK
  · intro hq
    exact ⟨unitComp S q, Finset.mem_image_of_mem _ hq, self_mem_unitComp hq⟩
theorem unitComps_pairwiseDisjoint (S : Finset R2d) :
    (unitComps S : Set (Finset R2d)).PairwiseDisjoint id := by
  intro K hK K' hK' hne
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK)
  obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK')
  show Disjoint (unitComp S p) (unitComp S p')
  rw [Finset.disjoint_left]
  intro u hu hu'
  exact hne (unitComp_eq_of_mem_both hu hu')
theorem edgesWithin_pairwiseDisjoint (A S : Finset R2d) :
    (unitComps S : Set (Finset R2d)).PairwiseDisjoint (fun K => edgesWithin A K) := by
  intro K hK K' hK' hne
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK)
  obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK')
  show Disjoint (edgesWithin A (unitComp S p)) (edgesWithin A (unitComp S p'))
  rw [Finset.disjoint_left]
  intro e he he'
  induction e using Sym2.ind with
  | _ x y =>
    rw [mk_mem_edgesWithin] at he he'
    exact hne (unitComp_eq_of_mem_both he.2.1 he'.2.1)
theorem edgesLeaving_pairwiseDisjoint (A S : Finset R2d) :
    (unitComps S : Set (Finset R2d)).PairwiseDisjoint (fun K => edgesLeaving A K) := by
  intro K hK K' hK' hne
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK)
  obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK')
  show Disjoint (edgesLeaving A (unitComp S p)) (edgesLeaving A (unitComp S p'))
  rw [Finset.disjoint_left]
  intro e he he'
  induction e using Sym2.ind with
  | _ x y =>
    rw [mk_mem_edgesLeaving] at he he'
    obtain ⟨⟨-, -, hxy⟩, h1⟩ := he
    obtain ⟨-, h2⟩ := he'
    have hyx : dist y x = 1 := by rw [dist_comm]; exact hxy
    rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases h2 with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · exact hne (unitComp_eq_of_mem_both hx hx')
    · exact hy (mem_unitComp_of_dist hx (unitComp_subset hy') hxy)
    · exact hx (mem_unitComp_of_dist hy (unitComp_subset hx') hyx)
    · exact hne (unitComp_eq_of_mem_both hy hy')
theorem biUnion_edgesWithin_subset (A S : Finset R2d) :
    (unitComps S).biUnion (fun K => edgesWithin A K) ⊆ edgesWithin A S := by
  refine Finset.biUnion_subset.2 fun K hK => ?_
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hK
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    rw [mk_mem_edgesWithin] at he ⊢
    exact ⟨he.1, unitComp_subset he.2.1, unitComp_subset he.2.2⟩
theorem biUnion_edgesLeaving_subset (A S : Finset R2d) :
    (unitComps S).biUnion (fun K => edgesLeaving A K) ⊆ edgesLeaving A S := by
  refine Finset.biUnion_subset.2 fun K hK => ?_
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hK
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    rw [mk_mem_edgesLeaving] at he ⊢
    obtain ⟨hu, h1⟩ := he
    refine ⟨hu, ?_⟩
    have hyx : dist y x = 1 := by rw [dist_comm]; exact hu.2.2
    rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨unitComp_subset hx, fun hyS => hy (mem_unitComp_of_dist hx hyS hu.2.2)⟩
    · exact Or.inr ⟨fun hxS => hx (mem_unitComp_of_dist hy hxS hyx), unitComp_subset hy⟩
theorem IsPinned.comps_count {A : Finset R2d} (hA : IsPinned A) (S : Finset R2d)
    (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    2 * S.card + numUnitComps S ≤ (edgesWithin A S).card + (edgesLeaving A S).card := by
  have hK : ∀ K ∈ unitComps S,
      2 * K.card + 1 ≤ (edgesWithin A K).card + (edgesLeaving A K).card := by
    intro K hK
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hK
    exact sub_patch_count_of_isPinned hA _ ⟨p, self_mem_unitComp hp⟩
      (unitComp_subset.trans hSC) (fun q hq => hST q (unitComp_subset hq))
  have hsum := Finset.sum_le_sum hK
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    smul_eq_mul, mul_one] at hsum
  have hS : ∑ K ∈ unitComps S, K.card = S.card := by
    have h := Finset.card_biUnion (unitComps_pairwiseDisjoint S)
    rw [biUnion_unitComps] at h
    exact h.symm
  have hW : ∑ K ∈ unitComps S, (edgesWithin A K).card ≤ (edgesWithin A S).card := by
    rw [← Finset.card_biUnion (edgesWithin_pairwiseDisjoint A S)]
    exact Finset.card_le_card (biUnion_edgesWithin_subset A S)
  have hL : ∑ K ∈ unitComps S, (edgesLeaving A K).card ≤ (edgesLeaving A S).card := by
    rw [← Finset.card_biUnion (edgesLeaving_pairwiseDisjoint A S)]
    exact Finset.card_le_card (biUnion_edgesLeaving_subset A S)
  rw [← card_unitComps]
  omega
noncomputable def unitSideLen (S : Finset R2d) (f : Set ℂ) : ℕ :=
  sideLen (Erdos99.cVerts S) (Erdos99.cUnitEdges S) f
theorem IsPinned.cut_ineq_sides {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (Fs : Finset (Set ℂ))
    (hFs : ∀ f ∈ Fs, f ∈ unitFaces S ∧ f ≠ f0) :
    6 * (numUnitComps S : ℤ) + (unitSideLen S f0 : ℤ) + ∑ f ∈ Fs, ((unitSideLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) := by
  have hSA : S ⊆ A := fun p hp => core_subset A (hSC hp)
  have hM := hA.comps_count S hSC hST
  have h := plane_unit_count_sides (Erdos99.cVerts S)
    (Erdos99.cVerts_sep (isSeparated_of_subset hsep hSA))
    (Erdos99.cVerts_tri (not_hasUnitTriangle_of_subset htf hSA)) f0 hf0 Fs hFs
  have hE : ((EstablishedExternalResults.unitPairs (Erdos99.cVerts S)).card : ℤ) =
      (edgesWithin A S).card := by
    exact_mod_cast card_cUnitEdges_eq_edgesWithin A S hSA
  have hV : ((Erdos99.cVerts S).card : ℤ) = S.card := by exact_mod_cast cVerts_card S
  rw [hE, hV] at h
  have h' : 2 * ((edgesWithin A S).card : ℤ) + 4 * (numUnitComps S : ℤ) + (unitSideLen S f0 : ℤ) +
      ∑ f ∈ Fs, ((unitSideLen S f : ℤ) - 4) ≤ 4 * (S.card : ℤ) := h
  have hM' : 2 * (S.card : ℤ) + numUnitComps S ≤ (edgesWithin A S).card + (edgesLeaving A S).card := by
    exact_mod_cast hM
  linarith
theorem four_le_unitSideLen {A S : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hSA : S ⊆ A) {f0 f : Set ℂ} (hf0 : f0 ∈ unitFaces S)
    (hf : f ∈ unitFaces S) (hne : f ≠ f0) : 4 ≤ unitSideLen S f :=
  four_le_sideLen_of_ne _ (Erdos99.cVerts_sep (isSeparated_of_subset hsep hSA))
    (Erdos99.cVerts_tri (not_hasUnitTriangle_of_subset htf hSA)) hf0 hf hne
theorem IsPinned.cut_ineq_outer_sides {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (hf0b : ¬ Bornology.IsBounded f0)
    (Fs : Finset (Set ℂ)) (hFs : ∀ f, f ∈ Fs ↔ f ∈ unitFaces S ∧ Bornology.IsBounded f) :
    6 * (numUnitComps S : ℤ) + (unitSideLen S f0 : ℤ) + ∑ f ∈ Fs, ((unitSideLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) := by
  refine hA.cut_ineq_sides hsep htf S hSC hST f0 hf0 Fs (fun f hf => ?_)
  have h := (hFs f).1 hf
  refine ⟨h.1, fun hff => hf0b ?_⟩
  rw [← hff]
  exact h.2
theorem IsPinned.cut_ineq_registry {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (hf0b : ¬ Bornology.IsBounded f0)
    (Fs : Finset (Set ℂ)) (hFs : ∀ f, f ∈ Fs ↔ f ∈ unitFaces S ∧ Bornology.IsBounded f) :
    4 * (numUnitComps S : ℤ) + 2 + (unitSideLen S f0 : ℤ) + ∑ f ∈ Fs, ((unitSideLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) := by
  have h := hA.cut_ineq_outer_sides hsep htf S hSC hST f0 hf0 hf0b Fs hFs
  have hc : (1 : ℤ) ≤ numUnitComps S := by exact_mod_cast numUnitComps_pos hne
  linarith
noncomputable def sideLenIn (A S : Finset R2d) (F : Set ℂ) : ℕ :=
  ∑ e ∈ (Erdos99.cUnitEdges (core A)).filter (fun e => ∀ z ∈ e, Erdos99.toC.symm z ∈ S),
    edgeSides (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) e F
theorem filter_cUnitEdges_core {A S : Finset R2d} (hSC : S ⊆ core A) :
    (Erdos99.cUnitEdges (core A)).filter (fun e => ∀ z ∈ e, Erdos99.toC.symm z ∈ S) =
      Erdos99.cUnitEdges S := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [Finset.mem_filter]
    unfold Erdos99.cUnitEdges
    rw [EstablishedExternalResults.mem_unitPairs, EstablishedExternalResults.mem_unitPairs,
      Erdos99.mem_cVerts, Erdos99.mem_cVerts, Erdos99.mem_cVerts, Erdos99.mem_cVerts]
    constructor
    · rintro ⟨⟨-, -, h⟩, hS⟩
      exact ⟨hS a (Sym2.mem_mk_left a b), hS b (Sym2.mem_mk_right a b), h⟩
    · rintro ⟨ha, hb, h⟩
      refine ⟨⟨hSC ha, hSC hb, h⟩, fun z hz => ?_⟩
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact ha
      · exact hb
theorem sideLenIn_eq {A S : Finset R2d} (hSC : S ⊆ core A) (F : Set ℂ) :
    sideLenIn A S F = ∑ e ∈ Erdos99.cUnitEdges S,
      edgeSides (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) e F := by
  unfold sideLenIn
  rw [filter_cUnitEdges_core hSC]
theorem sideLenIn_mono (A : Finset R2d) {S S' : Finset R2d} (h : S ⊆ S') (F : Set ℂ) :
    sideLenIn A S F ≤ sideLenIn A S' F := by
  unfold sideLenIn
  refine Finset.sum_le_sum_of_subset fun e he => ?_
  rw [Finset.mem_filter] at he ⊢
  exact ⟨he.1, fun z hz => h (he.2 z hz)⟩
theorem sideLenIn_core (A : Finset R2d) (F : Set ℂ) :
    sideLenIn A (core A) F = sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) F := by
  rw [sideLenIn_eq (subset_refl _)]
  rfl
theorem sum_sideLenIn_le {A S : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSC : S ⊆ core A) (𝓕 Φs : Finset (Set ℂ)) (hΦs : ∀ Φ ∈ Φs, Φ ∈ unitFaces S)
    (hcov : ∀ F ∈ 𝓕, ∃ Φ ∈ Φs, F ⊆ Φ) :
    ∑ F ∈ 𝓕, sideLenIn A S F ≤ ∑ Φ ∈ Φs, unitSideLen S Φ := by
  have hCA : core A ⊆ A := core_subset A
  have hP := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep hCA)
  have hPS := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (hSC.trans hCA))
  have hV := cVerts_mono hSC
  have hE := cUnitEdges_mono hSC
  have key : ∀ a b, s(a, b) ∈ Erdos99.cUnitEdges S →
      leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) a b ∈ 𝓕 →
      leftFace (Erdos99.cVerts S) (Erdos99.cUnitEdges S) a b ∈ Φs := by
    intro a b he hF
    obtain ⟨Φ, hΦ, hsub⟩ := hcov _ hF
    rw [leftFace_eq_of_subset hP hPS hV hE he (hΦs Φ hΦ) hsub]
    exact hΦ
  simp only [sideLenIn_eq hSC]
  unfold unitSideLen sideLen
  rw [Finset.sum_comm, Finset.sum_comm (s := Φs)]
  refine Finset.sum_le_sum fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
    rw [sum_edgeSides, sum_edgeSides]
    have h1 := key a b he
    have h2 := key b a (swap_mem_edges he)
    have e1 : (if leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) a b ∈ 𝓕
        then 1 else 0) ≤
        (if leftFace (Erdos99.cVerts S) (Erdos99.cUnitEdges S) a b ∈ Φs then 1 else 0) := by
      split_ifs with hx hy <;> first | omega | exact absurd (h1 hx) hy
    have e2 : (if leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) b a ∈ 𝓕
        then 1 else 0) ≤
        (if leftFace (Erdos99.cVerts S) (Erdos99.cUnitEdges S) b a ∈ Φs then 1 else 0) := by
      split_ifs with hx hy <;> first | omega | exact absurd (h2 hx) hy
    omega
theorem card_superFaces_le {A S : Finset R2d} (𝓕 Φs : Finset (Set ℂ))
    (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) (hΦs : ∀ Φ ∈ Φs, Φ ∈ unitFaces S ∧ ∃ F ∈ 𝓕, F ⊆ Φ) :
    Φs.card ≤ 𝓕.card := by
  let g : Set ℂ → Set ℂ := fun Φ => if h : ∃ F ∈ 𝓕, F ⊆ Φ then h.choose else ∅
  have hg : ∀ Φ ∈ Φs, g Φ ∈ 𝓕 ∧ g Φ ⊆ Φ := by
    intro Φ hΦ
    have h := (hΦs Φ hΦ).2
    simp only [g, dif_pos h]
    exact h.choose_spec
  refine Finset.card_le_card_of_injOn g (fun Φ hΦ => (hg Φ (Finset.mem_coe.1 hΦ)).1) ?_
  intro Φ hΦ Φ' hΦ' heq
  have h1 := hg Φ (Finset.mem_coe.1 hΦ)
  have h2 := hg Φ' (Finset.mem_coe.1 hΦ')
  obtain ⟨y, hy⟩ := face_nonempty (h𝓕 _ h1.1)
  exact face_eq_of_mem (hΦs Φ hΦ).1 (hΦs Φ' hΦ').1 (h1.2 hy) (h2.2 (heq ▸ hy))
theorem IsPinned.cut_ineq_faces {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (𝓕 : Finset (Set ℂ)) (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) :
    6 + ∑ F ∈ 𝓕, (sideLenIn A S F : ℤ) - 4 * (𝓕.card : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) := by
  have hSA : S ⊆ A := fun p hp => core_subset A (hSC hp)
  have hS : Erdos99.IsSeparated S := isSeparated_of_subset hsep hSA
  have hfin := unitFaces_finite S hS
  set Φs := hfin.toFinset.filter (fun Φ => ∃ F ∈ 𝓕, F ⊆ Φ) with hΦsdef
  have hΦs : ∀ Φ ∈ Φs, Φ ∈ unitFaces S ∧ ∃ F ∈ 𝓕, F ⊆ Φ := by
    intro Φ hΦ
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hΦ
    exact hΦ
  have hcov : ∀ F ∈ 𝓕, ∃ Φ ∈ Φs, F ⊆ Φ := by
    intro F hF
    obtain ⟨Φ, hΦ, hFΦ, -⟩ := exists_face_superset A S hSC F (h𝓕 F hF)
    exact ⟨Φ, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hΦ, F, hF, hFΦ⟩, hFΦ⟩
  have hsum := sum_sideLenIn_le hsep hSC 𝓕 Φs (fun Φ hΦ => (hΦs Φ hΦ).1) hcov
  have hcard := card_superFaces_le 𝓕 Φs h𝓕 hΦs
  have hc : (1 : ℤ) ≤ numUnitComps S := by exact_mod_cast numUnitComps_pos hne
  have hsumZ : ∑ Φ ∈ Φs, ((unitSideLen S Φ : ℤ) - 4) =
      ((∑ Φ ∈ Φs, unitSideLen S Φ : ℕ) : ℤ) - 4 * (Φs.card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
    ring
  have hsum' : (∑ F ∈ 𝓕, (sideLenIn A S F : ℤ)) ≤ ((∑ Φ ∈ Φs, unitSideLen S Φ : ℕ) : ℤ) := by
    exact_mod_cast hsum
  have hcard' : (Φs.card : ℤ) ≤ 𝓕.card := by exact_mod_cast hcard
  have hmain : 6 + ∑ Φ ∈ Φs, ((unitSideLen S Φ : ℤ) - 4) ≤ 2 * ((edgesLeaving A S).card : ℤ) := by
    by_cases hout : ∃ f0 ∈ unitFaces S, f0 ∉ Φs
    · obtain ⟨f0, hf0, hf0n⟩ := hout
      have h := hA.cut_ineq_sides hsep htf S hSC hST f0 hf0 Φs
        (fun f hf => ⟨(hΦs f hf).1, fun h => hf0n (h ▸ hf)⟩)
      have h0 : (0 : ℤ) ≤ unitSideLen S f0 := by positivity
      linarith
    · push Not at hout
      obtain ⟨f0, hf0, -⟩ := exists_unbounded_unitFace S hS
      have hf0Φ := hout f0 hf0
      have h := hA.cut_ineq_sides hsep htf S hSC hST f0 hf0 (Φs.erase f0)
        (fun f hf => ⟨(hΦs f (Finset.mem_of_mem_erase hf)).1, Finset.ne_of_mem_erase hf⟩)
      have hsplit := Finset.add_sum_erase Φs (fun Φ => ((unitSideLen S Φ : ℤ) - 4)) hf0Φ
      linarith
  rw [hsumZ] at hmain
  linarith
theorem IsPinned.cut_ineq_one_face_sides {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    6 + (sideLenIn A S F : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) := by
  obtain ⟨Φ, hΦ, hFΦ, -⟩ := exists_face_superset A S hSC F hF
  have hsum := sum_sideLenIn_le hsep hSC {F} {Φ} (fun Φ' hΦ' => (Finset.mem_singleton.1 hΦ') ▸ hΦ)
    (fun F' hF' => ⟨Φ, Finset.mem_singleton_self Φ, (Finset.mem_singleton.1 hF') ▸ hFΦ⟩)
  rw [Finset.sum_singleton, Finset.sum_singleton] at hsum
  have h := hA.cut_ineq_sides hsep htf S hSC hST Φ hΦ ∅ (fun f hf => absurd hf (Finset.notMem_empty f))
  rw [Finset.sum_empty, add_zero] at h
  have hc : (1 : ℤ) ≤ numUnitComps S := by exact_mod_cast numUnitComps_pos hne
  have hsum' : (sideLenIn A S F : ℤ) ≤ unitSideLen S Φ := by exact_mod_cast hsum
  linarith
theorem IsPinned.cut_ineq_one_face_sides_registry {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    sideLenIn A S F + 2 ≤ 2 * (edgesLeaving A S).card := by
  have h := hA.cut_ineq_one_face_sides hsep htf S hne hSC hST F hF
  omega
theorem sideLenIn_eq_faceLenIn_of_convex {A : Finset R2d}
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (S : Finset R2d) {F : Set ℂ}
    (hF : F ∈ coreFaces A) (hc : Convex ℝ F) : sideLenIn A S F = faceLenIn A S F := by
  have hPl := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A))
  unfold sideLenIn faceLenIn
  have hsub : (EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F).filter
        (fun e => ∀ z ∈ e, Erdos99.toC.symm z ∈ S) ⊆
      (Erdos99.cUnitEdges (core A)).filter (fun e => ∀ z ∈ e, Erdos99.toC.symm z ∈ S) := by
    intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨bdryEdges_subset _ F he.1, he.2⟩
  have hzero : ∀ e ∈ (Erdos99.cUnitEdges (core A)).filter (fun e => ∀ z ∈ e, Erdos99.toC.symm z ∈ S),
      e ∉ (EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F).filter
        (fun e => ∀ z ∈ e, Erdos99.toC.symm z ∈ S) →
      edgeSides (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) e F = 0 := by
    intro e he hne
    rw [Finset.mem_filter] at he hne
    have hnb : e ∉ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F :=
      fun h => hne ⟨h, he.2⟩
    have := (one_le_edgeSides_iff hPl he.1 hF).not.2 hnb
    omega
  rw [← Finset.sum_subset hsub hzero, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' := (Finset.mem_filter.1 he).1
  have heE := bdryEdges_subset _ F he'
  have h1 := (one_le_edgeSides_iff hPl heE hF).2 he'
  induction e using Sym2.ind with
  | _ a b =>
    have h2 := edgeSides_le_one_of_convex hPl heE hF hc
    omega
theorem IsFacePolygon.convex {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ} (hP : IsFacePolygon A F P) :
    Convex ℝ F := by
  rw [hP.2.2.1]
  exact (convex_convexHull ℝ _).interior
theorem IsFacePolygon.sideLen_eq {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hF : F ∈ coreFaces A) :
    sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) F = P.card := by
  have hPl := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A))
  rw [sideLen_eq_card_bdryEdges_of_convex hPl hF hP.convex]
  exact hP.card_bdryEdges hF
theorem IsFacePolygon.sideLenIn_eq {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hF : F ∈ coreFaces A) (S : Finset R2d) : sideLenIn A S F = (sidesIn P S).card := by
  rw [sideLenIn_eq_faceLenIn_of_convex hsep S hF hP.convex, faceLenIn_eq_sidesIn hP S]
theorem isPreconnected_norm_gt (r : ℝ) (hr : 0 ≤ r) : IsPreconnected {z : ℂ | r < ‖z‖} := by
  have himg : (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) ''
      (Set.Ioi r ×ˢ Set.univ) = {z : ℂ | r < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      have ht' : r < t := ht
      show r < ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      exact ht'
    · intro hz
      exact ⟨(‖z‖, Complex.arg z), ⟨hz, Set.mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
  rw [← himg]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)
theorem unbounded_face_unique {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {f g : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) (hg : g ∈ EstablishedExternalResults.faces V E)
    (hfb : ¬ Bornology.IsBounded f) (hgb : ¬ Bornology.IsBounded g) : f = g := by
  obtain ⟨r0, hr0⟩ := (Erdos99.isCompact_drawing V E).isBounded.subset_closedBall 0
  set r := max r0 0 with hr
  have hD : ∀ z ∈ EstablishedExternalResults.drawing V E, ‖z‖ ≤ r := by
    intro z hz
    have := hr0 hz
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hU : {z : ℂ | r < ‖z‖} ⊆ (EstablishedExternalResults.drawing V E)ᶜ :=
    fun z hz hzd => absurd (hD z hzd) (not_le.2 hz)
  have hpre := isPreconnected_norm_gt r (le_max_right _ _)
  have hfar : ∀ h : Set ℂ, h ∈ EstablishedExternalResults.faces V E → ¬ Bornology.IsBounded h →
      {z : ℂ | r < ‖z‖} ⊆ h := by
    intro h hh hhb
    obtain ⟨z, hzh, hz⟩ : ∃ z ∈ h, r < ‖z‖ := by
      by_contra hcon
      push Not at hcon
      apply hhb
      refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r)).subset fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hcon z hz
    obtain ⟨x, -, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hh
    rw [connectedComponentIn_eq hzh]
    exact hpre.subset_connectedComponentIn hz hU
  have hz : ((r + 1 : ℝ) : ℂ) ∈ {z : ℂ | r < ‖z‖} := by
    show r < ‖((r + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_right r0 0])]
    linarith
  exact face_eq_of_mem hf hg (hfar f hf hfb hz) (hfar g hg hgb hz)
theorem existsUnique_unbounded_unitFace (S : Finset R2d) (hS : Erdos99.IsSeparated S) :
    ∃! f, f ∈ unitFaces S ∧ ¬ Bornology.IsBounded f := by
  obtain ⟨f0, hf0, hf0b⟩ := exists_unbounded_unitFace S hS
  exact ⟨f0, ⟨hf0, hf0b⟩, fun g hg => unbounded_face_unique hg.1 hf0 hg.2 hf0b⟩
noncomputable def outerFace (S : Finset R2d) : Set ℂ :=
  Classical.epsilon (fun f => f ∈ unitFaces S ∧ ¬ Bornology.IsBounded f)
noncomputable def boundedFaces (S : Finset R2d) : Finset (Set ℂ) :=
  if h : (unitFaces S).Finite then h.toFinset.filter (fun f => Bornology.IsBounded f) else ∅
noncomputable def ellOut (S : Finset R2d) : ℕ := unitSideLen S (outerFace S)
noncomputable def excessB (S : Finset R2d) : ℤ :=
  ∑ f ∈ boundedFaces S, ((unitSideLen S f : ℤ) - 4)
theorem outerFace_spec (S : Finset R2d) (hS : Erdos99.IsSeparated S) :
    outerFace S ∈ unitFaces S ∧ ¬ Bornology.IsBounded (outerFace S) :=
  Classical.epsilon_spec (exists_unbounded_unitFace S hS)
theorem eq_outerFace (S : Finset R2d) (hS : Erdos99.IsSeparated S) {f : Set ℂ}
    (hf : f ∈ unitFaces S) (hfb : ¬ Bornology.IsBounded f) : f = outerFace S :=
  unbounded_face_unique hf (outerFace_spec S hS).1 hfb (outerFace_spec S hS).2
theorem mem_boundedFaces (S : Finset R2d) (hS : Erdos99.IsSeparated S) (f : Set ℂ) :
    f ∈ boundedFaces S ↔ f ∈ unitFaces S ∧ Bornology.IsBounded f := by
  unfold boundedFaces
  rw [dif_pos (unitFaces_finite S hS), Finset.mem_filter, Set.Finite.mem_toFinset]
theorem excessB_nonneg {A S : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hSA : S ⊆ A) : 0 ≤ excessB S := by
  have hS : Erdos99.IsSeparated S := isSeparated_of_subset hsep hSA
  unfold excessB
  refine Finset.sum_nonneg fun f hf => ?_
  have hf' := (mem_boundedFaces S hS f).1 hf
  have h4 := four_le_unitSideLen hsep htf hSA (outerFace_spec S hS).1 hf'.1
    (fun h => (outerFace_spec S hS).2 (h ▸ hf'.2))
  have h4' : (4 : ℤ) ≤ unitSideLen S f := by exact_mod_cast h4
  linarith
theorem IsPinned.cut_ineq_ellOut {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    6 * (numUnitComps S : ℤ) + (ellOut S : ℤ) + excessB S ≤ 2 * ((edgesLeaving A S).card : ℤ) := by
  have hSA : S ⊆ A := fun p hp => core_subset A (hSC hp)
  have hS : Erdos99.IsSeparated S := isSeparated_of_subset hsep hSA
  exact hA.cut_ineq_outer_sides hsep htf S hSC hST (outerFace S) (outerFace_spec S hS).1
    (outerFace_spec S hS).2 (boundedFaces S) (mem_boundedFaces S hS)
theorem IsPinned.cut_ineq_ellOut_registry {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    4 * (numUnitComps S : ℤ) + 2 + (ellOut S : ℤ) + excessB S ≤ 2 * ((edgesLeaving A S).card : ℤ) := by
  have h := hA.cut_ineq_ellOut hsep htf S hSC hST
  have hc : (1 : ℤ) ≤ numUnitComps S := by exact_mod_cast numUnitComps_pos hne
  linarith
theorem IsNormalForm.cut_ineq_sides {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (Fs : Finset (Set ℂ))
    (hFs : ∀ f ∈ Fs, f ∈ unitFaces S ∧ f ≠ f0) :
    6 * (numUnitComps S : ℤ) + (unitSideLen S f0 : ℤ) + ∑ f ∈ Fs, ((unitSideLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq_sides hsep htf S hSC hST f0 hf0 Fs hFs
theorem IsNormalForm.cut_ineq_ellOut {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    6 * (numUnitComps S : ℤ) + (ellOut S : ℤ) + excessB S ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq_ellOut hsep htf S hSC hST
theorem IsNormalForm.cut_ineq_ellOut_registry {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    4 * (numUnitComps S : ℤ) + 2 + (ellOut S : ℤ) + excessB S ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq_ellOut_registry hsep htf S hne hSC hST
theorem IsNormalForm.cut_ineq_faces {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (𝓕 : Finset (Set ℂ)) (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) :
    6 + ∑ F ∈ 𝓕, (sideLenIn A S F : ℤ) - 4 * (𝓕.card : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq_faces hsep htf S hne hSC hST 𝓕 h𝓕
theorem IsNormalForm.cut_ineq_one_face_sides {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    6 + (sideLenIn A S F : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq_one_face_sides hsep htf S hne hSC hST F hF
theorem IsMinimalOptimum.cut_ineq_ellOut {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    (S : Finset R2d) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    6 * (numUnitComps S : ℤ) + (ellOut S : ℤ) + excessB S ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  h.isNormalForm.cut_ineq_ellOut h.isOptimal.sep h.triangleFree S hSC hST
theorem IsMinimalOptimum.cut_ineq_faces {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (𝓕 : Finset (Set ℂ)) (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) :
    6 + ∑ F ∈ 𝓕, (sideLenIn A S F : ℤ) - 4 * (𝓕.card : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  h.isNormalForm.cut_ineq_faces h.isOptimal.sep h.triangleFree S hne hSC hST 𝓕 h𝓕
theorem IsLexMinimalOptimum.cut_ineq_ellOut {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    (S : Finset R2d) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    6 * (numUnitComps S : ℤ) + (ellOut S : ℤ) + excessB S ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  h.isMinimalOptimum.cut_ineq_ellOut S hSC hST
theorem IsLexMinimalOptimum.cut_ineq_faces {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (𝓕 : Finset (Set ℂ)) (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) :
    6 + ∑ F ∈ 𝓕, (sideLenIn A S F : ℤ) - 4 * (𝓕.card : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  h.isMinimalOptimum.cut_ineq_faces S hne hSC hST 𝓕 h𝓕
end Erdos99Lean
end

section -- E99Hoop.Cert.EChunk
namespace E99Hoop.PairCert.Tab
set_option maxRecDepth 10000 in
def mE (P : Par) (z : ℤ) : ℤ := (z + 2 ^ (2 * P.su - P.se - 1)) / 2 ^ (2 * P.su - P.se)
section
variable {P : Par}
set_option maxRecDepth 10000 in
theorem cut_core (hP : P.Good) {N : ℕ} {g : ℕ → ℤ} (h : IsPack P.F (47 * P.c + 1) N (fun t => ((2 ^ (2 * P.su + 1) + 2 ^ (2 * P.su - P.se - 1) : ℕ) : ℤ) + g t))
    (hg : ∀ t < 47 * P.c + 1, 2 * |g t| ≤ 3 * (2 ^ P.su * 2 ^ P.su)) : IsPack (47 * P.F) P.c (cutE P.con N) (fun l => mE P (g (47 * l)) + 2 ^ (P.se + 1)) := by
  have hF := Par.Good.F_pos hP
  have hc := Par.Good.c_pos hP
  have hs := hP.su_lo
  have h1 := hP.su_hi
  have h2 := hP.se_hi
  have pF := Good.pow_F hP
  have q0 : (0 : ℤ) < 2 ^ (2 * P.su - P.se) := by positivity
  have q1 : (0 : ℤ) < 2 ^ (2 * P.su - P.se - 1) := by positivity
  have q2 : 4 * (2 : ℤ) ^ (2 * P.su - P.se - 1) ≤ 2 ^ P.su * 2 ^ P.su := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
    have := hP.se_lo
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have e1 : (2 : ℤ) ^ (2 * P.su + 1) = 2 * (2 ^ P.su * 2 ^ P.su) := by rw [two_mul, pow_succ, pow_add]; ring
  have e2 : (2 : ℤ) ^ (2 * P.su - P.se + (P.se + 2)) = 4 * (2 ^ P.su * 2 ^ P.su) := by
    rw [show 2 * P.su - P.se + (P.se + 2) = P.su + P.su + 2 by omega, pow_add, pow_add]; ring
  have rng : ∀ t < 47 * P.c + 1, 0 ≤ ((2 ^ (2 * P.su + 1) + 2 ^ (2 * P.su - P.se - 1) : ℕ) : ℤ) + g t ∧
      ((2 ^ (2 * P.su + 1) + 2 ^ (2 * P.su - P.se - 1) : ℕ) : ℤ) + g t < 4 * (2 ^ P.su * 2 ^ P.su) := by
    intro t ht
    have b := hg t ht
    obtain ⟨a1, a2⟩ := abs_le.1 (le_refl |g t|)
    have S0 : (0 : ℤ) < 2 ^ P.su * 2 ^ P.su := by positivity
    push_cast; rw [e1]
    constructor <;> linarith
  have S0 : (0 : ℤ) < 2 ^ P.su * 2 ^ P.su := by positivity
  have h5 := IsPack.pick (k := 47) (c := P.c) (s := 2 * P.su - P.se) (m := P.se + 2) hF (by norm_num) h (fun i hi => (rng i hi).1)
    (fun i hi => lt_of_lt_of_le (rng i hi).2 (by linarith)) (by omega) (by omega) (fun i hi => by rw [e2]; exact (rng _ (by omega)).2)
  have e : cutE P.con N = (N >>> (2 * P.su - P.se)) &&& ((2 ^ (P.se + 2) - 1) * rep (47 * P.F) P.c) := rfl
  rw [e]
  refine IsPack.congr h5 fun i _ => ?_
  unfold mE
  rw [← Int.add_mul_ediv_right _ _ q0.ne']
  congr 1
  push_cast
  rw [show (2 : ℤ) ^ (P.se + 1) * 2 ^ (2 * P.su - P.se) = 2 ^ (2 * P.su + 1) by rw [← pow_add]; congr 1; omega]
  ring
set_option maxRecDepth 10000 in
def Nrm (su : ℕ) (x y : ℤ) : Prop := 4 * (x ^ 2 + y ^ 2) ≤ 5 * (2 ^ su * 2 ^ su)
set_option maxRecDepth 10000 in
theorem nrm_one {su : ℕ} (hs : 24 ≤ su) : Nrm su 1 1 := by
  unfold Nrm
  have : (2 : ℤ) ^ 24 ≤ 2 ^ su := pow_le_pow_right₀ (by norm_num) hs
  nlinarith
set_option maxRecDepth 10000 in
theorem nrm_sg1 {su c : ℕ} (hs : 24 ≤ su) {X Y : ℕ → ℤ} (h : ∀ l < c, Nrm su (X l) (Y l)) (t : ℕ) : Nrm su (sg1 c X t) (sg1 c Y t) := by
  unfold sg1; split_ifs with ht
  · exact h t ht
  · exact nrm_one hs
set_option maxRecDepth 10000 in
theorem nrm_add {su : ℕ} {a b c d : ℤ} (h : Nrm su a b) (h' : Nrm su c d) : 2 * |a * c + b * d| ≤ 3 * (2 ^ su * 2 ^ su) := by
  unfold Nrm at h h'
  have p : (0 : ℤ) < 2 ^ su * 2 ^ su := by positivity
  rcases abs_cases (a * c + b * d) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]
  · nlinarith [sq_nonneg (a + c), sq_nonneg (b + d)]
set_option maxRecDepth 10000 in
theorem nrm_swap {su : ℕ} {a b : ℤ} (h : Nrm su a b) : Nrm su b a := by unfold Nrm at h ⊢; linarith
set_option maxRecDepth 10000 in
theorem nrm_neg {su : ℕ} {a b : ℤ} (h : Nrm su a b) : Nrm su a (-b) := by unfold Nrm at h ⊢; rw [neg_sq]; exact h
set_option maxRecDepth 10000 in
def pr (c : ℕ) (U V : ℕ → ℤ) (t : ℕ) : ℤ := if t % 46 ≤ c then U (t % 46) * V (t / 46) else 0
set_option maxRecDepth 10000 in
theorem pr_diag {c i : ℕ} (hc : c ≤ 45) (hi : i < c) (X Y : ℕ → ℤ) : pr c (sg1 c X) (sg1 c Y) (47 * i) = X i * Y i := by
  have e1 : 47 * i % 46 = i := by omega
  have e2 : 47 * i / 46 = i := by omega
  simp only [pr, e1, e2, if_pos hi.le, sg1, if_pos hi]
set_option maxRecDepth 10000 in
theorem pr_pack (hP : P.Good) {x y : ℕ} {U V : ℕ → ℤ} (h1 : IsPack P.F (P.c + 1) x U) (h2 : IsPack (46 * P.F) (P.c + 1) y V) :
    IsPack P.F (47 * P.c + 1) (x * y) (pr P.c U V) := by
  have c45 := hP.c_hi
  have h3 := IsPack.mulc h1 h2 (by omega : P.c < 46)
  norm_num only at h3
  exact h3
set_option maxRecDepth 10000 in
theorem cut_add (hP : P.Good) {x1 x2 y1 y2 : ℕ} {X1 X2 Y1 Y2 : ℕ → ℤ} (h1 : IsPack P.F (P.c + 1) x1 (sg1 P.c X1)) (h2 : IsPack P.F (P.c + 1) x2 (sg1 P.c X2))
    (k1 : IsPack (46 * P.F) (P.c + 1) y1 (sg1 P.c Y1)) (k2 : IsPack (46 * P.F) (P.c + 1) y2 (sg1 P.c Y2)) (nX : ∀ l < P.c, Nrm P.su (X1 l) (X2 l))
    (nY : ∀ l < P.c, Nrm P.su (Y1 l) (Y2 l)) :
    IsPack (47 * P.F) P.c (cutE P.con (Nat.add (Nat.add P.con.kpE (Nat.mul x1 y1)) (Nat.mul x2 y2))) (fun l => mE P (X1 l * Y1 l + X2 l * Y2 l) + 2 ^ (P.se + 1)) := by
  have hF := Par.Good.F_pos hP
  have h := ((const_pack hF (47 * P.c + 1) (2 ^ (2 * P.su + 1) + 2 ^ (2 * P.su - P.se - 1))).add (pr_pack hP h1 k1)).add (pr_pack hP h2 k2)
  have := cut_core hP (N := P.con.kpE + x1 * y1 + x2 * y2) (g := fun t => pr P.c (sg1 P.c X1) (sg1 P.c Y1) t + pr P.c (sg1 P.c X2) (sg1 P.c Y2) t)
    (IsPack.congr h fun t _ => by ring)
    (by
      intro t _
      have b := nrm_add (nrm_sg1 hP.su_lo nX (t % 46)) (nrm_sg1 hP.su_lo nY (t / 46))
      simp only [pr]; split_ifs
      · exact b
      · simp)
  exact IsPack.congr this fun l hl => by simp only [pr_diag hP.c_hi hl]
set_option maxRecDepth 10000 in
theorem cut_sub (hP : P.Good) {x1 x2 y1 y2 : ℕ} {X1 X2 Y1 Y2 : ℕ → ℤ} (h1 : IsPack P.F (P.c + 1) x1 (sg1 P.c X1)) (h2 : IsPack P.F (P.c + 1) x2 (sg1 P.c X2))
    (k1 : IsPack (46 * P.F) (P.c + 1) y1 (sg1 P.c Y1)) (k2 : IsPack (46 * P.F) (P.c + 1) y2 (sg1 P.c Y2)) (nX : ∀ l < P.c, Nrm P.su (X1 l) (X2 l))
    (nY : ∀ l < P.c, Nrm P.su (Y1 l) (Y2 l)) :
    IsPack (47 * P.F) P.c (cutE P.con (Nat.sub (Nat.add P.con.kpE (Nat.mul x1 y1)) (Nat.mul x2 y2))) (fun l => mE P (X1 l * Y1 l - X2 l * Y2 l) + 2 ^ (P.se + 1)) := by
  have hF := Par.Good.F_pos hP
  have bd : ∀ t : ℕ, 2 * |pr P.c (sg1 P.c X1) (sg1 P.c Y1) t - pr P.c (sg1 P.c X2) (sg1 P.c Y2) t| ≤ 3 * (2 ^ P.su * 2 ^ P.su) := by
    intro t
    have b := nrm_add (nrm_sg1 hP.su_lo nX (t % 46)) (nrm_neg (nrm_sg1 hP.su_lo nY (t / 46)))
    rw [mul_neg, ← sub_eq_add_neg] at b
    simp only [pr]; split_ifs
    · exact b
    · simp
  have h := ((const_pack hF (47 * P.c + 1) (2 ^ (2 * P.su + 1) + 2 ^ (2 * P.su - P.se - 1))).add (pr_pack hP h1 k1)).sub (pr_pack hP h2 k2) (by
    intro t _
    have b := bd t
    obtain ⟨a1, -⟩ := abs_le.1 (le_refl |pr P.c (sg1 P.c X1) (sg1 P.c Y1) t - pr P.c (sg1 P.c X2) (sg1 P.c Y2) t|)
    have e1 : (2 : ℤ) ^ (2 * P.su + 1) = 2 * (2 ^ P.su * 2 ^ P.su) := by rw [two_mul, pow_succ, pow_add]; ring
    have q1 : (0 : ℤ) < 2 ^ (2 * P.su - P.se - 1) := by positivity
    have S0 : (0 : ℤ) < 2 ^ P.su * 2 ^ P.su := by positivity
    push_cast; rw [e1]; linarith)
  have := cut_core hP (N := P.con.kpE + x1 * y1 - x2 * y2) (g := fun t => pr P.c (sg1 P.c X1) (sg1 P.c Y1) t - pr P.c (sg1 P.c X2) (sg1 P.c Y2) t)
    (IsPack.congr h fun t _ => by ring) (fun t _ => bd t)
  exact IsPack.congr this fun l hl => by simp only [pr_diag hP.c_hi hl]
set_option maxRecDepth 10000 in
theorem spreadQ_row (hP : P.Good) {y : ℕ} {Y : ℕ → ℤ} (h : Row P y Y) (hY : ∀ l < P.c, Sml P.su (Y l)) : IsPack (46 * P.F) (P.c + 1) (spreadQ P.con y) (sg1 P.c Y) := by
  have c45 := hP.c_hi
  have h2 := Row.spread hP (k := 45) c45 h hY
  norm_num only at h2
  have e : spreadQ P.con y = (y * P.con.r45 &&& P.con.m46) + P.con.topQ := rfl
  rw [e, Par.con_r45, Par.con_m46, Par.con_topQ]
  exact h2
set_option maxRecDepth 10000 in
def eD (P : Par) (w : Wave) (x y : ℤ × ℤ) : ℤ × ℤ := (mE P (x.1 * y.1 - w.sg * (x.2 * y.2)), mE P (x.2 * y.1 + w.sg * (x.1 * y.2)))
set_option maxRecDepth 10000 in
theorem eChunk_row (hP : P.Good) (w : Wave) {xr xi yr yi : ℕ} {X Y : ℕ → ℤ × ℤ} (h1 : Row P xr (fun l => (X l).1)) (h2 : Row P xi (fun l => (X l).2))
    (k1 : Row P yr (fun l => (Y l).1)) (k2 : Row P yi (fun l => (Y l).2)) (sY : ∀ l < P.c, Sml P.su (Y l).1 ∧ Sml P.su (Y l).2)
    (nX : ∀ l < P.c, Nrm P.su (X l).1 (X l).2) (nY : ∀ l < P.c, Nrm P.su (Y l).1 (Y l).2) :
    IsPack (47 * P.F) P.c (eChunk P.con w.up (Nat.add xr P.con.topD) (Nat.add xi P.con.topD) (spreadQ P.con yr) (spreadQ P.con yi)).re (fun l => (eD P w (X l) (Y l)).1 + 2 ^ (P.se + 1)) ∧
      IsPack (47 * P.F) P.c (eChunk P.con w.up (Nat.add xr P.con.topD) (Nat.add xi P.con.topD) (spreadQ P.con yr) (spreadQ P.con yi)).im (fun l => (eD P w (X l) (Y l)).2 + 2 ^ (P.se + 1)) := by
  have a1 := Row.signedD hP h1
  have a2 := Row.signedD hP h2
  have b1 := spreadQ_row hP k1 fun l hl => (sY l hl).1
  have b2 := spreadQ_row hP k2 fun l hl => (sY l hl).2
  have nX' := fun l hl => nrm_swap (nX l hl)
  have nY' := fun l hl => nrm_swap (nY l hl)
  obtain ⟨q, up⟩ := w
  cases up
  · refine ⟨IsPack.congr (cut_add hP a1 a2 b1 b2 nX nY) fun l _ => ?_, IsPack.congr (cut_sub hP a2 a1 b1 b2 nX' nY) fun l _ => ?_⟩
    · simp only [eD, Wave.sg]; norm_num
    · simp only [eD, Wave.sg]; norm_num [sub_eq_add_neg]
  · refine ⟨IsPack.congr (cut_sub hP a1 a2 b1 b2 nX nY) fun l _ => ?_, IsPack.congr (cut_add hP a2 a1 b1 b2 nX' nY) fun l _ => ?_⟩
    · simp only [eD, Wave.sg]; norm_num
    · simp only [eD, Wave.sg]; norm_num
set_option maxRecDepth 10000 in
def wD (P : Par) (x1 x2 : ℕ) (f g : ℕ → ℤ) (j : ℕ) : ℤ := (x1 * f j + x2 * g j + 2 ^ (P.su + 1 - 1)) / 2 ^ (P.su + 1)
set_option maxRecDepth 10000 in
theorem wChunks_eq (P : Par) (sinT cosT x1 x2 : ℕ) : wChunks P.con sinT cosT x1 x2 = (List.range' 0 P.nc).map fun z : ℕ =>
    ((((P.con.kU + (x1 * sinT + x2 * cosT) - (x1 + x2) * 2 ^ P.su * rep P.F P.n) >>> (P.su + 1)) &&& P.con.mU) >>> (P.F * P.c * z)) &&& (2 ^ (P.F * P.c) - 1) := by
  rw [← iota_eq, ← mapL_eq]; rfl
set_option maxRecDepth 10000 in
theorem wChunks_length (P : Par) (sinT cosT x1 x2 : ℕ) : (wChunks P.con sinT cosT x1 x2).length = P.nc := by rw [wChunks_eq]; simp
set_option maxRecDepth 10000 in
theorem wChunks_row (hP : P.Good) {sinT cosT x1 x2 : ℕ} {f g : ℕ → ℤ} (hf : IsPack P.F P.n sinT (fun j => f j + 2 ^ P.su)) (hg : IsPack P.F P.n cosT (fun j => g j + 2 ^ P.su))
    (hb : ∀ j < P.n, |(x1 : ℤ) * f j + x2 * g j| ≤ 3 * (2 ^ P.su * 2 ^ P.su)) {z : ℕ} (hz : z < P.nc) :
    Row P ((wChunks P.con sinT cosT x1 x2).getD z 0) (fun l => wD P x1 x2 f g (P.c * z + l)) := by
  have hF := Par.Good.F_pos hP
  have hs := hP.su_lo
  have h1 := hP.su_hi
  have pF := Good.pow_F hP
  have S1 : (2 : ℤ) ^ 24 ≤ 2 ^ P.su := pow_le_pow_right₀ (by norm_num) hs
  have a := ((const_pack hF P.n (2 ^ (P.su + 1) * 2 ^ (P.su + 1) + 2 ^ P.su)).add ((hf.smul x1).add (hg.smul x2))).sub (const_pack hF P.n ((x1 + x2) * 2 ^ P.su)) (by
    intro j hj
    have := neg_le_of_abs_le (hb j hj)
    push_cast; rw [pow_succ]
    nlinarith)
  have a' : IsPack P.F P.n (P.con.kU + (x1 * sinT + x2 * cosT) - (x1 + x2) * 2 ^ P.su * rep P.F P.n)
      (fun j => 4 * (2 ^ P.su * 2 ^ P.su) + 2 ^ P.su + (x1 * f j + x2 * g j)) := by
    refine IsPack.congr a fun j _ => ?_
    push_cast; rw [pow_succ]; ring
  have rng : ∀ j < P.n, 0 ≤ 4 * (2 ^ P.su * 2 ^ P.su) + 2 ^ P.su + ((x1 : ℤ) * f j + x2 * g j) ∧
      4 * (2 ^ P.su * 2 ^ P.su) + 2 ^ P.su + ((x1 : ℤ) * f j + x2 * g j) < 8 * (2 ^ P.su * 2 ^ P.su) := by
    intro j hj
    obtain ⟨b1, b2⟩ := abs_le.1 (hb j hj)
    constructor <;> nlinarith
  have e8 : (2 : ℤ) ^ (P.su + 1 + (P.su + 2)) = 8 * (2 ^ P.su * 2 ^ P.su) := by rw [pow_add, pow_add, pow_add]; ring
  have b := IsPack.mask (s := P.su + 1) (m := P.su + 2) hF a' (fun j hj => (rng j hj).1) (fun j hj => lt_of_lt_of_le (rng j hj).2 pF) (by omega)
    (fun j hj => by rw [e8]; exact (rng j hj).2)
  have q0 : (0 : ℤ) < 2 ^ (P.su + 1) := by positivity
  have b' : IsPack P.F (P.c * P.nc) (((P.con.kU + (x1 * sinT + x2 * cosT) - (x1 + x2) * 2 ^ P.su * rep P.F P.n) >>> (P.su + 1)) &&& P.con.mU)
      (fun j => wD P x1 x2 f g j + 2 ^ (P.su + 1)) := by
    refine IsPack.congr b fun j _ => ?_
    unfold wD
    rw [← Int.add_mul_ediv_right _ _ q0.ne']
    congr 1
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have rng' : ∀ j < P.c * P.nc, 0 ≤ wD P x1 x2 f g j + 2 ^ (P.su + 1) ∧ wD P x1 x2 f g j + 2 ^ (P.su + 1) < 2 ^ P.F := by
    intro j hj
    have e : wD P x1 x2 f g j + 2 ^ (P.su + 1) = (4 * (2 ^ P.su * 2 ^ P.su) + 2 ^ P.su + ((x1 : ℤ) * f j + x2 * g j)) / 2 ^ (P.su + 1) := by
      unfold wD
      rw [← Int.add_mul_ediv_right _ _ q0.ne']
      congr 1
      rw [Nat.add_sub_cancel, pow_succ]; ring
    rw [e]
    exact ⟨Int.ediv_nonneg (rng j hj).1 q0.le, lt_of_le_of_lt (Int.ediv_le_self _ (rng j hj).1) (lt_of_lt_of_le (rng j hj).2 pF)⟩
  have c := IsPack.chunk b' (fun j hj => (rng' j hj).1) (fun j hj => (rng' j hj).2) hz
  rw [wChunks_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' (by simpa using hz)]
  unfold Row
  simpa using c
end
set_option maxRecDepth 10000 in
theorem getD_map' {α β : Type} (f : α → β) (l : List α) {i : ℕ} (hi : i < l.length) (d : β) (e : α) : (l.map f).getD i d = f (l.getD i e) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
set_option maxRecDepth 10000 in
theorem getD_zipWith' {α β γ : Type} (f : α → β → γ) (l : List α) (m : List β) {i : ℕ} (hl : i < l.length) (hm : i < m.length) (d : γ) (e : α) (e' : β) :
    (List.zipWith f l m).getD i d = f (l.getD i e) (m.getD i e') := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hm]
set_option maxRecDepth 10000 in
theorem eTable_eq (K : Con) (groups : List (List Wave)) (pw : List Pw) : eTable K groups pw =
    List.zipWith (fun (p : ℕ) (g : List Wave) => g.map fun w : Wave => List.zipWith (fun (a : Pr) (y : Pw) => eChunk K w.up a.re a.im (y.re.getD w.q 0) (y.im.getD w.q 0))
      ((rotL pw K.nc3).map fun y : Pw => Pr.mk (Nat.add (y.re.getD p 0) K.topD) (Nat.add (y.im.getD p 0) K.topD))
      (pw.map fun y : Pw => Pw.mk (y.re.map (spreadQ K)) (y.im.map (spreadQ K)))) (List.range' 0 5) groups := by
  unfold eTable
  simp only [mapL_eq, zipL_eq, nthL_eq, iota_eq]
set_option maxRecDepth 10000 in
theorem rotL_length {α : Type} (l : List α) (q : ℕ) (hq : q ≤ l.length) : (rotL l q).length = l.length := by
  rw [rotL_eq, List.length_append, List.length_drop, List.length_take]; omega
set_option maxRecDepth 10000 in
theorem eTable_length (K : Con) (groups : List (List Wave)) (pw : List Pw) (h5 : groups.length = 5) (hq : K.nc3 ≤ pw.length) : (eTable K groups pw).length = 5 ∧
    ∀ p < 5, ((eTable K groups pw).getD p []).length = (groups.getD p []).length ∧
      ∀ i < (groups.getD p []).length, (((eTable K groups pw).getD p []).getD i []).length = pw.length := by
  rw [eTable_eq]
  refine ⟨by simp [h5], fun p hp => ?_⟩
  rw [getD_zipWith' _ _ _ (by simpa using hp) (by omega) [] 0 []]
  refine ⟨by simp, fun i hi => ?_⟩
  rw [getD_map' _ _ hi [] ⟨0, true⟩]
  simp [rotL_length _ _ hq]
set_option maxRecDepth 10000 in
theorem eTable_getD (K : Con) (groups : List (List Wave)) (pw : List Pw) (h5 : groups.length = 5) (hq : K.nc3 ≤ pw.length) (hl : ∀ y ∈ pw, y.re.length = 5 ∧ y.im.length = 5)
    {p i z : ℕ} (hp : p < 5) (hi : i < (groups.getD p []).length) (hz : z < pw.length) (hw : ((groups.getD p []).getD i ⟨0, true⟩).q < 5) (d : Pw) :
    (((eTable K groups pw).getD p []).getD i []).getD z ⟨0, 0⟩ = eChunk K ((groups.getD p []).getD i ⟨0, true⟩).up
      (Nat.add ((pw.getD ((z + K.nc3) % pw.length) d).re.getD p 0) K.topD) (Nat.add ((pw.getD ((z + K.nc3) % pw.length) d).im.getD p 0) K.topD)
      (spreadQ K ((pw.getD z d).re.getD ((groups.getD p []).getD i ⟨0, true⟩).q 0)) (spreadQ K ((pw.getD z d).im.getD ((groups.getD p []).getD i ⟨0, true⟩).q 0)) := by
  have hm : pw.getD z d ∈ pw := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz]; exact List.getElem_mem hz
  rw [eTable_eq, getD_zipWith' _ _ _ (by simpa using hp) (by omega) [] 0 [], getD_map' _ _ hi [] ⟨0, true⟩,
    getD_zipWith' _ _ _ (by simpa [rotL_length _ _ hq] using hz) (by simpa using hz) (⟨0, 0⟩ : Pr) (⟨0, 0⟩ : Pr) (⟨[], []⟩ : Pw),
    getD_map' _ _ (by rwa [rotL_length _ _ hq]) (⟨0, 0⟩ : Pr) d, getD_map' _ _ hz (⟨[], []⟩ : Pw) d,getD_rotL d pw K.nc3 z hq hz]
  have e : (List.range' 0 5).getD p 0 = p := by interval_cases p <;> rfl
  rw [e]
  dsimp only
  rw [getD_map' _ _ (by rw [(hl _ hm).1]; exact hw) 0 0, getD_map' _ _ (by rw [(hl _ hm).2]; exact hw) 0 0]
end E99Hoop.PairCert.Tab
end

section -- E99Hoop.Cert.TestRows
namespace E99Hoop.PairCert
theorem core_id (k : ℕ) (u v c s : ℕ → ℤ) (b t : ℤ) :
    ∑ i ∈ Finset.range k, ((u i + b) * (c i + t) + (v i + b) * (t + s i)) + 2 * (b * t) * k =
      ∑ i ∈ Finset.range k, (u i * c i + v i * s i) + (∑ i ∈ Finset.range k, (u i + b + (v i + b))) * t + b * ∑ i ∈ Finset.range k, (c i + t + (t + s i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    push_cast
    linear_combination ih
theorem chunk_core {P : Par} (hP : P.Good) (k : ℕ) {tre ng b : ℕ} (u v ci si : ℕ → ℕ → ℤ)
    (h1 : IsPack P.F (48 * P.c) tre (fun D => ∑ i ∈ Finset.range k, ((u i (D / 48) + P.bX) * (ci i (D % 48) + P.tt) + (v i (D / 48) + P.bX) * (P.tt + si i (D % 48)))))
    (h2 : IsPack (48 * P.F) P.c ng (fun l => ∑ i ∈ Finset.range k, (u i l + P.bX + (v i l + P.bX))))
    (h3 : IsPack P.F 48 b (fun y => ∑ i ∈ Finset.range k, (ci i y + P.tt + (P.tt + si i y))))
    (hpos : ∀ D < 48 * P.c, 0 ≤ ∑ i ∈ Finset.range k, (u i (D / 48) * ci i (D % 48) + v i (D / 48) * si i (D % 48)) + P.kY) :
    IsPack P.F (48 * P.c) (tre + rep (48 * P.F) P.c * ((P.kY + 2 * (P.bX * P.tt) * k) * rep P.F 48) - (ng * (P.tt * rep P.F 48) + rep (48 * P.F) P.c * (P.bX * b)))
      (fun D => ∑ i ∈ Finset.range k, (u i (D / 48) * ci i (D % 48) + v i (D / 48) * si i (D % 48)) + P.kY) := by
  have hF := hP.F_pos
  have r := rep_pack (w := 48 * P.F) (by omega) P.c
  have pa := r.nest (const_pack hF 48 (P.kY + 2 * (P.bX * P.tt) * k))
  have pn := h2.nest (const_pack hF 48 P.tt)
  have pb := r.nest (h3.smul P.bX)
  have key : ∀ D : ℕ, ∑ i ∈ Finset.range k, ((u i (D / 48) + P.bX) * (ci i (D % 48) + P.tt) + (v i (D / 48) + P.bX) * (P.tt + si i (D % 48))) +
      1 * ((P.kY + 2 * (P.bX * P.tt) * k : ℕ) : ℤ) - ((∑ i ∈ Finset.range k, (u i (D / 48) + P.bX + (v i (D / 48) + P.bX))) * P.tt +
        1 * (P.bX * ∑ i ∈ Finset.range k, (ci i (D % 48) + P.tt + (P.tt + si i (D % 48))))) =
      ∑ i ∈ Finset.range k, (u i (D / 48) * ci i (D % 48) + v i (D / 48) * si i (D % 48)) + P.kY := fun D => by
    have := core_id k (fun i => u i (D / 48)) (fun i => v i (D / 48)) (fun i => ci i (D % 48)) (fun i => si i (D % 48)) P.bX P.tt
    push_cast
    linear_combination this
  exact ((h1.add pa).sub (pn.add pb) fun D hD => by
    have := key D
    have := hpos D hD
    linarith).congr fun D _ => key D
def foldT (nc : ℕ) (L : List (List Tr)) : List Tr := @List.rec (List Tr) (fun _ => List Tr) (copies (Tr.mk 0 0 0) nc) (fun u _ ih => zipL addT u ih) L
theorem foldT_spec (nc : ℕ) (L : List (List Tr)) (h : ∀ i < L.length, (L.getD i []).length = nc) :
    (foldT nc L).length = nc ∧ ∀ z < nc,
      ((((foldT nc L).getD z ⟨0, 0, 0⟩).re : ℕ) : ℤ) = ∑ i ∈ Finset.range L.length, ((((L.getD i []).getD z ⟨0, 0, 0⟩).re : ℕ) : ℤ) ∧
      ((((foldT nc L).getD z ⟨0, 0, 0⟩).ng : ℕ) : ℤ) = ∑ i ∈ Finset.range L.length, ((((L.getD i []).getD z ⟨0, 0, 0⟩).ng : ℕ) : ℤ) ∧
      ((((foldT nc L).getD z ⟨0, 0, 0⟩).im : ℕ) : ℤ) = ∑ i ∈ Finset.range L.length, ((((L.getD i []).getD z ⟨0, 0, 0⟩).im : ℕ) : ℤ) := by
  induction L with
  | nil =>
    have e : foldT nc [] = List.replicate nc (Tr.mk 0 0 0) := copies_eq _ _
    rw [e]
    refine ⟨by simp, fun z hz => ?_⟩
    have : (List.replicate nc (Tr.mk 0 0 0)).getD z ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ := by simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hz]
    rw [this]
    simp
  | cons a L ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => by simpa using h (i + 1) (by simpa using hi)
    have ha : a.length = nc := by simpa using h 0 (by simp)
    have e : foldT nc (a :: L) = List.zipWith addT a (foldT nc L) := zipL_eq _ _ _
    rw [e]
    refine ⟨by simp [ha, i1], fun z hz => ?_⟩
    rw [getD_zipWith' addT a (foldT nc L) z ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ (by omega) (by omega)]
    obtain ⟨j1, j2, j3⟩ := i2 z hz
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, ← j1, ← j2, ← j3]
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [addT, k_add]; push_cast; ring)
def chY (P : Par) (tr : Trig) (g : List Wave) (t : Tr) : Pr :=
  ⟨t.re + P.con.rc * ((P.con.kY + 2 * (P.con.bX * P.con.tt) * sumL (mapL (fun _ : Wave => 1) g)) * P.con.r48) -
      (t.ng * P.con.t48 + P.con.rc * (P.con.bX * sumL (mapL (fun w : Wave => nthL 0 tr.c w.q + rowS tr w) g))),
   t.im + P.con.rc * ((P.con.kY + 2 * (P.con.bX * P.con.tt) * sumL (mapL (fun _ : Wave => 1) g)) * P.con.r48) -
      (t.ng * P.con.t48 + P.con.rc * (P.con.bX * sumL (mapL (fun w : Wave => nthL 0 tr.c w.q + rowS' tr w) g)))⟩
def chunksY (P : Par) (tr : Trig) (g : List Wave) (x : List (List Tr)) : List Pr := mapL (chY P tr g) (foldT P.con.nc (zipL (waveY P.con tr) g x))
theorem groupY_eq (P : Par) (tr : Trig) (g : List Wave) (x : List (List Tr)) : groupY P.con tr g x =
    ⟨catL P.con.w48 (appL (mapL Pr.re (chunksY P tr g x)) [nthL 0 (mapL Pr.re (chunksY P tr g x)) 0 &&& P.con.m3]),
     catL P.con.w48 (appL (mapL Pr.im (chunksY P tr g x)) [nthL 0 (mapL Pr.im (chunksY P tr g x)) 0 &&& P.con.m3])⟩ := rfl
theorem row_pack {P : Par} (hP : P.Good) (l : List ℕ) (hl : l.length = P.nc) (h : ℕ → ℕ → ℤ)
    (hz : ∀ z < P.nc, IsPack P.F (48 * P.c) (l.getD z 0) (fun D => h (D % 48) (P.c * z + D / 48)))
    (h0 : ∀ y < 48, ∀ j < P.n, 0 ≤ h y j ∧ h y j < 2 ^ P.F) :
    IsPack P.F (48 * (P.n + 3)) (catL P.con.w48 (l ++ [l.getD 0 0 &&& P.con.m3])) (fun D => h (D % 48) (D / 48 % P.n)) := by
  have hc := hP.c_lo
  have hnc := hP.nc_pos
  have hn : P.n = P.c * P.nc := rfl
  have hcn : P.c ≤ P.n := Nat.le_mul_of_pos_right _ hnc
  have e1 : P.con.w48 = P.F * (48 * P.c) := by rw [P.con_w48]; ring
  have a := catL_pack (w := P.F) (c := 48 * P.c) (f := fun D => h (D % 48) (D / 48)) l fun z hz' => by
    refine (hz z (by omega)).congr fun D _ => ?_
    have e2 : (48 * P.c * z + D) % 48 = D % 48 := by rw [mul_assoc, Nat.mul_add_mod]
    have e3 : (48 * P.c * z + D) / 48 = P.c * z + D / 48 := by rw [mul_assoc, Nat.mul_add_div (by norm_num)]
    simp only [e2, e3]
  have hz0 := hz 0 hnc
  have dl : ∀ D < 48 * P.c, D / 48 < P.n := fun D hD => by omega
  have b := hz0.take (m := 144) (fun D hD => by simpa using (h0 (D % 48) (Nat.mod_lt _ (by norm_num)) (D / 48) (dl D hD)).1)
    (fun D hD => by simpa using (h0 (D % 48) (Nat.mod_lt _ (by norm_num)) (D / 48) (dl D hD)).2) (by omega)
  have e4 : 48 * P.c * l.length + 144 = 48 * (P.n + 3) := by rw [hl, hn]; ring
  have e5 : 48 * P.c * l.length = 48 * P.n := by rw [hl, hn]; ring
  have cc := (a.append b)
  rw [e4] at cc
  rw [catL_append, e1, P.con_m3, catL_cons, catL_nil, zero_mul, add_zero, mul_assoc P.F]
  refine cc.congr fun D hD => ?_
  by_cases hD' : D < 48 * P.c * l.length
  · rw [if_pos hD', Nat.mod_eq_of_lt (show D / 48 < P.n by omega)]
  · rw [if_neg hD', e5, mul_zero, zero_add]
    rw [e5] at hD'
    have e6 : D / 48 = P.n + (D - 48 * P.n) / 48 := by omega
    have e7 : (D - 48 * P.n) % 48 = D % 48 := by omega
    rw [e7, e6, Nat.add_mod_left, Nat.mod_eq_of_lt (show (D - 48 * P.n) / 48 < P.n by omega)]
section
variable {P : Par} {groups : List (List Wave)} {tr : Trig} {ct sn : ℕ → ℤ} {c : List (List (List Tr))} {X : ℕ → ℕ → ℕ → ℤ × ℤ}
theorem rowS_pack (hT : TrigHolds P tr ct sn) (w : Wave) (hq : w.q < 5) : IsPack P.F 48 (rowS tr w) (fun y => P.tt + -(w.sg * sn (w.q * y))) := by
  obtain ⟨-, h1, h2⟩ := hT w.q hq
  unfold rowS
  rw [nthL_eq]
  obtain ⟨q, up⟩ := w
  cases up
  · exact h1.congr fun y _ => by simp [Wave.sg]; ring
  · exact h2.congr fun y _ => by simp [Wave.sg]; ring
theorem rowS'_pack (hT : TrigHolds P tr ct sn) (w : Wave) (hq : w.q < 5) : IsPack P.F 48 (rowS' tr w) (fun y => P.tt + w.sg * sn (w.q * y)) := by
  obtain ⟨-, h1, h2⟩ := hT w.q hq
  unfold rowS'
  rw [nthL_eq]
  obtain ⟨q, up⟩ := w
  cases up
  · exact h2.congr fun y _ => by simp [Wave.sg]; ring
  · exact h1.congr fun y _ => by simp [Wave.sg]; ring
theorem groupY_pack (hP : P.Good) (hT : TrigHolds P tr ct sn) (hX : XTabHolds P groups c X) (hq : ∀ g ∈ groups, ∀ w ∈ g, w.q < 5) (hg : groups.length = 5)
    {p : ℕ} (hp : p < 5) (hY : ∀ y < 48, ∀ j < P.n, |(Yint groups ct sn X p y j).1| < P.kY ∧ |(Yint groups ct sn X p y j).2| < P.kY) :
    IsPack P.F (48 * (P.n + 3)) (groupY P.con tr (groups.getD p []) (c.getD p [])).re (fun D => (Yint groups ct sn X p (D % 48) (D / 48 % P.n)).1 + P.kY) ∧
      IsPack P.F (48 * (P.n + 3)) (groupY P.con tr (groups.getD p []) (c.getD p [])).im (fun D => (Yint groups ct sn X p (D % 48) (D / 48 % P.n)).2 + P.kY) := by
  have hF := hP.F_pos
  obtain ⟨-, hX⟩ := hX
  obtain ⟨hxl, hX⟩ := hX p hp
  have hmem : groups.getD p [] ∈ groups := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hq := hq _ hmem
  unfold waveNum at hxl hX
  unfold Yint waveNum at hY ⊢
  set g := groups.getD p [] with hgdef
  set x := c.getD p [] with hxdef
  have hqi : ∀ i < g.length, (g.getD i ⟨0, true⟩).q < 5 := fun i hi => hq _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)
  have eL : zipL (waveY P.con tr) g x = List.zipWith (waveY P.con tr) g x := zipL_eq _ _ _
  have lL : (List.zipWith (waveY P.con tr) g x).length = g.length := by simp [hxl]
  have gL : ∀ i < g.length, (List.zipWith (waveY P.con tr) g x).getD i [] = waveY P.con tr (g.getD i ⟨0, true⟩) (x.getD i []) := fun i hi =>
    getD_zipWith' _ _ _ _ _ _ _ hi (by omega)
  obtain ⟨f1, f2⟩ := foldT_spec P.nc (List.zipWith (waveY P.con tr) g x) fun i hi => by
    rw [lL] at hi
    rw [gL i hi, waveY, mapL_eq, List.length_map]
    exact (hX i hi).1
  rw [lL] at f2
  have hch : (chunksY P tr g x).length = P.nc := by unfold chunksY; rw [mapL_eq, List.length_map, eL]; exact f1
  have hcz : ∀ z < P.nc, (chunksY P tr g x).getD z ⟨0, 0⟩ = chY P tr g ((foldT P.nc (List.zipWith (waveY P.con tr) g x)).getD z ⟨0, 0, 0⟩) := fun z hz => by
    unfold chunksY
    rw [mapL_eq, eL]
    exact getD_map' _ _ _ _ _ (by rw [P.con_nc, f1]; exact hz)
  have wv : ∀ i < g.length, ∀ z < P.nc, (waveY P.con tr (g.getD i ⟨0, true⟩) (x.getD i [])).getD z ⟨0, 0, 0⟩ =
      ⟨(cutX P.con ((x.getD i []).getD z ⟨0, 0, 0⟩)).re * tr.c.getD (g.getD i ⟨0, true⟩).q 0 + (cutX P.con ((x.getD i []).getD z ⟨0, 0, 0⟩)).im * rowS tr (g.getD i ⟨0, true⟩),
        (cutX P.con ((x.getD i []).getD z ⟨0, 0, 0⟩)).re + (cutX P.con ((x.getD i []).getD z ⟨0, 0, 0⟩)).im,
        (cutX P.con ((x.getD i []).getD z ⟨0, 0, 0⟩)).im * tr.c.getD (g.getD i ⟨0, true⟩).q 0 + (cutX P.con ((x.getD i []).getD z ⟨0, 0, 0⟩)).re * rowS' tr (g.getD i ⟨0, true⟩)⟩ :=
    fun i hi z hz => by
      unfold waveY
      rw [mapL_eq, getD_map' _ _ _ ⟨0, 0, 0⟩ _ (by rw [(hX i hi).1]; exact hz), nthL_eq]
      rfl
  have hone : sumL (mapL (fun _ : Wave => 1) g) = g.length := by rw [sumL_eq, mapL_eq]; simp
  have hS : ∀ r : Wave → ℕ, ∀ s : ℕ → ℕ → ℤ, (∀ i < g.length, IsPack P.F 48 (r (g.getD i ⟨0, true⟩)) (fun y => P.tt + s i y)) →
      IsPack P.F 48 (sumL (mapL (fun w : Wave => nthL 0 tr.c w.q + r w) g))
        (fun y => ∑ i ∈ Finset.range g.length, (ct ((g.getD i ⟨0, true⟩).q * y) + P.tt + (P.tt + s i y))) := fun r s hr => by
    refine sum_pack (x := fun i => nthL 0 tr.c (g.getD i ⟨0, true⟩).q + r (g.getD i ⟨0, true⟩)) ?_ fun i hi => ?_
    · rw [sumL_eq, mapL_eq, sum_cast, List.length_map]
      exact Finset.sum_congr rfl fun i hi => by rw [getD_map' _ _ _ ⟨0, true⟩ _ (Finset.mem_range.1 hi)]
    · simp only [nthL_eq]
      exact (hT _ (hqi i hi)).1.add (hr i hi)
  have dl : ∀ z < P.nc, ∀ D < 48 * P.c, P.c * z + D / 48 < P.n := fun z hz D hD => by
    have : P.c * z + P.c ≤ P.n := by
      calc P.c * z + P.c = P.c * (z + 1) := by ring
        _ ≤ P.c * P.nc := Nat.mul_le_mul_left _ hz
    omega
  have hfit : 2 * (P.kY : ℤ) < 2 ^ P.F := by
    have h1 := hP.y_fits
    have h2 : 2 * P.kY ≤ 2 ^ (P.sx + 8) * P.tt := by
      unfold Par.kY
      rw [pow_add, pow_add, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast lt_of_le_of_lt h2 h1
  rw [groupY_eq]
  simp only [appL_eq, mapL_eq, nthL_eq]
  constructor
  · refine row_pack hP _ (by rw [List.length_map, hch]) (fun y j => (∑ i ∈ Finset.range g.length, ((X p i j).1 * ct ((g.getD i ⟨0, true⟩).q * y) -
      (g.getD i ⟨0, true⟩).sg * (X p i j).2 * sn ((g.getD i ⟨0, true⟩).q * y))) + P.kY) (fun z hz => ?_) (fun y hy j hj => ?_)
    · rw [getD_map' _ _ _ ⟨0, 0⟩ _ (by rw [hch]; exact hz), hcz z hz]
      obtain ⟨g1, g2, -⟩ := f2 z hz
      have core := chunk_core hP g.length (fun i l => (X p i (P.c * z + l)).1) (fun i l => (X p i (P.c * z + l)).2) (fun i y => ct ((g.getD i ⟨0, true⟩).q * y))
        (fun i y => -((g.getD i ⟨0, true⟩).sg * sn ((g.getD i ⟨0, true⟩).q * y))) (sum_pack g1 fun i hi => by
          rw [gL i hi, wv i hi z hz]
          have x1 := (hX i hi).2 z hz
          exact (x1.1.nest (hT _ (hqi i hi)).1).add (x1.2.nest (rowS_pack hT _ (hqi i hi)))) (sum_pack g2 fun i hi => by
          rw [gL i hi, wv i hi z hz]
          have x1 := (hX i hi).2 z hz
          exact x1.1.add x1.2) (hS (rowS tr) _ fun i hi => rowS_pack hT _ (hqi i hi)) (fun D hD => by
          have := (abs_lt.1 (hY (D % 48) (Nat.mod_lt _ (by norm_num)) _ (dl z hz D hD)).1).1
          have e : ∀ i ∈ Finset.range g.length, (X p i (P.c * z + D / 48)).1 * ct ((g.getD i ⟨0, true⟩).q * (D % 48)) +
              (X p i (P.c * z + D / 48)).2 * -((g.getD i ⟨0, true⟩).sg * sn ((g.getD i ⟨0, true⟩).q * (D % 48))) =
              (X p i (P.c * z + D / 48)).1 * ct ((g.getD i ⟨0, true⟩).q * (D % 48)) -
              (g.getD i ⟨0, true⟩).sg * (X p i (P.c * z + D / 48)).2 * sn ((g.getD i ⟨0, true⟩).q * (D % 48)) := fun i _ => by ring
          rw [Finset.sum_congr rfl e]
          linarith)
      unfold chY
      rw [hone]
      exact core.congr fun D _ => by
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
    · have := abs_lt.1 (hY y hy j hj).1
      constructor <;> linarith [this.1, this.2]
  · refine row_pack hP _ (by rw [List.length_map, hch]) (fun y j => (∑ i ∈ Finset.range g.length, ((X p i j).2 * ct ((g.getD i ⟨0, true⟩).q * y) +
      (g.getD i ⟨0, true⟩).sg * (X p i j).1 * sn ((g.getD i ⟨0, true⟩).q * y))) + P.kY) (fun z hz => ?_) (fun y hy j hj => ?_)
    · rw [getD_map' _ _ _ ⟨0, 0⟩ _ (by rw [hch]; exact hz), hcz z hz]
      obtain ⟨-, g2, g3⟩ := f2 z hz
      have core := chunk_core hP g.length (fun i l => (X p i (P.c * z + l)).2) (fun i l => (X p i (P.c * z + l)).1) (fun i y => ct ((g.getD i ⟨0, true⟩).q * y))
        (fun i y => (g.getD i ⟨0, true⟩).sg * sn ((g.getD i ⟨0, true⟩).q * y)) (sum_pack g3 fun i hi => by
          rw [gL i hi, wv i hi z hz]
          have x1 := (hX i hi).2 z hz
          exact (x1.2.nest (hT _ (hqi i hi)).1).add (x1.1.nest (rowS'_pack hT _ (hqi i hi)))) (sum_pack g2 fun i hi => by
          rw [gL i hi, wv i hi z hz]
          have x1 := (hX i hi).2 z hz
          exact (x1.1.add x1.2).congr fun l _ => by ring) (hS (rowS' tr) _ fun i hi => rowS'_pack hT _ (hqi i hi)) (fun D hD => by
          have := (abs_lt.1 (hY (D % 48) (Nat.mod_lt _ (by norm_num)) _ (dl z hz D hD)).2).1
          have e : ∀ i ∈ Finset.range g.length, (X p i (P.c * z + D / 48)).2 * ct ((g.getD i ⟨0, true⟩).q * (D % 48)) +
              (X p i (P.c * z + D / 48)).1 * ((g.getD i ⟨0, true⟩).sg * sn ((g.getD i ⟨0, true⟩).q * (D % 48))) =
              (X p i (P.c * z + D / 48)).2 * ct ((g.getD i ⟨0, true⟩).q * (D % 48)) +
              (g.getD i ⟨0, true⟩).sg * (X p i (P.c * z + D / 48)).1 * sn ((g.getD i ⟨0, true⟩).q * (D % 48)) := fun i _ => by ring
          rw [Finset.sum_congr rfl e]
          linarith)
      unfold chY
      rw [hone]
      exact core.congr fun D _ => by
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
    · have := abs_lt.1 (hY y hy j hj).2
      constructor <;> linarith [this.1, this.2]
end
end E99Hoop.PairCert
end

section -- E99Hoop.Cert.XNode
namespace E99Hoop.PairCert
theorem getD_mapX {α β : Type} (f : α → β) (l : List α) (i : ℕ) (d : α) (d' : β) (hi : i < l.length) : (l.map f).getD i d' = f (l.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]
theorem getD_zip' {α β γ : Type} (f : α → β → γ) (l : List α) (m : List β) (i : ℕ) (d : α) (e : β) (d' : γ) (hi : i < l.length) (hj : i < m.length) :
    (List.zipWith f l m).getD i d' = f (l.getD i d) (m.getD i e) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_zipWith]; exact lt_min hi hj), List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, List.getElem_zipWith]
def Shp {α : Type} (groups : List (List Wave)) (L : List (List α)) : Prop := L.length = 5 ∧ ∀ p < 5, (L.getD p []).length = waveNum groups p
theorem zip2 {α β γ : Type} {groups : List (List Wave)} (f : α → β → γ) (da : α) (db : β) (dc : γ) {A : List (List α)} {B : List (List β)}
    (hA : Shp groups A) (hB : Shp groups B) : Shp groups (zipL (fun (a : List α) (b : List β) => zipL f a b) A B) ∧
      ∀ p < 5, ∀ i < waveNum groups p, ((zipL (fun (a : List α) (b : List β) => zipL f a b) A B).getD p []).getD i dc = f ((A.getD p []).getD i da) ((B.getD p []).getD i db) := by
  have key : ∀ p < 5, (zipL (fun (a : List α) (b : List β) => zipL f a b) A B).getD p [] = List.zipWith f (A.getD p []) (B.getD p []) := by
    intro p hp
    rw [zipL_eq, getD_zip' _ A B p [] [] [] (by rw [hA.1]; exact hp) (by rw [hB.1]; exact hp), zipL_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [zipL_eq, List.length_zipWith, hA.1, hB.1]; rfl
  · intro p hp
    rw [key p hp, List.length_zipWith, hA.2 p hp, hB.2 p hp, min_self]
  · intro p hp i hi
    rw [key p hp]
    exact getD_zip' f _ _ i da db dc (by rw [hA.2 p hp]; exact hi) (by rw [hB.2 p hp]; exact hi)
def dg (P : Par) (f : ℕ → ℕ → ℤ) (nd : Node) (j : ℕ) : ℤ := if nd.s / P.F + j < 2 * P.n then f nd.r ((j + nd.s / P.F) % P.n) + 2 ^ P.sm else 0
def nsum (P : Par) (f : ℕ → ℕ → ℤ) (l : List Node) (j : ℕ) : ℤ := (l.map fun nd : Node => (nd.w : ℤ) * dg P f nd j).sum
theorem dg_bd {P : Par} (h : P.Good) {f : ℕ → ℕ → ℤ} (hf : ∀ r < P.mm, ∀ j < P.n, 2 * |f r j| ≤ 2 ^ P.sm) {nd : Node} (hn : NodeOK P nd) (j : ℕ) :
    0 ≤ dg P f nd j ∧ 2 * dg P f nd j ≤ 3 * 2 ^ P.sm := by
  have h0 : (0 : ℤ) < 2 ^ P.sm := by positivity
  unfold dg
  split_ifs
  · have h1 := hf nd.r hn.1 ((j + nd.s / P.F) % P.n) (Nat.mod_lt _ h.n_pos)
    have h2 := abs_le.mp (le_refl |f nd.r ((j + nd.s / P.F) % P.n)|)
    constructor <;> linarith [h2.1, h2.2]
  · constructor <;> linarith
theorem nsum_bd {P : Par} (h : P.Good) {f : ℕ → ℕ → ℤ} (hf : ∀ r < P.mm, ∀ j < P.n, 2 * |f r j| ≤ 2 ^ P.sm) (j : ℕ) (l : List Node) (hl : ∀ nd ∈ l, NodeOK P nd) :
    0 ≤ nsum P f l j ∧ 2 * nsum P f l j ≤ 3 * 2 ^ P.sm * ((l.map Node.w).sum : ℕ) := by
  induction l with
  | nil => simp [nsum]
  | cons nd l ih =>
    obtain ⟨i1, i2⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    obtain ⟨d1, d2⟩ := dg_bd h hf (hl nd List.mem_cons_self) j
    have hw : (0 : ℤ) ≤ nd.w := by positivity
    have e : nsum P f (nd :: l) j = nd.w * dg P f nd j + nsum P f l j := by simp [nsum]
    have m1 := mul_nonneg hw d1
    have m2 := mul_le_mul_of_nonneg_left d2 hw
    rw [e, List.map_cons, List.sum_cons]
    push_cast at i2 ⊢
    constructor
    · linarith
    · linarith
theorem nsum_low {P : Par} (h : P.Good) (f : ℕ → ℕ → ℤ) {j : ℕ} (hj : j < P.n) (l : List Node) (hl : ∀ nd ∈ l, NodeOK P nd) :
    nsum P f l j = ndSum P f l j + ((l.map Node.w).sum : ℕ) * 2 ^ P.sm := by
  induction l with
  | nil => simp [nsum, ndSum]
  | cons nd l ih =>
    have i1 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    obtain ⟨_, s, hs, e⟩ := hl nd List.mem_cons_self
    have e1 : nd.s / P.F = s := by rw [e, Nat.mul_div_cancel_left _ h.F_pos]
    have e2 : dg P f nd j = f nd.r ((j + nd.s / P.F) % P.n) + 2 ^ P.sm := by unfold dg; rw [if_pos (by rw [e1]; omega)]
    have e3 : nsum P f (nd :: l) j = nd.w * dg P f nd j + nsum P f l j := by simp [nsum]
    have e4 : ndSum P f (nd :: l) j = nd.w * f nd.r ((j + nd.s / P.F) % P.n) + ndSum P f l j := by simp [ndSum]
    rw [e3, e4, i1, e2, List.map_cons, List.sum_cons]
    push_cast
    ring
theorem node_row_pack {P : Par} (h : P.Good) {f : ℕ → ℕ → ℤ} (hf : ∀ r < P.mm, ∀ j < P.n, 2 * |f r j| ≤ 2 ^ P.sm) {nd : Node} (hn : NodeOK P nd) {x : ℕ}
    (hx : IsPack P.F P.n x (fun j => f nd.r j + 2 ^ P.sm)) :
    IsPack P.F (2 * P.n) (Nat.shiftRight (Nat.add x (Nat.shiftLeft x (P.F * P.n))) nd.s) (dg P f nd) := by
  have hn0 := h.n_pos
  have h1 : IsPack P.F (P.n + P.n) (x + x * 2 ^ (P.F * P.n)) (fun i => f nd.r (i % P.n) + 2 ^ P.sm) := by
    refine (hx.append hx).congr ?_
    intro i hi
    split_ifs with c
    · rw [Nat.mod_eq_of_lt c]
    · rw [Nat.mod_eq_sub_mod (not_lt.mp c), Nat.mod_eq_of_lt (by omega)]
  have hb : ∀ i : ℕ, 2 * |f nd.r (i % P.n)| ≤ 2 ^ P.sm := fun i => hf _ hn.1 _ (Nat.mod_lt _ hn0)
  have hp : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hF : (2 : ℤ) ^ P.sm * 2 ≤ 2 ^ P.F := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by have := h.smsw; omega)
  obtain ⟨hr, s, hs, e⟩ := hn
  have h2 := h1.dropz (fun i _ => by have := neg_abs_le (f nd.r (i % P.n)); linarith [hb i]) (fun i _ => by have := le_abs_self (f nd.r (i % P.n)); linarith [hb i]) s
  have e1 : nd.s / P.F = s := by rw [e, Nat.mul_div_cancel_left _ h.F_pos]
  have e2 : Nat.shiftRight (Nat.add x (Nat.shiftLeft x (P.F * P.n))) nd.s = (x + x * 2 ^ (P.F * P.n)) >>> (P.F * s) := by
    rw [k_shr, k_add, k_shl, Nat.shiftLeft_eq, e]
  rw [e2, two_mul]
  refine h2.congr ?_
  intro i _
  unfold dg
  rw [e1, two_mul]
  by_cases c : s + i < P.n + P.n
  · rw [if_pos c, if_pos c, add_comm i s]
  · rw [if_neg c, if_neg c]
theorem twice_entry {P : Par} {groups : List (List Wave)} {T : Circ} {td : Dig} (hT : CircHolds P groups T td) {r : ℕ} (hr : r < P.mm) :
    Shp groups ((twice P.con T).getD r []) ∧ ∀ p < 5, ∀ i < waveNum groups p, (((twice P.con T).getD r []).getD p []).getD i ⟨0, 0⟩ =
      (fun x : Pr => Pr.mk (Nat.add x.re (Nat.shiftLeft x.re (P.F * P.n))) (Nat.add x.im (Nat.shiftLeft x.im (P.F * P.n)))) (((T.getD r []).getD p []).getD i ⟨0, 0⟩) := by
  obtain ⟨hl, hT⟩ := hT
  obtain ⟨h5, hT⟩ := hT r hr
  have e1 : (twice P.con T).getD r [] = (T.getD r []).map fun b : List Pr => b.map fun x : Pr =>
      Pr.mk (Nat.add x.re (Nat.shiftLeft x.re (P.F * P.n))) (Nat.add x.im (Nat.shiftLeft x.im (P.F * P.n))) := by
    unfold twice
    rw [mapL_eq, getD_mapX _ T r [] [] (by rw [hl]; exact hr), mapL_eq]
    simp only [mapL_eq]
    rfl
  have e2 : ∀ p < 5, ((twice P.con T).getD r []).getD p [] = ((T.getD r []).getD p []).map fun x : Pr =>
      Pr.mk (Nat.add x.re (Nat.shiftLeft x.re (P.F * P.n))) (Nat.add x.im (Nat.shiftLeft x.im (P.F * P.n))) := by
    intro p hp
    rw [e1, getD_mapX _ _ p [] [] (by rw [h5]; exact hp)]
  refine ⟨⟨by rw [e1, List.length_map, h5], ?_⟩, ?_⟩
  · intro p hp
    rw [e2 p hp, List.length_map, (hT p hp).1]
  · intro p hp i hi
    rw [e2 p hp, getD_mapX _ _ i (Pr.mk 0 0) (Pr.mk 0 0) (by rw [(hT p hp).1]; exact hi)]
theorem td_bd {P : Par} {groups : List (List Wave)} {td : Dig} (hB : CircBd P groups td) {p i : ℕ} (hp : p < 5) (hi : i < waveNum groups p) :
    ∀ r < P.mm, ∀ j < P.n, 2 * (|(td r p i j).1| + |(td r p i j).2|) ≤ 2 ^ P.sm := by
  intro r hr j hj
  refine le_trans ?_ (hB r hr j hj)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 : |(td r p i j).1| + |(td r p i j).2| ≤ ∑ i ∈ Finset.range (waveNum groups p), (|(td r p i j).1| + |(td r p i j).2|) :=
    Finset.single_le_sum (f := fun i => |(td r p i j).1| + |(td r p i j).2|) (fun _ _ => by positivity) (Finset.mem_range.mpr hi)
  refine h1.trans ?_
  exact Finset.single_le_sum (f := fun p => ∑ i ∈ Finset.range (waveNum groups p), (|(td r p i j).1| + |(td r p i j).2|))
    (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_range.mpr hp)
theorem nodeSum_pack {P : Par} (h : P.Good) {groups : List (List Wave)} (hg : groups.length = 5) {T : Circ} {td : Dig} (hT : CircHolds P groups T td)
    (hB : CircBd P groups td) (l : List Node) (hl : ∀ nd ∈ l, NodeOK P nd) :
    Shp groups (nodeSum (twice P.con T) groups l) ∧ ∀ p < 5, ∀ i < waveNum groups p,
      IsPack P.F (2 * P.n) (((nodeSum (twice P.con T) groups l).getD p []).getD i ⟨0, 0⟩).re (nsum P (fun r j => (td r p i j).1) l) ∧
        IsPack P.F (2 * P.n) (((nodeSum (twice P.con T) groups l).getD p []).getD i ⟨0, 0⟩).im (nsum P (fun r j => (td r p i j).2) l) := by
  induction l with
  | nil =>
    have e : nodeSum (twice P.con T) groups [] = groups.map fun g : List Wave => g.map fun _ : Wave => Pr.mk 0 0 := by
      change mapL _ groups = _
      rw [mapL_eq]
      simp only [mapL_eq]
    have e2 : ∀ p < 5, (nodeSum (twice P.con T) groups []).getD p [] = (groups.getD p []).map fun _ : Wave => Pr.mk 0 0 := by
      intro p hp
      rw [e, getD_mapX _ _ p [] [] (by rw [hg]; exact hp)]
    refine ⟨⟨by rw [e, List.length_map, hg], fun p hp => by rw [e2 p hp, List.length_map]; rfl⟩, ?_⟩
    intro p hp i hi
    rw [e2 p hp, getD_mapX _ _ i (Wave.mk 0 true) (Pr.mk 0 0) hi]
    exact ⟨zero_pack _ _, zero_pack _ _⟩
  | cons nd l ih =>
    obtain ⟨s1, i1⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hn := hl nd List.mem_cons_self
    obtain ⟨s2, i2⟩ := twice_entry hT hn.1
    have e : nodeSum (twice P.con T) groups (nd :: l) = zipL (fun (a b : List Pr) => zipL (fun (x y : Pr) => Pr.mk (Nat.add (Nat.mul nd.w (Nat.shiftRight x.re nd.s)) y.re)
      (Nat.add (Nat.mul nd.w (Nat.shiftRight x.im nd.s)) y.im)) a b) ((twice P.con T).getD nd.r []) (nodeSum (twice P.con T) groups l) := by
      rw [← nthL_eq]; rfl
    obtain ⟨z1, z2⟩ := zip2 (groups := groups) (fun (x y : Pr) => Pr.mk (Nat.add (Nat.mul nd.w (Nat.shiftRight x.re nd.s)) y.re)
      (Nat.add (Nat.mul nd.w (Nat.shiftRight x.im nd.s)) y.im)) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ s2 s1
    rw [e]
    refine ⟨z1, ?_⟩
    intro p hp i hi
    rw [z2 p hp i hi, i2 p hp i hi]
    obtain ⟨t1, t2⟩ := ((hT.2 nd.r hn.1).2 p hp).2 i hi
    have hb := td_bd hB hp hi
    have r1 := node_row_pack h (f := fun r j => (td r p i j).1) (fun r hr j hj => by have := hb r hr j hj; have := abs_nonneg (td r p i j).2; linarith) hn t1
    have r2 := node_row_pack h (f := fun r j => (td r p i j).2) (fun r hr j hj => by have := hb r hr j hj; have := abs_nonneg (td r p i j).1; linarith) hn t2
    refine ⟨((r1.smul nd.w).add (i1 p hp i hi).1).congr ?_, ((r2.smul nd.w).add (i1 p hp i hi).2).congr ?_⟩
    · intro j _; simp [nsum]
    · intro j _; simp [nsum]
theorem cut_digit (S M a b w : ℤ) (hS : 0 < S) (h1 : a - b = w) : (a + (M * 4 * (2 * S) + S) - b) / (2 * S) = (w + S) / (2 * S) + 4 * M := by
  have : a + (M * 4 * (2 * S) + S) - b = (w + S) + 4 * M * (2 * S) := by rw [← h1]; ring
  rw [this, Int.add_mul_ediv_right _ _ (by omega)]
theorem cutG_pack {P : Par} (h : P.Good) {f : ℕ → ℕ → ℤ} (hf : ∀ r < P.mm, ∀ j < P.n, 2 * |f r j| ≤ 2 ^ P.sm) {C : Corner} (hC : CornerFine P C) {p q : ℕ}
    (hp : IsPack P.F (2 * P.n) p (nsum P f C.pos)) (hq : IsPack P.F (2 * P.n) q (nsum P f C.neg)) :
    IsPack P.F P.n (cutG P.con p q) (fun j => (ndSum P f C.pos j - ndSum P f C.neg j + 2 ^ (P.sw - 1)) / 2 ^ P.sw + 2 ^ (P.sm + 2)) := by
  have hn0 := h.n_pos
  have hF := h.F_pos
  have b1 := fun j => nsum_bd h hf j C.pos hC.pos
  have b2 := fun j => nsum_bd h hf j C.neg hC.neg
  rw [← hC.bal] at b2
  have hw : (8 : ℤ) * ((C.pos.map Node.w).sum : ℕ) ≤ 21 * 2 ^ P.sw := by exact_mod_cast hC.wt8
  obtain ⟨sw, hsw⟩ : ∃ k : ℕ, P.sw = k + 1 := ⟨P.sw - 1, by have := h.sw_lo; omega⟩
  have hM : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hS : (0 : ℤ) < 2 ^ sw := by positivity
  have hM1 : (1 : ℤ) ≤ 2 ^ P.sm := hM
  have eS : (2 : ℤ) ^ P.sw = 2 * 2 ^ sw := by rw [hsw, pow_succ]; ring
  have eM : (2 : ℤ) ^ (P.sm + 2) = 2 ^ P.sm * 4 := by rw [pow_add]; norm_num
  have hbig : (2 : ℤ) ^ (P.sw + (P.sm + 3)) = 2 ^ P.sm * 2 ^ sw * 16 := by rw [pow_add, pow_add, eS]; ring
  have hFF : (2 : ℤ) ^ (P.sw + (P.sm + 3)) ≤ 2 ^ P.F := pow_le_pow_right₀ (by norm_num) (by have := h.smsw; omega)
  rw [eS] at hw
  have hMW : (2 : ℤ) ^ P.sm * (8 * ((C.pos.map Node.w).sum : ℕ)) ≤ 2 ^ P.sm * (21 * (2 * 2 ^ sw)) := mul_le_mul_of_nonneg_left hw hM.le
  have hM8 : (16 : ℤ) ≤ 2 ^ P.sm := by
    calc (16 : ℤ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ P.sm := pow_le_pow_right₀ (by norm_num) (by have := h.sm_lo; omega)
  have hMS : 16 * (2 : ℤ) ^ sw ≤ 2 ^ P.sm * 2 ^ sw := mul_le_mul_of_nonneg_right hM8 hS.le
  have hMS0 : (0 : ℤ) < 2 ^ P.sm * 2 ^ sw := mul_pos hM hS
  have hk := const_pack hF (2 * P.n) (2 ^ (P.sm + 2) * 2 ^ P.sw + 2 ^ (P.sw - 1))
  have ek : ((2 ^ (P.sm + 2) * 2 ^ P.sw + 2 ^ (P.sw - 1) : ℕ) : ℤ) = 2 ^ P.sm * 4 * (2 * 2 ^ sw) + 2 ^ sw := by
    push_cast; rw [eM, eS, hsw, Nat.add_sub_cancel]
  rw [ek] at hk
  have lo : ∀ j : ℕ, 0 ≤ nsum P f C.pos j + (2 ^ P.sm * 4 * (2 * 2 ^ sw) + 2 ^ sw) - nsum P f C.neg j := by
    intro j; nlinarith [(b1 j).1, (b2 j).2]
  have up : ∀ j : ℕ, nsum P f C.pos j + (2 ^ P.sm * 4 * (2 * 2 ^ sw) + 2 ^ sw) - nsum P f C.neg j < 2 ^ (P.sw + (P.sm + 3)) := by
    intro j; rw [hbig]; nlinarith [(b1 j).2, (b2 j).1]
  have h1 := (hp.add hk).sub hq (fun j _ => by linarith [lo j])
  have h2 := h1.pick (k := 1) (c := P.n) (s := P.sw) (m := P.sm + 3) hF one_pos (fun j _ => lo j) (fun j _ => lt_of_lt_of_le (up j) hFF) (by omega)
    (by have := h.smsw; omega) (fun j _ => up _)
  rw [one_mul] at h2
  refine IsPack.congr (x := cutG P.con p q) h2 ?_
  intro j hj
  rw [one_mul, nsum_low h f hj _ hC.pos, nsum_low h f hj _ hC.neg, ← hC.bal, eS, eM, hsw, Nat.add_sub_cancel]
  rw [cut_digit (2 ^ sw) (2 ^ P.sm) _ _ (ndSum P f C.pos j - ndSum P f C.neg j) hS (by ring)]
  ring
theorem cornerG_pack {P : Par} (h : P.Good) {groups : List (List Wave)} (hg : groups.length = 5) {T : Circ} {td : Dig} (hT : CircHolds P groups T td)
    (hB : CircBd P groups td) {C : Corner} (hC : CornerFine P C) :
    Shp groups (cornerG P.con (twice P.con T) groups C) ∧ ∀ p < 5, ∀ i < waveNum groups p,
      IsPack P.F P.n (((cornerG P.con (twice P.con T) groups C).getD p []).getD i ⟨0, 0⟩).re (fun j => (Gint P td C p i j).1 + 2 ^ (P.sm + 2)) ∧
        IsPack P.F P.n (((cornerG P.con (twice P.con T) groups C).getD p []).getD i ⟨0, 0⟩).im (fun j => (Gint P td C p i j).2 + 2 ^ (P.sm + 2)) := by
  obtain ⟨s1, i1⟩ := nodeSum_pack h hg hT hB C.pos hC.pos
  obtain ⟨s2, i2⟩ := nodeSum_pack h hg hT hB C.neg hC.neg
  obtain ⟨z1, z2⟩ := zip2 (groups := groups) (fun (x y : Pr) => Pr.mk (cutG P.con x.re y.re) (cutG P.con x.im y.im)) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ s1 s2
  refine ⟨z1, ?_⟩
  intro p hp i hi
  have e := z2 p hp i hi
  unfold cornerG
  rw [e]
  have hb := td_bd hB hp hi
  exact ⟨cutG_pack h (f := fun r j => (td r p i j).1) (fun r hr j hj => by have := hb r hr j hj; have := abs_nonneg (td r p i j).2; linarith) hC (i1 p hp i hi).1 (i2 p hp i hi).1,
    cutG_pack h (f := fun r j => (td r p i j).2) (fun r hr j hj => by have := hb r hr j hj; have := abs_nonneg (td r p i j).1; linarith) hC (i1 p hp i hi).2 (i2 p hp i hi).2⟩
end E99Hoop.PairCert
end
