import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Gluing

/-!
# Separating frames

We use all compact continua joining the inside to the outside as tests for
separation. This includes the image of any continuous path with endpoints
on opposite sides. Four strip crossings give a square frame. Comparing
Euclidean distance with the maximum coordinate distance then gives a round
frame whenever the ratio of radii exceeds the square root of two.
-/

open Set TopologicalSpace

namespace Peres

def FrameTest (ρ : ℂ → ℝ) (r R : ℝ) (C : Set ℂ) : Prop :=
  IsCompact C ∧ IsPreconnected C ∧ (∃ x ∈ C, ρ x ≤ r) ∧ (∃ y ∈ C, R ≤ ρ y)

def IsFrame (ρ : ℂ → ℝ) (r R : ℝ) (F : Set ℂ) : Prop :=
  IsCompact F ∧ IsConnected F ∧ F ⊆ ρ ⁻¹' Icc r R ∧
    ∀ C, FrameTest ρ r R C → (F ∩ C).Nonempty

def HasFrame (ρ : ℂ → ℝ) (r R : ℝ) (S : Set ℂ) : Prop :=
  ∃ F ⊆ S, IsFrame ρ r R F

variable {ρ : ℂ → ℝ} {r R : ℝ} {S F : Set ℂ}

theorem IsFrame.blocks_range (hf : IsFrame ρ r R F)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
    {f : X → ℂ} (h : Continuous f) {a b : X} (ha : ρ (f a) ≤ r) (hb : R ≤ ρ (f b)) :
    ∃ x, f x ∈ F := by
  obtain ⟨_, hx, x, rfl⟩ := hf.2.2.2 (range f)
    ⟨isCompact_range h, isPreconnected_range h,
      ⟨f a, mem_range_self a, ha⟩, ⟨f b, mem_range_self b, hb⟩⟩
  exact ⟨x, hx⟩

/-- Arbitrary intersections of closed hitting conditions are closed, even
when the family of tests is uncountable. -/
theorem isClosed_hasFrame_inter_range {X T : Type*} [TopologicalSpace X]
    [TopologicalSpace T] [CompactSpace T] {f g : X → T → ℂ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hρ : Continuous ρ) (r R : ℝ) :
    IsClosed {x : X | HasFrame ρ r R (range (f x) ∩ range (g x))} := by
  apply isClosed_common_compact hf hg
    (P := fun F => IsConnected F ∧ F ⊆ ρ ⁻¹' Icc r R ∧
      ∀ C, FrameTest ρ r R C → (F ∩ C).Nonempty)
  have hc : IsClosed {K : Compacts ℂ | IsConnected (K : Set ℂ)} := by
    simpa only [Metric.diam_nonneg, and_true] using isClosed_connected_diam_ge 0
  have ht : IsClosed {K : Compacts ℂ |
      ∀ C, FrameTest ρ r R C → ((K : Set ℂ) ∩ C).Nonempty} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun C => ?_
    by_cases h : FrameTest ρ r R C
    · simp only [h, true_implies]
      exact Compacts.isClosed_inter_nonempty_of_isClosed h.1.isClosed
    · simp only [h, false_implies]
      exact isClosed_const
  exact hc.inter ((Compacts.isClosed_subsets_of_isClosed (isClosed_Icc.preimage hρ)).inter ht)

/-- Maximum coordinate distance to the centre. -/
def squareRadius (o z : ℂ) := max |z.re - o.re| |z.im - o.im|

theorem continuous_squareRadius (o : ℂ) : Continuous (squareRadius o) := by
  unfold squareRadius
  fun_prop

theorem squareRadius_nonneg (o z : ℂ) : 0 ≤ squareRadius o z :=
  le_max_of_le_left (abs_nonneg _)

theorem squareRadius_le_dist (o z : ℂ) : squareRadius o z ≤ dist z o := by
  rw [Complex.dist_eq]
  exact max_le (Complex.abs_re_le_norm (z - o)) (Complex.abs_im_le_norm (z - o))

theorem dist_sq_le_twice_squareRadius_sq (o z : ℂ) :
    dist z o ^ 2 ≤ 2 * squareRadius o z ^ 2 := by
  have hx : |z.re - o.re| ^ 2 ≤ squareRadius o z ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have hy : |z.im - o.im| ^ 2 ≤ squareRadius o z ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  rw [sq_abs] at hx hy
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  linarith only [hx, hy]

/-- The four extended rectangles, in bottom, top, left, right order. -/
def SquareSides (o : ℂ) (r R : ℝ) (S : Set ℂ) : Prop :=
  HasStrip false (o.re - R) (o.re + R) (o.im - R) (o.im - r) S ∧
  HasStrip false (o.re - R) (o.re + R) (o.im + r) (o.im + R) S ∧
  HasStrip true (o.im - R) (o.im + R) (o.re - R) (o.re - r) S ∧
  HasStrip true (o.im - R) (o.im + R) (o.re + r) (o.re + R) S

section Square

variable {o : ℂ} {B T L P : Set ℂ}
  (hb : StripCrossing false (o.re - R) (o.re + R) (o.im - R) (o.im - r) B)
  (ht : StripCrossing false (o.re - R) (o.re + R) (o.im + r) (o.im + R) T)
  (hl : StripCrossing true (o.im - R) (o.im + R) (o.re - R) (o.re - r) L)
  (hp : StripCrossing true (o.im - R) (o.im + R) (o.re + r) (o.re + R) P)

include hb ht hl hp

private theorem sides_connected (hr : 0 ≤ r) (hrR : r < R) :
    IsConnected ((B ∪ L) ∪ (T ∪ P)) := by
  have hw : o.re - R < o.re + R := by linarith
  have hy₁ : o.im - R < o.im - r := by linarith
  have hy₂ : o.im + r < o.im + R := by linarith
  have hbl := hb.meets hl hw hy₁ le_rfl (by linarith) le_rfl (by linarith)
  have htp := ht.meets hp hw hy₂ (by linarith) le_rfl (by linarith) le_rfl
  have hbp := hb.meets hp hw hy₁ (by linarith) le_rfl le_rfl (by linarith)
  exact IsConnected.union (hbp.mono (inter_subset_inter subset_union_left subset_union_right))
    (IsConnected.union hbl hb.connected hl.connected)
    (IsConnected.union htp ht.connected hp.connected)

private theorem sides_in_band (hr : 0 ≤ r) (hrR : r < R) :
    (B ∪ L) ∪ (T ∪ P) ⊆ squareRadius o ⁻¹' Icc r R := by
  intro z hz
  change r ≤ max |z.re - o.re| |z.im - o.im| ∧ max |z.re - o.re| |z.im - o.im| ≤ R
  rw [le_max_iff, le_abs, le_abs, max_le_iff, abs_le, abs_le]
  rcases hz with (h | h) | (h | h)
  · have hx : o.re - R ≤ z.re ∧ z.re ≤ o.re + R := hb.along z h
    have hy : o.im - R ≤ z.im ∧ z.im ≤ o.im - r := hb.across z h
    refine ⟨.inr (.inr ?_), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · have hx : o.re - R ≤ z.re ∧ z.re ≤ o.re - r := hl.across z h
    have hy : o.im - R ≤ z.im ∧ z.im ≤ o.im + R := hl.along z h
    refine ⟨.inl (.inr ?_), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · have hx : o.re - R ≤ z.re ∧ z.re ≤ o.re + R := ht.along z h
    have hy : o.im + r ≤ z.im ∧ z.im ≤ o.im + R := ht.across z h
    refine ⟨.inr (.inl ?_), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · have hx : o.re + r ≤ z.re ∧ z.re ≤ o.re + R := hp.across z h
    have hy : o.im - R ≤ z.im ∧ z.im ≤ o.im + R := hp.along z h
    refine ⟨.inl (.inl ?_), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Restrict the test continuum to the closed square annulus and choose
the face it reaches at its outer endpoint. -/
private theorem sides_meet_test (hr : 0 ≤ r) (hrR : r < R)
    {C : Set ℂ} (hC : FrameTest (squareRadius o) r R C) :
    (((B ∪ L) ∪ (T ∪ P)) ∩ C).Nonempty := by
  obtain ⟨hk, hc, ⟨x, hx, hxr⟩, y, hy, hyR⟩ := hC
  obtain ⟨A, hA, ha, hac, ⟨u, hu, hu'⟩, v, hv, hv'⟩ :=
    exists_continuum_in_strip hk hc (continuous_squareRadius o) hrR hx hxr hy hyR
  have hsub := hA.trans inter_subset_left
  have hbound : ∀ z ∈ A, |z.re - o.re| ≤ R ∧ |z.im - o.im| ≤ R :=
    fun z hz => max_le_iff.mp (hA hz).2.2
  have h₁ : ∀ z ∈ A, projection false z ∈ Icc (o.re - R) (o.re + R) := by
    intro z hz
    have h := abs_le.mp (hbound z hz).1
    change o.re - R ≤ z.re ∧ z.re ≤ o.re + R
    constructor <;> linarith only [h]
  have h₂ : ∀ z ∈ A, projection true z ∈ Icc (o.im - R) (o.im + R) := by
    intro z hz
    have h := abs_le.mp (hbound z hz).2
    change o.im - R ≤ z.im ∧ z.im ≤ o.im + R
    constructor <;> linarith only [h]
  change max |u.re - o.re| |u.im - o.im| = r at hu'
  change max |v.re - o.re| |v.im - o.im| = R at hv'
  have hx' := abs_le.mp (max_le_iff.mp hu'.le).1
  have hy' := abs_le.mp (max_le_iff.mp hu'.le).2
  rcases le_max_iff.mp hv'.ge with hvx | hvy
  · rcases le_abs.mp hvx with h | h
    · have hi := hp.meets_spanning (by linarith) (by linarith) ha hac.isPreconnected hu hv
        (show u.re ≤ o.re + r by linarith) (show o.re + R ≤ v.re by linarith) h₂
      exact hi.mono (inter_subset_inter (subset_union_right.trans subset_union_right) hsub)
    · have hi := hl.meets_spanning (by linarith) (by linarith) ha hac.isPreconnected hv hu
        (show v.re ≤ o.re - R by linarith) (show o.re - r ≤ u.re by linarith) h₂
      exact hi.mono (inter_subset_inter (subset_union_right.trans subset_union_left) hsub)
  · rcases le_abs.mp hvy with h | h
    · have hi := ht.meets_spanning (by linarith) (by linarith) ha hac.isPreconnected hu hv
        (show u.im ≤ o.im + r by linarith) (show o.im + R ≤ v.im by linarith) h₁
      exact hi.mono (inter_subset_inter (subset_union_left.trans subset_union_right) hsub)
    · have hi := hb.meets_spanning (by linarith) (by linarith) ha hac.isPreconnected hv hu
        (show v.im ≤ o.im - R by linarith) (show o.im - r ≤ u.im by linarith) h₁
      exact hi.mono (inter_subset_inter (subset_union_left.trans subset_union_left) hsub)

end Square

theorem SquareSides.hasFrame {o : ℂ} (h : SquareSides o r R S)
    (hr : 0 ≤ r) (hrR : r < R) : HasFrame (squareRadius o) r R S := by
  obtain ⟨⟨B, hB, hb⟩, ⟨T, hT, ht⟩, ⟨L, hL, hl⟩, P, hP, hp⟩ := h
  exact ⟨(B ∪ L) ∪ (T ∪ P), union_subset (union_subset hB hL) (union_subset hT hP),
    (hb.compact.union hl.compact).union (ht.compact.union hp.compact),
    sides_connected hb ht hl hp hr hrR, sides_in_band hb ht hl hp hr hrR,
    fun _ hC => sides_meet_test hb ht hl hp hr hrR hC⟩

/-- A square frame fits between round radii `r` and `R` if the squared
diameter comparison permits it. The separation conclusion is Euclidean. -/
theorem IsFrame.to_round {o : ℂ} {s : ℝ} (hf : IsFrame (squareRadius o) r s F)
    (hR : 0 ≤ R) (hgap : 2 * s ^ 2 ≤ R ^ 2) :
    IsFrame (fun z => dist z o) r R F := by
  refine ⟨hf.1, hf.2.1, ?_, ?_⟩
  · intro z hz
    have h := hf.2.2.1 hz
    have hsq := pow_le_pow_left₀ (squareRadius_nonneg o z) h.2 2
    exact ⟨h.1.trans (squareRadius_le_dist o z),
      le_of_sq_le_sq (by linarith only [hsq, dist_sq_le_twice_squareRadius_sq o z, hgap]) hR⟩
  · rintro C ⟨hk, hc, ⟨x, hx, hx'⟩, y, hy, hy'⟩
    have hyR := pow_le_pow_left₀ hR hy' 2
    have hs : s ≤ squareRadius o y := le_of_sq_le_sq
      (by linarith only [hyR, dist_sq_le_twice_squareRadius_sq o y, hgap])
      (squareRadius_nonneg o y)
    exact hf.2.2.2 C ⟨hk, hc, ⟨x, hx, (squareRadius_le_dist o x).trans hx'⟩, y, hy, hs⟩

/-- In particular the radii `2r, 3r` of the surrounding-frame argument
allow a construction using four strips. -/
theorem SquareSides.round_frame {o : ℂ} (hr : 0 < r)
    (h : SquareSides o (2 * r) (21 * r / 10) S) :
    HasFrame (fun z => dist z o) (2 * r) (3 * r) S := by
  obtain ⟨F, hF, hf⟩ := h.hasFrame (by linarith) (by linarith)
  exact ⟨F, hF, hf.to_round (by linarith) (by nlinarith [sq_nonneg r])⟩

end Peres
