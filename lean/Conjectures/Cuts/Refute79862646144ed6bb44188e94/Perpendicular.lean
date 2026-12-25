import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Crossings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Perpendicular crossings of a rectangle meet

The argument works directly on products of fine chains. If the compacta
are disjoint, compare the two coordinates of each pair of points by two
integer signs A and B. On every sufficiently small product cell either A
or B is constant. Adding A times the increment of B along the edges then
gives zero around each cell. The boundary values force a nonzero total.

The proof below uses induction along arbitrarily fine chains twice, so no
polygonal approximation or path parametrization of a continuum is needed.
-/

open Set Metric

namespace Peres

/-- A predicate preserved by every sufficiently short step along a connected
set propagates from any one point to all its points. -/
theorem chain_induction {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : IsPreconnected K) {ε : ℝ} (hε : 0 < ε) (P : X → Prop)
    (step : ∀ x ∈ K, ∀ y ∈ K, dist x y < ε → P x → P y)
    {x : X} (hx : x ∈ K) (hp : P x) : ∀ y ∈ K, P y := by
  intro y hy
  by_contra hn
  let U := ⋃ z ∈ K ∩ {u | P u}, ball z ε
  let V := ⋃ z ∈ K ∩ {u | ¬ P u}, ball z ε
  have hu : IsOpen U := isOpen_biUnion fun _ _ => isOpen_ball
  have hv : IsOpen V := isOpen_biUnion fun _ _ => isOpen_ball
  have hcov : K ⊆ U ∪ V := by
    intro z hz
    by_cases h : P z
    · exact .inl (mem_iUnion₂.mpr ⟨z, ⟨hz, h⟩, mem_ball_self hε⟩)
    · exact .inr (mem_iUnion₂.mpr ⟨z, ⟨hz, h⟩, mem_ball_self hε⟩)
  obtain ⟨z, hz, hzu, hzv⟩ := hK U V hu hv hcov
    ⟨x, hx, mem_iUnion₂.mpr ⟨x, ⟨hx, hp⟩, mem_ball_self hε⟩⟩
    ⟨y, hy, mem_iUnion₂.mpr ⟨y, ⟨hy, hn⟩, mem_ball_self hε⟩⟩
  obtain ⟨u, ⟨hu', hpu⟩, hdu⟩ := mem_iUnion₂.mp hzu
  obtain ⟨v, ⟨hv', hnv⟩, hdv⟩ := mem_iUnion₂.mp hzv
  have huz : dist u z < ε := (dist_comm u z).trans_lt (mem_ball.mp hdu)
  exact hnv (step z hz v hv' (mem_ball.mp hdv) (step u hu' z hz huz hpu))

private def Flat (a b c d : ℤ) : Prop := a = b ∧ a = c ∧ a = d

/-- The discrete boundary calculation. The potential at each successive
horizontal vertex is the sum of A times increments of B up to that vertex.
On the right edge this potential has the increments of B, although it
vanishes at both ends. -/
private theorem impossible_boundary {K L : Set ℂ} (hc : IsPreconnected K)
    (hd : IsPreconnected L) {ε : ℝ} (hε : 0 < ε) (A B : ℂ → ℂ → ℤ)
    {x₀ x₁ y₀ y₁ : ℂ} (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K) (hy₀ : y₀ ∈ L) (hy₁ : y₁ ∈ L)
    (ha₀ : ∀ w ∈ L, A x₀ w = 0) (ha₁ : ∀ w ∈ L, A x₁ w = 1)
    (hb₀ : ∀ z ∈ K, B z y₀ = 1) (hb₁ : ∀ z ∈ K, B z y₁ = 0)
    (hflat : ∀ z ∈ K, ∀ z' ∈ K, dist z z' < ε → ∀ w ∈ L, ∀ w' ∈ L, dist w w' < ε →
      Flat (A z w) (A z' w) (A z w') (A z' w') ∨
      Flat (B z w) (B z' w) (B z w') (B z' w')) : False := by
  let P := fun z => ∃ f : ℂ → ℤ, f y₀ = 0 ∧ f y₁ = 0 ∧
    ∀ w ∈ L, ∀ w' ∈ L, dist w w' < ε →
      f w' - f w = A z w * (B z w' - B z w)
  have hstart : P x₀ := by
    refine ⟨fun _ => 0, rfl, rfl, ?_⟩
    intro w hw w' _ _
    simp [ha₀ w hw]
  have hstep : ∀ z ∈ K, ∀ z' ∈ K, dist z z' < ε → P z → P z' := by
    rintro z hz z' hz' hzz ⟨f, h₀, h₁, hf⟩
    let g := fun w => f w + A z w * (B z' w - B z w)
    refine ⟨g, ?_, ?_, ?_⟩
    · simp [g, h₀, hb₀ z hz, hb₀ z' hz']
    · simp [g, h₁, hb₁ z hz, hb₁ z' hz']
    · intro w hw w' hw' hww
      have h := hf w hw w' hw' hww
      unfold g
      rcases hflat z hz z' hz' hzz w hw w' hw' hww with ⟨h₁, h₂, _⟩ | ⟨h₁, h₂, h₃⟩
      · rw [← h₁, ← h₂]
        linarith only [h]
      · rw [← h₂] at h
        rw [← h₁, ← h₂, ← h₃]
        simpa using h
  obtain ⟨f, h₀, h₁, hf⟩ := chain_induction hc hε P hstep hx₀ hstart x₁ hx₁
  have hend : ∀ w ∈ L, f w = B x₁ w - 1 := by
    refine chain_induction hd hε (fun w => f w = B x₁ w - 1) ?_ hy₀ ?_
    · intro w hw w' hw' hww he
      have h := hf w hw w' hw' hww
      rw [ha₁ w hw, one_mul] at h
      linarith only [he, h]
    · simp [h₀, hb₀ x₁ hx₁]
  have h := hend y₁ hy₁
  rw [h₁, hb₁ x₁ hx₁] at h
  norm_num at h

/-- Ties can occur at a corner. Count a tie as positive precisely at t. -/
private noncomputable def signAt (t a b : ℝ) : ℤ :=
  if b < a ∨ (a = b ∧ a = t) then 1 else 0

private theorem signAt_one {t a b : ℝ} (h : b < a) : signAt t a b = 1 :=
  ite_eq_left (.inl h)

private theorem signAt_zero {t a b : ℝ} (h : a < b) : signAt t a b = 0 :=
  ite_eq_right fun he => he.elim h.not_gt (fun e => h.ne e.1)

private theorem signAt_flat (t : ℝ) {a a' b b' ε : ℝ} (hε : 0 < ε)
    (ha : |a - a'| < ε) (hb : |b - b'| < ε) (hsep : 2 * ε ≤ |a - b|) :
    Flat (signAt t a b) (signAt t a' b) (signAt t a b') (signAt t a' b') := by
  obtain ⟨ha₁, ha₂⟩ := abs_lt.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_lt.mp hb
  unfold Flat
  rcases le_abs.mp hsep with h | h
  · rw [signAt_one (show b < a by linarith), signAt_one (show b < a' by linarith),
      signAt_one (show b' < a by linarith), signAt_one (show b' < a' by linarith)]
    exact ⟨rfl, rfl, rfl⟩
  · rw [signAt_zero (show a < b by linarith), signAt_zero (show a' < b by linarith),
      signAt_zero (show a < b' by linarith), signAt_zero (show a' < b' by linarith)]
    exact ⟨rfl, rfl, rfl⟩

private theorem separated_coordinates {K L : Set ℂ} (hk : IsCompact K) (hl : IsCompact L)
    (hne : K.Nonempty) (hne' : L.Nonempty) (hdis : ¬ (K ∩ L).Nonempty) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, ∀ w ∈ L,
      2 * ε ≤ |z.re - w.re| ∨ 2 * ε ≤ |z.im - w.im| := by
  let f := fun s : ℂ × ℂ => max |s.1.re - s.2.re| |s.1.im - s.2.im|
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmin⟩ :=
    (hk.prod hl).exists_isMinOn (hne.prod hne') hf.continuousOn
  have hpos : 0 < f (a, b) := by
    by_cases h : a.re = b.re
    · have hi : a.im ≠ b.im := fun he => hdis ⟨b, (Complex.ext h he) ▸ ha, hb⟩
      exact lt_max_of_lt_right (abs_pos.mpr (sub_ne_zero.mpr hi))
    · exact lt_max_of_lt_left (abs_pos.mpr (sub_ne_zero.mpr h))
  refine ⟨f (a, b) / 2, half_pos hpos, ?_⟩
  intro z hz w hw
  rw [show 2 * (f (a, b) / 2) = f (a, b) by ring]
  exact le_max_iff.mp (show f (a, b) ≤ f (z, w) from
    hmin (show (z, w) ∈ K ×ˢ L from ⟨hz, hw⟩))

/-- A horizontal continuum and a vertical continuum meet if each spans
the full projection of the other in the indicated direction. They may
extend beyond the rectangle in their own crossing directions. -/
theorem perpendicular_intersection {K L : Set ℂ} (hk : IsCompact K) (hc : IsPreconnected K)
    (hl : IsCompact L) (hd : IsPreconnected L) {x₀ x₁ y₀ y₁ : ℂ}
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K) (hy₀ : y₀ ∈ L) (hy₁ : y₁ ∈ L)
    (hwidth : x₀.re < x₁.re) (hheight : y₀.im < y₁.im)
    (hx : ∀ w ∈ L, x₀.re ≤ w.re ∧ w.re ≤ x₁.re)
    (hy : ∀ z ∈ K, y₀.im ≤ z.im ∧ z.im ≤ y₁.im) : (K ∩ L).Nonempty := by
  by_contra hdis
  obtain ⟨ε, hε, hsep⟩ := separated_coordinates hk hl ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ hdis
  let A := fun z w : ℂ => signAt x₁.re z.re w.re
  let B := fun z w : ℂ => signAt y₀.im z.im w.im
  refine impossible_boundary hc hd hε A B hx₀ hx₁ hy₀ hy₁ ?_ ?_ ?_ ?_ ?_
  · intro w hw
    exact ite_eq_right fun e => e.elim (not_lt.mpr (hx w hw).1) (fun h => hwidth.ne h.2)
  · intro w hw
    rcases (hx w hw).2.eq_or_lt with e | h
    · exact ite_eq_left (.inr ⟨e.symm, rfl⟩)
    · exact signAt_one h
  · intro z hz
    rcases (hy z hz).1.eq_or_lt with e | h
    · exact ite_eq_left (.inr ⟨e.symm, e.symm⟩)
    · exact signAt_one h
  · intro z hz
    exact ite_eq_right fun e => e.elim (not_lt.mpr (hy z hz).2)
      (fun h => hheight.ne (h.2.symm.trans h.1))
  · intro z hz z' _ hzz w hw w' _ hww
    rw [Complex.dist_eq] at hzz hww
    rcases hsep z hz w hw with hr | hi
    · exact .inl (signAt_flat x₁.re hε ((Complex.abs_re_le_norm (z - z')).trans_lt hzz)
        ((Complex.abs_re_le_norm (w - w')).trans_lt hww) hr)
    · exact .inr (signAt_flat y₀.im hε ((Complex.abs_im_le_norm (z - z')).trans_lt hzz)
        ((Complex.abs_im_le_norm (w - w')).trans_lt hww) hi)

/-- The same rectangle, with its other pair of faces designated. -/
def RationalRectangle.perpendicular (R : RationalRectangle) : RationalRectangle :=
  ⟨!R.vertical, R.c, R.d, R.a, R.b, R.hcd, R.hab⟩

@[simp] theorem RationalRectangle.perpendicular_perpendicular (R : RationalRectangle) :
    R.perpendicular.perpendicular = R := by
  cases R
  simp [RationalRectangle.perpendicular]

private theorem horizontal_vertical_inter {R : RationalRectangle} {S T : Set ℂ}
    (hr : R.vertical = false) (h : HasCrossing R S) (k : HasCrossing R.perpendicular T) :
    (S ∩ T).Nonempty := by
  obtain ⟨K, hK, hk, hc, hbox, ⟨x₀, hx₀, hx⟩, x₁, hx₁, hx'⟩ := h
  obtain ⟨L, hL, hl, hd, hbox', ⟨y₀, hy₀, hy⟩, y₁, hy₁, hy'⟩ := k
  simp only [RationalRectangle.region, RationalRectangle.level, RationalRectangle.perpendicular,
    hr, Bool.not_false, Bool.not_true, projection, Bool.false_eq_true, ite_false, ite_true,
    mem_ofPred_eq] at hx hx' hy hy' hbox hbox'
  refine Set.Nonempty.mono (inter_subset_inter hK hL)
    (perpendicular_intersection hk hc.isPreconnected hl hd.isPreconnected
      hx₀ hx₁ hy₀ hy₁ ?_ ?_ ?_ ?_)
  · rw [hx, hx']
    exact Rat.cast_lt.mpr R.hab
  · rw [hy, hy']
    exact Rat.cast_lt.mpr R.hcd
  · intro w hw
    rw [hx, hx']
    exact (hbox' hw).2
  · intro z hz
    rw [hy, hy']
    exact (hbox hz).2

theorem HasCrossing.inter_nonempty {R : RationalRectangle} {S T : Set ℂ}
    (h : HasCrossing R S) (k : HasCrossing R.perpendicular T) : (S ∩ T).Nonempty := by
  cases hr : R.vertical with
  | false => exact horizontal_vertical_inter hr h k
  | true =>
    rw [inter_comm]
    apply horizontal_vertical_inter (R := R.perpendicular) _ k
    · rwa [RationalRectangle.perpendicular_perpendicular]
    · simp [RationalRectangle.perpendicular, hr]

end Peres
