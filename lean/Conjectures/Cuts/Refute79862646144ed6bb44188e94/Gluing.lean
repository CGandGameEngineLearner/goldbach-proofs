import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Perpendicular

/-!
# Gluing finitely many crossings

The first two bounds of a strip refer to its direction of crossing and
the last two to its transverse direction. Adjacent strips are joined by a
quarter-turned copy inside their overlap. A connector may project beyond
both sides, as it can first be restricted to a smaller strip.

For any aspect ratio strictly greater than one, the final theorem gives
a finite layout of copies all at the same arbitrarily small scale. Its
deterministic conclusion holds for any set containing the prescribed
crossings.
-/

open Set

namespace Peres

/-- A specific compact witness for an axis-aligned rectangle over the reals. -/
structure StripCrossing (v : Bool) (a b c d : ℝ) (K : Set ℂ) : Prop where
  compact : IsCompact K
  connected : IsConnected K
  along : ∀ z ∈ K, projection v z ∈ Icc a b
  across : ∀ z ∈ K, projection (!v) z ∈ Icc c d
  start : ∃ x ∈ K, projection v x = a
  finish : ∃ y ∈ K, projection v y = b

def HasStrip (v : Bool) (a b c d : ℝ) (S : Set ℂ) : Prop :=
  ∃ K ⊆ S, StripCrossing v a b c d K

theorem hasCrossing_iff_hasStrip {R : RationalRectangle} {S : Set ℂ} :
    HasCrossing R S ↔ HasStrip R.vertical R.a R.b R.c R.d S := by
  constructor
  · rintro ⟨K, hK, hk, hc, hbox, he, hf⟩
    exact ⟨K, hK, hk, hc, fun z hz => (hbox hz).1, fun z hz => (hbox hz).2, he, hf⟩
  · rintro ⟨K, hK, hk, hc, ha, hb, he, hf⟩
    exact ⟨K, hK, hk, hc, fun z hz => ⟨ha z hz, hb z hz⟩, he, hf⟩

variable {v : Bool} {a b c d e f s t : ℝ} {S T K L : Set ℂ}

/-- Any other continuum spanning the transverse coordinate while staying
between the two designated faces meets this crossing. -/
theorem StripCrossing.meets_spanning (h : StripCrossing v a b c d K)
    (hab : a < b) (hcd : c < d) (hl : IsCompact L) (hp : IsPreconnected L)
    {u w : ℂ} (hu : u ∈ L) (hw : w ∈ L)
    (hlo : projection (!v) u ≤ c) (hhi : d ≤ projection (!v) w)
    (hbox : ∀ z ∈ L, projection v z ∈ Icc a b) : (K ∩ L).Nonempty := by
  obtain ⟨x, hx, hxa⟩ := h.start
  obtain ⟨y, hy, hyb⟩ := h.finish
  have hxy : projection v x < projection v y := hxa.trans_lt (hab.trans_eq hyb.symm)
  have huw : projection (!v) u < projection (!v) w := hlo.trans_lt (hcd.trans_le hhi)
  have h₁ : ∀ z ∈ L, projection v x ≤ projection v z ∧ projection v z ≤ projection v y := by
    rw [hxa, hyb]
    exact hbox
  have h₂ : ∀ z ∈ K, projection (!v) u ≤ projection (!v) z ∧
      projection (!v) z ≤ projection (!v) w :=
    fun z hz => Icc_subset_Icc hlo hhi (h.across z hz)
  cases v
  · exact perpendicular_intersection h.compact h.connected.isPreconnected hl hp
      hx hy hu hw hxy huw h₁ h₂
  · rw [inter_comm]
    exact perpendicular_intersection hl hp h.compact h.connected.isPreconnected
      hu hw hx hy huw hxy h₂ h₁

theorem StripCrossing.meets (h : StripCrossing v a b c d K)
    (k : StripCrossing (!v) e f s t L) (hab : a < b) (hcd : c < d)
    (has : a ≤ s) (htb : t ≤ b) (hec : e ≤ c) (hdf : d ≤ f) :
    (K ∩ L).Nonempty := by
  obtain ⟨u, hu, hue⟩ := k.start
  obtain ⟨w, hw, hwf⟩ := k.finish
  refine h.meets_spanning hab hcd k.compact k.connected.isPreconnected hu hw
    (hue.trans_le hec) (hdf.trans_eq hwf.symm) ?_
  intro z hz
  have hz' := k.across z hz
  rw [Bool.not_not] at hz'
  exact Icc_subset_Icc has htb hz'

theorem HasStrip.mono (h : HasStrip v a b c d S) (hst : S ⊆ T) :
    HasStrip v a b c d T := by
  obtain ⟨K, hK, hk⟩ := h
  exact ⟨K, hK.trans hst, hk⟩

theorem HasStrip.widen (h : HasStrip v a b c d S) (hsc : s ≤ c) (hdt : d ≤ t) :
    HasStrip v a b s t S := by
  obtain ⟨K, hK, hk⟩ := h
  exact ⟨K, hK, hk.compact, hk.connected, hk.along,
    fun z hz => Icc_subset_Icc hsc hdt (hk.across z hz), hk.start, hk.finish⟩

theorem HasStrip.restrict (h : HasStrip v a b c d S) (ha : a ≤ s) (hst : s < t) (hb : t ≤ b) :
    HasStrip v s t c d S := by
  obtain ⟨K, hK, hk⟩ := h
  obtain ⟨x, hx, hxa⟩ := hk.start
  obtain ⟨y, hy, hyb⟩ := hk.finish
  obtain ⟨L, hL, hl, hc, he, hf⟩ := exists_continuum_in_strip hk.compact
    hk.connected.isPreconnected (continuous_projection v) hst hx (hxa.trans_le ha)
      hy (hb.trans_eq hyb.symm)
  exact ⟨L, (hL.trans inter_subset_left).trans hK, hl, hc,
    fun z hz => (hL hz).2, fun z hz => hk.across z (hL hz).1, he, hf⟩

/-- Glue two longitudinal crossings by a perpendicular crossing in their
overlap. The connector is first cut back to the common transverse strip. -/
theorem HasStrip.glue {a' b' : ℝ} (h : HasStrip v a b c d S)
    (h' : HasStrip v a' b' c d S) (bridge : HasStrip (!v) e f s t S)
    (haa : a ≤ a') (hbb : b ≤ b') (has : a' ≤ s) (hst : s < t) (htb : t ≤ b)
    (hec : e ≤ c) (hcd : c < d) (hdf : d ≤ f) : HasStrip v a b' c d S := by
  obtain ⟨K, hK, hk⟩ := h
  obtain ⟨L, hL, hl⟩ := h'
  obtain ⟨M, hM, hm⟩ := bridge.restrict hec hcd hdf
  have hab : a' < b := has.trans_lt (hst.trans_le htb)
  have hkm := hk.meets hm (haa.trans_lt hab) hcd (haa.trans has) htb le_rfl le_rfl
  have hlm := hl.meets hm (hab.trans_le hbb) hcd has (htb.trans hbb) le_rfl le_rfl
  have hkl : (L ∩ (K ∪ M)).Nonempty :=
    hlm.mono (inter_subset_inter_right L subset_union_right)
  refine ⟨L ∪ (K ∪ M), union_subset hL (union_subset hK hM),
    hl.compact.union (hk.compact.union hm.compact),
    IsConnected.union hkl hl.connected (IsConnected.union hkm hk.connected hm.connected),
    ?_, ?_, ?_, ?_⟩
  · rintro z (hz | hz | hz)
    · exact Icc_subset_Icc haa le_rfl (hl.along z hz)
    · exact Icc_subset_Icc le_rfl hbb (hk.along z hz)
    · have hp := hm.across z hz
      rw [Bool.not_not] at hp
      exact Icc_subset_Icc (haa.trans has) (htb.trans hbb) hp
  · rintro z (hz | hz | hz)
    · exact hl.across z hz
    · exact hk.across z hz
    · exact hm.along z hz
  · obtain ⟨z, hz, he⟩ := hk.start
    exact ⟨z, .inr (.inl hz), he⟩
  · obtain ⟨z, hz, he⟩ := hl.finish
    exact ⟨z, .inl hz, he⟩

/-- A layout of `n+1` translated identical rectangles and `n` quarter-turned
copies. The longitudinal step is half the excess of width over height.
Each connector starts at the left edge of the overlap. -/
def StripLayout (v : Bool) (a c w h : ℝ) (n : ℕ) (S : Set ℂ) : Prop :=
  let step := (w - h) / 2
  (∀ i : ℕ, i ≤ n → HasStrip v (a + i * step) (a + i * step + w) c (c + h) S) ∧
  (∀ i : ℕ, i < n → HasStrip (!v) (c - step) (c - step + w)
    (a + (i + 1 : ℝ) * step) (a + (i + 1 : ℝ) * step + h) S)

theorem StripLayout.crossing {w h : ℝ} {n : ℕ} (hl : StripLayout v a c w h n S)
    (hh : 0 < h) (hw : h < w) :
    HasStrip v a (a + n * ((w - h) / 2) + w) c (c + h) S := by
  induction n with
  | zero => simpa using hl.1 0 le_rfl
  | succ n ih =>
    have hprev := ih ⟨fun i hi => hl.1 i (Nat.le_succ_of_le hi),
      fun i hi => hl.2 i (Nat.lt_succ_of_lt hi)⟩
    have hlast := hl.1 (n + 1) le_rfl
    have hbridge := hl.2 n (Nat.lt_succ_self n)
    rw [Nat.cast_succ] at hlast ⊢
    have hmul := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (half_pos (sub_pos.mpr hw)).le
    exact hprev.glue hlast hbridge (by linarith) (by linarith) le_rfl
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- The same scale controls all the pieces. It can be made arbitrarily
small, including relative to the radius of any fixed bounding disk. -/
theorem exists_strip_layout (v : Bool) {w h a b c d ε : ℝ} (hh : 0 < h) (hw : h < w)
    (hab : a < b) (hcd : c < d) (hε : 0 < ε) :
    ∃ (n : ℕ) (r : ℝ), 0 < r ∧ r < ε ∧ r * h < d - c ∧
      (n : ℝ) * ((r * w - r * h) / 2) + r * w = b - a ∧
      ∀ S : Set ℂ, StripLayout v a ((c + d - r * h) / 2) (r * w) (r * h) n S →
        HasStrip v a b c d S := by
  let step := (w - h) / 2
  have hs : 0 < step := half_pos (sub_pos.mpr hw)
  let η := min ε ((d - c) / h)
  have hη : 0 < η := lt_min hε (div_pos (sub_pos.mpr hcd) hh)
  obtain ⟨n, hn⟩ := exists_nat_gt (((b - a) / η) / step)
  let W := (n : ℝ) * step + w
  have hW : 0 < W := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) hs.le)
    (hh.trans hw)
  let r := (b - a) / W
  have hr : 0 < r := div_pos (sub_pos.mpr hab) hW
  have hsmall : r < η := by
    apply (div_lt_iff₀ hW).mpr
    rw [mul_comm]
    apply (div_lt_iff₀ hη).mp
    exact ((div_lt_iff₀ hs).mp hn).trans (lt_add_of_pos_right _ (hh.trans hw))
  have hrh : r * h < d - c :=
    (lt_div_iff₀ hh).mp (hsmall.trans_le (min_le_right _ _))
  have hlen : (n : ℝ) * ((r * w - r * h) / 2) + r * w = b - a := by
    calc
      _ = r * W := by unfold W step; ring
      _ = b - a := div_mul_cancel₀ _ hW.ne'
  refine ⟨n, r, hr, hsmall.trans_le (min_le_left _ _), hrh, hlen, ?_⟩
  intro S hS
  have hcross := hS.crossing (mul_pos hr hh) (mul_lt_mul_of_pos_left hw hr)
  rw [add_assoc a, hlen, add_sub_cancel] at hcross
  exact hcross.widen (by linarith) (by linarith)

noncomputable section

/-- The direction of a placed copy and the lower bounds of its two coordinates. -/
structure Placement where
  direction : Bool
  start : ℝ
  base : ℝ

namespace Placement

def anchor (p : Placement) : ℂ :=
  if p.direction then (p.base : ℂ) + p.start * Complex.I else (p.start : ℂ) + p.base * Complex.I

theorem anchor_along (p : Placement) : projection p.direction p.anchor = p.start := by
  rcases p with ⟨_ | _, a, c⟩ <;> simp [anchor, projection]

theorem anchor_across (p : Placement) : projection (!p.direction) p.anchor = p.base := by
  rcases p with ⟨_ | _, a, c⟩ <;> simp [anchor, projection]

/-- Translate and rescale a horizontal crossing with first coordinate
starting at `a` and second coordinate in `[c,d]`. Use a positive quarter-turn
for a vertical placement, taking the upper left corner as the anchor. -/
def copy (p : Placement) (a c d r : ℝ) (z : ℂ) : ℂ :=
  if p.direction then
    ((p.base + r * (d - z.im) : ℝ) : ℂ) + (p.start + r * (z.re - a) : ℝ) * Complex.I
  else
    ((p.start + r * (z.re - a) : ℝ) : ℂ) + (p.base + r * (z.im - c) : ℝ) * Complex.I

theorem copy_affine (p : Placement) (a c d r : ℝ) :
    ∃ α β : ℂ, ‖α‖ = |r| ∧ ∀ z, p.copy a c d r z = α * z + β := by
  refine ⟨if p.direction then (r : ℂ) * Complex.I else (r : ℂ), p.copy a c d r 0, ?_, ?_⟩
  · split <;> simp [Complex.norm_real, Real.norm_eq_abs]
  · intro z
    rcases p with ⟨_ | _, A, C⟩ <;> apply Complex.ext <;> simp [copy] <;> ring

theorem copy_dist (p : Placement) (a c d r : ℝ) (z w : ℂ) :
    dist (p.copy a c d r z) (p.copy a c d r w) = |r| * dist z w := by
  obtain ⟨α, β, ha, hf⟩ := p.copy_affine a c d r
  rw [hf, hf, Complex.dist_eq, Complex.dist_eq, add_sub_add_right_eq_sub,
    ← mul_sub, norm_mul, ha]

theorem copy_along (p : Placement) (a c d r : ℝ) (z : ℂ) :
    projection p.direction (p.copy a c d r z) = p.start + r * (z.re - a) := by
  rcases p with ⟨_ | _, A, C⟩ <;> simp [copy, projection]

theorem copy_across (p : Placement) (a c d r : ℝ) (z : ℂ) :
    projection (!p.direction) (p.copy a c d r z) =
      p.base + r * (if p.direction then d - z.im else z.im - c) := by
  rcases p with ⟨_ | _, A, C⟩ <;> simp [copy, projection]

theorem copy_crossing (p : Placement) {r : ℝ} (hr : 0 < r)
    (h : HasStrip false a b c d S) :
    HasStrip p.direction p.start (p.start + r * (b - a)) p.base (p.base + r * (d - c))
      (p.copy a c d r '' S) := by
  obtain ⟨K, hK, hk⟩ := h
  have hcont : Continuous (p.copy a c d r) := by
    obtain ⟨α, β, _, h⟩ := p.copy_affine a c d r
    rw [funext h]
    fun_prop
  refine ⟨p.copy a c d r '' K, image_mono hK, hk.compact.image hcont,
    hk.connected.image _ hcont.continuousOn, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [copy_along]
    have hza : a ≤ z.re ∧ z.re ≤ b := hk.along z hz
    exact ⟨le_add_of_nonneg_right (mul_nonneg hr.le (sub_nonneg.mpr hza.1)),
      by exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hza.2 a) hr.le) _⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [copy_across]
    have hzc : c ≤ z.im ∧ z.im ≤ d := hk.across z hz
    have hm : (if p.direction then d - z.im else z.im - c) ∈ Icc 0 (d - c) := by
      split <;> constructor <;> linarith
    exact ⟨le_add_of_nonneg_right (mul_nonneg hr.le hm.1),
      by exact add_le_add_right (mul_le_mul_of_nonneg_left hm.2 hr.le) _⟩
  · obtain ⟨x, hx, he⟩ := hk.start
    change x.re = a at he
    exact ⟨_, mem_image_of_mem _ hx, by simp [copy_along, he]⟩
  · obtain ⟨y, hy, he⟩ := hk.finish
    change y.re = b at he
    exact ⟨_, mem_image_of_mem _ hy, by simp [copy_along, he]⟩

end Placement

/-- One finite family of direct similarities suffices. The original sets
may vary independently from one placement to the next. All anchors lie
in the target rectangle, and the common scale can be arbitrarily small. -/
theorem exists_finite_placements (v : Bool) {a b c d A B C D ε : ℝ}
    (hh : c < d) (hw : d - c < b - a) (hab : A < B) (hcd : C < D) (hε : 0 < ε) :
    ∃ (r : ℝ) (P : Set Placement), 0 < r ∧ r < ε ∧ P.Finite ∧
      (∀ p ∈ P, projection v p.anchor ∈ Icc A B ∧ projection (!v) p.anchor ∈ Icc C D) ∧
      ∀ S : Set ℂ, (∀ p ∈ P, ∃ K : Set ℂ, HasStrip false a b c d K ∧ p.copy a c d r '' K ⊆ S) →
        HasStrip v A B C D S := by
  have hw' := (sub_pos.mpr hh).trans hw
  have hη := lt_min hε (div_pos (sub_pos.mpr hcd) hw')
  obtain ⟨n, r, hr, hrη, hrh, hlen, hdone⟩ :=
    exists_strip_layout v (sub_pos.mpr hh) hw hab hcd hη
  have hrw := (lt_div_iff₀ hw').mp (hrη.trans_le (min_le_right _ _))
  let step := (r * (b - a) - r * (d - c)) / 2
  let base := (C + D - r * (d - c)) / 2
  let main := fun i : ℕ => Placement.mk v (A + i * step) base
  let join := fun i : ℕ => Placement.mk (!v) (base - step) (A + (i + 1 : ℝ) * step)
  let P := (main '' Iic n) ∪ (join '' Iio n)
  have hs : 0 < step := half_pos (sub_pos.mpr (mul_lt_mul_of_pos_left hw hr))
  have hbound : ∀ i : ℕ, i ≤ n → A + i * step ∈ Icc A B := by
    intro i hi
    have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hs.le
    have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hs.le
    change n * step + r * (b - a) = B - A at hlen
    exact ⟨le_add_of_nonneg_right h₁, by linarith [mul_pos hr hw']⟩
  refine ⟨r, P, hr, hrη.trans_le (min_le_left _ _),
    ((finite_Iic n).image main).union ((finite_Iio n).image join), ?_, ?_⟩
  · rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · refine ⟨((main i).anchor_along).symm ▸ hbound i hi, ?_⟩
      change projection (!(main i).direction) (main i).anchor ∈ _
      rw [Placement.anchor_across]
      change base ∈ Icc C D
      unfold base
      constructor <;> linarith [mul_pos hr (sub_pos.mpr hh)]
    · constructor
      · have he := (join i).anchor_across
        change projection (!!v) (join i).anchor = A + (i + 1 : ℝ) * step at he
        rw [Bool.not_not] at he
        rw [he, ← Nat.cast_succ]
        exact hbound (i + 1) hi
      · change projection (join i).direction (join i).anchor ∈ _
        rw [Placement.anchor_along]
        change base - step ∈ Icc C D
        unfold base step
        constructor <;> linarith [mul_pos hr hw']
  · intro S hS
    apply hdone S
    constructor
    · intro i hi
      obtain ⟨K, hk, hK⟩ := hS (main i) (.inl ⟨i, hi, rfl⟩)
      exact ((main i).copy_crossing hr hk).mono hK
    · intro i hi
      obtain ⟨K, hk, hK⟩ := hS (join i) (.inr ⟨i, hi, rfl⟩)
      exact ((join i).copy_crossing hr hk).mono hK

end

end Peres
