import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Crossings
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# A countable family of cubic conformal deformations

Normalize a diameter of a compact set to the segment from 0 to 1. The
vertical width is then at most 1. In the equality case the vertical
diameter is unique, since its endpoints have equal real part and no pair
of points can be farther apart. Let `c` be the real part of a top point.
The map `z ↦ z + t (z-c)^3` increases the horizontal separation of 0 and
1 and decreases the vertical separation of every maximizing pair.
Compactness makes the strict comparison uniform for sufficiently small
positive `t`. This argument needs no regularity of the support function.

We also control the complex divided difference, extended across the
diagonal. Its nonvanishing on the square of any fixed compact disk is an
open condition on the coefficients, as is a strict width comparison.
-/

noncomputable section
open Set TopologicalSpace MeasureTheory Metric

namespace Peres

private theorem isOpen_forall_pairs {X : Type*} [TopologicalSpace X]
    {K : Set ℂ} (hK : IsCompact K) (P : X → ℂ → ℂ → Prop)
    (hP : IsOpen {s : X × ℂ × ℂ | P s.1 s.2.1 s.2.2}) :
    IsOpen {x : X | ∀ z ∈ K, ∀ w ∈ K, P x z w} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hsub : ({x} : Set X) ×ˢ (K ×ˢ K) ⊆ {s : X × ℂ × ℂ | P s.1 s.2.1 s.2.2} := by
    rintro ⟨a, z, w⟩ ⟨ha, hz, hw⟩
    obtain rfl : a = x := ha
    exact hx z hz w hw
  obtain ⟨U, V, hU, _, hxU, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (hK.prod hK) hP hsub
  refine ⟨U, ?_, hU, hxU (mem_singleton x)⟩
  intro a ha z hz w hw
  exact hUV (show (a, z, w) ∈ U ×ˢ V from ⟨ha, hKV ⟨hz, hw⟩⟩)

namespace Cubic

/-- Complex scaling, complex origin, real centre of the cubic, and real time. -/
abbrev Parameters := ℂ × ℂ × ℝ × ℝ

def affine (p : Parameters) (z : ℂ) : ℂ := p.1 * (z - p.2.1)

def stretch (c t : ℝ) (z : ℂ) : ℂ := z + (t : ℂ) * (z - (c : ℂ)) ^ 3

def transform (p : Parameters) (z : ℂ) : ℂ :=
  stretch p.2.2.1 p.2.2.2 (affine p z)

theorem continuous_transform (p : Parameters) : Continuous (transform p) := by
  unfold transform stretch affine
  fun_prop

/-- The divided difference, polynomial in both points even on the diagonal. -/
def secant (p : Parameters) (z w : ℂ) : ℂ :=
  let u := affine p z - (p.2.2.1 : ℂ)
  let v := affine p w - (p.2.2.1 : ℂ)
  p.1 * (1 + (p.2.2.2 : ℂ) * (u ^ 2 + u * v + v ^ 2))

theorem sub_eq_secant (p : Parameters) (z w : ℂ) :
    transform p z - transform p w = (z - w) * secant p z w := by
  unfold transform stretch secant
  dsimp only
  rw [← mul_assoc (z - w) p.1]
  rw [show (z - w) * p.1 = affine p z - affine p w by unfold affine; ring]
  ring

theorem hasDerivAt_transform (p : Parameters) (z : ℂ) :
    HasDerivAt (transform p) (secant p z z) z := by
  have ha : HasDerivAt (affine p) p.1 z := by
    simpa only [affine, mul_one] using! ((hasDerivAt_id' z).sub_const p.2.1).const_mul p.1
  have hd := ha.add (((ha.sub_const (p.2.2.1 : ℂ)).fun_pow 3).const_mul (p.2.2.2 : ℂ))
  convert hd using 1
  · rfl
  unfold secant
  norm_num
  ring

def RegularOn (p : Parameters) (D : Set ℂ) : Prop :=
  ∀ z ∈ D, ∀ w ∈ D, secant p z w ≠ 0

theorem RegularOn.injOn {p : Parameters} {D : Set ℂ} (hp : RegularOn p D) :
    InjOn (transform p) D := by
  intro z hz w hw he
  have h := sub_eq_secant p z w
  rw [he, sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right (hp z hz w hw))

theorem RegularOn.deriv_ne_zero {p : Parameters} {D : Set ℂ} (hp : RegularOn p D)
    {z : ℂ} (hz : z ∈ D) : deriv (transform p) z ≠ 0 := by
  rw [(hasDerivAt_transform p z).deriv]
  exact hp z hz z hz

private theorem exists_dist_bounds {D : Set ℂ} (hD : IsCompact D) (hne : D.Nonempty)
    {F : ℂ → ℂ} {f : ℂ × ℂ → ℝ} (hf : Continuous f)
    (hpos : ∀ s ∈ D ×ˢ D, 0 < f s)
    (he : ∀ z w : ℂ, dist (F z) (F w) = dist z w * f (z, w)) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ ∀ z ∈ D, ∀ w ∈ D,
      dist z w * l ≤ dist (F z) (F w) ∧ dist (F z) (F w) ≤ dist z w * u := by
  obtain ⟨a, ha, hmin⟩ :=
    (hD.prod hD).exists_isMinOn (hne.prod hne) hf.continuousOn
  obtain ⟨b, hb, hmax⟩ :=
    (hD.prod hD).exists_isMaxOn (hne.prod hne) hf.continuousOn
  refine ⟨f a, f b, hpos _ ha, hmin hb, ?_⟩
  intro z hz w hw
  have hzw : (z, w) ∈ D ×ˢ D := ⟨hz, hw⟩
  have h₁ : f a ≤ f (z, w) := hmin hzw
  have h₂ : f (z, w) ≤ f b := hmax hzw
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_left h₁ dist_nonneg, mul_le_mul_of_nonneg_left h₂ dist_nonneg⟩

/-- A deformation regular on a compact disk is bi-Lipschitz there. -/
theorem RegularOn.dist_bounds {p : Parameters} {D : Set ℂ} (hp : RegularOn p D)
    (hD : IsCompact D) (hne : D.Nonempty) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ ∀ z ∈ D, ∀ w ∈ D,
      dist z w * l ≤ dist (transform p z) (transform p w) ∧
      dist (transform p z) (transform p w) ≤ dist z w * u := by
  apply exists_dist_bounds hD hne (f := fun s : ℂ × ℂ => ‖secant p s.1 s.2‖)
  · apply Continuous.norm
    unfold secant affine
    fun_prop
  · intro s hs
    exact norm_pos_iff.mpr (hp _ hs.1 _ hs.2)
  · intro z w
    rw [Complex.dist_eq, Complex.dist_eq, sub_eq_secant, norm_mul]

theorem isOpen_regularOn {D : Set ℂ} (hD : IsCompact D) :
    IsOpen {p : Parameters | RegularOn p D} := by
  apply isOpen_forall_pairs hD (fun p z w => secant p z w ≠ 0)
  apply isOpen_ne_fun _ continuous_const
  unfold secant affine
  fun_prop

/-- A specified horizontal separation exceeds every vertical separation. -/
def Wider (p : Parameters) (K : Set ℂ) (x y : ℂ) : Prop :=
  ∀ z ∈ K, ∀ w ∈ K, (transform p z).im - (transform p w).im <
    (transform p y).re - (transform p x).re

theorem isOpen_wider {K : Set ℂ} (hK : IsCompact K) (x y : ℂ) :
    IsOpen {p : Parameters | Wider p K x y} := by
  apply isOpen_forall_pairs hK (fun p z w => (transform p z).im - (transform p w).im <
    (transform p y).re - (transform p x).re)
  apply isOpen_lt <;> unfold transform stretch affine <;> fun_prop

private theorem re_eq_of_im_gap {z w : ℂ} (h : ‖z - w‖ ≤ 1) (hi : 1 ≤ z.im - w.im) :
    z.re = w.re := by
  have him : (z - w).im = 1 := le_antisymm ((Complex.im_le_norm _).trans h) hi
  have hn : ‖z - w‖ = 1 := le_antisymm h (him.ge.trans (Complex.im_le_norm _))
  have he := Complex.sq_norm (z - w)
  rw [Complex.normSq_apply, hn, him] at he
  have hsq : (z - w).re * (z - w).re = 0 := by linarith
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hsq)

private theorem cube_im_of_re_eq {z : ℂ} {c : ℝ} (hz : z.re = c) :
    ((z - (c : ℂ)) ^ 3).im = -z.im ^ 3 := by
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_im, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re, hz]
  ring

private theorem stretch_gap (c t : ℝ) :
    (stretch c t 1).re - (stretch c t 0).re = 1 + t * ((1 - c) ^ 3 - (0 - c) ^ 3) := by
  simp only [stretch, pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re, Complex.one_re,
    Complex.one_im, Complex.zero_re, Complex.zero_im]
  ring

private theorem stretch_im (c t : ℝ) (z : ℂ) :
    (stretch c t z).im = z.im + t * ((z - (c : ℂ)) ^ 3).im := by
  simp only [stretch, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    zero_mul, add_zero]

private theorem exists_stretch_interval {L : Set ℂ} (hL : IsCompact L)
    (hne : L.Nonempty) (hdiam : ∀ z ∈ L, ∀ w ∈ L, ‖z - w‖ ≤ 1) :
    ∃ (c : ℝ) (U : Set ℝ), IsOpen U ∧ 0 ∈ U ∧
      ∀ t ∈ U, 0 < t → ∀ z ∈ L, ∀ w ∈ L,
        (stretch c t z).im - (stretch c t w).im < (stretch c t 1).re - (stretch c t 0).re := by
  obtain ⟨u, hu, htop⟩ := hL.exists_isMaxOn hne Complex.continuous_im.continuousOn
  let c := u.re
  let slope (z w : ℂ) := ((z - (c : ℂ)) ^ 3).im - ((w - (c : ℂ)) ^ 3).im
  let gain := (1 - c) ^ 3 - (0 - c) ^ 3
  have hcubic : StrictMono (fun t : ℝ => t ^ 3) := (show Odd 3 from ⟨1, rfl⟩).strictMono_pow
  have hgain : 0 < gain := sub_pos.mpr (hcubic (sub_lt_sub_right zero_lt_one c))
  -- At a pair with full vertical separation, its horizontal coordinates
  -- both equal c. The slope of the vertical separation is strictly negative.
  have hcritical : ∀ z ∈ L, ∀ w ∈ L, 1 ≤ z.im - w.im → slope z w < gain := by
    intro z hz w hw hzw
    have huw : 1 ≤ u.im - w.im := hzw.trans (sub_le_sub_right (htop hz) _)
    have hwc : w.re = c := (re_eq_of_im_gap (hdiam u hu w hw) huw).symm
    have hzc := (re_eq_of_im_gap (hdiam z hz w hw) hzw).trans hwc
    have hlt : w.im < z.im := by linarith
    have hpow := hcubic hlt
    unfold slope
    rw [cube_im_of_re_eq hzc, cube_im_of_re_eq hwc]
    exact (sub_neg.mpr (neg_lt_neg hpow)).trans hgain
  -- Either the strict inequality already holds or the first-order gain
  -- has a strict margin. The disjunction is open uniformly on L × L.
  let P := fun (t : ℝ) (z w : ℂ) =>
    z.im - w.im + t * slope z w < 1 + t * gain ∨ slope z w < gain
  let U := {t | ∀ z ∈ L, ∀ w ∈ L, P t z w}
  have hopen : IsOpen U := by
    apply isOpen_forall_pairs hL P
    unfold P slope
    rw [Set.ofPred_or]
    apply IsOpen.union <;> apply isOpen_lt <;> fun_prop
  refine ⟨c, U, hopen, ?_, ?_⟩
  · intro z hz w hw
    rcases lt_or_ge (z.im - w.im) 1 with hlt | hge
    · exact .inl (by simpa using hlt)
    · exact .inr (hcritical z hz w hw hge)
  · intro t ht hpos z hz w hw
    have hle : z.im - w.im ≤ 1 := (Complex.im_le_norm (z - w)).trans (hdiam z hz w hw)
    have hmain : z.im - w.im + t * slope z w < 1 + t * gain :=
      (ht z hz w hw).elim id fun hs => add_lt_add_of_le_of_lt hle (mul_lt_mul_of_pos_left hs hpos)
    rw [stretch_im, stretch_im, stretch_gap]
    unfold slope gain at hmain
    linarith only [hmain]

/-- Arbitrarily small perturbations after normalizing a diameter suffice.
The set `D` may be any compact disk containing the two complete traces. -/
theorem exists_wider_parameters {K D : Set ℂ} (hk : IsCompact K) (hnt : K.Nontrivial)
    (hD : IsCompact D) : ∃ x ∈ K, ∃ y ∈ K, ∃ p, RegularOn p D ∧ Wider p K x y := by
  have hdist : Continuous (fun v : ℂ × ℂ => dist v.1 v.2) :=
    continuous_fst.dist continuous_snd
  obtain ⟨⟨y, x⟩, ⟨hy, hx⟩, hmax⟩ :=
    (hk.prod hk).exists_isMaxOn (hnt.nonempty.prod hnt.nonempty) hdist.continuousOn
  have hpair : ∀ z ∈ K, ∀ w ∈ K, ‖z - w‖ ≤ ‖y - x‖ := by
    intro z hz w hw
    rw [← Complex.dist_eq, ← Complex.dist_eq]
    exact hmax (show (z, w) ∈ K ×ˢ K from ⟨hz, hw⟩)
  have hpos : 0 < ‖y - x‖ := by
    obtain ⟨u, hu, v, hv, huv⟩ := hnt
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr huv)).trans_le (hpair u hu v hv)
  have hne := norm_pos_iff.mp hpos
  let N := fun z : ℂ => (y - x)⁻¹ * (z - x)
  have hN : Continuous N := by unfold N; fun_prop
  have hNx : N x = 0 := by simp [N]
  have hNy : N y = 1 := by simp [N, hne]
  have hdiam : ∀ z ∈ N '' K, ∀ w ∈ N '' K, ‖z - w‖ ≤ 1 := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    unfold N
    rw [← mul_sub, sub_sub_sub_cancel_right, norm_mul, norm_inv, inv_mul_eq_div]
    exact (div_le_one hpos).mpr (hpair z hz w hw)
  obtain ⟨c, U, hU, h0, hstretch⟩ :=
    exists_stretch_interval (hk.image hN) (hnt.nonempty.image N) hdiam
  let p := fun t : ℝ => ((y - x)⁻¹, x, c, t)
  have hp : Continuous p := by unfold p; fun_prop
  have hreg : RegularOn (p 0) D := by
    intro z _ w _
    simp [secant, p, hne]
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp
    (hU.inter ((isOpen_regularOn hD).preimage hp)) 0 ⟨h0, hreg⟩
  have ht := hsub (show ε / 2 ∈ ball (0 : ℝ) ε by
    rw [mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  refine ⟨x, hx, y, hy, p (ε / 2), ht.2, ?_⟩
  intro z hz w hw
  have h := hstretch _ ht.1 (half_pos hε) _ (mem_image_of_mem N hz) _ (mem_image_of_mem N hw)
  rw [← hNy, ← hNx] at h
  exact h

/-- Both complex parameters have rational real and imaginary coordinates. -/
abbrev RationalParameters := (ℚ × ℚ) × (ℚ × ℚ) × ℚ × ℚ

def rationalComplex : ℚ × ℚ → ℂ :=
  Complex.equivRealProdCLM.symm ∘ Prod.map (Rat.cast : ℚ → ℝ) (Rat.cast : ℚ → ℝ)

def parameters : RationalParameters → Parameters :=
  Prod.map rationalComplex (Prod.map rationalComplex (Prod.map Rat.cast Rat.cast))

theorem denseRange_parameters : DenseRange parameters := by
  have hq : DenseRange (Rat.cast : ℚ → ℝ) := Rat.denseRange_cast
  have hc : DenseRange rationalComplex :=
    Complex.equivRealProdCLM.symm.surjective.denseRange.comp (hq.prodMap hq)
      Complex.equivRealProdCLM.symm.continuous
  exact hc.prodMap (hc.prodMap (hq.prodMap hq))

theorem exists_wider_index {K D : Set ℂ} (hk : IsCompact K) (hnt : K.Nontrivial)
    (hD : IsCompact D) :
    ∃ n : RationalParameters, RegularOn (parameters n) D ∧
      ∃ x ∈ K, ∃ y ∈ K, Wider (parameters n) K x y := by
  obtain ⟨x, hx, y, hy, p, hr, hw⟩ := exists_wider_parameters hk hnt hD
  obtain ⟨n, hn, hn'⟩ := denseRange_parameters.exists_mem_open
    ((isOpen_regularOn hD).inter (isOpen_wider hk x y)) ⟨p, hr, hw⟩
  exact ⟨n, hn, x, hx, y, hy, hn'⟩

end Cubic

/-- The designated horizontal crossing has length strictly greater than the height. -/
def RationalRectangle.IsLongHorizontal (R : RationalRectangle) : Prop :=
  R.vertical = false ∧ R.d - R.c < R.b - R.a

theorem exists_long_crossing_of_width {K : Set ℂ} (hk : IsCompact K)
    (hc : IsPreconnected K) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    (hgap : ∀ z ∈ K, ∀ w ∈ K, z.im - w.im < y.re - x.re) :
    ∃ R : RationalRectangle, R.IsLongHorizontal ∧ HasCrossing R K := by
  obtain ⟨u, hu, hmax⟩ := hk.exists_isMaxOn ⟨x, hx⟩ Complex.continuous_im.continuousOn
  obtain ⟨v, hv, hmin⟩ := hk.exists_isMinOn ⟨x, hx⟩ Complex.continuous_im.continuousOn
  let δ := (y.re - x.re - (u.im - v.im)) / 5
  have hδ : 0 < δ := div_pos (sub_pos.mpr (hgap u hu v hv)) (by norm_num)
  obtain ⟨a, hxa, ha⟩ := exists_rat_btwn (show x.re < x.re + δ from lt_add_of_pos_right _ hδ)
  obtain ⟨b, hb, hby⟩ := exists_rat_btwn (show y.re - δ < y.re from sub_lt_self _ hδ)
  obtain ⟨c, h', hcv⟩ := exists_rat_btwn (show v.im - δ < v.im from sub_lt_self _ hδ)
  obtain ⟨d, hud, hd⟩ := exists_rat_btwn (show u.im < u.im + δ from lt_add_of_pos_right _ hδ)
  have hcd : (c : ℝ) < d := hcv.trans_le (hmin hu) |>.trans hud
  have hlong : (d : ℝ) - c < (b : ℝ) - a := by
    unfold δ at ha hb h' hd hδ
    linarith
  have hab : (a : ℝ) < b := sub_pos.mp ((sub_pos.mpr hcd).trans hlong)
  let R : RationalRectangle := ⟨false, a, b, c, d, Rat.cast_lt.mp hab, Rat.cast_lt.mp hcd⟩
  obtain ⟨L, hL, hlk, hlc, hla, hlb⟩ :=
    exists_continuum_in_strip hk hc Complex.continuous_re hab hx hxa.le hy hby.le
  refine ⟨R, ⟨rfl, ?_⟩, L, hL.trans inter_subset_left, hlk, hlc, ?_, hla, hlb⟩
  · change d - c < b - a
    apply (Rat.cast_lt (K := ℝ)).mp
    rwa [Rat.cast_sub, Rat.cast_sub]
  · intro z hz
    exact ⟨(hL hz).2, hcv.le.trans (hmin (hL hz).1), (hmax (hL hz).1).trans hud.le⟩

theorem hasContinuum_image_iff {K : Set ℂ} (hk : IsCompact K) {F : ℂ → ℂ}
    (hf : Continuous F) (hi : InjOn F K) :
    HasContinuum (F '' K) ↔ HasContinuum K := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have he := (hf.comp (continuous_subtype_val (p := fun z => z ∈ K))).isClosedEmbedding
    (fun z w h => Subtype.ext (hi z.property w.property h))
  have h := he.isEmbedding.isTotallyDisconnected_range
  rw [range_comp, Subtype.range_val, totallyDisconnectedSpace_subtype_iff] at h
  rw [← not_iff_not, not_hasContinuum_iff (hk.image hf), not_hasContinuum_iff hk]
  exact h

/-- All data are drawn from one fixed countable family. -/
structure LongCrossingData where
  coefficients : Cubic.RationalParameters
  radius : ℕ
  rect : RationalRectangle
  deriving Countable

namespace LongCrossingData

def map (d : LongCrossingData) := Cubic.transform (Cubic.parameters d.coefficients)

def disk (d : LongCrossingData) := closedBall (0 : ℂ) ((d.radius : ℝ) + 1)

/-- Both traces must stay one unit inside the disk of regularity. -/
def inner (d : LongCrossingData) := closedBall (0 : ℂ) (d.radius : ℝ)

theorem inner_subset_disk (d : LongCrossingData) : d.inner ⊆ d.disk :=
  closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one)

def Valid (d : LongCrossingData) : Prop :=
  Cubic.RegularOn (Cubic.parameters d.coefficients) d.disk ∧ d.rect.IsLongHorizontal

def Occurs (d : LongCrossingData) (S T : Set ℂ) : Prop :=
  S ⊆ d.inner ∧ T ⊆ d.inner ∧ HasCrossing d.rect (d.map '' S ∩ d.map '' T)

theorem continuous_map (d : LongCrossingData) : Continuous d.map :=
  Cubic.continuous_transform _

theorem Valid.injOn {d : LongCrossingData} (h : d.Valid) : InjOn d.map d.disk :=
  h.1.injOn

theorem Valid.deriv_ne_zero {d : LongCrossingData} (h : d.Valid) {z : ℂ} (hz : z ∈ d.disk) :
    deriv d.map z ≠ 0 := h.1.deriv_ne_zero hz

theorem Valid.dist_bounds {d : LongCrossingData} (h : d.Valid) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ ∀ z ∈ d.disk, ∀ w ∈ d.disk,
      dist z w * l ≤ dist (d.map z) (d.map w) ∧ dist (d.map z) (d.map w) ≤ dist z w * u :=
  h.1.dist_bounds (isCompact_closedBall _ _) ⟨0, mem_closedBall_self (Nat.cast_add_one_pos _).le⟩

theorem isClosed_occurs_inter_range {X T : Type*} [TopologicalSpace X]
    [TopologicalSpace T] [CompactSpace T] {f g : X → T → ℂ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (d : LongCrossingData) :
    IsClosed {x : X | d.Occurs (range (f x)) (range (g x))} := by
  have hsub : ∀ F : X → T → ℂ, Continuous (Function.uncurry F) →
      IsClosed {x : X | range (F x) ⊆ d.inner} := by
    intro F hF
    simp_rw [Set.range_subset_iff, Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_closedBall.preimage (hF.uncurry_right t)
  have hm := isClosed_hasCrossing_inter_range (f := fun x => d.map ∘ f x)
    (g := fun x => d.map ∘ g x) (d.continuous_map.comp hf) (d.continuous_map.comp hg) d.rect
  simp_rw [Set.range_comp] at hm
  exact (hsub f hf).inter ((hsub g hg).inter hm)

end LongCrossingData

/-- The common continuum event is exactly a countable union of fixed long
crossings after injective cubic deformations on fixed disks. -/
theorem hasContinuum_iff_exists_long_crossing {S T : Set ℂ}
    (hs : IsCompact S) (ht : IsCompact T) :
    HasContinuum (S ∩ T) ↔ ∃ d : LongCrossingData, d.Valid ∧ d.Occurs S T := by
  constructor
  · rintro ⟨K, hK, hk, hc, hnt⟩
    obtain ⟨M, hM⟩ := (hs.union ht).exists_bound_of_continuousOn (continuousOn_id (α := ℂ))
    obtain ⟨m, hm⟩ := exists_nat_gt M
    have hbound : S ∪ T ⊆ closedBall (0 : ℂ) (m : ℝ) :=
      fun z hz => mem_closedBall_zero_iff.mpr ((hM z hz).trans hm.le)
    obtain ⟨n, hn, x, hx, y, hy, hwide⟩ :=
      Cubic.exists_wider_index hk (Set.not_subsingleton_iff.mp hnt)
        (isCompact_closedBall (0 : ℂ) ((m : ℝ) + 1))
    let F := Cubic.transform (Cubic.parameters n)
    have hf : Continuous F := Cubic.continuous_transform _
    have hgap : ∀ z ∈ F '' K, ∀ w ∈ F '' K, z.im - w.im < (F y).re - (F x).re := by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
      exact hwide z hz w hw
    obtain ⟨R, hr, L, hL, hrest⟩ := exists_long_crossing_of_width (hk.image hf)
      (hc.isPreconnected.image _ hf.continuousOn) (mem_image_of_mem F hx) (mem_image_of_mem F hy)
      hgap
    refine ⟨⟨n, m, R⟩, ⟨hn, hr⟩, subset_union_left.trans hbound, subset_union_right.trans hbound,
      L, ?_, hrest⟩
    exact hL.trans (subset_inter (image_mono (hK.trans inter_subset_left))
      (image_mono (hK.trans inter_subset_right)))
  · rintro ⟨d, hd, hs', ht', hcross⟩
    have hsD := hs'.trans d.inner_subset_disk
    have htD := ht'.trans d.inner_subset_disk
    have hc := hcross.hasContinuum
    rw [← hd.injOn.image_inter hsD htD] at hc
    exact (hasContinuum_image_iff (hs.inter ht) d.continuous_map
      (hd.injOn.mono (inter_subset_left.trans hsD))).mp hc

theorem measure_hasContinuum_pos_iff_exists_long_crossing {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S T : X → Set ℂ) (hs : ∀ x, IsCompact (S x)) (ht : ∀ x, IsCompact (T x)) :
    0 < μ {x | HasContinuum (S x ∩ T x)} ↔
      ∃ d : LongCrossingData, d.Valid ∧ 0 < μ {x | d.Occurs (S x) (T x)} := by
  let E := fun d : {d : LongCrossingData // d.Valid} =>
    {x | d.val.Occurs (S x) (T x)}
  have he : {x | HasContinuum (S x ∩ T x)} = ⋃ d, E d := by
    ext x
    rw [mem_iUnion, mem_ofPred_eq, hasContinuum_iff_exists_long_crossing (hs x) (ht x)]
    exact ⟨fun ⟨d, hd, h⟩ => ⟨⟨d, hd⟩, h⟩, fun ⟨d, h⟩ => ⟨d.val, d.property, h⟩⟩
  rw [he]
  constructor
  · intro h
    obtain ⟨d, hd⟩ := exists_measure_pos_of_not_measure_iUnion_null h.ne'
    exact ⟨d.val, d.property, hd⟩
  · rintro ⟨d, hd, h⟩
    exact h.trans_le (measure_mono (subset_iUnion E ⟨d, hd⟩))

end Peres
end
