import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M05Edge

/-!
ShaAV EdgeCollisionV port part 6/20 (6 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.WBT ===
/-!
# Common metric geometry of WBT lattices

These spaces allow nonzero distance with zero gaps in both directions,
as may occur under ultralimits with loss of second moment.

Main consequences of sorting contraction:

* order closedness, monotone convergence;
* rectangle law (`dist_inf_sup`, `halfChord_sort`);
* monotonicity of interpolation (`chord_mono`);
* L¹/L² comparison (`d1_le`, `dist_sq_cap`) and hence
  strict length on the tight part;
* in cones, square norm valuation, pairing supermodular.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter
open scoped Topology unitInterval

section
variable {X : Type*} [WBT X] {x y z w : X}

lemma dist_sq_cut (x y z : X) :
    dist (x ⊓ z) (y ⊓ z) ^ 2 + dist (x ⊔ z) (y ⊔ z) ^ 2 ≤ dist x y ^ 2 := by
  simpa using dist_sq_sort x z y z

instance : SortMetric X where
  dist_sq_chain {x y z} hx hy := by
    simpa only [inf_of_le_left hx, sup_of_le_right hx, inf_of_le_right hy, sup_of_le_left hy]
      using dist_sq_cut x z y
  dist_inf_right_le x y z :=
    le_of_sq_le_sq
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (dist_sq_cut x y z)) dist_nonneg
  dist_sup_right_le x y z :=
    le_of_sq_le_sq
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (dist_sq_cut x y z)) dist_nonneg

instance : TopologicalLattice X := SortMetric.topo
instance : OrderClosedTopology X := SortMetric.closed
instance : SupConvergenceClass X := SortMetric.supConvergence
instance : InfConvergenceClass X := SortMetric.infConvergence

/-- Choice of joins and meets, if needed. -/
abbrev WBT.cond (X : Type*) [WBT X] : ConditionallyCompleteLattice X :=
  letI : Nonempty X := ⟨0⟩
  SortMetric.cond

lemma cross_nonneg (hx : x ≤ y) (hz : z ≤ w) : 0 ≤ cross x y z w := by
  have h := dist_sq_sort x y w z
  rw [inf_eq_left.mpr hx, sup_eq_right.mpr hx,
    inf_eq_right.mpr hz, sup_eq_left.mpr hz] at h
  unfold OAI.NumberTheory.Transcendence.Schanuel.CAT.cross
  linarith

lemma pair_mono_diff (hx : x ≤ y) (hz : z ≤ w) :
    pair y z - pair x z ≤ pair y w - pair x w := by
  have h := cross_nonneg hx hz
  rw [cross_eq] at h
  linarith

lemma pair_mono_left (hx : x ≤ y) (hz : 0 ≤ z) : pair x z ≤ pair y z := by
  have h := pair_mono_diff hx hz
  simp only [pair_zero_right, sub_self, sub_nonneg] at h
  exact h

lemma pair_mono_right (hx : 0 ≤ x) (hy : y ≤ z) : pair x y ≤ pair x z := by
  rw [pair_comm, pair_comm x]
  exact pair_mono_left hy hx

lemma pair_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ pair x y := by
  simpa using pair_mono_left hx hy

lemma dist_inf_eq_sup (x y : X) : dist (x ⊓ y) x = dist y (x ⊔ y) := by
  apply le_antisymm
  · simpa using dist_inf_left_le x y (x ⊔ y)
  · simpa only [sup_eq_right.mpr (inf_le_right (a := x))] using dist_sup_right_le (x ⊓ y) x y

lemma dist_inf_eq_sup' (x y : X) : dist (x ⊓ y) y = dist x (x ⊔ y) := by
  rw [inf_comm, dist_inf_eq_sup, sup_comm]

/-- A pair and its sort form a rectangle (diagonals in the two orders).
We have equal opposite sides; squared diagonals at least sum of squared sides
(by sorting). So quadrilateral inequality must be exact. Use its proof by CN
to also get the common midpoint. -/
private lemma rectangle (x y : X) :
    dist x y ^ 2 = dist (x ⊓ y) x ^ 2 + dist x (x ⊔ y) ^ 2 ∧
    dist (x ⊓ y) (x ⊔ y) ^ 2 = dist x y ^ 2 ∧
    halfChord (x ⊓ y) (x ⊔ y) = halfChord x y := by
  have h := dist_sq_cut y x x
  rw [inf_comm, sup_comm, inf_idem, sup_idem, dist_comm (x ⊔ y), dist_comm y x] at h
  have h' := dist_sq_chain (show x ⊓ y ≤ x from inf_le_left)
    (show x ≤ x ⊔ y from le_sup_left)
  have p := half_cn x y (halfChord (x ⊓ y) (x ⊔ y))
  rw [dist_comm _ x, dist_comm _ y] at p
  have q := half_cn (x ⊓ y) (x ⊔ y) x
  have r := half_cn (x ⊓ y) (x ⊔ y) y
  rw [dist_comm x (x ⊓ y)] at q
  rw [dist_comm y (x ⊓ y), dist_inf_eq_sup', ← dist_inf_eq_sup] at r
  have n := sq_nonneg (dist (halfChord (x ⊓ y) (x ⊔ y)) (halfChord x y))
  refine ⟨?_, ?_, dist_le_zero.mp (le_of_sq_le_sq ?_ le_rfl)⟩ <;> linarith

lemma dist_sq_rectangle (x y : X) :
    dist x y ^ 2 = dist (x ⊓ y) x ^ 2 + dist x (x ⊔ y) ^ 2 :=
  (rectangle x y).1

lemma dist_inf_sup (x y : X) : dist (x ⊓ y) (x ⊔ y) = dist x y :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (rectangle x y).2.1

lemma halfChord_sort (x y : X) : halfChord (x ⊓ y) (x ⊔ y) = halfChord x y :=
  (rectangle x y).2.2

lemma d1_le (x y : X) : d1 x y ≤ Real.sqrt (rate X) * dist x y := by
  rw [d1_eq_sub, ← dist_inf_sup x y, dist_comm]
  exact (le_abs_self _).trans (abs_len_sub ..)

/-- Modularity even without strict length, via the metric. -/
instance : IsModularLattice X where
  sup_inf_le_assoc_of_le {x} y {z} hx := by
    let u := y ⊓ z
    let a := x ⊔ u
    let b := (x ⊔ y) ⊓ z
    have hu : u ≤ a := le_sup_right
    have ha : a ≤ b :=
      sup_le (le_inf le_sup_left hx) (inf_le_inf le_sup_right le_rfl)
    have ay : a ⊔ y = x ⊔ y := by simp [a, u, sup_assoc]
    have h : dist u b ≤ dist u a := calc
      _ ≤ dist y (x ⊔ y) := dist_inf_right_le ..
      _ = dist (u ⊔ y) (a ⊔ y) := by rw [ay, sup_eq_right.mpr (show u ≤ y from inf_le_left)]
      _ ≤ _ := dist_sup_right_le ..
    have e : a = b := by
      refine dist_le_zero.mp (le_of_sq_le_sq ?_ le_rfl)
      linarith [dist_sq_chain hu ha, pow_le_pow_left₀ dist_nonneg h 2]
    exact e.ge

/-! ## Chords -/

private lemma chord_eqn (x y : X) (t : I) :
    (1 - (t : ℝ)) * dist (chord x y t) x ^ 2 + t * dist (chord x y t) y ^ 2 =
    (1 - (t : ℝ)) * t * dist x y ^ 2 := by
  rw [dist_chord_left, dist_chord_right]
  ring

/-- Ordered pairs remain ordered under interpolation — fixed locus of a contraction. -/
lemma chord_mono (hx : x ≤ z) (hy : y ≤ w) (t : I) :
    chord x y t ≤ chord z w t := by
  let a := chord x y t
  let b := chord z w t
  have h := dist_sq_sort a b x z
  have k := dist_sq_sort a b y w
  rw [inf_eq_left.mpr hx, sup_eq_right.mpr hx] at h
  rw [inf_eq_left.mpr hy, sup_eq_right.mpr hy] at k
  have p := mul_le_mul_of_nonneg_left h (unitInterval.one_minus_nonneg t)
  have q := mul_le_mul_of_nonneg_left k (unitInterval.nonneg t)
  refine inf_eq_left.mp (dist_le_zero.mp (le_of_sq_le_sq ?_ le_rfl))
  linarith only [p, q, chord_eqn x y t, chord_eqn z w t,
    cn x y t (a ⊓ b), cn z w t (a ⊔ b), sq_nonneg (dist (a ⊔ b) (chord z w t))]

lemma geoconvex_Iic (x : X) : Geoconvex (Iic x) :=
  fun _ hy _ hz t => (chord_mono hy hz t).trans_eq (chord_same ..)

lemma geoconvex_Ici (x : X) : Geoconvex (Ici x) := by
  intro y hy z hz t
  change x ≤ _
  simpa using chord_mono hy hz t

lemma geoconvex_Icc (x y : X) : Geoconvex (Icc x y) :=
  fun _ hz _ hw t => ⟨geoconvex_Ici x hz.1 hw.1 t, geoconvex_Iic y hz.2 hw.2 t⟩

lemma projects_inf (x y : X) : Projects (Iic y) x (x ⊓ y) := by
  refine ⟨inf_le_right, ?_⟩
  intro z hz
  have h := dist_sq_cut x z y
  rw [inf_eq_left.mpr hz, sup_eq_right.mpr hz, dist_comm (x ⊔ y), ← dist_inf_eq_sup,
    dist_comm (x ⊓ y) x, add_comm] at h
  exact h

lemma projects_sup (x y : X) : Projects (Ici y) x (x ⊔ y) := by
  refine ⟨le_sup_right, ?_⟩
  intro z hz
  have h := dist_sq_cut x z y
  rw [inf_eq_right.mpr hz, sup_eq_left.mpr hz, dist_inf_eq_sup'] at h
  exact h

lemma InCap.chord {a b : ℝ} (hx : InCap a b x) (hy : InCap a b y) (t : I) :
    InCap a b (chord x y t) :=
  geoconvex_Icc _ _ hx hy t

lemma Capped.chord (hx : Capped x) (hy : Capped y) (t : I) :
    Capped (chord x y t) := by
  obtain ⟨_, _, h, k⟩ := hx.common hy
  exact (h.chord k t).capped

lemma dist_sq_le_of_le {s : ℝ} (h : x ≤ y) (hs : y ≤ shift x s) :
    dist x y ^ 2 ≤ s * (len y - len x) := by
  have p := dist_sq_chain h hs
  rw [dist_sq_shift_right, dist_sq_shift_right, dist_self, dist_comm y x] at p
  linarith

lemma dist_sq_cap {a b : ℝ} (hx : InCap a b x) (hy : InCap a b y) :
    dist x y ^ 2 ≤ (b - a) * d1 x y := by
  rw [d1_eq_sub, ← dist_inf_sup]
  exact dist_sq_le_of_le (inf_le_left.trans le_sup_left) ((hx.sup hy).le_shift (hx.inf hy))

/-! ## Tightness -/

lemma Capped.tight (h : Capped x) : Tight x := subset_closure h

@[simp] lemma tight_anchor (t : ℝ) : Tight (anchor t : X) :=
  (capped_anchor t).tight

@[simp] lemma tight_zero : Tight (0 : X) := capped_zero.tight

lemma isClosed_tight : IsClosed {x : X | Tight x} := isClosed_closure

lemma Tight.shift (hx : Tight x) (s : ℝ) : Tight (shift x s) := by
  refine map_mem_closure (f := fun x => AR.shift x s) (ar_cont_shift continuous_id continuous_const) hx ?_
  exact fun x h => Capped.shift h s

lemma Tight.inf (hx : Tight x) (hy : Tight y) : Tight (x ⊓ y) := by
  refine map_mem_closure₂ (f := (· ⊓ ·)) ?_ hx hy ?_
  · exact continuous_fst.inf continuous_snd
  · exact fun _ h _ k => Capped.inf h k

lemma Tight.sup (hx : Tight x) (hy : Tight y) : Tight (x ⊔ y) := by
  refine map_mem_closure₂ (f := (· ⊔ ·)) ?_ hx hy ?_
  · exact continuous_fst.sup continuous_snd
  · exact fun _ h _ k => Capped.sup h k

lemma geoconvex_capped : Geoconvex {x : X | Capped x} :=
  fun _ h _ k t => Capped.chord h k t

lemma geoconvex_tight : Geoconvex {x : X | Tight x} := geoconvex_capped.closure

lemma Tight.chord (hx : Tight x) (hy : Tight y) (t : I) : Tight (chord x y t) :=
  geoconvex_tight hx hy t

lemma Tight.of_between (hx : Tight x) (hz : Tight z) (h : x ≤ y) (k : y ≤ z) : Tight y := by
  have h' : Tight (x ⊔ y ⊓ z) := by
    refine map_mem_closure₂ (f := fun a b => a ⊔ y ⊓ b) ?_ hx hz ?_
    · exact continuous_fst.sup (continuous_const.inf continuous_snd)
    · intro a ha b hb
      exact Capped.of_between ha (Capped.sup ha hb) le_sup_left (sup_le_sup le_rfl inf_le_right)
  rwa [inf_eq_left.mpr k, sup_eq_right.mpr h] at h'

lemma dist_clip_le (x y : X) (a b : ℝ) :
    dist (clip x a b) (clip y a b) ≤ dist x y :=
  (dist_sup_right_le ..).trans (dist_inf_right_le ..)

lemma continuous_clip :
    Continuous (fun p : X × ℝ × ℝ => clip p.1 p.2.1 p.2.2) := by
  unfold clip
  exact (continuous_fst.inf ((continuous_anchor (X := X)).comp (continuous_snd.comp continuous_snd))).sup
    ((continuous_anchor (X := X)).comp (continuous_fst.comp continuous_snd))

lemma ar_tendsto_clip {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → ℝ} {h : ι → ℝ} {a : X} {b : ℝ} {c : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 c)) :
    Tendsto (fun i => clip (f i) (g i) (h i)) l (𝓝 (clip a b c)) :=
  let hh := (continuous_clip.tendsto _).comp (hf.prodMk_nhds (hg.prodMk_nhds hh))
  hh

lemma ar_cont_clip {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → ℝ} {h : ι → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun i => clip (f i) (g i) (h i)) :=
  let hh := continuous_clip.comp (hf.prodMk (hg.prodMk hh))
  hh

lemma Tight.tendsto_clip (hx : Tight x) :
    Tendsto (fun t => clip x (-t) t) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  filter_upwards [Capped.eventually hy] with t ht
  have d := dist_clip_le x y (-t) t
  rw [ht.clip_eq] at d
  linarith [dist_triangle_right (clip x (-t) t) x y]

lemma Tight.eq_of_d1 (hx : Tight x) (hy : Tight y) (h : d1 x y = 0) : x = y := by
  refine tendsto_nhds_unique hx.tendsto_clip (hy.tendsto_clip.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hab := (neg_nonpos.mpr ht).trans ht
  have g := dist_sq_cap (inCap_clip x hab) (inCap_clip y hab)
  have d : d1 (clip x (-t) t) (clip y (-t) t) = 0 :=
    le_antisymm ((d1_clip_le ..).trans_eq h) (d1_nonneg ..)
  rw [d, mul_zero] at g
  exact (dist_le_zero.mp (le_of_sq_le_sq (by simpa using g) le_rfl)).symm

lemma Tight.eq_of_len (hx : Tight x) (hy : Tight y) (h : x ≤ y) (k : len y ≤ len x) :
    x = y :=
  hx.eq_of_d1 hy ((d1_of_le h).trans (sub_eq_zero.mpr (k.antisymm (len_mono h))))

lemma Tight.le_of_gap (hx : Tight x) (hy : Tight y) (h : gap x y ≤ 0) : x ≤ y :=
  inf_eq_left.mp ((hx.inf hy).eq_of_len hx inf_le_left (sub_nonpos.mp h))

end

@[simp] lemma bt_tight {X : Type*} [BT X] (x : X) : Tight x := BT.tight x

instance {X : Type*} [BT X] : Strict X where
  strictMono_len := fun {x y} h =>
    lt_of_not_ge fun k => h.ne ((bt_tight x).eq_of_len (bt_tight y) h.le k)

/-! ## In a cone -/

section
variable {X : Type*} [WBTCone X] {s : ℝ} {x y z w : X}

def dilIso (hs : 0 < s) : X ≃o X where
  toFun := dil s
  invFun := dil s⁻¹
  left_inv := inv_dil_dil hs
  right_inv := dil_inv_dil hs
  map_rel_iff' := by
    intro x y
    exact ⟨fun h => by simpa [inv_dil_dil hs] using dil_mono s⁻¹ h,
      fun h => dil_mono s h⟩

lemma dil_le_dil_iff (hs : 0 < s) : dil s x ≤ dil s y ↔ x ≤ y :=
  (dilIso hs).le_iff_le

lemma dil_inf (s : ℝ) (x y : X) :
    dil s (x ⊓ y) = dil s x ⊓ dil s y := by
  rcases le_or_gt s 0 with h | h
  · simp [dil_nonpos h]
  · exact (dilIso h).map_inf ..

lemma dil_sup (s : ℝ) (x y : X) :
    dil s (x ⊔ y) = dil s x ⊔ dil s y := by
  rcases le_or_gt s 0 with h | h
  · simp [dil_nonpos h]
  · exact (dilIso h).map_sup ..

lemma dil_clip (hs : 0 ≤ s) (x : X) (a b : ℝ) :
    dil s (clip x a b) = clip (dil s x) (s * a) (s * b) := by
  simp [clip, dil_sup, dil_inf, dil_anchor hs]

lemma gap_dil (hs : 0 ≤ s) (x y : X) :
    gap (dil s x) (dil s y) = s * gap x y := by
  rw [gap_eq, gap_eq, ← dil_inf, len_dil hs, len_dil hs, mul_sub]

lemma d1_dil (hs : 0 ≤ s) (x y : X) :
    d1 (dil s x) (dil s y) = s * d1 x y := by
  simp [d1, gap_dil hs, mul_add]

lemma cadd_sort (x y : X) : cadd (x ⊓ y) (x ⊔ y) = cadd x y := by
  simp only [cadd, halfChord_sort]

lemma cadd_mono (hx : x ≤ z) (hy : y ≤ w) : cadd x y ≤ cadd z w :=
  dil_mono _ (chord_mono hx hy halfTime)

lemma InCap.dil {a b : ℝ} (hx : InCap a b x) (hs : 0 ≤ s) :
    InCap (s * a) (s * b) (dil s x) := by
  unfold InCap
  rw [← dil_anchor hs, ← dil_anchor hs]
  exact ⟨dil_mono s hx.1, dil_mono s hx.2⟩

lemma Capped.dil (hx : Capped x) (s : ℝ) : Capped (dil s x) := by
  rw [← dil_max_zero]
  obtain ⟨_, _, h⟩ := hx.cap
  exact (h.dil (le_max_right ..)).capped

lemma Tight.dil (hx : Tight x) (s : ℝ) : Tight (dil s x) := by
  refine map_mem_closure (f := AR.dil s) (ar_cont_dil continuous_const continuous_id) hx ?_
  exact fun _ h => Capped.dil h s

lemma Capped.cadd (hx : Capped x) (hy : Capped y) : Capped (cadd x y) :=
  (hx.chord hy halfTime).dil 2

lemma Tight.cadd (hx : Tight x) (hy : Tight y) : Tight (cadd x y) :=
  (hx.chord hy halfTime).dil 2

/-- Squared norm satisfies the valuation identity. Compare squared norms of
midpoints using the rectangle law. -/
lemma size_sq_sort (x y : X) :
    size (x ⊓ y) ^ 2 + size (x ⊔ y) ^ 2 = size x ^ 2 + size y ^ 2 := by
  have h : chord (x ⊓ y) (x ⊔ y) halfTime = chord x y halfTime := halfChord_sort x y
  have k := congrArg (fun z => size z ^ 2) h
  rw [size_sq_chord, size_sq_chord, coe_halfTime, dist_inf_sup] at k
  linarith

lemma pair_supermod (x y z : X) :
    pair x z + pair y z ≤ pair (x ⊓ y) z + pair (x ⊔ y) z := by
  have h := dist_sq_sort x y z z
  rw [inf_idem, sup_idem] at h
  unfold pair
  linarith [size_sq_sort x y]

lemma cadd_of_disjoint (h : x ⊓ y = 0) : cadd x y = x ⊔ y := by
  rw [← cadd_sort, h, zero_cadd]

lemma pair_of_disjoint (h : x ⊓ y = 0) : pair x y = 0 := by
  have p := size_sq_sort x y
  rw [h, size_zero, ← cadd_of_disjoint h, size_sq_cadd] at p
  linarith

end
end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.WBT ===

-- === BEGIN OAI.NumberTheory.ShaAV.SF.Edge.Packet ===
/- Modified from ShaFiniteness.Edge.Packet; see also credits in ShaFiniteness. -/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

/-- The two jointly uniform readings (box × offset; digit), on disjoint bits. -/
structure PacketV (u : ParamV) where
  m : Reg (u.Box × u.Γ)
  b : Reg (Fin u.r)
  disj : Disjoint m.bits b.bits

namespace PacketV
variable {u : ParamV} (p : PacketV u)

def tag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (w : TapeBits) : u.Γ :=
  OAI.NumberTheory.ShaFiniteness.tagV q e (p.m w).1 (p.m w).2 (p.b w)

def full : Reg ((u.Box × u.Γ) × Fin u.r) := p.m.prod p.b p.disj

/-- All addresses occupied by the packet. -/
abbrev bits : Finset ℕ := p.full.bits

lemma bits_eq : p.bits = p.m.bits ∪ p.b.bits := rfl

lemma m_subset : p.m.bits ⊆ p.bits := Finset.subset_union_left

lemma b_subset : p.b.bits ⊆ p.bits := Finset.subset_union_right

lemma full_apply (w : TapeBits) : p.full w = (p.m w, p.b w) := rfl

lemma tag_dep (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) : DependsOn (p.tag q e) p.bits := by
  intro x y hxy
  have h := p.full.dep hxy
  rw [full_apply, full_apply, Prod.mk.injEq] at h
  rw [tag, tag, h.1, h.2]

/-- Change the offset register into the tag. -/
def retag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) :
    ((u.Box × u.Γ) × Fin u.r) ≃ u.Box × (u.Γ × Fin u.r) where
  toFun r := (r.1.1, OAI.NumberTheory.ShaFiniteness.tagV q e r.1.1 r.1.2 r.2, r.2)
  invFun s := ((s.1, s.2.1 - OAI.NumberTheory.ShaFiniteness.tagV q e s.1 0 s.2.2), s.2.2)
  left_inv := by intro r; simp [OAI.NumberTheory.ShaFiniteness.tagV]
  right_inv := by intro s; simp [OAI.NumberTheory.ShaFiniteness.tagV]

lemma balanced_retag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) :
    Balanced (fun w => ((p.m w).1, p.tag q e w, p.b w)) :=
  p.full.balanced.equiv (retag q e)

lemma balanced_tag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) : Balanced (p.tag q e) :=
  (p.balanced_retag q e).snd.fst

lemma exists_subset (u : ParamV) {I : Set ℕ} (hI : I.Infinite) :
    ∃ p : PacketV u, ↑p.bits ⊆ I := by
  obtain ⟨b, hb⟩ := Reg.exists_subset ((Nat.card_fin u.r).trans u.r_eq) hI
  have hm : ∃ n : ℕ, Nat.card (u.Box × u.Γ) = 2 ^ n := by
    rw [Nat.card_prod, u.card_Γ, ParamV.Box, Nat.card_fun, Nat.card_fin, Nat.card_fin,
      u.D_dyadic, u.W_dyadic, ← pow_mul, ← pow_mul, ← pow_add]
    exact ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := Reg.exists_subset hm.choose_spec (hI.sdiff b.bits.finite_toSet)
  refine ⟨⟨m, b, Finset.disjoint_left.mpr (fun _ hi => (hm hi).2)⟩, ?_⟩
  rw [bits_eq, Finset.coe_union]
  exact Set.union_subset (hm.trans Set.sdiff_subset) hb

instance : Nonempty (PacketV u) := ⟨(exists_subset u Set.infinite_univ).choose⟩

lemma exists_family (u : ParamV) (ι : Type*) [Countable ι] {I : Set ℕ} (hI : I.Infinite) :
    ∃ p : ι → PacketV u, Pairwise (fun i j => Disjoint (p i).bits (p j).bits) ∧
      ∀ i, ↑(p i).bits ⊆ I := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (ι × ℕ)
  let f (i : ι) (n : ℕ) := ((hI.natEmbedding I) (e (i, n))).1
  have inj {i j : ι} {n m} (h : f i n = f j m) : i = j ∧ n = m :=
    Prod.mk.inj <| he <| (hI.natEmbedding I).injective <| Subtype.ext h
  choose p hp using fun (i : ι) => exists_subset u (Set.infinite_range_of_injective
    (f := f i) (fun _ _ h => (inj h).2))
  refine ⟨p, ?_, fun i => (hp i).trans ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨n, rfl⟩ := hp i hx
    obtain ⟨m, h⟩ := hp j hx'
    exact hij (inj h.symm).1
  · rintro _ ⟨_, rfl⟩
    exact Subtype.property _

end PacketV
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaAV.SF.Edge.Packet ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Edge.Packet ===
section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

structure Packet (u : Param) where
  m : Reg (u.Box × u.Γ)
  b : Reg (Fin u.r)
  disj : Disjoint m.bits b.bits

namespace Packet
variable {u : Param} (p : Packet u)

def tag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (w : TapeBits) : u.Γ :=
  OAI.NumberTheory.ShaFiniteness.tag q e (p.m w).1 (p.m w).2 (p.b w)

def full : Reg ((u.Box × u.Γ) × Fin u.r) := p.m.prod p.b p.disj

/-- All addresses occupied by the packet. -/
abbrev bits : Finset ℕ := p.full.bits

lemma bits_eq : p.bits = p.m.bits ∪ p.b.bits := rfl

lemma m_subset : p.m.bits ⊆ p.bits := Finset.subset_union_left

lemma b_subset : p.b.bits ⊆ p.bits := Finset.subset_union_right

lemma full_apply (w : TapeBits) : p.full w = (p.m w, p.b w) := rfl

lemma tag_dep (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) : DependsOn (p.tag q e) p.bits := by
  intro x y hxy
  have h := p.full.dep hxy
  rw [full_apply, full_apply, Prod.mk.injEq] at h
  rw [tag, tag, h.1, h.2]

/-- Change the offset register into the tag. -/
def retag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) :
    ((u.Box × u.Γ) × Fin u.r) ≃ u.Box × (u.Γ × Fin u.r) where
  toFun r := (r.1.1, OAI.NumberTheory.ShaFiniteness.tag q e r.1.1 r.1.2 r.2, r.2)
  invFun s := ((s.1, s.2.1 - OAI.NumberTheory.ShaFiniteness.tag q e s.1 0 s.2.2), s.2.2)
  left_inv := by intro r; simp [OAI.NumberTheory.ShaFiniteness.tag]
  right_inv := by intro s; simp [OAI.NumberTheory.ShaFiniteness.tag]

lemma balanced_retag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) :
    Balanced (fun w => ((p.m w).1, p.tag q e w, p.b w)) :=
  p.full.balanced.equiv (retag q e)

lemma balanced_tag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) : Balanced (p.tag q e) :=
  (p.balanced_retag q e).snd.fst

lemma exists_subset (u : Param) {I : Set ℕ} (hI : I.Infinite) :
    ∃ p : Packet u, ↑p.bits ⊆ I := by
  obtain ⟨b, hb⟩ := Reg.exists_subset ((Nat.card_fin u.r).trans u.r_eq) hI
  have hm : ∃ n : ℕ, Nat.card (u.Box × u.Γ) = 2 ^ n := by
    rw [Nat.card_prod, u.card_Γ, Param.Box, Nat.card_fun, Nat.card_fin, Nat.card_fin,
      u.D_dyadic, u.W_dyadic, ← pow_mul, ← pow_mul, ← pow_add]
    exact ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := Reg.exists_subset hm.choose_spec (hI.sdiff b.bits.finite_toSet)
  refine ⟨⟨m, b, Finset.disjoint_left.mpr (fun _ hi => (hm hi).2)⟩, ?_⟩
  rw [bits_eq, Finset.coe_union]
  exact Set.union_subset (hm.trans Set.sdiff_subset) hb

instance : Nonempty (Packet u) := ⟨(exists_subset u Set.infinite_univ).choose⟩

lemma exists_disjoint (u : Param) (S : Finset ℕ) : ∃ p : Packet u, Disjoint p.bits S := by
  obtain ⟨p, hp⟩ := exists_subset u S.finite_toSet.infinite_compl
  exact ⟨p, Finset.disjoint_left.mpr (fun _ hi => hp hi)⟩

lemma exists_family (u : Param) (ι : Type*) [Countable ι] {I : Set ℕ} (hI : I.Infinite) :
    ∃ p : ι → Packet u, Pairwise (fun i j => Disjoint (p i).bits (p j).bits) ∧
      ∀ i, ↑(p i).bits ⊆ I := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (ι × ℕ)
  let f (i : ι) (n : ℕ) := ((hI.natEmbedding I) (e (i, n))).1
  have inj {i j : ι} {n m} (h : f i n = f j m) : i = j ∧ n = m :=
    Prod.mk.inj <| he <| (hI.natEmbedding I).injective <| Subtype.ext h
  choose p hp using fun (i : ι) => exists_subset u (Set.infinite_range_of_injective
    (f := f i) (fun _ _ h => (inj h).2))
  refine ⟨p, ?_, fun i => (hp i).trans ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨n, rfl⟩ := hp i hx
    obtain ⟨m, h⟩ := hp j hx'
    exact hij (inj h.symm).1
  · rintro _ ⟨_, rfl⟩
    exact Subtype.property _

end Packet
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Edge.Packet ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Rare.Middle ===
/-!
# Two bit pairs and common disagreement

A balanced bit pair of disagreement at most 2p can use a middle bit to
realize two pairs of disagreement exactly p. All such pairs are conjugate
by gates.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

lemma exists_prob_between {p q r : TapeBits → Prop}
    (lp : Local p) (lq : Local q) (lr : Local r) (h : p ≤ q)
    (hp : prob p ≤ prob r) (hq : prob r ≤ prob q) :
    ∃ c, Local c ∧ p ≤ c ∧ c ≤ q ∧ prob c = prob r := by
  classical
  obtain ⟨B,d⟩ := lp.prod (lq.prod lr)
  obtain ⟨u,e⟩ := (Reg.raw B).factor d
  let P x := (u x).1
  let Q x := (u x).2.1
  let R x := (u x).2.2
  let s := Reg.raw B
  have ep : p = fun w => P (s w) := congrArg (fun z w => (z w).1) e
  have eq : q = fun w => Q (s w) := congrArg (fun z w => (z w).2.1) e
  have er : r = fun w => R (s w) := congrArg (fun z w => (z w).2.2) e
  rw [ep, eq] at h ⊢
  rw [ep, er] at hp
  rw [eq, er] at hq
  rw [er]
  have inc : (Finset.univ.filter P) ⊆ Finset.univ.filter Q := by
    intro x
    obtain ⟨w,rfl⟩ := s.surjective x
    simpa using h w
  rw [s.balanced.prob_eq_frac, s.balanced.prob_eq_frac, frac_card, frac_card,
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos), Nat.cast_le] at hp hq
  obtain ⟨C,hC1,hC2,card⟩ := Finset.exists_subsuperset_card_eq inc hp hq
  refine ⟨_, s.isLocal.map (· ∈ C), fun w hw => hC1 (by simpa),
    fun w hw => by simpa using hC2 hw, ?_⟩
  rw [s.balanced.prob_eq_frac (· ∈ C), s.balanced.prob_eq_frac, frac_card, frac_card]
  simp [card]

namespace Balanced
variable {r s r' s' : TapeBits → Bool}

lemma prob_bit (hr : Balanced r) (i : Bool) : prob (fun w => r w = i) = 1 / 2 := by
  rw [hr.prob_eq, Nat.card_eq_fintype_card]
  simp

private lemma prob_off (hr : Balanced r) (hs : Balanced s) (i : Bool) :
    prob (fun w => r w = i ∧ ¬ s w = i) = prob (fun w => r w ≠ s w) / 2 := by
  have h := prob_split (fun w => r w = i) (fun w => s w = i)
  have k := prob_split (fun w => s w = i) (fun w => r w = i)
  rw [hr.prob_bit] at h
  rw [hs.prob_bit, prob_congr (fun _ => and_comm)] at k
  have e (w) : r w ≠ s w ↔ (r w = i ∧ ¬ s w = i) ∨ (s w = i ∧ ¬ r w = i) := by
    cases i <;> cases r w <;> cases s w <;> decide
  rw [prob_congr e, prob_or (fun _ h1 h2 => h2.2 h1.1)]
  linarith

lemma prob_joint_bit (hr : Balanced r) (hs : Balanced s) (i j : Bool) :
    prob (fun w => r w = i ∧ s w = j) =
    if i = j then 1 / 2 - prob (fun w => r w ≠ s w) / 2
    else prob (fun w => r w ≠ s w) / 2 := by
  split
  next h =>
    subst j
    rw [eq_sub_iff_add_eq, ← prob_off hr hs i, prob_split, hr.prob_bit]
  next h =>
    rw [← prob_off hr hs i]
    refine prob_congr fun w => and_congr Iff.rfl ?_
    cases i <;> cases j <;> cases s w <;> simp_all

lemma exists_gate_bit (hr : Balanced r) (hs : Balanced s)
    (hr' : Balanced r') (hs' : Balanced s')
    (h : prob (fun w => r w ≠ s w) = prob (fun w => r' w ≠ s' w)) :
    ∃ g : Gate, (∀ w, r (g w) = r' w) ∧ (∀ w, s (g w) = s' w) := by
  obtain ⟨g,hg⟩ := exists_gate_of_law (hr.isLocal.prod hs.isLocal)
    (hr'.isLocal.prod hs'.isLocal) (by
      rintro ⟨i,j⟩
      simp only [Prod.mk.injEq]
      rw [prob_joint_bit hr hs, prob_joint_bit hr' hs', h])
  exact ⟨g,fun w => congrArg Prod.fst (hg w), fun w => congrArg Prod.snd (hg w)⟩

private lemma off_to_prob {p : ℝ} (hr : Balanced r) (ls : Local s)
    (h : ∀ i, prob (fun w => r w = i ∧ s w ≠ i) = p / 2) :
    Balanced s ∧ prob (fun w => r w ≠ s w) = p := by
  have eq (i : Bool) : prob (fun w => s w = i) = 1 / 2 := by
    have e (w) : (s w = i ∧ ¬ r w = i) ↔ r w = !i ∧ s w ≠ !i := by
      cases i <;> cases r w <;> cases s w <;> decide
    rw [← prob_split _ (fun w => r w = i), prob_congr e, h,
      prob_congr (fun _ => and_comm), ← h i, prob_split, hr.prob_bit]
  have k : Balanced s := balanced_of_prob_constant ls fun i j => (eq i).trans (eq j).symm
  exact ⟨k, (div_left_inj' two_ne_zero).mp ((prob_off hr k false).symm.trans (h _))⟩

lemma exists_middle_bit (hr : Balanced r) (hs : Balanced s)
    {q : TapeBits → Prop} (lq : Local q) (hq : prob q ≤ 1 / 2)
    (h : prob (fun w => r w ≠ s w) ≤ 2 * prob q) :
    ∃ t, Balanced t ∧ prob (fun w => r w ≠ t w) = prob q ∧
      prob (fun w => s w ≠ t w) = prob q := by
  classical
  have carve (i : Bool) :=
    exists_prob_between ((hr.isLocal.prod hs.isLocal).map (fun z => z.1 = i ∧ ¬ z.2 = i))
      (hr.isLocal.map (· = i)) lq (fun _ => And.left)
      (by rw [prob_off hr hs]; linarith)
      (by rwa [hr.prob_bit])
  choose f lf lo hi pr using carve
  let c w := f (r w) w
  have lc : Local c := (hr.isLocal.prod (Local.pi lf)).map (fun z => z.2 z.1)
  have es (w) (hw : ¬ c w) : r w = s w :=
    Eq.symm (by_contra fun h => hw (lo (r w) w ⟨rfl,h⟩))
  have out (i : Bool) : prob (fun w => r w = i ∧ ¬ c w) = 1 / 2 - prob q := by
    have e (w) : (r w = i ∧ c w) ↔ f i w :=
      ⟨by rintro ⟨rfl,hw⟩; exact hw, fun h => ⟨hi i w h, by simpa [c, hi i w h]⟩⟩
    rw [eq_sub_iff_add_eq, add_comm, ← pr i, ← prob_congr e, prob_split, hr.prob_bit]
  obtain ⟨B,d⟩ := (hr.isLocal.prod hs.isLocal).prod lc
  have dr : DependsOn r B := dep_map d (fun z => z.1.1)
  have ds : DependsOn s B := dep_map d (fun z => z.1.2)
  have dc : DependsOn c B := dep_map d Prod.snd
  obtain ⟨u,du⟩ := hr.exists_reg_fresh B
  let t w := if c w then u w else r w
  have lt : Local t := (lc.prod (u.isLocal.prod hr.isLocal)).map
    (fun z => if z.1 then z.2.1 else z.2.2)
  have step (a : TapeBits → Bool) (ha : Balanced a) (da : DependsOn a B)
      (ea : ∀ w, ¬ c w → r w = a w) :
      Balanced t ∧ prob (fun w => a w ≠ t w) = prob q := by
    refine off_to_prob ha lt fun i => ?_
    have e (w) : (a w = i ∧ t w ≠ i) ↔ (u w ≠ i ∧ (a w = i ∧ c w)) := by
      by_cases hc : c w
      · simp [t, hc, and_comm]
      · simp [t, hc, ea w hc]
    rw [prob_congr e, prob_and_disjoint (u.isLocal.map (· ≠ i)) (dep_map u.dep (· ≠ i))
      (dep_map (dep_prod da dc) (fun z => z.1 = i ∧ z.2)) (Finset.disjoint_coe.mpr du),
      prob_not, u.balanced.prob_bit]
    have e' (w) : (a w = i ∧ ¬ c w) ↔ (r w = i ∧ ¬ c w) := by
      by_cases hc : c w
      · simp [hc]
      · rw [ea w hc]
    have hh := prob_split (fun w => a w = i) c
    rw [ha.prob_bit, prob_congr e', out] at hh
    linarith
  obtain ⟨ht,prt⟩ := step r hr dr (fun _ _ => rfl)
  exact ⟨t,ht,prt,(step s hs ds es).2⟩

end Balanced
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Rare.Middle ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Call ===
/-!
# Calls, elementary

Basic API for `call` (translated gap, thought of as integrated positive part
above a strike). Includes triangle inequality, parity, continuity,
joint convexity (`call_chord_le` in WBT) and scaling along a segment.
For the bridge to displacement measures see `CallLaw`.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped unitInterval Topology

section
variable {X : Type*} [ShiftLat X]

lemma call_nonneg (x y : X) (s : ℝ) : 0 ≤ call x y s := gap_nonneg ..

@[simp] lemma call_zero (x y : X) : call x y 0 = gap y x := by rw [call, shift_zero]

lemma call_left (x y : X) (s : ℝ) : call x y s = gap (shift y (-s)) x :=
  gap_shift_right ..

lemma call_sub_rev (x y : X) (s : ℝ) :
    call x y s - call y x (-s) = len y - len x - rate X * s := by
  rw [call, call_left, neg_neg, gap_sub_rev, len_shift]
  ring

lemma call_triangle (x y z : X) (s t : ℝ) :
    call x z (s + t) ≤ call x y s + call y z t := by
  rw [call, shift_add, call, call, add_comm, ← gap_shift y _ t]
  exact gap_triangle ..

lemma call_shift_left (x y : X) (s t : ℝ) :
    call (shift x s) y t = call x y (s + t) := by rw [call, shift_shift, call]

lemma call_shift_right (x y : X) (s t : ℝ) :
    call x (shift y s) t = call x y (t - s) := by
  rw [call, gap_shift_left, shift_shift, call, sub_eq_add_neg]

@[simp] lemma call_shift (x y : X) (s t : ℝ) :
    call (shift x s) (shift y s) t = call x y t := by
  rw [call_shift_left, call_shift_right, add_sub_cancel_left]

lemma call_self_nonneg (x : X) {s : ℝ} (h : 0 ≤ s) : call x x s = 0 :=
  gap_of_le (le_shift x h)

lemma call_self (x : X) (s : ℝ) : call x x s = rate X * max (-s) 0 := by
  rcases le_total 0 s with h | h
  · rw [call_self_nonneg _ h, max_eq_right (neg_nonpos.mpr h), mul_zero]
  · rw [max_eq_left (neg_nonneg.mpr h), call, gap_of_ge (shift_le x h), len_shift]
    ring

lemma antitone_call (x y : X) : Antitone (call x y) :=
  fun _ _ h => gap_anti_right _ (monotone_shift x h)

lemma call_sort (x y z w : X) (s : ℝ) :
    call (x ⊓ y) (z ⊓ w) s + call (x ⊔ y) (z ⊔ w) s ≤ call x z s + call y w s := by
  rw [call, call, shift_inf, shift_sup]
  exact gap_sort ..

lemma gap_distance {L : Type*} [ValLat L] (x y z w : L) :
    |gap x y - gap z w| ≤ d1 x z + d1 y w := by
  unfold d1
  apply abs_le.mpr
  constructor
  · linarith [gap_triangle z x w, gap_triangle x y w, gap_nonneg x z, gap_nonneg w y]
  · linarith [gap_triangle x z y, gap_triangle z w y, gap_nonneg z x, gap_nonneg y w]

lemma call_distance (x y z w : X) (s : ℝ) :
    |call x y s - call z w s| ≤ d1 x z + d1 y w := by
  refine (gap_distance ..).trans_eq ?_
  rw [d1_shift, add_comm]

lemma call_slope (x y : X) (s t : ℝ) :
    |call x y s - call x y t| ≤ rate X * |s - t| := by
  refine (gap_distance ..).trans_eq ?_
  rw [d1_shift_self, d1_self, zero_add]

end

section
variable {X : Type*} [WBT X]

lemma continuous_call : Continuous (fun p : X × X × ℝ => call p.1 p.2.1 p.2.2) :=
  ar_cont_gap (continuous_fst.comp continuous_snd)
    (ar_cont_shift continuous_fst (continuous_snd.comp continuous_snd))

lemma ar_tendsto_call {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → X} {h : ι → ℝ} {a : X} {b : X} {c : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 c)) :
    Tendsto (fun i => call (f i) (g i) (h i)) l (𝓝 (call a b c)) :=
  let hh := (continuous_call.tendsto _).comp (hf.prodMk_nhds (hg.prodMk_nhds hh))
  hh

lemma ar_cont_call {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → X} {h : ι → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun i => call (f i) (g i) (h i)) :=
  let hh := continuous_call.comp (hf.prodMk (hg.prodMk hh))
  hh

lemma gap_chord_le (x y z w : X) (u : I) :
    gap (chord x y u) (chord z w u) ≤ (1 - (u : ℝ)) * gap x z + u * gap y w := by
  have h : chord (x ⊓ z) (y ⊓ w) u ≤ chord x y u ⊓ chord z w u :=
    le_inf (chord_mono inf_le_left inf_le_left u) (chord_mono inf_le_right inf_le_right u)
  rw [gap_eq]
  refine (sub_le_sub le_rfl (len_mono h)).trans_eq ?_
  rw [len_chord, len_chord, gap_eq, gap_eq]
  ring

lemma call_chord_le (x y z w : X) (u : I) (s t : ℝ) :
    call (chord x y u) (chord z w u) ((1 - (u : ℝ)) * s + u * t) ≤
    (1 - (u : ℝ)) * call x z s + u * call y w t := by
  rw [call, ← chord_shift]
  exact gap_chord_le ..

lemma call_chord (x y : X) (u : I) (s : ℝ) :
    call x (chord x y u) (u * s) = u * call x y s := by
  have h₁ := call_chord_le x x x y u 0 s
  have h₂ := call_chord_le x y y y u s 0
  simp only [chord_same, mul_zero, zero_add, add_zero, call_zero, gap_self] at h₁ h₂
  have h := call_triangle x (chord x y u) y (u * s) ((1 - u) * s)
  rw [show u * s + (1 - u) * s = s by ring] at h
  linarith

lemma call_chord' (x y : X) (u : I) (s : ℝ) :
    call (chord x y u) x (u * s) = u * call y x s := by
  have h := call_sub_rev x (chord x y u) (u * -s)
  have h' := call_sub_rev x y (-s)
  rw [call_chord, mul_neg, neg_neg, len_chord] at h
  rw [neg_neg] at h'
  linear_combination (u : ℝ) * h' - h

end

lemma call_dil {X : Type*} [WBTCone X] (x y : X) {u : ℝ} (hu : 0 ≤ u) (s : ℝ) :
    call (dil u x) (dil u y) (u * s) = u * call x y s := by
  rw [call, ← dil_shift hu, gap_dil hu, call]

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Call ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Cut ===
/-!
# Reading levels (elementary)

Basic API for `Flags`: order, regularity from `IsFil`, comparisons to anchors,
indicator embedding. See `CutLaw` for more.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set

variable {X : Type*} [Flags X] {x y : X} {U V : Obj X} {a b t : ℝ}

lemma cut_ext (h : ∀ t, cut x t = cut y t) : x = y :=
  le_antisymm (le_iff_cut.mpr fun t => (h t).le) (le_iff_cut.mpr fun t => (h t).ge)

lemma cut_mono (h : x ≤ y) (t : ℝ) : cut x t ≤ cut y t := le_iff_cut.mp h t

lemma antitone_cut (x : X) : Antitone (cut x) := (isFil_cut x).anti
lemma cut_left (x : X) (t : ℝ) : ContinuousWithinAt (cut x) (Iic t) t :=
  (isFil_cut x).left t

lemma cut_assemble {f : ℝ → Obj X} (hf : IsFil f) : cut (assemble X f) = f := by
  simp only [assemble, dite_eq_left hf]
  exact (exists_cut f hf).choose_spec

@[simp] lemma assemble_cut (x : X) : assemble X (cut x) = x :=
  cut_ext (congrFun (cut_assemble (isFil_cut x)))

lemma cut_anchor (a t : ℝ) :
    cut (anchor a : X) t = if t ≤ a then ⊤ else ⊥ := by
  simp [anchor, cut_shift, cut_zero]

lemma anchor_le_iff : anchor t ≤ x ↔ cut x t = ⊤ := by
  rw [le_iff_cut]
  constructor
  · intro h; simpa [cut_anchor] using h t
  · intro h s
    rw [cut_anchor]
    split
    · exact h.ge.trans (antitone_cut x ‹_›)
    · exact bot_le

lemma le_anchor_iff : x ≤ anchor a ↔ ∀ t, a < t → cut x t = ⊥ := by
  rw [le_iff_cut]
  constructor
  · intro h t ht
    simpa [cut_anchor, not_le.mpr ht] using h t
  · intro h t
    rw [cut_anchor]
    split
    · exact le_top
    · exact (h t (not_le.mp ‹_›)).le

lemma InCap.cut_top (hx : InCap a b x) (ht : t ≤ a) : cut x t = ⊤ :=
  anchor_le_iff.mp ((anchor_mono ht).trans hx.1)

lemma InCap.cut_bot (hx : InCap a b x) (ht : b < t) : cut x t = ⊥ :=
  le_anchor_iff.mp hx.2 _ ht

lemma cut_ind_of_mem (U : Obj X) (ht : 0 < t) (ht' : t ≤ 1) : cut (ind U) t = U := by
  rw [cut_ind, ite_eq_right (not_le.mpr ht), ite_eq_left ht']

@[simp] lemma cut_ind_one (U : Obj X) : cut (ind U) 1 = U :=
  cut_ind_of_mem _ zero_lt_one le_rfl

@[simp] lemma ind_le_ind_iff : ind U ≤ ind V ↔ U ≤ V := by
  constructor
  · intro h; simpa using cut_mono h 1
  · intro h
    rw [le_iff_cut]
    intro t
    rw [cut_ind, cut_ind]
    split_ifs <;> first | exact h | exact le_rfl

lemma ind_mono : Monotone (ind : Obj X → X) :=
  fun _ _ => ind_le_ind_iff.mpr

@[simp] lemma ind_inj : ind U = ind V ↔ U = V := by
  rw [le_antisymm_iff, ind_le_ind_iff, ind_le_ind_iff, ← le_antisymm_iff]

@[simp] lemma ind_bot : ind (⊥ : Obj X) = 0 := by
  apply cut_ext; intro t; simp [cut_ind, cut_zero]

@[simp] lemma ind_top : ind (⊤ : Obj X) = anchor 1 := by
  apply cut_ext; intro t
  rw [cut_ind, cut_anchor]
  rcases le_total t 0 with h | _
  · rw [ite_eq_left h, ite_eq_left (h.trans zero_le_one)]
  · split_ifs <;> first | rfl | exfalso; linarith

lemma ind_nonneg (U : Obj X) : 0 ≤ ind U := by
  rw [← ind_bot, ind_le_ind_iff]
  exact bot_le

lemma ind_le_one (U : Obj X) : ind U ≤ anchor 1 := by
  rw [← ind_top, ind_le_ind_iff]
  exact le_top

lemma inCap_ind (U : Obj X) : InCap 0 1 (ind U) :=
  ⟨by simpa using ind_nonneg U, ind_le_one U⟩

lemma cut_dil_ind (U : Obj X) (s t : ℝ) :
    cut (dil s (ind U)) t = if t ≤ 0 then ⊤ else if t ≤ s then U else ⊥ := by
  rcases le_or_gt s 0 with h | h
  · rw [dil_nonpos h, cut_zero]
    split
    · rfl
    · rw [ite_eq_right (fun k => (show ¬ t ≤ 0 from ‹_›) (k.trans h))]
  · simp [cut_dil h, cut_ind, div_le_iff₀ h]

lemma dil_ind_le (hs : 0 < a) (hx : 0 ≤ x) :
    dil a (ind U) ≤ x ↔ U ≤ cut x a := by
  constructor
  · intro h
    simpa [cut_dil_ind, not_le.mpr hs] using cut_mono h a
  · intro h
    rw [le_iff_cut]
    intro t
    rw [cut_dil_ind]
    split
    · exact (anchor_le_iff.mp ((anchor_nonpos ‹_›).trans hx)).ge
    split
    · exact h.trans (antitone_cut x ‹_›)
    · exact bot_le

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Cut ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
