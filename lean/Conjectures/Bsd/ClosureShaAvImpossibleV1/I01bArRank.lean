import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01ArBase
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Semicontinuity.Basic

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

section
variable {X : Type*} [Axis X]

lemma shift_zero_eq (x : X) : shift x 0 = x := shift_zero x
lemma len_zero_eq : len (0 : X) = 0 := len_zero
lemma anchor_zero : anchor 0 = (0 : X) := shift_zero _

lemma shift_origin (t : ℝ) : shift (0 : X) t = anchor t := rfl

lemma shift_add (x : X) (s t : ℝ) : shift x (s + t) = shift (shift x s) t :=
  (shift_shift ..).symm

lemma shift_anchor (s t : ℝ) : shift (anchor s : X) t = anchor (s + t) := shift_shift ..

lemma len_anchor (t : ℝ) : len (anchor t : X) = rate X * t := by
  rw [anchor, len_shift, len_zero, zero_add]

lemma shift_neg_shift (x : X) (s : ℝ) : shift (shift x (-s)) s = x := by
  rw [shift_shift, neg_add_cancel, shift_zero]

lemma shift_shift_neg (x : X) (s : ℝ) : shift (shift x s) (-s) = x := by
  rw [shift_shift, add_neg_cancel, shift_zero]

lemma shift_right_comm (x : X) (s t : ℝ) : shift (shift x s) t = shift (shift x t) s := by
  rw [shift_shift, shift_shift, add_comm]

end

variable {X : Type*} [ShiftLat X] {x y : X} {s t a b : ℝ}

lemma shift_le_shift_iff : shift x s ≤ shift y s ↔ x ≤ y :=
  ⟨fun h => by simpa [shift_shift_neg] using shift_mono (-s) h, fun h => shift_mono s h⟩

lemma shift_le_shift (h : x ≤ y) (hs : s ≤ t) : shift x s ≤ shift y t :=
  (shift_mono s h).trans (monotone_shift _ hs)

lemma shift_le_iff : shift x s ≤ y ↔ x ≤ shift y (-s) := by
  rw [← shift_le_shift_iff (s := -s), shift_shift_neg]

lemma le_shift_iff : x ≤ shift y s ↔ shift x (-s) ≤ y := by
  rw [← shift_le_shift_iff (s := -s), shift_shift_neg]

def shiftIso (s : ℝ) : X ≃o X where
  toFun x := shift x s
  invFun x := shift x (-s)
  left_inv _ := shift_shift_neg ..
  right_inv _ := shift_neg_shift ..
  map_rel_iff' := shift_le_shift_iff

lemma shiftIso_apply (s : ℝ) (x : X) : shiftIso s x = shift x s := rfl
lemma shiftIso_symm_apply (s : ℝ) (x : X) :
    (shiftIso s).symm x = shift x (-s) := rfl

lemma shift_inf (x y : X) (s : ℝ) : shift (x ⊓ y) s = shift x s ⊓ shift y s :=
  (shiftIso s).map_inf x y

lemma shift_sup (x y : X) (s : ℝ) : shift (x ⊔ y) s = shift x s ⊔ shift y s :=
  (shiftIso s).map_sup x y

lemma anchor_mono : Monotone (anchor : ℝ → X) := monotone_shift _

lemma le_shift (x : X) (hs : 0 ≤ s) : x ≤ shift x s := by
  simpa [shift_zero] using monotone_shift x hs

lemma shift_le (x : X) (hs : s ≤ 0) : shift x s ≤ x := by
  simpa [shift_zero] using monotone_shift x hs

lemma anchor_nonneg (hs : 0 ≤ s) : (0 : X) ≤ anchor s := le_shift _ hs
lemma anchor_nonpos (hs : s ≤ 0) : (anchor s : X) ≤ 0 := shift_le _ hs

lemma gap_shift (x y : X) (s : ℝ) :
    gap (shift x s) (shift y s) = gap x y := by
  rw [gap_eq, ← shift_inf, len_shift, len_shift, add_sub_add_right_eq_sub, gap_eq]

lemma d1_shift (x y : X) (s : ℝ) :
    d1 (shift x s) (shift y s) = d1 x y := by simp [d1, gap_shift]

lemma gap_shift_left (x y : X) (s : ℝ) :
    gap (shift x s) y = gap x (shift y (-s)) := by
  rw [← gap_shift _ _ (-s), shift_shift_neg]

lemma gap_shift_right (x y : X) (s : ℝ) :
    gap x (shift y s) = gap (shift x (-s)) y := by
  rw [← gap_shift _ _ (-s), shift_shift_neg]

lemma d1_shift_self (x : X) (s t : ℝ) :
    d1 (shift x s) (shift x t) = rate X * |s - t| := by
  rcases le_total s t with h | h
  · rw [d1_of_le (monotone_shift x h), len_shift, len_shift,
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [d1_of_ge (monotone_shift x h), len_shift, len_shift,
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring

lemma InCap.capped (h : InCap a b x) : Capped x := ⟨a, b, h⟩

lemma InCap.mono (h : InCap a b x) (hs : s ≤ a) (ht : b ≤ t) : InCap s t x :=
  ⟨(anchor_mono hs).trans h.1, h.2.trans (anchor_mono ht)⟩

lemma InCap.inf (hx : InCap a b x) (hy : InCap a b y) : InCap a b (x ⊓ y) :=
  ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩

lemma InCap.sup (hx : InCap a b x) (hy : InCap a b y) : InCap a b (x ⊔ y) :=
  ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩

lemma InCap.shift (hx : InCap a b x) (s : ℝ) : InCap (a + s) (b + s) (shift x s) := by
  unfold InCap
  rw [← shift_anchor, ← shift_anchor, shift_le_shift_iff, shift_le_shift_iff]
  exact hx

lemma capped_anchor (s : ℝ) : Capped (anchor s : X) := ⟨_, _, le_rfl, le_rfl⟩

lemma capped_zero : Capped (0 : X) := by simpa [anchor, shift_zero] using capped_anchor (X := X) 0

lemma Capped.cap (hx : Capped x) : ∃ a b, InCap a b x := hx

lemma Capped.of_between {z : X} (hx : Capped x) (hz : Capped z) (h : x ≤ y) (h' : y ≤ z) :
    Capped y := by
  obtain ⟨a, _, h₁, _⟩ := hx
  obtain ⟨_, b, _, h₂⟩ := hz
  exact ⟨a, b, h₁.trans h, h'.trans h₂⟩

open Filter in
lemma Capped.eventually (hx : Capped x) : ∀ᶠ t in atTop, InCap (-t) t x := by
  obtain ⟨a, b, h⟩ := hx.cap
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop b] with t ht ht'
  exact h.mono (neg_le.mp ht) ht'

open Filter in
lemma Capped.common (hx : Capped x) (hy : Capped y) :
    ∃ t : ℝ, 0 < t ∧ InCap (-t) t x ∧ InCap (-t) t y :=
  ((eventually_gt_atTop (0 : ℝ)).and (hx.eventually.and hy.eventually)).exists

lemma Capped.inf (hx : Capped x) (hy : Capped y) : Capped (x ⊓ y) := by
  obtain ⟨_, _, h, h'⟩ := hx.common hy
  exact (h.inf h').capped

lemma Capped.sup (hx : Capped x) (hy : Capped y) : Capped (x ⊔ y) := by
  obtain ⟨_, _, h, h'⟩ := hx.common hy
  exact (h.sup h').capped

lemma Capped.shift (hx : Capped x) (s : ℝ) : Capped (shift x s) := by
  obtain ⟨_, _, h⟩ := hx.cap
  exact (h.shift s).capped

lemma InCap.le_shift (hx : InCap a b x) (hy : InCap a b y) :
    x ≤ AR.shift y (b - a) := by
  refine hx.2.trans ?_
  simpa [shift_anchor] using shift_mono (b - a) hy.1

lemma clip_mono (a b : ℝ) : Monotone (fun x : X => clip x a b) :=
  fun _ _ h => sup_le_sup (inf_le_inf h le_rfl) le_rfl

lemma anchor_le_clip (x : X) (a b : ℝ) : anchor a ≤ clip x a b := le_sup_right

lemma clip_le_anchor (x : X) (h : a ≤ b) : clip x a b ≤ anchor b :=
  sup_le inf_le_right (anchor_mono h)

lemma inCap_clip (x : X) (h : a ≤ b) : InCap a b (clip x a b) :=
  ⟨anchor_le_clip .., clip_le_anchor _ h⟩

lemma clip_of_le (x : X) (h : b ≤ a) : clip x a b = anchor a :=
  sup_eq_right.mpr (inf_le_right.trans (anchor_mono h))

lemma capped_clip (x : X) (a b : ℝ) : Capped (clip x a b) := by
  rcases le_total a b with h | h
  · exact (inCap_clip _ h).capped
  · rw [clip_of_le _ h]; exact capped_anchor _

lemma InCap.clip_eq (h : InCap a b x) : clip x a b = x := by
  rw [clip, inf_eq_left.mpr h.2, sup_eq_left.mpr h.1]

lemma shift_clip (x : X) (a b s : ℝ) :
    shift (clip x a b) s = clip (shift x s) (a + s) (b + s) := by
  rw [clip, shift_sup, shift_inf, shift_anchor, shift_anchor, clip]

lemma gap_clip_le (x y : X) (a b : ℝ) : gap (clip x a b) (clip y a b) ≤ gap x y :=
  (gap_sup_right_le ..).trans (gap_inf_right_le ..)

lemma d1_clip_le (x y : X) (a b : ℝ) : d1 (clip x a b) (clip y a b) ≤ d1 x y :=
  (d1_sup_right_le ..).trans (d1_inf_right_le ..)

lemma len_clip (x : X) (h : a ≤ b) :
    len (clip x a b) = len (anchor a : X) + len (x ⊓ anchor b) - len (x ⊓ anchor a) := by
  have H := len_val (x ⊓ anchor b) (anchor a)
  rw [inf_assoc, inf_eq_right.mpr (anchor_mono h)] at H
  unfold clip
  linarith

variable [IsModularLattice X]

lemma clip_eq_inf (x : X) (h : a ≤ b) :
    clip x a b = (x ⊔ anchor a) ⊓ anchor b := by
  rw [sup_comm x, sup_inf_assoc_of_le _ (anchor_mono h), sup_comm, clip]

lemma clip_inf_anchor (x : X) (ha : a ≤ s) (hb : s ≤ b) :
    clip x a b ⊓ anchor s = clip x a s := by
  rw [clip_eq_inf _ (ha.trans hb), inf_assoc, inf_eq_right.mpr (anchor_mono hb), clip_eq_inf _ ha]

omit [IsModularLattice X] in
lemma clip_sup_anchor (x : X) (ha : a ≤ s) :
    clip x a b ⊔ anchor s = clip x s b := by
  rw [clip, sup_assoc, sup_eq_right.mpr (anchor_mono ha), clip]

lemma clip_clip (x : X) (ha : a ≤ s) (hb : t ≤ b) :
    clip (clip x a b) s t = clip x s t := by
  rcases le_total t s with h | h
  · rw [clip_of_le _ h, clip_of_le _ h]
  · rw [clip, clip_inf_anchor _ (ha.trans h) hb, clip_sup_anchor _ ha]

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

open Filter

def IsRay {X : Type*} [MetricSpace X] (p : ℝ → X) : Prop :=
  ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → dist (p s) (p t) = |s - t| * dist (p 0) (p 1)

def rayPair {X : Type*} [Cat X] (p : ℝ → X) (z : X) : ℝ :=
  limUnder atTop (fun (t : ℝ) => (size (p t) ^ 2 - dist (p t) z ^ 2) / (2 * t))

structure Tits (X : Type*) [Cat X] where
  path : ℝ → X
  isRay : IsRay path
  nonpos ⦃s⦄ : s ≤ 0 → path s = 0

instance {X : Type*} [Cat X] : CoeFun (Tits X) (fun _ => ℝ → X) := ⟨Tits.path⟩

def flow {X : Type*} [Cat X] (D : Tits X) (x : X) (t : ℝ) : X :=
  letI : Nonempty X := ⟨x⟩
  limUnder atTop (fun s => chord x (D s) (Set.projIcc 0 1 zero_le_one (t / s)))

structure IsSolar {X Y : Type*} [Cone X] [Cat Y] (R : X → Y) : Prop where
  size (x : X) : AR.size (R x) = AR.size x
  dist_le (x y : X) : dist (R x) (R y) ≤ dist x y

structure AxialSolar {X Y : Type*} [AxialCone X] [Axial Y] (R : X → Y) : Prop
    extends IsSolar R where
  shift (x : X) (t : ℝ) : R (AR.shift x t) = AR.shift (R x) t

structure OrderedSolar {X Y : Type*} [BTCone X] [WBT Y] (R : X → Y) : Prop
    extends AxialSolar R where
  mono : Monotone R

def charge {X Y : Type*} [Cone X] [Cat Y] (R : X → Y) (x : X) : Y → ℝ :=
  rayPair (fun t => R (dil t x))

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

open scoped unitInterval

def GeoConvex {X : Type*} [Cat X] (g : X → WithTop ℝ) : Prop :=
  ∀ (x y : X) (t : I), g (chord x y t) ≤
    ↑(1 - (t : ℝ) : ℝ) * g x + ↑(t : ℝ) * g y

def ConeHomog {X : Type*} [Cone X] (g : X → WithTop ℝ) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x, g (dil t x) = ↑t * g x

def Submod {X : Type*} [Lattice X] (g : X → WithTop ℝ) : Prop :=
  ∀ x y : X, g (x ⊓ y) + g (x ⊔ y) ≤ g x + g y

structure ConeCost {X : Type*} [Cone X] (g : X → WithTop ℝ) : Prop where
  convex : GeoConvex g
  lsc : LowerSemicontinuous g
  homog : ConeHomog g

structure BTCost {X : Type*} [BTCone X] (g : X → WithTop ℝ) : Prop extends ConeCost g where
  submod : Submod g
  shift : ∃ a : ℝ, ∀ x t, g (AR.shift x t) = g x + ↑(t * a : ℝ)

section
variable {X : Type*} [Cat X]

def objective (g : X → WithTop ℝ) (x : X) : WithTop ℝ :=
  g x + ↑(size x ^ 2 / 2 : ℝ)

def IsHN (g : X → WithTop ℝ) (p : X) : Prop :=
  ∀ x, objective g p ≤ objective g x

def hn (g : X → WithTop ℝ) : X := by
  classical
  exact if h : ∃ p, IsHN g p then h.choose else 0

end

section
variable {ι : Type*} (ν : ι → ℝ)
  {X : Type*} [Cone X] {Y : ι → Type*} [∀ i, Cat (Y i)]
  (R : ∀ i, X → Y i) (h : X → WithTop ℝ)

def reward (s : Finset ι) (z : ∀ i, Y i) (f x : X) : ℝ :=
  pair x f + ∑ i ∈ s, ν i * charge (R i) x (z i)

def aug (s : Finset ι) (z : ∀ i, Y i) (f x : X) : WithTop ℝ :=
  h x + ↑(-reward ν R s z f x : ℝ)

end

structure GoodHeight {ι : Type*} (ν : ι → ℝ)
    {X : Type*} [AxialCone X] {Y : ι → Type*} [∀ i, Axial (Y i)]
    (R : ∀ i, X → Y i) (h : X → WithTop ℝ) : Prop where
  weights (i) : 0 ≤ ν i
  solar (i) : AxialSolar (R i)
  nonneg (x) : 0 ≤ h x
  anchor (t) : h (AR.anchor t) = 0
  homog : ConeHomog h
  lsc : LowerSemicontinuous h
  aug_convex (s z) : GeoConvex (aug ν R h s z 0)

structure Arithmetic {ι : Type*} (ν : ι → ℝ)
    {X : Type*} [BTCone X] {Y : ι → Type*} [∀ i, WBT (Y i)]
    (R : ∀ i, X → Y i) (h : X → WithTop ℝ) : Prop extends GoodHeight ν R h where
  mono (i) : Monotone (R i)
  aug_submod (s z) : Submod (aug ν R h s z 0)

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

open Filter Set
open scoped Topology

class SortMetric (L : Type*) [Lattice L] [MetricSpace L] : Prop where
  dist_sq_chain {x y z : L} : x ≤ y → y ≤ z →
    dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2
  dist_inf_right_le (x y z : L) : dist (x ⊓ z) (y ⊓ z) ≤ dist x y
  dist_sup_right_le (x y z : L) : dist (x ⊔ z) (y ⊔ z) ≤ dist x y

export SortMetric (dist_sq_chain dist_inf_right_le dist_sup_right_le)

variable {L : Type*} [Lattice L] [MetricSpace L] [SortMetric L]

lemma dist_inf_left_le (x y z : L) : dist (x ⊓ y) (x ⊓ z) ≤ dist y z := by
  rw [inf_comm x, inf_comm x]
  exact dist_inf_right_le ..

lemma dist_inf_le (x y z w : L) : dist (x ⊓ y) (z ⊓ w) ≤ dist x z + dist y w :=
  (dist_triangle _ (z ⊓ y) _).trans (add_le_add (dist_inf_right_le ..) (dist_inf_left_le ..))

lemma lipschitz_inf : LipschitzWith 2 (Function.uncurry (fun x y : L => x ⊓ y)) := by
  rw [← one_add_one_eq_two]
  apply LipschitzWith.uncurry
  · exact fun z => .of_dist_le_mul fun x y => by simpa using dist_inf_right_le (L := L) x y z
  · exact fun z => .of_dist_le_mul fun x y => by simpa using dist_inf_left_le z x y

lemma dist_sup_left_le (x y z : L) : dist (x ⊔ y) (x ⊔ z) ≤ dist y z := by
  rw [sup_comm x, sup_comm x]
  exact dist_sup_right_le ..

lemma dist_sup_le (x y z w : L) : dist (x ⊔ y) (z ⊔ w) ≤ dist x z + dist y w :=
  (dist_triangle _ (z ⊔ y) _).trans (add_le_add (dist_sup_right_le ..) (dist_sup_left_le ..))

lemma lipschitz_sup : LipschitzWith 2 (Function.uncurry (fun x y : L => x ⊔ y)) := by
  rw [← one_add_one_eq_two]
  apply LipschitzWith.uncurry
  · exact fun z => .of_dist_le_mul fun x y => by simpa using dist_sup_right_le (L := L) x y z
  · exact fun z => .of_dist_le_mul fun x y => by simpa using dist_sup_left_le z x y

lemma dist_mono_left {x y z : L} (hx : x ≤ y) (hy : y ≤ z) : dist x y ≤ dist x z :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (dist_sq_chain hx hy))

lemma dist_mono_right {x y z : L} (hx : x ≤ y) (hy : y ≤ z) : dist y z ≤ dist x z :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (dist_sq_chain hx hy))

namespace SortMetric

lemma topo : TopologicalLattice L where
  continuous_inf := lipschitz_inf.continuous
  continuous_sup := lipschitz_sup.continuous

lemma closed : OrderClosedTopology L := by
  constructor
  simp_rw [← inf_eq_left]
  exact isClosed_eq lipschitz_inf.continuous continuous_fst

instance : SortMetric Lᵒᵈ where
  dist_sq_chain {x y z} hx hy := by
    rw [dist_comm x, dist_comm y z, dist_comm x, add_comm]
    exact dist_sq_chain (L := L) hy hx
  dist_inf_right_le := dist_sup_right_le (L := L)
  dist_sup_right_le := dist_inf_right_le (L := L)

lemma cauchy {ι : Type*} [Preorder ι] [NeBot (atTop : Filter ι)]
    {f : ι → L} (hf : Monotone f) (hb : BddAbove (range f)) : CauchySeq f := by
  obtain ⟨b, hb⟩ := hb
  have : Nonempty ι := nonempty_of_neBot atTop
  let g i := dist (f i) b ^ 2
  have lo (i) : sInf (range g) ≤ g i :=
    csInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact sq_nonneg _⟩ (mem_range_self _)
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_csInf_lt (range_nonempty g)
    (lt_add_of_pos_right _ (pow_pos (half_pos hε) 2))
  refine ⟨Metric.ball (f i) (ε / 2), mem_map.mpr ?_, ?_⟩
  · exact mem_of_superset (mem_atTop i) fun j hij => by
      rw [mem_preimage, Metric.mem_ball, dist_comm]
      apply (sq_lt_sq₀ dist_nonneg (half_pos hε).le).mp
      have d : dist (f i) (f j) ^ 2 + g j ≤ g i :=
        dist_sq_chain (hf hij) (hb (mem_range_self _))
      linarith [lo j]
  · intro x hx y hy
    exact dist_triangle_right x y (f i) |>.trans_lt (by
      simpa using add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy))

variable [CompleteSpace L]

lemma supConvergence : SupConvergenceClass L := by
  constructor
  intro a s h
  rcases (atTop : Filter s).eq_or_neBot with hn | hn
  · simp [hn]
  have := closed (L := L)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchy (f := Subtype.val (p := (· ∈ s))) (fun _ _ => id) (by simpa using h.bddAbove))
  have hx' : IsLUB s x := by
    constructor
    · exact fun y hy => ge_of_tendsto hx (eventually_ge_atTop (⟨y, hy⟩ : s))
    · exact fun y hy => le_of_tendsto' hx fun i => hy i.2
  rwa [h.unique hx']

lemma infConvergence : InfConvergenceClass L :=
  letI : CompleteSpace Lᵒᵈ := ‹CompleteSpace L›
  ⟨(supConvergence (L := Lᵒᵈ)).tendsto_coe_atTop_isLUB⟩

lemma exists_lub (s : Set L) (ne : s.Nonempty) (bd : BddAbove s) : ∃ x, IsLUB s x := by
  have := closed (L := L)
  let t := lowerBounds (upperBounds s)
  have st : s ⊆ t := fun _ hx _ hu => hu hx
  have : Nonempty t := (ne.mono st).to_subtype
  have : IsDirectedOrder t :=
    ⟨fun x y => ⟨⟨x.1 ⊔ y.1, fun u hu => sup_le (x.2 hu) (y.2 hu)⟩,
      show x.1 ≤ _ from le_sup_left, show y.1 ≤ _ from le_sup_right⟩⟩
  have hb : BddAbove (range (Subtype.val : t → L)) := by
    obtain ⟨b, h⟩ := bd
    exact ⟨b, by rintro _ ⟨x, rfl⟩; exact x.2 h⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchy (f := (Subtype.val : t → L)) (fun _ _ => id) hb)
  refine ⟨x, ?_, ?_⟩
  · exact fun y hy => ge_of_tendsto hx (eventually_ge_atTop (⟨y, st hy⟩ : t))
  · exact fun y hy => le_of_tendsto' hx fun i => i.2 hy

lemma exists_glb (s : Set L) (ne : s.Nonempty) (bd : BddBelow s) : ∃ x, IsGLB s x :=
  letI : CompleteSpace Lᵒᵈ := ‹CompleteSpace L›
  exists_lub (L := Lᵒᵈ) s ne bd

open Classical in
abbrev cond [Nonempty L] : ConditionallyCompleteLattice L where
  toLattice := inferInstance
  sSup s := epsilon (IsLUB s)
  sInf s := epsilon (IsGLB s)
  isLUB_csSup s ne bd := epsilon_spec (exists_lub s ne bd)
  isGLB_csInf s ne bd := epsilon_spec (exists_glb s ne bd)

open Classical in
abbrev complete [BoundedOrder L] : CompleteLattice L where
  toLattice := inferInstance
  toBoundedOrder := inferInstance
  sSup s := epsilon (IsLUB s)
  sInf s := epsilon (IsGLB s)
  isLUB_sSup s := epsilon_spec (by
    rcases s.eq_empty_or_nonempty with h | h
    · subst s; exact ⟨_, isLUB_empty⟩
    · exact exists_lub s h (OrderTop.bddAbove _))
  isGLB_sInf s := epsilon_spec (by
    rcases s.eq_empty_or_nonempty with h | h
    · subst s; exact ⟨_, isGLB_empty⟩
    · exact exists_glb s h (OrderBot.bddBelow _))

end Conjectures.Bsd.ShaAvImpossibleV1.AR.SortMetric
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

open Set Filter
open scoped Topology

section

class ContinuousLen (L : Type*) [TopologicalSpace L] [Len L] : Prop where
  continuous_len : Continuous (len : L → ℝ)

export ContinuousLen (continuous_len)

variable {L : Type*} [TopologicalSpace L]

section
variable [Len L] [ContinuousLen L]

lemma tendsto_len {ι : Type*} {l : Filter ι}
    {f : ι → L} {a : L}
    (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => len (f i)) l (𝓝 (len a)) :=
  (continuous_len.tendsto _).comp hf

lemma continuous_len_comp {ι : Type*} [TopologicalSpace ι]
    {f : ι → L}
    (hf : Continuous f) :
    Continuous (fun i => len (f i)) :=
  continuous_len.comp hf

end

variable [ValLat L] [ContinuousLen L] [ContinuousInf L]

lemma continuous_gap : Continuous (fun p : L × L => gap p.1 p.2) :=
  (continuous_len.comp continuous_fst).sub (continuous_len.comp (continuous_fst.inf continuous_snd))

lemma tendsto_gap {ι : Type*} {l : Filter ι}
    {f : ι → L} {g : ι → L} {a : L} {b : L}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => gap (f i) (g i)) l (𝓝 (gap a b)) :=
  Filter.Tendsto.sub (tendsto_len hf)
    (tendsto_len ((continuous_inf.tendsto (a, b)).comp (hf.prodMk_nhds hg)))

lemma continuous_gap_comp {ι : Type*} [TopologicalSpace ι]
    {f : ι → L} {g : ι → L}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => gap (f i) (g i)) :=
  continuous_gap.comp (hf.prodMk hg)

lemma continuous_d1 : Continuous (fun p : L × L => d1 p.1 p.2) :=
  continuous_gap.add (continuous_gap.comp continuous_swap)

lemma tendsto_d1 {ι : Type*} {l : Filter ι}
    {f : ι → L} {g : ι → L} {a : L} {b : L}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => d1 (f i) (g i)) l (𝓝 (d1 a b)) :=
  Filter.Tendsto.add (tendsto_gap hf hg) (tendsto_gap hg hf)

lemma continuous_d1_comp {ι : Type*} [TopologicalSpace ι]
    {f : ι → L} {g : ι → L}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => d1 (f i) (g i)) :=
  continuous_d1.comp (hf.prodMk hg)

end

section
variable (L : Type*) [ValLat L]

abbrev rankMetric [Strict L] : MetricSpace L where
  dist := d1
  dist_self := d1_self
  dist_comm := d1_comm
  dist_triangle := d1_triangle
  eq_of_dist_eq_zero := d1_eq_zero.mp

variable [MetricSpace L]

lemma rankSortMetric (h : ∀ x y : L, dist x y = d1 x y) : SortMetric L where
  dist_sq_chain {x y z} hx hy := by
    have htri : dist x z = dist x y + dist y z := by
      rw [h, h, h, d1_of_le (hx.trans hy), d1_of_le hx, d1_of_le hy]
      ring
    rw [htri]
    nlinarith [mul_nonneg (dist_nonneg (x := x) (y := y)) (dist_nonneg (x := y) (y := z))]
  dist_inf_right_le x y z := by simpa only [h] using d1_inf_right_le x y z
  dist_sup_right_le x y z := by simpa only [h] using d1_sup_right_le x y z

abbrev RankLat.of [BoundedOrder L] [CompleteSpace L] (bot : len (⊥ : L) = 0)
    (h : ∀ x y : L, dist x y = d1 x y) : RankLat L where
  toCompleteLattice := letI := rankSortMetric L h; SortMetric.complete
  len_mono := AR.len_mono
  len_val := AR.len_val
  toMetricSpace := inferInstance
  len_bot := bot
  dist_eq_d1 := h
  strict := ⟨fun {x y} hxy => by
    rw [← sub_pos, ← d1_of_le hxy.le, ← h]
    exact dist_pos.mpr hxy.ne⟩
  complete := inferInstance

end

variable {L : Type*} [RankLat L]

instance : SortMetric L := rankSortMetric L dist_eq_d1
instance : TopologicalLattice L := SortMetric.topo
instance : OrderClosedTopology L := SortMetric.closed
instance : SupConvergenceClass L := SortMetric.supConvergence
instance : InfConvergenceClass L := SortMetric.infConvergence

lemma rankLen_lipschitz : LipschitzWith 1 (len : L → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [dist_eq_d1, Real.dist_eq] using abs_sub_le_d1 x y

instance : ContinuousLen L := ⟨rankLen_lipschitz.continuous⟩

lemma len_bot_eq : len (⊥ : L) = 0 := len_bot (L := L)

lemma len_top : len (⊤ : L) = total L := rfl

lemma len_nonneg (x : L) : 0 ≤ len x := (len_bot (L := L)) ▸ len_mono (bot_le (a := x))

lemma len_le_total (x : L) : len x ≤ total L := len_mono le_top

lemma total_nonneg (L : Type*) [RankLat L] : 0 ≤ total L := len_nonneg _

lemma dist_le_total (x y : L) : dist x y ≤ total L := by
  rw [dist_eq_d1, d1_eq_sub]
  exact (sub_le_self _ (len_nonneg _)).trans (len_le_total _)

lemma len_eq_zero {x : L} : len x = 0 ↔ x = ⊥ := by
  rw [← len_bot (L := L)]
  exact ⟨fun h => (eq_of_len_eq bot_le h.symm).symm, congrArg _⟩

lemma len_eq_total {x : L} : len x = total L ↔ x = ⊤ :=
  ⟨fun h => eq_of_len_eq le_top h, congrArg _⟩

lemma dist_bot (x : L) : dist x ⊥ = len x := by
  rw [dist_eq_d1, d1_of_ge bot_le, len_bot, sub_zero]

lemma dist_top (x : L) : dist x ⊤ = total L - len x := by
  rw [dist_eq_d1, d1_of_le le_top, len_top]

lemma dist_rank_of_le {x y : L} (h : x ≤ y) : dist x y = len y - len x := by
  rw [dist_eq_d1, d1_of_le h]

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

open Filter
open scoped Topology unitInterval

section
variable {X : Type*} [Axial X]

lemma size_sq_shift (x : X) (s : ℝ) :
    size (shift x s) ^ 2 = size x ^ 2 + 2 * s * len x + rate X * s ^ 2 := by
  rw [size, dist_sq_shift, len_zero, sub_zero, dist_origin]

lemma size_sq_anchor (t : ℝ) :
    size (anchor t : X) ^ 2 = rate X * t ^ 2 := by
  rw [anchor, size_sq_shift, size_zero, len_zero]
  ring

lemma pair_shift_left (x y : X) (s : ℝ) :
    pair (shift x s) y = pair x y + s * len y := by
  rw [pair, size_sq_shift, dist_sq_shift, pair]
  ring

lemma pair_shift_right (x y : X) (s : ℝ) :
    pair x (shift y s) = pair x y + s * len x := by
  rw [pair_comm, pair_shift_left, pair_comm]

lemma pair_anchor (x : X) (s : ℝ) :
    pair x (anchor s) = s * len x := by
  rw [anchor, pair_shift_right, pair_zero_right, zero_add]

lemma pair_anchor_left (s : ℝ) (x : X) :
    pair (anchor s) x = s * len x := by rw [pair_comm, pair_anchor]

lemma size_anchor (t : ℝ) :
    size (anchor t : X) = Real.sqrt (rate X) * |t| := by
  apply (sq_eq_sq₀ (size_nonneg _) (by positivity)).mp
  rw [size_sq_anchor, mul_pow, Real.sq_sqrt rate_nonneg, sq_abs]

lemma abs_len_sub (x y : X) :
    |len x - len y| ≤ Real.sqrt (rate X) * dist x y := by
  simpa [size_anchor, pair_anchor_left] using abs_pair_sub_right (anchor 1) x y

lemma abs_len_le (x : X) :
    |len x| ≤ Real.sqrt (rate X) * size x := by
  simpa [len_zero, dist_origin] using abs_len_sub x 0

lemma axialLen_lipschitz :
    LipschitzWith ⟨_, Real.sqrt_nonneg (rate X)⟩ (len : X → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq]
    exact abs_len_sub x y

instance : ContinuousLen X := ⟨axialLen_lipschitz.continuous⟩

lemma dist_sq_shift_right (x y : X) (s : ℝ) :
    dist x (shift y s) ^ 2 = dist x y ^ 2 + 2 * s * (len y - len x) + rate X * s ^ 2 := by
  rw [dist_comm, dist_sq_shift, dist_comm]

lemma dist_sq_shift_both (x y : X) (s t : ℝ) :
    dist (shift x s) (shift y t) ^ 2 =
      dist x y ^ 2 + 2 * (s - t) * (len x - len y) + rate X * (s - t) ^ 2 := by
  rw [dist_sq_shift, dist_sq_shift_right, len_shift]
  ring

lemma dist_shift (x y : X) (s : ℝ) :
    dist (shift x s) (shift y s) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [dist_sq_shift_both]

lemma shift_isometry (s : ℝ) : Isometry (fun x : X => shift x s) :=
  Isometry.of_dist_eq fun x y => dist_shift x y s

lemma dist_shift_left (x y : X) (s : ℝ) : dist (shift x s) y = dist x (shift y (-s)) := by
  rw [← dist_shift _ _ (-s), shift_shift_neg]

lemma dist_shift_self (x : X) (s t : ℝ) :
    dist (shift x s) (shift x t) = Real.sqrt (rate X) * |s - t| := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_sq_shift_both, dist_self, mul_pow, Real.sq_sqrt rate_nonneg, sq_abs]
  ring

lemma dist_to_shift (x : X) (s : ℝ) :
    dist (shift x s) x = Real.sqrt (rate X) * |s| := by
  simpa [shift_zero] using dist_shift_self x s 0

lemma dist_anchor (s t : ℝ) :
    dist (anchor s : X) (anchor t) = Real.sqrt (rate X) * |s - t| :=
  dist_shift_self _ _ _

lemma lipschitz_shift :
    LipschitzWith (1 + ⟨_, Real.sqrt_nonneg (rate X)⟩)
      (fun p : X × ℝ => shift p.1 p.2) := by
  refine LipschitzWith.uncurry (f := shift) (fun s => (shift_isometry s).lipschitzWith) ?_
  exact fun x => .of_dist_le_mul fun s t => by rw [dist_shift_self, Real.dist_eq]; exact le_rfl

lemma continuous_shift :
    Continuous (fun p : X × ℝ => shift p.1 p.2) :=
  lipschitz_shift.continuous

lemma tendsto_shift {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → ℝ} {a : X} {b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => shift (f i) (g i)) l (𝓝 (shift a b)) :=
  tendsto_op AR.shift continuous_shift hf hg

lemma continuous_shift_comp {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => shift (f i) (g i)) :=
  continuous_op AR.shift continuous_shift hf hg

lemma continuous_anchor : Continuous (anchor : ℝ → X) :=
  continuous_shift_comp continuous_const continuous_id

lemma slope_zero {m b : ℝ} (h : ∀ s : ℝ, s * m ≤ b) : m = 0 := by
  by_contra hm
  have := h ((b + 1) / m)
  rw [div_mul_cancel₀ _ hm] at this
  linarith

lemma len_chord (x y : X) (t : I) :
    len (chord x y t) = (1 - (t : ℝ)) * len x + t * len y := by
  apply Eq.symm
  apply sub_eq_zero.mp
  apply slope_zero (b :=
    (1 - (t : ℝ)) * size x ^ 2 + t * size y ^ 2 - (1 - (t : ℝ)) * t * dist x y ^ 2 -
      size (chord x y t) ^ 2)
  intro s
  have h := cn x y t (shift 0 (s / 2))
  simp only [dist_sq_shift, dist_origin_left, len_zero] at h
  linarith

lemma chord_shift (x y : X) (s t : ℝ) (u : I) :
    chord (shift x s) (shift y t) u =
      shift (chord x y u) ((1 - (u : ℝ)) * s + u * t) := by
  symm
  have h₁ := unitInterval.nonneg u
  have h₂ := unitInterval.one_sub_nonneg u
  apply eq_chord <;> apply le_of_sq_le_sq _ (by positivity) <;>
    rw [dist_sq_shift_both, len_chord, mul_pow, dist_sq_shift_both]
  · rw [dist_chord_left]; exact le_of_eq (by ring)
  · rw [dist_chord_right]; exact le_of_eq (by ring)

lemma shift_chord (x y : X) (t : I) (s : ℝ) :
    shift (chord x y t) s = chord (shift x s) (shift y s) t :=
  (shift_isometry s).map_chord x y t

lemma chord_anchor (s t : ℝ) (u : I) :
    chord (anchor s : X) (anchor t) u = anchor ((1 - (u : ℝ)) * s + u * t) := by
  simpa [anchor, chord_same] using chord_shift (0 : X) 0 s t u

lemma len_halfChord (x y : X) :
    len (halfChord x y) = (len x + len y) / 2 := by
  rw [halfChord_eq, len_chord, coe_halfTime]
  ring

end

section
variable {X : Type*} [AxialCone X]

lemma len_dil {t : ℝ} (ht : 0 ≤ t) (x : X) : len (dil t x) = t * len x := by
  simpa [pair_anchor] using pair_dil_left ht x (anchor 1)

lemma dil_shift {t : ℝ} (ht : 0 ≤ t) (x : X) (s : ℝ) :
    dil t (shift x s) = shift (dil t x) (t * s) := by
  apply pair_ext
  intro z
  rw [pair_dil_left ht, pair_shift_left, pair_shift_left, pair_dil_left ht]
  ring

lemma dil_anchor {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    dil t (anchor s : X) = anchor (t * s) := by
  simp [anchor, dil_shift ht, dil_zero]

lemma len_cadd (x y : X) : len (cadd x y) = len x + len y := by
  rw [cadd, len_dil (by norm_num), len_halfChord]
  ring

lemma cadd_shift (x y : X) (s t : ℝ) :
    cadd (shift x s) (shift y t) = shift (cadd x y) (s + t) := by
  rw [cadd_eq, chord_shift, dil_shift (by norm_num), cadd_eq, coe_halfTime]
  congr 1
  ring

lemma cadd_shift_left (x y : X) (s : ℝ) : cadd (shift x s) y = shift (cadd x y) s := by
  simpa [shift_zero] using cadd_shift x y s 0

lemma cadd_shift_right (x y : X) (s : ℝ) : cadd x (shift y s) = shift (cadd x y) s := by
  simpa [shift_zero] using cadd_shift x y 0 s

lemma cadd_anchor (x : X) (s : ℝ) : cadd x (anchor s) = shift x s := by
  rw [anchor, cadd_shift_right, cadd_zero]

lemma anchor_cadd (s : ℝ) (x : X) : cadd (anchor s) x = shift x s := by
  rw [cadd_comm, cadd_anchor]

end
end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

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

abbrev WBT.cond (X : Type*) [WBT X] : ConditionallyCompleteLattice X :=
  letI : Nonempty X := ⟨0⟩
  SortMetric.cond

lemma cross_nonneg (hx : x ≤ y) (hz : z ≤ w) : 0 ≤ cross x y z w := by
  have h := dist_sq_sort x y w z
  rw [inf_eq_left.mpr hx, sup_eq_right.mpr hx,
    inf_eq_right.mpr hz, sup_eq_left.mpr hz] at h
  unfold Conjectures.Bsd.ShaAvImpossibleV1.CAT.cross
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
  simpa [pair_zero_left] using pair_mono_left hx hy

lemma dist_inf_eq_sup (x y : X) : dist (x ⊓ y) x = dist y (x ⊔ y) := by
  apply le_antisymm
  · simpa using dist_inf_left_le x y (x ⊔ y)
  · simpa only [sup_eq_right.mpr (inf_le_right (a := x))] using dist_sup_right_le (x ⊓ y) x y

lemma dist_inf_eq_sup' (x y : X) : dist (x ⊓ y) y = dist x (x ⊔ y) := by
  rw [inf_comm, dist_inf_eq_sup, sup_comm]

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

private lemma chord_eqn (x y : X) (t : I) :
    (1 - (t : ℝ)) * dist (chord x y t) x ^ 2 + t * dist (chord x y t) y ^ 2 =
    (1 - (t : ℝ)) * t * dist x y ^ 2 := by
  rw [dist_chord_left, dist_chord_right]
  ring

lemma chord_mono (hx : x ≤ z) (hy : y ≤ w) (t : I) :
    chord x y t ≤ chord z w t := by
  let a := chord x y t
  let b := chord z w t
  have h := dist_sq_sort a b x z
  have k := dist_sq_sort a b y w
  rw [inf_eq_left.mpr hx, sup_eq_right.mpr hx] at h
  rw [inf_eq_left.mpr hy, sup_eq_right.mpr hy] at k
  have p := mul_le_mul_of_nonneg_left h (unitInterval.one_sub_nonneg t)
  have q := mul_le_mul_of_nonneg_left k (unitInterval.nonneg t)
  refine inf_eq_left.mp (dist_le_zero.mp (le_of_sq_le_sq ?_ le_rfl))
  linarith only [p, q, chord_eqn x y t, chord_eqn z w t,
    cn x y t (a ⊓ b), cn z w t (a ⊔ b), sq_nonneg (dist (a ⊔ b) (chord z w t))]

lemma geoconvex_Iic (x : X) : Geoconvex (Iic x) :=
  fun _ hy _ hz t => (chord_mono hy hz t).trans_eq (chord_same ..)

lemma geoconvex_Ici (x : X) : Geoconvex (Ici x) := by
  intro y hy z hz t
  change x ≤ _
  simpa [chord_same] using chord_mono hy hz t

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

lemma Capped.tight (h : Capped x) : Tight x := subset_closure h

lemma tight_anchor (t : ℝ) : Tight (anchor t : X) :=
  (capped_anchor t).tight

lemma tight_zero : Tight (0 : X) := capped_zero.tight

lemma isClosed_tight : IsClosed {x : X | Tight x} := isClosed_closure

lemma Tight.shift (hx : Tight x) (s : ℝ) : Tight (shift x s) := by
  refine map_mem_closure (f := fun x => AR.shift x s) (continuous_shift_comp continuous_id continuous_const) hx ?_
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
  exact (continuous_fst.inf (continuous_anchor.comp (continuous_snd.comp continuous_snd))).sup
    (continuous_anchor.comp (continuous_fst.comp continuous_snd))

lemma tendsto_clip {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → ℝ} {h : ι → ℝ} {a : X} {b : ℝ} {c : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 c)) :
    Tendsto (fun i => clip (f i) (g i) (h i)) l (𝓝 (clip a b c)) :=
  let hh := (continuous_clip.tendsto _).comp (hf.prodMk_nhds (hg.prodMk_nhds hh))
  hh

lemma continuous_clip_comp {ι : Type*} [TopologicalSpace ι]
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

lemma bt_tight {X : Type*} [BT X] (x : X) : Tight x := BT.tight x

instance {X : Type*} [BT X] : Strict X where
  strictMono_len := fun {x y} h =>
    lt_of_not_ge fun k => h.ne ((bt_tight x).eq_of_len (bt_tight y) h.le k)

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
  refine map_mem_closure (f := AR.dil s) (continuous_dil_comp continuous_const continuous_id) hx ?_
  exact fun _ h => Capped.dil h s

lemma Capped.cadd (hx : Capped x) (hy : Capped y) : Capped (cadd x y) :=
  (hx.chord hy halfTime).dil 2

lemma Tight.cadd (hx : Tight x) (hy : Tight y) : Tight (cadd x y) :=
  (hx.chord hy halfTime).dil 2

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
end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

open Filter
open scoped unitInterval Topology

section
variable {X : Type*} [ShiftLat X]

lemma call_nonneg (x y : X) (s : ℝ) : 0 ≤ call x y s := gap_nonneg ..

lemma call_zero (x y : X) : call x y 0 = gap y x := by rw [call, shift_zero]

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

lemma call_shift (x y : X) (s t : ℝ) :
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
  continuous_gap_comp (continuous_fst.comp continuous_snd)
    (continuous_shift_comp continuous_fst (continuous_snd.comp continuous_snd))

lemma tendsto_call {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → X} {h : ι → ℝ} {a : X} {b : X} {c : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 c)) :
    Tendsto (fun i => call (f i) (g i) (h i)) l (𝓝 (call a b c)) :=
  let hh := (continuous_call.tendsto _).comp (hf.prodMk_nhds (hg.prodMk_nhds hh))
  hh

lemma continuous_call_comp {ι : Type*} [TopologicalSpace ι]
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

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end
