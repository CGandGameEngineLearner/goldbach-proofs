import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofB

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.AR.Subspace -/
noncomputable section FromHWARSubspace

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter
open scoped unitInterval Topology

variable {X : Type*}

structure Region (S : Set X) where
  val : X
  mem : val ∈ S

namespace Region

theorem ext {S : Set X} {x y : Region S} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

class Pointed [Zero X] (S : Set X) : Prop where
  zero_mem : 0 ∈ S

class Lat [Lattice X] (S : Set X) : Prop where
  inf_mem {x y : X} : x ∈ S → y ∈ S → x ⊓ y ∈ S
  sup_mem {x y : X} : x ∈ S → y ∈ S → x ⊔ y ∈ S

class ShiftClosed [Shift X] (S : Set X) : Prop where
  shift_mem {x : X} : x ∈ S → ∀ t, shift x t ∈ S

class DilClosed [Dil X] (S : Set X) : Prop where
  dil_mem {x : X} : x ∈ S → ∀ t, dil t x ∈ S

class Geo [Cat X] (S : Set X) : Prop where
  closed : IsClosed S
  convex : Geoconvex S

class NoTail [WBT X] (S : Set X) : Prop where
  tight {x : X} : x ∈ S → Tight x

variable {S : Set X}

instance [BT X] : NoTail S := ⟨fun _ => bt_tight _⟩

instance : CoeOut (Region S) X := ⟨val⟩

lemma val_injective : Function.Injective (val : Region S → X) :=
  fun _ _ => Region.ext

@[simp] lemma range_val : Set.range (val : Region S → X) = S :=
  Set.ext fun x => ⟨by rintro ⟨y, rfl⟩; exact y.mem, fun h => ⟨⟨x, h⟩, rfl⟩⟩

@[simp] lemma val_mk (x : X) (h : x ∈ S) : (mk x h).val = x := rfl

instance [Zero X] [Pointed S] : Zero (Region S) := ⟨⟨0, Pointed.zero_mem⟩⟩

@[simp] lemma val_zero [Zero X] [Pointed S] : (0 : Region S).val = 0 := rfl

section
variable [MetricSpace X]

instance : MetricSpace (Region S) := MetricSpace.induced val val_injective inferInstance

lemma isometry_val : Isometry (val : Region S → X) :=
  Isometry.of_dist_eq fun _ _ => rfl

lemma dist_val (x y : Region S) : dist x.val y.val = dist x y := rfl

lemma continuous_val : Continuous (val : Region S → X) :=
  isometry_val.continuous

lemma size_val [Zero X] [Pointed S] (x : Region S) : size x.val = size x := rfl
lemma pair_val [Zero X] [Pointed S] (x y : Region S) : pair x.val y.val = pair x y := rfl

end

instance [LE X] : LE (Region S) := ⟨fun x y => x.val ≤ y.val⟩

instance [LT X] : LT (Region S) := ⟨fun x y => x.val < y.val⟩

lemma le_val [LE X] {x y : Region S} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl
lemma lt_val [LT X] {x y : Region S} : x.val < y.val ↔ x < y := Iff.rfl

section
variable [Lattice X] [Lat S]

instance : Min (Region S) :=
  ⟨fun x y => ⟨x.val ⊓ y.val, Lat.inf_mem x.mem y.mem⟩⟩

instance : Max (Region S) :=
  ⟨fun x y => ⟨x.val ⊔ y.val, Lat.sup_mem x.mem y.mem⟩⟩

@[simp] lemma val_inf (x y : Region S) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] lemma val_sup (x y : Region S) : (x ⊔ y).val = x.val ⊔ y.val := rfl

instance : Lattice (Region S) :=
  Function.Injective.lattice val val_injective le_val lt_val val_sup val_inf

end

instance [Len X] : Len (Region S) := ⟨fun x => len x.val⟩
lemma len_val_coe [Len X] (x : Region S) : len x.val = len x := rfl

instance [ValLat X] [Lat S] : ValLat (Region S) where
  len_mono _ _ h := len_mono (le_val.mpr h)
  len_val x y := ValLat.len_val x.val y.val

lemma gap_val [ValLat X] [Lat S] (x y : Region S) : gap x.val y.val = gap x y := rfl
lemma d1_val [ValLat X] [Lat S] (x y : Region S) : d1 x.val y.val = d1 x y := rfl

instance [Shift X] [ShiftClosed S] : Shift (Region S) where
  shift x t := ⟨shift x.val t, ShiftClosed.shift_mem x.mem t⟩
  rate := rate X

@[simp] lemma val_shift [Shift X] [ShiftClosed S] (x : Region S) (t : ℝ) :
    (shift x t).val = shift x.val t := rfl

@[simp] lemma rate_region [Shift X] [ShiftClosed S] : rate (Region S) = rate X := rfl

instance [Axis X] [Pointed S] [ShiftClosed S] : Axis (Region S) where
  rate_nonneg := rate_nonneg (X := X)
  shift_zero x := Region.ext (shift_zero x.val)
  shift_shift x s t := Region.ext (shift_shift x.val s t)
  len_zero := Axis.len_zero (X := X)
  len_shift x s := len_shift x.val s

@[simp] lemma val_anchor [Axis X] [Pointed S] [ShiftClosed S] (t : ℝ) :
    (anchor t : Region S).val = anchor t := rfl

section
variable [ShiftLat X] [Pointed S] [Lat S] [ShiftClosed S]

instance : ShiftLat (Region S) where
  shift_mono s _ _ h := shift_mono s (le_val.mpr h)
  monotone_shift x _ _ h := monotone_shift x.val h

lemma capped_val {x : Region S} : Capped x.val ↔ Capped x := Iff.rfl

@[simp] lemma val_clip (x : Region S) (a b : ℝ) :
    (clip x a b).val = clip x.val a b := rfl

end

section
variable [Cat X] [Pointed S] [Geo S]

instance : Cat (Region S) where
  comparison := Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.Geoconvex.of_range
    (by rw [range_val]; exact Geo.convex) isometry_val
  complete := isometry_val.isUniformInducing.completeSpace
    (by rw [range_val]; exact Geo.closed.isComplete)

@[simp] lemma val_chord (x y : Region S) (t : I) :
    (chord x y t).val = chord x.val y.val t :=
  isometry_val.map_chord x y t

@[simp] lemma val_halfChord (x y : Region S) :
    (halfChord x y).val = halfChord x.val y.val :=
  val_chord x y halfTime

end

instance [Axial X] [Pointed S] [Geo S] [ShiftClosed S] : Axial (Region S) where
  dist_sq_shift x y s := dist_sq_shift x.val y.val s

section
variable [Cone X] [Pointed S] [Geo S] [DilClosed S]

instance : Cone (Region S) where
  dil s x := ⟨dil s x.val, DilClosed.dil_mem x.mem s⟩
  dil_nonpos hs x := Region.ext (dil_nonpos hs x.val)
  dil_one x := Region.ext (dil_one x.val)
  dil_mul hs ht x := Region.ext (dil_mul hs ht x.val)
  dist_dil hs x y := dist_dil hs x.val y.val
  dist_dil_self hs ht x := dist_dil_self hs ht x.val

@[simp] lemma val_dil (t : ℝ) (x : Region S) :
    (dil t x).val = dil t x.val := rfl

@[simp] lemma val_cadd (x y : Region S) :
    (cadd x y).val = cadd x.val y.val := by
  simp [cadd]

end

instance [AxialCone X] [Pointed S] [Geo S] [ShiftClosed S] [DilClosed S] :
    AxialCone (Region S) where

section
variable [WBT X] [Pointed S] [Geo S] [Lat S] [ShiftClosed S]

instance : WBT (Region S) where
  dist_sq_sort x y z w := dist_sq_sort x.val y.val z.val w.val

lemma tight_val {x : Region S} : Tight x.val ↔ Tight x := by
  constructor
  · intro h
    have hc : Tendsto (fun s => clip x (-s) s) atTop (𝓝 x) := by
      rw [isometry_val.tendsto_nhds_iff]
      exact h.tendsto_clip
    exact isClosed_tight.mem_of_tendsto hc (.of_forall fun _ => (capped_clip ..).tight)
  · intro h
    exact map_mem_closure continuous_val h fun _ hy => capped_val.mpr hy

instance [NoTail S] : BT (Region S) where
  tight x := tight_val.mp (NoTail.tight x.mem)

end

section
variable [WBTCone X] [Pointed S] [Geo S] [Lat S] [ShiftClosed S] [DilClosed S]

instance : WBTCone (Region S) where
  dil_mono t _ _ h := dil_mono t (le_val.mpr h)

instance [NoTail S] : BTCone (Region S) where

end

section
variable [WBT X]
instance : Pointed (tightSet X) := ⟨tight_zero⟩
instance : Lat (tightSet X) := ⟨Tight.inf, Tight.sup⟩
instance : Geo (tightSet X) := ⟨isClosed_tight, geoconvex_tight⟩
instance : ShiftClosed (tightSet X) := ⟨Tight.shift⟩
instance : NoTail (tightSet X) := ⟨id⟩
end

instance [WBTCone X] : DilClosed (tightSet X) := ⟨Tight.dil⟩

end Region

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARSubspace

/- HW.AR.Register -/
noncomputable section FromHWARRegister

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

universe u v

class WindowLat (X : Type*) extends ConditionallyCompleteLattice X, ShiftLat X where
  strict : Strict X
  capped (x : X) : Capped x
instance windowStrict {X : Type*} [w : WindowLat X] : Strict X := w.strict

structure IsSpec {L X : Type*} [RankLat L] [ShiftLat X]
    (S : L → ℝ → X) : Prop where
  rate : Axis.rate X = total L
  nonpos (x : L) {t : ℝ} (ht : t ≤ 0) : S x t = 0
  mono {x y : L} (h : x ≤ y) (t : ℝ) : S x t ≤ S y t
  bot (t : ℝ) : S ⊥ t = 0
  top {t : ℝ} (ht : 0 ≤ t) : S ⊤ t = anchor t
  len (x : L) {t : ℝ} (ht : 0 ≤ t) : AR.len (S x t) = t * AR.len x
  inf_anchor (x : L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    S x t ⊓ anchor s = S x s
  sup_anchor (x : L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    S x t ⊔ anchor s = shift (S x (t - s)) s

def defect {L X : Type*} [RankLat L] [ShiftLat X] (S : L → ℝ → X)
    (x y : L) (t : ℝ) : ℝ := len (S x t ⊓ S y t) - t * len (x ⊓ y)

structure Register {ι : Type v} (ν : ι → ℝ) where
  L : Type u
  [rankLat : RankLat L]
  X : ι → Type u
  [windowLat : ∀ i, WindowLat (X i)]
  ht : L → WithTop ℝ
  ht_nonneg (x : L) : 0 ≤ ht x
  ht_bot : ht ⊥ = 0
  ht_top : ht ⊤ = 0
  spec : (i : ι) → L → ℝ → X i
  isSpec (i : ι) : IsSpec (spec i)
  angle (x y : L) (s : Finset ι) (t : ι → ℝ) (ht₀ : ∀ i ∈ s, 0 ≤ t i) :
    ht (x ⊓ y) + ht (x ⊔ y) + (↑(∑ i ∈ s, ν i * defect (spec i) x y (t i) : ℝ) : WithTop ℝ) ≤
      ht x + ht y

instance registerRank {α : Type*} {v : α → ℝ} (r : Register v) : RankLat r.L := r.rankLat
instance registerWindow {α : Type*} {v : α → ℝ} (r : Register v) (i) :
    WindowLat (r.X i) := r.windowLat i

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARRegister

/- HW.AR.Bnd -/
noncomputable section FromHWARBnd

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

def cappedSet (X : Type*) [ShiftLat X] : Set X := {x | Capped x}

abbrev Bnd (X : Type*) [ShiftLat X] := Region (cappedSet X)

namespace Bnd

section
variable {X : Type*} [ShiftLat X]

instance : Region.Pointed (cappedSet X) := ⟨capped_zero⟩
instance : Region.Lat (cappedSet X) := ⟨Capped.inf, Capped.sup⟩
instance : Region.ShiftClosed (cappedSet X) := ⟨Capped.shift⟩

lemma capped (x : Bnd X) : Capped x.val := x.mem

instance : Nonempty (Region (cappedSet X)) := ⟨0⟩

end

variable {X : Type*} [WBT X]

lemma tight (x : Bnd X) : Tight x.val := (capped x).tight

lemma exists_lub (s : Set (Bnd X)) (ne : s.Nonempty) (bd : BddAbove s) :
    ∃ x, IsLUB s x := by
  have h {b} (hb : b ∈ upperBounds s) : b.val ∈ upperBounds (Region.val '' s) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hb hy
  obtain ⟨b, hb⟩ := bd
  obtain ⟨x, hx⟩ := SortMetric.exists_lub _ (ne.image Region.val) ⟨b.val, h hb⟩
  obtain ⟨a, ha⟩ := ne
  exact ⟨⟨x, Capped.of_between a.mem b.mem (hx.1 ⟨a, ha, rfl⟩) (hx.2 (h hb))⟩,
    fun y hy => hx.1 ⟨y, hy, rfl⟩, fun _ hy => hx.2 (h hy)⟩

lemma exists_glb (s : Set (Bnd X)) (ne : s.Nonempty) (bd : BddBelow s) :
    ∃ x, IsGLB s x := by
  have h {b} (hb : b ∈ lowerBounds s) : b.val ∈ lowerBounds (Region.val '' s) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hb hy
  obtain ⟨b, hb⟩ := bd
  obtain ⟨x, hx⟩ := SortMetric.exists_glb _ (ne.image Region.val) ⟨b.val, h hb⟩
  obtain ⟨a, ha⟩ := ne
  exact ⟨⟨x, Capped.of_between b.mem a.mem (hx.2 (h hb)) (hx.1 ⟨a, ha, rfl⟩)⟩,
    fun y hy => hx.1 ⟨y, hy, rfl⟩, fun _ hy => hx.2 (h hy)⟩

open Classical in
instance : WindowLat (Region (cappedSet X)) where
  sSup s := epsilon (IsLUB s)
  sInf s := epsilon (IsGLB s)
  isLUB_csSup s ne bd := epsilon_spec (exists_lub s ne bd)
  isGLB_csInf s ne bd := epsilon_spec (exists_glb s ne bd)
  capped x := capped x
  strict := ⟨fun {x y} h =>
    lt_of_not_ge fun k => h.ne (Region.ext ((tight x).eq_of_len (tight y) h.le k))⟩

end Bnd

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARBnd

/- HW.AR.Reval -/
noncomputable section FromHWARReval

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

universe u

structure RevalKit {X : Type u} [ShiftLat X] (v : Val X) where
  Y : Type u
  [bt : BT Y]
  map : X → Y
  zero : map 0 = 0
  shift (x t) : map (AR.shift x t) = AR.shift (map x) t
  len (x) : AR.len (map x) = v x
  inf (x y) : map (x ⊓ y) = map x ⊓ map y
  sup (x y) : map (x ⊔ y) = map x ⊔ map y
  dense : DenseRange map

instance kitBldg {Z : Type*} [ShiftLat Z] {w : Val Z} (k : RevalKit w) : BT k.Y := k.bt

class RevalAPI : Prop where
  exists_reval {X : Type u} [ShiftLat X] (cap : ∀ x : X, Capped x) (v : Val X)
      (hv : v 0 = 0) (r : ℝ) (hs : ∀ x t, v (shift x t) = v x + r * t) :
    Nonempty (RevalKit v)

export RevalAPI (exists_reval)

lemma reval_bnd [RevalAPI.{u}] {X : Type u} [ShiftLat X] (v : Val (Bnd X))
    (hv : v 0 = 0) (r : ℝ) (hs : ∀ x t, v (shift x t) = v x + r * t) :
    Nonempty (RevalKit v) :=
  exists_reval (fun x => Region.capped_val.mp (Bnd.capped x)) v hv r hs

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARReval

/- HW.AR.Revaluation -/
noncomputable section FromHWARRevaluation

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

universe u

structure PoolHom {X Y : Type*} [ShiftLat X] [ShiftLat Y] (f : X → Y) : Prop where
  zero : f 0 = 0
  inf (x y) : f (x ⊓ y) = f x ⊓ f y
  sup (x y) : f (x ⊔ y) = f x ⊔ f y
  len (x) : AR.len (f x) = AR.len x
  shift (x s) : f (AR.shift x s) = AR.shift (f x) s

namespace PoolHom
variable {X Y : Type*} [ShiftLat X] [ShiftLat Y] {f : X → Y} (h : PoolHom f)
include h

lemma anchor (s : ℝ) : f (AR.anchor s) = AR.anchor s := by
  simp only [AR.anchor, h.shift, h.zero]

lemma clip (x : X) (a b : ℝ) : f (AR.clip x a b) = AR.clip (f x) a b := by
  simp only [AR.clip, h.sup, h.inf, h.anchor]

lemma mono : Monotone f := fun _ _ hxy => inf_eq_left.mp (by rw [← h.inf, inf_eq_left.mpr hxy])

lemma capped {x : X} (hx : Capped x) : Capped (f x) := by
  obtain ⟨a, b, g, k⟩ := hx
  refine ⟨a, b, ?_, ?_⟩ <;> rw [← h.anchor]
  · exact h.mono g
  · exact h.mono k

end PoolHom

namespace Revaluation

class IsD1 (X : Type*) [ValLat X] [PseudoMetricSpace X] : Prop where
  dist_d1 (x y : X) : dist x y = d1 x y

export IsD1 (dist_d1)

section
open UniformSpace Completion
variable {X : Type*} [ShiftLat X] [PseudoMetricSpace X] [IsD1 X]

lemma uc₂ {f : X → X → X}
    (h : ∀ x y z w, d1 (f x y) (f z w) ≤ d1 x z + d1 y w) : UniformContinuous₂ f := by
  apply LipschitzWith.uniformContinuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x, y⟩ ⟨z, w⟩
  simp only [Function.uncurry_apply_pair, Prod.dist_eq, dist_d1, NNReal.coe_ofNat]
  linarith [le_max_left (d1 x z) (d1 y w), le_max_right (d1 x z) (d1 y w), h x y z w]

local instance : Min (Completion X) := ⟨Completion.map₂ (· ⊓ ·)⟩
local instance : Max (Completion X) := ⟨Completion.map₂ (· ⊔ ·)⟩
local instance : Len (Completion X) := ⟨Completion.extension len⟩
local instance : Shift (Completion X) where
  shift x s := Completion.map (fun a => shift a s) x
  rate := rate X

local instance : ContinuousInf (Completion X) := ⟨continuous_map₂ continuous_fst continuous_snd⟩
local instance : ContinuousSup (Completion X) := ⟨continuous_map₂ continuous_fst continuous_snd⟩
local instance : ContinuousLen (Completion X) := ⟨continuous_extension⟩

lemma inf_coe (x y : X) : (x : Completion X) ⊓ y = ↑(x ⊓ y) :=
  map₂_coe_coe _ _ _ (uc₂ d1_inf_le)

lemma sup_coe (x y : X) : (x : Completion X) ⊔ y = ↑(x ⊔ y) :=
  map₂_coe_coe _ _ _ (uc₂ d1_sup_le)

lemma len_coe (x : X) : len (x : Completion X) = len x :=
  extension_coe (LipschitzWith.uniformContinuous (K := 1) (.of_dist_le_mul fun y z =>
    by rw [dist_d1 y z, NNReal.coe_one, one_mul, Real.dist_eq]; exact abs_sub_le_d1 y z)) x

lemma shift_coe (x : X) (s : ℝ) : shift (x : Completion X) s = ↑(shift x s) :=
  map_coe (f := fun y => shift y s) (Isometry.uniformContinuous (.of_dist_eq fun y z =>
    by rw [dist_d1, d1_shift, dist_d1])) x

omit [IsD1 X] in
lemma cont_shift {T : Type*} [TopologicalSpace T] {f : T → Completion X}
    (hf : Continuous f) (s : ℝ) : Continuous (fun x => shift (f x) s) :=
  Completion.continuous_map.comp hf

local instance : Lattice (Completion X) := by
  apply Lattice.mk'
  · refine fun x y => induction_on₂ x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [sup_coe, sup_coe, sup_comm]
  · refine fun x y z => induction_on₃ x y z ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [sup_coe, sup_coe, sup_coe, sup_coe, sup_assoc]
  · refine fun x y => induction_on₂ x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [inf_coe, inf_coe, inf_comm]
  · refine fun x y z => induction_on₃ x y z ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [inf_coe, inf_coe, inf_coe, inf_coe, inf_assoc]
  · refine fun x y => induction_on₂ x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [inf_coe, sup_coe, sup_inf_self]
  · refine fun x y => induction_on₂ x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [sup_coe, inf_coe, inf_sup_self]

local instance : ShiftLat (Completion X) where
  len_mono := by
    have k (x y : Completion X) : len (x ⊓ y) ≤ len y := by
      refine induction_on₂ x y ?_ ?_
      · exact isClosed_le (continuous_fst.inf continuous_snd).len continuous_snd.len
      · intro a b; rw [inf_coe, len_coe, len_coe]; exact len_mono inf_le_right
    intro x y h
    simpa only [inf_eq_left.mpr h] using k x y
  len_val x y := by
    refine induction_on₂ x y ?_ ?_
    · exact isClosed_eq ((continuous_fst.inf continuous_snd).len.add (continuous_fst.sup continuous_snd).len) (continuous_fst.len.add continuous_snd.len)
    · simp only [inf_coe, sup_coe, len_coe, len_val, implies_true]
  rate_nonneg := rate_nonneg (X := X)
  shift_zero x := by
    refine induction_on x ?_ ?_
    · exact isClosed_eq (cont_shift continuous_id 0) continuous_id
    · intro a; rw [shift_coe, shift_zero]
  shift_shift x s t := by
    refine induction_on x ?_ ?_
    · exact isClosed_eq (cont_shift (cont_shift continuous_id s) t) (cont_shift continuous_id (s + t))
    · intro a; rw [shift_coe, shift_coe, shift_coe, shift_shift]
  len_zero := (len_coe (0 : X)).trans len_zero
  len_shift x s := by
    refine induction_on x ?_ ?_
    · exact isClosed_eq (cont_shift continuous_id s).len (continuous_id.len.add continuous_const)
    · intro a; rw [shift_coe, len_coe, len_coe]; exact len_shift a s
  shift_mono s := by
    have k (x y : Completion X) : shift (x ⊓ y) s = shift x s ⊓ shift y s := by
      refine induction_on₂ x y ?_ ?_
      · exact isClosed_eq (cont_shift (continuous_fst.inf continuous_snd) s) ((cont_shift continuous_fst s).inf (cont_shift continuous_snd s))
      · intro a b; rw [inf_coe, shift_coe, shift_coe, shift_coe, inf_coe, shift_inf]
    intro x y h
    exact inf_eq_left.mp ((k x y).symm.trans (by rw [inf_eq_left.mpr h]))
  monotone_shift x s t h := by
    rw [← inf_eq_left]
    refine induction_on x ?_ ?_
    · exact isClosed_eq ((cont_shift continuous_id s).inf (cont_shift continuous_id t)) (cont_shift continuous_id s)
    · intro a; rw [shift_coe, shift_coe, inf_coe, inf_eq_left.mpr (monotone_shift a h)]

local instance : IsD1 (Completion X) where
  dist_d1 x y := by
    refine induction_on₂ x y ?_ ?_
    · exact isClosed_eq (continuous_fst.dist continuous_snd) (continuous_fst.d1 continuous_snd)
    · intro a b
      rw [Completion.dist_eq, dist_d1, d1_eq_sub, d1_eq_sub, sup_coe, inf_coe, len_coe, len_coe]

lemma coe_hom : PoolHom ((↑) : X → Completion X) :=
  ⟨rfl, fun _ _ => (inf_coe ..).symm, fun _ _ => (sup_coe ..).symm, len_coe,
    fun _ _ => (shift_coe ..).symm⟩

lemma d1_exists (A : Type u) [ShiftLat A] :
    ∃ (Y : Type u) (_ : ShiftLat Y) (_ : MetricSpace Y) (_ : IsD1 Y)
      (_ : CompleteSpace Y) (f : A → Y), PoolHom f ∧ DenseRange f := by
  let : PseudoMetricSpace A :=
    { dist := d1
      dist_self := d1_self
      dist_comm := d1_comm
      dist_triangle := d1_triangle }
  let : IsD1 A := ⟨fun _ _ => rfl⟩
  exact ⟨Completion A, inferInstance, inferInstance, inferInstance, inferInstance,
    (↑), coe_hom, denseRange_coe⟩
end

local instance : ExtendedAPI.{u} := extendedAPI

open ELat
variable {X : Type u} [ShiftLat X]
variable {Y : Type u} [ShiftLat Y] [MetricSpace Y] [IsD1 Y]

local instance : ELat Y where
  eGap x y := ENNReal.ofReal (gap x y)
  move := shift
  mass := rate Y
  mass_nonneg := rate_nonneg
  eGap_zero {x y} := by
    rw [ENNReal.ofReal_eq_zero]
    refine ⟨fun h => inf_eq_left.mp (dist_le_zero.mp ?_), fun h => (gap_of_le h).le⟩
    rw [dist_d1, d1_of_le inf_le_left]
    exact h
  eGap_chain h g := by
    rw [← ENNReal.ofReal_add (gap_nonneg ..) (gap_nonneg ..), gap_of_ge (h.trans g),
      gap_of_ge g, gap_of_ge h]
    congr 1
    ring
  eGap_inf _ _ := by rw [gap_inf]
  eGap_sup _ _ := by rw [gap_sup]
  move_zero := shift_zero
  move_move := shift_shift
  monotone_move := monotone_shift
  eGap_move _ _ _ := by rw [AR.gap_shift]
  eGap_move_self _ _ h := by rw [gap_of_ge (le_shift _ h), len_shift, add_sub_cancel_left]

lemma ed1 (x y : Y) : eD1 x y = edist x y := by
  rw [edist_dist, dist_d1, d1, ENNReal.ofReal_add (gap_nonneg ..) (gap_nonneg ..)]
  rfl

lemma finite {y : Y} (hy : Capped y) : eD y 0 < ⊤ := by
  have hf (a : ℝ) : eD (anchor a : Y) 0 < ⊤ :=
    (eD_move_self (0 : Y) a).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨a, b, h, k⟩ := hy
  have g : eD (anchor b : Y) (anchor a) < ⊤ :=
    (eD_triangle _ 0 _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨hf b, (eD_comm ..).trans_lt (hf a)⟩)
  have f := (eD_inf_right_le _ _ y).trans_lt g
  rw [inf_eq_right.mpr k, inf_eq_left.mpr h] at f
  exact (eD_triangle ..).trans_lt (ENNReal.add_lt_top.mpr ⟨f, hf a⟩)

variable [CompleteSpace Y]

local instance : Full Y := by
  apply full_of_full1
  intro u hu
  simp only [ed1] at hu ⊢
  have hc : CauchySeq u := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simpa [Function.comp_def, ← dist_edist] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hu
  obtain ⟨y, h⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨y, by simpa using h.edist (tendsto_const_nhds (x := y))⟩

lemma gap_val (x y : Part (0 : Y)) : gap x.val y.val = gap x y :=
  (ENNReal.ofReal_eq_ofReal_iff (gap_nonneg ..) (gap_nonneg ..)).mp (Part.eGap_val x y)

lemma dist_val (x y : Part (0 : Y)) : dist x.val y.val = d1 x y := by
  rw [dist_d1, d1, gap_val, gap_val, d1]

lemma len_of_val (x : Part (0 : Y)) : len x.val = len x := by
  have h := gap_sub_rev x.val (0 : Part (0 : Y)).val
  rw [gap_val, gap_val, gap_sub_rev, Part.val_zero, len_zero, len_zero, sub_zero, sub_zero] at h
  exact h.symm

lemma dense_of_d1 {B : Type*} [BT B] {f : X → B}
    (h : PoolHom f)
    (hd : ∀ y ε, 0 < ε → ∃ x, d1 (f x) y < ε) : DenseRange f := by
  intro y
  apply isClosed_closure.mem_of_tendsto (bt_tight y).tendsto_clip
  filter_upwards [eventually_gt_atTop 0] with t ht
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have hp : 0 < t - -t := by linarith
  obtain ⟨x, hx⟩ := hd y (ε ^ 2 / (t - -t)) (by positivity)
  refine ⟨_, mem_range_self (clip x (-t) t), ?_⟩
  rw [h.clip, dist_comm]
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  have hc := (sub_pos.mp hp).le
  refine (dist_sq_cap (inCap_clip _ hc) (inCap_clip _ hc)).trans_lt ?_
  exact (lt_div_iff₀' hp).mp ((d1_clip_le ..).trans_lt hx)

lemma of_d1 (cap : ∀ x : X, Capped x) {f : X → Y} (hf : PoolHom f) (hd : DenseRange f) :
    ∃ (B : Type u) (_ : BT B) (g : X → B), PoolHom g ∧ DenseRange g := by
  let g (x : X) : Part (0 : Y) := ⟨f x, finite (hf.capped (cap x))⟩
  have h : PoolHom g :=
    { zero := ELat.Part.ext (hf.zero.trans Part.val_zero.symm)
      inf := fun x y => ELat.Part.ext ((hf.inf ..).trans (Part.val_inf (g x) (g y)).symm)
      sup := fun x y => ELat.Part.ext ((hf.sup ..).trans (Part.val_sup (g x) (g y)).symm)
      len := fun _ => (len_of_val _).symm.trans (hf.len _)
      shift := fun x s => ELat.Part.ext ((hf.shift ..).trans (Part.val_shift (g x) s).symm) }
  refine ⟨_, inferInstance, g, h, dense_of_d1 h fun y ε he => ?_⟩
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (hd y.val) ε he
  exact ⟨x, by rwa [← dist_val, dist_comm]⟩

lemma exists_bt (cap : ∀ x : X, Capped x) :
    ∃ (B : Type u) (_ : BT B) (g : X → B), PoolHom g ∧ DenseRange g := by
  obtain ⟨_, _, _, _, _, _, hf, hd⟩ := d1_exists X
  exact of_d1 cap hf hd

abbrev newLat (v : Val X) (hv : v 0 = 0) (r : ℝ)
    (hs : ∀ x t, v (shift x t) = v x + r * t) : ShiftLat X where
  len := v
  len_mono := v.mono
  len_val := v.add
  zero := 0
  rate := r
  shift := shift
  rate_nonneg := by
    have h := v.mono (le_shift 0 zero_le_one)
    rw [hs] at h
    linarith
  shift_zero := shift_zero
  shift_shift := shift_shift
  len_zero := hv
  len_shift := hs
  shift_mono := shift_mono
  monotone_shift := monotone_shift

end Revaluation

lemma revalAPI : RevalAPI where
  exists_reval {X} _ cap v hv r hs := by
    obtain ⟨Y, bt, g, h, d⟩ := @Revaluation.exists_bt X (Revaluation.newLat v hv r hs) cap
    obtain ⟨z, i, s, l, t⟩ := h
    exact ⟨{ Y := Y, bt := bt, map := g, zero := z, shift := t, len := l,
             inf := i, sup := s, dense := d }⟩

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARRevaluation
