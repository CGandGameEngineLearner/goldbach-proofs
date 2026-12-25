import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M01Edge

/-!
ShaAV EdgeCollisionV port part 2/20 (9 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Gap ===
section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

namespace Val

variable {L : Type*} [Lattice L] (v : Val L)

def d1 (x y : L) : ℝ := v.gap x y + v.gap y x

lemma gap_eq (x y : L) : v.gap x y = v x - v (x ⊓ y) := rfl

lemma gap_eq_sup (x y : L) : v.gap x y = v (x ⊔ y) - v y := by
  linarith [v.gap_eq x y, v.add x y]

lemma gap_nonneg (x y : L) : 0 ≤ v.gap x y :=
  sub_nonneg.mpr (v.mono inf_le_left)

lemma gap_of_le {x y : L} (h : x ≤ y) : v.gap x y = 0 := by
  rw [gap_eq, inf_eq_left.mpr h, sub_self]

lemma gap_of_ge {x y : L} (h : y ≤ x) : v.gap x y = v x - v y := by
  rw [gap_eq, inf_eq_right.mpr h]

@[simp] lemma gap_self (x : L) : v.gap x x = 0 := v.gap_of_le le_rfl

lemma gap_sub_rev (x y : L) : v.gap x y - v.gap y x = v x - v y := by
  rw [gap_eq, gap_eq, inf_comm]
  ring

lemma sub_le_gap (x y : L) : v x - v y ≤ v.gap x y := by
  rw [← v.gap_sub_rev]
  exact sub_le_self _ (v.gap_nonneg ..)

@[simp] lemma gap_inf (x y : L) : v.gap x (x ⊓ y) = v.gap x y :=
  v.gap_of_ge inf_le_left

@[simp] lemma gap_inf' (x y : L) : v.gap x (y ⊓ x) = v.gap x y := by
  rw [inf_comm, gap_inf]

@[simp] lemma gap_sup (x y : L) : v.gap (x ⊔ y) y = v.gap x y := by
  rw [gap_of_ge _ le_sup_right, gap_eq_sup]

@[simp] lemma gap_sup' (x y : L) : v.gap (y ⊔ x) y = v.gap x y := by
  rw [sup_comm, gap_sup]

lemma gap_mono_left {x y : L} (h : x ≤ y) (z : L) : v.gap x z ≤ v.gap y z := by
  rw [gap_eq_sup, gap_eq_sup]
  exact sub_le_sub (v.mono (sup_le_sup h le_rfl)) le_rfl

lemma gap_anti_right (x : L) {y z : L} (h : y ≤ z) : v.gap x z ≤ v.gap x y :=
  sub_le_sub le_rfl (v.mono (inf_le_inf_left x h))

lemma gap_mono {x y z w : L} (hx : x ≤ y) (hz : w ≤ z) : v.gap x z ≤ v.gap y w :=
  (v.gap_mono_left hx z).trans (v.gap_anti_right y hz)

lemma gap_triangle (x y z : L) : v.gap x z ≤ v.gap x y + v.gap y z := by
  calc
    _ ≤ v.gap x (x ⊓ y ⊓ z) := v.gap_anti_right _ inf_le_right
    _ = v.gap x y + v.gap (x ⊓ y) z := by
      rw [gap_of_ge _ (inf_le_left.trans inf_le_left), gap_eq, gap_eq]
      ring
    _ ≤ _ := add_le_add le_rfl (v.gap_mono_left inf_le_right _)

lemma gap_sort (x y z w : L) :
    v.gap (x ⊓ y) (z ⊓ w) + v.gap (x ⊔ y) (z ⊔ w) ≤ v.gap x z + v.gap y w := by
  calc
    _ ≤ v.gap (x ⊓ y) ((x ⊓ z) ⊓ (y ⊓ w)) + v.gap (x ⊔ y) ((x ⊓ z) ⊔ (y ⊓ w)) := add_le_add (v.gap_anti_right _ (inf_le_inf inf_le_right inf_le_right))
        (v.gap_anti_right _ (sup_le_sup inf_le_right inf_le_right))
    _ = _ := by
      rw [gap_of_ge _ (inf_le_inf inf_le_left inf_le_left),
        gap_of_ge _ (sup_le_sup inf_le_left inf_le_left), gap_eq, gap_eq]
      linarith [v.add x y, v.add (x ⊓ z) (y ⊓ w)]

lemma gap_inf_le (x y z w : L) :
    v.gap (x ⊓ y) (z ⊓ w) ≤ v.gap x z + v.gap y w :=
  (le_add_of_nonneg_right (v.gap_nonneg ..)).trans (v.gap_sort ..)

lemma gap_sup_le (x y z w : L) :
    v.gap (x ⊔ y) (z ⊔ w) ≤ v.gap x z + v.gap y w :=
  (le_add_of_nonneg_left (v.gap_nonneg ..)).trans (v.gap_sort ..)

lemma d1_eq (x y : L) : v.d1 x y = v.gap x y + v.gap y x := rfl

lemma d1_eq_sub (x y : L) : v.d1 x y = v (x ⊔ y) - v (x ⊓ y) := by
  rw [d1_eq, gap_eq_sup, gap_eq, inf_comm]
  ring

lemma d1_nonneg (x y : L) : 0 ≤ v.d1 x y := add_nonneg (v.gap_nonneg ..) (v.gap_nonneg ..)

lemma d1_comm (x y : L) : v.d1 x y = v.d1 y x := add_comm ..

@[simp] lemma d1_self (x : L) : v.d1 x x = 0 := by simp [d1]

lemma d1_of_le {x y : L} (h : x ≤ y) : v.d1 x y = v y - v x := by
  rw [d1_eq, v.gap_of_le h, zero_add, v.gap_of_ge h]

lemma d1_of_ge {x y : L} (h : y ≤ x) : v.d1 x y = v x - v y :=
  (v.d1_comm ..).trans (v.d1_of_le h)

lemma gap_le_d1 (x y : L) : v.gap x y ≤ v.d1 x y :=
  le_add_of_nonneg_right (v.gap_nonneg ..)

lemma abs_sub_le_d1 (x y : L) : |v x - v y| ≤ v.d1 x y :=
  abs_sub_le_iff.mpr ⟨(v.sub_le_gap ..).trans (v.gap_le_d1 ..), by
    rw [d1_comm]
    exact (v.sub_le_gap ..).trans (v.gap_le_d1 ..)⟩

lemma d1_triangle (x y z : L) : v.d1 x z ≤ v.d1 x y + v.d1 y z := by
  unfold d1
  linarith [v.gap_triangle x y z, v.gap_triangle z y x]

lemma d1_sort (x y z w : L) :
    v.d1 (x ⊓ y) (z ⊓ w) + v.d1 (x ⊔ y) (z ⊔ w) ≤ v.d1 x z + v.d1 y w := by
  unfold d1
  linarith [v.gap_sort x y z w, v.gap_sort z w x y]

lemma d1_inf_le (x y z w : L) :
    v.d1 (x ⊓ y) (z ⊓ w) ≤ v.d1 x z + v.d1 y w :=
  (le_add_of_nonneg_right (v.d1_nonneg ..)).trans (v.d1_sort ..)

lemma d1_sup_le (x y z w : L) :
    v.d1 (x ⊔ y) (z ⊔ w) ≤ v.d1 x z + v.d1 y w :=
  (le_add_of_nonneg_left (v.d1_nonneg ..)).trans (v.d1_sort ..)

lemma gap_inf_right_le (x y z : L) :
    v.gap (x ⊓ z) (y ⊓ z) ≤ v.gap x y := by
  simpa using v.gap_inf_le x z y z

lemma gap_inf_left_le (x y z : L) :
    v.gap (x ⊓ y) (x ⊓ z) ≤ v.gap y z := by
  simpa using v.gap_inf_le x y x z

lemma gap_sup_right_le (x y z : L) :
    v.gap (x ⊔ z) (y ⊔ z) ≤ v.gap x y := by
  simpa using v.gap_sup_le x z y z

lemma gap_sup_left_le (x y z : L) :
    v.gap (x ⊔ y) (x ⊔ z) ≤ v.gap y z := by
  simpa using v.gap_sup_le x y x z

lemma d1_inf_right_le (x y z : L) :
    v.d1 (x ⊓ z) (y ⊓ z) ≤ v.d1 x y := by
  simpa using v.d1_inf_le x z y z

lemma d1_inf_left_le (x y z : L) :
    v.d1 (x ⊓ y) (x ⊓ z) ≤ v.d1 y z := by
  simpa using v.d1_inf_le x y x z

lemma d1_sup_right_le (x y z : L) :
    v.d1 (x ⊔ z) (y ⊔ z) ≤ v.d1 x y := by
  simpa using v.d1_sup_le x z y z

lemma d1_sup_left_le (x y z : L) :
    v.d1 (x ⊔ y) (x ⊔ z) ≤ v.d1 y z := by
  simpa using v.d1_sup_le x y x z

end Val

variable {L : Type*} [ValLat L]

lemma gap_eq (x y : L) : gap x y = len x - len (x ⊓ y) :=
  (lenVal L).gap_eq x y

lemma gap_eq_sup (x y : L) : gap x y = len (x ⊔ y) - len y :=
  (lenVal L).gap_eq_sup x y

lemma gap_nonneg (x y : L) : 0 ≤ gap x y :=
  (lenVal L).gap_nonneg x y

lemma gap_of_le {x y : L} (h : x ≤ y) : gap x y = 0 :=
  (lenVal L).gap_of_le h

lemma gap_of_ge {x y : L} (h : y ≤ x) : gap x y = len x - len y :=
  (lenVal L).gap_of_ge h

@[simp] lemma gap_self (x : L) : gap x x = 0 :=
  (lenVal L).gap_self x

lemma gap_sub_rev (x y : L) : gap x y - gap y x = len x - len y :=
  (lenVal L).gap_sub_rev x y

lemma sub_le_gap (x y : L) : len x - len y ≤ gap x y :=
  (lenVal L).sub_le_gap x y

@[simp] lemma gap_inf (x y : L) : gap x (x ⊓ y) = gap x y :=
  (lenVal L).gap_inf x y

@[simp] lemma gap_inf' (x y : L) : gap x (y ⊓ x) = gap x y :=
  (lenVal L).gap_inf' x y

@[simp] lemma gap_sup (x y : L) : gap (x ⊔ y) y = gap x y :=
  (lenVal L).gap_sup x y

@[simp] lemma gap_sup' (x y : L) : gap (y ⊔ x) y = gap x y :=
  (lenVal L).gap_sup' x y

lemma gap_mono_left {x y : L} (h : x ≤ y) (z : L) : gap x z ≤ gap y z :=
  (lenVal L).gap_mono_left h z

lemma gap_anti_right (x : L) {y z : L} (h : y ≤ z) : gap x z ≤ gap x y :=
  (lenVal L).gap_anti_right x h

lemma gap_mono {x y z w : L} (hx : x ≤ y) (hz : w ≤ z) : gap x z ≤ gap y w :=
  (lenVal L).gap_mono hx hz

lemma gap_triangle (x y z : L) : gap x z ≤ gap x y + gap y z :=
  (lenVal L).gap_triangle x y z

lemma gap_sort (x y z w : L) :
    gap (x ⊓ y) (z ⊓ w) + gap (x ⊔ y) (z ⊔ w) ≤ gap x z + gap y w :=
  (lenVal L).gap_sort x y z w

lemma gap_inf_le (x y z w : L) :
    gap (x ⊓ y) (z ⊓ w) ≤ gap x z + gap y w :=
  (lenVal L).gap_inf_le x y z w

lemma gap_sup_le (x y z w : L) :
    gap (x ⊔ y) (z ⊔ w) ≤ gap x z + gap y w :=
  (lenVal L).gap_sup_le x y z w

lemma d1_eq (x y : L) : d1 x y = gap x y + gap y x :=
  (lenVal L).d1_eq x y

lemma d1_eq_sub (x y : L) : d1 x y = len (x ⊔ y) - len (x ⊓ y) :=
  (lenVal L).d1_eq_sub x y

lemma d1_nonneg (x y : L) : 0 ≤ d1 x y :=
  (lenVal L).d1_nonneg x y

lemma d1_comm (x y : L) : d1 x y = d1 y x :=
  (lenVal L).d1_comm x y

@[simp] lemma d1_self (x : L) : d1 x x = 0 :=
  (lenVal L).d1_self x

lemma d1_of_le {x y : L} (h : x ≤ y) : d1 x y = len y - len x :=
  (lenVal L).d1_of_le h

lemma d1_of_ge {x y : L} (h : y ≤ x) : d1 x y = len x - len y :=
  (lenVal L).d1_of_ge h

lemma gap_le_d1 (x y : L) : gap x y ≤ d1 x y :=
  (lenVal L).gap_le_d1 x y

lemma abs_sub_le_d1 (x y : L) : |len x - len y| ≤ d1 x y :=
  (lenVal L).abs_sub_le_d1 x y

lemma d1_triangle (x y z : L) : d1 x z ≤ d1 x y + d1 y z :=
  (lenVal L).d1_triangle x y z

lemma d1_sort (x y z w : L) :
    d1 (x ⊓ y) (z ⊓ w) + d1 (x ⊔ y) (z ⊔ w) ≤ d1 x z + d1 y w :=
  (lenVal L).d1_sort x y z w

lemma d1_inf_le (x y z w : L) :
    d1 (x ⊓ y) (z ⊓ w) ≤ d1 x z + d1 y w :=
  (lenVal L).d1_inf_le x y z w

lemma d1_sup_le (x y z w : L) :
    d1 (x ⊔ y) (z ⊔ w) ≤ d1 x z + d1 y w :=
  (lenVal L).d1_sup_le x y z w

lemma gap_inf_right_le (x y z : L) :
    gap (x ⊓ z) (y ⊓ z) ≤ gap x y :=
  (lenVal L).gap_inf_right_le x y z

lemma gap_inf_left_le (x y z : L) :
    gap (x ⊓ y) (x ⊓ z) ≤ gap y z :=
  (lenVal L).gap_inf_left_le x y z

lemma gap_sup_right_le (x y z : L) :
    gap (x ⊔ z) (y ⊔ z) ≤ gap x y :=
  (lenVal L).gap_sup_right_le x y z

lemma gap_sup_left_le (x y z : L) :
    gap (x ⊔ y) (x ⊔ z) ≤ gap y z :=
  (lenVal L).gap_sup_left_le x y z

lemma d1_inf_right_le (x y z : L) :
    d1 (x ⊓ z) (y ⊓ z) ≤ d1 x y :=
  (lenVal L).d1_inf_right_le x y z

lemma d1_inf_left_le (x y z : L) :
    d1 (x ⊓ y) (x ⊓ z) ≤ d1 y z :=
  (lenVal L).d1_inf_left_le x y z

lemma d1_sup_right_le (x y z : L) :
    d1 (x ⊔ z) (y ⊔ z) ≤ d1 x y :=
  (lenVal L).d1_sup_right_le x y z

lemma d1_sup_left_le (x y z : L) :
    d1 (x ⊔ y) (x ⊔ z) ≤ d1 y z :=
  (lenVal L).d1_sup_left_le x y z

@[simp] lemma eval_lenVal (x : L) : lenVal L x = len x := rfl
@[simp] lemma gap_lenVal (x y : L) : (lenVal L).gap x y = gap x y := rfl
@[simp] lemma d1_lenVal (x y : L) : (lenVal L).d1 x y = d1 x y := rfl

variable [Strict L] {x y : L}

lemma eq_of_len {x y : L} (h : x ≤ y) (h' : len y ≤ len x) : x = y := by
  by_contra ne
  exact (strictMono_len (lt_of_le_of_ne h ne)).not_ge h'

lemma eq_of_len_eq (h : x ≤ y) (h' : len x = len y) : x = y :=
  eq_of_len h h'.ge

@[simp] lemma gap_eq_zero : gap x y = 0 ↔ x ≤ y :=
  ⟨fun h => inf_eq_left.mp (eq_of_len_eq inf_le_left (sub_eq_zero.mp h).symm), gap_of_le⟩

lemma le_of_gap (h : gap x y ≤ 0) : x ≤ y :=
  gap_eq_zero.mp (h.antisymm (gap_nonneg ..))

@[simp] lemma d1_eq_zero : d1 x y = 0 ↔ x = y := by
  rw [d1_eq, add_eq_zero_iff_of_nonneg (gap_nonneg ..) (gap_nonneg ..),
    gap_eq_zero, gap_eq_zero]
  exact le_antisymm_iff.symm

instance (priority := low) : IsModularLattice L where
  sup_inf_le_assoc_of_le {x} y {z} h := by
    refine (eq_of_len (sup_le (le_inf le_sup_left h)
      (inf_le_inf_right _ le_sup_right)) ?_).ge
    have : gap (x ⊓ z) (y ⊓ z) = gap x y := by
      rw [inf_eq_left.mpr h, gap_eq, gap_eq,
        ← inf_assoc, inf_eq_left.mpr (inf_le_left.trans h)]
    have hgap : gap ((x ⊔ y) ⊓ z) (y ⊓ z) ≤ gap x (y ⊓ z) := calc
      _ ≤ gap (x ⊔ y) y := gap_inf_right_le ..
      _ = _ := by rw [gap_sup, ← this, inf_eq_left.mpr h]
    rw [gap_of_ge (inf_le_inf_right _ le_sup_right), gap_eq_sup] at hgap
    exact sub_le_sub_iff_right _ |>.mp hgap

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Gap ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.SortMetric ===
/-!
# Lattice metrics; monotone convergence

Common features of rank lattices (metric like L¹) and WBT (like L²).
With metric completeness, suprema (for nonempty bounded-above sets) exist and are
limits in the monotone case; likewise for infima. Key: monotone nets are Cauchy
if bounded above (use Pythagoras along chains, looking at distances to an upper bound).

The resulting typeclass instances are not registered here; for that see the modules
`Rank` and `WBT`.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter Set
open scoped Topology

/-- Metrics occurring on our lattices, weak common interface. -/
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

end OAI.NumberTheory.HeckeWeil.AR.SortMetric
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.SortMetric ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.WindowSum ===
/-!
# Finite joins including zero

We use `ws` ('window sum') in a local lattice, where 0 is bottom of the window.
-/

section
namespace OAI.NumberTheory.HeckeWeil.AR

variable {α ι : Type*} [SemilatticeSup α] [Zero α]

/-- Window sum: finite join including zero, for use in pooled lattices. -/
def ws (s : Finset ι) (f : ι → α) : α :=
  s.fold (· ⊔ ·) 0 f

@[simp] lemma ws_empty (f : ι → α) : ws ∅ f = 0 :=
  Finset.fold_empty

lemma ws_insert [DecidableEq ι] {s : Finset ι} {i : ι} (h : i ∉ s) (f : ι → α) :
    ws (insert i s) f = f i ⊔ ws s f :=
  Finset.fold_insert h

lemma ws_le {s : Finset ι} {f : ι → α} {a : α} :
    ws s f ≤ a ↔ 0 ≤ a ∧ ∀ i ∈ s, f i ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [ws_insert h, sup_le_iff, ih, Finset.forall_mem_insert]
    exact and_left_comm

lemma ws_nonneg (s : Finset ι) (f : ι → α) : 0 ≤ ws s f :=
  (ws_le.mp (le_refl (ws s f))).1

lemma le_ws (f : ι → α) {s : Finset ι} {i : ι} (hi : i ∈ s) : f i ≤ ws s f :=
  (ws_le.mp (le_refl (ws s f))).2 i hi

end OAI.NumberTheory.HeckeWeil.AR
end

-- === END OAI.NumberTheory.HeckeWeil.AR.WindowSum ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Gauge.Tilt ===
section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness


namespace Param
/-- Clip radius in descent. -/
def C0 : ℝ := 1e20
/-- Offset range. -/
def r0 : ℝ := 64 * C0
end Param

open Param

def tilt (N : ℕ) (i : Fin N) : ℝ :=
  -(r0 * i.val / N)

def bucketStd (N : ℕ) [NeZero N] (k : ℕ) (j : Fin k) : Fin N :=
  ⟨j.val * N / k, by
    have hk : 0 < k := Fin.pos j
    rw [Nat.div_lt_iff_lt_mul hk, Nat.mul_comm N k]
    exact Nat.mul_lt_mul_of_pos_right j.isLt (NeZero.pos _)⟩


variable {N : ℕ}

lemma tilt_nonpos (i : Fin N) : tilt N i ≤ 0 := by
  rw [tilt, neg_nonpos]
  unfold r0 C0
  positivity

lemma tilt_large (i : Fin N) : -r0 < tilt N i := by
  have : (0:ℝ) < N := by exact_mod_cast Fin.pos i
  rw [tilt, neg_lt_neg_iff, div_lt_iff₀ this]
  gcongr
  · unfold r0 C0; norm_num
  · exact i.isLt

lemma tilt_strictAnti : StrictAnti (tilt N) := by
  intro i j h
  unfold tilt
  have := Fin.pos i
  gcongr
  · unfold r0 C0; norm_num
  · exact h

variable [NeZero N] {k : ℕ}

lemma bucketStd_mono : Monotone (bucketStd N k) := by
  intro i j h
  unfold bucketStd
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

lemma bucketStd_bounds (N : ℕ) [NeZero N] (j : Fin k) :
    (bucketStd N k j).val * k ≤ j.val * N ∧
      j.val * N < ((bucketStd N k j).val + 1) * k := by
  refine ⟨Nat.div_mul_le_self .., ?_⟩
  rw [← Nat.div_lt_iff_lt_mul (Fin.pos j)]
  exact Nat.lt_succ_self _

lemma bucketStd_tilt_bounds (N : ℕ) [NeZero N] (j : Fin k) :
    -(r0 * j.val / k) ≤ tilt N (bucketStd N k j) ∧
      tilt N (bucketStd N k j) ≤ -(r0 * j.val / k) + r0 / N := by
  generalize hi : bucketStd N k j = i
  have h := bucketStd_bounds N j
  rw [hi] at h
  have h₁ : (i.val:ℝ) * k ≤ j.val * N := by exact_mod_cast h.1
  have h₂ : (j.val:ℝ) * N < (i.val + 1 : ℝ) * k := by exact_mod_cast h.2
  have hN := NeZero.pos N
  have hk := Fin.pos j
  have : 0 < r0 := by unfold r0 C0; norm_num
  unfold tilt
  constructor
  · field_simp
    linarith
  · field_simp
    linarith


lemma bucketStd_prod (n : ℕ) (j : Fin (N * n)) :
    bucketStd N _ j = (finProdFinEquiv.symm j).1 := by
  apply Fin.ext
  change j.val * N / (N * n) = j.val / n
  rw [Nat.mul_comm _ N, Nat.mul_div_mul_left _ _ (NeZero.pos N)]

lemma bucketStd_perm (hk : N ∣ k) (p : Equiv.Perm (Fin N)) :
    ∃ e : Equiv.Perm (Fin k), ∀ j, bucketStd N k (e j) = p (bucketStd N k j) := by
  obtain ⟨n, rfl⟩ := hk
  refine ⟨(finProdFinEquiv.symm.trans (p.prodCongr (.refl (Fin n)))).trans finProdFinEquiv,
    fun j ↦ ?_⟩
  simp [bucketStd_prod]

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Gauge.Tilt ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Core ===
/-!
## Lattice and parameter symbol for thermal packing
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal


section Lattice

/-- Submodularity for real functions. -/
def Submod {L : Type*} [Lattice L] (f : L → ℝ) : Prop :=
  ∀ x y, f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y

/-- Dual to `Submod`. -/
def Supermod {L : Type*} [Lattice L] (f : L → ℝ) : Prop :=
  ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y)

/-- A nonempty closed interval. We use these for binning by the optimum test. -/
abbrev Seg (L : Type*) [LE L] := NonemptyInterval L

namespace Seg

variable {L : Type*} [Lattice L] (I : Seg L) {x y : L}

/-- Interval with given endpoint inequality. -/
def mk (h : x ≤ y) : Seg L := ⟨(x, y), h⟩

lemma fst_mem : I.fst ∈ I := ⟨le_rfl, I.fst_le_snd⟩
lemma snd_mem : I.snd ∈ I := ⟨I.fst_le_snd, le_rfl⟩
lemma mem_mono {J : Seg L} (h : J ≤ I) (hx : x ∈ J) : x ∈ I :=
  ⟨h.1.trans hx.1, hx.2.trans h.2⟩

lemma inf_mem (hx : x ∈ I) (hy : y ∈ I) : x ⊓ y ∈ I :=
  ⟨le_inf hx.1 hy.1, inf_le_of_left_le hx.2⟩
lemma sup_mem (hx : x ∈ I) (hy : y ∈ I) : x ⊔ y ∈ I :=
  ⟨le_sup_of_le_left hx.1, sup_le hx.2 hy.2⟩

/-- Left subinterval ending at x. -/
def left (h : x ∈ I) : Seg L := mk h.1

/-- Right subinterval starting at x. -/
def right (h : x ∈ I) : Seg L := mk h.2

lemma left_le (h : x ∈ I) : I.left h ≤ I := ⟨le_rfl, h.2⟩
lemma right_le (h : x ∈ I) : I.right h ≤ I := ⟨h.1, le_rfl⟩

/-- Restriction of a cut to a segment. -/
def res (x : L) : L := I.fst ⊔ (x ⊓ I.snd)

lemma res_mem (x : L) : I.res x ∈ I := ⟨le_sup_left, sup_le I.fst_le_snd inf_le_right⟩

lemma res_eq (h : x ∈ I) : I.res x = x := by simp [res, h.1, h.2]

lemma res_mono : Monotone I.res := fun _ _ h => sup_le_sup_left (inf_le_inf_right _ h) _

section
variable [BoundedOrder L]

lemma top_fst : (⊤ : Seg L).fst = ⊥ := rfl
lemma top_snd : (⊤ : Seg L).snd = ⊤ := rfl
lemma mem_top (x : L) : x ∈ (⊤ : Seg L) := ⟨bot_le, le_top⟩

@[simp] lemma res_bot : I.res ⊥ = I.fst := by simp [res]
@[simp] lemma res_top : I.res ⊤ = I.snd := by simp [res, I.fst_le_snd]

end

/-- Increment across a segment. -/
@[simp] lemma left_fst (h : x ∈ I) : (I.left h).fst = I.fst := rfl
@[simp] lemma left_snd (h : x ∈ I) : (I.left h).snd = x := rfl
@[simp] lemma right_fst (h : x ∈ I) : (I.right h).fst = x := rfl
@[simp] lemma right_snd (h : x ∈ I) : (I.right h).snd = I.snd := rfl
def d (f : L → ℝ) : ℝ := f I.snd - f I.fst

lemma d_nonneg {f : L → ℝ} (h : Monotone f) : 0 ≤ I.d f :=
  sub_nonneg.mpr (h I.fst_le_snd)

lemma d_split (h : x ∈ I) (f : L → ℝ) :
    (I.left h).d f + (I.right h).d f = I.d f := by simp [d, left, right, mk]

end Seg

/-- Superadditive quantity on intervals. -/
structure Budget {L : Type*} [Lattice L] (cost : Seg L → ℝ) : Prop where
  nn (I) : 0 ≤ cost I
  split (I : Seg L) {x : L} (h : x ∈ I) : cost (I.left h) + cost (I.right h) ≤ cost I

lemma Budget.mono {L : Type*} [Lattice L] {cost : Seg L → ℝ}
    (b : Budget cost) : Monotone cost := by
  intro I J h
  have h₁ := J.mem_mono h I.snd_mem
  have h₂ : I.fst ∈ J.left h₁ := ⟨h.1, I.fst_le_snd⟩
  have left := le_of_add_le_of_nonneg_left (b.split J h₁) (b.nn _)
  exact (le_of_add_le_of_nonneg_right (b.split _ h₂) (b.nn _)).trans left

end Lattice

open scoped BigOperators

/-- Alphabet size. -/
def N (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι

theorem N_pos (ι : Type*) [Fintype ι] [Nonempty ι] : 0 < N ι := by
  exact Nat.cast_pos.mpr Fintype.card_pos

section
variable {ι : Type*} [Fintype ι] {f g : ι → ℝ} {a : ℝ}

lemma avg_le (h : ∀ i, f i ≤ g i) : (𝔼 i, f i) ≤ 𝔼 i, g i :=
  Finset.expect_le_expect fun i _ => h i
lemma avg_nn (h : ∀ i, 0 ≤ f i) : 0 ≤ 𝔼 i, f i :=
  Finset.expect_nonneg fun i _ => h i
lemma avg_congr (h : ∀ i, f i = g i) : (𝔼 i, f i) = 𝔼 i, g i := by rw [funext h]
lemma N_mul_avg (f : ι → ℝ) : N ι * (𝔼 i, f i) = ∑ i, f i := by
  simp [N]
lemma single_le_avg (h : ∀ i, 0 ≤ f i) (i : ι) : f i ≤ N ι * (𝔼 i, f i) := by
  rw [N_mul_avg]
  exact Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ i)

variable [Nonempty ι]

lemma avg_le_const (h : ∀ i, f i ≤ a) : (𝔼 i, f i) ≤ a :=
  Finset.expect_le Finset.univ_nonempty (fun i _ => h i)
lemma le_avg (h : ∀ i, a ≤ f i) : a ≤ 𝔼 i, f i :=
  Finset.le_expect Finset.univ_nonempty (fun i _ => h i)
end

section

variable (p : Param)

/-- Thermal exponents `ρ`, `θ` sum to one. -/
private lemma exPowC (x : ℝ) (n : ℕ) : ∃ y : ℝ, y = x ^ n := ⟨x ^ n, rfl⟩
private lemma exPowC_pos (x : ℝ) (hx : 0 < x) (n : ℕ) : 0 < (exPowC x n).choose := by
  rw [(exPowC x n).choose_spec]; exact pow_pos hx n
def θ : ℝ := 1 / (exPowC p.P 80).choose
lemma θ_eq (p : Param) : θ p = 1 / p.P ^ 80 := by
  change 1 / (exPowC p.P 80).choose = _; rw [(exPowC p.P 80).choose_spec]

def ρ : ℝ := 1 - θ p

/-- Scale relating margin and slope. -/
def K : ℝ := 1 / ρ p + 1 / θ p

/-- Probe cap. -/
def M : ℝ := p.P^2

/-- Slack parameter for near-extremality. -/
def δ : ℝ := 1 / (exPowC p.P 1000).choose
lemma δ_eq (p : Param) : δ p = 1 / p.P ^ 1000 := by
  change 1 / (exPowC p.P 1000).choose = _; rw [(exPowC p.P 1000).choose_spec]

lemma ρ_add_θ : ρ p + θ p = 1 := sub_add_cancel _ _
lemma θ_pos : 0 < θ p := one_div_pos.mpr (exPowC_pos p.P p.P_pos 80)

set_option maxRecDepth 4096 in
lemma ρ_half : 1/2 < ρ p := by
  unfold ρ; rw [θ_eq]
  have hX : (2 : ℝ) ≤ p.X := by
    rw [Param.X, p.r_eq]; have ht : 1 ≤ p.t := p.t_pos
    calc (2 : ℝ) = ((2 ^ 1 : ℕ) : ℝ) := by norm_num
      _ ≤ ((2 ^ p.t : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by decide) ht
  have hX10 : (2 : ℝ) ≤ p.X ^ 10 := le_trans hX (by
    calc p.X = p.X ^ 1 := (pow_one _).symm
      _ ≤ p.X ^ 10 := pow_le_pow_right₀ (by linarith) (by decide))
  have hP : (2 : ℝ) ≤ p.P := le_trans hX10 (by
    dsimp [Param.P]
    calc p.X ^ 10 = (p.X ^ 10) ^ 1 := (pow_one _).symm
      _ ≤ (p.X ^ 10) ^ 10 := pow_le_pow_right₀ (by linarith) (by decide))
  generalize p.P = P at hP ⊢
  have hP2 : (2 : ℝ) < P ^ 2 := by nlinarith only [hP]
  have hP80 : (2 : ℝ) < P ^ 80 := lt_of_lt_of_le hP2 (pow_le_pow_right₀ (by linarith only [hP]) (by omega))
  have hdiv : (1 : ℝ) / P ^ 80 < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hP80
  linarith only [hdiv]

lemma ρ_lt_one : ρ p < 1 := sub_lt_self _ (θ_pos p)

lemma ρ_pos : 0 < ρ p := lt_trans (by norm_num) (ρ_half p)

lemma K_eq : K p = 1 / (ρ p * θ p) := by
  unfold K
  have := θ_pos p
  have := ρ_pos p
  field_simp
  linear_combination ρ_add_θ p

lemma K_pos : 0 < K p := K_eq p ▸ one_div_pos.mpr (mul_pos (ρ_pos p) (θ_pos p))

lemma K_ρ : K p * ρ p = 1 / θ p := by
  rw [K_eq]
  field_simp [(ρ_pos p).ne']
lemma K_θ : K p * θ p = 1 / ρ p := by
  rw [K_eq]
  field_simp [(θ_pos p).ne']

lemma M_pos : 0 < M p := by have h := p.P_pos; dsimp [M]; positivity
lemma δ_pos : 0 < δ p := one_div_pos.mpr (exPowC_pos p.P p.P_pos 1000)

end

end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Core ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Bits ===
/-!
# Basic API for balanced readings
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

variable {α : Type*}

/-- Register with alphabet α. -/
structure Reg (α : Type*) where
  bits : Finset ℕ
  code : (bits → Bool) ≃ α

def Reg.apply (r : Reg α) (w : TapeBits) : α := r.code (fun i => w i)

instance : CoeFun (Reg α) (fun _ => TapeBits → α) :=
  ⟨Reg.apply⟩

lemma Reg.dep (r : Reg α) : DependsOn r r.bits :=
  fun _ _ h => congrArg r.code (funext fun i => h i i.prop)

/-- Truncation to specified bits, extended by false. -/
def truncBits {I : Finset ℕ} (x : I → Bool) : TapeBits :=
  fun i => if h : i ∈ I then x ⟨i,h⟩ else false

/-- Fraction satisfying P on a finite type. -/
def frac (P : α → Prop) : ℝ := (Nat.card {a // P a} : ℝ) / Nat.card α

open Filter

/-- Probability on TapeBits. We only care about cylinder events, but it can be convenient
that this extension is finitely additive and invariant under gates without restrictions. -/
def prob (P : TapeBits → Prop) : ℝ :=
  limUnder ((Ultrafilter.of atTop).toFilter) fun I : Finset ℕ =>
    frac (fun x : I → Bool => P (truncBits x))

/-- Depends on finitely many bits. -/
def Local (f : TapeBits → α) : Prop := ∃ I : Finset ℕ, DependsOn f I

/-- Uniform output on the alphabet α. -/
structure Balanced (r : TapeBits → α) : Prop where
  isLocal : Local r
  finite : Finite α
  prob_eq (a : α) : prob (fun w => r w = a) = (Nat.card α : ℝ)⁻¹

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Bits ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.GeometryDefs ===
section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval
export OAI.NumberTheory.Transcendence.Schanuel.CAT (chord)

/-- Norm in a pointed metric space. -/
def size {X : Type*} [Dist X] [Zero X] (x : X) : ℝ := dist x 0

/-- Polarization. -/
def pair {X : Type*} [Dist X] [Zero X] (x y : X) : ℝ :=
  (size x ^ 2 + size y ^ 2 - dist x y ^ 2) / 2

/-- Complete pointed CAT(0) space. -/
class Cat (X : Type*) extends MetricSpace X, Zero X where
  comparison : Space X
  complete : CompleteSpace X

instance instCatComparison {X : Type*} [Cat X] : Space X := Cat.comparison
instance instCatComplete {X : Type*} [Cat X] : CompleteSpace X := Cat.complete

def halfChord {X : Type*} [MetricSpace X] [Space X] (x y : X) : X :=
  chord x y ⟨1 / 2, by constructor <;> norm_num⟩

class Dil (X : Type*) where
  dil : ℝ → X → X
export Dil (dil)

/-- CAT(0) cone via dilations; convention always sending negative factors to 0. -/
class Cone (X : Type*) extends Cat X, Dil X where
  dil_nonpos {t} (ht : t ≤ 0) (x : X) : dil t x = 0
  dil_one (x : X) : dil 1 x = x
  dil_mul {t s} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : X) : dil (t * s) x = dil t (dil s x)
  dist_dil {t} (ht : 0 ≤ t) (x y : X) : dist (dil t x) (dil t y) = t * dist x y
  dist_dil_self {t s} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : X) :
    dist (dil t x) (dil s x) = |t - s| * size x

namespace Cone
export Dil (dil)
end Cone
export Cone (dil_nonpos dil_one dil_mul dist_dil dist_dil_self)

/-- Cone vector sum. Not generally associative! -/
def cadd {X : Type*} [Cone X] (x y : X) : X := dil 2 (halfChord x y)

/-- With a designated axis, possibly degenerate (zero rate). -/
class Axial (X : Type*) extends Cat X, Axis X where
  dist_sq_shift (x y : X) (s : ℝ) :
    dist (shift x s) y ^ 2 = dist x y ^ 2 + 2 * s * (len x - len y) + rate * s ^ 2
export Axial (dist_sq_shift)

class AxialCone (X : Type*) extends Cone X, Axial X

class WBT (X : Type*) extends Axial X, ShiftLat X where
  dist_sq_sort (x y z w : X) :
    dist (x ⊓ y) (z ⊓ w) ^ 2 + dist (x ⊔ y) (z ⊔ w) ^ 2 ≤
    dist x z ^ 2 + dist y w ^ 2
export WBT (dist_sq_sort)

/-- Tight part, closure of points lying between anchors. -/
def tightSet (X : Type*) [WBT X] : Set X := closure {x | Capped x}
def Tight {X : Type*} [WBT X] (x : X) : Prop := x ∈ tightSet X

/-- Complete BT lattice. -/
class BT (X : Type*) extends WBT X where
  tight : ∀ x : X, Tight x

/-- Weak BT with cone structure. -/
class WBTCone (X : Type*) extends WBT X, AxialCone X where
  dil_mono (t : ℝ) : Monotone (dil t : X → X)
export WBTCone (dil_mono)

class BTCone (X : Type*) extends BT X, WBTCone X

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.GeometryDefs ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Shift ===
/-!
# Scalar translations, bounds and clipping

Basic API for `Axis`, `ShiftLat`, `Capped`, `clip`. No metric or strictness
required. The last few lemmas use modularity of the lattice.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

section
variable {X : Type*} [Axis X]

@[simp] lemma shift_zero_eq (x : X) : shift x 0 = x := shift_zero x
@[simp] lemma len_zero_eq : len (0 : X) = 0 := len_zero
@[simp] lemma anchor_zero : anchor 0 = (0 : X) := shift_zero _

lemma shift_origin (t : ℝ) : shift (0 : X) t = anchor t := rfl

lemma shift_add (x : X) (s t : ℝ) : shift x (s + t) = shift (shift x s) t :=
  (shift_shift ..).symm

lemma shift_anchor (s t : ℝ) : shift (anchor s : X) t = anchor (s + t) := shift_shift ..

@[simp] lemma len_anchor (t : ℝ) : len (anchor t : X) = rate X * t := by
  rw [anchor, len_shift, len_zero, zero_add]

@[simp] lemma shift_neg_shift (x : X) (s : ℝ) : shift (shift x (-s)) s = x := by
  rw [shift_shift, neg_add_cancel, shift_zero]

@[simp] lemma shift_shift_neg (x : X) (s : ℝ) : shift (shift x s) (-s) = x := by
  rw [shift_shift, add_neg_cancel, shift_zero]

lemma shift_right_comm (x : X) (s t : ℝ) : shift (shift x s) t = shift (shift x t) s := by
  rw [shift_shift, shift_shift, add_comm]

end

variable {X : Type*} [ShiftLat X] {x y : X} {s t a b : ℝ}

@[simp] lemma shift_le_shift_iff : shift x s ≤ shift y s ↔ x ≤ y :=
  ⟨fun h => by simpa using shift_mono (-s) h, fun h => shift_mono s h⟩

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

@[simp] lemma shiftIso_apply (s : ℝ) (x : X) : shiftIso s x = shift x s := rfl
@[simp] lemma shiftIso_symm_apply (s : ℝ) (x : X) :
    (shiftIso s).symm x = shift x (-s) := rfl

lemma shift_inf (x y : X) (s : ℝ) : shift (x ⊓ y) s = shift x s ⊓ shift y s :=
  (shiftIso s).map_inf x y

lemma shift_sup (x y : X) (s : ℝ) : shift (x ⊔ y) s = shift x s ⊔ shift y s :=
  (shiftIso s).map_sup x y

lemma anchor_mono : Monotone (anchor : ℝ → X) := monotone_shift _

lemma le_shift (x : X) (hs : 0 ≤ s) : x ≤ shift x s := by
  simpa using monotone_shift x hs

lemma shift_le (x : X) (hs : s ≤ 0) : shift x s ≤ x := by
  simpa using monotone_shift x hs

lemma anchor_nonneg (hs : 0 ≤ s) : (0 : X) ≤ anchor s := le_shift _ hs
lemma anchor_nonpos (hs : s ≤ 0) : (anchor s : X) ≤ 0 := shift_le _ hs

@[simp] lemma gap_shift (x y : X) (s : ℝ) :
    gap (shift x s) (shift y s) = gap x y := by
  rw [gap_eq, ← shift_inf, len_shift, len_shift, add_sub_add_right_eq_sub, gap_eq]

@[simp] lemma d1_shift (x y : X) (s : ℝ) :
    d1 (shift x s) (shift y s) = d1 x y := by simp [d1]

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

@[simp] lemma capped_anchor (s : ℝ) : Capped (anchor s : X) := ⟨_, _, le_rfl, le_rfl⟩

@[simp] lemma capped_zero : Capped (0 : X) := by simpa using capped_anchor (X := X) 0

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

@[simp] lemma capped_clip (x : X) (a b : ℝ) : Capped (clip x a b) := by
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

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Shift ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Rank ===
/-!
# Metric completeness and rank lattices

Analysis on `RankLat` via `SortMetric` — in particular the constructor
`RankLat.of` from metric completeness, and sup/inf convergence instances.
Also more generally the `ContinuousLen` property and continuity API.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter
open scoped Topology

section

class ContinuousLen (L : Type*) [TopologicalSpace L] [Len L] : Prop where
  continuous_len : Continuous (len : L → ℝ)

export ContinuousLen (continuous_len)

variable {L : Type*} [TopologicalSpace L]

section
variable [Len L] [ContinuousLen L]

lemma ar_tendsto_len {ι : Type*} {l : Filter ι}
    {f : ι → L} {a : L}
    (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => len (f i)) l (𝓝 (len a)) :=
  (continuous_len.tendsto _).comp hf

lemma ar_cont_len {ι : Type*} [TopologicalSpace ι]
    {f : ι → L}
    (hf : Continuous f) :
    Continuous (fun i => len (f i)) :=
  continuous_len.comp hf

end

variable [ValLat L] [ContinuousLen L] [ContinuousInf L]

lemma continuous_gap : Continuous (fun p : L × L => gap p.1 p.2) :=
  (ar_cont_len continuous_fst).sub (ar_cont_len (continuous_fst.inf continuous_snd))

lemma ar_tendsto_gap {ι : Type*} {l : Filter ι}
    {f : ι → L} {g : ι → L} {a : L} {b : L}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => gap (f i) (g i)) l (𝓝 (gap a b)) :=
  (ar_tendsto_len hf).sub (ar_tendsto_len ((continuous_inf.tendsto (a, b)).comp (hf.prodMk_nhds hg)))

lemma ar_cont_gap {ι : Type*} [TopologicalSpace ι]
    {f : ι → L} {g : ι → L}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => gap (f i) (g i)) :=
  continuous_gap.comp (hf.prodMk hg)

lemma continuous_d1 : Continuous (fun p : L × L => d1 p.1 p.2) :=
  continuous_gap.add (ar_cont_gap continuous_snd continuous_fst)

lemma ar_tendsto_d1 {ι : Type*} {l : Filter ι}
    {f : ι → L} {g : ι → L} {a : L} {b : L}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => d1 (f i) (g i)) l (𝓝 (d1 a b)) :=
  (ar_tendsto_gap hf hg).add (ar_tendsto_gap hg hf)

lemma ar_cont_d1 {ι : Type*} [TopologicalSpace ι]
    {f : ι → L} {g : ι → L}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => d1 (f i) (g i)) :=
  continuous_d1.comp (hf.prodMk hg)

end

section
variable (L : Type*) [ValLat L]

/-- If no metric is given we can use d1. -/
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

/-- Constructor. -/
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

@[simp] lemma len_bot_eq : len (⊥ : L) = 0 := len_bot (L := L)

@[simp] lemma len_top : len (⊤ : L) = total L := rfl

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

@[simp] lemma dist_bot (x : L) : dist x ⊥ = len x := by
  rw [dist_eq_d1, d1_of_ge bot_le, len_bot, sub_zero]

@[simp] lemma dist_top (x : L) : dist x ⊤ = total L - len x := by
  rw [dist_eq_d1, d1_of_le le_top, len_top]

lemma dist_rank_of_le {x y : L} (h : x ≤ y) : dist x y = len y - len x := by
  rw [dist_eq_d1, d1_of_le h]

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Rank ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
