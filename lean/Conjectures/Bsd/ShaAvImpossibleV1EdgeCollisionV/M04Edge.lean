import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M03Edge

/-!
ShaAV EdgeCollisionV port part 4/20 (9 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.GapSum ===
/-!
# Gaps of sums. Rank additivity defects.

* Gap from `x` to `y` subadditive on joins (in `x`) or meets (in `y`).
* `redundancy` = defect in rank additivity on a finite family. Monotone in the
  indexing finset; monotone in the family members.
* `Nominal s x w e` for almost direct family `x` of approximate ranks `w`,
  both claims within summed error budget `e`.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

variable {L α : Type*}

namespace Val
variable [Lattice L] (v : Val L)

lemma gap_add_source (x y z : L) : v.gap (x ⊔ y) z ≤ v.gap x z + v.gap y z := by
  simpa only [sup_idem] using v.gap_sup_le x y z z

lemma gap_add_target (x y z : L) : v.gap x (y ⊓ z) ≤ v.gap x y + v.gap x z := by
  simpa only [inf_idem] using v.gap_inf_le x x y z

lemma gap_sup_sum [OrderBot L] (s : Finset α) (x : α → L) (z : L) :
    v.gap (s.sup x) z ≤ ∑ i ∈ s, v.gap (x i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.gap_of_le bot_le]
  | insert i s h ih =>
    rw [Finset.sup_insert, Finset.sum_insert h]
    exact (v.gap_add_source ..).trans (add_le_add le_rfl ih)

lemma gap_ws_sum [Zero L] (s : Finset α) (x : α → L) {z : L} (hz : 0 ≤ z) :
    v.gap (ws s x) z ≤ ∑ i ∈ s, v.gap (x i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.gap_of_le hz]
  | insert i s h ih =>
    rw [ws_insert h, Finset.sum_insert h]
    exact (v.gap_add_source ..).trans (add_le_add le_rfl ih)

end Val

section
variable [ValLat L]

lemma gap_add_source (x y z : L) : gap (x ⊔ y) z ≤ gap x z + gap y z :=
  (lenVal L).gap_add_source ..

lemma gap_add_target (x y z : L) : gap x (y ⊓ z) ≤ gap x y + gap x z :=
  (lenVal L).gap_add_target ..

lemma gap_sup_sum [OrderBot L] (s : Finset α) (x : α → L) (z : L) :
    gap (s.sup x) z ≤ ∑ i ∈ s, gap (x i) z :=
  (lenVal L).gap_sup_sum ..

lemma gap_ws_sum [Zero L] (s : Finset α) (x : α → L) {z : L} (hz : 0 ≤ z) :
    gap (ws s x) z ≤ ∑ i ∈ s, gap (x i) z :=
  (lenVal L).gap_ws_sum s x hz

end

variable [RankLat L]

lemma gap_le_len (x y : L) : gap x y ≤ len x :=
  sub_le_self _ (len_nonneg _)

lemma len_add_sup (x y : L) : len (x ⊔ y) ≤ len x + len y := by
  rw [← len_val]
  exact le_add_of_nonneg_left (len_nonneg _)

lemma len_sum (s : Finset α) (x : α → L) :
    len (s.sup x) ≤ ∑ i ∈ s, len (x i) := by
  simpa [gap_eq] using gap_sup_sum s x ⊥

/-- Directness defect. -/
def redundancy (s : Finset α) (x : α → L) :=
  (∑ i ∈ s, len (x i)) - len (s.sup x)

lemma redundancy_nonneg (s : Finset α) (x : α → L) : 0 ≤ redundancy s x :=
  sub_nonneg.mpr (len_sum ..)

lemma len_sum_eq (s : Finset α) (x : α → L) :
    len (s.sup x) = (∑ i ∈ s, len (x i)) - redundancy s x :=
  (sub_sub_cancel _ _).symm

variable {s t : Finset α} {x y : α → L}

lemma redundancy_union [DecidableEq α] (h : Disjoint s t) (x : α → L) :
    redundancy (s ∪ t) x = redundancy s x + redundancy t x + len (s.sup x ⊓ t.sup x) := by
  unfold redundancy
  rw [Finset.sum_union h, Finset.sup_union]
  linarith [len_val (s.sup x) (t.sup x)]

lemma redundancy_insert [DecidableEq α] {i} (h : i ∉ s) (x : α → L) :
    redundancy (insert i s) x = redundancy s x + len (x i ⊓ s.sup x) := by
  unfold redundancy
  rw [Finset.sum_insert h, Finset.sup_insert]
  linarith [len_val (x i) (s.sup x)]

lemma redundancy_subset (h : s ⊆ t) (x : α → L) :
    redundancy s x ≤ redundancy t x := by
  classical
  rw [← Finset.union_sdiff_of_subset h, redundancy_union Finset.disjoint_sdiff]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (redundancy_nonneg ..)) (len_nonneg _)

lemma redundancy_mono (h : ∀ i ∈ s, x i ≤ y i) : redundancy s x ≤ redundancy s y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [redundancy]
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [redundancy_insert hi, redundancy_insert hi]
    exact add_le_add (ih h.2)
      (len_mono (inf_le_inf h.1 (Finset.sup_mono_fun h.2)))

/-- Nominal masses of almost-direct cells. -/
def Nominal (s : Finset α) (x : α → L) (w : α → ℝ) (e : ℝ) : Prop :=
  (∑ i ∈ s, |len (x i) - w i|) + redundancy s x ≤ e

namespace Nominal

variable {w : α → ℝ} {e : ℝ} (h : Nominal s x w e)
include h

lemma mono {e' : ℝ} (he : e ≤ e') : Nominal s x w e' := le_trans h he

lemma error : (∑ i ∈ s, |len (x i) - w i|) ≤ e :=
  le_trans (le_add_of_nonneg_right (redundancy_nonneg ..)) h

lemma direct : redundancy s x ≤ e := by
  unfold Nominal at h
  refine le_trans (le_add_of_nonneg_left ?_) h
  exact Finset.sum_nonneg (fun i _ => abs_nonneg _)

lemma subset (ht : t ⊆ s) : Nominal t x w e :=
  le_trans (add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => abs_nonneg _))
    (redundancy_subset ht x)) h

lemma sum_len : |(∑ i ∈ s, len (x i)) - ∑ i ∈ s, w i| ≤ e := by
  rw [← Finset.sum_sub_distrib]
  exact le_trans (Finset.abs_sum_le_sum_abs ..) h.error

lemma span : |len (s.sup x) - ∑ i ∈ s, w i| ≤ e := by
  rw [len_sum_eq, sub_right_comm, ← Finset.sum_sub_distrib]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_of_nonneg (redundancy_nonneg ..)]
  exact le_trans (add_le_add (Finset.abs_sum_le_sum_abs ..) le_rfl) h

end Nominal

lemma Nominal.inf_univ [Fintype α] {w : α → ℝ} {e : ℝ} (h : Nominal Finset.univ x w e)
    (hd : Disjoint s t) :
    len (s.sup x ⊓ t.sup x) ≤ e := by
  classical
  have g := (h.subset (Finset.subset_univ (s ∪ t))).direct
  rw [redundancy_union hd] at g
  exact le_trans (le_add_of_nonneg_left
    (add_nonneg (redundancy_nonneg ..) (redundancy_nonneg ..))) g

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.GapSum ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Game.Basic ===
/-!
## The test game and its value

For each threshold `z` minimize the sum of two testing costs on a lattice interval.
This is the level-set form of the thermal variational problem (the integrated value
on the whole lattice plays the rôle of `exp m`). It makes the superadditive budget
and exact splitting at an optimizer particularly transparent.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open Real MeasureTheory

/-- A pair of masses, submodular on the incoming side and supermodular outgoing. -/
structure Game (p : Param) (L : Type*) [Lattice L] where
  a : L → ℝ
  b : L → ℝ
  mono_a : Monotone a
  mono_b : Monotone b
  sub_a : Submod a
  sup_b : Supermod b

namespace Game
variable {p : Param} {L : Type*} [Lattice L] (g : Game p L) (I : Seg L)

/-- Objective for finding the minimizer, independently of interval endpoints. -/
def obj (z : ℝ) (x : L) := exp (K p * z) * g.a x - g.b x

/-- Cost to be minimized. -/
def cost (z : ℝ) (x : L) :=
  exp (z / ρ p) * (g.a x - g.a I.fst) + exp (-z / θ p) * (g.b I.snd - g.b x)

/-- Optimal risk at threshold z. -/
def risk (z : ℝ) := sInf (g.cost I z '' (I : Set L))

/-- Integrated risk. -/
def value := ∫ z, g.risk I z

lemma obj_sub (z : ℝ) : Submod (g.obj z) := by
  intro x y
  unfold obj
  linear_combination exp (K p * z) * g.sub_a x y + g.sup_b x y

lemma d_obj (z : ℝ) : I.d (g.obj z) = exp (K p * z) * I.d g.a - I.d g.b := by
  unfold Seg.d obj; ring

lemma mono_d_obj : Monotone (fun z => I.d (g.obj z)) := by
  intro z w h
  simp only [d_obj]
  have := I.d_nonneg g.mono_a
  have := K_pos p
  gcongr

lemma cost_nn (z : ℝ) {x : L} (h : x ∈ I) : 0 ≤ g.cost I z x := add_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (g.mono_a h.1)))
    (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (g.mono_b h.2)))

lemma cost_eq (z : ℝ) {x : L} (h : x ∈ I) :
    g.cost I z x = exp (z / ρ p) * (I.left h).d g.a + exp (-z / θ p) * (I.right h).d g.b := rfl

lemma cost_fst (z : ℝ) : g.cost I z I.fst = exp (-z / θ p) * I.d g.b := by
  simp [cost, Seg.d]

lemma cost_snd (z : ℝ) : g.cost I z I.snd = exp (z / ρ p) * I.d g.a := by
  simp [cost, Seg.d]

lemma cost_obj (z : ℝ) (x : L) :
    g.cost I z x = exp (-z / θ p) * (g.obj z x - g.obj z I.fst + I.d g.b) := by
  unfold cost obj Seg.d
  rw [show z / ρ p = -z / θ p + K p * z by unfold K; ring, exp_add]
  ring

lemma cost_cmp {z : ℝ} {x y : L} :
    g.cost I z x ≤ g.cost I z y ↔ g.obj z x ≤ g.obj z y := by
  simp [cost_obj, exp_pos]

lemma risk_le_cost (z : ℝ) {x : L} (h : x ∈ I) : g.risk I z ≤ g.cost I z x := by
  unfold risk
  refine csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ h)
  rintro _ ⟨_, hy, rfl⟩
  exact g.cost_nn I z hy

lemma le_risk {z t : ℝ} (h : ∀ x ∈ I, t ≤ g.cost I z x) : t ≤ g.risk I z :=
  le_csInf (I.coe_nonempty.image _) (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)

lemma risk_nn (z : ℝ) : 0 ≤ g.risk I z := g.le_risk I fun _ => g.cost_nn I z

lemma value_nn : 0 ≤ g.value I := integral_nonneg (g.risk_nn I)

/-- An optimal test in I. -/
structure Opt (z : ℝ) (x : L) : Prop where
  mem : x ∈ I
  le {y} : y ∈ I → g.obj z x ≤ g.obj z y

lemma Opt.risk {g : Game p L} {I : Seg L} {z : ℝ} {x : L} (h : g.Opt I z x) :
    g.risk I z = g.cost I z x :=
  le_antisymm (g.risk_le_cost I z h.mem)
    (g.le_risk I fun _ hy => (g.cost_cmp I).mpr (h.le hy))

lemma risk_meas : Measurable (g.risk I) := by
  have hm : Monotone (fun z => g.risk I z / exp (-z / θ p)) := by
    intro z w h
    apply (le_div_iff₀ (exp_pos _)).mpr
    refine g.le_risk I fun x hx => ?_
    apply (le_div_iff₀ (exp_pos _)).mp
    refine (div_le_div_of_nonneg_right (g.risk_le_cost I z hx) (exp_pos _).le).trans ?_
    rw [cost_obj, cost_obj, mul_div_cancel_left₀ _ (exp_pos _).ne',
      mul_div_cancel_left₀ _ (exp_pos _).ne']
    exact add_le_add_left (g.mono_d_obj (I.left hx) h) _
  have he : Measurable (fun z => exp (-z / θ p)) := by fun_prop
  have h : Measurable (fun z => g.risk I z / exp (-z / θ p) * exp (-z / θ p)) :=
    hm.measurable.mul he
  simpa only [div_mul_cancel₀ _ (exp_pos _).ne'] using h

lemma risk_le {r : ℝ} (ha : I.d g.a ≤ r) (hb : I.d g.b ≤ r) (z : ℝ) :
    g.risk I z ≤ tent p 0 0 z * r := by
  have hr := (I.d_nonneg g.mono_a).trans ha
  simp only [tent, sub_zero, zero_sub, min_mul_of_nonneg _ _ hr, le_min_iff]
  constructor
  · refine (g.risk_le_cost I z I.snd_mem).trans ?_
    rw [cost_snd]; gcongr
  · refine (g.risk_le_cost I z I.fst_mem).trans ?_
    rw [cost_fst]; gcongr

lemma risk_int : Integrable (g.risk I) := by
  refine ((integrable_tent p 0 0).mul_const (max (I.d g.a) (I.d g.b))).mono'
    (g.risk_meas I).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (g.risk_nn I z)]
  exact g.risk_le I (le_max_left ..) (le_max_right ..) z

lemma value_le {r : ℝ} (ha : I.d g.a ≤ r) (hb : I.d g.b ≤ r) :
    g.value I ≤ r := by
  refine (integral_mono (g.risk_int I) ((integrable_tent p 0 0).mul_const r)
    (g.risk_le I ha hb)).trans ?_
  rw [integral_mul_const, integral_tent_zero, one_mul]

lemma value_mono (g' : Game p L) (ha : ∀ J : Seg L, J.d g.a ≤ J.d g'.a)
    (hb : ∀ J : Seg L, J.d g.b ≤ J.d g'.b) : g.value I ≤ g'.value I := by
  refine integral_mono (g.risk_int I) (g'.risk_int I) fun z =>
    g'.le_risk I fun x hx => (g.risk_le_cost I z hx).trans ?_
  rw [g.cost_eq I z hx, g'.cost_eq I z hx]
  gcongr
  · exact ha _
  · exact hb _

lemma opt_fst {z : ℝ} :
    g.Opt I z I.fst ↔ ∀ x (h : x ∈ I), 0 ≤ (I.left h).d (g.obj z) := by
  exact ⟨fun H _ h => sub_nonneg.mpr (H.le h),
    fun H => ⟨I.fst_mem, fun h => sub_nonneg.mp (H _ h)⟩⟩

lemma opt_snd {z : ℝ} :
    g.Opt I z I.snd ↔ ∀ x (h : x ∈ I), (I.right h).d (g.obj z) ≤ 0 := by
  exact ⟨fun H _ h => sub_nonpos.mpr (H.le h),
    fun H => ⟨I.snd_mem, fun h => sub_nonpos.mp (H _ h)⟩⟩

variable {g I} {w z : ℝ} {x y : L}

lemma Opt.higher (h : g.Opt I z I.fst) (hz : z ≤ w) : g.Opt I w I.fst := by
  rw [opt_fst] at *
  exact fun x hx => (h x hx).trans (g.mono_d_obj _ hz)

lemma Opt.lower (h : g.Opt I z I.snd) (hz : w ≤ z) : g.Opt I w I.snd := by
  rw [opt_snd] at *
  exact fun x hx => (g.mono_d_obj _ hz).trans (h x hx)

lemma Opt.restrict (h : g.Opt I z x) {J} (hJ : J ≤ I) (hx : x ∈ J) :
    g.Opt J z x :=
  ⟨hx, fun hy => h.le (I.mem_mono hJ hy)⟩

lemma Opt.left (h : g.Opt I z x) : g.Opt (I.left h.mem) z (I.left h.mem).snd :=
  h.restrict (I.left_le _) (I.left _).snd_mem

lemma Opt.right (h : g.Opt I z x) : g.Opt (I.right h.mem) z (I.right h.mem).fst :=
  h.restrict (I.right_le _) (I.right _).fst_mem

lemma Opt.antitone (hx : g.Opt I z x) (hy : g.Opt I w y) (ha : StrictMono g.a)
    (hz : z < w) : y ≤ x := by
  by_contra h
  have hm := ha (lt_of_le_of_ne inf_le_right (mt inf_eq_right.mp h))
  have he : exp (K p * z) < exp (K p * w) := by have := K_pos p; gcongr
  have hs := g.obj_sub z x y
  have h₁ := hx.le (I.sup_mem hx.mem hy.mem)
  have h₂ := hy.le (I.inf_mem hx.mem hy.mem)
  unfold obj at hs h₁ h₂
  linarith only [hs, h₁, h₂, mul_pos (sub_pos.mpr he) (sub_pos.mpr hm)]

variable (g I)

lemma risk_superadd (hx : x ∈ I) (z : ℝ) :
    g.risk (I.left hx) z + g.risk (I.right hx) z ≤ g.risk I z := by
  refine g.le_risk I fun y hy => ?_
  have hi : x ⊓ y ∈ I.left hx := ⟨(I.inf_mem hx hy).1, inf_le_left⟩
  have hs : x ⊔ y ∈ I.right hx := ⟨le_sup_left, (I.sup_mem hx hy).2⟩
  refine (add_le_add (g.risk_le_cost _ z hi) (g.risk_le_cost _ z hs)).trans ?_
  simp only [cost_obj, Seg.d, Seg.left_fst, Seg.left_snd, Seg.right_fst, Seg.right_snd]
  linear_combination exp (-z / θ p) * g.obj_sub z x y

lemma budget : Budget g.value := by
  refine ⟨g.value_nn, fun I x hx => ?_⟩
  unfold value
  rw [← integral_add (g.risk_int _) (g.risk_int _)]
  exact integral_mono ((g.risk_int _).add (g.risk_int _)) (g.risk_int _) (g.risk_superadd I hx)

variable {g I}

lemma Opt.risk_split (h : g.Opt I z x) (w : ℝ) :
    g.risk (I.left h.mem) w + g.risk (I.right h.mem) w = g.risk I w := by
  apply le_antisymm (g.risk_superadd I h.mem w)
  rcases le_total z w with hw | hw
  · rw [(h.right.higher hw).risk, ← sub_le_iff_le_add]
    refine g.le_risk _ fun y hy => ?_
    rw [sub_le_iff_le_add]
    refine (g.risk_le_cost I w (I.mem_mono (I.left_le _) hy)).trans ?_
    simp only [cost, Seg.left_fst, Seg.left_snd, Seg.right_fst, Seg.right_snd]
    exact le_of_eq (by ring)
  · rw [(h.left.lower hw).risk, ← sub_le_iff_le_add']
    refine g.le_risk _ fun y hy => ?_
    rw [sub_le_iff_le_add']
    refine (g.risk_le_cost I w (I.mem_mono (I.right_le _) hy)).trans ?_
    simp only [cost, Seg.left_fst, Seg.left_snd, Seg.right_fst, Seg.right_snd]
    exact le_of_eq (by ring)

lemma Opt.value_split (h : g.Opt I z x) :
    g.value (I.left h.mem) + g.value (I.right h.mem) = g.value I := by
  unfold value
  rw [← integral_add (g.risk_int _) (g.risk_int _)]
  simp_rw [h.risk_split]

end Game
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Game.Basic ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Path.Box ===
/-!
## Track cap and discretization
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal
open MeasureTheory Filter

abbrev strip (p : Param) := Set.Icc (-(2*M p)) (2*M p)

lemma outside {p : Param} {z} (h : z ∉ strip p) :
    z < -(2*M p) ∨ 2*M p < z := by
  simpa only [strip, Set.mem_Icc, not_and_or, not_le] using h

lemma strip_const (p : Param) (c : ℝ) :
    (∫ _ in strip p, c) = 4 * M p * c := by
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith [M_pos p]), smul_eq_mul]
  ring

variable {L : Type*} [Lattice L] [BoundedOrder L]

structure Boxed (p : Param) (X : Track L) : Prop where
  lo {z} : z < -(2*M p) → X z = ⊤
  hi {z} : 2*M p < z → X z = ⊥

lemma Boxed.agree {p : Param} {X Y : Track L} (x : Boxed p X) (y : Boxed p Y)
    {z} (h : z ∉ strip p) : X z = Y z := by
  rcases outside h with l|u
  · rw [x.lo l, y.lo l]
  · rw [x.hi u, y.hi u]

variable (p : Param)

def snap (z : ℝ) := ⌊z / δ p⌋

lemma snap_mono : Monotone (snap p) :=
  fun _ _ h => Int.floor_mono (div_le_div_of_nonneg_right h (δ_pos p).le)

set_option maxHeartbeats 800000 in
lemma snap_err (z) : |z - snap p z * δ p| ≤ δ p := by
  unfold snap
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ (δ_pos p)).mp (Int.floor_le _)))]
  linear_combination ((div_lt_iff₀ (δ_pos p)).mp (Int.lt_floor_add_one (z / δ p))).le

variable {f : ℝ → L}

def train (hf : Antitone f) : Track L where
  atZ z := if z < -(2*M p) then ⊤ else if 2*M p < z then ⊥ else f (snap p z * δ p)
  anti _ _ h := by
    dsimp
    split_ifs <;> try order
    exact hf (mul_le_mul_of_nonneg_right (Int.cast_le.mpr (snap_mono p h)) (δ_pos p).le)
  finite := by
    let g := fun i : ℤ => f (i * δ p)
    let s := Set.finite_Icc (snap p (-(2*M p))) (snap p (2*M p))
    apply (((s.image g).insert ⊥).insert ⊤).subset
    rintro _ ⟨z,rfl⟩
    dsimp
    split_ifs with lo hi
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨_,⟨snap_mono p (not_lt.mp lo),snap_mono p (not_lt.mp hi)⟩,rfl⟩)
  low := (eventually_lt_atBot _).mono fun _ h => ite_eq_left h
  high := by
    filter_upwards [eventually_gt_atTop (2*M p)] with z hz
    rw [ite_eq_right (by linarith [M_pos p]), ite_eq_left hz]

lemma train_box (hf : Antitone f) : Boxed p (train p hf) where
  lo h := ite_eq_left h
  hi h := (ite_eq_right (by linarith [M_pos p])).trans (ite_eq_left h)

lemma train_in (hf : Antitone f) {z} (hz : z ∈ strip p) :
    train p hf z = f (snap p z * δ p) :=
  (ite_eq_right (not_lt.mpr hz.1)).trans (ite_eq_right (not_lt.mpr hz.2))

end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Path.Box ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Path.Sort ===
/-!
## The sorting lemma for prediction

Tracks with low regret are close. Here regret is any nonnegative
submodular test with affine slope given by a valuation (up to an
additive threshold-dependent term). Proof by sorting two tests with
thresholds separated by t, then integrating.
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

open MeasureTheory Filter OAI.NumberTheory.HeckeWeil.AR
variable {L : Type*} [Lattice L] [BoundedOrder L]
  (v : Val L) (X Y : Track L)

/-- Prediction error. -/
def error := ∫ z, v.d1 (X z) (Y z)

private def slip := ∫ z, v.gap (X z) (Y z)

lemma int_error : Integrable (fun z => v.d1 (X z) (Y z)) := X.cross Y _ (by simp) (by simp)

private lemma int_slip : Integrable (fun z => v.gap (X z) (Y z)) :=
  X.cross Y _ (by simp) (by simp)

lemma error_nn : 0 ≤ error v X Y := integral_nonneg fun _ => v.d1_nonneg ..

lemma error_symm : error v X Y = error v Y X :=
  integral_congr_ae (Eventually.of_forall fun _ => v.d1_comm ..)

@[simp] lemma error_self : error v X X = 0 := by simp [error]

lemma error_triangle (Z) : error v X Z ≤ error v X Y + error v Y Z := by
  unfold error
  rw [← integral_add (int_error ..) (int_error ..)]
  exact integral_mono (int_error ..) ((int_error ..).add (int_error ..))
    (fun _ => v.d1_triangle ..)

private lemma error_eq : error v X Y = slip v X Y + slip v Y X :=
  integral_add (int_slip ..) (int_slip ..)

private lemma slip_later {t : ℝ} (t0 : 0 ≤ t) :
    slip v X Y ≤ t * (v ⊤ - v ⊥) + slip v (X.later t) Y := by
  rw [← X.shift v t0, slip, slip, ← integral_add (int_slip ..) (int_slip ..)]
  exact integral_mono (int_slip ..) ((int_slip ..).add (int_slip ..))
    (fun _ => v.gap_triangle ..)

private lemma slip_le {t : ℝ} (t0 : 0 ≤ t) (h : ∀ z, X (z+t) ≤ Y z) :
    slip v X Y ≤ t * (v ⊤ - v ⊥) := by
  refine (slip_later v X Y t0).trans (add_le_of_nonpos_right ?_)
  exact integral_nonpos fun z => (v.gap_of_le (h z)).le

lemma error_interleave {t : ℝ} (t0 : 0 ≤ t)
    (h : ∀ z, X (z+t) ≤ Y z) (g : ∀ z, Y (z+t) ≤ X z) :
    error v X Y ≤ 2*t * (v ⊤ - v ⊥) := by
  rw [error_eq]
  linear_combination slip_le v X Y t0 h + slip_le v Y X t0 g

/-- Regret sorting assumptions. -/
structure Sorts (F : ℝ → L → ℝ) : Prop where
  nn z x : 0 ≤ F z x
  cont x : Continuous (fun z => F z x)
  sub z : Submod (F z)
  slope z t x y : F (z+t) x - F (z+t) y = (F z x - F z y) + t * (v x - v y)
  low : ∀ᶠ z in atBot, F z ⊤ = 0
  high : ∀ᶠ z in atTop, F z ⊥ = 0

namespace Sorts
variable {v} {F : ℝ → L → ℝ}

lemma integrable (s : Sorts v F) : Integrable (fun z => F z (X z)) :=
  X.integrable s.cont s.low s.high

lemma sort (s : Sorts v F) (z t x y) :
    t * v.gap x y ≤ F (z+t) x + F z y := by
  rw [v.gap_eq]
  linear_combination s.sub z x y - s.slope z t x (x ⊓ y) +
    s.nn (z+t) (x ⊓ y) + s.nn z (x ⊔ y)

private lemma part (s : Sorts v F) {t} (ht : 0 < t) :
    slip v X Y ≤ t * (v ⊤ - v ⊥) + ((∫ z, F z (X z)) + (∫ z, F z (Y z)))/t := by
  refine (slip_later v X Y ht.le).trans (add_le_add_right ((le_div_iff₀' ht).mpr ?_) _)
  rw [slip, ← integral_const_mul, ← integral_add_right_eq_self (fun z => F z (X z)) t,
    ← integral_add ((s.integrable X).comp_add_right _) (s.integrable Y)]
  exact integral_mono ((int_slip ..).const_mul _)
    (((s.integrable X).comp_add_right _).add (s.integrable Y)) (fun _ => s.sort ..)

lemma bound (s : Sorts v F) {t} (ht : 0 < t) :
    error v X Y ≤ 2*t * (v ⊤ - v ⊥) +
      (2/t) * ((∫ z, F z (X z)) + (∫ z, F z (Y z))) := by
  rw [error_eq]
  linear_combination s.part X Y ht + s.part Y X ht

end Sorts

end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Path.Sort ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.GateTools ===
/-!
# Support on addresses
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Set

variable {α β : Type*} {r : TapeBits → α} {s : TapeBits → β}
variable {I J : Set ℕ}

theorem dep_map (h : DependsOn r I) (f : α → β) :
    DependsOn (fun x => f (r x)) I := fun _ _ e => congrArg f (h e)

theorem dep_prod (h : DependsOn r I) (k : DependsOn s I) :
    DependsOn (fun x => (r x, s x)) I := fun _ _ e => Prod.ext (h e) (k e)

theorem dep_rename (h : DependsOn r I) (f : ℕ → ℕ) :
    DependsOn (fun x => r (x ∘ f)) (f '' I) :=
  fun _ _ e => h (fun i hi => e _ ⟨i, hi, rfl⟩)

theorem dep_inter (h : DependsOn r I) (k : DependsOn r J) :
    DependsOn r (I ∩ J) := by
  classical
  intro x y e
  let z : TapeBits := fun i => if i ∈ I then x i else y i
  have zx : r z = r x := h fun _ hi => ite_eq_left hi
  refine zx.symm.trans (k fun i hi => ?_)
  by_cases hi' : i ∈ I
  · exact (ite_eq_left hi').trans (e i ⟨hi',hi⟩)
  · exact ite_eq_right hi'

lemma Based.inter {f : TapeBits → TapeBits} (h : Based f I) (k : Based f J) :
    Based f (I ∩ J) where
  out w i hi := by
    by_cases hi' : i ∈ I
    · exact k.out w (fun hj => hi ⟨hi',hj⟩)
    · exact h.out w hi'
  agree _ _ e i hi := dep_inter (r := fun x => f x i)
    (fun _ _ e' => h.agree e' i hi.1) (fun _ _ e' => k.agree e' i hi.2) e

theorem exists_min_bits {P : Set ℕ → Prop} (h : ∃ B : Finset ℕ, P B)
    (inter : ∀ ⦃I J⦄, P I → P J → P (I ∩ J)) :
    ∃ B : Finset ℕ, P B ∧ ∀ I, P I → ↑B ⊆ I := by
  classical
  obtain ⟨B, hB, hmin⟩ := WellFounded.has_min wellFounded_lt
    {B : Finset ℕ | P B} h
  refine ⟨B, hB, fun I hI => ?_⟩
  let J := ((B : Set ℕ) ∩ I)
  have fin : J.Finite := B.finite_toSet.inter_of_left I
  have hj : P fin.toFinset := by rw [fin.coe_toFinset]; exact inter hB hI
  have eq : fin.toFinset = B := by
    have sub : fin.toFinset ≤ B := fun _ hi => (fin.mem_toFinset.mp hi).1
    exact sub.eq_or_lt.resolve_right (hmin _ hj)
  exact fun i hi => (fin.mem_toFinset.mp (by rwa [eq])).2

namespace Local

theorem minimal (h : Local r) :
    ∃ B : Finset ℕ, DependsOn r B ∧ ∀ I, DependsOn r I → ↑B ⊆ I :=
  exists_min_bits h fun _ _ => dep_inter

theorem shrink (h : Local r) (k : DependsOn r I) :
    ∃ B : Finset ℕ, DependsOn r B ∧ ↑B ⊆ I := by
  obtain ⟨B, hB, hmin⟩ := h.minimal
  exact ⟨B,hB,hmin I k⟩

theorem const (a : α) : Local (fun _ => a) := ⟨∅, fun _ _ _ => rfl⟩

theorem map (h : Local r) (f : α → β) : Local (fun x => f (r x)) := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, dep_map h f⟩

theorem prod (h : Local r) (k : Local s) : Local (fun x => (r x, s x)) := by
  obtain ⟨I,h⟩ := h
  obtain ⟨J,k⟩ := k
  refine ⟨I ∪ J, ?_⟩
  rw [Finset.coe_union]
  exact dep_prod (h.mono subset_union_left) (k.mono subset_union_right)

theorem rename (h : Local r) (f : ℕ → ℕ) : Local (fun x => r (x ∘ f)) := by
  obtain ⟨I,h⟩ := h
  exact ⟨I.image f, by rw [Finset.coe_image]; exact dep_rename h _⟩

theorem pi [Finite α] {γ : α → Type*} {f : ∀ i, TapeBits → γ i} (h : ∀ i, Local (f i)) :
    Local (fun x i => f i x) := by
  have := Fintype.ofFinite α
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun _ _ e => funext fun i =>
    hI i fun j hj => e j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,hj⟩)⟩

theorem gate (h : Local r) (g : Gate) : Local (fun x => r (g x)) := by
  obtain ⟨I,h⟩ := h
  obtain ⟨J,k⟩ := g.finite
  refine ⟨I ∪ J, ?_⟩
  rw [Finset.coe_union]
  exact fun _ _ e => h.mono subset_union_left ((k.mono subset_union_right).agree e)

end Local

theorem dep_gate {g : Gate} (h : DependsOn r I) (k : g.On I) :
    DependsOn (fun x => r (g x)) I :=
  fun _ _ e => h (k.agree e)

lemma Based.disjoint {f : TapeBits → TapeBits} (h : Based f I) (k : Disjoint I J)
    (x : TapeBits) : Agree J (f x) x :=
  fun _ hi => h.out x (fun e => disjoint_left.mp k e hi)

theorem dep_gate_eq {g : Gate} (h : DependsOn r I) (k : g.On J)
    (d : Disjoint I J) (x : TapeBits) : r (g x) = r x :=
  h (k.disjoint d.symm x)

namespace Gate

theorem minimal (g : Gate) :
    ∃ B : Finset ℕ, g.On B ∧ ∀ I, g.On I → ↑B ⊆ I :=
  exists_min_bits g.finite fun _ _ => Based.inter

/-- Smallest support. -/
def bits (g : Gate) := g.minimal.choose

lemma on_bits (g : Gate) : g.On g.bits := g.minimal.choose_spec.1

lemma on_iff (g : Gate) : g.On I ↔ (g.bits : Set ℕ) ⊆ I :=
  ⟨g.minimal.choose_spec.2 I, g.on_bits.mono⟩

lemma On.mono {g : Gate} (h : g.On I) (k : I ⊆ J) : g.On J := Based.mono h k

lemma On.commute {g h : Gate} (a : g.On I) (b : h.On J) (d : Disjoint I J) :
    Commute g h := by
  refine ext fun x => ?_
  funext i
  rw [mul_apply, mul_apply]
  by_cases hi : i ∈ I
  · exact (a.agree (b.disjoint d.symm x) i hi).trans (b.disjoint d.symm _ i hi).symm
  · rw [a.out _ hi]
    by_cases hj : i ∈ J
    · exact (b.agree (a.disjoint d x) i hj).symm
    · rw [b.out _ hj, b.out _ hj, a.out _ hi]

end Gate

namespace Reg

variable (q : Reg α) {g : Gate}

lemma factor {f : TapeBits → β} (h : DependsOn f q.bits) : ∃ F : α → β, f = F ∘ q :=
  ⟨fun a => f (q.put default a), funext fun _ => h (q.eq_iff.mp (q.put_apply ..).symm)⟩

theorem gate_injective : Function.Injective q.gate := by
  intro p p' e
  refine Equiv.ext fun a => ?_
  obtain ⟨x,rfl⟩ := q.surjective a
  rw [← gate_apply, ← gate_apply, e]

lemma exists_gate (h : g.On q.bits) : ∃ p, q.gate p = g := by
  obtain ⟨f,e⟩ := q.factor (dep_gate q.dep h)
  have onto := q.surjective.comp g.perm.surjective
  change Function.Surjective (fun x => q (g x)) at onto
  rw [e] at onto
  have := q.finite
  let p := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp onto.of_comp)
  refine ⟨p, Gate.ext fun x => q.eq_of_eq_and_out ?_ ?_⟩
  · rw [gate_apply]; exact (congrFun e x).symm
  · intro i hi; rw [(q.gate_on p).out _ hi, h.out _ hi]

/-- Permutation of the register induced by a gate based there. -/
def lower (h : g.On q.bits) : Equiv.Perm α := (q.exists_gate h).choose

@[simp] lemma gate_lower (h : g.On q.bits) : q.gate (q.lower h) = g :=
  (q.exists_gate h).choose_spec

lemma lower_apply (h : g.On q.bits) (x : TapeBits) : q.lower h (q x) = q (g x) := by
  rw [← gate_apply, gate_lower]

end Reg

instance gate_finite (B : Finset ℕ) : Finite {g : Gate // g.On B} := by
  refine Finite.of_injective (fun g => (Reg.raw B).lower g.prop) fun x y e => ?_
  apply Subtype.ext
  exact ((Reg.raw B).gate_lower x.prop).symm.trans
    ((congrArg (Reg.raw B).gate e).trans ((Reg.raw B).gate_lower y.prop))

instance : Countable Gate := by
  refine Function.Surjective.countable (f := fun p : (B : Finset ℕ) × {g : Gate // g.On B} =>
    (p.2 : Gate)) ?_
  intro g
  obtain ⟨B,h⟩ := g.finite
  exact ⟨⟨B, g, h⟩, rfl⟩

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.GateTools ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Present ===
section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory

universe u

/-- Proof part of `Flags`, given prospective object lattice, cuts and indicators. -/
structure ReadsCuts {X L : Type u} [BTCone X] [RankLat L]
    (cut : X → ℝ → L) (ind : L → X) : Prop where
  isFil_cut (x : X) : IsFil (cut x)
  exists_cut (f : ℝ → L) : IsFil f → ∃ x, cut x = f
  le_iff_cut {x y : X} : x ≤ y ↔ ∀ t, cut x t ≤ cut y t
  len_eq_cut (x : X) : len x = ∫ t, tailLen (cut x) t
  cut_zero (t : ℝ) : cut (0 : X) t = if t ≤ 0 then ⊤ else ⊥
  cut_shift (x : X) (s t : ℝ) : cut (shift x s) t = cut x (t - s)
  cut_dil {s : ℝ} (h : 0 < s) (x : X) (t : ℝ) : cut (dil s x) t = cut x (t / s)
  cut_ind (U : L) (t : ℝ) :
    cut (ind U) t = if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥

abbrev ReadsCuts.toFlags {X L : Type u} [BTCone X] [RankLat L]
    {cuts : X → ℝ → L} {embed : L → X} (h : ReadsCuts cuts embed) : Flags X where
  Obj := L
  cut := cuts
  ind := embed
  isFil_cut := h.isFil_cut
  exists_cut := h.exists_cut
  le_iff_cut := h.le_iff_cut
  len_eq_cut := h.len_eq_cut
  cut_zero := h.cut_zero
  cut_shift := h.cut_shift
  cut_dil := h.cut_dil
  cut_ind := h.cut_ind

/-- Intrinsic condition for indicators (in particular they attain the upper
bound on squared norm in terms of length on the unit interval). -/
def IsInd {X : Type*} [BTCone X] (x : X) : Prop :=
  0 ≤ x ∧ x ≤ anchor 1 ∧ size x ^ 2 = len x

/-- Wrapped indicator subset (carries d1 as dist, not induced d2). -/
structure IndicatorObj (X : Type*) [BTCone X] where
  val : X
  good : IsInd val

/-- Every BT cone admits a flag presentation on its indicators. -/
class RecognitionAPI : Prop where
  recognize (X : Type u) [BTCone X] :
    ∃ (_ : RankLat (IndicatorObj X)) (c : X → ℝ → IndicatorObj X),
      ReadsCuts c IndicatorObj.val

instance [RecognitionAPI.{u}] (X : Type u) [BTCone X] : RankLat (IndicatorObj X) :=
  (RecognitionAPI.recognize X).choose

/-- To be used to build `Flags` instances on concrete types.
**Do not** locally mark this as a blanket instance. -/
abbrev recognized [RecognitionAPI.{u}] (X : Type u) [BTCone X] : Flags X :=
  (RecognitionAPI.recognize X).choose_spec.choose_spec.toFlags

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Present ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Cone ===
/-!
# Cone arithmetic

Radial linearity follows by applying chord comparison to both
variables on the segment toward the origin; the overall comparison
is an equality by joint dilation. Radial linearity then upgrades
the squared size chord estimate to equality. Thus pairing against
a fixed test vector becomes a concave function.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

variable {X : Type*} [Cone X] {s t : ℝ}

@[simp] lemma dil_zero_left (x : X) : dil 0 x = 0 := dil_nonpos le_rfl x
@[simp] lemma dil_one_eq (x : X) : dil 1 x = x := dil_one x

lemma size_dil (ht : 0 ≤ t) (x : X) : size (dil t x) = t * size x := by
  simpa [abs_of_nonneg ht, dist_origin] using dist_dil_self ht (le_refl 0) x

@[simp] lemma dil_zero (t : ℝ) : dil t (0 : X) = 0 := by
  rcases le_total 0 t with h | h
  · rw [← size_eq_zero, size_dil h, size_zero, mul_zero]
  · exact dil_nonpos h _

@[simp] lemma dil_max_zero (t : ℝ) (x : X) : dil (max t 0) x = dil t x := by
  rcases le_total 0 t with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, dil_zero_left, dil_nonpos h]

lemma dil_dil (ht : 0 ≤ t) (hs : 0 ≤ s) (x : X) : dil t (dil s x) = dil (t * s) x :=
  (dil_mul ht hs x).symm

lemma dil_comm (t s : ℝ) (x : X) : dil t (dil s x) = dil s (dil t x) := by
  rw [← dil_max_zero t, ← dil_max_zero s, ← dil_max_zero s (dil t x),
    ← dil_max_zero t, dil_dil (le_max_right ..) (le_max_right ..),
    dil_dil (le_max_right ..) (le_max_right ..), mul_comm]

lemma inv_dil_dil (ht : 0 < t) (x : X) : dil t⁻¹ (dil t x) = x := by
  rw [dil_dil (inv_nonneg.mpr ht.le) ht.le, inv_mul_cancel₀ ht.ne', dil_one]

lemma dil_inv_dil (ht : 0 < t) (x : X) : dil t (dil t⁻¹ x) = x :=
  (dil_comm ..).trans (inv_dil_dil ht x)

lemma dil_injective (ht : 0 < t) : Function.Injective (dil t : X → X) :=
  Function.LeftInverse.injective (inv_dil_dil ht)

lemma dist_to_dil (ht : 0 ≤ t) (x : X) : dist (dil t x) x = |t - 1| * size x := by
  simpa using dist_dil_self ht zero_le_one x

lemma chord_zero_left (x : X) (t : I) : chord 0 x t = dil t x := by
  symm
  apply eq_chord
  · rw [dist_origin, size_dil t.2.1, dist_origin_left]
  · rw [dist_origin_left, dist_to_dil t.2.1, abs_of_nonpos (sub_nonpos.mpr t.2.2), neg_sub]

lemma chord_zero_right (x : X) (t : I) : chord x 0 t = dil (1 - (t : ℝ)) x := by
  rw [← chord_symm, chord_zero_left, unitInterval.coe_symm_eq]

lemma dil_chord (t : ℝ) (x y : X) (u : I) :
    dil t (chord x y u) = chord (dil t x) (dil t y) u := by
  rcases le_total t 0 with h | h
  · simp [dil_nonpos h]
  · apply eq_chord
    · rw [dist_dil h, dist_dil h, dist_chord_left, mul_left_comm]
    · rw [dist_dil h, dist_dil h, dist_chord_right, mul_left_comm]

lemma dist_dil_all (t : ℝ) (x y : X) :
    dist (dil t x) (dil t y) = max t 0 * dist x y := by
  simpa using dist_dil (le_max_right t 0) x y

lemma dist_dil_self_all (t s : ℝ) (x : X) :
    dist (dil t x) (dil s x) = |max t 0 - max s 0| * size x := by
  simpa using dist_dil_self (le_max_right t 0) (le_max_right s 0) x

lemma continuous_dil : Continuous (fun p : ℝ × X => dil p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let g (q : ℝ × X) := max q.1 0 * dist q.2 p.2 + |max q.1 0 - max p.1 0| * size p.2
  have gc : Continuous g := by unfold g; fun_prop
  have gp : g p = 0 := by simp [g]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun q => dist_nonneg) (fun q => ?_)
    (show Tendsto g (𝓝 p) (𝓝 0) from gp ▸ gc.tendsto p)
  refine (dist_triangle (dil q.1 q.2) (dil q.1 p.2) (dil p.1 p.2)).trans_eq ?_
  rw [dist_dil_all, dist_dil_self_all]

lemma ar_tendsto_dil {ι : Type*} {l : Filter ι}
    {f : ι → ℝ} {g : ι → X} {a : ℝ} {b : X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => dil (f i) (g i)) l (𝓝 (dil a b)) :=
  tendsto_op AR.dil continuous_dil hf hg

lemma ar_cont_dil {ι : Type*} [TopologicalSpace ι]
    {f : ι → ℝ} {g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => dil (f i) (g i)) :=
  continuous_op AR.dil continuous_dil hf hg

lemma pair_dil (ht : 0 ≤ t) (x y : X) :
    pair (dil t x) (dil t y) = t ^ 2 * pair x y := by
  rw [pair, size_dil ht, size_dil ht, dist_dil ht, pair]
  ring

lemma pair_dil_left (ht : 0 ≤ t) (x y : X) : pair (dil t x) y = t * pair x y := by
  have small {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (a b : X) :
      pair (dil s a) b = s * pair a b := by
    have H (p q : X) : s * pair p q ≤ pair (dil s p) q := by
      simpa only [chord_zero_left] using chord_origin_pair_le p q ⟨s, hs.le, hs'⟩
    refine le_antisymm ?_ (H ..)
    have h := H b (dil s a)
    rw [pair_dil hs.le, pair_comm b, pair_comm b, sq, mul_assoc] at h
    exact le_of_mul_le_mul_left h hs
  rcases ht.eq_or_lt with h | h
  · subst t; simp
  rcases le_total t 1 with h' | h'
  · exact small h h' x y
  · have e := small (inv_pos.mpr h) (inv_le_one_of_one_le₀ h') (dil t x) y
    rw [inv_dil_dil h] at e
    rw [e, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]

lemma pair_dil_right (ht : 0 ≤ t) (x y : X) : pair x (dil t y) = t * pair x y := by
  rw [pair_comm, pair_dil_left ht, pair_comm]

/-- CN equality about the origin (test CN also against twice the chord point). -/
lemma size_sq_chord (x y : X) (t : I) :
    size (chord x y t) ^ 2 =
      (1 - (t : ℝ)) * size x ^ 2 + t * size y ^ 2 -
      (1 - (t : ℝ)) * t * dist x y ^ 2 := by
  refine (size_sq_chord_le ..).antisymm ?_
  have e (m z : X) :
      dist (dil 2 m) z ^ 2 = 2 * dist m z ^ 2 + 2 * size m ^ 2 - size z ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq, size_dil (by norm_num), pair_dil_left (by norm_num)]
    ring
  have h := cn x y t (dil 2 (chord x y t))
  rw [e, e, e, dist_self, dist_chord_left, dist_chord_right] at h
  linarith

lemma pair_chord_left (x y : X) (t : I) :
    pair (chord x y t) x = (1 - (t : ℝ)) * size x ^ 2 + t * pair x y := by
  rw [pair, dist_chord_left, size_sq_chord, pair]; ring

lemma pair_chord_right (x y : X) (t : I) :
    pair (chord x y t) y = (1 - (t : ℝ)) * pair x y + t * size y ^ 2 := by
  rw [pair, dist_chord_right, size_sq_chord, pair]; ring

lemma pair_chord (x y z : X) (t : I) :
    (1 - (t : ℝ)) * pair x z + t * pair y z ≤ pair (chord x y t) z := by
  have h := cn x y t z
  rw [dist_comm z, dist_comm z, dist_comm z] at h
  rw [pair, pair, pair, size_sq_chord]
  linarith

lemma cadd_eq (x y : X) : cadd x y = dil 2 (chord x y halfTime) := rfl

lemma cadd_comm (x y : X) : cadd x y = cadd y x := by rw [cadd, cadd, halfChord_comm]

@[simp] lemma cadd_zero (x : X) : cadd x 0 = x := by
  rw [cadd_eq, chord_zero_right, coe_halfTime, dil_dil (by norm_num) (by norm_num)]
  norm_num

@[simp] lemma zero_cadd (x : X) : cadd 0 x = x := by rw [cadd_comm, cadd_zero]

lemma cadd_self (x : X) : cadd x x = dil 2 x := by rw [cadd, halfChord_self]

lemma dil_cadd (t : ℝ) (x y : X) : dil t (cadd x y) = cadd (dil t x) (dil t y) := by
  rw [cadd_eq, cadd_eq, dil_comm, dil_chord]

lemma continuous_cadd : Continuous (fun p : X × X => cadd p.1 p.2) :=
  ar_cont_dil continuous_const continuous_halfChord

lemma ar_tendsto_cadd {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → X} {a : X} {b : X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => cadd (f i) (g i)) l (𝓝 (cadd a b)) :=
  tendsto_op AR.cadd continuous_cadd hf hg

lemma ar_cont_cadd {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => cadd (f i) (g i)) :=
  continuous_op AR.cadd continuous_cadd hf hg

lemma dist_cadd_le (x y z w : X) :
    dist (cadd x y) (cadd z w) ≤ dist x z + dist y w := by
  rw [cadd, cadd, dist_dil (by norm_num)]
  linarith [dist_halfChord_le x y z w]

lemma size_sq_cadd (x y : X) :
    size (cadd x y) ^ 2 = size x ^ 2 + size y ^ 2 + 2 * pair x y := by
  rw [cadd_eq, size_dil (by norm_num), mul_pow, size_sq_chord, coe_halfTime, pair]
  ring

/-- Superadditivity; for the equality case see `Flat`. -/
lemma pair_cadd (x y z : X) : pair x z + pair y z ≤ pair (cadd x y) z := by
  have h := pair_chord x y z halfTime
  rw [coe_halfTime] at h
  rw [cadd_eq, pair_dil_left (by norm_num)]
  linarith

lemma pair_cadd_left (x y : X) :
    pair (cadd x y) x = size x ^ 2 + pair x y := by
  rw [cadd_eq, pair_dil_left (by norm_num), pair_chord_left, coe_halfTime]
  ring

lemma pair_cadd_right (x y : X) :
    pair (cadd x y) y = pair x y + size y ^ 2 := by
  rw [cadd_eq, pair_dil_left (by norm_num), pair_chord_right, coe_halfTime]
  ring

@[simp] lemma dist_cadd_left (x y : X) : dist (cadd x y) x = size y := by
  apply (sq_eq_sq₀ dist_nonneg (size_nonneg y)).mp
  rw [dist_sq_eq, size_sq_cadd, pair_cadd_left]
  ring

@[simp] lemma dist_cadd_right (x y : X) : dist (cadd x y) y = size x := by
  rw [cadd_comm, dist_cadd_left]

lemma size_cadd_le (x y : X) : size (cadd x y) ≤ size x + size y := by
  simpa using size_triangle (cadd x y) y

lemma eq_cadd {x y z : X}
    (h : size z ^ 2 + size x ^ 2 + size y ^ 2 + 2 * pair x y ≤
      2 * (pair x z + pair y z)) : z = cadd x y := by
  symm
  apply dist_le_zero.mp
  apply le_of_sq_le_sq _ le_rfl
  rw [dist_sq_eq, size_sq_cadd]
  linarith [pair_cadd x y z]

lemma chord_eq_cadd (x y : X) (t : I) :
    chord x y t = cadd (dil (1 - (t : ℝ)) x) (dil t y) := by
  have ht := unitInterval.nonneg t
  have hs := unitInterval.one_minus_nonneg t
  apply eq_cadd
  rw [size_sq_chord, size_dil hs, size_dil ht, pair_dil_left hs, pair_dil_right ht,
    pair_dil_left hs, pair_dil_left ht, pair_comm x (chord ..), pair_comm y,
    pair_chord_left, pair_chord_right, dist_sq_eq]
  exact le_of_eq (by ring)

lemma dil_add (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    dil (s + t) x = cadd (dil s x) (dil t x) := by
  have h := add_nonneg hs ht
  apply eq_cadd
  rw [size_dil h, size_dil hs, size_dil ht, pair_dil_left hs, pair_dil_right ht,
    pair_dil_left hs, pair_dil_left ht, pair_dil_right h, pair_self]
  exact le_of_eq (by ring)

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Cone ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Cost ===
section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open scoped unitInterval

/-- Geodesic convexity. -/
def GeoConvex {X : Type*} [Cat X] (g : X → WithTop ℝ) : Prop :=
  ∀ (x y : X) (t : I), g (chord x y t) ≤
    ↑(1 - (t : ℝ) : ℝ) * g x + ↑(t : ℝ) * g y

/-- Positive homogeneity, including value 0 at 0. -/
def ConeHomog {X : Type*} [Cone X] (g : X → WithTop ℝ) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x, g (dil t x) = ↑t * g x

/-- Submodularity. -/
def Submod {X : Type*} [Lattice X] (g : X → WithTop ℝ) : Prop :=
  ∀ x y : X, g (x ⊓ y) + g (x ⊔ y) ≤ g x + g y

/-- Cone cost. -/
structure ConeCost {X : Type*} [Cone X] (g : X → WithTop ℝ) : Prop where
  convex : GeoConvex g
  lsc : LowerSemicontinuous g
  homog : ConeHomog g

/-- Submodular cone cost with affine translation law. -/
structure BTCost {X : Type*} [BTCone X] (g : X → WithTop ℝ) : Prop extends ConeCost g where
  submod : Submod g
  shift : ∃ a : ℝ, ∀ x t, g (AR.shift x t) = g x + ↑(t * a : ℝ)

section
variable {X : Type*} [Cat X]

def objective (g : X → WithTop ℝ) (x : X) : WithTop ℝ :=
  g x + ↑(size x ^ 2 / 2 : ℝ)

/-- Harder--Narasimhan minimizer. -/
def IsHN (g : X → WithTop ℝ) (p : X) : Prop :=
  ∀ x, objective g p ≤ objective g x

/-- The minimizer (or zero if there isn't one). -/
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

/-- Augmented cost with generic reference f (can be zero). -/
def aug (s : Finset ι) (z : ∀ i, Y i) (f x : X) : WithTop ℝ :=
  h x + ↑(-reward ν R s z f x : ℝ)

end

/-- A height on an axial cone and its system of solar maps.
We allow places of weight zero for reuse with smaller weights.
One such package per register, including entropy registers. -/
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

/-- Adds submodularity and order preservation on rank registers. -/
structure Arithmetic {ι : Type*} (ν : ι → ℝ)
    {X : Type*} [BTCone X] {Y : ι → Type*} [∀ i, WBT (Y i)]
    (R : ∀ i, X → Y i) (h : X → WithTop ℝ) : Prop extends GoodHeight ν R h where
  mono (i) : Monotone (R i)
  aug_submod (s z) : Submod (aug ν R h s z 0)

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Cost ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Sub ===
/-!
# Closed sublattices

A sublattice containing both endpoints of a rank lattice is complete
iff it is closed. The subtype is again a rank lattice.
-/

section
noncomputable section

open Filter Set OAI.NumberTheory.HeckeWeil.AR Topology

namespace SubLat

section
variable {L : Type*} [CompleteLattice L] (S : CompleteSublattice L)

theorem sup_mem {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S :=
  S.supClosed' hx hy

theorem inf_mem {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S :=
  S.infClosed' hx hy

theorem iSup_mem {ι : Sort*} {f : ι → L} (h : ∀ i, f i ∈ S) : ⨆ i, f i ∈ S :=
  S.sSupClosed' (range_subset_iff.mpr h)

theorem iInf_mem {ι : Sort*} {f : ι → L} (h : ∀ i, f i ∈ S) : ⨅ i, f i ∈ S :=
  S.sInfClosed' (range_subset_iff.mpr h)

instance : InfSet (CompleteSublattice L) where
  sInf t :=
    { carrier := {x | ∀ s ∈ t, x ∈ s}
      supClosed' := fun _ hx _ hy s hs => s.supClosed' (hx s hs) (hy s hs)
      infClosed' := fun _ hx _ hy s hs => s.infClosed' (hx s hs) (hy s hs)
      sSupClosed' := fun _ h s hs => s.sSupClosed' fun _ hu => h hu s hs
      sInfClosed' := fun _ h s hs => s.sInfClosed' fun _ hu => h hu s hs }

-- These lemmas concern the lattice of sublattices, not the elements of a
-- sublattice of sets as in Mathlib.Order.CompleteLattice.SetLike.
@[simp] lemma Family.mem_sInf {x : L} {t : Set (CompleteSublattice L)} :
    x ∈ sInf t ↔ ∀ s ∈ t, x ∈ s := Iff.rfl

instance : CompleteLattice (CompleteSublattice L) where
  __ := completeLatticeOfInf _ fun _ =>
    ⟨fun s hs _ h => Family.mem_sInf.mp h s hs, fun _ h _ hx => Family.mem_sInf.mpr fun _ hs => h hs hx⟩
  top := ⊤
  le_top _ _ _ := mem_univ _
  inf s t :=
    { carrier := (s ∩ t : Set L)
      supClosed' := fun _ hx _ hy => ⟨s.supClosed' hx.1 hy.1, t.supClosed' hx.2 hy.2⟩
      infClosed' := fun _ hx _ hy => ⟨s.infClosed' hx.1 hy.1, t.infClosed' hx.2 hy.2⟩
      sSupClosed' := fun _ h => ⟨s.sSupClosed' fun _ hu => (h hu).1, t.sSupClosed' fun _ hu => (h hu).2⟩
      sInfClosed' := fun _ h => ⟨s.sInfClosed' fun _ hu => (h hu).1, t.sInfClosed' fun _ hu => (h hu).2⟩ }
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h k _ hx := ⟨h hx, k hx⟩

@[simp] lemma Family.mem_iInf {x : L} {ι : Sort*} {f : ι → CompleteSublattice L} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by simp [iInf]

@[simp] lemma Family.mem_inf {x : L} {s t : CompleteSublattice L} :
    x ∈ s ⊓ t ↔ x ∈ s ∧ x ∈ t := Iff.rfl

@[simp] lemma Family.mem_top (x : L) : x ∈ (⊤ : CompleteSublattice L) := mem_univ _

lemma Family.ext {s t : CompleteSublattice L} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t :=
  SetLike.ext h

end
end SubLat

namespace OAI.NumberTheory.ShaFiniteness

lemma tendsto_finset_sup {ι L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [SupConvergenceClass L] (f : ι → L) :
    Tendsto (fun s : Finset ι => s.sup f) atTop (𝓝 (⨆ i, f i)) := by
  have : (⨆ s : Finset ι, s.sup f) = ⨆ i, f i :=
    le_antisymm (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup _ i)
      (iSup_le fun i => le_iSup_of_le {i} (by simp))
  rw [← this]
  exact tendsto_atTop_iSup (fun _ _ h => Finset.sup_mono h)

lemma tendsto_finset_inf {ι L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [InfConvergenceClass L] (f : ι → L) :
    Tendsto (fun s : Finset ι => s.inf f) atTop (𝓝 (⨅ i, f i)) :=
  tendsto_finset_sup (L := Lᵒᵈ) f

variable {L : Type*} [RankLat L]

lemma gap_le_dist (x y : L) : gap x y ≤ dist x y := by
  rw [dist_eq_d1]
  exact le_add_of_nonneg_right (gap_nonneg ..)

lemma gap_iSup_le {ι : Type*} (f : ι → L) (x : L) {b : ι → ℝ} {r : ℝ}
    (hb : HasSum b r) (h : ∀ i, gap (f i) x ≤ b i) :
    gap (⨆ i, f i) x ≤ r :=
  le_of_tendsto_of_tendsto' (ar_tendsto_gap (tendsto_finset_sup f) tendsto_const_nhds) hb
    (fun s => (gap_sup_sum s f x).trans (Finset.sum_le_sum fun i _ => h i))

end OAI.NumberTheory.ShaFiniteness

namespace SubLat

open OAI.NumberTheory.ShaFiniteness

variable {L : Type*} [RankLat L]

/-- Constructor from closure under finite operations and limits. -/
def ofClosed (s : Set L) (bot : ⊥ ∈ s) (top : ⊤ ∈ s)
    (sup : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊔ y ∈ s)
    (inf : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊓ y ∈ s) (cl : IsClosed s) :
    CompleteSublattice L where
  carrier := s
  supClosed' _ hx _ hy := sup hx hy
  infClosed' _ hx _ hy := inf hx hy
  sSupClosed' t h := by
    rw [sSup_eq_iSup']
    exact cl.mem_of_tendsto (tendsto_finset_sup _) (.of_forall fun _ =>
      Finset.sup_mem s bot (fun _ hx _ hy => sup hx hy) _ _ fun i _ => h i.property)
  sInfClosed' t h := by
    rw [sInf_eq_iInf']
    exact cl.mem_of_tendsto (tendsto_finset_inf _) (.of_forall fun _ =>
      Finset.inf_mem s top (fun _ hx _ hy => inf hx hy) _ _ fun i _ => h i.property)

lemma isClosed (S : CompleteSublattice L) : IsClosed (S : Set L) := by
  apply isClosed_of_closure_subset
  intro x hx
  let y := sInf ((S : Set L) ∩ Ici x)
  have ym : y ∈ S := S.sInfClosed' inter_subset_left
  have xy : x ≤ y := le_sInf fun _ h => h.2
  suffices yx : y ≤ x from le_antisymm yx xy ▸ ym
  by_contra ne
  have pos : 0 < gap y x := by
    rw [gap_of_ge xy]
    exact sub_pos_of_lt (strictMono_len (lt_of_le_not_ge xy ne))
  obtain ⟨ε, εpos, εlt⟩ := exists_between pos
  let b := fun n : ℕ => ε / 2 / 2 ^ n
  have sum : HasSum b ε := hasSum_geometric_two' _
  choose f fm fd using fun n => Metric.mem_closure_iff.mp hx (b n) (by unfold b; positivity)
  have d n : dist (f n) x ≤ b n := by rw [dist_comm]; exact (fd n).le
  have lim : Tendsto f atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) d sum.summable.tendsto_atTop_zero)
  have yi : y ≤ ⨆ i, f i := sInf_le
    ⟨SubLat.iSup_mem S fm, le_of_tendsto' lim (le_iSup _)⟩
  exact εlt.not_ge ((gap_mono_left yi x).trans
    (gap_iSup_le f x sum fun n => (gap_le_dist ..).trans (d n)))

variable (S : CompleteSublattice L)

instance : ValLat S where
  len x := len (x : L)
  len_mono _ _ h := len_mono h
  len_val x y := len_val (x : L) y

instance : RankLat S where
  len_bot := len_bot (L := L)
  dist_eq_d1 x y := dist_eq_d1 (x : L) y
  strict := ⟨fun _ _ h => strictMono_len (L := L) h⟩
  complete := (SubLat.isClosed S).completeSpace_coe

lemma len_eq (x : S) : len x = len (x : L) := rfl
lemma gap_eq (x y : S) : gap x y = gap (x : L) y := rfl
lemma total_eq : total S = total L := rfl

end SubLat
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Sub ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
