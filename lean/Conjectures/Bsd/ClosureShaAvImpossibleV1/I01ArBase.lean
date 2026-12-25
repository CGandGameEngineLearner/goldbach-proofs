import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.ModularLattice
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UnitInterval

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1.CAT

open Filter
open scoped unitInterval Topology NNReal

class Space (X : Type*) [MetricSpace X] : Prop where
  segment (a b : X) (t : I) : ∃ c : X, ∀ z : X,
    dist z c ^ 2 ≤ (1 - (t : ℝ)) * dist z a ^ 2 + t * dist z b ^ 2 -
      (1 - (t : ℝ)) * t * dist a b ^ 2

variable {X Y : Type*} [MetricSpace X] [Space X] [MetricSpace Y] [Space Y]

def chord (a b : X) (t : I) : X :=
  (Space.segment a b t).choose

theorem cn (a b : X) (t : I) (z : X) :
    dist z (chord a b t) ^ 2 ≤
      (1 - (t : ℝ)) * dist z a ^ 2 + t * dist z b ^ 2 -
      (1 - (t : ℝ)) * t * dist a b ^ 2 :=
  (Space.segment a b t).choose_spec z

variable {a b z : X} {t : I}

theorem eq_chord (ha : dist z a ≤ t * dist a b)
    (hb : dist z b ≤ (1 - (t : ℝ)) * dist a b) : z = chord a b t := by
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) le_rfl
  have ha' := pow_le_pow_left₀ dist_nonneg ha 2
  have hb' := pow_le_pow_left₀ dist_nonneg hb 2
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  linear_combination (1 - (t : ℝ)) * ha' + (t : ℝ) * hb'

theorem chord_zero (a b : X) : chord a b 0 = a := by
  symm
  exact eq_chord (by simp) (by simp)

theorem chord_one (a b : X) : chord a b 1 = b := by
  symm
  exact eq_chord (by simp [dist_comm]) (by simp)

theorem chord_same (a : X) (t : I) : chord a a t = a := by
  symm
  exact eq_chord (by simp) (by simp)

private theorem chord_endpoints (a b : X) (t : I) :
    dist (chord a b t) a = t * dist a b ∧
    dist (chord a b t) b = (1 - (t : ℝ)) * dist a b := by
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have ha : dist (chord a b t) a ≤ t * dist a b := by
    rw [dist_comm]
    refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_self]
    exact le_of_eq (by ring)
  have hb : dist (chord a b t) b ≤ (1 - (t : ℝ)) * dist a b := by
    rw [dist_comm]
    refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_self, dist_comm b a]
    exact le_of_eq (by ring)
  constructor
  · linarith [dist_triangle_left a b (chord a b t)]
  · linarith [dist_triangle_left a b (chord a b t)]

theorem dist_chord_left (a b : X) (t : I) :
    dist (chord a b t) a = t * dist a b := (chord_endpoints a b t).1

theorem dist_chord_right (a b : X) (t : I) :
    dist (chord a b t) b = (1 - (t : ℝ)) * dist a b := (chord_endpoints a b t).2

theorem chord_symm (a b : X) (t : I) :
    chord a b (σ t) = chord b a t := by
  apply eq_chord
  · rw [dist_chord_right, unitInterval.coe_symm_eq, sub_sub_cancel, dist_comm a b]
  · rw [dist_chord_left, unitInterval.coe_symm_eq, dist_comm a b]

theorem map_chord {f : X → Y} (hf : Isometry f) (a b : X) (t : I) :
    f (chord a b t) = chord (f a) (f b) t := by
  apply eq_chord <;> simp [hf.dist_eq, dist_chord_left, dist_chord_right]

theorem dist_chord_time (a b : X) (s t : I) :
    dist (chord a b s) (chord a b t) = dist s t * dist a b := by
  rw [Subtype.dist_eq, Real.dist_eq]
  apply le_antisymm
  · refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_chord_left, dist_chord_right, mul_pow |(s : ℝ) - t|, sq_abs]
    exact le_of_eq (by ring)
  · have h := abs_dist_sub_le (chord a b s) (chord a b t) a
    rwa [dist_chord_left, dist_chord_left, ← sub_mul, abs_mul,
      abs_of_nonneg (dist_nonneg (x := a) (y := b))] at h

theorem dist_chord_tip (a b c : X) (t : I) :
    dist (chord a b t) (chord a c t) ≤ t * dist b c := by
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
  rw [dist_chord_left, dist_comm _ c]
  have h := cn a b t c
  rw [dist_comm c a, dist_comm c b] at h
  linear_combination (t : ℝ) * h

theorem dist_chord_le (a b c d : X) (t : I) :
    dist (chord a b t) (chord c d t) ≤ (1 - (t : ℝ)) * dist a c + t * dist b d := by
  refine (dist_triangle _ (chord c b t) _).trans (add_le_add ?_ (dist_chord_tip c b d t))
  simpa only [chord_symm, unitInterval.coe_symm_eq] using dist_chord_tip b a c (σ t)

theorem chord_convexComb (a b : X) (r s t : I) :
    chord a b (Set.Icc.convexComb r s t) =
    chord (chord a b r) (chord a b s) t := by
  symm
  apply eq_chord
  · have h := dist_chord_le (chord a b r) (chord a b s) a a t
    rw [chord_same, dist_chord_left, dist_chord_left] at h
    rw [Set.Icc.coe_convexComb]
    linear_combination h
  · have h := dist_chord_le (chord a b r) (chord a b s) b b t
    rw [chord_same, dist_chord_right, dist_chord_right] at h
    rw [Set.Icc.coe_convexComb]
    linear_combination h

theorem chord_chord_tip (a b : X) (s t : I) :
    chord a (chord a b s) t = chord a b (s * t) := by
  have h := (chord_convexComb a b 0 s t).symm
  rw [chord_zero] at h
  rw [h]
  congr 1
  ext
  simp [mul_comm]

theorem tendsto_chord {α : Type*} {l : Filter α}
    {f g : α → X} {r : α → I}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hr : Tendsto r l (𝓝 t)) :
    Tendsto (fun i => chord (f i) (g i) (r i)) l (𝓝 (chord a b t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h :
      Tendsto (fun i => ((1 - (r i : ℝ)) * dist (f i) a + r i * dist (g i) b) +
        dist (r i) t * dist a b) l (𝓝 0) := by
    have hr' := (continuous_subtype_val.tendsto t).comp hr
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub hr').mul
      (tendsto_iff_dist_tendsto_zero.mp hf) |>.add
      (hr'.mul (tendsto_iff_dist_tendsto_zero.mp hg))).add
      ((tendsto_iff_dist_tendsto_zero.mp hr).mul_const (dist a b))
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h
  intro i
  exact (dist_triangle _ (chord a b (r i)) _).trans
    (add_le_add (dist_chord_le _ _ _ _ _) (dist_chord_time a b (r i) t).le)

theorem continuous_chord {α : Type*} [TopologicalSpace α]
    {f g : α → X} {r : α → I}
    (hf : Continuous f) (hg : Continuous g) (hr : Continuous r) :
    Continuous (fun i => chord (f i) (g i) (r i)) :=
  continuous_iff_continuousAt.mpr fun x => tendsto_chord (hf.tendsto x) (hg.tendsto x) (hr.tendsto x)

def halfTime : I := ⟨1 / 2, by constructor <;> norm_num⟩

theorem coe_halfTime : (halfTime : ℝ) = 1 / 2 := rfl
theorem symm_halfTime : σ halfTime = halfTime := by ext; simp [coe_halfTime]; norm_num

theorem chord_halfTime_symm (a b : X) : chord a b halfTime = chord b a halfTime := by
  simpa only [symm_halfTime] using chord_symm a b halfTime

def Geoconvex (s : Set X) : Prop :=
  ∀ ⦃a : X⦄, a ∈ s → ∀ ⦃b : X⦄, b ∈ s → ∀ t, chord a b t ∈ s

namespace Geoconvex

variable {s u : Set X}

theorem univ : Geoconvex (Set.univ : Set X) :=
  fun _ _ _ _ _ => Set.mem_univ _

theorem inter (hs : Geoconvex s) (hu : Geoconvex u) : Geoconvex (s ∩ u) :=
  fun _ ha _ hb t => ⟨hs ha.1 hb.1 t, hu ha.2 hb.2 t⟩

theorem iInter {ι : Sort*} {S : ι → Set X} (h : ∀ i, Geoconvex (S i)) :
    Geoconvex (⋂ i, S i) := by
  intro a ha b hb t
  simp only [Set.mem_iInter] at *
  exact fun i => h i (ha i) (hb i) t

theorem closure (hs : Geoconvex s) : Geoconvex (closure s) := by
  intro a ha b hb t
  refine map_mem_closure₂ (f := fun x y => chord x y t) ?_ ha hb (fun _ hx _ hy => hs hx hy t)
  exact continuous_chord continuous_fst continuous_snd continuous_const

theorem of_range {Z : Type*} [MetricSpace Z] {f : Z → X}
    (h : Geoconvex (Set.range f)) (hf : Isometry f) : Space Z where
  segment a b t := by
    obtain ⟨c, hc⟩ := h (Set.mem_range_self a) (Set.mem_range_self b) t
    refine ⟨c, fun z => ?_⟩
    simpa only [← hc, hf.dist_eq] using cn (f a) (f b) t (f z)

theorem space (hs : Geoconvex s) : Space s :=
  of_range (by simpa) isometry_subtype_coe

theorem range_iso {f : Y → X} (hf : Isometry f) :
    Geoconvex (Set.range f) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t
  exact ⟨_, map_chord hf a b t⟩

theorem closedBall (x : X) (r : ℝ) : Geoconvex (Metric.closedBall x r) := by
  intro a ha b hb t
  rw [Metric.mem_closedBall] at *
  have h := dist_chord_le a b x x t
  rw [chord_same] at h
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_sub_nonneg t
  linear_combination h + (1 - (t : ℝ)) * ha + (t : ℝ) * hb

theorem equalizer {f g : X → Y} (hf : Isometry f) (hg : LipschitzWith 1 g) :
    Geoconvex {x | f x = g x} := by
  intro a ha b hb t
  simp only [Set.mem_ofPred_eq] at *
  rw [map_chord hf]
  symm
  apply eq_chord
  · rw [hf.dist_eq, ha]
    simpa [dist_chord_left] using hg.dist_le_mul (chord a b t) a
  · rw [hf.dist_eq, hb]
    simpa [dist_chord_right] using hg.dist_le_mul (chord a b t) b

theorem fixed {f : X → X} (hf : LipschitzWith 1 f) :
    Geoconvex {x | f x = x} := by
  simpa [eq_comm] using equalizer isometry_id hf

end Geoconvex

theorem val_chord {s : Set X} [Space s] (a b : s) (t : I) :
    ((chord a b t : s) : X) = chord (a : X) b t :=
  map_chord isometry_subtype_coe a b t

def cross (a b c d : X) : ℝ :=
  (dist a d ^ 2 + dist b c ^ 2 - dist a c ^ 2 - dist b d ^ 2) / 2

omit [Space X] in
theorem cross_symm (a b c d : X) : cross a b c d = cross c d a b := by
  simp only [cross]
  rw [dist_comm a d, dist_comm b c, dist_comm a c, dist_comm b d]
  ring

omit [Space X] in
theorem cross_neg (a b c d : X) : cross a b d c = -cross a b c d := by
  simp only [cross]; ring

omit [Space X] in
theorem cross_self (a b : X) : cross a b a b = dist a b ^ 2 := by
  simp only [cross, dist_self, dist_comm b a]
  ring

omit [Space X] in
theorem cross_add (a b c d m : X) :
    cross a b c d = cross a b c m + cross a b m d := by
  simp only [cross]; ring

theorem cn_joint (a b c d : X) (t : I) :
    dist (chord a c t) (chord b d t) ^ 2 ≤
    (1 - (t : ℝ)) ^ 2 * dist a b ^ 2 + (t : ℝ) ^ 2 * dist c d ^ 2 +
      2 * (1 - (t : ℝ)) * t * cross a b c d := by
  refine (cn _ _ _ _).trans ?_
  rw [dist_comm _ b, dist_comm _ d]
  have hb := cn a c t b
  have hd := cn a c t d
  rw [dist_comm b a] at hb
  rw [dist_comm d a, dist_comm d c] at hd
  unfold cross
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_sub_nonneg t
  linear_combination (1 - (t : ℝ)) * hb + (t : ℝ) * hd

private theorem polar {A B c : ℝ} (a : 0 < A) (b : 0 < B)
    (h : ∀ t : I, 0 ≤ (1 - (t : ℝ)) ^ 2 * A ^ 2 + (t : ℝ) ^ 2 * B ^ 2 +
      2 * (1 - (t : ℝ)) * t * -c) : c ≤ A * B := by
  let t : I := ⟨A / (A+B), unitInterval.div_mem a.le (by positivity) (by linarith)⟩
  specialize h t
  dsimp [t] at h
  field_simp at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*A*B by positivity)
  linear_combination h

theorem cross_le (a b c d : X) : cross a b c d ≤ dist a b * dist c d := by
  by_cases hab : a = b
  · subst b; simp only [cross, dist_self]; exact le_of_eq (by ring)
  by_cases hcd : c = d
  · subst d; simp only [cross, dist_self]; exact le_of_eq (by ring)
  refine polar (dist_pos.mpr hab) (dist_pos.mpr hcd) ?_
  intro t
  rw [dist_comm c d, ← cross_neg]
  exact (sq_nonneg _).trans (cn_joint _ _ _ _ _)

theorem abs_cross_le (a b c d : X) : |cross a b c d| ≤ dist a b * dist c d := by
  refine abs_le.mpr ⟨neg_le.mp ?_, cross_le _ _ _ _⟩
  rw [← cross_neg, dist_comm c d]
  exact cross_le _ _ _ _

def Quad (s : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ∀ t : I,
    f (chord a b t) ≤ (1 - (t : ℝ)) * f a + t * f b -
      (1 - (t : ℝ)) * t * dist a b ^ 2

variable {s : Set X} {f : X → ℝ}

theorem quad_dist (s : Set X) (z : X) : Quad s (fun a => dist z a ^ 2) :=
  fun a _ b _ t => cn a b t z

theorem Quad.variance (hf : Quad s f) (hs : Geoconvex s)
    (ha : a ∈ s) (h : IsMinOn f s a) (hb : b ∈ s) :
    f a + dist a b ^ 2 ≤ f b := by
  suffices f a + (1 - 0) * dist a b ^ 2 ≤ f b by simpa using this
  refine le_of_tendsto (show Tendsto (fun t : ℝ => f a + (1 - t) * dist a b ^ 2)
    (𝓝[>] 0) (𝓝 (f a + (1 - 0) * dist a b ^ 2)) from
    (Continuous.continuousWithinAt (by fun_prop))) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with t ht ht'
  let t' : I := ⟨t, (show 0 < t from ht).le, ht'⟩
  have hh := (h (hs ha hb t')).trans (hf ha hb t')
  apply le_of_mul_le_mul_left _ (show 0 < t from ht)
  dsimp [t'] at hh
  linear_combination hh

theorem Quad.exists_min (hf : Quad s f) (hs : Geoconvex s)
    (hc : IsComplete s) (hne : s.Nonempty)
    (hb : BddBelow (f '' s)) (hclosed : ∀ r, IsClosed {x ∈ s | f x ≤ r}) :
    ∃ a ∈ s, IsMinOn f s a := by
  let l := sInf (f '' s)
  have hl {x} (hx : x ∈ s) : l ≤ f x := csInf_le hb ⟨x, hx, rfl⟩
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_tendsto_sInf (hne.image f) hb
  choose x hx heq using hr'
  have hx' : Tendsto (fun n => f (x n)) atTop (𝓝 l) := by simpa only [heq]
  have hcau : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx'.eventually
      (gt_mem_nhds (show l < l + ε^2/4 from lt_add_of_pos_right _ (by positivity))))
    change ∀ n ≥ N, f (x n) < _ at hN
    refine ⟨N, fun m hm n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h := (hl (hs (hx m) (hx n) halfTime)).trans (hf (hx m) (hx n) halfTime)
    rw [coe_halfTime] at h
    linarith only [h, hN m hm, hN n hn]
  obtain ⟨a, ha, hxa⟩ := hc _ hcau (le_principal_iff.mpr (show ∀ᶠ n in atTop, x n ∈ s
    from Eventually.of_forall hx))
  have ha' : f a ≤ l := by
    refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    refine ((hclosed b).mem_of_tendsto (show Tendsto x atTop (𝓝 a) from hxa) ?_).2
    filter_upwards [hx'.eventually (ge_mem_nhds hb)] with n hn
    exact ⟨hx n, hn⟩
  exact ⟨a, ha, isMinOn_iff.mpr fun y hy => ha'.trans (hl hy)⟩

theorem Quad.unique (hf : Quad s f) (hs : Geoconvex s)
    (ha : a ∈ s) (h : IsMinOn f s a) (hb : b ∈ s) (hle : f b ≤ f a) : b = a := by
  symm
  apply dist_le_zero.mp
  nlinarith [hf.variance hs ha h hb]

structure Projects (s : Set X) (x p : X) : Prop where
  mem : p ∈ s
  sq_le : ∀ ⦃y⦄, y ∈ s → dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2

omit [Space X] in
theorem Projects.dist_le {x p y : X} (h : Projects s x p) (hy : y ∈ s) :
    dist x p ≤ dist x y :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (h.sq_le hy)) dist_nonneg

omit [Space X] in
theorem Projects.unique {x p y : X} (h : Projects s x p) (hy : y ∈ s)
    (hle : dist x y ≤ dist x p) : y = p := by
  symm
  apply dist_le_zero.mp
  nlinarith [h.sq_le hy, dist_nonneg (x:=x) (y:=y)]

theorem Projects.contract {x p y q : X} (h : Projects s x p) (h' : Projects s y q) :
    dist p q ≤ dist x y := by
  have ha := h.sq_le h'.mem
  have hb := h'.sq_le h.mem
  rw [dist_comm q p] at hb
  have hc := cross_le x y p q
  unfold cross at hc
  nlinarith [dist_nonneg (x:=x) (y:=y)]

def project (s : Set X) (x : X) : X := by
  classical
  exact if h : ∃ p, Projects s x p then h.choose else x

theorem Geoconvex.projects (hs : Geoconvex s)
    (hc : IsComplete s) (hne : s.Nonempty) (x : X) : Projects s x (project s x) := by
  have hex : ∃ p, Projects s x p := by
    have hb : BddBelow ((fun y => dist x y ^ 2) '' s) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨_, -, rfl⟩
      exact sq_nonneg _
    obtain ⟨p, hp, h⟩ := (quad_dist s x).exists_min hs hc hne hb (fun r =>
      hc.isClosed.inter (isClosed_le (show Continuous (fun y => dist x y ^ 2) by fun_prop)
        (continuous_const (y := r))))
    exact ⟨p, hp, fun _ hy => (quad_dist s x).variance hs hp h hy⟩
  rw [project, dite_eq_left hex]
  exact hex.choose_spec

omit [Space X] in
theorem project_self {x : X} (h : x ∈ s) : project s x = x := by
  unfold project
  split
  · rename_i hp
    exact (hp.choose_spec.unique h (by simp)).symm
  · rfl

theorem Geoconvex.lipschitz_project (hs : Geoconvex s)
    (hc : IsComplete s) (hne : s.Nonempty) : LipschitzWith 1 (project s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using (hs.projects hc hne x).contract (hs.projects hc hne y)

end Conjectures.Bsd.ShaAvImpossibleV1.CAT

namespace Isometry

export Conjectures.Bsd.ShaAvImpossibleV1.CAT (map_chord)

end Isometry
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

class Len (L : Type*) where
  len : L → ℝ
export Len (len)

class ValLat (L : Type*) extends Lattice L, Len L where
  len_mono : Monotone (len : L → ℝ)
  len_val (x y : L) : len (x ⊓ y) + len (x ⊔ y) = len x + len y
export ValLat (len_mono len_val)

class Strict (L : Type*) [ValLat L] : Prop where
  strictMono_len : StrictMono (len : L → ℝ)
export Strict (strictMono_len)

structure Val (L : Type*) [Lattice L] where
  eval : L → ℝ
  mono : Monotone eval
  add (x y : L) : eval (x ⊓ y) + eval (x ⊔ y) = eval x + eval y

instance (L : Type*) [Lattice L] : CoeFun (Val L) (fun _ => L → ℝ) := ⟨Val.eval⟩

def lenVal (L : Type*) [ValLat L] : Val L := ⟨len, len_mono, len_val⟩

def gap {L : Type*} [ValLat L] (x y : L) : ℝ := len x - len (x ⊓ y)
def d1 {L : Type*} [ValLat L] (x y : L) : ℝ := gap x y + gap y x
def Val.gap {L : Type*} [Lattice L] (v : Val L) (x y : L) : ℝ := v x - v (x ⊓ y)

class RankLat (L : Type*) extends CompleteLattice L, ValLat L, MetricSpace L where
  len_bot : len (⊥ : L) = 0
  dist_eq_d1 (x y : L) : dist x y = d1 x y
  strict : Strict L
  complete : CompleteSpace L
instance {L : Type*} [h : RankLat L] : Strict L := h.strict
instance {L : Type*} [h : RankLat L] : CompleteSpace L := h.complete
export RankLat (len_bot dist_eq_d1)

def total (L : Type*) [RankLat L] : ℝ := len (⊤ : L)

class Shift (X : Type*) where
  shift : X → ℝ → X
  rate : ℝ
export Shift (shift rate)

class Axis (X : Type*) extends Len X, Zero X, Shift X where
  rate_nonneg : 0 ≤ rate
  shift_zero (x) : shift x 0 = x
  shift_shift (x) (s t : ℝ) : shift (shift x s) t = shift x (s + t)
  len_zero : len (0 : X) = 0
  len_shift (x) (s : ℝ) : len (shift x s) = len x + rate * s
namespace Axis
export Shift (shift rate)
end Axis
export Axis (rate_nonneg shift_zero shift_shift len_zero len_shift)

def anchor {X : Type*} [Axis X] (t : ℝ) : X := shift 0 t

class ShiftLat (X : Type*) extends ValLat X, Axis X where
  shift_mono (s : ℝ) : Monotone (fun x : X => shift x s)
  monotone_shift (x : X) : Monotone (shift x)
export ShiftLat (shift_mono monotone_shift)

section
variable {X : Type*} [ShiftLat X]

def Capped (x : X) : Prop := ∃ a b, anchor a ≤ x ∧ x ≤ anchor b

def clip (x : X) (a b : ℝ) : X := x ⊓ anchor b ⊔ anchor a

def InCap (a b : ℝ) (x : X) : Prop := anchor a ≤ x ∧ x ≤ anchor b

def call (x y : X) (s : ℝ) : ℝ := gap y (shift x s)

end

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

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

lemma gap_self (x : L) : v.gap x x = 0 := v.gap_of_le le_rfl

lemma gap_sub_rev (x y : L) : v.gap x y - v.gap y x = v x - v y := by
  rw [gap_eq, gap_eq, inf_comm]
  ring

lemma sub_le_gap (x y : L) : v x - v y ≤ v.gap x y := by
  rw [← v.gap_sub_rev]
  exact sub_le_self _ (v.gap_nonneg ..)

lemma gap_inf (x y : L) : v.gap x (x ⊓ y) = v.gap x y :=
  v.gap_of_ge inf_le_left

lemma gap_inf' (x y : L) : v.gap x (y ⊓ x) = v.gap x y := by
  rw [inf_comm, gap_inf]

lemma gap_sup (x y : L) : v.gap (x ⊔ y) y = v.gap x y := by
  rw [gap_of_ge _ le_sup_right, gap_eq_sup]

lemma gap_sup' (x y : L) : v.gap (y ⊔ x) y = v.gap x y := by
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

lemma d1_self (x : L) : v.d1 x x = 0 := by simp [d1, v.gap_self]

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
  simpa [v.gap_self] using v.gap_inf_le x z y z

lemma gap_inf_left_le (x y z : L) :
    v.gap (x ⊓ y) (x ⊓ z) ≤ v.gap y z := by
  simpa [v.gap_self] using v.gap_inf_le x y x z

lemma gap_sup_right_le (x y z : L) :
    v.gap (x ⊔ z) (y ⊔ z) ≤ v.gap x y := by
  simpa [v.gap_self] using v.gap_sup_le x z y z

lemma gap_sup_left_le (x y z : L) :
    v.gap (x ⊔ y) (x ⊔ z) ≤ v.gap y z := by
  simpa [v.gap_self] using v.gap_sup_le x y x z

lemma d1_inf_right_le (x y z : L) :
    v.d1 (x ⊓ z) (y ⊓ z) ≤ v.d1 x y := by
  simpa [v.d1_self] using v.d1_inf_le x z y z

lemma d1_inf_left_le (x y z : L) :
    v.d1 (x ⊓ y) (x ⊓ z) ≤ v.d1 y z := by
  simpa [v.d1_self] using v.d1_inf_le x y x z

lemma d1_sup_right_le (x y z : L) :
    v.d1 (x ⊔ z) (y ⊔ z) ≤ v.d1 x y := by
  simpa [v.d1_self] using v.d1_sup_le x z y z

lemma d1_sup_left_le (x y z : L) :
    v.d1 (x ⊔ y) (x ⊔ z) ≤ v.d1 y z := by
  simpa [v.d1_self] using v.d1_sup_le x y x z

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

lemma gap_self (x : L) : gap x x = 0 :=
  (lenVal L).gap_self x

lemma gap_sub_rev (x y : L) : gap x y - gap y x = len x - len y :=
  (lenVal L).gap_sub_rev x y

lemma sub_le_gap (x y : L) : len x - len y ≤ gap x y :=
  (lenVal L).sub_le_gap x y

lemma gap_inf (x y : L) : gap x (x ⊓ y) = gap x y :=
  (lenVal L).gap_inf x y

lemma gap_inf' (x y : L) : gap x (y ⊓ x) = gap x y :=
  (lenVal L).gap_inf' x y

lemma gap_sup (x y : L) : gap (x ⊔ y) y = gap x y :=
  (lenVal L).gap_sup x y

lemma gap_sup' (x y : L) : gap (y ⊔ x) y = gap x y :=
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

lemma d1_self (x : L) : d1 x x = 0 :=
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

lemma eval_lenVal (x : L) : lenVal L x = len x := rfl
lemma gap_lenVal (x y : L) : (lenVal L).gap x y = gap x y := rfl
lemma d1_lenVal (x y : L) : (lenVal L).d1 x y = d1 x y := rfl

variable [Strict L] {x y : L}

lemma eq_of_len {x y : L} (h : x ≤ y) (h' : len y ≤ len x) : x = y := by
  by_contra ne
  exact (strictMono_len (lt_of_le_of_ne h ne)).not_ge h'

lemma eq_of_len_eq (h : x ≤ y) (h' : len x = len y) : x = y :=
  eq_of_len h h'.ge

lemma gap_eq_zero : gap x y = 0 ↔ x ≤ y :=
  ⟨fun h => inf_eq_left.mp (eq_of_len_eq inf_le_left (sub_eq_zero.mp h).symm), gap_of_le⟩

lemma le_of_gap (h : gap x y ≤ 0) : x ≤ y :=
  gap_eq_zero.mp (h.antisymm (gap_nonneg ..))

lemma d1_eq_zero : d1 x y = 0 ↔ x = y := by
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

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

open Conjectures.Bsd.ShaAvImpossibleV1.CAT
open scoped unitInterval
export Conjectures.Bsd.ShaAvImpossibleV1.CAT (chord)

def size {X : Type*} [Dist X] [Zero X] (x : X) : ℝ := dist x 0

def pair {X : Type*} [Dist X] [Zero X] (x y : X) : ℝ :=
  (size x ^ 2 + size y ^ 2 - dist x y ^ 2) / 2

class Cat (X : Type*) extends MetricSpace X, Zero X where
  comparison : Space X
  complete : CompleteSpace X

instance {X : Type*} [h : Cat X] : Space X := h.comparison
instance {X : Type*} [h : Cat X] : CompleteSpace X := h.complete

def halfChord {X : Type*} [MetricSpace X] [Space X] (x y : X) : X :=
  chord x y ⟨1 / 2, by constructor <;> norm_num⟩

class Dil (X : Type*) where
  dil : ℝ → X → X
export Dil (dil)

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

def cadd {X : Type*} [Cone X] (x y : X) : X := dil 2 (halfChord x y)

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

def tightSet (X : Type*) [WBT X] : Set X := closure {x | Capped x}
def Tight {X : Type*} [WBT X] (x : X) : Prop := x ∈ tightSet X

class BT (X : Type*) extends WBT X where
  tight : ∀ x : X, Tight x

class WBTCone (X : Type*) extends WBT X, AxialCone X where
  dil_mono (t : ℝ) : Monotone (dil t : X → X)
export WBTCone (dil_mono)

class BTCone (X : Type*) extends BT X, WBTCone X

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

open MeasureTheory Filter Set
open scoped Topology

def tailLen {L : Type*} [RankLat L] (f : ℝ → L) (t : ℝ) : ℝ :=
  len (f t) - if t ≤ 0 then total L else 0

structure IsFil {L : Type*} [RankLat L] (f : ℝ → L) : Prop where
  anti : Antitone f
  left (t : ℝ) : ContinuousWithinAt f (Iic t) t
  tail : Integrable (fun t => (1 + |t|) * tailLen f t) volume

universe u

class Flags (X : Type u) extends BTCone X where
  Obj : Type u
  [rankLat : RankLat Obj]
  cut : X → ℝ → Obj
  ind : Obj → X
  isFil_cut (x : X) : IsFil (cut x)
  exists_cut (f : ℝ → Obj) : IsFil f → ∃ x, cut x = f
  le_iff_cut {x y : X} : x ≤ y ↔ ∀ t, cut x t ≤ cut y t
  len_eq_cut (x : X) : len x = ∫ t, tailLen (cut x) t
  cut_zero (t : ℝ) : cut (0 : X) t = if t ≤ 0 then ⊤ else ⊥
  cut_shift (x : X) (s t : ℝ) : cut (shift x s) t = cut x (t - s)
  cut_dil {s : ℝ} (h : 0 < s) (x : X) (t : ℝ) : cut (dil s x) t = cut x (t / s)
  cut_ind (U : Obj) (t : ℝ) :
    cut (ind U) t = if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥

instance {X : Type*} [h : Flags X] : RankLat (Flags.Obj X) := h.rankLat
export Flags (Obj cut ind isFil_cut exists_cut le_iff_cut len_eq_cut
  cut_zero cut_shift cut_dil cut_ind)

def assemble (X : Type*) [Flags X] (f : ℝ → Obj X) : X := by
  classical
  exact if h : IsFil f then (exists_cut f h).choose else 0

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

open Filter Conjectures.Bsd.ShaAvImpossibleV1.CAT
open scoped unitInterval Topology

export Conjectures.Bsd.ShaAvImpossibleV1.CAT (cn eq_chord chord_zero chord_one chord_same
  chord_symm dist_chord_left dist_chord_right dist_chord_time dist_chord_tip
  dist_chord_le chord_convexComb chord_chord_tip continuous_chord
  halfTime coe_halfTime symm_halfTime Geoconvex Projects cross cross_le abs_cross_le)

lemma tendsto_op {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (op : A → B → C) (h : Continuous (fun p : A × B => op p.1 p.2))
    {ι : Type*} {l : Filter ι} {f : ι → A} {g : ι → B} {a : A} {b : B}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => op (f i) (g i)) l (𝓝 (op a b)) :=
  (h.tendsto _).comp (hf.prodMk_nhds hg)

lemma continuous_op {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (op : A → B → C) (h : Continuous (fun p : A × B => op p.1 p.2))
    {ι : Type*} [TopologicalSpace ι] {f : ι → A} {g : ι → B}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => op (f i) (g i)) :=
  h.comp (hf.prodMk hg)

variable {X : Type*} [MetricSpace X]

section
variable [Zero X]

lemma dist_origin (x : X) : dist x 0 = size x := rfl
lemma dist_origin_left (x : X) : dist 0 x = size x := dist_comm ..

lemma size_nonneg (x : X) : 0 ≤ size x := dist_nonneg
lemma size_pos {x : X} : 0 < size x ↔ x ≠ 0 := dist_pos
lemma size_zero : size (0 : X) = 0 := dist_self _
lemma size_eq_zero {x : X} : size x = 0 ↔ x = 0 := dist_eq_zero

lemma size_triangle (x y : X) : size x ≤ dist x y + size y := dist_triangle ..
lemma abs_size_sub (x y : X) : |size x - size y| ≤ dist x y := abs_dist_sub_le ..
lemma dist_le_size_add (x y : X) : dist x y ≤ size x + size y := dist_triangle_right ..

lemma continuous_size : Continuous (size : X → ℝ) :=
  continuous_id.dist continuous_const

lemma tendsto_size {ι : Type*} {l : Filter ι}
    {f : ι → X} {a : X}
    (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => size (f i)) l (𝓝 (size a)) :=
  (continuous_size.tendsto _).comp hf

lemma continuous_size_comp {ι : Type*} [TopologicalSpace ι]
    {f : ι → X}
    (hf : Continuous f) :
    Continuous (fun i => size (f i)) :=
  continuous_size.comp hf

lemma pair_eq (x y : X) :
    pair x y = (size x ^ 2 + size y ^ 2 - dist x y ^ 2) / 2 := rfl

lemma dist_sq_eq (x y : X) :
    dist x y ^ 2 = size x ^ 2 + size y ^ 2 - 2 * pair x y := by
  rw [pair]; ring

lemma pair_comm (x y : X) : pair x y = pair y x := by
  rw [pair, pair, add_comm, dist_comm]

lemma pair_self (x : X) : pair x x = size x ^ 2 := by
  rw [pair, dist_self]; ring

lemma pair_zero_right (x : X) : pair x 0 = 0 := by
  rw [pair, size_zero, dist_origin]; ring

lemma pair_zero_left (x : X) : pair 0 x = 0 := by rw [pair_comm, pair_zero_right]

lemma pair_le (x y : X) : pair x y ≤ size x * size y := by
  have h := sq_le_sq' (abs_le.mp (abs_size_sub x y)).1 (abs_le.mp (abs_size_sub x y)).2
  rw [pair]; linarith

lemma abs_pair_le (x y : X) : |pair x y| ≤ size x * size y := by
  refine abs_le.mpr ⟨?_, pair_le ..⟩
  have h := pow_le_pow_left₀ dist_nonneg (dist_le_size_add x y) 2
  rw [pair]; linarith

lemma eq_of_pair {x y : X} (hx : size x ^ 2 ≤ pair x y) (hy : size y ^ 2 ≤ pair x y) :
    x = y := by
  apply dist_le_zero.mp
  apply le_of_sq_le_sq _ le_rfl
  rw [dist_sq_eq]; linarith

lemma pair_ext {x y : X} (h : ∀ z, pair x z = pair y z) : x = y := by
  apply eq_of_pair
  · rw [pair_comm, ← h, pair_self]
  · rw [h, pair_self]

lemma continuous_pair : Continuous (fun p : X × X => pair p.1 p.2) := by
  unfold pair
  exact (((continuous_size.comp continuous_fst).pow 2).add
    ((continuous_size.comp continuous_snd).pow 2) |>.sub
    ((continuous_dist).pow 2)).div_const 2

lemma tendsto_pair {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → X} {a : X} {b : X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => pair (f i) (g i)) l (𝓝 (pair a b)) :=
  tendsto_op AR.pair continuous_pair hf hg

lemma continuous_pair_comp {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => pair (f i) (g i)) :=
  continuous_op AR.pair continuous_pair hf hg

lemma cross_eq (x y z w : X) :
    cross x y z w = pair x z + pair y w - pair y z - pair x w := by
  rw [cross]; simp only [pair]; ring

lemma pair_sub_eq (x y z : X) : pair x z - pair y z = cross x y z 0 := by
  rw [cross_eq]; simp [pair_zero_right]

variable [Space X]

lemma four_point (x y z w : X) :
    pair x z + pair y w - pair y z - pair x w ≤ dist x y * dist z w := by
  rw [← cross_eq]
  exact cross_le ..

lemma abs_pair_sub_left (x y z : X) :
    |pair x z - pair y z| ≤ dist x y * size z := by
  rw [pair_sub_eq]
  exact abs_cross_le ..

lemma abs_pair_sub_right (x y z : X) :
    |pair x y - pair x z| ≤ size x * dist y z := by
  rw [pair_comm x, pair_comm x, mul_comm]
  exact abs_pair_sub_left ..

lemma size_chord_le (x y : X) (t : I) :
    size (chord x y t) ≤ (1 - (t : ℝ)) * size x + t * size y := by
  simpa only [chord_same, dist_origin] using dist_chord_le x y 0 0 t

lemma size_sq_chord_le (x y : X) (t : I) :
    size (chord x y t) ^ 2 ≤
      (1 - (t : ℝ)) * size x ^ 2 + t * size y ^ 2 -
      (1 - (t : ℝ)) * t * dist x y ^ 2 := by
  simpa only [dist_origin_left] using cn x y t 0

lemma size_chord_origin (x : X) (t : I) :
    size (chord 0 x t) = t * size x := by
  rw [size, dist_chord_left, dist_origin_left]

lemma chord_origin_pair_le (x y : X) (t : I) :
    t * pair x y ≤ pair (chord 0 x t) y := by
  have h := cn 0 x t y
  rw [dist_comm y, dist_sq_eq, size_chord_origin, dist_origin, dist_comm y x,
    dist_sq_eq, dist_origin_left] at h
  linarith

end

variable [Space X]

lemma halfChord_eq (x y : X) : halfChord x y = chord x y halfTime := rfl

lemma halfChord_comm (x y : X) : halfChord x y = halfChord y x :=
  chord_halfTime_symm ..

lemma halfChord_self (x : X) : halfChord x x = x := chord_same ..

lemma dist_halfChord_left (x y : X) : dist (halfChord x y) x = dist x y / 2 := by
  rw [halfChord_eq, dist_chord_left, coe_halfTime]
  ring

lemma dist_halfChord_right (x y : X) : dist (halfChord x y) y = dist x y / 2 := by
  rw [halfChord_comm, dist_halfChord_left, dist_comm]

lemma half_cn (x y z : X) : dist z (halfChord x y) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [halfChord_eq]
  refine (cn ..).trans_eq ?_
  rw [coe_halfTime]
  ring

lemma dist_halfChord_le (x y z w : X) :
    dist (halfChord x y) (halfChord z w) ≤ (dist x z + dist y w) / 2 := by
  rw [halfChord_eq, halfChord_eq]
  refine (dist_chord_le ..).trans_eq ?_
  rw [coe_halfTime]
  ring

lemma continuous_halfChord : Continuous (fun p : X × X => halfChord p.1 p.2) :=
  continuous_chord continuous_fst continuous_snd continuous_const

lemma tendsto_halfChord {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → X} {a : X} {b : X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => halfChord (f i) (g i)) l (𝓝 (halfChord a b)) :=
  tendsto_op AR.halfChord continuous_halfChord hf hg

lemma continuous_halfChord_comp {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => halfChord (f i) (g i)) :=
  continuous_op AR.halfChord continuous_halfChord hf hg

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

variable {X : Type*} [Cone X] {s t : ℝ}

lemma dil_zero_left (x : X) : dil 0 x = 0 := dil_nonpos le_rfl x
lemma dil_one_eq (x : X) : dil 1 x = x := dil_one x

lemma size_dil (ht : 0 ≤ t) (x : X) : size (dil t x) = t * size x := by
  simpa [dil_zero_left, abs_of_nonneg ht, dist_origin] using dist_dil_self ht (le_refl 0) x

lemma dil_zero (t : ℝ) : dil t (0 : X) = 0 := by
  rcases le_total 0 t with h | h
  · rw [← size_eq_zero, size_dil h, size_zero, mul_zero]
  · exact dil_nonpos h _

lemma dil_max_zero (t : ℝ) (x : X) : dil (max t 0) x = dil t x := by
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
  simpa [dil_one_eq] using dist_dil_self ht zero_le_one x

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
  · simp [dil_nonpos h, chord_same]
  · apply eq_chord
    · rw [dist_dil h, dist_dil h, dist_chord_left, mul_left_comm]
    · rw [dist_dil h, dist_dil h, dist_chord_right, mul_left_comm]

lemma dist_dil_all (t : ℝ) (x y : X) :
    dist (dil t x) (dil t y) = max t 0 * dist x y := by
  simpa [dil_max_zero] using dist_dil (le_max_right t 0) x y

lemma dist_dil_self_all (t s : ℝ) (x : X) :
    dist (dil t x) (dil s x) = |max t 0 - max s 0| * size x := by
  simpa [dil_max_zero] using dist_dil_self (le_max_right t 0) (le_max_right s 0) x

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

lemma tendsto_dil {ι : Type*} {l : Filter ι}
    {f : ι → ℝ} {g : ι → X} {a : ℝ} {b : X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => dil (f i) (g i)) l (𝓝 (dil a b)) :=
  tendsto_op AR.dil continuous_dil hf hg

lemma continuous_dil_comp {ι : Type*} [TopologicalSpace ι]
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
  · subst t; simp [dil_zero_left, pair_zero_left]
  rcases le_total t 1 with h' | h'
  · exact small h h' x y
  · have e := small (inv_pos.mpr h) (inv_le_one_of_one_le₀ h') (dil t x) y
    rw [inv_dil_dil h] at e
    rw [e, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]

lemma pair_dil_right (ht : 0 ≤ t) (x y : X) : pair x (dil t y) = t * pair x y := by
  rw [pair_comm, pair_dil_left ht, pair_comm]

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

lemma cadd_zero (x : X) : cadd x 0 = x := by
  rw [cadd_eq, chord_zero_right, coe_halfTime, dil_dil (by norm_num) (by norm_num)]
  norm_num; exact dil_one_eq x

lemma zero_cadd (x : X) : cadd 0 x = x := by rw [cadd_comm, cadd_zero]

lemma cadd_self (x : X) : cadd x x = dil 2 x := by rw [cadd, halfChord_self]

lemma dil_cadd (t : ℝ) (x y : X) : dil t (cadd x y) = cadd (dil t x) (dil t y) := by
  rw [cadd_eq, cadd_eq, dil_comm, dil_chord]

lemma continuous_cadd : Continuous (fun p : X × X => cadd p.1 p.2) :=
  continuous_dil_comp continuous_const continuous_halfChord

lemma tendsto_cadd {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → X} {a : X} {b : X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => cadd (f i) (g i)) l (𝓝 (cadd a b)) :=
  tendsto_op AR.cadd continuous_cadd hf hg

lemma continuous_cadd_comp {ι : Type*} [TopologicalSpace ι]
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

lemma dist_cadd_left (x y : X) : dist (cadd x y) x = size y := by
  apply (sq_eq_sq₀ dist_nonneg (size_nonneg y)).mp
  rw [dist_sq_eq, size_sq_cadd, pair_cadd_left]
  ring

lemma dist_cadd_right (x y : X) : dist (cadd x y) y = size x := by
  rw [cadd_comm, dist_cadd_left]

lemma size_cadd_le (x y : X) : size (cadd x y) ≤ size x + size y := by
  simpa [dist_cadd_right] using size_triangle (cadd x y) y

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

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

open MeasureTheory

universe u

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

def IsInd {X : Type*} [BTCone X] (x : X) : Prop :=
  0 ≤ x ∧ x ≤ anchor 1 ∧ size x ^ 2 = len x

structure IndicatorObj (X : Type*) [BTCone X] where
  val : X
  good : IsInd val

class RecognitionAPI : Prop where
  recognize (X : Type u) [BTCone X] :
    ∃ (_ : RankLat (IndicatorObj X)) (c : X → ℝ → IndicatorObj X),
      ReadsCuts c IndicatorObj.val

instance [RecognitionAPI.{u}] (X : Type u) [BTCone X] : RankLat (IndicatorObj X) :=
  (RecognitionAPI.recognize X).choose

abbrev recognized [RecognitionAPI.{u}] (X : Type u) [BTCone X] : Flags X :=
  (RecognitionAPI.recognize X).choose_spec.choose_spec.toFlags

end Conjectures.Bsd.ShaAvImpossibleV1.AR
end
end
end
