import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Revaluation

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- Transcendence.Schanuel.CAT.PointedLimit -/
noncomputable section FromTranscendenceSchanuelCATPointedLimit

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT

open Set Metric Real Filter
open scoped Topology

variable {ι : Type*} {U : Ultrafilter ι}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    {x y z : ∀ i, X i}

namespace UL

def Near (U : Ultrafilter ι) (x y : ∀ i, X i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in (U : Filter ι), dist (x i) (y i) ≤ C

theorem Near.refl (x : ∀ i, X i) : Near U x x :=
  ⟨0, Eventually.of_forall fun _ => (dist_self _).le⟩

theorem Near.symm : Near U x y → Near U y x := fun ⟨C, h⟩ =>
  ⟨C, h.mono fun _ h => (dist_comm ..).le.trans h⟩

theorem Near.trans : Near U x y → Near U y z → Near U x z :=
  fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b, (h.and h').mono fun i hi =>
    (dist_triangle _ (y i) _).trans (add_le_add hi.1 hi.2)⟩

theorem Near.of_le_tendsto {f : ι → ℝ} {a : ℝ} (hf : Tendsto f U (𝓝 a))
    (h : ∀ᶠ i in (U : Filter ι), dist (x i) (y i) ≤ f i) : Near U x y :=
  ⟨a + 1, (h.and (hf.eventually_lt_const (lt_add_one a))).mono fun _ hi =>
    hi.1.trans hi.2.le⟩

theorem Near.of_tendsto {a : ℝ}
    (h : Tendsto (fun i => dist (x i) (y i)) U (𝓝 a)) : Near U x y :=
  .of_le_tendsto h <| Eventually.of_forall fun _ => le_rfl

theorem Near.tendsto (h : Near U x y) :
    Tendsto (fun i => dist (x i) (y i)) U (𝓝 (limUnder (U : Filter ι)
      (fun i => dist (x i) (y i)))) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨a, _, ha⟩ := (isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds'
    (U.map fun i => dist (x i) (y i)) (hC.mono fun _ hi => ⟨dist_nonneg, hi⟩)
  exact tendsto_nhds_limUnder ⟨a, ha⟩

structure Pre (U : Ultrafilter ι) (o : ∀ i, X i) where
  val : ∀ i, X i
  bound : Near U val o

def preDist (x y : Pre U o) : ℝ :=
  limUnder (U : Filter ι) (fun i => dist (x.val i) (y.val i))

lemma tendsto_preDist (x y : Pre U o) :
    Tendsto (fun i => dist (x.val i) (y.val i)) (U : Filter ι) (𝓝 (preDist x y)) :=
  (x.bound.trans y.bound.symm).tendsto

instance : PseudoMetricSpace (Pre U o) where
  dist := preDist
  dist_self x :=
    tendsto_nhds_unique (tendsto_preDist x x) (by simp)
  dist_comm x y := by simp only [preDist, dist_comm]
  dist_triangle x y z := le_of_tendsto_of_tendsto (tendsto_preDist x z)
    ((tendsto_preDist x y).add (tendsto_preDist y z))
    (Eventually.of_forall fun i => dist_triangle (x.val i) (y.val i) (z.val i))

end UL

def UL (U : Ultrafilter ι) (o : ∀ i, X i) := SeparationQuotient (UL.Pre U o)

namespace UL

instance : MetricSpace (UL U o) := inferInstanceAs (MetricSpace (SeparationQuotient _))

def Near.pt (h : Near U x o) : UL U o := SeparationQuotient.mk (Pre.mk x h)

variable {a b : UL U o}

def Lim (x : ∀ i, X i) (a : UL U o) : Prop :=
  ∃ h : Near U x o, h.pt = a

theorem Near.lim_pt (h : Near U x o) : Lim x h.pt := ⟨h, rfl⟩

theorem Near.lim (h : Near U x o) : ∃ a : UL U o, Lim x a := ⟨_, h.lim_pt⟩

theorem Lim.bounded : Lim x a → Near U x o := fun ⟨h, _⟩ => h

theorem Lim.unique : Lim x a → Lim x b → a = b :=
  fun ⟨_, h⟩ ⟨_, h'⟩ => h.symm.trans h'

theorem Lim.dist : Lim x a → Lim y b → Tendsto (fun i => dist (x i) (y i)) U (𝓝 (dist a b)) := by
  rintro ⟨hx, rfl⟩ ⟨hy, rfl⟩
  exact tendsto_preDist (Pre.mk x hx) (Pre.mk y hy)

theorem exists_lim (a : UL U o) : ∃ x, Lim x a := by
  obtain ⟨z, hz⟩ := SeparationQuotient.surjective_mk a
  exact ⟨z.val, z.bound, hz⟩

def rep (a : UL U o) := (exists_lim a).choose

theorem lim_rep (a : UL U o) : Lim a.rep a := (exists_lim a).choose_spec

theorem Lim.eq_iff (hx : Lim x a) (hy : Lim y b) :
    a = b ↔ Tendsto (fun i => Dist.dist (x i) (y i)) U (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun h => h ▸ hx.dist hy, tendsto_nhds_unique (hx.dist hy)⟩

theorem Lim.congr_dist (hx : Lim x a)
    (h : Tendsto (fun i => Dist.dist (x i) (y i)) U (𝓝 0)) : Lim y a := by
  obtain ⟨c, hc⟩ := ((Near.of_tendsto h).symm.trans hx.bounded).lim
  rwa [(hx.eq_iff hc).mpr h]

theorem Lim.congr (hx : Lim x a)
    (h : ∀ᶠ i in (U : Filter ι), x i = y i) : Lim y a :=
  hx.congr_dist <| tendsto_const_nhds.congr' (h.mono fun _ hi => (dist_eq_zero.mpr hi).symm)

def base (U : Ultrafilter ι) (o : ∀ i, X i) : UL U o := (Near.refl _).pt

theorem lim_base : Lim o (base U o) := (Near.refl _).lim_pt

instance : Nonempty (UL U o) := ⟨base U o⟩

class Free (U : Ultrafilter ι) : Prop where
  exists_tendsto : ∃ n : ι → ℕ, Tendsto n U atTop

lemma diagonal [Free U] {P : ℕ → ι → Prop} (h : ∀ n, ∀ᶠ i in (U : Filter ι), P n i) :
    ∃ d : ι → ℕ, Tendsto d U atTop ∧ ∀ᶠ i in (U : Filter ι), P (d i) i := by
  classical
  obtain ⟨n, hn⟩ := Free.exists_tendsto (U := U)
  refine ⟨fun i => Nat.findGreatest (fun k => P k i) (n i), tendsto_atTop.2 fun j => ?_, ?_⟩
  · filter_upwards [hn.eventually (eventually_ge_atTop j), h j] with _ hi hp
    exact Nat.le_findGreatest hi hp
  · filter_upwards [h 0] with i hi
    exact Nat.findGreatest_spec (P := fun k => P k i) (Nat.zero_le (n i)) hi

lemma Free.of_nat {U : Ultrafilter ℕ} (h : (U : Filter ℕ) ≤ atTop) : Free U :=
  ⟨id, tendsto_id.mono_left h⟩

instance : Free (hyperfilter ℕ) := Free.of_nat Nat.hyperfilter_le_atTop

instance [Free U] : CompleteSpace (UL U o) := by
  let b (j : ℕ) : ℝ := 1 / (j + 1)
  apply Metric.complete_of_convergent_controlled_sequences b (fun j => by dsimp [b]; positivity)
  intro q hq
  obtain ⟨d, hd, hg⟩ := diagonal (U := U) (P := fun k i =>
    ∀ j ∈ Finset.Iic k, dist ((q j).rep i) ((q k).rep i) < b j) fun k =>
      (Finset.eventually_all _).mpr fun j hj =>
        ((q j).lim_rep.dist (q k).lim_rep).eventually_lt_const
          (hq j j k le_rfl (Finset.mem_Iic.mp hj))
  let x := fun i => (q (d i)).rep i
  have hx (j : ℕ) : ∀ᶠ i in (U : Filter ι), dist ((q j).rep i) (x i) ≤ b j := by
    filter_upwards [hg, hd.eventually (eventually_ge_atTop j)] with _ hg' hj
    exact (hg' _ (Finset.mem_Iic.mpr hj)).le
  obtain ⟨a, ha⟩ := ((show Near U _ x from ⟨_, hx 0⟩).symm.trans (q 0).lim_rep.bounded).lim
  exact ⟨a, tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ => dist_nonneg)
      (fun j => le_of_tendsto ((q j).lim_rep.dist ha) (hx j))
      tendsto_one_div_add_atTop_nhds_zero_nat⟩

end UL

end Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT

end
end
end FromTranscendenceSchanuelCATPointedLimit

/- Transcendence.Schanuel.CAT.LimitGeometry -/
noncomputable section FromTranscendenceSchanuelCATLimitGeometry

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT

open Set Metric Real Filter
open scoped Topology unitInterval

namespace UL

variable {ι : Type*} {U : Ultrafilter ι}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    {x y z : ∀ i, X i}

def limSet (s : ∀ i, Set (X i)) : Set (UL U o) :=
  {a | ∃ x, Lim x a ∧ ∀ᶠ i in (U : Filter ι), x i ∈ s i}

lemma ev_choice {Y : ι → Type*} [∀ i, Nonempty (Y i)] {P : ∀ i, Y i → Prop} {l : Filter ι}
    (h : ∀ᶠ i in l, ∃ y, P i y) : ∃ y : ∀ i, Y i, ∀ᶠ i in l, P i (y i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

theorem isClosed_limSet [Free U] (s : ∀ i, Set (X i)) :
    IsClosed (limSet (U := U) (o := o) s) := by
  apply isClosed_of_closure_subset
  intro a ha
  obtain ⟨d, hd, hg⟩ := diagonal (U := U)
    (P := fun n i => ∃ x ∈ s i, dist (a.rep i) x < 1 / (n + 1 : ℝ)) fun n => by
      obtain ⟨b, ⟨x, hx, hmem⟩, hab⟩ := Metric.mem_closure_iff.mp ha
        (1 / (n + 1 : ℝ)) (by positivity)
      filter_upwards [hmem, (a.lim_rep.dist hx).eventually_lt_const hab] with _ hx h
      exact ⟨_, hx, h⟩
  have (i : ι) : Nonempty (X i) := ⟨o i⟩
  obtain ⟨x, hx⟩ := ev_choice hg
  exact ⟨x, a.lim_rep.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hx.mono fun _ h => h.2.le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hd)), hx.mono fun _ h => h.1⟩

section

variable [∀ i, Space (X i)] {a b : UL U o}

lemma Near.chord (hx : Near U x o) (hy : Near U y o) (t : ι → I) :
    Near U (fun i => chord (x i) (y i) (t i)) o := by
  refine Near.trans ?_ hx
  obtain ⟨C, hC⟩ := hx.trans hy.symm
  exact ⟨C, hC.mono fun i h => (dist_chord_left _ _ (t i)).le.trans
    ((mul_le_of_le_one_left dist_nonneg (t i).2.2).trans h)⟩

instance : Space (UL U o) where
  segment a b t := by
    obtain ⟨x, hx⟩ := a.exists_lim
    obtain ⟨y, hy⟩ := b.exists_lim
    obtain ⟨c, hc⟩ := (hx.bounded.chord hy.bounded (fun _ => t)).lim
    refine ⟨c, fun d => ?_⟩
    have hd := d.lim_rep
    exact le_of_tendsto_of_tendsto' ((hd.dist hc).pow 2)
      ((((hd.dist hx).pow 2).const_mul _).add (((hd.dist hy).pow 2).const_mul _) |>.sub
        (((hx.dist hy).pow 2).const_mul _))
      (fun _ => cn ..)

lemma Lim.chord (hx : Lim x a) (hy : Lim y b)
    {s : ι → I} {t : I} (ht : Tendsto s U (𝓝 t)) :
    Lim (fun i => chord (x i) (y i) (s i)) (chord a b t) := by
  obtain ⟨c, hc⟩ := (hx.bounded.chord hy.bounded s).lim
  have h := (continuous_subtype_val.tendsto t).comp ht
  refine (eq_chord (a := a) (b := b) (t := t) (z := c) ?_ ?_) ▸ hc
  · exact le_of_tendsto_of_tendsto' (hc.dist hx) (h.mul (hx.dist hy))
      (fun _ => (dist_chord_left ..).le)
  · exact le_of_tendsto_of_tendsto' (hc.dist hy) ((h.const_sub 1).mul (hx.dist hy))
      (fun _ => (dist_chord_right ..).le)

theorem geoconvex_limSet {s : ∀ i, Set (X i)}
    (hs : ∀ᶠ i in (U : Filter ι), Geoconvex (s i)) :
    Geoconvex (limSet (U := U) (o := o) s) := by
  rintro a ⟨x, hx, hx'⟩ b ⟨y, hy, hy'⟩ t
  refine ⟨_, hx.chord hy tendsto_const_nhds, ?_⟩
  filter_upwards [hs, hx', hy'] with _ h hx hy
  exact h hx hy t

end

variable {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]

def LimC (f : ∀ i, K → X i) (g : K → UL U o) : Prop :=
  ∀ ⦃s : ι → K⦄ ⦃t⦄, Tendsto s U (𝓝 t) → Lim (fun i => f i (s i)) (g t)

variable {f f' : ∀ i, K → X i} {g g' : K → UL U o}

theorem Lim.limC_const {a : UL U o} (hx : Lim x a) :
    LimC (fun i (_ : K) => x i) (fun _ => a) := fun _ _ _ => hx

theorem LimC.point (h : LimC f g) (t : K) : Lim (fun i => f i t) (g t) :=
  h tendsto_const_nhds

theorem LimC.comp (h : LimC f g) {r : L → K} (hr : Continuous r) :
    LimC (fun i => f i ∘ r) (g ∘ r) :=
  fun _ t ht => h ((hr.tendsto t).comp ht)

theorem LimC.continuous [FirstCountableTopology K] [Free U]
    (h : LimC f g) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun t =>
    Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra! hn
  obtain ⟨s, hs, hbad⟩ := exists_seq_forall_of_frequently hn
  obtain ⟨d, hd, hg⟩ := diagonal (U := U)
    (P := fun n i => ε / 2 < dist (f i (s n)) (f i t)) fun n =>
      ((h.point (s n)).dist (h.point t)).eventually_const_lt
        ((half_lt_self hε).trans_le (hbad n))
  have hh := (h (hs.comp hd)).eq_iff (h.point t) |>.mp rfl
  exact (half_pos hε).not_ge (ge_of_tendsto hh (hg.mono fun _ hi => hi.le))

variable [CompactSpace K]

lemma compact_test {P : ι → K → Prop}
    (h : ∀ (s : ι → K) t, Tendsto s U (𝓝 t) → ∀ᶠ i in (U : Filter ι), P i (s i)) :
    ∀ᶠ i in (U : Filter ι), ∀ t, P i t := by
  by_contra! hn
  have : Nonempty K := ⟨hn.exists.choose_spec.choose⟩
  obtain ⟨s, hs⟩ := ev_choice hn
  obtain ⟨i, h₁, h₂⟩ := (hs.and (h s _ (U.map s).le_nhds_lim)).exists
  exact h₁ h₂

theorem LimC.eventually_lt (h : LimC f g) (h' : LimC f' g') {r : ℝ}
    (hr : ∀ t, dist (g t) (g' t) < r) :
    ∀ᶠ i in (U : Filter ι), ∀ t, dist (f i t) (f' i t) < r :=
  compact_test fun _ t ht => ((h ht).dist (h' ht)).eventually_lt_const (hr t)

theorem LimC.tendstoUniformly_dist (h : LimC f g) (h' : LimC f' g')
    (hg : Continuous g) (hg' : Continuous g') :
    TendstoUniformly (fun i t => dist (f i t) (f' i t)) (fun t => dist (g t) (g' t)) U :=
  Metric.tendstoUniformly_iff.mpr fun ε hε => compact_test fun _ t ht =>
    ((((hg.tendsto t).comp ht).dist ((hg'.tendsto t).comp ht)).dist ((h ht).dist (h' ht)))
      |>.eventually_lt_const (by simpa)

variable [Free U]

theorem isClosed_liftable (s : ∀ i, Set C(K, X i)) :
    IsClosed {a : C(K, UL U o) | ∃ x : ∀ i, C(K, X i),
      LimC (fun i => x i) a ∧ ∀ᶠ i in (U : Filter ι), x i ∈ s i} := by
  apply isClosed_of_closure_subset
  intro a ha
  obtain ⟨b, hb, hlim⟩ := mem_closure_iff_seq_limit.mp ha
  simp only [mem_ofPred_eq] at hb
  choose x hL hS using hb
  obtain ⟨d, hd, hg⟩ := diagonal (U := U)
    (P := fun n i => x n i ∈ s i ∧ ∀ j ∈ Finset.Iic n,
      ∀ t, dist (x j i t) (x n i t) < dist (b j) (b n) + 1 / (n + 1 : ℝ))
    fun n => (hS n).and ((Finset.eventually_all _).mpr fun j _ =>
      (hL j).eventually_lt (hL n) fun t =>
        (ContinuousMap.dist_apply_le_dist t).trans_lt
          (lt_add_of_pos_right _ (by positivity)))
  refine ⟨fun i => x (d i) i, ?_, hg.mono fun _ h => h.1⟩
  intro r t ht
  apply (a t).lim_rep.congr_dist
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)).exists
  have hj' : dist (a t) (b j t) < ε / 2 := by
    rw [dist_comm]
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt hj
  have hj'' : ∀ᶠ i in (U : Filter ι),
      dist (b j) (b (d i)) + 1 / (d i + 1 : ℝ) < ε / 2 :=
    (tendsto_const_nhds.dist (hlim.comp hd) |>.add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hd)).eventually_lt_const
      (show dist (b j) a + 0 < ε / 2 by simpa)
  filter_upwards [hg, hd.eventually (eventually_ge_atTop j), hj'',
    ((a t).lim_rep.dist (hL j ht)).eventually_lt_const hj'] with i hi hji hj'' hj'
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg]
  exact (dist_triangle _ (x j i (r i)) _).trans_lt
    ((add_lt_add hj' ((hi.2 j (Finset.mem_Iic.mpr hji) _).trans hj'')).trans_eq (add_halves ε))

end UL
end Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT

end
end
end FromTranscendenceSchanuelCATLimitGeometry

/- HW.AR.Ultra -/
noncomputable section FromHWARUltra

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter
open scoped Topology

open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT

abbrev Ultra {ι : Type*} (U : Ultrafilter ι) (X : ι → Type*)
    [∀ i, MetricSpace (X i)] [∀ i, Zero (X i)] :=
  UL U (0 : ∀ i, X i)

class RateBound {ι : Type*} (U : Ultrafilter ι) (X : ι → Type*) [∀ i, Shift (X i)] : Prop where
  lim : ∃ r, Tendsto (fun i => rate (X i)) U (𝓝 r)

instance {ι : Type*} (U : Ultrafilter ι) (X : Type*) [Shift X] :
    RateBound U (fun _ => X) :=
  ⟨⟨_, tendsto_const_nhds⟩⟩

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.UL

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology

variable {ι : Type*} {U : Ultrafilter ι}
  {X Y Z : ι → Type*}
  {x y : ∀ i, X i}
  {o : ∀ i, X i} {p : ∀ i, Y i} {q : ∀ i, Z i}

section
variable [∀ i, MetricSpace (X i)]

instance : Zero (UL U o) := ⟨base U o⟩

lemma lim_zero : Lim o (0 : UL U o) := lim_base

lemma Lim.eq {a b : UL U o} (hx : Lim x a) (hy : Lim y b)
    (h : ∀ i, x i = y i) : a = b :=
  (hx.congr (.of_forall h)).unique hy

lemma Lim.dist_zero {a : UL U o} (hx : Lim x a) :
    Tendsto (fun i => Dist.dist (x i) (o i)) U (𝓝 (size a)) := hx.dist lim_zero

def point (U : Ultrafilter ι) (o : ∀ i, X i) (x : ∀ i, X i) : UL U o := by
  classical
  exact if h : Near U x o then h.pt else 0

lemma Near.lim_point (hx : Near U x o) :
    Lim x (point U o x) := by
  unfold point
  rw [dite_eq_left hx]
  exact hx.lim_pt

lemma Lim.point_eq {a : UL U o} (hx : Lim x a) :
    point U o x = a :=
  hx.bounded.lim_point.unique hx

lemma Near.of_le_lim {a : UL U o} (hx : Lim x a)
    {f : ι → ℝ} {r} (hf : Tendsto f U (𝓝 r))
    (hle : ∀ᶠ i in (U : Filter ι), Dist.dist (y i) (x i) ≤ f i) : Near U y o :=
  (Near.of_le_tendsto hf hle).trans hx.bounded

lemma Lim.dist_tendsto_zero {a : UL U o} (hx : Lim x a) (hy : Lim y a) :
    Tendsto (fun i => Dist.dist (x i) (y i)) U (𝓝 0) :=
  (hx.eq_iff hy).mp rfl

lemma Lim.congr_le {a : UL U o} (hx : Lim x a) {f : ι → ℝ}
    (hf : Tendsto f U (𝓝 0)) (hle : ∀ᶠ i in (U : Filter ι), Dist.dist (x i) (y i) ≤ f i) :
    Lim y a :=
  hx.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) hle hf)

lemma Near.congr_le (hx : Near U x o) {f : ι → ℝ} {r}
    (hf : Tendsto f U (𝓝 r)) (hle : ∀ᶠ i in (U : Filter ι), Dist.dist (x i) (y i) ≤ f i) :
    Near U y o :=
  (Near.of_le_tendsto hf hle).symm.trans hx

section
variable [∀ i, Zero (X i)]

lemma Lim.size {a : Ultra U X} (hx : Lim x a) :
    Tendsto (fun i => size (x i)) U (𝓝 (size a)) := hx.dist_zero

lemma Lim.pair {a b : Ultra U X} (hx : Lim x a) (hy : Lim y b) :
    Tendsto (fun i => pair (x i) (y i)) U (𝓝 (pair a b)) :=
  (((hx.size.pow 2).add (hy.size.pow 2)).sub ((hx.dist hy).pow 2)).div_const _

end

variable [∀ i, MetricSpace (Y i)] [∀ i, MetricSpace (Z i)]

def map (p : ∀ i, Y i) (f : ∀ i, X i → Y i) (a : UL U o) : UL U p :=
  point U p (fun i => f i (a.rep i))

def map₂ (q : ∀ i, Z i) (f : ∀ i, X i → Y i → Z i) (a : UL U o) (b : UL U p) : UL U q :=
  point U q (fun i => f i (a.rep i) (b.rep i))

lemma Lim.map {a : UL U o} (hx : Lim x a)
    (f : ∀ i, X i → Y i)
    (h₀ : Near U (fun i => f i (o i)) p)
    {L : ℝ} (h : ∀ᶠ i in (U : Filter ι), ∀ x y, Dist.dist (f i x) (f i y) ≤ L * Dist.dist x y) :
    Lim (fun i => f i (x i)) (UL.map p f a) := by
  have hb : Near U (fun i => f i (a.rep i)) p :=
    h₀.congr_le ((lim_zero.dist a.lim_rep).const_mul L) (h.mono fun _ hi => hi ..)
  apply hb.lim_point.congr_le (mul_zero L ▸ (a.lim_rep.dist_tendsto_zero hx).const_mul L)
  exact h.mono fun _ hi => hi ..

lemma Lim.map_one {a : UL U o} (hx : Lim x a)
    (f : ∀ i, X i → Y i)
    (h₀ : Near U (fun i => f i (o i)) p)
    (h : ∀ᶠ i in (U : Filter ι), ∀ x y, Dist.dist (f i x) (f i y) ≤ Dist.dist x y) :
    Lim (fun i => f i (x i)) (UL.map p f a) :=
  hx.map f h₀ (L := 1) (by simpa only [one_mul] using h)

lemma Lim.map₂ {a : UL U o} {b : UL U p} {z : ∀ i, Y i}
    (hx : Lim x a) (hz : Lim z b)
    (f : ∀ i, X i → Y i → Z i)
    (h₀ : Near U (fun i => f i (o i) (p i)) q)
    (h : ∀ᶠ i in (U : Filter ι), ∀ x y z w,
      Dist.dist (f i x y) (f i z w) ≤ Dist.dist x z + Dist.dist y w) :
    Lim (fun i => f i (x i) (z i)) (map₂ q f a b) := by
  have hb : Near U (fun i => f i (a.rep i) (b.rep i)) q :=
    h₀.congr_le ((lim_zero.dist a.lim_rep).add (lim_zero.dist b.lim_rep))
      (h.mono fun _ hi => hi ..)
  apply hb.lim_point.congr_le (zero_add (0 : ℝ) ▸ (a.lim_rep.dist_tendsto_zero hx).add
    (b.lim_rep.dist_tendsto_zero hz))
  exact h.mono fun _ hi => hi ..

end

instance [∀ i, Cat (X i)] [Free U] : Cat (UL U o) where
  comparison := inferInstance
  complete := inferInstance

lemma unique_real {f g : ι → ℝ} {a b}
    (hf : Tendsto f U (𝓝 a)) (hg : Tendsto g U (𝓝 b))
    (h : ∀ i, f i = g i) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (.of_forall h)

section
variable [∀ i, Cone (X i)] {a : Ultra U X}

instance : Dil (Ultra U X) where
  dil t := map _ (fun _ => dil t)

lemma Lim.dilConst (hx : Lim x a) (t : ℝ) :
    Lim (fun i => dil t (x i)) (dil t a) :=
  hx.map _ (by simpa using! Near.refl (0 : ∀ i, X i) (U := U))
    (.of_forall fun _ _ _ => (dist_dil_all ..).le)

lemma Lim.dil (hx : Lim x a) {s : ι → ℝ} {t}
    (hs : Tendsto s U (𝓝 t)) :
    Lim (fun i => dil (s i) (x i)) (dil t a) := by
  apply (hx.dilConst t).congr_dist
  simp_rw [dist_dil_self_all]
  simpa using ((hs.max (tendsto_const_nhds (x := 0))).const_sub (max t 0)).abs.mul hx.size

instance [Free U] : Cone (Ultra U X) where
  dil_nonpos ht a := (a.lim_rep.dilConst _).eq lim_zero fun _ => dil_nonpos ht _
  dil_one a := (a.lim_rep.dilConst _).eq a.lim_rep fun _ => dil_one _
  dil_mul ht hs a := (a.lim_rep.dilConst _).eq ((a.lim_rep.dilConst _).dilConst _)
    fun _ => dil_mul ht hs _

  dist_dil ht a b := unique_real ((a.lim_rep.dilConst _).dist (b.lim_rep.dilConst _))
    ((a.lim_rep.dist b.lim_rep).const_mul _) fun _ => dist_dil ht ..
  dist_dil_self ht hs a := unique_real ((a.lim_rep.dilConst _).dist (a.lim_rep.dilConst _))
    (a.lim_rep.size.const_mul _) fun _ => dist_dil_self ht hs ..

lemma Lim.cadd [Free U] {b : Ultra U X} (hx : Lim x a) (hy : Lim y b) :
    Lim (fun i => cadd (x i) (y i)) (cadd a b) :=
  (hx.chord hy (tendsto_const_nhds (x := halfTime))).dilConst _

end

section
variable [∀ i, Axial (X i)] [RateBound U X] {a : UL U o}

instance : Shift (UL U o) where
  shift x t := map _ (fun _ x => shift x t) x
  rate := limUnder (U : Filter ι) (fun i => rate (X i))

lemma tendsto_rate :
    Tendsto (fun i => rate (X i)) U (𝓝 (rate (UL U o))) :=
  tendsto_nhds_limUnder RateBound.lim

lemma Lim.shiftConst (hx : Lim x a) (t : ℝ) :
    Lim (fun i => shift (x i) t) (shift a t) :=
  hx.map_one _ (Near.of_le_tendsto ((tendsto_rate (o := o)).sqrt.mul_const |t|)
    (.of_forall fun _ => (dist_to_shift ..).le)) (.of_forall fun _ _ _ => (dist_shift ..).le)

lemma Lim.shift (hx : Lim x a) {s : ι → ℝ} {t}
    (hs : Tendsto s U (𝓝 t)) :
    Lim (fun i => shift (x i) (s i)) (shift a t) := by
  apply (hx.shiftConst t).congr_dist
  simp_rw [dist_shift_self]
  simpa using (tendsto_rate (o := o)).sqrt.mul (hs.const_sub t).abs

instance : Len (UL U o) where
  len a := (dist (shift a 1) 0 ^ 2 - dist a 0 ^ 2 - rate (UL U o)) / 2

lemma Lim.len_sub (hx : Lim x a) :
    Tendsto (fun i => len (x i) - len (o i)) U (𝓝 (len a)) := by
  refine (((((hx.shiftConst 1).dist lim_zero).pow 2).sub
    ((hx.dist lim_zero).pow 2)).sub tendsto_rate).div_const 2 |>.congr (fun i => ?_)
  rw [dist_sq_shift]
  ring

lemma Lim.len_diff {b : UL U o} (hx : Lim x a) (hy : Lim y b) :
    Tendsto (fun i => len (x i) - len (y i)) U (𝓝 (len a - len b)) := by
  simpa only [sub_sub_sub_cancel_right] using hx.len_sub.sub hy.len_sub

lemma Lim.len {a : Ultra U X} (hx : Lim x a) :
    Tendsto (fun i => len (x i)) U (𝓝 (len a)) := by
  simpa only [Pi.zero_apply, len_zero, sub_zero] using hx.len_sub

instance : Axis (UL U o) where
  rate_nonneg := ge_of_tendsto' tendsto_rate fun _ => rate_nonneg
  shift_zero a := (a.lim_rep.shiftConst _).eq a.lim_rep fun _ => shift_zero _
  shift_shift a _ _ := ((a.lim_rep.shiftConst _).shiftConst _).eq
    (a.lim_rep.shiftConst _) fun _ => shift_shift ..
  len_zero := unique_real lim_zero.len_sub tendsto_const_nhds fun _ => sub_self _
  len_shift a s := unique_real (a.lim_rep.shiftConst s).len_sub
    (a.lim_rep.len_sub.add (tendsto_rate.mul_const _)) fun _ => by rw [len_shift]; ring

instance [Free U] : Axial (UL U o) where
  dist_sq_shift a b _ := unique_real (((a.lim_rep.shiftConst _).dist b.lim_rep).pow 2)
    ((((a.lim_rep.dist b.lim_rep).pow 2).add
      ((a.lim_rep.len_diff b.lim_rep).const_mul _)).add (tendsto_rate.mul_const _))
    fun _ => dist_sq_shift ..

lemma lim_anchor {s : ι → ℝ} {t} (hs : Tendsto s U (𝓝 t)) :
    Lim (fun i => anchor (s i)) (anchor t : Ultra U X) :=
  lim_zero.shift hs

lemma rate_eq {r : ℝ} (hr : ∀ i, rate (X i) = r) :
    rate (UL U o) = r :=
  unique_real tendsto_rate tendsto_const_nhds hr

end

instance [∀ i, AxialCone (X i)] [Free U] [RateBound U X] :
    AxialCone (Ultra U X) where

section
variable [∀ i, WBT (X i)] {a b : UL U o}

instance : Max (UL U o) := ⟨map₂ _ (fun _ x y => x ⊔ y)⟩

lemma Lim.sup (hx : Lim x a) (hy : Lim y b) :
    Lim (fun i => x i ⊔ y i) (a ⊔ b) :=
  hx.map₂ hy _ (by simpa using Near.refl (U := U) o)
    (.of_forall fun _ _ _ _ _ => dist_sup_le ..)

instance : Min (UL U o) := ⟨map₂ _ (fun _ x y => x ⊓ y)⟩

lemma Lim.inf (hx : Lim x a) (hy : Lim y b) :
    Lim (fun i => x i ⊓ y i) (a ⊓ b) :=
  hx.map₂ hy _ (by simpa using Near.refl (U := U) o)
    (.of_forall fun _ _ _ _ _ => dist_inf_le ..)

instance : Lattice (UL U o) := Lattice.mk'
  (fun a b => (a.lim_rep.sup b.lim_rep).eq (b.lim_rep.sup a.lim_rep)
    fun _ => sup_comm ..)
  (fun a b c => ((a.lim_rep.sup b.lim_rep).sup c.lim_rep).eq
    (a.lim_rep.sup (b.lim_rep.sup c.lim_rep)) fun _ => sup_assoc ..)
  (fun a b => (a.lim_rep.inf b.lim_rep).eq (b.lim_rep.inf a.lim_rep)
    fun _ => inf_comm ..)
  (fun a b c => ((a.lim_rep.inf b.lim_rep).inf c.lim_rep).eq
    (a.lim_rep.inf (b.lim_rep.inf c.lim_rep)) fun _ => inf_assoc ..)
  (fun a b => (a.lim_rep.sup (a.lim_rep.inf b.lim_rep)).eq a.lim_rep fun _ => by simp)
  (fun a b => (a.lim_rep.inf (a.lim_rep.sup b.lim_rep)).eq a.lim_rep fun _ => by simp)

lemma Lim.le (hx : Lim x a) (hy : Lim y b)
    (h : ∀ᶠ i in (U : Filter ι), x i ≤ y i) : a ≤ b :=
  inf_eq_left.mp (((hx.inf hy).congr (h.mono fun _ hi => inf_eq_left.mpr hi)).unique hx)

lemma Lim.le' (hx : Lim x a) (hy : Lim y b) (h : ∀ i, x i ≤ y i) : a ≤ b :=
  hx.le hy (.of_forall h)

lemma exists_lim_le (h : a ≤ b) :
    ∃ x y, Lim x a ∧ Lim y b ∧ ∀ i, x i ≤ y i :=
  ⟨_, _, inf_eq_left.mpr h ▸ a.lim_rep.inf b.lim_rep, b.lim_rep, fun _ => inf_le_right⟩

variable [RateBound U X]

instance : ShiftLat (UL U o) where
  len_mono _ _ h := by
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_lim_le h
    exact le_of_tendsto_of_tendsto' hx.len_sub hy.len_sub fun i =>
      sub_le_sub (len_mono (hxy i)) le_rfl
  len_val a b := by
    apply unique_real ((a.lim_rep.inf b.lim_rep).len_sub.add
      (a.lim_rep.sup b.lim_rep).len_sub) (a.lim_rep.len_sub.add b.lim_rep.len_sub)
    intro i
    linarith [len_val (a.rep i) (b.rep i)]
  shift_mono t _ _ h := by
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_lim_le h
    exact (hx.shiftConst t).le' (hy.shiftConst t) fun i => shift_mono _ (hxy i)
  monotone_shift a _ _ h := (a.lim_rep.shiftConst _).le' (a.lim_rep.shiftConst _)
    fun _ => monotone_shift _ h

instance [Free U] : WBT (UL U o) where
  dist_sq_sort a b c d := le_of_tendsto_of_tendsto'
    ((((a.lim_rep.inf b.lim_rep).dist (c.lim_rep.inf d.lim_rep)).pow 2).add
      (((a.lim_rep.sup b.lim_rep).dist (c.lim_rep.sup d.lim_rep)).pow 2))
    (((a.lim_rep.dist c.lim_rep).pow 2).add ((b.lim_rep.dist d.lim_rep).pow 2))
    fun _ => dist_sq_sort ..

lemma Lim.gap (hx : Lim x a) (hy : Lim y b) :
    Tendsto (fun i => gap (x i) (y i)) U (𝓝 (gap a b)) :=
  hx.len_diff (hx.inf hy)

lemma Lim.d1 (hx : Lim x a) (hy : Lim y b) :
    Tendsto (fun i => d1 (x i) (y i)) U (𝓝 (d1 a b)) :=
  (hx.gap hy).add (hy.gap hx)

lemma Lim.call (hx : Lim x a) (hy : Lim y b)
    {s : ι → ℝ} {t} (hs : Tendsto s U (𝓝 t)) :
    Tendsto (fun i => call (x i) (y i) (s i)) U (𝓝 (call a b t)) :=
  hy.gap (hx.shift hs)

lemma Lim.clip {a : Ultra U X} (hx : Lim x a)
    {s r : ι → ℝ} {t u} (hs : Tendsto s U (𝓝 t)) (hr : Tendsto r U (𝓝 u)) :
    Lim (fun i => clip (x i) (s i) (r i)) (clip a t u) :=
  (hx.inf (lim_anchor hr)).sup (lim_anchor hs)

end

instance [∀ i, WBTCone (X i)] [RateBound U X] [Free U] :
    WBTCone (Ultra U X) where
  dil_mono t _ _ h := by
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_lim_le h
    exact (hx.dilConst t).le' (hy.dilConst t) fun i => dil_mono _ (hxy i)

end Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.UL

end
end
end FromHWARUltra
