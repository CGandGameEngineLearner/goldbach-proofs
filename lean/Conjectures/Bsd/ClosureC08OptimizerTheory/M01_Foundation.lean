import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e

/-!
Auto-ported bundle `M01_Foundation` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.ClosedInf --- -/
namespace Conjectures.Bsd.C08Opt
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Filter Topology Set

lemma of_isClosed_inf_of_isGLB {L : Type*} [SemilatticeInf L] [TopologicalSpace L]
    [InfConvergenceClass L] {P : L → Prop} (hc : IsClosed {x | P x})
    (hi : ∀ ⦃x y⦄, P x → P y → P (x ⊓ y))
    {s : Set L} (hs : s.Nonempty) (hp : ∀ x ∈ s, P x)
    {a : L} (ha : IsGLB s a) : P a := by
  let t := {x | P x ∧ a ≤ x}
  have hst : s ⊆ t := fun x hx => ⟨hp x hx, ha.1 hx⟩
  have ht : IsGLB t a := ⟨fun _ hx => hx.2, fun _ h => ha.2 (fun _ hx => h (hst hx))⟩
  have : Nonempty t := (hs.mono hst).to_subtype
  have : IsCodirectedOrder t :=
    ⟨fun x y => ⟨⟨x.val ⊓ y.val, hi x.2.1 y.2.1, le_inf x.2.2 y.2.2⟩, inf_le_left, inf_le_right⟩⟩
  exact hc.mem_of_tendsto (InfConvergenceClass.tendsto_coe_atBot_isGLB _ _ ht)
    (Eventually.of_forall fun x => x.2.1)

lemma of_isClosed_sup_of_isLUB {L : Type*} [SemilatticeSup L] [TopologicalSpace L]
    [SupConvergenceClass L] {P : L → Prop} (hc : IsClosed {x | P x})
    (hi : ∀ ⦃x y⦄, P x → P y → P (x ⊔ y))
    {s : Set L} (hs : s.Nonempty) (hp : ∀ x ∈ s, P x)
    {a : L} (ha : IsLUB s a) : P a :=
  of_isClosed_inf_of_isGLB (L := Lᵒᵈ) hc hi hs hp ha

variable {L : Type*} [ConditionallyCompleteLattice L] [TopologicalSpace L]
variable {ι : Sort*} [Nonempty ι] {f : ι → L} {P : L → Prop}

lemma closed_ciInf [InfConvergenceClass L] (hc : IsClosed {x | P x})
    (hi : ∀ ⦃x y⦄, P x → P y → P (x ⊓ y))
    (hb : BddBelow (range f)) (hp : ∀ i, P (f i)) :
    P (⨅ i, f i) :=
  of_isClosed_inf_of_isGLB hc hi (range_nonempty f) (forall_mem_range.mpr hp) (isGLB_ciInf hb)

lemma closed_ciSup [SupConvergenceClass L] (hc : IsClosed {x | P x})
    (hi : ∀ ⦃x y⦄, P x → P y → P (x ⊔ y))
    (hb : BddAbove (range f)) (hp : ∀ i, P (f i)) :
    P (⨆ i, f i) :=
  of_isClosed_sup_of_isLUB hc hi (range_nonempty f) (forall_mem_range.mpr hp) (isLUB_ciSup hb)

end Conjectures.Bsd.C08Opt

/-! --- SOURCE: OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit --- -/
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

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl --- -/
open Filter Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT
open scoped Topology

namespace Conjectures.Bsd.C08Opt
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08

variable {ι κ : Type*}

 
abbrev FreeUl (U : Ultrafilter ι) := UL.Free U

namespace FreeUl

export UL (diagonal)
export UL.Free (of_nat exists_tendsto)

 
theorem of_tendsto {U : Ultrafilter ι} {V : Ultrafilter κ} [FreeUl U] {f : κ → ι}
    (h : Tendsto f V U) : FreeUl V := by
  obtain ⟨g, hg⟩ := UL.Free.exists_tendsto (U := U)
  exact ⟨g ∘ f, hg.comp h⟩

 
instance map {U : Ultrafilter ι} [FreeUl U] (e : ι ≃ κ) : FreeUl (U.map e) := by
  apply of_tendsto (U := U) (f := e.symm)
  rw [Tendsto, Ultrafilter.coe_map, map_map]
  simp

 
theorem le_atTop (U : Ultrafilter ℕ) [FreeUl U] : (U : Filter ℕ) ≤ atTop := by
  obtain ⟨f, hf⟩ := UL.Free.exists_tendsto (U := U)
  apply tendsto_id'.mp
  apply tendsto_atTop.2
  intro n
  let m := (Finset.range n).sup f
  filter_upwards [hf.eventually (eventually_gt_atTop m)] with i hi
  exact le_of_not_gt fun h => hi.not_ge (Finset.le_sup (f := f) (Finset.mem_range.mpr h))

end FreeUl

 
def fubiniUl (U : Ultrafilter ι) (V : ι → Ultrafilter κ) : Ultrafilter (ι × κ) :=
  U.bind fun i => (V i).map (Prod.mk i)

namespace fubiniUl

variable {U : Ultrafilter ι} {V : ι → Ultrafilter κ}

lemma eventually {P : ι × κ → Prop} :
    (∀ᶠ ij in (fubiniUl U V : Filter _), P ij) ↔
      ∀ᶠ i in (U : Filter _), ∀ᶠ j in (V i : Filter _), P (i,j) := Iff.rfl

lemma tendsto_fst : Tendsto (@Prod.fst ι κ) (fubiniUl U V) U := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [eventually]
  filter_upwards [hs] with i hi
  exact Eventually.of_forall fun _ => hi

instance [FreeUl U] : UL.Free (fubiniUl U V) := FreeUl.of_tendsto tendsto_fst

 
theorem tendsto {X : Type*} [TopologicalSpace X] {f : ι × κ → X} {g : ι → X} {x : X}
    (h : ∀ᶠ i in (U : Filter _), Tendsto (fun j => f (i,j)) (V i) (𝓝 (g i)))
    (hg : Tendsto g U (𝓝 x)) :
    Tendsto f (fubiniUl U V) (𝓝 x) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [eventually]
  filter_upwards [hg.eventually (eventually_eventually_nhds.2 hs), h] with i hi hf
  exact hf.eventually hi

end fubiniUl
end Conjectures.Bsd.C08Opt

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankCone --- -/
namespace Conjectures.Bsd.C08Opt
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology

variable {ι : Type*}

 
structure RankCone (l : Filter ι)
    (L : ι → Type*) [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)]
    (M : Type*) [RankLat M]
    (r : ι → ℝ := fun _ => 1) where
  lim : (∀ i, L i) → M
  nonneg : ∀ᶠ i in l, 0 ≤ r i
  tendsto_len (x) : Tendsto (fun i => r i * len (x i)) l (𝓝 (len (lim x)))
  lim_bot : lim (fun _ => ⊥) = ⊥
  lim_top : lim (fun _ => ⊤) = ⊤
  lim_inf (x y) : lim (fun i => x i ⊓ y i) = lim x ⊓ lim y
  lim_sup (x y) : lim (fun i => x i ⊔ y i) = lim x ⊔ lim y

end Conjectures.Bsd.C08Opt

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C04.Lift.ValCone --- -/
namespace Conjectures.Bsd.C08Opt
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology

variable {ι : Type*}
variable {L : ι → Type*} {M : Type*}

section
variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)]
variable [ValLat M] [OrderBot M]

 
structure ValCone (l : Filter ι) (s : ∀ i, L i) (t : M)
    (R : (∀ i, L i) → M → Prop) (r : ι → ℝ := fun _ => 1) : Prop where
  bot : R ⊥ ⊥
  top : R s t
  src {xs x} : R xs x → ∀ᶠ i in l, xs i ≤ s i
  tgt {xs x} : R xs x → x ≤ t
  sup {xs x ys y} : R xs x → R ys y → R (xs ⊔ ys) (x ⊔ y)
  inf {xs x ys y} : R xs x → R ys y → R (xs ⊓ ys) (x ⊓ y)
  exists_rep {xs} : (∀ᶠ i in l, xs i ≤ s i) → ∃ x, R xs x
  nonneg : ∀ᶠ i in l, 0 ≤ r i
  tendsto_len {xs x} : R xs x → Tendsto (fun i => r i * len (xs i)) l (𝓝 (len x))

end

namespace RankCone
variable [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)] [RankLat M]
variable {l : Filter ι} {r : ι → ℝ}
variable (c : RankCone l L M r)

 
def Rep (xs : ∀ i, L i) (x : M) : Prop := c.lim xs = x

theorem valCone : ValCone l ⊤ ⊤ c.Rep r where
  bot := c.lim_bot
  top := c.lim_top
  src _ := .of_forall fun _ => le_top
  tgt _ := le_top
  sup := by rintro xs _ ys _ rfl rfl; exact c.lim_sup xs ys
  inf := by rintro xs _ ys _ rfl rfl; exact c.lim_inf xs ys
  exists_rep _ := ⟨_, rfl⟩
  nonneg := c.nonneg
  tendsto_len := by rintro xs _ rfl; exact c.tendsto_len xs

end RankCone

end Conjectures.Bsd.C08Opt

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C04.Lift.ValConeAPI --- -/
namespace Conjectures.Bsd.C08Opt
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology

variable {ι : Type*} {U : Ultrafilter ι}
variable {L : ι → Type*} {M : Type*}
variable {R : (∀ i, L i) → M → Prop}

section Metric
variable [FreeUl U] [PseudoMetricSpace M]
variable {good : ∀ i, L i → Prop}
variable (hsrc : ∀ ⦃xs x⦄, R xs x → ∀ᶠ i in U, good i (xs i))
variable (hex : ∀ ⦃xs⦄, (∀ᶠ i in U, good i (xs i)) → ∃ x, R xs x)
variable {d : ∀ i, L i → L i → ℝ}
variable (hdist : ∀ ⦃xs x ys y⦄, R xs x → R ys y →
    Tendsto (fun i => d i (xs i) (ys i)) U (𝓝 (dist x y)))
include hsrc hex hdist

 
lemma cauchy_rep_diagonal {x : ℕ → M} {xs : ℕ → ∀ i, L i} {P : ℕ → ι → Prop}
    (hx : CauchySeq x) (hxs : ∀ n, R (xs n) (x n)) (hP : ∀ n, ∀ᶠ i in U, P n i) :
    ∃ (k : ι → ℕ), Tendsto k U atTop ∧ (∀ᶠ i in U, P (k i) i) ∧
      ∃ y, R (fun i => xs (k i) i) y ∧ Tendsto x atTop (𝓝 y) := by
  obtain ⟨ε, -, hε, hε'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨k, hk, h⟩ := FreeUl.diagonal (U := U) (P := fun n i =>
    P n i ∧ good i (xs n i) ∧ ∀ j ∈ Finset.Iic n,
      d i (xs j i) (xs n i) < dist (x j) (x n) + ε n) fun n =>
        (hP n).and <| (hsrc (hxs n)).and <| (Finset.eventually_all _).mpr fun j _ =>
          (hdist (hxs j) (hxs n)).eventually_lt_const (lt_add_of_pos_right _ (hε n))
  obtain ⟨y, hy⟩ := hex (xs := fun i => xs (k i) i) (h.mono fun i hi => hi.2.1)
  refine ⟨k, hk, h.mono (fun _ hi => hi.1), y, hy, Metric.tendsto_nhds.mpr fun e he => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx (e / 2) (half_pos he)
  filter_upwards [eventually_ge_atTop N] with j hj
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  rw [← sub_zero (dist ..)]
  refine le_of_tendsto ((hdist (hxs j) hy).sub (hε'.comp hk)) ?_
  filter_upwards [hk.eventually (eventually_ge_atTop j), h] with i hi h'
  exact (sub_le_iff_le_add.mpr (h'.2.2 j (Finset.mem_Iic.mpr hi)).le).trans
    (hN _ hj _ (hj.trans hi)).le

lemma isComplete_represented : IsComplete {x | ∃ xs, R xs x} := by
  rw [← completeSpace_coe_iff_isComplete]
  apply Metric.complete_of_cauchySeq_tendsto
  intro x hx
  have hx' : CauchySeq (fun n => (x n).val) := Metric.cauchySeq_iff.mpr
    ((Metric.cauchySeq_iff (u := x)).mp hx)
  choose xs hxs using (show ∀ n, ∃ xs, R xs (x n).val from fun n => (x n).property)
  obtain ⟨_, _, _, y, h, hy⟩ := cauchy_rep_diagonal hsrc hex hdist hx' hxs (fun n => hsrc (hxs n))
  exact ⟨⟨y, _, h⟩, tendsto_subtype_rng.mpr hy⟩

lemma isClosed_graph_represented [T2Space M] {T : Type*} [PseudoMetricSpace T]
    (ok : ∀ i, L i → Prop) (obs : ∀ i, L i → T) :
    IsClosed {p : M × T | ∃ xs, R xs p.1 ∧ (∀ᶠ i in U, ok i (xs i)) ∧
      Tendsto (fun i => obs i (xs i)) U (𝓝 p.2)} := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨x, hx, h⟩ := exists_seq_forall_of_frequently (mem_closure_iff_frequently.mp hp)
  have hfst : Tendsto (fun n => (x n).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hx
  have hsnd : Tendsto (fun n => (x n).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hx
  simp only [Set.mem_ofPred_eq] at h ⊢
  choose xs hxs hok hobs using h
  obtain ⟨ε, -, hε, hε'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨k, hk, h, y, hy, hy'⟩ := cauchy_rep_diagonal hsrc hex hdist hfst.cauchySeq hxs
    (P := fun n i => ok i (xs n i) ∧ dist (obs i (xs n i)) (x n).2 < ε n)
    (fun n => (hok n).and (Metric.tendsto_nhds.mp (hobs n) _ (hε n)))
  rw [tendsto_nhds_unique hfst hy']
  refine ⟨_, hy, h.mono fun _ hi => hi.1, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have h' : Tendsto (fun i => ε (k i) + dist (x (k i)).2 p.2) U (𝓝 0) := by
    simpa using (hε'.comp hk).add (tendsto_iff_dist_tendsto_zero.mp (hsnd.comp hk))
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ h'
  exact h.mono fun i hi => (dist_triangle _ _ _).trans (add_le_add_left hi.2.le _)

end Metric

namespace ValCone
variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat M] [OrderBot M]
variable {s : ∀ i, L i} {t : M} {r : ι → ℝ}

section
variable {l : Filter ι}
variable (h : ValCone l s t R r) {xs ys : ∀ i, L i} {x y : M}
include h

theorem tendsto_gap (hx : R xs x) (hy : R ys y) :
    Tendsto (fun i => r i * gap (xs i) (ys i)) l (𝓝 (gap x y)) := by
  simp_rw [gap, mul_sub]
  exact (h.tendsto_len hx).sub (h.tendsto_len (h.inf hx hy))

theorem tendsto_d1 (hx : R xs x) (hy : R ys y) :
    Tendsto (fun i => r i * d1 (xs i) (ys i)) l (𝓝 (d1 x y)) := by
  simp_rw [d1, mul_add]
  exact (h.tendsto_gap hx hy).add (h.tendsto_gap hy hx)

variable [l.NeBot] [Strict M]

theorem le_iff (hx : R xs x) (hy : R ys y) :
    x ≤ y ↔ Tendsto (fun i => r i * gap (xs i) (ys i)) l (𝓝 0) := by
  rw [← gap_eq_zero]
  exact ⟨fun he => he ▸ h.tendsto_gap hx hy,
    tendsto_nhds_unique (h.tendsto_gap hx hy)⟩

theorem eq_iff (hx : R xs x) (hy : R ys y) :
    x = y ↔ Tendsto (fun i => r i * d1 (xs i) (ys i)) l (𝓝 0) := by
  rw [← d1_eq_zero]
  exact ⟨fun he => he ▸ h.tendsto_d1 hx hy,
    tendsto_nhds_unique (h.tendsto_d1 hx hy)⟩

theorem le (hx : R xs x) (hy : R ys y) (hle : ∀ᶠ i in l, xs i ≤ ys i) : x ≤ y := by
  refine (h.le_iff hx hy).mpr (tendsto_const_nhds.congr' ?_)
  filter_upwards [hle] with i hi
  rw [gap, inf_eq_left.mpr hi, sub_self, mul_zero]

theorem eq (hx : R xs x) (hy : R ys y) (he : ∀ᶠ i in l, xs i = ys i) : x = y :=
  le_antisymm (h.le hx hy (he.mono fun _ hi => hi.le)) (h.le hy hx (he.mono fun _ hi => hi.ge))

theorem congr (hx : R xs x) (he : ∀ᶠ i in l, xs i = ys i) : R ys x := by
  obtain ⟨y, hy⟩ := h.exists_rep (xs := ys)
    ((he.and (h.src hx)).mono fun _ hi => hi.1 ▸ hi.2)
  rwa [h.eq hx hy he]
end

variable [FreeUl U] [MetricSpace M]
variable (h : ValCone U s t R r) (hd : ∀ x y : M, dist x y = d1 x y)
include h hd

theorem isComplete : IsComplete {x | ∃ xs, R xs x} :=
  isComplete_represented (good := fun i x => x ≤ s i)
    (fun {_ _} => h.src) (fun {_} => h.exists_rep)
    (d := fun i x y => r i * d1 x y)
    (fun {_ x _ y} hx hy => (hd x y) ▸ h.tendsto_d1 hx hy)

theorem isClosed_graph {T : Type*} [PseudoMetricSpace T]
    (ok : ∀ i, L i → Prop) (obs : ∀ i, L i → T) :
    IsClosed {p : M × T | ∃ xs, R xs p.1 ∧ (∀ᶠ i in U, ok i (xs i)) ∧
      Tendsto (fun i => obs i (xs i)) U (𝓝 p.2)} :=
  isClosed_graph_represented (good := fun i x => x ≤ s i)
    (fun {_ _} => h.src) (fun {_} => h.exists_rep)
    (d := fun i x y => r i * d1 x y)
    (fun {_ x _ y} hx hy => (hd x y) ▸ h.tendsto_d1 hx hy) ok obs

end ValCone
end Conjectures.Bsd.C08Opt

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeExist --- -/
namespace Conjectures.Bsd.C08Opt
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology
universe u v

section Separation
variable {L : Type u} [Lattice L] (v : Val L)

namespace ValSep

def rel : Setoid L where
  r x y := v.d1 x y ≤ 0
  iseqv := {
    refl := fun x => (v.d1_self x).le
    symm := fun h => (v.d1_comm ..).le.trans h
    trans := fun h h' => (v.d1_triangle ..).trans (add_nonpos h h')
  }

def Q := Quotient (rel v)
def mk (x : L) : Q v := Quotient.mk _ x

theorem onto : Function.Surjective (mk v) := Quotient.mk_surjective

instance : Max (Q v) := ⟨Quotient.map₂ (· ⊔ ·)
  (fun {_ _} h {_ _} h' => (v.d1_sup_le ..).trans (add_nonpos h h'))⟩

instance : Min (Q v) := ⟨Quotient.map₂ (· ⊓ ·)
  (fun {_ _} h {_ _} h' => (v.d1_inf_le ..).trans (add_nonpos h h'))⟩

instance : Lattice (Q v) := Lattice.mk'
  (Quotient.ind₂ fun a b => congrArg (mk v) (sup_comm a b))
  (fun x y z => Quotient.inductionOn₃ x y z fun a b c => congrArg (mk v) (sup_assoc a b c))
  (Quotient.ind₂ fun a b => congrArg (mk v) (inf_comm a b))
  (fun x y z => Quotient.inductionOn₃ x y z fun a b c => congrArg (mk v) (inf_assoc a b c))
  (Quotient.ind₂ fun a b => congrArg (mk v) (@sup_inf_self _ _ a b))
  (Quotient.ind₂ fun a b => congrArg (mk v) (@inf_sup_self _ _ a b))

instance : Len (Q v) := ⟨Quotient.lift v fun x y h =>
  sub_eq_zero.mp <| abs_nonpos_iff.mp ((v.abs_sub_le_d1 x y).trans h)⟩

theorem mono_len : StrictMono (len : Q v → ℝ) := by
  intro x y h
  obtain ⟨x, rfl⟩ := onto v x
  obtain ⟨y, rfl⟩ := onto v y
  have e : mk v (x ⊓ y) = mk v x := inf_eq_left.mpr h.le
  rw [← e]
  change v (x ⊓ y) < v y
  by_contra! hle
  apply h.ne
  rw [← e]
  apply Quotient.sound
  change v.d1 (x ⊓ y) y ≤ 0
  rw [v.d1_of_le inf_le_right]
  exact sub_nonpos.mpr hle

instance : ValLat (Q v) where
  len_mono := (mono_len v).monotone
  len_val := Quotient.ind₂ (fun a b => v.add a b)

instance : Strict (Q v) := ⟨mono_len v⟩

variable [BoundedOrder L]

instance : BoundedOrder (Q v) where
  top := mk v ⊤
  bot := mk v ⊥
  le_top x := by
    obtain ⟨x, rfl⟩ := onto v x
    exact inf_eq_left.mp (congrArg (mk v) (inf_top_eq x))
  bot_le x := by
    obtain ⟨x, rfl⟩ := onto v x
    exact sup_eq_right.mp (congrArg (mk v) (bot_sup_eq x))

def map : BoundedLatticeHom L (Q v) where
  toFun := mk v
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

end ValSep

 
theorem exists_separation [BoundedOrder L] :
    ∃ (M : Type u) (_ : ValLat M) (_ : BoundedOrder M)
      (f : BoundedLatticeHom L M),
      Strict M ∧ Function.Surjective f ∧ ∀ x, len (f x) = v x :=
  ⟨_, _, _, ValSep.map v, inferInstance, ValSep.onto v, fun _ => rfl⟩

end Separation

namespace RankCone
variable {ι : Type u} {U : Ultrafilter ι} {r : ι → ℝ}
variable {L : ι → Type v}

section Val
variable [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)]

theorem limVal (hr : ∀ᶠ i in U, 0 ≤ r i)
    (hb : Tendsto (fun i => r i * len (⊥ : L i)) U (𝓝 0))
    (ht : ∃ C, ∀ᶠ i in U, r i * len (⊤ : L i) ≤ C) :
    ∃ v : Val (∀ i, L i), ∀ x, Tendsto (fun i => r i * len (x i)) U (𝓝 (v x)) := by
  obtain ⟨C, hC⟩ := ht
  have ex (x : ∀ i, L i) : ∃ z, Tendsto (fun i => r i * len (x i)) U (𝓝 z) := by
    have he : ∀ᶠ i in U, r i * len (x i) ∈ Set.Icc (-1) C := by
      filter_upwards [hr, hC, hb.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num)] with i hr hi hb
      exact ⟨hb.le.trans (mul_le_mul_of_nonneg_left (len_mono bot_le) hr),
        (mul_le_mul_of_nonneg_left (len_mono le_top) hr).trans hi⟩
    obtain ⟨z, -, hz⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Set.Icc (-1) C)
      (U.map fun i => r i * len (x i)) he
    exact ⟨z, hz⟩
  choose f hf using ex
  refine ⟨⟨f, fun {x y} h => ?_, fun x y => ?_⟩, hf⟩
  · exact le_of_tendsto_of_tendsto (hf x) (hf y)
      (hr.mono fun i hi => mul_le_mul_of_nonneg_left (len_mono (h i)) hi)
  · apply tendsto_nhds_unique ((hf (x ⊓ y)).add (hf (x ⊔ y)))
    refine ((hf x).add (hf y)).congr (fun i => ?_)
    rw [← mul_add, ← mul_add, Pi.inf_apply, Pi.sup_apply, len_val]

 
theorem exists_surjective [FreeUl U] (hr : ∀ᶠ i in U, 0 ≤ r i)
    (hb : Tendsto (fun i => r i * len (⊥ : L i)) U (𝓝 0))
    (ht : ∃ C, ∀ᶠ i in U, r i * len (⊤ : L i) ≤ C) :
    ∃ (M : Type (max u v)) (_ : RankLat M) (c : RankCone U L M r),
      Function.Surjective c.lim := by
  obtain ⟨v, hv⟩ := limVal hr hb ht
  obtain ⟨M, vl, bo, f, st, surj, hf⟩ := exists_separation v
  have hlen x : Tendsto (fun i => r i * len (x i)) U (𝓝 (len (f x))) := hf x ▸ hv x
  let : MetricSpace M := {
    dist := d1
    dist_self := d1_self
    dist_comm := d1_comm
    dist_triangle := d1_triangle
    eq_of_dist_eq_zero := d1_eq_zero.mp
  }
  have hd : ∀ x y : M, dist x y = d1 x y := fun _ _ => rfl
  have : CompleteSpace M := by
    have cone : ValCone U ⊤ ⊤ (fun x y => f x = y) r := {
      bot := map_bot f
      top := map_top f
      src := fun _ => .of_forall fun _ => le_top
      tgt := fun _ => le_top
      sup := by rintro x _ y _ rfl rfl; exact map_sup f x y
      inf := by rintro x _ y _ rfl rfl; exact map_inf f x y
      exists_rep := fun _ => ⟨_, rfl⟩
      nonneg := hr
      tendsto_len := by rintro x _ rfl; exact hlen x
    }
    rw [completeSpace_iff_isComplete_univ, ← Set.range_eq_univ.mpr surj]
    exact cone.isComplete hd
  have hb' : len (⊥ : M) = 0 := by
    rw [← map_bot f]
    exact tendsto_nhds_unique (hlen ⊥) hb
  let := RankLat.of M hb' hd
  exact ⟨M, inferInstance, {
    lim := f
    nonneg := hr
    tendsto_len := hlen
    lim_bot := map_bot f
    lim_top := map_top f
    lim_inf := map_inf f
    lim_sup := map_sup f
  }, surj⟩

end Val

variable [∀ i, RankLat (L i)] [FreeUl U]

theorem exists_surjective_rank (hr : ∀ᶠ i in U, 0 ≤ r i)
    (ht : ∃ C, ∀ᶠ i in U, r i * total (L i) ≤ C) :
    ∃ (M : Type (max u v)) (_ : RankLat M) (c : RankCone U L M r),
      Function.Surjective c.lim :=
  exists_surjective hr (by simp only [len_bot, mul_zero]; exact tendsto_const_nhds) ht

theorem exists_surjective' (ht : ∃ C, ∀ᶠ i in U, total (L i) ≤ C) :
    ∃ (M : Type (max u v)) (_ : RankLat M) (c : RankCone U L M),
      Function.Surjective c.lim :=
  exists_surjective_rank (.of_forall fun _ => zero_le_one) (by simpa only [one_mul] using ht)

end RankCone
end Conjectures.Bsd.C08Opt

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.ST.RotationFacts --- -/
open MeasureTheory Function Filter Topology Set
open scoped ENNReal

namespace Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC08
@[simp] lemma exp_logPrime (p : Nat.Primes) : Real.exp (logPrime p) = p.val := Real.exp_log (by exact_mod_cast p.property.pos)
lemma tendsto_logPrime : Tendsto logPrime cofinite atTop := Real.tendsto_log_atTop.comp <| tendsto_natCast_atTop_atTop.comp <| Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite
lemma finite_logPrime_le (b : ℝ) : {p | logPrime p ≤ b}.Finite := by simpa using eventually_cofinite.mp (tendsto_logPrime.eventually (eventually_gt_atTop b))

namespace EvalBase
variable (B : EvalBase)

lemma measurableSet_iff {s : Set B.Site} :
    MeasurableSet s ↔ ∀ p, MeasurableSet (Sigma.mk p ⁻¹' s) := MeasurableSpace.measurableSet_iInf

lemma measurableEmbedding_mk (p) : MeasurableEmbedding (Sigma.mk p : B.Ω p → B.Site) := by
  have inj : Injective (Sigma.mk p : B.Ω p → B.Site) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  refine ⟨inj, fun _ hs ↦ B.measurableSet_iff.mp hs p, fun s hs ↦ ?_⟩
  rw [B.measurableSet_iff]
  intro q
  by_cases hpq : p = q
  · subst q; rwa [preimage_image_eq s inj]
  · have : Sigma.mk q ⁻¹' (Sigma.mk p '' s) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, h⟩ ↦ hpq (Sigma.mk.inj h).1
    rw [this]
    exact .empty

lemma measurable_iff {X : Type*} [MeasurableSpace X] {f : B.Site → X} :
    Measurable f ↔ ∀ p, Measurable fun ω ↦ f ⟨p, ω⟩ :=
  ⟨fun h p ↦ h.comp (B.measurableEmbedding_mk p).measurable,
    fun h _ hs ↦ B.measurableSet_iff.mpr fun p ↦ h p hs⟩

lemma β_apply (s : Set B.Site) :
    B.β s = ∑' p, ENNReal.ofReal (pWeight p.val) * B.μ p (Sigma.mk p ⁻¹' s) := by
  simp_rw [β, Measure.sum_apply_of_countable, smul_apply,
    (B.measurableEmbedding_mk _).map_apply, smul_eq_mul]

lemma hasSum_integral {f : B.Site → ℝ} (hf : Integrable f B.β) :
    HasSum (fun p ↦ pWeight p.val * ∫ ω, f ⟨p, ω⟩ ∂(B.μ p)) (∫ x, f x ∂B.β) := by
  unfold β at hf ⊢
  simpa only [integral_smul_measure, (B.measurableEmbedding_mk _).integral_map, smul_eq_mul,
    ENNReal.toReal_ofReal (pWeight_pos _).le] using hasSum_integral_measure hf

lemma integrable {f : B.Site → ℝ}
    (hf : ∀ p, Integrable (fun ω ↦ f ⟨p, ω⟩) (B.μ p))
    (hs : Summable fun p ↦ pWeight p.val * ∫ ω, ‖f ⟨p, ω⟩‖ ∂(B.μ p)) :
    Integrable f B.β := by
  unfold β
  refine integrable_sum_measure ?_ ?_
  · exact fun p ↦ ((B.measurableEmbedding_mk p).integrable_map_iff.mpr
      (hf p)).smul_measure ENNReal.ofReal_ne_top
  · simpa only [integral_smul_measure, (B.measurableEmbedding_mk _).integral_map, smul_eq_mul,
      ENNReal.toReal_ofReal (pWeight_pos _).le]

 
def bandPrimes (n a b : ℝ) : Finset B.good :=
  have h : {p : B.good | logPrime p - n ∈ Icc a b}.Finite :=
    ((finite_logPrime_le (b+n)).preimage Subtype.val_injective.injOn).subset
      (fun _ hp ↦ sub_le_iff_le_add.mp hp.2)
  h.toFinset

@[simp] lemma mem_bandPrimes {n a b : ℝ} {p} :
    p ∈ B.bandPrimes n a b ↔ logPrime p - n ∈ Icc a b := Set.Finite.mem_toFinset _

 
def band (n a b : ℝ) : Set B.Site :=
  {x | logPrime x.1 - n ∈ Icc a b}

lemma mem_band {n a b : ℝ} {x} :
    x ∈ B.band n a b ↔ logPrime x.1 - n ∈ Icc a b := Iff.rfl

lemma measurableSet_band (n a b : ℝ) : MeasurableSet (B.band n a b) :=
  show MeasurableSet ((fun x : B.Site ↦ logPrime x.1 - n) ⁻¹' Icc a b) from
    (B.measurable_iff.mpr fun p ↦ measurable_const (a := logPrime p - n)) measurableSet_Icc

lemma β_band (n a b : ℝ) :
    B.β (B.band n a b) = ∑ p ∈ B.bandPrimes n a b, ENNReal.ofReal (pWeight p) := by
  rw [B.β_apply, tsum_eq_sum (s := B.bandPrimes n a b)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [mem_bandPrimes] at hp
    simp [band, hp, -mem_Icc]
  · intro p hp
    rw [mem_bandPrimes] at hp
    simp [band, hp, -mem_Icc]

lemma β_band_lt_top (n a b : ℝ) : B.β (B.band n a b) < ∞ := by
  rw [B.β_band]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

instance (n a b : ℝ) : IsFiniteMeasure (B.β.restrict (B.band n a b)) :=
  by constructor; rw [Measure.restrict_apply_univ]; apply β_band_lt_top

lemma integral_band {n a b : ℝ} {f : B.Site → ℝ} (hf : IntegrableOn f (B.band n a b) B.β) :
    ∫ x in B.band n a b, f x ∂B.β =
      ∑ p ∈ B.bandPrimes n a b, pWeight p * ∫ ω, f ⟨p, ω⟩ ∂(B.μ p) := by
  have hm := B.measurableSet_band n a b
  rw [← integral_indicator hm, ← (B.hasSum_integral ((integrable_indicator_iff hm).mpr hf)).tsum_eq,
    tsum_eq_sum (s := B.bandPrimes n a b)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [mem_bandPrimes] at hp
    simp [indicator, mem_band, hp]
  · intro p hp
    rw [mem_bandPrimes] at hp
    simp [indicator, mem_band, hp]

lemma integrableOn_band {n a b : ℝ} {f : B.Site → ℝ}
    (hf : ∀ p ∈ B.bandPrimes n a b, Integrable (fun ω ↦ f ⟨p, ω⟩) (B.μ p)) :
    IntegrableOn f (B.band n a b) B.β := by
  rw [← integrable_indicator_iff (B.measurableSet_band n a b)]
  refine B.integrable ?_ ?_
  · intro p
    by_cases hp : logPrime p - n ∈ Icc a b
    · simpa [indicator, mem_band, hp] using hf p ((mem_bandPrimes _).mpr hp)
    · simp [indicator, mem_band, hp]
  · refine summable_of_ne_finset_zero (s := B.bandPrimes n a b) fun p hp ↦ ?_
    rw [mem_bandPrimes] at hp
    simp [indicator, mem_band, hp]

end EvalBase

namespace Rotation
variable {B : EvalBase} {G : QGroup} (R : Rotation B G)

@[simp] lemma α_t (x) : (R.α x).t = logPrime x.1 := rfl
@[simp] lemma α_g (x) : (R.α x).g = R.h x.1 x.2 := rfl
@[simp] lemma θ_t (n x) : (R.θ n x).t = logPrime x.1 - n := rfl
@[simp] lemma θ_g (n x) : (R.θ n x).g = R.h x.1 x.2 := rfl

lemma z_ext {G : QGroup} {z w : Z G} (ht : z.t = w.t) (hg : z.g = w.g) : z = w := by
  cases z; cases w; simp_all

lemma θ_eq (n x) : R.θ n x = R.α x / Z.tau n := by
  apply z_ext
  · change logPrime x.1 - n = logPrime x.1 + (-n); ring
  · change R.h x.1 x.2 = R.h x.1 x.2 * (1 : G)⁻¹; simp

lemma mul_θ (m n x) : Z.tau m * R.θ n x = R.θ (n-m) x := by
  apply z_ext
  · change m + (logPrime x.1 - n) = logPrime x.1 - (n - m); abel
  · change 1 * R.h x.1 x.2 = R.h x.1 x.2; simp

lemma measurable_α : Measurable R.α :=
  B.measurable_iff.mpr fun p ↦ by
    have h1 : Measurable (fun ω : B.Ω p => (logPrime p, R.h p ω)) := measurable_const.prodMk (R.measurable p)
    exact Z.equivProd.symm.continuous.measurable.comp h1

lemma measurable_θ (n) : Measurable (R.θ n) := by
  rw [funext (R.θ_eq n)]
  exact R.measurable_α.div_const _

lemma preserve_window (n) : MeasurePreserving (R.θ n) B.β (R.window n) :=
  ⟨R.measurable_θ n, rfl⟩

lemma preserve_band (n a b) :
    MeasurePreserving (R.θ n) (B.β.restrict (B.band n a b))
      ((R.window n).restrict (Z.t ⁻¹' Icc a b)) :=
  (R.preserve_window n).restrict_preimage (Z.measurable_t measurableSet_Icc)

lemma preserve_mul_window (m n) :
    MeasurePreserving (Z.tau m * ·) (R.window n) (R.window (n-m)) := by
  have hm : Measurable (fun z : Z G ↦ Z.tau m * z) := by fun_prop
  refine ⟨hm, ?_⟩
  rw [window, Measure.map_map hm (R.measurable_θ n), Function.comp_def, funext (R.mul_θ m n)]
  rfl

instance (n) : IsFiniteMeasureOnCompacts (R.window n) where
  lt_top_of_isCompact K hK := by
    obtain ⟨a, ha⟩ := hK.bddBelow_image Z.continuous_t.continuousOn
    obtain ⟨b, hb⟩ := hK.bddAbove_image Z.continuous_t.continuousOn
    rw [← (R.preserve_window n).measure_preimage hK.measurableSet.nullMeasurableSet]
    refine lt_of_le_of_lt (measure_mono ?_) (B.β_band_lt_top n a b)
    intro x hx
    have ht : logPrime x.1 - n ∈ Z.t '' K := ⟨R.θ n x, hx, rfl⟩
    exact ⟨ha ht, hb ht⟩

lemma integral_window {n} {f : Z G → ℝ} (hf : Integrable f (R.window n)) :
    ∫ z, f z ∂(R.window n) = ∑' p, pWeight p.val * ∫ ω, f (R.θ n ⟨p, ω⟩) ∂(B.μ p) :=
  (integral_map (R.measurable_θ n).aemeasurable hf.aestronglyMeasurable).trans
    (B.hasSum_integral ((R.preserve_window n).integrable_comp_of_integrable hf)).tsum_eq.symm

end Rotation
end Conjectures.Bsd.SeedC07

namespace Conjectures.Bsd.RadcomC08Spine.Germ
open Conjectures.Bsd.SeedC07
variable {B : EvalBase.{1}} {G : QGroup} {R : Rotation B G} (g : Germ R)

def U : Ultrafilter ℝ := g.u.map Prod.fst

lemma tendsto_U : Tendsto Prod.fst g.u.toFilter g.U.toFilter := le_rfl
lemma U_le : g.U.toFilter ≤ atTop := g.time

lemma tendsto_t :
    Tendsto (fun i ↦ logPrime i.2.1 - i.1) g.u.toFilter (𝓝 g.z.t) :=
  (Z.continuous_t.tendsto _).comp g.tendsto

lemma tendsto_log : Tendsto (fun i ↦ logPrime i.2.1) g.u.toFilter atTop := by
  simpa only [sub_add_cancel] using g.tendsto_t.add_atTop g.time

lemma tendsto_prime : Tendsto (fun i ↦ i.2.1) g.u.toFilter cofinite := by
  refine le_cofinite_iff_eventually_ne.mpr fun p ↦ ?_
  rw [eventually_map]
  filter_upwards [g.tendsto_log.eventually (eventually_gt_atTop (logPrime p))]
  intro i hi heq
  rw [heq] at hi
  exact lt_irrefl _ hi

lemma eventually_band {a b : ℝ} (h : g.z.t ∈ Ioo a b) :
    ∀ᶠ i in g.u.toFilter, i.2 ∈ B.band i.1 a b :=
  g.tendsto_t (Icc_mem_nhds h.1 h.2)

end Conjectures.Bsd.RadcomC08Spine.Germ

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.ST.Vague --- -/
open MeasureTheory Function Filter Topology Set
open scoped ENNReal

namespace Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC08

namespace VagueTendsto

open CompactlySupported

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ι : Type*} {μ : ι → Measure X} {l : Filter ι} {ν : Measure X}

lemma mono {l' : Filter ι} (h : VagueTendsto μ l ν) (hl : l' ≤ l) :
    VagueTendsto μ l' ν :=
  fun f hc hs ↦ (h f hc hs).mono_left hl

lemma comp {α : Type*} {u : α → ι} {l' : Filter α} (h : VagueTendsto μ l ν)
    (hu : Tendsto u l' l) :
    VagueTendsto (fun i ↦ μ (u i)) l' ν :=
  fun f hc hs ↦ (h f hc hs).comp hu

lemma of_ultrafilter
    (h : ∀ U : Ultrafilter ι, U.toFilter ≤ l → VagueTendsto μ U ν) :
    VagueTendsto μ l ν :=
  fun f hc hs ↦ (tendsto_iff_ultrafilter _ _ _).mpr fun U hU ↦ h U hU f hc hs

variable [ProperSpace X] [BorelSpace X]

lemma unique {ν' : Measure X} [l.NeBot] [IsFiniteMeasureOnCompacts ν]
    [IsFiniteMeasureOnCompacts ν'] (h : VagueTendsto μ l ν) (h' : VagueTendsto μ l ν') :
    ν = ν' :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f ↦
    tendsto_nhds_unique (h f f.continuous f.hasCompactSupport)
      (h' f f.continuous f.hasCompactSupport)

omit [ProperSpace X] [BorelSpace X] in
private lemma _f8_bounded_limit [∀ i, IsFiniteMeasureOnCompacts (μ i)] (U : Ultrafilter ι)
    (hb : ∀ K, IsCompact K → ∃ C, ∀ᶠ i in U.toFilter, (μ i).real K ≤ C)
    (f : C_c(X, ℝ)) :
    ∃ r : ℝ, Tendsto (fun i ↦ ∫ x, f x ∂μ i) U (𝓝 r) := by
  have hf : IsCompact (tsupport f) := f.hasCompactSupport
  obtain ⟨C,hC⟩ := hb _ hf
  obtain ⟨D,hD⟩ := hf.bddAbove_image f.continuous.norm.continuousOn
  suffices hp : (U.map (fun i ↦ ∫ x, f x ∂μ i)).toFilter ≤ 𝓟 (Metric.closedBall 0 (|D| * C)) by
    obtain ⟨r, _, hr⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_closedBall _ _) _ hp
    exact ⟨r, hr⟩
  · refine le_principal_iff.mpr (hC.mono ?_)
    intro i hi
    rw [Metric.mem_closedBall, dist_zero_right]
    beta_reduce
    rw [
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f)
        (fun _ h ↦ image_eq_zero_of_notMem_tsupport h)]
    exact (norm_setIntegral_le_of_norm_le_const hf.measure_lt_top
      (fun x hx ↦ (hD ⟨x,hx,rfl⟩).trans (le_abs_self D))).trans
      (mul_le_mul_of_nonneg_left hi (abs_nonneg _))

lemma exists_limit [∀ i, IsFiniteMeasureOnCompacts (μ i)] (U : Ultrafilter ι)
    (hb : ∀ K, IsCompact K → ∃ C, ∀ᶠ i in U.toFilter, (μ i).real K ≤ C) :
    ∃ ν, IsFiniteMeasureOnCompacts ν ∧ VagueTendsto μ U ν := by
  choose I hI using _f8_bounded_limit U hb
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := I
      map_add' := fun f g ↦ tendsto_nhds_unique (hI _) <|
        ((hI f).add (hI g)).congr fun i ↦ (integral_add f.integrable g.integrable).symm
      map_smul' := fun c f ↦ tendsto_nhds_unique (hI _) <|
        ((hI f).const_smul c).congr fun _ ↦ (integral_smul _ _).symm
      monotone' := fun f g hfg ↦ le_of_tendsto_of_tendsto'
        (hI f) (hI g) (fun _ ↦ integral_mono f.integrable g.integrable hfg) }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f hc hs ↦ ?_⟩
  let g : C_c(X, ℝ) := ⟨⟨f, hc⟩, hs⟩
  change Tendsto _ _ (𝓝 (∫ x, g x ∂_))
  rw [RealRMK.integral_rieszMeasure]
  exact hI g

lemma open_lower [IsFiniteMeasureOnCompacts ν] (h : VagueTendsto μ l ν)
    {O : Set X} (hO : IsOpen O) {c : ℝ≥0∞} (hc : c < ν O) :
    ∀ᶠ i in l, c < μ i O := by
  obtain ⟨K,hKO,hK,hcK⟩ := hO.exists_lt_isCompact hc
  obtain ⟨f,h1,h0,hs,hb⟩ := exists_continuous_one_zero_of_isCompact
    hK hO.isClosed_compl (disjoint_compl_right.mono_left hKO)
  have hf := ((ENNReal.continuous_ofReal.tendsto _).comp (h f f.continuous hs)).eventually
    (lt_mem_nhds (hcK.trans_le ((f.continuous.integrable_of_hasCompactSupport hs).measure_le_integral
      (Eventually.of_forall fun x ↦ (hb x).1) (fun _ hx ↦ (h1 hx).ge))))
  exact hf.mono fun _ hi ↦ hi.trans_le
    (integral_le_measure (fun x _ ↦ (hb x).2) (fun _ hx ↦ (h0 hx).le))

lemma compact_upper [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {K : Set X} (hK : IsCompact K) {c : ℝ≥0∞} (hc : ν K < c) :
    ∀ᶠ i in l, μ i K < c := by
  obtain ⟨O,hKO,hO,hcO⟩ := K.exists_isOpen_lt_of_lt _ hc
  obtain ⟨f,h1,h0,hs,hb⟩ := exists_continuous_one_zero_of_isCompact
    hK hO.isClosed_compl (disjoint_compl_right.mono_left hKO)
  have hf := ((ENNReal.continuous_ofReal.tendsto _).comp (h f f.continuous hs)).eventually
    (gt_mem_nhds ((integral_le_measure (fun x _ ↦ (hb x).2) (fun _ hx ↦ (h0 hx).le)).trans_lt hcO))
  exact hf.mono fun _ hi ↦ lt_of_le_of_lt
    ((f.continuous.integrable_of_hasCompactSupport hs).measure_le_integral
      (Eventually.of_forall fun x ↦ (hb x).1) (fun _ hx ↦ (h1 hx).ge)) hi

lemma measure [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {s : Set X} (hb : Bornology.IsBounded s)
    (h0 : ν (frontier s) = 0) :
    Tendsto (fun i ↦ μ i s) l (𝓝 (ν s)) := by
  have hci : ν (closure s) ≤ ν (interior s) := by
    rw [← union_sdiff_cancel (interior_subset.trans subset_closure)]
    exact (measure_union_le (μ := ν) (interior s) (frontier s)).trans_eq (by rw [h0, add_zero])
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · exact (h.open_lower isOpen_interior (hc.trans_le
      ((measure_mono subset_closure).trans hci))).mono
      (fun _ hi ↦ hi.trans_le (measure_mono interior_subset))
  · exact (h.compact_upper hb.isCompact_closure
      ((hci.trans (measure_mono interior_subset)).trans_lt hc)).mono
      (fun _ hi ↦ lt_of_le_of_lt (measure_mono subset_closure) hi)

lemma real [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {s : Set X} (hb : Bornology.IsBounded s)
    (h0 : ν (frontier s) = 0) :
    Tendsto (fun i ↦ (μ i).real s) l (𝓝 (ν.real s)) :=
  (ENNReal.tendsto_toReal hb.measure_lt_top.ne).comp (h.measure hb h0)

omit [ProperSpace X] in
lemma withDensity (h : VagueTendsto μ l ν) {f : X → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    VagueTendsto (fun i ↦ (μ i).withDensity (fun x ↦ ENNReal.ofReal (f x))) l
      (ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  intro g hg hs
  simp_rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal (hn _)]
  exact h _ (hc.mul hg) hs.mul_left

omit [ProperSpace X] in
lemma finite_withDensity [IsFiniteMeasureOnCompacts ν] {f : X → ℝ}
    (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    IsFiniteMeasureOnCompacts (ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) where
  lt_top_of_isCompact K hK := by
    rw [withDensity_apply _ hK.measurableSet, ← ofReal_integral_eq_lintegral_ofReal
      (hc.continuousOn.integrableOn_compact hK) (Eventually.of_forall hn)]
    exact ENNReal.ofReal_lt_top

lemma setIntegral [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {s : Set X} (hm : MeasurableSet s)
    (hb : Bornology.IsBounded s) (h0 : ν (frontier s) = 0) {f : X → ℝ} (hc : Continuous f) :
    Tendsto (fun i ↦ ∫ x in s, f x ∂μ i) l (𝓝 (∫ x in s, f x ∂ν)) := by
  have pos (g : X → ℝ) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
      Tendsto (fun i ↦ ∫ x in s, g x ∂μ i) l (𝓝 (∫ x in s, g x ∂ν)) := by
    have := finite_withDensity (ν := ν) hg hn
    have fin (i : ι) := finite_withDensity (ν := μ i) hg hn
    simpa only [Measure.real, withDensity_apply _ hm,
      ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hg.aestronglyMeasurable]
      using (h.withDensity hg hn).real hb (withDensity_absolutelyContinuous ν _ h0)
  have cp : Continuous (fun x ↦ max (f x) 0) := hc.max continuous_const
  have cn : Continuous (fun x ↦ max (-f x) 0) := hc.neg.max continuous_const
  have sub (m : Measure X) [IsFiniteMeasureOnCompacts m] :
      (∫ x in s, max (f x) 0 ∂m) - (∫ x in s, max (-f x) 0 ∂m) = ∫ x in s, f x ∂m := by
    have ip := cp.continuousOn.integrableOn_compact (μ := m) hb.isCompact_closure
    have in_ := cn.continuousOn.integrableOn_compact (μ := m) hb.isCompact_closure
    rw [← integral_sub (ip.mono_set subset_closure) (in_.mono_set subset_closure)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ posPart_sub_negPart _)
  simpa only [sub] using (pos _ cp fun _ ↦ le_max_right ..).sub
    (pos _ cn fun _ ↦ le_max_right ..)

lemma restrict [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {s : Set X} (hm : MeasurableSet s)
    (hb : Bornology.IsBounded s) (h0 : ν (frontier s) = 0) :
    VagueTendsto (fun i ↦ (μ i).restrict s) l (ν.restrict s) :=
  fun _ hc _ ↦ h.setIntegral hm hb h0 hc

lemma ae_closed [IsFiniteMeasureOnCompacts ν] [l.NeBot] (h : VagueTendsto μ l ν)
    {s : Set X} (hs : IsClosed s) (hμ : ∀ᶠ i in l, s ∈ ae (μ i)) :
    s ∈ ae ν := by
  by_contra hn
  obtain ⟨i, hi, hi'⟩ := (hμ.and (h.open_lower hs.isOpen_compl (pos_iff_ne_zero.mpr hn))).exists
  exact hi'.ne' hi

lemma near_support [IsFiniteMeasureOnCompacts ν] (h : VagueTendsto μ l ν)
    {x : X} (hx : x ∈ ν.support) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ENNReal.ofReal c ≤ μ i s := by
  have hpos := (Measure.mem_support_iff_forall _).mp hx _ (interior_mem_nhds.mpr hs)
  obtain ⟨b,hb0,hb⟩ := exists_between hpos
  have hbt := hb.trans_le le_top
  refine ⟨b.toReal, ENNReal.toReal_pos hb0.ne' hbt.ne, ?_⟩
  rw [ENNReal.ofReal_toReal hbt.ne]
  exact (h.open_lower isOpen_interior hb).mono fun _ hi ↦ hi.le.trans (measure_mono interior_subset)

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y}

omit [ProperSpace X] in
lemma map (h : VagueTendsto μ l ν) (hf : IsProperMap f) :
    VagueTendsto (fun i ↦ Measure.map f (μ i)) l (Measure.map f ν) := by
  intro g hc hs
  simp_rw [integral_map hf.continuous.measurable.aemeasurable hc.aestronglyMeasurable]
  exact h _ (hc.comp hf.continuous) (.of_support_subset_isCompact
    (hf.isCompact_preimage hs) (fun _ hx ↦ subset_closure hx))

omit [ProperSpace X] in
lemma finite_map [IsFiniteMeasureOnCompacts ν] (hf : IsProperMap f) :
    IsFiniteMeasureOnCompacts (Measure.map f ν) where
  lt_top_of_isCompact K hK := by
    rw [Measure.map_apply hf.continuous.measurable hK.measurableSet]
    exact (hf.isCompact_preimage hK).measure_lt_top

lemma of_Ioc {μ : ι → Measure ℝ} {ν : Measure ℝ}
    [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    [NullSingletonClass ν]
    (h : ∀ ⦃a b : ℝ⦄, a < b →
      Tendsto (fun i ↦ (μ i).real (Ioc a b)) l (𝓝 (ν.real (Ioc a b)))) :
    VagueTendsto μ l ν := by
  refine of_ultrafilter fun U hU ↦ ?_
  obtain ⟨m,fm,hm⟩ : ∃ m, IsFiniteMeasureOnCompacts m ∧ VagueTendsto μ U m := by
    refine exists_limit U fun K hK ↦ ?_
    obtain ⟨x,hx⟩ := hK.bddBelow
    obtain ⟨y,hy⟩ := hK.bddAbove
    obtain ⟨a,ha⟩ := exists_lt x
    let b := max y x
    have hab : a < b := ha.trans_le (le_max_right _ _)
    obtain ⟨c,hc⟩ := exists_gt (ν.real (Ioc a b))
    refine ⟨c, ?_⟩
    filter_upwards [((h hab).mono_left hU).eventually (gt_mem_nhds hc)] with i hi
    exact (measureReal_mono
      (show K ⊆ Ioc a b from fun _ hz ↦ ⟨ha.trans_le (hx hz), (hy hz).trans (le_max_left _ _)⟩)
      measure_Ioc_lt_top.ne).trans hi.le
  have ht {a b : ℝ} (hab : a < b) :
      Tendsto (fun i ↦ μ i (Ioc a b)) U.toFilter (𝓝 (ν (Ioc a b))) := by
    simpa only [Function.comp_def, Measure.real, ENNReal.ofReal_toReal measure_Ioc_lt_top.ne]
      using (ENNReal.continuous_ofReal.tendsto _).comp ((h hab).mono_left hU)
  have : NullSingletonClass m := by
    constructor
    intro x
    by_contra hx
    obtain ⟨c,hc,hcm⟩ := exists_between (pos_iff_ne_zero.mpr hx)
    obtain ⟨s,hxs,ho,hs⟩ := ({x} : Set ℝ).exists_isOpen_lt_of_lt (μ := ν) c (by simpa)
    obtain ⟨a,b,hx',hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (ho.mem_nhds (singleton_subset_iff.mp hxs))
    obtain ⟨y,hxy,hyb⟩ := exists_between hx'.2
    have hm' : c < m (Ioo a y) :=
      hcm.trans_le (measure_mono (singleton_subset_iff.mpr ⟨hx'.1,hxy⟩))
    have hn : ν (Ioc a y) < c :=
      lt_of_le_of_lt (measure_mono (fun _ hz ↦ hab ⟨hz.1,lt_of_le_of_lt hz.2 hyb⟩)) hs
    obtain ⟨i, hi, hi'⟩ := ((hm.open_lower isOpen_Ioo hm').and
      ((ht (hx'.1.trans hxy)).eventually (gt_mem_nhds hn))).exists
    exact hi.not_ge ((measure_mono Ioo_subset_Ioc_self).trans hi'.le)
  have heq := m.ext_of_Ioc ν fun a b hab ↦ tendsto_nhds_unique
    (hm.measure (Metric.isBounded_Ioc _ _)
      (by rw [frontier_Ioc hab]; exact ((finite_singleton b).insert a).measure_zero _))
    (ht hab)
  exact heq ▸ hm

end VagueTendsto
end Conjectures.Bsd.SeedC07

end
