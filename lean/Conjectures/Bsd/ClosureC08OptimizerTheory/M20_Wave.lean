import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M01_Foundation
import Conjectures.Bsd.ClosureC08OptimizerTheory.M02_CatCore
import Conjectures.Bsd.ClosureC08OptimizerTheory.M03_SlopePure
import Conjectures.Bsd.ClosureC08OptimizerTheory.M04_CatExtra
import Conjectures.Bsd.ClosureC08OptimizerTheory.M05_SliceNarrow
import Conjectures.Bsd.ClosureC08OptimizerTheory.M06_SlopeTopo
import Conjectures.Bsd.ClosureC08OptimizerTheory.M07a_PressureCore
import Conjectures.Bsd.ClosureC08OptimizerTheory.M07b_PressureSliced
import Conjectures.Bsd.ClosureC08OptimizerTheory.M08_GeomPress
import Conjectures.Bsd.ClosureC08OptimizerTheory.M09_ProfileST
import Conjectures.Bsd.ClosureC08OptimizerTheory.M10_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M11_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M12_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M13_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M14_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M15_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M16_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M17_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M18_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M19_Wave

/-!
Auto-ported bundle `M20_Wave` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Credit --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Rotor
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology MeasureTheory Atlas

variable {W : Coh} {G : QGroup} {R : Rotor W G} {A : W.C.Ob}
variable {u : Ultrafilter ℝ} {X : W.G.Cut} {q L M : ℝ}

 
structure Credit (W : Coh) (A : W.C.Ob) (X : W.G.Cut) (q : ℝ)
    (s : ℝ → W.G.Cut) (L : ℝ) : Prop where
  visible : W.VisibleSeq A s
  move {u : Ultrafilter ℝ} {y r} : u.toFilter ≤ atTop →
    W.VisibleSeq A y → (∀ n, y n ≤ X) → Pays W u A q y r →
    Pays W u A q (y ⊓ s) (r - L)

namespace Credit
variable {s t : ℝ → W.G.Cut}

lemma full (a : W.Bundle A) (X) (q : ℝ) :
    Credit W A X q (fun _ => (W.η.ob A).full) 0 :=
  ⟨a.visible_full.seq, fun _ h _ p => by rwa [inf_of_le_left h.le, sub_zero]⟩

lemma inf (h : Credit W A X q s L) (k : Credit W A X q t M) :
    Credit W A X q (s ⊓ t) (L + M) where
  visible := h.visible.inf k.visible
  move hu hy he p := by
    rw [← inf_assoc, ← sub_sub]
    exact k.move hu (hy.inf h.visible) (fun n => inf_le_of_left_le (he n))
      (h.move hu hy he p)

lemma of_tendsto [W.Metric] {ι : Type*} {m : Filter ι} [m.NeBot] {f : ι → ℝ}
    (h : ∀ i, Credit W A X (f i) s L)
    (ht : Tendsto f m (𝓝 q)) : Credit W A X q s L where
  visible := (h (Filter.nonempty_of_neBot m).some).visible
  move {u y r} hu hy he p := by
    apply Pays.of_tendsto (m := m)
      (fun i => ((h i).move hu hy he (p.switch hy (f i))).switch (hy.inf (h i).visible) q)
    simpa using ((((ht.sub_const q).mul_const (ulen u y)).const_add r).sub_const L).add
      ((ht.const_sub q).mul_const (ulen u (y ⊓ s)))

lemma of_approx (v : W.VisibleSeq A s)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t, Credit W A X q t L ∧ ∀ n, dist (s n) (t n) ≤ ε) :
    Credit W A X q s L where
  visible := v
  move {u y r} hu hy he p := by
    refine Pays.of_approx (fun ε hε => ?_)
    obtain ⟨t,k,d⟩ := h ε hε
    refine ⟨_, _, k.move hu hy he p, fun n => ?_, le_add_of_nonneg_right hε.le⟩
    exact (dist_inf_le ..).trans (by simpa using d n)

end Credit

private lemma tendsto_min_of_lower {f : ℝ → ℝ} {r : ℝ}
    (h : ∀ s < r, ∀ᶠ n in u.toFilter, s < f n) :
    Tendsto (fun n => min r (f n)) u.toFilter (𝓝 r) :=
  tendsto_order.mpr ⟨fun _ hs => (h _ hs).mono fun _ => lt_min hs,
    fun _ hs => .of_forall fun _ => min_lt_of_left_lt hs⟩

 
lemma Pays.chain [W.Metric] [R.Atlas] [R.Audit]
    (a : W.Neutral A) (hu : u.toFilter ≤ atTop)
    (N : ℕ) (z s : ℕ → ℝ → W.G.Cut)
    (vz : W.VisibleSeq A (z 0)) (vs : ∀ i, W.VisibleSeq A (s i))
    (hs : ∀ i, W.Cheap A u (s i))
    (step : ∀ i, z (i+1) = z i ⊓ s i)
    {b : ℝ} (hb : 0 < b) {f : Z G → ℝ} (hf : Integrable f (kappa G))
    (hl : q * (ulen u (z 0) - ulen u (z N)) - L ≤ ∫ θ, f θ ∂kappa G)
    (hd : ∀ g : Germ R.rotation, g.U = u →
      f g.z ≤ ∑ i ∈ Finset.range N, R.disc g b A (z i) (s i))
    {r : ℝ} (h : Pays W u A q (z 0) r) :
    Pays W u A q (z N) (r - L) := by
  
  obtain ⟨x,hx,d,ht,he⟩ := h.witness vz
  choose S hS hcheap using fun i => Approximant.of_cheap a (vs i) (hs i)
  let Z' := Nat.rec (motive := fun _ => ℝ → W.G.Cut) x (fun i y => y ⊓ S i)
  have ha i : Approximant W u A (z i) (Z' i) := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [step]; exact ih.inf (hS i)
  
  have hbnd := Audit.lower (R := R) N Z' S hb hu
    (fun i _ => (ha i).reg) (fun i _ => (hS i).reg) f hf
    (fun g e => (hd g e).trans_eq (Finset.sum_congr rfl fun i _ => (ha i).disc (hS i) e hb))
  have hsur := tendsto_min_of_lower (fun r hr => hbnd r (lt_of_lt_of_le hr hl))
  have hc := tendsto_finsetSum (Finset.range N) (fun i _ => hcheap i)
  have ht' := ht.add (hsur.add hc)
  rw [Finset.sum_const_zero, add_zero, mul_sub,
    show ∀ x y, r - x + (x - y - L) = r - L - y from fun _ _ => by ring] at ht'
  apply Pays.of_witness (ha N) ht'
  
  intro n
  refine (add_le_add (he n) (add_le_add (min_le_right ..) le_rfl)).trans ?_
  rw [← Finset.sum_add_distrib]
  apply le_of_sub_nonneg
  rw [← sub_sub]
  change 0 ≤ W.deg A (Z' N n) - W.deg A (Z' 0 n) - _
  rw [← Finset.sum_range_sub (fun i => W.deg A (Z' i n))]
  apply sub_nonneg.mpr
  apply Finset.sum_le_sum
  intro i _
  change _ ≤ W.deg A (Z' i n ⊓ S i n) - _
  rw [surplus, sub_add_cancel]
  exact sub_le_sub (add_le_of_nonpos_right (a.le (((ha i).reg n).sup ((hS i).reg n)))) le_rfl

private lemma gap_telescope {α : Type*} [ValLat α] {x y : α} (h : y ≤ x) (U : α) :
    gap x (y ⊔ (U ⊓ x)) ≤ gap x U - gap y U := by
  rw [gap_of_ge (sup_le h inf_le_right), gap_eq x U, inf_comm x U]
  have hle := gap_anti_right y (show U ⊓ x ≤ U from inf_le_left)
  rw [gap_eq_sup y (U ⊓ x)] at hle
  linarith only [hle]

variable [R.Atlas]

private lemma leak_telescope (g : Germ R.rotation)
    {b B : ℝ} (hb : 0 < b) (hB : b ≤ B) (U : Lat g B A)
    {z s} (vz : W.VisibleSeq A z) (vs : W.VisibleSeq A s)
    (hle : shorter b (U ⊓ pin g B A z) ≤ pin g b A s) :
    R.leak g b A z s ≤ gap (pin g B A z) U - gap (pin g B A (z ⊓ s)) U := by
  apply le_trans _ (gap_telescope
    (pin_mono g (hb.trans_le hB) (vz.inf vs) vz inf_le_left) U)
  rw [← gap_pin g hb vz vs, ← shorter_pin g hb hB vz]
  apply le_trans _ (gap_shorter hb hB vz.bundle ..)
  apply gap_anti_right
  rw [shorter_sup hb hB vz.bundle, shorter_pin g hb hB (vz.inf vs)]
  exact sup_le (pin_mono g hb (vz.inf vs) vs inf_le_right) hle

 
structure Channel (R : Rotor W G) [R.Atlas] (A : W.C.Ob) (X : W.G.Cut)
    (N : ℕ) (s : ℕ → ℝ → W.G.Cut) (rate err : Profile G) : Prop where
  base : W.Visible A X
  visible (i) : W.VisibleSeq A (s i)
  cheap (i) : W.Cheap A atTop (s i)
  start : s 0 = fun _ => (W.η.ob A).full
  down (i) : s (i+1) ≤ s i
  flow (g : Germ R.rotation) : 0 < rate g.z →
    ∃ (B : ℝ) (_ : rate g.z ≤ B) (U : Lat g B A),
      gap (pin g B A (fun _ => X)) U ≤ err g.z ∧
      ∀ i < N, shorter (rate g.z) (U ⊓ pin g B A (s i)) ≤
        pin g (rate g.z) A (s (i+1))

namespace Channel
variable {N : ℕ} {s : ℕ → ℝ → W.G.Cut} {rate err : Profile G}
variable (h : R.Channel A X N s rate err)
include h

lemma total (g : Germ R.rotation)
    (z : ℕ → ℝ → W.G.Cut) (vz : ∀ i, W.VisibleSeq A (z i))
    (hle : ∀ n, z 0 n ≤ X) (hs : ∀ i, z i ≤ s i)
    (step : ∀ i, z (i+1) = z i ⊓ s (i+1))
    {L} (hL : rate.height < L) :
    rate g.z * (ulen g.U (z 0) - ulen g.U (z N)) - err g.z ≤
      ∑ i ∈ Finset.range N, R.disc g L A (z i) (s (i+1)) := by
  rcases (rate.nonneg g.z).eq_or_lt with e|hb
  · rw [← e, zero_mul]
    exact (sub_nonpos.mpr (err.nonneg _)).trans <| Finset.sum_nonneg fun i _ =>
      disc_nonneg g (rate.height_nonneg.trans_lt hL) (vz i) (h.visible _)
  obtain ⟨B,hB,U,herr,hw⟩ := h.flow g hb
  have pB := hb.trans_le hB
  let cost i := gap (pin g B A (z i)) U
  have hc : cost 0 - cost N ≤ err g.z :=
    (sub_le_self (gap (pin g B A (z 0)) U) (HeckeWeil.AR.gap_nonneg _ _)).trans
      ((gap_mono_left (pin_mono g pB (vz 0) h.base.seq hle) U).trans herr)
  apply (sub_le_sub le_rfl hc).trans
  rw [← Finset.sum_range_sub' cost,
    ← Finset.sum_range_sub' (fun i => ulen g.U (z i)), Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  apply le_trans _ (disc_mono g hb (vz i) (h.visible (i+1)) ((rate.le_height _).trans hL.le))
  dsimp only [cost]
  rw [disc, step]
  apply sub_le_sub le_rfl
  exact leak_telescope g hb hB U (vz i) (h.visible (i+1))
    ((shorter_mono g hb hB h.base.bundle
      (inf_le_inf le_rfl (pin_mono g pB (vz i) (h.visible i) (hs i)))).trans
        (hw i (Finset.mem_range.mp hi)))

lemma credit [R.Audit] [W.Metric] (a : W.Neutral A) :
    Credit W A X rate.mass (s N) err.mass where
  visible := h.visible _
  move {u y r} hu hy he p := by
    obtain ⟨L,hL⟩ := exists_gt rate.height
    let z i := y ⊓ s i
    have vz i : W.VisibleSeq A (z i) := hy.inf (h.visible _)
    have start : z 0 = y := by dsimp only [z]; rw [h.start, inf_of_le_left hy.le]
    have step i : z (i+1) = z i ⊓ s (i+1) := by
      dsimp only [z]
      rw [inf_assoc, inf_of_le_right (h.down i)]
    rw [← start] at he p
    have hf := rate.integrable.mul_const (ulen u (z 0) - ulen u (z N))
    refine Pays.chain (R := R) a hu N z (fun i => s (i+1)) (vz 0) (fun _ => h.visible _)
      (fun _ => Tendsto.mono_left (h.cheap _) hu) step (rate.height_nonneg.trans_lt hL)
      (hf.sub err.integrable) ?_ ?_ p
    · rw [integral_sub' hf err.integrable, integral_mul_const]
      exact le_rfl
    · rintro g rfl
      exact h.total g z vz he (fun _ => inf_le_right) step hL

end Channel
end Conjectures.Bsd.RadcomC08Spine.Rotor

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Drift --- -/
namespace Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Rotor

variable {W : Coh} {G : QGroup} {A : W.C.Ob}
variable {X Y U V : W.G.Cut} {q L M : ℝ}

namespace CoreAction

 
def drift (Φ : CoreAction W G) (A : W.C.Ob) (X : W.G.Cut) : ℝ → W.G.Cut :=
  fun n => Φ.tr A X (Z.tau (-n))

 
structure DriftCredit (Φ : CoreAction W G) (A : W.C.Ob) (X : W.G.Cut) (q : ℝ)
    (U : W.G.Cut) (L : ℝ) : Prop where
  core : Φ.Core A U
  credit : Credit W A X q (Φ.drift A U) L

variable {Φ : CoreAction W G} [Φ.Basic]

namespace Core

lemma drift_visible (h : Φ.Core A X) : W.VisibleSeq A (Φ.drift A X) :=
  fun _ => (h.tr _).visible

lemma drift_cheap (h : Φ.Core A X) : W.Cheap A atTop (Φ.drift A X) :=
  h.cheap.comp Z.tendsto_tau_neg_early

lemma drift_inf (h : Φ.Core A X) (k : Φ.Core A Y) :
    Φ.drift A (X ⊓ Y) = Φ.drift A X ⊓ Φ.drift A Y :=
  funext fun _ => h.tr_inf k _

lemma drift_mono (h : Φ.Core A X) (k : Φ.Core A Y) (e : X ≤ Y) :
    Φ.drift A X ≤ Φ.drift A Y :=
  fun _ => (h.tr_le_tr k _).mpr e

end Core

lemma drift_full (Φ : CoreAction W G) [Φ.Basic] (a : W.Neutral A) :
    Φ.drift A (W.η.ob A).full = fun _ => (W.η.ob A).full :=
  funext fun _ => a.tr_full Φ _

namespace DriftCredit

lemma full (a : W.Neutral A) (X q) :
    Φ.DriftCredit A X q (W.η.ob A).full 0 :=
  ⟨a.core_full Φ, by rw [drift_full Φ a]; exact Credit.full a.bundle X q⟩

lemma inf (h : Φ.DriftCredit A X q U L) (k : Φ.DriftCredit A X q V M) :
    Φ.DriftCredit A X q (U ⊓ V) (L + M) where
  core := h.core.inf k.core
  credit := by
    rw [h.core.drift_inf k.core]
    exact h.credit.inf k.credit

lemma closed (Φ : CoreAction W G) [Φ.Basic] (A X q L) :
    IsClosed {U | Φ.DriftCredit A X q U L} := by
  rw [← closure_subset_iff_isClosed]
  intro U hu
  have hc : Φ.Core A U :=
    closure_minimal (show {V | Φ.DriftCredit A X q V L} ⊆ {V | Φ.Core A V} from fun _ h => h.core) (Φ.isClosed_core A) hu
  refine ⟨hc, Credit.of_approx hc.drift_visible (fun ε hε => ?_)⟩
  obtain ⟨V,(hv : Φ.DriftCredit A X q _ L),hd⟩ := Metric.mem_closure_iff.mp hu ε hε
  exact ⟨_, hv.credit, fun _ => (hc.dist_tr hv.core _).trans_le hd.le⟩

variable [W.Metric]

omit [Φ.Basic] in
lemma of_tendsto {ι : Type*} {m : Filter ι} [m.NeBot] {f : ι → ℝ}
    (h : ∀ i, Φ.DriftCredit A X (f i) U L) (ht : Tendsto f m (𝓝 q)) :
    Φ.DriftCredit A X q U L :=
  ⟨(h (Filter.nonempty_of_neBot m).some).core,
    Credit.of_tendsto (fun i => (h i).credit) ht⟩

lemma bound (h : Φ.DriftCredit A X q U L) (hq : 0 ≤ q)
    (hy : W.Reg A Y) (he : Y ≤ X) :
    W.deg A Y + q * len Y ≤ q * len U + L := by
  have p := h.credit.move (Ultrafilter.of_le atTop) hy.visible.seq (fun _ => he)
    (Pays.const hy _ q)
  have v := hy.visible.seq.inf h.credit.visible
  apply sub_le_iff_le_add.mp
  apply (p.bound v h.core.neutral).trans
  exact mul_le_mul_of_nonneg_left (le_of_tendsto' (v.tendsto_ulen _)
    (fun _ => (len_mono inf_le_right).trans_eq (h.core.len_tr _))) hq

lemma clip (h : Φ.DriftCredit A X q U L) (hy : W.Reg A Y)
    (he : Y ≤ X) (hu : W.Clear A U) :
    W.deg A Y + q * len Y ≤ W.deg A (Y ⊓ U) + q * len (Y ⊓ U) + L := by
  have p := h.credit.move (Ultrafilter.of_le atTop) hy.visible.seq (fun _ => he)
    (Pays.const hy _ q)
  rw [show Φ.drift A U = fun _ => U from funext fun _ => hu.tr Φ _] at p
  exact sub_le_iff_le_add.mp (Pays.bound_const p (hy.inf hu.reg).visible)

end DriftCredit
end CoreAction

lemma Rotor.gain_iff {T : Kernel W G} {R : Rotor W G} [R.action.Basic] {F : Profile G} :
    R.Gain T A F X U L ↔
      R.action.DriftCredit (T.obj * A) (W.cyl T.obj A (T.ker F) X) F.comass U
        (F.comass * L) :=
  ⟨fun h => ⟨h.core, h.core.drift_visible, fun hu hy he => h.move _ hu _ hy he _⟩,
   fun h => ⟨h.core, fun _ hu _ hy he _ => h.credit.move hu hy he⟩⟩

end Conjectures.Bsd.SeedC08

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Drip --- -/
namespace Conjectures.Bsd.SeedC08.Profile
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open MeasureTheory

variable {G : QGroup} {F f P Q : Profile G}

 
def dripLoad (F Q : Profile G) : ℝ :=
  Q.mass + F.height * (kappa G).real Q.support

lemma dripLoad_nonneg (F Q : Profile G) : 0 ≤ F.dripLoad Q := add_nonneg Q.mass_nonneg (mul_nonneg F.height_nonneg measureReal_nonneg)

lemma dripLoad_zero (F : Profile G) : F.dripLoad 0 = 0 := by simp [dripLoad]

lemma sup_eq_sum_of_disjoint (h : Disjoint P Q) : P ⊔ Q = P + Q := by
  have e : (P ⊔ Q) + (P ⊓ Q) = P + Q := ext fun _ => max_add_min ..
  rwa [show P ⊓ Q = 0 from h.eq_bot, add_zero] at e

lemma dripLoad_sup (F : Profile G) (h : Disjoint P Q) :
    F.dripLoad (P ⊔ Q) = F.dripLoad P + F.dripLoad Q := by
  unfold dripLoad
  rw [support_sup, sup_eq_sum_of_disjoint h, mass_add,
    measureReal_union ((disjoint_iff_support_disjoint ..).mp h) Q.measurableSet_support
      P.isBounded_support.measure_lt_top.ne Q.isBounded_support.measure_lt_top.ne,
    mul_add, add_add_add_comm]

 
def dripRate (f : Profile G) (u : Z G) : Profile G :=
  (f.weight Z.R Z.continuous_R (fun z => z.R_pos.le)).ltv u⁻¹

lemma dripRate_apply (f : Profile G) (u θ : Z G) :
    f.dripRate u θ = (u * θ).R * f (u * θ) := by
  rw [dripRate, ltv_apply, inv_inv]
  rfl

lemma mass_dripRate (f : Profile G) (u : Z G) :
    (f.dripRate u).mass = f.comass := by
  rw [dripRate, mass_ltv]
  rfl

 
structure Drip (F f Q : Profile G) (u : Z G) (N : ℕ) (q : ℕ → Profile G) : Prop where
  pos : 0 < Q u
  start : q 0 = 0
  grow (i) : q i ≤ q (i+1)
  finish : q N = Q
  buffer (θ) : 0 < f.dripRate u θ →
    0 < F (u*θ) ∧ ∃ (B : ℝ) (H : Profile G),
      f.dripRate u θ ≤ B ∧
      B < (u*θ).R * (F (u*θ) + Q u) ∧
      H ≤ F ∧
      H.mass * B ≤ F.dripRate u θ * F.dripLoad Q ∧
      ∀ i < N, ∀ z, 0 < (q (i+1)).rt θ z →
        (q (i+1)).rt θ z + f.dripRate u θ / z.R ≤ min (H z + (q i).rt θ z) (B / z.R)

private lemma step_path (Q : Profile G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (q : ℕ → Profile G), q 0 = 0 ∧ (∀ i, q i ≤ q (i+1)) ∧ q N = Q ∧
      (∀ i < N, q (i+1) ≤ Q) ∧ (∀ i z, q (i+1) z ≤ q i z + δ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Q.height / δ)
  have hpos : (0:ℝ) < N := (div_nonneg Q.height_nonneg hδ.le).trans_lt hN
  refine ⟨N, fun i => Q.scale (i / (N : ℝ)), by simp,
    fun i => scale_mono_right _ (by gcongr; exact Nat.le_succ _),
    by simp only [div_self hpos.ne', scale_one], ?_, ?_⟩
  · intro i hi
    exact (Q.scale_mono_right (show ((i+1:ℕ):ℝ) / N ≤ 1 from
      (div_le_one hpos).mpr (by exact_mod_cast hi))).trans_eq Q.scale_one
  · intro i z
    rw [scale_apply_of_nonneg _ (by positivity), scale_apply_of_nonneg _ (by positivity),
      Nat.cast_add, Nat.cast_one, add_div, add_mul, one_div, ← div_eq_inv_mul]
    exact add_le_add le_rfl ((div_le_iff₀' hpos).mpr
      ((Q.le_height z).trans ((div_lt_iff₀ hδ).mp hN).le))

private lemma area (Q F : Profile G) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z ∈ Q.support, c ≤ Q z + F.height) :
    (kappa G).real Q.support * c ≤ F.dripLoad Q := by
  let S := step Q.support F.height
  have e : step Q.support c ≤ Q + S :=
    step_le _ fun z hz => by
      rw [add_apply, show S z = F.height from step_apply_of_mem Q.measurableSet_support
        Q.isBounded_support F.height_nonneg hz]
      exact h z hz
  have hle := mass_mono e
  dsimp only [S] at hle
  rw [dripLoad, mul_comm F.height]
  rwa [mass_step_of_nonneg Q.measurableSet_support Q.isBounded_support hc,
    mass_add, mass_step_of_nonneg Q.measurableSet_support Q.isBounded_support F.height_nonneg]
    at hle

private lemma drip_small (hf : (Profile.CompactlyBelow (f) (F))) (hl : F.Lsc) (P : Profile G) :
    ∃ ε > 0, ∀ ⦃Q : Profile G⦄, Q ≤ P → ∀ u, 0 < Q u →
      (∀ y ∈ Q.support, dist u y ≤ ε ∧ |Q u - Q y| ≤ ε) →
        ∃ N q, F.Drip f Q u N q := by
  obtain ⟨r,hr,slack⟩ := hf.slack hl
  let δ := r/3
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨d,hd',ratio⟩ := Z.exists_R_mul_le (G := G) (max f.height P.height) hd
  refine ⟨min δ d, lt_min hd hd', ?_⟩
  intro Q hQ u hu small
  obtain ⟨N,q,start,grow,finish,bnd,jump⟩ := step_path Q hd
  refine ⟨N,q,hu,start,grow,finish,?_⟩
  intro θ
  rw [dripRate_apply, dripRate_apply]
  set v := u * θ
  rw [mul_pos_iff_of_pos_left v.R_pos]
  intro hv
  
  have near y (hy : y ∈ Q.support) : dist v (y * θ) ≤ min δ d := by
    rw [show v = u * θ from rfl, dist_mul_right]
    exact (small y hy).1
  have osc y (hy : y ∈ Q.support) : Q u - Q y ≤ δ ∧ Q y - Q u ≤ δ :=
    abs_sub_le_iff.mp ((small y hy).2.trans (min_le_left ..))
  let a := f v + 2*δ
  have ha : 0 < a := by unfold a; positivity

  have le y (hy : y ∈ Q.support) : a + δ ≤ F (y * θ) := by
    rw [show a + δ = f v + r by unfold a δ; ring]
    exact slack hv ((near y hy).trans ((min_le_left ..).trans
      (by unfold δ; linarith only [hr])))
  have ha' : a < F v := (lt_add_of_pos_right _ hd).trans_le (le u (Q.mem_support.mpr hu))
  let c := a + Q u
  have hc : 0 < c := add_pos ha hu
  refine ⟨ha.trans ha', v.R * c, (step Q.support a).rt θ,
    mul_le_mul_of_nonneg_left (by dsimp only [c,a]; linarith only [hd,hu]) v.R_pos.le,
    mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le ha' le_rfl)
      v.R_pos, ?_, ?_, ?_⟩
  · rw [← rt_le_rt _ _ θ⁻¹, rt_inv_cancel]
    apply step_le
    intro y hy
    rw [rt_apply, inv_inv]
    exact (le_add_of_nonneg_right hd.le).trans (le y hy)
  · rw [mass_rt, mass_step_of_nonneg Q.measurableSet_support Q.isBounded_support ha.le]
    have harea := area Q F hc.le fun y hy => by
      dsimp only [c]
      linarith only [le y hy, (osc y hy).1, F.le_height (y*θ)]
    calc
      _ = (v.R * a) * ((kappa G).real Q.support * c) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ha'.le v.R_pos.le) harea
        (mul_nonneg measureReal_nonneg hc.le) (mul_nonneg v.R_pos.le (F.nonneg v))

  · intro i hi z
    simp only [rt_apply]
    set y := z * θ⁻¹
    intro hz
    have hq := bnd i hi y
    have hy := Q.mem_support.mpr (hz.trans_le hq)
    have n : dist v z ≤ d := by
      have e := near y hy
      rw [show y * θ = z from inv_mul_cancel_right ..] at e
      exact e.trans (min_le_right ..)
    rw [step_apply_of_mem Q.measurableSet_support Q.isBounded_support ha.le hy]
    apply le_min
    · have h1 := (div_le_iff₀' z.R_pos).mpr
        (ratio n hv.le ((f.le_height v).trans (le_max_left ..)))
      dsimp only [a]
      linarith only [jump i y, h1]
    · rw [le_div_iff₀' z.R_pos, mul_add, mul_div_cancel₀ _ z.R_pos.ne']
      have h2 := ratio ((dist_comm ..).trans_le n) hz.le
        (hq.trans ((hQ y).trans ((P.le_height y).trans (le_max_right ..))))
      apply (add_le_add h2 le_rfl).trans
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ v.R_pos.le
      dsimp only [c, a]
      linarith only [(osc y hy).2,hq]

private lemma piece_union (P : Profile G) {a b : Set (Z G)}
    (ha : MeasurableSet a) (hb : MeasurableSet b) :
    P.piece (a ∪ b) = P.piece a ⊔ P.piece b := by
  apply Profile.ext; intro z
  by_cases hx : z ∈ a <;> by_cases hy : z ∈ b <;>
    simp [piece_apply _ (ha.union hb), piece_apply _ ha, piece_apply _ hb,
      hx,hy,max_eq_left (P.nonneg z),max_eq_right (P.nonneg z)]

private lemma piece_support (P : Profile G) : P.piece P.support = P := by
  apply Profile.ext; intro z
  by_cases hz : z ∈ P.support
  · exact piece_apply_of_mem _ P.measurableSet_support hz
  · rw [piece_apply_of_notMem _ hz, eq_zero_of_notMem_support _ hz]

 
lemma drip_induction (hf : (Profile.CompactlyBelow (f) (F))) (hl : F.Lsc)
    (p : Profile G → Prop) (zero : p 0)
    (sup : ∀ P Q, Disjoint P Q → p P → p Q → p (P ⊔ Q))
    (cell : ∀ Q u N q, F.Drip f Q u N q → p Q)
    (P : Profile G) : p P := by
  obtain ⟨ε,hε,h⟩ := drip_small hf hl P
  rw [← piece_support P]
  apply cell_induction P.measurableSet_support (measurable_id.prodMk P.measurable)
    _ hε (fun a => p (P.piece a))
  · intro a b _ _ ha hb dis h1 h2
    rw [piece_union P ha hb]
    refine sup _ _ ?_ h1 h2
    rw [disjoint_iff_support_disjoint, support_piece P ha, support_piece P hb]
    exact dis.mono Set.inter_subset_left Set.inter_subset_left
  · intro a sub ha osc
    rcases a.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
    · rwa [show P.piece ∅ = 0 from ext fun _ => piece_apply_of_notMem _ (Set.notMem_empty _)]
    have e := P.piece_apply_of_mem ha hu
    have small y (hy : y ∈ (P.piece a).support) :
        dist u y ≤ ε ∧ |P.piece a u - P.piece a y| ≤ ε := by
      rw [support_piece P ha] at hy
      rw [e, P.piece_apply_of_mem ha hy.1]
      exact max_le_iff.mp (osc hu hy.1).le
    obtain ⟨N,q,d⟩ := h P.piece_le u (by rw [e]; exact P.mem_support.mp (sub hu)) small
    exact cell _ _ _ _ d
  · refine (P.isCompact_closure_support.prod
      (isCompact_Icc (a := 0) (b := P.height))).totallyBounded.subset ?_
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨subset_closure hx, P.nonneg _, P.le_height _⟩

end Conjectures.Bsd.SeedC08.Profile

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Focus --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Kernel
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology MeasureTheory Rotor

variable {W : Coh} {G : QGroup} {R : Rotor W G}
variable {T : Kernel W G} {F P Q : Profile G} {z : Z G}
variable {M Y : W.G.Cut} {ε : ℝ}

private def fee (F : Profile G) (z : Z G) (ε : ℝ) :=
  ε / 8 * z.R * F.mass

private structure Batch (T : Kernel W G) (F : Profile G) (z : Z G) (ε : ℝ) : Prop where
  lsc : F.Lsc
  thin : F.ThinAt z ε
  pos : 0 < F.mass
  mass : F.mass ≤ ε
  pay : 0 < F.comass
  small : F.comass ≤ ε * z.R
  close : |F.comass - z.R * F.mass| ≤ ε * z.R * F.mass
  reg : W.Reg T.obj (T.ker F)
  rank : len (T.ker F) = T.width - F.mass
  cost : -W.deg T.obj (T.ker F) ≤ z.R * T.width * F.mass + fee F z ε
  cash (u : ℝ) : 0 ≤ u → u ≤ T.width →
    z.R * u * F.mass ≤ F.comass * (u - F.mass) + fee F z ε
  ceiling {Y : W.G.Cut} : W.Reg T.obj Y → T.ker F ≤ Y →
    z.R * T.width * (T.width - len Y) + W.deg T.obj Y ≤ fee F z ε

 
private lemma raw (t : T.Normal R) (hw : 0 < T.width) (z : Z G) {r : ℝ} (hr : 0 < r) :
    ∃ F : Profile G, F.Lsc ∧ F.ThinAt z r ∧ 0 < F.mass ∧ W.Reg T.obj (T.ker F) ∧
      F.mass ≤ r ∧
      (z.R - r) * F.mass ≤ F.comass ∧ F.comass ≤ (z.R + r) * F.mass ∧
      -W.deg T.obj (T.ker F) ≤ T.width * F.comass + r * F.mass := by
  obtain ⟨b,hb,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((Z.continuous_R.tendsto z) (Icc_mem_nhds (sub_lt_self _ hr) (lt_add_of_pos_right _ hr)))
  let B := Metric.closedBall z b
  obtain ⟨c,hc,hc'⟩ := exists_pos_mul_lt hr ((kappa G).real B)
  let d := min (min b c) r
  obtain ⟨F,hl,ht,hp,hy,hcost⟩ := t.focus hw z d (lt_min (lt_min hb hc) hr)
  have bd : d ≤ b ∧ d ≤ c := le_min_iff.mp (min_le_left ..)
  have rd : d ≤ r := min_le_right ..
  have sub : F.support ⊆ B := (ht.mono bd.1).support_subset
  refine ⟨F, hl, ht.mono rd, hp, hy, ?_,
    F.le_comass (fun x hx => (h (sub hx)).1),
    F.comass_le (fun x hx => (h (sub hx)).2), ?_⟩
  · have hm : MeasurableSet B := measurableSet_closedBall
    have hs : Bornology.IsBounded B := Metric.isBounded_closedBall
    have he : F ≤ Profile.step B c := by
      intro x
      rcases le_or_gt (F x) 0 with hn | hn
      · exact hn.trans ((Profile.step B c).nonneg _)
      · rw [Profile.step_apply_of_mem hm hs hc.le (sub (F.mem_support.mpr hn))]
        exact (ht.le _).trans bd.2
    refine (Profile.mass_mono he).trans ?_
    rw [Profile.mass_step_of_nonneg hm hs hc.le]
    exact hc'.le
  · rw [t.unit, one_mul] at hcost
    exact hcost.trans (by gcongr)

private lemma batch [W.Metric] [R.Atlas] [R.Fuse] [R.Audit]
    (t : T.Normal R) (hw : 0 < T.width) (z : Z G)
    (he : 0 < ε) {a : ℝ} (ha : 0 < a) :
    ∃ F : Profile G, F.ThinAt z a ∧ F.mass ≤ a ∧ Batch T F z ε := by
  have hz := z.R_pos
  obtain ⟨δ,hd,hce⟩ := t.ceiling hw z (show 0 < ε / 8 by positivity)
  have low {b : ℝ} (hb : 0 < b) : ∀ᶠ r in 𝓝[>] (0:ℝ), r ≤ b :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hb)
  have small {b : ℝ} (p : ℝ) (hb : 0 < b) : ∀ᶠ r in 𝓝[>] (0:ℝ), p * r ≤ b :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul p)).eventually
      (ge_mem_nhds (by simpa using hb))
  have hq : ∀ᶠ r in 𝓝[>] (0:ℝ), r < z.R :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz)

  have h1 := mul_pos he hz
  have h2 : 0 < ε / 8 * z.R := by positivity
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  apply (eventually_const (f := 𝓝[>] (0:ℝ))).mp
  filter_upwards [pos, hq, low ha, low he, low hd, low hw, low h1, small (2*z.R) h1,
    small (T.width+1) h2, small (T.width + 2*z.R) h2]
    with r hr rq ra re rd rw' r1 r2 r3 r4
  obtain ⟨F,hl,ht,hp,hy,hm,lo,up,hcost⟩ := raw t hw z hr
  have top : F.comass ≤ 2*z.R * r :=
    up.trans (mul_le_mul (by linarith only [rq]) hm hp.le (by positivity))
  refine ⟨F, ht.mono ra, hm.trans ra,
    hl, ht.mono re, hp, hm.trans re,
    (mul_pos (sub_pos.mpr rq) hp).trans_le lo,
    top.trans r2, ?_, hy, ?_, ?_, ?_, fun {_} h => hce (ht.mono rd) (hm.trans rd) h⟩
  · rw [abs_le]
    constructor
    · linear_combination lo + F.mass * r1
    · linear_combination up + F.mass * r1
  · rw [t.len_eq, max_eq_left (sub_nonneg.mpr (hm.trans rw'))]
  · unfold fee
    linear_combination hcost + T.width * up + F.mass * r3
  · intro u hu huw
    unfold fee
    linear_combination u * lo + r * F.mass * huw + F.mass * top + F.mass * r4

 
private lemma narrow_seg [W.Metric] {A : W.C.Ob} {N : W.G.Cut} {p E : ℝ}
    (hn : W.Reg A N) (hm : W.Reg A M) (hle : N ≤ M)
    (call : ∀ X, W.Reg A X → N ≤ X → X ≤ M →
      W.deg A X ≤ W.deg A N + p * (len X - len N) + 3 * E)
    (put : W.deg A N + p * (len M - len N) ≤ W.deg A M + 2 * E) :
    (W.slope (W.cell A N M)).dev p ≤ 8 * E := by
  have seg := hn.segment hm hle
  let s := ((W.D A).onSeg N M).H p
  have gt : s ≤ W.deg A N - p * len N + 3 * E := by
    apply seg.H_le_iff.mpr
    rintro X ⟨hx,hx1,hx2⟩
    change W.deg A X - p * len X ≤ _
    linear_combination call X hx hx1 hx2
  rw [hn.slope_cell hm hle, ← SLaw.call_add_put, seg.call, seg.put]
  change s - (W.deg A N - p * len N) + (s - (W.deg A M - p * len M)) ≤ _
  linear_combination 2*gt + put

private lemma Batch.fee_pos (h : Batch T F z ε) : 0 < fee F z ε :=
  mul_pos (mul_pos (div_pos (h.pos.trans_le h.mass) (by norm_num)) z.R_pos) h.pos

variable [W.Metric] [R.GainRules]

private lemma Batch.good (h : Batch T F z ε) (t : T.Normal R)
    (hm : W.Reg T.obj M) (sup : M ⊔ T.ker F = (W.η.ob T.obj).full)
    (cost : -W.deg T.obj M ≤ fee F z ε)
    (bill : ∀ ⦃X⦄, W.Reg T.obj X → X ≤ M →
      z.R * (T.width - len M) * gap X (T.ker F) ≤
        surplus W T.obj X (T.ker F) + fee F z ε) :
    T.GoodFocus F z M ε := by
  let N := M ⊓ T.ker F
  let p := z.R * len M
  let E := fee F z ε
  have e : 0 ≤ E := h.fee_pos.le
  have fee8 : ε * z.R * F.mass = 8 * E := by unfold E fee; ring
  have hn : W.Reg T.obj N := hm.inf h.reg
  have nm : N ≤ M := inf_le_left
  have rwid : len (W.η.ob T.obj).full = T.width := t.rank_eq
  have rank : len N = len M - F.mass := by
    have v := len_val M (T.ker F)
    rw [sup, rwid, h.rank] at v
    unfold N
    linear_combination v
  have cash : p * (len M - len N) ≤ F.comass * len N + E := by
    rw [rank, sub_sub_cancel]
    exact h.cash _ (Cut.len_nonneg _) ((len_mono hm.le).trans_eq rwid)
  
  
  have call X (hx : W.Reg T.obj X) (nx : N ≤ X) (xm : X ≤ M) :
      W.deg T.obj X ≤ W.deg T.obj N + p * (len X - len N) + 3 * E := by
    have eq : X ⊓ T.ker F = N :=
      le_antisymm (inf_le_inf xm le_rfl) (le_inf nx inf_le_right)
    have b := bill hx xm
    rw [surplus, gap_eq, eq] at b
    have c := h.ceiling (hx.sup h.reg) le_sup_right
    have v := len_val X (T.ker F)
    rw [eq, h.rank] at v
    unfold p E
    linear_combination b + c + h.cost + (z.R * T.width) * v
  change -W.deg T.obj M ≤ E at cost
  refine ⟨h.lsc, h.thin, h.pos, h.mass, h.pay, h.small, h.close, h.reg, hm, rank, ?_, ?_, ?_⟩
  · rw [fee8]
    linear_combination cost + 7*e
  · rw [fee8]
    change -(8 * E) ≤ W.deg T.obj N + F.comass * len N
    linear_combination call M hm nm le_rfl + cost + cash + 3*e
  · rw [fee8]
    apply narrow_seg hn hm nm call
    have low := t.nonpos h.lsc hn inf_le_right
    change W.deg T.obj N + p * _ ≤ _
    linear_combination low + cash + cost

private lemma Batch.full (h : Batch T F z ε) (t : T.Normal R) :
    T.GoodFocus F z (W.η.ob T.obj).full ε := by
  apply h.good t t.neutral.bundle.reg_full (sup_eq_left.mpr h.reg.le)
  · rw [W.deg_full, t.neutral.eq, neg_zero]
    exact h.fee_pos.le
  · intro X hx _
    rw [show len (W.η.ob T.obj).full = T.width from t.rank_eq,
      sub_self, mul_zero, zero_mul, surplus]
    linear_combination W.supermod hx h.reg + h.fee_pos.le

variable [W.Strict] [R.Atlas] [R.Audit] [R.Fuse] [R.KernelRules]

private lemma focus_rules : R.FocusRules := by
  constructor
  · intro T t hw z ε he
    obtain ⟨F,_,_,h⟩ := batch t hw z he he
    exact ⟨F, h.full t⟩
  intro _ T P t hpw hp reg z ε he
  have hw := P.mass_nonneg.trans_lt hpw
  obtain ⟨δ,hd,b⟩ := t.billing hp z (show 0 < ε / 8 by positivity)
  obtain ⟨F,thin,mass,h⟩ := batch t hw z he (lt_min hd (sub_pos.mpr hpw))
  refine ⟨F, h.full t, ?_⟩
  have billed := b (thin.mono (min_le_left ..)) h.pos h.reg
  have sup := t.curtain_sup (P := P) (F := F)
    (by linarith only [(le_min_iff.mp mass).2])
  have code : R.action.Code T.obj (T.ker P) := ⟨t.core P, reg⟩
  have tr n : T.curtain P n = R.action.tr T.obj (T.ker P) (Z.tau (-n)) :=
    (t.tr_ker P _).symm
  have lim : Tendsto (fun n => -W.deg T.obj (T.curtain P n)) atTop (𝓝 0) := by
    have tu : Tendsto (fun n => (Z.tau (-n) : Z G).R) atTop (𝓝 0) :=
      Z.tendsto_R_early.comp Z.tendsto_tau_neg_early
    simp only [tr, Scaling.deg code]
    simpa using (tu.mul_const (W.deg T.obj (T.ker P))).neg
  filter_upwards [sup, billed, lim.eventually (ge_mem_nhds h.fee_pos)] with n hs hb hc
  refine h.good t (M := T.curtain P n) ?_ hs hc ?_
  · rw [tr]
    exact Scaling.reg code _
  · intro X hx hxle
    rw [t.curtain_len hpw.le, sub_sub_cancel]
    exact hb hx hxle

end Conjectures.Bsd.RadcomC08Spine.Kernel

namespace Conjectures.Bsd.SeedC03.C08.CoreTasks

theorem focus : Focus := by
  intro W _ G R _ _ _ _ _ _ _ _
  exact Conjectures.Bsd.RadcomC08Spine.Kernel.focus_rules

end Conjectures.Bsd.SeedC03.C08.CoreTasks

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Fuse --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Rotor.FusionProof
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Kernel Atlas Filter Topology Set

variable {G : QGroup}

lemma by_countable (D : Profile G) (p : Profile G → Prop)
    (hz : p 0) (hs : ∀ X Y, p X → p Y → p (X ⊔ Y))
    (hc : IsClosed {X | p X})
    (S : Set (Profile G)) (hS : S.Countable)
    (h : ∀ (z : Z G) (x : ℝ), 0 ≤ x → x < D z →
      ∃ X ∈ S, p X ∧ X ≤ D ∧ x < X z) :
    p D := by
  let T := {X ∈ insert 0 S | p X ∧ X ≤ D}
  obtain ⟨f, e⟩ := ((hS.insert 0).mono (show T ⊆ insert 0 S from fun _ h => h.1)).exists_eq_range
    ⟨0, mem_insert _ _, hz, bot_le⟩
  have hf n : f n ∈ T := e ▸ mem_range_self n
  let s n := (Finset.range n).sup f
  have ps n : p (s n) := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      dsimp only [s]
      rw [Finset.range_add_one, Finset.sup_insert]
      exact hs _ _ (hf n).2.1 ih
  have hle n : s n ≤ D := Finset.sup_le fun _ _ => (hf _).2.2
  suffices t : Tendsto s atTop (𝓝 D) from hc.mem_of_tendsto t (.of_forall ps)
  apply D.tendsto_of_dominated D hle
  intro z
  refine tendsto_order.mpr ⟨?_, fun _ hx => .of_forall fun n => (hle n z).trans_lt hx⟩
  intro x hx
  rcases lt_or_ge x 0 with h0|h0
  · exact .of_forall fun n => h0.trans_le ((s n).nonneg z)
  obtain ⟨X, hm, hp, hl, hz⟩ := h z x h0 hx
  obtain ⟨i, rfl⟩ : X ∈ range f := e ▸ (show X ∈ T from ⟨mem_insert_of_mem _ hm, hp, hl⟩)
  filter_upwards [eventually_gt_atTop i] with n hn
  exact hz.trans_le ((show f i ≤ s n from Finset.le_sup (Finset.mem_range.mpr hn)) z)

lemma rat_split (s : ℚ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 ≤ (s : ℝ)) (hlt : (s : ℝ) < p + q) :
    ∃ a t : ℚ, (a : ℝ) ∈ Icc 0 p ∧ (t : ℝ) ∈ Icc 0 q ∧ (a : ℝ) + t = s := by
  rcases le_or_gt (s : ℝ) p with h|h
  · exact ⟨s, 0, ⟨hs,h⟩, by simpa, by simp⟩
  rcases le_or_gt (s : ℝ) q with k|k
  · exact ⟨0, s, by simpa, ⟨hs,k⟩, by simp⟩
  obtain ⟨a, h1, h2⟩ := exists_rat_btwn (sub_lt_iff_lt_add.mpr hlt)
  refine ⟨a, s-a, ⟨(sub_nonneg.mpr k.le).trans h1.le, h2.le⟩, ?_, by simp⟩
  rw [Rat.cast_sub]
  exact ⟨sub_nonneg.mpr (h2.trans h).le, sub_le_comm.mp h1.le⟩

lemma rat_band (z s r L b η : ℝ) (hη : 0 < η)
    (h1 : r + b / Real.exp z < s) (h2 : s < L / Real.exp z) :
    ∃ l u : ℚ, z ∈ Ioo (l : ℝ) u ∧ (u : ℝ) - l < η ∧
      Real.exp u * s ≤ L ∧ r + b / Real.exp l ≤ s := by
  have c2 : Continuous fun y => L / Real.exp y :=
    continuous_const.div Real.continuous_exp fun _ => (Real.exp_pos _).ne'
  have H : ∀ᶠ y in 𝓝 z, s < L / Real.exp y ∧ y < η + z :=
    (c2.continuousAt.eventually (lt_mem_nhds h2)).and
      (gt_mem_nhds (lt_add_of_pos_left z hη))
  obtain ⟨_, _, ⟨ha,hb⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp H
  obtain ⟨u, hu, hu'⟩ := exists_rat_btwn hb
  obtain ⟨hu2, huη⟩ := sub ⟨ha.trans hu,hu'⟩
  have c1 : Continuous fun y => r + b / Real.exp y :=
    continuous_const.add (continuous_const.div Real.continuous_exp fun _ => (Real.exp_pos _).ne')
  have H' : ∀ᶠ y in 𝓝 z, r + b / Real.exp y < s ∧ ↑u < η + y :=
    (c1.continuousAt.eventually (gt_mem_nhds h1)).and
      ((continuous_const.add continuous_id').continuousAt.eventually (lt_mem_nhds huη))
  obtain ⟨_, _, ⟨ha,hb⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp H'
  obtain ⟨l, hl', hl⟩ := exists_rat_btwn ha
  obtain ⟨hl1, hlη⟩ := sub ⟨hl',hl.trans hb⟩
  refine ⟨l, u, ⟨hl,hu⟩, sub_lt_iff_lt_add.mpr hlη, ?_, hl1.le⟩
  rw [mul_comm]
  exact (le_div_iff₀ (Real.exp_pos _)).mp hu2.le

def cell (P Q D : Profile G) (l u a t r : ℝ) : Set (Z G) :=
  {z | z.t ∈ Ioo l u ∧ a ≤ P z ∧ t ≤ Q z ∧ r ≤ D z}

lemma cell_meas (P Q D : Profile G) (l u a t r : ℝ) :
    MeasurableSet (cell P Q D l u a t r) :=
  (measurableSet_Ioo.preimage Z.continuous_t.measurable).inter <|
    (measurableSet_le measurable_const P.measurable).inter <|
      (measurableSet_le measurable_const Q.measurable).inter
        (measurableSet_le measurable_const D.measurable)

variable {W : Coh} {T : Kernel W G} {R : Rotor W G} [R.Atlas] [R.Audit]

theorem fusion (h : T.Input R) (g : Germ R.rotation)
    (P Q D : Profile G) (L b : ℝ) (hb : 0 < b) (hl : b ≤ L)
    (hd : ∀ z, 0 < D z → D z + b / z.R ≤ min (P z + Q z) (L / z.R)) :
    T.Fusion R g P Q D L b := by
  rw [h.fusion_iff g hb hl]
  let steps : ℚ × ℚ × ℚ × ℚ × ℚ → Profile G := fun (l,u,a,t,r) =>
    Profile.step (cell P Q D l u a t r) r
  refine by_countable D (fun X => shorter b (T.high g L P ⊓ T.low g L Q)
      ≤ T.high g b X ⊓ T.low g b X) ?_ ?_ ?_ (range steps) (countable_range _) ?_
  · rw [h.high_zero g hb, h.low_zero g hb, inf_idem]
    exact le_top
  · intro X Y hX hY
    rw [h.high_sup g hb, h.low_sup g hb, inf_inf_inf_comm]
    exact le_inf hX hY
  · exact isClosed_le continuous_const ((h.continuous_high g hb).inf (h.continuous_low g hb))
  intro z x hx hxz
  let M := max (D z) (max (P z) (Q z))
  have hD : 0 < D z := hx.trans_lt hxz
  have dm : D z ≤ M := le_max_left ..
  obtain ⟨η, hη, interp⟩ := h.interpolation g M (hD.trans_le dm)
  obtain ⟨r, xr, rd⟩ := exists_rat_btwn hxz
  have rp := hx.trans_lt xr
  obtain ⟨s, h1, h2⟩ := exists_rat_btwn ((add_lt_add_left rd (b / z.R)).trans_le (hd z hD))
  have sp := (add_pos rp (div_pos hb z.R_pos)).trans h1
  obtain ⟨a, t, ha, ht, heq⟩ :=
    rat_split s _ _ (P.nonneg z) (Q.nonneg z) sp.le (lt_min_iff.mp h2).1
  obtain ⟨l, u, hz, width, upper, lower⟩ :=
    rat_band z.t s r L b η hη h1 (lt_min_iff.mp h2).2
  let V := cell P Q D l u a t r
  have hzV : z ∈ V := ⟨hz, ha.2, ht.2, rd.le⟩
  have hm : MeasurableSet V := cell_meas ..
  have hbdd : Bornology.IsBounded V :=
    D.isBounded_support.subset fun _ hv => D.mem_support.mpr (rp.trans_le hv.2.2.2)
  refine ⟨Profile.step V r, ⟨(l,u,a,t,r),rfl⟩, ?_, D.step_le (fun _ hv => hv.2.2.2), ?_⟩
  swap
  · rwa [Profile.step_apply_of_mem hm hbdd rp.le hzV]
  have pm : P z ≤ M := le_sup_of_le_right le_sup_left
  have qm : Q z ≤ M := le_sup_of_le_right le_sup_right
  have e := interp _ _ (hz.1.trans hz.2) width V hm (fun _ hv => hv.1) a t r L b
    ⟨ha.1, ha.2.trans pm⟩ ⟨ht.1, ht.2.trans qm⟩ ⟨rp.le, rd.le.trans dm⟩ hb hl
    (by rwa [heq]) (by rwa [heq])
  refine le_trans (shorter_mono g hb hl h.neutral.bundle ?_) ((h.fusion_iff g hb hl).mp e)
  exact inf_le_inf (h.high_anti g (hb.trans_le hl) (P.step_le fun _ hv => hv.2.1))
    (h.low_anti g (hb.trans_le hl) (Q.step_le fun _ hv => hv.2.2.1))

theorem provide : C08.CoreTasks.Fuse := by
  intro W _ G R _ _ _
  constructor
  intro g T P Q D L b h
  exact fusion h g P Q D L b

end Conjectures.Bsd.RadcomC08Spine.Rotor.FusionProof

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Gain --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Rotor.GainProof
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Atlas CoreAction

variable {W : Coh} {G : QGroup} {R : Rotor W G}
variable {T : Kernel W G} {A : W.C.Ob}
variable {F f P Q : Profile G} {X Y : W.G.Cut} {D : ℝ}

lemma subagree (h : R.Agree A F Q X Y D) (hle : P ≤ Q) :
    R.Agree A F P X Y D where
  visible := h.visible
  core := h.core
  nonneg := h.nonneg
  bound g u b hp hf hb hd := h.bound g u b (hp.trans_le (hle u)) hf hb
    (hd.trans_le (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hle u)) (u*g.z).R_pos.le))

variable [W.Core] [R.ActionRules] [R.KernelRules]
variable (t : T.Normal R)
include t

lemma drift_cyl (y : R.action.Core A Y) (g : Germ R.rotation) (P : Profile G) :
    R.action.drift (T.obj * A) (W.cyl T.obj A (T.ker P) Y) =
      cylSeq W T.obj A (T.sweep g (P.rt g.z)) (R.action.drift A Y) := by
  rw [T.sweep_rt]
  funext n
  rw [drift, (t.toInput.core P).tr_cyl y, t.toInput.tr_ker]
  rfl

variable [R.Atlas] [R.Passage]

omit [R.KernelRules] in
 
lemma gap_buffer (y : R.action.Core A Y) (g : Germ R.rotation)
    (vx : W.Visible A X) {H : Profile G} (hle : H ≤ F)
    {B : ℝ} (hb : 0 < B)
    (hm : R.leak g B A (fun _ => X) (R.action.drift A Y) ≤ B * D) :
    gap (pin g B (T.obj * A) (fun _ => W.cyl T.obj A (T.ker F) X))
        (pin g B (T.obj * A) (cylSeq W T.obj A (fun _ => T.ker H) (R.action.drift A Y)))
      ≤ H.mass * B * D := by
  have f := (t.visible F).seq
  have p := (t.visible H).seq
  apply (gap_mono_left (pin_mono g hb (f.cyl vx.seq) (p.cyl vx.seq)
    (fun _ => Coh.cyl_mono _ _ (t.ker_anti hle) le_rfl)) _).trans
  rw [gap_pin g hb (p.cyl vx.seq) (p.cyl y.drift_visible),
    Passage.leak_cyl_left g hb p vx.seq y.drift_visible, mul_assoc,
    ulen_const, t.rank_eq, t.len_eq]
  exact mul_le_mul (sub_le_comm.mp (le_max_left ..)) hm
    (leak_nonneg g hb vx.seq y.drift_visible) H.mass_nonneg

variable [R.Fuse]

 
lemma transition (y : R.action.Core A Y) (g : Germ R.rotation)
    {b B : ℝ} (hb : 0 < b) (hB : b ≤ B)
    {H : Profile G}
    (hf : ∀ z, 0 < Q.rt g.z z →
      Q.rt g.z z + b / z.R ≤ min (H z + P.rt g.z z) (B / z.R)) :
    shorter b
        (pin g B (T.obj * A) (cylSeq W T.obj A (fun _ => T.ker H) (R.action.drift A Y)) ⊓
        pin g B (T.obj * A) (R.action.drift (T.obj * A) (W.cyl T.obj A (T.ker P) Y))) ≤
      pin g b (T.obj * A) (R.action.drift (T.obj * A) (W.cyl T.obj A (T.ker Q) Y)) := by
  rw [drift_cyl t y g P, drift_cyl t y g Q]
  have h := Fuse.fusion g _ _ _ t.toInput hb hB hf
  rw [T.fusion_iff_relay] at h
  have vh := (t.visible H).seq
  have vq := (t.visible (Q.rt g.z)).seq
  have v1 := t.visible_sweep g (P.rt g.z)
  have v2 := t.visible_sweep g (Q.rt g.z)
  have v := y.drift_visible
  have h' := Passage.relay_cyl_right hb hB vh v1 vq v2 v h
  rw [relay_iff g hb hB (vh.cyl v) (v1.cyl v) (vq.cyl v) (v2.cyl v)] at h'
  exact h'.trans inf_le_right

lemma channel (h : R.Agree A F Q X Y D)
    {u : Z G} {N : ℕ} {q : ℕ → Profile G} (d : F.Drip f Q u N q) :
    R.Channel (T.obj * A) (W.cyl T.obj A (T.ker F) X) N
      (fun i => R.action.drift (T.obj * A) (W.cyl T.obj A (T.ker (q i)) Y))
      (f.dripRate u) ((F.dripRate u).scale (D * F.dripLoad Q)) where
  base := ((t.visible F).seq.cyl h.visible.seq) 0
  visible _ := ((t.toInput.core _).cyl h.core).drift_visible
  cheap _ := ((t.toInput.core _).cyl h.core).drift_cheap
  start := by
    rw [d.start, t.ker_zero, Coh.cyl_full_left _ h.core.le]
    exact drift_full _ (t.neutral.mul h.core.neutral)
  down i := ((t.toInput.core _).cyl h.core).drift_mono ((t.toInput.core _).cyl h.core)
    (Coh.cyl_mono _ _ (t.ker_anti (d.grow i)) le_rfl)
  flow g hb := by
    obtain ⟨hv,B,H,hB,hlt,hle,area,step⟩ := d.buffer g.z hb
    have hg := gap_buffer t h.core g h.visible hle (hb.trans_le hB)
      (h.bound g u B d.pos hv (hb.trans_le hB) hlt)
    refine ⟨B,hB,_,hg.trans ?_, fun i hi => transition t h.core g hb hB (step i hi)⟩
    rw [Profile.scale_apply_of_nonneg _ (mul_nonneg h.nonneg (F.dripLoad_nonneg Q))]
    exact (mul_le_mul_of_nonneg_right area h.nonneg).trans_eq (by ring)

variable [R.Audit]
open scoped Profile

lemma inner (hf : (Profile.CompactlyBelow (f) (F))) (hl : F.Lsc) (P : Profile G) :
    R.Agree A F P X Y D →
      R.action.DriftCredit (T.obj * A) (W.cyl T.obj A (T.ker F) X) f.comass
        (W.cyl T.obj A (T.ker P) Y) (F.comass * (D * F.dripLoad P)) := by
  revert P
  refine Profile.drip_induction hf hl _ ?_ ?_ ?_
  · intro h
    rw [t.ker_zero, Coh.cyl_full_left _ h.core.le, Profile.dripLoad_zero, mul_zero, mul_zero]
    exact .full (t.neutral.mul h.core.neutral) _ _
  · intro P Q hd kp kq h
    rw [t.ker_sup, Coh.cyl_inf_left (t.ker_le _) (t.ker_le _) h.core.le,
      Profile.dripLoad_sup F hd, mul_add, mul_add]
    exact (kp (subagree h le_sup_left)).inf (kq (subagree h le_sup_right))
  · intro Q u N q d h
    refine ⟨(t.toInput.core Q).cyl h.core, ?_⟩
    have c := (channel t h d).credit (t.neutral.mul h.core.neutral)
    rwa [d.finish, Profile.mass_dripRate,
      Profile.mass_scale_of_nonneg _ (mul_nonneg h.nonneg (F.dripLoad_nonneg Q)),
      Profile.mass_dripRate, mul_comm] at c

lemma gain (h : R.Agree A F P X Y D) (hl : F.Lsc) :
    R.Gain T A F X (W.cyl T.obj A (T.ker P) Y) (D * F.dripLoad P) := by
  rw [Conjectures.Bsd.SeedC08.Rotor.gain_iff]
  obtain ⟨p,hp⟩ := hl.exhaust
  apply DriftCredit.of_tendsto (m := atTop) (fun i => inner t (hp.below i) hl P h)
  exact (Profile.continuousOn_comass F.isBounded_support (x := F) (Set.Subset.refl _)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hp.tendsto, .of_forall fun i =>
      Profile.support_mono (hp.below i).le⟩)

lemma nonpos (hl : F.Lsc) (hy : W.Reg T.obj Y) (hle : Y ≤ T.ker F) :
    W.deg T.obj Y + F.comass * len Y ≤ 0 := by
  obtain ⟨P,-,hm⟩ := Conjectures.Bsd.SeedC03.ST.exists_profile_mass G t.width_nonneg
  have d := Conjectures.Bsd.SeedC08.Rotor.gain_iff.mp (gain t
    ((W.neutral_one.core_bot R.action).agree_len W.neutral_one.bundle.visible_bot F P) hl)
  simp only [mul_one, Coh.cyl_bot_right, W.η.ob_one, Ob.full_one, (t.ker_eq_bot P).mpr hm.ge,
    Cut.len_bot, zero_mul, mul_zero] at d
  simpa using d.bound F.comass_nonneg hy hle

omit t

theorem provide : C08.CoreTasks.Gain := by
  intro W _ G R _ _ _ _ _ _ _
  exact {
    gain h t := gain t h
    gain_full t a _ _ := by
      rw [Conjectures.Bsd.SeedC08.Rotor.gain_iff, mul_zero]
      exact .full (t.neutral.mul a) _ _
    inf h k := by
      rw [Conjectures.Bsd.SeedC08.Rotor.gain_iff, mul_add]
      exact (Conjectures.Bsd.SeedC08.Rotor.gain_iff.mp h).inf (Conjectures.Bsd.SeedC08.Rotor.gain_iff.mp k)
    gain_closed _ _ _ _ _ := by
      simp only [Conjectures.Bsd.SeedC08.Rotor.gain_iff]
      exact DriftCredit.closed ..
    bound {T A F _ _ _ _} h hy e := by
      rw [mul_add]
      exact (Conjectures.Bsd.SeedC08.Rotor.gain_iff.mp h).bound F.comass_nonneg hy e
    clip h hy e c := by
      rw [mul_add, ← add_assoc]
      exact (Conjectures.Bsd.SeedC08.Rotor.gain_iff.mp h).clip hy e c
    nonpos t := nonpos t
  }

end Conjectures.Bsd.RadcomC08Spine.Rotor.GainProof

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernels --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Rotor.KernelProof
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Coh Kernel Atlas Filter Topology

variable {W : Coh} {G : QGroup} {R : Rotor W G}
variable {T : Kernel W G}

section Operations
variable {A B : W.C.Ob} {f : W.G.Arr}

lemma transform (h : T.Input R) {S : Kernel W G} {d : ℝ}
    (basic : S.Basic) (hw : S.width = T.width) (hr : S.ρ = T.ρ * d) (hd : 0 ≤ d)
    (reg : ∀ P, W.Reg T.obj (T.ker P) → W.Reg S.obj (S.ker P))
    (deg : ∀ P, W.Reg T.obj (T.ker P) → W.deg T.obj (T.ker P) * d ≤ W.deg S.obj (S.ker P))
    (cheap : ∀ P : Profile G, W.Cheap S.obj atTop (fun n => S.ker (P.rt (Z.tau (-n)))))
    (fusion : ∀ g P Q D L b, 0 < b → b ≤ L →
      R.Relay g L b T.obj (fun _ => T.ker P) (T.sweep g Q)
        (fun _ => T.ker D) (T.sweep g D) →
      R.Relay g L b S.obj (fun _ => S.ker P) (S.sweep g Q)
        (fun _ => S.ker D) (S.sweep g D)) :
    S.Input R where
  toBasic := basic
  interpolation := by
    intro g M hM
    obtain ⟨η, hη, interp⟩ := h.interpolation g M hM
    refine ⟨η,hη,?_⟩
    intro l u hlu he V hm hv a t r B b ha ht hr hb hl h1 h2
    rw [S.fusion_iff_relay]
    apply fusion _ _ _ _ _ _ hb hl
    rw [← T.fusion_iff_relay]
    exact interp l u hlu he V hm hv a t r B b ha ht hr hb hl h1 h2
  cheap := cheap
  dense := h.dense.mono (show {P | P.Lsc ∧ W.Reg T.obj (T.ker P)} ⊆ {P | P.Lsc ∧ W.Reg S.obj (S.ker P)} from fun _ hm => ⟨hm.1, reg _ hm.2⟩)
  focus := by
    intro hw' z ε hε
    rw [hw] at hw'
    obtain ⟨F, hl, ht, hm, hk, hd'⟩ := h.focus hw' z ε hε
    refine ⟨F, hl, ht, hm, reg F hk, (neg_le_neg (deg F hk)).trans ?_⟩
    rw [← neg_mul, hr, hw, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hd' hd

variable [W.Strict] [R.Passage]

lemma map (h : T.Input R) (i : W.Integral T.obj B f) (iso : f.Iso) (bn : W.Neutral B) :
    (T.map B f).Input R := by
  refine transform h (d := 1) ?_ rfl (mul_one _).symm zero_le_one (fun _ => i.reg_map)
    (fun _ hp => by rw [mul_one]; exact h.neutral.le_deg_map hp i)
    (fun P => (h.cheap P).map i h.neutral bn) ?_
  · have e := iso.rk_eq
    rw [i.on.src, i.on.tgt] at e
    refine ⟨bn, h.width_nonneg, h.ρ_pos, e.symm.trans h.rank,
      fun P => i.visible_map (h.visible P), ?_, ?_⟩
    · intro P Q
      rw [map_ker, h.ker_sup, iso.mono.map_inf]
      rfl
    · intro P
      exact (iso.mono.len_map (by rw [i.on.src]; exact h.ker_le _)).trans (h.len_ker P)
  · intro g P Q D _ _ hb hl
    exact Passage.relay_map hb hl h.neutral bn i iso.mono
      (h.visible _).seq (h.visible_sweep g _) (h.visible _).seq (h.visible_sweep g _)

lemma tag (h : T.Input R) (r : ℝ) : (T.tag r).Input R :=
  map h (W.isom_enter h.neutral.bundle r).toIntegral (Ob.iso_enter ..)
    (h.neutral.of_iso (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (T.obj.iso_enter r))

variable [W.Metric] [W.TensorCompat]

lemma amplifyRight (h : T.Input R) (a : W.Neutral A) (ha : 0 < W.r A) :
    (T.amplifyRight A).Input R := by
  refine transform h (d := W.r A) ?_ rfl rfl ha.le
    (fun _ hp => hp.mul a.bundle.reg_full) ?_
    (fun P => (h.cheap P).mul_full h.neutral a) ?_
  · refine ⟨h.neutral.mul a, h.width_nonneg, mul_pos h.ρ_pos ha, ?_,
      fun P => (h.visible P).mul a.bundle.visible_full, ?_, ?_⟩
    · rw [amplifyRight_obj, W.r_mul, h.rank, mul_right_comm]
      rfl
    · intro P Q
      have eq := Coh.cyl_inf_left (h.ker_le P) (h.ker_le Q) (B := A) bot_le
      simp only [Coh.cyl_bot_right] at eq
      rw [amplifyRight_ker, h.ker_sup]
      exact eq
    · intro P
      rw [amplifyRight_ker, Cut.len_mul (h.ker_le _) le_rfl, h.len_ker, mul_right_comm]
      rfl
  · intro P hp
    rw [amplifyRight_obj, amplifyRight_ker, hp.deg_mul_full a.bundle,
      a.eq, mul_zero, zero_add]
  · intro g P Q D _ _ hb hl hr
    have e := Passage.relay_cyl_right hb hl (h.visible _).seq (h.visible_sweep g _)
      (h.visible _).seq (h.visible_sweep g _) a.bundle.visible_bot.seq hr
    unfold cylSeq at e
    simp only [Coh.cyl_bot_right] at e
    exact e

lemma amplify (h : T.Input R) (a : W.Neutral A) (ha : 0 < W.r A) :
    (T.amplify A).Input R := by
  have e : (T.amplifyRight A).map (A * T.obj) ((W.η.ob T.obj).swap (W.η.ob A)) =
      T.amplify A :=
    Kernel.ext rfl (funext fun P => Ob.map_swap_mul (h.ker_le P) le_rfl) rfl (mul_comm ..)
  rw [← e]
  exact map (amplifyRight h a ha) (W.isom_swap h.neutral.bundle a.bundle).toIntegral
    (Ob.iso_swap ..) (a.mul h.neutral)

end Operations

 

lemma shaving (h : T.Input R) (P : Profile G) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : Z G) (b : ℝ), b ≤ δ * z.R →
      ∃ D : Profile G,
        (∀ u, 0 < D u → D u + b / u.R ≤ P.rt z u) ∧
        gap (T.ker D) (T.ker (P.rt z)) ≤ ε := by
  let Q : Profile G := (Profile.step P.support 1).weight (fun x => x.R⁻¹)
    (Z.continuous_R.inv₀ fun _ => (Z.R_pos _).ne') (fun x => inv_nonneg.mpr x.R_pos.le)
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε (T.ρ * Q.mass)
  refine ⟨δ, hδ, ?_⟩
  intro z b hb
  refine ⟨(P - Q.scale δ).rt z, ?_, ?_⟩
  · intro u hu
    rw [Profile.rt_apply, Profile.sub_apply] at hu ⊢
    have hx := (lt_max_iff.mp hu).resolve_right (lt_irrefl _)
    have hp := (Q.scale δ).nonneg _ |>.trans_lt (sub_pos.mp hx)
    have eq : Q (u * z⁻¹) = z.R / u.R := by
      change (u * z⁻¹).R⁻¹ * Profile.step P.support 1 (u * z⁻¹) = _
      rw [Profile.step_apply_of_mem P.measurableSet_support P.isBounded_support
          zero_le_one (P.mem_support.mpr hp), mul_one, Z.R_mul, Z.R_inv,
          mul_inv_rev, inv_inv, div_eq_mul_inv]
    rw [max_eq_left hx.le, Profile.rt_apply, Q.scale_apply_of_nonneg hδ.le,
        eq, ← mul_div_assoc, sub_add_eq_add_sub, sub_le_iff_le_add]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hb u.R_pos.le)
  · refine (h.gap_ker_le ..).trans ?_
    rw [← Profile.rt_sub, Profile.mass_rt]
    refine (mul_le_mul_of_nonneg_left (Profile.mass_mono tsub_tsub_le) h.ρ_pos.le).trans ?_
    rw [Q.mass_scale_of_nonneg hδ.le, mul_comm δ, ← mul_assoc]
    exact small.le

variable [R.Atlas] [R.Audit] [R.Fuse]

lemma orbit (h : T.Input R) (P : Profile G) :
    R.action.Orbit T.obj (fun z => T.ker (P.rt z)) := by
  refine ⟨h.neutral, fun _ => h.visible _,
    h.continuous_ker.comp (Profile.continuous_rt continuous_const continuous_id'), ?_, ?_⟩
  · intro u
    simp only [← Profile.rt_rt]
    exact h.cheap _
  · intro ε hε
    obtain ⟨δ, hp, hd⟩ := shaving h P _ (half_pos hε)
    refine ⟨δ, hp, ?_⟩
    intro g z b hb hz
    have e : (fun n => T.ker (P.rt (z * g.z⁻¹ * Z.tau (-n)))) = T.sweep g (P.rt z) := by
      funext n
      rw [sweep, Profile.rt_rt, mul_assoc]
    rw [e, miss, ← gap_pin g hb (h.visible _).seq (h.visible_sweep g _),
        ← gap_pin g hb (h.visible_sweep g _) (h.visible _).seq]
    obtain ⟨D, hD, hd⟩ := hd z b hz
    refine (add_le_add (gap_mono_left (h.high_le_low g hb hD) (T.low g b (P.rt z)))
      (gap_mono_left (h.low_le_high g hb hD) (T.high g b (P.rt z)))).trans ?_
    rw [h.gap_low g hb, h.gap_high g hb, ← mul_add, mul_comm]
    exact mul_le_mul_of_nonneg_right ((add_le_add hd hd).trans_eq (add_halves _)) hb.le

lemma collapse (h : T.Input R) (M P : Profile G) :
    R.Collapse T.obj (fun n => T.ker M ⊓ T.ker (P.rt (Z.tau (-n)))) (T.ker (M + P)) := by
  let x (n : ℝ) := T.ker M ⊓ T.ker (P.rt (Z.tau (-n)))
  have hx : W.VisibleSeq T.obj x := fun _ => (h.visible _).inf (h.visible _)
  refine ⟨hx, h.visible _, ?_⟩
  intro g hg
  have hs : x ≤ T.sweep g P := by
    intro n
    rw [sweep, hg, inv_one, one_mul]
    exact inf_le_right
  refine tendsto_order.mpr ⟨fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    exact ht.trans_le (div_nonneg (leak_nonneg g hb hx (h.visible _).seq) hb.le)
  · obtain ⟨δ, hp, hd⟩ := shaving h (M+P) _ (half_pos ht)
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hp)] with b (hb : 0 < b) (hb' : b < δ)
    obtain ⟨D, hD, hd⟩ := hd 1 b (by simpa using hb'.le)
    simp only [Profile.rt_one, Profile.add_apply] at hD hd
    have hf := (h.fuse_seq g hb hD hx (fun _ => inf_le_left) hs).trans inf_le_left
    rw [← gap_pin g hb hx (h.visible _).seq, div_lt_iff₀ hb]
    refine (gap_mono_left hf (T.high g b (M+P))).trans_lt ?_
    rw [h.gap_high g hb, mul_comm]
    exact mul_lt_mul_of_pos_right (hd.trans_lt (half_lt_self ht)) hb

lemma core (h : T.Input R) (P : Profile G) :
    R.action.Core T.obj (T.ker P) :=
  ⟨_, orbit h P, by simp⟩

variable [R.ActionRules]

lemma tr (h : T.Input R) (P : Profile G) (z : Z G) :
    R.action.tr T.obj (T.ker P) z = T.ker (P.rt z) := by
  letI : R.action.Basic := ActionRules.basic
  exact (orbit h P).tr_eq (by simp) z

lemma agree (h : T.Input R) {F P D Q : Profile G}
    (hd : ∀ (θ x y : Z G), 0 < P x → 0 < F (x * θ) → 0 < Q y →
      (x * θ).R * (F (x * θ) + P x) + (y * θ).R * Q y ≤ (y * θ).R * D (y * θ)) :
    R.Agree T.obj F P (T.ker D) (T.ker Q) 0 := by
  refine ⟨h.visible _, core h Q, le_rfl, ?_⟩
  intro g u b hp hf hb hl
  simp only [tr h]
  rw [← T.sweep_rt g Q, ← gap_pin g hb (h.visible _).seq (h.visible_sweep g _), mul_zero]
  refine (gap_of_le (h.high_le_low g hb ?_)).le
  intro z hz
  have e := hd _ _ (z * g.z⁻¹) hp hf hz
  rw [inv_mul_cancel_right] at e
  rw [Profile.rt_apply, ← mul_le_mul_iff_right₀ z.R_pos, mul_add, mul_div_cancel₀ _ z.R_pos.ne', add_comm]
  exact (add_le_add hl.le le_rfl).trans e

theorem provide : C08.CoreTasks.Kernels := by
  intro W _ G R _ _ _ _ _ _
  exact ⟨amplify, amplifyRight, map, tag, core, tr, collapse, fun h => agree h⟩

end Conjectures.Bsd.RadcomC08Spine.Rotor.KernelProof

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Passage --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Rotor
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

variable {W : Coh} {G : QGroup} (R : Rotor W G)
variable {A B : W.C.Ob} {X Y X' Y' : W.G.Cut}

 
structure Context (A B : W.C.Ob) (f : W.G.Cut → W.G.Cut) (d : ℝ) where
  act : R.base.good → ℝ → W.C.Cut → W.C.Cut
  specialize (p) {b X} : 0 < b → W.Visible A X →
    R.spec p b B (f X) = act p b (R.spec p b A X)
  meet (p) {b U V} : 0 < b → U ≤ (R.strip p b A).full → V ≤ (R.strip p b A).full →
    act p b (U ⊓ V) = act p b U ⊓ act p b V
  down (p) {b L U} : 0 < b → b ≤ L → U ≤ (R.strip p L A).full →
    (R.down p L b B).map (act p L U) = act p b ((R.down p L b A).map U)
  scale (p ω) {b U V} : 0 < b → U ≤ (R.strip p b A).full → V ≤ (R.strip p b A).full →
    (R.eval p ω).gap (act p b U) (act p b V) = (R.eval p ω).gap U V * d

variable [W.Strict] [R.Law] {b L : ℝ}

namespace Context
variable {R} {f : W.G.Cut → W.G.Cut} {d : ℝ}
variable (C : R.Context A B f d)

lemma two (p) (hb : 0 < b) (hx : W.Visible A X) (hy : W.Visible A Y) :
    R.spec p b B (f X) ⊓ R.spec p b B (f Y) =
      C.act p b (R.spec p b A X ⊓ R.spec p b A Y) := by
  rw [C.specialize p hb hx, C.specialize p hb hy]
  exact (C.meet p hb (R.spec_le p hb hx) (R.spec_le p hb hy)).symm

include C

lemma drop (s) (hb : 0 < b) (hx : W.Visible A X) (hy : W.Visible A Y) :
    R.dropObs s b B (f X) (f Y) = R.dropObs s b A X Y * d := by
  rw [dropObs, C.specialize _ hb hx, C.specialize _ hb hy,
      C.scale _ _ hb (R.spec_le _ hb hx) (R.spec_le _ hb hy), dropObs]
  ring

lemma relay (s) (hb : 0 < b) (hl : b ≤ L)
    (hx : W.Visible A X) (hy : W.Visible A Y)
    (hx' : W.Visible A X') (hy' : W.Visible A Y') :
    R.relayObs s L b B (f X) (f Y) (f X') (f Y') = R.relayObs s L b A X Y X' Y' * d := by
  have hm := hb.trans_le hl
  have hmap U : (R.down s.1 L b A).map U ≤ (R.strip s.1 b A).full := by
    rw [← (R.down_on _ hb hl _).tgt]
    exact Arr.map_le_full _ _
  rw [relayObs, C.two _ hm hx hy, C.two _ hb hx' hy',
      C.down _ hb hl (inf_le_left.trans (R.spec_le _ hm hx)),
      C.scale _ _ hb (hmap _) (inf_le_left.trans (R.spec_le _ hb hx')), relayObs]
  ring

end Context

variable {x y x' y' : ℝ → W.G.Cut}

lemma leak_context
    (g : Germ R.rotation) (hb : 0 < b) (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y)
    {f : ℝ → W.G.Cut → W.G.Cut} {d : ℝ → ℝ} (c : ∀ n, R.Context A B (f n) (d n))
    {d₀ : ℝ} (hd : Tendsto d g.U (𝓝 d₀)) :
    R.leak g b B (fun n => f n (x n)) (fun n => f n (y n)) = R.leak g b A x y * d₀ := by
  unfold leak
  refine Tendsto.limUnder_eq (((R.tendsto_dropObs hb g hx hy).mul (hd.comp g.tendsto_U)).congr' ?_)
  exact .of_forall fun i => ((c _).drop i.2 hb (hx _) (hy _)).symm

lemma relay_context {g : Germ R.rotation} (hb : 0 < b) (hl : b ≤ L)
    (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y)
    (hx' : W.VisibleSeq A x') (hy' : W.VisibleSeq A y')
    {f : ℝ → W.G.Cut → W.G.Cut} {d : ℝ → ℝ} (c : ∀ n, R.Context A B (f n) (d n))
    {d₀ : ℝ} (hd : Tendsto d g.U (𝓝 d₀)) (hr : R.Relay g L b A x y x' y') :
    R.Relay g L b B (fun n => f n (x n)) (fun n => f n (y n))
      (fun n => f n (x' n)) (fun n => f n (y' n)) := by
  rw [relay_iff_obs] at hr ⊢
  have hp := hr.mul (hd.comp g.tendsto_U)
  rw [zero_mul] at hp
  exact hp.congr' (.of_forall fun i =>
    ((c _).relay i.2 hb hl (hx _) (hy _) (hx' _) (hy' _)).symm)

 

lemma evalSpecRight (p ω) (hb : 0 < b) (a : W.Bundle A)
    (hy : W.Visible B Y) {U} (hu : U ≤ (R.strip p b A).full) :
    R.eval p ω (U * R.spec p b B Y) = R.eval p ω U * len Y := by
  have hy' := R.spec_le p hb hy
  have hle : R.spec p b B Y * U ≤ (R.strip p b B * R.strip p b A).full := by
    rw [Ob.full_mul]
    exact mul_le_mul' hy' hu
  have hloc : (R.eval p ω).Local (R.strip p b B * R.strip p b A).full := by
    rw [strip, Place.red_mul_red]
    exact R.strip_local p hb ω _
  rw [← Ob.map_swap_mul hy' hu,
      (R.eval p ω).map_eq (Ob.mono_swap ..) (hloc.of_le hle) (by rwa [Ob.src_swap]),
      spec, Law.eval_spec_mul p ω hy (R.duration_nonneg p hb) a hu, mul_comm]

lemma evalDress (p ω) (hb : 0 < b) (a : W.Bundle A)
    (hy : W.Visible B Y) {U} (hu : U ≤ (R.strip p b A).full) :
    R.eval p ω ((R.v p).dress (R.duration p b) A B Y U) =
      R.eval p ω U * (W.r B - len Y) + R.eval p ω (R.strip p b A).full * len Y :=
  (R.spec_dom p hy).eval_dress (R.duration_nonneg p hb) a _ (R.strip_local p hb ω _)
    (by
      intro S hs
      rw [← (R.v p).spec_full (R.duration_nonneg p hb) hy.bundle]
      exact R.evalSpecRight p ω hb a hy.bundle.visible_full hs)
    (fun _ => R.evalSpecRight p ω hb a hy) hu

def dressing (a : W.Bundle A) (hy : W.Visible B Y) :
    R.Context A (A * B) (fun X => W.cyl A B X Y) (W.r B - len Y) where
  act p b := (R.v p).dress (R.duration p b) A B Y
  specialize p {_ _} hb hx :=
    ((R.spec_dom p hx).dress_spec (R.duration_nonneg p hb) (R.spec_dom p hy)).symm
  meet p {_ _ _} hb := (R.spec_dom p hy).dress_inf (R.duration_nonneg p hb) a
  down p {_ _ _} hb hl :=
    (R.spec_dom p hy).down_dress (R.duration_nonneg p hb) (R.duration_mono p hl)
  scale p ω {b U V} hb hu hv := by
    rw [LocLen.gap, ← (R.spec_dom p hy).dress_inf (R.duration_nonneg p hb) a hu hv,
        R.evalDress p ω hb a hy hu,
        R.evalDress p ω hb a hy (show U ⊓ V ≤ _ from inf_le_left.trans hu), LocLen.gap]
    ring

 

def embedding (b : W.Bundle B) {f : W.C.Arr} (hf : (Arr.On (f) (A) (B)))
    (hm : ∀ p h, ((R.v p).redArr h f).Mono) :
    R.Context A B (W.η.arr f).map 1 where
  act p t := ((R.v p).redArr (R.duration p t) f).map
  specialize p {_ _} ht hx :=
    (R.spec_dom p hx).spec_map_of_mono (R.duration_nonneg p ht) b hf (hm ..)
  meet _ _ _ _ _ _ _ := (hm ..).map_inf ..
  down p _ _ _ ht hl _ := by
    rw [down, ← Arr.map_comp, Place.down_redArr _ (R.duration_nonneg p ht)
        (R.duration_mono p hl) hf, Arr.map_comp]
  scale p ω _ _ _ ht hu hv := by
    rw [mul_one]
    exact (R.eval p ω).gap_map_map (hm ..) ((R.strip_local p ht ω A).of_le hu)
      (by rw [Place.src_redArr, hf.src]; exact hu)
      (by rw [Place.src_redArr, hf.src]; exact hv)

lemma integral_embedding (a : W.Neutral A) (b : W.Neutral B) {f : W.G.Arr}
    (hf : W.Integral A B f) (hm : f.Mono) : Nonempty (R.Context A B f.map 1) := by
  obtain ⟨g, hg, rfl⟩ := hf.lift
  have hs := a.saturated_im b hg
  have he : ShortExact g (B.proj g.im) :=
    ⟨⟨by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), (Ob.ker_proj hs.le).symm⟩, a.bundle.mono hg.src hm, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))⟩
  exact ⟨R.embedding b.bundle hg fun p h =>
    ((R.v p).shortExact_redArr h he (by rw [Ob.tgt_proj]; exact hs.bundle)).mono⟩

 

lemma rightLeak (g) (hb : 0 < b) (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y)
    {s} (hs : W.VisibleSeq B s) :
    R.leak g b (A * B) (cylSeq W A B x s) (cylSeq W A B y s)
      = R.leak g b A x y * (W.r B - ulen g.U s) :=
  R.leak_context g hb hx hy (fun n => R.dressing hx.bundle (hs n))
    (tendsto_const_nhds.sub (hs.tendsto_ulen _))

lemma leftLeak (g) (hb : 0 < b) (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y)
    {s} (hs : W.VisibleSeq B s) :
    R.leak g b (B * A) (cylSeq W B A s x) (cylSeq W B A s y)
      = (W.r B - ulen g.U s) * R.leak g b A x y := by
  have E {t} (ht : W.VisibleSeq A t) :
      cylSeq W B A s t = fun n => (W.η.arr (A.swap B)).map (cylSeq W A B t s n) := by
    funext n
    rw [W.η.arr_swapT]
    exact (Ob.map_swap_cross (ht n).le (hs n).le).symm
  rw [E hx, E hy, R.leak_context g hb (hx.cyl hs) (hy.cyl hs) (fun _ =>
      R.embedding (hs.bundle.mul hx.bundle) (f := A.swap B) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (fun p h =>
        ((R.v p).iso_redArr h (Ob.iso_swap _ _)).mono)) tendsto_const_nhds,
      mul_one, R.rightLeak g hb hx hy hs, mul_comm]

theorem passage_provider : C08.CoreTasks.Passage := by
  intro W _ G R _
  constructor
  · intro g _ _ _ _ _ _ hb hs hx hy
    exact R.leftLeak g hb hx hy hs
  · intro g _ _ _ _ _ _ hb hx hy hs
    exact R.rightLeak g hb hx hy hs
  · intro g _ _ _ _ _ _ _ _ _ hb hl hx hy hx' hy' hs hr
    have t := R.relay_context hb hl hx hy hx' hy' (fun n => R.dressing hx.bundle (hs n))
      (tendsto_const_nhds.sub (hs.tendsto_ulen _)) hr
    exact t
  · intro g _ _ _ _ _ _ hb a b hf hm hx hy
    obtain ⟨c⟩ := R.integral_embedding a b hf hm
    exact (R.leak_context g hb hx hy (fun _ => c) tendsto_const_nhds).trans (mul_one _)
  · intro g _ _ _ _ _ _ _ _ _ hb hl a b hf hm hx hy hx' hy' hr
    obtain ⟨c⟩ := R.integral_embedding a b hf hm
    have t := R.relay_context hb hl hx hy hx' hy' (fun _ => c) tendsto_const_nhds hr
    exact t

end Conjectures.Bsd.RadcomC08Spine.Rotor

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C09.Star.SoftHard --- -/
namespace Conjectures.Bsd.SeedC03.C09.SoftHard
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet
open scoped Classical

universe u
variable {W : Coh}

 
structure Cell (q w : ℝ) (A : W.C.Ob) (J : W.G.Cut) : Prop where
  neutral : W.Neutral A
  rank : W.r A = 1
  reg : W.Reg A J
  loss : 1 - len J ≤ w ^ 2
  cap : W.cap A J (q*w) = 0
  deg : -W.deg A J ≤ q * (w + w ^ 2)

variable {ι : Type u} [Fintype ι]

 
def rest (T : ι → W.C.Ob) (i : ι) : W.C.Ob :=
  (Finset.univ.filter (· ≠ i)).ten T

 
def hard (B : W.C.Ob) (C : ι → W.G.Cut) (T : ι → W.C.Ob) (J : ι → W.G.Cut)
    (Y : W.G.Cut) : W.G.Cut :=
  meets (Y * (W.η.ob (Finset.univ.ten T)).full) fun i =>
    W.cyl B (Finset.univ.ten T) (C i) (J i * (W.η.ob (rest T i)).full)

 
structure Setup (B : W.C.Ob) (p : Pens ι W.G.Cut)
    (T : ι → W.C.Ob) (J : ι → W.G.Cut) (q h R K : ℝ) : Prop where
  q_pos : 0 < q
  h_nonneg : 0 ≤ h
  nonneg : p.Nonneg
  mesh (i) : p.w i ≤ h
  bundle : W.Bundle B
  reg (i) : W.Reg B (p.tgt i)
  rank : W.r B ≤ R
  cap : (W.D B).H 0 ≤ q*K
  deg (i) : (W.D B).H 0 - W.deg B (p.tgt i) ≤ q*K
  apart : Pairwise (fun i j => (T i).Apart (T j))
  cell (i) : Cell q (p.w i) (T i) (J i)

 
def error (m : ℕ) (t h R K L : ℝ) : ℝ :=
  (K + (1 + max t 0)*R)*h*L + R*L/m + R*m*h

structure Bounds (B : W.C.Ob) (p : Pens ι W.G.Cut)
    (T : ι → W.C.Ob) (J : ι → W.G.Cut) (q h R K : ℝ) : Prop where
   
  approx {Y : W.G.Cut} (hy : Y ≤ (W.η.ob B).full) (t : ℝ) {m : ℕ} (hm : 0 < m) :
    |W.cap (B * Finset.univ.ten T) (hard B p.tgt T J Y) (q*t) -
      ((W.D B).restrict (· ≤ Y)).P (p.scale q) (q*t)| ≤ q * error m t h R K p.mass
   
  shadow {X : W.G.Cut} (hx : W.Reg B X) (t : ℝ) :
    let X' := hard B p.tgt T J X
    W.Reg (B * Finset.univ.ten T) X' ∧
    len X - len X' ≤ R*h*p.mass ∧
    (W.D B).pObj (p.scale q) (q*t) X ≤
      W.deg (B * Finset.univ.ten T) X' + q*t*len X' +
        q * ((K + (1 + max t 0)*R)*h*p.mass)

class Service : Prop where
  bounds {W : Coh} [W.Core] {ι : Type u} [Fintype ι]
    {B : W.C.Ob} {p : Pens ι W.G.Cut} {T : ι → W.C.Ob} {J : ι → W.G.Cut} {q h R K : ℝ} :
    Setup B p T J q h R K → Bounds B p T J q h R K

lemma Setup.bounds [W.Core] [Service.{u}]
    {B : W.C.Ob} {p : Pens ι W.G.Cut} {T : ι → W.C.Ob} {J : ι → W.G.Cut} {q h R K : ℝ}
    (s : Setup B p T J q h R K) : Bounds B p T J q h R K :=
  Service.bounds s

end Conjectures.Bsd.SeedC03.C09.SoftHard

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.Cap --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter
open scoped Topology NNReal

namespace Deg
variable {L : Type*} [ValLat L] {D : Deg L ℝ}
variable {x y : L} {s t c : ℝ}

lemma cap_eq_H (D : Deg L ℝ) (x : L) (t : ℝ) :
    D.cap x t = (D.restrict (· ≤ x)).H (-t) := rfl

lemma cap_eq_P (D : Deg L ℝ) (x : L) (t : ℝ) :
    D.cap x t = (D.restrict (· ≤ x)).P .empty t := by
  rw [P_empty, cap_eq_H]

lemma cap_of_le (D : Deg L ℝ) (hx : ∀ y, D.Reg y → y ≤ x) (t : ℝ) :
    D.cap x t = D.H (-t) := by
  have e : D.restrict (· ≤ x) = D :=
    ext (fun y => and_iff_left_of_imp (hx y)) (fun _ => rfl)
  rw [cap_eq_H, e]

lemma cap_restrict (D : Deg L ℝ) (x y : L) :
    (D.restrict (· ≤ y)).cap x = D.cap (x ⊓ y) := by
  have e : (D.restrict (· ≤ y)).restrict (· ≤ x) = D.restrict (· ≤ x ⊓ y) :=
    ext (fun _ => by simp [and_assoc, and_comm]) (fun _ => rfl)
  funext t
  rw [cap_eq_H, e, cap_eq_H]

lemma cap_inf (D : Deg L ℝ) (hy : ∀ z, D.Reg z → z ≤ y) (x : L) :
    D.cap (x ⊓ y) = D.cap x := by
  have e : D.restrict (· ≤ y) = D :=
    ext (fun z => and_iff_left_of_imp (hy z)) (fun _ => rfl)
  rw [← cap_restrict, e]

lemma Same.cap {E : Deg L ℝ} (h : D.Same E) (x : L) (t : ℝ) :
    D.cap x t = E.cap x t := by
  rw [cap_eq_H, cap_eq_H, (h.restrict _).H]

lemma cap_shift (D : Deg L ℝ) (u : ℝ) (x : L) (t : ℝ) :
    (D.shift u).cap x t = D.cap x (t+u) := by
  rw [cap_eq_P, cap_eq_P]
  exact P_shift (D.restrict (· ≤ x)) .empty u t

variable [OrderBot L] [LenZero L]

section Basic
variable [TopologicalSpace L]

namespace Good
variable (h : D.Good)
include h

omit [LenZero L] in
lemma cap_feasible (x : L) : (D.restrict (· ≤ x)).Feasible :=
  h.feasible.restrict ⟨_, h.bot, bot_le⟩

lemma cap_le_iff :
    D.cap x t ≤ c ↔ ∀ y, D.Reg y → y ≤ x → D.deg y + t * len y ≤ c := by
  rw [cap_eq_H, (h.cap_feasible x).H_le_iff]
  simp [score]

lemma lt_cap_iff :
    c < D.cap x t ↔ ∃ y, D.Reg y ∧ y ≤ x ∧ c < D.deg y + t * len y := by
  rw [← not_le, h.cap_le_iff]
  push Not
  rfl

lemma le_cap (hy : D.Reg y) (l : y ≤ x) (t : ℝ) :
    D.deg y + t * len y ≤ D.cap x t :=
  h.cap_le_iff.mp le_rfl y hy l

lemma deg_le_cap (hx : D.Reg x) (t : ℝ) :
    D.deg x ≤ D.cap x t - t * len x :=
  le_sub_iff_add_le.mpr (h.le_cap hx le_rfl t)

lemma cap_nonneg (x : L) (t : ℝ) : 0 ≤ D.cap x t := by
  simpa [h.deg_bot, LenZero.len_bot] using h.le_cap h.bot (bot_le (a := x)) t

lemma cap_bot (t : ℝ) : D.cap ⊥ t = 0 := by
  apply le_antisymm _ (h.cap_nonneg _ _)
  rw [h.cap_le_iff]
  intro y _ hy
  simp [le_bot_iff.mp hy,h.deg_bot,LenZero.len_bot]

lemma cap_le_H (x : L) (t : ℝ) : D.cap x t ≤ D.H (-t) := by
  rw [h.cap_le_iff]
  intro y hy _
  simpa [score] using h.score_le_H (-t) hy

lemma cap_mono (l : x ≤ y) (t : ℝ) :
    D.cap x t ≤ D.cap y t :=
  h.cap_le_iff.mpr fun _ hz hl => h.le_cap hz (hl.trans l) t

lemma monotone_cap (x : L) : Monotone (D.cap x) := by
  rw [funext (D.cap_eq_P x)]
  exact (h.cap_feasible x).monotone_P .empty

lemma convexOn_cap (x : L) : ConvexOn ℝ univ (D.cap x) := by
  rw [funext (D.cap_eq_P x)]
  exact (h.cap_feasible x).convexOn_P .empty

lemma lipschitz_cap (x : L) : LipschitzWith (len x).toNNReal (D.cap x) := by
  rw [funext (D.cap_eq_P x)]
  exact (h.cap_feasible x).lipschitz_P .empty fun _ hy => hy.2

lemma continuous_cap (x : L) : Continuous (D.cap x) :=
  (h.lipschitz_cap x).continuous

lemma abs_sub_cap (x : L) (s t : ℝ) :
    |D.cap x s - D.cap x t| ≤ |s-t| * len x := by
  rw [mul_comm]
  have hx : 0 ≤ len x := LenZero.len_bot (L := L) ▸ len_mono bot_le
  simpa only [Real.dist_eq,Real.coe_toNNReal _ hx]
    using (h.lipschitz_cap x).dist_le_mul s t

lemma antitone_sub_cap (x : L) : Antitone (fun t => D.cap x t - t * len x) := by
  intro s t l
  have := (le_abs_self _).trans (h.abs_sub_cap x t s)
  rw [abs_of_nonneg (sub_nonneg.mpr l)] at this
  linarith

lemma add_cap_le_iff :
    D.cap x s + D.cap y t ≤ c ↔
      ∀ a, D.Reg a → a ≤ x → ∀ b, D.Reg b → b ≤ y →
      (D.deg a + s * len a) + (D.deg b + t * len b) ≤ c := by
  rw [← le_sub_iff_add_le, h.cap_le_iff]
  simp_rw [le_sub_comm (c := D.cap y t), h.cap_le_iff, le_sub_iff_add_le']

lemma cap_sort (x y : L) (l : s ≤ t) :
    D.cap x s + D.cap y t ≤ D.cap (x ⊓ y) s + D.cap (x ⊔ y) t := by
  rw [h.add_cap_le_iff]
  intro a ha la b hb lb
  apply le_trans _ (add_le_add (h.le_cap (h.inf ha hb) (inf_le_inf la lb) _)
    (h.le_cap (h.sup ha hb) (sup_le_sup la lb) _))
  have h' := h.sortable.sort hb ha (-t) (-s)
  rw [inf_comm b, sup_comm b] at h'
  unfold score at h'
  have : 0 ≤ (-s - -t) * gap a b :=
    mul_nonneg (by linarith) (gap_nonneg _ _)
  linarith

lemma monotone_cap_sub (l : x ≤ y) : Monotone (fun t => D.cap y t - D.cap x t) := by
  intro s t lst
  have h' := h.cap_sort y x lst
  rw [inf_eq_right.mpr l,sup_eq_left.mpr l] at h'
  linarith

lemma cap_sub_le_pin (x : L) (t s : ℝ) :
    D.cap x t - t * len x ≤ -D.pinCost x t s := by
  rw [sub_le_iff_le_add,h.cap_le_iff]
  intro y hy l
  have := h.feasible.pinCost_le x t s hy
  rw [gap_of_ge l,gap_of_le l] at this
  linarith

end Good

omit [LenZero L] in
lemma FullOn.cap (h : D.FullOn x) (t : ℝ) :
    D.cap x t = D.H (-t) := D.cap_of_le (fun _ => h.le) t

end Basic

namespace Good

section Recovery
variable [PseudoMetricSpace L] [DistRank L] (h : D.Good)
include h

lemma tendsto_cap_sub (hx : D.Reg x) :
    Tendsto (fun t => D.cap x t - t * len x) atTop (𝓝 (D.deg x)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (h.deg_le_cap hx) (fun t => h.cap_sub_le_pin x t t)
  simpa using (h.tendsto_pinCost_diag hx).neg

lemma tendsto_cap_sub_atBot (hx : ¬ D.Reg x) :
    Tendsto (fun t => D.cap x t - t * len x) atTop atBot :=
  tendsto_atBot_mono (fun t => h.cap_sub_le_pin x t t)
    (tendsto_neg_atTop_atBot.comp (h.closedLaw.tendsto_pinCost_atTop hx tendsto_id tendsto_id))

lemma tendsto_cap_sub_iff :
    Tendsto (fun t => D.cap x t - t * len x) atTop (𝓝 c) ↔ D.Reg x ∧ D.deg x = c := by
  constructor
  · intro k
    by_cases hx : D.Reg x
    · exact ⟨hx,tendsto_nhds_unique (h.tendsto_cap_sub hx) k⟩
    · exact (not_tendsto_atBot_of_tendsto_nhds k (h.tendsto_cap_sub_atBot hx)).elim
  · rintro ⟨hx,rfl⟩
    exact h.tendsto_cap_sub hx

lemma le_cap_sub_iff :
    (∀ t, 0 ≤ t → c ≤ D.cap x t - t * len x) ↔ D.Reg x ∧ c ≤ D.deg x := by
  constructor
  · intro k
    have k' := (eventually_ge_atTop (0 : ℝ)).mono k
    by_cases hx : D.Reg x
    · exact ⟨hx,ge_of_tendsto (h.tendsto_cap_sub hx) k'⟩
    · obtain ⟨_,hg,hl⟩ := (k'.and
        ((h.tendsto_cap_sub_atBot hx).eventually (eventually_lt_atBot c))).exists
      exact (hl.not_ge hg).elim
  · exact fun ⟨hx,le⟩ t _ => le.trans (h.deg_le_cap hx t)

end Recovery

open scoped DistRank
variable [MetricSpace L] [DistRank L] [IicComplete L]
variable (h : D.Good)
include h

lemma exists_cap (x : L) (t : ℝ) :
    ∃ y, D.Reg y ∧ y ≤ x ∧ D.deg y + t * len y = D.cap x t := by
  obtain ⟨⟨hy,l⟩,e⟩ := (h.restrict_le x).hi_opt (-t)
  exact ⟨_,hy,l,by simpa [cap_eq_H,score] using e⟩

end Good
end Deg

namespace Coh
variable {W : Coh} {A : W.C.Ob} {x y : W.G.Cut} {s t c : ℝ}

namespace Bundle
variable [W.Metric] (h : W.Bundle A)
include h

lemma cap_le_iff :
    W.cap A x t ≤ c ↔ ∀ y, W.Reg A y → y ≤ x → W.deg A y + t * len y ≤ c :=
  h.good.cap_le_iff

lemma lt_cap_iff :
    c < W.cap A x t ↔ ∃ y, W.Reg A y ∧ y ≤ x ∧ c < W.deg A y + t * len y :=
  h.good.lt_cap_iff

lemma le_cap (hy : W.Reg A y) (l : y ≤ x) (t : ℝ) :
    W.deg A y + t * len y ≤ W.cap A x t :=
  h.good.le_cap hy l t

lemma deg_le_cap (hx : W.Reg A x) (t : ℝ) :
    W.deg A x ≤ W.cap A x t - t * len x :=
  h.good.deg_le_cap hx t

lemma cap_nonneg (x : W.G.Cut) (t : ℝ) : 0 ≤ W.cap A x t :=
  h.good.cap_nonneg x t

lemma cap_bot (t : ℝ) : W.cap A ⊥ t = 0 :=
  h.good.cap_bot t

lemma cap_le_H (x : W.G.Cut) (t : ℝ) : W.cap A x t ≤ (W.D A).H (-t) :=
  h.good.cap_le_H x t

lemma cap_mono (l : x ≤ y) (t : ℝ) :
    W.cap A x t ≤ W.cap A y t :=
  h.good.cap_mono l t

lemma monotone_cap (x : W.G.Cut) : Monotone (W.cap A x) :=
  h.good.monotone_cap x

lemma convexOn_cap (x : W.G.Cut) : ConvexOn ℝ univ (W.cap A x) :=
  h.good.convexOn_cap x

lemma lipschitz_cap (x : W.G.Cut) : LipschitzWith (len x).toNNReal (W.cap A x) :=
  h.good.lipschitz_cap x

lemma continuous_cap (x : W.G.Cut) : Continuous (W.cap A x) :=
  h.good.continuous_cap x

lemma abs_sub_cap (x : W.G.Cut) (s t : ℝ) :
    |W.cap A x s - W.cap A x t| ≤ |s-t| * len x :=
  h.good.abs_sub_cap x s t

lemma antitone_sub_cap (x : W.G.Cut) : Antitone (fun t => W.cap A x t - t * len x) :=
  h.good.antitone_sub_cap x

lemma add_cap_le_iff :
    W.cap A x s + W.cap A y t ≤ c ↔
      ∀ a, W.Reg A a → a ≤ x → ∀ b, W.Reg A b → b ≤ y →
      (W.deg A a + s * len a) + (W.deg A b + t * len b) ≤ c :=
  h.good.add_cap_le_iff

lemma cap_sort (x y : W.G.Cut) (l : s ≤ t) :
    W.cap A x s + W.cap A y t ≤ W.cap A (x ⊓ y) s + W.cap A (x ⊔ y) t :=
  h.good.cap_sort x y l

lemma monotone_cap_sub (l : x ≤ y) : Monotone (fun t => W.cap A y t - W.cap A x t) :=
  h.good.monotone_cap_sub l

lemma tendsto_cap_sub (hx : W.Reg A x) :
    Tendsto (fun t => W.cap A x t - t * len x) atTop (𝓝 (W.deg A x)) :=
  h.good.tendsto_cap_sub hx

lemma tendsto_cap_sub_atBot (hx : ¬ W.Reg A x) :
    Tendsto (fun t => W.cap A x t - t * len x) atTop atBot :=
  h.good.tendsto_cap_sub_atBot hx

lemma tendsto_cap_sub_iff :
    Tendsto (fun t => W.cap A x t - t * len x) atTop (𝓝 c) ↔ W.Reg A x ∧ W.deg A x = c :=
  h.good.tendsto_cap_sub_iff

lemma le_cap_sub_iff :
    (∀ t, 0 ≤ t → c ≤ W.cap A x t - t * len x) ↔ W.Reg A x ∧ c ≤ W.deg A x :=
  h.good.le_cap_sub_iff

lemma exists_cap (x : W.G.Cut) (t : ℝ) :
    ∃ y, W.Reg A y ∧ y ≤ x ∧ W.deg A y + t * len y = W.cap A x t :=
  h.good.exists_cap x t

lemma cap_full (t : ℝ) :
    W.cap A (W.η.ob A).full t = (W.D A).H (-t) :=
  h.fullOn.cap t

end Bundle

lemma cap_inf_full (W : Coh) (A : W.C.Ob) (x : W.G.Cut) :
    W.cap A (x ⊓ (W.η.ob A).full) = W.cap A x :=
  (W.D A).cap_inf (fun _ hx => (show W.Reg _ _ from hx).le) x

variable [W.Metric]

lemma Reg.le_cap (hx : W.Reg A x) (l : x ≤ y) (t : ℝ) :
    W.deg A x + t * len x ≤ W.cap A y t :=
  hx.bundle.le_cap hx l t

namespace Neutral
variable (h : W.Neutral A)
include h

lemma cap_nonpos (x : W.G.Cut) (ht : t ≤ 0) : W.cap A x t = 0 :=
  le_antisymm (h.bundle.cap_le_iff.mpr fun y hy _ => add_nonpos (h.le hy) (mul_nonpos_of_nonpos_of_nonneg ht y.len_nonneg))
    (h.bundle.cap_nonneg x t)

lemma cap_zero (x : W.G.Cut) : W.cap A x 0 = 0 := h.cap_nonpos x le_rfl

lemma cap_le_mul (x : W.G.Cut) (ht : 0 ≤ t) :
    W.cap A x t ≤ t * len x :=
  h.bundle.cap_le_iff.mpr fun _ hy l =>
    (add_le_of_nonpos_left (h.le hy)).trans (mul_le_mul_of_nonneg_left (len_mono l) ht)

lemma cap_le (x : W.G.Cut) (t : ℝ) :
    W.cap A x t ≤ max t 0 * len x :=
  (h.bundle.monotone_cap x (le_max_left t 0)).trans (h.cap_le_mul x (le_max_right _ _))

end Neutral
end Coh
end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Section.Cell --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Kernel.Normal
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR C09.SoftHard

variable {W : Coh} [W.Core] {G : QGroup} {R : Rotor W G} {T : Kernel W G}
  [R.KernelRules] [R.FocusRules] [R.GainRules]
  [R.action.Basic] [Scaling R.action]

omit [R.GainRules] in
 
lemma realizes_weight (h : T.Normal R) (t : T.width = 1) {w : ℝ} (hw : 0 ≤ w) :
    ∃ P : Profile G, P.Lsc ∧ P.comass = w ∧ P.mass ≤ w ^ 2 ∧
      W.Reg T.obj (T.ker P) ∧ -W.deg T.obj (T.ker P) ≤ w + w ^ 2 := by
  rcases hw.eq_or_lt with rfl | pos
  · refine ⟨0,Profile.lsc_zero,Profile.comass_zero,by simp,?_⟩
    rw [h.ker_zero,W.deg_full,h.neutral.eq]
    exact ⟨h.neutral.bundle.reg_full,by simp⟩
  let ε := min (w ^ 2) (min (w/2) (1/2))
  obtain ⟨F,f⟩ := h.exists_focus (by rw [t]; exact one_pos) 1 ε (by dsimp [ε]; positivity)
  have m := f.mass_pos
  have c := f.comass_pos
  have half : (1/2) * F.mass ≤ F.comass := by
    have lo := (abs_le.mp f.comass_close).1
    rw [Z.R_one] at lo
    have small : ε ≤ 1/2 := min_le_of_right_le (min_le_right ..)
    linear_combination lo + F.mass * small
  have d : -W.deg T.obj (T.ker F) ≤ F.comass * (1 + w) := by
    have small : ε ≤ w/2 := min_le_of_right_le (min_le_left ..)
    have len1 : len (T.ker F) ≤ 1 := by rw [← t,← h.rank_eq]; exact len_mono f.reg.le
    have o := f.objective
    rw [Z.R_one, inf_eq_right.mpr f.reg.le] at o
    linear_combination o + F.mass * small + w * half + F.comass * len1
  let z : Z G := Z.tau (Real.log (w / F.comass))
  have ze : z.R * F.comass = w := by
    rw [Z.R_tau,Real.exp_log (by positivity),div_mul_cancel₀ _ c.ne']
  have a : R.action.Code T.obj (T.ker F) := ⟨h.core _,f.reg⟩
  refine ⟨F.rt z,f.lsc.rt z,(F.comass_rt z).trans ze,
    (F.mass_rt z).le.trans (f.mass_le.trans (min_le_left ..)),?_⟩
  rw [← h.tr_ker,a.deg_tr]
  refine ⟨(a.tr _).reg, ?_⟩
  have zp := z.R_pos
  linear_combination z.R * d + (1+w) * ze

omit [R.FocusRules] in
lemma cell_rt (h : T.Normal R) (t : T.width = 1) {w : ℝ} {P : Profile G}
    (lsc : P.Lsc) (e : P.comass = w) (m : P.mass ≤ w ^ 2)
    (r : W.Reg T.obj (T.ker P)) (d : -W.deg T.obj (T.ker P) ≤ w + w ^ 2) (z : Z G) :
    Cell z.R w T.obj (T.ker (P.rt z)) := by
  have a : R.action.Code T.obj (T.ker P) := ⟨h.core _,r⟩
  refine {
    neutral := h.neutral
    rank := h.rank_eq.trans t
    reg := by rw [← h.tr_ker]; exact (a.tr z).reg
    loss := ?_
    cap := ?_
    deg := ?_ }
  · rw [h.len_eq, Profile.mass_rt, t, sub_le_comm]
    exact le_max_of_le_left (by linarith)
  · rw [← e, ← Profile.comass_rt]
    have b := h.neutral.bundle
    exact le_antisymm (b.cap_le_iff.mpr fun _ hy => h.nonpos (lsc.rt z) hy)
      (b.cap_nonneg _ _)
  · rw [← h.tr_ker,a.deg_tr, ← mul_neg]
    exact mul_le_mul_of_nonneg_left d z.R_pos.le

lemma exists_cell (h : T.Normal R) (t : T.width = 1) {w : ℝ} (hw : 0 ≤ w) :
    ∃ P : Profile G, P.Lsc ∧ ∀ z : Z G, Cell z.R w T.obj (T.ker (P.rt z)) := by
  obtain ⟨P,l,e,m,r,d⟩ := h.realizes_weight t hw
  exact ⟨P,l,h.cell_rt t l e m r d⟩

end Conjectures.Bsd.RadcomC08Spine.Kernel.Normal

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Section.Greedy --- -/
namespace Conjectures.Bsd.SeedC03.C08.Greedy
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter
open scoped Topology

variable {C : Sheet} [C.Length] {r : C.Cut → ℝ → Prop}

 
def Limit (r : C.Cut → ℝ → Prop) (x : C.Cut) (c : ℝ) : Prop :=
  (x, c) ∈ closure {t : C.Cut × ℝ | r t.1 t.2}

structure Setup (top : C.Cut) (r : C.Cut → ℝ → Prop)
    (Pass : C.Cut → Prop) (H : ℝ) : Prop where
  full {c} : 0 ≤ c → r top c
  meet {x y c d} : r x c → r y d → r (x ⊓ y) (c + d)
  le {x c} : r x c → x ≤ top
  nonneg {x c} : r x c → 0 ≤ c
  lower {x c} : r x c → H - c ≤ len x
  pass_bot : Pass ⊥
  pass_le {x} : Pass x → x ≤ top
  upper {x c} : Limit r x c → Pass x → len x ≤ H
  pass {u y} (k : ℝ) : 0 < k → u ≤ top → Pass y →
    (∀ ⦃x c⦄, r x c → gap u x ≤ k * (c + gap y x)) → Pass u

lemma closed : IsClosed {t : C.Cut × ℝ | Limit r t.1 t.2} := isClosed_closure

variable {x y : C.Cut} {c d : ℝ}

lemma Limit.of (h : r x c) : Limit r x c := subset_closure h

lemma Limit.ind {P : C.Cut → ℝ → Prop} (h : Limit r x c)
    (hc : IsClosed {t : C.Cut × ℝ | P t.1 t.2})
    (hs : ∀ ⦃x c⦄, r x c → P x c) :
    P x c :=
  closure_minimal (fun _ h => hs h) hc h

variable [C.Complete]

private lemma minimal {P : C.Cut → Prop} (hc : IsClosed {x | P x}) (hx : P x) :
    ∃ u, Minimal P u := by
  have aux (s : Set C.Cut) (hs : s ⊆ {x | P x}) (ch : IsChain (· ≥ ·) s)
      (y : C.Cut) (hy : y ∈ s) : ∃ z, P z ∧ ∀ x ∈ s, z ≤ x := by
    have : Nonempty s := ⟨⟨y,hy⟩⟩
    have : IsCodirectedOrder s := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨z,hz,ha,hb⟩ := ch.directedOn a a.2 b b.2
      exact ⟨⟨z,hz⟩,ha,hb⟩
    have glb := isGLB_csInf (s := s) ⟨y,hy⟩ (OrderBot.bddBelow s)
    exact ⟨_, hc.mem_of_tendsto
      (InfConvergenceClass.tendsto_coe_atBot_isGLB _ _ glb)
      (Eventually.of_forall fun x => hs x.2), fun _ h => glb.1 h⟩
  obtain ⟨u,_,h⟩ := zorn_le_nonempty₀ (α := C.Cutᵒᵈ) {x | P x} aux x hx
  exact ⟨u,h⟩

namespace Setup
variable {t : C.Cut} {P : C.Cut → Prop} {H : ℝ} (s : Setup t r P H)
include s

private lemma limit_le (hx : Limit r x c) : x ≤ t :=
  hx.ind (P := fun x _ => x ≤ t) (isClosed_le continuous_fst continuous_const)
    (fun _ _ => s.le)

section
omit [C.Complete]

private lemma limit_nonneg (hx : Limit r x c) : 0 ≤ c :=
  hx.ind (P := fun _ c => 0 ≤ c) (isClosed_le continuous_const continuous_snd)
    (fun _ _ => s.nonneg)

private lemma limit_lower (hx : Limit r x c) : H - c ≤ len x :=
  hx.ind (P := fun x c => H - c ≤ len x)
    (isClosed_le (continuous_const.sub continuous_snd) (Cut.len_lipschitz.continuous.comp continuous_fst))
    (fun _ _ => s.lower)

private lemma limit_meet (hx : Limit r x c) (hy : Limit r y d) :
    Limit r (x ⊓ y) (c+d) := by
  let M := {t : C.Cut × ℝ | r t.1 t.2}
  let f := fun p : (C.Cut × ℝ) × C.Cut × ℝ => (p.1.1 ⊓ p.2.1, p.1.2 + p.2.2)
  have h : MapsTo f (M ×ˢ M) M := fun _ h => s.meet h.1 h.2
  exact h.closure (by fun_prop)
    (show ((x,c),(y,d)) ∈ closure (M ×ˢ M) by rw [closure_prod_eq]; exact ⟨hx,hy⟩)

end

private lemma limit_mono (hx : Limit r x c) (l : c ≤ d) : Limit r x d := by
  simpa [inf_eq_left.mpr (s.limit_le hx)] using
    s.limit_meet hx (Limit.of (s.full (sub_nonneg.mpr l)))

private lemma approximate (hy : P y) (δ : ℝ) (hδ : 0 < δ) :
    ∃ u : C.Cut, len u ≤ H ∧ Limit r u (δ * len t) ∧ gap y u ≤ δ * len t := by
  let b := fun u => δ * (len t - len u) - gap y u
  have hb : Continuous b := by
    have heq : b = fun u => δ * (len t - len u) - (len y - len (y ⊓ u)) :=
      funext fun u => by simp [b, gap_eq]
    rw [heq]
    exact (continuous_const.mul (continuous_const.sub Cut.len_lipschitz.continuous)).sub
      (continuous_const.sub (Cut.len_lipschitz.continuous.comp (continuous_const.inf continuous_id)))
  obtain ⟨u,hu,mini⟩ := minimal (P := fun u => Limit r u (b u))
    (closed.preimage (continuous_id.prodMk hb))
    (Limit.of (s.full (by simp [b, gap_of_le (s.pass_le hy)])))
  have pu : P u := by
    apply s.pass δ⁻¹ (inv_pos.mpr hδ) (s.limit_le hu) hy
    intro x c hx
    by_contra! h
    rw [inv_mul_lt_iff₀ hδ, gap_eq u x] at h
    have cheap : b u + c ≤ b (u ⊓ x) := by
      have g := gap_inf_le y y u x
      rw [inf_idem] at g
      dsimp [b]
      linarith
    have lux := s.limit_mono (s.limit_meet hu (Limit.of hx)) cheap
    rw [le_antisymm inf_le_left (mini lux inf_le_left), sub_self, mul_zero] at h
    exact not_lt_of_ge (add_nonneg (s.nonneg hx) (HeckeWeil.AR.gap_nonneg ..)) h
  have le : b u + gap y u ≤ δ * len t := by
    dsimp [b]
    linarith [mul_nonneg hδ.le u.len_nonneg]
  exact ⟨u, s.upper hu pu, s.limit_mono hu (by linarith [HeckeWeil.AR.gap_nonneg y u]),
    by linarith [s.limit_nonneg hu]⟩

omit [C.Complete] in
private lemma gap_le (hx : Limit r x c) (hy : Limit r y d) (lx : len x ≤ H) :
    gap x y ≤ c + d := by
  rw [gap]
  linarith [s.limit_lower (s.limit_meet hx hy)]

private lemma exactLimit : ∃ x, Limit r x 0 ∧ len x = H := by
  obtain ⟨δ,-,pos,td⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose u l h _ using fun n => s.approximate s.pass_bot _ (pos n)
  have te : Tendsto (fun n => δ n * len t) atTop (𝓝 0) := by
    simpa using td.mul_const (len t)
  have c : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (te.eventually (gt_mem_nhds (show 0 < ε/4 by linarith)))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Cut.dist_eq,d1_eq]
    linarith [s.gap_le (h m) (h n) (l m), s.gap_le (h n) (h m) (l n), hN m hm, hN n hn]
  obtain ⟨x,-,tx⟩ := t.isComplete_Iic _ c
    (le_principal_iff.mpr <| mem_map.mpr <| Eventually.of_forall fun n => s.limit_le (h n))
  change Tendsto u atTop (𝓝 x) at tx
  have hx := closed.mem_of_tendsto (tx.prodMk_nhds te) (Eventually.of_forall h)
  have lx := le_of_tendsto tx.len (Eventually.of_forall l)
  exact ⟨x,hx,le_antisymm lx (by simpa using s.limit_lower hx)⟩

lemma solve : ∃ x, P x ∧ (∀ y, P y → y ≤ x) ∧ len x = H ∧ Limit r x 0 ∧
    ∀ ⦃y c⦄, r y c → gap x y ≤ c := by
  obtain ⟨x,hx,lx⟩ := s.exactLimit
  have leak {y c} (h : r y c) : gap x y ≤ c := by
    simpa using s.gap_le hx (.of h) lx.le
  have pass := s.pass 1 one_pos (s.limit_le hx) s.pass_bot
    (fun y _ h => by rw [gap_of_le bot_le,add_zero,one_mul]; exact leak h)
  refine ⟨x, pass, fun y hy => ?_, lx, hx, @leak⟩
  apply gap_eq_zero.mp
  suffices gap y x ≤ 0 from le_antisymm this (gap_nonneg ..)
  have t₀ : Tendsto (fun δ : ℝ => δ * len t + δ * len t) (𝓝[>] 0) (𝓝 0) := by
    have e := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (a := (0:ℝ)) tendsto_id).mul_const (len t)
    simpa using e.add e
  apply ge_of_tendsto t₀
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨u,l,hu,g⟩ := s.approximate hy δ hδ
  linarith [s.gap_le hu hx l, gap_triangle y u x]

end Setup
end Conjectures.Bsd.SeedC03.C08.Greedy

end
