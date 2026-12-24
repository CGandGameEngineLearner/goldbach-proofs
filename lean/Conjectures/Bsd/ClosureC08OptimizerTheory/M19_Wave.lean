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

/-!
Auto-ported bundle `M19_Wave` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Family --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Rotor
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine Conjectures.Bsd.C08Opt
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Atlas

variable {W : Coh} {G : QGroup} {R : Rotor W G}
variable {A : W.C.Ob} {x y : Z G → W.G.Cut}

def high (x : Z G → W.G.Cut) (z : Z G) : ℝ → W.G.Cut :=
  fun _ => x z

def low (x : Z G → W.G.Cut) (g : Germ R.rotation) (z : Z G) : ℝ → W.G.Cut :=
  fun n => x (z * g.z⁻¹ * Z.tau (-n))

def mismatch (R : Rotor W G) (A : W.C.Ob) (x : Z G → W.G.Cut)
    (g : Germ R.rotation) (z : Z G) (b : ℝ) : ℝ :=
  R.miss g b A (high x z) (low x g z)

 
def Tiny (f : Germ R.rotation → Z G → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ g z b, 0 < b → b ≤ δ * z.R → f g z b ≤ ε * b

variable {f f' : Germ R.rotation → Z G → ℝ → ℝ}

lemma Tiny.mono (h : Tiny f) (he : ∀ g z b, 0 < b → f' g z b ≤ f g z b) : Tiny f' := by
  intro ε hε
  obtain ⟨δ, hd, h⟩ := h ε hε
  exact ⟨δ, hd, fun g z b hb hbd => (he g z b hb).trans (h g z b hb hbd)⟩

lemma Tiny.add (h : Tiny f) (h' : Tiny f') : Tiny (fun g z b => f g z b + f' g z b) := by
  intro ε hε
  obtain ⟨δ, hd, h⟩ := h _ (half_pos hε)
  obtain ⟨δ', hd', h'⟩ := h' _ (half_pos hε)
  refine ⟨min δ δ', lt_min hd hd', fun g z b hb hbd => ?_⟩
  rw [min_mul_of_nonneg _ _ z.R_pos.le, le_min_iff] at hbd
  exact (add_le_add (h g z b hb hbd.1) (h' g z b hb hbd.2)).trans_eq (by ring)

lemma Tiny.scale (h : Tiny f) {c : ℝ} (hc : 0 ≤ c) :
    Tiny (fun g z b => c * f g z b) := by
  intro ε hε
  rcases hc.eq_or_lt with e|e
  · exact ⟨1, zero_lt_one, fun g z b hb _ => by beta_reduce; rw [← e, zero_mul]; exact (mul_pos hε hb).le⟩
  obtain ⟨δ, hd, h⟩ := h _ (div_pos hε e)
  exact ⟨δ, hd, fun g z b hb hbd => (mul_le_mul_of_nonneg_left (h g z b hb hbd) hc).trans_eq
    (by rw [← mul_assoc, mul_div_cancel₀ _ e.ne'])⟩

lemma Tiny.approx
    (h : ∀ ε : ℝ, 0 < ε → ∃ f', Tiny f' ∧ ∀ g z b, 0 < b → f g z b ≤ f' g z b + ε * b) :
    Tiny f := by
  intro ε hε
  obtain ⟨f', hf', h⟩ := h _ (half_pos hε)
  obtain ⟨δ, hd, hf'⟩ := hf' _ (half_pos hε)
  exact ⟨δ, hd, fun g z b hb hbd => by linarith only [h g z b hb, hf' g z b hb hbd]⟩

lemma high_seq (hx : ∀ z, W.Visible A (x z)) (z) :
    W.VisibleSeq A (high x z) := (hx z).seq

lemma low_seq (hx : ∀ z, W.Visible A (x z)) (g : Germ R.rotation) (z) :
    W.VisibleSeq A (low x g z) := fun _ => hx _

lemma mismatch_eq [R.Atlas] (hx : ∀ z, W.Visible A (x z)) (g : Germ R.rotation) (z)
    {b : ℝ} (hb : 0 < b) :
    R.mismatch A x g z b = dist (pin g b A (high x z)) (pin g b A (low x g z)) :=
  (dist_pin g hb (high_seq hx z) (low_seq hx g z)).symm

namespace Family

variable (hx : R.Family A x)
include hx

lemma tiny : Tiny (R.mismatch A x) := hx.matching

lemma seq (g : Germ R.rotation) (z) : W.VisibleSeq A (low x g z) :=
  low_seq hx.visible g z

lemma cheap_seq (g : Germ R.rotation) (z) : W.Cheap A atTop (low x g z) :=
  hx.cheap _

lemma shift (u : Z G) : R.Family A (fun z => x (u * z)) := by
  refine ⟨hx.neutral, fun _ => hx.visible _, hx.continuous.comp (continuous_const.mul continuous_id),
    fun y => ?_, ?_⟩
  · simpa only [mul_assoc] using hx.cheap (u * y)
  intro ε hε
  obtain ⟨δ, hd, h⟩ := hx.matching ε hε
  refine ⟨δ * u.R, mul_pos hd u.R_pos, fun g z b hb hbd => ?_⟩
  simpa only [mul_assoc] using h g (u * z) b hb (by rwa [Z.R_mul, ← mul_assoc])

variable [R.Atlas]

omit hx in
lemma of_clear {X} (h : W.Clear A X) : R.Family A (fun _ => X) := by
  refine ⟨h.neutral, fun _ => h.reg.visible, continuous_const, fun _ => h.cheap atTop, ?_⟩
  intro ε hε
  refine ⟨1, zero_lt_one, fun g z b hb _ => ?_⟩
  rw [← dist_pin g hb h.reg.visible.seq h.reg.visible.seq, dist_self]
  exact (mul_pos hε hb).le

variable [R.Audit]

omit [R.Atlas] in
lemma low_exact (hy : R.Family A y) (g : Germ R.rotation) (z) {b : ℝ} (hb : 0 < b) :
    R.disc g b A (low x g z) (low y g z) = 0 :=
  disc_cheap g hb (hx.seq g z) (hy.seq g z) hx.neutral (hx.cheap_seq g z) (hy.cheap_seq g z)

lemma inf (hy : R.Family A y) : R.Family A (x ⊓ y) := by
  have v (z) : W.Visible A ((x ⊓ y) z) := (hx.visible z).inf (hy.visible z)
  refine ⟨hx.neutral, v, hx.continuous.inf hy.continuous,
    fun z => (hx.cheap z).inf (hy.cheap z) hx.neutral,
    (hx.tiny.add hy.tiny).mono (f' := R.mismatch A (x ⊓ y)) ?_⟩
  intro g z b hb
  rw [mismatch_eq v g z hb, mismatch_eq hx.visible g z hb, mismatch_eq hy.visible g z hb,
    show high (x ⊓ y) z = fun _ => x z ⊓ y z from rfl,
    show low (x ⊓ y) g z = low x g z ⊓ low y g z from rfl,
    pin_const_inf g hb (hx.visible z) (hy.visible z),
    pin_inf g hb (hx.seq g z) (hy.seq g z) (hx.low_exact hy g z hb)]
  exact dist_inf_le ..

lemma sup (hy : R.Family A y) : R.Family A (x ⊔ y) := by
  have v (z) : W.Visible A ((x ⊔ y) z) := (hx.visible z).sup (hy.visible z)
  refine ⟨hx.neutral, v, hx.continuous.sup hy.continuous,
    fun z => (hx.cheap z).sup (hy.cheap z) hx.neutral,
    (hx.tiny.add hy.tiny).mono (f' := R.mismatch A (x ⊔ y)) ?_⟩
  intro g z b hb
  rw [mismatch_eq v g z hb, mismatch_eq hx.visible g z hb, mismatch_eq hy.visible g z hb,
    show high (x ⊔ y) z = fun _ => x z ⊔ y z from rfl,
    show low (x ⊔ y) g z = low x g z ⊔ low y g z from rfl,
    pin_const_sup g hb (hx.visible z) (hy.visible z),
    pin_sup g hb (hx.seq g z) (hy.seq g z) (hx.low_exact hy g z hb)]
  exact dist_sup_le ..

omit [R.Audit] in
lemma compare (g : Germ R.rotation) (z : Z G) {t : ℝ}
    (h : ∀ b : ℝ, 0 < b → b * t ≤ dist (pin g b A (fun _ => x z)) (pin g b A (low x g z))) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hd, hm⟩ := hx.tiny ε hε
  have hb := mul_pos hd z.R_pos
  specialize hm g z _ hb le_rfl
  rw [mismatch_eq hx.visible g z hb, mul_comm ε] at hm
  rw [zero_add]
  exact le_of_mul_le_mul_left ((h _ hb).trans hm) hb

omit [R.Audit] in
lemma len_eq_ulow (g : Germ R.rotation) (z : Z G) :
    len (x z) = ulen g.U (low x g z) := by
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  apply hx.compare g z
  intro b hb
  nth_rw 1 [← abs_of_pos hb]
  rw [← abs_mul, mul_sub,
    ← len_pin_const g hb (hx.visible z), ← len_pin g hb (hx.seq g z), dist_eq_d1]
  exact abs_sub_le_d1 ..

variable [R.Law]

omit [R.Audit] in
lemma length (z : Z G) : len (x z) = len (x 1) := by
  have h (z) : len (x z) = ulen (Ultrafilter.of atTop) (fun n => x (Z.tau (-n))) := by
    obtain ⟨g, hu, hz⟩ := (Law.haar (R:=R)).exists_germ (Ultrafilter.of_le atTop) z
    rw [hx.len_eq_ulow g z, hu]
    congr 1
    funext n
    simp [low, hz]
  exact (h z).trans (h 1).symm

lemma dist_eq (hy : R.Family A y) (z : Z G) :
    dist (x z) (y z) = dist (x 1) (y 1) := by
  rw [Cut.dist_eq, d1_eq_sub, Cut.dist_eq, d1_eq_sub]
  exact congrArg₂ (· - ·) ((hx.sup hy).length z) ((hx.inf hy).length z)

lemma dist_mul (u v z : Z G) :
    dist (x (u * z)) (x (v * z)) = dist (x u) (x v) := by
  simpa using (hx.shift u).dist_eq (hx.shift v) z

private lemma early_of_rays (f : W.G.Cut → ℝ) (r : ℝ)
    (hf : ∀ X Y, dist (f X) (f Y) ≤ dist X Y)
    (ht : ∀ u : Z G, Tendsto (fun n => f (x (u * Z.tau (-n)))) atTop (𝓝 r)) :
    Tendsto (fun z => f (x z)) Z.early (𝓝 r) := by
  rw [tendsto_iff_ultrafilter]
  intro v hv
  let u : Z G := ⟨0, (v.map Z.g).lim⟩
  have th : Tendsto (fun z => -z.t) v.toFilter atTop :=
    tendsto_neg_atBot_atTop.comp (Z.tendsto_t_early.mono_left hv)
  apply ((ht u).comp th).congr_dist
  have tl : Tendsto (fun z => Z.mk 0 z.g) v.toFilter (𝓝 u) :=
    ((Z.equivProd.symm.continuous.comp (continuous_const.prodMk continuous_id)).tendsto _).comp
      (show Tendsto Z.g v.toFilter _ from (v.map Z.g).le_nhds_lim)
  have td := tendsto_iff_dist_tendsto_zero.mp ((hx.continuous.tendsto _).comp tl)
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) td
  simp only [Function.comp_apply, neg_neg]
  apply (hf ..).trans
  rw [dist_comm, ← hx.dist_mul (Z.mk 0 z.g) u (Z.tau z.t),
    show Z.mk 0 z.g * Z.tau z.t = z from by cases z; change Z.mk (0 + _) (_ * 1) = Z.mk _ _; exact congrArg₂ Z.mk (zero_add _) (mul_one _)]

lemma cheap_early : W.Cheap A Z.early x :=
  hx.early_of_rays _ _ (fun _ _ => by
    simpa using hx.neutral.chargeDist_lipschitz.dist_le_mul _ _) hx.cheap

omit [R.Law] in
lemma ulen_inf_le (g : Germ R.rotation) (z) {Y} (hY : W.Visible A Y) :
    ulen g.U (low x g z ⊓ fun _ => Y) ≤ len (x z ⊓ Y) := by
  rw [← sub_nonpos]
  apply hx.compare g z
  intro b hb
  rw [mul_sub, ← len_pin g hb ((hx.seq g z).inf hY.seq),
    ← len_pin_const g hb ((hx.visible z).inf hY), pin_const_inf g hb (hx.visible z) hY,
    dist_comm, dist_eq_d1]
  apply (sub_le_sub (len_mono (pin_inf_le g hb (hx.seq g z) hY.seq)) le_rfl).trans
  exact (le_abs_self _).trans ((abs_sub_le_d1 ..).trans (d1_inf_right_le ..))

lemma early {Y} (hY : W.Visible A Y) :
    Tendsto (fun z => len (x z ⊓ Y)) Z.early (𝓝 (⨅ z, len (x z ⊓ Y))) := by
  refine hx.early_of_rays (fun X => len (X ⊓ Y)) _ (fun U V => ?_) (fun u => ?_)
  · rw [Real.dist_eq, Cut.dist_eq]
    exact (abs_sub_le_d1 ..).trans (d1_inf_right_le ..)
  rw [tendsto_iff_ultrafilter]
  intro v hv
  let w n := x (u * Z.tau (-n))
  have hw : W.VisibleSeq A w := fun _ => hx.visible _
  have ht := (hw.inf hY.seq).tendsto_ulen v
  have e : ulen v (w ⊓ fun _ => Y) = ⨅ z, len (x z ⊓ Y) := by
    apply le_antisymm
    · apply le_ciInf
      intro z
      obtain ⟨g, hu, hz⟩ := (Law.haar (R:=R)).exists_germ hv (u⁻¹ * z)
      have hw' : low x g z = w := by funext n; simp [low, hz, w]
      rw [← hu, ← hw']
      exact hx.ulen_inf_le g z hY
    · refine ge_of_tendsto' ht fun n => ciInf_le ?_ (u * Z.tau (-n))
      exact ⟨0, by rintro _ ⟨_,rfl⟩; exact Cut.len_nonneg _⟩
  rw [← e]
  exact ht

end Family

variable [R.Atlas]

lemma mismatch_le (vx : ∀ z, W.Visible A (x z)) (vy : ∀ z, W.Visible A (y z))
    {d : ℝ} (h : ∀ z, dist (x z) (y z) ≤ d) (g : Germ R.rotation) (z) {b : ℝ} (hb : 0 < b) :
    R.mismatch A x g z b ≤ R.mismatch A y g z b + 2 * d * b := by
  rw [mismatch_eq vx g z hb, mismatch_eq vy g z hb]
  have h1 := dist_pin_le_of_bound g hb (high_seq vx z) (high_seq vy z)
    (.of_forall fun _ => h z)
  have h2 := dist_pin_le_of_bound g hb (low_seq vx g z) (low_seq vy g z)
    (.of_forall fun _ => h _)
  rw [dist_comm] at h2
  linarith only [h1, h2, dist_triangle4 (pin g b A (high x z)) (pin g b A (high y z))
    (pin g b A (low y g z)) (pin g b A (low x g z))]

lemma family_limit {s : ℕ → Z G → W.G.Cut} (hs : ∀ i, R.Family A (s i))
    (h : TendstoUniformly s x atTop) : R.Family A x := by
  have a := (hs 0).neutral
  have vx (z) : W.Visible A (x z) :=
    (W.isClosed_visible A).mem_of_tendsto (h.tendsto_at z)
      (.of_forall fun i => (hs i).visible z)
  have ap {ε : ℝ} (hε : 0 < ε) :=
    (Metric.tendstoUniformly_iff.mp h _ (half_pos hε)).exists
  refine ⟨a, vx, h.continuous (Eventually.of_forall fun i => (hs i).continuous).frequently,
    fun z => ?_, Tiny.approx (f := R.mismatch A x) ?_⟩
  · apply tendsto_order.2
    refine ⟨fun _ h0 => .of_forall fun _ => h0.trans_le (a.chargeDist_nonneg _), fun ε hε => ?_⟩
    obtain ⟨i, hi⟩ := ap hε
    filter_upwards [((hs i).cheap z).tendsto.eventually (gt_mem_nhds (half_pos hε))] with n hn
    exact (a.chargeDist_triangle _ _).trans_lt
      ((add_lt_add (hi _) hn).trans_eq (add_halves ε))
  · intro ε hε
    obtain ⟨i, hi⟩ := ap hε
    refine ⟨_, (hs i).tiny, fun g z b hb => ?_⟩
    exact (mismatch_le vx (hs i).visible (fun z => (hi z).le) g z hb).trans_eq
      (by rw [mul_div_cancel₀ ε (by norm_num : (2 : ℝ) ≠ 0)])

lemma closed_core [W.Metric] [R.Audit] [R.Law] (A) : IsClosed {X | R.action.Core A X} := by
  apply IsSeqClosed.isClosed
  intro U X hU ht
  choose s hs es using fun i => (show R.action.Core A (U i) from hU i).hasOrbit
  change ∀ i, R.Family A (s i) at hs
  have de i j z : dist (s i z) (s j z) = dist (U i) (U j) :=
    ((hs i).dist_eq (hs j) z).trans (by rw [es, es])
  have h (z) : ∃ Y, Tendsto (fun i => s i z) atTop (𝓝 Y) := by
    have hc : CauchySeq (fun i => s i z) := by
      simpa only [Metric.cauchySeq_iff, de] using ht.cauchySeq
    obtain ⟨Y, -, h⟩ := Cut.isComplete_Iic (W.η.ob A).full _ hc
      (le_principal_iff.mpr (show ∀ᶠ i in atTop, s i z ≤ (W.η.ob A).full from
        .of_forall fun i => ((hs i).visible z).le))
    exact ⟨Y, h⟩
  choose y hy using h
  refine ⟨y, family_limit hs ?_, tendsto_nhds_unique ((hy 1).congr es) ht⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with i hi z
  have e : dist (s i z) (y z) = dist (U i) X :=
    tendsto_nhds_unique ((tendsto_const_nhds.dist (hy z)).congr (fun j => de i j z))
      (tendsto_const_nhds.dist ht)
  rwa [dist_comm, e]

end Conjectures.Bsd.RadcomC08Spine.Rotor

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBasic --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Rotor
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine Conjectures.Bsd.C08Opt
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Atlas

variable {W : Coh} {G : QGroup} [W.Core] {R : Rotor W G}
variable [R.Atlas] [R.Passage] [R.Audit]
variable {A B : W.C.Ob} {x y : Z G → W.G.Cut} {f : W.G.Arr}

namespace Family

omit [R.Atlas] [R.Audit] [W.Core] in
private lemma mismatch_map (vx : ∀ z, W.Visible A (x z))
    (a : W.Neutral A) (b : W.Neutral B) (i : W.Integral A B f) (m : f.Mono)
    (g : Germ R.rotation) (z) {d : ℝ} (hd : 0 < d) :
    R.mismatch B (fun z => f.map (x z)) g z d = R.mismatch A x g z d :=
  congrArg₂ (· + ·)
    (Passage.leak_map g hd a b i m (high_seq vx z) (low_seq vx g z))
    (Passage.leak_map g hd a b i m (low_seq vx g z) (high_seq vx z))

omit [R.Atlas] [R.Audit] in
lemma map_mono (hx : R.Family A x) (i : W.Integral A B f) (m : f.Mono)
    (b : W.Neutral B) : R.Family B (fun z => f.map (x z)) :=
  ⟨b, fun z => i.visible_map (hx.visible z), f.continuous_map.comp hx.continuous,
    fun z => (hx.cheap z).map i hx.neutral b,
    hx.tiny.mono (f' := R.mismatch B _) fun g z _ hd =>
      (mismatch_map hx.visible hx.neutral b i m g z hd).le⟩

lemma comap_mono (hy : R.Family B y) (i : W.Integral A B f) (m : f.Mono)
    (a : W.Neutral A) : R.Family A (fun z => f.comap (y z)) := by
  have v := fun z => i.visible_comap (hy.visible z)
  have hm : R.Family B (fun z => f.map (f.comap (y z))) := by
    simp only [Arr.map_comap]
    exact (of_clear (i.clear_im a hy.neutral)).inf hy
  exact ⟨a, v, f.continuous_comap.comp hy.continuous,
    fun z => (hy.cheap z).comap i a hy.neutral,
    hm.tiny.mono (f' := R.mismatch A _) fun g z _ hd =>
      (mismatch_map v a hy.neutral i m g z hd).ge⟩

omit [R.Passage] [W.Core] in
private lemma comap_map (hx : R.Family A x) (i : W.Integral A B f) (b : W.Neutral B) :
    R.Family A (fun z => f.comap (f.map (x z))) := by
  rw [show (fun z => f.comap (f.map (x z))) = fun z => f.ker ⊔ x z by
    funext z
    rw [Arr.comap_map, i.on.src, inf_eq_left.mpr (hx.visible z).le]]
  exact (of_clear (i.clear_ker hx.neutral b)).sup hx

lemma map_split (hx : R.Family A x) (i : W.Integral A B f)
    {s} (j : W.Integral B A s) (m : s.Mono) (e : (Arr.comp (f) (s)) = (W.η.ob B).id)
    (b : W.Neutral B) : R.Family B (fun z => f.map (x z)) := by
  have h := (hx.comap_map i b).comap_mono j m b
  refine (congrArg (R.Family B) (funext fun z => ?_)).mp h
  rw [← Arr.comap_comp (j.on.tgt.trans i.on.src.symm), e, Ob.comap_id,
    inf_eq_left.mpr (i.visible_map (hx.visible z)).le]

lemma comap_split (hy : R.Family B y) (i : W.Integral A B f)
    {s} (j : W.Integral B A s) (m : s.Mono) (e : (Arr.comp (f) (s)) = (W.η.ob B).id)
    (a : W.Neutral A) : R.Family A (fun z => f.comap (y z)) := by
  have h := (hy.map_mono j m a).comap_map i hy.neutral
  refine (congrArg (R.Family A) (funext fun z => ?_)).mp h
  rw [← Arr.map_comp, e, Ob.map_id, inf_eq_left.mpr (hy.visible z).le]

lemma both (a : W.Neutral A) (b : W.Neutral B) (i : W.Integral A B f) :
    (∀ x, R.Family A x → R.Family B (fun z => f.map (x z))) ∧
    (∀ y, R.Family B y → R.Family A (fun z => f.comap (y z))) := by
  have n := a.plus b
  have L := W.integral_id a.bundle
  have P := L.pair i
  have hfP : Arr.comp ((W.η.ob A).fst (W.η.ob B)) ((W.η.ob A).id.pair f) = (W.η.ob A).id := by
    simpa only [Ob.tgt_id, i.on.tgt] using Arr.fst_comp_pair (W.η.ob A).id f
  have M : ((W.η.ob A).id.pair f).Mono :=
    Arr.Mono.of_comp (g := (W.η.ob A).fst (W.η.ob B)) (by rw [hfP]; exact Ob.mono_id _)
  have S := W.integral_snd a.bundle b.bundle
  have I := W.integral_inr a.bundle b.bundle
  rw [← Arr.snd_comp_pair L.on.tgt i.on.tgt (L.on.src.trans i.on.src.symm)]
  simp only [Arr.map_comp, Arr.comap_comp (P.on.tgt.trans S.on.src.symm)]
  constructor
  · exact fun _ hx => (hx.map_mono P M n).map_split S I (Ob.mono_inr ..) (Ob.snd_inr ..) b
  · exact fun _ hy =>
      (hy.comap_split S I (Ob.mono_inr ..) (Ob.snd_inr ..) n).comap_mono P M a

end Family

section
omit [R.Audit]
variable (g : Germ R.rotation) {d : ℝ} (hd : 0 < d)
variable {u v u' v' : ℝ → W.G.Cut}
include hd

omit [W.Core] [R.Passage] in
lemma leak_triangle (hu : W.VisibleSeq A u) (hv : W.VisibleSeq A v) (hu' : W.VisibleSeq A u') :
    R.leak g d A u u' ≤ R.leak g d A u v + R.leak g d A v u' := by
  rw [← gap_pin g hd hu hu', ← gap_pin g hd hu hv, ← gap_pin g hd hv hu']
  exact gap_triangle ..

lemma leak_right_le (hu : W.VisibleSeq A u) (hu' : W.VisibleSeq A u') (hv : W.VisibleSeq B v) :
    R.leak g d (A * B) (cylSeq W A B u v) (cylSeq W A B u' v) ≤ W.r B * R.leak g d A u u' := by
  rw [Passage.leak_cyl_right g hd hu hu' hv, mul_comm]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (hv.ulen_nonneg _)) (leak_nonneg g hd hu hu')

lemma leak_cyl_le (hu : W.VisibleSeq A u) (hv : W.VisibleSeq B v)
    (hu' : W.VisibleSeq A u') (hv' : W.VisibleSeq B v') :
    R.leak g d (A * B) (cylSeq W A B u v) (cylSeq W A B u' v') ≤
      W.r B * R.leak g d A u u' + W.r A * R.leak g d B v v' := by
  refine (leak_triangle g hd (hu.cyl hv) (hu'.cyl hv) (hu'.cyl hv')).trans
    (add_le_add (leak_right_le g hd hu hu' hv) ?_)
  rw [Passage.leak_cyl_left g hd hu' hv hv']
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (hu'.ulen_nonneg _)) (leak_nonneg g hd hv hv')

lemma miss_cyl_le (hu : W.VisibleSeq A u) (hv : W.VisibleSeq B v)
    (hu' : W.VisibleSeq A u') (hv' : W.VisibleSeq B v') :
    R.miss g d (A * B) (cylSeq W A B u v) (cylSeq W A B u' v') ≤
      W.r B * R.miss g d A u u' + W.r A * R.miss g d B v v' := by
  rw [miss, miss, miss, mul_add, mul_add, add_add_add_comm (W.r B * _)]
  exact add_le_add (leak_cyl_le g hd hu hv hu' hv') (leak_cyl_le g hd hu' hv' hu hv)

lemma cancel_miss (hu : W.VisibleSeq A u) (hv : W.VisibleSeq B v)
    (hu' : W.VisibleSeq A u') (hv' : W.VisibleSeq B v') :
    (W.r A - ulen g.U u) * R.miss g d B v v' ≤
      R.miss g d (A * B) (cylSeq W A B u v) (cylSeq W A B u' v') +
        W.r B * R.miss g d A u u' := by
  have h := leak_triangle g hd (hu.cyl hv) (hu'.cyl hv') (hu.cyl hv')
  have k := leak_triangle g hd (hu.cyl hv') (hu'.cyl hv') (hu.cyl hv)
  rw [Passage.leak_cyl_left g hd hu hv hv'] at h
  rw [Passage.leak_cyl_left g hd hu hv' hv] at k
  unfold miss
  linarith only [h, k, leak_right_le g hd hu hu' hv', leak_right_le g hd hu' hu hv']

end

namespace Family

omit [R.Audit] in
lemma cyl (hx : R.Family A x) (hy : R.Family B y) :
    R.Family (A * B) (fun z => W.cyl A B (x z) (y z)) := by
  refine ⟨hx.neutral.mul hy.neutral,
    fun z => ((hx.visible z).seq.cyl (hy.visible z).seq) 0,
    (hx.continuous.mul continuous_const).sup (continuous_const.mul hy.continuous),
    fun z => (hx.cheap z).cyl (hy.cheap z) hx.neutral hy.neutral,
    ((hx.tiny.scale (W.r_nonneg B)).add (hy.tiny.scale (W.r_nonneg A))).mono
      (f' := R.mismatch _ _) (fun g z _ hd =>
        miss_cyl_le g hd (high_seq hx.visible z) (high_seq hy.visible z)
          (hx.seq g z) (hy.seq g z))⟩

lemma mul (hx : R.Family A x) (hy : R.Family B y) :
    R.Family (A * B) (fun z => x z * y z) := by
  have h := (hx.cyl (of_clear hy.neutral.clear_bot)).inf
    ((of_clear hx.neutral.clear_bot).cyl hy)
  refine (congrArg (R.Family _) (funext fun z => ?_)).mp h
  rw [Pi.inf_apply, Coh.cyl_bot_right, Coh.cyl_bot_left]
  exact PureRects.exchange (hx.visible z).le (hy.visible z).le

end Family

theorem familyBasic [R.Law] : R.action.Basic where
  neutral h := Family.neutral h
  visible h := Family.visible h
  continuous h := Family.continuous h
  cheap h := Family.cheap_early h
  length h := Family.length h
  early h := Family.early h
  closed := closed_core
  shift h := Family.shift h
  clear h := Family.of_clear h
  inf h := Family.inf h
  sup h := Family.sup h
  mul h := Family.mul h
  map hx i b := (Family.both (Family.neutral hx) b i).1 _ hx
  comap hy i a := (Family.both a (Family.neutral hy) i).2 _ hy

variable [R.Law]

 
lemma cancellation
    (a : W.Neutral A) (vx : ∀ z, W.Visible A (x z)) (cx : W.Cheap A Z.early x)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ (S : W.C.Ob) (K B : W.G.Cut),
      R.action.Core S K ∧ R.action.Core (S * A) B ∧ len K < W.r S ∧
      ∀ z, dist (W.cyl S A (R.action.tr S K z) (x z)) (R.action.tr (S * A) B z)
        ≤ ε * (W.r S - len K)) :
    R.action.Orbit A x := by
  letI : R.action.Basic := familyBasic
  have ap {ε : ℝ} (hε : 0 < ε) : ∃ S y p m, R.Family S y ∧ R.Family (S * A) p ∧
      0 < m ∧ (∀ z, W.r S - len (y z) = m) ∧
      ∀ z, dist (W.cyl S A (y z) (x z)) (p z) ≤ ε * m := by
    obtain ⟨S,K,B,hK,hB,hl,h⟩ := approx ε hε
    exact ⟨_,_,_,_,hK.orbit,hB.orbit,sub_pos.mpr hl,
      fun z => by rw [Family.length hK.orbit z, hK.tr_one], h⟩
  refine ⟨a, vx, ?_, fun z => cx.comp ((Z.tendsto_mul_left_early z).comp Z.tendsto_tau_neg_early),
    Tiny.approx (f := R.mismatch A x) ?_⟩
  · rw [continuous_iff_continuousAt]
    intro z
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨S,y,p,m,hy,hp,hm,em,h⟩ := ap (half_pos (half_pos hε))
    have ct : Continuous (fun w => W.cyl S A (y w) (x z)) :=
      (hy.continuous.mul continuous_const).sup continuous_const
    have l := (h z).trans_lt (mul_lt_mul_of_pos_right (half_lt_self (half_pos hε)) hm)
    filter_upwards [((ct.dist hp.continuous).tendsto z).eventually (gt_mem_nhds l)] with w hw
    change dist (W.cyl S A (y w) (x z)) (p w) < ε / 2 * m at hw
    have e : dist (W.cyl S A (y w) (x w)) (W.cyl S A (y w) (x z)) = m * dist (x w) (x z) := by
      rw [← em w]
      exact Ob.dist_cross_left (hy.visible w).le (vx w).le (vx z).le
    apply lt_of_mul_lt_mul_left _ hm.le
    rw [← e]
    apply (dist_triangle _ (p w) _).trans_lt
    rw [dist_comm (p w)]
    linarith only [h w, hw, mul_pos hε hm]
  · intro ε hε
    obtain ⟨S,y,p,m,hy,hp,hm,em,h⟩ := ap (half_pos hε)
    refine ⟨_, (hp.tiny.add (hy.tiny.scale (W.r_nonneg A))).scale (inv_nonneg.mpr hm.le),
      fun g z d hd => ?_⟩
    let q w := W.cyl S A (y w) (x w)
    have vq w : W.Visible (S * A) (q w) := ((hy.visible w).seq.cyl (vx w).seq) 0
    have l : m * R.mismatch A x g z d ≤
        R.mismatch (S * A) q g z d + W.r A * R.mismatch S y g z d := by
      rw [← em z, ← ulen_const g.U (y z)]
      exact cancel_miss g hd (high_seq hy.visible z) (high_seq vx z) (hy.seq g z) (low_seq vx g z)
    apply le_of_mul_le_mul_left _ hm
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
    linarith only [l, mismatch_le vq hp.visible h g z hd]

end Conjectures.Bsd.RadcomC08Spine.Rotor

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} {G : QGroup} {A B : W.C.Ob} {X Y : W.G.Cut} {f : W.G.Arr} {f : W.G.Arr}

namespace Coh.Neutral

variable (Φ : CoreAction W G) [Φ.Basic] (h : W.Neutral A)
include h

lemma code_bot : Φ.Code A ⊥ := h.clear_bot.code Φ
lemma core_bot : Φ.Core A ⊥ := (h.code_bot Φ).core
lemma tr_bot (z) : Φ.tr A ⊥ z = ⊥ := h.clear_bot.tr Φ z

lemma code_full : Φ.Code A (W.η.ob A).full := h.clear_full.code Φ
lemma core_full : Φ.Core A (W.η.ob A).full := (h.code_full Φ).core
lemma tr_full (z) : Φ.tr A (W.η.ob A).full z = (W.η.ob A).full := h.clear_full.tr Φ z

end Coh.Neutral
end Conjectures.Bsd.SeedC03

namespace Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {W : Coh} {G : QGroup} {A B : W.C.Ob} {X Y : W.G.Cut} {f : W.G.Arr}

namespace CoreAction
variable {Φ : CoreAction W G} [Φ.Basic]
namespace Core

lemma clear [W.Metric] (h : Φ.Core A X) (e : ∀ z, Φ.tr A X z = X) :
    W.Clear A X :=
  h.cheap.clear h.neutral <| by
    rw [funext e]
    exact tendsto_const_nhds

lemma cyl (h : Φ.Core A X) (k : Φ.Core B Y) :
    Φ.Core (A * B) (W.cyl A B X Y) :=
  (h.mul (k.neutral.core_full Φ)).sup ((h.neutral.core_full Φ).mul k)

lemma tr_cyl (h : Φ.Core A X) (k : Φ.Core B Y) (z) :
    Φ.tr (A * B) (W.cyl A B X Y) z = W.cyl A B (Φ.tr A X z) (Φ.tr B Y z) := by
  have h' := h.neutral.core_full Φ
  have k' := k.neutral.core_full Φ
  unfold Coh.cyl Ob.cross
  rw [(h.mul k').tr_sup (h'.mul k), h.tr_mul k', h'.tr_mul k,
      h.neutral.tr_full Φ, k.neutral.tr_full Φ]

end Core

namespace Code

lemma inf (h : Φ.Code A X) (k : Φ.Code A Y) : Φ.Code A (X ⊓ Y) :=
  ⟨h.core.inf k.core, h.reg.inf k.reg⟩

lemma sup (h : Φ.Code A X) (k : Φ.Code A Y) : Φ.Code A (X ⊔ Y) :=
  ⟨h.core.sup k.core, h.reg.sup k.reg⟩

lemma map (h : Φ.Code A X) (i : W.Integral A B f) (b : W.Neutral B) :
    Φ.Code B (f.map X) :=
  ⟨h.core.map i b, i.reg_map h.reg⟩

lemma comap (h : Φ.Code B Y) (i : W.Integral A B f) (a : W.Neutral A) :
    Φ.Code A (f.comap Y) :=
  ⟨h.core.comap i a, i.reg_comap h.reg⟩

lemma mul [W.Strict] (h : Φ.Code A X) (k : Φ.Code B Y) :
    Φ.Code (A * B) (X * Y) :=
  ⟨h.core.mul k.core, h.reg.mul k.reg⟩

lemma cyl [W.Strict] (h : Φ.Code A X) (k : Φ.Code B Y) :
    Φ.Code (A * B) (W.cyl A B X Y) :=
  ⟨h.core.cyl k.core, h.reg.cyl k.reg⟩

end Code
end CoreAction
end Conjectures.Bsd.SeedC08

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionRules --- -/
namespace Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

namespace Rotor
open Rotor.Atlas

variable {W : Coh} {G : QGroup} {R : Rotor W G} [R.Atlas]
variable {A B : W.C.Ob} {X Y : W.G.Cut} {x y : ℝ → W.G.Cut}

omit [R.Atlas] in
lemma Collapse.seq (hx : R.Collapse A x X) : W.VisibleSeq A x := hx.visible

lemma collapse_tr [R.action.Basic] (h : R.action.Core A X) :
    R.Collapse A (fun n => R.action.tr A X (Z.tau (-n))) X := by
  have v : W.VisibleSeq A (fun n => R.action.tr A X (Z.tau (-n))) :=
    fun _ => (h.tr _).visible
  refine ⟨v, h.visible, fun g hg => ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hd, hm⟩ := Family.matching h.orbit _ (half_pos hε)
  filter_upwards [Ioc_mem_nhdsGT hd] with b hb
  specialize hm g 1 b hb.1 (by rw [Z.R_one, mul_one]; exact hb.2)
  simp only [h.tr_one, hg, inv_one, one_mul, miss] at hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (leak_nonneg g hb.1 v h.visible.seq) hb.1.le),
    div_lt_iff₀ hb.1]
  linarith only [hm, leak_nonneg g hb.1 h.visible.seq v, mul_pos hε hb.1]

lemma collapse_cyl [W.Core] [R.Passage] (hx : R.Collapse A x X) (hy : R.Collapse B y Y) :
    R.Collapse (A * B) (cylSeq W A B x y) (W.cyl A B X Y) := by
  have v := hx.seq.cyl hy.seq
  have v' := hx.target.seq.cyl hy.target.seq
  refine ⟨v, v' 0, fun g hg => ?_⟩
  have h := ((hx.leak g hg).const_mul (W.r B)).add ((hy.leak g hg).const_mul (W.r A))
  rw [mul_zero, mul_zero, add_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact div_nonneg (leak_nonneg g hb v v') (le_of_lt hb)
  · filter_upwards [self_mem_nhdsWithin] with b hb
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right
      (leak_cyl_le g hb hx.seq hy.seq hx.target.seq hy.target.seq) (le_of_lt hb)

lemma collapse_gap_le [R.Law] [R.Audit] {ε : ℝ} (hy : R.Collapse A y Y) (h : W.Visible A X)
    (hle : ∀ᶠ n in atTop, gap X (y n) ≤ ε) : gap X Y ≤ ε := by
  obtain ⟨g, -, hg⟩ := (Law.haar (R:=R)).exists_germ (Ultrafilter.of_le atTop) 1
  rw [← sub_nonpos]
  apply ge_of_tendsto (hy.leak g hg)
  filter_upwards [self_mem_nhdsWithin] with b hb
  change 0 < b at hb
  rw [le_div_iff₀' hb, mul_sub, ← gap_pin_const g hb h hy.target,
    ← gap_pin g hb hy.seq hy.target.seq, sub_le_iff_le_add']
  exact (gap_triangle _ (pin g b A y) _).trans <| add_le_add
    ((gap_pin_le g hb h.seq hy.seq).trans <| mul_le_mul_of_nonneg_left
      (le_of_tendsto (h.seq.tendsto_ugap hy.seq g.U) (hle.filter_mono g.U_le)) hb.le) le_rfl

variable [R.action.Basic]

lemma agree_len (hy : R.action.Core A Y) (hx : W.Visible A X) (F P) :
    R.Agree A F P X Y (len X) := by
  refine ⟨hx, hy, Cut.len_nonneg _, fun g u b _ _ hb _ => ?_⟩
  rw [← gap_pin g hb hx.seq (fun _ => (hy.tr _).visible), ← len_pin_const g hb hx, gap_eq]
  exact sub_le_self _ (len_nonneg _)

lemma agree_thin (h : R.action.Core A Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃z y : Z G⦄ ⦃X : W.G.Cut⦄ ⦃F P : Profile G⦄,
        W.Visible A X → X ≤ R.action.tr A Y z →
        F.ThinAt z δ → P.ThinAt y δ →
        R.Agree A F P X (R.action.tr A Y y) ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨r, hr, hr'⟩ := Family.matching h.orbit _ h3
  obtain ⟨s, hs, hs'⟩ := Metric.uniformContinuous_iff.mp h.uniformContinuous _ h3
  refine ⟨min (r/2) (s/2), lt_min (half_pos hr) (half_pos hs), ?_⟩
  intro z y X F P hx le f p
  refine ⟨hx, h.tr y, hε.le, fun g u b hP hF hb hf => ?_⟩
  let hi a (_ : ℝ) := R.action.tr A Y a
  let lo a n := R.action.tr A Y (a * Z.tau (-n))
  have vh a : W.VisibleSeq A (hi a) := (h.tr a).visible.seq
  have vl a : W.VisibleSeq A (lo a) := fun n => (h.tr _).visible
  simp only [h.tr_tr]
  rw [← gap_pin g hb hx.seq (vl y)]
  refine (gap_mono_left (pin_mono g hb hx.seq (vh z) (fun _ => le)) _).trans ?_
  apply (gap_le_d1 ..).trans
  rw [← dist_eq_d1]
  apply (dist_triangle4 _ (pin g b A (hi (u * g.z))) (pin g b A (lo u)) _).trans
  rw [show b * ε = b * (ε/3) + (ε/3)*b + b * (ε/3) by ring]
  have lt := (min_le_right (r/2) (s/2)).trans_lt (half_lt_self hs)
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine dist_pin_le_of_bound g hb (vh z) (vh _) (.of_forall fun _ => ?_)
    exact (hs' ((dist_comm ..).trans_le (f.dist_le hF) |>.trans_lt lt)).le
  · rw [dist_pin g hb (vh _) (vl _)]
    specialize hr' g (u * g.z) b hb (by
      rw [mul_comm]
      apply hf.le.trans
      refine mul_le_mul_of_nonneg_left ?_ (Z.R_pos _).le
      linarith only [min_le_left (r/2) (s/2), f.le (u*g.z), p.le u])
    simpa only [mul_inv_cancel_right] using hr'
  · refine dist_pin_le_of_bound g hb (vl u) (vl y) (.of_forall fun _ => ?_)
    exact (hs' ((dist_mul_right ..).trans_le (p.dist_le hP) |>.trans_lt lt)).le

end Rotor
end Conjectures.Bsd.RadcomC08Spine

namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine

theorem actionTask : C08.CoreTasks.Action := by
  intro W _ G R _ _ _ _
  have h : R.action.Basic := Rotor.familyBasic
  exact ⟨h, Rotor.cancellation, Rotor.collapse_tr, Rotor.collapse_cyl,
    Rotor.collapse_gap_le, Rotor.agree_len, Rotor.agree_thin⟩

end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Observation --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Rotor
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

variable {W : Coh} {G : QGroup} (R : Rotor W G)
variable {A : W.C.Ob} {X Y : W.G.Cut} {x y : ℝ → W.G.Cut}

 
def dropObs (s : R.base.Site) (b : ℝ) (A : W.C.Ob) (X Y : W.G.Cut) : ℝ :=
  (R.eval s.1 s.2).gap (R.spec s.1 b A X) (R.spec s.1 b A Y) / pWeight s.1

 
def discObs (s : R.base.Site) (b : ℝ) (A : W.C.Ob) (X Y : W.G.Cut) : ℝ :=
  b * gap X Y - R.dropObs s b A X Y

 
def relayObs (s : R.base.Site) (L b : ℝ) (A : W.C.Ob) (X Y X' Y' : W.G.Cut) : ℝ :=
  (R.eval s.1 s.2).gap
    ((R.down s.1 L b A).map (R.spec s.1 L A X ⊓ R.spec s.1 L A Y))
    (R.spec s.1 b A X' ⊓ R.spec s.1 b A Y')
    / pWeight s.1

lemma relay_iff_obs (g : Germ R.rotation) (L b : ℝ) (A : W.C.Ob) (x y x' y') :
    R.Relay g L b A x y x' y' ↔
    Tendsto (fun i => R.relayObs i.2 L b A (x i.1) (y i.1) (x' i.1) (y' i.1))
      g.u.toFilter (𝓝 0) := .rfl

abbrev strip (p : R.base.good) (b : ℝ) :=
  (R.v p).red (R.duration p b)

variable (p : R.base.good) {b : ℝ} (hb : 0 < b)

lemma duration_nonneg (hb : 0 < b) : 0 ≤ R.duration p b :=
  mul_nonneg hb.le (pWeight_pos _).le

lemma duration_mono : Monotone (R.duration p) :=
  fun _ _ h => mul_le_mul_of_nonneg_right h (pWeight_pos _).le

lemma down_on [W.Strict] (hb : 0 < b) {L : ℝ} (h : b ≤ L) (A : W.C.Ob) :
    (Arr.On (R.down p L b A) (R.strip p L A) (R.strip p b A)) :=
  (R.v p).down_on (R.duration_nonneg p hb) (R.duration_mono p h) A

lemma spec_full [W.Strict] (hb : 0 < b) (a : W.Bundle A) :
    R.spec p b A (W.η.ob A).full = (R.strip p b A).full :=
  (R.v p).spec_full (R.duration_nonneg p hb) a

variable [R.Law]

lemma spec_dom (hx : W.Visible A X) : (R.v p).Dom A X :=
  (Law.extended p).dom hx.toHost

include hb

lemma scaled_spec (ω : R.base.Ω p) (hx : W.Visible A X) :
    R.eval p ω (R.spec p b A X) / pWeight p.val = b * len X := by
  rw [spec, Law.eval_spec p ω hx (R.duration_nonneg p hb), duration,
    div_eq_iff (pWeight_pos _).ne']
  ring

variable [W.Strict]

lemma strip_local (ω : R.base.Ω p) (A : W.C.Ob) :
    (R.eval p ω).Local (R.strip p b A).full :=
  Law.local_eval p ω ((R.v p).local_red (R.duration_nonneg p hb) A)

lemma scaled_strip (ω : R.base.Ω p) (a : W.Bundle A) :
    R.eval p ω (R.strip p b A).full / pWeight p.val = b * W.r A := by
  rw [← R.spec_full p hb a]
  exact R.scaled_spec p hb ω a.visible_full

lemma spec_le (hx : W.Visible A X) :
    R.spec p b A X ≤ (R.strip p b A).full :=
  (R.spec_dom p hx).spec_le (R.duration_nonneg p hb)

lemma spec_local (ω : R.base.Ω p) (hx : W.Visible A X) :
    (R.eval p ω).Local (R.spec p b A X) :=
  (R.strip_local p hb ω A).of_le (R.spec_le p hb hx)

lemma spec_mono (hx : W.Visible A X) (hy : W.Visible A Y) (h : X ≤ Y) :
    R.spec p b A X ≤ R.spec p b A Y :=
  (R.spec_dom p hx).mono (R.duration_nonneg p hb) (R.spec_dom p hy) h

lemma down_spec {L : ℝ} (h : b ≤ L) (hx : W.Visible A X) :
    (R.down p L b A).map (R.spec p L A X) = R.spec p b A X :=
  (R.spec_dom p hx).down_spec (R.duration_nonneg p hb) (R.duration_mono p h)

lemma dropObs_nonneg (s : R.base.Site) (hx : W.Visible A X) (Y : W.G.Cut) :
    0 ≤ R.dropObs s b A X Y :=
  div_nonneg ((R.eval s.1 s.2).gap_nonneg (R.spec_local s.1 hb s.2 hx) _) (pWeight_pos _).le

omit [W.Strict] in
lemma discObs_eq (s : R.base.Site) (hx : W.Visible A X) (hy : W.Visible A Y) :
    R.discObs s b A X Y = (R.eval s.1 s.2 (R.spec s.1 b A X ⊓ R.spec s.1 b A Y) -
      R.eval s.1 s.2 (R.spec s.1 b A (X ⊓ Y))) / pWeight s.1 := by
  rw [discObs, gap_eq, mul_sub, ← R.scaled_spec s.1 hb s.2 hx,
      ← R.scaled_spec s.1 hb s.2 (hx.inf hy), dropObs, LocLen.gap]
  ring

lemma discObs_nonneg (s : R.base.Site) (hx : W.Visible A X) (hy : W.Visible A Y) :
    0 ≤ R.discObs s b A X Y := by
  rw [R.discObs_eq hb s hx hy]
  refine div_nonneg (sub_nonneg.mpr ((R.eval s.1 s.2).mono
    (R.spec_local s.1 hb s.2 hx).inf_left ?_)) (pWeight_pos _).le
  exact le_inf (R.spec_mono s.1 hb (hx.inf hy) hx inf_le_left)
    (R.spec_mono s.1 hb (hx.inf hy) hy inf_le_right)

omit [W.Strict] in
private lemma scaled_gap_le (hx : W.Visible A X) (Y : W.G.Cut) :
    b * gap X Y ≤ b * W.r A :=
  mul_le_mul_of_nonneg_left (le_trans (sub_le_self _ (Cut.len_nonneg _)) (len_mono hx.le)) hb.le

lemma discObs_le (s : R.base.Site) (hx : W.Visible A X) (Y : W.G.Cut) :
    R.discObs s b A X Y ≤ b * W.r A :=
  (sub_le_self _ (R.dropObs_nonneg hb s hx Y)).trans (scaled_gap_le hb hx Y)

lemma dropObs_le (s : R.base.Site) (hx : W.Visible A X) (hy : W.Visible A Y) :
    R.dropObs s b A X Y ≤ b * W.r A :=
  (sub_nonneg.mp (R.discObs_nonneg hb s hx hy)).trans (scaled_gap_le hb hx Y)

lemma tendsto_dropObs (g : Germ R.rotation) (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y) :
    Tendsto (fun i => R.dropObs i.2 b A (x i.1) (y i.1))
      g.u.toFilter (𝓝 (R.leak g b A x y)) := by
  have h : ∀ᶠ i in g.u.toFilter, R.dropObs i.2 b A (x i.1) (y i.1) ∈ Set.Icc 0 (b * W.r A) :=
    .of_forall fun _ => ⟨R.dropObs_nonneg hb _ (hx _) _, R.dropObs_le hb _ (hx _) (hy _)⟩
  obtain ⟨_, -, h'⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (s := Set.Icc 0 (b * W.r A))
    (g.u.map fun i : ℝ × R.base.Site => R.dropObs i.2 b A (x i.1) (y i.1)) h
  have ht : Tendsto (fun i => R.dropObs i.2 b A (x i.1) (y i.1)) g.u.toFilter _ := h'
  rwa [show R.leak g b A x y = limUnder g.u.toFilter (fun i => R.dropObs i.2 b A (x i.1) (y i.1)) from rfl, ht.limUnder_eq]

lemma tendsto_discObs (g : Germ R.rotation) (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y) :
    Tendsto (fun i => R.discObs i.2 b A (x i.1) (y i.1))
      g.u.toFilter (𝓝 (R.disc g b A x y)) :=
  (((hx.tendsto_ugap hy g.U).comp g.tendsto_U).const_mul b).sub (R.tendsto_dropObs hb g hx hy)

end Conjectures.Bsd.RadcomC08Spine.Rotor

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Atlas --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Rotor
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine Conjectures.Bsd.C08Opt
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

section Abstract
variable {ι : Type 1} {C : Sheet}
variable (u : Ultrafilter ι) (ℓ : ι → C.LocLen) (d : ι → ℝ)

 
structure Chart where
  top : ι → C.Cut
  Lat : Type 1
  [rank : RankLat Lat]
  lim : (ι → C.Cut) → Lat
  tendsto_len {x} : x ≤ top →
    Tendsto (fun i => ℓ i (x i) / d i) u.toFilter (𝓝 (len (lim x)))
  surj (X : Lat) : ∃ x ≤ top, lim x = X
  lim_top : lim top = ⊤
  lim_inf {x y} : x ≤ top → y ≤ top → lim (x ⊓ y) = lim x ⊓ lim y
  lim_sup {x y} : x ≤ top → y ≤ top → lim (x ⊔ y) = lim x ⊔ lim y
instance {ι : Type 1} {u : Ultrafilter ι} {C : Sheet} {ℓ : ι → C.LocLen} {d : ι → ℝ} (c : Chart u ℓ d) : RankLat c.Lat := c.rank

lemma exists_chart [FreeUl u] (hd : ∀ i, 0 < d i) (T : ι → C.Cut)
    (hl : ∀ i, (ℓ i).Local (T i)) (r : ℝ) (hr : ∀ i, ℓ i (T i) / d i ≤ r) :
    ∃ c : Chart u ℓ d, c.top = T := by
  let t i : (ℓ i).Dom := ⟨T i, hl i⟩
  let L i : Type 1 := Set.Iic (t i)
  have hn : ∀ᶠ i in u.toFilter, 0 ≤ (d i)⁻¹ :=
    .of_forall fun i => (inv_pos.mpr (hd i)).le
  have hb : Tendsto (fun i => (d i)⁻¹ * len (⊥ : L i)) u.toFilter (𝓝 0) := by
    refine tendsto_const_nhds.congr (fun i => ?_)
    change 0 = (d i)⁻¹ * ℓ i ⊥
    rw [(ℓ i).zero, mul_zero]
  obtain ⟨M, _, c, onto⟩ := RankCone.exists_surjective (L := L) (r := fun i => (d i)⁻¹) hn hb
    ⟨r, .of_forall fun i => by rw [← div_eq_inv_mul]; exact hr i⟩
  let val (z : ∀ i, L i) (i) : C.Cut := (z i).val.val
  have hval (z) : val z ≤ T := fun i => (z i).prop
  have ext : Function.Injective val :=
    fun _ _ e => funext fun i => Subtype.ext (LocLen.Dom.ext (congrFun e i))
  let clip (x : ι → C.Cut) (i) : L i := ⟨⟨x i ⊓ T i, (hl i).inf_right⟩,
    show x i ⊓ T i ≤ T i from inf_le_right⟩
  have e {x} (le : x ≤ T) : val (clip x) = x :=
    funext fun i => inf_of_le_left (le i)
  refine ⟨{
    top := T
    Lat := M
    lim := fun x => c.lim (clip x)
    tendsto_len := by
      intro x hx
      refine (c.tendsto_len (clip x)).congr fun i => ?_
      rw [div_eq_inv_mul, ← congrFun (e hx) i]
      rfl
    surj := by
      intro X
      obtain ⟨z, rfl⟩ := onto X
      exact ⟨val z, hval z, congrArg _ (ext (e (hval z)))⟩
    lim_top := by
      rw [show clip T = ⊤ from ext (e le_rfl)]
      exact c.lim_top
    lim_inf := by
      intro x y hx hy
      refine Eq.trans (congrArg c.lim (ext ?_)) (c.lim_inf (clip x) (clip y))
      exact (e (inf_le_left.trans hx)).trans (congrArg₂ (· ⊓ ·) (e hx).symm (e hy).symm)
    lim_sup := by
      intro x y hx hy
      refine Eq.trans (congrArg c.lim (ext ?_)) (c.lim_sup (clip x) (clip y))
      exact (e (sup_le hx hy)).trans (congrArg₂ (· ⊔ ·) (e hx).symm (e hy).symm)
  }, rfl⟩

namespace Chart
variable {u ℓ d} (c : Chart u ℓ d) {x y : ι → C.Cut}

lemma mono (hy : y ≤ c.top) (h : x ≤ y) : c.lim x ≤ c.lim y :=
  inf_eq_left.mp ((c.lim_inf (h.trans hy) hy).symm.trans
    (congrArg _ (inf_of_le_left h)))

lemma tendsto_gap (hx : x ≤ c.top) (hy : y ≤ c.top) :
    Tendsto (fun i => (ℓ i).gap (x i) (y i) / d i) u.toFilter (𝓝 (gap (c.lim x) (c.lim y))) := by
  rw [gap_eq, ← c.lim_inf hx hy]
  refine ((c.tendsto_len hx).sub (c.tendsto_len (inf_le_left.trans hx))).congr fun i => ?_
  rw [← sub_div]
  rfl

def repr (X : c.Lat) : ι → C.Cut := (c.surj X).choose

lemma repr_le (X) : c.repr X ≤ c.top := (c.surj X).choose_spec.1

lemma lim_repr (X) : c.lim (c.repr X) = X := (c.surj X).choose_spec.2

variable (c' : Chart u ℓ d) (f : ι → C.Arr)

 
def map (X : c.Lat) : c'.Lat :=
  c'.lim (fun i => (f i).map (c.repr X i))

structure Fits : Prop where
  local_source (i) : (ℓ i).Local (c.top i)
  space (i) : (f i).map (c.top i) ≤ c'.top i
  pos (i) : 0 < d i

namespace Fits
variable {c c' f} (h : c.Fits c' f)
include h

lemma map_le (hx : x ≤ c.top) : (fun i => (f i).map (x i)) ≤ c'.top :=
  fun i => ((f i).map_mono (hx i)).trans (h.space i)

lemma gap_lim_map (hx : x ≤ c.top) (hy : y ≤ c.top) :
    gap (c'.lim fun i => (f i).map (x i)) (c'.lim fun i => (f i).map (y i)) ≤
      gap (c.lim x) (c.lim y) :=
  le_of_tendsto_of_tendsto' (c'.tendsto_gap (h.map_le hx) (h.map_le hy))
    (c.tendsto_gap hx hy) fun i =>
      div_le_div_of_nonneg_right
        ((ℓ i).gap_map_le _ ((h.local_source i).of_le (hx i)) _) (h.pos i).le

lemma gap_map (X Y) : gap (c.map c' f X) (c.map c' f Y) ≤ gap X Y := by
  have t := h.gap_lim_map (c.repr_le X) (c.repr_le Y)
  rwa [c.lim_repr, c.lim_repr] at t

lemma map_lim (hx : x ≤ c.top) :
    c.map c' f (c.lim x) = c'.lim fun i => (f i).map (x i) := by
  apply le_antisymm
  · refine le_of_gap ((h.gap_lim_map (c.repr_le _) hx).trans_eq ?_)
    rw [c.lim_repr, gap_self]
  · refine le_of_gap ((h.gap_lim_map hx (c.repr_le _)).trans_eq ?_)
    rw [c.lim_repr, gap_self]

lemma map_sup (X Y) :
    c.map c' f (X ⊔ Y) = c.map c' f X ⊔ c.map c' f Y := by
  obtain ⟨x, hx, rfl⟩ := c.surj X
  obtain ⟨y, hy, rfl⟩ := c.surj Y
  rw [← c.lim_sup hx hy, h.map_lim (sup_le hx hy), h.map_lim hx, h.map_lim hy,
    ← c'.lim_sup (h.map_le hx) (h.map_le hy)]
  exact congrArg _ (funext fun i => (f i).map_sup (x i) (y i))

end Fits
end Chart
end Abstract

variable {W : Coh} {G : QGroup} {R : Rotor W G}

abbrev WindowChart (g : Germ R.rotation) :=
  Chart g.u (fun i => R.eval i.2.1 i.2.2) (fun i => pWeight i.2.1.val)

lemma window_chart [W.Strict] [R.Law] (g : Germ R.rotation) (b : ℝ) (A : W.C.Ob) :
    ∃ c : WindowChart g, 0 < b → W.Bundle A →
      c.top = fun i => (R.strip i.2.1 b A).full := by
  let : FreeUl g.u := ⟨_, tendsto_nat_floor_atTop.comp g.time⟩
  by_cases h : 0 < b ∧ W.Bundle A
  · obtain ⟨c, hc⟩ := exists_chart g.u (fun i => R.eval i.2.1 i.2.2)
      (fun i => pWeight i.2.1.val) (fun _ => pWeight_pos _)
      (fun i => (R.strip i.2.1 b A).full) (fun _ => R.strip_local _ h.1 _ _)
      _ (fun _ => (R.scaled_strip _ h.1 _ h.2).le)
    exact ⟨c, fun _ _ => hc⟩
  obtain ⟨c, -⟩ := exists_chart g.u (fun i => R.eval i.2.1 i.2.2)
    (fun i => pWeight i.2.1.val) (fun _ => pWeight_pos _)
    (fun _ => ⊥) (fun _ => LocLen.local_bot _) 0 (fun _ => by simp)
  exact ⟨c, fun hb a => (h ⟨hb,a⟩).elim⟩

lemma construct [W.Strict] [R.Law] : Nonempty R.Atlas := by
  choose c hc using window_chart (R := R)
  let cut (b : ℝ) (A) (x : ℝ → W.G.Cut) (i : ℝ × R.base.Site) :=
    R.spec i.2.1 b A (x i.1)
  let downFn (L b : ℝ) (A) (i : ℝ × R.base.Site) :=
    R.down i.2.1 L b A
  have le (g) {b A x} (hb : 0 < b) (hx : W.VisibleSeq A x) :
      cut b A x ≤ (c g b A).top := by
    rw [hc _ _ _ hb hx.bundle]
    exact fun _ => R.spec_le _ hb (hx _)
  have fit (g) {b L A} (hb : 0 < b) (h : b ≤ L) (a : W.Bundle A) :
      (c g L A).Fits (c g b A) (downFn L b A) := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => pWeight_pos _⟩
    · rw [hc _ _ _ (hb.trans_le h) a]
      exact R.strip_local _ (hb.trans_le h) _ _
    · simp only [hc g b A hb a]
      rw [← (R.down_on i.2.1 hb h A).tgt]
      exact Arr.map_le_full ..
  refine ⟨{
    Lat g b A := (c g b A).Lat
    pin g b A x := (c g b A).lim (cut b A x)
    shorter {g L A} b := (c g L A).map (c g b A) (downFn L b A)
    pin_mono := ?_
    pin_full := ?_
    len_pin := ?_
    gap_pin := ?_
    shorter_pin := ?_
    gap_shorter := fun hb h a => (fit _ hb h a).gap_map
    shorter_sup := fun hb h a => (fit _ hb h a).map_sup
    relay_iff := ?_
  }⟩
  · intro g b A x y hb hx hy h
    exact (c g b A).mono (le g hb hy)
      fun _ => R.spec_mono _ hb (hx _) (hy _) (h _)
  · intro g b A hb a
    refine Eq.trans (congrArg (c g b A).lim ?_) (c g b A).lim_top
    rw [hc _ _ _ hb a]
    exact funext fun _ => R.spec_full _ hb a
  · intro g b A x hb hx
    apply tendsto_nhds_unique ((c g b A).tendsto_len (le g hb hx))
    refine (((hx.tendsto_ulen g.U).comp g.tendsto_U).const_mul b).congr fun _ => ?_
    exact (R.scaled_spec _ hb _ (hx _)).symm
  · intro g b A x y hb hx hy
    exact tendsto_nhds_unique ((c g b A).tendsto_gap (le g hb hx) (le g hb hy))
      (R.tendsto_dropObs hb g hx hy)
  · intro g b L A x hb h hx
    rw [(fit g hb h hx.bundle).map_lim (le g (hb.trans_le h) hx)]
    exact congrArg (c g b A).lim (funext fun _ => R.down_spec _ hb h (hx _))
  · intro g b L A x y x' y' hb h hx hy hx' hy'
    have hL := hb.trans_le h
    have src := inf_le_left (b := cut L A y) |>.trans (le g hL hx)
    have tgt := inf_le_left (b := cut b A y') |>.trans (le g hb hx')
    have ok := fit g hb h hx.bundle
    have t := (c g b A).tendsto_gap (ok.map_le src) tgt
    rw [← (c g L A).lim_inf (le g hL hx) (le g hL hy),
      ← (c g b A).lim_inf (le g hb hx') (le g hb hy'), ok.map_lim src,
      ← gap_eq_zero]
    exact ⟨tendsto_nhds_unique t, fun e => t.trans (le_of_eq (congrArg _ e))⟩

theorem atlas_task : C08.CoreTasks.Atlas :=
  fun _ _ _ _ _ => construct

end Conjectures.Bsd.RadcomC08Spine.Rotor

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Audit --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology MeasureTheory

 
lemma EvalBase.integral_le (B : EvalBase) (f : B.Site → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hi : ∀ p, Integrable (fun ω => f ⟨p,ω⟩) (B.μ p)) {r : ℝ}
    (h : ∀ s : Finset B.good, ∑ p ∈ s, pWeight p.val * ∫ ω, f ⟨p,ω⟩ ∂(B.μ p) ≤ r) :
    Integrable f B.β ∧ ∫ x, f x ∂B.β ≤ r := by
  have hf : Integrable f B.β := by
    apply B.integrable hi
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact summable_of_sum_le
      (fun p => mul_nonneg (pWeight_pos _).le (integral_nonneg fun _ => hn _)) h
  exact ⟨hf, le_of_tendsto' (B.hasSum_integral hf) h⟩

namespace Rotation
variable {B : EvalBase} {G : QGroup} {R : Rotation B G}
variable (obs : ℝ → B.Site → ℝ)
    (hn : ∀ n i, 0 ≤ obs n i)
    (hi : ∀ n, Integrable (obs n) B.β)
include hn hi

lemma Germ.tendsto_zero_of_integral (g : Germ R)
    (h : Tendsto (fun n => ∫ i, obs n i ∂B.β) g.U.toFilter (𝓝 0)) :
    Tendsto (fun i => obs i.1 i.2) g.u.toFilter (𝓝 0) := by
  obtain ⟨a, ha⟩ := exists_lt g.z.t
  obtain ⟨b, hb⟩ := exists_gt g.z.t
  apply Conjectures.Bsd.SeedC07.Rotation.Germ.tendsto_zero g (a := a) (b := b) ⟨ha,hb⟩
    (.of_forall fun n => (hi n).integrableOn)
  simp only [abs_of_nonneg (hn _ _)]
  exact squeeze_zero (fun n => integral_nonneg (hn n))
    (fun n => setIntegral_le_integral (hi n) (.of_forall (hn n))) h

lemma Haar.integral_lower_of_nonneg (H : R.Haar)
    {r : ℝ} (hb : ∀ n i, obs n i ≤ r)
    {u : Ultrafilter ℝ} (hu : u.toFilter ≤ atTop)
    {f : Z G → ℝ} (hf : Integrable f (kappa G))
    (h : ∀ g : Germ R, g.U = u → f g.z ≤ limUnder g.u.toFilter (Function.uncurry obs))
    {s : ℝ} (hs : s < ∫ z, f z ∂kappa G) :
    ∀ᶠ n in u.toFilter, s < ∫ i, obs n i ∂B.β := by
  let S (a : ℝ) := (Z.t (G := G)) ⁻¹' Set.Icc (-a) a
  have e : ⋃ a, S a = Set.univ := Set.eq_univ_of_forall fun z =>
    Set.mem_iUnion.mpr ⟨|z.t|, neg_abs_le _, le_abs_self _⟩
  have t := tendsto_setIntegral_of_monotone (s := S)
    (fun _ => measurableSet_Icc.preimage Z.continuous_t.measurable)
    (fun _ _ hab => Set.preimage_mono (Set.Icc_subset_Icc (neg_le_neg hab) hab))
    hf.integrableOn
  rw [e, setIntegral_univ] at t
  obtain ⟨a, ha⟩ := (t.eventually_const_lt hs).exists
  have low := H.integral_lower hu (a := -a) (b := a)
    (.of_forall fun n => (hi n).integrableOn) (C := r)
    (.of_forall fun n i _ => (abs_of_nonneg (hn n i)).trans_le (hb n i))
    hf.integrableOn (fun g le _ => h g (Ultrafilter.eq_of_le le)) s ha
  exact low.mono fun n hl => hl.trans_le (setIntegral_le_integral (hi n) (.of_forall (hn n)))

end Rotation
end Conjectures.Bsd.SeedC03

namespace Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology MeasureTheory

namespace Rotor
variable {W : Coh} [W.Strict] {G : QGroup} (R : Rotor W G) [R.Law]
variable {b : ℝ} (hb : 0 < b) {A : W.C.Ob} {X Y : W.G.Cut}
include hb

lemma eval_integrable (p) (a : W.Bundle A) {U}
    (h : U ≤ (R.strip p b A).full) :
    Integrable (fun ω => R.eval p ω U) (R.base.μ p) := by
  have m := Law.measurable p ((R.v p).local_red (R.duration_nonneg p hb) A) h
  refine .of_bound m.aestronglyMeasurable (b * W.r A * pWeight p.val) (.of_forall fun ω => ?_)
  have top := R.strip_local p hb ω A
  rw [Real.norm_eq_abs, abs_of_nonneg ((R.eval p ω).nonneg (top.of_le h)),
    ← (div_eq_iff (pWeight_pos _).ne').mp (R.scaled_strip p hb ω a)]
  exact (R.eval p ω).mono top h

lemma integral_discObs_place (p) (hx : W.Visible A X) (Y : W.G.Cut) :
    Integrable (fun ω => R.discObs ⟨p,ω⟩ b A X Y) (R.base.μ p) ∧
    pWeight p.val * ∫ ω, R.discObs ⟨p,ω⟩ b A X Y ∂(R.base.μ p) =
      (R.v p).cutDefect (R.duration p b) A.id X Y := by
  have h₁ := R.spec_le p hb hx
  have h₂ : R.spec p b A X ⊓ R.spec p b A Y ≤ (R.strip p b A).full :=
    inf_le_left.trans h₁
  have i₁ := R.eval_integrable hb p hx.bundle h₁
  have i₂ := R.eval_integrable hb p hx.bundle h₂
  have ig := (i₁.sub i₂).div_const (pWeight p.val)
  simp only [Pi.sub_apply] at ig
  have loc := (R.v p).local_red (R.duration_nonneg p hb) A

  simp only [discObs, dropObs, LocLen.gap]
  refine ⟨(integrable_const _).sub ig, ?_⟩
  rw [integral_sub (integrable_const _) ig, integral_const, probReal_univ, one_smul,
    integral_div, integral_sub i₁ i₂, Law.integral p loc h₁, Law.integral p loc h₂,
    mul_sub, mul_div_cancel₀ _ (pWeight_pos _).ne',
    (R.v p).cutDefect_id (R.duration_nonneg p hb) (R.spec_dom p hx),
    Law.weight p, one_mul]
  congr 1
  rw [duration, ← mul_assoc, mul_comm _ b]

lemma integral_discObs (hx : W.Reg A X) (hy : W.Reg A Y) :
    Integrable (fun i => R.discObs i b A X Y) R.base.β ∧
    ∫ i, R.discObs i b A X Y ∂R.base.β ≤ surplus W A X Y := by
  refine Conjectures.Bsd.SeedC03.EvalBase.integral_le R.base _
    (fun i => R.discObs_nonneg hb i hx.visible hy.visible)
    (fun p => (R.integral_discObs_place hb p hx.visible Y).1) fun s => ?_
  rw [Finset.sum_congr rfl (fun p _ => (R.integral_discObs_place hb p hx.visible Y).2),
    surplus, ← W.cutLoss_id hx.le hy.le]
  exact Coh.sum_cutDefect_le s R.v (fun p => R.duration p b)
    (fun _ _ _ _ ne => Law.coprime ne) (fun _ _ => R.duration_nonneg _ hb)
    (show (Arr.On (A.id) (A) (A)) from ⟨rfl, rfl⟩) hx hy

 

lemma surplus_lower {u : Ultrafilter ℝ} (hu : u.toFilter ≤ atTop)
    (N : ℕ) (x y : ℕ → ℝ → W.G.Cut)
    (hx : ∀ i < N, ∀ n, W.Reg A (x i n)) (hy : ∀ i < N, ∀ n, W.Reg A (y i n))
    (f : Z G → ℝ) (hf : Integrable f (kappa G))
    (h : ∀ g : Germ R.rotation, g.U = u →
      f g.z ≤ ∑ i ∈ Finset.range N, R.disc g b A (x i) (y i))
    (s : ℝ) (hs : s < ∫ z, f z ∂kappa G) :
    ∀ᶠ n in u.toFilter, s < ∑ i ∈ Finset.range N, surplus W A (x i n) (y i n) := by
  simp only [← Finset.mem_range] at hx hy
  let obs n (j : R.base.Site) := ∑ i ∈ Finset.range N, R.discObs j b A (x i n) (y i n)
  have hn n j : 0 ≤ obs n j :=
    Finset.sum_nonneg fun i hi => R.discObs_nonneg hb j (hx i hi n).visible (hy i hi n).visible
  have hb' n j : obs n j ≤ ∑ _i ∈ Finset.range N, b * W.r A :=
    Finset.sum_le_sum fun i hi => R.discObs_le hb j (hx i hi n).visible _
  have hi n i e := R.integral_discObs hb (hx i e n) (hy i e n)
  have hint n : Integrable (obs n) R.base.β :=
    integrable_finsetSum _ fun i e => (hi n i e).1

  have hl (g : Germ R.rotation) (e : g.U = u) :
      f g.z ≤ limUnder g.u.toFilter (Function.uncurry obs) := by
    have t : Tendsto (Function.uncurry obs) g.u.toFilter
        (𝓝 (∑ i ∈ Finset.range N, R.disc g b A (x i) (y i))) :=
      tendsto_finsetSum _ fun i m =>
        R.tendsto_discObs hb g (fun n => (hx i m n).visible) (fun n => (hy i m n).visible)
    exact (h g e).trans_eq t.limUnder_eq.symm
  filter_upwards [Conjectures.Bsd.SeedC03.Rotation.Haar.integral_lower_of_nonneg obs hn hint Law.haar hb' hu hf hl hs] with n low
  refine low.trans_le ?_
  unfold obs
  rw [integral_finsetSum _ (fun i e => (hi n i e).1)]
  exact Finset.sum_le_sum fun i e => (hi n i e).2

 

lemma disc_fixed_regular (g : Germ R.rotation) (hx : W.Reg A X) (hy : W.Reg A Y) :
    R.disc g b A (fun _ => X) (fun _ => Y) = 0 :=
  tendsto_nhds_unique (R.tendsto_discObs hb g hx.visible.seq hy.visible.seq)
    (Conjectures.Bsd.SeedC07.Rotation.Germ.tendsto_zero_fixed g (R.integral_discObs hb hx hy).1)

lemma disc_fixed [R.Atlas] (g : Germ R.rotation) (hx : W.Visible A X) (hy : W.Visible A Y) :
    R.disc g b A (fun _ => X) (fun _ => Y) = 0 := by
  obtain ⟨v, hv, tv⟩ := hx.approx
  obtain ⟨w, hw, tw⟩ := hy.approx
  apply tendsto_nhds_unique (Atlas.tendsto_disc_const g hb
    (fun i => (hv i).visible) (fun i => (hw i).visible) hx hy tv tw)

  exact tendsto_const_nhds.congr fun i => (R.disc_fixed_regular hb g (hv i) (hw i)).symm

lemma disc_cost_zero (g : Germ R.rotation) (a : W.Neutral A)
    {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Reg A (x n)) (hy : ∀ n, W.Reg A (y n))
    (dx : Tendsto (fun n => W.deg A (x n)) g.U.toFilter (𝓝 0))
    (dy : Tendsto (fun n => W.deg A (y n)) g.U.toFilter (𝓝 0)) :
    R.disc g b A x y = 0 := by
  let obs n j := R.discObs j b A (x n) (y n)
  have hn n j : 0 ≤ obs n j :=
    R.discObs_nonneg hb j (hx n).visible (hy n).visible
  have hi n := R.integral_discObs hb (hx n) (hy n)
  apply tendsto_nhds_unique (R.tendsto_discObs hb g
    (fun n => (hx n).visible) (fun n => (hy n).visible))
  apply Conjectures.Bsd.SeedC03.Rotation.Germ.tendsto_zero_of_integral obs hn (fun n => (hi n).1) g
  have h n : ∫ j, obs n j ∂R.base.β ≤ 0 - W.deg A (x n) - W.deg A (y n) :=
    (hi n).2.trans (sub_le_sub_right
      (sub_le_sub_right
        (add_nonpos (a.le ((hx n).inf (hy n))) (a.le ((hx n).sup (hy n)))) _) _)
  exact squeeze_zero (fun n => integral_nonneg (hn n)) h
    (by simpa using ((tendsto_const_nhds (x := (0:ℝ))).sub dx).sub dy)

lemma disc_cheap_zero [R.Atlas] [W.Metric] (g : Germ R.rotation) (a : W.Neutral A)
    {x y : ℝ → W.G.Cut}
    (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y)
    (cx : W.Cheap A g.U x) (cy : W.Cheap A g.U y) :
    R.disc g b A x y = 0 := by
  obtain ⟨x', hx', tx, dx⟩ := cx.approx a
  obtain ⟨y', hy', ty, dy⟩ := cy.approx a
  exact (Atlas.disc_eq_of_close g hb hx hy
    (fun n => (hx' n).visible) (fun n => (hy' n).visible) tx ty).trans
    (R.disc_cost_zero hb g a hx' hy' dx dy)

end Rotor
end Conjectures.Bsd.RadcomC08Spine

namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine

theorem Rotor.audit_task : C08.CoreTasks.Audit :=
  fun _ _ _ R _ _ => {
    disc_const := fun g {_ _ _ _} hb => Conjectures.Bsd.RadcomC08Spine.Rotor.disc_fixed R hb g
    disc_cheap := fun g {_ _ _ _} hb a => Conjectures.Bsd.RadcomC08Spine.Rotor.disc_cheap_zero R hb g a
    lower := fun {_ _} N {_} x y hb hu => Conjectures.Bsd.RadcomC08Spine.Rotor.surplus_lower R hb hu N x y
  }

end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Kernel.Basic
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} {G : QGroup} {T : Kernel W G} (h : T.Basic) (P Q : Profile G)

include h

lemma ker_le : T.ker P ≤ (W.η.ob T.obj).full := (h.visible P).le

lemma ker_anti : Antitone T.ker := by
  intro P Q hle
  rw [← sup_eq_right.mpr hle, h.ker_sup]
  exact inf_le_left

lemma ker_eq_bot : T.ker P = ⊥ ↔ T.width ≤ P.mass := by
  rw [le_bot_iff.symm, ← gap_eq_zero, gap_of_ge bot_le, Cut.len_bot, sub_zero, h.len_ker, mul_eq_zero_iff_left h.ρ_pos.ne']
  exact max_eq_right_iff.trans sub_nonpos

lemma ker_full_of_mass {P : Profile G} (hp : P.mass = 0) :
    T.ker P = (W.η.ob T.obj).full := by
  refine eq_of_len_eq (h.ker_le P) ?_
  rw [h.len_ker, hp, sub_zero, max_eq_left h.width_nonneg, ← h.rank]
  rfl

lemma ker_zero : T.ker 0 = (W.η.ob T.obj).full := h.ker_full_of_mass Profile.mass_zero

lemma gap_full_ker :
    gap (W.η.ob T.obj).full (T.ker P) = T.ρ * min P.mass T.width := by
  rw [gap_of_ge (h.ker_le P)]
  change W.r _ - _ = _
  rw [h.rank, h.len_ker, ← mul_sub, sub_sup, sub_sub_cancel, sub_zero]

lemma gap_full_ker_le : gap (W.η.ob T.obj).full (T.ker P) ≤ T.ρ * P.mass := by
  rw [h.gap_full_ker]
  exact mul_le_mul_of_nonneg_left (min_le_left ..) h.ρ_pos.le

omit h in
private lemma sub_max_sub (a b : ℝ) (hb : 0 ≤ b) :
    max a 0 - max (a - b) 0 = min b (max a 0) := by
  obtain ha | ha := le_total a 0
  · rw [max_eq_right ha, max_eq_right (sub_nonpos.mpr (ha.trans hb)), min_eq_right hb, sub_zero]
  · rw [max_eq_left ha, sub_sup, sub_sub_cancel, sub_zero]

lemma gap_ker :
    gap (T.ker P) (T.ker Q) =
      T.ρ * min (Q - P).mass (max (T.width - P.mass) 0) := by
  have eq : P ⊔ Q = P + (Q - P) := Profile.ext fun z => by
    rw [Profile.add_apply, Profile.sub_apply, add_sup, add_sub_cancel, add_zero]
    exact sup_comm ..
  rw [gap_eq, ← h.ker_sup, h.len_ker, h.len_ker, eq, Profile.mass_add,
    ← sub_sub, ← mul_sub, sub_max_sub _ _ (Q - P).mass_nonneg]

lemma gap_ker_le : gap (T.ker P) (T.ker Q) ≤ T.ρ * (Q - P).mass := by
  rw [h.gap_ker]
  exact mul_le_mul_of_nonneg_left (min_le_left ..) h.ρ_pos.le

lemma gap_ker_add_le : gap (T.ker P) (T.ker (P + Q)) ≤ T.ρ * Q.mass := by
  simpa using h.gap_ker_le P (P + Q)

lemma dist_ker_le : dist (T.ker P) (T.ker Q) ≤ T.ρ * dist P Q := by
  rw [Cut.dist_eq, d1_eq, dist_comm, Profile.dist_eq_mass_sub_add_mass_sub, mul_add]
  exact add_le_add (h.gap_ker_le P Q) (h.gap_ker_le Q P)

lemma ker_lipschitz : LipschitzWith ⟨T.ρ, h.ρ_pos.le⟩ T.ker :=
  .of_dist_le_mul h.dist_ker_le

lemma continuous_ker : Continuous T.ker := h.ker_lipschitz.continuous

lemma ker_le_of_ae {P Q : Profile G} (hle : P.toFun ≤ᵐ[kappa G] Q) : T.ker Q ≤ T.ker P := by
  apply le_of_gap
  exact (h.gap_ker_le Q P).trans (by rw [P.mass_sub_eq_zero_iff Q |>.mpr hle, mul_zero])

lemma len_ker_of_le (hle : P.mass ≤ T.width) :
    len (T.ker P) = T.ρ * (T.width - P.mass) := by
  rw [h.len_ker, max_eq_left (sub_nonneg.mpr hle)]

lemma gap_full_ker_of_le (hle : P.mass ≤ T.width) :
    gap (W.η.ob T.obj).full (T.ker P) = T.ρ * P.mass := by
  rw [h.gap_full_ker, min_eq_left hle]

lemma ker_inf (hmass : (P ⊔ Q).mass ≤ T.width) :
    T.ker (P ⊓ Q) = T.ker P ⊔ T.ker Q := by
  symm
  apply eq_of_len_eq (sup_le (h.ker_anti inf_le_left) (h.ker_anti inf_le_right))
  rw [← add_right_inj (len (T.ker P ⊓ T.ker Q)), len_val, ← h.ker_sup]
  have hp : P.mass ≤ T.width := (Profile.mass_mono le_sup_left).trans hmass
  have hq : Q.mass ≤ T.width := (Profile.mass_mono le_sup_right).trans hmass
  rw [h.len_ker_of_le _ hp, h.len_ker_of_le _ hq, h.len_ker_of_le _ hmass,
      h.len_ker_of_le _ ((Profile.mass_mono inf_le_left).trans hp),
      ← mul_add, ← mul_add, sub_add_sub_comm, sub_add_sub_comm T.width (P ⊔ Q).mass,
      ← Profile.mass_add, ← Profile.mass_add]
  have e : (P ⊔ Q) + (P ⊓ Q) = P + Q := Profile.ext fun z =>
    max_add_min (P z) (Q z)
  rw [e]

lemma le_ker_finset_sup {ι : Type*} (s : Finset ι) (P : ι → Profile G)
    {U : W.G.Cut} (hu : U ≤ (W.η.ob T.obj).full) :
    U ≤ T.ker (s.sup P) ↔ ∀ i ∈ s, U ≤ T.ker (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    change _ ≤ T.ker 0 ↔ _
    simp [h.ker_zero, hu]
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, h.ker_sup, le_inf_iff, ih, Finset.forall_mem_insert]

lemma ker_finset_sup' {ι : Type*} (s : Finset ι) (hne : s.Nonempty) (P : ι → Profile G) :
    T.ker (s.sup P) = s.inf' hne (fun i => T.ker (P i)) := by
  obtain ⟨i, hi⟩ := hne
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun _ hm => h.ker_anti (Finset.le_sup hm)
  · exact (h.le_ker_finset_sup _ _ ((Finset.inf'_le _ hi).trans (h.ker_le _))).mpr
      fun _ hm => Finset.inf'_le _ hm

end Conjectures.Bsd.RadcomC08Spine.Kernel.Basic

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.PinPair --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Kernel
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Rotor Rotor.Atlas Filter

variable {W : Coh} {G : QGroup} (T : Kernel W G) {R : Rotor W G}

 
def sweep (g : Germ R.rotation) (P : Profile G) : ℝ → W.G.Cut :=
  fun n => T.ker (P.rt (g.z⁻¹ * Z.tau (-n)))

lemma sweep_rt (g : Germ R.rotation) (P : Profile G) :
    T.sweep g (P.rt g.z) = fun n => T.ker (P.rt (Z.tau (-n))) := by
  funext n
  rw [sweep, Profile.rt_rt, mul_inv_cancel_left]

lemma fusion_iff_relay (g : Germ R.rotation) (P Q D : Profile G) (L b : ℝ) :
    T.Fusion R g P Q D L b ↔
      R.Relay g L b T.obj (fun _ => T.ker P) (T.sweep g Q) (fun _ => T.ker D) (T.sweep g D) :=
  .rfl

section
variable [R.Atlas]

 
def high (g : Germ R.rotation) (b : ℝ) (P : Profile G) : Lat g b T.obj :=
  pin g b T.obj (fun _ => T.ker P)

 
def low (g : Germ R.rotation) (b : ℝ) (P : Profile G) : Lat g b T.obj :=
  pin g b T.obj (T.sweep g P)

end

namespace Input

variable {T} (h : T.Input R) (g : Germ R.rotation)
include h

lemma visible_sweep (P : Profile G) : W.VisibleSeq T.obj (T.sweep g P) :=
  fun _ => h.visible _

lemma cheap_sweep (P : Profile G) : W.Cheap T.obj atTop (T.sweep g P) := by
  unfold sweep
  simp only [← Profile.rt_rt]
  exact h.cheap _

lemma ulen_sweep (P : Profile G) :
    ulen g.U (T.sweep g P) = len (T.ker P) := by
  simp only [ulen, sweep, h.len_ker, Profile.mass_rt]
  exact tendsto_const_nhds.limUnder_eq

variable [R.Atlas] {b L : ℝ} (hb : 0 < b)
include hb

lemma len_high (P : Profile G) : len (T.high g b P) = b * len (T.ker P) :=
  len_pin_const g hb (h.visible _)

lemma len_low (P : Profile G) : len (T.low g b P) = b * len (T.ker P) := by
  rw [low, len_pin g hb (h.visible_sweep g P), h.ulen_sweep]

lemma high_zero : T.high g b 0 = ⊤ := by
  rw [high, show (fun _ : ℝ => T.ker 0) = fun _ => (W.η.ob T.obj).full from funext fun _ => h.ker_zero]
  exact pin_full g hb h.neutral.bundle

lemma low_zero : T.low g b 0 = ⊤ := by
  unfold low sweep
  simp only [Profile.rt_zero, h.ker_zero]
  exact pin_full g hb h.neutral.bundle

lemma high_anti : Antitone (T.high g b) :=
  fun _ _ e => pin_mono g hb (h.visible _).seq (h.visible _).seq (fun _ => h.ker_anti e)

lemma low_anti : Antitone (T.low g b) :=
  fun _ _ e => pin_mono g hb (h.visible_sweep g _) (h.visible_sweep g _)
    (fun _ => h.ker_anti (Profile.rt_mono e _))

lemma shorter_high (hl : b ≤ L) (P : Profile G) :
    shorter b (T.high g L P) = T.high g b P :=
  shorter_pin g hb hl (h.visible _).seq

lemma shorter_low (hl : b ≤ L) (P : Profile G) :
    shorter b (T.low g L P) = T.low g b P :=
  shorter_pin g hb hl (h.visible_sweep g _)

lemma fusion_iff (hl : b ≤ L) {P Q D : Profile G} :
    T.Fusion R g P Q D L b ↔
      shorter b (T.high g L P ⊓ T.low g L Q) ≤ T.high g b D ⊓ T.low g b D :=
  (T.fusion_iff_relay ..).trans
    (relay_iff g hb hl (h.visible _).seq (h.visible_sweep g _)
      (h.visible _).seq (h.visible_sweep g _))

variable [R.Audit]

lemma high_sup (P Q : Profile G) :
    T.high g b (P ⊔ Q) = T.high g b P ⊓ T.high g b Q := by
  unfold high
  rw [h.ker_sup, pin_const_inf g hb (h.visible _) (h.visible _)]

lemma low_sup (P Q : Profile G) :
    T.low g b (P ⊔ Q) = T.low g b P ⊓ T.low g b Q := by
  have e : T.sweep g (P ⊔ Q) = T.sweep g P ⊓ T.sweep g Q := by
    funext n
    rw [sweep, Profile.rt_sup, h.ker_sup]
    rfl
  rw [low, e]
  have p := h.visible_sweep g P
  have q := h.visible_sweep g Q
  exact pin_inf g hb p q
    (disc_cheap g hb p q h.neutral (h.cheap_sweep ..) (h.cheap_sweep ..))

lemma gap_high (P Q : Profile G) :
    gap (T.high g b P) (T.high g b Q) = b * gap (T.ker P) (T.ker Q) :=
  gap_pin_const g hb (h.visible _) (h.visible _)

lemma gap_low (P Q : Profile G) :
    gap (T.low g b P) (T.low g b Q) = b * gap (T.ker P) (T.ker Q) := by
  rw [gap_eq, ← h.low_sup g hb, h.len_low g hb, h.len_low g hb, h.ker_sup,
    ← mul_sub, ← gap_eq]

omit [R.Audit] in
private lemma continuous_of_gap {f : Profile G → Lat g b T.obj}
    (he : ∀ P Q, gap (f P) (f Q) = b * gap (T.ker P) (T.ker Q)) :
    Continuous f := by
  apply LipschitzWith.continuous (K := ⟨b * T.ρ, mul_nonneg hb.le h.ρ_pos.le⟩)
  refine .of_dist_le_mul fun P Q => ?_
  rw [dist_eq_d1, d1_eq, he, he, ← mul_add]
  change b * dist (T.ker P) (T.ker Q) ≤ b * T.ρ * dist P Q
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.dist_ker_le ..) hb.le

lemma continuous_high : Continuous (T.high g b) :=
  continuous_of_gap h g hb (h.gap_high g hb)

lemma continuous_low : Continuous (T.low g b) :=
  continuous_of_gap h g hb (h.gap_low g hb)

omit [R.Audit]
variable [R.Fuse]

 
lemma fuse_seq {P Q D : Profile G}
    (hd : ∀ z, 0 < D z → D z + b / z.R ≤ P z + Q z)
    {x} (hx : W.VisibleSeq T.obj x)
    (hp : x ≤ fun _ => T.ker P) (hq : x ≤ T.sweep g Q) :
    pin g b T.obj x ≤ T.high g b D ⊓ T.low g b D := by
  let L := D.rev.height + b
  have hL : b ≤ L := le_add_of_nonneg_left D.rev.height_nonneg
  have pL := hb.trans_le hL
  rw [← shorter_pin g hb hL hx]
  have hle : pin g L T.obj x ≤ T.high g L P ⊓ T.low g L Q :=
    le_inf (pin_mono g pL hx (h.visible _).seq hp)
      (pin_mono g pL hx (h.visible_sweep g Q) hq)
  refine (shorter_mono g hb hL h.neutral.bundle hle).trans ?_
  rw [← h.fusion_iff g hb hL]
  apply Fuse.fusion g _ _ _ h hb hL
  intro z hz
  refine le_min (hd z hz) ((le_div_iff₀ z.R_pos).mpr ?_)
  rw [add_mul, div_mul_cancel₀ _ z.R_pos.ne', mul_comm, ← Profile.rev_inv]
  exact add_le_add_left (D.rev.le_height _) _

lemma high_le_low {P D : Profile G}
    (hd : ∀ z, 0 < D z → D z + b / z.R ≤ P z) :
    T.high g b P ≤ T.low g b D := by
  have hd' : ∀ z, 0 < D z → D z + b / z.R ≤ P z + (0 : Profile G) z := by simpa
  refine (h.fuse_seq g hb hd' (h.visible _).seq le_rfl ?_).trans inf_le_right
  intro n
  rw [sweep, Profile.rt_zero, h.ker_zero]
  exact (h.visible _).le

lemma low_le_high {P D : Profile G}
    (hd : ∀ z, 0 < D z → D z + b / z.R ≤ P z) :
    T.low g b P ≤ T.high g b D := by
  have hd' : ∀ z, 0 < D z → D z + b / z.R ≤ (0 : Profile G) z + P z := by simpa
  refine (h.fuse_seq g hb hd' (h.visible_sweep g _) ?_ le_rfl).trans inf_le_left
  rw [h.ker_zero]
  exact (h.visible_sweep g _).le

end Input
end Conjectures.Bsd.RadcomC08Spine.Kernel

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Bill --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Kernel
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology MeasureTheory Rotor

variable {W : Coh} {G : QGroup} {R : Rotor W G}
variable {T : Kernel W G} {F P Q : Profile G} {z : Z G}
variable {M Y : W.G.Cut} {ε : ℝ}

 
def curtain (T : Kernel W G) (P : Profile G) (n : ℝ) : W.G.Cut :=
  T.ker (P.rt (Z.tau (-n)))

namespace Normal

variable (t : T.Normal R)
include t

lemma curtain_len (hp : P.mass ≤ T.width) (n : ℝ) :
    len (T.curtain P n) = T.width - P.mass := by
  rw [curtain, t.len_eq, Profile.mass_rt, max_eq_left (sub_nonneg.mpr hp)]

lemma curtain_sup (hm : P.mass + F.mass ≤ T.width) :
    ∀ᶠ n in atTop, T.curtain P n ⊔ T.ker F = (W.η.ob T.obj).full := by
  filter_upwards [Z.tendsto_tau_neg_early.eventually (F.eventually_disjoint_early P)] with n hn
  rw [curtain, sup_comm, ← t.ker_inf, hn.eq_bot]
  · exact t.ker_zero
  · let Q := P.rt (Z.tau (-n))
    have h : F ⊔ Q ≤ Q + F := fun x =>
      max_le (le_add_of_nonneg_left (Q.nonneg x)) (le_add_of_nonneg_right (F.nonneg x))
    refine (Profile.mass_mono h).trans ?_
    unfold Q
    rwa [Profile.mass_add, Profile.mass_rt]

variable {x x' : ℝ → W.G.Cut} [R.Atlas] [R.Fuse]
open Rotor.Atlas

private lemma rect_disc (g : Germ R.rotation) (hr : P.Rect Q F)
    (hy : W.Visible T.obj Y) (hyle : T.ker F ≤ Y)
    (hx : W.VisibleSeq T.obj x) (hxle : x ≤ T.curtain P)
    {L : ℝ} (hL : Q.rev.height < L) :
    g.z.R * Q g.z * ugap g.U x (fun _ => Y) ≤ R.disc g L T.obj x (fun _ => Y) := by
  rcases (Q.nonneg g.z).eq_or_lt with hz | hz
  · rw [← hz, mul_zero, zero_mul]
    exact disc_nonneg g (Q.rev.height_nonneg.trans_lt hL) hx hy.seq
  let b := g.z.R * Q g.z
  have hb : 0 < b := mul_pos g.z.R_pos hz
  have hbL : b ≤ L := by
    rw [show b = Q.rev g.z⁻¹ from (Q.rev_inv g.z).symm]
    exact (Q.rev.le_height _).trans hL.le
  refine le_trans ?_ (disc_mono g hb hx hy.seq hbL)
  have cross : T.low g b (P.rt g.z) ≤ T.high g b F := by
    apply t.low_le_high g hb
    intro y hy'
    apply le_of_mul_le_mul_left _ y.R_pos
    rw [mul_add, mul_div_cancel₀ _ y.R_pos.ne', add_comm]
    exact hr hz hy'
  have heart : pin g b T.obj x ≤ pin g b T.obj (fun _ => Y) := by
    refine le_trans (pin_mono g hb hx (t.visible_sweep g (P.rt g.z)) ?_) (cross.trans ?_)
    · intro n
      rw [sweep, Profile.rt_rt, mul_inv_cancel_left]
      exact hxle n
    · exact pin_mono g hb (t.visible _).seq hy.seq (fun _ => hyle)
  rw [disc, ← gap_pin g hb hx hy.seq, gap_of_le heart, sub_zero]

variable [R.Audit]

private lemma rect_surplus (hr : P.Rect Q F) (hy : W.Reg T.obj Y) (hyle : T.ker F ≤ Y)
    (hx : W.VisibleSeq T.obj x) (hxle : x ≤ T.curtain P)
    (hx' : ∀ n, W.Reg T.obj (x' n))
    (hc : Tendsto (fun n => dist (x n) (x' n)) atTop (𝓝 0))
    (he : 0 < ε) :
    ∀ᶠ n in atTop, Q.comass * gap (x n) Y - ε ≤ surplus W T.obj (x' n) Y := by
  obtain ⟨L,hL⟩ := exists_gt Q.rev.height
  have hL' := Q.rev.height_nonneg.trans_lt hL
  have vx' : W.VisibleSeq T.obj x' := fun n => (hx' n).visible
  have vy := hy.visible
  apply mem_iff_ultrafilter.mpr
  intro u hu
  let c := ugap u x (fun _ => Y)
  let f := fun z : Z G => z.R * Q z * c
  have lower (g : Germ R.rotation) (hg : g.U = u) :
      f g.z ≤ R.disc g L T.obj x' (fun _ => Y) := by
    rw [← disc_eq_of_close g hL' hx vy.seq vx' vy.seq (hc.mono_left g.U_le) (by simp)]
    unfold f c
    rw [← hg]
    exact t.rect_disc g hr vy hyle hx hxle hL
  obtain ⟨s,hs,hs'⟩ := exists_between (sub_lt_self (Q.comass * c) he)
  have hs'' : s < ∫ z, f z ∂kappa G := by
    unfold f
    rw [integral_mul_const]
    exact hs'
  have lo : ∀ᶠ n in u.toFilter, s < surplus W T.obj (x' n) Y := by
    simpa using Audit.lower (R := R) 1 (fun _ => x') (fun _ _ => Y) hL' hu
      (fun _ _ => hx') (fun _ _ _ => hy)
      f (Q.integrable_R.mul_const c) (by simpa) s hs''
  have up := ((hx.tendsto_ugap vy.seq u).const_mul Q.comass |>.sub_const ε).eventually
    (gt_mem_nhds hs)
  exact (up.and lo).mono fun _ ⟨a,b⟩ => (lt_trans a b).le

private lemma upper_deg_rect [W.Metric] (hr : P.Rect Q F)
    (hm : P.mass + F.mass ≤ T.width)
    (hy : W.Reg T.obj Y) (hyle : T.ker F ≤ Y) :
    Q.comass * (T.width - len Y) + W.deg T.obj Y ≤ 0 := by
  have cheap : W.Cheap T.obj atTop (T.curtain P) := t.cheap P
  have vc : W.VisibleSeq T.obj (T.curtain P) := fun _ => t.visible _
  obtain ⟨x,hx,hc,hd⟩ := cheap.approx t.neutral
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hb := t.rect_surplus hr hy hyle vc le_rfl hx hc (half_pos hδ)
  have ha : ∀ᶠ n in atTop, -(δ/2) < W.deg T.obj (x n) :=
    hd.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos hδ)))
  obtain ⟨n,a,b,s⟩ := (ha.and (hb.and (t.curtain_sup hm))).exists
  have s' : T.curtain P n ⊔ Y = (W.η.ob T.obj).full :=
    le_antisymm (sup_le (vc.le n) hy.le) (s.symm.trans_le (sup_le_sup_left hyle _))
  have r : len (W.η.ob T.obj).full = T.width := t.rank_eq
  rw [gap_eq_sup, s', r, surplus] at b
  linear_combination b + t.neutral.le ((hx n).inf hy) + t.neutral.le ((hx n).sup hy) + a.le

omit t [R.Atlas] [R.Fuse] [R.Audit] in
private lemma uniform {X : Type*} {A B : ℝ → X → Prop}
    (ha : ∀ n, ∃ x, A n x)
    (hb : ∀ x : ℝ → X, (∀ n, A n (x n)) → ∀ᶠ n in atTop, B n (x n)) :
    ∀ᶠ n in atTop, ∀ x, A n x → B n x := by
  have h n : ∃ x, A n x ∧ (B n x → ∀ y, A n y → B n y) := by
    by_cases hh : ∀ y, A n y → B n y
    · obtain ⟨x,hx⟩ := ha n
      exact ⟨x,hx,fun _ => hh⟩
    · push Not at hh
      obtain ⟨x,hx,hx'⟩ := hh
      exact ⟨x,hx,fun h => False.elim (hx' h)⟩
  choose x hx hx' using h
  exact (hb x hx).mono hx'

private lemma all_rect (hr : P.Rect Q F) (hy : W.Reg T.obj Y)
    (hyle : T.ker F ≤ Y) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ X, (W.Reg T.obj X ∧ X ≤ T.curtain P n) →
      Q.comass * gap X Y - ε ≤ surplus W T.obj X Y := by
  apply uniform (fun _ => ⟨⊥, t.neutral.bundle.reg_bot, bot_le⟩)
  exact fun x hx => t.rect_surplus hr hy hyle (fun n => (hx n).1.visible)
    (fun n => (hx n).2) (fun n => (hx n).1) (by simp) he

omit t [R.Atlas] [R.Fuse] [R.Audit] in
private lemma proxy (hp : P.Lsc) {s : ℝ} (hs : s < P.mass) (z : Z G) :
    ∃ Q : Profile G, z.R * s ≤ Q.comass ∧
      ∃ δ > 0, ∀ ⦃F : Profile G⦄, F.ThinAt z δ → P.Rect Q F := by
  obtain ⟨p,h⟩ := hp.exhaust
  obtain ⟨n,hn⟩ := ((Profile.continuous_mass.continuousAt.tendsto.comp h.tendsto).eventually
    (lt_mem_nhds hs)).exists
  refine ⟨(p n).rev.rt z, ?_, ?_⟩
  · rw [Profile.comass_rt, Profile.comass_rev]
    exact mul_le_mul_of_nonneg_left (show s < (p n).mass from hn).le z.R_pos.le
  · obtain ⟨δ,hd,r⟩ := (h.below n).rev.thin_rect hp.rev
    refine ⟨δ,hd,fun F hF => ?_⟩
    simpa only [Profile.rev_rev] using (r hF).rev

omit [R.Atlas] [R.Fuse] [R.Audit] in
private lemma smaller_mass {X : W.G.Cut} (hx : X ≤ (W.η.ob T.obj).full)
    (hy : T.ker F ≤ Y) :
    gap X Y ≤ F.mass := by
  refine (gap_mono hx hy).trans ?_
  simpa only [t.unit, one_mul] using t.gap_full_ker_le F

 
lemma ceiling [W.Metric] (hw : 0 < T.width) (z : Z G) (he : 0 < ε) :
    ∃ δ > 0, ∀ ⦃F : Profile G⦄, F.ThinAt z δ → F.mass ≤ δ →
      ∀ ⦃Y⦄, W.Reg T.obj Y → T.ker F ≤ Y →
        z.R * T.width * (T.width - len Y) + W.deg T.obj Y ≤ ε * z.R * F.mass := by
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hw (sub_lt_self T.width he))
  obtain ⟨P,hp,rfl⟩ := ST.exists_profile_mass G (le_of_max_le_left ha.le)
  obtain ⟨Q,hq,δ,hd,r⟩ := proxy (P := P) hp.lowerSemicontinuous (max_lt_iff.mp ha).2 z
  refine ⟨min δ (T.width - P.mass), lt_min hd (sub_pos.mpr ha'),
    fun F hF hm Y hy hyle => ?_⟩
  have rect := r (hF.mono (min_le_left ..))
  have small := hm.trans (min_le_right ..)
  have ceiling := t.upper_deg_rect rect (by linarith only [small]) hy hyle
  have eq : gap (W.η.ob T.obj).full Y = T.width - len Y := by
    rw [gap_of_ge hy.le, ← t.rank_eq]
    rfl
  have hg : 0 ≤ T.width - len Y := eq ▸ gap_nonneg _ _
  have hm' := t.smaller_mass le_rfl hyle
  rw [eq] at hm'
  have hz := z.R_pos
  linear_combination ceiling + (T.width - len Y) * hq + (ε * z.R) * hm'

 
lemma billing (hp : P.Lsc) (z : Z G) (he : 0 < ε) :
    ∃ δ > 0, ∀ ⦃F : Profile G⦄, F.ThinAt z δ → 0 < F.mass →
      W.Reg T.obj (T.ker F) →
        ∀ᶠ n in atTop, ∀ ⦃X⦄, W.Reg T.obj X → X ≤ T.curtain P n →
          z.R * P.mass * gap X (T.ker F) ≤
            surplus W T.obj X (T.ker F) + ε * z.R * F.mass := by
  obtain ⟨Q,hq,δ,hd,r⟩ := proxy hp (sub_lt_self _ (half_pos he)) z
  refine ⟨δ,hd,fun F hF hm hy => ?_⟩
  have hz := z.R_pos
  have fee : 0 < (ε / 2) * z.R * F.mass := by positivity
  filter_upwards [t.all_rect (r hF) hy le_rfl fee] with n hn X hx hxle
  have h := hn X ⟨hx,hxle⟩
  have hg := gap_nonneg X (T.ker F)
  have small := t.smaller_mass (F := F) hx.le le_rfl
  linear_combination h + gap X (T.ker F) * hq + (ε / 2 * z.R) * small

end Normal
end Conjectures.Bsd.RadcomC08Spine.Kernel

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Cells --- -/
open Set Filter MeasureTheory Bornology
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08

 
theorem cell_induction {α β : Type*} [MeasurableSpace α]
    [PseudoMetricSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {s : Set α} (hs : MeasurableSet s) {f : α → β} (hf : Measurable f)
    (hb : TotallyBounded (f '' s)) {ε : ℝ} (hε : 0 < ε)
    (P : Set α → Prop)
    (union : ∀ ⦃a b⦄, a ⊆ s → b ⊆ s → MeasurableSet a → MeasurableSet b →
      Disjoint a b → P a → P b → P (a ∪ b))
    (small : ∀ ⦃a⦄, a ⊆ s → MeasurableSet a →
      (∀ ⦃x⦄, x ∈ a → ∀ ⦃y⦄, y ∈ a → dist (f x) (f y) < ε) → P a) :
    P s := by
  obtain ⟨T,hT,h⟩ := Metric.totallyBounded_iff.mp hb (ε / 2) (half_pos hε)
  suffices ∀ a ⊆ s, MeasurableSet a →
      (∀ x ∈ a, ∃ t ∈ T, dist (f x) t < ε / 2) → P a by
    apply this _ le_rfl hs
    intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (h (mem_image_of_mem _ hx))
    exact ⟨i,hi,hxi⟩
  clear h
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    intro a ha hma hc
    apply small ha hma
    intro x hx
    obtain ⟨_, ht, _⟩ := hc x hx
    exact ht.elim
  | @insert t T _ _ ih =>
    intro a ha hma hc
    let U := f ⁻¹' Metric.ball t (ε / 2)
    have hm : MeasurableSet U := Metric.isOpen_ball.measurableSet.preimage hf
    have ha₁ : a \ U ⊆ s := sdiff_subset.trans ha
    have ha₂ : a ∩ U ⊆ s := inter_subset_left.trans ha
    rw [← sdiff_union_inter a U]
    apply union ha₁ ha₂ (hma.diff hm) (hma.inter hm) disjoint_sdiff_inter
    · apply ih _ ha₁ (hma.diff hm)
      intro x hx
      obtain ⟨t',rfl|ht,hxt⟩ := hc x hx.1
      · exact (hx.2 hxt).elim
      · exact ⟨t',ht,hxt⟩
    · apply small ha₂ (hma.inter hm)
      intro x hx y hy
      exact (dist_triangle_right _ _ t).trans_lt <| (add_lt_add
        (show dist _ _ < ε / 2 from hx.2) (show dist _ _ < ε / 2 from hy.2)).trans_eq
          (add_halves ε)

 
lemma exists_exp_mul_le (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃s t a : ℝ⦄, s ≤ t + δ → 0 ≤ a → a ≤ M →
      Real.exp s * a ≤ Real.exp t * (a + ε) := by
  obtain ⟨δ,hδ,h⟩ : ∃ δ > 0, (Real.exp δ - 1) * M < ε := by
    have h' : ∀ᶠ d in nhds (0:ℝ), (Real.exp d - 1) * M < ε :=
      ((Real.continuous_exp.sub continuous_const).mul continuous_const).continuousAt.eventually
        (gt_mem_nhds (by simpa using hε))
    exact (eventually_mem_nhdsWithin.and (h'.filter_mono (nhdsWithin_le_nhds
      (s := Ioi (0:ℝ))))).exists
  refine ⟨δ,hδ,?_⟩
  intro s t a hst ha haM
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hst) ha).trans ?_
  rw [Real.exp_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos t).le
  rw [← sub_le_iff_le_add', ← sub_one_mul]
  exact (mul_le_mul_of_nonneg_left haM (sub_nonneg.mpr (Real.one_le_exp hδ.le))).trans h.le

namespace Z

variable {G : QGroup} {x y : Z G}

lemma dist_t_le (x y : Z G) : dist x.t y.t ≤ dist x y :=
  le_max_left _ _

lemma t_le_add {d : ℝ} (h : dist x y ≤ d) : x.t ≤ y.t + d :=
  sub_le_iff_le_add'.mp <| (le_abs_self _).trans ((dist_t_le ..).trans h)

lemma R_le_mul_exp {d : ℝ} (h : dist x y ≤ d) : x.R ≤ y.R * Real.exp d :=
  (Real.exp_le_exp.mpr (t_le_add h)).trans_eq (Real.exp_add ..)

lemma R_le_exp_mul {d : ℝ} (h : dist x y ≤ d) : x.R ≤ Real.exp d * y.R :=
  (R_le_mul_exp h).trans_eq (mul_comm ..)

 
lemma exists_R_mul_le (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃x y : Z G⦄ ⦃a : ℝ⦄, dist x y ≤ δ → 0 ≤ a → a ≤ M →
      x.R * a ≤ y.R * (a + ε) := by
  obtain ⟨δ,hδ,h⟩ := exists_exp_mul_le M hε
  exact ⟨δ,hδ,fun _ _ _ hxy => h (t_le_add hxy)⟩

end Z
end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Pays --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Rotor
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine Conjectures.Bsd.C08Opt
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Metric

variable {W : Coh} {A : W.C.Ob} {u : Ultrafilter ℝ}
variable {x y x' y' : ℝ → W.G.Cut} {q s : ℝ}

 
structure Approximant (W : Coh) (u : Ultrafilter ℝ) (A : W.C.Ob)
    (x x' : ℝ → W.G.Cut) : Prop where
  visible : W.VisibleSeq A x
  reg (n) : W.Reg A (x' n)
  close : Tendsto (fun n => dist (x n) (x' n)) u.toFilter (𝓝 0)

namespace Approximant
variable (hx : Approximant W u A x x')
include hx

lemma seq : W.VisibleSeq A x' :=
  fun n => (hx.reg n).visible

lemma tendsto_len : Tendsto (fun n => len (x' n)) u.toFilter (𝓝 (ulen u x)) :=
  (hx.visible.tendsto_ulen _).congr_dist <|
    squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_sub_le_d1 ..) hx.close

lemma inf (hy : Approximant W u A y y') :
    Approximant W u A (x ⊓ y) (x' ⊓ y') where
  visible := hx.visible.inf hy.visible
  reg n := (hx.reg n).inf (hy.reg n)
  close := squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_inf_le (x n) (y n) (x' n) (y' n)) (by simpa using hx.close.add hy.close)

lemma disc {G : QGroup} {R : Rotor W G} [R.Atlas] (hy : Approximant W u A y y')
    {g : Germ R.rotation} (e : g.U = u) {b : ℝ} (hb : 0 < b) :
    R.disc g b A x y = R.disc g b A x' y' := by
  subst u
  exact Atlas.disc_eq_of_close g hb hx.visible hy.visible hx.seq hy.seq hx.close hy.close

omit hx in
lemma of_cheap [W.Metric] (a : W.Neutral A) (vx : W.VisibleSeq A x)
    (cx : W.Cheap A u x) :
    ∃ x', Approximant W u A x x' ∧ Tendsto (fun n => W.deg A (x' n)) u.toFilter (𝓝 0) := by
  obtain ⟨_,h,e,l⟩ := cx.approx a
  exact ⟨_, ⟨vx,h,e⟩, l⟩

end Approximant

namespace Pays
variable {l : Filter ℝ}

lemma of_approx (h : ∀ ε : ℝ, 0 < ε → ∃ y t, Pays W l A q y t ∧
    (∀ n, dist (x n) (y n) ≤ ε) ∧ s ≤ t + ε) : Pays W l A q x s := by
  intro ε hε
  obtain ⟨y,t,ht,hd,hst⟩ := h _ (half_pos hε)
  filter_upwards [ht _ (half_pos hε)] with n ⟨Y,r,d,e⟩
  exact ⟨Y,r,(dist_triangle _ _ _).trans ((add_le_add (hd n) d).trans_eq (add_halves ε)),
    by linarith only [e,hst]⟩

lemma of_tendsto {ι : Type*} {m : Filter ι} [m.NeBot] {f : ι → ℝ}
    (h : ∀ i, Pays W l A q x (f i)) (ht : Tendsto f m (𝓝 s)) :
    Pays W l A q x s := by
  apply of_approx
  intro ε hε
  obtain ⟨i,hi⟩ := (ht.eventually (lt_mem_nhds (sub_lt_self s hε))).exists
  exact ⟨_, _, h i, fun n => (dist_self _).trans_le hε.le,
    sub_le_iff_le_add.mp hi.le⟩

lemma const {X} (hx : W.Reg A X) (l : Filter ℝ) (q : ℝ) :
    Pays W l A q (fun _ => X) (W.deg A X + q * len X) :=
  fun _ hε => .of_forall fun _ => ⟨X,hx,(dist_self _).trans_le hε.le,
    le_add_of_nonneg_right hε.le⟩

lemma of_witness (hx : Approximant W u A x x') {d : ℝ → ℝ}
    (ht : Tendsto d u.toFilter (𝓝 (s - q * ulen u x)))
    (he : ∀ n, d n ≤ W.deg A (x' n)) : Pays W u A q x s := by
  have hs := ht.add (hx.tendsto_len.const_mul q)
  rw [sub_add_cancel] at hs
  intro ε hε
  filter_upwards [hx.close.eventually (ge_mem_nhds hε),
    hs.eventually (le_mem_nhds (sub_lt_self s hε))] with n hn hn'
  exact ⟨_, hx.reg n, hn, sub_le_iff_le_add.mp (hn'.trans (add_le_add (he n) le_rfl))⟩

private lemma approx_point {α : Type*} [PseudoMetricSpace α]
    {S : Set α} (hc : IsClosed S) (hne : S.Nonempty) (x : α) :
    ∃ y ∈ S, dist x y ≤ 2 * infDist x S := by
  by_cases h : x ∈ S
  · exact ⟨x,h,(dist_self _).trans_le (mul_nonneg zero_le_two infDist_nonneg)⟩
  obtain ⟨y,hy,e⟩ := (infDist_lt_iff hne).mp
    (lt_two_mul_self ((hc.notMem_iff_infDist_pos hne).mp h))
  exact ⟨y,hy,e.le⟩

variable [W.Metric]

lemma witness (h : Pays W u A q x s) (vx : W.VisibleSeq A x) :
    ∃ x', Approximant W u A x x' ∧
      ∃ d : ℝ → ℝ, Tendsto d u.toFilter (𝓝 (s - q * ulen u x)) ∧
      ∀ n, d n ≤ W.deg A (x' n) := by
  let S : Set (W.G.Cut × ℝ) :=
    {p | W.Reg A p.1 ∧ p.2 - q * len p.1 ≤ W.deg A p.1}
  have hc : IsClosed S :=
    (W.isClosed_deg A).preimage (continuous_fst.prodMk
      (continuous_snd.sub (continuous_const.mul (continuous_len.comp continuous_fst))))
  have hne : S.Nonempty :=
    ⟨(⊥, W.deg A ⊥ + q * len (⊥ : W.G.Cut)), vx.bundle.reg_bot, (sub_le_iff_le_add.mpr le_rfl)⟩
  choose y hy he using fun n => approx_point hc hne (x n, s)
  have ht : Tendsto (fun n => infDist (x n, s) S) u.toFilter (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun _ ha => .of_forall fun _ => ha.trans_le infDist_nonneg, fun ε hε => ?_⟩
    filter_upwards [h _ (half_pos hε)] with n ⟨Y,r,d,e⟩
    rw [infDist_lt_iff hne]
    refine ⟨(Y, s - ε/2), ⟨r, sub_le_iff_le_add.mpr (sub_le_iff_le_add.mpr e)⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, sub_sub_cancel, abs_of_pos (half_pos hε)]
    exact max_lt (d.trans_lt (half_lt_self hε)) (half_lt_self hε)
  have h2 := ht.const_mul 2
  rw [mul_zero] at h2
  simp only [Prod.dist_eq, max_le_iff] at he
  have ax : Approximant W u A x (fun n => (y n).1) :=
    ⟨vx, fun n => (hy n).1,
      squeeze_zero (fun _ => dist_nonneg) (fun n => (he n).1) h2⟩
  have hd : Tendsto (fun n => (y n).2) u.toFilter (𝓝 s) :=
    tendsto_const_nhds.congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (he n).2) h2)
  exact ⟨_, ax, _, hd.sub (ax.tendsto_len.const_mul q), fun n => (hy n).2⟩

lemma switch (h : Pays W u A q x s) (vx : W.VisibleSeq A x) (p : ℝ) :
    Pays W u A p x (s + (p-q) * ulen u x) := by
  obtain ⟨_,ax,_,ht,he⟩ := h.witness vx
  refine of_witness ax ?_ he
  rw [sub_mul, ← add_sub_assoc, sub_right_comm, add_sub_cancel_right]
  exact ht

lemma bound (h : Pays W u A q x s) (vx : W.VisibleSeq A x) (a : W.Neutral A) :
    s ≤ q * ulen u x := by
  obtain ⟨_,ax,_,ht,he⟩ := h.witness vx
  exact sub_nonpos.mp <| le_of_tendsto' ht fun n => (he n).trans (a.le (ax.reg n))

lemma bound_const {X} (h : Pays W u A q (fun _ => X) s) (vx : W.Visible A X) :
    s ≤ W.deg A X + q * len X := by
  obtain ⟨x',ax,_,ht,he⟩ := h.witness vx.seq
  rw [ulen_const] at ht
  have hx : Tendsto x' u.toFilter (𝓝 X) := tendsto_const_nhds.congr_dist ax.close
  exact sub_le_iff_le_add.mp
    ((W.isClosed_deg A).mem_of_tendsto (hx.prodMk_nhds ht)
      (.of_forall fun n => ⟨ax.reg n, he n⟩)).2

end Pays
end Conjectures.Bsd.RadcomC08Spine.Rotor

end
