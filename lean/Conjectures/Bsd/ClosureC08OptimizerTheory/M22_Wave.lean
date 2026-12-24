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
import Conjectures.Bsd.ClosureC08OptimizerTheory.M20_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M21_Wave

/-!
Auto-ported bundle `M22_Wave` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Section.Optimizer --- -/
namespace Conjectures.Bsd.SeedC08.CoreAction
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

variable {W : Coh} {G : QGroup} {Φ : CoreAction W G} {R : Rotor W G}
  {A : W.C.Ob} {X : W.G.Cut}

section Hard
variable {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut} {t w : ℝ}

 
def Cancels (Φ : CoreAction W G) (A : W.C.Ob) (x : Z G → W.G.Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (S : W.C.Ob) (K B : W.G.Cut),
    Φ.Core S K ∧ Φ.Core (S * A) B ∧ len K < W.r S ∧
    ∀ z, dist (W.cyl S A (Φ.tr S K z) (x z)) (Φ.tr (S * A) B z)
      ≤ ε * (W.r S - len K)

variable [W.Core]

private lemma bot_opt (n : W.Neutral A) (hp : p.Nonneg) (hw : w ≤ 0) :
    ((W.D A).restrict (· ≤ X)).POpt p w ⊥ := by
  have g := n.bundle.good.restrict_le X
  rw [g.popt_iff, g.pObj_bot]
  refine ⟨g.bot, fun Y r => ?_⟩
  have y := n.le (show W.Reg A Y from r.1)
  rw [Deg.pObj_restrict, Deg.pObj, Coh.D_deg]
  have l := mul_nonpos_of_nonpos_of_nonneg hw Y.len_nonneg
  linarith [hp.loss_nonneg Y]

 
lemma Core.code_of_cancel [R.ActionRules] (hx : R.action.Core A X) (hp : p.Nonneg)
    (hc : ∀ i, R.action.Core A (p.tgt i))
    (cancel : ∀ w : ℝ, 0 < w → DifferentiableAt ℝ (((W.D A).restrict (· ≤ X)).P p) w →
      ∀ x : Z G → W.G.Cut,
      (∀ z, ((W.D A).restrict (· ≤ R.action.tr A X z)).POpt
        (R.action.trPens A p z) (z.R*w) (x z)) →
      R.action.Cancels A x)
    (t : ℝ) :
    R.action.Code A (((W.D A).restrict (· ≤ X)).PHi p t) ∧
    R.action.Code A (((W.D A).restrict (· ≤ X)).PLo p t) := by
  have n := hx.neutral
  have g := n.bundle.good
  have s := (g.restrict_le X).closedLaw
  suffices d : ∀ w, DifferentiableAt ℝ (((W.D A).restrict (· ≤ X)).P p) w →
      R.action.Core A (((W.D A).restrict (· ≤ X)).PHi p w) by
    obtain ⟨h, l⟩ := s.popt_mem hp _ (R.action.isClosed_core A) d t
    exact ⟨⟨h, (s.PHi_reg hp t).1⟩, ⟨l, (s.PLo_reg hp t).1⟩⟩
  intro w hd
  rcases le_or_gt w 0 with hw|hw
  · rw [s.popt_unique hp hd (s.PHi_opt hp w) (bot_opt n hp hw)]
    exact n.core_bot _

  let x (z) := ((W.D A).restrict (· ≤ R.action.tr A X z)).PHi
    (R.action.trPens A p z) (z.R*w)
  suffices o : R.action.Orbit A x by
    simpa only [x, hx.tr_one, R.action.trPens_one hc, Z.R_one, one_mul] using o.core 1
  have pz (z) : (R.action.trPens A p z).Nonneg :=
    fun i => mul_nonneg z.R_pos.le (hp i)
  have opt (z) : ((W.D A).restrict (· ≤ R.action.tr A X z)).POpt
      (R.action.trPens A p z) (z.R*w) (x z) :=
    (g.restrict_le _).closedLaw.PHi_opt (pz z) _
  have reg (z) : W.Reg A (x z) := (opt z).reg.1
  apply Rotor.orbit_of_cancellation n (fun z => (reg z).visible) _ (cancel w hw hd x opt)
  apply n.cheap_of_deg (Eventually.of_forall reg)
  have tz : Tendsto (fun z : Z G => -(z.R*w*W.r A)) Z.early (𝓝 0) := by
    simpa using ((Z.tendsto_R_early (G := G)).mul_const w |>.mul_const (W.r A)).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tz tendsto_const_nhds ?_
    (fun z => n.le (reg z))
  intro z
  have l : len (x z) ≤ W.r A := len_mono (reg z).le
  have h := ((g.restrict_le _).P_nonneg _ _).trans (opt z).eq.ge
  rw [Deg.pObj_restrict, Deg.pObj, Coh.D_deg] at h
  have zp := z.R_pos
  linear_combination h + z.R*w*l + (pz z).loss_nonneg (x z)

private lemma two_small {a b : ℝ} (h : a < b) (M N : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ σ : ℝ, 0 < σ →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ σ ∧ a + ε*M + N*η ≤ b := by
  have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have s : Tendsto (fun x => a + N*x) (𝓝[>] 0) (𝓝 a) := by
    simpa using (t.const_mul N).const_add a
  obtain ⟨η, hη, e⟩ := (pos.and (s.eventually (gt_mem_nhds h))).exists
  refine ⟨η, hη, fun σ hσ => ?_⟩
  have l : Tendsto (fun x => a + x*M + N*η) (𝓝[>] 0) (𝓝 (a + N*η)) := by
    simpa using ((t.mul_const M).const_add a).add_const (N*η)
  exact (pos.and ((t.eventually (ge_mem_nhds hσ)).and (l.eventually (ge_mem_nhds e)))).exists

variable [C08.CoreTheory] [C08.SectionTheory] [TensorPressureTheory]
  [W.Scaled] [R.Law] [HasTapes R] [R.action.PScaling]

 
private lemma hard_cancel (hx : R.action.Code A X)
    (hw : 0 < w) (hd : DifferentiableAt ℝ (W.cap A X) w)
    (H : Z G → W.G.Cut)
    (opt : ∀ z, ((W.D A).restrict (· ≤ R.action.tr A X z)).POpt Pens.empty (z.R*w) (H z)) :
    R.action.Cancels A H := by
  intro δ hδ
  have n := hx.core.neutral
  obtain ⟨T, u, rfl, a⟩ := HasTapes.exists_tape (R := R) w hw.le
  have hT : T.Normal R := ⟨u, a⟩
  let C := W.cap A X T.width
  obtain ⟨t, ht, d⟩ := exists_small_second_diff hd hδ
  have l (b) : Tendsto (fun N => (W.D A).P (.single N X) b) atTop (𝓝 (W.cap A X b)) :=
    n.bundle.good.tendsto_P_single X b
  obtain ⟨N, hN, e⟩ := ((eventually_ge_atTop 0).and
    ((((l (T.width+t)).add (l (T.width-t))).sub_const (2*C)).eventually (gt_mem_nhds d))).exists
  change (W.D A).P (.single N X) (T.width+t) +
    (W.D A).P (.single N X) (T.width-t) - 2*C < t*δ at e
  obtain ⟨η, hη, k⟩ := two_small e (C + (5 + T.width) * W.r A) N
  obtain ⟨σ, hσ, leak⟩ := (u.pass_Γ hx.core).leak η hη
  obtain ⟨ε, hε, leσ, small⟩ := k σ hσ
  obtain ⟨F, f⟩ := hT.exists_focus hw 1 ε hε

  have y := u.clear_Γ hx.core
  have lenY : len (T.Γ R A X) = C := by rw [u.len_Γ hx.core, a, one_mul]
  have yc := y.core R.action
  have ker := u.core F
  have top := n.core_full R.action
  have colen : W.r T.obj - len (T.ker F) = F.mass := by
    rw [f.len_kernel hT, hT.rank_eq]; ring
  refine ⟨_, _, _, ker, yc.sup (ker.mul top),
    sub_pos.mp (colen.symm ▸ f.mass_pos), fun z => ?_⟩
  rw [yc.tr_sup (ker.mul top), ker.tr_mul top, n.tr_full R.action,
    y.tr R.action, u.tr_ker, colen]
  have g := f.tr_one u z
  have zp := z.R_pos
  have c : W.deg A (H z) + z.R*T.width*len (H z) = z.R*C := by
    have v := (opt z).eq
    rw [Deg.pObj_restrict, Deg.pObj_empty, Deg.P_empty] at v
    exact v.trans (hx.core.cap_tr z _)
  have leak' := leak (g.thin.mono leσ)
  rw [a, one_mul] at leak'
  have cmp := g.compare hT n (hx.tr z).reg.le (opt z).reg.1 (opt z).reg.2 y lenY c leak'
    (mul_nonneg zp.le hN) (z.R*t)

  have scale (b) :
      (W.D A).P (.single (z.R*N) (R.action.tr A X z)) (z.R*b) =
        z.R * (W.D A).P (.single N X) b :=
    Conjectures.Bsd.SeedC08.Coh.Neutral.P_tr R.action n (p := Pens.single N X) (fun _ => hN) (fun _ => hx) z b
  rw [Profile.mass_rt, ← mul_add, ← mul_sub, scale, scale] at cmp
  refine le_of_mul_le_mul_left (cmp.trans ?_) (mul_pos zp ht)
  have m := f.mass_pos
  linear_combination F.mass*z.R*small

lemma Code.hard_ends (hx : R.action.Code A X) (t : ℝ) :
    R.action.Code A (((W.D A).restrict (· ≤ X)).PHi Pens.empty t) ∧
    R.action.Code A (((W.D A).restrict (· ≤ X)).PLo Pens.empty t) := by
  refine hx.core.code_of_cancel Pens.empty_nonneg (fun i => isEmptyElim i) ?_ t
  intro w hw hd H opt
  have e : ((W.D A).restrict (· ≤ X)).P Pens.empty = W.cap A X :=
    funext fun _ => Deg.P_empty _ _
  rw [e] at hd
  simp only [trPens_empty] at opt
  exact hard_cancel hx hw hd H opt

end Hard

section Soft
variable [W.Core] {ι : Type} [Fintype ι] {p : Pens ι W.G.Cut} {t w : ℝ}

 
lemma cancels_of_right [Φ.Basic] (n : W.Neutral A)
    {x : Z G → W.G.Cut} (hx : ∀ z, x z ≤ (W.η.ob A).full)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (S : W.C.Ob) (V : W.G.Cut), W.Neutral S ∧ W.r S = 1 ∧
      Φ.Core (A * S) V ∧ ∀ z, dist (x z * (W.η.ob S).full) (Φ.tr (A*S) V z) ≤ δ) :
    Φ.Cancels A x := by
  intro δ hδ
  obtain ⟨S, V, s, r, c, d⟩ := h δ hδ
  have f := (W.isom_swap n.bundle s.bundle).toIntegral
  refine ⟨S, ⊥, _, s.core_bot Φ, c.map f (s.mul n), by simp [r], fun z => ?_⟩
  rw [s.tr_bot Φ, Coh.cyl_bot_left, c.tr_map f (s.mul n), r,
    show len (⊥ : W.G.Cut) = 0 by simp, sub_zero, mul_one,
    ← Ob.map_swap_mul (hx z) le_rfl]
  exact (Arr.dist_map_le ..).trans (d z)

 
lemma MeshApprox.compare [Φ.PScaling] (hx : Φ.Code A X) (hp : p.Nonneg)
    (hc : ∀ i, Φ.Code A (p.tgt i)) {ε : ℝ} {S D}
    (m : Φ.MeshApprox A X p {w, w+t, w-t} ε S D)
    (ht : 0 < t) {z : Z G} {Y V : W.G.Cut}
    (y : ((W.D A).restrict (· ≤ Φ.tr A X z)).POpt (Φ.trPens A p z) (z.R*w) Y)
    (v : ((W.D (A*S)).restrict (· ≤ Φ.tr (A*S) D z)).POpt Pens.empty (z.R*w) V) :
    let f := ((W.D A).restrict (· ≤ X)).P p
    t * dist (Y * (W.η.ob S).full) V ≤ f (w+t) + f (w-t) - 2*f w + ε*(4+t) := by
  intro f
  obtain ⟨U, u, l, du, o⟩ := m.lift z (t := w) (by simp) y.reg.1 y.reg.2
  have a : (W.D A).pObj (Φ.trPens A p z) (z.R*w) Y = z.R * f w := by
    rw [← show _ = z.R * f w from hx.P_tr_le hp hc z w]
    exact y.eq
  rw [a] at o

  let B := (W.D (A*S)).restrict (· ≤ Φ.tr (A*S) D z)
  have g : B.Good := m.code.core.neutral.bundle.good.restrict_le _
  have err (s) (hs : s ∈ ({w, w+t, w-t} : Finset ℝ)) :
      |B.P Pens.empty (z.R*s) - z.R*f s| ≤ z.R*ε := by
    rw [Deg.P_empty, ← show _ = z.R*f s from hx.P_tr_le hp hc z s]
    exact m.approx z hs
  have ew := (abs_le.mp (err w (by simp))).1
  have ep := (abs_le.mp (err (w+t) (by simp))).2
  have em := (abs_le.mp (err (w-t) (by simp))).2
  have reg : B.Reg U := ⟨u, l⟩
  have sort := g.closedLaw.d1_le_P Pens.empty_nonneg reg v.reg (z.R*w) (z.R*t)
  rw [← mul_add, ← mul_sub, v.eq, Deg.pObj_empty] at sort
  change z.R*t*dist U V ≤ _ - (W.deg (A*S) U + _ + _) at sort
  have tri : dist (Y * (W.η.ob S).full) V ≤ ε + dist U V :=
    (dist_triangle ..).trans (add_le_add_left ((dist_comm _ _).le.trans du) _)
  have zp := z.R_pos
  refine le_of_mul_le_mul_left ?_ zp
  linear_combination o + ew + ep + em + sort + z.R*t*tri

variable [C08.CoreTheory] [C08.SectionTheory] [TensorPressureTheory]
  [C09.SoftHard.Service.{0}] [W.Scaled] [R.Law] [HasTapes R] [R.action.PScaling]

 
lemma Code.soft_lower (hx : R.action.Code A X) (hp : p.Nonneg)
    (hc : ∀ i, R.action.Code A (p.tgt i)) (s : ℝ) :
    R.action.Code A (((W.D A).restrict (· ≤ X)).PLo p s) := by
  refine (hx.core.code_of_cancel hp (fun i => (hc i).core) ?_ s).2
  intro w _ hd x opt
  have reg (z) : W.Reg A (x z) := (opt z).reg.1
  refine cancels_of_right hx.core.neutral (fun z => (reg z).le) (fun δ hδ => ?_)
  obtain ⟨t, ht, d⟩ := exists_small_second_diff hd hδ
  obtain ⟨_, _, k⟩ := two_small d (4+t) 0
  obtain ⟨ε, hε, _, e⟩ := k 1 one_pos
  rw [zero_mul, add_zero] at e
  obtain ⟨S, D, m⟩ := hx.exists_mesh hp hc {w, w+t, w-t} hε
  have v := (m.code.hard_ends w).1
  have s := m.code.core.neutral.bundle.good
  refine ⟨_, _, m.neutral, m.rank, v.core, fun z => le_of_mul_le_mul_left ?_ ht⟩
  have a := (m.code.popt_tr_le Pens.empty_nonneg (by simp) v z w).mpr
    ((s.restrict_le D).closedLaw.PHi_opt Pens.empty_nonneg w)
  rw [trPens_empty] at a
  exact (m.compare hx hp hc ht (opt z) a).trans e

open Set

lemma Code.interval_ends {a b} (ha : R.action.Code A a) (hb : R.action.Code A b)
    (l : a ≤ b) (hp : p.Nonneg) (hc : ∀ i, R.action.Code A (p.tgt i)) (s : ℝ) :
    R.action.Code A (((W.D A).restrict (· ∈ Icc a b)).PHi p s) ∧
    R.action.Code A (((W.D A).restrict (· ∈ Icc a b)).PLo p s) := by
  let D := (W.D A).restrict (· ≤ b)
  have e : (W.D A).restrict (· ∈ Icc a b) = D.restrict (a ≤ ·) :=
    Deg.ext (fun _ => ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩) (fun _ => rfl)
  rw [e]
  have g : D.ClosedLaw := (ha.core.neutral.bundle.good.restrict_le b).closedLaw
  have ne : ∃ x, D.Reg x ∧ a ≤ x := ⟨a, ⟨ha.reg, l⟩, le_rfl⟩
  have i := g.restrict_ge ne
  have cl := R.action.isClosed_core A
  have lower (t : ℝ) : R.action.Core A ((D.restrict (a ≤ ·)).PLo p t) := by
    apply cl.mem_of_tendsto (g.tendsto_PLo_push hp ne t)
    filter_upwards [eventually_ge_atTop 0] with w hw
    refine (hb.soft_lower (hp.push hw a) ?_ _).core
    rw [Pens.tgt_push]
    exact fun | .inl j => hc j | .inr _ => ha
  refine ⟨⟨?_, (i.PHi_reg hp s).1.1⟩, lower s, (i.PLo_reg hp s).1.1⟩
  exact cl.mem_of_tendsto
    (i.popt_right hp tendsto_id (Eventually.of_forall (i.PLo_opt hp))) (Eventually.of_forall lower)

end Soft
end Conjectures.Bsd.SeedC08.CoreAction

namespace Conjectures.Bsd.SeedC03.C08

theorem optimizerTheory [TensorPressureTheory] [CoreTheory] [SectionTheory]
    [C09.SoftHard.Service.{0}] : OptimizerTheory where
  optimal R := by
    intro _ _
    let := Conjectures.Bsd.SeedC08.CoreAction.mesh_scaling R
    exact { ends := fun ha hb l _ _ hp hc t => ha.interval_ends hb l hp hc t }

end Conjectures.Bsd.SeedC03.C08

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C09.Star.SHBasic --- -/
namespace Conjectures.Bsd.SeedC03.C09.SoftHard
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet
open scoped Classical

variable {W : Coh} [W.Core] {A B : W.C.Ob} {X Y Z : W.G.Cut}
variable {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}

abbrev topCut (A : W.C.Ob) : W.G.Cut := (W.η.ob A).full
abbrev fees (A : W.C.Ob) (p : Pens ι W.G.Cut) := p.map (· * topCut A)
abbrev book (B : W.C.Ob) (Y : W.G.Cut) := (W.D B).restrict (· ≤ Y)
abbrev pp (B : W.C.Ob) (Y : W.G.Cut) (p : Pens ι W.G.Cut) := (book B Y).P p

lemma topCut_mul : topCut (B * A) = topCut B * topCut A := by
  rw [topCut, W.η.ob_mulT, Ob.full_mul]

lemma topCut_one : topCut (1 : W.C.Ob) = 1 := by
  rw [topCut, W.η.ob_one, Ob.full_one]

lemma mul_topCut (hx : X ≤ topCut B) (hy : Y ≤ topCut A) :
    X * Y ≤ topCut (B * A) :=
  (mul_le_mul' hx hy).trans_eq topCut_mul.symm

lemma goodBook (hB : W.Bundle B) (Y) : (book B Y).Good :=
  hB.good.restrict_le _

lemma le_pp (hx : W.Reg B X) (hxy : X ≤ Y) (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D B).pObj p t X ≤ pp B Y p t :=
  (goodBook hx.bundle Y).pObj_le_P p t ⟨hx, hxy⟩

 
lemma pp_le (hB : W.Bundle B) (p : Pens ι W.G.Cut) (t u : ℝ) :
    pp B Y p t ≤ pp B Y p u + max (t - u) 0 * len Y := by
  refine (goodBook hB Y).P_le_iff.mpr ?_
  rintro x ⟨hx, xy⟩
  calc
    _ = (W.D B).pObj p u x + (t - u) * len x := by
      change (W.D B).pObj .. = _
      unfold Deg.pObj; ring
    _ ≤ _ := add_le_add (le_pp hx xy p u) (mul_le_mul (le_max_left ..)
      (len_mono xy) (Cut.len_nonneg _) (le_max_right ..))

 
structure Bead (A : W.C.Ob) : Prop where
  neutral : W.Neutral A
  rank : W.r A = 1

namespace Bead
lemma mul (h : Bead B) (k : Bead A) : Bead (B * A) :=
  ⟨h.neutral.mul k.neutral, by rw [W.r_mul, h.rank, k.rank, mul_one]⟩

lemma one : Bead (1 : W.C.Ob) := ⟨W.neutral_one, W.r_one⟩

variable (h : Bead A)
include h

lemma bundle : W.Bundle A := h.neutral.bundle

lemma reg : W.Reg A (topCut A) := h.bundle.reg_full

lemma len_top : len (topCut A) = 1 := h.rank

lemma len_mul (hx : X ≤ topCut B) : len (X * topCut A) = len X := by
  rw [Cut.len_mul hx le_rfl, h.len_top, mul_one]

lemma deg_mul (hx : W.Reg B X) :
    W.deg (B * A) (X * topCut A) = W.deg B X := by
  rw [hx.deg_mul h.reg, h.len_top, W.deg_full, h.neutral.eq, mul_zero, mul_one, zero_add]

lemma loss (hp : ∀ i, p.tgt i ≤ topCut B) (hx : X ≤ topCut B) :
    (fees A p).loss (X * topCut A) = p.loss X := by
  unfold Pens.loss
  refine Finset.sum_congr rfl fun i _ => ?_
  change p.w i * (len _ - len (_ ⊓ (p.tgt i * topCut A))) = _
  rw [h.len_mul hx, ← Cut.inf_mul_cut hx (hp i) le_rfl,
    h.len_mul (inf_le_left.trans hx)]

lemma objective (hp : ∀ i, p.tgt i ≤ topCut B) (hx : W.Reg B X) (t : ℝ) :
    (W.D (B * A)).pObj (fees A p) t (X * topCut A) = (W.D B).pObj p t X := by
  rw [Deg.pObj, Coh.D_deg, h.deg_mul hx, h.len_mul hx.le, h.loss hp hx.le]
  rfl

variable [TensorPressureTheory]

lemma pressure (hB : W.Bundle B) (hp : p.Nonneg) (hle : ∀ i, p.tgt i ≤ topCut B)
    (hy : Y ≤ topCut B) (t : ℝ) :
    pp (B * A) (Y * topCut A) (fees A p) t = pp B Y p t := by
  refine ((hB.P_mul_full h.bundle hp hle).hard_neutral h.neutral hy t).trans ?_
  rw [h.rank, one_mul]

lemma cap (hB : W.Bundle B) : (W.D (B * A)).H 0 = (W.D B).H 0 := by
  have e : W.cap (B * A) (topCut B * topCut A) 0 = W.r A * W.cap B (topCut B) 0 :=
    (hB.facts_mul_full h.bundle le_rfl).cap_neutral h.neutral _
  rwa [← topCut_mul, (hB.mul h.bundle).cap_full, h.rank, hB.cap_full, one_mul,
    neg_zero] at e

end Bead

variable {R K q l h : ℝ}

lemma Cell.bead (c : Cell q l A Z) : Bead A := ⟨c.neutral, c.rank⟩

 
structure Frame (q R K : ℝ) (B : W.C.Ob) : Prop where
  q_pos : 0 < q
  bundle : W.Bundle B
  rank : W.r B ≤ R
  cap : (W.D B).H 0 ≤ q*K

 
structure Step (q R K h : ℝ) (B : W.C.Ob) (p : Pens ι W.G.Cut)
    (l : ℝ) (C : W.G.Cut) (A : W.C.Ob) (J : W.G.Cut) : Prop extends Frame q R K B where
  nonneg : p.Nonneg
  targets (i) : p.tgt i ≤ topCut B
  reg : W.Reg B C
  deg : (W.D B).H 0 - W.deg B C ≤ q*K
  weight : 0 ≤ l
  mesh : l ≤ h
  cell : Cell q l A J

 
def rate (R K τ : ℝ) := K + (1 + max τ 0)*R

 
def gate (B : W.C.Ob) (C : W.G.Cut) (A : W.C.Ob) (J Y : W.G.Cut) :=
  Y * topCut A ⊓ W.cyl B A C J

lemma gate_mono {C J} (hle : X ≤ Y) : gate B C A J X ≤ gate B C A J Y :=
  inf_le_inf_right _ (mul_le_mul' hle le_rfl)

lemma gate_le {C J} (hy : Y ≤ topCut B) : gate B C A J Y ≤ topCut (B * A) :=
  inf_le_left.trans (mul_topCut hy le_rfl)

lemma gate_eq {C J} (hy : Y ≤ topCut B) (hc : C ≤ topCut B) (hj : J ≤ topCut A) :
    gate B C A J Y = (Y ⊓ C) * topCut A ⊔ Y * J := by
  rw [gate, Coh.cyl, Cut.mul_inf_cross hy hc le_rfl hj, inf_eq_right.mpr hj]

namespace Frame
variable (f : Frame q R K B)
include f

lemma mul [TensorPressureTheory] (h : Bead A) : Frame q R K (B * A) :=
  ⟨f.q_pos, f.bundle.mul h.bundle,
   by rw [W.r_mul, h.rank, mul_one]; exact f.rank,
   by rw [h.cap f.bundle]; exact f.cap⟩

lemma K_nonneg : 0 ≤ K :=
  nonneg_of_mul_nonneg_right ((f.bundle.good.H_nonneg _).trans f.cap) f.q_pos

lemma R_nonneg : 0 ≤ R := (Cut.len_nonneg _).trans f.rank

lemma len_le (hy : Y ≤ topCut B) : len Y ≤ R := (len_mono hy).trans f.rank

lemma rate_nonneg (τ) : 0 ≤ rate R K τ := add_nonneg f.K_nonneg (mul_nonneg (add_nonneg zero_le_one (le_max_right ..)) f.R_nonneg)

lemma pp_bound (hp : p.Nonneg) (hy : Y ≤ topCut B) {t τ : ℝ} (ht : t ≤ τ) :
    pp B Y p (q*t) ≤ q * (K + max τ 0 * R) := by
  have at_zero : pp B Y p 0 ≤ q*K := by
    refine le_trans ((goodBook f.bundle Y).feasible.P_le_H hp 0) ?_
    have e : W.cap B Y 0 ≤ (W.D B).H (-0) := f.bundle.good.cap_le_H Y 0
    exact e.trans (by rw [neg_zero]; exact f.cap)

  rw [mul_add, ← mul_assoc]
  refine (pp_le f.bundle p (q*t) 0).trans (add_le_add at_zero ?_)
  have hmax : 0 ≤ q * max τ 0 := mul_nonneg f.q_pos.le (le_max_right ..)
  refine mul_le_mul ?_ (f.len_le hy) Y.len_nonneg hmax
  rw [sub_zero]
  exact max_le (mul_le_mul_of_nonneg_left (ht.trans (le_max_left ..)) f.q_pos.le) hmax

end Frame

lemma deg_super (hx : W.Reg B X) (hy : W.Reg B Y) :
    W.deg B X + W.deg B Y ≤ W.deg B (X ⊓ Y) + W.deg B (X ⊔ Y) :=
  hx.bundle.law.supermod hx hy

 

namespace Step
variable {C J : W.G.Cut}
variable (s : Step q R K h B p l C A J)
include s

lemma bundle_mul : W.Bundle (B * A) := s.bundle.mul s.cell.bead.bundle

lemma sq_le : l^2 ≤ h * l := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right s.mesh s.weight

lemma len_J : len J ≤ 1 := (len_mono s.cell.reg.le).trans_eq s.cell.rank

lemma regular (hx : W.Reg B X) : W.Reg (B * A) (gate B C A J X) := by
  rw [gate_eq hx.le s.reg.le s.cell.reg.le]
  exact ((hx.inf s.reg).mul s.cell.bead.reg).sup (hx.mul s.cell.reg)

private lemma meet (hx : W.Reg B X) :
    (X ⊓ C) * topCut A ⊓ X * J = (X ⊓ C) * J := by
  rw [Cut.mul_inf_mul_cut (hx.inf s.reg).le hx.le le_rfl s.cell.reg.le,
    inf_eq_right.mpr s.cell.reg.le, inf_eq_left.mpr (inf_le_left : X ⊓ C ≤ X)]

lemma gap_R (hx : W.Reg B X) : gap X C ≤ R :=
  (sub_le_self _ (Cut.len_nonneg _)).trans (s.len_le hx.le)

lemma loss_eq (hx : W.Reg B X) :
    len X - len (gate B C A J X) = gap X C * (1 - len J) := by
  have h := len_val ((X ⊓ C) * topCut A) (X * J)
  rw [s.meet hx, ← gate_eq hx.le s.reg.le s.cell.reg.le, Cut.len_mul (hx.inf s.reg).le s.cell.reg.le,
    s.cell.bead.len_mul (hx.inf s.reg).le, Cut.len_mul hx.le s.cell.reg.le] at h
  unfold gap
  linarith only [h]

lemma loss (hx : W.Reg B X) :
    len X - len (gate B C A J X) ≤ R * h * l := by
  rw [s.loss_eq hx, mul_assoc]
  exact mul_le_mul (s.gap_R hx) (s.cell.loss.trans s.sq_le)
    (sub_nonneg.mpr s.len_J) s.R_nonneg

lemma deg_inf (hx : W.Reg B X) : W.deg B X - W.deg B (X ⊓ C) ≤ q*K := by
  have a := s.bundle.good.score_le_H 0 (hx.sup s.reg)
  rw [Deg.score, zero_mul, sub_zero, Coh.D_deg] at a
  linarith only [a, deg_super hx s.reg, s.deg]

lemma deg_loss (hx : W.Reg B X) :
    W.deg B X - W.deg (B * A) (gate B C A J X) ≤
      q*l * gap X C + q * (K+R) * l^2 := by
  have h := deg_super ((hx.inf s.reg).mul s.cell.bead.reg) (hx.mul s.cell.reg)
  rw [s.meet hx, ← gate_eq hx.le s.reg.le s.cell.reg.le,
    s.cell.bead.deg_mul (hx.inf s.reg), hx.deg_mul s.cell.reg,
    (hx.inf s.reg).deg_mul s.cell.reg] at h
  calc
    _ ≤ (-W.deg A J) * gap X C + (W.deg B X - W.deg B (X ⊓ C)) * (1 - len J) := by
      unfold gap
      linarith only [h]
    _ ≤ (q*l * gap X C + q * l^2 * R) + q*K * l^2 := by
      refine add_le_add ?_ (mul_le_mul (s.deg_inf hx) s.cell.loss
        (sub_nonneg.mpr s.len_J) (mul_nonneg s.q_pos.le s.K_nonneg))
      refine (mul_le_mul_of_nonneg_right s.cell.deg (gap_nonneg X C)).trans ?_
      rw [mul_add, add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (s.gap_R hx)
        (mul_nonneg s.q_pos.le (sq_nonneg _)))
    _ = _ := by ring

 
lemma objective (hx : W.Reg B X) (t : ℝ) :
    (W.D B).pObj (p.push (q*l) C) (q*t) X ≤
      (W.D (B * A)).pObj (fees A p) (q*t) (gate B C A J X) + q * (rate R K t * h * l) := by
  have rank : q*t * (len X - len (gate B C A J X)) ≤ q * max t 0 * (R * h * l) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left ..) s.q_pos.le) (s.loss hx) ?_
      (mul_nonneg s.q_pos.le (le_max_right ..))
    rw [s.loss_eq hx]
    exact mul_nonneg (gap_nonneg ..) (sub_nonneg.mpr s.len_J)
  have pen : (fees A p).loss (gate B C A J X) ≤ p.loss X := by
    rw [← s.cell.bead.loss s.targets hx.le]
    exact (s.nonneg.map _).loss_mono inf_le_left
  rw [Deg.pObj_push, Deg.pObj, Deg.pObj, Coh.D_deg, Coh.D_deg, rate]
  linarith only [rank, pen, s.deg_loss hx, mul_le_mul_of_nonneg_left s.sq_le
    (mul_nonneg s.q_pos.le (add_nonneg s.K_nonneg s.R_nonneg))]

end Step
end Conjectures.Bsd.SeedC03.C09.SoftHard

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C09.Star.SHUpper --- -/
namespace Conjectures.Bsd.SeedC03.C09.SoftHard
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet
open scoped Classical

variable {W : Coh} [W.Core] {A B : W.C.Ob} {X Y Z : W.G.Cut}
variable {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}

variable [TensorPressureTheory]
open MeasureTheory

 
lemma pp_tensor_le (hB : W.Bundle B) (hA : W.Bundle A)
    (hp : p.Nonneg) (ht : ∀ i, p.tgt i ≤ topCut B) (hy : Y ≤ topCut B) (t u : ℝ) :
    pp (B * A) (Y * topCut A) (fees A p) t ≤
      W.r A * pp B Y p u + (W.D A).H (u-t) * len Y := by
  refine ((hB.P_mul_full hA hp ht).hard hy t).trans_le ?_
  rw [← hA.slope_mass, ← hA.slope_call, SLaw.call, SLaw.mass, ← smul_eq_mul, ← integral_const,
    ← integral_mul_const, ← integral_add (integrable_const _)
      (((W.slope A).call_int _).mul_const _)]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => (goodBook hB Y).P_nonneg p _)
    ((integrable_const _).add (((W.slope A).call_int _).mul_const _)) ?_
  refine ae_of_all _ fun z => ?_
  change pp B Y p (t+z) ≤ _ + max (z - (u-t)) 0 * _
  rw [show z - (u-t) = t+z-u by ring]
  exact pp_le hB p _ _

lemma strip (hB : W.Bundle B) {s : W.C.Slice} (hs : W.Sat s)
    (hp : p.Nonneg) (ht : ∀ i, p.tgt i ≤ topCut B) (hy : Y ≤ topCut B)
    (t u : ℝ) (hz : W.Reg (B * s.host) Z)
    (hl : Z ≤ Y * (W.η.slice s).hi ⊔ topCut B * (W.η.slice s).lo) :
    (W.D (B * s.host)).pObj (fees s.host p) t Z -
      (W.D (B * s.host)).pObj (fees s.host p) t (Z ⊓ (topCut B * (W.η.slice s).lo)) ≤
        W.r s.obj * pp B Y p u + (W.D s.obj).H (u-t) * len Y := by
  refine le_trans ?_ (pp_tensor_le hB hs.obj hp ht hy t u)
  have hmul := hB.whole.mul hs
  have he := hmul.sliced.P_le hmul.host.good.feasible (Y * (W.η.slice s).obj.full) (fees s.host p) t
  rw [hB.whole.eta_mul hs, Coh.eta_whole,
    (Ob.valid_whole _).pull_mul hs.eta hy le_rfl,
    Ob.pull_whole, inf_eq_left.mpr hy, hs.eta.pull_full, hs.eta.lo_whole_mul] at he
  have ep :
      (fees s.host p).map ((W.η.ob B).whole * W.η.slice s).push = fees s.obj p := by
    refine Pens.ext rfl (funext fun i => ?_)
    change Slice.push _ (p.tgt i * (W.η.slice s).host.full) = p.tgt i * (W.η.slice s).obj.full
    rw [(Ob.valid_whole _).push_mul_any hs.eta (ht i) le_rfl, Ob.push_whole,
      inf_eq_left.mpr (ht i), hs.eta.push_full]
  rw [ep] at he

  refine le_trans ?_ he.symm.le
  have hlu : W.Reg (B * s.host) (topCut B * (W.η.slice s).lo) := hB.reg_full.mul hs.reg_lo
  calc
    _ ≤ (W.D (B * s.host)).pObj (fees s.host p) t (Z ⊔ topCut B * (W.η.slice s).lo)
        - (W.D (B * s.host)).pObj (fees s.host p) t (topCut B * (W.η.slice s).lo) := by
      linarith only [hz.bundle.law.supermod_pObj (p := fees s.host p) hp t hz hlu]
    _ ≤ _ := sub_le_sub (hz.bundle.good.feasible.pObj_le_P_restrict _ _ (hz.sup hlu)
      ⟨le_sup_right, sup_le hl le_sup_right⟩) le_rfl

variable {R K q l h t τ : ℝ}

namespace Step
variable {C J : W.G.Cut}
variable (s : Step q R K h B p l C A J)
include s

lemma pre_bound (hy : Y ≤ topCut B) (t : ℝ) (hz : W.Reg (B * A) Z)
    (hl : Z ≤ Y * J) :
    (W.D (B * A)).pObj (fees A p) (q*t) Z ≤ pp B Y p (q*t - q*l) := by
  have hpre : (W.D (W.pre A J)).H (q*t - q*l - q*t) = 0 := by
    rw [show q*t - q*l - q*t = -(q*l) by ring, s.cell.reg.H_pre]
    exact s.cell.cap
  have h := strip s.bundle s.cell.reg.preSlice s.nonneg s.targets hy (q*t) (q*t - q*l) hz
  rw [Coh.obj_preSlice, Coh.host_preSlice, s.cell.reg.eta_lo_preSlice,
    s.cell.reg.eta_hi_preSlice, Cut.mul_bot_cut, inf_bot_eq, sup_bot_eq,
    s.bundle_mul.law.pObj_bot, hpre, s.cell.reg.r_pre, zero_mul, add_zero, sub_zero] at h
  exact (h hl).trans (mul_le_of_le_one_left ((goodBook s.bundle Y).P_nonneg ..) s.len_J)

omit [TensorPressureTheory] [Fintype ι] in
lemma Hpost : (W.D (W.post A J)).H 0 ≤ q * (l + l^2) := by
  have h := s.cell.bead.bundle
  have e := h.good.feasible.P_restrict_le (r := (J ≤ ·)) ⟨J, s.cell.reg, le_rfl⟩ .empty 0
  rw [Deg.P_empty, Deg.P_empty, neg_zero, ← h.slope_call, s.cell.neutral.upper.call] at e
  rw [s.cell.reg.H_post, Deg.score, Coh.D_deg, zero_mul, sub_zero]
  exact (sub_le_sub e le_rfl).trans (by rw [zero_sub]; exact s.cell.deg)

lemma post_bound (hy : Y ≤ topCut B) (ht : t ≤ τ) (hz : W.Reg (B * A) Z)
    (hl : Z ≤ Y * topCut A ⊔ topCut B * J) :
    (W.D (B * A)).pObj (fees A p) (q*t) Z -
       (W.D (B * A)).pObj (fees A p) (q*t) (Z ⊓ topCut B * J) ≤
     q*l * len Y + q * (rate R K τ * h * l) := by
  have e := strip s.bundle s.cell.reg.postSlice s.nonneg s.targets hy (q*t) (q*t) hz
  rw [Coh.obj_postSlice, Coh.host_postSlice, s.cell.reg.eta_lo_postSlice,
    s.cell.reg.eta_hi_postSlice, s.cell.reg.r_post, s.cell.rank, sub_self] at e
  refine (e hl).trans ?_
  calc
    _ ≤ l^2 * (q * (K + max τ 0 * R)) + q * (l + l^2) * len Y := add_le_add (mul_le_mul s.cell.loss (s.pp_bound s.nonneg hy ht)
        ((goodBook s.bundle Y).P_nonneg ..) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right s.Hpost Y.len_nonneg)
    _ ≤ q*l * len Y + q * (rate R K τ * l^2) := by
      unfold rate
      linarith only [mul_le_mul_of_nonneg_left (s.len_le hy) (mul_nonneg s.q_pos.le (sq_nonneg l))]
    _ ≤ _ := by
      rw [mul_assoc (rate R K τ)]
      gcongr
      · exact s.q_pos.le
      · exact s.rate_nonneg τ
      · exact s.sq_le

lemma bound (hy : Y ≤ topCut B) (ht : t ≤ τ) (hx : (book B Y).POpt p (q*t) X) :
    pp (B * A) (gate B C A J Y) (fees A p) (q*t) ≤
      pp B Y p (q*t - q*l) + (q*l * len (X ⊓ C) + q * (rate R K τ * h * l)) := by
  refine (goodBook s.bundle_mul _).P_le_iff.mpr ?_
  rintro Z ⟨hz, hzle⟩
  change W.Reg (B * A) Z at hz
  have hxr : W.Reg B X := hx.1.1
  have hxy : X ≤ Y := hx.1.2
  have hxcyl := hxr.mul s.cell.bead.reg
  
  have imp :
      (W.D (B*A)).pObj (fees A p) (q*t) Z ≤
        (W.D (B*A)).pObj (fees A p) (q*t) (Z ⊓ X * topCut A) := by
    have hi := s.bundle_mul.law.supermod_pObj (p := fees A p) s.nonneg (q*t) hz hxcyl
    have hb := le_pp (hz.sup hxcyl) (sup_le (hzle.trans inf_le_left)
      (mul_le_mul' hxy le_rfl)) (fees A p) (q*t)
    rw [s.cell.bead.pressure s.bundle s.nonneg s.targets hy] at hb
    have ex : (W.D B).pObj p (q*t) X = pp B Y p (q*t) := hx.2
    rw [s.cell.bead.objective s.targets hxr, ex] at hi
    linarith only [hb, hi]
  refine imp.trans ?_
  
  let Z' := Z ⊓ X * topCut A
  have low : Z' ⊓ topCut B * J ≤ Y * J := by
    calc
      _ ≤ Y * topCut A ⊓ topCut B * J :=
        inf_le_inf (inf_le_left.trans (hzle.trans inf_le_left)) le_rfl
      _ = _ := by
        rw [Cut.mul_inf_mul_cut hy le_rfl le_rfl s.cell.reg.le,
          inf_eq_left.mpr hy, inf_eq_right.mpr s.cell.reg.le]
  have high : Z' ≤ (X ⊓ C) * topCut A ⊔ topCut B * J := by
    calc
      _ ≤ gate B C A J X :=
        le_inf inf_le_right (inf_le_left.trans (hzle.trans inf_le_right))
      _ ≤ _ := by
        rw [gate_eq hxr.le s.reg.le s.cell.reg.le]
        exact sup_le_sup le_rfl (mul_le_mul' hxr.le le_rfl)
  refine (sub_le_iff_le_add'.mp (s.post_bound (inf_le_left.trans hxr.le) ht
    (hz.inf hxcyl) high)).trans ?_
  exact add_le_add (s.pre_bound hy t ((hz.inf hxcyl).inf
    (s.bundle.reg_full.mul s.cell.reg)) low) le_rfl

lemma pointwise (hy : Y ≤ topCut B) (ht : t ≤ τ) :
    pp (B * A) (gate B C A J Y) (fees A p) (q*t) -
      pp B Y (p.push (q*l) C) (q*t) ≤
    q * (rate R K τ * h * l) +
      q*l * (len ((book B Y).PHi p (q*t)) - len ((book B Y).PHi p (q*(t-h)))) := by
  let M := (book B Y).PHi p
  have good := goodBook s.bundle Y
  have best (u) := good.closedLaw.PHi_opt s.nonneg u
  have soft : pp B Y p (q*t) - q*l * (len (M (q*t)) - len (M (q*t) ⊓ C)) ≤
      pp B Y (p.push (q*l) C) (q*t) := by
    have e := good.pObj_le_P (p.push (q*l) C) (q*t) (best (q*t)).reg
    rwa [Deg.pObj_push, (best (q*t)).eq] at e
  have sec : pp B Y p (q*t - q*l) + q*l * len (M (q*(t-h))) ≤ pp B Y p (q*t) := by
    have e := good.feasible.tangent_popt (best (q*t - q*l)) (q*t)
    rw [sub_sub_cancel] at e
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (len_mono (good.closedLaw.monotone_PHi s.nonneg ?_))
      (mul_nonneg s.q_pos.le s.weight))) e
    rw [mul_sub]
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left s.mesh s.q_pos.le)
  linarith only [s.bound hy ht (best (q*t)), sec, soft]

open Finset

 
theorem summed (hy : Y ≤ topCut B) (m : ℕ) (t : ℝ) :
    ∑ i ∈ range m, (pp (B * A) (gate B C A J Y) (fees A p) (q*(t-i*h)) -
      pp B Y (p.push (q*l) C) (q*(t-i*h))) ≤
      q * ((m * rate R K t * h + R) * l) := by
  let r (i : ℕ) := len ((book B Y).PHi p (q*(t-i*h)))
  calc
    _ ≤ ∑ i ∈ range m, (q * (rate R K t * h * l) + q*l * (r i - r (i+1))) := by
      refine sum_le_sum fun i _ => ?_
      have hi : t-(i : ℝ)*h ≤ t :=
        sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (s.weight.trans s.mesh))
      simpa only [r, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_sub] using s.pointwise hy hi
    _ = m * (q * (rate R K t * h * l)) + q*l * (r 0 - r m) := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_range_sub' r]
    _ ≤ m * (q * (rate R K t * h * l)) + q*l * R := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (mul_nonneg s.q_pos.le s.weight))
      refine (sub_le_self _ (Cut.len_nonneg _)).trans ?_
      exact s.len_le (((goodBook s.bundle Y).closedLaw.PHi_opt s.nonneg _).reg.2.trans hy)
    _ = _ := by ring

end Step
end Conjectures.Bsd.SeedC03.C09.SoftHard

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Tensor --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Cut Ob Arr

variable {C : Sheet} [C.Length] [C.Complete]
  {ι : Type*} {X Y : C.Ob} {U V : C.Cut} {x y : ι → C.Cut}

namespace Arr

theorem comap_meets (f : C.Arr) (U : C.Cut) (x : ι → C.Cut) :
    f.comap (meets U x) = meets (f.comap U) (fun i => f.comap (x i)) :=
  Conjectures.Bsd.SeedC03.map_meets f.continuous_comap.continuousOn (fun _ _ _ => f.comap_inf ..)

theorem Mono.map_meets {f : C.Arr} (h : f.Mono) (U : C.Cut) (x : ι → C.Cut) :
    f.map (meets U x) = meets (f.map U) (fun i => f.map (x i)) :=
  Conjectures.Bsd.SeedC03.map_meets f.continuous_map.continuousOn (fun _ _ _ => h.map_inf ..)

variable [Nonempty ι]

theorem comap_iInf (f : C.Arr) (x : ι → C.Cut) :
    f.comap (⨅ i, x i) = ⨅ i, f.comap (x i) := by
  inhabit ι
  rw [← meets_eq_iInf x default, ← meets_eq_iInf (fun i => f.comap (x i)) default, comap_meets]

theorem Mono.map_iInf {f : C.Arr} (h : f.Mono) (x : ι → C.Cut) :
    f.map (⨅ i, x i) = ⨅ i, f.map (x i) := by
  inhabit ι
  rw [← meets_eq_iInf x default, ← meets_eq_iInf (fun i => f.map (x i)) default, h.map_meets]

end Arr

variable [C.Tensor] [C.Rectangle] [C.ProductLength]

namespace Cut
variable [C.FlatRects]

theorem meets_mul_cut (hu : U ≤ X.full) (hx : ∀ i, x i ≤ X.full) (hv : V ≤ Y.full) :
    meets U x * V = meets (U * V) (fun i => x i * V) :=
  map_meets (continuous_id.mul continuous_const).continuousOn
    (fun i _ h => inf_mul_cut (h.trans hu) (hx i) hv)

theorem mul_meets_cut (hu : U ≤ X.full) (hv : V ≤ Y.full) (hy : ∀ i, y i ≤ Y.full) :
    U * meets V y = meets (U * V) (fun i => U * y i) :=
  map_meets (continuous_const.mul continuous_id).continuousOn
    (fun i _ h => mul_inf_cut hu (h.trans hv) (hy i))

variable [Nonempty ι]

theorem iInf_mul_cut (hx : ∀ i, x i ≤ X.full) (hv : V ≤ Y.full) :
    (⨅ i, x i) * V = ⨅ i, x i * V :=
  map_iInf_bounded (continuous_id.mul continuous_const).continuousOn hx
    (fun i _ h => inf_mul_cut h (hx i) hv)

theorem mul_iInf_cut (hu : U ≤ X.full) (hy : ∀ i, y i ≤ Y.full) :
    U * (⨅ i, y i) = ⨅ i, U * y i :=
  map_iInf_bounded (continuous_const.mul continuous_id).continuousOn hy
    (fun i _ h => mul_inf_cut hu h (hy i))

end Cut

namespace Ob

omit [C.Complete] in
theorem tendsto_obCross
    (X Y : C.Ob) {l : Filter ι} (hx : Filter.Tendsto x l (nhds U)) (hy : Filter.Tendsto y l (nhds V)) :
    Filter.Tendsto (fun i => X.cross Y (x i) (y i)) l (nhds (X.cross Y U V)) :=
  (hx.mul tendsto_const_nhds).sup_nhds (tendsto_const_nhds.mul hy)

omit [C.Complete] in
theorem continuous_obCross
    (X Y : C.Ob) [TopologicalSpace ι] (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun i => X.cross Y (x i) (y i)) :=
  (hx.mul continuous_const).sup (continuous_const.mul hy)

variable [C.PureRects]

theorem cross_meets_left (hu : U ≤ X.full) (hx : ∀ i, x i ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (meets U x) V = meets (X.cross Y U V) (fun i => X.cross Y (x i) V) :=
  map_meets (continuous_obCross X Y continuous_id continuous_const).continuousOn
    (fun i _ h => cross_inf_left (h.trans hu) (hx i) hv)

theorem cross_meets_right (hu : U ≤ X.full) (hv : V ≤ Y.full) (hy : ∀ i, y i ≤ Y.full) :
    X.cross Y U (meets V y) = meets (X.cross Y U V) (fun i => X.cross Y U (y i)) :=
  map_meets (continuous_obCross X Y continuous_const continuous_id).continuousOn
    (fun i _ h => cross_inf_right hu (h.trans hv) (hy i))

variable [Nonempty ι]

theorem cross_iInf_left (hx : ∀ i, x i ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (⨅ i, x i) V = ⨅ i, X.cross Y (x i) V :=
  map_iInf_bounded (continuous_obCross X Y continuous_id continuous_const).continuousOn hx
    (fun i _ h => cross_inf_left h (hx i) hv)

theorem cross_iInf_right (hu : U ≤ X.full) (hy : ∀ i, y i ≤ Y.full) :
    X.cross Y U (⨅ i, y i) = ⨅ i, X.cross Y U (y i) :=
  map_iInf_bounded (continuous_obCross X Y continuous_const continuous_id).continuousOn hy
    (fun i _ h => cross_inf_right hu h (hy i))

end Ob
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Perm --- -/
namespace List
variable {ι κ A : Type*} [Monoid A]

def ten (l : List ι) (X : ι → A) : A := (l.map X).prod

@[simp] theorem ten_nil (X : ι → A) : ([] : List ι).ten X = 1 := rfl

@[simp] theorem ten_cons (i : ι) (l : List ι) (X : ι → A) :
    (i :: l).ten X = X i * l.ten X := by rw [ten, map_cons, prod_cons, ten]

@[simp] theorem ten_append (l m : List ι) (X : ι → A) :
    (l ++ m).ten X = l.ten X * m.ten X := by
  rw [ten, map_append, prod_append, ten, ten]

@[simp] theorem ten_map (l : List κ) (f : κ → ι) (X : ι → A) :
    (l.map f).ten X = l.ten (fun k => X (f k)) := by rw [ten, map_map]; rfl

@[simp] theorem ten_flatMap (l : List κ) (f : κ → List ι) (X : ι → A) :
    (l.flatMap f).ten X = l.ten (fun k => (f k).ten X) :=
  Finset.List.prod_map_flatMap ..

theorem ten_congr {l : List ι} {X Y : ι → A} (h : ∀ i ∈ l, X i = Y i) :
    l.ten X = l.ten Y := by rw [ten, ten, map_congr_left h]

@[simp] theorem ten_one (l : List ι) : l.ten (fun _ => (1 : A)) = 1 := by
  induction l <;> simp [*]

@[simp] theorem Finset.ten_toList (s : Finset ι) (X : ι → A) :
    s.toList.ten X = s.ten X := rfl

end List

theorem Finset.ten_univ_unique {ι A : Type*} [Monoid A] [Fintype ι]
    [Subsingleton ι] (X : ι → A) (i : ι) : Finset.univ.ten X = X i := by
  have h : Finset.univ = ({i} : Finset ι) := by
    ext j; simp [show j = i from Subsingleton.elim ..]
  rw [h, Finset.ten_singleton]

namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Ob Arr

variable {C : Sheet} [C.Tensor] {ι κ ν : Type*}

namespace Arr

@[simp] theorem src_list_ten (l : List ι) (f : ι → C.Arr) :
    (l.ten f).src = l.ten (fun i => (f i).src) := by
  induction l <;> simp [*]

@[simp] theorem tgt_list_ten (l : List ι) (f : ι → C.Arr) :
    (l.ten f).tgt = l.ten (fun i => (f i).tgt) := by
  induction l <;> simp [*]

@[simp] theorem src_ten (s : Finset ι) (f : ι → C.Arr) :
    (s.ten f).src = s.ten (fun i => (f i).src) :=
  src_list_ten s.toList f

@[simp] theorem tgt_ten (s : Finset ι) (f : ι → C.Arr) :
    (s.ten f).tgt = s.ten (fun i => (f i).tgt) :=
  tgt_list_ten s.toList f

variable {X Y : ι → C.Ob} {f : ι → C.Arr}

theorem list_ten_on {l : List ι} (h : ∀ i ∈ l, (Arr.On (f i) (X i) (Y i))) :
    (Arr.On (l.ten f) (l.ten X) (l.ten Y)) :=
  ⟨(src_list_ten ..).trans (List.ten_congr fun i hi => (h i hi).src),
   (tgt_list_ten ..).trans (List.ten_congr fun i hi => (h i hi).tgt)⟩

theorem ten_on {s : Finset ι} (h : ∀ i ∈ s, (Arr.On (f i) (X i) (Y i))) :
    (Arr.On (s.ten f) (s.ten X) (s.ten Y)) :=
  list_ten_on (l := s.toList) (fun i hi => h i (Finset.mem_toList.mp hi))

end Arr

 
inductive Route (X : ι → C.Ob) : List ι → List ι → C.Arr → Prop
  | id (l) : Route X l l (l.ten X).id
  | swap (l k) : Route X (l ++ k) (k ++ l) ((l.ten X).swap (k.ten X))
  | mul {l k l' k' a b} :
      Route X l l' a → Route X k k' b → Route X (l ++ k) (l' ++ k') (a*b)
  | comp {l k m a b} : Route X k m b → Route X l k a → Route X l m ((Arr.comp (b) (a)))

 
def weave (X : ι → C.Ob) (l k : List ι) : C.Arr :=
  pick (l.ten X) (k.ten X) (Route X l k)

theorem weave_on (X : ι → C.Ob) (l k : List ι) :
    (Arr.On (weave X l k) (l.ten X) (k.ten X)) :=
  pick_on ..

@[simp] theorem src_weave (X : ι → C.Ob) (l k : List ι) :
    (weave X l k).src = l.ten X :=
  (weave_on ..).src

@[simp] theorem tgt_weave (X : ι → C.Ob) (l k : List ι) :
    (weave X l k).tgt = k.ten X :=
  (weave_on ..).tgt

open scoped Classical

 
def Weave.of (X : ι → C.Ob) : C.Weave ι where
  obj s := s.ten X
  unit := 1
  mul s t := weave X (s.toList ++ t.toList) (s ∪ t).toList

@[simp] theorem Weave.of_obj (X : ι → C.Ob) (s : Finset ι) :
    (of X).obj s = s.ten X := rfl

@[simp] theorem Weave.of_unit (X : ι → C.Ob) :
    (of X).unit = 1 := rfl

theorem Weave.of_mul (X : ι → C.Ob) [DecidableEq ι] (s t : Finset ι) :
    (of X).mul s t = weave X (s.toList ++ t.toList) (s ∪ t).toList := by
  unfold of
  dsimp
  congr
  exact Subsingleton.elim _ _

namespace Ob
open Finset

variable [Fintype ι] [Fintype κ]
variable (X : ι → C.Ob)

def reTen (e : κ ≃ ι) : C.Arr :=
  weave X univ.toList (univ.toList.map e)

def splitTen [Fintype ν] (e : κ ⊕ ν ≃ ι) : C.Arr :=
  weave X univ.toList
    (univ.toList.map (fun i => e (.inl i)) ++ univ.toList.map (fun j => e (.inr j)))

def groupTen [Fintype ν] (e : κ × ν ≃ ι) : C.Arr :=
  weave X univ.toList (univ.toList.flatMap fun i => univ.toList.map fun j => e (i,j))

variable {τ : κ → Type*} [∀ i, Fintype (τ i)]

def groupTen' (e : (Σ i : κ, τ i) ≃ ι) : C.Arr :=
  weave X univ.toList (univ.toList.flatMap fun i => univ.toList.map fun j => e ⟨i,j⟩)

variable [Fintype ν]

@[simp] theorem src_reTen (e : κ ≃ ι) :
    (reTen X e).src = univ.ten X := by simp [reTen]

@[simp] theorem tgt_reTen (e : κ ≃ ι) :
    (reTen X e).tgt =
      univ.ten (fun i => X (e i)) := by
  simp [reTen]

theorem reTen_on (e : κ ≃ ι) :
    Arr.On (reTen X e) (univ.ten X)
      (univ.ten (fun i => X (e i))) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem src_splitTen (e : κ ⊕ ν ≃ ι) :
    (splitTen X e).src = univ.ten X := by simp [splitTen]

@[simp] theorem tgt_splitTen (e : κ ⊕ ν ≃ ι) :
    (splitTen X e).tgt =
      univ.ten (fun i => X (e (.inl i))) * univ.ten (fun j => X (e (.inr j))) := by
  simp [splitTen]

theorem splitTen_on (e : κ ⊕ ν ≃ ι) :
    Arr.On (splitTen X e) (univ.ten X)
      (univ.ten (fun i => X (e (.inl i))) * univ.ten (fun j => X (e (.inr j)))) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem src_groupTen (e : κ × ν ≃ ι) :
    (groupTen X e).src = univ.ten X := by simp [groupTen]

@[simp] theorem tgt_groupTen (e : κ × ν ≃ ι) :
    (groupTen X e).tgt =
      univ.ten (fun i => univ.ten (fun j => X (e (i,j)))) := by
  simp [groupTen]

theorem groupTen_on (e : κ × ν ≃ ι) :
    Arr.On (groupTen X e) (univ.ten X)
      (univ.ten (fun i => univ.ten (fun j => X (e (i,j))))) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem src_groupTen' (e : (Σ i : κ, τ i) ≃ ι) :
    (groupTen' X e).src = univ.ten X := by simp [groupTen']

@[simp] theorem tgt_groupTen' (e : (Σ i : κ, τ i) ≃ ι) :
    (groupTen' X e).tgt =
      univ.ten (fun i => univ.ten (fun j => X (e ⟨i,j⟩))) := by
  simp [groupTen']

theorem groupTen'_on (e : (Σ i : κ, τ i) ≃ ι) :
    Arr.On (groupTen' X e) (univ.ten X)
      (univ.ten (fun i => univ.ten (fun j => X (e ⟨i,j⟩)))) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

end Ob
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenSheet --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Ob Arr

variable {C : Sheet} [C.Tensor] {ι : Type*}
  {l : List ι} {s : Finset ι}
  {X : ι → C.Ob} {Y : C.Ob} {f g : ι → C.Arr}

namespace Ob

theorem id_list_ten (l : List ι) (X : ι → C.Ob) :
    (l.ten X).id = l.ten (fun i => (X i).id) := by
  induction l <;> simp only [List.ten_nil, List.ten_cons, id_one, id_mul, *]

theorem id_ten (s : Finset ι) (X : ι → C.Ob) :
    (s.ten X).id = s.ten (fun i => (X i).id) :=
  id_list_ten s.toList X

theorem list_ten_apart (h : ∀ i ∈ l, (X i).Apart Y) :
    (l.ten X).Apart Y := by
  induction l with
  | nil => exact one_apart _
  | cons i l ih =>
    rw [List.ten_cons]
    exact (h i List.mem_cons_self).mul_left
      (ih fun _ hj => h _ (List.mem_cons_of_mem _ hj))

theorem apart_list_ten (h : ∀ i ∈ l, Y.Apart (X i)) :
    Y.Apart (l.ten X) :=
  (list_ten_apart fun i hi => (h i hi).symm).symm

theorem ten_apart (h : ∀ i ∈ s, (X i).Apart Y) : (s.ten X).Apart Y :=
  list_ten_apart (l := s.toList) (fun _ hi => h _ (Finset.mem_toList.mp hi))

theorem apart_ten (h : ∀ i ∈ s, Y.Apart (X i)) : Y.Apart (s.ten X) :=
  (ten_apart fun i hi => (h i hi).symm).symm

end Ob

namespace Arr

theorem list_ten_comp_list_ten (h : ∀ i ∈ l, (g i).tgt = (f i).src) :
    (Arr.comp (l.ten f) (l.ten g)) = l.ten (fun i => (Arr.comp (f i) (g i))) := by
  induction l with
  | nil =>
    simp only [List.ten_nil, ← id_one]
    focus (rewrite [comp_id, id_one]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  | cons i l ih =>
    have h' (j) (hj : j ∈ l) := h j (List.mem_cons_of_mem _ hj)
    rw [List.ten_cons, List.ten_cons, ← comp_mul_comp (h i List.mem_cons_self),
      List.ten_cons, ih h']
    rw [tgt_list_ten, src_list_ten]
    exact List.ten_congr h'

theorem ten_comp_ten (h : ∀ i ∈ s, (g i).tgt = (f i).src) :
    (Arr.comp (s.ten f) (s.ten g)) = s.ten (fun i => (Arr.comp (f i) (g i))) :=
  list_ten_comp_list_ten (l := s.toList) (fun _ hi => h _ (Finset.mem_toList.mp hi))

private lemma _iso_mul_m22 {f g : C.Arr} (hf : f.Iso) (hg : g.Iso) : (f * g).Iso :=
  ⟨Arr.mono_of_left_inv (g := f.inv * g.inv) (by rw [← Arr.comp_mul_comp (by simp) (by simp), hf.inv_comp, hg.inv_comp, Arr.src_mul, Ob.id_mul]),
   Arr.epi_of_right_inv (g := f.inv * g.inv) (by rw [← Arr.comp_mul_comp (by simp) (by simp), hf.comp_inv, hg.comp_inv, Arr.tgt_mul, Ob.id_mul])⟩

theorem iso_list_ten (h : ∀ i ∈ l, (f i).Iso) : (l.ten f).Iso := by
  induction l with
  | nil => exact iso_one
  | cons i l ih =>
    rw [List.ten_cons]
    exact _iso_mul_m22 (h i List.mem_cons_self) (ih fun _ hj => h _ (List.mem_cons_of_mem _ hj))

theorem iso_ten (h : ∀ i ∈ s, (f i).Iso) : (s.ten f).Iso :=
  iso_list_ten (l := s.toList) (fun _ hi => h _ (Finset.mem_toList.mp hi))

theorem mono_list_ten [C.Biexact] (h : ∀ i ∈ l, (f i).Mono) : (l.ten f).Mono := by
  induction l with
  | nil => exact iso_one.mono
  | cons i l ih =>
    rw [List.ten_cons]
    exact (h i List.mem_cons_self).mul (ih fun _ hj => h _ (List.mem_cons_of_mem _ hj))

theorem mono_ten [C.Biexact] (h : ∀ i ∈ s, (f i).Mono) : (s.ten f).Mono :=
  mono_list_ten (l := s.toList) (fun _ hi => h _ (Finset.mem_toList.mp hi))

theorem epi_list_ten [C.RightExact] (h : ∀ i ∈ l, (f i).Epi) : (l.ten f).Epi := by
  induction l with
  | nil => exact iso_one.epi
  | cons i l ih =>
    rw [List.ten_cons]
    exact (h i List.mem_cons_self).mul (ih fun _ hj => h _ (List.mem_cons_of_mem _ hj))

theorem epi_ten [C.RightExact] (h : ∀ i ∈ s, (f i).Epi) : (s.ten f).Epi :=
  epi_list_ten (l := s.toList) (fun _ hi => h _ (Finset.mem_toList.mp hi))

end Arr
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C09.Star.SHService --- -/
namespace Conjectures.Bsd.SeedC03.C09.SoftHard
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet Finset
open scoped Classical
universe u

namespace Setup
variable {W : Coh} [W.Core]
variable {ι : Type u} [Fintype ι] {B : W.C.Ob} {p : Pens ι W.G.Cut}
  {T : ι → W.C.Ob} {J : ι → W.G.Cut} {q h R K : ℝ}
  {Y X : W.G.Cut} {i : ι} {f : Finset ι}

 
def room (_s : Setup B p T J q h R K) (f) := B * Finset.ten f T

 
def target (_s : Setup B p T J q h R K) (f) (i) := p.tgt i * topCut (Finset.ten f T)

 
def wall (_s : Setup B p T J q h R K) (f : Finset ι) (i) :=
  W.cyl B (f.ten T) (p.tgt i) (J i * topCut ((f.erase i).ten T))

variable (s : Setup B p T J q h R K)

 
def stage (f : Finset ι) (Y) :=
  meets (Y * topCut (f.ten T)) fun i : f => s.wall f i

 
def pens (f g : Finset ι) : Pens ι W.G.Cut :=
  ⟨fun i => if i ∈ g then 0 else q * p.w i, s.target f⟩

include s

lemma frame : Frame q R K B := ⟨s.q_pos, s.bundle, s.rank, s.cap⟩

lemma sep (hi : i ∉ f) : (T i).Apart (f.ten T) :=
  Ob.apart_ten fun _ hj => s.apart (ne_of_mem_of_not_mem hj hi).symm

lemma insert_eq (hi : i ∉ f) : (insert i f).ten T = T i * f.ten T :=
  ten_insert hi fun _ _ _ _ hij => (s.apart hij).commute

lemma join_eq (hi : i ∉ f) : (insert i f).ten T = f.ten T * T i :=
  (s.insert_eq hi).trans (s.sep hi).commute.eq

lemma room_empty : s.room ∅ = B := by simp [room]

lemma room_insert (hi : i ∉ f) : s.room (insert i f) = s.room f * T i := by
  rw [room, s.join_eq hi, ← mul_assoc]; rfl

lemma bead (f) : Bead (Finset.ten f T) := by
  induction f using Finset.induction_on with
  | empty => rw [ten_empty]; exact Bead.one
  | @insert i f hi ih => rw [s.join_eq hi]; exact ih.mul (s.cell i).bead

lemma wall_eq (f i) : s.wall f i =
    p.tgt i * topCut (f.ten T) ⊔ topCut B * (J i * topCut ((f.erase i).ten T)) :=
  rfl

lemma wall_le (hi : i ∈ f) : s.wall f i ≤ topCut (B * f.ten T) := by
  rw [s.wall_eq]
  refine sup_le (mul_topCut (s.reg i).le le_rfl) (mul_topCut le_rfl ?_)
  have e := s.insert_eq (notMem_erase i f)
  rw [insert_erase hi] at e
  rw [e]
  exact mul_topCut (s.cell i).reg.le le_rfl

lemma wall_old (hi : i ∉ f) {j} (hj : j ∈ f) :
    s.wall (insert i f) j = s.wall f j * topCut (T i) := by
  rw [s.wall_eq, s.wall_eq, erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm,
    s.join_eq hi, s.join_eq (mt mem_of_mem_erase hi), Cut.sup_mul_cut]
  simp only [topCut_mul, mul_assoc]

lemma wall_new (hi : i ∉ f) :
    s.wall (insert i f) i = W.cyl (s.room f) (T i) (s.target f i) (J i) := by
  have e := (W.η.apart_obT (s.sep hi)).commute_cut (s.cell i).reg.le le_rfl
  rw [s.wall_eq, erase_insert hi, s.join_eq hi, topCut_mul, e.eq]
  change _ = (p.tgt i * topCut (f.ten T)) * topCut (T i) ⊔ topCut (B * f.ten T) * J i
  rw [topCut_mul, mul_assoc, mul_assoc]

lemma stage_le (hy : Y ≤ topCut B) (f) : s.stage f Y ≤ topCut (s.room f) :=
  (meets_le_self ..).trans (mul_topCut hy le_rfl)

lemma stage_mono (hle : X ≤ Y) (f) : s.stage f X ≤ s.stage f Y :=
  meets_mono (mul_le_mul' hle le_rfl) (fun _ => le_rfl)

lemma stage_empty (Y) : s.stage ∅ Y = Y := by simp [stage, topCut_one]

lemma stage_univ (Y) : s.stage univ Y = hard B p.tgt T J Y := by
  rw [stage, meets_comp_surjective _ (s.wall _) (p := Subtype.val)
    (fun i => ⟨⟨i, mem_univ i⟩, rfl⟩), hard]
  refine congrArg (meets _) (funext fun i => ?_)
  have e : univ.erase i = univ.filter (· ≠ i) := by ext; simp
  rw [wall, e]
  rfl

lemma stage_insert (hi : i ∉ f) (hy : Y ≤ topCut B) :
    s.stage (insert i f) Y = gate (s.room f) (s.target f i) (T i) (J i) (s.stage f Y) := by
  rw [stage, gate, stage, ← s.wall_new hi,
    Cut.meets_mul_cut (mul_topCut hy le_rfl) (fun j => s.wall_le j.property) le_rfl,
    s.join_eq hi, topCut_mul, ← mul_assoc]
  refine eq_of_forall_le_iff fun _ => ?_
  rw [le_meets_iff, le_inf_iff, le_meets_iff]
  simp only [Subtype.forall, mem_insert, or_imp, forall_and, forall_eq]
  simp +contextual only [s.wall_old hi]
  tauto

lemma pens_empty : s.pens ∅ ∅ = p.scale q :=
  Pens.ext (by funext; simp [pens]) (by funext; simp [pens, target, topCut_one])

lemma pens_insert (hi : i ∉ f) (g) :
    s.pens (insert i f) g = fees (T i) (s.pens f g) := by
  refine Pens.ext rfl (funext fun j => ?_)
  change p.tgt j * topCut _ = (p.tgt j * topCut _) * _
  rw [s.join_eq hi, topCut_mul, mul_assoc]

lemma loss_zero (f X) : (s.pens f univ).loss X = 0 := by simp [Pens.loss_eq, pens]

lemma loss_push (hi : i ∉ f) (X) :
    ((s.pens f (insert i f)).push (q*p.w i) (s.target f i)).loss X =
      (s.pens f f).loss X := by
  rw [Pens.loss_push, Pens.loss_eq, Pens.loss_eq, ← sum_erase_add _ _ (mem_univ i)]
  conv_rhs => rw [← sum_erase_add _ _ (mem_univ i)]
  simp only [pens, mem_insert_self, ite_true, zero_mul, add_zero, hi, ite_false]
  congr 1
  exact sum_congr rfl (fun j hj => by simp [(mem_erase.mp hj).1])

lemma step [TensorPressureTheory] (f g i) :
    Step q R K h (s.room f) (s.pens f g) (p.w i) (s.target f i) (T i) (J i) where
  toFrame := s.frame.mul (s.bead f)
  nonneg j := by
    simp only [pens]
    exact ite_nonneg le_rfl (mul_nonneg s.q_pos.le (s.nonneg j))
  targets j := mul_topCut (s.reg j).le le_rfl
  reg := (s.reg i).mul (s.bead f).reg
  deg := by
    rw [room, target, (s.bead f).cap s.bundle, (s.bead f).deg_mul (s.reg i)]
    exact s.deg i
  weight := s.nonneg i
  mesh := s.mesh i
  cell := s.cell i

 
def obj (f : Finset ι) (t : ℝ) (X) :=
  (W.D (s.room f)).pObj (s.pens f f) (q*t) (s.stage f X)

 
def press (f : Finset ι) (Y) (t : ℝ) :=
  pp (s.room f) (s.stage f Y) (s.pens f f) (q*t)

lemma obj_empty (t X) : s.obj ∅ t X = (W.D B).pObj (p.scale q) (q*t) X := by
  rw [obj, s.room_empty, s.stage_empty, s.pens_empty]

lemma obj_univ (t X) : s.obj univ t X =
    W.deg (s.room univ) (s.stage univ X) + q*t * len (s.stage univ X) := by
  rw [obj, Deg.pObj, s.loss_zero, sub_zero]; rfl

lemma press_empty (Y t) : s.press ∅ Y t = pp B Y (p.scale q) (q*t) := by
  rw [press, s.room_empty, s.stage_empty, s.pens_empty]

lemma press_univ (Y t) :
    s.press univ Y t = W.cap (s.room univ) (s.stage univ Y) (q*t) := by
  rw [press, Coh.cap, Deg.cap_eq_P]
  exact Deg.P_loss_congr _ (fun _ _ => by rw [s.loss_zero, Pens.loss_empty])

variable [TensorPressureTheory]

lemma shadow_stage (hx : W.Reg B X) (t : ℝ) (f : Finset ι) :
    W.Reg (s.room f) (s.stage f X) ∧
    len X - len (s.stage f X) ≤ R*h * f.sum p.w ∧
    s.obj ∅ t X ≤ s.obj f t X + q * (rate R K t * h * f.sum p.w) := by
  induction f using Finset.induction_on with
  | empty => simpa [s.stage_empty, s.room_empty]
  | @insert i f hi ih =>
      have step := s.step f (insert i f) i
      rw [s.stage_insert hi hx.le, s.room_insert hi, sum_insert hi]
      refine ⟨step.regular ih.1, ?_, ?_⟩
      · linarith only [step.loss ih.1, ih.2.1]
      · have hstep :
            s.obj f t X ≤ s.obj (insert i f) t X + q * (rate R K t * h * p.w i) := by
          rw [obj, obj, s.stage_insert hi hx.le, s.room_insert hi, s.pens_insert hi]
          refine le_trans ?_ (step.objective ih.1 t)
          rw [Deg.pObj, Deg.pObj, s.loss_push hi]
        linarith only [hstep, ih.2.2]

lemma lower (Y) (t : ℝ) :
    s.press ∅ Y t - s.press univ Y t ≤ q * (rate R K t * h * p.mass) := by
  rw [s.press_empty, sub_le_iff_le_add']
  refine (goodBook s.bundle Y).P_le_iff.mpr ?_
  rintro X ⟨hx, le⟩
  obtain ⟨reg, -, e⟩ := s.shadow_stage hx t univ
  rw [s.obj_empty] at e
  exact e.trans (add_le_add (le_pp reg (s.stage_mono le _) ..) le_rfl)

lemma summed (hy : Y ≤ topCut B) (t : ℝ) (m : ℕ) (f : Finset ι) :
    ∑ j ∈ range m, (s.press f Y (t-j*h) - s.press ∅ Y (t-j*h)) ≤
      q * ((m * rate R K t * h + R) * f.sum p.w) := by
  induction f using Finset.induction_on with
  | empty => simp
  | @insert i f hi ih =>
      have hstep : ∑ j ∈ range m,
          (s.press (insert i f) Y (t-j*h) - s.press f Y (t-j*h)) ≤
          q * ((m * rate R K t * h + R) * p.w i) := by
        refine le_trans ?_ ((s.step f (insert i f) i).summed (s.stage_le hy f) m t)
        refine le_of_eq (sum_congr rfl fun j _ => ?_)
        rw [press, press, s.stage_insert hi hy, s.room_insert hi, s.pens_insert hi]
        exact congrArg (_ - ·) (Deg.P_loss_congr _ (fun _ _ => (s.loss_push hi _).symm))
      rw [sum_insert hi]
      rw [sum_sub_distrib] at ih hstep ⊢
      linarith only [ih, hstep]

lemma press_mono (f) (Y) : Monotone (s.press f Y) :=
  fun _ _ h => (goodBook (s.frame.mul (s.bead f)).bundle _).monotone_P _
    (mul_le_mul_of_nonneg_left h s.q_pos.le)

lemma press_width (hy : Y ≤ topCut B) (f) (t : ℝ) {j m : ℕ} (hj : j ≤ m) :
    s.press f Y t ≤ s.press f Y (t-j*h) + q*(R * m * h) := by
  have frame : Frame q R K (s.room f) := s.frame.mul (s.bead f)
  refine (pp_le frame.bundle _ _ (q*(t-j*h))).trans (add_le_add le_rfl ?_)
  rw [show q*t - q*(t-j*h) = q*j*h by ring, show q * (R*m*h) = q*m*h*R by ring]
  have nn := mul_nonneg (mul_nonneg s.q_pos.le (Nat.cast_nonneg m)) s.h_nonneg
  refine mul_le_mul (max_le ?_ nn) (frame.len_le (s.stage_le hy f)) (Cut.len_nonneg _) nn
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) s.q_pos.le) s.h_nonneg

lemma approx (hy : Y ≤ topCut B) (t : ℝ) {m : ℕ} (hm : 0 < m) :
    |s.press univ Y t - s.press ∅ Y t| ≤ q * error m t h R K p.mass := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_sub_le_iff]
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    calc
      _ ≤ ∑ j ∈ range m,
          ((s.press univ Y (t-j*h) - s.press ∅ Y (t-j*h)) + q*(R*m*h)) := by
        rw [← card_range m, ← nsmul_eq_mul, ← sum_const, card_range]
        refine sum_le_sum fun j hj => ?_
        have up := s.press_width hy univ t (mem_range.mp hj).le
        have dn := s.press_mono ∅ Y (sub_le_self t (mul_nonneg (Nat.cast_nonneg j) s.h_nonneg))
        linarith only [up, dn]
      _ ≤ q * ((m * rate R K t * h + R) * p.mass) + m * (q*(R*m*h)) := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        exact add_le_add (s.summed hy t m univ) le_rfl
      _ = _ := by
        unfold error rate
        field_simp
  · refine (s.lower Y t).trans (mul_le_mul_of_nonneg_left ?_ s.q_pos.le)
    have nn := s.frame.R_nonneg
    exact (le_add_of_nonneg_right (div_nonneg (mul_nonneg nn s.nonneg.mass_nonneg) hp.le)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg nn hp.le) s.h_nonneg))

theorem boundsCore : Bounds B p T J q h R K where
  approx hy t _ hm := by
    have e := s.approx hy t hm
    rwa [s.press_empty, s.press_univ, s.stage_univ] at e
  shadow hx t := by
    have e := s.shadow_stage hx t univ
    rwa [s.obj_empty, s.obj_univ, s.stage_univ] at e

end Setup

theorem service [TensorPressureTheory] : Service.{u} where
  bounds s := s.boundsCore

end Conjectures.Bsd.SeedC03.C09.SoftHard

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.TensorReduce --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Filter
open scoped Topology

 
structure PSlopeAction (W : Coh) (S A B : W.C.Ob) (f : W.G.Cut → W.G.Cut) : Prop where
  spectator : W.Bundle S
  source : W.Bundle A
  target : W.Bundle B
  len_apply {X} (hx : X ≤ (W.η.ob A).full) : len (f X) = W.r S * len X
  slope_fin {n : ℕ} {p : Pens (Fin n) W.G.Cut} (hp : p.Nonneg)
    (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) :
    ((W.D B).penalize (p.map f)).slope = W.slope S * ((W.D A).penalize p).slope

variable {W : Coh} [W.Metric] {S A B : W.C.Ob} {f : W.G.Cut → W.G.Cut}
  {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}

private lemma integralNeutral (h : W.Neutral S) (F : ℝ → ℝ) :
    ∫ z, F z ∂(W.slope S).μ = W.r S * F 0 := by
  rw [h.slope_eq, SLaw.μ_scale, SLaw.μ_one, integral_smul_nnreal_measure, integral_dirac,
    NNReal.smul_def, Real.coe_toNNReal _ (show 0 ≤ W.r S from LenZero.nonneg _), smul_eq_mul]

namespace PSlopeAction
variable (c : W.PSlopeAction S A B f)
include c

section
variable (hp : p.Nonneg) (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full)
include hp hle

omit [W.Metric] in
private lemma slope :
    ((W.D B).penalize (p.map f)).slope = W.slope S * ((W.D A).penalize p).slope := by
  have := c.slope_fin (hp.reindex (Fintype.equivFin ι).symm) (fun _ => hle _)
  rwa [Pens.map_reindex, Deg.penalize_reindex_equiv, Deg.penalize_reindex_equiv] at this

private lemma whole (t : ℝ) :
    (W.D B).P (p.map f) t = ∫ z, (W.D A).P p (t + z) ∂(W.slope S).μ := by
  rw [Deg.P, ← (c.target.fullOn.penalize (hp.map f)).call,
    c.slope hp hle, SLaw.call_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change _ = (W.D A).P p (t + z)
  rw [Deg.P, ← (c.source.fullOn.penalize hp).call]
  rw [neg_add']

private lemma hard {X} (hx : X ≤ (W.η.ob A).full) (t : ℝ) :
    ((W.D B).restrict (· ≤ f X)).P (p.map f) t =
      ∫ z, ((W.D A).restrict (· ≤ X)).P p (t + z) ∂(W.slope S).μ := by
  refine tendsto_nhds_unique (c.target.good.closedLaw.tendsto_P_push (hp.map f)
    ⟨_, c.target.good.bot, bot_le⟩ t)
    ((c.source.good.tendsto_integral_P_push _ hp X t).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with w hw
  rw [← Pens.map_push]
  exact (c.whole (hp.push hw X) (by rintro (i|i); exact hle i; exact hx) t).symm

private lemma formula : W.PFormula S A B f p where
  slope := c.slope hp hle
  whole := c.whole hp hle
  neutral h t := by rw [c.whole hp hle, integralNeutral h, add_zero]
  le t u := by
    rw [c.whole hp hle, ← c.spectator.slope_mass, ← c.spectator.slope_call]
    exact c.source.good.feasible.integral_P_le
      (fun _ h => c.source.fullOn.le h) _ _ _ _
  dev t x := by
    rw [c.whole hp hle, ← c.spectator.slope_mass]
    exact c.source.good.feasible.dev_integral_P
      (fun _ h => c.source.fullOn.le h) _ _ _ _
  hard := c.hard hp hle
  hard_neutral h _ hx t := by rw [c.hard hp hle hx, integralNeutral h, add_zero]

end

section
variable {X : W.G.Cut} (hx : X ≤ (W.η.ob A).full)
include hx

private lemma single {w : ℝ} (hw : 0 ≤ w) :
    W.PFormula S A B f (.single w X) :=
  c.formula ((Pens.single_nonneg ..).mpr hw) (fun _ => hx)

private lemma pin_dev (t : ℝ) (ht : 0 ≤ t) :
    |(W.D B).pinCost (f X) t t - W.r S * (W.D A).pinCost X t t| ≤
      W.r A * (W.slope S).dev 0 := by
  have := (c.single hx (add_nonneg ht ht)).dev t 0
  rw [Pens.map_single, add_zero, abs_sub_comm] at this
  rw [Deg.pinCost, Deg.pinCost, c.len_apply hx]
  convert this using 2
  ring

private lemma reg_iff (h : 0 < W.r S) : W.Reg B (f X) ↔ W.Reg A X := by
  let K := W.r A * (W.slope S).dev 0
  constructor
  · intro r
    refine ((c.source.good.closedLaw.pinCost_diag_le_iff
      (c := (-(W.D B).deg (f X) + K) / W.r S)).mp ?_).1
    intro t ht
    rw [le_div_iff₀' h]
    dsimp only [K]
    linarith [(abs_le.mp (c.pin_dev hx t ht)).1,
      c.target.good.feasible.pinCost_le_neg r t t]
  · intro r
    refine ((c.target.good.closedLaw.pinCost_diag_le_iff
      (c := K + W.r S * (-(W.D A).deg X))).mp ?_).1
    intro t ht
    exact (sub_le_iff_le_add.mp (abs_le.mp (c.pin_dev hx t ht)).2).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (c.source.good.feasible.pinCost_le_neg r t t) h.le))

private lemma facts : W.CylinderFacts S A B f X where
  pinCost h t s hts := by
    have := (c.single hx hts).neutral h t
    rw [Pens.map_single] at this
    rw [Deg.pinCost, Deg.pinCost, this, c.len_apply hx]
    ring
  reg_iff := c.reg_iff hx
  cap t := by
    simpa only [Coh.cap, Deg.cap_eq_P, Pens.map_empty] using
      c.hard Pens.empty_nonneg (by simp) hx t
  cap_neutral h t := by
    simpa only [Coh.cap, Deg.cap_eq_P, Pens.map_empty] using
      (c.formula Pens.empty_nonneg (by simp)).hard_neutral h hx t

end

lemma cylinder : W.PCylinder S A B f where
  formula_fin := c.formula
  facts := c.facts

end PSlopeAction
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.Tensor --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem tensorPressureTheory : TensorPressureTheory where
  full_mul hS hA := Coh.PSlopeAction.cylinder {
    spectator := hS
    source := hA
    target := hS.mul hA
    len_apply := fun hx => Cut.len_mul le_rfl hx
    slope_fin := Coh.TiltCompat.penalize_right hS hA
  }
  mul_full hA hS := Coh.PSlopeAction.cylinder {
    spectator := hS
    source := hA
    target := hA.mul hS
    len_apply := fun hx => (Cut.len_mul hx le_rfl).trans (mul_comm ..)
    slope_fin := fun hp l => (Coh.TiltCompat.penalize_left hA hS hp l).trans (mul_comm ..)
  }

end Conjectures.Bsd.SeedC03

end
