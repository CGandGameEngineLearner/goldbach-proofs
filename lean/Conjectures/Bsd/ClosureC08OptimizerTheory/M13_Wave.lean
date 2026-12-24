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

/-!
Auto-ported bundle `M13_Wave` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Domain --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {p q : W.G.Arr}
  {X Y : W.G.Cut} {f g : W.C.Arr}

 

theorem pair_im_le_graph {S : Sheet} {L M N : S.Ob} {p f g : S.Arr}
    (hp : (Arr.On (p) (M) (N))) (hf : (Arr.On (f) (L) (M))) (hg : (Arr.On (g) (L) (N))) :
    (f.pair g).im ≤ p.graph ↔ (Arr.comp (p) (f)) = g := by
  constructor
  · intro h
    refine Arr.ext (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) fun x => ?_
    have hx := h ((f.pair g).apply_mem_im x)
    rwa [hf.pair_apply hg, hp.zip_mem_graph (hg.tgt ▸ g.apply_mem x)] at hx
  · rintro rfl
    focus (rewrite [Arr.graph, hp.src]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    have le := Arr.im_comp_le_im (M.id.pair p) f
    focus (rewrite [Arr.pair_comp, Arr.id_comp] at le; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

namespace Below

variable (b : W.Below C A) (i : W.Integral C B p)
include b i

omit [W.Strict] in
theorem on_extension : (Arr.On (p) (W.η.ob A) (W.η.ob B)) := by
  rw [← b.eta]; exact i.on

theorem eta_im_pair :
    W.η.cut ((W.incl C A).pair (W.lift C B p)).im = p.graph := by
  focus (rewrite [W.η.cut_imT, W.η.arr_pairT, b.eta_incl, i.eta_lift, Arr.graph, i.on.src]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem rational : W.Rational A B p :=
  ⟨b.right, i.right, b.on_extension i,
    (b.right.plus i.right).reg_of_eq (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (b.eta_im_pair i)⟩

theorem im_pair_le :
    ((W.incl C A).pair (W.lift C B p)).im ≤ W.sat ((HasPlus.plus (A) (B))) p.graph :=
  (b.rational i).graph.le_sat (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (b.eta_im_pair i).le

theorem pole_le : W.pole A B p ≤ W.d A - W.d C := by
  rw [pole]
  apply sub_le_sub_left
  have m := b.mono_incl.pair_left (W.lift C B p)
  rw [← W.d_im (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) m]
  exact W.charge_le_deg (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (b.eta_im_pair i)

end Below

theorem Integral.rational (h : W.Integral A B p) : W.Rational A B p :=
  h.left.below.rational h

namespace Rational
variable (h : W.Rational A B p)
include h

theorem fullCut_fst :
    W.FullCut A ((A.fst B).map (W.sat ((HasPlus.plus (A) (B))) p.graph)) := by
  have on := h.on
  refine ⟨h.left, by rw [← Ob.tgt_fst A B]; exact Arr.map_le_full .., ?_⟩
  focus (rewrite [h.graph.eta_map_sat, W.η.arr_fstT, Arr.graph, on.src, ← Arr.im_comp,
    show Arr.comp ((W.η.ob A).fst (W.η.ob B)) ((W.η.ob A).id.pair p) = (W.η.ob A).id by simpa only [Ob.tgt_id, on.tgt] using Arr.fst_comp_pair (W.η.ob A).id p,
    Ob.im_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem below : W.Below (W.domain A B p) A :=
  h.fullCut_fst.below

theorem im_domain :
    (W.incl (W.domain A B p) A).im = (A.fst B).map (W.sat ((HasPlus.plus (A) (B))) p.graph) :=
  h.fullCut_fst.im_incl

 
theorem pair_le (hf : (Arr.On (f) (C) (A))) (hg : (Arr.On (g) (C) (B))) :
    (f.pair g).im ≤ W.sat ((HasPlus.plus (A) (B))) p.graph ↔ (Arr.comp (p) (W.η.arr f)) = W.η.arr g := by
  focus (rewrite [h.graph.le_sat_iff, W.η.cut_imT, W.η.arr_pairT,
    pair_im_le_graph h.on (W.η.arr_on hf) (W.η.arr_on hg)]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem im_fst_inc :
    ((Arr.comp (A.fst B) (W.inc ((HasPlus.plus (A) (B))) p.graph))).im = (W.incl (W.domain A B p) A).im := by
  rw [Arr.im_comp, h.graph.im_inc, h.im_domain]

theorem mono_fst_inc : ((Arr.comp (A.fst B) (W.inc ((HasPlus.plus (A) (B))) p.graph))).Mono := by
  apply h.graph.bundle_pre.mono (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  apply Arr.mono_of_le
  rw [← Arr.len_im, ← W.η.cut_imT, h.im_fst_inc, h.below.fullCut.eta, Ob.len_full,
    W.η.src_arr, Arr.src_comp, W.src_inc, W.rk_eta, h.graph.r_pre, Arr.len_graph, h.on.src]

theorem pole_eq : W.pole A B p = W.d A - W.d (W.domain A B p) := by
  rw [pole, ← h.graph.d_pre]
  apply congrArg (W.d A - ·)
  rw [← W.d_im (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) h.mono_fst_inc, h.im_fst_inc, h.below.charge_im]

 
theorem integral_comp_iff (i : W.Integral C A q) :
    W.Integral C B ((Arr.comp (p) (q))) ↔ W.Integral C (W.domain A B p) q := by
  rw [h.below.integral_iff i]
  constructor
  · intro j
    have k := (h.pair_le (W.lift_on C A q) (W.lift_on C B ((Arr.comp (p) (q))))).mpr
      (by rw [i.eta_lift, j.eta_lift])
    have le := (A.fst B).map_mono k
    focus (rewrite [← Arr.im_comp, show Arr.comp (A.fst B) ((W.lift C A q).pair (W.lift C B (Arr.comp p q))) = W.lift C A q by simpa only [(W.lift_on C A q).tgt, (W.lift_on C B _).tgt] using Arr.fst_comp_pair (W.lift C A q) (W.lift C B (Arr.comp p q)), ← h.im_domain] at le; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · intro le
    rw [← h.im_fst_inc] at le
    obtain ⟨s,on,sq⟩ := (Arr.exists_comp_eq_iff h.mono_fst_inc (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).mpr le
    let y := (Arr.comp (W.inc ((HasPlus.plus (A) (B))) p.graph) (s))
    have hy : (Arr.On (y) (C) ((HasPlus.plus (A) (B)))) := by unfold y; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
    have k : (Arr.comp (A.fst B) (y)) = W.lift C A q := sq
    apply W.integral i.left h.right (i := (Arr.comp (A.snd B) (y))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    symm
    rw [← i.eta_lift, ← k]
    apply (h.pair_le (C := C) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).mp
    rw [Arr.pair_eta hy.tgt, ← h.graph.im_inc]
    exact Arr.im_comp_le_im ..

theorem integral : W.Integral (W.domain A B p) B p := by
  have on := h.on
  have := (h.integral_comp_iff h.below.toIntegral).mpr (W.integral_id h.below.left)
  rwa [h.below.eta, Arr.comp_id on.src] at this

theorem integral_iff (b : W.Below C A) :
    W.Integral C B p ↔ W.Below C (W.domain A B p) := by
  have on := h.on
  have k := h.integral_comp_iff b.toIntegral
  rw [Arr.comp_id (on.src.trans b.eta.symm)] at k
  exact k.trans ⟨Below.mk, Below.toIntegral⟩

theorem pole_nonneg : 0 ≤ W.pole A B p := by
  rw [h.pole_eq]
  exact sub_nonneg.mpr h.below.d_le

theorem pole_le_iff : W.pole A B p ≤ 0 ↔ W.Integral A B p := by
  rw [h.pole_eq, sub_nonpos, h.integral_iff h.left.below]
  refine ⟨fun le => ?_, Below.d_le⟩
  rw [h.below.eq_of_d le]
  exact h.left.below

theorem pole_zero_iff : W.pole A B p = 0 ↔ W.Integral A B p :=
  ⟨fun e => h.pole_le_iff.mp e.le,
    fun i => le_antisymm (h.pole_le_iff.mpr i) h.pole_nonneg⟩

theorem sat_graph :
    W.sat ((HasPlus.plus (A) (B))) p.graph =
      ((W.incl (W.domain A B p) A).pair (W.lift (W.domain A B p) B p)).im := by
  apply W.sat_eq_of_le (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (h.below.eta_im_pair h.integral)
  have eq := h.pole_eq
  rw [pole, sub_right_inj] at eq
  rw [eq]
  exact (W.d_im (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (h.below.mono_incl.pair_left _)).ge

end Rational

theorem Integral.pole_zero (i : W.Integral A B p) : W.pole A B p = 0 :=
  i.rational.pole_zero_iff.mpr i

theorem Integral.domain_eq (i : W.Integral A B p) : W.domain A B p = A :=
  i.rational.below.antisymm ((i.rational.integral_iff i.left.below).mp i)

namespace Below
variable (b : W.Below C A) (i : W.Integral C B p)
include b i

theorem below_domain : W.Below C (W.domain A B p) :=
  ((b.rational i).integral_iff b).mp i

theorem domain_eq_iff :
    W.domain A B p = C ↔ W.d A - W.d C ≤ W.pole A B p := by
  rw [(b.rational i).pole_eq, sub_le_sub_iff_left]
  exact ⟨fun e => (congrArg _ e).le, fun l => ((b.below_domain i).eq_of_d l).symm⟩

theorem domain_eq (s : W.Saturated ((HasPlus.plus (A) (B))) ((W.incl C A).pair (W.lift C B p)).im) :
    W.domain A B p = C := by
  rw [b.domain_eq_iff i, pole, s.deg_eq (b.eta_im_pair i),
    W.d_im (show _ = C by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (b.mono_incl.pair_left _)]

end Below

theorem rational_iff :
    W.Rational A B p ↔ ∃ C, W.Below C A ∧ W.Integral C B p :=
  ⟨fun h => ⟨_, h.below, h.integral⟩, fun ⟨_, b, i⟩ => b.rational i⟩

 

namespace Rational
variable (h : W.Rational A B p)
include h

section
variable (i : W.Integral C A q)
include i

theorem integral_comap_iff (d : W.Below D C) :
    W.Integral D B ((Arr.comp (p) (q))) ↔
      (W.incl D C).im ≤ (W.lift C A q).comap (W.incl (W.domain A B p) A).im := by
  focus (rewrite [h.integral_comp_iff (i.shrink d), d.integral_between h.below i,
    Arr.map_le_iff_le_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem precomp : W.Rational C B ((Arr.comp (p) (q))) := by
  have k := h.below.fullCut.comap i.left (W.lift_on _ _ q)
  apply k.below.rational
  rw [h.integral_comap_iff i k.below, k.im_incl]

theorem im_domain_precomp :
    (W.incl (W.domain C B ((Arr.comp (p) (q)))) C).im =
      (W.lift C A q).comap (W.incl (W.domain A B p) A).im := by
  have k := h.below.fullCut.comap i.left (W.lift_on _ _ q)
  have g := h.precomp i
  apply le_antisymm ((h.integral_comap_iff i g.below).mp g.integral)
  rw [← k.im_incl, ← k.below.below_iff g.below, ← g.integral_iff k.below,
    h.integral_comap_iff i k.below, k.im_incl]

theorem pole_precomp :
    W.pole C B ((Arr.comp (p) (q))) = W.charge.gap (W.lift C A q).im (W.incl (W.domain A B p) A).im := by
  have g := h.precomp i
  focus (rewrite [g.pole_eq, ← Arr.map_full (W.src_lift C A q), W.charge.gap_map,
    ← h.im_domain_precomp i, Charge.gap, inf_eq_right.mpr (Below.im_le ..),
    W.charge_full, g.below.charge_im]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem pole_precomp_le : W.pole C B ((Arr.comp (p) (q))) ≤ W.pole A B p := by
  rw [h.pole_precomp i, h.pole_eq]
  have le := W.gap_le_gap_left (le_refl A.full) h.below.fullCut.le
    (by rw [h.below.fullCut.eta, W.η.cut_fullT])
    (show (W.lift C A q).im ≤ _ by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  apply le.trans
  rw [Charge.gap, inf_eq_right.mpr h.below.fullCut.le, W.charge_full, h.below.charge_im]

end

 
theorem extend (b : W.Below A C) : W.Rational C B p :=
  (h.below.trans b).rational h.integral

theorem pole_extend (b : W.Below A C) :
    W.pole C B p ≤ W.pole A B p + (W.d C - W.d A) := by
  rw [h.pole_eq, add_comm, sub_add_sub_cancel]
  exact (h.below.trans b).pole_le h.integral

theorem comp (k : W.Rational C A q) : W.Rational C B ((Arr.comp (p) (q))) :=
  (h.precomp k.integral).extend k.below

theorem pole_comp (k : W.Rational C A q) :
    W.pole C B ((Arr.comp (p) (q))) ≤ W.pole A B p + W.pole C A q := by
  rw [k.pole_eq]
  exact ((h.precomp k.integral).pole_extend k.below).trans
    (add_le_add (h.pole_precomp_le k.integral) le_rfl)

theorem shrink (b : W.Below C A) : W.Rational C B p := by
  have := h.precomp b.toIntegral
  rwa [Arr.comp_id (h.on.src.trans b.eta.symm)] at this

theorem pole_shrink (b : W.Below C A) :
    W.pole C B p ≤ W.pole A B p := by
  have := h.pole_precomp_le b.toIntegral
  rwa [Arr.comp_id (h.on.src.trans b.eta.symm)] at this

 

theorem neg : W.Rational A B (-p) :=
  h.below.rational h.integral.neg

private theorem pole_neg_le : W.pole A B (-p) ≤ W.pole A B p :=
  h.pole_eq.symm ▸ h.below.pole_le h.integral.neg

theorem pole_neg : W.pole A B (-p) = W.pole A B p := by
  have e : - -p = p := Arr.ext (by simp) (by simp) fun x => by simp [Arr.neg_apply]
  exact le_antisymm h.pole_neg_le (by simpa only [e] using h.neg.pole_neg_le)

theorem add_integral (k : W.Integral A B q) : W.Rational A B (p + q) :=
  h.below.rational (h.integral.add (k.shrink h.below))

theorem add (k : W.Rational A B q) : W.Rational A B (p + q) :=
  ((h.shrink k.below).add_integral k.integral).extend k.below

theorem pole_add (k : W.Rational A B q) :
    W.pole A B (p + q) ≤ W.pole A B p + W.pole A B q := by
  have g := h.shrink k.below
  have step := (g.add_integral k.integral).pole_extend k.below
  rw [k.pole_eq]
  apply step.trans
  apply add_le_add _ le_rfl
  apply le_trans _ (h.pole_shrink k.below)
  rw [g.pole_eq]
  exact g.below.pole_le (g.integral.add (k.integral.shrink g.below))

theorem sub (k : W.Rational A B q) : W.Rational A B (p - q) :=
  h.add k.neg

theorem pole_sub (k : W.Rational A B q) :
    W.pole A B (p - q) ≤ W.pole A B p + W.pole A B q :=
  (h.pole_add k.neg).trans_eq (by rw [k.pole_neg])

end Rational
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntAdd --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Arr Ob

variable (W : Coh) [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr}

theorem integral_fst (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral ((HasPlus.plus (A) (B))) A ((W.η.ob A).fst (W.η.ob B)) :=
  W.integral (ha.plus hb) ha (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (W.η.arr_fstT A B)

theorem lift_fst (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift ((HasPlus.plus (A) (B))) A ((W.η.ob A).fst (W.η.ob B)) = A.fst B :=
  W.lift_eq (ha.plus hb) ha (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (W.η.arr_fstT A B)

theorem integral_snd (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral ((HasPlus.plus (A) (B))) B ((W.η.ob A).snd (W.η.ob B)) :=
  W.integral (ha.plus hb) hb (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (W.η.arr_sndT A B)

theorem lift_snd (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift ((HasPlus.plus (A) (B))) B ((W.η.ob A).snd (W.η.ob B)) = A.snd B :=
  W.lift_eq (ha.plus hb) hb (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (W.η.arr_sndT A B)

theorem integral_inl (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral A ((HasPlus.plus (A) (B))) ((W.η.ob A).inl (W.η.ob B)) :=
  W.integral ha (ha.plus hb) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (W.η.arr_inlT A B)

theorem lift_inl (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift A ((HasPlus.plus (A) (B))) ((W.η.ob A).inl (W.η.ob B)) = A.inl B :=
  W.lift_eq ha (ha.plus hb) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (W.η.arr_inlT A B)

theorem integral_inr (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral B ((HasPlus.plus (A) (B))) ((W.η.ob A).inr (W.η.ob B)) :=
  W.integral hb (ha.plus hb) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (W.η.arr_inrT A B)

theorem lift_inr (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift B ((HasPlus.plus (A) (B))) ((W.η.ob A).inr (W.η.ob B)) = A.inr B :=
  W.lift_eq hb (ha.plus hb) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (W.η.arr_inrT A B)

variable {W}

namespace Integral

private theorem pair_both (h : W.Integral A B f) (k : W.Integral A D g) :
    W.Integral A ((HasPlus.plus (B) (D))) (f.pair g) ∧
      W.lift A ((HasPlus.plus (B) (D))) (f.pair g) = (W.lift A B f).pair (W.lift A D g) := by
  apply W.integral_and_lift h.left (h.right.plus k.right) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [W.η.arr_pairT, h.eta_lift, k.eta_lift]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem pair (h : W.Integral A B f) (k : W.Integral A D g) :
    W.Integral A ((HasPlus.plus (B) (D))) (f.pair g) :=
  (pair_both h k).1

theorem lift_pair (h : W.Integral A B f) (k : W.Integral A D g) :
    W.lift A ((HasPlus.plus (B) (D))) (f.pair g) = (W.lift A B f).pair (W.lift A D g) :=
  (pair_both h k).2

private theorem copair_both (h : W.Integral A B f) (k : W.Integral C B g) :
    W.Integral ((HasPlus.plus (A) (C))) B (f.copair g) ∧
      W.lift ((HasPlus.plus (A) (C))) B (f.copair g) = (W.lift A B f).copair (W.lift C B g) := by
  apply W.integral_and_lift (h.left.plus k.left) h.right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [W.η.arr_copairT, h.eta_lift, k.eta_lift]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem copair (h : W.Integral A B f) (k : W.Integral C B g) :
    W.Integral ((HasPlus.plus (A) (C))) B (f.copair g) :=
  (copair_both h k).1

theorem lift_copair (h : W.Integral A B f) (k : W.Integral C B g) :
    W.lift ((HasPlus.plus (A) (C))) B (f.copair g) = (W.lift A B f).copair (W.lift C B g) :=
  (copair_both h k).2

private theorem plus_both (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) ((HasPlus.plus (f) (g))) ∧
      W.lift ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) ((HasPlus.plus (f) (g))) = (HasPlus.plus ((W.lift A B f)) ((W.lift C D g))) := by
  apply W.integral_and_lift (h.left.plus k.left) (h.right.plus k.right) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [W.η.arr_plusT, h.eta_lift, k.eta_lift]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem plus (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) ((HasPlus.plus (f) (g))) :=
  (plus_both h k).1

theorem lift_plus (h : W.Integral A B f) (k : W.Integral C D g) :
    W.lift ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) ((HasPlus.plus (f) (g))) = (HasPlus.plus ((W.lift A B f)) ((W.lift C D g))) :=
  (plus_both h k).2

end Integral

theorem Isom.plus (h : W.Isom A B f) (k : W.Isom C D g) :
    W.Isom ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) ((HasPlus.plus (f) (g))) := by
  refine ⟨h.toIntegral.plus k.toIntegral, ?_⟩
  rw [h.lift_plus k.toIntegral]
  exact h.iso_lift.plus k.iso_lift

namespace Below

theorem plus (h : W.Below A B) (k : W.Below C D) : W.Below ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) := by
  refine ⟨?_⟩
  rw [W.η.ob_plusT, ← id_plus_id]
  exact h.toIntegral.plus k.toIntegral

theorem incl_plus (h : W.Below A B) (k : W.Below C D) :
    W.incl ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) = (HasPlus.plus (W.incl A B) (W.incl C D)) := by
  rw [incl, W.η.ob_plusT, ← id_plus_id]
  exact h.lift_plus k.toIntegral

end Below

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Plus --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Ob Arr

variable {C : Sheet}

section
variable {X Y Z : C.Ob} {f g : C.Arr}

theorem Arr.ext_zip (hf : (Arr.On (f) ((HasPlus.plus (X) (Y))) (Z))) (hg : (Arr.On (g) ((HasPlus.plus (X) (Y))) (Z)))
    (he : ∀ x ∈ X.full, ∀ y ∈ Y.full, f (X.zip Y x y) = g (X.zip Y x y)) : f = g := by
  refine ext (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) fun x => ?_
  rw [← apply_id hf.src x, ← apply_id hg.src x, hp_ob_eq, ← zip_fst_snd]
  exact he _ (Ob.fst_mem ..) _ (Ob.snd_mem ..)

theorem Ob.zip_eq_zero_iff {x y} (hx : x ∈ X.full) (hy : y ∈ Y.full) :
    X.zip Y x y = 0 ↔ x = 0 ∧ y = 0 := by
  simpa [zip_zero_zero] using zip_eq_iff hx hy (X.full.zero_mem) (Y.full.zero_mem)

end

namespace Ob

variable (X Y Z : C.Ob)

@[simp] theorem src_plusSwap : (X.plusSwap Y).src = (HasPlus.plus (X) (Y)) := rfl
@[simp] theorem tgt_plusSwap : (X.plusSwap Y).tgt = (HasPlus.plus (Y) (X)) := rfl

@[simp] theorem fst_plusSwap : (Arr.comp (Y.fst X) (X.plusSwap Y)) = X.snd Y := by
  rw [plusSwap]; simpa only [Ob.tgt_snd, Ob.tgt_fst] using Arr.fst_comp_pair (X.snd Y) (X.fst Y)

@[simp] theorem snd_plusSwap : (Arr.comp (Y.snd X) (X.plusSwap Y)) = X.fst Y :=
  snd_comp_pair rfl rfl rfl

@[simp] theorem plusSwap_zip (x y : C.El) :
    X.plusSwap Y (X.zip Y x y) = Y.zip X y x := by
  rw [plusSwap, Arr.On.pair_apply (X := X.plus Y) (Y := Y) (Z := X) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩]; simp

@[simp] theorem plusSwap_inl : (Arr.comp (X.plusSwap Y) (X.inl Y)) = Y.inr X := by
  refine Arr.ext rfl rfl fun x => ?_
  simpa [comp_apply] using X.plusSwap_zip Y x 0

@[simp] theorem plusSwap_inr : (Arr.comp (X.plusSwap Y) (X.inr Y)) = Y.inl X := by
  refine Arr.ext rfl rfl fun y => ?_
  simpa [comp_apply] using X.plusSwap_zip Y 0 y

@[simp] theorem plusSwap_plusSwap : (Arr.comp (Y.plusSwap X) (X.plusSwap Y)) = ((HasPlus.plus (X) (Y))).id := by
  refine Arr.ext_zip ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ?_
  intros
  rw [comp_apply, plusSwap_zip, plusSwap_zip, hp_ob_eq, id_zip]

@[simp] theorem iso_plusSwap : (X.plusSwap Y).Iso :=
  ⟨mono_of_left_inv (X.plusSwap_plusSwap Y), epi_of_right_inv (Y.plusSwap_plusSwap X)⟩

@[simp] theorem inv_plusSwap : (X.plusSwap Y).inv = Y.plusSwap X :=
  (X.iso_plusSwap Y).inv_eq_of_right rfl (Y.plusSwap_plusSwap X)

@[simp] theorem map_plusSwap_box (U V : C.Cut) :
    (X.plusSwap Y).map (X.box Y U V) = Y.box X V U := by
  simp only [box, map_sup, ← map_comp, plusSwap_inl, plusSwap_inr]
  exact sup_comm ..

@[simp] theorem comap_plusSwap_box (U V : C.Cut) :
    (X.plusSwap Y).comap (Y.box X V U) = X.box Y U V := by
  rw [← (iso_plusSwap ..).map_inv, inv_plusSwap, map_plusSwap_box]

@[simp] theorem src_plusAssoc : (X.plusAssoc Y Z).src = (HasPlus.plus (((HasPlus.plus (X) (Y)))) (Z)) := rfl
@[simp] theorem tgt_plusAssoc : (X.plusAssoc Y Z).tgt = (HasPlus.plus X (HasPlus.plus Y Z)) := rfl

@[simp] theorem plusAssoc_zip (x y z : C.El) :
    X.plusAssoc Y Z (((HasPlus.plus (X) (Y))).zip Z (X.zip Y x y) z) =
      X.zip ((HasPlus.plus (Y) (Z))) x (Y.zip Z y z) := by
  rw [plusAssoc, Arr.On.pair_apply (X := (X.plus Y).plus Z) (Y := X) (Z := Y.plus Z) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩, Arr.On.pair_apply (X := (X.plus Y).plus Z) (Y := Y) (Z := Z) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩]
  simp [Arr.comp_apply, Ob.fst_zip, Ob.snd_zip, Ob.id_apply]

@[simp] theorem iso_plusAssoc : (X.plusAssoc Y Z).Iso := by
  constructor
  · rw [mono_iff, src_plusAssoc]
    intro a ha e
    obtain ⟨b,hb,z,hz,rfl⟩ := exists_zip ha
    obtain ⟨x,hx,y,hy,rfl⟩ := exists_zip hb
    rw [plusAssoc_zip, hp_ob_eq, zip_eq_zero_iff hx (zip_mem ..), zip_eq_zero_iff hy hz] at e
    rw [e.1, e.2.1, e.2.2, zip_zero_zero, zip_zero_zero]
  · rw [epi_iff, src_plusAssoc, tgt_plusAssoc]
    intro a ha
    obtain ⟨x,-,b,hb,rfl⟩ := exists_zip ha
    obtain ⟨y,-,z,-,rfl⟩ := exists_zip (by simpa [hp_ob_eq] using hb)
    exact ⟨_, zip_mem .., plusAssoc_zip ..⟩

@[simp] theorem inv_plusAssoc_zip (x y z : C.El) :
    (X.plusAssoc Y Z).inv (X.zip ((HasPlus.plus (Y) (Z))) x (Y.zip Z y z)) =
      ((HasPlus.plus (X) (Y))).zip Z (X.zip Y x y) z := by
  rw [← plusAssoc_zip, (iso_plusAssoc ..).inv_apply_apply (zip_mem ..)]

@[simp] theorem map_plusAssoc_box (U V W : C.Cut) :
    (X.plusAssoc Y Z).map (((HasPlus.plus (X) (Y))).box Z (X.box Y U V) W) =
      X.box ((HasPlus.plus (Y) (Z))) U (Y.box Z V W) := by
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb,z,hz,rfl⟩ := mem_box_iff_exists.mp ha
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_box_iff_exists.mp hb
    rw [plusAssoc_zip]
    exact zip_mem_box_of_mem _ _ hx (zip_mem_box_of_mem _ _ hy hz)
  · intro a ha
    obtain ⟨x,hx,b,hb,rfl⟩ := mem_box_iff_exists.mp ha
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_box_iff_exists.mp hb
    exact ⟨_, zip_mem_box_of_mem _ _ (zip_mem_box_of_mem _ _ hx hy) hz, plusAssoc_zip ..⟩

@[simp] theorem comap_plusAssoc_box (U V W : C.Cut) :
    (X.plusAssoc Y Z).comap (X.box ((HasPlus.plus (Y) (Z))) U (Y.box Z V W)) =
      ((HasPlus.plus (X) (Y))).box Z (X.box Y U V) W := by
  rw [← map_plusAssoc_box, comap_map_of_le]
  · rw [(iso_plusAssoc ..).mono.ker]; exact bot_le
  · exact box_le_full ..

end Ob

namespace Arr.On

variable {X Y Z X' Y' Z' : C.Ob} {f g h : C.Arr}

theorem plusSwap_nat (hf : (Arr.On (f) (X) (X'))) (hg : (Arr.On (g) (Y) (Y'))) :
    (Arr.comp (X'.plusSwap Y') (((HasPlus.plus (f) (g))))) = (Arr.comp (((HasPlus.plus (g) (f)))) (X.plusSwap Y)) := by
  refine Arr.ext_zip (X := X) (Y := Y) (Z := (HasPlus.plus (Y') (X'))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    (fun x _ y _ => ?_)
  rw [comp_apply, hf.plus_zip hg, plusSwap_zip, comp_apply, plusSwap_zip, hg.plus_zip hf]

theorem plusAssoc_nat
    (hf : (Arr.On (f) (X) (X'))) (hg : (Arr.On (g) (Y) (Y'))) (hh : (Arr.On (h) (Z) (Z'))) :
    (Arr.comp (X'.plusAssoc Y' Z') (((HasPlus.plus (((HasPlus.plus (f) (g)))) (h))))) = (Arr.comp (((HasPlus.plus (f) (HasPlus.plus (g) (h))))) (X.plusAssoc Y Z)) := by
  refine Arr.ext_zip (X := (HasPlus.plus (X) (Y))) (Y := Z) (Z := (HasPlus.plus (X') (HasPlus.plus (Y') (Z'))))
    (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (fun a ha z _ => ?_)
  obtain ⟨x,-,y,-,rfl⟩ := exists_zip ha
  rw [comp_apply, (hf.plus hg).plus_zip hh, hf.plus_zip hg, plusAssoc_zip, comp_apply,
    plusAssoc_zip, hp_ob_eq, hf.plus_zip (hg.plus hh), hg.plus_zip hh]; rfl

theorem plusSwap_pair (hf : (Arr.On (f) (Z) (X))) (hg : (Arr.On (g) (Z) (Y))) :
    (Arr.comp (X.plusSwap Y) (f.pair g)) = g.pair f := by
  refine Arr.ext (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (fun z => ?_)
  rw [comp_apply, hf.pair_apply hg, plusSwap_zip, hg.pair_apply hf]

theorem plusAssoc_pair (hf : (Arr.On (f) (X') (X))) (hg : (Arr.On (g) (X') (Y))) (hh : (Arr.On (h) (X') (Z))) :
    (Arr.comp (X.plusAssoc Y Z) ((f.pair g).pair h)) = f.pair (g.pair h) := by
  refine Arr.ext (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (fun w => ?_)
  rw [comp_apply, (hf.pair hg).pair_apply hh, hf.pair_apply hg, plusAssoc_zip,
    hf.pair_apply (hg.pair hh), hg.pair_apply hh]

theorem copair_plusSwap (hf : (Arr.On (f) (X) (Z))) (hg : (Arr.On (g) (Y) (Z))) :
    (Arr.comp (f.copair g) (Y.plusSwap X)) = g.copair f := by
  refine Arr.ext_zip (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (hg.copair hf) (fun y _ x _ => ?_)
  focus (rewrite [comp_apply, plusSwap_zip, copair_zip, copair_zip, add_comm]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem copair_plusAssoc (hf : (Arr.On (f) (X) (X'))) (hg : (Arr.On (g) (Y) (X'))) (hh : (Arr.On (h) (Z) (X'))) :
    (Arr.comp (f.copair (g.copair h)) (X.plusAssoc Y Z)) = (f.copair g).copair h := by
  refine Arr.ext_zip (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) ((hf.copair hg).copair hh) (fun a ha z _ => ?_)
  obtain ⟨x,-,y,-,rfl⟩ := exists_zip ha
  focus (rewrite [comp_apply, plusAssoc_zip, copair_zip, copair_zip, copair_zip, copair_zip, add_assoc]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem map_plusSwap_graph (hf : (Arr.On (f) (X) (Y))) (hi : f.Iso) :
    (X.plusSwap Y).map f.graph = f.inv.graph := by
  obtain ⟨rfl, rfl⟩ := hf
  have e : f.pair f.src.id = (Arr.comp (f.tgt.id.pair f.inv) (f)) := by
    focus (rewrite [pair_comp, id_comp, hi.inv_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  have hid : (Arr.On (f.src.id) (f.src) (f.src)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  rw [graph, ← im_comp, plusSwap_pair hid (on_self f), e, im_comp,
    hi.epi.im, map_full (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), graph, src_inv]

end Arr.On
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Rational --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet

variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr} {X Y : W.G.Cut}

omit [W.Strict] in
theorem Integral.map_supermod (h : W.Integral A B f) (x : W.Reg A X) (y : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ f.comap Y) + W.deg B (Y ⊔ f.map X) := by
  rw [← h.eta_lift]
  exact W.map_supermod (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) x y

namespace Rational

private theorem plusSwap' (a : W.Bundle A) (b : W.Bundle B) :
    W.Isom ((HasPlus.plus (A) (B))) ((HasPlus.plus (B) (A))) ((W.η.ob A).plusSwap (W.η.ob B)) :=
  W.isom (a.plus b) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (A.iso_plusSwap B)
    (by focus (rewrite [Ob.plusSwap, Ob.plusSwap, W.η.arr_pairT, W.η.arr_fstT, W.η.arr_sndT]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))))

variable (h : W.Rational A B f)
include h

theorem inv (i : f.Iso) : W.Rational B A f.inv := by
  have on := h.on
  refine ⟨h.right,h.left,by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), ?_⟩
  rw [← on.map_plusSwap_graph i]
  exact (plusSwap' h.left h.right).reg_map h.graph

theorem deg_graph_inv (i : f.Iso) :
    W.deg ((HasPlus.plus (B) (A))) f.inv.graph = W.deg ((HasPlus.plus (A) (B))) f.graph := by
  rw [← h.on.map_plusSwap_graph i, (plusSwap' h.left h.right).deg_map h.graph]

theorem pole_inv (i : f.Iso) :
    W.pole B A f.inv = W.pole A B f + (W.d B - W.d A) := by
  rw [pole, pole, h.deg_graph_inv i]
  ring

theorem d_domain_inv (i : f.Iso) :
    W.d (W.domain B A f.inv) = W.d (W.domain A B f) := by
  have e := h.pole_inv i
  rw [(h.inv i).pole_eq, h.pole_eq] at e
  linarith

theorem isom_domain (i : f.Iso) :
    W.Isom (W.domain A B f) (W.domain B A f.inv) f := by
  apply Integral.isom _ i (h.d_domain_inv i).le
  rw [← (h.inv i).integral_comp_iff h.integral, i.inv_comp, h.integral.on.src]
  exact h.below.toIntegral

theorem reg_map (x : W.Reg A X) : W.Reg B (f.map X) :=
  h.integral.reg_map (h.below.reg_iff.mpr x)

theorem reg_comap (y : W.Reg B Y) : W.Reg A (f.comap Y) :=
  h.below.reg_iff.mp (h.integral.reg_comap y)

theorem reg_im : W.Reg B f.im := by
  rw [← Arr.map_full h.on.src]
  exact h.reg_map h.left.reg_full

theorem reg_ker : W.Reg A f.ker :=
  h.reg_comap h.right.reg_bot

theorem map_supermod (x : W.Reg A X) (y : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ f.comap Y) + W.deg B (Y ⊔ f.map X) + W.pole A B f := by
  have x' := h.below.reg_iff.mpr x
  rw [h.pole_eq]
  linarith [h.integral.map_supermod x' y, h.below.deg_diff_le x',
    h.below.deg_le (x'.inf (h.integral.reg_comap y))]

theorem le_deg_map (m : f.Mono) (x : W.Reg A X) :
    W.deg A X ≤ W.deg B (f.map X) + W.pole A B f := by
  have x' := h.below.reg_iff.mpr x
  rw [h.pole_eq]
  linarith [h.below.deg_diff_le x', h.integral.le_deg_map m x']

theorem deg_ker_im :
    W.d A ≤ W.deg A f.ker + W.deg B f.im + W.pole A B f := by
  have := h.map_supermod h.left.reg_full h.right.reg_bot
  rwa [W.deg_full, h.right.deg_bot, add_zero, bot_sup_eq, Arr.map_full h.on.src,
    ← Arr.ker, inf_eq_right.mpr h.reg_ker.le] at this

theorem d_le (i : f.Iso) : W.d A ≤ W.d B + W.pole A B f := by
  linarith [(h.inv i).pole_nonneg, h.pole_inv i]

 

section
variable (x : W.Reg A X) (y : W.Reg B Y) (le : f.map X ≤ Y)
include x y le

theorem subMap : W.Rational (W.pre A X) (W.pre B Y) (f.subMap X Y) :=
  (h.below.pre (h.below.reg_iff.mpr x)).rational
    (h.integral.subMap (h.below.reg_iff.mpr x) y le)

theorem quotMap : W.Rational (W.post A X) (W.post B Y) (f.quotMap X Y) :=
  (h.below.post (h.below.reg_iff.mpr x)).rational
    (h.integral.quotMap (h.below.reg_iff.mpr x) y le)

 
theorem pole_pre_post :
    W.pole (W.pre A X) (W.pre B Y) (f.subMap X Y) +
      W.pole (W.post A X) (W.post B Y) (f.quotMap X Y) ≤ W.pole A B f := by
  have x' := h.below.reg_iff.mpr x
  have l := (h.below.pre x').pole_le (h.integral.subMap x' y le)
  have r := (h.below.post x').pole_le (h.integral.quotMap x' y le)
  refine (add_le_add l r).trans_eq ?_
  rw [h.pole_eq, x.d_pre, x.d_post, x'.d_pre, x'.d_post]
  ring

theorem pole_subMap :
    W.pole (W.pre A X) (W.pre B Y) (f.subMap X Y) ≤ W.pole A B f :=
  le_trans (le_add_of_nonneg_right (h.quotMap x y le).pole_nonneg)
    (h.pole_pre_post x y le)

theorem pole_quotMap :
    W.pole (W.post A X) (W.post B Y) (f.quotMap X Y) ≤ W.pole A B f :=
  le_trans (le_add_of_nonneg_left (h.subMap x y le).pole_nonneg)
    (h.pole_pre_post x y le)
end

 

 
theorem pole_precomp_epi (k : W.Integral C A g) (e : (W.lift C A g).Epi) :
    W.pole C B ((Arr.comp (f) (g))) = W.pole A B f := by
  rw [h.pole_precomp k, e.im, W.tgt_lift, Charge.gap,
    inf_eq_right.mpr h.below.fullCut.le, W.charge_full, h.below.charge_im, h.pole_eq]

theorem pole_postcomp_le (k : W.Integral B C g) :
    W.pole A C ((Arr.comp (g) (f))) ≤ W.pole A B f := by
  simpa only [k.pole_zero, zero_add] using k.rational.pole_comp h

theorem below_domain_postcomp (k : W.Integral B C g) :
    W.Below (W.domain A B f) (W.domain A C ((Arr.comp (g) (f)))) :=
  h.below.below_domain (k.comp h.integral)

theorem domain_postcomp (k : W.Integral B C g) (m : g.Mono)
    (s : W.Saturated C (W.lift B C g).im) :
    W.domain A C ((Arr.comp (g) (f))) = W.domain A B f := by
  refine Eq.symm ((h.below_domain_postcomp k).antisymm ?_)
  have r := k.rational.comp h
  rw [← h.integral_iff r.below,
    ← W.integral_cancel_mono k.right (W.lift_on _ _ g) (k.mono_lift.mpr m) s h.on.tgt,
    k.eta_lift]
  exact r.integral

theorem pole_postcomp (k : W.Integral B C g) (m : g.Mono)
    (s : W.Saturated C (W.lift B C g).im) :
    W.pole A C ((Arr.comp (g) (f))) = W.pole A B f := by
  rw [(k.rational.comp h).pole_eq, h.domain_postcomp k m s, h.pole_eq]

theorem pole_postcomp_isom (k : W.Isom B C g) :
    W.pole A C ((Arr.comp (g) (f))) = W.pole A B f := by
  apply h.pole_postcomp k.toIntegral k.iso.mono
  rw [k.iso_lift.epi.im, W.tgt_lift]
  exact W.saturated_full C

 

section
variable (k : W.Rational C D g)
include k

theorem plus : W.Rational ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) ((HasPlus.plus (f) (g))) :=
  (h.below.plus k.below).rational (h.integral.plus k.integral)

 
theorem domain_plus :
    W.domain ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) ((HasPlus.plus (f) (g))) = (HasPlus.plus (W.domain A B f) (W.domain C D g)) := by
  refine Below.antisymm ?_
    ((h.below.plus k.below).below_domain (h.integral.plus k.integral))
  have hf := h.on
  have hg := k.on
  have r := h.plus k
  have l₁ := (W.integral_fst h.right k.right).comp r.integral
  have l₂ := (W.integral_snd h.right k.right).comp r.integral
  rw [hp_arr_eq] at l₁
  focus (rewrite [Arr.fst_plus, ← hp_arr_eq, hf.src, hg.src, h.integral_comp_iff
    ((W.integral_fst h.left k.left).shrink r.below)] at l₁; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  rw [hp_arr_eq] at l₂
  focus (rewrite [Arr.snd_plus, ← hp_arr_eq, hf.src, hg.src, k.integral_comp_iff
    ((W.integral_snd h.left k.left).shrink r.below)] at l₂; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  constructor
  rw [r.below.eta, W.η.ob_plusT, ← Arr.pair_fst_snd_id]
  exact l₁.pair l₂

theorem pole_plus :
    W.pole ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) ((HasPlus.plus (f) (g))) = W.pole A B f + W.pole C D g := by
  rw [(h.plus k).pole_eq, h.domain_plus k, W.d_plus, W.d_plus, h.pole_eq, k.pole_eq]
  ring

end

theorem pair (k : W.Rational A D g) : W.Rational A ((HasPlus.plus (B) (D))) (f.pair g) := by
  have hf := h.on
  have hg := k.on
  have i := W.integral_id h.left
  have r := (h.plus k).precomp (i.pair i)
  rwa [Arr.plus_pair (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), Arr.comp_id hf.src, Arr.comp_id hg.src] at r

theorem pole_pair (k : W.Rational A D g) :
    W.pole A ((HasPlus.plus (B) (D))) (f.pair g) ≤ W.pole A B f + W.pole A D g := by
  have hf := h.on
  have hg := k.on
  have i := W.integral_id h.left
  have r := (h.plus k).pole_precomp_le (i.pair i)
  rwa [Arr.plus_pair (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), Arr.comp_id hf.src, Arr.comp_id hg.src, h.pole_plus k] at r

theorem copair (k : W.Rational C B g) : W.Rational ((HasPlus.plus (A) (C))) B (f.copair g) :=
  (h.below.plus k.below).rational (h.integral.copair k.integral)

theorem pole_copair (k : W.Rational C B g) :
    W.pole ((HasPlus.plus (A) (C))) B (f.copair g) ≤ W.pole A B f + W.pole C B g := by
  refine ((h.below.plus k.below).pole_le (h.integral.copair k.integral)).trans_eq ?_
  rw [h.pole_eq, k.pole_eq, W.d_plus, W.d_plus]
  ring

 

theorem cancel_epi (e : f.Epi) (hs : g.src = W.η.ob B) :
    W.Rational A C ((Arr.comp (g) (f))) ↔ W.Rational B C g := by
  refine ⟨fun r => ⟨h.right,r.right,⟨hs,r.on.tgt⟩,?_⟩,fun k => k.comp h⟩
  have k := (h.pair r).reg_im
  have hf := h.on
  focus (rewrite [Arr.graph, hs, ← Arr.map_full (show _ = W.η.ob B by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), ← hf.tgt, ← e.im,
    ← Arr.im_comp, Arr.pair_comp, Arr.id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cancel_mono (m : f.Mono) (ht : g.tgt = W.η.ob A) :
    W.Rational C B ((Arr.comp (f) (g))) ↔ W.Rational C A g := by
  refine ⟨fun r => ?_, h.comp⟩
  have on : (Arr.On (g) (W.η.ob C) (W.η.ob A)) := ⟨r.on.src, ht⟩
  refine ⟨r.left,h.left,on,?_⟩
  have k := ((W.integral_id r.left).rational.plus h).reg_comap r.graph
  have hf := h.on
  have eq : ((HasPlus.plus ((W.η.ob C).id) (f))).map g.graph = ((Arr.comp (f) (g))).graph := by
    focus (rewrite [Arr.graph, ← Arr.im_comp, Arr.plus_pair, Arr.id_comp, Arr.graph, Arr.src_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  have mm : ((HasPlus.plus ((W.η.ob C).id) (f))).Mono := by rw [hp_arr_eq]; exact Arr.Mono.plus (Ob.ker_id _) m
  rwa [← eq, mm.comap_map (by simpa only [hp_arr_eq, Arr.src_plus, Ob.src_id, on.src, on.tgt, hf.src] using g.graph_le_full)] at k

end Rational
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Codomain --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet

variable (W : Coh)

 
def pushForm (A : W.C.Ob) (f : W.G.Arr) : W.C.Ob :=
  W.transport (W.post A f.ker) (f.outOf ((W.η.ob A).proj f.ker))

 
def codomain (A B : W.C.Ob) (f : W.G.Arr) : W.C.Ob :=
  W.pushForm ((HasPlus.plus (A) (B))) (f.copair (W.η.ob B).id)

variable [W.Strict] {A B C : W.C.Ob} {f g : W.G.Arr}

section
variable (s : f.src = W.η.ob A) (e : f.Epi) (k : W.Reg A f.ker)
include s e k

theorem isom_post_pushForm :
    W.Isom (W.post A f.ker) (W.pushForm A f) (f.outOf ((W.η.ob A).proj f.ker)) :=
  W.transport_isom k.bundle_post (by focus (rewrite [Arr.src_outOf, Ob.tgt_proj, k.eta_post]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))))
    (Arr.iso_outOf e (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by focus (rewrite [Ob.ker_proj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))))

theorem d_pushForm :
    W.d (W.pushForm A f) = W.d A - W.deg A f.ker := by
  rw [← (W.isom_post_pushForm s e k).d, k.d_post]

private theorem pushForm_spec :
    W.Integral A (W.pushForm A f) f ∧ (W.lift A (W.pushForm A f) f).Epi := by
  let p := (W.η.ob A).proj f.ker
  have eq : (Arr.comp (f.outOf p) (p)) = f :=
    Arr.outOf_comp (by unfold p; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by unfold p; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by unfold p; focus (rewrite [Ob.ker_proj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))))
  unfold p at eq
  have i := W.isom_post_pushForm s e k
  have I := i.toIntegral
  refine ⟨?_, ?_⟩
  · simpa only [eq] using I.comp k.integral_proj
  · have L := I.lift_comp k.integral_proj
    rw [eq, k.lift_proj] at L
    rw [L]
    exact i.iso_lift.epi.comp (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem integral_pushForm : W.Integral A (W.pushForm A f) f :=
  (W.pushForm_spec s e k).1

theorem epi_pushForm : (W.lift A (W.pushForm A f) f).Epi :=
  (W.pushForm_spec s e k).2

end

variable {W}

omit [W.Strict] in
theorem Integral.cancel_epi (i : W.Integral A B f) (e : (W.lift A B f).Epi)
    (s : g.src = W.η.ob B) :
    W.Integral A C ((Arr.comp (g) (f))) ↔ W.Integral B C g := by
  rw [← i.eta_lift]
  exact W.integral_cancel_epi i.left i.right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) e s

omit [W.Strict] in
theorem Integral.below_of_epi (i : W.Integral A B f) (e : (W.lift A B f).Epi)
    (j : W.Integral A C f) : W.Below B C := by
  constructor
  rw [← i.cancel_epi e (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), Arr.id_comp i.on.tgt]
  exact j

theorem Integral.pushForm_below (i : W.Integral A B f) (e : f.Epi) :
    W.Below (W.pushForm A f) B :=
  (W.integral_pushForm i.on.src e i.rational.reg_ker).below_of_epi
    (W.epi_pushForm i.on.src e i.rational.reg_ker) i

theorem Integral.pushForm_eq (i : W.Integral A B f) (e : (W.lift A B f).Epi) :
    W.pushForm A f = B := by
  have p : f.Epi := by rw [← i.eta_lift]; exact W.η.epi_arrT e
  exact (i.pushForm_below p).antisymm
    (i.below_of_epi e (W.integral_pushForm i.on.src p i.rational.reg_ker))

private theorem ker_copair_id {S : Sheet} (f : S.Arr) :
    (f.copair f.tgt.id).ker = (-f).graph := by
  apply Cut.ext; intro
  focus (rewrite [Arr.mem_ker, Arr.mem_graph, Arr.src_neg, Arr.tgt_neg, Arr.src_copair, Ob.src_id,
    Arr.copair_apply, Arr.neg_apply, Ob.src_id, Ob.id_apply, neg_eq_iff_add_eq_zero]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact (f.src.snd f.tgt).apply_mem _ | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

namespace Rational

variable (h : W.Rational A B f)
include h

omit [W.Strict] in
private theorem epi_copair_id : (f.copair (W.η.ob B).id).Epi :=
  Arr.Epi.copair_right (Ob.epi_id _) h.on.tgt

theorem integral_copair :
    W.Integral ((HasPlus.plus (A) (B))) (W.codomain A B f) (f.copair (W.η.ob B).id) :=
  have k := h.copair (W.integral_id h.right).rational
  W.integral_pushForm k.on.src h.epi_copair_id k.reg_ker

theorem epi_copair :
    (W.lift ((HasPlus.plus (A) (B))) (W.codomain A B f) (f.copair (W.η.ob B).id)).Epi :=
  have k := h.copair (W.integral_id h.right).rational
  W.epi_pushForm k.on.src h.epi_copair_id k.reg_ker

theorem d_codomain : W.d (W.codomain A B f) = W.d B + W.pole A B f := by
  have k := h.copair (W.integral_id h.right).rational
  rw [codomain, W.d_pushForm k.on.src h.epi_copair_id k.reg_ker,
    ← h.on.tgt, ker_copair_id, W.d_plus, ← h.pole_neg, pole]
  ring

theorem integral_codomain : W.Integral A (W.codomain A B f) f := by
  have hf := h.on
  have i := h.integral_copair.comp (W.integral_inl h.left h.right)
  focus (rewrite [Arr.copair_inl] at i; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem below_codomain : W.Below B (W.codomain A B f) := by
  have hf := h.on
  have i := h.integral_copair.comp (W.integral_inr h.left h.right)
  focus (rewrite [Arr.copair_inr] at i; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact ⟨i⟩

theorem epi_lift_copair :
    ((W.lift A (W.codomain A B f) f).copair (W.incl B (W.codomain A B f))).Epi := by
  rw [incl, ← h.integral_codomain.lift_copair h.below_codomain.toIntegral]
  exact h.epi_copair

 
theorem integral_postcomp_iff (j : W.Integral B C g) :
    W.Integral A C ((Arr.comp (g) (f))) ↔ W.Integral (W.codomain A B f) C g := by
  refine ⟨fun i => ?_, fun k => k.comp h.integral_codomain⟩
  have hf := h.on
  have hg := j.on
  focus (rewrite [← h.integral_copair.cancel_epi h.epi_copair (hg.src.trans h.below_codomain.eta),
    Arr.comp_copair, Arr.comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact i.copair j

theorem integral_codomain_iff (k : W.Below B C) :
    W.Integral A C f ↔ W.Below (W.codomain A B f) C :=
  ⟨fun i => h.integral_copair.below_of_epi h.epi_copair (i.copair k.toIntegral),
   h.integral_codomain.grow⟩

end Rational

theorem Integral.codomain_eq (i : W.Integral A B f) : W.codomain A B f = B :=
  ((i.rational.integral_codomain_iff i.right.below).mp i).antisymm
    i.rational.below_codomain

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Ext --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D : Sheet} {F G : C.Map D}

theorem ext (dom : ∀ X, F.Dom X ↔ G.Dom X) (arr : ∀ f, F.arr f = G.arr f) : F = G := by
  have ed := funext fun X => propext (dom X)
  have eo : F.ob = G.ob := by
    funext X
    simpa only [src_arr, Ob.src_id] using congrArg Arr.src (arr X.id)
  have ea := funext arr
  cases F; cases G
  cases ed; cases eo; cases ea; rfl

theorem ext_total [F.Total] [G.Total] (arr : ∀ f, F.arr f = G.arr f) : F = G :=
  ext (fun X => iff_of_true (F.dom_all X) (G.dom_all X)) arr

theorem cut_eq_of_arr [C.Reg] [F.Total] [G.Total] [F.PP] [G.PP]
    (arr : ∀ f, F.arr f = G.arr f) (U : C.Cut) : F.cut U = G.cut U := by
  induction U using Cut.induction_sup with
  | single X U h =>
    rw [← Ob.im_incl h, F.cut_im (F.dom_all _) (F.dom_all _),
      G.cut_im (G.dom_all _) (G.dom_all _), arr]
  | sup _ _ ha hb =>
    rw [F.cut_sup, G.cut_sup, ha, hb]

theorem PP.ext {p q : F.PP} (cut : ∀ U, p.cut U = q.cut U) : p = q := by
  have e := funext cut
  cases p; cases q; cases e; rfl

theorem PP.unique [C.Reg] [F.Total] (p q : F.PP) : p = q :=
  PP.ext (@cut_eq_of_arr _ _ F F _ _ _ p q (fun _ => rfl))

variable [C.Tensor] [D.Tensor]

theorem Sym.ext {s t : F.Sym}
    (hu : s.unit = t.unit)
    (hm : ∀ X Y, s.split X Y = t.split X Y) :
    s = t := by
  have em := funext (fun X => funext (hm X))
  rcases s with ⟨⟨⟩,_⟩
  rcases t with ⟨⟨⟩,_⟩
  cases hu; cases em; rfl

theorem Sym.unique_strict [F.Total] (s t : F.Sym)
    (hs : @StrictMul _ _ _ _ F s) (ht : @StrictMul _ _ _ _ F t) : s = t :=
  Sym.ext (hs.unit_one.trans ht.unit_one.symm) fun X Y =>
    (hs.split_id X Y (F.dom_all _) (F.dom_all _)).trans
      (ht.split_id X Y (F.dom_all _) (F.dom_all _)).symm

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Comp --- -/
namespace Conjectures.Bsd.SeedC03.Coh.Map
open Sheet

variable {U W V Z : Coh} [U.Strict] [W.Strict] [V.Strict] [Z.Strict]

theorem ext' {F G : W.Map V} (hc : F.c = G.c) (hg : F.g = G.g) : F = G := by
  rcases F with @⟨c, g, ct, cp, cs, cs', gt, gp, gs, gs', _⟩
  rcases G with @⟨d, h, dt, dp, ds, ds', ht, hp, hs, hs', _⟩
  cases hc; cases hg
  have ec := Sheet.Map.Sym.unique_strict cs ds cs'.toStrictMul ds'.toStrictMul
  have eg := Sheet.Map.Sym.unique_strict gs hs gs'.toStrictMul hs'.toStrictMul
  have pc := Sheet.Map.PP.unique cp dp
  have pg := Sheet.Map.PP.unique gp hp
  cases ec; cases eg; cases pc; cases pg
  rfl

theorem ext {F G : W.Map V}
    (hc : ∀ f, F.c.arr f = G.c.arr f)
    (hg : ∀ f, F.g.arr f = G.g.arr f) :
    F = G :=
  ext' (Sheet.Map.ext_total hc) (Sheet.Map.ext_total hg)

theorem Over.g_eq {F : W.Map V} {g : W.G.Map V.G}
    [g.Total] [g.PP] (h : F.Over g) : F.g = g :=
  Sheet.Map.ext_total h.arr

theorem over_of_eq {F : W.Map V} {g : W.G.Map V.G}
    [g.Total] [g.PP] (h : F.g = g) : F.Over g where
  ob x := congrArg (fun f => f.ob x) h
  arr x := congrArg (fun f => f.arr x) h
  cut := Sheet.Map.cut_eq_of_arr (fun x => congrArg (fun f => f.arr x) h)

 
def id (W : Coh) [W.Strict] : W.Map W where
  c := W.C.idMap
  g := W.G.idMap
  eta_ob _ := rfl
  eta_arr _ := rfl
  rk _ := rfl
  d _ := rfl
  bundle h := h
  roof _ := rfl

 
def comp (G : W.Map V) (F : U.Map W) : U.Map V where
  c := G.c.comp F.c
  g := G.g.comp F.g
  eta_ob _ := (G.eta_ob _).trans (congrArg G.g.ob (F.eta_ob _))
  eta_arr _ := (G.eta_arr _).trans (congrArg G.g.arr (F.eta_arr _))
  rk _ := (G.rk _).trans (F.rk _)
  d _ := (G.d _).trans (F.d _)
  bundle h := G.bundle (F.bundle h)
  roof _ := (congrArg G.c.arr (F.roof _)).trans (G.roof _)

variable (W)

@[simp] theorem id_c_ob (x) : (id W).c.ob x = x := rfl
@[simp] theorem id_c_arr (x) : (id W).c.arr x = x := rfl
@[simp] theorem id_c_cut (x) : (id W).c.cut x = x := rfl
@[simp] theorem id_g_ob (x) : (id W).g.ob x = x := rfl
@[simp] theorem id_g_arr (x) : (id W).g.arr x = x := rfl
@[simp] theorem id_g_cut (x) : (id W).g.cut x = x := rfl

variable {W} (H : V.Map Z) (G : W.Map V) (F : U.Map W)

@[simp] theorem comp_c_ob (x) : (G.comp F).c.ob x = G.c.ob (F.c.ob x) := rfl
@[simp] theorem comp_c_arr (x) : (G.comp F).c.arr x = G.c.arr (F.c.arr x) := rfl
@[simp] theorem comp_c_cut (x) : (G.comp F).c.cut x = G.c.cut (F.c.cut x) := rfl
@[simp] theorem comp_g_ob (x) : (G.comp F).g.ob x = G.g.ob (F.g.ob x) := rfl
@[simp] theorem comp_g_arr (x) : (G.comp F).g.arr x = G.g.arr (F.g.arr x) := rfl
@[simp] theorem comp_g_cut (x) : (G.comp F).g.cut x = G.g.cut (F.g.cut x) := rfl

@[simp] theorem comp_id : F.comp (id U) = F := by apply ext <;> intro <;> rfl

@[simp] theorem id_comp : (id W).comp F = F := by apply ext <;> intro <;> rfl

theorem comp_assoc : (H.comp G).comp F = H.comp (G.comp F) := by apply ext <;> intro <;> rfl

end Conjectures.Bsd.SeedC03.Coh.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Roof --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}
variable [W.Strict]

@[simp] theorem roof_tgt (A) : (W.roof A).tgt = A := Strict.roof_tgt A

theorem roof_on (A) : (Arr.On (W.roof A) ((W.roof A).src) (A)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem roof_src (A) : W.Bundle (W.roof A).src := Strict.roof_src A

theorem roof_epi (A) : (W.roof A).Epi := Strict.roof_epi A

theorem roof_id (h : W.Bundle A) : W.roof A = A.id := Strict.roof_id h

theorem rename {i : W.G.Arr} (hf : (Arr.On (f) (A) (B)))
    (e : f.Epi) (a : W.Bundle A) (h : i.Iso) (s : i.src = W.η.ob B) :
    ∃ g : W.C.Arr, g.src = B ∧ g.Iso ∧ W.η.arr g = i ∧
      (¬ W.Bundle B → (Arr.comp (g) (f)) = W.roof g.tgt) := by
  obtain ⟨rfl,rfl⟩ := hf
  exact Strict.rename e a h s

theorem compare (hf : (Arr.On (f) (A) (B))) (i : f.Iso) (e : W.η.arr f = (W.η.ob A).id)
    (sq : ¬ W.Bundle A → (Arr.comp (f) (W.roof A)) = W.roof B) :
    f = A.id := by
  obtain ⟨rfl,rfl⟩ := hf
  exact Strict.compare i e sq

theorem compare_ob (hf : (Arr.On (f) (A) (B))) (i : f.Iso) (e : W.η.arr f = (W.η.ob A).id)
    (sq : ¬ W.Bundle A → (Arr.comp (f) (W.roof A)) = W.roof B) :
    A = B := by
  rw [← hf.tgt, W.compare hf i e sq, Ob.tgt_id]

theorem roof_mul (h : ¬ W.Bundle (A * B)) :
    W.roof (A * B) = W.roof A * W.roof B := Strict.roof_mul h

theorem roof_plus (A B) : W.roof ((HasPlus.plus (A) (B))) = (HasPlus.plus (W.roof A) (W.roof B)) :=
  Strict.roof_plus A B

theorem roof_tag (A : W.C.Ob) (r : ℝ) :
    (W.roof (A.tag r)).src = (W.roof A).src.tag r ∧
      (Arr.comp (W.roof (A.tag r)) ((W.roof A).src.enter r)) = (Arr.comp (A.enter r) (W.roof A)) :=
  Strict.roof_tag A r

theorem roof_quot (u : U ≤ A.full) (h : ¬ W.Bundle (A.quot U)) :
    W.roof (A.quot U) = (Arr.comp (A.proj U) (W.roof A)) :=
  Strict.roof_quot u h

theorem roof_sub (u : U ≤ A.full) (h : ¬ W.Bundle (A.sub U)) :
    (Arr.comp (A.incl U) (W.roof (A.sub U))) = (Arr.comp (W.roof A) ((W.roof A).src.incl ((W.roof A).comap U))) :=
  Strict.roof_sub u h

theorem roof_sub_src (u : U ≤ A.full) (h : ¬ W.Bundle (A.sub U)) :
    (W.roof (A.sub U)).src = (W.roof A).src.sub ((W.roof A).comap U) := by
  simpa using congrArg Arr.src (W.roof_sub u h)

theorem roof_detect (s : (W.roof A).src = (W.roof B).src)
    (k : (W.roof A).ker = (W.roof B).ker)
    (e : W.η.arr (W.roof A) = W.η.arr (W.roof B)) : A = B := by
  have i := Arr.iso_outOf (W.roof_epi _) (W.roof_epi _) s.symm k.symm
  have sq := Arr.outOf_comp (W.roof_epi _) s.symm k.le
  have ho : W.η.ob B = W.η.ob A := by simpa [W.η.tgt_arr] using congrArg Arr.tgt e.symm
  apply W.compare_ob ⟨by rw [Arr.src_outOf, W.roof_tgt], by rw [Arr.tgt_outOf, W.roof_tgt]⟩ i _ (fun _ => sq)
  apply (W.η.epi_arrT (W.roof_epi A)).cancel (by rw [W.η.tgt_arr, W.η.src_arr, Arr.src_outOf, W.roof_tgt]) (by rw [W.η.tgt_arr, Ob.src_id, W.roof_tgt])
  focus (rewrite [← W.η.arr_compT, sq, Arr.id_comp, e]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem proj_eq_roof (e : W.η.arr ((W.roof A).src.proj (W.roof A).ker) =
    W.η.arr (W.roof A)) :
    (W.roof A).src.proj (W.roof A).ker = W.roof A := by
  have eq := Ob.ker_proj (W.roof A).ker_le_full
  have iso := Arr.iso_outOf (Ob.epi_proj _ _) (W.roof_epi A) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) eq
  have sq := Arr.outOf_comp (W.roof_epi A) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) eq.ge
  let B := (W.roof A).src.quot (W.roof A).ker
  have on : (Arr.On (((W.roof A).src.proj (W.roof A).ker).outOf (W.roof A)) (A) (B)) := by
    unfold B; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  rw [W.compare on iso, Arr.id_comp (by simp [Ob.tgt_proj])] at sq
  · exact sq.symm
  · apply (W.η.epi_arrT (W.roof_epi A)).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    focus (rewrite [← W.η.arr_compT, sq, Arr.id_comp, e]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · intro n
    have nb := (W.bundle_iso on iso).not.mp n
    focus (rewrite [sq, show B = (W.roof A).src.quot (W.roof A).ker from rfl,
      W.roof_quot (W.roof A).ker_le_full nb, W.roof_id (W.roof_src A), Arr.comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

namespace Tor
variable {W}

omit [W.Strict] in
theorem eta_arr_zero (h : W.Tor A) (t : f.tgt = A) :
    W.η.arr f = (W.η.ob f.src).zero 0 := by
  rw [← h.eta]
  focus (rewrite [Arr.eq_zero_iff_im]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  have := (W.η.arr f).im_le_full
  rwa [W.η.tgt_arr, t, h.eta, Ob.full_zero, le_bot_iff] at this

theorem proj_roof (h : W.Tor A) :
    (W.roof A).src.proj (W.roof A).ker = W.roof A := by
  have i := Arr.iso_outOf (Ob.epi_proj _ _) (W.roof_epi A)
    (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (Ob.ker_proj (W.roof A).ker_le_full)
  have b : W.Tor ((W.roof A).src.quot (W.roof A).ker) :=
    h.of_epi (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) i.epi
  apply W.proj_eq_roof
  rw [b.eta_arr_zero (Ob.tgt_proj ..), h.eta_arr_zero (W.roof_tgt A), Ob.src_proj]

theorem quot_roof (h : W.Tor A) :
    (W.roof A).src.quot (W.roof A).ker = A := by
  simpa using congrArg Arr.tgt h.proj_roof

end Tor

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Force --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Arr Ob

variable (W : Coh) [W.Strict] {A B : W.C.Ob} {p : W.C.Arr} {U : W.C.Cut}

 
theorem force_proj (hp : (Arr.On (p) (A) (B))) (e : p.Epi) (k : p.ker = U)
    (g : W.η.arr p = (W.η.ob A).proj (W.η.cut U))
    (r : ¬ W.Bundle B → W.roof B = (Arr.comp (p) (W.roof A))) :
    p = A.proj U := by
  have u : U ≤ A.full := by rw [← k]; exact hp.src ▸ p.ker_le_full
  have k' : (A.proj U).ker = p.ker := (ker_proj u).trans k.symm
  have q : (Arr.On ((A.proj U).outOf p) (B) (A.quot U)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  have iso := iso_outOf (Ob.epi_proj A U) e (by rw [Ob.src_proj, hp.src]) k'
  have sq := outOf_comp e (by rw [Ob.src_proj, hp.src]) k'.ge
  rw [W.compare q iso, id_comp hp.tgt] at sq
  · exact sq
  · apply (W.η.epi_arrT e).cancel (by rw [W.η.tgt_arr, W.η.src_arr, Arr.src_outOf, hp.tgt]) (by rw [W.η.tgt_arr, Ob.src_id, hp.tgt])
    focus (rewrite [← W.η.arr_compT, sq, W.η.arr_projT, id_comp, g]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (rw [W.η.tgt_arr, hp.tgt]) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · intro h
    rw [r h, ← comp_assoc, sq, W.roof_quot u ((W.bundle_iso q iso).not.mp h)]

 
theorem force_proj_tor (hp : (Arr.On (p) (A) (B))) (e : p.Epi) (k : p.ker = U)
    (t : W.Tor B)
    (r : ¬ W.Bundle B → W.roof B = (Arr.comp (p) (W.roof A))) :
    p = A.proj U := by
  apply W.force_proj hp e k _ r
  rw [← k, W.η.cut_kerT, t.eta_arr_zero hp.tgt, hp.src, ker_zero, Ob.proj_full]

 
theorem compare_tgt (hp : (Arr.On (p) (A) (B))) (i : p.Iso)
    (e : W.η.arr p = (W.η.ob B).id)
    (sq : ¬ W.Bundle A → (Arr.comp (p) (W.roof A)) = W.roof B) :
    p = B.id := by
  have a : W.η.ob A = W.η.ob B := by
    simpa only [W.η.src_arr, hp.src, src_id] using congrArg Arr.src e
  have t := W.compare hp i (by rwa [a]) sq
  rw [← hp.tgt, t, tgt_id]

 
theorem force_incl (hp : (Arr.On (p) (A) (B))) (m : p.Mono) (k : p.im = U)
    (g : W.η.arr p = (W.η.ob B).incl (W.η.cut U))
    (r : ¬ W.Bundle A →
      (Arr.comp (p) (W.roof A)) = (Arr.comp (W.roof B) ((W.roof B).src.incl ((W.roof B).comap U)))) :
    p = B.incl U := by
  have u : U ≤ B.full := by rw [← k]; exact hp.tgt ▸ p.im_le_full
  have k' : p.im = (B.incl U).im := k.trans (im_incl u).symm
  have q : (Arr.On ((B.incl U).into p) (B.sub U) (A)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  have iso := iso_into (Ob.mono_incl B U) m (by rw [Ob.tgt_incl, hp.tgt]) k'.symm
  have sq := comp_into m (by rw [Ob.tgt_incl, hp.tgt]) k'.ge
  rw [W.compare_tgt q iso, comp_id hp.src] at sq
  · exact sq
  · apply (W.η.mono_arrT m).cancel (by rw [W.η.src_arr, W.η.tgt_arr, Arr.tgt_into]) (by rw [W.η.src_arr, Ob.tgt_id, hp.src])
    focus (rewrite [← W.η.arr_compT, sq, W.η.arr_inclT, comp_id, g]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (rw [W.η.src_arr, hp.src]) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · intro h
    apply m.cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    rw [← comp_assoc, sq, W.roof_sub u h, r ((W.bundle_iso q iso).not.mp h)]

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Forms --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet

variable {W : Coh} {A B C D : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}

theorem Comm.eta (h : W.Comm A B) : W.η.ob A = W.η.ob B := h.on.tgt

theorem Comm.r (h : W.Comm A B) : W.r A = W.r B := by rw [Coh.r,Coh.r,h.eta]

theorem formDist_comm (W : Coh) (A B) : W.formDist A B = W.formDist B A := add_comm _ _

variable [W.Strict]

theorem Below.comm (h : W.Below A B) : W.Comm A B := ⟨h.toIntegral.rational⟩

theorem Bundle.comm (a : W.Bundle A) : W.Comm A A := a.below.comm

@[simp] theorem comm_self : W.Comm A A ↔ W.Bundle A := ⟨fun h => h.left, Bundle.comm⟩

private theorem inv_id {S : Sheet} [S.Ab] (Z : S.Ob) : Z.id.inv = Z.id :=
  Z.iso_id.inv_eq_of_left rfl (Arr.comp_id rfl)

namespace Comm

variable (h : W.Comm A B)
include h

theorem symm : W.Comm B A := by
  have k := h.inv (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [inv_id, h.eta] at k
  exact ⟨k⟩

theorem trans (k : W.Comm B C) : W.Comm A C := by
  have r := k.toRational.comp h.toRational
  rw [Arr.id_comp h.on.tgt] at r
  exact ⟨r⟩

theorem gap_nonneg : 0 ≤ W.formGap A B := h.pole_nonneg

theorem gap_le_iff : W.formGap A B ≤ 0 ↔ W.Below A B :=
  h.pole_le_iff.trans ⟨Below.mk,Below.toIntegral⟩

theorem gap_zero_iff : W.formGap A B = 0 ↔ W.Below A B :=
  h.pole_zero_iff.trans ⟨Below.mk,Below.toIntegral⟩

theorem gap_triangle (k : W.Comm B C) :
    W.formGap A C ≤ W.formGap A B + W.formGap B C := by
  have le := k.pole_comp h.toRational
  rw [Arr.id_comp h.on.tgt, add_comm] at le
  exact le

theorem gap_symm :
    W.formGap B A = W.formGap A B + (W.d B - W.d A) := by
  rw [formGap, formGap, ← h.pole_inv (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), inv_id, h.eta]

theorem d_le_gap : W.d A - W.d B ≤ W.formGap A B := by
  linarith [h.gap_symm, h.symm.gap_nonneg]

theorem dist_nonneg : 0 ≤ W.formDist A B := add_nonneg h.gap_nonneg h.symm.gap_nonneg

theorem gap_le_dist : W.formGap A B ≤ W.formDist A B :=
  le_add_of_nonneg_right h.symm.gap_nonneg

theorem d_le_dist : |W.d A - W.d B| ≤ W.formDist A B := by
  have l := h.d_le_gap.trans h.gap_le_dist
  have r := h.symm.d_le_gap.trans h.symm.gap_le_dist
  rw [W.formDist_comm] at r
  exact abs_le.mpr ⟨by linarith, l⟩

theorem dist_triangle (k : W.Comm B C) :
    W.formDist A C ≤ W.formDist A B + W.formDist B C := by
  unfold formDist
  linarith [h.gap_triangle k, k.symm.gap_triangle h.symm]

end Comm

theorem Below.formGap (h : W.Below A B) : W.formGap A B = 0 := h.comm.gap_zero_iff.mpr h

theorem Below.formGap_symm (h : W.Below A B) : W.formGap B A = W.d B - W.d A := by
  rw [h.comm.gap_symm,h.formGap,zero_add]

theorem Below.formDist (h : W.Below A B) : W.formDist A B = W.d B - W.d A := by
  rw [Coh.formDist,h.formGap,h.formGap_symm,zero_add]

theorem Bundle.formGap_self (a : W.Bundle A) : W.formGap A A = 0 := a.below.formGap

theorem Bundle.formDist_self (a : W.Bundle A) : W.formDist A A = 0 := by
  rw [a.below.formDist,sub_self]

theorem Comm.eq_of_dist_le (h : W.Comm A B) (le : W.formDist A B ≤ 0) : A = B := by
  have k := h.gap_le_iff.mp (h.gap_le_dist.trans le)
  rw [W.formDist_comm] at le
  exact k.antisymm (h.symm.gap_le_iff.mp (h.symm.gap_le_dist.trans le))

theorem Comm.dist_zero_iff (h : W.Comm A B) : W.formDist A B = 0 ↔ A = B :=
  ⟨fun e => h.eq_of_dist_le e.le, by rintro rfl; exact h.left.formDist_self⟩

theorem Below.comm_left (h : W.Below A C) (k : W.Below B C) : W.Comm A B :=
  h.comm.trans k.comm.symm

theorem Below.comm_right (h : W.Below C A) (k : W.Below C B) : W.Comm A B :=
  h.comm.symm.trans k.comm

 

namespace Comm

variable (h : W.Comm A B)
include h

private theorem glb :
    let M := W.domain A B (W.η.ob A).id
    W.Below M A ∧ W.Below M B ∧ (∀ D, W.Below D A → W.Below D B → W.Below D M) := by
  have b := h.toRational.below
  refine ⟨b, ⟨?_⟩, fun D d e => (h.integral_iff d).mp ?_⟩
  · rw [b.eta]
    exact h.toRational.integral
  · rw [← d.eta]
    exact e.toIntegral

private theorem lub :
    let M := W.codomain A B (W.η.ob A).id
    W.Below A M ∧ W.Below B M ∧ (∀ D, W.Below A D → W.Below B D → W.Below M D) :=
  ⟨⟨h.integral_codomain⟩, h.below_codomain, fun _ d e =>
    (h.integral_codomain_iff e).mp d.toIntegral⟩

private theorem meet_spec :
    W.Below (W.meet A B) A ∧ W.Below (W.meet A B) B ∧
      (∀ D, W.Below D A → W.Below D B → W.Below D (W.meet A B)) :=
  Classical.epsilon_spec (p := fun M =>
    W.Below M A ∧ W.Below M B ∧ (∀ D, W.Below D A → W.Below D B → W.Below D M)) ⟨_,h.glb⟩

private theorem join_spec :
    W.Below A (W.join A B) ∧ W.Below B (W.join A B) ∧
      (∀ D, W.Below A D → W.Below B D → W.Below (W.join A B) D) :=
  Classical.epsilon_spec (p := fun M =>
    W.Below A M ∧ W.Below B M ∧ (∀ D, W.Below A D → W.Below B D → W.Below M D)) ⟨_,h.lub⟩

theorem meet_left : W.Below (W.meet A B) A := h.meet_spec.1

theorem meet_right : W.Below (W.meet A B) B := h.meet_spec.2.1

theorem join_left : W.Below A (W.join A B) := h.join_spec.1

theorem join_right : W.Below B (W.join A B) := h.join_spec.2.1

end Comm

theorem Below.meet (h : W.Below C A) (k : W.Below C B) : W.Below C (W.meet A B) :=
  (h.comm_right k).meet_spec.2.2 _ h k

theorem Below.join (h : W.Below A C) (k : W.Below B C) : W.Below (W.join A B) C :=
  (h.comm_left k).join_spec.2.2 _ h k

namespace Comm

variable (h : W.Comm A B)
include h

theorem below_meet : W.Below C (W.meet A B) ↔ W.Below C A ∧ W.Below C B :=
  ⟨fun x => ⟨x.trans h.meet_left, x.trans h.meet_right⟩, fun x => x.1.meet x.2⟩

theorem join_below : W.Below (W.join A B) C ↔ W.Below A C ∧ W.Below B C :=
  ⟨fun x => ⟨h.join_left.trans x, h.join_right.trans x⟩, fun x => x.1.join x.2⟩

theorem meet_comm : W.meet A B = W.meet B A :=
  (h.meet_right.meet h.meet_left).antisymm (h.symm.meet_right.meet h.symm.meet_left)

theorem join_comm : W.join A B = W.join B A :=
  (h.symm.join_right.join h.symm.join_left).antisymm (h.join_right.join h.join_left)

theorem domain_eq : W.domain A B (W.η.ob A).id = W.meet A B :=
  (h.glb.1.meet h.glb.2.1).antisymm (h.glb.2.2 _ h.meet_left h.meet_right)

theorem codomain_eq : W.codomain A B (W.η.ob A).id = W.join A B :=
  (h.lub.2.2 _ h.join_left h.join_right).antisymm (h.lub.1.join h.lub.2.1)

theorem gap_meet : W.formGap A B = W.d A - W.d (W.meet A B) := by
  rw [formGap,h.pole_eq,h.domain_eq]

theorem gap_join : W.formGap A B = W.d (W.join A B) - W.d B := by
  rw [formGap, ← h.codomain_eq, h.d_codomain, add_sub_cancel_left]

theorem d_meet : W.d (W.meet A B) = W.d A - W.formGap A B := by
  rw [h.gap_meet, sub_sub_cancel]

theorem d_join : W.d (W.join A B) = W.d B + W.formGap A B := by
  rw [h.gap_join, add_sub_cancel]

theorem valuation : W.d (W.join A B) + W.d (W.meet A B) = W.d A + W.d B := by
  rw [h.d_join, h.d_meet]; ring

theorem dist_eq : W.formDist A B = W.d (W.join A B) - W.d (W.meet A B) := by
  rw [formDist,h.gap_join,h.symm.gap_meet,← h.meet_comm]; ring

theorem integral_meet :
    W.Integral C (W.meet A B) f ↔ W.Integral C A f ∧ W.Integral C B f := by
  refine ⟨fun i => ⟨i.grow h.meet_left,i.grow h.meet_right⟩,fun ⟨i,j⟩ => ?_⟩
  rw [← h.domain_eq, ← h.integral_comp_iff i, Arr.id_comp i.on.tgt]
  exact j

theorem integral_join :
    W.Integral (W.join A B) C f ↔ W.Integral A C f ∧ W.Integral B C f := by
  refine ⟨fun i => ⟨i.shrink h.join_left,i.shrink h.join_right⟩,fun ⟨i,j⟩ => ?_⟩
  rw [← h.codomain_eq, ← h.integral_postcomp_iff j, Arr.comp_id i.on.src]
  exact i

theorem epi_join :
    ((W.incl A (W.join A B)).copair (W.incl B (W.join A B))).Epi := by
  rw [← h.codomain_eq]
  exact h.epi_lift_copair

theorem im_meet :
    ((W.incl (W.meet A B) A).pair (W.incl (W.meet A B) B)).im =
      W.sat ((HasPlus.plus (A) (B))) (W.η.ob A).id.graph := by
  rw [h.sat_graph, h.domain_eq, incl, incl, h.meet_left.eta]

theorem saturated_meet :
    W.Saturated ((HasPlus.plus (A) (B))) ((W.incl (W.meet A B) A).pair (W.incl (W.meet A B) B)).im := by
  rw [h.im_meet]
  exact h.graph.saturated

theorem meet_mono (x : W.Below A C) (y : W.Below B D) :
    W.Below (W.meet A B) (W.meet C D) :=
  (h.meet_left.trans x).meet (h.meet_right.trans y)

theorem join_mono (x : W.Below A C) (y : W.Below B D) :
    W.Below (W.join A B) (W.join C D) :=
  have k := x.comm.symm.trans (h.trans y.comm)
  (x.trans k.join_left).join (y.trans k.join_right)

end Comm

 

namespace Below

variable (h : W.Below A C) (k : W.Below B C)
include h k

theorem meet_below : W.Below (W.meet A B) C :=
  (h.comm_left k).meet_left.trans h

theorem im_meet :
    (W.incl (W.meet A B) C).im = (W.incl A C).im ⊓ (W.incl B C).im := by
  have m := h.comm_left k
  refine le_antisymm (le_inf (m.meet_left.im_mono h) (m.meet_right.im_mono k)) ?_
  have i := h.fullCut.inf k.fullCut
  rw [← i.im_incl, ← i.below.below_iff (h.meet_below k), m.below_meet,
    i.below.below_iff h, i.below.below_iff k, i.im_incl]
  exact ⟨inf_le_left,inf_le_right⟩

theorem im_join :
    (W.incl (W.join A B) C).im = (W.incl A C).im ⊔ (W.incl B C).im := by
  have m := h.comm_left k
  have j := h.join k
  focus (rewrite [← m.epi_join.im_comp (show _ = (W.incl (W.join A B) C).src by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))),
    Arr.comp_copair, j.incl_incl m.join_left, j.incl_incl m.join_right, Arr.im_copair]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem gap_im :
    W.charge.gap (W.incl A C).im (W.incl B C).im = W.formGap A B := by
  rw [Charge.gap, ← h.im_meet k, h.charge_im, (h.meet_below k).charge_im,
    (h.comm_left k).gap_meet]

theorem d1_im :
    W.charge.d1 (W.incl A C).im (W.incl B C).im = W.formDist A B := by
  rw [Charge.d1, h.gap_im k, k.gap_im h, Coh.formDist]

end Below

 
theorem Below.pole_between (h : W.Below A C) (k : W.Below B D) (i : W.Integral C D f) :
    W.pole A B f = W.charge.gap ((W.lift C D f).map (W.incl A C).im) (W.incl B D).im := by
  have b := k.comm.symm
  have j := i.shrink h
  have eq := b.pole_precomp j
  have meet : W.meet D B = B := b.meet_right.antisymm (k.meet k.left.below)
  rwa [Arr.id_comp j.on.tgt, b.domain_eq, meet, ← i.lift_incl h, Arr.im_comp] at eq

namespace FullCut
variable {U V : W.C.Cut} (h : W.FullCut A U) (k : W.FullCut A V)
include h k

theorem comm : W.Comm (A.sub U) (A.sub V) := h.below.comm_left k.below

theorem meet_sub : W.meet (A.sub U) (A.sub V) = A.sub (U ⊓ V) := by
  rw [← (h.below.meet_below k.below).im_inj (h.inf k).below, h.below.im_meet k.below,
    h.im_incl, k.im_incl, (h.inf k).im_incl]

theorem join_sub : W.join (A.sub U) (A.sub V) = A.sub (U ⊔ V) := by
  rw [← (h.below.join k.below).im_inj (h.sup k).below, h.below.im_join k.below,
    h.im_incl, k.im_incl, (h.sup k).im_incl]

theorem formGap : W.formGap (A.sub U) (A.sub V) = W.charge.gap U V := by
  rw [← h.below.gap_im k.below, h.im_incl, k.im_incl]

theorem formDist : W.formDist (A.sub U) (A.sub V) = W.charge.d1 U V := by
  rw [← h.below.d1_im k.below, h.im_incl, k.im_incl]

end FullCut

namespace Below

variable (h : W.Below A B)
include h

theorem meet_left : W.meet A B = A :=
  h.comm.meet_left.antisymm (h.left.below.meet h)

theorem meet_right : W.meet B A = A :=
  h.comm.meet_comm.symm.trans h.meet_left

theorem join_right : W.join A B = B :=
  (h.join h.right.below).antisymm h.comm.join_right

theorem join_left : W.join B A = B :=
  h.comm.join_comm.symm.trans h.join_right

end Below

theorem comm_iff_lower :
    W.Comm A B ↔ ∃ C, W.Below C A ∧ W.Below C B :=
  ⟨fun h => ⟨_, h.meet_left, h.meet_right⟩, fun ⟨_,h,k⟩ => h.comm_right k⟩

theorem comm_iff_upper :
    W.Comm A B ↔ ∃ C, W.Below A C ∧ W.Below B C :=
  ⟨fun h => ⟨_, h.join_left, h.join_right⟩, fun ⟨_,h,k⟩ => h.comm_left k⟩

 

namespace Rational

variable (r : W.Rational A B f)
include r

theorem change_left (h : W.Comm A C) : W.Rational C B f := by
  have k := r.comp h.symm.toRational
  rwa [Arr.comp_id (r.on.src.trans h.eta)] at k

theorem change_right (h : W.Comm B C) : W.Rational A C f := by
  have k := h.toRational.comp r
  rwa [Arr.id_comp r.on.tgt] at k

theorem change (h : W.Comm A C) (k : W.Comm B D) : W.Rational C D f :=
  (r.change_left h).change_right k

theorem pole_left (h : W.Comm A C) :
    W.pole C B f ≤ W.pole A B f + W.formGap C A := by
  have le := r.pole_comp h.symm.toRational
  rw [Arr.comp_id (r.on.src.trans h.eta)] at le
  exact le

theorem pole_right (h : W.Comm B C) :
    W.pole A C f ≤ W.pole A B f + W.formGap B C := by
  have le := h.pole_comp r
  rw [Arr.id_comp r.on.tgt, add_comm] at le
  exact le

theorem pole_change (h : W.Comm A C) (k : W.Comm B D) :
    W.pole C D f ≤ W.pole A B f + W.formGap C A + W.formGap B D :=
  ((r.change_left h).pole_right k).trans (add_le_add (r.pole_left h) le_rfl)

end Rational

namespace Comm

variable (h : W.Comm A B)
include h

theorem host_iff : W.Host A X ↔ W.Host B X :=
  h.meet_left.host_iff.symm.trans h.meet_right.host_iff

theorem reg_iff : W.Reg A X ↔ W.Reg B X :=
  h.meet_left.reg_iff.symm.trans h.meet_right.reg_iff

theorem visible_iff : W.Visible A X ↔ W.Visible B X :=
  h.meet_left.visible_iff.symm.trans h.meet_right.visible_iff

theorem rational_iff (k : W.Comm C D) : W.Rational A C f ↔ W.Rational B D f :=
  ⟨fun r => r.change h k, fun r => r.change h.symm k.symm⟩

variable (x : W.Reg A X)
include x

theorem deg_le_gap : W.deg A X - W.deg B X ≤ W.formGap A B := by
  rw [h.gap_meet]
  have y := h.meet_left.reg_iff.mpr x
  linarith [h.meet_left.deg_diff_le y, h.meet_right.deg_le y]

theorem deg_le_dist : |W.deg A X - W.deg B X| ≤ W.formDist A B := by
  have l := (h.deg_le_gap x).trans h.gap_le_dist
  have r := (h.symm.deg_le_gap (h.reg_iff.mp x)).trans h.symm.gap_le_dist
  rw [W.formDist_comm] at r
  exact abs_le.mpr ⟨by linarith,l⟩

end Comm
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C D E : Sheet} {F : C.Map D} {G : D.Map E} [F.PP] [G.PP]
  {X : C.Ob} {U V : C.Cut} {f : C.Arr}

namespace Preserves
variable {q : C.Charge} {r : D.Charge} {s : E.Charge}
  (p : F.Preserves q r)
include p

theorem obj (d : F.Dom X) : r.obj (F.ob X) = q.obj X := by
  rw [← r.full, ← F.cut_full d]
  exact p d le_rfl

theorem arr (d : F.Dom f.src) (e : F.Dom f.tgt) :
    r.arr (F.arr f) = q.arr f := by
  rw [← r.im, ← F.cut_im d e]
  exact p e f.im_le_full

theorem gap (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    r.gap (F.cut U) (F.cut V) = q.gap U V := by
  rw [Charge.gap, ← F.cut_inf d u v, p d u, p d (inf_le_left.trans u), Charge.gap]

theorem link (l : F.Link) (u : U ≤ l.src.full) : r (l.cut U) = q U := by
  rw [l.cut_eq u, r.map_mono_arr l.isIso.mono, p l.dom u]
  rw [l.iso_on.src]; exact F.cut_le_full l.dom u

theorem link_obj (l : F.Link) : r.obj l.tgt = q.obj l.src := by
  rw [← r.full, ← l.cut_full]
  exact p.link l le_rfl

theorem link_arr (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    r.arr (l.arr m f) = q.arr f := by
  rw [← r.im, ← l.cut_im m h]
  exact p.link m (h.tgt ▸ f.im_le_full)

theorem link_gap (l : F.Link) (u : U ≤ l.src.full) (V : C.Cut) :
    r.gap (l.cut U) (l.cut V) = q.gap U V := by
  rw [Charge.gap, ← l.cut_inf, p.link l u, p.link l (inf_le_left.trans u), Charge.gap]

omit p

theorem of_obj [C.Reg] [F.ClosedSub]
    (h : ∀ Y, F.Dom Y → r.obj (F.ob Y) = q.obj Y) :
    F.Preserves q r := by
  intro X U d u
  have e : F.Dom (X.incl U).tgt := by simpa
  have b : F.Dom (X.incl U).src := ClosedSub.sub_closed (X.mono_incl U) e
  rw [← Ob.im_incl u, F.cut_im b e, r.im,
    r.arr_mono (F.mono_arr (X.mono_incl U) b e), src_arr, h _ b,
    q.im, q.arr_mono (X.mono_incl U)]

theorem comp (g : G.Preserves r s) (h : F.Preserves q r) :
    (G.comp F).Preserves q s := fun _ _ d u =>
  (g d.2 (F.cut_le_full d.1 u)).trans (h d.1 u)

end Preserves

variable [C.Length] [D.Length]

instance (P : C.Ob → Prop) [AdditiveDomain P] :
    (inclusion P).LengthPreserving := ⟨fun _ _ => rfl⟩

theorem lengthPreserving_iff : F.LengthPreserving ↔
    F.Preserves (Length.charge C) (Length.charge D) :=
  ⟨fun h _ _ => h.len_cut, fun h => ⟨fun d u => h d u⟩⟩

theorem LengthPreserving.of_rk [C.Reg] [F.ClosedSub]
    (h : ∀ Y, F.Dom Y → (F.ob Y).rk = Y.rk) : F.LengthPreserving :=
  lengthPreserving_iff.mpr (.of_obj h)

variable (F) [F.LengthPreserving]

theorem preserves_length : F.Preserves (Length.charge C) (Length.charge D) :=
  lengthPreserving_iff.mp inferInstance

theorem len_cut (d : F.Dom X) (u : U ≤ X.full) : len (F.cut U) = len U :=
  F.preserves_length d u

theorem rk_ob (d : F.Dom X) : (F.ob X).rk = X.rk :=
  F.preserves_length.obj d

theorem len_arr (d : F.Dom f.src) (e : F.Dom f.tgt) :
    len (F.arr f) = len f :=
  F.preserves_length.arr d e

theorem gap_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    gap (F.cut U) (F.cut V) = gap U V :=
  F.preserves_length.gap d u v

theorem dist_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    dist (F.cut U) (F.cut V) = dist U V := by
  rw [Cut.dist_eq, d1_eq, F.gap_cut d u v, F.gap_cut d v u, Cut.dist_eq, d1_eq]

theorem lipschitzOn_cut (d : F.Dom X) :
    LipschitzOnWith 1 F.cut (Set.Iic X.full) :=
  .of_dist_le_mul fun _ u _ v => by rw [F.dist_cut d u v]; simp

theorem reflects_of_length [C.Ranked] : F.Reflects where
  le_of d _ _ u v h := le_of_gap (by rw [← F.gap_cut d u v, gap_of_le h])

instance [E.Length] [G.LengthPreserving] : (G.comp F).LengthPreserving :=
  lengthPreserving_iff.mpr (G.preserves_length.comp F.preserves_length)

namespace Link
variable {F}

theorem len_cut (l : F.Link) (u : U ≤ l.src.full) : len (l.cut U) = len U :=
  F.preserves_length.link l u

theorem rk_tgt (l : F.Link) : l.tgt.rk = l.src.rk :=
  F.preserves_length.link_obj l

theorem len_arr (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    len (l.arr m f) = len f :=
  F.preserves_length.link_arr l m h

theorem gap_cut (l : F.Link) (u : U ≤ l.src.full) (V : C.Cut) :
    gap (l.cut U) (l.cut V) = gap U V :=
  F.preserves_length.link_gap l u V

theorem dist_cut (l : F.Link) (u : U ≤ l.src.full) (v : V ≤ l.src.full) :
    dist (l.cut U) (l.cut V) = dist U V := by
  rw [Cut.dist_eq, d1_eq, l.gap_cut u V, l.gap_cut v U, Cut.dist_eq, d1_eq]

theorem gap_cut_le (l : F.Link) (U V : C.Cut) : gap (l.cut U) (l.cut V) ≤ gap U V := by
  rw [← l.cut_inf_src U, ← l.cut_inf_src V, l.gap_cut inf_le_right]
  exact gap_inf_right_le ..

theorem lipschitz_cut (l : F.Link) : LipschitzWith 1 l.cut :=
  .of_dist_le_mul fun u v => by
    rw [NNReal.coe_one, one_mul]
    exact add_le_add (l.gap_cut_le u v) (l.gap_cut_le v u)

end Link
end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr
variable {C D E : Sheet} (F : C.Map D)
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

section
variable [F.PP] [F.Reflects]

theorem cut_le_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut U ≤ F.cut V ↔ U ≤ V :=
  ⟨Reflects.le_of d u v, fun h => F.cut_mono h⟩

theorem cut_inj (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut U = F.cut V ↔ U = V :=
  ⟨fun h => le_antisymm ((F.cut_le_cut d u v).mp h.le)
    ((F.cut_le_cut d v u).mp h.ge), congrArg F.cut⟩

theorem mono_arr_iff (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Mono ↔ f.Mono := by
  unfold Mono
  focus (rewrite [← cut_ker, ← F.cut_inj d f.ker_le_full bot_le, cut_bot]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem epi_arr_iff (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Epi ↔ f.Epi := by
  unfold Epi
  focus (rewrite [← cut_im, tgt_arr, ← F.cut_inj e f.im_le_full le_rfl, cut_full]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem iso_arr_iff (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Iso ↔ f.Iso :=
  and_congr (F.mono_arr_iff d e) (F.epi_arr_iff d e)

theorem exact_arr_iff (m : f.tgt = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    Exact (F.arr f) (F.arr g) ↔ Exact f g := by
  refine ⟨fun h => ⟨m, ?_⟩, fun h => F.exact_arr h d e k⟩
  have : F.Dom g.src := m ▸ e
  focus (rewrite [← F.cut_inj e, cut_im, cut_ker, h.eq]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem shortExact_arr_iff (m : f.tgt = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    ShortExact (F.arr f) (F.arr g) ↔ ShortExact f g :=
  ⟨fun h => ⟨(F.exact_arr_iff m d e k).mp h.toExact, (F.mono_arr_iff d e).mp h.mono,
    (F.epi_arr_iff (m ▸ e) k).mp h.epi⟩,
  fun h => F.shortExact_arr h d e k⟩

namespace Link
variable {F}

theorem cut_le_cut (l : F.Link) (u : U ≤ l.src.full) :
    l.cut U ≤ l.cut V ↔ U ≤ V := by
  focus (rewrite [l.cut_eq u, cut, Mono.map_le_map_iff, F.cut_le_cut l.dom]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cut_inj (l : F.Link) (u : U ≤ l.src.full) (v : V ≤ l.src.full) :
    l.cut U = l.cut V ↔ U = V :=
  ⟨fun h => le_antisymm ((l.cut_le_cut u).mp h.le) ((l.cut_le_cut v).mp h.ge),
    congrArg l.cut⟩

theorem mono_arr_iff (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    (l.arr m f).Mono ↔ f.Mono := by
  unfold Mono
  focus (rewrite [← cut_ker, ← l.cut_bot, cut_inj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem epi_arr_iff (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    (l.arr m f).Epi ↔ f.Epi := by
  unfold Epi
  focus (rewrite [← cut_im, tgt_arr, ← m.cut_full_of h.tgt, cut_inj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem iso_arr_iff (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    (l.arr m f).Iso ↔ f.Iso :=
  and_congr (mono_arr_iff l m h) (epi_arr_iff l m h)

theorem exact_arr_iff (l m n : F.Link) (hf : (Arr.On (f) (l.src) (m.src))) (hg : (Arr.On (g) (m.src) (n.src))) :
    Exact (l.arr m f) (m.arr n g) ↔ Exact f g := by
  refine ⟨fun h => ⟨by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), ?_⟩, exact_arr l m n hf hg⟩
  focus (rewrite [← m.cut_inj, cut_im l, cut_ker _ n, h.eq]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem shortExact_arr_iff (l m n : F.Link)
    (hf : (Arr.On (f) (l.src) (m.src))) (hg : (Arr.On (g) (m.src) (n.src))) :
    ShortExact (l.arr m f) (m.arr n g) ↔ ShortExact f g :=
  ⟨fun h => ⟨(exact_arr_iff l m n hf hg).mp h.toExact, (mono_arr_iff l m hf).mp h.mono,
    (epi_arr_iff m n hg).mp h.epi⟩,
    shortExact_arr l m n hf hg⟩

theorem isGraph_cut_iff (l m : F.Link) (u : U ≤ ((HasPlus.plus (l.src) (m.src))).full) :
    l.tgt.IsGraph m.tgt (((HasPlus.plus (l) (m))).cut U) ↔ l.src.IsGraph m.src U := by
  constructor
  · intro h
    refine ⟨u, ?_, ?_⟩
    · focus (rewrite [← l.cut_inj, cut_map ((HasPlus.plus (l) (m))), arr_fst, h.total, cut_full]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (rw [← Ob.tgt_fst l.src m.src]; exact Arr.map_le_full ..) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    · focus (rewrite [← m.cut_inj, cut_comap _ ((HasPlus.plus (l) (m))), arr_inr, h.single, cut_bot]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (rw [← Ob.src_inr l.src m.src]; exact Arr.comap_le_full ..) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · intro h
    obtain ⟨f, t, rfl⟩ := h.exists_arr
    focus (rewrite [cut_graph]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    exact (arr_on ..).isGraph

end Link

instance (priority := 100) : F.Faithful where
  inj {f g} p d e h := by
    have gs : g.src = f.src := p.src.symm
    have gt : g.tgt = f.tgt := p.tgt.symm
    clear p
    focus (rewrite [← graph_inj, ← ((HasPlus.plus (F.link f.src) (F.link f.tgt))).cut_inj, Link.cut_graph,
      Link.cut_graph, link_arr, link_arr, h]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simpa [hp_ob_eq, F.src_link d, F.src_link e, gs, gt] using g.graph_le_full) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

theorem arr_inj [F.Faithful] (p : f.Par g) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr f = F.arr g ↔ f = g :=
  ⟨Faithful.inj p d e, congrArg F.arr⟩

theorem Link.arr_inj {F : C.Map D} [F.Faithful] (l m : F.Link)
    (hf : (Arr.On (f) (l.src) (m.src))) (hg : (Arr.On (g) (l.src) (m.src))) :
    l.arr m f = l.arr m g ↔ f = g := by
  refine ⟨fun h => ?_, congrArg _⟩
  apply (F.arr_inj (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).mp
  apply m.isIso.mono.cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [← arr_iso l, ← arr_iso l, h]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

section
variable [F.PP] [F.CutSurj]

theorem cut_surj (d : F.Dom X) {W : D.Cut} (w : W ≤ (F.ob X).full) :
    ∃ U, U ≤ X.full ∧ F.cut U = W := CutSurj.cut_surj X d W w

namespace Link
variable {F}

theorem cut_surj (l : F.Link) {W : D.Cut} (w : W ≤ l.tgt.full) :
    ∃ U, U ≤ l.src.full ∧ l.cut U = W := by
  obtain ⟨U, u, h⟩ := F.cut_surj l.dom (W := l.iso.comap W) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  exact ⟨U, u, by focus (rewrite [cut_eq, h, Epi.map_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))⟩

private theorem arr_surj_aux [F.Reflects] (l m : F.Link) {g : D.Arr}
    (t : (Arr.On (g) (l.tgt) (m.tgt))) :
    ∃ f, ((Arr.On (f) (l.src) (m.src))) ∧ l.arr m f = g := by
  obtain ⟨U, u, h⟩ := ((HasPlus.plus (l) (m))).cut_surj (W := g.graph) (by rw [Link.tgt_plus, ← t.1, ← t.2]; exact g.graph_le_full)
  have k := t.isGraph
  focus (rewrite [← h, isGraph_cut_iff] at k; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  obtain ⟨f, s, rfl⟩ := k.exists_arr
  exact ⟨f, s, by focus (rewrite [← graph_inj, ← cut_graph, h]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))⟩

end Link

instance (priority := 100) [F.Reflects] : F.Full where
  surj X Y d e g t := by
    obtain ⟨f, s, h⟩ := (F.link X).arr_surj_aux (F.link Y) (g := g) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    focus (rewrite [src_link, src_link] at s; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    focus (rewrite [link_arr] at h; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    exact ⟨f, s, h⟩

end

theorem arr_surj [F.Full] (d : F.Dom X) (e : F.Dom Y)
    {g : D.Arr} (t : (Arr.On (g) (F.ob X) (F.ob Y))) :
    ∃ f, ((Arr.On (f) (X) (Y))) ∧ F.arr f = g := Full.surj X Y d e g t

namespace Link
variable {F}

theorem arr_surj [F.Full] (l m : F.Link) {g : D.Arr} (t : (Arr.On (g) (l.tgt) (m.tgt))) :
    ∃ f, ((Arr.On (f) (l.src) (m.src))) ∧ l.arr m f = g := by
  obtain ⟨f, s, h⟩ := F.arr_surj l.dom m.dom (g := (Arr.comp ((Arr.comp (m.iso.inv) (g))) (l.iso))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  refine ⟨f, s, arr_eq _ _ s.src t.src ?_⟩
  focus (rewrite [h, ← comp_assoc, ← comp_assoc m.iso, m.isIso.comp_inv, id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Link

 

section
variable (X Y : C.Ob) (a : C.Arr → D.Arr) (g : D.Arr)

open Classical in
private def pickArr : C.Arr :=
  if h : ∃ f, ((Arr.On (f) (X) (Y))) ∧ a f = g then h.choose else X.zero Y

private theorem pickArr_on : (Arr.On (pickArr X Y a g) (X) (Y)) := by
  unfold pickArr
  split
  · rename_i h; exact h.choose_spec.1
  · (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

private theorem pickArr_spec (h : ∃ f, ((Arr.On (f) (X) (Y))) ∧ a f = g) :
    a (pickArr X Y a g) = g := by rw [pickArr, dite_eq_left h]; exact h.choose_spec.2

variable (c : C.Cut → D.Cut) (W : D.Cut)

open Classical in
private def pickCut : C.Cut :=
  if h : ∃ U, U ≤ X.full ∧ c U = W then h.choose else ⊥

private theorem pickCut_le : pickCut X c W ≤ X.full := by
  unfold pickCut
  split
  · rename_i h; exact h.choose_spec.1
  · exact bot_le

private theorem pickCut_spec (h : ∃ U, U ≤ X.full ∧ c U = W) :
    c (pickCut X c W) = W := by rw [pickCut, dite_eq_left h]; exact h.choose_spec.2
end

 
def liftArr (X Y : C.Ob) : D.Arr → C.Arr := pickArr X Y F.arr
@[simp] theorem src_liftArr (X Y g) : (F.liftArr X Y g).src = X := (pickArr_on ..).src
@[simp] theorem tgt_liftArr (X Y g) : (F.liftArr X Y g).tgt = Y := (pickArr_on ..).tgt

theorem arr_liftArr_of_exists {g} (h : ∃ f, ((Arr.On (f) (X) (Y))) ∧ F.arr f = g) :
    F.arr (F.liftArr X Y g) = g := pickArr_spec _ _ _ _ h

theorem arr_liftArr [F.Full] (d : F.Dom X) (e : F.Dom Y) {g}
    (t : (Arr.On (g) (F.ob X) (F.ob Y))) : F.arr (F.liftArr X Y g) = g :=
  F.arr_liftArr_of_exists (F.arr_surj d e t)

theorem liftArr_arr [F.Faithful] (d : F.Dom X) (e : F.Dom Y) (s : (Arr.On (f) (X) (Y))) :
    F.liftArr X Y (F.arr f) = f :=
  (F.arr_inj (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).mp (F.arr_liftArr_of_exists ⟨f, s, rfl⟩)

section
variable [F.PP]

 
def liftCut (X : C.Ob) : D.Cut → C.Cut := pickCut X F.cut
theorem liftCut_le_full (X W) : F.liftCut X W ≤ X.full := pickCut_le ..

theorem cut_liftCut_of_exists {W} (h : ∃ U, U ≤ X.full ∧ F.cut U = W) :
    F.cut (F.liftCut X W) = W := pickCut_spec _ _ _ h

theorem cut_liftCut [F.CutSurj] (d : F.Dom X) {W} (w : W ≤ (F.ob X).full) :
    F.cut (F.liftCut X W) = W := F.cut_liftCut_of_exists (F.cut_surj d w)

theorem liftCut_cut [F.Reflects] (d : F.Dom X) (u : U ≤ X.full) :
    F.liftCut X (F.cut U) = U :=
  (F.cut_inj d (F.liftCut_le_full ..) u).mp (F.cut_liftCut_of_exists ⟨U, u, rfl⟩)
end

namespace Link
variable {F}

def liftArr (l m : F.Link) : D.Arr → C.Arr :=
  pickArr l.src m.src (l.arr m)
@[simp] theorem src_liftArr (l m : F.Link) (g) :
    (l.liftArr m g).src = l.src := (pickArr_on ..).src
@[simp] theorem tgt_liftArr (l m : F.Link) (g) :
    (l.liftArr m g).tgt = m.src := (pickArr_on ..).tgt

theorem arr_liftArr_of_exists (l m : F.Link) {g}
    (h : ∃ f, ((Arr.On (f) (l.src) (m.src))) ∧ l.arr m f = g) :
    l.arr m (l.liftArr m g) = g := pickArr_spec _ _ _ _ h

theorem arr_liftArr [F.Full] (l m : F.Link) {g} (t : (Arr.On (g) (l.tgt) (m.tgt))) :
    l.arr m (l.liftArr m g) = g := l.arr_liftArr_of_exists m (l.arr_surj m t)

theorem liftArr_arr [F.Faithful] (l m : F.Link) (s : (Arr.On (f) (l.src) (m.src))) :
    l.liftArr m (l.arr m f) = f :=
  (l.arr_inj m (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) s).mp (l.arr_liftArr_of_exists m ⟨f, s, rfl⟩)

variable [F.PP]

def liftCut (l : F.Link) : D.Cut → C.Cut := pickCut l.src l.cut
theorem liftCut_le_full (l : F.Link) (W) : l.liftCut W ≤ l.src.full := pickCut_le ..

theorem cut_liftCut_of_exists (l : F.Link) {W} (h : ∃ U, U ≤ l.src.full ∧ l.cut U = W) :
    l.cut (l.liftCut W) = W := pickCut_spec _ _ _ h

theorem cut_liftCut [F.CutSurj] (l : F.Link) {W} (w : W ≤ l.tgt.full) :
    l.cut (l.liftCut W) = W := l.cut_liftCut_of_exists (l.cut_surj w)

theorem liftCut_cut [F.Reflects] (l : F.Link) (u : U ≤ l.src.full) :
    l.liftCut (l.cut U) = U :=
  (l.cut_inj (l.liftCut_le_full ..) u).mp (l.cut_liftCut_of_exists ⟨U, u, rfl⟩)
end Link

 
def liftLink (Z : D.Ob) : F.Link := Classical.epsilon fun l => l.tgt = Z

theorem tgt_liftLink_of_exists {Z : D.Ob} (h : ∃ l : F.Link, l.tgt = Z) :
    (F.liftLink Z).tgt = Z := Classical.epsilon_spec h

@[simp] theorem tgt_liftLink [F.EssSurj] (Z : D.Ob) : (F.liftLink Z).tgt = Z :=
  F.tgt_liftLink_of_exists (EssSurj.ess_surj Z)

 

instance (P : C.Ob → Prop) [AdditiveDomain P] : (inclusion P).Embeds where
  le_of _ _ _ _ _ h := h
  cut_surj _ _ V v := ⟨V, v, rfl⟩

instance : C.idMap.IsEquiv where
  ess_surj X := ⟨C.idMap.link X, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))⟩

variable (G : D.Map E)

instance [F.Faithful] [G.Faithful] : (G.comp F).Faithful where
  inj p d e h :=
    (F.arr_inj p d.1 e.1).mp
      ((G.arr_inj (F.arr_par p) (by rw [src_arr]; exact d.2)
        (by rw [tgt_arr]; exact e.2)).mp h)

instance [F.Full] [G.Full] : (G.comp F).Full where
  surj X Y d e g t := by
    obtain ⟨a, ta, rfl⟩ := G.arr_surj d.2 e.2 t
    obtain ⟨f, tf, rfl⟩ := F.arr_surj d.1 e.1 ta
    exact ⟨f, tf, rfl⟩

instance [F.EssSurj] [G.EssSurj] : (G.comp F).EssSurj where
  ess_surj Z := by
    obtain ⟨m, rfl⟩ := EssSurj.ess_surj (F := G) Z
    obtain ⟨l, h⟩ := EssSurj.ess_surj (F := F) m.src
    have d : G.Dom (F.ob l.src) := by
      simpa [l.src_iso] using (G.dom_iso_iff l.isIso).mpr (by simpa [l.tgt_iso, h] using m.dom)
    exact ⟨⟨l.src, m.tgt, ⟨l.dom, d⟩, (Arr.comp (m.iso) (G.arr l.iso)), ⟨by simp [G.src_arr, l.src_iso], by simp [m.tgt_iso]⟩, m.isIso.comp (G.iso_arr l.isIso (by simpa [l.src_iso] using d)) (by simp [G.tgt_arr, l.tgt_iso, h, m.src_iso])⟩, rfl⟩

variable [F.PP] [G.PP]

instance [F.Reflects] [G.Reflects] : (G.comp F).Reflects where
  le_of d _ _ _ _ h := by
    focus (rewrite [comp_cut, comp_cut, G.cut_le_cut d.2, F.cut_le_cut d.1] at h; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

instance [F.CutSurj] [G.CutSurj] : (G.comp F).CutSurj where
  cut_surj X d W w := by
    obtain ⟨V, v, rfl⟩ := G.cut_surj d.2 w
    obtain ⟨U, u, rfl⟩ := F.cut_surj d.1 v
    exact ⟨U, u, rfl⟩

instance [F.Embeds] [G.Embeds] : (G.comp F).Embeds where
instance [F.IsEquiv] [G.IsEquiv] : (G.comp F).IsEquiv where

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem arr_injT [F.Faithful] (p : f.Par g) : F.arr f = F.arr g ↔ f = g :=
  F.arr_inj p (F.dom_all _) (F.dom_all _)

theorem arr_surjT [F.Full] {g : D.Arr} (t : (Arr.On (g) (F.ob X) (F.ob Y))) :
    ∃ f, ((Arr.On (f) (X) (Y))) ∧ F.arr f = g :=
  F.arr_surj (F.dom_all _) (F.dom_all _) t

theorem arr_liftArrT [F.Full] {g} (t : (Arr.On (g) (F.ob X) (F.ob Y))) : F.arr (F.liftArr X Y g) = g :=
  F.arr_liftArr (F.dom_all _) (F.dom_all _) t

theorem liftArr_arrT [F.Faithful] (s : (Arr.On (f) (X) (Y))) : F.liftArr X Y (F.arr f) = f :=
  F.liftArr_arr (F.dom_all _) (F.dom_all _) s

variable [F.PP]

theorem cut_liftCutT [F.CutSurj] {W} (w : W ≤ (F.ob X).full) : F.cut (F.liftCut X W) = W :=
  F.cut_liftCut (F.dom_all _) w

theorem liftCut_cutT [F.Reflects] (u : U ≤ X.full) : F.liftCut X (F.cut U) = U :=
  F.liftCut_cut (F.dom_all _) u

section
variable [F.CutSurj]

theorem cut_surjT {W : D.Cut} (w : W ≤ (F.ob X).full) : ∃ U, U ≤ X.full ∧ F.cut U = W :=
  F.cut_surj (F.dom_all _) w

end

variable [F.Reflects]

theorem cut_le_cutT (u : U ≤ X.full) (v : V ≤ X.full) : F.cut U ≤ F.cut V ↔ U ≤ V :=
  F.cut_le_cut (F.dom_all _) u v

theorem cut_injT (u : U ≤ X.full) (v : V ≤ X.full) : F.cut U = F.cut V ↔ U = V :=
  F.cut_inj (F.dom_all _) u v

theorem mono_arr_iffT (f : C.Arr) : (F.arr f).Mono ↔ f.Mono :=
  F.mono_arr_iff (F.dom_all _) (F.dom_all _)

theorem epi_arr_iffT (f : C.Arr) : (F.arr f).Epi ↔ f.Epi :=
  F.epi_arr_iff (F.dom_all _) (F.dom_all _)

theorem iso_arr_iffT (f : C.Arr) : (F.arr f).Iso ↔ f.Iso :=
  F.iso_arr_iff (F.dom_all _) (F.dom_all _)

theorem exact_arr_iffT (m : f.tgt = g.src) : Exact (F.arr f) (F.arr g) ↔ Exact f g :=
  F.exact_arr_iff m (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem shortExact_arr_iffT (m : f.tgt = g.src) : ShortExact (F.arr f) (F.arr g) ↔ ShortExact f g :=
  F.shortExact_arr_iff m (F.dom_all _) (F.dom_all _) (F.dom_all _)

end Conjectures.Bsd.SeedC03.Sheet.Map

end
