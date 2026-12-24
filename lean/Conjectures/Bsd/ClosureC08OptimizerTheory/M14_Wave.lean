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

/-!
Auto-ported bundle `M14_Wave` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section
namespace Conjectures.Bsd.SeedC03
@[simp] theorem _s_total_dom {C D : Conjectures.Bsd.SeedC03.Sheet} (F : C.Map D) [F.Total] (X : C.Ob) : F.Dom X := F.dom_all X
private lemma _iso_mul_m14 {C : Conjectures.Bsd.SeedC03.Sheet} [C.Tensor] {f g : C.Arr} (hf : f.Iso) (hg : g.Iso) : (f * g).Iso :=
  ⟨Conjectures.Bsd.SeedC03.Sheet.Arr.mono_of_left_inv (g := f.inv * g.inv) (by rw [← Conjectures.Bsd.SeedC03.Sheet.Arr.comp_mul_comp (by simp) (by simp), hf.inv_comp, hg.inv_comp, Conjectures.Bsd.SeedC03.Sheet.Arr.src_mul, Conjectures.Bsd.SeedC03.Sheet.Ob.id_mul]),
   Conjectures.Bsd.SeedC03.Sheet.Arr.epi_of_right_inv (g := f.inv * g.inv) (by rw [← Conjectures.Bsd.SeedC03.Sheet.Arr.comp_mul_comp (by simp) (by simp), hf.comp_inv, hg.comp_inv, Conjectures.Bsd.SeedC03.Sheet.Arr.tgt_mul, Conjectures.Bsd.SeedC03.Sheet.Ob.id_mul])⟩
end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

 
theorem reflects_of_full {C D : Sheet} [C.Ab] (F : C.Map D) [F.Total] [F.PP]
    (h : ∀ X, (F.ob X).full = ⊥ → X.full = ⊥) : F.Reflects := by
  have reflect {X : C.Ob} {U : C.Cut} (u : U ≤ X.full) (e : F.cut U = ⊥) : U = ⊥ := by
    rw [← Ob.full_sub_eq_bot u]
    apply h
    have m := F.mono_arrT (X.mono_incl U)
    have eq := m.src_full_eq_bot
    rw [F.src_arr, Ob.src_incl, ← F.cut_imT, Ob.im_incl u] at eq
    exact eq.mpr e
  constructor
  intro X _ U V u v le
  have eq : (X.proj V).map U = ⊥ := by
    apply reflect ((X.proj V).map_le_full U)
    focus (rewrite [F.cut_mapT]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    apply le_bot_iff.mp
    apply le_trans ((F.arr (X.proj V)).map_mono le)
    focus (rewrite [← F.cut_mapT, Ob.map_proj_self, F.cut_bot]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  rwa [Arr.map_eq_bot_iff (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), Ob.ker_proj v] at eq

end Conjectures.Bsd.SeedC03.Sheet.Map

namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

 

section
variable {W V : Coh} (c : W.C.Map V.C) [c.Total] [c.PP]
variable (r : ∀ A, V.r (c.ob A) = W.r A) (d : ∀ A, V.d (c.ob A) = W.d A)
include r d

theorem reflects : c.Reflects := by
  apply c.reflects_of_full
  intro A e
  have t : W.Tor A := by
    rw [Tor, ← r, ← Tor, V.tor_iff, ← V.η.cut_fullT, e, V.η.cut_bot]
  apply t.full_eq_bot
  rw [← d, Coh.d, e, V.charge.zero]

theorem bundle_of_ob {A} (h : V.Bundle (c.ob A)) : W.Bundle A := by
  rw [W.bundle_iff]
  intro U u e
  rw [← Ob.full_sub_eq_bot u]
  have t := (W.tor_sub u).mpr e
  apply t.full_eq_bot
  have b := h.of_mono (c.arr_on (A.incl_on U)) (c.mono_arrT (A.mono_incl U))
  have t' : V.Tor (c.ob (A.sub U)) := (r _).trans t.r_eq
  rw [← d, Coh.d, b.full_eq_bot t', V.charge.zero]

end

 

namespace Map

variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)
variable {A B : W.C.Ob} {U D : W.C.Cut} {f : W.C.Arr} {X Y : W.G.Cut}

theorem r (A) : V.r (F.c.ob A) = W.r A := by
  rw [Coh.r, F.eta_ob, F.rk]
  rfl

instance length_preserving : F.g.LengthPreserving :=
  .of_rk fun X _ => F.rk X

instance reflects_g : F.g.Reflects :=
  F.g.reflects_of_length

instance reflects_c : F.c.Reflects :=
  reflects F.c F.r F.d

theorem preserves : F.c.Preserves W.charge V.charge :=
  Sheet.Map.Preserves.of_obj fun A _ => F.d A

theorem charge (u : U ≤ A.full) : V.charge (F.c.cut U) = W.charge U :=
  F.preserves (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) u

theorem charge_gap (u : U ≤ A.full) (v : D ≤ A.full) :
    V.charge.gap (F.c.cut U) (F.c.cut D) = W.charge.gap U D :=
  F.preserves.gap (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) u v

theorem charge_d1 (u : U ≤ A.full) (v : D ≤ A.full) :
    V.charge.d1 (F.c.cut U) (F.c.cut D) = W.charge.d1 U D :=
  congrArg₂ (· + ·) (F.charge_gap u v) (F.charge_gap v u)

theorem len_cut {A : W.G.Ob} (x : X ≤ A.full) : len (F.g.cut X) = len X :=
  F.g.len_cut (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) x

theorem gap_cut {A : W.G.Ob} (x : X ≤ A.full) (y : Y ≤ A.full) :
    gap (F.g.cut X) (F.g.cut Y) = gap X Y :=
  F.g.gap_cut (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) x y

theorem dist_cut {A : W.G.Ob} (x : X ≤ A.full) (y : Y ≤ A.full) :
    dist (F.g.cut X) (F.g.cut Y) = dist X Y :=
  F.g.dist_cut (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) x y

theorem eta_cut (U) : V.η.cut (F.c.cut U) = F.g.cut (W.η.cut U) := by
  induction U using Cut.induction_sup with
  | single A U u =>
    rw [← Ob.im_incl u, F.c.cut_imT, V.η.cut_imT, F.eta_arr, W.η.cut_imT, F.g.cut_imT]
  | sup U D ih ik =>
    rw [F.c.cut_sup, V.η.cut_sup, ih, ik, W.η.cut_sup, F.g.cut_sup]

theorem tor_iff : V.Tor (F.c.ob A) ↔ W.Tor A := by
  rw [Tor, Tor, F.r]

theorem tor (t : W.Tor A) : V.Tor (F.c.ob A) := F.tor_iff.mpr t

theorem bundle_iff : V.Bundle (F.c.ob A) ↔ W.Bundle A :=
  ⟨bundle_of_ob F.c F.r F.d, F.bundle⟩

 

theorem saturated_iff (u : U ≤ A.full) :
    V.Saturated (F.c.ob A) (F.c.cut U) ↔ W.Saturated A U := by
  constructor
  · intro h
    refine ⟨u, ?_⟩
    rw [← F.bundle_iff, F.c.ob_quotT u]
    exact h.bundle
  · intro h
    refine ⟨F.c.cut_le_fullT u, ?_⟩
    rw [← F.c.ob_quotT u, F.bundle_iff]
    exact h.bundle

theorem saturated (h : W.Saturated A U) :
    V.Saturated (F.c.ob A) (F.c.cut U) := (F.saturated_iff h.le).mpr h

theorem host (h : W.Host A X) : V.Host (F.c.ob A) (F.g.cut X) := by
  refine ⟨F.bundle h.bundle, ?_⟩
  rw [F.eta_ob]
  exact F.g.cut_le_fullT h.le

theorem reg (h : W.Reg A X) : V.Reg (F.c.ob A) (F.g.cut X) :=
  (F.bundle h.bundle).reg_of_eq (F.c.cut_le_fullT h.sat_le)
    ((F.eta_cut _).trans (congrArg _ h.eta_sat))

theorem cut_sat (h : W.Reg A X) :
    F.c.cut (W.sat A X) = V.sat (F.c.ob A) (F.g.cut X) :=
  ((F.saturated h.saturated).sat_eq (by rw [F.eta_cut, h.eta_sat])).symm

theorem cut_sat_bot (A) : F.c.cut (W.sat A ⊥) = V.sat (F.c.ob A) ⊥ :=
  ((F.saturated (W.saturated_sat_bot A)).sat_eq
    (by rw [F.eta_cut, W.eta_sat_bot, F.g.cut_bot])).symm

theorem deg (h : W.Reg A X) : V.deg (F.c.ob A) (F.g.cut X) = W.deg A X := by
  rw [Coh.deg, ← F.cut_sat h, F.charge h.sat_le, W.charge_sat]

theorem ob_pre (h : W.Reg A X) : F.c.ob (W.pre A X) = V.pre (F.c.ob A) (F.g.cut X) := by
  rw [pre, pre, F.c.ob_subT h.sat_le, F.cut_sat h]

theorem ob_post (h : W.Reg A X) : F.c.ob (W.post A X) = V.post (F.c.ob A) (F.g.cut X) := by
  rw [post, post, F.c.ob_quotT h.sat_le, F.cut_sat h]

theorem arr_inc (h : W.Reg A X) : F.c.arr (W.inc A X) = V.inc (F.c.ob A) (F.g.cut X) := by
  rw [inc, inc, F.c.arr_inclT h.sat_le, F.cut_sat h]

theorem arr_proj (h : W.Reg A X) : F.c.arr (W.proj A X) = V.proj (F.c.ob A) (F.g.cut X) := by
  rw [proj, proj, F.c.arr_projT h.sat_le, F.cut_sat h]

theorem arr_preMap (hf : (Arr.On (f) (A) (B))) (h : W.Reg A X) (k : W.Reg B Y)
    (l : (W.η.arr f).map X ≤ Y) :
    F.c.arr (W.preMap f X Y) = V.preMap (F.c.arr f) (F.g.cut X) (F.g.cut Y) := by
  focus (rewrite [preMap, preMap, F.c.src_arr, F.c.tgt_arr, hf.src, hf.tgt,
    F.c.arr_subMapT (h.map_sat_le k hf l), F.cut_sat h, F.cut_sat k]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_postMap (hf : (Arr.On (f) (A) (B))) (h : W.Reg A X) (k : W.Reg B Y)
    (l : (W.η.arr f).map X ≤ Y) :
    F.c.arr (W.postMap f X Y) = V.postMap (F.c.arr f) (F.g.cut X) (F.g.cut Y) := by
  focus (rewrite [postMap, postMap, F.c.src_arr, F.c.tgt_arr, hf.src, hf.tgt,
    F.c.arr_quotMapT (h.map_sat_le k hf l), F.cut_sat h, F.cut_sat k]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem visible (h : W.Visible A X) : V.Visible (F.c.ob A) (F.g.cut X) := by
  refine ⟨F.host h.toHost, ?_⟩
  have cont := (F.g.lipschitzOn_cut (F.g.dom_all (W.η.ob A))).continuousOn
  let s := {Y | W.Reg A Y}
  have c : ContinuousWithinAt F.g.cut s X :=
    (cont X h.le).mono (fun _ (u : W.Reg A _) => u.le)
  exact c.mem_closure h.mem_closure (fun _ u => F.reg u)

 

variable {p : W.G.Arr}

theorem eta_arr_lift (h : W.Integral A B p) :
    V.η.arr (F.c.arr (W.lift A B p)) = F.g.arr p := by
  rw [F.eta_arr, h.eta_lift]

theorem integral (h : W.Integral A B p) :
    V.Integral (F.c.ob A) (F.c.ob B) (F.g.arr p) :=
  V.integral (F.bundle h.left) (F.bundle h.right) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (F.eta_arr_lift h)

theorem arr_lift (h : W.Integral A B p) :
    F.c.arr (W.lift A B p) = V.lift (F.c.ob A) (F.c.ob B) (F.g.arr p) :=
  (V.lift_eq (F.bundle h.left) (F.bundle h.right) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (F.eta_arr_lift h)).symm

theorem isom (h : W.Isom A B p) :
    V.Isom (F.c.ob A) (F.c.ob B) (F.g.arr p) :=
  V.isom (F.bundle h.left) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (F.c.iso_arrT h.iso_lift)
    (F.eta_arr_lift h.toIntegral)

theorem below (h : W.Below A B) : V.Below (F.c.ob A) (F.c.ob B) := by
  refine ⟨?_⟩
  rw [F.eta_ob, ← F.g.arr_idT]
  exact F.integral h.toIntegral

theorem arr_incl (h : W.Below A B) :
    F.c.arr (W.incl A B) = V.incl (F.c.ob A) (F.c.ob B) := by
  rw [incl, incl, F.arr_lift h.toIntegral, F.g.arr_idT, F.eta_ob]

theorem ob_transport (a : W.Bundle A) (s : p.src = W.η.ob A) (i : p.Iso) :
    F.c.ob (W.transport A p) = V.transport (F.c.ob A) (F.g.arr p) :=
  (F.isom (W.transport_isom a s i)).transport_eq.symm

theorem eta_on (h : (Arr.On (p) (W.η.ob A) (W.η.ob B))) :
    (Arr.On (F.g.arr p) (V.η.ob (F.c.ob A)) (V.η.ob (F.c.ob B))) := by
  rw [F.eta_ob, F.eta_ob]
  exact F.g.arr_on h

theorem rational (h : W.Rational A B p) :
    V.Rational (F.c.ob A) (F.c.ob B) (F.g.arr p) := by
  refine ⟨F.bundle h.left, F.bundle h.right, F.eta_on h.on, ?_⟩
  rw [← F.c.ob_plusT, ← F.g.cut_graphT]
  exact F.reg h.graph

theorem pole (h : W.Rational A B p) :
    V.pole (F.c.ob A) (F.c.ob B) (F.g.arr p) = W.pole A B p := by
  rw [Coh.pole, Coh.pole, F.d, ← F.c.ob_plusT, ← F.g.cut_graphT, F.deg h.graph]

theorem ob_domain (h : W.Rational A B p) :
    F.c.ob (W.domain A B p) = V.domain (F.c.ob A) (F.c.ob B) (F.g.arr p) := by
  have s := h.graph.sat_le
  focus (rewrite [domain, domain, F.c.ob_subT, F.c.cut_mapT,
    F.cut_sat h.graph, F.c.arr_fstT, F.c.ob_plusT, F.g.cut_graphT]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (rw [← Ob.tgt_fst A B]; exact Arr.map_le_full ..) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem comm (h : W.Comm A B) : V.Comm (F.c.ob A) (F.c.ob B) := by
  refine ⟨?_⟩
  rw [F.eta_ob, ← F.g.arr_idT]
  exact F.rational h.toRational

theorem formGap (h : W.Comm A B) :
    V.formGap (F.c.ob A) (F.c.ob B) = W.formGap A B := by
  rw [Coh.formGap, Coh.formGap, F.eta_ob, ← F.g.arr_idT, F.pole h.toRational]

theorem ob_band (h : W.Below A B) :
    F.c.ob (W.band A B) = V.band (F.c.ob A) (F.c.ob B) := by
  focus (rewrite [band, band, F.c.ob_quotT, F.c.cut_imT, F.arr_incl h]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_bandProj (h : W.Below A B) :
    F.c.arr (W.bandProj A B) = V.bandProj (F.c.ob A) (F.c.ob B) := by
  focus (rewrite [bandProj, bandProj, F.c.arr_projT, F.c.cut_imT, F.arr_incl h]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Map
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Arr Ob

variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr}

namespace Integral

private theorem mul_both (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral (A*C) (B*D) (f * g) ∧
      W.lift (A*C) (B*D) (f * g) = (W.lift A B f) * (W.lift C D g) := by
  apply W.integral_and_lift (h.left.mul k.left) (h.right.mul k.right) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [W.η.arr_mul, h.eta_lift, k.eta_lift]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mul (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral (A*C) (B*D) (f * g) :=
  (mul_both h k).1

theorem lift_mul (h : W.Integral A B f) (k : W.Integral C D g) :
    W.lift (A*C) (B*D) (f * g) = (W.lift A B f) * (W.lift C D g) :=
  (mul_both h k).2

end Integral

theorem Isom.mul (h : W.Isom A B f) (k : W.Isom C D g) :
    W.Isom (A*C) (B*D) (f*g) := by
  refine ⟨h.toIntegral.mul k.toIntegral, ?_⟩
  rw [h.lift_mul k.toIntegral]
  exact _iso_mul_m14 h.iso_lift k.iso_lift

theorem Below.mul (h : W.Below A B) (k : W.Below C D) : W.Below (A*C) (B*D) := by
  refine ⟨?_⟩
  focus (rewrite [W.η.ob_mul, id_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact h.toIntegral.mul k.toIntegral

theorem Below.incl_mul (h : W.Below A B) (k : W.Below C D) :
    W.incl (A*C) (B*D) = W.incl A B * W.incl C D := by
  focus (rewrite [incl, W.η.ob_mul, id_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact h.lift_mul k.toIntegral

variable (W)

theorem isom_swap (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Isom (A*B) (B*A) ((W.η.ob A).swap (W.η.ob B)) :=
  W.isom (ha.mul hb) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (iso_swap A B) (by focus (rewrite [W.η.arr_swap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))))

theorem lift_swap (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift (A*B) (B*A) ((W.η.ob A).swap (W.η.ob B)) = A.swap B :=
  W.lift_eq (ha.mul hb) (hb.mul ha) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by focus (rewrite [W.η.arr_swap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))))

@[simp] theorem bundle_tag (r) :
    W.Bundle (A.tag r) ↔ W.Bundle A :=
  (W.bundle_iso (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (iso_enter A r)).symm

theorem isom_enter (ha : W.Bundle A) (r) :
    W.Isom A (A.tag r) ((W.η.ob A).enter r) :=
  W.isom ha (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (iso_enter A r) (by focus (rewrite [W.η.arr_enter]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))))

theorem lift_enter (ha : W.Bundle A) (r) :
    W.lift A (A.tag r) ((W.η.ob A).enter r) = A.enter r :=
  W.lift_eq ha ((W.bundle_tag r).mpr ha) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by focus (rewrite [W.η.arr_enter]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))))

variable {W}

theorem Bundle.tag (h : W.Bundle A) (r) : W.Bundle (A.tag r) :=
  (W.bundle_tag r).mpr h

theorem Below.tag (h : W.Below A B) (r) : W.Below (A.tag r) (B.tag r) := by
  refine ((W.isom_enter h.left r).below_congr ?_).mp h
  rw [h.eta]
  exact W.isom_enter h.right r

theorem Below.tag_incl (h : W.Below A B) (r) :
    (Arr.comp (W.incl (A.tag r) (B.tag r)) (A.enter r)) = (Arr.comp (B.enter r) (W.incl A B)) := by
  apply (h.right.tag r).ext (A := A) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [W.η.arr_compT, W.η.arr_compT, (h.tag r).eta_incl, h.eta_incl,
    id_comp, W.η.arr_enter, W.η.arr_enter, h.eta, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

 
theorem Bundle.apart (ha : W.Bundle A) (hb : W.Bundle B)
    (h : (W.η.ob A).Apart (W.η.ob B)) : A.Apart B := by
  have i := W.isom_swap ha hb
  focus (rewrite [h.swap, ← W.η.ob_mul] at i; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  focus (rewrite [Ob.Apart, ← W.lift_swap ha hb, h.swap, ← W.η.ob_mul, ← i.eq]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact W.lift_id (ha.mul hb)

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.RatMul --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet

variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr}

namespace Rational
variable (h : W.Rational A B f)
include h

section
variable (k : W.Rational C D g)
include k

theorem mul : W.Rational (A * C) (B * D) (f * g) :=
  (h.below.mul k.below).rational (h.integral.mul k.integral)

theorem below_domain_mul :
    W.Below (W.domain A B f * W.domain C D g) (W.domain (A * C) (B * D) (f * g)) :=
  (h.below.mul k.below).below_domain (h.integral.mul k.integral)

theorem pole_mul :
    W.pole (A * C) (B * D) (f * g) ≤ W.r A * W.pole C D g + W.pole A B f * W.r C := by
  refine ((h.below.mul k.below).pole_le (h.integral.mul k.integral)).trans_eq ?_
  rw [W.d_mul h.left, W.d_mul h.below.left, h.below.r, k.below.r, h.pole_eq, k.pole_eq]
  ring

end

private theorem sat_graph' :
    W.Saturated ((HasPlus.plus (A) (B)))
      ((W.incl (W.domain A B f) A).pair (W.lift (W.domain A B f) B f)).im :=
  h.sat_graph ▸ h.graph.saturated

variable (c : W.Bundle C)
include c

theorem domain_mul_id :
    W.domain (A * C) (B * C) (f * (W.η.ob C).id) = W.domain A B f * C := by
  have i := W.integral_id c
  apply (h.below.mul c.below).domain_eq (h.integral.mul i)
  focus (rewrite [h.below.incl_mul c.below, W.incl_self c, h.integral.lift_mul i, W.lift_id c,
    ← Ob.plusMul_pair (show _ = A by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (show _ = B by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (show _ = C by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))),
    Arr.im_comp, Arr.im_mul, Ob.im_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact (h.sat_graph'.mul_full c).map_of_iso (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem domain_id_mul :
    W.domain (C * A) (C * B) ((W.η.ob C).id * f) = C * W.domain A B f := by
  have i := W.integral_id c
  apply (c.below.mul h.below).domain_eq (i.mul h.integral)
  focus (rewrite [c.below.incl_mul h.below, W.incl_self c, i.lift_mul h.integral, W.lift_id c,
    ← Ob.mulPlus_pair (show _ = A by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (show _ = B by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (show _ = C by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))),
    Arr.im_comp, Arr.im_mul, Ob.im_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact (h.sat_graph'.full_mul c).map_of_iso (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem pole_mul_id :
    W.pole (A * C) (B * C) (f * (W.η.ob C).id) = W.pole A B f * W.r C := by
  rw [(h.mul (W.integral_id c).rational).pole_eq, h.domain_mul_id c, h.pole_eq,
    W.d_mul h.left, W.d_mul h.below.left, h.below.r]
  ring

theorem pole_id_mul :
    W.pole (C * A) (C * B) ((W.η.ob C).id * f) = W.r C * W.pole A B f := by
  rw [((W.integral_id c).rational.mul h).pole_eq, h.domain_id_mul c, h.pole_eq,
    W.d_mul c, W.d_mul c, h.below.r]
  ring

theorem integral_mul_id (ne : W.r C ≠ 0) :
    W.Integral (A * C) (B * C) (f * (W.η.ob C).id) ↔ W.Integral A B f := by
  rw [← (h.mul (W.integral_id c).rational).pole_zero_iff, h.pole_mul_id c,
    mul_eq_zero, or_iff_left ne, h.pole_zero_iff]

theorem integral_id_mul (ne : W.r C ≠ 0) :
    W.Integral (C * A) (C * B) ((W.η.ob C).id * f) ↔ W.Integral A B f := by
  rw [← ((W.integral_id c).rational.mul h).pole_zero_iff, h.pole_id_mul c,
    mul_eq_zero, or_iff_right ne, h.pole_zero_iff]

end Rational
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.FormsOps --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet

variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}

namespace Below

theorem meet_eq (h : W.Below C A) (k : W.Below C B)
    (le : W.d A - W.formGap A B ≤ W.d C) : W.meet A B = C :=
  Eq.symm ((h.meet k).eq_of_d (by rwa [(h.comm_right k).d_meet]))

theorem join_eq (h : W.Below A C) (k : W.Below B C)
    (le : W.d C ≤ W.d B + W.formGap A B) : W.join A B = C :=
  (h.join k).eq_of_d (by rwa [(h.comm_left k).d_join])

end Below

namespace Comm

variable (h : W.Comm A B)
include h

 

section
variable (k : W.Comm C D)
include k

theorem plus : W.Comm ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) := by
  constructor
  rw [W.η.ob_plusT, ← Arr.id_plus_id]
  exact h.toRational.plus k.toRational

theorem gap_plus : W.formGap ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) = W.formGap A B + W.formGap C D := by
  rw [formGap,W.η.ob_plusT, ← Arr.id_plus_id]
  exact h.pole_plus k.toRational

theorem dist_plus : W.formDist ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) = W.formDist A B + W.formDist C D := by
  unfold formDist
  rw [h.gap_plus k, h.symm.gap_plus k.symm]
  ring

theorem meet_plus :
    W.meet ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) = (HasPlus.plus (W.meet A B) (W.meet C D)) := by
  rw [← (h.plus k).domain_eq, W.η.ob_plusT, ← Arr.id_plus_id, h.domain_plus k.toRational,
    h.domain_eq, k.domain_eq]

theorem join_plus :
    W.join ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) = (HasPlus.plus (W.join A B) (W.join C D)) := by
  apply (h.join_left.plus k.join_left).join_eq (h.join_right.plus k.join_right)
  rw [W.d_plus, W.d_plus, h.d_join, k.d_join, h.gap_plus k]
  exact le_of_eq (by ring)

 

theorem mul : W.Comm (A * C) (B * D) := by
  constructor
  rw [W.η.ob_mulT, Ob.id_mul]
  exact h.toRational.mul k.toRational

theorem gap_mul_le :
    W.formGap (A * C) (B * D) ≤ W.r A * W.formGap C D + W.formGap A B * W.r C := by
  rw [formGap,W.η.ob_mulT, Ob.id_mul]
  exact h.pole_mul k.toRational

theorem dist_mul_le :
    W.formDist (A * C) (B * D) ≤ W.r A * W.formDist C D + W.formDist A B * W.r C :=
  (add_le_add (h.gap_mul_le k) (h.symm.gap_mul_le k.symm)).trans_eq (by
    rw [h.r, k.r]; unfold formDist; ring)

end

section
variable (c : W.Bundle C)
include c

theorem gap_mul_right :
    W.formGap (A * C) (B * C) = W.formGap A B * W.r C := by
  rw [formGap,W.η.ob_mulT, Ob.id_mul]
  exact h.pole_mul_id c

theorem gap_mul_left :
    W.formGap (C * A) (C * B) = W.r C * W.formGap A B := by
  rw [formGap,W.η.ob_mulT, Ob.id_mul]
  exact h.pole_id_mul c

theorem dist_mul_right :
    W.formDist (A * C) (B * C) = W.formDist A B * W.r C := by
  rw [formDist, h.gap_mul_right c, h.symm.gap_mul_right c, ← add_mul, formDist]

theorem dist_mul_left :
    W.formDist (C * A) (C * B) = W.r C * W.formDist A B := by
  rw [formDist, h.gap_mul_left c, h.symm.gap_mul_left c, ← mul_add, formDist]

theorem meet_mul :
    W.meet (A * C) (B * C) = W.meet A B * C := by
  rw [← (h.mul c.comm).domain_eq, W.η.ob_mulT, Ob.id_mul, h.domain_mul_id c, h.domain_eq]

theorem mul_meet :
    W.meet (C * A) (C * B) = C * W.meet A B := by
  rw [← (c.comm.mul h).domain_eq, W.η.ob_mulT, Ob.id_mul, h.domain_id_mul c, h.domain_eq]

theorem join_mul :
    W.join (A * C) (B * C) = W.join A B * C := by
  apply (h.join_left.mul c.below).join_eq (h.join_right.mul c.below)
  rw [W.d_mul h.join_left.right, W.d_mul h.right, h.join_right.r, h.d_join, h.gap_mul_right c]
  exact le_of_eq (by ring)

theorem mul_join :
    W.join (C * A) (C * B) = C * W.join A B := by
  apply (c.below.mul h.join_left).join_eq (c.below.mul h.join_right)
  rw [W.d_mul c, W.d_mul c, h.join_right.r, h.d_join, h.gap_mul_left c]
  exact le_of_eq (by ring)

theorem mul_below_right (ne : W.r C ≠ 0) :
    W.Below (A * C) (B * C) ↔ W.Below A B := by
  rw [← (h.mul c.comm).gap_zero_iff, h.gap_mul_right c, mul_eq_zero, or_iff_left ne, h.gap_zero_iff]

theorem mul_below_left (ne : W.r C ≠ 0) :
    W.Below (C * A) (C * B) ↔ W.Below A B := by
  rw [← (c.comm.mul h).gap_zero_iff, h.gap_mul_left c, mul_eq_zero, or_iff_right ne, h.gap_zero_iff]

end
end Comm

 

namespace Isom
variable (i : W.Isom A B f)
include i

theorem rational_left_iff :
    W.Rational C B f ↔ W.Comm C A := by
  refine ⟨fun r => ?_, fun h => i.toIntegral.rational.change_left h.symm⟩
  have k := i.inv.toIntegral.rational.comp r
  rw [i.iso.inv_comp, r.on.src] at k
  exact ⟨k⟩

theorem rational_right_iff :
    W.Rational A D f ↔ W.Comm B D := by
  refine ⟨fun r => ?_, fun h => i.toIntegral.rational.change_right h⟩
  have k := r.comp i.inv.toIntegral.rational
  rw [i.iso.comp_inv, i.on.tgt] at k
  exact ⟨k⟩

theorem pole_left (h : W.Comm C A) :
    W.pole C B f = W.formGap C A := by
  rw [formGap, ← h.pole_postcomp_isom i, Arr.comp_id (i.on.src.trans h.eta.symm)]

theorem pole_right (h : W.Comm B D) :
    W.pole A D f = W.formGap B D := by
  rw [formGap, ← h.pole_precomp_epi i.toIntegral i.iso_lift.epi, Arr.id_comp i.on.tgt]

variable (j : W.Isom C D f)
include j

theorem comm_congr : W.Comm A C ↔ W.Comm B D :=
  j.rational_left_iff.symm.trans i.rational_right_iff

variable (h : W.Comm A C)
include h

theorem gap_congr :
    W.formGap A C = W.formGap B D := by
  rw [← j.pole_left h, i.pole_right ((i.comm_congr j).mp h)]

theorem dist_congr :
    W.formDist A C = W.formDist B D := by
  rw [formDist, formDist, i.gap_congr j h, j.gap_congr i h.symm]

theorem meet : W.Isom (W.meet A C) (W.meet B D) f := by
  have k := (i.comm_congr j).mp h
  refine Integral.isom (k.integral_meet.mpr ⟨i.shrink h.meet_left, j.shrink h.meet_right⟩)
    i.iso ?_
  rw [h.d_meet, k.d_meet, i.d, i.gap_congr j h]

theorem join : W.Isom (W.join A C) (W.join B D) f := by
  have k := (i.comm_congr j).mp h
  refine Integral.isom (h.integral_join.mpr ⟨i.grow k.join_left, j.grow k.join_right⟩)
    i.iso ?_
  rw [h.d_join, k.d_join, j.d, i.gap_congr j h]

end Isom

 

namespace Comm

variable (h : W.Comm A B) (x : W.Reg A X)
include h x

theorem pre : W.Comm (W.pre A X) (W.pre B X) :=
  have m := h.meet_left.reg_iff.mpr x
  (h.meet_left.pre m).comm_right (h.meet_right.pre m)

theorem post : W.Comm (W.post A X) (W.post B X) :=
  have m := h.meet_left.reg_iff.mpr x
  (h.meet_left.post m).comm_right (h.meet_right.post m)

end Comm

theorem Reg.below_pre (x : W.Reg A X) :
    W.Below B (W.pre A X) ↔ W.Integral B A ((W.η.ob A).incl X) := by
  refine ⟨fun b => x.integral_incl.shrink b, fun i => ⟨?_⟩⟩
  rw [← x.integral_incl_comp i.on.src.symm, Arr.comp_id i.on.src]
  exact i

theorem Reg.post_below (x : W.Reg A X) :
    W.Below (W.post A X) B ↔ W.Integral A B ((W.η.ob A).proj X) := by
  refine ⟨fun b => x.integral_proj.grow b, fun i => ⟨?_⟩⟩
  rw [x.eta_post, ← x.integral_comp_proj (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), Arr.id_comp (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))]
  exact i

namespace Comm

variable (h : W.Comm A B) (x : W.Reg A X)
include h x

theorem pre_meet :
    W.pre (W.meet A B) X = W.meet (W.pre A X) (W.pre B X) := by
  have m := h.meet_left.reg_iff.mpr x
  apply ((h.meet_left.pre m).meet (h.meet_right.pre m)).antisymm
  rw [m.below_pre,h.integral_meet]
  constructor
  · rw [h.meet_left.eta, ← x.below_pre]; exact (h.pre x).meet_left
  · rw [h.meet_right.eta, ← (h.reg_iff.mp x).below_pre]; exact (h.pre x).meet_right

theorem post_join :
    W.post (W.join A B) X = W.join (W.post A X) (W.post B X) := by
  have y := h.reg_iff.mp x
  refine Below.antisymm ?_ ((h.join_left.post x).join (h.join_right.post y))
  rw [(h.join_left.reg_iff.mp x).post_below,h.integral_join]
  constructor
  · rw [← h.join_left.eta, ← x.post_below]; exact (h.post x).join_left
  · rw [← h.join_right.eta, ← y.post_below]; exact (h.post x).join_right

theorem deg_meet : W.deg (W.meet A B) X = W.deg A X - W.formGap (W.pre A X) (W.pre B X) := by
  rw [← (h.meet_left.reg_iff.mpr x).d_pre, h.pre_meet x, (h.pre x).d_meet, x.d_pre]

 
theorem deg_supermod :
    W.deg A X + W.deg B X ≤ W.deg (W.meet A B) X + W.deg (W.join A B) X := by
  have y := h.reg_iff.mp x
  have le := ((h.join_left.pre x).join (h.join_right.pre y)).d_le
  rw [(h.pre x).d_join, y.d_pre, (h.join_left.reg_iff.mp x).d_pre] at le
  rw [h.deg_meet x]
  linarith

theorem gap_pre_post :
    W.formGap (W.pre A X) (W.pre B X) + W.formGap (W.post A X) (W.post B X) ≤
      W.formGap A B := by
  rw [(h.post x).gap_join, ← h.post_join x, (h.join_left.reg_iff.mp x).d_post,
    (h.reg_iff.mp x).d_post, h.d_join]
  linarith [h.deg_supermod x, h.deg_meet x]

theorem gap_pre : W.formGap (W.pre A X) (W.pre B X) ≤ W.formGap A B :=
  le_trans (le_add_of_nonneg_right (h.post x).gap_nonneg) (h.gap_pre_post x)

theorem gap_post : W.formGap (W.post A X) (W.post B X) ≤ W.formGap A B :=
  le_trans (le_add_of_nonneg_left (h.pre x).gap_nonneg) (h.gap_pre_post x)

theorem dist_pre : W.formDist (W.pre A X) (W.pre B X) ≤ W.formDist A B := add_le_add (h.gap_pre x) (h.symm.gap_pre (h.reg_iff.mp x))

theorem dist_post : W.formDist (W.post A X) (W.post B X) ≤ W.formDist A B := add_le_add (h.gap_post x) (h.symm.gap_post (h.reg_iff.mp x))

end Comm
end Conjectures.Bsd.SeedC03.Coh

namespace Conjectures.Bsd.SeedC03.Coh.Map
open Sheet

variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)
  {A B C : W.C.Ob} {f : W.G.Arr} {U : W.C.Cut}

theorem integral_of_rational (h : W.Rational A B f) :
    V.Integral (F.c.ob A) (F.c.ob B) (F.g.arr f) ↔ W.Integral A B f := by
  rw [← (F.rational h).pole_zero_iff, F.pole h, h.pole_zero_iff]

theorem below_of_comm (h : W.Comm A B) :
    V.Below (F.c.ob A) (F.c.ob B) ↔ W.Below A B := by
  rw [← (F.comm h).gap_zero_iff, F.formGap h, h.gap_zero_iff]

theorem formDist (h : W.Comm A B) :
    V.formDist (F.c.ob A) (F.c.ob B) = W.formDist A B := by
  rw [Coh.formDist, Coh.formDist, F.formGap h, F.formGap h.symm]

theorem ob_inj_of_comm (h : W.Comm A B) :
    F.c.ob A = F.c.ob B ↔ A = B := by
  rw [← (F.comm h).dist_zero_iff,F.formDist h,h.dist_zero_iff]

theorem ob_meet (h : W.Comm A B) :
    F.c.ob (W.meet A B) = V.meet (F.c.ob A) (F.c.ob B) := by
  rw [← h.domain_eq,F.ob_domain h.toRational,F.g.arr_idT,← F.eta_ob,(F.comm h).domain_eq]

theorem ob_codomain (h : W.Rational A B f) :
    F.c.ob (W.codomain A B f) = V.codomain (F.c.ob A) (F.c.ob B) (F.g.arr f) := by
  have k := F.rational h
  have b := (k.integral_codomain_iff (F.below h.below_codomain)).mp
    (F.integral h.integral_codomain)
  exact Eq.symm (b.eq_of_d (by rw [F.d,k.d_codomain,F.pole h,F.d,h.d_codomain]))

theorem ob_join (h : W.Comm A B) :
    F.c.ob (W.join A B) = V.join (F.c.ob A) (F.c.ob B) := by
  rw [← h.codomain_eq,F.ob_codomain h.toRational,F.g.arr_idT,← F.eta_ob,(F.comm h).codomain_eq]

theorem fullCut (h : W.FullCut A U) : V.FullCut (F.c.ob A) (F.c.cut U) :=
  ⟨F.bundle h.bundle, F.c.cut_le_fullT h.le, by rw [F.eta_cut,h.eta,F.g.cut_fullT,F.eta_ob]⟩

theorem cut_im_incl (h : W.Below A B) :
    F.c.cut (W.incl A B).im = (V.incl (F.c.ob A) (F.c.ob B)).im := by
  rw [F.c.cut_imT,F.arr_incl h]

theorem cut_bandCut (h : W.Below A B) (k : W.Below C B) :
    F.c.cut (W.bandCut A B C) = V.bandCut (F.c.ob A) (F.c.ob B) (F.c.ob C) := by
  focus (rewrite [bandCut,F.c.cut_mapT,F.arr_bandProj h,F.cut_im_incl k,bandCut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem ob_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) :
    F.c.ob (W.bandForm A B U) = V.bandForm (F.c.ob A) (F.c.ob B) (F.c.cut U) := by
  focus (rewrite [bandForm,F.c.ob_subT,F.c.cut_comapT,F.arr_bandProj h,bandForm]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Conjectures.Bsd.SeedC03.Coh.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Central --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Arr Ob Cut

variable {C : Sheet} [C.Tensor] {Z : C.Ob}

theorem Arr.mul_comm_of_central {f : C.Arr}
    (s : f.src.Central) (t : f.tgt.Central) (g : C.Arr) :
    f * g = g * f :=
  commute_of_apart (s _) (t _)

theorem Arr.On.mul_comm {f : C.Arr} {X Y : C.Ob} (hf : (Arr.On (f) (X) (Y)))
    (s : X.Central) (t : Y.Central) (g : C.Arr) :
    f * g = g * f :=
  mul_comm_of_central (hf.src.symm ▸ s) (hf.tgt.symm ▸ t) g

namespace Ob.Central

theorem mul_comm (h : Z.Central) (X) : Z * X = X * Z := (h _).eq

theorem id_comm (h : Z.Central) (f) : Z.id * f = f * Z.id :=
  On.mul_comm (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) h h f

theorem swap_mul_left (h : Z.Central) (X Y : C.Ob) :
    (Z * X).swap Y = Z.id * X.swap Y := by
  rw [Ob.swap_mul_left, (h _).swap, ← id_mul]
  rw [id_comp (by simp [Semigroup.mul_assoc])]

theorem swap_mul_right (h : Z.Central) (X Y : C.Ob) :
    X.swap (Z * Y) = Z.id * X.swap Y := by
  rw [Ob.swap_mul_right, (h _).symm.swap, ← id_mul, ← h.mul_comm X]
  rw [comp_id (by simp [Semigroup.mul_assoc])]

variable [C.Rectangle]

theorem cut_comm (h : Z.Central) {U : C.Cut} (u : U ≤ Z.full) (V : C.Cut) :
    U * V = V * U := by
  induction V using Cut.induction_sup with
  | single _ _ v => exact (h _).commute_cut u v
  | sup _ _ ih ih' => rw [mul_sup_cut, sup_mul_cut, ih, ih']

theorem full_comm (h : Z.Central) (V) : Z.full * V = V * Z.full :=
  h.cut_comm le_rfl V

end Ob.Central
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Line --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} {L M A B : W.C.Ob}

@[simp] theorem line_one (W : Coh) [W.Strict] : W.Line 1 :=
  ⟨W.bundle_one, W.η.ob_one⟩

namespace Line

theorem mul [W.Strict] (h : W.Line L) (k : W.Line M) : W.Line (L * M) := by
  refine ⟨h.bundle.mul k.bundle, ?_⟩
  focus (rewrite [W.η.ob_mul, h.eta, k.eta, one_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem r (h : W.Line L) : W.r L = 1 := by
  rw [Coh.r, h.eta, rk_one]

theorem r_pos (h : W.Line L) : 0 < W.r L :=
  h.r.symm ▸ (zero_lt_one : (0 : ℝ) < 1)

theorem r_mul (h : W.Line L) (A) : W.r (L * A) = W.r A := by
  rw [W.r_mul, h.r, one_mul]

theorem d_mul (h : W.Line L) (A) :
    W.d (L * A) = W.d A + W.d L * W.r A := by
  rw [W.d_mul h.bundle, h.r, one_mul]

theorem charge_full_mul (h : W.Line L) {U} (u : U ≤ A.full) :
    W.charge (L.full * U) = W.charge U + W.d L * len (W.η.cut U) := by
  rw [W.charge_full_mul h.bundle u, h.r, one_mul]

theorem bundle_mul (h : W.Line L) : W.Bundle (L * A) ↔ W.Bundle A :=
  ⟨fun b => b.of_mul_right h.r_pos, h.bundle.mul⟩

theorem tor_mul (h : W.Line L) : W.Tor (L * A) ↔ W.Tor A := by
  simp only [Tor, h.r_mul]

variable [W.Strict]

theorem eta_ob (h : W.Line L) (A) :
    W.η.ob (L * A) = W.η.ob A := by
  focus (rewrite [W.η.ob_mul, h.eta, one_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem eta_arr (h : W.Line L) (f : W.C.Arr) :
    W.η.arr (L.id * f) = W.η.arr f := by
  focus (rewrite [W.η.arr_mul, W.η.arr_idT, h.eta, id_one, one_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem eta_cut (h : W.Line L) (U : W.C.Cut) :
    W.η.cut (L.full * U) = W.η.cut U := by
  rw [W.η.cut_mul, W.η.cut_fullT, h.eta, full_one, one_mul]

theorem isom (h : W.Line L) {f} (i : W.Isom A B f) :
    W.Isom (L * A) (L * B) f := by
  have p := (W.isom_id h.bundle).mul i
  rwa [h.eta, id_one, one_mul] at p

theorem integral (h : W.Line L) {f} (i : W.Integral A B f) :
    W.Integral (L * A) (L * B) f := by
  have p := (W.integral_id h.bundle).mul i
  rwa [h.eta, id_one, one_mul] at p

theorem lift_mul (h : W.Line L) {f} (i : W.Integral A B f) :
    W.lift (L * A) (L * B) f = L.id * W.lift A B f := by
  have p := (W.integral_id h.bundle).lift_mul i
  rwa [W.lift_id h.bundle, h.eta, id_one, one_mul] at p

theorem below (h : W.Line L) (i : W.Below A B) : W.Below (L * A) (L * B) :=
  h.bundle.below.mul i

theorem incl_mul (h : W.Line L) (i : W.Below A B) :
    W.incl (L * A) (L * B) = L.id * W.incl A B := by
  rw [h.bundle.below.incl_mul i, W.incl_self h.bundle]

end Line

theorem Below.line (h : W.Below A B) : W.Line A ↔ W.Line B :=
  ⟨fun l => ⟨h.right, h.eta.symm.trans l.eta⟩, fun l => ⟨h.left, h.eta.trans l.eta⟩⟩

variable [W.Strict]

 
theorem apart_of_roof_apart
    (g : (W.η.ob A).Apart (W.η.ob B))
    (k : (W.roof A).src.Apart (W.roof B).src) :
    A.Apart B := by
  unfold Apart
  refine W.compare (swap_on ..) (iso_swap ..) ?_ fun n => ?_
  · focus (rewrite [W.η.arr_swap, g.swap, W.η.ob_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · have n' : ¬ W.Bundle (B*A) := by
      rw [← W.bundle_iso (swap_on A B) (iso_swap ..)]
      exact n
    rw [W.roof_mul n, W.roof_mul n',
      swap_nat_of_tgt (W.roof_tgt _) (W.roof_tgt _),
      k.swap, k.eq, comp_id (src_mul ..)]

namespace Line

theorem central (h : W.Line L) : L.Central := by
  intro X
  apply apart_of_roof_apart
  · rw [h.eta]
    exact one_apart _
  · rw [W.roof_id h.bundle, src_id]
    apply h.bundle.apart (W.roof_src _)
    rw [h.eta]
    exact one_apart _

theorem roof_mul (h : W.Line L) (X) :
    W.roof (L * X) = L.id * W.roof X := by
  by_cases b : W.Bundle (L * X)
  · rw [W.roof_id b, W.roof_id (h.bundle_mul.mp b), id_mul]
  · rw [W.roof_mul b, W.roof_id h.bundle]

end Line

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Ob
open Arr Cut

variable {C : Sheet} [C.Tensor]

def tensorLeft (X : C.Ob) : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob Y := X*Y
  arr f := X.id * f
  src_arr _ := src_mul ..
  tgt_arr _ := tgt_mul ..
  arr_id' _ _ := (id_mul ..).symm
  arr_add' _ _ p _ _ := mul_add_arr _ p
  arr_comp' _ _ t _ _ _ := id_mul_comp _ t

def tensorRight (X : C.Ob) : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob Y := Y*X
  arr f := f * X.id
  src_arr _ := src_mul ..
  tgt_arr _ := tgt_mul ..
  arr_id' _ _ := (id_mul ..).symm
  arr_add' _ _ p _ _ := add_mul_arr p _
  arr_comp' _ _ t _ _ _ := comp_mul_id t _

instance (X : C.Ob) : X.tensorLeft.Total := ⟨fun _ => trivial⟩
instance (X : C.Ob) : X.tensorRight.Total := ⟨fun _ => trivial⟩

@[simp] theorem tensorLeft_ob (X Y : C.Ob) : X.tensorLeft.ob Y = X*Y := rfl
@[simp] theorem tensorRight_ob (X Y : C.Ob) : X.tensorRight.ob Y = Y*X := rfl
@[simp] theorem tensorLeft_arr (X : C.Ob) (f : C.Arr) :
    X.tensorLeft.arr f = X.id * f := rfl
@[simp] theorem tensorRight_arr (X : C.Ob) (f : C.Arr) :
    X.tensorRight.arr f = f * X.id := rfl

instance [C.Biexact] (X : C.Ob) : Fact X.Flat := ⟨X.flat⟩

instance (X : C.Ob) [h : Fact X.Flat] : X.tensorLeft.MidExact where
  mid p _ _ _ := h.out.exact_id_mul p

instance (X : C.Ob) [h : Fact X.Flat] : X.tensorRight.MidExact where
  mid p _ _ _ := h.out p

variable [C.Rectangle]

 
class FlatCylinder (X : C.Ob) : Prop where
  inf_mul {Y : C.Ob} {U V : C.Cut} :
    U ≤ Y.full → V ≤ Y.full → (U ⊓ V)*X.full = U*X.full ⊓ V*X.full
  mul_inf {Y : C.Ob} {U V : C.Cut} :
    U ≤ Y.full → V ≤ Y.full → X.full*(U ⊓ V) = X.full*U ⊓ X.full*V
  comap_mul_id {f : C.Arr} {U : C.Cut} :
    U ≤ f.tgt.full → (f * X.id).comap (U*X.full) = f.comap U * X.full
  comap_id_mul {f : C.Arr} {U : C.Cut} :
    U ≤ f.tgt.full → (X.id * f).comap (X.full*U) = X.full * f.comap U

instance [C.FlatRects] (X : C.Ob) : X.FlatCylinder where
  inf_mul hu hv := inf_mul_cut hu hv le_rfl
  mul_inf hu hv := mul_inf_cut le_rfl hu hv
  comap_mul_id hu := Arr.comap_mul_id hu X
  comap_id_mul hu := Arr.comap_id_mul X hu

theorem Flat.flatCylinder [C.Reg] {X : C.Ob} (h : X.Flat) : X.FlatCylinder where
  inf_mul hu hv := h.inf_mul_full hu hv
  mul_inf hu hv := h.full_mul_inf hu hv
  comap_mul_id hu := h.comap_mul_id hu
  comap_id_mul hu := h.comap_id_mul hu

instance [C.Reg] (X : C.Ob) [h : Fact X.Flat] : X.FlatCylinder :=
  h.out.flatCylinder

instance (X : C.Ob) [X.FlatCylinder] : X.tensorLeft.PP where
  cut U := X.full * U
  bot := mul_bot_cut _
  sup := mul_sup_cut _
  full Y _ := (full_mul X Y).symm
  inf _ _ _ _ hu hv := FlatCylinder.mul_inf hu hv
  map _ _ _ _ hu := (map_id_mul le_rfl hu).symm
  comap _ _ _ _ hu := (FlatCylinder.comap_id_mul hu).symm

instance (X : C.Ob) [X.FlatCylinder] : X.tensorRight.PP where
  cut U := U * X.full
  bot := bot_mul_cut _
  sup _ _ := sup_mul_cut ..
  full Y _ := (full_mul Y X).symm
  inf _ _ _ _ hu hv := FlatCylinder.inf_mul hu hv
  map _ _ _ _ hu := (map_mul_id hu le_rfl).symm
  comap _ _ _ _ hu := (FlatCylinder.comap_mul_id hu).symm

@[simp] theorem tensorLeft_cut (X : C.Ob) [X.FlatCylinder] (U : C.Cut) :
    X.tensorLeft.cut U = X.full * U := rfl

@[simp] theorem tensorRight_cut (X : C.Ob) [X.FlatCylinder] (U : C.Cut) :
    X.tensorRight.cut U = U * X.full := rfl

end Conjectures.Bsd.SeedC03.Sheet.Ob

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.LineStrict --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Arr Ob

variable (W : Coh) [W.Strict] {A B : W.C.Ob} {r : ℝ}

 
theorem force_enter {f} (p : (Arr.On (f) (A) (B))) (i : f.Iso)
    (g : W.η.arr f = (W.η.ob A).enter r)
    (s : ¬ W.Bundle A →
      (W.roof B).src = (W.roof A).src.tag r ∧
      (Arr.comp (W.roof B) ((W.roof A).src.enter r)) = (Arr.comp (f) (W.roof A))) :
    f = A.enter r := by
  have t : (Arr.On ((Arr.comp (f) ((A.enter r).inv))) (A.tag r) (B)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  have sq : (Arr.comp (((Arr.comp (f) ((A.enter r).inv)))) (A.enter r)) = f := by
    focus (rewrite [comp_assoc, Iso.inv_comp, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  rw [W.compare t (i.comp (Ob.iso_enter A r).inv (by simp [p.src])), id_comp (tgt_enter ..)] at sq
  · exact sq.symm
  · focus (rewrite [W.η.arr_compT, W.η.arr_invT, g, W.η.arr_enterT,
      Iso.comp_inv, tgt_enter, W.η.ob_tagT]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · rw [bundle_tag]
    intro h
    obtain ⟨sB, eq⟩ := s h
    obtain ⟨sA, eqA⟩ := W.roof_tag A r
    apply (epi_enter (W.roof A).src r).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    rw [comp_assoc, eqA, ← comp_assoc, sq, eq]

namespace Line

variable {W} {L : W.C.Ob} (l : W.Line L)
include l

private theorem eta_enter (A) (r) :
    W.η.arr (L.id * A.enter r) = (W.η.ob (L * A)).enter r := by
  rw [l.eta_arr, W.η.arr_enterT, l.eta_ob]

private theorem mul_enter_bundle (a : W.Bundle A) (r) :
    L.id * A.enter r = (L * A).enter r :=
  W.force_enter (B := L * A.tag r) ⟨by simp, by simp⟩ (_iso_mul_m14 (Ob.iso_id L) (Ob.iso_enter A r)) (l.eta_enter A r)
    (fun n => (n (l.bundle_mul.mpr a)).elim)

theorem mul_enter (A) (r) :
    L.id * A.enter r = (L * A).enter r := by
  apply W.force_enter (B := L * A.tag r) ⟨by simp, by simp⟩ (_iso_mul_m14 (Ob.iso_id L) (Ob.iso_enter A r)) (l.eta_enter A r)
  intro _
  obtain ⟨s, eq⟩ := W.roof_tag A r
  rw [l.roof_mul, l.roof_mul, src_mul, src_mul, src_id, s]
  have h := l.mul_enter_bundle (W.roof_src A) r
  constructor
  · simpa only [tgt_mul, tgt_id, tgt_enter] using congrArg Arr.tgt h
  focus (rewrite [← h, ← id_mul_comp, ← id_mul_comp, eq]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem strictTag : L.tensorLeft.StrictTag where
  enter _ _ _ := l.mul_enter ..

theorem mul_tag (A) (r) : L * A.tag r = (L * A).tag r :=
  have := l.strictTag
  L.tensorLeft.ob_tagT A r

private theorem eta_mulPlus (A B) :
    W.η.arr (L.mulPlus A B) = (W.η.ob ((HasPlus.plus (L * A) (L * B)))).id := by
  focus (rewrite [mulPlus, W.η.arr_pairT, l.eta_arr, l.eta_arr,
    ← W.η.arr_pairT, pair_fst_snd_id, W.η.arr_idT,
    W.η.ob_plusT, W.η.ob_plusT, l.eta_ob, l.eta_ob]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

private theorem mulPlus_bundle (a : W.Bundle A) (b : W.Bundle B) :
    L.mulPlus A B = ((HasPlus.plus (L * A) (L * B))).id :=
  W.compare_tgt (mulPlus_on ..) (iso_mulPlus ..) (l.eta_mulPlus A B)
    (fun n => (n (l.bundle.mul (a.plus b))).elim)

theorem mulPlus_id (A B) :
    L.mulPlus A B = ((HasPlus.plus (L * A) (L * B))).id := by
  apply W.compare_tgt (mulPlus_on ..) (iso_mulPlus ..) (l.eta_mulPlus A B)
  intro _
  have _hra := W.roof_src A; have _hrb := W.roof_src B
  focus (rewrite [l.roof_mul, W.roof_plus,
    mulPlus_nat_on (Z := L) (W.roof_on A) (W.roof_on B),
    l.mulPlus_bundle, comp_id, W.roof_plus, l.roof_mul, l.roof_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mul_fst (A B) :
    L.id * A.fst B = (L * A).fst (L * B) := by
  focus (rewrite [← fst_mulPlus, l.mulPlus_id, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mul_snd (A B) :
    L.id * A.snd B = (L * A).snd (L * B) := by
  focus (rewrite [← snd_mulPlus, l.mulPlus_id, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem strictAdd : L.tensorLeft.StrictAdd where
  zero := mul_zero L
  fst _ _ _ _ := l.mul_fst ..
  snd _ _ _ _ := l.mul_snd ..

theorem mul_plus (A B) :
    L * ((HasPlus.plus (A) (B))) = (HasPlus.plus (L * A) (L * B)) :=
  have := l.strictAdd
  L.tensorLeft.ob_plusT A B

theorem mul_plus_arr (f g) :
    L.id * ((HasPlus.plus (f) (g))) = (HasPlus.plus (L.id * f) (L.id * g)) :=
  have := l.strictAdd
  L.tensorLeft.arr_plusT f g

variable {U : W.C.Cut}

theorem mul_proj (u : U ≤ A.full) :
    L.id * A.proj U = (L * A).proj (L.full * U) := by
  apply W.force_proj (B := L * A.quot U) ⟨by simp, by simp⟩ (Arr.Epi.mul_of_rectangle (Ob.epi_id L) (Ob.epi_proj A U))
  · focus (rewrite [l.bundle.flat.ker_id_mul, ker_proj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · focus (rewrite [l.eta_arr, l.eta_ob, l.eta_cut, W.η.arr_projT]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · rw [l.bundle_mul]
    intro n
    focus (rewrite [l.roof_mul, l.roof_mul, W.roof_quot u n, id_mul_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mul_quot (u : U ≤ A.full) :
    L * A.quot U = (L * A).quot (L.full * U) := by
  simpa using congrArg Arr.tgt (l.mul_proj u)

theorem strictQuot [L.FlatCylinder] : L.tensorLeft.StrictQuot where
  proj _ _ _ _ u := l.mul_proj u

private theorem mul_incl_of (u : U ≤ A.full)
    (r : ¬ W.Bundle (A.sub U) →
      L.id * (W.roof A).src.incl ((W.roof A).comap U) =
        (L * (W.roof A).src).incl (L.full * (W.roof A).comap U)) :
    L.id * A.incl U = (L * A).incl (L.full * U) := by
  apply W.force_incl (A := L * A.sub U) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    (l.bundle.flat.mono_id_mul (mono_incl ..))
  · focus (rewrite [im_mul, im_incl, im_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · focus (rewrite [l.eta_arr, l.eta_ob, l.eta_cut, W.η.arr_inclT]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · rw [l.bundle_mul]
    intro n
    focus (rewrite [l.roof_mul, l.roof_mul, ← id_mul_comp, W.roof_sub u n,
      id_mul_comp, src_mul, src_id, l.bundle.flat.comap_id_mul, r n]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mul_incl (u : U ≤ A.full) :
    L.id * A.incl U = (L * A).incl (L.full * U) := by
  apply l.mul_incl_of u
  intro _
  apply l.mul_incl_of (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  intro n
  exact (n ((W.roof_src A).sub _)).elim

theorem mul_sub (u : U ≤ A.full) :
    L * A.sub U = (L * A).sub (L.full * U) := by
  simpa using congrArg Arr.src (l.mul_incl u)

theorem strictSub [L.FlatCylinder] : L.tensorLeft.StrictSub where
  incl _ _ _ _ u := l.mul_incl u

end Line
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.LineSat --- -/
namespace Conjectures.Bsd.SeedC03.Coh.Line
open Sheet Arr Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A B L : W.C.Ob} {X : W.G.Cut}
  {g : W.G.Arr} (l : W.Line L)
include l

theorem host_mul : W.Host (L * A) X ↔ W.Host A X := by
  constructor
  · rintro ⟨a,x⟩
    rw [l.eta_ob] at x
    exact ⟨l.bundle_mul.mp a, x⟩
  · rintro ⟨a,x⟩
    exact ⟨l.bundle_mul.mpr a, by rwa [l.eta_ob]⟩

theorem reg (x : W.Reg A X) : W.Reg (L * A) X := by
  have h := l.bundle.reg_full.mul x
  rwa [l.eta, full_one, one_mul] at h

theorem sat_mul (x : W.Reg A X) :
    W.sat (L * A) X = L.full * W.sat A X := by
  have h := x.sat_full_mul l.bundle
  rwa [l.eta, full_one, one_mul] at h

theorem deg_mul (x : W.Reg A X) :
    W.deg (L * A) X = W.deg A X + W.d L * len X := by
  have h := x.deg_full_mul l.bundle
  rwa [l.eta, full_one, one_mul, l.r, one_mul] at h

theorem pre_mul (x : W.Reg A X) :
    W.pre (L * A) X = L * W.pre A X := by
  rw [Coh.pre, Coh.pre, l.sat_mul x, l.mul_sub x.sat_le]

theorem post_mul (x : W.Reg A X) :
    W.post (L * A) X = L * W.post A X := by
  rw [Coh.post, Coh.post, l.sat_mul x, l.mul_quot x.sat_le]

theorem inc_mul (x : W.Reg A X) :
    W.inc (L * A) X = L.id * W.inc A X := by
  rw [Coh.inc, Coh.inc, l.sat_mul x, l.mul_incl x.sat_le]

theorem proj_mul (x : W.Reg A X) :
    W.proj (L * A) X = L.id * W.proj A X := by
  rw [Coh.proj, Coh.proj, l.sat_mul x, l.mul_proj x.sat_le]

theorem visible (x : W.Visible A X) : W.Visible (L * A) X :=
  ⟨l.host_mul.mpr x.toHost, closure_mono (fun _ h => l.reg h) x.mem_closure⟩

theorem rational (h : W.Rational A B g) : W.Rational (L * A) (L * B) g where
  left := l.bundle_mul.mpr h.left
  right := l.bundle_mul.mpr h.right
  on := by rw [l.eta_ob, l.eta_ob]; exact h.on
  graph := by rw [← l.mul_plus]; exact l.reg h.graph

theorem pole_mul (h : W.Rational A B g) :
    W.pole (L * A) (L * B) g = W.pole A B g := by
  rw [pole, pole, ← l.mul_plus, l.d_mul, l.deg_mul h.graph,
    len_graph, h.on.src, W.rk_eta, add_sub_add_right_eq_sub]

theorem comm (h : W.Comm A B) : W.Comm (L * A) (L * B) := by
  constructor
  rw [l.eta_ob]
  exact l.rational h.toRational

theorem formGap_mul (h : W.Comm A B) :
    W.formGap (L * A) (L * B) = W.formGap A B := by
  rw [formGap, formGap, l.eta_ob, l.pole_mul h.toRational]

theorem domain_mul (h : W.Rational A B g) :
    W.domain (L * A) (L * B) g = L * W.domain A B g := by
  have := h.graph.sat_le
  have hmf : (A.fst B).map (W.sat (HasPlus.plus A B) g.graph) ≤ A.full := by rw [← Ob.tgt_fst A B]; exact Arr.map_le_full ..
  focus (rewrite [domain, domain, ← l.mul_plus, l.sat_mul h.graph, ← l.mul_fst,
    map_id_mul, l.mul_sub]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Conjectures.Bsd.SeedC03.Coh.Line

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Filter Topology

variable {W : Coh} {A B C : W.C.Ob} {X Y : W.G.Cut}

theorem Reg.visible (h : W.Reg A X) : W.Visible A X :=
  ⟨h.toHost, subset_closure h⟩

theorem Bundle.visible_bot (a : W.Bundle A) : W.Visible A ⊥ :=
  a.reg_bot.visible

theorem Bundle.visible_full (a : W.Bundle A) :
    W.Visible A (W.η.ob A).full :=
  a.reg_full.visible

theorem visible_iff :
    W.Visible A X ↔ X ∈ closure {Y | W.Reg A Y} := by
  refine ⟨Visible.mem_closure, fun h => ⟨⟨?_,?_⟩, h⟩⟩
  · obtain ⟨_, hy⟩ := Set.nonempty_of_mem h |>.of_closure
    exact (show W.Reg A _ from hy).bundle
  · have hsub : {Y | W.Reg A Y} ⊆ Set.Iic (W.η.ob A).full := fun _ hy => hy.le
    exact (isClosed_Iic.closure_subset_iff.mpr hsub) h

theorem closure_reg (W : Coh) (A) :
    closure {Y | W.Reg A Y} = {Y | W.Visible A Y} :=
  Set.ext (fun _ => visible_iff.symm)

theorem isClosed_visible (W : Coh) (A) :
    IsClosed {Y | W.Visible A Y} :=
  W.closure_reg A ▸ isClosed_closure

theorem Host.visible [W.Dense] (h : W.Host A X) : W.Visible A X := Dense.visible h

theorem dense_iff (W : Coh) :
    W.Dense ↔ ∀ ⦃A⦄, W.Bundle A →
      closure {Y | W.Reg A Y} = Set.Iic (W.η.ob A).full := by
  constructor
  · intro _ A a
    rw [W.closure_reg]
    exact Set.ext (fun _ => ⟨fun v => (Visible.toHost v).le, fun l => Host.visible ⟨a,l⟩⟩)
  · intro h
    constructor
    intro A X x
    rw [visible_iff,h x.bundle]
    exact x.le

namespace Visible

theorem induction {P : W.G.Cut → Prop} (h : W.Visible A X)
    (c : IsClosed {Y | P Y}) (b : ∀ Y, W.Reg A Y → P Y) : P X :=
  c.closure_subset_iff.mpr (fun _ hy => b _ hy) h.mem_closure

theorem approx (h : W.Visible A X) :
    ∃ v : ℕ → W.G.Cut, (∀ n, W.Reg A (v n)) ∧ Tendsto v atTop (𝓝 X) :=
  mem_closure_iff_seq_limit.mp h.mem_closure

theorem exists_dist_lt (h : W.Visible A X) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y, W.Reg A Y ∧ dist X Y < ε :=
  Metric.mem_closure_iff.mp h.mem_closure ε hε

theorem unary {F : W.G.Cut → W.G.Cut} (h : W.Visible A X) (c : Continuous F)
    (r : ∀ ⦃U⦄, W.Reg A U → W.Reg B (F U)) : W.Visible B (F X) :=
  h.induction ((W.isClosed_visible B).preimage c) (fun _ u => (r u).visible)

theorem binary {F : W.G.Cut → W.G.Cut → W.G.Cut}
    (h : W.Visible A X) (k : W.Visible B Y) (c : Continuous (Function.uncurry F))
    (r : ∀ ⦃U V⦄, W.Reg A U → W.Reg B V → W.Reg C (F U V)) :
    W.Visible C (F X Y) := by
  obtain ⟨u,hu,tu⟩ := h.approx
  obtain ⟨v,hv,tv⟩ := k.approx
  exact visible_iff.mpr (mem_closure_iff_seq_limit.mpr
    ⟨fun n => F (u n) (v n), fun n => r (hu n) (hv n),
     (c.tendsto (X,Y)).comp (tu.prodMk_nhds tv)⟩)

theorem sup (h : W.Visible A X) (k : W.Visible A Y) : W.Visible A (X ⊔ Y) :=
  h.binary k (continuous_fst.sup continuous_snd) (fun _ _ => Reg.sup)

theorem inf (h : W.Visible A X) (k : W.Visible A Y) : W.Visible A (X ⊓ Y) :=
  h.binary k (continuous_fst.inf continuous_snd) (fun _ _ => Reg.inf)

variable [W.Strict]

theorem mul (h : W.Visible A X) (k : W.Visible B Y) :
    W.Visible (A * B) (X * Y) :=
  h.binary k continuous_mul (fun _ _ => Reg.mul)

end Visible

section
variable [W.Strict] {f : W.G.Arr}

theorem Rational.visible_map (h : W.Rational A B f) (x : W.Visible A X) :
    W.Visible B (f.map X) :=
  x.unary f.continuous_map (fun _ => h.reg_map)

theorem Rational.visible_comap (h : W.Rational A B f) (y : W.Visible B Y) :
    W.Visible A (f.comap Y) :=
  y.unary f.continuous_comap (fun _ => h.reg_comap)

theorem Integral.visible_map (h : W.Integral A B f) (x : W.Visible A X) :
    W.Visible B (f.map X) := h.rational.visible_map x

theorem Integral.visible_comap (h : W.Integral A B f) (y : W.Visible B Y) :
    W.Visible A (f.comap Y) := h.rational.visible_comap y

theorem Visible.box (h : W.Visible A X) (k : W.Visible B Y) :
    W.Visible ((HasPlus.plus (A) (B))) ((W.η.ob A).box (W.η.ob B) X Y) :=
  ((W.integral_inl h.bundle k.bundle).visible_map h).sup
    ((W.integral_inr h.bundle k.bundle).visible_map k)

 
theorem visible_map (on : (Arr.On (f) (W.η.ob A) (W.η.ob B)))
    (g : W.Visible ((HasPlus.plus (A) (B))) f.graph) (x : W.Visible A X) :
    W.Visible B (f.map X) := by
  have b : W.Bundle B := (W.bundle_plus.mp g.bundle).2
  rw [f.map_via_graph,on.src,on.tgt]
  exact (W.integral_snd x.bundle b).visible_map
    (g.inf ((W.integral_fst x.bundle b).visible_comap x))

theorem visible_comap (on : (Arr.On (f) (W.η.ob A) (W.η.ob B)))
    (g : W.Visible ((HasPlus.plus (A) (B))) f.graph) (y : W.Visible B Y) :
    W.Visible A (f.comap Y) := by
  have a := (W.bundle_plus.mp g.bundle).1
  rw [f.comap_via_graph,on.src,on.tgt]
  exact (W.integral_fst a y.bundle).visible_map
    (g.inf ((W.integral_snd a y.bundle).visible_comap y))

end

 

variable (W) [W.Metric]

theorem isClosed_deg (A) :
    IsClosed {p : W.G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1} := by
  by_cases a : W.Bundle A
  · exact Metric.closed a
  have : ∀ X, ¬ W.Reg A X := fun _ h => a h.bundle
  simp [this]

theorem isClosed_deg_ge (A) (r) :
    IsClosed {X | W.Reg A X ∧ r ≤ W.deg A X} :=
  (W.isClosed_deg A).preimage (continuous_id.prodMk continuous_const)

theorem reg_of_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → W.G.Cut} (t : Tendsto u l (𝓝 X))
    (r : ℝ) (h : ∀ᶠ i in l, W.Reg A (u i) ∧ r ≤ W.deg A (u i)) :
    W.Reg A X ∧ r ≤ W.deg A X :=
  (W.isClosed_deg_ge A r).mem_of_tendsto t h

theorem isClosed_pole (A B) :
    IsClosed {p : W.G.Arr × ℝ | W.Rational A B p.1 ∧ W.pole A B p.1 ≤ p.2} := by
  have c := ((Arr.isClosed_on (W.η.ob A) (W.η.ob B)).preimage continuous_fst).inter
    ((W.isClosed_deg ((HasPlus.plus (A) (B)))).preimage ((Arr.continuous_graph.comp continuous_fst).prodMk
      ((continuous_const (y := W.d A)).sub continuous_snd)))
  refine Eq.mp (congrArg IsClosed (Set.ext (fun p => ?_))) c
  change (((Arr.On (_) (_) (_))) ∧ W.Reg _ p.1.graph ∧ W.d A - p.2 ≤ _) ↔
    (W.Rational A B p.1 ∧ W.pole A B p.1 ≤ p.2)
  rw [pole, sub_le_comm]
  exact ⟨fun ⟨on,g,le⟩ => ⟨⟨g.left,g.right,on,g⟩,le⟩,fun ⟨h,le⟩ => ⟨h.on,h.graph,le⟩⟩

theorem isClosed_pole_le (A B) (r) :
    IsClosed {f | W.Rational A B f ∧ W.pole A B f ≤ r} :=
  (W.isClosed_pole A B).preimage (continuous_id.prodMk continuous_const)

theorem isClosed_integral [W.Strict] (A B) : IsClosed {f | W.Integral A B f} := by
  refine Eq.mp (congrArg IsClosed (Set.ext (fun _ => ?_))) (W.isClosed_pole_le A B 0)
  change (W.Rational A B _ ∧ _) ↔ W.Integral A B _
  exact ⟨fun ⟨h,le⟩ => h.pole_le_iff.mp le,fun i => ⟨i.rational,i.pole_zero.le⟩⟩

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Saturation --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} {A B : W.C.Ob}

section Generic

@[simp] theorem cyl_bot_left (A B : W.C.Ob) (Y : W.G.Cut) :
    W.cyl A B ⊥ Y = (W.η.ob A).full * Y :=
  Ob.cross_bot_left ..

@[simp] theorem cyl_bot_right (A B : W.C.Ob) (X : W.G.Cut) :
    W.cyl A B X ⊥ = X * (W.η.ob B).full :=
  Ob.cross_bot_right ..

theorem cyl_mono (A B : W.C.Ob) {X X' Y Y' : W.G.Cut}
    (hx : X ≤ X') (hy : Y ≤ Y') : W.cyl A B X Y ≤ W.cyl A B X' Y' :=
  Ob.cross_mono _ _ hx hy

variable {X X' Y Y' : W.G.Cut}

theorem cyl_inf_left (hx : X ≤ (W.η.ob A).full) (hx' : X' ≤ (W.η.ob A).full)
    (hy : Y ≤ (W.η.ob B).full) :
    W.cyl A B (X ⊓ X') Y = W.cyl A B X Y ⊓ W.cyl A B X' Y :=
  Ob.cross_inf_left hx hx' hy

theorem cyl_inf_right (hx : X ≤ (W.η.ob A).full) (hy : Y ≤ (W.η.ob B).full)
    (hy' : Y' ≤ (W.η.ob B).full) :
    W.cyl A B X (Y ⊓ Y') = W.cyl A B X Y ⊓ W.cyl A B X Y' :=
  Ob.cross_inf_right hx hy hy'

theorem cyl_sup_sup (A B : W.C.Ob) (X X' Y Y' : W.G.Cut) :
    W.cyl A B (X ⊔ X') (Y ⊔ Y') = W.cyl A B X Y ⊔ W.cyl A B X' Y' :=
  Ob.cross_sup_sup ..

variable [W.Strict]

theorem cyl_assoc (A B C : W.C.Ob) (X Y Z : W.G.Cut) :
    W.cyl (A * B) C (W.cyl A B X Y) Z = W.cyl A (B * C) X (W.cyl B C Y Z) := by
  unfold cyl
  rw [W.η.ob_mulT, W.η.ob_mulT, Ob.cross_assoc]

theorem cyl_full_left (A : W.C.Ob) (hy : Y ≤ (W.η.ob B).full) :
    W.cyl A B (W.η.ob A).full Y = (W.η.ob (A * B)).full := by
  rw [W.η.ob_mulT]
  exact Ob.cross_full_left _ hy

theorem cyl_full_right (hx : X ≤ (W.η.ob A).full) (B : W.C.Ob) :
    W.cyl A B X (W.η.ob B).full = (W.η.ob (A * B)).full := by
  rw [W.η.ob_mulT]
  exact Ob.cross_full_right hx _

theorem cyl_comm (h : A.Apart B) (hx : X ≤ (W.η.ob A).full) (hy : Y ≤ (W.η.ob B).full) :
    W.cyl A B X Y = W.cyl B A Y X :=
  (W.η.apart_obT h).cross_comm hx hy

end Generic

section Integral
variable {S T U V : W.C.Cut}

 
theorem Saturated.cross (hU : W.Saturated A U) (hV : W.Saturated B V) :
    W.Saturated (A * B) (A.cross B U V) := by
  have ker := (hU.bundle.mul hV.bundle).saturated_ker
    (show (Arr.On (A.proj U * B.proj V) (A * B) (A.quot U * B.quot V)) by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rwa [(A.epi_proj U).ker_mul (B.epi_proj V), Ob.src_proj, Ob.src_proj,
       Ob.ker_proj hU.le, Ob.ker_proj hV.le] at ker

theorem Saturated.cross_inf_rectangle
    (hS : W.Saturated A S) (hT : W.Saturated B T) (hu : U ≤ S) (hv : V ≤ T) :
    A.cross B U V ⊓ (S * T) = U * T ⊔ S * V := by
  rw [Ob.cross, ← hS.exchange hT.le, ← inf_assoc,
      sup_inf_assoc_of_le _ (mul_le_mul_left hu _),
      inf_comm (A.full * V), hS.exchange (hv.trans hT.le),
      inf_comm, ← inf_sup_assoc_of_le _ (mul_le_mul' hS.le hv),
      inf_comm, hT.exchange' (hu.trans hS.le)]

theorem Saturated.bend
    (hU : W.Saturated A U) (hS : W.Saturated A S) (hu : U ≤ S)
    (hV : W.Saturated B V) (hT : W.Saturated B T) (hv : V ≤ T)
    (a : W.Bundle A) (b : W.Bundle B) :
    W.Saturated (A * B) (U * T ⊔ S * V) :=
  hS.cross_inf_rectangle hT hu hv ▸ (hU.cross hV).inf (hS.mul hT a b)

theorem Saturated.inf_bend (hU : W.Saturated A U)
    (hu : U ≤ S) (hS : S ≤ A.full) (hv : V ≤ T) (hT : T ≤ B.full) :
    U * T ⊓ S * V = U * V := by
  apply le_antisymm
  · exact (inf_le_inf (mul_le_mul_right hT _) (mul_le_mul_left hS _)).trans
      (hU.exchange (hv.trans hT)).le
  · exact le_inf (mul_le_mul_right hv _) (mul_le_mul_left hu _)

end Integral

variable [W.Strict] {X Y S T : W.G.Cut}

theorem cyl_le (hx : X ≤ (W.η.ob A).full) (hy : Y ≤ (W.η.ob B).full) :
    W.cyl A B X Y ≤ (W.η.ob (A * B)).full := by
  rw [W.η.ob_mulT]
  exact Ob.cross_le_full hx hy

theorem Host.cyl (hx : W.Host A X) (hy : W.Host B Y) :
    W.Host (A * B) (W.cyl A B X Y) :=
  ⟨hx.bundle.mul hy.bundle, cyl_le hx.le hy.le⟩

namespace Reg

theorem cyl (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.Reg (A * B) (W.cyl A B X Y) :=
  (hx.mul hy.bundle.reg_full).sup (hx.bundle.reg_full.mul hy)

theorem sat_bend (hx : W.Reg A X) (hS : W.Reg A S) (hu : X ≤ S)
    (hy : W.Reg B Y) (hT : W.Reg B T) (hv : Y ≤ T) :
    W.sat (A * B) (X * T ⊔ S * Y) =
      W.sat A X * W.sat B T ⊔ W.sat A S * W.sat B Y := by
  apply (hx.saturated.bend hS.saturated (hx.sat_mono hS hu)
      hy.saturated hT.saturated (hy.sat_mono hT hv) hx.bundle hy.bundle).sat_eq
  rw [W.η.cut_sup, hx.eta_mul_sat hT, hS.eta_mul_sat hy]

theorem deg_bend (hx : W.Reg A X) (hS : W.Reg A S) (hu : X ≤ S)
    (hy : W.Reg B Y) (hT : W.Reg B T) (hv : Y ≤ T) :
    W.deg (A * B) (X * T ⊔ S * Y) =
      W.deg (A * B) (X * T) + W.deg (A * B) (S * Y) - W.deg (A * B) (X * Y) := by
  unfold deg
  rw [hx.sat_bend hS hu hy hT hv, hx.sat_mul hT, hS.sat_mul hy, hx.sat_mul hy,
      eq_sub_iff_add_eq, add_comm]
  rw [← hx.saturated.inf_bend (hx.sat_mono hS hu) hS.saturated.le
      (hy.sat_mono hT hv) hT.saturated.le]
  exact W.charge.val ..

theorem sat_cyl (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.sat (A * B) (W.cyl A B X Y) = A.cross B (W.sat A X) (W.sat B Y) := by
  rw [Coh.cyl, Ob.cross, hx.sat_bend hx.bundle.reg_full hx.le hy hy.bundle.reg_full hy.le,
      W.sat_full, W.sat_full, Ob.cross]

theorem deg_cyl (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.deg (A * B) (W.cyl A B X Y) =
      W.deg A X * (W.r B - len Y) + (W.r A - len X) * W.deg B Y
      + W.d A * len Y + len X * W.d B := by
  rw [Coh.cyl, Ob.cross, hx.deg_bend hx.bundle.reg_full hx.le hy hy.bundle.reg_full hy.le,
      hx.deg_mul_full hy.bundle, hy.deg_full_mul hx.bundle, hx.deg_mul hy]
  ring

end Reg

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Shift --- -/
namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob

variable {W : Coh} (v : W.Place) (s t : ℝ)
variable {A B : W.C.Ob} {f g : W.C.Arr} {U V : W.C.Cut}

@[simp] theorem shift_one : v.shift t 1 = v.line t := mul_one _

@[simp] theorem shift_line : v.shift s (v.line t) = v.line (s+t) :=
  (v.add ..).symm

@[simp] theorem bundle_line : W.Bundle (v.line t) := (v.isLine _).bundle

@[simp] theorem eta_line : W.η.ob (v.line t) = 1 := (v.isLine _).eta

 

@[simp] theorem shift_zero (A) : v.shift 0 A = A := by
  rw [shift, v.zero, one_mul]

theorem shift_add (A) :
    v.shift (s+t) A = v.shift s (v.shift t A) := by
  rw [shift, v.add, mul_assoc]; rfl

@[simp] theorem shift_neg_shift (A) :
    v.shift (-t) (v.shift t A) = A := by
  rw [← shift_add, neg_add_cancel, shift_zero]

@[simp] theorem shift_shift_neg (A) :
    v.shift t (v.shift (-t) A) = A := by
  rw [← shift_add, add_neg_cancel, shift_zero]

theorem shift_injective : Function.Injective (v.shift t) :=
  Function.LeftInverse.injective (v.shift_neg_shift t)

@[simp] theorem shift_inj : v.shift t A = v.shift t B ↔ A = B :=
  (v.shift_injective _).eq_iff

theorem shift_mul (A B : W.C.Ob) :
    v.shift t (A * B) = v.shift t A * B :=
  (mul_assoc ..).symm

@[simp] theorem shiftArr_zero (f) : v.shiftArr 0 f = f := by
  rw [shiftArr, v.zero, id_one, one_mul]

theorem shiftArr_add (f) :
    v.shiftArr (s+t) f = v.shiftArr s (v.shiftArr t f) := by
  rw [shiftArr, v.add, id_mul, mul_assoc]; rfl

@[simp] theorem shiftArr_neg_shift (f) :
    v.shiftArr (-t) (v.shiftArr t f) = f := by
  rw [← shiftArr_add, neg_add_cancel, shiftArr_zero]

@[simp] theorem shiftArr_shift_neg (f) :
    v.shiftArr t (v.shiftArr (-t) f) = f := by
  rw [← shiftArr_add, add_neg_cancel, shiftArr_zero]

theorem shiftArr_injective : Function.Injective (v.shiftArr t) :=
  Function.LeftInverse.injective (v.shiftArr_neg_shift t)

@[simp] theorem shiftArr_inj : v.shiftArr t f = v.shiftArr t g ↔ f = g :=
  (v.shiftArr_injective _).eq_iff

theorem shiftArr_mul (f g : W.C.Arr) :
    v.shiftArr t (f * g) = v.shiftArr t f * g :=
  (mul_assoc ..).symm

@[simp] theorem shiftCut_zero (U) : v.shiftCut 0 U = U := by
  rw [shiftCut, v.zero, full_one, one_mul]

theorem shiftCut_add (U) :
    v.shiftCut (s+t) U = v.shiftCut s (v.shiftCut t U) := by
  rw [shiftCut, v.add, full_mul, mul_assoc]; rfl

@[simp] theorem shiftCut_neg_shift (U) :
    v.shiftCut (-t) (v.shiftCut t U) = U := by
  rw [← shiftCut_add, neg_add_cancel, shiftCut_zero]

@[simp] theorem shiftCut_shift_neg (U) :
    v.shiftCut t (v.shiftCut (-t) U) = U := by
  rw [← shiftCut_add, add_neg_cancel, shiftCut_zero]

theorem shiftCut_injective : Function.Injective (v.shiftCut t) :=
  Function.LeftInverse.injective (v.shiftCut_neg_shift t)

@[simp] theorem shiftCut_inj : v.shiftCut t U = v.shiftCut t V ↔ U = V :=
  (v.shiftCut_injective _).eq_iff

theorem shiftCut_mul (U V : W.C.Cut) :
    v.shiftCut t (U * V) = v.shiftCut t U * V :=
  (mul_assoc ..).symm

 

@[simp] theorem src_shiftArr (f) : (v.shiftArr t f).src = v.shift t f.src :=
  src_mul ..

@[simp] theorem tgt_shiftArr (f) : (v.shiftArr t f).tgt = v.shift t f.tgt :=
  tgt_mul ..

theorem shiftArr_on (hf : (Arr.On (f) (A) (B))) :
    (Arr.On (v.shiftArr t f) (v.shift t A) (v.shift t B)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem shiftCut_full (A : W.C.Ob) :
    v.shiftCut t A.full = (v.shift t A).full :=
  (full_mul ..).symm

theorem shiftCut_le_full (h : U ≤ A.full) :
    v.shiftCut t U ≤ (v.shift t A).full :=
  Cut.mul_le_full le_rfl h

@[simp] theorem bundle_shift :
    W.Bundle (v.shift t A) ↔ W.Bundle A := by
  refine ⟨fun h => ?_, fun h => (v.bundle_line t).mul h⟩
  rw [← v.shift_neg_shift t A]
  exact (v.bundle_line _).mul h

@[simp] theorem shift_zero_ob [W.Strict] : v.shift t 0 = 0 :=
  mul_zero _

 

@[simp] theorem shiftArr_id (A : W.C.Ob) :
    v.shiftArr t A.id = (v.shift t A).id :=
  (id_mul ..).symm

@[simp] theorem shiftArr_zero_arr (A B : W.C.Ob) :
    v.shiftArr t (A.zero B) = (v.shift t A).zero (v.shift t B) :=
  mul_zero_arr ..

theorem shiftArr_add_arr (e : f.Par g) :
    v.shiftArr t (f + g) = v.shiftArr t f + v.shiftArr t g :=
  mul_add_arr _ e

@[simp] theorem shiftArr_neg (f) :
    v.shiftArr t (-f) = -v.shiftArr t f :=
  mul_neg_arr ..

theorem shiftArr_comp (e : f.tgt = g.src) :
    v.shiftArr t ((Arr.comp (g) (f))) = (Arr.comp (v.shiftArr t g) (v.shiftArr t f)) :=
  id_mul_comp _ e

theorem shiftCut_mono : Monotone (v.shiftCut t) :=
  fun _ _ h => mul_le_mul_right h _

@[simp] theorem shiftCut_le_shiftCut :
    v.shiftCut t U ≤ v.shiftCut t V ↔ U ≤ V := by
  refine ⟨fun h => ?_, fun h => v.shiftCut_mono _ h⟩
  simpa only [shiftCut_neg_shift] using v.shiftCut_mono (-t) h

@[simp] theorem shiftCut_bot : v.shiftCut t ⊥ = ⊥ :=
  Cut.mul_bot_cut _

theorem shiftCut_sup (U V : W.C.Cut) :
    v.shiftCut t (U ⊔ V) = v.shiftCut t U ⊔ v.shiftCut t V :=
  Cut.mul_sup_cut ..

theorem shiftCut_inf (U V : W.C.Cut) :
    v.shiftCut t (U ⊓ V) = v.shiftCut t U ⊓ v.shiftCut t V := by
  apply le_antisymm
  · rw [le_inf_iff, shiftCut_le_shiftCut, shiftCut_le_shiftCut]
    exact ⟨inf_le_left, inf_le_right⟩
  rw [← v.shiftCut_le_shiftCut (-t), shiftCut_neg_shift, le_inf_iff,
    ← v.shiftCut_le_shiftCut t, shiftCut_shift_neg]
  refine ⟨inf_le_left, ?_⟩
  rw [← v.shiftCut_le_shiftCut t, shiftCut_shift_neg]
  exact inf_le_right

theorem shiftCut_map (f : W.C.Arr) (U : W.C.Cut) :
    v.shiftCut t (f.map U) = (v.shiftArr t f).map (v.shiftCut t U) := by
  rw [← map_inf_src (v.shiftArr ..), src_shiftArr, ← shiftCut_full, ← shiftCut_inf,
    ← map_inf_src f]
  exact (map_id_mul le_rfl inf_le_right).symm

private theorem shiftCut_comap_le (f : W.C.Arr) (U : W.C.Cut) :
    v.shiftCut t (f.comap U) ≤ (v.shiftArr t f).comap (v.shiftCut t U) := by
  rw [← map_le_iff_le_comap (by rw [v.src_shiftArr]; exact v.shiftCut_le_full _ (Arr.comap_le_full f U)), ← shiftCut_map, v.shiftCut_le_shiftCut t, map_comap]
  exact inf_le_right

theorem shiftCut_comap (f : W.C.Arr) (U : W.C.Cut) :
    v.shiftCut t (f.comap U) = (v.shiftArr t f).comap (v.shiftCut t U) := by
  apply le_antisymm (v.shiftCut_comap_le ..)
  rw [← v.shiftCut_le_shiftCut (-t), shiftCut_neg_shift]
  refine le_trans (v.shiftCut_comap_le ..) ?_
  rw [shiftArr_neg_shift, shiftCut_neg_shift]

theorem shiftCut_ker (f : W.C.Arr) :
    v.shiftCut t f.ker = (v.shiftArr t f).ker := by
  rw [← comap_bot, shiftCut_comap, shiftCut_bot, comap_bot]

theorem shiftCut_im (f : W.C.Arr) :
    v.shiftCut t f.im = (v.shiftArr t f).im := by
  rw [im, shiftCut_map, shiftCut_full, ← src_shiftArr]
  rfl

@[simp] theorem mono_shiftArr : (v.shiftArr t f).Mono ↔ f.Mono := by
  rw [Mono, ← shiftCut_ker, ← v.shiftCut_bot t, shiftCut_inj]
  rfl

@[simp] theorem epi_shiftArr : (v.shiftArr t f).Epi ↔ f.Epi := by
  rw [Epi, ← shiftCut_im, tgt_shiftArr, ← shiftCut_full, shiftCut_inj]
  rfl

@[simp] theorem iso_shiftArr : (v.shiftArr t f).Iso ↔ f.Iso :=
  ⟨fun h => ⟨(v.mono_shiftArr t).mp h.mono, (v.epi_shiftArr t).mp h.epi⟩,
    fun h => ⟨(v.mono_shiftArr t).mpr h.mono, (v.epi_shiftArr t).mpr h.epi⟩⟩

@[simp] theorem exact_shiftArr :
    Exact (v.shiftArr t f) (v.shiftArr t g) ↔ Exact f g := by
  constructor <;> rintro ⟨e, h⟩
  · rw [src_shiftArr, tgt_shiftArr, shift_inj] at e
    rw [← shiftCut_im, ← shiftCut_ker, shiftCut_inj] at h
    exact ⟨e, h⟩
  · refine ⟨by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), ?_⟩
    rw [← shiftCut_im, ← shiftCut_ker, h]

@[simp] theorem shortExact_shiftArr :
    ShortExact (v.shiftArr t f) (v.shiftArr t g) ↔ ShortExact f g :=
  ⟨fun h => ⟨(v.exact_shiftArr t).mp h.toExact, (v.mono_shiftArr t).mp h.mono,
      (v.epi_shiftArr t).mp h.epi⟩,
    fun h => ⟨(v.exact_shiftArr t).mpr h.toExact, (v.mono_shiftArr t).mpr h.mono,
      (v.epi_shiftArr t).mpr h.epi⟩⟩

 

section

 
def shiftMap : W.C.Map W.C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := v.shift t
  arr := v.shiftArr t
  src_arr := v.src_shiftArr t
  tgt_arr := v.tgt_shiftArr t
  arr_id' _ _ := shiftArr_id ..
  arr_add' _ _ e _ _ := v.shiftArr_add_arr t e
  arr_comp' _ _ e _ _ _ := v.shiftArr_comp t e

instance : (v.shiftMap t).Total := ⟨fun _ => trivial⟩

instance : (v.shiftMap t).PP where
  cut := v.shiftCut t
  bot := shiftCut_bot ..
  sup := v.shiftCut_sup t
  full _ _ := shiftCut_full ..
  inf _ _ _ _ _ _ := shiftCut_inf ..
  map _ _ _ _ _ := shiftCut_map ..
  comap _ _ _ _ _ := shiftCut_comap ..

end

theorem shiftMap_ob (A) : (v.shiftMap t).ob A = v.shift t A := rfl

theorem shiftMap_arr (f) : (v.shiftMap t).arr f = v.shiftArr t f := rfl

theorem shiftMap_cut (U) : (v.shiftMap t).cut U = v.shiftCut t U := rfl

instance : (v.shiftMap t).IsEquiv where
  le_of _ _ _ _ _ h := (v.shiftCut_le_shiftCut t).mp h
  cut_surj _ _ U h := by
    rw [shiftMap_ob] at h
    refine ⟨v.shiftCut (-t) U, ?_, shiftCut_shift_neg ..⟩
    simpa only [shift_neg_shift] using v.shiftCut_le_full (-t) h
  ess_surj A := by
    have e : (v.shiftMap t).ob (v.shift (-t) A) = A := shift_shift_neg ..
    exact ⟨⟨v.shift (-t) A, A, trivial, A.id, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), iso_id _⟩, rfl⟩

end Conjectures.Bsd.SeedC03.Coh.Place

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Twist --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Arr Ob Cut Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} (v : W.Place) (t : ℝ) {A B : W.C.Ob}

theorem Bundle.shift (a : W.Bundle A) : W.Bundle (v.shift t A) :=
  (v.bundle_shift t).mpr a

namespace Place

@[simp] theorem r_line : W.r (v.line t) = 1 :=
  (v.isLine t).r

@[simp] theorem r_shift (A) : W.r (v.shift t A) = W.r A :=
  (v.isLine t).r_mul _

@[simp] theorem tor_shift : W.Tor (v.shift t A) ↔ W.Tor A :=
  (v.isLine t).tor_mul

theorem d_shift (A) :
    W.d (v.shift t A) = W.d A + v.weight * t * W.r A := by
  rw [shift, (v.isLine t).d_mul, v.d_line]

theorem charge_shiftCut {U} (u : U ≤ A.full) :
    W.charge (v.shiftCut t U) =
      W.charge U + v.weight * t * len (W.η.cut U) := by
  rw [shiftCut, (v.isLine t).charge_full_mul u, v.d_line]

end Place

namespace Tor

theorem shift (a : W.Tor A) : W.Tor (v.shift t A) :=
  (v.tor_shift t).mpr a

theorem d_shift (a : W.Tor A) : W.d (v.shift t A) = W.d A := by
  rw [v.d_shift, a.r_eq, mul_zero, add_zero]

theorem charge_shiftCut (a : W.Tor A) {U} (u : U ≤ A.full) :
    W.charge (v.shiftCut t U) = W.charge U := by
  rw [v.charge_shiftCut t u, a.cut u]
  simp

end Tor

variable [W.Strict] {g : W.G.Arr}

theorem Integral.shift (h : W.Integral A B g) :
    W.Integral (v.shift t A) (v.shift t B) g :=
  (v.isLine t).integral h

theorem Isom.shift (h : W.Isom A B g) :
    W.Isom (v.shift t A) (v.shift t B) g :=
  (v.isLine t).isom h

theorem Below.shift (h : W.Below A B) :
    W.Below (v.shift t A) (v.shift t B) :=
  (v.isLine t).below h

namespace Place

theorem integral_shift :
    W.Integral (v.shift t A) (v.shift t B) g ↔ W.Integral A B g :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

theorem isom_shift :
    W.Isom (v.shift t A) (v.shift t B) g ↔ W.Isom A B g :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

theorem below_shift :
    W.Below (v.shift t A) (v.shift t B) ↔ W.Below A B :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

@[simp] theorem eta_shift (A) :
    W.η.ob (v.shift t A) = W.η.ob A :=
  (v.isLine t).eta_ob _

@[simp] theorem eta_shiftArr (f) :
    W.η.arr (v.shiftArr t f) = W.η.arr f :=
  (v.isLine t).eta_arr _

@[simp] theorem eta_shiftCut (U) :
    W.η.cut (v.shiftCut t U) = W.η.cut U :=
  (v.isLine t).eta_cut _

theorem lift_shift (A B g) :
    W.lift (v.shift t A) (v.shift t B) g = v.shiftArr t (W.lift A B g) := by
  by_cases h : W.Integral A B g
  · exact (v.isLine t).lift_mul h
  rw [lift, dite_eq_right (mt (v.integral_shift t).mp h), lift, dite_eq_right h, shiftArr_zero_arr]

theorem incl_shift (A B) :
    W.incl (v.shift t A) (v.shift t B) = v.shiftArr t (W.incl A B) := by
  rw [incl, incl, eta_shift, lift_shift]

theorem roof_shift (A) :
    W.roof (v.shift t A) = v.shiftArr t (W.roof A) :=
  (v.isLine t).roof_mul A

theorem central_line : (v.line t).Central :=
  (v.isLine t).central

theorem shift_eq_right (X) : v.shift t X = X * (v.line t) :=
  (v.central_line t).mul_comm X

theorem mul_shift (X Y : W.C.Ob) :
    v.shift t (X * Y) = X * v.shift t Y := by
  rw [shift_eq_right, shift_eq_right, mul_assoc]

theorem shiftArr_eq_right (X) : v.shiftArr t X = X * (v.line t).id :=
  (v.central_line t).id_comm X

theorem mul_shiftArr (X Y : W.C.Arr) :
    v.shiftArr t (X * Y) = X * v.shiftArr t Y := by
  rw [shiftArr_eq_right, shiftArr_eq_right, mul_assoc]

theorem shiftCut_eq_right (X) : v.shiftCut t X = X * (v.line t).full :=
  (v.central_line t).full_comm X

theorem mul_shiftCut (X Y : W.C.Cut) :
    v.shiftCut t (X * Y) = X * v.shiftCut t Y := by
  rw [shiftCut_eq_right, shiftCut_eq_right, mul_assoc]

theorem shift_comm (w : W.Place) (s) (X) :
    v.shift t (w.shift s X) = w.shift s (v.shift t X) := by
  rw [w.shift_eq_right, shift_mul, w.shift_eq_right]

theorem shift_mul_shift (s) (X Y : W.C.Ob) :
    v.shift t X * v.shift s Y = v.shift (t+s) (X * Y) := by
  rw [← shift_mul, ← mul_shift, ← shift_add]

theorem shiftArr_comm (w : W.Place) (s) (X) :
    v.shiftArr t (w.shiftArr s X) = w.shiftArr s (v.shiftArr t X) := by
  rw [w.shiftArr_eq_right, shiftArr_mul, w.shiftArr_eq_right]

theorem shiftArr_mul_shiftArr (s) (X Y : W.C.Arr) :
    v.shiftArr t X * v.shiftArr s Y = v.shiftArr (t+s) (X * Y) := by
  rw [← shiftArr_mul, ← mul_shiftArr, ← shiftArr_add]

theorem shiftCut_comm (w : W.Place) (s) (X) :
    v.shiftCut t (w.shiftCut s X) = w.shiftCut s (v.shiftCut t X) := by
  rw [w.shiftCut_eq_right, shiftCut_mul, w.shiftCut_eq_right]

theorem shiftCut_mul_shiftCut (s) (X Y : W.C.Cut) :
    v.shiftCut t X * v.shiftCut s Y = v.shiftCut (t+s) (X * Y) := by
  rw [← shiftCut_mul, ← mul_shiftCut, ← shiftCut_add]

theorem swap_shift_left (X Y) :
    (v.shift t X).swap Y = v.shiftArr t (X.swap Y) :=
  (v.central_line t).swap_mul_left ..

theorem swap_shift_right (X Y : W.C.Ob) :
    X.swap (v.shift t Y) = v.shiftArr t (X.swap Y) :=
  (v.central_line t).swap_mul_right ..

theorem apart_shift_left : (v.shift t A).Apart B ↔ A.Apart B := by
  rw [Apart, swap_shift_left, ← shift_mul, ← shiftArr_id, shiftArr_inj]
  rfl

theorem apart_shift_right : A.Apart (v.shift t B) ↔ A.Apart B := by
  rw [apart_comm, apart_shift_left, apart_comm]

end Place

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Step --- -/
namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob

variable {W : Coh} [W.Strict] (v : W.Place)
variable (s t h : ℝ) {A B : W.C.Ob}

 

@[simp] theorem src_step (A) : (v.step s t A).src = v.shift s A := by
  rw [step, shift, src_mul, W.src_incl_bundle, src_id]

@[simp] theorem tgt_step (A) : (v.step s t A).tgt = v.shift t A := by
  rw [step, shift, tgt_mul, W.tgt_incl_bundle, tgt_id]

theorem step_on (A) : (Arr.On (v.step s t A) (v.shift s A) (v.shift t A)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem incoming_eq (A) :
    v.incoming h A = v.step (-h) 0 A := by
  rw [step, v.zero]; rfl

theorem outgoing_eq (A) :
    v.outgoing h A = v.step 0 h A := by
  rw [step, v.zero]; rfl

@[simp] theorem src_incoming (A) : (v.incoming h A).src = v.shift (-h) A := by
  rw [incoming_eq]; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem tgt_incoming (A) : (v.incoming h A).tgt = A := by
  rw [incoming_eq]; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem incoming_on (A) : (Arr.On (v.incoming h A) (v.shift (-h) A) (A)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem src_outgoing (A) : (v.outgoing h A).src = A := by
  rw [outgoing_eq]; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem tgt_outgoing (A) : (v.outgoing h A).tgt = v.shift h A := by
  rw [outgoing_eq]; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem outgoing_on (A) : (Arr.On (v.outgoing h A) (A) (v.shift h A)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

 

@[simp] theorem step_self (A) :
    v.step s s A = (v.shift s A).id := by
  rw [step, W.incl_self (v.bundle_line _), shift, id_mul]

@[simp] theorem incoming_zero (A) :
    v.incoming 0 A = A.id := by rw [incoming_eq, neg_zero, step_self, shift_zero]

@[simp] theorem outgoing_zero (A) :
    v.outgoing 0 A = A.id := by rw [outgoing_eq, step_self, shift_zero]

theorem step_nat {f} (hf : (Arr.On (f) (A) (B))) :
    (Arr.comp (v.step s t B) (v.shiftArr s f)) = (Arr.comp (v.shiftArr t f) (v.step s t A)) := by
  focus (rewrite [step, step, shiftArr, shiftArr, ← comp_mul_comp, ← comp_mul_comp,
    comp_id, id_comp, id_comp, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem incoming_nat {f} (hf : (Arr.On (f) (A) (B))) :
    (Arr.comp (v.incoming h B) (v.shiftArr (-h) f)) = (Arr.comp (f) (v.incoming h A)) := by
  rw [incoming_eq, incoming_eq, v.step_nat _ _ hf, shiftArr_zero]

theorem outgoing_nat {f} (hf : (Arr.On (f) (A) (B))) :
    (Arr.comp (v.outgoing h B) (f)) = (Arr.comp (v.shiftArr h f) (v.outgoing h A)) := by
  rw [outgoing_eq, outgoing_eq, ← v.step_nat _ _ hf, shiftArr_zero]

theorem shiftArr_step (A) :
    v.shiftArr h (v.step s t A) = v.step (h+s) (h+t) A := by
  rw [step, step, shiftArr_mul, ← v.incl_shift, shift_line, shift_line]

theorem step_mul (A B : W.C.Ob) :
    v.step s t (A * B) = v.step s t A * B.id := by
  rw [step, id_mul, ← mul_assoc]
  rfl

theorem mul_step (A B : W.C.Ob) :
    v.step s t (A * B) = A.id * v.step s t B := by
  rw [step, step, id_mul, ← mul_assoc, ← mul_assoc,
      (W.incl_bundle_on ..).mul_comm (v.central_line s) (v.central_line t) A.id]

theorem step_shift (w : W.Place) (h) (A) :
    v.step s t (w.shift h A) = w.shiftArr h (v.step s t A) :=
  v.mul_step s t _ _

theorem incoming_mul (A B : W.C.Ob) :
    v.incoming h (A * B) = v.incoming h A * B.id := by
  rw [incoming_eq, step_mul, incoming_eq]

theorem mul_incoming (A B : W.C.Ob) :
    v.incoming h (A * B) = A.id * v.incoming h B := by
  rw [incoming_eq, mul_step, incoming_eq]

theorem incoming_shift (w : W.Place) (k) (A) :
    v.incoming h (w.shift k A) = w.shiftArr k (v.incoming h A) :=
  v.mul_incoming h _ _

theorem outgoing_mul (A B : W.C.Ob) :
    v.outgoing h (A * B) = v.outgoing h A * B.id := by
  rw [outgoing_eq, step_mul, outgoing_eq]

theorem mul_outgoing (A B : W.C.Ob) :
    v.outgoing h (A * B) = A.id * v.outgoing h B := by
  rw [outgoing_eq, mul_step, outgoing_eq]

theorem outgoing_shift (w : W.Place) (k) (A) :
    v.outgoing h (w.shift k A) = w.shiftArr k (v.outgoing h A) :=
  v.mul_outgoing h _ _

theorem shiftArr_incoming (A) :
    v.shiftArr s (v.incoming h A) = v.step (s-h) s A := by
  rw [incoming_eq, shiftArr_step, add_zero, sub_eq_add_neg]

theorem shiftArr_outgoing (A) :
    v.shiftArr s (v.outgoing h A) = v.step s (s+h) A := by
  rw [outgoing_eq, shiftArr_step, add_zero]

theorem outgoing_eq_shiftArr (A) :
    v.outgoing h A = v.shiftArr h (v.incoming h A) := by
  rw [outgoing_eq, shiftArr_incoming, sub_self]

theorem step_eq_incoming (A) :
    v.step s t A = v.incoming (t-s) (v.shift t A) := by
  rw [incoming_shift, shiftArr_incoming, sub_sub_cancel]

theorem step_eq_outgoing (A) :
    v.step s t A = v.outgoing (t-s) (v.shift s A) := by
  rw [outgoing_shift, shiftArr_outgoing, add_sub_cancel]

theorem below_line_neg {h} (p : 0 ≤ h) : W.Below (v.line (-h)) 1 := by
  rw [← v.zero]
  exact v.mono (neg_nonpos.mpr p)

theorem below_line_pos {h} (p : 0 ≤ h) : W.Below 1 (v.line h) := by
  rw [← v.zero]
  exact v.mono p

theorem step_one :
    v.step s t 1 = W.incl (v.line s) (v.line t) := by
  rw [step, id_one, mul_one]

theorem incoming_one :
    v.incoming h 1 = W.incl (v.line (-h)) 1 := by
  rw [incoming, id_one, mul_one]

theorem outgoing_one :
    v.outgoing h 1 = W.incl 1 (v.line h) := by
  rw [outgoing, id_one, mul_one]

variable {s t h}

 

theorem step_comp (p : s ≤ t) {u} (q : t ≤ u) (A) :
    (Arr.comp (v.step t u A) (v.step s t A)) = v.step s u A := by
  focus (rewrite [step, step, step, ← comp_mul_comp, (v.mono q).incl_incl (v.mono p), comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem incoming_add (p : 0 ≤ h) {k} (q : 0 ≤ k) (A) :
    v.incoming (h+k) A = (Arr.comp (v.incoming h A) (v.shiftArr (-h) (v.incoming k A))) := by
  rw [shiftArr_incoming, incoming_eq, incoming_eq,
      step_comp v (sub_le_self _ q) (neg_nonpos.mpr p),
      neg_add, sub_eq_add_neg]

theorem outgoing_add (p : 0 ≤ h) {k} (q : 0 ≤ k) (A) :
    v.outgoing (h+k) A = (Arr.comp (v.shiftArr h (v.outgoing k A)) (v.outgoing h A)) := by
  rw [shiftArr_outgoing, outgoing_eq, outgoing_eq, step_comp v p (le_add_of_nonneg_right q)]

theorem eta_step (p : s ≤ t) (A) :
    W.η.arr (v.step s t A) = (W.η.ob A).id := by
  focus (rewrite [step, W.η.arr_mul, (v.mono p).eta_incl, W.η.arr_idT,
      eta_line, id_one, one_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem eta_incoming (p : 0 ≤ h) (A) :
    W.η.arr (v.incoming h A) = (W.η.ob A).id := by
  rw [incoming_eq, v.eta_step (neg_nonpos.mpr p)]

theorem eta_outgoing (p : 0 ≤ h) (A) :
    W.η.arr (v.outgoing h A) = (W.η.ob A).id := by
  rw [outgoing_eq, v.eta_step p]

theorem shift_mono (p : s ≤ t) (a : W.Bundle A) :
    W.Below (v.shift s A) (v.shift t A) :=
  (v.mono p).mul a.below

theorem step_eq_incl (p : s ≤ t) (a : W.Bundle A) :
    v.step s t A = W.incl (v.shift s A) (v.shift t A) := by
  rw [shift, shift, (v.mono p).incl_mul a.below, W.incl_self a]
  rfl

theorem below_incoming (p : 0 ≤ h) (a : W.Bundle A) :
    W.Below (v.shift (-h) A) A := by
  simpa only [shift_zero] using v.shift_mono (neg_nonpos.mpr p) a

theorem below_outgoing (p : 0 ≤ h) (a : W.Bundle A) :
    W.Below A (v.shift h A) := by
  simpa only [shift_zero] using v.shift_mono p a

theorem incoming_eq_incl (p : 0 ≤ h) (a : W.Bundle A) :
    v.incoming h A = W.incl (v.shift (-h) A) A := by
  rw [incoming_eq, v.step_eq_incl (neg_nonpos.mpr p) a, shift_zero]

theorem outgoing_eq_incl (p : 0 ≤ h) (a : W.Bundle A) :
    v.outgoing h A = W.incl A (v.shift h A) := by
  rw [outgoing_eq, v.step_eq_incl p a, shift_zero]

theorem mono_step (p : s ≤ t) (a : W.Bundle A) :
    (v.step s t A).Mono := by
  rw [v.step_eq_incl p a]
  exact (v.shift_mono p a).mono_incl

theorem mono_incoming (p : 0 ≤ h) (a : W.Bundle A) :
    (v.incoming h A).Mono := by
  rw [incoming_eq]
  exact v.mono_step (neg_nonpos.mpr p) a

theorem mono_outgoing (p : 0 ≤ h) (a : W.Bundle A) :
    (v.outgoing h A).Mono := by
  rw [outgoing_eq]
  exact v.mono_step p a

 

theorem line_le_line_iff : W.Below (v.line s) (v.line t) ↔ s ≤ t := by
  refine ⟨fun h => ?_, v.mono⟩
  have e := h.d_le
  rwa [v.d_line, v.d_line, mul_le_mul_iff_right₀ v.pos] at e

theorem step_eq_zero_of_lt (p : t < s) (A) :
    v.step s t A = (v.shift s A).zero (v.shift t A) := by
  rw [step, incl, lift, dite_eq_right, zero_mul_arr]
  · rw [shift, shift, src_id, tgt_id]
  exact fun h => p.not_ge (v.line_le_line_iff.mp ⟨h⟩)

theorem incoming_of_neg (p : h < 0) (A) :
    v.incoming h A = (v.shift (-h) A).zero A := by
  rw [incoming_eq, v.step_eq_zero_of_lt (neg_pos.mpr p), shift_zero]

end Conjectures.Bsd.SeedC03.Coh.Place

end
