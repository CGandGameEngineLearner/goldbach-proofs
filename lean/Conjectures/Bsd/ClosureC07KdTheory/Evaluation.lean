import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Faithful
import Conjectures.Bsd.ClosureC08PhasePriceTheory
import Conjectures.Bsd.ClosureP02EvalTheory.Law
import Conjectures.Bsd.ClosureP02EvalTheory.Specialization

/- SPDX-License-Identifier: Apache-2.0
   Compatibility version of the evaluation construction.
   Adapted from Conjectures.Bsd.ClosureP02EvalTheory in goldbach-proofs
   (revision cb6eeab66), copyright the respective contributors.
   Its original file notices are retained below.

   The original transport uses ClosureExportRadcomCatStackC, whose
   Link.cut_eq declaration clashes with the C08 optimizer. Here we use
   the common state, law and specialization modules directly and rebuild
   their connecting arguments under EvalReduction.Core.KdLocal. We use the
   optimizer's cut operations, explicit state lemmas and the unit swap
   identity in this environment. -/

/- Place transport from the verified sheet operations.
   Adapted in part from openai/math, BSD/RADCOM/C03/Loc/Places.lean,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Copyright OpenAI contributors. Apache License 2.0. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet.Map.Total
namespace EvalReduction.Core.KdLocal

variable {W V : Coh} {A B : W.C.Ob} {f g : W.C.Arr}

theorem lift_unique (hb : W.Bundle B) (hf : f.On A B) (hg : g.On A B)
    (e : W.η.arr f = W.η.arr g) : f = g := by
  have u : W.η.arr (f - g) = W.η.arr (g + -g) := by
    change W.η.arr (f + -g) = _
    rw [W.η.arr_add (show f.Par (-g) from hf.par hg.neg) (all _) (all _),
        W.η.arr_add (show g.Par (-g) from ⟨rfl,rfl⟩) (all _) (all _), e]
  rw [Arr.add_neg_arr, W.η.arr_zero (all _) (all _)] at u
  have hi : (f - g).im = ⊥ := by
    apply (W.bundle_iff B).mp hb
    · have ht : (f - g).tgt = B := hf.tgt
      exact ht ▸ (f - g).im_le_full
    · rw [W.η.cut_im (all _) (all _),u,Ob.im_zero]
  apply hf.ext hg
  intro x _
  have a := (f - g).apply_mem_im x
  rw [hi, Cut.mem_bot, Arr.sub_apply (hf.par hg)] at a
  exact sub_eq_zero.mp a

variable [W.Strict] [V.Strict] (F : W.Map V) {v : W.Place} {w : V.Place}

theorem ob_mul (X Y : W.C.Ob) : F.c.ob (X*Y) = F.c.ob X * F.c.ob Y := by
  have h : (F.c.split X Y).src = F.c.ob (X*Y) := (F.c.splits.split_on X Y).src
  rw [Sheet.Map.StrictMul.split_id X Y (all _) (all _)] at h
  exact h.symm

theorem arr_mul (i j : W.C.Arr) : F.c.arr (i*j) = F.c.arr i * F.c.arr j := by
  have e := Sheet.Map.Sym.natural (F := F.c) i j (all _) (all _) (all _) (all _)
  change (F.c.arr i * F.c.arr j).comp (F.c.split i.src j.src) =
    (F.c.split i.tgt j.tgt).comp (F.c.arr (i*j)) at e
  rw [Sheet.Map.StrictMul.split_id _ _ (all _) (all _),
    Sheet.Map.StrictMul.split_id _ _ (all _) (all _),
    Arr.comp_id (by rw [Tensor.src_mul,F.c.src_arr,F.c.src_arr]),
    Arr.id_comp (by rw [F.c.tgt_arr, Tensor.tgt_mul, ob_mul])] at e
  exact e.symm

theorem ob_sub {X : W.C.Ob} {U} (hu : U ≤ X.full) :
    F.c.ob (X.sub U) = (F.c.ob X).sub (F.c.cut U) := by
  change F.c.ob (X.incl U).src = _
  rw [← F.c.src_arr,Sheet.Map.StrictSub.incl _ _ (all _) (all _) hu]
  rfl

theorem ob_quot {X : W.C.Ob} {U} (hu : U ≤ X.full) :
    F.c.ob (X.quot U) = (F.c.ob X).quot (F.c.cut U) := by
  change F.c.ob (X.proj U).tgt = _
  rw [← F.c.tgt_arr,Sheet.Map.StrictQuot.proj _ _ (all _) (all _) hu]
  rfl

theorem rank_map (X : W.C.Ob) : V.r (F.c.ob X) = W.r X := by
  rw [Coh.r, F.eta_ob,F.rk]
  rfl

theorem reflect_bot {X : W.C.Ob} {U} (hu : U ≤ X.full) (e : F.c.cut U = ⊥) :
    U = ⊥ := by
  let Y := X.sub U
  have q : (F.c.ob Y).full = ⊥ := by
    rw [show Y = X.sub U from rfl,ob_sub F hu,e]
    let j := (F.c.ob X).incl ⊥
    have kj : j.ker = ⊥ := (F.c.ob X).mono_incl ⊥
    have ij : j.im = ⊥ := Ob.im_incl bot_le
    apply bot_unique
    intro x hx
    have k : j x = 0 := Cut.mem_bot.mp (ij ▸ j.apply_mem_im x)
    exact kj ▸ (show x ∈ j.ker from Arr.mem_ker.mpr ⟨hx,k⟩)
  have t : W.Tor Y := by
    change W.r Y = 0
    rw [← rank_map F, Coh.r, Ob.rk, ← V.η.cut_full (all _), q,V.η.cut_bot,Cut.len_bot]
  have d : W.d Y = 0 := by rw [← F.d, Coh.d, q,V.charge.zero]
  have y : Y.full = ⊥ := by
    by_contra ne
    exact d.not_gt (W.tor_pos t ne)
  have b : (X.incl U).src.full = ⊥ := y
  rw [← Ob.im_incl hu,Arr.im,b,Arr.map_bot]

variable {F} (p : F.Places v w)
include p

theorem weight_eq : w.weight = v.weight := by
  have e := F.d (v.line 1)
  rwa [p.line, w.d_line, v.d_line, mul_one, mul_one] at e

theorem one_eq : F.c.ob 1 = 1 := by simpa [v.zero,w.zero] using p.line 0

theorem incl_eq {s : ℝ} (hs : 0 ≤ s) :
    F.c.arr (W.incl (v.line (-s)) 1) = V.incl (w.line (-s)) 1 := by
  obtain ⟨a,b⟩ := ClosureP02DomChargeSpecAux.incl_spec (ClosureP02DomChargeSpecAux.below_tape v hs)
  obtain ⟨c,d⟩ := ClosureP02DomChargeSpecAux.incl_spec (ClosureP02DomChargeSpecAux.below_tape w hs)
  have hf := F.c.arr_on a
  rw [p.line,one_eq p] at hf
  apply lift_unique V.bundle_one hf c
  rw [F.eta_arr,b,F.g.arr_id (all _),d,← F.eta_ob,p.line]

theorem mapped_tape {s : ℝ} (hs : 0 ≤ s) : F.c.ob (v.tape s) = w.tape s := by
  have a := (ClosureP02DomChargeSpecAux.incl_spec (ClosureP02DomChargeSpecAux.below_tape v hs)).1
  have le := (W.incl (v.line (-s)) 1).im_le_full
  rw [a.tgt] at le
  rw [Coh.Place.tape,Coh.band,ob_quot F le,one_eq p,F.c.cut_im (all _) (all _),incl_eq p hs]
  rfl

theorem mapped_red {s : ℝ} (hs : 0 ≤ s) (X : W.C.Ob) :
    F.c.ob (v.red s X) = w.red s (F.c.ob X) := by
  rw [Coh.Place.red,ob_mul,mapped_tape p hs]
  rfl

theorem mapped_power {s : ℝ} (hs : 0 ≤ s) (X : W.C.Ob) :
    F.c.cut (v.power s X) = w.power s (F.c.ob X) := by
  rw [Coh.Place.power,F.c.cut_im (all _) (all _),Coh.Place.incoming,arr_mul,
    incl_eq p hs,F.c.arr_id (all _)]
  rfl

omit p [W.Strict] in
theorem power_le {s : ℝ} (hs : 0 ≤ s) (v : W.Place) (X : W.C.Ob) :
    v.power s X ≤ X.full := by
  have a := (ClosureP02DomChargeSpecAux.incl_spec (ClosureP02DomChargeSpecAux.below_tape v hs)).1
  have le := (v.incoming s X).im_le_full
  rw [Coh.Place.incoming, Tensor.tgt_mul,a.tgt,Ob.tgt_id, one_mul] at le
  exact le

theorem mapped_killed {s : ℝ} {X : W.C.Ob} :
    w.Killed s (F.c.ob X) ↔ v.Killed s X := by
  constructor
  · intro h
    exact ⟨h.nonneg,reflect_bot F (power_le h.nonneg v X)
      ((mapped_power p h.nonneg X).trans h.power)⟩
  · intro h
    exact ⟨h.nonneg,by rw [← mapped_power p h.nonneg,h.power,F.c.cut_bot]⟩

theorem mapped_local {X : W.C.Ob} : w.Local (F.c.ob X) ↔ v.Local X :=
  exists_congr fun _ => mapped_killed p

end EvalReduction.Core.KdLocal
end

/- Adapted and modified from openai/math, BSD/RADCOM/C04/Eval/Law.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Reworked for the verified SeedC03 structures. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace EvalReduction.Core.KdLocal

namespace Space
open EvalReduction.Core.Space
open MeasureTheory Set Topology Sheet.Map.Total
variable {W : Coh} [W.Strict] {v : W.Place} [Layers v]
variable {V : Coh} [V.Strict] {w : V.Place} [Layers w]
  {F : W.Map V} (p : F.Places v w)

def pull (p : F.Places v w) (ω : Space w) : Space v where
  val X := ω.val (F.c.ob X)
  state := {
    nonneg := fun _ => ω.state.nonneg _
    off := fun _ nx => ω.state.off ((mapped_local p).not.mpr nx)
    add := by
      intro A X B ses hx
      obtain ⟨i,q,hi,hq,he⟩ := ses
      exact ω.state.add ⟨_,_,F.c.arr_on hi,F.c.arr_on hq,F.c.shortExact_arr he (all _) (all _) (all _)⟩ ((mapped_local p).mpr hx)
    bundle := by
      intro A X ha hx
      rw [ob_mul F, ω.state.bundle (F.bundle ha) ((mapped_local p).mpr hx), rank_map F]
    norm := by rw [mapped_tape p zero_le_one, ω.state.norm]
  }
  cross := by
    intro s X Y hs hx hy
    dsimp only
    rw [ob_mul F, ob_mul F, mapped_red p hs.le, mapped_red p hs.le,
      ob_sub F (power_le hs.le v Y), mapped_power p hs.le]
    exact ω.cross hs ((mapped_killed p).mpr hx) ((mapped_local p).mpr hy)

include p

theorem continuous_pull : Continuous (pull p) := by
  rw [embedding.continuous_iff]
  exact continuous_pi fun X => continuous_coord w (F.c.ob X)

theorem map_pull : (law w).map (pull p) = law v := by
  have c := continuous_pull p
  have : IsProbabilityMeasure ((law w).map (pull p)) :=
    (Measure.isProbabilityMeasure_map_iff c.measurable.aemeasurable).mpr inferInstance
  have : ((law w).map (pull p)).InnerRegular :=
    Measure.InnerRegular.map_of_continuous c
  refine eq_law _ ?_
  intro X hx
  rw [integral_map c.measurable.aemeasurable (continuous_coord v X).aestronglyMeasurable]
  change (∫ ω, ω.val (F.c.ob X) ∂law w) = _
  rw [avg, ordinary_eq ((mapped_local p).mpr hx), ordinary_eq hx, weight_eq p, F.d]

theorem mapsTo_pull : MapsTo (pull p) (law w).support (law v).support := by
  have c := continuous_pull p
  have cl := (law v).isClosed_support
  change (law w).support ⊆ pull p ⁻¹' (law v).support
  refine Measure.support_subset_of_isClosed (cl.preimage c) ?_
  rw [mem_ae_iff, ← preimage_compl, ← Measure.map_apply c.measurable
    cl.measurableSet.compl, map_pull]
  exact conull v

def restrict (ω : Ω w) : Ω v :=
  ⟨pull p ω.1, mapsTo_pull p ω.2⟩

theorem continuous_restrict : Continuous (restrict p) :=
  ((continuous_pull p).comp continuous_subtype_val).subtype_mk _

theorem map_restrict : (prob w).map (restrict p) = prob v := by
  apply (MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe (continuous_restrict p).measurable]
  change (prob w).map (pull p ∘ Subtype.val) = _
  rw [← Measure.map_map (continuous_pull p).measurable measurable_subtype_coe,
    map_prob, map_prob, map_pull]

theorem surjective_restrict : Function.Surjective (restrict p) := by
  have := compact w
  have op := (isCompact_range (continuous_restrict p)).isClosed.isOpen_compl
  intro x
  change x ∈ Set.range (restrict p)
  by_contra hx
  have pos := op.measure_pos (prob v) ⟨x,hx⟩
  rw [← map_restrict p, Measure.map_apply (continuous_restrict p).measurable op.measurableSet,
    Set.preimage_compl, Set.preimage_range, Set.compl_univ, measure_empty] at pos
  exact lt_irrefl _ pos


end Space

end EvalReduction.Core.KdLocal
end

/- Regular specialization by the two quotient sequences and the braid.
   The charge product formula is recovered by integration. -/
noncomputable section
open MeasureTheory Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open ClosureP02DomChargeSpecAux
namespace EvalReduction.Core.KdLocal

variable {W : Coh} {v : W.Place} {A B : W.C.Ob} {R : W.G.Cut} {s : ℝ}

theorem regular_le (v : W.Place) (hs : 0 ≤ s) (ha : W.Reg A R) :
    v.spec s A R ≤ (v.red s A).full := by
  rw [v.spec_reg hs ha,Coh.Place.red,Rectangle.full_mul]
  exact mul_le_mul_cut le_rfl (sat_spec ha).1.le

theorem dom_le (hs : 0 ≤ s) (ha : v.Dom A R) : v.spec s A R ≤ (v.red s A).full :=
  ha.ok.elim (fun e => e.spec_le hs ha.toHost) (regular_le v hs)

theorem prod_le {U V : W.C.Cut} (u : U ≤ A.full) (w : V ≤ B.full) :
    U*V ≤ (A*B).full := by
  rw [Rectangle.full_mul]
  exact mul_le_mul_cut u w

theorem swap_val (l : W.C.LocLen) {U V : W.C.Cut} (u : U ≤ A.full) (w : V ≤ B.full)
    (h : l.Local (A*B).full) : l (V*U) = l (U*V) := by
  have src : (A.swap B).src = A*B := (Tensor.braid_on A B).src
  have b := l.map (A.swap B) (h.of_le (prod_le u w)) (by rw [src]; exact prod_le u w)
  rw [Rectangle.map_swap u w,swap_ker,inf_bot_eq,l.zero,add_zero] at b
  exact b

theorem cut_quot_tensor (l : W.C.LocLen) {U : W.C.Cut} (u : U ≤ A.full)
    (h : l.Local (A*B).full) : l (U * B.full) + l.obj (A.quot U * B) = l.obj (A*B) := by
  have z : Exact (A.incl U) (A.proj U) :=
    ⟨(A.tgt_incl _).trans (A.src_proj _).symm,(Ob.im_incl u).trans (Ob.ker_proj u).symm⟩
  have k := (RightExact.exact B z (A.epi_proj U)).eq.symm
  have src : (A.proj U * B.id).src = A*B := by rw [Tensor.src_mul,Ob.src_proj,Ob.src_id]
  have tgt : (A.proj U * B.id).tgt = A.quot U*B := by rw [Tensor.tgt_mul,Ob.tgt_proj,Ob.tgt_id]
  have m : (A.incl U * B.id).im = U * B.full := by
    rw [Arr.im,Tensor.src_mul,Rectangle.full_mul,Rectangle.map_mul le_rfl le_rfl]
    exact congrArg₂ (· * ·) (Ob.im_incl u) (id_im B)
  have a := l.map (A.proj U * B.id) (U := (A.proj U * B.id).src.full)
    (by rw [src];exact h) le_rfl
  rw [inf_eq_right.mpr (Arr.ker_le_full _),k,m,Arr.map_full rfl,RightExact.epi B (A.epi_proj U),
    tgt,src,add_comm] at a
  exact a

variable [Layers v]

theorem reg_value (M : Model v) (x : M.Ω) (hs : 0 ≤ s) (ha : W.Reg A R) :
    M.L x (v.spec s A R) = s * len R := by
  obtain ⟨⟨u,b⟩,r⟩ := sat_spec ha
  have t := local_tape v hs
  have h := (M.local_full x _).mpr (Basics.mulL t A)
  have e := cut_quot_tensor (M.L x) u h
  have z := phi_quot (fun U => len (W.η.cut U)) (rho_map W.η) A (W.sat A R) u
  rw [rho_full,rho_full,r] at z
  rw [M.bundle_mul x b t, M.bundle_mul x ha.bundle t, M.tape x hs] at e
  rw [v.spec_reg hs ha]
  change M.L x ((v.tape s).full * W.sat A R) = _
  rw [swap_val (M.L x) u le_rfl h]
  linear_combination e - s * z

theorem red_zero (v : W.Place) [Layers v] (B : W.C.Ob) : (v.red 0 B).full = ⊥ := by
  rw [(Layers.kZero (v := v)).mp (Layers.kRed le_rfl B), Ob.full_zero]

theorem red_local (v : W.Place) [Layers v] (hs : 0 ≤ s) (X : W.C.Ob) :
    v.Local (v.red s X) := killedLocal (Layers.kRed hs X)

theorem geometry (M : Model v) : Geometry v where
  redZero := red_zero v
  localRed hs _ := red_local v hs _
  localSquare hs _ := Basics.mulR (red_local v hs _) _
  leSq hs h := prod_le (dom_le hs h) (dom_le hs h)
  ordinary := by
    intro s A R hs ha
    have h : v.Dom A R := ⟨ha.toHost,Or.inr ha⟩
    refine ⟨regular_le v hs ha,main_reg v A R s hs ha,?_⟩
    intro B U b u
    have e (x : M.Ω) : M.L x (v.spec s A R * U) = len R * M.L x U := by
      rw [M.rect x hs h b u,reg_value M x hs ha]
      rcases hs.eq_or_lt with z|p
      · subst s
        rw [red_zero v] at u
        rw [bot_unique u,(M.L x).zero,mul_zero,mul_zero,zero_div]
      · field_simp
    have a := M.average (Basics.mulR (red_local v hs A) (v.red s B)) (prod_le (dom_le hs h) u)
    simp_rw [e] at a
    rw [integral_const_mul,M.average (red_local v hs B) u,← mul_div_assoc] at a
    exact (div_left_inj' v.pos.ne').mp a.symm

end EvalReduction.Core.KdLocal
end

/- Adapted from openai/math, BSD/RADCOM/C04/Eval/Specialization.lean,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Copyright OpenAI contributors. Apache License 2.0.
   Reworked using the verified cut, object and map structures. -/
noncomputable section
open MeasureTheory Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace EvalReduction.Core.KdLocal

variable {W : Coh} {v : W.Place} {X : W.C.Ob} {U : W.C.Cut}

def total (L : W.C.Ob → ℝ) (U : W.C.Cut) := ∑ A ∈ U.support, L (A.sub U)

class CutLift {W : Coh} (v : W.Place) : Prop where
  extend {L : W.C.Ob → ℝ} : IsState v L → ∃ l : W.C.LocLen,
    (∀ X : W.C.Ob, l.Local X.full ↔ v.Local X) ∧ (∀ U, l U = total L U) ∧
    ∀ (X : W.C.Ob) (U), U ≤ X.full → l U = L (X.sub U)

class Rectangles {W : Coh} (v : W.Place) : Prop where
  rect {l : W.C.LocLen} : (∀ X : W.C.Ob, l.Local X.full ↔ v.Local X) →
    IsState v l.obj → v.Crosses l.obj → ∀ {s A R B U}, 0 ≤ s → v.Dom A R →
    W.Bundle B → U ≤ (v.red s B).full → l (v.spec s A R * U) = l (v.spec s A R) * l U / s

theorem sub_seq {C : Sheet} [C.Ab] (X : C.Ob) (U : C.Cut) :
    SES (X.sub U) X (X.quot U) :=
  ⟨_,_,X.incl_on U,X.proj_on U,⟨⟨(X.tgt_incl _).trans (X.src_proj _).symm,
    (X.im_incl_inf U).trans (X.ker_proj_inf U).symm⟩,X.mono_incl _,X.epi_proj _⟩⟩

namespace Space
open EvalReduction.Core.Space
variable [W.Strict] [Layers v] [CutLift v]

def length (x : Ω v) := (CutLift.extend x.1.state).choose

theorem length_local (x : Ω v) (A : W.C.Ob) : (length x).Local A.full ↔ v.Local A :=
  (CutLift.extend x.1.state).choose_spec.1 A

theorem length_eval (x : Ω v) (u : U ≤ X.full) : length x U = x.1.val (X.sub U) :=
  (CutLift.extend x.1.state).choose_spec.2.2 X U u

theorem length_obj (x : Ω v) : (length x).obj = x.1.val := by
  funext A
  rw [LocLen.obj,length_eval x (le_refl A.full),Ob.sub,StrictZero.incl_full,Ob.src_id]

theorem continuous_length (v : W.Place) [Layers v] [CutLift v] (U : W.C.Cut) :
    Continuous fun x : Ω v => length x U := by
  have e : (fun x : Ω v => length x U) = fun x => ∑ A ∈ U.support, x.1.val (A.sub U) :=
    funext fun x => (CutLift.extend x.1.state).choose_spec.2.1 U
  rw [e]
  exact continuous_finsetSum _ fun A _ => (continuous_coord v (A.sub U)).comp continuous_subtype_val

theorem average_length (hx : v.Local X) (u : U ≤ X.full) :
    (∫ x, length x U ∂prob v) = W.charge U / v.weight := by
  simp_rw [fun x => length_eval x u]
  rw [avg_prob,ordinary_eq ((sub_seq X U).left hx)]
  exact congrArg (· / v.weight) (W.charge.obj_sub X U u)

def model (v : W.Place) [Layers v] [CutLift v] [Rectangles v] : Model v where
  Ω := Ω v
  compact := compact v
  law := prob v
  L := length
  local_full := length_local
  cont := continuous_length v
  sep := by
    intro a b h
    apply Subtype.ext
    apply ext_local
    simpa only [length_obj] using h
  average := average_length
  tape x _ hs := by rw [length_obj]; exact x.1.state.tape hs
  bundle_mul x _ _ ha hx := by rw [length_obj]; exact x.1.state.bundle ha hx
  mul_pos x _ _ hx hy := by rw [length_obj]; exact x.1.state.mul_pos x.1.cross hx hy
  crosses x := by rw [length_obj]; exact x.1.cross
  rect x := Rectangles.rect (length_local x) (by rw [length_obj];exact x.1.state)
    (by rw [length_obj]; exact x.1.cross)

theorem compatible {V : Coh} [V.Strict] {w : V.Place} [Layers w] [CutLift w]
    {F : W.Map V} (p : F.Places v w) (x : Ω w) (u : U ≤ X.full) :
    length (restrict p x) U = length x (F.c.cut U) := by
  rw [length_eval _ u,length_eval x (F.c.cut_le_full (Sheet.Map.Total.all X) u)]
  change x.1.val (F.c.ob (X.sub U)) = _
  rw [ob_sub F u]

end Space

theorem of_algebra
    (layers : ∀ {W : Coh} [W.Strict] (v : W.Place), Layers v)
    (lift : ∀ {W : Coh} [W.Strict] (v : W.Place), CutLift v)
    (rect : ∀ {W : Coh} [W.Strict] (v : W.Place), Rectangles v) :
    Conjectures.Bsd.SeedC04.EvalTheory := by
  letI {W : Coh} [W.Strict] (v : W.Place) : Layers v := layers v
  letI {W : Coh} [W.Strict] (v : W.Place) : CutLift v := lift v
  letI {W : Coh} [W.Strict] (v : W.Place) : Rectangles v := rect v
  refine assemble (fun v => geometry (Space.model v)) (fun v => Space.model v) ?_
  intro W V hw hv F v w p
  exact ⟨Space.restrict p,Space.continuous_restrict p,Space.map_restrict p,
    fun x _ _ _ u => Space.compatible p x u⟩

end EvalReduction.Core.KdLocal
end

/- Modified from openai/math, BSD/RADCOM/Cat/Factor.lean and FactorIso.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Here factorizations also carry their image and kernel equations. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core.KdLocal
variable {C : Sheet} {X Y : C.Ob} {f i p : C.Arr}

theorem graph_exists {R : C.Cut} (le : R ≤ (X.plus Y).full)
    (h : ∀ x, ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ R) :
    ∃ g : C.Arr, g.On X Y ∧ ∀ x, X.zip Y x (g x) ∈ R := by
  choose g hg using fun x => (h x).exists
  have e {x y} (hy : y ∈ Y.full) (m : X.zip Y x y ∈ R) : g x = y :=
    (h x).unique (hg x) ⟨hy,m⟩
  let G : C.El →+ C.El := {
    toFun := g
    map_zero' := e Y.full.zero_mem (by rw [Ob.zip_zero_zero];exact R.zero_mem)
    map_add' := fun x y => e (Y.full.add_mem (hg x).1 (hg y).1)
      (by rw [Ob.zip_add]; exact R.add_mem (hg x).2 (hg y).2) }
  have a : G ∈ C.arrows X Y := by
    refine C.graph_rule X Y G (fun x => e (hg x).1 (by change X.zip Y (X.id x) (g x) ∈ R; rw [Ob.zip_id_left];exact (hg x).2))
      (fun x => (hg x).1) ?_
    suffices (C.fiber X).map (C.inl X Y + (C.inr X Y).comp G) = R.sg by
      rw [this];exact R.adm
    ext z
    change (∃ x ∈ X.full, X.zip Y x (g x) = z) ↔ z ∈ R
    constructor
    · rintro ⟨x,_,rfl⟩
      exact (hg x).2
    · intro hz
      have q := Ob.unzip z (le hz)
      refine ⟨_,Ob.fst_mem (X := X) (Y := Y) z,?_⟩
      rw [e (Ob.snd_mem (X := X) (Y := Y) z) (q.symm ▸ hz)]
      exact q
  exact ⟨⟨X,Y,G,a⟩,⟨rfl,rfl⟩,fun x => (hg x).2⟩

theorem factor_mono (mi : i.Mono) (t : f.tgt = i.tgt) (le : f.im ≤ i.im) :
    ∃ g : C.Arr, g.On f.src i.src ∧ i.comp g = f ∧ g.ker = f.ker ∧
      g.im = i.comap f.im := by
  let d := (f.comp (f.src.fst i.src)) - (i.comp (f.src.snd i.src))
  have par : (f.comp (f.src.fst i.src)).Par (i.comp (f.src.snd i.src)) := ⟨rfl,t⟩
  have m (x y : C.El) : f.src.zip i.src x y ∈ d.ker ↔ f x = i y := by
    rw [Arr.mem_ker,and_iff_right (show f.src.zip i.src x y ∈ d.src.full from Ob.zip_mem _ _)]
    unfold d
    rw [Arr.sub_apply par,Arr.comp_apply,Arr.comp_apply,Ob.fst_zip,Ob.snd_zip,
      Arr.apply_id rfl,Arr.apply_id rfl,sub_eq_zero]
  have total' (x) : ∃! y, y ∈ i.src.full ∧ f.src.zip i.src x y ∈ d.ker := by
    obtain ⟨y,hy,a⟩ := Arr.mem_im.mp (le (f.apply_mem_im x))
    exact ⟨y,⟨hy,(m x y).mpr a.symm⟩,
      fun z hz => mi.inj hz.1 hy (((m x z).mp hz.2).symm.trans a.symm)⟩
  obtain ⟨g,hg,eq⟩ := graph_exists (X := f.src) (Y := i.src) d.ker_le_full total'
  have q : i.comp g = f := Arr.extA _ _ hg.src t.symm fun x => ((m x _).mp (eq x)).symm
  refine ⟨g,hg,q,by rw [← mi.ker_comp hg.tgt,q],?_⟩
  have a := mi.comap_map (show g.im ≤ i.src.full by rw [← hg.tgt];exact g.im_le_full)
  rw [← Arr.im_comp,q] at a
  exact a.symm

theorem factor_epi (ep : p.Epi) (s : f.src = p.src) (le : p.ker ≤ f.ker) :
    ∃ g : C.Arr, g.On p.tgt f.tgt ∧ g.comp p = f ∧ g.im = f.im ∧
      g.ker = p.map f.ker := by
  have m (x : C.El) : p.tgt.zip f.tgt (p x) (f x) ∈ (p.pair f).im := by
    rw [← Arr.pair_apply s.symm]
    exact (p.pair f).apply_mem_im _
  have total' (y) : ∃! z, z ∈ f.tgt.full ∧ p.tgt.zip f.tgt y z ∈ (p.pair f).im := by
    obtain ⟨x,hx,e⟩ := ep.surj (p.tgt.id_mem y)
    refine ⟨f x,⟨f.apply_mem _,by rw [← Ob.zip_id_left y (f x),← e]; exact m x⟩,?_⟩
    rintro z ⟨hz,h⟩
    obtain ⟨a,ha,b⟩ := Arr.mem_im.mp h
    rw [Arr.pair_apply s.symm] at b
    have bx := congrArg (fun t => p.tgt.fst f.tgt t) b
    have bz := congrArg (fun t => p.tgt.snd f.tgt t) b
    rw [Ob.fst_zip,Ob.fst_zip,Ob.id_apply (p.apply_mem a),← e] at bx
    rw [Ob.snd_zip,Ob.snd_zip,Ob.id_apply (f.apply_mem a),Ob.id_apply hz] at bz
    have hk : a-x ∈ p.ker := Arr.mem_ker.mpr ⟨Cut.sub_mem _ ha hx,by rw [map_sub,bx,sub_self]⟩
    have z' := (Arr.mem_ker.mp (le hk)).2
    rwa [map_sub,bz,sub_eq_zero] at z'
  obtain ⟨g,hg,eq⟩ := graph_exists (X := p.tgt) (Y := f.tgt) (p.pair f).im_le_full total'
  have q : g.comp p = f := by
    refine Arr.extA _ _ s.symm hg.tgt fun x => ?_
    exact (total' (p x)).unique ⟨hg.apply_mem _,eq _⟩ ⟨f.apply_mem _,m x⟩
  refine ⟨g,hg,q,by rw [← ep.im_comp hg.src.symm,q],?_⟩
  have a := ep.map_comap (show g.ker ≤ p.tgt.full by rw [← hg.src];exact g.ker_le_full)
  rw [← Arr.ker_comp hg.src.symm,q] at a
  exact a.symm

end EvalReduction.Core.KdLocal
end

/- Short exact sequences on subobjects, proved using explicit factorizations. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core.KdLocal
variable {C : Sheet} [C.Ab] {X Y : C.Ob} {f : C.Arr} {U V : C.Cut}

theorem sub_inf (X : C.Ob) (U : C.Cut) : X.sub (U ⊓ X.full) = X.sub U := by
  unfold Ob.sub Ob.incl
  simp [inf_assoc]

theorem sub_full [C.StrictZero] (X : C.Ob) : X.sub X.full = X := by
  rw [Ob.sub,StrictZero.incl_full,Ob.src_id]

theorem sub_bot [C.StrictZero] (X : C.Ob) : X.sub ⊥ = 0 := by
  apply StrictZero.eq_zero
  have i := X.mono_incl ⊥
  rw [Ob.sub,← Arr.comap_im,Ob.im_incl bot_le,Arr.comap_bot,i]

theorem local_seq (a : f.On X Y) (U : C.Cut) :
    SES (X.sub (U ⊓ f.ker)) (X.sub U) (Y.sub (f.map U)) := by
  let i := X.incl U
  let j := X.incl (U ⊓ f.ker)
  let q := Y.incl (f.map U)
  have hi := X.incl_on U
  have hj := X.incl_on (U ⊓ f.ker)
  have hq := Y.incl_on (f.map U)
  have im : i.im = U ⊓ X.full := Ob.im_incl_inf ..
  have jm : j.im = (U ⊓ f.ker) ⊓ X.full := Ob.im_incl_inf ..
  have qm : q.im = f.map U := Ob.im_incl (by rw [← a.tgt];exact f.map_le_full _)
  have l : j.im ≤ i.im := by rw [im,jm]; exact inf_le_inf_right _ inf_le_left
  have r : (f.comp i).im = q.im := by
    rw [Arr.im_comp,im,qm,← a.src,Arr.map_inf_src]
  obtain ⟨g,hg,_,kg,ig⟩ := factor_mono (i := i) (X.mono_incl U)
    (f := j) (hj.tgt.trans hi.tgt.symm) l
  obtain ⟨p,hp,_,kp,ip⟩ := factor_mono (i := q) (Y.mono_incl _)
    (f := f.comp i) (a.tgt.trans hq.tgt.symm) r.le
  refine ⟨g,p,hg,hp,⟨⟨hg.tgt.trans hp.src.symm,?_⟩,kg.trans (X.mono_incl _),?_⟩⟩
  · rw [ig,kp,Arr.ker_comp (hi.tgt.trans a.src.symm),jm,inf_right_comm,← im,
      Arr.comap_inf,Arr.comap_im,inf_eq_right.mpr (Arr.comap_le_full ..)]
  · exact ip.trans (by rw [r,Arr.comap_im,hp.tgt])

theorem proj_seq (X : C.Ob) (U V : C.Cut) :
    SES (X.sub (U ⊓ V)) (X.sub U) ((X.quot V).sub ((X.proj V).map U)) := by
  have e := local_seq (X.proj_on V) U
  rwa [Ob.ker_proj_inf,← inf_assoc,sub_inf] at e

theorem seq_im [C.StrictZero] (f : C.Arr) :
    SES (f.src.sub f.ker) f.src (f.tgt.sub f.im) := by
  have e := local_seq (Arr.on_self f) f.src.full
  rwa [inf_eq_right.mpr f.ker_le_full,sub_full] at e

theorem copair_im {i j : C.Arr} (h : i.tgt = j.tgt) :
    (i.copair j).im = i.im ⊔ j.im := by
  have eval (x : C.El) :
      (i.copair j) x = i (i.src.fst j.src x) + j (i.src.snd j.src x) :=
    Arr.add_apply (show (i.comp (i.src.fst j.src)).Par (j.comp (i.src.snd j.src))
      from ⟨rfl,h⟩) x
  apply le_antisymm
  · intro z hz
    obtain ⟨x,_,rfl⟩ := Arr.mem_im.mp hz
    rw [eval]
    exact Cut.add_mem_sup (i.apply_mem_im _) (j.apply_mem_im _)
  · intro z hz
    obtain ⟨u,hu,w,hw,rfl⟩ := Cut.mem_sup.mp hz
    obtain ⟨a,ha,rfl⟩ := Arr.mem_im.mp hu
    obtain ⟨b,hb,rfl⟩ := Arr.mem_im.mp hw
    refine Arr.mem_im.mpr ⟨_,Ob.zip_mem a b,?_⟩
    rw [eval,Ob.fst_zip,Ob.snd_zip,Ob.id_apply ha,Ob.id_apply hb]

variable {W : Coh} [W.Strict] {v : W.Place} [Layers v]

theorem image_local {f : W.C.Arr} (h : v.Local f.src) : v.Local (f.tgt.sub f.im) :=
  (seq_im f).right h

theorem local_sub_mono {A : W.C.Ob} {U V : W.C.Cut} (h : U ≤ V) (hv : v.Local (A.sub V)) :
    v.Local (A.sub U) := by
  have e := (proj_seq A V U).left hv
  rwa [inf_eq_right.mpr h] at e

theorem local_sub_sup {A : W.C.Ob} {U V : W.C.Cut} (hu : v.Local (A.sub U))
    (hv : v.Local (A.sub V)) : v.Local (A.sub (U ⊔ V)) := by
  let p := (A.incl U).copair (A.incl V)
  have e := image_local (f := p) (Layers.sum hu hv)
  have t : p.tgt = A := A.tgt_incl _
  have b : p.im = (U ⊔ V) ⊓ A.full := by
    rw [Cut.sup_inf_full_distrib,← A.im_incl_inf,← A.im_incl_inf]
    exact copair_im ((A.tgt_incl U).trans (A.tgt_incl V).symm)
  rwa [t,b,sub_inf] at e

end EvalReduction.Core.KdLocal
end

/- Modified from openai/math, BSD/RADCOM/Cat/LocLen/SES.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Construction from the explicit exact sequences of subobjects. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core.KdLocal

variable {C : Sheet} [C.Ab] {i p : C.Arr} {X Y : C.Ob}
theorem mono_seq (a : i.On X Y) (m : i.Mono) : SES X Y (Y.quot i.im) := by
  have le : i.im ≤ Y.full := by rw [← a.tgt];exact i.im_le_full
  exact ⟨i,_,a,Y.proj_on _,⟨⟨a.tgt.trans (Y.src_proj _).symm,(Ob.ker_proj le).symm⟩,m,Y.epi_proj _⟩⟩

theorem epi_seq (a : p.On X Y) (e : p.Epi) : SES (X.sub p.ker) X Y := by
  have le : p.ker ≤ X.full := by rw [← a.src];exact p.ker_le_full
  exact ⟨_,p,X.incl_on _,a,⟨⟨(X.tgt_incl _).trans a.src.symm,Ob.im_incl le⟩,X.mono_incl _,e⟩⟩

variable {W : Coh} [W.Strict] {v : W.Place} [Layers v]
  {A : W.C.Ob} {U V : W.C.Cut} {L : W.C.Ob → ℝ}

def OnCuts (v : W.Place) (U : W.C.Cut) := ∀ X : W.C.Ob, v.Local (X.sub U)

theorem on_single (v : W.Place) [Layers v] (u : U ≤ A.full) :
    OnCuts v U ↔ v.Local (A.sub U) := by
  refine ⟨fun h => h A,fun h B => ?_⟩
  by_cases e : A = B
  · exact e ▸ h
  rw [← sub_inf B U,Cut.inf_full_ne u e,sub_bot]
  exact local_zero v

theorem on_comap (f : W.C.Arr) (m : f.Mono) (h : OnCuts v U) : OnCuts v (f.comap U) := by
  rw [on_single v (f.comap_le_full U)]
  let i := f.src.incl (f.comap U)
  let j := f.tgt.incl U
  have le : (f.comp i).im ≤ j.im := by
    rw [Arr.im_comp,show i.im = f.comap U from Ob.im_incl (f.comap_le_full _),
      Arr.map_comap,show j.im = U ⊓ f.tgt.full from Ob.im_incl_inf ..]
    exact le_inf inf_le_right (inf_le_left.trans f.im_le_full)
  obtain ⟨g,a,_,k,_⟩ := factor_mono (f := f.comp i) (f.tgt.mono_incl U) (f.tgt.tgt_incl U).symm le
  have mg : g.Mono := k.trans (m.comp (f.src.mono_incl _) (f.src.tgt_incl _))
  exact (mono_seq a mg).left (h _)

namespace IsState
variable (h : IsState v L)
include h

theorem sum_total {s : Finset W.C.Ob} (u : U.support ⊆ s) :
    total L U = ∑ X ∈ s, L (X.sub U) := by
  apply Finset.sum_subset u
  intro X _ hx
  rw [← sub_inf X U,Cut.not_mem_support.mp hx,sub_bot,h.zero]

theorem single_total (u : U ≤ A.full) : total L U = L (A.sub U) := by
  rw [(IsState.sum_total h) (Cut.support_singleton u),Finset.sum_singleton]

theorem monotone_total (hv : OnCuts v V) (u : U ≤ V) : total L U ≤ total L V := by
  rw [(IsState.sum_total h) (Cut.support_mono u)]
  apply Finset.sum_le_sum
  intro X _
  have e := h.add (proj_seq X V U) (hv X)
  rw [inf_eq_right.mpr u] at e
  exact (le_add_of_nonneg_right (h.nonneg _)).trans e.le

theorem valuation_sub (hu : v.Local (A.sub U)) (hv : v.Local (A.sub V)) :
    L (A.sub (U ⊓ V)) + L (A.sub (U ⊔ V)) = L (A.sub U) + L (A.sub V) := by
  have e := h.add (proj_seq A (U ⊔ V) V) (local_sub_sup hu hv)
  have r := h.add (proj_seq A U V) hu
  have z : (A.proj V).map V = ⊥ := by
    have m := (A.proj V).map_ker
    rw [← Arr.map_inf_src (A.proj V) V,Ob.src_proj,← Ob.ker_proj_inf]; exact m
  rw [inf_eq_right.mpr le_sup_right,Arr.map_sup,z,sup_bot_eq] at e
  linarith

theorem valuation_total (hu : OnCuts v U) (hv : OnCuts v V) :
    total L (U ⊓ V) + total L (U ⊔ V) = total L U + total L V := by
  have hl : U ≤ U ⊔ V := le_sup_left
  have hr : V ≤ U ⊔ V := le_sup_right
  rw [(IsState.sum_total h) (Cut.support_mono hl),(IsState.sum_total h) (Cut.support_mono hr),
    (IsState.sum_total h) (Cut.support_mono (inf_le_left.trans hl)),total,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun X _ => (IsState.valuation_sub h) (hu X) (hv X)

theorem mapped_total (f : W.C.Arr) (hu : OnCuts v U) (u : U ≤ f.src.full) :
    total L (f.map U) + total L (U ⊓ f.ker) = total L U := by
  rw [(IsState.single_total h) u,(IsState.single_total h) (inf_le_left.trans u),(IsState.single_total h) (f.map_le_full _),add_comm]
  exact h.add (local_seq (Arr.on_self f) U) (hu _)

def length : W.C.LocLen where
  eval := total L
  Local := OnCuts v
  local_bot X := by rw [sub_bot]; exact local_zero v
  local_mono hv u X := local_sub_mono u (hv X)
  local_sup hu hv X := local_sub_sup (hu X) (hv X)
  local_map f U hu := (on_single v (f.map_le_full U)).mpr
    ((local_seq (Arr.on_self f) U).right (hu _))
  local_comap f _ := on_comap f
  zero := by simp [total,Cut.support_bot]
  mono := (IsState.monotone_total h)
  val := (IsState.valuation_total h)
  map f _ := (IsState.mapped_total h) f
end IsState

theorem cut_lift (v : W.Place) [Layers v] : CutLift v where
  extend := by
    intro L h
    refine ⟨(IsState.length h),?_,fun _ => rfl,fun _ _ => (IsState.single_total h)⟩
    intro X
    change OnCuts v X.full ↔ _
    rw [on_single v le_rfl,sub_full]

end EvalReduction.Core.KdLocal
end

/- Adapted from openai/math, BSD/RADCOM/C04/Eval/State.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   This version uses existential factorizations and explicit endpoints. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core.KdLocal
variable {C : Sheet} {A B D E X : C.Ob} {i p : C.Arr}

theorem SES.identity (X : C.Ob) : SES X X 0 := by
  refine ⟨X.id,X.zero 0,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨⟨rfl,?_⟩,X.mono_id,?_⟩⟩
  · rw [Ob.im_id,Ob.ker_zero]
  · exact (Ob.im_zero X 0).trans Ob.full_zero.symm

variable [C.Ab]
theorem half_diamond (hi : i.On A X) (hp : p.On X B) (mi : i.Mono) (ep : p.Epi) :
    ∃ S, SES (X.sub (i.im ⊓ p.ker)) A S ∧ SES S B (X.quot (i.im ⊔ p.ker)) := by
  let j := X.incl (i.im ⊓ p.ker)
  let q := X.proj (i.im ⊔ p.ker)
  let k := B.incl (p.comp i).im
  have a : i.im ≤ X.full := by rw [← hi.tgt]; exact i.im_le_full
  have b : p.ker ≤ X.full := by rw [← hp.src]; exact p.ker_le_full
  have ij : j.im = i.im ⊓ p.ker := Ob.im_incl (inf_le_left.trans a)
  have kq : q.ker = i.im ⊔ p.ker := Ob.ker_proj (sup_le a b)
  have ik : k.im = (p.comp i).im := Ob.im_incl (by rw [← hp.tgt];exact (p.comp i).im_le_full)
  obtain ⟨u,hu,_,ku,iu⟩ := factor_mono (f := j) mi ((X.tgt_incl _).trans hi.tgt.symm)
    (ij.le.trans inf_le_left)
  obtain ⟨w,hw,_,kw,iw⟩ := factor_mono (f := p.comp i) (i := k) (B.mono_incl _)
    (hp.tgt.trans (B.tgt_incl _).symm) ik.ge
  obtain ⟨z,hz,_,iz,kz⟩ := factor_epi (f := q) ep ((X.src_proj _).trans hp.src.symm)
    (le_sup_right.trans kq.ge)
  refine ⟨B.sub (p.comp i).im,⟨u,w,⟨hu.src,hu.tgt.trans hi.src⟩,⟨hw.src.trans hi.src,hw.tgt⟩,
    ⟨⟨hu.tgt.trans hw.src.symm,?_⟩,ku.trans (X.mono_incl _),?_⟩⟩,
    ⟨k,z,B.incl_on _,⟨hz.src.trans hp.tgt,hz.tgt⟩,⟨⟨(B.tgt_incl _).trans
      (hz.src.trans hp.tgt).symm,?_⟩,B.mono_incl _,?_⟩⟩⟩
  · rw [iu,kw,ij,Arr.ker_comp (hi.tgt.trans hp.src.symm),Arr.comap_inf,Arr.comap_im,
      inf_eq_right.mpr (Arr.comap_le_full ..)]
  · exact iw.trans (by rw [← ik,Arr.comap_im,hw.tgt])
  · rw [kz,kq,Arr.map_sup,Arr.map_ker,sup_bot_eq,ik,Arr.im_comp]
  · exact iz.trans (by rw [hz.tgt];exact X.epi_proj _)

theorem SES.diamond (h : SES A X B) (h' : SES D X E) :
    ∃ R S T U, SES R A S ∧ SES T B U ∧ SES R D T ∧ SES S E U := by
  obtain ⟨i,p,hi,hp,h⟩ := h
  obtain ⟨j,q,hj,hq,h'⟩ := h'
  have s := half_diamond hi hq h.mono h'.epi
  have t := half_diamond hj hp h'.mono h.epi
  rw [inf_comm, sup_comm, ← h.eq, h'.eq] at t
  obtain ⟨S,s₁,s₂⟩ := s
  obtain ⟨T,t₁,t₂⟩ := t
  exact ⟨_,S,T,_,s₁,t₂,t₁,s₂⟩

theorem SES.assoc (h : SES A B D) (h' : SES B X E) :
    ∃ Z, SES A X Z ∧ SES D Z E := by
  obtain ⟨i,p,hi,hp,h⟩ := h
  obtain ⟨j,q,hj,hq,h'⟩ := h'
  let r := X.proj (j.comp i).im
  have kr : r.ker = (j.comp i).im := Ob.ker_proj (by rw [← hj.tgt];exact (j.comp i).im_le_full)
  have t : i.tgt = j.src := hi.tgt.trans hj.src.symm
  have krj : (r.comp j).ker = p.ker := by
    rw [Arr.ker_comp (hj.tgt.trans (X.src_proj _).symm),kr,Arr.im_comp,
      h'.mono.comap_map (by rw [← t];exact i.im_le_full),h.eq]
  have le : r.ker ≤ q.ker := kr.le.trans ((Arr.im_comp_le_im ..).trans h'.eq.le)
  obtain ⟨u,hu,_,iu,ku⟩ := factor_epi (f := r.comp j) h.epi (hj.src.trans hp.src.symm) krj.ge
  obtain ⟨z,hz,_,iz,kz⟩ := factor_epi (p := r) (X.epi_proj _) (f := q)
    (hq.src.trans (X.src_proj _).symm) le
  refine ⟨_,mono_seq (i := j.comp i) ⟨hi.src,hj.tgt⟩ (h'.mono.comp h.mono t),
    ⟨u,z,⟨hu.src.trans hp.tgt,hu.tgt⟩,⟨hz.src,hz.tgt.trans hq.tgt⟩,
      ⟨⟨hu.tgt.trans hz.src.symm,?_⟩,?_,?_⟩⟩⟩
  · rw [iu,kz,Arr.im_comp,h'.eq]
  · exact ku.trans (by rw [krj,Arr.map_ker])
  · exact iz.trans (by rw [hz.tgt];exact h'.epi)

end EvalReduction.Core.KdLocal
end

/- Tensor images, kernels and transport of short exact sequences.
   Derived directly from the verified sheet operations. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core.KdLocal
variable {C : Sheet} [C.Tensor] {A B X Y : C.Ob} {i p f g : C.Arr}

theorem pair_on (a : f.On A B) (b : g.On X Y) : (f*g).On (A*X) (B*Y) :=
  ⟨by rw [Tensor.src_mul,a.src,b.src],by rw [Tensor.tgt_mul,a.tgt,b.tgt]⟩

theorem braid_on (X Y : C.Ob) : (X.swap Y).On (X*Y) (Y*X) := Tensor.braid_on X Y

theorem braid_iso (X Y : C.Ob) : (X.swap Y).Iso := by
  have a : (Y.swap X).comp (X.swap Y) = (X*Y).id := Tensor.braid_braid Y X
  have b : (X.swap Y).comp (Y.swap X) = (Y*X).id := Tensor.braid_braid X Y
  exact ⟨Arr.mono_of_left_inv (g := Y.swap X) (by rw [a,(braid_on X Y).src]),
    Arr.epi_of_right_inv (g := Y.swap X) (by rw [b,(braid_on X Y).tgt])⟩

theorem mul_comp_right (e : f.tgt = g.src) (X : C.Ob) :
    (g.comp f)*X.id = (g*X.id).comp (f*X.id) := by
  have a := Tensor.comp_mul_comp (h := X.id) (k := X.id) e rfl
  rwa [Arr.comp_id (show X.id.src = X from rfl)] at a

theorem mul_comp_left (e : f.tgt = g.src) (X : C.Ob) :
    X.id*(g.comp f) = (X.id*g).comp (X.id*f) := by
  have a := Tensor.comp_mul_comp (f := X.id) (g := X.id) rfl e
  rwa [Arr.comp_id (show X.id.src = X from rfl)] at a

theorem tensor_factor (f g : C.Arr) :
    f*g = (f*g.tgt.id).comp (f.src.id*g) := by
  rw [← Tensor.comp_mul_comp (show f.src.id.tgt = f.src from rfl)
    (show g.tgt = g.tgt.id.src from rfl),Arr.comp_id rfl,Arr.id_comp rfl]

theorem tensor_factor' (f g : C.Arr) :
    f*g = (f.tgt.id*g).comp (f*g.src.id) := by
  rw [← Tensor.comp_mul_comp (show f.tgt = f.tgt.id.src from rfl)
    (show g.src.id.tgt = g.src from rfl),Arr.id_comp rfl,Arr.comp_id rfl]

theorem swap_kernel (f g : C.Arr) :
    (f.src.swap g.src).map (f*g).ker = (g*f).ker := by
  have n : (f.tgt.swap g.tgt).comp (f*g) = (g*f).comp (f.src.swap g.src) :=
    Tensor.braid_nat f g
  have k := (braid_iso f.tgt g.tgt).1.ker_comp
    ((Tensor.tgt_mul f g).trans (braid_on _ _).src.symm)
  rw [n,Arr.ker_comp ((braid_on _ _).tgt.trans (Tensor.src_mul g f).symm)] at k
  rw [← k]
  apply (braid_iso _ _).2.map_comap
  rw [(braid_on _ _).tgt,← Tensor.src_mul]
  exact Arr.ker_le_full _

variable [C.Rectangle]
theorem tensor_im (f g : C.Arr) : (f*g).im = f.im * g.im := by
  rw [Arr.im,Tensor.src_mul,Rectangle.full_mul,Rectangle.map_mul le_rfl le_rfl]
  rfl

theorem tensor_epi (a : f.Epi) (b : g.Epi) : (f*g).Epi := by
  rw [Arr.Epi,tensor_im,a,b,Tensor.tgt_mul,Rectangle.full_mul]

theorem tensor_iso_right [C.Ab] (a : f.Iso) (X : C.Ob) : (f*X.id).Iso := by
  obtain ⟨g,hg,e,_,_⟩ := factor_mono (f := f.tgt.id) a.1 rfl (by rw [Ob.im_id,a.2])
  have e' : g.comp f = f.src.id := by
    apply a.1.cancel (by rw [Arr.tgt_comp,hg.tgt]) rfl
    rw [← Arr.comp_assoc,e,Arr.id_comp rfl,Arr.comp_id rfl]
  refine ⟨Arr.mono_of_left_inv (g := g*X.id) ?_,tensor_epi a.2 X.epi_id⟩
  rw [← mul_comp_right hg.src.symm,e',Tensor.src_mul,Ob.src_id,Tensor.id_mul]

theorem tensor_iso_left [C.Ab] (a : f.Iso) (X : C.Ob) : (X.id*f).Iso := by
  refine ⟨?_,tensor_epi X.epi_id a.2⟩
  change (X.id*f).ker = ⊥
  rw [← swap_kernel,(tensor_iso_right a X).1,Arr.map_bot]

theorem tensor_flat (a : X.Flat) (m : i.Mono) : (i*X.id).Mono := by
  have e : Exact (i.src.zero i.src) i := ⟨rfl,by rw [Ob.im_zero,m]⟩
  exact (a e).eq.symm.trans (by rw [tensor_im, Ob.im_zero,Rectangle.bot_mul])

theorem tensor_flat_left (a : X.Flat) (m : i.Mono) : (X.id*i).Mono := by
  rw [Arr.Mono,← swap_kernel,tensor_flat a m,Arr.map_bot]

theorem tensor_seq_r [C.RightExact] (a : X.Flat) (s : ShortExact i p) :
    ShortExact (i*X.id) (p*X.id) :=
  ⟨a s.toExact,tensor_flat a s.mono,tensor_epi s.epi X.epi_id⟩

theorem tensor_seq_l [C.RightExact] (a : X.Flat) (s : ShortExact i p) :
    ShortExact (X.id*i) (X.id*p) := by
  refine ⟨⟨by rw [Tensor.tgt_mul,Tensor.src_mul,s.mid,Ob.tgt_id,Ob.src_id],?_⟩,
    tensor_flat_left a s.mono,tensor_epi X.epi_id s.epi⟩
  rw [← swap_kernel,← (a s.toExact).eq,tensor_im,tensor_im,Ob.im_id,Ob.src_id,
    Rectangle.map_swap (by rw [← s.mid];exact i.im_le_full) le_rfl]

variable [C.Ab] [C.RightExact]
theorem ker_tensor_r (e : p.Epi) (X : C.Ob) : (p*X.id).ker = p.ker * X.full := by
  have z : Exact (p.src.incl p.ker) p := ⟨p.src.tgt_incl _,Ob.im_incl p.ker_le_full⟩
  rw [← (RightExact.exact X z e).eq,tensor_im,Ob.im_incl p.ker_le_full,Ob.im_id]

theorem ker_tensor_l (e : p.Epi) (X : C.Ob) : (X.id*p).ker = X.full * p.ker := by
  rw [← swap_kernel,ker_tensor_r e,Ob.src_id,Rectangle.map_swap p.ker_le_full le_rfl]

end EvalReduction.Core.KdLocal
end

/- Algebra of transition images, proved using the rectangle on cuts. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet.Map.Total
open ClosureP02DomChargeSpecAux
namespace EvalReduction.Core.KdLocal
variable {W : Coh} {v : W.Place} {s t : ℝ} {A B X : W.C.Ob} {f : W.C.Arr}

def stepOne (v : W.Place) (s : ℝ) := W.incl (v.line (-s)) 1

theorem step_on (v : W.Place) (s : ℝ) : (stepOne v s).On (v.line (-s)) 1 := by
  unfold stepOne Coh.incl Coh.lift
  split
  · rename_i e
    exact e.lift.choose_spec.1
  · exact ⟨rfl,rfl⟩

theorem step_eta (v : W.Place) (hs : 0 ≤ s) : W.η.arr (stepOne v s) = 1 := by
  unfold stepOne
  rw [(incl_spec (below_tape v hs)).2,(v.isLine _).eta,Tensor.id_one]

theorem in_on (v : W.Place) (s : ℝ) (X : W.C.Ob) :
    (v.incoming s X).On (v.shift (-s) X) X := by
  have a := pair_on (step_on v s) (Arr.on_self X.id)
  rw [Ob.src_id,Ob.tgt_id,one_mul] at a
  exact a

theorem pow_le (v : W.Place) (s : ℝ) (X : W.C.Ob) : v.power s X ≤ X.full :=
  (v.incoming s X).im_le_full.trans (congrArg Ob.full (in_on v s X).tgt).le

theorem power_formula (v : W.Place) (s : ℝ) (X : W.C.Ob) :
    v.power s X = (stepOne v s).im * X.full := by
  change (stepOne v s * X.id).im = _
  rw [tensor_im,Ob.im_id]

theorem map_power (v : W.Place) (s : ℝ) (f : W.C.Arr) :
    f.map (v.power s f.src) = (stepOne v s).im * f.im := by
  rw [power_formula]
  have h := Rectangle.map_mul (f := (1 : W.C.Ob).id) (g := f)
    (U := (stepOne v s).im) (V := f.src.full)
    (show (stepOne v s).im ≤ (1 : W.C.Ob).full by
      exact (stepOne v s).im_le_full.trans (congrArg Ob.full (step_on v s).tgt).le) le_rfl
  rw [Ob.map_id,inf_eq_left.mpr ((stepOne v s).im_le_full.trans
    (congrArg Ob.full (step_on v s).tgt).le),Tensor.id_one,one_mul] at h
  exact h

theorem power_mono_arrow (v : W.Place) (s : ℝ) (f : W.C.Arr) :
    f.map (v.power s f.src) ≤ v.power s f.tgt := by
  rw [map_power,power_formula]
  exact mul_le_mul_cut le_rfl f.im_le_full

theorem killed_mono (a : f.On A B) (m : f.Mono) (k : v.Killed s B) : v.Killed s A := by
  have e := power_mono_arrow v s f
  rw [a.src,a.tgt,k.power] at e
  refine ⟨k.nonneg,bot_unique ?_⟩
  have l : v.power s A ≤ f.src.full := by rw [a.src]; exact pow_le ..
  exact ((Arr.map_eq_bot_iff l).mp (bot_unique e)).trans m.le

theorem killed_epi (a : f.On A B) (ep : f.Epi) (k : v.Killed s A) : v.Killed s B := by
  have e := map_power v s f
  rw [ep,a.tgt,a.src,k.power,Arr.map_bot] at e
  exact ⟨k.nonneg,(power_formula v s B).trans e.symm⟩

theorem killed_right (k : v.Killed s X) (A : W.C.Ob) : v.Killed s (X*A) := by
  refine ⟨k.nonneg,?_⟩
  rw [power_formula,Rectangle.full_mul,← mul_assoc,← power_formula,k.power,Rectangle.bot_mul]

theorem killed_left (k : v.Killed s X) (A : W.C.Ob) : v.Killed s (A*X) :=
  killed_mono (braid_on A X) (braid_iso _ _).1 (killed_right k A)

theorem killed_tape (v : W.Place) (hs : 0 ≤ s) : v.Killed s (v.tape s) := by
  let p := (1 : W.C.Ob).proj (stepOne v s).im
  have a : p.On 1 (v.tape s) := Ob.proj_on ..
  have e : p.Epi := Ob.epi_proj ..
  have i : (stepOne v s).im ≤ (1 : W.C.Ob).full :=
    (stepOne v s).im_le_full.trans (congrArg Ob.full (step_on v s).tgt).le
  have eq : v.power s 1 = p.ker := by
    rw [power_formula,Rectangle.full_one,mul_one]
    exact (Ob.ker_proj i).symm
  have h := map_power v s p
  rw [e,a.src,a.tgt,eq,Arr.map_ker] at h
  exact ⟨hs,(power_formula ..).trans h.symm⟩

theorem killed_red (v : W.Place) (hs : 0 ≤ s) (X : W.C.Ob) : v.Killed s (v.red s X) :=
  killed_right (killed_tape v hs) X

variable [W.Strict]
theorem eta_mul (X Y : W.C.Ob) : W.η.ob (X*Y) = W.η.ob X * W.η.ob Y := by
  have h : (W.η.split X Y).src = W.η.ob (X*Y) := (W.η.splits.split_on X Y).src
  rw [Sheet.Map.StrictMul.split_id X Y (all _) (all _)] at h
  exact h.symm

theorem eta_tensor (i j : W.C.Arr) : W.η.arr (i*j) = W.η.arr i * W.η.arr j := by
  have e := Sheet.Map.Sym.natural (F := W.η) i j (all _) (all _) (all _) (all _)
  change (W.η.arr i * W.η.arr j).comp (W.η.split i.src j.src) =
    (W.η.split i.tgt j.tgt).comp (W.η.arr (i*j)) at e
  rw [Sheet.Map.StrictMul.split_id _ _ (all _) (all _),
    Sheet.Map.StrictMul.split_id _ _ (all _) (all _),
    Arr.comp_id (by rw [Tensor.src_mul,W.η.src_arr,W.η.src_arr]),
    Arr.id_comp (by rw [W.η.tgt_arr, Tensor.tgt_mul,eta_mul])] at e
  exact e.symm

theorem step_zero (v : W.Place) : stepOne v 0 = 1 := by
  have a := step_on v 0
  rw [neg_zero,v.zero] at a
  have u : W.η.ob 1 = 1 := by simpa only [v.zero] using (v.isLine 0).eta
  rw [← Tensor.id_one]
  exact lift_unique W.bundle_one a ⟨rfl,rfl⟩ (by rw [step_eta v le_rfl,W.η.arr_id (all _),u,Tensor.id_one])

theorem killed_zero (v : W.Place) (X : W.C.Ob) : v.Killed 0 X ↔ X = 0 := by
  have e : v.power 0 X = X.full := by
    rw [power_formula,step_zero,← Tensor.id_one,Ob.im_id,Rectangle.full_one,one_mul]
  exact ⟨fun k => StrictZero.eq_zero X (e.symm.trans k.power),
    fun q => ⟨le_rfl,by rw [e,q,Ob.full_zero]⟩⟩

theorem step_add (v : W.Place) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    stepOne v (s+t) = stepOne v s * stepOne v t := by
  have a := pair_on (step_on v s) (step_on v t)
  rw [← v.add,← neg_add,one_mul] at a
  apply lift_unique W.bundle_one (step_on v _) a
  rw [eta_tensor,step_eta v hs,step_eta v ht,step_eta v (add_nonneg hs ht),one_mul]

theorem pow_add (v : W.Place) (hs : 0 ≤ s) (ht : 0 ≤ t) (X : W.C.Ob) :
    v.power (s+t) X = (stepOne v s).im * v.power t X := by
  rw [power_formula,step_add v hs ht,tensor_im,mul_assoc,power_formula]

theorem killed_later (k : v.Killed s X) (le : s ≤ t) : v.Killed t X := by
  refine ⟨k.nonneg.trans le,?_⟩
  rw [← sub_add_cancel t s,pow_add v (sub_nonneg.mpr le) k.nonneg,k.power,Rectangle.mul_bot]

theorem killed_tail (hs : 0 ≤ s) (ht : 0 ≤ t) (k : v.Killed (t+s) X) :
    v.Killed t (tail v s X) := by
  let i := X.incl (v.power s X)
  have h := map_power v t i
  rw [show i.im = v.power s X from Ob.im_incl (pow_le ..),← pow_add v ht hs,k.power] at h
  have e := (Arr.map_eq_bot_iff (pow_le v t i.src)).mp h
  exact ⟨ht,bot_unique (e.trans (X.mono_incl _).le)⟩

theorem local_tor (h : v.Local X) : W.Tor X := by
  obtain ⟨s,k⟩ := h
  have a := W.η.cut_im (f := v.incoming s X) (all _) (all _)
  rw [show (v.incoming s X).im = ⊥ from k.power,W.η.cut_bot,Coh.Place.incoming,
    eta_tensor,show W.η.arr (W.incl (v.line (-s)) 1) = 1 from step_eta v k.nonneg,
    one_mul,W.η.arr_id (all _),Ob.im_id] at a
  rw [Coh.Tor,Coh.r,Ob.rk,← a,Cut.len_bot]

theorem killed_sum (a : v.Killed s A) (b : v.Killed s B) : v.Killed s (A.plus B) := by
  have m := map_power v s (A.inl B)
  have n := map_power v s (A.inr B)
  rw [Ob.src_inl,a.power,Arr.map_bot] at m
  rw [Ob.src_inr,b.power,Arr.map_bot] at n
  refine ⟨a.nonneg,?_⟩
  rw [power_formula,← Ob.sup_im_inl_inr,Rectangle.mul_sup,← m,← n,sup_bot_eq]

theorem local_sum (a : v.Local A) (b : v.Local B) : v.Local (A.plus B) := by
  obtain ⟨s,hs⟩ := a
  obtain ⟨t,ht⟩ := b
  exact ⟨max s t,killed_sum (killed_later hs (le_max_left ..)) (killed_later ht (le_max_right ..))⟩

end EvalReduction.Core.KdLocal
end

/- Modified from openai/math, BSD/RADCOM/C03/Loc/Reduction.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   The strict comparison is only needed here on objects already killed. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet.Map.Total
namespace EvalReduction.Core.KdLocal
variable {W : Coh} {v : W.Place} {s t : ℝ} {A B X : W.C.Ob} {f : W.C.Arr}

theorem step_le (v : W.Place) (s : ℝ) : (stepOne v s).im ≤ (1 : W.C.Ob).full :=
  (stepOne v s).im_le_full.trans (congrArg Ob.full (step_on v s).tgt).le

theorem step_mono (v : W.Place) (hs : 0 ≤ s) : (stepOne v s).Mono := by
  apply (W.bundle_iff (v.line (-s))).mp (v.isLine _).bundle
  · exact (stepOne v s).ker_le_full.trans (congrArg Ob.full (step_on v s).src).le
  rw [W.η.cut_ker (all _) (all _),step_eta v hs,← Tensor.id_one,Ob.ker_id]

theorem tape_on (v : W.Place) (s : ℝ) : (v.tapeProj s).On 1 (v.tape s) := Ob.proj_on ..

theorem tape_epi (v : W.Place) (s : ℝ) : (v.tapeProj s).Epi := Ob.epi_proj ..

theorem tape_seq (v : W.Place) (hs : 0 ≤ s) : ShortExact (stepOne v s) (v.tapeProj s) :=
  ⟨⟨(step_on v s).tgt.trans (tape_on v s).src.symm,(Ob.ker_proj (step_le v s)).symm⟩,
    step_mono v hs,tape_epi v s⟩

theorem reduce_on (v : W.Place) (s : ℝ) (X : W.C.Ob) : (v.reduce s X).On X (v.red s X) := by
  have h := pair_on (tape_on v s) (Arr.on_self X.id)
  rw [Ob.src_id,Ob.tgt_id,one_mul] at h
  exact h

theorem reduce_epi (v : W.Place) (s : ℝ) (X : W.C.Ob) : (v.reduce s X).Epi :=
  tensor_epi (tape_epi v s) X.epi_id

theorem reduce_ker (v : W.Place) (s : ℝ) (X : W.C.Ob) : (v.reduce s X).ker = v.power s X := by
  rw [Coh.Place.reduce,ker_tensor_r (tape_epi v s),power_formula,
    show (v.tapeProj s).ker = (stepOne v s).im from Ob.ker_proj (step_le v s)]

theorem reduction (v : W.Place) (s : ℝ) (X : W.C.Ob) : SES (tail v s X) X (v.red s X) := by
  have h := epi_seq (reduce_on v s X) (reduce_epi v s X)
  rwa [reduce_ker] at h

theorem rank_line (v : W.Place) (s : ℝ) : W.r (v.line s) = 1 := by
  rw [Coh.r,(v.isLine s).eta,Ob.rk,Rectangle.full_one,ProductLength.len_one]

theorem localR (h : v.Local X) (A : W.C.Ob) : v.Local (X*A) := by
  obtain ⟨s,k⟩ := h
  exact ⟨s,killed_right k A⟩

theorem localL (h : v.Local X) (A : W.C.Ob) : v.Local (A*X) := by
  obtain ⟨s,k⟩ := h
  exact ⟨s,killed_left k A⟩

theorem local_mono (a : f.On A B) (m : f.Mono) (h : v.Local B) : v.Local A := by
  obtain ⟨s,k⟩ := h
  exact ⟨s,killed_mono a m k⟩

theorem local_epi (a : f.On A B) (e : f.Epi) (h : v.Local A) : v.Local B := by
  obtain ⟨s,k⟩ := h
  exact ⟨s,killed_epi a e k⟩

variable [W.Strict]
theorem eta_zero (h : v.Local X) : W.η.ob X = 0 :=
  StrictZero.eq_zero _ (ClosureP02DomChargeSpecAux.cut_eq_bot_of_len (local_tor h))

theorem bundle_tor_zero (h : v.Local X) (b : W.Bundle X) : X = 0 := by
  apply StrictZero.eq_zero
  apply (W.bundle_iff X).mp b le_rfl
  rw [W.η.cut_full (all _),eta_zero h,Ob.full_zero]

theorem roof_tape (v : W.Place) (hs : 0 < s) : W.roof (v.tape s) = v.tapeProj s := by
  have nb : ¬ W.Bundle (v.tape s) := by
    intro b
    have q := bundle_tor_zero (killedLocal (killed_tape v hs.le)) b
    have d : W.d (v.tape s) = v.weight*s := ClosureP02DomChargeSpecAux.tape_d v hs.le
    rw [q,Coh.d,Ob.full_zero,W.charge.zero] at d
    exact (mul_pos v.pos hs).ne d
  have e := Coh.Strict.roof_quot (W := W) (step_le v s) nb
  rw [Coh.Strict.roof_id W.bundle_one, Arr.comp_id (Ob.src_proj ..)] at e
  exact e

theorem tor_iso_eta (a : f.On A B) (ha : v.Local A) (hb : v.Local B) :
    W.η.arr f = (W.η.ob f.src).id := by
  have s : (W.η.arr f).src = 0 := by rw [W.η.src_arr,a.src,eta_zero ha]
  have t : (W.η.arr f).tgt = 0 := by rw [W.η.tgt_arr,a.tgt,eta_zero hb]
  rw [a.src,eta_zero ha]
  apply Arr.ext_mem (show (W.η.arr f).Par (0 : W.G.Ob).id from ⟨s,t⟩)
  intro x hx
  rw [s,Ob.full_zero,Cut.mem_bot] at hx
  rw [hx,map_zero,map_zero]

theorem reduce_id (k : v.Killed s X) : v.reduce s X = X.id := by
  have a := reduce_on v s X
  have i : (v.reduce s X).Iso := ⟨(reduce_ker v s X).trans k.power,reduce_epi v s X⟩
  suffices v.reduce s X = (v.reduce s X).src.id by rwa [a.src] at this
  apply Coh.Strict.compare (W := W) i (tor_iso_eta a (killedLocal k) (killedLocal (killed_red v k.nonneg X)))
  rw [a.src,a.tgt]
  intro nb
  have pos : 0 < s := k.nonneg.lt_of_ne (by
    intro e
    subst s
    have z := (killed_zero v X).mp k
    apply nb
    rw [z,W.bundle_iff,Ob.full_zero]
    exact fun _ u _ => bot_unique u)
  have b : ¬ W.Bundle (v.red s X) := by
    intro b
    have z := bundle_tor_zero (killedLocal (killed_red v k.nonneg X)) b
    have h := i.1
    have eq := i.2
    unfold Arr.Epi at eq
    rw [a.tgt,z,Ob.full_zero] at eq
    have u := (Arr.map_eq_bot_iff (f := v.reduce s X) le_rfl).mp eq
    have y : X.full = ⊥ := by rw [← a.src];exact bot_unique (u.trans h.le)
    exact nb ((W.bundle_iff X).mpr fun _ l _ => bot_unique (l.trans y.le))
  have e := Coh.Strict.roof_mul (W := W) (A := v.tape s) (B := X) b
  have t : W.roof (v.red s X) = W.roof (v.tape s) * W.roof X := e
  change (v.reduce s X).comp (W.roof X) = W.roof (v.red s X)
  rw [t,roof_tape v pos,tensor_factor (v.tapeProj s) (W.roof X),
    show (W.roof X).tgt = X from Coh.Strict.roof_tgt X,
    (tape_on v s).src,Tensor.id_one,one_mul]
  rfl

theorem red_eq (k : v.Killed s X) : v.red s X = X := by
  rw [← (reduce_on v s X).tgt,reduce_id k,Ob.tgt_id]

end EvalReduction.Core.KdLocal
end

/- Adapted from openai/math, BSD/RADCOM/C04/Eval/State.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Tape addition by the quotient associated to a composite of inclusions. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core.KdLocal

theorem quotient_seq {C : Sheet} [C.Ab] {A B D X E : C.Ob} {i p j q : C.Arr}
    (hi : i.On A B) (hp : p.On B D) (h : ShortExact i p)
    (hj : j.On B X) (hq : q.On X E) (h' : ShortExact j q) :
    SES D (X.quot (j.comp i).im) E := by
  let r := X.proj (j.comp i).im
  have kr : r.ker = (j.comp i).im := Ob.ker_proj (by rw [← hj.tgt];exact (j.comp i).im_le_full)
  have t : i.tgt = j.src := hi.tgt.trans hj.src.symm
  have krj : (r.comp j).ker = p.ker := by
    rw [Arr.ker_comp (hj.tgt.trans (X.src_proj _).symm),kr,Arr.im_comp,
      h'.mono.comap_map (by rw [← t];exact i.im_le_full),h.eq]
  have le : r.ker ≤ q.ker := kr.le.trans ((Arr.im_comp_le_im ..).trans h'.eq.le)
  obtain ⟨u,hu,_,iu,ku⟩ := factor_epi (f := r.comp j) h.epi (hj.src.trans hp.src.symm) krj.ge
  obtain ⟨z,hz,_,iz,kz⟩ := factor_epi (p := r) (X.epi_proj _) (f := q)
    (hq.src.trans (X.src_proj _).symm) le
  refine ⟨u,z,⟨hu.src.trans hp.tgt,hu.tgt⟩,⟨hz.src,hz.tgt.trans hq.tgt⟩,
      ⟨⟨hu.tgt.trans hz.src.symm,?_⟩,?_,?_⟩⟩
  · rw [iu,kz,Arr.im_comp,h'.eq]
  · exact ku.trans (by rw [krj,Arr.map_ker])
  · exact iz.trans (by rw [hz.tgt];exact h'.epi)


variable {W : Coh} [W.Strict] {v : W.Place} {A B X Y : W.C.Ob}
    {f g : W.C.Arr} {s t : ℝ} {L : W.C.Ob → ℝ}

theorem tape_add_seq (v : W.Place) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    SES (v.shift (-t) (v.tape s)) (v.tape (s+t)) (v.tape t) := by
  let T := v.line (-t)
  have a := pair_on (Arr.on_self T.id) (step_on v s)
  have b := pair_on (Arr.on_self T.id) (tape_on v s)
  rw [Ob.src_id,Ob.tgt_id,mul_one] at a b
  have z := quotient_seq a b (tensor_seq_l (v.isLine (-t)).bundle.flat (tape_seq v hs))
    (step_on v t) (tape_on v t) (tape_seq v ht)
  have eq : (stepOne v t).comp (T.id * stepOne v s) = stepOne v (s+t) := by
    rw [add_comm,step_add v ht hs,tensor_factor (stepOne v t) (stepOne v s),
      (step_on v t).src,(step_on v s).tgt,Tensor.id_one,mul_one]
  rw [eq] at z
  exact z

theorem semi_zero (h : Semilength v L) : L 0 = 0 := by
  have a := h.add (SES.identity 0) (killedLocal ((killed_zero v 0).mpr rfl))
  linarith

theorem semi_epi (h : Semilength v L) (a : f.On A B) (e : f.Epi) (ha : v.Local A) :
    L B ≤ L A := by
  rw [← h.add (epi_seq a e) ha]
  exact le_add_of_nonneg_left (h.nonneg _)

theorem semi_iso (h : Semilength v L) (a : f.On A B) (i : f.Iso) (ha : v.Local A) :
    L A = L B := by
  rw [← h.add (epi_seq a i.2) ha,i.1,sub_bot,semi_zero h,zero_add]

theorem shift_val (h : Ray v L) (hx : v.Local X) (t : ℝ) : L (v.shift t X) = L X := by
  rw [Coh.Place.shift,h.bundle (v.isLine _).bundle hx,rank_line,one_mul]

theorem basics (v : W.Place) : Basics v where
  tor := local_tor
  left := by
    rintro A X B ⟨i,p,hi,hp,e⟩ hx
    exact local_mono hi e.mono hx
  right := by
    rintro A X B ⟨i,p,hi,hp,e⟩ hx
    exact local_epi hp e.epi hx
  mulL := localL
  mulR := localR
  kt := killed_tape v
  tapeAdd := by
    intro L h s t hs ht
    rw [← h.add (tape_add_seq v hs ht) (killedLocal (killed_tape v (add_nonneg hs ht))),
      shift_val h (killedLocal (killed_tape v hs))]
  swap := fun h X Y hx => semi_iso h (braid_on X Y) (braid_iso X Y) hx
  redEpi := by
    intro A X f L h a e s hs
    exact semi_epi h (pair_on (Arr.on_self (v.tape s).id) a)
      (tensor_epi (Ob.epi_id _) e) (killedLocal (killed_red v hs A))
  redEq := red_eq

theorem exact_value (h : Semilength v L) (a : g.On X Y) (e : Exact f g)
    (ep : g.Epi) (hx : v.Local X) : L (X.sub f.im) + L Y = L X := by
  rw [e.eq]
  exact h.add (epi_seq a ep) hx

theorem image_le (h : Semilength v L) (a : f.On X Y) (hx : v.Local X) :
    L (Y.sub f.im) ≤ L X := by
  have e := h.add (seq_im f) (show v.Local f.src by rw [a.src];exact hx)
  rw [a.tgt,a.src] at e
  exact (le_add_of_nonneg_left (h.nonneg _)).trans e.le

theorem subadd (h : Semilength v L) (ses : SES A X B) (hx : v.Local X) (Y : W.C.Ob) :
    L (X*Y) ≤ L (A*Y) + L (B*Y) := by
  obtain ⟨i,p,hi,hp,e⟩ := ses
  have a := exact_value h (pair_on hp (show Y.id.On Y Y from ⟨rfl,rfl⟩))
    (RightExact.exact Y e.toExact e.epi) (RightExact.epi Y e.epi) (localR hx Y)
  rw [← a]
  exact add_le_add_left (image_le h (pair_on hi (show Y.id.On Y Y from ⟨rfl,rfl⟩))
    (localR (local_mono hi e.mono hx) Y)) _

end EvalReduction.Core.KdLocal
end

/- Adapted from openai/math, BSD/RADCOM/C04/Eval/Envelope.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Use the right transition on the bundle instead of centrality of the shift. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core.KdLocal
variable {C : Sheet} [C.Tensor] [C.Rectangle] {X Y : C.Ob}

theorem unit_swap (X : C.Ob) : (1 : C.Ob).swap X = X.id := by
  let f := (1 : C.Ob).swap X
  have a : f.On X X := by simpa only [one_mul, mul_one] using braid_on (1 : C.Ob) X
  have e : ((1 : C.Ob)*1).swap X =
      (((1 : C.Ob).swap X) * (1 : C.Ob).id).comp ((1 : C.Ob).id * ((1 : C.Ob).swap X)) :=
    Tensor.braid_mul 1 1 X
  rw [one_mul,Tensor.id_one,mul_one,one_mul] at e
  exact (braid_iso (1 : C.Ob) X).1.cancel (a.tgt.trans a.src.symm) a.src.symm
    (e.symm.trans (Arr.comp_id a.src).symm)

theorem unit_comm {U V : C.Cut} (u : U ≤ (1 : C.Ob).full) (w : V ≤ X.full) : V*U = U*V := by
  have e := Rectangle.map_swap u w
  change ((1 : C.Ob).swap X).map (U*V) = V*U at e
  have le := ClosureP02DomChargeSpecAux.mul_le_mul_cut u w
  rw [Rectangle.full_one,one_mul] at le
  rw [unit_swap,Ob.map_id,inf_eq_left.mpr le] at e
  exact e.symm

section
variable [C.Ab] [C.RightExact] {i j p q : C.Arr}
theorem pullback_kernel (ep : p.Epi) (eq : q.Epi) (jp : j.tgt = p.src) (qi : q.tgt = i.src)
    (jq : j.src = q.src) (comm : p.comp j = i.comp q) (ker : j.map q.ker = p.ker) (T : C.Ob) :
    (i*T.id).ker = (q*T.id).map (j*T.id).ker := by
  have mk : (j*T.id).map (q*T.id).ker = (p*T.id).ker := by
    rw [ker_tensor_r eq,ker_tensor_r ep,Rectangle.map_mul (by rw [jq];exact q.ker_le_full)
      (show T.full ≤ T.id.src.full from le_rfl),Ob.map_id,inf_idem,ker]
  have a : (q*T.id).tgt = (i*T.id).src := by
    rw [Tensor.tgt_mul,Tensor.src_mul,qi,Ob.src_id,Ob.tgt_id]
  have b : (j*T.id).tgt = (p*T.id).src := by
    rw [Tensor.tgt_mul,Tensor.src_mul,jp,Ob.src_id,Ob.tgt_id]
  have c : (q*T.id).ker ≤ (j*T.id).src.full := by
    rw [Tensor.src_mul,jq,← Tensor.src_mul]; exact Arr.ker_le_full _
  have l : (i*T.id).ker ≤ (q*T.id).tgt.full := by rw [a];exact Arr.ker_le_full _
  rw [← (tensor_epi eq T.epi_id).map_comap l,← Arr.ker_comp a,← mul_comp_right qi,
    ← comm,mul_comp_right jp,Arr.ker_comp b,← mk,Arr.comap_map,inf_eq_left.mpr c,
    Arr.map_sup,Arr.map_ker,sup_bot_eq]
end

section
variable {W : Coh} {v : W.Place} {s : ℝ} {A B D E : W.C.Ob} {i j p q d : W.C.Arr}

theorem tail_cover (v : W.Place) (s : ℝ) (Y : W.C.Ob) :
    ∃ d : W.C.Arr, d.On (v.shift (-s) Y) (tail v s Y) ∧ d.Epi ∧
      (Y.incl (v.power s Y)).comp d = v.incoming s Y := by
  have eq : (v.incoming s Y).im = (Y.incl (v.power s Y)).im := (Ob.im_incl (pow_le ..)).symm
  obtain ⟨d,a,e,_,im⟩ := factor_mono (Y.mono_incl _) ((in_on v s Y).tgt.trans
    (Y.tgt_incl _).symm) eq.le
  exact ⟨d,⟨a.src.trans (in_on v s Y).src,a.tgt⟩,
    im.trans (by rw [eq,Arr.comap_im,a.tgt]),e⟩

theorem source_bundle (m : j.Mono) (b : W.Bundle j.tgt) : W.Bundle j.src := by
  apply (W.bundle_iff j.src).mpr
  intro U u z
  have h : W.η.cut (j.map U) = ⊥ := by
    rw [W.η.cut_map (f := j) (U := U) (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) u,z,Arr.map_bot]
  have e := (W.bundle_iff j.tgt).mp b (j.map_le_full U) h
  exact bot_unique (((Arr.map_eq_bot_iff u).mp e).trans m.le)

theorem bundle_defect (mj : j.Mono) (hc : W.Bundle j.src) (pow : v.power s j.tgt ≤ j.im)
    (hd : d.On (v.shift (-s) D) (tail v s D))
    (comp : (D.incl (v.power s D)).comp d = v.incoming s D) :
    (j * (v.shift (-s) D).id).ker ≤ (j.src.id * d).ker := by
  let l := stepOne v s
  have t : (j.tgt.id*l).tgt = j.tgt := by rw [Tensor.tgt_mul,Ob.tgt_id,(step_on v s).tgt,mul_one]
  have b : (j.tgt.id*l).im ≤ j.im := by
    rw [tensor_im,Ob.im_id,unit_comm (step_le v s) (le_refl j.tgt.full)]
    exact (power_formula v s j.tgt).ge.trans pow
  obtain ⟨g,hg,cg,_,_⟩ := factor_mono mj t b
  have h : j.src.id*l = g.comp (j*l.src.id) := by
    refine mj.cancel ?_ ?_ ?_
    · rw [Tensor.tgt_mul,Ob.tgt_id,show l.tgt = 1 from (step_on v s).tgt,mul_one]
    · exact hg.tgt
    rw [← Arr.comp_assoc,cg,← tensor_factor' j l]
    have e := tensor_factor j l
    rw [show l.tgt = 1 from (step_on v s).tgt,Tensor.id_one,mul_one] at e
    exact e.symm
  have eq : (j.src.id * v.incoming s D).ker = (j.src.id * d).ker := by
    have mid : d.tgt = (D.incl (v.power s D)).src := hd.tgt
    rw [← comp,mul_comp_left mid]
    exact (tensor_flat_left hc.flat (D.mono_incl _)).ker_comp
      (by rw [Tensor.tgt_mul,Tensor.src_mul,mid,Ob.tgt_id,Ob.src_id])
  have mid : (j*l.src.id).tgt = g.src := by rw [Tensor.tgt_mul,Ob.tgt_id,hg.src,Tensor.src_mul,Ob.src_id]
  rw [← eq,show v.incoming s D = l * D.id from rfl,← mul_assoc,h,mul_comp_right mid,
    mul_assoc,← Tensor.id_mul,show l.src = v.line (-s) from (step_on v s).src]
  exact Arr.ker_le_ker_comp _ _

theorem defect_ker (a : i.On A B) (m : i.Mono) (k : v.Killed s B)
    (hd : d.On (v.shift (-s) D) (tail v s D)) (ed : d.Epi)
    (comp : (D.incl (v.power s D)).comp d = v.incoming s D) :
    (i * (v.shift (-s) D).id).ker ≤ (A.id*d).ker := by
  obtain ⟨p,t,b,ep⟩ := W.exists_cover B
  let j := p.src.incl (p.comap i.im)
  have mj : j.Mono := Ob.mono_incl ..
  have jt : j.tgt = p.src := Ob.tgt_incl ..
  have ij : j.im = p.comap i.im := Ob.im_incl (p.comap_le_full _)
  have le : p.ker ≤ j.im := (p.ker_le_comap _).trans ij.ge
  have pow : v.power s j.tgt ≤ j.im := by
    rw [jt]
    apply le_trans _ le
    apply (Arr.map_eq_bot_iff (pow_le ..)).mp
    apply bot_unique
    exact (power_mono_arrow v s p).trans (by rw [t,k.power])
  have pj : (p.comp j).im = i.im := by
    rw [Arr.im_comp,ij,ep.map_comap (by rw [t,← a.tgt];exact i.im_le_full)]
  obtain ⟨q,hq,cq,kq,iq⟩ := factor_mono (f := p.comp j) m (t.trans a.tgt.symm) pj.le
  have eq : q.Epi := iq.trans (by rw [pj,Arr.comap_im,hq.tgt])
  have ker : j.map q.ker = p.ker := by rw [kq,Arr.ker_comp jt,Arr.map_comap_of_le le]
  rw [pullback_kernel ep eq jt hq.tgt hq.src.symm cq.symm ker]
  have e := bundle_defect mj (source_bundle mj (by rw [jt];exact b)) pow hd comp
  refine ((q * (v.shift (-s) D).id).map_mono e).trans ?_
  have l : d.ker ≤ (v.shift (-s) D).full := by rw [← hd.src];exact d.ker_le_full
  rw [ker_tensor_l ed,ker_tensor_l ed,Rectangle.map_mul
    (show j.src.full ≤ q.src.full by rw [hq.src];exact le_rfl)
    (show d.ker ≤ (v.shift (-s) D).id.src.full from l),Ob.map_id,inf_eq_left.mpr l,
    Arr.map_full (show q.src = j.src from hq.src),eq,hq.tgt,a.src]
end
end EvalReduction.Core.KdLocal
end

/- Construction of the filtration and layer operations on a strict cohort. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core.KdLocal
variable {W : Coh} [W.Strict] {v : W.Place} {L : W.C.Ob → ℝ}
  {A B X Y : W.C.Ob} {f g : W.C.Arr} {s : ℝ}

theorem id_on {C : Sheet} (A : C.Ob) : A.id.On A A := ⟨rfl,rfl⟩

theorem shift_right (h : Ray v L) (hx : v.Local (X*Y)) (t : ℝ) :
    v.Local (X*v.shift t Y) ∧ L (X*v.shift t Y) = L (X*Y) := by
  have a := pair_on (braid_on X (v.line t)) (id_on Y)
  rw [mul_assoc,mul_assoc] at a
  have b := tensor_iso_right (braid_iso X (v.line t)) Y
  have l := local_mono a b.1 (localL hx (v.line t))
  exact ⟨l,(semi_iso h.toSemilength a b l).trans (shift_val h hx t)⟩

theorem semi_sub (h : Semilength v L) {U V : W.C.Cut} (e : U ≤ V) (hx : v.Local X) :
    L (X.sub U) ≤ L (X.sub V) := by
  have q := h.add (proj_seq X V U) (local_mono (X.incl_on V) (X.mono_incl V) hx)
  rw [inf_eq_right.mpr e] at q
  exact (le_add_of_nonneg_right (h.nonneg _)).trans q.le

theorem epi_image (h : Semilength v L) (a : f.On A X) (b : g.On A B) (eg : g.Epi)
    (le : f.ker ≤ g.ker) (ha : v.Local A) : L B ≤ L (X.sub f.im) := by
  have q := h.add (seq_im f) (by rw [a.src];exact ha)
  rw [a.src,a.tgt] at q
  linarith [h.add (epi_seq b eg) ha,semi_sub h le ha]

theorem defect_bound (h : Ray v L) (ses : SES A X B) (hx : v.Killed s X) (Y : W.C.Ob) :
    L (A * tail v s Y) ≤ L (X * Y) - L (B * Y) := by
  obtain ⟨d,hd,ed,comp⟩ := tail_cover v s Y
  obtain ⟨i,p,hi,hp,he⟩ := ses
  have lx := killedLocal hx
  have la := local_mono hi he.mono lx
  have lb := local_epi hp he.epi lx
  let T := v.shift (-s) Y
  have a := epi_image h.toSemilength (pair_on hi (id_on T)) (pair_on (id_on A) hd)
    (tensor_epi A.epi_id ed) (defect_ker hi he.mono hx hd ed comp) (localR la T)
  have b := exact_value h.toSemilength (pair_on hp (id_on T))
    (RightExact.exact T he.toExact he.epi) (RightExact.epi T he.epi) (localR lx T)
  rw [← (shift_right h (localR lx Y) (-s)).2,← (shift_right h (localR lb Y) (-s)).2]
  exact le_sub_iff_add_le.mpr ((add_le_add_left a _).trans b.le)

theorem zero_mul_ob (X : W.C.Ob) : (0 : W.C.Ob)*X = 0 := by
  apply StrictZero.eq_zero
  rw [Rectangle.full_mul,Ob.full_zero,Rectangle.bot_mul]

theorem filtration (v : W.Place) : Filtration v where
  toBasics := basics v
  diamond := SES.diamond
  assoc := SES.assoc
  idSeq := SES.identity
  kRight := by
    rintro A X B s ⟨i,p,hi,hp,e⟩ k
    exact killed_epi hp e.epi k
  kLeft := killed_left
  seqL := by
    rintro A X B Z ⟨i,p,hi,hp,e⟩ b
    exact ⟨_,_,pair_on (id_on Z) hi,pair_on (id_on Z) hp,tensor_seq_l b.flat e⟩
  seqR := by
    rintro A X B Z ⟨i,p,hi,hp,e⟩ b
    exact ⟨_,_,pair_on hi (id_on Z),pair_on hp (id_on Z),tensor_seq_r b.flat e⟩
  subadd := subadd
  factor := by
    intro L X Z M p h hp ep hx
    exact semi_epi h (pair_on (id_on X) hp) (tensor_epi X.epi_id ep) (localR hx M)
  defect := defect_bound
  zeroMul := by
    intro L h Y
    rw [zero_mul_ob,semi_zero h.toSemilength]

theorem layers (v : W.Place) : Layers v where
  toFiltration := filtration v
  reduction := reduction v
  kTail := killed_tail
  kMono := killed_later
  kZero := killed_zero v _
  kRed := killed_red v
  tailZero := by
    intro s
    have q : v.power s 0 = ⊥ := bot_unique ((pow_le v s 0).trans Ob.full_zero.le)
    rw [tail,q,sub_bot]
  sum := local_sum
  add := by
    intro L X Y h hx hy
    exact (h.add ⟨X.inl Y,X.snd Y,⟨rfl,rfl⟩,⟨rfl,rfl⟩,Ob.shortExact_inl_snd⟩ (local_sum hx hy)).symm
  ltMul := by
    intro L X Y h hx s
    obtain ⟨d,hd,ed,_⟩ := tail_cover v s Y
    have a := shift_right h hx (-s)
    exact (semi_epi h.toSemilength (pair_on (id_on X) hd) (tensor_epi X.epi_id ed) a.1).trans a.2.le
  redMul := by
    intro L X Y h hx s
    exact semi_epi h.toSemilength (pair_on (reduce_on v s X) (id_on Y))
      (tensor_epi (reduce_epi v s X) Y.epi_id) hx

theorem of_rectangles (r : ∀ {W : Coh} [W.Strict] (v : W.Place), Rectangles v) :
    Conjectures.Bsd.SeedC04.EvalTheory := by
  refine of_algebra (fun v => layers v) ?_ r
  intro W h v
  letI := layers v
  exact cut_lift v

end EvalReduction.Core.KdLocal
end

/- Evaluation of regular specialization rectangles by saturation and flatness.
   The inclusion of a subobject stays monic after tensoring by a bundle. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR ClosureP02DomChargeSpecAux
namespace EvalReduction.Core.KdLocal
variable {W : Coh} [W.Strict] {v : W.Place} {A B X Y : W.C.Ob}
  {R : W.G.Cut} {U V : W.C.Cut} {l : W.C.LocLen} {s : ℝ}

theorem map_reduce (v : W.Place) (s : ℝ) (u : U ≤ X.full) :
    (v.reduce s X).map U = (v.tape s).full * U := by
  have e : (1 : W.C.Ob).full ≤ (v.tapeProj s).src.full :=
    (congrArg Ob.full (tape_on v s).src.symm).le
  have a := Rectangle.map_mul (f := v.tapeProj s) (g := X.id) e
    (show U ≤ X.id.src.full from u)
  rw [Arr.map_full (tape_on v s).src,tape_epi,(tape_on v s).tgt,Ob.map_id,inf_eq_left.mpr u,
    Rectangle.full_one,one_mul] at a
  exact a

theorem tape_mul_cut (k : v.Killed s X) (u : U ≤ X.full) :
    (v.tape s).full * U = U := by
  rw [← map_reduce v s u,reduce_id k,Ob.map_id,inf_eq_left.mpr u]

theorem mono_val {f : W.C.Arr} (m : f.Mono) (u : U ≤ f.src.full)
    (h : l.Local f.src.full) : l (f.map U) = l U := by
  have e := l.map f (h.of_le u) u
  rw [m,inf_bot_eq,l.zero,add_zero] at e
  exact e

theorem sat_val (loc : ∀ X : W.C.Ob, l.Local X.full ↔ v.Local X)
    (h : IsState v l.obj) (ha : W.Reg A R) (hx : v.Local X) :
    l (W.sat A R * X.full) = len R * l.obj X := by
  obtain ⟨⟨u,b⟩,r⟩ := sat_spec ha
  have e := cut_quot_tensor l u ((loc _).mpr (localL hx A))
  have z := phi_quot (fun U => len (W.η.cut U)) (rho_map W.η) A (W.sat A R) u
  rw [rho_full,rho_full,r] at z
  rw [h.bundle b hx,h.bundle ha.bundle hx] at e
  linear_combination e - l.obj X * z

theorem sat_cut (loc : ∀ X : W.C.Ob, l.Local X.full ↔ v.Local X)
    (h : IsState v l.obj) (ha : W.Reg A R) (hx : v.Local X) (u : U ≤ X.full) :
    l (W.sat A R * U) = len R * l U := by
  have hl := local_mono (X.incl_on U) (X.mono_incl U) hx
  have k := (sat_spec ha).1.le
  have e := mono_val (l := l) (tensor_flat_left ha.bundle.flat (X.mono_incl U))
    (U := W.sat A R * (X.sub U).full)
    (by rw [Tensor.src_mul,Ob.src_id,Ob.src_incl];exact prod_le k le_rfl)
    (by rw [Tensor.src_mul,Ob.src_id,Ob.src_incl];exact (loc _).mpr (localL hl A))
  rw [Rectangle.map_mul (show W.sat A R ≤ A.id.src.full from k)
      (show (X.sub U).full ≤ (X.incl U).src.full from le_rfl),
    Ob.map_id,inf_eq_left.mpr k,Arr.map_full (X.incl_on U).src,Ob.im_incl u,
    sat_val loc h ha hl] at e
  have a := mono_val (l := l) (X.mono_incl U) le_rfl ((loc _).mpr hl)
  rw [Arr.map_full rfl,Ob.im_incl u] at a
  exact e.trans (congrArg (len R * ·) a.symm)

theorem regular_rect (loc : ∀ X : W.C.Ob, l.Local X.full ↔ v.Local X)
    (h : IsState v l.obj) (hs : 0 ≤ s) (ha : W.Reg A R) (u : U ≤ (v.red s B).full) :
    l (v.spec s A R * U) = l (v.spec s A R) * l U / s := by
  letI := layers v
  have ht := local_tape v hs
  have hb := killed_red v hs B
  have le := (sat_spec ha).1.le
  rw [v.spec_reg hs ha]
  change l ((v.tape s).full * W.sat A R * U) = l ((v.tape s).full * W.sat A R) * l U / s
  rw [mul_assoc,tape_mul_cut (killed_left hb A) (prod_le le u),
    sat_cut loc h ha (killedLocal hb) u,
    swap_val l le le_rfl ((loc _).mpr (localL ht A)),sat_val loc h ha ht,h.tape hs]
  rcases hs.eq_or_lt with z|p
  · subst s
    rw [red_zero v] at u
    rw [bot_unique u,l.zero,mul_zero,mul_zero,zero_div]
  · field_simp

end EvalReduction.Core.KdLocal
end

/- Modified from openai/math, BSD/RADCOM/C04/Eval/Specialization.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Explicit use of the braid replaces strict commutation with shifts. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace EvalReduction.Core.KdLocal
variable {W : Coh} [W.Strict] {v : W.Place} {A B X Y : W.C.Ob}
  {R : W.G.Cut} {U V : W.C.Cut} {L : W.C.Ob → ℝ} {s : ℝ} {f : W.C.Arr}

theorem degree_iso (a : f.On A B) (i : f.Iso) : W.d A = W.d B := by
  have e := W.charge.obj_iso i
  rw [a.src,a.tgt] at e
  exact e

theorem epi_iso (a : f.On A B) (e : f.Epi) (h : v.Local A) (d : W.d A = W.d B) :
    f.Iso := by
  have z := degree_add (epi_seq a e)
  have k : W.d (A.sub f.ker) = 0 := by linarith
  have t := local_tor (local_mono (A.incl_on f.ker) (A.mono_incl _) h)
  have b : (A.sub f.ker).full = ⊥ := by
    by_contra ne
    exact k.not_gt (W.tor_pos t ne)
  have le : f.ker ≤ A.full := by rw [← a.src];exact f.ker_le_full
  refine ⟨?_,e⟩
  change f.ker = ⊥
  rw [← Ob.im_incl le,Arr.im,Ob.src_incl,b,Arr.map_bot]

theorem double_tail (hs : 0 ≤ s) (k : v.Killed (s+s) Y)
    (d : W.d Y = W.d (v.red s Y) + W.d (v.red s Y)) :
    ∃ g : W.C.Arr, g.On (v.shift (-s) (v.red s Y)) (tail v s Y) ∧ g.Iso := by
  obtain ⟨q,hq,eq,_⟩ := tail_cover v s Y
  have kt := killed_tail hs hs k
  have kr := killed_red v hs Y
  have u := pair_on (braid_on (v.line (-s)) (v.tape s)) (id_on Y)
  rw [mul_assoc,mul_assoc] at u
  have w := pair_on (id_on (v.tape s)) hq
  rw [show v.tape s * tail v s Y = tail v s Y from red_eq kt] at w
  have mid := u.tgt.trans w.src.symm
  have a := u
  let g := ((v.tape s).id*q).comp ((v.line (-s)).swap (v.tape s) * Y.id)
  have hg : g.On (v.shift (-s) (v.red s Y)) (tail v s Y) := ⟨a.src,w.tgt⟩
  have eg : g.Epi := (tensor_epi (Ob.epi_id _) eq).comp
    (tensor_epi (braid_iso _ _).2 Y.epi_id) mid
  refine ⟨g,hg,epi_iso hg eg (localL (killedLocal kr) _) ?_⟩
  rw [Coh.Place.shift,W.d_mul (v.isLine _).bundle,rank_line,
    show W.r (v.red s Y) = 0 from local_tor (killedLocal kr),mul_zero,add_zero,one_mul]
  linarith [degree_add (reduction v s Y)]

def FlatValue (v : W.Place) (L : W.C.Ob → ℝ) (s : ℝ) (A : W.C.Ob) :=
  v.Killed s A ∧ ∀ ⦃X⦄, v.Killed s X → L (A*X) = L A * L X / s

theorem flat_transport (h : IsState v L) (k : FlatValue v L s A) (a : f.On A B) (i : f.Iso) :
    FlatValue v L s B := by
  refine ⟨killed_epi a i.2 k.1,?_⟩
  intro X hx
  have la := killedLocal k.1
  rw [← semi_iso h.toSemilength (pair_on a (id_on X)) (tensor_iso_right i X) (localR la X),
      ← semi_iso h.toSemilength a i la,k.2 hx]

theorem flat_double (h : IsState v L) (c : v.Crosses L) (hs : 0 < s)
    (k : v.Killed (s+s) Y) (d : W.d Y = W.d (v.red s Y) + W.d (v.red s Y)) :
    FlatValue v L s (v.red s Y) := by
  have kr := killed_red v hs.le Y
  have lr := killedLocal kr
  obtain ⟨g,a,i⟩ := double_tail hs.le k d
  refine ⟨kr,?_⟩
  intro X kx
  have e := semi_iso h.toSemilength a i (localL lr _)
  rw [shift_val h.toRay lr] at e
  have sr := shift_right h.toRay (localL lr X) (-s)
  have m := semi_iso h.toSemilength (pair_on (id_on X) a) (tensor_iso_left i X) sr.1
  rw [sr.2] at m
  have p : L (X * v.red s Y) = L (X*Y) := by
    rw [semi_iso h.toSemilength (braid_on X (v.red s Y)) (braid_iso ..) (localL lr X),
        semi_iso h.toSemilength (braid_on X Y) (braid_iso ..) (localR (killedLocal kx) Y),
        Coh.Place.red,mul_assoc,show v.tape s * (Y*X) = Y*X from red_eq (killed_left kx Y)]
  have lo : s * L (X * tail v s Y) ≤ L X * L (v.red s Y) := (c hs kx (killedLocal k)).1
  have hi : L X * L (v.red s (tail v s Y)) ≤ s * L (X*Y) := (c hs kx (killedLocal k)).2
  rw [← m] at lo
  rw [red_eq (killed_tail hs.le hs.le k),← e,← p] at hi
  rw [semi_iso h.toSemilength (braid_on (v.red s Y) X) (braid_iso ..) (localR lr X),
    eq_div_iff hs.ne',mul_comm _ s,mul_comm (L (v.red s Y))]
  exact lo.antisymm hi

theorem flat_red (h : IsState v L) (hs : 0 < s) (b : W.Bundle A) :
    FlatValue v L s (v.red s A) := by
  letI := layers v
  refine ⟨killed_red v hs.le A,?_⟩
  intro X kx
  rw [h.red hs.le b,Coh.Place.red,mul_assoc,show v.tape s * (A*X) = A*X from red_eq (killed_left kx A),
    h.bundle b (killedLocal kx),eq_div_iff hs.ne']
  ring

end EvalReduction.Core.KdLocal
end

/- Modified from openai/math, BSD/RADCOM/C04/Eval/Specialization.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   A nonzero cut determines its ambient object uniquely. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace EvalReduction.Core.KdLocal
variable {W : Coh} [W.Strict] {v : W.Place} {A B X Y : W.C.Ob}
  {R : W.G.Cut} {U V : W.C.Cut} {L : W.C.Ob → ℝ} {s t : ℝ} {f : W.C.Arr}

def Q (v : W.Place) (s : ℝ) (A : W.C.Ob) (R : W.G.Cut) := (v.red s A).quot (v.spec s A R)

theorem killed_Q (v : W.Place) (hs : 0 ≤ s) (A : W.C.Ob) (R : W.G.Cut) :
    v.Killed s (Q v s A R) :=
  killed_epi (Ob.proj_on ..) (Ob.epi_proj ..) (killed_red v hs A)

theorem red_degree (v : W.Place) (hs : 0 ≤ s) (b : W.Bundle A) :
    W.d (v.red s A) = v.weight * s * W.r A := by
  have t : W.d (v.tape s) = v.weight*s := ClosureP02DomChargeSpecAux.tape_d v hs
  have r : W.r (v.tape s) = 0 := ClosureP02DomChargeSpecAux.tape_r v hs
  rw [Coh.Place.red,degree_iso (braid_on (v.tape s) A) (braid_iso ..),
    W.d_mul b,t,r,mul_zero,add_zero,mul_comm]

theorem Q_degree (e : v.Extended) (hs : 0 ≤ s) (a : W.Host A R) :
    W.d (Q v s A R) = v.weight * s * (W.r A - len R) := by
  have z : W.d (Q v s A R) = W.d (v.red s A) - W.charge (v.spec s A R) :=
    W.charge.obj_quot _ _ (e.spec_le hs a)
  rw [z,red_degree v hs a.bundle,e.charge_spec hs a,mul_sub]

theorem Q_lift (e : v.Extended) (hs : 0 ≤ s) (st : s ≤ t) (a : W.Host A R)
    (ne : v.spec s A R ≠ ⊥) :
    ∃ g : W.C.Arr, g.On (v.red s (Q v t A R)) (Q v s A R) ∧ g.Iso := by
  let p := (v.tape s).id * (v.red t A).proj (v.spec t A R)
  let q := (v.red s A).proj (v.spec s A R)
  have ep : p.Epi := tensor_epi (Ob.epi_id _) (Ob.epi_proj ..)
  have eq : q.Epi := Ob.epi_proj ..
  have b : v.red s (v.red t A) = v.red s A := by
    by_contra hn
    have u : v.spec s A R ≤ (v.red s (v.red t A)).full := by
      rw [← e.down_spec hs st a]
      exact (Arr.map_le_full ..).trans (congrArg Ob.full (reduce_on v s (v.red t A)).tgt).le
    exact ne (bot_unique (Ob.full_disjoint hn u (e.spec_le hs a)))
  have hp : p.On (v.red s A) (v.red s (Q v t A R)) := by
    have h := pair_on (id_on (v.tape s)) ((v.red t A).proj_on (v.spec t A R))
    rw [show v.tape s * v.red t A = v.red s A from b] at h
    exact h
  have hq : q.On (v.red s A) (Q v s A R) := Ob.proj_on ..
  have k : p.ker = q.ker := by
    unfold p q
    rw [ker_tensor_l (Ob.epi_proj ..),Ob.ker_proj (e.spec_le (hs.trans st) a),
      Ob.ker_proj (e.spec_le hs a),← map_reduce v s (e.spec_le (hs.trans st) a)]
    exact e.down_spec hs st a
  obtain ⟨g,hg,_,ig,kg⟩ := factor_epi ep (f := q) (hq.src.trans hp.src.symm) k.le
  refine ⟨g,⟨hg.src.trans hp.tgt,hg.tgt.trans hq.tgt⟩,?_,?_⟩
  · exact kg.trans (by rw [← k,Arr.map_ker])
  · exact ig.trans (by rw [hg.tgt];exact eq)

theorem flat_Q (h : IsState v L) (c : v.Crosses L) (e : v.Extended)
    (hs : 0 < s) (a : W.Host A R) (ne : v.spec s A R ≠ ⊥) : FlatValue v L s (Q v s A R) := by
  obtain ⟨g,hg,i⟩ := Q_lift e hs.le (show s ≤ s+s by linarith) a ne
  refine flat_transport h (flat_double h c hs (killed_Q v (add_nonneg hs.le hs.le) A R) ?_) hg i
  rw [degree_iso hg i,Q_degree e (add_nonneg hs.le hs.le) a,Q_degree e hs.le a]
  ring

end EvalReduction.Core.KdLocal
end

/- Modified from openai/math, BSD/RADCOM/C04/Eval/Specialization.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Here the extended and regular cases are handled separately. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core.KdLocal
variable {W : Coh} [W.Strict] {v : W.Place} {A B X Y : W.C.Ob}
  {R : W.G.Cut} {U V : W.C.Cut} {l : W.C.LocLen} {s : ℝ} {f : W.C.Arr}

theorem epi_val (a : f.On X Y) (e : f.Epi) (h : l.Local X.full) :
    l.obj Y + l f.ker = l.obj X := by
  have z := l.map f (U := f.src.full) (by rw [a.src];exact h) le_rfl
  rw [inf_eq_right.mpr f.ker_le_full,Arr.map_full rfl,e,a.tgt,a.src] at z
  exact z

theorem length_quot (h : l.Local X.full) (u : U ≤ X.full) :
    l.obj (X.quot U) = l.obj X - l U := by
  have a := epi_val (X.proj_on U) (X.epi_proj U) h
  rw [Ob.ker_proj u] at a
  exact eq_sub_of_add_eq a

theorem flat_cut (loc : ∀ X : W.C.Ob, l.Local X.full ↔ v.Local X)
    (hx : FlatValue v l.obj s X) (ky : v.Killed s Y) (u : U ≤ Y.full) :
    l (X.full * U) = l.obj X * l U / s := by
  have a := epi_val (pair_on (id_on X) (Y.proj_on U)) (tensor_epi X.epi_id (Y.epi_proj U))
    ((loc _).mpr (localR (killedLocal hx.1) Y))
  rw [ker_tensor_l (Y.epi_proj U),Ob.ker_proj u,
    hx.2 (killed_epi (Y.proj_on U) (Y.epi_proj U) ky),hx.2 ky,
    length_quot ((loc _).mpr (killedLocal ky)) u,mul_sub,sub_div] at a
  linarith

theorem extended_rect (loc : ∀ X : W.C.Ob, l.Local X.full ↔ v.Local X)
    (h : IsState v l.obj) (c : v.Crosses l.obj) (e : v.Extended)
    (hs : 0 < s) (a : W.Host A R) (b : W.Bundle B) (u : U ≤ (v.red s B).full)
    (ne : v.spec s A R ≠ ⊥) :
    l (v.spec s A R * U) = l (v.spec s A R) * l U / s := by
  have ka := killed_red v hs.le A
  have kb := killed_red v hs.le B
  let p := (v.red s A).proj (v.spec s A R)
  let Y := v.red s B
  have ep : p.Epi := Ob.epi_proj ..
  have sp : p.src = v.red s A := Ob.src_proj ..
  have tp : p.tgt = Q v s A R := rfl
  have lv := ((loc _).mpr (localR (killedLocal ka) Y)).of_le
    (prod_le (le_refl (v.red s A).full) u)
  have z := l.map (p * Y.id) lv (by rw [Tensor.src_mul,sp,Ob.src_id];exact prod_le le_rfl u)
  have k : p.ker = v.spec s A R := Ob.ker_proj (e.spec_le hs.le a)
  rw [ker_tensor_r ep,k,inf_comm,show v.spec s A R * Y.full ⊓ (v.red s A).full * U =
      v.spec s A R * U from e.exchange hs.le a b u,
    Rectangle.map_mul (show (v.red s A).full ≤ p.src.full by rw [sp])
      (show U ≤ Y.id.src.full from u),Arr.map_full sp,ep,tp,Ob.map_id,
    inf_eq_left.mpr (show U ≤ Y.full from u),
    flat_cut loc (flat_Q h c e hs a ne) kb u,flat_cut loc (flat_red h hs a.bundle) kb u] at z
  unfold Q at z
  rw [length_quot ((loc _).mpr (killedLocal ka)) (e.spec_le hs.le a),sub_mul,sub_div] at z
  linarith

theorem rectangles (v : W.Place) : Rectangles v where
  rect := by
    intro l loc h c s A R B U hs a b u
    rcases a.ok with e|r
    · rcases hs.eq_or_lt with z|p
      · subst s
        letI := layers v
        rw [red_zero v] at u
        rw [bot_unique u,Rectangle.mul_bot,l.zero,mul_zero,zero_div]
      by_cases n : v.spec s A R = ⊥
      · rw [n,Rectangle.bot_mul,l.zero,zero_mul,zero_div]
      exact extended_rect loc h c e p a.toHost b u n
    · exact regular_rect loc h hs r u

end EvalReduction.Core.KdLocal
end

theorem Conjectures.Bsd.DegreeRigidity.evaluation : Conjectures.Bsd.SeedC04.EvalTheory :=
  EvalReduction.Core.KdLocal.of_rectangles (fun v => EvalReduction.Core.KdLocal.rectangles v)
