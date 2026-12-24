import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10
import Conjectures.Bsd.MegaSatPageCompactness.Links

/- SPDX-License-Identifier: Apache-2.0
Proof of `Conjectures.Bsd.MegaSatPageCompactness`:
`UPTheory → LimitTheory.{1} → Coh.Ink.PageCompactness`, adapted from
openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
(`Hub/Ink/Compact.lean`).
-/

noncomputable section
namespace Conjectures.Bsd.MegaSatPageCompactnessImpl

open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC09C10
open Conjectures.Bsd.RadcomMegaC09C10.Log
open Conjectures.Bsd.RadcomMegaC09C10.Coh
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Ink
open Conjectures.Bsd.MegaSatPageCompactness.SheetAux
open Conjectures.Bsd.MegaSatPageCompactness.UPAux
open Conjectures.Bsd.MegaSatPageCompactness.Links

/-! ## Strictness helpers for `W.η` -/

section EtaStrict
variable (W : SeedC03.Coh) [W.Strict]

lemma eta_ob_zero : W.η.ob 0 = 0 := Map.StrictAdd.zero (F := W.η)
lemma eta_ob_one : W.η.ob 1 = 1 := by
  have h := congrArg Arr.src (Map.StrictMul.unit_one (F := W.η))
  have h1 : (1 : W.G.Arr).src = 1 := by rw [← Tensor.id_one]; rfl
  rw [h1] at h
  exact (W.η.splits.unit_on.src).symm.trans h
lemma eta_ob_plus (X Y : W.C.Ob) : W.η.ob (HasPlus.plus X Y) = HasPlus.plus (W.η.ob X) (W.η.ob Y) := by
  have := congrArg Arr.src (Map.StrictAdd.fst (F := W.η) X Y (Map.Total.all _) (Map.Total.all _))
  rwa [W.η.src_arr] at this
lemma eta_ob_mul (X Y : W.C.Ob) : W.η.ob (X * Y) = W.η.ob X * W.η.ob Y := by
  have h := congrArg Arr.src (Map.StrictMul.split_id (F := W.η) X Y (Map.Total.all _) (Map.Total.all _))
  change (W.η.splits.split X Y).src = (W.η.ob X * W.η.ob Y).id.src at h
  rwa [(W.η.splits.split_on X Y).src] at h

lemma eta_arr_id (X : W.C.Ob) : W.η.arr X.id = (W.η.ob X).id :=
  map_arr_id W.η (Map.Total.all _)
lemma eta_arr_zero (X Y : W.C.Ob) : W.η.arr (X.zero Y) = (W.η.ob X).zero (W.η.ob Y) :=
  map_arr_zero W.η (Map.Total.all _) (Map.Total.all _)
lemma eta_arr_fst (X Y : W.C.Ob) : W.η.arr (X.fst Y) = (W.η.ob X).fst (W.η.ob Y) :=
  Map.StrictAdd.fst (F := W.η) X Y (Map.Total.all _) (Map.Total.all _)
lemma eta_arr_snd (X Y : W.C.Ob) : W.η.arr (X.snd Y) = (W.η.ob X).snd (W.η.ob Y) :=
  Map.StrictAdd.snd (F := W.η) X Y (Map.Total.all _) (Map.Total.all _)
lemma eta_arr_add {f g : W.C.Arr} (hp : f.Par g) : W.η.arr (f + g) = W.η.arr f + W.η.arr g :=
  map_arr_add W.η hp (Map.Total.all _) (Map.Total.all _)
lemma eta_arr_neg (f : W.C.Arr) : W.η.arr (-f) = -W.η.arr f :=
  map_arr_neg W.η (Map.Total.all _) (Map.Total.all _)
lemma eta_arr_comp {g f : W.C.Arr} (h : f.tgt = g.src) :
    W.η.arr (Arr.comp g f) = Arr.comp (W.η.arr g) (W.η.arr f) :=
  map_arr_comp W.η h (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)

lemma eta_arr_inl (X Y : W.C.Ob) : W.η.arr (X.inl Y) = (W.η.ob X).inl (W.η.ob Y) := by
  refine tgt_plus_ext (X := W.η.ob X) (Y := W.η.ob Y)
    (by rw [W.η.src_arr]; rfl)
    (by rw [W.η.tgt_arr]; exact eta_ob_plus W X Y) rfl ?_ ?_
  · rw [← eta_arr_fst W X Y]
    calc Arr.comp (W.η.arr (X.fst Y)) (W.η.arr (X.inl Y))
        = W.η.arr (Arr.comp (X.fst Y) (X.inl Y)) := (eta_arr_comp W rfl).symm
      _ = (W.η.ob X).id := by rw [fst_inl, eta_arr_id W X]
      _ = Arr.comp ((W.η.ob X).fst (W.η.ob Y)) ((W.η.ob X).inl (W.η.ob Y)) := (fst_inl _ _).symm
      _ = Arr.comp (W.η.arr (X.fst Y)) ((W.η.ob X).inl (W.η.ob Y)) := by rw [eta_arr_fst W X Y]
  · rw [← eta_arr_snd W X Y]
    calc Arr.comp (W.η.arr (X.snd Y)) (W.η.arr (X.inl Y))
        = W.η.arr (Arr.comp (X.snd Y) (X.inl Y)) := (eta_arr_comp W rfl).symm
      _ = (W.η.ob X).zero (W.η.ob Y) := by rw [snd_inl, eta_arr_zero W X Y]
      _ = Arr.comp ((W.η.ob X).snd (W.η.ob Y)) ((W.η.ob X).inl (W.η.ob Y)) := (snd_inl _ _).symm
      _ = Arr.comp (W.η.arr (X.snd Y)) ((W.η.ob X).inl (W.η.ob Y)) := by rw [eta_arr_snd W X Y]

lemma eta_arr_inr (X Y : W.C.Ob) : W.η.arr (X.inr Y) = (W.η.ob X).inr (W.η.ob Y) := by
  refine tgt_plus_ext (X := W.η.ob X) (Y := W.η.ob Y)
    (by rw [W.η.src_arr]; rfl)
    (by rw [W.η.tgt_arr]; exact eta_ob_plus W X Y) rfl ?_ ?_
  · rw [← eta_arr_fst W X Y]
    calc Arr.comp (W.η.arr (X.fst Y)) (W.η.arr (X.inr Y))
        = W.η.arr (Arr.comp (X.fst Y) (X.inr Y)) := (eta_arr_comp W rfl).symm
      _ = (W.η.ob Y).zero (W.η.ob X) := by rw [fst_inr, eta_arr_zero W Y X]
      _ = Arr.comp ((W.η.ob X).fst (W.η.ob Y)) ((W.η.ob X).inr (W.η.ob Y)) := (fst_inr _ _).symm
      _ = Arr.comp (W.η.arr (X.fst Y)) ((W.η.ob X).inr (W.η.ob Y)) := by rw [eta_arr_fst W X Y]
  · rw [← eta_arr_snd W X Y]
    calc Arr.comp (W.η.arr (X.snd Y)) (W.η.arr (X.inr Y))
        = W.η.arr (Arr.comp (X.snd Y) (X.inr Y)) := (eta_arr_comp W rfl).symm
      _ = (W.η.ob Y).id := by rw [snd_inr, eta_arr_id W Y]
      _ = Arr.comp ((W.η.ob X).snd (W.η.ob Y)) ((W.η.ob X).inr (W.η.ob Y)) := (snd_inr _ _).symm
      _ = Arr.comp (W.η.arr (X.snd Y)) ((W.η.ob X).inr (W.η.ob Y)) := by rw [eta_arr_snd W X Y]

lemma eta_arr_mul (f g : W.C.Arr) : W.η.arr (f * g) = W.η.arr f * W.η.arr g := by
  have hnat : Arr.comp (W.η.arr f * W.η.arr g) (W.η.split f.src g.src) =
      Arr.comp (W.η.split f.tgt g.tgt) (W.η.arr (f * g)) :=
    Map.Sym.natural (F := W.η) f g (Map.Total.all _) (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)
  rw [Map.StrictMul.split_id (F := W.η) f.src g.src (Map.Total.all _) (Map.Total.all _),
      Map.StrictMul.split_id (F := W.η) f.tgt g.tgt (Map.Total.all _) (Map.Total.all _)] at hnat
  rw [comp_id (by rw [Tensor.src_mul, W.η.src_arr, W.η.src_arr]),
      id_comp (by rw [W.η.tgt_arr, Tensor.tgt_mul, eta_ob_mul W])] at hnat
  exact hnat.symm

lemma eta_arr_swap (X Y : W.C.Ob) : W.η.arr (X.swap Y) = (W.η.ob X).swap (W.η.ob Y) := by
  have hsw : Arr.comp ((W.η.ob X).swap (W.η.ob Y)) (W.η.split X Y) =
      Arr.comp (W.η.split Y X) (W.η.arr (X.swap Y)) :=
    Map.Sym.swap (F := W.η) X Y (Map.Total.all _) (Map.Total.all _)
  rw [Map.StrictMul.split_id (F := W.η) X Y (Map.Total.all _) (Map.Total.all _),
      Map.StrictMul.split_id (F := W.η) Y X (Map.Total.all _) (Map.Total.all _)] at hsw
  rw [comp_id (show ((W.η.ob X).swap (W.η.ob Y)).src = _ from (Tensor.braid_on (W.η.ob X) (W.η.ob Y)).src),
      id_comp (by rw [W.η.tgt_arr, show (X.swap Y).tgt = Y * X from (Tensor.braid_on X Y).tgt, eta_ob_mul W])] at hsw
  exact hsw.symm

lemma expr_eval_atom {I α : Type 1} [Zero α] [HasPlus α] [Monoid α] (g : I → α) (p : I) :
    (Expr.atom p).eval g = g p := rfl
lemma expr_eval_zero {I α : Type 1} [Zero α] [HasPlus α] [Monoid α] (g : I → α) :
    (0 : Expr I).eval g = 0 := rfl
lemma expr_eval_one {I α : Type 1} [Zero α] [HasPlus α] [Monoid α] (g : I → α) :
    (1 : Expr I).eval g = 1 := rfl
lemma expr_eval_plus {I α : Type 1} [Zero α] [HasPlus α] [Monoid α] (g : I → α) (x y : Expr I) :
    (HasPlus.plus x y).eval g = HasPlus.plus (x.eval g) (y.eval g) := by
  induction x, y using Quotient.inductionOn₂; rfl
lemma expr_eval_mul {I α : Type 1} [Zero α] [HasPlus α] [Monoid α] (g : I → α) (x y : Expr I) :
    (x * y).eval g = x.eval g * y.eval g := by
  induction x, y using Quotient.inductionOn₂; rfl

lemma expr_induction {I : Type 1} {P : Expr I → Prop}
    (atom : ∀ p, P (Expr.atom p))
    (zero : P 0)
    (one : P 1)
    (plus : ∀ x y, P x → P y → P (HasPlus.plus x y))
    (mul : ∀ x y, P x → P y → P (x * y)) (x : Expr I) : P x := by
  induction x using Quotient.inductionOn with
  | _ t =>
    induction t with
    | atom p => exact atom p
    | zero => exact zero
    | one => exact one
    | plus a b ha hb => exact plus a.code b.code ha hb
    | mul a b ha hb => exact mul a.code b.code ha hb

lemma coh_bundle_zero : W.Bundle 0 := by
  rw [W.bundle_iff]
  intro U hU _
  exact le_antisymm (hU.trans cut_full_zero.le) bot_le

lemma coh_bundle_plus {A B : W.C.Ob} (hA : W.Bundle A) (hB : W.Bundle B) :
    W.Bundle (HasPlus.plus A B) := by
  rw [W.bundle_iff] at hA hB ⊢
  intro U hU hcut
  have h1 : (A.fst B).map U = ⊥ := by
    refine hA (map_le_full _ _) ?_
    rw [pp_map W.η (A.fst B) U (Map.Total.all _) (Map.Total.all _) hU,
        hcut, MegaSatPageCompactness.SheetAux.map_bot]
  have h2 : (A.snd B).map U = ⊥ := by
    refine hB (map_le_full _ _) ?_
    rw [pp_map W.η (A.snd B) U (Map.Total.all _) (Map.Total.all _) hU,
        hcut, MegaSatPageCompactness.SheetAux.map_bot]
  apply le_antisymm _ bot_le
  intro z hz
  have e1 : (A.fst B) z = 0 := mem_bot_iff.mp (h1 ▸ mem_map.mpr ⟨z, hz, rfl⟩)
  have e2 : (A.snd B) z = 0 := mem_bot_iff.mp (h2 ▸ mem_map.mpr ⟨z, hz, rfl⟩)
  have p := W.C.pair_fst_snd A B z
  change (A.inl B) ((A.fst B) z) + (A.inr B) ((A.snd B) z) = W.C.pr (W.C.plus A B) z at p
  rw [e1, e2, map_zero, map_zero, add_zero, W.C.pr_self (W.C.plus A B) (hU hz)] at p
  exact mem_bot_iff.mpr p.symm

lemma anchors_host_eval {I : Type 1} (A : Anchors W I) (x : Expr I) :
    A.host x = x.eval (fun p => W.η.ob (A.val p)) := by
  induction x using expr_induction with
  | atom p => rfl
  | zero => exact eta_ob_zero W
  | one => exact eta_ob_one W
  | plus x y hx hy =>
    change W.η.ob ((HasPlus.plus x y).eval A.val) = _
    rw [expr_eval_plus, eta_ob_plus W, expr_eval_plus]
    exact congrArg₂ HasPlus.plus hx hy
  | mul x y hx hy =>
    change W.η.ob ((x * y).eval A.val) = _
    rw [expr_eval_mul, eta_ob_mul W, expr_eval_mul]
    exact congrArg₂ (· * ·) hx hy

lemma anchors_bundle {I : Type 1} (A : Anchors W I) (x : Expr I) :
    W.Bundle (A.bun x) := by
  induction x using expr_induction with
  | atom p => exact A.ok p
  | zero => exact coh_bundle_zero W
  | one => exact W.bundle_one
  | plus x y hx hy => rw [Anchors.bun, expr_eval_plus]; exact coh_bundle_plus W hx hy
  | mul x y hx hy => rw [Anchors.bun, expr_eval_mul]; exact hx.mul hy

lemma wire_eval_on {C : Sheet} [C.Tensor] {I : Type 1} (a : I → C.Ob) {w : Wire I}
    (hv : w.Valid) : Arr.On (w.eval a) (w.src.eval a) (w.tgt.eval a) := by
  induction w with
  | id x => exact arr_on_id _
  | zero x y => exact arr_on_zero _ _
  | fst x y => rw [Wire.src, expr_eval_plus]; exact arr_on_fst _ _
  | snd x y => rw [Wire.src, expr_eval_plus]; exact arr_on_snd _ _
  | inl x y => rw [Wire.tgt, expr_eval_plus]; exact arr_on_inl _ _
  | inr x y => rw [Wire.tgt, expr_eval_plus]; exact arr_on_inr _ _
  | add f g ihf ihg => exact ⟨(ihf hv.1).src, (ihf hv.1).tgt⟩
  | neg f ih => exact ⟨(ih hv).src, (ih hv).tgt⟩
  | comp f g ihf ihg => exact ⟨(ihg hv.2.1).src, (ihf hv.1).tgt⟩
  | mul f g ihf ihg =>
    rw [Wire.src, Wire.tgt, expr_eval_mul, expr_eval_mul]
    exact ⟨by change (f.eval a * g.eval a).src = _; rw [Tensor.src_mul, (ihf hv.1).src, (ihg hv.2).src],
           by change (f.eval a * g.eval a).tgt = _; rw [Tensor.tgt_mul, (ihf hv.1).tgt, (ihg hv.2).tgt]⟩
  | swap x y => rw [Wire.src, Wire.tgt, expr_eval_mul, expr_eval_mul]; exact Tensor.braid_on _ _

end EtaStrict

/-! ## `SLaw` extensionality and `coh_slope_mass` -/

private lemma slaw_secant_tendsto (a : SLaw) (t : ℝ) :
    Tendsto (fun h : ℝ => (a.call (t - h) - a.call t) / h) (𝓝[>] 0)
      (𝓝 (a.μ.real (Set.Ici t))) := by
  have heq : ∀ h : ℝ, (a.call (t - h) - a.call t) / h =
      ∫ x, (max (x - (t - h)) 0 - max (x - t) 0) / h ∂a.μ := fun h => by
    unfold SLaw.call
    have h1 : MeasureTheory.Integrable (fun x : ℝ => max (x - (t - h)) 0) a.μ :=
      (a.integrable.sub (MeasureTheory.integrable_const (t - h))).sup (MeasureTheory.integrable_const 0)
    have h2 : MeasureTheory.Integrable (fun x : ℝ => max (x - t) 0) a.μ :=
      (a.integrable.sub (MeasureTheory.integrable_const t)).sup (MeasureTheory.integrable_const 0)
    rw [← MeasureTheory.integral_sub h1 h2, MeasureTheory.integral_div]
  simp_rw [heq]
  have hrhs : a.μ.real (Set.Ici t) = ∫ x, (Set.Ici t).indicator (fun _ => (1 : ℝ)) x ∂a.μ := by
    rw [MeasureTheory.integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one]
  rw [hrhs]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    ?_ ?_ (MeasureTheory.integrable_const 1) ?_
  · exact .of_forall fun h => (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    refine .of_forall fun x => ?_
    have hnn : 0 ≤ (max (x - (t - h)) 0 - max (x - t) 0) / h :=
      div_nonneg (sub_nonneg.mpr (max_le_max_right 0 (by linarith))) hh.le
    rw [Real.norm_of_nonneg hnn]
    exact (div_le_one hh).mpr (by
      have : max (x - (t - h)) 0 ≤ max (x - t) 0 + h :=
        max_le (by linarith [le_max_left (x - t) 0]) (by linarith [le_max_right (x - t) 0])
      linarith)
  · refine .of_forall fun x => ?_
    by_cases hx : t ≤ x
    · rw [Set.indicator_of_mem hx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      field_simp [hh.ne']; ring
    · push Not at hx
      rw [Set.indicator_of_notMem (not_le.mpr hx)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx)] with h ⟨hh, hlt⟩
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      simp

private lemma slaw_call_ext {a b : SLaw} (h : ∀ t, a.call t = b.call t) : a = b := by
  have hIci : ∀ t : ℝ, a.μ (Set.Ici t) = b.μ (Set.Ici t) := fun t => by
    have hr : a.μ.real (Set.Ici t) = b.μ.real (Set.Ici t) :=
      tendsto_nhds_unique (slaw_secant_tendsto a t) (by simp_rw [h]; exact slaw_secant_tendsto b t)
    rw [← MeasureTheory.ofReal_measureReal (μ := a.μ) (s := Set.Ici t),
        ← MeasureTheory.ofReal_measureReal (μ := b.μ) (s := Set.Ici t), hr]
  have huniv : a.μ Set.univ = b.μ Set.univ := by
    have ht : Tendsto (fun n : ℕ => a.μ (Set.Ici (-(n : ℝ)))) atTop (𝓝 (a.μ (⋃ n : ℕ, Set.Ici (-(n : ℝ))))) :=
      MeasureTheory.tendsto_measure_iUnion_atTop (fun m n hmn x hx => by
        change -(n : ℝ) ≤ x; linarith [Nat.cast_le (α := ℝ).mpr hmn, (show -(m : ℝ) ≤ x from hx)])
    have ht' : Tendsto (fun n : ℕ => b.μ (Set.Ici (-(n : ℝ)))) atTop (𝓝 (b.μ (⋃ n : ℕ, Set.Ici (-(n : ℝ))))) :=
      MeasureTheory.tendsto_measure_iUnion_atTop (fun m n hmn x hx => by
        change -(n : ℝ) ≤ x; linarith [Nat.cast_le (α := ℝ).mpr hmn, (show -(m : ℝ) ≤ x from hx)])
    have hu : (⋃ n : ℕ, Set.Ici (-(n : ℝ))) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x => Set.mem_iUnion.mpr
        ⟨⌈-x⌉₊, by change -(⌈-x⌉₊ : ℝ) ≤ x; linarith [Nat.le_ceil (-x)]⟩
    rw [hu] at ht ht'
    exact tendsto_nhds_unique ht (by simp_rw [hIci]; exact ht')
  have hIio : ∀ t : ℝ, a.μ (Set.Iio t) = b.μ (Set.Iio t) := fun t => by
    rw [← Set.compl_Ici, MeasureTheory.measure_compl measurableSet_Ici (MeasureTheory.measure_ne_top _ _),
        MeasureTheory.measure_compl measurableSet_Ici (MeasureTheory.measure_ne_top _ _), huniv, hIci]
  have hIic : ∀ t : ℝ, a.μ (Set.Iic t) = b.μ (Set.Iic t) := fun t => by
    have hi : Set.Iic t = ⋂ n : ℕ, Set.Iio (t + (1 : ℝ) / (n + 1)) := by
      ext x; simp only [Set.mem_Iic, Set.mem_iInter, Set.mem_Iio]
      refine ⟨fun hx n => by
        have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith, fun hx => ?_⟩
      by_contra hlt; push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      linarith [hx n]
    have hanti : Antitone (fun n : ℕ => Set.Iio (t + (1 : ℝ) / (n + 1))) := fun m n hmn x hx => by
      have hd : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      have hx' : x < t + 1 / ((n : ℝ) + 1) := hx
      change x < t + 1 / ((m : ℝ) + 1)
      linarith
    have ht : Tendsto (fun n : ℕ => a.μ (Set.Iio (t + 1 / (n + 1 : ℝ)))) atTop (𝓝 (a.μ (Set.Iic t))) := by
      rw [hi]
      exact MeasureTheory.tendsto_measure_iInter_atTop (fun _ => measurableSet_Iio.nullMeasurableSet)
        hanti ⟨0, MeasureTheory.measure_ne_top _ _⟩
    have ht' : Tendsto (fun n : ℕ => b.μ (Set.Iio (t + 1 / (n + 1 : ℝ)))) atTop (𝓝 (b.μ (Set.Iic t))) := by
      rw [hi]
      exact MeasureTheory.tendsto_measure_iInter_atTop (fun _ => measurableSet_Iio.nullMeasurableSet)
        hanti ⟨0, MeasureTheory.measure_ne_top _ _⟩
    exact tendsto_nhds_unique ht (by simp_rw [hIio]; exact ht')
  exact SLaw.ext (MeasureTheory.Measure.ext_of_Iic a.μ b.μ hIic)

private lemma coh_sat_bot (W : SeedC03.Coh) [W.Core] {A : W.C.Ob} (hA : W.Bundle A) :
    W.sat A ⊥ = ⊥ := by
  have hex : W.Saturated A ⊥ ∧ W.η.cut ⊥ = ⊥ := by
    refine ⟨⟨bot_le, ?_⟩, pp_bot W.η⟩
    rw [W.bundle_iff]
    intro V hV hcut
    let p := A.proj ⊥
    have hp_on : Arr.On p A (A.quot ⊥) := A.proj_on ⊥
    have hp_epi : p.Epi := A.epi_proj ⊥
    have hp_ker : p.ker = ⊥ := A.ker_proj bot_le
    have hp_mono : p.Mono := mono_iff.mpr fun x hx h0 => mem_bot_iff.mp (hp_ker ▸ (show x ∈ p.ker from ⟨hx, h0⟩))
    have hp_iso : p.Iso := ⟨hp_mono, hp_epi⟩
    have hη_iso : (W.η.arr p).Iso := map_arr_iso W.η hp_iso (Map.Total.all _) (Map.Total.all _)
    have hU_le : p.comap V ≤ A.full := hp_on.src ▸ comap_le_full p V
    have hU_cut : W.η.cut (p.comap V) = ⊥ := by
      rw [pp_comap W.η p V (Map.Total.all _) (Map.Total.all _) (hp_on.tgt ▸ hV), hcut]
      exact le_antisymm (fun y hy => mem_bot_iff.mpr (mono_iff.mp hη_iso.1 y hy.1 hy.2)) bot_le
    have hU_bot : p.comap V = ⊥ := (W.bundle_iff A).mp hA hU_le hU_cut
    calc V = p.im ⊓ V := (inf_eq_right.mpr (by rw [hp_epi.im, hp_on.tgt]; exact hV)).symm
      _ = p.map (p.comap V) := (Arr.map_comap p V).symm
      _ = ⊥ := by rw [hU_bot, MegaSatPageCompactness.SheetAux.map_bot]
  have hspec := Classical.epsilon_spec (p := fun U => W.Saturated A U ∧ W.η.cut U = ⊥) ⟨⊥, hex⟩
  exact (W.bundle_iff A).mp hA hspec.1.le hspec.2

private lemma coh_sat_full (W : SeedC03.Coh) [W.Core] {A : W.C.Ob} (hA : W.Bundle A) :
    W.sat A (W.η.ob A).full = A.full := by
  have hex : W.Saturated A A.full ∧ W.η.cut A.full = (W.η.ob A).full := by
    refine ⟨⟨le_rfl, ?_⟩, pp_full W.η A (Map.Total.all _)⟩
    rw [W.bundle_iff]
    intro V hV _
    let p := A.proj A.full
    have hp_on : Arr.On p A (A.quot A.full) := A.proj_on A.full
    have hp_epi : p.Epi := A.epi_proj A.full
    have hp_ker : p.ker = A.full := A.ker_proj le_rfl
    have hq_bot : (A.quot A.full).full = ⊥ := by
      rw [← hp_on.tgt, ← hp_epi.im]
      apply le_antisymm _ bot_le
      rintro _ ⟨x, hx, rfl⟩
      exact mem_bot_iff.mpr (by have : x ∈ p.ker := hp_ker ▸ (hp_on.src ▸ hx); exact this.2)
    exact le_antisymm (hV.trans hq_bot.le) bot_le
  have hspec := Classical.epsilon_spec (p := fun U => W.Saturated A U ∧ W.η.cut U = (W.η.ob A).full) ⟨A.full, hex⟩
  let U := W.sat A (W.η.ob A).full
  have hU_le : U ≤ A.full := hspec.1.le
  have hU_cut : W.η.cut U = (W.η.ob A).full := hspec.2
  have hU_sat : W.Bundle (A.quot U) := hspec.1.bundle
  let p := A.proj U
  have hp_on : Arr.On p A (A.quot U) := A.proj_on U
  have hp_epi : p.Epi := A.epi_proj U
  have hp_ker : p.ker = U := A.ker_proj hU_le
  have hη_bot : W.η.cut (A.quot U).full = ⊥ := by
    have hpm : p.map U = ⊥ := by
      apply le_antisymm _ bot_le
      rintro _ ⟨x, hx, rfl⟩
      exact mem_bot_iff.mpr (by have : x ∈ p.ker := hp_ker ▸ hx; exact this.2)
    calc W.η.cut (A.quot U).full
        = W.η.cut p.tgt.full := by rw [hp_on.tgt]
      _ = W.η.cut (p.map p.src.full) := by rw [← hp_epi.im]; rfl
      _ = (W.η.arr p).map (W.η.cut p.src.full) := pp_map W.η p p.src.full (Map.Total.all _) (Map.Total.all _) le_rfl
      _ = (W.η.arr p).map (W.η.ob A).full := by rw [hp_on.src, pp_full W.η A (Map.Total.all _)]
      _ = (W.η.arr p).map (W.η.cut U) := by rw [hU_cut]
      _ = W.η.cut (p.map U) := (pp_map W.η p U (Map.Total.all _) (Map.Total.all _) (hp_on.src ▸ hU_le)).symm
      _ = ⊥ := by rw [hpm, pp_bot W.η]
  have hq_bot : (A.quot U).full = ⊥ := (W.bundle_iff (A.quot U)).mp hU_sat le_rfl hη_bot
  apply le_antisymm hU_le
  intro x hx
  have hpx : p x = 0 := mem_bot_iff.mp (hq_bot ▸ (hp_on.tgt ▸ W.C.tgt_rule p.good x))
  exact hp_ker ▸ (show x ∈ p.ker from ⟨hp_on.src ▸ hx, hpx⟩)

private lemma coh_slope_mass (W : SeedC03.Coh) [W.Core] {A : W.C.Ob} (hA : W.Bundle A) :
    (W.slope A).mass = W.r A := by
  let H : ℝ → ℝ := (W.D A).H
  let r : ℝ := W.r A
  have hr_eq : r = len (W.η.ob A).full := rfl
  have hr_nn : 0 ≤ r := Cut.len_nonneg _
  have hreg_bot : W.Reg A ⊥ := ⟨⟨hA, bot_le⟩, ⟨⊥, bot_le, pp_bot W.η⟩⟩
  have hdeg_bot : W.deg A ⊥ = 0 := by unfold SeedC03.Coh.deg; rw [coh_sat_bot W hA]; exact W.charge.zero
  have hreg_full : W.Reg A (W.η.ob A).full := ⟨⟨hA, le_rfl⟩, ⟨A.full, le_rfl, pp_full W.η A (Map.Total.all _)⟩⟩
  have hdeg_full : W.deg A (W.η.ob A).full = W.d A := by unfold SeedC03.Coh.deg; rw [coh_sat_full W hA]; rfl
  obtain ⟨c, hc⟩ := SeedC03.Coh.Metric.bdd (W := W) hA
  have hlen_bdd : ∀ X, W.Reg A X → 0 ≤ len X ∧ len X ≤ r := fun X hX =>
    ⟨Cut.len_nonneg X, len_mono hX.le⟩
  have hbdd_score : ∀ t : ℝ, BddAbove ((W.D A).score t '' {X | (W.D A).Reg X}) := fun t => by
    refine ⟨c + |t| * r, ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    have hl := hlen_bdd X hX
    have hm : -t * len X ≤ |t| * r :=
      (mul_le_mul_of_nonneg_right (neg_le_abs t) hl.1).trans
        (mul_le_mul_of_nonneg_left hl.2 (abs_nonneg t))
    change W.deg A X - t * len X ≤ c + |t| * r
    linarith [hc hX]
  have hscore_le : ∀ t X, W.Reg A X → W.deg A X - t * len X ≤ H t := fun t X hX =>
    le_csSup (hbdd_score t) ⟨X, hX, rfl⟩
  have hH_le_of : ∀ t b, (∀ X, W.Reg A X → W.deg A X - t * len X ≤ b) → H t ≤ b := fun t b hb =>
    csSup_le ⟨(W.D A).score t ⊥, ⊥, hreg_bot, rfl⟩ (by rintro _ ⟨X, hX, rfl⟩; exact hb X hX)
  have hH_lb0 : ∀ t, 0 ≤ H t := fun t => by
    have := hscore_le t ⊥ hreg_bot; rw [hdeg_bot, Cut.len_bot] at this; linarith
  have hH_lbr : ∀ t, W.d A - t * r ≤ H t := fun t => by
    have := hscore_le t (W.η.ob A).full hreg_full; rw [hdeg_full, ← hr_eq] at this; exact this
  have hH_anti : Antitone H := fun s t hst =>
    hH_le_of t (H s) fun X hX => by
      have hl := (hlen_bdd X hX).1
      linarith [hscore_le s X hX, mul_le_mul_of_nonneg_right hst hl]
  have hH_lip : ∀ {s t}, s ≤ t → H s ≤ H t + r * (t - s) := fun {s t} hst =>
    hH_le_of s (H t + r * (t - s)) fun X hX => by
      have hl := (hlen_bdd X hX).2
      have hm : (t - s) * len X ≤ (t - s) * r := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hst)
      linarith [hscore_le t X hX]
  have hH_cont : Continuous H := by
    refine Metric.continuous_iff.mpr fun t ε hε => ⟨ε / (r + 1), by positivity, fun s hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢
    rcases le_total s t with hst | hts
    · have h1 := hH_anti hst; have h2 := hH_lip hst
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      have h3 : r * (t - s) < (r + 1) * (ε / (r + 1)) := by nlinarith [abs_lt.mp hs]
      have h4 : (r + 1) * (ε / (r + 1)) = ε := mul_div_cancel₀ _ (by linarith)
      linarith
    · have h1 := hH_anti hts; have h2 := hH_lip hts
      rw [abs_of_nonpos (sub_nonpos.mpr h1)]
      have h3 : r * (s - t) < (r + 1) * (ε / (r + 1)) := by nlinarith [abs_lt.mp hs]
      have h4 : (r + 1) * (ε / (r + 1)) = ε := mul_div_cancel₀ _ (by linarith)
      linarith
  have hH_conv : ConvexOn ℝ Set.univ H := by
    refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ => ?_⟩
    refine hH_le_of (α • x + β • y) (α • H x + β • H y) fun X hX => ?_
    have hx := mul_le_mul_of_nonneg_left (hscore_le x X hX) hα
    have hy := mul_le_mul_of_nonneg_left (hscore_le y X hX) hβ
    simp only [smul_eq_mul] at *
    have hl : W.deg A X - (α * x + β * y) * len X =
        α * (W.deg A X - x * len X) + β * (W.deg A X - y * len X) := by
      calc W.deg A X - (α * x + β * y) * len X
          = (α + β) * W.deg A X - (α * x + β * y) * len X := by rw [hαβ, one_mul]
        _ = α * (W.deg A X - x * len X) + β * (W.deg A X - y * len X) := by ring
    linarith
  have hH_top : Tendsto H atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun δ hδ => ?_
    by_contra hnot
    push Not at hnot
    have hge : ∀ n : ℕ, δ ≤ H n := fun n => by
      obtain ⟨m, hm, hdist⟩ := hnot n
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hH_lb0 m)] at hdist
      exact hdist.trans (hH_anti hm)
    have hex : ∀ n : ℕ, ∃ X : W.G.Cut, W.Reg A X ∧ δ / 2 < W.deg A X - (n : ℝ) * len X := fun n => by
      obtain ⟨_, ⟨X, hX, rfl⟩, hlt⟩ :=
        (lt_csSup_iff (hbdd_score n) ⟨(W.D A).score n ⊥, ⊥, hreg_bot, rfl⟩).mp
          (by linarith [hge n] : δ / 2 < H n)
      exact ⟨X, hX, hlt⟩
    choose Xs hXreg hXsc using hex
    have hXlen : Tendsto (fun n : ℕ => dist (Xs n) ⊥) atTop (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
        (show Tendsto (fun n : ℕ => (max (c - δ / 2) 0) / (n : ℝ)) atTop (𝓝 0) from
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      rw [Cut.dist_eq, d1_of_ge bot_le, Cut.len_bot, sub_zero]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : (n : ℝ) * len (Xs n) ≤ c - δ / 2 := by linarith [hXsc n, hc (hXreg n)]
      have h2 : (n : ℝ) * len (Xs n) ≤ max (c - δ / 2) 0 := h1.trans (le_max_left _ _)
      exact (le_div_iff₀' hn_pos).mpr h2
    have htend : Tendsto (fun n : ℕ => (Xs n, δ / 2)) atTop (𝓝 ((⊥ : W.G.Cut), δ / 2)) :=
      (tendsto_iff_dist_tendsto_zero.mpr hXlen).prodMk_nhds tendsto_const_nhds
    have hmem : ∀ n : ℕ, (Xs n, δ / 2) ∈ {p : W.G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1} := fun n =>
      ⟨hXreg n, by have := mul_nonneg (Nat.cast_nonneg n) (Cut.len_nonneg (Xs n)); linarith [hXsc n]⟩
    have hbot_mem := (SeedC03.Coh.Metric.closed (W := W) hA).mem_of_tendsto htend (.of_forall hmem)
    linarith [hbot_mem.2, hdeg_bot]
  have hsec_conv : ∀ {s t u : ℝ}, s < t → t < u →
      (H t - H u) / (u - t) ≤ (H s - H u) / (u - s) ∧
      (H s - H u) / (u - s) ≤ (H s - H t) / (t - s) := fun {s t u} hst htu => by
    have hsu : 0 < u - s := by linarith
    have hc := hH_conv.2 (Set.mem_univ s) (Set.mem_univ u)
      (div_nonneg (sub_nonneg.mpr htu.le) hsu.le)
      (div_nonneg (sub_nonneg.mpr hst.le) hsu.le)
      (by field_simp [hsu.ne']; ring)
    simp only [smul_eq_mul] at hc
    have harg : (u - t) / (u - s) * s + (t - s) / (u - s) * u = t := by field_simp [hsu.ne']; ring
    rw [harg] at hc
    have hlin : (u - s) * H t ≤ (u - t) * H s + (t - s) * H u := by
      have := mul_le_mul_of_nonneg_left hc hsu.le
      field_simp [hsu.ne'] at this; linarith
    constructor
    · rw [div_le_div_iff₀ (by linarith) hsu]; linarith
    · rw [div_le_div_iff₀ hsu (by linarith)]; linarith
  let g (t : ℝ) : ℝ := sSup {q : ℝ | ∃ u, t < u ∧ q = (H t - H u) / (u - t)}
  have hg_bdd : ∀ t : ℝ, BddAbove {q : ℝ | ∃ u, t < u ∧ q = (H t - H u) / (u - t)} := fun t => by
    refine ⟨r, ?_⟩
    rintro _ ⟨u, htu, rfl⟩
    exact (div_le_iff₀ (by linarith)).mpr (by linarith [hH_lip htu.le])
  have hg_ne : ∀ t : ℝ, {q : ℝ | ∃ u, t < u ∧ q = (H t - H u) / (u - t)}.Nonempty := fun t =>
    ⟨(H t - H (t + 1)) / (t + 1 - t), t + 1, by linarith, rfl⟩
  have hg_ge_sec : ∀ {t u : ℝ}, t < u → (H t - H u) / (u - t) ≤ g t := fun htu =>
    le_csSup (hg_bdd _) ⟨_, htu, rfl⟩
  have hg_le_sec : ∀ {s t : ℝ}, s < t → g t ≤ (H s - H t) / (t - s) := fun {s t} hst =>
    csSup_le (hg_ne t) (by rintro _ ⟨u, htu, rfl⟩; exact (hsec_conv hst htu).1.trans (hsec_conv hst htu).2)
  have hg_nn : ∀ t, 0 ≤ g t := fun t =>
    le_trans (div_nonneg (sub_nonneg.mpr (hH_anti (by linarith : t ≤ t + 1))) (by linarith))
      (hg_ge_sec (by linarith : t < t + 1))
  have hg_le_r : ∀ t, g t ≤ r := fun t =>
    csSup_le (hg_ne t) (by rintro _ ⟨u, htu, rfl⟩; exact (div_le_iff₀ (by linarith)).mpr (by linarith [hH_lip htu.le]))
  have hg_anti : Antitone g := fun s t hst => by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · exact (hg_le_sec hlt).trans (hg_ge_sec hlt)
  have hg_rc : ∀ t, Tendsto g (𝓝[>] t) (𝓝 (g t)) := fun t => by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨_, ⟨u, htu, rfl⟩, hbu⟩ := (lt_csSup_iff (hg_bdd t) (hg_ne t)).mp hb
      have hlim : Tendsto (fun s : ℝ => (H s - H u) / (u - s)) (𝓝[>] t) (𝓝 ((H t - H u) / (u - t))) :=
        (((hH_cont.tendsto t).sub tendsto_const_nhds).div (tendsto_const_nhds.sub tendsto_id) (by linarith)).mono_left nhdsWithin_le_nhds
      filter_upwards [hlim.eventually (lt_mem_nhds hbu), Ioo_mem_nhdsGT htu] with s hlt ⟨_, hsu⟩
      exact hlt.trans_le (hg_ge_sec hsu)
    · filter_upwards [self_mem_nhdsWithin] with s (hts : t < s)
      exact (hg_anti hts.le).trans_lt hb
  have hg_top : Tendsto g atTop (𝓝 0) :=
    squeeze_zero hg_nn (fun t => by
      have h1 := hg_le_sec (by linarith : t + (-1) < t)
      have hl := hH_lb0 t
      rw [show t - (t + (-1)) = 1 by ring, div_one] at h1
      exact h1.trans (sub_le_self _ hl))
      (hH_top.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))))
  have hg_bot : Tendsto g atBot (𝓝 r) := by
    have hlow_lim : Tendsto (fun t : ℝ => r + (H 0 - W.d A) / t) atBot (𝓝 r) := by
      have : Tendsto (fun t : ℝ => r + (H 0 - W.d A) / t) atBot (𝓝 (r + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atBot tendsto_id)
      simpa only [add_zero] using this
    have hlow_le : ∀ᶠ t : ℝ in atBot, r + (H 0 - W.d A) / t ≤ g t :=
      Filter.Eventually.mono (eventually_lt_atBot (0 : ℝ)) fun t ht => by
        have h1 := hg_ge_sec ht
        have h2 := hH_lbr t
        have hpos : 0 < 0 - t := by linarith
        have : r + (H 0 - W.d A) / t = (W.d A - t * r - H 0) / (0 - t) := by
          field_simp [ht.ne, hpos.ne']; ring
        rw [this]
        exact le_trans (div_le_div_of_nonneg_right (by linarith) hpos.le) h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
      hlow_le (.of_forall hg_le_r)
  have hshift_top : ∀ t : ℝ, Tendsto (fun n : ℕ => t + (n : ℝ)) atTop atTop := fun t =>
    Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr
      ⟨⌈b - t⌉₊, fun n hn => by
        have h1 : b - t ≤ (⌈b - t⌉₊ : ℝ) := Nat.le_ceil (b - t)
        have h2 : (⌈b - t⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith⟩
  let F : StieltjesFunction ℝ :=
    { toFun := fun t => -g t
      mono' := fun s t hst => neg_le_neg (hg_anti hst)
      right_continuous' := fun t => continuousWithinAt_Ioi_iff_Ici.mp (hg_rc t).neg }
  let μ : MeasureTheory.Measure ℝ := F.measure
  have hμ_Ioi : ∀ t : ℝ, μ (Set.Ioi t) = ENNReal.ofReal (g t) := fun t => by
    have hu : (⋃ n : ℕ, Set.Ioc t (t + (n : ℝ))) = Set.Ioi t := by
      ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨⌈x - t⌉₊, h, by linarith [Nat.le_ceil (x - t)]⟩⟩
    have ht1 : Tendsto (fun n : ℕ => μ (Set.Ioc t (t + (n : ℝ)))) atTop (𝓝 (μ (Set.Ioi t))) := by
      rw [← hu]
      exact MeasureTheory.tendsto_measure_iUnion_atTop (fun m n hmn x hx =>
        ⟨hx.1, hx.2.trans (by linarith [Nat.cast_le (α := ℝ).mpr hmn])⟩)
    have ht2 : Tendsto (fun n : ℕ => ENNReal.ofReal (g t - g (t + (n : ℝ)))) atTop (𝓝 (ENNReal.ofReal (g t))) := by
      have : Tendsto (fun n : ℕ => g t - g (t + (n : ℝ))) atTop (𝓝 (g t - 0)) :=
        tendsto_const_nhds.sub (hg_top.comp (hshift_top t))
      simpa only [sub_zero, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp this
    have heq : ∀ n : ℕ, μ (Set.Ioc t (t + (n : ℝ))) = ENNReal.ofReal (g t - g (t + (n : ℝ))) := fun n => by
      change F.measure (Set.Ioc t (t + n)) = _
      rw [F.measure_Ioc]; change ENNReal.ofReal (-g (t + n) - -g t) = _; congr 1; ring
    simp_rw [heq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hμ_univ : μ Set.univ = ENNReal.ofReal r := by
    have hu : (⋃ n : ℕ, Set.Ioi (-(n : ℝ))) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x => Set.mem_iUnion.mpr
        ⟨⌈-x⌉₊ + 1, by
          show -(↑(⌈-x⌉₊ + 1) : ℝ) < x
          push_cast
          linarith [Nat.le_ceil (-x)]⟩
    have ht1 : Tendsto (fun n : ℕ => μ (Set.Ioi (-(n : ℝ)))) atTop (𝓝 (μ Set.univ)) := by
      rw [← hu]
      exact MeasureTheory.tendsto_measure_iUnion_atTop (fun m n hmn x hx =>
        Set.mem_Ioi.mpr (lt_of_le_of_lt (neg_le_neg (Nat.cast_le.mpr hmn)) hx))
    simp_rw [hμ_Ioi] at ht1
    have ht2 : Tendsto (fun n : ℕ => ENNReal.ofReal (g (-(n : ℝ)))) atTop (𝓝 (ENNReal.ofReal r)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hg_bot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    exact tendsto_nhds_unique ht1 ht2
  haveI : MeasureTheory.IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofReal_lt_top⟩
  have hftc : ∀ {a b : ℝ}, a ≤ b → ∫ s in Set.Ioc a b, g s = H a - H b := fun {a b} hab => by
    rw [← intervalIntegral.integral_of_le hab]
    have hgi : ∀ {x y : ℝ}, x ≤ y → IntervalIntegrable g MeasureTheory.volume x y := fun _ =>
      hg_anti.intervalIntegrable
    have hbound : ∀ n : ℕ, 0 < n → |(∫ s in a..b, g s) - (H a - H b)| ≤ (g a - g b) * (b - a) / n := fun n hn => by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      let Δ : ℝ := (b - a) / n
      have hΔ : 0 ≤ Δ := div_nonneg (sub_nonneg.mpr hab) hn_pos.le
      let pt (k : ℕ) : ℝ := a + k * Δ
      have hpt0 : pt 0 = a := by simp [pt]
      have hptn : pt n = b := by dsimp [pt, Δ]; field_simp [hn_pos.ne']; ring
      have hstep : ∀ k < n, |(∫ s in pt k..pt (k + 1), g s) - (H (pt k) - H (pt (k + 1)))| ≤
          (g (pt k) - g (pt (k + 1))) * Δ := fun k _ => by
        have hle : pt k ≤ pt (k + 1) := by dsimp [pt]; push_cast; linarith
        have hlo : g (pt (k + 1)) * Δ ≤ ∫ s in pt k..pt (k + 1), g s := by
          have := intervalIntegral.integral_mono_on hle intervalIntegrable_const (hgi hle)
            (fun s hs => hg_anti hs.2)
          rw [intervalIntegral.integral_const, smul_eq_mul] at this
          have hd : pt (k + 1) - pt k = Δ := by dsimp [pt]; push_cast; ring
          rw [hd] at this; linarith
        have hhi : ∫ s in pt k..pt (k + 1), g s ≤ g (pt k) * Δ := by
          have := intervalIntegral.integral_mono_on hle (hgi hle) intervalIntegrable_const
            (fun s hs => hg_anti hs.1)
          rw [intervalIntegral.integral_const, smul_eq_mul] at this
          have hd : pt (k + 1) - pt k = Δ := by dsimp [pt]; push_cast; ring
          rw [hd] at this; linarith
        have hHlo : g (pt (k + 1)) * Δ ≤ H (pt k) - H (pt (k + 1)) := by
          rcases eq_or_lt_of_le hle with heq | hlt
          · have : Δ = 0 := by dsimp [pt] at heq; push_cast at heq; linarith
            simp [heq, this]
          · have := hg_le_sec hlt
            have hd : pt (k + 1) - pt k = Δ := by dsimp [pt]; push_cast; ring
            rw [hd] at this; exact (le_div_iff₀ (by linarith)).mp this
        have hHhi : H (pt k) - H (pt (k + 1)) ≤ g (pt k) * Δ := by
          rcases eq_or_lt_of_le hle with heq | hlt
          · have : Δ = 0 := by dsimp [pt] at heq; push_cast at heq; linarith
            simp [heq, this]
          · have := hg_ge_sec hlt
            have hd : pt (k + 1) - pt k = Δ := by dsimp [pt]; push_cast; ring
            rw [hd] at this; exact (div_le_iff₀ (by linarith)).mp this
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hsum_int : ∑ k ∈ Finset.range n, ∫ s in pt k..pt (k + 1), g s = ∫ s in a..b, g s := by
        rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hgi (by dsimp [pt]; push_cast; linarith)), hpt0, hptn]
      have hsum_H : ∑ k ∈ Finset.range n, (H (pt k) - H (pt (k + 1))) = H a - H b := by
        rw [Finset.sum_range_sub' (fun k => H (pt k)) n, hpt0, hptn]
      have hsum_g : ∑ k ∈ Finset.range n, (g (pt k) - g (pt (k + 1))) = g a - g b := by
        rw [Finset.sum_range_sub' (fun k => g (pt k)) n, hpt0, hptn]
      rw [← hsum_int, ← hsum_H, ← Finset.sum_sub_distrib]
      calc |∑ k ∈ Finset.range n, ((∫ s in pt k..pt (k + 1), g s) - (H (pt k) - H (pt (k + 1))))|
          ≤ ∑ k ∈ Finset.range n, |(∫ s in pt k..pt (k + 1), g s) - (H (pt k) - H (pt (k + 1)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range n, (g (pt k) - g (pt (k + 1))) * Δ :=
            Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
        _ = (g a - g b) * Δ := by rw [← Finset.sum_mul, hsum_g]
        _ = (g a - g b) * (b - a) / n := by dsimp [Δ]; ring
    have hlim : Tendsto (fun n : ℕ => (g a - g b) * (b - a) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h0 : |(∫ s in a..b, g s) - (H a - H b)| ≤ 0 :=
      ge_of_tendsto hlim ((eventually_gt_atTop (0 : ℕ)).mono fun n hn => hbound n hn)
    exact eq_of_sub_eq_zero (abs_nonpos_iff.mp h0)
  have hlint_Ioi_tendsto : ∀ (f : ℝ → ENNReal), Measurable f →
      Tendsto (fun n : ℕ => ∫⁻ u in Set.Ioc (0 : ℝ) (n : ℝ), f u) atTop
        (𝓝 (∫⁻ u in Set.Ioi (0 : ℝ), f u)) := fun f hf => by
    have hmono : Monotone (fun n : ℕ => (Set.Ioc (0 : ℝ) (n : ℝ)).indicator f) := fun m n hmn u => by
      by_cases h : u ∈ Set.Ioc (0 : ℝ) (m : ℝ)
      · have h' : u ∈ Set.Ioc (0 : ℝ) (n : ℝ) := ⟨h.1, h.2.trans (Nat.cast_le.mpr hmn)⟩
        simp [Set.indicator_of_mem, h, h']
      · simp [Set.indicator_of_notMem, h]
    have hsup : (⨆ n : ℕ, (Set.Ioc (0 : ℝ) (n : ℝ)).indicator f) = (Set.Ioi (0 : ℝ)).indicator f := by
      ext u
      rw [iSup_apply]
      by_cases hu : 0 < u
      · rw [Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hu)]
        apply le_antisymm
        · exact iSup_le fun n => by
            by_cases hn : u ∈ Set.Ioc (0 : ℝ) (n : ℝ)
            · simp [Set.indicator_of_mem, hn]
            · simp [Set.indicator_of_notMem, hn]
        · refine le_iSup_of_le ⌈u⌉₊ ?_
          rw [Set.indicator_of_mem (⟨hu, Nat.le_ceil u⟩ : u ∈ Set.Ioc (0 : ℝ) (⌈u⌉₊ : ℝ))]
      · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu)]
        exact le_antisymm (iSup_le fun n => by
          rw [Set.indicator_of_notMem (show u ∉ Set.Ioc (0 : ℝ) (n : ℝ) from fun h => hu h.1)]) bot_le
    have hrew : ∀ n : ℕ, ∫⁻ u in Set.Ioc (0 : ℝ) (n : ℝ), f u =
        ∫⁻ u, (Set.Ioc (0 : ℝ) (n : ℝ)).indicator f u := fun n =>
      (MeasureTheory.lintegral_indicator measurableSet_Ioc f).symm
    have hrew_top : ∫⁻ u in Set.Ioi (0 : ℝ), f u =
        ∫⁻ u, (Set.Ioi (0 : ℝ)).indicator f u :=
      (MeasureTheory.lintegral_indicator measurableSet_Ioi f).symm
    simp_rw [hrew, hrew_top, ← hsup, iSup_apply]
    rw [MeasureTheory.lintegral_iSup (fun _ => hf.indicator measurableSet_Ioc) hmono]
    exact tendsto_atTop_iSup fun m n hmn => MeasureTheory.lintegral_mono (hmono hmn)
  have hcall_lint : ∀ t : ℝ, ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂μ = ENNReal.ofReal (H t) := fun t => by
    have hpt : ∀ x : ℝ, ENNReal.ofReal (max (x - t) 0) =
        ∫⁻ u in Set.Ioi (0 : ℝ), (Set.Ioi (t + u)).indicator (fun _ => (1 : ENNReal)) x := fun x => by
      calc ENNReal.ofReal (max (x - t) 0)
          = MeasureTheory.volume (Set.Ioo (0 : ℝ) (x - t)) := by
            rw [Real.volume_Ioo, sub_zero]
            rcases le_total 0 (x - t) with h | h
            · rw [max_eq_left h]
            · rw [max_eq_right h, ENNReal.ofReal_eq_zero.mpr h, ENNReal.ofReal_zero]
        _ = ∫⁻ u, (Set.Ioo (0 : ℝ) (x - t)).indicator (fun _ => (1 : ENNReal)) u :=
            (MeasureTheory.lintegral_indicator_one measurableSet_Ioo).symm
        _ = ∫⁻ u, (Set.Ioi (0 : ℝ)).indicator (fun u => (Set.Ioi (t + u)).indicator (fun _ => (1 : ENNReal)) x) u := by
            congr 1; ext u
            by_cases h1 : 0 < u <;> by_cases h2 : t + u < x
            · have h12 : u ∈ Set.Ioo (0 : ℝ) (x - t) := ⟨h1, by linarith⟩
              simp [Set.indicator_of_mem, h1, h2, h12]
            · have h12 : u ∉ Set.Ioo (0 : ℝ) (x - t) := fun h => h2 (by linarith [h.2])
              simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, h12]
            · have h12 : u ∉ Set.Ioo (0 : ℝ) (x - t) := fun h => h1 h.1
              simp [Set.indicator_of_notMem, h1, h12]
            · have h12 : u ∉ Set.Ioo (0 : ℝ) (x - t) := fun h => h1 h.1
              simp [Set.indicator_of_notMem, h1, h12]
        _ = ∫⁻ u in Set.Ioi (0 : ℝ), (Set.Ioi (t + u)).indicator (fun _ => (1 : ENNReal)) x :=
            MeasureTheory.lintegral_indicator measurableSet_Ioi _
    have hmeas : Measurable (Function.uncurry fun x u : ℝ => (Set.Ioi (t + u)).indicator (fun _ => (1 : ENNReal)) x) := by
      have : Function.uncurry (fun x u : ℝ => (Set.Ioi (t + u)).indicator (fun _ => (1 : ENNReal)) x) =
          {p : ℝ × ℝ | t + p.2 < p.1}.indicator (fun _ => 1) := by
        ext ⟨x, u⟩; by_cases h : t + u < x <;> simp [Set.indicator, h]
      rw [this]
      exact measurable_const.indicator (isOpen_lt (continuous_const.add continuous_snd) continuous_fst).measurableSet
    simp_rw [hpt]
    rw [MeasureTheory.lintegral_lintegral_swap hmeas.aemeasurable]
    have hinner : ∀ u : ℝ, ∫⁻ x, (Set.Ioi (t + u)).indicator (fun _ => (1 : ENNReal)) x ∂μ =
        ENNReal.ofReal (g (t + u)) := fun u => by
      rw [MeasureTheory.lintegral_indicator measurableSet_Ioi, MeasureTheory.setLIntegral_one, hμ_Ioi]
    simp_rw [hinner]
    have hmeas_g : Measurable (fun u : ℝ => ENNReal.ofReal (g (t + u))) :=
      ENNReal.measurable_ofReal.comp (hg_anti.measurable.comp (measurable_const.add measurable_id))
    have ht1 := hlint_Ioi_tendsto (fun u => ENNReal.ofReal (g (t + u))) hmeas_g
    have hval : ∀ n : ℕ, ∫⁻ u in Set.Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (g (t + u)) =
        ENNReal.ofReal (H t - H (t + n)) := fun n => by
      have hshift : ∫⁻ u in Set.Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (g (t + u)) =
          ∫⁻ s in Set.Ioc t (t + n), ENNReal.ofReal (g s) := by
        rw [← MeasureTheory.lintegral_indicator measurableSet_Ioc,
            ← MeasureTheory.lintegral_indicator measurableSet_Ioc]
        have := MeasureTheory.lintegral_add_left_eq_self (μ := MeasureTheory.volume)
          (fun s => (Set.Ioc t (t + n)).indicator (fun s => ENNReal.ofReal (g s)) s) t
        rw [← this]
        congr 1; ext u
        by_cases h : 0 < u ∧ u ≤ n
        · have h' : t + u ∈ Set.Ioc t (t + n) := ⟨by linarith, by linarith⟩
          simp [Set.indicator_of_mem, Set.mem_Ioc, h, h']
        · have h' : t + u ∉ Set.Ioc t (t + n) := fun hk => h ⟨by linarith [hk.1], by linarith [hk.2]⟩
          simp [Set.indicator_of_notMem, Set.mem_Ioc, h, h']
      rw [hshift]
      have hgi : MeasureTheory.IntegrableOn g (Set.Ioc t (t + n)) MeasureTheory.volume :=
        (hg_anti.intervalIntegrable (a := t) (b := t + n)).1
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgi (.of_forall fun s => hg_nn s),
          hftc (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    simp_rw [hval] at ht1
    have ht2 : Tendsto (fun n : ℕ => ENNReal.ofReal (H t - H (t + n))) atTop (𝓝 (ENNReal.ofReal (H t))) := by
      have : Tendsto (fun n : ℕ => H t - H (t + n)) atTop (𝓝 (H t - 0)) :=
        tendsto_const_nhds.sub (hH_top.comp (hshift_top t))
      simpa only [sub_zero, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp this
    exact tendsto_nhds_unique ht1 ht2
  have hneg_lint : ∫⁻ x, ENNReal.ofReal (max (-x) 0) ∂μ ≤ ENNReal.ofReal (H 0 - W.d A) := by
    have hpt : ∀ x : ℝ, ENNReal.ofReal (max (-x) 0) =
        ∫⁻ u in Set.Ioi (0 : ℝ), (Set.Iic (-u)).indicator (fun _ => (1 : ENNReal)) x := fun x => by
      calc ENNReal.ofReal (max (-x) 0)
          = MeasureTheory.volume (Set.Ioc (0 : ℝ) (-x)) := by
            rw [Real.volume_Ioc, sub_zero]
            rcases le_total 0 (-x) with h | h
            · rw [max_eq_left h]
            · rw [max_eq_right h, ENNReal.ofReal_eq_zero.mpr h, ENNReal.ofReal_zero]
        _ = ∫⁻ u, (Set.Ioc (0 : ℝ) (-x)).indicator (fun _ => (1 : ENNReal)) u :=
            (MeasureTheory.lintegral_indicator_one measurableSet_Ioc).symm
        _ = ∫⁻ u, (Set.Ioi (0 : ℝ)).indicator (fun u => (Set.Iic (-u)).indicator (fun _ => (1 : ENNReal)) x) u := by
            congr 1; ext u
            by_cases h1 : 0 < u <;> by_cases h2 : x ≤ -u
            · have h12 : u ∈ Set.Ioc (0 : ℝ) (-x) := ⟨h1, by linarith⟩
              simp [Set.indicator_of_mem, h1, h2, h12]
            · have h12 : u ∉ Set.Ioc (0 : ℝ) (-x) := fun h => h2 (by linarith [h.2])
              simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, h12]
            · have h12 : u ∉ Set.Ioc (0 : ℝ) (-x) := fun h => h1 h.1
              simp [Set.indicator_of_notMem, h1, h12]
            · have h12 : u ∉ Set.Ioc (0 : ℝ) (-x) := fun h => h1 h.1
              simp [Set.indicator_of_notMem, h1, h12]
        _ = ∫⁻ u in Set.Ioi (0 : ℝ), (Set.Iic (-u)).indicator (fun _ => (1 : ENNReal)) x :=
            MeasureTheory.lintegral_indicator measurableSet_Ioi _
    have hmeas : Measurable (Function.uncurry fun x u : ℝ => (Set.Iic (-u)).indicator (fun _ => (1 : ENNReal)) x) := by
      have : Function.uncurry (fun x u : ℝ => (Set.Iic (-u)).indicator (fun _ => (1 : ENNReal)) x) =
          {p : ℝ × ℝ | p.1 ≤ -p.2}.indicator (fun _ => 1) := by
        ext ⟨x, u⟩; by_cases h : x ≤ -u <;> simp [Set.indicator, h]
      rw [this]
      exact measurable_const.indicator (isClosed_le continuous_fst continuous_snd.neg).measurableSet
    simp_rw [hpt]
    rw [MeasureTheory.lintegral_lintegral_swap hmeas.aemeasurable]
    have hinner : ∀ u : ℝ, ∫⁻ x, (Set.Iic (-u)).indicator (fun _ => (1 : ENNReal)) x ∂μ =
        ENNReal.ofReal (r - g (-u)) := fun u => by
      rw [MeasureTheory.lintegral_indicator measurableSet_Iic, MeasureTheory.setLIntegral_one,
          ← Set.compl_Ioi, MeasureTheory.measure_compl measurableSet_Ioi (MeasureTheory.measure_ne_top _ _),
          hμ_univ, hμ_Ioi, ← ENNReal.ofReal_sub _ (hg_nn _)]
    simp_rw [hinner]
    have hmeas_rg : Measurable (fun u : ℝ => ENNReal.ofReal (r - g (-u))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub (hg_anti.measurable.comp measurable_neg))
    have ht1 := hlint_Ioi_tendsto (fun u => ENNReal.ofReal (r - g (-u))) hmeas_rg
    refine le_of_tendsto ht1 (.of_forall fun n : ℕ => ?_)
    have hshift : ∫⁻ u in Set.Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (r - g (-u)) =
        ∫⁻ s in Set.Ioc (-(n : ℝ)) 0, ENNReal.ofReal (r - g s) := by
      rw [← MeasureTheory.lintegral_indicator measurableSet_Ioc,
          ← MeasureTheory.lintegral_indicator measurableSet_Ioc]
      have hneg := MeasureTheory.lintegral_neg_eq_self (μ := MeasureTheory.volume)
        (fun s => (Set.Ico (-(n : ℝ)) 0).indicator (fun s => ENNReal.ofReal (r - g s)) s)
      have hae : (∫⁻ s, (Set.Ioc (-(n : ℝ)) 0).indicator (fun s => ENNReal.ofReal (r - g s)) s) =
          ∫⁻ s, (Set.Ico (-(n : ℝ)) 0).indicator (fun s => ENNReal.ofReal (r - g s)) s :=
        MeasureTheory.lintegral_congr_ae (MeasureTheory.Ico_ae_eq_Ioc.symm.mono fun s hs => by
          have : s ∈ Set.Ioc (-(n : ℝ)) 0 ↔ s ∈ Set.Ico (-(n : ℝ)) 0 := hs
          by_cases h : s ∈ Set.Ico (-(n : ℝ)) 0
          · rw [Set.indicator_of_mem (this.mpr h), Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem (mt this.mp h), Set.indicator_of_notMem h])
      rw [hae, ← hneg]
      congr 1; ext u
      have hm : -u ∈ Set.Ico (-(n : ℝ)) 0 ↔ u ∈ Set.Ioc (0 : ℝ) n := by
        simp only [Set.mem_Ico, Set.mem_Ioc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases h : u ∈ Set.Ioc (0 : ℝ) n
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hm.mpr h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hm.mp h)]
    rw [hshift]
    have hgi : MeasureTheory.IntegrableOn (fun s => r - g s) (Set.Ioc (-(n : ℝ)) 0) MeasureTheory.volume :=
      (intervalIntegrable_const.sub (hg_anti.intervalIntegrable (a := -(n : ℝ)) (b := 0))).1
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgi (.of_forall fun s => sub_nonneg.mpr (hg_le_r s))]
    apply ENNReal.ofReal_le_ofReal
    rw [← intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
        intervalIntegral.integral_sub intervalIntegrable_const (hg_anti.intervalIntegrable),
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
        hftc (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    linarith [hH_lbr (-(n : ℝ))]
  have hint : MeasureTheory.Integrable (fun x : ℝ => x) μ := by
    have hp : MeasureTheory.Integrable (fun x : ℝ => max x 0) μ :=
      ⟨(measurable_id.max measurable_const).aestronglyMeasurable,
        (MeasureTheory.hasFiniteIntegral_iff_ofReal (f := fun x : ℝ => max x 0)
          (.of_forall fun x => le_max_right x 0)).mpr (by
          have := hcall_lint 0
          simp only [sub_zero] at this
          rw [this]
          exact ENNReal.ofReal_lt_top)⟩
    have hn : MeasureTheory.Integrable (fun x : ℝ => max (-x) 0) μ :=
      ⟨(measurable_id.neg.max measurable_const).aestronglyMeasurable,
        (MeasureTheory.hasFiniteIntegral_iff_ofReal (f := fun x : ℝ => max (-x) 0)
          (.of_forall fun x => le_max_right (-x) 0)).mpr (lt_of_le_of_lt hneg_lint ENNReal.ofReal_lt_top)⟩
    exact (hp.sub hn).congr (.of_forall fun x => by
      change max x 0 - max (-x) 0 = x
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg])
  let σ : SLaw := ⟨μ, hint⟩
  have hcall : ∀ t : ℝ, σ.call t = H t := fun t => by
    unfold SLaw.call
    have hgi : MeasureTheory.Integrable (fun x : ℝ => max (x - t) 0) μ :=
      (hint.sub (MeasureTheory.integrable_const t)).sup (MeasureTheory.integrable_const 0)
    have heq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgi (.of_forall fun x => le_max_right _ _)
    rw [hcall_lint t] at heq
    exact ENNReal.ofReal_eq_ofReal_iff
      (MeasureTheory.integral_nonneg fun x => le_max_right _ _) (hH_lb0 t) |>.mp heq
  have hslope_eq : W.slope A = σ := by
    have hspec := Classical.epsilon_spec (p := fun τ : SLaw => τ.call = (W.D A).H) ⟨σ, funext hcall⟩
    exact slaw_call_ext fun t => (congrFun hspec t).trans (hcall t).symm
  rw [hslope_eq]
  change μ.real Set.univ = r
  rw [MeasureTheory.measureReal_def, hμ_univ, ENNReal.toReal_ofReal hr_nn]

/-! ## `Stage` construction and preservation (`Hub/Ink/Compact.lean`) -/

section StageSec
variable {X : Type 1} {ι : Type 1} {U : Ultrafilter ι}
variable {W : ι → SeedC03.Coh} [∀ i, (W i).Core] {V : SeedC03.Coh} [V.Core]
variable {up : UPBundle U (fun i => (W i).G)}
variable (R : ∀ i, Page (W i) X) (L : Ultra U W V up)

private lemma letter_adm (p : Letter X) :
    Adm U W (fun i => (R i).A.val p) := by
  refine ⟨.of_forall fun i => (R i).A.ok p, ?_⟩
  have h : ∀ᶠ i in (U : Filter ι), (W i).slope ((R i).A.val p) = 0 ∨
      (W i).slope ((R i).A.val p) = p.2 := .of_forall fun i => (R i).law p
  rcases Ultrafilter.eventually_or.mp h with h | h
  · exact slaw_ui_congr (slaw_ui_const 0 _) (Filter.EventuallyEq.symm h)
  · exact slaw_ui_congr (slaw_ui_const p.2 _) (Filter.EventuallyEq.symm h)

private structure Stage where
  A : Anchors V (Letter X)
  l : Host X → UPLink up L.g
  pass (x) : L.Pass (fun i => (R i).A.bun x) (l x) (A.bun x)
  src (x i) : (l x).src i = (R i).A.host x
  plus (x y) : l (HasPlus.plus x y) = upLinkPlus (l x) (l y)
  mul (x y) : l (x * y) = upLinkMul (l x) (l y)

private lemma upLink_ext {ι : Type 1} {U : Ultrafilter ι}
    {W : ι → SeedC03.Coh} [∀ i, (W i).Core] {V : SeedC03.Coh} [V.Core]
    {up : UPBundle U (fun i => (W i).G)} {F : up.D.Map V.G}
    {l m : UPLink up F} (hs : l.src = m.src) (ht : l.tgt = m.tgt) (hi : l.iso = m.iso) :
    l = m := by
  cases l; cases m; cases hs; cases ht; cases hi; rfl

private lemma map_rect_of_sym_ab {C D : Sheet} [C.Ab] [C.Tensor] [C.Rectangle]
    [D.Tensor] [D.Rectangle] (F : C.Map D) [F.Total] [F.PP] [F.Sym] : F.Rect where
  split_cut X Y _ _ U V hU hV := by
    let i := X.incl U
    let j := Y.incl V
    have hi_on : Arr.On i (X.sub U) X := X.incl_on U
    have hj_on : Arr.On j (Y.sub V) Y := Y.incl_on V
    have hi_im : i.im = U := by rw [X.im_incl_inf, inf_eq_left.mpr hU]
    have hj_im : j.im = V := by rw [Y.im_incl_inf, inf_eq_left.mpr hV]
    have hUV : U * V = (i * j).im := by
      rw [← hi_im, ← hj_im]
      change i.map i.src.full * j.map j.src.full = (i * j).map (i * j).src.full
      rw [Tensor.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl]
    have hnat : Arr.comp (F.arr i * F.arr j) (F.splits.split i.src j.src) =
        Arr.comp (F.splits.split i.tgt j.tgt) (F.arr (i * j)) :=
      Map.Sym.natural (F := F) i j (Map.Total.all _) (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)
    have hsp_im : (F.splits.split i.src j.src).im = (F.ob i.src).full * (F.ob j.src).full := by
      rw [(F.splits.split_iso i.src j.src (Map.Total.all _) (Map.Total.all _)).2.im,
          (F.splits.split_on i.src j.src).tgt, Rectangle.full_mul]
    calc (F.split X Y).map (F.cut (U * V))
        = (F.splits.split i.tgt j.tgt).map (F.cut ((i * j).im)) := by rw [hUV, hi_on.tgt, hj_on.tgt]; rfl
      _ = (F.splits.split i.tgt j.tgt).map ((F.arr (i * j)).map (F.cut (i * j).src.full)) := by
          rw [show (i * j).im = (i * j).map (i * j).src.full from rfl,
              pp_map F (i * j) _ (Map.Total.all _) (Map.Total.all _) le_rfl]
      _ = (Arr.comp (F.splits.split i.tgt j.tgt) (F.arr (i * j))).map (F.ob (i * j).src).full := by
          rw [map_comp, pp_full F _ (Map.Total.all _)]
      _ = (Arr.comp (F.arr i * F.arr j) (F.splits.split i.src j.src)).map (F.splits.split i.src j.src).src.full := by
          rw [← hnat, (F.splits.split_on i.src j.src).src, Tensor.src_mul]
      _ = (F.arr i * F.arr j).map ((F.splits.split i.src j.src).im) := by rw [map_comp]; rfl
      _ = (F.arr i * F.arr j).map ((F.ob i.src).full * (F.ob j.src).full) := by rw [hsp_im]
      _ = (F.arr i).map (F.ob i.src).full * (F.arr j).map (F.ob j.src).full :=
          Rectangle.map_mul (by rw [F.src_arr]) (by rw [F.src_arr])
      _ = F.cut (i.map i.src.full) * F.cut (j.map j.src.full) := by
          rw [← pp_full F i.src (Map.Total.all _), ← pp_full F j.src (Map.Total.all _),
              ← pp_map F i i.src.full (Map.Total.all _) (Map.Total.all _) le_rfl,
              ← pp_map F j j.src.full (Map.Total.all _) (Map.Total.all _) le_rfl]
      _ = F.cut U * F.cut V := by rw [← hi_im, ← hj_im]; rfl

private lemma has_stage : Nonempty (Stage R L) := by
  let fitsP (p : Letter X) : Fits U (fun i => (W i).η.ob ((R i).A.val p)) := by
    obtain ⟨M, hM⟩ := (letter_adm R p).ui.1
    refine ⟨M, hM.mono fun i hi => ?_⟩
    have hm := coh_slope_mass (W i) ((R i).A.ok p)
    change (W i).r ((R i).A.val p) ≤ M
    rwa [← hm]
  let mkLink (p : Letter X) : UPLink up L.g :=
    ⟨fun i => (W i).η.ob ((R i).A.val p), L.g.ob (up.data.ob (fun i => (W i).η.ob ((R i).A.val p))),
      fitsP p, Map.Total.all _, (L.g.ob (up.data.ob (fun i => (W i).η.ob ((R i).A.val p)))).id,
      arr_on_id _, iso_id _⟩
  choose b hb using fun p => L.passLaw.exists_pass (letter_adm R p) (mkLink p) (.of_forall fun _ => rfl)
  let A : Anchors V (Letter X) := ⟨b, fun p => (L.passLaw.typed (hb p)).2.2.1⟩
  letI : Zero (UPLink up L.g) := ⟨upLinkZeroLP up L.g⟩
  letI : HasPlus (UPLink up L.g) := ⟨upLinkPlus⟩
  letI : Monoid (UPLink up L.g) :=
    { one := upLinkOne up L.g
      mul := upLinkMul
      mul_assoc := fun t p x => upLink_ext
        (funext fun i => mul_assoc (t.src i) (p.src i) (x.src i))
        (mul_assoc t.tgt p.tgt x.tgt)
        (by
          change (upLinkMul (upLinkMul t p) x).iso = (upLinkMul t (upLinkMul p x)).iso
          dsimp only [upLinkMul]
          rw [up.ob_mul t.fits p.fits, up.ob_mul p.fits x.fits]
          have hsplit : Arr.comp (L.g.split (up.data.ob t.src) (up.data.ob p.src) * (L.g.ob (up.data.ob x.src)).id)
              (L.g.split (up.data.ob t.src * up.data.ob p.src) (up.data.ob x.src)) =
            Arr.comp ((L.g.ob (up.data.ob t.src)).id * L.g.split (up.data.ob p.src) (up.data.ob x.src))
              (L.g.split (up.data.ob t.src) (up.data.ob p.src * up.data.ob x.src)) :=
            L.g.splits.split_assoc _ _ _ t.dom p.dom x.dom
          rw [show Arr.comp (Arr.comp (t.iso * p.iso) (L.g.split (up.data.ob t.src) (up.data.ob p.src)) * x.iso)
                (L.g.split (up.data.ob t.src * up.data.ob p.src) (up.data.ob x.src)) =
              Arr.comp (t.iso * p.iso * x.iso)
                (Arr.comp (L.g.split (up.data.ob t.src) (up.data.ob p.src) * (L.g.ob (up.data.ob x.src)).id)
                  (L.g.split (up.data.ob t.src * up.data.ob p.src) (up.data.ob x.src))) by
            rw [← comp_assoc, ← Tensor.comp_mul_comp
                  (by change (L.g.splits.split _ _).tgt = (t.iso * p.iso).src
                      rw [(L.g.splits.split_on _ _).tgt, Tensor.src_mul, t.iso_on.src, p.iso_on.src])
                  (show (L.g.ob (up.data.ob x.src)).id.tgt = x.iso.src from x.iso_on.src.symm),
                comp_id x.iso_on.src]]
          rw [hsplit, mul_assoc t.iso p.iso x.iso, ← comp_assoc (t.iso * (p.iso * x.iso)),
              ← Tensor.comp_mul_comp
                (show (L.g.ob (up.data.ob t.src)).id.tgt = t.iso.src from t.iso_on.src.symm)
                (by change (L.g.splits.split _ _).tgt = (p.iso * x.iso).src
                    rw [(L.g.splits.split_on _ _).tgt, Tensor.src_mul, p.iso_on.src, x.iso_on.src]),
              comp_id t.iso_on.src])
      one_mul := fun l => upLink_ext
        (funext fun i => one_mul (l.src i)) (one_mul l.tgt)
        (by
          change (upLinkMul (upLinkOne up L.g) l).iso = l.iso
          dsimp only [upLinkMul, upLinkOne]
          rw [up.ob_one]
          have h1 : L.g.unit * l.iso =
              Arr.comp l.iso (L.g.unit * (L.g.ob (up.data.ob l.src)).id) := by
            calc L.g.unit * l.iso
                = Arr.comp (1 : V.G.Ob).id L.g.unit * Arr.comp l.iso (L.g.ob (up.data.ob l.src)).id := by
                  rw [id_comp (f := L.g.unit) (X := (1 : V.G.Ob)) L.g.splits.unit_on.tgt, comp_id l.iso_on.src]
              _ = Arr.comp ((1 : V.G.Ob).id * l.iso) (L.g.unit * (L.g.ob (up.data.ob l.src)).id) :=
                  Tensor.comp_mul_comp L.g.splits.unit_on.tgt l.iso_on.src.symm
              _ = Arr.comp l.iso (L.g.unit * (L.g.ob (up.data.ob l.src)).id) := by rw [Tensor.id_one, one_mul]
          rw [h1, comp_assoc,
              show Arr.comp (L.g.unit * (L.g.ob (up.data.ob l.src)).id) (L.g.split 1 (up.data.ob l.src)) =
                (L.g.ob (up.data.ob l.src)).id from L.g.splits.split_one_mul _ l.dom,
              comp_id l.iso_on.src])
      mul_one := fun l => upLink_ext
        (funext fun i => mul_one (l.src i)) (mul_one l.tgt)
        (by
          change (upLinkMul l (upLinkOne up L.g)).iso = l.iso
          dsimp only [upLinkMul, upLinkOne]
          rw [up.ob_one]
          have h1 : l.iso * L.g.unit =
              Arr.comp l.iso ((L.g.ob (up.data.ob l.src)).id * L.g.unit) := by
            calc l.iso * L.g.unit
                = Arr.comp l.iso (L.g.ob (up.data.ob l.src)).id * Arr.comp (1 : V.G.Ob).id L.g.unit := by
                  rw [comp_id l.iso_on.src, id_comp (f := L.g.unit) (X := (1 : V.G.Ob)) L.g.splits.unit_on.tgt]
              _ = Arr.comp (l.iso * (1 : V.G.Ob).id) ((L.g.ob (up.data.ob l.src)).id * L.g.unit) :=
                  Tensor.comp_mul_comp l.iso_on.src.symm L.g.splits.unit_on.tgt
              _ = Arr.comp l.iso ((L.g.ob (up.data.ob l.src)).id * L.g.unit) := by rw [Tensor.id_one, mul_one]
          rw [h1, comp_assoc,
              show Arr.comp ((L.g.ob (up.data.ob l.src)).id * L.g.unit) (L.g.split (up.data.ob l.src) 1) =
                (L.g.ob (up.data.ob l.src)).id from L.g.splits.split_mul_one _ l.dom,
              comp_id l.iso_on.src]) }
  let l (x : Host X) : UPLink up L.g := x.eval mkLink
  have lp (x y : Host X) : l (HasPlus.plus x y) = upLinkPlus (l x) (l y) := expr_eval_plus mkLink x y
  have lm (x y : Host X) : l (x * y) = upLinkMul (l x) (l y) := expr_eval_mul mkLink x y
  refine ⟨⟨A, l, ?_, ?_, lp, lm⟩⟩
  · intro x
    induction x using expr_induction with
    | atom p => exact hb p
    | zero => exact L.passLaw.pass_zero (upLinkZeroLP up L.g) upLinkZeroLP_isZero
    | one => exact L.passLaw.pass_one (upLinkOne up L.g) upLinkOne_isOne
    | plus x y hx hy =>
      change L.Pass (fun i => (HasPlus.plus x y).eval (R i).A.val) (l (HasPlus.plus x y))
        ((HasPlus.plus x y).eval A.val)
      rw [show (fun i => (HasPlus.plus x y).eval (R i).A.val) = fun i => Ob.plus ((R i).A.bun x) ((R i).A.bun y) from
            funext fun i => expr_eval_plus (R i).A.val x y,
          expr_eval_plus A.val x y, lp]
      exact L.passLaw.pass_plus (upLinkPlus (l x) (l y)) hx hy (upLinkPlus_isPlus _ _)
    | mul x y hx hy =>
      change L.Pass (fun i => (x * y).eval (R i).A.val) (l (x * y)) ((x * y).eval A.val)
      rw [show (fun i => (x * y).eval (R i).A.val) = fun i => (R i).A.bun x * (R i).A.bun y from
            funext fun i => expr_eval_mul (R i).A.val x y,
          expr_eval_mul A.val x y, lm]
      exact L.passLaw.pass_mul (upLinkMul (l x) (l y)) hx hy (upLinkMul_isMul _ _)
  · intro x i
    induction x using expr_induction with
    | atom p => rfl
    | zero => exact (eta_ob_zero (W i)).symm
    | one => exact (eta_ob_one (W i)).symm
    | plus x y hx hy =>
      rw [lp]
      change Ob.plus ((l x).src i) ((l y).src i) = (W i).η.ob ((HasPlus.plus x y).eval (R i).A.val)
      rw [hx, hy, expr_eval_plus, eta_ob_plus (W i)]; rfl
    | mul x y hx hy =>
      rw [lm]
      change (l x).src i * (l y).src i = (W i).η.ob ((x * y).eval (R i).A.val)
      rw [hx, hy, expr_eval_mul, eta_ob_mul (W i)]

variable {R L}

private lemma stage_tgt (S : Stage R L) (x : Host X) : (S.l x).tgt = S.A.host x :=
  (L.passLaw.typed (S.pass x)).2.2.2.symm

private lemma stage_wire_arr (S : Stage R L)
    (hswap : ∀ X Y : ∀ i, (W i).G.Ob, Fits U X → Fits U Y →
      up.data.arr (fun i => (X i).swap (Y i)) = (up.data.ob X).swap (up.data.ob Y))
    {w : Wire (Letter X)} (hv : w.Valid) :
    (S.l w.src).Arr (S.l w.tgt)
      (fun i => (W i).η.arr (w.eval (R i).A.val))
      (V.η.arr (w.eval S.A.val)) := by
  have hst (z : Host X) : (S.l z).tgt = V.η.ob (z.eval S.A.val) := stage_tgt S z
  induction w with
  | id x =>
    dsimp only [Wire.eval, Wire.src, Wire.tgt]
    have h1 : (fun i => (W i).η.arr ((x.eval (R i).A.val).id)) = fun i => ((S.l x).src i).id := by
      funext i; rw [eta_arr_id (W i), S.src]
    rw [h1, eta_arr_id V, ← hst x]
    exact up_link_arr_id (S.l x)
  | zero x y =>
    dsimp only [Wire.eval, Wire.src, Wire.tgt]
    have h1 : (fun i => (W i).η.arr ((x.eval (R i).A.val).zero (y.eval (R i).A.val))) =
        fun i => ((S.l x).src i).zero ((S.l y).src i) := by
      funext i; rw [eta_arr_zero (W i), S.src, S.src]
    rw [h1, eta_arr_zero V, ← hst x, ← hst y]
    exact up_link_arr_zero (S.l x) (S.l y)
  | fst x y =>
    dsimp only [Wire.eval, Wire.src, Wire.tgt]
    have h1 : (fun i => (W i).η.arr ((x.eval (R i).A.val).fst (y.eval (R i).A.val))) =
        fun i => ((S.l x).src i).fst ((S.l y).src i) := by
      funext i; rw [eta_arr_fst (W i), S.src, S.src]
    rw [S.plus, h1, eta_arr_fst V, ← hst x, ← hst y]
    exact up_link_arr_fst (S.l x) (S.l y)
  | snd x y =>
    dsimp only [Wire.eval, Wire.src, Wire.tgt]
    have h1 : (fun i => (W i).η.arr ((x.eval (R i).A.val).snd (y.eval (R i).A.val))) =
        fun i => ((S.l x).src i).snd ((S.l y).src i) := by
      funext i; rw [eta_arr_snd (W i), S.src, S.src]
    rw [S.plus, h1, eta_arr_snd V, ← hst x, ← hst y]
    exact up_link_arr_snd (S.l x) (S.l y)
  | inl x y =>
    dsimp only [Wire.eval, Wire.src, Wire.tgt]
    have h1 : (fun i => (W i).η.arr ((x.eval (R i).A.val).inl (y.eval (R i).A.val))) =
        fun i => ((S.l x).src i).inl ((S.l y).src i) := by
      funext i; rw [eta_arr_inl (W i), S.src, S.src]
    rw [S.plus, h1, eta_arr_inl V, ← hst x, ← hst y]
    exact up_link_arr_inl (S.l x) (S.l y)
  | inr x y =>
    dsimp only [Wire.eval, Wire.src, Wire.tgt]
    have h1 : (fun i => (W i).η.arr ((x.eval (R i).A.val).inr (y.eval (R i).A.val))) =
        fun i => ((S.l x).src i).inr ((S.l y).src i) := by
      funext i; rw [eta_arr_inr (W i), S.src, S.src]
    rw [S.plus, h1, eta_arr_inr V, ← hst x, ← hst y]
    exact up_link_arr_inr (S.l x) (S.l y)
  | swap x y =>
    dsimp only [Wire.eval, Wire.src, Wire.tgt]
    have h1 : (fun i => (W i).η.arr ((x.eval (R i).A.val).swap (y.eval (R i).A.val))) =
        fun i => ((S.l x).src i).swap ((S.l y).src i) := by
      funext i; rw [eta_arr_swap (W i), S.src, S.src]
    rw [S.mul, S.mul, h1, eta_arr_swap V, ← hst x, ← hst y]
    exact up_link_arr_swap hswap (S.l x) (S.l y)
  | add f g ihf ihg =>
    dsimp only [Wire.eval, Wire.src, Wire.tgt]
    have hf := ihf hv.1
    have hg := ihg hv.2.1
    have hpV : (f.eval S.A.val).Par (g.eval S.A.val) :=
      ⟨by rw [(wire_eval_on S.A.val hv.1).src, (wire_eval_on S.A.val hv.2.1).src, hv.2.2.1],
       by rw [(wire_eval_on S.A.val hv.1).tgt, (wire_eval_on S.A.val hv.2.1).tgt, hv.2.2.2]⟩
    have h1 : (fun i => (W i).η.arr (f.eval (R i).A.val + g.eval (R i).A.val)) =
        fun i => (W i).η.arr (f.eval (R i).A.val) + (W i).η.arr (g.eval (R i).A.val) := by
      funext i
      exact eta_arr_add (W i)
        ⟨by rw [(wire_eval_on (R i).A.val hv.1).src, (wire_eval_on (R i).A.val hv.2.1).src, hv.2.2.1],
         by rw [(wire_eval_on (R i).A.val hv.1).tgt, (wire_eval_on (R i).A.val hv.2.1).tgt, hv.2.2.2]⟩
    rw [h1, eta_arr_add V hpV]
    rw [← hv.2.2.1, ← hv.2.2.2] at hg
    exact up_link_arr_add hf hg
  | neg f ih =>
    dsimp only [Wire.eval, Wire.src, Wire.tgt]
    have hf := ih hv
    have h1 : (fun i => (W i).η.arr (-f.eval (R i).A.val)) = fun i => -(W i).η.arr (f.eval (R i).A.val) := by
      funext i; exact eta_arr_neg (W i) _
    rw [h1, eta_arr_neg V]
    exact up_link_arr_neg hf
  | comp f g ihf ihg =>
    dsimp only [Wire.eval, Wire.src, Wire.tgt]
    have hf := ihf hv.1
    have hg := ihg hv.2.1
    have hcV : (g.eval S.A.val).tgt = (f.eval S.A.val).src := by
      rw [(wire_eval_on S.A.val hv.2.1).tgt, (wire_eval_on S.A.val hv.1).src, hv.2.2]
    have h1 : (fun i => (W i).η.arr (Arr.comp (f.eval (R i).A.val) (g.eval (R i).A.val))) =
        fun i => Arr.comp ((W i).η.arr (f.eval (R i).A.val)) ((W i).η.arr (g.eval (R i).A.val)) := by
      funext i
      exact eta_arr_comp (W i)
        (by rw [(wire_eval_on (R i).A.val hv.2.1).tgt, (wire_eval_on (R i).A.val hv.1).src, hv.2.2])
    rw [h1, eta_arr_comp V hcV]
    rw [hv.2.2] at hg
    exact up_link_arr_comp hf hg
  | mul f g ihf ihg =>
    dsimp only [Wire.eval, Wire.src, Wire.tgt]
    have hf := ihf hv.1
    have hg := ihg hv.2
    have h1 : (fun i => (W i).η.arr (f.eval (R i).A.val * g.eval (R i).A.val)) =
        fun i => (W i).η.arr (f.eval (R i).A.val) * (W i).η.arr (g.eval (R i).A.val) := by
      funext i; exact eta_arr_mul (W i) _ _
    rw [S.mul, S.mul, h1, eta_arr_mul V]
    exact up_link_arr_mul hf hg

private lemma stage_arr (S : Stage R L)
    (hswap : ∀ X Y : ∀ i, (W i).G.Ob, Fits U X → Fits U Y →
      up.data.arr (fun i => (X i).swap (Y i)) = (up.data.ob X).swap (up.data.ob Y))
    {x y : Host X} (f : Log.Hom x y) :
    (S.l x).Arr (S.l y) (fun i => (R i).A.arr f) (S.A.arr f) := by
  have hw := (Quotient.out f).property
  have h := stage_wire_arr S hswap hw.valid
  rwa [hw.src, hw.tgt] at h

private def stage_mark (S : Stage R L) (x : Host X) (a : Label X) : V.G.Cut :=
  (S.l x).cut (fun i => (R i).mark x a)

private lemma stage_linked (S : Stage R L) (x : Host X) (a : Label X) :
    (S.l x).Cut (fun i => (R i).mark x a) (stage_mark S x a) :=
  up_link_cut_self (S.l x) (.of_forall fun i => by rw [S.src]; exact (R i).le x a)

private lemma stage_top (S : Stage R L) (x : Host X) :
    (S.l x).Cut (fun i => (R i).A.top x) (S.A.top x) := by
  have h := up_link_cut_full (S.l x)
  rwa [show (fun i => ((S.l x).src i).full) = fun i => (R i).A.top x from
        funext fun i => by rw [S.src], stage_tgt S x] at h

private def stage_page (S : Stage R L) (hbl : L.BundleLaws) : Page V X where
  A := S.A
  law p := by
    have hlim : Tendsto (fun i => (W i).slope ((R i).A.val p)) U (𝓝 (V.slope (S.A.val p))) :=
      hbl.slope ⟨fun i => (R i).A.val p, S.A.val p, S.l (.atom p), S.pass (.atom p)⟩
    have hs : ∀ᶠ i in (U : Filter ι), (W i).slope ((R i).A.val p) = 0 ∨
        (W i).slope ((R i).A.val p) = p.2 := .of_forall fun i => (R i).law p
    have heq_of_const : ∀ σ : SLaw, (∀ᶠ i in (U : Filter ι), (W i).slope ((R i).A.val p) = σ) →
        V.slope (S.A.val p) = σ := fun σ hσ => by
      apply slaw_call_ext; intro t
      have hp : Tendsto (fun i => ((W i).slope ((R i).A.val p)).call t) U (𝓝 ((V.slope (S.A.val p)).call t)) :=
        ((continuous_apply t).comp (continuous_fst.comp continuous_induced_dom)).continuousAt.tendsto.comp hlim
      exact tendsto_nhds_unique hp (tendsto_const_nhds.congr' (hσ.mono fun _ h => by dsimp only; rw [h]))
    rcases Ultrafilter.eventually_or.mp hs with h0 | h1
    · exact Or.inl (heq_of_const 0 h0)
    · exact Or.inr (heq_of_const p.2 h1)
  mark := stage_mark S
  le x a := by
    change stage_mark S x a ≤ (S.A.host x).full
    rw [← stage_tgt S x]; exact up_link_cut_le_full (stage_linked S x a)
  top x := up_link_cut_unique (stage_linked S x .top)
    (up_link_cut_congr (stage_top S x) (.of_forall fun i => ((R i).top x).symm))
  bot x := up_link_cut_unique (stage_linked S x .bot)
    (up_link_cut_congr (up_link_cut_bot (S.l x)) (.of_forall fun i => ((R i).bot x).symm))
  growth x j b ε hε t ht := by
    have hrel := L.passLaw.relax (S.pass x)
    have hD_ne : ∃ u, (V.D (S.A.bun x)).Reg u :=
      ⟨⊥, ⟨anchors_bundle V S.A x, bot_le⟩, ⊥, bot_le, pp_bot V.η⟩
    have hD_bdd : ∃ c, ∀ u, (V.D (S.A.bun x)).Reg u → (V.D (S.A.bun x)).deg u ≤ c :=
      SeedC03.Coh.Metric.bdd (W := V) (anchors_bundle V S.A x)
    have hD_le : ∀ u, (V.D (S.A.bun x)).Reg u → u ≤ (S.l x).tgt.full := fun _ hu => by
      rw [stage_tgt S x]; exact hu.le
    have hd_le : ∀ᶠ i in (U : Filter ι), ∀ u, ((W i).D ((R i).A.bun x)).Reg u → u ≤ ((S.l x).src i).full :=
      .of_forall fun i _ hu => by rw [S.src]; exact hu.le
    exact le_of_tendsto
      (degRelax_tendsto_pinCost hrel hD_ne hD_bdd hD_le hd_le (stage_linked S x (.slot j b)) ht)
      (.of_forall fun i => (R i).growth x j b ε hε t ht)

private lemma stage_holds (S : Stage R L) (hbl : L.BundleLaws)
    (hswap : ∀ X Y : ∀ i, (W i).G.Ob, Fits U X → Fits U Y →
      up.data.arr (fun i => (X i).swap (Y i)) = (up.data.ob X).swap (up.data.ob Y))
    (d : Test X) (h : ∀ᶠ i in (U : Filter ι), (R i).Holds d) :
    (stage_page S hbl).Holds d := by
  letI : L.g.Rect := map_rect_of_sym_ab L.g
  cases d with
  | gap x a b r =>
    exact tendsto_nhds_unique (up_link_cut_gap (stage_linked S x a) (stage_linked S x b))
      (tendsto_const_nhds.congr' (h.mono fun _ hi => hi.symm))
  | sup x a b c =>
    exact up_link_cut_unique (up_link_cut_congr (up_link_cut_sup (stage_linked S x a) (stage_linked S x b)) h)
      (stage_linked S x c)
  | inf x a b c =>
    exact up_link_cut_unique (up_link_cut_congr (up_link_cut_inf (stage_linked S x a) (stage_linked S x b)) h)
      (stage_linked S x c)
  | map w a b =>
    exact up_link_cut_unique (up_link_cut_congr (up_link_arr_map (stage_arr S hswap w.hom) (stage_linked S w.src a)) h)
      (stage_linked S w.tgt b)
  | comap w a b =>
    exact up_link_cut_unique (up_link_cut_congr (up_link_arr_comap (stage_arr S hswap w.hom) (stage_linked S w.tgt b)) h)
      (stage_linked S w.src a)
  | right x y a b =>
    have k := up_link_cut_congr (up_link_cut_mul (stage_linked S x a) (stage_top S y)) h
    rw [← S.mul] at k
    exact up_link_cut_unique k (stage_linked S (x * y) b)
  | pressure x w K t r =>
    have hw : ∀ j, 0 ≤ w j := by obtain ⟨_, hi⟩ := Filter.Eventually.exists h; exact hi.1
    have hrel := L.passLaw.relax (S.pass x)
    have hD_ne : ∃ u, (V.D (S.A.bun x)).Reg u :=
      ⟨⊥, ⟨anchors_bundle V S.A x, bot_le⟩, ⊥, bot_le, pp_bot V.η⟩
    have hD_bdd : ∃ c, ∀ u, (V.D (S.A.bun x)).Reg u → (V.D (S.A.bun x)).deg u ≤ c :=
      SeedC03.Coh.Metric.bdd (W := V) (anchors_bundle V S.A x)
    have hD_le : ∀ u, (V.D (S.A.bun x)).Reg u → u ≤ (S.l x).tgt.full := fun _ hu => by
      rw [stage_tgt S x]; exact hu.le
    have hd_le : ∀ᶠ i in (U : Filter ι), ∀ u, ((W i).D ((R i).A.bun x)).Reg u → u ≤ ((S.l x).src i).full :=
      .of_forall fun i _ hu => by rw [S.src]; exact hu.le
    exact ⟨hw, tendsto_nhds_unique
      (degRelax_tendsto_P hrel hD_ne hD_bdd hD_le hd_le hw (fun j => stage_linked S x (K j)) tendsto_const_nhds)
      (tendsto_const_nhds.congr' (h.mono fun _ hi => hi.2.symm))⟩
  | spect x y a K K' r =>
    have hd := stage_linked S (x * y) a
    rw [S.mul] at hd
    have hs := spectBound_limit (S.l x) (S.l y) hd
      (fun j => stage_linked S x (K j)) (fun j => stage_linked S x (K' j))
      tendsto_const_nhds (by
        filter_upwards [h] with i hi
        rwa [S.src, S.src])
    change Spect.SpectBound (S.A.host x) (S.A.host y) (stage_mark S (x * y) a)
      (fun j => stage_mark S x (K j)) (fun j => stage_mark S x (K' j)) r
    rwa [← stage_tgt S x, ← stage_tgt S y]

end StageSec

end Conjectures.Bsd.MegaSatPageCompactnessImpl

theorem Conjectures.Bsd.MegaSatPageCompactness : (Conjectures.Bsd.SeedC03.Sheet.UPTheory → Conjectures.Bsd.RadcomC09C10.LimitTheory.{1} → Conjectures.Bsd.RadcomMegaC09C10.Coh.Ink.PageCompactness) := by
  intro _ _
  refine ⟨fun {X D} h => ?_⟩
  classical
  let ι : Type 1 := Finset (Conjectures.Bsd.RadcomMegaC09C10.Coh.Ink.Test X) × ℕ
  let U : Ultrafilter ι := Ultrafilter.of Filter.atTop
  have hU : (U : Filter ι) ≤ Filter.atTop := Ultrafilter.of_le _
  haveI : Conjectures.Bsd.RadcomC09C10.FreeUl U :=
    ⟨Prod.snd, Filter.tendsto_atTop.mpr fun n =>
      (Filter.eventually_ge_atTop ((∅, n) : ι)).filter_mono hU |>.mono fun _ hi => hi.2⟩
  choose W c R hR using fun i : ι =>
    h (D ∩ (i.1 : Set _)) Set.inter_subset_left
      (i.1.finite_toSet.subset Set.inter_subset_right)
  letI : ∀ i, (W i).Core := c
  obtain ⟨up, hswap⟩ :=
    Conjectures.Bsd.MegaSatPageCompactness.UPAux.exists_upBundle U (fun i => (W i).G)
  obtain ⟨V, d, ⟨L⟩⟩ := Conjectures.Bsd.RadcomC09C10.LimitTheory.exists_limit U W up
  letI : V.Core := d
  obtain ⟨S⟩ := Conjectures.Bsd.MegaSatPageCompactnessImpl.has_stage R L.toUltra
  refine ⟨V, d, Conjectures.Bsd.MegaSatPageCompactnessImpl.stage_page S L.completeLaws.bundleLaws,
    fun x hx => Conjectures.Bsd.MegaSatPageCompactnessImpl.stage_holds S L.completeLaws.bundleLaws hswap x ?_⟩
  exact ((Filter.eventually_ge_atTop (({x}, 0) : ι)).filter_mono hU).mono fun i hi =>
    hR i ⟨hx, hi.1 (Finset.mem_singleton_self _)⟩
