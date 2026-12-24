import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureTiltFreshFixed.CatBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CatTensor
import Conjectures.Bsd.ClosureTiltFreshFixed.CohBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CohSat
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagCut
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagDense
import Conjectures.Bsd.ClosureTiltFreshFixed.PlaceMod

/-!
Step-by-step lattice modification `cutSeq` / `modAt`, degree formula,
`SameRat` invariance, excess bounds (positivity, Lipschitz, freshness via CRT),
and tensor multiplicativity `modAt_mul` for `Conjectures.Bsd.ClosureTiltFreshFixed`.
-/

noncomputable section

namespace Conjectures.Bsd.TiltFresh.Walk

open Filter Topology
open scoped BigOperators
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.ShaFiniteness.F (atCut atCut_le)
open Conjectures.Bsd.TiltFresh.Cat Conjectures.Bsd.TiltFresh.CohH
open Conjectures.Bsd.TiltFresh.Geom Conjectures.Bsd.TiltFresh.Mod
open scoped Classical

variable {W : Coh} [W.Strict] [W.Metric]

/-- Two bundles with the same generic fiber and identical rational cuts. -/
structure SameRat (W : Coh) (A B : W.C.Ob) : Prop where
  left : W.Bundle A
  right : W.Bundle B
  eta : W.η.ob A = W.η.ob B
  reg (X : W.G.Cut) : W.Reg A X ↔ W.Reg B X

theorem SameRat.refl {A : W.C.Ob} (hA : W.Bundle A) : SameRat W A A :=
  ⟨hA, hA, rfl, fun _ => Iff.rfl⟩

theorem SameRat.trans {A B C : W.C.Ob} (h1 : SameRat W A B) (h2 : SameRat W B C) :
    SameRat W A C :=
  ⟨h1.left, h2.right, h1.eta.trans h2.eta, fun X => (h1.reg X).trans (h2.reg X)⟩

theorem SameRat.of_below {A B : W.C.Ob} (h : W.Below A B) : SameRat W A B := by
  have hdif : W.Integral A B (W.η.ob A).id := h.toIntegral
  let f := W.incl A B
  have hf_on : Arr.On f A B := by unfold f Coh.incl Coh.lift; rw [dite_eq_left hdif]; exact hdif.lift.choose_spec.1
  have hf_eta : W.η.arr f = (W.η.ob A).id := by unfold f Coh.incl Coh.lift; rw [dite_eq_left hdif]; exact hdif.lift.choose_spec.2
  have hob : W.η.ob A = W.η.ob B := by
    have := (map_arr_on W.η hf_on).tgt; rw [hf_eta] at this; exact this
  refine ⟨h.left, h.right, hob, fun Z => ⟨?_, ?_⟩⟩
  · intro hZ; obtain ⟨K, hK, hKeq⟩ := hZ.lift
    refine reg_of_eq W h.right (hf_on.tgt ▸ map_le_full f K) ?_
    rw [map_cut_map W.η f (hf_on.src.symm ▸ hK), hf_eta, hKeq, map_id hZ.le]
  · intro hZ; obtain ⟨K, hK, hKeq⟩ := hZ.lift
    refine reg_of_eq W h.left (hf_on.src ▸ comap_le_full f K) ?_
    rw [map_cut_comap W.η f (hf_on.tgt.symm ▸ hK), hf_eta, hKeq, comap_id (hob.symm ▸ hZ.le)]

theorem SameRat.below_mul {A B A' B' : W.C.Ob} (h1 : W.Below A A') (h2 : W.Below B B') :
    W.Below (A * B) (A' * B') := by
  have hd1 := h1.toIntegral
  have hd2 := h2.toIntegral
  let f := W.incl A A'
  let g := W.incl B B'
  have hf_on : Arr.On f A A' := by unfold f Coh.incl Coh.lift; rw [dite_eq_left hd1]; exact hd1.lift.choose_spec.1
  have hf_eta : W.η.arr f = (W.η.ob A).id := by unfold f Coh.incl Coh.lift; rw [dite_eq_left hd1]; exact hd1.lift.choose_spec.2
  have hg_on : Arr.On g B B' := by unfold g Coh.incl Coh.lift; rw [dite_eq_left hd2]; exact hd2.lift.choose_spec.1
  have hg_eta : W.η.arr g = (W.η.ob B).id := by unfold g Coh.incl Coh.lift; rw [dite_eq_left hd2]; exact hd2.lift.choose_spec.2
  have hob1 : W.η.ob A = W.η.ob A' := by have := (map_arr_on W.η hf_on).tgt; rw [hf_eta] at this; exact this
  have hob2 : W.η.ob B = W.η.ob B' := by have := (map_arr_on W.η hg_on).tgt; rw [hg_eta] at this; exact this
  exact ⟨⟨h1.left.mul h2.left, h1.right.mul h2.right,
    ⟨rfl, by rw [map_ob_mul W.η, map_ob_mul W.η, hob1, hob2]; rfl⟩,
    f * g, on_mul hf_on hg_on,
    by rw [map_arr_mul W.η, hf_eta, hg_eta, map_ob_mul W.η, id_mul]⟩⟩

def cutSeq (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob) {x : (W.η.ob A).Flag}
    (g : SGrid x) : (k : Fin (g.n + 1)) → W.C.Cut :=
  Fin.induction
    ((v.line (s * g.val 0)).full * A.full)
    (fun i prev =>
      (lineIncl v (mul_le_mul_of_nonneg_left (g.strictMono i.castSucc_lt_succ).le hs) * A.id).map prev ⊔
      (v.line (s * g.val i.succ)).full * W.sat A (x.atCut (g.val i.succ)))

@[simp] theorem cutSeq_zero (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    {x : (W.η.ob A).Flag} (g : SGrid x) :
    cutSeq v s hs A g 0 = (v.line (s * g.val 0)).full * A.full := rfl

theorem cutSeq_succ (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    {x : (W.η.ob A).Flag} (g : SGrid x) (i : Fin g.n) :
    cutSeq v s hs A g i.succ =
      (lineIncl v (mul_le_mul_of_nonneg_left (g.strictMono i.castSucc_lt_succ).le hs) * A.id).map
        (cutSeq v s hs A g i.castSucc) ⊔
      (v.line (s * g.val i.succ)).full * W.sat A (x.atCut (g.val i.succ)) :=
  Fin.induction_succ ..

theorem cutSeq_le_full (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i))) (k : Fin (g.n + 1)) :
    cutSeq v s hs A g k ≤ (v.line (s * g.val k) * A).full := by
  induction k using Fin.induction with
  | zero => rw [cutSeq_zero, Rectangle.full_mul]
  | succ i _ =>
    rw [cutSeq_succ]
    refine sup_le ?_ (mul_le_full_cut le_rfl (reg_sat_le W (hreg i.succ)))
    have := map_le_full (lineIncl v (mul_le_mul_of_nonneg_left (g.strictMono i.castSucc_lt_succ).le hs) * A.id)
      (cutSeq v s hs A g i.castSucc)
    rwa [Tensor.tgt_mul, (lineIncl_on v _).tgt] at this

theorem cutSeq_contains_step (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (h0 : anchor 0 ≤ x) (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i))) (k : Fin (g.n + 1)) :
    (v.line (s * g.val k)).full * W.sat A (x.atCut (g.val k)) ≤ cutSeq v s hs A g k := by
  cases k using Fin.cases with
  | zero =>
    rw [cutSeq_zero]; exact mul_mono_right (reg_sat_le W (hreg 0))
  | succ i =>
    rw [cutSeq_succ]; exact le_sup_right

theorem cutSeq_contains_base (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i))) (k : Fin (g.n + 1)) :
    (lineIncl v (show 0 ≤ s * g.val k from mul_nonneg hs (g.nonneg k)) * A.id).im ≤
      cutSeq v s hs A g k := by
  induction k using Fin.induction with
  | zero =>
    rw [cutSeq_zero]
    have hz : s * g.val 0 = 0 := by rw [g.zero_eq, mul_zero]
    have hli : lineIncl v (mul_nonneg hs (g.nonneg 0)) = (v.line 0).id :=
      bundle_ext (bundle_line v 0)
        ⟨(lineIncl_on v (mul_nonneg hs (g.nonneg 0))).src,
         (lineIncl_on v (mul_nonneg hs (g.nonneg 0))).tgt.trans (congrArg v.line hz)⟩
        (on_id _) (by rw [eta_lineIncl, map_arr_id W.η])
    rw [im_mul_id, hli, hz]; change (v.line 0).id.im * A.full ≤ (v.line 0).full * A.full; rw [epi_id]; exact le_rfl
  | succ i ih =>
    rw [cutSeq_succ]
    refine le_trans ?_ le_sup_left
    have hle := mul_le_mul_of_nonneg_left (g.strictMono i.castSucc_lt_succ).le hs
    have hcomp : Arr.comp
        (lineIncl v hle * A.id)
        (lineIncl v (mul_nonneg hs (g.nonneg i.castSucc)) * A.id) =
        lineIncl v (mul_nonneg hs (g.nonneg i.succ)) * A.id := by
      rw [← comp_mul_comp
        (by rw [(lineIncl_on v _).tgt, (lineIncl_on v _).src]) rfl,
        lineIncl_comp, show Arr.comp A.id A.id = A.id from id_comp A.id]
    have hpar : (lineIncl v hle * A.id).src = (lineIncl v (mul_nonneg hs (g.nonneg i.castSucc)) * A.id).tgt := by
      simp [Tensor.src_mul, Tensor.tgt_mul, (lineIncl_on v _).tgt, (lineIncl_on v _).src]; rfl
    calc (lineIncl v (mul_nonneg hs (g.nonneg i.succ)) * A.id).im
        = (Arr.comp (lineIncl v hle * A.id) (lineIncl v (mul_nonneg hs (g.nonneg i.castSucc)) * A.id)).im := by rw [hcomp]
      _ = (lineIncl v hle * A.id).map (lineIncl v (mul_nonneg hs (g.nonneg i.castSucc)) * A.id).im := by
          rw [Arr.im, map_comp _ _ hpar, show (Arr.comp _ _).src = (lineIncl v (mul_nonneg hs (g.nonneg i.castSucc)) * A.id).src from rfl, ← Arr.im]
      _ ≤ (lineIncl v hle * A.id).map (cutSeq v s hs A g i.castSucc) := map_mono _ ih

theorem cutSeq_eta_full (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i))) (k : Fin (g.n + 1)) :
    W.η.cut (cutSeq v s hs A g k) = (W.η.ob (v.line (s * g.val k) * A)).full := by
  apply le_antisymm (map_cut_le_full W.η (cutSeq_le_full v s hs A hA g hreg k))
  have hb := map_cut_mono W.η (cutSeq_contains_base v s hs A hA g hreg k)
  rw [map_cut_im W.η, map_arr_mul W.η, eta_lineIncl, map_arr_id W.η, eta_line v] at hb
  rw [map_ob_mul W.η, eta_line v, one_mul]
  have h1 : ((1 : W.G.Ob).id * (W.η.ob A).id).im = (W.η.ob A).full := by
    rw [im_mul_id, epi_id 1]
    change (1 : W.G.Ob).full * (W.η.ob A).full = (W.η.ob A).full
    rw [Rectangle.full_one, one_mul]
  rwa [h1] at hb

theorem cutSeq_closed (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (h0 : anchor 0 ≤ x) (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i))) (k : Fin (g.n + 1)) :
    cutSeq v s hs A g k =
      Finset.sup' (Finset.univ.filter (fun j : Fin (g.n + 1) => j ≤ k))
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
        (fun j =>
          if hjk : j ≤ k then
            (lineIncl v (mul_le_mul_of_nonneg_left (g.strictMono.monotone hjk) hs) * A.id).map
              ((v.line (s * g.val j)).full * W.sat A (x.atCut (g.val j)))
          else ⊥) := by
  induction k using Fin.induction with
  | zero =>
    have hsat0 : W.sat A (x.atCut (g.val 0)) = A.full := by
      rw [g.zero_eq]
      have ht : x.atCut 0 = (W.η.ob A).full :=
        congrArg Subtype.val (anchor_le_iff.mp h0)
      rw [ht, reg_sat_full W hA]
    have hfilt : Finset.univ.filter (fun j : Fin (g.n + 1) => j ≤ 0) = {0} := by
      ext j; simp
    rw [cutSeq_zero]
    symm
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j hj => ?_
      have hj0 : j = 0 := le_antisymm (Finset.mem_filter.mp hj).2 (Fin.zero_le j)
      subst hj0; rw [dite_eq_left le_rfl, lineIncl_refl, hsat0, ← id_mul, map_id (by rw [Rectangle.full_mul])]
    · have h0m : (0 : Fin (g.n + 1)) ∈ Finset.univ.filter (fun j => j ≤ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      refine le_trans ?_ (Finset.le_sup' _ h0m)
      rw [dite_eq_left le_rfl, lineIncl_refl, hsat0, ← id_mul, map_id (by rw [Rectangle.full_mul])]
  | succ i ih =>
    rw [cutSeq_succ, ih]
    let f_prev (j : Fin (g.n + 1)) :=
      if hjk : j ≤ i.castSucc then
        (lineIncl v (mul_le_mul_of_nonneg_left (g.strictMono.monotone hjk) hs) * A.id).map
          ((v.line (s * g.val j)).full * W.sat A (x.atCut (g.val j)))
      else ⊥
    let f_curr (j : Fin (g.n + 1)) :=
      if hjk : j ≤ i.succ then
        (lineIncl v (mul_le_mul_of_nonneg_left (g.strictMono.monotone hjk) hs) * A.id).map
          ((v.line (s * g.val j)).full * W.sat A (x.atCut (g.val j)))
      else ⊥
    let ι := lineIncl v (mul_le_mul_of_nonneg_left (g.strictMono i.castSucc_lt_succ).le hs) * A.id
    let Sp := Finset.univ.filter (fun j : Fin (g.n + 1) => j ≤ i.castSucc)
    have hSp : Sp.Nonempty := ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    have hmap_sup : ∀ (S : Finset (Fin (g.n + 1))) (hS : S.Nonempty),
        ι.map (S.sup' hS f_prev) = S.sup' hS (fun j => ι.map (f_prev j)) := by
      intro S hS
      induction S using Finset.cons_induction with
      | empty => exact absurd hS Finset.not_nonempty_empty
      | cons a s ha ihs =>
        by_cases hs' : s.Nonempty
        · rw [Finset.sup'_cons hs', Finset.sup'_cons hs', Cat.map_sup, ihs hs']
        · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
          subst hse; simp
    have hmap_sup' := hmap_sup Sp hSp
    have hcomp_term : ∀ j, j ≤ i.castSucc → ι.map (f_prev j) = f_curr j := fun j hj => by
      have hj' : j ≤ i.succ := hj.trans i.castSucc_lt_succ.le
      have h1 : s * g.val j ≤ s * g.val i.castSucc := mul_le_mul_of_nonneg_left (g.strictMono.monotone hj) hs
      have h2 : s * g.val i.castSucc ≤ s * g.val i.succ := mul_le_mul_of_nonneg_left (g.strictMono i.castSucc_lt_succ).le hs
      have hpar : ι.src = (lineIncl v h1 * A.id).tgt := by
        simp [ι, Tensor.src_mul, Tensor.tgt_mul, (lineIncl_on v h2).src, (lineIncl_on v h1).tgt]; rfl
      have hl1 : f_prev j = (lineIncl v h1 * A.id).map ((v.line (s * g.val j)).full * W.sat A (x.atCut (g.val j))) := by
        dsimp only [f_prev]; rw [dite_eq_left hj]
      have hl2 : f_curr j = (lineIncl v (h1.trans h2) * A.id).map ((v.line (s * g.val j)).full * W.sat A (x.atCut (g.val j))) := by
        dsimp only [f_curr]; rw [dite_eq_left hj']
      rw [hl1, hl2, ← map_comp ι (lineIncl v h1 * A.id) hpar]
      dsimp only [ι]
      rw [← comp_mul_comp (by rw [(lineIncl_on v h2).src, (lineIncl_on v h1).tgt]) rfl,
        lineIncl_comp v h1 h2, show Arr.comp A.id A.id = A.id from id_comp A.id]
    have hself : f_curr i.succ = (v.line (s * g.val i.succ)).full * W.sat A (x.atCut (g.val i.succ)) := by
      dsimp only [f_curr]; rw [dite_eq_left le_rfl, lineIncl_refl, ← id_mul]
      exact map_id (mul_le_full_cut le_rfl (reg_sat_le W (hreg i.succ)))
    let Sc := Finset.univ.filter (fun j : Fin (g.n + 1) => j ≤ i.succ)
    have hSc : Sc.Nonempty := ⟨i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    change ι.map (Sp.sup' hSp f_prev) ⊔ ((v.line (s * g.val i.succ)).full * W.sat A (x.atCut (g.val i.succ))) =
      Sc.sup' hSc f_curr
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · rw [hmap_sup']
        refine Finset.sup'_le hSp _ fun j hj => ?_
        have hjm := Finset.mem_filter.mp hj
        rw [hcomp_term j hjm.2]
        exact Finset.le_sup' (s := Sc) (b := j) f_curr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm.2.trans i.castSucc_lt_succ.le⟩)
      · rw [← hself]
        exact Finset.le_sup' (s := Sc) (b := i.succ) f_curr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    · refine Finset.sup'_le hSc _ fun j hj => ?_
      have hle := (Finset.mem_filter.mp hj).2
      rcases hle.eq_or_lt with rfl | hlt
      · rw [hself]; exact le_sup_right
      · have hj' : j ≤ i.castSucc := Fin.le_castSucc_iff.mpr hlt
        refine le_trans ?_ le_sup_left
        rw [← hcomp_term j hj', hmap_sup']
        exact Finset.le_sup' (s := Sp) (b := j) (fun k => ι.map (f_prev k)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)

theorem charge_cutSeq_step (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (h0 : anchor 0 ≤ x) (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i))) (i : Fin g.n) :
    W.charge (cutSeq v s hs A g i.succ) - W.charge (cutSeq v s hs A g i.castSucc) =
      v.weight * s * (g.val i.succ - g.val i.castSucc) * len (x.atCut (g.val i.succ)) := by
  have hle := mul_le_mul_of_nonneg_left (g.strictMono i.castSucc_lt_succ).le hs
  let ι := lineIncl v hle
  let V := (ι * A.id).map (cutSeq v s hs A g i.castSucc)
  let S := (v.line (s * g.val i.succ)).full * W.sat A (x.atCut (g.val i.succ))
  have hval := W.charge.val V S
  rw [show V ⊔ S = cutSeq v s hs A g i.succ from (cutSeq_succ ..).symm] at hval
  have hmono_ι : (ι * A.id).Mono := flat_mono hA.flat (lineIncl_mono v hle)
  have hcV : W.charge V = W.charge (cutSeq v s hs A g i.castSucc) :=
    charge_map_mono W.charge hmono_ι (by
      rw [Tensor.src_mul, (lineIncl_on v hle).src]
      exact cutSeq_le_full v s hs A hA g hreg i.castSucc)
  have hXle : x.atCut (g.val i.succ) ≤ x.atCut (g.val i.castSucc) :=
    atCut_antitone x (g.strictMono i.castSucc_lt_succ).le
  have hsat_le : W.sat A (x.atCut (g.val i.succ)) ≤ W.sat A (x.atCut (g.val i.castSucc)) :=
    reg_sat_mono W (hreg i.succ) (hreg i.castSucc) hXle
  have hVS : V ⊓ S = (ι * A.id).map ((v.line (s * g.val i.castSucc)).full * W.sat A (x.atCut (g.val i.succ))) := by
    have hex := exchange_mono_flat (lineIncl_on v hle) (lineIncl_mono v hle)
      (bundle_line v _).flat (bundle_line v _).flat
      (reg_sat_le W (hreg i.succ)) (reg_saturated W (hreg i.succ)).bundle.flat
    refine le_antisymm ?_ ?_
    · refine le_trans (inf_le_inf_right S (map_le_im (ι * A.id) (by
        rw [Tensor.src_mul, (lineIncl_on v hle).src]; exact cutSeq_le_full v s hs A hA g hreg i.castSucc))) ?_
      rw [im_mul_id]; exact hex.le
    · refine le_inf ?_ (hex.symm.le.trans inf_le_right)
      exact map_mono (ι * A.id) ((mul_mono_right hsat_le).trans
        (cutSeq_contains_step v s hs A hA h0 g hreg i.castSucc))
  have hcVS : W.charge (V ⊓ S) = W.charge ((v.line (s * g.val i.castSucc)).full * W.sat A (x.atCut (g.val i.succ))) := by
    rw [hVS]
    exact charge_map_mono W.charge hmono_ι (by
      rw [Tensor.src_mul, (lineIncl_on v _).src]
      exact mul_le_full_cut le_rfl (reg_sat_le W (hreg i.succ)))
  have hS_c := charge_line_mul v (t := s * g.val i.succ) (reg_sat_le W (hreg i.succ))
  have hVS_c := charge_line_mul v (t := s * g.val i.castSucc) (reg_sat_le W (hreg i.succ))
  rw [reg_eta_sat W (hreg i.succ)] at hS_c hVS_c
  linarith

theorem charge_cutSeq_last (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (h0 : anchor 0 ≤ x) (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i))) :
    W.charge (cutSeq v s hs A g (Fin.last g.n)) = W.d A + v.weight * s * len x := by
  have hsum : ∀ k : ℕ, (hk : k ≤ g.n) →
      W.charge (cutSeq v s hs A g ⟨k, by omega⟩) =
        W.d A + v.weight * s *
          ∑ i : Fin g.n, if i.val < k then (g.val i.succ - g.val i.castSucc) * len (x.atCut (g.val i.succ)) else 0 := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero]
      change W.charge (cutSeq v s hs A g 0) = W.d A
      rw [cutSeq_zero, g.zero_eq, mul_zero, v.zero, Rectangle.full_one, one_mul]; rfl
    | succ k ih =>
      let i : Fin g.n := ⟨k, hk⟩
      have hs1 := charge_cutSeq_step v s hs A hA h0 g hreg i
      have hi := ih (Nat.le_of_succ_le hk)
      have hterm : (∑ j : Fin g.n, if j.val < k + 1 then (g.val j.succ - g.val j.castSucc) * len (x.atCut (g.val j.succ)) else 0) =
          (∑ j : Fin g.n, if j.val < k then (g.val j.succ - g.val j.castSucc) * len (x.atCut (g.val j.succ)) else 0) +
          (g.val i.succ - g.val i.castSucc) * len (x.atCut (g.val i.succ)) := by
        have hsingle : (g.val i.succ - g.val i.castSucc) * len (x.atCut (g.val i.succ)) =
            ∑ j : Fin g.n, if j = i then (g.val j.succ - g.val j.castSucc) * len (x.atCut (g.val j.succ)) else 0 := by simp
        rw [hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h1 : j.val < k
        · have hne : j ≠ i := fun he => by rw [he] at h1; exact lt_irrefl k h1
          simp [h1, Nat.lt_succ_of_lt h1, hne]
        · by_cases h2 : j = i
          · subst h2; simp [i]
          · have h3 : ¬ j.val < k + 1 := fun h => h2 (Fin.ext (by dsimp [i]; omega))
            simp [h1, h2, h3]
      rw [show (⟨k + 1, by omega⟩ : Fin (g.n + 1)) = i.succ from rfl, hterm]
      have hi' : W.charge (cutSeq v s hs A g i.castSucc) =
          W.d A + v.weight * s *
            ∑ j : Fin g.n, if j.val < k then (g.val j.succ - g.val j.castSucc) * len (x.atCut (g.val j.succ)) else 0 := hi
      linarith
  have h := hsum g.n le_rfl
  rw [show Fin.last g.n = ⟨g.n, by omega⟩ from rfl, h, g.len_eq h0]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [Fin.isLt, ↓reduceIte]; rfl

def modAt (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    {x : (W.η.ob A).Flag} (g : SGrid x) : W.C.Ob :=
  (v.line (s * g.val (Fin.last g.n)) * A).sub (cutSeq v s hs A g (Fin.last g.n))

theorem bundle_modAt (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (g : SGrid x) :
    W.Bundle (modAt v s hs A g) :=
  bundle_sub W ((bundle_line v _).mul hA) _

theorem d_modAt (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (h0 : anchor 0 ≤ x) (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i))) :
    W.d (modAt v s hs A g) = W.d A + v.weight * s * len x := by
  rw [modAt, d_sub W (cutSeq_le_full v s hs A hA g hreg _),
    charge_cutSeq_last v s hs A hA h0 g hreg]

theorem eta_incl_cutSeq (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i))) (k : Fin (g.n + 1)) :
    W.η.arr ((v.line (s * g.val k) * A).incl (cutSeq v s hs A g k)) =
      (W.η.ob (v.line (s * g.val k) * A)).id := by
  have hU := cutSeq_le_full v s hs A hA g hreg k
  rw [map_arr_incl W.η hU, cutSeq_eta_full v s hs A hA g hreg k, StrictZero.incl_full]

theorem below_modAt (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i))) :
    W.Below A (modAt v s hs A g) := by
  let L := v.line (s * g.val (Fin.last g.n))
  let U := cutSeq v s hs A g (Fin.last g.n)
  have hU : U ≤ (L * A).full := cutSeq_le_full v s hs A hA g hreg _
  let ι0 := lineIncl v (mul_nonneg hs (g.nonneg (Fin.last g.n))) * A.id
  have hι0_on : Arr.On ι0 A (L * A) := by
    have := on_mul (lineIncl_on v (mul_nonneg hs (g.nonneg (Fin.last g.n)))) (on_id A)
    rwa [v.zero, one_mul] at this
  have hι0_im : ι0.im ≤ ((L * A).incl U).im := by
    rw [incl_im hU]; exact cutSeq_contains_base v s hs A hA g hreg _
  obtain ⟨f, hf_on, hf_eq⟩ := factor_of_im_le
    (by rw [incl_tgt, hι0_on.tgt]) (incl_mono (L * A) U) hι0_im
  have hf_on' : Arr.On f A (modAt v s hs A g) := ⟨hf_on.src.trans hι0_on.src, hf_on.tgt⟩
  have hη_incl : W.η.arr ((L * A).incl U) = (W.η.ob (L * A)).id :=
    eta_incl_cutSeq v s hs A hA g hreg _
  have hob : W.η.ob (L * A) = W.η.ob A := by rw [map_ob_mul W.η, eta_line v, one_mul]
  have hob_M : W.η.ob (modAt v s hs A g) = W.η.ob A := by
    have h1 := (map_arr_on W.η (incl_on (L * A) U)).src
    rw [hη_incl] at h1; exact h1.symm.trans hob
  have hf_eta : W.η.arr f = (W.η.ob A).id := by
    have h1 := congrArg W.η.arr hf_eq
    rw [map_arr_comp W.η hf_on.tgt, hη_incl,
      show W.η.arr ι0 = (W.η.ob A).id by
        rw [map_arr_mul W.η, eta_lineIncl, map_arr_id W.η, eta_line v, ← id_mul, one_mul]] at h1
    have hft : (W.η.arr f).tgt = W.η.ob A := by
      rw [(map_arr_on W.η hf_on').tgt, hob_M]
    rw [hob, ← hft, id_comp] at h1
    rwa [hft] at h1
  exact ⟨⟨hA, bundle_modAt v s hs A hA g, ⟨rfl, hob_M.symm⟩, f, hf_on', hf_eta⟩⟩

theorem sameRat_modAt (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i))) :
    SameRat W A (modAt v s hs A g) :=
  SameRat.of_below (below_modAt v s hs A hA g hreg)

end Conjectures.Bsd.TiltFresh.Walk
