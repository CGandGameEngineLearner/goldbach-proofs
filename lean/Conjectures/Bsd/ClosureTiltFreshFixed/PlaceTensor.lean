import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureTiltFreshFixed.CatBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CatTensor
import Conjectures.Bsd.ClosureTiltFreshFixed.CohBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CohSat
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagCut
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagDense
import Conjectures.Bsd.ClosureTiltFreshFixed.PlaceMod
import Conjectures.Bsd.ClosureTiltFreshFixed.PlaceWalk
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagTensor

/-!
Tensor multiplicativity `modAt_mul` for `Conjectures.Bsd.ClosureTiltFreshFixed`.
-/

noncomputable section

namespace Conjectures.Bsd.TiltFresh.PTensor

open MeasureTheory Set Filter Topology
open scoped BigOperators
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.ShaFiniteness.F (atCut atCut_le)
open Conjectures.Bsd.TiltFresh.Cat Conjectures.Bsd.TiltFresh.CohH
open Conjectures.Bsd.TiltFresh.Geom Conjectures.Bsd.TiltFresh.Mod
open Conjectures.Bsd.TiltFresh.Walk
open scoped Classical

variable {W : Coh} [W.Strict] [W.Metric]

section ModAtMul

def castFlag {U V : W.G.Ob} (e : U = V) (w : V.Flag) : U.Flag := e ▸ w

theorem atCut_castFlag {U V : W.G.Ob} (e : U = V) (w : V.Flag) (t : ℝ) :
    (castFlag e w).atCut t = w.atCut t := by subst e; rfl

theorem len_castFlag {U V : W.G.Ob} (e : U = V) (w : V.Flag) :
    len (castFlag e w) = len w := by subst e; rfl

def castSGrid {U V : W.G.Ob} (e : U = V) {w : V.Flag} (cw : SGrid w) :
    SGrid (castFlag e w) :=
  ⟨cw.n, cw.val, cw.strictMono, cw.zero_eq,
    fun s hs => Subtype.ext (show (castFlag e w).atCut s = ⊥ by
      rw [atCut_castFlag]; exact congrArg Subtype.val (cw.hi_bot s hs)),
    fun i s hlo hhi => Subtype.ext (show (castFlag e w).atCut s = (castFlag e w).atCut (cw.val i.succ) by
      rw [atCut_castFlag, atCut_castFlag]; exact congrArg Subtype.val (cw.const i hlo hhi))⟩

theorem modAt_mul (v : W.Place) (s : ℝ) (hs : 0 ≤ s)
    {A B : W.C.Ob} (hA : W.Bundle A) (hB : W.Bundle B)
    {x : (W.η.ob A).Flag} {y : (W.η.ob B).Flag}
    (h0x : anchor 0 ≤ x) (h0y : anchor 0 ≤ y)
    (g : SGrid x) (h : SGrid y)
    (hregx : ∀ i, W.Reg A (x.atCut (g.val i)))
    (hregy : ∀ j, W.Reg B (y.atCut (h.val j)))
    (c : SGrid ((W.η.ob A).tensorFlag (W.η.ob B) x y))
    (hc_last : c.val (Fin.last c.n) = g.val (Fin.last g.n) + h.val (Fin.last h.n))
    (hc_mem : ∀ i j, ∃ k, c.val k = g.val i + h.val j) :
    modAt v s hs A g * modAt v s hs B h =
      modAt v s hs (A * B) (castSGrid (map_ob_mul W.η A B) c) := by
  let z := (W.η.ob A).tensorFlag (W.η.ob B) x y
  let z' : (W.η.ob (A * B)).Flag := castFlag (map_ob_mul W.η A B) z
  let c' : SGrid z' := castSGrid (map_ob_mul W.η A B) c
  have hregz : ∀ k, W.Reg (A * B) (z'.atCut (c'.val k)) := fun k => by
    rw [atCut_castFlag]; exact reg_tensorFlag_simple hA hB h0x h0y g h hregx hregy (c.val k)
  let tA := s * g.val (Fin.last g.n)
  let tB := s * h.val (Fin.last h.n)
  let tC := s * c'.val (Fin.last c'.n)
  have htC : tC = tA + tB := by dsimp [tA, tB, tC, c', castSGrid]; rw [hc_last]; ring
  let LA := v.line tA
  let LB := v.line tB
  let LC := v.line tC
  have hLC : LA * LB = LC := by dsimp [LA, LB, LC]; rw [htC, v.add]
  let UA := cutSeq v s hs A g (Fin.last g.n)
  let UB := cutSeq v s hs B h (Fin.last h.n)
  let UC := cutSeq v s hs (A * B) c' (Fin.last c'.n)
  have hUA : UA ≤ (LA * A).full := cutSeq_le_full v s hs A hA g hregx _
  have hUB : UB ≤ (LB * B).full := cutSeq_le_full v s hs B hB h hregy _
  have hUC : UC ≤ (LC * (A * B)).full := cutSeq_le_full v s hs (A * B) (hA.mul hB) c' hregz _
  let σ : W.C.Arr := LA.id * (A.swap LB) * B.id
  have hσ_on : Arr.On σ ((LA * A) * (LB * B)) (LC * (A * B)) := by
    have h1 : Arr.On σ (LA * (A * LB) * B) (LA * (LB * A) * B) :=
      on_mul (on_mul (on_id LA) (swap_on A LB)) (on_id B)
    exact ⟨h1.src.trans (by simp only [mul_assoc]),
           h1.tgt.trans (by rw [← hLC]; simp only [mul_assoc])⟩
  have hσ_iso : σ.Iso := by
    let σ' : W.C.Arr := LA.id * (LB.swap A) * B.id
    have h1 : Arr.comp σ σ' = (LC * (A * B)).id := by
      have ha : Arr.comp σ σ' = (LA.id * Arr.comp (A.swap LB) (LB.swap A)) * B.id := by
        rw [← comp_mul_comp (by simp [Tensor.tgt_mul, Tensor.src_mul, (swap_on _ _).tgt, (swap_on _ _).src]; rfl) rfl,
          ← comp_mul_comp rfl (by rw [(swap_on _ _).tgt, (swap_on _ _).src]),
          show Arr.comp LA.id LA.id = LA.id from id_comp LA.id,
          show Arr.comp B.id B.id = B.id from id_comp B.id]
      rw [ha, swap_swap, ← id_mul, ← id_mul]
      congr 1; rw [← hLC]; simp only [mul_assoc]
    have h2 : Arr.comp σ' σ = ((LA * A) * (LB * B)).id := by
      have ha : Arr.comp σ' σ = (LA.id * Arr.comp (LB.swap A) (A.swap LB)) * B.id := by
        rw [← comp_mul_comp (by simp [Tensor.tgt_mul, Tensor.src_mul, (swap_on _ _).tgt, (swap_on _ _).src]; rfl) rfl,
          ← comp_mul_comp rfl (by rw [(swap_on _ _).tgt, (swap_on _ _).src]),
          show Arr.comp LA.id LA.id = LA.id from id_comp LA.id,
          show Arr.comp B.id B.id = B.id from id_comp B.id]
      rw [ha, swap_swap, ← id_mul, ← id_mul]
      congr 1; simp only [mul_assoc]
    have hσ't : σ'.tgt = σ.src := by
      have ht : σ'.tgt = LA * (A * LB) * B := by
        dsimp [σ']; rw [Tensor.tgt_mul, Tensor.tgt_mul, (swap_on LB A).tgt]; rfl
      exact ht.trans ((by simp only [mul_assoc] : LA * (A * LB) * B = (LA * A) * (LB * B)).trans hσ_on.src.symm)
    have hσ's : σ'.src = σ.tgt := by
      have hs' : σ'.src = LA * (LB * A) * B := by
        dsimp [σ']; rw [Tensor.src_mul, Tensor.src_mul, (swap_on LB A).src]; rfl
      exact hs'.trans ((by rw [← hLC]; simp only [mul_assoc] : LA * (LB * A) * B = LC * (A * B)).trans hσ_on.tgt.symm)
    exact ⟨mono_of_comp_mono hσ's (by rw [h2, ← hσ_on.src]; exact mono_id _),
           epi_of_comp_eq_id hσ't.symm (by rwa [hσ_on.tgt])⟩
  have hσ_eta : W.η.arr σ = (W.η.ob (A * B)).id := by
    have hsw1l : ∀ X : W.G.Ob, (1 : W.G.Ob).swap X = X.id := fun X => by
      have hm := Tensor.braid_mul (C := W.G) 1 1 X
      rw [one_mul, Tensor.id_one, one_mul, mul_one] at hm
      have ht : ((1 : W.G.Ob).swap X).tgt = X := by
        have := (swap_on (1 : W.G.Ob) X).tgt; rwa [mul_one] at this
      have hs' : ((1 : W.G.Ob).swap X).src = X := by
        have := (swap_on (1 : W.G.Ob) X).src; rwa [one_mul] at this
      have hm' : (1 : W.G.Ob).swap X = Arr.comp ((1 : W.G.Ob).swap X) ((1 : W.G.Ob).swap X) := hm
      have hc : Arr.comp ((1 : W.G.Ob).swap X) ((1 : W.G.Ob).swap X) =
          Arr.comp X.id ((1 : W.G.Ob).swap X) := by
        rw [← hm']
        have hid : Arr.comp X.id ((1 : W.G.Ob).swap X) = (1 : W.G.Ob).swap X := by
          have hh := id_comp ((1 : W.G.Ob).swap X); rwa [ht] at hh
        exact hid.symm
      exact cancel_epi (swap_iso (1 : W.G.Ob) X).2 (hs'.trans ht.symm) ht.symm ht hc
    have hsw1r : ∀ X : W.G.Ob, X.swap (1 : W.G.Ob) = X.id := fun X => by
      have hss := swap_swap (1 : W.G.Ob) X
      rw [hsw1l X, show (X * (1 : W.G.Ob)).id = X.id by rw [mul_one]] at hss
      have ht : (X.swap (1 : W.G.Ob)).tgt = X := by
        have := (swap_on X (1 : W.G.Ob)).tgt; rwa [one_mul] at this
      exact (id_comp (X.swap (1 : W.G.Ob))).symm.trans (by rw [ht]; exact hss)
    have hsw : W.η.arr (A.swap LB) = (W.η.ob A).id := by
      have hcomp := Map.Sym.swap (F := W.η) A LB (Map.Total.all _) (Map.Total.all _)
      have hs1 := Map.StrictMul.split_id (F := W.η) A LB (Map.Total.all _) (Map.Total.all _)
      have hs2 := Map.StrictMul.split_id (F := W.η) LB A (Map.Total.all _) (Map.Total.all _)
      change Arr.comp ((W.η.ob A).swap (W.η.ob LB)) (W.η.split A LB) =
        Arr.comp (W.η.split LB A) (W.η.arr (A.swap LB)) at hcomp
      rw [hs1, hs2, eta_line v, mul_one, one_mul, hsw1r] at hcomp
      rw [show Arr.comp (W.η.ob A).id (W.η.ob A).id = (W.η.ob A).id from id_comp _,
        show Arr.comp (W.η.ob A).id (W.η.arr (A.swap LB)) = W.η.arr (A.swap LB) by
          have ht := (map_arr_on W.η (swap_on A LB)).tgt
          rw [map_ob_mul W.η, eta_line v, one_mul] at ht
          rw [← ht, id_comp]] at hcomp
      exact hcomp.symm
    dsimp [σ]
    rw [map_arr_mul W.η, map_arr_mul W.η, map_arr_id W.η, map_arr_id W.η, hsw,
      eta_line v, ← id_mul, ← id_mul, one_mul, ← map_ob_mul W.η]
  -- Step 1: σ.map (UA * UB) ≤ UC via cutSeq_closed
  have hle_UC : σ.map (UA * UB) ≤ UC := by
    have hcA := cutSeq_closed v s hs A hA h0x g hregx (Fin.last g.n)
    have hcB := cutSeq_closed v s hs B hB h0y h hregy (Fin.last h.n)
    have h0z' : anchor 0 ≤ z' := by
      rw [anchor_le_iff]; apply Subtype.ext
      change z'.atCut 0 = (W.η.ob (A * B)).full
      rw [atCut_castFlag, map_ob_mul W.η]
      have hp0 : (0, 0) ∈ Finset.univ.filter (fun p : Fin (g.n + 1) × Fin (h.n + 1) => 0 ≤ g.val p.1 + h.val p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [g.zero_eq, h.zero_eq, add_zero]⟩
      rcases atCut_tensorFlag_simple (W.η.ob A) (W.η.ob B) h0x h0y g h 0 with ⟨hp, he⟩ | ⟨he, _⟩
      · apply le_antisymm (atCut_le z 0)
        rw [he]; refine le_trans ?_ (Finset.le_sup' _ hp0)
        rw [g.zero_eq, h.zero_eq, show x.atCut 0 = (W.η.ob A).full from congrArg Subtype.val (anchor_le_iff.mp h0x),
          show y.atCut 0 = (W.η.ob B).full from congrArg Subtype.val (anchor_le_iff.mp h0y), Rectangle.full_mul]
      · rw [he] at hp0; exact (Finset.notMem_empty _ hp0).elim
    have hcC := cutSeq_closed v s hs (A * B) (hA.mul hB) h0z' c' hregz (Fin.last c'.n)
    let SA_fin := Finset.univ.filter (fun j : Fin (g.n + 1) => j ≤ Fin.last g.n)
    have hSA_fin : SA_fin.Nonempty := ⟨Fin.last g.n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    let SB_fin := Finset.univ.filter (fun j : Fin (h.n + 1) => j ≤ Fin.last h.n)
    have hSB_fin : SB_fin.Nonempty := ⟨Fin.last h.n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    let fA : Fin (g.n + 1) → W.C.Cut := fun j =>
      if hjk : j ≤ Fin.last g.n then
        (lineIncl v (mul_le_mul_of_nonneg_left (g.strictMono.monotone hjk) hs) * A.id).map
          ((v.line (s * g.val j)).full * W.sat A (x.atCut (g.val j)))
      else ⊥
    let fB : Fin (h.n + 1) → W.C.Cut := fun j =>
      if hjk : j ≤ Fin.last h.n then
        (lineIncl v (mul_le_mul_of_nonneg_left (h.strictMono.monotone hjk) hs) * B.id).map
          ((v.line (s * h.val j)).full * W.sat B (y.atCut (h.val j)))
      else ⊥
    have hsup_mul_l : ∀ (S : Finset (Fin (g.n + 1))) (hS : S.Nonempty) (F : Fin (g.n + 1) → W.C.Cut) (T : W.C.Cut),
        S.sup' hS F * T = S.sup' hS (fun i => F i * T) := fun S hS F T => by
      induction S using Finset.cons_induction with
      | empty => exact absurd hS Finset.not_nonempty_empty
      | cons a s ha ihs =>
        by_cases hs' : s.Nonempty
        · rw [Finset.sup'_cons hs', Finset.sup'_cons hs', Rectangle.sup_mul, ihs hs']
        · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
          subst hse
          have hs1 : ∀ {β} [SemilatticeSup β] (q : _ → β), (Finset.cons a ∅ ha).sup' hS q = q a := by
            intro β _ q; exact le_antisymm (Finset.sup'_le _ _ fun b hb => by simp at hb; subst hb; exact le_rfl)
              (Finset.le_sup' q (by simp))
          rw [hs1, hs1]
    have hsup_mul_r : ∀ (S : Finset (Fin (h.n + 1))) (hS : S.Nonempty) (T : W.C.Cut) (F : Fin (h.n + 1) → W.C.Cut),
        T * S.sup' hS F = S.sup' hS (fun j => T * F j) := fun S hS T F => by
      induction S using Finset.cons_induction with
      | empty => exact absurd hS Finset.not_nonempty_empty
      | cons a s ha ihs =>
        by_cases hs' : s.Nonempty
        · rw [Finset.sup'_cons hs', Finset.sup'_cons hs', Rectangle.mul_sup, ihs hs']
        · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
          subst hse
          have hs1 : ∀ {β} [SemilatticeSup β] (q : _ → β), (Finset.cons a ∅ ha).sup' hS q = q a := by
            intro β _ q; exact le_antisymm (Finset.sup'_le _ _ fun b hb => by simp at hb; subst hb; exact le_rfl)
              (Finset.le_sup' q (by simp))
          rw [hs1, hs1]
    have hmap_sup_f : ∀ {α : Type} (S : Finset α) (hS : S.Nonempty) (F : α → W.C.Cut),
        σ.map (S.sup' hS F) = S.sup' hS (fun a => σ.map (F a)) := fun S hS F => by
      induction S using Finset.cons_induction with
      | empty => exact absurd hS Finset.not_nonempty_empty
      | cons a s ha ihs =>
        by_cases hs' : s.Nonempty
        · rw [Finset.sup'_cons hs', Finset.sup'_cons hs', Cat.map_sup, ihs hs']
        · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
          subst hse
          have hs1 : ∀ {β} [SemilatticeSup β] (q : _ → β), (Finset.cons a ∅ ha).sup' hS q = q a := by
            intro β _ q; exact le_antisymm (Finset.sup'_le _ _ fun b hb => by simp at hb; subst hb; exact le_rfl)
              (Finset.le_sup' q (by simp))
          rw [hs1, hs1]
    have hUA_eq : UA = SA_fin.sup' hSA_fin fA := hcA
    have hUB_eq : UB = SB_fin.sup' hSB_fin fB := hcB
    rw [hUA_eq, hUB_eq, hsup_mul_l SA_fin hSA_fin fA, hmap_sup_f SA_fin hSA_fin]
    refine Finset.sup'_le hSA_fin _ fun i _ => ?_
    rw [hsup_mul_r SB_fin hSB_fin (fA i) fB, hmap_sup_f SB_fin hSB_fin]
    refine Finset.sup'_le hSB_fin _ fun j _ => ?_
    have hi_le : i ≤ Fin.last g.n := Fin.le_last i
    have hj_le : j ≤ Fin.last h.n := Fin.le_last j
    dsimp only [fA, fB]
    rw [dite_eq_left hi_le, dite_eq_left hj_le]
    let ιi := lineIncl v (mul_le_mul_of_nonneg_left (g.strictMono.monotone hi_le) hs)
    let ιj := lineIncl v (mul_le_mul_of_nonneg_left (h.strictMono.monotone hj_le) hs)
    let SA := W.sat A (x.atCut (g.val i))
    let SB := W.sat B (y.atCut (h.val j))
    let Li := v.line (s * g.val i)
    let Lj := v.line (s * h.val j)
    have hli_i := lineIncl_on v (mul_le_mul_of_nonneg_left (g.strictMono.monotone hi_le) hs)
    have hli_j := lineIncl_on v (mul_le_mul_of_nonneg_left (h.strictMono.monotone hj_le) hs)
    have hprod_map : (ιi * A.id).map (Li.full * SA) * (ιj * B.id).map (Lj.full * SB) =
        ((ιi * A.id) * (ιj * B.id)).map ((Li.full * SA) * (Lj.full * SB)) :=
      (map_mul_cut (f := ιi * A.id) (g := ιj * B.id)
        (by rw [Tensor.src_mul, hli_i.src]; exact mul_le_full_cut le_rfl (reg_sat_le W (hregx i)))
        (by rw [Tensor.src_mul, hli_j.src]; exact mul_le_full_cut le_rfl (reg_sat_le W (hregy j)))).symm
    rw [hprod_map, ← map_comp σ _ (by
      rw [hσ_on.src, Tensor.tgt_mul, Tensor.tgt_mul, Tensor.tgt_mul, hli_i.tgt, hli_j.tgt]; rfl)]
    let σij : W.C.Arr := Li.id * (A.swap Lj) * B.id
    have hnat : Arr.comp σ ((ιi * A.id) * (ιj * B.id)) =
        Arr.comp ((ιi * ιj) * (A * B).id) σij := by
      have ha : Arr.comp σ ((ιi * A.id) * (ιj * B.id)) =
          (Arr.comp LA.id ιi * Arr.comp (A.swap LB) (A.id * ιj)) * Arr.comp B.id B.id := by
        dsimp [σ]
        rw [show (ιi * A.id) * (ιj * B.id) = (ιi * (A.id * ιj)) * B.id by simp only [mul_assoc],
          ← comp_mul_comp (by rw [Tensor.src_mul, Tensor.tgt_mul, Tensor.tgt_mul, hli_i.tgt, hli_j.tgt, (swap_on A LB).src]; rfl) rfl,
          ← comp_mul_comp hli_i.tgt (by rw [Tensor.tgt_mul, (swap_on A LB).src, hli_j.tgt]; rfl)]
      have hsw := swap_nat A.id ιj
      rw [show A.id.tgt = A from rfl, show A.id.src = A from rfl, hli_j.tgt, hli_j.src] at hsw
      have hL_id : Arr.comp LA.id ιi = ιi := by have := id_comp ιi; rwa [hli_i.tgt] at this
      have hB_id : Arr.comp B.id B.id = B.id := id_comp B.id
      rw [ha, hL_id, hB_id, hsw, id_mul]
      rw [show (ιi * ιj) * (A.id * B.id) = (ιi * (ιj * A.id)) * B.id by simp only [mul_assoc]]
      dsimp [σij]
      have hli_i_s : ιi.src = Li := hli_i.src
      have hli_j_s : ιj.src = Lj := hli_j.src
      rw [← comp_mul_comp (by rw [Tensor.src_mul, Tensor.src_mul, Tensor.tgt_mul, hli_i_s, hli_j_s, (swap_on A Lj).tgt]; rfl) rfl,
        ← comp_mul_comp hli_i_s.symm (by rw [Tensor.src_mul, hli_j_s, (swap_on A Lj).tgt]; rfl),
        show Arr.comp ιi Li.id = ιi by have := comp_id ιi; rwa [hli_i_s] at this,
        show Arr.comp B.id B.id = B.id from id_comp B.id]
    rw [hnat, map_comp _ σij (by
      rw [Tensor.src_mul, Tensor.src_mul, Tensor.tgt_mul, Tensor.tgt_mul, hli_i.src, hli_j.src, (swap_on A Lj).tgt]
      change Li * Lj * (A * B) = Li * (Lj * A) * B
      simp only [mul_assoc])]
    have hσij_map : σij.map ((Li.full * SA) * (Lj.full * SB)) =
        (Li * Lj).full * (SA * SB) := by
      dsimp [σij]
      rw [show (Li.full * SA) * (Lj.full * SB) = (Li.full * (SA * Lj.full)) * SB by simp only [mul_assoc]]
      have h1 : (Li.id * A.swap Lj * B.id).map ((Li.full * (SA * Lj.full)) * SB) =
          (Li.id * A.swap Lj).map (Li.full * (SA * Lj.full)) * B.id.map SB :=
        map_mul_cut (f := Li.id * A.swap Lj) (g := B.id)
          (by rw [Tensor.src_mul, (swap_on A Lj).src, Rectangle.full_mul, show Li.id.src = Li from rfl]
              exact mul_mono_right (by rw [Rectangle.full_mul]; exact mul_mono_left (reg_sat_le W (hregx i))))
          (reg_sat_le W (hregy j))
      have h2 : (Li.id * A.swap Lj).map (Li.full * (SA * Lj.full)) =
          Li.id.map Li.full * (A.swap Lj).map (SA * Lj.full) :=
        map_mul_cut (f := Li.id) (g := A.swap Lj) le_rfl
          (by rw [(swap_on A Lj).src]; exact mul_le_full_cut (reg_sat_le W (hregx i)) le_rfl)
      rw [h1, h2, show Li.id.map Li.full = Li.full from map_id le_rfl,
        show B.id.map SB = SB from map_id (reg_sat_le W (hregy j)),
        Rectangle.map_swap (reg_sat_le W (hregx i)) le_rfl, Rectangle.full_mul]
      simp only [mul_assoc]; rfl
    rw [hσij_map]
    obtain ⟨k, hk⟩ := hc_mem i j
    let k' : Fin (c'.n + 1) := ⟨k.val, k.isLt⟩
    have hsum_s : s * g.val i + s * h.val j = s * c.val k := by rw [hk]; ring
    have hLij : Li * Lj = v.line (s * c.val k) := by dsimp [Li, Lj]; rw [← v.add, hsum_s]
    have hι_eq : ιi * ιj = lineIncl v (mul_le_mul_of_nonneg_left (c'.strictMono.monotone (Fin.le_last k')) hs) := by
      refine bundle_ext (bundle_line v _) ?_ (lineIncl_on v _) ?_
      · have := on_mul hli_i hli_j
        rwa [hLij, hLC] at this
      · rw [map_arr_mul W.η, eta_lineIncl, eta_lineIncl, eta_lineIncl,
          eta_line v, eta_line v, eta_line v, ← id_mul, mul_one]
    have hsat_le : SA * SB ≤ W.sat (A * B) (z'.atCut (c'.val k')) := by
      rw [atCut_castFlag, ← reg_sat_mul W hA hB (hregx i) (hregy j)]
      have hreg_p : W.Reg (A * B) (x.atCut (g.val i) * y.atCut (h.val j)) := by
        have hx := hregx i; have hy := hregy j
        refine reg_of_eq W (hA.mul hB) (mul_le_full_cut (reg_sat_le W hx) (reg_sat_le W hy)) ?_
        have hmi : W.sat A (x.atCut (g.val i)) * W.sat B (y.atCut (h.val j)) =
            (A.incl SA * B.incl SB).im := by
          rw [Arr.im, Tensor.src_mul, Rectangle.full_mul,
            map_mul_cut (f := A.incl SA) (g := B.incl SB) le_rfl le_rfl,
            show (A.incl SA).src = A.sub SA from rfl,
            show (B.incl SB).src = B.sub SB from rfl,
            map_incl_full (reg_sat_le W hx), map_incl_full (reg_sat_le W hy)]
        rw [hmi, map_cut_im W.η, map_arr_mul W.η, Arr.im, Tensor.src_mul, Rectangle.full_mul,
          map_mul_cut (f := W.η.arr (A.incl _)) (g := W.η.arr (B.incl _)) le_rfl le_rfl]
        change (W.η.arr (A.incl _)).im * (W.η.arr (B.incl _)).im = _
        rw [← map_cut_im W.η, ← map_cut_im W.η, incl_im (reg_sat_le W hx), incl_im (reg_sat_le W hy),
          reg_eta_sat W hx, reg_eta_sat W hy]
      have hz_rk : W.Reg (A * B) (z.atCut (c.val k)) := by
        have := hregz k'; rwa [atCut_castFlag] at this
      exact reg_sat_mono W hreg_p hz_rk
        (hk ▸ mul_le_tensorFlag _ _ x y (g.val i) (h.val j))
    rw [hι_eq, hLij, show UC = _ from hcC]
    refine le_trans (map_mono _ (mul_mono_right hsat_le)) ?_
    let SC_fin := Finset.univ.filter (fun m : Fin (c'.n + 1) => m ≤ Fin.last c'.n)
    have hk_mem : k' ∈ SC_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_last k'⟩
    let fC : Fin (c'.n + 1) → W.C.Cut := fun m =>
      if hmk : m ≤ Fin.last c'.n then
        (lineIncl v (mul_le_mul_of_nonneg_left (c'.strictMono.monotone hmk) hs) * (A * B).id).map
          ((v.line (s * c'.val m)).full * W.sat (A * B) (z'.atCut (c'.val m)))
      else ⊥
    have hfk : fC k' = (lineIncl v (mul_le_mul_of_nonneg_left (c'.strictMono.monotone (Fin.le_last k')) hs) * (A * B).id).map
        ((v.line (s * c.val k)).full * W.sat (A * B) (z'.atCut (c'.val k'))) := by
      dsimp only [fC]; rw [dite_eq_left (Fin.le_last k')]; rfl
    exact le_trans (le_of_eq hfk.symm) (Finset.le_sup' (s := SC_fin) (b := k') fC hk_mem)
  -- Step 2: equality σ.map (UA * UB) = UC via charge equality
  have hη_eq : W.η.cut (σ.map (UA * UB)) = W.η.cut UC := by
    have hmul_im : UA * UB = ((LA * A).incl UA * (LB * B).incl UB).im := by
      rw [Arr.im, Tensor.src_mul, Rectangle.full_mul,
        map_mul_cut (f := (LA * A).incl UA) (g := (LB * B).incl UB) le_rfl le_rfl,
        show ((LA * A).incl UA).src = (LA * A).sub UA from rfl,
        show ((LB * B).incl UB).src = (LB * B).sub UB from rfl,
        map_incl_full hUA, map_incl_full hUB]
    rw [map_cut_map W.η σ (by rw [hσ_on.src]; exact mul_le_full_cut hUA hUB), hσ_eta,
      hmul_im, map_cut_im W.η, map_arr_mul W.η,
      eta_incl_cutSeq v s hs A hA g hregx _, eta_incl_cutSeq v s hs B hB h hregy _,
      ← id_mul, epi_id,
      show W.η.ob (LA * A) * W.η.ob (LB * B) = W.η.ob (A * B) by
        rw [map_ob_mul W.η, map_ob_mul W.η, map_ob_mul W.η, eta_line v, eta_line v, one_mul, one_mul],
      show (W.η.ob (A * B)).id.map (W.η.ob (A * B)).id.tgt.full = (W.η.ob (A * B)).full from map_id le_rfl,
      cutSeq_eta_full v s hs (A * B) (hA.mul hB) c' hregz _]
    exact (congrArg Ob.full (by rw [map_ob_mul W.η, eta_line v, one_mul] :
      W.η.ob (v.line (s * c'.val (Fin.last c'.n)) * (A * B)) = W.η.ob (A * B))).symm
  have hcharge_eq : W.charge (σ.map (UA * UB)) = W.charge UC := by
    rw [charge_map_mono W.charge hσ_iso.1 (by rw [hσ_on.src]; exact mul_le_full_cut hUA hUB)]
    have hmul_im : UA * UB = ((LA * A).incl UA * (LB * B).incl UB).im := by
      rw [Arr.im, Tensor.src_mul, Rectangle.full_mul,
        map_mul_cut (f := (LA * A).incl UA) (g := (LB * B).incl UB) le_rfl le_rfl,
        show ((LA * A).incl UA).src = (LA * A).sub UA from rfl,
        show ((LB * B).incl UB).src = (LB * B).sub UB from rfl,
        map_incl_full hUA, map_incl_full hUB]
    have hmono_i : ((LA * A).incl UA * (LB * B).incl UB).Mono := by
      rw [mul_eq_comp_left]
      exact mono_comp (flat_mono (by rw [incl_tgt]; exact ((bundle_line v tB).mul hB).flat) (incl_mono _ _))
        (flat_left_mono (bundle_modAt v s hs A hA g).flat (incl_mono _ _))
        (by rw [Tensor.src_mul, Tensor.tgt_mul, incl_tgt]; rfl)
    have hd_prod : W.charge (UA * UB) = W.d (modAt v s hs A g * modAt v s hs B h) := by
      rw [hmul_im]; exact d_im W (by rw [Tensor.src_mul]; rfl) hmono_i
    rw [hd_prod, W.d_mul (bundle_modAt v s hs A hA g),
      d_modAt v s hs A hA h0x g hregx, d_modAt v s hs B hB h0y h hregy,
      show W.r (modAt v s hs A g) = W.r A by
        change len (W.η.ob _).full = len (W.η.ob A).full; rw [(sameRat_modAt v s hs A hA g hregx).eta],
      show W.r (modAt v s hs B h) = W.r B by
        change len (W.η.ob _).full = len (W.η.ob B).full; rw [(sameRat_modAt v s hs B hB h hregy).eta],
      ← d_sub W hUC]
    change _ = W.d (modAt v s hs (A * B) c')
    have h0z' : anchor 0 ≤ z' := by
      rw [anchor_le_iff]; apply Subtype.ext
      change z'.atCut 0 = (W.η.ob (A * B)).full
      rw [atCut_castFlag, map_ob_mul W.η]
      have hp0 : (0, 0) ∈ Finset.univ.filter (fun p : Fin (g.n + 1) × Fin (h.n + 1) => 0 ≤ g.val p.1 + h.val p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [g.zero_eq, h.zero_eq, add_zero]⟩
      rcases atCut_tensorFlag_simple (W.η.ob A) (W.η.ob B) h0x h0y g h 0 with ⟨hp, he⟩ | ⟨he, _⟩
      · apply le_antisymm (atCut_le z 0)
        rw [he]; refine le_trans ?_ (Finset.le_sup' _ hp0)
        rw [g.zero_eq, h.zero_eq, show x.atCut 0 = (W.η.ob A).full from congrArg Subtype.val (anchor_le_iff.mp h0x),
          show y.atCut 0 = (W.η.ob B).full from congrArg Subtype.val (anchor_le_iff.mp h0y), Rectangle.full_mul]
      · rw [he] at hp0; exact (Finset.notMem_empty _ hp0).elim
    rw [d_modAt v s hs (A * B) (hA.mul hB) h0z' c' hregz, W.d_mul hA,
      len_castFlag, len_tensorFlag (W.η.ob A) (W.η.ob B) x y]
    dsimp [Coh.r]; ring
  have hU_eq : σ.map (UA * UB) = UC := eq_of_charge_le W hle_UC hUC hη_eq hcharge_eq.ge
  -- Step 3: conclude equality of objects via Strict.compare
  let f : W.C.Arr := Arr.comp σ ((LA * A).incl UA * (LB * B).incl UB)
  have hf_im : f.im = ((LC * (A * B)).incl UC).im := by
    have hpar_f : σ.src = ((LA * A).incl UA * (LB * B).incl UB).tgt := by
      rw [hσ_on.src, Tensor.tgt_mul, incl_tgt, incl_tgt]
    rw [Arr.im, map_comp σ _ hpar_f,
      show (Arr.comp σ ((LA * A).incl UA * (LB * B).incl UB)).src =
        ((LA * A).incl UA * (LB * B).incl UB).src from rfl,
      ← Arr.im, Arr.im, Tensor.src_mul, Rectangle.full_mul,
      map_mul_cut (f := (LA * A).incl UA) (g := (LB * B).incl UB) le_rfl le_rfl,
      show ((LA * A).incl UA).src = (LA * A).sub UA from rfl,
      show ((LB * B).incl UB).src = (LB * B).sub UB from rfl,
      map_incl_full hUA, map_incl_full hUB, hU_eq, incl_im hUC]
  obtain ⟨τ, hτ_on, hτ_eq⟩ := factor_of_im_le
    (show f.tgt = ((LC * (A * B)).incl UC).tgt from hσ_on.tgt.trans (incl_tgt _ _).symm)
    (incl_mono _ UC) hf_im.le
  have hf_mono : f.Mono := mono_comp hσ_iso.1
    (by
      rw [mul_eq_comp_left]
      exact mono_comp (flat_mono (by rw [incl_tgt]; exact ((bundle_line v tB).mul hB).flat) (incl_mono _ _))
        (flat_left_mono (bundle_modAt v s hs A hA g).flat (incl_mono _ _))
        (by rw [Tensor.src_mul, Tensor.tgt_mul, incl_tgt]; rfl))
    (by rw [hσ_on.src, Tensor.tgt_mul, incl_tgt, incl_tgt])
  have hτ_iso : τ.Iso := by
    refine ⟨mono_of_comp_mono hτ_on.tgt.symm (hτ_eq.symm ▸ hf_mono), ?_⟩
    exact mono_map_inj (incl_mono (LC * (A * B)) UC) (hτ_on.tgt ▸ im_le_full τ) (hτ_on.tgt ▸ le_rfl) (by
      have hm : ((LC * (A * B)).incl UC).map τ.im = f.im := by
        rw [Arr.im, ← map_comp ((LC * (A * B)).incl UC) τ hτ_on.tgt.symm, hτ_eq,
          hτ_on.src]; exact map_full rfl
      rw [hm, hf_im, show ((LC * (A * B)).incl UC).map τ.tgt.full = ((LC * (A * B)).incl UC).im from by
        rw [hτ_on.tgt]; exact map_full rfl])
  have hf_src : f.src = modAt v s hs A g * modAt v s hs B h := by
    change ((LA * A).incl UA * (LB * B).incl UB).src = _; rw [Tensor.src_mul]; rfl
  have hτ_eta : W.η.arr τ = (W.η.ob τ.src).id := by
    have h1 := congrArg W.η.arr hτ_eq
    rw [map_arr_comp W.η hτ_on.tgt,
      eta_incl_cutSeq v s hs (A * B) (hA.mul hB) c' hregz _,
      show W.η.arr f = (W.η.ob (A * B)).id by
        rw [map_arr_comp W.η (by rw [hσ_on.src, Tensor.tgt_mul, incl_tgt, incl_tgt]),
          hσ_eta, map_arr_mul W.η, eta_incl_cutSeq v s hs A hA g hregx _,
          eta_incl_cutSeq v s hs B hB h hregy _,
          ← id_mul,
          show W.η.ob (LA * A) * W.η.ob (LB * B) = W.η.ob (A * B) by
            rw [map_ob_mul W.η, map_ob_mul W.η, map_ob_mul W.η, eta_line v, eta_line v, one_mul, one_mul]]
        exact id_comp (W.η.ob (A * B)).id] at h1
    have hob_c : W.η.ob (LC * (A * B)) = W.η.ob (A * B) := by
      rw [map_ob_mul W.η, eta_line v, one_mul]
    have hob_s : W.η.ob τ.src = W.η.ob (A * B) := by
      rw [hτ_on.src, hf_src, map_ob_mul W.η,
        (sameRat_modAt v s hs A hA g hregx).eta.symm, (sameRat_modAt v s hs B hB h hregy).eta.symm,
        ← map_ob_mul W.η]
    have hft : (W.η.arr τ).tgt = W.η.ob (A * B) := by
      have hh := (map_arr_on W.η hτ_on).tgt
      rw [show ((LC * (A * B)).incl UC).src = modAt v s hs (A * B) c' from rfl,
        (sameRat_modAt v s hs (A * B) (hA.mul hB) c' hregz).eta.symm] at hh
      exact hh
    rw [hob_c, ← hft, id_comp] at h1
    rw [hob_s, ← hft]; exact h1
  have hτ_id : τ = τ.src.id := Coh.Strict.compare hτ_iso hτ_eta fun hnb =>
    absurd (hτ_on.src.symm ▸ hf_src.symm ▸ (bundle_modAt v s hs A hA g).mul (bundle_modAt v s hs B hB h)) hnb
  have hst : τ.src = τ.tgt := by rw [hτ_id]; rfl
  exact hf_src.symm.trans (hτ_on.src.symm.trans (hst.trans hτ_on.tgt))

end ModAtMul

end Conjectures.Bsd.TiltFresh.PTensor
