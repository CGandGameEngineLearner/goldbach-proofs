import Mathlib
import Conjectures.Bsd.WaveeP347DiagonalFirstCoupling.DiagLimitOp

noncomputable section

namespace Conjectures.Bsd.DiagFirst

open Filter
open scoped Quaternion Classical Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC04 (Wall WallDom WallRep TensorWalls qRat RatReal)
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC06.Diagonal
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.LowerWaveEV1

/-! ## 1. Pullback helpers for `HMat.Step` and `Tower.Pencil` -/

private lemma hmat_step_pull {W : HMat ℕ} {P : QMat ℕ ℕ}
    (hP : P.Allowed) (hW : W.Step) : (W.pull P).Step := by
  obtain ⟨c, u, q, hu, hq, rfl⟩ := hW
  refine ⟨c, u * P, q, ?_, hq, ?_⟩
  · refine ⟨fun i j hij => ?_, fun i j => ?_⟩
    · change ∑ᶠ k : ℕ, u i k * P k j ≠ 0 at hij
      have hex : ∃ k : ℕ, u i k * P k j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hij (by simp [hall])
      obtain ⟨k, hk⟩ := hex
      have huk : u i k ≠ 0 := fun h0 => hk (by rw [h0, zero_mul])
      have hpk : P k j ≠ 0 := fun h0 => hk (by rw [h0, mul_zero])
      exact (hu.color huk).trans (hP.color hpk)
    · change ∑ᶠ k : ℕ, u i k * P k j ∈ Color.coeff c
      by_cases hfin : (Function.support fun k : ℕ => u i k * P k j).Finite
      · rw [finsum_eq_sum _ hfin]
        refine sum_mem fun k _ => ?_
        by_cases huk : u i k = 0
        · rw [huk, zero_mul]; exact zero_mem _
        · have hc : c = color k := hu.color huk
          exact mul_mem (hu.mem i k) (hc ▸ hP.mem k j)
      · rw [finsum_of_infinite_support hfin]; exact zero_mem _
  · rw [HMat.smul_pull, QMat.sq_mul]

private lemma tower_pencil_pull {T : SeedC06.Tower} [T.BasicLaws]
    {W : HMat ℕ} {s t : T.A} {P : QMat ℕ ℕ}
    (hP : P.Allowed) (pen : T.Pencil W s t) :
    T.Pencil (W.pull P) (T.pull P s) (T.pull P t) where
  left := T.pull_mem hP pen.left
  right := T.pull_mem hP pen.right
  bpf p hp := pen.bpf (p.comp (T.pull P)) (T.pull_pts hP hp)

/-! ## 2. Port & Comparison (`C06/Diagonal/Comparison.lean`) -/

section Comparison

variable [UPTheory]

structure Port (U : Ultrafilter ℕ) (C D : Sheet) [C.Length] [D.Length] where
  F : C.Map D
  G : (SheetU U C).Map (SheetU U D)
  total : F.Total
  pp : F.PP
  limTotal : G.Total
  lift : DiagLift U F G

instance instPortTotal {U : Ultrafilter ℕ} {C D : Sheet} [C.Length] [D.Length]
    (a : Port U C D) : a.F.Total := a.total

instance instPortPP {U : Ultrafilter ℕ} {C D : Sheet} [C.Length] [D.Length]
    (a : Port U C D) : a.F.PP := a.pp

instance instPortLimTotal {U : Ultrafilter ℕ} {C D : Sheet} [C.Length] [D.Length]
    (a : Port U C D) : a.G.Total := a.limTotal

lemma Port.lift_uob {U : Ultrafilter ℕ} {C D : Sheet} [C.Length] [D.Length]
    (a : Port U C D) {X : ℕ → C.Ob} (hx : UP.Fits (C := fun _ => C) U X) :
    a.G.ob (uob (C := fun _ => C) U X) = uob (C := fun _ => D) U (fun i => a.F.ob (X i)) :=
  a.lift.ob hx

lemma Port.lift_uarr {U : Ultrafilter ℕ} {C D : Sheet} [C.Length] [D.Length]
    (a : Port U C D) {f : ℕ → C.Arr} (hf : UP.FitsArr (C := fun _ => C) U f) :
    a.G.arr (uarr (C := fun _ => C) U f) = uarr (C := fun _ => D) U (fun i => a.F.arr (f i)) :=
  a.lift.arr hf

def Port.id (U : Ultrafilter ℕ) (C : Sheet) [C.Length] : Port U C C where
  F := idMap C
  G := idMap (SheetU U C)
  total := inferInstance
  pp := inferInstance
  limTotal := inferInstance
  lift := ⟨fun h => h, fun _ => rfl, fun _ => rfl⟩

lemma Port.fit {U : Ultrafilter ℕ} {C D : Sheet} [C.Length] [D.Length]
    (a : Port U C D) {f : ℕ → C.Arr} (hf : UP.FitsArr (C := fun _ => C) U f) :
    UP.FitsArr (C := fun _ => D) U (fun i => a.F.arr (f i)) := by
  refine ⟨?_, ?_⟩
  · simpa only [Map.src_arr] using a.lift.fits hf.src
  · simpa only [Map.tgt_arr] using a.lift.fits hf.tgt

structure Comparison {C C' : Sheet} [C.Length] [C'.Length]
    {g : Chart} {p p' : Finset ℕ} {W : ℕ → WallRep C ℤ} {W' : ℕ → WallRep C' ℤ}
    (U : Ultrafilter ℕ) (D : Sheet) [D.Length]
    (B : Batch g p W) (B' : Batch g p' W') where
  l : Port U C D
  r : Port U C' D
  sub : p ⊆ p'
  z : HMat ℕ
  valid : (WallDom.rat p').Valid z
  f : ℕ → HMat ℕ → D.Arr
  hom (i : ℕ) : ((W i).map l.F).Hom (g.dom p) (((W' i).map r.F).shift z) (f i)

namespace Comparison

variable {C C' D : Sheet} [C.Length] [C'.Length] [D.Length]
  {U : Ultrafilter ℕ} {g : Chart} {p p' : Finset ℕ}
  {W : ℕ → WallRep C ℤ} {W' : ℕ → WallRep C' ℤ}
  {B : Batch g p W} {B' : Batch g p' W'} (P : Comparison U D B B')
  {X : Widths} {A : HMat ℕ}

lemma shift_valid {A : HMat ℕ} (ha : (g.dom p).Valid A) : (g.dom p').Valid (P.z + A) :=
  WallDom.valid_add (WallDom.valid_mono Finset.subset_union_right P.valid)
    (WallDom.valid_mono (Finset.union_subset_union_right P.sub) ha)

include P in
lemma shift_step {w : Wall ℤ} (hw : (g.dom p).Step w) : (g.dom p').Step w :=
  WallDom.step_mono_finset (Finset.union_subset_union_right P.sub) hw

lemma valid_add (ha : (WallDom.rat p).Valid A) : (WallDom.rat p').Valid (P.z + A) :=
  WallDom.valid_add P.valid (WallDom.valid_mono P.sub ha)

lemma good (hx : ChartGood g p X) : ChartGood g p' (fixed P.z + X) :=
  (ChartGood.fixed (WallDom.valid_mono Finset.subset_union_right P.valid)).add (hx.mono P.sub)

lemma offset (A : HMat ℕ) (i : ℕ) : P.z + chartStrip g A i = chartStrip g (P.z + A) i := by
  exact add_left_comm P.z (thin g.l i) A

lemma on (i : ℕ) (ha : (g.dom p).Valid A) :
    (P.f i A).On (P.l.F.ob ((W i).X A)) (P.r.F.ob ((W' i).X (P.z + A))) :=
  (P.hom i).on ha

def LiftHom (i : ℕ) (h : HMat ℕ → D.Arr) : Prop :=
  ((B.D i).map P.l.F).Hom (g.dom p) (((B'.D i).map P.r.F).shift P.z) h

lemma exists_lift (i : ℕ) :
    ∃ h, P.LiftHom i h ∧ ∀ ⦃A⦄, (g.dom p).Valid A →
      (h A).comp (P.l.F.arr (B.q i A)) = (P.r.F.arr (B'.q i (P.z + A))).comp (P.f i A) := by
  have d := B'.frozen i
  have dc := chart_dom_closed g p'
  have sq : (((W' i).map P.r.F).shift P.z).Hom (g.dom p) (((B'.D i).map P.r.F).shift P.z)
      (fun A => P.r.F.arr (B'.q i (P.z + A))) :=
    WallHom.shift (WallHom.map P.r.F d.hom dc (WallLaws.typed (B'.std i).laws)
      (WallLaws.typed d.laws)) (fun _ => P.shift_valid) (fun _ => P.shift_step)
  exact (B.frozen i).lift P.l.F
    (WallLaws.shift (WallLaws.map P.r.F d.laws dc)
      (fun _ => P.shift_valid) (fun _ => P.shift_step))
    (fun j hj => WallKills.shift (WallKills.map P.r.F (d.kills hj))
      (fun _ => P.shift_valid) (fun _ => P.shift_step))
    (WallHom.trans (P.hom i) sq)

def lift (i : ℕ) : HMat ℕ → D.Arr := (P.exists_lift i).choose

lemma lift_hom (i : ℕ) :
    ((B.D i).map P.l.F).Hom (g.dom p) (((B'.D i).map P.r.F).shift P.z) (P.lift i) :=
  (P.exists_lift i).choose_spec.1

lemma lift_comm (i : ℕ) (ha : (g.dom p).Valid A) :
    (P.lift i A).comp (P.l.F.arr (B.q i A)) =
      (P.r.F.arr (B'.q i (P.z + A))).comp (P.f i A) :=
  (P.exists_lift i).choose_spec.2 ha

lemma lift_on (i : ℕ) (ha : (g.dom p).Valid A) :
    (P.lift i A).On (P.l.F.ob ((B.D i).X A)) (P.r.F.ob ((B'.D i).X (P.z + A))) :=
  (P.lift_hom i).on ha

def thinMap (A : HMat ℕ) : (SheetU U D).Arr :=
  uarr (C := fun _ => D) U (fun i => P.f i (chartStrip g A i))

def wide (X : Widths) : (SheetU U D).Arr :=
  uarr (C := fun _ => D) U (fun i => P.lift i (X i))

private lemma thin_on (ha : (WallDom.rat p).Valid A) (i : ℕ) :
    (P.f i (chartStrip g A i)).On
      (P.l.F.ob ((W i).X (chartStrip g A i)))
      (P.r.F.ob ((W' i).X (chartStrip g (P.z + A) i))) := by
  rw [← P.offset]
  exact P.on i (chartStrip_valid g ha i)

lemma fits (ha : (WallDom.rat p).Valid A) :
    UP.FitsArr (C := fun _ => D) U (fun i => P.f i (chartStrip g A i)) :=
  fitsArr_of_on (P.l.lift.fits (B.strip_fit U ha))
    (P.r.lift.fits (B'.strip_fit U (P.valid_add ha)))
    (Eventually.of_forall (P.thin_on ha))

lemma thinMap_on (ha : (WallDom.rat p).Valid A) :
    (P.thinMap A).On
      (P.l.G.ob ((diagNarrow U g.l W).X A))
      (P.r.G.ob ((diagNarrow U g.l W').X (P.z + A))) := by
  have h := uarr_on (U := U) (C := fun _ => D) (Eventually.of_forall (P.thin_on ha))
  change (P.thinMap A).On
    (uob (C := fun _ => D) U fun i => P.l.F.ob ((W i).X (chartStrip g A i)))
    (uob (C := fun _ => D) U fun i => P.r.F.ob ((W' i).X (chartStrip g (P.z + A) i))) at h
  rw [← P.l.lift_uob (B.strip_fit U ha),
    ← P.r.lift_uob (B'.strip_fit U (P.valid_add ha))] at h
  exact h

section WithFree

variable [FreeUl U]

lemma fits_lift (hx : ChartGood g p X) :
    UP.FitsArr (C := fun _ => D) U (fun i => P.lift i (X i)) :=
  fitsArr_of_on (P.l.lift.fits (B.fits U hx)) (P.r.lift.fits (B'.fits U (P.good hx)))
    (Eventually.of_forall fun i => P.lift_on i (hx.ok i))

lemma wide_on (hx : ChartGood g p X) :
    (P.wide X).On (P.l.G.ob (B.obj U X)) (P.r.G.ob (B'.obj U (fixed P.z + X))) := by
  unfold Batch.obj
  rw [P.l.lift_uob (B.fits U hx), P.r.lift_uob (B'.fits U (P.good hx))]
  exact uarr_on (Eventually.of_forall fun i => P.lift_on i (hx.ok i))

lemma square (ha : (WallDom.rat p).Valid A) :
    (P.wide (chartStrip g A)).comp (P.l.G.arr (B.proj U A)) =
      (P.r.G.arr (B'.proj U (P.z + A))).comp (P.thinMap A) := by
  have x := B.fits_q U ha
  have y := B'.fits_q U (P.valid_add ha)
  unfold wide Batch.proj thinMap
  rw [P.l.lift_uarr x, P.r.lift_uarr y,
    ← uarr_comp (P.fits_lift (scope_strip_good B.scope ha)) (P.l.fit x),
    ← uarr_comp (P.r.fit y) (P.fits ha)]
  refine uarr_congr (Eventually.of_forall fun i => ?_)
  rw [P.lift_comm i (chartStrip_valid g ha i), P.offset]

open Batch

structure Match (a : B.Op U) (b : B'.Op U) : Prop where
  deg : a.degree = b.degree
  sq {X : Widths} : ChartGood g p X →
    (P.wide (X + a.degree)).comp (P.l.G.arr (a.run X)) =
      (P.r.G.arr (b.run (fixed P.z + X))).comp (P.wide X)

lemma match_one : P.Match 1 1 where
  deg := rfl
  sq hx := by
    rw [Op.degree_one, Op.run_one hx, Op.run_one (P.good hx), add_zero,
      map_arr_idT P.l.G, map_arr_idT P.r.G,
      Arr.comp_id (P.wide_on hx).src, arr_id_comp (P.wide_on hx).tgt]

namespace Match

variable {P} {a c : B.Op U} {b d : B'.Op U}

private lemma mul_sq_iff (h : P.Match a b) (e : c.degree = d.degree)
    (hx : ChartGood g p X) :
    ((P.wide (X + (a * c).degree)).comp (P.l.G.arr ((a * c).run X)) =
      (P.r.G.arr ((b * d).run (fixed P.z + X))).comp (P.wide X)) ↔
    let j := P.r.G.arr (b.run (fixed P.z + X + d.degree))
    j.comp ((P.wide (X + c.degree)).comp (P.l.G.arr (c.run X))) =
      j.comp ((P.r.G.arr (d.run (fixed P.z + X))).comp (P.wide X)) := by
  have x := hx.add c.ok
  have y := P.good hx
  have u := c.on hx
  have v := d.on y
  have w := a.on x
  have z := b.on (y.add d.ok)
  dsimp only
  rw [Op.run_mul, Op.run_mul,
    map_arr_compT P.l.G (u.tgt.trans w.src.symm),
    map_arr_compT P.r.G (v.tgt.trans z.src.symm),
    Op.degree_mul, add_comm a.degree, ← add_assoc, ← Arr.comp_assoc,
    h.sq x, ← add_assoc, Arr.comp_assoc, Arr.comp_assoc, e]

lemma mul (h : P.Match a b) (k : P.Match c d) : P.Match (a * c) (b * d) where
  deg := by rw [Op.degree_mul, Op.degree_mul, h.deg, k.deg]
  sq hx := (mul_sq_iff h k.deg hx).mpr (by dsimp only; rw [k.sq hx])

lemma cancel {u : (B'.Op U)ˣ} (h : P.Match a (u : B'.Op U))
    (m : P.Match (a * c) ((u : B'.Op U) * d)) : P.Match c d := by
  have e := m.deg
  rw [Op.degree_mul, Op.degree_mul, h.deg] at e
  have e := add_left_cancel e
  refine ⟨e, fun {X} hx => ?_⟩
  have hy := (P.good hx).add d.ok
  have s := (mul_sq_iff h e hx).mp (m.sq hx)
  refine (map_iso_arrT P.r.G (Op.unit_run u hy)).1.cancel ?_ ?_ s
  · have w := P.wide_on (hx.add c.ok)
    have b0 := map_arr_on P.r.G ((u : B'.Op U).on hy)
    have l0 := map_arr_on P.l.G (c.on hx)
    rw [Arr.tgt_comp, w.tgt, b0.src, ← add_assoc, e]
  · have w := P.wide_on hx
    have b0 := map_arr_on P.r.G ((u : B'.Op U).on hy)
    have r0 := map_arr_on P.r.G (d.on (P.good hx))
    rw [Arr.tgt_comp, r0.tgt, b0.src]

lemma inv {v : (B.Op U)ˣ} {u : (B'.Op U)ˣ} (h : P.Match (v : B.Op U) (u : B'.Op U)) :
    P.Match ((v⁻¹ : (B.Op U)ˣ) : B.Op U) ((u⁻¹ : (B'.Op U)ˣ) : B'.Op U) := by
  apply cancel h
  simpa only [← Units.val_mul, mul_inv_cancel, Units.val_one] using P.match_one

end Match

lemma match_wall {v : ℕ → Wall ℤ} (hv : Admitted g p v) :
    P.Match (B.wall U hv) (B'.wall U (hv.mono P.sub)) where
  deg := rfl
  sq {X} hx := by
    have fx := B.fits_wall U hv hx
    have fy := B'.fits_wall U (hv.mono P.sub) (P.good hx)
    unfold wide
    rw [B.run_wall U hv hx, B'.run_wall U (hv.mono P.sub) (P.good hx), degree_wall,
      P.l.lift_uarr fx, P.r.lift_uarr fy,
      ← uarr_comp (P.fits_lift (hx.add hv.good)) (P.l.fit fx),
      ← uarr_comp (P.r.fit fy) (P.fits_lift hx)]
    exact uarr_congr (Eventually.of_forall fun i => (P.lift_hom i).comm (hx.ok i) (hv.step i))

variable [C.Ranked] [C'.Ranked]

lemma match_signed (a : Leg g) (t : ℚ) :
    P.Match ((B.signed U a t : (B.Op U)ˣ) : B.Op U)
      ((B'.signed U a t : (B'.Op U)ˣ) : B'.Op U) := by
  have pos (s : ℚ) (hs : 0 ≤ s) :
      P.Match ((B.positive U a s hs : (B.Op U)ˣ) : B.Op U)
        ((B'.positive U a s hs : (B'.Op U)ˣ) : B'.Op U) := by
    rw [val_positive, val_positive]
    exact P.match_wall _
  rw [signed, signed, Units.val_mul, Units.val_mul]
  exact (pos _ (posPart_nonneg t)).mul (pos _ (negPart_nonneg t)).inv

lemma match_eval (l : List (Leg g)) (H : HMat ℕ) :
    P.Match ((B.evalList U l H : (B.Op U)ˣ) : B.Op U)
      ((B'.evalList U l H : (B'.Op U)ˣ) : B'.Op U) := by
  induction l with
  | nil => exact P.match_one
  | cons a l ih =>
    rw [eval_cons, eval_cons, Units.val_mul, Units.val_mul]
    exact (P.match_signed a _).mul ih

theorem match_correct (H : HMat ℕ) : P.Match (B.correct U H) (B'.correct U H) :=
  P.match_eval (chartProgram g) H

end WithFree

end Comparison

end Comparison

/-! ## 3. Marker transfer (`C06/Diagonal/Marker.lean`) -/

section Transport

variable {C : Sheet} {T : SeedC06.Tower} [C.Linear KB]
  {W V : WallRep C ℤ} {f : HMat ℕ → C.Arr} {n : MarkMap T C} {p r : Finset ℕ}

def transport (f : HMat ℕ → C.Arr) (n : MarkMap T C) : MarkMap T C :=
  fun H A u => (arrInv (f (A + H))).comp ((n H A u).comp (f A))

theorem acts_transport [T.BasicLaws] (i : W.Iso (WallDom.rat p) V f)
    (w : WallTyped W (WallDom.rat p)) (v : WallTyped V (WallDom.rat p))
    (h : DiagActs p r V n) (hr : r ⊆ p) :
    DiagActs p r W (transport f n) ∧
    (transport f n).Intertwine (WallDom.rat p) (WallDom.rat r).Valid n f := by
  have pc := WallDom.markClosed_rat hr
  have t : WallMarkTyped W (WallDom.rat p) (WallDom.rat r).Valid (transport f n) := by
    intro A H u ha hv hu
    have x := i.on ha
    have y := i.on (pc.valid ha hv)
    have z := h.laws.on ha hv hu
    unfold transport
    exact (⟨by rw [arrInv_src, y.tgt], by rw [arrInv_tgt, y.src]⟩ :
      (arrInv (f (A + H))).On (V.X (A + H)) (W.X (A + H))).comp (z.comp x)
  have e : (transport f n).Intertwine (WallDom.rat p) (WallDom.rat r).Valid n f := by
    intro A H u ha hv hu
    have x := i.on ha
    have y := i.on (pc.valid ha hv)
    have z := h.laws.on ha hv hu
    unfold transport
    rw [← Arr.comp_assoc, iso_comp_inv (i.iso (pc.valid ha hv)),
      arr_id_comp (by rw [Arr.tgt_comp, z.tgt, y.tgt])]
  have j := WallIso.symm i (WallDom.rat_closed p) w v
  have e' : n.Intertwine (WallDom.rat p) (WallDom.rat r).Valid (transport f n)
      (fun A => arrInv (f A)) := by
    intro A H u ha hv hu
    have x := i.on ha
    have y := i.on (pc.valid ha hv)
    have z := h.laws.on ha hv hu
    have ht := t ha hv hu
    have h1 := congrArg (fun g => (arrInv (f (A + H))).comp (g.comp (arrInv (f A)))) (e ha hv hu)
    rw [← Arr.comp_assoc (arrInv (f (A + H))), ← Arr.comp_assoc (arrInv (f (A + H))),
      iso_inv_comp (i.iso (pc.valid ha hv)),
      arr_id_comp (by rw [ht.tgt, y.src]),
      Arr.comp_assoc (n H A u), iso_comp_inv (i.iso ha),
      Arr.comp_id (by rw [z.src, x.tgt])] at h1
    exact h1.symm
  exact ⟨⟨WallIso.markLaws j e' (WallDom.rat_closed p) pc w t h.laws,
    WallIso.markLinear j e' pc.zero t h.linear,
    WallIso.markCover j e' pc t h.cover⟩, e⟩

end Transport

namespace Batch.Ink

variable {g : Chart} {p : Finset ℕ} {C : Sheet} {T : SeedC06.Tower} [C.Linear KB]
  [C.Length] {W : ℕ → WallRep C ℤ} {B : Batch g p W} {m : ℕ → MarkMap T C}
  (I : B.Ink m) (U : Ultrafilter ℕ)
  {X : Widths} {A H K : HMat ℕ} {u v : T.A}

def raw (i : ℕ) (H A : HMat ℕ) (u : T.A) : C.Arr :=
  I.n i (H.pull g.P) A (T.pull g.P u)

def stamp [UPTheory] (H : HMat ℕ) (X : Widths) (u : T.A) : (SheetU U C).Arr :=
  uarr (C := fun _ => C) U (fun i => I.raw i H (X i) u)

section Basic

variable [T.BasicLaws]

lemma raw_on (ha : (g.dom p).Valid A) (h : (WallDom.rat g.r).Valid H) (hu : u ∈ T.H H) (i : ℕ) :
    (I.raw i H A u).On ((B.D i).X A) ((B.D i).X (A + H.pull g.P)) :=
  (I.acts i).laws.on ha (g.p_valid h) (T.pull_mem g.allowed hu)

lemma fits_raw [UPTheory] [FreeUl U] (hx : ChartGood g p X) (h : (WallDom.rat g.r).Valid H) (hu : u ∈ T.H H) :
    UP.FitsArr (C := fun _ => C) U (fun i => I.raw i H (X i) u) :=
  fitsArr_of_on (B.fits U hx) (B.fits U (hx.add (Batch.chart_good_left g p h)))
    (Eventually.of_forall fun i => I.raw_on (hx.ok i) h hu i)

variable [UPTheory]

lemma stamp_on (hx : ChartGood g p X) (h : (WallDom.rat g.r).Valid H) (hu : u ∈ T.H H) :
    (I.stamp U H X u).On (B.obj U X) (B.obj U (X + Batch.chartLeft g H)) :=
  uarr_on (Eventually.of_forall fun i => I.raw_on (hx.ok i) h hu i)

def stampOp (h : (WallDom.rat g.r).Valid H) (hu : u ∈ T.H H) : B.Op U :=
  Op.build (Batch.chartLeft g H) (Batch.chart_good_left g p h)
    (fun X => I.stamp U H X u) (fun _ hx => I.stamp_on U hx h hu)

lemma run_stampOp {h : (WallDom.rat g.r).Valid H} {hu : u ∈ T.H H} (hx : ChartGood g p X) :
    (I.stampOp U h hu).run X = I.stamp U H X u :=
  Op.run_build hx

lemma degree_stampOp {h : (WallDom.rat g.r).Valid H} {hu : u ∈ T.H H} :
    (I.stampOp U h hu).degree = Batch.chartLeft g H := rfl

variable [FreeUl U]

private lemma stamp_central (h : (WallDom.rat g.r).Valid H) (hu : u ∈ T.H H) :
    B.Central U (I.stampOp U h hu) := by
  intro w hw
  apply Op.ext
  · rw [Op.degree_mul, Op.degree_mul, add_comm]
  intro X hx
  have l := hx.add hw.good
  have r := hx.add (Batch.chart_good_left g p h)
  rw [Op.run_mul, Op.run_mul, degree_stampOp, degree_wall,
    B.run_wall U hw hx, B.run_wall U hw r, I.run_stampOp U l, I.run_stampOp U hx]
  unfold stamp
  rw [← uarr_comp (I.fits_raw U l h hu) (B.fits_wall U hw hx),
    ← uarr_comp (B.fits_wall U hw r) (I.fits_raw U hx h hu)]
  exact uarr_congr (Eventually.of_forall fun i =>
    (I.acts i).laws.comm (hx.ok i) (g.p_valid h) (T.pull_mem g.allowed hu) (hw.step i))

private lemma stamp_mul (h : (WallDom.rat g.r).Valid H) (k : (WallDom.rat g.r).Valid K)
    (hu : u ∈ T.H H) (hv : v ∈ T.H K) (hw : v * u ∈ T.H (H + K)) :
    I.stampOp U (WallDom.valid_add h k) hw = I.stampOp U k hv * I.stampOp U h hu := by
  apply Op.ext
  · rw [Op.degree_mul, degree_stampOp, degree_stampOp, degree_stampOp, add_comm (Batch.chartLeft g K)]
    simp only [Batch.chartLeft, hmat_add_pull, fixed_add]
  intro X hx
  have l := hx.add (Batch.chart_good_left g p h)
  rw [Op.run_mul, degree_stampOp, I.run_stampOp U hx, I.run_stampOp U hx, I.run_stampOp U l]
  unfold stamp
  rw [← uarr_comp (I.fits_raw U l k hv) (I.fits_raw U hx h hu)]
  refine uarr_congr (Eventually.of_forall fun i => ?_)
  rw [raw, hmat_add_pull, map_mul]
  exact (I.acts i).laws.mul (hx.ok i) (g.p_valid h) (g.p_valid k)
    (T.pull_mem g.allowed hu) (T.pull_mem g.allowed hv)

private lemma stamp_cover [C.Ab] {Y : Widths} (hx : ChartGood g p X)
    (h : (WallDom.rat g.r).Valid H) (e : Y = X + Batch.chartLeft g H)
    (step : H.Step) (pen : T.Pencil H u v) (nz : (B.obj U X).full ≠ ⊥) :
    (I.stamp U H Y v).im ⊔ (I.stamp U H Y u).im = (B.obj U (Y + Batch.chartLeft g H)).full := by
  subst Y
  have hl := Batch.chart_good_left g p h
  have hne : ∀ᶠ i in (U : Filter ℕ), ((B.D i).X (X i)).full ≠ ⊥ := by
    by_contra hnot
    have hev : ∀ᶠ i in (U : Filter ℕ), ((B.D i).X (X i)).full = ⊥ :=
      ((U.eventually_or.mp (Eventually.of_forall fun i => em _)).resolve_left hnot).mono
        fun _ => not_not.mp
    apply nz
    rw [Batch.obj, ← ucut_full (B.fits U hx), ← ucut_bot (U := U) (C := fun _ => C)]
    exact ucut_congr hev
  have h1 := I.fits_raw U (hx.add hl) h pen.right
  have h2 := I.fits_raw U (hx.add hl) h pen.left
  rw [stamp, stamp, ← ucut_im h1, ← ucut_im h2, ← ucut_sup (fitsCut_im h1) (fitsCut_im h2),
    Batch.obj, ← ucut_full (B.fits U ((hx.add hl).add hl))]
  exact ucut_congr (hne.mono fun i hn =>
    (I.acts i).cover (hx.ok i) (g.p_valid h) (hmat_step_pull g.allowed step)
      (tower_pencil_pull g.allowed pen) hn)

variable [C.Ranked]

def inner : MarkMap T (SheetU U C) :=
  fun H A u =>
    ((B.correct U H).run (chartStrip g A + Batch.chartLeft g H)).comp
      (I.stamp U H (chartStrip g A) u)

def op (h : (WallDom.rat g.r).Valid H) (hu : u ∈ T.H H) : B.Op U :=
  B.correct U H * I.stampOp U h hu

private lemma op_degree {h : (WallDom.rat g.r).Valid H} {hu : u ∈ T.H H} :
    (I.op U h hu).degree = fixed H := by
  rw [op, Op.degree_mul, degree_stampOp, B.correct_degree U h, sub_add_cancel]

private lemma read (ha : (WallDom.rat p).Valid A) (h : (WallDom.rat g.r).Valid H) (hu : u ∈ T.H H) :
    I.inner U H A u = (I.op U h hu).run (chartStrip g A) := by
  rw [op, Op.run_mul, degree_stampOp, I.run_stampOp U (scope_strip_good B.scope ha)]
  rfl

private lemma zero (ha : (WallDom.rat p).Valid A) (hu : u ∈ T.H 0) :
    I.inner U 0 A u = I.stamp U 0 (chartStrip g A) u := by
  rw [I.read U ha (WallDom.valid_zero _) hu, op, correct_zero, one_mul,
    I.run_stampOp U (scope_strip_good B.scope ha)]

private lemma laws : (diagNarrow U g.l B.D).MarkLaws (WallDom.rat p) (WallDom.rat g.r).Valid
    (I.inner U) where
  on ha h hu :=
    (B.correct_on U ha h).comp (I.stamp_on U (scope_strip_good B.scope ha) h hu)
  one ha := by
    rw [I.zero U ha tower_one_mem]
    refine (uarr_congr (Eventually.of_forall fun i => ?_)).trans
      (uarr_id (B.fits U (scope_strip_good B.scope ha)))
    have hz : (0 : HMat ℕ).pull g.P = 0 := by
      apply HMat.ext; change g.P.adj * 0 * g.P = 0; rw [QMat.mul_zero, QMat.zero_mul]
    rw [raw, hz, map_one]
    exact (I.acts i).laws.one (chartStrip_valid g ha i)
  add {A H u v} ha h hu hv := by
    have hx := scope_strip_good B.scope ha
    have x := I.stamp_on U hx h hu
    have y := I.stamp_on U hx h hv
    have z := B.correct_on U ha h
    unfold inner
    rw [← Arr.comp_add _ (x.par y)]
    congr 1
    refine (uarr_congr (Eventually.of_forall fun i => ?_)).trans
      (uarr_add (I.fits_raw U hx h hu) (I.fits_raw U hx h hv))
    rw [raw, map_add]
    exact (I.acts i).laws.add (hx.ok i) (g.p_valid h)
      (T.pull_mem g.allowed hu) (T.pull_mem g.allowed hv)
  mul {A H K u v} ha h k hu hv := by
    have hw : v * u ∈ T.H (H + K) := by rw [mul_comm]; exact T.mul_mem hu hv
    have e : I.op U (WallDom.valid_add h k) hw = I.op U k hv * I.op U h hu := by
      have ca : B.correct U (H + K) = B.correct U K * B.correct U H := by
        rw [add_comm, correct_add]
      rw [op, op, op, ca, I.stamp_mul U h k hu hv hw]
      exact (B.commute_correct U (I.stamp_central U k hv) H).symm.mul_mul_mul_comm _ _
    rw [I.read U ha (WallDom.valid_add h k) hw, I.read U ha h hu,
      I.read U (WallDom.valid_add ha (WallDom.valid_mono B.scope.lower h)) k hv,
      e, Op.run_mul, op_degree, chartStrip_add]
  comm {A H u w} ha h hu hw := by
    have hz := WallDom.step_mono_finset (Finset.subset_union_right (s₁ := g.l)) hw
    have ad : Admitted g p (fun _ => w) := ⟨fun _ => hz, ChartGood.fixed
      (by
        have h1 := (chart_dom_closed g p).step (WallDom.valid_zero (g.l ∪ p)) hz
        simpa only [zero_add] using h1)⟩
    have co : Commute (I.op U h hu) (B.wall U ad) :=
      (B.central_correct U H ad).mul_left (I.stamp_central U h hu ad)
    have e := congrArg (fun a => a.run (chartStrip g A)) co.eq
    rw [Op.run_mul, Op.run_mul, op_degree, degree_wall, ← chartStrip_add g A H,
      show stepWidth (fun _ => w) = fixed w.wt from rfl, ← chartStrip_add g A w.wt,
      B.run_wall U ad (scope_strip_good B.scope ha),
      B.run_wall U ad (scope_strip_good B.scope
        (WallDom.valid_add ha (WallDom.valid_mono B.scope.lower h)))] at e
    rw [I.read U ha h hu, I.read U ((WallDom.rat_closed p).step ha hw) h hu]
    exact e

theorem acts_inner [C.Ab] : DiagActs p g.r (diagNarrow U g.l B.D) (I.inner U) where
  laws := I.laws U
  linear := by
    intro A ha a
    rw [I.zero U ha (tower_scalar_mem a)]
    refine (uarr_congr (Eventually.of_forall fun i => ?_)).trans
      (uarr_sca (B.fits U (scope_strip_good B.scope ha)) a)
    have hz : (0 : HMat ℕ).pull g.P = 0 := by
      apply HMat.ext; change g.P.adj * 0 * g.P = 0; rw [QMat.mul_zero, QMat.zero_mul]
    rw [raw, hz, AlgHom.commutes]
    exact (I.acts i).linear (chartStrip_valid g ha i) a
  cover := by
    intro A H u v ha h step pen nz
    have hx := scope_strip_good B.scope ha
    let a := B.correct U H
    have hIso := B.correct_iso U H hx
    have hRkEq : (a.run (chartStrip g A)).src.rk = (a.run (chartStrip g A)).tgt.rk :=
      hIso.1.len_eq.symm.trans hIso.2.len_eq
    have nz' : (B.obj U (chartStrip g A + a.degree)).full ≠ ⊥ := by
      rw [← (a.on hx).tgt, Ne, ← Ob.rk_eq_zero, ← hRkEq, Ob.rk_eq_zero, (a.on hx).src]
      exact nz
    have e : chartStrip g (A + H) = chartStrip g A + a.degree + Batch.chartLeft g H := by
      rw [chartStrip_add, add_assoc, B.correct_degree U h, sub_add_cancel]
    have c := I.stamp_cover U (hx.add a.ok) h e step pen nz'
    have hs := WallDom.valid_add ha (WallDom.valid_mono B.scope.lower h)
    have t := B.correct_on U hs h
    have y := (scope_strip_good B.scope hs).add (Batch.chart_good_left g p h)
    unfold inner
    rw [Arr.im_comp, Arr.im_comp, ← Arr.map_sup, c,
      show ((B.correct U H).run (chartStrip g (A + H) + Batch.chartLeft g H)).map
        (B.obj U (chartStrip g (A + H) + Batch.chartLeft g H)).full =
        ((B.correct U H).run (chartStrip g (A + H) + Batch.chartLeft g H)).im from by
        unfold Arr.im; rw [t.src],
      (B.correct_iso U H y).2.im, t.tgt]
    rfl

def transfer : MarkMap T (SheetU U C) := transport (B.proj U) (I.inner U)

private lemma pair [C.Ab] :
    DiagActs p g.r (diagNarrow U g.l W) (I.transfer U) ∧
    (I.transfer U).Intertwine (WallDom.rat p) (WallDom.rat g.r).Valid (I.inner U) (B.proj U) :=
  acts_transport (B.iso U) (B.typed U) (B.frozen_typed U) (I.acts_inner U) B.scope.lower

theorem acts_transfer [C.Ab] : DiagActs p g.r (diagNarrow U g.l W) (I.transfer U) :=
  (I.pair U).1

theorem transfer_comm [C.Ab] (ha : (WallDom.rat p).Valid A) (h : (WallDom.rat g.r).Valid H)
    (hu : u ∈ T.H H) :
    (B.proj U (A + H)).comp (I.transfer U H A u) =
      ((B.correct U H).run (chartStrip g A + Batch.chartLeft g H)).comp
        ((I.stamp U H (chartStrip g A) u).comp (B.proj U A)) :=
  ((I.pair U).2 ha h hu).trans (Arr.comp_assoc ..)

end Basic

end Batch.Ink

/-! ## 4. Naturality through marker transfer (`C06/Diagonal/Naturality.lean`) -/

section Naturality

variable [UPTheory] {C C' D : Sheet} [C.Length] [C'.Length] [D.Length]
  {U : Ultrafilter ℕ} {g : Chart} {p p' : Finset ℕ}
  {W : ℕ → WallRep C ℤ} {W' : ℕ → WallRep C' ℤ}
  {B : Batch g p W} {B' : Batch g p' W'}
  {A H : HMat ℕ} {T : SeedC06.Tower} {u : T.A}
  {m : ℕ → MarkMap T C} {m' : ℕ → MarkMap T C'}

namespace Port

def probe (S : Port U C D) (B : Batch g p W) (m : ℕ → MarkMap T C)
    (A H : HMat ℕ) (u : T.A) (i : ℕ) : D.Arr :=
  (S.F.arr (B.q i (chartStrip g A i + H.pull g.P))).comp
    (S.F.arr (m i (H.pull g.P) (chartStrip g A i) (T.pull g.P u)))

def readout (S : Port U C D) (B : Batch g p W) (m : ℕ → MarkMap T C)
    (A H : HMat ℕ) (u : T.A) : (SheetU U D).Arr :=
  uarr (C := fun _ => D) U (S.probe B m A H u)

section WithInk

variable [C.Linear KB] [T.BasicLaws] (S : Port U C D) (I : B.Ink m)

include I in
private lemma probe_eq (ha : (WallDom.rat p).Valid A) (h : (WallDom.rat g.r).Valid H)
    (hu : u ∈ T.H H) :
    S.probe B m A H u =
      fun i => (S.F.arr (I.raw i H (chartStrip g A i) u)).comp
        (S.F.arr (B.q i (chartStrip g A i))) := by
  funext i
  have hx := chartStrip_valid g ha i
  have hy := g.p_valid h
  have hv := T.pull_mem g.allowed hu
  have v := (I.orig i).laws.on hx hy hv
  have w := (B.frozen i).hom.on ((chart_dom_leftClosed g p).valid hx hy)
  have x := (B.frozen i).hom.on hx
  have y := I.raw_on hx h hu i
  unfold probe
  rw [← map_arr_compT S.F (v.tgt.trans w.src.symm),
    ← map_arr_compT S.F (x.tgt.trans y.src.symm),
    I.comm i hx hy hv]
  rfl

include I in
lemma fits_probe [FreeUl U] (ha : (WallDom.rat p).Valid A) (h : (WallDom.rat g.r).Valid H)
    (hu : u ∈ T.H H) :
    UP.FitsArr (C := fun _ => D) U (S.probe B m A H u) := by
  rw [S.probe_eq I ha h hu]
  exact fitsArr_comp (S.fit (I.fits_raw U (scope_strip_good B.scope ha) h hu))
    (S.fit (B.fits_q U ha))

include I in
private lemma readout_eq [FreeUl U] (ha : (WallDom.rat p).Valid A) (h : (WallDom.rat g.r).Valid H)
    (hu : u ∈ T.H H) :
    S.readout B m A H u =
      S.G.arr ((I.stamp U H (chartStrip g A) u).comp (B.proj U A)) := by
  have hx := scope_strip_good B.scope ha
  have xf := I.fits_raw U hx h hu
  have yf := B.fits_q U ha
  rw [readout, S.probe_eq I ha h hu, uarr_comp (S.fit xf) (S.fit yf),
    ← S.lift_uarr xf, ← S.lift_uarr yf]
  exact (map_arr_compT S.G
    ((B.proj_on U ha).tgt.trans (I.stamp_on U hx h hu).src.symm)).symm

lemma factor [FreeUl U] [C.Ab] [C.Ranked]
    (ha : (WallDom.rat p).Valid A) (h : (WallDom.rat g.r).Valid H) (hu : u ∈ T.H H) :
    (S.G.arr (B.proj U (A + H))).comp (S.G.arr (I.transfer U H A u)) =
      (S.G.arr ((B.correct U H).run (chartStrip g A + Batch.chartLeft g H))).comp
        (S.readout B m A H u) := by
  have v := (I.acts_transfer U).laws.on ha h hu
  have w := B.proj_on U (WallDom.valid_add ha (WallDom.valid_mono B.scope.lower h))
  have x := B.proj_on U ha
  have y := I.stamp_on U (scope_strip_good B.scope ha) h hu
  have z := B.correct_on U ha h
  rw [S.readout_eq I ha h hu,
    ← map_arr_compT S.G (v.tgt.trans w.src.symm),
    ← map_arr_compT S.G ((y.comp x).tgt.trans z.src.symm),
    I.transfer_comm U ha h hu]

end WithInk

end Port

namespace Comparison

variable (P : Comparison U D B B')

def Intertwines (m : ℕ → MarkMap T C) (m' : ℕ → MarkMap T C') : Prop :=
  ∀ i ⦃A H u⦄, (WallDom.rat p).Valid A → (WallDom.rat g.l).Valid H → u ∈ T.H H →
    (P.f i (chartStrip g A i + H)).comp (P.l.F.arr (m i H (chartStrip g A i) u)) =
      (P.r.F.arr (m' i H (chartStrip g (P.z + A) i) u)).comp (P.f i (chartStrip g A i))

private lemma probe_comm [T.BasicLaws] (e : P.Intertwines m m') (ha : (WallDom.rat p).Valid A)
    (h : (WallDom.rat g.r).Valid H) (hu : u ∈ T.H H) (i : ℕ) :
    (P.lift i (chartStrip g A i + H.pull g.P)).comp (P.l.probe B m A H u i) =
      (P.r.probe B' m' (P.z + A) H u i).comp (P.f i (chartStrip g A i)) := by
  have hv := g.p_valid h
  have hy := (chart_dom_leftClosed g p).valid (chartStrip_valid g ha i) hv
  unfold Port.probe
  rw [← Arr.comp_assoc, P.lift_comm i hy, Arr.comp_assoc,
    e i ha hv (T.pull_mem g.allowed hu), ← Arr.comp_assoc, ← add_assoc, P.offset]

private lemma readout_comm [FreeUl U] [T.BasicLaws] [C.Linear KB] [C'.Linear KB]
    (I : B.Ink m) (I' : B'.Ink m') (e : P.Intertwines m m')
    (ha : (WallDom.rat p).Valid A) (h : (WallDom.rat g.r).Valid H) (hu : u ∈ T.H H) :
    (P.wide (chartStrip g A + Batch.chartLeft g H)).comp (P.l.readout B m A H u) =
      (P.r.readout B' m' (P.z + A) H u).comp (P.thinMap A) := by
  have fl := P.fits_lift ((scope_strip_good B.scope ha).add (Batch.chart_good_left g p h))
  have fx := P.l.fits_probe I ha h hu
  have fy := P.r.fits_probe I' (P.valid_add ha) h hu
  unfold wide Port.readout thinMap
  rw [← uarr_comp fl fx, ← uarr_comp fy (P.fits ha)]
  exact uarr_congr (Eventually.of_forall (P.probe_comm e ha h hu))

private lemma correct_comm [C.Ranked] [C'.Ranked] [FreeUl U]
    (ha : (WallDom.rat p).Valid A) (h : (WallDom.rat g.r).Valid H) :
    (P.wide (chartStrip g (A + H))).comp
        (P.l.G.arr ((B.correct U H).run (chartStrip g A + Batch.chartLeft g H))) =
      (P.r.G.arr ((B'.correct U H).run (chartStrip g (P.z + A) + Batch.chartLeft g H))).comp
        (P.wide (chartStrip g A + Batch.chartLeft g H)) := by
  have e := (P.match_correct H).sq
    ((scope_strip_good B.scope ha).add (Batch.chart_good_left g p h))
  rw [B.correct_degree U h, add_assoc, add_comm (Batch.chartLeft g H), sub_add_cancel,
    ← add_assoc (fixed P.z), ← chartStrip_left, ← chartStrip_add g A H] at e
  exact e

theorem transfer_comm [C.Ranked] [C'.Ranked] [FreeUl U] [T.BasicLaws]
    [C.Linear KB] [C'.Linear KB] [C.Ab] [C'.Ab]
    (I : B.Ink m) (I' : B'.Ink m') (e : P.Intertwines m m')
    (ha : (WallDom.rat p).Valid A) (h : (WallDom.rat g.r).Valid H) (hu : u ∈ T.H H) :
    (P.thinMap (A + H)).comp (P.l.G.arr (I.transfer U H A u)) =
      (P.r.G.arr (I'.transfer U H (P.z + A) u)).comp (P.thinMap A) := by
  have hv := WallDom.valid_add ha (WallDom.valid_mono B.scope.lower h)
  have ha' := P.valid_add ha
  have y := P.thinMap_on hv
  have w := map_arr_on P.r.G ((I'.acts_transfer U).laws.on ha' h hu)
  rw [add_assoc] at w
  have z := map_arr_on P.r.G (B'.proj_on U (P.valid_add hv))
  apply (map_iso_arrT P.r.G (B'.proj_iso U (P.valid_add hv))).1.cancel
    (by rw [Arr.tgt_comp, y.tgt, z.src]) (by rw [Arr.tgt_comp, w.tgt, z.src])
  rw [← Arr.comp_assoc, ← P.square hv, Arr.comp_assoc, P.l.factor I ha h hu,
    ← Arr.comp_assoc, P.correct_comm ha h, Arr.comp_assoc, P.readout_comm I I' e ha h hu,
    ← Arr.comp_assoc, ← P.r.factor I' ha' h hu, add_assoc, Arr.comp_assoc]

end Comparison

end Naturality

end Conjectures.Bsd.DiagFirst
