import Conjectures.Bsd.ShaFinitenessNumberField.Part025
-- SPDX-License-Identifier: Apache-2.0

-- Bins
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Bin.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
noncomputable section

namespace OAI.NumberTheory.RFS.Photon

open OAI.NumberTheory.RankCircuits

variable {dim d m D : ℕ} [NeZero d] [NeZero m] [NeZero D]

def binV (h : m ∣ D) (e : Xtor dim ≃+ Xtor dim) (x : TapeBits → GridV dim D) (w : TapeBits) : GridV dim m :=
  snapV h (projectV e (x w))

variable {h : m ∣ D} {g : d ∣ D} {x y : TapeBits → GridV dim D}

lemma OrbitV.snap_balanced (hx : OrbitV h x) : Balanced (fun w => snapV h (x w)) := by
  apply balanced_of_prob_constant (hx.loc.map (snapV h))
  intro a b
  obtain ⟨g,hg⟩ := hx.move (a-b)
  refine prob_gate_congr g fun w => ?_
  rw [hg, snap_addV, ← eq_sub_iff_add_eq, sub_sub_cancel]

lemma OrbitV.bin_balanced (hx : OrbitV h x) (e : Xtor dim ≃+ Xtor dim) : Balanced (binV h e x) :=
  (hx.projected e).snap_balanced

lemma bin_finerV (h : m ∣ d) (g : d ∣ D) (e : Xtor dim ≃+ Xtor dim) (x : TapeBits → GridV dim D)
    (u v : TapeBits) (he : binV g e x u = binV g e x v) :
    binV (h.trans g) e x u = binV (h.trans g) e x v := by
  simpa only [binV, snap_snapV] using congrArg (snapV h) he

lemma OrbitV.prob_ne_bin (hx : OrbitV g x) (h : m ∣ d) (e : Xtor dim ≃+ Xtor dim)
    {r : ℝ} (hxy : ∀ w, dist (e (x w)) (e (y w)) ≤ r) :
    prob (fun w => binV (h.trans g) e x w ≠ binV (h.trans g) e y w) ≤
      18 * dim * m * (r + 3/d) := by
  classical
  have hr : 0 ≤ r := dist_nonneg.trans (hxy default)
  let p : GridV dim d → Prop := fun i => i ∈ edgeV h (r + 2/d)
  refine le_trans (b := prob fun w => p (binV g e x w)) (prob_mono fun w hne => ?_) ?_
  · exact of_not_not fun hw => hne (agree_via_snapV h g _ _ r hw (hxy w))
  rw [(hx.bin_balanced e).prob_eq_frac p, frac_card, div_le_iff₀ (by positivity)]
  have hc := edge_cardV (dim := dim) h (r + 2/d) (by positivity)
  rw [show Finset.univ.filter p = edgeV h (r + 2/d) by ext; simp [p]]
  rw [Nat.card_eq_fintype_card] at hc
  exact hc.trans_eq (by ring)

variable {n : ℕ}

omit [NeZero d] in
lemma PatternV.bin_gate {f : n ∣ D} (p : PatternV dim f g) (e : Xtor dim ≃+ Xtor dim)
    (t : GridV dim D) (q : GridV dim n) (w : TapeBits) :
    binV h e (p.pos t) ((p.gate q)⁻¹ w) = binV h e (p.pos (GridV.inc f q + t)) w := by
  rw [binV, binV, p.gate_pos]

lemma PatternV.prob_ne_bin {f : n ∣ D} (p : PatternV dim f g) (h : m ∣ d) (e : Xtor dim ≃+ Xtor dim)
    {C R : ℝ} (hb : ∀ w, |(p.b w : ℝ)| ≤ C)
    {z z' : GridV dim D} (hz : dist (e z) (e z') ≤ R) :
    prob (fun w => binV (h.trans g) e (p.pos z) w ≠ binV (h.trans g) e (p.pos z') w) ≤
      18 * dim * m * (C*R + 3/d) :=
  (p.orbit z).prob_ne_bin h e fun w =>
    (p.pos_dist e z z' w).trans (mul_le_mul (hb w) hz dist_nonneg
      ((abs_nonneg _).trans (hb w)))

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : ArenaV u K) {M : Type} (l : LayoutV u M)

def shiftCenterV (f : M → u.Γ) (w : TapeBits) : u.Grid u.D :=
  centerV B l ((l.shift f)⁻¹ w)

lemma shiftCenter_orbitV (f : M → u.Γ) :
    OrbitV (dvd_refl u.D) (shiftCenterV B l f) := by
  rw [show shiftCenterV B l f = _ from funext (center_shiftV B l f)]
  apply offset_orbitV

def roundedV (g : d ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (a : u.Γ) : u.Γ :=
  B.iso.symm ((projectV e).symm (GridV.inc g (snapV g (projectV e (B.iso a)))))

lemma rounded_eqV (g : d ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (f : M → u.Γ) (w : TapeBits) :
    projectV e (shiftCenterV B l (roundedV B g e ∘ f) w) =
    projectV e (centerV B l w) + GridV.inc g (snapV g (projectV e (B.iso (f (l.mark w))))) := by
  simp [shiftCenterV, center_shiftV, roundedV, offsetPosV]

lemma rounded_distV (g : d ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (f : M → u.Γ) (w : TapeBits) :
    dist (e (shiftCenterV B l f w)) (e (shiftCenterV B l (roundedV B g e ∘ f) w)) ≤ 1 / d := by
  rw [← project_valV, ← project_valV, rounded_eqV, shiftCenterV, center_shiftV,
    offsetPosV, map_add, AddSubgroup.coe_add, AddSubgroup.coe_add, GridV.coe_inc, dist_add_left]
  exact snap_distV ..

lemma rounded_binV (g : d ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (f : M → u.Γ) (w : TapeBits) :
    binV g e (shiftCenterV B l (roundedV B g e ∘ f)) w =
      binV g e (centerV B l) w + snapV g (projectV e (B.iso (f (l.mark w)))) := by
  rw [binV, rounded_eqV, snap_addV, binV]

lemma center_depV : DependsOn (centerV B l) l.y.bits := l.y.dep.map _

lemma center_bin_depV (h : m ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) :
    DependsOn (binV h e (centerV B l)) l.y.bits :=
  (center_depV B l).map (snapV h ∘ projectV e)

variable {α : Type*} {q : M → α}

lemma balanced_bin_jointV (h : m ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (hq : Balanced (q ∘ l.mark)) :
    Balanced (fun w => (binV h e (centerV B l) w, q (l.mark w))) :=
  (((center_orbitV B l).mono h).bin_balanced e).prod hq (center_bin_depV ..)
    (l.mark.dep.map q) (Finset.disjoint_coe.mpr l.disj)

lemma balanced_shift_jointV (h : m ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (hq : Balanced (q ∘ l.mark))
    (f : M → u.Γ) :
    Balanced (fun w => (binV h e (shiftCenterV B l f) w, q (l.mark w))) := by
  simpa only [binV, shiftCenterV, l.mark_inv_shift]
    using (balanced_bin_jointV B l h e hq).gate ((l.shift f)⁻¹)

lemma rounded_joint_iffV (g : d ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim)
    (q : M → α) (a : α → u.Γ) (x y : TapeBits) :
    let p := binV g e (centerV B l)
    let r := binV g e (shiftCenterV B l (roundedV B g e ∘ (a ∘ q)))
    ((p x, q (l.mark x)) = (p y, q (l.mark y))) ↔ ((r x, q (l.mark x)) = (r y, q (l.mark y))) := by
  simp only [Prod.mk.injEq, rounded_binV, Function.comp_apply]
  by_cases h : q (l.mark x) = q (l.mark y) <;> simp [h]

end OAI.NumberTheory.RFS.Photon
end
end

-- GridLoss
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
ShaAV.SF.Arch.Image, ImageMatch, ImageTor, Flow, DescentData, Foil, FoilMove.
Licensed under https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV
namespace OAI.NumberTheory.RFS.Arch

def grainV (u : ParamV) (ρ : ℝ) :=
  (√u.h)⁻¹ * (100 * (2 * u.h) * √√ρ)

def fractureV (u : ParamV) (k : ℕ) (C R : ℝ) :=
  √(8 * grainV u (18 * (u.dim:ℝ) * u.R * (C*R + 3/k)))

def torStepV (u : ParamV) := 1 / u.L^2

def fundV (u : ParamV) (s : ℝ) := s * u.L ^ 4

variable (u : ParamV)

def mistV := 1 / u.L ^ (1/4 : ℝ)
def tolV := 1 / u.P ^ (20 * A)
def bevelV := (2*C0) / rowsV u

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
lemma fund_posV {s : ℝ} (hs : 0 < s) : 0 < fundV u s := mul_pos hs (pow_pos u.L_pos _)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
lemma bevel_posV : 0 < bevelV u := by
  have h : (0:ℝ) < rowsV u := by exact_mod_cast NeZero.pos (rowsV u)
  exact div_pos (mul_pos (by norm_num) (by unfold C0; norm_num)) h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
lemma blur_posV : 0 < blurV u := by
  have hp := u.P_pos
  unfold blurV
  positivity

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
lemma tol_posV : 0 < tolV u := by
  have hp := u.P_pos
  unfold tolV
  positivity

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
lemma seedScale_posV {s : ℝ} (hs : 0 < s) : 0 < seedScaleV u s := by
  unfold seedScaleV
  exact div_pos hs (pow_pos u.L_pos _)

end OAI.NumberTheory.RFS.Arch
end
end

-- Image
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Image.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS.Arch

open OAI.NumberTheory.RankCircuits NSA Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV ProbabilityTheory Photon

variable {u : ParamV} {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {n : ℕ} {w : ℝ} (c : Canvas t n w)
    {ι : Type} [Fintype ι] {b : Blocks t.Cut ι}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma grid_logV (d : ℕ) [NeZero d] :
    Real.log (Nat.card (u.Grid d)) = 2 * (u.dim:ℝ) * Real.log d := by
  simp [Nat.card_eq_fintype_card,GridV.card,Real.log_pow]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma grid_log_RV (u : ParamV) :
    Real.log (Nat.card (u.Grid u.R)) = 2 * u.rbase.h := by
  rw [grid_logV, u.rbase_h, u.h_eq, mul_assoc]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma grid_log_divV (u : ParamV) :
    Real.log (Nat.card (u.Grid u.R)) / u.rbase.h = 2 := by
  rw [grid_log_RV,div_eq_iff u.rbase.h_pos.ne']

variable {r : ι → TapeBits → u.Grid u.R}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma law_mixV [Nonempty ι] (hb : m.Splits b) (hr : ∀ i, Balanced (r i)) :
    displ 0 (b.mix (fun i => m.f u.rbase (r i))) = gaussianReal 0 2 := by
  rw [hb.law_mix_f u.rbase hr, t.B8, grid_log_divV]; norm_num

include hm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma dist_mixV [Nonempty ι] (hb : m.Splits b) {s : ι → TapeBits → u.Grid u.R}
    (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    {ρ : ℝ} (h : ∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ) :
    dist (b.mix (fun i => m.f u.rbase (r i))) (b.mix (fun i => m.f u.rbase (s i))) ≤ grainV u ρ := by
  simpa only [t.B8, grid_log_RV, Real.sqrt_one, mul_one, grainV, Param.ratio, u.rbase_h] using
    hb.dist_mix_f_le u.rbase hm.tensor hr hs h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma splitsV (T : Tiles t.Reg ι)
    (hg : ∀ g i, Commute (t.act (Op.gate g)) (T.e i))
    (hs : ∀ {U}, t.Cheap U → t.Sp U → ∀ i, (T.e i).Stable U) :
    m.Splits T.blocks where
  fixed g i := by
    rw [hm.action,t.motion_apply,T.block]
    exact (Hom.Stable.range (hg g i)).map_eq (t.act_gate_bijective _).1
  fits_eval z r := (T.split _).mpr (hs (hm.cheap_eval z r) (hm.Ef z r))

namespace Canvas

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma prism_splitsV : m.Splits c.prism.blocks :=
  splitsV hm _ c.gate_commute_prism (fun h => c.stable_prism h)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma mesh_splitsV (p : Arr (D.S) (fixed ι)) : m.Splits (c.mesh p).blocks :=
  splitsV hm _ (c.gate_commute_mesh p) (fun h => c.stable_mesh p h)

variable {x : TapeBits → u.Grid u.D} (hx : OrbitV (bins_dvdV u) x)

def pixelV (m : Meter (F t.Cut)) (x : TapeBits → u.Grid u.D) (v : D.View) :=
  m.f u.rbase (binV (bins_dvdV u) (D.lens v) x)

def imageV (m : Meter (F t.Cut)) (x : TapeBits → u.Grid u.D) :=
  c.prism.blocks.mix (pixelV m x)

include hx

omit hm [t.Valid] in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma ch_pixelV {I} (h : DependsOn x I) (v) : m.Ch I (pixelV m x v) :=
  m.ch_f u.rbase (hx.bin_balanced _) (h.map (snapV (bins_dvdV u) ∘ projectV (D.lens v)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma cheap_pixelV (v r) : t.Cheap (cut (pixelV m x v) r) :=
  hm.qns (ch_pixelV hx (dependsOn_univ x) v) r

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma inv_pixelV (v r) : t.Sp (cut (pixelV m x v) r) :=
  hm.qKj (ch_pixelV hx (dependsOn_univ x) v) r

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma law_imageV : displ 0 (c.imageV m x) = gaussianReal 0 2 :=
  law_mixV (c.prism_splitsV hm) (fun v => hx.bin_balanced (D.lens v))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma size_imageV : size (c.imageV m x) ^ 2 = 2 := by
  have h := (c.prism_splitsV hm).size_mix_f_sq u.rbase (fun v => hx.bin_balanced (D.lens v))
  rw [grid_log_divV,t.B8,one_mul] at h
  exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma act_imageV (g : Gate) :
    m.act g (c.imageV m x) = c.imageV m (fun w => x (g⁻¹ w)) := by
  rw [imageV,imageV,(c.prism_splitsV hm).act_mix]
  exact congrArg _ (funext fun _ => m.act_f_eq u.rbase (hx.bin_balanced _) g)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma gate_imageV {I} (d : DependsOn x I) {g : Gate} (hg : g.On Iᶜ) (r) :
    t.Stable (Op.gate g) (cut (c.imageV m x) r) := by
  refine hm.zDk ?_ r
  rw [imageV,(c.prism_splitsV hm).act_mix]
  exact congrArg _ (funext fun v => (ch_pixelV hx d v).fixed hg disjoint_compl_left)

omit hx hm in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma stable_imageV {a : OAI.NumberTheory.RFS.Stage.Obj.Hom t.Reg t.Reg} (h : ∀ v, Commute a (c.prism.e v)) {r}
    (s : ∀ v, a.Stable (cut (pixelV m x v) r)) :
    a.Stable (cut (c.imageV m x) r) := by
  rw [imageV, Blocks.cut_mix]
  exact Hom.Stable.iSup fun v => (Hom.Stable.range (h v)).inf (s v)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma pure_imageV {f : D.script.R} (hf : f.Good D.n) (hp : f.Pure) (hz : f.cost D.n ≤ 0) (r) :
    t.Stable f (cut (c.imageV m x) r) :=
  c.stable_imageV (c.act_commute_prism hf hp hz) (fun v => inv_pixelV hm hx v r hf hp)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma back_imageV (p r) : (c.back p).Stable (cut (c.imageV m x) r) :=
  c.stable_imageV (fun v => (c.commute_prism (c.retreat_rate p) v).symm)
    (fun v => c.stable_bracket (cheap_pixelV hm hx v r) (inv_pixelV hm hx v r) _)

end Canvas
end OAI.NumberTheory.RFS.Arch
end
end
