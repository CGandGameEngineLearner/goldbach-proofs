import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part025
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

def binVBc (h : m ∣ D) (e : Xtor dim ≃+ Xtor dim) (x : TapeBits → GridV dim D) (w : TapeBits) : GridV dim m :=
  snapVBc h (projectVBc e (x w))

variable {h : m ∣ D} {g : d ∣ D} {x y : TapeBits → GridV dim D}

lemma OrbitVBc.snap_balanced (hx : OrbitVBc h x) : Balanced (fun w => snapVBc h (x w)) := by
  apply balanced_of_prob_constant (hx.loc.map (snapVBc h))
  intro a b
  obtain ⟨g,hg⟩ := hx.move (a-b)
  refine prob_gate_congr g fun w => ?_
  rw [hg, snap_addVBc, ← eq_sub_iff_add_eq, sub_sub_cancel]

lemma OrbitVBc.bin_balanced (hx : OrbitVBc h x) (e : Xtor dim ≃+ Xtor dim) : Balanced (binVBc h e x) :=
  (hx.projected e).snap_balanced

lemma bin_finerVBc (h : m ∣ d) (g : d ∣ D) (e : Xtor dim ≃+ Xtor dim) (x : TapeBits → GridV dim D)
    (u v : TapeBits) (he : binVBc g e x u = binVBc g e x v) :
    binVBc (h.trans g) e x u = binVBc (h.trans g) e x v := by
  simpa only [binVBc, snap_snapVBc] using congrArg (snapVBc h) he

lemma OrbitVBc.prob_ne_bin (hx : OrbitVBc g x) (h : m ∣ d) (e : Xtor dim ≃+ Xtor dim)
    {r : ℝ} (hxy : ∀ w, dist (e (x w)) (e (y w)) ≤ r) :
    prob (fun w => binVBc (h.trans g) e x w ≠ binVBc (h.trans g) e y w) ≤
      18 * dim * m * (r + 3/d) := by
  classical
  have hr : 0 ≤ r := dist_nonneg.trans (hxy default)
  let p : GridV dim d → Prop := fun i => i ∈ edgeVBc h (r + 2/d)
  refine le_trans (b := prob fun w => p (binVBc g e x w)) (prob_mono fun w hne => ?_) ?_
  · exact of_not_not fun hw => hne (agree_via_snapVBc h g _ _ r hw (hxy w))
  rw [(hx.bin_balanced e).prob_eq_frac p, frac_card, div_le_iff₀ (by positivity)]
  have hc := edge_cardVBc (dim := dim) h (r + 2/d) (by positivity)
  rw [show Finset.univ.filter p = edgeVBc h (r + 2/d) by ext; simp [p]]
  rw [Nat.card_eq_fintype_card] at hc
  exact hc.trans_eq (by ring)

variable {n : ℕ}

omit [NeZero d] in
lemma PatternVBc.bin_gate {f : n ∣ D} (p : PatternVBc dim f g) (e : Xtor dim ≃+ Xtor dim)
    (t : GridV dim D) (q : GridV dim n) (w : TapeBits) :
    binVBc h e (p.pos t) ((p.gate q)⁻¹ w) = binVBc h e (p.pos (GridV.inc f q + t)) w := by
  rw [binVBc, binVBc, p.gate_pos]

lemma PatternVBc.prob_ne_bin {f : n ∣ D} (p : PatternVBc dim f g) (h : m ∣ d) (e : Xtor dim ≃+ Xtor dim)
    {C R : ℝ} (hb : ∀ w, |(p.b w : ℝ)| ≤ C)
    {z z' : GridV dim D} (hz : dist (e z) (e z') ≤ R) :
    prob (fun w => binVBc (h.trans g) e (p.pos z) w ≠ binVBc (h.trans g) e (p.pos z') w) ≤
      18 * dim * m * (C*R + 3/d) :=
  (p.orbit z).prob_ne_bin h e fun w =>
    (p.pos_dist e z z' w).trans (mul_le_mul (hb w) hz dist_nonneg
      ((abs_nonneg _).trans (hb w)))

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : ArenaV u K) {M : Type} (l : LayoutVBc u M)

def shiftCenterVBc (f : M → u.ΓBc) (w : TapeBits) : u.GridBc u.D :=
  centerVBc B l ((l.shift f)⁻¹ w)

lemma shiftCenter_orbitVBc (f : M → u.ΓBc) :
    OrbitVBc (dvd_refl u.D) (shiftCenterVBc B l f) := by
  rw [show shiftCenterVBc B l f = _ from funext (center_shiftVBc B l f)]
  apply offset_orbitVBc

def roundedVBc (g : d ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (a : u.ΓBc) : u.ΓBc :=
  B.iso.symm ((projectVBc e).symm (GridV.inc g (snapVBc g (projectVBc e (B.iso a)))))

lemma rounded_eqVBc (g : d ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (f : M → u.ΓBc) (w : TapeBits) :
    projectVBc e (shiftCenterVBc B l (roundedVBc B g e ∘ f) w) =
    projectVBc e (centerVBc B l w) + GridV.inc g (snapVBc g (projectVBc e (B.iso (f (l.mark w))))) := by
  simp [shiftCenterVBc, center_shiftVBc, roundedVBc, offsetPosVBc]

lemma rounded_distVBc (g : d ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (f : M → u.ΓBc) (w : TapeBits) :
    dist (e (shiftCenterVBc B l f w)) (e (shiftCenterVBc B l (roundedVBc B g e ∘ f) w)) ≤ 1 / d := by
  rw [← project_valVBc, ← project_valVBc, rounded_eqVBc, shiftCenterVBc, center_shiftVBc,
    offsetPosVBc, map_add, AddSubgroup.coe_add, AddSubgroup.coe_add, GridV.coe_incBc, dist_add_left]
  exact snap_distVBc ..

lemma rounded_binVBc (g : d ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (f : M → u.ΓBc) (w : TapeBits) :
    binVBc g e (shiftCenterVBc B l (roundedVBc B g e ∘ f)) w =
      binVBc g e (centerVBc B l) w + snapVBc g (projectVBc e (B.iso (f (l.mark w)))) := by
  rw [binVBc, rounded_eqVBc, snap_addVBc, binVBc]

lemma center_depVBc : DependsOn (centerVBc B l) l.y.bits := l.y.dep.map _

lemma center_bin_depVBc (h : m ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) :
    DependsOn (binVBc h e (centerVBc B l)) l.y.bits :=
  (center_depVBc B l).map (snapVBc h ∘ projectVBc e)

variable {α : Type*} {q : M → α}

lemma balanced_bin_jointVBc (h : m ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (hq : Balanced (q ∘ l.mark)) :
    Balanced (fun w => (binVBc h e (centerVBc B l) w, q (l.mark w))) :=
  (((center_orbitVBc B l).mono h).bin_balanced e).prod hq (center_bin_depVBc ..)
    (l.mark.dep.map q) (Finset.disjoint_coe.mpr l.disj)

lemma balanced_shift_jointVBc (h : m ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim) (hq : Balanced (q ∘ l.mark))
    (f : M → u.ΓBc) :
    Balanced (fun w => (binVBc h e (shiftCenterVBc B l f) w, q (l.mark w))) := by
  simpa only [binVBc, shiftCenterVBc, l.mark_inv_shift]
    using (balanced_bin_jointVBc B l h e hq).gate ((l.shift f)⁻¹)

lemma rounded_joint_iffVBc (g : d ∣ u.D) (e : Xtor u.dim ≃+ Xtor u.dim)
    (q : M → α) (a : α → u.ΓBc) (x y : TapeBits) :
    let p := binVBc g e (centerVBc B l)
    let r := binVBc g e (shiftCenterVBc B l (roundedVBc B g e ∘ (a ∘ q)))
    ((p x, q (l.mark x)) = (p y, q (l.mark y))) ↔ ((r x, q (l.mark x)) = (r y, q (l.mark y))) := by
  simp only [Prod.mk.injEq, rounded_binVBc, Function.comp_apply]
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

def grainVBc (u : ParamV) (ρ : ℝ) :=
  (√u.h)⁻¹ * (100 * (2 * u.h) * √√ρ)

def fractureVBc (u : ParamV) (k : ℕ) (C R : ℝ) :=
  √(8 * grainVBc u (18 * (u.dim:ℝ) * u.RBc * (C*R + 3/k)))

def torStepVBc (u : ParamV) := 1 / u.L^2

def fundVBc (u : ParamV) (s : ℝ) := s * u.L ^ 4

variable (u : ParamV)

def mistVBc := 1 / u.L ^ (1/4 : ℝ)
def tolVBc := 1 / u.P ^ (20 * A)
def bevelVBc := (2*C0Bc) / rowsVBc u

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
lemma fund_posVBc {s : ℝ} (hs : 0 < s) : 0 < fundVBc u s := mul_pos hs (pow_pos u.L_posBc _)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
lemma bevel_posVBc : 0 < bevelVBc u := by
  have h : (0:ℝ) < rowsVBc u := by exact_mod_cast NeZero.pos (rowsVBc u)
  exact div_pos (mul_pos (by norm_num) (by unfold C0Bc; norm_num)) h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
lemma blur_posVBc : 0 < blurVBc u := by
  have hp := u.P_posBc
  unfold blurVBc
  positivity

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
lemma tol_posVBc : 0 < tolVBc u := by
  have hp := u.P_posBc
  unfold tolVBc
  positivity

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
lemma seedScale_posVBc {s : ℝ} (hs : 0 < s) : 0 < seedScaleVBc u s := by
  unfold seedScaleVBc
  exact div_pos hs (pow_pos u.L_posBc _)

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

variable {u : ParamV} {D : ActDataVBc u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {n : ℕ} {w : ℝ} (c : Canvas t n w)
    {ι : Type} [Fintype ι] {b : Blocks t.Cut ι}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma grid_logVBc (d : ℕ) [NeZero d] :
    Real.log (Nat.card (u.GridBc d)) = 2 * (u.dim:ℝ) * Real.log d := by
  simp [Nat.card_eq_fintype_card,GridV.cardBc,Real.log_pow]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma grid_log_RVBc (u : ParamV) :
    Real.log (Nat.card (u.GridBc u.RBc)) = 2 * u.rbaseBc.h := by
  rw [grid_logVBc, u.rbase_hBc, u.h_eqBc, mul_assoc]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma grid_log_divVBc (u : ParamV) :
    Real.log (Nat.card (u.GridBc u.RBc)) / u.rbaseBc.h = 2 := by
  rw [grid_log_RVBc,div_eq_iff u.rbaseBc.h_pos.ne']

variable {r : ι → TapeBits → u.GridBc u.RBc}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma law_mixVBc [Nonempty ι] (hb : m.Splits b) (hr : ∀ i, Balanced (r i)) :
    displ 0 (b.mix (fun i => m.f u.rbaseBc (r i))) = gaussianReal 0 2 := by
  rw [hb.law_mix_f u.rbaseBc hr, t.B8, grid_log_divVBc]; norm_num

include hm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma dist_mixVBc [Nonempty ι] (hb : m.Splits b) {s : ι → TapeBits → u.GridBc u.RBc}
    (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    {ρ : ℝ} (h : ∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ) :
    dist (b.mix (fun i => m.f u.rbaseBc (r i))) (b.mix (fun i => m.f u.rbaseBc (s i))) ≤ grainVBc u ρ := by
  simpa only [t.B8, grid_log_RVBc, Real.sqrt_one, mul_one, grainVBc, Param.ratio, u.rbase_hBc] using
    hb.dist_mix_f_le u.rbaseBc hm.tensor hr hs h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma splitsVBc (T : Tiles t.Reg ι)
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
lemma prism_splitsVBc : m.Splits c.prism.blocks :=
  splitsVBc hm _ c.gate_commute_prism (fun h => c.stable_prism h)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma mesh_splitsVBc (p : Arr (D.S) (fixed ι)) : m.Splits (c.mesh p).blocks :=
  splitsVBc hm _ (c.gate_commute_mesh p) (fun h => c.stable_mesh p h)

variable {x : TapeBits → u.GridBc u.D} (hx : OrbitVBc (bins_dvdVBc u) x)

def pixelVBc (m : Meter (F t.Cut)) (x : TapeBits → u.GridBc u.D) (v : D.View) :=
  m.f u.rbaseBc (binVBc (bins_dvdVBc u) (D.lens v) x)

def imageVBc (m : Meter (F t.Cut)) (x : TapeBits → u.GridBc u.D) :=
  c.prism.blocks.mix (pixelVBc m x)

include hx

omit hm [t.Valid] in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma ch_pixelVBc {I} (h : DependsOn x I) (v) : m.Ch I (pixelVBc m x v) :=
  m.ch_f u.rbaseBc (hx.bin_balanced _) (h.map (snapVBc (bins_dvdVBc u) ∘ projectVBc (D.lens v)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma cheap_pixelVBc (v r) : t.Cheap (cut (pixelVBc m x v) r) :=
  hm.qns (ch_pixelVBc hx (dependsOn_univ x) v) r

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma inv_pixelVBc (v r) : t.Sp (cut (pixelVBc m x v) r) :=
  hm.qKj (ch_pixelVBc hx (dependsOn_univ x) v) r

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma law_imageVBc : displ 0 (c.imageVBc m x) = gaussianReal 0 2 :=
  law_mixVBc (c.prism_splitsVBc hm) (fun v => hx.bin_balanced (D.lens v))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma size_imageVBc : size (c.imageVBc m x) ^ 2 = 2 := by
  have h := (c.prism_splitsVBc hm).size_mix_f_sq u.rbaseBc (fun v => hx.bin_balanced (D.lens v))
  rw [grid_log_divVBc,t.B8,one_mul] at h
  exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma act_imageVBc (g : Gate) :
    m.act g (c.imageVBc m x) = c.imageVBc m (fun w => x (g⁻¹ w)) := by
  rw [imageVBc,imageVBc,(c.prism_splitsVBc hm).act_mix]
  exact congrArg _ (funext fun _ => m.act_f_eq u.rbaseBc (hx.bin_balanced _) g)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma gate_imageVBc {I} (d : DependsOn x I) {g : Gate} (hg : g.On Iᶜ) (r) :
    t.Stable (Op.gate g) (cut (c.imageVBc m x) r) := by
  refine hm.zDk ?_ r
  rw [imageVBc,(c.prism_splitsVBc hm).act_mix]
  exact congrArg _ (funext fun v => (ch_pixelVBc hx d v).fixed hg disjoint_compl_left)

omit hx hm in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma stable_imageVBc {a : OAI.NumberTheory.RFS.Stage.Obj.Hom t.Reg t.Reg} (h : ∀ v, Commute a (c.prism.e v)) {r}
    (s : ∀ v, a.Stable (cut (pixelVBc m x v) r)) :
    a.Stable (cut (c.imageVBc m x) r) := by
  rw [imageVBc, Blocks.cut_mix]
  exact Hom.Stable.iSup fun v => (Hom.Stable.range (h v)).inf (s v)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma pure_imageVBc {f : D.script.R} (hf : f.Good D.n) (hp : f.Pure) (hz : f.cost D.n ≤ 0) (r) :
    t.Stable f (cut (c.imageVBc m x) r) :=
  c.stable_imageVBc (c.act_commute_prism hf hp hz) (fun v => inv_pixelVBc hm hx v r hf hp)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma back_imageVBc (p r) : (c.back p).Stable (cut (c.imageVBc m x) r) :=
  c.stable_imageVBc (fun v => (c.commute_prism (c.retreat_rate p) v).symm)
    (fun v => c.stable_bracket (cheap_pixelVBc hm hx v r) (inv_pixelVBc hm hx v r) _)

end Canvas
end OAI.NumberTheory.RFS.Arch
end
end
