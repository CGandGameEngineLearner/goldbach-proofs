import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxGridAllowance

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: carry the bound on mixed distances through the original estimates.
-/

/- InnerDegree -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

open Finset NumberField Descent Places Charts Weighted
variable {σ τ : F.K →+* ℂ} {U : Finset (F.K →+* ℂ)} {c c' : Comparison}
    {x y : ℂ} {g : Motion} {H T r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem orbit_norm {A : ℝ} (hr : ‖readout r σ x - readout r σ y‖ ≤ A)
    (hi : ‖readout r (pre F.stable σ) x - readout r (pre F.stable σ) y‖ ≤ A)
    (ht : τ ∈ orbit F.stable σ) : ‖readout r τ x - readout r τ y‖ ≤ A := by
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact hr
  · rw [readout_post,readout_post,← map_sub,Complex.norm_conj]
    exact hr
  · exact hi
  rw [readout_post,readout_post,← map_sub,Complex.norm_conj]
  exact hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def unitRadius (P : Finset ℂ) (F : StableField) (θ : ℝ) :=
  radius F (exp (3*θ)) (L P.card)

structure PairModel (F : StableField) (U : Finset (F.K →+* ℂ))
    (a : FieldAxes K β) (φ : K →+* ℂ) (r : ℝ)
    (z : ℂ → U → Coord (β ⊕ β)) (t : Motion → U → K) : Prop where
  norm : ∀ w : K, ‖φ w‖ = ‖w‖
  number : ∀ i : U, Fintype.card (β ⊕ β) ≤ (orbit F.stable i.val).card
  fst : ∀ (x) (i : U), φ (a.double (z x i)).1 = readout r i.val x
  snd : ∀ (x) (i : U), φ (a.double (z x i)).2 = readout r (pre F.stable i.val) x
  slope : ∀ (g) (i : U), φ (t g i) = multiplier i.val g

namespace PairModel

variable {a : FieldAxes K β} {φ : K →+* ℂ} {t : Motion → U → K}
    {z : ℂ → U → Coord (β ⊕ β)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem grid (m : PairModel F U a φ (unitRadius P F θ) z t)
    (ctx : BiConditions P F θ) (h : Calibrated n θ q C) (s : Selection F n U) :
    CellGrid P q (level q 450) z := by
  unfold unitRadius at m
  apply orbit_grid ctx h s z m.number
  · intro x hx i
    apply (a.double_lo _).trans
    rw [Prod.norm_def,max_le_iff]
    constructor
    · rw [← m.norm,m.fst]
      exact readout_le ctx.room hx _
    rw [← m.norm,m.snd]
    exact readout_le ctx.room hx _
  intro x y i σ hσ
  refine orbit_norm (σ:=i.val) ?_ ?_ hσ
  · rw [← show φ (a.double (z x i)).1 = _ from m.fst x i,
      ← m.fst y i,← map_sub,m.norm]
    have he := (norm_fst_le _).trans (a.double_up (z x i - z y i))
    rw [map_sub] at he
    exact he
  rw [← show φ (a.double (z x i)).2 = _ from m.snd x i,← m.snd y i,← map_sub,m.norm]
  have he := (norm_snd_le _).trans (a.double_up (z x i - z y i))
  rw [map_sub] at he
  exact he

end PairModel

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

open Finset NumberField Descent Places Charts Weighted
variable {σ τ : F.K →+* ℂ} {U : Finset (F.K →+* ℂ)} {c c' : Comparison}
    {x y : ℂ} {g : Motion} {H T r : ℝ}

namespace PairModel

variable {a : FieldAxes K β} {φ : K →+* ℂ} {t : Motion → U → K}
    {z : ℂ → U → Coord (β ⊕ β)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem applies (m : PairModel F U a φ r z t) (ctx : BiConditions P F θ)
    (hc : c ∈ all P) (hc' : c' ∈ all P) (he : ofPair c = ofPair c') (i : U) :
    a.double (z (Sample.target c) i - z (Sample.target c') i) =
      (t (ofPair c) i * (a.double (z (Sample.source c) i - z (Sample.source c') i)).1,
      (t (ofPair c) i)⁻¹ * (a.double (z (Sample.source c) i - z (Sample.source c') i)).2) := by
  rw [map_sub,map_sub]
  apply Prod.ext
  · apply φ.injective
    simp only [Prod.fst_sub,map_sub,map_mul,m.slope,m.fst]
    exact readout_match ctx hc hc' he r _
  apply φ.injective
  simp only [Prod.snd_sub,map_sub,map_mul,map_inv₀,m.slope,m.snd]
  have hh := readout_match ctx hc hc' he r (pre F.stable i.val)
  rw [pre_multiplier F.stable i.val (angle ctx hc).unit] at hh
  exact hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem chart (m : PairModel F U a φ r z t) (ctx : BiConditions P F θ)
    (h : Calibrated n θ q C) (hs : R ⊆ all P)
    (hn : ∀ c ∈ R, ¬Close F (exp (3*θ)) (exp (10*θ)) P c.1) :
    ExactChart R a.grid h.widths z t := by
  have hh (c) (hc : c ∈ R) (i : U) : Moderate q (t (ofPair c) i) := by
    have hm := moderate ctx h (hs hc) (hn _ hc) i.val
    rw [← m.slope] at hm
    simpa only [Moderate,m.norm] using hm
  refine ⟨fun x hx i => moderate_grid a h.toLarge (hh x hx i),?_⟩
  intro x hx y hy he i
  exact a.grid_exact (moderate_ne (hh x hx i)) (m.applies ctx (hs hx) (hs hy) he i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exclude [Nonempty β] (m : PairModel F U a φ (unitRadius P F θ) z t)
    (ctx : BiConditions P F θ) (h : Calibrated n θ q C) (hs : SparseCount C)
    (hc : 0 < C) (hg : GapAt K q) (s : Selection F n U)
    (hR : Batch P q R) (hn : ∀ c ∈ R, ¬Close F (exp (3*θ)) (exp (10*θ)) P c.1) :
    False :=
  (m.grid ctx h s).exclude h.toLarge ctx hs hc hg hR (m.chart ctx h hR.all_mem hn)

end PairModel

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

open Finset NumberField Descent Places Charts Weighted
variable {σ τ : F.K →+* ℂ} {U : Finset (F.K →+* ℂ)} {c c' : Comparison}
    {x y : ℂ} {g : Motion} {H T r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem free_pre (h : Nonreal F) (σ : F.K →+* ℂ) : pre F.stable σ ≠ σ := by
  intro he
  apply h
  apply AlgEquiv.ext
  intro x
  exact σ.injective (DFunLike.congr_fun he x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem orbit_pair (h : Nonreal F) (σ : F.K →+* ℂ) : 2 ≤ (orbit F.stable σ).card := by
  have hs : ({pre F.stable σ,σ} : Finset (F.K →+* ℂ)) ⊆ orbit F.stable σ := by
    intro τ hτ
    simp only [Finset.mem_insert,Finset.mem_singleton] at hτ
    rcases hτ with rfl|rfl <;> simp [orbit]
  have hh := Finset.card_le_card hs
  simpa [free_pre h σ] using hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem orbit_four (h : Nonreal F) (hr : post σ ≠ σ) (hc : pre F.stable σ ≠ post σ) :
    4 ≤ (orbit F.stable σ).card := by
  have h₁ := free_pre h σ
  have h₂ : post (pre F.stable σ) ≠ pre F.stable σ := by
    intro he
    apply hr
    rw [← pre_post F.stable σ] at he
    simpa only [pre_pre F.stable] using congrArg (pre F.stable) he
  have h₃ : post (pre F.stable σ) ≠ σ := by
    intro he
    exact hc (by simpa only [post_post] using congrArg post he)
  have h₄ : post (pre F.stable σ) ≠ post σ := by
    intro he
    apply h₁
    simpa only [post_post] using congrArg post he
  simp [orbit,Ne.symm hr,Ne.symm h₁,Ne.symm h₂,Ne.symm hc,Ne.symm h₃,Ne.symm h₄]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem real_model (h : Nonreal F) (hr : ∀ σ ∈ U, post σ = σ) (r : ℝ) :
    ∃ z t, PairModel F U axisR Complex.ofRealHom r z t := by
  let z (x : ℂ) (i : U) := axisR.double.symm
    ((readout r i.val x).re,(readout r (pre F.stable i.val) x).re)
  refine ⟨z,fun g i => (multiplier i.val g).re,fun w => Complex.norm_real w,?_,?_,?_,?_⟩
  · intro i
    simpa only [Fintype.card_sum,Fintype.card_unit] using orbit_pair h i.val
  · intro x i
    rw [show z x i = _ from rfl,LinearEquiv.apply_symm_apply]
    exact readout_real (hr _ i.property) _ _
  · intro x i
    rw [show z x i = _ from rfl,LinearEquiv.apply_symm_apply]
    exact readout_real (by rw [← pre_post F.stable i.val,hr _ i.property]) _ _
  intro g i
  exact Complex.conj_eq_iff_re.mp
    (Complex.conj_eq_iff_im.mpr (real_multiplier (hr _ i.property) g))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem complex_model (h : Nonreal F)
    (hr : ∀ σ ∈ U, post σ ≠ σ ∧ pre F.stable σ ≠ post σ) (r : ℝ) :
    ∃ z t, PairModel F U axisC (RingHom.id ℂ) r z t := by
  refine ⟨fun x i => axisC.double.symm
    (readout r i.val x,readout r (pre F.stable i.val) x),
    fun g i => multiplier i.val g, fun _ => rfl,?_,?_,?_ ,fun _ _ => rfl⟩
  · intro i
    simpa only [Fintype.card_sum,Fintype.card_bool] using
      orbit_four h (hr _ i.property).1 (hr _ i.property).2
  · intro x i; rw [LinearEquiv.apply_symm_apply]; rfl
  intro x i; rw [LinearEquiv.apply_symm_apply]; rfl

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

open Finset NumberField Descent Places Charts Weighted
variable {σ τ : F.K →+* ℂ} {U : Finset (F.K →+* ℂ)} {c c' : Comparison}
    {x y : ℂ} {g : Motion} {H T r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def compactRow (U : Finset (F.K →+* ℂ)) (r : ℝ) (x : ℂ) (i : U) :=
  axisC.map.symm (readout r i.val x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem compact_grid (ctx : BiConditions P F θ) (h : Calibrated n θ q C)
    (s : Selection F n U) (hu : ∀ σ ∈ U, pre F.stable σ = post σ) :
    CellGrid P q (level q 450) (compactRow U (unitRadius P F θ)) := by
  let r := unitRadius P F θ
  apply orbit_grid ctx h s
  · intro i
    rw [Fintype.card_bool]; exact orbit_pair ctx.nonreal _
  · intro x hx i
    apply (axisC.lo _).trans
    rw [compactRow,LinearEquiv.apply_symm_apply]
    exact readout_le ctx.room hx _
  intro x y i σ hσ
  have hh := axisC.up (compactRow U r x i - compactRow U r y i)
  rw [map_sub,compactRow,compactRow,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply] at hh
  refine orbit_norm (σ:=i.val) hh ?_ hσ
  rw [hu _ i.property,readout_post,readout_post,← map_sub,Complex.norm_conj]
  exact hh

open Charts.Cayley

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem real_slope {w : ℂ} {b : ℝ} (hh : |b| ≤ 1) (hs : safe q b w)
    (hw : ‖w‖ = 1) (x y : Coord Bool) (he : axisC.map y = w * axisC.map x) :
    normal (slope b w) ((Cayley.grid hh).frame (x,y)) = 0 := by
  have he' := hs.residual_eq
  rw [hw,one_pow,sub_self,abs_zero,zero_div,zero_div,norm_eq_zero] at he'
  rw [offset_formula,he]
  have heq : Cayley.low (axisC.map x) (w * axisC.map x) -
      (slope b w : ℂ) * Cayley.high b (axisC.map x) (w * axisC.map x) =
      (Cayley.low 1 w - (slope b w:ℂ)*Cayley.high b 1 w)*axisC.map x := by
    unfold Cayley.high Cayley.low; ring
  rw [heq,he',zero_mul,map_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem circle_exact (ctx : BiConditions P F θ) (h : Large n q C)
    (hu : ∀ σ ∈ U, pre F.stable σ = post σ) (hr : R ⊆ all P)
    {b : ℝ} (hh : |b| ≤ 1)
    (hs : ∀ c ∈ R, ∀ i : U, safe q b (multiplier i.val (ofPair c))) (r : ℝ) :
    ExactChart R (Cayley.grid hh) h.widths (compactRow U r)
      (fun g i => slope b (multiplier i.val g)) := by
  have hnorm (c) (hc : c ∈ R) (i : U) : ‖multiplier i.val (ofPair c)‖ = 1 :=
    compact_multiplier F.stable (hu _ i.property)
      (angle ctx (hr hc)).unit (angle ctx (hr hc)).field
  constructor
  · intro x hx i
    apply Cayley.regular hh
    apply (hs x hx i).slope_bound h
    rw [hnorm x hx i,sub_self,abs_zero]; exact (exp_pos _).le
  intro c hc c' hc' he i
  apply real_slope hh (hs _ hc i) (hnorm _ hc i)
  simp only [map_sub,compactRow,LinearEquiv.apply_symm_apply]
  exact readout_match ctx (hr hc) (hr hc') he r i.val

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

open Finset NumberField Descent Places Charts Weighted
variable {σ τ : F.K →+* ℂ} {U : Finset (F.K →+* ℂ)} {c c' : Comparison}
    {x y : ℂ} {g : Motion} {H T r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem circle_exclude (ctx : BiConditions P F θ) (h : Calibrated n θ q C)
    (hC : SparseCount C) (hc : 0 < C) (hg : GapAt ℝ q)
    (s : Selection F n U) (hu : ∀ σ ∈ U, pre F.stable σ = post σ)
    (hR : R ⊆ all P) (hm : ∀ z ∈ R, Middle P (middle q) (ofPair z))
    (hl : 6*allowance P q < R.card) : False := by
  have hd : (Fintype.card U:ℝ) ≤ level q 1 := by
    rw [Fintype.card_coe]
    exact (Nat.cast_le.mpr s.small).trans (grid_scales ctx h).1
  obtain ⟨b,hb,Y,hy,hy',hs⟩ := Cayley.select_shear h.toLarge hd
    (fun i : U => multiplier i.val) R
  have h₁ : 3*(R.card:ℝ) ≤ 4*Y.card := by exact_mod_cast hy'
  obtain ⟨W,hw,hS⟩ := trim_batch h.toLarge hC ctx (hy.trans hR)
    (fun c hc => hm c (hy hc)) (by linarith [allowance_pos ctx q])
  apply (compact_grid ctx h s hu).exclude h.toLarge ctx hC hc hg hS
  exact circle_exact ctx h.toLarge hu hS.all_mem hb (fun c h => hs c (hw h)) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem select_orbits (hd : 16*Places.count n ≤ F.degree) :
    ∃ U, Selection F n U ∧
      ((∀ σ ∈ U, post σ = σ) ∨ (∀ σ ∈ U, pre F.stable σ = post σ) ∨
        (∀ σ ∈ U, post σ ≠ σ ∧ pre F.stable σ ≠ post σ)) := by
  let color : (F.K →+* ℂ) → Fin 4 := fun σ =>
    if post σ = σ then 0 else if pre F.stable σ = post σ then 1 else 2
  have hn : 16*Places.count n ≤ (Finset.univ : Finset (F.K →+* ℂ)).card := by
    rw [Finset.card_univ,Embeddings.card]; exact hd
  obtain ⟨U,j,_,hU,h',hh⟩ := Places.select F.stable Finset.univ hn color
  refine ⟨U,⟨hU,h'⟩,?_⟩
  by_cases h₁ : j = 0
  · left
    intro σ hσ
    have he := (hh _ hσ).trans h₁
    unfold color at he
    split_ifs at he <;> first | assumption | contradiction
  right
  by_cases h₂ : j = 1
  · left
    intro σ hσ
    have he := (hh _ hσ).trans h₂
    unfold color at he
    split_ifs at he <;> first | assumption | contradiction
  right
  intro σ hσ
  have he := hh _ hσ
  unfold color at he
  split_ifs at he <;> first | exact False.elim (h₁ he.symm) | exact False.elim (h₂ he.symm) |
    exact ⟨by assumption, by assumption⟩

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

open Finset NumberField Descent Places Charts Weighted
variable {σ τ : F.K →+* ℂ} {U : Finset (F.K →+* ℂ)} {c c' : Comparison}
    {x y : ℂ} {g : Motion} {H T r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem grid_degree (ctx : BiConditions P F θ) (h : Calibrated n θ q C)
    (hC : SparseCount C) (hc : 0 < C) (hg : GapAt ℝ q) (hg' : GapAt ℂ q)
    (hR : R ⊆ all P) (hm : ∀ z ∈ R, Middle P (middle q) (ofPair z))
    (hn : ∀ c ∈ R, ¬Close F (exp (3*θ)) (exp (10*θ)) P c.1)
    (hl : 6*allowance P q < R.card) :
    F.degree < 16*Places.count n := by
  by_contra! hd
  obtain ⟨U,s,hs⟩ := select_orbits hd
  obtain ⟨Y,hy,hy'⟩ := trim_batch h.toLarge hC ctx hR hm (by linarith [allowance_pos ctx q])
  rcases hs with ha|hb|ha
  · obtain ⟨_,_,m⟩ := real_model ctx.nonreal ha (unitRadius P F θ)
    exact m.exclude ctx h hC hc hg s hy' (fun _ hx => hn _ (hy hx))
  · exact circle_exclude ctx h hC hc hg s hb hR hm hl
  obtain ⟨_,_,m⟩ := complex_model ctx.nonreal ha (unitRadius P F θ)
  exact m.exclude ctx h hC hc hg' s hy' (fun _ hx => hn _ (hy hx))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem grid_size_bound (h : Calibrated n θ q C) (ht : 10^22 ≤ θ) :
    16*(Places.count n:ℝ) ≤ (θ/2)^3 := by
  have he := (Places.count_bounds h.toLarge).2.1
  rw [W,h.log,log_exp] at he
  have hq : (100*q)^2 ≤ (100*(2000000*θ))^2 :=
    pow_le_pow_left₀ (by linarith [h.ge]) (by linarith [h.upper]) _
  linarith only [he,hq,mul_le_mul_of_nonneg_right ht (sq_nonneg θ),sq_nonneg θ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem inner_degree :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, BiConditions P F t →
      (F.degree:ℝ) ≤ (t/2)^3 := by
  obtain ⟨C,hc,hC⟩ := Motion.sparse_count
  filter_upwards [calibrate (by linarith : 0 ≤ C),collect hC,eventually_ge_atTop ((10:ℝ)^22)]
    with t ha hb ht P F ctx
  obtain ⟨n,q,h,hg,hg'⟩ := ha
  obtain ⟨R,hR,hm,hn,hl⟩ := hb ctx h
  have hd := grid_degree ctx h hC (by linarith) hg hg' hR hm hn hl
  refine le_trans ?_ (grid_size_bound h ht)
  exact_mod_cast hd.le

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end
end


/- ShortList -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem upper_square (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (hd : E ⊆ pass F S₀ P) (ho : E ⊆ P.offDiag)
    (hw : 2*passingRate S₀ ≤ w₁) (hr₁ : 0 < r₁) (he : r₁ ≤ exp (Y/3)) :
    Small.PairUpper P E w₁ r₁ := by
  have hp := omega_pos S₀
  have hw' : 0 ≤ w₁ := by linarith
  have hi : exp (-Y/3) * P.card ≤ (P.card:ℝ)/r₁ := by
    rw [neg_div,exp_neg,mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) hr₁ he
  have rect (U V : Finset ℂ) (hu : U ⊆ P) (hv : V ⊆ P) :
      ((kept F S₀ (U ×ˢ V)).card:ℝ) ≤
        w₁ * (U.card*V.card + P.card * (P.card/r₁)) := by
    refine (rm.rectangle hh hy hr hu hv).upper.trans ?_
    have hs : √(U.card:ℝ)*√(V.card:ℝ) ≤ P.card := by
      apply le_trans _ (Real.mul_self_sqrt (Nat.cast_nonneg P.card)).le
      gcongr
    apply le_trans _ (mul_le_mul_of_nonneg_right hw (by positivity))
    have hh' := mul_le_mul hi hs (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hh' hp.le,
      show 0 ≤ passingRate S₀ * U.card * V.card by positivity,
      show 0 ≤ passingRate S₀ * P.card * (P.card/r₁) by positivity]
  refine ⟨hw',hr₁,ho,?_,?_⟩
  · intro U hu D hD hu'
    have hs : D ⊆ pass F S₀ U := fun _ hc =>
      mem_pass.mpr ⟨hu' hc,(mem_pass.mp (hd (hD hc))).2⟩
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    apply (rm.plain hh hy hr hu).upper.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)) (by positivity))
    have hb := mul_le_mul_of_nonneg_right hi (mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) U.card))
    linarith [show 0 ≤ passingRate S₀ * U.card^2 by positivity,
      show 0 ≤ passingRate S₀ * U.card * (P.card/r₁) by positivity]
  · intro U hu D hD hu'
    have hs : D ⊆ kept F S₀ (U ×ˢ P) ∪ kept F S₀ (P ×ˢ U) := by
      intro s hs
      obtain ⟨ht,hp⟩ := mem_pass.mp (hd (hD hs))
      rcases hu' _ hs with h | h
      · exact mem_union_left _ (mem_kept.mpr ⟨mem_product.mpr ⟨h,(mem_product.mp ht).2⟩,hp⟩)
      · exact mem_union_right _ (mem_kept.mpr ⟨mem_product.mpr ⟨(mem_product.mp ht).1,h⟩,hp⟩)
    apply (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans
    rw [Nat.cast_add]
    linarith [rect U P hu (Subset.refl _),rect P U (Subset.refl _) hu]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lift_cutoff (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (hd : E ⊆ pass F S₀ P) (ho : E ⊆ P.offDiag)
    (hz : 1 ≤ Z) (hr₁ : 0 < r₁) (he : r₁ ≤ exp (Z*Y/3)) :
    Small.PairUpper P E (2*exp 13*Z*passingRate S₀) r₁ := by
  have hy' : 0 < Y := by linarith [hy.lower rm.min]
  have hl := le_mul_of_one_le_left hy'.le hz
  refine upper_square rm hh (hy.mono hl) (above_range hr _)
    (hd.trans (kept_mono (filter_subset _ _) (Subset.refl _))) ho ?_ hr₁ he
  have hb := raise_bound (rm.interval hy hr) hl
  rw [mul_div_cancel_right₀ _ hy'.ne'] at hb
  linarith

end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem determined_card {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {U : Finset α} {f : α → β} {g : α → γ}
    (h : ∀ x ∈ U, ∀ y ∈ U, f x = f y → g x = g y)
    (hn : ((U.image f).card:ℝ) ≤ N) : ((U.image g).card:ℝ) ≤ N := by
  rw [← mul_one N]
  refine image_by g hn zero_le_one fun B hb hh => ?_
  apply Nat.cast_le_one.mpr
  refine card_le_one.mpr ?_
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact h _ (hb hx) _ (hb hy) (hh _ hx _ hy)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def points (rm : Room P F H) : Realization P F :=
  ⟨1,0,one_ne_zero,fun x hx => by simpa only [one_mul,add_zero] using rm.field hx⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def reader (rm : Room P F H) := Axis.original (points rm) false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reader_eq (rm : Room P F H) (hs : s ∈ P ×ˢ P) :
    (reader rm).delta s = pick F (vec s) := by
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  have he : ((reader rm).delta s : ℂ) = vec s := by
    simpa [reader,Axis.original,points,Spin.twist,vec,Axis.delta] using
      (reader rm).sub _ hy _ hx
  rw [← he,pick_coe]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reader_rate (rm : Room P F H) (hs : s ∈ P ×ˢ P) (p : Place F.K) :
    FinitePlace.val p ((reader rm).delta s) = rates F (vec s) p := by
  rw [reader_eq rm hs]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem order_bounds (hs : Good rm X Y Z s) (hp : log (primeSize p₀) ≤ Y) :
    -(4*H^2) ≤ (step F (vec s) p₀:ℝ) ∧ (step F (vec s) p₀:ℝ) ≤ 2*Z := by
  have hi := (ord_log_le (low rm Y s) p₀).trans hs.small
  rw [low,part_ord,if_pos hp] at hi
  have hu : (ord p₀ (principal (rm.integer s)):ℝ) ≤ 2*Z := by
    linarith [mul_le_mul_of_nonneg_left (log_prime p₀)
      (Nat.cast_nonneg (α:=ℝ) (ord p₀ (principal (rm.integer s))))]
  have he := congrArg (fun z : ℤ => (z:ℝ)) (step_int rm hs.mem hs.ne p₀)
  push_cast at he
  have hw := (whole_const F (rm.common s)).mono (rm.common_le hs.mem)
  have hn : (rm.common s:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (rm.common_pos hs.mem).ne'
  have h₀ : (0:ℝ) ≤ step F (rm.common s) p₀ := by
    exact_mod_cast step_ge (whole_in hw) hn p₀
  have hl := step_upper hw hn p₀
  rw [log_exp] at hl
  have hd := mul_le_mul_of_nonneg_right rm.dim rm.lower.le
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (ord p₀ (principal (rm.integer s)))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem integer_count {α : Type*} {U : Finset α} {f : α → ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x ∈ U, -a ≤ (f x:ℝ) ∧ (f x:ℝ) ≤ b) :
    ((U.image f).card:ℝ) ≤ a+b+1 := by
  have hs : U.image f ⊆ Icc (-⌊a⌋) ⌊b⌋ := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [mem_Icc,neg_le,Int.le_floor,Int.cast_neg,Int.le_floor]
    exact ⟨neg_le.mp (h x hx).1,(h x hx).2⟩
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by
    linarith [Int.floor_nonneg.mpr ha,Int.floor_nonneg.mpr hb])]
  push_cast
  linarith [Int.floor_le a,Int.floor_le b]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reader_count (hd : ∀ s ∈ D, Good rm X Y Z s) (hz : 0 ≤ Z)
    (hp : log (primeSize p₀) ≤ Y) :
    ((D.image (fun s => FinitePlace.val p₀ ((reader rm).delta s))).card:ℝ) ≤
      4*H^2+2*Z+1 := by
  refine determined_card ?_ (integer_count (f:=fun s => step F (vec s) p₀)
    (by positivity) (by positivity) (fun _ hs => order_bounds (hd _ hs) hp))
  intro s hs s' hs' he
  have h := hd _ hs
  have h' := hd _ hs'
  rw [reader_rate rm h.mem,reader_rate rm h'.mem]
  exact (step_iff (vec_in rm h.mem) (vec_in rm h'.mem) h.ne h'.ne).mp he

end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev clean (ctx : BiConditions P F θ) (S₀ : Finset (Place F.K)) :=
  chosen ctx.room S₀ (exp (10*θ)) (exp (100*θ)) (exp (111*θ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev listAt (rm : Room P F H) (I : Finset (Place F.K)) :=
  Erdos89.Classes.valuations (reader rm) id I

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev floorPrimes (F : StableField) (θ : ℝ) := Terminal.below F.K (exp (100*θ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem clean_off (ctx : BiConditions P F θ) (S₀ : Finset (Place F.K)) :
    clean ctx S₀ ⊆ P.offDiag := fun _ h => (chosen_iff.mp h).1.off

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem clean_pass (ctx : BiConditions P F θ) (S₀ : Finset (Place F.K)) :
    clean ctx S₀ ⊆ pass F S₀ P := filter_subset _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem read_limit :
    ∀ᶠ θ : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (ctx : BiConditions P F θ)
      (S₀ : Finset (Place F.K)) (p : Place F.K), p ∈ floorPrimes F θ →
      (((clean ctx S₀).image (fun s => FinitePlace.val p ((reader ctx.room).delta s))).card:ℝ) ≤
        exp (120*θ) := by
  have hl : ∀ᶠ θ : ℝ in atTop, 4*exp (3*θ)^2+2*exp (111*θ)+1 ≤ exp (120*θ) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hl] with θ h P F ctx S₀ p hp
  exact (reader_count (rm:=ctx.room) (fun _ hs => (chosen_iff.mp hs).1)
    (exp_pos _).le (below_iff.mp hp)).trans h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem stretch : Tendsto (fun t : ℝ => 100000000*t) atTop atTop :=
  tendsto_id.const_mul_atTop (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem few_primes (ctx : BiConditions P F θ)
    (hi : ∀ p ∈ Aₛ, (prime p:ℝ) ≤ exp a) :
    (Aₛ.card:ℝ) ≤ (exp a + 1) * θ^3 :=
  (Small.small_size (Levels.multiplicity Aₛ) (by positivity) hi (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left ctx.deg (by positivity))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pattern_upper (hb : 0 < b) (a : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      Small.patternLimit (exp (a*t)) (exp (b/5*t)) (exp (120*t)) ≤ big b t := by
  have he : ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ exp (b/5*t) →
      ((n:ℝ)+1) * exp (a*t)^n * exp (120*t)^n ≤ big b t := by
    apply uniform_nat (by positivity)
    intro f hf
    ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [he] with t ht
  simpa only [Small.patternLimit,Nat.cast_add,Nat.cast_one] using ht _ (Nat.floor_le (exp_pos _).le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dim (ctx : BiConditions P F θ) (ht : 0 ≤ θ) :
    (Module.finrank ℚ F.K:ℝ) ≤ 100*(100000000*θ)^3 :=
  ctx.deg.trans (by linarith [show 0 ≤ θ^3 by positivity])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem initial_upper (sc : Scale P (exp (3*θ)) (exp (10*θ)) (exp (100*θ)) (exp (111*θ)))
    (ctx : BiConditions P F θ) (hh : Half F (Main P F θ) S₀) :
    Small.PairUpper P (clean ctx S₀) (2*passingRate S₀) (exp (exp (100*θ)/3)) :=
  upper_square ctx.room sc.ample sc.high (half_range (swap_range _ _ _) hh)
    (clean_pass ..) (clean_off ..) le_rfl (exp_pos _) le_rfl

end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem small_list (ha : 1 ≤ a) (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}
      (ctx : BiConditions P F t) {S₀ : Finset (Place F.K)}, Half F (Main P F t) S₀ →
      ∀ Aₛ ⊆ floorPrimes F t, (∀ p ∈ Aₛ, (prime p:ℝ) ≤ exp (a*(100000000*t))) →
      ∃ D ⊆ clean ctx S₀, (((clean ctx S₀) \ D).card:ℝ) ≤ exp (-d*t)*passingRate S₀*P.card^2 ∧
        ((D.image (listAt ctx.room Aₛ)).card:ℝ) ≤ big b t := by
  obtain ⟨C,hc,hC⟩ := sparse_count
  obtain ⟨η,t₀,l,n,hex⟩ := exponents ha (show 0 < b/1000000000 by positivity)
  let d := η*1000000
  have he := hex.saving
  have hl : ∀ᶠ t : ℝ in atTop,
      (exp ((a*100000000)*t)+1)*t^3 ≤ exp ((a*100000000+1)*t) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hr : ∀ᶠ t : ℝ in atTop, 3*((n:ℝ)*a+η)*(100000000*t) ≤ exp (100*t) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hw : ∀ᶠ t : ℝ in atTop, 2*exp ((-η/2*100000000)*t) ≤ exp (-d*t) := by
    unfold d
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  refine ⟨d,by unfold d; positivity,?_⟩
  filter_upwards [hl,hr,hw,pattern_upper hb (a*100000000+1),read_limit,scale_event,
    stretch.eventually (hex.bi_orders (by norm_num : (0:ℝ) < 0.000001)),Weighted.box_region hC hc,
    eventually_ge_atTop (0:ℝ)] with t hl hr hw hpat hread hscale horder hreg ht P F ctx S₀ hh Aₛ hs hi
  have hu := initial_upper (hscale P ctx.space) ctx hh
  have hr' : exp (((n:ℝ)*a+η)*(100000000*t)) ≤ exp (exp (100*t)/3) :=
    exp_le_exp.mpr (by linarith)
  have ho := horder (hreg ctx) (points ctx.room) (dim ctx ht) hu hu.weight hr' Aₛ hi (reader ctx.room)
  rw [show 2*(b/1000000000)*(100000000*t) = b/5*t by ring] at ho
  have hA : (Aₛ.card:ℝ) ≤ exp ((a*100000000+1)*t) := by
    rw [mul_assoc a] at hl
    exact (few_primes ctx hi).trans hl
  obtain ⟨D,hD,hcost,hlist⟩ := ho.patterns
    (one_le_exp_iff.mpr (by positivity : 0 ≤ 120*t))
    (one_le_exp_iff.mpr (by have : 0 ≤ a := (by linarith); positivity)) hA
    (D:=clean ctx S₀) (fun i h => hread ctx _ i (hs h))
  rw [inter_eq_right.mpr hD] at hlist
  refine ⟨D,hD,hcost.trans ?_,hlist.trans hpat⟩
  rw [mul_assoc (-η/2)] at hw
  linarith [mul_le_mul_of_nonneg_right hw
    (show 0 ≤ passingRate S₀*P.card^2 by have := omega_pos S₀; positivity)]

end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end


/- QuietOrders -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

open Erdos89.Classes
variable {axes : Place F.K → Pair P F} {v₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem same_label {α : Type*} [DecidableEq α] (f : ℂ → α)
    (hu : Small.PairUpper P E w₁ r₁) (hb : B ⊆ P)
    (he : D ⊆ E) (hd : D ⊆ B ×ˢ B) (hh : ∀ s ∈ D, f s.1 = f s.2)
    (hc : ∀ A ⊆ B, (∀ x ∈ A, ∀ y ∈ A, f x = f y) → (A.card:ℝ) ≤ K)
    (hk : P.card/r₁ ≤ K) :
    (D.card:ℝ) ≤ 2*w₁*P.card*K := by
  have hw := hu.weight
  have hr := hu.positive
  have hk' : 0 ≤ K := le_trans (by positivity) hk
  have hd' : Set.MapsTo (fun s : Segment => f s.1) D (B.image f) :=
    fun s hs => mem_image_of_mem _ (mem_product.mp (hd hs)).1
  have hb' : Set.MapsTo f B (B.image f) := fun x hx => mem_image_of_mem _ hx
  have hi (i : α) :
      (((D.filter fun s => f s.1 = i).card:ℝ)) ≤
        2*w₁*((B.filter fun x => f x = i).card:ℝ)*K := by
    let A := B.filter fun x => f x = i
    have hA := filter_subset (fun x => f x = i) B
    have ha : (A.card:ℝ) ≤ K := hc _ hA (fun _ hx _ hy =>
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    refine (hu.square A (hA.trans hb) _ ((filter_subset _ _).trans he) ?_).trans ?_
    · intro s hs
      obtain ⟨h,hi'⟩ := mem_filter.mp hs
      obtain ⟨h₁,h₂⟩ := mem_product.mp (hd h)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨h₁,hi'⟩,mem_filter.mpr ⟨h₂,(hh _ h).symm.trans hi'⟩⟩
    · linarith [mul_le_mul_of_nonneg_left (add_le_add ha hk)
        (show 0 ≤ w₁*A.card by positivity)]
  have hs := sum_le_sum (s:=B.image f) (fun i _ => hi i)
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise hd',← sum_mul,← mul_sum,
    ← Nat.cast_sum,← card_eq_sum_card_fiberwise hb'] at hs
  exact hs.trans (by gcongr)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem assigned (h : JointCap B axes id Aₛ M₀ Z) (he : D ⊆ E) (hd : D ⊆ B ×ˢ B)
    (hb : B ⊆ P) (hu : Small.PairUpper P E w₁ r₁)
    (hz : 1 ≤ Z) (hm : M₀ ≤ r₁) (hq : prodP id Aₛ ≤ M₀)
    (hh : ∀ s ∈ D, ∀ i ∈ Aₛ, touched axes id s i) :
    (D.card:ℝ) ≤ (2:ℝ)^Aₛ.card * (2*w₁*P.card^2*Z^500/prodP id Aₛ) := by
  let q := fun (s : Segment) (c : Aₛ → Bool) =>
    ∀ i : Aₛ, relates (axes i) i s (c i)
  have h1 (s) (hs : s ∈ D) : ∃ c ∈ univ, q s c := by
    choose c hc using fun i : Aₛ => hh s hs i i.property
    exact ⟨c,mem_univ _,hc⟩
  have hp := prime_product_pos (F:=F) id Aₛ
  have hc (c : Aₛ → Bool) (_ : c ∈ univ) (A : Finset Segment) (ha : A ⊆ D)
      (hA : ∀ s ∈ A, q s c) :
      (A.card:ℝ) ≤ 2*w₁*P.card^2*Z^500/prodP id Aₛ := by
    let f : ℂ → (i : Aₛ) → Res i.val := fun x i => (axes i (c i)).residue i x
    rw [show 2*w₁*P.card^2*Z^500/prodP id Aₛ =
      2*w₁*P.card*(P.card*Z^500/prodP id Aₛ) by ring]
    refine same_label f hu hb (ha.trans he) (ha.trans hd) (fun s hs => funext (hA _ hs)) ?_ ?_
    · intro T ht ht'
      apply (le_div_iff₀ hp).mpr
      have hl := h T ht (fun i hi =>
        ⟨c ⟨i,hi⟩,fun x hx y hy => congrFun (ht' x hx y hy) ⟨i,hi⟩⟩)
      rwa [min_eq_left hq] at hl
    · exact (div_le_div_of_nonneg_left (by positivity) hp (hq.trans hm)).trans
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz)) hp.le)
  simpa [Fintype.card_fun] using by_options q h1 hc

end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

open Erdos89.Classes
variable {axes : Place F.K → Pair P F} {v₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem residue_moment (h : Many B axes id (Erdos89.Classes.block Aₛ id v₁ M₀) (2*k) M₀ Z)
    (hb : B ⊆ P) (hu : Small.PairUpper P E w₁ r₁)
    (hz : 1 ≤ Z) (hm : M₀ ≤ r₁) (hy : 1 ≤ Y) (hy' : Y^k ≤ M₀)
    (hp : ∀ i ∈ Aₛ, (prime i:ℝ) ≤ Y)
    (hd : 0 ≤ d) (hM : Multiplicity Aₛ prime d) (hv : 1 ≤ v₁)
    (hx : 0 ≤ X) (he : D ⊆ E) (hD : D ⊆ B ×ˢ B)
    (h' : ∀ s ∈ D, X+k*d ≤ ((hitsAt axes id (Erdos89.Classes.block Aₛ id v₁ M₀) s).card:ℝ)) :
    D.card*X^k ≤ (2:ℝ)^k*(2*w₁*P.card^2*Z^500)*(4*d)^k := by
  have hw := hu.weight
  refine moment_bound hx (by positivity) hd (hM.sub (filter_subset _ _))
    (fun _ _ => by positivity) (block_weight (ps:=id) hM hd hv) ?_ h'
  intro J hj hh hc
  have hq := (Levels.prod_upper (F:=F) id hy hp
    (hj.trans (filter_subset _ _)) hc.le).trans hy'
  have h₁ := assigned (h J hj (by omega) hh) ((filter_subset _ _).trans he)
    ((filter_subset _ _).trans hD) hb hu hz hm hq (fun s hs => (mem_filter.mp hs).2)
  rw [hc] at h₁
  rw [prod_inv_distrib,← div_eq_mul_inv,mul_div_assoc (2^k)]
  exact h₁

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem residue_cut (a : Quotas k T d Z)
    (h : Many B axes id (Erdos89.Classes.block Aₛ id v₁ M₀) (2*k) M₀ Z)
    (hb : B ⊆ P) (hu : Small.PairUpper P E w₁ r₁)
    (hm : M₀ ≤ r₁) (hy : 1 ≤ Y) (hy' : Y^k ≤ M₀)
    (hp : ∀ i ∈ Aₛ, (prime i:ℝ) ≤ Y)
    (hM : Multiplicity Aₛ prime d) (hv : 1 ≤ v₁)
    (he : D ⊆ E) (hD : D ⊆ B ×ˢ B)
    (h' : ∀ s ∈ D, T^4 < ((hitsAt axes id (Erdos89.Classes.block Aₛ id v₁ M₀) s).card:ℝ)) :
    (D.card:ℝ) ≤ 2*w₁*P.card^2/Z := by
  have ht := a.tp
  have hz := a.zp
  have hw := hu.weight
  have ha : (k:ℝ)*d ≤ T^2 := by
    rw [sq]
    exact mul_le_mul (by linarith [a.dim,(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
      a.small a.places ht.le
  have hb' : T^2*T+k*d ≤ T^4 := by
    calc
      _ ≤ T^3 + T^3 := add_le_add (pow_succ T 2).symm.le
        (ha.trans (pow_le_pow_right₀ a.t1 (by decide)))
      _ ≤ _ := by
        rw [← two_mul,pow_succ T 3,mul_comm (2:ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith [a.base]) (by positivity)
  have hh := residue_moment h hb hu a.z1 hm hy hy' hp a.places hM hv (by positivity : 0 ≤ T^2*T)
    he hD (fun s hs => hb'.trans (h' s hs).le)
  have h₁ : D.card*((T^2)^k*Z^501) ≤ 2*w₁*P.card^2*Z^500*(T^2)^k := by
    calc
      _ ≤ D.card*(T^2*T)^k := by rw [mul_pow]; gcongr; exact a.room
      _ ≤ (2:ℝ)^k*(2*w₁*P.card^2*Z^500)*(4*d)^k := hh
      _ = 2*w₁*P.card^2*Z^500*(8*d)^k := by
        rw [mul_comm (2^k),mul_assoc,← mul_pow,show (2:ℝ)*(4*d) = 8*d by ring]
      _ ≤ _ := by have := a.places; gcongr; exact a.mul_cost
  rw [le_div_iff₀ hz]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Z^500*(T^2)^k)
  calc
    _ = D.card*((T^2)^k*Z^501) := by ring
    _ ≤ _ := h₁.trans_eq (by ring)

end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

open Erdos89.Classes
variable {axes : Place F.K → Pair P F} {v₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sparse_residues (a : Quotas k T d Z) (hl : (l:ℝ) ≤ T)
    (h : Complete B axes id Aₛ (2*k) l M₀ Z) (hb : B ⊆ P)
    (hu : Small.PairUpper P E w₁ r₁)
    (hm : M₀ ≤ r₁) (hy : 1 ≤ Y) (hy' : Y^k ≤ M₀) (hy'' : Y < M₀)
    (hp : ∀ i ∈ Aₛ, (prime i:ℝ) ≤ Y) (hM : Multiplicity Aₛ prime d) :
    ∃ D ⊆ E, D ⊆ B ×ˢ B ∧
      ((E \ D).card:ℝ) ≤ 2*w₁*P.card*((P \ B).card+P.card/r₁) + T*(2*w₁*P.card^2/Z) ∧
      ∀ s ∈ D, ((hitsAt axes id Aₛ s).card:ℝ) ≤ T^5 := by
  obtain ⟨_,live,hsize,hpass,hcover⟩ := h
  have hw := hu.weight
  have hz := a.zp
  let test (s : Segment) (v : ℝ) :=
    T^4 < ((hitsAt axes id (Erdos89.Classes.block Aₛ id v M₀) s).card:ℝ)
  let D := E.filter fun s => s ∈ B ×ˢ B ∧ ¬∃ v ∈ live, test s v
  have hs : D ⊆ B ×ˢ B := fun s h => (mem_filter.mp h).2.1
  refine ⟨D,filter_subset _ _,hs,?_,?_⟩
  · refine card_or (fun s => s ∉ B ×ˢ B)
      (fun s => s ∈ B ×ˢ B ∧ ∃ v ∈ live, test s v) ?_ ?_ ?_
    · intro s he
      obtain ⟨he,he'⟩ := mem_sdiff.mp he
      by_cases h : s ∈ B ×ˢ B
      · exact .inr ⟨h,by_contra (fun hh => he' (mem_filter.mpr ⟨he,h,hh⟩))⟩
      exact .inl h
    · intro A ha hin
      have hA : A ⊆ E := ha.trans sdiff_subset
      refine hu.row (P \ B) sdiff_subset _ hA ?_
      intro s hs
      obtain ⟨hx,hy⟩ := mem_product.mp (off_sub P (hu.off (hA hs)))
      by_cases h : s.1 ∈ B
      · exact Or.inr (mem_sdiff.mpr ⟨hy,fun h' => hin _ hs (mem_product.mpr ⟨h,h'⟩)⟩)
      exact Or.inl (mem_sdiff.mpr ⟨hx,h⟩)
    · intro A ha hin
      have hA : A ⊆ E := ha.trans sdiff_subset
      have hB : A ⊆ B ×ˢ B := fun s h => (hin s h).1
      apply le_trans _ (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hsize).trans hl)
        (by positivity : 0 ≤ 2*w₁*P.card^2/Z))
      refine by_options test (fun s hs => (hin _ hs).2) ?_
      intro v hv U hU hu'
      exact residue_cut a (hpass _ hv).2.many hb hu hm hy hy' hp hM (hpass _ hv).1
        (hU.trans hA) (hU.trans hB) hu'
  intro s hs
  have h₁ : ∀ i ∈ hitsAt axes id Aₛ s, ∃ v ∈ live,
      i ∈ hitsAt axes id (Erdos89.Classes.block Aₛ id v M₀) s := by
    intro i hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    obtain ⟨v,hv,hb⟩ := hcover i hi ((hp i hi).trans_lt hy'')
    exact ⟨v,hv,mem_filter.mpr ⟨hb,ht⟩⟩
  apply (card_cover _ h₁).trans
  calc
    _ ≤ ∑ _v ∈ live, T^4 := by
      refine sum_le_sum fun v hv => ?_
      apply le_trans _ (le_of_not_gt (show ¬test s v from
        fun ht => (mem_filter.mp hs).2.2 ⟨v,hv,ht⟩))
      apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      simp only [mem_filter] at hi
      exact hi.2
    _ ≤ T^5 := by
      rw [sum_const,nsmul_eq_mul,pow_succ T 4,mul_comm (T^4)]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hsize).trans hl) (by positivity)

end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Orders
variable {Aₛ Bₛ : Finset (Place F.K)} {w₁ r₁ φ₁ ζ τ₁ : ℝ}

open Erdos89.Classes
variable {axes : Place F.K → Pair P F} {v₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem same_untouched (rm : Room P F H)
    (hin : B ⊆ (axes p₀).common p₀ P)
    (hs : s ∈ B ×ˢ B) (hs' : s' ∈ B ×ˢ B)
    (hc : (s,s') ∈ Motion.all P)
    (h : ¬touched axes id s p₀) :
    FinitePlace.val p₀ ((reader rm).delta s) =
      FinitePlace.val p₀ ((reader rm).delta s') := by
  have he (b : Bool) : FinitePlace.val p₀ ((axes p₀ b).delta s) = 1 :=
    (Pair.within hin b).unit (mem_product.mp hs).1 (mem_product.mp hs).2
      (fun hv => h ⟨b,hv⟩)
  have he' : (axes p₀).product p₀ s = 1 := by rw [Pair.product,he,he,mul_one]
  have hv := Pair.is_unit false hc (product_subset_product hin hin hs') he'
  obtain ⟨ht,ht',_⟩ := mem_comparisons.mp hc
  exact same_order (axes p₀ false) _ ht ht' ((he false).trans hv.symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fixed_length_list (rm : Room P F H) (hD : D ⊆ P.offDiag) (hd : D ⊆ B ×ˢ B)
    (hin : ∀ p ∈ Aₛ, B ⊆ (axes p).common p P)
    (hh : ∀ s ∈ D, ((hitsAt axes id Aₛ s).card:ℝ) ≤ T)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hc : ∀ i ∈ Aₛ, ((D.image (fun s => FinitePlace.val i ((reader rm).delta s))).card:ℝ) ≤ X)
    (hp : ∀ n : ℕ, (n:ℝ) ≤ T → X^n ≤ Y) :
    PerLength D (listAt rm Aₛ) Y := by
  intro U hu x hU
  rcases U.eq_empty_or_nonempty with h | ⟨r,hr⟩
  · simpa only [h,image_empty,card_empty,Nat.cast_zero] using hy
  let J := hitsAt axes id Aₛ r
  have hJ : J ⊆ Aₛ := filter_subset _ _
  have hm : ((U.image (listAt rm J)).card:ℝ) ≤ X^J.card := by
    refine Small.tuple_bound (f:=fun s i => FinitePlace.val i ((reader rm).delta s))
      (I:=J) (A:=U) hx (fun i hi => ?_)
    exact (Nat.cast_le.mpr (card_le_card ((image_mono _) hu))).trans (hc i (hJ hi))
  refine determined_card ?_ (hm.trans (hp _ (hh r (hu hr))))
  intro s hs z hz he
  funext i
  by_cases hi : i.val ∈ J
  · exact congrFun he ⟨i.val,hi⟩
  have hn : ¬touched axes id r i.val := fun h => hi (mem_filter.mpr ⟨i.property,h⟩)
  have hn' (y) (hy : y ∈ U) :=
    same_untouched rm (hin _ i.property) (hd (hu hr)) (hd (hu hy))
      (mem_comparisons.mpr ⟨hD (hu hr),hD (hu hy),(hU r hr).trans (hU y hy).symm⟩) hn
  exact (hn' s hs).symm.trans (hn' z hz)

end Orders

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end
