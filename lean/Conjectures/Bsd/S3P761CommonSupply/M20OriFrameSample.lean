import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.TestsExt
import Conjectures.Bsd.S3P761CommonSupply.M17OriFramePositions

/-!
# Symmetric Frame Definitions and Sample Space

Ported from `RADCOM/C06/Frame/Defs.lean` and `RADCOM/C06/Frame/Sample.lean`.
-/

noncomputable section
namespace Conjectures.Bsd.S3P761CommonSupply.SF

open scoped Classical
open Conjectures.Bsd
open Conjectures.Bsd.SeedEcTower (Tower HMat)
open Conjectures.Bsd.SeedC03 (Sheet KB)
open Conjectures.Bsd.RadcomMegaC07C08

/-- Unperturbed width. -/
def base (p : Finset Pos) : HMat ℕ := (1/2 : ℚ) • HMat.diagId (marks p)

/-- Usable perturbation. -/
structure Ok (p : Finset Pos) (W : HMat ℕ) : Prop where
  width : W.Width (marks p)
  pdf : (W + base p).Width (marks p) ∧ (W + base p).PosDefOn (marks p)

def box (p : Finset Pos) : Set (HMat ℕ) := {W | Ok p W}

def Good (Ω : Set Pos) (W : HMat ℕ) : Prop :=
  ∃ p : Finset Pos, (↑p : Set Pos) ⊆ Ω ∧ Ok p W

lemma Ok.good {p : Finset Pos} {Ω : Set Pos} {W} (h : Ok p W) (hp : (↑p : Set Pos) ⊆ Ω) :
    Good Ω W := ⟨p, hp, h⟩

lemma Good.mono {Ω Ω' : Set Pos} {W} (h : Good Ω W) (e : Ω ⊆ Ω') :
    Good Ω' W := by
  obtain ⟨p, hp, h⟩ := h
  exact h.good (hp.trans e)

/-- Perturbation corresponding to `t` times base. -/
def radial (p : Finset Pos) (t : ℚ) : HMat ℕ := t • base p - base p

/-- Scale underlying width on the pattern. -/
def scale (p : Finset Pos) (W : HMat ℕ) (t : ℚ) : HMat ℕ :=
  t • (W + base p) - base p

abbrev swapAxes (x y : Pos) : ℕ → ℕ := axisMap (Equiv.swap x y)

/-- Symmetric frame data. Actual position universe is used in `Frame.Valid`. -/
structure Frame (T : Tower) (C : Sheet) where
  obj : HMat ℕ → C.Ob
  map : HMat ℕ → HMat ℕ → T.A → C.Arr
  sw : Pos → Pos → HMat ℕ → C.Arr
  map_on (u v s) : (map u v s).On (obj u) (obj v)
  sw_on (x y u) : (sw x y u).On (obj u) (obj (u.ren (swapAxes x y)))

namespace Frame

variable {T : Tower} {C : Sheet} (F : Frame T C)

@[simp] lemma src_map (u v s) : (F.map u v s).src = F.obj u := (F.map_on ..).src
@[simp] lemma tgt_map (u v s) : (F.map u v s).tgt = F.obj v := (F.map_on ..).tgt
@[simp] lemma src_sw (x y u) : (F.sw x y u).src = F.obj u := (F.sw_on ..).src
@[simp] lemma tgt_sw (x y u) : (F.sw x y u).tgt = F.obj (u.ren (swapAxes x y)) :=
  (F.sw_on ..).tgt

/-- Underlying pencil. -/
def pen (p : Finset Pos) : TowerUnified.Pen T C where
  supp := marks p
  dom := box p
  obj := F.obj
  map := F.map
  map_on := F.map_on

/-- Underlying pencil in positive definite width convention. -/
def pd (p : Finset Pos) : TowerUnified.Pen T C where
  supp := marks p
  dom := PenExt.pdDom (marks p)
  obj u := F.obj (u - base p)
  map u v := F.map (u - base p) (v - base p)
  map_on _ _ _ := F.map_on ..

@[simp] lemma pen_supp (p) : (F.pen p).supp = marks p := rfl
lemma pen_dom (p) : (F.pen p).dom = box p := rfl
@[simp] lemma mem_pen_dom (p u) : u ∈ (F.pen p).dom ↔ Ok p u := Iff.rfl
@[simp] lemma pen_obj (p) : (F.pen p).obj = F.obj := rfl
@[simp] lemma pen_map (p) : (F.pen p).map = F.map := rfl

@[simp] lemma pd_supp (p) : (F.pd p).supp = marks p := rfl
lemma pd_dom (p) : (F.pd p).dom = PenExt.pdDom (marks p) := rfl
@[simp] lemma mem_pd_dom (p u) : u ∈ (F.pd p).dom ↔ u.Width (marks p) ∧ u.PosDefOn (marks p) :=
  Iff.rfl
@[simp] lemma pd_obj (p u) : (F.pd p).obj u = F.obj (u - base p) := rfl
@[simp] lemma pd_map (p u v) :
    (F.pd p).map u v = F.map (u - base p) (v - base p) := rfl

/-- Exactness and symmetry. -/
structure Valid [C.Linear KB] (Ω : Set Pos) : Prop where
  ex {p : Finset Pos} : (↑p : Set Pos) ⊆ Ω → PenExt.Ex (F.pen p)
  linear {p : Finset Pos} : (↑p : Set Pos) ⊆ Ω → PenExt.Linear (F.pen p)
  sw_iso {x y u} : Sw Ω x y → Good Ω u → (F.sw x y u).Iso
  sw_nat {x y u v s} : Sw Ω x y → Good Ω u → Good Ω v → s ∈ T.H (v - u) →
    (F.map (u.ren (swapAxes x y)) (v.ren (swapAxes x y)) (T.ren (swapAxes x y) s)).comp
      (F.sw x y u) = (F.sw x y v).comp (F.map u v s)

/-- Rank at a perturbation. -/
abbrev r [C.Length] (W : HMat ℕ) : ℝ := (F.obj W).rk

/-- Growth control. -/
def Tame [C.Length] (Ω : Set Pos) : Prop :=
  ∀ ⦃p : Finset Pos⦄, (↑p : Set Pos) ⊆ Ω → ∀ t : ℚ, 0 < t →
    F.r (radial p t) = (t : ℝ) ^ p.card * F.r 0

structure Ready [C.Linear KB] [C.Length] (Ω : Set Pos) : Prop extends F.Valid Ω where
  tame : F.Tame Ω

end Frame

/-! ## Sample space -/

/-- Space of readouts of frame probes. -/
abbrev Sample := {W : HMat ℕ // W.Allowed} → ℝ

namespace Sample

variable {W : HMat ℕ} {Ω : Set Pos}

/-- Readout at any perturbation (by zero outside allowed). -/
def v (s : Sample) (W : HMat ℕ) : ℝ := if h : W.Allowed then s ⟨W, h⟩ else 0

lemma v_of_allowed (s : Sample) (h : W.Allowed) : s.v W = s ⟨W, h⟩ := dite_eq_left h

@[simp] lemma v_val (s : Sample) (w : {W : HMat ℕ // W.Allowed}) : s.v w = s w :=
  v_of_allowed s w.2

lemma v_of_not_allowed (s : Sample) (h : ¬ W.Allowed) : s.v W = 0 := dite_eq_right h

lemma ext {s t : Sample} (h : ∀ W, s.v W = t.v W) : s = t := by
  funext w
  simpa using h w

@[fun_prop] lemma continuous_v (W) : Continuous (fun s : Sample => s.v W) := by
  by_cases h : W.Allowed
  · simp only [v_of_allowed _ h]
    exact continuous_apply _
  simp only [v_of_not_allowed _ h]
  exact continuous_const

lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Sample} :
    Continuous f ↔ ∀ W, Continuous (fun x => (f x).v W) := by
  refine ⟨fun h W => (continuous_v _).comp h, fun h => continuous_pi fun w => ?_⟩
  simpa only [v_val] using h w

@[simp] lemma v_zero (W) : v 0 W = 0 := by simp [v]

@[simp] lemma v_add (s t : Sample) (W) : v (s + t) W = s.v W + t.v W := by
  unfold v; split_ifs <;> simp

@[simp] lemma v_smul (s : Sample) (r : ℝ) (W) : v (r • s) W = r * s.v W := by
  unfold v; split_ifs <;> simp

/-- Zero at perturbations not available. -/
def Supported (s : Sample) (Ω : Set Pos) : Prop := ∀ ⦃W⦄, ¬ Good Ω W → s.v W = 0

/-- Restricting the position universe. -/
def trim (s : Sample) (Ω : Set Pos) : Sample :=
  fun w => if Good Ω w then s w else 0

lemma v_trim (s : Sample) (Ω : Set Pos) (W) :
    v (s.trim Ω) W = if Good Ω W then s.v W else 0 := by
  unfold v trim
  split_ifs <;> rfl

@[fun_prop] lemma continuous_trim (Ω) : Continuous (fun s : Sample => s.trim Ω) := by
  refine continuous_iff.mpr fun W => ?_
  by_cases h : Good Ω W
  · simp only [v_trim, ite_eq_left h]
    exact continuous_v W
  simp only [v_trim, ite_eq_right h]
  exact continuous_const

lemma supported_trim (s : Sample) (Ω) : Supported (s.trim Ω) Ω :=
  fun _ h => by rw [v_trim, ite_eq_right h]

lemma Supported.ext {s t : Sample} (hs : Supported s Ω) (ht : Supported t Ω)
    (h : ∀ W, Good Ω W → s.v W = t.v W) : s = t := by
  refine Sample.ext fun W => ?_
  by_cases hW : Good Ω W
  · exact h _ hW
  · rw [hs hW, ht hW]

lemma trim_trim (s : Sample) {Ω' : Set Pos} (h : Ω' ⊆ Ω) :
    trim (s.trim Ω) Ω' = s.trim Ω' :=
  (supported_trim _ _).ext (supported_trim _ _) fun _ hW => by
    simp [v_trim, hW, hW.mono h]

lemma trim_eq_self {s : Sample} : s.trim Ω = s ↔ Supported s Ω := by
  constructor
  · intro h; rw [← h]; exact supported_trim _ _
  · intro h; exact (supported_trim ..).ext h fun _ hW => by rw [v_trim, ite_eq_left hW]

lemma isClosed_supported (Ω : Set Pos) : IsClosed {s : Sample | s.Supported Ω} := by
  simp_rw [← trim_eq_self]
  exact isClosed_eq (continuous_trim Ω) continuous_id

/-- Disjoint probes multiply at this sample. -/
def Multiplicative (s : Sample) (Ω : Set Pos) : Prop :=
  ∀ ⦃p q : Finset Pos⦄, (↑p : Set Pos) ⊆ Ω → (↑q : Set Pos) ⊆ Ω → Disjoint p q →
    ∀ ⦃U V⦄, Ok p U → Ok q V → s.v (U + V) = s.v U * s.v V

lemma isClosed_multiplicative (Ω : Set Pos) :
    IsClosed {s : Sample | s.Multiplicative Ω} := by
  unfold Multiplicative
  simp_rw [Set.ofPred_forall]
  iterate 9 refine isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_v _) ((continuous_v _).mul (continuous_v _))

end Sample

lemma Good.allowed {Ω : Set Pos} {W} (h : Good Ω W) : W.Allowed :=
  let ⟨_, _, h⟩ := h; h.width.allowed

namespace Frame

variable {T : Tower} {C : Sheet} [C.Length] (F : Frame T C)

/-- Sample data gotten from a frame's ranks. -/
def sample (Ω : Set Pos) : Sample :=
  Sample.trim (fun w => F.r w) Ω

lemma supported_sample (Ω) : Sample.Supported (F.sample Ω) Ω :=
  Sample.supported_trim _ _

lemma v_sample {Ω : Set Pos} {W} (h : Good Ω W) : (F.sample Ω).v W = F.r W := by
  rw [sample, Sample.v_trim, ite_eq_left h, Sample.v_of_allowed _ h.allowed]

lemma trim_sample {Ω Ω' : Set Pos} (h : Ω' ⊆ Ω) : (F.sample Ω).trim Ω' = F.sample Ω' :=
  Sample.trim_trim _ h

lemma sample_eq {Ω : Set Pos} {s : Sample} (hs : s.Supported Ω)
    (hr : ∀ W, Good Ω W → F.r W = s.v W) : F.sample Ω = s :=
  (F.supported_sample _).ext hs fun _ h => (F.v_sample h).trans (hr _ h)

/-- A unit-rank ready frame with multiplicative probes. -/
structure Pure [C.Linear KB] (Ω : Set Pos) : Prop extends F.Ready Ω where
  one : F.r 0 = 1
  mult : Sample.Multiplicative (F.sample Ω) Ω

end Frame

/-- Sample realized by a pure frame. -/
def Sample.Realized (s : Sample) (T : Tower) (C : Sheet) [C.Linear KB] [C.Length]
    (Ω : Set Pos) : Prop :=
  ∃ F : Frame T C, F.Pure Ω ∧ F.sample Ω = s

end Conjectures.Bsd.S3P761CommonSupply.SF
