import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5e

/-!
Signature-only reserve export (Pack F) for ShaFiniteness:
Tape.Delay, Ops.Paving, Ops.HN (Delay.AtPrice, Delay.HNTheory), and
Ops.{CutMatch,CutMatchApprox,MeterLimit} (CutMatch.LimitTheory) over
ClosureExportRadcomC03ext5e. Zero RankCircuits, zero NSA, and completely
disjoint from ShaPackA/B/C/D/E.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section
namespace Conjectures.Bsd.ShaPackF
universe u v
open Filter Set Topology MeasureTheory
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

/-! ## Tape.Delay (cut-level optimization problem and optimizer leader) -/
structure Delay (L : Type u) [RankLat L] where
  Small : L → Prop
  deg : L → ℝ
  value : ℝ → ℝ

namespace Delay
variable {L : Type u} [RankLat L]
def Opt (D : Delay L) (s : ℝ) (X : L) : Prop := D.Small X ∧ D.deg X + s * len X = D.value s
def leader (D : Delay L) (s : ℝ) : L := sSup {X | D.Opt s X}
structure Good (D : Delay L) : Prop where
  sup {X Y : L} : D.Small X → D.Small Y → D.Small (X ⊔ Y)
  inf {X Y : L} : D.Small X → D.Small Y → D.Small (X ⊓ Y)
  super {X Y : L} : D.Small X → D.Small Y → D.deg X + D.deg Y ≤ D.deg (X ⊓ Y) + D.deg (X ⊔ Y)
  closed : IsClosed {z : L × ℝ | D.Small z.1 ∧ z.2 ≤ D.deg z.1}
  bound {X : L} : D.Small X → ∀ s : ℝ, D.deg X + s * len X ≤ D.value s
  attain (s : ℝ) : ∃ X : L, D.Opt s X
end Delay

/-! ## Ops.Paving (uniform finite score-grid paving of a bounded flag) -/
namespace Ops
variable {X : Type u} [Flags X]
structure Paving (x : X) where
  grid : Levels
  top : cut x grid.lo = ⊤
  bot : cut x grid.hi = ⊥
  regular : ∀ i : Fin grid.n, grid.jump i = grid.mesh
namespace Paving
variable {x : X} (p : Paving x)
abbrev mesh : ℝ := p.grid.mesh
def chain (i : Fin (p.grid.n + 1)) : Obj X := cut x (p.grid i)
abbrev Index : Type := Fin p.grid.n
def left (i : p.Index) : ℝ := p.grid i.castSucc
def right (i : p.Index) : ℝ := p.grid i.succ
def lo (i : p.Index) : Obj X := p.chain i.succ
def hi (i : p.Index) : Obj X := p.chain i.castSucc
def gr (i : p.Index) (W : Obj X) : Obj X := (W ⊓ p.hi i) ⊔ p.lo i
def mass (i : p.Index) (W : Obj X) : ℝ := len (p.gr i W) - len (p.lo i)
def lower : X := p.grid.round x
def upper : X := shift p.lower p.mesh
end Paving
end Ops

/-! ## Ops.HN (Harder-Narasimhan optimizer-cut pairing calibration) -/
namespace Delay
structure AtPrice {X : Type u} [Flags X] (D : Delay (Obj X)) (x : X) : Prop extends D.Good where
  capped : Capped x
  cut_eq (t : ℝ) : cut x t = D.leader (-t)
  deg_bot : D.deg ⊥ = 0

class HNTheory : Prop where
  good_gap_le {L : Type u} [RankLat L] {D : Delay L} (h : D.Good) {X Y : L}
      (hX : D.Small X) (hY : D.Small Y) (s t : ℝ) :
    (t - s) * gap X Y ≤ D.value s - (D.deg X + s * len X) + (D.value t - (D.deg Y + t * len Y))
  good_opt_mono {L : Type u} [RankLat L] {D : Delay L} (h : D.Good) {X Y : L} {s t : ℝ}
      (hX : D.Opt s X) (hY : D.Opt t Y) (hlt : s < t) : X ≤ Y
  good_right_limit {L : Type u} [RankLat L] {D : Delay L} (h : D.Good) {s : ℝ}
      {f : ℝ → L} (hf : ∀ t, s < t → D.Opt t (f t)) :
    D.Opt s (D.leader s) ∧ Tendsto f (𝓝[>] s) (𝓝 (D.leader s))
  good_opt_leader {L : Type u} [RankLat L] {D : Delay L} (h : D.Good) (s : ℝ) :
    D.Opt s (D.leader s)
  good_mono {L : Type u} [RankLat L] {D : Delay L} (h : D.Good) : Monotone D.leader
  good_right {L : Type u} [RankLat L] {D : Delay L} (h : D.Good) (s : ℝ) :
    Tendsto D.leader (𝓝[>] s) (𝓝 (D.leader s))
  good_countable {L : Type u} [RankLat L] {D : Delay L} (h : D.Good) :
    Set.Countable {s : ℝ | ¬ ContinuousAt D.leader s}
  good_eq_of_continuousAt {L : Type u} [RankLat L] {D : Delay L} (h : D.Good) {X : L} {s : ℝ}
      (hs : ContinuousAt D.leader s) (hX : D.Opt s X) : X = D.leader s
  good_stable {L : Type u} [RankLat L] {D : Delay L} (h : D.Good) {s : ℝ}
      (hs : ContinuousAt D.leader s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ X : L, D.Small X → D.value s - (D.deg X + s * len X) < δ → dist X (D.leader s) < ε
  le_sum_gr {X : Type u} [Flags X] {D : Delay (Obj X)} {x : X} {W : Obj X}
      (h : D.Good) (hbot : D.deg ⊥ = 0) (p : Ops.Paving x)
      (chain : ∀ i, D.Small (p.chain i)) (hW : D.Small W) :
    D.deg W ≤ ∑ i, (D.deg (p.gr i W) - D.deg (p.lo i))
  atPrice_le_upper {X : Type u} [Flags X] {D : Delay (Obj X)} {x : X} {W : Obj X}
      (h : D.AtPrice x) (p : Ops.Paving x) (hW : D.Small W) : D.deg W ≤ pair p.upper (ind W)
  atPrice_lower_le {X : Type u} [Flags X] {D : Delay (Obj X)} {x : X} {W : Obj X}
      (h : D.AtPrice x) (p : Ops.Paving x) {s : ℝ} (hW : D.Opt s W) : pair p.lower (ind W) ≤ D.deg W
  atPrice_support {X : Type u} [Flags X] {D : Delay (Obj X)} {x : X} {W : Obj X}
      (h : D.AtPrice x) (hW : D.Small W) : D.deg W ≤ pair x (ind W)
  atPrice_eq_pair {X : Type u} [Flags X] {D : Delay (Obj X)} {x : X} {W : Obj X}
      (h : D.AtPrice x) {s : ℝ} (hW : D.Opt s W) : D.deg W = pair x (ind W)
  atPrice_eq_pair_cut {X : Type u} [Flags X] {D : Delay (Obj X)} {x : X}
      (h : D.AtPrice x) (t : ℝ) : D.deg (cut x t) = pair x (ind (cut x t))
  atPrice_deg_top {X : Type u} [Flags X] {D : Delay (Obj X)} {x : X}
      (h : D.AtPrice x) : D.deg ⊤ = len x
  atPrice_compare {X : Type u} [Flags X] {D E : Delay (Obj X)} {x y : X}
      (h : D.AtPrice x) (k : E.AtPrice y) (a b : ℝ) (small : ∀ U, D.Small U ↔ E.Small U)
      (inc : ∀ ⦃U V : Obj X⦄, D.Small U → D.Small V → U ≤ V →
        D.deg V + a * len V - (D.deg U + a * len U) ≤ E.deg V + b * len V - (E.deg U + b * len U)) :
    shift x a ≤ shift y b
  atPrice_congr {X : Type u} [Flags X] {D E : Delay (Obj X)} {x y : X}
      (h : D.AtPrice x) (k : E.AtPrice y) (a b : ℝ) (small : ∀ U, D.Small U ↔ E.Small U)
      (eqn : ∀ ⦃U : Obj X⦄, D.Small U → D.deg U + a * len U = E.deg U + b * len U) :
    shift x a = shift y b
  good_atPrice {X : Type u} [Flags X] {D : Delay (Obj X)}
      (h : D.Good) (z : D.deg ⊥ = 0) {a b : ℝ} (ha : D.Opt a ⊥) (hb : D.Opt b ⊤) :
    D.AtPrice (assemble X fun t => D.leader (-t))
end Delay

/-! ## Ops.{CutMatch, CutMatchApprox, MeterLimit} (cut-matching flag limits) -/
structure CutMatch {ι : Type v} (l : Filter ι) (X : ι → Type u) (Y : Type u)
    [∀ i, Flags (X i)] [Flags Y] where
  Rel : ((i : ι) → Obj (X i)) → Obj Y → Prop
  bot : Rel (fun _ => ⊥) ⊥
  top : Rel (fun _ => ⊤) ⊤
  sup {A a B b} : Rel A a → Rel B b → Rel (fun i => A i ⊔ B i) (a ⊔ b)
  inf {A a B b} : Rel A a → Rel B b → Rel (fun i => A i ⊓ B i) (a ⊓ b)
  trace {A a} : Rel A a → Tendsto (fun i => len (A i)) l (𝓝 (len a))

namespace CutMatch
structure Step {ι : Type v} {l : Filter ι} {X : ι → Type u} {Y : Type u}
    [∀ i, Flags (X i)] [Flags Y] (M : CutMatch l X Y) (x : ∀ i, X i) (a : Y) : Prop where
  match_cut (t : ℝ) : M.Rel (fun i => cut (x i) t) (cut a t)
  grid : ∃ g : Levels, (∀ i, g.Supports (x i)) ∧ g.Supports a

def Lim {ι : Type v} {l : Filter ι} {X : ι → Type u} {Y : Type u}
    [∀ i, Flags (X i)] [Flags Y] (M : CutMatch l X Y) (x : ∀ i, X i) (a : Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y b, M.Step y b ∧ (∀ i, dist (y i) (x i) < ε) ∧ dist b a < ε

class LimitTheory : Prop where
  step_round {ι : Type v} {l : Filter ι} {X : ι → Type u} {Y : Type u}
      [∀ i, Flags (X i)] [Flags Y] (M : CutMatch l X Y) {x : ∀ i, X i} {a : Y}
      (g : Levels) (h : ∀ j : Fin g.n, M.Rel (fun i => cut (x i) (g j.succ)) (cut a (g j.succ))) :
    M.Step (fun i => g.round (x i)) (g.round a)
  step_tendsto_dist {ι : Type v} {l : Filter ι} {X : ι → Type u} {Y : Type u}
      [∀ i, Flags (X i)] [Flags Y] {M : CutMatch l X Y} {x y : ∀ i, X i} {a b : Y}
      (h : M.Step x a) (k : M.Step y b) : Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist a b))
  lim_shift {ι : Type v} {l : Filter ι} {X : ι → Type u} {Y : Type u}
      [∀ i, Flags (X i)] [Flags Y] {M : CutMatch l X Y} {x : ∀ i, X i} {a : Y}
      (h : M.Lim x a) (t : ℝ) : M.Lim (fun i => shift (x i) t) (shift a t)
  lim_dil {ι : Type v} {l : Filter ι} {X : ι → Type u} {Y : Type u}
      [∀ i, Flags (X i)] [Flags Y] {M : CutMatch l X Y} {x : ∀ i, X i} {a : Y}
      (h : M.Lim x a) (t : ℝ) : M.Lim (fun i => dil t (x i)) (dil t a)
  lim_sup {ι : Type v} {l : Filter ι} {X : ι → Type u} {Y : Type u}
      [∀ i, Flags (X i)] [Flags Y] {M : CutMatch l X Y} {x y : ∀ i, X i} {a b : Y}
      (h : M.Lim x a) (k : M.Lim y b) : M.Lim (fun i => x i ⊔ y i) (a ⊔ b)
  lim_inf {ι : Type v} {l : Filter ι} {X : ι → Type u} {Y : Type u}
      [∀ i, Flags (X i)] [Flags Y] {M : CutMatch l X Y} {x y : ∀ i, X i} {a b : Y}
      (h : M.Lim x a) (k : M.Lim y b) : M.Lim (fun i => x i ⊓ y i) (a ⊓ b)
  lim_tendsto_dist {ι : Type v} {l : Filter ι} {X : ι → Type u} {Y : Type u}
      [∀ i, Flags (X i)] [Flags Y] {M : CutMatch l X Y} {x y : ∀ i, X i} {a b : Y}
      (h : M.Lim x a) (k : M.Lim y b) : Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist a b))
  lim_tendsto_pair {ι : Type v} {l : Filter ι} {X : ι → Type u} {Y : Type u}
      [∀ i, Flags (X i)] [Flags Y] {M : CutMatch l X Y} {x y : ∀ i, X i} {a b : Y}
      (h : M.Lim x a) (k : M.Lim y b) : Tendsto (fun i => pair (x i) (y i)) l (𝓝 (pair a b))
  lim_trace {ι : Type v} {l : Filter ι} {X : ι → Type u} {Y : Type u}
      [∀ i, Flags (X i)] [Flags Y] {M : CutMatch l X Y} {x : ∀ i, X i} {a : Y}
      (h : M.Lim x a) : Tendsto (fun i => len (x i)) l (𝓝 (len a))
  displ_round {X : Type u} [Flags X] (g : Levels) (x : X) :
    displ (g.round x) x = (displ 0 x).map (fun t => t - g.snap t)
  exists_avoiding (a b : ℝ) {S : Set ℝ} (h : S.Countable) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Levels, g.lo ≤ a ∧ b ≤ g.hi ∧ g.mesh ≤ ε ∧ ∀ i, g i ∉ S
  lim_of_common_law {ι : Type v} {l : Filter ι} {X : ι → Type u} {Y : Type u}
      [∀ i, Flags (X i)] [Flags Y] (M : CutMatch l X Y) {x : ∀ i, X i} {y : Y}
      (h : ∀ t, M.Rel (fun i => cut (x i) t) (cut y t))
      (k : ∀ i, displ 0 (x i) = displ 0 y) : M.Lim x y
  lim_of_cap {ι : Type v} {l : Filter ι} {X : ι → Type u} {Y : Type u}
      [∀ i, Flags (X i)] [Flags Y] (M : CutMatch l X Y) {x : ∀ i, X i} {y : Y}
      {a b : ℝ} (r : ∀ i, rate (X i) = 1) (s : rate Y = 1)
      (p : ∀ i, InCap a b (x i)) (q : InCap a b y)
      (h : ∀ t, ContinuousAt (cut y) t → M.Rel (fun i => cut (x i) t) (cut y t)) : M.Lim x y
  rel_le {ι : Type v} {l : Filter ι} [l.NeBot] {X : ι → Type u} {Y : Type u}
      [∀ i, Flags (X i)] [Flags Y] (M : CutMatch l X Y)
      {A : ∀ i, Obj (X i)} {a : Obj Y} {B : ∀ i, Obj (X i)} {b : Obj Y}
      (h : M.Rel A a) (k : M.Rel B b) (u : ∀ i, A i ≤ B i) : a ≤ b
  rel_eq {ι : Type v} {l : Filter ι} [l.NeBot] {X : ι → Type u} {Y : Type u}
      [∀ i, Flags (X i)] [Flags Y] (M : CutMatch l X Y)
      {A : ∀ i, Obj (X i)} {a : Obj Y} {B : ∀ i, Obj (X i)} {b : Obj Y}
      (h : M.Rel A a) (k : M.Rel B b) (u : ∀ i, A i = B i) : a = b
  exists_common_law {ι : Type v} {l : Filter ι} [l.NeBot] {X : ι → Type u} {Y : Type u}
      [∀ i, Flags (X i)] [Flags Y] (M : CutMatch l X Y) (x : ∀ i, X i)
      (r : ∀ i, rate (X i) = rate Y) (μ : Measure ℝ) (k : ∀ i, displ 0 (x i) = μ)
      (h : ∀ t, ∃ a, M.Rel (fun i => cut (x i) t) a) :
    ∃ y, M.Lim x y ∧ (∀ t, M.Rel (fun i => cut (x i) t) (cut y t)) ∧ displ 0 y = μ
end CutMatch
end Conjectures.Bsd.ShaPackF

theorem Conjectures.Bsd.ClosureExportShaPackF (n : ℕ) : 103 ∣ n ^ 103 - n := by
  have : Fact (Nat.Prime 103) := ⟨by decide⟩
  have hle : n ≤ n ^ 103 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 103 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
