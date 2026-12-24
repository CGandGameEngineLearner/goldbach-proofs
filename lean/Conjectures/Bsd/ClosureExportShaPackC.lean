import Mathlib
import Conjectures.Bsd.ClosureExportShaPackB

/-!
Signature-only reserve export (Pack C) for ShaFiniteness:
Adds Terminal.{Link,Stage,Winnable,Switch}, Layout, and Assembly.{Trial,Code,Detection}
over ClosureExportShaPackB, unlocking Terminal.Switching and Assembly.Detection.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/
noncomputable section
namespace Conjectures.Bsd.ShaPackC
open Filter Set Topology MeasureTheory
open scoped unitInterval
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open OAI.NumberTheory.ShaFiniteness Conjectures.Bsd.ShaPackA Conjectures.Bsd.ShaPackB
universe u v

/-! ## Terminal.{Link, Stage, Winnable, Switch} -/
namespace Terminal
structure Link {L : Type u} [RankLat L] (dom : Set L) where
  lattice : IsSublattice dom
  top_mem : ⊤ ∈ dom
  bot_mem : ⊥ ∈ dom
  fee : L → L → ℝ
  bot : fee ⊥ ⊥ = 0
  top : fee ⊤ ⊤ = 0
  bound {a b} : a ∈ dom → b ∈ dom → |len a - len b| ≤ fee a b
  submod {a b c d} : a ∈ dom → b ∈ dom → c ∈ dom → d ∈ dom →
    fee (a ⊓ c) (b ⊓ d) + fee (a ⊔ c) (b ⊔ d) ≤ fee a b + fee c d

namespace Link
structure Free {L : Type u} [RankLat L] {D : Set L} (p : Link D) (a b : L) : Prop where
  left : a ∈ D
  right : b ∈ D
  zero : p.fee a b = 0
def cost [FlagTheory.{u}] {L : Type u} [RankLat L] {D : Set L} (p : Link D) (x y : F L) : ℝ :=
  ∫ t, p.fee (cut x t) (cut y t)
end Link

def cutoff : ℝ := 1e90
def width : ℝ := cutoff + cutoff
def tail : ℝ := 1 / 1e80
def trim {X : Type*} [Flags X] (prefixFlag x : X) : X :=
  x ⊓ shift prefixFlag cutoff ⊔ shift prefixFlag (-cutoff)
abbrev Step (n k : ℕ) := Fin n × Fin k
def side {k : ℕ} (i : Fin k) (b : Bool) : Fin (k + 1) := if b then i.succ else i.castSucc
abbrev Moves (n k : ℕ) := Step n k → Bool → Set Gate
def Invariant [FlagTheory.{u}] {n k : ℕ} {L : Type u} [RankLat L]
    (m : Meter (F L)) (moves : Moves n k) (x : F L) : Prop :=
  ∀ step b, ∀ g ∈ moves step b, m.act g x = x

structure Schedule [FlagTheory.{u}] {n k : ℕ} {L : Type u} [RankLat L]
    (m : Meter (F L)) (moves : Moves n k) (S : F L) where
  T : Fin (n + 1) → F L
  D : Fin n → Fin (k + 1) → F L
  A : Fin n → F L
  ch_S : m.Ch univ S
  ch_D (j i) : m.Ch univ (D j i)
  start (j : Fin n) : D j 0 = T j.castSucc
  renew (j : Fin n) : cadd (D j (Fin.last k)) S = T j.succ
  span : dist (T (Fin.last n)) (T 0) ≤ √n
  tail_le (j i) : dist (D j i) (trim (A j) (D j i)) ≤ tail
  exists_move (j i b) : (moves (j, i) b).Nonempty
  step_D (j i b g) : g ∈ moves (j, i) b → m.act g (D j (side i b)) = D j i.castSucc
  step_A (j i b g) : g ∈ moves (j, i) b → m.act g (A j) = A j

structure Projection [FlagTheory.{u}] {n k : ℕ} {L : Type u} [RankLat L]
    (m : Meter (F L)) (moves : Moves n k) (M : Type u) [RankLat M] (d : ℝ) where
  read : L → M
  grade : Grade d read
  add {x y} : m.Ch univ x → m.Ch univ y →
    pushF read (cadd x y) = cadd (pushF read x) (pushF read y)
  gate (g x y) :
    pair (pushF read (m.act g x)) (pushF read (m.act g y)) =
      pair (pushF read x) (pushF read y)
  dom : Set M
  lattice : IsSublattice dom
  top_mem : ⊤ ∈ dom
  bot_mem : ⊥ ∈ dom
  mem (a) : read a ∈ dom
  link (step : Step n k) (b : Bool) : Link dom
  free (step b) {a c} :
    (∀ g ∈ moves step b, m.action g a = c) → (link step b).Free (read a) (read c)

namespace Projection
def showFlag [FlagTheory.{u}] {n k : ℕ} {L M : Type u} [RankLat L] [RankLat M]
    {m : Meter (F L)} {moves : Moves n k} {d : ℝ} (p : Projection m moves M d) : F L → F M :=
  pushF p.read
def merit [FlagTheory.{u}] {n k : ℕ} {L M : Type u} [RankLat L] [RankLat M]
    {m : Meter (F L)} {moves : Moves n k} {d : ℝ} (p : Projection m moves M d)
    (S : F L) (x : F M) (y : Step n k → F M) : ℝ :=
  n * pair x (p.showFlag S) - width * ∑ step, ∑ b, (p.link step b).cost x (y step)
def Carries [FlagTheory.{u}] {n k : ℕ} {L M : Type u} [RankLat L] [RankLat M]
    {m : Meter (F L)} {moves : Moves n k} {d : ℝ} (p : Projection m moves M d)
    (S : F L) (H : F M) (r value : ℝ) : Prop :=
  ∃ x y, SimpleOn p.dom x ∧ (∀ step, SimpleOn p.dom (y step)) ∧
    dist x H ≤ r ∧ value ≤ p.merit S x y
def Won [FlagTheory.{u}] {n k : ℕ} {L M : Type u} [RankLat L] [RankLat M]
    {m : Meter (F L)} {moves : Moves n k} {d : ℝ} (p : Projection m moves M d)
    (S H : F L) (v : ℝ) : Prop :=
  p.Carries S (p.showFlag H) (√d) (v * d)
end Projection

structure Family [FlagTheory.{u}] {n k : ℕ} {L : Type u} [RankLat L]
    (m : Meter (F L)) (moves : Moves n k) where
  d : ℝ
  pos : 0 < d
  M : Type u
  [rankLat : RankLat M]
  proj : Nat.Primes → Projection m moves M d
  limit (x y) :
    Tendsto (fun q => dist ((proj q).showFlag x) ((proj q).showFlag y) ^ 2)
      cofinite (𝓝 (d * dist x y ^ 2))
instance [FlagTheory.{u}] {n k : ℕ} {L : Type u} [RankLat L]
    {m : Meter (F L)} {moves : Moves n k} (f : Family m moves) : RankLat f.M := f.rankLat

def Winnable [FlagTheory.{u}] {n k : ℕ} {L : Type u} [RankLat L] {α : Type v}
    (m : Meter (F L)) (moves : Moves n k) (S : F L)
    (leaf : α → F L) (good : α → Prop) (v : ℝ) : Prop :=
  ∀ req : Finset α, ∃ f : Family m moves, ∀ a ∈ req, good a →
    ∀ᶠ q in cofinite, (f.proj q).Won S (leaf a) v
def Schedule.gain [FlagTheory.{u}] {n k : ℕ} {L : Type u} [RankLat L]
    {m : Meter (F L)} {moves : Moves n k} {S : F L}
    (s : Schedule m moves S) (H : F L) : ℝ :=
  pair H (s.T (Fin.last n)) - pair H (s.T 0)

class Switching : Prop where
  switching [FlagTheory.{u}] {n k : ℕ} {L : Type u} [RankLat L] {m : Meter (F L)}
      {moves : Moves n k} {S H : F L} (s : Schedule m moves S) {α : Type v}
      (leaf : α → F L) (good : α → Prop) [DecidablePred good]
      (leaf_invariant : ∀ a, Invariant m moves (leaf a))
      (orthog : ∀ a, pair (leaf a) S = 0) (invariant : Invariant m moves H)
      (tree : Blend α) (approx : dist (tree.eval leaf) H ≤ 1)
      (many : 9 / 10 ≤ tree.avg (fun a => if good a then 1 else 0))
      {v : ℝ} (hv : 0 < v) (avail : Winnable m moves S leaf good v) :
    0.8 * v ≤ s.gain H + n * k * (6 * tail) + 3 * √n
end Terminal

/-! ## Layout and Assembly.{Trial, Code, Detection} -/
structure Layout (u : Param) (M : Type) where
  y : Reg u.Γ
  mark : Reg M
  disj : Disjoint y.bits mark.bits
def Layout.shift {u : Param} {M : Type} (l : Layout u M) (f : M → u.Γ) : Gate :=
  (l.y.prod l.mark l.disj).gate {
    toFun := fun p => (p.1 - f p.2, p.2)
    invFun := fun p => (p.1 + f p.2, p.2)
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp
  }

namespace Assembly
open Ops Terminal
structure Dimensions (n k : ℕ) : Prop where
  blocks : (n : ℝ) = 1e100
  digits : (k : ℝ) = 4e10
def target : ℝ := 1e65
def multiplier (u : Param) : ℝ := u.P * u.L / √u.h
abbrev Word (u : Param) (n k : ℕ) := Step n k → (u.Box × u.Γ) × Fin u.r
abbrev Tags (u : Param) (n k : ℕ) := Step n k → u.Γ
def tags {u : Param} {n k : ℕ} (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ)
    (w : Word u n k) : Tags u n k :=
  fun step => tag q e (w step).1.1 (w step).1.2 (w step).2
def offset {u : Param} {n k : ℕ} (τ : Fin k → u.Γ) (step : Step n k) (ℓ : Bool)
    (f : u.Box → u.Γ) (w : Word u n k) : u.Γ :=
  f (w step).1.1 + (if ℓ then ((w step).2 : ℕ) • τ step.2 else 0)
def moves {u : Param} {n k : ℕ} (l : Layout u (Word u n k)) (τ : Fin k → u.Γ) : Moves n k :=
  fun step ℓ => range fun f => l.shift (offset τ step ℓ f)
def testR [FlagTheory.{1}] {u : Param} {n k : ℕ} {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Site w B) (q : V → Fin u.d → u.Γ) (l : Layout u (Word u n k))
    (e : Fin u.d → ℤ) (v : V) : s.X :=
  dil (multiplier u) (s.meter.read (tags (q v) e ∘ l.mark))
def signal [FlagTheory.{1}] {u : Param} {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Site w B) {M : Type} (l : Layout u M) : s.X :=
  dil (√u.g)⁻¹ (s.meter.read l.y)
def Ready [FlagTheory.{1}] {u : Param} {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Site w B) (q : V → Fin u.d → u.Γ) (bill : ℚ → (B → ℝ) → ℝ) : Prop :=
  ∀ n k, Dimensions n k →
  ∀ (l : Layout u (Word u n k)) (τ : Fin k → u.Γ) (e : Fin u.d → ℤ),
    IsEdge e → (∀ v, Balanced (tags (q v) e ∘ l.mark)) →
      Winnable s.meter (moves l τ) (signal s l)
        (ShaPackB.Ops.Site.leaf s (testR s q l e)) (fun a => bill a s.budget ≤ 21) target

structure Code (u : Param) (k : ℕ) where
  τ : Fin k → u.Γ
  encode : (Fin k → Fin u.r) ≃ u.Γ
  eq (b) : encode b = ∑ i, ((b i : Fin u.r) : ℕ) • τ i
def Code.partialSum {u : Param} {k : ℕ} (c : Code u k) (t : Fin (k + 1))
    (b : Fin k → Fin u.r) : u.Γ :=
  ∑ i, if i.castSucc < t then (b i).val • c.τ i else 0

class Detection : Prop where
  detection [FlagTheory.{1}] [EdgeCollision] {V B : Type} [Fintype V] {w : V → ℝ}
      {s : Site w B} {T : TensorModel s} {u : Param}
      {bill : ℚ → (B → ℝ) → ℝ} {q : V → Fin u.d → u.Γ}
      (approx : ShaPackB.TensorModel.Approx T bill) (ready : Ready s q bill)
      (p : Packet u) {e : Fin u.d → ℤ} (he : IsEdge e) :
    1 / (1e50 * u.P) ≤ T.digit q p e
  contradiction [FlagTheory.{1}] [EdgeCollision] {V B : Type} [Fintype V] {w : V → ℝ}
      {s : Site w B} {T : TensorModel s} {u : Param}
      {bill : ℚ → (B → ℝ) → ℝ} {q : V → Fin u.d → u.Γ}
      (approx : ShaPackB.TensorModel.Approx T bill) (ready : Ready s q bill) : False
end Assembly
end Conjectures.Bsd.ShaPackC

theorem Conjectures.Bsd.ClosureExportShaPackC (n : ℕ) : 37 ∣ n ^ 37 - n := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have hle : n ≤ n ^ 37 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 37 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
