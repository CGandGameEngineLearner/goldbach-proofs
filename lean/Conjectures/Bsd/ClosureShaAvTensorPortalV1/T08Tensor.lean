import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T06Tensor
import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T07Tensor
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.SF.Ops
open Conjectures.Bsd.ShaAvTensorV1.AR Filter Topology

structure PriceLaw {V X : Type*} [Fintype V] [Flags X]
    (w : V → ℝ) (meter : Meter X) (price : (V → X) → X) : Prop where
  zero : price 0 = 0
  lip (x y) : dist (price x) (price y) ≤ ∑ v, w v * dist (x v) (y v)
  mono : Monotone price
  cash (x : V → X) (r : V → ℝ) :
    price (fun v => shift (x v) (r v)) = shift (price x) (∑ v, w v * r v)
  trace (x) : len (price x) = ∑ v, w v * len (x v)
  act (x : V → X) (g : Gate) :
    price (fun v => meter.act g (x v)) = meter.act g (price x)
  diag (z : Chamber) : price (fun _ => meter.eval z) = meter.eval z

variable [FlagTheory.{1}]

structure Site {V : Type} [Fintype V] (w : V → ℝ) (B : Type) where
  w_pos : ∀ v, 0 < w v
  w_sum : ∑ v, w v = 1
  budget : B → ℝ
  budget_nonneg : ∀ b, 0 ≤ budget b
  L : Type 1
  [rankLat : RankLat L]
  total_one : total L = 1
  meter : Meter (F L)
  price : (V → F L) → F L
  aux : F L → F L

  law : PriceLaw w meter price
  
  price_inc {I J : Set ℕ} (h : Disjoint I J) (c d : V → Chamber)
      (hc : ∀ v, (c v).On I) (hd : ∀ v, (d v).On J) :
    size (price (meter.eval ∘ c)) ^ 2 ≤
      pair (price (fun v => cadd (meter.eval (c v)) (meter.eval (d v))))
        (price (meter.eval ∘ c))

  aux_act (x) (g : Gate) : aux (meter.act g x) = meter.act g (aux x)
  aux_size (x) : size (aux x) ≤ size x
  aux_asymptote (x) : Tendsto (fun t : ℝ => dil t⁻¹ (aux (dil t x))) atTop (𝓝 x)

instance {V : Type} [Fintype V] {w : V → ℝ} {B : Type} (s : Site w B) : RankLat s.L := s.rankLat

namespace Site
variable {V : Type} [Fintype V] {w : V → ℝ} {B : Type}
variable (s : Site w B)

abbrev X := F s.L

theorem normalized : rate s.X = 1 := (rate_F s.L).trans s.total_one

def atom (c : V → Chamber) : s.X := s.price (s.meter.eval ∘ c)

inductive Term (I : Set ℕ) : s.X → Prop
  | zero : Term I 0
  | atom (c : V → Chamber) (hc : ∀ v, (c v).On I) : Term I (s.atom c)
  | shift {x} : Term I x → (a : ℝ) → Term I (shift x a)
  | dil {x} : Term I x → (a : ℝ) → Term I (dil a x)
  | sup {x y} : Term I x → Term I y → Term I (x ⊔ y)
  | inf {x y} : Term I x → Term I y → Term I (x ⊓ y)

end Site
end Conjectures.Bsd.ShaAvTensorV1.SF.Ops
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.SF.Ops

open Conjectures.Bsd.ShaAvTensorV1.AR Filter Topology

variable [FlagTheory.{1}]
variable {V B : Type} [Fintype V] {w : V → ℝ}

structure Transfer (u : Filter ℕ) (s : ℕ → Site w B) (t : Site w B) where
  budget (b : B) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in u, t.budget b ≤ (s n).budget b + ε
  Rel : ((n : ℕ) → (s n).X) → t.X → Prop
  atom (c : V → Chamber) : Rel (fun n => (s n).atom c) (t.atom c)
  zero : Rel (fun _ => 0) 0
  shift {X x} : Rel X x → ∀ a, Rel (fun n => shift (X n) a) (shift x a)
  dil {X x} : Rel X x → ∀ a, Rel (fun n => dil a (X n)) (dil a x)

  sup {X x Y y} : Rel X x → Rel Y y → Rel (fun n => X n ⊔ Y n) (x ⊔ y)
  inf {X x Y y} : Rel X x → Rel Y y → Rel (fun n => X n ⊓ Y n) (x ⊓ y)
  trace {X x} : Rel X x → Tendsto (fun n => len (X n)) u (𝓝 (len x))
  size_limit {X x} : Rel X x → Tendsto (fun n => size (X n)) u (𝓝 (size x))

structure Comparison (s : Site w B) (t : Bool → Site w B)
    (l : s.X) (H : s.L) where
  wt : Bool → ℝ
  pos (i) : 0 < wt i
  sum_one : ∑ i, wt i = 1
  budget (b) : ∑ i, wt i * (t i).budget b ≤ s.budget b
  g (i : Bool) : s.X → (t i).X
  mono (i) : Monotone (g i)
  zero (i) : g i 0 = 0
  g_shift (i) (x) (a) : g i (shift x a) = shift (g i x) a
  g_dil (i) (x) (a) : g i (dil a x) = dil a (g i x)
  g_len (x) : ∑ i, wt i * len (g i x) = len x
  g_size (x) : ∑ i, wt i * size (g i x) ^ 2 = size x ^ 2
  conditional (x) : pair (indic H) x = len H * len (g true x)
  

  upper (x) (c : V → Chamber) :
    pair l x ≤ size l * √(∑ i, wt i * dist (g i x) ((t i).atom c) ^ 2)

def readdr (e : ℕ ↪ ℕ) (c : V → Chamber) : V → Chamber :=
  fun v => (c v).rename e

namespace Comparison

variable {s : Site w B} {t : Bool → Site w B} {l : s.X} {H : s.L}

def surplus (f : Comparison s t l H) (e : ℕ ↪ ℕ) (c : V → Chamber) : ℝ :=
  let x := s.atom (readdr e c)
  (∑ i, f.wt i * pair ((t i).atom c) (f.g i x)) - size x ^ 2

structure Main (f : Comparison s t l H) (e : ℕ ↪ ℕ) (d : V → Chamber) : Prop where
  lower (c : V → Chamber) :
    -pair l (s.atom (readdr e c)) ≤ f.surplus e c
  energy (c : V → Chamber) :
    size (s.price (fun v => cadd (s.meter.eval (readdr e c v)) (s.meter.eval (d v)))) ^ 2 ≤
      (∑ i, f.wt i * size ((t i).atom c) ^ 2) + size l ^ 2

structure Auxiliary (f : Comparison s t l H) (e : ℕ ↪ ℕ) (x : s.X) : Prop where
  lower (c : V → Chamber) :
    pair x (s.atom (readdr e c)) - pair l (s.atom (readdr e c)) ≤ f.surplus e c

end Comparison

structure Space {M : Type*} (s : M → Site w B) : Prop where
  compact :
    ∃ need : Set B, need.Countable ∧ ∀ m : ℕ → M,
      (∀ b ∈ need, ∃ C : ℝ, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
        (s (m n)).budget b ≤ C) →
      ∃ m' : M, Nonempty (Transfer (Filter.hyperfilter ℕ : Filter ℕ) (s ∘ m) (s m'))
  main (m : M) (e : ℕ ↪ ℕ) (d : V → Chamber)
      (hd : ∀ v, (d v).On (Set.range e)ᶜ) (r : ℝ) :
    let l := (s m).atom d
    ∃ m' : Bool → M, ∃ f : Comparison (s m) (s ∘ m') l (cut l r), f.Main e d
  auxiliary (m : M) (e : ℕ ↪ ℕ) (x : (s m).X)
      (hx : (s m).Term (Set.range e)ᶜ x) (r : ℝ) :
    let l := (s m).aux x
    ∃ m' : Bool → M, ∃ f : Comparison (s m) (s ∘ m') l (cut l r), f.Auxiliary e x

end Conjectures.Bsd.ShaAvTensorV1.SF.Ops
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF.Ops
open Conjectures.Bsd.ShaAvTensorV1.AR Filter Topology Set

lemma PriceLaw.cont {V X : Type*} [Fintype V] [Flags X] {w : V → ℝ} {meter : Meter X}
    {p : (V → X) → X} (hp : PriceLaw w meter p) : Continuous p := by
  refine continuous_iff_continuousAt.mpr (fun x => tendsto_iff_dist_tendsto_zero.mpr ?_)
  refine squeeze_zero (fun y => dist_nonneg) (fun y => hp.lip y x) ?_
  have hc : Continuous (fun y : V → X => ∑ v, w v * dist (y v) (x v)) := by fun_prop
  simpa using hc.tendsto x

variable {A D : Set ℕ}

def addresses {V : Type*} [Fintype V] (c : V → Chamber) : Finset ℕ :=
  Finset.univ.biUnion fun v => (c v).bits

lemma addresses_subset {V : Type*} [Fintype V] (c : V → Chamber) :
    ↑(addresses c) ⊆ A ↔ ∀ v, (c v).On A := by
  simp [addresses, Chamber.on_iff]

lemma on_addresses {V : Type*} [Fintype V] (c : V → Chamber) :
    ∀ v, (c v).On (addresses c) :=
  (addresses_subset c).mp (Subset.refl _)

lemma chamber_finite {V : Type*} [Fintype V] {c : V → Chamber} (hc : ∀ v, (c v).On A) :
    ∃ A' : Set ℕ, A'.Finite ∧ A' ⊆ A ∧ ∀ v, (c v).On A' :=
  ⟨_, Finset.finite_toSet _, (addresses_subset c).mpr hc, on_addresses c⟩

namespace Site

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
variable (s : Site w B)

lemma price_continuous : Continuous s.price := s.law.cont

lemma len_atom (c : V → Chamber) : len (s.atom c) = 0 := by
  simp [atom, s.law.trace, Meter.len_eval]

lemma act_atom {c d : V → Chamber} {g : Gate}
    (h : ∀ v, s.meter.act g (s.meter.eval (c v)) = s.meter.eval (d v)) :
    s.meter.act g (s.atom c) = s.atom d := by
  rw [atom, ← s.law.act]
  exact congrArg s.price (funext h)

namespace Term
variable {s} {x : s.X}

lemma fixed (hx : s.Term A x) {g : Gate} (hg : g.On D) (h : Disjoint D A) :
    s.meter.act g x = x := by
  unfold Meter.act
  induction hx with
  | zero => exact gateAct_zero _ _
  | atom _ hc => exact s.act_atom (fun v => s.meter.act_eval_disjoint hg (hc v) h)
  | shift _ _ ih => rw [gateAct_shift, ih]
  | dil _ _ ih => rw [gateAct_dil, ih]
  | sup _ _ ih ik => rw [gateAct_sup, ih, ik]
  | inf _ _ ih ik => rw [gateAct_inf, ih, ik]

lemma mono (hx : s.Term A x) (h : A ⊆ D) : s.Term D x := by
  induction hx with
  | zero => exact zero
  | atom c hc => exact atom c (fun v => (hc v).mono h)
  | shift _ _ ih => exact ih.shift _
  | dil _ _ ih => exact ih.dil _
  | sup _ _ ih ik => exact ih.sup ik
  | inf _ _ ih ik => exact ih.inf ik

lemma finite (hx : s.Term A x) : ∃ C : Set ℕ, C.Finite ∧ C ⊆ A ∧ s.Term C x := by
  induction hx with
  | zero => exact ⟨_, finite_empty, empty_subset _, zero⟩
  | atom c hc =>
    obtain ⟨C, cf, ca, on⟩ := chamber_finite hc
    exact ⟨C, cf, ca, atom c on⟩
  | shift _ _ ih =>
    obtain ⟨C, cf, ca, h⟩ := ih
    exact ⟨C, cf, ca, h.shift _⟩
  | dil _ _ ih =>
    obtain ⟨C, cf, ca, h⟩ := ih
    exact ⟨C, cf, ca, h.dil _⟩
  | sup _ _ ih ik =>
    obtain ⟨C, cf, ca, h⟩ := ih
    obtain ⟨D, df, da, k⟩ := ik
    exact ⟨_, cf.union df, union_subset ca da,
      (h.mono subset_union_left).sup (k.mono subset_union_right)⟩
  | inf _ _ ih ik =>
    obtain ⟨C, cf, ca, h⟩ := ih
    obtain ⟨D, df, da, k⟩ := ik
    exact ⟨_, cf.union df, union_subset ca da,
      (h.mono subset_union_left).inf (k.mono subset_union_right)⟩

end Term
end Site
end Conjectures.Bsd.ShaAvTensorV1.SF.Ops
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF
open Conjectures.Bsd.ShaAvTensorV1.AR

universe u

structure BlockSystem (L : Type u) [RankLat L] where
  total_eq : total L = 1
  lattice : Set ℕ → CompleteSublattice L
  mono : Monotone lattice
  indep {A B : Set ℕ} (h : Disjoint A B) {x y : L} (hx : x ∈ lattice A) (hy : y ∈ lattice B) :
    len (x ⊓ y) = len x * len y

namespace BlockSystem

variable [FlagTheory.{u}] {L : Type u} [RankLat L] (S : BlockSystem L)

abbrev On (A : Set ℕ) (x : F L) : Prop := Lives (S.lattice A) x

lemma On.mono {S : BlockSystem L} {A B : Set ℕ} (h : A ⊆ B) {x : F L} (hx : S.On A x) :
    S.On B x := fun t => S.mono h (hx t)

lemma on_indic {A : Set ℕ} {x : L} : S.On A (indic x) ↔ x ∈ S.lattice A := lives_indic

lemma on_closed (A : Set ℕ) : IsClosed {x | S.On A x} := lives_closed_F _

lemma on_zero (A : Set ℕ) : S.On A 0 := lives_zero _

lemma on_anchor (A : Set ℕ) (s : ℝ) : S.On A (anchor s) := lives_anchor _ _

namespace On
variable {S} {A : Set ℕ} {x y : F L}

lemma shift (hx : S.On A x) (s : ℝ) : S.On A (shift x s) := Lives.shift hx s

lemma dil (hx : S.On A x) (s : ℝ) : S.On A (dil s x) := Lives.dil hx s

lemma inf (hx : S.On A x) (hy : S.On A y) : S.On A (x ⊓ y) := Lives.inf hx hy

lemma sup (hx : S.On A x) (hy : S.On A y) : S.On A (x ⊔ y) := Lives.sup hx hy

lemma cadd (hx : S.On A x) (hy : S.On A y) : S.On A (cadd x y) := Lives.cadd hx hy

lemma chord (hx : S.On A x) (hy : S.On A y) (t) : S.On A (chord x y t) := Lives.chord hx hy t

end On
end BlockSystem
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

open Conjectures.Bsd.ShaAvTensorV1.AR MeasureTheory

namespace BlockSystem

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L] (S : BlockSystem L)

include S in
lemma normalized : rate (F L) = 1 := (rate_F L).trans S.total_eq

variable {A B : Set ℕ} {x x' y y' : F L}

lemma pair_eq (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y) :
    pair x y = len x * len y :=
  pair_eq_prod₂ S.normalized x y fun _ _ => S.indep h (hx _) (hy _)

lemma rotates (h : Disjoint A B) (hx : S.On A x) (hx' : S.On A x') (hy : S.On B y) :
    Rotates x x' y := by
  rw [Rotates, S.pair_eq h (hx.cadd hx') hy, S.pair_eq h hx hy, S.pair_eq h hx' hy, len_cadd, add_mul]

lemma rotates_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    Rotates (cadd x y) x' y' := by
  rw [Rotates, move_cadd (S.rotates h hx hx' hy),
    (S.rotates h.symm hy hy' (hx.cadd hx')).cycle.cycle, S.rotates h hx hx' hy',
    (S.rotates h.symm hy hy' hx).cycle.cycle]
  ring

lemma interchange (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    cadd (cadd x y) (cadd x' y') = cadd (cadd x x') (cadd y y') := by
  rw [← (S.rotates_rect h hx hy hx' hy').assoc, move_cadd (S.rotates h hx hx' hy),
    (S.rotates h.symm hy hy' (hx.cadd hx')).cycle.cycle.assoc]

lemma pair_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    pair (cadd x y) (cadd x' y') =
      pair x x' + pair y y' + len x * len y' + len y * len x' := by
  rw [pair_comm, (S.rotates_rect h hx hy hx' hy').cycle,
    pair_comm x', pair_comm y', (S.rotates h hx' hx hy).cycle,
    (S.rotates h.symm hy hy' hx).cycle.cycle, S.pair_eq h hx hy', S.pair_eq h.symm hy hx']
  ring

lemma pair_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y')
    (hx0 : len x = 0) (hy0 : len y = 0) :
    pair (cadd x y) (cadd x' y') = pair x x' + pair y y' := by
  rw [S.pair_rect h hx hy hx' hy', hx0, hy0]
  ring

lemma dist_sq_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y')
    (hxx' : len x = len x') :
    dist (cadd x y) (cadd x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [dist_sq_eq, dist_sq_eq, dist_sq_eq,
    S.pair_rect h hx hy hx' hy', size_sq_cadd, size_sq_cadd,
    S.pair_eq h hx hy, S.pair_eq h hx' hy', hxx']
  ring

lemma chord_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') (t) :
    chord (cadd x y) (cadd x' y') t = cadd (chord x x' t) (chord y y' t) := by
  rw [chord_eq_cadd, chord_eq_cadd, chord_eq_cadd, dil_cadd, dil_cadd]
  exact S.interchange h (hx.dil _) (hy.dil _) (hx'.dil _) (hy'.dil _)

lemma flat (h : Disjoint A B) {X Y : Set (F L)} (hX : ConeFlat X) (hY : ConeFlat Y) :
    ∃ Z : Set (F L), MaxFlat Z ∧
      (∀ x ∈ X, S.On A x → x ∈ Z) ∧
      (∀ y ∈ Y, S.On B y → y ∈ Z) := by
  let Z := {z | ∃ x ∈ X, S.On A x ∧ ∃ y ∈ Y, S.On B y ∧ cadd x y = z}
  suffices ConeFlat Z by
    obtain ⟨T, incl, hT⟩ := this.exists_max
    exact ⟨T, hT,
      fun x fx hx => incl ⟨x, fx, hx, 0, hY.zero_mem, S.on_zero B, cadd_zero _⟩,
      fun y fy hy => incl ⟨0, hX.zero_mem, S.on_zero A, y, fy, hy, zero_cadd _⟩⟩
  constructor
  · exact ⟨0, hX.zero_mem, S.on_zero A, 0, hY.zero_mem, S.on_zero B, cadd_zero _⟩
  · rintro _ ⟨x, fx, hx, y, fy, hy, rfl⟩ t
    rw [dil_cadd]
    exact ⟨_, hX.dil_mem fx t, hx.dil _, _, hY.dil_mem fy t, hy.dil _, rfl⟩
  · rintro _ _ ⟨x, fx, hx, y, fy, hy, rfl⟩ ⟨x', fx', hx', y', fy', hy', rfl⟩
    rw [S.interchange h hx hy hx' hy']
    exact ⟨_, hX.cadd_mem fx fx', hx.cadd hx', _, hY.cadd_mem fy fy', hy.cadd hy', rfl⟩
  · rintro _ _ _ ⟨x, fx, hx, y, fy, hy, rfl⟩ ⟨x', fx', hx', y', fy', hy', rfl⟩
      ⟨u, fu, hu, v, fv, hv, rfl⟩
    rw [S.interchange h hx hy hx' hy', S.pair_rect h (hx.cadd hx') (hy.cadd hy') hu hv,
      S.pair_rect h hx hy hu hv, S.pair_rect h hx' hy' hu hv,
      hX.linear fx fx' fu, hY.linear fy fy' fv, len_cadd, len_cadd]
    ring

lemma flat_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    ∃ Z : Set (F L), MaxFlat Z ∧ x ∈ Z ∧ y ∈ Z ∧ x' ∈ Z ∧ y' ∈ Z := by
  obtain ⟨_, hX, fx, fx'⟩ := exists_maxFlat_pair x x'
  obtain ⟨_, hY, fy, fy'⟩ := exists_maxFlat_pair y y'
  obtain ⟨Z, hZ, xz, yz⟩ := S.flat h hX.flat hY.flat
  exact ⟨Z, hZ, xz _ fx hx, yz _ fy hy, xz _ fx' hx', yz _ fy' hy'⟩

end BlockSystem
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
open Conjectures.Bsd.ShaAvTensorV1.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

open Set hiding pair_comm

variable {A D : Set ℕ}

def Both (s : Site w B) (x y : V → s.X) : Prop :=
  pair (s.price y) (s.price x) = 0 ∧
    s.price (fun v => cadd (x v) (y v)) = cadd (s.price x) (s.price y)

def Good (s : Site w B) (c : V → Chamber) : Prop :=
  ∀ (e : ℕ ↪ ℕ) (d : V → Chamber), (∀ v, (d v).On (range e)ᶜ) →
    Both s (s.meter.eval ∘ readdr e c) (s.meter.eval ∘ d)

omit [FlagTheory.{1}] in
lemma embedding_into (ha : A.Infinite) : ∃ f : ℕ ↪ ℕ, range f ⊆ A := by
  exact ⟨(ha.natEmbedding _).trans (.subtype _), range_subset_iff.mpr fun n => (ha.natEmbedding _ n).2⟩

variable {s : Site w B} {c : V → Chamber} (good : Good s c)
variable (e : ℕ ↪ ℕ) (y : s.X) (hy : ∀ g : Gate, g.On (range e) → s.meter.act g y = y)
include good hy

private lemma copies (n : ℕ) :
    let x := s.atom (readdr e c)
    ∃ d, size (s.atom d) ^ 2 = n * size x ^ 2 ∧ n * pair x y ≤ pair (s.atom d) y := by
  intro x
  induction n with
  | zero =>
    refine ⟨fun _ => ⟨1, 0⟩, ?_⟩
    simp [Site.atom, Function.comp_def, Meter.eval_zero, ← Pi.zero_def, s.law.zero, size_zero, pair_zero_left]
  | succ n ih =>
    obtain ⟨d, energy, gain⟩ := ih
    obtain ⟨f, hf⟩ := embedding_into
      ((infinite_range_of_injective e.injective).sdiff (addresses d).finite_toSet)
    let b := readdr f c
    have hd : ∀ v, (d v).On (range f)ᶜ :=
      (addresses_subset d).mp (fun _ i j => (hf j).2 i)
    obtain ⟨zero, eq⟩ := good f d hd
    change pair (s.atom d) (s.atom b) = 0 at zero
    let k := fun v => (b v).combine (d v)
    have sum : s.atom k = cadd (s.atom d) (s.atom b) :=
      (congrArg s.price (funext fun v => s.meter.eval_combine
        ((c v).rename_range f) (hd v) disjoint_compl_right)).trans (eq.trans (cadd_comm ..))
    obtain ⟨g, support, move⟩ := s.meter.realize_rename e f (addresses c)
    have X : s.meter.act g x = s.atom b :=
      s.act_atom (fun v => move _ (on_addresses c v))
    have Y := hy g (support.mono (union_subset (image_subset_range _ _)
      ((image_subset_range _ _).trans (fun _ i => (hf i).1))))
    refine ⟨k, ?_, ?_⟩
    · rw [sum, size_sq_cadd, zero, energy, ← X, size_gateAct, Nat.cast_succ]; ring
    · have same : pair x y = pair (s.atom b) y :=
        (pair_gateAct s.meter.action g x y).symm.trans (congrArg₂ pair X Y)
      rw [sum, Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add gain same.le).trans (pair_cadd ..)

lemma Good.center : pair y (s.atom (readdr e c)) ≤ 0 := by
  rw [pair_comm]
  set x := s.atom (readdr e c)
  by_contra! h
  have p : 0 < pair x y ^ 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (size x ^ 2 * size y ^ 2 / pair x y ^ 2)
  have pos : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  obtain ⟨d, energy, gain⟩ := copies good e y hy n
  change _ = _ * size x ^ 2 at energy
  change _ * pair x y ≤ _ at gain
  have sq := pow_le_pow_left₀ (by positivity) (gain.trans (pair_le _ _)) 2
  rw [mul_pow, mul_pow, energy] at sq
  linarith only [sq, mul_lt_mul_of_pos_left ((div_lt_iff₀ p).mp hn) pos]

end Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF.Ops.Comparison
open Conjectures.Bsd.ShaAvTensorV1.AR

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

variable {s : Site w B} {t : Bool → Site w B} {l : s.X} {H : s.L}
variable (f : Comparison s t l H)

lemma avg_const (c : ℝ) : ∑ i, f.wt i * c = c := by
  rw [← Finset.sum_mul, f.sum_one, one_mul]

lemma avg_mono {a b : Bool → ℝ} (h : ∀ i, a i ≤ b i) :
    ∑ i, f.wt i * a i ≤ ∑ i, f.wt i * b i :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (f.pos i).le

lemma eq_of_avg {a b : Bool → ℝ} (h : ∀ i, a i ≤ b i)
    (he : ∑ i, f.wt i * a i = ∑ i, f.wt i * b i) (i) : a i = b i :=
  mul_left_cancel₀ (f.pos i).ne' ((Finset.sum_eq_sum_iff_of_le
    (fun i _ => mul_le_mul_of_nonneg_left (h i) (f.pos i).le)).mp he i (Finset.mem_univ _))

lemma match_len {x : s.X} {y : ∀ i, (t i).X}
    (le : ∀ i, f.g i x ≤ y i) (max : ∀ i, len (y i) ≤ len x) (i) :
    len (y i) = len x ∧ f.g i x = y i := by
  have eq := f.eq_of_avg (fun j => (len_mono (le j)).trans (max j))
    ((f.g_len x).trans (f.avg_const _).symm) i
  exact ⟨(max i).antisymm (eq.ge.trans (len_mono (le i))),
    eq_of_len_eq (le i) ((len_mono (le i)).antisymm ((max i).trans eq.ge))⟩

lemma match_neg {x : s.X} {y : ∀ i, (t i).X}
    (le : ∀ i, y i ≤ f.g i x) (max : ∀ i, len x ≤ len (y i)) (i) :
    len (y i) = len x ∧ f.g i x = y i := by
  have eq := f.eq_of_avg (fun j => (max j).trans (len_mono (le j)))
    ((f.avg_const _).trans (f.g_len x).symm) i
  exact ⟨((len_mono (le i)).trans eq.ge).antisymm (max i),
    (eq_of_len_eq (le i) ((len_mono (le i)).antisymm (eq.ge.trans (max i)))).symm⟩

variable (e : ℕ ↪ ℕ) (c : V → Chamber)

def avgEnergy (c : V → Chamber) : ℝ :=
  ∑ i, f.wt i * size ((t i).atom c) ^ 2

def rms : ℝ :=
  √(∑ i, f.wt i * dist (f.g i (s.atom (readdr e c))) ((t i).atom c) ^ 2)

lemma rms_sq : f.rms e c ^ 2 =
    ∑ i, f.wt i * dist (f.g i (s.atom (readdr e c))) ((t i).atom c) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (f.pos i).le (sq_nonneg _))

lemma polarization :
    f.rms e c ^ 2 + 2 * f.surplus e c =
      f.avgEnergy c - size (s.atom (readdr e c)) ^ 2 := by
  let x := s.atom (readdr e c)
  have pol (i) :
      f.wt i * dist (f.g i x) ((t i).atom c) ^ 2 =
        f.wt i * size (f.g i x) ^ 2 + f.wt i * size ((t i).atom c) ^ 2 -
          2 * (f.wt i * pair ((t i).atom c) (f.g i x)) := by
    rw [dist_comm, dist_sq_eq]; ring
  simp only [rms_sq, surplus, avgEnergy, ← show x = s.atom (readdr e c) from rfl, pol,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, f.g_size, ← Finset.mul_sum]
  ring

variable {e c}

lemma avgEnergy_le
    (max : ∀ i, size ((t i).atom c) ^ 2 ≤ size (s.atom (readdr e c)) ^ 2) :
    f.avgEnergy c ≤ size (s.atom (readdr e c)) ^ 2 :=
  (f.avg_mono max).trans (f.avg_const _).le

lemma match_atom
    (max : ∀ i, size ((t i).atom c) ^ 2 ≤ size (s.atom (readdr e c)) ^ 2)
    (nn : 0 ≤ f.surplus e c) (i) :
    size ((t i).atom c) ^ 2 = size (s.atom (readdr e c)) ^ 2 ∧
      f.g i (s.atom (readdr e c)) = (t i).atom c := by
  have p := f.polarization e c
  have b := f.avgEnergy_le max
  have n := sq_nonneg (f.rms e c)
  constructor
  · refine f.eq_of_avg max ?_ i
    rw [f.avg_const, ← avgEnergy]
    linarith
  · apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    refine (f.eq_of_avg (fun j => sq_nonneg (dist (f.g j (s.atom (readdr e c))) ((t j).atom c))) ?_ i).symm
    rw [f.avg_const, ← f.rms_sq]
    linarith

lemma surplus_nonpos (h : f.avgEnergy c ≤ size (s.atom (readdr e c)) ^ 2) :
    f.surplus e c ≤ 0 := by linarith [f.polarization e c, sq_nonneg (f.rms e c)]

lemma auxiliary_estimate {x : s.X} (ha : f.Auxiliary e x)
    (h : f.avgEnergy c ≤ size (s.atom (readdr e c)) ^ 2) :
    pair x (s.atom (readdr e c)) ≤ size l ^ 2 / 2 := by
  have up : pair l (s.atom (readdr e c)) ≤ size l * f.rms e c := f.upper _ c
  linarith [ha.lower c, f.polarization e c, sq_nonneg (size l - f.rms e c)]

end Conjectures.Bsd.ShaAvTensorV1.SF.Ops.Comparison
end
end
end

section

section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

variable {B : Type*}

structure IsFee (f : (B → ℝ) → ℝ) : Prop where
  cont : Continuous f
  mono : Monotone f
  concave : ConcaveOn ℝ Set.univ f
  at_zero : 0 ≤ f 0

namespace IsFee
variable {f g : (B → ℝ) → ℝ}

lemma nonneg (hf : IsFee f) {x} (hx : 0 ≤ x) : 0 ≤ f x :=
  hf.at_zero.trans (hf.mono hx)

lemma proj (b : B) : IsFee (fun x => x b) where
  cont := continuous_apply b
  mono _ _ h := h b
  concave := ⟨convex_univ, by intros; rfl⟩
  at_zero := le_rfl

lemma const {k : ℝ} (hk : 0 ≤ k) : IsFee (fun _ : B → ℝ => k) where
  cont := continuous_const
  mono := monotone_const
  concave := concaveOn_const _ convex_univ
  at_zero := hk

lemma add (hf : IsFee f) (hg : IsFee g) : IsFee (fun x => f x + g x) where
  cont := hf.cont.add hg.cont
  mono := hf.mono.add hg.mono
  concave := hf.concave.add hg.concave
  at_zero := add_nonneg hf.at_zero hg.at_zero

lemma const_mul (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => k * f x) where
  cont := continuous_const.mul hf.cont
  mono _ _ h := mul_le_mul_of_nonneg_left (hf.mono h) hk
  concave := hf.concave.smul hk
  at_zero := mul_nonneg hk hf.at_zero

lemma mul_const (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => f x * k) := by
  simpa only [mul_comm k] using hf.const_mul hk

lemma div_const (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => f x / k) := by
  simpa only [div_eq_mul_inv] using hf.mul_const (inv_nonneg.mpr hk)

lemma sum {ι : Type*} {h : ι → (B → ℝ) → ℝ} {s : Finset ι}
    (hh : ∀ i ∈ s, IsFee (h i)) : IsFee (fun x => ∑ i ∈ s, h i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const le_rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hh i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hh _ (Finset.mem_insert_of_mem hj)))

end IsFee
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF.Tensor

open Filter Topology
variable {B M : Type*}

structure Exposure (b : M → B → ℝ) (g : ℕ → (B → ℝ) → ℝ) (need : Set B) where
  K : ℕ → (B → ℝ) → ℝ
  fee : ∀ n, IsFee (K n)
  mono (m) : Monotone (fun n => K n (b m))
  lower : ℕ → ℝ
  goal : ℝ
  bound (n m) : lower n ≤ K n (b m)
  limit : Tendsto lower atTop (𝓝 goal)
  approx (n) {c} : goal < c → ∃ m, K n (b m) < c
  control : ∀ i ∈ need, ∃ n, ∃ C : ℝ, ∀ m, K n (b m) ≤ goal + 1 → b m i ≤ C
  often (m) : (∀ n, K n (b m) ≤ goal) → ∃ᶠ n in atTop, g n (b m) ≤ 2

namespace Simons

structure Problem (M B : Type*) where
  b : M → B → ℝ
  nn : ∀ m, 0 ≤ b m
  cheap : M
  g : ℕ → (B → ℝ) → ℝ
  fee : ∀ n, IsFee (g n)
  bound : ∀ n, g n (b cheap) ≤ 1
  p : ℕ → (B → ℝ) → ℝ
  test : ∀ n, IsFee (p n)

namespace Problem
variable (P : Problem M B)

structure Cand (n : ℕ) (f : (B → ℝ) → ℝ) : Prop where
  fee : IsFee f
  bound : f (P.b P.cheap) ≤ 5/4
  control : ∃ c : ℝ, 0 < c ∧ ∀ m, c * P.p n (P.b m) ≤ f (P.b m)
  catch_all : ∀ m, (∀ k ≥ n, 2 ≤ P.g k (P.b m)) → 2 ≤ f (P.b m)

lemma candidate (n) : Nonempty {f | P.Cand n f} := by
  let x := P.p n (P.b P.cheap)
  have hx : 0 ≤ x := (P.test n).nonneg (P.nn _)
  let c := 1 / (4 * (x + 1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨(⟨fun y => P.g n y + c * P.p n y, ?_⟩)⟩
  constructor
  · exact (P.fee n).add ((P.test n).const_mul hc.le)
  · have : c * x ≤ 1/4 := by
      dsimp [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    dsimp [x] at this ⊢
    linarith [P.bound n]
  · exact ⟨c, hc, fun m => le_add_of_nonneg_left ((P.fee n).nonneg (P.nn m))⟩
  · intro m hm
    exact (hm n le_rfl).trans (le_add_of_nonneg_right
      (mul_nonneg hc.le ((P.test n).nonneg (P.nn m))))

lemma Cand.mix {P : Problem M B} {n f f'} (h : P.Cand n f) (h' : P.Cand (n+1) f') :
    P.Cand n (fun x => 8/9 * f x + 1/9 * f' x) where
  fee := (h.fee.const_mul (by norm_num)).add (h'.fee.const_mul (by norm_num))
  bound := by linarith [h.bound, h'.bound]
  control := by
    obtain ⟨c, hc, hcn⟩ := h.control
    refine ⟨8/9 * c, by positivity, fun m => ?_⟩
    linarith [hcn m, h'.fee.nonneg (P.nn m)]
  catch_all m hm := by
    linarith [h.catch_all m hm, h'.catch_all m (fun k hk => hm k (by omega))]

def low (k : (B → ℝ) → ℝ) := ⨅ m, k (P.b m)

lemma low_le {k} (hk : IsFee k) (m) : P.low k ≤ k (P.b m) :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr (fun i => hk.nonneg (P.nn i))⟩ m

lemma le_low {k r} (h : ∀ m, r ≤ k (P.b m)) : r ≤ P.low k :=
  have := Nonempty.intro P.cheap
  le_ciInf h

def weight (n : ℕ) : ℝ := (1/8)^n
lemma weight_pos (n) : 0 < weight n := by unfold weight; positivity
lemma weight_succ (n) : weight (n+1) = weight n * (1/8) := pow_succ _ _

def err (n : ℕ) : ℝ := weight n * (1/2)^n / 72

def step (n : ℕ) (k f : (B → ℝ) → ℝ) (x : B → ℝ) : ℝ := k x + weight n * f x

lemma step_fee {n} {k f : (B → ℝ) → ℝ} (hk : IsFee k) (hf : IsFee f) :
    IsFee (step n k f) :=
  hk.add (hf.const_mul (weight_pos n).le)

lemma exists_opt (n) (k : (B → ℝ) → ℝ) :
    ∃ f, P.Cand n f ∧ (IsFee k → ∀ f', P.Cand n f' →
      P.low (step n k f') ≤ P.low (step n k f) + err n) := by
  let v (f : {f | P.Cand n f}) := P.low (step n k f)
  have := P.candidate n
  have : 0 < err n := by have := weight_pos n; unfold err; positivity
  obtain ⟨f, h⟩ := exists_lt_of_lt_ciSup (sub_lt_self (iSup v) this)
  refine ⟨f, f.2, fun hk f' hf' => le_trans (le_ciSup (f := v) ?_ ⟨_, hf'⟩) (by
    exact (sub_lt_iff_lt_add.mp h).le)⟩
  use k (P.b P.cheap) + weight n * (5/4)
  rintro _ ⟨⟨j, hj⟩, rfl⟩
  apply (P.low_le (step_fee hk hj.fee) P.cheap).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hj.bound (weight_pos n).le)

def K : ℕ → (B → ℝ) → ℝ
  | 0 => fun _ => 0
  | n+1 => step n (K n) (P.exists_opt n (K n)).choose

def pick (n) := (P.exists_opt n (P.K n)).choose

lemma recK (n x) : P.K (n+1) x = P.K n x + weight n * P.pick n x := rfl

lemma cand (n) : P.Cand n (P.pick n) := (P.exists_opt n _).choose_spec.1

lemma K_fee (n) : IsFee (P.K n) := by
  induction n with
  | zero => exact IsFee.const le_rfl
  | succ n ih => exact step_fee ih (P.cand n).fee

lemma mono (m) : Monotone (fun n => P.K n (P.b m)) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [P.recK]
  exact le_add_of_nonneg_right (mul_nonneg (weight_pos _).le ((P.cand n).fee.nonneg (P.nn m)))

def F (n) := P.low (P.K n)

lemma floor (n m) : P.F n ≤ P.K n (P.b m) := P.low_le (P.K_fee n) _

lemma monoF : Monotone P.F := fun i _ h =>
  P.le_low (fun m => (P.floor i m).trans (P.mono m h))

lemma opt {n f} (h : P.Cand n f) :
    P.low (step n (P.K n) f) ≤ P.F (n+1) + err n :=
  (P.exists_opt n _).choose_spec.2 (P.K_fee n) _ h

lemma increment (n) :
    P.F (n+1) - P.F n ≤ weight n * (3/2 - (1/2)^n / 4) := by
  induction n with
  | zero =>
    have a : 0 ≤ P.F 0 := P.le_low (fun _ => le_refl (0 : ℝ))
    have b := P.floor (0+1) P.cheap
    rw [P.recK] at b
    norm_num [K, weight] at b ⊢
    linarith [(P.cand 0).bound]
  | succ n ih =>
    have comparison :
        8/9 * P.F (n+1+1) + 1/9 * P.F n ≤ P.F (n+1) + err n := by
      apply le_trans _ (P.opt ((P.cand n).mix (P.cand (n+1))))
      refine P.le_low fun m => ?_
      have e := P.floor (n+1+1) m
      rw [P.recK, P.recK, weight_succ] at e
      unfold step
      linarith only [e, P.floor n m]
    rw [weight_succ, pow_succ]
    unfold err at comparison
    linarith only [ih, comparison]

lemma tail (n k) : P.F k ≤ P.F n + weight n * (7/4) := by
  have h : Antitone (fun n => P.F n + weight n * (7/4)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    rw [weight_succ]
    linarith [P.increment n, weight_pos n,
      mul_pos (weight_pos n) (show 0 < (1/2 : ℝ)^n by positivity)]
  apply le_trans (P.monoF (le_max_right n k))
  apply le_trans _ (h (le_max_left n k))
  exact le_add_of_nonneg_right (mul_nonneg (weight_pos _).le (by norm_num))

lemma bdd : BddAbove (Set.range P.F) := ⟨_, Set.forall_mem_range.mpr (P.tail 0)⟩

def exposure (need : Set B) (hp : ∀ i ∈ need, ∃ n, P.p n = (fun x => x i)) :
    Exposure P.b P.g need where
  K := P.K
  fee := P.K_fee
  mono := P.mono
  lower := P.F
  goal := iSup P.F
  bound := P.floor
  limit := tendsto_atTop_ciSup P.monoF P.bdd
  approx n _ hc :=
    have := Nonempty.intro P.cheap
    exists_lt_of_ciInf_lt ((le_ciSup P.bdd n).trans_lt hc)
  control i hi := by
    obtain ⟨n, hn⟩ := hp i hi
    obtain ⟨c, hc, hc'⟩ := (P.cand n).control
    rw [hn] at hc'
    refine ⟨n+1, (iSup P.F + 1 - P.F n) / (weight n * c), fun m hm => ?_⟩
    rw [P.recK] at hm
    rw [le_div_iff₀ (mul_pos (weight_pos n) hc)]
    linarith only [hm, P.floor n m, mul_le_mul_of_nonneg_left (hc' m) (weight_pos n).le]
  often m hm := by
    refine frequently_atTop.2 fun n => ?_
    by_contra! h
    have high := (P.cand n).catch_all m (fun k hk => (h k hk).le)
    have low := (hm (n+1)).trans (ciSup_le (P.tail n))
    rw [P.recK] at low
    nlinarith [P.floor n m, weight_pos n]

end Problem
end Simons

lemma exists_exposure {b : M → B → ℝ} (nn : ∀ m, 0 ≤ b m) {g} (fee : ∀ n, IsFee (g n))
    (init : ∃ m, ∀ n, g n (b m) ≤ 1) {need : Set B} (count : need.Countable) :
    Nonempty (Exposure b g need) := by
  obtain ⟨o, ho⟩ := init
  rcases need.eq_empty_or_nonempty with e|ne
  · let P : Simons.Problem M B := ⟨b, nn, o, g, fee, ho, _, fun _ => IsFee.const le_rfl⟩
    subst need
    exact ⟨P.exposure _ (fun _ h => h.elim)⟩
  · obtain ⟨a, rfl⟩ := count.exists_eq_range ne
    let P : Simons.Problem M B := ⟨b, nn, o, g, fee, ho, _, fun n => IsFee.proj (a n)⟩
    refine ⟨P.exposure _ ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨n, rfl⟩

end Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
end
end
end

section

section

namespace Conjectures.Bsd.ShaAvTensorV1.SF.Tensor

open Filter Topology

lemma exists_lex_max {A : Set (ℕ → ℝ)} (c : IsCompact A) (ne : A.Nonempty) :
    ∃ x ∈ A, ∀ n, ∀ y ∈ A, (∀ k < n, y k = x k) → y n ≤ x n := by
  let K : ℕ → Set (ℕ → ℝ) :=
    Nat.rec A (fun n S => S ∩ ⋂ y ∈ S, {x | y n ≤ x n})
  have step (n x) : x ∈ K (n+1) ↔ x ∈ K n ∧ ∀ y ∈ K n, y n ≤ x n := by
    rw [show K (n+1) = K n ∩ ⋂ y ∈ K n, {z | y n ≤ z n} from rfl]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  have kc (n) : IsCompact (K n) := by
    induction n with
    | zero => exact c
    | succ n ih =>
      apply ih.inter_right
      exact isClosed_iInter (fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply n))
  have kne (n) : (K n).Nonempty := by
    induction n with
    | zero => exact ne
    | succ n ih =>
      obtain ⟨x, hx, max⟩ := (kc n).exists_isMaxOn ih (continuous_apply n).continuousOn
      exact ⟨x, (step n x).mpr ⟨hx, fun _ hy => max hy⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun _ _ h => h.1) kne c (fun n => (kc n).isClosed)
  rw [Set.mem_iInter] at hx
  have mx (n) := ((step n x).mp (hx (n+1))).2
  refine ⟨x, hx 0, fun n y hy e => mx n y ?_⟩
  induction n with
  | zero => exact hy
  | succ n ih =>
    rw [step]
    exact ⟨ih (fun k hk => e k (by omega)), fun z hz => (mx _ z hz).trans_eq (e n (by omega)).symm⟩

noncomputable abbrev ultra : Filter ℕ := hyperfilter ℕ

lemma ultra_le : ultra ≤ atTop := Nat.hyperfilter_le_atTop

lemma optimize {M : Type*} {A : Set M} (ne : A.Nonempty) (score : M → ℕ → ℝ)
    (c : ∀ u : ℕ → M, (∀ k, u k ∈ A) → ∃ x ∈ A, ∀ n,
      Tendsto (fun k => score (u k) n) ultra (𝓝 (score x n))) :
    ∃ x ∈ A, ∀ n, ∀ y ∈ A, (∀ k < n, score y k = score x k) → score y n ≤ score x n := by
  have hc : IsCompact (score '' A) := by
    apply IsSeqCompact.isCompact
    intro v hv
    choose u hu eq using hv
    have : score ∘ u = v := funext eq
    subst v
    obtain ⟨x, hx, h⟩ := c u hu
    have lim : Tendsto (score ∘ u) ultra (𝓝 (score x)) := tendsto_pi_nhds.mpr h
    exact ⟨_, ⟨_, hx, rfl⟩, (lim.mapClusterPt.mono ultra_le).tendsto_subseq⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, max⟩ := exists_lex_max hc (ne.image _)
  exact ⟨x, hx, fun n y hy => max n _ ⟨y, hy, rfl⟩⟩

end Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
open Conjectures.Bsd.ShaAvTensorV1.AR Ops Filter Topology

def Before (x y : ℕ → ℝ) : Prop :=
  ∀ n, (∀ k < n, x k = y k) → x n ≤ y n

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

structure Optimal (score : Site w B → ℕ → ℝ) (s : Site w B) : Prop where
  main (e : ℕ ↪ ℕ) (d : V → Chamber) (hd : ∀ v, (d v).On (Set.range e)ᶜ) (r : ℝ) :
    let l := s.atom d
    ∃ t, (∀ i, Before (score (t i)) (score s)) ∧
      ∃ f : Comparison s t l (cut l r), f.Main e d
  auxiliary (e : ℕ ↪ ℕ) (x : s.X) (hx : s.Term (Set.range e)ᶜ x) (r : ℝ) :
    let l := s.aux x
    ∃ t, (∀ i, Before (score (t i)) (score s)) ∧
      ∃ f : Comparison s t l (cut l r), f.Auxiliary e x

private lemma comparison_fee {s : Site w B} {t l H}
    (f : Comparison s t l H) {k} (hk : IsFee k) :
    ∑ i, f.wt i * k (t i).budget ≤ k s.budget := by
  apply le_trans (hk.concave.le_map_sum (p := fun i => (t i).budget)
      (fun i _ => (f.pos i).le) f.sum_one (by simp))
  refine hk.mono fun b => ?_
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using f.budget b

private lemma transfer_fee {s} {t : Site w B} (f : Transfer ultra s t) {k} (hk : IsFee k)
    {a : ℕ → ℝ} {c} (lim : Tendsto a ultra (𝓝 c)) (h : ∀ᶠ i in ultra, k (s i).budget ≤ a i) :
    k t.budget ≤ c := by
  have e : Tendsto (fun i => (s i).budget ⊓ t.budget) ultra (𝓝 t.budget) := by
    refine tendsto_pi_nhds.mpr fun b => tendsto_order.mpr ⟨?_, ?_⟩
    · intro x hx
      filter_upwards [f.budget b ((t.budget b - x) / 2) (by linarith)] with i hi
      exact lt_min (show x < (s i).budget b from by linarith) hx
    · exact fun x hx => Eventually.of_forall fun i => inf_lt_of_right_lt hx
  apply le_of_tendsto_of_tendsto ((hk.cont.tendsto _).comp e) lim
  exact h.mono (fun _ hi => (hk.mono inf_le_left).trans hi)

variable {M : Type*} {s : M → Site w B} {g : ℕ → (B → ℝ) → ℝ}

namespace Exposure
variable {need : Set B} (E : Exposure (fun m => (s m).budget) g need)

def face : Set M := {m | ∀ n, E.K n (s m).budget ≤ E.goal}

lemma comparison {m} (hm : m ∈ E.face) {v l H}
    (f : Comparison (s m) (s ∘ v) l H) (i) : v i ∈ E.face := by
  intro k
  suffices f.wt i * (E.K k (s (v i)).budget - E.goal) ≤ E.goal - E.goal by
    by_contra! bad
    linarith [mul_pos (f.pos i) (sub_pos.mpr bad)]
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub E.limit).const_mul _)
    (tendsto_const_nhds.sub E.limit)
  filter_upwards [eventually_ge_atTop k] with n hn
  calc
    _ ≤ f.wt i * (E.K n (s (v i)).budget - E.lower n) :=
      mul_le_mul_of_nonneg_left (sub_le_sub (E.mono (v i) hn) le_rfl) (f.pos i).le
    _ ≤ ∑ j, f.wt j * (E.K n (s (v j)).budget - E.lower n) :=
      Finset.single_le_sum
        (fun j _ => mul_nonneg (f.pos j).le (sub_nonneg.mpr (E.bound n (v j)))) (Finset.mem_univ i)
    _ ≤ E.goal - E.lower n := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, f.sum_one, one_mul]
      exact sub_le_sub ((comparison_fee f (E.fee n)).trans (hm n)) le_rfl

end Exposure

lemma exists_optimal (space : Space s) (fee : ∀ n, IsFee (g n))
    (init : ∃ m, ∀ n, g n (s m).budget ≤ 1)
    (score : Site w B → ℕ → ℝ)
    (cont : ∀ {v t}, Transfer ultra v t → ∀ n,
      Tendsto (fun i => score (v i) n) ultra (𝓝 (score t n))) :
    ∃ m, Optimal score (s m) ∧ (∃ᶠ n in atTop, g n (s m).budget ≤ 2) := by
  obtain ⟨need, count, compact⟩ := space.compact
  obtain ⟨E⟩ := exists_exposure (b := fun m => (s m).budget)
    (fun m => (s m).budget_nonneg) fee init count
  obtain ⟨a, -, above, tend⟩ := exists_seq_strictAnti_tendsto E.goal
  have lim := tend.mono_left ultra_le
  have diagonal (v : ℕ → M) (hv : ∀ i, E.K i (s (v i)).budget ≤ a i) :
      ∃ m ∈ E.face, ∀ n, Tendsto (fun i => score (s (v i)) n) ultra (𝓝 (score (s m) n)) := by
    have h (k) : ∀ᶠ i in ultra, E.K k (s (v i)).budget ≤ a i :=
      ((eventually_ge_atTop k).filter_mono ultra_le).mono fun i hi => (E.mono (v i) hi).trans (hv i)
    obtain ⟨m, ⟨f⟩⟩ := compact v (by
      intro b hb
      obtain ⟨k, C, hC⟩ := E.control b hb
      use C
      filter_upwards [h k, lim.eventually (ge_mem_nhds (lt_add_one _))] with i h1 h2
      exact hC _ (h1.trans h2))
    exact ⟨m, fun k => transfer_fee f (E.fee k) lim (h k), cont f⟩
  have ne : E.face.Nonempty := by
    choose v hv using fun i => E.approx i (above i)
    obtain ⟨m, hm, _⟩ := diagonal v (fun i => (hv i).le)
    exact ⟨m, hm⟩
  obtain ⟨m, hm, win⟩ := optimize ne (score ∘ s)
    (fun v hv => diagonal v (fun i => (hv i i).trans (above i).le))
  refine ⟨m, ?_, E.often m hm⟩
  constructor
  · intro e d hd r
    obtain ⟨v, f, hf⟩ := space.main m e d hd r
    exact ⟨_, (fun i n => win n _ (E.comparison hm f i)), f, hf⟩
  · intro e x hx r
    obtain ⟨v, f, hf⟩ := space.auxiliary m e x hx r
    exact ⟨_, (fun i n => win n _ (E.comparison hm f i)), f, hf⟩

end Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
open Conjectures.Bsd.ShaAvTensorV1.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

abbrev Query (V : Type) := V → Chamber.Sample

def question (q : Query V) : V → Chamber := Chamber.ofSample ∘ q

inductive Test (V : Type) where
  | atom (q : Query V)
  | zero
  | lift (x : Test V) (a : ℚ)
  | stretch (x : Test V) (a : ℚ)
  | join (x y : Test V)
  | meet (x y : Test V)

namespace Test

section
omit [FlagTheory.{1}]

def queryCode (V : Type) [Fintype V] : Query V ↪ ℕ :=
  ⟨_, (Countable.exists_injective_nat _).choose_spec⟩

def code : Test V → ℕ
  | atom q => Nat.pair 0 (queryCode V q) + 1
  | zero => Nat.pair 1 0 + 1
  | lift x a => Nat.pair 2 (Nat.pair x.code (Encodable.encode a)) + 1
  | stretch x a => Nat.pair 3 (Nat.pair x.code (Encodable.encode a)) + 1
  | join x y => Nat.pair 4 (Nat.pair x.code y.code) + 1
  | meet x y => Nat.pair 5 (Nat.pair x.code y.code) + 1

lemma code_injective : Function.Injective (code (V := V)) := by
  intro x y
  induction x generalizing y <;> cases y <;>
    simp [code, Nat.pair_eq_pair, Encodable.encode_injective.eq_iff] <;> grind

variable (x y : Test V) (a : ℚ)

lemma lt_code_lift : x.code < (lift x a).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..))

lemma lt_code_stretch : x.code < (stretch x a).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..))

lemma lt_code_join₁ : x.code < (join x y).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..))

lemma lt_code_join₂ : y.code < (join x y).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.right_le_pair ..).trans (Nat.right_le_pair ..))

lemma lt_code_meet₁ : x.code < (meet x y).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..))

lemma lt_code_meet₂ : y.code < (meet x y).code := by
  rw [code]; exact Nat.lt_succ_of_le ((Nat.right_le_pair ..).trans (Nat.right_le_pair ..))

end

def eval (s : Site w B) (e : ℕ ↪ ℕ) : Test V → s.X
  | atom q => s.atom (readdr e (question q))
  | zero => 0
  | lift x a => shift (x.eval s e) a
  | stretch x a => dil a (x.eval s e)
  | join x y => x.eval s e ⊔ y.eval s e
  | meet x y => x.eval s e ⊓ y.eval s e

lemma eval_atom (s : Site w B) (q) :
    (atom q).eval s (.refl _) = s.atom (question q) := by
  rw [eval]
  exact congrArg s.atom (funext fun v => Chamber.rename_refl _)

def result (s : Site w B) (e : ℕ ↪ ℕ) (x : Test V) : ℝ :=
  let v := x.eval s e
  match x with
  | atom _ => size v ^ 2
  | join .. => - len v
  | _ => len v

lemma eval_transfer {u s} {t : Site w B} (f : Transfer u s t)
    (e : ℕ ↪ ℕ) (x : Test V) :
    f.Rel (fun i => x.eval (s i) e) (x.eval t e) := by
  induction x with
  | atom => simp only [eval]; exact f.atom _
  | zero => simp only [eval]; exact f.zero
  | lift _ _ ih => simp only [eval]; exact f.shift ih _
  | stretch _ _ ih => simp only [eval]; exact f.dil ih _
  | join _ _ ih ik => simp only [eval]; exact f.sup ih ik
  | meet _ _ ih ik => simp only [eval]; exact f.inf ih ik

lemma result_transfer {u s} {t : Site w B} (f : Transfer u s t)
    (e : ℕ ↪ ℕ) (x : Test V) :
    Tendsto (fun i => x.result (s i) e) u (𝓝 (x.result t e)) := by
  have h := x.eval_transfer f e
  cases x with
  | atom => exact (f.size_limit h).pow _
  | join => exact (f.trace h).neg
  | _ => exact f.trace h

variable (s : Site w B) (e : ℕ ↪ ℕ)

private lemma locality (x : Test V) :
    ∃ A : Finset ℕ, ∀ g : Gate, (∀ z : Chamber, z.On A →
      s.meter.act g (s.meter.eval z) = s.meter.eval (z.rename e)) →
    gateAct s.meter.action g (x.eval s (.refl _)) = x.eval s e := by
  induction x with
  | atom q =>
    refine ⟨addresses (question q), fun g h => ?_⟩
    rw [eval_atom, eval]
    exact s.act_atom fun v => h _ (on_addresses _ v)
  | zero => exact ⟨∅, by simp [eval, gateAct_zero]⟩
  | lift _ _ ih =>
    obtain ⟨A, hA⟩ := ih
    exact ⟨A, fun g h => by rw [eval, eval, gateAct_shift, hA g h]⟩
  | stretch _ _ ih =>
    obtain ⟨A, hA⟩ := ih
    exact ⟨A, fun g h => by rw [eval, eval, gateAct_dil, hA g h]⟩
  | join _ _ ih ik | meet _ _ ih ik =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨D, hD⟩ := ik
    refine ⟨A ∪ D, fun g h => ?_⟩
    rw [Finset.coe_union] at h
    rw [eval, eval, ← hA g (fun z hz => h z (hz.mono Set.subset_union_left)),
      ← hD g (fun z hz => h z (hz.mono Set.subset_union_right))]
    first | exact gateAct_sup .. | exact gateAct_inf ..

lemma result_rename (x : Test V) : x.result s (.refl _) = x.result s e := by
  obtain ⟨A, hA⟩ := x.locality s e
  obtain ⟨g, -, hg⟩ := s.meter.realize_rename_id e A
  unfold result
  rw [← hA g hg]
  cases x <;> simp [len_gateAct, size_gateAct]

end Test
end Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
open Conjectures.Bsd.ShaAvTensorV1.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

open Set hiding pair_comm

variable (s : Site w B) {A D : Set ℕ} {e : ℕ ↪ ℕ}

lemma fixed_samples (he : EqOn e id A)
    (c : V → Chamber) (hc : ∀ v, (c v).On A) :
    ∃ q : ℕ → Query V,
      Tendsto (fun n => s.meter.eval ∘ readdr e (question (q n))) atTop
      (𝓝 (s.meter.eval ∘ c)) := by
  choose Q lim using fun v => Chamber.sample_approx s.meter e (c v)
  refine ⟨fun n v => Q v n, tendsto_pi_nhds.mpr fun v => ?_⟩
  have h := lim v
  rw [(hc v).rename_eq he] at h
  exact h

lemma term_approx (he : EqOn e id A)
    {x : s.X} (hx : s.Term A x) : x ∈ closure (range (Test.eval s e)) := by
  induction hx with
  | atom c hc =>
    obtain ⟨q, lim⟩ := fixed_samples s he c hc
    refine isClosed_closure.mem_of_tendsto ((s.price_continuous.tendsto _).comp lim)
      (.of_forall fun n => subset_closure ⟨.atom (q n), ?_⟩)
    rw [Test.eval]; rfl
  | zero => exact subset_closure ⟨.zero, by rw [Test.eval]⟩
  | shift _ a ih =>
    refine map_mem_closure₂ continuous_shift ih (Rat.denseRange_cast a) ?_
    rintro _ ⟨x, rfl⟩ _ ⟨q, rfl⟩
    exact ⟨.lift x q, by rw [Test.eval]⟩
  | dil _ a ih =>
    refine map_mem_closure₂ continuous_dil (Rat.denseRange_cast a) ih ?_
    rintro _ ⟨q, rfl⟩ _ ⟨x, rfl⟩
    exact ⟨.stretch x q, by rw [Test.eval]⟩
  | sup _ _ ih ik =>
    refine map_mem_closure₂ continuous_sup ih ik ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨.join x y, by rw [Test.eval]⟩
  | inf _ _ ih ik =>
    refine map_mem_closure₂ continuous_inf ih ik ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨.meet x y, by rw [Test.eval]⟩

omit [FlagTheory.{1}] in
lemma embedding_fix (ha : A.Finite) (hd : D.Finite) (h : Disjoint A D) :
    ∃ e : ℕ ↪ ℕ, EqOn e id A ∧ D ⊆ (range e)ᶜ := by
  classical
  obtain ⟨f, hf⟩ := embedding_into (ha.union hd).infinite_compl
  let g i := if i ∈ A then i else f i
  have inj : Function.Injective g := by
    intro i j eq
    unfold g at eq
    split at eq <;> split at eq
    · exact eq
    · subst i
      exact (hf ⟨j, rfl⟩ (Or.inl ‹_›)).elim
    · subst j
      exact (hf ⟨i, rfl⟩ (Or.inl ‹_›)).elim
    · exact f.injective eq
  refine ⟨⟨g, inj⟩, fun i hi => ite_eq_left hi, ?_⟩
  rintro _ hj ⟨i, rfl⟩
  change g i ∈ D at hj
  unfold g at hj
  split at hj
  · exact disjoint_left.mp h ‹_› hj
  · exact hf ⟨i, rfl⟩ (Or.inr hj)

end Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
end
end
end
