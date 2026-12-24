import Mathlib
import Conjectures.Bsd.ClosureExportShaPackA
import Conjectures.Bsd.ClosureOaiPort01

/-!
Signature-only reserve export (Pack B) for ShaFiniteness:
Reuses Scale and Tensor.Fee from ClosureOaiPort01, adds Flags.Rename,
Tensor.Tree, Ops.Space, Ops.Site.leaf, TensorModel.Approx, and Tensorization.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaPackB

open Filter Set Topology MeasureTheory
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open OAI.NumberTheory.ShaFiniteness
open Conjectures.Bsd.ShaPackA

/-! ## Flags.Rename -/

private lemma gate_ext {g h : Gate} (e : ∀ w, g.perm w = h.perm w) : g = h := by
  cases g; cases h; congr; exact Equiv.ext e

namespace Gate
variable (e : ℕ ↪ ℕ)

def renameFn (g : Gate) (w : TapeBits) : TapeBits := Function.extend e (g (w ∘ e)) w

@[simp] lemma renameFn_eval (g : Gate) (w : TapeBits) (i : ℕ) :
    renameFn e g w (e i) = g (w ∘ e) i := e.injective.extend_apply ..

lemma renameFn_out (g : Gate) (w : TapeBits) {i} (h : i ∉ range e) :
    renameFn e g w i = w i := Function.extend_apply' _ _ _ h

lemma renameFn_one (w : TapeBits) : renameFn e 1 w = w := by
  funext i; by_cases h : i ∈ range e
  · obtain ⟨j, rfl⟩ := h; rw [renameFn_eval]; rfl
  · exact renameFn_out _ _ _ h

lemma renameFn_mul (g h : Gate) (w : TapeBits) :
    renameFn e (g * h) w = renameFn e g (renameFn e h w) := by
  funext i; by_cases hi : i ∈ range e
  · obtain ⟨j, rfl⟩ := hi
    rw [renameFn_eval, renameFn_eval]
    change (g.perm * h.perm) (w ∘ e) j = g (renameFn e h w ∘ e) j
    rw [show renameFn e h w ∘ e = h (w ∘ e) from funext (renameFn_eval e h w)]; rfl
  · rw [renameFn_out _ _ _ hi, renameFn_out _ _ _ hi, renameFn_out _ _ _ hi]

lemma based_renameFn {g : Gate} {I} (h : g.On I) : Based (renameFn e g) (e '' I) where
  out w i hi := by
    by_cases him : i ∈ range e
    · obtain ⟨j, rfl⟩ := him; rw [renameFn_eval]; exact h.out _ fun hj => hi ⟨j, hj, rfl⟩
    · exact renameFn_out _ _ _ him
  agree x y a := by
    rintro _ ⟨i, hi, rfl⟩; rw [renameFn_eval, renameFn_eval]
    exact h.agree (fun j hj => a _ ⟨j, hj, rfl⟩) _ hi

def rename : Gate →* Gate where
  toFun g := {
    perm := {
      toFun := renameFn e g
      invFun := renameFn e g⁻¹
      left_inv w := by rw [← renameFn_mul, inv_mul_cancel, renameFn_one]
      right_inv w := by rw [← renameFn_mul, mul_inv_cancel, renameFn_one] }
    finite := by
      obtain ⟨I, h⟩ := g.finite
      refine ⟨I.map e, ?_⟩
      rw [Finset.coe_map]; exact based_renameFn e h }
  map_one' := gate_ext (renameFn_one e)
  map_mul' g h := gate_ext (renameFn_mul e g h)

end Gate

namespace Chamber
def rename (e : ℕ ↪ ℕ) (z : Chamber) : Chamber := ⟨Gate.rename e z.gate, z.vec.embDomain e⟩
end Chamber

/-! ## Tensor.Tree -/

section
open scoped unitInterval

inductive Blend (α : Type*) where
  | leaf (a : α)
  | fork (l r : Blend α) (t : I)

namespace Blend
variable {α X : Type*}

@[simp] def eval [Cat X] (f : α → X) : Blend α → X
  | .leaf a => f a
  | .fork l r t => chord (eval f l) (eval f r) t

@[simp] def avg (f : α → ℝ) : Blend α → ℝ
  | .leaf a => f a
  | .fork l r t => (1 - (t : ℝ)) * avg f l + t * avg f r

end Blend
end

/-! ## Ops.Space -/

namespace Ops
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

structure Transfer (u : Filter ℕ) (s : ℕ → ShaPackA.Ops.Site w B)
    (t : ShaPackA.Ops.Site w B) where
  budget (b : B) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in u, t.budget b ≤ (s n).budget b + ε
  Rel : ((n : ℕ) → (s n).X) → t.X → Prop
  atom (c : V → Chamber) : Rel (fun n => (s n).atom c) (t.atom c)
  zero : Rel (fun _ => 0) 0
  shift {X x} : Rel X x → ∀ a, Rel (fun n => shift (X n) a) (shift x a)
  dil {X x} : Rel X x → ∀ a, Rel (fun n => dil a (X n)) (dil a x)
  sup {X x Y y} : Rel X x → Rel Y y → Rel (fun n => X n ⊔ Y n) (x ⊔ y)
  inf {X x Y y} : Rel X x → Rel Y y → Rel (fun n => X n ⊓ Y n) (x ⊓ y)
  trace {X x} : Rel X x → Tendsto (fun n => len (X n)) u (𝓝 (len x))
  size_limit {X x} : Rel X x → Tendsto (fun n => size (X n)) u (𝓝 (size x))

structure Comparison (s : ShaPackA.Ops.Site w B) (t : Bool → ShaPackA.Ops.Site w B)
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

def readdr (e : ℕ ↪ ℕ) (c : V → Chamber) : V → Chamber := fun v => Chamber.rename e (c v)

namespace Comparison
variable {s : ShaPackA.Ops.Site w B} {t : Bool → ShaPackA.Ops.Site w B} {l : s.X} {H : s.L}

def surplus (f : Comparison s t l H) (e : ℕ ↪ ℕ) (c : V → Chamber) : ℝ :=
  let x := s.atom (readdr e c)
  (∑ i, f.wt i * pair ((t i).atom c) (f.g i x)) - size x ^ 2

structure Main (f : Comparison s t l H) (e : ℕ ↪ ℕ) (d : V → Chamber) : Prop where
  lower (c : V → Chamber) : -pair l (s.atom (readdr e c)) ≤ f.surplus e c
  energy (c : V → Chamber) :
    size (s.price (fun v => cadd (s.meter.eval (readdr e c v)) (s.meter.eval (d v)))) ^ 2 ≤
      (∑ i, f.wt i * size ((t i).atom c) ^ 2) + size l ^ 2

structure Auxiliary (f : Comparison s t l H) (e : ℕ ↪ ℕ) (x : s.X) : Prop where
  lower (c : V → Chamber) :
    pair x (s.atom (readdr e c)) - pair l (s.atom (readdr e c)) ≤ f.surplus e c

end Comparison

structure Space {M : Type*} (s : M → ShaPackA.Ops.Site w B) : Prop where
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

def Site.leaf (s : ShaPackA.Ops.Site w B) (x : V → s.X) (q : ℚ) : s.X :=
  dil (scale q)⁻¹ (s.price (fun v => dil (scale q) (x v)))

end Ops

/-! ## TensorModel.Approx and Tensorization -/

def TensorModel.Approx [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {s : ShaPackA.Ops.Site w B} (T : TensorModel s) (bill : ℚ → (B → ℝ) → ℝ) : Prop :=
  ∀ (x : V → s.X) (ε : ℝ), 0 < ε → ∃ t : Blend ℚ,
    dist (t.eval (Ops.Site.leaf s x)) (T.phi x) ≤ ε ∧
    9 / 10 ≤ t.avg (fun q => if bill q s.budget ≤ 21 then 1 else 0)

universe u

class Tensorization : Prop where
  tensorize [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ} {M : Type u}
      {s : M → ShaPackA.Ops.Site w B} (space : Ops.Space s) (bill : ℚ → (B → ℝ) → ℝ)
      (fee : ∀ q, IsFee (bill q))
      (init : ∃ m : M, ∀ q, bill q (s m).budget ≤ 1) :
    ∃ m : M, ∃ T : TensorModel (s m), TensorModel.Approx T bill

end Conjectures.Bsd.ShaPackB

theorem Conjectures.Bsd.ClosureExportShaPackB (n : ℕ) : 23 ∣ n ^ 23 - n := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hle : n ≤ n ^ 23 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 23 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
