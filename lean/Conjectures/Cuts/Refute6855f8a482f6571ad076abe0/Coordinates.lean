import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Push

/-
SPDX-License-Identifier: Apache-2.0
-/

/-!
## Binary coordinates and local bounds

A word identifies a clopen cylinder in Cantor space. At each point
we keep both a Cantor coordinate and a nondecreasing sequence of
natural numbers. The latter will have closed level sets.
-/

noncomputable section

namespace CylinderSpace

open Set Cardinal

abbrev R := ℕ → Bool
abbrev Word := Σ n : ℕ, Fin n → Bool

def key (n : ℕ) (r : R) : Word := ⟨n, fun i => r i⟩

def Near (n : ℕ) (r t : R) : Prop := ∀ i < n, r i = t i

variable {n m : ℕ} {r t u : R}

theorem Near.self (n : ℕ) (r : R) : Near n r r := fun _ _ => rfl

theorem Near.symm (h : Near n r t) : Near n t r := fun i hi => (h i hi).symm

theorem Near.trans (h : Near n r t) (g : Near n t u) : Near n r u :=
  fun i hi => (h i hi).trans (g i hi)

theorem Near.down (h : Near n r t) (g : m ≤ n) : Near m r t :=
  fun i hi => h i (lt_of_lt_of_le hi g)

theorem Near.eq_key (h : Near n r t) : key n r = key n t := by
  have e : (fun i : Fin n => r i) = fun i : Fin n => t i := funext fun i => h _ i.isLt
  exact congrArg (Sigma.mk n) e

theorem near_of_key (h : key n r = key n t) : Near n r t := by
  have e : (fun i : Fin n => r i) = fun i : Fin n => t i := by
    simpa [key] using h
  exact fun i hi => congrFun e ⟨i,hi⟩

theorem apart (h : r ≠ t) : ∃ n, ¬Near n r t := by
  by_contra! g
  exact h (funext fun i => g (i+1) i (Nat.lt_succ_self _))

theorem open_near (n : ℕ) (r : R) : IsOpen {u | Near n r u} := by
  have e : {u | Near n r u} = ⋂ i : Fin n, {u : R | r i = u i} := by
    ext u
    rw [mem_iInter]
    exact ⟨fun h i => h _ i.isLt,fun h i hi => h ⟨i,hi⟩⟩
  rw [e]
  exact isOpen_iInter_of_finite fun i => by
    have h : Continuous (fun x : R => x i) := continuous_apply _
    exact (isOpen_discrete {b : Bool | r i = b}).preimage h

theorem card_R : #R = 𝔠 := by
  simp only [R, mk_arrow, lift_id, mk_bool, mk_nat]
  rfl

theorem big {S : Set R} (hc : IsClosed S) (hu : ¬S.Countable) : 𝔠 ≤ #S := by
  have : PolishSpace Bool := inferInstance
  have : PolishSpace R := inferInstance
  obtain ⟨f,h,_,hi⟩ := hc.exists_nat_bool_injection_of_not_countable hu
  rw [← card_R]
  exact mk_le_of_injective (f := fun r : R => (⟨f r,h (mem_range_self r)⟩ : S))
    fun _ _ e => hi (congrArg Subtype.val e)

/-- An exception is a position where the local bounds run out. -/
def exceptional (b : ℕ → Word → ℕ) : Set R :=
  {r | ∃ i, ∀ n, b i (key n r) = 0}

def Gate := {b : ℕ → Word → ℕ // (exceptional b).Countable}

def Fails (g : Gate) (r : R) (a : ℕ → ℕ) : Prop :=
  ∃ i n, 0 < g.val i (key n r) ∧ g.val i (key n r) ≤ a i

theorem enabled {g : Gate} (h : r ∉ exceptional g.val) (i : ℕ) :
    ∃ n, 0 < g.val i (key n r) := by
  by_contra! e
  exact h ⟨i, fun n => Nat.eq_zero_of_le_zero (e n)⟩

end CylinderSpace
