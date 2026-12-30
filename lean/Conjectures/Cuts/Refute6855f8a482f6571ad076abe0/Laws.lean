import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Book

/-
SPDX-License-Identifier: Apache-2.0
-/

/-!
## Neighborhood data

We specify the decreasing clopen neighborhoods before installing
the topology. Equality of a fixed numerical coordinate is closed.
At each point one coordinate tends to infinity off the point.
-/

noncomputable section
namespace CylinderSpace

open Set

structure Row where
  r : R
  a : ℕ → ℕ
  k : ℕ
  B : ℕ → Set X

abbrev Data := X → Row

/-- A neighborhood of x lies on one side of the indicated test set. -/
def Stable (x : X) (v : Row) (U : Set X) : Prop :=
  ∃ m, ∀ z ∈ v.B m, z ∈ U ↔ x ∈ U

def Controls (x : X) (v w : Row) : Prop :=
  ∀ n, Stable x v (w.B n)

structure Laws (A : Data) (x : X) : Prop where
  inc : Monotone (A x).a
  contains : ∀ n, x ∈ (A x).B n
  dec : Antitone (A x).B
  small : ((A x).B 0).Countable
  near : ∀ n z, z ∈ (A x).B n → Near n (A x).r (A z).r
  levels : ∀ n z, z ∈ (A x).B n → ∀ i, i < n → (A z).a i ≤ n →
    (A z).a i = (A x).a i
  jump : ∀ n z, z ∈ (A x).B n → z ≠ x → n < (A z).a (A x).k
  far : ∀ n r, (∀ z ∈ (A x).B n, r ≠ (A z).r) →
    ∃ m, ∀ z ∈ (A x).B n, ¬Near m r (A z).r
  miss : ∀ g, Sum.inl g ∈ (A x).B 0 → Fails g (A x).r (A x).a

theorem Laws.self {A : Data} {x : X} (h : Laws A x) :
    Controls x (A x) (A x) := fun n =>
  ⟨n,fun _ hz => iff_of_true hz (h.contains n)⟩

theorem Laws.restrict {A D : Data} {x : X} (h : Laws A x)
    (e : EqOn A D ((A x).B 0)) : Laws D x := by
  have ex := e (h.contains 0)
  have eq (n : ℕ) (z : X) (hz : z ∈ (A x).B n) : A z = D z :=
    e (h.dec (Nat.zero_le _) hz)
  constructor
  · rw [← ex]; exact h.inc
  · rw [← ex]; exact h.contains
  · rw [← ex]; exact h.dec
  · rw [← ex]; exact h.small
  · rw [← ex]
    exact fun n z hz => (eq n z hz) ▸ h.near n z hz
  · rw [← ex]
    intro n z hz
    rw [← eq n z hz]
    exact h.levels n z hz
  · rw [← ex]
    intro n z hz
    rw [← eq n z hz]
    exact h.jump n z hz
  · rw [← ex]
    intro n r hne
    obtain ⟨m,hm⟩ := h.far n r (fun z hz => by rw [eq n z hz]; exact hne z hz)
    exact ⟨m,fun z hz => by rw [← eq n z hz]; exact hm z hz⟩
  · rw [← ex]; exact h.miss

/-- Properties used of the space built before stage j. -/
structure Old (A : Data) (j : Stage) : Prop where
  laws : ∀ x ∈ Before j, Laws A x
  past : ∀ x ∈ Before j, (A x).B 0 ⊆ Before j
  control : ∀ x ∈ Before j, ∀ y ∈ Before j, Controls x (A x) (A y)
  single : ∀ g n, (A (Sum.inl g)).B n = {Sum.inl g}

theorem Old.sub {A : Data} {j : Stage} (h : Old A j)
    {x : X} (hx : x ∈ Before j) {n : ℕ} :
    (A x).B n ⊆ Before j :=
  ((h.laws x hx).dec (Nat.zero_le n)).trans (h.past x hx)

theorem Old.copy {A D : Data} {j : Stage} (h : Old A j)
    (e : EqOn A D (Before j)) : Old D j := by
  refine ⟨fun x hx => (h.laws x hx).restrict (e.mono (h.past x hx)),?_,?_,?_⟩
  · intro x hx
    rw [← e hx]
    exact h.past x hx
  · intro x hx y hy
    rw [← e hx,← e hy]
    exact h.control x hx y hy
  · intro g n
    rw [← e (left_before j g)]
    exact h.single g n

end CylinderSpace
