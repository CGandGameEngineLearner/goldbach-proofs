import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Laws

/-
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
namespace CylinderSpace

open Set

/-- No stage of the decreasing family has a bound on the ith
column in a sufficiently small cylinder about r. -/
def Bad (A : Data) (E : ℕ → Set X) (i : ℕ) : Set R :=
  {r | ∀ n, ∃ x ∈ E n, Near n r (A x).r ∧ n < (A x).a i}

theorem bad_closed (A : Data) (E : ℕ → Set X) (i : ℕ) :
    IsClosed (Bad A E i) := by
  constructor
  rw [isOpen_iff_forall_mem_open]
  intro r hr
  change ¬∀ n, ∃ x ∈ E n, Near n r (A x).r ∧ n < (A x).a i at hr
  obtain ⟨n,e⟩ := not_forall.mp hr
  refine ⟨_,?_,open_near n r,Near.self _ _⟩
  intro u hu g
  obtain ⟨x,hx,h,a⟩ := g n
  exact e ⟨x,hx,Near.trans hu h,a⟩

def hits (q : Req) (n : ℕ) : Set X := range (q.2 n)

structure Live (A : Data) (j : Stage) (q : Req) : Prop where
  reg : register j = some q
  earlier : ∀ n m, q.2 n m ∈ Before j
  many : ¬(Bad A (hits q) q.1).Countable

theorem Live.copy {A D : Data} {j : Stage} {q : Req} (h : Live A j q)
    (e : EqOn A D (Before j)) : Live D j q := by
  refine ⟨h.reg,h.earlier,fun c => h.many (c.mono ?_)⟩
  intro r hr n
  obtain ⟨x,⟨m,rfl⟩,a,b⟩ := hr n
  refine ⟨q.2 n m,mem_range_self m,?_⟩
  rw [← e (h.earlier n m)]
  exact ⟨a,b⟩

structure Step (A : Data) (j : Stage) : Prop where
  laws : Laws A (Sum.inr j)
  past : (A (Sum.inr j)).B 0 ⊆ insert (Sum.inr j) (Before j)
  new : ∀ x ∈ Before j, Controls (Sum.inr j) (A (Sum.inr j)) (A x)
  old : ∀ x ∈ Before j, Controls x (A x) (A (Sum.inr j))
  fresh : ∀ i < j, (A (Sum.inr j)).r ≠ (A (Sum.inr i)).r
  catchReq : ∀ q, Live A j q → ∀ n, ∃ m ≥ n, ∃ x ∈ hits q m, x ∈ (A (Sum.inr j)).B n

theorem Step.copy {A D : Data} {j : Stage} (h : Step A j)
    (e : EqOn A D (Before j)) (eq : A (Sum.inr j) = D (Sum.inr j)) : Step D j := by
  have a : EqOn A D (insert (Sum.inr j) (Before j)) := by
    intro x hx
    rcases hx with rfl|hx
    · exact eq
    · exact e hx
  refine ⟨h.laws.restrict (a.mono h.past),?_,?_,?_,?_,?_⟩
  · rw [← eq]
    exact h.past
  · intro x hx
    rw [← eq,← e hx]
    exact h.new x hx
  · intro x hx
    rw [← eq,← e hx]
    exact h.old x hx
  · intro i hi
    rw [← eq,← e (right_before.mpr hi)]
    exact h.fresh _ hi
  · intro q hq
    rw [← eq]
    exact h.catchReq q (hq.copy e.symm)

end CylinderSpace
