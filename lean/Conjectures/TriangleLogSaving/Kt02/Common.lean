import Conjectures.TriangleLogSaving.Kt02.Data
import Conjectures.TriangleLogSaving.Kt02.Incidence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/- 本文件依据 Amaori 在哥德巴赫研究台的 KT04 证明修改，原作采用 Apache-2.0。
   原作校验值 5394c9a96cee7b92aa8119e86c703789545c412e83e8fc5b54ef4b7bbaf620f6。
   本题改用三组偶交的构造，重新计算见证及其有限证书，并调整模块及命名空间。 -/
namespace KTTwo
open Finset
def parents : Finset ℕ := Finset.range 28
def clash (e : ℕ) (S A : Finset ℕ) : Prop :=
  ∃ i ∈ I, i ≠ e ∧ ∃ j ∈ I, j ≠ e ∧ (r i ∩ A).card = 1 ∧ (r j ∩ A).card = 1 ∧
    Disjoint (r i ∩ S) (r j ∩ S)
def fits (x : ℕ) (U V : Finset ℕ) : Prop :=
  (Disjoint U V → x ∈ U ∪ V) ∧ (U ⊆ V → x ∉ V ∨ x ∈ U)
def pairOK : Prop := ∀ e : ℕ, ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ T : Finset ℕ, T ⊆ D →
  (∀ z ∈ T, ∀ i ∈ I, i ≠ e → (r i ∩ {x,y}).card = 1 → ∀ j ∈ I, j ≠ e → (r j ∩ {x,y}).card = 1 →
    fits z (r i) (r j) ∧ fits z (r i ∩ T) (r j ∩ T)) → T ⊆ ({x,y} : Finset ℕ)
def sweepOK : Prop := ∀ p ∈ parents, ∀ q ∈ parents, ∀ A : Finset ℕ,
  A ⊆ r p ∪ r q → 1 < A.card → ∀ e : ℕ,
  (∀ x ∈ A, ∀ i ∈ I, i ≠ e → r i ∩ (r p ∪ r q) ≠ {x}) → clash e (r p ∪ r q) A
def Good (w : ℕ → ℝ) := (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
end KTTwo
