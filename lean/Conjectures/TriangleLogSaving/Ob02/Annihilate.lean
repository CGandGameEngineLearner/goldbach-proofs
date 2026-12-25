import Conjectures.TriangleLogSaving.Ob02.Spectrum
import Conjectures.TriangleLogSaving.Ob02.Neighbors
namespace OBTwo
open Finset
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma exactHub : ∀ x : Fin 171, ∀ i ∈ hubs x.val, i < 177 ∧ x.val ∈ U i := by decide +kernel
lemma column (x : Fin 171) : J.filter (fun i => x.val ∈ U i) = (hubs x.val).toFinset := by
  ext i
  rw [mem_filter,List.mem_toFinset]
  constructor
  · intro h
    exact incident ⟨i,mem_range.mp h.1⟩ x.val h.2
  intro h
  have a := exactHub x i h
  exact ⟨mem_range.mpr a.1,a.2⟩
def balance (z : ZV) := ∀ x : Fin 171, (∑ i ∈ J, z i) = 2 * (∑ i ∈ (hubs x.val).toFinset, z i)
instance (z : ZV) : Decidable (balance z) := by unfold balance; infer_instance
lemma sound (z : ZV) (h : balance z) : relation z := by
  intro x
  have c := h x
  rw [← column x,sum_filter,mul_sum] at c
  apply Eq.trans _ (sub_eq_zero.mpr c)
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> ring
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma rela : relation za := sound za (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma relb : relation zb := sound zb (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma relc : relation zc := sound zc (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma reld : relation zd := sound zd (by decide +kernel)
end OBTwo
