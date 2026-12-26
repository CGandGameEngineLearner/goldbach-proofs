import Conjectures.Goldbach.Ogp06SquareMobius.Spec.Series

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Spec.Compare.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Match the negative part of the geometric spectrum against the modular trace sum. -/
noncomputable section
namespace OGP.Spec
open R42 R43 Finset Filter
variable {p : ℕ} [hp : Fact p.Prime] {f : ℕ → ℤ} {a : ℂ_[p] → ℤ}
  {A : Multiset ℂ} {s : Finset ℂ} {r : ℝ} {x y c : ℂ}

theorem ps_on (A : Multiset ℂ) (s : Finset ℂ) (e : ∀ z ∈ A, z ∈ s) (n : ℕ) :
    ps A n = powers s (fun z => (A.count z:ℂ)) n := by
  classical
  induction A using Multiset.induction_on with
  | empty => simp [ps,powers]
  | @cons u A ih =>
    have h := ih (fun z hz => e z (Multiset.mem_cons_of_mem hz))
    have u₁ := e u (Multiset.mem_cons_self _ _)
    change (Multiset.map (·^n) _).sum = _ at h
    rw [ps,Multiset.map_cons,Multiset.sum_cons,h]
    simp only [powers,Multiset.count_cons,Nat.cast_add,add_mul,sum_add_distrib,ite_mul,
      apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,one_mul,zero_mul]
    simp [u₁,add_comm]

theorem enlarge (v : Presented f a) (A : Multiset ℂ) (y : ℂ) :
    ∃ s : Finset ℂ, (∀ z ∈ A, z ∈ s) ∧ y ∈ s ∧
      ∀ᶠ n in atTop, (f n:ℂ) = powers s (fun z => (coord a z:ℂ)) n := by
  classical
  obtain ⟨t,l,b⟩ := v.complex
  let s := insert y (t ∪ A.toFinset)
  refine ⟨s,fun z hz => mem_insert_of_mem (mem_union_right _ (Multiset.mem_toFinset.mpr hz)),
    mem_insert_self _ _,?_⟩
  filter_upwards [b,eventually_gt_atTop 0] with n hn e
  rw [hn,powers,powers]
  apply sum_subset (s₁:=t) (s₂:=s)
  · exact fun z hz => mem_insert_of_mem (mem_union_left _ hz)
  intro z _ h
  by_cases j : z = 0
  · rw [j,zero_pow e.ne',mul_zero]
  rw [l _ h j,Int.cast_zero,zero_mul]

theorem negative (v : Presented f a) (r0 : 0 ≤ r)
    (b : Small r (fun n => ps A n + 2 * (f n:ℂ) - c*y^n))
    (hx : x ∈ A) (d : x ≠ y) (g : r < ‖x‖) : coord a x < 0 := by
  classical
  obtain ⟨s,l,i,t⟩ := enlarge v A y
  let u (z : ℂ) := (A.count z:ℂ) + 2*(coord a z:ℂ) - if z = y then c else 0
  obtain ⟨D,hD,hxD⟩ := exists_between g
  have q := force (s:=s) (c:=u) (b D hD) (r0.trans_lt hD) (by
    filter_upwards [t] with n hn
    rw [hn,ps_on A s l]
    simp only [powers,u,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,ite_mul,
      zero_mul,mul_assoc,mul_sum]
    simp [i]) (l x hx) hxD
  simp only [u,ite_eq_right d,sub_zero] at q
  have y : (A.count x:ℤ)+2*coord a x = 0 := by exact_mod_cast q
  have := Multiset.count_pos.mpr hx
  omega

theorem compare (dim : ℕ) (r0 : 0 ≤ r) (r2 : r^2 = (p:ℝ)^dim)
    (v : Dw.BoundedBelow p dim f) (growth : Growth f)
    (b : Small r (fun n => ps A n + 2 * (f n:ℂ) - c*y^n))
    (hx : x ∈ A) (d : x ≠ y) : ‖x‖ ≤ r := by
  by_contra! h
  obtain ⟨a,e,g⟩ := v
  have k := g x (negative (present e growth) r0 b hx d h)
  rw [← r2] at k
  exact h.not_ge (le_of_sq_le_sq k r0)
end OGP.Spec
