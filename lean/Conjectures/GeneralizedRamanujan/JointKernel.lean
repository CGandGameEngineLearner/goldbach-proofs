import Mathlib

theorem Conjectures.GeneralizedRamanujan.JointKernel : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (I : Type) (s : Finset I) (D : I → Module.End ℂ V) (U : Submodule ℂ V) (v : V), v ∈ U → v ≠ 0 → (∀ i ∈ s, ∀ j ∈ s, Commute (D i) (D j)) → (∀ i ∈ s, ∀ x ∈ U, D i x ∈ U) → (∀ i ∈ s, ∃ k : ℕ, (D i^k) v=0) → ∃ w ∈ U, w ≠ 0 ∧ ∀ i ∈ s, D i w=0) := by
  intro V _ _ I s D
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro U v hv hn _ _ _
    exact ⟨v,hv,hn,by simp⟩
  | @insert i s hi ih =>
    intro U v hv hn hc hu he
    have hit := Finset.mem_insert_self i s
    have sub : s ⊆ insert i s := Finset.subset_insert i s
    have h := he i hit
    have ex : ∃ r : ℕ, (D i ^ r) v ≠ 0 ∧ (D i ^ (r+1)) v = 0 := by
      have hpos : Nat.find h ≠ 0 := by
        intro hz
        have ha := Nat.find_spec h
        rw [hz,pow_zero,Module.End.one_apply] at ha
        exact hn ha
      refine ⟨Nat.find h - 1, Nat.find_min h (by omega), ?_⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]
      exact Nat.find_spec h
    obtain ⟨r,hr,hz⟩ := ex
    let W := U ⊓ LinearMap.ker (D i)
    have inU (m : ℕ) : (D i ^ m) v ∈ U := by
      induction m with
      | zero => simpa using hv
      | succ m hm =>
        rw [pow_succ', Module.End.mul_apply]
        exact hu i hit _ hm
    have hw : (D i ^ r) v ∈ W := by
      rw [pow_succ',Module.End.mul_apply] at hz
      exact ⟨inU r,LinearMap.mem_ker.mpr hz⟩
    have hwc : ∀ j ∈ s, ∀ x ∈ W, D j x ∈ W := by
      intro j hj x hx
      refine ⟨hu j (sub hj) _ hx.1, LinearMap.mem_ker.mpr ?_⟩
      have hx0 := LinearMap.mem_ker.mp hx.2
      change (D i * D j) x = 0
      rw [(hc i hit j (sub hj)).eq,Module.End.mul_apply,hx0,map_zero]
    have hwk : ∀ j ∈ s, ∃ k : ℕ, (D j ^ k) ((D i ^ r) v) = 0 := by
      intro j hj
      obtain ⟨k,hk⟩ := he j (sub hj)
      refine ⟨k,?_⟩
      change (D j ^ k * D i ^ r) v = 0
      rw [(((hc j (sub hj) i hit).pow_left k).pow_right r).eq, Module.End.mul_apply,hk,map_zero]
    obtain ⟨w,hw',hn',hzero⟩ := ih W _ hw hr (fun j hj l hl => hc j (sub hj) l (sub hl)) hwc hwk
    refine ⟨w,hw'.1,hn',?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact LinearMap.mem_ker.mp hw'.2
    · exact hzero j hj
