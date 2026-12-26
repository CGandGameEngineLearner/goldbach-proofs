import Mathlib

theorem Conjectures.GeneralizedRamanujan.LeviEigenvector : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (d : ℕ) (T : Fin d → Module.End ℂ V) (z : Fin d → ℂ) (A B : Module.End ℂ V) (a b : ℂ) (m n : ℕ) (v : V), v ≠ 0 → ((A-a • 1)^m) v=0 → ((B-b • 1)^n) v=0 → (∀ i, Commute (T i) A ∧ Commute (T i) B) → (∀ i j, Commute (T i) (T j)) → (∀ i, ∃ k : ℕ, ((T i-z i • 1)^k) v=0) → ∃ w : V, w ≠ 0 ∧ ((A-a • 1)^m) w=0 ∧ ((B-b • 1)^n) w=0 ∧ ∀ i, T i w=z i • w) := by
  -- The first step uses our finite induction proof of JointKernel.
  have joint : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (I : Type) (s : Finset I) (D : I → Module.End ℂ V) (U : Submodule ℂ V) (v : V), v ∈ U → v ≠ 0 → (∀ i ∈ s, ∀ j ∈ s, Commute (D i) (D j)) → (∀ i ∈ s, ∀ x ∈ U, D i x ∈ U) → (∀ i ∈ s, ∃ k : ℕ, (D i^k) v=0) → ∃ w ∈ U, w ≠ 0 ∧ ∀ i ∈ s, D i w=0 := by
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
  intro V _ _ d T z A B a b m n v hn ha hb hab ht hv
  let P := (A-a • (1 : Module.End ℂ V))^m
  let Q := (B-b • (1 : Module.End ℂ V))^n
  let U := LinearMap.ker P ⊓ LinearMap.ker Q
  let D := fun i => T i-z i • (1 : Module.End ℂ V)
  have cd (X Y : Module.End ℂ V) (x y : ℂ) (h : Commute X Y) :
      Commute (X-x • 1) (Y-y • 1) := by
    unfold Commute SemiconjBy
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h.eq]
    simp only [smul_sub, smul_smul]
    rw [mul_comm x y]
    abel
  have cp (i : Fin d) : Commute (D i) P := (cd _ _ _ _ (hab i).1).pow_right _
  have cq (i : Fin d) : Commute (D i) Q := (cd _ _ _ _ (hab i).2).pow_right _
  have keep (i : Fin d) (x : V) (hx : x ∈ U) : D i x ∈ U := by
    have hx1 := LinearMap.mem_ker.mp hx.1
    have hx2 := LinearMap.mem_ker.mp hx.2
    refine ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
    · change (P * D i) x = 0
      rw [(cp i).symm.eq,Module.End.mul_apply,hx1,map_zero]
    · change (Q * D i) x = 0
      rw [(cq i).symm.eq,Module.End.mul_apply,hx2,map_zero]
  have hu : v ∈ U := ⟨LinearMap.mem_ker.mpr ha,LinearMap.mem_ker.mpr hb⟩
  obtain ⟨w,hw,hw0,hwT⟩ := joint V (Fin d) Finset.univ D U v hu hn
    (fun i _ j _ => cd _ _ _ _ (ht i j)) (fun i _ => keep i) (fun i _ => hv i)
  refine ⟨w,hw0,LinearMap.mem_ker.mp hw.1,LinearMap.mem_ker.mp hw.2,?_⟩
  intro i
  simpa [D,sub_eq_zero] using hwT i (Finset.mem_univ _)
