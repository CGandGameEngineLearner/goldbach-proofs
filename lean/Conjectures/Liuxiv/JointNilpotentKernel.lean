import Conjectures.Liuxiv.JointFitting

/-!
# Common kernels and a prescribed joint eigenvalue

The linear algebra in Jihao Liu, liuxiv:2612.0205v2, Proposition 25.2,
Step 7 (pp. 387–388). The index type may be infinite or empty.
-/

namespace Liuxiv.JointNilpotentKernel

open Module LinearMap

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
variable [FiniteDimensional k V]

/-- On a minimal nonzero stable subspace each individual kernel is nonzero
by local nilpotence, and is stable under the whole family by commutation. -/
theorem exists_common_kernel (A : I → Module.End k V)
    (hc : ∀ i j, Commute (A i) (A j)) (U : Submodule k V) (hne : U ≠ ⊥)
    (hs : ∀ i x, x ∈ U → A i x ∈ U)
    (hn : ∀ i x, x ∈ U → ∃ n : ℕ, (A i ^ n) x = 0) :
    ∃ x ∈ U, x ≠ 0 ∧ ∀ i, A i x = 0 := by
  classical
  let good (M : Submodule k V) :=
    M ≤ U ∧ M ≠ ⊥ ∧ ∀ i x, x ∈ M → A i x ∈ M
  have ex : ∃ n : ℕ, ∃ M, good M ∧ finrank k M = n :=
    ⟨_, U, ⟨le_rfl, hne, hs⟩, rfl⟩
  obtain ⟨M, ⟨hMU, hM, stable⟩, hdim⟩ := Nat.find_spec ex
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  refine ⟨x, hMU hx, hx0, ?_⟩
  intro i
  have hne' : M ⊓ ker (A i) ≠ ⊥ := by
    intro hz
    have hp (n : ℕ) : (A i ^ n) x ∈ M ∧ (A i ^ n) x ≠ 0 := by
      induction n with
      | zero => simpa using And.intro hx hx0
      | succ n ih =>
        rw [pow_succ']
        refine ⟨stable i _ ih.1, fun h => ih.2 ?_⟩
        have hm : (A i ^ n) x ∈ M ⊓ ker (A i) := ⟨ih.1, mem_ker.mpr h⟩
        rwa [hz, Submodule.mem_bot] at hm
    obtain ⟨n, hzero⟩ := hn i x (hMU hx)
    exact (hp n).2 hzero
  have hg : good (M ⊓ ker (A i)) := by
    refine ⟨inf_le_left.trans hMU, hne', ?_⟩
    intro j y hy
    refine ⟨stable j y hy.1, mem_ker.mpr ?_⟩
    have e : A i (A j y) = A j (A i y) := DFunLike.congr_fun (hc i j).eq y
    rw [e, mem_ker.mp hy.2, map_zero]
  have heq : M ⊓ ker (A i) = M :=
    Submodule.eq_of_le_of_finrank_le inf_le_left
      (hdim.trans_le (Nat.find_min' ex ⟨_, hg, rfl⟩))
  exact mem_ker.mp (show x ∈ M ⊓ ker (A i) from heq.symm ▸ hx).2

/-- Extract a genuine joint eigenvector in the specified primary component. -/
theorem exists_joint_eigenvector (T : I → Module.End k V)
    (hc : ∀ i j, Commute (T i) (T j)) (μ : I → k) (x : V) (hx : x ≠ 0)
    (h : ∀ i, ∃ n : ℕ, ((T i - μ i • 1) ^ n) x = 0) :
    ∃ y : V, y ≠ 0 ∧ ∀ i, T i y = μ i • y := by
  let A (i : I) := T i - μ i • (1 : Module.End k V)
  have comm (i j : I) : Commute (A i) (A j) :=
    ((hc i j).sub_left ((Commute.one_left _).smul_left _)).sub_right
      ((Commute.one_right _).smul_right _)
  let U := ⨅ i, ker (A i ^ finrank k V)
  have hxU : x ∈ U := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    obtain ⟨n, hn⟩ := h i
    exact Module.End.ker_pow_le_ker_pow_finrank (A i) n (mem_ker.mpr hn)
  have hne : U ≠ ⊥ := by
    intro he
    apply hx
    rwa [he, Submodule.mem_bot] at hxU
  have hn (i : I) (y : V) (hy : y ∈ U) : (A i ^ finrank k V) y = 0 :=
    mem_ker.mp ((Submodule.mem_iInf _).mp hy i)
  have stable (i : I) (y : V) (hy : y ∈ U) : A i y ∈ U := by
    apply (Submodule.mem_iInf _).mpr
    intro j
    have e : (A j ^ finrank k V) (A i y) = A i ((A j ^ finrank k V) y) :=
      DFunLike.congr_fun ((comm j i).pow_left _).eq y
    exact mem_ker.mpr (e.trans (by rw [hn j y hy, map_zero]))
  obtain ⟨y, _, hy, hzero⟩ :=
    exists_common_kernel A comm U hne stable (fun i z hz => ⟨_, hn i z hz⟩)
  refine ⟨y, hy, fun i => sub_eq_zero.mp ?_⟩
  simpa [A] using hzero i

/-- The joint Fitting projector preserves the pairing. The final eigenvector
need not itself be detected by the functional. -/
theorem exists_joint_of_pairing (T : I → Module.End k V)
    (hc : ∀ i j, Commute (T i) (T j)) (μ : I → k) (ℓ : V →ₗ[k] k)
    (hℓ : ∀ i x, ℓ (T i x) = μ i * ℓ x) (x : V) (hx : ℓ x ≠ 0) :
    ∃ y : V, y ≠ 0 ∧ ∀ i, T i y = μ i • y := by
  have hne : JointFitting.projector T hc μ x ≠ 0 := by
    intro hzero
    apply hx
    rw [← JointFitting.pair_projector T hc μ ℓ hℓ x, hzero, map_zero]
  exact exists_joint_eigenvector T hc μ _ hne
    (fun i => ⟨_, JointFitting.shift_pow_projector T hc μ i x⟩)

end Liuxiv.JointNilpotentKernel
