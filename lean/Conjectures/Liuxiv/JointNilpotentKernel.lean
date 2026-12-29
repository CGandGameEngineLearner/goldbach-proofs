import Conjectures.Liuxiv.JointFitting

/-!
# Joint eigenvectors without a splitting or finiteness assumption on the family

Linear algebra in Step 7 of Proposition 25.2, pp. 387–388, liuxiv:2612.0205v2.
Minimality is imposed on invariant subspaces, not on subsets of the index type.
The functional detects a generalized vector and may vanish on every eigenvector.
-/

namespace Liuxiv.JointNilpotentKernel
open Module LinearMap
variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
variable [FiniteDimensional k V]

theorem exists_common_kernel (A : I → Module.End k V)
    (hc : ∀ i j, Commute (A i) (A j)) (U : Submodule k V) (hne : U ≠ ⊥)
    (hs : ∀ i x, x ∈ U → A i x ∈ U)
    (hn : ∀ i x, x ∈ U → ∃ n : ℕ, (A i ^ n) x = 0) :
    ∃ x ∈ U, x ≠ 0 ∧ ∀ i, A i x = 0 := by
  classical
  let good (W : Submodule k V) := W ≤ U ∧ W ≠ ⊥ ∧ ∀ j x, x ∈ W → A j x ∈ W
  have hex : ∃ n : ℕ, ∃ W : Submodule k V, good W ∧ finrank k W = n :=
    ⟨_, U, ⟨le_rfl, hne, hs⟩, rfl⟩
  obtain ⟨W, ⟨hWU, hW, hstable⟩, hmin⟩ := Nat.find_spec hex
  obtain ⟨x, hxW, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  refine ⟨x, hWU hxW, hx, ?_⟩
  intro i
  let L := W ⊓ ker (A i)
  have hL : L ≠ ⊥ := by
    intro hz
    have kill (n : ℕ) (y : V) (hy : y ∈ W) (he : (A i ^ n) y = 0) : y = 0 := by
      induction n generalizing y with
      | zero => simpa using he
      | succ n ih =>
        have hn' : A i y = 0 := ih (A i y) (hstable i y hy)
          (by rw [pow_succ, mul_apply_eq_comp] at he; exact he)
        have hyL : y ∈ L := ⟨hy, mem_ker.mpr hn'⟩
        rw [hz] at hyL
        simpa using hyL
    obtain ⟨n, he⟩ := hn i x (hWU hxW)
    exact hx (kill n x hxW he)
  have hg : good L := by
    refine ⟨le_trans inf_le_left hWU, hL, ?_⟩
    intro j y hy
    refine ⟨hstable j y hy.1, mem_ker.mpr ?_⟩
    have hxy : A i (A j y) = A j (A i y) := DFunLike.congr_fun (hc i j).eq y
    rw [hxy, mem_ker.mp hy.2, map_zero]
  have hLW : L = W := Submodule.eq_of_le_of_finrank_le inf_le_left
    (hmin.trans_le (Nat.find_min' hex ⟨L, hg, rfl⟩))
  have hxL : x ∈ L := hLW.symm ▸ hxW
  exact mem_ker.mp hxL.2

theorem exists_joint_eigenvector (T : I → Module.End k V)
    (hc : ∀ i j, Commute (T i) (T j)) (μ : I → k) (x : V) (hx : x ≠ 0)
    (h : ∀ i, ∃ n : ℕ, ((T i - μ i • 1) ^ n) x = 0) :
    ∃ y : V, y ≠ 0 ∧ ∀ i, T i y = μ i • y := by
  let A := fun i => T i - μ i • 1
  have ha : ∀ i j, Commute (A i) (A j) := by
    intro i j
    exact ((hc i j).sub_left ((Commute.one_left _).smul_left _)).sub_right
      ((Commute.one_right _).smul_right _)
  choose n hn using h
  let U := ⨅ i, ker (A i ^ n i)
  have hxU : x ∈ U := (Submodule.mem_iInf _).mpr fun i => mem_ker.mpr (hn i)
  have hne : U ≠ ⊥ := by
    intro h0
    rw [h0] at hxU
    exact hx (by simpa using hxU)
  have hs (j : I) (y : V) (hy : y ∈ U) : A j y ∈ U := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    have he : (A i ^ n i) (A j y) = A j ((A i ^ n i) y) :=
      DFunLike.congr_fun ((ha i j).pow_left (n i)).eq y
    rw [mem_ker, he, mem_ker.mp ((Submodule.mem_iInf _).mp hy i), map_zero]
  obtain ⟨y, _, hy, hall⟩ := exists_common_kernel A ha U hne hs
    (fun i z hz => ⟨n i, mem_ker.mp ((Submodule.mem_iInf _).mp hz i)⟩)
  refine ⟨y, hy, fun i => sub_eq_zero.mp ?_⟩
  exact hall i

theorem exists_joint_of_pairing (T : I → Module.End k V)
    (hc : ∀ i j, Commute (T i) (T j)) (μ : I → k) (ℓ : V →ₗ[k] k)
    (hℓ : ∀ i x, ℓ (T i x) = μ i * ℓ x) (x : V) (hx : ℓ x ≠ 0) :
    ∃ y : V, y ≠ 0 ∧ ∀ i, T i y = μ i • y := by
  let z := JointFitting.projector T hc μ x
  have hz : z ≠ 0 := by
    intro h0
    apply hx
    have he : ℓ z = ℓ x := JointFitting.pair_projector T hc μ ℓ hℓ x
    rw [← he, h0, map_zero]
  exact exists_joint_eigenvector T hc μ z hz fun i =>
    ⟨finrank k V, JointFitting.shift_pow_projector T hc μ i x⟩

end Liuxiv.JointNilpotentKernel
