import Mathlib

theorem Conjectures.Goldbach.Cond2FrobeniusTail : (∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (n k : ℕ) (e : OrthonormalBasis (Fin n) ℝ E) (T B : E →ₗ[ℝ] F),
  Module.finrank ℝ (LinearMap.range B) ≤ k →
  ∑ i ∈ Finset.Ico k n, T.singularValues i ^ 2 ≤
    ∑ j : Fin n, ‖T (e j) - B (e j)‖ ^ 2) := by
  classical
  intro E F _ _ _ _ _ _ n k e T B hr
  have hn : Module.finrank ℝ E = n := by
    simpa using Module.finrank_eq_card_basis e.toBasis
  -- Restrict to ker B, where the approximation error is T itself.
  let m := Module.finrank ℝ B.ker
  let f := stdOrthonormalBasis ℝ B.ker
  let u : Fin m → E := fun i => (f i : E)
  have hu : Orthonormal ℝ u :=
    f.orthonormal.comp_linearIsometry B.ker.subtypeₗᵢ
  have hbessel (x : E) : ∑ j : Fin m, (inner ℝ (u j) x)^2 ≤ ‖x‖^2 := by
    simpa using hu.sum_inner_products_le (s := Finset.univ) x
  have herror : ∑ j : Fin m, ‖T (u j)‖ ^ 2 ≤
      ∑ j : Fin n, ‖T (e j) - B (e j)‖ ^ 2 := by
    let D := T - B
    let b := stdOrthonormalBasis ℝ F
    have huD (j : Fin m) : T (u j) = D (u j) := by
      have hz : B (u j) = 0 := LinearMap.mem_ker.mp (f j).property
      simp only [D, LinearMap.sub_apply, hz, sub_zero]
    change _ ≤ ∑ j : Fin n, ‖D (e j)‖ ^ 2
    simp_rw [huD, ← b.sum_sq_inner_left]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin n))]
    refine Finset.sum_le_sum fun i _ => ?_
    simp_rw [← D.adjoint_inner_right, e.sum_sq_inner_right]
    exact hbessel _
  -- In an eigenbasis of T* T, the kernel contributes a weight in [0,1]
  -- per direction. Its total mass is the nullity of B.
  let v := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  let w : Fin n → ℝ := fun i => ∑ j : Fin m, (inner ℝ (u j) (v i))^2
  have hw0 (i : Fin n) : 0 ≤ w i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw1 (i : Fin n) : w i ≤ 1 := by
    simpa only [v.norm_eq_one, one_pow] using hbessel (v i)
  have hmass : ∑ i : Fin n, w i = (m : ℝ) := by
    unfold w
    rw [Finset.sum_comm]
    simp [v.sum_sq_inner_left, hu.norm_eq_one]
  let a : ℕ → ℝ := fun i => T.singularValues i ^ 2
  have hspec (x : E) : ∑ i : Fin n, a i * (inner ℝ x (v i))^2 = ‖T x‖^2 := by
    let A := T.adjoint ∘ₗ T
    have hav (i : Fin n) : A (v i) = a i • v i := by
      dsimp only [a, A, v]
      rw [T.sq_singularValues_fin hn i]
      exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i
    have hxx : inner ℝ x (A x) = ‖T x‖^2 := by
      rw [show A x = T.adjoint (T x) from rfl, T.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    rw [← hxx, ← v.sum_inner_mul_inner x (A x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsym : inner ℝ (A (v i)) x = inner ℝ (v i) (A x) :=
      T.isSymmetric_adjoint_comp_self (v i) x
    rw [← hsym, hav, real_inner_smul_left, real_inner_comm x (v i)]
    ring
  have henergy : ∑ i : Fin n, a i * w i = ∑ j : Fin m, ‖T (u j)‖ ^ 2 := by
    unfold w
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hspec (u j)
  -- Compare with the indicator of the tail, using a k as the threshold.
  have htail (g : ℕ → ℝ) :
      (∑ i : Fin n, if k ≤ i.val then g i.val else 0) =
        ∑ i ∈ Finset.Ico k n, g i := by
    have hf : (Finset.range n).filter (fun i => k ≤ i) = Finset.Ico k n := by
      ext i
      simp [and_comm]
    rw [Fin.sum_univ_eq_sum_range (fun i => if k ≤ i then g i else 0) n,
      ← Finset.sum_filter, hf]
  have hcnt : (∑ i : Fin n, if k ≤ i.val then (1 : ℝ) else 0) ≤ ∑ i : Fin n, w i := by
    rw [htail (fun _ => 1), hmass, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
    have hrn := B.finrank_range_add_finrank_ker
    have hm : n - k ≤ m := by unfold m; omega
    exact_mod_cast hm
  have hmono : Antitone a := by
    intro i j hij
    exact pow_le_pow_left₀ (T.singularValues_nonneg j) (T.singularValues_antitone hij) 2
  have hterm (i : Fin n) :
      (if k ≤ i.val then a i else 0) ≤
        a i * w i + a k * ((if k ≤ i.val then (1 : ℝ) else 0) - w i) := by
    by_cases hi : k ≤ i.val
    · rw [if_pos hi, if_pos hi]
      linarith only [mul_nonneg (sub_nonneg.mpr (hmono hi)) (sub_nonneg.mpr (hw1 i))]
    · rw [if_neg hi, if_neg hi]
      linarith only [mul_nonneg (sub_nonneg.mpr (hmono (le_of_not_ge hi))) (hw0 i)]
  change (∑ i ∈ Finset.Ico k n, a i) ≤ _
  rw [← htail]
  refine le_trans (Finset.sum_le_sum fun i _ => hterm i) ?_
  rw [Finset.sum_add_distrib, henergy, ← Finset.mul_sum, Finset.sum_sub_distrib]
  exact (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hcnt))).trans herror
