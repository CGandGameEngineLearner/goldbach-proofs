import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

private lemma geom_sum_real_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ k ≤ 1 / (1 - r) := by
  have hident : (1 - r) * ∑ k ∈ Finset.range m, r ^ k = 1 - r ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have h1r : 0 < 1 - r := by linarith
  have hpow : 0 ≤ r ^ m := pow_nonneg hr0 m
  rw [le_div_iff₀ h1r]
  linarith

theorem Conjectures.Collatz.ShellTiltedDictionary : (by
  classical
  exact (∀ (n : ℕ) (S : Finset (Fin n → ℕ)) (z u : ℝ),
      0 < z → 0 ≤ u → z * u < 1 →
      (∀ w ∈ S, ∀ i, 0 < w i) →
      (∑ w ∈ S, z ^ (∑ i, (w i - 1)) * u ^ (∑ i, (w i - 2))) ≤
        (1 + z / (1 - z * u)) ^ n)) := by
  classical
  intro n S z u hz hu hzu hpos
  let f : ℕ → ℝ := fun a => z ^ (a - 1) * u ^ (a - 2)
  have hf_nn : ∀ a : ℕ, 0 ≤ f a := fun a =>
    mul_nonneg (pow_nonneg (le_of_lt hz) _) (pow_nonneg hu _)
  have hterm : ∀ w : Fin n → ℕ,
      z ^ (∑ i : Fin n, (w i - 1)) * u ^ (∑ i : Fin n, (w i - 2)) = ∏ i : Fin n, f (w i) := by
    intro w
    dsimp only [f]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  let H : ℕ := 1 + S.sup (fun w => Finset.univ.sup w)
  let Box : Finset (Fin n → ℕ) := Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 H)
  have hS_sub : S ⊆ Box := by
    intro w hw
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    refine ⟨hpos w hw i, ?_⟩
    have h1 : w i ≤ Finset.univ.sup w := Finset.le_sup (f := w) (Finset.mem_univ i)
    have h2 : Finset.univ.sup w ≤ S.sup (fun w => Finset.univ.sup w) := Finset.le_sup (f := fun w => Finset.univ.sup w) hw
    omega
  have hbox_sum : ∑ w ∈ Box, ∏ i : Fin n, f (w i) = (∑ a ∈ Finset.Icc 1 H, f a) ^ n := by
    have h2 : ∏ _i : Fin n, (∑ a ∈ Finset.Icc 1 H, f a) = ∑ w ∈ Box, ∏ i : Fin n, f (w i) :=
      Finset.prod_univ_sum (t := fun _ : Fin n => Finset.Icc 1 H) (f := fun _ a => f a)
    rw [← h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hletter_le : ∑ a ∈ Finset.Icc 1 H, f a ≤ 1 + z / (1 - z * u) := by
    have hIcc : Finset.Icc 1 H = insert 1 ((Finset.range (H - 1)).image (fun k => k + 2)) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        by_cases ha1 : a = 1
        · exact Or.inl ha1
        · exact Or.inr ⟨a - 2, by omega, by omega⟩
      · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
    have hnot : (1 : ℕ) ∉ (Finset.range (H - 1)).image (fun k => k + 2) := by
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro k _; omega
    rw [hIcc, Finset.sum_insert hnot]
    have hf1 : f 1 = 1 := by simp [f]
    have hinj : Function.Injective (fun k : ℕ => k + 2) := fun a b h => by dsimp only at h; omega
    rw [hf1, Finset.sum_image (fun a _ b _ h => hinj h)]
    have hfk : ∀ k : ℕ, f (k + 2) = z * (z * u) ^ k := by
      intro k
      dsimp only [f]
      have h1 : k + 2 - 1 = k + 1 := by omega
      have h2 : k + 2 - 2 = k := by omega
      rw [h1, h2, pow_succ', mul_pow]
      ring
    simp_rw [hfk]
    rw [← Finset.mul_sum]
    have hgeom := geom_sum_real_le (z * u) (mul_nonneg (le_of_lt hz) hu) hzu (H - 1)
    have hm := mul_le_mul_of_nonneg_left hgeom (le_of_lt hz)
    have hdiv : z * (1 / (1 - z * u)) = z / (1 - z * u) := by ring
    linarith
  have hletter_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 H, f a := Finset.sum_nonneg (fun a _ => hf_nn a)
  calc ∑ w ∈ S, z ^ (∑ i : Fin n, (w i - 1)) * u ^ (∑ i : Fin n, (w i - 2))
      = ∑ w ∈ S, ∏ i : Fin n, f (w i) := Finset.sum_congr rfl (fun w _ => hterm w)
    _ ≤ ∑ w ∈ Box, ∏ i : Fin n, f (w i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun w _ _ => Finset.prod_nonneg (fun i _ => hf_nn (w i)))
    _ = (∑ a ∈ Finset.Icc 1 H, f a) ^ n := hbox_sum
    _ ≤ (1 + z / (1 - z * u)) ^ n := pow_le_pow_left₀ hletter_nn hletter_le n
