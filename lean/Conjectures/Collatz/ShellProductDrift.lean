import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

private lemma nat_prod_pos {α : Type*} (s : Finset α) (f : α → ℕ) (h : ∀ x ∈ s, 0 < f x) :
    0 < ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (h a (Finset.mem_insert_self a s)) (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

private lemma odd_prod_telescope (r : ℕ) :
    ∏ t ∈ Finset.range (r + 1), (2 * t + 3) = (2 * r + 3) * ∏ t ∈ Finset.range (r + 1), (2 * t + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    conv_lhs => rw [Finset.prod_range_succ]
    conv_rhs => rw [Finset.prod_range_succ]
    rw [ih]
    ring

private lemma cube_edge_le (u : ℕ) (hu : 1 ≤ u) :
    (3 * u + 1) ^ 3 ≤ 27 * u ^ 2 * (u + 2) := by
  have h1 : 9 * u + 1 ≤ 27 * u ^ 2 := by nlinarith
  have h2 : (3 * u + 1) ^ 3 + (27 * u ^ 2 - (9 * u + 1)) = 27 * u ^ 2 * (u + 2) := by
    have : (3 * u + 1) ^ 3 = 27 * u ^ 3 + 27 * u ^ 2 + 9 * u + 1 := by ring
    have : 27 * u ^ 2 * (u + 2) = 27 * u ^ 3 + 54 * u ^ 2 := by ring
    omega
  omega

private lemma prod_shift_telescope (f : ℕ → ℕ) (n : ℕ) :
    f 0 * ∏ i ∈ Finset.range n, f (i + 1) = (∏ i ∈ Finset.range n, f i) * f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [Finset.prod_range_succ]
    conv_rhs => rw [Finset.prod_range_succ]
    rw [← mul_assoc, ih]

theorem Conjectures.Collatz.ShellProductDrift : (by
  classical
  exact (let arc := fun (K : ℕ) (x a : ℕ → ℕ) =>
      0 < K ∧ Set.InjOn x (Set.Iio K) ∧ (∀ i < K, x i % 2 = 1) ∧
      (∀ i < K - 1, 0 < a i ∧ 2 ^ a i * x (i+1) = 3 * x i + 1);
    ∀ (K : ℕ) (x a : ℕ → ℕ), arc K x a →
    let M := (Finset.range K).sup x;
    let s := ∑ i ∈ Finset.range (K - 1), a i;
    (2 ^ s * x (K - 1)) ^ 3 ≤ (3 ^ (K - 1) * x 0) ^ 3 * (M + 2))) := by
  classical
  dsimp only
  intro K x a harc
  rcases harc with ⟨hK, hinj, hodd, hedge⟩
  set M := (Finset.range K).sup x
  set s := ∑ i ∈ Finset.range (K - 1), a i
  have hxpos : ∀ i < K, 0 < x i := fun i hi => by have := hodd i hi; omega
  have hM_odd : M % 2 = 1 := by
    obtain ⟨i0, hi0, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range K) (Finset.nonempty_range_iff.mpr (by omega)) x
    have hi0K : i0 < K := Finset.mem_range.mp hi0
    have hMeq : M = x i0 := hsup
    rw [hMeq]
    exact hodd i0 hi0K
  -- Step 1: Product of cubed edge equations
  have hprod_le :
      (2 ^ s) ^ 3 * (∏ i ∈ Finset.range (K - 1), x (i + 1) ^ 3) ≤
      (3 ^ (K - 1)) ^ 3 * (∏ i ∈ Finset.range (K - 1), x i ^ 2) * (∏ i ∈ Finset.range (K - 1), (x i + 2)) := by
    have hL : (2 ^ s) ^ 3 * (∏ i ∈ Finset.range (K - 1), x (i + 1) ^ 3) =
        ∏ i ∈ Finset.range (K - 1), (2 ^ a i * x (i + 1)) ^ 3 := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
      congr 1
      exact (Finset.prod_pow _ _ _).symm
    have hR : (3 ^ (K - 1)) ^ 3 * (∏ i ∈ Finset.range (K - 1), x i ^ 2) * (∏ i ∈ Finset.range (K - 1), (x i + 2)) =
        ∏ i ∈ Finset.range (K - 1), (27 * x i ^ 2 * (x i + 2)) := by
      have h27 : (3 ^ (K - 1)) ^ 3 = ∏ _i ∈ Finset.range (K - 1), (27 : ℕ) := by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [h27, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [hL, hR]
    apply Finset.prod_le_prod'
    intro i hi
    have hi' : i < K - 1 := Finset.mem_range.mp hi
    rw [(hedge i hi').2]
    exact cube_edge_le (x i) (hxpos i (by omega))
  -- Step 2: Telescope x_i^3 and cancel ∏ x_i^2
  have htele := prod_shift_telescope (fun i => x i ^ 3) (K - 1)
  have hstep2 : (2 ^ s * x (K - 1)) ^ 3 * (∏ i ∈ Finset.range (K - 1), x i) ≤
      (3 ^ (K - 1) * x 0) ^ 3 * (∏ i ∈ Finset.range (K - 1), (x i + 2)) := by
    have hsq_pos : 0 < ∏ i ∈ Finset.range (K - 1), x i ^ 2 := by
      apply nat_prod_pos
      intro i hi
      exact pow_pos (hxpos i (by have := Finset.mem_range.mp hi; omega)) 2
    have hcube_split : ∏ i ∈ Finset.range (K - 1), x i ^ 3 =
        (∏ i ∈ Finset.range (K - 1), x i ^ 2) * (∏ i ∈ Finset.range (K - 1), x i) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _; ring
    apply Nat.le_of_mul_le_mul_right _ hsq_pos
    calc (2 ^ s * x (K - 1)) ^ 3 * (∏ i ∈ Finset.range (K - 1), x i) * (∏ i ∈ Finset.range (K - 1), x i ^ 2)
        = (2 ^ s) ^ 3 * ((∏ i ∈ Finset.range (K - 1), x i ^ 3) * x (K - 1) ^ 3) := by
            rw [hcube_split, mul_pow]; ring
      _ = (2 ^ s) ^ 3 * (x 0 ^ 3 * ∏ i ∈ Finset.range (K - 1), x (i + 1) ^ 3) := by rw [← htele]
      _ = x 0 ^ 3 * ((2 ^ s) ^ 3 * ∏ i ∈ Finset.range (K - 1), x (i + 1) ^ 3) := by ring
      _ ≤ x 0 ^ 3 * ((3 ^ (K - 1)) ^ 3 * (∏ i ∈ Finset.range (K - 1), x i ^ 2) *
            (∏ i ∈ Finset.range (K - 1), (x i + 2))) := Nat.mul_le_mul_left _ hprod_le
      _ = (3 ^ (K - 1) * x 0) ^ 3 * (∏ i ∈ Finset.range (K - 1), (x i + 2)) *
            (∏ i ∈ Finset.range (K - 1), x i ^ 2) := by rw [mul_pow]; ring
  -- Step 3: Fill missing odd integers up to M and telescope ∏ (u + 2) ≤ (M + 2) * ∏ u
  let T : Finset ℕ := (Finset.range (K - 1)).image x
  let Odds : Finset ℕ := (Finset.range (M / 2 + 1)).image (fun t => 2 * t + 1)
  have hinj_sub : Set.InjOn x (Finset.range (K - 1) : Set ℕ) := by
    intro i hi j hj heq
    exact hinj (by have := Finset.mem_range.mp hi; change i < K; omega)
               (by have := Finset.mem_range.mp hj; change j < K; omega) heq
  have hT_sub : T ⊆ Odds := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    have hiK : i < K := by have := Finset.mem_range.mp hi; omega
    have hxi_odd := hodd i hiK
    have hxi_le : x i ≤ M := Finset.le_sup (f := x) (Finset.mem_range.mpr hiK)
    refine Finset.mem_image.mpr ⟨x i / 2, Finset.mem_range.mpr (by omega), by omega⟩
  have hOdds_tele : ∏ u ∈ Odds, (u + 2) = (M + 2) * ∏ u ∈ Odds, u := by
    have hinj2 : Function.Injective (fun t : ℕ => 2 * t + 1) := fun a b h => by dsimp only at h; omega
    unfold Odds
    rw [Finset.prod_image (fun a _ b _ h => hinj2 h), Finset.prod_image (fun a _ b _ h => hinj2 h)]
    have h2 : 2 * (M / 2) + 3 = M + 2 := by omega
    have htel := odd_prod_telescope (M / 2)
    rw [h2] at htel
    simpa [add_assoc] using htel
  have hT_bound : ∏ u ∈ T, (u + 2) ≤ (M + 2) * ∏ u ∈ T, u := by
    have hdiff_pos : 0 < ∏ u ∈ Odds \ T, u := by
      apply nat_prod_pos
      intro u hu
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hu).1 with ⟨t, _, rfl⟩
      omega
    have hdiff_le : ∏ u ∈ Odds \ T, u ≤ ∏ u ∈ Odds \ T, (u + 2) :=
      Finset.prod_le_prod' (fun u _ => by omega)
    apply Nat.le_of_mul_le_mul_right _ hdiff_pos
    calc (∏ u ∈ T, (u + 2)) * (∏ u ∈ Odds \ T, u)
        ≤ (∏ u ∈ T, (u + 2)) * (∏ u ∈ Odds \ T, (u + 2)) := Nat.mul_le_mul_left _ hdiff_le
      _ = ∏ u ∈ Odds, (u + 2) := by rw [mul_comm, Finset.prod_sdiff hT_sub]
      _ = (M + 2) * ∏ u ∈ Odds, u := hOdds_tele
      _ = (M + 2) * ((∏ u ∈ Odds \ T, u) * ∏ u ∈ T, u) := by rw [Finset.prod_sdiff hT_sub]
      _ = (M + 2) * (∏ u ∈ T, u) * (∏ u ∈ Odds \ T, u) := by ring
  have hprod_x_eq : ∏ i ∈ Finset.range (K - 1), x i = ∏ u ∈ T, u :=
    (Finset.prod_image (f := fun u : ℕ => u) (fun i hi j hj h => hinj_sub hi hj h)).symm
  have hprod_x2_eq : ∏ i ∈ Finset.range (K - 1), (x i + 2) = ∏ u ∈ T, (u + 2) :=
    (Finset.prod_image (f := fun u : ℕ => u + 2) (fun i hi j hj h => hinj_sub hi hj h)).symm
  have hxprod_pos : 0 < ∏ i ∈ Finset.range (K - 1), x i := by
    apply nat_prod_pos
    intro i hi
    exact hxpos i (by have := Finset.mem_range.mp hi; omega)
  apply Nat.le_of_mul_le_mul_right _ hxprod_pos
  calc (2 ^ s * x (K - 1)) ^ 3 * (∏ i ∈ Finset.range (K - 1), x i)
      ≤ (3 ^ (K - 1) * x 0) ^ 3 * (∏ i ∈ Finset.range (K - 1), (x i + 2)) := hstep2
    _ = (3 ^ (K - 1) * x 0) ^ 3 * (∏ u ∈ T, (u + 2)) := by rw [hprod_x2_eq]
    _ ≤ (3 ^ (K - 1) * x 0) ^ 3 * ((M + 2) * ∏ u ∈ T, u) := Nat.mul_le_mul_left _ hT_bound
    _ = (3 ^ (K - 1) * x 0) ^ 3 * (M + 2) * (∏ i ∈ Finset.range (K - 1), x i) := by
          rw [← hprod_x_eq]; ring
