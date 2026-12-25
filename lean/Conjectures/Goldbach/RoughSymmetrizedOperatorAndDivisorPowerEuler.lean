import Mathlib

namespace GB57

lemma euler_prod (P : Finset ℕ) (M k : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    (∑ e : {p // p ∈ P} → Fin (M + 1),
      ∏ p : {p // p ∈ P}, ((((e p).val : ℝ) + 1) ^ k / ((p.val : ℝ) ^ (e p).val))) =
      ∏ p ∈ P, ∑ a ∈ Finset.range (M + 1), (((a : ℝ) + 1) ^ k / ((p : ℝ) ^ a)) := by
  classical
  have hprod :
      (∏ p ∈ P, ∑ a ∈ Finset.range (M + 1), (((a : ℝ) + 1) ^ k / ((p : ℝ) ^ a))) =
      ∏ p : {p // p ∈ P}, ∑ a : Fin (M + 1),
        ((((a.val : ℕ) : ℝ) + 1) ^ k / ((p.val : ℝ) ^ (a.val : ℕ))) := by
    rw [Finset.prod_subtype P (fun x => Iff.rfl)
      (fun p => ∑ a ∈ Finset.range (M + 1), (((a : ℝ) + 1) ^ k / ((p : ℝ) ^ a)))]
    apply Finset.prod_congr rfl
    intro p hp
    exact (Fin.sum_univ_eq_sum_range
      (fun a : ℕ => (((a : ℝ) + 1) ^ k / ((p.val : ℝ) ^ a))) (M + 1)).symm
  have hsum :
      (∑ e : {p // p ∈ P} → Fin (M + 1),
        ∏ p : {p // p ∈ P}, ((((e p).val : ℝ) + 1) ^ k / ((p.val : ℝ) ^ (e p).val))) =
      ∏ p : {p // p ∈ P}, ∑ a : Fin (M + 1),
        ((((a.val : ℕ) : ℝ) + 1) ^ k / ((p.val : ℝ) ^ (a.val : ℕ))) := by
    exact (Fintype.prod_sum
      (fun (p : {p // p ∈ P}) (a : Fin (M + 1)) =>
        ((((a.val : ℕ) : ℝ) + 1) ^ k / ((p.val : ℝ) ^ (a.val : ℕ))))).symm
  exact hsum.trans hprod.symm

lemma geom_bound (M : ℕ) (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    (∑ a ∈ Finset.range (M + 1), ((a : ℝ) + 1) * r ^ a) ≤ 1 / (1 - r) ^ 2 ∧
    (∑ a ∈ Finset.range (M + 1), ((a : ℝ) + 1) ^ 2 * r ^ a) ≤
      (1 + r) / (1 - r) ^ 3 := by
  have hn : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hgeom : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (K := ℝ) (ξ := r) hn
  have hcoe : HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) hn
  have hsq : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n)
      (r * (1 + r) / (1 - r) ^ 3) :=
    hasSum_sq_mul_geometric_of_norm_lt_one (𝕜 := ℝ) hn
  have hS0 : Summable (fun n : ℕ => r ^ n) := hgeom.summable
  have hS1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := hcoe.summable
  have hS2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) := hsq.summable
  have hpow : ∀ n : ℕ, 0 ≤ r ^ n := fun n => pow_nonneg h0 n
  have hb0 : (∑ a ∈ Finset.range (M + 1), r ^ a) ≤ ∑' n : ℕ, r ^ n :=
    hS0.sum_le_tsum (Finset.range (M + 1)) (fun n hn => hpow n)
  have hb1 : (∑ a ∈ Finset.range (M + 1), (a : ℝ) * r ^ a) ≤
      ∑' n : ℕ, (n : ℝ) * r ^ n :=
    hS1.sum_le_tsum (Finset.range (M + 1))
      (fun n hn => mul_nonneg (Nat.cast_nonneg n) (hpow n))
  have hb2 : (∑ a ∈ Finset.range (M + 1), (a : ℝ) ^ 2 * r ^ a) ≤
      ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n :=
    hS2.sum_le_tsum (Finset.range (M + 1))
      (fun n hn => mul_nonneg (sq_nonneg (n : ℝ)) (hpow n))
  have hne : (1 - r) ≠ 0 := by linarith
  constructor
  · calc
      (∑ a ∈ Finset.range (M + 1), ((a : ℝ) + 1) * r ^ a)
          = ∑ a ∈ Finset.range (M + 1), ((a : ℝ) * r ^ a + r ^ a) := by
            apply Finset.sum_congr rfl
            intro a ha
            ring
      _ = (∑ a ∈ Finset.range (M + 1), (a : ℝ) * r ^ a) +
            ∑ a ∈ Finset.range (M + 1), r ^ a := by
            rw [Finset.sum_add_distrib]
      _ ≤ (∑' n : ℕ, (n : ℝ) * r ^ n) + ∑' n : ℕ, r ^ n :=
            by exact add_le_add hb1 hb0
      _ = r / (1 - r) ^ 2 + (1 - r)⁻¹ := by
            rw [hcoe.tsum_eq, hgeom.tsum_eq]
      _ = 1 / (1 - r) ^ 2 := by
            field_simp [hne]
            ring
  · calc
      (∑ a ∈ Finset.range (M + 1), ((a : ℝ) + 1) ^ 2 * r ^ a)
          = ∑ a ∈ Finset.range (M + 1),
              ((a : ℝ) ^ 2 * r ^ a + 2 * ((a : ℝ) * r ^ a) + r ^ a) := by
            apply Finset.sum_congr rfl
            intro a ha
            ring
      _ = (∑ a ∈ Finset.range (M + 1), (a : ℝ) ^ 2 * r ^ a) +
            2 * (∑ a ∈ Finset.range (M + 1), (a : ℝ) * r ^ a) +
            ∑ a ∈ Finset.range (M + 1), r ^ a := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            rw [← Finset.mul_sum]
      _ ≤ (∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n) +
            2 * (∑' n : ℕ, (n : ℝ) * r ^ n) + ∑' n : ℕ, r ^ n := by
            gcongr
      _ = r * (1 + r) / (1 - r) ^ 3 + 2 * (r / (1 - r) ^ 2) + (1 - r)⁻¹ := by
            rw [hsq.tsum_eq, hcoe.tsum_eq, hgeom.tsum_eq]
      _ = (1 + r) / (1 - r) ^ 3 := by
            field_simp [hne]
            ring

lemma divisor_power_bound (Y k : ℕ) (hY : 1 ≤ Y) :
    (∑ n ∈ Finset.Icc 1 Y, (n.divisors.card : ℝ) ^ k) ≤
      (Y : ℝ) * (∑ n ∈ Finset.Icc 1 Y, (n.divisors.card : ℝ) ^ k / (n : ℝ)) := by
  classical
  calc
    (∑ n ∈ Finset.Icc 1 Y, (n.divisors.card : ℝ) ^ k)
        = ∑ n ∈ Finset.Icc 1 Y,
            (n : ℝ) * ((n.divisors.card : ℝ) ^ k / (n : ℝ)) := by
          apply Finset.sum_congr rfl
          intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnpos : (n : ℝ) ≠ 0 := by
            exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn1))
          field_simp
    _ ≤ ∑ n ∈ Finset.Icc 1 Y,
          (Y : ℝ) * ((n.divisors.card : ℝ) ^ k / (n : ℝ)) := by
          apply Finset.sum_le_sum
          intro n hn
          have hnY : (n : ℝ) ≤ (Y : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp hn).2
          have hnonneg : 0 ≤ (n.divisors.card : ℝ) ^ k / (n : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right hnY hnonneg
    _ = (Y : ℝ) * (∑ n ∈ Finset.Icc 1 Y,
          (n.divisors.card : ℝ) ^ k / (n : ℝ)) := by
          rw [Finset.mul_sum]

lemma divisor_total_bound (Y : ℕ) (hY : 1 ≤ Y) :
    (∑ n ∈ Finset.Icc 1 Y, (n.divisors.card : ℝ)) ≤
      (Y : ℝ) * (∑ d ∈ Finset.Icc 1 Y, (1 : ℝ) / (d : ℝ)) := by
  classical
  have hstep :
      (∑ n ∈ Finset.Icc 1 Y, (n.divisors.card : ℝ))
        = ∑ n ∈ Finset.Icc 1 Y, ∑ d ∈ Finset.Icc 1 Y,
            (if d ∣ n then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnY : n ≤ Y := (Finset.mem_Icc.mp hn).2
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : n ≠ 0 := by omega
    have hdiv : n.divisors = (Finset.Icc 1 Y).filter (fun d => d ∣ n) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨hdvd, _⟩
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
        exact ⟨⟨by omega, by omega⟩, hdvd⟩
      · rintro ⟨⟨hd1, _⟩, hdvd⟩
        exact ⟨hdvd, hn0⟩
    calc
      (n.divisors.card : ℝ)
          = ∑ d ∈ n.divisors, (1 : ℝ) := by simp
      _ = ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => d ∣ n), (1 : ℝ) := by rw [hdiv]
      _ = ∑ d ∈ Finset.Icc 1 Y, (if d ∣ n then (1 : ℝ) else 0) := by
            rw [Finset.sum_filter]
  calc
    (∑ n ∈ Finset.Icc 1 Y, (n.divisors.card : ℝ))
        = ∑ n ∈ Finset.Icc 1 Y, ∑ d ∈ Finset.Icc 1 Y,
            (if d ∣ n then (1 : ℝ) else 0) := hstep
    _ = ∑ d ∈ Finset.Icc 1 Y, ∑ n ∈ Finset.Icc 1 Y,
          (if d ∣ n then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
    _ ≤ ∑ d ∈ Finset.Icc 1 Y, (Y : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
          apply Finset.sum_le_sum
          intro d hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdposN : 0 < d := by omega
          have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposN
          have hset : ((Finset.Icc 1 Y).filter (fun n => d ∣ n)) =
              (Finset.range (Y + 1)).filter (fun k => k ≠ 0 ∧ d ∣ k) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
            constructor
            · rintro ⟨⟨hk1, hkY⟩, hdvd⟩
              exact ⟨by omega, by omega, hdvd⟩
            · rintro ⟨hklt, hk0, hdvd⟩
              exact ⟨⟨by omega, by omega⟩, hdvd⟩
          have hsum_eq :
              (∑ n ∈ Finset.Icc 1 Y, (if d ∣ n then (1 : ℝ) else 0)) =
                ((Y / d : ℕ) : ℝ) := by
            rw [← Finset.sum_filter]
            have hcard : ((Finset.Icc 1 Y).filter (fun n => d ∣ n)).card = Y / d := by
              rw [hset]
              exact Nat.card_multiples' Y d
            rw [← hcard]
            simp
          rw [hsum_eq]
          have hq : ((Y / d : ℕ) : ℝ) * (d : ℝ) ≤ (Y : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self Y d
          have hle : ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / (d : ℝ) :=
            (le_div_iff₀ hdpos).mpr hq
          calc
            ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / (d : ℝ) := hle
            _ = (Y : ℝ) * ((1 : ℝ) / (d : ℝ)) := by ring
    _ = (Y : ℝ) * (∑ d ∈ Finset.Icc 1 Y, (1 : ℝ) / (d : ℝ)) := by
          rw [Finset.mul_sum]

lemma matrix_psd (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (∑ i : Fin n, starRingEnd ℂ (v i) * ((A * A.conjTranspose).mulVec v) i) =
      ((∑ i : Fin n, ‖(A.conjTranspose.mulVec v) i‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let w : Fin n → ℂ := A.conjTranspose.mulVec v
  have hw : ∀ j : Fin n, w j = ∑ i : Fin n, starRingEnd ℂ (A i j) * v i := by
    intro j
    simp only [w, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
      Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [starRingEnd_apply, mul_comm]
  have hAw : ∀ i : Fin n, (A.mulVec w) i = ∑ j : Fin n, A i j * w j := by
    intro i
    simp [Matrix.mulVec_apply, dotProduct]
  have hconj : ∀ j : Fin n, (∑ i : Fin n, starRingEnd ℂ (v i) * A i j) =
      starRingEnd ℂ (w j) := by
    intro j
    rw [hw j, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_mul, starRingEnd_apply, starRingEnd_apply]
    simp only [starRingEnd_apply]
    rw [mul_comm]
    congr 1
    simp
  calc
    (∑ i : Fin n, starRingEnd ℂ (v i) * ((A * A.conjTranspose).mulVec v) i)
        = ∑ i : Fin n, starRingEnd ℂ (v i) * (A.mulVec w) i := by
          simp only [w, ← Matrix.mulVec_mulVec]
    _ = ∑ i : Fin n, starRingEnd ℂ (v i) *
          (∑ j : Fin n, A i j * w j) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hAw i]
    _ = ∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ (v i) * (A i j * w j) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
    _ = ∑ j : Fin n, ∑ i : Fin n,
          starRingEnd ℂ (v i) * (A i j * w j) := by
          rw [Finset.sum_comm]
    _ = ∑ j : Fin n, (∑ i : Fin n,
          starRingEnd ℂ (v i) * A i j) * w j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = ∑ j : Fin n, starRingEnd ℂ (w j) * w j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hconj j]
    _ = ∑ j : Fin n, ((Complex.normSq (w j) : ℝ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [mul_comm, Complex.mul_conj]
    _ = ((∑ j : Fin n, Complex.normSq (w j) : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
    _ = ((∑ j : Fin n, ‖w j‖ ^ 2 : ℝ) : ℂ) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          rw [Complex.normSq_eq_norm_sq]

lemma group_operator
    (m : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] [MulAction Γ (Fin m)]
    (Gset : Finset (Fin m)) (T : (Fin m → ℂ) → (Fin m → ℂ))
    (hG : ∀ (g : Γ) (x : Fin m), x ∈ Gset → g • x ∈ Gset) :
    let S : (Fin m → ℂ) → (Fin m → ℂ) := fun f x =>
      ((1 / (Fintype.card Γ : ℝ) : ℝ) : ℂ) * ∑ g : Γ, f (g • x)
    let G : (Fin m → ℂ) → (Fin m → ℂ) := fun f x => if x ∈ Gset then f x else 0
    let ip : (Fin m → ℂ) → (Fin m → ℂ) → ℂ := fun f h =>
      ∑ x : Fin m, starRingEnd ℂ (f x) * h x
    (∀ f, S (S f) = S f) ∧
    (∀ f h, ip (S f) h = ip f (S h)) ∧
    (∀ f, G (S f) = S (G f)) ∧
    ((∀ f h, ip (T f) h = ip f (T h)) →
      ∀ f h, ip (G (S (T (S (G f))))) h = ip f (G (S (T (S (G h)))))) := by
  classical
  dsimp only
  let S : (Fin m → ℂ) → (Fin m → ℂ) := fun f x =>
    ((1 / (Fintype.card Γ : ℝ) : ℝ) : ℂ) * ∑ g : Γ, f (g • x)
  let G : (Fin m → ℂ) → (Fin m → ℂ) := fun f x => if x ∈ Gset then f x else 0
  let ip : (Fin m → ℂ) → (Fin m → ℂ) → ℂ := fun f h =>
    ∑ x : Fin m, starRingEnd ℂ (f x) * h x
  change (∀ f, S (S f) = S f) ∧
    (∀ f h, ip (S f) h = ip f (S h)) ∧
    (∀ f, G (S f) = S (G f)) ∧
    ((∀ f h, ip (T f) h = ip f (T h)) →
      ∀ f h, ip (G (S (T (S (G f))))) h = ip f (G (S (T (S (G h))))))
  let c : ℂ := ((1 / (Fintype.card Γ : ℝ) : ℝ) : ℂ)
  have hcardpos : 0 < Fintype.card Γ :=
    Fintype.card_pos_iff.mpr ⟨(1 : Γ)⟩
  have hcardR : (Fintype.card Γ : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hcardpos)
  have hc_card : c * (Fintype.card Γ : ℂ) = 1 := by
    have hcardC : ((Fintype.card Γ : ℝ) : ℂ) = (Fintype.card Γ : ℂ) := by
      push_cast
      rfl
    rw [← hcardC]
    simp only [c, ← Complex.ofReal_mul]
    have hreal : (1 / (Fintype.card Γ : ℝ)) * (Fintype.card Γ : ℝ) = 1 := by
      field_simp [hcardR]
    rw [hreal]
    simp
  have hc_conj : starRingEnd ℂ c = c := by
    simp [c]
  have hS_idem : ∀ f : Fin m → ℂ, S (S f) = S f := by
    intro f
    funext x
    have hinner : ∀ g : Γ, (∑ h : Γ, f (h • (g • x))) = ∑ k : Γ, f (k • x) := by
      intro g
      have hrew : (∑ h : Γ, f (h • (g • x))) =
          ∑ h : Γ, f ((h * g) • x) := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [mul_smul]
      rw [hrew]
      exact Fintype.sum_bijective (fun h : Γ => h * g)
        (Group.mulRight_bijective g)
        (fun h : Γ => f ((h * g) • x))
        (fun k : Γ => f (k • x))
        (fun h => rfl)
    have hstep1 :
        S (S f) x = c * (c * ∑ g : Γ, ∑ h : Γ, f (h • (g • x))) := by
      calc
        S (S f) x = c * ∑ g : Γ, (c * ∑ h : Γ, f (h • (g • x))) := rfl
        _ = c * (c * ∑ g : Γ, ∑ h : Γ, f (h • (g • x))) := by
              congr 1
              rw [Finset.mul_sum]
    have hstep2 :
        (∑ g : Γ, ∑ h : Γ, f (h • (g • x))) =
          ∑ g : Γ, ∑ k : Γ, f (k • x) := by
      apply Finset.sum_congr rfl
      intro g gg
      exact hinner g
    have hstep3 :
        (∑ g : Γ, ∑ k : Γ, f (k • x)) =
          (Fintype.card Γ : ℂ) * ∑ k : Γ, f (k • x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      S (S f) x = c * (c * ∑ g : Γ, ∑ h : Γ, f (h • (g • x))) := hstep1
      _ = c * (c * ∑ g : Γ, ∑ k : Γ, f (k • x)) := by rw [hstep2]
      _ = c * (c * ((Fintype.card Γ : ℂ) * ∑ k : Γ, f (k • x))) := by
            rw [hstep3]
      _ = c * ∑ k : Γ, f (k • x) := by
            have h1 : c * (c * ((Fintype.card Γ : ℂ) * ∑ k : Γ, f (k • x))) =
                (c * (Fintype.card Γ : ℂ)) * (c * ∑ k : Γ, f (k • x)) := by
              ring
            rw [h1, hc_card, one_mul]
      _ = S f x := rfl
  have hS_symm : ∀ f h : Fin m → ℂ, ip (S f) h = ip f (S h) := by
    intro f h
    let B : ℂ := ∑ y : Fin m, starRingEnd ℂ (f y) * ∑ k : Γ, h (k • y)
    have hstarS : ∀ x : Fin m, starRingEnd ℂ (S f x) =
        c * ∑ g : Γ, starRingEnd ℂ (f (g • x)) := by
      intro x
      change starRingEnd ℂ (c * ∑ g : Γ, f (g • x)) =
        c * ∑ g : Γ, starRingEnd ℂ (f (g • x))
      rw [map_mul, map_sum, hc_conj]
    have hLHS : ip (S f) h =
        c * ∑ g : Γ, ∑ x : Fin m, starRingEnd ℂ (f (g • x)) * h x := by
      calc
        ip (S f) h = ∑ x : Fin m, starRingEnd ℂ (S f x) * h x := rfl
        _ = ∑ x : Fin m, (c * ∑ g : Γ, starRingEnd ℂ (f (g • x))) * h x := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [hstarS x]
        _ = c * ∑ x : Fin m,
              (∑ g : Γ, starRingEnd ℂ (f (g • x))) * h x := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x hx
              ring
        _ = c * ∑ x : Fin m,
              ∑ g : Γ, starRingEnd ℂ (f (g • x)) * h x := by
              congr 1
              apply Finset.sum_congr rfl
              intro x hx
              rw [Finset.sum_mul]
        _ = c * ∑ g : Γ,
              ∑ x : Fin m, starRingEnd ℂ (f (g • x)) * h x := by
              congr 1
              rw [Finset.sum_comm]
    have hperm : ∀ g : Γ,
        (∑ x : Fin m, starRingEnd ℂ (f (g • x)) * h x) =
          ∑ y : Fin m, starRingEnd ℂ (f y) * h (g⁻¹ • y) := by
      intro g
      let e : Equiv.Perm (Fin m) := MulAction.toPerm g
      have hstep : (∑ x : Fin m, starRingEnd ℂ (f (g • x)) * h x) =
          ∑ x : Fin m, (fun y : Fin m =>
            starRingEnd ℂ (f y) * h (g⁻¹ • y)) (e x) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [show e x = g • x from MulAction.toPerm_apply g x]
        congr 1
        rw [← mul_smul, inv_mul_cancel, one_smul]
      rw [hstep]
      exact Equiv.sum_comp e
        (fun y : Fin m => starRingEnd ℂ (f y) * h (g⁻¹ • y))
    have hgsum :
        (∑ g : Γ, ∑ x : Fin m, starRingEnd ℂ (f (g • x)) * h x) =
          ∑ y : Fin m, starRingEnd ℂ (f y) * ∑ k : Γ, h (k • y) := by
      calc
        (∑ g : Γ, ∑ x : Fin m, starRingEnd ℂ (f (g • x)) * h x)
            = ∑ g : Γ, ∑ y : Fin m, starRingEnd ℂ (f y) * h (g⁻¹ • y) := by
                apply Finset.sum_congr rfl
                intro g gg
                exact hperm g
        _ = ∑ y : Fin m, ∑ g : Γ, starRingEnd ℂ (f y) * h (g⁻¹ • y) := by
                rw [Finset.sum_comm]
        _ = ∑ y : Fin m, starRingEnd ℂ (f y) * ∑ g : Γ, h (g⁻¹ • y) := by
                apply Finset.sum_congr rfl
                intro y hy
                rw [Finset.mul_sum]
        _ = ∑ y : Fin m, starRingEnd ℂ (f y) * ∑ k : Γ, h (k • y) := by
                apply Finset.sum_congr rfl
                intro y hy
                congr 1
                exact Equiv.sum_comp (Equiv.inv Γ) (fun k : Γ => h (k • y))
    have hL : ip (S f) h = c * B := by
      rw [hLHS, hgsum]
    have hR : ip f (S h) = c * B := by
      calc
        ip f (S h) = ∑ y : Fin m, starRingEnd ℂ (f y) *
            (c * ∑ k : Γ, h (k • y)) := rfl
        _ = c * ∑ y : Fin m,
              starRingEnd ℂ (f y) * ∑ k : Γ, h (k • y) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro y hy
              ring
        _ = c * B := rfl
    exact hL.trans hR.symm
  have hG_comm : ∀ f, G (S f) = S (G f) := by
    intro f
    funext x
    by_cases hx : x ∈ Gset
    · have hmem : ∀ g : Γ, g • x ∈ Gset := fun g => hG g x hx
      simp only [G, S]
      simp [hx, hmem]
    · have hmem : ∀ g : Γ, g • x ∉ Gset := by
        intro g hgx
        apply hx
        have h1 := hG g⁻¹ (g • x) hgx
        rwa [← mul_smul, inv_mul_cancel, one_smul] at h1
      simp only [G, S]
      simp [hx, hmem]
  have hG_symm : ∀ f h : Fin m → ℂ, ip (G f) h = ip f (G h) := by
    intro f h
    change (∑ x : Fin m, starRingEnd ℂ (G f x) * h x) =
      (∑ x : Fin m, starRingEnd ℂ (f x) * G h x)
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hmem : x ∈ Gset <;> simp [G, hmem]
  refine ⟨hS_idem, hS_symm, hG_comm, ?_⟩
  intro hT f h
  calc
    ip (G (S (T (S (G f))))) h
        = ip (S (T (S (G f)))) (G h) := hG_symm _ h
    _ = ip (T (S (G f))) (S (G h)) := hS_symm _ _
    _ = ip (S (G f)) (T (S (G h))) := hT _ _
    _ = ip (G f) (S (T (S (G h)))) := hS_symm _ _
    _ = ip f (G (S (T (S (G h))))) := hG_symm _ _

end GB57

theorem Conjectures.Goldbach.RoughSymmetrizedOperatorAndDivisorPowerEuler : (by
  classical
  exact
    ((∀ (P : Finset ℕ) (M k : ℕ), (∀ p ∈ P, Nat.Prime p) →
        (∑ e : {p // p ∈ P} → Fin (M + 1),
          ∏ p : {p // p ∈ P}, ((((e p).val : ℝ) + 1) ^ k / ((p.val : ℝ) ^ (e p).val))) =
          ∏ p ∈ P, ∑ a ∈ Finset.range (M + 1), (((a : ℝ) + 1) ^ k / ((p : ℝ) ^ a))) ∧
      (∀ (M : ℕ) (r : ℝ), 0 ≤ r → r < 1 →
        (∑ a ∈ Finset.range (M + 1), ((a : ℝ) + 1) * r ^ a) ≤ 1 / (1 - r) ^ 2 ∧
        (∑ a ∈ Finset.range (M + 1), ((a : ℝ) + 1) ^ 2 * r ^ a) ≤ (1 + r) / (1 - r) ^ 3)) ∧
    (∀ Y k : ℕ, 1 ≤ Y →
      (∑ n ∈ Finset.Icc 1 Y, (n.divisors.card : ℝ) ^ k) ≤
        (Y : ℝ) * (∑ n ∈ Finset.Icc 1 Y, (n.divisors.card : ℝ) ^ k / (n : ℝ)) ∧
      (∑ n ∈ Finset.Icc 1 Y, (n.divisors.card : ℝ)) ≤
        (Y : ℝ) * (∑ d ∈ Finset.Icc 1 Y, (1 : ℝ) / (d : ℝ))) ∧
    (∀ (m : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] [MulAction Γ (Fin m)]
        (Gset : Finset (Fin m)) (T : (Fin m → ℂ) → (Fin m → ℂ)),
      (∀ (g : Γ) (x : Fin m), x ∈ Gset → g • x ∈ Gset) →
      let S : (Fin m → ℂ) → (Fin m → ℂ) := fun f x =>
        ((1 / (Fintype.card Γ : ℝ) : ℝ) : ℂ) * ∑ g : Γ, f (g • x)
      let G : (Fin m → ℂ) → (Fin m → ℂ) := fun f x => if x ∈ Gset then f x else 0
      let ip : (Fin m → ℂ) → (Fin m → ℂ) → ℂ := fun f h => ∑ x : Fin m, starRingEnd ℂ (f x) * h x
      (∀ f, S (S f) = S f) ∧
      (∀ f h, ip (S f) h = ip f (S h)) ∧
      (∀ f, G (S f) = S (G f)) ∧
      ((∀ f h, ip (T f) h = ip f (T h)) →
        ∀ f h, ip (G (S (T (S (G f))))) h = ip f (G (S (T (S (G h))))))) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ),
      (∑ i : Fin n, starRingEnd ℂ (v i) * ((A * A.conjTranspose).mulVec v) i) =
        ((∑ i : Fin n, ‖(A.conjTranspose.mulVec v) i‖ ^ 2 : ℝ) : ℂ))) := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro P M k hP
    exact GB57.euler_prod P M k hP
  · intro M r h0 h1
    exact GB57.geom_bound M r h0 h1
  · intro Y k hY
    exact ⟨GB57.divisor_power_bound Y k hY, GB57.divisor_total_bound Y hY⟩
  · intro m Γ _inst1 _inst2 _inst3 Gset T hG
    exact GB57.group_operator m Γ Gset T hG
  · intro n A v
    exact GB57.matrix_psd n A v
