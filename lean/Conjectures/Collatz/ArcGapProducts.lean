import Mathlib

theorem Conjectures.Collatz.ArcGapProducts : (by
  classical
  exact (let seg := fun (n : ℕ) (x a : ℕ → ℕ) =>
      (∀ i ≤ n, x i % 2 = 1) ∧
      (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (n : ℕ) (x y a b : ℕ → ℕ), seg n x a → seg n y b →
      (∀ i ≤ n, x i ≠ y i) →
      let z := fun i => Nat.dist (x i) (y i);
      let D := (Finset.range n).filter fun i => a i ≠ b i;
      let U := ∑ i ∈ Finset.range n, min (a i) (b i);
      let V := ∑ i ∈ D, min (a i) (b i);
      ∀ L R : ℕ, 0 < L → 0 < R → L * z n = R * z 0 →
        ∃ c : ℕ, 0 < c ∧ c % 2 = R % 2 ∧
          R * (∏ i ∈ D, z i) = 2 ^ V * 3 ^ (n - D.card) * c ∧
          L * (∏ i ∈ D, z (i + 1)) = 2 ^ U * c)) := by
  classical
  intro seg n x y a b hx hy hne z D U V L R hL hR hLR
  have hz_pos : ∀ i ≤ n, 0 < z i := fun i hi => by
    have := hne i hi
    show 0 < Nat.dist (x i) (y i)
    unfold Nat.dist; omega
  -- Complement E of D in Finset.range n
  set E := (Finset.range n).filter fun i => a i = b i
  have hDE_union : D ∪ E = Finset.range n := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, D, E]; tauto
  have hDE_disj : Disjoint D E := by
    rw [Finset.disjoint_left]
    intro i hiD hiE
    simp only [Finset.mem_filter, D, E] at hiD hiE
    exact hiD.2 hiE.2
  have hcard : E.card = n - D.card := by
    have hsum : D.card + E.card = n := by
      rw [← Finset.card_union_of_disjoint hDE_disj, hDE_union, Finset.card_range]
    omega
  have hUV : V + ∑ i ∈ E, min (a i) (b i) = U := by
    have := Finset.sum_union hDE_disj (f := fun i => min (a i) (b i))
    rw [hDE_union] at this
    exact this.symm
  have hU_sub : ∑ i ∈ E, min (a i) (b i) = U - V := by omega
  -- Helper: dist of linear expressions
  have hdist_mul : ∀ k u v : ℕ, Nat.dist (k * u) (k * v) = k * Nat.dist u v := by
    intro k u v
    unfold Nat.dist
    rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib, ← Nat.mul_add]
  have hdist_step : ∀ i < n,
      3 * z i = Nat.dist (2 ^ a i * x (i + 1)) (2 ^ b i * y (i + 1)) := by
    intro i hi
    rw [(hx.2 i hi).2, (hy.2 i hi).2]
    show 3 * Nat.dist (x i) (y i) = Nat.dist (3 * x i + 1) (3 * y i + 1)
    have hadd : Nat.dist (3 * x i + 1) (3 * y i + 1) = Nat.dist (3 * x i) (3 * y i) := by
      unfold Nat.dist; omega
    rw [hadd, hdist_mul]
  -- On E: 2^(min(a i, b i)) * z (i+1) = 3 * z i
  have hE_step : ∀ i ∈ E, 2 ^ min (a i) (b i) * z (i + 1) = 3 * z i := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, E] at hi
    rw [hdist_step i hi.1, hi.2, min_self, hdist_mul]
  -- Product over E
  have hE_prod : 2 ^ (U - V) * ∏ i ∈ E, z (i + 1) = 3 ^ (n - D.card) * ∏ i ∈ E, z i := by
    have h1 : ∏ i ∈ E, (2 ^ min (a i) (b i) * z (i + 1)) = ∏ i ∈ E, (3 * z i) :=
      Finset.prod_congr rfl hE_step
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hU_sub,
        Finset.prod_mul_distrib, Finset.prod_const, hcard] at h1
    exact h1
  -- Telescoping identity
  have htele : ∀ k : ℕ, z 0 * ∏ i ∈ Finset.range k, z (i + 1) =
      z k * ∏ i ∈ Finset.range k, z i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      calc z 0 * ((∏ i ∈ Finset.range k, z (i + 1)) * z (k + 1))
          = (z 0 * ∏ i ∈ Finset.range k, z (i + 1)) * z (k + 1) := by ring
        _ = (z k * ∏ i ∈ Finset.range k, z i) * z (k + 1) := by rw [ih]
        _ = z (k + 1) * ((∏ i ∈ Finset.range k, z i) * z k) := by ring
  -- Combine telescoping with L * z n = R * z 0
  have hLR_prod : L * ∏ i ∈ Finset.range n, z (i + 1) =
      R * ∏ i ∈ Finset.range n, z i := by
    have h0 := htele n
    have h1 : z 0 * (L * ∏ i ∈ Finset.range n, z (i + 1)) =
        z 0 * (R * ∏ i ∈ Finset.range n, z i) := by
      calc z 0 * (L * ∏ i ∈ Finset.range n, z (i + 1))
          = L * (z 0 * ∏ i ∈ Finset.range n, z (i + 1)) := by ring
        _ = L * (z n * ∏ i ∈ Finset.range n, z i) := by rw [h0]
        _ = (L * z n) * ∏ i ∈ Finset.range n, z i := by ring
        _ = (R * z 0) * ∏ i ∈ Finset.range n, z i := by rw [hLR]
        _ = z 0 * (R * ∏ i ∈ Finset.range n, z i) := by ring
    exact Nat.eq_of_mul_eq_mul_left (hz_pos 0 (Nat.zero_le n)) h1
  -- Split products into D and E
  rw [← hDE_union, Finset.prod_union hDE_disj, Finset.prod_union hDE_disj] at hLR_prod
  have hE_pos : 0 < ∏ i ∈ E, z i :=
    Finset.prod_pos fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_range, E] at hi
      exact hz_pos i (le_of_lt hi.1)
  -- Eliminate E products
  have hD_rel : L * (∏ i ∈ D, z (i + 1)) * 3 ^ (n - D.card) =
      2 ^ (U - V) * R * (∏ i ∈ D, z i) := by
    have h1 : (L * (∏ i ∈ D, z (i + 1)) * 3 ^ (n - D.card)) * (∏ i ∈ E, z i) =
        (2 ^ (U - V) * R * (∏ i ∈ D, z i)) * (∏ i ∈ E, z i) := by
      calc (L * (∏ i ∈ D, z (i + 1)) * 3 ^ (n - D.card)) * (∏ i ∈ E, z i)
          = L * (∏ i ∈ D, z (i + 1)) * (3 ^ (n - D.card) * ∏ i ∈ E, z i) := by ring
        _ = L * (∏ i ∈ D, z (i + 1)) * (2 ^ (U - V) * ∏ i ∈ E, z (i + 1)) := by rw [← hE_prod]
        _ = 2 ^ (U - V) * (L * ((∏ i ∈ D, z (i + 1)) * (∏ i ∈ E, z (i + 1)))) := by ring
        _ = 2 ^ (U - V) * (R * ((∏ i ∈ D, z i) * (∏ i ∈ E, z i))) := by rw [hLR_prod]
        _ = (2 ^ (U - V) * R * (∏ i ∈ D, z i)) * (∏ i ∈ E, z i) := by ring
    exact Nat.eq_of_mul_eq_mul_right hE_pos h1
  -- On D: z i = 2^(min(a i, b i)) * u i with u i odd
  have hD_fac : ∀ i ∈ D, ∃ u : ℕ, u % 2 = 1 ∧ z i = 2 ^ min (a i) (b i) * u := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, D] at hi
    have hstep := hdist_step i hi.1
    have hox := hx.1 (i + 1) hi.1
    have hoy := hy.1 (i + 1) hi.1
    have hodd_dist : ∀ m k p q : ℕ, 0 < k → p % 2 = 1 → q % 2 = 1 →
        Nat.dist p (2 ^ k * q) % 2 = 1 := by
      intro m k p q hk hp hq
      have hpow : (2 ^ k * q) % 2 = 0 := by
        have hdvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        have : 2 ∣ 2 ^ k * q := dvd_mul_of_dvd_left hdvd q
        omega
      unfold Nat.dist; omega
    have h3z : ∃ w : ℕ, w % 2 = 1 ∧ 3 * z i = 2 ^ min (a i) (b i) * w := by
      rcases lt_or_gt_of_ne hi.2 with hlt | hgt
      · refine ⟨Nat.dist (x (i + 1)) (2 ^ (b i - a i) * y (i + 1)),
          hodd_dist (a i) (b i - a i) (x (i + 1)) (y (i + 1)) (by omega) hox hoy, ?_⟩
        rw [min_eq_left (le_of_lt hlt), hstep]
        have hb : 2 ^ b i * y (i + 1) = 2 ^ a i * (2 ^ (b i - a i) * y (i + 1)) := by
          rw [← mul_assoc, ← pow_add, show a i + (b i - a i) = b i by omega]
        rw [hb, hdist_mul]
      · refine ⟨Nat.dist (y (i + 1)) (2 ^ (a i - b i) * x (i + 1)),
          hodd_dist (b i) (a i - b i) (y (i + 1)) (x (i + 1)) (by omega) hoy hox, ?_⟩
        rw [min_eq_right (le_of_lt hgt), hstep]
        have ha : 2 ^ a i * x (i + 1) = 2 ^ b i * (2 ^ (a i - b i) * x (i + 1)) := by
          rw [← mul_assoc, ← pow_add, show b i + (a i - b i) = a i by omega]
        have hcomm : Nat.dist (2 ^ a i * x (i + 1)) (2 ^ b i * y (i + 1)) =
            Nat.dist (2 ^ b i * y (i + 1)) (2 ^ a i * x (i + 1)) := Nat.dist_comm _ _
        rw [hcomm, ha, hdist_mul]
    rcases h3z with ⟨w, hw_odd, hw_eq⟩
    have hdvd : 2 ^ min (a i) (b i) ∣ z i := by
      have hcop : Nat.Coprime (2 ^ min (a i) (b i)) 3 :=
        (by decide : Nat.Coprime 2 3).pow_left _
      exact hcop.dvd_of_dvd_mul_left ⟨w, hw_eq⟩
    rcases hdvd with ⟨u, hu⟩
    have h3u : 3 * u = w := by
      have hpos : 0 < 2 ^ min (a i) (b i) := by positivity
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc 2 ^ min (a i) (b i) * (3 * u)
          = 3 * (2 ^ min (a i) (b i) * u) := by ring
        _ = 3 * z i := by rw [hu]
        _ = 2 ^ min (a i) (b i) * w := hw_eq
    refine ⟨u, by omega, hu⟩
  choose u hu_odd hu_eq using hD_fac
  let Q := ∏ i ∈ D, if h : i ∈ D then u i h else 1
  have hQ_eq : ∏ i ∈ D, z i = 2 ^ V * Q := by
    calc ∏ i ∈ D, z i
        = ∏ i ∈ D, (2 ^ min (a i) (b i) * if h : i ∈ D then u i h else 1) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            simp [hi, hu_eq i hi]
      _ = (∏ i ∈ D, 2 ^ min (a i) (b i)) * Q := Finset.prod_mul_distrib
      _ = 2 ^ V * Q := by rw [Finset.prod_pow_eq_pow_sum]
  have hQ_odd : Q % 2 = 1 := by
    have hmod : ∀ s : Finset ℕ, (∀ i ∈ s, (if h : i ∈ D then u i h else 1) % 2 = 1) →
        (∏ i ∈ s, if h : i ∈ D then u i h else 1) % 2 = 1 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj, Nat.mul_mod, hs j (Finset.mem_insert_self j s),
            ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))]
    exact hmod D (fun i hi => by simp [hi, hu_odd i hi])
  have hQ_pos : 0 < Q := by
    refine Finset.prod_pos fun i hi => ?_
    have := hu_odd i hi
    simp only [hi, dite_true]; omega
  -- Substitute into hD_rel
  have hD_rel2 : L * (∏ i ∈ D, z (i + 1)) * 3 ^ (n - D.card) = 2 ^ U * (R * Q) := by
    rw [hQ_eq] at hD_rel
    have hpow : 2 ^ (U - V) * 2 ^ V = 2 ^ U := by
      rw [← pow_add, show U - V + V = U by omega]
    calc L * (∏ i ∈ D, z (i + 1)) * 3 ^ (n - D.card)
        = 2 ^ (U - V) * R * (2 ^ V * Q) := hD_rel
      _ = (2 ^ (U - V) * 2 ^ V) * (R * Q) := by ring
      _ = 2 ^ U * (R * Q) := by rw [hpow]
  -- Extract c = (R * Q) / 3^(n - D.card)
  have h3_dvd : 3 ^ (n - D.card) ∣ R * Q := by
    have hcop : Nat.Coprime (3 ^ (n - D.card)) (2 ^ U) :=
      ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
    exact hcop.dvd_of_dvd_mul_left ⟨L * ∏ i ∈ D, z (i + 1), by rw [← hD_rel2]; ring⟩
  rcases h3_dvd with ⟨c, hc⟩
  have h3_pos : 0 < 3 ^ (n - D.card) := by positivity
  have hc_pos : 0 < c := by
    by_contra h0
    have : c = 0 := by omega
    rw [this, mul_zero] at hc
    exact (Nat.mul_pos hR hQ_pos).ne' hc
  have h3_odd : 3 ^ (n - D.card) % 2 = 1 := by
    have : (3 % 2) ^ (n - D.card) % 2 = 1 := by simp
    rwa [← Nat.pow_mod] at this
  have hc_odd : c % 2 = R % 2 := by
    have h1 := congrArg (· % 2) hc
    rw [Nat.mul_mod R Q 2, Nat.mul_mod (3 ^ (n - D.card)) c 2, hQ_odd, h3_odd] at h1
    omega
  refine ⟨c, hc_pos, hc_odd, ?_, ?_⟩
  · calc R * ∏ i ∈ D, z i
        = R * (2 ^ V * Q) := by rw [hQ_eq]
      _ = 2 ^ V * (R * Q) := by ring
      _ = 2 ^ V * (3 ^ (n - D.card) * c) := by rw [hc]
      _ = 2 ^ V * 3 ^ (n - D.card) * c := by ring
  · apply Nat.eq_of_mul_eq_mul_right h3_pos
    calc L * (∏ i ∈ D, z (i + 1)) * 3 ^ (n - D.card)
        = 2 ^ U * (R * Q) := hD_rel2
      _ = 2 ^ U * (3 ^ (n - D.card) * c) := by rw [hc]
      _ = 2 ^ U * c * 3 ^ (n - D.card) := by ring
