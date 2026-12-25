import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private lemma geom_sum_real_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ k ≤ 1 / (1 - r) := by
  have hident : (1 - r) * ∑ k ∈ Finset.range m, r ^ k = 1 - r ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have h1r : 0 < 1 - r := by linarith
  have hpow : 0 ≤ r ^ m := pow_nonneg hr0 m
  rw [le_div_iff₀ h1r]
  linarith

private lemma tilted_dict_bound (n : ℕ) (S : Finset (Fin n → ℕ)) (z u : ℝ)
    (hz : 0 < z) (hu : 0 ≤ u) (hzu : z * u < 1) (hpos : ∀ w ∈ S, ∀ i, 0 < w i) :
    (∑ w ∈ S, z ^ (∑ i, (w i - 1)) * u ^ (∑ i, (w i - 2))) ≤
      (1 + z / (1 - z * u)) ^ n := by
  classical
  let f : ℕ → ℝ := fun a => z ^ (a - 1) * u ^ (a - 2)
  have hf_nn : ∀ a : ℕ, 0 ≤ f a := fun a =>
    mul_nonneg (pow_nonneg (le_of_lt hz) _) (pow_nonneg hu _)
  have hterm : ∀ w : Fin n → ℕ,
      z ^ (∑ i : Fin n, (w i - 1)) * u ^ (∑ i : Fin n, (w i - 2)) = ∏ i : Fin n, f (w i) := by
    intro w; dsimp only [f]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  let H : ℕ := 1 + S.sup (fun w => Finset.univ.sup w)
  let Box : Finset (Fin n → ℕ) := Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 H)
  have hS_sub : S ⊆ Box := by
    intro w hw; rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
    refine ⟨hpos w hw i, ?_⟩
    have h1 : w i ≤ Finset.univ.sup w := Finset.le_sup (f := w) (Finset.mem_univ i)
    have h2 : Finset.univ.sup w ≤ S.sup (fun w => Finset.univ.sup w) :=
      Finset.le_sup (f := fun w => Finset.univ.sup w) hw
    omega
  have hbox_sum : ∑ w ∈ Box, ∏ i : Fin n, f (w i) = (∑ a ∈ Finset.Icc 1 H, f a) ^ n := by
    have h2 : ∏ _i : Fin n, (∑ a ∈ Finset.Icc 1 H, f a) = ∑ w ∈ Box, ∏ i : Fin n, f (w i) :=
      Finset.prod_univ_sum (t := fun _ : Fin n => Finset.Icc 1 H) (f := fun _ a => f a)
    rw [← h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hletter_le : ∑ a ∈ Finset.Icc 1 H, f a ≤ 1 + z / (1 - z * u) := by
    have hIcc : Finset.Icc 1 H = insert 1 ((Finset.range (H - 1)).image (fun k => k + 2)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        by_cases ha1 : a = 1
        · exact Or.inl ha1
        · exact Or.inr ⟨a - 2, by omega, by omega⟩
      · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
    have hnot : (1 : ℕ) ∉ (Finset.range (H - 1)).image (fun k => k + 2) := by
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]; intro k _; omega
    rw [hIcc, Finset.sum_insert hnot]
    have hf1 : f 1 = 1 := by simp [f]
    have hinj : Function.Injective (fun k : ℕ => k + 2) := fun a b h => by dsimp only at h; omega
    rw [hf1, Finset.sum_image (fun a _ b _ h => hinj h)]
    have hfk : ∀ k : ℕ, f (k + 2) = z * (z * u) ^ k := by
      intro k; dsimp only [f]
      have h1 : k + 2 - 1 = k + 1 := by omega
      have h2 : k + 2 - 2 = k := by omega
      rw [h1, h2, pow_succ', mul_pow]; ring
    simp_rw [hfk]
    rw [← Finset.mul_sum]
    have hgeom := geom_sum_real_le (z * u) (mul_nonneg (le_of_lt hz) hu) hzu (H - 1)
    have hm := mul_le_mul_of_nonneg_left hgeom (le_of_lt hz)
    have hdiv : z * (1 / (1 - z * u)) = z / (1 - z * u) := by ring
    linarith
  have hletter_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 H, f a := Finset.sum_nonneg (fun a _ => hf_nn a)
  calc ∑ w ∈ S, z ^ (∑ i, (w i - 1)) * u ^ (∑ i, (w i - 2))
      = ∑ w ∈ S, ∏ i : Fin n, f (w i) := Finset.sum_congr rfl (fun w _ => hterm w)
    _ ≤ ∑ w ∈ Box, ∏ i : Fin n, f (w i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun w _ _ => Finset.prod_nonneg (fun i _ => hf_nn (w i)))
    _ = (∑ a ∈ Finset.Icc 1 H, f a) ^ n := hbox_sum
    _ ≤ (1 + z / (1 - z * u)) ^ n := pow_le_pow_left₀ hletter_nn hletter_le n

-- Elementary AM-GM via exp(x - 1) ≥ x
private lemma am_gm_prod_le_pow {α : Type*} (D : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ D, 0 ≤ f x) :
    (D.card : ℝ) ^ D.card * ∏ x ∈ D, f x ≤ (∑ x ∈ D, f x) ^ D.card := by
  by_cases hD : D = ∅
  · subst hD; simp
  have hne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
  have hS_nn : 0 ≤ ∑ x ∈ D, f x := Finset.sum_nonneg hf
  by_cases hS0 : ∑ x ∈ D, f x = 0
  · rw [hS0]
    obtain ⟨x0, hx0⟩ := hne
    have hfx0 : f x0 = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS0 x0 hx0
    have hprod0 : ∏ x ∈ D, f x = 0 := Finset.prod_eq_zero hx0 hfx0
    rw [hprod0, mul_zero]
    positivity
  have hS_pos : 0 < ∑ x ∈ D, f x := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  set S : ℝ := ∑ x ∈ D, f x
  set L : ℝ := (D.card : ℝ)
  have hL_pos : 0 < L := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hterm : ∀ x ∈ D, L * f x / S ≤ Real.exp (L * f x / S - 1) := by
    intro x _
    have := Real.add_one_le_exp (L * f x / S - 1)
    linarith
  have hprod_le : ∏ x ∈ D, (L * f x / S) ≤ ∏ x ∈ D, Real.exp (L * f x / S - 1) := by
    have hgen : ∀ T : Finset α, (∀ x ∈ T, 0 ≤ f x) →
        ∏ x ∈ T, (L * f x / S) ≤ ∏ x ∈ T, Real.exp (L * f x / S - 1) := by
      intro T
      induction T using Finset.cons_induction with
      | empty => intro _; simp
      | cons a T ha ih =>
        intro hT
        rw [Finset.prod_cons, Finset.prod_cons]
        have hfa : 0 ≤ f a := hT a (Finset.mem_cons_self a T)
        have h1 : L * f a / S ≤ Real.exp (L * f a / S - 1) := by
          have := Real.add_one_le_exp (L * f a / S - 1); linarith
        have h2 := ih (fun x hx => hT x (Finset.mem_cons_of_mem hx))
        have hnn1 : 0 ≤ ∏ x ∈ T, (L * f x / S) :=
          Finset.prod_nonneg (fun x hx => by have := hT x (Finset.mem_cons_of_mem hx); positivity)
        exact mul_le_mul h1 h2 hnn1 (le_of_lt (Real.exp_pos _))
    exact hgen D hf
  have hexp_prod : ∏ x ∈ D, Real.exp (L * f x / S - 1) = Real.exp (∑ x ∈ D, (L * f x / S - 1)) :=
    (Real.exp_sum D _).symm
  have hsum_zero : ∑ x ∈ D, (L * f x / S - 1) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hpull : ∑ x ∈ D, (L * f x / S) = (L / S) * ∑ x ∈ D, f x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hpull]
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    change (L / S) * S - L = 0
    rw [div_mul_cancel₀ L hS_ne, sub_self]
  rw [hexp_prod, hsum_zero, Real.exp_zero] at hprod_le
  have hprod_rew : ∏ x ∈ D, (L * f x / S) = (L ^ D.card * ∏ x ∈ D, f x) / S ^ D.card := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  rw [hprod_rew, div_le_one (pow_pos hS_pos D.card)] at hprod_le
  exact hprod_le

-- Same-word injectivity on Finset.Ico n K when M < 2 * 3 ^ n
private lemma word_inj_of_lt_two_mul_pow3 (K n : ℕ) (x a : ℕ → ℕ)
    (hinj : Set.InjOn x (Set.Iio K))
    (hodd : ∀ i < K, x i % 2 = 1)
    (hstep : ∀ i < K - 1, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (hM : ∀ i < K, x i < 2 * 3 ^ n)
    {i j : ℕ} (hi : i ∈ Finset.Ico n K) (hj : j ∈ Finset.Ico n K)
    (hw : (fun r : Fin n => a (i - 1 - r.val)) = (fun r : Fin n => a (j - 1 - r.val))) :
    i = j := by
  simp only [Finset.mem_Ico] at hi hj
  -- Prove by induction on m ≤ n that 3 ^ m ∣ ((x i : ℤ) - (x j : ℤ))
  have hdiff : ∀ m ≤ n, ∃ S : ℕ,
      (2 : ℤ) ^ S * ((x i : ℤ) - (x j : ℤ)) = (3 : ℤ) ^ m * ((x (i - m) : ℤ) - (x (j - m) : ℤ)) := by
    intro m hm
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨S, hS⟩ := ih (by omega)
      have ha_eq : a (i - 1 - m) = a (j - 1 - m) := congrFun hw ⟨m, by omega⟩
      have hsi : 2 ^ a (i - 1 - m) * x (i - m) = 3 * x (i - 1 - m) + 1 := by
        have := (hstep (i - 1 - m) (by omega)).2
        have heq : i - 1 - m + 1 = i - m := by omega
        rwa [heq] at this
      have hsj : 2 ^ a (j - 1 - m) * x (j - m) = 3 * x (j - 1 - m) + 1 := by
        have := (hstep (j - 1 - m) (by omega)).2
        have heq : j - 1 - m + 1 = j - m := by omega
        rwa [heq] at this
      rw [← ha_eq] at hsj
      have hstepZ : (2 : ℤ) ^ a (i - 1 - m) * ((x (i - m) : ℤ) - (x (j - m) : ℤ)) =
          3 * ((x (i - (m + 1)) : ℤ) - (x (j - (m + 1)) : ℤ)) := by
        have h1 : (2 : ℤ) ^ a (i - 1 - m) * (x (i - m) : ℤ) = 3 * (x (i - 1 - m) : ℤ) + 1 := by exact_mod_cast hsi
        have h2 : (2 : ℤ) ^ a (i - 1 - m) * (x (j - m) : ℤ) = 3 * (x (j - 1 - m) : ℤ) + 1 := by exact_mod_cast hsj
        have heqi : x (i - 1 - m) = x (i - (m + 1)) := by congr 1; omega
        have heqj : x (j - 1 - m) = x (j - (m + 1)) := by congr 1; omega
        rw [heqi] at h1; rw [heqj] at h2
        linarith
      refine ⟨S + a (i - 1 - m), ?_⟩
      calc (2 : ℤ) ^ (S + a (i - 1 - m)) * ((x i : ℤ) - (x j : ℤ))
          = (2 : ℤ) ^ a (i - 1 - m) * ((2 : ℤ) ^ S * ((x i : ℤ) - (x j : ℤ))) := by rw [pow_add]; ring
        _ = (2 : ℤ) ^ a (i - 1 - m) * ((3 : ℤ) ^ m * ((x (i - m) : ℤ) - (x (j - m) : ℤ))) := by rw [hS]
        _ = (3 : ℤ) ^ m * ((2 : ℤ) ^ a (i - 1 - m) * ((x (i - m) : ℤ) - (x (j - m) : ℤ))) := by ring
        _ = (3 : ℤ) ^ m * (3 * ((x (i - (m + 1)) : ℤ) - (x (j - (m + 1)) : ℤ))) := by rw [hstepZ]
        _ = (3 : ℤ) ^ (m + 1) * ((x (i - (m + 1)) : ℤ) - (x (j - (m + 1)) : ℤ)) := by rw [pow_succ]; ring
  obtain ⟨S, hS⟩ := hdiff n (le_refl n)
  have h3dvd : ((3 ^ n : ℕ) : ℤ) ∣ ((x i : ℤ) - (x j : ℤ)) := by
    have hcop : Nat.Coprime (3 ^ n) (2 ^ S) :=
      Nat.Coprime.pow n S (by decide : Nat.Coprime 3 2)
    have hcopZ : IsCoprime ((3 ^ n : ℕ) : ℤ) ((2 ^ S : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcop
    have hdvd_prod : ((3 ^ n : ℕ) : ℤ) ∣ ((2 ^ S : ℕ) : ℤ) * ((x i : ℤ) - (x j : ℤ)) := by
      refine ⟨(x (i - n) : ℤ) - (x (j - n) : ℤ), ?_⟩
      push_cast; exact hS
    exact hcopZ.dvd_of_dvd_mul_left hdvd_prod
  have h2dvd : (2 : ℤ) ∣ ((x i : ℤ) - (x j : ℤ)) := by
    have h1 := hodd i hi.2
    have h2 := hodd j hj.2
    omega
  have h23dvd : ((2 * 3 ^ n : ℕ) : ℤ) ∣ ((x i : ℤ) - (x j : ℤ)) := by
    have hcop : Nat.Coprime 2 (3 ^ n) := Nat.Coprime.pow_right n (by decide : Nat.Coprime 2 3)
    have hcopZ : IsCoprime (2 : ℤ) ((3 ^ n : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    simpa [Nat.cast_mul] using hcopZ.mul_dvd h2dvd h3dvd
  obtain ⟨q, hq⟩ := h23dvd
  have hxi := hM i hi.2
  have hxj := hM j hj.2
  have hq0 : q = 0 := by
    have hpos : (0 : ℤ) < ((2 * 3 ^ n : ℕ) : ℤ) := by positivity
    by_contra hqne
    rcases lt_or_gt_of_ne hqne with hneg | hgt
    · have : ((2 * 3 ^ n : ℕ) : ℤ) * q ≤ -((2 * 3 ^ n : ℕ) : ℤ) := by nlinarith
      omega
    · have : ((2 * 3 ^ n : ℕ) : ℤ) ≤ ((2 * 3 ^ n : ℕ) : ℤ) * q := by nlinarith
      omega
  rw [hq0, mul_zero] at hq
  have hx_eq : x i = x j := by omega
  exact hinj hi.2 hj.2 hx_eq

-- Step product drift over a single n-step window
private lemma window_drift (K n : ℕ) (x a : ℕ → ℕ)
    (hstep : ∀ i < K - 1, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1)
    {i : ℕ} (hi1 : n ≤ i) (hi2 : i < K) :
    3 ^ n * x (i - n) ≤ 2 ^ (∑ r : Fin n, a (i - 1 - r.val)) * x i := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_le : m ≤ i := by omega
    have hrec := ih hm_le
    have hsum : ∑ r : Fin (m + 1), a (i - 1 - r.val) =
        (∑ r : Fin m, a (i - 1 - r.val)) + a (i - 1 - m) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsum, pow_add, pow_succ]
    have hs : 2 ^ a (i - 1 - m) * x (i - m) = 3 * x (i - 1 - m) + 1 := by
      have := (hstep (i - 1 - m) (by omega)).2
      have heq : i - 1 - m + 1 = i - m := by omega
      rwa [heq] at this
    have heq_idx : x (i - 1 - m) = x (i - (m + 1)) := by congr 1; omega
    rw [heq_idx] at hs
    calc 3 ^ m * 3 * x (i - (m + 1))
        = 3 ^ m * (3 * x (i - (m + 1))) := by ring
      _ ≤ 3 ^ m * (2 ^ a (i - 1 - m) * x (i - m)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ a (i - 1 - m) * (3 ^ m * x (i - m)) := by ring
      _ ≤ 2 ^ a (i - 1 - m) * (2 ^ (∑ r : Fin m, a (i - 1 - r.val)) * x i) := Nat.mul_le_mul_left _ hrec
      _ = 2 ^ (∑ r : Fin m, a (i - 1 - r.val)) * 2 ^ a (i - 1 - m) * x i := by ring
      _ = 2 ^ ((∑ r : Fin m, a (i - 1 - r.val)) + a (i - 1 - m)) * x i := by rw [pow_add]

-- Subset product drift with cancellation: 3 ^ (n * D.card) ≤ 2 ^ (∑_{i ∈ D} S_i) * M ^ U
private lemma subset_product_drift (K n M : ℕ) (x a : ℕ → ℕ)
    (hodd : ∀ i < K, x i % 2 = 1)
    (hstep : ∀ i < K - 1, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (hM : ∀ i < K, x i ≤ M)
    (D : Finset ℕ) (hD : ∀ i ∈ D, n ≤ i ∧ i < K) :
    3 ^ (n * D.card) ≤
      2 ^ (∑ i ∈ D, ∑ r : Fin n, a (i - 1 - r.val)) *
      M ^ (D \ D.image (fun i => i - n)).card := by
  classical
  have hprod_win : ∏ i ∈ D, (3 ^ n * x (i - n)) ≤
      ∏ i ∈ D, (2 ^ (∑ r : Fin n, a (i - 1 - r.val)) * x i) :=
    Finset.prod_le_prod' fun i hi => window_drift K n x a hstep (hD i hi).1 (hD i hi).2
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul,
    Finset.prod_pow_eq_pow_sum] at hprod_win
  set Dsh : Finset ℕ := D.image (fun i => i - n)
  have hprod_sh : ∏ i ∈ D, x (i - n) = ∏ j ∈ Dsh, x j := by
    rw [Finset.prod_image]
    intro i1 hi1 i2 hi2 heq
    dsimp only at heq
    have h1 := (hD i1 hi1).1
    have h2 := (hD i2 hi2).1
    omega
  rw [hprod_sh] at hprod_win
  have hdisj1 : Disjoint (D ∩ Dsh) (D \ Dsh) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2; exact (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
  have hdisj2 : Disjoint (Dsh ∩ D) (Dsh \ D) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2; exact (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
  have hu1 : (D ∩ Dsh) ∪ (D \ Dsh) = D := by
    ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hu2 : (Dsh ∩ D) ∪ (Dsh \ D) = Dsh := by
    ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hD_split : ∏ i ∈ D, x i = (∏ j ∈ D ∩ Dsh, x j) * (∏ i ∈ D \ Dsh, x i) := by
    rw [← Finset.prod_union hdisj1, hu1]
  have hDsh_split : ∏ j ∈ Dsh, x j = (∏ j ∈ D ∩ Dsh, x j) * (∏ j ∈ Dsh \ D, x j) := by
    rw [Finset.inter_comm, ← Finset.prod_union hdisj2, hu2]
  have hcommon_pos : 0 < ∏ j ∈ D ∩ Dsh, x j := by
    apply Finset.prod_pos
    intro j hj
    have hjD : j ∈ D := (Finset.mem_inter.mp hj).1
    have := hodd j (hD j hjD).2
    omega
  have hbot_ge1 : 1 ≤ ∏ j ∈ Dsh \ D, x j := by
    have : 0 < ∏ j ∈ Dsh \ D, x j := by
      apply Finset.prod_pos
      intro j hj
      have hjsh : j ∈ Dsh := (Finset.mem_sdiff.mp hj).1
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hjsh
      have := hodd (i - n) (by have := hD i hi; omega)
      omega
    omega
  have htop_le : ∏ i ∈ D \ Dsh, x i ≤ M ^ (D \ Dsh).card := by
    calc ∏ i ∈ D \ Dsh, x i ≤ ∏ _i ∈ D \ Dsh, M :=
            Finset.prod_le_prod' fun i hi => hM i (hD i (Finset.mem_sdiff.mp hi).1).2
      _ = M ^ (D \ Dsh).card := Finset.prod_const M
  rw [hD_split, hDsh_split] at hprod_win
  have hstep1 : (∏ j ∈ D ∩ Dsh, x j) * 3 ^ (n * D.card) ≤
      (∏ j ∈ D ∩ Dsh, x j) * (2 ^ (∑ i ∈ D, ∑ r : Fin n, a (i - 1 - r.val)) * M ^ (D \ Dsh).card) := by
    calc (∏ j ∈ D ∩ Dsh, x j) * 3 ^ (n * D.card)
        = 3 ^ (n * D.card) * ((∏ j ∈ D ∩ Dsh, x j) * 1) := by ring
      _ ≤ 3 ^ (n * D.card) * ((∏ j ∈ D ∩ Dsh, x j) * (∏ j ∈ Dsh \ D, x j)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbot_ge1)
      _ ≤ 2 ^ (∑ i ∈ D, ∑ r : Fin n, a (i - 1 - r.val)) * ((∏ j ∈ D ∩ Dsh, x j) * (∏ i ∈ D \ Dsh, x i)) :=
            hprod_win
      _ = (∏ j ∈ D ∩ Dsh, x j) * (2 ^ (∑ i ∈ D, ∑ r : Fin n, a (i - 1 - r.val)) * (∏ i ∈ D \ Dsh, x i)) := by ring
      _ ≤ (∏ j ∈ D ∩ Dsh, x j) * (2 ^ (∑ i ∈ D, ∑ r : Fin n, a (i - 1 - r.val)) * M ^ (D \ Dsh).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htop_le)
  exact Nat.le_of_mul_le_mul_left hstep1 hcommon_pos

-- Master zero-log inequality (p = 16, q = 33, z = 7/5):
-- L^(33*L) * 3^(16*n*L) * u^(33*E_D) ≤ ((7/5)*B)^(33*n*L) * M^(16*U)
private lemma master_ineq (K n M : ℕ) (x a : ℕ → ℕ)
    (hinj : Set.InjOn x (Set.Iio K))
    (hodd : ∀ i < K, x i % 2 = 1)
    (hstep : ∀ i < K - 1, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (hM_le : ∀ i < K, x i ≤ M) (hM_lt : M < 2 * 3 ^ n)
    (D : Finset ℕ) (hD : ∀ i ∈ D, n ≤ i ∧ i < K)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : (7 / 5 : ℝ) * u < 1) :
    let L := D.card
    let B : ℝ := 1 + (7 / 5 : ℝ) / (1 - (7 / 5 : ℝ) * u)
    let ED := ∑ i ∈ D, ∑ r : Fin n, (a (i - 1 - r.val) - 2)
    let U := (D \ D.image (fun i => i - n)).card
    (L : ℝ) ^ (33 * L) * (3 : ℝ) ^ (16 * n * L) * u ^ (33 * ED) ≤
      ((7 / 5 : ℝ) * B) ^ (33 * n * L) * (M : ℝ) ^ (16 * U) := by
  classical
  dsimp only
  set L := D.card
  set z : ℝ := 7 / 5
  set B : ℝ := 1 + z / (1 - z * u)
  set Ssum := ∑ i ∈ D, ∑ r : Fin n, a (i - 1 - r.val)
  set ED := ∑ i ∈ D, ∑ r : Fin n, (a (i - 1 - r.val) - 2)
  set U := (D \ D.image (fun i => i - n)).card
  have hz : (0 : ℝ) < z := by dsimp only [z]; norm_num
  have h1zu : 0 < 1 - z * u := by linarith
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  -- Map D injectively into words of length n
  let word : ℕ → (Fin n → ℕ) := fun i r => a (i - 1 - r.val)
  have hword_inj : Set.InjOn word (↑D) := by
    intro i hi j hj heq
    have hi' : i ∈ Finset.Ico n K := Finset.mem_Ico.mpr (hD i hi)
    have hj' : j ∈ Finset.Ico n K := Finset.mem_Ico.mpr (hD j hj)
    exact word_inj_of_lt_two_mul_pow3 K n x a hinj hodd hstep
      (fun t ht => lt_of_le_of_lt (hM_le t ht) hM_lt) hi' hj' heq
  have hdict : ∑ i ∈ D, z ^ (∑ r : Fin n, (a (i - 1 - r.val) - 1)) *
      u ^ (∑ r : Fin n, (a (i - 1 - r.val) - 2)) ≤ B ^ n := by
    have himg := tilted_dict_bound n (D.image word) z u hz hu0 hu1 (fun w hw r => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      have := hD i hi
      exact (hstep (i - 1 - r.val) (by omega)).1)
    rw [Finset.sum_image hword_inj] at himg
    exact himg
  have hamgm := am_gm_prod_le_pow D
    (fun i => z ^ (∑ r : Fin n, (a (i - 1 - r.val) - 1)) * u ^ (∑ r : Fin n, (a (i - 1 - r.val) - 2)))
    (fun i _ => mul_nonneg (pow_nonneg (le_of_lt hz) _) (pow_nonneg hu0 _))
  have hsum_le : (∑ i ∈ D, z ^ (∑ r : Fin n, (a (i - 1 - r.val) - 1)) *
      u ^ (∑ r : Fin n, (a (i - 1 - r.val) - 2))) ^ L ≤ B ^ (n * L) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => by positivity) hdict L
  have hprod_eval : ∏ i ∈ D, (z ^ (∑ r : Fin n, (a (i - 1 - r.val) - 1)) *
      u ^ (∑ r : Fin n, (a (i - 1 - r.val) - 2))) =
      z ^ (Ssum - n * L) * u ^ ED := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    congr 2
    have hsub1 : ∀ i ∈ D, ∑ r : Fin n, (a (i - 1 - r.val) - 1) + n = ∑ r : Fin n, a (i - 1 - r.val) := by
      intro i hi
      have h1 : ∑ r : Fin n, (a (i - 1 - r.val) - 1) + ∑ _r : Fin n, 1 = ∑ r : Fin n, a (i - 1 - r.val) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have := (hstep (i - 1 - r.val) (by have := hD i hi; omega)).1
        omega
      simpa using h1
    have htot : (∑ i ∈ D, ∑ r : Fin n, (a (i - 1 - r.val) - 1)) + n * L = Ssum := by
      calc (∑ i ∈ D, ∑ r : Fin n, (a (i - 1 - r.val) - 1)) + n * L
          = (∑ i ∈ D, ∑ r : Fin n, (a (i - 1 - r.val) - 1)) + ∑ _i ∈ D, n := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ i ∈ D, ((∑ r : Fin n, (a (i - 1 - r.val) - 1)) + n) := (Finset.sum_add_distrib).symm
        _ = ∑ i ∈ D, ∑ r : Fin n, a (i - 1 - r.val) := Finset.sum_congr rfl hsub1
    omega
  have h1_base : (L : ℝ) ^ L * (z ^ (Ssum - n * L) * u ^ ED) ≤ B ^ (n * L) := by
    rw [← hprod_eval]; exact le_trans hamgm hsum_le
  -- Multiply by z ^ (n * L) to clear subtraction
  have hnL_le : n * L ≤ Ssum := by
    have h1 : ∀ i ∈ D, n ≤ ∑ r : Fin n, a (i - 1 - r.val) := by
      intro i hi
      calc n = ∑ _r : Fin n, 1 := by simp
        _ ≤ ∑ r : Fin n, a (i - 1 - r.val) := Finset.sum_le_sum fun r _ =>
            (hstep (i - 1 - r.val) (by have := hD i hi; omega)).1
    calc n * L = ∑ _i ∈ D, n := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ Ssum := Finset.sum_le_sum h1
  have h1_clean : (L : ℝ) ^ L * z ^ Ssum * u ^ ED ≤ (z * B) ^ (n * L) := by
    have hm := mul_le_mul_of_nonneg_left h1_base (pow_nonneg (le_of_lt hz) (n * L))
    have hlhs : z ^ (n * L) * ((L : ℝ) ^ L * (z ^ (Ssum - n * L) * u ^ ED)) =
        (L : ℝ) ^ L * z ^ Ssum * u ^ ED := by
      have : z ^ (n * L) * z ^ (Ssum - n * L) = z ^ Ssum := by
        rw [← pow_add, Nat.add_sub_cancel' hnL_le]
      calc z ^ (n * L) * ((L : ℝ) ^ L * (z ^ (Ssum - n * L) * u ^ ED))
          = (L : ℝ) ^ L * (z ^ (n * L) * z ^ (Ssum - n * L)) * u ^ ED := by ring
        _ = (L : ℝ) ^ L * z ^ Ssum * u ^ ED := by rw [this]
    rw [hlhs, ← mul_pow] at hm
    exact hm
  -- Raise h1_clean to 33
  have h1_33 : (L : ℝ) ^ (33 * L) * z ^ (33 * Ssum) * u ^ (33 * ED) ≤ (z * B) ^ (33 * n * L) := by
    have hp := pow_le_pow_left₀ (by positivity) h1_clean 33
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at hp
    have he1 : L * 33 = 33 * L := Nat.mul_comm _ _
    have he2 : Ssum * 33 = 33 * Ssum := Nat.mul_comm _ _
    have he3 : ED * 33 = 33 * ED := Nat.mul_comm _ _
    have he4 : n * L * 33 = 33 * n * L := by ring
    rwa [he1, he2, he3, he4] at hp
  -- From subset_product_drift: 3 ^ (n * L) ≤ 2 ^ Ssum * M ^ U, raise to 16 and use 2 ^ 16 ≤ z ^ 33
  have hdriftN := subset_product_drift K n M x a hodd hstep hM_le D hD
  have hdriftR : (3 : ℝ) ^ (n * L) ≤ (2 : ℝ) ^ Ssum * (M : ℝ) ^ U := by exact_mod_cast hdriftN
  have h2z : (2 : ℝ) ^ 16 ≤ z ^ 33 := by dsimp only [z]; norm_num
  have hdrift_16 : (3 : ℝ) ^ (16 * n * L) ≤ z ^ (33 * Ssum) * (M : ℝ) ^ (16 * U) := by
    have hp := pow_le_pow_left₀ (by positivity) hdriftR 16
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hp
    have h2pow : (2 : ℝ) ^ (Ssum * 16) ≤ z ^ (33 * Ssum) := by
      rw [show Ssum * 16 = 16 * Ssum by ring, pow_mul, show 33 * Ssum = 33 * Ssum by rfl, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h2z Ssum
    have h1 : (3 : ℝ) ^ (n * L * 16) ≤ z ^ (33 * Ssum) * (M : ℝ) ^ (U * 16) :=
      le_trans hp (mul_le_mul_of_nonneg_right h2pow (by positivity))
    have he1 : n * L * 16 = 16 * n * L := by ring
    have he2 : U * 16 = 16 * U := by ring
    rwa [he1, he2] at h1
  -- Combine h1_33 and hdrift_16 and cancel z ^ (33 * Ssum) > 0!
  have hzS_pos : (0 : ℝ) < z ^ (33 * Ssum) := pow_pos hz _
  have hcomb : z ^ (33 * Ssum) * ((L : ℝ) ^ (33 * L) * (3 : ℝ) ^ (16 * n * L) * u ^ (33 * ED)) ≤
      z ^ (33 * Ssum) * ((z * B) ^ (33 * n * L) * (M : ℝ) ^ (16 * U)) := by
    calc z ^ (33 * Ssum) * ((L : ℝ) ^ (33 * L) * (3 : ℝ) ^ (16 * n * L) * u ^ (33 * ED))
        = ((L : ℝ) ^ (33 * L) * z ^ (33 * Ssum) * u ^ (33 * ED)) * (3 : ℝ) ^ (16 * n * L) := by ring
      _ ≤ (z * B) ^ (33 * n * L) * (z ^ (33 * Ssum) * (M : ℝ) ^ (16 * U)) :=
            mul_le_mul h1_33 hdrift_16 (by positivity) (by positivity)
      _ = z ^ (33 * Ssum) * ((z * B) ^ (33 * n * L) * (M : ℝ) ^ (16 * U)) := by ring
  exact le_of_mul_le_mul_left hcomb hzS_pos

-- Elementary growth lemma: for n ≥ 512, (200000 * n ^ 2) ^ 8 ≤ (2 * 3 ^ (n - 1)) ^ 5
private lemma n_sq_growth (n : ℕ) (hn : 512 ≤ n) :
    (200000 * n ^ 2) ^ 8 ≤ (2 * 3 ^ (n - 1)) ^ 5 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero =>
    calc (200000 * (512 + 0) ^ 2) ^ 8
        ≤ (3 ^ 23) ^ 8 := Nat.pow_le_pow_left (by norm_num) 8
      _ = 3 ^ 184 := by rw [← pow_mul]
      _ ≤ 3 ^ 2555 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (3 ^ 511) ^ 5 := by rw [← pow_mul]
      _ ≤ (2 * 3 ^ (512 + 0 - 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  | succ d ih =>
    set m := 512 + d
    have hm : 512 ≤ m := by omega
    have hstep1 : ((m + 1) ^ 2) ^ 8 ≤ 243 * (m ^ 2) ^ 8 := by
      have h1 : (m + 1) ^ 16 ≤ 243 * m ^ 16 := by
        have hm1 : 512 * (m + 1) ≤ 513 * m := by omega
        have hpow := Nat.pow_le_pow_left hm1 16
        rw [mul_pow, mul_pow] at hpow
        have h513 : 513 ^ 16 ≤ 243 * 512 ^ 16 := by norm_num
        have hmul : 512 ^ 16 * (m + 1) ^ 16 ≤ 512 ^ 16 * (243 * m ^ 16) := by
          calc 512 ^ 16 * (m + 1) ^ 16 ≤ 513 ^ 16 * m ^ 16 := hpow
            _ ≤ (243 * 512 ^ 16) * m ^ 16 := Nat.mul_le_mul_right _ h513
            _ = 512 ^ 16 * (243 * m ^ 16) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
      simpa [← pow_mul] using h1
    have hsub : 512 + (d + 1) - 1 = (m - 1) + 1 := by omega
    have h1 : (200000 * (m + 1) ^ 2) ^ 8 ≤ 243 * (200000 * m ^ 2) ^ 8 := by
      rw [mul_pow, mul_pow]
      calc 200000 ^ 8 * ((m + 1) ^ 2) ^ 8 ≤ 200000 ^ 8 * (243 * (m ^ 2) ^ 8) := Nat.mul_le_mul_left _ hstep1
        _ = 243 * (200000 ^ 8 * (m ^ 2) ^ 8) := by ring
    have h2 : 243 * (2 * 3 ^ (m - 1)) ^ 5 = (2 * 3 ^ (512 + (d + 1) - 1)) ^ 5 := by
      simp only [hsub, pow_succ, mul_pow]
      ring
    have hih : (200000 * m ^ 2) ^ 8 ≤ (2 * 3 ^ (m - 1)) ^ 5 := ih (by omega)
    calc (200000 * (512 + (d + 1)) ^ 2) ^ 8
        = (200000 * (m + 1) ^ 2) ^ 8 := by rfl
      _ ≤ 243 * (200000 * m ^ 2) ^ 8 := h1
      _ ≤ 243 * (2 * 3 ^ (m - 1)) ^ 5 := Nat.mul_le_mul_left _ hih
      _ = (2 * 3 ^ (512 + (d + 1) - 1)) ^ 5 := h2

private lemma two_mul_pow3_le_pow4 (n : ℕ) (hn : 3 ≤ n) : 2 * 3 ^ n ≤ 4 ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [show 3 + (d + 1) = (3 + d) + 1 by omega, pow_succ, pow_succ]
    omega

-- Pure ℕ constant comparisons (Nat.pow never unfolds npowRec!)
private lemma nat_const1_lt : 337 ^ 264 * 3 < 3 ^ 293 * 100 ^ 264 := by
  have ha : 337 ^ 11 * 1000 < 1199 * 3 ^ 12 * 100 ^ 11 := by norm_num
  have h6 : 1199 ^ 6 * 1000 < 2972 * 1000 ^ 6 := by norm_num
  have h4 : 2972 ^ 4 * 3 < 3 ^ 5 * 1000 ^ 4 := by norm_num
  have hb : 1199 ^ 24 * 3 < 3 ^ 5 * 1000 ^ 24 := by
    have hp := Nat.pow_lt_pow_left h6 (by decide : 4 ≠ 0)
    rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul] at hp
    have hmul : (1199 ^ 24 * 1000 ^ 4) * 3 < (2972 ^ 4 * 1000 ^ 24) * 3 := Nat.mul_lt_mul_of_pos_right hp (by decide)
    have hmul2 : (2972 ^ 4 * 3) * 1000 ^ 24 < (3 ^ 5 * 1000 ^ 4) * 1000 ^ 24 :=
      Nat.mul_lt_mul_of_pos_right h4 (by positivity)
    have hlt : 1000 ^ 4 * (1199 ^ 24 * 3) < 1000 ^ 4 * (3 ^ 5 * 1000 ^ 24) := by linarith
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hp := Nat.pow_lt_pow_left ha (by decide : 24 ≠ 0)
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hp
  have h1 : 1000 ^ 24 * (337 ^ 264 * 3) < 1000 ^ 24 * (3 ^ 293 * 100 ^ 264) := by
    calc 1000 ^ 24 * (337 ^ 264 * 3) = (337 ^ 264 * 1000 ^ 24) * 3 := by ring
      _ < (1199 ^ 24 * 3 ^ 288 * 100 ^ 264) * 3 := Nat.mul_lt_mul_of_pos_right hp (by decide)
      _ = (1199 ^ 24 * 3) * (3 ^ 288 * 100 ^ 264) := by ring
      _ < (3 ^ 5 * 1000 ^ 24) * (3 ^ 288 * 100 ^ 264) := Nat.mul_lt_mul_of_pos_right hb (by positivity)
      _ = 1000 ^ 24 * (3 ^ 293 * 100 ^ 264) := by
          have : 3 ^ 5 * 3 ^ 288 = 3 ^ 293 := by rw [← pow_add]
          calc (3 ^ 5 * 1000 ^ 24) * (3 ^ 288 * 100 ^ 264)
              = 1000 ^ 24 * ((3 ^ 5 * 3 ^ 288) * 100 ^ 264) := by ring
            _ = 1000 ^ 24 * (3 ^ 293 * 100 ^ 264) := by rw [this]
  exact Nat.lt_of_mul_lt_mul_left h1

private lemma nat_const2_lt : 84 ^ 264 * 6 < 3 ^ 293 * 25 ^ 264 := by
  have ha : 84 ^ 11 * 100 < 116 * 3 ^ 12 * 25 ^ 11 := by norm_num
  have h6 : 116 ^ 6 * 100 < 244 * 100 ^ 6 := by norm_num
  have h4 : 244 ^ 4 * 6 < 3 ^ 5 * 100 ^ 4 := by norm_num
  have hb : 116 ^ 24 * 6 < 3 ^ 5 * 100 ^ 24 := by
    have hp := Nat.pow_lt_pow_left h6 (by decide : 4 ≠ 0)
    rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul] at hp
    have hmul : (116 ^ 24 * 100 ^ 4) * 6 < (244 ^ 4 * 100 ^ 24) * 6 := Nat.mul_lt_mul_of_pos_right hp (by decide)
    have hmul2 : (244 ^ 4 * 6) * 100 ^ 24 < (3 ^ 5 * 100 ^ 4) * 100 ^ 24 :=
      Nat.mul_lt_mul_of_pos_right h4 (by positivity)
    have hlt : 100 ^ 4 * (116 ^ 24 * 6) < 100 ^ 4 * (3 ^ 5 * 100 ^ 24) := by linarith
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hp := Nat.pow_lt_pow_left ha (by decide : 24 ≠ 0)
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hp
  have h1 : 100 ^ 24 * (84 ^ 264 * 6) < 100 ^ 24 * (3 ^ 293 * 25 ^ 264) := by
    calc 100 ^ 24 * (84 ^ 264 * 6) = (84 ^ 264 * 100 ^ 24) * 6 := by ring
      _ < (116 ^ 24 * 3 ^ 288 * 25 ^ 264) * 6 := Nat.mul_lt_mul_of_pos_right hp (by decide)
      _ = (116 ^ 24 * 6) * (3 ^ 288 * 25 ^ 264) := by ring
      _ < (3 ^ 5 * 100 ^ 24) * (3 ^ 288 * 25 ^ 264) := Nat.mul_lt_mul_of_pos_right hb (by positivity)
      _ = 100 ^ 24 * (3 ^ 293 * 25 ^ 264) := by
          have : 3 ^ 5 * 3 ^ 288 = 3 ^ 293 := by rw [← pow_add]
          calc (3 ^ 5 * 100 ^ 24) * (3 ^ 288 * 25 ^ 264)
              = 100 ^ 24 * ((3 ^ 5 * 3 ^ 288) * 25 ^ 264) := by ring
            _ = 100 ^ 24 * (3 ^ 293 * 25 ^ 264) := by rw [this]
  exact Nat.lt_of_mul_lt_mul_left h1

private lemma branch1_contra (n K M L U ED : ℕ)
    (hn512 : 512 ≤ n) (hL_pos : 0 < L) (hKL : 999 * K ≤ 1000 * L)
    (hL_ge : 5120 * n ^ 2 ≤ L) (hU_le : U ≤ n) (hED_bd : 1998 * ED ≤ n * L)
    (hK8_ge : (2 * 3 ^ (n - 1)) ^ 5 ≤ K ^ 8) (hM_pow4 : M ≤ 4 ^ n)
    (hmast : (L : ℝ) ^ (33 * L) * (3 : ℝ) ^ (16 * n * L) * (1 / 500 : ℝ) ^ (33 * ED) ≤
      ((7 / 5 : ℝ) * (1 + (7 / 5 : ℝ) / (1 - (7 / 5 : ℝ) * (1 / 500 : ℝ)))) ^ (33 * n * L) *
      (M : ℝ) ^ (16 * U)) : False := by
  -- Clear denominators immediately to pure ℕ!
  have hB_le : (7 / 5 : ℝ) * (1 + (7 / 5 : ℝ) / (1 - (7 / 5 : ℝ) * (1 / 500 : ℝ))) ≤ 337 / 100 := by
    norm_num
  have h500_pos : (0 : ℝ) < (500 : ℝ) ^ (33 * ED) := by positivity
  have h100_pos : (0 : ℝ) < (100 : ℝ) ^ (33 * n * L) := by positivity
  have hmastN : L ^ (33 * L) * 3 ^ (16 * n * L) * 100 ^ (33 * n * L) ≤
      337 ^ (33 * n * L) * 500 ^ (33 * ED) * M ^ (16 * U) := by
    have hR : ((L ^ (33 * L) * 3 ^ (16 * n * L) * 100 ^ (33 * n * L) : ℕ) : ℝ) ≤
        ((337 ^ (33 * n * L) * 500 ^ (33 * ED) * M ^ (16 * U) : ℕ) : ℝ) := by
      push_cast
      have hm1 := mul_le_mul_of_nonneg_right hmast (le_of_lt h500_pos)
      have hinv : (1 / 500 : ℝ) ^ (33 * ED) * (500 : ℝ) ^ (33 * ED) = 1 := by rw [← mul_pow]; norm_num
      have hlhs : (L : ℝ) ^ (33 * L) * (3 : ℝ) ^ (16 * n * L) * (1 / 500 : ℝ) ^ (33 * ED) *
          (500 : ℝ) ^ (33 * ED) = (L : ℝ) ^ (33 * L) * (3 : ℝ) ^ (16 * n * L) := by
        calc _ = (L : ℝ) ^ (33 * L) * (3 : ℝ) ^ (16 * n * L) *
                ((1 / 500 : ℝ) ^ (33 * ED) * (500 : ℝ) ^ (33 * ED)) := by ring
          _ = _ := by rw [hinv, mul_one]
      rw [hlhs] at hm1
      have hp := pow_le_pow_left₀ (by norm_num) hB_le (33 * n * L)
      have hm2 : (L : ℝ) ^ (33 * L) * (3 : ℝ) ^ (16 * n * L) ≤
          (337 / 100 : ℝ) ^ (33 * n * L) * (500 : ℝ) ^ (33 * ED) * (M : ℝ) ^ (16 * U) := by
        have := mul_le_mul_of_nonneg_right hp (show 0 ≤ (500 : ℝ) ^ (33 * ED) * (M : ℝ) ^ (16 * U) by positivity)
        linarith
      have hm3 := mul_le_mul_of_nonneg_right hm2 (le_of_lt h100_pos)
      have hr : (337 / 100 : ℝ) ^ (33 * n * L) * (500 : ℝ) ^ (33 * ED) * (M : ℝ) ^ (16 * U) *
          (100 : ℝ) ^ (33 * n * L) = (337 : ℝ) ^ (33 * n * L) * (500 : ℝ) ^ (33 * ED) * (M : ℝ) ^ (16 * U) := by
        have h1 : (337 / 100 : ℝ) ^ (33 * n * L) * (100 : ℝ) ^ (33 * n * L) = (337 : ℝ) ^ (33 * n * L) := by
          rw [← mul_pow]; norm_num
        calc _ = ((337 / 100 : ℝ) ^ (33 * n * L) * (100 : ℝ) ^ (33 * n * L)) *
                ((500 : ℝ) ^ (33 * ED) * (M : ℝ) ^ (16 * U)) := by ring
          _ = _ := by rw [h1]; ring
      linarith
    exact_mod_cast hR
  -- Everything from here is 100 pct PURE ℕ!
  have hL8_ge : 3 ^ (5 * n) ≤ 8 * L ^ 8 := by
    have h1 : 999 ^ 8 * (2 * 3 ^ (n - 1)) ^ 5 ≤ 1000 ^ 8 * L ^ 8 := by
      have hp := Nat.pow_le_pow_left hKL 8
      rw [mul_pow, mul_pow] at hp
      exact le_trans (Nat.mul_le_mul_left _ hK8_ge) hp
    have h2 : 1000 ^ 8 * 243 ≤ 8 * 999 ^ 8 * 32 := by norm_num
    have h3pow : 3 ^ (5 * n) = 243 * (3 ^ (n - 1)) ^ 5 := by
      rw [← pow_mul, show (n - 1) * 5 = 5 * n - 5 by omega]
      have : 5 * n = (5 * n - 5) + 5 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    have h3 : 1000 ^ 8 * 3 ^ (5 * n) ≤ 1000 ^ 8 * (8 * L ^ 8) := by
      calc 1000 ^ 8 * 3 ^ (5 * n) = (1000 ^ 8 * 243) * (3 ^ (n - 1)) ^ 5 := by rw [h3pow]; ring
        _ ≤ (8 * 999 ^ 8 * 32) * (3 ^ (n - 1)) ^ 5 := Nat.mul_le_mul_right _ h2
        _ = 8 * (999 ^ 8 * (2 * 3 ^ (n - 1)) ^ 5) := by rw [mul_pow]; ring
        _ ≤ 8 * (1000 ^ 8 * L ^ 8) := Nat.mul_le_mul_left 8 h1
        _ = 1000 ^ 8 * (8 * L ^ 8) := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by positivity)
  have h500_160 : (500 ^ (33 * ED)) ^ 160 ≤ 2 ^ (24 * n * L) := by
    have h500_20 : (500 ^ (33 * ED)) ^ 20 ≤ 2 ^ (3 * n * L) := by
      calc (500 ^ (33 * ED)) ^ 20 = 500 ^ (660 * ED) := by rw [← pow_mul]; congr 1; ring
        _ ≤ (2 ^ 9) ^ (660 * ED) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ (5940 * ED) := by rw [← pow_mul]; congr 1; ring
        _ ≤ 2 ^ (3 * n * L) := Nat.pow_le_pow_right (by decide) (by nlinarith only [hED_bd])
    calc (500 ^ (33 * ED)) ^ 160 = ((500 ^ (33 * ED)) ^ 20) ^ 8 := by rw [← pow_mul (500 ^ (33 * ED)) 20 8]
      _ ≤ (2 ^ (3 * n * L)) ^ 8 := Nat.pow_le_pow_left h500_20 8
      _ = 2 ^ (24 * n * L) := by rw [← pow_mul]; congr 1; ring
  have hM_160 : (M ^ (16 * U)) ^ 160 ≤ 2 ^ L := by
    calc (M ^ (16 * U)) ^ 160 = M ^ (2560 * U) := by rw [← pow_mul]; congr 1; ring
      _ ≤ (4 ^ n) ^ (2560 * U) := Nat.pow_le_pow_left hM_pow4 _
      _ = 2 ^ (5120 * n * U) := by
          rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]; congr 1; ring
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by
          have h1 : 5120 * n * U ≤ 5120 * n * n := Nat.mul_le_mul_left _ hU_le
          have h2 : 5120 * n * n = 5120 * n ^ 2 := by ring
          omega)
  have hLpow : 3 ^ (3300 * n * L) ≤ 2 ^ (1980 * L) * (L ^ (33 * L)) ^ 160 := by
    have h := Nat.pow_le_pow_left hL8_ge (660 * L)
    rw [mul_pow, ← pow_mul, ← pow_mul] at h
    have h8 : 8 ^ (660 * L) = 2 ^ (1980 * L) := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul]; congr 1; ring
    rw [h8] at h
    have he1 : 5 * n * (660 * L) = 3300 * n * L := by ring
    have he2 : (L ^ (33 * L)) ^ 160 = L ^ (8 * (660 * L)) := by rw [← pow_mul]; congr 1; ring
    rw [he2]; rwa [he1] at h
  have hpow160 := Nat.pow_le_pow_left hmastN 160
  rw [mul_pow, mul_pow, mul_pow, mul_pow] at hpow160
  have h2exp : 2 ^ (1980 * L) * 2 ^ (24 * n * L) * 2 ^ L ≤ 2 ^ (28 * n * L) := by
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have h1 : 1981 * L ≤ 4 * n * L := Nat.mul_le_mul_right L (by omega)
    linarith only [h1]
  have hfinal : 3 ^ (5860 * n * L) * 100 ^ (5280 * n * L) ≤ 337 ^ (5280 * n * L) * 2 ^ (28 * n * L) := by
    have he3 : (3 ^ (16 * n * L)) ^ 160 = 3 ^ (2560 * n * L) := by rw [← pow_mul]; congr 1; ring
    have he100 : (100 ^ (33 * n * L)) ^ 160 = 100 ^ (5280 * n * L) := by rw [← pow_mul]; congr 1; ring
    have he337 : (337 ^ (33 * n * L)) ^ 160 = 337 ^ (5280 * n * L) := by rw [← pow_mul]; congr 1; ring
    rw [he3, he100, he337] at hpow160
    calc 3 ^ (5860 * n * L) * 100 ^ (5280 * n * L)
        = 3 ^ (3300 * n * L) * (3 ^ (2560 * n * L) * 100 ^ (5280 * n * L)) := by
            rw [← mul_assoc, ← pow_add]; congr 2; ring
      _ ≤ (2 ^ (1980 * L) * (L ^ (33 * L)) ^ 160) * (3 ^ (2560 * n * L) * 100 ^ (5280 * n * L)) :=
            Nat.mul_le_mul_right _ hLpow
      _ = 2 ^ (1980 * L) * ((L ^ (33 * L)) ^ 160 * 3 ^ (2560 * n * L) * 100 ^ (5280 * n * L)) := by ring
      _ ≤ 2 ^ (1980 * L) * (337 ^ (5280 * n * L) * (500 ^ (33 * ED)) ^ 160 * (M ^ (16 * U)) ^ 160) :=
            Nat.mul_le_mul_left _ hpow160
      _ ≤ 2 ^ (1980 * L) * (337 ^ (5280 * n * L) * 2 ^ (24 * n * L) * 2 ^ L) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h500_160) hM_160)
      _ = 337 ^ (5280 * n * L) * (2 ^ (1980 * L) * 2 ^ (24 * n * L) * 2 ^ L) := by ring
      _ ≤ 337 ^ (5280 * n * L) * 2 ^ (28 * n * L) := Nat.mul_le_mul_left _ h2exp
  have h1465 : 337 ^ 1320 * 2 ^ 7 < 3 ^ 1465 * 100 ^ 1320 := by
    have hgen : ∀ (a c d : ℕ), a ^ 264 * 3 < c ^ 293 * d ^ 264 →
        a ^ 1320 * 2 ^ 7 < c ^ 1465 * d ^ 1320 := by
      intro a c d h
      have hlt := Nat.pow_lt_pow_left h (by decide : 5 ≠ 0)
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hlt
      have h27 : 2 ^ 7 ≤ 3 ^ 5 := by decide
      exact lt_of_le_of_lt (Nat.mul_le_mul_left (a ^ 1320) h27) hlt
    exact hgen 337 3 100 nat_const1_lt
  have hpos_exp : 4 * n * L ≠ 0 := by positivity
  have hp := Nat.pow_lt_pow_left h1465 hpos_exp
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at hp
  have he1 : 1320 * (4 * n * L) = 5280 * n * L := by ring
  have he2 : 7 * (4 * n * L) = 28 * n * L := by ring
  have he3 : 1465 * (4 * n * L) = 5860 * n * L := by ring
  rw [he1, he2, he3] at hp
  omega

private lemma branch2_contra (n K M b L U : ℕ)
    (hn512 : 512 ≤ n) (hL_pos : 0 < L) (hM_pos : 1 ≤ M)
    (hKL : 98 * K ≤ 100 * L) (hL_big : 44000 * n ^ 2 ≤ L) (hU_le : U ≤ n * b + n)
    (hMK : M ^ 5 ≤ K ^ 8) (hK8_ge : (2 * 3 ^ (n - 1)) ^ 5 ≤ K ^ 8)
    (hM_pow4 : M ≤ 4 ^ n) (hKb : K ^ (110 * b) ≤ 2 ^ K)
    (hmast : (L : ℝ) ^ (33 * L) * (3 : ℝ) ^ (16 * n * L) ≤
      (84 / 25 : ℝ) ^ (33 * n * L) * (M : ℝ) ^ (16 * U)) : False := by
  -- Clear denominator 25 ^ (33 * n * L) immediately to pure ℕ!
  have hmastN : L ^ (33 * L) * 3 ^ (16 * n * L) * 25 ^ (33 * n * L) ≤
      84 ^ (33 * n * L) * M ^ (16 * U) := by
    have hR : ((L ^ (33 * L) * 3 ^ (16 * n * L) * 25 ^ (33 * n * L) : ℕ) : ℝ) ≤
        ((84 ^ (33 * n * L) * M ^ (16 * U) : ℕ) : ℝ) := by
      push_cast
      have h25_pos : (0 : ℝ) < (25 : ℝ) ^ (33 * n * L) := by positivity
      have hm := mul_le_mul_of_nonneg_right hmast (le_of_lt h25_pos)
      have hr : (84 / 25 : ℝ) ^ (33 * n * L) * (M : ℝ) ^ (16 * U) * (25 : ℝ) ^ (33 * n * L) =
          (84 : ℝ) ^ (33 * n * L) * (M : ℝ) ^ (16 * U) := by
        have h1 : (84 / 25 : ℝ) ^ (33 * n * L) * (25 : ℝ) ^ (33 * n * L) = (84 : ℝ) ^ (33 * n * L) := by
          rw [← mul_pow]; norm_num
        calc _ = ((84 / 25 : ℝ) ^ (33 * n * L) * (25 : ℝ) ^ (33 * n * L)) * (M : ℝ) ^ (16 * U) := by ring
          _ = _ := by rw [h1]
      linarith
    exact_mod_cast hR
  -- Everything from here is 100 pct PURE ℕ!
  have hMb : M ^ (2750 * b) ≤ 2 ^ (41 * L) := by
    have h1N : M ^ (550 * b) ≤ 2 ^ (8 * K) := by
      calc M ^ (550 * b) = (M ^ 5) ^ (110 * b) := by rw [← pow_mul]; congr 1; ring
        _ ≤ (K ^ 8) ^ (110 * b) := Nat.pow_le_pow_left hMK _
        _ = (K ^ (110 * b)) ^ 8 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ (2 ^ K) ^ 8 := Nat.pow_le_pow_left hKb 8
        _ = 2 ^ (8 * K) := by rw [← pow_mul, Nat.mul_comm]
    calc M ^ (2750 * b) = (M ^ (550 * b)) ^ 5 := by rw [← pow_mul]; congr 1; ring
      _ ≤ (2 ^ (8 * K)) ^ 5 := Nat.pow_le_pow_left h1N 5
      _ = 2 ^ (40 * K) := by rw [← pow_mul]; congr 1; ring
      _ ≤ 2 ^ (41 * L) := Nat.pow_le_pow_right (by decide) (by omega)
  have hMn : M ^ (22000 * n) ≤ 2 ^ L := by
    calc M ^ (22000 * n) ≤ (4 ^ n) ^ (22000 * n) := Nat.pow_le_pow_left hM_pow4 _
      _ = 2 ^ (44000 * n ^ 2) := by
          rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]; congr 1; ring
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL_big
  have hMU_11000 : (M ^ (16 * U)) ^ 11000 ≤ 2 ^ (2624 * n * L) * 2 ^ (8 * L) := by
    have hMU_1375 : (M ^ (16 * U)) ^ 1375 ≤ 2 ^ (328 * n * L) * 2 ^ L := by
      calc (M ^ (16 * U)) ^ 1375 = M ^ (22000 * U) := by rw [← pow_mul]; congr 1; ring
        _ ≤ M ^ (22000 * (n * b + n)) := Nat.pow_le_pow_right hM_pos (Nat.mul_le_mul_left 22000 hU_le)
        _ = (M ^ (2750 * b)) ^ (8 * n) * M ^ (22000 * n) := by
            rw [Nat.mul_add, pow_add, ← pow_mul]; congr 2; ring
        _ ≤ (2 ^ (41 * L)) ^ (8 * n) * 2 ^ L :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hMb _) hMn
        _ = 2 ^ (328 * n * L) * 2 ^ L := by rw [← pow_mul]; congr 2; ring
    calc (M ^ (16 * U)) ^ 11000 = ((M ^ (16 * U)) ^ 1375) ^ 8 := by rw [← pow_mul (M ^ (16 * U)) 1375 8]
      _ ≤ (2 ^ (328 * n * L) * 2 ^ L) ^ 8 := Nat.pow_le_pow_left hMU_1375 8
      _ = 2 ^ (2624 * n * L) * 2 ^ (8 * L) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; congr 1 <;> (congr 1; ring)
  have hL8_ge : 3 ^ (5 * n) ≤ 9 * L ^ 8 := by
    have h1 : 98 ^ 8 * (2 * 3 ^ (n - 1)) ^ 5 ≤ 100 ^ 8 * L ^ 8 := by
      have hp := Nat.pow_le_pow_left hKL 8
      rw [mul_pow, mul_pow] at hp
      exact le_trans (Nat.mul_le_mul_left _ hK8_ge) hp
    have h2 : 100 ^ 8 * 243 ≤ 9 * 98 ^ 8 * 32 := by norm_num
    have h3pow : 3 ^ (5 * n) = 243 * (3 ^ (n - 1)) ^ 5 := by
      rw [← pow_mul, show (n - 1) * 5 = 5 * n - 5 by omega]
      have : 5 * n = (5 * n - 5) + 5 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    have h3 : 100 ^ 8 * 3 ^ (5 * n) ≤ 100 ^ 8 * (9 * L ^ 8) := by
      calc 100 ^ 8 * 3 ^ (5 * n) = (100 ^ 8 * 243) * (3 ^ (n - 1)) ^ 5 := by rw [h3pow]; ring
        _ ≤ (9 * 98 ^ 8 * 32) * (3 ^ (n - 1)) ^ 5 := Nat.mul_le_mul_right _ h2
        _ = 9 * (98 ^ 8 * (2 * 3 ^ (n - 1)) ^ 5) := by rw [mul_pow]; ring
        _ ≤ 9 * (100 ^ 8 * L ^ 8) := Nat.mul_le_mul_left 9 h1
        _ = 100 ^ 8 * (9 * L ^ 8) := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by positivity)
  have hLpow : 3 ^ (226875 * n * L) ≤ 3 ^ (90750 * L) * (L ^ (33 * L)) ^ 11000 := by
    have h := Nat.pow_le_pow_left hL8_ge (45375 * L)
    rw [mul_pow, ← pow_mul, ← pow_mul] at h
    have h9 : 9 ^ (45375 * L) = 3 ^ (90750 * L) := by
      rw [show (9 : ℕ) = 3 ^ 2 from rfl, ← pow_mul]; congr 1; ring
    rw [h9] at h
    have he1 : 5 * n * (45375 * L) = 226875 * n * L := by ring
    have he2 : (L ^ (33 * L)) ^ 11000 = L ^ (8 * (45375 * L)) := by rw [← pow_mul]; congr 1; ring
    rw [he2]; rwa [he1] at h
  have hpow11000 := Nat.pow_le_pow_left hmastN 11000
  rw [mul_pow, mul_pow, mul_pow] at hpow11000
  have h3e : 3 ^ (90750 * L) ≤ 3 ^ (178 * n * L) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right L (by omega))
  have h2e : 2 ^ (2624 * n * L) * 2 ^ (8 * L) ≤ 2 ^ (2625 * n * L) := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have h1 : 8 * L ≤ n * L := Nat.mul_le_mul_right L (by omega)
    linarith only [h1]
  have hfinal : 3 ^ (402875 * n * L) * 25 ^ (363000 * n * L) ≤
      84 ^ (363000 * n * L) * 3 ^ (178 * n * L) * 2 ^ (2625 * n * L) := by
    have he3 : (3 ^ (16 * n * L)) ^ 11000 = 3 ^ (176000 * n * L) := by rw [← pow_mul]; congr 1; ring
    have he25 : (25 ^ (33 * n * L)) ^ 11000 = 25 ^ (363000 * n * L) := by rw [← pow_mul]; congr 1; ring
    have he84 : (84 ^ (33 * n * L)) ^ 11000 = 84 ^ (363000 * n * L) := by rw [← pow_mul]; congr 1; ring
    rw [he3, he25, he84] at hpow11000
    calc 3 ^ (402875 * n * L) * 25 ^ (363000 * n * L)
        = 3 ^ (226875 * n * L) * (3 ^ (176000 * n * L) * 25 ^ (363000 * n * L)) := by
            rw [← mul_assoc, ← pow_add]; congr 2; ring
      _ ≤ (3 ^ (90750 * L) * (L ^ (33 * L)) ^ 11000) * (3 ^ (176000 * n * L) * 25 ^ (363000 * n * L)) :=
            Nat.mul_le_mul_right _ hLpow
      _ = 3 ^ (90750 * L) * ((L ^ (33 * L)) ^ 11000 * 3 ^ (176000 * n * L) * 25 ^ (363000 * n * L)) := by ring
      _ ≤ 3 ^ (90750 * L) * (84 ^ (363000 * n * L) * (M ^ (16 * U)) ^ 11000) :=
            Nat.mul_le_mul_left _ hpow11000
      _ ≤ 3 ^ (90750 * L) * (84 ^ (363000 * n * L) * (2 ^ (2624 * n * L) * 2 ^ (8 * L))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hMU_11000)
      _ = 84 ^ (363000 * n * L) * 3 ^ (90750 * L) * (2 ^ (2624 * n * L) * 2 ^ (8 * L)) := by ring
      _ ≤ 84 ^ (363000 * n * L) * 3 ^ (178 * n * L) * 2 ^ (2625 * n * L) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h3e) h2e
  have h4 : 84 ^ 1056 * 3 * 2 ^ 8 < 3 ^ 1172 * 25 ^ 1056 := by
    have hgen : ∀ (a c d : ℕ), a ^ 264 * 6 < c ^ 293 * d ^ 264 →
        a ^ 1056 * 3 * 2 ^ 8 < c ^ 1172 * d ^ 1056 := by
      intro a c d h
      have hlt := Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hlt
      have h64 : 3 * 2 ^ 8 ≤ 6 ^ 4 := by decide
      have hm := Nat.mul_le_mul_left (a ^ 1056) h64
      rw [← Nat.mul_assoc] at hm
      exact lt_of_le_of_lt hm hlt
    exact hgen 84 3 25 nat_const2_lt
  have hpos_exp : 1375 * n * L ≠ 0 := by positivity
  have hp := Nat.pow_lt_pow_left h4 hpos_exp
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at hp
  have hfin4 := Nat.pow_le_pow_left hfinal 4
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at hfin4
  have heL1 : 402875 * n * L * 4 = 1172 * (1375 * n * L) := by ring
  have heL2 : 363000 * n * L * 4 = 1056 * (1375 * n * L) := by ring
  rw [heL1, heL2] at hfin4
  have h3_le : 3 ^ (178 * n * L * 4) ≤ 3 ^ (1375 * n * L) :=
    Nat.pow_le_pow_right (by decide) (by
      have h1 : 712 * (n * L) ≤ 1375 * (n * L) := Nat.mul_le_mul_right _ (by decide)
      linarith only [h1])
  have h2_le : 2 ^ (2625 * n * L * 4) ≤ 2 ^ (8 * (1375 * n * L)) :=
    Nat.pow_le_pow_right (by decide) (by
      have h1 : 10500 * (n * L) ≤ 11000 * (n * L) := Nat.mul_le_mul_right _ (by decide)
      linarith only [h1])
  have hle_rhs : 84 ^ (1056 * (1375 * n * L)) * 3 ^ (178 * n * L * 4) * 2 ^ (2625 * n * L * 4) ≤
      84 ^ (1056 * (1375 * n * L)) * 3 ^ (1375 * n * L) * 2 ^ (8 * (1375 * n * L)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h3_le) h2_le
  omega

theorem Conjectures.Collatz.ShellPowerBarrier : (by
  classical
  exact (let arc := fun (K : ℕ) (x a : ℕ → ℕ) =>
      0 < K ∧ Set.InjOn x (Set.Iio K) ∧ (∀ i < K, x i % 2 = 1) ∧
      (∀ i < K - 1, 0 < a i ∧ 2 ^ a i * x (i+1) = 3 * x i + 1);
    ∀ (K : ℕ) (x a : ℕ → ℕ), arc K x a →
    let M := (Finset.range K).sup x;
    let E := ∑ i ∈ Finset.range (K - 1), (a i - 2);
    let b := ((Finset.range (K - 1)).filter fun i => 3 ≤ a i).card;
    2 * 3 ^ 511 ≤ K → M ^ 5 ≤ K ^ 8 →
      K < 2000 * E ∧ 2 ^ K < K ^ (110 * b))) := by
  classical
  dsimp only
  intro K x a ⟨hKpos, hinj, hodd, hstep⟩ hK511 hMK
  set M : ℕ := (Finset.range K).sup x
  set E : ℕ := ∑ i ∈ Finset.range (K - 1), (a i - 2)
  set b : ℕ := ((Finset.range (K - 1)).filter (fun i => 3 ≤ a i)).card
  have hM_le : ∀ i < K, x i ≤ M := fun i hi => Finset.le_sup (f := x) (Finset.mem_range.mpr hi)
  have hK_le_M : K ≤ M := by
    have himg_sub : (Finset.range K).image x ⊆ Finset.Icc 1 M := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      have ho := hodd i hi
      exact ⟨by omega, hM_le i hi⟩
    have hc := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injOn (fun i hi j hj h => hinj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h),
      Finset.card_range, Nat.card_Icc] at hc
    omega
  have hex_n : ∃ n : ℕ, M < 2 * 3 ^ n := by
    refine ⟨M + 1, ?_⟩
    have : M + 1 ≤ 3 ^ (M + 1) := le_of_lt (Nat.lt_pow_self (by decide : 1 < 3))
    omega
  obtain ⟨n, hM_lt, hM_min⟩ : ∃ n : ℕ, M < 2 * 3 ^ n ∧ ∀ m < n, 2 * 3 ^ m ≤ M :=
    ⟨Nat.find hex_n, Nat.find_spec hex_n, fun m hm => not_lt.mp (Nat.find_min hex_n hm)⟩
  have hn512 : 512 ≤ n := by
    by_contra hlt
    have hle : n ≤ 511 := by omega
    have hpow : 3 ^ n ≤ 3 ^ 511 := Nat.pow_le_pow_right (by decide) hle
    omega
  clear hK511 hex_n
  have hM_ge : 2 * 3 ^ (n - 1) ≤ M := hM_min (n - 1) (by omega)
  clear hM_min
  have hK8_ge : (2 * 3 ^ (n - 1)) ^ 5 ≤ K ^ 8 :=
    le_trans (Nat.pow_le_pow_left hM_ge 5) hMK
  have hK_big : 200000 * n ^ 2 ≤ K := by
    have hgr := n_sq_growth n hn512
    have hpow : (200000 * n ^ 2) ^ 8 ≤ K ^ 8 := le_trans hgr hK8_ge
    by_contra hlt
    have hlt' : K < 200000 * n ^ 2 := by omega
    have hlt8 : K ^ 8 < (200000 * n ^ 2) ^ 8 := Nat.pow_lt_pow_left hlt' (by decide)
    omega
  have hn_le_n2 : n ≤ n ^ 2 := by nlinarith only [hn512]
  have hM_pow4 : M ≤ 4 ^ n := le_trans (le_of_lt hM_lt) (two_mul_pow3_le_pow4 n (by omega))
  constructor
  · by_contra hneg
    have hE_le : 2000 * E ≤ K := by omega
    set D : Finset ℕ := Finset.Ico n K
    have hD_sub : ∀ i ∈ D, n ≤ i ∧ i < K := fun i hi => Finset.mem_Ico.mp hi
    set L : ℕ := D.card
    have hL_eq : L = K - n := by dsimp only [L, D]; rw [Nat.card_Ico]
    have hLn : L + n = K := by omega
    have hL_pos : 0 < L := by omega
    have hKL : 999 * K ≤ 1000 * L := by omega
    have hL_ge : 5120 * n ^ 2 ≤ L := by omega
    set U : ℕ := (D \ D.image (fun i => i - n)).card
    have hU_le : U ≤ n := by
      have hsub : D \ D.image (fun i => i - n) ⊆ Finset.Ico (K - n) K := by
        intro i hi
        rw [Finset.mem_sdiff] at hi
        obtain ⟨hiD, hinot⟩ := hi
        rw [Finset.mem_Ico] at hiD ⊢
        refine ⟨?_, hiD.2⟩
        by_contra hlt
        apply hinot
        rw [Finset.mem_image]
        refine ⟨i + n, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hc
      omega
    set ED : ℕ := ∑ i ∈ D, ∑ r : Fin n, (a (i - 1 - r.val) - 2)
    have hED_le : ED ≤ n * E := by
      calc ED = ∑ r : Fin n, ∑ i ∈ D, (a (i - 1 - r.val) - 2) := Finset.sum_comm
        _ ≤ ∑ _r : Fin n, E := by
            apply Finset.sum_le_sum
            intro r _
            have himg : ∑ i ∈ D, (a (i - 1 - r.val) - 2) =
                ∑ j ∈ D.image (fun i => i - 1 - r.val), (a j - 2) := by
              rw [Finset.sum_image]
              intro i1 hi1 i2 hi2 heq
              dsimp only at heq
              rw [Finset.mem_coe, Finset.mem_Ico] at hi1 hi2
              have := r.isLt; omega
            rw [himg]
            apply Finset.sum_le_sum_of_subset
            intro j hj
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            rw [Finset.mem_Ico] at hi
            rw [Finset.mem_range]; have := r.isLt; omega
        _ = n * E := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hED_bd : 1998 * ED ≤ n * L := by nlinarith only [hED_le, hE_le, hKL]
    have hmast := master_ineq K n M x a hinj hodd hstep hM_le hM_lt D hD_sub (1 / 500 : ℝ)
      (by norm_num) (by norm_num)
    exact branch1_contra n K M L U ED hn512 hL_pos hKL hL_ge hU_le hED_bd hK8_ge hM_pow4 hmast
  · by_contra hneg
    have hKb : K ^ (110 * b) ≤ 2 ^ K := by omega
    have hnb_le : 100 * n * b ≤ K := by
      have h23 : 2 ^ 19 ≤ 3 ^ 12 := by norm_num
      have h1 : 3 ^ (5 * (n - 1)) ≤ K ^ 8 := by
        calc 3 ^ (5 * (n - 1)) = (3 ^ (n - 1)) ^ 5 := by rw [← pow_mul, Nat.mul_comm]
          _ ≤ (2 * 3 ^ (n - 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
          _ ≤ K ^ 8 := hK8_ge
      have h2 : 2 ^ (95 * (n - 1)) ≤ K ^ 96 := by
        calc 2 ^ (95 * (n - 1)) = (2 ^ 19) ^ (5 * (n - 1)) := by rw [← pow_mul]; congr 1; ring
          _ ≤ (3 ^ 12) ^ (5 * (n - 1)) := Nat.pow_le_pow_left h23 _
          _ = (3 ^ (5 * (n - 1))) ^ 12 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
          _ ≤ (K ^ 8) ^ 12 := Nat.pow_le_pow_left h1 12
          _ = K ^ 96 := by rw [← pow_mul]
      have h3 : 2 ^ (95 * (n - 1) * (110 * b)) ≤ 2 ^ (96 * K) := by
        calc 2 ^ (95 * (n - 1) * (110 * b)) = (2 ^ (95 * (n - 1))) ^ (110 * b) := by rw [← pow_mul]
          _ ≤ (K ^ 96) ^ (110 * b) := Nat.pow_le_pow_left h2 _
          _ = (K ^ (110 * b)) ^ 96 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
          _ ≤ (2 ^ K) ^ 96 := Nat.pow_le_pow_left hKb 96
          _ = 2 ^ (96 * K) := by rw [← pow_mul, Nat.mul_comm]
      have hexp : 95 * (n - 1) * (110 * b) ≤ 96 * K :=
        (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h3
      have h511 : 511 * n ≤ 512 * (n - 1) := by omega
      have h4 : 100 * 96 * 512 * (n * b) ≤ 96 * 512 * K := by
        calc 100 * 96 * 512 * (n * b) = (100 * 96 * 512) * n * b := by ring
          _ ≤ (10450 * 511) * n * b := Nat.mul_le_mul_right b (Nat.mul_le_mul_right n (by norm_num))
          _ = 10450 * (511 * n) * b := by ring
          _ ≤ 10450 * (512 * (n - 1)) * b := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 10450 h511)
          _ = 512 * (95 * (n - 1) * (110 * b)) := by ring
          _ ≤ 512 * (96 * K) := Nat.mul_le_mul_left 512 hexp
          _ = 96 * 512 * K := by ring
      have h5 : 96 * 512 * (100 * n * b) ≤ 96 * 512 * K := by linarith only [h4]
      exact Nat.le_of_mul_le_mul_left h5 (by decide)
    set BadEdges : Finset ℕ := (Finset.range (K - 1)).filter (fun j => 3 ≤ a j)
    set D : Finset ℕ := (Finset.Ico n K).filter (fun i => ∀ r : Fin n, a (i - 1 - r.val) ≤ 2)
    have hD_sub : ∀ i ∈ D, n ≤ i ∧ i < K := fun i hi => Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
    have hdirty_le : (Finset.Ico n K \ D).card ≤ n * b := by
      have hsub : Finset.Ico n K \ D ⊆ BadEdges.biUnion (fun j => Finset.Icc (j + 1) (j + n)) := by
        intro i hi
        rw [Finset.mem_sdiff] at hi
        obtain ⟨hiIco, hinotD⟩ := hi
        rw [Finset.mem_filter] at hinotD
        have hnotall : ¬ ∀ r : Fin n, a (i - 1 - r.val) ≤ 2 := fun h => hinotD ⟨hiIco, h⟩
        push_neg at hnotall
        obtain ⟨r, hr⟩ := hnotall
        rw [Finset.mem_biUnion]
        rw [Finset.mem_Ico] at hiIco
        refine ⟨i - 1 - r.val, ?_, ?_⟩
        · simp only [BadEdges, Finset.mem_filter, Finset.mem_range]
          exact ⟨by have := r.isLt; omega, hr⟩
        · rw [Finset.mem_Icc]; have := r.isLt; omega
      calc (Finset.Ico n K \ D).card
          ≤ (BadEdges.biUnion (fun j => Finset.Icc (j + 1) (j + n))).card := Finset.card_le_card hsub
        _ ≤ BadEdges.sum (fun j => (Finset.Icc (j + 1) (j + n)).card) := Finset.card_biUnion_le
        _ = BadEdges.sum (fun _ => n) := Finset.sum_congr rfl (fun j _ => by rw [Nat.card_Icc]; omega)
        _ = b * n := by rw [Finset.sum_const, smul_eq_mul]
        _ = n * b := Nat.mul_comm _ _
    set L : ℕ := D.card
    have hL_ge_sub : K ≤ L + n + n * b := by
      have hsubD : D ⊆ Finset.Ico n K := Finset.filter_subset _ _
      have hcard_eq : (Finset.Ico n K \ D).card + D.card = (Finset.Ico n K).card :=
        Finset.card_sdiff_add_card_eq_card hsubD
      rw [Nat.card_Ico] at hcard_eq
      omega
    have hnb' : 100 * (n * b) ≤ K := by linarith only [hnb_le]
    have hKL : 98 * K ≤ 100 * L := by omega
    have hL_pos : 0 < L := by omega
    have hL_big : 44000 * n ^ 2 ≤ L := by omega
    set U : ℕ := (D \ D.image (fun i => i - n)).card
    have hU_le : U ≤ n * b + n := by
      have hsub : D \ D.image (fun i => i - n) ⊆
          Finset.Ico (K - n) K ∪ BadEdges.biUnion (fun j => Finset.Icc (j + 1 - n) j) := by
        intro i hi
        rw [Finset.mem_sdiff] at hi
        obtain ⟨hiD, hinot⟩ := hi
        have hiIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hiD).1
        rw [Finset.mem_union]
        by_cases htop : K - n ≤ i
        · exact Or.inl (Finset.mem_Ico.mpr ⟨htop, hiIco.2⟩)
        · right
          have hinD : i + n ∉ D := by
            intro hin
            apply hinot
            rw [Finset.mem_image]
            exact ⟨i + n, hin, by omega⟩
          have hinIco : i + n ∈ Finset.Ico n K := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          rw [Finset.mem_filter] at hinD
          have hnotall : ¬ ∀ r : Fin n, a (i + n - 1 - r.val) ≤ 2 := fun h => hinD ⟨hinIco, h⟩
          push_neg at hnotall
          obtain ⟨r, hr⟩ := hnotall
          rw [Finset.mem_biUnion]
          refine ⟨i + n - 1 - r.val, ?_, ?_⟩
          · simp only [BadEdges, Finset.mem_filter, Finset.mem_range]
            exact ⟨by have := r.isLt; omega, hr⟩
          · rw [Finset.mem_Icc]; have := r.isLt; omega
      have hbi : (BadEdges.biUnion (fun j => Finset.Icc (j + 1 - n) j)).card ≤ n * b := by
        calc _ ≤ BadEdges.sum (fun j => (Finset.Icc (j + 1 - n) j).card) := Finset.card_biUnion_le
          _ ≤ BadEdges.sum (fun _ => n) := Finset.sum_le_sum (fun j _ => by rw [Nat.card_Icc]; omega)
          _ = b * n := by rw [Finset.sum_const, smul_eq_mul]
          _ = n * b := Nat.mul_comm _ _
      calc U ≤ (Finset.Ico (K - n) K ∪ BadEdges.biUnion (fun j => Finset.Icc (j + 1 - n) j)).card :=
              Finset.card_le_card hsub
        _ ≤ (Finset.Ico (K - n) K).card + (BadEdges.biUnion (fun j => Finset.Icc (j + 1 - n) j)).card :=
              Finset.card_union_le _ _
        _ ≤ n + n * b := by rw [Nat.card_Ico]; omega
        _ = n * b + n := Nat.add_comm _ _
    have hED0 : ∑ i ∈ D, ∑ r : Fin n, (a (i - 1 - r.val) - 2) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      apply Finset.sum_eq_zero; intro r _
      have := (Finset.mem_filter.mp hi).2 r
      omega
    have hmast := master_ineq K n M x a hinj hodd hstep hM_le hM_lt D hD_sub 0
      (le_refl 0) (by norm_num)
    dsimp only at hmast
    rw [hED0, Nat.mul_zero, pow_zero, mul_one] at hmast
    have h84 : (7 / 5 : ℝ) * (1 + (7 / 5 : ℝ) / (1 - (7 / 5 : ℝ) * 0)) = 84 / 25 := by norm_num
    rw [h84] at hmast
    exact branch2_contra n K M b L U hn512 hL_pos (by omega) hKL hL_big hU_le hMK hK8_ge hM_pow4 hKb hmast
