import Mathlib
import Conjectures.Collatz.BoostCapacity
import Conjectures.Collatz.ReturnBand
import Conjectures.Collatz.ReturnLayer

namespace BoostBudgetAux

theorem pair_le (q t δ : ℕ) (ht : t ≤ q) : (q + δ) * t ≤ q * (t + δ) := by
  calc (q + δ) * t = q * t + δ * t := by ring
    _ ≤ q * t + δ * q := by gcongr
    _ = q * (t + δ) := by ring

theorem choose_cmp (a b A B D : ℕ) (h : ∀ i < D, a * (B - i) ≤ b * (A - i)) :
    a ^ D * Nat.choose B D ≤ b ^ D * Nat.choose A D := by
  have hprod : a ^ D * ∏ i ∈ Finset.range D, (B - i) ≤
      b ^ D * ∏ i ∈ Finset.range D, (A - i) := by
    have e1 : a ^ D = ∏ _i ∈ Finset.range D, a := by rw [Finset.prod_const, Finset.card_range]
    have e2 : b ^ D = ∏ _i ∈ Finset.range D, b := by rw [Finset.prod_const, Finset.card_range]
    rw [e1, e2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i hi => h i (Finset.mem_range.1 hi))
  have hd1 := Nat.descFactorial_eq_factorial_mul_choose B D
  have hd2 := Nat.descFactorial_eq_factorial_mul_choose A D
  rw [Nat.descFactorial_eq_prod_range] at hd1 hd2
  rw [hd1, hd2] at hprod
  have hfac : 0 < D.factorial := Nat.factorial_pos D
  have h' : D.factorial * (a ^ D * Nat.choose B D) ≤ D.factorial * (b ^ D * Nat.choose A D) := by
    calc _ = a ^ D * (D.factorial * Nat.choose B D) := by ring
      _ ≤ b ^ D * (D.factorial * Nat.choose A D) := hprod
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h' hfac

theorem binom_cmp (n k D : ℕ) (hD : 0 < D) (hDk : D ≤ k) (hkn : k ≤ n) (h5 : 5 * D ≤ n + 3) :
    (2 * n + 2 - 3 * D) ^ D * Nat.choose (n + 3 * D - (k + 1)) D ≤
      (n + 2 * D - 1) ^ D * Nat.choose (2 * n + 2 - (k + 2 * D)) D := by
  apply choose_cmp
  intro i hi
  have h1 : 2 * n + 2 - 3 * D = (n + 2 * D - 1) + (n + 3 - 5 * D) := by omega
  have h2 : 2 * n + 2 - (k + 2 * D) - i = (n + 3 * D - (k + 1) - i) + (n + 3 - 5 * D) := by
    omega
  have h3 : n + 3 * D - (k + 1) - i ≤ n + 2 * D - 1 := by omega
  rw [h1, h2]
  exact pair_le _ _ _ h3

theorem binom_cmp2 (n k D : ℕ) (hD : 8 * D ≤ k + 4) (hkn : k ≤ n) :
    2 ^ D * Nat.choose (n + 3 * D - (k + 1)) D ≤
      1 ^ D * Nat.choose (2 * n + 2 - (k + 2 * D)) D := by
  apply choose_cmp
  intro i hi
  omega

end BoostBudgetAux

theorem Conjectures.Collatz.BoostBudget : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => Tn a y = y)).card); let Y : ℕ → ℕ → Bool := fun r y => P r (Tn 2 y) && !(P r (T y)); let S : ℕ → ℕ → Finset ℕ := fun n r => (I n).filter (fun x => Y r (Tn n x) = true); let A : ℕ → ℕ → ℕ := fun n r => (S n r).card; ∀ n r D : ℕ, 0 < D → 5 * D ≤ n + 3 → let V := (2 * n + 2 - 3 * D) ^ D; let W := (n + 2 * D - 1) ^ D; let L := ∑ h ∈ Finset.range D, (V - W * 2 ^ ((h + 4) / 8)) * Nat.choose n h; V * A n r ≤ W * A (2 * n) r + L)) := by
  intro T Tn I P Y S A n r D hD hD5 V W L
  let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun i => Tn i x % 2 = 1)).card
  let N : ℕ → ℕ → ℕ := fun n y => ((I n).filter (fun x => Tn n x = y)).card
  have hband : ∀ x ∈ I n, (K n x = 0 ∧ Tn n x = 1) ∨
      (0 < K n x ∧ 3 ^ (K n x) < Tn n x ∧ Tn n x < 2 * 3 ^ (K n x) ∧ Tn n x % 3 ≠ 0) :=
    fun x hx => Conjectures.Collatz.ReturnBand n x hx
  have hlayer : ∀ h, ((I n).filter (fun x => K n x = h)).card = Nat.choose n h :=
    fun h => Conjectures.Collatz.ReturnLayer n h
  have hcapG : ∀ D' k y, 0 < D' → D' ≤ k → k ≤ n → n + 5 * D' ≤ 2 * n + 3 → 3 ^ k < y →
      y < 2 * 3 ^ k → y % 3 ≠ 0 →
      Nat.choose (2 * n + 2 - (k + 2 * D')) D' * N n y ≤
        Nat.choose (n + 3 * D' - (k + 1)) D' * N (2 * n) y :=
    fun D' k y h0 h1 h2 h6 h3 h4 h5 =>
      Conjectures.Collatz.BoostCapacity n (2 * n) k D' y h0 h1 h2 h6 h3 h4 h5
  have hTn_add : ∀ a b z, Tn (a + b) z = Tn b (Tn a z) := by
    intro a b z
    induction b with
    | zero => rfl
    | succ b ih =>
      show T (Tn (a + b) z) = T (Tn b (Tn a z))
      rw [ih]
  have hT2 : ∀ x, T (2 * x) = x := by
    intro x
    show (if 2 * x % 2 = 0 then 2 * x / 2 else (3 * (2 * x) + 1) / 2) = x
    rw [if_pos (by omega)]
    omega
  have hTn_pow : ∀ m x, Tn m (2 ^ m * x) = x := by
    intro m
    induction m with
    | zero => intro x; show 2 ^ 0 * x = x; simp
    | succ m ih =>
      intro x
      show T (Tn m (2 ^ (m + 1) * x)) = x
      rw [show 2 ^ (m + 1) * x = 2 ^ m * (2 * x) by ring, ih, hT2]
  have hdouble : ∀ y, N n y ≤ N (2 * n) y := by
    intro y
    apply Finset.card_le_card_of_injOn (fun x => 2 ^ n * x)
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      obtain ⟨hxI, hxy⟩ := hx
      have hxI' : 2 ^ n ≤ x ∧ x < 2 ^ (n + 1) := Finset.mem_Ico.1 hxI
      refine ⟨Finset.mem_Ico.2 ⟨?_, ?_⟩, ?_⟩
      · rw [two_mul, pow_add]
        exact Nat.mul_le_mul_left _ hxI'.1
      · rw [show 2 * n + 1 = n + (n + 1) by ring, pow_add]
        exact Nat.mul_lt_mul_of_pos_left hxI'.2 (by positivity)
      · rw [two_mul, hTn_add, hTn_pow]
        exact hxy
    · intro x1 _ x2 _ h
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h
  have hKle : ∀ x, K n x ≤ n := fun x =>
    (Finset.card_filter_le (Finset.range n) (fun i => Tn i x % 2 = 1)).trans
      (Finset.card_range n).le
  have hKuniq : ∀ x1 ∈ I n, ∀ x2 ∈ I n, Tn n x1 = Tn n x2 → K n x1 = K n x2 := by
    have aux : ∀ x1 ∈ I n, ∀ x2 ∈ I n, Tn n x1 = Tn n x2 → K n x1 < K n x2 → False := by
      intro x1 hx1 x2 hx2 hy hlt
      rcases hband x2 hx2 with ⟨hk, _⟩ | ⟨hk2, hlo2, hhi2, _⟩
      · omega
      · rcases hband x1 hx1 with ⟨hk1, hy1⟩ | ⟨hk1, hlo1, hhi1, _⟩
        · have : 1 ≤ 3 ^ (K n x2) := Nat.one_le_pow _ _ (by norm_num)
          omega
        · have hp : 3 ^ (K n x1 + 1) ≤ 3 ^ (K n x2) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_succ] at hp
          omega
    intro x1 hx1 x2 hx2 hy
    rcases Nat.lt_trichotomy (K n x1) (K n x2) with h | h | h
    · exact (aux x1 hx1 x2 hx2 hy h).elim
    · exact h
    · exact (aux x2 hx2 x1 hx1 hy.symm h).elim
  have hdil_pt : ∀ x0 ∈ I n, 2 ^ ((K n x0 + 4) / 8) * N n (Tn n x0) ≤ N (2 * n) (Tn n x0) := by
    intro x0 hx0
    by_cases hd : (K n x0 + 4) / 8 = 0
    · rw [hd, pow_zero, one_mul]
      exact hdouble _
    · have hk4 : 4 ≤ K n x0 := by omega
      rcases hband x0 hx0 with ⟨hk0, _⟩ | ⟨_, hlo, hhi', h3⟩
      · omega
      · have hkn := hKle x0
        have hc := hcapG ((K n x0 + 4) / 8) (K n x0) (Tn n x0) (by omega) (by omega) hkn
          (by omega) hlo hhi' h3
        have hb := BoostBudgetAux.binom_cmp2 n (K n x0) ((K n x0 + 4) / 8) (by omega) hkn
        rw [one_pow, one_mul] at hb
        have hpos : 0 < Nat.choose (n + 3 * ((K n x0 + 4) / 8) - (K n x0 + 1))
            ((K n x0 + 4) / 8) := Nat.choose_pos (by omega)
        apply Nat.le_of_mul_le_mul_right _ hpos
        calc 2 ^ ((K n x0 + 4) / 8) * N n (Tn n x0) *
              Nat.choose (n + 3 * ((K n x0 + 4) / 8) - (K n x0 + 1)) ((K n x0 + 4) / 8)
            = (2 ^ ((K n x0 + 4) / 8) *
                Nat.choose (n + 3 * ((K n x0 + 4) / 8) - (K n x0 + 1)) ((K n x0 + 4) / 8)) *
                N n (Tn n x0) := by ring
          _ ≤ Nat.choose (2 * n + 2 - (K n x0 + 2 * ((K n x0 + 4) / 8))) ((K n x0 + 4) / 8) *
                N n (Tn n x0) := Nat.mul_le_mul_right _ hb
          _ ≤ Nat.choose (n + 3 * ((K n x0 + 4) / 8) - (K n x0 + 1)) ((K n x0 + 4) / 8) *
                N (2 * n) (Tn n x0) := hc
          _ = N (2 * n) (Tn n x0) *
                Nat.choose (n + 3 * ((K n x0 + 4) / 8) - (K n x0 + 1)) ((K n x0 + 4) / 8) := by
              ring
  have memS : ∀ m x, x ∈ S m r ↔ x ∈ I m ∧ Y r (Tn m x) = true := fun m x => Finset.mem_filter
  set Slo := (S n r).filter (fun x => K n x < D) with hSlo
  set Shi := (S n r).filter (fun x => ¬ K n x < D) with hShi
  set Elo := Slo.image (Tn n) with hElo
  set Ehi := Shi.image (Tn n) with hEhi
  set Zlo := (I (2 * n)).filter (fun z => Tn (2 * n) z ∈ Elo) with hZlo
  set Zhi := (I (2 * n)).filter (fun z => Tn (2 * n) z ∈ Ehi) with hZhi
  have hA : A n r = Slo.card + Shi.card :=
    (Finset.card_filter_add_card_filter_not (s := S n r) (fun x => K n x < D)).symm
  have hSlo_mem : ∀ x ∈ Slo, x ∈ I n ∧ Y r (Tn n x) = true ∧ K n x < D := by
    intro x hx
    rw [hSlo, Finset.mem_filter] at hx
    have h := (memS n x).1 hx.1
    exact ⟨h.1, h.2, hx.2⟩
  have hShi_mem : ∀ x ∈ Shi, x ∈ I n ∧ Y r (Tn n x) = true ∧ D ≤ K n x := by
    intro x hx
    rw [hShi, Finset.mem_filter] at hx
    have h := (memS n x).1 hx.1
    exact ⟨h.1, h.2, by omega⟩
  have hZ_sub : Zlo ∪ Zhi ⊆ S (2 * n) r := by
    intro z hz
    rw [Finset.mem_union] at hz
    apply (memS (2 * n) z).2
    rcases hz with hz | hz
    · rw [hZlo, Finset.mem_filter] at hz
      obtain ⟨hzI, hzE⟩ := hz
      rw [hElo, Finset.mem_image] at hzE
      obtain ⟨x, hx, hxz⟩ := hzE
      refine ⟨hzI, ?_⟩
      rw [← hxz]
      exact (hSlo_mem x hx).2.1
    · rw [hZhi, Finset.mem_filter] at hz
      obtain ⟨hzI, hzE⟩ := hz
      rw [hEhi, Finset.mem_image] at hzE
      obtain ⟨x, hx, hxz⟩ := hzE
      refine ⟨hzI, ?_⟩
      rw [← hxz]
      exact (hShi_mem x hx).2.1
  have hZ_disj : Disjoint Zlo Zhi := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [hZlo, Finset.mem_filter, hElo, Finset.mem_image] at hz1
    rw [hZhi, Finset.mem_filter, hEhi, Finset.mem_image] at hz2
    obtain ⟨_, x1, hx1, h1⟩ := hz1
    obtain ⟨_, x2, hx2, h2⟩ := hz2
    have m1 := hSlo_mem x1 hx1
    have m2 := hShi_mem x2 hx2
    have hk := hKuniq x1 m1.1 x2 m2.1 (h1.trans h2.symm)
    omega
  have hZcard : Zlo.card + Zhi.card ≤ A (2 * n) r := by
    rw [← Finset.card_union_of_disjoint hZ_disj]
    exact Finset.card_le_card hZ_sub
  have hhi : V * Shi.card ≤ W * Zhi.card := by
    have hmaps1 : (Shi : Set ℕ).MapsTo (Tn n) Ehi := fun x hx => Finset.mem_image_of_mem _ hx
    have hmaps2 : (Zhi : Set ℕ).MapsTo (Tn (2 * n)) Ehi := fun z hz => by
      rw [Finset.mem_coe, hZhi, Finset.mem_filter] at hz
      exact hz.2
    rw [Finset.card_eq_sum_card_fiberwise hmaps1, Finset.card_eq_sum_card_fiberwise hmaps2,
      Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    have e2 : Zhi.filter (fun a => Tn (2 * n) a = y) =
        (I (2 * n)).filter (fun a => Tn (2 * n) a = y) := by
      ext z
      rw [hZhi, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hz, _⟩, h⟩
        exact ⟨hz, h⟩
      · rintro ⟨hz, h⟩
        exact ⟨⟨hz, h ▸ hy⟩, h⟩
    have e1 : (Shi.filter (fun a => Tn n a = y)).card ≤ N n y := by
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨(hShi_mem x hx.1).1, hx.2⟩
    rw [e2]
    rw [hEhi, Finset.mem_image] at hy
    obtain ⟨x0, hx0, rfl⟩ := hy
    have m0 := hShi_mem x0 hx0
    rcases hband x0 m0.1 with ⟨hk, _⟩ | ⟨hk, hlo, hhi', h3⟩
    · omega
    · have hc := hcapG D (K n x0) (Tn n x0) hD m0.2.2 (hKle x0) (by omega) hlo hhi' h3
      have hb := BoostBudgetAux.binom_cmp n (K n x0) D hD m0.2.2 (hKle x0) hD5
      have hpos : 0 < Nat.choose (n + 3 * D - (K n x0 + 1)) D :=
        Nat.choose_pos (by have := hKle x0; omega)
      have key : V * N n (Tn n x0) ≤ W * N (2 * n) (Tn n x0) := by
        apply Nat.le_of_mul_le_mul_right _ hpos
        calc V * N n (Tn n x0) * Nat.choose (n + 3 * D - (K n x0 + 1)) D
            = (V * Nat.choose (n + 3 * D - (K n x0 + 1)) D) * N n (Tn n x0) := by ring
          _ ≤ (W * Nat.choose (2 * n + 2 - (K n x0 + 2 * D)) D) * N n (Tn n x0) :=
              Nat.mul_le_mul_right _ hb
          _ = W * (Nat.choose (2 * n + 2 - (K n x0 + 2 * D)) D * N n (Tn n x0)) := by ring
          _ ≤ W * (Nat.choose (n + 3 * D - (K n x0 + 1)) D * N (2 * n) (Tn n x0)) :=
              Nat.mul_le_mul_left _ hc
          _ = W * N (2 * n) (Tn n x0) * Nat.choose (n + 3 * D - (K n x0 + 1)) D := by ring
      exact (Nat.mul_le_mul_left V e1).trans key
  have hlo : V * Slo.card ≤ W * Zlo.card + L := by
    have h1 : V * Slo.card ≤ W * (∑ x ∈ Slo, 2 ^ ((K n x + 4) / 8)) +
        ∑ x ∈ Slo, (V - W * 2 ^ ((K n x + 4) / 8)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [mul_one]
      exact le_add_tsub
    have h2 : ∑ x ∈ Slo, 2 ^ ((K n x + 4) / 8) ≤ Zlo.card := by
      have hmapsS : ∀ x ∈ Slo, Tn n x ∈ Elo := fun x hx => Finset.mem_image_of_mem _ hx
      have hmapsZ : (Zlo : Set ℕ).MapsTo (Tn (2 * n)) Elo := fun z hz => by
        rw [Finset.mem_coe, hZlo, Finset.mem_filter] at hz
        exact hz.2
      rw [Finset.card_eq_sum_card_fiberwise hmapsZ, ← Finset.sum_fiberwise_of_maps_to hmapsS]
      apply Finset.sum_le_sum
      intro y hy
      have e2 : Zlo.filter (fun a => Tn (2 * n) a = y) =
          (I (2 * n)).filter (fun a => Tn (2 * n) a = y) := by
        ext z
        rw [hZlo, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hz, _⟩, h⟩
          exact ⟨hz, h⟩
        · rintro ⟨hz, h⟩
          exact ⟨⟨hz, h ▸ hy⟩, h⟩
      have e1 : (Slo.filter (fun a => Tn n a = y)).card ≤ N n y := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨(hSlo_mem x hx.1).1, hx.2⟩
      rw [e2]
      rw [hElo, Finset.mem_image] at hy
      obtain ⟨x0, hx0, rfl⟩ := hy
      have m0 := hSlo_mem x0 hx0
      have hconst : ∀ x ∈ Slo.filter (fun a => Tn n a = Tn n x0),
          2 ^ ((K n x + 4) / 8) = 2 ^ ((K n x0 + 4) / 8) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [hKuniq x (hSlo_mem x hx.1).1 x0 m0.1 hx.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      calc (Slo.filter (fun a => Tn n a = Tn n x0)).card * 2 ^ ((K n x0 + 4) / 8)
          ≤ N n (Tn n x0) * 2 ^ ((K n x0 + 4) / 8) := Nat.mul_le_mul_right _ e1
        _ = 2 ^ ((K n x0 + 4) / 8) * N n (Tn n x0) := by ring
        _ ≤ N (2 * n) (Tn n x0) := hdil_pt x0 m0.1
    have h3 : ∑ x ∈ Slo, (V - W * 2 ^ ((K n x + 4) / 8)) ≤ L := by
      have hmaps : ∀ x ∈ Slo, K n x ∈ Finset.range D :=
        fun x hx => Finset.mem_range.2 (hSlo_mem x hx).2.2
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      show _ ≤ ∑ h ∈ Finset.range D, (V - W * 2 ^ ((h + 4) / 8)) * Nat.choose n h
      apply Finset.sum_le_sum
      intro h _
      have hc : ∀ x ∈ Slo.filter (fun x => K n x = h),
          V - W * 2 ^ ((K n x + 4) / 8) = V - W * 2 ^ ((h + 4) / 8) := by
        intro x hx
        rw [(Finset.mem_filter.1 hx).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
      apply Nat.mul_le_mul_left
      rw [← hlayer h]
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨(hSlo_mem x hx.1).1, hx.2⟩
    calc V * Slo.card ≤ W * (∑ x ∈ Slo, 2 ^ ((K n x + 4) / 8)) +
          ∑ x ∈ Slo, (V - W * 2 ^ ((K n x + 4) / 8)) := h1
      _ ≤ W * Zlo.card + L := Nat.add_le_add (Nat.mul_le_mul_left W h2) h3
  calc V * A n r = V * Slo.card + V * Shi.card := by rw [hA, mul_add]
    _ ≤ (W * Zlo.card + L) + W * Zhi.card := Nat.add_le_add hlo hhi
    _ = W * (Zlo.card + Zhi.card) + L := by ring
    _ ≤ W * A (2 * n) r + L := Nat.add_le_add_right (Nat.mul_le_mul_left W hZcard) L
