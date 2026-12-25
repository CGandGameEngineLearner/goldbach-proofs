import Mathlib
import Conjectures.Collatz.BoostCapacity
import Conjectures.Collatz.ReturnBand
import Conjectures.Collatz.ReturnLayer
import Conjectures.Collatz.GapUniform
import Conjectures.Collatz.ReturnEndpoint
import Conjectures.Collatz.ReturnWord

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

namespace BoostWindowAux

theorem budget : (by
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

theorem legal (z : ℕ) (hz : z % 3 ≠ 0) :
    ∃ b, 1 ≤ b ∧ b ≤ 4 ∧ (2 ^ b * z) % 3 = 1 ∧ (2 ^ b * z) % 9 ≠ 1 := by
  have h9 : z % 9 = 1 ∨ z % 9 = 2 ∨ z % 9 = 4 ∨ z % 9 = 5 ∨ z % 9 = 7 ∨ z % 9 = 8 := by omega
  rcases h9 with h | h | h | h | h | h
  · exact ⟨2, by norm_num, by norm_num, by show 4 * z % 3 = 1; omega,
      by show 4 * z % 9 ≠ 1; omega⟩
  · exact ⟨1, by norm_num, by norm_num, by show 2 * z % 3 = 1; omega,
      by show 2 * z % 9 ≠ 1; omega⟩
  · exact ⟨2, by norm_num, by norm_num, by show 4 * z % 3 = 1; omega,
      by show 4 * z % 9 ≠ 1; omega⟩
  · exact ⟨3, by norm_num, by norm_num, by show 8 * z % 3 = 1; omega,
      by show 8 * z % 9 ≠ 1; omega⟩
  · exact ⟨4, by norm_num, by norm_num, by show 16 * z % 3 = 1; omega,
      by show 16 * z % 9 ≠ 1; omega⟩
  · exact ⟨1, by norm_num, by norm_num, by show 2 * z % 3 = 1; omega,
      by show 2 * z % 9 ≠ 1; omega⟩

theorem peel_lemma : ∀ j m z : ℕ, z % 3 ≠ 0 → 4 * j ≤ m → ∃ L : Finset ℕ, ∃ m' z' : ℕ,
    L ⊆ Finset.Ico m' m ∧ L.card = j ∧ m' ≤ m ∧ m ≤ m' + 4 * j ∧ z' % 3 ≠ 0 ∧
    2 ^ m * z = 3 ^ j * (2 ^ m' * z') + ∑ i ∈ L, 3 ^ (L.filter (fun t => i < t)).card * 2 ^ i := by
  intro j
  induction j with
  | zero =>
    intro m z hz _
    exact ⟨∅, m, z, by simp, by simp, le_refl _, by omega, hz, by simp⟩
  | succ j ih =>
    intro m z hz hm
    obtain ⟨b, hb1, hb4, hb3, hb9⟩ := legal z hz
    obtain ⟨w, hw⟩ : ∃ w, w = 2 ^ b * z := ⟨_, rfl⟩
    rw [← hw] at hb3 hb9
    have h3u : 3 * ((w - 1) / 3) + 1 = w := by omega
    have hu3 : ((w - 1) / 3) % 3 ≠ 0 := by omega
    obtain ⟨L0, m', z', hL0, hcard, hm'1, hm'2, hz', heq⟩ := ih (m - b) ((w - 1) / 3) hu3 (by omega)
    have hnot : m - b ∉ L0 := fun h => by
      have := Finset.mem_Ico.1 (hL0 h)
      omega
    refine ⟨insert (m - b) L0, m', z', ?_, ?_, ?_, ?_, hz', ?_⟩
    · intro i hi
      rw [Finset.mem_insert] at hi
      rw [Finset.mem_Ico]
      rcases hi with rfl | hi
      · omega
      · have := Finset.mem_Ico.1 (hL0 hi)
        omega
    · rw [Finset.card_insert_of_notMem hnot, hcard]
    · omega
    · omega
    · have hfil_top : (insert (m - b) L0).filter (fun t => m - b < t) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | ht) hlt
        · omega
        · have := Finset.mem_Ico.1 (hL0 ht)
          omega
      have hfil : ∀ i ∈ L0, ((insert (m - b) L0).filter (fun t => i < t)).card =
          (L0.filter (fun t => i < t)).card + 1 := by
        intro i hi
        have hi' := Finset.mem_Ico.1 (hL0 hi)
        rw [Finset.filter_insert, if_pos (by omega), Finset.card_insert_of_notMem]
        intro h
        exact hnot (Finset.mem_filter.1 h).1
      rw [Finset.sum_insert hnot, hfil_top, Finset.card_empty, pow_zero, one_mul]
      rw [Finset.sum_congr rfl (fun i hi => by rw [hfil i hi])]
      have hsum : ∑ i ∈ L0, 3 ^ ((L0.filter (fun t => i < t)).card + 1) * 2 ^ i =
          3 * ∑ i ∈ L0, 3 ^ (L0.filter (fun t => i < t)).card * 2 ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [hsum]
      have hm2 : 2 ^ m = 2 ^ (m - b) * 2 ^ b := by
        rw [← pow_add]
        congr 1
        omega
      calc 2 ^ m * z = 2 ^ (m - b) * (2 ^ b * z) := by rw [hm2]; ring
        _ = 2 ^ (m - b) * (3 * ((w - 1) / 3) + 1) := by rw [h3u, hw]
        _ = 3 * (2 ^ (m - b) * ((w - 1) / 3)) + 2 ^ (m - b) := by ring
        _ = 3 * (3 ^ j * (2 ^ m' * z') +
              ∑ i ∈ L0, 3 ^ (L0.filter (fun t => i < t)).card * 2 ^ i) + 2 ^ (m - b) := by
            rw [heq]
        _ = 3 ^ (j + 1) * (2 ^ m' * z') + (2 ^ (m - b) +
              3 * ∑ i ∈ L0, 3 ^ (L0.filter (fun t => i < t)).card * 2 ^ i) := by ring

theorem sigma_split (F L : Finset ℕ) (n' : ℕ) (hF : ∀ i ∈ F, i < n') (hL : ∀ i ∈ L, n' ≤ i) :
    (F ∪ L).sum (fun i => 3 ^ ((F ∪ L).filter (fun t => i < t)).card * 2 ^ i) =
      3 ^ L.card * F.sum (fun i => 3 ^ (F.filter (fun t => i < t)).card * 2 ^ i) +
      L.sum (fun i => 3 ^ (L.filter (fun t => i < t)).card * 2 ^ i) := by
  have hdisj : Disjoint F L := Finset.disjoint_left.2 (fun i hiF hiL => by
    have := hF i hiF
    have := hL i hiL
    omega)
  rw [Finset.sum_union hdisj, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have e : (F ∪ L).filter (fun t => i < t) = F.filter (fun t => i < t) ∪ L := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hlt⟩
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr h
      · rintro (⟨h, hlt⟩ | h)
        · exact ⟨Or.inl h, hlt⟩
        · refine ⟨Or.inr h, ?_⟩
          have := hF i hi
          have := hL t h
          omega
    have hd : Disjoint (F.filter (fun t => i < t)) L := Finset.disjoint_left.2 (fun t ht1 ht2 => by
      have := hF t (Finset.mem_filter.1 ht1).1
      have := hL t ht2
      omega)
    rw [e, Finset.card_union_of_disjoint hd, pow_add]
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    have e : (F ∪ L).filter (fun t => i < t) = L.filter (fun t => i < t) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hlt⟩
        · have := hF t h
          have := hL i hi
          omega
        · exact ⟨h, hlt⟩
      · rintro ⟨h, hlt⟩
        exact ⟨Or.inr h, hlt⟩
    rw [e]

end BoostWindowAux

theorem Conjectures.Collatz.BoostWindow : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => Tn a y = y)).card); let Y : ℕ → ℕ → Bool := fun r y => P r (Tn 2 y) && !(P r (T y)); let S : ℕ → ℕ → Finset ℕ := fun n r => (I n).filter (fun x => Y r (Tn n x) = true); let A : ℕ → ℕ → ℕ := fun n r => (S n r).card; ∀ n r D k p q : ℕ, 0 < D → D ≤ k → 5 * D ≤ n + 3 → 4 * (k - D) ≤ n → 0 < q → q * A (2 * n) r ≤ p * A n r → let V := (2 * n + 2 - 3 * D) ^ D; let W := (n + 2 * D - 1) ^ D; let L := ∑ h ∈ Finset.range D, (V - W * 2 ^ ((h + 4) / 8)) * Nat.choose n h; q * (2 * 3 ^ (D - 1)) * L < (q * V - p * W) * Nat.choose (n + D + 2 - 4 * k) D → ∀ y : ℕ, 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → Y r y = false)) := by
  intro T Tn I P Y S A n r D k p q hD hDk hD5 h4 hq hpq V W L hL y hy1 hy2 hy3
  cases hYv : Y r y with
  | false => rfl
  | true =>
  exfalso
  let Wd : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1)
  let N : ℕ → ℕ → ℕ := fun n y => ((I n).filter (fun x => Tn n x = y)).card
  have hbandG : ∀ m x, x ∈ I m → ((Wd m x).card = 0 ∧ Tn m x = 1) ∨
      (0 < (Wd m x).card ∧ 3 ^ (Wd m x).card < Tn m x ∧ Tn m x < 2 * 3 ^ (Wd m x).card ∧
        Tn m x % 3 ≠ 0) :=
    fun m x hx => Conjectures.Collatz.ReturnBand m x hx
  have hE : ∀ m j z (s : Finset ℕ), s ⊆ Finset.range m → s.card = j → 0 < j → 3 ^ j < z →
      z < 2 * 3 ^ j → ((∃ x, x ∈ I m ∧ Wd m x = s ∧ Tn m x = z) ↔
        Nat.ModEq (3 ^ j) (2 ^ m * z) (s.sum (fun i => 3 ^ (s.filter (fun t => i < t)).card * 2 ^ i))) :=
    fun m j z s h1 h2 h3 h5 h6 => Conjectures.Collatz.ReturnEndpoint m j z s h1 h2 h3 h5 h6
  have hWd : ∀ m (s : Finset ℕ), s ⊆ Finset.range m → ∃! x, x ∈ I m ∧ Wd m x = s :=
    fun m s h => Conjectures.Collatz.ReturnWord m s h
  have hGU : ∀ m j z, 0 < j → 3 ^ j < z → z < 2 * 3 ^ j → z % 3 ≠ 0 →
      Nat.choose (m + 2 - 3 * j) j ≤ 2 * 3 ^ (j - 1) * N m z ∧
        2 * 3 ^ (j - 1) * N m z ≤ Nat.choose (m + 2 * j - 1) j :=
    fun m j z h1 h2 h3 h5 => Conjectures.Collatz.GapUniform m j z h1 h2 h3 h5
  have hbud : V * A n r ≤ W * A (2 * n) r + L := BoostWindowAux.budget n r D hD hD5
  have hmain : (q * V - p * W) * A n r ≤ q * L := by
    have h1 : q * V * A n r ≤ p * W * A n r + q * L := by
      calc q * V * A n r = q * (V * A n r) := by ring
        _ ≤ q * (W * A (2 * n) r + L) := Nat.mul_le_mul_left q hbud
        _ = W * (q * A (2 * n) r) + q * L := by ring
        _ ≤ W * (p * A n r) + q * L := by gcongr
        _ = p * W * A n r + q * L := by ring
    rw [Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.2 (by rw [add_comm]; exact h1)
  have hAN : N n y ≤ A n r := by
    apply Finset.card_le_card
    intro x hx
    have hx' := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hx'.1, by rw [hx'.2]; exact hYv⟩
  have hwin : Nat.choose (n + D + 2 - 4 * k) D ≤ 2 * 3 ^ (D - 1) * N n y := by
    obtain ⟨Lp, n', z', hLsub, hLcard, hn'1, hn'2, hz', heq⟩ :=
      BoostWindowAux.peel_lemma (k - D) n y hy3 h4
    have hD0 : D ≠ 0 := by omega
    have he0 : z' % 3 ^ D ≠ 0 := by
      intro h
      apply hz'
      have h1 : 3 ^ D ∣ z' := Nat.dvd_of_mod_eq_zero h
      exact Nat.mod_eq_zero_of_dvd ((dvd_pow_self 3 hD0).trans h1)
    have hlt : z' % 3 ^ D < 3 ^ D := Nat.mod_lt z' (by positivity)
    have hy'1 : 3 ^ D < 3 ^ D + z' % 3 ^ D := by omega
    have hy'2 : 3 ^ D + z' % 3 ^ D < 2 * 3 ^ D := by omega
    have hy'3 : (3 ^ D + z' % 3 ^ D) % 3 ≠ 0 := by
      have hez : Nat.ModEq 3 (z' % 3 ^ D) z' :=
        (Nat.mod_modEq z' (3 ^ D)).of_dvd (dvd_pow_self 3 hD0)
      have hQ3 : 3 ^ D % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 hD0)
      unfold Nat.ModEq at hez
      rw [Nat.add_mod, hQ3, zero_add, Nat.mod_mod, hez]
      exact hz'
    have hyz : Nat.ModEq (3 ^ D) (3 ^ D + z' % 3 ^ D) z' := by
      show (3 ^ D + z' % 3 ^ D) % 3 ^ D = z' % 3 ^ D
      rw [Nat.add_mod_left, Nat.mod_mod]
    set y' := 3 ^ D + z' % 3 ^ D with hy'
    have hsubW : ∀ x', Wd n' x' ⊆ Finset.range n' := fun x' => Finset.filter_subset _ _
    have hsub : ∀ x', Wd n' x' ∪ Lp ⊆ Finset.range n := by
      intro x' i hi
      rw [Finset.mem_union] at hi
      rw [Finset.mem_range]
      rcases hi with hi | hi
      · have := Finset.mem_range.1 (hsubW x' hi)
        omega
      · exact (Finset.mem_Ico.1 (hLsub hi)).2
    let g : ℕ → ℕ := fun x' => Classical.choose (hWd n _ (hsub x')).exists
    have hg : ∀ x', g x' ∈ I n ∧ Wd n (g x') = Wd n' x' ∪ Lp :=
      fun x' => Classical.choose_spec (hWd n _ (hsub x')).exists
    have hcardD : ∀ x' ∈ I n', Tn n' x' = y' → (Wd n' x').card = D := by
      intro x' hx'I hx'y
      rcases hbandG n' x' hx'I with ⟨_, h1⟩ | ⟨_, hlo, hhi, _⟩
      · have : 1 ≤ 3 ^ D := Nat.one_le_pow _ _ (by norm_num)
        omega
      · rcases Nat.lt_trichotomy (Wd n' x').card D with hlt' | heq' | hgt'
        · have hp : 3 ^ ((Wd n' x').card + 1) ≤ 3 ^ D := Nat.pow_le_pow_right (by norm_num) hlt'
          rw [pow_succ] at hp
          omega
        · exact heq'
        · have hp : 3 ^ (D + 1) ≤ 3 ^ (Wd n' x').card := Nat.pow_le_pow_right (by norm_num) hgt'
          rw [pow_succ] at hp
          omega
    have hinj : N n' y' ≤ N n y := by
      apply Finset.card_le_card_of_injOn g
      · intro x' hx'
        rw [Finset.mem_coe, Finset.mem_filter] at hx'
        obtain ⟨hx'I, hx'y⟩ := hx'
        rw [Finset.mem_coe, Finset.mem_filter]
        have hc := hcardD x' hx'I hx'y
        have hdisj : Disjoint (Wd n' x') Lp := Finset.disjoint_left.2 (fun i hi1 hi2 => by
          have := Finset.mem_range.1 (hsubW x' hi1)
          have := (Finset.mem_Ico.1 (hLsub hi2)).1
          omega)
        have hcs : (Wd n' x' ∪ Lp).card = k := by
          rw [Finset.card_union_of_disjoint hdisj, hc, hLcard]
          omega
        have hE1 := (hE n' D y' (Wd n' x') (hsubW x') hc (by omega) hy'1 hy'2).1
          ⟨x', hx'I, rfl, hx'y⟩
        have h1 : Nat.ModEq (3 ^ D)
            ((Wd n' x').sum (fun i => 3 ^ ((Wd n' x').filter (fun t => i < t)).card * 2 ^ i))
            (2 ^ n' * z') := hE1.symm.trans (Nat.ModEq.mul_left _ hyz)
        have h2 := Nat.ModEq.mul_left' (3 ^ (k - D)) h1
        have hpow : 3 ^ (k - D) * 3 ^ D = 3 ^ k := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow] at h2
        have h3 := Nat.ModEq.add_right
          (∑ i ∈ Lp, 3 ^ (Lp.filter (fun t => i < t)).card * 2 ^ i) h2
        rw [← heq] at h3
        have hsplit := BoostWindowAux.sigma_split (Wd n' x') Lp n'
          (fun i hi => Finset.mem_range.1 (hsubW x' hi)) (fun i hi => (Finset.mem_Ico.1 (hLsub hi)).1)
        rw [hLcard] at hsplit
        have hmod : Nat.ModEq (3 ^ k) (2 ^ n * y)
            ((Wd n' x' ∪ Lp).sum (fun i => 3 ^ ((Wd n' x' ∪ Lp).filter (fun t => i < t)).card * 2 ^ i)) := by
          rw [hsplit]
          exact h3.symm
        obtain ⟨x0, hx0I, hx0W, hx0y⟩ := (hE n k y _ (hsub x') hcs (by omega) hy1 hy2).2 hmod
        have hx0g : x0 = g x' := (hWd n _ (hsub x')).unique ⟨hx0I, hx0W⟩ (hg x')
        refine ⟨(hg x').1, ?_⟩
        rw [← hx0g]
        exact hx0y
      · intro x1 hx1 x2 hx2 h12
        rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
        have hw : Wd n' x1 ∪ Lp = Wd n' x2 ∪ Lp := by
          rw [← (hg x1).2, ← (hg x2).2]
          exact congrArg (Wd n) h12
        have hw' : Wd n' x1 = Wd n' x2 := by
          ext i
          constructor
          · intro hi
            have : i ∈ Wd n' x2 ∪ Lp := hw ▸ Finset.mem_union_left _ hi
            rcases Finset.mem_union.1 this with h | h
            · exact h
            · exfalso
              have := Finset.mem_range.1 (hsubW x1 hi)
              have := (Finset.mem_Ico.1 (hLsub h)).1
              omega
          · intro hi
            have : i ∈ Wd n' x1 ∪ Lp := hw.symm ▸ Finset.mem_union_left _ hi
            rcases Finset.mem_union.1 this with h | h
            · exact h
            · exfalso
              have := Finset.mem_range.1 (hsubW x2 hi)
              have := (Finset.mem_Ico.1 (hLsub h)).1
              omega
        exact (hWd n' _ (hsubW x1)).unique ⟨hx1.1, rfl⟩ ⟨hx2.1, hw'.symm⟩
    have hgu := (hGU n' D y' (by omega) hy'1 hy'2 hy'3).1
    have hmono : Nat.choose (n + D + 2 - 4 * k) D ≤ Nat.choose (n' + 2 - 3 * D) D :=
      Nat.choose_le_choose D (by omega)
    calc Nat.choose (n + D + 2 - 4 * k) D ≤ Nat.choose (n' + 2 - 3 * D) D := hmono
      _ ≤ 2 * 3 ^ (D - 1) * N n' y' := hgu
      _ ≤ 2 * 3 ^ (D - 1) * N n y := Nat.mul_le_mul_left _ hinj
  have hfin : (q * V - p * W) * Nat.choose (n + D + 2 - 4 * k) D ≤ q * (2 * 3 ^ (D - 1)) * L := by
    calc (q * V - p * W) * Nat.choose (n + D + 2 - 4 * k) D
        ≤ (q * V - p * W) * (2 * 3 ^ (D - 1) * N n y) := Nat.mul_le_mul_left _ hwin
      _ ≤ (q * V - p * W) * (2 * 3 ^ (D - 1) * A n r) := by gcongr
      _ = 2 * 3 ^ (D - 1) * ((q * V - p * W) * A n r) := by ring
      _ ≤ 2 * 3 ^ (D - 1) * (q * L) := Nat.mul_le_mul_left _ hmain
      _ = q * (2 * 3 ^ (D - 1)) * L := by ring
  exact absurd hL (not_lt.2 hfin)
