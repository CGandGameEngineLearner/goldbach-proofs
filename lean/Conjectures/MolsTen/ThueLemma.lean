import Mathlib

theorem Conjectures.MolsTen.ThueLemma : ∀ (p a m : ℕ), Nat.Prime p → ¬ p ∣ a → p < (m + 1) ^ 2 → m < p → ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ |u| ≤ (m : ℤ) ∧ |v| ≤ (m : ℤ) ∧ (u : ZMod p) = (a : ZMod p) * (v : ZMod p) := by
  intro p a m hp ha hcard hm
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  have hppos : 0 < p := hp.pos
  set s : Finset (ℕ × ℕ) := (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)) with hs
  have hscard : s.card = (m + 1) ^ 2 := by
    rw [hs, Finset.card_product, Finset.card_range, sq]
  have hlt : (Finset.univ : Finset (ZMod p)).card < s.card := by
    rw [Finset.card_univ, ZMod.card p, hscard]
    exact hcard
  obtain ⟨x, hx, y, hy, hxy, hcoll⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (f := fun q : ℕ × ℕ => (q.1 : ZMod p) + (a : ZMod p) * (q.2 : ZMod p))
      (fun q _ => Finset.mem_univ _)
  rw [hs, Finset.mem_product] at hx hy
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  rw [Finset.mem_range] at hx1 hx2 hy1 hy2
  refine ⟨(x.1 : ℤ) - (y.1 : ℤ), (y.2 : ℤ) - (x.2 : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · intro hu
    have hx1y1 : x.1 = y.1 := by
      have h : (x.1 : ℤ) = (y.1 : ℤ) := by linarith [hu]
      exact_mod_cast h
    have heq : (a : ZMod p) * (x.2 : ZMod p) = (a : ZMod p) * (y.2 : ZMod p) := by
      have h1 : (x.1 : ZMod p) = (y.1 : ZMod p) := by rw [hx1y1]
      have h2 := hcoll
      rw [h1] at h2
      exact add_left_cancel h2
    have ha0 : (a : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact ha
    have hx2y2 : (x.2 : ZMod p) = (y.2 : ZMod p) := mul_left_cancel₀ ha0 heq
    have hdvd : (p : ℤ) ∣ (y.2 : ℤ) - (x.2 : ℤ) := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub (x.2 : ℤ) (y.2 : ℤ) p).mp
      exact_mod_cast hx2y2
    have hbound : |(y.2 : ℤ) - (x.2 : ℤ)| < (p : ℤ) := by
      have h1 : (x.2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hx2
      have h2 : (y.2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hy2
      have h3 : (m : ℤ) < (p : ℤ) := by exact_mod_cast hm
      rw [abs_sub_lt_iff]
      constructor <;> linarith [Int.natCast_nonneg x.2, Int.natCast_nonneg y.2]
    have hzero : (y.2 : ℤ) - (x.2 : ℤ) = 0 := by
      obtain ⟨k, hk⟩ := hdvd
      by_contra hne
      have hk0 : k ≠ 0 := by
        intro hk0
        apply hne
        rw [hk, hk0, mul_zero]
      have hge : (p : ℤ) ≤ |(y.2 : ℤ) - (x.2 : ℤ)| := by
        rw [hk, abs_mul, abs_of_nonneg (Int.natCast_nonneg p)]
        have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
        have h2 : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
        nlinarith [h1, h2, abs_nonneg (p : ℤ)]
      linarith
    have hx2y2' : x.2 = y.2 := by
      have h : (x.2 : ℤ) = (y.2 : ℤ) := by linarith [hzero]
      exact_mod_cast h
    exact hxy (Prod.ext hx1y1 hx2y2')
  · intro hv
    have hy2x2 : y.2 = x.2 := by
      have h : (y.2 : ℤ) = (x.2 : ℤ) := by linarith [hv]
      exact_mod_cast h
    have heq : (x.1 : ZMod p) = (y.1 : ZMod p) := by
      have h1 : (y.2 : ZMod p) = (x.2 : ZMod p) := by rw [hy2x2]
      have h2 := hcoll
      rw [← h1] at h2
      exact add_right_cancel h2
    have hdvd : (p : ℤ) ∣ (y.1 : ℤ) - (x.1 : ℤ) := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub (x.1 : ℤ) (y.1 : ℤ) p).mp
      exact_mod_cast heq
    have hbound : |(y.1 : ℤ) - (x.1 : ℤ)| < (p : ℤ) := by
      have h1 : (x.1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hx1
      have h2 : (y.1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hy1
      have h3 : (m : ℤ) < (p : ℤ) := by exact_mod_cast hm
      rw [abs_sub_lt_iff]
      constructor <;> linarith [Int.natCast_nonneg x.1, Int.natCast_nonneg y.1]
    have hzero : (y.1 : ℤ) - (x.1 : ℤ) = 0 := by
      obtain ⟨k, hk⟩ := hdvd
      by_contra hne
      have hk0 : k ≠ 0 := by
        intro hk0
        apply hne
        rw [hk, hk0, mul_zero]
      have hge : (p : ℤ) ≤ |(y.1 : ℤ) - (x.1 : ℤ)| := by
        rw [hk, abs_mul, abs_of_nonneg (Int.natCast_nonneg p)]
        have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
        have h2 : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
        nlinarith [h1, h2, abs_nonneg (p : ℤ)]
      linarith
    have hx1y1 : x.1 = y.1 := by
      have h : (x.1 : ℤ) = (y.1 : ℤ) := by linarith [hzero]
      exact_mod_cast h
    exact hxy (Prod.ext hx1y1 hy2x2.symm)
  · have h1 : (x.1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hx1
    have h2 : (y.1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hy1
    rw [abs_sub_le_iff]
    constructor <;> linarith [Int.natCast_nonneg x.1, Int.natCast_nonneg y.1]
  · have h1 : (x.2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hx2
    have h2 : (y.2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hy2
    rw [abs_sub_le_iff]
    constructor <;> linarith [Int.natCast_nonneg x.2, Int.natCast_nonneg y.2]
  · have h2 := hcoll
    simp only [Int.cast_sub, Int.cast_natCast]
    linear_combination h2
