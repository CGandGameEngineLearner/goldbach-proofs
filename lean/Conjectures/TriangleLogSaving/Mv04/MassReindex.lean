import Conjectures.TriangleLogSaving.Mv04.MassSum
open Filter Finset
open scoped Classical
noncomputable section
namespace MVFour
open MvPairEight Mv01Sum1

variable {n q m b : ℕ}

lemma mod_of_F_ne (hu : b ≤ U n) (hy : m ≤ Y n) (hnz : F b m ≠ 0) : m ∈ mods n := by
  have hn : (m.divisors.filter (fun k => k ≤ b ∧ m/k ≤ b)).Nonempty := by
    by_contra he
    exact hnz (by rw [F, not_nonempty_iff_eq_empty.mp he,sum_empty])
  obtain ⟨k,hk⟩ := hn
  obtain ⟨hd,h1,h2⟩ := mem_filter.mp hk
  have hk1 := Nat.pos_of_mem_divisors hd
  have hh := Nat.dvd_of_mem_divisors hd
  have he := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) hh) hk1
  have hs := smooth_pair hk1 he (h1.trans hu) (h2.trans hu)
  rw [Nat.mul_div_cancel' hh] at hs
  exact hs hy

lemma div_mod (hq : 0 < q) (f : ℕ → ℝ) (hs : ∀ m ∈ q.divisors, f m ≠ 0 → m ∈ mods n) :
    (∑ m ∈ q.divisors, f m) =
    ∑ m ∈ mods n, f m * (if m ∣ q then 1 else 0) := by
  have hsub : (mods n).filter (· ∣ q) ⊆ q.divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hq.ne'⟩
  have he : (∑ m ∈ (mods n).filter (· ∣ q), f m) = ∑ m ∈ q.divisors, f m := by
    apply sum_subset hsub
    exact fun m hm hn => by_contra fun h => hn
      (mem_filter.mpr ⟨hs m hm h,Nat.dvd_of_mem_divisors hm⟩)
  rw [← he,sum_filter]
  simp only [mul_ite,mul_one,mul_zero]

lemma div_low_mass (h : Large n) (hq : 0 < q) :
    (∑ m ∈ q.divisors, F (low n) m) =
    ∑ m ∈ mods n, F (low n) m * (if m ∣ q then 1 else 0) := by
  apply div_mod hq
  intro m _ he
  exact mod_of_F_ne h.hi ((le_of_not_gt (fun h' => he (F_zero h'))).trans (by
    rw [sq]
    exact (Nat.mul_le_mul_left _ h.hi).trans h.band)) he

lemma div_upper_mass (n : ℕ) (hq : 0 < q) :
    (∑ m ∈ q.divisors, F (U n) m) =
    (∑ m ∈ mods n, F (U n) m * (if m ∣ q then 1 else 0)) + tail n q := by
  have h1 := sum_filter_add_sum_filter_not q.divisors (· ≤ Y n) (F (U n))
  simp only [not_le] at h1
  rw [← h1,tail]
  congr 1
  · rw [sum_filter]
    have h2 := div_mod (n:=n) hq (fun m => if m ≤ Y n then F (U n) m else 0)
      (fun m _ hm => by
        split at hm
        · rename_i ht
          exact mod_of_F_ne le_rfl ht hm
        exact (hm rfl).elim)
    rw [h2]
    exact sum_congr rfl fun m hm => by
      rw [ite_eq_left (mem_Icc.mp (mem_filter.mp hm).1).2]
  · symm
    apply sum_subset
    · intro m hm
      obtain ⟨a,b,_⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨a,b⟩
    intro m hm hh
    obtain ⟨a,b⟩ := mem_filter.mp hm
    exact F_zero (lt_of_not_ge fun u => hh (mem_filter.mpr ⟨a,b,u⟩))

lemma div_middle_mass (h : Large n) (hq : 0 < q) (w : ℕ → ℝ) :
    (∑ m ∈ q.divisors.filter (· ≤ U n), mu m * w m) -
    (∑ m ∈ q.divisors.filter (· ≤ low n), mu m * w m) =
    ∑ m ∈ mods n, middle n m * w m * (if m ∣ q then 1 else 0) := by
  have h2 := div_mod (n:=n) hq (fun m => middle n m * w m)
    (fun m hm h' => by
      unfold middle at h'
      split at h'
      · rename_i ht
        exact mod_subset h le_rfl (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,ht.2⟩)
      simp at h')
  rw [← h2,sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  unfold middle
  have := h.hi
  split_ifs <;> first | omega | ring

lemma S_all (b q : ℕ) :
    S b q = (∑ m ∈ q.divisors.filter (· ≤ b), mu m * Real.log q) -
      (∑ m ∈ q.divisors.filter (· ≤ b), mu m * Real.log m) -
      (∑ m ∈ q.divisors, F b m) := by
  have hp := sum_filter_add_sum_filter_not q.divisors (· ≤ b) (F b)
  simp only [not_le] at hp
  have h2 : (∑ m ∈ q.divisors.filter (fun m => b < m ∧ m ≤ b^2), F b m) =
      ∑ m ∈ q.divisors.filter (b < ·), F b m := by
    apply sum_subset
    · intro m hm
      obtain ⟨a,c,_⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨a,c⟩
    intro m hm hh
    obtain ⟨a,c⟩ := mem_filter.mp hm
    exact F_zero (lt_of_not_ge fun u => hh (mem_filter.mpr ⟨a,c,u⟩))
  have h3 : (∑ m ∈ q.divisors.filter (· ≤ b), F b m) =
      -(∑ m ∈ q.divisors.filter (· ≤ b), mu m * Real.log m) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun m hm => F_low (Nat.pos_of_mem_divisors (mem_filter.mp hm).1)
      (mem_filter.mp hm).2
  rw [S_coeff,← hp,h2,h3,sum_mul]
  ring

end MVFour
