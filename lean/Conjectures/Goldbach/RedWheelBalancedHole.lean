import Mathlib



theorem Conjectures.Goldbach.RedWheelBalancedHole : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  exact ∀ q k b : ℕ, 0 < q → 2 ≤ k → let Q := 30*q
    ∃ n > b, k*Q ∣ n ∧ ∃ A ⊆ Finset.range n, (∀ x ∈ A, x.Coprime 30) ∧
      (∀ x ∈ A, ∀ y ∈ A, x+y ≠ n) ∧
      ∀ u ≤ n, ∀ r < Q, r.Coprime 30 →
        |((A.filter fun x => x < u ∧ x % Q = r).card:ℝ) - (u:ℝ)/(k*Q:ℝ)| ≤ 1) := by
  classical
  intro Ev q k b hq hk Q
  let D := k*Q
  have hQ : 0 < Q := by unfold Q; omega
  have hD : 2*Q ≤ D := Nat.mul_le_mul_right _ hk
  have hd : 0 < D := by omega
  let n := D * (b+1)
  let A := (Finset.range n).filter fun x => x.Coprime 30 ∧ x % D < Q
  refine ⟨n, by unfold n; nlinarith, dvd_mul_right D _, A, Finset.filter_subset _ _,
    fun x h => (Finset.mem_filter.mp h).2.1, ?_, ?_⟩
  · intro x hx y hy he
    obtain ⟨_,hc,hx'⟩ := Finset.mem_filter.mp hx
    have hy' := (Finset.mem_filter.mp hy).2.2
    have hz : x % D ≠ 0 := by
      intro hz
      have h30 : 30 ∣ x := dvd_trans (show 30 ∣ D by unfold D Q; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (Nat.dvd_of_mod_eq_zero hz)
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_right h30] at hc
      omega
    have h := Nat.add_mod x y D
    rw [he, show n % D = 0 from Nat.mul_mod_right _ _, Nat.mod_eq_of_lt (by omega : x % D + y % D < D)] at h
    omega
  intro u hu r hr hc
  let T := A.filter fun x => x < u ∧ x % Q = r
  have hg : r < D := by omega
  have mem (x) : x ∈ T ↔ x < u ∧ x % D = r := by
    simp only [T,A,Finset.mem_filter,Finset.mem_range]
    have e : x % D % Q = x % Q := Nat.mod_mul_left_mod _ _ _
    constructor
    · rintro ⟨⟨_,_,h⟩,hx,he⟩
      exact ⟨hx,by rwa [Nat.mod_eq_of_lt h,he] at e⟩
    rintro ⟨hx,he⟩
    rw [he,Nat.mod_eq_of_lt hr] at e
    refine ⟨⟨by omega,?_,by omega⟩,hx,e.symm⟩
    have hm : x % 30 = r % 30 := by rw [e, Nat.mod_mod_of_dvd _ (show 30 ∣ Q from dvd_mul_right _ _)]
    rwa [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,hm,← Nat.gcd_rec,← Nat.coprime_iff_gcd_eq_one,Nat.coprime_comm]
  have ub : T.card ≤ u / D + 1 := by
    rw [← Finset.card_range (u / D + 1)]
    apply Finset.card_le_card_of_injOn (fun x => x/D)
    · intro x hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem x |>.mp hx).1.le))
    intro x hx y hy eq
    have a := Nat.mod_add_div x D
    rw [(mem x).mp hx |>.2,show x/D = y/D from eq,← ((mem y).mp hy).2,Nat.mod_add_div] at a
    exact a.symm
  have lb : u / D ≤ T.card := by
    rw [← Finset.card_range (u/D)]
    apply Finset.card_le_card_of_injOn (fun j => r + D*j)
    · intro j hj
      have jl := Finset.mem_range.mp hj
      have m := Nat.mul_le_mul_left D jl
      have v := Nat.div_mul_le_self u D
      rw [mul_comm] at v
      rw [Nat.mul_succ] at m
      exact (mem (r + D*j)).mpr ⟨by omega,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hg]⟩
    intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel e)
  have up : T.card * D ≤ u + D := by
    have h := Nat.mul_le_mul_right D ub
    rw [Nat.succ_mul] at h
    have := Nat.div_mul_le_self u D
    omega
  have lo : u ≤ T.card * D + D := by
    have h := Nat.mul_le_mul_right D lb
    have m := Nat.mod_add_div u D
    rw [mul_comm] at m
    have := Nat.mod_lt u hd
    omega
  have p : (0:ℝ) < D := by exact_mod_cast hd
  have h : (T.card:ℝ)*D ≤ (u:ℝ)+D := by exact_mod_cast up
  have g : (u:ℝ) ≤ (T.card:ℝ)*D+D := by exact_mod_cast lo
  rw [← Nat.cast_mul]
  change |(T.card:ℝ) - (u:ℝ)/D| ≤ 1
  rw [abs_le]
  constructor <;> field_simp <;> linarith
