import Mathlib

noncomputable section
namespace Gap963

def reserve (h : ℕ) : ℝ := 1 / (2 : ℝ)^(Nat.log 2 h / 24 + 5)

def Budget (h : ℕ) : ℝ := (2 : ℝ)^223 * (1 - reserve h)

def Room (h P : ℕ) : Prop := 4096 ≤ h → P * h^96 ≤ 2^h

theorem room_small {h : ℕ} : Room h (h+1) := by
  intro hh
  let p := Nat.log 2 h
  have hp : 12 ≤ p := Nat.le_log_of_pow_le (by decide) (by exact hh)
  have hlo : 2^p ≤ h := Nat.pow_log_le_self _ (by omega)
  have hhi : h + 1 ≤ 2^(p+1) := Nat.lt_pow_succ_log_self (by decide) h
  -- Save eight binary places and use the remaining power to dominate the logarithm.
  have he : (p+1)*97 ≤ h := by
    have ht : p - 8 < 2^(p - 8) := Nat.lt_two_pow_self
    calc
      _ ≤ 2^(p - 8) * 2^8 := by omega
      _ = 2^p := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ h := hlo
  calc
    (h+1)*h^96 ≤ 2^(p+1) * (2^(p+1))^96 :=
      Nat.mul_le_mul hhi (Nat.pow_le_pow_left ((Nat.le_succ h).trans hhi) _)
    _ = 2^((p+1)*97) := by rw [pow_mul, pow_succ' _ 96]
    _ ≤ 2^h := Nat.pow_le_pow_right (by decide) he

theorem reserve_bounds (h : ℕ) : 0 < reserve h ∧ reserve h ≤ 1/32 := by
  unfold reserve
  refine ⟨by positivity, ?_⟩
  have he : (2 : ℝ)^5 ≤ 2^(Nat.log 2 h / 24 + 5) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at he
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) he

private theorem room_budget_one (h : ℕ) : 1 ≤ Budget h := by
  have hr : (1 : ℝ) / 2 ≤ 1 - reserve h := by linarith [(reserve_bounds h).2]
  have ht : (2 : ℝ) ≤ 2^223 := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 1 ≤ 223 by decide)
  calc
    (1 : ℝ) = 2 * (1/2) := by norm_num
    _ ≤ Budget h := mul_le_mul ht hr (by norm_num) (by positivity)

/-- Half the tail reserve pays the relative excess, and half pays the original reserve. -/
private theorem room_reserves (h b : ℕ) (hb : 11 ≤ b) (hl : 12*b ≤ Nat.log 2 h) :
    4 / ((2^b : ℕ) : ℝ) + reserve h ≤ reserve (2^(3*b)) := by
  unfold reserve
  rw [Nat.log_pow (by decide)]
  push_cast
  let t := 3*b/24 + 5
  have he : t + 3 ≤ b := by omega
  have hf : t + 1 ≤ Nat.log 2 h / 24 + 5 := by omega
  calc
    _ ≤ 4 / (2 : ℝ)^(t+3) + 1 / (2 : ℝ)^(t+1) := by
      exact add_le_add
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ (by norm_num) he))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ (by norm_num) hf))
    _ = 1 / (2 : ℝ)^t := by
      rw [pow_add, pow_succ]
      field_simp
      ring

private theorem room_budget_mul {h j k N : ℕ} {x : ℝ} (hs : j+k = h) (hx : 0 ≤ x)
    (hr : x + reserve h ≤ reserve k) (hn : (N : ℝ) ≤ (1+x) * 2^j) :
    (N : ℝ) * (Budget k * 2^k) ≤ Budget h * 2^h := by
  have hb : 1 ≤ Budget k := room_budget_one k
  have ht : (1+x)*(1-reserve k) ≤ 1-reserve h := by
    linarith only [hr, mul_nonneg hx (reserve_bounds k).1.le]
  have hp : (1+x)*Budget k ≤ Budget h := by
    unfold Budget
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  calc
    _ ≤ ((1+x)*2^j) * (Budget k * 2^k) :=
      mul_le_mul_of_nonneg_right hn (mul_nonneg (by linarith only [hb]) (by positivity))
    _ = ((1+x)*Budget k) * (2^j * 2^k) := mul_mul_mul_comm _ _ _ _
    _ ≤ Budget h * (2^j * 2^k) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by rw [← pow_add, hs]

private theorem room_pow {h l : ℕ} (hh : h ≤ 2^l) (m : ℕ) :
    2 * h^m ≤ 2^(1+l*m) := by
  rw [pow_add, pow_one, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh m)

private theorem room_tail {h b : ℕ} (hb : 11 ≤ b) (hh : h ≤ 2^(12*(b+1))) :
    2*h^96 ≤ 2^(2^(3*b)) ∧ 2*(h^2)^9 ≤ (2^(3*b))^96 := by
  constructor
  · refine (room_pow hh 96).trans (Nat.pow_le_pow_right (by decide) ?_)
    calc
      1 + 12*(b+1)*96 ≤ (b+1)*2^11 := by omega
      _ ≤ 2^b * 2^11 := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ = 2^(b+11) := by rw [pow_add]
      _ ≤ 2^(3*b) := Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← pow_mul, ← pow_mul]
    exact (room_pow hh _).trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem room_count {D u k j N : ℕ} (hd : 0 < D) (hu : 4 ≤ u)
    (hs : u*k = 2*D) (hn : D*N ≤ (D+2*k)*2^j) :
    N ≤ 2*2^j ∧ (N : ℝ) ≤ (1+4/(u : ℝ))*2^j := by
  have hu0 : 0 < u := by omega
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu0
  have hnu : u*N ≤ (u+4)*2^j := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      _ = u*(D*N) := by ac_rfl
      _ ≤ u*((D+2*k)*2^j) := Nat.mul_le_mul_left _ hn
      _ = D*((u+4)*2^j) := by
        have h2 : u*(2*k) = 4*D := by rw [mul_left_comm, hs]; ring
        rw [← mul_assoc, mul_add, h2]
        ring
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hu0
    calc
      _ ≤ (u*2)*2^j := hnu.trans (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by rw [mul_assoc]
  · apply le_of_mul_le_mul_left _ hu'
    calc
      _ ≤ ((u : ℝ)+4)*2^j := by exact_mod_cast hnu
      _ = _ := by field_simp

/-- An affordable split into a first block and a short tail. -/
theorem split_room (h : ℕ) (hh : 2^132 ≤ h) :
    ∃ j k D : ℕ, j + k = h ∧ 4096 ≤ k ∧ k < h ∧ 2 ≤ D ∧ D^3 ≤ j ∧
      (j : ℝ) / ((h : ℝ)^2) + reserve h ≤ reserve k ∧
      ∀ N : ℕ, D * N ≤ (D + 2*k)*2^j →
        Room h N ∧
        (N : ℝ) * (Budget k * 2^k) ≤ Budget h * 2^h ∧
        ∀ P : ℕ, Room k P →
          ((N * P * (h^2)^9 : ℕ) : ℝ) ≤ Budget h * 2^h := by
  let b := Nat.log 2 h / 12
  let u := 2^b
  let k := 2^(3*b)
  let D := 2^(4*b-1)
  let j := h-k
  have hlog : 132 ≤ Nat.log 2 h := Nat.le_log_of_pow_le (by decide) hh
  have hb : 11 ≤ b := by omega
  have hl : 12*b ≤ Nat.log 2 h := by omega
  have hu : 4 ≤ u := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ b)
  have hk : 4096 ≤ k :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ 3*b)
  have hd : 2 ≤ D :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 4*b-1)
  have hp : 0 < h := (Nat.pow_pos (by decide : 0 < 2)).trans_le hh
  have hub : h ≤ 2^(12*(b+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) h).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hlow : 2^(12*b) ≤ h :=
    (Nat.pow_le_pow_right (by decide) hl).trans (Nat.pow_log_le_self 2 hp.ne')
  have hku : u ≤ h :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ 12*b)).trans hlow
  have hkj : k + D^3 ≤ h := by
    have hkD : k ≤ D^3 := by
      unfold k D
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ 2 * D^3 := by omega
      _ ≤ 2^(12*b) := by
        unfold D
        rw [← pow_mul, ← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ h := hlow
  have hd3 : 0 < D^3 := by positivity
  have hjk : j + k = h := Nat.sub_add_cancel (by omega)
  -- This identity makes the relative excess in the bound on N equal to 4 / u.
  have hs : u*k = 2*D := by
    unfold u k D
    rw [← pow_add, ← pow_succ', show b+3*b = 4*b-1+1 by omega]
  have hr : 4 / (u : ℝ) + reserve h ≤ reserve k := room_reserves h b hb hl
  have hu' : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  refine ⟨j, k, D, hjk, hk, by omega, hd, by omega, ?_, ?_⟩
  · refine le_trans (add_le_add_left ?_ _) hr
    rw [div_le_div_iff₀ (by positivity) hu']
    have hm : (j : ℝ)*u ≤ (h : ℝ)*h := by
      exact_mod_cast Nat.mul_le_mul (Nat.sub_le h k) hku
    linarith only [hm, sq_nonneg (h : ℝ)]
  intro N hN
  obtain ⟨hn, hn'⟩ := room_count (by omega : 0 < D) hu hs hN
  obtain ⟨hfirst, htail⟩ := room_tail hb hub
  refine ⟨?_, room_budget_mul hjk (by positivity) hr hn', ?_⟩
  · intro _
    calc
      _ ≤ (2*2^j)*h^96 := Nat.mul_le_mul_right _ hn
      _ = 2^j*(2*h^96) := by ac_rfl
      _ ≤ 2^j*2^k := Nat.mul_le_mul_left _ hfirst
      _ = 2^h := by rw [← pow_add, hjk]
  · intro P hP
    have hmul : N*P*(h^2)^9 ≤ 2^h := by
      calc
        _ ≤ (2*2^j)*P*(h^2)^9 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
        _ = 2^j*(P*(2*(h^2)^9)) := by ac_rfl
        _ ≤ 2^j*(P*k^96) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htail)
        _ ≤ 2^j*2^k := Nat.mul_le_mul_left _ (hP hk)
        _ = 2^h := by rw [← pow_add, hjk]
    exact (show ((N*P*(h^2)^9 : ℕ) : ℝ) ≤ (2 : ℝ)^h by exact_mod_cast hmul).trans
      (le_mul_of_one_le_left (by positivity) (room_budget_one h))

end Gap963
end
