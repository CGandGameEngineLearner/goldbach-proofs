import Conjectures.TriangleLogSaving.Dc04.Grid

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DR

private theorem lowGeneric {T : ℕ} {x : ℝ} (hx : 0 < x)
    (ht : (1024:ℝ) ≤ T) (d k : ℕ) (hk : k < d) (hd : 10000 ≤ d)
    (hy : (T:ℝ)^(d*4) ≤ x^4) :
    2 ≤ x ∧ (T:ℝ)^10000 ≤ x ∧ ((T^k:ℕ):ℝ) < x := by
  have h1 : (1:ℝ) < T := by linarith
  rw [pow_mul] at hy
  have hl : (T:ℝ)^d ≤ x := le_of_not_gt fun h =>
    (not_lt_of_ge hy) (pow_lt_pow_left₀ h hx.le (by decide))
  refine ⟨?_, (pow_le_pow_right₀ h1.le hd).trans hl, ?_⟩
  · exact (show (2:ℝ) ≤ T by linarith).trans
      ((le_self_pow₀ h1.le (show d ≠ 0 by omega)).trans hl)
  · rw [Nat.cast_pow]
    exact (pow_lt_pow_right₀ h1 hk).trans_le hl

private theorem frameLow {T Y : ℕ} (hw : World T Y) {x : ℝ} (hx : 0 < x)
    (hy : (Y:ℝ) ≤ x^4) :
    2 ≤ x ∧ (T:ℝ)^10000 ≤ x ∧ ((T^400:ℕ):ℝ) < x := by
  have ht : (1024:ℝ) ≤ T := by exact_mod_cast hw.big
  exact lowGeneric hx ht 12500 400 (by decide) (by decide) (hw.size.trans hy)

private theorem frameScale {T Y : ℕ} (hw : World T Y) {X : ℕ}
    (h : (T:ℝ)^10000 ≤ X) (hl : X ≤ 128*Y) : Scale T X := by
  have ht : (0:ℝ) < T := by exact_mod_cast (show 0 < T by have := hw.big; omega)
  exact ⟨hw.big, h, (Real.log_le_log (lt_of_lt_of_le (by positivity) h)
    (show (X:ℝ) ≤ 128*Y by exact_mod_cast hl)).trans hw.logs⟩

private theorem frameDy {T Y : ℕ} (hw : World T Y) {V : ℝ}
    (hv : 2 ≤ V) (hy : V ≤ Y) :
    ∃ d : ℕ, d ≤ 2*T ∧ ((2^d:ℕ):ℝ) ≤ V ∧ V ≤ 2*((2^d:ℕ):ℝ) := by
  let d := Nat.log 2 ⌊V⌋₊
  have hf : 1 ≤ ⌊V⌋₊ := Nat.le_floor (by norm_num; linarith)
  have lo : ((2^d:ℕ):ℝ) ≤ V := (Nat.cast_le.mpr
    (Nat.pow_log_le_self 2 (by omega : ⌊V⌋₊ ≠ 0))).trans (Nat.floor_le (by linarith))
  refine ⟨d, ?_, lo, ?_⟩
  · have hlog := (Real.log_le_log (by positivity : (0:ℝ) < ((2^d:ℕ):ℝ))
      (show ((2^d:ℕ):ℝ) ≤ 128*Y by linarith)).trans hw.logs
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    have hl : (d:ℝ) ≤ 2*T := by nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) d]
    exact_mod_cast hl
  · have h : ⌊V⌋₊ + 1 ≤ 2^d*2 := by
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊V⌋₊
      rw [pow_succ] at hlt
      exact Nat.succ_le_of_lt hlt
    rw [mul_comm]
    exact (Nat.lt_floor_add_one V).le.trans (by exact_mod_cast h)

private theorem framePB {Y d : ℕ} (hd : 2^d ≤ Y) :
    2*(Y:ℝ) < (PB Y d:ℝ) * ((2^d:ℕ):ℝ) ∧
    8*Y ≤ PB Y d * BB d ∧ PB Y d * BB d ≤ 12*Y := by
  have lo : 2*Y < PB Y d * 2^d := by
    rw [mul_comm (PB _ _)]
    exact Nat.lt_mul_div_succ _ (by positivity)
  have hi : PB Y d * 2^d ≤ 3*Y := by
    unfold PB
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self (2*Y) (2^d)
    omega
  have eq : PB Y d * BB d = 4*(PB Y d * 2^d) := by unfold BB; ring
  exact ⟨by exact_mod_cast lo, by omega, by omega⟩

theorem frame {T Y : ℕ} (hw : World T Y) (U V u v : ℝ)
    (hU : 0 < U) (hV : 0 < V) (hYU : (Y:ℝ) ≤ U^4) (hYV : (Y:ℝ) ≤ V^4)
    (hu : U ≤ u) (hu' : u ≤ 2*U) (hv : V ≤ v) (hv' : v ≤ 2*V)
    (h1 : (Y:ℝ)/8 ≤ U*V) (h2 : u*v ≤ 2*(Y:ℝ)/3) :
    ∃ d : ℕ, d ≤ 2*T ∧ Okay T (128*Y) (PB Y d) (BB d) ∧
      (PB Y d:ℝ)*BB d ≤ 128*(U*V) ∧
      v ≤ (Y:ℝ) ∧ ⌈v⌉₊ ≤ BB d ∧ rect Y U u ⊆ range (PB Y d) ∧
      ∀ p ∈ rect Y U u, p.Prime ∧ T^400 < p ∧ p*⌈v⌉₊ ≤ Y := by
  obtain ⟨hU2,hUt,hUk⟩ := frameLow hw hU hYU
  obtain ⟨hV2,hVt,_⟩ := frameLow hw hV hYV
  have hv0 := hV.trans_le hv
  have hu0 := hU.trans_le hu
  have hvy : v ≤ Y := by nlinarith [mul_le_mul_of_nonneg_right (hU2.trans hu) hv0.le]
  obtain ⟨d, hd, dlo, dhi⟩ := frameDy hw hV2 (hv.trans hvy)
  have dy : 2^d ≤ Y := Nat.cast_le (α := ℝ) |>.mp (dlo.trans (hv.trans hvy))
  obtain ⟨hP,hlo,hhi⟩ := framePB dy
  have hub : u < PB Y d := by
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (2^d) : (0:ℝ) ≤ _)
    have huv := (mul_le_mul_of_nonneg_right hu hv0.le).trans h2
    exact (mul_le_mul hu' (dlo.trans hv) (Nat.cast_nonneg _) (by positivity)).trans_lt
      (by linarith)
  have hvb : v ≤ BB d := by
    rw [BB, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hb : 0 < BB d := by unfold BB; positivity
  have hp : 0 < PB Y d := Nat.succ_pos _
  have hpx := (Nat.le_mul_of_pos_right (PB Y d) hb).trans hhi
  have hbx := (Nat.le_mul_of_pos_left (BB d) hp).trans hhi
  refine ⟨d,hd,⟨?_,frameScale hw (hUt.trans (hu.trans hub.le)) (by omega),
    frameScale hw (hVt.trans (hv.trans hvb)) (by omega), by omega, by omega⟩,
    ?_,hvy,Nat.ceil_le.mpr hvb,?_,?_⟩
  · apply frameScale hw _ le_rfl
    have ht : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by have := hw.big; omega)
    exact ((pow_le_pow_right₀ ht (by decide : 10000 ≤ 50000)).trans hw.size).trans
      (Nat.cast_le.mpr (by omega))
  · have h : (PB Y d:ℝ)*BB d ≤ 12*Y := by exact_mod_cast hhi
    linarith
  · intro p h
    exact mem_range.mpr (Nat.cast_lt (α := ℝ) |>.mp
      ((mem_filter.mp h).2.2.2.trans hub))
  intro p h
  obtain ⟨hp', hlo', hhi'⟩ := (mem_filter.mp h).2
  refine ⟨hp', Nat.cast_lt (α := ℝ) |>.mp (hUk.trans_le hlo'), ?_⟩
  have hceil : (⌈v⌉₊:ℝ) ≤ 3/2*v := by linarith [Nat.ceil_lt_add_one hv0.le]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  exact (mul_le_mul hhi'.le hceil (Nat.cast_nonneg _) hu0.le).trans (by linarith)

end DR
