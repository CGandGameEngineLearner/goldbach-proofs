import Conjectures.TriangleLogSaving.Gv06.Geom
import Conjectures.TriangleLogSaving.Gv06.Frame

-- The scale and threshold use our GV03.
open Finset Filter Real
noncomputable section
namespace PairG
open CellP

private theorem modulus (N : ℕ) (hl : tau N ^ 2 = Real.log N) (ht : 1000 ≤ tau N) :
    ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤ tau N ^ 12 ∧
      ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ Real.log (Real.log N) → q ∣ Q := by
  let k := ⌊Real.log (Real.log N)⌋₊
  have hk : (k:ℝ) ≤ Real.log (Real.log N) :=
    Nat.floor_le (Real.log_nonneg (by nlinarith))
  have hp := Nat.lcmUpto_pos k
  refine ⟨Nat.lcmUpto k, hp, ?_, ?_⟩
  · have ht' : 0 < tau N := by linarith
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    have hc : Real.log 4 + 4 ≤ 6 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [← Chebyshev.psi_eq_log_lcmUpto, Real.log_pow]
    rw [← hl, Real.log_pow] at hk
    push_cast at hk ⊢
    exact (Chebyshev.psi_le_const_mul_self (by positivity)).trans
      (by linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) k)])
  · intro q hq hq'
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hq, Nat.le_floor hq'⟩)

theorem setup : ∀ᶠ N : ℕ in atTop, ∃ b m Q, Frame N b m Q := by
  filter_upwards [PairG.geom, eventually_ge_atTop 4000000000,
    tauTop.eventually (eventually_ge_atTop 1000),
    tauTop.eventually ((Real.isLittleO_pow_exp_atTop (n := 20)).bound
      (by norm_num : (0:ℝ) < 1))] with N h hN ht he
  obtain ⟨b, m, _, hm, lo, hi, ml, mh, top⟩ := h
  have hb : 1000000 ≤ b := by omega
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl : tau N ^ 2 = Real.log N :=
    Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  have ht' : 1 ≤ tau N := by linarith
  have ht0 : 0 < tau N := by linarith
  have hs : tau N ^ 20 ≤ Real.exp (tau N) := by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (pow_pos ht0 20), one_mul] using he
  have hy : Real.exp (tau N) < (b:ℝ) := by
    have h4 : 4000 * Real.exp (tau N) < N := by
      rw [← Real.exp_log (by norm_num : (0:ℝ) < 4000), ← Real.exp_add,
        ← Real.lt_log_iff_exp_lt hp]
      nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4000)]
    linarith [show (N:ℝ) ≤ 4000*b by exact_mod_cast hi]
  obtain ⟨Q, hQ, hq, hall⟩ := modulus N hl ht
  refine ⟨b, m, Q, hb, hm, lo, hi, ml, mh, top, hQ, hq, ?_, hall, ?_, ht, ?_, ?_⟩
  · exact Nat.le_floor (hq.trans ((pow_le_pow_right₀ ht' (by decide : 12 ≤ 20)).trans hs))
  · exact (Nat.floor_lt (Real.exp_pos _).le).mpr hy
  · exact hs.trans (hy.le.trans (by exact_mod_cast (show b ≤ N by omega)))
  · intro w hw
    have hn : N ≤ w^2 := by nlinarith
    have hn' := Real.log_le_log hp (show (N:ℝ) ≤ (w:ℝ)^2 by exact_mod_cast hn)
    rw [Real.log_pow] at hn'
    norm_num at hn'
    exact hn'

theorem steps {N b m Q : ℕ} (h : Frame N b m Q) :
    ∃ D : Finset ℕ, (∀ d : ℕ, d ∈ D ↔ step b m d) ∧
      tau N ≤ 500*(D.card:ℝ) ∧ (D.card:ℝ) ≤ tau N := by
  have hmp := h.mp
  have hp : 0 < 2*m := by omega
  have hb := h.bn
  let l := (190*b-1)/(2*m)
  let u := (192*b-1)/(2*m)
  let D := (Ioc l u).image (fun i => 2*m*i)
  have hu : l ≤ u := Nat.div_le_div_right (by omega)
  have hcard : D.card = u-l := by
    unfold D
    rw [Finset.card_image_of_injective _
      (mul_right_injective₀ hp.ne'), Nat.card_Ioc]
  refine ⟨D, ?_, ?_⟩
  · intro d
    have hi (i : ℕ) : i ∈ Ioc l u ↔ 190*b ≤ 2*m*i ∧ 2*m*i < 192*b := by
      unfold l u
      rw [Finset.mem_Ioc, Nat.div_lt_iff_lt_mul hp, Nat.le_div_iff_mul_le hp,
        Nat.mul_comm i]
      omega
    constructor
    · intro hd
      obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hd
      exact ⟨((hi i).mp hi').1, ((hi i).mp hi').2, dvd_mul_right _ _⟩
    · rintro ⟨hl, hr, i, rfl⟩
      exact Finset.mem_image.mpr ⟨i, (hi i).mpr ⟨hl, hr⟩, rfl⟩
  have cut (x : ℕ) (hx : 0 < x) :
      2*m*((x-1)/(2*m)) < x ∧ x ≤ 2*m*((x-1)/(2*m)) + 2*m := by
    have ha := Nat.mul_div_le (x-1) (2*m)
    have ha' : x-1 < (x-1)/(2*m)*(2*m) + 2*m := Nat.lt_div_mul_add hp
    rw [Nat.mul_comm _ (2*m)] at ha'
    omega
  have hL : 2*m*l < 190*b ∧ 190*b ≤ 2*m*l + 2*m := cut _ (by omega)
  have hU : 2*m*u < 192*b ∧ 192*b ≤ 2*m*u + 2*m := cut _ (by omega)
  have hC : 2*m*u = 2*m*l + 2*m*D.card := by
    rw [← Nat.mul_add, hcard, Nat.add_sub_of_le hu]
  have hlow : (b:ℝ) ≤ m*D.card + m := by
    exact_mod_cast (show b ≤ m*D.card + m by
      rw [Nat.mul_assoc 2 m D.card] at hC; omega)
  have hhigh : (m:ℝ)*D.card ≤ b + m := by
    exact_mod_cast (show m*D.card ≤ b + m by rw [Nat.mul_assoc 2 m D.card] at hC; omega)
  have hm : (0:ℝ) < m := by exact_mod_cast hmp
  have ht := mul_le_mul_of_nonneg_left h.tl hm.le
  constructor
  · apply le_of_mul_le_mul_left _ hm
    linarith [h.mh]
  · apply le_of_mul_le_mul_left _ hm
    linarith [h.ml]

end PairG
