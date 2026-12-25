import Mathlib
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Fin

/-! Congruences mod 219, second-order jets of the units UU m 1 n, and the forward map. -/

open Polynomial

namespace CDB
noncomputable section

variable (m : ℕ)

theorem TT_eq : TT = 219 * X := by simp [TT, map_ofNat]

theorem TT_pow_succ (a : ℕ) : TT ^ (a + 1) = 219 * (X * TT ^ a) := by
  rw [pow_succ', TT_eq]; ring

theorem JJ_eq : JJ m = 149 + 219 * RR m := by rw [JJ, TT_dd, map_ofNat]

theorem ff_219 (k : ℕ) : ∃ r : ℤ[X], ff m k = 1 + 219 * r := by
  obtain ⟨a, ha⟩ : ∃ a, 3 ^ k = a + 1 :=
    ⟨3 ^ k - 1, by have := Nat.one_le_pow k 3 (by norm_num); omega⟩
  unfold ff
  rw [ha, TT_pow_succ, TT_pow_succ]
  unfold eps rr
  split_ifs with hk
  · refine ⟨2207726 + 3 ^ 12 * 2 * (X * TT ^ a) * JJ m +
      146 * (3 * 149 ^ 2 * RR m + 3 * 149 * 219 * RR m ^ 2 + 219 ^ 2 * RR m ^ 3) +
      2 * JJ m ^ 3 * (X * TT ^ (2 * k + 1)), ?_⟩
    simp only [map_pow, map_ofNat]
    rw [JJ_eq]
    ring
  · refine ⟨2 * (X * TT ^ a) * JJ m + 2 * JJ m ^ 3 * (X * TT ^ (2 * k + 1)), ?_⟩
    simp only [map_one, map_zero]
    ring

theorem gg_219 : gg m = 151 + 219 * RR m := by rw [gg, TT_dd, map_ofNat]

def P1 (w : (BB m)ˣ) : Prop := (219 : BB m) ∣ (w : BB m) - 1

theorem P1_mul {a b : (BB m)ˣ} (ha : P1 m a) (hb : P1 m b) : P1 m (a * b) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  refine ⟨x * b + y, ?_⟩
  rw [Units.val_mul]
  linear_combination (b : BB m) * hx + hy

theorem P1_inv {a : (BB m)ˣ} (ha : P1 m a) : P1 m a⁻¹ := by
  obtain ⟨x, hx⟩ := ha
  refine ⟨-(((a⁻¹ : (BB m)ˣ) : BB m) * x), ?_⟩
  have hu : (a : BB m) * ((a⁻¹ : (BB m)ˣ) : BB m) = 1 := Units.mul_inv a
  linear_combination hu - ((a⁻¹ : (BB m)ˣ) : BB m) * hx

theorem P1_zpow {a : (BB m)ˣ} (ha : P1 m a) (k : ℤ) : P1 m (a ^ k) := by
  induction k using Int.induction_on with
  | zero => exact ⟨0, by simp⟩
  | succ i ih => rw [zpow_add_one]; exact P1_mul m ih ha
  | pred i ih => rw [zpow_sub_one]; exact P1_mul m ih (P1_inv m ha)

theorem fU_P1 (i : Fin (m + 1)) : P1 m (fU m i) := by
  obtain ⟨r, hr⟩ := ff_219 m i.val
  refine ⟨algebraMap ℤ[X] (BB m) r, ?_⟩
  rw [fU_coe, hr, map_add, map_mul, map_one, map_ofNat]
  ring

theorem UU_151 (n : Fin (m + 1) → ℤ) : (219 : BB m) ∣ (UU m 1 n : BB m) - 151 := by
  have hP : P1 m (∏ i, fU m i ^ (n i)) :=
    Finset.prod_induction _ (P1 m) (fun a b ha hb => P1_mul m ha hb) ⟨0, by simp⟩
      (fun i _ => P1_zpow m (fU_P1 m i) (n i))
  obtain ⟨x, hx⟩ := hP
  refine ⟨algebraMap ℤ[X] (BB m) (RR m) * ((∏ i, fU m i ^ (n i) : (BB m)ˣ) : BB m) + 151 * x, ?_⟩
  have hg : (gU m : BB m) = 151 + 219 * algebraMap ℤ[X] (BB m) (RR m) := by
    rw [gU_coe, gg_219, map_add, map_mul, map_ofNat, map_ofNat]
  rw [UU, zpow_one, Units.val_mul, hg]
  linear_combination 151 * hx

def DB (e : ℕ) : BB m := 2 * 3 ^ (12 * (e + 1))

theorem DB_75 (e : ℕ) : (219 : BB m) ∣ DB m e - 75 := by
  unfold DB
  induction e with
  | zero => exact ⟨4853, by norm_num⟩
  | succ i ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨3 ^ 12 * z + 182000, ?_⟩
    rw [Nat.mul_add 12 (i + 1) 1, pow_add, Nat.mul_one]
    linear_combination (3 : BB m) ^ 12 * hz

def cq (e : ℕ) : ℚ := 2 * 3 ^ (12 * (e + 1))

theorem cq_ne (e : ℕ) : cq e ≠ 0 := by unfold cq; positivity

theorem phi3_DB (e : ℕ) : phi3 m (DB m e) = algebraMap ℚ (Q3 m) (cq e) := by
  simp [DB, cq, map_ofNat]

theorem lift2 (a b : Q3 m) (h : pr m a = pr m b) : ∃ t, a = b + jj3 m ^ 2 * t := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective b
  change mk3 m p = a at hp
  change mk3 m q = b at hq
  have h0 : mk2 m (p - q) = 0 := by
    rw [map_sub, ← pr_mk, ← pr_mk, hp, hq, h, sub_self]
  obtain ⟨r, hr⟩ := (mk2_eq_zero m _).mp h0
  refine ⟨mk3 m r, ?_⟩
  rw [← hp, ← hq, jj3, ← map_pow, ← map_mul, ← map_add]
  congr 1
  linear_combination hr

theorem jetU (k : ℤ) (n : Fin (m + 1) → ℤ) : ∃ t, phi3 m (UU m k n : BB m) =
    algebraMap ℚ (Q3 m) ((2 : ℚ) ^ k * ((3 : ℚ) ^ 12) ^ (n 0)) +
      jj3 m * (algebraMap ℚ (Q3 m) ((2 : ℚ) ^ k * ((3 : ℚ) ^ 12) ^ (n 0)) *
        mk3 m (C (1 / 2) * LQ m k n)) + jj3 m ^ 2 * t := by
  apply lift2
  change phi2 m (UU m k n : BB m) = _
  rw [phi2_UU]
  simp only [map_add, map_mul, pr_alg, pr_jj, pr_mk]
  ring

theorem sjet (c : ℚ) (hc : c ≠ 0) (ℓ t v : Q3 m)
    (hv : v * (algebraMap ℚ (Q3 m) c + jj3 m * ℓ + jj3 m ^ 2 * t) = 1) :
    (jj3 m * ℓ + jj3 m ^ 2 * t) ^ 2 * v = jj3 m ^ 2 * (ℓ ^ 2 * algebraMap ℚ (Q3 m) (1 / c)) := by
  have hci : algebraMap ℚ (Q3 m) c * algebraMap ℚ (Q3 m) (1 / c) = 1 := by
    rw [← map_mul, mul_one_div_cancel hc, map_one]
  have hj := jj3_cube m
  set i := algebraMap ℚ (Q3 m) (1 / c)
  set j := jj3 m
  linear_combination (-(j ^ 2 * ℓ ^ 2 * v)) * hci + (j ^ 2 * ℓ ^ 2 * i) * hv +
    ((2 * ℓ * t + j * t ^ 2) * v - ℓ ^ 2 * i * v * (ℓ + j * t)) * hj

theorem cq_eq (e : ℕ) (n : Fin (m + 1) → ℤ) (hn : n 0 = e + 1) :
    (2 : ℚ) ^ (1 : ℤ) * ((3 : ℚ) ^ 12) ^ (n 0) = cq e := by
  rw [hn, zpow_one, show ((e : ℤ) + 1) = ((e + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    ← pow_mul, cq]

theorem key (e : ℕ) (n : Fin (m + 1) → ℤ) (hn : n 0 = e + 1) (X : BB m)
    (hX : X * (UU m 1 n : BB m) = ((UU m 1 n : BB m) - DB m e) ^ 2) :
    phi3 m X = jj3 m ^ 2 * mk3 m (C (cq e / 4) * LQ m 1 n ^ 2) := by
  obtain ⟨t, ht⟩ := jetU m 1 n
  rw [cq_eq m e n hn] at ht
  set u3 := phi3 m (UU m 1 n : BB m)
  set v := phi3 m (((UU m 1 n)⁻¹ : (BB m)ˣ) : BB m)
  set ℓ := algebraMap ℚ (Q3 m) (cq e) * mk3 m (C (1 / 2) * LQ m 1 n)
  have hv : v * u3 = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have h1 : phi3 m X * u3 = (u3 - algebraMap ℚ (Q3 m) (cq e)) ^ 2 := by
    rw [← phi3_DB, ← map_mul, hX, map_pow, map_sub]
  have h2 := sjet m (cq e) (cq_ne e) ℓ t v (by rw [← ht]; exact hv)
  calc phi3 m X = phi3 m X * u3 * v := by rw [mul_assoc, mul_comm u3 v, hv, mul_one]
    _ = (jj3 m * ℓ + jj3 m ^ 2 * t) ^ 2 * v := by
        rw [h1, ht]; ring
    _ = _ := by
        rw [h2]
        congr 1
        simp only [ℓ, ← mk3_C, ← map_mul, ← map_pow]
        congr 1
        rw [show C (cq e / 4) = C (cq e) * C (cq e) * C (1 / 2) * C (1 / 2) * C (1 / cq e) by
          simp only [← C_mul]; congr 1; field_simp [cq_ne e]; ring]
        ring

theorem cube_zero (e : ℕ) (n : Fin (m + 1) → ℤ) (hn : n 0 = e + 1) (X : BB m)
    (hX : X * (UU m 1 n : BB m) = ((UU m 1 n : BB m) - DB m e) ^ 2) :
    phi3 m (((UU m 1 n : BB m) - DB m e) * X) = 0 := by
  obtain ⟨t, ht⟩ := jetU m 1 n
  rw [cq_eq m e n hn] at ht
  rw [map_mul, key m e n hn X hX, map_sub, ht, phi3_DB]
  linear_combination (((algebraMap ℚ (Q3 m) (cq e) * mk3 m (C (1 / 2) * LQ m 1 n)) +
    jj3 m * t) * mk3 m (C (cq e / 4) * LQ m 1 n ^ 2)) * jj3_cube m

theorem inv219' (z : Q3 m) : z = algebraMap ℚ (Q3 m) (1 / 219) * (219 * z) := by
  rw [← mul_assoc, ← map_ofNat (algebraMap ℚ (Q3 m)) 219, ← map_mul]; norm_num

theorem fwd (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (hdeg : ∀ h ∈ H, h.totalDegree ≤ 2)
    (e : ℕ) (n : Fin (m + 1) → ℤ) (hn : n 0 = e + 1)
    (hz : ∀ h ∈ H, MvPolynomial.eval n h = 0) :
    ∃ x y : BB m, x ∈ AA m H ∧ y ∈ AA m H ∧
      31 + 219 * x = ((UU m 1 n : BB m) - DB m e) ^ 2 * (((UU m 1 n)⁻¹ : (BB m)ˣ) : BB m) ∧
      166 + 219 * y = ((UU m 1 n : BB m) - DB m e) ^ 3 * (((UU m 1 n)⁻¹ : (BB m)ˣ) : BB m) := by
  obtain ⟨b, hb⟩ := UU_151 m n
  obtain ⟨c, hc⟩ := DB_75 m e
  set U := (UU m 1 n : BB m)
  set V := (((UU m 1 n)⁻¹ : (BB m)ˣ) : BB m)
  set D := DB m e
  have hUV : U * V = 1 := Units.mul_inv _
  set a := b - c
  set x := V * (5 + 152 * a + 219 * a ^ 2 - 31 * b)
  have e1 : 31 + 219 * x = (U - D) ^ 2 * V := by
    simp only [x, a]
    linear_combination (-31) * hUV + 31 * V * hb - V * (U - D + 76 + 219 * (b - c)) * (hb - hc)
  set y := 10 + 31 * a + 76 * x + 219 * x * a
  have e2 : 166 + 219 * y = (U - D) ^ 3 * V := by
    simp only [y, a]
    linear_combination (-(31 + 219 * x)) * (hb - hc) + (U - D) * e1
  have hXU : (U - D) ^ 2 * V * U = (U - D) ^ 2 := by
    linear_combination (U - D) ^ 2 * hUV
  have hK := key m e n hn _ hXU
  have h219 : (219 : Q3 m) * algebraMap ℚ (Q3 m) (1 / 219) = 1 := by
    rw [← map_ofNat (algebraMap ℚ (Q3 m)) 219, ← map_mul]; norm_num
  refine ⟨x, y, ?_, ?_, e1, e2⟩
  · refine ⟨-31 / 219, C (cq e / 876) * LQ m 1 n ^ 2,
      ⟨LQ_sq_natDeg_lt m 1 n _, fun h hh => by rw [lam_L2 h (hdeg h hh), hz h hh]; simp⟩, ?_⟩
    have h := congrArg (phi3 m) e1
    rw [hK, map_add, map_mul, map_ofNat, map_ofNat] at h
    have hs : mk3 m (C (cq e / 876) * LQ m 1 n ^ 2) =
        algebraMap ℚ (Q3 m) (1 / 219) * mk3 m (C (cq e / 4) * LQ m 1 n ^ 2) := by
      rw [← mk3_C, ← map_mul, ← mul_assoc, ← C_mul]; congr 3; ring
    have hg : algebraMap ℚ (Q3 m) (-31 / 219) = -(algebraMap ℚ (Q3 m) (1 / 219) * 31) := by
      rw [← map_ofNat (algebraMap ℚ (Q3 m)) 31, ← map_mul, ← map_neg]; congr 1; ring
    rw [hs, hg]
    linear_combination algebraMap ℚ (Q3 m) (1 / 219) * h - phi3 m x * h219
  · refine const_mem m H _ (-166 / 219) ?_
    have h := congrArg (phi3 m) e2
    have h0 : phi3 m ((U - D) ^ 3 * V) = 0 := by
      rw [show (U - D) ^ 3 * V = (U - D) * ((U - D) ^ 2 * V) by ring]
      exact cube_zero m e n hn _ hXU
    rw [h0, map_add, map_mul, map_ofNat, map_ofNat] at h
    have hg : algebraMap ℚ (Q3 m) (-166 / 219) = -(algebraMap ℚ (Q3 m) (1 / 219) * 166) := by
      rw [← map_ofNat (algebraMap ℚ (Q3 m)) 166, ← map_mul, ← map_neg]; congr 1; ring
    rw [hg]
    linear_combination algebraMap ℚ (Q3 m) (1 / 219) * h - phi3 m y * h219

theorem sol_fwd (U V D x y : BB m) (hUV : U * V = 1) (e1 : 31 + 219 * x = (U - D) ^ 2 * V)
    (e2 : 166 + 219 * y = (U - D) ^ 3 * V) :
    (166 + 219 * y) ^ 2 = (31 + 219 * x) ^ 2 * (166 + 219 * y) + D * (31 + 219 * x) ^ 3 := by
  rw [e1, e2]
  linear_combination (-(U - D) ^ 6 * V ^ 2) * hUV

end
end CDB
