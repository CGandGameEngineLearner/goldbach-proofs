import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

private lemma box_cong_bound_right (p : ℕ) [Fact (Nat.Prime p)] (a b : ZMod p) (A B : ℕ)
    (hb : b ≠ 0) :
    ((((Finset.Icc (-(A : ℤ)) (A : ℤ)) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ))).filter
        (fun z => a * (z.1 : ZMod p) + b * (z.2 : ZMod p) = 0)).card : ℝ) ≤
      (((2 * A + 1) * (2 * B + 1) : ℕ) : ℝ) / (p : ℝ) + ((2 * A + 1 : ℕ) : ℝ) := by
  classical
  have hp : Nat.Prime p := Fact.out
  have hp_pos_nat : 0 < p := hp.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos_nat
  have hcard_nat :
      (((Finset.Icc (-(A : ℤ)) (A : ℤ)) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ))).filter
        (fun z => a * (z.1 : ZMod p) + b * (z.2 : ZMod p) = 0)).card ≤
      (2 * A + 1) * ((2 * B) / p + 1) := by
    rw [Finset.card_filter, Finset.sum_product]
    simp only [← Finset.card_filter]
    have hrow : ∀ x ∈ Finset.Icc (-(A : ℤ)) (A : ℤ),
        ((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
          (fun y : ℤ => a * (x : ZMod p) + b * (y : ZMod p) = 0)).card ≤ (2 * B) / p + 1 := by
      intro x _
      have hcard_range : (Finset.range ((2 * B) / p + 1)).card = (2 * B) / p + 1 :=
        Finset.card_range _
      rw [← hcard_range]
      refine Finset.card_le_card_of_injOn (fun y : ℤ => (y + (B : ℤ)).toNat / p) ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy
        simp only [Finset.mem_coe, Finset.mem_range]
        have hle : (y + (B : ℤ)).toNat ≤ 2 * B := by omega
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)
      · intro y1 hy1 y2 hy2 hfeq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy1 hy2
        have hsub_zmod : b * (((y1 - y2 : ℤ) : ZMod p)) = 0 := by
          rw [Int.cast_sub, mul_sub, sub_eq_zero]
          exact add_left_cancel (hy1.2.trans hy2.2.symm)
        have hzero : ((y1 - y2 : ℤ) : ZMod p) = 0 :=
          (mul_eq_zero.mp hsub_zmod).resolve_left hb
        have hdvd : (p : ℤ) ∣ (y1 - y2) := (ZMod.intCast_zmod_eq_zero_iff_dvd (y1 - y2) p).mp hzero
        set n1 : ℕ := (y1 + (B : ℤ)).toNat
        set n2 : ℕ := (y2 + (B : ℤ)).toNat
        have hn1 : (n1 : ℤ) = y1 + (B : ℤ) := by omega
        have hn2 : (n2 : ℤ) = y2 + (B : ℤ) := by omega
        have hdvd_n : (p : ℤ) ∣ ((n1 : ℤ) - (n2 : ℤ)) := by
          have hdiff : (n1 : ℤ) - (n2 : ℤ) = y1 - y2 := by omega
          rw [hdiff]
          exact hdvd
        have hdm1 : (n1 : ℤ) = (p : ℤ) * ((n1 / p : ℕ) : ℤ) + ((n1 % p : ℕ) : ℤ) := by
          exact_mod_cast (Nat.div_add_mod n1 p).symm
        have hdm2 : (n2 : ℤ) = (p : ℤ) * ((n2 / p : ℕ) : ℤ) + ((n2 % p : ℕ) : ℤ) := by
          exact_mod_cast (Nat.div_add_mod n2 p).symm
        have hdiv_eq : n1 / p = n2 / p := hfeq
        have hdvd_mod : (p : ℤ) ∣ (((n1 % p : ℕ) : ℤ) - ((n2 % p : ℕ) : ℤ)) := by
          have hsub_eq : (n1 : ℤ) - (n2 : ℤ) = ((n1 % p : ℕ) : ℤ) - ((n2 % p : ℕ) : ℤ) := by
            rw [hdm1, hdm2, hdiv_eq]
            ring
          rw [← hsub_eq]
          exact hdvd_n
        rcases hdvd_mod with ⟨k, hk⟩
        have hm1 : ((n1 % p : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast Nat.mod_lt n1 hp_pos_nat
        have hm2 : ((n2 % p : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast Nat.mod_lt n2 hp_pos_nat
        have hk0 : k = 0 := by
          by_contra hk_ne
          rcases lt_or_gt_of_ne hk_ne with hk_lt | hk_gt
          · have : k ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ k := by omega
            nlinarith
        have hmod_eq : n1 % p = n2 % p := by
          have : ((n1 % p : ℕ) : ℤ) - ((n2 % p : ℕ) : ℤ) = 0 := by rw [hk, hk0]; ring
          omega
        have hn_eq : n1 = n2 := by
          rw [← Nat.div_add_mod n1 p, ← Nat.div_add_mod n2 p, hdiv_eq, hmod_eq]
        omega
    calc
      ∑ x ∈ Finset.Icc (-(A : ℤ)) (A : ℤ),
          ((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
            (fun y : ℤ => a * (x : ZMod p) + b * (y : ZMod p) = 0)).card
        ≤ ∑ _x ∈ Finset.Icc (-(A : ℤ)) (A : ℤ), ((2 * B) / p + 1) :=
          Finset.sum_le_sum hrow
      _ = (Finset.Icc (-(A : ℤ)) (A : ℤ)).card * ((2 * B) / p + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (2 * A + 1) * ((2 * B) / p + 1) := by
          have hcardA : (Finset.Icc (-(A : ℤ)) (A : ℤ)).card = 2 * A + 1 := by
            rw [Int.card_Icc]
            omega
          rw [hcardA]
  have hdiv : (((2 * B) / p : ℕ) : ℝ) ≤ ((2 * B + 1 : ℕ) : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    have hmul : ((2 * B) / p) * p ≤ 2 * B := Nat.div_mul_le_self (2 * B) p
    have hmul_r : (((2 * B) / p : ℕ) : ℝ) * (p : ℝ) ≤ (2 * B : ℕ) := by exact_mod_cast hmul
    push_cast at hmul_r ⊢
    linarith
  have hcast :
      ((((Finset.Icc (-(A : ℤ)) (A : ℤ)) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ))).filter
        (fun z => a * (z.1 : ZMod p) + b * (z.2 : ZMod p) = 0)).card : ℝ) ≤
      ((2 * A + 1 : ℕ) : ℝ) * ((((2 * B) / p : ℕ) : ℝ) + 1) := by
    exact_mod_cast hcard_nat
  calc
    ((((Finset.Icc (-(A : ℤ)) (A : ℤ)) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ))).filter
        (fun z => a * (z.1 : ZMod p) + b * (z.2 : ZMod p) = 0)).card : ℝ)
      ≤ ((2 * A + 1 : ℕ) : ℝ) * ((((2 * B) / p : ℕ) : ℝ) + 1) := hcast
    _ ≤ ((2 * A + 1 : ℕ) : ℝ) * (((2 * B + 1 : ℕ) : ℝ) / (p : ℝ) + 1) := by
        have hA_nonneg : (0 : ℝ) ≤ ((2 * A + 1 : ℕ) : ℝ) := by positivity
        nlinarith
    _ = (((2 * A + 1) * (2 * B + 1) : ℕ) : ℝ) / (p : ℝ) + ((2 * A + 1 : ℕ) : ℝ) := by
        push_cast
        ring

theorem Conjectures.Goldbach.RoughBoxCongruenceAndRowBudget : (by
  classical
  exact
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (a b : ZMod p) (A B : ℕ), (a ≠ 0 ∨ b ≠ 0) →
      ((((Finset.Icc (-(A : ℤ)) (A : ℤ)) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ))).filter
          (fun z => a * (z.1 : ZMod p) + b * (z.2 : ZMod p) = 0)).card : ℝ) ≤
        (((2 * A + 1) * (2 * B + 1) : ℕ) : ℝ) / (p : ℝ) +
          max ((2 * A + 1 : ℕ) : ℝ) ((2 * B + 1 : ℕ) : ℝ)) ∧
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (M : Matrix (Fin 2) (Fin 2) ℤ) (D : ℤ),
      M.det = D → ¬ ((p : ℤ) ∣ D) →
      let Mp : Matrix (Fin 2) (Fin 2) (ZMod p) := M.map (Int.castRingHom (ZMod p))
      (∀ v : Fin 2 → ZMod p, v ≠ 0 → Mp.mulVec v ≠ 0) ∧
      (∀ v : Fin 2 → ZMod p, v ≠ 0 → Mp.vecMul v ≠ 0)) ∧
    (∀ C ε : ℝ, 1 ≤ C → 0 ≤ ε → ε ≤ 1 →
      Real.sqrt (ε * C) + Real.sqrt (C * ε) + Real.sqrt (ε * ε) ≤ 3 * C * Real.sqrt ε) ∧
    (∀ K M N B : ℕ,
      K * M + K * N + K * (N + 1) * B = K * (M + N + (N + 1) * B) ∧
      (1 ≤ B → M ≤ B → K * (M + N + (N + 1) * B) ≤ 3 * K * (N + 1) * B))
) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _ a b A B hab
    rcases hab with ha | hb
    · have hswap :
          (((Finset.Icc (-(A : ℤ)) (A : ℤ)) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ))).filter
            (fun z => a * (z.1 : ZMod p) + b * (z.2 : ZMod p) = 0)).card =
          (((Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ (Finset.Icc (-(A : ℤ)) (A : ℤ))).filter
            (fun z => b * (z.1 : ZMod p) + a * (z.2 : ZMod p) = 0)).card := by
        refine Finset.card_bij (fun z _ => (z.2, z.1)) ?_ ?_ ?_
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_product] at hz ⊢
          exact ⟨⟨hz.1.2, hz.1.1⟩, by rw [add_comm]; exact hz.2⟩
        · intro z1 _ z2 _ h
          exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_product] at hz
          refine ⟨(z.2, z.1), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hz.1.2, hz.1.1⟩, by rw [add_comm]; exact hz.2⟩
      rw [hswap]
      have hbound := box_cong_bound_right p b a B A ha
      have hmul_comm : (((2 * B + 1) * (2 * A + 1) : ℕ) : ℝ) = (((2 * A + 1) * (2 * B + 1) : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hmul_comm] at hbound
      linarith [le_max_right ((2 * A + 1 : ℕ) : ℝ) ((2 * B + 1 : ℕ) : ℝ)]
    · have hbound := box_cong_bound_right p a b A B hb
      linarith [le_max_left ((2 * A + 1 : ℕ) : ℝ) ((2 * B + 1 : ℕ) : ℝ)]
  · intro p _ M D hdet hndvd
    intro Mp
    have hdet_mp : Mp.det = (D : ZMod p) := by
      have h := RingHom.map_det (Int.castRingHom (ZMod p)) M
      simpa [Mp, hdet] using h.symm
    have hdet_ne : Mp.det ≠ 0 := by
      rw [hdet_mp]
      intro h0
      exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h0)
    refine ⟨?_, ?_⟩
    · intro v hv hmul
      have h1 : (Mp.adjugate * Mp).mulVec v = 0 := by
        rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
      rw [Matrix.adjugate_mul] at h1
      have h2 : Mp.det • v = 0 := by
        simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using h1
      exact hv ((smul_eq_zero.mp h2).resolve_left hdet_ne)
    · intro v hv hmul
      have h1 : Matrix.vecMul v (Mp * Mp.adjugate) = 0 := by
        rw [← Matrix.vecMul_vecMul, hmul, Matrix.zero_vecMul]
      rw [Matrix.mul_adjugate] at h1
      have h2 : Mp.det • v = 0 := by
        simpa [Matrix.vecMul_smul, Matrix.vecMul_one] using h1
      exact hv ((smul_eq_zero.mp h2).resolve_left hdet_ne)
  · intro C eps hC heps0 heps1
    have hsqrt_nonneg : 0 ≤ C * Real.sqrt eps := by positivity
    have h1 : Real.sqrt (eps * C) ≤ C * Real.sqrt eps := by
      rw [Real.sqrt_le_iff]
      refine ⟨hsqrt_nonneg, ?_⟩
      have hsq : (C * Real.sqrt eps) ^ 2 = C ^ 2 * eps := by
        rw [mul_pow, Real.sq_sqrt heps0]
      rw [hsq]
      nlinarith
    have h2 : Real.sqrt (C * eps) ≤ C * Real.sqrt eps := by
      rw [mul_comm]
      exact h1
    have h3 : Real.sqrt (eps * eps) ≤ C * Real.sqrt eps := by
      rw [Real.sqrt_le_iff]
      refine ⟨hsqrt_nonneg, ?_⟩
      have hsq : (C * Real.sqrt eps) ^ 2 = C ^ 2 * eps := by
        rw [mul_pow, Real.sq_sqrt heps0]
      rw [hsq]
      have hC2 : 1 ≤ C ^ 2 := by nlinarith
      nlinarith
    linarith
  · intro K M N B
    refine ⟨by ring, ?_⟩
    intro hB hMB
    have h1 : M + N + (N + 1) * B ≤ 3 * ((N + 1) * B) := by nlinarith
    calc
      K * (M + N + (N + 1) * B) ≤ K * (3 * ((N + 1) * B)) := Nat.mul_le_mul_left K h1
      _ = 3 * K * (N + 1) * B := by ring
