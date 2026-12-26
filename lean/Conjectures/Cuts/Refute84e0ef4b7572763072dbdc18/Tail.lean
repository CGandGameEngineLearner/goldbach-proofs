import Mathlib

noncomputable section
namespace BH04
open Finset Filter Topology
open scoped Classical

lemma pow_div_fact_le_exp {k : ℕ} : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
  Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k

lemma choose_add_le_exp_bound {a b : ℕ} (hb : 1 ≤ b) :
    ((a + b).choose b : ℝ) ≤ (Real.exp 1 * (1 + (a : ℝ) / (b : ℝ))) ^ b := by
  have hcb : ((a + b).choose b : ℝ) * (b.factorial : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ b := by
    exact_mod_cast (by
      calc (a + b).choose b * b.factorial
          = b.factorial * (a + b).choose b := Nat.mul_comm _ _
        _ = (a + b).descFactorial b := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
        _ ≤ (a + b) ^ b := Nat.descFactorial_le_pow _ _)
  have hfact_pos : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hfact_lb : ((b : ℝ) / Real.exp 1) ^ b ≤ (b.factorial : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have he := pow_div_fact_le_exp (k := b)
    rw [div_le_iff₀ hfact_pos] at he
    rw [Real.exp_one_pow]
    simpa [mul_comm] using he
  calc ((a + b).choose b : ℝ)
      ≤ ((a + b : ℕ) : ℝ) ^ b / (b.factorial : ℝ) := (le_div_iff₀ hfact_pos).mpr hcb
    _ ≤ ((a + b : ℕ) : ℝ) ^ b / (((b : ℝ) / Real.exp 1) ^ b) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfact_lb
    _ = (Real.exp 1 * ((a + b : ℕ) : ℝ) / (b : ℝ)) ^ b := by
        rw [← div_pow]; congr 1; field_simp
    _ = (Real.exp 1 * (1 + (a : ℝ) / (b : ℝ))) ^ b := by
        congr 1; push_cast; field_simp; ring

lemma choose_add_tail_bound {M D N : ℕ} (hN : 1 ≤ N) (hN5 : (100 : ℝ) ≤ (N : ℝ) ^ ((1:ℝ)/5))
    (hD : 1 ≤ D) (hMD : 10 * (M : ℝ) * (N : ℝ) ^ (-(1:ℝ)/5) ≤ (D : ℝ)) :
    ((2 * M + D).choose D : ℝ) ≤ (3 / 5 : ℝ) ^ D * (N : ℝ) ^ ((D : ℝ) / 5) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hratio : (2 * M : ℝ) / (D : ℝ) ≤ (1 / 5 : ℝ) * (N : ℝ) ^ ((1:ℝ)/5) := by
    rw [div_le_iff₀ hDpos]
    have hmul : 10 * (M : ℝ) ≤ (D : ℝ) * (N : ℝ) ^ ((1:ℝ)/5) := by
      have h1 := mul_le_mul_of_nonneg_right hMD (Real.rpow_nonneg hNpos.le ((1:ℝ)/5))
      have h2 : (N : ℝ) ^ (-(1:ℝ)/5) * (N : ℝ) ^ ((1:ℝ)/5) = 1 := by
        rw [← Real.rpow_add hNpos]; norm_num
      rw [mul_assoc, h2, mul_one] at h1
      exact h1
    linarith
  have he : Real.exp 1 ≤ 272 / 100 := by
    have := Real.exp_one_lt_d9
    linarith
  have hbase : Real.exp 1 * (1 + (2 * M : ℝ) / (D : ℝ)) ≤ (3 / 5 : ℝ) * (N : ℝ) ^ ((1:ℝ)/5) := by
    have h1 : 1 + (2 * M : ℝ) / (D : ℝ) ≤ (21 / 100 : ℝ) * (N : ℝ) ^ ((1:ℝ)/5) := by linarith
    have h2 : Real.exp 1 * (1 + (2 * M : ℝ) / (D : ℝ)) ≤ (272 / 100 : ℝ) * ((21 / 100 : ℝ) * (N : ℝ) ^ ((1:ℝ)/5)) :=
      mul_le_mul he h1 (by positivity) (by norm_num)
    have h3 : (272 / 100 : ℝ) * ((21 / 100 : ℝ) * (N : ℝ) ^ ((1:ℝ)/5)) ≤ (3 / 5 : ℝ) * (N : ℝ) ^ ((1:ℝ)/5) := by
      have hnn : 0 ≤ (N : ℝ) ^ ((1:ℝ)/5) := by positivity
      linarith
    exact h2.trans h3
  have hstep1 : ((2 * M + D).choose D : ℝ) ≤ (Real.exp 1 * (1 + (2 * M : ℝ) / (D : ℝ))) ^ D := by
    simpa [Nat.cast_mul] using choose_add_le_exp_bound (a := 2 * M) hD
  have hstep2 := pow_le_pow_left₀ (show 0 ≤ Real.exp 1 * (1 + (2 * M : ℝ) / (D : ℝ)) by positivity) hbase D
  calc ((2 * M + D).choose D : ℝ)
      ≤ (Real.exp 1 * (1 + (2 * M : ℝ) / (D : ℝ))) ^ D := hstep1
    _ ≤ ((3 / 5 : ℝ) * (N : ℝ) ^ ((1:ℝ)/5)) ^ D := hstep2
    _ = (3 / 5 : ℝ) ^ D * ((N : ℝ) ^ ((1:ℝ)/5)) ^ D := mul_pow _ _ _
    _ = (3 / 5 : ℝ) ^ D * (N : ℝ) ^ ((D : ℝ) / 5) := by
        congr 1
        rw [← Real.rpow_natCast ((N : ℝ) ^ ((1:ℝ)/5)) D, ← Real.rpow_mul hNpos.le]
        congr 1; ring

lemma rankin_tail_bound_exact {h : ℕ → ℝ} {y C : ℝ} (hy : 1 ≤ y)
    (hsum : Summable (fun m : ℕ => |h m| / (m : ℝ) ^ ((1:ℝ)/100)))
    (hC : ∑' m : ℕ, |h m| / (m : ℝ) ^ ((1:ℝ)/100) ≤ C) :
    y * ∑' m : ℕ, (if y < (m : ℝ) then |h m| / (m : ℝ) else 0) ≤ C * y ^ ((1:ℝ)/100) := by
  have hy0 : 0 < y := by linarith
  have hle : ∀ m : ℕ, (if y < (m : ℝ) then |h m| / (m : ℝ) else 0) ≤
      y ^ (-(99:ℝ)/100) * (|h m| / (m : ℝ) ^ ((1:ℝ)/100)) := by
    intro m
    split_ifs with hm
    · have hm0 : (0 : ℝ) < m := lt_trans hy0 hm
      have hdecomp : (m : ℝ) = (m : ℝ) ^ ((99:ℝ)/100) * (m : ℝ) ^ ((1:ℝ)/100) := by
        rw [← Real.rpow_add hm0]; norm_num
      have hpow_le : y ^ ((99:ℝ)/100) ≤ (m : ℝ) ^ ((99:ℝ)/100) :=
        Real.rpow_le_rpow hy0.le hm.le (by norm_num)
      rw [hdecomp, show (-(99:ℝ)/100 : ℝ) = -((99:ℝ)/100) by ring, Real.rpow_neg hy0.le]
      have hinv : ((m : ℝ) ^ ((99:ℝ)/100))⁻¹ ≤ (y ^ ((99:ℝ)/100))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hy0 _) hpow_le
      calc |h m| / ((m : ℝ) ^ ((99:ℝ)/100) * (m : ℝ) ^ ((1:ℝ)/100))
          = ((m : ℝ) ^ ((99:ℝ)/100))⁻¹ * (|h m| / (m : ℝ) ^ ((1:ℝ)/100)) := by field_simp
        _ ≤ (y ^ ((99:ℝ)/100))⁻¹ * (|h m| / (m : ℝ) ^ ((1:ℝ)/100)) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = (y ^ ((99:ℝ)/100))⁻¹ * (|h m| / ((m : ℝ) ^ ((99:ℝ)/100) * (m : ℝ) ^ ((1:ℝ)/100)) ^ ((1:ℝ)/100)) := by
            rw [← hdecomp]
    · positivity
  have hs_lhs : Summable (fun m : ℕ => if y < (m : ℝ) then |h m| / (m : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) hle (hsum.mul_left _)
  calc y * ∑' m : ℕ, (if y < (m : ℝ) then |h m| / (m : ℝ) else 0)
      ≤ y * ∑' m : ℕ, (y ^ (-(99:ℝ)/100) * (|h m| / (m : ℝ) ^ ((1:ℝ)/100))) :=
        mul_le_mul_of_nonneg_left (hs_lhs.tsum_le_tsum hle (hsum.mul_left _)) hy0.le
    _ = (y * y ^ (-(99:ℝ)/100)) * ∑' m : ℕ, |h m| / (m : ℝ) ^ ((1:ℝ)/100) := by
        rw [tsum_mul_left, mul_assoc]
    _ = y ^ ((1:ℝ)/100) * ∑' m : ℕ, |h m| / (m : ℝ) ^ ((1:ℝ)/100) := by
        congr 1; rw [show y * y ^ (-(99:ℝ)/100) = y ^ (1:ℝ) * y ^ (-(99:ℝ)/100) by rw [Real.rpow_one],
          ← Real.rpow_add hy0]; norm_num
    _ ≤ C * y ^ ((1:ℝ)/100) := by
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hy0.le _)

private lemma log_one_sub_bounds {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x := by
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
    have hrat : -x - 2 * x ^ 2 ≤ 1 - (1 - x)⁻¹ := by
      have hpos : 0 < 1 - x := by linarith
      rw [show 1 - (1 - x)⁻¹ = -x / (1 - x) by field_simp; ring]
      rw [le_div_iff₀ hpos]
      nlinarith
    linarith
  · have h := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)
    linarith

private lemma one_sub_exp_neg_bounds {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 2) :
    y - y ^ 2 / 2 ≤ 1 - Real.exp (-y) ∧ 1 - Real.exp (-y) ≤ y := by
  constructor
  · have haux : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
      have hmono : ∀ t ∈ Set.Icc (0 : ℝ) y,
          HasDerivAt (fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)) (-1 + t + Real.exp (-t)) t := by
        intro t _
        have h1' : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2) (-1 + t) t := by
          have ha : HasDerivAt (fun u : ℝ => (1 : ℝ) - u) (0 - 1) t :=
            (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
          have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) (2 * t / 2) t := by
            have := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
            simpa using this
          have hc := ha.add hb
          have heq : 0 - 1 + 2 * t / 2 = -1 + t := by ring
          rw [heq] at hc
          exact hc
        have h2' : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
          have := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
          exact this.congr_deriv (by ring)
        have hd := h1'.sub h2'
        exact hd.congr_deriv (by ring)
      have hder_nn : ∀ t ∈ Set.Icc (0 : ℝ) y, 0 ≤ -1 + t + Real.exp (-t) := by
        intro t _
        linarith [Real.add_one_le_exp (-t)]
      have hcont : ContinuousOn (fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)) (Set.Icc 0 y) := by
        fun_prop
      have hmn := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) y) hcont
        (fun t ht => (hmono t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hmono t (interior_subset ht)).deriv]
          exact hder_nn t (interior_subset ht))
      have hle := hmn (Set.left_mem_Icc.mpr h0.le) (Set.right_mem_Icc.mpr h0.le) h0.le
      simp at hle
      linarith
    linarith
  · linarith [Real.add_one_le_exp (-y)]

lemma exists_even_avoiding {k L : ℕ} {avoid : ℕ → Prop}
    (havoid : ((Finset.Icc L (L + 2 * k + 1)).filter avoid).card ≤ k) :
    ∃ m : ℕ, Even m ∧ L ≤ m ∧ m ≤ L + 2 * k + 1 ∧ ¬avoid m := by
  let start := if Even L then L else L + 1
  let evens := (Finset.range (k + 1)).image (fun i => start + 2 * i)
  have hcard_e : evens.card = k + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hbad : (evens.filter avoid).card ≤ k := by
    calc (evens.filter avoid).card
        ≤ ((Finset.Icc L (L + 2 * k + 1)).filter avoid).card := by
          refine Finset.card_le_card fun m hm => ?_
          simp only [mem_filter, evens, Finset.mem_image, Finset.mem_range] at hm ⊢
          rcases hm with ⟨⟨i, hi, rfl⟩, ha⟩
          refine ⟨Finset.mem_Icc.mpr ?_, ha⟩
          by_cases hL : Even L <;> simp only [start, hL, ↓reduceIte] <;> omega
      _ ≤ k := havoid
  have hne : (evens.filter (fun m => ¬avoid m)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have heq : evens.filter avoid = evens := by
      ext m
      constructor
      · intro hm; exact (Finset.mem_filter.mp hm).1
      · intro hm
        refine Finset.mem_filter.mpr ⟨hm, ?_⟩
        by_contra hna
        have : m ∈ evens.filter (fun m => ¬avoid m) := Finset.mem_filter.mpr ⟨hm, hna⟩
        rw [hemp] at this; exact Finset.notMem_empty m this
    rw [heq, hcard_e] at hbad; omega
  rcases hne with ⟨m, hm⟩
  rw [mem_filter] at hm
  rcases Finset.mem_image.mp hm.1 with ⟨i, hi, rfl⟩
  rw [Finset.mem_range] at hi
  refine ⟨start + 2 * i, ?_, ?_, ?_, hm.2⟩
  · by_cases hL : Even L
    · have hst : start = L := ite_eq_left hL
      rw [hst]; rcases hL with ⟨t, ht⟩; exact ⟨t + i, by omega⟩
    · have hst : start = L + 1 := ite_eq_right hL
      rw [hst]; rcases Nat.not_even_iff_odd.mp hL with ⟨t, ht⟩; exact ⟨t + 1 + i, by omega⟩
  · by_cases hL : Even L
    · have hst : start = L := ite_eq_left hL; omega
    · have hst : start = L + 1 := ite_eq_right hL; omega
  · by_cases hL : Even L
    · have hst : start = L := ite_eq_left hL; omega
    · have hst : start = L + 1 := ite_eq_right hL; omega

end BH04
end
