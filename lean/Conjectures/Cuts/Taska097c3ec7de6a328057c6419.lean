import Mathlib

/-!
Cut premise 2/2: an explicit upper bound for the von Mangoldt discrepancy in a reduced
residue class, in the range `x < q ^ 2`.

In this range the class is sparse: the admissible `n ≤ x` in one class modulo `q` number at
most `⌊x⌋ / q + 1 ≤ √x + 1`, and each of them contributes at most `log x`.  Subtracting the
crude lower bound `x / φ(q) ≥ ⌊x⌋ / q` for the main term leaves at most
`(⌊x⌋/q)(log x - 1) + log x ≤ √x · log x`, while the right-hand side is at least
`√x · ((3/4) log x + (1/2) log q) ≥ √x · log x` because `log q > (1/2) log x`.
No analytic input (and in particular no GRH) is needed.
-/

namespace Conjectures.Cuts.Taska097c3ec7de6a328057c6419_aux

open ArithmeticFunction

/-- At most `N / q + 1` of the integers `1 ≤ n ≤ N` lie in one residue class modulo `q`. -/
lemma card_class_le (N q a : ℕ) :
    ((Finset.Icc (1 : ℕ) N).filter (fun n => n ≡ a [MOD q])).card ≤ N / q + 1 := by
  classical
  set S := (Finset.Icc (1 : ℕ) N).filter (fun n => n ≡ a [MOD q]) with hS
  have hinj : Set.InjOn (fun n : ℕ => n / q) (S : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hf
    have h1c : n₁ ≡ a [MOD q] := (Finset.mem_filter.mp hn₁).2
    have h2c : n₂ ≡ a [MOD q] := (Finset.mem_filter.mp hn₂).2
    have hf' : n₁ / q = n₂ / q := hf
    have hmod : n₁ % q = n₂ % q := h1c.trans h2c.symm
    have e1 := Nat.div_add_mod n₁ q
    have e2 := Nat.div_add_mod n₂ q
    rw [hf', hmod] at e1
    omega
  have hsub : S.image (fun n : ℕ => n / q) ⊆ Finset.range (N / q + 1) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    have hnN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    rw [Finset.mem_range]
    have hd : n / q ≤ N / q := Nat.div_le_div_right hnN
    omega
  calc S.card = (S.image (fun n : ℕ => n / q)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (N / q + 1)).card := Finset.card_le_card hsub
    _ = N / q + 1 := Finset.card_range _

/-- `log x ≤ √x` for every positive `x`. -/
lemma log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hp : 0 < x ^ (1 / 4 : ℝ) := by positivity
  have h1 : Real.log x = 4 * Real.log (x ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hx]
    ring
  have h2 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 := Real.log_le_sub_one_of_pos hp
  have h3 : (x ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, Real.sqrt_eq_rpow]
    norm_num
  nlinarith [sq_nonneg (x ^ (1 / 4 : ℝ) - 2)]

end Conjectures.Cuts.Taska097c3ec7de6a328057c6419_aux

theorem Conjectures.Cuts.Taska097c3ec7de6a328057c6419 :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x2 < ↑x3 ^ (2 : ℕ) → x4.Coprime x3 → ∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x9 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x9 - x2 / ↑x3.totient ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3) := by
  intro _ x q a hx hq hxq _
  have hxpos : 0 < x := by linarith
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hqq : x < (q : ℝ) * (q : ℝ) := by nlinarith
  have hsq : Real.sqrt x < (q : ℝ) := by
    have h := Real.sqrt_lt_sqrt hxpos.le hqq
    rwa [Real.sqrt_mul_self hqpos.le] at h
  set N := ⌊x⌋₊
  set S := (Finset.Icc (1 : ℕ) N).filter (fun n => n ≡ a [MOD q])
  have hNle : (N : ℝ) ≤ x := Nat.floor_le hxpos.le
  -- the cardinality bound
  have hcard : (S.card : ℝ) ≤ (N : ℝ) / (q : ℝ) + 1 := by
    have h1 : S.card ≤ N / q + 1 :=
      Conjectures.Cuts.Taska097c3ec7de6a328057c6419_aux.card_class_le N q a
    have h1' : (S.card : ℝ) ≤ ((N / q + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2 : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
    have h3 : ((N / q + 1 : ℕ) : ℝ) = ((N / q : ℕ) : ℝ) + 1 := by push_cast; ring
    linarith
  -- each term is at most log x
  have hterm : ∀ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ Real.log x := by
    intro n hn
    have hnN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hnR : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnN) hNle
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    calc ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log x := Real.log_le_log hnpos hnR
  have hsum : (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) ≤ (S.card : ℝ) * Real.log x := by
    calc (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) ≤ ∑ _n ∈ S, Real.log x :=
          Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * Real.log x := by simp
  -- main term from below
  have hphi : (N : ℝ) / (q : ℝ) ≤ x / (q.totient : ℝ) := by
    have hφ : 1 ≤ q.totient := Nat.totient_pos.mpr (by omega)
    have hφle : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast hφ
    calc (N : ℝ) / (q : ℝ) ≤ x / (q : ℝ) := by
          exact div_le_div_of_nonneg_right hNle hqpos.le
      _ ≤ x / (q.totient : ℝ) := div_le_div_of_nonneg_left hxpos.le hφpos hφle
  -- log x ≥ 1 and log x ≤ √x
  have hlog1 : 1 ≤ Real.log x := by
    have h : Real.exp 1 < (100 : ℝ) := by
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have h2 : Real.exp 1 < x := lt_of_lt_of_le h hx
    exact ((Real.lt_log_iff_exp_lt hxpos).mpr h2).le
  have hlogsq : Real.log x ≤ Real.sqrt x :=
    Conjectures.Cuts.Taska097c3ec7de6a328057c6419_aux.log_le_sqrt hxpos
  have hsqrtpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  -- N / q ≤ √x
  have hNq : (N : ℝ) / (q : ℝ) ≤ Real.sqrt x := by
    have h1 : (N : ℝ) / (q : ℝ) ≤ x / (q : ℝ) := div_le_div_of_nonneg_right hNle hqpos.le
    have h2 : x / (q : ℝ) < Real.sqrt x := by
      rw [div_lt_iff₀ hqpos]
      have h3 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
      nlinarith
    linarith
  -- log q > (1/2) log x
  have hlogq : (1 / 2 : ℝ) * Real.log x ≤ Real.log (q : ℝ) := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.log (q : ℝ) := Real.log_le_log hsqrtpos hsq.le
    rw [Real.log_sqrt hxpos.le] at h1
    linarith
  have hlogqpos : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  -- assemble
  have hA : 0 ≤ Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) := by positivity
  have hB : 0 ≤ Real.log (q : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) := by positivity
  have hCD : Real.log x ≤ (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ) := by
    linarith
  have hLHS : (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) - x / (q.totient : ℝ) ≤
      Real.sqrt x * Real.log x := by
    have hsum' : (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) ≤
        ((N : ℝ) / (q : ℝ) + 1) * Real.log x :=
      le_trans hsum (mul_le_mul_of_nonneg_right hcard (by linarith))
    have hcomb : (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) - x / (q.totient : ℝ) ≤
        ((N : ℝ) / (q : ℝ) + 1) * Real.log x - (N : ℝ) / (q : ℝ) := by
      linarith
    have hexp : ((N : ℝ) / (q : ℝ) + 1) * Real.log x - (N : ℝ) / (q : ℝ) =
        (N : ℝ) / (q : ℝ) * (Real.log x - 1) + Real.log x := by ring
    rw [hexp] at hcomb
    have hstep : (N : ℝ) / (q : ℝ) * (Real.log x - 1) ≤ Real.sqrt x * (Real.log x - 1) :=
      mul_le_mul_of_nonneg_right hNq (by linarith)
    linarith
  have hRHS : Real.sqrt x * Real.log x ≤
      Real.sqrt x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
        Real.log (q : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)) := by
    have : Real.log x ≤ Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
        Real.log (q : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_left this hsqrtpos.le
  exact le_trans hLHS hRHS
