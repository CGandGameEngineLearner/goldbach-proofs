import Mathlib
import Conjectures.TwinPrimes.PowerCount
import Conjectures.TwinPrimes.SharpWindowContamination

/-!
The higher prime power contribution to the dyadic von Mangoldt twin correlation is `o(X)`.

Route: a surviving index `n` in `(X, 2X]` that is not a twin prime has a proper prime power at
one end; the count of proper prime powers up to `Y = 2X+2` is `O(√Y log(2+Y))` (accepted
`Conjectures.TwinPrimes.PowerCount`), and each end carries at most `log (2+Y)`, so the whole sum
is `O(log(2+X)^3 √X)`, which is eventually below `x1 * X`.
The splitting device (`sum_union_le_of_nonneg`) is adapted from the accepted
`Conjectures.TwinPrimes.SharpWindowContamination`.
-/

namespace Conjectures.Cuts.Task41287dcb348940361406fd06_aux

/-- Summing over a union costs at most the sum over the two parts.  Adapted from the accepted
`Conjectures.TwinPrimes.SharpWindowContamination`. -/
lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) : (s ∪ t).sum f ≤ s.sum f + t.sum f := by
  have hsub : s ⊆ s ∪ t := Finset.subset_union_left
  have hsplit := Finset.sum_sdiff (f := f) hsub
  have hle : ((s ∪ t) \ s).sum f ≤ t.sum f := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => hf x)
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rcases hx with ⟨hx1, hx2⟩
    rcases Finset.mem_union.mp hx1 with h | h
    · exact absurd h hx2
    · exact h
  linarith

/-- The dyadic window contamination is `O(log(2+X)^3 √X)`. -/
lemma dyadic_contamination (C : ℝ) (hCpos : 0 < C)
    (hPP : ∀ Y : ℕ, 2 ≤ Y →
      (((Finset.range (Y+1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ)
        ≤ C * Real.sqrt Y * Real.log (2+(Y:ℝ)))
    (X : ℕ) (hX : 2 ≤ X) :
    (∑ n ∈ Finset.Ioc X (2*X) with ¬(Nat.Prime n ∧ Nat.Prime (n+2)),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n+2))
      ≤ 32 * C * Real.log (2+(X:ℝ))^3 * Real.sqrt (X:ℝ) := by
  set Λ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
  set Y : ℕ := 2*X+2 with hYdef
  have hY2 : 2 ≤ Y := by simp only [hYdef]; omega
  set L : ℝ := Real.log (2 + (Y:ℝ)) with hLdef
  have hLpos : 0 < L := by
    rw [hLdef]
    apply Real.log_pos
    have : (0:ℝ) ≤ (Y:ℝ) := Nat.cast_nonneg Y
    linarith
  set PP : Finset ℕ := (Finset.range (Y+1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) with hPPdef
  have hPPcard : (PP.card : ℝ) ≤ C * Real.sqrt (Y:ℝ) * L := by
    have h := hPP Y hY2
    rw [hPPdef, hLdef]
    exact h
  have hXpos : (0:ℝ) < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  set W : Finset ℕ := Finset.Ioc X (2*X) with hWdef
  have hWn : ∀ n ∈ W, n ≤ 2*X := fun n hn => (Finset.mem_Ioc.mp hn).2
  have hWn' : ∀ n ∈ W, X < n := fun n hn => (Finset.mem_Ioc.mp hn).1
  have hΛn : ∀ n, Λ n ≤ Real.log (n:ℝ) := fun n => ArithmeticFunction.vonMangoldt_le_log
  have hΛnn : ∀ n, 0 ≤ Λ n := fun n => ArithmeticFunction.vonMangoldt_nonneg
  have hL1 : ∀ n ∈ W, Λ n ≤ L := by
    intro n hn
    have hnpos : (0:ℝ) < (n:ℝ) := by
      have := hWn' n hn
      exact_mod_cast (show 0 < n by omega)
    have h1 : Λ n ≤ Real.log (n:ℝ) := hΛn n
    have h2 : Real.log (n:ℝ) ≤ L := by
      rw [hLdef]
      apply Real.log_le_log hnpos
      have hn2x : (n:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hWn n hn
      simp only [hYdef]
      push_cast
      linarith
    linarith
  have hL2 : ∀ n ∈ W, Λ (n+2) ≤ L := by
    intro n hn
    have hnpos : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
    have h1 : Λ (n+2) ≤ Real.log ((n+2 : ℕ) : ℝ) := hΛn (n+2)
    have h2 : Real.log ((n+2 : ℕ) : ℝ) ≤ L := by
      rw [hLdef]
      apply Real.log_le_log hnpos
      have hn2x : (n:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hWn n hn
      simp only [hYdef]
      push_cast
      linarith
    linarith
  -- the bad set
  set B : Finset ℕ := W.filter (fun n => ¬ (Nat.Prime n ∧ Nat.Prime (n+2))) with hBdef
  have hsum : (∑ n ∈ Finset.Ioc X (2*X) with ¬(Nat.Prime n ∧ Nat.Prime (n+2)),
        Λ n * Λ (n+2)) = B.sum (fun n => Λ n * Λ (n+2)) := by
    rw [hBdef, hWdef, Finset.sum_filter]
  have hBmem : ∀ n ∈ B, n ∈ W := fun n hn => (Finset.mem_filter.mp hn).1
  have hBbad : ∀ n ∈ B, ¬ (Nat.Prime n ∧ Nat.Prime (n+2)) :=
    fun n hn => (Finset.mem_filter.mp hn).2
  have hsplit : B.sum (fun n => Λ n * Λ (n+2))
      ≤ (B.filter (fun n => ¬ n.Prime)).sum (fun n => Λ n * Λ (n+2))
        + (B.filter (fun n => ¬ (n+2).Prime)).sum (fun n => Λ n * Λ (n+2)) := by
    have hcover : B ⊆ B.filter (fun n => ¬ n.Prime) ∪ B.filter (fun n => ¬ (n+2).Prime) := by
      intro n hn
      rcases not_and_or.mp (hBbad n hn) with h | h
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hn, h⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hn, h⟩))
    have h1 : B.sum (fun n => Λ n * Λ (n+2))
        ≤ (B.filter (fun n => ¬ n.Prime) ∪ B.filter (fun n => ¬ (n+2).Prime)).sum
            (fun n => Λ n * Λ (n+2)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover (fun n _ _ => by positivity)
    have h2 := sum_union_le_of_nonneg (B.filter (fun n => ¬ n.Prime))
      (B.filter (fun n => ¬ (n+2).Prime)) (fun n => Λ n * Λ (n+2)) (fun n => by positivity)
    linarith
  -- left end
  have hB1 : (B.filter (fun n => ¬ n.Prime)).sum (fun n => Λ n * Λ (n+2))
      ≤ L^2 * (PP.card : ℝ) := by
    have hstep1 : (B.filter (fun n => ¬ n.Prime)).sum (fun n => Λ n * Λ (n+2))
        ≤ (B.filter (fun n => ¬ n.Prime)).sum (fun n => Λ n * L) := by
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left (hL2 n (hBmem n (Finset.mem_filter.mp hn).1)) (hΛnn n)
    have hstep2 : (B.filter (fun n => ¬ n.Prime)).sum (fun n => Λ n)
        ≤ L * (PP.card : ℝ) := by
      set S1 : Finset ℕ := (B.filter (fun n => ¬ n.Prime)).filter (fun n => n ∈ PP) with hS1def
      have hS1PP : S1 ⊆ PP := fun n hn => (Finset.mem_filter.mp hn).2
      have hS1W : ∀ n ∈ S1, n ∈ W := by
        intro n hn
        exact hBmem n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      have heq : (B.filter (fun n => ¬ n.Prime)).sum (fun n => Λ n)
          = S1.sum (fun n => Λ n) := by
        conv_rhs => rw [hS1def, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n hn
        by_cases h : n ∈ PP
        · simp [h]
        · have hz : Λ n = 0 := by
            by_contra hne
            have his : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne
            have hnW : n ∈ W := hBmem n (Finset.mem_filter.mp hn).1
            have hnnotprime : ¬ n.Prime := (Finset.mem_filter.mp hn).2
            have hnY : n ≤ Y := by have := hWn n hnW; simp only [hYdef]; omega
            have hmem : n ∈ PP := by
              rw [hPPdef]
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), his, hnnotprime⟩
            exact h hmem
          simp [h, hz]
      rw [heq]
      calc S1.sum (fun n => Λ n)
          ≤ S1.sum (fun _ => L) := by
            apply Finset.sum_le_sum
            intro n hn
            exact hL1 n (hS1W n hn)
        _ = L * (S1.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ L * (PP.card : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hLpos)
            exact_mod_cast Finset.card_le_card hS1PP
    calc (B.filter (fun n => ¬ n.Prime)).sum (fun n => Λ n * Λ (n+2))
        ≤ (B.filter (fun n => ¬ n.Prime)).sum (fun n => Λ n * L) := hstep1
      _ = L * (B.filter (fun n => ¬ n.Prime)).sum (fun n => Λ n) := by
            rw [← Finset.sum_mul]
            ring
      _ ≤ L * (L * (PP.card : ℝ)) := by
            apply mul_le_mul_of_nonneg_left hstep2 (le_of_lt hLpos)
      _ = L^2 * (PP.card : ℝ) := by ring
  -- right end
  have hB2 : (B.filter (fun n => ¬ (n+2).Prime)).sum (fun n => Λ n * Λ (n+2))
      ≤ L^2 * (PP.card : ℝ) := by
    have hstep1 : (B.filter (fun n => ¬ (n+2).Prime)).sum (fun n => Λ n * Λ (n+2))
        ≤ (B.filter (fun n => ¬ (n+2).Prime)).sum (fun n => L * Λ (n+2)) := by
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_right (hL1 n (hBmem n (Finset.mem_filter.mp hn).1)) (hΛnn (n+2))
    have hstep2 : (B.filter (fun n => ¬ (n+2).Prime)).sum (fun n => Λ (n+2))
        ≤ L * (PP.card : ℝ) := by
      set S2 : Finset ℕ := (B.filter (fun n => ¬ (n+2).Prime)).filter (fun n => Λ (n+2) ≠ 0)
        with hS2def
      have hS2W : ∀ n ∈ S2, n ∈ W := by
        intro n hn
        exact hBmem n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      have hS2nn : ∀ n ∈ S2, ¬ (n+2).Prime := by
        intro n hn
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
      have hmaps : Set.MapsTo (fun n : ℕ => n + 2) (S2 : Set ℕ) (PP : Set ℕ) := by
        intro n hn
        have hnW : n ∈ W := hS2W n hn
        have hne : Λ (n+2) ≠ 0 := (Finset.mem_filter.mp hn).2
        have his : IsPrimePow (n+2) := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne
        have hnY : n + 2 ≤ Y := by have := hWn n hnW; simp only [hYdef]; omega
        rw [hPPdef]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hnY), his,
          hS2nn n hn⟩
      have hinj : (S2 : Set ℕ).InjOn (fun n : ℕ => n + 2) := by
        intro a _ b _ h
        have h' : a + 2 = b + 2 := h
        omega
      have hcard : S2.card ≤ PP.card := Finset.card_le_card_of_injOn _ hmaps hinj
      have heq : (B.filter (fun n => ¬ (n+2).Prime)).sum (fun n => Λ (n+2))
          = S2.sum (fun n => Λ (n+2)) := by
        conv_rhs => rw [hS2def, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n hn
        by_cases h : Λ (n+2) = 0
        · simp [h]
        · simp [h]
      rw [heq]
      calc S2.sum (fun n => Λ (n+2))
          ≤ S2.sum (fun _ => L) := by
            apply Finset.sum_le_sum
            intro n hn
            exact hL2 n (hS2W n hn)
        _ = L * (S2.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ L * (PP.card : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hLpos)
            exact_mod_cast hcard
    calc (B.filter (fun n => ¬ (n+2).Prime)).sum (fun n => Λ n * Λ (n+2))
        ≤ (B.filter (fun n => ¬ (n+2).Prime)).sum (fun n => L * Λ (n+2)) := hstep1
      _ = L * (B.filter (fun n => ¬ (n+2).Prime)).sum (fun n => Λ (n+2)) := by
            rw [Finset.mul_sum]
      _ ≤ L * (L * (PP.card : ℝ)) := by
            apply mul_le_mul_of_nonneg_left hstep2 (le_of_lt hLpos)
      _ = L^2 * (PP.card : ℝ) := by ring
  -- total
  have hbads : B.sum (fun n => Λ n * Λ (n+2))
      ≤ 2 * C * L^3 * Real.sqrt (Y:ℝ) := by
    have h1 : B.sum (fun n => Λ n * Λ (n+2)) ≤ 2 * L^2 * (PP.card : ℝ) := by linarith
    calc B.sum (fun n => Λ n * Λ (n+2))
        ≤ 2 * L^2 * (PP.card : ℝ) := h1
      _ ≤ 2 * L^2 * (C * Real.sqrt (Y:ℝ) * L) := by
            apply mul_le_mul_of_nonneg_left hPPcard (by positivity)
      _ = 2 * C * L^3 * Real.sqrt (Y:ℝ) := by ring
  -- arithmetic: pass from `Y` to `X`
  have hXr : (2:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX
  have hYle : (Y:ℝ) ≤ 4*(X:ℝ) := by
    simp only [hYdef]
    push_cast
    linarith
  have hsqrtY : Real.sqrt (Y:ℝ) ≤ 2*Real.sqrt (X:ℝ) := by
    calc Real.sqrt (Y:ℝ) ≤ Real.sqrt (4*(X:ℝ)) := Real.sqrt_le_sqrt hYle
      _ = 2 * Real.sqrt (X:ℝ) := by
          rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
          norm_num
  have hLle : L ≤ 2 * Real.log (2+(X:ℝ)) := by
    rw [hLdef]
    have hle : 2 + (Y:ℝ) ≤ (2+(X:ℝ))^2 := by
      simp only [hYdef]
      push_cast
      nlinarith
    calc Real.log (2 + (Y:ℝ)) ≤ Real.log ((2+(X:ℝ))^2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (2+(X:ℝ)) := by rw [Real.log_pow]; norm_num
  have hfinal : 2 * C * L^3 * Real.sqrt (Y:ℝ)
      ≤ 32 * C * Real.log (2+(X:ℝ))^3 * Real.sqrt (X:ℝ) := by
    have h2log : 0 ≤ 2 * Real.log (2+(X:ℝ)) :=
      mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [(Nat.cast_nonneg X : (0:ℝ) ≤ (X:ℝ))]))
    have hstep : 2 * C * L^3 * Real.sqrt (Y:ℝ)
        ≤ 2 * C * (2*Real.log (2+(X:ℝ)))^3 * (2*Real.sqrt (X:ℝ)) := by
      have ha : L^3 ≤ (2*Real.log (2+(X:ℝ)))^3 :=
        pow_le_pow_left₀ (le_of_lt hLpos) hLle 3
      have hb : 2 * C * L^3 ≤ 2 * C * (2*Real.log (2+(X:ℝ)))^3 :=
        mul_le_mul_of_nonneg_left ha (mul_nonneg (by norm_num) (le_of_lt hCpos))
      exact mul_le_mul hb hsqrtY (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hCpos)) (pow_nonneg h2log 3))
    calc 2 * C * L^3 * Real.sqrt (Y:ℝ)
        ≤ 2 * C * (2*Real.log (2+(X:ℝ)))^3 * (2*Real.sqrt (X:ℝ)) := hstep
      _ = 32 * C * Real.log (2+(X:ℝ))^3 * Real.sqrt (X:ℝ) := by ring
  rw [hsum]
  exact le_trans hbads hfinal

/-- Any fixed multiple of `log(2+X)^3 √X` is eventually absorbed by `x1 * X`.  Write
`Z = X^{1/8}` (three nested square roots, so `Z^8 = X` and `Z^4 = √X`); for `X ≥ 4`,
`log(2+X) ≤ 2 log X = 16 log Z ≤ 16 Z`, so it suffices that `Z ≥ 131072 C / x1`. -/
lemma growth (x1 C : ℝ) (hx1 : 0 < x1) (hC : 0 < C) :
    ∃ x3 : ℕ, ∀ x4 : ℕ, x3 ≤ x4 →
      32 * C * Real.log (2+(x4:ℝ))^3 * Real.sqrt (x4:ℝ) ≤ x1 * (x4:ℝ) := by
  set A : ℝ := 131072 * C / x1 with hAdef
  have hA : 0 ≤ A := by positivity
  obtain ⟨x3, hx3⟩ := exists_nat_ge (max 4 (A ^ 8))
  refine ⟨x3, fun x4 hx4 => ?_⟩
  have hx3x4 : (x3:ℝ) ≤ (x4:ℝ) := by exact_mod_cast hx4
  have hX4 : (4:ℝ) ≤ (x4:ℝ) := le_trans (le_max_left _ _) (le_trans hx3 hx3x4)
  have hXA : A ^ 8 ≤ (x4:ℝ) := le_trans (le_max_right _ _) (le_trans hx3 hx3x4)
  have hX0 : (0:ℝ) ≤ (x4:ℝ) := by positivity
  set X : ℝ := (x4:ℝ)
  set Z : ℝ := Real.sqrt (Real.sqrt (Real.sqrt X))
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  have hZ2 : Z ^ 2 = Real.sqrt (Real.sqrt X) := by
    rw [sq]; exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hZ4 : Z ^ 4 = Real.sqrt X := by
    calc Z ^ 4 = (Z ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (Real.sqrt X)) ^ 2 := by rw [hZ2]
      _ = Real.sqrt X := by rw [sq]; exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hZ8 : Z ^ 8 = X := by
    calc Z ^ 8 = (Z ^ 4) ^ 2 := by ring
      _ = (Real.sqrt X) ^ 2 := by rw [hZ4]
      _ = X := by rw [sq]; exact Real.mul_self_sqrt hX0
  have hZpos : 0 < Z := by
    by_contra h
    have hle : Z ≤ 0 := le_of_not_gt h
    have hz : Z = 0 := le_antisymm hle hZ0
    have h0 : Z ^ 8 = 0 := by rw [hz]; ring
    linarith [hZ8]
  have hZA : A ≤ Z := by
    have hstep : Real.sqrt (A ^ 8) ≤ Real.sqrt X := Real.sqrt_le_sqrt hXA
    have hstep2 : Real.sqrt (Real.sqrt (A ^ 8)) ≤ Real.sqrt (Real.sqrt X) :=
      Real.sqrt_le_sqrt hstep
    have hstep3 : Real.sqrt (Real.sqrt (Real.sqrt (A ^ 8))) ≤ Z :=
      Real.sqrt_le_sqrt hstep2
    have e1 : Real.sqrt (A ^ 8) = A ^ 4 := by
      have h : A ^ 8 = (A ^ 4) ^ 2 := by ring
      rw [h, Real.sqrt_sq (by positivity)]
    have e2 : Real.sqrt (A ^ 4) = A ^ 2 := by
      have h : A ^ 4 = (A ^ 2) ^ 2 := by ring
      rw [h, Real.sqrt_sq (by positivity)]
    have e3 : Real.sqrt (A ^ 2) = A := Real.sqrt_sq hA
    rw [e1, e2, e3] at hstep3
    exact hstep3
  have hx1A : 131072 * C ≤ x1 * Z := by
    have h1 : x1 * A ≤ x1 * Z := mul_le_mul_of_nonneg_left hZA (le_of_lt hx1)
    have h2 : x1 * A = 131072 * C := by
      rw [hAdef]
      field_simp
    linarith
  have hlogZ : Real.log Z ≤ Z := le_trans (Real.log_le_sub_one_of_pos hZpos) (by linarith)
  have hlogX : Real.log X ≤ 8 * Z := by
    calc Real.log X = Real.log (Z ^ 8) := by rw [hZ8]
      _ = 8 * Real.log Z := Real.log_pow Z 8
      _ ≤ 8 * Z := by gcongr
  have hlog2 : Real.log (2 + X) ≤ 16 * Z := by
    have hle : 2 + X ≤ X ^ 2 := by nlinarith
    calc Real.log (2 + X) ≤ Real.log (X ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log X := Real.log_pow X 2
      _ ≤ 16 * Z := by linarith
  have hlog2nn : 0 ≤ Real.log (2 + X) := Real.log_nonneg (by linarith)
  have hlog3 : Real.log (2 + X)^3 ≤ (16 * Z)^3 := pow_le_pow_left₀ hlog2nn hlog2 3
  have hmain : 32 * C * Real.log (2 + X)^3 * Real.sqrt X ≤ x1 * X := by
    calc 32 * C * Real.log (2 + X)^3 * Real.sqrt X
        = 32 * C * Real.log (2 + X)^3 * Z ^ 4 := by rw [hZ4]
      _ ≤ 32 * C * (16 * Z)^3 * Z ^ 4 := by
          have h : 32 * C * Real.log (2 + X)^3 ≤ 32 * C * (16 * Z)^3 :=
            mul_le_mul_of_nonneg_left hlog3 (by positivity)
          exact mul_le_mul_of_nonneg_right h (by positivity)
      _ = 131072 * C * Z ^ 7 := by ring
      _ ≤ x1 * Z * Z ^ 7 := mul_le_mul_of_nonneg_right hx1A (by positivity)
      _ = x1 * Z ^ 8 := by ring
      _ = x1 * X := by rw [hZ8]
  exact hmain

end Conjectures.Cuts.Task41287dcb348940361406fd06_aux

theorem Conjectures.Cuts.Task41287dcb348940361406fd06 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 →
      ∑ x6 ∈ Finset.Ioc x4 ((2 : ℕ) * x4) with ¬(Nat.Prime x6 ∧ Nat.Prime (x6 + (2 : ℕ))),
        ArithmeticFunction.vonMangoldt x6 * ArithmeticFunction.vonMangoldt (x6 + (2 : ℕ)) ≤
          x1 * ↑x4 := by
  intro x1 hx1
  obtain ⟨C, hCpos, hC⟩ := Conjectures.TwinPrimes.PowerCount
  obtain ⟨x3, hx3⟩ := Conjectures.Cuts.Task41287dcb348940361406fd06_aux.growth x1 C hx1 hCpos
  refine ⟨max x3 2, fun x4 hx4 => ?_⟩
  have hx4x3 : x3 ≤ x4 := le_trans (le_max_left _ _) hx4
  have hx42 : 2 ≤ x4 := le_trans (le_max_right _ _) hx4
  have h1 := Conjectures.Cuts.Task41287dcb348940361406fd06_aux.dyadic_contamination C hCpos hC x4 hx42
  have h2 := hx3 x4 hx4x3
  exact le_trans h1 h2
