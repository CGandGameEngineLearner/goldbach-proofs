import Mathlib
import Conjectures.Bsd.ClosureShaAvSfFixV1

theorem Conjectures.Bsd.ShaAvSfTerminalTailV2 : (Conjectures.Bsd.ShaAvSfFixV1.TermAsm.SfTerminalTailFixed) := by
  intro n k X _ τ d r s x H S P hd hτ hr hxH
  have hcross : ∀ a b : X, dist a b ≤ τ →
      P.pairFn x a - P.pairFn x b - (P.pairFn H a - P.pairFn H b) ≤ r * Real.sqrt d * τ := by
    intro a b hab
    have h1 := (le_abs_self _).trans (P.cross_le x H a b)
    have h2 : dist a b ≤ Real.sqrt d * τ :=
      (P.proj_dist_le a b).trans (mul_le_mul_of_nonneg_left hab (Real.sqrt_nonneg d))
    calc P.pairFn x a - P.pairFn x b - (P.pairFn H a - P.pairFn H b)
        ≤ dist x H * dist a b := h1
      _ ≤ r * (Real.sqrt d * τ) :=
          mul_le_mul hxH h2 dist_nonneg hr
      _ = r * Real.sqrt d * τ := by ring
  have hstep : ∀ (j : Fin n) (i : Fin k),
      P.pairFn x (s.D j i.castSucc) - P.pairFn x (s.D j i.succ) ≤
        Conjectures.Bsd.ShaAvImpossibleV1.Terminal.width * (∑ b : Bool, P.bill (j, i) b) +
          2 * (r * Real.sqrt d * τ) := by
    intro j i
    have hinv := P.step_inv j i
    have hc1 := hcross (s.D j i.castSucc) (s.C j i.castSucc) (s.tail_le j i.castSucc)
    have hc2 := hcross (s.C j i.succ) (s.D j i.succ) (by rw [dist_comm]; exact s.tail_le j i.succ)
    have ht := P.step_trim j i
    linarith
  refine ⟨hstep, ?_⟩
  have htel : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ),
      ∑ i : Fin m, (f i.castSucc - f i.succ) = f 0 - f (Fin.last m) := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hsub := ih (fun i => f i.castSucc)
      simp only [Fin.castSucc_zero, Fin.succ_castSucc] at hsub ⊢
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
      rw [hsub, hlast]
      ring
  have hround : ∀ j : Fin n,
      P.pairFn x S - Conjectures.Bsd.ShaAvImpossibleV1.Terminal.width *
          (∑ i : Fin k, ∑ b : Bool, P.bill (j, i) b) ≤
        P.pairFn x (s.T j.succ) - P.pairFn x (s.T j.castSucc) +
          (k : ℝ) * (2 * (r * Real.sqrt d * τ)) := by
    intro j
    have hsum : ∑ i : Fin k, (P.pairFn x (s.D j i.castSucc) - P.pairFn x (s.D j i.succ)) ≤
        ∑ i : Fin k, (Conjectures.Bsd.ShaAvImpossibleV1.Terminal.width *
            (∑ b : Bool, P.bill (j, i) b) + 2 * (r * Real.sqrt d * τ)) :=
      Finset.sum_le_sum fun i _ => hstep j i
    rw [htel (fun i => P.pairFn x (s.D j i)), s.start j] at hsum
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have hren := P.renew_bound j
    linarith
  have hall : ∑ j : Fin n, (P.pairFn x S - Conjectures.Bsd.ShaAvImpossibleV1.Terminal.width *
          (∑ i : Fin k, ∑ b : Bool, P.bill (j, i) b)) ≤
      ∑ j : Fin n, (P.pairFn x (s.T j.succ) - P.pairFn x (s.T j.castSucc) +
          (k : ℝ) * (2 * (r * Real.sqrt d * τ))) :=
    Finset.sum_le_sum fun j _ => hround j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hall
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hall
  have htelT : ∑ j : Fin n, (P.pairFn x (s.T j.succ) - P.pairFn x (s.T j.castSucc)) =
      P.pairFn x (s.T (Fin.last n)) - P.pairFn x (s.T 0) := by
    have := htel (fun j => -(P.pairFn x (s.T j)))
    simp only [sub_neg_eq_add] at this
    simpa [sub_eq_add_neg, add_comm] using this
  have hprod : ∑ j : Fin n, ∑ i : Fin k, ∑ b : Bool, P.bill (j, i) b =
      ∑ st : Conjectures.Bsd.ShaAvImpossibleV1.Terminal.Step n k, ∑ b : Bool, P.bill st b := by
    rw [← Fintype.sum_prod_type']
  rw [htelT, hprod] at hall
  have hspan : P.pairFn x (s.T (Fin.last n)) - P.pairFn x (s.T 0) -
        (P.pairFn H (s.T (Fin.last n)) - P.pairFn H (s.T 0)) ≤
      r * Real.sqrt d * Real.sqrt n := by
    have h1 := (le_abs_self _).trans (P.cross_le x H (s.T (Fin.last n)) (s.T 0))
    have h2 : dist (s.T (Fin.last n)) (s.T 0) ≤ Real.sqrt d * Real.sqrt n :=
      (P.proj_dist_le _ _).trans (mul_le_mul_of_nonneg_left s.span (Real.sqrt_nonneg d))
    calc P.pairFn x (s.T (Fin.last n)) - P.pairFn x (s.T 0) -
            (P.pairFn H (s.T (Fin.last n)) - P.pairFn H (s.T 0))
        ≤ dist x H * dist (s.T (Fin.last n)) (s.T 0) := h1
      _ ≤ r * (Real.sqrt d * Real.sqrt n) :=
          mul_le_mul hxH h2 dist_nonneg hr
      _ = r * Real.sqrt d * Real.sqrt n := by ring
  linarith
