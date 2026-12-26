import Mathlib

theorem Conjectures.MolsTen.HarrisFkgBooleanCorrelation : ∀ (n : ℕ) (f g : (Fin n → Bool) → ℝ), Monotone f → Monotone g → (∑ x, f x) * (∑ x, g x) ≤ (2 : ℝ) ^ n * ∑ x, f x * g x := by
  intro n
  induction n with
  | zero =>
      intro f g _ _
      simp [Fintype.sum_unique]
  | succ n ih =>
      intro f g hf hg
      have hsplit : ∀ h : (Fin (n + 1) → Bool) → ℝ,
          ∑ x, h x = (∑ t, h (Fin.cons false t)) + ∑ t, h (Fin.cons true t) := by
        intro h
        calc ∑ x, h x = ∑ p : Bool × (Fin n → Bool), h (Fin.cons p.1 p.2) := by
              apply Fintype.sum_equiv
                (⟨fun x => (x 0, fun i => x i.succ), fun p => Fin.cons p.1 p.2,
                  fun x => Fin.cons_self_tail x, fun p => by
                    obtain ⟨b, t⟩ := p
                    simp [Fin.cons_zero, Fin.cons_succ]⟩ :
                  (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool))
              intro x
              show h x = h (Fin.cons (x 0) (fun i => x i.succ))
              have hcons : Fin.cons (x 0) (fun i => x i.succ) = x := by
                funext i
                refine Fin.cases ?_ ?_ i <;> simp
              rw [hcons]
          _ = ∑ b : Bool, ∑ t, h (Fin.cons b t) := Fintype.sum_prod_type _
          _ = (∑ t, h (Fin.cons false t)) + ∑ t, h (Fin.cons true t) := by
              simp [add_comm]
      have hmono : ∀ (h : (Fin (n + 1) → Bool) → ℝ), Monotone h → ∀ b : Bool,
          Monotone (fun t => h (Fin.cons b t)) := by
        intro h hh b s t hst
        apply hh
        intro i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro i
          simp [hst i]
      have hdiag : ∀ b : Bool,
          (∑ t, f (Fin.cons b t)) * (∑ t, g (Fin.cons b t)) ≤
            (2 : ℝ) ^ n * ∑ t, f (Fin.cons b t) * g (Fin.cons b t) :=
        fun b => ih _ _ (hmono f hf b) (hmono g hg b)
      have hF : (∑ t, f (Fin.cons false t)) ≤ ∑ t, f (Fin.cons true t) := by
        apply Finset.sum_le_sum
        intro t _
        apply hf
        intro i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro i
          simp
      have hG : (∑ t, g (Fin.cons false t)) ≤ ∑ t, g (Fin.cons true t) := by
        apply Finset.sum_le_sum
        intro t _
        apply hg
        intro i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro i
          simp
      have hcross : 0 ≤ ((∑ t, f (Fin.cons true t)) - ∑ t, f (Fin.cons false t)) *
          ((∑ t, g (Fin.cons true t)) - ∑ t, g (Fin.cons false t)) :=
        mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr hG)
      rw [hsplit f, hsplit g, hsplit (fun x => f x * g x), pow_succ']
      have hd0 := hdiag false
      have hd1 := hdiag true
      nlinarith [hd0, hd1, hcross]
