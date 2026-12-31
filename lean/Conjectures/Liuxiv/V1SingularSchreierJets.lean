import Conjectures.Liuxiv.V1SingularSchreierJets.Count
import Conjectures.Liuxiv.V1SingularSchreierJets.Action

open PowerSeries SJet

theorem Conjectures.Liuxiv.V1SingularSchreierJets : (∀ (k : Type) [Field k] [Fintype k] [CharP k 2] (n e : ℕ)
  (h : PowerSeries k) (a : k),
  PowerSeries.coeff 1 h ≠ 0 → (∀ b : k, b ^ 2 + b ≠ a) →
  let R := PowerSeries k
  let t := PowerSeries.X (R := k)
  let d := min e (n / 2)
  let B := (Fin d → k) × Fin (if 2 * e < n then 2 else 1)
  let jet := fun {m : ℕ} (b : Fin m → k) =>
    ∑ i, PowerSeries.C (b i) * t ^ i.val
  let rep := fun p : B =>
    (h - PowerSeries.C (PowerSeries.constantCoeff h)) * (jet p.1) ^ 2 +
      t ^ (2 * e) * PowerSeries.C ((p.2.val : k) * a)
  let rel := fun u v : R => ∃ y : R, t ^ n ∣ u - v - (y ^ 2 + t ^ e * y)
  (∀ u : R, ∃! p : (Fin ((n + 1) / 2) → k) × (Fin (n / 2) → k),
    t ^ n ∣ u - ((jet p.1) ^ 2 + h * (jet p.2) ^ 2)) ∧
  (∀ u : R, ∃! p : B, rel u (rep p)) ∧
  ∀ u : R, Nat.card {b : Fin n → k //
    rel u (jet b)} *
    (Fintype.card k ^ d * (if 2 * e < n then 2 else 1)) = Fintype.card k ^ n) := by
  classical
  intro k _ _ _ n e h a hh ha
  let H := h - C (constantCoeff h)
  have hh' : coeff 1 H ≠ 0 := by simpa [H] using hh
  have h0 : constantCoeff H = 0 := by simp [H]
  have main := count (action k n e) (fun p => cut n (R n e H a p))
    (separate n e H a hh' h0 ha) (ker_bound k n e)
  refine ⟨coords n h hh, ?_, ?_⟩
  · intro u
    change ∃! p : Params k n e, ∃ y, X^n ∣ u - R n e H a p - S e y
    simp only [rel_iff]
    exact main.1 (cut n u)
  · intro u
    change Nat.card {b : Fin n → k // ∃ y, X^n ∣ u - jet b - S e y} *
      (Fintype.card k ^ D n e * T n e) = Fintype.card k ^ n
    simp only [rel_iff, cut_jet]
    have hcount := main.2 (cut n u)
    have hB : Nat.card (Params k n e) = Fintype.card k ^ D n e * T n e := by
      simp only [Params,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    have hJ : Nat.card (Fin n → k) = Fintype.card k ^ n := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]
    rw [hB,hJ] at hcount
    exact hcount


