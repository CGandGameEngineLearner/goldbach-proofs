-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.Readings.Basic

noncomputable section
namespace GaussianFoundations.Motives
open Set Function MeasureTheory ProbabilityTheory GaussianFoundations.Flag
variable {L : Lin} [World L] {ℓ : ℕ} {I J J' β : Type} [Fintype J] [Fintype J'] {α : J → Type} {α' : J' → Type}
  {k : ∀ j, (I → Fin ℓ) → α j} {k' : ∀ j, (I → Fin ℓ) → α' j} {n : J → ℕ} {n' : J' → ℕ}

theorem exists_reads [p : Fact ℓ.Prime] {k : (I → Fin ℓ) → β} (h : Finitary k)
    (e : ∀ x x', unif.real {y | k y = k x} = unif.real {y | k y = k x'}) : ∃ n, Reads k n := by
  classical
  have s := h.sum_unif (s := h.finite_range.toFinset) (by simp)
  rw [Finset.sum_eq_card_nsmul (b := unif.real {y | k y = k 0}) (by simpa using (e · 0)), nsmul_eq_mul] at s
  generalize h.finite_range.toFinset.card = N at s
  have ⟨T, d⟩ := h
  obtain ⟨n, -, rfl⟩ := (Nat.dvd_prime_pow p.out).1 <| show N ∣ ℓ ^ T.card by
    rw [unif_eq_card (dependsOn_map d (· = k 0)) 0, ← mul_assoc, inv_pow, mul_inv_eq_one₀ (by positivity), Fintype.card_fin] at s
    norm_cast at s; exact ⟨_, s.symm⟩
  exact ⟨n, h, fun x => by simpa [e x 0] using eq_inv_of_mul_eq_one_right s⟩

structure IsChart (T : Finset I) (k : ∀ j, (I → Fin ℓ) → α j) (n : J → ℕ) : Prop where
  each (j) : Reads (k j) (n j)
  all (x y) : (∀ j, k j x = k j y) ↔ EqOn x y T
  sum : ∑ j, n j = T.card

variable {T : Finset I} [Fact (1 < ℓ)]

namespace IsChart
variable (h : IsChart T k n) (R : Charts L ℓ I)
include h

theorem exists_gate_of_chart : ∃ (γ : Gate I (Fin ℓ)) (e : (Σ j, Fin (n j)) ↪ I), GateOn T γ.1 ∧ range e = T ∧
    ∀ j x y, k j x = k j y ↔ ∀ a, γ.1 x (e ⟨j, a⟩) = γ.1 y (e ⟨j, a⟩) := by
  classical
  have e : (Σ j, Fin (n j)) ≃ T := Fintype.equivOfCardEq (by simpa using h.sum)
  have f j : range (k j) ≃ (Fin (n j) → Fin ℓ) :=
    have := (h.each j).finitary.finite_range.to_subtype; (Finite.card_eq.1 ((h.each j).card_range.trans (by simp))).some
  have F j x y : (∀ a, f j ⟨_, x, rfl⟩ a = f j ⟨_, y, rfl⟩ a) ↔ k j x = k j y := funext_iff.symm.trans ((f j).injective.eq_iff.trans Subtype.ext_iff)
  have a x y : (fun a : Σ j, Fin (n j) => f a.1 ⟨_, x, rfl⟩ a.2) = (fun a => f a.1 ⟨_, y, rfl⟩ a.2) ↔ EqOn x y T := by
    simp only [funext_iff, Sigma.forall, F, h.all]
  have b (x y : I → Fin ℓ) : (fun a => x (e a)) = (fun a => y (e a)) ↔ EqOn x y T :=
    funext_iff.trans ((e.forall_congr_right (q := fun i : T => x i = y i)).trans Subtype.forall)
  obtain ⟨γ, g, E⟩ := Motives.exists_gate_of_law_eq (fun x y => (b x y).2) (fun x y => (a x y).2) fun z =>
    ((Reads.of_digits b).law (by simp [h.sum]) z).trans ((Reads.of_digits a).law (by simp [h.sum]) z).symm
  simp only [funext_iff] at E
  exact ⟨γ, e.toEmbedding.trans (.subtype _), g, (e.surjective.range_comp Subtype.val).trans (by simp), by simp [E, F]⟩

def flag (c : J → ℝ) : L.SubspaceFlag :=
  R.gate h.exists_gate_of_chart.choose⁻¹ • R.q (.embDomain h.exists_gate_of_chart.choose_spec.choose (Finsupp.equivFunOnFinite.symm fun a => c a.1))

theorem level (c : J → ℝ) (τ x y) : EqOn (h.exists_gate_of_chart.choose.1 x) (h.exists_gate_of_chart.choose.1 y)
    {i | τ ≤ (Finsupp.equivFunOnFinite.symm fun a : Σ j, Fin (n j) => c a.1).embDomain h.exists_gate_of_chart.choose_spec.choose i} ↔
      (∀ j, τ ≤ c j → k j x = k j y) ∧ ∀ i ∉ T, τ ≤ 0 → x i = y i := by
  obtain ⟨g, r, E⟩ := h.exists_gate_of_chart.choose_spec.choose_spec
  generalize h.exists_gate_of_chart.choose_spec.choose = e at *
  generalize h.exists_gate_of_chart.choose = γ at *
  have z (f : _ →₀ ℝ) {i} (m : i ∉ T) := f.embDomain_of_notMem_range e i (r ▸ m)
  refine ⟨fun H => ⟨fun j l => (E ..).2 fun a => H (by simpa), fun i m l => by simpa [g.writes _ i m] using @H i (by simpa only [mem_ofPred, z _ m])⟩, fun H i l => ?_⟩
  by_cases m : i ∈ T
  · obtain ⟨⟨j, a⟩, rfl⟩ := r.ge m; exact (E ..).1 (H.1 j (by simpa using l)) a
  · simpa [g.writes _ i m] using H.2 i m (l.out.trans_eq (z _ m))

end IsChart
end GaussianFoundations.Motives
