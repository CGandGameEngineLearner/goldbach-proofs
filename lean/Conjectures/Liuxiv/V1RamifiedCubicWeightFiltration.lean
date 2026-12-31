import Conjectures.Liuxiv.V1RamifiedCubicWeightFiltration.Approx
import Conjectures.Liuxiv.V1RamifiedCubicWeightFiltration.Bij
import Conjectures.Liuxiv.V1RamifiedCubicWeightFiltration.Fil
import Conjectures.Liuxiv.V1RamifiedCubicWeightFiltration.Root
import Conjectures.Liuxiv.V1RamifiedCubicWeightFiltration.Weight

theorem Conjectures.Liuxiv.V1RamifiedCubicWeightFiltration : (∀ (k : Type) [Field k] [CharP k 3] [IsAlgClosed k] (c : PowerSeries k),
  PowerSeries.constantCoeff c = 0 → PowerSeries.coeff 1 c ≠ 0 →
  let R := PowerSeries k
  let X := PowerSeries.X (R := k)
  let E := PowerSeries.expand (R := k) 3 (by decide)
  ∃ u : R, u ^ 3 = E c ∧ (∃ v : R, IsUnit v ∧ u = X * v) ∧
    let pack := fun a : Fin 3 → R => ∑ j, u ^ j.val * E (a j)
    Function.Bijective pack ∧
    (∀ (a : Fin 3 → R) (n : ℕ), X ^ n ∣ pack a ↔
      ∀ (j : Fin 3) (m : ℕ), 3 * m + j.val < n → PowerSeries.coeff m (a j) = 0) ∧
    ∀ (a : Fin 8 → Fin 3 → R) (d₆ d₇ : ℕ),
      let val := fun (f : R) (n : ℕ) => X ^ n ∣ f ∧ ¬ X ^ (n + 1) ∣ f
      let wt := fun w : Fin 8 → ℕ => ∏ i, pack (a i) ^ w i
      val (wt ![6,3,4,2,5,4,3,2]) (3 * d₇) →
      val (wt ![12,6,8,4,10,8,6,3]) (3 * d₆) →
      val (wt ![10,5,7,4,8,6,4,2]) (2 * d₆) →
      3 * d₇ ≤ 2 * d₆ ∧ d₆ ≤ 2 * d₇ ∧
      (∀ i : Fin 8, i.val < 6 → IsUnit (a i 0)) ∧
      val (pack (a 6)) (2 * d₆ - 3 * d₇) ∧ val (pack (a 7)) (3 * (2 * d₇ - d₆))) := by
  intro k _ _ _ c h0 h1 R X E
  obtain ⟨u,hu,v,hv,hx⟩ := Cub969.root k c h0 h1
  refine ⟨u, hu, ⟨v,hv,hx⟩, ?_⟩
  intro pack
  have hf := Cub969.fil k u v hv hx
  exact ⟨Cub969.bij k pack (by intros; simp [pack, mul_sub, Finset.sum_sub_distrib])
    hf (Cub969.approx k u v hv hx), hf, Cub969.weight k pack hf⟩
