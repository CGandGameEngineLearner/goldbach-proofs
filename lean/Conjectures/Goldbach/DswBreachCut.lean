import Mathlib
import Conjectures.Goldbach.DswBreachCut.GridAssembly

theorem Conjectures.Goldbach.DswBreachCut : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p], 3 ≤ p →
    let q : ℝ := Fintype.card K
    let V := fun d : ℕ => (Finset.univ : Finset (Fin d → K)).image
      (fun a => ∑ i : Fin d, Polynomial.C (a i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun d : ℕ => (V d).image (fun x => (Polynomial.X : Polynomial K) ^ d + x)
    let upto := fun d : ℕ => (Finset.range (d + 1)).biUnion M
    let rough := fun (y : ℕ) (F : Polynomial K) => Squarefree F ∧
      ∀ P ∈ upto y, Irreducible P → ¬ P ∣ F
    let mu := fun F : Polynomial K => (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card
    let density := fun (y : ℕ) (h : Polynomial K) =>
      ∏ P ∈ (upto y).filter Irreducible, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)
    ∀ u U v W : ℝ,
    1 / 3 ≤ u → u < U → U < v → v < W → W ≤ 19 / 40 →
    W < 4 * u - 1 → 5 * W + 2 * U < 3 → 14 * u + 8 * v > 9 → u + 6 * v > 3 →
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * n⌋₊
    ∀ (a : K), a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
    h - Polynomial.C (1 - a) * Polynomial.X ^ n ∈ V n →
    let Z := fun (l r : ℝ) (F : Polynomial K) =>
      ∑ D ∈ (upto n).filter (fun D => D ∣ F ∧ l * n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) ≤ r * n),
        (if 2 * D.natDegree = n then (1 / 2 : ℂ) else 1) * mu (F / D)
    ‖∑ F ∈ M n,
      let G := Polynomial.C a * F + h
      if rough y (F * G) then Z v W F * Z u U G else 0‖ ≤
      ε * q ^ n * ((y : ℝ) + 1) ^ 2 * density y h / (n : ℝ) ^ 2) := by
  classical
  intro K _ _ p _ hp q V M upto rough mu density u U v W hu huU hUv hvW hW h1 h2 h3 h4 ε hε
  obtain ⟨k, hk, hκ⟩ := DswBreach.Grid.dsw_breach_cut_main
    K p hp u U v W hu huU hUv hvW hW h1 h2 h3 h4 ε hε
  refine ⟨k, hk, fun κ hκ0 hκlt => ?_⟩
  obtain ⟨N, hN⟩ := hκ κ hκ0 hκlt
  refine ⟨N, fun n hn a ha h hh_ne hh => ?_⟩
  have hmain := hN n hn a ha h hh_ne hh
  dsimp only at hmain ⊢
  have hM_eq : ∀ d, M d = BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswM K d := fun _ => rfl
  have hupto_eq : ∀ d, upto d = BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswUpto K d := fun d => by
    ext x; simp [upto, BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswUpto, hM_eq]
  have hZ_eq : ∀ l r F,
      (∑ D ∈ (upto n).filter (fun D => D ∣ F ∧ l * n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) ≤ r * n),
        (if 2 * D.natDegree = n then (1 / 2 : ℂ) else 1) * mu (F / D)) =
      BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswZ K n l r F := fun l r F => by
    unfold BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswZ
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext D; simp [hupto_eq]
  have hsum_eq :
      (∑ F ∈ M n,
        let G := Polynomial.C a * F + h
        if rough ⌊κ * n⌋₊ (F * G) then
          (∑ D ∈ (upto n).filter (fun D => D ∣ F ∧ v * n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) ≤ W * n),
            (if 2 * D.natDegree = n then (1 / 2 : ℂ) else 1) * mu (F / D)) *
          (∑ D ∈ (upto n).filter (fun D => D ∣ G ∧ u * n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) ≤ U * n),
            (if 2 * D.natDegree = n then (1 / 2 : ℂ) else 1) * mu (G / D))
        else 0) =
      ∑ F ∈ BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswM K n,
        let G := Polynomial.C a * F + h
        if BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswRough K ⌊κ * n⌋₊ (F * G) then
          BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswZ K n v W F *
          BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswZ K n u U G
        else 0 := by
    refine Finset.sum_congr (hM_eq n) fun F _ => ?_
    dsimp only
    have hr_iff : rough ⌊κ * n⌋₊ (F * (Polynomial.C a * F + h)) ↔
        BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswRough K ⌊κ * n⌋₊ (F * (Polynomial.C a * F + h)) := by
      unfold rough BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswRough
      simp [hupto_eq]
    by_cases hr : BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswRough K ⌊κ * n⌋₊ (F * (Polynomial.C a * F + h))
    · rw [ite_eq_left (hr_iff.mpr hr), ite_eq_left hr, hZ_eq, hZ_eq]
    · rw [ite_eq_right (fun h' => hr (hr_iff.mp h')), ite_eq_right hr]
  have hdens_eq : density ⌊κ * n⌋₊ h = BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswDensity K ⌊κ * n⌋₊ h := by
    unfold density BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswDensity
    refine Finset.prod_congr ?_ fun P _ => rfl
    ext P; simp [hupto_eq]
  rw [hsum_eq, hdens_eq]
  exact hmain
