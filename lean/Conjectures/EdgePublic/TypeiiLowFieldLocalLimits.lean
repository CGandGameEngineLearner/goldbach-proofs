import Mathlib

theorem Conjectures.EdgePublic.TypeiiLowFieldLocalLimits : (by
  classical
  exact (∀ (X I : Type) [TopologicalSpace X] (γ : ℝ) (k : I → ℤ)
    (cost : I → X → ℝ) (seq : ℕ → X) (μ : ℕ → ℝ) (U : Set X),
  IsOpen U → Filter.Tendsto μ Filter.atTop (nhds 0) →
  (∀ j i, (γ + μ j)*(k i : ℝ) ≤ cost i (seq j)) →
  (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∃ x, Filter.Tendsto (fun j => seq (φ (ψ j))) Filter.atTop (nhds x)) →
  (∀ φ : ℕ → ℕ, StrictMono φ → ∀ x, Filter.Tendsto (fun j => seq (φ j)) Filter.atTop (nhds x) →
    ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in Filter.atTop, cost i (seq (φ j)) ≤ cost i x + ε) →
  (∀ x, (∀ i, γ*(k i : ℝ) ≤ cost i x) → x ∈ U) →
  ∀ᶠ j in Filter.atTop, seq j ∈ U)) := by
  classical
  intro X I _ γ k cost seq μ U hU hm hcost hs ht hu
  by_contra hn
  have hf : ∃ᶠ n in Filter.atTop, seq n ∉ U := by
    simpa only [Filter.Frequently, not_not] using hn
  choose f h1 h2 using Filter.frequently_atTop.mp hf
  let φ : ℕ → ℕ := Nat.rec (f 0) (fun _ x => f (x+1))
  have hφ : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro i
    change φ i < f (φ i+1)
    exact h1 (φ i+1)
  have hnφ (i : ℕ) : seq (φ i) ∉ U := by
    cases i with
    | zero => exact h2 0
    | succ j => exact h2 (φ j+1)
  obtain ⟨ψ,hψ,x,hx⟩ := hs φ hφ
  have hxU : x ∈ U := by
    apply hu
    intro i
    by_contra! hc
    let ε := (γ * (k i:ℝ) - cost i x) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have ha := ht (φ ∘ ψ) (hφ.comp hψ) x hx i ε hε
    have hm' : Filter.Tendsto (fun j => (γ+μ (φ (ψ j))) * (k i:ℝ)) Filter.atTop
        (nhds (γ*(k i:ℝ))) := by
      have hn' := hm.comp (hφ.comp hψ).tendsto_atTop
      simpa only [Function.comp_def, add_zero] using (hn'.const_add γ).mul_const (k i:ℝ)
    have hb : γ * (k i:ℝ) ≤ cost i x + ε := le_of_tendsto hm' (ha.mono fun j hj => (hcost (φ (ψ j)) i).trans hj)
    dsimp [ε] at hb
    linarith
  obtain ⟨j,hj⟩ := (hx.eventually (hU.mem_nhds hxU)).exists
  exact hnφ (ψ j) hj