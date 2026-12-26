import Mathlib
import Conjectures.Goldbach.AtgMovingMinorVariance

private theorem markov_dyadic_aux (g : ℕ → ℝ) (dEv : DecidablePred Even)
    (hvar : ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n →
      (∑ m ∈ @Finset.filter ℕ Even dEv (Finset.Ioc n (2 * n)), (g m) ^ 2) ≤
        (n : ℝ) ^ 3 / Real.log n) :
    ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n →
      ∀ (dCmp : DecidablePred (fun m => g m ≤ -δ * (m : ℝ))),
      δ ^ 2 * ((@Finset.filter ℕ (fun m => g m ≤ -δ * (m : ℝ)) dCmp
        (@Finset.filter ℕ Even dEv (Finset.Ioc n (2 * n)))).card : ℝ) ≤
          (n : ℝ) / Real.log n := by
  intro δ hδ
  obtain ⟨n₀, hn₀, hbound⟩ := hvar
  refine ⟨n₀, hn₀, fun n hn hev dCmp => ?_⟩
  set S := @Finset.filter ℕ Even dEv (Finset.Ioc n (2 * n))
  set T := @Finset.filter ℕ (fun m => g m ≤ -δ * (m : ℝ)) dCmp S
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (40003 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hn₀.trans hn)
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hterm : ∀ m ∈ T, δ ^ 2 * (n : ℝ) ^ 2 ≤ (g m) ^ 2 := by
    intro m hmT
    have hm_pair := (@Finset.mem_filter ℕ (fun m => g m ≤ -δ * (m : ℝ)) dCmp S m).mp hmT
    have hmS : m ∈ S := hm_pair.1
    have hgm : g m ≤ -δ * (m : ℝ) := hm_pair.2
    have hm_ioc : n < m ∧ m ≤ 2 * n :=
      Finset.mem_Ioc.mp ((@Finset.mem_filter ℕ Even dEv (Finset.Ioc n (2 * n)) m).mp hmS).1
    have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_of_lt hm_ioc.1)
    have h1 : δ * (n : ℝ) ≤ -g m := by nlinarith
    have h2 : (0 : ℝ) ≤ δ * (n : ℝ) := by positivity
    nlinarith
  have hsum1 : (T.card : ℝ) * (δ ^ 2 * (n : ℝ) ^ 2) ≤ ∑ m ∈ T, (g m) ^ 2 := by
    calc (T.card : ℝ) * (δ ^ 2 * (n : ℝ) ^ 2)
        = ∑ _m ∈ T, (δ ^ 2 * (n : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ T, (g m) ^ 2 := Finset.sum_le_sum hterm
  have hsub : T ⊆ S := fun m hm =>
    ((@Finset.mem_filter ℕ (fun m => g m ≤ -δ * (m : ℝ)) dCmp S m).mp hm).1
  have hsum2 : (∑ m ∈ T, (g m) ^ 2) ≤ ∑ m ∈ S, (g m) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => sq_nonneg (g m))
  have hsum3 : (∑ m ∈ S, (g m) ^ 2) ≤ (n : ℝ) ^ 3 / Real.log n := hbound n hn hev
  have hcomb : δ ^ 2 * (T.card : ℝ) * (n : ℝ) ^ 2 ≤ ((n : ℝ) / Real.log n) * (n : ℝ) ^ 2 := by
    have hpow : (n : ℝ) ^ 3 / Real.log n = ((n : ℝ) / Real.log n) * (n : ℝ) ^ 2 := by
      ring
    linarith
  exact le_of_mul_le_mul_right hcomb hn2_pos

theorem Conjectures.Goldbach.AtgDyadicNegativeCount : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  exact ∀ δ : ℝ, 0 < δ → Ev fun n =>
    δ^2 * ((((Finset.Ioc n (2*n)).filter Even).filter fun m => cutArc m ≤ -δ*(m:ℝ)).card:ℝ) ≤ (n:ℝ)/l n) := by
  classical
  dsimp only
  intro δ hδ
  obtain ⟨n₀, hn₀, h⟩ := markov_dyadic_aux _ _ Conjectures.Goldbach.AtgMovingMinorVariance δ hδ
  exact ⟨n₀, hn₀, fun n hn hev => h n hn hev _⟩
