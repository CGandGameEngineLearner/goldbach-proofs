import Mathlib

open Finset

local notation "PrimeWeight" =>
  (fun p : ℕ => ite (Nat.Prime p) (Real.log (p : ℝ)) 0)

local notation "SparseWeight" =>
  (fun (g : ℝ) (p : ℕ) => @ite ℝ
    (Nat.Prime p ∧ (∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1 / g)⌋₊ = p))
    (Classical.propDecidable _) ((p : ℝ) ^ (1 - g) * Real.log (p : ℝ) / g) 0)

local notation "WeightError" =>
  (fun (g : ℝ) (p : ℕ) => SparseWeight g p - PrimeWeight p)

local notation "Singular" =>
  (fun n : ℕ =>
    2 * (∏' l : ℕ, ite (Nat.Prime l ∧ 2 < l) (1 - 1 / ((l : ℝ) - 1) ^ 2) 1) *
      ∏ l ∈ Finset.filter (fun l => 2 < l) (Nat.primeFactors n),
        ((l : ℝ) - 1) / ((l : ℝ) - 2))

local notation "Convolution" =>
  (fun (f g : ℕ → ℝ) (n : ℕ) =>
    ∑ p ∈ Finset.range (n + 1), f p * g (n - p))

local notation "Exceptions" =>
  (fun (s f : ℕ → ℝ) (ε : ℝ) (X : ℕ) =>
    @Finset.filter ℕ (fun n => Even n ∧ ε * s n * (n : ℝ) < |f n|)
      (Classical.decPred _) (Finset.Icc 4 X))

set_option quotPrecheck false in
local notation "Fits" =>
  (fun (s f : ℕ → ℝ) => ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (Finset.card (Exceptions s f ε X) : ℝ) ≤ ε * (X : ℝ))

private theorem addFits {s f g : ℕ → ℝ} (hf : Fits s f) (hg : Fits s g) :
    Fits s (fun n => f n + g n) := by
  classical
  intro ε hε
  let η : ℝ := ε / 2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨Nf, hf⟩ := hf η hη
  obtain ⟨Ng, hg⟩ := hg η hη
  refine ⟨max Nf Ng, ?_⟩
  intro X hX
  let A := Exceptions s f η X
  let B := Exceptions s g η X
  let E := Exceptions s (fun n => f n + g n) ε X
  have hsub : E ⊆ A ∪ B := by
    intro n hn
    obtain ⟨hnX, hnEven, hnBad⟩ := (@mem_filter ℕ _ (Classical.decPred _) _ _).mp hn
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    have h₁ : |f n| ≤ η * s n * (n : ℝ) :=
      le_of_not_gt fun h => hnot.1 ((@mem_filter ℕ _ (Classical.decPred _) _ _).mpr ⟨hnX, hnEven, h⟩)
    have h₂ : |g n| ≤ η * s n * (n : ℝ) :=
      le_of_not_gt fun h => hnot.2 ((@mem_filter ℕ _ (Classical.decPred _) _ _).mpr ⟨hnX, hnEven, h⟩)
    have hgood : |f n + g n| ≤ ε * s n * (n : ℝ) := calc
      _ ≤ |f n| + |g n| := abs_add_le _ _
      _ ≤ η * s n * (n : ℝ) + η * s n * (n : ℝ) := add_le_add h₁ h₂
      _ = _ := by dsimp [η]; ring
    exact (not_lt_of_ge hgood) hnBad
  have hc : E.card ≤ A.card + B.card :=
    (card_le_card hsub).trans (card_union_le A B)
  change (E.card : ℝ) ≤ ε * (X : ℝ)
  calc
    _ ≤ (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hc
    _ ≤ η * (X : ℝ) + η * (X : ℝ) :=
      add_le_add (hf X ((le_max_left _ _).trans hX)) (hg X ((le_max_right _ _).trans hX))
    _ = _ := by dsimp [η]; ring

private theorem convolution_comm (f g : ℕ → ℝ) (n : ℕ) :
    Convolution f g n = Convolution g f n := by
  change (∑ p ∈ range (n + 1), f p * g (n - p)) =
    ∑ p ∈ range (n + 1), g p * f (n - p)
  refine sum_nbij' (fun p => n - p) (fun p => n - p) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_range.mpr (by omega)
  · intro p hp
    exact mem_range.mpr (by omega)
  · intro p hp
    have hp' := mem_range.mp hp
    omega
  · intro p hp
    have hp' := mem_range.mp hp
    omega
  · intro p hp
    have hp' := mem_range.mp hp
    rw [show n - (n - p) = p by omega, mul_comm]

private theorem expandErrors (u v : ℝ) (n : ℕ) :
    ((Convolution PrimeWeight PrimeWeight n - Singular n * (n : ℝ)) +
      Convolution (WeightError u) PrimeWeight n) +
    (Convolution (WeightError v) PrimeWeight n +
      Convolution (WeightError u) (WeightError v) n) =
    Convolution (SparseWeight u) (SparseWeight v) n - Singular n * (n : ℝ) := by
  rw [convolution_comm (WeightError v) PrimeWeight n]
  have hconv : Convolution (SparseWeight u) (SparseWeight v) n =
      Convolution PrimeWeight PrimeWeight n +
        Convolution (WeightError u) PrimeWeight n +
        Convolution PrimeWeight (WeightError v) n +
        Convolution (WeightError u) (WeightError v) n := by
    dsimp only
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  rw [hconv]
  ring

-- child 1 zh: 普通对数素数权的二元卷积在相同归一化下满足几乎处处的奇异级数渐近式。
-- child 1 en: Establish the ordinary log-prime binary asymptotic with the same normalized exceptional count.
-- child 2 zh: 单侧使用补偿权减普通权所得的差，另一侧使用普通权，控制卷积的相对误差例外集。
-- child 2 en: Control the normalized exceptional count for the convolution of one compensated error with the ordinary prime weight.
-- child 3 zh: 对两个独立指数，控制两侧补偿权各自减去普通权后所得交叉卷积的相对误差例外集。
-- child 3 en: Control the normalized exceptional count for the convolution of the two compensated errors at independent exponents.

theorem Conjectures.Cuts.Cutd81c979a73399b68c7f20d89
    (hBase : Fits Singular (fun n =>
      Convolution PrimeWeight PrimeWeight n - Singular n * (n : ℝ)))
    (hOne : ∀ g : ℝ, 9 / 10 ≤ g → g ≤ 1 →
      Fits Singular (Convolution (WeightError g) PrimeWeight))
    (hCross : ∀ u v : ℝ, 9 / 10 ≤ u → u ≤ 1 → 9 / 10 ≤ v → v ≤ 1 →
      Fits Singular (Convolution (WeightError u) (WeightError v))) :
    (let ps := fun (g : ℝ) (p : ℕ) => ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ)^(1/g)⌋₊=p; let c₀ : ℝ := ∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1-1/((l : ℝ)-1)^2 else 1; let sing := fun n : ℕ => 2*c₀*∏ l ∈ n.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2); ∀ u v : ℝ, 9/10 ≤ u → u ≤ 1 → 9/10 ≤ v → v ≤ 1 → let w := fun (g : ℝ) (p : ℕ) => @ite ℝ (Nat.Prime p ∧ ps g p) (Classical.propDecidable _) ((p : ℝ)^(1-g)*Real.log (p : ℝ)/g) 0; ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → let bad := fun n : ℕ => Even n ∧ ε*sing n*(n : ℝ) < |(∑ p ∈ Finset.range (n+1), w u p*w v (n-p))-sing n*(n : ℝ)|; ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤ ε*(X : ℝ)) := by
  change ∀ u v : ℝ, 9 / 10 ≤ u → u ≤ 1 → 9 / 10 ≤ v → v ≤ 1 →
    Fits Singular (fun n =>
      Convolution (SparseWeight u) (SparseWeight v) n - Singular n * (n : ℝ))
  intro u v hu₁ hu₂ hv₁ hv₂
  let f := fun n => Convolution PrimeWeight PrimeWeight n - Singular n * (n : ℝ)
  let g := Convolution (WeightError u) PrimeWeight
  let h := Convolution (WeightError v) PrimeWeight
  let k := Convolution (WeightError u) (WeightError v)
  have hfits : Fits Singular (fun n => (f n + g n) + (h n + k n)) :=
    addFits (addFits hBase (hOne u hu₁ hu₂))
      (addFits (hOne v hv₁ hv₂) (hCross u v hu₁ hu₂ hv₁ hv₂))
  have heq : (fun n => (f n + g n) + (h n + k n)) =
      (fun n => Convolution (SparseWeight u) (SparseWeight v) n - Singular n * (n : ℝ)) :=
    funext (expandErrors u v)
  rwa [← heq]
