import Conjectures.EdgePublic.TothMarkedLongGaps.Base
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open SymRankBasics SegmentSwapRanks Finset MeasureTheory
open scoped Classical
noncomputable section

def dev (k : ℕ) (ρ : Equiv.Perm (Fin k)) (w : Fin k → ℝ) : ℝ :=
  if hk : 1 ≤ k then
    (univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, mem_univ _⟩
      (fun x => |(∑ y ∈ orbitOf ρ x, w y) - (lenK k ρ x : ℝ) * ((∑ j, w j) / (k : ℝ))|)
  else 0

def bucket {ι : Type} [Fintype ι] {m : ℕ} (w : ι → ℝ)
    (c : ι → Fin (m+1)) (j : Fin (m+1)) : ℝ := ∑ x, if c x = j then w x else 0

def pw {ι : Type} [Fintype ι] {m : ℕ} (q : Fin (m+1) → ℝ) (c : ι → Fin (m+1)) :=
  ∏ i, q (c i)

def ModTest {m : ℕ} (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ) (ε L : ℝ) :=
  ∀ a b x y, (∀ i, a i ∈ Set.Icc (0:ℝ) 1) → (∀ i, b i ∈ Set.Icc (0:ℝ) 1) →
    (∀ i, x i ∈ Set.Icc (0:ℝ) 1) → (∀ i, y i ∈ Set.Icc (0:ℝ) 1) →
    ∀ r : ℝ, 0 ≤ r → (∀ i, |a i - b i| ≤ r) → (∀ i, |x i - y i| ≤ r) →
      |f a x - f b y| ≤ ε + L*r

end
end Mark783
