import Mathlib
import Conjectures.EdgePublic.TothLocalClockIndependence

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)

variable {d l k r m : ℕ}

def d0 (σ : Perm (X d l)) (x : X d l) (j : ℕ) :=
  Nat.iterate (σ : X d l → X d l) j x

def gap (root : Fin r → X d l) (σ : Perm (X d l)) (i : Fin r) :=
  ((List.range (V d l+1)).filter (fun k => decide (0 < k ∧
    ∃ j, d0 σ (root i) k = root j))).headD 0

def ends (root : Fin r → X d l) (σ : Perm (X d l)) (i j : Fin r) :=
  d0 σ (root i) (gap root σ i) = root j

def J (root : Fin r → X d l) (cut : ℕ) (σ : Perm (X d l)) (i j : Fin r) :=
  if gap root σ i ≤ cut ∧ ends root σ i j then gap root σ i else 0

def event (root : Fin r → X d l) (cut : ℕ) (a b : Fin m → Fin r) (σ : Perm (X d l)) :=
  (∀ i, cut < gap root σ i ↔ ∃ u, a u = i) ∧
  (∀ j, (∀ i, J root cut σ i j = 0) ↔ ∃ u, b u = j)

def residual (root : Fin r → X d l) (σ : Perm (X d l)) (n : ℕ) :=
  let cnt := fun k : ℕ => ∑ x : X d l, if k ≤ len d l σ x ∧
    (∀ j : Fin r, ∀ u : Fin (V d l), d0 σ x u.val ≠ root j)
    then (1:ℝ)/len d l σ x else 0
  ((((Finset.range (V d l+1)).filter (fun k => (n:ℝ) < cnt k)).sup id:ℕ):ℝ)/V d l

def err (root : Fin r → X d l) (cut : ℕ) (a b : Fin m → Fin r)
    (τ : Perm (Fin m)) (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ) (ideal : ℝ) (σ : Perm (X d l)) :=
  if event root cut a b σ then
    (if ∀ i, ends root σ (a i) (b (τ i)) then
      f (fun i => (gap root σ (a i):ℝ)/V d l) (residual root σ) else 0) - ideal else 0

def Safe (root : Fin r → X d l) (cut : ℕ) (σ : Perm (X d l)) (T : Fin k → X d l) : Prop :=
  (∀ i t, t ≤ cut → d0 σ (root i) t ∉ Set.range T) ∧
  (∀ i, cut < gap root σ i → ∃ t, t < gap root σ i ∧ d0 σ (root i) t ∈ Set.range T)

end
end Mark783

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
