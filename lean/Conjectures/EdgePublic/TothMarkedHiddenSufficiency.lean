import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MaskedMix
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SFinal

theorem Conjectures.EdgePublic.TothMarkedHiddenSufficiency : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let net := fun (l n : ℕ) (e : Fin n → E l) =>
 ((List.finRange n).map (fun i => step l (e i))).prod
let avg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-(d:ℝ)*V l*t) * ∑' n : ℕ,
  t^n / (n.factorial:ℝ) * ∑ e : Fin n → E l, f (net l n e)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0

∀ η : ℝ, 0 < η → η ≤ 1 →
 Filter.Tendsto (fun l => avg l β (fun σ => if l+3 ≤ len l σ 0 then (1:ℝ) else 0))
 Filter.atTop (nhds η) →

∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

∀ (W0 : Type) [MeasurableSpace W0] (ρ : MeasureTheory.Measure W0) [MeasureTheory.IsProbabilityMeasure ρ]
 (N : ℕ → W0 → ℕ) (e : ∀ l, W0 → ℕ → E l) (t : ℕ → W0 → ℕ → ℝ),
let num := fun l w (u : E l) (A : Set ℝ) =>
 ((Finset.range (N l w)).filter (fun k => e l w k = u ∧ t l w k ∈ A)).card
(∀ l w k, k < N l w → 0 < t l w k ∧ t l w k ≤ β ∧
 (∀ j, j < k → t l w j < t l w k)) →
(∀ l u A, MeasurableSet A → Measurable (fun w => num l w u A)) →
(∀ l n (u : Fin n → E l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
 (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
 (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
 (ρ {w | ∀ i, num l w (u i) (A i) = k i}).toReal =
 ∏ i, let v := (MeasureTheory.volume (A i)).toReal;
       Real.exp (-v)*v^(k i)/((k i).factorial:ℝ)) →
let run := fun l w n =>
 ((List.range n).map (fun j => step l (e l w j))).reverse.prod
let endp := fun l w => run l w (N l w)

∀ B : ∀ l, E l → Set ℝ, (∀ l u, MeasurableSet (B l u) ∧ B l u ⊆ Set.Ioc 0 β) →
let vol := fun l => ∑ u : E l, (MeasureTheory.volume (B l u)).toReal
let visible := fun l w w' => ∀ u A, MeasurableSet A →
 num l w u (A \ B l u) = num l w' u (A \ B l u)

Filter.Tendsto vol Filter.atTop Filter.atTop →

∀ (r m : ℕ) (a b : Fin m → Fin r), Function.Injective a → Function.Injective b →
∀ (L : ℕ) (root : ∀ l, Fin r → X l), (∀ l, L ≤ l → Function.Injective (root l)) →
∀ cut : ℕ → ℕ, Filter.Tendsto cut Filter.atTop Filter.atTop →
 Filter.Tendsto (fun l => (cut l:ℝ)/V l) Filter.atTop (nhds 0) →
let d0 := fun (l : ℕ) (σ : Equiv.Perm (X l)) x j =>
 Nat.iterate (σ : X l → X l) j x
let gap := fun (l : ℕ) (σ : Equiv.Perm (X l)) i =>
 ((List.range (V l+1)).filter (fun k => decide (0 < k ∧
  ∃ j, d0 l σ (root l i) k = root l j))).headD 0
let ends := fun (l : ℕ) (σ : Equiv.Perm (X l)) i j =>
 d0 l σ (root l i) (gap l σ i) = root l j
let J := fun (l : ℕ) (σ : Equiv.Perm (X l)) i j =>
 if gap l σ i ≤ cut l ∧ ends l σ i j then gap l σ i else 0
let event := fun (l : ℕ) (σ : Equiv.Perm (X l)) =>
 (∀ i, cut l < gap l σ i ↔ ∃ u, a u = i) ∧
 (∀ j, (∀ i, J l σ i j = 0) ↔ ∃ u, b u = j)
let residual := fun (l : ℕ) (σ : Equiv.Perm (X l)) (n : ℕ) =>
 let cnt := fun k : ℕ => ∑ x : X l, if k ≤ len l σ x ∧
   (∀ j : Fin r, ∀ u : Fin (V l), d0 l σ x u.val ≠ root l j)
   then (1:ℝ)/len l σ x else 0
 ((((Finset.range (V l+1)).filter (fun k => (n:ℝ) < cnt k)).sup id:ℕ):ℝ)/V l
∀ (W : Type) [MeasurableSpace W] (κ : MeasureTheory.Measure W) [MeasureTheory.IsProbabilityMeasure κ]
 (q : W → Fin (m+1) → ℝ), Measurable q →
 (∀ w, (∀ i, 0 ≤ q w i) ∧ ∑ i, q w i = 1) →
 (∀ k : Fin (m+1) → ℕ, (∫ w, ∏ i, (q w i)^(k i) ∂κ) =
 (m.factorial:ℝ)*(∏ i, ((k i).factorial:ℝ))/((m+∑ i, k i).factorial:ℝ)) →
∀ (τ : Equiv.Perm (Fin m)) (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ),
 Continuous (Function.uncurry f) → (∀ x y, |f x y| ≤ 1) →
let ideal := (∫ w, ∫ θ, f (fun i => η*q w i.castSucc)
 (fun j => η*q w (Fin.last m)*P θ j) ∂ν ∂κ)/(m.factorial:ℝ)
let err := fun (l : ℕ) (σ : Equiv.Perm (X l)) =>
 if event l σ then
  (if ∀ i, ends l σ (a i) (b (τ i)) then
   f (fun i => (gap l σ (a i):ℝ)/V l) (residual l σ) else 0) - ideal else 0

∀ (k : ℕ → ℕ) (u : ∀ l, Fin (k l) → E l) (A : ∀ l, Fin (k l) → Set ℝ), (∀ l j, MeasurableSet (A l j)) →
∀ g : ℕ → W0 → ℝ, (∀ l, Measurable (g l) ∧ ∀ w, |g l w| ≤ 1) →
 (∀ l w v, (∀ j, num l w (u l j) (A l j \ B l (u l j)) = num l v (u l j) (A l j \ B l (u l j))) → J l (endp l w) = J l (endp l v) → g l w = g l v) →
 Filter.Tendsto (fun l => ∫ w, g l w*err l (endp l w) ∂ρ) Filter.atTop (nhds 0))) := by
  exact Mask847.final (@Mask847.maskedMix)
