import Mathlib
import Conjectures.Goldbach.SurplusAffineTransfer.LocalIdentity
import Conjectures.Goldbach.SurplusAffineTail

private lemma transfer_affine {η D J R b : ℝ}
    (hl : b ≤ Real.log 2)
    (hi : |D - (1-b+R-J)| ≤ η/2) (ht : J ≤ η/2) :
    1 - Real.log 2 + R - η ≤ D := by
  linarith [(abs_le.mp hi).1]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Conjectures.Goldbach.SurplusAffineTransfer : (by
  classical
  exact
    ∀ η : ℝ, 0 < η → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ δ : ℝ, 0 < δ → δ < 1/20 → δ < d₀ →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ε < e₀ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
    let D := -∑ p ∈ (Finset.Icc (2:ℕ) (N-2)).filter (fun p => p.Prime ∧ ∀ r ∈ (N-p).primeFactors, N < r^3), (-1:ℝ)^(Ω (N-p))
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let w : ℕ → ℝ := fun d => max (-t Z d) 0
    let H : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * w d
    let R := br (H U) (H C)
    1 - Real.log 2 + R - η ≤ D/M) := by
  classical
  intro η he
  have hp : 0 < η/2 := by positivity
  obtain ⟨t,ht,hT⟩ := Conjectures.Goldbach.SurplusAffineTail (η/2) hp
  refine ⟨t,ht,?_⟩
  intro δ hd hu hd'
  obtain ⟨na,ha⟩ := hT δ hd hu hd'
  obtain ⟨a,ha',hI⟩ := Conjectures.Goldbach.SurplusAffineTransfer.LocalIdentity δ hd hu (η/2) hp
  refine ⟨a,ha',?_⟩
  intro ε hx hy hw
  obtain ⟨nb,hb⟩ := hI ε hx hy hw
  refine ⟨na+nb,?_⟩
  intro N hN hEven
  have hm : 0 < (1:ℝ)/2-δ := by linarith
  have hv : 0 < 1-((1:ℝ)/2-δ) := by linarith
  have hl : Real.log (2*((1:ℝ)/2-δ)/(1-(1/2-δ))) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) ((div_le_iff₀ hv).mpr (by linarith))
  exact transfer_affine (η := η) hl (hb N (by omega) hEven) (ha N (by omega) hEven)
