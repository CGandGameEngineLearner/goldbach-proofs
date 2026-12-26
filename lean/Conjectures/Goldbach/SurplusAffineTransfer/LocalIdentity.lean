import Mathlib
import Conjectures.Goldbach.SurplusAffineTrim
import Conjectures.Goldbach.SurplusAffineRealPair
import Conjectures.Goldbach.SurplusAffineSplit
import Conjectures.Goldbach.SurplusAffineTransfer.LocalIdentityLocalMixedLeft
import Conjectures.Goldbach.SurplusAffineTransfer.LocalIdentityLocalMixedRight
import Conjectures.Goldbach.SurplusAffineZeroMode
import Conjectures.Goldbach.SurplusAffineDiscrepancy

private lemma combine_affine {η D p J r x y z R M b : ℝ}
    (ht : |D - (p-J)| ≤ η/6) (ha : |r-p| ≤ η/6)
    (hs : r = x+y-z+R) (hl : |x - (1-b)| ≤ η/6) (hr : |y - (1-b)| ≤ η/6)
    (hz : |M - (1-b)| ≤ η/6) (hd : |z-M| ≤ η/6) :
    |D - (1-b+R-J)| ≤ η := by
  simp only [abs_le] at *
  constructor <;> linarith

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Conjectures.Goldbach.SurplusAffineTransfer.LocalIdentity : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ε < e₀ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let b := Real.log (2*c/(1-c))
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
    let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
    let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
    let J : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧ A n = ∅ then 1 else 0
    let D := -∑ p ∈ (Finset.Icc (2:ℕ) (N-2)).filter (fun p => p.Prime ∧ ∀ r ∈ (N-p).primeFactors, N < r^3), (-1:ℝ)^(Ω (N-p))
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let w : ℕ → ℝ := fun d => max (-t Z d) 0
    let H : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * w d
    let R := br (H U) (H C)
    |D/M - (1-b + R - br P J)| ≤ η) := by
  classical
  intro δ hd hu η he
  have hp : 0 < η/6 := by positivity
  obtain ⟨l,hl,hL⟩ := Conjectures.Goldbach.SurplusAffineTransfer.LocalIdentityLocalMixedLeft δ hd hu (η/6) hp
  obtain ⟨r,hr,hR⟩ := Conjectures.Goldbach.SurplusAffineTransfer.LocalIdentityLocalMixedRight δ hd hu (η/6) hp
  refine ⟨min l r, lt_min hl hr, ?_⟩
  intro ε hx hy hw
  obtain ⟨na,ha⟩ := Conjectures.Goldbach.SurplusAffineTrim δ hd hu (η/6) hp
  obtain ⟨nb,hb⟩ := Conjectures.Goldbach.SurplusAffineRealPair δ hd hu ε hx hy (η/6) hp
  obtain ⟨nc,hc⟩ := hL ε hx hy (lt_min_iff.mp hw).1
  obtain ⟨nd,hh⟩ := hR ε hx hy (lt_min_iff.mp hw).2
  obtain ⟨ne',hf⟩ := Conjectures.Goldbach.SurplusAffineZeroMode δ hd hu ε hx hy (η/6) hp
  obtain ⟨ng,hg⟩ := Conjectures.Goldbach.SurplusAffineDiscrepancy δ hd hu ε hx hy (η/6) hp
  refine ⟨na+nb+nc+nd+ne'+ng,?_⟩
  intro N hN hEven
  exact combine_affine (η := η) (ha N (by omega) hEven) (hb N (by omega) hEven)
    (Conjectures.Goldbach.SurplusAffineSplit δ hd hu ε hx hy N) (hc N (by omega) hEven)
    (hh N (by omega) hEven) (hf N (by omega) hEven) (hg N (by omega) hEven)
