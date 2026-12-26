import Conjectures.Goldbach.SurplusAffineProductBv.Blocks
import Conjectures.Goldbach.SurplusAffineProductBv.CoprimeLoss
import Conjectures.Goldbach.SurplusAffineProductBv.MainCount
import Conjectures.Goldbach.SurplusAffineProductBv.Final
import Conjectures.Goldbach.SurplusAffineProductBv.SW

noncomputable section
open Finset Filter
open scoped Classical
namespace SAPB

def EdgeEstimate (c : ℝ) :=
  ∀ᶠ N : ℕ in atTop, ∑ d ∈ F N,
    |(∑ x ∈ X N, if d ∣ N-x then B N c x else 0) -
      hits (pairs N c) (fun x => x ≡ N [MOD d])| ≤ (N:ℝ)/L N^4

private lemma combine {ι : Type} (s : Finset ι) (f g h z t : ι → ℝ)
    {x y : ℝ} (hx : 3 ≤ x) (hy : 0 ≤ y)
    (a : ∑ i ∈ s, |f i - g i| ≤ y/x^4)
    (b : ∑ i ∈ s, |g i - h i / t i| ≤ y/x^4)
    (c : ∑ i ∈ s, |(h i - z i) / t i| ≤ y/x^4) :
    ∑ i ∈ s, |f i - z i / t i| ≤ y/x^3 := by
  calc
    _ ≤ ∑ i ∈ s, (|f i - g i| + |g i - h i/t i| + |(h i-z i)/t i|) := by
      refine sum_le_sum fun i _ => ?_
      rw [sub_div]
      exact (abs_sub_le _ (h i / t i) _).trans
        (add_le_add_left (abs_sub_le _ (g i) _) _)
    _ ≤ 3 * (y/x^4) := by rw [sum_add_distrib,sum_add_distrib]; linarith
    _ ≤ x * (y/x^4) := by gcongr
    _ = _ := by
      have hx0 : 0 < x := by linarith
      field_simp

lemma average (hbv : BV) {c : ℝ} (hc : c < 1/2) (he : EdgeEstimate c) :
    ∀ᶠ N : ℕ in atTop, ∑ d ∈ F N, |(∑ x ∈ X N, if d ∣ N-x then B N c x else 0) -
      ((pairs N c).card:ℝ) / (d.totient:ℝ)| ≤ (N:ℝ) / L N ^ 3 := by
  filter_upwards [he,blocks (primeSW hbv) hc,coprime_loss hc,log_top.eventually_ge_atTop 3]
    with N e a b hL
  exact combine (F N) (fun d => ∑ x ∈ X N, if d ∣ N-x then B N c x else 0)
    (fun d => hits (pairs N c) (fun x => x ≡ N [MOD d]))
    (fun d => hits (pairs N c) (fun x => x.Coprime d))
    (fun _ => ((pairs N c).card:ℝ)) (fun d => (d.totient:ℝ)) hL (Nat.cast_nonneg N) e a b

theorem assembled (h : TotientLaw) (hb : BV)
    (he : ∀ c : ℝ, c < 1/2 → EdgeEstimate c) : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Y := Real.sqrt N * Real.exp (-3 * (Real.log L)^4)
    let b := Real.log (2*c/(1-c))
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let U : ℕ → ℝ := fun _ => 1
    let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
    let B : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧ (A n).Nonempty then 1 else 0
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let E : ℝ → (ℕ → ℝ) → ℝ := fun V f => ∑ d ∈ F V, q V f d / (Nat.totient d:ℝ)
    |br B (S Y U) - b * (E Y U / σ)| ≤ η) := by
  intro δ hd hd'
  have hc : 1/3 < 1/2 - δ := by linarith
  have hc' : 1/2 - δ < 1/2 := by linarith
  refine final_product h δ hd hd' ?_ (average hb hc' (he _ hc'))
  intro ε hε
  filter_upwards [main_count hc hc' hε,log_top.eventually_ge_atTop 1] with N hn hL
  dsimp only
  rw [card_pairs hL]
  exact hn

end SAPB
