import Mathlib
import Conjectures.Goldbach.SurplusAffineRealRight
import Conjectures.Goldbach.SurplusAffineHingeMove
import Conjectures.Goldbach.SurplusAffinePrimeBv
import Conjectures.Goldbach.SurplusAffineProductBv
import Conjectures.Goldbach.SurplusAffineTotientLog
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.OrderCore

/- Joined Affine, right mixed term. Move the unmarked cutoff with g=1, compare prime and product progressions, then absorb the scalar error against totient-log. The cutoff estimates also appeared in our SurplusAffinePrimeBv proof. -/
private lemma mxMove {N : ℕ} (X : Finset ℕ) (P f g Q : ℕ → ℝ) (M : ℝ)
    (hM : 0 < M) (hp : ∀ x, |P x| ≤ Q x) :
    |(∑ x ∈ X, P x * f (N-x))/M - (∑ x ∈ X, P x * g (N-x))/M| ≤
      (∑ x ∈ X, Q x * |g (N-x) - f (N-x)|)/M := by
  rw [← sub_div, abs_div,abs_of_pos hM,← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hM.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← mul_sub,abs_mul,abs_sub_comm (f (N-x))]
  exact mul_le_mul_of_nonneg_right (hp _) (abs_nonneg _)

private lemma pbPowers {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (k : ℕ) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → 0 < x → (Real.log x)^k ≤ b*x^s := by
  obtain ⟨x₀,hx₀⟩ := Filter.eventually_atTop.mp ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).def hb)
  refine ⟨x₀, fun x hx hp => ?_⟩
  have ht := hx₀ x hx
  simp only [Real.norm_eq_abs,Real.rpow_natCast, abs_of_nonneg (Real.rpow_nonneg hp.le s)] at ht
  exact (le_abs_self _).trans ht

private lemma pbScale {x δ B : ℝ} (hx : 1 < x) (_hd : 0 < δ) (hd' : δ < 1/20)
    (h1 : 1 ≤ Real.log (Real.log x)) (hb : B ≤ Real.log (Real.log x))
    (hsmall : Real.log (Real.log x)^4 ≤ δ/6 * Real.log x) :
    let Y := Real.sqrt x * Real.exp (-3 * (Real.log (Real.log x))^4)
    1 ≤ Y ∧ x ^ (δ/2 + (1/2-δ)) ≤ Y ∧ Y ≤ Real.sqrt x ∧
      Y ≤ x ∧ Y ≤ Real.sqrt x / (Real.log x) ^ B := by
  intro Y
  have hx0 := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have hs := Real.sqrt_pos_of_pos hx0
  have hy0 : 0 < Y := mul_pos hs (Real.exp_pos _)
  have hye : Real.log Y = Real.log x / 2 + -3 * Real.log (Real.log x)^4 := by
    unfold Y
    rw [Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_sqrt hx0.le, Real.log_exp]
  have hlow : x ^ (δ/2+(1/2-δ)) ≤ Y := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 _) hy0,Real.log_rpow hx0,hye]
    linarith only [hsmall]
  have hup : Y ≤ Real.sqrt x := mul_le_of_le_one_right hs.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
  have hx' : Real.sqrt x ≤ x := (Real.sqrt_le_iff.mpr ⟨hx0.le,by nlinarith⟩)
  refine ⟨(Real.one_le_rpow hx.le (by linarith only [hd'] : 0 ≤ δ/2+(1/2-δ))).trans hlow,
    hlow,hup,hup.trans hx',?_⟩
  rw [← Real.log_le_log_iff hy0 (div_pos hs (Real.rpow_pos_of_pos hL _)), hye,
      Real.log_div hs.ne' (Real.rpow_pos_of_pos hL _).ne',Real.log_sqrt hx0.le,Real.log_rpow hL]
  have hc := mul_le_mul_of_nonneg_right hb (zero_le_one.trans h1)
  have h2 : Real.log (Real.log x) ^ 2 ≤ Real.log (Real.log x) ^ 4 :=
    pow_le_pow_right₀ h1 (by decide)
  nlinarith only [hc,h2,sq_nonneg (Real.log (Real.log x))]

private lemma mxRight
    (hreal : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ ε : ℝ, 0 < ε → ε < 1/1000 →
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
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
    let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
    let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
    let B : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧ (A n).Nonempty then 1 else 0
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let T : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * t Z d
    |br (S Z U) (T C) - br (P-B) (S Z U)| ≤ η))
    (hmov : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ε < e₀ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Y := Real.sqrt N * Real.exp (-3 * (Real.log L)^4)
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let U : ℕ → ℝ := fun _ => 1
    let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
    let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
    let B : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧ (A n).Nonempty then 1 else 0
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let hinge : ℝ → ℕ → ℕ → ℝ := fun V g n => if g ∣ n then S (V/(g:ℝ)) U (n/g) else 0
    ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ (N:ℝ)^c →
      (Nat.totient g:ℝ) * br (P+B) (fun n => |hinge Y g n - hinge Z g n|) ≤ η))
    (hbv : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Y := Real.sqrt N * Real.exp (-3 * (Real.log L)^4)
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
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let E : ℝ → (ℕ → ℝ) → ℝ := fun V f => ∑ d ∈ F V, q V f d / (Nat.totient d:ℝ)
    ∀ f : ℕ → ℝ, (f = U ∨ f = C) → |br P (S Y f) - E Y f / σ| ≤ η))
    (hvb : (by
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
    |br B (S Y U) - b * (E Y U / σ)| ≤ η))
    (htot : (by
  classical
  exact
    ∀ θ : ℝ, 0 < θ → θ < 1/2 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let U : ℕ → ℝ := fun _ => 1
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let E : ℝ → (ℕ → ℝ) → ℝ := fun V f => ∑ d ∈ F V, q V f d / (Nat.totient d:ℝ)
    ∀ V : ℝ, (N:ℝ)^θ ≤ V → V ≤ (N:ℝ) → |E V U / σ - 1| ≤ η))
    (htw : (6601:ℝ)/10000 < (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1))
    : (by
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
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let T : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * t Z d
    |br (S Z U) (T C) - (1-b)| ≤ η) := by
  classical
  intro δ hd hd' η hη
  have ht : 0 < η/5 := by positivity
  obtain ⟨e,he₀,hm⟩ := hmov δ hd hd' (η/5) ht
  refine ⟨e,he₀,?_⟩
  intro ε he he' he₁
  let d := 1 - Real.log (2*(1/2-δ)/(1-(1/2-δ)))
  let a := (η/5) / (|d|+1)
  have ha : 0 < a := by unfold a; positivity
  have ha1 : |d| * a ≤ η/5 := by
    have hdn : 0 < |d|+1 := by positivity
    unfold a
    rw [← mul_div_assoc, div_le_iff₀ hdn]
    linarith only [hη]
  obtain ⟨n₁,h₁⟩ := hreal δ hd hd' ε he he' (η/5) ht
  obtain ⟨n₂,h₂⟩ := hm ε he he' he₁
  obtain ⟨n₃,h₃⟩ := hbv δ hd hd' (η/5) ht
  obtain ⟨n₄,h₄⟩ := hvb δ hd hd' (η/5) ht
  obtain ⟨n₅,h₅⟩ := htot (δ/2+(1/2-δ)) (by linarith only [hd']) (by linarith only [hd]) a ha
  obtain ⟨x,hx⟩ := pbPowers (by norm_num : (0:ℝ)<1) (by positivity : 0 < δ/6) 4
  have hlim : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim' : Filter.Tendsto (fun n : ℕ => Real.log (Real.log n)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlim
  obtain ⟨n₆,h₆⟩ := Filter.eventually_atTop.mp (hlim.eventually (Filter.eventually_ge_atTop x))
  obtain ⟨n₇,h₇⟩ := Filter.eventually_atTop.mp (hlim'.eventually (Filter.eventually_ge_atTop 1))
  refine ⟨max (max (max n₅ n₆) (max n₇ 2)) (max (max n₁ n₂) (max n₃ n₄)),?_⟩
  intro N hN hE L c Z b σ M lo X br μ A h C U t S T
  let Y := Real.sqrt N * Real.exp (-3 * (Real.log L)^4)
  let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
  let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
  let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
  let E : ℝ → (ℕ → ℝ) → ℝ := fun V f => ∑ d ∈ F V, q V f d / (Nat.totient d:ℝ)
  let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
  let B : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧ (A n).Nonempty then 1 else 0
  have h1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hp : 0 < (N:ℝ) := by linarith only [h1]
  have hL : 0 < L := Real.log_pos h1
  have htwin : (6601:ℝ)/10000 < (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) := htw
  have hσ : 1 ≤ σ := by
    unfold σ
    apply one_le_mul_of_one_le_of_one_le
    · linarith only [htwin]
    · apply Finset.one_le_prod₀
      intro p hh
      have h2 : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hh).2
      exact (one_le_div (by linarith only [h2] : 0 < (p:ℝ)-2)).mpr (by linarith only)
  have hs0 : 0 < σ := lt_of_lt_of_le zero_lt_one hσ
  have hM : 0 < M := div_pos (mul_pos hs0 hp) (pow_pos hL 2)
  have hs : Real.log L ^ 4 ≤ δ/6 * L := by
    simpa only [Real.rpow_one] using hx L (h₆ N (by omega)) hL
  have hs' : 1 ≤ Real.log L := h₇ N (by omega)
  have ht' := pbScale h1 hd hd' hs' hs' hs
  have hu : |br (S Z U) (T C) - br (P-B) (S Z U)| ≤ η/5 := h₁ N (by omega) hE
  have hv : |br (P-B) (S Z U) - br (P-B) (S Y U)| ≤ η/5 := by
    have hpP (x : ℕ) : |(P-B) x| ≤ (P+B) x := by
      simp only [Pi.sub_apply,Pi.add_apply]
      unfold P B
      split_ifs <;> norm_num
    refine (mxMove (N:=N) X (P-B) (S Z U) (S Y U) (P+B) M hM hpP).trans ?_
    have hc : 0 ≤ c := by change 0 ≤ 1/2-δ; linarith only [hd']
    have hg := h₂ N (by omega) hE 1 le_rfl (by
      rw [Nat.cast_one]; exact Real.one_le_rpow h1.le hc)
    simpa only [Nat.totient_one, Nat.cast_one, one_mul, one_dvd, if_true, div_one, Nat.div_one] using hg
  have hw : |br P (S Y U) - E Y U / σ| ≤ η/5 := h₃ N (by omega) hE U (.inl rfl)
  have hz : |br B (S Y U) - b*(E Y U / σ)| ≤ η/5 := h₄ N (by omega) hE
  have hy : |E Y U / σ - 1| ≤ a := h₅ N (by omega) hE Y ht'.2.1 ht'.2.2.2.1
  have hdif : |(1-b)*(E Y U / σ-1)| ≤ η/5 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans ha1
  have heq : br (P-B) (S Y U) = br P (S Y U) - br B (S Y U) := by
    unfold br
    simp only [Pi.sub_apply,sub_mul, Finset.sum_sub_distrib,sub_div]
  rw [heq] at hv
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hu,abs_le.mp hv,abs_le.mp hw,abs_le.mp hz,abs_le.mp hdif])

theorem Conjectures.Goldbach.SurplusAffineMixedRight : (by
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
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let T : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * t Z d
    |br (S Z U) (T C) - (1-b)| ≤ η) := by
  exact mxRight Conjectures.Goldbach.SurplusAffineRealRight Conjectures.Goldbach.SurplusAffineHingeMove
    Conjectures.Goldbach.SurplusAffinePrimeBv Conjectures.Goldbach.SurplusAffineProductBv
    Conjectures.Goldbach.SurplusAffineTotientLog Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.K3OS.Goldbach.Linnik.twin_bounds.2.1
