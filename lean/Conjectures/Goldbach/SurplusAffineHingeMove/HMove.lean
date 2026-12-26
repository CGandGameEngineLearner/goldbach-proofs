import Conjectures.Goldbach.SurplusAffineHingeMove.HWStage
namespace NianAffineMove
noncomputable section
open Finset Wrap

theorem move (hw : OuterLaw) : (by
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
      (Nat.totient g:ℝ) * br (P+B) (fun n => |hinge Y g n - hinge Z g n|) ≤ η) := by
  intro δ hd hdu η hη
  obtain ⟨K,hK,hst⟩ := stages hw hd hdu
  let t := η/(8*K)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨min t (t^40/2), lt_min ht (by positivity), ?_⟩
  intro ε he hu ht'
  obtain ⟨N₀,hstage⟩ := hst ε he hu
  refine ⟨N₀,?_⟩
  intro N hn hen
  change ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ (N:ℝ)^(1/2-δ) →
    (g.totient:ℝ)*Wrap.br N δ (diffValue N g true (Wrap.Y N) (Wrap.Z N ε)) ≤ η
  intro g hg hgu
  have D := hstage N hn hen
  obtain ⟨hy,hyz,hz⟩ := D.range hg hgu
  let h := ε + bias N
  have h0 : 0 ≤ h := add_nonneg he.le D.bias_nn
  have heq : mark N g (Wrap.Z N ε) = mark N g (Wrap.Y N) + h := by
    rw [D.markZ,D.markY]
    unfold h
    ring
  have hle : |h| ≤ 2*ε := by rw [abs_of_nonneg h0]; unfold h; linarith only [D.hbe]
  have hpay := payment D.law hK true D.hn D.hl D.hpow D.posY D.posZ hg hgu rfl heq
    (hle.trans (by linarith only [hu])) hy (by rw [← heq]; exact hy.trans hyz)
    (hyz.trans hz) (by rwa [← heq])
  have hg' : gain true h ≤ t := by
    have h40 : |h| ≤ t^40 := hle.trans (by linarith only [(lt_min_iff.mp ht').2])
    have hinv : (1/40:ℝ) = ((40:ℕ):ℝ)⁻¹ := by norm_num
    exact (Real.rpow_le_rpow (abs_nonneg h) h40 (by norm_num : (0:ℝ) ≤ 1/40)).trans_eq
      (by rw [hinv,Real.pow_rpow_inv_natCast ht.le (by decide : (40:ℕ) ≠ 0)])
  have hlog : 1/Real.log N ≤ t := D.hinv.trans (lt_min_iff.mp ht').1.le
  refine hpay.trans ((mul_le_mul_of_nonneg_left (add_le_add hg' hlog)
    (show 0 ≤ 4*K by positivity)).trans_eq ?_)
  unfold t
  field_simp
  ring

end
end NianAffineMove
