import Conjectures.Goldbach.SurplusAffineHingeSize.ConclusionScale
import Conjectures.Goldbach.SurplusAffineHingeSize.ConclusionRows

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH
namespace Endgame

set_option maxHeartbeats 2500000 in
private lemma normalize {N g : ℕ} {C s : ℝ} (hn : 2 ≤ N) (hg : 1 ≤ g)
    (hc : 0 < C)
    (h : s ≤ 4 * (C * product N * (N:ℝ) / (Real.log N)^2 / g.totient)) :
    g.totient * (s / M N) ≤ 4*C := by
  have hφ : (0:ℝ) < g.totient := by exact_mod_cast Nat.totient_pos.mpr hg
  have hh : C * product N * (N:ℝ) / (Real.log N)^2 ≤ C * M N := by
    rw [M,← mul_div_assoc,← mul_assoc]
    gcongr
    exact product_le_sigma N
  rw [← mul_div_assoc,div_le_iff₀ (M_pos hn)]
  calc
    _ ≤ (g.totient:ℝ) * (4 * (C * M N / g.totient)) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hh hφ.le) (by norm_num))) hφ.le
    _ = _ := by field_simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
lemma combine (hb : Bridge) {N g : ℕ} {C δ ε : ℝ} (hn : 2 ≤ N) (hg : 1 ≤ g)
    (hc : 0 < C) (hlo : (N:ℝ)^(1/3:ℝ) < lo N)
    (hy : 0 < Y N) (hz : 0 < Z N ε)
    (hy1 : δ/2 ≤ height N g (Y N)) (hy2 : height N g (Y N) + lx N g ≤ 0.501)
    (hz1 : δ/2 ≤ height N g (Z N ε)) (hz2 : height N g (Z N ε) + lx N g ≤ 0.501)
    (hrow : ∀ b : ℝ, δ/2 ≤ b → b + lx N g ≤ 0.501 →
      (∑ n ∈ rows N g, |cut (lx N) n.primeFactors b|) ≤
        C * product N * (N:ℝ) / (Real.log N)^2 / (g.totient:ℝ)) :
    g.totient * br N (P+B N (1/2-δ))
      (fun n => |hinge N (Y N) g n| + |hinge N (Z N ε) g n|) ≤ 4*C := by
  apply normalize hn hg hc
  simp only [mul_add,sum_add_distrib]
  refine le_trans (add_le_add (transfer hb hn hg hlo hy (1/2-δ))
    (transfer hb hn hg hlo hz (1/2-δ))) ?_
  linarith only [hrow _ hy1 hy2,hrow _ hz1 hz2]

end Endgame

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem conclusion (h : RowBound) (hb : Bridge) : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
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
      (Nat.totient g:ℝ) * br (P+B) (fun n => |hinge Y g n| + |hinge Z g n|) ≤ K₀) := by
  intro δ hd hd'
  obtain ⟨C,hc,hrow⟩ := h δ hd hd'
  refine ⟨4*C,by positivity,?_⟩
  intro ε he he'
  apply eventually_atTop.mp
  filter_upwards [hrow,Endgame.heights hd he he'] with N hN hs
  obtain ⟨hn,hlo,hy,hz,ht⟩ := hs
  intro heven
  dsimp only
  intro g hg hg'
  obtain ⟨hy1,hy2,hz1,hz2⟩ := ht g hg hg'
  exact Endgame.combine hb hn hg hc hlo hy hz hy1 hy2 hz1 hz2 (hN heven g hg hg')

end SASH
