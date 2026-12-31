import Conjectures.Bsd.ClosureHwCelllongZero.Proof.Main33
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.ZeroError33
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.ProfileFee33
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.GraphLimit33

noncomputable section
namespace ShortPhase.TileLift
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open FlipHarm.Conductor.ZeroSquare
open Finset Filter MeasureTheory
open scoped ComplexConjugate

lemma reverse33 {e : Env} {H : Family e} {F G : ℝ → ℂ} {L : ℝ} {n : ℕ}
    (h : Matches H F G L n) : Matches H G F L n := by
  obtain ⟨φ,a,b,c,d⟩ := h
  refine ⟨φ,a,fun t => ?_,c,d⟩
  rw [FlipHarm.Conductor.ZeroSquare.reverse]
  exact b t

lemma sortedGap33 {ι : Type*} (x : ι → ℝ) (p : ι × ι) :
    x (back x p) - x (front x p) = |x p.2 - x p.1| := by
  by_cases h : x p.1 < x p.2
  · simp only [front,back,ite_eq_left h,abs_of_pos (sub_pos.mpr h)]
  · simp only [front,back,ite_eq_right h,abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h)),neg_sub]

theorem spectral_family33 (e : Env) (S : Set Nat.Primes)
    (fin : Sᶜ.Finite) (good : ∀ p ∈ S, p ∉ e.bad) :
    SpectralFamily33 S e.θ e.flip := by
  obtain ⟨H⟩ := family e
  obtain ⟨w,sw,hw,err⟩ := FlipHarm.Conductor.ZeroSquare.error H S fin good
  let K := 2 * budget33 w
  have kp : 0 ≤ K := by
    have b : 0 ≤ ∑' k, w k := tsum_nonneg hw
    unfold K budget33
    positivity
  refine ⟨H.C,K*(64*width),H.pos,?_⟩
  intro P hP N s x m σ hs _ t a M hM
  let price := fun f : Vertex P (Fin N) → ℝ => K * ∑ i ∈ s, localPrice33 P M m i f
  have base (i : Fin N) := local_pricing33 P a M i hM hP m
  have total := Pricing.total s (localPrice33 P M m) (fun i => m i ^ 2 * (64*width))
    (fun i _ => base i)
  have priced : Pricing (radius P a M) price (K*(64*width)*∑ i ∈ s, m i^2) := by
    have u := total.mul kp
    rw [← sum_mul,mul_comm (∑ i ∈ s, m i ^ 2) (64*width),← mul_assoc K] at u
    exact u
  refine ⟨price,priced,?_⟩
  intro n hn
  refine ⟨H.z n,H.count n hn,?_⟩
  intro f
  let F := amplitude univ (tiles P a M m σ hM) (phase P x) f
  let g (p : Fin N × Fin N) := signal P a M f x m σ (front x p) (back x p)
  let d (p : Fin N × Fin N) := x (back x p) - x (front x p)
  let A (i j : Fin N) := action H n (damp (g (i,j)))
  let Q := arithmetic P a M s x m σ t S e.θ e.flip f n
  let E := Q - ∑ p ∈ s.offDiag, A p.1 p.2
  have gap (p : Fin N × Fin N) (hp : p ∈ s.offDiag) : 100 < d p := by
    obtain ⟨h,k,l⟩ := mem_offDiag.mp hp
    rw [show d p = |x p.2 - x p.1| from sortedGap33 x p]
    exact hs _ k _ h l.symm
  have mt (p : Fin N × Fin N) (hp : p ∈ s.offDiag) :
      Matches H (F p.1) (F p.2) (A p.1 p.2) n := by
    have u := signal_matches P a M f (front x p) (back x p) x m σ H hn hM (gap p hp)
    have v : Matches H (F (front x p)) (F (back x p)) (A p.1 p.2) n := u
    by_cases h : x p.1 < x p.2
    · simp only [front,back,ite_eq_left h] at v
      exact v
    · simp only [front,back,ite_eq_right h] at v
      exact reverse33 v
  refine ⟨E,physical H s F hn A mt (E := E) (L := Q) (by unfold E; ring),?_⟩
  let b (i : Fin N) := localPrice33 P M m i f
  have pos (i : Fin N) (_hi : i ∈ s) : 0 ≤ b i := (base i).nonneg f
  have point (p : Fin N × Fin N) (hp : p ∈ s.offDiag) :
      FlipHarm.Conductor.ZeroSquare.main e n S (d p) (g p) - A p.1 p.2 ≤
        toll33 w |x p.2-x p.1| * (b p.1+b p.2) * ((n:ℝ)+1) := by
    have hgap := gap p hp
    have loc (ξ : ℝ) (hξ : 1 < |d p - ξ|) : g p ξ = 0 :=
      signal_window33 P a M f x m σ (front x p) (back x p) ξ hξ
    have size (ξ : ℝ) : |g p ξ| ≤ b p.1+b p.2 := by
      have u : |g p ξ| ≤ b (front x p) + b (back x p) :=
        signal_bound33 P a M f (front x p) (back x p) hM x m σ ξ
      refine u.trans_eq ?_
      unfold front back
      split <;> ring
    have hi := action_integrable H hn
      (signal_cont P a M f (front x p) (back x p) x m σ)
      (signal_support P a M f (front x p) (back x p) x m σ hgap)
    have u := err (d p) hgap n hn (g p) (b p.1+b p.2) loc size hi
    change |A p.1 p.2 - FlipHarm.Conductor.ZeroSquare.main e n S (d p) (g p)| ≤
      (b p.1+b p.2)*((n:ℝ)+1)*toll33 w (d p) at u
    have v := (abs_le.mp u).1
    rw [← sortedGap33 x p]
    change _ ≤ toll33 w (d p) * (b p.1+b p.2) * ((n:ℝ)+1)
    linarith only [v]
  have le : E ≤ price f * ((n:ℝ)+1) := by
    unfold E Q
    rw [main_eq33 P a M f s x m σ t S e n,← sum_sub_distrib]
    refine (sum_le_sum point).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (charge33 s x w hs sw hw b pos) (by positivity)
  exact le.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (by simp : (1:ℝ) ≤ (n:ℝ)+1) (by decide : 3 ≠ 0)) (priced.nonneg f))

theorem cellLongZero33 (e : Env) (S : Set Nat.Primes)
    (hg : ∀ p ∈ S, p ∉ e.bad) (hs : Sᶜ.Finite) : CellLong S e.θ e.flip 0 := by
  refine all_zero_of_spectral33 ?_ e S hg hs
  intro E
  exact spectral_family33 E (E.bad : Set Nat.Primes)ᶜ (by rw [compl_compl]; exact E.bad.finite_toSet)
    (fun _ hp => hp)
end ShortPhase.TileLift
end
