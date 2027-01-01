import Conjectures.Bsd.ClosureHwCelllongZero.Proof.Edge33
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.ZeroJoint32

noncomputable section
namespace ShortPhase.TileLift
open Conjectures.Bsd.SeedTests.Window FlipHarm
open FlipHarm.Conductor.ZeroSquare
open Finset Filter Topology

variable {ι : Type*} (P : Palette) (a : ι → Style) (M : ℕ)
  (s : Finset ι) (x m : ι → ℝ) (σ : ι → Bool) (t : ℝ)
  (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color)

def front (p : ι × ι) := if x p.1 < x p.2 then p.1 else p.2
def back (p : ι × ι) := if x p.1 < x p.2 then p.2 else p.1

abbrev Edge (P : Palette) (ι : Type*) := Σ _ : ι × ι, PPIdx × Slot P × Slot P

def present (p : ι × ι) := patch S (x (back x p) - x (front x p))

def edges : Finset (Edge P ι) :=
  s.offDiag.sigma fun p => present x S p ×ˢ (slots P M ×ˢ slots P M)

def left (e : Edge P ι) := node P (front x e.1) e.2.2.1
def right (e : Edge P ι) := node P (back x e.1) e.2.2.2

def localMass (p : ι × ι) (q : PPIdx) :=
  m p.1 * m p.2 * (Conjectures.Bsd.SeedTests.Window.weight q * (mark true (σ p.1) (σ p.2) * hue χ q))

def edgeWeight (e : Edge P ι) :=
  localMass m σ χ e.1 e.2.1 *
    crossMass P a M x t (front x e.1) (back x e.1) e.2.1 e.2.2

def edgeAngle (e : Edge P ι) := ppAngle θ e.2.1

def arithmetic (f : Vertex P ι → ℝ) (n : ℕ) :=
  ∑ p ∈ s.offDiag, ∑ q ∈ present x S p, localMass m σ χ p q *
    (crossProfile P a M x t (front x p) (back x p) q f * Conductor.tr n (ppAngle θ q))

lemma arithmetic_eq (f : Vertex P ι → ℝ) (n : ℕ) :
    arithmetic P a M s x m σ t S θ χ f n =
    ∑ e ∈ edges P M s x S, edgeWeight P a M x m σ t χ e *
      (f (left P x e)*f (right P x e)) * Conductor.tr n (edgeAngle P θ e) := by
  unfold arithmetic edges
  rw [sum_sigma]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun q _ => ?_
  rw [cross_profile_sum,sum_mul,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [edgeWeight,edgeAngle,left,right] <;> ring

def payoff :=
  ∑ p ∈ s.offDiag, ∑ q ∈ present x S p, localMass m σ χ p q *
    pair P a M x t (front x p) (back x p) q (ppAngle θ q)

lemma payoff_eq :
    payoff P a M s x m σ t S θ χ =
    ∑ e ∈ edges P M s x S, edgeWeight P a M x m σ t χ e *
      Walsh.kernel (clip (radius P a M (left P x e)))
        (clip (radius P a M (right P x e))) (Real.cos (edgeAngle P θ e)) := by
  unfold payoff edges
  rw [sum_sigma]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun q _ => ?_
  rw [pair_sum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [edgeWeight,edgeAngle,left,right] <;> ring

def tiles (hM : 0 < M) (i : ι) (k : Slice P) :=
  tile P a M i k (if σ i then -m i else m i) hM

def phase (i : ι) (_ : Slice P) (γ : ℝ) := Complex.exp (((γ * x i : ℝ):ℂ) * Complex.I)

def spectral (hM : 0 < M) (C K : ℝ) : Prop :=
  ∃ err : (Vertex P ι → ℝ) → ℝ,
    Pricing (radius P a M) err (K * ∑ i ∈ s, m i ^ 2) ∧
    ∀ n : ℕ, Odd n → ∃ z : ℝ → ℕ,
      Conductor.Count (fun γ => (z γ:ℝ)) (C * ((n:ℝ)+1)^3) ∧
      ∀ f : Vertex P ι → ℝ, ∃ E : ℝ,
        HasSum (fun γ => (z γ:ℝ) * cross s
          (amplitude univ (tiles P a M m σ hM) (phase P x) f) γ)
          (E - arithmetic P a M s x m σ t S θ χ f n) ∧
        E ≤ err f * ((n:ℝ)+1)^3

theorem payoff_le (hM : 0 < M) (hp : P.n = 1) {C K : ℝ} (hc : 0 ≤ C)
    (h : spectral P a M s x m σ t S θ χ hM C K) :
    payoff P a M s x m σ t S θ χ ≤
      (4*(K+8*C*billConstant)) * ∑ i ∈ s, m i ^ 2 := by
  obtain ⟨err,he,hf⟩ := h
  rw [payoff_eq]
  refine (signed_kernel s univ (tiles P a M m σ hM)
    (edges P M s x S) (edgeWeight P a M x m σ t χ) (edgeAngle P θ)
    (left P x) (right P x) (radius P a M) (phase P x)
    (fun _ _ _ _ _ => Complex.norm_exp_ofReal_mul_I _)
    (fun i _ k _ => tile_mono P a M i k (if σ i then -m i else m i) hM)
    (fun i _ k _ => (tile_zero P a M i k (if σ i then -m i else m i) hM).ge)
    hc he ?_).trans_eq ?_
  · simpa only [arithmetic_eq] using hf
  · have u (i : ι) (k : Slice P) : (tiles P a M m σ hM i k).m ^ 2 = m i ^ 2 := by
      change (if σ i then -m i else m i)^2 = _
      split <;> ring
    simp only [u,sum_const,card_univ,Slice,Fintype.card_fin,hp,nsmul_eq_mul]
    push_cast
    simp_rw [← mul_sum,← sum_mul]
    ring
end ShortPhase.TileLift
end
