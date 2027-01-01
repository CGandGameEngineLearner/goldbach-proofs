import Conjectures.Bsd.ClosureHwCelllongZero.Proof.Graph33
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.TilePair33
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.CenterJoin32

noncomputable section
namespace ShortPhase.TileLift
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc FlipHarm.Conductor.ZeroSquare
open Finset Filter Topology FlipReduction FlipBank ShortPhase.TailSquare.Long

variable {n : ℕ} (P : Palette) (a : Fin n → Style)
  (s : Finset (Fin n)) (x m : Fin n → ℝ) (σ : Fin n → Bool) (t : ℝ)
  (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color)

theorem payoff_tendsto :
    Tendsto (fun M => payoff P a M s x m σ t S θ χ) atTop
      (𝓝 (angleForm s x m σ t a (echoTracks S θ) P χ true)) := by
  let R := echoTracks S θ
  have h (p : Fin n × Fin n) :
      Tendsto (fun M => ∑ q ∈ present x S p, localMass m σ χ p q *
        pair P a M x t (front x p) (back x p) q (ppAngle θ q))
      atTop (𝓝 (m p.1 * m p.2 * angular P R χ (x (front x p)) (x (back x p))
        (mark true (σ p.1) (σ p.2)) t (a (front x p),a (back x p)))) := by
    unfold angular
    rw [mul_sum]
    refine tendsto_finsetSum (present x S p) fun q hq => ?_
    have hp : q.1 ∈ S :=
      ((Set.Finite.mem_toFinset (patch_finite S (x (back x p) - x (front x p)))).mp hq).1
    have u := (pair_limit33 P a (front x p) (back x p) q x t S θ hp).const_mul
      (localMass m σ χ p q)
    simpa only [localMass,R,mul_assoc] using u
  have e : angleForm s x m σ t a R P χ true =
      ∑ p ∈ s.offDiag, m p.1*m p.2 * angular P R χ (x (front x p)) (x (back x p))
        (mark true (σ p.1) (σ p.2)) t (a (front x p),a (back x p)) := by
    unfold angleForm off
    refine sum_congr rfl fun p _ => ?_
    by_cases c : x p.1 < x p.2 <;> simp only [front,back,c,ite_true,ite_false]
  change Tendsto _ _ (𝓝 (angleForm s x m σ t a R P χ true))
  rw [e]
  exact tendsto_finsetSum s.offDiag fun p _ => h p

theorem angleForm_le_of_spectral (hp : P.n = 1) {C K : ℝ} (hc : 0 ≤ C)
    (h : ∀ M : ℕ, ∀ hM : 0 < M, spectral P a M s x m σ t S θ χ hM C K) :
    angleForm s x m σ t a (echoTracks S θ) P χ true ≤
      (4 * (K + 8*C*billConstant)) * ∑ i ∈ s, m i ^ 2 := by
  apply le_of_tendsto (payoff_tendsto P a s x m σ t S θ χ)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with M hM
  exact payoff_le P a M s x m σ t S θ χ hM hp hc (h M hM)

theorem angleForm_false_le_of_spectral (hp : P.n = 1) {C K : ℝ} (hc : 0 ≤ C)
    (h : ∀ M : ℕ, ∀ hM : 0 < M,
      spectral P a M s x m (fun _ => false) t S θ χ hM C K) :
    angleForm s x m σ t a (echoTracks S θ) P χ false ≤
      (4 * (K + 8*C*billConstant)) * ∑ i ∈ s, m i ^ 2 := by
  simpa [angleForm,mark] using
    angleForm_le_of_spectral P a s x m (fun _ => false) t S θ χ hp hc h

section
variable {T : Set Nat.Primes} {φ : Nat.Primes → ℝ} {ψ : Color}

def SpectralFamily33 (T : Set Nat.Primes) (φ : Nat.Primes → ℝ) (ψ : Color) : Prop :=
  ∃ C K : ℝ, 0 ≤ C ∧ ∀ P : Palette, P.n = 1 →
    ∀ (n : ℕ) (s : Finset (Fin n)) (x m : Fin n → ℝ) (σ : Fin n → Bool),
    Spaced s x → (∀ i, 0 < m i) → ∀ (t : ℝ) (a : Fin n → Style) (M : ℕ) (hM : 0 < M),
      spectral P a M s x m σ t T φ ψ hM C K

theorem spectral_angular33 (h : SpectralFamily33 T φ ψ)
    (z : SpectralFamily33 T φ clear) : AngularBound T φ ψ := by
  obtain ⟨C,K,hC,H⟩ := h
  obtain ⟨D,L,hD,Z⟩ := z
  let A := 4 * (K + 8*C*billConstant)
  let B := 4 * (L + 8*D*billConstant)
  unfold AngularBound
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*A),
    eventually_ge_atTop (4*B)] with X hx hA hB Q _ _ hn N b y r τ _ sep hr u v
  have hx' : X ≤ X^10 := le_self_pow₀ hx (by decide)
  have nn : 0 ≤ ∑ i ∈ b, r i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · have s := angleForm_le_of_spectral Q v b y r τ u T φ ψ hn hC
      (H Q hn N b y r τ sep.spaced hr u v)
    exact s.trans (mul_le_mul_of_nonneg_right (show A ≤ X^10/4 by linarith) nn)
  · have s := angleForm_false_le_of_spectral (enlarged Q X) v b y r τ u T φ clear hn hD
      (Z (enlarged Q X) hn N b y r (fun _ => false) sep.spaced hr u v)
    have p : (1:ℝ) ≤ ⌈Real.exp (100*X)⌉₊ := by
      have hp : 1 ≤ ⌈Real.exp (100*X)⌉₊ := Nat.ceil_pos.mpr (Real.exp_pos _)
      exact_mod_cast hp
    have j1 : jitter X ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith : 1 ≤ 2 * (⌈Real.exp (100*X)⌉₊ : ℝ))
    have jw : jitWeight X ≤ 1 := by
      unfold jitWeight
      nlinarith [jitter_pos X]
    have w := s.trans (mul_le_mul_of_nonneg_right (show B ≤ X^10/4 by linarith) nn)
    exact (mul_le_mul_of_nonneg_left w (jitWeight_nonneg X)).trans
      (mul_le_of_le_one_left (mul_nonneg (by positivity) nn) jw)

theorem zero_of_spectral33 (e : Env)
    (h : SpectralFamily33 (e.bad : Set Nat.Primes)ᶜ e.θ e.flip)
    (z : SpectralFamily33 (e.bad : Set Nat.Primes)ᶜ e.θ clear)
    (S : Set Nat.Primes) (hg : ∀ p ∈ S, p ∉ e.bad) (hs : Sᶜ.Finite) :
    CellLong S e.θ e.flip 0 :=
  zero_if_angles e (spectral_angular33 h z) S hg hs

theorem all_zero_of_spectral33
    (h : ∀ e : Env, SpectralFamily33 (e.bad : Set Nat.Primes)ᶜ e.θ e.flip)
    (e : Env) (S : Set Nat.Primes) (hg : ∀ p ∈ S, p ∉ e.bad) (hs : Sᶜ.Finite) :
    CellLong S e.θ e.flip 0 := by
  have clearCase := h (squareTwist e)
  rw [squareTwist_color] at clearCase
  exact zero_of_spectral33 e (h e) clearCase S hg hs
end

end ShortPhase.TileLift
end
