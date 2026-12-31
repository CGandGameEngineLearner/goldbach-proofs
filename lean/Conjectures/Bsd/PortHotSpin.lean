import Conjectures.Bsd.PortHotSpin.Proof.Close33

noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.TailSquare.Long

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color} {X : ℝ}

def HalfCenter35 (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (X U : ℝ)
    (P : Palette) : Prop :=
  ∀ (n : ℕ) (s : Finset (Fin n)) (x m : Fin n → ℝ) (σ : Fin n → Bool),
    (∀ i ∈ s, x i ∈ Set.Icc 0 U) → Separated s x → (∀ i, 0 < m i) →
      ∀ (t : ℝ) (a : Fin n → Style),
        off s m (fun i j =>
          center P X (echoTracks S θ) χ (x i) (x j) (mark true (σ i) (σ j)) t (a i,a j)
            - X⁻¹/8) ≤ X^10/2 * ∑ i ∈ s, m i ^ 2

lemma deliver35 (hS : Sᶜ.Finite) (h : OriginBound θ χ) (z : OriginBound θ clear)
    (P : Palette) (hX : 1 ≤ X) (U : ℝ) (b : HalfCenter35 S θ χ X U P) :
    CellBound S θ χ true P X U (X^10/2) 0 1 := by
  obtain ⟨G,w⟩ := far_echo hS h z P hX U
  refine ⟨G,1,one_pos,?_⟩
  intro p _ hp k hk _
  let g := 2 * (k:ℝ) * logp p
  have hg : G ≤ g := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact hp.le.trans (le_mul_of_one_le_left (logp_pos _).le (by linarith))
  refine ⟨echoTracks S θ,?_⟩
  intro n s x m σ hx hs hm t a
  refine le_trans ?_ (b n s x m σ hx hs hm t a)
  unfold off
  apply sum_le_sum
  intro q hq
  obtain ⟨l,r,_⟩ := mem_offDiag.mp hq
  apply mul_le_mul_of_nonneg_left _ (mul_pos (hm _) (hm _)).le
  have e : |x q.2-x q.1| ≤ U := abs_le.mpr
    ⟨by linarith [(hx _ l).2,(hx _ r).1],by linarith [(hx _ r).2,(hx _ l).1]⟩
  let i := mark true (σ q.1) (σ q.2)
  have hi : |i| = 1 := by unfold i mark; split <;> norm_num
  by_cases lt : x q.1 < x q.2 <;> simp only [Palette.sortedScore,center,lt,↓reduceIte]
  · have aux := w g hg (x q.1) (x q.2) i t (a q.1,a q.2) e hi
    dsimp only [g,i] at aux
    linarith only [aux]
  · have aux := w g hg (x q.2) (x q.1) i t (a q.1,a q.2).swap (by rwa [abs_sub_comm]) hi
    dsimp only [g,i] at aux
    linarith only [aux]

end ShortPhase.TailSquare.Long

namespace ShortPhase.TileLift
open ShortPhase.TailSquare.Long FlipHarm.Conductor.ZeroSquare

private lemma half_join35 {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color} {X : ℝ}
    {n : ℕ} (s : Finset (Fin n)) (x m : Fin n → ℝ) (σ : Fin n → Bool)
    (t : ℝ) (a : Fin n → Style) (P : Palette) (R : Tracks S θ) (hm : ∀ i, 0 < m i)
    (b : bankForm s x m t a S P X ≤ X^10/4 * ∑ i ∈ s, m i ^ 2)
    (u : angleForm s x m σ t a R P χ true ≤ X^10/8 * ∑ i ∈ s, m i ^ 2)
    (v : jitWeight X * angleForm s x m σ t a R (enlarged P X) clear false ≤
      X^10/8 * ∑ i ∈ s, m i ^ 2) (hx : 0 < X) :
    off s m (fun i j =>
      center P X R χ (x i) (x j) (mark true (σ i) (σ j)) t (a i,a j) - X⁻¹/8)
      ≤ X^10/2 * ∑ i ∈ s, m i ^ 2 := by
  rw [center_sum]
  have hn : 0 ≤ off s m (fun _ _ => X⁻¹/8) :=
    sum_nonneg fun p _ => mul_nonneg (mul_pos (hm _) (hm _)).le (by positivity)
  linarith only [b,u,v,hn]

theorem half_center35 {T : Set Nat.Primes} {φ : Nat.Primes → ℝ} {ψ : Color}
    (h : SpectralFamily33 T φ ψ) (z : SpectralFamily33 T φ clear) :
    ∀ᶠ X : ℝ in atTop, ∀ P : Palette, P.n = 1 → HalfCenter35 T φ ψ X (X^27) P := by
  obtain ⟨C,K,hC,H⟩ := h
  obtain ⟨D,L,hD,Z⟩ := z
  let A := 4 * (K + 8*C*billConstant)
  let B := 4 * (L + 8*D*billConstant)
  obtain ⟨R,hR,hbank⟩ := ShortPhase.DirectBank.endpoint33 GaussianFoundations.Main.riemann
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (8*A),
    eventually_ge_atTop (8*B), ShortPhase.DirectBank.eventual_bank33 hR.le hbank]
    with X hx hA hB bank Q hn
  intro N b y r τ ran sep hr u v
  have pos : 0 < X := by linarith
  have hx0 : bankForm b y r u v T Q X ≤ X^10/4 * ∑ i ∈ b, r i ^ 2 :=
    bank T Q u (X^27) b y r v (by positivity) ran sep.spaced hr
  have hx' : X ≤ X^10 := le_self_pow₀ hx (by decide)
  have nn : 0 ≤ ∑ i ∈ b, r i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine half_join35 b y r τ u v Q (echoTracks T φ) hr hx0 ?_ ?_ pos
  · have s := angleForm_le_of_spectral Q v b y r τ u T φ ψ hn hC
      (H Q hn N b y r τ sep.spaced hr u v)
    exact s.trans (mul_le_mul_of_nonneg_right (show A ≤ X^10/8 by linarith) nn)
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
    have w := s.trans (mul_le_mul_of_nonneg_right (show B ≤ X^10/8 by linarith) nn)
    exact (mul_le_mul_of_nonneg_left w (jitWeight_nonneg X)).trans
      (mul_le_of_le_one_left (mul_nonneg (by positivity) nn) jw)

theorem port_hot35 (e : Env) :
    ∀ᶠ X : ℝ in atTop, ∀ P : Palette, P.cap ≤ 4 * X^4 →
      (∀ a : ℝ, 2 * X^4 ≤ P.c a) → P.n = 1 →
      CellBound (e.bad : Set Nat.Primes)ᶜ e.θ e.flip true P X (X^27) (X^10/2) 0 1 := by
  have obtainSpec (E : Env) := spectral_family33 E (E.bad : Set Nat.Primes)ᶜ
    (by rw [compl_compl]; exact E.bad.finite_toSet) (fun _ hp => hp)
  have sc := obtainSpec (squareTwist e)
  have oc := origin_from_lift (squareTwist e)
  rw [squareTwist_color] at sc oc
  filter_upwards [eventually_ge_atTop (1:ℝ),half_center35 (obtainSpec e) sc]
    with X hx h P _ _ hn
  exact deliver35 (by rw [compl_compl]; exact e.bad.finite_toSet)
    (origin_from_lift e) oc P hx (X^27) (h P hn)

end ShortPhase.TileLift
end

theorem Conjectures.Bsd.PortHotSpin : (by
  classical
  exact ∀ e : Conjectures.Bsd.SeedEc.Env, ∀ᶠ X : ℝ in Filter.atTop, ∀ P : Conjectures.Bsd.SeedTests.Window.Palette, P.cap ≤ 4 * X^4 → (∀ a : ℝ, 2 * X^4 ≤ P.c a) → P.n = 1 → Conjectures.Bsd.SeedTests.Window.CellBound (e.bad : Set Nat.Primes)ᶜ e.θ e.flip true P X (X^27) (X^10 / 2) 0 1) := by
  exact ShortPhase.TileLift.port_hot35
