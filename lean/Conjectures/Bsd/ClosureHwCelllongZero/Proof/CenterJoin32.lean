import Conjectures.Bsd.ClosureHwCelllongZero.Proof.LongZero31
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.HotDelete32
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.LongFromSpin32

noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.TailSquare.Long

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color} {X : ℝ}
  {n : ℕ} (s : Finset (Fin n)) (x m : Fin n → ℝ) (σ : Fin n → Bool)
  (t : ℝ) (a : Fin n → Style)

def bankForm (S : Set Nat.Primes) (P : Palette) (X : ℝ) :=
  off s m fun i j => if x i < x j then
    bankPair S P X (x i) (x j) t (a i,a j)
    else bankPair S P X (x j) (x i) t (a j,a i)

def angleForm (R : Tracks S θ) (P : Palette) (χ : Color) (spin : Bool) :=
  off s m fun i j => if x i < x j then
    angular P R χ (x i) (x j) (mark spin (σ i) (σ j)) t (a i,a j)
    else angular P R χ (x j) (x i) (mark spin (σ i) (σ j)) t (a j,a i)

theorem center_sum (P : Palette) (R : Tracks S θ) :
    off s m (fun i j =>
      center P X R χ (x i) (x j) (mark true (σ i) (σ j)) t (a i,a j) - X⁻¹/8) =
      bankForm s x m t a S P X + angleForm s x m σ t a R P χ true +
        jitWeight X * angleForm s x m σ t a R (enlarged P X) clear false -
        off s m (fun _ _ => X⁻¹/8) := by
  unfold bankForm angleForm off
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  have h : mark false (σ p.1) (σ p.2) = 1 := by simp [mark]
  unfold center
  have sw : (a p.1,a p.2).swap = (a p.2,a p.1) := rfl
  by_cases lt : x p.1 < x p.2 <;> simp only [lt, if_true, if_false, split_cell, sw, h] <;> ring

theorem assemble_center (P : Palette) (R : Tracks S θ) (hm : ∀ i, 0 < m i)
    (b : bankForm s x m t a S P X ≤ X^10/2 * ∑ i ∈ s, m i ^ 2)
    (u : angleForm s x m σ t a R P χ true ≤ X^10/4 * ∑ i ∈ s, m i ^ 2)
    (v : jitWeight X * angleForm s x m σ t a R (enlarged P X) clear false ≤
      X^10/4 * ∑ i ∈ s, m i ^ 2) (hx : 0 < X) :
    off s m (fun i j =>
      center P X R χ (x i) (x j) (mark true (σ i) (σ j)) t (a i,a j) - X⁻¹/8)
      ≤ X^10 * ∑ i ∈ s, m i ^ 2 := by
  rw [center_sum]
  have hn : 0 ≤ off s m (fun _ _ => X⁻¹/8) :=
    sum_nonneg fun p _ => mul_nonneg (mul_pos (hm _) (hm _)).le (by positivity)
  linarith only [b,u,v,hn]
end ShortPhase.TailSquare.Long
end

noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.TailSquare.Long

def AngularBound (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) :=
  ∀ᶠ X : ℝ in atTop, ∀ P : Palette, P.cap ≤ 4*X^4 → (∀ a, 2*X^4 ≤ P.c a) →
    P.n = 1 → ∀ (n : ℕ) (s : Finset (Fin n)) (x m : Fin n → ℝ) (σ : Fin n → Bool),
    (∀ i ∈ s, x i ∈ Set.Icc 0 (X^14)) → Separated s x → (∀ i, 0 < m i) →
    ∀ (t : ℝ) (a : Fin n → Style),
    angleForm s x m σ t a (echoTracks S θ) P χ true ≤ X^10/4 * ∑ i ∈ s, m i ^ 2 ∧
    jitWeight X * angleForm s x m σ t a (echoTracks S θ) (enlarged P X) clear false ≤
      X^10/4 * ∑ i ∈ s, m i ^ 2

theorem central_of_angles {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color}
    (h : AngularBound S θ χ) : Central S θ χ := by
  obtain ⟨C,hC,H⟩ := ShortPhase.DirectBank.endpoint33 GaussianFoundations.Main.riemann
  unfold AngularBound at h
  unfold Central
  filter_upwards [h, ShortPhase.DirectBank.eventual_bank33 hC.le H,
    eventually_gt_atTop (0:ℝ)] with X ha hb hx P cap low one
  intro n s x m σ hr hs hm t a
  obtain ⟨u,v⟩ := ha P cap low one n s x m σ hr hs hm t a
  refine assemble_center s x m σ t a P (echoTracks S θ) hm ?_ u v hx
  have z : bankForm s x m t a S P X ≤ X^10/4 * ∑ i ∈ s, m i ^ 2 :=
    hb S P t (X^14) s x m a (by positivity) hr hs.spaced hm
  exact z.trans (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ X^10 by positivity])
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem zero_if_angles (e : Env) (h : AngularBound (e.bad : Set Nat.Primes)ᶜ e.θ e.flip)
    (S : Set Nat.Primes) (hg : ∀ p ∈ S, p ∉ e.bad) (hs : Sᶜ.Finite) :
    CellLong S e.θ e.flip 0 := by
  have b := cellLong_zero e (S := (e.bad : Set Nat.Primes)ᶜ)
    (by rw [compl_compl]; exact e.bad.finite_toSet) (central_of_angles h)
  obtain ⟨d,hd,k,hk,H⟩ := b (-1) (by norm_num)
  intro c hc
  refine ⟨0,by simpa using hc.le,k,hk,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with X hw hx P cap low one
  have sp : CellBound S e.θ e.flip true P X (X^(k+3)) (X^10) 0 1 :=
    HotDelete32.delete (fun {p} hp => hg p hp) cap (hw P cap low one).1
  exact ⟨sp,LongFromSpin32.weaken (LongFromSpin32.forget sp)
    (pow_le_pow_right₀ hx (by omega : 10 ≤ k))⟩
end ShortPhase.TailSquare.Long
end
