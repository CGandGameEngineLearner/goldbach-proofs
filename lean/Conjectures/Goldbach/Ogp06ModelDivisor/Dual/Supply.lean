import Conjectures.Goldbach.Ogp06ModelDivisor.Dual.Both

noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GoldbachQuasiRh
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Gain.Double

variable {H d q Q x y m n k N M h s i j b : ℕ} {L B C D R G E w t : ℝ}
  {β γ σ : ℕ → ℂ} {P U V : ℕ → Prop} {F : ℕ → ℝ} {Z : Column}
open Real (log)
variable {Λ : Source}

variable {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S T : Finset ℕ}

def longWave (F : ℕ → ℝ) (H : ℕ) (C : ℝ) (S T : Finset ℕ) :=
  late (longPart F H C S T) H (log H ^ (C+C+1+1))

theorem supply (f : Form N k χ a) (hn : ¬ CM a) (hc : 1 ≤ C)
    (θ : ℕ → ℝ) (p : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ w ≥ log H, (log H ^ (p:ℝ))^3 ≤ w →
      w ≤ sizeAt (95/100) H → ∀ T : Finset ℕ, Cut H (primes w) T →
        low θ p H (longWave (wt k a) H C (primes w) T) ∧
        ∀ n, ‖longWave (wt k a) H C (primes w) T n‖ ≤ 1 := by
  filter_upwards [long_saves f hn hc (need θ p - 1),logs.eventually_ge_atTop 1,
    compare_power 2 (show need θ p - 1 < need θ p by linarith),eventually_gt_atTop 0]
    with H hh hl ht hH w hw hw' hw'' T hT
  obtain ⟨ha,hb⟩ := hh w hw hw'' T hT
  have hg := Real.one_le_rpow hl (show 0 ≤ C+C+1+1 by linarith)
  refine ⟨?_,late_unit (zero_lt_one.trans_le hg) hb H⟩
  intro q hq hq' P hp x
  exact (late_prefix ha hH hg q hq (hq'.trans hw') P hp x).trans
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg x))

open OGP.Shift ASingle

theorem paired (f : Form N k χ a) (hn : ¬ CM a) (hc : 1 ≤ C)
    {θ : ℕ → ℝ} (ht : ∀ p, 0 ≤ θ p) {b : ℕ} (hb : 0 < b) :
    ∃ k₁ k₂ : ℕ, ∀ᶠ p : ℕ in atTop, ∀ᶠ H : ℕ in atTop,
      ∀ w ≥ log H, (log H ^ (p:ℝ))^3 ≤ w → w ≤ sizeAt (95/100) H →
      ∀ T : Finset ℕ, Cut H (primes w) T → ∀ (X : ℕ) (h : ℤ),
      h ≠ 0 → 4*(1+X+h.natAbs) < H → h.natAbs ∣ H → (h.natAbs:ℝ) ≤ log H →
      ∀ Z : Column, Gain.Fits (high θ p) poolParam H Z →
      ∃ i : ℕ, (i = k₁ ∨ i = k₂) ∧ DeltaTransfer.Cancellation
        ((indices h X).filter (Typical poolParam H i))
        (shifted (convSum Z.value (longWave (wt k a) H C (primes w) T)) h)
        (2*((H:ℝ)/(log H)^b)) := by
  obtain ⟨k₁,k₂,h⟩ := signed_cancel (meet ht) poolParam_pos poolParam_lt hb
  refine ⟨k₁,k₂,?_⟩
  filter_upwards [h] with p hp
  filter_upwards [hp,supply f hn hc θ p] with H hg ha w hw hw' hw'' T hT X l hl hx hd hL Z hz
  obtain ⟨h₁,h₂⟩ := ha w hw hw' hw'' T hT
  exact hg X l hl hx hd hL Z hz _ h₁ h₂

end OGP.Gain.Double
end
