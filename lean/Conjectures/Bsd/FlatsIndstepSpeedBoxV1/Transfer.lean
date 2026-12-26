import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.WidthBook
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Twin

/- Adapted from openai/math, Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Transfer.lean
   Uses the Goldbach interfaces and explicit inequalities. -/
noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp Radix RadixWire
open scoped Classical

-- Large nested data types

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
private lemma scalar {L H m : ℕ} {I : Type} [Fintype I]
    {l h : I → ℕ} {u : I → ℚ}
    (b : BalanceV3 L H m l h u)
    (z : ℤ) (s : SignType) (lp : 1 ≤ L) :
    BalanceV3 L H (z.natAbs + m) l h (fun i => (2 ^ z * (s : ℚ)) * u i) := by
  apply b.scalar
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ z)]
    apply (mul_le_mul_of_nonneg_left (Coeff.sign s).bound (by positivity)).trans
    rw [pow_zero, mul_one, ← zpow_natCast]
    exact pow2_zmono (by omega)
  · apply (EntV3.power.mul (EntV3.whole (Coeff.sign s).whole)).mono
    have : z.natAbs ≤ L * z.natAbs := Nat.le_mul_of_pos_left _ lp
    omega

namespace Data
variable {c : Scale} (g : Data c) (f : Focus c)

variable (x : g.Input f) (π : Perm f)

private lemma mass_total {D : Type} [Fintype D] (l : Slot f → Request g.Vertex D)
    (hm : ∀ i, (l i).mass ≤ f.w * g.P ^ shield 700) :
    (∑ i, g.N * (l i).mass) ≤ f.hop * c.r0 ^ shield 1000 := by
  refine (Finset.sum_le_sum (fun i _ => g.stamp_bound f (hm i) g.N_small le_rfl)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Slot, Fintype.card_fin, smul_eq_mul,
    Focus.hop, mul_assoc, le_refl]

lemma book_width_hop : width (g.Book₁ f) ≤ f.hop := by
  refine (g.width_book₁ f).trans (Nat.mul_le_mul_left _ ?_)
  rw [f.w_eq]
  have hd := c.s_pos.trans_le f.d_low
  apply le_trans _ (Nat.le_mul_of_pos_left _ hd)
  rw [c.s_eq, shield_eq]
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 30).trans
    (Nat.pow_le_pow_right (by positivity) (by decide))

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
private lemma first (matchP : g.Matches f x π) :
    BalanceV3 (L1 c) (H1 c) (boxGuess f)
      (fun s => s.meter false false) (fun s => s.meter false true)
      (fun s => 2 ^ s.exp.val * g.coeff f s x) := by
  have b := (g.outer f).balance (g.pins₁ f x π) (fun _ => g.sound₁ f)
  have b' := scalar b 0 (check (g.Paired₂ f x)) (L1_pos c)
  rw [zpow_zero, one_mul] at b'
  apply (b'.mono (n := boxGuess f) (by
    simp only [Int.natAbs_zero, zero_add]
    exact (g.mass_total f _ (fun _ => g.mass₁ f)).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (r0_pos c) (by rw [shield_eq,shield_eq]; decide))))).transfer
  intro t
  apply (g.coeff_tests f x π matchP
    (fun s => t (s.meter false false) (s.meter false true))).trans
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← g.integrate, Finset.sum_mul]
  rfl

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
private lemma freeze (K : g.Book₁ f) :
    Side (L2 c) (H2 c) (f.hop * c.r ^ (shield 10000))
      (fun H => (g.score f K H).meter)
      (g.weighted f x π K) := by
  apply Side.fixed _ (fun j => ∑ i, if j then (K i).hi.val else (K i).lo.val)
    (fun _ => rfl)
  rw [funext (g.weighted_eq f x π K)]
  refine BalanceV3.sum (fun Y => scalar
      ((g.inner f K).balance (g.pins₂ f x π K Y) (fun _ => g.sound₂ f _))
      (exponent K) ((g.outer f).panel (g.pins₁ f x π) K Y) (L2_pos c)) ?_
  have hY := (Nat.clog_le_of_le_pow (Bus.card (g.Rolls f))).trans (g.width_rolls f)
  have hK := exponent_le K
  change (exponent K).natAbs ≤ Nat.card (Fin f.b) * (f.w * c.r ^ shield 1000) at hK
  rw [Nat.card_fin, ← mul_assoc] at hK
  have hH := g.mass_total f (fun i => g.order₂ f (g.color f (K i)))
    (fun i => g.mass₂ f _)
  have hp : 0 < c.r := (r0_pos c).trans_le (r0_r c)
  have up : c.r ^ shield 1000 ≤ c.r ^ 1100 :=
    Nat.pow_le_pow_right hp (by rw [shield_eq]; decide)
  have y := hY.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (r0_r c) _))
  have k' := hK.trans (Nat.mul_le_mul_left _ up)
  have h' := hH.trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (r0_r c) _).trans up))
  refine (Nat.add_le_add y (Nat.add_le_add k' h')).trans ?_
  calc
    _ = f.hop * (3 * c.r ^ 1100) := by unfold Focus.hop; ring
    _ ≤ f.hop * (c.r * c.r ^ 1100) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ ((by decide : 3 ≤ 16).trans c.r_large))
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [← pow_succ', shield_eq]
      exact Nat.pow_le_pow_right hp (by decide))

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
theorem balance :
    Twin c (boxGuess f) Score.meter (fun s => 2 ^ s.exp.val * g.coeff f s x) := by
  by_cases h : Function.Bijective x.1.dst
  · obtain ⟨π, m⟩ := g.has_perm f x h
    refine ⟨first g f x π m, ?_⟩
    have hh := (Nat.clog_le_of_le_pow (Bus.card (g.Book₁ f))).trans (g.book_width_hop f)
    have hp : 0 < c.r := (r0_pos c).trans_le (r0_r c)
    have h : f.hop + f.hop * c.r ^ shield 10000 ≤ boost c * boxGuess f := by
      have hb : f.hop ≤ f.hop * c.r ^ shield 10000 :=
        Nat.le_mul_of_pos_right _ (pow_pos hp _)
      calc
        _ ≤ f.hop * c.r ^ shield 10000 + f.hop * c.r ^ shield 10000 :=
          Nat.add_le_add_right hb _
        _ = 2 * (c.r ^ shield 10000 * f.hop) := by rw [← two_mul,mul_comm f.hop]
        _ ≤ c.r * (c.r ^ shield 10000 * f.hop) :=
          Nat.mul_le_mul_right _ ((by decide : 2 ≤ 16).trans c.r_large)
        _ ≤ _ := by
          rw [← mul_assoc, ← pow_succ']
          exact Nat.mul_le_mul (Nat.pow_le_pow_right hp (by rw [shield_eq,shield_eq]; decide))
            (Nat.le_mul_of_pos_right _ (pow_pos (r0_pos c) _))
    apply (Side.sigma (freeze g f x π) (n := boost c * boxGuess f)
      ((Nat.add_le_add_right hh _).trans h)).transfer
    intro t
    rw [Fintype.sum_sigma]
    exact g.coeff_tests f x π m _
  · simp only [g.coeff_bad _ _ h, mul_zero]
    exact Twin.zero

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
