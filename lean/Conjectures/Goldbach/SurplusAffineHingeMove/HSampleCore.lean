import Conjectures.Goldbach.SurplusAffineHingeMove.HSLocal
import Conjectures.Goldbach.SurplusAffineHingeMove.HSAverage
namespace NianAffineMove
open Finset Filter
noncomputable section

def SampleLaw : Prop :=
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s w : ℕ) (P : Finset ℕ) (b : Bool) (h A k : ℝ),
      1≤s → (s:ℝ)^2 ≤ Real.log N → 1≤w → w≤N → |h|≤1 → |A|≤2 → (k=1 ∨ k= -1) →
      (∀ p∈P, p.Prime ∧ p≤N ∧ 1≤2*(s:ℝ)*u N p) →
      (∑ p∈P, oddEuler p / (p:ℝ) * swing b h (G N w) (A+k*u N p)) ≤
        C*s*((∫ t in (-4:ℝ)..4, swing b h (G N w) t) + (2:ℝ)^w.primeFactors.card / (Real.log N)^8)

namespace HS
theorem samples (input : ∃ C : ℝ, 0 < C ∧ PrimeInterval C) : SampleLaw := by
  obtain ⟨C,hC,hshort⟩ := input
  refine ⟨256*C,by positivity,?_⟩
  filter_upwards [wide_eventually] with N hN
  intro s w P b h A k hs hs' _ _ _ hA hk hP
  have hs0 : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have hw := hN s hs0 hs'
  set L := Real.log N
  have hl : 1 ≤ L := by linarith [hw.1]
  have hL := zero_lt_one.trans_le hl
  let r := 1/L^8
  let D := (2:ℝ)^w.primeFactors.card
  let z := fun p : ℕ => A+k*u N p
  have hr : 0 < r := by unfold r; positivity
  have hu (p : ℕ) (hp : p ∈ P) : 0 ≤ u N p ∧ u N p ≤ 1 := by
    unfold u
    exact ⟨div_nonneg (Real.log_natCast_nonneg _) hL.le,
      (div_le_one hL).mpr (Real.log_le_log (Nat.cast_pos.mpr (hP p hp).1.pos)
        (Nat.cast_le.mpr (hP p hp).2.1))⟩
  have hz (p : ℕ) (hp : p ∈ P) : |z p| ≤ 3 := by
    have hp' := hu p hp
    have hA' := abs_le.mp hA
    unfold z
    rcases hk with rfl|rfl <;> rw [abs_le] <;> constructor <;>
      linarith [hp'.1,hp'.2,hA'.1,hA'.2]
  have hm (t : ℝ) :
      (∑ p ∈ P.filter (fun p => t ∈ Set.Ioc (z p) (z p+r)),
        oddEuler p / (p:ℝ)) ≤ (16*C*s)*r := by
    apply cluster hC hshort hw
    · intro p hp
      have hb := hP p (mem_filter.mp hp).1
      exact ⟨hb.1,hb.2.2⟩
    intro p hp q hq
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    change u N q - u N p ≤ r
    change A+k*u N p < t ∧ t ≤ A+k*u N p+r at hp'
    change A+k*u N q < t ∧ t ≤ A+k*u N q+r at hq'
    rcases hk with rfl|rfl <;> linarith [hp'.1,hp'.2,hq'.1,hq'.2]
  let f := swing b h (G N w)
  have hd : 0 < D := by unfold D; positivity
  have hav := smear P (fun p => oddEuler p / p) z f (2*D) (16*C*s) r
    (by positivity) hr ((div_le_one (by positivity)).mpr (one_le_pow₀ hl))
    (fun p _ => div_nonneg (oddEuler_positive p).le (Nat.cast_nonneg p)) hz
    (swing_G_cont b h N w) (swing_nonneg b h _) (swing_G_lip b h N w) hm
  have hi : 0 ≤ ∫ t in (-4:ℝ)..4, f t := intervalIntegral.integral_nonneg
    (by norm_num) (fun x _ => swing_nonneg _ _ _ x)
  change _ ≤ 256*C*s*((∫ t in (-4:ℝ)..4, f t) + D/L^8)
  apply hav.trans
  rw [div_eq_mul_one_div D]
  change _ ≤ 256*C*s*((∫ t in (-4:ℝ)..4, f t) + D*r)
  linarith only [mul_nonneg (show 0 ≤ C*s by positivity) hi]
end HS
end
end NianAffineMove
