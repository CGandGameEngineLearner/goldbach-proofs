import Conjectures.EdgePublic.FerroHalfCircleClockTail.SpinHue

noncomputable section
namespace FTOD.HC
open Finset HalfPulse Filter
open scoped Classical Topology

def center (l : ℕ) (β t : ℝ) (D : ℕ) (x : X l) :=
  ∑ u : Spins l D, ((∑ p, joint β t p u) / part l β t) * proxy (small β D) x u

namespace Spin
variable {l D : ℕ} {β t ε d : ℝ}

lemma regroup (f : X l → ℝ) :
    ∑ x, f x = ∑ k, ∑ x : Class l k, f x.val := by
  rw [← (Equiv.sigmaFiberEquiv (hue (l:=l))).sum_comp, Fintype.sum_sigma]
  rfl

def grouped (D : ℕ) (β t : ℝ) (a : X l → ℝ) (u : Spins l D) (k : Fin 3) :=
  ∑ x : Class l k, a x.val * (proxy (small β D) x.val u - center l β t D x.val)

def scale (D : ℕ) (d : ℝ) := d / ((D:ℝ)+1) / 3

lemma scale_mul (D : ℕ) (d t : ℝ) : 3 * (scale D d * t) = d * rate D t := by
  unfold scale rate
  ring

lemma cost_class (hD : 0 < D) (hb : 0 < β) (he : 0 < ε) (hd : 0 < d)
    (hp : Price (Box D) (read D (small β D)) (ε/3) d)
    (ht : 0 < t) (ht' : t ≤ 1) {a : X l → ℝ} (ha : ∀ x, |a x| ≤ 1) (k : Fin 3) :
    ∑ u, freq l D β t u * Real.exp (d*rate D t * grouped D β t a u k) ≤
      Real.exp (ε * (scale D d * t) * V l) := by
  have hu := group_calm hD hb ht ht' hp l k (fun x => a x.val) (fun x => ha _)
  apply le_trans hu
  rw [Real.exp_le_exp,← scale_mul,show ε/3 * (3 * (scale D d * t)) =
    ε * (scale D d * t) by ring]
  unfold scale
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  norm_cast
  exact (Fintype.card_subtype_le _).trans_eq (volume_card _)

lemma combine (hD : 0 < D) (hb : 0 < β) (he : 0 < ε) (hd : 0 < d)
    (hp : Price (Box D) (read D (small β D)) (ε/3) d)
    (ht : 0 < t) (ht' : t ≤ 1) {a : X l → ℝ} (ha : ∀ x, |a x| ≤ 1) :
    ∑ u, freq l D β t u * Real.exp (scale D d * t *
      ∑ x, a x * (proxy (small β D) x u - center l β t D x)) ≤
    Real.exp (ε * (scale D d * t) * V l) := by
  let P := fun _ : Fin 3 => (1:ℝ)/3
  have hw : ∀ i, 0 ≤ P i := fun _ => by unfold P;norm_num
  have hs : ∑ i, P i = 1 := by norm_num [P]
  let G (u : Spins l D) (k : Fin 3) := d * rate D t * grouped D β t a u k
  have heq (u : Spins l D) :
      scale D d * t * (∑ x, a x * (proxy (small β D) x u - center l β t D x)) =
      ∑ k, P k * G u k := by
    rw [regroup,Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold G grouped P
    rw [← scale_mul]
    ring
  simp_rw [heq]
  refine (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (Scalar.exp_avg hw hs (G u)) (freq_nonneg hD hb u)).trans ?_
  simp only [mul_sum,mul_left_comm (freq _ _ _ _ _) (P _)]
  rw [sum_comm]
  apply le_trans (b:=∑ k, P k * Real.exp (ε * (scale D d * t) * V l))
  · refine sum_le_sum fun k _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (cost_class hD hb he hd hp ht ht' ha k) (hw k)
  · rw [← sum_mul,hs,one_mul]

end Spin

open Spin
theorem spin_cost {D : ℕ} (hD : 0 < D) {β ε : ℝ} (hb : 0 < β) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ (l : ℕ) (t : ℝ), 0 < t → t ≤ 1 →
      ∀ a : X l → ℝ, (∀ x, |a x| ≤ 1) →
      ∑ u : Spins l D, ((∑ p, joint β t p u) / part l β t) *
        Real.exp (d*t*∑ x, a x*(proxy (small β D) x u - center l β t D x)) ≤
        Real.exp (ε*(d*t)*V l) := by
  have hs : 0 ≤ small β D := by unfold small; positivity
  have h := cheap_any _ (read_abs D hs) (ε/3) (by positivity)
  obtain ⟨d,hd,hp⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and h).exists
  refine ⟨Spin.scale D d,by unfold Spin.scale;positivity,?_⟩
  intro l t ht ht' a ha
  exact Spin.combine hD hb he hd hp ht ht' ha

end FTOD.HC
