import Conjectures.EdgePublic.FerroFixedLengthConcentration.ReadAtom
import Conjectures.EdgePublic.FerroFixedLengthConcentration.ReadWeight

noncomputable section
namespace FTOD.FLC.Read
open Finset Equiv Function FixedClock
open scoped Classical
variable {l D : ℕ} {β s t δ : ℝ}
lemma dye_pos (p : FixedClock.Path l D) (u : Spins l D) (t : ℝ) : 0 ≤ dye t p u :=
  ite_nonneg (Real.exp_pos _).le le_rfl



variable {z : Slot l D} {F : Bits l D → Spins l D → ℝ} {P : FixedClock.Path l D → ℝ}

lemma probe_bound (hf : ∀ b u, |F b u| ≤ 1) (s : ℝ)
    (z : Slot l D) (p : FixedClock.Path l D) (u : Spins l D) :
    |probe s z F p u| ≤ |bit p z - chance s u z| := by
  rw [probe,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf _ _)

lemma probe_one (hs : 0 < s) (hf : ∀ b u, |F b u| ≤ 1)
    (z : Slot l D) (p : FixedClock.Path l D) (u : Spins l D) : |probe s z F p u| ≤ 1 := by
  apply (probe_bound hf s z p u).trans
  obtain ⟨hu,hu'⟩ := chance_unit hs.le u z
  unfold bit
  split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma probe_small (hs : 0 < s) (hf : ∀ b u, |F b u| ≤ 1)
    (p : FixedClock.Path l D) (u : Spins l D) (hw : Half z.2 (p z.1)) (hv : valid p u) :
    |probe s z F p u| ≤ s := by
  apply (probe_bound hf s z p u).trans
  have h0 : bit p z = 0 := by simp [bit,mask,hw.1]
  rw [h0,zero_sub,abs_neg,abs_of_nonneg (chance_unit hs.le u z).1]
  unfold chance
  split
  · exact div_le_self hs.le (by linarith)
  have h1 := hv z.1
  rcases hw.2 with hh | hh <;> simp [h1,hh,hs.le]

def mean (t s : ℝ) (z : Slot l D) (F : Bits l D → Spins l D → ℝ) (p : FixedClock.Path l D) :=
  ∑ u, dye t p u * probe s z F p u

lemma mean_bound (t s : ℝ) (z : Slot l D) (F : Bits l D → Spins l D → ℝ)
    (p : FixedClock.Path l D) {b : ℝ} (h : ∀ u, valid p u → |probe s z F p u| ≤ b) :
    |mean t s z F p| ≤ b * weight t (net p) := by
  rw [mean,← sum_dye,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  by_cases hp : valid p u
  · rw [abs_mul, abs_of_nonneg (dye_pos _ _ _),mul_comm b]
    exact mul_le_mul_of_nonneg_left (h u hp) (dye_pos _ _ _)
  simp [dye,hp]

lemma mean_one (hs : 0 < s) (hf : ∀ b u, |F b u| ≤ 1) (t : ℝ)
    (z : Slot l D) (p : FixedClock.Path l D) :
    |mean t s z F p| ≤ weight t (net p) := by
  simpa only [one_mul] using mean_bound t s z F p (b:=1) (fun u _ => probe_one hs hf z p u)

lemma mean_cancel (hs : 0 < s) (t : ℝ) (z : Slot l D)
    (hi : ∀ (a b : Bits l D) u, (∀ z', z' ≠ z → a z' = b z') → F a u = F b u)
    (p : FixedClock.Path l D) (w : W l) (hw : Clear z.2 w) :
    mean t s z F (update p z.1 w) +
      s * mean t s z F (update p z.1 (tick z.2 w)) = 0 := by
  rw [mean,mean,Finset.mul_sum,← sum_add_distrib]
  exact sum_eq_zero fun u _ => atom hs t z F hi p w hw u

lemma price_tick (hp : SafeTilt δ P) (p : FixedClock.Path l D) (i : T D) (w : W l) (e : E l) :
    |P (update p i (tick e w)) - P (update p i w)| ≤ δ * P (update p i w) := by
  simpa only [mul_one,tick,Prod.mk.eta] using hp.2 p i w.1 1 w.2 e

theorem test_one (hp : SafeTilt δ P) (hs : 0 < s) (t : ℝ) (z : Slot l D)
    (hf : ∀ b u, |F b u| ≤ 1) (p : FixedClock.Path l D) :
    |P p * mean t s z F p| ≤ cap t P p := by
  rw [abs_mul,abs_of_nonneg (hp.1 p)]
  exact mul_le_mul_of_nonneg_left (mean_one hs hf _ _ _) (hp.1 p)

theorem test_small (hp : SafeTilt δ P) (hs : 0 < s) (t : ℝ) (z : Slot l D)
    (hf : ∀ b u, |F b u| ≤ 1) (p : FixedClock.Path l D) (hw : Half z.2 (p z.1)) :
    |P p * mean t s z F p| ≤ s * cap t P p := by
  rw [abs_mul,abs_of_nonneg (hp.1 p),cap,mul_left_comm s]
  exact mul_le_mul_of_nonneg_left (mean_bound t s z F p (fun u => probe_small hs hf p u hw))
    (hp.1 p)

theorem test_clear (hp : SafeTilt δ P) (hs : 0 < s) (t : ℝ) (z : Slot l D)
    (hf : ∀ b u, |F b u| ≤ 1)
    (hi : ∀ (a b : Bits l D) u, (∀ z', z' ≠ z → a z' = b z') → F a u = F b u)
    (p : FixedClock.Path l D) (w : W l) (hw : Clear z.2 w) :
    let G := fun v => P v * mean t s z F v
    |G (update p z.1 w) + s * G (update p z.1 (tick z.2 w))| ≤
      δ * cap t P (update p z.1 w) := by
  let a := update p z.1 w
  let b := update p z.1 (tick z.2 w)
  have he : s * mean t s z F b = -mean t s z F a :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (mean_cancel hs t z hi p w hw))
  dsimp only
  rw [mul_left_comm s,he,mul_neg,← sub_eq_add_neg,← sub_mul,abs_mul,
    abs_sub_comm,cap,← mul_assoc]
  exact mul_le_mul (price_tick hp p z.1 w z.2) (mean_one hs hf t z a) (abs_nonneg _)
    ((abs_nonneg _).trans (price_tick hp p z.1 w z.2))

lemma test_sum (β t s : ℝ) (P : FixedClock.Path l D → ℝ) (z : Slot l D)
    (F : Bits l D → Spins l D → ℝ) :
    (∑ p, ∑ u : Spins l D, FLC.joint β t p u *
      (P p * (bit p z - chance s u z) * F (mask p) u)) =
      ∑ p, FLC.law β p * (P p * mean t s z F p) := by
  refine sum_congr rfl fun p _ => ?_
  rw [mean,Finset.mul_sum,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by rw [FLC.joint,probe]; ring

end FTOD.FLC.Read
