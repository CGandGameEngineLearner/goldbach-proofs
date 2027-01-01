import Conjectures.EdgePublic.FerroHalfCircleClockTail.Blend
import Conjectures.EdgePublic.FerroHalfCircleClockTail.KernelSlab

noncomputable section
namespace FTOD.HC
open Filter Finset Equiv Function
open scoped Classical
variable {l D : ℕ} {s q t β : ℝ}

def fee (D : ℕ) (β t q : ℝ) (a : X l → ℝ) :=
  expect D β t (fun p _ => Tilt a q p)

lemma exp_mono (hb : 0 < β) {f g : Path l D → Spins l D → ℝ}
    (h : ∀ p u, f p u ≤ g p u) : expect D β t f ≤ expect D β t g :=
  sum_le_sum fun p _ => sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h p u) (joint_nn hb p u)

lemma exp_mul (c : ℝ) (β t : ℝ) (f : Path l D → Spins l D → ℝ) :
    expect D β t (fun p u => c*f p u) = c * expect D β t f := by
  simp only [expect,Finset.mul_sum,mul_left_comm c]

lemma exp_abs (hb : 0 < β) (f : Path l D → Spins l D → ℝ) :
    |expect D β t f| ≤ expect D β t (fun p u => |f p u|) := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans ?_
  exact le_of_eq (sum_congr rfl fun u _ => by rw [abs_mul,abs_of_nonneg (joint_nn hb p u)])

lemma exp_const (hb : 0 < D) (β t c : ℝ) :
    expect (l:=l) D β t (fun _ _ => c) = c * part l β t := by
  rw [expect_plain,← sum_mul,sum_law hb,mul_comm]
  rfl

lemma fee_nonneg (hb : 0 < β) (t q : ℝ) (D : ℕ) (a : X l → ℝ) :
    0 ≤ fee D β t q a :=
  sum_nonneg fun p _ => sum_nonneg fun u _ => mul_nonneg (joint_nn hb p u) (Real.exp_pos _).le

def actual (a c : X l → ℝ) (A : Finset (E l)) := ∑ x, a x * (miss x A-c x)

def ideal (s : ℝ) (a c : X l → ℝ) (u : Spins l D) := ∑ x, a x * (proxy s x u-c x)

lemma unpaid (hb : 0 < β) (hd : 0 < D) (hs : small β D ≤ 1)
    (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (t : ℝ) (x : X l) :
    |expect D β t (fun p u => Tilt a q p * (miss x (seen p)-proxy (small β D) x u))| ≤
      (4 * error β D + 3*q) * fee D β t q a := by
  let b := update a x 0
  have hh : ∀ y, |b y| ≤ 1 := by
    intro y
    by_cases h : y = x
    · simp [b,h]
    simpa only [b,update_of_ne h] using ha y
  let f (p : Path l D) (u : Spins l D) := miss x (seen p)-proxy (small β D) x u
  have hu (p : Path l D) : |Tilt b q p - Tilt a q p| ≤ 3*q * Tilt a q p :=
    tilt_rel a ha hq hq' x p
  have hF : fee D β t q b ≤ 4*fee D β t q a := by
    rw [fee,fee,← exp_mul]
    apply exp_mono hb
    intro p _
    have hP : 0 < Tilt a q p := Real.exp_pos _
    linarith only [(abs_le.mp (hu p)).2,mul_le_mul_of_nonneg_right hq' hP.le]
  have hz : |expect D β t (fun p u => Tilt b q p * f p u) -
      expect D β t (fun p u => Tilt a q p * f p u)| ≤ 3*q*fee D β t q a := by
    rw [expect_sub,fee,← exp_mul]
    apply (exp_abs hb _).trans
    apply exp_mono hb
    intro p u
    rw [← sub_mul,abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hu p)
    obtain ⟨h1,h2⟩ := miss_unit x (seen p)
    obtain ⟨h3,h4⟩ := proxy_unit (show 0 ≤ small β D by unfold small;positivity) x u
    unfold f
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have he := blend_bound hb hd hs b hh ((abs_of_pos hq).le.trans hq') t x (by simp [b])
  have hf := he.trans (mul_le_mul_of_nonneg_left hF (show 0 ≤ error β D by unfold error;positivity))
  change |expect D β t (fun p u => Tilt b q p * f p u)| ≤ _ at hf
  change |expect D β t (fun p u => Tilt a q p * f p u)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hf).1,(abs_le.mp hf).2,(abs_le.mp hz).1,(abs_le.mp hz).2]

lemma sum_gap (hb : 0 < β) (hd : 0 < D) (hs : small β D ≤ 1)
    (a c : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) (hq : 0 < q) (hq' : q ≤ 1) (t : ℝ) :
    expect D β t (fun p _ => Tilt a q p * actual a c (seen p)) -
    expect D β t (fun p u => Tilt a q p * ideal (small β D) a c u) ≤
      (4 * error β D + 3*q) * V l * fee D β t q a := by
  rw [expect_sub]
  have h := sum_le_sum (s:=univ) (fun x _ => show
      a x * expect D β t (fun p u => Tilt a q p * (miss x (seen p)-proxy (small β D) x u)) ≤
      (4 * error β D + 3*q) * fee D β t q a from by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha x)).trans (unpaid hb hd hs a ha hq hq' t x))
  rw [sum_const,card_univ,volume_card,nsmul_eq_mul,mul_left_comm,← mul_assoc] at h
  refine le_trans (le_of_eq ?_) h
  simp only [expect,actual,ideal,← mul_sub,← sum_sub_distrib,sub_sub_sub_cancel_right,
    Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by ring

end FTOD.HC
