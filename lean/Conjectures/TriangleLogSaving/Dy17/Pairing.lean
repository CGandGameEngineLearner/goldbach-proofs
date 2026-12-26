import Mathlib
import Conjectures.TriangleLogSaving.Dy17.Window

open Finset ArithmeticFunction Filter
open scoped BigOperators
noncomputable section
namespace DYSeparation

def liftW (L : ℝ) (f : ℝ → ℝ) (r : ℕ) := f (1 - normL L r)

def weighted (L : ℝ) (f : ℝ → ℝ) : AF :=
  ⟨fun r => sf r * liftW L f r, by simp⟩

def G (L : ℝ) (f : ℝ → ℝ) := weighted L f * li

def diffSum (n : ℕ) (w : ℕ → ℝ) := ∑ d ∈ n.divisors, mu d * w d

lemma abs_G (L : ℝ) (f : ℝ → ℝ) {n : ℕ} (hn : 0 < n) :
    |G L f n| = |diffSum n (liftW L f)| := by
  have he : G L f n = li n * diffSum n (liftW L f) := by
    unfold G diffSum
    rw [mulDiv, Finset.mul_sum]
    refine sum_congr rfl fun d hd => ?_
    change sf d * _ * li _ = _
    rw [sf_apply, li_pair hd]
    linear_combination mu d * liftW L f d * li n * li_sq (Nat.pos_of_mem_divisors hd).ne'
  rw [he, abs_mul, li_abs hn.ne', one_mul]

lemma ds_pair {p k n : ℕ} (hp : p.Prime) (hk : 0 < k) (hc : p.Coprime n) (w : ℕ → ℝ) :
    diffSum (p^k*n) w = diffSum n (fun r => w r - w (p*r)) := by
  let t (x : ℕ × ℕ) := mu (x.1*x.2) * w (x.1*x.2)
  have he : diffSum (p^k*n) w = ∑ x ∈ (p^k).divisors ×ˢ n.divisors, t x := by
    unfold diffSum
    rw [(hc.pow_left k).divisors_mul, sum_map, ← sum_attach _ t]
    rfl
  rw [he, sum_product, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  dsimp only [t]
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ']
  have hpc := hc.coprime_dvd_right (Nat.mem_divisors.mp hd).1
  have hh : ∀ i : ℕ, mu (p^i*d) = mu (p^i)*mu d :=
    fun i => (isMultiplicative_moebius.intCast (R := ℝ)).map_mul_of_coprime (hpc.pow_left i)
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hk)]
  · rw [hh, pow_zero, pow_one, one_mul, show mu p = -1 by simp [mu, intCoe_apply, moebius_apply_prime hp]]
    ring
  · intro i _ hi
    have hx : mu (p^(i+1)) = 0 := by
      simp [mu, intCoe_apply, moebius_apply_prime_pow hp (Nat.succ_ne_zero i), hi]
    rw [hh, hx, zero_mul, zero_mul]

lemma split_min {n : ℕ} (hn : 0 < n) (hn' : n ≠ 1) :
    ∃ a r : ℕ, 0 < a ∧ 0 < r ∧ n.minFac.Coprime r ∧ n.minFac^a * r = n := by
  let p := n.minFac
  have hp := Nat.minFac_prime hn'
  refine ⟨n.factorization p, n / p^n.factorization p, ?_, ?_, Nat.coprime_ordCompl hp hn.ne',
    Nat.mul_div_cancel' (Nat.ordProj_dvd n p)⟩
  · exact Nat.pos_of_ne_zero (by simp [Nat.factorization_eq_zero_iff, show p.Prime from hp,
      show p ∣ n from Nat.minFac_dvd n, show p ≠ 1 from hp.ne_one, hn.ne'])
  · exact Nat.div_pos (Nat.le_of_dvd hn (Nat.ordProj_dvd ..)) (pow_pos hp.pos _)

def charge (L : ℝ) (n : ℕ) := normL L n.minFac

def pairs (L : ℝ) (n : ℕ) :=
  ∑ d ∈ n.divisors, charge L d * charge L (n/d)

lemma charge_nn {L : ℝ} (hl : 0 < L) (n : ℕ) : 0 ≤ charge L n :=
  normL_nonneg hl _

lemma pairs_nn {L : ℝ} (hl : 0 < L) (n : ℕ) : 0 ≤ pairs L n :=
  sum_nonneg fun _ _ => mul_nonneg (charge_nn hl _) (charge_nn hl _)

lemma charge_le {L : ℝ} (hl : 0 < L) {a b : ℕ} (hb : b ≠ 1) (hd : b ∣ a) :
    charge L a ≤ charge L b :=
  div_le_div_of_nonneg_right (lg_mono (Nat.minFac_pos a)
    (Nat.minFac_le_of_dvd (Nat.minFac_prime hb).two_le ((Nat.minFac_dvd b).trans hd))) hl.le

lemma two_charges {L : ℝ} (hl : 0 < L) {a b r t n : ℕ}
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (h1 : n.minFac^a * r = n) (h2 : r.minFac^b * t = r)
    (hn' : n ≠ 1) (hr' : r ≠ 1) :
    ∑ _d ∈ t.divisors, charge L n * charge L r ≤ pairs L n := by
  have hq := Nat.minFac_prime hr'
  let w := fun d => r.minFac^b * d
  have hwd {d : ℕ} (hd : d ∈ t.divisors) : w d ∣ r := by
    rw [← h2]
    exact Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hd).1
  have hrn : r ∣ n := ⟨n.minFac^a, by rw [mul_comm, h1]⟩
  have hr : 0 < r := Nat.pos_of_dvd_of_pos hrn hn
  refine sum_le_sum_of_injOn w (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos b) h)
    (image_subset_iff.mpr fun d hd => Nat.mem_divisors.mpr ⟨(hwd hd).trans hrn,hn.ne'⟩) ?_
    (fun _ _ _ => mul_nonneg (charge_nn hl _) (charge_nn hl _))
  intro d hd
  have hw : 0 < w d := Nat.pos_of_dvd_of_pos (hwd hd) hr
  have hw' : w d ≠ 1 := by
    have : r.minFac ∣ w d := dvd_mul_of_dvd_left (dvd_pow_self _ hb.ne') _
    exact ne_of_gt (hq.one_lt.trans_le (Nat.le_of_dvd hw this))
  have he : n / w d ≠ 1 := by
    have hh : n.minFac ^ a ≤ n / w d := (Nat.le_div_iff_mul_le hw).mpr
      ((Nat.mul_le_mul_left _ (Nat.le_of_dvd hr (hwd hd))).trans_eq h1)
    exact ne_of_gt ((Nat.one_lt_pow ha.ne' (Nat.minFac_prime hn').one_lt).trans_le hh)
  rw [mul_comm (charge L n)]
  exact mul_le_mul (charge_le hl hw' (hwd hd)) (charge_le hl he (Nat.div_dvd_of_dvd ((hwd hd).trans hrn)))
    (charge_nn hl _) (charge_nn hl _)

lemma ds_one (w : ℕ → ℝ) : diffSum 1 w = w 1 := by
  simp [diffSum, mu, intCoe_apply, isMultiplicative_moebius.map_one]

lemma mu_abs (n : ℕ) : |mu n| ≤ 1 := by
  rw [show mu n = (moebius n : ℝ) from intCoe_apply]
  exact_mod_cast (abs_moebius_le_one (n := n))

lemma G_cost {θ L : ℝ} (w : Window θ) (ht : θ ≤ 1) (hl : 0 < L) {n : ℕ} (hn : 0 < n) :
    |G L w.f n| ≤ (1 : AF) n + w.C * (lm n/L + pairs L n) := by
  rw [abs_G _ _ hn, ArithmeticFunction.one_apply]
  have hpos := w.reg.pos
  by_cases hn' : n = 1
  · subst n
    rw [ds_one, if_pos rfl, liftW, show normL L 1 = 0 by simp [normL,lg],
        sub_zero, w.top _ ht, abs_one]
    exact le_add_of_nonneg_right (mul_nonneg hpos
      (add_nonneg (div_nonneg (lm_nonneg _) hl.le) (pairs_nn hl _)))
  rw [if_neg hn', zero_add, mul_add]
  obtain ⟨a,r,ha,hr,hcop,h1⟩ := split_min hn hn'
  have hp := Nat.minFac_prime hn'
  have hpair (g) : diffSum n g = diffSum r (fun d => g d - g (n.minFac*d)) := by
    exact (congrArg (fun m => diffSum m g) h1.symm).trans (ds_pair hp ha hcop g)
  rw [hpair]
  by_cases hr' : r = 1
  · subst r
    rw [ds_one, mul_one]
    rw [mul_one] at h1
    have he : lm n = lg n.minFac :=
      (congrArg lm h1.symm).trans ((vonMangoldt_apply_pow ha.ne').trans (vonMangoldt_apply_prime hp))
    rw [liftW, liftW, show normL L 1 = 0 by simp [normL,lg], sub_zero, he]
    have h := normL_nonneg hl n.minFac
    have hh := w.reg.first 1 (1 - normL L n.minFac) le_rfl (by linarith)
    rw [sub_sub_cancel, abs_of_nonneg h] at hh
    exact hh.trans (le_add_of_nonneg_right (mul_nonneg hpos (pairs_nn hl n)))
  obtain ⟨b,t,hb,_,hc,h2⟩ := split_min hr hr'
  have hq := Nat.minFac_prime hr'
  have hpair' (g) : diffSum r g = diffSum t (fun d => g d - g (r.minFac*d)) :=
    (congrArg (fun m => diffSum m g) h2.symm).trans (ds_pair hq hb hc g)
  rw [hpair', diffSum]
  refine (abs_sum_le_sum_abs ..).trans (le_add_of_nonneg_of_le
    (mul_nonneg hpos (div_nonneg (lm_nonneg n) hl.le)) ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (two_charges hl hn ha hb h1 h2 hn' hr') hpos)
  rw [Finset.mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (mu_abs d)) ?_
  have hd' := Nat.pos_of_mem_divisors hd
  unfold liftW
  rw [normL_mul L hp.pos hd', normL_mul L hp.pos (Nat.mul_pos hq.pos hd'), normL_mul L hq.pos hd',
      show 1 - (normL L n.minFac + normL L d) = 1 - normL L d - normL L n.minFac by ring,
      show 1 - (normL L n.minFac + (normL L r.minFac + normL L d)) =
        1 - normL L d - normL L r.minFac - normL L n.minFac by ring,
      show 1 - (normL L r.minFac + normL L d) = 1 - normL L d - normL L r.minFac by ring,
      ← mul_assoc w.C]
  exact w.reg.second _ _ _ (normL_nonneg hl _) (normL_nonneg hl _)

end DYSeparation

