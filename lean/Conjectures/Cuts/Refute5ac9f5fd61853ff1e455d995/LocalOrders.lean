import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Core
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.BlockLaws
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Counting

noncomputable section
open scoped Classical
open Finset Filter
namespace BH01.EtaPart

def powAtom (s : ℂ) (n : ℕ) : ℂ := Complex.exp (-s * (Real.log n : ℂ))

def G (s : ℂ) (n : ℕ) : ℂ :=
  (Real.log n : ℂ) * powAtom s n / (1 - powAtom s n)

def gap (B : Blocks) (z : ℕ → ℕ) (s : ℂ) (j : ℕ) : ℂ :=
  G s (z j) - ∑ p ∈ cell B j, G (s + (lam:ℂ)) p

def primes (n : ℕ) : Bool := decide n.Prime

def gen (P : ℕ → Bool) (n : ℕ) : ℝ := if P n then Real.log n else 0

def primePowers (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Icc 2 n, ∑ k ∈ Icc 1 n, if m^k = n then f m else 0

def Dir (f : ℕ → ℝ) (s : ℂ) : ℂ := LSeries (fun n => (f n : ℂ)) s

end BH01.EtaPart

end

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace BH01.EtaPart

private def logWave (t : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * Complex.exp (-t * (x : ℂ))

private lemma normWaveExp (t : ℂ) (x : ℝ) :
    ‖Complex.exp (-t * (x : ℂ))‖ = Real.exp (-t.re * x) := by
  rw [Complex.norm_exp, Complex.mul_re]
  simp

private lemma atomBound (t : ℂ) {a x A : ℝ} (ha : 0 ≤ a)
    (ht : a ≤ t.re) (hA : 0 ≤ A) (hx : A ≤ x) :
    ‖Complex.exp (-t * (x : ℂ))‖ ≤ Real.exp (-a*A) := by
  rw [normWaveExp, Real.exp_le_exp, neg_mul, neg_mul]
  exact neg_le_neg (mul_le_mul ht hx hA (ha.trans ht))

private lemma waveBound (t : ℂ) {a d x A : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (ht : a + d ≤ t.re) (hA : 0 ≤ A) (hx : A ≤ x) :
    ‖logWave t x‖ ≤ (1/d) * Real.exp (-a*A) := by
  have h0 := hA.trans hx
  have hv : x ≤ (1/d) * Real.exp (d*x) := by
    rw [one_div, le_inv_mul_iff₀ hd]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  unfold logWave
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, normWaveExp]
  refine (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_right ht h0]

private lemma waveChange {a d x y A H R : ℝ} {t : ℂ}
    (ha : 0 ≤ a) (hd : 0 < d) (ht : a + d ≤ t.re) (hR : ‖t‖ ≤ R)
    (hA : 0 ≤ A) (hx : x ∈ Set.Icc A H) (hy : y ∈ Set.Icc A H) :
    ‖logWave t x - logWave t y‖ ≤
       (1 + R/d) * Real.exp (-a*A) * (H-A) := by
  have hR' := (norm_nonneg t).trans hR
  have der : ∀ u : ℝ, HasDerivAt (logWave t)
      (Complex.exp (-t * (u : ℂ)) + logWave t u * (-t)) u := by
    intro u
    have hc : HasDerivAt (fun v : ℝ => (v:ℂ)) 1 u := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x := u))
    simpa only [logWave, Pi.mul_apply, mul_one, one_mul, mul_assoc] using! hc.mul ((hc.const_mul (-t)).cexp)
  have bnd : ∀ u ∈ Set.Icc A H,
      ‖Complex.exp (-t * (u : ℂ)) + logWave t u * (-t)‖ ≤
      (1 + R/d) * Real.exp (-a*A) := by
    intro u hu
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg]
    refine (add_le_add (atomBound t ha (by linarith only [ht,hd]) hA hu.1)
      (mul_le_mul (waveBound t ha hd ht hA hu.1) hR (norm_nonneg _) (by positivity))).trans ?_
    exact le_of_eq (by ring)
  have h := (convex_Icc A H).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (der u).hasDerivWithinAt) bnd hy hx
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

private lemma waveTelescope {a A H : ℝ} (ha : 0 < a) (hA : A ≤ H) (hH : H ≤ 2*A) :
    Real.exp (-a*A) * (H-A) ≤
      (2/a) * (Real.exp (-(a/2)*A) - Real.exp (-(a/2)*H)) := by
  have h : Real.exp (-a*A) ≤ Real.exp (-(a/2)*H) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hH ha.le]
  refine (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hA)).trans ?_
  have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a/2*(H-A)))
    (Real.exp_pos (-(a/2)*H)).le
  rw [← Real.exp_add, show a/2*(H-A) + -(a/2)*H = -(a/2)*A by ring] at h'
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith only [h']

private lemma atomShift (t : ℂ) {n : ℕ} (hn : 0 < (n:ℝ)) :
    powAtom (t+(lam:ℂ)) n = (q n:ℂ)*powAtom t n := by
  unfold powAtom q
  rw [Real.rpow_def_of_pos hn, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    ← Complex.exp_add]
  congr 1
  ring

private lemma reciprocalError {X Y : ℂ} {v L : ℝ} (hv : v ≤ 1/2)
    (hX : ‖X‖ ≤ v) (hY : ‖Y‖ ≤ L) :
    ‖Y/(1-X) - Y‖ ≤ 2 * L * v := by
  have hv' := (norm_nonneg X).trans hX
  have h : 1/2 ≤ ‖1-X‖ := by
    have hh := norm_sub_norm_le (1:ℂ) X
    rw [norm_one] at hh
    linarith only [hh, hv, hX]
  have h' : 0 < ‖1-X‖ := by linarith only [h]
  have hx := norm_pos_iff.mp h'
  have he : Y/(1-X) - Y = (Y*X)/(1-X) := by
    field_simp
    ring
  rw [he, norm_div, norm_mul, div_le_iff₀ h']
  calc
    _ ≤ L * v := mul_le_mul hY hX (norm_nonneg X) ((norm_nonneg Y).trans hY)
    _ = 2 * L * v * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h
      (mul_nonneg (mul_nonneg (by norm_num) ((norm_nonneg Y).trans hY)) hv')

private lemma logBand {B : Blocks} {j n : ℕ} (hn : n ∈ cell B j) :
    Real.log (n:ℝ) ∈ Set.Icc (Real.log (B.y j:ℝ)) (Real.log (B.y (j+1):ℝ)) := by
  have h := (mem_cell.mp hn).1
  exact ⟨Real.log_le_log (cell_pos _ _) (by exact_mod_cast h.1),
    Real.log_le_log (by exact_mod_cast (mem_cell.mp hn).2.pos) (by exact_mod_cast h.2.le)⟩

private lemma logLimits (B : Blocks) (j : ℕ) :
    0 ≤ Real.log (B.y j:ℝ) ∧ Real.log (B.y j:ℝ) ≤ Real.log (B.y (j+1):ℝ) ∧
    Real.log (B.y (j+1):ℝ) ≤ 2 * Real.log (B.y j:ℝ) := by
  have h : (2:ℝ) ≤ (B.y j:ℝ) := by exact_mod_cast B.low j
  refine ⟨Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 2).trans h),
    Real.log_le_log (cell_pos B j) (by exact_mod_cast (B.mono (Nat.lt_succ_self j)).le), ?_⟩
  have hy := cell_pos B j
  refine (Real.log_le_log (cell_pos B _) (B.ratio j)).trans ?_
  rw [Real.log_mul (by norm_num) hy.ne']
  linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) h]

private lemma weight_small (B : Blocks) (j : ℕ) {a : ℝ} (ha : θ ≤ a) (hu : a ≤ lam) :
    q (B.y j) ≤ Real.exp (-a*Real.log (B.y j:ℝ)) ∧
    Real.exp (-a*Real.log (B.y j:ℝ)) ≤ 1/2 := by
  have h : (1:ℝ) ≤ (B.y j:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (B.low j)
  rw [mul_comm (-a), ← Real.rpow_def_of_pos (cell_pos B j)]
  exact ⟨Real.rpow_le_rpow_of_exponent_le h (neg_le_neg hu),
    (Real.rpow_le_rpow_of_exponent_le h
      (neg_le_neg (by unfold θ at ha ⊢; linarith only [ha] : θ/2 ≤ a))).trans (B.big j)⟩

private lemma errorShift {t : ℂ} {p : ℕ} {L v : ℝ}
    (hp : 0 < (p:ℝ)) (hv : v ≤ 1/2) (hq : q p ≤ 1)
    (hX : ‖powAtom t p‖ ≤ v) (hY : ‖logWave t (Real.log p)‖ ≤ L) :
    ‖(q p:ℂ) * logWave t (Real.log p) - G (t + (lam:ℂ)) p‖ ≤ q p * (2*L*v) := by
  have hq' : 0 ≤ q p := Real.rpow_nonneg hp.le _
  have hs : ‖powAtom (t + (lam:ℂ)) p‖ ≤ v := by
    rw [atomShift t hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq']
    exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans hX
  have he : G (t+(lam:ℂ)) p =
      (q p:ℂ) * (logWave t (Real.log p) / (1 - powAtom (t + (lam:ℂ)) p)) := by
    unfold G
    rw [← mul_div_assoc, atomShift t hp]
    change _ = ((q p:ℂ) * ((Real.log p : ℂ) * powAtom t p)) / _
    ring
  rw [he, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq', norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (reciprocalError hv hs hY) hq'

private lemma gapPattern (B : Blocks) (z : ℕ → ℕ) (t : ℂ) (j : ℕ)
    {v L D : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) (hL : 0 ≤ L)
    (hD : 0 ≤ D) (hq : q (B.y j) ≤ v) (hz : z j ∈ cell B j)
    (hX : ∀ p ∈ cell B j, ‖powAtom t p‖ ≤ v)
    (hY : ∀ p ∈ cell B j, ‖logWave t (Real.log p)‖ ≤ L)
    (hΔ : ∀ p ∈ cell B j, ‖logWave t (Real.log (z j)) - logWave t (Real.log p)‖ ≤ D) :
    ‖gap B z t j‖ ≤ 7*L*v + 2*D := by
  let F := logWave t (Real.log (z j))
  let R := fun p : ℕ => (q p:ℂ) * F - G (t + (lam:ℂ)) p
  have h₁ : ‖G t (z j) - F‖ ≤ 2*L*v :=
    reciprocalError hv' (hX _ hz) (hY _ hz)
  have hlo : 1 ≤ S B j := B.mass_lo j
  have hup : S B j ≤ 1+v := (B.mass_hi j).trans (by gcongr)
  have h₂ : ‖(1 - (S B j:ℂ))*F‖ ≤ v * L := by
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hlo)]
    exact mul_le_mul (by linarith only [hup]) (hY _ hz) (norm_nonneg F) hv
  have hR (p : ℕ) (hp : p ∈ cell B j) : ‖R p‖ ≤ q p * (D + 2*L*v) := by
    have hp' : (0:ℝ) < p := by exact_mod_cast (mem_cell.mp hp).2.pos
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (mem_cell.mp hp).2.one_lt.le
    have hpn : 0 ≤ q p := Real.rpow_nonneg hp'.le _
    have hpq : q p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num [lam])
    refine (norm_sub_le_norm_sub_add_norm_sub ((q p:ℂ)*F)
      ((q p:ℂ)*logWave t (Real.log p)) (G (t+(lam:ℂ)) p)).trans ?_
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpn, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (hΔ _ hp) hpn)
      (errorShift hp' hv' hpq (hX _ hp) (hY _ hp))
  have h₃ : ‖∑ p ∈ cell B j, R p‖ ≤ 2 * (D + 2*L*v) := by
    refine (norm_sum_le_of_le _ hR).trans ?_
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change S B j ≤ _
    linarith only [hup, hv']
  have he : gap B z t j = G t (z j) - F + (1-(S B j:ℂ))*F + ∑ p ∈ cell B j, R p := by
    unfold gap S R
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Complex.ofReal_sum]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_)
  exact le_of_eq (by ring)

private def major (B : Blocks) (a d R : ℝ) (j : ℕ) :=
  (7 * (1/d)) * (B.y j : ℝ)^(-(2*a)) +
    (2 * ((1+R/d)*(2/a))) *
      (Real.exp (-(a/2)*Real.log (B.y j:ℝ)) - Real.exp (-(a/2)*Real.log (B.y (j+1):ℝ)))

private lemma localEst (B : Blocks) (z : ℕ → ℕ) (hz : Valid B z)
    {a d R : ℝ} (ha : θ < a) (hu : a ≤ lam) (hd : 0 < d) {t : ℂ}
    (ht : a+d ≤ t.re) (hR : ‖t‖ ≤ R) (j : ℕ) :
    ‖gap B z t j‖ ≤ major B a d R j := by
  let A := Real.log (B.y j:ℝ)
  let H := Real.log (B.y (j+1):ℝ)
  let v := Real.exp (-a*A)
  have ha' := lt_trans (show 0 < θ by norm_num [θ]) ha
  have hr := (norm_nonneg t).trans hR
  have hA : 0 ≤ A := (logLimits B j).1
  have hH : A ≤ H := (logLimits B j).2.1
  have hH' : H ≤ 2*A := (logLimits B j).2.2
  obtain ⟨hq, hv⟩ := weight_small B j ha.le hu
  have h₀ : 0 ≤ v := (Real.exp_pos _).le
  let D := (1+R/d) * v * (H-A)
  have hD : 0 ≤ D :=
    mul_nonneg (mul_nonneg (by positivity) h₀) (sub_nonneg.mpr hH)
  have H₁ : ‖gap B z t j‖ ≤ 7 * (1/d*v) * v + 2*D := by
    refine gapPattern B z t j h₀ hv (by positivity) hD hq (hz j) ?_ ?_ ?_
    · intro p hp
      exact atomBound t ha'.le (by linarith only [ht, hd]) hA (logBand hp).1
    · intro p hp
      exact waveBound t ha'.le hd ht hA (logBand hp).1
    · intro p hp
      exact waveChange ha'.le hd ht hR hA (logBand (hz j)) (logBand hp)
  have H₂ : (B.y j:ℝ)^(-(2*a)) = v*v := by
    unfold v A
    rw [Real.rpow_def_of_pos (cell_pos B j), ← Real.exp_add]
    congr 1
    ring
  refine H₁.trans ?_
  unfold major
  rw [H₂]
  apply add_le_add
  · exact le_of_eq (by ring)
  · unfold D
    rw [mul_assoc (1+R/d), mul_assoc 2 ((1+R/d)*(2/a)), mul_assoc (1+R/d) (2/a)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (waveTelescope ha' hH hH') (by positivity)) (by norm_num)

private theorem major_sum (B : Blocks) {a : ℝ} (ha : θ < a) (d R : ℝ) :
    Summable (major B a d R) := by
  have ha' := lt_trans (show 0 < θ by norm_num [θ]) ha
  let f := fun j : ℕ => Real.exp (-(a/2)*Real.log (B.y j:ℝ))
  have h : Summable (fun j => f j - f (j+1)) := by
    refine summable_of_sum_range_le (c := f 0) ?_ ?_
    · intro j
      refine sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonpos_left (logLimits B j).2.1 (by linarith only [ha'])
    · intro n
      rw [Finset.sum_range_sub' f]
      exact sub_le_self _ (Real.exp_pos _).le
  have h₂ : β < 2*a := by unfold θ at ha; unfold β; linarith only [ha]
  exact ((cells_summable B h₂).mul_left (7 * (1/d))).add
    (h.mul_left (2 * ((1+R/d)*(2/a))))

theorem gap_local {B : Blocks} {z : ℕ → ℕ} (hz : Valid B z) {s : ℂ} (hs : θ < s.re) :
    ∃ (a : ℕ → ℝ), Summable a ∧ ∀ᶠ t : ℂ in 𝓝 s, ∀ j : ℕ, ‖gap B z t j‖ ≤ a j := by
  let d := min θ ((s.re-θ)/4)
  let a := θ + d
  have hd : 0 < d := lt_min (by norm_num [θ]) (div_pos (sub_pos.mpr hs) (by norm_num))
  have ha : θ < a := lt_add_of_pos_right θ hd
  have hu : a ≤ lam := by
    have h : d ≤ θ := min_le_left _ _
    unfold a
    unfold θ at h ⊢
    unfold lam
    linarith only [h]
  have hh : a + d < s.re := by
    have h : d ≤ (s.re-θ)/4 := min_le_right _ _
    unfold a
    have hq := (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp h
    linarith only [hq,hd]
  have ht : ∀ᶠ t : ℂ in 𝓝 s, a+d < t.re :=
    continuousAt_const.eventually_lt Complex.continuous_re.continuousAt hh
  have hR : ∀ᶠ t : ℂ in 𝓝 s, ‖t‖ < ‖s‖+1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by linarith)
  refine ⟨_, major_sum B ha d (‖s‖+1), ?_⟩
  filter_upwards [ht,hR] with t h₁ h₂
  exact localEst B z hz ha hu hd h₁.le h₂.le

end BH01.EtaPart

end

noncomputable section
open scoped Classical Topology
open Set MeasureTheory Filter Metric Asymptotics
namespace BH01.EtaPart

def anU := {s : ℂ | θ < s.re}

def anJ (e : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  (e x : ℂ) * (x : ℂ) ^ (-s-1)

def anI (e : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x in Ici (1:ℝ), anJ e s x

def anF (e : ℝ → ℝ) (c : ℝ) (s : ℂ) : ℂ :=
  (c:ℂ)*s + s*(s-1)*anI e s

def anCut (e : ℝ → ℝ) := (Ici (1:ℝ)).indicator (fun x => (e x : ℂ))

theorem anU_open : IsOpen anU :=
  isOpen_lt continuous_const Complex.continuous_re

theorem anU_one : (1:ℂ) ∈ anU := by
  change θ < (1:ℂ).re
  norm_num [θ]

theorem an_total_meas (P : ℕ → Bool) : Measurable (total P) := by
  let a : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc 1 k, (count P n : ℝ)
  exact (measurable_of_countable a).comp Nat.measurable_floor

private theorem anKer_indicator (e : ℝ → ℝ) (s : ℂ) :
    (fun x : ℝ => (x : ℂ) ^ (-s-1) • anCut e x) = (Ici (1:ℝ)).indicator (anJ e s) := by
  funext x
  by_cases hx : x ∈ Ici (1:ℝ)
  · rw [anCut, indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul, anJ, mul_comm]
  · rw [anCut, indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]

theorem anI_mellin (e : ℝ → ℝ) (s : ℂ) :
    anI e s = mellin (anCut e) (-s) := by
  have hsub : Ici (1:ℝ) ⊆ Ioi 0 := fun x hx => mem_Ioi.mpr ((show (0:ℝ) < 1 by norm_num).trans_le (mem_Ici.mp hx))
  rw [mellin, anKer_indicator, setIntegral_indicator measurableSet_Ici, inter_eq_self_of_subset_right hsub]
  rfl

private theorem anKer_local {e : ℝ → ℝ} {c a : ℝ}
    (ha : 0 ≤ a) (he : Measurable e) (h : ∀ x : ℝ, 1 ≤ x → |e x| ≤ c * x^a) :
    LocallyIntegrableOn (anCut e) (Ioi 0) := by
  have hc : Continuous (fun x : ℝ => c * x^a) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr ha))
  have hm : Measurable (anCut e) :=
    (Complex.continuous_ofReal.measurable.comp he).indicator measurableSet_Ici
  refine (hc.locallyIntegrable.mono hm.aestronglyMeasurable ?_).locallyIntegrableOn _
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ Ici (1:ℝ)
  · rw [anCut, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (h x hx).trans (le_abs_self _)
  · rw [anCut, indicator_of_notMem hx, norm_zero]
    exact norm_nonneg _

private theorem anKer_top {e : ℝ → ℝ} {c a : ℝ}
    (h : ∀ x : ℝ, 1 ≤ x → |e x| ≤ c * x^a) :
    anCut e =O[atTop] (fun x : ℝ => x^(-(-a))) := by
  apply IsBigO.of_bound c
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hx' : x ∈ Ici (1:ℝ) := hx
  rw [anCut, indicator_of_mem hx', Complex.norm_real, Real.norm_eq_abs,
    neg_neg, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)]
  exact h x hx

private theorem anKer_zero (e : ℝ → ℝ) (b : ℝ) :
    anCut e =O[𝓝[>] 0] (fun x : ℝ => x^(-b)) := by
  apply IsBigO.of_bound 0
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with x hx
  have hx' : x ∉ Ici (1:ℝ) := not_le.mpr hx
  rw [anCut, indicator_of_notMem hx', norm_zero, zero_mul]

theorem an_mellin_cut {e : ℝ → ℝ} {c a : ℝ} (ha : 0 ≤ a) (he : Measurable e)
    (h : ∀ x : ℝ, 1 ≤ x → |e x| ≤ c * x^a) {s : ℂ} (hs : a < s.re) :
    MellinConvergent (anCut e) (-s) ∧ DifferentiableAt ℂ (mellin (anCut e)) (-s) := by
  have hab := anKer_local ha he h
  have ht := anKer_top h
  have hh : (-s).re < -a := by rw [Complex.neg_re]; exact neg_lt_neg hs
  have hb : (-s).re-1 < (-s).re := sub_lt_self _ zero_lt_one
  exact ⟨mellinConvergent_of_isBigO_rpow hab ht hh (anKer_zero e _) hb,
    mellin_differentiableAt_of_isBigO_rpow hab ht hh (anKer_zero e _) hb⟩

private theorem anKer_zeta_off {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ zeta s := by
  have h : AnalyticAt ℂ (fun w => (w-1)*riemannZeta w) s :=
    (analyticAt_id.sub analyticAt_const).mul (analyticOn_riemannZeta s hs)
  apply h.congr
  filter_upwards [isOpen_ne.mem_nhds hs] with w hw
  exact (ite_eq_right (show w ≠ 1 from hw)).symm

theorem an_zeta : AnalyticOnNhd ℂ zeta anU := by
  intro s _
  by_cases hs : s = 1
  · subst s
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (anKer_zeta_off hw).differentiableAt
    · rw [continuousAt_iff_punctured_nhds, show zeta 1 = 1 by simp [zeta]]
      apply riemannZeta_residue_one.congr'
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (ite_eq_right (show w ≠ 1 from hw)).symm
  · exact anKer_zeta_off hs

theorem an_spec_eq (P : ℕ → Bool) :
    spectrum P = anF (fun x => total P x - x) 1 := by
  funext s
  simp only [spectrum, anF, anI, anJ, integrand, Complex.ofReal_one, one_mul]



theorem eta_regular {P : ℕ → Bool} {C : ℝ} (hC : 0 < C)
    (h : ∀ x : ℝ, 1 ≤ x → |total P x-x| ≤ C*x^θ) : Regular P C := by
  let e := fun x => total P x - x
  have hm : Measurable e := (an_total_meas P).sub measurable_id
  have hθ : 0 < θ := by norm_num [θ]
  have hi {s : ℂ} (hs : s ∈ anU) := an_mellin_cut hθ.le hm h hs
  have hf : AnalyticOnNhd ℂ (anF e 1) anU := by
    apply DifferentiableOn.analyticOnNhd _ anU_open
    intro s hs
    have hI : DifferentiableAt ℂ (anI e) s := by
      rw [show anI e = fun w => mellin (anCut e) (-w) from funext (anI_mellin e)]
      exact (hi hs).2.comp s differentiableAt_id.neg
    apply DifferentiableAt.differentiableWithinAt
    unfold anF
    fun_prop
  refine ⟨hθ,hC,h,fun s hs => ⟨?_,?_,an_zeta _ hs⟩⟩
  · have hsub : Ici (1:ℝ) ⊆ Ioi 0 := fun x hx => mem_Ioi.mpr (zero_lt_one.trans_le hx)
    have hh := (hi (s:=s) hs).1
    rw [MellinConvergent, anKer_indicator, integrableOn_indicator_iff
      measurableSet_Ici.nullMeasurableSet, inter_eq_self_of_subset_left hsub] at hh
    exact hh
  · rw [an_spec_eq]
    exact hf _ hs
variable {P : ℕ → Bool} {C : ℝ}

theorem sc_count_sum (hθ : θ < 1/4) (hr : Regular P C) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (count P k : ℝ)) =O[atTop]
      (fun n => (n:ℝ)^(1:ℝ)) := by
  apply IsBigO.of_bound (C+1)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 := (le_abs_self _).trans (hr.2.2.1 (n:ℝ) hn')
  have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hn'
    (hθ.le.trans (by norm_num : (1:ℝ)/4 ≤ 1))) hr.2.1.le
  rw [total, Nat.floor_natCast] at h1
  rw [Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n),
    Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))]
  linarith only [h1,h2]

theorem sc_sum (hθ : θ < 1/4) (hr : Regular P C) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (count P n : ℂ)) s := by
  simpa only [Complex.ofReal_natCast] using
    LSeriesSummable_of_sum_norm_bigO_and_nonneg (sc_count_sum hθ hr)
      (fun n => Nat.cast_nonneg (count P n)) zero_le_one hs

theorem sc_F (hθ : θ < 1/4) (hr : Regular P C) {s : ℂ} (hs : 1 < s.re) :
    spectrum P s = (s-1)*LSeries (fun n => (count P n : ℂ)) s := by
  have hneg : (-s).re < -1 := by rw [Complex.neg_re]; exact neg_lt_neg hs
  have hne : s-1 ≠ 0 := sub_ne_zero.mpr
    (fun he => by rw [he, Complex.one_re] at hs; exact lt_irrefl _ hs)
  have hc : IntegrableOn (fun x : ℝ => (x:ℂ)^(-s)) (Ici (1:ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_cpow_of_lt hneg zero_lt_one
  have hI : (∫ x : ℝ in Ici (1:ℝ), (x:ℂ)^(-s)) = (1:ℂ)/(s-1) := by
    rw [integral_Ici_eq_integral_Ioi, integral_Ioi_cpow_of_lt hneg zero_lt_one,
      Complex.ofReal_one, Complex.one_cpow, show -s+1 = -(s-1) by ring, neg_div_neg_eq]
  have he := LSeries_eq_mul_integral_of_nonneg (fun n => (count P n : ℝ))
    zero_le_one hs (sc_count_sum hθ hr) (fun n => Nat.cast_nonneg _)
  simp only [Complex.ofReal_natCast] at he
  have hj := (hr.2.2.2 s (hθ.trans ((by norm_num : (1:ℝ)/4 < 1).trans hs))).1
  have hL : LSeries (fun n => (count P n : ℂ)) s =
      s*((∫ x in Ici (1:ℝ), integrand P s x) + 1/(s-1)) := by
    rw [he, ← hI, ← integral_add hj hc, integral_Ici_eq_integral_Ioi]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
    have hp : (x:ℂ)*(x:ℂ)^(-s-1) = (x:ℂ)^(-s) := by
      calc
        _ = (x:ℂ)^(1:ℂ)*(x:ℂ)^(-s-1) := by rw [Complex.cpow_one]
        _ = _ := by rw [← Complex.cpow_add _ _ hn, show (1:ℂ)+(-s-1) = -s from by ring]
    simp only [integrand, total, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_natCast,
      sub_mul, hp, sub_add_cancel, show -(s+1)=-s-1 by ring]
  rw [spectrum,hL]
  field_simp
  ring

end BH01.EtaPart

end

noncomputable section
namespace BH01.EtaPart
open Finset
open scoped Classical

private theorem un_prod_factorization {n : ℕ} (hn : n ≠ 0) :
    (∏ i : Fin (n-1), (i.val+2) ^ n.factorization (i.val+2)) = n := by
  let g : Fin (n-1) → ℕ := fun i => i.val+2
  have hg : Set.InjOn g (↑(univ : Finset (Fin (n-1)))) := by
    intro i _ j _ h
    exact Fin.ext (Nat.add_right_cancel h)
  have hsub : n.primeFactors ⊆ univ.image g := by
    intro p hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpn := Nat.le_of_mem_primeFactors hp
    refine mem_image.mpr ⟨⟨p-2,by omega⟩,mem_univ _,?_⟩
    exact Nat.sub_add_cancel hp2
  calc
    _ = ∏ p ∈ univ.image g, p ^ n.factorization p :=
      (prod_image (f := fun p => p ^ n.factorization p) hg).symm
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      symm
      refine prod_subset hsub ?_
      intro p _ hp
      have h : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      rw [h,pow_zero]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

private theorem un_coordinate {n : ℕ} (f : Fin (n-1) → Fin (n+1))
    (hf : (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n)
    (hp : ∀ i, (f i).val ≠ 0 → Nat.Prime (i.val+2))
    (i : Fin (n-1)) : n.factorization (i.val+2) = (f i).val := by
  let v := fun j : Fin (n-1) => (j.val+2)^(f j).val
  have hne : ∀ j ∈ (univ : Finset (Fin (n-1))), v j ≠ 0 := by
    intro j _
    unfold v
    positivity
  calc
    _ = (∏ j, v j).factorization (i.val+2) := by rw [show (∏ j, v j) = n from hf]
    _ = ∑ j, (v j).factorization (i.val+2) := Nat.factorization_prod_apply hne
    _ = (v i).factorization (i.val+2) := by
      refine sum_eq_single_of_mem i (mem_univ _) ?_
      intro j _ hji
      by_cases hz : (f j).val = 0
      · simp [v,hz]
      have h : j.val+2 ≠ i.val+2 := fun h => hji (Fin.ext (Nat.add_right_cancel h))
      have hpj := hp j hz
      unfold v
      rw [hpj.factorization_pow, Finsupp.single_apply, ite_eq_right h]
    _ = (f i).val := by
      by_cases hz : (f i).val = 0
      · simp [v,hz]
      exact Nat.factorization_pow_self (hp i hz)

theorem count_primes {n : ℕ} (hn : 0 < n) : count primes n = 1 := by
  let f : Fin (n-1) → Fin (n+1) := fun i =>
    ⟨n.factorization (i.val+2),Nat.lt_succ_of_le (Nat.factorization_lt _ hn.ne').le⟩
  rw [count, ite_eq_right hn.ne',card_eq_one_iff_existsUnique]
  refine ⟨f, mem_filter.mpr ⟨mem_univ _,un_prod_factorization hn.ne',?_⟩,?_⟩
  · intro i hi
    have hp : Nat.Prime (i.val+2) := by
      by_contra h
      exact hi (Nat.factorization_eq_zero_of_not_prime n h)
    simp [primes,hp]
  · intro g hg
    obtain ⟨_,hv,ha⟩ := mem_filter.mp hg
    have hp : ∀ i, (g i).val ≠ 0 → Nat.Prime (i.val+2) := by
      intro i hi
      simpa [primes] using ha i hi
    funext i
    exact Fin.ext (un_coordinate g hv hp i).symm

theorem total_primes (x : ℝ) : total primes x = (⌊x⌋₊ : ℝ) := by
  calc
    _ = ∑ _n ∈ Icc 1 ⌊x⌋₊, (1:ℝ) := by
      refine sum_congr rfl ?_
      intro n hn
      rw [count_primes (mem_Icc.mp hn).1, Nat.cast_one]
    _ = _ := by simp [Nat.card_Icc]

theorem count_one (P : ℕ → Bool) : count P 1 = 1 := by
  simp [count]

theorem logCoeff_bound (P : ℕ → Bool) (n : ℕ) :
    |primePowers (gen P) n| ≤ ((n:ℝ)+1)^3 := by
  have hc (j : ℕ) : ((Icc j n).card : ℝ) ≤ (n:ℝ)+1 := by
    rw [Nat.card_Icc]
    exact_mod_cast Nat.sub_le (n+1) j
  unfold primePowers
  calc
    _ ≤ ∑ m ∈ Icc 2 n, ∑ _k ∈ Icc 1 n, ((n:ℝ)+1) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      have hm' : (m:ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr (mem_Icc.mp hm).2
      by_cases h : m^k = n ∧ P m = true
      · rw [ite_eq_left h.1, gen, ite_eq_left h.2, abs_of_nonneg (Real.log_natCast_nonneg m)]
        exact (Real.log_le_self (Nat.cast_nonneg m)).trans (hm'.trans (by linarith))
      · have hz : (if m^k = n then gen P m else 0) = 0 := by
          split_ifs with hk
          · exact ite_eq_right (fun hp => h ⟨hk,hp⟩)
          · rfl
        rw [hz, abs_zero]
        positivity
    _ = ((Icc 2 n).card : ℝ) * (((Icc 1 n).card : ℝ) * ((n:ℝ)+1)) := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ ((n:ℝ)+1) * (((n:ℝ)+1) * ((n:ℝ)+1)) := by
      gcongr
      · exact hc 2
      · exact hc 1
    _ = _ := by ring

variable {P : ℕ → Bool} {n m : ℕ} {e : ℕ →₀ ℕ}

/-- The logarithm counts every copy of a generator once. -/
private lemma ct_decompose (he : e ∈ ctSet P n) :
    Real.log n = ∑ m ∈ Icc 2 n, ∑ k ∈ Icc 1 n, if k ≤ e m then gen P m else 0 := by
  obtain ⟨hv,ha⟩ := mem_ctSet.mp he
  have hs : e.support ⊆ Icc 2 n := by
    intro i hi
    have hn := Finsupp.mem_support_iff.mp hi
    exact mem_Icc.mpr ⟨(ha i hn).1,(ct_index_bounds ha hv i hn).1⟩
  have hv' : (∏ i ∈ Icc 2 n, (i:ℝ)^e i) = (n:ℝ) := by
    have hvnat : (∏ i ∈ Icc 2 n, i^e i) = n := by
      exact (prod_subset hs (f := fun i => i^e i)
        (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])).symm.trans hv
    exact_mod_cast hvnat
  have hpos : ∀ i ∈ Icc 2 n, (i:ℝ)^e i ≠ 0 := by
    intro i hi
    have hip : 0 < i := lt_of_lt_of_le (by decide) (mem_Icc.mp hi).1
    positivity
  rw [← hv',Real.log_prod hpos]
  refine sum_congr rfl fun m _ => ?_
  have hle : e m ≤ n := by
    by_cases hz : e m = 0
    · omega
    exact (ct_index_bounds ha hv m hz).2.le
  have hf : (Icc 1 n).filter (fun k => k ≤ e m) = Icc 1 (e m) := by
    ext k
    simp only [mem_filter, mem_Icc]
    omega
  rw [← sum_filter, hf, sum_const, nsmul_eq_mul, Real.log_pow]
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  by_cases hz : e m = 0
  · simp [hz]
  · rw [gen, ite_eq_left (ha m hz).2]

/-- Remove exactly k copies at m; the resulting map has no multiplicity. -/
private theorem ct_peel {k y : ℕ} (hm : 2 ≤ m) (hp : P m = true) (hy : m^k * y = n) :
    ((ctSet P n).filter (fun u => k ≤ u m)).card = count P y := by
  let v := Finsupp.single m k
  have val (u : ℕ →₀ ℕ) : ctValue (u + v) = m^k * ctValue u := by
    unfold ctValue v
    rw [Finsupp.prod_add_index' (fun i => pow_zero i) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (pow_zero m), mul_comm]
  have heq :
      (ctSet P n).filter (fun u => k ≤ u m) = (ctSet P y).image (fun u => u + v) := by
    ext u
    rw [mem_filter,mem_ctSet,mem_image]
    constructor
    · rintro ⟨⟨hu,ha⟩,hle⟩
      have hsub : u - v + v = u := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hle)
      refine ⟨u-v,mem_ctSet.mpr ⟨?_,?_⟩,hsub⟩
      · have hval := val (u-v)
        rw [hsub,hu] at hval
        exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < m) k) (hval.symm.trans hy.symm)
      · intro i hi
        apply ha
        rw [← hsub,Finsupp.add_apply]
        omega
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨htv,hta⟩ := mem_ctSet.mp ht
      refine ⟨⟨by rw [val, htv, hy], ?_⟩, ?_⟩
      · intro i hi
        by_cases hi' : i = m
        · exact hi'.symm ▸ And.intro hm hp
        rw [Finsupp.add_apply, show v i = 0 from Finsupp.single_eq_of_ne hi', Nat.add_zero] at hi
        exact hta i hi
      · rw [Finsupp.add_apply, show v m = k from Finsupp.single_eq_same]
        exact Nat.le_add_left _ _
  rw [heq, card_image_of_injective _ (fun _ _ h => add_right_cancel h), card_ctSet]

private lemma ct_single (P : ℕ → Bool) (hn : n ≠ 0) {k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (∑ u ∈ ctSet P n, if k ≤ u m then gen P m else 0) =
      ∑ x ∈ n.divisorsAntidiagonal, (if m^k = x.1 then gen P m else 0) * (count P x.2 : ℝ) := by
  by_cases hp : P m = true
  · by_cases hd : m^k ∣ n
    · obtain ⟨y,hy⟩ := hd
      have hx : (m^k,y) ∈ n.divisorsAntidiagonal :=
        Nat.mem_divisorsAntidiagonal.mpr ⟨hy.symm,hn⟩
      rw [← sum_filter, sum_const, nsmul_eq_mul, ct_peel hm hp hy.symm,
        sum_eq_single_of_mem (m^k,y) hx]
      · simp only [ite_true, mul_comm]
      · intro x hx' hne
        have hnk : ¬ m^k = x.1 := by
          intro heq
          apply hne
          refine Prod.ext heq.symm ?_
          have he := (Nat.mem_divisorsAntidiagonal.mp hx').1
          rw [← heq, hy] at he
          exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < m) k) he
        rw [ite_eq_right hnk,zero_mul]
    · have hl : (∑ u ∈ ctSet P n, if k ≤ u m then gen P m else 0) = 0 := by
        refine sum_eq_zero fun u hu => ite_eq_right fun hle => hd ?_
        have hmn : u m ≠ 0 := by omega
        rw [← (mem_ctSet.mp hu).1]
        exact dvd_trans (pow_dvd_pow m hle)
          (dvd_prod_of_mem (fun j => j^(u j)) (Finsupp.mem_support_iff.mpr hmn))
      rw [hl]
      symm
      refine sum_eq_zero fun x hx => ?_
      have hnk : ¬ m^k = x.1 := by
        intro he
        apply hd
        rw [he]
        exact (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
      rw [ite_eq_right hnk,zero_mul]
  · simp [gen,hp]

private lemma ct_extend (f : ℕ → ℝ) {x : ℕ} (hx : x ≤ n) :
    primePowers f x = ∑ m ∈ Icc 2 n, ∑ k ∈ Icc 1 n, if m^k = x then f m else 0 := by
  calc
    _ = ∑ m ∈ Icc 2 x, ∑ k ∈ Icc 1 n, if m^k = x then f m else 0 := by
      refine sum_congr rfl fun m hm => sum_subset (Icc_subset_Icc_right hx) ?_
      intro k hk hk'
      refine ite_eq_right fun he => hk' (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,?_⟩)
      exact (Nat.lt_pow_self (mem_Icc.mp hm).1).le.trans_eq he
    _ = _ := by
      refine sum_subset (Icc_subset_Icc_right hx) ?_
      intro m hm hm'
      refine sum_eq_zero fun k hk => ite_eq_right fun he => hm' (mem_Icc.mpr ⟨(mem_Icc.mp hm).1,?_⟩)
      exact (Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hk).1) m).trans_eq he

/-- Dirichlet convolution from the unordered multiplicities in the statement. -/
theorem d_log_eq (P : ℕ → Bool) (n : ℕ) :
    (count P n : ℝ) * Real.log n =
      ∑ x ∈ n.divisorsAntidiagonal, primePowers (gen P) x.1 * (count P x.2 : ℝ) := by
  by_cases hn : n = 0
  · simp [hn,count]
  calc
    _ = ∑ _u ∈ ctSet P n, Real.log n := by rw [sum_const, nsmul_eq_mul, card_ctSet]
    _ = ∑ u ∈ ctSet P n, ∑ m ∈ Icc 2 n, ∑ k ∈ Icc 1 n,
          if k ≤ u m then gen P m else 0 := sum_congr rfl fun _ hu => ct_decompose hu
    _ = ∑ m ∈ Icc 2 n, ∑ k ∈ Icc 1 n, ∑ u ∈ ctSet P n,
          if k ≤ u m then gen P m else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ m ∈ Icc 2 n, ∑ k ∈ Icc 1 n, ∑ x ∈ n.divisorsAntidiagonal,
          (if m^k = x.1 then gen P m else 0) * (count P x.2 : ℝ) := by
      exact sum_congr rfl fun _ hm => sum_congr rfl fun _ hk =>
        ct_single P hn (mem_Icc.mp hm).1 (mem_Icc.mp hk).1
    _ = ∑ x ∈ n.divisorsAntidiagonal, ∑ m ∈ Icc 2 n, ∑ k ∈ Icc 1 n,
          (if m^k = x.1 then gen P m else 0) * (count P x.2 : ℝ) := by
      symm
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun x hx => ?_
      have he := (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
      rw [ct_extend _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) he)]
      simp only [sum_mul]

end BH01.EtaPart

end

noncomputable section
open scoped Classical Topology
open Set Filter
namespace BH01.EtaPart
variable {P : ℕ → Bool} {C : ℝ}

theorem eta_ht : θ < 1/4 := by norm_num [θ]

theorem reg_primes : Regular primes 1 := by
  apply eta_regular zero_lt_one
  intro x hx
  have hx' := zero_le_one.trans hx
  rw [total_primes, abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx')), one_mul]
  refine le_trans ?_ (Real.one_le_rpow hx (show 0 ≤ θ by norm_num [θ]))
  linarith only [Nat.lt_floor_add_one x]

theorem sz_eq :
    EqOn (spectrum primes) zeta {s | θ < s.re} := by
  have hreg := reg_primes
  have hθ := eta_ht
  have hf : AnalyticOnNhd ℂ (spectrum primes) {s | θ < s.re} :=
    fun s hs => (hreg.2.2.2 s hs).2.1
  have hz : AnalyticOnNhd ℂ zeta {s | θ < s.re} := fun s hs => an_zeta s hs
  have h2 : (2:ℂ) ∈ {s : ℂ | θ < s.re} := by
    change θ < (2:ℂ).re
    norm_num
  apply hf.eqOn_of_preconnected_of_eventuallyEq hz (convex_halfSpace_re_gt _).isPreconnected h2
  have h : ∀ᶠ s in 𝓝 (2:ℂ), 1 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1:ℝ) < (2:ℂ).re by norm_num)
  filter_upwards [h] with s hs
  have hne : s ≠ 1 := fun he => by rw [he, Complex.one_re] at hs; exact lt_irrefl _ hs
  rw [sc_F hθ hreg hs, zeta, ite_eq_right hne, ← LSeries_one_eq_riemannZeta hs]
  congr 1
  apply LSeries_congr
  intro n hn
  rw [count_primes (Nat.pos_of_ne_zero hn), Nat.cast_one]
  rfl

theorem ss_logCoeff (P : ℕ → Bool) {s : ℂ} (hs : 4 < s.re) :
    LSeriesSummable (fun n => (primePowers (gen P) n : ℂ)) s := by
  apply LSeriesSummable_of_le_const_mul_rpow hs
  refine ⟨8, ?_⟩
  intro n hn
  rw [Complex.norm_real, Real.norm_eq_abs,
    show (4:ℝ)-1 = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have h1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
  exact (logCoeff_bound P n).trans (calc
    ((n:ℝ)+1)^3 ≤ ((n:ℝ)+n)^3 := by gcongr
    _ = 8*(n:ℝ)^3 := by ring)

private theorem ss_deriv (hθ : θ < 1/4) (hr : Regular P C)
    {s : ℂ} (hs : 4 < s.re) :
    deriv (spectrum P) s = LSeries (fun n => (count P n : ℂ)) s -
      Dir (primePowers (gen P)) s * spectrum P s := by
  let f : ℕ → ℂ := fun n => (count P n : ℂ)
  let g : ℕ → ℂ := fun n => (primePowers (gen P) n : ℂ)
  have hfg : LSeries.logMul f = LSeries.convolution g f := by
    funext n
    rw [LSeries.convolution_def]
    have h := congrArg Complex.ofReal (d_log_eq P n)
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast,
      Complex.natCast_log] at h
    exact (mul_comm _ _).trans h
  have hs' : 1 < s.re := by linarith only [hs]
  have ha : LSeries.abscissaOfAbsConv f ≤ ((1:ℝ):EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun r hr' => sc_sum hθ hr (s:=r) hr')
  have hd := LSeries_hasDerivAt (f:=f) (s:=s) (ha.trans_lt (EReal.coe_lt_coe_iff.mpr hs'))
  rw [hfg, LSeries_convolution' (ss_logCoeff P hs) (sc_sum hθ hr hs')] at hd
  have he : spectrum P =ᶠ[𝓝 s] (fun z : ℂ => z-1) * LSeries f := by
    have h : ∀ᶠ z : ℂ in 𝓝 s, 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs'
    filter_upwards [h] with z hz using sc_F hθ hr hz
  rw [he.deriv_eq, (((hasDerivAt_id' s).sub_const 1).mul hd).deriv, sc_F hθ hr hs']
  change 1 * LSeries f s + (s-1)*(-(LSeries g s * LSeries f s)) =
    LSeries f s - LSeries g s * ((s-1)*LSeries f s)
  ring


theorem eta_diff (hr : Regular P C) {s : ℂ} (hs : 4 < s.re) :
    deriv (spectrum P) s =
      (1 / (s-1) - Dir (primePowers (gen P)) s) * spectrum P s := by
  have hs' : 1 < s.re := by linarith only [hs]
  have hne : s-1 ≠ 0 := sub_ne_zero.mpr
    (fun he => by rw [he,Complex.one_re] at hs'; exact lt_irrefl _ hs')
  rw [ss_deriv eta_ht hr hs, sc_F eta_ht hr hs']
  field_simp 

theorem eta_diff_z {s : ℂ} (hs : 4 < s.re) :
    deriv zeta s = (1 / (s-1) - Dir (primePowers (gen primes)) s) * zeta s := by
  have ht : θ < s.re := eta_ht.trans ((by norm_num : (1:ℝ)/4 < 4).trans hs)
  have he : zeta =ᶠ[𝓝 s] spectrum primes := by
    filter_upwards [anU_open.mem_nhds (show s ∈ anU from ht)] with z hz
    exact (sz_eq (show z ∈ {z : ℂ | θ < z.re} from hz)).symm
  rw [he.deriv_eq, he.eq_of_nhds, eta_diff reg_primes hs]

theorem shifted_nonzero (rh : RiemannHypothesis) {s : ℂ}
    (hs : θ < s.re) : zeta (s + (lam:ℂ)) ≠ 0 := by
  let w := s + (lam:ℂ)
  have hw : 1/2 < w.re := by
    simp only [w, Complex.add_re, Complex.ofReal_re]
    unfold θ at hs
    unfold lam
    linarith
  change zeta w ≠ 0
  unfold zeta
  split
  · exact one_ne_zero
  next he =>
    refine mul_ne_zero (sub_ne_zero.mpr he) ?_
    intro hz
    apply hw.ne'
    refine rh w hz ?_ he
    rintro ⟨n,h⟩
    rw [h] at hw
    simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.add_re,
      Complex.natCast_re, Complex.one_re, Complex.neg_im, Complex.im_ofNat, neg_zero, zero_mul,
      sub_zero] at hw
    linarith only [hw, Nat.cast_nonneg (α:=ℝ) n]

end BH01.EtaPart

end

noncomputable section
open scoped Classical
open Finset
namespace BH01.EtaPart

theorem atom_norm (s : ℂ) (n : ℕ) :
    ‖powAtom s n‖ = Real.exp (-s.re * Real.log n) := by
  simp only [powAtom, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

theorem atom_lt {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 2 ≤ n) :
    ‖powAtom s n‖ < 1 := by
  rw [atom_norm, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs)
    (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))

theorem atom_pow (s : ℂ) (m k : ℕ) : powAtom s (m^k) = powAtom s m ^ k := by
  unfold powAtom
  rw [Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
  congr 1
  ring

private def fcoef (P : ℕ → Bool) (n : ℕ) (r : ℕ × ℕ) : ℝ :=
  if 2 ≤ r.1 ∧ r.1 ^ (r.2+1) = n then gen P r.1 else 0

private lemma fcoef_nn (P : ℕ → Bool) (n : ℕ) (r : ℕ × ℕ) :
    0 ≤ fcoef P n r := by
  unfold fcoef gen
  split_ifs <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl

private lemma fcoef_off {P : ℕ → Bool} {n : ℕ} {r : ℕ × ℕ}
    (h : r ∉ Icc 2 n ×ˢ range n) : fcoef P n r = 0 := by
  apply ite_eq_right
  rintro ⟨h₂,hp⟩
  apply h
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨h₂,(Nat.le_self_pow (Nat.succ_ne_zero _) r.1).trans_eq hp⟩,
    mem_range.mpr ((Nat.lt_succ_self _).trans ((Nat.lt_pow_self h₂).trans_eq hp))⟩

private theorem fcoef_sum (P : ℕ → Bool) (n : ℕ) :
    (∑' r : ℕ × ℕ, fcoef P n r) = primePowers (gen P) n := by
  rw [tsum_eq_sum (s:=Icc 2 n ×ˢ range n) (fun _ h => fcoef_off h), sum_product]
  unfold primePowers
  refine sum_congr rfl fun m hm => ?_
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun k _ => by simp [fcoef, (mem_Icc.mp hm).1, add_comm k 1]

private lemma log_term (P : ℕ → Bool) (n : ℕ) (s : ℂ) :
    LSeries.term (fun n => (primePowers (gen P) n : ℂ)) s n =
    (primePowers (gen P) n : ℂ) * powAtom s n := by
  by_cases hn : n = 0
  · simp [hn,primePowers]
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero
    (Nat.cast_ne_zero.mpr hn), div_eq_mul_inv, ← Complex.exp_neg,
    powAtom, Complex.natCast_log, neg_mul, mul_comm s]

private def matrix (P : ℕ → Bool) (s : ℂ) (n : ℕ) (r : ℕ × ℕ) : ℂ :=
  (fcoef P n r : ℂ) * powAtom s n

private theorem matrix_norm_sum (P : ℕ → Bool) (s : ℂ) (n : ℕ) :
    (∑' r, ‖matrix P s n r‖) =
    ‖LSeries.term (fun n => (primePowers (gen P) n : ℂ)) s n‖ := by
  rw [log_term, norm_mul, ← fcoef_sum]
  simp only [matrix, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fcoef_nn P n _),
    tsum_mul_right, abs_of_nonneg (tsum_nonneg (fcoef_nn P n))]

private theorem matrix_summable (P : ℕ → Bool) {s : ℂ} (hs : 4 < s.re) :
    Summable (Function.uncurry (matrix P s)) := by
  apply summable_norm_iff.mp
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun n => ?_, (ss_logCoeff P hs).norm.congr fun n => (matrix_norm_sum P s n).symm⟩
  refine summable_of_ne_finset_zero (s:=Icc 2 n ×ˢ range n) (fun r hr => ?_)
  simp only [Function.uncurry_apply_pair, matrix, fcoef_off hr, Complex.ofReal_zero, zero_mul,
    norm_zero]

private lemma matrix_sum (P : ℕ → Bool) (s : ℂ) (n : ℕ) :
    (∑' r, matrix P s n r) = LSeries.term (fun n => (primePowers (gen P) n : ℂ)) s n := by
  rw [log_term, ← fcoef_sum]
  unfold matrix
  rw [tsum_mul_right, Complex.ofReal_tsum (fcoef P n)]

private lemma matrix_col (P : ℕ → Bool) (s : ℂ) (m k : ℕ) :
    (∑' n, matrix P s n (m,k)) =
    if 2 ≤ m ∧ P m then (Real.log m : ℂ) * powAtom s m ^ (k+1) else 0 := by
  rw [tsum_eq_single (m^(k+1))]
  · simp only [matrix, fcoef, and_true, gen, atom_pow]
    split_ifs <;> simp_all
  intro n hn
  simp [matrix, fcoef, Ne.symm hn]

def raw (P : ℕ → Bool) (s : ℂ) (m : ℕ) : ℂ :=
  if 2 ≤ m ∧ P m then G s m else 0

private theorem matrix_sum_col (P : ℕ → Bool) {s : ℂ} (hs : 4 < s.re) (m : ℕ) :
    (∑' k : ℕ, ∑' n, matrix P s n (m,k)) = raw P s m := by
  simp_rw [matrix_col]
  unfold raw
  by_cases h : 2 ≤ m ∧ P m
  · simp only [ite_eq_left h, pow_succ', ← mul_assoc, tsum_mul_left]
    rw [tsum_geometric_of_norm_lt_one (atom_lt (by linarith : 0 < s.re) h.1), G, div_eq_mul_inv]
  · simp [h]

theorem raw_sum (P : ℕ → Bool) {s : ℂ} (hs : 4 < s.re) :
    Summable (raw P s) ∧ (∑' m, raw P s m) = Dir (primePowers (gen P)) s := by
  have h := matrix_summable P hs
  have h' : Summable (fun r : ℕ × ℕ => ∑' n : ℕ, matrix P s n r) := h.prod_symm.prod
  constructor
  · exact h'.prod.congr (matrix_sum_col P hs)
  · rw [← (show (fun m => ∑' k : ℕ, ∑' n, matrix P s n (m,k)) = raw P s from
      funext (matrix_sum_col P hs)), ← h'.tsum_prod, h.tsum_comm]
    exact tsum_congr (matrix_sum P s)

end BH01.EtaPart

end

noncomputable section
open scoped Classical
open Finset hiding tsum_subtype
namespace BH01.EtaPart
variable {B : Blocks} {z : ℕ → ℕ} {K : Set ℕ}

private abbrev Label (B : Blocks) := (Σ j : ℕ, ↥(cell B j))

private def rep (B : Blocks) (r : Label B) : ℕ := r.2.val

private lemma rep_inj (B : Blocks) : Function.Injective (rep B) := by
  rintro ⟨j,p⟩ ⟨k,r⟩ (e : p.val = r.val)
  have he : j = k := by
    by_contra h
    exact disjoint_left.mp (cell_disjoint B h) p.property (e.symm ▸ r.property)
  subst k
  exact congrArg (Sigma.mk j) (Subtype.ext e)

private lemma prime_raw (s : ℂ) {n : ℕ} (h : n.Prime) :
    raw primes s n = G s n := by
  simp [raw,primes,h,h.two_le]

def initial (B : Blocks) (s : ℂ) : ℂ :=
  ∑ p ∈ (range (B.y 0)).filter Nat.Prime, G s p

private lemma split_cells (B : Blocks) {s : ℂ} (hs : 4 < s.re) :
    Summable (fun j : ℕ => ∑ p ∈ cell B j, G s p) ∧
    Dir (primePowers (gen primes)) s =
      initial B s + ∑' j : ℕ, ∑ p ∈ cell B j, G s p := by
  let f := raw primes s
  let L := (range (B.y 0)).filter Nat.Prime
  let r := (Set.range (rep B)).indicator f
  obtain ⟨hf,he⟩ := raw_sum primes hs
  have h : Summable (f ∘ rep B) := hf.comp_injective (rep_inj B)
  have eq (j : ℕ) :
      (∑' p : ↥(cell B j), (f ∘ rep B) ⟨j,p⟩) = ∑ p ∈ cell B j, G s p := by
    change (∑' p : ↥(cell B j), f p.val) = _
    rw [Finset.tsum_subtype]
    exact sum_congr rfl fun p hp => prime_raw s (mem_cell.mp hp).2
  have sumr : (∑' n, r n) = ∑' j : ℕ, ∑ p ∈ cell B j, G s p := by
    rw [show r = (Set.range (rep B)).indicator f from rfl, ← tsum_subtype,
      tsum_range f (rep_inj B)]
    change (∑' x, (f ∘ rep B) x) = _
    rw [h.tsum_sigma]
    exact tsum_congr eq
  have hspl : (↑L : Set ℕ).indicator f + r = f := by
    funext n
    rw [Pi.add_apply]
    by_cases hn : n.Prime
    · by_cases h0 : n < B.y 0
      · have hl : n ∈ (↑L : Set ℕ) := mem_filter.mpr ⟨mem_range.mpr h0, hn⟩
        have hr : n ∉ Set.range (rep B) := by
          rintro ⟨⟨j,p⟩,rfl⟩
          exact (not_lt_of_ge ((B.mono.monotone (Nat.zero_le j)).trans
            (mem_cell.mp p.property).1.1)) h0
        rw [Set.indicator_of_mem hl, show r n = 0 from Set.indicator_of_notMem hr _, add_zero]
      · obtain ⟨j,hj,_⟩ := cell_unique B hn (le_of_not_gt h0)
        have hl : n ∉ (↑L : Set ℕ) := fun h => h0 (mem_range.mp (mem_filter.mp h).1)
        have hr : n ∈ Set.range (rep B) := ⟨⟨j,⟨n,hj⟩⟩,rfl⟩
        rw [Set.indicator_of_notMem hl, show r n = f n from Set.indicator_of_mem hr _, zero_add]
    · have hfn : f n = 0 := by simp [f,raw,primes,hn]
      simp [r,Set.indicator,hfn]
  have hin : (∑' n, (↑L : Set ℕ).indicator f n) = initial B s := by
    rw [← tsum_subtype, Finset.tsum_subtype']
    exact sum_congr rfl fun p hp => prime_raw s (mem_filter.mp hp).2
  refine ⟨h.sigma.congr eq, ?_⟩
  rw [← he, ← hin, ← sumr, ← (hf.indicator (↑L : Set ℕ)).tsum_add
    (hf.indicator (Set.range (rep B)))]
  exact (congrArg (fun f : ℕ → ℂ => ∑' n, f n) hspl).symm

private lemma split_edited (hz : Valid B z) (hk : ∀ n ∈ K, 2 ≤ n ∧ ¬ n.Prime)
    {s : ℂ} (hs : 4 < s.re) :
    Summable (fun j => G s (z j)) ∧
    Dir (primePowers (gen (edited z K))) s - Dir (primePowers (gen primes)) s =
      (∑' n : K, G s n.val) - ∑' j, G s (z j) := by
  let f := raw (fun _ => true) s
  have hf : Summable f := (raw_sum (fun _ => true) hs).1
  have hi := (valid_strictMono hz).injective
  have hp (j : ℕ) := (mem_cell.mp (hz j)).2
  have hz' (j : ℕ) : f (z j) = G s (z j) := by simp [f,raw,(hp j).two_le]
  have hk' (n : K) : f n.val = G s n.val := by simp [f,raw,(hk _ n.property).1]
  have hdiff : raw (edited z K) s - raw primes s = K.indicator f - (Set.range z).indicator f := by
    funext n
    simp only [Pi.sub_apply]
    by_cases hn : n ∈ K
    · obtain ⟨h2,hp'⟩ := hk _ hn
      have hnr : n ∉ Set.range z := by rintro ⟨j,rfl⟩; exact hp' (hp j)
      simp [Set.indicator, hn, hnr, raw, f, h2, edited, primes, hp']
    by_cases hnr : n ∈ Set.range z
    · obtain ⟨j,rfl⟩ := hnr
      simp [Set.indicator, hn, raw, f, (hp j).two_le, edited, primes, hp j]
    have hnot : ∀ j, n ≠ z j := fun j he => hnr ⟨j,he.symm⟩
    simp [Set.indicator, hn, hnr, raw, f, edited, primes, hnot]
  obtain ⟨he, he'⟩ := raw_sum (edited z K) hs
  obtain ⟨hp₀,hp₀'⟩ := raw_sum primes hs
  refine ⟨(hf.comp_injective hi).congr hz', ?_⟩
  rw [← he', ← hp₀', ← he.tsum_sub hp₀]
  change (∑' n, (raw (edited z K) s - raw primes s) n) = _
  rw [hdiff]
  simp only [Pi.sub_apply]
  rw [(hf.indicator K).tsum_sub (hf.indicator _), ← tsum_subtype, ← tsum_subtype, tsum_range f hi]
  exact congrArg₂ (· - ·) (tsum_congr hk') (tsum_congr hz')

def rem (B : Blocks) (z : ℕ → ℕ) (K : Set ℕ) (s : ℂ) :=
  ((∑' n : K, G s n.val) - ∑' j : ℕ, gap B z s j) + initial B (s+(lam:ℂ))

theorem rem_eq (hz : Valid B z) (hk : ∀ n ∈ K, 2 ≤ n ∧ ¬ n.Prime)
    {s : ℂ} (hs : 4 < s.re) :
    rem B z K s = Dir (primePowers (gen (edited z K))) s -
      Dir (primePowers (gen primes)) s + Dir (primePowers (gen primes)) (s+(lam:ℂ)) := by
  have hs' : 4 < (s+(lam:ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    have hl : 0 < lam := by norm_num [lam]
    linarith
  obtain ⟨ha,he⟩ := split_edited hz hk hs
  obtain ⟨hb,hb'⟩ := split_cells B hs'
  unfold rem gap
  rw [ha.tsum_sub hb, he, hb']
  ring

end BH01.EtaPart

end

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace BH01.EtaPart

variable {B : Blocks} {z : ℕ → ℕ} {K : Set ℕ}

private theorem analytic_G {n : ℕ} (hn : 2 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (fun t => G t n) s := by
  have ha : AnalyticAt ℂ (fun t => powAtom t n) s :=
    (analyticAt_id.neg.mul analyticAt_const).cexp'
  refine (analyticAt_const.mul ha).div (analyticAt_const.sub ha) (sub_ne_zero.mpr ?_)
  intro h
  exact (atom_lt hs hn).ne (by simpa using congrArg norm h.symm)

private theorem analytic_shift_G {n : ℕ} (hn : 2 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (fun t => G (t+(lam:ℂ)) n) s := by
  have hp : 0 < (s+(lam:ℂ)).re := by
    rw [Complex.add_re,Complex.ofReal_re]
    exact add_pos hs (by norm_num [lam])
  exact (analytic_G (s:=s+(lam:ℂ)) hn hp).comp (f:=fun z : ℂ => z+(lam:ℂ))
    (x:=s) (analyticAt_id.add analyticAt_const)

private theorem analytic_local {ι : Type} (f : ι → ℂ → ℂ) {s : ℂ} (hs : θ < s.re)
    (hf : ∀ i : ι, ∀ t : ℂ, θ < t.re → AnalyticAt ℂ (f i) t)
    (ha : ∃ a : ι → ℝ, Summable a ∧ ∀ᶠ t in 𝓝 s, ∀ i : ι, ‖f i t‖ ≤ a i) :
    AnalyticAt ℂ (fun t => ∑' i, f i t) s := by
  obtain ⟨a,has,ha⟩ := ha
  have hu : ∀ᶠ t : ℂ in 𝓝 s, θ < t.re :=
    anU_open.mem_nhds (show s ∈ anU from hs)
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp (hu.and ha)
  have hd : DifferentiableOn ℂ (fun t => ∑' i, f i t) U :=
    Complex.differentiableOn_tsum_of_summable_norm (F:=f) has
      (fun i t ht => (hf i t (hU ht).1).differentiableAt.differentiableWithinAt)
      ho (fun i _ ht => (hU ht).2 i)
  exact hd.analyticOnNhd ho s hz

private theorem G_bound {s : ℂ} (hs : θ < s.re) {n : ℕ} (hn : 2 ≤ n) :
    ‖G s n‖ ≤ ((θ/2)⁻¹ / (1 - ‖powAtom (θ:ℂ) 2‖)) * (n:ℝ)^(-(θ/2)) := by
  have hθ : 0 < θ := by norm_num [θ]
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2 : Real.log (2:ℕ) ≤ Real.log (n:ℝ) :=
    Real.log_le_log (by norm_num) (Nat.cast_le.mpr hn)
  have h0 := Real.log_natCast_nonneg n
  have ha : ‖powAtom s n‖ ≤ ‖powAtom (θ:ℂ) 2‖ := by
    rw [atom_norm, atom_norm, Complex.ofReal_re]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (neg_le_neg hs.le) h0).trans
      (mul_le_mul_of_nonpos_left h2 (neg_nonpos.mpr hθ.le))
  have hd : 0 < 1 - ‖powAtom (θ:ℂ) 2‖ :=
    sub_pos.mpr (atom_lt (by rw [Complex.ofReal_re]; exact hθ) le_rfl)
  have hden : 1 - ‖powAtom (θ:ℂ) 2‖ ≤ ‖1 - powAtom s n‖ := by
    have h := norm_sub_norm_le (1:ℂ) (powAtom s n)
    rw [norm_one] at h
    exact (sub_le_sub_left ha 1).trans h
  rw [G, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0,
      div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) ?_ hd hden
  rw [atom_norm, Real.rpow_def_of_pos hn0, mul_comm (Real.log (n:ℝ)) (-(θ/2))]
  have hh := half_pos hθ
  have hlog : Real.log n ≤ (θ/2)⁻¹ * Real.exp (θ/2*Real.log n) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hh, mul_comm]
    exact le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hlog (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ h0
  exact (add_le_add_right (neg_le_neg hs.le) (θ/2)).trans_eq (by ring)

theorem rem_analytic (hz : Valid B z) (hk : ∀ n ∈ K, 2 ≤ n ∧ ¬ n.Prime)
    (hks : ∀ σ : ℝ, 0 < σ → Summable (fun n : K => (n.val:ℝ)^(-σ)))
    {s : ℂ} (hs : θ < s.re) : AnalyticAt ℂ (rem B z K) s := by
  have hp : 0 < θ := by norm_num [θ]
  have h1 : AnalyticAt ℂ (fun t => ∑' n : K, G t n.val) s := by
    apply analytic_local (fun n : K => fun t => G t n.val) hs
    · exact fun n _ ht => analytic_G (hk _ n.property).1 (hp.trans ht)
    refine ⟨_,(hks (θ/2) (half_pos hp)).mul_left
      ((θ/2)⁻¹ / (1-‖powAtom (θ:ℂ) 2‖)), ?_⟩
    filter_upwards [anU_open.mem_nhds (show s ∈ anU from hs)] with t ht
    exact fun n => G_bound ht (hk _ n.property).1
  have h2 : AnalyticAt ℂ (fun t => ∑' j, gap B z t j) s := by
    refine analytic_local (fun j : ℕ => fun t => gap B z t j) hs ?_ (gap_local hz hs)
    intro j t ht
    have ha := analytic_G (mem_cell.mp (hz j)).2.two_le (hp.trans ht)
    exact ha.sub (Finset.analyticAt_fun_sum _ fun p h =>
      analytic_shift_G (mem_cell.mp h).2.two_le (hp.trans ht))
  have h3 : AnalyticAt ℂ (fun t => initial B (t+(lam:ℂ))) s :=
    Finset.analyticAt_fun_sum _ fun n hn => analytic_shift_G
      (mem_filter.mp hn).2.two_le (hp.trans hs)
  exact (h1.sub h2).add h3

end BH01.EtaPart

end

noncomputable section
open scoped Classical Topology
open Set Filter
namespace BH01.EtaPart

private theorem so_eq {f g D : ℂ → ℂ} {s : ℂ}
    (hf : AnalyticAt ℂ f s) (hg : AnalyticAt ℂ g s)
    (hf' : analyticOrderAt f s ≠ ⊤) (hg' : analyticOrderAt g s ≠ ⊤)
    (hd : AnalyticAt ℂ D s)
    (he : ∀ᶠ z in 𝓝 s, AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧
      f z * g z * D z = f z * deriv g z - deriv f z * g z) :
    analyticOrderAt f s = analyticOrderAt g s := by
  have hf₀ : ∀ᶠ z in 𝓝[≠] s, f z ≠ 0 :=
    hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => hf' (analyticOrderAt_eq_top.mpr h))
  have hg₀ : ∀ᶠ z in 𝓝[≠] s, g z ≠ 0 :=
    hg.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => hg' (analyticOrderAt_eq_top.mpr h))
  have hlog : logDeriv (g / f) =ᶠ[𝓝[≠] s] D := by
    filter_upwards [hf₀,hg₀,he.filter_mono nhdsWithin_le_nhds] with z hfz hgz hz
    rw [logDeriv_div z hgz hfz hz.2.1.differentiableAt hz.1.differentiableAt,
      logDeriv_apply, logDeriv_apply, div_sub_div _ _ hgz hfz, div_eq_iff (mul_ne_zero hgz hfz)]
    exact (show deriv g z * f z - g z * deriv f z =
      f z * deriv g z - deriv f z * g z by ring).trans
      (hz.2.2.symm.trans (by ring))
  have hn : 0 ≤ meromorphicOrderAt (logDeriv (g / f)) s := by
    rw [meromorphicOrderAt_congr hlog]
    exact hd.meromorphicOrderAt_nonneg
  have hord : meromorphicOrderAt (g / f) s =
      (((analyticOrderNatAt g s:ℤ) - (analyticOrderNatAt f s:ℤ) : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_div hg.meromorphicAt hf.meromorphicAt,
      hf.meromorphicOrderAt_eq, hg.meromorphicOrderAt_eq,
      ← Nat.cast_analyticOrderNatAt hf', ← Nat.cast_analyticOrderNatAt hg',
      ENat.map_natCast, ENat.map_natCast]
    rfl
  by_contra hne
  have hne' : (analyticOrderNatAt g s:ℤ) ≠ (analyticOrderNatAt f s:ℤ) := by
    intro h
    apply hne
    rw [← Nat.cast_analyticOrderNatAt hf', ← Nat.cast_analyticOrderNatAt hg',
      Nat.cast_injective h]
  have h₁ : meromorphicOrderAt (g / f) s ≠ 0 := by
    rw [hord, ← WithTop.coe_zero, Ne, WithTop.coe_inj]
    exact sub_ne_zero.mpr hne'
  have h₂ : meromorphicOrderAt (g / f) s ≠ ⊤ := by rw [hord]; exact WithTop.coe_ne_top
  rw [meromorphicOrderAt_logDeriv_eq_neg_one h₁ h₂] at hn
  exact (not_le.mpr (WithTop.coe_lt_coe.mpr (neg_one_lt_zero : (-1:ℤ) < 0))) hn

variable {B : Blocks} {z : ℕ → ℕ} {K : Set ℕ} {C : ℝ}

private def target : ℂ → ℂ := zeta * (fun s : ℂ => s - (β:ℂ))

private def adjust (B : Blocks) (z : ℕ → ℕ) (K : Set ℕ) (s : ℂ) : ℂ :=
  rem B z K s + logDeriv zeta (s + (lam:ℂ))

private theorem adjust_analytic (rh : RiemannHypothesis) (hz : Valid B z)
    (hk : ∀ n ∈ K, 2 ≤ n ∧ ¬ n.Prime)
    (hks : ∀ σ : ℝ, 0 < σ → Summable (fun n : K => (n.val:ℝ)^(-σ))) :
    AnalyticOnNhd ℂ (adjust B z K) anU := by
  intro s hs
  have ht : θ < s.re := hs
  have hl : θ < (s+(lam:ℂ)).re := by
    rw [Complex.add_re,Complex.ofReal_re]
    exact ht.trans (lt_add_of_pos_right _ (by norm_num [lam]))
  have ha := an_zeta (s+(lam:ℂ)) hl
  have hd : AnalyticAt ℂ (logDeriv zeta) (s+(lam:ℂ)) :=
    ha.deriv.div ha (shifted_nonzero rh ht)
  have he : AnalyticAt ℂ (fun t => logDeriv zeta (t+(lam:ℂ))) s :=
    hd.comp (f:=fun t : ℂ => t+(lam:ℂ)) (x:=s) (analyticAt_id.add analyticAt_const)
  exact (rem_analytic hz hk hks ht).add he

private theorem target_analytic : AnalyticOnNhd ℂ target anU :=
  fun s hs => (an_zeta s hs).mul (analyticAt_id.sub analyticAt_const)

private theorem adjust_far (rh : RiemannHypothesis) (hz : Valid B z)
    (hk : ∀ n ∈ K, 2 ≤ n ∧ ¬ n.Prime) (hr : Regular (edited z K) C)
    {s : ℂ} (hs : 4 < s.re) :
    spectrum (edited z K) s * target s * adjust B z K s =
      spectrum (edited z K) s * deriv target s - deriv (spectrum (edited z K)) s * target s := by
  have ht : θ < s.re := eta_ht.trans ((by norm_num : (1:ℝ)/4 < 4).trans hs)
  have hl : 4 < (s+(lam:ℂ)).re := by
    rw [Complex.add_re,Complex.ofReal_re]
    exact hs.trans (lt_add_of_pos_right _ (by norm_num [lam]))
  have he : s + (lam:ℂ) - 1 = s - (β:ℂ) := by
    norm_num [lam,β]
    ring
  have hne : s - (β:ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    rw [e, Complex.ofReal_re] at hs
    norm_num [β] at hs
  have hzn := shifted_nonzero rh ht
  have hdl : logDeriv zeta (s+(lam:ℂ)) =
      1 / (s - (β:ℂ)) - Dir (primePowers (gen primes)) (s+(lam:ℂ)) := by
    rw [logDeriv_apply, eta_diff_z hl, he, mul_div_cancel_right₀ _ hzn]
  have hd : deriv target s = deriv zeta s * (s - (β:ℂ)) + zeta s * 1 :=
    ((an_zeta s ht).differentiableAt.hasDerivAt.mul
      ((hasDerivAt_id' s).sub_const (β:ℂ))).deriv
  rw [hd, adjust, rem_eq hz hk hs, hdl, eta_diff hr hs, eta_diff_z hs,
      target, Pi.mul_apply]
  field_simp
  ring

private theorem order_target (rh : RiemannHypothesis) (hz : Valid B z)
    (hk : ∀ n ∈ K, 2 ≤ n ∧ ¬ n.Prime)
    (hks : ∀ σ : ℝ, 0 < σ → Summable (fun n : K => (n.val:ℝ)^(-σ)))
    (hr : Regular (edited z K) C) {s : ℂ} (hs : θ < s.re) :
    analyticOrderAt (spectrum (edited z K)) s = analyticOrderAt target s := by
  let f := spectrum (edited z K)
  have hf : AnalyticOnNhd ℂ f anU := fun w hw => (hr.2.2.2 _ hw).2.1
  have hg := target_analytic
  have hd := adjust_analytic rh hz hk hks
  have hc : IsPreconnected anU := (convex_halfSpace_re_gt θ).isPreconnected
  have h5 : (5:ℂ) ∈ anU := by change θ < (5:ℂ).re; norm_num [θ]
  have he : EqOn (fun w => f w * target w * adjust B z K w)
      (fun w => f w * deriv target w - deriv f w * target w) anU := by
    apply ((hf.mul hg).mul hd).eqOn_of_preconnected_of_eventuallyEq
      ((hf.mul hg.deriv).sub (hf.deriv.mul hg)) hc h5
    have h : ∀ᶠ w in 𝓝 (5:ℂ), 4 < w.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (4:ℝ) < (5:ℂ).re by norm_num)
    filter_upwards [h] with w hw using adjust_far rh hz hk hr hw
  have hf1 : f 1 ≠ 0 := by simp [f,spectrum]
  have hg1 : target 1 ≠ 0 := by
    rw [target, Pi.mul_apply]
    exact mul_ne_zero (by simp [zeta]) (by norm_num [β])
  have hft := hf.analyticOrderAt_ne_top_of_isPreconnected hc anU_one hs
    ((hf 1 anU_one).analyticOrderAt_eq_zero.mpr hf1 ▸ ENat.zero_ne_top)
  have hgt := hg.analyticOrderAt_ne_top_of_isPreconnected hc anU_one hs
    ((hg 1 anU_one).analyticOrderAt_eq_zero.mpr hg1 ▸ ENat.zero_ne_top)
  refine so_eq (hf s hs) (hg s hs) hft hgt (hd s hs) ?_
  filter_upwards [anU_open.mem_nhds (show s ∈ anU from hs)] with w hw
  exact ⟨hf w hw,hg w hw,he hw⟩

theorem one_exception (rh : RiemannHypothesis) (hz : Valid B z)
    (hk : ∀ n ∈ K, 2 ≤ n ∧ ¬ n.Prime)
    (hks : ∀ σ : ℝ, 0 < σ → Summable (fun n : K => (n.val:ℝ)^(-σ)))
    (hr : Regular (edited z K) C) :
    {s : ℂ | θ < s.re ∧ ¬ Same (edited z K) s} = {(β:ℂ)} := by
  ext s
  change (θ < s.re ∧ ¬ Same (edited z K) s) ↔ s = (β:ℂ)
  have ho {w : ℂ} (hw : θ < w.re) :
      analyticOrderAt (spectrum (edited z K)) w =
        analyticOrderAt zeta w + analyticOrderAt (fun t : ℂ => t-(β:ℂ)) w := by
    rw [order_target rh hz hk hks hr hw]
    exact analyticOrderAt_mul (an_zeta w hw) (analyticAt_id.sub analyticAt_const)
  constructor
  · rintro ⟨hs,hne⟩
    by_contra h
    apply hne
    rw [Same, ho hs, analyticOrderAt_id_sub_const_of_ne h, add_zero]
  rintro rfl
  have hs : θ < (β:ℂ).re := by norm_num [θ,β]
  refine ⟨hs, ?_⟩
  have hz1 : zeta 1 ≠ 0 := by simp [zeta]
  have ht := an_zeta.analyticOrderAt_ne_top_of_isPreconnected
    (convex_halfSpace_re_gt θ).isPreconnected anU_one (show (β:ℂ) ∈ anU from hs)
    ((an_zeta 1 anU_one).analyticOrderAt_eq_zero.mpr hz1 ▸ ENat.zero_ne_top)
  rw [Same, ho hs, analyticOrderAt_id_sub_const_self, ← Nat.cast_analyticOrderNatAt ht]
  intro he
  have h : analyticOrderNatAt zeta (β:ℂ) + 1 = analyticOrderNatAt zeta (β:ℂ) := by
    exact_mod_cast he
  omega

end BH01.EtaPart

namespace BH01

theorem eta (rh : RiemannHypothesis) {B : Blocks} {z : ℕ → ℕ} (hz : Valid B z)
    {K : Set ℕ} (hk : ∀ n ∈ K, 2 ≤ n ∧ ¬ n.Prime)
    (hks : ∀ σ : ℝ, 0 < σ → Summable (fun n : K => (n.val:ℝ)^(-σ)))
    {C : ℝ} (hC : 0 < C) (he : ∀ x : ℝ, 1 ≤ x → |total (edited z K) x - x| ≤ C*x^θ) :
    Regular (edited z K) C ∧ {s : ℂ | θ < s.re ∧ ¬ Same (edited z K) s} = {(β:ℂ)} := by
  have hr := EtaPart.eta_regular hC he
  exact ⟨hr, EtaPart.one_exception rh hz hk hks hr⟩

end BH01

end
