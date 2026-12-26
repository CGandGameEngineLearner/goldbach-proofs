import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U11
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger012 for the common LinnikFiveUnconditional environment.

/- GramEval -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

lemma pulse_prime {p : ℕ} (hp : p.Prime) (h : A ⊆ Ico 1 p) (f : ℕ → ℝ) :
    pulse A f p = worth A f := by
  apply sum_congr rfl
  intro q hq
  have ht := mem_Ico.mp (h hq)
  by_cases he : Squarefree q
  · have hn : Nat.Coprime q (p:ℤ).natAbs := by
      rw [Int.natAbs_natCast]
      exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
        (Nat.le_of_dvd ht.1 hd).not_gt ht.2)).symm
    rw [wave_free he hn,mul_comm]
  rw [wave_non he,Pi.zero_apply,mu,ite_eq_right he,mul_zero,zero_mul]

lemma avg_eq [NeZero X] (F : ℤ → ℝ) :
    (𝔼 x : ZMod X, F x.val) = (∑ i ∈ range X, F i)/X := by
  rw [expect_eq_sum_div_card,card_univ,ZMod.card,Ram.residue_sum]

theorem eval_pulse (C : ℝ) (hc : 0 ≤ C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ {A : Finset ℕ} {f : ℕ → ℝ},
    A ⊆ Icc 1 (limit X) → (∀ q ∈ A, |f q| ≤ C) →
      |(𝔼 x : ZMod X, pulse A f x.val ^ 2) - gram A f| ≤ ε := by
  filter_upwards [tiny C he] with X h
  intro _ A f hs hf
  have e := (pulse_calc hs hc hf X 0).trans h
  simp only [zero_add] at e
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr (NeZero.pos X)
  rw [avg_eq (fun x => pulse A f x^2),div_sub' hx.ne',abs_div,abs_of_pos hx,
    div_le_iff₀ hx]
  exact e


end
end Linnik2.Skew.Band.Mean

end

/- QuadRestore -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic smoothLength size a)

def den (B y : ℕ) := residueMass B * TZPS.sqfHarmonic (wheel B) y
def box (A : Finset ℕ) := pulse A (fun _ => 1)

theorem normalized [NeZero (wheel B)] (hb : 0 < B) (x : ZMod (wheel B*N)) :
    sharp B y x = box (enlarged B y) x.val ^ 2 / den B y := by
  obtain ⟨⟨i,t⟩,rfl⟩ := (classes (wheel B) N).surjective x
  change sharp B y (embed (wheel B) i.val t) =
    box (enlarged B y) (embed (wheel B) i.val t).val ^ 2 / den B y
  rw [embed_id i.isLt,sharp,lift_embed _ i.isLt,steep_eq,box,extended_eq hb,hub_value hb,den]
  have he : scale B (i.val + wheel B * t.val) = scale B i.val := by simp [scale]
  rw [he]
  by_cases hc : (wheel B).Coprime i.val
  · have hh := zero_lt_one.trans_le (residue_ge B)
    simp only [scale,ite_eq_left hc,mul_pow,div_mul_eq_div_div]
    rw [sq (residueMass B),mul_assoc,mul_div_cancel_left₀ _ hh.ne',mul_div_assoc]
  · simp only [scale,ite_eq_right hc,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_div]

lemma tail_eq (hb : 0 < B) (y : ℕ) (x : ℤ) :
    box (enlarged B y) x - box (fullSet y) x = box (rim B y) x := by
  rw [box,box,box,pulse,pulse,pulse,rim,sum_sdiff_eq_sub (expand_inside hb)]


end
end Linnik2.Cubes.Full.Half

end

/- QuadMass -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic smoothLength size a)

lemma box_point (A : Finset ℕ) : box A 1 = ∑ q ∈ A, mu q := by
  refine sum_congr rfl fun q _ => ?_
  rw [one_mul]
  by_cases h : Squarefree q
  · rw [wave_free h (by simp)]
  · rw [wave_non h,Pi.zero_apply,mu,ite_eq_right h]

lemma clean_one (B y : ℕ) : clear B y 1 = TZPS.sqfHarmonic (wheel B) y := by
  change box (cleanSet B y) 1 = ∑ q ∈ cleanSet B y, 1/(q.totient:ℝ)
  rw [box_point]
  exact sum_congr rfl fun _ h => by rw [mu,ite_eq_left (mem_filter.mp h).2.1]

lemma den_eq (hb : 0 < B) (y : ℕ) : (∑ q ∈ enlarged B y, mu q) = den B y := by
  rw [←box_point]
  have e := extended_eq (y:=y) hb 1
  rw [hub_unit 1 _ (by simp),Nat.cast_one,clean_one] at e
  exact e

lemma raw_mass (y : ℕ) : (∑ q ∈ fullSet y, mu q) = Skew.Band.mass y := by
  rw [Skew.Band.mass,Nat.floor_natCast]
  refine sum_subset (filter_subset _ _) ?_
  intro q h hn
  rw [mu,ite_eq_right fun t => hn (mem_filter.mpr ⟨h,t⟩)]

lemma raw_power (A : Finset ℕ) : gram A (fun _ => 1) = ∑ q ∈ A, mu q := by
  simp [gram]


end
end Linnik2.Cubes.Full.Half

end

/- QuadSmooth -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}

def Plateau (u : ℝ → ℝ) (t : ℝ) := ∀ x, 0 ≤ x → x ≤ t → u x = 1

theorem shape_at (ht : 0 < t) (hl : t < 1) :
    ∃ u : ℝ → ℝ, Shape u ∧ Plateau u t := by
  let φ : ContDiffBump (0:ℝ) := ⟨t,1,ht,hl⟩
  have hp : Plateau φ t := by
    intro x hx h
    apply φ.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hx]
    exact h
  refine ⟨φ,⟨φ.contDiff,φ.hasCompactSupport,fun x => ⟨φ.nonneg' x,φ.le_one⟩,?_,
    ⟨t,ht,hl.le,hp⟩⟩,hp⟩
  intro x h
  apply φ.zero_of_le_dist
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans h)]
  exact h

def taper (u : ℝ → ℝ) (y q : ℕ) := if q ≤ y then u (log q/log y) else 0

lemma taper_eval (u : ℝ → ℝ) (hb : 0 < B) (y : ℕ) (x : ℤ) :
    pulse (enlarged B y) (taper u y) x = Bsum u y x.natAbs := by
  rw [pulse,Bsum]
  refine Eq.trans (sum_subset (expand_inside hb) ?_).symm ?_
  · intro q h hn
    have he := mem_filter.mp (expand_outside hb h)
    have hg : ¬ q ≤ y := fun v => hn (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨(mem_Icc.mp he.1).1,v⟩,he.2⟩)
    rw [taper,ite_eq_right hg,zero_mul]
  refine Eq.trans (sum_congr (s₂:=fullSet y) rfl ?_)
    (sum_subset (filter_subset Squarefree (Icc 1 y)) ?_)
  · intro q h
    rw [taper,ite_eq_left (mem_Icc.mp (mem_filter.mp h).1).2,wave]
    ring
  intro q h hg
  have he : ¬ Squarefree q := fun h' => hg (mem_filter.mpr ⟨h,h'⟩)
  have hw : wave q x = 0 := by rw [wave_non he,Pi.zero_apply]
  rw [mul_div_right_comm]
  exact mul_eq_zero_of_left hw _


end
end Linnik2.Cubes.Full.Half

end

/- QuadOmit -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}

def omitted (u : ℝ → ℝ) (y q : ℕ) := 1 - taper u y q

theorem omit_eval (u : ℝ → ℝ) (hb : 0 < B) (y : ℕ) (x : ℤ) :
    pulse (enlarged B y) (omitted u y) x =
      box (enlarged B y) x - Bsum u y x.natAbs := by
  rw [←taper_eval u hb,box,pulse,pulse,pulse,←sum_sub_distrib]
  simp only [omitted,sub_mul]

lemma omitted_le (hu : Shape u) (y q : ℕ) : |omitted u y q| ≤ 1 := by
  rw [omitted,abs_le,taper]
  split
  · constructor <;> linarith [hu.range (log q/log y)]
  · norm_num

lemma interior (hy : 1 < y) (ht : t ≤ 1) : ⌊(y:ℝ)^t⌋₊ ≤ y :=
  Nat.floor_le_of_le (rpow_le_self_of_one_le (by exact_mod_cast Nat.le_of_lt hy) ht)

lemma tap_flat (hy : 1 < y) (ht : t ≤ 1) (hu : Plateau u t) (hq : q ∈ fullSet ⌊(y:ℝ)^t⌋₊) :
    omitted u y q = 0 := by
  have hp : 1 < (y:ℝ) := by exact_mod_cast hy
  obtain ⟨hl,hr⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hm := (Nat.le_floor_iff (by positivity : 0 ≤ (y:ℝ)^t)).mp hr
  have e := log_le_log (by positivity) hm
  rw [log_rpow (by positivity)] at e
  rw [omitted,taper,ite_eq_left (hr.trans (interior hy ht)),hu _
    (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)) ((div_le_iff₀ (log_pos hp)).mpr e),
    sub_self]

theorem omitted_gram (hb : 0 < B) (hy : 1 < y) (ht : t ≤ 1) (hu : Shape u) (he : Plateau u t) :
    gram (enlarged B y) (omitted u y) ≤ den B y - Skew.Band.mass ((y:ℝ)^t) := by
  have hi : fullSet ⌊(y:ℝ)^t⌋₊ ⊆ enlarged B y :=
    (filter_subset_filter Squarefree (Icc_subset_Icc le_rfl (interior hy ht))).trans
      (expand_inside hb)
  have hf : Skew.Band.mass ((y:ℝ)^t) = ∑ q ∈ fullSet ⌊(y:ℝ)^t⌋₊, mu q := by
    rw [raw_mass,Skew.Band.mass,Skew.Band.mass,Nat.floor_natCast]
  rw [hf,←den_eq hb,←sum_sdiff_eq_sub hi,gram]
  refine Eq.trans_le (sum_subset (show enlarged B y \ fullSet ⌊(y:ℝ)^t⌋₊ ⊆ enlarged B y from
    sdiff_subset) ?_).symm ?_
  · intro q h hn
    have hh : q ∈ fullSet ⌊(y:ℝ)^t⌋₊ := Classical.byContradiction fun h' => hn (mem_sdiff.mpr ⟨h,h'⟩)
    rw [tap_flat hy ht he hh,zero_pow (by decide : 2 ≠ 0),mul_zero]
  exact sum_le_sum fun q _ => mul_le_of_le_one_right (mu_nonneg _) (by
    rw [←sq_abs];exact pow_le_one₀ (abs_nonneg _) (omitted_le hu _ _))


end
end Linnik2.Cubes.Full.Half

end

/- QuadCosts -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}

lemma fits_limit (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, enlarged B (smoothLength X) ⊆ Icc 1 (limit X) := by
  have hn : size a < 0.4748+0.000005 := by norm_num [size,a]
  filter_upwards [large,power_fit (W:=1) (wheel B:ℝ) hn] with X H h
  rw [one_mul] at h
  have hx := H.pos
  have hs := mul_le_mul_of_nonneg_left (Skew.Band.cutoff_size hx (size a)) (Nat.cast_nonneg (wheel B))
  rw [Real.rpow_def_of_pos (by positivity) (0.4748+0.000005),mul_comm (log _)] at h
  have he := Skew.Band.ceiling_bounds H.log (show 0 ≤ (0.4748:ℝ) by norm_num)
  refine (expand_outside hb).trans ((filter_subset _ _).trans (Icc_subset_Icc le_rfl ?_))
  exact Nat.cast_le (α:=ℝ) |>.mp (by
    rw [Nat.cast_mul]
    exact ((hs.trans_lt h).trans he.2.1).le)

lemma log_round (H : Large X) :
    |log (smoothLength X) - size a * log X| ≤ 1 := by
  have hy : 1 ≤ (smoothLength X:ℝ) := by exact_mod_cast le_trans (by decide) H.lengths.1
  have hp := zero_lt_one.trans_le hy
  have hm : exp (size a * log X) < (smoothLength X:ℝ)+1 := Nat.lt_floor_add_one _
  have hi : exp (size a * log X) ≤ 2*(smoothLength X:ℝ) := by linarith
  have hs := log_le_log (exp_pos _) hi
  have h := log_le_log hp (Skew.Band.cutoff_le (log X) (size a))
  rw [log_mul (by norm_num) hp.ne',log_exp] at hs
  rw [log_exp] at h
  rw [abs_le]
  constructor <;> linarith [log_two_lt_d9]

theorem den_cost (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X}, Large X → |den B (smoothLength X) - size a * log X| ≤ C := by
  obtain ⟨C,hC,h⟩ := profile_approx hb
  refine ⟨C+1,by positivity,?_⟩
  intro X H
  exact (abs_sub_le _ (log (smoothLength X)) _).trans
    (add_le_add (h _ (le_trans (by decide) H.lengths.1)) (log_round H))


end
end Linnik2.Cubes.Full.Half

end

/- QuadApprox -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}

def high (u : ℝ → ℝ) (B X : ℕ) (x : ℤ) :=
  box (enlarged B (smoothLength X)) x - Bsum u (smoothLength X) x.natAbs

theorem omit_bound (hb : 0 < B) (hu : Shape u) (he : Plateau u t) (ht : 0 ≤ t) (hl : t ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X}, Large X →
      gram (enlarged B (smoothLength X)) (omitted u (smoothLength X)) ≤
        (1-t)*log X + C := by
  obtain ⟨C,hC,h⟩ := profile_approx hb
  obtain ⟨D,hD,hd⟩ := mass_asymptotic
  refine ⟨C+D,by linarith,?_⟩
  intro X H
  have hm := H.lengths.1
  have hy : 1 ≤ (smoothLength X:ℝ) := by exact_mod_cast le_trans (by decide) hm
  have hpos := zero_lt_one.trans_le hy
  have ha := log_le_log hpos (Nat.cast_le.mpr (H.lengths.2.2.trans H.length_le))
  have hh := (abs_le.mp (hd (one_le_rpow hy ht))).1
  rw [log_rpow hpos] at hh
  refine (omitted_gram hb hm hl hu he).trans ?_
  rw [den]
  linarith only [hh,(abs_le.mp (h _ (le_trans (by decide) hm))).2,
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hl)]

theorem approximation {ε : ℝ} (he : 0 < ε) :
    ∃ u : ℝ → ℝ, Shape u ∧ ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      (𝔼 x : ZMod X, high u B X x.val ^ 2) ≤ ε * log X := by
  let δ := min (ε/2) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/2 := min_le_right ..
  obtain ⟨u,hu,hh⟩ := shape_at (by linarith : 0 < 1-δ) (by linarith)
  refine ⟨u,hu,?_⟩
  intro B hb
  obtain ⟨C,hC,h⟩ := omit_bound hb hu hh (by linarith) (by linarith)
  have hv := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,fits_limit hb,eval_pulse 1 zero_le_one zero_lt_one,
    hv.eventually_ge_atTop ((C+1)/δ)] with X H hf ha hc
  intro _
  have hz := ha hf (fun q _ => omitted_le hu (smoothLength X) q)
  simp only [omit_eval _ hb] at hz
  have hw : C+1 ≤ log X * δ := (div_le_iff₀ hd).mp hc
  unfold high
  linarith only [(abs_le.mp hz).2,h H,hw,mul_le_mul_of_nonneg_right
    (show δ ≤ ε/2 from min_le_left ..) (log_natCast_nonneg X)]


end
end Linnik2.Cubes.Full.Half

end

/- SiftClip -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

def P (X : ℕ) (x : ZMod X) := prime (limit X) x
def sumClass (X q l : ℕ) := ∑ p ∈ Ioc 0 X with p.Prime ∧ p ≡ l [MOD q], log p
def clipped (X q l : ℕ) := ∑ p ∈ range X,
  if (p.Prime ∧ limit X < p) ∧ p ≡ l [MOD q] then log p else 0

lemma clip_delta (X q l : ℕ) :
    |sumClass X q l - clipped X q l| ≤ (limit X+2:ℝ)*log X := by
  let f (p : ℕ) := if p.Prime ∧ p ≡ l [MOD q] then log p else 0
  let g (p : ℕ) := if (p.Prime ∧ limit X < p) ∧ p ≡ l [MOD q] then log p else 0
  have hsum : sumClass X q l = ∑ p ∈ range (X+1), f p := by
    rw [sumClass,sum_filter,Nat.range_succ_eq_Icc_zero,
      ←add_sum_Ioc_eq_sum_Icc (Nat.zero_le X)]
    simp [f]
  have hb (p) (hp : p ∈ range X) :
      |f p-g p| ≤ if p ∈ range (limit X+1) then log X else 0 := by
    have e : log p ≤ log X := by
      by_cases hz : p = 0
      · rw [hz,Nat.cast_zero,log_zero];exact log_natCast_nonneg _
      exact log_le_log (by positivity) (Nat.cast_le.mpr (mem_range.mp hp).le)
    simp only [mem_range,Nat.lt_succ_iff]
    by_cases h : p ≤ limit X
    · simp only [f,g,ite_eq_left h,not_lt.mpr h,and_false,false_and,↓reduceIte,sub_zero]
      split
      · rw [abs_of_nonneg (log_natCast_nonneg _)];exact e
      · rw [abs_zero];exact log_natCast_nonneg _
    · simp [f,g,h,lt_of_not_ge h]
  have he : |f X| ≤ log X := by
    unfold f
    split
    · rw [abs_of_nonneg (log_natCast_nonneg _)]
    · rw [abs_zero];exact log_natCast_nonneg _
  rw [hsum,sum_range_succ,clipped,add_sub_right_comm,←sum_sub_distrib]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum hb)) he).trans ?_)
  have hh : (∑ p ∈ range X, if p ∈ range (limit X+1) then log X else 0) ≤
      (limit X+1:ℝ)*log X := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have hs := card_le_card (show (range X).filter (· ∈ range (limit X+1)) ⊆ range (limit X+1)
      from fun p h => (mem_filter.mp h).2)
    rw [card_range] at hs
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (log_natCast_nonneg _)
  linarith


end
end Linnik2.Cubes.Full.Half

end

/- SiftPnt -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

theorem clip_small (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (limit X+2:ℝ)*log X ≤ ε * X := by
  have hh := (isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ) < 0.5)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [large,hh.eventually_lt_const (show 0 < ε/2 by positivity)] with X H h
  have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr H.pos
  have ht : log X ≤ ε/2 * (X:ℝ)^(0.5:ℝ) := (div_lt_iff₀
    (rpow_pos_of_pos hp (0.5:ℝ))).mp h |>.le
  have ha : (limit X:ℝ) ≤ (X:ℝ)^(0.5:ℝ) :=
    (Skew.Band.ceiling_size H.pos H.log (show 0 ≤ (0.4748:ℝ) by norm_num)).trans
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast H.pos) (by norm_num))
  have hb : 2 ≤ (limit X:ℝ) := by exact_mod_cast H.lower
  have hk : (limit X+2:ℝ) ≤ 2*(X:ℝ)^(0.5:ℝ) := by linarith
  refine (mul_le_mul hk ht (log_natCast_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← rpow_add hp,show (0.5:ℝ)+0.5 = 1 by norm_num,rpow_one]
  ring

theorem clipped_PNT [NeZero q] (hc : l.Coprime q) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, |clipped X q l / X - (q.totient:ℝ)⁻¹| ≤ ε := by
  have hu := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop hc).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh : 0 < ε/2 := by positivity
  filter_upwards [eventually_ge_atTop 1,Metric.tendsto_nhds.mp hu _ hh,
    clip_small hh] with X hX h h'
  have hp : 0 < (X:ℝ) := by positivity
  simp only [Function.comp_apply,Nat.floor_natCast,Real.dist_eq] at h
  have e : |sumClass X q l / X - clipped X q l / X| ≤ ε/2 := by
    rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (clip_delta X q l).trans h'
  apply (abs_sub_le _ (sumClass X q l / X) _).trans
  rw [abs_sub_comm]
  exact (add_le_add e h.le).trans_eq (add_halves ε)


end
end Linnik2.Cubes.Full.Half

end

/- SiftWeights -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

theorem PNT_class [NeZero q] (hc : l.Coprime q) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    |(𝔼 x : ZMod X, if x.val ≡ l [MOD q] then P X x else 0) - (q.totient:ℝ)⁻¹| ≤ ε := by
  filter_upwards [clipped_PNT hc he] with X h
  intro _
  rw [expect_eq_sum_div_card,card_univ,ZMod.card]
  have e : (∑ x : ZMod X, if x.val ≡ l [MOD q] then P X x else 0) = clipped X q l := by
    refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr (ZMod.val_lt x))
      (fun _ _ _ _ e => ZMod.val_injective X e) ?_ ?_
    · exact fun i hi => ⟨i,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
    intro i _
    simp only [P,prime]
    split_ifs <;> grind
  rw [e]
  exact h

theorem PNT (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], |(𝔼 x : ZMod X, P X x) - 1| ≤ ε := by
  simpa only [Nat.modEq_one,↓reduceIte,Nat.totient_one,Nat.cast_one,inv_one] using
    PNT_class (q:=1) (l:=1) (by decide) he

lemma P_range [NeZero X] (x : ZMod X) : 0 ≤ P X x ∧ P X x ≤ log X := by
  rw [P,prime]
  split
  · next h => exact ⟨log_natCast_nonneg _,
      log_le_log (Nat.cast_pos.mpr h.1.pos) (Nat.cast_le.mpr (ZMod.val_lt x).le)⟩
  exact ⟨le_rfl,log_natCast_nonneg _⟩

lemma P_square [NeZero X] (x : ZMod X) : P X x ^ 2 ≤ log X * P X x := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right (P_range x).2 (P_range x).1


end
end Linnik2.Cubes.Full.Half

end

/- SiftCarrier -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

def V (X : ℕ) (x : ZMod X) := carrier 75 X x.val
def capital (X : ℕ) := worth (mask 75 X) (profile 75 X)
def price (X : ℕ) := gram (mask 75 X) (profile 75 X)
def L (B X : ℕ) (x : ZMod X) := box (enlarged B (smoothLength X)) x.val
def base (B X : ℕ) := den B (smoothLength X)

lemma P_apply (x : ZMod X) {A : Finset ℕ} (ha : A ⊆ Icc 1 (limit X)) (f : ℕ → ℝ) :
    pulse A f x.val * P X x = worth A f * P X x := by
  rw [P,prime]
  split
  · next h =>
      have hs : A ⊆ Ico 1 x.val := ha.trans fun q e =>
        mem_Ico.mpr ⟨(mem_Icc.mp e).1,(mem_Icc.mp e).2.trans_lt h.2⟩
      rw [pulse_prime h.1 hs]
  rw [mul_zero,mul_zero]

lemma V_on_prime (H : Large X) (x : ZMod X) :
    V X x * P X x = capital X * P X x := P_apply x (mask_small H) _

lemma L_on_prime (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ (x : ZMod X), L B X x * P X x = base B X * P X x := by
  filter_upwards [fits_limit hb] with X h
  intro x
  rw [base,←den_eq hb,L,box,P_apply x h]
  simp only [worth,mul_one]

lemma small_mask (H : Large X) : mask 75 X ⊆ Icc 1 X :=
  (mask_small H).trans (Icc_subset_Icc le_rfl (H.lengths.2.1.trans H.length_le))

lemma cap_bounds :
    ∀ᶠ X : ℕ in atTop, |capital X| ≤ 10*log X ∧ price X ≤ 50*log X := by
  obtain ⟨C,_,h⟩ := mass_asymptotic
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,ht.eventually_ge_atTop C] with X H hx
  have hx' : 0 < log X := by linarith [H.log]
  have hm : (∑ q ∈ mask 75 X, mu q) ≤ 2*log X := by
    have he := (abs_le.mp (h (by exact_mod_cast H.pos : 1 ≤ (X:ℝ)))).2
    rw [Skew.Band.mass,Nat.floor_natCast] at he
    refine (sum_le_sum_of_subset_of_nonneg (small_mask H) (fun q _ _ => mu_nonneg q)).trans ?_
    change C ≤ log X at hx
    linarith
  have hf (q : ℕ) (e : q ∈ mask 75 X) := profile_abs le_rfl hx' e
  constructor
  · unfold capital worth
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ q ∈ mask 75 X, mu q * 5 := sum_le_sum fun q e => by
        rw [abs_mul,abs_of_nonneg (mu_nonneg q)]
        exact mul_le_mul_of_nonneg_left (hf q e) (mu_nonneg _)
      _ ≤ _ := by rw [←sum_mul];linarith
  · unfold price gram
    calc
      _ ≤ ∑ q ∈ mask 75 X, mu q * 5^2 := sum_le_sum fun q e => by
        rw [←sq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hf q e) 2) (mu_nonneg q)
      _ ≤ _ := by rw [←sum_mul];linarith


end
end Linnik2.Cubes.Full.Half

end

/- SiftResidual -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

def residual (X : ℕ) := P X - V X

private lemma tiny_change {u v t : ℝ} (h : |u-v| ≤ 1) (hv : v ≤ 50*t) (ht : 200000 ≤ t) :
    u ≤ v+1 ∧ u ≤ 51*t := by
  constructor <;> linarith only [(abs_le.mp h).2,hv,ht]

lemma estimate_V :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    (𝔼 x : ZMod X, V X x^2) ≤ price X + 1 ∧ (𝔼 x : ZMod X, V X x^2) ≤ 51 * log X := by
  filter_upwards [large,cap_bounds,eval_pulse 5 (by norm_num) zero_lt_one] with X H h hu
  intro _
  have hp : 0 < log X := by linarith [H.log]
  apply tiny_change _ h.2 H.log
  unfold price V carrier
  exact hu (f:=profile 75 X) (mask_small H) (fun _ hq => profile_abs (j:=75) le_rfl hp hq)

lemma residual_sq [NeZero X] (H : Large X) :
    (𝔼 x : ZMod X, residual X x ^ 2) ≤
      (log X - 2*capital X)*(𝔼 x : ZMod X, P X x) + 𝔼 x : ZMod X, V X x ^ 2 := by
  rw [mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [residual,Pi.sub_apply]
  linarith only [P_square x,V_on_prime H x]

lemma gain_at :
    ∀ᶠ X : ℕ in atTop, 0.46432 * log X ≤ 2*capital X - price X := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,ht.eventually Skew.Band.lower_concrete] with X H h
  change 0.46432 ≤ Skew.Band.totalGain (log X) at h
  rw [←profile_gain H.pos] at h
  exact (le_div_iff₀ (by linarith [H.log] : 0 < log X)).mp h

theorem residual_bound :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], (𝔼 x : ZMod X, residual X x^2) ≤ 0.53571 * log X := by
  filter_upwards [large,gain_at,estimate_V,cap_bounds,
    PNT (by norm_num : (0:ℝ)<0.000001)] with X H hg hV hC hp
  intro _
  have ht : |log X - 2*capital X| ≤ 21*log X := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hC.1,H.log]
  have he := mul_le_mul ht hp (abs_nonneg _) (by linarith [H.log])
  rw [←abs_mul] at he
  refine (residual_sq H).trans ?_
  linarith only [(abs_le.mp he).2,hg,H.log,hV.1]


end
end Linnik2.Cubes.Full.Half

end

/- SiftBudget -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

def rootCost (B X : ℕ) (x : ZMod X) := L B X x ^ 2 / base B X

def charge (B X : ℕ) (x : ZMod X) := L B X x * V X x / base B X

lemma base_lower (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, 0.12498 * log X ≤ base B X := by
  obtain ⟨C,_,h⟩ := den_cost hb
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,ht.eventually_ge_atTop (100000*C)] with X H hX
  have he := (abs_le.mp (h H)).1
  rw [show size a = 0.12499 by norm_num [size,a] ] at he
  change 100000*C ≤ log X at hX
  unfold base
  linarith only [he,hX]

lemma budget [NeZero X] (hb : 0 < base B X)
    (hP : ∀ x : ZMod X, L B X x * P X x = base B X * P X x)
    (hg : (𝔼 x : ZMod X, residual X x^2) ≤ 4.287 * base B X)
    (f : ZMod X → ℝ) :
    (𝔼 x : ZMod X, (P X x - charge B X x)*f x)^2 ≤
      4.287 * (𝔼 x : ZMod X, rootCost B X x * f x ^ 2) := by
  have he (x : ZMod X) : (P X x - charge B X x)*f x =
      residual X x * (L B X x * f x / base B X) := by
    rw [charge,residual,Pi.sub_apply]
    field_simp
    linear_combination -f x * hP x
  simp only [he]
  refine (expect_mul_sq_le_sq_mul_sq univ (residual X) (fun x => L B X x * f x / base B X)).trans
    ((mul_le_mul_of_nonneg_right hg (expect_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_)
  rw [mul_expect,mul_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [rootCost]
  field_simp

theorem projected (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ f : ZMod X → ℝ,
    (𝔼 x : ZMod X, (P X x - charge B X x)*f x)^2 ≤
      4.287 * (𝔼 x : ZMod X, rootCost B X x * f x ^ 2) := by
  filter_upwards [large,residual_bound,L_on_prime hb,base_lower hb] with X H h hP h₀
  intro _
  have hp : 0 < base B X := by linarith [H.log]
  exact budget hp hP (h.trans (by linarith only [h₀,H.log]))


end
end Linnik2.Cubes.Full.Half

end

/- SiftApprox -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}

def rateX (B X : ℕ) := log X / base B X

lemma rate_bound {T D : ℝ} (ht : 0 < T) (hd : 0.12498*T ≤ D) : 0 ≤ T/D ∧ T/D ≤ 9 :=
  ⟨div_nonneg ht.le (by linarith),(div_le_iff₀ (by linarith)).mpr (by linarith)⟩

lemma approx_price [NeZero X] (H : Large X) (h₀ : 0.12498*log X ≤ base B X)
    (hu : (𝔼 x : ZMod X, high u B X x.val ^ 2) ≤ (ε*0.12498)^2/51 * log X)
    (hv : (𝔼 x : ZMod X, V X x ^ 2) ≤ 51*log X) (he : 0 < ε) :
    (𝔼 x : ZMod X, |charge B X x - rateX B X * blend 75 X u x.val|) ≤ ε := by
  have ht : 0 < log X := by linarith [H.log]
  have hd : 0 < base B X := by linarith
  have hh (x : ZMod X) :
      |charge B X x - rateX B X * blend 75 X u x.val| =
        |high u B X x.val| * |V X x| / base B X := by
    rw [←abs_mul,← abs_of_pos hd,←abs_div]
    congr 1
    simp only [charge,rateX,Skew.Band.Mean.blend,Skew.Band.Mean.normalize,tagged,high,V,L,Int.natAbs_natCast]
    field_simp
  simp only [hh,←expect_div]
  rw [div_le_iff₀ hd]
  apply le_of_sq_le_sq _ (by positivity)
  refine (expect_mul_sq_le_sq_mul_sq univ _ _).trans ?_
  simp only [sq_abs]
  refine (mul_le_mul hu hv (expect_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  calc
    _ = (ε*(0.12498*log X))^2 := by ring
    _ ≤ _ := by gcongr

theorem approx_charge (he : 0 < ε) :
    ∃ u : ℝ → ℝ, Shape u ∧ ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      0 ≤ rateX B X ∧ rateX B X ≤ 9 ∧
      (𝔼 x : ZMod X, |charge B X x - rateX B X * blend 75 X u x.val|) ≤ ε := by
  obtain ⟨u,hu,h⟩ := approximation (show 0 < (ε*0.12498)^2/51 by positivity)
  refine ⟨u,hu,?_⟩
  intro B hb
  filter_upwards [large,base_lower hb,h B hb,estimate_V] with X H h₀ ha hv
  intro _
  have hx := rate_bound (by linarith [H.log] : 0 < log X) h₀
  exact ⟨hx.1,hx.2,approx_price H h₀ ha hv.2 he⟩


end
end Linnik2.Cubes.Full.Half

end

/- SiftJump -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
open Linnik2.Skew.Band (mu mu_nonneg mass_asymptotic smoothLength size a)
open GBLin.ShiftDisp Linnik2.Skew
variable {u : ℝ → ℝ} {t : ℝ} {X q : ℕ}
variable {ε : ℝ} {l : ℕ}
variable {d K T : ℕ} {c : ℤ}

lemma mean_error [NeZero X] {f g h : ZMod X → ℝ} (hR : 0 ≤ R)
    (hh : ∀ x, |h x| ≤ R) (hfg : (𝔼 x, |f x - g x|) ≤ ε) :
    |𝔼 x, f x * h x| ≤ ε*R + |𝔼 x, g x * h x| := by
  have ha : |(𝔼 x, f x * h x) - (𝔼 x, g x * h x)| ≤ ε*R := by
    rw [←expect_sub_distrib]
    refine (abs_expect_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hfg hR))
    rw [expect_mul]
    exact expect_le_expect fun x _ => by
      rw [←sub_mul,abs_mul]; exact mul_le_mul_of_nonneg_left (hh _) (abs_nonneg _)
  exact (abs_sub_abs_le_abs_sub _ _).trans ha |> sub_le_iff_le_add.mp

lemma jump_bound [NeZero (span d X)] {g : ZMod X → ℝ} (c : ℤ)
    (hg : ∀ x, |g x| ≤ R) (x : ZMod X) : |jumpMean (jump d c X) g x| ≤ R :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty (fun _ _ => hg _))

theorem jump_test (hd : 0 < d) (hc : c ≠ 0) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, charge B X x * jumpMean (jump d c X) g x| ≤ ε*R := by
  have hh : 0 < ε/10 := by positivity
  obtain ⟨u,hu,h⟩ := approx_charge hh
  obtain ⟨K,hk⟩ := blend_test hu hd hc hh
  refine ⟨K,?_⟩
  intro B hb
  filter_upwards [h B hb,hk,(span_grows hd).eventually_ge_atTop 1] with X hX h₀ h₁
  intro _ T g R ht hK h₂ hR hg
  let : NeZero (span d X) := ⟨by omega⟩
  refine (mean_error hR (jump_bound (d:=d) c hg) hX.2.2).trans ?_
  simp only [mul_assoc (rateX B X),←mul_expect,abs_mul,abs_of_nonneg hX.1]
  exact (add_le_add le_rfl (mul_le_mul hX.2.1 (h₀ ht hK h₂ hR hg) (abs_nonneg _)
    (by norm_num))).trans_eq (by ring)


end
end Linnik2.Cubes.Full.Half

end

/- SiftConsecutive -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

lemma as_jump (h X : ℕ) (f : ZMod X → ℝ) :
    blockMean (span 1 X) 20 h f = jumpMean (jump 1 (-(h:ℤ)*2) X) f := by
  funext x
  rw [blockMean,dyads,jumpMean]
  refine expect_congr rfl fun v _ => ?_
  congr 1
  have hh : (∑ i, h*2^((v i).val+1)) = h*(bits 2 v * 2) := by
    simp only [bits,pow_succ,←mul_sum,←sum_mul]
  rw [hh,jump,march,pow_one,zero_add]
  push_cast
  ring

lemma center_block [NeZero X] (M k h : ℕ) (hc : Centered T f) :
    Centered T (blockMean M k h f) := by
  intro x
  simp only [avgClass,blockMean,dyads]
  rw [expect_comm]
  refine expect_eq_zero fun i _ => ?_
  simp only [add_right_comm x ((T:ZMod X)*_)]
  exact hc _

lemma block_twenty (hm : 20 ≤ m) (h X : ℕ) (f : ZMod X → ℝ) :
    blockMean (span 1 X) m h f =
    jumpMean (jump 1 (-(h:ℤ)*2) X) (blockMean (span 1 X) (m-20) h f) := by
  rw [←as_jump,←block_add,Nat.add_sub_of_le hm]

theorem consecutive (hm : 20 ≤ m) (hh : 0 < h) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, charge B X x * blockMean (span 1 X) m h g x| ≤ ε*R := by
  have h₀ : -(h:ℤ)*2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by decide)
  obtain ⟨K,hK⟩ := jump_test (d:=1) zero_lt_one h₀ he
  refine ⟨K,?_⟩
  intro B hB
  filter_upwards [hK B hB,(span_grows zero_lt_one).eventually_ge_atTop 1] with X hX h₁
  intro _ T g R ht hc h₂ hR hg
  let : NeZero (span 1 X) := ⟨by omega⟩
  rw [block_twenty hm]
  exact hX ht hc (center_block _ _ _ h₂) hR (block_bound _ _ hg)


end
end Linnik2.Cubes.Full.Half

end

/- SiftRound -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

def test (X k h : ℕ) (f : ZMod X → ℝ) := blockMean (span 1 X) k h f

lemma close_block (k : ℕ) (hb : 0 < B) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 0 < span B X ∧ 0 < span 1 X ∧
      ∀ (h : ℕ) (f : ZMod X → ℝ), (∀ x, |f x| ≤ 1) → ∀ x,
      |test X k h f x - blockMean (span B X*B) k h f x| ≤ ε := by
  let δ := ε/((k:ℝ)+1)
  have hd : 0 < δ := by unfold δ;positivity
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (span_grows zero_lt_one)
  filter_upwards [(span_grows hb).eventually_ge_atTop 1,
    (span_grows zero_lt_one).eventually_ge_atTop 1,ht.eventually_ge_atTop (2*B/δ)]
    with X ha hm hc
  refine ⟨ha,hm,?_⟩
  intro h f hf x
  let : NeZero (span B X*B) := ⟨(Nat.mul_pos ha hb).ne'⟩
  let : NeZero (span 1 X) := ⟨by omega⟩
  obtain ⟨hu,hl⟩ := span_compare hb X
  have hv : 2 * (↑(span 1 X-span B X*B:ℕ):ℝ)*1 ≤ δ*(span 1 X:ℝ) := by
    have e : 2*(B:ℝ) ≤ (span 1 X:ℝ)*δ := (div_le_iff₀ hd).mp hc
    rw [mul_one,mul_comm δ]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) zero_le_two).trans e
  refine (block_delta h k hf hu hv x).trans ?_
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)

lemma test_bound [NeZero (span 1 X)] (k h : ℕ) (hf : ∀ x, |f x| ≤ R) (x : ZMod X) :
    |test X k h f x| ≤ R := block_bound _ _ hf _


end
end Linnik2.Cubes.Full.Half

end

/- SiftWeight -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

def fluct (B N : ℕ) (x : ZMod (wheel B*N)) :=
  rootCost B (wheel B*N) x - omegaW B x

lemma pos_cost (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      (∀ x, 0 ≤ rootCost B X x) ∧ (𝔼 x, rootCost B X x) ≤ 2 := by
  filter_upwards [large,base_lower hb,eval_pulse 1 zero_le_one zero_lt_one,fits_limit hb]
    with X H h hX hM
  intro _
  have hp : 0 < base B X := by linarith [H.log]
  have hh := hX (f:=fun _ => (1:ℝ)) hM (by simp)
  rw [raw_power,den_eq hb] at hh
  change |(𝔼 x : ZMod X, L B X x ^ 2) - base B X| ≤ 1 at hh
  refine ⟨fun x => div_nonneg (sq_nonneg _) hp.le,?_⟩
  simp only [rootCost,←expect_div]
  rw [div_le_iff₀ hp]
  linarith only [(abs_le.mp hh).2,h,H.log]

lemma wheel_mean [NeZero (wheel B)] (hb : 0 < B) :
    (𝔼 x : ZMod (wheel B*N), omegaW B x) = 1 := by
  rw [classes_avg]
  simp only [omegaW,lift_embed _ (Fin.isLt _),expect_const univ_nonempty,mean_scale hb]

lemma weight_bound [NeZero (wheel B)] (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], (𝔼 x, |fluct B N x|) ≤ 3 := by
  filter_upwards [(dilation (wheel_pos hb)).eventually (pos_cost hb)] with N hh
  intro _
  have h0 : ∀ x : ZMod (wheel B*N), 0 ≤ omegaW B x := fun _ => scale_nn _ _
  calc
    _ ≤ 𝔼 x, (rootCost B (wheel B*N) x + omegaW B x) := expect_le_expect fun x _ => by
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hh.1 _),abs_of_nonneg (h0 _)])
    _ ≤ _ := by rw [expect_add_distrib,wheel_mean hb];linarith only [hh.2]


end
end Linnik2.Cubes.Full.Half

end

/- SiftDuo -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

theorem duo_limit (hk : 16384 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ h j : ℕ,
    0 < h → h ≤ n → 0 < j → j ≤ n → ∀ f g : Dom n N → ℝ,
    (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    |𝔼 x, fluct n.factorial N x * (blockMean (depth n N) k h f x *
      blockMean (depth n N) k j g x)| ≤ ε := by
  filter_upwards [two_tests hk he zero_lt_one] with n hn
  filter_upwards [hn] with N hN
  intro _ h j hh ha hj hb f g hf hg
  let a := fun i : Bool => if i then (fun _ : Fin k => j) else (fun _ : Fin k => h)
  let z := fun i : Bool => if i then g else f
  have h₁ : ∀ i k, 0 < a i k := by intro i t;unfold a;split;exact hj;exact hh
  have h₂ : ∀ i k, a i k ≤ n := by intro i t;unfold a;split;exact hb;exact ha
  have h₃ : ∀ i x, |z i x| ≤ 1 := by intro i x;unfold z;split;exact hg x;exact hf x
  have H := hN a h₁ h₂ z h₃ (fun _ => 1) (fun _ _ => by norm_num)
  simp only [one_pow,one_mul,normalized (Nat.factorial_pos n)] at H
  unfold fluct rootCost L base blockMean
  simpa only [a,z,Fintype.prod_bool,↓reduceIte,Bool.false_eq_true,mul_comm,
    cutoffX] using H

lemma pair_close {x y z w : ℝ} (h : |x-z| ≤ ε) (h' : |y-w| ≤ ε) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |x*y-z*w| ≤ 2*ε := by
  rw [show x*y-z*w=(x-z)*y+z*(y-w) by ring,two_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy).trans h)
    ((mul_le_of_le_one_left (abs_nonneg _) hz).trans h')


end
end Linnik2.Cubes.Full.Half

end

/- SiftPair -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

lemma changed_pair [NeZero X] {u : ZMod X → ℝ} (he : 0 < ε)
    (hf : ∀ x, |f x - g x| ≤ 2*ε) (hu : (𝔼 x, |u x|) ≤ 3)
    (hh : |𝔼 x, u x*g x| ≤ ε) : |𝔼 x, u x*f x| ≤ 7*ε := by
  have hc : |(𝔼 x, u x*f x) - (𝔼 x, u x*g x)| ≤ 3*(2*ε) := by
    rw [←expect_sub_distrib]
    refine (abs_expect_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity)))
    rw [expect_mul]
    exact expect_le_expect fun x _ => by
      rw [←mul_sub,abs_mul];exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hc)).trans
    (by linarith only [hh])

theorem pair_limit (hk : 16384 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ h j : ℕ,
    0 < h → h ≤ n → 0 < j → j ≤ n → ∀ f g : Dom n N → ℝ,
    (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    |𝔼 x, fluct n.factorial N x * (test (wheel n.factorial*N) k h f x *
      test (wheel n.factorial*N) k j g x)| ≤ ε := by
  have ha : 0 < ε/7 := by positivity
  filter_upwards [duo_limit hk ha] with n hn
  have hb := Nat.factorial_pos n
  filter_upwards [hn,weight_bound hb,(dilation (wheel_pos hb)).eventually
    (close_block k hb ha)] with N hN hw hX
  intro _ h j a b c d f g hf hg
  have hh : 0 < depth n N := Nat.mul_pos hX.1 hb
  let : NeZero (depth n N) := ⟨hh.ne'⟩
  let : NeZero (span 1 (wheel n.factorial*N)) := ⟨hX.2.1.ne'⟩
  refine (changed_pair ha ?_ hw (hN h j a b c d f g hf hg)).trans_eq (by ring)
  exact fun x => pair_close (hX.2.2 _ _ hf x) (hX.2.2 _ _ hg x) (test_bound _ _ hg _)
    (block_bound (M:=depth n N) _ _ hf _)


end
end Linnik2.Cubes.Full.Half

end

/- SiftSum -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

lemma mixed_eval [NeZero X] {q : ZMod X → ℝ} {f : J → ZMod X → ℝ}
    (h : ∀ i, |𝔼 x, q x * f i x| ≤ ε) :
    |𝔼 x, q x * (∑ i, f i x)| ≤ (Fintype.card J:ℝ) * ε := by
  simp only [mul_sum,expect_sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

lemma mixed_square [NeZero X] {q : ZMod X → ℝ} {f : J → ZMod X → ℝ}
    (h : ∀ i j, |𝔼 x, q x * (f i x * f j x)| ≤ ε) :
    |𝔼 x, q x * (∑ i, f i x)^2| ≤ (Fintype.card J:ℝ)^2 * ε := by
  simp only [sq,sum_mul_sum]
  simp only [mul_sum,expect_sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : J, (Fintype.card J:ℝ)*ε := sum_le_sum fun i _ => by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => h i j)).trans_eq ?_)
      rw [sum_const,card_univ,nsmul_eq_mul]
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

lemma combine_price [NeZero X] {q p v r w : ZMod X → ℝ} {E D : ℝ}
    (hp : 0 < E) (h : (𝔼 x, (p x - v x) * q x)^2 ≤ E * (𝔼 x, r x*q x^2))
    (h₁ : |𝔼 x, v x * q x| ≤ D) (h₂ : |𝔼 x, (r x-w x)*q x^2| ≤ ε) :
    2 * (𝔼 x, p x * q x) ≤ E + (𝔼 x, w x * q x ^ 2) + (2*D + ε) := by
  have hr := (abs_le.mp h₂).2
  simp only [sub_mul,expect_sub_distrib] at h hr
  have hs := sq_nonneg ((𝔼 x, p x*q x)-(𝔼 x, v x*q x)-E)
  have ht : 2*((𝔼 x, p x*q x)-(𝔼 x, v x*q x)) ≤ E + 𝔼 x, r x*q x^2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h,hs]
  linarith only [ht,hr,(abs_le.mp h₁).2]


end
end Linnik2.Cubes.Full.Half

end

/- SiftTrain -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

def train (k : ℕ) (a : J → ℕ) (u : J → ZMod X → ℝ) (x : ZMod X) :=
  ∑ j, test X k (a j) (u j) x

lemma line_sum (t : J → ℕ) (i : J) : t i ≤ ∑ j, t j :=
  single_le_sum (s:=univ) (fun j _ => Nat.zero_le (t j)) (mem_univ i)

theorem priced_linear (hk : 20 ≤ k) (ha : ∀ i, 0 < a i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ},
      T ∣ X → covers K T →
      ∀ u : J → ZMod X → ℝ, (∀ i, Centered T (u i)) → (∀ i x, |u i x| ≤ 1) →
      |𝔼 x : ZMod X, charge B X x * train k a u x| ≤ (Fintype.card J:ℝ)*ε := by
  choose t h using fun i => consecutive hk (ha i) he
  refine ⟨∑ i, t i,?_⟩
  intro B hb
  filter_upwards [eventually_all.mpr (fun i => h i B hb)] with X hX
  intro _ T ht hT u hu h₁
  refine mixed_eval (f:=fun i => test X k (a i) (u i)) ?_
  intro i
  have h₂ : covers (t i) T := fun q hq => hT q (Icc_subset_Icc le_rfl (line_sum t i) hq)
  exact (hX i ht h₂ (hu i) zero_le_one (h₁ i)).trans_eq (mul_one ε)

theorem priced_square (hk : 16384 < k) (ha : ∀ i, 0 < a i) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    |𝔼 x, fluct n.factorial N x * train k a u x ^ 2| ≤ (Fintype.card J:ℝ)^2 * ε := by
  filter_upwards [pair_limit hk he,eventually_ge_atTop (∑ i, a i)] with n hn hh
  filter_upwards [hn] with N hN
  intro _ u hu
  exact mixed_square (f:=fun i => test _ k (a i) (u i)) fun i j =>
    hN _ _ (ha i) ((line_sum a i).trans hh) (ha j) ((line_sum a j).trans hh)
      _ _ (hu i) (hu j)


end
end Linnik2.Cubes.Full.Half

end

/- SiftDual -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

theorem centered_price (hk : 16384 < k) (ha : ∀ i, 0 < a i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] {T : ℕ},
      T ∣ wheel n.factorial*N → covers K T →
      ∀ u : J → Dom n N → ℝ, (∀ i, Centered T (u i)) → (∀ i x, |u i x| ≤ 1) →
      2 * (𝔼 x, P (wheel n.factorial*N) x * train k a u x) ≤
        4.287 + (𝔼 x, omegaW n.factorial x * train k a u x^2) + ε := by
  let L := (Fintype.card J:ℝ)
  let δ := ε/(2*L+L^2+1)
  have hL : 0 ≤ L := by unfold L; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK⟩ := priced_linear (k:=k) (by omega) ha hδ
  refine ⟨K,?_⟩
  filter_upwards [priced_square hk ha hδ] with n hn
  have hb := Nat.factorial_pos n
  have ht := dilation (wheel_pos hb)
  filter_upwards [hn,ht.eventually (hK _ hb),ht.eventually (projected hb)] with N hN h₁ h₂
  intro _ T hT ht' u hu hv
  have ha' : |𝔼 x, charge n.factorial _ x * train k a u x| ≤ L*δ := h₁ hT ht' u hu hv
  refine (combine_price (by norm_num : (0:ℝ)<4.287) (h₂ _) ha' (hN u hv)).trans ?_
  refine add_le_add le_rfl ?_
  change 2*(L*δ)+L^2*δ ≤ ε
  have h : (2*L+L^2+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [h,hδ]


end
end Linnik2.Cubes.Full.Half

end

/- SiftReduce -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

def Invariant (T : ℕ) (f : ZMod X → ℝ) :=
  ∀ x y : ZMod X, f (x+(T:ZMod X)*y) = f x

lemma inv_at [NeZero X] (hf : Invariant T f) (x : ZMod X) : f x = f ((x.val % T:ℕ):ZMod X) := by
  have h : ((x.val % T:ℕ):ZMod X)+(T:ZMod X)*(↑(x.val/T:ℕ)) = x := by
    rw [←Nat.cast_mul,←Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]
  exact (congrArg f h).symm.trans (hf _ _)

variable [NeZero X]
def delta (T : ℕ) (f : ZMod X → ℝ) (x : ZMod X) := f x - avgClass T f x

lemma average_inv (T : ℕ) (f : ZMod X → ℝ) : Invariant T (avgClass T f) := by
  intro x z
  exact Fintype.expect_equiv (Equiv.addLeft z) _ _ fun y => by simp [mul_add,add_assoc]

lemma invariant_eq (hf : Invariant T f) : avgClass T f = f := by
  funext x
  simp only [avgClass,hf x,expect_const univ_nonempty]

lemma delta_center (T : ℕ) (f : ZMod X → ℝ) : Centered T (delta T f) := by
  intro x
  rw [avgClass]
  simp only [delta,expect_sub_distrib,average_inv T f x,expect_const univ_nonempty]
  exact sub_self _

lemma class_le (T : ℕ) (hf : ∀ x, |f x| ≤ R) (x : ZMod X) : |avgClass T f x| ≤ R :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => hf _)

lemma delta_le (T : ℕ) (hf : ∀ x, |f x| ≤ 1) (x : ZMod X) : |delta T f x| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (hf x) (class_le T hf x)).trans_eq (by norm_num))


end
end Linnik2.Cubes.Full.Half

end

/- SiftModulus -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

def modulus (n : ℕ) := wheel n.factorial * n.factorial
lemma mod_pos (n : ℕ) : 0 < modulus n :=
  Nat.mul_pos (wheel_pos (Nat.factorial_pos n)) (Nat.factorial_pos n)
instance mod_ne (n : ℕ) : NeZero (modulus n) := ⟨(mod_pos n).ne'⟩

lemma modulus_all {K : ℕ} (hn : K ≤ n) : covers K (modulus n) := by
  intro q hq
  obtain ⟨a,b⟩ := mem_Icc.mp hq
  exact dvd_mul_of_dvd_right (Nat.dvd_factorial a (b.trans hn)) _

lemma factors_mod (n : ℕ) : (modulus n).primeFactors = (wheel n.factorial).primeFactors := by
  have hw := wheel_pos (Nat.factorial_pos n)
  rw [modulus,Nat.primeFactors_mul hw.ne' (Nat.factorial_pos _).ne',union_eq_left]
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  have hl := hp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hq)
  refine Nat.mem_primeFactors.mpr ⟨hp,?_,hw.ne'⟩
  by_contra he
  have hv : q ∈ (band n.factorial n).support := mem_filter.mpr
    ⟨in_primes.mpr ⟨hp,Nat.cast_le.mpr hl⟩,he⟩
  exact hl.not_gt (beyond_wheel _ (band_out _ _) q hv)

lemma copp (r T : ℕ) : T.Coprime (r % T) ↔ T.Coprime r := by
  conv_rhs => rw [←Nat.mod_add_div r T]
  simp

def ordinary (T r : ℕ) := if T.Coprime r then (T:ℝ)/T.totient else 0

lemma ordinary_eq (hT : 0 < T) (r : ℕ) :
    ordinary T r = Skew.UnitHeight.pulse (hub T) (fun _ => 1) r := by
  rw [ordinary]
  split
  · next hc =>
    rw [hub_unit _ _ hc,div_eq_iff (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hT).ne'),mul_comm]
    exact (totient_euler T).symm
  · next h => exact (hub_zero _ _ hT h).symm

omit [NeZero N] in
lemma omega_eq (x : Dom n N) : omegaW n.factorial x = ordinary (modulus n) x.val := by
  rw [omegaW,lift,scale]
  simp only [copp]
  change scale n.factorial x.val = _
  rw [ordinary_eq (mod_pos n),←hub_value (Nat.factorial_pos n),hub,hub,factors_mod]


end
end Linnik2.Cubes.Full.Half

end

/- SiftOrthogonal -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

variable [NeZero X]

omit [NeZero X] in
lemma inv_times (hf : Invariant T f) (hg : Invariant T g) : Invariant T (f*g) :=
  fun x y => by simp only [Pi.mul_apply,hf x y,hg x y]

lemma center_cancel (hf : Invariant T f) (hg : Centered T g) :
    (𝔼 x, f x * g x) = 0 := by
  have h (y : ZMod X) : (𝔼 x, f x * g (x+(T:ZMod X)*y)) = 𝔼 x, f x * g x :=
    Fintype.expect_equiv (Equiv.addRight ((T:ZMod X)*y)) _ _ fun x => by
      simp only [Equiv.coe_addRight,hf x y]
  have hh := congrArg (fun u : ZMod X → ℝ => 𝔼 x, u x) (funext h)
  rw [expect_const univ_nonempty,expect_comm] at hh
  rw [←hh]
  apply expect_eq_zero
  intro x _
  rw [←mul_expect,show (𝔼 y : ZMod X, g (x+(T:ZMod X)*y)) = 0 from hg _,mul_zero]

lemma center_energy {w : ZMod X → ℝ} (hw : Invariant T w) (hp : ∀ x, 0 ≤ w x)
    (f : ZMod X → ℝ) :
    (𝔼 x, w x * delta T f x ^ 2) ≤ 𝔼 x, w x * f x ^ 2 := by
  have hz := center_cancel (inv_times hw (average_inv T f)) (delta_center T f)
  rw [←add_zero (𝔼 x, w x * delta T f x ^ 2),←mul_zero (2:ℝ),←hz,
    mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [Pi.mul_apply,delta]
  linarith only [mul_nonneg (hp x) (sq_nonneg (avgClass T f x))]

lemma centered_train (a : J → ℕ) (k T : ℕ) (u : J → ZMod X → ℝ) :
    train k a (fun i => delta T (u i)) = delta T (train k a u) := by
  funext x
  simp only [train,delta,avgClass,expect_sum_comm,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [test,blockMean,dyads,delta,avgClass,expect_sub_distrib]
  congr 1
  rw [expect_comm]
  refine expect_congr rfl fun y _ => expect_congr rfl fun v _ => ?_
  rw [add_right_comm]


end
end Linnik2.Cubes.Full.Half

end

/- SiftClass -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

def localMass [NeZero X] (T r : ℕ) (f : ZMod X → ℝ) :=
  𝔼 x : ZMod X, if x.val ≡ r [MOD T] then f x else 0

def wheelWeight (T X : ℕ) (x : ZMod X) := ordinary T x.val

lemma ordinary_mod (r T : ℕ) : ordinary T (r % T) = ordinary T r := by simp only [ordinary,copp]

lemma weight_inv [NeZero X] (ht : T ∣ X) : Invariant T (wheelWeight T X) := by
  intro x y
  have h : (x+(T:ZMod X)*y).val ≡ x.val [MOD T] := by
    rw [←ZMod.natCast_eq_natCast_iff]
    have he := congrArg (ZMod.castHom ht (ZMod T)) (ZMod.natCast_zmod_val (x+(T:ZMod X)*y))
    have hg := congrArg (ZMod.castHom ht (ZMod T)) (ZMod.natCast_zmod_val x)
    simp only [map_natCast,map_add,map_mul,ZMod.natCast_self,zero_mul,add_zero] at he hg
    exact he.trans hg.symm
  rw [wheelWeight,wheelWeight,←ordinary_mod _ T,show _ % T = x.val % T from h,ordinary_mod]

lemma wheel_class [NeZero T] (r : Fin T) :
    localMass T r.val (wheelWeight T (T*N)) = ordinary T r.val / T := by
  rw [localMass,classes_avg]
  have h (j : Fin T) (x : ZMod N) :
      (if (embed T j.val x).val ≡ r.val [MOD T] then wheelWeight T (T*N) (embed T j.val x)
        else 0) = if j = r then ordinary T r.val else 0 := by
    rw [wheelWeight,embed_id j.isLt]
    have hh : j.val+T*x.val ≡ r.val [MOD T] ↔ j = r := by
      rw [Nat.ModEq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt,
        Nat.mod_eq_of_lt r.isLt,Fin.ext_iff]
    simp only [hh]
    split
    · next e =>
      rw [←ordinary_mod _ T,Nat.add_mul_mod_self_left,ordinary_mod,e]
    · rfl
  simp only [h,expect_const univ_nonempty]
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  simp


end
end Linnik2.Cubes.Full.Half

end

/- SiftResidue -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

lemma away [NeZero X] [NeZero T] (ht : T ≤ limit X) (h : ¬T.Coprime r) :
    localMass T r (P X) = 0 := by
  apply expect_eq_zero
  intro x _
  split
  · next e =>
    rw [P,prime]
    split
    · next a =>
      have hc : T.Coprime x.val := (a.1.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (NeZero.pos T) (ht.trans_lt a.2))).symm
      exact False.elim (h ((copp r T).mp (by
        rw [←show x.val % T = r % T from e];exact (copp _ _).mpr hc)))
    · rfl
  · rfl

theorem ap_pnt [NeZero T] (r : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      |localMass T r (P X) - ordinary T r / T| ≤ ε := by
  rw [ordinary]
  split
  · next h =>
    rw [div_right_comm,div_self (Nat.cast_ne_zero.mpr (NeZero.ne T)),one_div]
    exact PNT_class h.symm he
  · next h =>
    filter_upwards [large,smooth_grows.eventually_ge_atTop T] with X H hx
    intro _
    rw [away (hx.trans (limit_levels H).1) h,zero_div,sub_zero,abs_zero]
    exact he.le

theorem residue_law [NeZero T] (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], T ∣ X → ∀ i : Fin T,
      |localMass T i.val (P X) - localMass T i.val (wheelWeight T X)| ≤ ε := by
  filter_upwards [eventually_all.mpr (fun i : Fin T => ap_pnt (T:=T) i.val he)] with X h
  intro e ht i
  obtain ⟨N,rfl⟩ := ht
  let : NeZero N := ⟨fun he => e.out (by rw [he,mul_zero])⟩
  rw [wheel_class i]
  exact h i


end
end Linnik2.Cubes.Full.Half

end

/- SiftInvariant -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

theorem by_class [NeZero X] [NeZero T] (p : ZMod X → ℝ) (hf : Invariant T f) :
    (𝔼 x, p x * f x) = ∑ i : Fin T, localMass T i.val p * f i.val := by
  simp only [localMass,expect_mul]
  rw [←expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  let i : Fin T := ⟨x.val % T,Nat.mod_lt _ (NeZero.pos T)⟩
  have h (j : Fin T) : x.val ≡ j.val [MOD T] ↔ j=i := by
    rw [Nat.ModEq,Nat.mod_eq_of_lt j.isLt,eq_comm,Fin.ext_iff]
  simp only [h,ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
  exact congrArg (p x * ·) (inv_at hf _)

lemma compare_inv [NeZero X] [NeZero T] {p q : ZMod X → ℝ} (hf : Invariant T f)
    (h₁ : ∀ x, |f x| ≤ R)
    (h : ∀ i : Fin T, |localMass T i.val p - localMass T i.val q| ≤ ε) :
    |𝔼 x, (p x-q x)*f x| ≤ T * (ε * R) := by
  simp only [sub_mul,expect_sub_distrib]
  rw [by_class p hf,by_class q hf,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin T, ε * R := sum_le_sum fun i _ => by
      rw [←sub_mul,abs_mul]
      exact mul_le_mul (h i) (h₁ _) (abs_nonneg _) ((abs_nonneg _).trans (h i))
    _ = _ := by simp

theorem uniform_inv [NeZero T] (C : ℝ) (hC : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], T ∣ X →
      ∀ f : ZMod X → ℝ, Invariant T f → (∀ x, |f x| ≤ C) →
        |𝔼 x, (P X x-wheelWeight T X x)*f x| ≤ ε := by
  let δ := ε/(T*C+1)
  have hd : 0 < δ := by unfold δ;positivity
  filter_upwards [residue_law (T:=T) hd] with X h
  intro _ ht f hf h'
  have ha : (T*C+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  exact (compare_inv hf h' (h ht)).trans (by linarith only [ha,hd])


end
end Linnik2.Cubes.Full.Half

end

/- SiftDouble -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable [NeZero X]

def duplicate (a : J → ℕ) (z : J × Bool) := a z.1
def halfDelta (T : ℕ) (u : J → ZMod X → ℝ) (z : J × Bool) (x : ZMod X) :=
  delta T (u z.1) x / 2

omit [Fintype J] in
lemma half_ok (T : ℕ) {u : J → ZMod X → ℝ} (hu : ∀ i x, |u i x| ≤ 1) :
    (∀ z, Centered T (halfDelta T u z)) ∧ ∀ z x, |halfDelta T u z x| ≤ 1 := by
  constructor
  · intro z x
    rw [avgClass]
    simp only [halfDelta,←expect_div]
    have he := delta_center T (u z.1) x
    rw [avgClass] at he
    rw [he,zero_div]
  intro z x
  rw [halfDelta,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_one (by norm_num)).mpr (delta_le T (hu z.1) _)

lemma double_train (a : J → ℕ) (k T : ℕ) (u : J → ZMod X → ℝ) :
    train k (duplicate a) (halfDelta T u) = delta T (train k a u) := by
  rw [←centered_train]
  funext x
  rw [train,Fintype.sum_prod_type,train]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,duplicate,test,blockMean,dyads,halfDelta,←expect_div,add_halves]

omit [NeZero X] in
lemma train_bound [NeZero (span 1 X)] {u : J → ZMod X → ℝ} (a : J → ℕ) (k : ℕ)
    (hu : ∀ i x, |u i x| ≤ 1) (x : ZMod X) :
    |train k a u x| ≤ Fintype.card J := by
  rw [train]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun i _ => test_bound k (a i) (hu i) x)).trans_eq (by simp))


end
end Linnik2.Cubes.Full.Half

end

/- SiftTransfer -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

lemma release [NeZero X] {p w : ZMod X → ℝ} (hw : Invariant T w) (h₀ : ∀ x, 0 ≤ w x)
    (hf : |𝔼 x, (p x-w x)*avgClass T f x| ≤ ε)
    (hc : 2 * (𝔼 x, p x*delta T f x) ≤ 4.287 + (𝔼 x, w x*delta T f x^2) + ε) :
    2 * (𝔼 x, (p x-w x)*f x) ≤ 4.287 + (𝔼 x, w x*f x^2) + 3*ε := by
  have hh : (𝔼 x, (p x-w x)*f x) =
      (𝔼 x, (p x-w x)*avgClass T f x) +
      (𝔼 x, p x * delta T f x) - (𝔼 x, w x * delta T f x) := by
    rw [←expect_add_distrib,←expect_sub_distrib]
    exact expect_congr rfl fun x _ => by rw [delta];ring
  rw [hh,center_cancel hw (delta_center _ _)]
  linarith only [(abs_le.mp hf).2,hc,center_energy hw h₀ f]

theorem uncentered (hk : 16384 < k) (ha : ∀ i, 0 < a i) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    2 * (𝔼 x, (P (wheel n.factorial*N) x - omegaW n.factorial x) * train k a u x) ≤
      4.287 + (𝔼 x, omegaW n.factorial x * train k a u x^2) + ε := by
  have h : 0 < ε/3 := by positivity
  obtain ⟨K,hK⟩ := centered_price (a:=duplicate a) hk (fun i => ha i.1) h
  filter_upwards [hK,eventually_ge_atTop K] with n hn hK'
  have hm := dilation (wheel_pos (Nat.factorial_pos n))
  have hp := uniform_inv (T:=modulus n) (Fintype.card J) (by positivity) h
  filter_upwards [hn,hm.eventually hp,
    hm.eventually ((span_grows zero_lt_one).eventually_ge_atTop 1)] with N hN hw h₁
  intro _ hd u hu
  have ht : modulus n ∣ wheel n.factorial*N := Nat.mul_dvd_mul_left _ hd
  let : NeZero (span 1 (wheel n.factorial*N)) := ⟨by omega⟩
  have hω : omegaW n.factorial (N:=N) = wheelWeight (modulus n) (wheel n.factorial*N) :=
    funext omega_eq
  have h₂ := half_ok (modulus n) hu
  have hc := hN ht (modulus_all hK') _ h₂.1 h₂.2
  rw [double_train] at hc
  have hf := hw ht _ (average_inv _ (train k a u)) (class_le _ (train_bound a k hu))
  have hg := weight_inv ht
  rw [←hω] at hf hg
  refine (release hg (fun _ => scale_nn _ _) hf hc).trans_eq ?_
  ring


end
end Linnik2.Cubes.Full.Half

end

/- GramPaint -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

variable {w M : ℕ} {l s : (ZMod w)ˣ}
open Ram

def paint (l : (ZMod w)ˣ) (i : ℤ) : ℝ := if (i:ZMod w) = ↑l then 1 else 0

lemma paint_cycle (l : (ZMod w)ˣ) : Cycle w (paint l) := by
  intro x y e
  rw [paint,paint,e]

lemma unit_reduce (hd : w ∣ M) {t : ℤ} (ht : IsUnit (t : ZMod M)) :
    IsUnit (t : ZMod w) := by
  simpa only [map_intCast] using ht.map (ZMod.castHom hd (ZMod w))

lemma unit_chi (ha : Good A) (hd : Ram.mass A ∣ M) {t : ℤ} (ht : IsUnit (t:ZMod M))
    (x : ℤ) : chi A (t*x) = chi A x := by
  apply prod_congr rfl
  intro p hp
  have h := unit_reduce ((dvd_prod_of_mem id hp : p ∣ Ram.mass A).trans hd) ht
  rw [c_val (ha p hp),c_val (ha p hp),Int.cast_mul]
  simp only [h.mul_right_eq_zero]

lemma paint_twist [NeZero M] (hd : w ∣ M) (l s : (ZMod w)ˣ) :
    ∃ t : ℤ, IsUnit (t : ZMod M) ∧ ∀ x, paint l (t*x) = paint s x := by
  obtain ⟨a,ha⟩ := ZMod.unitsMap_surjective hd (l*s⁻¹)
  have he : ((a.val.val:ℕ):ZMod w) * s.val = l.val := by
    have hh : ((a.val.val:ℕ):ZMod w) = (ZMod.unitsMap hd a).val := by
      rw [←map_natCast (ZMod.castHom hd (ZMod w)),ZMod.natCast_zmod_val]
      rfl
    rw [hh,ha,←Units.val_mul,inv_mul_cancel_right]
  refine ⟨↑a.val.val,by rw [Int.cast_natCast,ZMod.natCast_zmod_val];exact a.isUnit,?_⟩
  intro x
  have hu : IsUnit ((a.val.val:ℕ):ZMod w) := (ZMod.isUnit_iff_coprime _ _).mpr
    ((ZMod.val_coe_unit_coprime a).of_dvd_right hd)
  rw [paint,paint,Int.cast_mul,Int.cast_natCast,←he]
  simp only [hu.mul_right_inj]


end
end Linnik2.Skew.Band.Mean

end

/- GramHue -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

variable {w M : ℕ} {l s : (ZMod w)ˣ}
open Ram

def hue (l : (ZMod w)ˣ) (A B : Finset ℕ) (x : ℤ) :=
  paint l x * (chi A x * chi B x)

lemma hue_cycle (l : (ZMod w)ˣ) (A B : Finset ℕ) :
    Cycle (w*Ram.mass (A∪B)) (hue l A B) :=
  ((paint_cycle l).extend (dvd_mul_right _ _)).mul
    ((cycle_uv A B).extend (dvd_mul_left _ _))

lemma hue_uni [NeZero w] (ha : Good A) (hb : Good B) (l s : (ZMod w)ˣ) :
    avg (w*Ram.mass (A∪B)) (hue l A B) = avg (w*Ram.mass (A∪B)) (hue s A B) := by
  let : NeZero (Ram.mass (A∪B)) := ⟨(cross_good ha hb).pos.ne'⟩
  obtain ⟨t,ht,et⟩ := paint_twist (dvd_mul_right _ (Ram.mass (A∪B))) l s
  rw [←avg_pre (hue_cycle l A B) 0 t ht]
  simp only [zero_add,hue,et,unit_chi ha ((mass_dvd subset_union_left).trans
    (dvd_mul_left _ _)) ht,unit_chi hb ((mass_dvd subset_union_right).trans (dvd_mul_left _ _)) ht]
  rfl

lemma hue_round [NeZero w] (ha : Good A) (hb : Good B) (l : (ZMod w)ˣ) (X : ℕ) :
    |(∑ i ∈ range X, hue l A B i) - X*avg (w*Ram.mass (A∪B)) (hue l A B)| ≤
      2 * w * 2^A.card * (2:ℝ)^B.card := by
  have hp := (cross_good ha hb).pos
  let : NeZero (Ram.mass (A∪B)) := ⟨hp.ne'⟩
  have ht (x : ℤ) : |hue l A B x| ≤ |chi (A∪B) x| := by
    unfold hue paint
    split
    · rw [one_mul]; exact cross_cap ha x
    rw [zero_mul,abs_zero];exact abs_nonneg _
  refine (partial_error (hue_cycle l A B) X).trans
    ((mul_le_mul_of_nonneg_left (avg_mono _ ht) (by positivity)).trans ?_)
  rw [avg_dvd hp (chi_cycle (A∪B)).abs (dvd_mul_left _ _),chi_abs (cross_good ha hb),
    Nat.cast_mul,←mul_assoc, mul_assoc (2*(w:ℝ)),mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne'),
    mul_assoc (2*(w:ℝ)) _ ((2:ℝ)^B.card),←pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (card_union_le _ _))
    (by positivity)


end
end Linnik2.Skew.Band.Mean

end

/- GramSpread -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

variable {w M : ℕ} {l s : (ZMod w)ˣ}
open Ram

def strokes (l s : (ZMod w)ˣ) (x : ℤ) := paint l x - paint s x

lemma strokes_cost [NeZero w] (l s : (ZMod w)ˣ) (q r X : ℕ) :
    |∑ i ∈ range X, strokes l s i * (wave q i * wave r i)| ≤
      4 * w * tau q * tau r := by
  have h := tau_nonneg q
  have h' := tau_nonneg r
  by_cases hq : Squarefree q
  · by_cases hr : Squarefree r
    · simp only [strokes,sub_mul,clean_chi hq,clean_chi hr,sum_sub_distrib]
      have hl := hue_round (good_pf q) (good_pf r) l X
      have hs := hue_round (good_pf q) (good_pf r) s X
      rw [hue_uni (good_pf q) (good_pf r) l s] at hl
      rw [abs_sub_comm] at hs
      refine (abs_sub_le _ _ _).trans ((add_le_add hl hs).trans ?_)
      have e := mul_le_mul (tau_pf hq) (tau_pf hr) (by positivity) h
      exact (show _ = 4*(w:ℝ)*(2^q.primeFactors.card * (2:ℝ)^r.primeFactors.card) by ring).le.trans
        ((mul_le_mul_of_nonneg_left e (by positivity)).trans_eq (mul_assoc ..).symm)
    simp only [wave_non hr,Pi.zero_apply,mul_zero,sum_const_zero,abs_zero]
    positivity
  simp only [wave_non hq,Pi.zero_apply,zero_mul,mul_zero,sum_const_zero,abs_zero]
  positivity

lemma stroke_term [NeZero w] (l s : (ZMod w)ˣ) (q r X : ℕ) (f : ℕ → ℝ) :
    |∑ i ∈ range X, strokes l s i * (f q * wave q i * (f r * wave r i))| ≤
      4 * w * (|f q| * tau q) * (|f r| * tau r) := by
  simp_rw [mul_mul_mul_comm (f q) _ (f r),mul_left_comm (strokes l s _) (f q * f r),←mul_sum]
  rw [abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (strokes_cost l s q r X) (by positivity)).trans_eq (by ring)


end
end Linnik2.Skew.Band.Mean

end

/- GramStripes -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology BigOperators

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

variable {w M : ℕ} {l s : (ZMod w)ˣ}
open Ram

variable [NeZero w]

lemma striped_pulse (l s : (ZMod w)ˣ) (A : Finset ℕ) (f : ℕ → ℝ) (X : ℕ) :
    |∑ i ∈ range X, strokes l s i * pulse A f i ^ 2| ≤
      4*w*(∑ q ∈ A, |f q| * tau q)^2 := by
  simp only [pulse,sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  rw [sum_comm]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ =>
    (stroke_term l s q r X f).trans_eq (mul_assoc ..))

theorem stripe_calc (l s : (ZMod w)ˣ) {C : ℝ} (hs : A ⊆ Icc 1 R) (hc : 0 ≤ C)
    (hf : ∀ q ∈ A, |f q| ≤ C) (X : ℕ) :
    |∑ i ∈ range X, strokes l s i * pulse A f i ^ 2| ≤ 2*w*rounding C R := by
  unfold rounding
  rw [←mul_assoc,show 2*(w:ℝ)*2 = 4*w by ring]
  refine (striped_pulse ..).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (tau_nonneg _))) ?_ 2) (by positivity))
  calc
    _ ≤ ∑ q ∈ A, C * tau q := sum_le_sum fun q h =>
      mul_le_mul_of_nonneg_right (hf q h) (tau_nonneg q)
    _ ≤ ∑ q ∈ Icc 1 R, C * tau q :=
      sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => mul_nonneg hc (tau_nonneg q))
    _ ≤ _ := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (by simpa using moment R 1) hc

theorem stripe_eval (w : ℕ) [NeZero w] (C : ℝ) (hc : 0 ≤ C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ {A : Finset ℕ} {f : ℕ → ℝ},
    A ⊆ Icc 1 (limit X) → (∀ q ∈ A, |f q| ≤ C) → ∀ l s : (ZMod w)ˣ,
    |𝔼 x : ZMod X, strokes l s x.val * pulse A f x.val ^ 2| ≤ ε := by
  have hp : 0 < 2*(w:ℝ) := mul_pos zero_lt_two (Nat.cast_pos.mpr (NeZero.pos w))
  filter_upwards [tiny C (div_pos he hp)] with X h
  intro _ A f hs hf l s
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr (NeZero.pos X)
  rw [avg_eq (fun i => strokes l s i * pulse A f i^2),abs_div,abs_of_pos hx,div_le_iff₀ hx]
  refine (stripe_calc l s hs hc hf X).trans ((mul_le_mul_of_nonneg_left h hp.le).trans_eq ?_)
  rw [←mul_assoc,mul_div_cancel₀ _ hp.ne']


end
end Linnik2.Skew.Band.Mean

end

/- GramIsolate -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}
variable {j n : ℕ}

variable {w M : ℕ} {l s : (ZMod w)ˣ}
open Ram

variable [NeZero w] [NeZero X] {ε : ℝ}

omit [NeZero X] in
lemma paint_sum (x : ℤ) : ∑ s : (ZMod w)ˣ, paint s x ≤ 1 := by
  by_cases h : IsUnit (x:ZMod w)
  · have e (s : (ZMod w)ˣ) : (x:ZMod w) = ↑s ↔ s=h.unit :=
      ⟨fun a => Units.ext a.symm,by rintro rfl;rfl⟩
    simp [paint,e]
  have e (s : (ZMod w)ˣ) : (x:ZMod w) ≠ ↑s := fun p => h (p.symm ▸ s.isUnit)
  simp [paint,e]

lemma single_paint (l : (ZMod w)ˣ) (u : ZMod X → ℝ)
    (hs : ∀ s, |𝔼 x, strokes l s x.val * u x ^2| ≤ ε) :
    (w.totient:ℝ) * ((𝔼 x, paint l x.val * u x ^2)-ε) ≤ (𝔼 x, u x ^2) := by
  calc
    _ = ∑ _s : (ZMod w)ˣ, ((𝔼 x, paint l x.val * u x ^2)-ε) := by
      rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    _ ≤ ∑ s : (ZMod w)ˣ, 𝔼 x, paint s x.val * u x ^2 := by
      apply sum_le_sum
      intro s _
      have h := le_of_abs_le (hs s)
      simp only [strokes,sub_mul,expect_sub_distrib] at h
      linarith only [h]
    _ ≤ _ := by
      rw [←expect_sum_comm]
      refine expect_le_expect fun x _ => ?_
      rw [←sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (paint_sum _)


end
end Linnik2.Skew.Band.Mean

end

/- SiftPigment -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew
variable {w d : ℕ} [NeZero w] {l : (ZMod w)ˣ}

def color (l : (ZMod w)ˣ) (x : ZMod X) := (w.totient:ℝ) * paint l x.val

omit [NeZero w] in
lemma color_nn (l : (ZMod w)ˣ) (x : ZMod X) : 0 ≤ color l x := by
  unfold color paint
  split <;> positivity

omit [NeZero w] in
lemma color_le (l : (ZMod w)ˣ) (x : ZMod X) : color l x ≤ w.totient := by
  unfold color paint
  split <;> simp

lemma tint (l : (ZMod w)ˣ) (x : ZMod X) (v : ℝ) :
    paint l x.val * v = if x.val ≡ l.val.val [MOD w] then v else 0 := by
  have h : ((x.val:ℤ):ZMod w) = ↑l ↔ x.val ≡ l.val.val [MOD w] := by
    rw [Int.cast_natCast,←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  simp only [paint,h,ite_mul,one_mul,zero_mul]

theorem colored_PNT (l : (ZMod w)ˣ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], |(𝔼 x, color l x * P X x) - 1| ≤ ε := by
  have hp : 0 < (w.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos w))
  filter_upwards [PNT_class (ZMod.val_coe_unit_coprime l) (div_pos he hp)] with X h
  intro _
  simp only [color,mul_assoc,tint,←mul_expect]
  have ha := mul_le_mul_of_nonneg_left h hp.le
  rw [←abs_of_pos hp,←abs_mul,abs_of_pos hp,mul_sub,mul_inv_cancel₀ hp.ne',
    mul_div_cancel₀ _ hp.ne'] at ha
  exact ha


end
end Linnik2.Cubes.Full.Half

end

/- SiftColorCost -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew
variable {w d : ℕ} [NeZero w] {l : (ZMod w)ˣ}

theorem colored_V (l : (ZMod w)ˣ) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], (𝔼 x, color l x * V X x^2) ≤ price X + 2 := by
  have hp : 0 < (w.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos w))
  filter_upwards [large,estimate_V,stripe_eval w 5 (by norm_num) (inv_pos.mpr hp)]
    with X H hV h
  intro _
  have ha : 0 < log X := by linarith [H.log]
  have ht := single_paint l (V X) (h (f:=profile 75 X) (mask_small H)
    (fun _ hq => profile_abs (j:=75) le_rfl ha hq) l)
  rw [mul_sub,mul_inv_cancel₀ hp.ne'] at ht
  simp only [color,mul_assoc,←mul_expect]
  linarith only [ht,hV.1]

omit [NeZero w] in
lemma color_sq [NeZero X] (l : (ZMod w)ˣ) (H : Large X) :
    (𝔼 x, color l x * residual X x ^ 2) ≤
      (log X - 2*capital X)*(𝔼 x, color l x * P X x) + 𝔼 x, color l x * V X x ^ 2 := by
  rw [mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [mul_left_comm _ (color l x),←mul_add,residual,Pi.sub_apply]
  apply mul_le_mul_of_nonneg_left _ (color_nn l x)
  linarith only [P_square x,V_on_prime H x]

theorem colored_bound (l : (ZMod w)ˣ) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      (𝔼 x, color l x * residual X x^2) ≤ 0.53572 * log X := by
  filter_upwards [large,gain_at,colored_V l,cap_bounds,
    colored_PNT l (by norm_num : (0:ℝ)<0.000001)] with X H hg hV hC hp
  intro _
  have ht : |log X - 2*capital X| ≤ 21*log X := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hC.1,H.log]
  have he := mul_le_mul ht hp (abs_nonneg _) (by linarith [H.log])
  rw [←abs_mul] at he
  refine (color_sq l H).trans ?_
  linarith only [(abs_le.mp he).2,hg,H.log,hV]


end
end Linnik2.Cubes.Full.Half

end

/- SiftColorCap -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew
variable {w d : ℕ} [NeZero w] {l : (ZMod w)ˣ}

omit [NeZero w] in
lemma colored_budget [NeZero X] (hb : 0 < base B X)
    (hP : ∀ x : ZMod X, L B X x * P X x = base B X * P X x)
    (hg : (𝔼 x, color l x * residual X x^2) ≤ 4.287 * base B X)
    (f : ZMod X → ℝ) :
    (𝔼 x, (color l x * P X x - color l x * charge B X x)*f x)^2 ≤
      4.287 * (𝔼 x, (color l x * rootCost B X x) * f x ^ 2) := by
  let u (x : ZMod X) := √(color l x)
  have hu (x : ZMod X) : u x * u x = color l x := Real.mul_self_sqrt (color_nn l x)
  have he (x : ZMod X) : (color l x * P X x - color l x * charge B X x)*f x =
      (u x * residual X x) * (u x * (L B X x * f x / base B X)) := by
    rw [mul_mul_mul_comm (u x),hu,charge,residual,Pi.sub_apply]
    field_simp
    linear_combination -color l x * f x * hP x
  have hg' : (𝔼 x, (u x * residual X x)^2) ≤ 4.287 * base B X := by
    simpa only [mul_pow,sq (u _),hu] using hg
  simp only [he]
  refine (expect_mul_sq_le_sq_mul_sq univ (fun x => u x * residual X x)
    (fun x => u x * (L B X x * f x / base B X))).trans
    ((mul_le_mul_of_nonneg_right hg' (expect_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_)
  rw [mul_expect,mul_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [rootCost,mul_pow,sq (u _),hu]
  field_simp

theorem colored_projected (l : (ZMod w)ˣ) (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ f : ZMod X → ℝ,
    (𝔼 x, (color l x * P X x - color l x * charge B X x)*f x)^2 ≤
      4.287 * (𝔼 x, (color l x * rootCost B X x) * f x ^ 2) := by
  filter_upwards [large,colored_bound l,L_on_prime hb,base_lower hb] with X H h hP h₀
  intro _
  have hp : 0 < base B X := by linarith [H.log]
  exact colored_budget hp hP (h.trans (by linarith only [h₀,H.log]))


end
end Linnik2.Cubes.Full.Half

end

/- StrideStep -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}

def strides (M d k h : ℕ) (f : ZMod X → ℝ) (x : ZMod X) :=
  𝔼 v : WordSpace M k, f (x+((∑ i, h*2^(d*(v i).val+1) : ℕ):ZMod X))

def singleStep (M d h : ℕ) (f : ZMod X → ℝ) (x : ZMod X) :=
  𝔼 i : Fin M, f (x+((h*2^(d*i.val+1) : ℕ):ZMod X))

lemma strides_succ (M d k h : ℕ) (f : ZMod X → ℝ) :
    strides M d (k+1) h f = strides M d k h (singleStep M d h f) := by
  funext x
  rw [strides,mean_lead,strides]
  refine expect_congr rfl fun v _ => ?_
  refine expect_congr rfl fun i _ => ?_
  simp only [lead,Fin.sum_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,Nat.cast_add]
  rw [add_comm (↑(h*2^(d*i.val+1):ℕ) : ZMod X),←add_assoc]

lemma strides_zero (M d h : ℕ) (f : ZMod X → ℝ) : strides M d 0 h f = f := by
  funext x
  simp only [strides,Finset.sum_of_isEmpty,Nat.cast_zero,add_zero,expect_const univ_nonempty]

lemma strides_add (M d k m h : ℕ) (f : ZMod X → ℝ) :
    strides M d (k+m) h f = strides M d k h (strides M d m h f) := by
  induction m generalizing f with
  | zero => rw [add_zero,strides_zero]
  | succ m ih => rw [←add_assoc,strides_succ,ih,strides_succ M d m]

lemma strides_bound [NeZero M] (d k h : ℕ) (hf : ∀ x, |f x| ≤ R) (x : ZMod X) :
    |strides M d k h f x| ≤ R :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => hf _)

lemma single_bound [NeZero M] (d h : ℕ) (hf : ∀ x, |f x| ≤ R) (x : ZMod X) :
    |singleStep M d h f x| ≤ R :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => hf _)


end
end Linnik2.Cubes.Full.Half

end

/- StrideTrim -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}

lemma strides_change [NeZero M] (k h : ℕ) (hfg : ∀ x, |f x-g x| ≤ ε) (x : ZMod X) :
    |strides M d k h f x - strides M d k h g x| ≤ ε := by
  rw [strides,strides,←expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => hfg _)

lemma strides_delta [NeZero M] [NeZero m] (h k : ℕ) (hf : ∀ i, |f i| ≤ R)
    (hm : m ≤ M) (ha : 2 * (↑(M-m:ℕ):ℝ) * R ≤ ε * M) (x : ZMod X) :
    |strides M d k h f x - strides m d k h f x| ≤ k*ε := by
  induction k generalizing f with
  | zero => simp only [strides_zero,sub_self,abs_zero,Nat.cast_zero,zero_mul,le_refl]
  | succ k ih =>
    have h₁ (y : ZMod X) : |singleStep M d h f y - singleStep m d h f y| ≤ ε :=
      prefix_delta (fun i => f (y+((h * 2^(d*i+1) : ℕ):ZMod X))) (fun _ => hf _) hm ha
    rw [strides_succ,strides_succ]
    exact (abs_sub_le _ (strides m d k h (singleStep M d h f) x) _).trans
      ((add_le_add (ih (single_bound d h hf)) (strides_change k h h₁ x)).trans_eq
        (by rw [Nat.cast_succ,add_mul,one_mul]))

lemma stride_compare (_hd : 0 < d) (hb : 0 < b) (X : ℕ) :
    span (d*b) X * b ≤ span d X ∧ span d X - span (d*b) X * b ≤ b := by
  rw [span_exact,span_exact, ←Nat.div_div_eq_div_mul]
  exact ⟨Nat.div_mul_le_self _ _,by
    have h := Nat.mod_add_div (Nat.log 2 X / 20 / d) b
    rw [mul_comm b] at h
    have he := Nat.mod_lt (Nat.log 2 X / 20 / d) hb
    omega⟩


end
end Linnik2.Cubes.Full.Half

end

/- StrideWash -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}

lemma strides_jump (h X : ℕ) (f : ZMod X → ℝ) :
    strides (span d X) d 20 h f = jumpMean (jump d (-(h:ℤ)*2) X) f := by
  funext x
  rw [strides,jumpMean]
  refine expect_congr rfl fun v _ => ?_
  congr 1
  have hh : (∑ i, h*2^(d*(v i).val+1)) = h*(bits (2^d) v * 2) := by
    simp only [bits,pow_succ,pow_mul,←mul_sum,←sum_mul]
  rw [hh,jump,march,zero_add]
  push_cast
  ring

lemma center_strides [NeZero X] (M k h : ℕ) (hc : Centered T f) :
    Centered T (strides M d k h f) := by
  intro x
  simp only [avgClass,strides]
  rw [expect_comm]
  refine expect_eq_zero fun i _ => ?_
  simp only [add_right_comm x ((T:ZMod X)*_)]
  exact hc _

lemma strides_twenty (hm : 20 ≤ m) (h X : ℕ) (f : ZMod X → ℝ) :
    strides (span d X) d m h f =
    jumpMean (jump d (-(h:ℤ)*2) X) (strides (span d X) d (m-20) h f) := by
  rw [←strides_jump,←strides_add,Nat.add_sub_of_le hm]

theorem strided (hd : 0 < d) (hm : 20 ≤ m) (hh : 0 < h) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, charge B X x * strides (span d X) d m h g x| ≤ ε*R := by
  have h₀ : -(h:ℤ)*2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by decide)
  obtain ⟨K,hK⟩ := jump_test hd h₀ he
  refine ⟨K,?_⟩
  intro B hB
  filter_upwards [hK B hB,(span_grows hd).eventually_ge_atTop 1] with X hX h₁
  intro _ T g R ht hc h₂ hR hg
  let : NeZero (span d X) := ⟨by omega⟩
  rw [strides_twenty hm]
  exact hX ht hc (center_strides _ _ _ h₂) hR (strides_bound _ _ _ hg)


end
end Linnik2.Cubes.Full.Half

end

/- StrideRound -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}

def strideTest (X d k h : ℕ) (f : ZMod X → ℝ) := strides (span d X) d k h f

lemma close_strides (k : ℕ) (hd : 0 < d) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 0 < span (d*b) X ∧ 0 < span d X ∧
      ∀ (h : ℕ) (f : ZMod X → ℝ), (∀ x, |f x| ≤ 1) → ∀ x,
      |strideTest X d k h f x - strides (span (d*b) X*b) d k h f x| ≤ ε := by
  let δ := ε/((k:ℝ)+1)
  have hδ : 0 < δ := by unfold δ;positivity
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (span_grows hd)
  filter_upwards [(span_grows (Nat.mul_pos hd hb)).eventually_ge_atTop 1,
    (span_grows hd).eventually_ge_atTop 1,ht.eventually_ge_atTop (2*b/δ)]
    with X ha hm hc
  refine ⟨ha,hm,?_⟩
  intro h f hf x
  let : NeZero (span (d*b) X*b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨hu,hl⟩ := stride_compare hd hb X
  have hv : 2 * (↑(span d X-span (d*b) X*b:ℕ):ℝ)*1 ≤ δ*(span d X:ℝ) := by
    have e : 2*(b:ℝ) ≤ (span d X:ℝ)*δ := (div_le_iff₀ hδ).mp hc
    rw [mul_one,mul_comm δ]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) zero_le_two).trans e
  refine (strides_delta h k hf hu hv x).trans ?_
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)

lemma strideTest_bound [NeZero (span d X)] (k h : ℕ) (hf : ∀ x, |f x| ≤ R) (x : ZMod X) :
    |strideTest X d k h f x| ≤ R := strides_bound _ _ _ hf _


end
end Linnik2.Cubes.Full.Half

end

/- StrideLabels -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}

def strideLabels (d h : ℕ) (z : WordSpace b m) (i : Fin m) :=
  h * 2^(d*(z i).val+1)

lemma stride_label_id (d h : ℕ) (j : WordSpace b m) (l : WordSpace M m) :
    ∑ i, h*2^(d*(bundle b M m (j,l) i).val+1) =
      Mixed.value (d*b) (strideLabels d h j) l := by
  apply sum_congr rfl
  intro i _
  rw [bundle_at,Mixed.fee,strideLabels,mul_add,←mul_assoc d b,add_right_comm _ (d*b*_),
    pow_add,mul_assoc h]

theorem split_stride (M d b k h : ℕ) (u : ZMod X → ℝ) (x : ZMod X) :
    strides (M*b) d k h u x = batch M (d*b) (strideLabels (b:=b) (m:=k) d h) u x := by
  rw [strides,interleave]
  simp only [batch,stride_label_id]

omit [Fintype I] [DecidableEq I] in
lemma valid_stride (hd : 0 < d) (he : d*b = n.factorial) (a : I → ℕ)
    (ha : ∀ i, 0 < a i) (hu : ∀ i, a i ≤ n) :
    Valid n.factorial (n*2^n.factorial)
      (fun i => strideLabels (b:=b) (m:=m) d (a i)) := by
  intro z
  refine ⟨fun i j => Nat.mul_pos (ha i) (by positivity),fun i j => ?_,
    fun i j => dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _,?_⟩
  · exact Nat.mul_le_mul (hu i) (Nat.pow_le_pow_right (by decide)
      (show d*(z i j).val < n.factorial by rw [←he];exact Nat.mul_lt_mul_of_pos_left (z i j).isLt hd))
  intro i j q hq h'
  rcases hq.dvd_mul.mp h' with g|g
  · exact wheel_dvd hq ((Nat.le_of_dvd (ha i) g).trans (hu i))
  exact dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow g) _


end
end Linnik2.Cubes.Full.Half

end

/- StrideTests -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}

def strideDepth (b n N : ℕ) := span n.factorial (wheel n.factorial*N)*b

theorem two_strides (hd : 0 < d) (hm : 16384 < m) (hs : 0 < σ) (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, d*b = n.factorial → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : Bool → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ n) →
    ∀ u : Bool → ZMod (wheel n.factorial*N) → ℝ, (∀ i x, |u i x| ≤ R) →
    ∀ v : ℕ → ℝ, (∀ r < wheel n.factorial, |v r| ≤ 1) →
    |𝔼 x, (sharp n.factorial (cutoffX n N) x-omegaW n.factorial x) * (v (x.val % wheel n.factorial) *
      ∏ i, strides (strideDepth b n N) d m (a i) (u i) x)| ≤ R^2 * σ := by
  have e : 2*exponent (Vertex Bool) < m := deep_count.trans_lt hm
  filter_upwards [strong Bool e (pow_pos hs (2^Fintype.card Bool))] with n h
  intro b he
  have hp : 0 < d*b := he.symm ▸ Nat.factorial_pos n
  let : NeZero b := ⟨(Nat.pos_of_mul_pos_left hp).ne'⟩
  obtain ⟨M₀,y₀,hh⟩ := h
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  have hl := dilation hw
  filter_upwards [fits hw hb (n*2^n.factorial) m,
    hl.eventually ((span_grows hb).eventually_ge_atTop M₀),
    hl.eventually (smooth_grows.eventually_ge_atTop y₀)] with N hN h₁ h₂
  intro _ a ha hc u hu v hv
  simp only [strideDepth,split_stride,he]
  exact period_test hb (hh _ h₁ _ h₂) hs.le hR hN _ (valid_stride hd he a ha hc) u hu v hv


end
end Linnik2.Cubes.Full.Half

end

/- StridePair -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}

theorem duo_stride (hd : 0 < d) (hk : 16384 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, d*b = n.factorial → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ h j : ℕ,
    0 < h → h ≤ n → 0 < j → j ≤ n → ∀ f g : Dom n N → ℝ,
    (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    |𝔼 x, fluct n.factorial N x * (strides (strideDepth b n N) d k h f x *
      strides (strideDepth b n N) d k j g x)| ≤ ε := by
  filter_upwards [two_strides hd hk he zero_lt_one] with n hn
  intro b hb
  filter_upwards [hn b hb] with N hN
  intro _ h j hh ha hj hb f g hf hg
  let a := fun i : Bool => if i then j else h
  let z := fun i : Bool => if i then g else f
  have h₁ : ∀ i, 0 < a i := by intro i;unfold a;split;exact hj;exact hh
  have h₂ : ∀ i, a i ≤ n := by intro i;unfold a;split;exact hb;exact ha
  have h₃ : ∀ i x, |z i x| ≤ 1 := by intro i x;unfold z;split;exact hg x;exact hf x
  have H := hN a h₁ h₂ z h₃ (fun _ => 1) (fun _ _ => by norm_num)
  simp only [one_pow,one_mul,normalized (Nat.factorial_pos n)] at H
  unfold fluct rootCost L base
  simpa only [a,z,Fintype.prod_bool,↓reduceIte,Bool.false_eq_true,mul_comm,
    cutoffX] using H

theorem stride_limit (hd : 0 < d) (hk : 16384 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ h j : ℕ,
    0 < h → h ≤ n → 0 < j → j ≤ n → ∀ f g : Dom n N → ℝ,
    (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    |𝔼 x, fluct n.factorial N x * (strideTest (wheel n.factorial*N) d k h f x *
      strideTest (wheel n.factorial*N) d k j g x)| ≤ ε := by
  have ha : 0 < ε/7 := by positivity
  filter_upwards [duo_stride hd hk ha,eventually_ge_atTop d] with n hn h₀
  obtain ⟨b,hb'⟩ := Nat.dvd_factorial hd h₀
  have hpos : 0 < b := Nat.pos_of_mul_pos_left (hb' ▸ Nat.factorial_pos n : 0 < d*b)
  have hx := close_strides k hd hpos ha
  rw [←hb'] at hx
  have hb := Nat.factorial_pos n
  filter_upwards [hn b hb'.symm,weight_bound hb,(dilation (wheel_pos hb)).eventually
    hx] with N hN hw hX
  intro _ h j aa ab ac ad f g hf hg
  have hh : 0 < strideDepth b n N := Nat.mul_pos hX.1 hpos
  let : NeZero (strideDepth b n N) := ⟨hh.ne'⟩
  let : NeZero (span d (wheel n.factorial*N)) := ⟨hX.2.1.ne'⟩
  refine (changed_pair ha ?_ hw (hN h j aa ab ac ad f g hf hg)).trans_eq (by ring)
  exact fun x => pair_close (hX.2.2 _ _ hf x) (hX.2.2 _ _ hg x) (strideTest_bound _ _ hg _)
    (strides_bound (M:=strideDepth b n N) _ _ _ hf _)


end
end Linnik2.Cubes.Full.Half

end

/- StrideMask -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

lemma inv_widen (hw : w ∣ T) (hv : Invariant w v) : Invariant T v := by
  obtain ⟨a,rfl⟩ := hw
  intro x y
  rw [Nat.cast_mul,mul_assoc]
  exact hv _ _

lemma paint_inv [NeZero X] (l : (ZMod w)ˣ) (hw : w ∣ X) :
    Invariant w (fun x : ZMod X => paint l x.val) := by
  intro x y
  have he := congrArg (ZMod.castHom hw (ZMod w)) (ZMod.natCast_zmod_val (x+(w:ZMod X)*y))
  have hg := congrArg (ZMod.castHom hw (ZMod w)) (ZMod.natCast_zmod_val x)
  simp only [map_natCast,map_add,map_mul,ZMod.natCast_self,zero_mul,add_zero] at he hg
  simp only [paint,Int.cast_natCast,he,hg]

lemma color_inv [NeZero X] (l : (ZMod w)ˣ) (hw : w ∣ X) :
    Invariant w (color l (X:=X)) :=
  fun x y => congrArg ((w.totient:ℝ)*·) (paint_inv l hw x y)

def offset (k h : ℕ) := ∑ _ : Fin k, h*2

lemma off_mod (hw : w ∣ wheel d) (hv : Invariant w v) (h : ℕ)
    (z : WordSpace M k) (x : ZMod X) :
    v (x+((∑ i, h*2^(d*(z i).val+1) : ℕ):ZMod X)-↑(offset k h)) = v x := by
  let a := fun _ : Fin k => h*2
  have he : (∑ i, h*2^(d*(z i).val+1)) = wheel d * Words.step d a z + offset k h := by
    rw [show offset k h = ∑ i, a i from rfl,
      Words.step_eq d (fun i => dvd_mul_left 2 h) z]
    apply sum_congr rfl
    intro i _
    rw [Mixed.fee,pow_succ]
    ring
  rw [he,Nat.cast_add,Nat.cast_mul,←add_assoc,add_sub_cancel_right]
  exact inv_widen hw hv _ _


end
end Linnik2.Cubes.Full.Half

end

/- StrideCarry -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

def overDye (v : ZMod X → ℝ) (k h : ℕ) (f : ZMod X → ℝ) (x : ZMod X) :=
  v (x-↑(offset k h)) * f x

lemma mask_test (hw : w ∣ wheel d) (hv : Invariant w v) (k h : ℕ)
    (f : ZMod X → ℝ) (x : ZMod X) :
    strideTest X d k h (overDye v k h f) x = v x * strideTest X d k h f x := by
  simp only [strideTest,strides,overDye,off_mod hw hv,mul_expect]

lemma overDye_bound (k h : ℕ) (hv : ∀ x, |v x| ≤ 1)
    (hf : ∀ x, |f x| ≤ 1) (x : ZMod X) : |overDye v k h f x| ≤ 1 := by
  rw [overDye,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hv _)).trans (hf _)

lemma overDye_center [NeZero X] (k h : ℕ) (hv : Invariant T v) (hf : Centered T f) :
    Centered T (overDye v k h f) := by
  intro x
  have hh (y : ZMod X) : v (x+(T:ZMod X)*y-↑(offset k h)) = v (x-↑(offset k h)) := by
    rw [add_sub_right_comm]
    exact hv _ _
  simp only [avgClass,overDye,hh,←mul_expect]
  exact mul_eq_zero_of_right _ (hf x)

def lane (d k : ℕ) (a : J → ℕ) (u : J → ZMod X → ℝ) (x : ZMod X) :=
  ∑ i, strideTest X d k (a i) (u i) x

lemma mask_lane (hw : w ∣ wheel d) (hv : Invariant w v) (a : J → ℕ) (k : ℕ)
    (u : J → ZMod X → ℝ) (x : ZMod X) :
    lane d k a (fun i => overDye v k (a i) (u i)) x = v x * lane d k a u x := by
  simp only [lane,mask_test hw hv,mul_sum]


end
end Linnik2.Cubes.Full.Half

end

/- StrideTrain -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

theorem stride_linear (hd : 0 < d) (hk : 20 ≤ k) (ha : ∀ i, 0 < a i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ},
      T ∣ X → covers K T →
      ∀ u : J → ZMod X → ℝ, (∀ i, Centered T (u i)) → (∀ i x, |u i x| ≤ 1) →
      |𝔼 x : ZMod X, charge B X x * lane d k a u x| ≤ (Fintype.card J:ℝ)*ε := by
  choose t h using fun i => strided hd hk (ha i) he
  refine ⟨∑ i, t i,?_⟩
  intro B hb
  filter_upwards [eventually_all.mpr (fun i => h i B hb)] with X hX
  intro _ T ht hT u hu h₁
  refine mixed_eval (f:=fun i => strideTest X d k (a i) (u i)) ?_
  intro i
  have h₂ : covers (t i) T := fun q hq => hT q (Icc_subset_Icc le_rfl (line_sum t i) hq)
  exact (hX i ht h₂ (hu i) zero_le_one (h₁ i)).trans_eq (mul_one ε)

theorem stride_square (hd : 0 < d) (hk : 16384 < k) (ha : ∀ i, 0 < a i) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    |𝔼 x, fluct n.factorial N x * lane d k a u x ^ 2| ≤ (Fintype.card J:ℝ)^2 * ε := by
  filter_upwards [stride_limit hd hk he,eventually_ge_atTop (∑ i, a i)] with n hn hh
  filter_upwards [hn] with N hN
  intro _ u hu
  exact mixed_square (f:=fun i => strideTest _ d k (a i) (u i)) fun i j =>
    hN _ _ (ha i) ((line_sum a i).trans hh) (ha j) ((line_sum a j).trans hh)
      _ _ (hu i) (hu j)


end
end Linnik2.Cubes.Full.Half

end

/- StridePush -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

variable [NeZero X] {u : J → ZMod X → ℝ}

def stencil (l : (ZMod w)ˣ) (k : ℕ) (a : J → ℕ) (u : J → ZMod X → ℝ) (i : J) :=
  overDye (fun x => paint l x.val) k (a i) (u i)

omit [Fintype J] [NeZero X] in
lemma stencil_bound (l : (ZMod w)ˣ) (k : ℕ) (a : J → ℕ) (hu : ∀ i x, |u i x| ≤ 1) :
    ∀ i x, |stencil l k a u i x| ≤ 1 := by
  intro i
  apply overDye_bound _ _ _ (hu i)
  intro x
  unfold paint
  split <;> simp

omit [Fintype J] in
lemma stencil_center (l : (ZMod w)ˣ) (k : ℕ) (a : J → ℕ) (hw : w ∣ T) (ht : T ∣ X)
    (hu : ∀ i, Centered T (u i)) : ∀ i, Centered T (stencil l k a u i) :=
  fun i => overDye_center _ _ (inv_widen hw (paint_inv l (hw.trans ht))) (hu i)

lemma paint_push (l : (ZMod w)ˣ) (hw : w ∣ wheel d) (hx : w ∣ X) (p : ZMod X → ℝ)
    (h : |𝔼 x, p x * lane d k a (stencil l k a u) x| ≤ ε) :
    |𝔼 x, (color l x * p x) * lane d k a u x| ≤ w.totient*ε := by
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg w.totient)
  rw [←abs_of_nonneg (Nat.cast_nonneg w.totient : (0:ℝ) ≤ _),←abs_mul,
    abs_of_nonneg (Nat.cast_nonneg w.totient : (0:ℝ) ≤ _),mul_expect] at hh
  refine le_trans (le_of_eq (congrArg abs (expect_congr rfl fun x _ => ?_))) hh
  unfold stencil
  rw [mask_lane hw (paint_inv l hx),color]
  ring

lemma paint_power (l : (ZMod w)ˣ) (hw : w ∣ wheel d) (hx : w ∣ X) (p q : ZMod X → ℝ)
    (h : |𝔼 x, (p x-q x) * lane d k a (stencil l k a u) x ^ 2| ≤ ε) :
    |𝔼 x, (color l x * p x - color l x * q x) * lane d k a u x ^ 2| ≤ w.totient*ε := by
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg w.totient)
  rw [←abs_of_nonneg (Nat.cast_nonneg w.totient : (0:ℝ) ≤ _),←abs_mul,
    abs_of_nonneg (Nat.cast_nonneg w.totient : (0:ℝ) ≤ _),mul_expect] at hh
  refine le_trans (le_of_eq (congrArg abs (expect_congr rfl fun x _ => ?_))) hh
  unfold stencil
  rw [mask_lane hw (paint_inv l hx),color,paint]
  split <;> ring


end
end Linnik2.Cubes.Full.Half

end

/- StrideCentered -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

theorem lane_centered [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i, 0 < a i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] {T : ℕ},
      T ∣ wheel n.factorial*N → w ∣ T → covers K T →
      ∀ u : J → Dom n N → ℝ, (∀ i, Centered T (u i)) → (∀ i x, |u i x| ≤ 1) →
      2 * (𝔼 x, (color l x * P (wheel n.factorial*N) x) * lane d k a u x) ≤
        4.287 + (𝔼 x, (color l x * omegaW n.factorial x) * lane d k a u x^2) + ε := by
  let L := (Fintype.card J:ℝ)
  let D := (w.totient:ℝ)
  let δ := ε/(2*D*L+D*L^2+1)
  have hL : 0 ≤ L := by unfold L; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK⟩ := stride_linear (k:=k) hd (by omega) ha hδ
  refine ⟨K,?_⟩
  filter_upwards [stride_square hd hk ha hδ] with n hn
  have hb := Nat.factorial_pos n
  have ht := dilation (wheel_pos hb)
  filter_upwards [hn,ht.eventually (hK _ hb),ht.eventually (colored_projected l hb)] with N hN h₁ h₂
  intro _ T hT hTw ht' u hu hv
  have hv' := stencil_bound l k a hv
  have hc := h₁ hT ht' _ (stencil_center l k a hTw hT hu) hv'
  have hh := paint_push l hw (hTw.trans hT) _ hc
  have hz := paint_power l hw (hTw.trans hT) (rootCost n.factorial _) (omegaW n.factorial)
    (hN _ hv')
  refine (combine_price (by norm_num : (0:ℝ)<4.287) (h₂ _) hh hz).trans ?_
  refine add_le_add le_rfl ?_
  change 2*(D*(L*δ))+D*(L^2*δ) ≤ ε
  have h : (2*D*L+D*L^2+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [h,hδ]


end
end Linnik2.Cubes.Full.Half

end

/- StrideDouble -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

variable [NeZero X]

lemma centered_lane (a : J → ℕ) (k T : ℕ) (u : J → ZMod X → ℝ) :
    lane d k a (fun i => delta T (u i)) = delta T (lane d k a u) := by
  funext x
  simp only [lane,delta,avgClass,expect_sum_comm,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [strideTest,strides,delta,avgClass,expect_sub_distrib]
  congr 1
  rw [expect_comm]
  refine expect_congr rfl fun y _ => expect_congr rfl fun v _ => ?_
  rw [add_right_comm]

lemma double_lane (a : J → ℕ) (k T : ℕ) (u : J → ZMod X → ℝ) :
    lane d k (duplicate a) (halfDelta T u) = delta T (lane d k a u) := by
  rw [←centered_lane]
  funext x
  rw [lane,Fintype.sum_prod_type,lane]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,duplicate,strideTest,strides,halfDelta,←expect_div,add_halves]

omit [NeZero X] in
lemma lane_bound [NeZero (span d X)] {u : J → ZMod X → ℝ} (a : J → ℕ) (k : ℕ)
    (hu : ∀ i x, |u i x| ≤ 1) (x : ZMod X) :
    |lane d k a u x| ≤ Fintype.card J := by
  rw [lane]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun i _ => strideTest_bound k (a i) (hu i) x)).trans_eq (by simp))


end
end Linnik2.Cubes.Full.Half

end

/- StrideRelease -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

lemma color_release [NeZero X] {p z : ZMod X → ℝ}
    (hi : Invariant T (color l (X:=X))) (hw : Invariant T z) (h₀ : ∀ x, 0 ≤ z x)
    (hf : |𝔼 x, (p x-z x)*(color l x * avgClass T f x)| ≤ ε)
    (hc : 2 * (𝔼 x, color l x * p x * delta T f x) ≤
        4.287 + (𝔼 x, color l x * z x * delta T f x^2) + ε) :
    2 * (𝔼 x, color l x * (p x-z x) * f x) ≤ 4.287 + (𝔼 x, color l x * z x * f x^2) + 3*ε := by
  have hu := inv_times hi hw
  have ha : |𝔼 x, (color l x * p x - color l x * z x)*avgClass T f x| ≤ ε := by
    refine le_trans (le_of_eq (congrArg abs (expect_congr rfl fun x _ => ?_))) hf
    ring
  simpa only [Pi.mul_apply,←mul_sub] using
    release (f:=f) (p:=fun x => color l x * p x) hu (fun x => mul_nonneg (color_nn l x) (h₀ x)) ha hc

theorem lane_release [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i, 0 < a i) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    2 * (𝔼 x, color l x * (P (wheel n.factorial*N) x - omegaW n.factorial x) * lane d k a u x) ≤
      4.287 + (𝔼 x, color l x * omegaW n.factorial x * lane d k a u x^2) + ε := by
  have h : 0 < ε/3 := by positivity
  obtain ⟨K,hK⟩ := lane_centered (a:=duplicate a) l hd hw hk (fun i => ha i.1) h
  filter_upwards [hK,eventually_ge_atTop K,eventually_ge_atTop w] with n hn hK' hwn
  have hm := dilation (wheel_pos (Nat.factorial_pos n))
  have hp := uniform_inv (T:=modulus n) ((w.totient:ℝ)*Fintype.card J) (by positivity) h
  filter_upwards [hn,hm.eventually hp,
    hm.eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hP h₁
  intro _ hN' u hu
  have ht : modulus n ∣ wheel n.factorial*N := Nat.mul_dvd_mul_left _ hN'
  have hT : w ∣ modulus n := modulus_all hwn w (mem_Icc.mpr ⟨NeZero.pos w,le_rfl⟩)
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  have hω : omegaW n.factorial (N:=N) = wheelWeight (modulus n) (wheel n.factorial*N) :=
    funext omega_eq
  have h₂ := half_ok (modulus n) hu
  have hc := hN ht hT (modulus_all hK') _ h₂.1 h₂.2
  rw [double_lane] at hc
  have hi := inv_widen hT (color_inv l (hT.trans ht))
  have hf := hP ht _ (inv_times hi (average_inv _ (lane d k a u))) (fun x => by
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg (color_nn l x)]
    exact mul_le_mul (color_le l x) (class_le _ (lane_bound a k hu) _) (abs_nonneg _) (by positivity))
  have hg := weight_inv ht
  rw [←hω] at hf hg
  refine (color_release hi hg (fun _ => scale_nn _ _) hf hc).trans_eq ?_
  ring


end
end Linnik2.Cubes.Full.Half

end

/- StrideWide -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → ℕ} {K : ℕ}

variable {d b : ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}

def dilute (m : ℕ) (u : J → ZMod X → ℝ) (z : J × Fin m) (x : ZMod X) :=
  u z.1 x / (m:ℝ)

lemma dilute_ok [NeZero m] (u : J → ZMod X → ℝ) (d k : ℕ) (a : J → ℕ) :
    lane d k (fun z : J × Fin m => a z.1) (dilute m u) = lane d k a u := by
  funext x
  rw [lane,Fintype.sum_prod_type,lane]
  refine sum_congr rfl fun i _ => ?_
  simp only [strideTest,strides,dilute,←expect_div,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))

theorem wide [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i, 0 < a i) (R : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
    2 * (𝔼 x, color l x * (P (wheel n.factorial*N) x - omegaW n.factorial x) * lane d k a u x) ≤
      4.287 + (𝔼 x, color l x * omegaW n.factorial x * lane d k a u x^2) + ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 R)
  have hm' : 0 < (m:ℝ) := (le_max_left _ _).trans_lt hm
  let : NeZero m := ⟨(Nat.cast_pos.mp hm').ne'⟩
  filter_upwards [lane_release (a:=fun z : J × Fin m => a z.1) l hd hw hk
    (fun z => ha z.1) he] with n hn
  filter_upwards [hn] with N hN
  intro _ ht u hu
  have hv : ∀ z x, |dilute m u z x| ≤ 1 := by
    intro z x
    rw [dilute,abs_div,abs_of_pos hm',div_le_one hm']
    exact (hu _ _).trans ((le_max_right _ _).trans hm.le)
  have h := hN ht _ hv
  rw [dilute_ok] at h
  exact h


end
end Linnik2.Cubes.Full.Half

end

/- ModelPush -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] [Fintype G]

def mass (f : G → ℝ) := 𝔼 x, |f x|

omit [AddCommGroup G] in
lemma l1 {y : G → ℝ} {R C : ℝ} (hr : 0 ≤ R)
    (h : ∀ g ∈ Cube G R, |pair g y| ≤ C) :
    R*mass y ≤ C := by
  let v : G → ℝ := fun x => if 0 ≤ y x then R else -R
  have hv : v ∈ Cube G R := by
    refine cube.mpr fun x => ?_
    simp only [v]
    split <;> simp [abs_of_nonneg hr]
  have e : R*mass y = pair v y := by
    rw [mass,mul_expect,pair]
    refine expect_congr rfl ?_
    intro x _
    by_cases b : 0 ≤ y x
    · simp [v,b,abs_of_nonneg b]
    simp [v,b,abs_of_neg (not_le.mp b)]
  exact e.le.trans ((le_abs_self _).trans (h _ hv))

lemma clip_shift [Nonempty ι] {a : ι → G} {R U b : ℝ} {f : G → ℝ}
    (hr : 0 ≤ R) (hu : 0 < U) (hb : 0 ≤ b) (p : Tests (shift a) f R U b) :
    ∃ y ∈ Cube G R, size y ≤ U+b ∧ R*mass (shift (-a) (f-y)) ≤ U/4+b := by
  obtain ⟨h,hh,j,e⟩ := clip hr hu hb p
  refine ⟨_,cube_shift a hh,j,l1 hr ?_⟩
  intro g hg
  rw [←pair_adj]
  exact e g hg

omit [AddCommGroup G] in
lemma physical {f g : G → ℝ} {R : ℝ} (hf : f ∈ Cube G R) :
    |pair f g| ≤ R*mass g := by
  refine (abs_expect_le _ _).trans ?_
  rw [mass,mul_expect]
  apply expect_le_expect
  intro x _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (cube.mp hf x) (abs_nonneg _)


end
end Linnik2.Model

end

/- ModelWeighted -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}

def wsize (w f : G → ℝ) := 𝔼 x, w x * (f x)^2

def profit (p w f : G → ℝ) := 2 * pair p f - wsize w f

lemma wsize_nn (hw : ∀ x, 0 ≤ w x) (g : G → ℝ) : 0 ≤ wsize w g :=
  expect_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)

lemma change_profit (p w f g : G → ℝ) (t : ℝ) :
    profit p w (f+t • g) =
      profit p w f + 2*t*pair (p-w*f) g - t^2*wsize w g := by
  unfold profit pair wsize
  simp only [mul_expect,←expect_sub_distrib,←expect_add_distrib]
  refine expect_congr rfl fun x _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,smul_eq_mul]
  ring

lemma slope_nonpos (hw : ∀ x, 0 ≤ w x)
    (hm : ∀ t : ℝ, 0 < t → t ≤ 1 → profit p w (f+t • g) ≤ profit p w f) :
    pair (p-w*f) g ≤ 0 := by
  by_contra! h
  let t := min 1 (pair (p-w*f) g / (wsize w g+1))
  have hn := wsize_nn hw g
  have ht : 0 < t := by unfold t;positivity
  have hi : t*(wsize w g+1) ≤ pair (p-w*f) g :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hs := hm t ht (min_le_left ..)
  rw [change_profit] at hs
  have hj : 0 < 2*pair (p-w*f) g - t*wsize w g := by linarith only [hi,ht,h]
  linarith only [hs,mul_pos ht hj]

lemma optimal [Fintype ι] (T : (ι → ℝ) →ₗ[ℝ] (G → ℝ)) (p : G → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hr : 0 ≤ R) :
    ∃ h ∈ Cube ι R, ∀ b ∈ Cube ι R, pair (p-w*T h) (T b) ≤ pair (p-w*T h) (T h) := by
  have c : IsCompact (Cube ι R) := isCompact_Icc
  have hf : Continuous (fun h => profit p w (T h)) := by
    have hT := T.continuous_of_finiteDimensional
    simp only [profit,pair,wsize,expect_eq_sum_div_card]
    fun_prop
  obtain ⟨h,hh,m⟩ := c.exists_isMaxOn ⟨0,cube_zero hr⟩ hf.continuousOn
  refine ⟨h,hh,?_⟩
  intro b hb
  have z : pair (p-w*T h) (T b-T h) ≤ 0 := by
    apply slope_nonpos hw
    intro t ht ht'
    have j : h + t • (b-h) ∈ Cube ι R := by
      refine cube.mpr ?_
      intro i
      have k := abs_le.mp (cube.mp hh i)
      have l := abs_le.mp (cube.mp hb i)
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      exact abs_le.mpr ⟨by nlinarith [k.1,l.1],by nlinarith [k.2,l.2]⟩
    have q : profit p w (T (h + t • (b-h))) ≤ profit p w (T h) := m j
    rwa [map_add,map_smul,map_sub] at q
  simp only [pair,Pi.sub_apply,mul_sub,expect_sub_distrib] at z ⊢
  exact sub_nonpos.mp z


end
end Linnik2.Model

end

/- ModelDye -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}

lemma balance (p w f : G → ℝ) : 2*pair (p-w*f) f + wsize w f = profit p w f := by
  rw [profit,pair_sub]
  have h : pair (w*f) f = wsize w f := by
    simp only [pair,wsize,Pi.mul_apply,sq,mul_assoc]
  rw [h]
  ring

theorem dye [Fintype ι] (T : (ι → ℝ) →ₗ[ℝ] (G → ℝ)) (hw : ∀ x, 0 ≤ w x)
    (hr : 0 ≤ R) (hp : ∀ h ∈ Cube ι R, profit p w (T h) ≤ U) :
    ∃ h ∈ Cube ι R, ∀ b ∈ Cube ι R, 2*pair (p-w*T h) (T b) + wsize w (T h) ≤ U := by
  obtain ⟨h,hh,hh'⟩ := optimal T p hw hr
  exact ⟨h,hh,fun b hb => (add_le_add_left
    (mul_le_mul_of_nonneg_left (hh' b hb) zero_le_two) _).trans
    ((balance _ _ _).le.trans (hp h hh))⟩

variable {J : Type*} [Fintype J] [Fintype ι] [AddCommGroup G]
variable {a : J → ι → G}

omit [Fintype G] in
def bundleShift (a : J → ι → G) : (J × G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun u x := ∑ i, shift (a i) (fun y => u (i,y)) x
  map_add' u v := by
    funext x
    simp only [shift_at,Pi.add_apply,expect_add_distrib,sum_add_distrib]
  map_smul' t u := by
    funext x
    simp only [shift_at,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,mul_expect]

lemma bundle_adj (a : J → ι → G) (f : G → ℝ) (u : J × G → ℝ) :
    pair f (bundleShift a u) =
      ∑ i, pair (fun y => u (i,y)) (shift (-(a i)) f) := by
  simp_rw [←pair_adj]
  change (𝔼 x, f x * (∑ i, shift (a i) (fun y => u (i,y)) x)) = _
  simp only [mul_sum,expect_sum_comm,pair]


end
end Linnik2.Model

end

/- ModelBalance -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable {J : Type*} [Fintype J] [Fintype ι] [AddCommGroup G]
variable {a : J → ι → G}

lemma simultaneous_sign (hr : 0 ≤ R) (a : J → ι → G) (f : G → ℝ) :
    ∃ b ∈ Cube (J × G) R, pair f (bundleShift a b) = R*∑ i, mass (shift (-(a i)) f) := by
  let g (i : J) := shift (-(a i)) f
  let b (z : J × G) := if 0 ≤ g z.1 z.2 then R else -R
  refine ⟨b,cube.mpr (fun z => ?_),?_⟩
  · unfold b
    split <;> simp [abs_of_nonneg hr]
  rw [bundle_adj,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pair,mass,mul_expect]
  apply expect_congr rfl
  intro x _
  change (if 0 ≤ g i x then R else -R)*g i x = R*|g i x|
  split
  · next h => rw [abs_of_nonneg h]
  next h => rw [abs_of_neg (not_le.mp h),neg_mul,mul_neg]

theorem balanced (hw : ∀ x, 0 ≤ w x) (hr : 0 ≤ R)
    (hp : ∀ h ∈ Cube (J × G) R, profit p w (bundleShift a h) ≤ U) :
    ∃ h ∈ Cube (J × G) R,
    2 * R * (∑ i, mass (shift (-(a i)) (p-w*bundleShift a h))) +
      wsize w (bundleShift a h) ≤ U := by
  obtain ⟨h,hh,hh'⟩ := dye (bundleShift a) hw hr hp
  obtain ⟨b,hb,he⟩ := simultaneous_sign hr a (p-w*bundleShift a h)
  exact ⟨h,hh,by rw [mul_assoc,←he];exact hh' b hb⟩


end
end Linnik2.Model

end
