import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U08
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger009 for the common LinnikFiveUnconditional environment.

/- MassMirror -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

def mirror (B l r : ℝ) := primes l r ∪ primes (B-r) (B-l)

lemma primes_sep {l r s t : ℝ} (h : r ≤ s) : Disjoint (primes l r) (primes s t) := by
  rw [disjoint_left]
  intro n hn hm
  exact not_lt_of_ge ((in_primes.mp hn).2.2.trans h) (in_primes.mp hm).2.1

lemma mirror_sep {B l r s t : ℝ} (h : r ≤ s) (ht : 2*t ≤ B) :
    Disjoint (mirror B l r) (mirror B s t) := by
  unfold mirror
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  by_cases he : s ≤ t
  · exact ⟨⟨primes_sep h,primes_sep (by linarith)⟩,
      ⟨(primes_sep (by linarith)).symm,(primes_sep (by linarith)).symm⟩⟩
  have empty (x y : ℝ) (hxy : y ≤ x) : primes x y = ∅ := by
    ext n
    simp only [in_primes,notMem_empty,iff_false]
    rintro ⟨_,a,b⟩
    linarith
  simp only [empty s t (by linarith),empty (B-t) (B-s) (by linarith),disjoint_empty_right,and_self]

/-- A finite prime set whose logarithms have approximately symmetric distribution. -/
structure EvenMass (P : Finset ℕ) (B L D : ℝ) : Prop where
  pos : 0 ≤ D
  primes : ∀ p ∈ P, Nat.Prime p
  upper : ∀ p ∈ P, log p ≤ B
  size : |flow P - L| ≤ D
  symm : ∀ s, |cut P s + cut P (B-s) - flow P| ≤ D

theorem Distribution.mirror_mass {C B l r : ℝ} (H : Distribution C)
    (hl : 0 ≤ l) (h : l ≤ r) (hr : 2*r ≤ B) :
    EvenMass (mirror B l r) B (2*(r-l)) (6*C) := by
  have hd : Disjoint (primes l r) (primes (B-r) (B-l)) := primes_sep (by linarith)
  have hw : |flow (mirror B l r) - 2*(r-l)| ≤ 2*C := by
    unfold mirror flow
    rw [sum_union hd,abs_le]
    have a := abs_le.mp (H.err hl h)
    have b := abs_le.mp (H.err (by linarith : 0 ≤ B-r) (by linarith : B-r ≤ B-l))
    unfold flow at a b
    constructor <;> linarith
  refine ⟨by linarith [H.pos],?_,?_,hw.trans (by linarith [H.pos]),?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp|hp <;> exact (in_primes.mp hp).1
  · intro p hp
    rcases mem_union.mp hp with hp|hp <;> linarith [(in_primes.mp hp).2.2]
  intro s
  have a := abs_le.mp (H.flip hl h (by linarith : r ≤ B) s)
  have b := abs_le.mp (H.flip hl h (by linarith : r ≤ B) (B-s))
  rw [sub_sub_cancel] at b
  unfold mirror at *
  rw [cut_union hd,cut_union hd,abs_le]
  constructor <;> linarith only [a,b,abs_le.mp hw]


end
end Linnik2.Skew.Band

end

/- MassPairs -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

variable {P Q : Finset ℕ} {B L D M E : ℝ}

theorem EvenMass.union (hP : EvenMass P B L D) (hQ : EvenMass Q B M E) (hd : Disjoint P Q) :
    EvenMass (P∪Q) B (L+M) (D+E) := by
  have hu : flow (P∪Q) = flow P + flow Q := sum_union hd
  refine ⟨add_nonneg hP.pos hQ.pos,?_,?_,?_,?_⟩
  · intro p hp
    exact (mem_union.mp hp).elim (hP.primes p) (hQ.primes p)
  · intro p hp
    exact (mem_union.mp hp).elim (hP.upper p) (hQ.upper p)
  · rw [hu,abs_le]
    constructor <;> linarith [abs_le.mp hP.size,abs_le.mp hQ.size]
  intro s
  rw [hu,cut_union hd,cut_union hd,abs_le]
  constructor <;> linarith [abs_le.mp (hP.symm s),abs_le.mp (hQ.symm s)]

theorem sq_le_cuts (P : Finset ℕ) :
    (flow P)^2 ≤ 2*∑ p ∈ P, atom p * cut P (log p) := by
  unfold cut flow
  rw [sq,sum_mul_sum,two_mul]
  simp_rw [sum_filter,mul_sum]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rcases le_total (log p) (log q) with h|h
  · rw [ite_eq_left h,mul_comm (atom q)]
    refine le_add_of_nonneg_left (mul_nonneg (atom_nonneg _) ?_)
    split
    · exact atom_nonneg _
    · exact le_rfl
  · rw [ite_eq_left h]
    refine le_add_of_nonneg_right (mul_nonneg (atom_nonneg _) ?_)
    split
    · exact atom_nonneg _
    · exact le_rfl

theorem EvenMass.off (h : EvenMass P B L D) :
    (∑ p ∈ P, atom p * cut P (B-log p)) ≤ flow P ^ 2 / 2 + D * flow P := by
  have hs : (∑ p ∈ P, atom p * cut P (B-log p)) ≤
      ∑ p ∈ P, atom p * (flow P + D - cut P (log p)) :=
    sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      (by linarith only [(abs_le.mp (h.symm (log p))).2]) (atom_nonneg _)
  simp_rw [mul_sub] at hs
  rw [sum_sub_distrib,← sum_mul] at hs
  have he : (∑ p ∈ P, atom p) = flow P := rfl
  rw [he] at hs
  linarith only [hs,sq_le_cuts P]


end
end Linnik2.Skew.Band

end

/- MassIntegral -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

open MeasureTheory

theorem cut_integral (P : Finset ℕ) {B : ℝ} (hB : 0 ≤ B) (hu : ∀ p ∈ P, log p ≤ B) :
    (∫ s in (0:ℝ)..B, cut P (B-s)) = B * flow P - ∑ p ∈ P, log p * atom p := by
  let f := fun p : ℕ => Set.indicator {s : ℝ | s ≤ B-log p} (fun _ => atom p)
  have he : (fun s => cut P (B-s)) = (fun s => ∑ p ∈ P, f p s) := by
    funext s
    rw [cut,flow,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : log p ≤ B-s
    · rw [ite_eq_left h]
      exact (Set.indicator_of_mem (show s ∈ {s : ℝ | s ≤ B-log p} from
        by change s ≤ _; linarith) (fun _ => atom p)).symm
    · rw [ite_eq_right h]
      exact (Set.indicator_of_notMem (show s ∉ {s : ℝ | s ≤ B-log p} from
        by change ¬s ≤ _; linarith) (fun _ => atom p)).symm
  have hi (p) : IntervalIntegrable (f p) volume 0 B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB]
    exact (integrableOn_const (by simp : volume (Set.Ioc (0:ℝ) B) ≠ ⊤)).indicator measurableSet_Iic
  rw [show (∫ s in (0:ℝ)..B, cut P (B-s)) = (∫ s in (0:ℝ)..B, ∑ p ∈ P, f p s)
        by rw [he] ]
  rw [intervalIntegral.integral_finsetSum (fun p _ => hi p)]
  unfold flow
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hm : B-log p ∈ Set.Icc (0:ℝ) B :=
    ⟨sub_nonneg.mpr (hu p hp),sub_le_self _ (log_natCast_nonneg _)⟩
  unfold f
  rw [intervalIntegral.integral_indicator hm,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,sub_mul]


end
end Linnik2.Skew.Band

end

/- MassDiagonal -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

open MeasureTheory

theorem EvenMass.diag {P : Finset ℕ} {B L D : ℝ} (h : EvenMass P B L D) (hB : 0 ≤ B) :
    (∑ p ∈ P, log p * atom p) ≤ B * (flow P + D) / 2 := by
  have hf : IntervalIntegrable (cut P) volume 0 B :=
    (cut_mono P).intervalIntegrable
  have hg : IntervalIntegrable (fun s => cut P (B-s)) volume 0 B :=
    ((cut_mono P).comp_antitone (show Antitone (fun s : ℝ => B-s)
      from fun _ _ he => sub_le_sub_left he _)).intervalIntegrable
  have hu : (∫ _ in (0:ℝ)..B, (flow P - D)) ≤
      ∫ s in (0:ℝ)..B, cut P s + cut P (B-s) :=
    intervalIntegral.integral_mono_on hB intervalIntegrable_const (hf.add hg)
      (fun s _ => by linarith only [(abs_le.mp (h.symm s)).1])
  have he : (∫ s in (0:ℝ)..B, cut P (B-s)) = ∫ s in (0:ℝ)..B, cut P s := by
    rw [intervalIntegral.integral_comp_sub_left (cut P),sub_self,sub_zero]
  rw [intervalIntegral.integral_const, sub_zero,smul_eq_mul,
    intervalIntegral.integral_add hf hg,← he,cut_integral P hB h.upper] at hu
  linarith only [hu]

theorem EvenMass.quadratic {P : Finset ℕ} {B L D : ℝ} (h : EvenMass P B L D)
    (hB : 0 ≤ B) :
    (∑ p ∈ P, log p * atom p) + (∑ p ∈ P, atom p * cut P (B-log p)) ≤
      (L*(B+L) + 2*D*(B+2*L) + 3*D^2) / 2 := by
  have he : flow P ≤ L+D := by linarith only [(abs_le.mp h.size).2]
  have hd := h.pos
  have hw := flow_nonneg P
  have hs : (flow P)^2 ≤ (L+D)^2 := by gcongr
  have hx := mul_le_mul_of_nonneg_left he hd
  have hy := mul_le_mul_of_nonneg_left he hB
  linarith only [h.diag hB,h.off,hs,hx,hy]


end
end Linnik2.Skew.Band

end

/- MassDouble -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

theorem square_score (P : Finset ℕ) (u v : ℝ) :
    weighted u v (fun n => score P n ^ 2) =
      ∑ p ∈ P, ∑ q ∈ P, mark p * mark q * bulk u v (p.lcm q) := by
  unfold weighted score
  simp only [sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [bulk,multiples,sum_filter,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : p ∣ n <;> by_cases g : q ∣ n <;> simp [Nat.lcm_dvd_iff,h,g,mul_comm]

lemma bulk_zero {u v : ℝ} (hu : 0 < u) {k : ℕ} (hk : v < (k:ℝ)) : bulk u v k = 0 := by
  refine sum_eq_zero fun n hn => ?_
  obtain ⟨h,hd⟩ := mem_filter.mp hn
  obtain ⟨hl,hr⟩ := (in_win hu.le).mp h
  have hp : 0 < n := by exact_mod_cast hu.trans hl
  have hp' : (k:ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd hp hd
  exact False.elim ((hp'.trans hr).not_gt hk)

theorem Harmonic.double {C u B : ℝ} (H : Harmonic C) (hu : 0 < u) (hv : u ≤ exp B)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    mark p * mark q * bulk u (exp B) (p.lcm q) ≤
    ((if p = q then log p * atom p else 0) +
      atom p * (if log q ≤ B-log p then atom q else 0)) *
        (log (exp B/u) + 2*C) := by
  have hz : 0 ≤ log (exp B/u) + 2*C := by
    linarith [H.pos,log_nonneg ((one_le_div hu).mpr hv)]
  have hs : 0 ≤ atom p * (if log q ≤ B-log p then atom q else 0) :=
    mul_nonneg (atom_nonneg p) (by split; exact atom_nonneg _; exact le_rfl)
  have h0 := mul_nonneg (mark_nonneg p) (mark_nonneg q)
  by_cases he : p = q
  · subst q
    rw [ite_eq_left rfl,Nat.lcm_self]
    refine (mul_le_mul_of_nonneg_left (H.bulk_upper hu hv hp.pos) h0).trans ?_
    rw [← mul_assoc,mul_assoc (mark p) (mark p),mark_mul hp]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (mark_le hp)
      (atom_nonneg p)).trans (le_add_of_nonneg_right hs)) hz
  rw [ite_eq_right he,zero_add,((Nat.coprime_primes hp hq).mpr he).lcm_eq_mul]
  have hpm := Nat.mul_pos hp.pos hq.pos
  by_cases h : log q ≤ B-log p
  · rw [ite_eq_left h]
    refine (mul_le_mul_of_nonneg_left (H.bulk_upper hu hv hpm) h0).trans_eq ?_
    rw [mu_mul ((Nat.coprime_primes hp hq).mpr he),← mark_mul hp,← mark_mul hq]
    ring
  · have hh : exp B < ↑(p*q:ℕ) := by
      rw [← lt_log_iff_exp_lt (by positivity : (0:ℝ) < (p*q:ℕ)),Nat.cast_mul,
        log_mul (by exact_mod_cast hp.pos.ne') (by exact_mod_cast hq.pos.ne')]
      linarith
    rw [bulk_zero hu hh,mul_zero]
    exact mul_nonneg hs hz


end
end Linnik2.Skew.Band

end

/- MassSecond -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

variable {C u B L D : ℝ} {P : Finset ℕ}

theorem Harmonic.pair_sum (H : Harmonic C) (hu : 0 < u) (hv : u ≤ exp B)
    (hp : ∀ p ∈ P, Nat.Prime p) :
    weighted u (exp B) (fun n => score P n ^ 2) ≤
      ((∑ p ∈ P, log p * atom p) + ∑ p ∈ P, atom p * cut P (B-log p)) *
        (log (exp B/u) + 2*C) := by
  rw [square_score,← sum_add_distrib,sum_mul]
  refine sum_le_sum fun p he => ?_
  refine (sum_le_sum fun q hq => H.double hu hv (hp p he) (hp q hq)).trans_eq ?_
  rw [← sum_mul,sum_add_distrib,← mul_sum,cut,flow,sum_filter,sum_ite_eq,ite_eq_left he]

theorem Harmonic.second (H : Harmonic C) (hu : 0 < u) (hv : u ≤ exp B)
    (hB : 0 ≤ B) (h : EvenMass P B L D) :
    weighted u (exp B) (fun n => score P n ^ 2) ≤
      ((L*(B+L) + 2*D*(B+2*L) + 3*D^2) / 2) * (log (exp B/u) + 2*C) := by
  refine (H.pair_sum hu hv h.primes).trans (mul_le_mul_of_nonneg_right (h.quadratic hB) ?_)
  linarith only [H.pos,log_nonneg ((one_le_div hu).mpr hv)]


end
end Linnik2.Skew.Band

end

/- MassGain -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

def profit (P : Finset ℕ) (s : ℝ) (n : ℕ) := 2*(s*score P n) - (s*score P n)^2

def earning (b δ T : ℝ) (f : ℕ → ℝ) :=
  weighted (exp ((b-δ)*T)) (exp (b*T)) f / T

def firstLoss (C δ t : ℝ) := δ - 2*C*t - t*(δ+2*C*t)

def lower (b δ l s C D t : ℝ) :=
  2*s*(l-D*t) * firstLoss C δ t -
    s^2 * ((l*(b+l)+2*(D*t)*(b+2*l)+3*(D*t)^2)/2) * (δ+2*C*t)

theorem weighted_profit (P : Finset ℕ) (u v s : ℝ) :
    weighted u v (profit P s) =
      (2*s)*weighted u v (score P) - s^2*weighted u v (fun n => score P n^2) := by
  unfold weighted profit
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  ring

variable {b δ l s C D T : ℝ} {P : Finset ℕ}

theorem principal (H : Harmonic C) (hb : 0 ≤ b) (hd : 0 ≤ δ)
    (hs : 0 ≤ s) (ht : 0 < T) (hpos : 0 ≤ firstLoss C δ T⁻¹)
    (h : EvenMass P (b*T) (l*T) D)
    (hp : ∀ p ∈ P, (p:ℝ) ≤ exp ((b-δ)*T) ∧ mu p ≤ T⁻¹) :
    lower b δ l s C D T⁻¹ ≤ earning b δ T (profit P (s/T)) := by
  have hu : 0 < exp ((b-δ)*T) := exp_pos _
  have hv : exp ((b-δ)*T) ≤ exp (b*T) := exp_monotone (by nlinarith)
  have he : log (exp (b*T) / exp ((b-δ)*T)) = δ*T := by
    rw [log_div (by positivity) (by positivity),log_exp,log_exp]
    ring
  have h₁ := H.first hu hv (fun p he => ⟨h.primes p he,hp p he⟩)
  have h₂ := H.second hu hv (mul_nonneg hb ht.le) h
  rw [he] at h₁ h₂
  have hcost : 0 ≤ δ*T - 2*C - T⁻¹*(δ*T+2*C) := by
    refine (mul_nonneg hpos ht.le).trans_eq ?_
    unfold firstLoss
    field_simp
  have h₃ := (mul_le_mul_of_nonneg_right
    (show l*T-D ≤ flow P by linarith only [(abs_le.mp h.size).1]) hcost).trans h₁
  rw [earning,weighted_profit]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left h₃ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))) ht.le)
  exact le_of_eq (by unfold lower firstLoss; field_simp)


end
end Linnik2.Skew.Band

end

/- MassLimit -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

variable {b δ l T : ℝ}

lemma small_mu {p : ℕ} (hp : p.Prime) (ht : 40000 ≤ T) (hh : 0.01*T ≤ log p) :
    mu p ≤ T⁻¹ := by
  have ht0 : 0 < T := by linarith
  have he : T+1 ≤ (p:ℝ) := by
    calc
      _ ≤ (0.005*T+1)^2 := by nlinarith
      _ ≤ (exp (0.005*T))^2 := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
      _ = exp (0.01*T) := by rw [sq,← exp_add]; congr 1; ring
      _ ≤ _ := (le_log_iff_exp_le (by exact_mod_cast hp.pos : 0 < (p:ℝ))).mp hh
  rw [mu_prime hp]
  exact one_div_le_one_div_of_le ht0 (by linarith) |>.trans_eq (one_div _)

def slope (b l : ℝ) := 2/(b+l)

theorem lower_limit {C D : ℝ} (hb : 0 < b) (hl : 0 ≤ l) :
    Tendsto (fun T : ℝ => lower b δ l (slope b l) C D T⁻¹) atTop (𝓝 (δ * (2*l/(b+l)))) := by
  have hc : Continuous (lower b δ l (slope b l) C D) := by
    unfold lower firstLoss
    fun_prop
  have hx : lower b δ l (slope b l) C D 0 = δ * (2*l/(b+l)) := by
    unfold lower firstLoss slope
    have hh : 0 < b+l := by positivity
    field_simp
    ring
  rw [← hx]
  exact hc.continuousAt.tendsto.comp tendsto_inv_atTop_zero

theorem loss_pos (C : ℝ) (hd : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, 0 ≤ firstLoss C δ T⁻¹ := by
  have hc : Continuous (firstLoss C δ) := by unfold firstLoss; fun_prop
  have ht : Tendsto (fun T : ℝ => firstLoss C δ T⁻¹) atTop (𝓝 (firstLoss C δ 0)) :=
    hc.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  exact ht.eventually (Ici_mem_nhds (by simpa [firstLoss] using hd))

theorem Harmonic.earning_lower {C D ε : ℝ} (H : Harmonic C)
    (hb : 0 < b) (hl : 0 ≤ l) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ {P : Finset ℕ}, EvenMass P (b*T) (l*T) D →
      (∀ p ∈ P, 0.01*T ≤ log p ∧ log p ≤ (b-δ)*T) →
      δ * (2*l/(b+l)) - ε ≤ earning b δ T (profit P (slope b l / T)) := by
  have ht := lower_limit (δ:=δ) (C:=C) (D:=D) hb hl
  filter_upwards [eventually_ge_atTop 40000,loss_pos C hd,ht.eventually
    (Ici_mem_nhds (sub_lt_self _ he))] with T hT he₁ he₂
  intro P hP hp
  refine le_trans he₂ (principal H hb.le hd.le (by unfold slope; positivity)
    (by linarith) he₁ hP ?_)
  intro p hm
  have hp' := hP.primes p hm
  exact ⟨(log_le_iff_le_exp (by exact_mod_cast hp'.pos : 0 < (p:ℝ))).mp (hp _ hm).2,
    small_mu hp' hT (hp _ hm).1⟩


end
end Linnik2.Skew.Band

end

/- MassSelected -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

def chosen (j : ℕ) (T : ℝ) :=
  mirror (size (b j)*T) (size (x j)*T) (size (y j)*T) ∪
    mirror (size (b j)*T) (size (z j)*T) (size (w j)*T)

lemma size_nonneg (n : ℕ) : 0 ≤ size n := by unfold size; positivity

lemma size_mono : Monotone size := by
  intro i k h
  unfold size
  gcongr

lemma size_width {j : ℕ} (hj : j < 75) :
    size (width j) = 2*((size (y j)-size (x j))+(size (w j)-size (z j))) := by
  obtain ⟨_,h₁,_,h₂,_⟩ := row j hj
  simp only [size,width,Nat.cast_mul,Nat.cast_add,Nat.cast_sub h₁.le,Nat.cast_sub h₂.le]
  push_cast
  ring

theorem constraints {j : ℕ} (hj : j < 75) :
    0.015 ≤ size (x j) ∧ size (x j) ≤ size (y j) ∧ size (y j) ≤ size (z j) ∧
    size (z j) ≤ size (w j) ∧ 2*size (w j) ≤ size (b j) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,_⟩ := row j hj
  refine ⟨?_,size_mono h₁.le,size_mono h₂,size_mono h₃.le,?_⟩
  · exact le_trans (by norm_num [size] : (0.015:ℝ) ≤ size 15000) (size_mono h₀)
  · unfold size
    rify at h₄
    linarith

theorem Distribution.chosen_mass {C T : ℝ} (H : Distribution C) (hT : 0 < T)
    {j : ℕ} (hj : j < 75) :
    EvenMass (chosen j T) (size (b j)*T) (size (width j)*T) (12*C) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := constraints hj
  have hd := mul_le_mul_of_nonneg_right h₄ hT.le
  have hv := mul_le_mul_of_nonneg_right h₃ hT.le
  have hw := mul_le_mul_of_nonneg_right h₂ hT.le
  have hu := mul_le_mul_of_nonneg_right h₁ hT.le
  have f := H.mirror_mass (mul_nonneg (size_nonneg _) hT.le) hu
    (by linarith : 2*(size (y j)*T) ≤ size (b j)*T)
  have g := H.mirror_mass (mul_nonneg (size_nonneg _) hT.le) hv
    (by linarith : 2*(size (w j)*T) ≤ size (b j)*T)
  have e := f.union g (mirror_sep hw (by linarith))
  rw [size_width hj,show (12:ℝ)*C = 6*C+6*C by ring, show
    2*((size (y j)-size (x j))+(size (w j)-size (z j)))*T =
      2*(size (y j)*T-size (x j)*T)+2*(size (w j)*T-size (z j)*T) by ring]
  exact e


end
end Linnik2.Skew.Band

end

/- MassRealized -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

lemma mirror_range {B l r : ℝ} (hr : 2*r ≤ B) {p : ℕ} (hp : p ∈ mirror B l r) :
    l ≤ log p ∧ log p ≤ B-l := by
  rcases mem_union.mp hp with he|he <;>
    obtain ⟨_,a,b⟩ := in_primes.mp he <;> constructor <;> linarith

theorem chosen_size {j : ℕ} (hj : j < 75) {T : ℝ} (hT : 0 < T) {p : ℕ} (hp : p ∈ chosen j T) :
    0.01*T ≤ log p ∧ log p ≤ (size (b j) - size 500)*T := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := constraints hj
  have h := mul_le_mul_of_nonneg_right h₄ hT.le
  have v := mul_le_mul_of_nonneg_right h₃ hT.le
  have hmid := mul_le_mul_of_nonneg_right h₂ hT.le
  have u := mul_le_mul_of_nonneg_right h₁ hT.le
  have m := mul_le_mul_of_nonneg_right h₀ hT.le
  rw [show size 500 = 0.0005 by norm_num [size] ]
  rcases mem_union.mp hp with e|e
  · have he := mirror_range (by linarith only [h,v,hmid] : 2*(size (y j)*T) ≤ size (b j)*T) e
    constructor <;> linarith only [he,hT,m,u,v,hmid,h]
  · have he := mirror_range (by linarith only [h,v,hmid] : 2*(size (w j)*T) ≤ size (b j)*T) e
    constructor <;> linarith only [he,hT,m,u,v,hmid,h]

def bandProfit (j : ℕ) (T : ℝ) :=
  profit (chosen j T) (slope (size (b j)) (size (width j)) / T)

def bandGain (j : ℕ) (T : ℝ) :=
  earning (size (b j)) (size 500) T (bandProfit j T)

theorem band_lower {j : ℕ} (hj : j < 75) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, size 500 * credit j - ε ≤ bandGain j T := by
  obtain ⟨C,hC⟩ := harmonic_exists
  obtain ⟨D,hD⟩ := distribution_exists
  have hb : 0 < size (b j) := by unfold size b; positivity
  have hs : 0 < size 500 := by norm_num [size]
  have h := hC.earning_lower (D:=12*D) hb (size_nonneg (width j)) hs he
  filter_upwards [h,eventually_gt_atTop 0] with T ht hT
  exact ht (hD.chosen_mass hT hj) (fun _ hp => chosen_size hj hT hp)


end
end Linnik2.Skew.Band

end

/- MassTotal -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

def baseGain (T : ℝ) := mass (exp (size 437300*T)) / T
def totalGain (T : ℝ) := baseGain T + ∑ j ∈ range 75, bandGain j T

lemma base_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, size 437300 - ε ≤ baseGain T := by
  obtain ⟨C,hC⟩ := harmonic_exists
  filter_upwards [eventually_ge_atTop (C/ε),eventually_gt_atTop (0:ℝ)] with T h hT
  have hx := hC.err (one_le_exp_iff.mpr (mul_nonneg (size_nonneg 437300) hT.le))
  rw [log_exp] at hx
  rw [baseGain,le_div_iff₀ hT]
  linarith only [(abs_le.mp hx).1,(div_le_iff₀ he).mp h]

theorem total_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, level - ε ≤ totalGain T := by
  have hx : 0 < ε/76 := by positivity
  have hall : ∀ᶠ T : ℝ in atTop, ∀ j ∈ range 75, size 500 * credit j - ε/76 ≤ bandGain j T :=
    (eventually_all_finset _).mpr fun _ hj => band_lower (mem_range.mp hj) hx
  filter_upwards [hall,base_lower hx] with T ht hb
  have hh := sum_le_sum ht
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hh
  push_cast at hh
  unfold level totalGain
  linarith only [hh,hb]

theorem lower_concrete : ∀ᶠ T : ℝ in atTop, 0.46432 ≤ totalGain T := by
  filter_upwards [total_lower (by norm_num : (0:ℝ) < 0.000007442)] with T h
  linarith only [level_lower,h]


end
end Linnik2.Skew.Band

end

/- MassRegion -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

def inner (j : ℕ) (t : ℝ) := (size (x j) ≤ t ∧ t ≤ size (y j)) ∨
    (size (z j) ≤ t ∧ t ≤ size (w j))

lemma size_d (j : ℕ) : size (d j) = size (b j) + size a := by
  simp only [d,size,Nat.cast_add,add_div]

lemma top (hj : j < 75) : size (b j) ≤ 0.4748 := by
  have h : b j ≤ 474800 := by unfold b; omega
  exact (size_mono h).trans (by norm_num [size])

lemma inside (ht : 0 < t) {p : ℕ} (hp : p ∈ chosen j t) :
    p.Prime ∧ (inner j (log p/t) ∨ inner j (size (b j)-log p/t)) := by
  rcases mem_union.mp hp with e|e <;> rcases mem_union.mp e with e|e <;>
    obtain ⟨hp,hl,hr⟩ := in_primes.mp e <;> refine ⟨hp,?_⟩
  · exact Or.inl (.inl ⟨(le_div_iff₀ ht).mpr hl.le,(div_le_iff₀ ht).mpr hr⟩)
  · right; left
    rw [le_sub_comm,sub_le_comm,div_le_iff₀ ht,le_div_iff₀ ht]
    constructor <;> linarith
  · exact Or.inl (.inr ⟨(le_div_iff₀ ht).mpr hl.le,(div_le_iff₀ ht).mpr hr⟩)
  · right; right
    rw [le_sub_comm,sub_le_comm,div_le_iff₀ ht,le_div_iff₀ ht]
    constructor <;> linarith

lemma offer_small (hj : j < 75) (hX : 1 ≤ X) (hh : h ≠ 0)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ))
    (hs : (size (x j)+size a ≤ l ∧ l ≤ size (y j)+size a) ∨
      (size (z j) ≤ l ∧ l ≤ size (w j))) (hd : l + r = size (d j))
    (hR : (R:ℝ) ≤ (X:ℝ)^(l+0.00001)) (hS : (S:ℝ) ≤ (X:ℝ)^(r+0.00001)) :
    High.Admits X h (R*S) R S := by
  obtain ⟨hp,hw,hl,hu,_⟩ := sizes hj hs
  have e := admissible hj hX hh ha hp (show 0 ≤ r by linarith) hd (by linarith) hl hu hS hR
  rw [mul_comm] at e
  exact Or.symm e


end
end Linnik2.Skew.Band

end

/- MassOffer -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

lemma enlarge (hX : 1 ≤ X) (hR : (R:ℝ) ≤ (X:ℝ)^(l+0.00001))
    (hA : (A:ℝ) ≤ (X:ℝ)^size a) :
    ((R*A:ℕ):ℝ) ≤ (X:ℝ)^(l+size a+0.00001) := by
  rw [Nat.cast_mul,add_right_comm,Real.rpow_add (by positivity)]
  exact mul_le_mul hR hA (by positivity) (by positivity)

lemma offer (hj : j < 75) (hX : 1 ≤ X) (hh : h ≠ 0)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ))
    (hs : inner j l) (hd : l + r = size (b j))
    (hR : (R:ℝ) ≤ (X:ℝ)^(l+0.00001)) (hS : (S:ℝ) ≤ (X:ℝ)^(r+0.00001))
    (hA : (A:ℝ) ≤ (X:ℝ)^size a) :
    High.Offers X h A R S := by
  rcases hs with hs|hs
  · right
    have e := offer_small hj hX hh ha
      (Or.inl ⟨add_le_add_left hs.1 (size a),add_le_add_left hs.2 (size a)⟩)
      (by rw [size_d]; linarith : l + size a + r = size (d j)) (enlarge hX hR hA) hS
    rw [mul_comm (R*A),← mul_assoc] at e
    exact Or.symm e
  · left
    rw [mul_assoc]
    exact offer_small hj hX hh ha (Or.inr hs)
      (by rw [size_d]; linarith : l + (r + size a) = size (d j)) hR (enlarge hX hS hA)

lemma offer_both (hj : j < 75) (hX : 1 ≤ X) (hh : h ≠ 0)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ))
    (hs : inner j l ∨ inner j (size (b j) - l))
    (hR : (R:ℝ) ≤ (X:ℝ)^(l+0.00001))
    (hS : (S:ℝ) ≤ (X:ℝ)^(size (b j) - l + 0.00001))
    (hA : (A:ℝ) ≤ (X:ℝ)^size a) :
    High.Offers X h A R S := by
  rcases hs with hs|hs
  · exact offer hj hX hh ha hs (by ring) hR hS hA
  · exact Or.symm (offer hj hX hh ha hs (by ring) hS hR hA)


end
end Linnik2.Skew.Band

end

/- MassRounded -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

def cutoff (t l : ℝ) := ⌊exp (l*t)⌋₊
def ceiling (t l : ℝ) := cutoff t (l + 0.000005) + 1
def cell (t : ℝ) (p : ℕ) := ⌊200000*(log p/t)⌋₊

theorem cell_close (ht : 0 < t) {p q : ℕ} (e : cell t q = cell t p) :
    log q / t ≤ log p / t + 0.000005 ∧ log p / t ≤ log q / t + 0.000005 := by
  have w (n : ℕ) : (cell t n:ℝ) ≤ 200000*(log n/t) ∧
      200000*(log n/t) < (cell t n:ℝ)+1 := by
    have ha : 0 ≤ log n := log_natCast_nonneg n
    exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  have h := w q
  rw [e] at h
  constructor <;> linarith only [h,w p]

lemma cutoff_le (t l : ℝ) : (cutoff t l:ℝ) ≤ exp (l*t) :=
  Nat.floor_le (exp_pos _).le

lemma cutoff_size (hX : 1 ≤ X) (l : ℝ) :
    (cutoff (log X) l:ℝ) ≤ (X:ℝ)^l := by
  rw [Real.rpow_def_of_pos (by positivity),mul_comm]
  exact cutoff_le _ _

theorem ceiling_bounds (ht : 200000 ≤ t) (hl : 0 ≤ l) :
    2 ≤ ceiling t l ∧ exp ((l+0.000005)*t) < (ceiling t l:ℝ) ∧
      (ceiling t l:ℝ) ≤ exp ((l+0.00001)*t) := by
  have h0 : 0 ≤ t := by linarith
  have h1 : 1 ≤ exp ((l+0.000005)*t) := one_le_exp_iff.mpr (by positivity)
  have hp : 1 ≤ cutoff t (l+0.000005) := Nat.le_floor (by simpa using h1)
  have h2 : 2 ≤ exp (0.000005*t) := by linarith [Real.add_one_le_exp (0.000005*t)]
  refine ⟨Nat.succ_le_succ hp,?_,?_⟩
  · simp only [ceiling,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  · rw [ceiling,Nat.cast_add,Nat.cast_one,
      show (l + 0.00001)*t = (l+0.000005)*t + 0.000005*t by ring,exp_add]
    have h := mul_le_mul_of_nonneg_left h2 (exp_pos ((l+0.000005)*t)).le
    linarith [cutoff_le t (l+0.000005)]

lemma ceiling_size (hX : 1 ≤ X) (ht : 200000 ≤ log X) (hl : 0 ≤ l) :
    (ceiling (log X) l:ℝ) ≤ (X:ℝ)^(l+0.00001) := by
  rw [Real.rpow_def_of_pos (by positivity),mul_comm]
  exact (ceiling_bounds ht hl).2.2


end
end Linnik2.Skew.Band

end

/- MassCell -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

theorem compartment (ht : 200000 ≤ t) {p q : ℕ} (hq : q.Prime) (hp : log p / t ≤ l)
    (e : cell t q = cell t p) :
    q < ceiling t (log p / t) ∧ cutoff t l < q * ceiling t (l - log p / t) := by
  have ht' : 0 < t := by linarith
  have hp0 := div_nonneg (log_natCast_nonneg p) ht'.le
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  obtain ⟨hr,hs⟩ := cell_close ht' e
  rw [div_le_iff₀ ht'] at hr
  rw [←sub_le_iff_le_add,le_div_iff₀ ht'] at hs
  constructor
  · have a := (exp_le_exp.mpr hr).trans_lt (ceiling_bounds ht hp0).2.1
    rw [exp_log hq0] at a
    exact_mod_cast a
  · have b := (ceiling_bounds ht (sub_nonneg.mpr hp)).2.1
    have a : (cutoff t l:ℝ) < (q:ℝ) * (ceiling t (l - log p / t):ℝ) := by
      refine (cutoff_le t l).trans_lt (lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left b hq0))
      rw [←exp_log hq0,←exp_add,exp_le_exp]
      linarith
    exact_mod_cast a

theorem short (hj : j < 75) (ht : 0 < t) {p : ℕ} (hp : p ∈ chosen j t) :
    log p / t ≤ size (b j) ∧ log p / t < 1 := by
  have he := (chosen_size hj ht hp).2
  have e : log p / t ≤ size (b j) :=
    (div_le_iff₀ ht).mpr (he.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (size_nonneg 500)) ht.le))
  exact ⟨e,lt_of_le_of_lt (e.trans (top hj)) (by norm_num)⟩

theorem few (hj : j < 75) (ht : 0 < t) :
    ((chosen j t).image (cell t)).card ≤ 200000 := by
  have he : (chosen j t).image (cell t) ⊆ range 200000 := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    have hp' := (short hj ht hp).2
    have ha : 0 ≤ log p := log_natCast_nonneg p
    rw [mem_range,cell,Nat.floor_lt (by positivity)]
    push_cast
    linarith
  simpa using card_le_card he


end
end Linnik2.Skew.Band

end

/- MassPieces -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

def smoothLength (X : ℕ) := cutoff (log X) (size a)
def upper (j X : ℕ) := cutoff (log X) (size (b j))
def below (j X : ℕ) := cutoff (log X) (size (b j)-size 500)

lemma smooth_low (ht : 200000 ≤ log X) : 2 ≤ smoothLength X := by
  refine Nat.le_floor ?_
  have ha : size a = 0.12499 := by norm_num [size,a]
  rw [ha]
  push_cast
  linarith [add_one_le_exp (0.12499*log X)]

theorem cover (hj : j < 75) (hX : 1 ≤ X) (ht : 200000 ≤ log X) (hh : h ≠ 0)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)) :
    High.Pieces X h (smoothLength X) (upper j X) (chosen j (log X)) 200000 := by
  have ht' : 0 < log X := by linarith
  refine ⟨cell (log X),few hj ht',?_⟩
  intro p hp
  have hp0 := div_nonneg (log_natCast_nonneg p) ht'.le
  have he := (short hj ht' hp).1
  have hq0 := sub_nonneg.mpr he
  obtain ⟨hpr,hi⟩ := inside ht' hp
  obtain ⟨hR,hD⟩ := compartment ht hpr he (rfl : cell (log X) p = _)
  refine ⟨ceiling (log X) (log p/log X),ceiling (log X) (size (b j)-log p/log X),
    offer_both hj hX hh ha hi (ceiling_size hX ht hp0) (ceiling_size hX ht hq0) (cutoff_size hX _),
    (ceiling_bounds ht hp0).1,(ceiling_bounds ht hq0).1,
    hD.trans_le (Nat.mul_le_mul_right _ hR.le),?_,?_⟩
  · intro q hq
    obtain ⟨e,z⟩ := mem_filter.mp hq
    have hq' := (inside ht' e).1
    exact mem_Ico.mpr ⟨hq'.pos,(compartment ht hq' he z).1⟩
  · intro q hq
    obtain ⟨e,z⟩ := mem_filter.mp hq
    exact (compartment ht (inside ht' e).1 he z).2


end
end Linnik2.Skew.Band

end

/- MassGap -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

def rowWt (X p : ℕ) := mark p / log X

def rowSeries (u : ℝ → ℝ) (j X : ℕ) :=
  sieve (chosen j (log X)) (rowWt X) (below j X) (upper j X) u (smoothLength X)

theorem row_bound (hj : j < 75) (ht : 0 < log X) {p : ℕ} (hp : p ∈ chosen j (log X)) :
    |rowWt X p| ≤ 1 := by
  rw [rowWt,abs_of_nonneg (div_nonneg (mark_nonneg p) ht.le)]
  exact (div_le_div_of_nonneg_right (mark_le (inside ht hp).1) ht.le).trans (short hj ht hp).2.le

lemma bounds (hj : j < 75) (hX : 1 ≤ X) : below j X ≤ upper j X ∧ upper j X ≤ X := by
  have ht : 0 ≤ log X := log_natCast_nonneg _
  constructor
  · exact Nat.floor_mono (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (sub_le_self _ (size_nonneg 500)) ht))
  · have h : (X:ℝ)^size (b j) ≤ X := by
      have he := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX : (1:ℝ) ≤ X)
        ((top hj).trans (by norm_num : (0.4748:ℝ) ≤ 1))
      rwa [Real.rpow_one] at he
    exact Nat.cast_le.mp ((cutoff_size hX _).trans h)

theorem row_gap {u : ℝ → ℝ} (hu : Shape u)
    (W : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, W x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {j T : ℕ} {h : ℤ},
      j < 75 → h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap W X T h (rowSeries u j X) (rowSeries u j X)‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := High.glued hu W hw
  refine ⟨(200000:ℕ)*C,by positivity,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hc,eventually_ge_atTop 1,hl.eventually_ge_atTop 200000] with X he hX ht
  change 200000 ≤ log X at ht
  have ht' : 0 < log X := by linarith
  intro j T h hj hh ha hT hm
  obtain ⟨h₁,h₂⟩ := bounds hj hX
  exact he (cover hj hX ht hh ha) (smooth_low ht) (fun _ hp => (inside ht' hp).1)
    h₁ h₂ hT hm (fun _ hp => row_bound hj ht' hp)


end
end Linnik2.Skew.Band

end

/- MassInitial -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X R S A : ℕ} {h : ℤ} {l r t : ℝ}

def firstLength (X : ℕ) := cutoff (log X) (size 437300)
def initial (u : ℝ → ℝ) (X : ℕ) :=
  tagged (pulse (Icc 1 (firstLength X)) (fun _ => 1)) u (smoothLength X)

def sharp (x : ℝ) : ℝ := if x < 1 then 1 else 0

lemma sharp_top (x : ℝ) (h : 1 ≤ x) : sharp x = 0 := by simp [sharp,h.not_gt]
lemma sharp_abs (x : ℝ) : |sharp x| ≤ 1 := by unfold sharp; split <;> norm_num

theorem initial_eq (u : ℝ → ℝ) (hR : 2 ≤ firstLength X+1) :
    initial u X = fun n : ℤ =>
      UnitHeight.mixed sharp u (firstLength X+1) (smoothLength X) n.natAbs := by
  let D := firstLength X
  have hp : Icc 1 D ⊆ Ico 1 (D+1) := fun _ hi =>
    mem_Ico.mpr ⟨(mem_Icc.mp hi).1,Nat.lt_succ_of_le (mem_Icc.mp hi).2⟩
  have eq (n : ℤ) : GBLin.ShiftDisp.Bsum (pack (D+1) (Icc 1 D) (fun _ => 1)) (D+1) n.natAbs =
      GBLin.ShiftDisp.Bsum sharp (D+1) n.natAbs := by
    unfold GBLin.ShiftDisp.Bsum
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨hq,h⟩ := mem_Icc.mp hq
    rw [pack_at hR hp hq]
    by_cases e : q ≤ D
    · have hh : 0 < log (↑(D+1:ℕ)) := log_pos (by exact_mod_cast hR : (1:ℝ) < ↑(D+1:ℕ))
      have l : log q / log (↑(D+1:ℕ)) < 1 := (div_lt_one hh).mpr
        (log_lt_log (by positivity) (by exact_mod_cast Nat.lt_succ_of_le e))
      rw [ite_eq_left (mem_Icc.mpr ⟨hq,e⟩),sharp,ite_eq_left l]
    · have ne : q ∉ Icc 1 D := fun e' => e (mem_Icc.mp e').2
      have h' : q = D+1 := by omega
      have hh : 0 < log (↑(D+1:ℕ)) := log_pos (by exact_mod_cast hR : (1:ℝ) < ↑(D+1:ℕ))
      rw [ite_eq_right ne,h',div_self hh.ne',sharp_top _ le_rfl]
  funext n
  rw [initial,tagged,UnitHeight.mixed,←eq,pack_sum hR hp]

lemma initial_range (hX : 1 ≤ X) (ht : 200000 ≤ log X) (hh : h ≠ 0)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)) :
    High.Range X h ((firstLength X+1)*smoothLength X) (firstLength X+1) (smoothLength X) := by
  have hs : size a = 0.12499 := by norm_num [size,a]
  have he : size 437300 = 0.4373 := by norm_num [size]
  have hl : smoothLength X ≤ firstLength X := Nat.floor_mono (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith : size a ≤ size 437300) (log_natCast_nonneg _)))
  have hr : firstLength X + 1 ≤ ceiling (log X) (size 437300) := Nat.succ_le_succ
    (Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith : size 437300 ≤ size 437300+0.000005) (log_natCast_nonneg _))))
  exact High.lengths hX hh (hl.trans (Nat.le_succ _)) (size_nonneg a) (by norm_num) (by norm_num)
    ((Nat.cast_le.mpr hr).trans (ceiling_size hX ht (size_nonneg 437300)))
    (cutoff_size hX _) ha (by linarith) (by linarith) (by linarith) (by linarith)


end
end Linnik2.Skew.Band

end

/- MassInitialGap -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

theorem initial_gap {u : ℝ → ℝ} (hu : Shape u)
    (W : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, W x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {h : ℤ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap W X T h (initial u X) (initial u X)‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := High.raw_shifted sharp u hu.smooth hu.compact
    sharp_top hu.top sharp_abs hu.abs W hw
  refine ⟨C,hC,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hc,eventually_ge_atTop 1,hl.eventually_ge_atTop 200000] with X he hX ht
  change 200000 ≤ log X at ht
  intro T h hh ha hT hm
  have r := initial_range hX ht hh ha
  have hs := smooth_low ht
  have e := he r hs hT (fun d hd => hm d (Icc_subset_Icc le_rfl r.left hd))
  rw [initial_eq u (hs.trans r.short)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX : (1:ℝ) ≤ X)
      (by norm_num : (0.999998:ℝ) ≤ 0.999999)) hC.le)
  simpa only [gap,Int.natAbs_natCast] using e


end
end Linnik2.Skew.Band

end

/- RowWave -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin.ShiftDisp
variable {q X : ℕ} {n : ℤ}

lemma wave_abs_one (hq : Squarefree q) (n : ℤ) : |wave q n| ≤ 1 := by
  rw [wave_factors hq,abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
  intro p hp
  have he : 2 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  unfold aloc
  split
  · norm_num
  · rw [abs_of_nonneg (by exact div_nonneg zero_le_one (by linarith))]
    exact (div_le_one (by linarith)).mpr (by linarith)

lemma wave_free (hq : Squarefree q) (hn : Nat.Coprime q n.natAbs) : wave q n = mu q := by
  rw [wave_factors hq,mu,ite_eq_left hq,shiftDispRam_totient_of_squarefree hq,←inv_eq_one_div,
    ←prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  have h : ¬ p ∣ n.natAbs := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
    (hn.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  simp [aloc,h]

theorem wave_bound (q : ℕ) (n : ℤ) : |wave q n| ≤ mu (q / q.gcd n.natAbs) := by
  by_cases hs : Squarefree q
  · let g := q.gcd n.natAbs
    have he : g*(q/g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h : Squarefree (g*(q/g)) := by rw [he]; exact hs
    have hc := Nat.coprime_of_squarefree_mul h
    obtain ⟨hg,hr⟩ := (Nat.squarefree_mul hc).mp h
    have hw := wave_mul hc
    rw [he] at hw
    rw [hw,Pi.mul_apply,wave_free hr (Nat.coprime_div_gcd_of_squarefree hs),abs_mul,
      abs_of_nonneg (mu_nonneg _)]
    exact mul_le_of_le_one_left (mu_nonneg _) (wave_abs_one hg n)
  · rw [wave_non hs,Pi.zero_apply,abs_zero]
    exact mu_nonneg _


end
end Linnik2.Skew.Band.Mean

end

/- RowPoint -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin.ShiftDisp
variable {X : ℕ} {M : Finset ℕ} {f : ℕ → ℝ} {n : ℤ}

def splitGcd (n q : ℕ) := (q.gcd n,q/q.gcd n)

lemma unsplit (n q : ℕ) : (splitGcd n q).1 * (splitGcd n q).2 = q :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

lemma split_inj (n : ℕ) : Function.Injective (splitGcd n) :=
  Function.LeftInverse.injective (g:=fun a : ℕ × ℕ => a.1*a.2) (unsplit n)

theorem pulse_abs (hs : M ⊆ Icc 1 X) (hf : ∀ q ∈ M, |f q| ≤ 1) (hn : n ≠ 0) :
    |pulse M f n| ≤ n.natAbs.divisors.card * mass X := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ n.natAbs.divisors ×ˢ Icc 1 X, mu x.2 := by
      refine sum_le_sum_of_injOn (splitGcd n.natAbs) (split_inj n.natAbs).injOn ?_ ?_
        (fun _ _ _ => mu_nonneg _)
      · intro _ he
        obtain ⟨q,hq,rfl⟩ := mem_image.mp he
        obtain ⟨h,h'⟩ := mem_Icc.mp (hs hq)
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.gcd_dvd_right _ _,Int.natAbs_ne_zero.mpr hn⟩,
          mem_Icc.mpr ⟨Nat.div_pos (Nat.gcd_le_left _ h) (Nat.gcd_pos_of_pos_left _ h),
            (Nat.div_le_self _ _).trans h'⟩⟩
      · intro q hq
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hf q hq)).trans (wave_bound q n)
    _ = _ := by simp [sum_product,mass]

lemma full_B {u : ℝ → ℝ} (hu : ∀ x, |u x| ≤ 1) (hn : n ≠ 0) (X : ℕ) :
    |Bsum u X n.natAbs| ≤ n.natAbs.divisors.card * mass X := by
  have he : Bsum u X n.natAbs =
      pulse (Icc 1 X) (fun d => u (log d / log X)) n := by
    unfold Bsum pulse wave
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact pulse_abs (Subset.refl _) (fun _ _ => hu _) hn


end
end Linnik2.Skew.Band.Mean

end

/- RowTally -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight
variable {j X d : ℕ}

theorem score_le {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (hd : 0 < d) :
    score P d ≤ log d := by
  have h : P.filter (· ∣ d) ⊆ d.primeFactors := by
    intro p e
    obtain ⟨he,hm⟩ := mem_filter.mp e
    exact Nat.mem_primeFactors.mpr ⟨hp p he,hm,hd.ne'⟩
  have he := Nat.le_of_dvd hd d.prod_primeFactors_dvd
  rw [score,←sum_filter]
  calc
    _ ≤ ∑ p ∈ P.filter (· ∣ d), log p :=
      sum_le_sum fun p e => mark_le (hp p (mem_filter.mp e).1)
    _ ≤ ∑ p ∈ d.primeFactors, log p :=
      sum_le_sum_of_subset_of_nonneg h (fun p _ _ => log_natCast_nonneg p)
    _ = log (↑(∏ p ∈ d.primeFactors, p : ℕ)) := by
      rw [Nat.cast_prod,log_prod (fun p e => Nat.cast_ne_zero.mpr
        (Nat.prime_of_mem_primeFactors e).ne_zero)]
    _ ≤ _ := log_le_log (by exact_mod_cast prod_pos fun p e =>
      (Nat.prime_of_mem_primeFactors e).pos) (Nat.cast_le.mpr he)

theorem tally_abs (hj : j < 75) (ht : 0 < log X) (hd : d ∈ Ioc (below j X) (upper j X)) :
    |tally (chosen j (log X)) (rowWt X) d| ≤ 1 := by
  have hx : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at ht)
  have hp (p) (e : p ∈ chosen j (log X)) := (inside ht e).1
  have h : 0 < d := (Nat.zero_le _).trans_lt (mem_Ioc.mp hd).1
  have he : tally (chosen j (log X)) (rowWt X) d = score (chosen j (log X)) d / log X := by
    simp only [tally,score,rowWt,sum_div]
    exact sum_congr rfl fun p _ => by split <;> simp
  rw [he,abs_of_nonneg (div_nonneg (score_nonneg _ _) ht.le),div_le_one ht]
  exact (score_le hp h).trans
    (log_le_log (by positivity) (Nat.cast_le.mpr ((mem_Ioc.mp hd).2.trans (bounds hj hx).2)))


end
end Linnik2.Skew.Band.Mean

end

/- RowDivisors -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

def tau (n : ℕ) : ℝ := n.divisors.card

lemma tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

theorem tau_mul (m n : ℕ) : tau (m*n) ≤ tau m * tau n := by
  have h : (m*n).divisors ⊆ (m.divisors ×ˢ n.divisors).image (fun p => p.1*p.2) := by
    intro d hd
    obtain ⟨h,h'⟩ := Nat.mem_divisors.mp hd
    obtain ⟨a,b,ha,hb,e⟩ := exists_dvd_and_dvd_of_dvd_mul h
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha,left_ne_zero_of_mul h'⟩,
       Nat.mem_divisors.mpr ⟨hb,right_ne_zero_of_mul h'⟩⟩,e.symm⟩
  have he := (card_le_card h).trans card_image_le
  rw [card_product] at he
  unfold tau
  exact_mod_cast he

def msum (X k : ℕ) := ∑ n ∈ Icc 1 X, tau n ^ k / n

lemma msum_le (X k : ℕ) : msum X (k+1) ≤ (msum X k)^2 := by
  have e (n : ℕ) : tau n ^ (k+1) / n = ∑ _d ∈ n.divisors, tau n ^ k / n := by
    rw [sum_const,nsmul_eq_mul,pow_succ',←mul_div_assoc]; rfl
  simp only [msum,e,sq,sum_mul_sum]
  rw [sum_sigma',←sum_product']
  let S := (Icc 1 X).sigma (fun n => n.divisors)
  let F : (Σ _n : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2,x.1/x.2)
  have hm (x) (hx : x ∈ S) : (F x).1 * (F x).2 = x.1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hx).2)
  have hi : Set.InjOn F (S:Set (Σ _n : ℕ, ℕ)) := by
    rintro ⟨n,d⟩ hn ⟨m,b⟩ hb h
    have hh := (hm _ hn).symm.trans ((congrArg (fun p : ℕ × ℕ => p.1*p.2) h).trans (hm _ hb))
    change n = m at hh
    have hg : d = b := congrArg Prod.fst h
    rw [hh,hg]
  refine sum_le_sum_of_injOn F hi ?_ ?_ ?_
  · intro _ he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hb⟩ := mem_sigma.mp hx
    obtain ⟨hn,hX⟩ := mem_Icc.mp ha
    have hd := Nat.dvd_of_mem_divisors hb
    have hp := Nat.pos_of_dvd_of_pos hd hn
    have hl := Nat.le_of_dvd hn hd
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp,hl.trans hX⟩,
      mem_Icc.mpr ⟨Nat.div_pos hl hp,(Nat.div_le_self _ _).trans hX⟩⟩
  · intro x hx
    rw [div_mul_div_comm,←mul_pow,←Nat.cast_mul,hm x hx]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nonneg _)
      ((congrArg tau (hm x hx)).symm.le.trans (tau_mul _ _)) k) (Nat.cast_nonneg _)
  · intro x _ _
    exact mul_nonneg (div_nonneg (pow_nonneg (tau_nonneg _) k) (Nat.cast_nonneg _))
      (div_nonneg (pow_nonneg (tau_nonneg _) k) (Nat.cast_nonneg _))


end
end Linnik2.Skew.Band.Mean

end

/- RowMoment -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

lemma reciprocal (X k : ℕ) : msum X k ≤ (1+log X)^(2^k) := by
  induction k with
  | zero =>
    have h := harmonic_le_one_add_log X
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa only [msum,pow_zero,one_div,pow_one] using h
  | succ k ih =>
    have h : 0 ≤ msum X k := sum_nonneg fun n _ =>
      div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _)
    rw [pow_succ,pow_mul]
    exact (msum_le X k).trans (pow_le_pow_left₀ h ih _)

theorem moment (X k : ℕ) :
    (∑ n ∈ Icc 1 X, tau n ^ k) ≤ X*(1+log X)^(2^k) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal X k) (Nat.cast_nonneg _))
  rw [msum,mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨h,h'⟩ := mem_Icc.mp hn
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h') (pow_nonneg (tau_nonneg _) _)

lemma fourth (X : ℕ) :
    (∑ n ∈ Icc 1 X, tau n ^ 4) ≤ X*(1+log X)^16 := moment X 4


end
end Linnik2.Skew.Band.Mean

end

/- RowPaired -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

def limit (X : ℕ) := ceiling (log X) 0.4748

def normalize (X : ℕ) (F : ℤ → ℝ) (n : ℤ) := F n / log X

def Controlled (R : ℕ) (F : ℤ → ℝ) : Prop :=
  ∃ (M : Finset ℕ) (f : ℕ → ℝ), M ⊆ Ico 1 R ∧ (∀ q ∈ M, |f q| ≤ 1) ∧ pulse M f = F

def Paired (X : ℕ) (V : ℤ → ℝ) : Prop :=
  ∃ F G, Controlled (limit X) F ∧ Controlled (smoothLength X) G ∧
    normalize X (F*G) = V

lemma smooth_ok (hu : Shape u) (ht : 200000 ≤ log X) :
    Controlled (smoothLength X) (fun n => Bsum u (smoothLength X) n.natAbs) := by
  let R := smoothLength X
  refine ⟨Ico 1 R,fun q => u (log q / log R),Subset.refl _,fun _ _ => hu.abs _,?_⟩
  funext n
  have hr : 2 ≤ R := smooth_low ht
  have hR : 1 < (R:ℝ) := by exact_mod_cast (show 1 < R by omega)
  have hm : Ico 1 R ⊆ Icc 1 R := Ico_subset_Icc_self
  change pulse (Ico 1 R) (fun q => u (log q / log R)) n = Bsum u R n.natAbs
  unfold Bsum pulse
  symm
  refine Eq.trans (sum_subset hm ?_).symm ?_
  · intro q hq hn
    have he : q = R := by rw [mem_Icc] at hq; rw [mem_Ico] at hn; omega
    rw [he,div_self (log_pos hR).ne',hu.top _ le_rfl,mul_zero,zero_div]
  · exact sum_congr rfl fun _ _ => by unfold wave; ring

lemma upper_lt (hj : j < 75) (ht : 200000 ≤ log X) : upper j X < limit X := by
  have h0 : 0 ≤ log X := log_natCast_nonneg _
  have he : (upper j X:ℝ) < (limit X:ℝ) := by
    refine (cutoff_le _ _).trans_lt (lt_of_le_of_lt ?_
      (ceiling_bounds ht (by norm_num : (0:ℝ) ≤ 0.4748)).2.1)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [top hj]) h0)
  exact_mod_cast he

theorem row_paired (hu : Shape u) (hj : j < 75) (ht : 200000 ≤ log X) :
    Paired X (normalize X (rowSeries u j X)) := by
  refine ⟨marked (chosen j (log X)) (rowWt X) (below j X) (upper j X),_,
    ⟨_,_,?_,fun _ h => tally_abs hj (by linarith) h,rfl⟩,smooth_ok hu ht,rfl⟩
  intro d h
  rw [mem_Ioc] at h
  exact mem_Ico.mpr ⟨by omega,h.2.trans_lt (upper_lt hj ht)⟩


end
end Linnik2.Skew.Band.Mean

end

/- RowLevel -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

def length (X : ℕ) := limit X * smoothLength X

theorem initial_paired (hu : Shape u) (ht : 200000 ≤ log X) :
    Paired X (normalize X (initial u X)) := by
  have h : firstLength X ≤ upper 0 X :=
    Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (size_mono (by decide : 437300 ≤ b 0)) (log_natCast_nonneg _)))
  refine ⟨pulse (Icc 1 (firstLength X)) (fun _ => 1),_,
    ⟨_,_,?_,fun _ _ => by simp,rfl⟩,smooth_ok hu ht,rfl⟩
  intro d hd
  rw [mem_Icc] at hd
  exact mem_Ico.mpr ⟨hd.1,(hd.2.trans h).trans_lt (upper_lt (by decide : 0 < 75) ht)⟩

structure Large (X : ℕ) : Prop where
  pos : 1 ≤ X
  log : 200000 ≤ Real.log X
  lower : 2 ≤ limit X
  level : (length X:ℝ) ≤ (X:ℝ)^(0.5999:ℝ)

theorem large : ∀ᶠ X : ℕ in atTop, Large X := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,hl.eventually_ge_atTop 200000] with X hx ht
  change 200000 ≤ Real.log X at ht
  have h : 0 ≤ (0.4748:ℝ) := by norm_num
  refine ⟨hx,ht,(ceiling_bounds ht h).1,?_⟩
  have hy : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  rw [length,Nat.cast_mul]
  refine (mul_le_mul (ceiling_size hx ht h) (cutoff_size hx (size a)) (by positivity)
    (by positivity)).trans ?_
  rw [← Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num [size,a])

theorem Large.length_le (H : Large X) : length X ≤ X :=
  Nat.cast_le.mp (H.level.trans (Real.rpow_le_self_of_one_le
    (by exact_mod_cast H.pos : (1:ℝ) ≤ X) (by norm_num)))

theorem Large.lengths (H : Large X) :
    2 ≤ smoothLength X ∧ limit X ≤ length X ∧ smoothLength X ≤ length X := by
  have hs := smooth_low H.log
  have hl := H.lower
  exact ⟨hs,Nat.le_mul_of_pos_right _ (by omega),Nat.le_mul_of_pos_left _ (by omega)⟩


end
end Linnik2.Skew.Band.Mean

end

/- RamPrime -/
section
namespace Linnik2.Ram
open Finset LinnikK3Outside.SteppedVariance Linnik2.Block
noncomputable section

/-! The normalized centered local factors. -/
open scoped Classical

def atzero (p : ℕ) (x : ℤ) : ℝ := if (x:ZMod p)=0 then 1 else 0
def c (p : ℕ) (x : ℤ) : ℝ := 1/((p:ℝ)-1) - quotient p * atzero p x
def unit (d : ℕ) (x : ℤ) := if IsUnit (x:ZMod d) then rho d else 0

variable {p d : ℕ} {f : ℤ → ℝ}

lemma cycle_zero (p : ℕ) : Cycle p (atzero p) := by
  intro x y e
  rw [atzero,atzero,e]

lemma cycle_c (p : ℕ) : Cycle p (c p) := by
  intro x y e
  rw [c,c,cycle_zero p e]

lemma cycle_unit (d : ℕ) : Cycle d (unit d) := by
  intro x y e
  rw [unit,unit,e]

lemma unit_nat (d x : ℕ) : unit d x = model d x := by
  simp only [unit,Int.cast_natCast,ZMod.isUnit_iff_coprime,model,rho]

lemma c_mul (p : ℕ) (f : ℤ → ℝ) :
    avg p (fun i => c p i * f i) =
      1/((p:ℝ)-1) * avg p f - quotient p * avg p (fun i => atzero p i * f i) := by
  simp only [avg,c,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,sub_div,mul_div_assoc]

lemma zero_mul_mean [NeZero p] (f : ℤ → ℝ) :
    avg p (fun i => atzero p i * f i) = f 0 / p := by
  rw [avg_residue]
  simp [atzero]

lemma c_mean (h : p.Prime) : avg p (c p) = 0 := by
  let : NeZero p := ⟨h.ne_zero⟩
  have v := c_mul p (fun _ => 1)
  rw [zero_mul_mean,avg_one] at v
  simp only [mul_one] at v
  have b : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  have u : (p:ℝ)-1 ≠ 0 := by linarith
  rw [v,quotient]
  field_simp
  ring

lemma c_val (h : p.Prime) (x : ℤ) : c p x =
    if (x:ZMod p)=0 then -1 else 1/((p:ℝ)-1) := by
  rw [c,atzero,quotient]
  split
  · have b : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
    have u : (p:ℝ)-1 ≠ 0 := by linarith
    field_simp
    ring
  ring

lemma c_cap (h : p.Prime) (x : ℤ) : |c p x| ≤ 1 := by
  rw [c_val h]
  split
  · norm_num
  have b : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  rw [abs_of_nonneg (div_nonneg zero_le_one (by linarith : (0:ℝ) ≤ p-1))]
  exact div_le_self zero_le_one (by linarith)

lemma c_abs (h : p.Prime) : avg p (fun i => |c p i|) = 2/(p:ℝ) := by
  let : NeZero p := ⟨h.ne_zero⟩
  have e (i : ℤ) : |c p i| = c p i + 2 * atzero p i := by
    rw [c_val h,atzero]
    split
    · norm_num
    have b : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
    rw [abs_of_nonneg (div_nonneg zero_le_one (by linarith : (0:ℝ) ≤ p-1))]
    ring
  have a : avg p (atzero p) = 1 / (p:ℝ) := by simpa using zero_mul_mean (p:=p) (fun _ => 1)
  simp_rw [e]
  simp only [avg,sum_add_distrib,←mul_sum,add_div,mul_div_assoc]
  rw [← avg,← avg,c_mean h,a]
  ring


end
end Linnik2.Ram

end

/- RamLocal -/
section
namespace Linnik2.Ram
open Finset LinnikK3Outside.SteppedVariance Linnik2.Block
noncomputable section

/-! Reflection at m=0 also gives the square moments by evenness. -/

def factor (p m : ℕ) : ℝ :=
  if p ∣ m then 1/((p:ℝ)-1) else -(1/((p:ℝ)-1)^2)

variable {p d : ℕ} {f : ℤ → ℝ}

lemma avg_reflect [NeZero p] (h : Cycle p f) (m : ℤ) :
    avg p (fun x => f (m-x)) = avg p f := by
  simpa only [Nat.cast_one,one_mul] using avg_neg_step h m 1 (Nat.coprime_one_left _)

lemma cycle_reflect (h : Cycle p f) (m : ℤ) :
    Cycle p (fun x => f (m-x)) := by
  intro x y e
  apply h
  rw [Int.cast_sub,Int.cast_sub,e]

lemma c_reflect (h : p.Prime) (m : ℕ) :
    avg p (fun x => c p x * c p (m-x)) = factor p m := by
  let : NeZero p := ⟨h.ne_zero⟩
  rw [c_mul p (fun i => c p (m-i)),zero_mul_mean,sub_zero,
    avg_reflect (cycle_c p),c_mean h,mul_zero,zero_sub,c_val h,Int.cast_natCast]
  simp only [factor,ZMod.natCast_eq_zero_iff,quotient]
  have t : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  have a : (p:ℝ)-1 ≠ 0 := by linarith
  split <;> field_simp

lemma c_sign (h : p.Prime) (i : ℤ) : c p (-i) = c p i := by
  simp only [c_val h,Int.cast_neg,neg_eq_zero]

lemma unit_sign (d : ℕ) (i : ℤ) : unit d (-i) = unit d i := by
  have e : IsUnit ((-i:ℤ):ZMod d) ↔ IsUnit (i:ZMod d) := by rw [Int.cast_neg,IsUnit.neg_iff]
  rw [unit,unit]
  split_ifs <;> tauto

lemma unit_cap (d : ℕ) (i : ℤ) : 0 ≤ unit d i ∧ unit d i ≤ rho d := by
  have a : 0 ≤ rho d := by unfold rho; positivity
  unfold unit
  split <;> exact ⟨by first | exact a | exact le_rfl,by first | exact a | exact le_rfl⟩

lemma unit_mean [NeZero d] : avg d (unit d) = 1 := by
  have a : (∑ i ∈ range d, unit d i) = d.totient * rho d := by
    simp only [unit,Int.cast_natCast,ZMod.isUnit_iff_coprime]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    rw [show (range d).filter (fun i => i.Coprime d) = (range d).filter (fun i =>
      d.Coprime i) by ext i; simp only [mem_filter,Nat.coprime_comm] ]
    rw [←Nat.totient_eq_card_coprime]
  have h : 0 < d := NeZero.pos _
  rw [avg,a,rho,mul_div_cancel₀ _ (by exact_mod_cast (Nat.totient_pos.mpr h).ne' :
    (d.totient:ℝ) ≠ 0),div_self (by exact_mod_cast h.ne')]

def base (d m : ℕ) := avg d (fun x => unit d x * unit d (m-x))

lemma base_lower [NeZero d] {m : ℕ} (e : Even m) : 1/2 ≤ base d m := by
  have a (x : ZMod d) : unit d x.val * unit d (m-x.val) =
      if IsUnit x ∧ IsUnit ((m:ZMod d)-x) then rho d ^ 2 else 0 := by
    simp only [unit,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
    split_ifs <;> first | tauto | simp_all [sq]
  rw [base,avg_residue,sum_congr rfl (fun i _ => a i),←sum_filter,sum_const,nsmul_eq_mul]
  rw [le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos d)),one_div,inv_mul_eq_div]
  exact Progression.overlap _ _ e


end
end Linnik2.Ram

end

/- RamLabels -/
section
namespace Linnik2.Ram
open Finset LinnikK3Outside.SteppedVariance Linnik2.Block
noncomputable section

/-! A label A encodes the squarefree modulus r = ∏ p∈A, p. -/

def mass (A : Finset ℕ) : ℕ := ∏ p ∈ A, p
def Good (A : Finset ℕ) : Prop := ∀ p ∈ A, Nat.Prime p
def Free (d : ℕ) (A : Finset ℕ) : Prop := Good A ∧ (mass A).Coprime d

def pool (d z : ℕ) := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime d)
def labels (d z : ℕ) := (pool d z).powerset.filter (fun A => mass A ≤ z)
def extra (d q : ℕ) := q.primeFactors.filter (fun p => p.Coprime d)

variable {A B : Finset ℕ} {d p q z : ℕ}

lemma Good.pos (a : Good A) : 0 < mass A := prod_pos (fun p hp => (a p hp).pos)

lemma Good.sub (a : Good A) (h : B ⊆ A) : Good B := fun i hi => a i (h hi)

lemma member_dvd (h : p ∈ A) : p ∣ mass A := dvd_prod_of_mem _ h

lemma mass_dvd (h : B ⊆ A) : mass B ∣ mass A := prod_dvd_prod_of_subset _ _ _ h

lemma Good.coprime (a : Good A) (e : p ∉ A) (f : p.Prime) : p.Coprime (mass A) := by
  rw [mass,Nat.coprime_prod_right_iff]
  intro i hi
  exact (Nat.coprime_primes f (a i hi)).mpr (ne_of_mem_of_not_mem hi e).symm

lemma Free.sub (a : Free d A) (h : B ⊆ A) : Free d B :=
  ⟨a.1.sub h,Nat.Coprime.of_dvd_left (mass_dvd h) a.2⟩

lemma Free.prime (a : Free d A) (h : p ∈ A) : p.Coprime d :=
  Nat.Coprime.of_dvd_left (member_dvd h) a.2

lemma good_inj (a : Good A) (b : Good B) (e : mass A = mass B) : A = B :=
  (Nat.primeFactors_prod a).symm.trans ((congrArg Nat.primeFactors e).trans
    (Nat.primeFactors_prod b))

lemma mem_labels : A ∈ labels d z ↔ Free d A ∧ mass A ≤ z := by
  simp only [labels,mem_filter,mem_powerset]
  constructor
  · rintro ⟨h,v⟩
    refine ⟨⟨fun p hp => (mem_filter.mp (h hp)).2.1,?_⟩,v⟩
    rw [mass,Nat.coprime_prod_left_iff]
    exact fun p hp => (mem_filter.mp (h hp)).2.2
  rintro ⟨a,v⟩
  refine ⟨?_,v⟩
  intro p hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(a.1 _ hp).pos,
    (Nat.le_of_dvd a.1.pos (member_dvd hp)).trans v⟩,a.1 _ hp,a.prime hp⟩

lemma free_extra (j : 0 < q) : A ∈ (extra d q).powerset ↔ Free d A ∧ mass A ∣ q := by
  rw [mem_powerset]
  constructor
  · intro h
    have t : A ⊆ q.primeFactors := h.trans (filter_subset ..)
    refine ⟨⟨fun p hp => Nat.prime_of_mem_primeFactors (t hp),?_⟩,
      (mass_dvd t).trans (Nat.prod_primeFactors_dvd _)⟩
    rw [mass,Nat.coprime_prod_left_iff]
    exact fun p hp => (mem_filter.mp (h hp)).2
  rintro ⟨a,e⟩ p hp
  refine mem_filter.mpr ⟨?_,a.prime hp⟩
  rw [← Nat.primeFactors_prod a.1] at hp
  exact Nat.primeFactors_mono e j.ne' hp


end
end Linnik2.Ram

end

/- RamCharacter -/
section
namespace Linnik2.Ram
open Finset LinnikK3Outside.SteppedVariance Linnik2.Block
noncomputable section

/-! Products of centered local factors. -/

def chi (A : Finset ℕ) (i : ℤ) := ∏ p ∈ A, c p i
def atom (d : ℕ) (A : Finset ℕ) (i : ℤ) := unit d i * chi A i
def wt (m : ℕ) (A : Finset ℕ) := ∏ p ∈ A, factor p m

variable {A B : Finset ℕ} {p d m : ℕ}

lemma prod_cycle {f : ℕ → ℤ → ℝ} (a : ∀ p ∈ A, Cycle p (f p)) :
    Cycle (mass A) (fun i => ∏ p ∈ A, f p i) := by
  intro x y e
  exact prod_congr rfl (fun p hp => (a p hp).extend (member_dvd hp) e)

lemma chi_cycle (A : Finset ℕ) : Cycle (mass A) (chi A) :=
  prod_cycle (f:=c) (fun i _ => cycle_c i)

lemma atom_cycle (d : ℕ) (A : Finset ℕ) : Cycle (d*mass A) (atom d A) :=
  ((cycle_unit d).extend (dvd_mul_right ..)).mul ((chi_cycle A).extend (dvd_mul_left ..))

lemma chi_cap (a : Good A) (x : ℤ) : |chi A x| ≤ 1 := by
  rw [chi,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ h => c_cap (a _ h) _)

lemma atom_sign (a : Good A) (d : ℕ) (x : ℤ) : atom d A (-x) = atom d A x := by
  rw [atom,unit_sign,atom]
  exact congrArg _ (prod_congr rfl (fun _ h => c_sign (a _ h) _))

lemma product_mean (f : ℕ → ℤ → ℝ) (a : Good A) (t : ∀ p ∈ A, Cycle p (f p)) :
    avg (mass A) (fun i => ∏ p ∈ A, f p i) = ∏ p ∈ A, avg p (f p) := by
  induction A using Finset.induction_on with
  | empty => simp [mass,avg]
  | @insert p A e ih =>
    have b : Good A := a.sub (subset_insert ..)
    have w := a p (mem_insert_self ..)
    let : NeZero p := ⟨w.ne_zero⟩
    let : NeZero (mass A) := ⟨b.pos.ne'⟩
    have h (q : ℕ) (i : q ∈ A) := t q (mem_insert_of_mem i)
    have l : mass (insert p A) = p*mass A := prod_insert e
    simp only [l,prod_insert e]
    rw [average_crt (t _ (mem_insert_self ..)) (prod_cycle h) (b.coprime e w),ih b h]

lemma chi_abs (a : Good A) :
    avg (mass A) (fun x => |chi A x|) = (2:ℝ)^A.card / mass A := by
  simp only [chi,abs_prod]
  rw [product_mean (fun p i => |c p i|) a (fun p _ => (cycle_c p).abs),
    prod_congr rfl (fun _ h => c_abs (a _ h)),prod_div_distrib,prod_const,←Nat.cast_prod]
  rfl

lemma chi_square (a : Good A) (m : ℕ) :
    avg (mass A) (fun x => chi A x * chi A (m-x)) = wt m A := by
  simp only [chi,←prod_mul_distrib]
  rw [product_mean (fun p i => c p i * c p (m-i)) a
    (fun p _ => (cycle_c p).mul (cycle_reflect (cycle_c p) m))]
  exact prod_congr rfl (fun p h => c_reflect (a p h) m)

lemma chi_dvd (h : A ⊆ B) : mass A ∣ mass B := mass_dvd h

lemma pow_card_le (a : Good A) : 2^A.card ≤ (mass A).divisors.card := by
  rw [←card_powerset]
  apply card_le_card_of_injOn mass
  · intro C h
    exact Nat.mem_divisors.mpr ⟨mass_dvd (mem_powerset.mp h),a.pos.ne'⟩
  intro U u V v e
  exact good_inj (a.sub (mem_powerset.mp u)) (a.sub (mem_powerset.mp v)) e

end
end Linnik2.Ram

end

/- RamCross -/
section
namespace Linnik2.Ram
open Finset LinnikK3Outside.SteppedVariance Linnik2.Block
noncomputable section

/-! Orthogonality at a reflection on complete periods. -/
variable {A B : Finset ℕ} {d p : ℕ}

lemma cycle_pair (A B : Finset ℕ) (m : ℕ) :
    Cycle (mass A*mass B) (fun i => chi A i * chi B (m-i)) :=
  ((chi_cycle A).extend (dvd_mul_right ..)).mul ((cycle_reflect (chi_cycle B) _).extend
    (dvd_mul_left ..))

lemma cross_left (a : Good A) (b : Good B) (h : p ∈ A) (e : p ∉ B) (m : ℕ) :
    avg (mass A*mass B) (fun i => chi A i * chi B (m-i)) = 0 := by
  let U := A.erase p
  have t : Good U := a.sub (erase_subset ..)
  let : NeZero p := ⟨(a _ h).ne_zero⟩
  let : NeZero (mass U * mass B) := ⟨(Nat.mul_pos t.pos b.pos).ne'⟩
  have j : mass A = p*mass U := (mul_prod_erase A (fun p => p) h).symm
  have k (i : ℤ) : chi A i = c p i * chi U i :=
    (mul_prod_erase A (fun p => c p i) h).symm
  simp_rw [j,k,mul_assoc]
  rw [average_crt (cycle_c p) (cycle_pair U B m)
    ((t.coprime (by simp [U] : p ∉ U) (a _ h)).mul_right (b.coprime e (a _ h))),
    c_mean (a _ h),zero_mul]

lemma cross (a : Good A) (b : Good B) (m : ℕ) :
    avg (mass A*mass B) (fun i => chi A i * chi B (m-i)) =
      if A=B then wt m A else 0 := by
  let : NeZero (mass A) := ⟨a.pos.ne'⟩
  let : NeZero (mass B) := ⟨b.pos.ne'⟩
  split
  next e =>
    subst B
    rw [avg_extend ((chi_cycle A).mul (cycle_reflect (chi_cycle A) _)),chi_square a]
  next e =>
    by_cases u : A ⊆ B
    · have v : ¬ B ⊆ A := fun v => e (Subset.antisymm u v)
      obtain ⟨p,h,j⟩ := not_subset.mp v
      rw [←avg_reflect (cycle_pair A B m) m]
      simp only [sub_sub_cancel,mul_comm (chi A _),mul_comm (mass A)]
      exact cross_left b a h j m
    obtain ⟨p,h,j⟩ := not_subset.mp u
    exact cross_left a b h j m

def period (d : ℕ) (A B : Finset ℕ) := d*(mass A*mass B)
def pair (d m : ℕ) (A B : Finset ℕ) (i : ℤ) := atom d A i * atom d B (m-i)

lemma pair_eq (d m : ℕ) (A B : Finset ℕ) (i : ℤ) :
    pair d m A B i = unit d i * unit d (m-i) * (chi A i * chi B (m-i)) := by
  unfold pair atom
  ring

lemma pair_cycle (d m : ℕ) (A B : Finset ℕ) : Cycle (period d A B) (pair d m A B) := by
  rw [funext (pair_eq d m A B)]
  exact (((cycle_unit d).mul (cycle_reflect (cycle_unit d) _)).extend
    (dvd_mul_right ..)).mul ((cycle_pair A B m).extend (dvd_mul_left ..))

lemma pair_mean [NeZero d] (a : Free d A) (b : Free d B) (m : ℕ) :
    avg (period d A B) (pair d m A B) = if A=B then base d m * wt m A else 0 := by
  let : NeZero (mass A*mass B) := ⟨(Nat.mul_pos a.1.pos b.1.pos).ne'⟩
  rw [funext (pair_eq d m A B),period,average_crt
    ((cycle_unit d).mul (cycle_reflect (cycle_unit d) _)) (cycle_pair A B m)
    (a.2.mul_left b.2).symm,cross a.1 b.1]
  split <;> simp [base]


end
end Linnik2.Ram

end

/- GramChi -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open UnitHeight GBLin.ShiftDisp
variable {q r d X R : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

lemma clean_chi (h : Squarefree q) (n : ℤ) : wave q n = Ram.chi q.primeFactors n := by
  rw [wave_factors h,Ram.chi]
  refine prod_congr rfl fun p hp => ?_
  simp only [Ram.c_val (Nat.prime_of_mem_primeFactors hp),aloc,ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.natCast_dvd]

lemma good_pf (q : ℕ) : Ram.Good q.primeFactors :=
  fun _ h => Nat.prime_of_mem_primeFactors h

lemma tau_pf (h : Squarefree q) : (2:ℝ)^q.primeFactors.card ≤ tau q := by
  have hs : q.primeFactors.powerset.image Ram.mass ⊆ q.divisors := by
    intro p hp
    obtain ⟨v,e,rfl⟩ := mem_image.mp hp
    exact Nat.mem_divisors.mpr ⟨(Ram.mass_dvd (mem_powerset.mp e)).trans
      (Nat.prod_primeFactors_dvd _),h.ne_zero⟩
  have hi : Set.InjOn Ram.mass q.primeFactors.powerset :=
    fun _ he _ hf => Ram.good_inj ((good_pf q).sub (mem_powerset.mp he))
      ((good_pf q).sub (mem_powerset.mp hf))
  have ht := card_le_card hs
  rw [card_image_of_injOn hi,card_powerset] at ht
  unfold tau
  exact_mod_cast ht

lemma cross_good (ha : Ram.Good A) (hb : Ram.Good B) : Ram.Good (A∪B) :=
  fun _ hp => (mem_union.mp hp).elim (ha _) (hb _)

lemma cross_cap (ha : Ram.Good A) (x : ℤ) :
    |Ram.chi A x * Ram.chi B x| ≤ |Ram.chi (A∪B) x| := by
  simp only [Ram.chi]
  rw [←prod_union_inter,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Ram.chi_cap (ha.sub inter_subset_left) x)


end
end Linnik2.Skew.Band.Mean

end

/- QuadWave -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators Topology
noncomputable section

variable {B z N y W : ℕ}

open Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Mean
variable {r : ℕ}

lemma symbol_off (S : Band) (p : S.Idx) :
    S.muler p * rate (Rings S.num p) = 1/((S.num p:ℝ)-1) := by
  have h := diag_id S {p}
  rw [Shell.diag,prod_singleton,modOf_tot,prod_singleton] at h
  exact h

lemma sample_hit (p : (band B y).Idx) (x : ZMod N) :
    sample (band B y).num x p = target B y r p ↔
    ((r+wheel B*x.val:ℕ):ZMod ((band B y).num p)) = 0 := by
  let q := (band B y).num p
  have hc : Nat.Coprime (wheel B) q :=
    (((band B y).prime p).coprime_iff_not_dvd.mpr (factor_clear p)).symm
  have h := ZMod.coe_mul_inv_eq_one _ hc
  change (x.val : ZMod q) = (wheel B : ZMod q)⁻¹ * -(r:ZMod q) ↔ _
  rw [Nat.cast_add,Nat.cast_mul]
  constructor
  · intro e
    rw [e,←mul_assoc,h,one_mul,add_neg_cancel]
  intro e
  have a := eq_neg_of_add_eq_zero_right e
  rw [←a,←mul_assoc,mul_comm _ (wheel B : ZMod q),h,one_mul]

lemma column_eq (p : (band B y).Idx) (x : ZMod N) :
    col ((band B y).muler p) (target B y r p) (sample (band B y).num x p) =
    Ram.c ((band B y).num p) (r+wheel B*x.val:ℕ) := by
  rw [Ram.c_val ((band B y).prime p),Int.cast_natCast]
  simp only [←sample_hit]
  split
  · next e => rw [e,col_hit ((band B y).law.form p)]
  · next e => rw [col_off _ e,symbol_off]


end
end Linnik2.Cubes.AP

end

/- HyHits -/
section
namespace Linnik2.Sieve.Shell.Hybrid
open Finset Real Filter Bins
open scoped BigOperators Topology
noncomputable section

variable {S : Band} {L t j k K y z : ℕ} {A B : Finset S.Idx} {δ ε : ℝ}

open Linnik2.Cubes.AP

lemma number_hits (hs : ∀ p, S.num p ≤ y) (hy : 1 < y) {m D : ℕ} (hm : 0 < m)
    (hd : m ≤ y^D) (ha : ∀ p ∈ A, S.num p ∣ m)
    (hc : ∀ p ∈ A, (partition S y p).val < j) :
    A.card ≤ D*2^j := by
  have ht : A.image S.num ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨S.prime q,ha q hq,hm.ne'⟩
  have h : ∏ p ∈ A, S.num p ≤ m := by
    have u := (prod_dvd_prod_of_subset _ _ id ht).trans (Nat.prod_primeFactors_dvd m)
    rw [prod_image (show Set.InjOn S.num A from fun _ _ _ _ e => Subtype.ext e)] at u
    exact Nat.le_of_dvd hm u
  apply (Nat.pow_le_pow_iff_right hy).mp
  calc
    _ = ∏ _p ∈ A, y := (prod_const _).symm
    _ ≤ ∏ p ∈ A, (S.num p)^(2^j) := by
      refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hp => ?_
      exact (inside (S.prime p).one_lt (hs p)).2.le.trans
        (Nat.pow_le_pow_right (S.prime p).pos (Nat.pow_le_pow_right (by decide) (hc p hp)))
    _ ≤ _ := by
      rw [prod_pow,pow_mul y]
      exact Nat.pow_le_pow_left (h.trans hd) _

variable {W N D r : ℕ}

lemma hit_bound (hy : 1 < y) {x : ZMod N}
    (hm : 0 < r+wheel W*x.val) (hd : r+wheel W*x.val ≤ y^D) (j : ℕ) :
    (∑ p ∈ front (partition (band W y) y) j univ,
      hit (Linnik2.Cubes.AP.target W y r p) (sample (band W y).num x p)) ≤ (↑(D*2^j):ℝ) := by
  simp only [hit,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  apply number_hits (fun p => top p) hy hm hd
  · intro p hp
    rw [←ZMod.natCast_eq_zero_iff]
    exact (sample_hit p x).mp (mem_filter.mp hp).2
  exact fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2


end
end Linnik2.Sieve.Shell.Hybrid

end

/- HyTilt -/
section
namespace Linnik2.Sieve.Shell
open Finset Real Filter Bins
open scoped BigOperators Topology
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {N z : ℕ} [NeZero N] (S : Band)
variable {K δ : ℝ}
def Band.layer (t : S.Space) (D : Finset (Finset S.Idx)) (x : ZMod N) :=
  squareWeight S.muler D t (sample S.num x)

omit [Fintype I] [DecidableEq I] [Nonempty I] in
lemma Band.site_on (t : S.Space) (D : Finset (Finset S.Idx)) (x : ZMod N) (y : I → ZMod N) (k : I → Bool)
    (e : wrap (fun i => (y i).val) x = k) (i : I) :
    S.layer t D (x-y i)-1 =
    centered S.muler D (oneSite (S.positions t y k) i) (sample S.num x) := by
  unfold layer squareWeight centered poly
  congr 3
  exact sum_congr rfl fun A _ => prod_congr rfl fun p _ => tilted_col x (y i)
    (S.num p) (t p) (S.muler p) (congrFun e i)

theorem Band.wide_tilted {D : Finset (Finset S.Idx)} (hz : D ⊆ divisors S.num z) (hD : ∅ ∈ D) (hk : 1 ≤ K)
    (hm : (∏ p, S.muler p) ≤ K * mass (Rings S.num) S.muler D)
    (hd : 0 ≤ δ) (hu : ∀ p, 2 ≤ (S.num p:ℝ)^δ)
    (hn : z^Fintype.card (Slot I) ≤ N)
    (t : S.Space) (y : I → ZMod N) {d : (I → Bool) → S.Idx → ℝ}
    (g : ∀ k, Collision (S.positions t y k) (d k)) :
    |Sieve.centered y (S.layer t D)| ≤
      ∑ k, (roundCost I N z δ + K^Fintype.card I * finePenalty I (Rings S.num) (d k)) := by
  let w (i : I) := (y i).val
  have j (x : ZMod N) : (∏ i, (S.layer t D (x-y i)-1)) = ∑ k, zone w k x *
      ∏ i, centered S.muler D
        (oneSite (S.positions t y k) i) (sample S.num x) := by
    simp only [zone,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
    exact prod_congr rfl fun i _ => S.site_on t D x y (wrap w x) rfl i
  unfold Sieve.centered
  simp_rw [j,partial_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  obtain ⟨a,b,hb,e⟩ := zone_segment (n:=N) w k
  rw [e]
  have ht := truncate_segment (a:=a) hd hu S.pair S.law hD
    ((card_le_card hz).trans (card_divisors S.pair S.two z)) (fun _ e => (mem_filter.mp (hz e)).2) hn (S.positions t y k) hb
  have hf := flex_model hD S.law (g k) hk hm
  have hw : (↑(b-a:ℕ):ℝ)/N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (Nat.sub_le b a).trans hb)
    (Nat.cast_nonneg _)
  have h' := (mul_le_of_le_one_left (abs_nonneg _) hw).trans hf
  rw [←abs_of_nonneg (show 0 ≤ (↑(b-a:ℕ):ℝ)/N by positivity),←abs_mul] at h'
  have y := (abs_add_le _ _).trans (add_le_add ht h')
  rw [sub_add_cancel] at y
  exact y

end
end Linnik2.Sieve.Shell

end

/- HyVolume -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell Sieve.Shell.Hybrid GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology
noncomputable section
variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → WordSpace M m → ℕ}
variable [Nonempty (WordSpace M m)] {ε : ℝ}
variable {n z : ℕ}
variable {K η : ℝ}

theorem Frame.wide (h : Frame S n.factorial N A) (he : 0 ≤ ε)
    (hb : Safe n.factorial M m (exponent (Vertex I)) S.support ε)
    (hn : 0 < n) (hs : Outside n.factorial S.support)
    (hd : drift (Vertex I) n ≤ 1) (hd' : drift (Vertex I) n ≤ ε)
    {D : Finset (Finset S.Idx)} (hz : D ⊆ divisors S.num z) (hD : ∅ ∈ D) (hk : 1 ≤ K)
    (hm : (∏ p, S.muler p) ≤ K * mass (Rings S.num) S.muler D)
    (hη : 0 ≤ η) (hu : ∀ p, 2 ≤ (S.num p:ℝ)^η)
    (hN : z^Fintype.card (Slot (Vertex I)) ≤ N)
    (hr : roundCost (Vertex I) N z η ≤ ε) (t : S.Space) :
    volume (shifts N A) (S.layer t D-1) ≤ K^Fintype.card (Vertex I) * budget (Vertex I) * ε := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  rw [GridCS.expansion]
  apply le_trans _ (expect_const (univ_nonempty (α:=I → WordSpace M m)) _).le
  refine expect_le_expect fun v _ => ?_
  have e (u : I → WordSpace M m) := le_of_abs_le (S.wide_tilted hz hD hk hm hη hu hN t
    (vertex (shifts N A) u v) (fun k => S.collide t _ k))
  apply (expect_le_expect (s:=univ) fun u _ => e u).trans
  let F := K^Fintype.card (Vertex I)
  have hF : 1 ≤ F := one_le_pow₀ hk
  rw [partial_sum,budget,mul_left_comm, mul_assoc,←card_univ (α:=Vertex I → Bool),←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun k _ => ?_
  rw [expect_add_distrib,expect_const univ_nonempty,←mul_expect]
  rw [mul_assoc (K^_),add_mul,one_mul,mul_add]
  refine add_le_add (hr.trans (le_mul_of_one_le_left he hF))
    (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hF))
  apply (expect_le_expect (s:=univ) fun z' _ => S.tariff hn hs hd (delta N A v z' k)).trans
  rw [←mul_expect,expect_add_distrib,expect_const univ_nonempty]
  rw [mul_assoc (bulk _),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hd' (h.loss_avg he hb v k))
    (by unfold bulk; positivity)

end
end Linnik2.Cubes.Words

end

/- HyGeneral -/
section
namespace Linnik2.Cubes.Words
open Sieve Sieve.Shell GridCS Finset Wheel Wheel.Mixed Function Real Filter AP
open scoped BigOperators Topology
noncomputable section
variable {m : ℕ} {ε K : ℝ}

def Covers (I : Type*) [Fintype I] [DecidableEq I] (B M m N : ℕ) [NeZero N]
    (V : ℕ → ZMod N → ℝ) (ε : ℝ) :=
  1 ≤ M ∧ ∀ (C : ℕ), ∀ d : I → Fin m → ℕ, Forms B C d →
    Fintype.card I*((m+1)*(C*2^(B*M))) < N → ∀ r : ℕ,
    volume (fun i => leaps B N (d i) : I → WordSpace M m → ZMod N) (V r-1) ≤ ε

def lattice (B y : ℕ) (D : Finset (Finset (band B y).Idx)) (N : ℕ) (r : ℕ) (x : ZMod N) :=
  (band B y).layer (target B y r) D x

theorem general (I : Type*) [Fintype I] [DecidableEq I]
    (hm : 2*exponent (Vertex I) < m) (he : 0 < ε) (hk : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∃ M₀ N₀ : ℕ, ∀ M ≥ M₀, ∀ N ≥ N₀, ∀ [NeZero N], 2*N ≤ 2^(M^2) →
      ∀ y ≤ N, ∀ z, works (Vertex I) N z → ∀ D : Finset (Finset (band n.factorial y).Idx),
      D ⊆ divisors (band n.factorial y).num z → ∅ ∈ D →
      (∏ p, (band n.factorial y).muler p) ≤ K * Hybrid.price _ D →
      Covers I n.factorial M m N (lattice _ _ D N) ε := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  let δ := ε / (K^Fintype.card (Vertex I) * budget (Vertex I))
  have hp : 0 < δ := div_pos he (mul_pos (pow_pos (zero_lt_one.trans_le hk) _) (budget_pos _))
  have hx := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00004)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (rounding (Vertex I) hp)
  filter_upwards [safe exponent_pos hm hp,eventually_ge_atTop 1,hx.eventually_ge_atTop 2,
    lim.eventually (eventually_ge_atTop (48*price (Vertex I)/min δ 1))] with n a hn hx' b
  have hd : drift (Vertex I) n ≤ min δ 1 := by
    have h := (div_le_iff₀ (lt_min hp zero_lt_one)).mp b
    rw [drift,←div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact h.trans_eq (mul_comm _ _)
  obtain ⟨M₀,hM⟩ := eventually_atTop.mp (a.and (eventually_ge_atTop 1))
  refine ⟨M₀,N₀,?_⟩
  intro M hM₀ N hN _ cap y hh z hw' D hz hD hmass
  obtain ⟨ha,hl⟩ := hM M hM₀
  have : NeZero M := ⟨by omega⟩
  refine ⟨hl,?_⟩
  intro C d l hs r
  have hw := hw'.le (NeZero.pos N)
  have hc : (band n.factorial y).support.card ≤ 2^(M^2) :=
    (band_count _ _).trans (hh.trans ((Nat.le_mul_of_pos_left N (by decide : 0 < 2)).trans cap))
  have hu (p : (band n.factorial y).Idx) : 2 ≤ ((band n.factorial y).num p:ℝ)^(0.00004:ℝ) := by
    have e := beyond_wheel _ (band_out n.factorial y) p.val p.property
    exact le_trans hx' (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr e.le) (by norm_num))
  have hf := frame y l hs cap
  refine (hf.wide hp.le (ha _ (band_out _ _) hc) hn (band_out _ _)
    (le_min_iff.mp hd).2 (le_min_iff.mp hd).1 hz hD hk hmass
    (by norm_num : (0:ℝ) ≤ 0.00004) hu hw
    (hN₀ N hN z hw') (target n.factorial y r)).trans_eq ?_
  exact mul_div_cancel₀ ε (mul_pos (pow_pos (zero_lt_one.trans_le hk) _) (budget_pos _)).ne'
end
end Linnik2.Cubes.Words

end

/- SkewGapSeries -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

/- The padding and bilinear identities are adapted from ShiftAverage. -/
theorem pad_series {M Q : ℕ} (hm : M ≤ Q) (ξ : ℕ → ℝ) :
    series Q (fun n => if n ≤ M then ξ n else 0) = series M ξ := by
  funext n
  unfold series
  rw [← sum_subset (s₁ := Icc 1 M) (s₂ := Icc 1 Q) (Icc_subset_Icc_right hm)
    (fun k hk hn => by
      have hx : ¬k ≤ M := fun h => hn (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,h⟩)
      simp [hx])]
  exact sum_congr rfl fun k hk => by simp [(mem_Icc.mp hk).2]

theorem short_bilinear {L R : ℕ} (hR : 2 ≤ R) (hr : R ≤ L) (α β : ℕ → ℝ)
    (hz : ∀ n, R < n → β n = 0) (P : ℕ → ℕ → ℂ) :
    bilinear L α β P =
      ShiftSum.restricted P L R (fun q => α q) (fun a => β a)
        (fun l => if l = 1 then 1 else 0) := by
  unfold bilinear ShiftSum.restricted
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_subset (s₁ := Icc 1 R) (s₂ := Icc 1 L) (Icc_subset_Icc_right hr)
    (fun k hk hn => by
      have h : R < k := lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,h⟩)
      simp [hz k h])]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single 1]
  · simp
  · intro b _ hb
    simp [hb]
  · simp [show 1 ≤ R by omega]

theorem gap_lift (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    {X L T : ℕ} (hx : 1 ≤ X) (ht : 1 ≤ T) (hm : ∀ d ∈ Icc 1 L, d ∣ T)
    (h : ℤ) (α β : ℕ → ℝ) :
    gap w X T h (series L α) (series L β) =
      bilinear L α β (ShiftSum.err w X h) := by
  rw [lift w hw hx ht hm]
  rfl

theorem mesh_series {u v : ℝ → ℝ} (hu : Shape u) (hv : Shape v) {R S : ℕ}
    (hs : 2 ≤ S) (h : S ≤ R) {t : ℝ} (ht : Real.log R = t * Real.log S) :
    mesh u (shrink v t) R =
      series (R*S) (fun q => prodCoef R S (coef u R) (coef v S) q / G (shrink v t) R 1) := by
  funext n
  rw [mesh_eq hv hs h ht,mixed,bsum_series u (hs.trans h) hu.top n,
    bsum_series v hs hv.top n,← prod_series,series,series,sum_div]
  exact sum_congr rfl fun q _ => by split <;> simp


end
end Linnik2.Skew

end

/- SkewShortPoly -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

/-- Divisor polynomial with bounded coefficients, length L. -/
def ShortPoly (L : ℕ) (B : ℝ) (f : ℤ → ℝ) : Prop :=
  ∃ a : ℕ → ℝ, f = series L a ∧ ∀ q ∈ Icc 1 L, |a q| ≤ B

theorem fixed_poly (M : ℕ) (ξ : ℕ → ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ L : ℕ, M ≤ L → ShortPoly L D (series M ξ) := by
  let B := ∑ j ∈ Icc 1 M, |ξ j|
  have hb : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B+1,by linarith,?_⟩
  intro L hl
  refine ⟨_,(pad_series hl ξ).symm,?_⟩
  intro j hj
  split
  · next h =>
      have hm := mem_Icc.mpr ⟨(mem_Icc.mp hj).1,h⟩
      exact (single_le_sum (f := fun k => |ξ k|) (fun _ _ => abs_nonneg _) hm).trans
        (le_add_of_nonneg_right zero_le_one)
  · rw [abs_zero]; positivity

theorem ShortPoly.weaken {L : ℕ} {B D : ℝ} {f : ℤ → ℝ}
    (hp : ShortPoly L B f) (h : B ≤ D) : ShortPoly L D f := by
  obtain ⟨a,ha,hb⟩ := hp
  exact ⟨a,ha,fun q hq => (hb q hq).trans h⟩

theorem ShortPoly.eval {L : ℕ} {B : ℝ} {f : ℤ → ℝ} (hp : ShortPoly L B f)
    (hb : 0 ≤ B) (n : ℤ) : |f n| ≤ L * B := by
  obtain ⟨a,rfl,ha⟩ := hp
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine (sum_le_sum (g := fun _ => B) ?_).trans_eq ?_
  · intro j hj
    split
    · exact ha _ hj
    · rwa [abs_zero]
  · simp [Nat.card_Icc,nsmul_eq_mul]

theorem ShortPoly.eval_ne {L : ℕ} {B : ℝ} {f : ℤ → ℝ} (hp : ShortPoly L B f)
    (hb : 0 ≤ B) {n : ℤ} (hn : n ≠ 0) : |f n| ≤ n.natAbs * B := by
  obtain ⟨a,rfl,ha⟩ := hp
  apply le_trans (abs_sum_le_sum_abs _ _)
  have h : ∑ q ∈ Icc 1 L, |if (q:ℤ) ∣ n then a q else 0| ≤
      ∑ q ∈ Icc 1 L, if q ≤ n.natAbs then B else 0 := by
    refine sum_le_sum fun q hq => ?_
    by_cases hq' : (q:ℤ) ∣ n
    · have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hq')
      rw [ite_eq_left hq',ite_eq_left hle]
      exact ha q hq
    · rw [ite_eq_right hq',abs_zero];split <;> positivity
  refine h.trans ?_
  rw [← sum_filter]
  have hsub : ((Icc 1 L).filter (· ≤ n.natAbs)) ⊆ Icc 1 n.natAbs :=
    fun q hq => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (f := fun _ => B) (fun _ _ _ => hb)).trans_eq ?_
  simp [Nat.card_Icc,nsmul_eq_mul]


end
end Linnik2.Skew

end

/- SkewTrim -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

def trim (f : ℤ → ℝ) (n : ℤ) := if n = 0 then 0 else f n

lemma trim_abs (f : ℤ → ℝ) (n : ℤ) : |trim f n| ≤ |f n| := by
  unfold trim
  split <;> simp

def realPair (w : 𝓢(ℝ,ℂ)) (X : ℕ) (f g : ℤ → ℝ) (h : ℤ) :=
  ∑ n ∈ Icc (-2*(X:ℤ)) (2*X), (w ((n:ℝ)/X)).re * f (n+0) * g (n+h)

lemma trim_left {w : 𝓢(ℝ,ℂ)} (hw : ∀ x, |(w x).re| ≤ 1) (X : ℕ)
    (f g : ℤ → ℝ) (h : ℤ) :
    |realPair w X (trim f) g h - realPair w X f g h| ≤ |f 0| * |g h| := by
  unfold realPair
  rw [← sum_sub_distrib, sum_eq_single 0]
  · simp only [trim, zero_add, ite_true, mul_zero,zero_mul,zero_sub,abs_neg,abs_mul]
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (hw _)
  · intro n _ hn
    simp [trim,hn]
  · simp

lemma trim_right {w : 𝓢(ℝ,ℂ)} (hw : ∀ x, |(w x).re| ≤ 1) (X : ℕ)
    (f g : ℤ → ℝ) (h : ℤ) :
    |realPair w X f (trim g) h - realPair w X f g h| ≤ |g 0| * |f (-h)| := by
  unfold realPair
  rw [← sum_sub_distrib]
  by_cases hx : -h ∈ Icc (-2*(X:ℤ)) (2*X)
  · rw [sum_eq_single_of_mem (-h) hx]
    · simp only [trim,add_zero,neg_add_cancel, ite_true, mul_zero,zero_sub,abs_neg,abs_mul]
      rw [mul_comm |g 0|, mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (hw _)
    · intro n _ hn
      have h' : n+h ≠ 0 := by omega
      simp [trim,h']
  · rw [sum_eq_zero]
    · rw [abs_zero]; positivity
    · intro n hn
      have h' : n+h ≠ 0 := by
        intro e
        exact hx ((show n = -h by omega) ▸ hn)
      simp [trim,h']

theorem trim_double {w : 𝓢(ℝ,ℂ)} (hw : ∀ x, |(w x).re| ≤ 1) (X : ℕ)
    (f : ℤ → ℝ) (h : ℤ) :
    |realPair w X (trim f) (trim f) h - realPair w X f f h| ≤
      |f 0| * |f h| + |f 0| * |f (-h)| := by
  refine (abs_sub_le _ (realPair w X f (trim f) h) _).trans ?_
  refine add_le_add ((trim_left hw X f (trim f) h).trans ?_) (trim_right hw X f f h)
  exact mul_le_mul_of_nonneg_left (trim_abs f h) (abs_nonneg _)


end
end Linnik2.Skew

end

/- SkewMeshPoly -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

theorem mesh_poly {u v : ℝ → ℝ} (hu : Shape u) (hv : Shape v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X R S : ℕ} {t : ℝ}, 2 ≤ S → S ≤ R → R ≤ X →
      Real.log R = t * Real.log S → 1 ≤ G (shrink v t) R 1 →
      ShortPoly (R*S) (C*(X:ℝ)^(0.000001:ℝ)) (mesh u (shrink v t) R) := by
  obtain ⟨C,hC,hc⟩ := costs 0.000001 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro X R S t hs h hR ht hg
  refine ⟨_,mesh_series hu hv hs h ht,?_⟩
  intro q hq
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le hg)]
  refine (div_le_self (abs_nonneg _) hg).trans ?_
  refine ((hc u v R S (hs.trans h) h hu.abs hv.abs).1 q hq).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg R)
    (Nat.cast_le.mpr hR) (by norm_num)) (zero_le_one.trans hC)

theorem gap_short (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    (M : ℕ) (ξ : ℕ → ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ {T L S : ℕ} {h : ℤ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ) → (S:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      2 ≤ S → M ≤ S → S ≤ L → 1 ≤ T → (∀ d ∈ Icc 1 L, d ∣ T) →
      ∀ {B : ℝ} {f : ℤ → ℝ}, 0 ≤ B → ShortPoly L B f →
      ‖gap w X T h f (series M ξ)‖ ≤ B * K * (X:ℝ)^(0.999997:ℝ) := by
  obtain ⟨K,hK,hk⟩ := ShiftSum.shifted_bound w hw
  let A := ∑ q ∈ Icc 1 M, |ξ q|
  have ha : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  let β : ℕ → ℝ := fun n => if n ≤ M then ξ n else 0
  have hb (q : ℕ) (hq : 1 ≤ q) : |β q| ≤ A + 1 := by
    unfold β
    split
    · next h =>
        exact (single_le_sum (f := fun k => |ξ k|) (fun _ _ => abs_nonneg _)
          (mem_Icc.mpr ⟨hq,h⟩)).trans (le_add_of_nonneg_right zero_le_one)
    · rw [abs_zero];positivity
  refine ⟨(A+1)*K,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X hx hX
  intro T L S h hh hhx hL hS hs hm hl ht hmul B f hB hf
  obtain ⟨α,rfl,hα⟩ := hf
  have hz : ∀ n, S < n → β n = 0 := by
    intro n hn
    exact ite_eq_right (not_le.mpr (lt_of_le_of_lt hm hn))
  rw [← pad_series (hm.trans hl) ξ, gap_lift w hw hX ht hmul, short_bilinear hs hl _ β hz]
  refine (hx hh hhx hL hS hB (show 0 ≤ A + 1 by positivity) zero_le_one
    (fun q => α q) (fun a => β a) (fun l => if l = 1 then 1 else 0) ?_ ?_ ?_).trans_eq (by ring)
  · intro q hq
    simpa using hα q hq
  · intro a ha'
    simpa using hb a (mem_Icc.mp ha').1
  · intro l _
    split <;> simp


end
end Linnik2.Skew

end

/- SkewPairPack -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

/-- The fixed and mixed weights have the same coarse divisor envelope. -/
theorem pair_polys {u v : ℝ → ℝ} (hu : Shape u) (hv : Shape v)
    (M : ℕ) (ξ : ℕ → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X R S : ℕ} {t : ℝ}, 1 ≤ X → 2 ≤ S → S ≤ R → R ≤ X →
      M ≤ S → Real.log R = t * Real.log S → 1 ≤ G (shrink v t) R 1 →
      ShortPoly (R*S) (C*(X:ℝ)^(0.000001:ℝ)) (mesh u (shrink v t) R) ∧
      ShortPoly (R*S) (C*(X:ℝ)^(0.000001:ℝ)) (series M ξ) := by
  obtain ⟨C,hC,hc⟩ := mesh_poly hu hv
  obtain ⟨D,hD,hd⟩ := fixed_poly M ξ
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro X R S t hx hs h hR hm ht hg
  refine ⟨(hc hs h hR ht hg).weaken (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (by positivity)),?_⟩
  have hy : 1 ≤ (X:ℝ)^(0.000001:ℝ) := Real.one_le_rpow (by exact_mod_cast hx) (by norm_num)
  have hr : 1 ≤ R := by omega
  exact (hd _ (hm.trans (Nat.le_mul_of_pos_left _ hr))).weaken
    ((le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans
      (hC.trans (le_max_left _ _))) hy))

lemma small_factor {R S : ℕ} {X : ℝ} (hx : 0 < X) (h : S ≤ R)
    (hl : (((R*S:ℕ):ℝ)) ≤ X^(0.5714:ℝ)) :
    (S:ℝ) ≤ X^(0.2857:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Real.rpow_mul_natCast hx.le,show (0.2857:ℝ) * ((2:ℕ):ℝ) = 0.5714 by norm_num]
  refine le_trans ?_ hl
  rw [sq,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

theorem gap_model (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    (M : ℕ) (ξ : ℕ → ℝ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ {T R S : ℕ} {h : ℤ},
      Range X h (R*S) R S → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      2 ≤ S → M ≤ S → 1 ≤ T → (∀ d ∈ Icc 1 (R^2), d ∣ T) →
      ∀ {f : ℤ → ℝ}, ShortPoly (R*S) (D*(X:ℝ)^(0.000001:ℝ)) f →
      ‖gap w X T h f (series M ξ)‖ ≤ K * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨K,hK,hk⟩ := gap_short w hw M ξ
  refine ⟨D*K,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X hx hX
  intro T R S h r hh hs hm ht hmul f hf
  have hb : 0 < (X:ℝ) := by positivity
  have h₁ : S ≤ R*S := Nat.le_mul_of_pos_left _ (by have := r.short; omega)
  have h₂ : R*S ≤ R^2 := by rw [sq]; exact Nat.mul_le_mul_left _ r.short
  refine (hx r.pos hh r.level (small_factor hb r.short r.level) hs hm h₁ ht
    (fun d hd => hmul d (Icc_subset_Icc le_rfl h₂ hd)) (by positivity) hf).trans_eq ?_
  rw [show (0.999998:ℝ) = 0.000001 + 0.999997 by norm_num,Real.rpow_add hb]
  ring


end
end Linnik2.Skew

end

/- SkewEnds -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

theorem at_zero {X L : ℕ} {D : ℝ} {f g : ℤ → ℝ} (hX : 1 ≤ X)
    (hL : (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ)) (hd : 1 ≤ D)
    (hf : ShortPoly L (D*(X:ℝ)^(0.000001:ℝ)) f)
    (hg : ShortPoly L (D*(X:ℝ)^(0.000001:ℝ)) g)
    {h : ℤ} (hh : h ≠ 0) (hsize : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ)) :
    |f 0| * |g h| ≤ D^2 * (X:ℝ)^(0.999998:ℝ) := by
  have hp : 0 < (X:ℝ) := by positivity
  have h₁ : 0 ≤ D*(X:ℝ)^(0.000001:ℝ) := by positivity
  calc
    _ ≤ (L * (D*(X:ℝ)^(0.000001:ℝ))) * (h.natAbs * (D*(X:ℝ)^(0.000001:ℝ))) :=
      mul_le_mul (hf.eval h₁ _) (hg.eval_ne h₁ hh) (abs_nonneg _) (by positivity)
    _ ≤ ((X:ℝ)^(0.5714:ℝ) * (D*(X:ℝ)^(0.000001:ℝ))) *
        ((X:ℝ)^(0.281:ℝ) * (D*(X:ℝ)^(0.000001:ℝ))) := by gcongr
    _ = D^2 * ((X:ℝ)^(0.5714:ℝ) * (X:ℝ)^(0.281:ℝ) *
        (X:ℝ)^(0.000001:ℝ) * (X:ℝ)^(0.000001:ℝ)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)) (sq_nonneg _)

theorem trim_pair {X L : ℕ} {D : ℝ} {f g : ℤ → ℝ} (hX : 1 ≤ X)
    (hL : (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ)) (hd : 1 ≤ D)
    (hf : ShortPoly L (D*(X:ℝ)^(0.000001:ℝ)) f)
    (hg : ShortPoly L (D*(X:ℝ)^(0.000001:ℝ)) g)
    {h : ℤ} (hh : h ≠ 0) (hsize : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ))
    {w : 𝓢(ℝ,ℂ)} (hw : ∀ x, |(w x).re| ≤ 1) :
    |realPair w X (trim f) g h - realPair w X f g h| ≤ D^2 * (X:ℝ)^(0.999998:ℝ) ∧
    |realPair w X (trim f) (trim f) h - realPair w X f f h| ≤
      (D^2+D^2) * (X:ℝ)^(0.999998:ℝ) := by
  refine ⟨(trim_left hw _ _ _ _).trans (at_zero hX hL hd hf hg hh hsize),?_⟩
  rw [add_mul]
  exact (trim_double hw _ _ _).trans (add_le_add (at_zero hX hL hd hf hf hh hsize)
    (at_zero hX hL hd hf hf (neg_ne_zero.mpr hh) (by simpa using hsize)))


end
end Linnik2.Skew

end

/- SkewBulk -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

/- Diagonal terms. The sign split and fixed series estimate are from ShiftAverage. -/
def realBulk (X : ℕ) (f : ℤ → ℝ) : ℝ :=
  ∑ n ∈ Icc (-5*(X:ℤ)) (5*X), (f n)^2

private theorem both_signs (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (hz : g 0 = 0) (X : ℕ) :
    (∑ n ∈ Icc (-5*(X:ℤ)) (5*X), g n.natAbs) ≤ 2 * ∑ k ∈ Icc 1 (5*X), g k := by
  let S := Icc (-5*(X:ℤ)) (5*X)
  have half (T : Finset ℤ) (ht : T ⊆ S)
      (hi : Set.InjOn Int.natAbs (T : Set ℤ)) :
      (∑ n ∈ T, g n.natAbs) ≤ ∑ k ∈ Icc 1 (5*X), g k := by
    have he : Icc 0 (5*X) = insert 0 (Icc 1 (5*X)) := by
      ext n
      simp only [mem_insert,mem_Icc]
      omega
    calc
      _ ≤ ∑ k ∈ Icc 0 (5*X), g k := by
        refine sum_le_sum_of_injOn Int.natAbs hi ?_ (fun _ _ => le_rfl)
          (fun _ _ _ => hg _)
        intro k hk
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
        obtain ⟨hl,hr⟩ := mem_Icc.mp (ht hn)
        exact mem_Icc.mpr (by omega)
      _ = _ := by rw [he,sum_insert (by simp),hz,zero_add]
  rw [← sum_filter_add_sum_filter_not _ (fun n => 0 ≤ n),two_mul]
  refine add_le_add (half _ (filter_subset _ _) ?_) (half _ (filter_subset _ _) ?_)
  · intro x hx y hy he
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega
  · intro x hx y hy he
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega
theorem series_bulk (M X : ℕ) (v : ℕ → ℝ) (hx : 1 ≤ X) :
    realBulk X (series M v) ≤ (11 : ℝ) * X * (∑ j ∈ Icc 1 M, |v j|)^2 := by
  have hb (n : ℤ) : |series M v n| ≤ ∑ j ∈ Icc 1 M, |v j| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    split
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _
  calc
    _ ≤ ∑ _ ∈ Icc (-5*(X:ℤ)) (5*X), (∑ j ∈ Icc 1 M, |v j|)^2 := by
      refine sum_le_sum fun n _ => ?_
      nth_rw 1 [← sq_abs (series M v n)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb n) 2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hc : (Icc (-5*(X:ℤ)) (5*X)).card ≤ 11*X := by
        rw [Int.card_Icc]
        omega
      exact_mod_cast hc

theorem mesh_bulk (u v : ℝ → ℝ) (R X : ℕ) :
    realBulk X (trim (mesh u v R)) ≤ 2 * ((∑ n ∈ Icc 1 (5*X), |Bsum u R n|^4) +
      ∑ n ∈ Icc 1 (5*X), |Bsum v R n|^4) / (G v R 1)^2 := by
  let g (n : ℕ) : ℝ := if n = 0 then 0 else (Bsum u R n * Bsum v R n)^2 / (G v R 1)^2
  have h0 : g 0 = 0 := by simp [g]
  have hg (n : ℕ) : 0 ≤ g n := by unfold g; split <;> positivity
  calc
    _ = ∑ n ∈ Icc (-5*(X:ℤ)) (5*X), g n.natAbs := by
      refine sum_congr rfl fun n _ => ?_
      by_cases hn : n = 0
      · simp [hn,trim,h0]
      · simp only [trim,ite_eq_right hn,mesh,div_pow,g,Int.natAbs_eq_zero]
    _ ≤ _ := by
      refine (both_signs g hg h0 X).trans ?_
      rw [mul_div_assoc,← sum_add_distrib,sum_div]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun n hn => ?_) (by norm_num)
      have hp := (mem_Icc.mp hn).1
      simp only [g,ite_eq_right (Nat.ne_of_gt hp),Even.pow_abs (by decide : Even 4)]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      generalize Bsum u R n = a
      generalize Bsum v R n = b
      linarith only [sq_nonneg (a^2-b^2),sq_nonneg (a*b)]


end
end Linnik2.Skew

end

/- RowBulk -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

lemma Controlled.le (h : Controlled R F) (hr : R ≤ X) {n : ℤ} (hn : n ≠ 0) :
    |F n| ≤ tau n.natAbs * mass X := by
  obtain ⟨M,f,hm,hf,rfl⟩ := h
  exact pulse_abs (hm.trans (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hr))) hf hn

lemma cheap : ∀ᶠ X : ℕ in atTop, mass X ≤ 2*log X := by
  obtain ⟨C,_,hc⟩ := mass_asymptotic
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,hl.eventually_ge_atTop C] with X hx ht
  change C ≤ log X at ht
  linarith [(abs_le.mp (hc (by exact_mod_cast hx : (1:ℝ) ≤ X))).2]

lemma Paired.le (h : Paired X F) (H : Large X) (hc : mass X ≤ 2*log X) (n : ℤ) :
    |trim F n| ≤ tau n.natAbs ^ 2 * (4*log X) := by
  obtain ⟨F,G,hf,hg,rfl⟩ := h
  have hp : 0 < log X := by linarith [H.log]
  have ht := tau_nonneg n.natAbs
  by_cases hn : n = 0
  · rw [trim,ite_eq_left hn,abs_zero]; positivity
  obtain ⟨_,hl,hs⟩ := H.lengths
  have hb := mul_le_mul_of_nonneg_left hc ht
  rw [trim,ite_eq_right hn,normalize,abs_div,abs_of_pos hp,Pi.mul_apply,abs_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul
    ((hf.le (hl.trans H.length_le) hn).trans hb) ((hg.le (hs.trans H.length_le) hn).trans hb)
      (abs_nonneg _) (by positivity)) hp.le).trans_eq ?_
  field_simp
  ring

private theorem both_signs (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (hz : g 0 = 0) (X : ℕ) :
    (∑ n ∈ Icc (-5*(X:ℤ)) (5*X), g n.natAbs) ≤ 2 * ∑ k ∈ Icc 1 (5*X), g k := by
  let S := Icc (-5*(X:ℤ)) (5*X)
  have half (T : Finset ℤ) (ht : T ⊆ S)
      (hi : Set.InjOn Int.natAbs (T : Set ℤ)) :
      (∑ n ∈ T, g n.natAbs) ≤ ∑ k ∈ Icc 1 (5*X), g k := by
    have he : Icc 0 (5*X) = insert 0 (Icc 1 (5*X)) := by
      ext n
      simp only [mem_insert,mem_Icc]
      omega
    calc
      _ ≤ ∑ k ∈ Icc 0 (5*X), g k := by
        refine sum_le_sum_of_injOn Int.natAbs hi ?_ (fun _ _ => le_rfl)
          (fun _ _ _ => hg _)
        intro k hk
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
        obtain ⟨hl,hr⟩ := mem_Icc.mp (ht hn)
        exact mem_Icc.mpr (by omega)
      _ = _ := by rw [he,sum_insert (by simp),hz,zero_add]
  rw [← sum_filter_add_sum_filter_not _ (fun n => 0 ≤ n),two_mul]
  refine add_le_add (half _ (filter_subset _ _) ?_) (half _ (filter_subset _ _) ?_)
  · intro x hx y hy he
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega
  · intro x hx y hy he
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega

lemma Paired.bulk (h : Paired X F) (H : Large X) (hc : mass X ≤ 2*log X) :
    realBulk X (trim F) ≤ 2 * ((5*X:ℕ)*(1+log (5*X:ℕ))^16 * (4*log X)^2) := by
  let g := fun n => tau n ^ 4 * (4*log X)^2
  have hg (n) : 0 ≤ g n := mul_nonneg (by positivity) (sq_nonneg _)
  have hz : g 0 = 0 := by simp [g,tau]
  refine le_trans (b:=∑ n ∈ Icc (-5*(X:ℤ)) (5*X), g n.natAbs) ?_ ?_
  · refine sum_le_sum fun n _ => ?_
    have e := h.le H hc n
    exact (sq_le_sq' ((abs_le.mp e).1) (abs_le.mp e).2).trans_eq (by unfold g; ring)
  · refine (both_signs g hg hz X).trans ?_
    unfold g
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (fourth _) (sq_nonneg _)) zero_le_two


end
end Linnik2.Skew.Band.Mean

end

/- RowSmall -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

theorem narrow {L : ℕ} {h : ℤ} (hX : 1 ≤ X)
    (hL : (L:ℝ) ≤ (X:ℝ)^(0.5999:ℝ)) (hr : (R:ℝ) ≤ (X:ℝ)^(0.125:ℝ))
    (hh : h ≠ 0) (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)) :
    High.Range X h L R R := by
  have x : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have y := zero_lt_one.trans_le x
  refine ⟨hh,?_,ha,?_,?_,le_rfl,hL.trans (Real.rpow_le_rpow_of_exponent_le x (by norm_num)),?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast ha.trans (Real.rpow_le_self_of_one_le x (by norm_num))
  · exact_mod_cast hL.trans (Real.rpow_le_self_of_one_le x (by norm_num))
  · exact_mod_cast hr.trans (Real.rpow_le_self_of_one_le x (by norm_num))
  · refine (mul_self_le_mul_self (by positivity) hr).trans ?_
    rw [← Real.rpow_add y]
    exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)
  · refine (mul_le_mul hL hr (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add y]
    exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)
  · calc
      _ ≤ ((X:ℝ)^(0.5999:ℝ))^3*((X:ℝ)^(0.125:ℝ))^3*((X:ℝ)^(0.125:ℝ)) := by gcongr
      _ ≤ _ := by
        simp only [← Real.rpow_mul_natCast y.le, ← Real.rpow_add y]
        exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)
  · calc
      _ ≤ ((X:ℝ)^(0.5999:ℝ))*((X:ℝ)^(0.125:ℝ))^4*((X:ℝ)^(0.125:ℝ)) := by gcongr
      _ ≤ _ := by
        simp only [← Real.rpow_mul_natCast y.le, ← Real.rpow_add y]
        exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)
  · calc
      _ ≤ (X:ℝ)^(0.125:ℝ)*((X:ℝ)^(0.125:ℝ))^2 := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast y.le, ←Real.rpow_add y]
        exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)
  · refine (mul_le_mul hr hL (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add y]
    exact Real.rpow_le_rpow_of_exponent_le x (by norm_num)


end
end Linnik2.Skew.Band.Mean

end

/- RowCross -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

lemma Short_extend {B : ℝ} (h : ShortPoly R B F) (hb : 0 ≤ B) (hr : R ≤ S) :
    ShortPoly S B F := by
  obtain ⟨a,rfl,ha⟩ := h
  refine ⟨_,(pad_series hr a).symm,fun q hq => ?_⟩
  split
  next he => exact ha q (mem_Icc.mpr ⟨(mem_Icc.mp hq).1,he⟩)
  next => rwa [abs_zero]

theorem cross (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ {T L R : ℕ} {h : ℤ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      (L:ℝ) ≤ (X:ℝ)^(0.5999:ℝ) → (R:ℝ) ≤ (X:ℝ)^(0.125:ℝ) →
      2 ≤ R → R ≤ L → 1 ≤ T → (∀ d ∈ Icc 1 L, d ∣ T) →
      ∀ {B D : ℝ} {f g : ℤ → ℝ}, 0 ≤ B → 0 ≤ D → ShortPoly L B f → ShortPoly R D g →
      ‖gap w X T h f g‖ ≤ B * D * (K * (X:ℝ)^(0.999997:ℝ)) := by
  obtain ⟨K,hK,hk⟩ := High.shifted w hw
  refine ⟨K,hK,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X e hX
  rintro T L R h hh ha hL hR hr hl ht hm B D f g hB hD ⟨α,rfl,hα⟩ ⟨b,rfl,hb⟩
  let β (n : ℕ) := if n ≤ R then b n else 0
  have hz : ∀ n, R < n → β n = 0 := fun _ hn => ite_eq_right (not_le.mpr hn)
  rw [← pad_series hl b,gap_lift w hw hX ht hm,short_bilinear hr hl _ β hz]
  have hc := e (narrow hX hL hR hh ha) hB hD zero_le_one
    (fun q => α q) (fun a => β a) (fun l => if l = 1 then 1 else 0)
    (fun q hq => by simpa using hα q hq)
    (fun a ha' => by simpa [β,(mem_Icc.mp ha').2] using hb a ha')
    (fun _ _ => by split <;> simp)
  rw [mul_one] at hc
  exact hc


end
end Linnik2.Skew.Band.Mean

end

/- RowPoly -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

lemma Controlled.short (h : Controlled R F) {B : ℝ} (hb : Budget R B) (hr : 2 ≤ R) :
    ShortPoly R (B^3) F := by
  obtain ⟨M,f,hm,hf,rfl⟩ := h
  have ha (x : ℝ) : |pack R M f x| ≤ 1 := by
    unfold pack
    split
    next he => exact hf _ he.2
    next => simp
  refine ⟨coef (pack R M f) R,?_,fun _ hq => hb.coefficient ha hq⟩
  funext n
  rw [←bsum_series _ hr (pack_zero _ _ _),pack_sum hr hm]

lemma Paired.short (h : Paired X F) (H : Large X) {B : ℝ} (hb : Budget X B) :
    ShortPoly (length X) (B^8) F := by
  obtain ⟨F,G,hf,hg,rfl⟩ := h
  obtain ⟨hs,hl,hr⟩ := H.lengths
  obtain ⟨α,rfl,hα⟩ := hf.short (hb.smaller (hl.trans H.length_le)) H.lower
  obtain ⟨β,rfl,hβ⟩ := hg.short (hb.smaller (hr.trans H.length_le)) hs
  let c := prodCoef (limit X) (smoothLength X) α β
  refine ⟨fun q => c q / log X,?_,?_⟩
  · funext n
    rw [normalize,Pi.mul_apply,←prod_series,length]
    change series _ c n / _ = _
    simp only [series,sum_div]
    exact sum_congr rfl fun _ _ => by split <;> simp
  · intro q hq
    have h1 : 1 ≤ log X := by linarith [H.log]
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le h1)]
    exact (div_le_self (abs_nonneg _) h1).trans
      (prod_cost (j:=3) (k:=3) hb (Icc_subset_Icc le_rfl H.length_le hq) hα hβ)

theorem coefficients :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ F, Paired X F →
      ShortPoly (length X) (C*(X:ℝ)^(0.000001:ℝ)) F := by
  obtain ⟨D,hD,hd⟩ := budget_exists (0.000001/8) (by norm_num)
  refine ⟨D^8,one_le_pow₀ hD,?_⟩
  filter_upwards [large,eventually_ge_atTop 2] with X h hx
  intro F hf
  have e := hf.short h (hd X hx)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (0.000001/8:ℝ)*(↑(8:ℕ):ℝ) = 0.000001 by norm_num] at e
  exact e


end
end Linnik2.Skew.Band.Mean

end

/- RowEnds -/
section
namespace Linnik2.Skew.Band.Mean
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

theorem at_origin {X L : ℕ} {D : ℝ} {f g : ℤ → ℝ} (hX : 1 ≤ X)
    (hL : (L:ℝ) ≤ (X:ℝ)^(0.5999:ℝ)) (hd : 1 ≤ D)
    (hf : ShortPoly L (D*(X:ℝ)^(0.000001:ℝ)) f)
    (hg : ShortPoly L (D*(X:ℝ)^(0.000001:ℝ)) g)
    {h : ℤ} (hh : h ≠ 0) (hsize : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)) :
    |f 0| * |g h| ≤ D^2 * (X:ℝ)^(0.999999:ℝ) := by
  have hp : 0 < (X:ℝ) := by positivity
  have h₁ : 0 ≤ D*(X:ℝ)^(0.000001:ℝ) := by positivity
  calc
    _ ≤ (L * (D*(X:ℝ)^(0.000001:ℝ))) * (h.natAbs * (D*(X:ℝ)^(0.000001:ℝ))) :=
      mul_le_mul (hf.eval h₁ _) (hg.eval_ne h₁ hh) (abs_nonneg _) (by positivity)
    _ ≤ ((X:ℝ)^(0.5999:ℝ) * (D*(X:ℝ)^(0.000001:ℝ))) *
        ((X:ℝ)^(0.0627:ℝ) * (D*(X:ℝ)^(0.000001:ℝ))) := by gcongr
    _ = D^2 * ((X:ℝ)^(0.5999:ℝ) * (X:ℝ)^(0.0627:ℝ) *
        (X:ℝ)^(0.000001:ℝ) * (X:ℝ)^(0.000001:ℝ)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)) (sq_nonneg _)

theorem trim_large {X L : ℕ} {D : ℝ} {f g : ℤ → ℝ} (hX : 1 ≤ X)
    (hL : (L:ℝ) ≤ (X:ℝ)^(0.5999:ℝ)) (hd : 1 ≤ D)
    (hf : ShortPoly L (D*(X:ℝ)^(0.000001:ℝ)) f)
    (hg : ShortPoly L (D*(X:ℝ)^(0.000001:ℝ)) g)
    {h : ℤ} (hh : h ≠ 0) (hsize : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ))
    {w : 𝓢(ℝ,ℂ)} (hw : ∀ x, |(w x).re| ≤ 1) :
    |realPair w X (trim f) g h - realPair w X f g h| ≤ D^2 * (X:ℝ)^(0.999999:ℝ) ∧
    |realPair w X (trim f) (trim f) h - realPair w X f f h| ≤
      (D^2+D^2) * (X:ℝ)^(0.999999:ℝ) := by
  refine ⟨(trim_left hw _ _ _ _).trans (at_origin hX hL hd hf hg hh hsize),?_⟩
  rw [add_mul]
  exact (trim_double hw _ _ _).trans (add_le_add (at_origin hX hL hd hf hf hh hsize)
    (at_origin hX hL hd hf hf (neg_ne_zero.mpr hh) (by simpa using hsize)))


end
end Linnik2.Skew.Band.Mean

end

/- RowSignals -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

def IsRow (u : ℝ → ℝ) (X : ℕ) (F : ℤ → ℝ) :=
  F = normalize X (initial u X) ∨ ∃ j < 75, F = normalize X (rowSeries u j X)

lemma IsRow.paired (h : IsRow u X F) (H : Large X) (hu : Shape u) : Paired X F := by
  rcases h with rfl|⟨i,hi,rfl⟩
  · exact initial_paired hu H.log
  · exact row_paired hu hi H.log

theorem shifted_row (hu : Shape u) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {h : ℤ} {F : ℤ → ℝ},
      IsRow u X F → h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap w X T h F F‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := initial_gap hu w hw
  obtain ⟨D,hD,hd⟩ := row_gap hu w hw
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hc,hd,large] with X e₁ e₂ H
  have h1 : 1 ≤ log X := by linarith [H.log]
  rintro T h F (rfl|⟨i,hi,rfl⟩) hh ha ht hm
  · exact (gap_div_bound _ _ _ _ _ _ h1 h1).trans
      ((e₁ hh ha ht hm).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hD.le) (by positivity)))
  · exact (gap_div_bound _ _ _ _ _ _ h1 h1).trans
      ((e₂ hi hh ha ht hm).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC.le) (by positivity)))


end
end Linnik2.Skew.Band.Mean

end

/- RowPeriodic -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

lemma Short_period {T : ℕ} {D : ℝ} (hf : ShortPoly R D F) (ht : ∀ d ∈ Icc 1 R, d ∣ T) :
    Function.Periodic F (T:ℤ) := by
  obtain ⟨a,rfl,_⟩ := hf
  intro n
  refine sum_congr rfl fun d hd => ?_
  simp only [dvd_add_left (Int.natCast_dvd_natCast.mpr (ht d hd))]

def coeff (q d : ℕ) : ℝ :=
  if d ∣ q then (ArithmeticFunction.moebius (q/d):ℝ) * d else 0

lemma div_ram {q : ℕ} (hq : q ∈ Icc 1 R) (n : ℤ) :
    (ramSum q n.natAbs : ℝ) = series R (coeff q) n := by
  obtain ⟨hp,hR⟩ := mem_Icc.mp hq
  have he : (q.gcd n.natAbs).divisors = (Icc 1 R).filter (fun d => d ∣ q ∧ d ∣ n.natAbs) := by
    ext d
    have hg := Nat.gcd_pos_of_pos_left n.natAbs hp
    rw [Nat.mem_divisors,mem_filter,mem_Icc,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hp,(Nat.le_of_dvd hp h.1.1).trans hR⟩,h.1⟩,
      fun h => ⟨h.2,hg.ne'⟩⟩
  rw [ramSum,he,sum_filter,Int.cast_sum,series]
  refine sum_congr rfl fun d _ => ?_
  simp only [Int.natCast_dvd]
  by_cases a : d ∣ q <;> by_cases b : d ∣ n.natAbs <;> simp [coeff,a,b]

theorem ram_poly {S : Finset ℕ} (hs : S ⊆ Icc 1 R) (w : ℕ → ℝ)
    {B : ℝ} (hb : 0 ≤ B) (hw : ∀ q ∈ S, |w q| ≤ B) :
    ShortPoly R (R*(B*R)) (fun n => ∑ q ∈ S, w q * (ramSum q n.natAbs:ℝ)) := by
  refine ⟨fun d => ∑ q ∈ S, w q * coeff q d,?_,?_⟩
  · funext n
    calc
      _ = ∑ q ∈ S, w q * series R (coeff q) n :=
        sum_congr rfl fun q hq => by rw [div_ram (hs hq)]
      _ = _ := by
        simp only [series,mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun d _ => by by_cases h : (d:ℤ) ∣ n <;> simp [h]
  · intro d hd
    have hc : S.card ≤ R := (card_le_card hs).trans (by simp)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _q ∈ S, B*(R:ℝ) := by
        refine sum_le_sum fun q hq => ?_
        rw [abs_mul]
        refine mul_le_mul (hw q hq) ?_ (abs_nonneg _) hb
        unfold coeff
        split
        · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
          have ha : |(ArithmeticFunction.moebius (q/d):ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          exact (mul_le_of_le_one_left (Nat.cast_nonneg _) ha).trans
            (Nat.cast_le.mpr (mem_Icc.mp hd).2)
        · rw [abs_zero]; positivity
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr


end
end Linnik2.Skew.Band.Mean

end

/- RowDiagonal -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

theorem Paired.diag (h : Paired X F) (H : Large X) (hc : mass X ≤ 2*log X) :
    realBulk X (trim F) ≤ (160*3^16) * X * log X^18 := by
  have h0 : 1 ≤ log X := by linarith [H.log]
  have hx := H.pos
  have hh : 1 + log (↑(5*X:ℕ)) ≤ 3 * log X := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ)),H.log]
  have hh' := log_natCast_nonneg (5*X)
  refine (h.bulk H hc).trans ?_
  calc
    _ ≤ 2 * (((5*X:ℕ):ℝ)*(3*log X)^16 * (4*log X)^2) := by gcongr
    _ = _ := by push_cast; ring

theorem fixed_diag {D : ℝ} (h : ShortPoly R D F) (H : Large X) :
    realBulk X F ≤ (11 * (R*D)^2) * X * log X^18 := by
  obtain ⟨a,rfl,ha⟩ := h
  have hd : (∑ j ∈ Icc 1 R, |a j|) ≤ R*D := by
    refine (sum_le_sum ha).trans ?_
    simp
  have hp : 0 ≤ ∑ j ∈ Icc 1 R, |a j| := sum_nonneg fun _ _ => abs_nonneg _
  refine (series_bulk R X a H.pos).trans ?_
  calc
    _ ≤ 11*X*(R*D)^2 := by gcongr
    _ = (11*(R*D)^2)*X := by ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [H.log]))

theorem diagonal (R : ℕ) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {F W : ℤ → ℝ}, Paired X F → ShortPoly R D W →
      realBulk X (trim F) + realBulk X W ≤ C * X * log X^18 := by
  refine ⟨160*3^16 + 11*(R*D)^2,by positivity,?_⟩
  filter_upwards [large,cheap] with X H hc
  intro F W hf hw
  rw [add_mul,add_mul]
  exact add_le_add (hf.diag H hc) (fixed_diag hw H)


end
end Linnik2.Skew.Band.Mean

end

/- RowCompare -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

lemma long_enough (R : ℕ) : ∀ᶠ X : ℕ in atTop,
    R ≤ length X ∧ (R:ℝ) ≤ (X:ℝ)^(0.125:ℝ) := by
  have ht := (tendsto_rpow_atTop (by norm_num [size,a] : (0:ℝ) < size a)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (R:ℝ),large] with X he H
  change (R:ℝ) ≤ (X:ℝ)^size a at he
  have hx := H.pos
  refine ⟨le_trans ?_ H.lengths.2.2,he.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hx) (by norm_num [size,a]))⟩
  rw [Real.rpow_def_of_pos (by positivity),mul_comm] at he
  exact Nat.le_floor he

def Loose (X : ℕ) (C : ℝ) (F : ℤ → ℝ) :=
  ShortPoly (length X) (C*(X:ℝ)^(0.000001:ℝ)) F

theorem two_polys (R : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ {F W : ℤ → ℝ},
      Paired X F → ShortPoly R D W → Loose X B F ∧ Loose X B W := by
  obtain ⟨A,hA,ha⟩ := coefficients
  refine ⟨A+D,le_add_of_le_of_nonneg hA hD,?_⟩
  filter_upwards [ha,long_enough R,large] with X he hl H
  intro F W hf hw
  refine ⟨(he F hf).weaken (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD)
    (by positivity)),(Short_extend hw hD hl.1).weaken ?_⟩
  exact (le_add_of_nonneg_left (zero_le_one.trans hA)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow
      (by exact_mod_cast H.pos) (by norm_num)))

theorem term_cross (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    (R : ℕ) (D B : ℝ) (hr : 2 ≤ R) (hd : 1 ≤ D) (hb : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {h : ℤ} {F W : ℤ → ℝ},
      Loose X B F → ShortPoly R D W → h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap w X T h F W‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨K,hK,hk⟩ := cross w hw
  refine ⟨B*D*K,by positivity,?_⟩
  filter_upwards [hk,large,long_enough R] with X e H ht
  intro T h F W hf hW hh ha hT hm
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast H.pos
  have hp := zero_lt_one.trans_le hx
  refine (e hh ha H.level ht.2 hr ht.1 hT (fun d hd' =>
    hm d (Icc_subset_Icc le_rfl H.length_le hd')) (by positivity) (by positivity) hf hW).trans ?_
  calc
    _ = B*D*K*((X:ℝ)^(0.000001:ℝ)*(X:ℝ)^(0.999997:ℝ)) := by ring
    _ ≤ _ := by
      rw [←Real.rpow_add hp]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
        (by norm_num)) (by positivity)


end
end Linnik2.Skew.Band.Mean

end

/- RowReady -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}

def GoodStep (X : ℕ) (h : ℤ) := h ≠ 0 ∧ (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)

def Ready (w : 𝓢(ℝ,ℂ)) (X T : ℕ) (F W : ℤ → ℝ) (E : ℝ) : Prop :=
  ∀ h : ℤ, GoodStep X h →
    ‖gap w X T h F F‖ ≤ E ∧ ‖gap w X T h F W‖ ≤ E ∧ ‖gap w X T h W W‖ ≤ E ∧
    |realPair w X (trim F) W h - realPair w X F W h| ≤ E ∧
    |realPair w X (trim F) (trim F) h - realPair w X F F h| ≤ E

theorem ready (hu : Shape u) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    (hw' : ∀ x : ℝ, |(w x).re| ≤ 1) (R : ℕ) (D : ℝ) (hr : 2 ≤ R) (hd : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {F W : ℤ → ℝ},
      IsRow u X F → ShortPoly R D W → 1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      Function.Periodic F (T:ℤ) ∧ Function.Periodic W (T:ℤ) ∧
      Ready w X T F W (C*(X:ℝ)^(0.999999:ℝ)) := by
  obtain ⟨B,hB,hb⟩ := two_polys R D (zero_le_one.trans hd)
  obtain ⟨C,hC,hc⟩ := term_cross w hw R D B hr hd hB
  obtain ⟨Y,hY,hy⟩ := shifted_row hu w hw
  let E := C + Y + (B^2+B^2)
  have hc' : C ≤ E := by unfold E; linarith [sq_nonneg B]
  have hy' : Y ≤ E := by unfold E; linarith [sq_nonneg B]
  have ht' : B^2+B^2 ≤ E := by unfold E; linarith
  have h1 : B^2 ≤ E := (le_add_of_nonneg_right (sq_nonneg B)).trans ht'
  refine ⟨E,hC.trans_le hc',?_⟩
  filter_upwards [hb,hc,hy,large] with X e k y H
  intro T F W hf hw₀ hT hm
  obtain ⟨a,b⟩ := e (hf.paired H hu) hw₀
  have he (d) (hd' : d ∈ Icc 1 (length X)) := hm d (Icc_subset_Icc le_rfl H.length_le hd')
  refine ⟨Short_period a he,Short_period b he,?_⟩
  rintro h ⟨hh,ha⟩
  obtain ⟨e₁,e₂⟩ := trim_large H.pos H.level hB a b hh ha hw'
  have mul {q : ℝ} (h : q ≤ E) := mul_le_mul_of_nonneg_right h
    (show 0 ≤ (X:ℝ)^(0.999999:ℝ) by positivity)
  exact ⟨(y hf hh ha hT hm).trans (mul hy'),(k a hw₀ hh ha hT hm).trans (mul hc'),
    (k b hw₀ hh ha hT hm).trans (mul hc'),e₁.trans (mul h1),e₂.trans (mul ht')⟩


end
end Linnik2.Skew.Band.Mean

end
