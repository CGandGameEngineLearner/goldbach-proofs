import Conjectures.TriangleLogSaving.Am15.Z21AllMean
import Conjectures.TriangleLogSaving.Am15.Z18AimLip

section PartNormalize
noncomputable section
namespace Many
open Osc
open MeasureTheory
variable {G : ℂ → ℂ} {K : ℕ} {t E L h ε : ℝ} {b : Base} {g : Grid K}

lemma Chamber.eps (ha : Chamber g b) (he : 0 < ε) (hc : ε⁻¹ ≤ b.w 1) :
    b.w 2399601 ≤ ε * Real.log K := by
  rw [ha.log,← div_le_iff₀' he,div_eq_inv_mul]
  exact b.mul_le hc le_rfl (b.nn _) (by decide)

lemma all_windows (p : Pane K t E L) (ha : Chamber g b) (hg : Rsv.IsLogGamma G)
    (hf : L/Real.log K ≤ b.w 3000000) (hh : Real.log K ≤ h)
    (he : 0 < ε) (hc : ε⁻¹ ≤ b.w 1) (u v : Tune) :
    |(∫ x, obsAt G K g.Q t E L u x ∂Osc.law K) - ∫ x, obsAt G K g.Q t E L v x ∂Osc.law K| ≤
      ε * (E*h/Real.pi) := by
  apply ((window_law p ha hg hf).total ha u v).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (p.norm_low hh) he.le)
  rw [mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (ha.eps he hc) p.kp.le
end Many
end
end PartNormalize

section PartTwist
noncomputable section
namespace Many
open Osc Finset MeasureTheory
open PrimeRows (X P coord angle)
variable {K Q : ℕ} {S : Finset ℕ} {G : ℂ → ℂ} {t E L : ℝ}

def correction (S : Finset ℕ) (d : Tune) (n : ℕ) :=
  ∑ p ∈ S, if n.factorization p ≥ 2 then d p (n.factorization p) else 0
def modify (S : Finset ℕ) (d : Tune) : Tune :=
  fun p j => if p ∈ S then (if j ≥ 2 then d p j else 0) else 0

lemma restriction (hs : S ⊆ P Q) (d : Tune) (n : ℕ) :
    biasAngle Q (modify S d) n = correction S d n := by
  have he : (P Q).filter (· ∈ S) = S := by ext1; simp only [mem_filter];exact and_iff_right_of_imp (@hs _)
  conv_rhs => rw [correction,← he]
  rw [sum_filter]
  rw [← sum_attach]
  rfl

lemma phase_exact (hs : S ⊆ P Q) (d : Tune) (x : X K) :
    phase Q (lifted x (modify S d)) x = angle Q x + correction S d := by
  funext n
  rw [phase,Pi.add_apply,Pi.add_apply,← restriction hs,angle,spinAngle,← sum_attach]
  simp only [biasAngle,lifted,sum_add_distrib,← mul_sum]
  change _ + (2*Real.pi*(∑ p : Pr Q, (n.factorization p:ℝ)*coord x p) + _) = _
  rw [show (P Q).attach = (univ : Finset (Pr Q)) from rfl]
  rw [mul_add (2*Real.pi)]
  ring

def rawObs (G : ℂ → ℂ) (K Q : ℕ) (S : Finset ℕ) (t E L : ℝ) (d : Tune) (x : X K) :=
  ∑ j ∈ range K, oneWindow t E (E/K) L (peak t (E/K) j)
    (field G K (angle Q x + correction S d))

lemma obs_eq (hs : S ⊆ P Q) (d : Tune) :
    rawObs G K Q S t E L d = obsAt G K Q t E L (modify S d) := by
  funext x
  simp only [rawObs,obsAt,windowAt,rnd,phase_exact hs]
end Many
end
end PartTwist

section PartChooseGrid
noncomputable section
namespace Many
open Osc Finset
variable {K Q : ℕ} {b : Base} {M : ℝ}

structure Limits (g : Grid K) (M : ℝ) : Prop where
  lower : M ≤ point g.Q g.m
  upper : (point g.Q g.m:ℝ) ≤ 5*M
  endLo : K/M ≤ point g.Q g.n
  endHi : (point g.Q g.n:ℝ) ≤ 3*(K/M)

lemma choose_row (hm : (step Q:ℝ) ≤ M) :
    ∃ m : ℕ, 1 ≤ m ∧ M ≤ point Q m ∧ (point Q m:ℝ) ≤ 3*M := by
  have hp := step_pos' Q
  have hh := Nat.le_ceil (M/step Q)
  have hi := Nat.ceil_lt_add_one (div_nonneg (hp.le.trans hm) hp.le)
  have hf : 1 ≤ M/(step Q:ℝ) := (one_le_div hp).mpr hm
  refine ⟨⌈M/step Q⌉₊,by exact_mod_cast hf.trans hh,?_⟩
  unfold point
  push_cast
  have hu := mul_lt_mul_of_pos_left hi hp
  rw [mul_add,mul_div_cancel₀ _ hp.ne'] at hu
  have hv := (div_le_iff₀' hp).mp hh
  constructor <;> linarith [step_real Q]

lemma grid_exists (hq : 2 ≤ Q) (hh : 4 ≤ Real.log K)
    (hm : step Q * Real.log K ≤ M) (ht : 3 ≤ M) (hk : 5*M*M ≤ K) :
    ∃ g : Grid K, g.Q = Q ∧ Limits g M := by
  have hp : 0 < M := by linarith
  have hs := (le_mul_of_one_le_right (step_pos' Q).le
    (show 1 ≤ Real.log K by linarith)).trans hm
  obtain ⟨m,hi,hu,hv⟩ := choose_row hs
  have hz : 5*M ≤ K/M := (le_div_iff₀ hp).mpr hk
  obtain ⟨n,_,hw,hx⟩ := choose_row (show (step Q:ℝ) ≤ K/M by linarith)
  have hx' : (point Q n:ℝ) ≤ K := hx.trans (by
    rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm (K:ℝ)]
    exact mul_le_mul_of_nonneg_right ht (by positivity))
  have hy : m ≤ n := (point_strict Q).le_iff_le.mp (Nat.cast_le.mp (hv.trans (by linarith)))
  exact ⟨⟨Q,hq,m,n,hi,hy,Nat.cast_le.mp hx',hm.trans hu,by linarith,hh⟩,rfl,hu,by
    change (point Q m:ℝ) ≤ 5*M;linarith,hw,hx⟩
end Many
end
end PartChooseGrid

section PartGridBounds
noncomputable section
namespace Many
open Osc
open Finset
variable {K : ℕ} {b : Base} {M : ℝ} {g : Grid K}

lemma Limits.wide (a : Limits g M) (hl : 2 ≤ Real.log K)
    (hu : 3*Real.log K^8 ≤ M) : WideBand g := by
  have hp : 0 < M := lt_of_lt_of_le (by have := g.logpos;positivity) hu
  intro r hr ht
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hx : (r:ℝ) ≤ 3*(K/M) := (Nat.cast_le.mpr ht.le).trans a.endHi
  apply (mul_le_mul_of_nonneg_right hx (pow_nonneg g.logpos.le 8)).trans
  rw [show 3*((K:ℝ)/M)*Real.log K^8 = K*(3*Real.log K^8)/M by ring,div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

lemma Limits.end_log (a : Limits g M) (hm' : 1 ≤ M) (hk : (0:ℝ) < K) :
    Real.log K - Real.log (point g.Q g.n) ≤ Real.log M := by
  have hm := zero_lt_one.trans_le hm'
  have hn : (0:ℝ) < point g.Q g.n := Nat.cast_pos.mpr (point_pos _ _)
  rw [← Real.log_div hk.ne' hn.ne', Real.log_le_log_iff (div_pos hk hn) hm,
    div_le_iff₀ hn,mul_comm]
  exact (div_le_iff₀ hm).mp a.endLo

lemma Limits.debt (a : Limits g (b.w 3000000000000)) (hr : Rich b) (hk : (0:ℝ) < K) :
    g.debt ≤ b.w 1 := by
  have hm := a.upper.trans (b.mul_le (hr.num (by norm_num)) le_rfl (b.nn _)
    (k := 3000000000001) le_rfl)
  have hx := (Real.log_le_log (Nat.cast_pos.mpr (point_pos _ _)) hm).trans (hr.log_cap (by decide))
  have hy := (a.end_log (b.ge (by decide)) hk).trans (hr.log_cap (by decide))
  unfold Grid.debt
  linarith only [hx,hy,hr.cash]

lemma Limits.size (a : Limits g (b.w 3000000000000)) : ∀ r ∈ g.body,
    b.w 1200000000000 ≤ Real.sqrt (r:ℝ) := by
  intro r hr
  apply Real.le_sqrt_of_sq_le
  rw [b.pow]
  exact (b.le (by decide)).trans (a.lower.trans (Nat.cast_le.mpr (g.body_mem.mp hr).1))
end Many
end
end PartGridBounds

section PartSupply
noncomputable section
namespace Many
open Osc Finset
variable {K Q : ℕ} {b : Base}
def flawCost (Q : ℕ) := Real.exp 4*5*270*pot Q

structure Supply (Q : ℕ) (hq : 2 ≤ Q) (b : Base) : Prop where
  fund : Fund b
  rem : rem_wide.choose ≤ b.w 1
  fluct : flawCost Q ≤ b.w 1
  height : Many.height Q ≤ b.w 1
  cap : 4913*pot Q ≤ b.w 1
  guard : guardCost Q ≤ b.w 1
  speed : speedCost Q ≤ b.w 1
  period : (step Q:ℝ) ≤ b.w 1
  rate : fieldRate Q hq ≤ b.w 1
  count : countRate Q hq ≤ b.w 1
  khin : kh 32 ≤ b.w 1

lemma supply_bound (hq : 2 ≤ Q) (ε : ℝ) : ∃ C : ℝ, ∀ b : Base, C ≤ b.x →
    Supply Q hq b ∧ ε⁻¹ ≤ b.w 1 := by
  classical
  obtain ⟨A,hA⟩ := Osc.fund_bound ε
  let s : Finset ℝ := {A,flawCost Q,height Q,4913*pot Q,guardCost Q,speedCost Q,
    (step Q:ℝ),fieldRate Q hq,countRate Q hq,kh 32}
  obtain ⟨C,hC⟩ := s.finite_toSet.bddAbove
  refine ⟨C,fun b hb => ?_⟩
  have hx {r : ℝ} (hr : r ∈ s) : r ≤ b.w 1 := (hC hr).trans (hb.trans_eq b.w1.symm)
  obtain ⟨hf,hr,_,_,he⟩ := hA b ((hC (show A ∈ s by simp [s])).trans hb)
  refine ⟨⟨hf,hr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,he⟩ <;> apply hx <;> simp [s]

lemma flaw_small (hk : (0:ℝ) < K) (ha : flawCost Q ≤ b.w 1) (hv : b.w 1000000000000000 ≤ K) :
    flaw K Q ≤ b.w (-5000000000000) := by
  rw [show flaw K Q = flawCost Q / K by unfold flawCost flaw;ring,div_le_iff₀ hk]
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (b.nn _))
  rw [b.prod]
  exact ha.trans (b.le (by decide))
end Many
end
end PartSupply

section PartRoom
noncomputable section
namespace Many
open Osc Finset Filter
variable {K Q : ℕ} {b : Base}

lemma form_room (hk : (0:ℝ) < K) (hs : 100 ≤ Real.log K) (hl : Real.log K = b.w 2400000)
    (hq : 2 ≤ Q) (s : Supply Q hq b) : ∃ g : Grid K, g.Q = Q ∧ Chamber g b := by
  have hf := s.fund
  have hv := hf.toRich.maximal hk hl
  have ht : 3 ≤ b.w 3000000000000 :=
    (hf.num (show (3:ℝ) ≤ 10^80 by norm_num)).trans (b.le (by decide))
  have h₁ : 5*b.w 3000000000000*b.w 3000000000000 ≤ K := by
    apply le_trans _ hv
    exact b.mul_le (b.mul_le (hf.num (by norm_num)) le_rfl (b.nn _)
      (k := 3000000000001) le_rfl) le_rfl (b.nn _) (by decide)
  obtain ⟨g,he,hg⟩ := grid_exists hq (by linarith : 4 ≤ Real.log K)
    (b.mul_le s.period hl.le (by linarith) (by decide)) ht h₁
  have h₂ : 3*Real.log K^8 ≤ b.w 3000000000000 := by
    rw [hl,b.pow]
    exact b.mul_le (hf.num (by norm_num)) le_rfl (b.nn _) (by decide)
  subst Q
  have hr : Ready g b := ⟨hf.toRich,hl,hg.wide (by linarith) h₂,hg.debt hf.toRich hk,
    hg.size,flaw_small hk s.fluct hv,s.height,s.cap,s.guard,s.speed,s.period,g.prime_bound⟩
  have hx : Reserve g b := ⟨s.rate,s.count,s.khin,(b.le (by decide)).trans hv⟩
  exact ⟨g,rfl,hr,hf,hx,hf.toRich.rem_rate hk hl s.rem,hv⟩

lemma chambers (hq : 2 ≤ Q) (ε : ℝ) :
    ∃ N : ℕ, ∀ K ≥ N, 1000 ≤ K ∧ 100 ≤ Real.log K ∧
      ∃ b : Base, ∃ g : Grid K, g.Q = Q ∧ Chamber g b ∧ ε⁻¹ ≤ b.w 1 := by
  obtain ⟨C,hc⟩ := supply_bound hq ε
  have he := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1000:ℕ),he.eventually (eventually_ge_atTop 100),
    rare_large C,rare_large 2] with K hk hs hy ht
  change 100 ≤ Real.log K at hs
  let b := Base.mk (rareBase (Real.log K)) ht
  obtain ⟨hf,hu⟩ := hc b hy
  have hl : Real.log K = b.w 2400000 := rare_law (by linarith) ht
  obtain ⟨g,he,hg⟩ := form_room (Nat.cast_pos.mpr (by omega)) hs hl hq hf
  exact ⟨hk,hs,b,g,he,hg,hu⟩
end Many
end
end PartRoom

section PartFinalLaw
noncomputable section
namespace Many
open Osc MeasureTheory Finset
open PrimeRows (X)
variable {G : ℂ → ℂ} {K Q : ℕ} {t E L ε : ℝ}

def Conclusion (G : ℂ → ℂ) (K Q : ℕ) (S : Finset ℕ) (t E L ε : ℝ) : Prop :=
  (∀ a, (roots t E L (field G K a)).Finite ∧ ∀ z ∈ roots t E L (field G K a),
    AnalyticAt ℂ (field G K a) z ∧ 0 < analyticOrderNatAt (field G K a) z) ∧
  ∀ d, Integrable (rawObs G K Q S t E L d) (PrimeRows.μ K) ∧
    (∫ x, rawObs G K Q S t E L d x ∂PrimeRows.μ K) -
      (∫ x, rawObs G K Q S t E L 0 x ∂PrimeRows.μ K) ≤ ε * (E*logAt t/Real.pi)

lemma uniform (hg : Rsv.IsLogGamma G) (hq : 2 ≤ Q) (he : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ≤ Q) →
      ∀ (K : ℕ) (t L : ℝ), N ≤ K → Q^2 ≤ K →
      2*Real.pi*K^2 ≤ t → t+2*Real.sqrt t < 2*Real.pi*((K:ℝ)+1)^2 →
      Real.log (2*Real.pi)-3/10 ≤ L-2*logAt t → allowed (logAt t) L →
      Conclusion G K Q S t (2*Real.sqrt t) L ε := by
  obtain ⟨N,hN⟩ := chambers hq ε
  refine ⟨N,?_⟩
  intro S hS K t L hk _ ht ht' hu ha
  obtain ⟨hl,hs,b,g,hgQ,hb,hc⟩ := hN K hk
  subst Q
  have st : SpanTime K t := ⟨hl,hs,ht,ht'⟩
  have p := st.pane hu
  have hf := freq_cap hb.toRich hb.log hs st.log_range.1 st.log_range.2 ha
  have hp : S ⊆ PrimeRows.P g.Q := fun _ hi => PrimeRows.mem.mpr (hS _ hi)
  refine ⟨p.regular hg,fun u => ?_⟩
  have hu' : PrimeRows.μ K = law K := cube_eq.symm
  rw [hu',obs_eq hp u,obs_eq hp 0]
  have hw := window_law p hb hg hf
  exact ⟨hw.obs_int _,(le_abs_self _).trans
    (all_windows p hb hg hf st.log_range.1 he hc (modify S u) (modify S 0))⟩
end Many
end
end PartFinalLaw
