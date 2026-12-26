import Conjectures.TriangleLogSaving.Br01.Z47Center

section PartGridBounds
noncomputable section
namespace Osc
open Finset
variable {K : ℕ} {b : Base} {M : ℝ} {g : Grid K}

lemma Limits.wide (a : Limits g M) (hl : 2 ≤ Real.log K)
    (hu : 3*Real.log K^2 ≤ M) : WideBand g := by
  have hp : 0 < M := by nlinarith
  intro r hr ht
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hx : (r:ℝ) ≤ 3*(K/M) := (Nat.cast_le.mpr ht.le).trans a.endHi
  have he : (r:ℝ)*Real.log K^2 ≤ K := by
    apply (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans
    rw [show 3*((K:ℝ)/M)*Real.log K^2 = K*(3*Real.log K^2)/M by ring,div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hz : Real.log K ≤ Real.sqrt (K/r:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hr',mul_comm];exact he
  refine ⟨?_,(inv_le_inv₀ (g.logpos.trans_le hz) g.logpos).mpr hz⟩
  have hm : (r:ℝ)*4 ≤ K := (mul_le_mul_of_nonneg_left
    (by nlinarith : 4 ≤ Real.log K^2) hr'.le).trans he
  exact_mod_cast hm

lemma Limits.end_log (a : Limits g M) (hm' : 1 ≤ M) (hk : (0:ℝ) < K) :
    Real.log K - Real.log (oddAt g.n) ≤ Real.log M := by
  have hm := zero_lt_one.trans_le hm'
  have hn : (0:ℝ) < oddAt g.n := Nat.cast_pos.mpr (oddAt_pos _)
  rw [← Real.log_div hk.ne' hn.ne', Real.log_le_log_iff (div_pos hk hn) hm,
    div_le_iff₀ hn,mul_comm]
  exact (div_le_iff₀ hm).mp a.endLo

lemma Limits.debt (a : Limits g (b.w 3000000000000)) (hr : Rich b) (hk : (0:ℝ) < K) :
    g.debt ≤ b.w 1 := by
  have hm := a.upper.trans (b.mul_le (hr.num (by norm_num)) le_rfl (b.nn _)
    (k := 3000000000001) le_rfl)
  have hx := (Real.log_le_log (Nat.cast_pos.mpr (oddAt_pos _)) hm).trans (hr.log_cap (by decide))
  have hy := (a.end_log (b.ge (by decide)) hk).trans (hr.log_cap (by decide))
  unfold Grid.debt
  linarith only [hx,hy,hr.cash]

lemma Limits.size (a : Limits g (b.w 3000000000000)) : ∀ r ∈ g.body,
    b.w 1200000000000 ≤ Real.sqrt (r:ℝ) := by
  intro r hr
  apply Real.le_sqrt_of_sq_le
  rw [b.pow]
  exact (b.le (by decide)).trans (a.lower.trans (Nat.cast_le.mpr (g.body_mem.mp hr).1))
end Osc
end
end PartGridBounds

section PartRemRate
noncomputable section
namespace Osc
variable {K : ℕ} {b : Base} {A : ℝ}

lemma Rich.inv_fourth (hr : Rich b) (hk : (0:ℝ) < K) (hl : Real.log K = b.w 2400000) :
    (K:ℝ)^(-1/4:ℝ) ≤ b.w (-5000000000001) := by
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hk _) (b.p _),Real.log_rpow hk,hl]
  have he := hr.log_cap (show 5000000000001 ≤ 1000000000000000 by decide)
  have hh := b.le (show 1 ≤ 2400000 by decide)
  rw [b.w_log] at he ⊢
  push_cast at he ⊢
  linarith only [he,hh,b.nn 1]

lemma Rich.rem_rate (hr : Rich b) (hk : (0:ℝ) < K) (hl : Real.log K = b.w 2400000)
    (ha : rem_wide.choose ≤ b.w 1) (z : ℂ) (hz : Close K z) (k : Bool) :
    ‖small K (Real.log K) z k‖ ≤ b.w (-5000000000000) := by
  have he := rem_wide.choose_spec.2 K z hz
  have hh := b.mul_le ha (hr.inv_fourth hk hl) (by positivity)
    (k := -5000000000000) (by decide)
  cases k
  · exact he.1.trans hh
  have hg : 0 < Real.log K := by linarith [hz.log]
  rw [small,ite_eq_left rfl,norm_mul,norm_div,norm_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hg]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((div_le_iff₀ hg).mpr
    (by linarith [hz.log]))).trans (he.2.trans hh)

def flawRate := Real.exp 4*5*270*4

lemma tiny_flaw (hk : (0:ℝ) < K) (ha : flawRate ≤ b.w 1) (hv : b.w 1000000000000000 ≤ K) :
    flaw K ≤ b.w (-5000000000000) := by
  rw [show flaw K = flawRate / K by unfold flawRate flaw;ring,div_le_iff₀ hk]
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (b.nn _))
  rw [b.prod]
  exact ha.trans (b.le (by decide))
end Osc
end
end PartRemRate

section PartRoom
noncomputable section
namespace Osc
open Finset
variable {K : ℕ} {b : Base}

lemma form_room (hk : (0:ℝ) < K) (hs : 100 ≤ Real.log K) (hl : Real.log K = b.w 2400000)
    (hf : Fund b) (ha : rem_wide.choose ≤ b.w 1) (hy : flawRate ≤ b.w 1)
    (hh : height ≤ b.w 1) : ∃ g : Grid K, Chamber g b := by
  have hv := hf.toRich.maximal hk hl
  have ht : 3 ≤ b.w 3000000000000 :=
    (hf.num (show (3:ℝ) ≤ 10^80 by norm_num)).trans (b.le (by decide))
  have h₁ : 5*b.w 3000000000000*b.w 3000000000000 ≤ K := by
    apply le_trans _ hv
    exact b.mul_le (b.mul_le (hf.num (by norm_num)) le_rfl (b.nn _)
      (k := 3000000000001) le_rfl) le_rfl (b.nn _) (by decide)
  obtain ⟨g,hg⟩ := grid_exists (by linarith : 1 ≤ Real.log K)
    (hl.trans_le (b.le (by decide))) ht h₁
  have h₂ : 3*Real.log K^2 ≤ b.w 3000000000000 := by
    rw [hl,b.pow]
    exact b.mul_le (hf.num (by norm_num)) le_rfl (b.nn _) (by decide)
  exact ⟨g,⟨hf.toRich,hl,hg.wide (by linarith) h₂,hg.debt hf.toRich hk,
    hg.size,tiny_flaw hk hy hv,hh⟩,hf,hf.toRich.rem_rate hk hl ha,hv⟩

lemma fund_bound (ε : ℝ) : ∃ C : ℝ, ∀ b : Base, C ≤ b.x →
    Fund b ∧ rem_wide.choose ≤ b.w 1 ∧ flawRate ≤ b.w 1 ∧ height ≤ b.w 1 ∧ ε⁻¹ ≤ b.w 1 := by
  classical
  let s : Finset ℝ := {10^80,(Nat.factorial 100:ℝ)*3,fieldRate,countRate,frontCost,
    planeCost,mass⁻¹,bill 1,bill 25,rem_wide.choose,flawRate,height,ε⁻¹}
  obtain ⟨C,hC⟩ := s.finite_toSet.bddAbove
  refine ⟨C,fun b hb => ?_⟩
  have hx {r : ℝ} (hr : r ∈ s) : r ≤ b.w 1 := (hC hr).trans (hb.trans_eq b.w1.symm)
  have hu : Rich b := ⟨hx (by simp [s]),hx (by simp [s])⟩
  refine ⟨⟨hu,?_,?_,?_,?_,?_,?_,?_,hu.lg_horizon⟩,?_,?_,?_,?_⟩ <;> apply hx <;> simp [s]
end Osc
end
end PartRoom

section PartAbundant
noncomputable section
namespace Osc
open Filter

def rareBase (y : ℝ) := Real.exp (Real.log y / 2400000)

lemma Base.from_log (b : Base) {y : ℝ} {i : ℤ} (hy : 0 < y)
    (h : Real.log y = i*Real.log b.x) : y = b.w i :=
  Real.log_injOn_pos hy (b.p i) (h.trans (b.w_log i).symm)

lemma rare_law {y : ℝ} (hy : 0 < y) (h : 2 ≤ rareBase y) :
    y = (Base.mk (rareBase y) h).w 2400000 := by
  let b := Base.mk (rareBase y) h
  have he : Real.log b.x = Real.log y / 2400000 := Real.log_exp _
  change y = b.w 2400000
  apply b.from_log hy
  rw [he];push_cast;ring

lemma rare_large (C : ℝ) :
    ∀ᶠ K : ℕ in atTop, C ≤ rareBase (Real.log K) := by
  have he := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [he.eventually (eventually_ge_atTop (2400000*C))] with K h
  change 2400000*C ≤ Real.log (Real.log K) at h
  unfold rareBase
  exact le_trans (by linarith) (Real.add_one_le_exp _)

lemma chambers (ε : ℝ) :
    ∃ N : ℕ, ∀ K ≥ N, 1000 ≤ K ∧ 100 ≤ Real.log K ∧
      ∃ b : Base, ∃ g : Grid K, Chamber g b ∧ ε⁻¹ ≤ b.w 1 := by
  obtain ⟨C,hc⟩ := fund_bound ε
  have he := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1000:ℕ),he.eventually (eventually_ge_atTop 100),
    rare_large C,rare_large 2] with K hk hs hy ht
  change 100 ≤ Real.log K at hs
  let b := Base.mk (rareBase (Real.log K)) ht
  obtain ⟨hf,ha,hf',hh,hu⟩ := hc b hy
  have hl : Real.log K = b.w 2400000 := rare_law (by linarith) ht
  obtain ⟨g,hg⟩ := form_room (Nat.cast_pos.mpr (by omega)) hs hl hf ha hf' hh
  exact ⟨hk,hs,b,g,hg,hu⟩
end Osc
end
end PartAbundant

section PartFinalLaw
noncomputable section
namespace Osc
open MeasureTheory Finset
open PrimeRows (X)
variable {G : ℂ → ℂ} {K : ℕ} {t E L ε : ℝ}

def correction (d : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ ({2}:Finset ℕ), if n.factorization p ≥ 2 then d p (n.factorization p) else 0

def bend (u : ℝ) (p j : ℕ) := if p = 2 ∧ j = 2 then u else (0:ℝ)

def rawObs (G : ℂ → ℂ) (K : ℕ) (t E L : ℝ) (d : ℕ → ℕ → ℝ) (x : X K) :=
  ∑ j ∈ range K, oneWindow t E (E/K) L (peak t (E/K) j) (rnd G K (correction d) x)

lemma correction_bend (u : ℝ) : correction (bend u) = tune u := by
  funext n
  by_cases hx : n.factorization 2 = 2 <;> simp [correction,bend,tune,val2,hx]

lemma correction_zero : correction 0 = tune 0 := by
  ext1 n;simp [correction,tune]

lemma obs_zero (G : ℂ → ℂ) (K : ℕ) (t E L : ℝ) :
    rawObs G K t E L 0 = obsAt G K t E L 0 := by
  funext x
  rw [rawObs,correction_zero];rfl

lemma obs_bend (G : ℂ → ℂ) (K : ℕ) (t E L u : ℝ) :
    rawObs G K t E L (bend u) = obsAt G K t E L u := by
  funext x
  rw [rawObs,correction_bend];rfl

def Conclusion (G : ℂ → ℂ) (K : ℕ) (t E L ε : ℝ) : Prop :=
  (∀ a, (roots t E L (field G K a)).Finite ∧ ∀ z ∈ roots t E L (field G K a),
    AnalyticAt ℂ (field G K a) z ∧ 0 < analyticOrderNatAt (field G K a) z) ∧
  ∀ u, Integrable (rawObs G K t E L 0) (PrimeRows.μ K) ∧
    Integrable (rawObs G K t E L (bend u)) (PrimeRows.μ K) ∧
    (∫ x, rawObs G K t E L (bend u) x ∂PrimeRows.μ K) -
      (∫ x, rawObs G K t E L 0 x ∂PrimeRows.μ K) ≤ ε * (E*logAt t/Real.pi)

lemma uniform (hg : Rsv.IsLogGamma G) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (K : ℕ) (t L : ℝ), N ≤ K → 4 ≤ K →
      2*Real.pi*K^2 ≤ t → t+2*Real.sqrt t < 2*Real.pi*((K:ℝ)+1)^2 →
      Real.log (2*Real.pi)-3/10 ≤ L-2*logAt t → allowed (logAt t) L →
      Conclusion G K t (2*Real.sqrt t) L ε := by
  obtain ⟨N,hN⟩ := chambers ε
  refine ⟨N,?_⟩
  intro K t L hk _ ht ht' hu ha
  obtain ⟨hl,hs,b,g,hb,hc⟩ := hN K hk
  have st : SpanTime K t := ⟨hl,hs,ht,ht'⟩
  have p := st.pane hu
  have hf := freq_cap hb.toRich hb.log hs st.log_range.1 st.log_range.2 ha
  refine ⟨p.regular hg,fun u => ?_⟩
  have hu' : PrimeRows.μ K = law K := cube_eq.symm
  rw [hu',obs_zero,obs_bend]
  have hw := p.law hb hg hf
  exact ⟨hw.obs_int 0,hw.obs_int u,(le_abs_self _).trans
    (p.bound hb hg hf st.log_range.1 he hc u 0)⟩
end Osc
end
end PartFinalLaw
