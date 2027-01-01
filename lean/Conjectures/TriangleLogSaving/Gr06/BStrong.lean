import Conjectures.TriangleLogSaving.Gr06.BStrongAP
import Conjectures.TriangleLogSaving.Gr06.BStrongEuler
import Conjectures.TriangleLogSaving.Gr06.BStrongSieve

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Strong with its original credits.
-- Strengthened version of our Gr05 Final estimate for longer intervals.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineV
open Crown StrongAux

private lemma priceAll {N k q d : ℕ} (g : Bank N k) (hq : 0 < q) (hd : 0 < d)
    (D : ℝ) (hdq : (q:ℝ)*D ≤ (rack N)^9980) :
    20*(N:ℝ)*(1/((d:ℝ)*(level N)^4002)) +
        q*((N:ℝ)/(((d*q:ℕ):ℝ)*(level N)^4002) + (rack N)^3*D) ≤
      ((N:ℝ)/(level N)^2001)/d + (rack N)^9990 := by
  have hl := g.lp
  have hr := g.rp
  rw [mul_add (q:ℝ), ← add_assoc, Nat.cast_mul]
  apply add_le_add
  · calc
      _ = 21*(N:ℝ)/((level N)^4002*d) := by field_simp; ring
      _ ≤ _ := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hj : 21 ≤ (level N)^2001 :=
          le_trans (by linarith only [g.lg]) (le_self_pow₀ g.l (by decide : (2001:ℕ) ≠ 0))
        calc
          _ = (N:ℝ)*(21*((level N)^2001*d)) := by ring
          _ ≤ (N:ℝ)*((level N)^2001*((level N)^2001*d)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj (by positivity)) (by positivity)
          _ = _ := by rw [← mul_assoc ((level N)^2001),← pow_add]
  · rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hdq (by positivity : 0 ≤ (rack N)^3)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (g.l.trans g.r) (by decide)


private lemma absorb {N k d : ℕ} (g : Bank N k) (hd : 0 < d) (hd' : (d:ℝ) ≤ rack N)
    (big : (level N)^2001 ≤ rack N) :
    ((N:ℝ)/(level N)^2001)/d + (rack N)^9990 ≤ (N:ℝ)/d/(level N)^2000 := by
  have hl := g.lp
  have hr := g.rp
  have aux : (rack N)^9990 ≤ ((N:ℝ)/(level N)^2001)/d := by
    rw [div_div,le_div_iff₀ (by positivity)]
    calc
      _ ≤ (rack N)^9990 * (rack N * rack N) := by gcongr
      _ ≤ _ := by rw [← sq, ← pow_add]; exact g.budget (by decide)
  refine (add_le_add le_rfl aux).trans ?_
  rw [← two_mul,div_div,div_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (N:ℝ) * ((2 * (level N)^2000)*d) := by ring
    _ ≤ _ := by
      rw [show (2001:ℕ) = 2000+1 by decide,pow_succ' _ 2000]
      have h : 2 ≤ level N := le_trans (by norm_num) g.lg
      gcongr

theorem strong : ∀ᶠ N : ℕ in atTop, ∀ (d : ℕ) (b : ℤ), 0 < d → (d:ℝ) ≤ rack N →
    (∀ p ∈ d.primeFactors, p ≤ Y N) → ∀ α : ℝ,
    ‖∑ z ∈ strip (8*N) (15*N) d b, (delta N z:ℂ)*wave α z‖ ≤ (N:ℝ) / d / (level N)^2000 := by
  have hr := (isLittleO_log_rpow_rpow_atTop (2001:ℕ)
    (by norm_num : (0:ℝ)<1/10000)).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [bank, ratesStrong, transferWide, eulerStrong,
    tendsto_natCast_atTop_atTop.eventually hr] with N hN hS htr he big
  obtain ⟨_,g₀⟩ := hN
  obtain ⟨hy,hn,k,hk,hcut,hpay⟩ := hS
  have g : Bank N k := ⟨g₀.lg, g₀.room, g₀.full, g₀.sq, hn, hk,
    (pow_le_pow_right₀ g₀.l (by decide)).trans hcut, hpay, g₀.price, g₀.cost⟩
  rw [rpow_natCast, norm_of_nonneg (show 0 ≤ (log (N:ℝ))^2001 from pow_nonneg g.lp.le _),
      norm_of_nonneg (Real.rpow_nonneg (by positivity) _),one_mul] at big
  intro d x hd hd' hs α
  refine le_trans ?_ (absorb g hd hd' big)
  let l := 8*N
  let h := 15*N
  have hl : 8*N ≤ l := le_rfl
  have hh : h ≤ 15*N := le_rfl
  obtain ⟨q,a,β,D,Z,hq,hq',hα,hD,hDq,hz,hw,hp⟩ := htr k g l h hl hh α d hd hd'
  let b := ((-x) % d).toNat
  have hm : 0 < d*q := Nat.mul_pos hd hq
  have hr := g.rp
  have hm' : ((d*q:ℕ):ℝ) ≤ (rack N)^501 := by
    rw [Nat.cast_mul,show (501:ℕ) = 500+1 by decide,pow_succ']
    exact mul_le_mul hd' hq' (by positivity) hr.le
  have hmn : d*q ≤ N := by exact_mod_cast hm'.trans (g.budget (by decide))
  let J := (range (d*q)).filter (fun t => t % d = b % d)
  have hcost : (∑ t ∈ J, |deltaM N (d*q) t|) ≤ 1/((d:ℝ)*(level N)^4002) :=
    he hy g.price.2 q d b hq hd hmn hs
  have hfold := fold (l:=l) (h:=h) (b:=b) hd hq (fun z => (delta N z:ℂ)) α β a hα
  have hj : J.card = q := hfold.1
  rw [strip_eq hd]
  refine hfold.2.trans ?_
  refine (sum_le_sum (s:=J) (fun t _ => gatherStrong (b:=t) g hcut hh hm hm' β Z D hz hD hw (hp t))).trans ?_
  rw [sum_add_distrib,← mul_sum, sum_const, nsmul_eq_mul, hj]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 20*(N:ℝ))) _).trans
    (priceAll g hq hd D hDq)

end EngineV
