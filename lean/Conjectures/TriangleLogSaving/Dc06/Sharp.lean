import Conjectures.TriangleLogSaving.Dc06.Base

-- Adapted from our earlier DB12 argument.
-- Adapted from our DC07 estimates in Arc, retaining the endpoint logarithms.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Spill
open Lanes Wdg
variable {m K Z N D : ℕ} {X V d δ u : ℝ}

section
private def arcWt (N : ℕ) (e : ℕ × ℕ) := log e.1 * (log e.2 * log (N-e.1*e.2 : ℕ))
private def src (Y N : ℕ) (a U b V : ℝ) (S : Set ℕ) :=
  ∑ e ∈ (arc Y N a U b V).filter (fun e => e.1 ∈ S), arcWt N e
variable {Y : ℕ} {a b U : ℝ}

private theorem src_eq (Y N : ℕ) (a U b V : ℝ) (S : Set ℕ) :
    src Y N a U b V S = ∑ p ∈ (band Y a U).filter (· ∈ S),
      log p * amount Y N p V ((1+b)*V) := by
  rw [src,arc,filter_filter,sum_filter,sum_product,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [amount,sum_filter,mul_sum]
  by_cases hp : p ∈ S
  · simp only [hp,and_true,↓reduceIte,band,arcWt,mul_ite,mul_zero]
  · simp [hp]

private theorem bill {V : ℝ} (g : Nice Y N) (hl : 1 ≤ log Y) (S : Set ℕ)
    (ha : 0 < a) (ht : a ≤ 1/100) (hb : 0 < b) (hs : b ≤ 1/100) (hu : 100 ≤ U) (hv : 100 ≤ V)
    (hyu : (Y:ℝ) ≤ U^4) (hyv : (Y:ℝ) ≤ V^4) (h1 : (Y:ℝ)/8 ≤ U*V)
    (h2 : ((1+a)*U)*((1+b)*V) ≤ 2*(Y:ℝ)/3) :
    |src Y N a U b V S - sg N * (a*b) * (U*V) * freq Y a U S| ≤ log Y * (U*V / log Y^12) := by
  have hU : 0 < U := by linarith
  have hV : 0 < V := by linarith
  have hn := g U V _ _ hU hV hyu hyv (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) h1 h2
  rw [src_eq,freq,show sg N * (a*b) * (U*V) * ((∑ p ∈ (band Y a U).filter (· ∈ S), log p) / (a*U)) =
    (∑ p ∈ (band Y a U).filter (· ∈ S), log p) * (sg N * ((1+b)*V-V)) by field_simp;ring,
    sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by linarith))
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset (· ∈ S) (band Y a U)) (fun _ _ _ => mul_nonneg (by linarith) (abs_nonneg _)))
  intro p hp
  obtain ⟨hdy,htp⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hdp : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  rw [← mul_sub,abs_mul,abs_of_nonneg (log_nonneg hdp)]
  exact mul_le_mul_of_nonneg_right (log_le_log (by linarith) (Nat.cast_le.mpr htp)) (abs_nonneg _)

private theorem pay {Y N : ℕ} (a U b V : ℝ) (S T : Set ℕ) (R : ℝ)
    (bound : ∀ e ∈ arc Y N a U b V, 0 ≤ arcWt N e ∧ arcWt N e ≤ R) :
    src Y N a U b V S - src Y N b V a U T ≤ fee Y N a U b V S T * R := by
  have swap : src Y N b V a U T =
      ∑ e ∈ (arc Y N a U b V).filter (fun e => e.2 ∈ T), arcWt N e := by
    unfold src
    refine sum_bij (fun e _ => e.swap) ?_ (fun _ _ _ _ he => Prod.swap_injective he) ?_ ?_
    · rintro ⟨p,q⟩ he
      simpa [arc, mul_comm, and_comm, and_assoc, and_left_comm] using he
    · rintro ⟨p,q⟩ he
      exact ⟨(q,p),by simpa [arc, mul_comm, and_comm, and_assoc, and_left_comm] using he,rfl⟩
    · rintro ⟨p,q⟩ _
      simp [arcWt, mul_comm, mul_left_comm]
  rw [swap, src, fee, ← nsmul_eq_mul, ← sum_const, sum_filter, sum_filter, sum_filter,
    ← sum_sub_distrib]
  refine sum_le_sum fun e he => ?_
  obtain ⟨hw,hu⟩ := bound e he
  by_cases hs : e.1 ∈ S <;> by_cases ht : e.2 ∈ T <;> simp [hs,ht,hw,hu]
end

private theorem roomU (g : Env m K Z N D X V d δ u) : 100 ≤ u * log Z := by
  have hk : (10:ℝ)^6*m ≤ K := by
    have h : 10^6*m ≤ K := by nlinarith [g.scale,g.mp]
    exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_left (hk.trans g.l) g.eps.le, g.inv]

private theorem pairLog {x y u : ℝ} (hx : 20 ≤ u*x) (hy : 20 ≤ u*y)
    (hu : u ≤ 1/1000) (xp : 0 ≤ x) (yp : 0 ≤ y) :
    (x+1)*(y+1) ≤ (1+u)*(x*y) := by
  have h : 1 ≤ x := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hx yp, mul_le_mul_of_nonneg_right hy xp,h,yp]

private theorem weight (g : Env m K Z N D X V d δ u) {a b p q : ℝ}
    (h1 : (1+a)*p ≤ V) (h2 : (1+b)*q ≤ (1+δ)*d)
    (e : ℕ × ℕ) (he : e ∈ arc Z N a p b q) :
    0 ≤ arcWt N e ∧ arcWt N e ≤ (1+u)*rate X V d := by
  obtain ⟨hab,hp⟩ := mem_filter.mp he
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have hV := g.wide
  have hd : 100 ≤ d := by linarith [g.gap]
  have hX : d ≤ X := by nlinarith [g.prod]
  have ld : 0 ≤ log d := log_nonneg (by linarith)
  have lx := log_le_log (by linarith : 0 < d) hX
  have hu : 20 ≤ u*log d := by
    have hb' : (Z:ℝ) ≤ d^4 :=
      g.big.trans (pow_le_pow_left₀ (by linarith) (by linarith [g.gap]) _)
    have hz : (0:ℝ) < Z := by
      have hzn : (8:ℝ)*N ≤ 9*Z := by exact_mod_cast g.zn
      linarith [g.half]
    have hlog := log_le_log hz hb'
    rw [log_pow] at hlog
    norm_num at hlog
    linarith only [roomU g,mul_le_mul_of_nonneg_left hlog g.eps.le]
  have hp1 (x : ℕ) (h : 2 ≤ x) : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hpa := hp1 _ (mem_Icc.mp (mem_filter.mp ha).1).1
  have hpb := hp1 _ (mem_Icc.mp (mem_filter.mp hb).1).1
  have hpc := hp1 _ hp.two_le
  have extLog {z t : ℝ} (hz : 1 ≤ z) (ht : 0 < t) (hle : z ≤ 2*t) :
      log z ≤ log t + 1 := by
    have H := log_le_log (by linarith : 0 < z) hle
    rw [log_mul (by norm_num) ht.ne'] at H
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have qa := log_le_log (by linarith : (0:ℝ) < e.1) ((mem_filter.mp ha).2.2.2.le.trans h1)
  have qb := extLog hpb (by linarith : 0 < d)
    ((mem_filter.mp hb).2.2.2.le.trans (h2.trans (by nlinarith [g.tiny])))
  have qc := extLog hpc (by linarith : 0 < X)
    ((Nat.cast_le.mpr (Nat.sub_le N (e.1*e.2))).trans_eq g.half)
  have pp := log_nonneg hpa
  have pq := log_nonneg hpb
  have pr := log_nonneg hpc
  refine ⟨mul_nonneg pp (mul_nonneg pq pr), ?_⟩
  have hh := pairLog hu (hu.trans (mul_le_mul_of_nonneg_left lx g.eps.le)) g.sm ld (ld.trans lx)
  unfold arcWt rate
  convert mul_le_mul qa ((mul_le_mul qb qc pr (pq.trans qb)).trans hh)
    (mul_nonneg pq pr) (pp.trans qa) using 1
  ring
private theorem arcErr {s a b L X : ℝ} (hs : 1 ≤ s) (h : 100 ≤ L)
    (ha : 1 ≤ a*L^3) (hb : 1 ≤ b*L^3) (hx : 0 ≤ X) :
    2*L*(X/L^12) ≤ s*X*(1/L^3)*(a*b) := by
  have hp : 0 < L := by linarith
  have ht : 2 ≤ s*(a*L^3)*(b*L^3)*L^2 := by
    have hw : 1 ≤ s*(a*L^3)*(b*L^3) := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hs ha) hb
    nlinarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg L), h]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ht hx]

private theorem freqBounds (g : Env m K Z N D X V d δ u) {a p : ℝ}
    (hp : sizeOK Z a p) (S : Set ℕ) :
    0 ≤ freq Z a p S ∧ freq Z a p S ≤ 2 ∧ 1-u ≤ freq Z a p Set.univ := by
  obtain ⟨hu,ha,_⟩ := hp
  have hL := g.large
  have hl : 0 < log Z := by linarith
  have ap : 0 < a := pos_of_mul_pos_left (by linarith only [ha] : 0 < a*(log Z)^3)
    (by positivity)
  have hup : 0 < p := by linarith [hu.1]
  have h := g.freq p _ hu.1 hu.2.1 (by nlinarith) (by nlinarith) hu.2.2
  have he : p/(log Z)^12 ≤ u*(a*p) := by
    have ht := one_le_mul_of_one_le_of_one_le ha
      (show 1 ≤ u*log Z by linarith [roomU g])
    have ht' := one_le_mul_of_one_le_of_one_le ht
      (one_le_pow₀ (show 1 ≤ log Z by linarith) (n := 8))
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ht' hup.le]
  have posLog (i : ℕ) (hi : i ∈ band Z a p) : 0 ≤ log i := by
    have hi' := (mem_Icc.mp (mem_filter.mp hi).1).1
    exact log_nonneg (by exact_mod_cast (by omega : 1 ≤ i))
  simp only [freq, band, Set.mem_univ, filter_true]
  refine ⟨div_nonneg (sum_nonneg fun i hi => posLog i (mem_filter.mp hi).1)
    (mul_pos ap hup).le, (div_le_iff₀ (mul_pos ap hup)).mpr ?_,
    (le_div_iff₀ (mul_pos ap hup)).mpr ?_⟩
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => posLog i hi)) ?_
    linarith only [he,(abs_le.mp h).2,mul_le_mul_of_nonneg_right g.sm (mul_pos ap hup).le,
      mul_pos ap hup]
  · linarith only [he,(abs_le.mp h).1]

private theorem calcFee {r X q u f t x y e c : ℝ} (hr : 0 ≤ r)
    (hl : (1-u)*X ≤ q) (hh : q ≤ X) (hf : f ≤ 2) (ht : 0 ≤ t)
    (hx : |x-r*q*f| ≤ e) (hy : |y-r*q*t| ≤ e) (he : 2*e ≤ r*X*u)
    (hc : x-y ≤ c) : r*X*(f-t-3*u) ≤ c := by
  have H := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hh)) hr
  linarith only [H, mul_le_mul_of_nonneg_left hl hr, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh hr) ht, (abs_le.mp hx).1,(abs_le.mp hy).2,he,hc]

theorem sharp (g : Env m K Z N D X V d δ u) {a b p q : ℝ}
    (hp : sizeOK Z a p) (hq : sizeOK Z b q)
    (h1 : (1+a)*p ≤ V) (h2 : (1+b)*q ≤ (1+δ)*d)
    (hl : (1-u)*X ≤ p*q) (hr : ((1+a)*p)*((1+b)*q) ≤ X)
    (S T : Set ℕ) :
    sg N*X*(a*b)*(freq Z a p S - 10*u) ≤
      (fee Z N a p b q S ∅:ℝ)*((1+u)*rate X V d) ∧
    sg N*X*(a*b)*(1 - freq Z a p T - 10*u) ≤
      (fee Z N b q a p Set.univ T:ℝ)*((1+u)*rate X V d) := by
  have hL : 1 ≤ log Z := by linarith [g.large]
  have hpow : 0 < (log Z)^3 := pow_pos (by linarith) _
  have ap := pos_of_mul_pos_left (by linarith [hp.2.1] : 0 < a*(log Z)^3) hpow.le
  have bp := pos_of_mul_pos_left (by linarith [hq.2.1] : 0 < b*(log Z)^3) hpow.le
  have pp : 0 < p := by linarith [hp.1.1]
  have qp : 0 < q := by linarith [hq.1.1]
  have hN : (8:ℝ)*N ≤ 9*Z := by exact_mod_cast g.zn
  have hZ : (Z:ℝ) ≤ N := by exact_mod_cast g.nz
  have hx : 0 ≤ X := by linarith [g.half, Nat.cast_nonneg (α := ℝ) N]
  have hlow : (Z:ℝ)/8 ≤ p*q := by nlinarith [g.half,g.sm]
  have hhigh : ((1+a)*p)*((1+b)*q) ≤ 2*(Z:ℝ)/3 := by linarith [g.half]
  have hh : p*q ≤ X := (mul_le_mul (by nlinarith : p ≤ (1+a)*p) (by nlinarith : q ≤ (1+b)*q)
    qp.le (by positivity)).trans hr
  have hs (R : Set ℕ) := bill g.good hL R ap hp.2.2 bp hq.2.2 hp.1.1 hq.1.1 hp.1.2.1
    hq.1.2.1 hlow hhigh
  have ht (R : Set ℕ) := bill g.good hL R bp hq.2.2 ap hp.2.2 hq.1.1 hp.1.1 hq.1.2.1
    hp.1.2.1 (by rwa [mul_comm]) (by rwa [mul_comm])
  simp only [mul_comm q p, mul_comm b a] at ht
  have hsg : 0 ≤ sg N := by linarith [g.one]
  have hr0 : 0 ≤ sg N*(a*b) := by positivity
  have he : 2*(log Z*(p*q/log Z^12)) ≤ sg N*(a*b)*X*u := by
    have hu : 1/log Z^3 ≤ u := by
      rw [div_le_iff₀ hpow]
      exact le_trans (by linarith [roomU g] : 1 ≤ u*log Z)
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide)) g.eps.le)
    have h := arcErr g.one g.large hp.2.1 hq.2.1 hx
    linarith only [h,mul_le_mul_of_nonneg_left hu (show 0 ≤ sg N*X*(a*b) by positivity),
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (pow_nonneg (zero_le_one.trans hL) 12))
        (zero_le_one.trans hL)]
  have w1 := weight g h1 h2
  have w2 : ∀ e ∈ arc Z N b q a p, 0 ≤ arcWt N e ∧ arcWt N e ≤ (1+u)*rate X V d := by
    rintro ⟨i,j⟩ hij
    have hw := w1 (j,i) (by simpa [arc,mul_comm,and_comm,and_left_comm,and_assoc] using hij)
    simpa [arcWt,mul_comm,mul_left_comm] using hw
  have hrx := mul_nonneg hr0 hx
  rw [show sg N*X*(a*b) = sg N*(a*b)*X by ring]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hrx) (calcFee hr0 hl hh
      (freqBounds g hp S).2.1 (freqBounds g hq ∅).1 (hs S) (ht ∅) he (pay _ _ _ _ S ∅ _ w1))
    simp only [show freq Z b q ∅ = 0 by simp [freq]]
    linarith [g.eps]
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hrx) (calcFee hr0 hl hh
      (freqBounds g hq Set.univ).2.1 (freqBounds g hp T).1 (ht Set.univ) (hs T) he
        (pay _ _ _ _ Set.univ T _ w2))
    linarith [(freqBounds g hq Set.univ).2.2,g.eps]

end Spill
