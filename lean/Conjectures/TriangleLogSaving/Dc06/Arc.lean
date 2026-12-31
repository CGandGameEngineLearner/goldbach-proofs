import Conjectures.TriangleLogSaving.Dc06.Defs

-- Adapted from our earlier DB12 estimates and geometry.
-- Adapted from our earlier DC07 estimates and geometry.
-- Adapted from our DA09 Bill, Pay and Cap for two distinct widths.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lanes
open Wdg
variable {K Z N D : ℕ} {X V d δ : ℝ}
def band (Z : ℕ) (a U : ℝ) := box Z U ((1+a)*U)
def freq (Z : ℕ) (a U : ℝ) (S : Set ℕ) := (∑ p ∈ (band Z a U).filter (· ∈ S), log p)/(a*U)
def arc (Z N : ℕ) (a U b W : ℝ) :=
    ((band Z a U) ×ˢ (band Z b W)).filter fun e => (N-e.1*e.2).Prime
def fee (Z N : ℕ) (a U b W : ℝ) (S T : Set ℕ) :=
    ((arc Z N a U b W).filter (fun e => e.1 ∈ S ∧ e.2 ∉ T)).card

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

private theorem pay {Y N : ℕ} (hy : 2 ≤ Y) (hn : 4*N ≤ 5*Y) (a U b V : ℝ) (S T : Set ℕ) :
    src Y N a U b V S - src Y N b V a U T ≤ fee Y N a U b V S T * (2*log Y)^3 := by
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
  have bound (x : ℕ) (hl : 2 ≤ x) (hu : x ≤ Y^2) :
      0 ≤ log x ∧ log x ≤ 2 * log Y := by
    have hx : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    refine ⟨log_nonneg hx, ?_⟩
    have H := log_le_log (by linarith : (0:ℝ) < x) (Nat.cast_le (α := ℝ) |>.mpr hu)
    simpa [log_pow] using H
  have hY : 2*Y ≤ Y^2 := by nlinarith
  rw [swap, src, fee, ← nsmul_eq_mul, ← sum_const, sum_filter, sum_filter, sum_filter,
    ← sum_sub_distrib]
  refine sum_le_sum fun e he => ?_
  obtain ⟨hab,hp⟩ := mem_filter.mp he
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp ha).1
  obtain ⟨c,d⟩ := mem_Icc.mp (mem_filter.mp hb).1
  obtain ⟨pa,qa⟩ := bound e.1 a (by omega)
  obtain ⟨pb,qb⟩ := bound e.2 c (by omega)
  obtain ⟨pc,qc⟩ := bound _ hp.two_le (by omega)
  have hw : 0 ≤ arcWt N e := mul_nonneg pa (mul_nonneg pb pc)
  have hu : arcWt N e ≤ (2*log Y)^3 := by
    rw [arcWt, pow_succ, pow_two, mul_assoc]
    exact mul_le_mul qa (mul_le_mul qb qc pc (pb.trans qb)) (mul_nonneg pb pc) (pa.trans qa)
  by_cases hs : e.1 ∈ S <;> by_cases ht : e.2 ∈ T <;> simp [hs,ht,hw,hu]

private theorem arith {a b x y L t s q z : ℝ} (hl : 0 ≤ L) (hp : 0 < q)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hb : z ≤ 4*q) (m : ℕ)
    (h1 : |x-s*q*a| ≤ L*(q/L^m)) (h2 : |y-s*q*b| ≤ L*(q/L^m))
    (h3 : x-y ≤ t*(2*L)^3) :
    s*z*a - s*z*b ≤ t*(32*L^3)+2*L*(z/L^m) := by
  have ha := (abs_le.mp h1).1
  have hd := (abs_le.mp h2).2
  have hi := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ t * (2*L)^3 by positivity)
  apply le_of_mul_le_mul_left _ hp
  rw [div_eq_mul_inv] at ha hd ⊢
  linarith only [hi,mul_le_mul_of_nonneg_left ha hz,mul_le_mul_of_nonneg_left hd hz,
    mul_le_mul_of_nonneg_left h3 hz]

end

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

theorem arcCost (g : Site K Z N D X V d δ) {a U b W : ℝ}
    (ha : 1 ≤ a*(log Z)^3) (ha' : a ≤ 1/100) (hb : 1 ≤ b*(log Z)^3) (hb' : b ≤ 1/100)
    (hu : 100 ≤ U ∧ (Z:ℝ) ≤ U^4 ∧ (1+a)*U ≤ Z)
    (hw : 100 ≤ W ∧ (Z:ℝ) ≤ W^4 ∧ (1+b)*W ≤ Z)
    (hl : X ≤ 2*(U*W)) (hr : ((1+a)*U)*((1+b)*W) ≤ X)
    (S T : Set ℕ) :
    sg N*X*(freq Z a U S - freq Z b W T - 1/(log Z)^3) * (a*b) ≤
      (fee Z N a U b W S T:ℝ)*(32*(log Z)^3) := by
  have hL : 1 ≤ log Z := by linarith [g.large]
  have hp : 0 < (log Z)^3 := pow_pos (by linarith) _
  have ap : 0 < a := pos_of_mul_pos_left (by linarith only [ha] : 0 < a*(log Z)^3) hp.le
  have bp : 0 < b := pos_of_mul_pos_left (by linarith only [hb] : 0 < b*(log Z)^3) hp.le
  have hup : 0 < U := by linarith [hu.1]
  have hwp : 0 < W := by linarith [hw.1]
  have hz : 2 ≤ Z := by
    have he : (2:ℝ) ≤ Z := by nlinarith [hu.1,hu.2.2]
    exact_mod_cast he
  have hN : (8:ℝ)*N ≤ 9*Z := by exact_mod_cast g.zn
  have hZ : (Z:ℝ) ≤ N := by exact_mod_cast g.nz
  have hx : 0 ≤ X := by linarith [g.half, Nat.cast_nonneg (α := ℝ) N]
  have h1 : (Z:ℝ)/8 ≤ U*W := by linarith [g.half]
  have h2 : ((1+a)*U)*((1+b)*W) ≤ 2*(Z:ℝ)/3 := by linarith [g.half]
  have hs := bill g.good hL S ap ha' bp hb' hu.1 hw.1 hu.2.1 hw.2.1 h1 h2
  have ht := bill g.good hL T bp hb' ap ha' hw.1 hu.1 hw.2.1 hu.2.1
    (by rwa [mul_comm]) (by rwa [mul_comm])
  rw [mul_comm W U, mul_comm b a] at ht
  have hf := pay hz (N := N) (by have := g.zn; omega) a U b W S T
  have hc := arith (zero_le_one.trans hL) (mul_pos hup hwp) hx (Nat.cast_nonneg _)
    (by linarith only [hl,hx]) 12 hs ht hf
  linarith only [hc, arcErr g.one g.large ha hb hx]

theorem freq_ge (g : Site K Z N D X V d δ) {a U : ℝ}
    (ha : 1 ≤ a*(log Z)^3) (ha' : a ≤ 1/100)
    (hu : 100 ≤ U ∧ (Z:ℝ) ≤ U^4 ∧ (1+a)*U ≤ Z) :
    1/2 ≤ freq Z a U Set.univ := by
  have hL := g.large
  have hp : 0 < log Z := by linarith
  have ap : 0 < a := pos_of_mul_pos_left (by linarith only [ha] : 0 < a*(log Z)^3)
    (by positivity)
  have hup : 0 < U := by linarith [hu.1]
  have h := g.freq U _ hu.1 hu.2.1 (by nlinarith) (by nlinarith) hu.2.2
  have he : U/(log Z)^12 ≤ a*U/2 := by
    have hl : 2 ≤ (log Z)^9 := by
      exact le_trans (by linarith : 2 ≤ log Z) (le_self_pow₀ (by linarith) (by decide))
    have ht := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (log Z)^9)
    field_simp
    linarith only [ht,hl]
  simp only [freq, band, Set.mem_univ, filter_true]
  apply (le_div_iff₀ (mul_pos ap hup)).mpr
  linarith only [he,(abs_le.mp h).1]

end Lanes
