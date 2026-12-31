import Conjectures.TriangleLogSaving.Dc06.Arc

-- Adapted from our verified DC06 Arc, earlier DB12 and DC07 estimates and geometry,
-- and our DA09 Bill, Pay and Cap for two distinct widths.
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Dike
open Lanes Wdg
variable {K Z N D : ℕ} {X V d δ : ℝ}
def frac (Z : ℕ) (a U : ℝ) (S : Set ℕ) := min 1 (freq Z a U S)
def ok (Z : ℕ) (a U : ℝ) : Prop := 1 ≤ a*(log Z)^3 ∧ a ≤ 1/100 ∧ 100 ≤ U ∧ (Z:ℝ) ≤ U^4 ∧ (1+a)*U ≤ Z
def prodL (N : ℕ) (e : ℕ × ℕ) := log e.1 * (log e.2 * log (N-e.1*e.2 : ℕ))
section
private def src (Y N : ℕ) (a U b V : ℝ) (S : Set ℕ) :=
  ∑ e ∈ (arc Y N a U b V).filter (fun e => e.1 ∈ S), prodL N e
variable {Y : ℕ} {a b U : ℝ}

private theorem src_eq (Y N : ℕ) (a U b V : ℝ) (S : Set ℕ) :
    src Y N a U b V S = ∑ p ∈ (band Y a U).filter (· ∈ S),
      log p * amount Y N p V ((1+b)*V) := by
  rw [src,arc,filter_filter,sum_filter,sum_product,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [amount,sum_filter,mul_sum]
  by_cases hp : p ∈ S
  · simp only [hp,and_true,↓reduceIte,band,prodL,mul_ite,mul_zero]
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

end

private theorem width (g : Site K Z N D X V d δ) {a U : ℝ} (hu : ok Z a U) :
    0 < a ∧ 0 < U := by
  have hp : 0 < log Z := by linarith [g.large]
  exact ⟨pos_of_mul_pos_left (by linarith [hu.1] : 0 < a*(log Z)^3)
    (by positivity), by linarith [hu.2.2.1]⟩

private theorem freq_close (g : Site K Z N D X V d δ) {a U : ℝ} (hu : ok Z a U) :
    |freq Z a U Set.univ - 1| ≤ 1/(log Z)^3 / 2 := by
  obtain ⟨ap,hup⟩ := width g hu
  have hp : 0 < log Z := by linarith [g.large]
  have h := g.freq U _ hu.2.2.1 hu.2.2.2.1 (by nlinarith) (by nlinarith [hu.2.1]) hu.2.2.2.2
  have he : U/(log Z)^12 ≤ 1/(log Z)^3 / 2 * (a*U) := by
    have hl : 2 ≤ (log Z)^6 := le_trans (by linarith [g.large] : 2 ≤ log Z)
      (le_self_pow₀ (by linarith [g.large]) (by decide))
    have ht := mul_le_mul_of_nonneg_right hu.1 (by positivity : 0 ≤ (log Z)^6)
    field_simp
    linarith only [ht,hl]
  simp only [freq, band, Set.mem_univ, filter_true]
  rw [div_sub_one (by positivity : a*U ≠ 0), abs_div, abs_of_pos (mul_pos ap hup)]
  apply (div_le_iff₀ (mul_pos ap hup)).mpr
  convert h.trans he using 3
  ring

theorem fracs (g : Site K Z N D X V d δ) {a U : ℝ} (hu : ok Z a U) (S : Set ℕ) :
    0 ≤ frac Z a U S ∧ frac Z a U S ≤ 1 ∧ 1 - 1/(log Z)^3 ≤ frac Z a U Set.univ ∧ frac Z a U ∅ = 0 := by
  have hp : 0 < log Z := by linarith [g.large]
  obtain ⟨ap,up⟩ := width g hu
  have h := (abs_le.mp (freq_close g hu)).1
  have h0 : 0 ≤ 1/(log Z)^3 := by positivity
  refine ⟨le_min zero_le_one ?_, min_le_left _ _, le_min (by linarith) (by linarith), ?_⟩
  · apply div_nonneg _ (by positivity : 0 ≤ a*U)
    exact sum_nonneg fun i _ => Real.log_natCast_nonneg i
  · simp [frac, freq]

private theorem row_bound (g : Site K Z N D X V d δ) {a U b W : ℝ}
    (hu : ok Z a U) (hw : ok Z b W)
    (hl : (Z:ℝ)/8 ≤ U*W) (hr : ((1+a)*U)*((1+b)*W) ≤ 2*(Z:ℝ)/3)
    (S : Set ℕ) :
    |src Z N a U b W S - sg N * (U*W) * (a*b) * freq Z a U S| ≤
      sg N * (U*W) * (a*b) * (1/(log Z)^3 / 2) := by
  obtain ⟨ap,up⟩ := width g hu
  obtain ⟨bp,wp⟩ := width g hw
  rw [mul_right_comm (sg N) (U*W) (a*b)]
  refine (bill g.good (by linarith [g.large]) S ap hu.2.1 bp hw.2.1 hu.2.2.1 hw.2.2.1
    hu.2.2.2.1 hw.2.2.2.1 hl hr).trans ?_
  linarith only [arcErr g.one g.large hu.1 hw.1 (mul_pos up wp).le]

private theorem scale_nn (g : Site K Z N D X V d δ) {a U b W : ℝ}
    (hu : ok Z a U) (hw : ok Z b W) : 0 ≤ sg N * (U*W) * (a*b) := by
  obtain ⟨ap,up⟩ := width g hu
  obtain ⟨bp,wp⟩ := width g hw
  have : 0 ≤ sg N := zero_le_one.trans g.one
  positivity

theorem gross (g : Site K Z N D X V d δ) {a U b W : ℝ}
    (hu : ok Z a U) (hw : ok Z b W)
    (hl : (Z:ℝ)/8 ≤ U*W) (hr : ((1+a)*U)*((1+b)*W) ≤ 2*(Z:ℝ)/3) :
    (∑ e ∈ arc Z N a U b W, prodL N e) ≤ sg N * (U*W) * (a*b) * (1 + 1/(log Z)^3) := by
  have h := (abs_le.mp (row_bound g hu hw hl hr Set.univ)).2
  simp only [src, Set.mem_univ, filter_true] at h
  linarith only [h,mul_le_mul_of_nonneg_left (abs_le.mp (freq_close g hu)).2 (scale_nn g hu hw)]

private theorem pay (Y N : ℕ) (a U b V : ℝ) (S T : Set ℕ) :
    src Y N a U b V S - src Y N b V a U T ≤
      ∑ e ∈ (arc Y N a U b V).filter (fun e => e.1 ∈ S ∧ e.2 ∉ T), prodL N e := by
  have swap : src Y N b V a U T =
      ∑ e ∈ (arc Y N a U b V).filter (fun e => e.2 ∈ T), prodL N e := by
    unfold src
    refine sum_bij (fun e _ => e.swap) ?_ (fun _ _ _ _ he => Prod.swap_injective he) ?_ ?_
    · rintro ⟨p,q⟩ he
      simpa [arc, mul_comm, and_comm, and_assoc, and_left_comm] using he
    · rintro ⟨p,q⟩ he
      exact ⟨(q,p),by simpa [arc, mul_comm, and_comm, and_assoc, and_left_comm] using he,rfl⟩
    · rintro ⟨p,q⟩ _
      simp [prodL, mul_comm, mul_left_comm]
  rw [swap, src, sum_filter, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_le_sum fun e _ => ?_
  have hw : 0 ≤ prodL N e := mul_nonneg (log_natCast_nonneg _)
    (mul_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _))
  by_cases hs : e.1 ∈ S <;> by_cases ht : e.2 ∈ T <;> simp [hs,ht,hw]

theorem fees (g : Site K Z N D X V d δ) {a U b W : ℝ}
    (hu : ok Z a U) (hw : ok Z b W)
    (hl : (Z:ℝ)/8 ≤ U*W) (hr : ((1+a)*U)*((1+b)*W) ≤ 2*(Z:ℝ)/3)
    (S T : Set ℕ) :
    sg N * (U*W) * (a*b) * (max (frac Z a U S - frac Z b W T) 0 - 1/(log Z)^3) ≤
      ∑ e ∈ (arc Z N a U b W).filter (fun e => e.1 ∈ S ∧ e.2 ∉ T), prodL N e := by
  have h0 := scale_nn g hu hw
  by_cases h : frac Z a U S ≤ frac Z b W T
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have hp : 0 < log Z := by linarith [g.large]
    exact (mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.mpr (by positivity))).trans
      (sum_nonneg fun e _ => mul_nonneg (log_natCast_nonneg _)
        (mul_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)))
  rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
  have ht : freq Z b W T ≤ 1 := by
    by_contra! hT
    exact h ((min_le_left _ _).trans (le_min le_rfl hT.le))
  have hd : frac Z a U S - frac Z b W T ≤ freq Z a U S - freq Z b W T :=
    sub_le_sub (min_le_right _ _) (le_min ht le_rfl)
  have hs := (abs_le.mp (row_bound g hu hw hl hr S)).1
  have hq := (abs_le.mp (row_bound g hw hu (by rwa [mul_comm]) (by rwa [mul_comm]) T)).2
  rw [mul_comm W U, mul_comm b a] at hq
  apply le_trans _ (pay Z N a U b W S T)
  linarith only [hs,hq,mul_le_mul_of_nonneg_left hd h0]

end Dike
