import Conjectures.TriangleLogSaving.Dc07.Threshold
import Conjectures.TriangleLogSaving.Dc07.Ceiling

open Finset Real
open scoped Classical
namespace Lanes
open Wdg
variable {K Z N D : ℕ} {X V d δ : ℝ}

private theorem topSub (g : Site K Z N D X V d δ) :
    ends N D ⊆ endpoint N D V δ := by
  intro x hx
  refine mem_filter.mpr ⟨hx,?_⟩
  simp only [ends,fine,mem_filter] at hx
  have h := hx.1.1.2.2
  have hp : V * exp (-δ) < (x.minFac:ℝ) := by
    by_contra! hf
    have hv := g.vp
    have he := pow_le_pow_left₀ (by positivity) hf 3
    rw [g.cube] at he
    exact (not_le.mpr h) (by exact_mod_cast he)
  have hv := g.vp
  have hq : 0 < (x.minFac:ℝ) := (show 0 < V * exp (-δ) by positivity).trans hp
  apply (log_le_iff_le_exp (by positivity)).mpr
  rw [div_le_iff₀ hq,mul_comm]
  rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos δ)] at hp
  exact hp.le

private theorem topLog (g : Site K Z N D X V d δ) :
    log Z ^ 3 ≤ 64 * log V * log d * log X := by
  have hv := g.wide
  have hd := g.gap
  have hz : (0:ℝ) < Z := by linarith [(cap g.toGeo).1]
  have h := log_le_log hz (g.big.trans (pow_le_pow_left₀ (by linarith) (by linarith : V/2 ≤ V) 4))
  rw [log_pow] at h
  norm_num at h
  have hl : 0 ≤ log Z := by linarith [g.large]
  have h1 : log Z ≤ 4*log d := by linarith [log_le_log g.vp (by linarith : V ≤ d)]
  have h2 : log Z ≤ 4*log X := by
    have hX : V ≤ X := by rw [← g.prod]; nlinarith
    linarith [log_le_log g.vp hX]
  linarith only [mul_le_mul h (mul_le_mul h1 h2 hl (hl.trans h1))
    (mul_nonneg hl hl) (hl.trans h)]

theorem top (g : Site K Z N D X V d δ)
    (he : (((endpoint N D V δ).card:ℝ)*log V*log d*log X-sg N*X*(δ+exp (-δ)-1)) ≤ sg N*X*δ^2)
    {t : ℕ} (ht : hit N K D t) :
    (t:ℝ)*(log Z)^3 ≤ 10000*sg N*X*min (δ^2) (1/(K:ℝ)) := by
  obtain ⟨U,hu,hm⟩ := ceiling g
  obtain ⟨he',ht'⟩ := threshold g ht U hu
  have hs : 0 ≤ sg N := by linarith [g.one]
  have hx := (cap g.toGeo).2.2
  have hl : 0 ≤ log Z := by linarith [g.large]
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · have h : (t:ℝ) ≤ (endpoint N D V δ).card := by
      exact_mod_cast he'.trans (card_le_card (topSub g))
    have hr := (mul_le_mul_of_nonneg_right h (pow_nonneg hl 3)).trans
      (mul_le_mul_of_nonneg_left (topLog g) (Nat.cast_nonneg _))
    have ha : |-δ| ≤ 1 := by rw [abs_neg,abs_of_nonneg g.pos]; linarith [g.tiny]
    have hb : δ+exp (-δ)-1 ≤ δ^2 := by
      linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le ha)).2]
    linarith only [hr,he,mul_le_mul_of_nonneg_left hb (mul_nonneg hs hx.le),
      mul_nonneg (mul_nonneg hs hx.le) (sq_nonneg δ)]
  · have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by have := g.k; omega)
    have h := sum_le_sum (s := range K) fun i hi => hm i (mem_range.mp hi)
    rw [← sum_mul,← sum_mul,sum_const,card_range,nsmul_eq_mul] at h
    have h' : (t:ℝ) ≤ ∑ i ∈ range K, ((tiles N (U i) (U (K-1-i))).card:ℝ) := by
      exact_mod_cast ht'
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hk]
    apply le_of_mul_le_mul_left _ hk
    linarith only [h,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h' (sq_nonneg (K:ℝ))) (pow_nonneg hl 3)]

end Lanes
