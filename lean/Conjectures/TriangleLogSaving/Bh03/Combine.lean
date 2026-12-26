import Conjectures.TriangleLogSaving.Bh03.Grid

noncomputable section
open scoped Classical
open Finset

namespace BH26

private theorem cb_poly_sub (L : Finset ℕ) (x y : ℕ → ℝ) (t : ℝ) :
    poly L y t - poly L x t = poly L (fun n => y n - x n) t := by
  rw [poly, poly, poly, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [Complex.ofReal_sub, sub_mul]

private theorem cb_mono {G L : Finset ℕ} (hG : G ⊆ L) (x : ℕ → ℝ) :
    (∑ l ∈ G, (x l)^2) ≤ ∑ l ∈ L, (x l)^2 :=
  sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => sq_nonneg _)

private theorem cb_osc_bound {z : ℂ} {E K : ℝ} {J : Finset ℕ} {d : ℕ → ℝ}
    (h : ‖z‖ ≤ E + K * ∑ j ∈ J, d j) :
    ‖z‖^2 ≤ 2*E^2 + 2*K^2*(J.card:ℝ)*(∑ j ∈ J, (d j)^2) := by
  have hc : (∑ j ∈ J, d j)^2 ≤ (J.card:ℝ)*(∑ j ∈ J, (d j)^2) :=
    sq_sum_le_card_mul_sum_sq
  have hb := mul_le_mul_of_nonneg_left hc (sq_nonneg K)
  have hn := sq_nonneg (E - K*∑ j ∈ J, d j)
  apply (pow_le_pow_left₀ (norm_nonneg z) h 2).trans
  linarith only [hn, hb]

private theorem cb_good {G L J : Finset ℕ} {s : ℕ → ℂ} {d : ℕ → ℕ → ℝ}
    {F M E K η : ℝ}
    (hG : G ⊆ L) (hL : (L.card:ℝ) = F)
    (hs : ∀ l ∈ G, ‖s l‖ ≤ E + K * ∑ j ∈ J, d j l)
    (hd : ∀ j ∈ J, (∑ l ∈ L, (d j l)^2) ≤ F * (2 * (η*M + E))) :
    (∑ l ∈ G, ‖s l‖^2) ≤ F * (2*E^2 + 4*K^2*(J.card:ℝ)^2*(η*M + E)) := by
  have hc : (G.card:ℝ) ≤ F := hL ▸ Nat.cast_le.mpr (card_le_card hG)
  have hm : (∑ l ∈ G, ∑ j ∈ J, (d j l)^2) ≤
      (J.card:ℝ) * (F * (2 * (η*M + E))) := by
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun j hj => (cb_mono hG (d j)).trans (hd j hj)
  calc
    _ ≤ ∑ l ∈ G, (2*E^2 + 2*K^2*(J.card:ℝ) * ∑ j ∈ J, (d j l)^2) := by
      exact sum_le_sum fun l hl => cb_osc_bound (d := fun j => d j l) (hs l hl)
    _ = (G.card:ℝ)*(2*E^2) + 2*K^2*(J.card:ℝ) * ∑ l ∈ G, ∑ j ∈ J, (d j l)^2 := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
    _ ≤ F*(2*E^2) + 2*K^2*(J.card:ℝ) * ((J.card:ℝ)*(F*(2*(η*M + E)))) := by
      exact add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
        (mul_le_mul_of_nonneg_left hm (by positivity))
    _ = _ := by ring

private theorem cb_fourth {B L : Finset ℕ} {F M : ℝ} (hF : 0 < F) (hM : 0 ≤ M)
    (hB : B ⊆ L) (hc : (B.card:ℝ) ≤ F/2^24) (r : ℕ → ℂ)
    (hr : (∑ l ∈ L, ‖r l‖^4) ≤ F*(4*M^2)) :
    (∑ l ∈ B, ‖r l‖^2) ≤ F*M/2048 := by
  have h4 : (∑ l ∈ B, (‖r l‖^2)^2) ≤ F*(4*M^2) := by
    simp only [← pow_mul, show 2*2 = 4 by rfl]
    exact (sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => by positivity)).trans hr
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ ≤ (B.card:ℝ) * ∑ l ∈ B, (‖r l‖^2)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ F/2^24 * (F * (4*M^2)) := mul_le_mul hc h4 (by positivity) (by positivity)
    _ = _ := by ring

private theorem cb_young (z w : ℂ) {a b d : ℝ} (hd : 0 < d)
    (ha : a = 1/(2*d)) (hb : b = d/2) :
    (z * star w).re ≤ a*‖z‖^2 + b*‖w‖^2 := by
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, norm_star, ha, hb]
  have hm := sq_nonneg (‖z‖ - d * ‖w‖)
  field_simp
  linarith only [hm]

private theorem cb_mixed {L G : Finset ℕ} {F M W : ℝ}
    (hF : 0 < F) (hM : 0 ≤ M) (hG : G ⊆ L) (hc : ((L \ G).card:ℝ) ≤ F/2^24)
    (s r : ℕ → ℂ) (hS : (∑ l ∈ L, ‖s l‖^2) ≤ F*(2*M))
    (hR : (∑ l ∈ L, ‖r l‖^2) ≤ F*(2*M))
    (h4 : (∑ l ∈ L, ‖r l‖^4) ≤ F*(4*M^2))
    (hgood : (∑ l ∈ G, ‖s l‖^2) ≤ F*W) :
    (∑ l ∈ L, (s l * star (r l)).re) ≤ F * (M/32 + (16*W + M/32)) := by
  have hbad : (∑ l ∈ L \ G, (s l * star (r l)).re) ≤ F*(M/32) := by
    have h1 : (∑ l ∈ L \ G, ‖s l‖^2) ≤ F*(2*M) :=
      (cb_mono sdiff_subset (fun l => ‖s l‖)).trans hS
    have h2 := cb_fourth hF hM sdiff_subset hc r h4
    calc
      _ ≤ ∑ l ∈ L \ G, (1/128*‖s l‖^2 + 32*‖r l‖^2) :=
        sum_le_sum fun l _ => cb_young _ _ (show (0:ℝ)<64 by norm_num)
          (by norm_num) (by norm_num)
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        linarith only [h1, h2]
  have hgood' : (∑ l ∈ G, (s l * star (r l)).re) ≤ F*(16*W + M/32) := by
    have h1 : (∑ l ∈ G, ‖r l‖^2) ≤ F*(2*M) :=
      (cb_mono hG (fun l => ‖r l‖)).trans hR
    calc
      _ ≤ ∑ l ∈ G, (16*‖s l‖^2 + 1/64*‖r l‖^2) :=
        sum_le_sum fun l _ => cb_young _ _ (show (0:ℝ)<1/32 by norm_num)
          (by norm_num) (by norm_num)
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        linarith only [h1, hgood]
  rw [← sum_sdiff hG, mul_add]
  exact add_le_add hbad hgood'

private theorem cb_limit {F M W P E A η : ℝ} (hF : 0 < F) (hM : 0 ≤ M)
    (hE : 0 ≤ E) (hA : 0 ≤ A) (hη : A*η ≤ 1/4096)
    (hW : W = 2*E^2 + A*(η*M + E))
    (h : F*(P-M/128) ≤ F*(M/32+(16*W+M/32))) :
    P ≤ M/10 + 16*(A+2)*(E+E^2) := by
  have hh := le_of_mul_le_mul_left h hF
  have h1 := mul_le_mul_of_nonneg_right hη hM
  have h2 := mul_nonneg hA (sq_nonneg E)
  rw [hW] at hh
  linarith only [hh, h1, h2, hM, hE]

private theorem cb_core {L G J : Finset ℕ} {F M P E K η : ℝ}
    {s r : ℕ → ℂ} {d : ℕ → ℕ → ℝ}
    (hF : 0 < F) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hη : 4*K^2*(J.card:ℝ)^2*η ≤ 1/4096)
    (hG : G ⊆ L) (hL : (L.card:ℝ) = F) (hc : ((L \ G).card:ℝ) ≤ F/2^24)
    (hs : ∀ l ∈ G, ‖s l‖ ≤ E + K * ∑ j ∈ J, d j l)
    (hd : ∀ j ∈ J, (∑ l ∈ L, (d j l)^2) ≤ F * (2 * (η*M + E)))
    (hS : (∑ l ∈ L, ‖s l‖^2) ≤ F*(2*M)) (hR : (∑ l ∈ L, ‖r l‖^2) ≤ F*(2*M))
    (h4 : (∑ l ∈ L, ‖r l‖^4) ≤ F*(4*M^2))
    (hmix : F*(P-M/128) ≤ ∑ l ∈ L, (s l * star (r l)).re) :
    P ≤ M/10 + 16*(4*K^2*(J.card:ℝ)^2+2)*(E+E^2) := by
  have hw := cb_good hG hL hs hd
  exact cb_limit hF hM hE (by positivity) hη rfl
    (hmix.trans (cb_mixed hF hM hG hc s r hS hR h4 hw))

theorem combine_finite (m : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ (n : ℕ) (t : ℝ), 2 ≤ n → 256*(n:ℝ)^4 ≤ t →
      ∀ G : Finset ℕ, G ⊆ range (gridSize t) →
        ((range (gridSize t) \ G).card : ℝ) ≤ (gridSize t:ℝ)/2^24 →
      ∀ (x : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (E : ℝ), 0 ≤ E →
        (∀ j ∈ range (m+1), (∑ k ∈ Icc 2 n, (y j k - x k)^2) ≤
          η*(∑ k ∈ Icc 2 n, (x k)^2) + E) →
        (∀ l ∈ G, ‖poly (Icc 2 n) x (grid t l)‖ ≤ E + K *
          ∑ j ∈ range (m+1), ‖poly (Icc 2 n) (y j) (grid t l) - poly (Icc 2 n) x (grid t l)‖) →
        (∑ k ∈ (Icc 2 n).filter Nat.Prime, (x k)^2) ≤
          (∑ k ∈ Icc 2 n, (x k)^2)/10 + C*(E+E^2) := by
  let J := range (m+1)
  let A := 4*K^2*(J.card:ℝ)^2
  have hA : 0 ≤ A :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hK 2)) (sq_nonneg _)
  let η : ℝ := (1/4096)/(A+1)
  have hη : 0 < η := by unfold η; positivity
  have hη' : A*η ≤ 1/4096 := by
    calc
      _ ≤ (A+1)*η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
      _ = _ := mul_div_cancel₀ _ (by positivity : A+1 ≠ 0)
  refine ⟨η, 16*(A+2), hη, by positivity, ?_⟩
  intro n t hn ht G hG hc x y E hE hY hs
  have ht' : 0 < t := by
    have : 0 < (n:ℝ) := by exact_mod_cast (show (0:ℕ) < n by omega)
    exact lt_of_lt_of_le (by positivity) ht
  have hF : 0 < (gridSize t:ℝ) := by exact_mod_cast grid_size_pos ht'
  let s := fun l => poly (Icc 2 n) x (grid t l)
  let r := fun l => poly ((Icc 2 n).filter Nat.Prime) x (grid t l)
  let d := fun j l => ‖poly (Icc 2 n) (y j) (grid t l) - poly (Icc 2 n) x (grid t l)‖
  have hd : ∀ j ∈ J, (∑ l ∈ range (gridSize t), (d j l)^2) ≤
      (gridSize t:ℝ)*(2*(η*(∑ k ∈ Icc 2 n, (x k)^2) + E)) := by
    intro j hj
    simp only [d, cb_poly_sub]
    apply (grid_sq hn ht (fun k => y j k - x k)).trans
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hY j hj) (by norm_num)) hF.le
  have hM : 0 ≤ ∑ k ∈ Icc 2 n, (x k)^2 := sum_nonneg fun k _ => sq_nonneg _
  exact cb_core (s := s) (r := r) (J := J) (d := d) (K := K) (η := η)
    hF hM hE hη' hG (by rw [card_range]) hc hs hd
    (grid_sq hn ht x) (grid_prime_sq hn ht x) (grid_fourth hn ht x) (grid_mixed hn ht x)

end BH26
