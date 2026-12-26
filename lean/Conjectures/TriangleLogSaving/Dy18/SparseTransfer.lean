import Conjectures.TriangleLogSaving.Dy18.Defs
import Conjectures.TriangleLogSaving.Dy15.RoughFamily
import Conjectures.TriangleLogSaving.Dy14.Transfer

/-! The mean of the triple test with a fixed finite family of normalized
    marks. The saving of three logarithms pays for the density of the
    triple family. -/

namespace TriangleDensity.Thin
open Finset Filter KcSieveInterior
noncomputable section

def Shape : Prop :=
  ∀ᶠ N : ℕ in atTop, Dyadic N →
    (∀ z ∈ triples N, Far N (modulus z)) ∧
    ((triples N).card : ℝ) ≤ (N : ℝ) ^ (7 / 10 : ℝ) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ N → 0 ≤ hits N n ∧ hits N n ≤ 1000) ∧
    (∑ z ∈ triples N, 1 / (modulus z : ℝ)) = G N ∧
    tripleSum N = (N : ℝ) * mean N (hits N)

def DensityInput : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ᶠ N : ℕ in atTop, Dyadic N →
    0 < G N ∧ c ≤ lg N ^ 3 * G N ∧ G N ≤ H N ∧ H N ≤ (1 + t) * G N ∧ G N ≤ 1

def normalized (N n : ℕ) : ℝ :=
  if 1 ≤ n ∧ n ≤ N then (hits N n - G N) / 1000 else 0

theorem test_identity {N : ℕ} (he : (∑ z ∈ triples N, 1 / (modulus z : ℝ)) = G N) :
    FamilyTest N (triples N) modulus (fun _ => 1 / 1000) (normalized N) := by
  intro n hn hnN
  rw [normalized, ite_eq_left ⟨hn, hnN⟩, hits, ← he, ← sum_sub_distrib, Finset.sum_div]
  refine sum_congr rfl fun z _ => ?_
  unfold Unmark.hit
  ring

theorem triple_marked (hII : BilinearInput) (hShape : Shape) (hG : DensityInput) :
    MarkedSmall (fun N n => lg N ^ 3 * normalized N n) := by
  let s : ℝ := 1 / 4000
  have hs : 0 < s := by norm_num [s]
  obtain ⟨_, _, hg⟩ := hG
  apply marked_comparison_cube hII hs le_rfl normalized
  filter_upwards [hShape, hg 1 one_pos, rough_small (show 0 < 2 * s by positivity),
    family_control (ι := ℕ × ℕ × ℕ) hs] with N h hgN hz hl
  intro hd
  obtain ⟨hfar,hcount,hbound,heq,_⟩ := h hd
  obtain ⟨hg0,_,_,_,hg1⟩ := hgN hd
  have hD : RoughFamily s N (triples N) modulus := by
    refine fun z hz' => ⟨(hfar z hz').1, fun q hq hqz => ?_⟩
    exact (Real.rpow_le_rpow_of_exponent_le hd.one_le
      (show 2 * s ≤ 1 / 10 by norm_num [s])).trans_lt ((hfar z hz').2.2 q hq hqz)
  have hcard := hcount.trans (Real.rpow_le_rpow_of_exponent_le hd.one_le
    (show 7 / 10 ≤ 1 - 6 * s by norm_num [s]))
  have htest := test_identity heq
  refine ⟨?_, family_stable hz hD htest, hl hd _ _ _ _ hD hcard (by intros; norm_num) ?_ htest⟩
  · intro n
    rw [normalized]
    split_ifs with hn
    · have hb := hbound n hn.1 hn.2
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000),
        div_le_iff₀ (by norm_num : (0 : ℝ) < 1000), abs_le]
      constructor <;> linarith
    simp
  · refine le_trans ?_ (heq.le.trans hg1)
    exact sum_le_sum fun z _ => div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem exponent_bounds (i : ℕ) : 0 < exponent i ∧ exponent i < 1 / 10 := by
  unfold exponent
  exact ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i])⟩

theorem average_marked (hm : MarkedSmall (fun N n => lg N ^ 3 * normalized N n))
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mean N (fun n => averageMark k N n * (lg N ^ 3 * normalized N n))| ≤ t := by
  have h : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range k, Dyadic N →
      |mean N (fun n => Unmark.weight (exponent i) N n * (lg N ^ 3 * normalized N n))| ≤ t := by
    apply (eventually_all_finset (range k)).mpr
    intro i _
    exact Unmark.weight_small mark_good hm (exponent i) (exponent_bounds i).1 (exponent_bounds i).2 t ht
  filter_upwards [h] with N hN
  intro hd
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let f (i n : ℕ) := Unmark.weight (exponent i) N n * (lg N ^ 3 * normalized N n)
  have he : (fun n => averageMark k N n * (lg N ^ 3 * normalized N n)) =
      fun n => (∑ i ∈ range k, f i n) / (k : ℝ) := by
    funext n
    rw [averageMark, div_mul_eq_mul_div, sum_mul]
  rw [he, Unmark.mean_div, mean_finset (range k) f, abs_div, abs_of_pos hk', div_le_iff₀ hk']
  calc
    _ ≤ ∑ i ∈ range k, |mean N (f i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range k, t := sum_le_sum fun i hi => hN i hi hd
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem average_relative (hII : BilinearInput) (hShape : Shape) (hG : DensityInput)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mean N (fun n => averageMark k N n * (hits N n - G N))| ≤ t * G N := by
  have hm := triple_marked hII hShape hG
  obtain ⟨c, hc, hden⟩ := hG
  have ht' : 0 < t * c / 1000 := by positivity
  filter_upwards [average_marked hm hk ht', hden t ht] with N h hD
  intro hd
  have hc' := (hD hd).2.1
  have hl := hd.log_pos
  have he : mean N (fun n => averageMark k N n * (lg N ^ 3 * normalized N n)) =
      lg N ^ 3 / 1000 * mean N (fun n => averageMark k N n * (hits N n - G N)) := by
    rw [← mean_mul]
    apply mean_congr hd
    intro n hn
    obtain ⟨hn0,hnN⟩ := central_range hd hn
    rw [normalized, ite_eq_left ⟨hn0, hnN.le⟩]
    ring
  have h' := h hd
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < lg N ^ 3 / 1000)] at h'
  apply (mul_le_mul_iff_right₀ (show 0 < lg N ^ 3 / 1000 by positivity)).mp
  exact h'.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc' ht.le)
    (by norm_num : (0 : ℝ) ≤ 1000)).trans_eq (by ring))

end
end TriangleDensity.Thin
