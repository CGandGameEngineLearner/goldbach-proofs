import Mathlib
import Conjectures.TriangleLogSaving.Dy18

/- The estimate for bad triples adapts Dy18.SparseTransfer by xiao-qiu-qiu
   and Goldbach-Proofs contributors (Apache-2.0), specializing the test to a subset.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/371058a85120ded95b5750c3f7abd5011c5a0653/lean/Conjectures/TriangleLogSaving/Dy18/SparseTransfer.lean -/

namespace TriangleDensity.Thin
open Finset Filter KcSieveInterior
noncomputable section
open scoped Classical

def observed (N d : ℕ) : ℝ :=
  ∑ t ∈ (Icc 1 N).filter (fun t => 3*N ≤ 8*(d*t) ∧ 8*(d*t) ≤ 5*N), primeLog (N-d*t)

def bad (N : ℕ) := (triples N).filter (fun z => observed N (modulus z) = 0)
def badG (N : ℕ) := ∑ z ∈ bad N, 1 / (modulus z : ℝ)
def badHits (N n : ℕ) := ∑ z ∈ bad N, Unmark.hit (modulus z) n
def badMass (N : ℕ) : ℝ := ∑ z ∈ bad N,
  1/((z.1:ℝ)-1) * (1/((z.2.1:ℝ)-1)) * (1/((z.2.2:ℝ)-1))

theorem bad_subset (N : ℕ) : bad N ⊆ triples N := filter_subset _ _

end
end TriangleDensity.Thin

-- The family comparison below specializes Dy18.SparseTransfer to a subfamily.
namespace TriangleDensity.Thin
open Finset Filter KcSieveInterior
noncomputable section

private def badNormalized (N n : ℕ) : ℝ :=
  if 1 ≤ n ∧ n ≤ N then (badHits N n - badG N) / 1000 else 0

private theorem bad_test_identity {N : ℕ} :
    FamilyTest N (bad N) modulus (fun _ => 1 / 1000) (badNormalized N) := by
  intro n hn hnN
  rw [badNormalized, ite_eq_left ⟨hn, hnN⟩, badHits, badG, ← sum_sub_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  unfold Unmark.hit
  ring

private theorem bad_triple_marked (hII : BilinearInput) (hShape : Shape) (hG : DensityInput) :
    MarkedSmall (fun N n => lg N ^ 3 * badNormalized N n) := by
  let s : ℝ := 1 / 4000
  have hs : 0 < s := by norm_num [s]
  obtain ⟨_, _, hg⟩ := hG
  apply marked_comparison_cube hII hs le_rfl badNormalized
  filter_upwards [hShape, hg 1 one_pos, rough_small (show 0 < 2 * s by positivity),
    family_control (ι := ℕ × ℕ × ℕ) hs] with N h hgN hz hl
  intro hd
  obtain ⟨hfar,hcount,hbound,heq,_⟩ := h hd
  obtain ⟨hg0,_,_,_,hg1⟩ := hgN hd
  have hD : RoughFamily s N (bad N) modulus := by
    refine fun z hz' => ⟨(hfar z (bad_subset N hz')).1, fun q hq hqz => ?_⟩
    exact (Real.rpow_le_rpow_of_exponent_le hd.one_le
      (show 2 * s ≤ 1 / 10 by norm_num [s])).trans_lt ((hfar z (bad_subset N hz')).2.2 q hq hqz)
  have hsub : ((bad N).card : ℝ) ≤ ((triples N).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (bad_subset N)
  have hcard := (hsub.trans hcount).trans (Real.rpow_le_rpow_of_exponent_le hd.one_le
    (show 7 / 10 ≤ 1 - 6 * s by norm_num [s]))
  have hG0 : 0 ≤ badG N := by
    unfold badG
    exact sum_nonneg fun _ _ => by positivity
  have hG1 : badG N ≤ 1 := by
    apply le_trans _ (heq.le.trans hg1)
    unfold badG
    exact sum_le_sum_of_subset_of_nonneg (bad_subset N) (by intros; positivity)
  have htest := bad_test_identity (N := N)
  refine ⟨?_, family_stable hz hD htest, hl hd _ _ _ _ hD hcard (by intros; norm_num) ?_ htest⟩
  · intro n
    rw [badNormalized]
    split_ifs with hn
    · have hnn (z : ℕ × ℕ × ℕ) : 0 ≤ Unmark.hit (modulus z) n := by
        unfold Unmark.hit
        split <;> norm_num
      have hlo : 0 ≤ badHits N n := by
        unfold badHits
        exact sum_nonneg fun z _ => hnn z
      have hhi : badHits N n ≤ 1000 := by
        apply le_trans _ (hbound n hn.1 hn.2).2
        unfold badHits hits
        exact sum_le_sum_of_subset_of_nonneg (bad_subset N) (fun z _ _ => hnn z)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000),
        div_le_iff₀ (by norm_num : (0 : ℝ) < 1000), abs_le]
      constructor <;> linarith
    simp
  · unfold badG at hG1
    refine le_trans ?_ hG1
    exact sum_le_sum fun z _ => div_le_div_of_nonneg_right (by norm_num) (by positivity)

private theorem bad_average_marked (hm : MarkedSmall (fun N n => lg N ^ 3 * badNormalized N n))
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mean N (fun n => averageMark k N n * (lg N ^ 3 * badNormalized N n))| ≤ t := by
  have h : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range k, Dyadic N →
      |mean N (fun n => Unmark.weight (exponent i) N n * (lg N ^ 3 * badNormalized N n))| ≤ t := by
    apply (eventually_all_finset (range k)).mpr
    intro i _
    exact Unmark.weight_small mark_good hm (exponent i) (exponent_bounds i).1 (exponent_bounds i).2 t ht
  filter_upwards [h] with N hN
  intro hd
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let f (i n : ℕ) := Unmark.weight (exponent i) N n * (lg N ^ 3 * badNormalized N n)
  have he : (fun n => averageMark k N n * (lg N ^ 3 * badNormalized N n)) =
      fun n => (∑ i ∈ range k, f i n) / (k : ℝ) := by
    funext n
    rw [averageMark, div_mul_eq_mul_div, sum_mul]
  rw [he, Unmark.mean_div, mean_finset (range k) f, abs_div, abs_of_pos hk', div_le_iff₀ hk']
  calc
    _ ≤ ∑ i ∈ range k, |mean N (f i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range k, t := sum_le_sum fun i hi => hN i hi hd
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem bad_relative (hII : BilinearInput) (hShape : Shape) (hG : DensityInput)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mean N (fun n => averageMark k N n * (badHits N n - badG N))| ≤ t * G N := by
  have hm := bad_triple_marked hII hShape hG
  obtain ⟨c, hc, hden⟩ := hG
  have ht' : 0 < t * c / 1000 := by positivity
  filter_upwards [bad_average_marked hm hk ht', hden t ht] with N h hD
  intro hd
  have hc' := (hD hd).2.1
  have hl := hd.log_pos
  have he : mean N (fun n => averageMark k N n * (lg N ^ 3 * badNormalized N n)) =
      lg N ^ 3 / 1000 * mean N (fun n => averageMark k N n * (badHits N n - badG N)) := by
    rw [← mean_mul]
    apply mean_congr hd
    intro n hn
    obtain ⟨hn0,hnN⟩ := central_range hd hn
    rw [badNormalized, ite_eq_left ⟨hn0, hnN.le⟩]
    ring
  have h' := h hd
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < lg N ^ 3 / 1000)] at h'
  apply (mul_le_mul_iff_right₀ (show 0 < lg N ^ 3 / 1000 by positivity)).mp
  exact h'.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc' ht.le)
    (by norm_num : (0 : ℝ) ≤ 1000)).trans_eq (by ring))

end
end TriangleDensity.Thin

namespace TriangleDensity.Thin
open Finset Filter KcSieveInterior

private theorem observed_zero_at {N d m : ℕ} (hd : Dyadic N)
    (hm : m ∈ ResidueTable.window N) (hdiv : d ∣ m)
    (hz : observed N d = 0) : primeLog (N - m) = 0 := by
  obtain ⟨t, rfl⟩ := hdiv
  rw [ResidueTable.window, mem_Icc] at hm
  have hN := hd.large
  have hp : 0 < d * t := by omega
  have hdt : 0 < t := Nat.pos_of_ne_zero (by intro h; simp [h] at hp)
  have hd' : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hp)
  have hle : t ≤ d * t := Nat.le_mul_of_pos_left t hd'
  have ht : t ∈ (Icc 1 N).filter (fun t => 3*N ≤ 8*(d*t) ∧ 8*(d*t) ≤ 5*N) := by
    rw [mem_filter, mem_Icc]
    obtain ⟨k, hk⟩ := hd.eight
    omega
  have nn (v : ℕ) : 0 ≤ primeLog v := by
    unfold primeLog
    split_ifs with h
    · exact Real.log_nonneg (by exact_mod_cast h.one_le)
    · exact le_rfl
  unfold observed at hz
  exact (sum_eq_zero_iff_of_nonneg (fun u _ => nn (N - d*u))).mp hz t ht

theorem bad_zero {N : ℕ} (hd : Dyadic N) (k : ℕ) :
    mean N (fun n => averageMark k N n * badHits N n) = 0 := by
  rw [mean_mirror hd]
  rw [div_eq_zero_iff]
  left
  refine sum_eq_zero fun m hm => ?_
  simp only [badHits, mul_sum]
  refine sum_eq_zero fun z hz => ?_
  by_cases h : modulus z ∣ m
  · rw [observed_zero_at hd hm h (mem_filter.mp hz).2, zero_mul]
  · simp only [Unmark.hit, if_neg h, mul_zero]

end TriangleDensity.Thin

namespace TriangleDensity.Thin
open Finset
open scoped Classical

private theorem bad_point_27 (a b c : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    1/(a-1) * (1/(b-1)) * (1/(c-1)) ≤ 8 * (1/(a*b*c)) := by
  have ha0 : 0 < a-1 := by linarith
  have hb0 : 0 < b-1 := by linarith
  have hc0 : 0 < c-1 := by linarith
  have ha1 : 0 < a := by linarith
  have hb1 : 0 < b := by linarith
  have hc1 : 0 < c := by linarith
  have ha' : 1/(a-1) ≤ 2/a := (div_le_div_iff₀ ha0 ha1).mpr (by linarith)
  have hb' : 1/(b-1) ≤ 2/b := (div_le_div_iff₀ hb0 hb1).mpr (by linarith)
  have hc' : 1/(c-1) ≤ 2/c := (div_le_div_iff₀ hc0 hc1).mpr (by linarith)
  calc
    _ ≤ 2/a * (2/b) * (2/c) :=
      mul_le_mul (mul_le_mul ha' hb' (by positivity) (by positivity)) hc'
        (by positivity) (by positivity)
    _ = _ := by rw [div_mul_div_comm, div_mul_div_comm]; ring

theorem bad_weight (N : ℕ) : badMass N ≤ 8 * badG N := by
  unfold badMass badG
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  rintro ⟨p,q,r⟩ hz
  obtain ⟨hp,hqr⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
  obtain ⟨hq,hr⟩ := Finset.mem_product.mp hqr
  have low {i b : ℕ} (hi : i ∈ pool N b) : 2 ≤ (i : ℝ) := by
    have hn : 2 ≤ i := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
    exact_mod_cast hn
  simp only [modulus, Nat.cast_mul]
  exact bad_point_27 _ _ _ (low hp) (low hq) (low hr)

theorem bad_mass_eq (N : ℕ) :
    badMass N = ∑ p ∈ pool N 17, ∑ q ∈ pool N 20, ∑ r ∈ pool N 23,
      if observed N (p*q*r) = 0 then
        1/((p:ℝ)-1) * (1/((q:ℝ)-1)) * (1/((r:ℝ)-1)) else 0 := by
  rw [badMass, bad, Finset.sum_filter]
  simp only [triples, modulus, Finset.sum_product]
  refine sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => sum_congr rfl (fun r _ => ?_)))
  by_cases hh : observed N (p*q*r) = 0 <;> simp [hh]

end TriangleDensity.Thin

namespace TriangleDensity.Thin
open Finset Filter KcSieveInterior

theorem almost_every (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, 34 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      0 < H (2 ^ k) ∧ badMass (2 ^ k) ≤ ε * H (2 ^ k) := by
  have hs : Shape := triple_shape
  have hg : DensityInput := triple_density ap_input
  have hr : Removal := removal (majorant selberg_input)
  have hc : (0:ℝ) < 1/16 := by norm_num
  obtain ⟨r,hr1,hrm⟩ := hr _ hc
  have hsmall := bad_relative bilinear_input hs hg hr1 (show 0 < ε / 64 by positivity)
  obtain ⟨_,_,hden⟩ := hg
  have hw : ∀ᶠ N : ℕ in atTop, Dyadic N → 0 < H N ∧ badMass N ≤ ε * H N := by
    filter_upwards [hrm, density_quarter ap_input hc, hsmall, hden 1 one_pos] with N hm hd hb hgN
    intro hN
    obtain ⟨hg0,_,hgh,_,_⟩ := hgN hN
    have h1 : |mean N (fun n => averageMark r N n - 1)| ≤ 1/16 := by
      simpa only [Unmark.hit, one_dvd, ite_true, mul_one, Nat.cast_one, div_one]
        using hm hN 1 (one_far hN)
    have h2 := hd hN
    rw [mean_sub, mean_const] at h1
    have hl : 1/8 ≤ mean N (averageMark r N) := by
      rw [abs_le] at h1 h2
      linarith only [h1.1,h2.1]
    have hx := hb hN
    have heq : (fun n => averageMark r N n * (badHits N n - badG N)) =
        fun n => averageMark r N n * badHits N n - badG N * averageMark r N n := by
      funext n; ring
    rw [heq, mean_sub, bad_zero hN, mean_mul, zero_sub, abs_neg] at hx
    have hbg : 0 ≤ badG N := sum_nonneg (fun _ _ => by positivity)
    have hp := (le_abs_self _).trans hx
    have hl' := mul_le_mul_of_nonneg_left hl hbg
    have hu := mul_le_mul_of_nonneg_left hgh he.le
    exact ⟨hg0.trans_le hgh, by linarith only [hp,hl',hu,bad_weight N]⟩
  obtain ⟨K,_,hK⟩ := dyadic_eventually hw
  exact ⟨max 34 K,le_max_left _ _,fun k hk => hK k ((le_max_right _ _).trans hk)⟩
end TriangleDensity.Thin

private theorem congr_real_choice {a b : Prop} [Decidable a] [Decidable b] {x y : ℝ}
    (hab : a = b) : (if a then x else y) = (if b then x else y) := by
  subst b
  by_cases h : a <;> simp [h]

theorem Conjectures.TriangleLogSaving.Dy20 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
∀ ε : ℝ, 0 < ε →
∃ K : ℕ, 34 ≤ K ∧ ∀ k : ℕ, K ≤ k →
let X : ℕ := 2^k
let P := fun b : ℕ => (Finset.Icc 2 X).filter fun p =>
  Nat.Prime p ∧ X^b < p^100 ∧ p^100 ≤ 2^100 * X^b
let a := fun p : ℕ => (1 : ℝ) / ((p : ℝ)-1)
let h := fun b : ℕ => ∑ p ∈ P b, a p
let H := h 17 * h 20 * h 23
let J := fun d : ℕ => (Finset.Icc 1 X).filter fun t => 3*X ≤ 8*(d*t) ∧ 8*(d*t) ≤ 5*X
let w := fun n : ℕ => if Nat.Prime n then Real.log (n : ℝ) else 0
let total := fun g : ℕ → ℕ → ℕ → ℝ => ∑ p ∈ P 17, ∑ q ∈ P 20, ∑ r ∈ P 23, g p q r
let Y := fun d : ℕ => ∑ t ∈ J d, w (X-d*t)
0 < H ∧ total (fun p q r => if Y (p*q*r) = 0 then a p * a q * a r else 0) ≤ ε*H) := by
  intro ε he
  obtain ⟨K,hK,h⟩ := TriangleDensity.Thin.almost_every ε he
  refine ⟨K,hK,fun k hk => ?_⟩
  have hx := h k hk
  rw [TriangleDensity.Thin.bad_mass_eq] at hx
  dsimp only [TriangleDensity.Thin.observed, TriangleDensity.Thin.H, TriangleDensity.Thin.h,
    TriangleDensity.Thin.pool, TriangleDensity.primeLog] at hx
  convert hx using 1 <;> congr!
  dsimp only
  apply congr_real_choice
  congr!
