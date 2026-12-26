import Mathlib
import Conjectures.TriangleLogSaving.Dy18

/- The estimate for arbitrary subfamilies adapts Dy18.SparseTransfer and Dy18.Relative by xiao-qiu-qiu
   and Goldbach-Proofs contributors (Apache-2.0), specializing the test to a subset.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/371058a85120ded95b5750c3f7abd5011c5a0653/lean/Conjectures/TriangleLogSaving/Dy18/SparseTransfer.lean -/

-- The family comparison below specializes Dy18.SparseTransfer to a subfamily.
namespace TriangleDensity.Thin.Sub19
open Finset Filter KcSieveInterior
noncomputable section

section
variable (S : ℕ → Finset (ℕ × ℕ × ℕ))
variable (hS : ∀ N, S N ⊆ triples N)

private def subG (N : ℕ) := ∑ z ∈ S N, 1 / (modulus z : ℝ)
private def subHits (N n : ℕ) := ∑ z ∈ S N, Unmark.hit (modulus z) n

private def subNormalized (N n : ℕ) : ℝ :=
  if 1 ≤ n ∧ n ≤ N then (subHits S N n - subG S N) / 1000 else 0

private theorem sub_test_identity {N : ℕ} :
    FamilyTest N (S N) modulus (fun _ => 1 / 1000) (subNormalized S N) := by
  intro n hn hnN
  rw [subNormalized, ite_eq_left ⟨hn, hnN⟩, subHits, subG, ← sum_sub_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  unfold Unmark.hit
  ring

include hS in
private theorem sub_triple_marked (hII : BilinearInput) (hShape : Shape) (hG : DensityInput) :
    MarkedSmall (fun N n => lg N ^ 3 * subNormalized S N n) := by
  let s : ℝ := 1 / 4000
  have hs : 0 < s := by norm_num [s]
  obtain ⟨_, _, hg⟩ := hG
  apply marked_comparison_cube hII hs le_rfl (subNormalized S)
  filter_upwards [hShape, hg 1 one_pos, rough_small (show 0 < 2 * s by positivity),
    family_control (ι := ℕ × ℕ × ℕ) hs] with N h hgN hz hl
  intro hd
  obtain ⟨hfar,hcount,hbound,heq,_⟩ := h hd
  obtain ⟨_,_,_,_,hg1⟩ := hgN hd
  have hD : RoughFamily s N (S N) modulus := by
    refine fun z hz' => ⟨(hfar z (hS N hz')).1, fun q hq hqz => ?_⟩
    exact (Real.rpow_le_rpow_of_exponent_le hd.one_le
      (show 2 * s ≤ 1 / 10 by norm_num [s])).trans_lt ((hfar z (hS N hz')).2.2 q hq hqz)
  have hsub : ((S N).card : ℝ) ≤ ((triples N).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (hS N)
  have hcard := (hsub.trans hcount).trans (Real.rpow_le_rpow_of_exponent_le hd.one_le
    (show 7 / 10 ≤ 1 - 6 * s by norm_num [s]))
  have hG0 : 0 ≤ subG S N := by
    unfold subG
    exact sum_nonneg fun _ _ => by positivity
  have hG1 : subG S N ≤ 1 := by
    apply le_trans _ (heq.le.trans hg1)
    unfold subG
    exact sum_le_sum_of_subset_of_nonneg (hS N) (by intros; positivity)
  have htest := sub_test_identity S (N := N)
  refine ⟨?_, family_stable hz hD htest, hl hd _ _ _ _ hD hcard (by intros; norm_num) ?_ htest⟩
  · intro n
    rw [subNormalized]
    split_ifs with hn
    · have hnn (z : ℕ × ℕ × ℕ) : 0 ≤ Unmark.hit (modulus z) n := by
        unfold Unmark.hit
        split <;> norm_num
      have hlo : 0 ≤ subHits S N n := by
        unfold subHits
        exact sum_nonneg fun z _ => hnn z
      have hhi : subHits S N n ≤ 1000 := by
        apply le_trans _ (hbound n hn.1 hn.2).2
        unfold subHits hits
        exact sum_le_sum_of_subset_of_nonneg (hS N) (fun z _ _ => hnn z)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000),
        div_le_iff₀ (by norm_num : (0 : ℝ) < 1000), abs_le]
      constructor <;> linarith
    simp
  · unfold subG at hG1
    refine le_trans ?_ hG1
    exact sum_le_sum fun z _ => div_le_div_of_nonneg_right (by norm_num) (by positivity)

private theorem sub_average_marked (hm : MarkedSmall (fun N n => lg N ^ 3 * subNormalized S N n))
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mean N (fun n => averageMark k N n * (lg N ^ 3 * subNormalized S N n))| ≤ t := by
  have h : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range k, Dyadic N →
      |mean N (fun n => Unmark.weight (exponent i) N n * (lg N ^ 3 * subNormalized S N n))| ≤ t := by
    apply (eventually_all_finset (range k)).mpr
    intro i _
    exact Unmark.weight_small mark_good hm (exponent i) (exponent_bounds i).1 (exponent_bounds i).2 t ht
  filter_upwards [h] with N hN
  intro hd
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let f (i n : ℕ) := Unmark.weight (exponent i) N n * (lg N ^ 3 * subNormalized S N n)
  have he : (fun n => averageMark k N n * (lg N ^ 3 * subNormalized S N n)) =
      fun n => (∑ i ∈ range k, f i n) / (k : ℝ) := by
    funext n
    rw [averageMark, div_mul_eq_mul_div, sum_mul]
  rw [he, Unmark.mean_div, mean_finset (range k) f, abs_div, abs_of_pos hk', div_le_iff₀ hk']
  calc
    _ ≤ ∑ i ∈ range k, |mean N (f i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range k, t := sum_le_sum fun i hi => hN i hi hd
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

include hS in
private theorem sub_relative (hII : BilinearInput) (hShape : Shape) (hG : DensityInput)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mean N (fun n => averageMark k N n * (subHits S N n - subG S N))| ≤ t * G N := by
  have hm := sub_triple_marked S hS hII hShape hG
  obtain ⟨c, hc, hden⟩ := hG
  have ht' : 0 < t * c / 1000 := by positivity
  filter_upwards [sub_average_marked S hm hk ht', hden t ht] with N h hD
  intro hd
  have hc' := (hD hd).2.1
  have hl := hd.log_pos
  have he : mean N (fun n => averageMark k N n * (lg N ^ 3 * subNormalized S N n)) =
      lg N ^ 3 / 1000 * mean N (fun n => averageMark k N n * (subHits S N n - subG S N)) := by
    rw [← mean_mul]
    apply mean_congr hd
    intro n hn
    obtain ⟨hn0,hnN⟩ := central_range hd hn
    rw [subNormalized, ite_eq_left ⟨hn0, hnN.le⟩]
    ring
  have h' := h hd
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < lg N ^ 3 / 1000)] at h'
  apply (mul_le_mul_iff_right₀ (show 0 < lg N ^ 3 / 1000 by positivity)).mp
  exact h'.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc' ht.le)
    (by norm_num : (0 : ℝ) ≤ 1000)).trans_eq (by ring))

-- Mark removal follows Dy18.Relative. The comparison still uses the full mass G.
private theorem loss {N k : ℕ} {t : ℝ}
    (hd : Dyadic N) (ht : 0 < t)
    (hfar : ∀ z ∈ S N, Far N (modulus z))
    (hG : subG S N ≤ G N)
    (h : ∀ d : ℕ, Far N d →
      |mean N (fun n => (averageMark k N n - 1) * Unmark.hit d n)| ≤ t / (d : ℝ))
    (hm : |mean N (fun n => averageMark k N n * (subHits S N n - subG S N))| ≤ t * G N) :
    |mean N (subHits S N) - subG S N * density N| ≤ 3 * t * G N := by
  have hsum : |mean N (fun n => (averageMark k N n - 1) * subHits S N n)| ≤ t * G N := by
    let F (z : ℕ × ℕ × ℕ) (n : ℕ) := (averageMark k N n - 1) * Unmark.hit (modulus z) n
    have heq : (fun n => (averageMark k N n - 1) * subHits S N n) =
        (fun n => ∑ z ∈ S N, F z n) := by
      funext n
      rw [subHits, mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hG ht.le)
    rw [heq, mean_finset (S N) F, subG, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
    rw [mul_one_div]
    exact h _ (hfar z hz)
  have h1 : |mean N (fun n => averageMark k N n - 1)| ≤ t := by
    simpa only [Unmark.hit, one_dvd, ite_true, mul_one, Nat.cast_one, div_one]
      using h 1 (one_far hd)
  have h0 : 0 ≤ subG S N := sum_nonneg fun _ _ => by positivity
  have h2 : |mean N (fun n => subG S N * (averageMark k N n - 1))| ≤ G N * t := by
    rw [mean_mul, abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_left h1 h0).trans (mul_le_mul_of_nonneg_right hG ht.le)
  have heq : (fun n => averageMark k N n * (subHits S N n - subG S N)) =
      fun n => (averageMark k N n - 1) * subHits S N n -
        subG S N * (averageMark k N n - 1) + (subHits S N n - subG S N) := by
    funext n
    ring
  rw [heq, mean_add, mean_sub, mean_sub, mean_const] at hm
  rw [abs_le] at hsum h2 hm ⊢
  constructor <;> linarith only [hsum.1, hsum.2, h2.1, h2.2, hm.1, hm.2]

end

theorem relative (S : ℕ → Finset (ℕ × ℕ × ℕ)) (hS : ∀ N, S N ⊆ triples N) {t : ℝ}
    (ht : 0 < t) : ∀ᶠ N : ℕ in atTop, Dyadic N →
    |∑ z ∈ S N, (mean N (Unmark.hit (modulus z)) - (1 / (modulus z : ℝ)) / 4)| ≤ 4 * t * G N := by
  have hs : Shape := triple_shape
  have hg : DensityInput := triple_density ap_input
  have hr : Removal := removal (majorant selberg_input)
  obtain ⟨k,hk,hK⟩ := hr t ht
  have hm := sub_relative S hS bilinear_input hs hg hk ht
  filter_upwards [hs, hK, hm, density_quarter ap_input ht] with N hsN hrN hmN hqN
  intro hd
  obtain ⟨hfar,_,_,he,_⟩ := hsN hd
  have hG : subG S N ≤ G N := by
    rw [subG, ← he]
    exact sum_le_sum_of_subset_of_nonneg (hS N) (by intros; positivity)
  have h0 : 0 ≤ subG S N := sum_nonneg fun _ _ => by positivity
  have hy := loss S hd ht (fun z hz => hfar z (hS N hz)) hG (hrN hd) (hmN hd)
  have hq : |subG S N * density N - subG S N * (1/4)| ≤ G N * t := by
    rw [← mul_sub, abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_left (hqN hd) h0).trans (mul_le_mul_of_nonneg_right hG ht.le)
  have hsum : (∑ z ∈ S N, (1 / (modulus z : ℝ)) / 4) = subG S N * (1/4) := by
    rw [subG, sum_mul]
    exact sum_congr rfl fun z _ => by ring
  have hmean : (∑ z ∈ S N, mean N (Unmark.hit (modulus z))) = mean N (subHits S N) :=
    (mean_finset (S N) (fun z => Unmark.hit (modulus z))).symm
  rw [sum_sub_distrib, hsum, hmean]
  exact (abs_sub_le _ (subG S N * density N) _).trans ((add_le_add hy hq).trans_eq (by ring))

end
end TriangleDensity.Thin.Sub19

/- The majorant and the window reindexing here use the framework of
   xiao-qiu-qiu and Goldbach-Proofs contributors (Apache-2.0), Dy18.Defs,
   Dy18.Majorant, Dy18.Removal (smooth_one) and Dy18.TripleShape (multiples).
   The change of variables below is proved directly by a finite bijection.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/371058a85120ded95b5750c3f7abd5011c5a0653/lean/Conjectures/TriangleLogSaving/Dy18 -/

namespace TriangleDensity.Thin.Upper19
open Filter Finset KcSieveInterior
noncomputable section

theorem bounded : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Dyadic N →
    ∀ d : ℕ, Far N d → 0 ≤ mean N (Unmark.hit d) ∧ (d : ℝ) * mean N (Unmark.hit d) ≤ C := by
  obtain ⟨C, hC, hM⟩ := majorant selberg_input
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [hM 1 zero_lt_one] with N hN
  intro hd d h
  constructor
  · rw [mean_mirror hd]
    refine div_nonneg (sum_nonneg fun m _ => mul_nonneg ?_ ?_) (Nat.cast_nonneg _)
    · unfold primeLog
      split_ifs with hp
      · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
      · exact le_rfl
    · unfold Unmark.hit
      split_ifs <;> norm_num
  · obtain ⟨κ, w, _, hκ, _, dom, tests⟩ := hN hd d h
    have hone : Smooth N 1 := by
      refine ⟨le_rfl, Nat.coprime_one_left _, ?_, ?_⟩
      · rw [Nat.cast_one]
        exact Real.one_le_rpow hd.one_le (by norm_num)
      · simp
    have htest := tests 1 hone
    rw [show Unmark.density 1 = 1 by simp [Unmark.density], mul_one, mul_one] at htest
    have hu : (d : ℝ) * mean N (Unmark.hit d) ≤ avg N w (Unmark.hit 1) := by
      have hh : (fun n => Unmark.hit d n * Unmark.hit 1 n) = Unmark.hit d := by
        funext n
        rw [show Unmark.hit 1 n = 1 by simp [Unmark.hit], mul_one]
      simpa only [hh] using dom (Unmark.hit 1) (fun n => by simp [Unmark.hit])
    linarith only [hu, hκ, (abs_le.mp htest).2]

def obs (N d : ℕ) : ℝ :=
  ∑ t ∈ (Icc 1 N).filter (fun t => 3*N ≤ 8*(d*t) ∧ 8*(d*t) ≤ 5*N), primeLog (N-d*t)

theorem obs_eq {N d : ℕ} (hd : Dyadic N) (h : 0 < d) :
    obs N d = (N:ℝ) * mean N (Unmark.hit d) := by
  have hp : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one hd.one_le
  rw [mean_mirror hd, ← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
  calc
    _ = ∑ m ∈ (ResidueTable.window N).filter (fun m => d ∣ m), primeLog (N-m) := by
      unfold obs
      obtain ⟨j, hj⟩ := hd.eight
      refine sum_bij (fun t _ => d*t) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        refine mem_filter.mpr ⟨?_, Nat.dvd_mul_right d t⟩
        rw [ResidueTable.window, mem_Icc]
        have := (mem_filter.mp ht).2
        omega
      · intro t _ u _ he
        exact Nat.eq_of_mul_eq_mul_left h he
      · intro m hm
        obtain ⟨hm, ⟨t, rfl⟩⟩ := mem_filter.mp hm
        refine ⟨t, ?_, rfl⟩
        rw [ResidueTable.window, mem_Icc] at hm
        rw [mem_filter, mem_Icc]
        have hN := hd.large
        have hle : t ≤ d*t := Nat.le_mul_of_pos_left t h
        have hz : t = 0 → d*t = 0 := by intro h0; simp [h0]
        omega
    _ = _ := by simp only [Unmark.hit, sum_filter, mul_ite, mul_one, mul_zero]

end
end TriangleDensity.Thin.Upper19

namespace TriangleDensity.Thin.Center19
open Finset
noncomputable section

def energy (N : ℕ) (F : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ pool N 17, ∑ q ∈ pool N 20, ∑ r ∈ pool N 23,
    1/((p:ℝ)-1) * (1/((q:ℝ)-1)) * (1/((r:ℝ)-1)) * (F p q r)^2

def centered (N : ℕ) (F : ℕ → ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ :=
  let a := fun p : ℕ => (1 : ℝ) / ((p : ℝ)-1)
  let G := fun p q r : ℕ =>
    F p q r - (∑ i ∈ pool N 17, a i * F i q r) / h N 17
  let B := fun p q r : ℕ =>
    G p q r - (∑ i ∈ pool N 20, a i * G p i r) / h N 20
  let T := fun p q r : ℕ =>
    B p q r - (∑ i ∈ pool N 23, a i * B p q i) / h N 23
  T

private theorem wpos19 {N b i : ℕ} (hi : i ∈ pool N b) :
    0 < 1/((i : ℝ)-1) := by
  have hn : 2 ≤ i := (mem_Icc.mp (mem_filter.mp hi).1).1
  have hr : (2 : ℝ) ≤ i := by exact_mod_cast hn
  exact one_div_pos.mpr (by linarith)

private theorem project19 (N b : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    (∑ i ∈ pool N b, 1/((i:ℝ)-1) *
      (f i - (∑ t ∈ pool N b, 1/((t:ℝ)-1)*f t) / h N b)^2) ≤
      ∑ i ∈ pool N b, 1/((i:ℝ)-1) * (f i - c)^2 := by
  by_cases hn : (pool N b).Nonempty
  · let a := fun i : ℕ => 1/((i:ℝ)-1)
    let m := (∑ i ∈ pool N b, a i * f i) / h N b
    have hs : 0 < h N b := sum_pos (fun _ hi => wpos19 hi) hn
    have hz : ∑ i ∈ pool N b, a i * (f i - m) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      change (∑ i ∈ pool N b, a i * f i) - h N b * m = 0
      exact sub_eq_zero.mpr (mul_div_cancel₀ _ hs.ne').symm
    have he : ∀ i, a i * (f i - c)^2 =
        a i * (f i - m)^2 + 2*(m-c) * (a i * (f i-m)) + a i * (m-c)^2 :=
      fun i => by ring
    change (∑ i ∈ pool N b, a i * (f i - m)^2) ≤ ∑ i ∈ pool N b, a i * (f i - c)^2
    conv_rhs => arg 2; ext i; rw [he]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun _ hi => mul_nonneg (wpos19 hi).le (sq_nonneg _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

private theorem rotate19 (P Q R : Finset ℕ) (g : ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ P, ∑ q ∈ Q, ∑ r ∈ R, g p q r) =
    (∑ q ∈ Q, ∑ r ∈ R, ∑ p ∈ P, g p q r) := by
  rw [sum_comm]
  exact sum_congr rfl (fun q _ => sum_comm)

theorem contract (N : ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    energy N (centered N F) ≤ energy N (fun p q r => F p q r - 1) := by
  let a := fun p : ℕ => (1 : ℝ) / ((p : ℝ)-1)
  let G := fun p q r : ℕ =>
    F p q r - (∑ i ∈ pool N 17, a i * F i q r) / h N 17
  let B := fun p q r : ℕ =>
    G p q r - (∑ i ∈ pool N 20, a i * G p i r) / h N 20
  let T := fun p q r : ℕ =>
    B p q r - (∑ i ∈ pool N 23, a i * B p q i) / h N 23
  change energy N T ≤ _
  calc
    energy N T ≤ energy N B := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      have hm := mul_le_mul_of_nonneg_left (project19 N 23 (B p q) 0)
        (mul_nonneg (wpos19 hp).le (wpos19 hq).le)
      rw [mul_sum, mul_sum] at hm
      simpa only [T, a, sub_zero, mul_assoc] using hm
    _ ≤ energy N G := by
      apply sum_le_sum
      intro p hp
      rw [sum_comm, sum_comm (s := pool N 20) (t := pool N 23)]
      apply sum_le_sum
      intro r hr
      have hm := mul_le_mul_of_nonneg_left (project19 N 20 (fun q => G p q r) 0)
        (mul_nonneg (wpos19 hp).le (wpos19 hr).le)
      rw [mul_sum, mul_sum] at hm
      simpa only [B, a, sub_zero, mul_assoc, mul_comm, mul_left_comm] using hm
    _ ≤ _ := by
      unfold energy
      rw [rotate19, rotate19 (pool N 17) (pool N 20) (pool N 23)]
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro r hr
      have hm := mul_le_mul_of_nonneg_left (project19 N 17 (fun p => F p q r) 1)
        (mul_nonneg (wpos19 hq).le (wpos19 hr).le)
      rw [mul_sum, mul_sum] at hm
      simpa only [G, a, mul_assoc, mul_comm, mul_left_comm] using hm

end
end TriangleDensity.Thin.Center19

namespace TriangleDensity.Thin.Moment19
open Finset Filter
open scoped Classical
noncomputable section

def gap (N : ℕ) (z : ℕ × ℕ × ℕ) : ℝ :=
  mean N (Unmark.hit (modulus z)) - (1 / (modulus z : ℝ)) / 4

theorem l1 {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Dyadic N → (∑ z ∈ triples N, |gap N z|) ≤ 8*t*G N := by
  let A := fun N => (triples N).filter (fun z => 0 ≤ gap N z)
  let B := fun N => (triples N).filter (fun z => ¬0 ≤ gap N z)
  filter_upwards [Sub19.relative A (fun _ => filter_subset _ _) ht,
    Sub19.relative B (fun _ => filter_subset _ _) ht] with N hA hB
  intro hd
  have ha : |∑ z ∈ A N, gap N z| ≤ 4*t*G N := hA hd
  have hb : |∑ z ∈ B N, gap N z| ≤ 4*t*G N := hB hd
  have he : (∑ z ∈ triples N, |gap N z|) =
      (∑ z ∈ A N, gap N z) - (∑ z ∈ B N, gap N z) := by
    unfold A B
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    by_cases h : 0 ≤ gap N z
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (lt_of_not_ge h)]
  rw [he]
  rw [abs_le] at ha hb
  linarith only [ha.2,hb.1]

def a (z : ℕ × ℕ × ℕ) : ℝ :=
  1/((z.1:ℝ)-1)*(1/((z.2.1:ℝ)-1))*(1/((z.2.2:ℝ)-1))

def value (N p q r : ℕ) : ℝ :=
  ((p : ℝ)-1)*((q : ℝ)-1)*((r : ℝ)-1)*Upper19.obs N (p*q*r)/((N:ℝ)/4)

theorem total_a (N : ℕ) : (∑ z ∈ triples N, a z) = H N := by
  simp only [triples, a, sum_product, H, h, ← mul_sum, ← sum_mul]

private theorem scalar {a b v y C : ℝ} (ha : 0 < a) (hb : b ≤ a)
    (hy : 0 ≤ y) (hc : 0 < C) (hmax : y ≤ C * b) (he : a * v = 4*y) :
    a * (v - 1)^2 ≤ (4*C+1) * (4*|y - b/4| + (a-b)) := by
  have hv : |v - 1| ≤ 4*C+1 := by
    have h0 : 0 ≤ v := nonneg_of_mul_nonneg_right ((show 0 ≤ 4*y by positivity).trans_eq he.symm) ha
    have h1 : v ≤ 4*C := by
      apply (mul_le_mul_iff_right₀ ha).mp
      linarith only [he,hmax,mul_le_mul_of_nonneg_left hb hc.le]
    rw [abs_le]
    constructor <;> linarith
  have hw : a * |v - 1| ≤ 4*|y - b/4| + (a-b) := by
    rw [show a * |v - 1| = |a * (v - 1)| by rw [abs_mul, abs_of_pos ha], mul_sub, he, abs_le]
    constructor <;> linarith only [le_abs_self (y-b/4), neg_le_abs (y-b/4), hb]
  calc
    a * (v - 1)^2 = |v-1| * (a*|v-1|) := by rw [mul_left_comm, ← sq, sq_abs]
    _ ≤ (4*C+1) * (4*|y - b/4| + (a-b)) := mul_le_mul hv hw (by positivity) (by positivity)

theorem pointwise {N : ℕ} (hd : Dyadic N) {C : ℝ} (hc : 0 < C)
    (hbd : ∀ d : ℕ, Far N d → 0 ≤ mean N (Unmark.hit d) ∧
      (d : ℝ) * mean N (Unmark.hit d) ≤ C)
    (hf : ∀ z ∈ triples N, Far N (modulus z)) (z : ℕ × ℕ × ℕ) (hz : z ∈ triples N) :
    a z * (value N z.1 z.2.1 z.2.2 - 1)^2 ≤
      (4*C+1) * (4*|gap N z| + (a z - 1 / (modulus z : ℝ))) := by
  have hfar := hf z hz
  obtain ⟨hy, hmax⟩ := hbd _ hfar
  have hd' : 0 < (modulus z : ℝ) := by exact_mod_cast hfar.1
  have hmax' : mean N (Unmark.hit (modulus z)) ≤ C * (1 / (modulus z : ℝ)) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hd', mul_comm]
    exact hmax
  obtain ⟨hp, hqr⟩ := mem_product.mp hz
  obtain ⟨hq, hr⟩ := mem_product.mp hqr
  have pos {x k : ℕ} (h : x ∈ pool N k) : 0 < (x:ℝ)-1 := by
    have hh := (mem_Icc.mp (mem_filter.mp h).1).1
    exact sub_pos.mpr (by exact_mod_cast (show 1 < x by omega))
  have hp' := pos hp
  have hq' := pos hq
  have hr' := pos hr
  have ha : 0 < a z := by unfold a; positivity
  have hab : 1 / (modulus z : ℝ) ≤ a z := by
    unfold modulus a
    rw [Nat.cast_mul, Nat.cast_mul, div_mul_div_comm, div_mul_div_comm, one_mul, one_mul]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul (mul_le_mul (sub_le_self _ zero_le_one) (sub_le_self _ zero_le_one)
        hq'.le (by positivity)) (sub_le_self _ zero_le_one) hr'.le (by positivity)
  apply scalar ha hab hy hc hmax'
  have ho := Upper19.obs_eq hd (d := modulus z) hfar.1
  unfold modulus at ho ⊢
  unfold a value
  rw [ho]
  have hN := hd.pos
  field_simp

theorem energy_eq (N : ℕ) :
    Center19.energy N (fun p q r => value N p q r - 1) =
      ∑ z ∈ triples N, a z * (value N z.1 z.2.1 z.2.2 - 1)^2 := by
  simp only [triples, sum_product, Center19.energy, a]

theorem moment (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, 34 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      let N := 2 ^ k
      0 < H N ∧ Center19.energy N (Center19.centered N (value N)) ≤ ε * H N := by
  obtain ⟨C, hc, hb⟩ := Upper19.bounded
  let t := ε / ((4*C+1)*33)
  have ht : 0 < t := by unfold t; positivity
  have hs : Shape := triple_shape
  have hg : DensityInput := triple_density ap_input
  obtain ⟨_,_,hg'⟩ := hg
  have ev : ∀ᶠ N : ℕ in atTop, Dyadic N →
      0 < H N ∧ Center19.energy N (Center19.centered N (value N)) ≤ ε * H N := by
    filter_upwards [hb,hs,hg' t ht,l1 ht] with N hbd hsN hgN hL
    intro hd
    obtain ⟨hg0,_,hgh,hh,_⟩ := hgN hd
    obtain ⟨hf,_,_,heq,_⟩ := hsN hd
    refine ⟨hg0.trans_le hgh, (Center19.contract N (value N)).trans ?_⟩
    rw [energy_eq]
    apply (sum_le_sum (pointwise hd hc (hbd hd) hf)).trans
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib, total_a, heq]
    calc
      _ ≤ (4*C+1) * (33*t*G N) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hL hd,hh]
      _ = ε * G N := by
        dsimp [t]
        field_simp
      _ ≤ ε * H N := mul_le_mul_of_nonneg_left hgh he.le
  obtain ⟨K,_,hK⟩ := dyadic_eventually ev
  exact ⟨max 34 K,le_max_left _ _,fun k hk => hK k ((le_max_right _ _).trans hk)⟩

end
end TriangleDensity.Thin.Moment19

theorem Conjectures.TriangleLogSaving.Dy19 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
∀ ε : ℝ, 0 < ε →
∃ K : ℕ, 34 ≤ K ∧ ∀ k : ℕ, K ≤ k →
let X : ℕ := 2^k
let W := (X : ℝ)/4
let P := fun b : ℕ => (Finset.Icc 2 X).filter fun p =>
  Nat.Prime p ∧ X^b < p^100 ∧ p^100 ≤ 2^100 * X^b
let a := fun p : ℕ => (1 : ℝ) / ((p : ℝ)-1)
let h := fun b : ℕ => ∑ p ∈ P b, a p
let H := h 17 * h 20 * h 23
let J := fun d : ℕ => (Finset.Icc 1 X).filter fun t => 3*X ≤ 8*(d*t) ∧ 8*(d*t) ≤ 5*X
let w := fun n : ℕ => if Nat.Prime n then Real.log (n : ℝ) else 0
let total := fun g : ℕ → ℕ → ℕ → ℝ => ∑ p ∈ P 17, ∑ q ∈ P 20, ∑ r ∈ P 23, g p q r
let Y := fun d : ℕ => ∑ t ∈ J d, w (X-d*t)
let F := fun p q r : ℕ => ((p : ℝ)-1)*((q : ℝ)-1)*((r : ℝ)-1)*Y (p*q*r)/W
let G := fun p q r : ℕ =>
  F p q r - (∑ i ∈ P 17, a i * F i q r) / h 17
let B := fun p q r : ℕ =>
  G p q r - (∑ i ∈ P 20, a i * G p i r) / h 20
let T := fun p q r : ℕ =>
  B p q r - (∑ i ∈ P 23, a i * B p q i) / h 23
0 < H ∧ total (fun p q r => a p * a q * a r * (T p q r)^2) ≤ ε*H) := by
  intro ε he
  obtain ⟨K,hK,h⟩ := TriangleDensity.Thin.Moment19.moment ε he
  refine ⟨K,hK,fun k hk => ?_⟩
  have hx := h k hk
  dsimp only [TriangleDensity.Thin.Center19.energy, TriangleDensity.Thin.Center19.centered,
    TriangleDensity.Thin.Moment19.value, TriangleDensity.Thin.Upper19.obs,
    TriangleDensity.Thin.H, TriangleDensity.Thin.h, TriangleDensity.Thin.pool,
    TriangleDensity.primeLog] at hx
  convert hx using 1 <;> congr!
