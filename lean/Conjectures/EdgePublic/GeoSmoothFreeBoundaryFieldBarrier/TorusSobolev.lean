import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs

open MeasureTheory Filter Topology BigOperators

namespace GeoFreeBdy
namespace TorusH

/-- Sobolev weight `1 + k₁² + k₂²` on `ℤ × ℤ`. -/
def wt (k : ℤ × ℤ) : ℝ := 1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2

lemma wt_ge_one (k : ℤ × ℤ) : 1 ≤ wt k := by
  unfold wt; nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]

lemma wt_pos (k : ℤ × ℤ) : 0 < wt k := lt_of_lt_of_le one_pos (wt_ge_one k)

lemma wt_sub_le (k j : ℤ × ℤ) : wt k ≤ 2 * (wt j + wt (k - j)) := by
  unfold wt
  have h1 : (k.1 : ℝ) = (j.1 : ℝ) + ((k.1 - j.1 : ℤ) : ℝ) := by push_cast; ring
  have h2 : (k.2 : ℝ) = (j.2 : ℝ) + ((k.2 - j.2 : ℤ) : ℝ) := by push_cast; ring
  have hs1 : (k.1 : ℝ) ^ 2 ≤ 2 * ((j.1 : ℝ) ^ 2 + ((k.1 - j.1 : ℤ) : ℝ) ^ 2) := by
    rw [h1]; nlinarith [sq_nonneg ((j.1 : ℝ) - ((k.1 - j.1 : ℤ) : ℝ))]
  have hs2 : (k.2 : ℝ) ^ 2 ≤ 2 * ((j.2 : ℝ) ^ 2 + ((k.2 - j.2 : ℤ) : ℝ) ^ 2) := by
    rw [h2]; nlinarith [sq_nonneg ((j.2 : ℝ) - ((k.2 - j.2 : ℤ) : ℝ))]
  change 1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 ≤
    2 * ((1 + (j.1 : ℝ) ^ 2 + (j.2 : ℝ) ^ 2) + (1 + ((k.1 - j.1 : ℤ) : ℝ) ^ 2 + ((k.2 - j.2 : ℤ) : ℝ) ^ 2))
  linarith

lemma wt_pow_le_add (m : ℕ) (k j : ℤ × ℤ) :
    wt k ^ m ≤ (4 : ℝ) ^ m * (wt j ^ m + wt (k - j) ^ m) := by
  have h1 := wt_sub_le k j
  have h2 : wt k ≤ 4 * max (wt j) (wt (k - j)) := by
    linarith [le_max_left (wt j) (wt (k - j)), le_max_right (wt j) (wt (k - j))]
  have hp : wt k ^ m ≤ (4 * max (wt j) (wt (k - j))) ^ m :=
    pow_le_pow_left₀ (wt_pos k).le h2 m
  rw [mul_pow] at hp
  have hm : max (wt j) (wt (k - j)) ^ m ≤ wt j ^ m + wt (k - j) ^ m := by
    by_cases h : wt j ≤ wt (k - j)
    · rw [max_eq_right h]; linarith [pow_nonneg (wt_pos j).le m]
    · rw [max_eq_left (le_of_not_ge h)]; linarith [pow_nonneg (wt_pos (k - j)).le m]
  exact hp.trans (mul_le_mul_of_nonneg_left hm (by positivity))

lemma wt_sq_ge_prod (k : ℤ × ℤ) :
    (1 + (k.1 : ℝ) ^ 2) * (1 + (k.2 : ℝ) ^ 2) ≤ wt k ^ 2 := by
  unfold wt
  nlinarith [sq_nonneg ((k.1 : ℝ) ^ 2 - (k.2 : ℝ) ^ 2), sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]

lemma summable_inv_one_add_sq_int : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ + if n = 0 then (1 : ℝ) else 0) :=
      (Real.summable_nat_pow_inv.mpr (by norm_num)).add
        (summable_of_ne_finset_zero (s := {0}) fun n hn => by
          simp only [Finset.mem_singleton] at hn; simp [hn])
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) h2
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, add_zero]
      exact inv_anti₀ (by positivity) (by linarith : (n : ℝ) ^ 2 ≤ 1 + (n : ℝ) ^ 2)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa [sq] using hnat⟩

private lemma summable_prod_mul_nn {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) (hg_nn : ∀ b, 0 ≤ g b) (hf : Summable f) (hg : Summable g) :
    Summable (fun p : α × β => f p.1 * g p.2) :=
  (summable_prod_of_nonneg fun p => mul_nonneg (hf_nn p.1) (hg_nn p.2)).mpr
    ⟨fun a => hg.mul_left (f a), by
      have : (fun a => ∑' b, f a * g b) = fun a => f a * ∑' b, g b := funext fun a => tsum_mul_left
      rw [this]; exact hf.mul_right (∑' b, g b)⟩

lemma summable_inv_wt_sq : Summable (fun k : ℤ × ℤ => (wt k ^ 2)⁻¹) := by
  have hprod : Summable (fun k : ℤ × ℤ => (1 + (k.1 : ℝ) ^ 2)⁻¹ * (1 + (k.2 : ℝ) ^ 2)⁻¹) :=
    summable_prod_mul_nn (f := fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹)
      (g := fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹)
      (fun n => inv_nonneg.mpr (by linarith [sq_nonneg (n : ℝ)]))
      (fun n => inv_nonneg.mpr (by linarith [sq_nonneg (n : ℝ)]))
      summable_inv_one_add_sq_int summable_inv_one_add_sq_int
  refine Summable.of_nonneg_of_le (fun k => inv_nonneg.mpr (sq_nonneg (wt k))) (fun k => ?_) hprod
  rw [← mul_inv]
  exact inv_anti₀ (mul_pos (by linarith [sq_nonneg (k.1 : ℝ)]) (by linarith [sq_nonneg (k.2 : ℝ)]))
    (wt_sq_ge_prod k)

/-- `c : ℤ × ℤ → ℂ` belongs to the periodic Sobolev space `H^m(𝕋²)`. -/
def InHs (m : ℕ) (c : ℤ × ℤ → ℂ) : Prop :=
  Summable (fun k : ℤ × ℤ => wt k ^ m * ‖c k‖ ^ 2)

lemma inHs_mono {m n : ℕ} (hmn : m ≤ n) {c : ℤ × ℤ → ℂ} (hc : InHs n c) : InHs m c :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (wt_pos k).le m) (sq_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (wt_ge_one k) hmn) (sq_nonneg _)) hc

lemma inHs_add {m : ℕ} {a b : ℤ × ℤ → ℂ} (ha : InHs m a) (hb : InHs m b) :
    InHs m (fun k => a k + b k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (wt_pos k).le m) (sq_nonneg _))
    (fun k => by
      have h1 : ‖a k + b k‖ ^ 2 ≤ 2 * (‖a k‖ ^ 2 + ‖b k‖ ^ 2) := by
        have ht := norm_add_le (a k) (b k)
        nlinarith [norm_nonneg (a k + b k), norm_nonneg (a k), norm_nonneg (b k),
          sq_nonneg (‖a k‖ - ‖b k‖)]
      calc wt k ^ m * ‖a k + b k‖ ^ 2
          ≤ wt k ^ m * (2 * (‖a k‖ ^ 2 + ‖b k‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (wt_pos k).le m)
        _ = 2 * (wt k ^ m * ‖a k‖ ^ 2) + 2 * (wt k ^ m * ‖b k‖ ^ 2) := by ring)
    ((ha.mul_left 2).add (hb.mul_left 2))

lemma inHs_smul {m : ℕ} (r : ℂ) {a : ℤ × ℤ → ℂ} (ha : InHs m a) :
    InHs m (fun k => r * a k) :=
  ((ha.mul_left (‖r‖ ^ 2)).congr fun k => by rw [norm_mul, mul_pow]; ring)

lemma summable_norm_of_inHs {m : ℕ} (hm : 2 ≤ m) {c : ℤ × ℤ → ℂ} (hc : InHs m c) :
    Summable (fun k : ℤ × ℤ => ‖c k‖) := by
  have hc2 : InHs 2 c := inHs_mono hm hc
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_inv_wt_sq.add hc2).mul_left (1 / 2 : ℝ))
  have hpos : 0 < wt k := wt_pos k
  have h1 : 0 ≤ (wt k * ‖c k‖ - (wt k)⁻¹) ^ 2 := sq_nonneg _
  have h2 : (wt k)⁻¹ * (wt k * ‖c k‖) = ‖c k‖ := by field_simp [hpos.ne']
  have h3 : (wt k * ‖c k‖) ^ 2 = wt k ^ 2 * ‖c k‖ ^ 2 := mul_pow _ _ _
  have h4 : ((wt k)⁻¹) ^ 2 = (wt k ^ 2)⁻¹ := inv_pow _ _
  nlinarith [sq_nonneg (wt k * ‖c k‖ - (wt k)⁻¹)]

/-- Elliptic gain on `𝕋²`: solving `-(k₁² + k₂²) c_k = f_k` gains 2 Sobolev derivatives! -/
lemma inHs_of_lap {m : ℕ} {c f : ℤ × ℤ → ℂ} (hf : InHs m f)
    (hlap : ∀ k : ℤ × ℤ, k ≠ (0, 0) → -(((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 : ℝ) : ℂ) * c k = f k) :
    InHs (m + 2) c := by
  have hle : ∀ k : ℤ × ℤ, k ≠ (0, 0) →
      wt k ^ (m + 2) * ‖c k‖ ^ 2 ≤ 4 * (wt k ^ m * ‖f k‖ ^ 2) := fun k hk => by
    have hnorm_k : 1 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
      have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
        by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
      rcases hne with h1 | h2
      · have : (1 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
        nlinarith [sq_abs (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
      · have : (1 : ℝ) ≤ |(k.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h2
        nlinarith [sq_abs (k.2 : ℝ), sq_nonneg (k.1 : ℝ)]
    have hwt : wt k ≤ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by unfold wt; linarith
    have hf_norm : ‖f k‖ = ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * ‖c k‖ := by
      rw [← hlap k hk, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hsq : wt k ^ 2 * ‖c k‖ ^ 2 ≤ 4 * ‖f k‖ ^ 2 := by
      rw [hf_norm, mul_pow]
      have : wt k ^ 2 ≤ (2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (wt_pos k).le hwt 2
      nlinarith [sq_nonneg ‖c k‖]
    rw [pow_add]
    calc wt k ^ m * wt k ^ 2 * ‖c k‖ ^ 2
        = wt k ^ m * (wt k ^ 2 * ‖c k‖ ^ 2) := by ring
      _ ≤ wt k ^ m * (4 * ‖f k‖ ^ 2) := mul_le_mul_of_nonneg_left hsq (pow_nonneg (wt_pos k).le m)
      _ = 4 * (wt k ^ m * ‖f k‖ ^ 2) := by ring
  let g : ℤ × ℤ → ℝ := fun k => 4 * (wt k ^ m * ‖f k‖ ^ 2) + if k = (0, 0) then ‖c (0, 0)‖ ^ 2 else 0
  have hg : Summable g := (hf.mul_left 4).add (summable_of_ne_finset_zero (s := {(0, 0)}) fun k hk => by
    simp only [Finset.mem_singleton] at hk; simp [hk])
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (wt_pos k).le _) (sq_nonneg _)) (fun k => ?_) hg
  by_cases hk : k = (0, 0)
  · subst hk; simp [g, wt]
  · simp only [g, hk, ↓reduceIte, add_zero]; exact hle k hk

lemma inHs_mul_k1 {m : ℕ} {c : ℤ × ℤ → ℂ} (hc : InHs (m + 1) c) :
    InHs m (fun k => Complex.I * (k.1 : ℂ) * c k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (wt_pos k).le m) (sq_nonneg _)) (fun k => by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
    have hle : (k.1 : ℝ) ^ 2 ≤ wt k := by unfold wt; nlinarith [sq_nonneg (k.2 : ℝ)]
    rw [pow_succ]
    calc wt k ^ m * ((k.1 : ℝ) ^ 2 * ‖c k‖ ^ 2)
        ≤ wt k ^ m * (wt k * ‖c k‖ ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (pow_nonneg (wt_pos k).le m)
      _ = wt k ^ m * wt k * ‖c k‖ ^ 2 := by ring) hc

lemma inHs_mul_k2 {m : ℕ} {c : ℤ × ℤ → ℂ} (hc : InHs (m + 1) c) :
    InHs m (fun k => Complex.I * (k.2 : ℂ) * c k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (wt_pos k).le m) (sq_nonneg _)) (fun k => by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
    have hle : (k.2 : ℝ) ^ 2 ≤ wt k := by unfold wt; nlinarith [sq_nonneg (k.1 : ℝ)]
    rw [pow_succ]
    calc wt k ^ m * ((k.2 : ℝ) ^ 2 * ‖c k‖ ^ 2)
        ≤ wt k ^ m * (wt k * ‖c k‖ ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (pow_nonneg (wt_pos k).le m)
      _ = wt k ^ m * wt k * ‖c k‖ ^ 2 := by ring) hc

/-- Young's inequality `ℓ¹ * ℓ² → ℓ²` on `ℤ × ℤ` (elementary Cauchy-Schwarz + Tonelli). -/
lemma summable_conv_l1_l2 {u v : ℤ × ℤ → ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (hv_nn : ∀ k, 0 ≤ v k)
    (hu : Summable u) (hv : Summable (fun k => v k ^ 2)) :
    Summable (fun k : ℤ × ℤ => (∑' j : ℤ × ℤ, u j * v (k - j)) ^ 2) := by
  have hle_pt : ∀ k : ℤ × ℤ,
      (∑' j : ℤ × ℤ, u j * v (k - j)) ^ 2 ≤ (∑' j, u j) * ∑' j, u j * v (k - j) ^ 2 := by
    intro k
    have hcs_fin : ∀ s : Finset (ℤ × ℤ),
        (∑ j ∈ s, u j * v (k - j)) ^ 2 ≤ (∑ j ∈ s, u j) * ∑ j ∈ s, u j * v (k - j) ^ 2 := fun s => by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => Real.sqrt (u j)) (fun j => Real.sqrt (u j) * v (k - j))
      simpa only [← mul_assoc, Real.mul_self_sqrt (hu_nn _), mul_pow, Real.sq_sqrt (hu_nn _)] using h1
    have hs_uv : Summable (fun j => u j * v (k - j) ^ 2) := by
      have hv_bd : ∀ j, v (k - j) ^ 2 ≤ ∑' x, v x ^ 2 := fun j => hv.le_tsum (k - j) (fun _ _ => sq_nonneg _)
      exact Summable.of_nonneg_of_le (fun j => mul_nonneg (hu_nn j) (sq_nonneg _))
        (fun j => mul_le_mul_of_nonneg_left (hv_bd j) (hu_nn j)) (hu.mul_right _)
    have hs_l : Summable (fun j => u j * v (k - j)) :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg (hu_nn j) (hv_nn _))
        (fun j => by nlinarith [sq_nonneg (v (k - j) - 1), hu_nn j])
        ((hu.add hs_uv).mul_left (1 / 2 : ℝ))
    have ht_l : Tendsto (fun s : Finset (ℤ × ℤ) => (∑ j ∈ s, u j * v (k - j)) ^ 2) atTop
        (𝓝 ((∑' j, u j * v (k - j)) ^ 2)) := Filter.Tendsto.pow hs_l.hasSum 2
    have ht_r : Tendsto (fun s : Finset (ℤ × ℤ) => (∑ j ∈ s, u j) * ∑ j ∈ s, u j * v (k - j) ^ 2) atTop
        (𝓝 ((∑' j, u j) * ∑' j, u j * v (k - j) ^ 2)) := Filter.Tendsto.mul hu.hasSum hs_uv.hasSum
    exact le_of_tendsto_of_tendsto ht_l ht_r (Filter.Eventually.of_forall hcs_fin)
  have hsum_double : Summable (fun k : ℤ × ℤ => ∑' j : ℤ × ℤ, u j * v (k - j) ^ 2) := by
    refine summable_of_sum_le (c := (∑' j, u j) * ∑' x, v x ^ 2)
      (fun k => tsum_nonneg fun j => mul_nonneg (hu_nn j) (sq_nonneg _)) fun s => ?_
    have hs_j : ∀ k ∈ s, Summable (fun j => u j * v (k - j) ^ 2) := fun k _ =>
      Summable.of_nonneg_of_le (fun j => mul_nonneg (hu_nn j) (sq_nonneg _))
        (fun j => mul_le_mul_of_nonneg_left (hv.le_tsum (k - j) (fun _ _ => sq_nonneg _)) (hu_nn j))
        (hu.mul_right _)
    rw [← Summable.tsum_finsetSum hs_j]
    have hpt : ∀ j : ℤ × ℤ, ∑ k ∈ s, u j * v (k - j) ^ 2 ≤ u j * ∑' x, v x ^ 2 := fun j => by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hu_nn j)
      have hinj : Set.InjOn (fun k : ℤ × ℤ => k - j) s := fun a _ b _ h => sub_left_inj.mp h
      calc ∑ k ∈ s, v (k - j) ^ 2
          = ∑ x ∈ s.image (fun k => k - j), v x ^ 2 :=
            (Finset.sum_image (f := fun x => v x ^ 2) hinj).symm
        _ ≤ ∑' x, v x ^ 2 := hv.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    calc ∑' j, ∑ k ∈ s, u j * v (k - j) ^ 2
        ≤ ∑' j, u j * ∑' x, v x ^ 2 :=
          (summable_sum hs_j).tsum_le_tsum hpt (hu.mul_right _)
      _ = (∑' j, u j) * ∑' x, v x ^ 2 := tsum_mul_right
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle_pt (hsum_double.mul_left _)

/-- `H^m(𝕋²)` is an algebra under discrete convolution for every `m ≥ 2`! -/
lemma inHs_conv_algebra {m : ℕ} (hm : 2 ≤ m) {a b : ℤ × ℤ → ℂ}
    (ha : InHs m a) (hb : InHs m b) :
    InHs m (fun k => ∑' j : ℤ × ℤ, a j * b (k - j)) := by
  have ha1 : Summable (fun j => ‖a j‖) := summable_norm_of_inHs hm ha
  have hb1 : Summable (fun j => ‖b j‖) := summable_norm_of_inHs hm hb
  have ha_w : Summable (fun j => (Real.sqrt (wt j ^ m) * ‖a j‖) ^ 2) :=
    ha.congr fun j => by rw [mul_pow, Real.sq_sqrt (pow_nonneg (wt_pos j).le m)]
  have hb_w : Summable (fun j => (Real.sqrt (wt j ^ m) * ‖b j‖) ^ 2) :=
    hb.congr fun j => by rw [mul_pow, Real.sq_sqrt (pow_nonneg (wt_pos j).le m)]
  have h1 := summable_conv_l1_l2 (fun j => norm_nonneg (b j))
    (fun j => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (a j))) hb1 ha_w
  have h2 := summable_conv_l1_l2 (fun j => norm_nonneg (a j))
    (fun j => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (b j))) ha1 hb_w
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (wt_pos k).le m) (sq_nonneg _)) (fun k => ?_)
    ((h1.add h2).mul_left (2 * (4 : ℝ) ^ m))
  have hsq_wt : ∀ j : ℤ × ℤ, Real.sqrt (wt k ^ m) ≤
      (2 : ℝ) ^ m * (Real.sqrt (wt j ^ m) + Real.sqrt (wt (k - j) ^ m)) := fun j => by
    have hpow := wt_pow_le_add m k j
    have hrhs : (Real.sqrt (wt j ^ m) + Real.sqrt (wt (k - j) ^ m)) ^ 2 ≥ wt j ^ m + wt (k - j) ^ m := by
      rw [add_sq, Real.sq_sqrt (pow_nonneg (wt_pos j).le m), Real.sq_sqrt (pow_nonneg (wt_pos (k - j)).le m)]
      nlinarith [Real.sqrt_nonneg (wt j ^ m), Real.sqrt_nonneg (wt (k - j) ^ m)]
    have hsq_l : wt k ^ m ≤ ((2 : ℝ) ^ m * (Real.sqrt (wt j ^ m) + Real.sqrt (wt (k - j) ^ m))) ^ 2 := by
      rw [mul_pow, show ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact hpow.trans (mul_le_mul_of_nonneg_left hrhs (by positivity))
    exact (Real.sqrt_le_sqrt hsq_l).trans_eq (Real.sqrt_sq (by positivity))
  have hbd_n : ∀ j, ‖b (k - j)‖ ≤ ∑' x, ‖b x‖ := fun j => hb1.le_tsum (k - j) (fun _ _ => norm_nonneg _)
  have hs_ab : Summable (fun j => ‖a j‖ * ‖b (k - j)‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun j => mul_le_mul_of_nonneg_left (hbd_n j) (norm_nonneg _)) (ha1.mul_right _)
  have hs_t1 : Summable (fun j => ‖b j‖ * (Real.sqrt (wt (k - j) ^ m) * ‖a (k - j)‖)) := by
    have hbw : ∀ j, Real.sqrt (wt (k - j) ^ m) * ‖a (k - j)‖ ≤ ∑' x, (Real.sqrt (wt x ^ m) * ‖a x‖) ^ 2 + 1 := fun j => by
      have := ha_w.le_tsum (k - j) (fun _ _ => sq_nonneg _)
      nlinarith [sq_nonneg (Real.sqrt (wt (k - j) ^ m) * ‖a (k - j)‖ - 1)]
    exact Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun j => mul_le_mul_of_nonneg_left (hbw j) (norm_nonneg _)) (hb1.mul_right _)
  have hs_t2 : Summable (fun j => ‖a j‖ * (Real.sqrt (wt (k - j) ^ m) * ‖b (k - j)‖)) := by
    have hbw : ∀ j, Real.sqrt (wt (k - j) ^ m) * ‖b (k - j)‖ ≤ ∑' x, (Real.sqrt (wt x ^ m) * ‖b x‖) ^ 2 + 1 := fun j => by
      have := hb_w.le_tsum (k - j) (fun _ _ => sq_nonneg _)
      nlinarith [sq_nonneg (Real.sqrt (wt (k - j) ^ m) * ‖b (k - j)‖ - 1)]
    exact Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun j => mul_le_mul_of_nonneg_left (hbw j) (norm_nonneg _)) (ha1.mul_right _)
  have hnorm_sum : ‖∑' j, a j * b (k - j)‖ ≤ ∑' j, ‖a j‖ * ‖b (k - j)‖ :=
    (norm_tsum_le_tsum_norm (hs_ab.congr fun j => (norm_mul _ _).symm)).trans_eq
      (tsum_congr fun j => norm_mul _ _)
  have hmul_le : Real.sqrt (wt k ^ m) * ‖∑' j, a j * b (k - j)‖ ≤
      (2 : ℝ) ^ m * ((∑' j, ‖b j‖ * (Real.sqrt (wt (k - j) ^ m) * ‖a (k - j)‖)) +
        (∑' j, ‖a j‖ * (Real.sqrt (wt (k - j) ^ m) * ‖b (k - j)‖))) := by
    have h1_eq : ∑' j, ‖b j‖ * (Real.sqrt (wt (k - j) ^ m) * ‖a (k - j)‖) =
        ∑' j, (Real.sqrt (wt j ^ m) * ‖a j‖) * ‖b (k - j)‖ := by
      have heq := (Equiv.subLeft k).tsum_eq (fun j => ‖b j‖ * (Real.sqrt (wt (k - j) ^ m) * ‖a (k - j)‖))
      rw [← heq]; refine tsum_congr fun j => ?_
      simp only [Equiv.subLeft_apply, sub_sub_cancel]; ring
    have hs_t1' : Summable (fun j => (Real.sqrt (wt j ^ m) * ‖a j‖) * ‖b (k - j)‖) :=
      (hs_t1.comp_injective (Equiv.subLeft k).injective).congr fun j => by
        simp only [Function.comp_apply, Equiv.subLeft_apply, sub_sub_cancel]; ring
    rw [h1_eq, ← hs_t1'.tsum_add hs_t2, ← tsum_mul_left]
    calc Real.sqrt (wt k ^ m) * ‖∑' j, a j * b (k - j)‖
        ≤ Real.sqrt (wt k ^ m) * ∑' j, ‖a j‖ * ‖b (k - j)‖ :=
          mul_le_mul_of_nonneg_left hnorm_sum (Real.sqrt_nonneg _)
      _ = ∑' j, Real.sqrt (wt k ^ m) * (‖a j‖ * ‖b (k - j)‖) := (tsum_mul_left).symm
      _ ≤ ∑' j, (2 : ℝ) ^ m * ((Real.sqrt (wt j ^ m) * ‖a j‖) * ‖b (k - j)‖ +
            ‖a j‖ * (Real.sqrt (wt (k - j) ^ m) * ‖b (k - j)‖)) :=
          (hs_ab.mul_left _).tsum_le_tsum (fun j => by
            have := mul_le_mul_of_nonneg_right (hsq_wt j) (mul_nonneg (norm_nonneg (a j)) (norm_nonneg (b (k - j))))
            linarith) ((hs_t1'.add hs_t2).mul_left _)
  have hsq := pow_le_pow_left₀ (by positivity) hmul_le 2
  rw [mul_pow, Real.sq_sqrt (pow_nonneg (wt_pos k).le m), mul_pow] at hsq
  have h2m : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hle_ab : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y => by nlinarith [sq_nonneg (x - y)]
  exact hsq.trans (by
    rw [h2m]
    calc (4 : ℝ) ^ m * _ ≤ (4 : ℝ) ^ m * (2 * _) :=
          mul_le_mul_of_nonneg_left (hle_ab _ _) (by positivity)
      _ = 2 * (4 : ℝ) ^ m * _ := by ring)

end TorusH
end GeoFreeBdy
