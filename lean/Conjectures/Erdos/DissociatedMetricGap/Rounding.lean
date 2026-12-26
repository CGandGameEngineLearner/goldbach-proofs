import Mathlib
import Conjectures.Erdos.DissociatedMetricGap.Wave
import Conjectures.Erdos.DissociatedMetricGap.Sampler

open Finset
open scoped Classical
noncomputable section
namespace Gap963

/-- Input spacing and distance from the origin, measured at scale K. -/
def Clear (K : ℕ) (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, 32 * K ≤ x) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → x + 32 * K ≤ y

theorem Clear.mono {K : ℕ} {S T : Finset ℕ} (hs : Clear K S) (ht : T ⊆ S) :
    Clear K T :=
  ⟨fun x hx => hs.1 x (ht hx), fun x hx y hy => hs.2 x (ht hx) y (ht hy)⟩

private def charge (S : Finset ℕ) (s : ℕ) (t : ℝ) : ℝ :=
  16 * (4 * (s : ℝ)^2) * (∑ i ∈ range (4 * s^2), energy S t (i+1)) / (S.card : ℝ)^2

private theorem total_charge {K R s : ℕ} {S : Finset ℕ} (hS : Clear K S)
    (hk : 0 < K) (hr : 0 < R) (hs : 0 < s) (hc : 8192*s^5 ≤ S.card)
    (hb : ∀ x ∈ S, 4 * s^2 * x + K < 8*K*R) :
    (∑ j ∈ range R, charge S s (grid K R j)) ≤ (R : ℝ) * (1 / s) := by
  have hpos : 0 < S.card := lt_of_lt_of_le (by positivity) hc
  have hE : (∑ j ∈ range R, ∑ i ∈ range (4*s^2), energy S (grid K R j) (i+1)) ≤
      (4*(s : ℝ)^2) * (32*(R : ℝ)*S.card) := by
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => 32*(R : ℝ)*S.card) ?_).trans_eq ?_
    · intro i hi
      apply band_energy S K R (i+1) hk hr (by omega)
      · intro x hx y hy hxy
        have ht := hS.2 x hx y hy hxy
        omega
      · intro x hx
        have hle : i+1 ≤ 4*s^2 := mem_range.mp hi
        exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right x hle) K) (hb x hx)
    · simp
  unfold charge
  rw [← sum_div, ← mul_sum]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hE (show 0 ≤ 16 * (4 * (s : ℝ)^2) by positivity))
    (sq_nonneg (S.card : ℝ))).trans ?_
  have h : 8192*(s : ℝ)^5 ≤ S.card := by exact_mod_cast hc
  field_simp
  linarith

variable {I : Type} [Fintype I]

private theorem use_grid (T : I → Finset ℕ) (s : I → ℕ) {K : ℕ}
    (hk : 0 < K) (hT : ∀ i, Clear K (T i)) (hs : ∀ i, 0 < s i)
    (hc : ∀ i, 8192 * (s i)^5 ≤ (T i).card)
    (R : ℕ) (hr : 0 < R)
    (hb : ∀ i, ∀ x ∈ T i, 4 * (s i)^2 * x + K < 8*K*R)
    (hz : (∑ i, 1 / (s i : ℝ)) < 1) :
    ∃ t : ℝ, 1 ≤ 8*K*t ∧ 4*K*t ≤ 1 ∧
      ∀ i, (T i).card ≤ 16 * (s i)^2 * ((T i).filter (close (s i) t)).card := by
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr hr
  have htot : (∑ j ∈ range R, ∑ i, charge (T i) (s i) (grid K R j)) <
      ∑ _j ∈ range R, (1:ℝ) := by
    rw [sum_comm]
    apply lt_of_le_of_lt (sum_le_sum (fun i _ =>
      total_charge (hT i) hk hr (hs i) (hc i) (hb i)))
    rw [← mul_sum]
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_lt_mul_of_pos_left hz hR
  obtain ⟨j,hj,h⟩ := exists_lt_of_sum_lt htot
  refine ⟨grid K R j, ?_, ?_, ?_⟩
  · unfold grid
    field_simp
    linarith [(show (0:ℝ) ≤ j by positivity)]
  · have hlt : (j : ℝ) < R := by exact_mod_cast mem_range.mp hj
    unfold grid
    field_simp
    linarith
  · intro i
    have hi : charge (T i) (s i) (grid K R j) < 1 := by
      refine lt_of_le_of_lt (single_le_sum (f := fun l => charge (T l) (s l) (grid K R j)) ?_ (mem_univ i)) h
      intro l _
      unfold charge energy
      positivity
    have hpos : 0 < (T i).card := lt_of_lt_of_le
      (by have := hs i; positivity) (hc i)
    have hcard : 0 < ((T i).card : ℝ)^2 := by positivity
    have hit := (div_lt_iff₀ hcard).mp hi
    rw [one_mul] at hit
    exact plentiful (T i) (s i) (grid K R j) (hs i) hit.le

private theorem choose_angle (T : I → Finset ℕ) (s : I → ℕ) {K : ℕ}
    (hk : 0 < K) (hT : ∀ i, Clear K (T i)) (hs : ∀ i, 0 < s i)
    (hc : ∀ i, 8192 * (s i)^5 ≤ (T i).card)
    (hz : (∑ i, 1 / (s i : ℝ)) < 1) :
    ∃ t : ℝ, 1 ≤ 8*K*t ∧ 4*K*t ≤ 1 ∧
      ∀ i, (T i).card ≤ 16 * (s i)^2 * ((T i).filter (close (s i) t)).card := by
  let f := fun i (x : ℕ) => 4*(s i)^2*x + K
  let R := (∑ i, ∑ x ∈ T i, f i x) + 1
  have hr : 0 < R := Nat.succ_pos _
  have hb (i : I) (x : ℕ) (hx : x ∈ T i) : f i x < 8*K*R := by
    have ha := single_le_sum (f := f i) (fun y _ => Nat.zero_le _) hx
    have hu := single_le_sum (f := fun j => ∑ y ∈ T j, f j y)
      (fun j _ => Nat.zero_le _) (mem_univ i)
    exact (Nat.lt_succ_of_le (ha.trans hu)).trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  exact use_grid T s hk hT hs hc R hr hb hz

private def mapped (t : ℝ) (x : ℕ) : ℕ := (round (t*x)).toNat

private theorem rise {K : ℕ} {t : ℝ} (hk : 0 < K) (ht : 1 ≤ 8*K*t)
    {x y : ℕ} (hy : x + 32*K ≤ y) :
    round (t*x) < round (t*y) := by
  have hpos : 0 < t := pos_of_mul_pos_right (by linarith : 0 < 8*(K:ℝ)*t) (by positivity)
  have hxy : (x : ℝ) + 32 * K ≤ y := by exact_mod_cast hy
  have hi := mul_le_mul_of_nonneg_left hxy hpos.le
  have hb := (abs_le.mp (abs_sub_round (t*x))).1
  have hq := (abs_le.mp (abs_sub_round (t*y))).2
  have ho : (round (t*x) : ℝ) < (round (t*y) : ℝ) := by
    linarith only [hi,hb,hq,ht]
  exact_mod_cast ho

private theorem mapped_pos {K : ℕ} {t : ℝ} (hk : 0 < K) (ht : 1 ≤ 8*K*t)
    {x : ℕ} (hx : 32*K ≤ x) : 0 < round (t*x) := by
  simpa using (rise hk ht (x := 0) (y := x) (by simpa))

private theorem mapped_inj {K : ℕ} {t : ℝ} (hk : 0 < K) (ht : 1 ≤ 8*K*t)
    {S : Finset ℕ} (hS : Clear K S) :
    Set.InjOn (mapped t) S := by
  intro x hx y hy hxy
  have px := mapped_pos hk ht (hS.1 x hx)
  have py := mapped_pos hk ht (hS.1 y hy)
  unfold mapped at hxy
  rcases lt_trichotomy x y with H|H|H
  · have hh := rise hk ht (hS.2 _ hx _ hy H)
    omega
  · exact H
  · have hh := rise hk ht (hS.2 _ hy _ hx H)
    omega

private theorem transmit {K : ℕ} {t : ℝ} (hk : 0 < K) (ht : 1 ≤ 8*K*t)
    (htu : 4*K*t ≤ 1) (s x : I → ℕ) (hsum : (∑ i, 1/(s i : ℝ)) < 1)
    (hx : ∀ i, 32*K ≤ x i) (hf : ∀ i, close (s i) t (x i)) (e : I → ℤ)
    (he : ∀ i, |e i| ≤ 1) (hr : |∑ i, e i * (x i : ℤ)| ≤ (K : ℤ)) :
    (∑ i, e i * (mapped t (x i) : ℤ)) = 0 := by
  have hp : 0 < t := pos_of_mul_pos_right (by linarith : 0 < 8*(K:ℝ)*t) (by positivity)
  have herr (i : I) :
      |(e i : ℝ) * (t*(x i : ℝ) - mapped t (x i))| ≤ 1/(2*(s i:ℝ)) := by
    rw [abs_mul]
    have he' : |(e i:ℝ)| ≤ 1 := by exact_mod_cast he i
    refine (mul_le_mul_of_nonneg_right he' (abs_nonneg _)).trans ?_
    rw [one_mul]
    have hmi : (mapped t (x i) : ℝ) = (round (t * x i) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (mapped_pos hk ht (hx i)).le
    obtain ⟨z,hz⟩ := hf i
    rw [hmi]
    exact (round_le _ z).trans hz
  have hsmall : |∑ i, (e i : ℝ) * (t*(x i:ℝ) - mapped t (x i))| < 1/2 := by
    refine (abs_sum_le_sum_abs _ _).trans_lt ((sum_le_sum (fun i _ => herr i)).trans_lt ?_)
    have h := div_lt_div_of_pos_right hsum (by norm_num : (0:ℝ) < 2)
    rw [sum_div] at h
    convert h using 2
    ring
  have hh : |∑ i, (e i:ℝ)*(x i:ℝ)| ≤ K := by exact_mod_cast hr
  have htt := mul_le_mul_of_nonneg_left hh hp.le
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp] at htt
  simp only [mul_sub, mul_left_comm (e _ : ℝ) t, sum_sub_distrib, ← mul_sum] at hsmall
  have hh' : |∑ i, (e i:ℝ)*(mapped t (x i):ℝ)| < 1 := by
    rw [abs_lt] at hsmall ⊢
    rw [abs_le] at htt
    constructor <;> linarith only [hsmall.1,hsmall.2,htt.1,htt.2,htu]
  have h' : |∑ i, e i * (mapped t (x i) : ℤ)| < 1 := by exact_mod_cast hh'
  have := abs_lt.mp h'
  omega

/-- Sampling for metric relations. The lists need not be disjoint. -/
theorem sample_close {K : ℕ} (hk : 0 < K)
    (T : I → Finset ℕ) (s L : I → ℕ) (c : I → ℤ)
    (hT : ∀ i, Clear K (T i)) (hs : ∀ i, 0 < s i) (hL : ∀ i, 0 < L i)
    (hc : ∀ i, 16384 * L i * (s i)^8 ≤ (T i).card)
    (hz : (∑ i, 1 / (s i : ℝ)) < 1) :
    ∃ (x : I → ℕ) (a : I → ℤ), (∀ i, x i ∈ T i) ∧
      ∀ e : I → ℤ, (∀ i, |e i| ≤ 1) → |∑ i, e i * (x i : ℤ)| ≤ (K : ℤ) →
        (∑ i, e i * (c i + (L i : ℤ) * a i)) = 0 := by
  have hcost (i : I) : 8192 * (s i)^5 ≤ (T i).card := by
    apply le_trans _ (hc i)
    exact Nat.mul_le_mul (by have := hL i; omega)
      (Nat.pow_le_pow_right (hs i) (by decide))
  obtain ⟨t,ht,hu,hsize⟩ := choose_angle T s hk hT hs hcost hz
  let U := fun i => (T i).filter (close (s i) t)
  let V := fun i => (U i).image (mapped t)
  have hV (i) : 1024 * L i * (s i)^6 ≤ (V i).card := by
    unfold V
    rw [card_image_of_injOn (mapped_inj hk ht ((hT i).mono (filter_subset _ _)))]
    apply le_of_mul_le_mul_left _ (show 0 < 16 * (s i)^2 by have := hs i; positivity)
    exact le_trans (le_of_eq (show _ = 16384 * L i * (s i)^8 by ring))
      ((hc i).trans (hsize i))
  have hp (i) (y) (hy : y ∈ V i) : 0 < y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have ha := mapped_pos hk ht ((hT i).1 x (mem_filter.mp hx).1)
    unfold mapped
    omega
  let d := fun i => (c i % (L i : ℤ)).toNat
  have hd (i) : (d i : ℤ) = c i % L i :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := hL i; omega))
  have hlt (i) : d i < L i := by
    have := hd i
    have := Int.emod_lt_of_pos (c i) (show (0:ℤ) < L i by exact_mod_cast hL i)
    omega
  obtain ⟨y,b,hy,hb,hp'⟩ := Oz.sample_lists V s L d hp hs hlt hV hz
  choose x hx hxy using fun i => mem_image.mp (hy i)
  choose a ha using hb
  refine ⟨x,fun i => (a i : ℤ) - c i / (L i : ℤ),
    fun i => (mem_filter.mp (hx i)).1, ?_⟩
  intro e he hrel
  have hsub := transmit hk ht hu s x hz
    (fun i => (hT i).1 _ (mem_filter.mp (hx i)).1)
    (fun i => (mem_filter.mp (hx i)).2) e he hrel
  have hmapped : (∑ i, e i * (y i : ℤ)) = 0 := by simpa only [hxy] using hsub
  refine Eq.trans ?_ (hp' e he hmapped)
  apply sum_congr rfl
  intro i _
  rw [ha, Nat.cast_add, Nat.cast_mul, hd, Int.emod_def]
  ring

end Gap963
