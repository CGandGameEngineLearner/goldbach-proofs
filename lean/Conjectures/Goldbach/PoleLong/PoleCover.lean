import Conjectures.Goldbach.PoleLong.PoleWaves

/-! Restrict the TH-8002 cover to one residue class modulo 60.
The same sample works for all subsequent kernel tests. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter HeckeSparseMoments HeckeFamilies Jacobi
open scoped Classical

def near (n : ℕ) (F : Finset ℕ) : ℝ :=
  ∑ p ∈ F, ((F.filter fun q => |value q - value p| < 8 / cutoff n).card:ℝ)

theorem count_cover (n : ℕ) (F : Finset ℕ) (Y : Finset ℝ) :
    ((F \ outside n F Y).card:ℝ)^2 ≤ Y.card * near n F := by
  let A := F \ outside n F Y
  have ha : A ⊆ F := sdiff_subset
  have hit (p : ℕ) (hp : p ∈ A) : ∃ y ∈ Y, |value p - y| < 4 / cutoff n := by
    obtain ⟨hpF,ho⟩ := mem_sdiff.mp hp
    by_contra! away
    exact ho (mem_filter.mpr ⟨hpF,away⟩)
  choose! f hfy hclose using hit
  let m (y : ℝ) := ((A.filter fun p => f p = y).card:ℝ)
  have sum_m : ∑ y ∈ Y, m y = (A.card:ℝ) := by
    simpa [m] using sum_fiberwise_of_maps_to hfy (fun _ => (1:ℝ))
  have sum_sq : ∑ y ∈ Y, m y ^ 2 = ∑ p ∈ A, m (f p) := by
    rw [← sum_fiberwise_of_maps_to hfy (fun p => m (f p))]
    apply sum_congr rfl
    intro y _
    calc
      m y ^ 2 = ∑ _p ∈ A.filter (fun p => f p = y), m y := by simp [m, pow_two]
      _ = _ := sum_congr rfl fun p hp => congrArg m (mem_filter.mp hp).2.symm
  have he : ∑ p ∈ A, m (f p) ≤ near n F := by
    unfold near
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => Nat.cast_nonneg _))
    refine sum_le_sum fun p hp => Nat.cast_le.mpr (card_le_card ?_)
    intro q hq
    obtain ⟨hqA,heq⟩ := mem_filter.mp hq
    have hq' := abs_lt.mp (hclose q hqA)
    rw [heq] at hq'
    have hp' := abs_lt.mp (hclose p hp)
    refine mem_filter.mpr ⟨ha hqA, ?_⟩
    rw [show 8 / cutoff n = 4 / cutoff n + 4 / cutoff n by ring]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have h := sq_sum_le_card_mul_sum_sq (s := Y) (f := m)
  rw [sum_m,sum_sq] at h
  exact h.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))

theorem few : ∀ᶠ n : ℕ in atTop,
    1024 * (((deg n:ℝ)+1) * (n:ℝ)^(1/2:ℝ)) * Real.log n ≤ n := by
  have small := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/3072)
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually small] with n hlog h
  change 1 ≤ Real.log n at hlog
  have hd : (deg n:ℝ)+1 ≤ 3*Real.log n := by
    unfold deg
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ (Real.log n)^(1/8:ℝ)),
      Real.rpow_le_self_of_one_le hlog (by norm_num : (1/8:ℝ) ≤ 1)]
  change ‖Real.log n ^ (2:ℝ)‖ ≤ 1/3072 * ‖(n:ℝ)^(1/2:ℝ)‖ at h
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  rw [← Real.sqrt_eq_rpow]
  calc
    _ ≤ 1024 * (3 * Real.log n * Real.sqrt n) * Real.log n := by
      have := Real.log_natCast_nonneg n
      gcongr
    _ = 3072 * ((Real.log n)^2 * Real.sqrt n) := by ring
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (n:ℝ)),
        Real.sq_sqrt (Nat.cast_nonneg n)]

theorem many : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
    64*deg n ≤ (samples n a).card := by
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/128)
  filter_upwards [sample_lower,tendsto_natCast_atTop_atTop.eventually small,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n hs ht hl
  change 1 ≤ Real.log n at hl
  change ‖Real.log n‖ ≤ 1/128 * ‖(n:ℝ)^(1/2:ℝ)‖ at ht
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at ht
  intro a ha
  apply Nat.cast_le (α:=ℝ) |>.mp
  unfold deg
  push_cast
  linarith [(hs a ha).1, Nat.floor_le (by positivity : 0 ≤ (Real.log n)^(1/8:ℝ)),
    Real.rpow_le_self_of_one_le hl (by norm_num : (1/8:ℝ) ≤ 1)]

theorem obstruction : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    ∃ a : Fin 30, a.val.Coprime 30 ∧
      let S := samples n a
      0 < S.card ∧ 64*deg n ≤ S.card ∧ (S.card:ℝ)^2 ≤ 4 * deg n * near n S := by
  filter_upwards [failure_cover,sample_lower,few,many,sample_degree,eventually_ge_atTop 4032]
    with n hf hl hs hm hd hn
  intro he hfail
  obtain ⟨a,ha,Y,hy,ho⟩ := hf he hfail
  obtain ⟨p,hp⟩ := ha
  obtain ⟨hpa,he⟩ := mem_filter.mp hp
  obtain ⟨hi,hpr⟩ := mem_filter.mp hpa
  have ht := (mem_Icc.mp hi).1
  have hc : a.val.Coprime 30 := by
    have hcp := (hpr.coprime_iff_not_dvd.mpr (show ¬ p ∣ 30 from
      fun h => by have := Nat.le_of_dvd (by decide : 0 < 30) h; omega)).symm
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, he] at hcp
    exact hcp
  let S := samples n a
  refine ⟨a,hc,Nat.zero_le _ |>.trans_lt (hd a hc),hm a hc,?_⟩
  have sub : outside n S Y ⊆ outside n (cls (central n) a) Y := by
    intro q hq
    obtain ⟨hq,ht⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(in_left hc hq).1,ht⟩
  have hb : ((outside n S Y).card:ℝ) < ((deg n:ℝ)+1) * (n:ℝ)^(1/2:ℝ) :=
    lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card sub)) ho
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hhalf : 2*((outside n S Y).card:ℝ) ≤ S.card := by
    apply le_of_mul_le_mul_right _ hlog
    have h₁ : (n:ℝ) ≤ 512 * S.card * Real.log n := (hl a hc).2
    linarith only [h₁,hs,mul_le_mul_of_nonneg_right hb.le hlog.le]
  have hc' : ((S \ outside n S Y).card:ℝ) + (outside n S Y).card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show outside n S Y ⊆ S from filter_subset _ _)
  have ht : (S.card:ℝ) ≤ 2*((S \ outside n S Y).card:ℝ) := by linarith only [hc',hhalf]
  have hp : 0 ≤ near n S := sum_nonneg fun _ _ => Nat.cast_nonneg _
  calc
    (S.card:ℝ)^2 ≤ (2*((S \ outside n S Y).card:ℝ))^2 := by gcongr
    _ ≤ 4 * deg n * near n S := by
      linarith only [(count_cover n S Y).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy) hp)]

theorem near_test {n : ℕ} {S : Finset ℕ} {c : ℝ} (K : ℕ → ℕ → ℝ)
    (h₀ : ∀ p q, 0 ≤ K p q)
    (h : ∀ p ∈ S, ∀ q ∈ S, |value q - value p| < 8 / cutoff n → c ≤ K p q) :
    c * near n S ≤ ∑ p ∈ S, ∑ q ∈ S, K p q := by
  rw [near,mul_sum]
  refine sum_le_sum fun p hp => ?_
  let A := S.filter fun q => |value q - value p| < 8 / cutoff n
  calc
    _ = ∑ _q ∈ A, c := by simp [A,mul_comm]
    _ ≤ ∑ q ∈ A, K p q := sum_le_sum fun q hq =>
      h _ hp _ (mem_filter.mp hq).1 (mem_filter.mp hq).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => h₀ _ _)

end HeckeShadow.Pole
