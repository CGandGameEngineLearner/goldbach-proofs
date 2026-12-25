import Conjectures.Goldbach.DswBreachCut.CompleteCount

noncomputable section

open Polynomial Finset Filter UniqueFactorizationMonoid
open BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate

namespace DswBreach.CellDisp

open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final OddTwin.AsymmetricRough
open Conjectures.Goldbach.DswProp26Bridge
open DswBreach.Zone (Region)
open DswBreach.Affine (cutoff)
open DswBreach.Types

theorem cancel_common_congr {F : Type} [Field F]
    {G₁ Q M h₁ : F[X]} (hQ_cop : IsCoprime Q (G₁ * h₁)) :
    Q ∣ G₁ * M - G₁ * h₁ ↔ Q ∣ M - h₁ := by
  rw [← mul_sub]
  constructor
  · exact fun hd => hQ_cop.of_mul_right_left.dvd_of_dvd_mul_left hd
  · exact fun hd => dvd_mul_of_dvd_right hd G₁

theorem div_h_mem_dswV {F : Type} [Field F] [Fintype F]
    {n : ℕ} {a : F} {G₁ h₁ : F[X]}
    (hG₁ : G₁.Monic) (hdeg : G₁.natDegree ≤ n)
    (hh : G₁ * h₁ - C (1 - a) * X ^ n ∈ dswV F n) :
    h₁ - C (1 - a) * X ^ (n - G₁.natDegree) ∈ dswV F (n - G₁.natDegree) := by
  rw [mem_dswV_iff, OddTwin.V, Polynomial.mem_degreeLT] at hh ⊢
  set g₁ := G₁.natDegree
  set Δ := h₁ - C (1 - a) * X ^ (n - g₁)
  by_cases hΔ0 : Δ = 0
  · rw [hΔ0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · have hG₁_ne : G₁ ≠ 0 := hG₁.ne_zero
    have hmul_ne : G₁ * Δ ≠ 0 := mul_ne_zero hG₁_ne hΔ0
    have hG₁_sub_lt : (G₁ - X ^ g₁).degree < (g₁ : WithBot ℕ) := by
      have hm : G₁ ∈ OddTwin.M F g₁ := ⟨hG₁, rfl⟩
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (mem_dswM_iff.mpr hm)
      have hsub : G₁ - X ^ g₁ = x := by linear_combination -heq
      rw [hsub]
      exact Polynomial.mem_degreeLT.mp (mem_dswV_iff.mp hx)
    have htail_lt : (C (1 - a) * ((G₁ - X ^ g₁) * X ^ (n - g₁))).degree < (n : WithBot ℕ) := by
      by_cases h0 : C (1 - a) * ((G₁ - X ^ g₁) * X ^ (n - g₁)) = 0
      · rw [h0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe n
      · have hsub_ne : G₁ - X ^ g₁ ≠ 0 := fun hz => h0 (by rw [hz, zero_mul, mul_zero])
        rw [Polynomial.degree_eq_natDegree hsub_ne] at hG₁_sub_lt
        have hlt_nat : (G₁ - X ^ g₁).natDegree < g₁ := WithBot.coe_lt_coe.mp hG₁_sub_lt
        rw [Polynomial.degree_eq_natDegree h0]
        have hnd : (C (1 - a) * ((G₁ - X ^ g₁) * X ^ (n - g₁))).natDegree ≤
            (G₁ - X ^ g₁).natDegree + (n - g₁) :=
          (Polynomial.natDegree_C_mul_le (1 - a) _).trans
            (Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_pow]))
        exact_mod_cast (show (C (1 - a) * ((G₁ - X ^ g₁) * X ^ (n - g₁))).natDegree < n by omega)
    have hident : G₁ * Δ =
        (G₁ * h₁ - C (1 - a) * X ^ n) - C (1 - a) * ((G₁ - X ^ g₁) * X ^ (n - g₁)) := by
      dsimp only [Δ]
      have hpow : X ^ g₁ * X ^ (n - g₁) = (X : F[X]) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hdeg]
      calc
        G₁ * (h₁ - C (1 - a) * X ^ (n - g₁))
            = G₁ * h₁ - C (1 - a) * (X ^ g₁ * X ^ (n - g₁)) -
                C (1 - a) * ((G₁ - X ^ g₁) * X ^ (n - g₁)) := by ring
        _ = (G₁ * h₁ - C (1 - a) * X ^ n) - C (1 - a) * ((G₁ - X ^ g₁) * X ^ (n - g₁)) := by
              rw [hpow]
    have hdeg_lt : (G₁ * Δ).degree < (n : WithBot ℕ) := by
      rw [hident]
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hh htail_lt)
    rw [Polynomial.degree_eq_natDegree hmul_ne, Polynomial.natDegree_mul hG₁_ne hΔ0] at hdeg_lt
    have hnat : g₁ + Δ.natDegree < n := WithBot.coe_lt_coe.mp hdeg_lt
    rw [Polynomial.degree_eq_natDegree hΔ0]
    exact_mod_cast (show Δ.natDegree < n - g₁ by omega)

lemma cell_cut {n u v H c d w l E b₀ : ℕ} {ds : Multiset ℕ}
    (p : Parameters n u v H c d w l E) (he : ds.sum + u = n)
    (hb1 : 3 * b₀ < n - u) (hb2 : 3 * n ≤ 3 * b₀ + 5 * u + v + 5000 * E)
    (hr : DswBreach.residual b₀ ds ≠ 0) :
    ∃ α β, ds = α + β ∧ Refined.Residual n u v α.sum β.sum H d c w l E := by
  have h₁ : 3 * (b₀ : ℝ) < ds.sum := by
    exact_mod_cast (show 3 * b₀ < ds.sum by omega)
  obtain ⟨α, β, hab, hα, hβ⟩ := split_residual (Nat.cast_nonneg _) h₁ hr
  have ha : b₀ < α.sum := by exact_mod_cast hα
  rw [hab, Multiset.sum_add] at he
  exact ⟨α, β, hab, p.region, p.short, p.low, hβ, he, p.first, p.second, p.phase, by omega⟩

theorem cell_type_estimate (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ {u v H c d E c₀ b₀ : ℕ} {W T h : F[X]} {a : F},
      Parameters m u v H c d W.natDegree T.natDegree E →
      cutoff m v E ≤ c₀ →
      3 * b₀ < m - u →
      3 * m ≤ 3 * b₀ + 5 * u + v + 5000 * E →
      η * m ≤ E → T.Monic → W.Monic → a ≠ 0 → h ≠ 0 → h - C (1 - a) * X ^ m ∈ dswV F m →
      IsCoprime h W →
      ∀ ds : Multiset ℕ, ds.sum + u = m → (∀ y ∈ ds, c₀ ≤ y) →
      DswBreach.residual b₀ ds ≠ 0 →
      ∀ g : M F c → ℂ, (∀ A, ‖g A‖ ≤ 1) →
        ‖∑ B ∈ part (h * W) ds, kernel c d H W T h g B‖ ≤
          (2 : ℝ) ^ 10 * ((Fintype.card F : ℝ) ^ (-(η * m)) * (Fintype.card F : ℝ) ^ (ds.sum + c)) := by
  filter_upwards [Refined.residual F ho (κ := 1 / 20) (by norm_num) (by norm_num) hη] with m hest
  intro u v H c d E c₀ b₀ W T h a p hc₀ hb1 hb2 he ht hw ha hh hs hc ds hd hds hr g hg
  obtain ⟨α, β, rfl, hAB⟩ := cell_cut p hd hb1 hb2 hr
  have hds_cut : ∀ y ∈ α + β, cutoff m v E ≤ y := fun y hy => hc₀.trans (hds y hy)
  obtain ⟨hc₁, hc₂⟩ := ten p.region hd hds_cut
  rw [Multiset.card_add, add_comm] at hc₁
  rw [Multiset.sum_add, add_comm α.sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc₁) (by positivity))
  rw [add_comm β.card]
  refine from_colors _ _ _ _ ?_
  intro R
  rw [← colored]
  exact hest hAB he ht hw ha hh hs hc
    (family_admissible (dvd_mul_right h W) (sub_rough hds_cut).1 R) β
    (fun y hy => hc₂ y (Multiset.mem_add.mpr (Or.inr hy))) (color (h * W) R)
    (fun P => by unfold color; split <;> simp)
    (fun P hp => by unfold color at hp; split at hp <;> tauto) g hg

lemma cell_weight_eq {F : Type} [Field F] [Fintype F]
    {Q P : F[X]} {m u c₀ b₀ : ℕ} (hbc : b₀ < 2 * c₀) (hp : P ∈ large Q m u c₀) :
    dswMu F P - mainWeight b₀ P = (DswBreach.residual b₀ (shape P) : ℂ) := by
  have hd := (mem_filter.mp hp).2.2.2
  have ht : (b₀ : ℝ) < 2 * (c₀ : ℝ) := by exact_mod_cast hbc
  rw [DswBreach.residual, DswBreach.short_count (by positivity) ht
    (fun y hy => by exact_mod_cast hd y hy)]
  simp [dswMu, mainWeight, shape]

theorem cell_mobius_cut (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ {u v H c d E c₀ b₀ : ℕ} {W T h : F[X]} {a : F},
      Parameters m u v H c d W.natDegree T.natDegree E →
      cutoff m v E ≤ c₀ →
      b₀ < 2 * c₀ →
      3 * b₀ < m - u →
      3 * m ≤ 3 * b₀ + 5 * u + v + 5000 * E →
      η * m ≤ E → T.Monic → W.Monic → a ≠ 0 → h ≠ 0 → h - C (1 - a) * X ^ m ∈ dswV F m →
      IsCoprime h W →
      ∀ g : M F c → ℂ, (∀ A, ‖g A‖ ≤ 1) →
        ‖∑ B ∈ large (h * W) m u c₀,
          (dswMu F B - mainWeight b₀ B) * kernel c d H W T h g B‖ ≤
          ((m : ℝ) + 2) ^ 10 * ((1 + 2 ^ 10 * 2 ^ 10) *
            (2 ^ 10 * ((Fintype.card F : ℝ) ^ (-(η * m)) * (Fintype.card F : ℝ) ^ (m - u + c)))) := by
  filter_upwards [cell_type_estimate F ho hη] with m hest
  intro u v H c d E c₀ b₀ W T h a p hc₀ hbc hb1 hb2 he ht hw ha hh hs hc g hg
  have hu : u ≤ m := by
    obtain ⟨h₁, _, _, _, _⟩ := p.region
    omega
  have hj10 : m < 10 * c₀ := by
    have := (bounds p.region).2.2.1
    omega
  have hcard : ((shapes m u c₀).card : ℝ) ≤ ((m : ℝ) + 2) ^ 10 := by
    exact_mod_cast ((card_filter_le _ _).trans (lists_card m 10) : (shapes m u c₀).card ≤ (m + 2) ^ 10)
  have hrw :
      (∑ B ∈ large (h * W) m u c₀, (dswMu F B - mainWeight b₀ B) * kernel c d H W T h g B) =
        ∑ B ∈ large (h * W) m u c₀, (DswBreach.residual b₀ (shape B) : ℂ) * kernel c d H W T h g B :=
    Finset.sum_congr rfl fun B hB => by rw [cell_weight_eq hbc hB]
  rw [hrw, split_shapes hu hj10 _ (fun ds => (DswBreach.residual b₀ ds : ℂ)) (kernel c d H W T h g)]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hcard (by positivity))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun ds hm => ?_
  obtain ⟨_, hd, hds⟩ := mem_filter.mp hm
  by_cases hr : DswBreach.residual b₀ ds = 0
  · rw [hr, Complex.ofReal_zero, zero_mul, norm_zero]
    positivity
  rw [norm_mul]
  have hv := hest p hc₀ hb1 hb2 he ht hw ha hh hs hc ds hd hds hr g hg
  have hds_cut : ∀ y ∈ ds, cutoff m v E ≤ y := fun y hy => hc₀.trans (hds y hy)
  rw [show ds.sum = m - u by omega] at hv
  exact mul_le_mul (residual_cost _ (ten p.region hd hds_cut).1) hv (norm_nonneg _) (by positivity)

theorem cell_smooth_disp (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ {u v z c E : ℕ} {W T h : F[X]} {a : F},
      Region m u v (2 * E) → W.natDegree ≤ E → T.natDegree ≤ E → c + v = m →
      cutoff m v E ≤ z → z ≤ boundary m u v → η * m ≤ E →
      T.Monic → W.Monic → a ≠ 0 → h ≠ 0 → h - C (1 - a) * X ^ m ∈ dswV F m →
      IsCoprime h W →
      ∀ g : M F u × M F c → ℂ, (∀ i ∈ Transfer.outer u c W h, ‖g i‖ ≤ 1) →
        ‖smooth m u v z c (smallPrimesAt h z) W T h g‖ ≤
          (Fintype.card F : ℝ) ^ (-(η * m)) * (Fintype.card F : ℝ) ^ (z + u + c) := by
  filter_upwards [smooth_estimate F ho hη] with m hest
  intro u v z c E W T h a p hw ht hc hz hz' he hT hW ha hh hs hcop g hg
  exact hest p hw ht hc hz hz' he hT hW ha hh hs hcop (smallPrimesAt_ok h hz) g hg

end DswBreach.CellDisp

end
