import Mathlib
import Conjectures.EdgePublic.TothSparseComponentsAndRegularSlices
import Conjectures.EdgePublic.TothFilledObstaclesAndDetourCongestion
import Conjectures.EdgePublic.TothOrthantUnitFlowAndRoutedDivergence
import Conjectures.EdgePublic.TothAdaptiveMultisourceFlowsAndDuality
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.SliceFlows
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.TorusBootstrap
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingNetworkBase

/-!
# Section 16.7.3 Remaining-Network Punctured Slice Regularity & Adaptive Multisource Flows

Implements the `halfZ` punctured-geometry reduction for `B_tot ω = occAt γ s_mid ∪ B_rem ω`:
1. Discrete probability measure `remMeasure γ β q` on `SwCfg d L N hd`.
2. `halfZ` step-16 to step-8 reduction `step8_union_to_halfZ`, giving stretched-exponential
   component tail `remProb_comp_tail_le` via `TothSparseComponentsAndRegularSlices` with
   `p_half = 2^d * p'`, plus direct `(2*d - 1)`-subset local sparsity + shell union bound for
   `remProb_not_regSliceZ_le` (`≤ C_reg * A^d * (p')^(2*d - 1) + C_reg * exp(-c_reg * A^ξ_reg)`).
3. Master single-slice adaptive multisource flow package `exists_remSliceFlow_package` via
   `TothFilledObstaclesAndDetourCongestion`, `TothOrthantUnitFlowAndRoutedDivergence`, and
   `TothAdaptiveMultisourceFlowsAndDuality`.
-/

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


namespace GoodTraj

variable {d L N j : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
variable {x y : Tor d L} {M' K_jump : ℕ}

/-! ## Section 1: Discrete Probability Measure `remMeasure` -/

set_option maxHeartbeats 1500000 in
/-- Discrete probability measure on `SwCfg d L N hd` induced by `γ.remMass β q`. -/
def remMeasure (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β q : ℝ) :
    @MeasureTheory.Measure (SwCfg d L N hd) (⊤ : MeasurableSpace _) :=
  letI : MeasurableSpace (SwCfg d L N hd) := ⊤
  MeasureTheory.Measure.sum
    (fun ω => ENNReal.ofReal (γ.remMass β q ω) • MeasureTheory.Measure.dirac ω)

set_option maxHeartbeats 1500000 in
lemma remMeasure_apply (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : Set (SwCfg d L N hd)) :
    (letI : MeasurableSpace (SwCfg d L N hd) := ⊤; (γ.remMeasure β q) s) =
      ENNReal.ofReal (∑ ω : SwCfg d L N hd, if ω ∈ s then γ.remMass β q ω else 0) := by
  let : MeasurableSpace (SwCfg d L N hd) := ⊤
  have hs : MeasurableSet s := trivial
  unfold remMeasure
  rw [MeasureTheory.Measure.sum_apply _ hs, tsum_fintype]
  have hterm : ∀ ω : SwCfg d L N hd,
      (ENNReal.ofReal (γ.remMass β q ω) • MeasureTheory.Measure.dirac ω) s =
        ENNReal.ofReal (if ω ∈ s then γ.remMass β q ω else 0) := fun ω => by
    rw [MeasureTheory.Measure.smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ hs]
    by_cases h : ω ∈ s <;> simp [h]
  simp_rw [hterm]
  rw [ENNReal.ofReal_sum_of_nonneg (fun ω _ => by split_ifs <;> [exact γ.remMass_nonneg hβ hq0 hq1 ω; exact le_rfl])]

set_option maxHeartbeats 1500000 in
lemma remMeasure_isProb (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    @MeasureTheory.IsProbabilityMeasure (SwCfg d L N hd) (⊤ : MeasurableSpace _) (γ.remMeasure β q) := by
  let : MeasurableSpace (SwCfg d L N hd) := ⊤
  refine ⟨?_⟩; rw [γ.remMeasure_apply hβ hq0 hq1 Set.univ]; simp [γ.sum_remMass_eq_one]

set_option maxHeartbeats 1500000 in
lemma remMeasure_toReal_set (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (P : SwCfg d L N hd → Prop) :
    (letI : MeasurableSpace (SwCfg d L N hd) := ⊤; ((γ.remMeasure β q) {ω | P ω}).toReal) =
      γ.remProb β q P := by
  let : MeasurableSpace (SwCfg d L N hd) := ⊤
  rw [γ.remMeasure_apply hβ hq0 hq1 {ω | P ω},
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact γ.remMass_nonneg hβ hq0 hq1 ω; exact le_rfl])]
  unfold remProb; apply Finset.sum_congr rfl; intro ω _; by_cases h : P ω <;> simp [h]

set_option maxHeartbeats 1500000 in
lemma remMeasure_integrable (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : SwCfg d L N hd → ℝ) :
    (letI : MeasurableSpace (SwCfg d L N hd) := ⊤; MeasureTheory.Integrable f (γ.remMeasure β q)) := by
  let : MeasurableSpace (SwCfg d L N hd) := ⊤
  have := γ.remMeasure_isProb hβ hq0 hq1
  exact MeasureTheory.Integrable.of_finite

set_option maxHeartbeats 1500000 in
lemma remMeasure_integral (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : SwCfg d L N hd → ℝ) :
    (letI : MeasurableSpace (SwCfg d L N hd) := ⊤; ∫ ω, f ω ∂(γ.remMeasure β q)) =
      γ.remExp β q f := by
  let : MeasurableSpace (SwCfg d L N hd) := ⊤
  have := γ.remMeasure_isProb hβ hq0 hq1
  rw [MeasureTheory.integral_fintype (γ.remMeasure_integrable hβ hq0 hq1 f)]
  unfold remExp; apply Finset.sum_congr rfl; intro ω _
  rw [MeasureTheory.Measure.real_def, smul_eq_mul, γ.remMeasure_apply hβ hq0 hq1 {ω}]
  simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [ENNReal.toReal_ofReal (γ.remMass_nonneg hβ hq0 hq1 ω)]

/-! ## Section 2: `halfZ` Punctured Component-Tail & Local-Sparsity Reduction -/

set_option maxHeartbeats 1500000 in
/-- Coordinatewise floor-halving map `ℤ^d → ℤ^d`. -/
def halfZ {d : ℕ} (u : Fin d → ℤ) : Fin d → ℤ := fun i => u i / 2

set_option maxHeartbeats 1500000 in
lemma rhoZ_halfZ_le {d : ℕ} (u v : Fin d → ℤ) :
    rhoZ (halfZ u) (halfZ v) ≤ (rhoZ u v + 1) / 2 := by
  unfold rhoZ halfZ
  rw [pi_norm_le_iff_of_nonneg (by have := norm_nonneg (fun i : Fin d => (u i : ℝ) - (v i : ℝ)); linarith)]
  intro i
  have hi : |(u i : ℝ) - (v i : ℝ)| ≤ ‖fun k : Fin d => (u k : ℝ) - (v k : ℝ)‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun k : Fin d => (u k : ℝ) - (v k : ℝ)) i
  rw [Real.norm_eq_abs]
  have hdiv : |2 * ((u i / 2 : ℤ) - (v i / 2 : ℤ))| ≤ |u i - v i| + 1 := by
    rw [abs_le]; have := le_abs_self (u i - v i); have := neg_le_abs (u i - v i); omega








  have hR : 2 * |((u i / 2 : ℤ) : ℝ) - ((v i / 2 : ℤ) : ℝ)| ≤ |(u i : ℝ) - (v i : ℝ)| + 1 := by
    have hcast : (|2 * ((u i / 2 : ℤ) - (v i / 2 : ℤ))| : ℝ) ≤ (|u i - v i| + 1 : ℝ) := by exact_mod_cast hdiv
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hcast
    push_cast at hcast; exact hcast
  linarith

set_option maxHeartbeats 1500000 in
lemma rhoZ_halfZ_le_eight_of_le_16 {d : ℕ} {u v : Fin d → ℤ} (h : rhoZ u v ≤ 16) :
    rhoZ (halfZ u) (halfZ v) ≤ 8 := by
  unfold rhoZ at h ⊢; unfold halfZ
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  have hi := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)).mp h i
  rw [Real.norm_eq_abs] at hi

  have hiZ : |u i - v i| ≤ 16 := by
    have : ((|u i - v i| : ℤ) : ℝ) ≤ 16 := by simpa [Int.cast_abs] using hi
    exact_mod_cast this





  have hdZ : |u i / 2 - v i / 2| ≤ 8 := by rw [abs_le] at hiZ ⊢; omega
  rw [Real.norm_eq_abs]
  have : ((|u i / 2 - v i / 2| : ℤ) : ℝ) ≤ 8 := by exact_mod_cast hdZ
  simpa [Int.cast_abs] using this

set_option maxHeartbeats 1500000 in
lemma rhoZ_le_two_halfZ_add_one {d : ℕ} (u v : Fin d → ℤ) :
    rhoZ u v ≤ 2 * rhoZ (halfZ u) (halfZ v) + 1 := by
  unfold rhoZ halfZ
  rw [pi_norm_le_iff_of_nonneg (by have := norm_nonneg (fun i : Fin d => ((u i / 2 : ℤ) : ℝ) - ((v i / 2 : ℤ) : ℝ)); linarith)]
  intro i
  have hi : |((u i / 2 : ℤ) : ℝ) - ((v i / 2 : ℤ) : ℝ)| ≤ ‖fun k : Fin d => ((u k / 2 : ℤ) : ℝ) - ((v k / 2 : ℤ) : ℝ)‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun k : Fin d => ((u k / 2 : ℤ) : ℝ) - ((v k / 2 : ℤ) : ℝ)) i
  rw [Real.norm_eq_abs]





  have hZ : |u i - v i| ≤ 2 * |u i / 2 - v i / 2| + 1 := by
    rw [abs_le]; have := le_abs_self (u i / 2 - v i / 2); have := neg_le_abs (u i / 2 - v i / 2); omega
  have hR : ((|u i - v i| : ℤ) : ℝ) ≤ ((2 * |u i / 2 - v i / 2| + 1 : ℤ) : ℝ) := by exact_mod_cast hZ
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_abs, Int.cast_sub] at hR
  linarith

set_option maxHeartbeats 1500000 in
/-- Preimage box `{u : Fin d → ℤ | halfZ u = q}` has exact cardinality `2^d`. -/
def halfPre {d : ℕ} (q : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Fin 2)).image (fun r i => 2 * q i + (r i).val)

set_option maxHeartbeats 1500000 in
lemma mem_halfPre_iff {d : ℕ} (q u : Fin d → ℤ) : u ∈ halfPre q ↔ halfZ u = q := by
  simp only [halfPre, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩; funext i; unfold halfZ
    change (2 * q i + ((r i).val : ℤ)) / 2 = q i
    have hr := (r i).isLt; omega
  · intro hq; refine ⟨fun i => ⟨(u i % 2).toNat, ?_⟩, ?_⟩
    · have h1 := Int.emod_nonneg (u i) (by norm_num : (2 : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos (u i) (by norm_num : (0 : ℤ) < 2); omega
    · funext i
      have h2 := Int.emod_nonneg (u i) (by norm_num : (2 : ℤ) ≠ 0)
      have hqi : u i / 2 = q i := congrFun hq i
      dsimp only; omega

set_option maxHeartbeats 1500000 in
lemma card_halfPre {d : ℕ} (q : Fin d → ℤ) : (halfPre q).card = 2 ^ d := by
  unfold halfPre
  rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by
    funext i; have hi := congrFun h i; exact Fin.ext (by omega))]
  simp [Fintype.card_pi]

set_option maxHeartbeats 1500000 in
/-- Key 15-line induction: any step-8 path in `K_Z ∪ R_Z` (where distinct points of `K_Z` are at
`rhoZ`-distance `> 8`) induces a step-8 path in `H_Z = R_Z.image halfZ` with endpoints within `≤ 8`. -/
lemma step8_union_to_halfZ {d : ℕ} {K_Z R_Z : Finset (Fin d → ℤ)}
    (hK_sep : ∀ a ∈ K_Z, ∀ b ∈ K_Z, a ≠ b → (8 : ℝ) < rhoZ a b)
    {z w : Fin d → ℤ}
    (hpath : Relation.ReflTransGen (fun u v => u ∈ K_Z ∪ R_Z ∧ v ∈ K_Z ∪ R_Z ∧ rhoZ u v ≤ 8) z w) :
    w = z ∨ ∃ u₀ ∈ R_Z, ∃ u₁ ∈ R_Z, rhoZ u₀ z ≤ 8 ∧ rhoZ u₁ w ≤ 8 ∧
      Relation.ReflTransGen (fun a b => a ∈ R_Z.image halfZ ∧ b ∈ R_Z.image halfZ ∧ rhoZ a b ≤ 8)
        (halfZ u₀) (halfZ u₁) := by
  induction hpath with
  | refl => exact Or.inl rfl
  | @tail y w _ hstep ih =>
    obtain ⟨hy, hw, hyw⟩ := hstep
    rcases ih with rfl | ⟨u₀, hu0, u₁, hu1, hd0, hd1, hhp⟩
    · by_cases hwz : w = y
      · exact Or.inl hwz
      · right
        by_cases hyR : y ∈ R_Z
        · exact ⟨y, hyR, y, hyR, by rw [rhoZ_self]; norm_num, hyw, .refl⟩
        · have hyK : y ∈ K_Z := (Finset.mem_union.mp hy).resolve_right hyR
          have hwR : w ∈ R_Z := (Finset.mem_union.mp hw).resolve_left
            (fun hwK => not_lt_of_ge hyw (hK_sep y hyK w hwK (Ne.symm hwz)))
          exact ⟨w, hwR, w, hwR, by rw [rhoZ_symm]; exact hyw, by rw [rhoZ_self]; norm_num, .refl⟩
    · right
      by_cases hwR : w ∈ R_Z
      · have hd1w : rhoZ u₁ w ≤ 16 := (rhoZ_tri u₁ y w).trans (by linarith)
        refine ⟨u₀, hu0, w, hwR, hd0, by rw [rhoZ_self]; norm_num, hhp.tail ?_⟩
        exact ⟨Finset.mem_image.mpr ⟨u₁, hu1, rfl⟩, Finset.mem_image.mpr ⟨w, hwR, rfl⟩,
          rhoZ_halfZ_le_eight_of_le_16 hd1w⟩
      · have hwK : w ∈ K_Z := (Finset.mem_union.mp hw).resolve_right hwR
        by_cases hwy : w = y
        · subst hwy; exact ⟨u₀, hu0, u₁, hu1, hd0, hd1, hhp⟩
        · have hyR : y ∈ R_Z := (Finset.mem_union.mp hy).resolve_left
            (fun hyK => not_lt_of_ge hyw (hK_sep y hyK w hwK (Ne.symm hwy)))
          refine ⟨u₀, hu0, y, hyR, hd0, hyw, hhp.tail ?_⟩
          exact ⟨Finset.mem_image.mpr ⟨u₁, hu1, rfl⟩, Finset.mem_image.mpr ⟨y, hyR, rfl⟩,
            rhoZ_halfZ_le_eight_of_le_16 (by linarith)⟩

set_option maxHeartbeats 1500000 in
/-- Union bound on `F ⊆ (liftBlocked x₀ (B_rem ω)).image halfZ` for any `sparseZ M_sp` finset `F`:
lifting each `q ∈ F` to one of its `2^d` preimages in `halfPre q` yields a `sparseZ (2 * M_sp)` set! -/
lemma remProb_halfZ_subset_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q p' : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp'0 : 0 ≤ p')
    (hL100 : 100 ≤ L) (s_mid : Fin (numLayers d N))
    (B_rem : SwCfg d L N hd → Finset (Tor d L))
    (hB_sub : ∀ ω, B_rem ω ⊆ γ.remBlockedEAt s_mid ω)
    {M_sp : ℕ} (hMsp : 2 * d ≤ M_sp)
    (hBoot : ∀ F : Finset (Tor d L), F.Nonempty → sparseT (6 * (M_sp : ℝ)) F →
      γ.remProb β q (fun ω => F ⊆ γ.remBlockedEAt s_mid ω) ≤ p' ^ F.card)
    (x₀ : Fin d → ℤ) (F : Finset (Fin d → ℤ))
    (hF_sp : ∀ z : Fin d → ℤ, ∀ r : ℝ, 0 ≤ r →
      ((F.filter (fun w => rhoZ w z ≤ r)).card : ℝ) ≤ (M_sp : ℝ) * (1 + r) ^ ((1 : ℝ) / 100)) :
    γ.remProb β q (fun ω => F ⊆ (liftBlocked (L := L) x₀ (B_rem ω)).image halfZ) ≤
      ((2 : ℝ) ^ d * p') ^ F.card := by
  by_cases hFe : F = ∅
  · subst hFe; simp only [Finset.card_empty, pow_zero]; exact γ.remProb_le_one hβ hq0 hq1 _
  have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFe
  let Choices := Fintype.piFinset (fun q : F => halfPre q.1)
  have hcard_Ch : Choices.card = (2 ^ d) ^ F.card := by
    rw [Fintype.card_piFinset]; simp only [card_halfPre, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hcov : ∀ ω : SwCfg d L N hd, F ⊆ (liftBlocked (L := L) x₀ (B_rem ω)).image halfZ →
      ∃ c ∈ Choices, (Finset.univ.image c : Finset (Fin d → ℤ)) ⊆ liftBlocked (L := L) x₀ (B_rem ω) := by
    intro ω hsub
    have hpick : ∀ q : F, ∃ u ∈ halfPre q.1, u ∈ liftBlocked (L := L) x₀ (B_rem ω) := fun q => by
      rcases Finset.mem_image.mp (hsub q.2) with ⟨u, hu, hqu⟩
      exact ⟨u, (mem_halfPre_iff q.1 u).mpr hqu, hu⟩
    let c : (q : F) → (Fin d → ℤ) := fun q => (hpick q).choose
    refine ⟨c, Fintype.mem_piFinset.mpr (fun q => (hpick q).choose_spec.1), ?_⟩
    intro u hu; rcases Finset.mem_image.mp hu with ⟨q, _, rfl⟩; exact (hpick q).choose_spec.2
  have hterm_le : ∀ c ∈ Choices,
      γ.remProb β q (fun ω => (Finset.univ.image c : Finset (Fin d → ℤ)) ⊆ liftBlocked (L := L) x₀ (B_rem ω)) ≤
      p' ^ F.card := by
    intro c hc
    have hc_half : ∀ q : F, halfZ (c q) = q.1 := fun q => (mem_halfPre_iff q.1 (c q)).mp (Fintype.mem_piFinset.mp hc q)
    have hc_inj : Function.Injective c := fun a b hab => Subtype.ext (by rw [← hc_half a, ← hc_half b, hab])
    set Fc : Finset (Fin d → ℤ) := Finset.univ.image c
    have hFc_card : Fc.card = F.card := by rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_coe]
    by_cases hsub : Fc ⊆ cubeZ x₀ (L / 4 + 2)
    · have hFc_sp : ∀ z : Fin d → ℤ, ∀ r : ℝ, 0 ≤ r →
          ((Fc.filter (fun w => rhoZ w z ≤ r)).card : ℝ) ≤ (2 * (M_sp : ℝ)) * (1 + r) ^ ((1 : ℝ) / 100) := by
        intro z r hr
        have hinj : Set.InjOn (halfZ (d := d)) ↑(Fc.filter (fun w => rhoZ w z ≤ r)) := by
          intro a ha b hb hab
          rcases Finset.mem_image.mp (Finset.mem_filter.mp ha).1 with ⟨qa, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hb).1 with ⟨qb, _, rfl⟩
          rw [hc_half qa, hc_half qb] at hab; rw [Subtype.ext hab]
        have himg : (Fc.filter (fun w => rhoZ w z ≤ r)).image halfZ ⊆ F.filter (fun w => rhoZ w (halfZ z) ≤ r + 1) := by
          intro u hu; rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hw).1 with ⟨q, _, rfl⟩
          rw [hc_half q]; refine Finset.mem_filter.mpr ⟨q.2, ?_⟩
          have h1 := rhoZ_halfZ_le (c q) z; rw [hc_half q] at h1
          linarith [(Finset.mem_filter.mp hw).2]
        have hcle : ((Fc.filter (fun w => rhoZ w z ≤ r)).card : ℝ) ≤ ((F.filter (fun w => rhoZ w (halfZ z) ≤ r + 1)).card : ℝ) := by
          rw [← Finset.card_image_of_injOn hinj]; exact_mod_cast Finset.card_le_card himg
        have hsp1 := hF_sp (halfZ z) (r + 1) (by linarith)
        have hpow : (1 + (r + 1)) ^ ((1 : ℝ) / 100) ≤ 2 * (1 + r) ^ ((1 : ℝ) / 100) := by
          have h2 : 1 + (r + 1) ≤ 2 * (1 + r) := by linarith
          calc (1 + (r + 1)) ^ ((1 : ℝ) / 100) ≤ (2 * (1 + r)) ^ ((1 : ℝ) / 100) :=
                Real.rpow_le_rpow (by linarith) h2 (by norm_num)
            _ = (2 : ℝ) ^ ((1 : ℝ) / 100) * (1 + r) ^ ((1 : ℝ) / 100) := Real.mul_rpow (by norm_num) (by linarith)
            _ ≤ 2 * (1 + r) ^ ((1 : ℝ) / 100) := by
                apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
                calc (2 : ℝ) ^ ((1 : ℝ) / 100) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2
        calc ((Fc.filter (fun w => rhoZ w z ≤ r)).card : ℝ)
            ≤ (M_sp : ℝ) * (1 + (r + 1)) ^ ((1 : ℝ) / 100) := hcle.trans hsp1
          _ ≤ (M_sp : ℝ) * (2 * (1 + r) ^ ((1 : ℝ) / 100)) := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
          _ = 2 * (M_sp : ℝ) * (1 + r) ^ ((1 : ℝ) / 100) := by ring
      obtain ⟨hcard_eq, hspT⟩ := sparseT_image_of_sparseZ hL100 x₀ (by positivity : (0 : ℝ) ≤ 2 * (M_sp : ℝ)) Fc hsub hFc_sp
      have hspT' : sparseT (6 * (M_sp : ℝ)) (Fc.image (redT (L := L))) := by
        intro z r hr; simpa [show 3 * (2 * (M_sp : ℝ)) = 6 * (M_sp : ℝ) by ring] using hspT z r hr
      have hFc_ne : (Fc.image (redT (L := L))).Nonempty := by
        obtain ⟨q0, hq0⟩ := hFne
        exact ⟨redT (c ⟨q0, hq0⟩), Finset.mem_image.mpr ⟨c ⟨q0, hq0⟩, Finset.mem_image.mpr ⟨⟨q0, hq0⟩, Finset.mem_univ _, rfl⟩, rfl⟩⟩
      have hmono := γ.remProb_mono hβ hq0 hq1 (P := fun ω => Fc ⊆ liftBlocked (L := L) x₀ (B_rem ω))
        (fun ω hω => show Fc.image (redT (L := L)) ⊆ γ.remBlockedEAt s_mid ω from
        fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩; exact hB_sub ω (Finset.mem_filter.mp (hω hu)).2)
      exact hmono.trans (by rw [← hFc_card, ← hcard_eq]; exact hBoot _ hFc_ne hspT')
    · have h0 : γ.remProb β q (fun ω => Fc ⊆ liftBlocked (L := L) x₀ (B_rem ω)) = 0 := by
        unfold remProb; apply Finset.sum_eq_zero; intro ω _
        have hnot : ¬ (Fc ⊆ liftBlocked (L := L) x₀ (B_rem ω)) := fun h => hsub (fun u hu => (Finset.mem_filter.mp (h hu)).1)
        simp [hnot]
      rw [h0]; exact pow_nonneg hp'0 _
  calc γ.remProb β q (fun ω => F ⊆ (liftBlocked (L := L) x₀ (B_rem ω)).image halfZ)
      ≤ ∑ c ∈ Choices, γ.remProb β q (fun ω => (Finset.univ.image c : Finset (Fin d → ℤ)) ⊆ liftBlocked (L := L) x₀ (B_rem ω)) := by
        unfold remProb; rw [Finset.sum_comm]; apply Finset.sum_le_sum; intro ω _
        by_cases hsub : F ⊆ (liftBlocked (L := L) x₀ (B_rem ω)).image halfZ
        · rw [if_pos hsub]
          obtain ⟨c₀, hc₀, hc₀sub⟩ := hcov ω hsub
          calc γ.remMass β q ω = (if (Finset.univ.image c₀ : Finset (Fin d → ℤ)) ⊆ liftBlocked (L := L) x₀ (B_rem ω) then γ.remMass β q ω else 0) := by
                rw [if_pos hc₀sub]
            _ ≤ ∑ c ∈ Choices, if (Finset.univ.image c : Finset (Fin d → ℤ)) ⊆ liftBlocked (L := L) x₀ (B_rem ω) then γ.remMass β q ω else 0 :=
                Finset.single_le_sum (f := fun c => if (Finset.univ.image c : Finset (Fin d → ℤ)) ⊆ liftBlocked (L := L) x₀ (B_rem ω) then γ.remMass β q ω else 0)
                  (fun _ _ => by split_ifs <;> first | exact le_rfl | exact γ.remMass_nonneg hβ hq0 hq1 ω) hc₀
          apply Finset.sum_le_sum
          intro c _
          by_cases hh : (Finset.univ.image c : Finset (Fin d → ℤ)) ⊆ liftBlocked (L := L) x₀ (B_rem ω) <;> simp only [hh, ite_true, ite_false, le_refl]
        · simp only [hsub, ite_false]
          exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> first | exact le_rfl | exact γ.remMass_nonneg hβ hq0 hq1 ω)
    _ ≤ ∑ _c ∈ Choices, p' ^ F.card := Finset.sum_le_sum hterm_le
    _ = (Choices.card : ℝ) * p' ^ F.card := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((2 : ℝ) ^ d * p') ^ F.card := by rw [hcard_Ch, mul_pow]; push_cast; rfl

end GoodTraj
end
end TothOCW
