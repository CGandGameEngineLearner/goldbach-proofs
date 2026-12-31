import Mathlib
import Conjectures.EdgePublic.TothPrescribedReturnGraph.LayeredNetwork
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ExposureKernel
import Conjectures.EdgePublic.TothPrescribedReturnGraph.DiscreteHeat
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TorusBootstrap
import Conjectures.EdgePublic.TothPrescribedReturnGraph.MultiClockBase
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TwoSlicePins
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RWApproxCoupling
import Conjectures.EdgePublic.TothPrescribedReturnGraph.WalkMGF
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TraceCylinder
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RealLoc

/-!
# Real Bad-Contact Bound (`edgeProb (torusPrescribedTrunc ∧ ¬ GoodReal)`)

Transfers real bad-contact events on `LocEvent` to `(D5)` seam and intermediate-slice pin-hitting
events and proves `real_bad_contact_bound`.
-/

namespace TothPRG

open scoped Matrix Classical

noncomputable section

/-! ## Section 4: Soft-Pin Transfer and Main Real Bad-Contact Bound -/

/-- Soft-pin silence transfer for a witnessing configuration `ωe` with `j ∈ lapTuples A₀ N_ent`:
there exists `S_vis` (`|S_vis| ≤ N_ent`) such that whenever `ωs = false` on `S_vis`, every
starting point in `A₀`, every intermediate seam vertex `seamStart a k` (`1 ≤ k < j a`), and
every intermediate slice position `strandPos a k (2*d*r_t)` (`k < j a`) reaches `testPins s₀ T₀`
without hitting `softPins`. -/
lemma witness_soft_false_hits {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {T₀ A₀ : Finset (Tor d L)} (hAT : A₀ ⊆ T₀) {φ₀ : Tor d L → Tor d L}
    (hφ₀T : ∀ a ∈ A₀, φ₀ a ∈ T₀) {N_ent : ℕ} {ωe : EdgeCfg d L N hd}
    {j : ↥A₀ → ℕ} (hj : j ∈ lapTuples A₀ N_ent)
    (hwit : torusWitness hL hd T₀ A₀ φ₀ ωe j) :
    let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
    ∃ S_vis : Finset (Tor d L), S_vis.card ≤ N_ent ∧
      ∀ ωs : Tor d L → Bool, (∀ u ∈ S_vis, ωs u = false) →
        (∀ (F₀ : Finset (Tor d L)) (a : ↥A₀),
          nextPinV hL hd hN (softPins d L N ∪ testPins s₀ (T₀ ∪ F₀)) (mkSwCfg ωe ωs)
            (Sum.inl (s₀, a.1)) ∈ testPins s₀ (T₀ ∪ F₀)) ∧
        (∀ (F₀ : Finset (Tor d L)) (a : ↥A₀) (k : ℕ), 1 ≤ k → k < j a →
          seamStart hL hd ωe a.1 k ∈ F₀ →
          nextPinV hL hd hN (softPins d L N ∪ testPins s₀ (T₀ ∪ F₀)) (mkSwCfg ωe ωs)
            (Sum.inl (s₀, seamStart hL hd ωe a.1 k)) ∈ testPins s₀ (T₀ ∪ F₀)) ∧
        (∀ (r_t : ℕ) (hrt : r_t < N) (F₀ : Finset (Tor d L)),
          let s_t : Fin (numLayers d N) := ⟨2 * d * r_t, by
            unfold numLayers; exact Nat.mul_lt_mul_of_pos_left hrt (by positivity)⟩
          let Y := testPins s₀ T₀ ∪ testPins s_t F₀
          (∀ a : ↥A₀, nextPinV hL hd hN (softPins d L N ∪ Y) (mkSwCfg ωe ωs)
            (Sum.inl (s₀, a.1)) ∈ Y) ∧
          (∀ (a : ↥A₀) (k : ℕ), k < j a →
            strandPos hL hd ωe a.1 k (2 * d * r_t) (le_of_lt s_t.isLt) ∈ F₀ →
            nextPinV hL hd hN (softPins d L N ∪ Y) (mkSwCfg ωe ωs)
              (Sum.inl (s_t, strandPos hL hd ωe a.1 k (2 * d * r_t) (le_of_lt s_t.isLt))) ∈ Y)) := by
  intro s₀
  let S_vis : Finset (Tor d L) :=
    (Finset.univ : Finset ↥A₀).biUnion (fun a => (Finset.Icc 1 (j a)).image (fun m => seamStart hL hd ωe a.1 m))
  have hS_card : S_vis.card ≤ N_ent := by
    calc S_vis.card ≤ ∑ a : ↥A₀, ((Finset.Icc 1 (j a)).image (fun m => seamStart hL hd ωe a.1 m)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ a : ↥A₀, (Finset.Icc 1 (j a)).card := Finset.sum_le_sum (fun a _ => Finset.card_image_le)
      _ = ∑ a : ↥A₀, j a := Finset.sum_congr rfl (fun a _ => by simp [Nat.card_Icc])
      _ ≤ N_ent := (mem_lapTuples.mp hj).2
  refine ⟨S_vis, hS_card, ?_⟩
  intro ωs hωs
  have hfalse : ∀ (a : ↥A₀) (m : ℕ), 1 ≤ m → m ≤ j a → ωs (seamStart hL hd ωe a.1 m) = false := by
    intro a m hm1 hmj
    apply hωs
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
      Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmj⟩, rfl⟩⟩
  have hSpos : 0 < numLayers d N + 1 := Nat.succ_pos _
  refine ⟨?_, ?_, ?_⟩
  · -- Seam start from `a ∈ A₀` reaches `φ₀ a ∈ T₀ ⊆ T₀ ∪ F₀`:
    intro F₀ a
    have hper := netPerm_periods_of_soft_false hL hd hN ωe ωs a.1 (j a) (fun m hm1 hmj => hfalse a m hm1 hmj)
    have hmem_v : (Sum.inl (s₀, a.1) : VNet d L N) ∈ softPins d L N ∪ testPins s₀ (T₀ ∪ F₀) :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a.1, Finset.mem_union_left _ (hAT a.2), rfl⟩)
    have hreach : ((netPerm hL hd hN (mkSwCfg ωe ωs) : VNet d L N → VNet d L N)^[j a * (numLayers d N + 1)])
        (Sum.inl (s₀, a.1)) ∈ testPins s₀ (T₀ ∪ F₀) := by
      rw [hper.1, (hwit a).2.1]
      exact Finset.mem_image.mpr ⟨φ₀ a.1, Finset.mem_union_left _ (hφ₀T a.1 a.2), rfl⟩
    exact nextPinV_mem_of_avoid_softPins hL hd hN (mkSwCfg ωe ωs) hmem_v
      (Nat.mul_pos (hwit a).1 hSpos) hreach hper.2
  · -- Seam start from `u = seamStart a k` (`1 ≤ k < j a`, `u ∈ F₀`) reaches `φ₀ a ∈ T₀ ⊆ T₀ ∪ F₀`:
    intro F₀ a k hk1 hkj huF
    let u := seamStart hL hd ωe a.1 k
    have hshift : ∀ m : ℕ, ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[m]) u = seamStart hL hd ωe a.1 (k + m) := by
      intro m; dsimp only [u, seamStart]; rw [← Function.iterate_add_apply, add_comm]
    have hper := netPerm_periods_of_soft_false hL hd hN ωe ωs u (j a - k) (fun m hm1 hmj => by
      rw [hshift m]; exact hfalse a (k + m) (by omega) (by omega))
    have hmem_v : (Sum.inl (s₀, u) : VNet d L N) ∈ softPins d L N ∪ testPins s₀ (T₀ ∪ F₀) :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_union_right _ huF, rfl⟩)
    have hreach : ((netPerm hL hd hN (mkSwCfg ωe ωs) : VNet d L N → VNet d L N)^[(j a - k) * (numLayers d N + 1)])
        (Sum.inl (s₀, u)) ∈ testPins s₀ (T₀ ∪ F₀) := by
      rw [hper.1, hshift (j a - k), show k + (j a - k) = j a by omega]
      change Sum.inl (s₀, ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j a]) a.1) ∈ _
      rw [(hwit a).2.1]
      exact Finset.mem_image.mpr ⟨φ₀ a.1, Finset.mem_union_left _ (hφ₀T a.1 a.2), rfl⟩
    exact nextPinV_mem_of_avoid_softPins hL hd hN (mkSwCfg ωe ωs) hmem_v
      (Nat.mul_pos (by omega) hSpos) hreach hper.2
  · -- Intermediate slice `s_t = 2 * d * r_t`:
    intro r_t hrt F₀ s_t Y
    constructor
    · intro a
      have hper := netPerm_periods_of_soft_false hL hd hN ωe ωs a.1 (j a) (fun m hm1 hmj => hfalse a m hm1 hmj)
      have hmem_v : (Sum.inl (s₀, a.1) : VNet d L N) ∈ softPins d L N ∪ Y :=
        Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a.1, hAT a.2, rfl⟩))
      have hreach : ((netPerm hL hd hN (mkSwCfg ωe ωs) : VNet d L N → VNet d L N)^[j a * (numLayers d N + 1)])
          (Sum.inl (s₀, a.1)) ∈ Y := by
        rw [hper.1, (hwit a).2.1]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨φ₀ a.1, hφ₀T a.1 a.2, rfl⟩)
      exact nextPinV_mem_of_avoid_softPins hL hd hN (mkSwCfg ωe ωs) hmem_v
        (Nat.mul_pos (hwit a).1 hSpos) hreach hper.2
    · intro a k hkj hzF
      let u := seamStart hL hd ωe a.1 k
      have hshift : ∀ m : ℕ, ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[m]) u = seamStart hL hd ωe a.1 (k + m) := by
        intro m; dsimp only [u, seamStart]; rw [← Function.iterate_add_apply, add_comm]
      have hfr := netPerm_from_inter_of_soft_false hL hd hN ωe ωs hrt u (j a - 1 - k) (fun m hm1 hmj => by
        rw [hshift m]; exact hfalse a (k + m) (by omega) (by omega))
      have hz_eq : segPerm hL hd (mkSwCfg ωe (fun _ => false)) 0 (2 * d * r_t)
          (by unfold numLayers; nlinarith) u =
          strandPos hL hd ωe a.1 k (2 * d * r_t) (le_of_lt s_t.isLt) := rfl
      have hmem_v : (Sum.inl (s_t, strandPos hL hd ωe a.1 k (2 * d * r_t) (le_of_lt s_t.isLt)) : VNet d L N) ∈
          softPins d L N ∪ Y :=
        Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hzF, rfl⟩))
      have hreach : ((netPerm hL hd hN (mkSwCfg ωe ωs) : VNet d L N → VNet d L N)^[
          (numLayers d N - 2 * d * r_t) + 1 + (j a - 1 - k) * (numLayers d N + 1)])
          (Sum.inl (s_t, strandPos hL hd ωe a.1 k (2 * d * r_t) (le_of_lt s_t.isLt))) ∈ Y := by
        rw [← hz_eq, hfr.2.1, hshift (j a - 1 - k + 1), show k + (j a - 1 - k + 1) = j a by omega]
        change Sum.inl (s₀, ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j a]) a.1) ∈ Y
        rw [(hwit a).2.1]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨φ₀ a.1, hφ₀T a.1 a.2, rfl⟩)
      have havoid := hfr.2.2
      rw [hz_eq] at havoid
      exact nextPinV_mem_of_avoid_softPins hL hd hN (mkSwCfg ωe ωs) hmem_v hfr.1 hreach havoid

/-- Helper: algebraic exponent comparison for the 3 pin terms and `q`-error in `real_bad_contact_bound`. -/
private lemma real_bad_exponents {d m r : ℕ} (hd3 : 3 ≤ d) (hrm : r ≤ m) :
    let s : ℝ := (d : ℝ) / 2
    let δ : ℝ := (s - 1) / (4 * s * ((m : ℝ) + 3))
    let κ : ℝ := δ * min 1 (s - 1) / 8
    0 < δ ∧ 0 < κ ∧ κ ≤ δ / 8 ∧ κ ≤ (s - 1) / 8 ∧
    κ / 4 - δ * s ≤ -κ ∧
    (d : ℝ) * (δ / 4) + κ / 2 - δ * s ≤ -κ ∧
    1 - s + (d : ℝ) * (δ / 4) + κ / 2 + δ * (((r : ℝ) + 2) * s) ≤ -κ ∧
    -(m : ℝ) * s - κ ≤ -((r : ℝ) * s) - κ ∧
    ((r : ℝ) * s + κ) ≤ ((m : ℝ) * (d : ℝ) + 1) := by
  intro s δ κ
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs_ge : (3 : ℝ) / 2 ≤ s := by dsimp only [s]; linarith
  have hs1 : (1 : ℝ) / 2 ≤ s - 1 := by linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hmin_pos : 0 < min (1 : ℝ) (s - 1) := lt_min zero_lt_one (by linarith)
  have hmin_le1 : min (1 : ℝ) (s - 1) ≤ 1 := min_le_left _ _
  have hmin_les : min (1 : ℝ) (s - 1) ≤ s - 1 := min_le_right _ _
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hκ_le_δ : κ ≤ δ / 8 := by
    dsimp only [κ]
    have := mul_le_mul_of_nonneg_left hmin_le1 hδ_pos.le
    linarith
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]; rw [div_le_one (by positivity)]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hκ_le_s1 : κ ≤ (s - 1) / 8 := by
    dsimp only [κ]
    have := mul_le_mul hδ_le1 hmin_les hmin_pos.le zero_le_one
    linarith
  have hds_eq : (d : ℝ) * (δ / 4) = s * δ / 2 := by dsimp only [s]; ring
  have h1 : κ / 4 - δ * s ≤ -κ := by nlinarith
  have h2 : (d : ℝ) * (δ / 4) + κ / 2 - δ * s ≤ -κ := by rw [hds_eq]; nlinarith
  have h3 : 1 - s + (d : ℝ) * (δ / 4) + κ / 2 + δ * (((r : ℝ) + 2) * s) ≤ -κ := by
    rw [hds_eq]
    have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
    have hδs : δ * (((r : ℝ) + 5 / 2) * s) ≤ (s - 1) / 4 := by
      have hsub : ((r : ℝ) + 5 / 2) * s ≤ ((m : ℝ) + 3) * s := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsub hδ_pos.le
      have heq : δ * (((m : ℝ) + 3) * s) = (s - 1) / 4 := by
        dsimp only [δ]; field_simp [show (4 * s * ((m : ℝ) + 3)) ≠ 0 by positivity]
      linarith
    have heq2 : s * δ / 2 + δ * (((r : ℝ) + 2) * s) = δ * (((r : ℝ) + 5 / 2) * s) := by ring
    nlinarith
  have h4 : -(m : ℝ) * s - κ ≤ -((r : ℝ) * s) - κ := by
    have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
    nlinarith
  have h5 : (r : ℝ) * s + κ ≤ (m : ℝ) * (d : ℝ) + 1 := by
    have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
    have hκ1 : κ ≤ 1 := by linarith [hκ_le_δ, hδ_le1]
    have : (r : ℝ) * s ≤ (m : ℝ) * (d : ℝ) := by dsimp only [s]; nlinarith
    linarith
  exact ⟨hδ_pos, hκ_pos, hκ_le_δ, hκ_le_s1, h1, h2, h3, h4, h5⟩

private lemma eq18_change_hβ {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q C₁ : ℝ} {hβ₁ hβ₂ hβ₃ : 0 < β} {hq0 : 0 < q} {hq1 : q < 1}
    (P : Finset (VNet d L N)) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    (h : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          ipT (UextP hL hd hN β q P s₀ ω *ᵥ etaT T₀)
            (mkKilledDataP hL hd hN hβ₁ hq0 hq1 P s₀ T₀ hT₀ ω).f) / (T₀.card : ℝ) +
         cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          dirichletTP hL hd hN β q P s₀ ω
            ((mkKilledDataP hL hd hN hβ₂ hq0 hq1 P s₀ T₀ hT₀ ω).f - etaT T₀)) / (2 * (T₀.card : ℝ)) ≤
         C₁ * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2)) :
    cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      ipT (UextP hL hd hN β q P s₀ ω *ᵥ etaT T₀)
        (mkKilledDataP hL hd hN hβ₃ hq0 hq1 P s₀ T₀ hT₀ ω).f) / (T₀.card : ℝ) +
    cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      dirichletTP hL hd hN β q P s₀ ω
        ((mkKilledDataP hL hd hN hβ₃ hq0 hq1 P s₀ T₀ hT₀ ω).f - etaT T₀)) / (2 * (T₀.card : ℝ)) ≤
    C₁ * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2) := by
  have heq1 : hβ₁ = hβ₃ := Subsingleton.elim _ _
  have heq2 : hβ₂ = hβ₃ := Subsingleton.elim _ _
  cases heq1; cases heq2; exact h

private lemma cfgProb_congr_iff {d L N : ℕ} [NeZero L] {hd : 0 < d} {β q : ℝ}
    {P Q : SwCfg d L N hd → Prop} (h : ∀ ω, P ω ↔ Q ω) :
    cfgProb (L := L) (N := N) (hd := hd) β q P =
      cfgProb (L := L) (N := N) (hd := hd) β q Q :=
  Finset.sum_congr rfl (fun ω _ => if_congr (h ω) rfl rfl)

private lemma edgeProb_congr_iff {d L N : ℕ} [NeZero L] {hd : 0 < d} {β : ℝ}
    {P Q : EdgeCfg d L N hd → Prop} (h : ∀ ωe, P ωe ↔ Q ωe) :
    edgeProb (L := L) (N := N) (hd := hd) β P =
      edgeProb (L := L) (N := N) (hd := hd) β Q :=
  Finset.sum_congr rfl (fun ωe _ => if_congr (h ωe) rfl rfl)

set_option maxHeartbeats 800000 in
/-- Main real bad-contact upper bound:
`edgeProb (torusPrescribedTrunc ∧ ¬ GoodReal) ≤ C_real * β^(-|A₀|*s - κ)`. -/
theorem real_bad_contact_bound {d : ℕ} (hd3 : 3 ≤ d) (m : ℕ) (hm1 : 1 ≤ m)
    (bt : BootToolkit d) {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ (C_real b_real : ℝ), 0 < C_real ∧ 1 < b_real ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N), 6 ∣ N →
        ∀ {β h q : ℝ} (hβb : b_real ≤ β) (hβpos : 0 < β),
        let s : ℝ := (d : ℝ) / 2
        let δ : ℝ := (s - 1) / (4 * s * ((m : ℝ) + 3))
        let κ : ℝ := δ * min 1 (s - 1) / 8
        β ^ (1 - δ) / 2 ≤ h → h ≤ 2 * β ^ (1 - δ) →
        ∀ (hq0 : 0 < q) (hq1 : q < 1),
        q ≤ β ^ (-(((m + 7 : ℕ) * d + 4 : ℕ) : ℝ)) →
        max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ) →
        16 * (d : ℝ) * β ^ 3 ≤ (N : ℝ) →
        β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp →
        100 * (2 * (max bt.A₀_all bt.C_prop * β) + 1) ≤ (L : ℝ) →
        β ^ d / q ≤ (L : ℝ) →
        (∀ (s_l : Fin (numLayers d N)) (F : Finset (Tor d L)),
          F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
          cfgProb (L := L) (N := N) (hd := bt.hd) β q
            (fun ω => F ⊆ blockedEAt hL bt.hd hN s_l ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card) →
        (∀ (P : Finset (VNet d L N)) (_hSoft : softPins d L N ⊆ P)
          (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (_hTest : testPins s₀ T₀ ⊆ P)
          (hT₀ : T₀.Nonempty),
          cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
            ipT (UextP hL bt.hd hN β q P s₀ ω *ᵥ etaT T₀)
              (mkKilledDataP hL bt.hd hN hβpos hq0 hq1 P s₀ T₀ hT₀ ω).f) /
            (T₀.card : ℝ) +
          cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
            dirichletTP hL bt.hd hN β q P s₀ ω
              ((mkKilledDataP hL bt.hd hN hβpos hq0 hq1 P s₀ T₀ hT₀ ω).f - etaT T₀)) /
            (2 * (T₀.card : ℝ)) ≤
          C₁ * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2)) →
        ∀ {r_h N_ent : ℕ} (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N),
        h = (r_h : ℝ) * (β / (N : ℝ)) →
        1 ≤ N_ent → (N_ent : ℝ) ≤ β ^ (δ / 4) →
        ∀ (T₀ A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L),
        T₀.card ≤ m → A₀ ⊆ T₀ → A₀.Nonempty → (∀ a ∈ A₀, φ₀ a ∈ T₀) →
        edgeProb (L := L) (N := N) (hd := bt.hd) β (fun ωe =>
          torusPrescribedTrunc hL bt.hd T₀ A₀ φ₀ N_ent ωe ∧
            ¬ GoodReal hL bt.hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent ωe) ≤
          C_real * β ^ (-((A₀.card : ℝ) * s) - κ) := by
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  let s : ℝ := (d : ℝ) / 2
  let δ : ℝ := (s - 1) / (4 * s * ((m : ℝ) + 3))
  let κ : ℝ := δ * min 1 (s - 1) / 8
  have hδ_pos : 0 < δ := by
    have hs1 : 0 < s - 1 := by dsimp only [s]; linarith
    have hs0 : 0 < s := by dsimp only [s]; linarith
    dsimp only [δ]; positivity
  have hδ_lt_half : δ < 1 / 2 := by
    dsimp only [δ]
    rw [div_lt_iff₀ (by dsimp only [s]; positivity)]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    dsimp only [s]; nlinarith
  have hκ_pos : 0 < κ := by
    have : (3 : ℝ) / 2 ≤ s := by dsimp only [s]; linarith
    have : 0 < min (1 : ℝ) (s - 1) := lt_min zero_lt_one (by linarith)
    dsimp only [κ]; positivity
  -- Threshold `b_real` so that `4 ≤ β^(1 - δ) / 2` and `2 * β^(1 - δ) ≤ β / 4`:
  let b_real : ℝ := max 2 (max ((8 : ℝ) ^ (1 / (1 - δ))) ((8 : ℝ) ^ (1 / δ)))
  have hb_gt1 : 1 < b_real := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨C_inter, hCinter_pos, hInter⟩ := inter_slice_new_pins_D5 hd3 m bt hC₁
  let M_same : ℝ := (max 1 (C₁ * ((m + 2 : ℝ) ^ 2))) ^ (m + 2)
  have hMsame_pos : 0 < M_same := by dsimp only [M_same]; positivity
  -- Super-polynomial tail constant for `¬ Loc`:
  let P_loc : ℝ := (3 * (d : ℝ) + 1) + ((m : ℝ) * s + κ)
  obtain ⟨C_exp, hCexp_pos, hExp_decay⟩ := exp_neg_rpow_le_rpow
    (c := 1 / (8 * (d : ℝ))) (α := κ / (4 * (d : ℝ))) (P := P_loc)
    (by positivity) (by positivity) (by dsimp only [P_loc]; positivity)
  let K_geo : ℝ := 7 * (8 * (d : ℝ) + 1)
  have hKgeo_pos : 0 < K_geo := by dsimp only [K_geo]; positivity
  let C_loc : ℝ := 40 * (d : ℝ) * Real.exp 1 * (m : ℝ) * K_geo ^ d * C_exp
  let C_pin1 : ℝ := (m : ℝ) * K_geo ^ d * (2 : ℝ) ^ s * M_same
  let C_pin2 : ℝ := (m : ℝ) * K_geo ^ (2 * d) * (2 : ℝ) ^ s * M_same
  let C_pinM : ℝ := 4 * (m : ℝ) * (2 * K_geo) ^ (2 * d) * (2 : ℝ) ^ (((m : ℝ) + 2) * s) * C_inter
  let C_qerr : ℝ := (m : ℝ) * K_geo ^ d + (m : ℝ) * K_geo ^ (2 * d) + 4 * (m : ℝ) * (2 * K_geo) ^ (2 * d)
  let C_real : ℝ := C_loc + C_pin1 + C_pin2 + C_pinM + C_qerr
  refine ⟨C_real, b_real, by dsimp only [C_real, C_loc, C_pin1, C_pin2, C_pinM, C_qerr]; positivity, hb_gt1, ?_⟩
  intro L N _ hL hN hN6 β h q hβb hβpos s' δ' κ' hh_lo hh_hi hq0 hq1 hq_le hN_ge hN_cub hp_le hLA2 hLq
    hBoot_all hEq18 r_h N_ent hr1 h2rh hh_eq hNent1 hNent_le T₀ A₀ φ₀ hTm hAT hAne hφ₀T
  change edgeProb (L := L) (N := N) (hd := bt.hd) β (fun ωe =>
    torusPrescribedTrunc hL bt.hd T₀ A₀ φ₀ N_ent ωe ∧
      ¬ GoodReal hL bt.hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent ωe) ≤
    C_real * β ^ (-((A₀.card : ℝ) * s) - κ)
  change β ^ (1 - δ) / 2 ≤ h at hh_lo
  change h ≤ 2 * β ^ (1 - δ) at hh_hi
  change (N_ent : ℝ) ≤ β ^ (δ / 4) at hNent_le
  have hβ1 : 1 ≤ β := le_trans (le_of_lt hb_gt1) hβb
  -- Verify `4 ≤ h` and `4 * h ≤ β` from `b_real ≤ β`:
  have hβ_1mδ : 8 ≤ β ^ (1 - δ) := by
    have h1 : (8 : ℝ) ^ (1 / (1 - δ)) ≤ β :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hβb)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ 1 - δ by linarith)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8), one_div_mul_cancel (by linarith : (1 - δ) ≠ 0),
      Real.rpow_one] at h2
    exact h2
  have hβ_δ : 8 ≤ β ^ δ := by
    have h1 : (8 : ℝ) ^ (1 / δ) ≤ β :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hβb)
    have h2 := Real.rpow_le_rpow (by positivity) h1 hδ_pos.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8), one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at h2
    exact h2
  have hh4 : 4 ≤ h := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hhpos : 0 < h := by linarith
  have h4h_le_β : 4 * h ≤ β := by
    have hprod : β ^ (1 - δ) * β ^ δ = β := by
      rw [← Real.rpow_add hβpos]; simp
    have h1 : 8 * β ^ (1 - δ) ≤ β := by
      calc 8 * β ^ (1 - δ) = β ^ (1 - δ) * 8 := mul_comm _ _
        _ ≤ β ^ (1 - δ) * β ^ δ := mul_le_mul_of_nonneg_left hβ_δ (Real.rpow_nonneg hβpos.le _)
        _ = β := hprod
    linarith
  have hhβ : h ≤ β := by linarith
  have hAm : A₀.card ≤ m := (Finset.card_le_card hAT).trans hTm
  have hexp := real_bad_exponents hd3 hAm
  -- Set localization scales `H`, `r₁`, `K_N`, `R₁`, `R_h`, `R_lap`, `R_all`:
  let H : ℝ := β ^ (κ / (4 * (d : ℝ)))
  have hH1 : 1 ≤ H := Real.one_le_rpow hβ1 (by positivity)
  have hH_le_β : H ≤ β := by
    have hex1 : κ / (4 * (d : ℝ)) ≤ 1 := by
      have hκ_le : κ ≤ δ / 8 := hexp.2.2.1
      have : κ ≤ 1 := by linarith only [hκ_le, hδ_lt_half]
      rw [div_le_one (by positivity)]; linarith
    exact (Real.rpow_le_rpow_of_exponent_le hβ1 hex1).trans (by simp)
  have hHd : H ^ d = β ^ (κ / 4) := by
    dsimp only [H]; rw [← Real.rpow_natCast, ← Real.rpow_mul hβpos.le]
    congr 1; field_simp [show (d : ℝ) ≠ 0 by positivity]
  have hH2d : H ^ (2 * d) = β ^ (κ / 2) := by
    rw [show 2 * d = d * 2 by ring, pow_mul, hHd, ← Real.rpow_natCast, ← Real.rpow_mul hβpos.le]
    congr 1; push_cast; ring
  have hNent_d : (N_ent : ℝ) ^ d ≤ β ^ ((d : ℝ) * (δ / 4)) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg N_ent) hNent_le d
    rw [← Real.rpow_natCast (β ^ (δ / 4)) d, ← Real.rpow_mul hβpos.le, mul_comm (δ / 4)] at h1
    exact h1
  have hNent_le_β : (N_ent : ℝ) ≤ β := hNent_le.trans
    ((Real.rpow_le_rpow_of_exponent_le hβ1 (show δ / 4 ≤ 1 by linarith only [hδ_lt_half])).trans_eq (Real.rpow_one β))
  let R₁ : ℝ := 8 * (d : ℝ) * H
  let R_h : ℝ := (8 * (d : ℝ) + 1) * Real.sqrt h * H
  let R_lap : ℝ := (8 * (d : ℝ) + 1) * Real.sqrt β * H
  let R_all : ℝ := (N_ent : ℝ) * R_lap
  have hRall1 : 1 ≤ R_all := by
    have h1 : (1 : ℝ) ≤ (N_ent : ℝ) := by exact_mod_cast hNent1
    have h2 : 1 ≤ Real.sqrt β := by simpa using Real.sqrt_le_sqrt hβ1
    have h3 : 1 ≤ R_lap := by
      dsimp only [R_lap]
      have h8d : 1 ≤ 8 * (d : ℝ) + 1 := by linarith only [hdR]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h8d h2) hH1
    exact one_le_mul_of_one_le_of_one_le h1 h3
  have h8dβ_N : 8 * (d : ℝ) * β ≤ (N : ℝ) := le_trans (le_max_left _ _) hN_ge
  let r₁ : ℕ := Nat.floor ((N : ℝ) / β)
  have hNdiv_ge : 8 * (d : ℝ) ≤ (N : ℝ) / β := (le_div_iff₀ hβpos).mpr h8dβ_N
  have hr₁_pos : 1 ≤ r₁ := Nat.le_floor (by linarith)
  have hr₁_le : (r₁ : ℝ) * (β / (N : ℝ)) ≤ 1 := by
    have hf : (r₁ : ℝ) ≤ (N : ℝ) / β := Nat.floor_le (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hf (show 0 ≤ β / (N : ℝ) by positivity)
    have h2 : (N : ℝ) / β * (β / (N : ℝ)) = 1 := by
      field_simp [hβpos.ne', (Nat.cast_pos.mpr hN).ne']
    linarith
  have hr₁_ge_half : (N : ℝ) / (2 * β) ≤ (r₁ : ℝ) := by
    have hlt : (N : ℝ) / β - 1 < (r₁ : ℝ) := Nat.sub_one_lt_floor _
    have hhalf : (N : ℝ) / (2 * β) ≤ (N : ℝ) / β - 1 := by
      have hsub : (N : ℝ) / β - (N : ℝ) / (2 * β) = (N : ℝ) / (2 * β) := by ring
      have hge1 : 1 ≤ (N : ℝ) / (2 * β) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith only [h8dβ_N, hdR, hβpos]
      linarith only [hsub, hge1]
    linarith only [hlt, hhalf]
  let K_N : ℕ := N / r₁ + 1
  have hKN_ge : N ≤ K_N * r₁ := by
    dsimp only [K_N]; rw [mul_comm]; exact le_of_lt (Nat.lt_mul_div_succ N hr₁_pos)
  have hKN_le : ((K_N + 1 : ℕ) : ℝ) ≤ 4 * β := by
    have hdiv : ((N / r₁ : ℕ) : ℝ) ≤ (N : ℝ) / (r₁ : ℝ) := Nat.cast_div_le
    have hNdiv : (N : ℝ) / (r₁ : ℝ) ≤ 2 * β := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hr₁_pos)]
      have h1 := mul_le_mul_of_nonneg_left hr₁_ge_half (show 0 ≤ 2 * β by positivity)
      have h2 : 2 * β * ((N : ℝ) / (2 * β)) = (N : ℝ) := by field_simp [hβpos.ne']
      linarith
    have hcast : ((K_N + 1 : ℕ) : ℝ) = ((N / r₁ : ℕ) : ℝ) + 2 := by dsimp only [K_N]; push_cast; ring
    linarith
  -- Step 1: Bound `edgeProb (¬ LocEvent) ≤ C_loc * β ^ (-|A₀|*s - κ)`:
  have hRN_β : 2 * (Real.sqrt β * H) * β ≤ (N : ℝ) := by
    have hsq : Real.sqrt β ≤ β := (Real.sqrt_le_sqrt (by nlinarith only [hβ1] : β ≤ β ^ 2)).trans
      (by rw [Real.sqrt_sq hβpos.le])
    have h1 : Real.sqrt β * H ≤ β * β := mul_le_mul hsq hH_le_β (by positivity) hβpos.le
    have h2 : 2 * (Real.sqrt β * H) * β ≤ 2 * (β * β) * β :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hβpos.le
    have h16 : 2 * β ^ 3 ≤ 16 * (d : ℝ) * β ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith only [hdR]) (by positivity)
    linarith only [h2, hN_cub, h16, show 2 * (β * β) * β = 2 * β ^ 3 by ring]
  have hRN_h : 2 * (Real.sqrt h * H) * β ≤ (N : ℝ) := by
    have hsq : Real.sqrt h ≤ Real.sqrt β := Real.sqrt_le_sqrt hhβ
    have h1 : Real.sqrt h * H ≤ Real.sqrt β * H := mul_le_mul_of_nonneg_right hsq (by positivity)
    have h2 : 2 * (Real.sqrt h * H) * β ≤ 2 * (Real.sqrt β * H) * β :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hβpos.le
    exact h2.trans hRN_β
  have hLoc_tail : edgeProb (L := L) (N := N) (hd := bt.hd) β
      (fun ωe => ¬ LocEvent hL bt.hd hN T₀ r_h r₁ K_N h2rh β h H R_all ωe) ≤
      C_loc * β ^ (-((A₀.card : ℝ) * s) - κ) := by
    have h0 := edgeProb_not_LocEvent_le (K_N := K_N) hL bt.hd hN hβ1 hh1 hH1 hRall1 T₀ hr1 h2rh hr₁_pos hr₁_le hh_eq hRN_β hRN_h
    have hRall_le : 6 * R_all ≤ K_geo * β ^ 3 := by
      have hsq : Real.sqrt β ≤ β := (Real.sqrt_le_sqrt (by nlinarith only [hβ1] : β ≤ β ^ 2)).trans
        (by rw [Real.sqrt_sq hβpos.le])
      have hprod : (N_ent : ℝ) * Real.sqrt β * H ≤ β ^ 3 := by
        have h1 : (N_ent : ℝ) * Real.sqrt β ≤ β * β := mul_le_mul hNent_le_β hsq (Real.sqrt_nonneg _) hβpos.le
        have h2 : ((N_ent : ℝ) * Real.sqrt β) * H ≤ (β * β) * β :=
          mul_le_mul h1 hH_le_β (by positivity) (by positivity)
        linarith only [h2, show (β * β) * β = β ^ 3 by ring]
      dsimp only [R_all, R_lap, K_geo]
      have h67 : 6 * (8 * (d : ℝ) + 1) ≤ 7 * (8 * (d : ℝ) + 1) := by linarith only [hdR]
      calc 6 * ((N_ent : ℝ) * ((8 * (d : ℝ) + 1) * Real.sqrt β * H))
          = 6 * (8 * (d : ℝ) + 1) * ((N_ent : ℝ) * Real.sqrt β * H) := by ring
        _ ≤ 7 * (8 * (d : ℝ) + 1) * β ^ 3 := mul_le_mul h67 hprod (by positivity) (by positivity)
    have hpow_Rall : (6 * R_all) ^ d ≤ K_geo ^ d * β ^ (3 * (d : ℝ)) := by
      calc (6 * R_all) ^ d ≤ (K_geo * β ^ 3) ^ d := pow_le_pow_left₀ (by positivity) hRall_le d
        _ = K_geo ^ d * (β ^ 3) ^ d := mul_pow _ _ _
        _ = K_geo ^ d * β ^ (3 * (d : ℝ)) := by
            rw [← pow_mul, ← Real.rpow_natCast β (3 * d), show ((3 * d : ℕ) : ℝ) = 3 * (d : ℝ) by push_cast; ring]
    have hexp_b := hExp_decay β hβ1
    have hexp_eq : -H / (8 * (d : ℝ)) = -(1 / (8 * (d : ℝ))) * β ^ (κ / (4 * (d : ℝ))) := by
      dsimp only [H]; ring
    rw [hexp_eq] at h0
    have hTmR : (T₀.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hTm
    have hβ_exp : β ^ (3 * (d : ℝ) + 1) * β ^ (-P_loc) ≤ β ^ (-((A₀.card : ℝ) * s) - κ) := by
      rw [← Real.rpow_add hβpos]
      apply Real.rpow_le_rpow_of_exponent_le hβ1
      have h7 := hexp.2.2.2.2.2.2.2.1
      dsimp only [P_loc, s, δ, κ] at h7 ⊢
      linarith only [h7]
    refine h0.trans ?_
    calc 10 * (d : ℝ) * Real.exp 1 * ((K_N + 1 : ℕ) : ℝ) * (T₀.card : ℝ) * (6 * R_all) ^ d *
            Real.exp (-(1 / (8 * (d : ℝ))) * β ^ (κ / (4 * (d : ℝ))))
        ≤ 10 * (d : ℝ) * Real.exp 1 * (4 * β) * (m : ℝ) * (K_geo ^ d * β ^ (3 * (d : ℝ))) *
            (C_exp * β ^ (-P_loc)) := by
          have hA : ((K_N + 1 : ℕ) : ℝ) * (T₀.card : ℝ) ≤ (4 * β) * (m : ℝ) :=
            mul_le_mul hKN_le hTmR (Nat.cast_nonneg _) (by positivity)
          have hB : ((K_N + 1 : ℕ) : ℝ) * (T₀.card : ℝ) * (6 * R_all) ^ d ≤
              (4 * β) * (m : ℝ) * (K_geo ^ d * β ^ (3 * (d : ℝ))) :=
            mul_le_mul hA hpow_Rall (by positivity) (by positivity)
          have hC := mul_le_mul hB hexp_b (Real.exp_pos _).le (by positivity)
          have hD := mul_le_mul_of_nonneg_left hC (show 0 ≤ 10 * (d : ℝ) * Real.exp 1 by positivity)
          linarith only [hD]
      _ = C_loc * (β ^ (3 * (d : ℝ) + 1) * β ^ (-P_loc)) := by
          have hβp : β * β ^ (3 * (d : ℝ)) = β ^ (3 * (d : ℝ) + 1) := by
            rw [show β * β ^ (3 * (d : ℝ)) = β ^ (1 : ℝ) * β ^ (3 * (d : ℝ)) by rw [Real.rpow_one],
              ← Real.rpow_add hβpos, add_comm]
          dsimp only [C_loc]; rw [← hβp]; ring
      _ ≤ C_loc * β ^ (-((A₀.card : ℝ) * s) - κ) :=
          mul_le_mul_of_nonneg_left hβ_exp (by dsimp only [C_loc]; positivity)
  -- Define the 3 pin-hitting edge events `E_pin1`, `E_pin2`, `E_pinM`:
  let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos bt.hd hN⟩
  let S1 : Finset (Tor d L) := nbhdT T₀ (2 * R_h + 1) \ T₀
  let S2_out : Finset (Tor d L) := nbhdT T₀ R_all \ T₀
  let S2_in : Tor d L → Finset (Tor d L) := fun z₁ => (ballT z₁ (2 * R_h + 1) \ T₀).erase z₁
  let goodL : Finset ℕ := (Finset.range (K_N + 1)).filter (fun ℓ =>
    2 ≤ ℓ * r₁ ∧ 2 ≤ N - ℓ * r₁ ∧
    h / 2 ≤ ((ℓ * r₁ : ℕ) : ℝ) * β / (N : ℝ) ∧
    h / 2 ≤ ((N - ℓ * r₁ : ℕ) : ℝ) * β / (N : ℝ))
  let SM_out : Finset (Tor d L) := nbhdT T₀ (2 * R_all)
  let SM_in : Tor d L → Finset (Tor d L) := fun z₁ => (ballT z₁ (2 * R₁ + 1)).erase z₁
  let PinSeam : Finset (Tor d L) → EdgeCfg d L N bt.hd → Prop := fun F₀ ωe =>
    ∃ S_vis : Finset (Tor d L), S_vis.card ≤ N_ent ∧
      ∀ ωs : Tor d L → Bool, (∀ u ∈ S_vis, ωs u = false) →
        ∀ v ∈ testPins s₀ (A₀ ∪ F₀),
          nextPinV hL bt.hd hN (softPins d L N ∪ testPins s₀ (T₀ ∪ F₀)) (mkSwCfg ωe ωs) v ∈
            testPins s₀ (T₀ ∪ F₀)
  let PinInter : ℕ → Tor d L → Tor d L → EdgeCfg d L N bt.hd → Prop := fun ℓ z₁ z₂ ωe =>
    ∃ (hrt : ℓ * r₁ < N),
      let s_t : Fin (numLayers d N) := ⟨2 * d * (ℓ * r₁), by
        unfold numLayers; exact Nat.mul_lt_mul_of_pos_left hrt (by positivity)⟩
      let F₀ : Finset (Tor d L) := {z₁, z₂}
      ∃ S_vis : Finset (Tor d L), S_vis.card ≤ N_ent ∧
        ∀ ωs : Tor d L → Bool, (∀ u ∈ S_vis, ωs u = false) →
          ∀ v ∈ testPins s₀ A₀ ∪ testPins s_t F₀,
            nextPinV hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀ ∪ testPins s_t F₀) (mkSwCfg ωe ωs) v ∈
              testPins s₀ T₀ ∪ testPins s_t F₀
  -- Step 2: Deterministic inclusion `(trunc ∧ ¬ GoodReal ∧ Loc) → E_pin1 ∨ E_pin2 ∨ E_pinM`:
  have hdet_incl : ∀ ωe : EdgeCfg d L N bt.hd,
      torusPrescribedTrunc hL bt.hd T₀ A₀ φ₀ N_ent ωe →
      ¬ GoodReal hL bt.hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent ωe →
      LocEvent hL bt.hd hN T₀ r_h r₁ K_N h2rh β h H R_all ωe →
      (∃ z ∈ S1, PinSeam {z} ωe) ∨
      (∃ z₁ ∈ S2_out, ∃ z₂ ∈ S2_in z₁, PinSeam {z₁, z₂} ωe) ∨
      (∃ ℓ ∈ goodL, ∃ z₁ ∈ SM_out, ∃ z₂ ∈ SM_in z₁, PinInter ℓ z₁ z₂ ωe) := by
    intro ωe htrunc hbad hLoc
    obtain ⟨j, hj, hwit, hcases⟩ := badReal_implies_two_strand_mate hL bt.hd hN hr1 h2rh hAT N_ent htrunc hbad
    have hj_le : ∀ a : ↥A₀, j a ≤ N_ent := fun a => ((mem_lapTuples.mp hj).1 a).2
    obtain ⟨hseam, hbandL, hbandR, hpart4⟩ :=
      LocEvent_drift_bounds hL bt.hd hN hAT hr1 h2rh hr₁_pos hKN_ge hβ1 hh1 hhβ hH1 hLoc
    obtain ⟨S_vis, hS_card, hS_hits⟩ := witness_soft_false_hits hL bt.hd hN hAT hφ₀T hj hwit
    have hmate_rho : ∀ (s : Fin (numLayers d N)) (u : Tor d L), rhoT (mate (layerM bt.hd s) u) u ≤ 1 :=
      fun s u => rhoT_mate_le_one (layerM bt.hd s) u
    rcases hcases with ⟨a₁, a₂, k₁, k₂, s_l, hk₁, hk₂, hne, hk₁1, hsL, hmate⟩ |
                       ⟨a₁, a₂, k₁, k₂, s_l, hk₁, hk₂, hne, hk₁lt, hsR, hmate⟩ |
                       ⟨a₁, a₂, k₁, k₂, s_l, hk₁, hk₂, hne, hsM1, hsM2, hmate⟩
    · -- Band L:
      have hd1 := hbandL a₁.1 a₁.2 k₁ (lt_of_lt_of_le hk₁ (hj_le a₁)) s_l hsL
      have hd2 := hbandL a₂.1 a₂.2 k₂ (lt_of_lt_of_le hk₂ (hj_le a₂)) s_l hsL
      have hdist_seams : rhoT (seamStart hL bt.hd ωe a₁.1 k₁) (seamStart hL bt.hd ωe a₂.1 k₂) ≤ 2 * R_h + 1 := by
        have ht1 := rhoT_tri (seamStart hL bt.hd ωe a₁.1 k₁) (strandPos hL bt.hd ωe a₁.1 k₁ s_l.val (le_of_lt s_l.isLt))
          (strandPos hL bt.hd ωe a₂.1 k₂ s_l.val (le_of_lt s_l.isLt))
        have ht2 := rhoT_tri (seamStart hL bt.hd ωe a₁.1 k₁) (strandPos hL bt.hd ωe a₂.1 k₂ s_l.val (le_of_lt s_l.isLt))
          (seamStart hL bt.hd ωe a₂.1 k₂)
        have hmid : rhoT (strandPos hL bt.hd ωe a₁.1 k₁ s_l.val (le_of_lt s_l.isLt))
            (strandPos hL bt.hd ωe a₂.1 k₂ s_l.val (le_of_lt s_l.isLt)) ≤ 1 := by
          rw [hmate, rhoT_symm]; exact hmate_rho s_l _
        rw [rhoT_symm (seamStart hL bt.hd ωe a₁.1 k₁) (strandPos hL bt.hd ωe a₁.1 k₁ s_l.val _)] at ht1
        dsimp only [R_h]; linarith only [ht1, ht2, hd1, hd2, hmid]
      have hz1_notT : seamStart hL bt.hd ωe a₁.1 k₁ ∉ T₀ := (hwit a₁).2.2 k₁ (by omega) hk₁
      by_cases hk20 : k₂ = 0
      · left
        refine ⟨seamStart hL bt.hd ωe a₁.1 k₁, Finset.mem_sdiff.mpr ⟨mem_nbhdT.mpr ⟨a₂.1, hAT a₂.2, by
          rwa [hk20] at hdist_seams⟩, hz1_notT⟩, S_vis, hS_card, ?_⟩
        intro ωs hωs v hv
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        rcases Finset.mem_union.mp hx with hxA | hxF
        · exact (hS_hits ωs hωs).1 {seamStart hL bt.hd ωe a₁.1 k₁} ⟨x, hxA⟩
        · rw [Finset.mem_singleton.mp hxF]
          exact (hS_hits ωs hωs).2.1 {seamStart hL bt.hd ωe a₁.1 k₁} a₁ k₁ hk₁1 hk₁ (Finset.mem_singleton_self _)
      · right; left
        have hk21 : 1 ≤ k₂ := by omega
        have hz2_notT : seamStart hL bt.hd ωe a₂.1 k₂ ∉ T₀ := (hwit a₂).2.2 k₂ (by omega) hk₂
        have hz_ne : seamStart hL bt.hd ωe a₂.1 k₂ ≠ seamStart hL bt.hd ωe a₁.1 k₁ :=
          (seamStart_ne_of_ne hL bt.hd hAT hwit hk₁ hk₂ hne).symm
        have hz1_mem : seamStart hL bt.hd ωe a₁.1 k₁ ∈ S2_out :=
          Finset.mem_sdiff.mpr ⟨(hseam a₁.1 a₁.2 k₁ (le_trans (le_of_lt hk₁) (hj_le a₁))).2, hz1_notT⟩
        have hz2_mem : seamStart hL bt.hd ωe a₂.1 k₂ ∈ S2_in (seamStart hL bt.hd ωe a₁.1 k₁) :=
          Finset.mem_erase.mpr ⟨hz_ne, Finset.mem_sdiff.mpr ⟨mem_ballT.mpr (by rw [rhoT_symm]; exact hdist_seams), hz2_notT⟩⟩
        refine ⟨seamStart hL bt.hd ωe a₁.1 k₁, hz1_mem, seamStart hL bt.hd ωe a₂.1 k₂, hz2_mem, S_vis, hS_card, ?_⟩
        intro ωs hωs v hv
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        rcases Finset.mem_union.mp hx with hxA | hxF
        · exact (hS_hits ωs hωs).1 {seamStart hL bt.hd ωe a₁.1 k₁, seamStart hL bt.hd ωe a₂.1 k₂} ⟨x, hxA⟩
        · rcases Finset.mem_insert.mp hxF with rfl | hxF2
          · exact (hS_hits ωs hωs).2.1 _ a₁ k₁ hk₁1 hk₁ (Finset.mem_insert_self _ _)
          · rw [Finset.mem_singleton.mp hxF2]
            exact (hS_hits ωs hωs).2.1 _ a₂ k₂ hk21 hk₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · -- Band R:
      have hd1 := hbandR a₁.1 a₁.2 k₁ (lt_of_lt_of_le hk₁ (hj_le a₁)) s_l hsR
      have hd2 := hbandR a₂.1 a₂.2 k₂ (lt_of_lt_of_le hk₂ (hj_le a₂)) s_l hsR
      have hdist_seams : rhoT (seamStart hL bt.hd ωe a₁.1 (k₁ + 1)) (seamStart hL bt.hd ωe a₂.1 (k₂ + 1)) ≤ 2 * R_h + 1 := by
        have ht1 := rhoT_tri (seamStart hL bt.hd ωe a₁.1 (k₁ + 1)) (strandPos hL bt.hd ωe a₁.1 k₁ s_l.val (le_of_lt s_l.isLt))
          (strandPos hL bt.hd ωe a₂.1 k₂ s_l.val (le_of_lt s_l.isLt))
        have ht2 := rhoT_tri (seamStart hL bt.hd ωe a₁.1 (k₁ + 1)) (strandPos hL bt.hd ωe a₂.1 k₂ s_l.val (le_of_lt s_l.isLt))
          (seamStart hL bt.hd ωe a₂.1 (k₂ + 1))
        have hmid : rhoT (strandPos hL bt.hd ωe a₁.1 k₁ s_l.val (le_of_lt s_l.isLt))
            (strandPos hL bt.hd ωe a₂.1 k₂ s_l.val (le_of_lt s_l.isLt)) ≤ 1 := by
          rw [hmate, rhoT_symm]; exact hmate_rho s_l _
        rw [rhoT_symm (seamStart hL bt.hd ωe a₁.1 (k₁ + 1)) (strandPos hL bt.hd ωe a₁.1 k₁ s_l.val _)] at ht1
        dsimp only [R_h]; linarith only [ht1, ht2, hd1, hd2, hmid]
      have hz1_notT : seamStart hL bt.hd ωe a₁.1 (k₁ + 1) ∉ T₀ := (hwit a₁).2.2 (k₁ + 1) (by omega) hk₁lt
      by_cases hk2last : k₂ + 1 = j a₂
      · left
        have hu2_eq : seamStart hL bt.hd ωe a₂.1 (k₂ + 1) = φ₀ a₂.1 := by
          rw [hk2last]; exact (hwit a₂).2.1
        refine ⟨seamStart hL bt.hd ωe a₁.1 (k₁ + 1), Finset.mem_sdiff.mpr ⟨mem_nbhdT.mpr ⟨φ₀ a₂.1, hφ₀T a₂.1 a₂.2, by
          rwa [hu2_eq] at hdist_seams⟩, hz1_notT⟩, S_vis, hS_card, ?_⟩
        intro ωs hωs v hv
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        rcases Finset.mem_union.mp hx with hxA | hxF
        · exact (hS_hits ωs hωs).1 {seamStart hL bt.hd ωe a₁.1 (k₁ + 1)} ⟨x, hxA⟩
        · rw [Finset.mem_singleton.mp hxF]
          exact (hS_hits ωs hωs).2.1 {seamStart hL bt.hd ωe a₁.1 (k₁ + 1)} a₁ (k₁ + 1) (by omega) hk₁lt
            (Finset.mem_singleton_self _)
      · right; left
        have hk2lt : k₂ + 1 < j a₂ := by omega
        have hz2_notT : seamStart hL bt.hd ωe a₂.1 (k₂ + 1) ∉ T₀ := (hwit a₂).2.2 (k₂ + 1) (by omega) hk2lt
        have hz_ne : seamStart hL bt.hd ωe a₂.1 (k₂ + 1) ≠ seamStart hL bt.hd ωe a₁.1 (k₁ + 1) :=
          (seamStart_succ_ne_of_ne hL bt.hd hAT hwit hk₁ hk₂ hne).symm
        have hz1_mem : seamStart hL bt.hd ωe a₁.1 (k₁ + 1) ∈ S2_out :=
          Finset.mem_sdiff.mpr ⟨(hseam a₁.1 a₁.2 (k₁ + 1) (le_trans (le_of_lt hk₁lt) (hj_le a₁))).2, hz1_notT⟩
        have hz2_mem : seamStart hL bt.hd ωe a₂.1 (k₂ + 1) ∈ S2_in (seamStart hL bt.hd ωe a₁.1 (k₁ + 1)) :=
          Finset.mem_erase.mpr ⟨hz_ne, Finset.mem_sdiff.mpr ⟨mem_ballT.mpr (by rw [rhoT_symm]; exact hdist_seams), hz2_notT⟩⟩
        refine ⟨seamStart hL bt.hd ωe a₁.1 (k₁ + 1), hz1_mem, seamStart hL bt.hd ωe a₂.1 (k₂ + 1), hz2_mem, S_vis, hS_card, ?_⟩
        intro ωs hωs v hv
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        rcases Finset.mem_union.mp hx with hxA | hxF
        · exact (hS_hits ωs hωs).1 _ ⟨x, hxA⟩
        · rcases Finset.mem_insert.mp hxF with rfl | hxF2
          · exact (hS_hits ωs hωs).2.1 _ a₁ (k₁ + 1) (by omega) hk₁lt (Finset.mem_insert_self _ _)
          · rw [Finset.mem_singleton.mp hxF2]
            exact (hS_hits ωs hωs).2.1 _ a₂ (k₂ + 1) (by omega) hk2lt (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · -- Band M:
      right; right
      set ℓ := (s_l.val / (2 * d)) / r₁
      set r_t := ℓ * r₁
      obtain ⟨hℓ_le, hsℓ_le, hz1_mem, hd1⟩ := hpart4 a₁.1 a₁.2 k₁ (lt_of_lt_of_le hk₁ (hj_le a₁)) s_l
      obtain ⟨_, _, _, hd2⟩ := hpart4 a₂.1 a₂.2 k₂ (lt_of_lt_of_le hk₂ (hj_le a₂)) s_l
      have hsr_ge : r_h ≤ s_l.val / (2 * d) :=
        (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * d)).mpr (by rw [mul_comm]; exact hsM1)
      have hsr_lt : s_l.val / (2 * d) < N - r_h := Nat.div_lt_of_lt_mul hsM2
      have hrt_le_sr : r_t ≤ s_l.val / (2 * d) := Nat.div_mul_le_self _ _
      have hrt_ltN : r_t < N := by omega
      have hrt_ge_sub : r_h < r_t + r₁ := by
        set q_sr := s_l.val / (2 * d)
        have hlt := Nat.lt_mul_div_succ q_sr hr₁_pos
        have h1 : r₁ * (q_sr / r₁ + 1) = q_sr / r₁ * r₁ + r₁ := by ring
        have hrt_eq : r_t = q_sr / r₁ * r₁ := rfl
        omega
      have hfwd_ge : h / 2 ≤ (r_t : ℝ) * β / (N : ℝ) := by
        have h1 : (r_h : ℝ) ≤ (r_t : ℝ) + (r₁ : ℝ) := by exact_mod_cast (le_of_lt hrt_ge_sub)
        have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ β / (N : ℝ) by positivity)
        rw [← hh_eq, add_mul] at h2
        have h3 : (r_t : ℝ) * (β / (N : ℝ)) = (r_t : ℝ) * β / (N : ℝ) := by ring
        linarith only [h2, h3, hr₁_le, hh4]
      have hbwd_ge : h / 2 ≤ ((N - r_t : ℕ) : ℝ) * β / (N : ℝ) := by
        have h1 : r_h ≤ N - r_t := by omega
        have h2 : (r_h : ℝ) ≤ ((N - r_t : ℕ) : ℝ) := by exact_mod_cast h1
        have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ β / (N : ℝ) by positivity)
        rw [← hh_eq] at h3
        have h4 : ((N - r_t : ℕ) : ℝ) * (β / (N : ℝ)) = ((N - r_t : ℕ) : ℝ) * β / (N : ℝ) := by ring
        linarith only [h3, h4, hhpos]
      have hrt_ge2 : 2 ≤ r_t := by
        have h1 : 2 ≤ (r_t : ℝ) * β / (N : ℝ) := by linarith only [hfwd_ge, hh4]
        have h2 : 2 * (N : ℝ) ≤ (r_t : ℝ) * β := (le_div_iff₀ (Nat.cast_pos.mpr hN)).mp h1
        have h3 : 2 * (8 * (d : ℝ) * β) ≤ (r_t : ℝ) * β := by linarith only [h2, h8dβ_N]
        have h4 : 16 * (d : ℝ) ≤ (r_t : ℝ) := le_of_mul_le_mul_right (by linarith only [h3]) hβpos
        have : (2 : ℝ) ≤ (r_t : ℝ) := by linarith only [h4, hdR]
        exact_mod_cast this
      have hNrt_ge2 : 2 ≤ N - r_t := by
        have h1 : 2 ≤ ((N - r_t : ℕ) : ℝ) * β / (N : ℝ) := by linarith only [hbwd_ge, hh4]
        have h2 : 2 * (N : ℝ) ≤ ((N - r_t : ℕ) : ℝ) * β := (le_div_iff₀ (Nat.cast_pos.mpr hN)).mp h1
        have h3 : 2 * (8 * (d : ℝ) * β) ≤ ((N - r_t : ℕ) : ℝ) * β := by linarith only [h2, h8dβ_N]
        have h4 : 16 * (d : ℝ) ≤ ((N - r_t : ℕ) : ℝ) := le_of_mul_le_mul_right (by linarith only [h3]) hβpos
        have : (2 : ℝ) ≤ ((N - r_t : ℕ) : ℝ) := by linarith only [h4, hdR]
        exact_mod_cast this
      have hℓ_mem : ℓ ∈ goodL := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hrt_ge2, hNrt_ge2, hfwd_ge, hbwd_ge⟩
      let s_t : Fin (numLayers d N) := ⟨2 * d * r_t, by
        unfold numLayers; exact Nat.mul_lt_mul_of_pos_left hrt_ltN (by positivity)⟩
      let z₁ := strandPos hL bt.hd ωe a₁.1 k₁ (2 * d * r_t) (le_of_lt s_t.isLt)
      let z₂ := strandPos hL bt.hd ωe a₂.1 k₂ (2 * d * r_t) (le_of_lt s_t.isLt)
      have hz_ne : z₂ ≠ z₁ := (strandPos_ne_of_ne hL bt.hd hAT hwit hk₁ hk₂ hne _ (le_of_lt s_t.isLt)).symm
      have hz_dist : rhoT z₂ z₁ ≤ 2 * R₁ + 1 := by
        have ht1 := rhoT_tri z₂ (strandPos hL bt.hd ωe a₂.1 k₂ s_l.val (le_of_lt s_l.isLt))
          (strandPos hL bt.hd ωe a₁.1 k₁ s_l.val (le_of_lt s_l.isLt))
        have ht2 := rhoT_tri z₂ (strandPos hL bt.hd ωe a₁.1 k₁ s_l.val (le_of_lt s_l.isLt)) z₁
        have hmid : rhoT (strandPos hL bt.hd ωe a₂.1 k₂ s_l.val (le_of_lt s_l.isLt))
            (strandPos hL bt.hd ωe a₁.1 k₁ s_l.val (le_of_lt s_l.isLt)) ≤ 1 := by
          rw [hmate]; exact hmate_rho s_l _
        rw [rhoT_symm z₂ (strandPos hL bt.hd ωe a₂.1 k₂ s_l.val _)] at ht1
        dsimp only [R₁]; linarith only [ht1, ht2, hd1, hd2, hmid]
      refine ⟨ℓ, hℓ_mem, z₁, hz1_mem, z₂, Finset.mem_erase.mpr ⟨hz_ne, mem_ballT.mpr hz_dist⟩,
        hrt_ltN, S_vis, hS_card, ?_⟩
      intro ωs hωs v hv
      have hmid_h := (hS_hits ωs hωs).2.2 r_t hrt_ltN {z₁, z₂}
      have hP_eq : softPins d L N ∪ testPins s₀ T₀ ∪ testPins s_t {z₁, z₂} =
          softPins d L N ∪ (testPins s₀ T₀ ∪ testPins s_t {z₁, z₂}) := Finset.union_assoc _ _ _
      rw [hP_eq]
      rcases Finset.mem_union.mp hv with hv0 | hvt
      · rcases Finset.mem_image.mp hv0 with ⟨a, ha, rfl⟩
        exact hmid_h.1 ⟨a, ha⟩
      · rcases Finset.mem_image.mp hvt with ⟨z, hz, rfl⟩
        rcases Finset.mem_insert.mp hz with rfl | hz2
        · exact hmid_h.2 a₁ k₁ hk₁ (Finset.mem_insert_self _ _)
        · rw [Finset.mem_singleton.mp hz2]
          exact hmid_h.2 a₂ k₂ hk₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  -- Step 3: Bound the 3 union-bounded pin events using `edgeProb_le_cfgProb_add` + `(D5)`:
  have hq_Nent_le : (N_ent : ℝ) * q ≤ β ^ (-((A₀.card : ℝ) * s) - κ - (6 * (d : ℝ) + 1)) := by
    have h1 : (N_ent : ℝ) * q ≤ β * β ^ (-(((m + 7 : ℕ) * d + 4 : ℕ) : ℝ)) :=
      mul_le_mul hNent_le_β hq_le hq0.le hβpos.le
    refine h1.trans ?_
    rw [show β * β ^ (-(((m + 7 : ℕ) * d + 4 : ℕ) : ℝ)) =
        β ^ (1 : ℝ) * β ^ (-(((m + 7 : ℕ) * d + 4 : ℕ) : ℝ)) by rw [Real.rpow_one],
      ← Real.rpow_add hβpos]
    apply Real.rpow_le_rpow_of_exponent_le hβ1
    have hcast : (((m + 7 : ℕ) * d + 4 : ℕ) : ℝ) = ((m : ℝ) + 7) * (d : ℝ) + 4 := by push_cast; ring
    rw [hcast]
    have h5 := hexp.2.2.2.2.2.2.2.2
    dsimp only [s, δ, κ]
    linarith only [h5, hdR]
  have hEq18_any : ∀ (hβp : 0 < β) (P : Finset (VNet d L N)) (_hSoft : softPins d L N ⊆ P)
      (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (_hTest : testPins s₀ T₀ ⊆ P)
      (hT₀ : T₀.Nonempty),
      cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
        ipT (UextP hL bt.hd hN β q P s₀ ω *ᵥ etaT T₀)
          (mkKilledDataP hL bt.hd hN hβp hq0 hq1 P s₀ T₀ hT₀ ω).f) / (T₀.card : ℝ) +
      cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
        dirichletTP hL bt.hd hN β q P s₀ ω
          ((mkKilledDataP hL bt.hd hN hβp hq0 hq1 P s₀ T₀ hT₀ ω).f - etaT T₀)) / (2 * (T₀.card : ℝ)) ≤
      C₁ * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2) := by
    intro hβp P hS s₀' T₀' hT hTne
    exact eq18_change_hβ (hβ₁ := hβpos) (hβ₂ := hβpos) (hβ₃ := hβp)
      hL bt.hd hN P s₀' T₀' hTne (hEq18 P hS s₀' T₀' hT hTne)
  -- Helper for ball-radius bounds:
  have hRh_bd : 3 * (2 * R_h + 1) ≤ K_geo * Real.sqrt h * H := by
    have hsq1 : 1 ≤ Real.sqrt h := by simpa using Real.sqrt_le_sqrt hh1
    have hsqH : 1 ≤ Real.sqrt h * H := one_le_mul_of_one_le_of_one_le hsq1 hH1
    have h3le : 3 ≤ (8 * (d : ℝ) + 1) * (Real.sqrt h * H) := by
      have : (3 : ℝ) ≤ 8 * (d : ℝ) + 1 := by linarith only [hdR]
      nlinarith only [this, hsqH]
    dsimp only [R_h, K_geo]; linarith only [h3le]
  have hRall_bd : 3 * R_all ≤ K_geo * (N_ent : ℝ) * Real.sqrt β * H := by
    have hnn : 0 ≤ (8 * (d : ℝ) + 1) * ((N_ent : ℝ) * Real.sqrt β * H) := by positivity
    dsimp only [R_all, R_lap, K_geo]; linarith only [hnn]
  have h2Rall_bd : 3 * (2 * R_all) ≤ 2 * K_geo * (N_ent : ℝ) * Real.sqrt β * H := by
    have hnn : 0 ≤ (8 * (d : ℝ) + 1) * ((N_ent : ℝ) * Real.sqrt β * H) := by positivity
    dsimp only [R_all, R_lap, K_geo]; linarith only [hnn]
  have hR1_bd : 3 * (2 * R₁ + 1) ≤ 2 * K_geo * H := by
    dsimp only [R₁, K_geo]; nlinarith only [hdR, hH1]
  have hsqrtβ_pow : (Real.sqrt β) ^ d = β ^ s := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβpos.le]
    dsimp only [s]; congr 1; ring
  have hsqrth_pow : (Real.sqrt h) ^ d = h ^ s := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hhpos.le]
    dsimp only [s]; congr 1; ring
  have hh_pow_le : h ^ s ≤ (2 : ℝ) ^ s * β ^ ((1 - δ) * s) := by
    calc h ^ s ≤ (2 * β ^ (1 - δ)) ^ s := Real.rpow_le_rpow hhpos.le hh_hi (by dsimp only [s]; positivity)
      _ = (2 : ℝ) ^ s * (β ^ (1 - δ)) ^ s := Real.mul_rpow (by norm_num) (Real.rpow_nonneg hβpos.le _)
      _ = (2 : ℝ) ^ s * β ^ ((1 - δ) * s) := by rw [← Real.rpow_mul hβpos.le]
  have hh_neg_pow_le : h ^ (-(((A₀.card : ℝ) + 2) * s)) ≤
      (2 : ℝ) ^ (((m : ℝ) + 2) * s) * β ^ (-(1 - δ) * (((A₀.card : ℝ) + 2) * s)) := by
    have hneg_exp : -(((A₀.card : ℝ) + 2) * s) ≤ 0 := neg_nonpos.mpr (by dsimp only [s]; positivity)
    calc h ^ (-(((A₀.card : ℝ) + 2) * s))
        ≤ (β ^ (1 - δ) / 2) ^ (-(((A₀.card : ℝ) + 2) * s)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hh_lo hneg_exp
      _ = (2 : ℝ) ^ (((A₀.card : ℝ) + 2) * s) * β ^ (-(1 - δ) * (((A₀.card : ℝ) + 2) * s)) := by
          rw [Real.div_rpow (Real.rpow_nonneg hβpos.le _) (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
              ← Real.rpow_mul hβpos.le, mul_comm]; congr 2; ring
      _ ≤ (2 : ℝ) ^ (((m : ℝ) + 2) * s) * β ^ (-(1 - δ) * (((A₀.card : ℝ) + 2) * s)) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              have hAmR : (A₀.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hAm
              exact mul_le_mul_of_nonneg_right (by linarith only [hAmR]) (by dsimp only [s]; positivity)))
            (Real.rpow_nonneg hβpos.le _)
  -- Pin Bound 1 (L1 + R1):
  have hS1_card : (S1.card : ℝ) ≤ (m : ℝ) * (K_geo * Real.sqrt h * H) ^ d := by
    have h1 : (S1.card : ℝ) ≤ ((nbhdT T₀ (2 * R_h + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have h2 := nbhdT_card_le T₀ (R := 2 * R_h + 1) (by
      have hnn : 0 ≤ (8 * (d : ℝ) + 1) * Real.sqrt h * H := by positivity
      dsimp only [R_h]; linarith only [hnn])
    have h3 : (3 * (2 * R_h + 1)) ^ d ≤ (K_geo * Real.sqrt h * H) ^ d :=
      pow_le_pow_left₀ (by dsimp only [R_h]; positivity) hRh_bd d
    exact h1.trans (h2.trans (mul_le_mul (by exact_mod_cast hTm) h3 (by positivity) (by positivity)))
  have hPin1_bd : edgeProb (L := L) (N := N) (hd := bt.hd) β (fun ωe => ∃ z ∈ S1, PinSeam {z} ωe) ≤
      (C_pin1 + (m : ℝ) * K_geo ^ d) * β ^ (-((A₀.card : ℝ) * s) - κ) := by
    refine (edgeProb_biUnion_le hβpos hN S1 _).trans ?_
    have hsingle : ∀ z ∈ S1, edgeProb (L := L) (N := N) (hd := bt.hd) β (PinSeam {z}) ≤
        M_same * β ^ (-(((A₀.card : ℝ) + 1) * s)) + (N_ent : ℝ) * q := by
      intro z hz
      have hzNot : z ∉ T₀ := (Finset.mem_sdiff.mp hz).2
      have htr := edgeProb_le_cfgProb_add hβpos hN hq0.le hq1.le N_ent (PinSeam {z})
        (fun ω => ∀ v ∈ testPins s₀ (A₀ ∪ {z}),
          nextPinV hL bt.hd hN (softPins d L N ∪ testPins s₀ (T₀ ∪ {z})) ω v ∈ testPins s₀ (T₀ ∪ {z}))
        (fun _ h => h)
      have hd5 := same_slice_new_pins_D5 hL bt.hd hN hβpos hq0 hq1 hC₁
        (hEq18_any hβpos) m s₀ T₀ A₀ {z}
        hTm hAT hAne (by simp) (Finset.disjoint_singleton_left.mpr hzNot)
      dsimp only at hd5
      simp only [Finset.card_singleton, Nat.cast_one] at hd5
      exact htr.trans (add_le_add ((cfgProb_congr_iff (fun _ => Iff.rfl)).trans_le hd5) le_rfl)
    calc ∑ z ∈ S1, edgeProb (L := L) (N := N) (hd := bt.hd) β (PinSeam {z})
        ≤ ∑ _z ∈ S1, (M_same * β ^ (-(((A₀.card : ℝ) + 1) * s)) + (N_ent : ℝ) * q) :=
          Finset.sum_le_sum hsingle
      _ = (S1.card : ℝ) * (M_same * β ^ (-(((A₀.card : ℝ) + 1) * s)) + (N_ent : ℝ) * q) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m : ℝ) * (K_geo * Real.sqrt h * H) ^ d) *
            (M_same * β ^ (-(((A₀.card : ℝ) + 1) * s)) + (N_ent : ℝ) * q) :=
          mul_le_mul_of_nonneg_right hS1_card (by positivity)
      _ ≤ (C_pin1 + (m : ℝ) * K_geo ^ d) * β ^ (-((A₀.card : ℝ) * s) - κ) := by
          have hpow_fac : (K_geo * Real.sqrt h * H) ^ d = K_geo ^ d * h ^ s * β ^ (κ / 4) := by
            rw [mul_pow, mul_pow, hsqrth_pow, hHd]
          have hterm1 : (m : ℝ) * (K_geo * Real.sqrt h * H) ^ d * (M_same * β ^ (-(((A₀.card : ℝ) + 1) * s))) ≤
              C_pin1 * β ^ (-((A₀.card : ℝ) * s) - κ) := by
            rw [hpow_fac]
            have hstep : h ^ s * β ^ (κ / 4) * β ^ (-(((A₀.card : ℝ) + 1) * s)) ≤
                (2 : ℝ) ^ s * β ^ (-((A₀.card : ℝ) * s) - κ) := by
              calc h ^ s * β ^ (κ / 4) * β ^ (-(((A₀.card : ℝ) + 1) * s))
                  ≤ ((2 : ℝ) ^ s * β ^ ((1 - δ) * s)) * β ^ (κ / 4) * β ^ (-(((A₀.card : ℝ) + 1) * s)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh_pow_le (by positivity)) (by positivity)
                _ = (2 : ℝ) ^ s * β ^ ((1 - δ) * s + κ / 4 + -(((A₀.card : ℝ) + 1) * s)) := by
                    rw [mul_assoc, mul_assoc, ← Real.rpow_add hβpos, ← Real.rpow_add hβpos, add_assoc]
                _ ≤ (2 : ℝ) ^ s * β ^ (-((A₀.card : ℝ) * s) - κ) :=
                    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 (by
                      have he1 := hexp.2.2.2.2.1; dsimp only [s, δ, κ] at he1 ⊢; linarith only [he1])) (by positivity)
            have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ (m : ℝ) * K_geo ^ d * M_same by positivity)
            dsimp only [C_pin1]; linarith only [hmul]
          have hterm2 : (m : ℝ) * (K_geo * Real.sqrt h * H) ^ d * ((N_ent : ℝ) * q) ≤
              (m : ℝ) * K_geo ^ d * β ^ (-((A₀.card : ℝ) * s) - κ) := by
            rw [hpow_fac]
            have hle_β : h ^ s * β ^ (κ / 4) ≤ β ^ (6 * (d : ℝ) + 1) := by
              have h1 : h ^ s ≤ β ^ s := Real.rpow_le_rpow hhpos.le hhβ (by dsimp only [s]; positivity)
              have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hβpos.le (κ / 4))
              rw [← Real.rpow_add hβpos] at h2
              exact h2.trans (Real.rpow_le_rpow_of_exponent_le hβ1 (by
                have hκd := hexp.2.2.1; dsimp only [s, δ, κ] at hκd ⊢
                have hκ1 : κ ≤ 1 := by dsimp only [s, δ, κ]; linarith only [hκd, hδ_lt_half]
                dsimp only [s, δ, κ] at hκ1 ⊢; linarith only [hκ1, hdR]))
            have hprod := mul_le_mul hle_β hq_Nent_le (by positivity) (by positivity)
            rw [← Real.rpow_add hβpos, show (6 * (d : ℝ) + 1) + (-((A₀.card : ℝ) * s) - κ - (6 * (d : ℝ) + 1)) =
                -((A₀.card : ℝ) * s) - κ by ring] at hprod
            have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (m : ℝ) * K_geo ^ d by positivity)
            linarith only [hmul]
          linarith only [hterm1, hterm2]
  -- Pin Bound 2 (L2 + R2):
  have hS2_out_card : (S2_out.card : ℝ) ≤ (m : ℝ) * (K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d := by
    have h1 : (S2_out.card : ℝ) ≤ ((nbhdT T₀ R_all).card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have h2 := nbhdT_card_le T₀ (R := R_all) hRall1
    have h3 : (3 * R_all) ^ d ≤ (K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d :=
      pow_le_pow_left₀ (by positivity) hRall_bd d
    exact h1.trans (h2.trans (mul_le_mul (by exact_mod_cast hTm) h3 (by positivity) (by positivity)))
  have hS2_in_card : ∀ z₁, ((S2_in z₁).card : ℝ) ≤ (K_geo * Real.sqrt h * H) ^ d := by
    intro z₁
    have h1 : ((S2_in z₁).card : ℝ) ≤ ((ballT z₁ (2 * R_h + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card ((Finset.erase_subset _ _).trans Finset.sdiff_subset)
    have h2 := ballT_card_le_pow z₁ (R := 2 * R_h + 1) (by
      have hnn : 0 ≤ (8 * (d : ℝ) + 1) * Real.sqrt h * H := by positivity
      dsimp only [R_h]; linarith only [hnn])
    exact h1.trans (h2.trans (pow_le_pow_left₀ (by dsimp only [R_h]; positivity) hRh_bd d))
  have hPin2_bd : edgeProb (L := L) (N := N) (hd := bt.hd) β
      (fun ωe => ∃ z₁ ∈ S2_out, ∃ z₂ ∈ S2_in z₁, PinSeam {z₁, z₂} ωe) ≤
      (C_pin2 + (m : ℝ) * K_geo ^ (2 * d)) * β ^ (-((A₀.card : ℝ) * s) - κ) := by
    refine (edgeProb_biUnion_le hβpos hN S2_out _).trans ?_
    have hinner : ∀ z₁ ∈ S2_out,
        edgeProb (L := L) (N := N) (hd := bt.hd) β (fun ωe => ∃ z₂ ∈ S2_in z₁, PinSeam {z₁, z₂} ωe) ≤
        (K_geo * Real.sqrt h * H) ^ d * (M_same * β ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q) := by
      intro z₁ hz₁
      have hz₁Not : z₁ ∉ T₀ := (Finset.mem_sdiff.mp hz₁).2
      refine (edgeProb_biUnion_le hβpos hN (S2_in z₁) _).trans ?_
      have hpair : ∀ z₂ ∈ S2_in z₁, edgeProb (L := L) (N := N) (hd := bt.hd) β (PinSeam {z₁, z₂}) ≤
          M_same * β ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q := by
        intro z₂ hz₂
        have hzne : z₂ ≠ z₁ := (Finset.mem_erase.mp hz₂).1
        have hz₂Not : z₂ ∉ T₀ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz₂).2).2
        have htr := edgeProb_le_cfgProb_add hβpos hN hq0.le hq1.le N_ent (PinSeam {z₁, z₂})
          (fun ω => ∀ v ∈ testPins s₀ (A₀ ∪ {z₁, z₂}),
            nextPinV hL bt.hd hN (softPins d L N ∪ testPins s₀ (T₀ ∪ {z₁, z₂})) ω v ∈ testPins s₀ (T₀ ∪ {z₁, z₂}))
          (fun _ h => h)
        have hcard2 : ({z₁, z₂} : Finset (Tor d L)).card = 2 := Finset.card_pair hzne.symm
        have hdisj : Disjoint ({z₁, z₂} : Finset (Tor d L)) T₀ := by
          rw [Finset.disjoint_left]; intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hz₁Not
          · rw [Finset.mem_singleton.mp hz']; exact hz₂Not
        have hd5 := same_slice_new_pins_D5 hL bt.hd hN hβpos hq0 hq1 hC₁
          (hEq18_any hβpos) m s₀ T₀ A₀ {z₁, z₂}
          hTm hAT hAne (by omega) hdisj
        dsimp only at hd5
        rw [hcard2] at hd5; push_cast at hd5
        exact htr.trans (add_le_add ((cfgProb_congr_iff (fun _ => Iff.rfl)).trans_le hd5) le_rfl)
      calc ∑ z₂ ∈ S2_in z₁, edgeProb (L := L) (N := N) (hd := bt.hd) β (PinSeam {z₁, z₂})
          ≤ ∑ _z₂ ∈ S2_in z₁, (M_same * β ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q) :=
            Finset.sum_le_sum hpair
        _ = ((S2_in z₁).card : ℝ) * (M_same * β ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K_geo * Real.sqrt h * H) ^ d * (M_same * β ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q) :=
            mul_le_mul_of_nonneg_right (hS2_in_card z₁) (by positivity)
    have hsum : (∑ z₁ ∈ S2_out,
          edgeProb (L := L) (N := N) (hd := bt.hd) β (fun ωe => ∃ z₂ ∈ S2_in z₁, PinSeam {z₁, z₂} ωe)) ≤
        ((m : ℝ) * (K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d) *
          ((K_geo * Real.sqrt h * H) ^ d * (M_same * β ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q)) := by
      refine (Finset.sum_le_sum hinner).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hS2_out_card (by positivity)
    refine hsum.trans ?_
    have hpow_prod : (K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d * (K_geo * Real.sqrt h * H) ^ d =
        K_geo ^ (2 * d) * (N_ent : ℝ) ^ d * β ^ s * h ^ s * β ^ (κ / 2) := by
      have hK2 : K_geo ^ d * K_geo ^ d = K_geo ^ (2 * d) := by rw [← pow_add, two_mul]
      have hH2 : H ^ d * H ^ d = β ^ (κ / 2) := by rw [← pow_add, ← two_mul, hH2d]
      calc (K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d * (K_geo * Real.sqrt h * H) ^ d
          = (K_geo ^ d * K_geo ^ d) * (N_ent : ℝ) ^ d * (Real.sqrt β) ^ d * (Real.sqrt h) ^ d * (H ^ d * H ^ d) := by
            simp only [mul_pow]; ring
        _ = K_geo ^ (2 * d) * (N_ent : ℝ) ^ d * β ^ s * h ^ s * β ^ (κ / 2) := by
            rw [hK2, hsqrtβ_pow, hsqrth_pow, hH2]
    have hterm1 : (m : ℝ) * ((K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d * (K_geo * Real.sqrt h * H) ^ d) *
        (M_same * β ^ (-(((A₀.card : ℝ) + 2) * s))) ≤ C_pin2 * β ^ (-((A₀.card : ℝ) * s) - κ) := by
      rw [hpow_prod]
      have hstep : (N_ent : ℝ) ^ d * β ^ s * h ^ s * β ^ (κ / 2) * β ^ (-(((A₀.card : ℝ) + 2) * s)) ≤
          (2 : ℝ) ^ s * β ^ (-((A₀.card : ℝ) * s) - κ) := by
        have h1 : (N_ent : ℝ) ^ d * β ^ s * h ^ s ≤ β ^ ((d : ℝ) * (δ / 4)) * β ^ s * ((2 : ℝ) ^ s * β ^ ((1 - δ) * s)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hNent_d (by positivity)) hh_pow_le (by positivity) (by positivity)
        calc (N_ent : ℝ) ^ d * β ^ s * h ^ s * β ^ (κ / 2) * β ^ (-(((A₀.card : ℝ) + 2) * s))
            ≤ (β ^ ((d : ℝ) * (δ / 4)) * β ^ s * ((2 : ℝ) ^ s * β ^ ((1 - δ) * s))) *
                β ^ (κ / 2) * β ^ (-(((A₀.card : ℝ) + 2) * s)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
          _ = (2 : ℝ) ^ s * β ^ ((d : ℝ) * (δ / 4) + s + (1 - δ) * s + κ / 2 + -(((A₀.card : ℝ) + 2) * s)) := by
              have hrw : (β ^ ((d : ℝ) * (δ / 4)) * β ^ s * ((2 : ℝ) ^ s * β ^ ((1 - δ) * s))) *
                  β ^ (κ / 2) * β ^ (-(((A₀.card : ℝ) + 2) * s)) =
                  (2 : ℝ) ^ s * (β ^ ((d : ℝ) * (δ / 4)) * β ^ s * β ^ ((1 - δ) * s) *
                    β ^ (κ / 2) * β ^ (-(((A₀.card : ℝ) + 2) * s))) := by ring
              rw [hrw, ← Real.rpow_add hβpos, ← Real.rpow_add hβpos, ← Real.rpow_add hβpos, ← Real.rpow_add hβpos]
          _ ≤ (2 : ℝ) ^ s * β ^ (-((A₀.card : ℝ) * s) - κ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 (by
                have he2 := hexp.2.2.2.2.2.1; dsimp only [s, δ, κ] at he2 ⊢; linarith only [he2])) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ (m : ℝ) * K_geo ^ (2 * d) * M_same by positivity)
      dsimp only [C_pin2]; linarith only [hmul]
    have hterm2 : (m : ℝ) * ((K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d * (K_geo * Real.sqrt h * H) ^ d) *
        ((N_ent : ℝ) * q) ≤ (m : ℝ) * K_geo ^ (2 * d) * β ^ (-((A₀.card : ℝ) * s) - κ) := by
      rw [hpow_prod]
      have hle_β : (N_ent : ℝ) ^ d * β ^ s * h ^ s * β ^ (κ / 2) ≤ β ^ (6 * (d : ℝ) + 1) := by
        have h1 : (N_ent : ℝ) ^ d ≤ β ^ (d : ℝ) := (pow_le_pow_left₀ (Nat.cast_nonneg _) hNent_le_β d).trans_eq (Real.rpow_natCast β d).symm
        have h2 : h ^ s ≤ β ^ s := Real.rpow_le_rpow hhpos.le hhβ (by dsimp only [s]; positivity)
        have h3 : (N_ent : ℝ) ^ d * β ^ s * h ^ s * β ^ (κ / 2) ≤ β ^ (d : ℝ) * β ^ s * β ^ s * β ^ (κ / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (by positivity) (by positivity)) (by positivity)
        rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos, ← Real.rpow_add hβpos] at h3
        exact h3.trans (Real.rpow_le_rpow_of_exponent_le hβ1 (by
          have hκd := hexp.2.2.1; dsimp only [s, δ, κ] at hκd ⊢
          have hκ1 : κ ≤ 1 := by dsimp only [s, δ, κ]; linarith only [hκd, hδ_lt_half]
          dsimp only [s, δ, κ] at hκ1 ⊢; linarith only [hκ1, hdR]))
      have hprod := mul_le_mul hle_β hq_Nent_le (by positivity) (by positivity)
      rw [← Real.rpow_add hβpos, show (6 * (d : ℝ) + 1) + (-((A₀.card : ℝ) * s) - κ - (6 * (d : ℝ) + 1)) =
          -((A₀.card : ℝ) * s) - κ by ring] at hprod
      have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (m : ℝ) * K_geo ^ (2 * d) by positivity)
      linarith only [hmul]
    have hexpand : (m : ℝ) * (K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d *
        ((K_geo * Real.sqrt h * H) ^ d * (M_same * β ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q)) =
        (m : ℝ) * ((K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d * (K_geo * Real.sqrt h * H) ^ d) *
          (M_same * β ^ (-(((A₀.card : ℝ) + 2) * s))) +
        (m : ℝ) * ((K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d * (K_geo * Real.sqrt h * H) ^ d) *
          ((N_ent : ℝ) * q) := by ring
    linarith only [hexpand, hterm1, hterm2]
  -- Pin Bound 3 (Band M2 via `inter_slice_new_pins_D5`):
  have hSM_out_card : (SM_out.card : ℝ) ≤ (m : ℝ) * (2 * K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d := by
    have hRall_nn : 0 ≤ 3 * (2 * R_all) :=
      mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (le_trans zero_le_one hRall1))
    have h1 := nbhdT_card_le T₀ (R := 2 * R_all) (one_le_mul_of_one_le_of_one_le (by norm_num) hRall1)
    have h2 : (3 * (2 * R_all)) ^ d ≤ (2 * K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d :=
      pow_le_pow_left₀ hRall_nn h2Rall_bd d
    exact h1.trans (mul_le_mul (Nat.cast_le.mpr hTm) h2 (pow_nonneg hRall_nn d) (Nat.cast_nonneg m))
  have hSM_in_card : ∀ z₁, ((SM_in z₁).card : ℝ) ≤ (2 * K_geo * H) ^ d := by
    intro z₁
    have h1 : ((SM_in z₁).card : ℝ) ≤ ((ballT z₁ (2 * R₁ + 1)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))
    have hR1_nn : 0 ≤ R₁ := by
      have hnn : 0 ≤ 8 * (d : ℝ) * H := by positivity
      dsimp only [R₁]; linarith only [hnn]
    have h2 := ballT_card_le_pow z₁ (R := 2 * R₁ + 1) (by linarith only [hR1_nn])
    exact h1.trans (h2.trans (pow_le_pow_left₀ (by linarith only [hR1_nn]) hR1_bd d))
  have hgoodL_card : (goodL.card : ℝ) ≤ 4 * β := by
    have h1 : (goodL.card : ℝ) ≤ ((Finset.range (K_N + 1)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    rw [Finset.card_range] at h1; exact h1.trans hKN_le
  have hPinM_bd : edgeProb (L := L) (N := N) (hd := bt.hd) β
      (fun ωe => ∃ ℓ ∈ goodL, ∃ z₁ ∈ SM_out, ∃ z₂ ∈ SM_in z₁, PinInter ℓ z₁ z₂ ωe) ≤
      (C_pinM + 4 * (m : ℝ) * (2 * K_geo) ^ (2 * d)) * β ^ (-((A₀.card : ℝ) * s) - κ) := by
    refine (edgeProb_biUnion_le hβpos hN goodL _).trans ?_
    have hper_ℓ : ∀ ℓ ∈ goodL,
        edgeProb (L := L) (N := N) (hd := bt.hd) β (fun ωe => ∃ z₁ ∈ SM_out, ∃ z₂ ∈ SM_in z₁, PinInter ℓ z₁ z₂ ωe) ≤
        (m : ℝ) * (2 * K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d * (2 * K_geo * H) ^ d *
          (C_inter * h ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q) := by
      intro ℓ hℓ
      obtain ⟨_, hr1_t, hr2_t, hfwd_t, hbwd_t⟩ := Finset.mem_filter.mp hℓ
      have hrt_lt : ℓ * r₁ < N := by omega
      let s_t : Fin (numLayers d N) := ⟨2 * d * (ℓ * r₁), by
        unfold numLayers; exact Nat.mul_lt_mul_of_pos_left hrt_lt (by positivity)⟩
      refine (edgeProb_biUnion_le hβpos hN SM_out _).trans ?_
      have hinner_z1 : ∀ z₁ ∈ SM_out,
          edgeProb (L := L) (N := N) (hd := bt.hd) β (fun ωe => ∃ z₂ ∈ SM_in z₁, PinInter ℓ z₁ z₂ ωe) ≤
          (2 * K_geo * H) ^ d * (C_inter * h ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q) := by
        intro z₁ _
        refine (edgeProb_biUnion_le hβpos hN (SM_in z₁) _).trans ?_
        have hpair : ∀ z₂ ∈ SM_in z₁, edgeProb (L := L) (N := N) (hd := bt.hd) β (PinInter ℓ z₁ z₂) ≤
            C_inter * h ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q := by
          intro z₂ hz₂
          have hzne : z₂ ≠ z₁ := (Finset.mem_erase.mp hz₂).1
          have htr := edgeProb_le_cfgProb_add hβpos hN hq0.le hq1.le N_ent (PinInter ℓ z₁ z₂)
            (fun ω => ∀ v ∈ testPins s₀ A₀ ∪ testPins s_t {z₁, z₂},
              nextPinV hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀ ∪ testPins s_t {z₁, z₂}) ω v ∈
                testPins s₀ T₀ ∪ testPins s_t {z₁, z₂})
            (fun _ h => by rcases h with ⟨_, S_vis, hSc, hSh⟩; exact ⟨S_vis, hSc, hSh⟩)
          have hcard2 : ({z₁, z₂} : Finset (Tor d L)).card = 2 := Finset.card_pair hzne.symm
          have hd5 := hInter hL hN hN6 hβ1 hh1 hhβ hq0 hq1 hN_ge hp_le hLA2 hLq hBoot_all
            (hEq18_any (lt_of_lt_of_le zero_lt_one hβ1))
            hr1_t hr2_t hfwd_t hbwd_t T₀ A₀ {z₁, z₂} hTm hAT hAne (by omega)
          dsimp only at hd5
          rw [hcard2] at hd5; push_cast at hd5
          have hst_eq : s_t = ⟨2 * d * (ℓ * r₁), by
              unfold numLayers; exact Nat.mul_lt_mul_of_pos_left (by omega) (by have := bt.hd; positivity)⟩ :=
            Fin.ext rfl
          have hcongr : cfgProb (L := L) (N := N) (hd := bt.hd) β q
              (fun ω => ∀ v ∈ testPins s₀ A₀ ∪ testPins s_t {z₁, z₂},
                nextPinV hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀ ∪ testPins s_t {z₁, z₂}) ω v ∈
                  testPins s₀ T₀ ∪ testPins s_t {z₁, z₂}) =
              cfgProb (L := L) (N := N) (hd := bt.hd) β q
                (fun ω => ∀ v ∈ testPins ⟨0, numLayers_pos bt.hd hN⟩ A₀ ∪
                    testPins ⟨2 * d * (ℓ * r₁), by
                      unfold numLayers; exact Nat.mul_lt_mul_of_pos_left (by omega) (by have := bt.hd; positivity)⟩ {z₁, z₂},
                  nextPinV hL bt.hd hN (softPins d L N ∪ testPins ⟨0, numLayers_pos bt.hd hN⟩ T₀ ∪
                    testPins ⟨2 * d * (ℓ * r₁), by
                      unfold numLayers; exact Nat.mul_lt_mul_of_pos_left (by omega) (by have := bt.hd; positivity)⟩ {z₁, z₂}) ω v ∈
                    testPins ⟨0, numLayers_pos bt.hd hN⟩ T₀ ∪
                    testPins ⟨2 * d * (ℓ * r₁), by
                      unfold numLayers; exact Nat.mul_lt_mul_of_pos_left (by omega) (by have := bt.hd; positivity)⟩ {z₁, z₂}) := by
            rw [hst_eq]
          exact htr.trans (add_le_add (hcongr.trans_le hd5) le_rfl)
        calc ∑ z₂ ∈ SM_in z₁, edgeProb (L := L) (N := N) (hd := bt.hd) β (PinInter ℓ z₁ z₂)
            ≤ ∑ _z₂ ∈ SM_in z₁, (C_inter * h ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q) :=
              Finset.sum_le_sum hpair
          _ = ((SM_in z₁).card : ℝ) * (C_inter * h ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * K_geo * H) ^ d * (C_inter * h ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q) :=
              mul_le_mul_of_nonneg_right (hSM_in_card z₁) (by positivity)
      calc ∑ z₁ ∈ SM_out, edgeProb (L := L) (N := N) (hd := bt.hd) β (fun ωe => ∃ z₂ ∈ SM_in z₁, PinInter ℓ z₁ z₂ ωe)
          ≤ ∑ _z₁ ∈ SM_out, ((2 * K_geo * H) ^ d * (C_inter * h ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q)) :=
            Finset.sum_le_sum hinner_z1
        _ = (SM_out.card : ℝ) * ((2 * K_geo * H) ^ d * (C_inter * h ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((m : ℝ) * (2 * K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d) *
              ((2 * K_geo * H) ^ d * (C_inter * h ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q)) :=
            mul_le_mul_of_nonneg_right hSM_out_card (by positivity)
        _ = (m : ℝ) * (2 * K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d * (2 * K_geo * H) ^ d *
              (C_inter * h ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q) := by ring
    have hsum : (∑ ℓ ∈ goodL,
          edgeProb (L := L) (N := N) (hd := bt.hd) β (fun ωe => ∃ z₁ ∈ SM_out, ∃ z₂ ∈ SM_in z₁, PinInter ℓ z₁ z₂ ωe)) ≤
        (4 * β) * ((m : ℝ) * (2 * K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d * (2 * K_geo * H) ^ d *
          (C_inter * h ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q)) := by
      refine (Finset.sum_le_sum hper_ℓ).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hgoodL_card (by positivity)
    refine hsum.trans ?_
    have hpow_prod : (2 * K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d * (2 * K_geo * H) ^ d =
        (2 * K_geo) ^ (2 * d) * (N_ent : ℝ) ^ d * β ^ s * β ^ (κ / 2) := by
      have hK2 : (2 * K_geo) ^ d * (2 * K_geo) ^ d = (2 * K_geo) ^ (2 * d) := by rw [← pow_add, ← two_mul]
      have hH2 : H ^ d * H ^ d = β ^ (κ / 2) := by rw [← pow_add, ← two_mul, hH2d]
      calc (2 * K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d * (2 * K_geo * H) ^ d
          = ((2 * K_geo) ^ d * (2 * K_geo) ^ d) * (N_ent : ℝ) ^ d * (Real.sqrt β) ^ d * (H ^ d * H ^ d) := by
            simp only [mul_pow]; ring
        _ = (2 * K_geo) ^ (2 * d) * (N_ent : ℝ) ^ d * β ^ s * β ^ (κ / 2) := by
            rw [hK2, hsqrtβ_pow, hH2]
    have hterm1 : (4 * β) * ((m : ℝ) * ((2 * K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d * (2 * K_geo * H) ^ d)) *
        (C_inter * h ^ (-(((A₀.card : ℝ) + 2) * s))) ≤ C_pinM * β ^ (-((A₀.card : ℝ) * s) - κ) := by
      rw [hpow_prod]
      have hstep : β * (N_ent : ℝ) ^ d * β ^ s * β ^ (κ / 2) * h ^ (-(((A₀.card : ℝ) + 2) * s)) ≤
          (2 : ℝ) ^ (((m : ℝ) + 2) * s) * β ^ (-((A₀.card : ℝ) * s) - κ) := by
        have h1 : β * (N_ent : ℝ) ^ d * β ^ s * β ^ (κ / 2) ≤
            β * β ^ ((d : ℝ) * (δ / 4)) * β ^ s * β ^ (κ / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hNent_d hβpos.le) (by positivity)) (by positivity)
        calc β * (N_ent : ℝ) ^ d * β ^ s * β ^ (κ / 2) * h ^ (-(((A₀.card : ℝ) + 2) * s))
            ≤ (β * β ^ ((d : ℝ) * (δ / 4)) * β ^ s * β ^ (κ / 2)) *
                ((2 : ℝ) ^ (((m : ℝ) + 2) * s) * β ^ (-(1 - δ) * (((A₀.card : ℝ) + 2) * s))) :=
              mul_le_mul h1 hh_neg_pow_le (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (((m : ℝ) + 2) * s) *
                β ^ (1 + (d : ℝ) * (δ / 4) + s + κ / 2 + -(1 - δ) * (((A₀.card : ℝ) + 2) * s)) := by
              have hrw : (β * β ^ ((d : ℝ) * (δ / 4)) * β ^ s * β ^ (κ / 2)) *
                  ((2 : ℝ) ^ (((m : ℝ) + 2) * s) * β ^ (-(1 - δ) * (((A₀.card : ℝ) + 2) * s))) =
                  (2 : ℝ) ^ (((m : ℝ) + 2) * s) * (β ^ (1 : ℝ) * β ^ ((d : ℝ) * (δ / 4)) * β ^ s *
                    β ^ (κ / 2) * β ^ (-(1 - δ) * (((A₀.card : ℝ) + 2) * s))) := by
                rw [Real.rpow_one]; ring
              rw [hrw, ← Real.rpow_add hβpos, ← Real.rpow_add hβpos, ← Real.rpow_add hβpos, ← Real.rpow_add hβpos]
          _ ≤ (2 : ℝ) ^ (((m : ℝ) + 2) * s) * β ^ (-((A₀.card : ℝ) * s) - κ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 (by
                have h3 := hexp.2.2.2.2.2.2.1; dsimp only [s, δ, κ] at h3 ⊢; linarith only [h3])) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 4 * (m : ℝ) * (2 * K_geo) ^ (2 * d) * C_inter by positivity)
      dsimp only [C_pinM]; linarith only [hmul]
    have hterm2 : (4 * β) * ((m : ℝ) * ((2 * K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d * (2 * K_geo * H) ^ d)) *
        ((N_ent : ℝ) * q) ≤ 4 * (m : ℝ) * (2 * K_geo) ^ (2 * d) * β ^ (-((A₀.card : ℝ) * s) - κ) := by
      rw [hpow_prod]
      have hle_β : β * (N_ent : ℝ) ^ d * β ^ s * β ^ (κ / 2) ≤ β ^ (6 * (d : ℝ) + 1) := by
        have h1 : (N_ent : ℝ) ^ d ≤ β ^ (d : ℝ) := (pow_le_pow_left₀ (Nat.cast_nonneg _) hNent_le_β d).trans_eq (Real.rpow_natCast β d).symm
        have h2 : β * (N_ent : ℝ) ^ d * β ^ s * β ^ (κ / 2) ≤ β ^ (1 : ℝ) * β ^ (d : ℝ) * β ^ s * β ^ (κ / 2) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hβpos.le) (by positivity)) (by positivity)
        rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos, ← Real.rpow_add hβpos] at h2
        exact h2.trans (Real.rpow_le_rpow_of_exponent_le hβ1 (by
          have hκd := hexp.2.2.1; dsimp only [s, δ, κ] at hκd ⊢
          have hκ1 : κ ≤ 1 := by dsimp only [s, δ, κ]; linarith only [hκd, hδ_lt_half]
          dsimp only [s, δ, κ] at hκ1 ⊢; linarith only [hκ1, hdR]))
      have hprod := mul_le_mul hle_β hq_Nent_le (by positivity) (by positivity)
      rw [← Real.rpow_add hβpos, show (6 * (d : ℝ) + 1) + (-((A₀.card : ℝ) * s) - κ - (6 * (d : ℝ) + 1)) =
          -((A₀.card : ℝ) * s) - κ by ring] at hprod
      have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4 * (m : ℝ) * (2 * K_geo) ^ (2 * d) by positivity)
      linarith only [hmul]
    have hexpand : 4 * β * ((m : ℝ) * (2 * K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d * (2 * K_geo * H) ^ d *
        (C_inter * h ^ (-(((A₀.card : ℝ) + 2) * s)) + (N_ent : ℝ) * q)) =
        (4 * β) * ((m : ℝ) * ((2 * K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d * (2 * K_geo * H) ^ d)) *
          (C_inter * h ^ (-(((A₀.card : ℝ) + 2) * s))) +
        (4 * β) * ((m : ℝ) * ((2 * K_geo * (N_ent : ℝ) * Real.sqrt β * H) ^ d * (2 * K_geo * H) ^ d)) *
          ((N_ent : ℝ) * q) := by ring
    linarith only [hexpand, hterm1, hterm2]
  -- Step 4: Combine `¬ LocEvent`, `Pin1`, `Pin2`, and `PinM`:
  have hcover : ∀ ωe : EdgeCfg d L N bt.hd,
      torusPrescribedTrunc hL bt.hd T₀ A₀ φ₀ N_ent ωe ∧
        ¬ GoodReal hL bt.hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent ωe →
      ((¬ LocEvent hL bt.hd hN T₀ r_h r₁ K_N h2rh β h H R_all ωe ∨ (∃ z ∈ S1, PinSeam {z} ωe)) ∨
        (∃ z₁ ∈ S2_out, ∃ z₂ ∈ S2_in z₁, PinSeam {z₁, z₂} ωe)) ∨
        (∃ ℓ ∈ goodL, ∃ z₁ ∈ SM_out, ∃ z₂ ∈ SM_in z₁, PinInter ℓ z₁ z₂ ωe) := by
    intro ωe ⟨htrunc, hbad⟩
    by_cases hL_ok : LocEvent hL bt.hd hN T₀ r_h r₁ K_N h2rh β h H R_all ωe
    · rcases hdet_incl ωe htrunc hbad hL_ok with h1 | h2 | h3
      · exact Or.inl (Or.inl (Or.inr h1))
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    · exact Or.inl (Or.inl (Or.inl hL_ok))
  have hcomb2 : edgeProb (L := L) (N := N) (hd := bt.hd) β (fun ωe =>
      torusPrescribedTrunc hL bt.hd T₀ A₀ φ₀ N_ent ωe ∧
        ¬ GoodReal hL bt.hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent ωe) ≤
      C_loc * β ^ (-((A₀.card : ℝ) * s) - κ) +
      (C_pin1 + (m : ℝ) * K_geo ^ d) * β ^ (-((A₀.card : ℝ) * s) - κ) +
      (C_pin2 + (m : ℝ) * K_geo ^ (2 * d)) * β ^ (-((A₀.card : ℝ) * s) - κ) +
      (C_pinM + 4 * (m : ℝ) * (2 * K_geo) ^ (2 * d)) * β ^ (-((A₀.card : ℝ) * s) - κ) :=
    (edgeProb_mono hβpos hN hcover).trans
      ((edgeProb_union_le hβpos hN _ _).trans (add_le_add
        ((edgeProb_union_le hβpos hN _ _).trans (add_le_add
          ((edgeProb_union_le hβpos hN _ _).trans (add_le_add
            ((edgeProb_congr_iff (fun _ => Iff.rfl)).trans_le hLoc_tail)
            ((edgeProb_congr_iff (fun _ => Iff.rfl)).trans_le hPin1_bd)))
          ((edgeProb_congr_iff (fun _ => Iff.rfl)).trans_le hPin2_bd)))
        ((edgeProb_congr_iff (fun _ => Iff.rfl)).trans_le hPinM_bd)))
  refine hcomb2.trans_eq ?_
  dsimp only [C_real, C_qerr]; ring

end
end TothPRG
