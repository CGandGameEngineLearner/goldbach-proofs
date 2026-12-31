import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LayeredNetwork
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureSchur
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DiscreteHeat
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.NashDecay
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ConfinedExit
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.SliceFlows
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.TorusBootstrap

/-!
# Section 16.2 Improved Regular-Slice Probability (`β^(-d^2)`) & Slice Pairing

Upgrades the torus bootstrap `p_boot = β^(-9/10)` regular-slice bound `A^d * p_boot^(2d)` to
the sharp Section 16.2 bound `C_loc * A^d * β^(-d^2) + C_far * exp(-c_far * A^ξ_far)`:
1. Applies `returnRate_absorption` to sets `T₀` with `1 ≤ T₀.card ≤ 2 * d`, giving
   `cfgProb (F ⊆ blockedEAt s) ≤ (C₂d * β^(-d/2)) ^ F.card` for `|F| ≤ 2 * d`.
2. Bounds the local-cluster failure probability `nearEvent` by `C_loc * A^d * β^(-d^2)`
   via a finite union bound over `z ∈ cubeZ x₀ ⌊11 A⌋` and `2d`-subsets of `cubeZ z Mstar`.
3. Bounds the far-component failure probability `farEvent` by `C_far * exp(-c_far * A^ξ_far)`
   from `bt.hCompTail` by summing over finite shells `k < L / 4 + 3`.
4. Provides `cfgProb_not_nashGood_improved` and `cfgExp_slice_pairing_improved`.
-/

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section

/-! ## Section 1: Finite Union Bound Helpers for `cfgProb` -/

private lemma cfgProb_finset_biUnion_le {d L N : ℕ} [NeZero L] {hd : 0 < d}
    {β q : ℝ} (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {α : Type*} (S : Finset α) (P : α → SwCfg d L N hd → Prop) :
    cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ∃ a ∈ S, P a ω) ≤
      ∑ a ∈ S, cfgProb (L := L) (N := N) (hd := hd) β q (P a) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    unfold cfgProb; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsplit : ∀ ω, (∃ b ∈ insert a s, P b ω) → P a ω ∨ ∃ b ∈ s, P b ω := by
      rintro ω ⟨b, hb, hpb⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact Or.inl hpb
      · exact Or.inr ⟨b, hbs, hpb⟩
    exact ((cfgProb_mono hβ hN hq0 hq1 hsplit).trans (cfgProb_or_le hβ hN hq0 hq1 _ _)).trans
      (sum_mono_pair le_rfl ih)

/-! ## Section 2: Improved `regSliceZ` Failure Bound (`C_loc * A^d * β^(-d^2) + C_far * exp(-c_far * A^ξ_far)`) -/

/-- Near-event union bound: if every `2d`-element subset of `Tor d L` is blocked with probability
at most `p₂d`, then the local `Mstar`-ball crowd event fails with probability at most
`23^d * choose((2*Mstar+1)^d, 2*d) * A^d * p₂d`. -/
private lemma cfgProb_nearEvent_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q A p₂d : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hA1 : 1 ≤ A) (hL100 : 100 ≤ L) (hp₂d : 0 ≤ p₂d)
    (Mstar : ℕ) (s_mid : Fin (numLayers d N))
    (B_tor : SwCfg d L N hd → Finset (Tor d L))
    (hB_sub : ∀ ω, B_tor ω ⊆ blockedEAt hL hd hN s_mid ω)
    (hBlk2d : ∀ F : Finset (Tor d L), F.card = 2 * d →
      cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => F ⊆ blockedEAt hL hd hN s_mid ω) ≤ p₂d)
    (x₀ : Fin d → ℤ) :
    cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => ∃ z : Fin d → ℤ, rhoZ z x₀ ≤ 11 * A ∧
        2 * d ≤ ((liftBlocked (L := L) x₀ (B_tor ω)).filter (fun w => rhoZ w z ≤ (Mstar : ℝ))).card) ≤
    ((23 : ℝ) ^ d * (Nat.choose ((2 * Mstar + 1) ^ d) (2 * d) : ℝ)) * A ^ d * p₂d := by
  let Rz : ℕ := Nat.floor (11 * A)
  have hRL : ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) / 2 := by
    have : 2 * (L / 4 + 2) < L := by omega
    have hcast : (2 : ℝ) * ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast this
    linarith
  have hinj_cube : Set.InjOn (redT (L := L)) ((cubeZ x₀ (L / 4 + 2) : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
    intro a ha b hb hab
    have ha' : rhoZ a x₀ < (L : ℝ) / 2 := lt_of_le_of_lt (mem_cubeZ_iff_rhoZ_le.mp ha) hRL
    have hb' : rhoZ b x₀ < (L : ℝ) / 2 := lt_of_le_of_lt (mem_cubeZ_iff_rhoZ_le.mp hb) hRL
    rw [← liftT_redT ha', ← liftT_redT hb', hab]
  have himp : ∀ ω : SwCfg d L N hd,
      (∃ z : Fin d → ℤ, rhoZ z x₀ ≤ 11 * A ∧
        2 * d ≤ ((liftBlocked (L := L) x₀ (B_tor ω)).filter (fun w => rhoZ w z ≤ (Mstar : ℝ))).card) →
      ∃ z ∈ cubeZ x₀ Rz, ∃ F ∈ (cubeZ z Mstar).powersetCard (2 * d),
        F ⊆ liftBlocked (L := L) x₀ (B_tor ω) := by
    rintro ω ⟨z, hzA, hcard⟩
    have hz_cube : z ∈ cubeZ x₀ Rz := by
      rw [mem_cubeZ_iff_rhoZ_le]
      -- Each coordinate difference `|z i - x₀ i|` is an integer `≤ 11 * A`, hence `≤ ⌊11 * A⌋`!
      unfold rhoZ at hzA ⊢
      rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg Rz)]
      intro j
      have hj := (norm_le_pi_norm (fun i => (z i : ℝ) - (x₀ i : ℝ)) j).trans hzA
      rw [Real.norm_eq_abs] at hj ⊢
      have habs : |(z j : ℝ) - (x₀ j : ℝ)| = (((z j - x₀ j).natAbs : ℕ) : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
      rw [habs] at hj ⊢
      exact_mod_cast (Nat.le_floor hj : (z j - x₀ j).natAbs ≤ Rz)
    obtain ⟨F, hF_sub, hF_card⟩ :=
      Finset.exists_subset_card_eq hcard
    refine ⟨z, hz_cube, F, Finset.mem_powersetCard.mpr ⟨?_, hF_card⟩, ?_⟩
    · intro w hw
      have hw' := Finset.mem_filter.mp (hF_sub hw)
      exact mem_cubeZ_iff_rhoZ_le.mpr hw'.2
    · intro w hw; exact (Finset.mem_filter.mp (hF_sub hw)).1
  have h1 := (cfgProb_mono hβ hN hq0 hq1 himp).trans
    (cfgProb_finset_biUnion_le hβ hN hq0 hq1 (cubeZ x₀ Rz)
      (fun z ω => ∃ F ∈ (cubeZ z Mstar).powersetCard (2 * d), F ⊆ liftBlocked (L := L) x₀ (B_tor ω)))
  have h2 : ∀ z ∈ cubeZ x₀ Rz,
      cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => ∃ F ∈ (cubeZ z Mstar).powersetCard (2 * d), F ⊆ liftBlocked (L := L) x₀ (B_tor ω)) ≤
      (Nat.choose ((2 * Mstar + 1) ^ d) (2 * d) : ℝ) * p₂d := by
    intro z _
    refine (cfgProb_finset_biUnion_le hβ hN hq0 hq1 ((cubeZ z Mstar).powersetCard (2 * d))
      (fun F ω => F ⊆ liftBlocked (L := L) x₀ (B_tor ω))).trans ?_
    have hF_bd : ∀ F ∈ (cubeZ z Mstar).powersetCard (2 * d),
        cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => F ⊆ liftBlocked (L := L) x₀ (B_tor ω)) ≤ p₂d := by
      intro F hF
      have hF_card : F.card = 2 * d := (Finset.mem_powersetCard.mp hF).2
      by_cases hsub : F ⊆ cubeZ x₀ (L / 4 + 2)
      · have hcard_img : (F.image (redT (L := L))).card = 2 * d := by
          rw [Finset.card_image_of_injOn (hinj_cube.mono (by exact_mod_cast hsub)), hF_card]
        have himpF : ∀ ω, F ⊆ liftBlocked (L := L) x₀ (B_tor ω) →
            F.image (redT (L := L)) ⊆ blockedEAt hL hd hN s_mid ω := by
          intro ω hFB v hv
          rcases Finset.mem_image.mp hv with ⟨u, huF, rfl⟩
          exact hB_sub ω (Finset.mem_filter.mp (hFB huF)).2
        exact (cfgProb_mono hβ hN hq0 hq1 himpF).trans (hBlk2d _ hcard_img)
      · have hzero : cfgProb (L := L) (N := N) (hd := hd) β q
            (fun ω => F ⊆ liftBlocked (L := L) x₀ (B_tor ω)) = 0 := by
          unfold cfgProb; apply Finset.sum_eq_zero; intro ω _
          have hnot : ¬ (F ⊆ liftBlocked (L := L) x₀ (B_tor ω)) := fun h =>
            hsub (fun u hu => (Finset.mem_filter.mp (h hu)).1)
          simp [hnot]
        rw [hzero]; exact hp₂d
    calc ∑ F ∈ (cubeZ z Mstar).powersetCard (2 * d),
            cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => F ⊆ liftBlocked (L := L) x₀ (B_tor ω))
        ≤ ∑ _F ∈ (cubeZ z Mstar).powersetCard (2 * d), p₂d := Finset.sum_le_sum hF_bd
      _ = (Nat.choose ((2 * Mstar + 1) ^ d) (2 * d) : ℝ) * p₂d := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, card_cubeZ]
  have hRz_le : ((2 * Rz + 1 : ℕ) : ℝ) ≤ 23 * A := by
    have hfl : (Rz : ℝ) ≤ 11 * A := Nat.floor_le (by linarith)
    push_cast; linarith
  calc cfgProb (L := L) (N := N) (hd := hd) β q _
      ≤ ∑ z ∈ cubeZ x₀ Rz, cfgProb (L := L) (N := N) (hd := hd) β q _ := h1
    _ ≤ ∑ _z ∈ cubeZ x₀ Rz, ((Nat.choose ((2 * Mstar + 1) ^ d) (2 * d) : ℝ) * p₂d) := Finset.sum_le_sum h2
    _ = ((2 * Rz + 1 : ℕ) : ℝ) ^ d * ((Nat.choose ((2 * Mstar + 1) ^ d) (2 * d) : ℝ) * p₂d) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_cubeZ]; push_cast; ring
    _ ≤ (23 * A) ^ d * ((Nat.choose ((2 * Mstar + 1) ^ d) (2 * d) : ℝ) * p₂d) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hRz_le d) (by positivity)
    _ = ((23 : ℝ) ^ d * (Nat.choose ((2 * Mstar + 1) ^ d) (2 * d) : ℝ)) * A ^ d * p₂d := by
        rw [mul_pow]; ring

/-- Far-event stretched-exponential bound from `bt.hCompTail` alone (independent of `p_boot`!). -/
private lemma cfgProb_farEvent_le {d : ℕ} (bt : BootToolkit d) :
    let ξ_far : ℝ := bt.fc.γ_sp / (100 * (d : ℝ))
    let c_far : ℝ := bt.fc.c_sp / 2
    ∃ C_far : ℝ, 0 < C_far ∧ 0 < c_far ∧ 0 < ξ_far ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
        {β q A p_boot : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
        (hA1 : 1 ≤ A) (hL100 : 100 ≤ L) (hp0 : 0 ≤ p_boot) (hp_le : p_boot ≤ bt.fc.p₀_sp)
        (s_mid : Fin (numLayers d N))
        (B_tor : SwCfg d L N bt.hd → Finset (Tor d L))
        (hB_sub : ∀ ω, B_tor ω ⊆ blockedEAt hL bt.hd hN s_mid ω)
        (hBoot : ∀ F : Finset (Tor d L), F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
          cfgProb (L := L) (N := N) (hd := bt.hd) β q
            (fun ω => F ⊆ blockedEAt hL bt.hd hN s_mid ω) ≤ p_boot ^ F.card)
        (x₀ : Fin d → ℤ),
        cfgProb (L := L) (N := N) (hd := bt.hd) β q
          (fun ω => ∃ z ∈ liftBlocked (L := L) x₀ (B_tor ω),
            10 * A < rhoZ z x₀ ∧
            ∃ w ∈ liftBlocked (L := L) x₀ (B_tor ω),
              Relation.ReflTransGen (fun u v : Fin d → ℤ =>
                u ∈ liftBlocked (L := L) x₀ (B_tor ω) ∧
                v ∈ liftBlocked (L := L) x₀ (B_tor ω) ∧ rhoZ u v ≤ 8) z w ∧
              (1 + rhoZ z x₀) ^ ((1 : ℝ) / (100 * (d : ℝ))) < rhoZ w z) ≤
        C_far * Real.exp (-c_far * A ^ ξ_far) := by
  intro ξ_far c_far
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr bt.hd
  have hξ_pos : 0 < ξ_far := div_pos bt.fc.hγ_sp (by positivity)
  have hc_pos : 0 < c_far := div_pos bt.fc.hc_sp (by norm_num)
  obtain ⟨Ce, hCe, he_dom⟩ := exists_C_exp_neg_rpow_le hc_pos hξ_pos (show 0 ≤ (d : ℝ) + 2 by positivity)
  have hsum_nat : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(2 : ℝ))) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num))
    exact h.congr (fun k => by push_cast; rfl)
  let shell : ℕ → ℝ := fun k => ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_far * ((k : ℝ) + 1) ^ ξ_far)
  have hshell_le : ∀ k : ℕ, shell k ≤ (3 : ℝ) ^ d * Ce * ((k : ℝ) + 1) ^ (-(2 : ℝ)) := by
    intro k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2k3 : ((2 * (k + 1) + 1 : ℕ) : ℝ) ≤ 3 * ((k : ℝ) + 1) := by push_cast; linarith
    have hpow : ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ d ≤ (3 : ℝ) ^ d * ((k : ℝ) + 1) ^ (d : ℝ) := by
      rw [Real.rpow_natCast, ← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2k3 d
    have hexp := he_dom ((k : ℝ) + 1) hk1
    have hcomb : ((k : ℝ) + 1) ^ (d : ℝ) * ((k : ℝ) + 1) ^ (-((d : ℝ) + 2)) = ((k : ℝ) + 1) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    dsimp only [shell]
    calc ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_far * ((k : ℝ) + 1) ^ ξ_far)
        ≤ ((3 : ℝ) ^ d * ((k : ℝ) + 1) ^ (d : ℝ)) * (Ce * ((k : ℝ) + 1) ^ (-((d : ℝ) + 2))) :=
          mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
      _ = (3 : ℝ) ^ d * Ce * (((k : ℝ) + 1) ^ (d : ℝ) * ((k : ℝ) + 1) ^ (-((d : ℝ) + 2))) := by ring
      _ = (3 : ℝ) ^ d * Ce * ((k : ℝ) + 1) ^ (-(2 : ℝ)) := by rw [hcomb]
  have hsum_shell : Summable shell :=
    Summable.of_nonneg_of_le (fun k => by dsimp only [shell]; positivity) hshell_le (hsum_nat.mul_left _)
  let C_far : ℝ := bt.fc.C_sp * (∑' k : ℕ, shell k) + 1
  have hCfar_pos : 0 < C_far := by
    have hnn : 0 ≤ ∑' k : ℕ, shell k := tsum_nonneg (fun k => by dsimp only [shell]; positivity)
    have := bt.fc.hC_sp; positivity
  refine ⟨C_far, hCfar_pos, hc_pos, hξ_pos, ?_⟩
  intro L N _ hL hN β q A p_boot hβ hq0 hq1 hA1 hL100 hp0 hp_le s_mid B_tor hB_sub hBoot x₀
  let B_Z : SwCfg d L N bt.hd → Finset (Fin d → ℤ) := fun ω => liftBlocked (L := L) x₀ (B_tor ω)
  let EvK : ℕ → SwCfg d L N bt.hd → Prop := fun k ω =>
    A ≤ ((k : ℝ) + 1) ∧ ∃ z ∈ cubeZ x₀ (k + 1), z ∈ B_Z ω ∧
      ∃ w ∈ B_Z ω, Relation.ReflTransGen (fun u v : Fin d → ℤ =>
        u ∈ B_Z ω ∧ v ∈ B_Z ω ∧ rhoZ u v ≤ 8) z w ∧
        ((k : ℝ) + 1) ^ ((1 : ℝ) / (100 * (d : ℝ))) ≤ rhoZ w z
  have himp : ∀ ω, (∃ z ∈ B_Z ω, 10 * A < rhoZ z x₀ ∧
      ∃ w ∈ B_Z ω, Relation.ReflTransGen (fun u v : Fin d → ℤ =>
        u ∈ B_Z ω ∧ v ∈ B_Z ω ∧ rhoZ u v ≤ 8) z w ∧
        (1 + rhoZ z x₀) ^ ((1 : ℝ) / (100 * (d : ℝ))) < rhoZ w z) →
      ∃ k ∈ Finset.range (L / 4 + 3), EvK k ω := by
    rintro ω ⟨z, hzB, h10A, w, hwB, hreach, hfar⟩
    let k : ℕ := Nat.floor (rhoZ z x₀)
    have hz_cube0 : z ∈ cubeZ x₀ (L / 4 + 2) := (Finset.mem_filter.mp hzB).1
    have hrho_le : rhoZ z x₀ ≤ ((L / 4 + 2 : ℕ) : ℝ) := mem_cubeZ_iff_rhoZ_le.mp hz_cube0
    have hk_lt : k < L / 4 + 3 := by
      have hk_le : k ≤ L / 4 + 2 := Nat.floor_le_of_le hrho_le
      omega
    have hk_lo : (k : ℝ) ≤ rhoZ z x₀ := Nat.floor_le (norm_nonneg _)
    have hk_hi : rhoZ z x₀ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    refine ⟨k, Finset.mem_range.mpr hk_lt, by linarith, z, ?_, hzB, w, hwB, hreach, ?_⟩
    · exact mem_cubeZ_iff_rhoZ_le.mpr (by push_cast; linarith)
    · have hpow_le : ((k : ℝ) + 1) ^ ((1 : ℝ) / (100 * (d : ℝ))) ≤
          (1 + rhoZ z x₀) ^ ((1 : ℝ) / (100 * (d : ℝ))) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      linarith
  have h1 := (cfgProb_mono hβ hN hq0 hq1 himp).trans
    (cfgProb_finset_biUnion_le hβ hN hq0 hq1 (Finset.range (L / 4 + 3)) EvK)
  have hK_bd : ∀ k ∈ Finset.range (L / 4 + 3),
      cfgProb (L := L) (N := N) (hd := bt.hd) β q (EvK k) ≤
      bt.fc.C_sp * shell k * Real.exp (-c_far * A ^ ξ_far) := by
    intro k _
    by_cases hAk : A ≤ (k : ℝ) + 1
    · have himp_k : ∀ ω, EvK k ω → ∃ z ∈ cubeZ x₀ (k + 1), z ∈ B_Z ω ∧
          ∃ w ∈ B_Z ω, Relation.ReflTransGen (fun u v : Fin d → ℤ =>
            u ∈ B_Z ω ∧ v ∈ B_Z ω ∧ rhoZ u v ≤ 8) z w ∧
            ((k : ℝ) + 1) ^ ((1 : ℝ) / (100 * (d : ℝ))) ≤ rhoZ w z := fun ω h => h.2
      have h2 := (cfgProb_mono hβ hN hq0 hq1 himp_k).trans
        (cfgProb_finset_biUnion_le hβ hN hq0 hq1 (cubeZ x₀ (k + 1)) _)
      have hh1 : 1 ≤ ((k : ℝ) + 1) ^ ((1 : ℝ) / (100 * (d : ℝ))) :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      have hz_bd : ∀ z ∈ cubeZ x₀ (k + 1),
          cfgProb (L := L) (N := N) (hd := bt.hd) β q
            (fun ω => z ∈ B_Z ω ∧ ∃ w ∈ B_Z ω, Relation.ReflTransGen (fun u v : Fin d → ℤ =>
              u ∈ B_Z ω ∧ v ∈ B_Z ω ∧ rhoZ u v ≤ 8) z w ∧
              ((k : ℝ) + 1) ^ ((1 : ℝ) / (100 * (d : ℝ))) ≤ rhoZ w z) ≤
          bt.fc.C_sp * Real.exp (-bt.fc.c_sp * ((k : ℝ) + 1) ^ ξ_far) := by
        intro z _
        have ht := bt.hCompTail hL hN hβ hq0 hq1 hp0 hp_le hL100 s_mid B_tor hB_sub hBoot x₀ z
          (((k : ℝ) + 1) ^ ((1 : ℝ) / (100 * (d : ℝ)))) hh1
        have hpow_comb : (((k : ℝ) + 1) ^ ((1 : ℝ) / (100 * (d : ℝ)))) ^ bt.fc.γ_sp =
            ((k : ℝ) + 1) ^ ξ_far := by
          rw [← Real.rpow_mul (by positivity)]; congr 1; dsimp only [ξ_far]; ring
        rwa [hpow_comb] at ht
      have hexp_split : Real.exp (-bt.fc.c_sp * ((k : ℝ) + 1) ^ ξ_far) ≤
          Real.exp (-c_far * ((k : ℝ) + 1) ^ ξ_far) * Real.exp (-c_far * A ^ ξ_far) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have hA_pow : A ^ ξ_far ≤ ((k : ℝ) + 1) ^ ξ_far := Real.rpow_le_rpow (by linarith) hAk hξ_pos.le
        dsimp only [c_far]; nlinarith [bt.fc.hc_sp]
      calc cfgProb (L := L) (N := N) (hd := bt.hd) β q (EvK k)
          ≤ ∑ z ∈ cubeZ x₀ (k + 1), _ := h2
        _ ≤ ∑ _z ∈ cubeZ x₀ (k + 1), (bt.fc.C_sp * Real.exp (-bt.fc.c_sp * ((k : ℝ) + 1) ^ ξ_far)) :=
            Finset.sum_le_sum hz_bd
        _ = ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ d * (bt.fc.C_sp * Real.exp (-bt.fc.c_sp * ((k : ℝ) + 1) ^ ξ_far)) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_cubeZ]; push_cast; ring
        _ ≤ ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ d * (bt.fc.C_sp * (Real.exp (-c_far * ((k : ℝ) + 1) ^ ξ_far) *
              Real.exp (-c_far * A ^ ξ_far))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split bt.fc.hC_sp.le) (by positivity)
        _ = bt.fc.C_sp * shell k * Real.exp (-c_far * A ^ ξ_far) := by dsimp only [shell]; ring
    · have hzero : cfgProb (L := L) (N := N) (hd := bt.hd) β q (EvK k) = 0 := by
        unfold cfgProb; apply Finset.sum_eq_zero; intro ω _
        simp [EvK, hAk]
      rw [hzero]; have := bt.fc.hC_sp; dsimp only [shell]; positivity
  calc cfgProb (L := L) (N := N) (hd := bt.hd) β q _
      ≤ ∑ k ∈ Finset.range (L / 4 + 3), cfgProb (L := L) (N := N) (hd := bt.hd) β q (EvK k) := h1
    _ ≤ ∑ k ∈ Finset.range (L / 4 + 3), (bt.fc.C_sp * shell k * Real.exp (-c_far * A ^ ξ_far)) :=
        Finset.sum_le_sum hK_bd
    _ = (bt.fc.C_sp * ∑ k ∈ Finset.range (L / 4 + 3), shell k) * Real.exp (-c_far * A ^ ξ_far) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (bt.fc.C_sp * ∑' k : ℕ, shell k) * Real.exp (-c_far * A ^ ξ_far) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_left _ bt.fc.hC_sp.le
        exact hsum_shell.sum_le_tsum _ (fun k _ => by dsimp only [shell]; positivity)
    _ ≤ C_far * Real.exp (-c_far * A ^ ξ_far) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_far]; linarith) (Real.exp_pos _).le

/-! ## Section 3: Master Improved Bootstrap Package (`β^(-d^2)` Regular Slices) -/

/-- Master improved torus bootstrap combining `torus_bootstrap_and_eq18` with `2d`-set
`returnRate_absorption`, yielding `C_loc * A^d * β^(-d^2) + C_far * exp(-c_far * A^ξ_far)`
regular-slice failure probabilities at every layer and every radius `1 ≤ A ≤ L/100 - 1`. -/
theorem torus_bootstrap_improved {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (bt : BootToolkit d) (B₀ C₁ C_loc C_far c_far ξ_far : ℝ),
      1 ≤ B₀ ∧ 0 < C₁ ∧ 0 < C_loc ∧ 0 < C_far ∧ 0 < c_far ∧ 0 < ξ_far ∧
      ∀ {β : ℝ} (hβ1 : 1 ≤ β), B₀ ≤ β →
        ∃ L₀ : ℝ, 100 ≤ L₀ ∧
          ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N), 6 ∣ N →
            L₀ ≤ (L : ℝ) →
            max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ) →
            ∀ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1), 1 / (L : ℝ) ≤ q →
              -- (a) Original sparse bootstrap with `p = β^(-9/10)`:
              (∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
                F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
                cfgProb (L := L) (N := N) (hd := bt.hd) β q
                  (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card) ∧
              -- (b) Bounded-set Eq. (18) for `1 ≤ |T₀| ≤ 2`:
              (∀ (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty),
                T₀.card ≤ 2 →
                returnRate hL bt.hd hN β q s₀ T₀ +
                cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
                  dirichletT hL bt.hd hN β q s₀ T₀ ω
                    ((mkKilledData hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀)) ≤
                C₁ * β ^ (-(d : ℝ) / 2)) ∧
              -- (c) Single-site blocked probability bound:
              (∀ (s : Fin (numLayers d N)) (x : Tor d L),
                cfgProb (L := L) (N := N) (hd := bt.hd) β q
                  (fun ω => x ∈ blockedEAt hL bt.hd hN s ω) ≤ C₁ * β ^ (-(d : ℝ) / 2)) ∧
              -- (d) Improved regular-slice failure bound with `β^(-d^2)`!
              (∀ (s_mid : Fin (numLayers d N)) (B_tor : SwCfg d L N bt.hd → Finset (Tor d L)),
                (∀ ω, B_tor ω ⊆ blockedEAt hL bt.hd hN s_mid ω) →
                ∀ (x₀ : Fin d → ℤ) {A : ℝ}, 1 ≤ A → 100 * (A + 1) ≤ (L : ℝ) →
                cfgProb (L := L) (N := N) (hd := bt.hd) β q
                  (fun ω => ¬ regSliceZ bt.fc.Mstar (liftBlocked (L := L) x₀ (B_tor ω)) x₀ A) ≤
                C_loc * A ^ d * β ^ (-((d : ℝ) ^ 2)) + C_far * Real.exp (-c_far * A ^ ξ_far)) := by
  obtain ⟨bt, B₀_orig, C₁, hB0_orig, hC₁, hBootOrig⟩ := torus_bootstrap_and_eq18 hd3
  obtain ⟨K_abs, hKabs, hAbs⟩ := returnRate_absorption bt
  obtain ⟨C_far, hCfar, hc_far, hξ_far, hFar⟩ := cfgProb_farEvent_le bt
  let C_A : ℝ := max bt.A₀_all bt.C_prop
  have hCA1 : 1 ≤ C_A := le_trans bt.hC_prop (le_max_right _ _)
  obtain ⟨C_e1, hCe1, he1⟩ := exists_C_exp_neg_rpow_le bt.hc_prop zero_lt_one (show 0 ≤ 4 * (d : ℝ) / 5 by positivity)
  have hc2_pos : 0 < bt.fc.c_sp * C_A ^ bt.fc.ξ_sp :=
    mul_pos bt.fc.hc_sp (Real.rpow_pos_of_pos (by linarith) _)
  obtain ⟨C_e2, hCe2, he2⟩ := exists_C_exp_neg_rpow_le hc2_pos bt.fc.hξ_sp (show 0 ≤ 4 * (d : ℝ) / 5 by positivity)
  let C_δ : ℝ := C_e1 + 1 + bt.fc.C_sp * C_A ^ d + bt.fc.C_sp * C_e2
  let C₂d : ℝ := K_abs * (C_δ + 2 * (d : ℝ) + 8 * (d : ℝ) * bt.fc.C_dual + 2 * (d : ℝ))
  have hC₂d_pos : 0 < C₂d := by
    have := bt.fc.hC_sp; have := bt.fc.hC_dual; have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr bt.hd
    positivity
  let C_loc : ℝ := (23 : ℝ) ^ d * (Nat.choose ((2 * bt.fc.Mstar + 1) ^ d) (2 * d) : ℝ) * C₂d ^ (2 * d) + 1
  have hCloc_pos : 0 < C_loc := by positivity
  let B_p0 : ℝ := bt.fc.p₀_sp ^ (-(10 : ℝ) / 9)
  let B₀ : ℝ := max B₀_orig B_p0
  have hB0_ge1 : 1 ≤ B₀ := hB0_orig.trans (le_max_left _ _)
  refine ⟨bt, B₀, C₁, C_loc, C_far, bt.fc.c_sp / 2, bt.fc.γ_sp / (100 * (d : ℝ)),
    hB0_ge1, hC₁, hCloc_pos, hCfar, hc_far, hξ_far, ?_⟩
  intro β hβ1 hβ
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hβ_orig : B₀_orig ≤ β := (le_max_left _ _).trans hβ
  have hp_le_p0 : β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp := by
    have hβ_p0 : B_p0 ≤ β := (le_max_right _ _).trans hβ
    have hBp0_pos : 0 < B_p0 := Real.rpow_pos_of_pos bt.fc.hp₀_pos _
    have h1 := (Real.rpow_le_rpow_iff_of_neg hβpos hBp0_pos (by norm_num : (-(9 : ℝ) / 10) < 0)).mpr hβ_p0
    have h2 : B_p0 ^ (-(9 : ℝ) / 10) = bt.fc.p₀_sp := by
      unfold B_p0; rw [← Real.rpow_mul bt.fc.hp₀_pos.le]; norm_num
    linarith only [h1, h2]
  obtain ⟨L₀_orig, hL0_orig, hBootL⟩ := hBootOrig hβ1 hβ_orig
  let A_boot : ℝ := C_A * β
  let L₀ : ℝ := max L₀_orig (max (100 * (A_boot + 1)) β)
  refine ⟨L₀, hL0_orig.trans (le_max_left _ _), ?_⟩
  intro L N _ hL hN hN6 hL_ge hN_ge q hq0 hq1 hq_lo
  have hL_orig : L₀_orig ≤ (L : ℝ) := (le_max_left _ _).trans hL_ge
  have hLA_boot : 100 * (A_boot + 1) ≤ (L : ℝ) := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL_ge
  have hL_ge_β : β ≤ (L : ℝ) := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL_ge
  have hL100_R : (100 : ℝ) ≤ (L : ℝ) := hL0_orig.trans hL_orig
  have hL100 : 100 ≤ L := by exact_mod_cast hL100_R
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ) := (le_max_left _ _).trans hN_ge
  have hN_huge : (d : ℝ) * (L : ℝ) ^ d * β * β ^ d ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge
  obtain ⟨hBoot_all, hEq18, hBlk1⟩ := hBootL hL hN hN6 hL_orig hN_ge hq0 hq1 hq_lo
  refine ⟨hBoot_all, hEq18, hBlk1, ?_⟩
  -- Step 1: Derive `returnRate s F ≤ C₂d * β^(-d/2)` for ANY `F` with `F.card = 2 * d`:
  have hRet2d : ∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)), F.card = 2 * d →
      returnRate hL bt.hd hN β q s F ≤ C₂d * β ^ (-(d : ℝ) / 2) := by
    intro s F hFcard
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    have hA_all : bt.A₀_all ≤ A_boot := by
      calc bt.A₀_all ≤ bt.A₀_all * β := by nlinarith [bt.hA₀_all_ge1]
        _ ≤ C_A * β := mul_le_mul_of_nonneg_right (le_max_left _ _) hβpos.le
    have hA_prop : bt.C_prop * β ≤ A_boot := mul_le_mul_of_nonneg_right (le_max_right _ _) hβpos.le
    have habs := (hAbs hL hN hN6 hβ1 hq0 hq1 hN_big hA_all hA_prop hLA_boot
      (Real.rpow_nonneg hβpos.le _) hp_le_p0 hBoot_all s F hFne).1
    have hD_nn : 0 ≤ cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
        dirichletT hL bt.hd hN β q s F ω
          ((mkKilledData hL bt.hd hN hβpos hq0 hq1 s F hFne ω).f - etaT F)) := by
      apply cfgExp_nonneg hβpos hN hq0.le hq1.le; intro ω
      have hsq : normSqT ((mkKilledData hL bt.hd hN hβpos hq0 hq1 s F hFne ω).f - etaT F) =
          ipT ((mkKilledData hL bt.hd hN hβpos hq0 hq1 s F hFne ω).f - etaT F)
            ((mkKilledData hL bt.hd hN hβpos hq0 hq1 s F hFne ω).f - etaT F) := by
        unfold normSqT ipT; simp_rw [sq]
      exact le_trans (mul_nonneg hq0.le (hsq ▸ normSqT_nonneg _))
        ((mkKilledData hL bt.hd hN hβpos hq0 hq1 s F hFne ω).hD_coercive _)
    have hr_le : returnRate hL bt.hd hN β q s F ≤ K_abs * ((Real.exp (-bt.c_prop * β) +
          (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * A_boot ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
          bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_boot ^ bt.fc.ξ_sp)) +
        (F.card : ℝ) * β ^ (-(d : ℝ) / 2) +
        (4 * (F.card : ℝ) ^ 2 * bt.fc.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ))) / ((F.card : ℝ) * β) +
        (F.card : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q) :=
      (le_add_of_nonneg_right (div_nonneg hD_nn (by positivity))).trans habs
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have hδ_le : Real.exp (-bt.c_prop * β) + (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A_boot ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_boot ^ bt.fc.ξ_sp) ≤
        C_δ * β ^ (-(d : ℝ) / 2) := by
      have hβ_45 : β ^ (-4 * (d : ℝ) / 5) ≤ β ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
      have h1 : Real.exp (-bt.c_prop * β) ≤ C_e1 * β ^ (-4 * (d : ℝ) / 5) := by
        have := he1 β hβ1; simpa [Real.rpow_one, neg_div, neg_mul] using this
      have h2 : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) ≤ 1 * β ^ (-4 * (d : ℝ) / 5) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hdiv : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) ≤ β ^ (-(d : ℝ)) := by
          rw [div_le_iff₀ hNpos, Real.rpow_neg hβpos.le, Real.rpow_natCast,
            mul_comm ((β ^ d)⁻¹), ← div_eq_mul_inv, le_div_iff₀ (pow_pos hβpos d)]
          exact hN_huge
        have hpow : β ^ (-(d : ℝ)) ≤ β ^ (-4 * (d : ℝ) / 5) :=
          Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
        linarith
      have h3 : bt.fc.C_sp * A_boot ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) =
          bt.fc.C_sp * C_A ^ d * β ^ (-4 * (d : ℝ) / 5) := by
        have hp2d : (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) = β ^ (-9 * (d : ℝ) / 5) := by
          rw [← Real.rpow_natCast _ (2 * d), ← Real.rpow_mul hβpos.le]; congr 1; push_cast; ring
        have hAd : A_boot ^ d = C_A ^ d * β ^ (d : ℝ) := by unfold A_boot; rw [mul_pow, Real.rpow_natCast]
        rw [hAd, hp2d]
        calc bt.fc.C_sp * (C_A ^ d * β ^ (d : ℝ)) * β ^ (-9 * (d : ℝ) / 5)
            = bt.fc.C_sp * C_A ^ d * (β ^ (d : ℝ) * β ^ (-9 * (d : ℝ) / 5)) := by ring
          _ = bt.fc.C_sp * C_A ^ d * β ^ (-4 * (d : ℝ) / 5) := by rw [← Real.rpow_add hβpos]; congr 2; ring
      have h4 : bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_boot ^ bt.fc.ξ_sp) ≤
          bt.fc.C_sp * C_e2 * β ^ (-4 * (d : ℝ) / 5) := by
        have hmul_pow : -bt.fc.c_sp * A_boot ^ bt.fc.ξ_sp = -(bt.fc.c_sp * C_A ^ bt.fc.ξ_sp) * β ^ bt.fc.ξ_sp := by
          unfold A_boot; rw [Real.mul_rpow (by linarith) hβpos.le]; ring
        rw [hmul_pow]
        have h4'' : Real.exp (-(bt.fc.c_sp * C_A ^ bt.fc.ξ_sp) * β ^ bt.fc.ξ_sp) ≤ C_e2 * β ^ (-4 * (d : ℝ) / 5) := by
          simpa [neg_div, neg_mul] using he2 β hβ1
        calc _ ≤ bt.fc.C_sp * (C_e2 * β ^ (-4 * (d : ℝ) / 5)) := mul_le_mul_of_nonneg_left h4'' bt.fc.hC_sp.le
          _ = _ := by ring
      have hCδ_pos : 0 < C_δ := by unfold C_δ; have := bt.fc.hC_sp; positivity
      have hsum45 : Real.exp (-bt.c_prop * β) + (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * A_boot ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
          bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_boot ^ bt.fc.ξ_sp) ≤ C_δ * β ^ (-4 * (d : ℝ) / 5) := by
        unfold C_δ; linarith
      exact hsum45.trans (mul_le_mul_of_nonneg_left hβ_45 hCδ_pos.le)
    have hFcast : (F.card : ℝ) = 2 * (d : ℝ) := by exact_mod_cast hFcard
    have ht3 : (4 * (F.card : ℝ) ^ 2 * bt.fc.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ))) / ((F.card : ℝ) * β) =
        8 * (d : ℝ) * bt.fc.C_dual * β ^ (-(d : ℝ) / 2) := by
      have hsq : (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)) / β = β ^ (-(d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le, ← Real.rpow_sub_one hβpos.ne']
        congr 1; ring
      have hm_ne : (F.card : ℝ) ≠ 0 := by rw [hFcast]; positivity
      have heq : (4 * (F.card : ℝ) ^ 2 * bt.fc.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ))) / ((F.card : ℝ) * β) =
          4 * (F.card : ℝ) * bt.fc.C_dual * ((Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)) / β) := by field_simp
      rw [heq, hsq, hFcast]; ring
    have ht4 : (F.card : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q ≤ 2 * (d : ℝ) * β ^ (-(d : ℝ) / 2) := by
      have hinv_q : 1 / q ≤ (L : ℝ) := by
        rw [div_le_iff₀ hq0]; have := (div_le_iff₀ hL_pos).mp hq_lo; linarith
      have hL_pow : (L : ℝ) ^ (1 - (d : ℝ)) ≤ β ^ (-(d : ℝ) / 2) := by
        calc (L : ℝ) ^ (1 - (d : ℝ)) ≤ β ^ (1 - (d : ℝ)) :=
              (Real.rpow_le_rpow_iff_of_neg hL_pos hβpos (by linarith : 1 - (d : ℝ) < 0)).mpr hL_ge_β
          _ ≤ β ^ (-(d : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
      rw [hFcast]
      calc 2 * (d : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q
          = 2 * (d : ℝ) * (L : ℝ) ^ (-(d : ℝ)) * (1 / q) := by ring
        _ ≤ 2 * (d : ℝ) * (L : ℝ) ^ (-(d : ℝ)) * (L : ℝ) :=
            mul_le_mul_of_nonneg_left hinv_q (by positivity)
        _ = 2 * (d : ℝ) * ((L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(d : ℝ))) := by rw [Real.rpow_one]; ring
        _ = 2 * (d : ℝ) * (L : ℝ) ^ (1 - (d : ℝ)) := by rw [← Real.rpow_add hL_pos, sub_eq_add_neg]
        _ ≤ 2 * (d : ℝ) * β ^ (-(d : ℝ) / 2) := mul_le_mul_of_nonneg_left hL_pow (by positivity)
    refine hr_le.trans ?_
    have hsum : (Real.exp (-bt.c_prop * β) + (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * A_boot ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
          bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_boot ^ bt.fc.ξ_sp)) +
        (F.card : ℝ) * β ^ (-(d : ℝ) / 2) +
        (4 * (F.card : ℝ) ^ 2 * bt.fc.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ))) / ((F.card : ℝ) * β) +
        (F.card : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q ≤
        (C_δ + 2 * (d : ℝ) + 8 * (d : ℝ) * bt.fc.C_dual + 2 * (d : ℝ)) * β ^ (-(d : ℝ) / 2) := by
      rw [ht3, hFcast]; rw [hFcast] at ht4; linarith only [hδ_le, ht4]
    calc K_abs * _ ≤ K_abs * ((C_δ + 2 * (d : ℝ) + 8 * (d : ℝ) * bt.fc.C_dual + 2 * (d : ℝ)) * β ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hsum hKabs.le
      _ = C₂d * β ^ (-(d : ℝ) / 2) := by dsimp only [C₂d]; ring
  -- Step 2: Combine `cfgProb_nearEvent_le` and `cfgProb_farEvent_le` for any slice `s_mid`, `x₀`, `A`:
  intro s_mid B_tor hB_sub x₀ A hA1 hLA
  have hBlk2d : ∀ F : Finset (Tor d L), F.card = 2 * d →
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => F ⊆ blockedEAt hL bt.hd hN s_mid ω) ≤ C₂d ^ (2 * d) * β ^ (-((d : ℝ) ^ 2)) := by
    intro F hFcard
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := cfgProb_blockedEAt_le_returnRate_pow_at hL bt.hd hN hβpos hq0.le hq1.le s_mid F hFne
    rw [hFcard] at h1
    have h2 := hRet2d s_mid F hFcard
    have hr_nn := returnRate_nonneg hL bt.hd hN hβpos hq0.le hq1.le s_mid F
    refine h1.trans ((pow_le_pow_left₀ hr_nn h2 (2 * d)).trans_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast (β ^ (-(d : ℝ) / 2)) (2 * d), ← Real.rpow_mul hβpos.le]
    congr 2; push_cast; ring
  have hsplit : ∀ ω, ¬ regSliceZ bt.fc.Mstar (liftBlocked (L := L) x₀ (B_tor ω)) x₀ A →
      (∃ z : Fin d → ℤ, rhoZ z x₀ ≤ 11 * A ∧
        2 * d ≤ ((liftBlocked (L := L) x₀ (B_tor ω)).filter (fun w => rhoZ w z ≤ (bt.fc.Mstar : ℝ))).card) ∨
      (∃ z ∈ liftBlocked (L := L) x₀ (B_tor ω), 10 * A < rhoZ z x₀ ∧
        ∃ w ∈ liftBlocked (L := L) x₀ (B_tor ω),
          Relation.ReflTransGen (fun u v : Fin d → ℤ =>
            u ∈ liftBlocked (L := L) x₀ (B_tor ω) ∧
            v ∈ liftBlocked (L := L) x₀ (B_tor ω) ∧ rhoZ u v ≤ 8) z w ∧
          (1 + rhoZ z x₀) ^ ((1 : ℝ) / (100 * (d : ℝ))) < rhoZ w z) := by
    intro ω hnot
    by_contra hor; push Not at hor
    apply hnot; constructor
    · intro z hz; exact hor.1 z hz
    · intro z hz h10 w hw hreach; exact hor.2 z hz h10 w hw hreach
  have hnear := cfgProb_nearEvent_le hL bt.hd hN hβpos hq0.le hq1.le hA1 hL100 (by positivity)
    bt.fc.Mstar s_mid B_tor hB_sub hBlk2d x₀
  have hfar := hFar hL hN hβpos hq0.le hq1.le hA1 hL100 (Real.rpow_nonneg hβpos.le _) hp_le_p0
    s_mid B_tor hB_sub (hBoot_all s_mid) x₀
  have hnear' : ((23 : ℝ) ^ d * (Nat.choose ((2 * bt.fc.Mstar + 1) ^ d) (2 * d) : ℝ)) * A ^ d *
      (C₂d ^ (2 * d) * β ^ (-((d : ℝ) ^ 2))) ≤ C_loc * A ^ d * β ^ (-((d : ℝ) ^ 2)) := by
    have heq : ((23 : ℝ) ^ d * (Nat.choose ((2 * bt.fc.Mstar + 1) ^ d) (2 * d) : ℝ)) * A ^ d *
        (C₂d ^ (2 * d) * β ^ (-((d : ℝ) ^ 2))) =
        ((23 : ℝ) ^ d * (Nat.choose ((2 * bt.fc.Mstar + 1) ^ d) (2 * d) : ℝ) * C₂d ^ (2 * d)) *
        A ^ d * β ^ (-((d : ℝ) ^ 2)) := by ring
    rw [heq]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hβpos.le _)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) d)
    dsimp only [C_loc]; linarith
  exact ((cfgProb_mono hβpos hN hq0.le hq1.le hsplit).trans
    (cfgProb_or_le hβpos hN hq0.le hq1.le _ _)).trans (sum_mono_pair (hnear.trans hnear') hfar)

/-! ## Section 4: Improved `nashGood` and Slice-Pairing Bounds -/

/-- Markov bound on `¬ nashGood` using an arbitrary uniform `regSliceZ` failure bound `regErr`. -/
theorem cfgProb_not_nashGood_of_reg {d L N : ℕ} [NeZero L] (bt : BootToolkit d) (hL : Even L) (hN : 0 < N)
    {β q A regErr : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (x₀ : Fin d → ℤ)
    (hReg : ∀ (s : Fin (numLayers d N)),
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => ¬ regSliceZ bt.fc.Mstar
          (liftBlocked (L := L) x₀ (blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) s ω)) x₀ A) ≤
      regErr)
    (s_start : Fin (numLayers d N)) {R : ℕ} (hR : 0 < R) :
    cfgProb (L := L) (N := N) (hd := bt.hd) β q
      (fun ω => ¬ nashGood hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) x₀ A bt.M_nash s_start R ω) ≤
      10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + regErr) := by
  let P := softPins d L N ∪ testPins s₀ T₀
  have hM_le : bt.M_nash ≤ bt.fc.Mstar := bt.hfc_M ▸ bt.fc.hMstar_nash
  let badR : SwCfg d L N bt.hd → Fin R → Prop := fun ω r =>
    ¬ (JumpFreeRound hL bt.hd hN P ω (cycLayer s_start (2 * d * r.val)) ∧
       nashSparseT (blockedAtLayer hL bt.hd hN P (cycLayer s_start (2 * d * r.val)) ω)
         x₀ A bt.M_nash (L / 4 + 2))
  have hmarkov : ((R : ℝ) / 10) * cfgProb (L := L) (N := N) (hd := bt.hd) β q
      (fun ω => ¬ nashGood hL bt.hd hN P x₀ A bt.M_nash s_start R ω) ≤
      ∑ r : Fin R, cfgProb (L := L) (N := N) (hd := bt.hd) β q (fun ω => badR ω r) := by
    have hpt : ∀ ω : SwCfg d L N bt.hd,
        ((R : ℝ) / 10) * (if ¬ nashGood hL bt.hd hN P x₀ A bt.M_nash s_start R ω then (1 : ℝ) else 0) ≤
          ∑ r : Fin R, (if badR ω r then (1 : ℝ) else 0) := by
      intro ω; rw [Finset.sum_boole]
      by_cases hng : ¬ nashGood hL bt.hd hN P x₀ A bt.M_nash s_start R ω
      · rw [ite_eq_left_iff.mpr (fun h => absurd hng h), mul_one]
        exact le_of_lt (lt_of_not_ge hng)
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hng), mul_zero]
        exact Nat.cast_nonneg _
    have hLHS : ((R : ℝ) / 10) * cfgProb (L := L) (N := N) (hd := bt.hd) β q
          (fun ω => ¬ nashGood hL bt.hd hN P x₀ A bt.M_nash s_start R ω) =
        cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
          ((R : ℝ) / 10) * (if ¬ nashGood hL bt.hd hN P x₀ A bt.M_nash s_start R ω then (1 : ℝ) else 0)) := by
      rw [cfgExp_const_mul, cfgExp_indicator_eq_cfgProb]
    calc ((R : ℝ) / 10) * cfgProb (L := L) (N := N) (hd := bt.hd) β q
          (fun ω => ¬ nashGood hL bt.hd hN P x₀ A bt.M_nash s_start R ω)
        = cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
            ((R : ℝ) / 10) * (if ¬ nashGood hL bt.hd hN P x₀ A bt.M_nash s_start R ω then (1 : ℝ) else 0)) := hLHS
      _ ≤ cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω => ∑ r : Fin R, if badR ω r then (1 : ℝ) else 0) :=
          cfgExp_mono hβ hN hq0 hq1 hpt
      _ = ∑ r : Fin R, cfgProb (L := L) (N := N) (hd := bt.hd) β q (fun ω => badR ω r) := by
          rw [cfgExp_sum_fin]; apply Finset.sum_congr rfl; intro r _
          exact cfgExp_indicator_eq_cfgProb β q _
  have hterm : ∀ r : Fin R,
      cfgProb (L := L) (N := N) (hd := bt.hd) β q (fun ω => badR ω r) ≤
        (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + regErr := by
    intro r
    set s_r := cycLayer s_start (2 * d * r.val)
    have himp : ∀ ω, badR ω r →
        ¬ JumpFreeRound hL bt.hd hN P ω s_r ∨
        ¬ regSliceZ bt.fc.Mstar (liftBlocked (L := L) x₀ (blockedAtLayer hL bt.hd hN P s_r ω)) x₀ A := by
      intro ω hb
      by_cases hjf : JumpFreeRound hL bt.hd hN P ω s_r
      · right; intro hreg; exact hb ⟨hjf, regSliceZ_imp_nashSparseT hM_le hreg⟩
      · exact Or.inl hjf
    exact ((cfgProb_mono hβ hN hq0 hq1 himp).trans (cfgProb_or_le hβ hN hq0 hq1 _ _)).trans
      (sum_mono_pair (cfgProb_not_jumpFreeRound_le hL bt.hd hN hβ hq0 hq1 P s_r) (hReg s_r))
  have hsum := hmarkov.trans (Finset.sum_le_sum (fun r _ => hterm r))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have h10 : ((R : ℝ) / 10) * cfgProb (L := L) (N := N) (hd := bt.hd) β q
      (fun ω => ¬ nashGood hL bt.hd hN P x₀ A bt.M_nash s_start R ω) ≤
      ((R : ℝ) / 10) * (10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + regErr)) := by linarith
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (R : ℝ) / 10)).mp h10

/-- Improved slice-pairing theorem: identical to `cfgExp_slice_pairing` in `TorusBootstrap.lean`,
but parameterized by any uniform `regSliceZ` failure bound `regErr` (plugged with
`C_loc * A^d * β^(-d^2) + C_far * exp(-c_far * A^ξ_far)`!). -/
theorem cfgExp_slice_pairing_improved {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N)
    {β q A s p_boot regErr : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hA_all : bt.A₀_all ≤ A) (hs1 : 1 ≤ s) (hsA : s ≤ A)
    (hLA : 100 * (A + 1) ≤ (L : ℝ))
    (hp0 : 0 ≤ p_boot) (hp_le : p_boot ≤ bt.fc.p₀_sp)
    (hBoot_all : ∀ (s_l : Fin (numLayers d N)) (F : Finset (Tor d L)),
      F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => F ⊆ blockedEAt hL bt.hd hN s_l ω) ≤ p_boot ^ F.card)
    (s₀ : Fin (numLayers d N)) (T₀ T₁ : Finset (Tor d L))
    (bwd : Bool) (s₁ s_blk : Fin (numLayers d N)) {R₁ : ℕ} (hR₁ : 2 ≤ R₁)
    (hScale : ((R₁ : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤ (3 : ℝ) ^ ((d : ℝ) / 2) * s ^ (-(d : ℝ)))
    (hBlkEq : ∀ ω, JumpFreeRound hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) ω s_blk →
      blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) s_blk ω =
      blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀)
        (if bwd then s₁ else cycLayer s₁ (2 * d * R₁)) ω)
    (hStart_nb : ∀ ω, ∀ v ∈ T₁,
      v ∉ blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀)
        (if bwd then cycLayer s₁ (2 * d * R₁) else s₁) ω)
    (hReg : ∀ (x₀ : Fin d → ℤ) (s_l : Fin (numLayers d N)),
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => ¬ regSliceZ bt.fc.Mstar
          (liftBlocked (L := L) x₀ (blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) s_l ω)) x₀ A) ≤
      regErr)
    {exitBound : ℝ}
    (hExit : ∀ x₀ : Fin d → ℤ,
      cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
        if bwd then exitMassBwd hL bt.hd hN β (softPins d L N ∪ testPins s₀ T₀) ω x₀ A s₁ (2 * d * R₁) (redT x₀)
        else exitMass hL bt.hd hN β (softPins d L N ∪ testPins s₀ T₀) ω x₀ A s₁ (2 * d * R₁) (redT x₀)) ≤ exitBound)
    (Y_raw : SwCfg d L N bt.hd → Tor d L → ℝ) (hY_bd : ∀ ω v, |Y_raw ω v| ≤ 1) :
    let P := softPins d L N ∪ testPins s₀ T₀
    let M_seg := fun ω =>
      if bwd then (extSegMat hL bt.hd hN β P ω s₁ (2 * d * R₁))ᵀ
      else extSegMat hL bt.hd hN β P ω s₁ (2 * d * R₁)
    let E_dir := cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
      if JumpFreeRound hL bt.hd hN P ω s_blk then
        dirAll (blockedAtLayer hL bt.hd hN P s_blk ω) (Y_raw ω) else 0)
    let errBad := exitBound + 11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + regErr)
    cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω => ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω)) ≤
      (T₁.card : ℝ) * errBad +
      Real.sqrt ((T₁.card : ℝ) ^ 2 * bt.fc.C_dual * s ^ ((2 : ℝ) - (d : ℝ)) * E_dir) +
      bt.fc.C_dual * (T₁.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
        Real.sqrt (cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω => normSqT (Y_raw ω))) := by
  let hd := bt.hd
  intro P M_seg E_dir errBad
  have hA_nash : bt.A₀_nash ≤ A := (le_max_left _ _).trans hA_all
  have hA_flow : bt.fc.A₀_flow ≤ A := (le_max_right _ _).trans hA_all
  have hA1 : 1 ≤ A := bt.hA₀_all_ge1.trans hA_all
  have hM_le : bt.M_nash ≤ bt.fc.Mstar := bt.hfc_M ▸ bt.fc.hMstar_nash
  have hK_pos : 0 < 2 * d * R₁ := by have := bt.hd; positivity
  have hL100 : 100 ≤ L := by exact_mod_cast (show (100 : ℝ) ≤ (L : ℝ) by linarith)
  have hRL_ge : A + 2 ≤ ((L / 4 + 2 : ℕ) : ℝ) := by
    have : L < 4 * (L / 4 + 1) := by omega
    have hcast : (L : ℝ) < 4 * ((L / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast ⊢; linarith
  have hRL_lt : ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) / 2 := by
    have : 2 * (L / 4 + 2) < L := by omega
    have hcast : (2 : ℝ) * ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast this
    linarith
  let m := T₁.card
  let eT : Fin m ≃ {v : Tor d L // v ∈ T₁} := (Fintype.equivFinOfCardEq (Fintype.card_coe T₁)).symm
  let x : Fin m → (Fin d → ℤ) := fun i => liftT (L := L) 0 (eT i).1
  have hx_red : ∀ i : Fin m, redT (L := L) (x i) = (eT i).1 := fun i => redT_liftT 0 (eT i).1
  let B_tor : SwCfg d L N hd → Finset (Tor d L) := fun ω => blockedAtLayer hL hd hN P s_blk ω
  let Good : SwCfg d L N hd → Fin m → Prop := fun ω i =>
    JumpFreeRound hL hd hN P ω s_blk ∧
    nashGood hL hd hN P (x i) A bt.M_nash s₁ R₁ ω ∧
    regSliceZ bt.fc.Mstar (liftBlocked (L := L) (x i) (B_tor ω)) (x i) A
  let M_box : SwCfg d L N hd → Fin m → Matrix (Tor d L) (Tor d L) ℝ := fun ω i =>
    if bwd then (extSegBox hL hd hN β P ω (x i) A s₁ (2 * d * R₁))ᵀ
    else extSegBox hL hd hN β P ω (x i) A s₁ (2 * d * R₁)
  let sourceMass : SwCfg d L N hd → Fin m → (Fin d → ℤ) → ℝ := fun ω i y =>
    if Good ω i ∧ y ∈ cubeZ (x i) (L / 4 + 2) ∧ rhoZ y (x i) ≤ A ∧ redT (L := L) y ∉ B_tor ω then
      M_box ω i (redT (L := L) y) (redT (L := L) (x i))
    else 0
  let Y_jf : SwCfg d L N hd → Tor d L → ℝ := fun ω =>
    if JumpFreeRound hL hd hN P ω s_blk then Y_raw ω else 0
  have hMbox_nn : ∀ ω i v w, 0 ≤ M_box ω i v w := fun ω i v w => by
    unfold M_box; split_ifs
    · exact extSegBox_nonneg hL hd hN hβ P ω (x i) A s₁ (2 * d * R₁) w v
    · exact extSegBox_nonneg hL hd hN hβ P ω (x i) A s₁ (2 * d * R₁) v w
  have hsrc_reg : ∀ ω i y, sourceMass ω i y ≠ 0 →
      regSliceZ bt.fc.Mstar (liftBlocked (L := L) (x i) (B_tor ω)) (x i) A ∧
      rhoZ y (x i) ≤ A ∧ redT (L := L) y ∉ B_tor ω := by
    intro ω i y hne
    have hcond : Good ω i ∧ y ∈ cubeZ (x i) (L / 4 + 2) ∧ rhoZ y (x i) ≤ A ∧ redT (L := L) y ∉ B_tor ω := by
      by_contra h; exact hne (by unfold sourceMass; simp [h])
    exact ⟨hcond.1.2.2, hcond.2.2.1, hcond.2.2.2⟩
  have hsrc_bounds : ∀ ω i, (Function.support (sourceMass ω i)).Finite ∧
      (∀ y : Fin d → ℤ, 0 ≤ sourceMass ω i y ∧ sourceMass ω i y ≤ bt.fc.C₀_flow * s ^ (-(d : ℝ))) ∧
      (∑' y : Fin d → ℤ, sourceMass ω i y) ≤ 1 := by
    intro ω i
    refine ⟨(cubeZ (x i) (L / 4 + 2)).finite_toSet.subset (fun y hy => by
      by_contra hnot; simp only [Finset.mem_coe] at hnot; exact hy (by unfold sourceMass; simp [hnot])), ?_, ?_⟩
    · intro y; unfold sourceMass
      split_ifs with hcond
      · refine ⟨hMbox_nn ω i _ _, ?_⟩
        have hy_box : redT (L := L) y ∈ boxT (x i) A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rhoT_redT_le_rhoZ y (x i)).trans hcond.2.2.1⟩
        have hx_box : redT (L := L) (x i) ∈ boxT (x i) A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [rhoT_self]; linarith⟩
        have hyn : redT (L := L) y ∉ blockedAtLayer hL hd hN P (if bwd then s₁ else cycLayer s₁ (2 * d * R₁)) ω := by
          rw [← hBlkEq ω hcond.1.1]; exact hcond.2.2.2
        have hxn : redT (L := L) (x i) ∉ blockedAtLayer hL hd hN P (if bwd then cycLayer s₁ (2 * d * R₁) else s₁) ω := by
          rw [hx_red]; exact hStart_nb ω _ (eT i).2
        have hpt_bd : M_box ω i (redT (L := L) y) (redT (L := L) (x i)) ≤
            bt.C_pt * ((R₁ : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
          unfold M_box; cases bwd
          · simp only [Bool.false_eq_true, ite_false] at hyn hxn ⊢
            exact bt.hNash hL hN hβ hN_big s₀ T₀ ω (x i) hA_nash hRL_ge hRL_lt s₁ hR₁ hcond.1.2.1
              (redT (L := L) (x i)) hx_box (redT (L := L) y) hy_box hxn hyn
          · simp only [ite_true] at hyn hxn ⊢
            exact bt.hNash hL hN hβ hN_big s₀ T₀ ω (x i) hA_nash hRL_ge hRL_lt s₁ hR₁ hcond.1.2.1
              (redT (L := L) y) hy_box (redT (L := L) (x i)) hx_box hyn hxn
        calc M_box ω i (redT (L := L) y) (redT (L := L) (x i))
            ≤ bt.C_pt * ((R₁ : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := hpt_bd
          _ ≤ bt.C_pt * ((3 : ℝ) ^ ((d : ℝ) / 2) * s ^ (-(d : ℝ))) :=
              mul_le_mul_of_nonneg_left hScale bt.hC_pt.le
          _ = (bt.C_pt * (3 : ℝ) ^ ((d : ℝ) / 2)) * s ^ (-(d : ℝ)) := by ring
          _ ≤ bt.fc.C₀_flow * s ^ (-(d : ℝ)) := by
              rw [bt.hfc_C]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)
      · exact ⟨le_rfl, mul_nonneg (by linarith [bt.fc.hC₀_flow]) (Real.rpow_nonneg (by linarith) _)⟩
    · rw [tsum_eq_sum (s := cubeZ (x i) (L / 4 + 2)) (fun y hy => by unfold sourceMass; simp [hy])]
      have hinj_c : Set.InjOn (redT (L := L)) (cubeZ (x i) (L / 4 + 2) : Set (Fin d → ℤ)) := by
        intro a ha b hb hab
        have ha' : rhoZ a (x i) < (L : ℝ) / 2 := lt_of_le_of_lt (mem_cubeZ_iff_rhoZ_le.mp ha) hRL_lt
        have hb' : rhoZ b (x i) < (L : ℝ) / 2 := lt_of_le_of_lt (mem_cubeZ_iff_rhoZ_le.mp hb) hRL_lt
        rw [← liftT_redT (L := L) ha', ← liftT_redT (L := L) hb', hab]
      calc ∑ y ∈ cubeZ (x i) (L / 4 + 2), sourceMass ω i y
          ≤ ∑ y ∈ cubeZ (x i) (L / 4 + 2), M_box ω i (redT (L := L) y) (redT (L := L) (x i)) := by
            apply Finset.sum_le_sum; intro y _; unfold sourceMass; split_ifs <;> [exact le_rfl; exact hMbox_nn ω i _ _]
        _ = ∑ v ∈ (cubeZ (x i) (L / 4 + 2)).image (redT (L := L)), M_box ω i v (redT (L := L) (x i)) :=
            (Finset.sum_image (f := fun v => M_box ω i v (redT (L := L) (x i))) hinj_c).symm
        _ ≤ ∑ v : Tor d L, M_box ω i v (redT (L := L) (x i)) :=
            Finset.sum_le_univ_sum_of_nonneg (fun v => hMbox_nn ω i v _)
        _ ≤ 1 := by
            unfold M_box; split_ifs
            · exact extSegBox_row_sum_le hL hd hN hβ P ω (x i) A s₁ (2 * d * R₁) _
            · exact extSegBox_col_sum_le hL hd hN hβ P ω (x i) A s₁ (2 * d * R₁) _
  obtain ⟨_, hPairGen, _⟩ :=
    bt.hFlow hL hN hβ hq0 hq1 hA_flow hs1 hsA hLA hp0 hp_le s_blk B_tor
      (fun ω => blockedAtLayer_subset_blockedEAt hL hd hN s₀ s_blk T₀ ω)
      (hBoot_all s_blk) x sourceMass hsrc_reg hsrc_bounds Y_jf
  let Λ : SwCfg d L N hd → Fin m → Tor d L → ℝ := fun ω i v =>
    ∑' y : Fin d → ℤ, if redT (L := L) y = v then sourceMass ω i y else 0
  have hΛ_good : ∀ ω i, Good ω i → ∀ v : Tor d L, Λ ω i v = M_box ω i v (redT (L := L) (x i)) := by
    intro ω i hG v
    unfold Λ
    rw [tsum_eq_sum (s := cubeZ (x i) (L / 4 + 2)) (fun y hy => by
      split_ifs <;> [unfold sourceMass; rfl]; simp [hy])]
    by_cases hv_box : v ∈ boxT (x i) A
    · have hv_rho : rhoT v (redT (L := L) (x i)) ≤ A := (Finset.mem_filter.mp hv_box).2
      let y₀ := liftT (L := L) (x i) v
      have hy₀_rho : rhoZ y₀ (x i) ≤ A := by rw [rhoZ_liftT]; exact hv_rho
      have hy₀_cube : y₀ ∈ cubeZ (x i) (L / 4 + 2) := by rw [mem_cubeZ_iff_rhoZ_le]; linarith
      have hy₀_red : redT (L := L) y₀ = v := redT_liftT (x i) v
      rw [Finset.sum_eq_single y₀]
      · simp only [hy₀_red, ite_true]; unfold sourceMass
        by_cases hvB : v ∈ B_tor ω
        · simp only [hG, hy₀_cube, hy₀_rho, hy₀_red, hvB, not_true_eq_false, and_false, ite_false]
          have hv_end : v ∈ blockedAtLayer hL hd hN P (if bwd then s₁ else cycLayer s₁ (2 * d * R₁)) ω := by
            rw [← hBlkEq ω hG.1]; exact hvB
          have hxn_start : redT (L := L) (x i) ∉ blockedAtLayer hL hd hN P (if bwd then cycLayer s₁ (2 * d * R₁) else s₁) ω := by
            rw [hx_red]; exact hStart_nb ω _ (eT i).2
          symm; unfold M_box; cases bwd
          · simp only [Bool.false_eq_true, ite_false] at hv_end hxn_start ⊢
            have h0 := extSegBox_mulVec_zero_on_blocked hL hd hN β s₀ T₀ ω (x i) A s₁ (2 * d * R₁)
              (fun z => if z = redT (L := L) (x i) then (1 : ℝ) else 0)
              (fun z hz => by split_ifs with heq; exact absurd (heq ▸ hz) hxn_start; rfl) v hv_end
            simpa [Matrix.mulVec, dotProduct] using h0
          · simp only [ite_true] at hv_end hxn_start ⊢
            have h0 := extSegBox_transpose_mulVec_zero_on_blocked hL hd hN β s₀ T₀ ω (x i) A s₁ (2 * d * R₁)
              (fun z => if z = redT (L := L) (x i) then (1 : ℝ) else 0)
              (fun z hz => by split_ifs with heq; exact absurd (heq ▸ hz) hxn_start; rfl) v hv_end
            simpa [Matrix.mulVec, dotProduct] using h0
        · simp [hG, hy₀_cube, hy₀_rho, hy₀_red, hvB]
      · intro y hy hne
        have hne_red : redT (L := L) y ≠ v := by
          intro hred; apply hne
          have hy' : rhoZ y (x i) < (L : ℝ) / 2 := lt_of_le_of_lt (mem_cubeZ_iff_rhoZ_le.mp hy) hRL_lt
          rw [← liftT_redT (L := L) hy', hred]
        simp [hne_red]
      · intro h; exact absurd hy₀_cube h
    · have hsum0 : ∑ y ∈ cubeZ (x i) (L / 4 + 2), (if redT (L := L) y = v then sourceMass ω i y else 0) = 0 := by
        apply Finset.sum_eq_zero; intro y _
        split_ifs with hred
        · unfold sourceMass; split_ifs with hcond
          · exfalso; apply hv_box; rw [← hred]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rhoT_redT_le_rhoZ y (x i)).trans hcond.2.2.1⟩
          · rfl
        · rfl
      rw [hsum0]; symm; unfold M_box; split_ifs
      · exact extSegBox_zero_of_not_mem_boxT_right hL hd hN β P ω (x i) A s₁ hK_pos hv_box
      · exact extSegBox_zero_of_not_mem_boxT_left hL hd hN β P ω (x i) A s₁ hK_pos hv_box
  have hpt_decomp : ∀ ω : SwCfg d L N hd,
      ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω) ≤
        (∑ i : Fin m, (if Good ω i then
            (if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
             else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i)))
          else 1)) +
        |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v| := by
    intro ω
    have hMseg_nn : ∀ v w, 0 ≤ M_seg ω v w := fun v w => by
      unfold M_seg; split_ifs
      · exact (extSegMat_doubly_stoch hL hd hN hβ P ω s₁ (2 * d * R₁)).1 w v
      · exact (extSegMat_doubly_stoch hL hd hN hβ P ω s₁ (2 * d * R₁)).1 v w
    have hMseg_col : ∀ w, ∑ v : Tor d L, M_seg ω v w = 1 := fun w => by
      unfold M_seg; split_ifs
      · exact (extSegMat_doubly_stoch hL hd hN hβ P ω s₁ (2 * d * R₁)).2.1 w
      · exact (extSegMat_doubly_stoch hL hd hN hβ P ω s₁ (2 * d * R₁)).2.2 w
    have hMbox_le : ∀ i v w, M_box ω i v w ≤ M_seg ω v w := fun i v w => by
      unfold M_box M_seg; split_ifs
      · exact extSegBox_le_extSegMat hL hd hN hβ P ω (x i) A s₁ (2 * d * R₁) w v
      · exact extSegBox_le_extSegMat hL hd hN hβ P ω (x i) A s₁ (2 * d * R₁) v w
    have hvec_eq : ∀ v : Tor d L, (M_seg ω *ᵥ etaT T₁) v = ∑ i : Fin m, M_seg ω v (redT (L := L) (x i)) := by
      intro v; simp only [Matrix.mulVec, dotProduct, etaT]
      rw [← Finset.sum_subset (s₁ := T₁) (Finset.subset_univ _)]
      · symm
        refine Finset.sum_bij (fun i _ => (eT i).1) (fun i _ => (eT i).2)
          (fun a _ b _ h => eT.injective (Subtype.ext h))
          (fun w hw => ⟨eT.symm ⟨w, hw⟩, Finset.mem_univ _, by simp⟩)
          (fun i _ => by rw [hx_red, ite_eq_left_iff.mpr (fun h => absurd (eT i).2 h), mul_one])
      · intro w _ hw; simp [hw]
    have hLHS_eq : ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω) =
        ∑ i : Fin m, ∑ v : Tor d L, M_seg ω v (redT (L := L) (x i)) * Y_raw ω v := by
      unfold ipT; simp_rw [hvec_eq, Finset.sum_mul]; exact Finset.sum_comm
    have hΛ_sum_eq : ∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v =
        ∑ i : Fin m, ∑ v : Tor d L, Λ ω i v * Y_jf ω v := by
      simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    have hdiff_le : ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω) - ∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v ≤
        ∑ i : Fin m, (if Good ω i then
            (if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
             else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i)))
          else 1) := by
      rw [hLHS_eq, hΛ_sum_eq, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro i _
      by_cases hG : Good ω i
      · simp only [hG, ite_true]
        have hY_eq : Y_jf ω = Y_raw ω := by simp [Y_jf, hG.1]
        rw [hY_eq, ← Finset.sum_sub_distrib]
        calc ∑ v : Tor d L, (M_seg ω v (redT (L := L) (x i)) * Y_raw ω v - Λ ω i v * Y_raw ω v)
            = ∑ v : Tor d L, (M_seg ω v (redT (L := L) (x i)) - M_box ω i v (redT (L := L) (x i))) * Y_raw ω v := by
              apply Finset.sum_congr rfl; intro v _; rw [hΛ_good ω i hG v]; ring
          _ ≤ ∑ v : Tor d L, (M_seg ω v (redT (L := L) (x i)) - M_box ω i v (redT (L := L) (x i))) := by
              apply Finset.sum_le_sum; intro v _
              have hnn : 0 ≤ M_seg ω v (redT (L := L) (x i)) - M_box ω i v (redT (L := L) (x i)) :=
                sub_nonneg.mpr (hMbox_le i v _)
              have hy1 : Y_raw ω v ≤ 1 := (le_abs_self _).trans (hY_bd ω v)
              nlinarith
          _ = 1 - ∑ v : Tor d L, M_box ω i v (redT (L := L) (x i)) := by
              rw [Finset.sum_sub_distrib, hMseg_col]
          _ ≤ if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
              else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i)) := by
              have hsub := Finset.sum_le_univ_sum_of_nonneg (s := boxT (x i) A)
                (fun v => hMbox_nn ω i v (redT (L := L) (x i)))
              cases bwd <;> simp [M_box, exitMass, exitMassBwd, Matrix.transpose_apply] at hsub ⊢ <;> linarith
      · simp only [hG, ite_false]
        have hΛ0 : ∀ v, Λ ω i v = 0 := fun v => by unfold Λ sourceMass; simp [hG]
        simp_rw [hΛ0, zero_mul, Finset.sum_const_zero, sub_zero]
        calc ∑ v : Tor d L, M_seg ω v (redT (L := L) (x i)) * Y_raw ω v
            ≤ ∑ v : Tor d L, M_seg ω v (redT (L := L) (x i)) := by
              apply Finset.sum_le_sum; intro v _
              have hy1 : Y_raw ω v ≤ 1 := (le_abs_self _).trans (hY_bd ω v)
              nlinarith [hMseg_nn v (redT (L := L) (x i))]
          _ = 1 := hMseg_col _
    linarith [le_abs_self (∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v)]
  have herr_exp : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      ∑ i : Fin m, (if Good ω i then
          (if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
           else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i)))
        else 1)) ≤ (m : ℝ) * errBad := by
    rw [cfgExp_sum_fin]
    have hEach : ∀ i : Fin m,
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          if Good ω i then
            (if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
             else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i)))
          else 1) ≤ errBad := by
      intro i
      have hle_sum : ∀ ω : SwCfg d L N hd,
          (if Good ω i then
            (if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
             else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i)))
          else 1) ≤
          (if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
           else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))) +
          (if ¬ Good ω i then (1 : ℝ) else 0) := by
        intro ω
        have hex_nn : 0 ≤ if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
            else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i)) := by
          split_ifs
          · exact exitMassBwd_nonneg hL hd hN hβ P ω (x i) A s₁ (2 * d * R₁) _
          · exact exitMass_nonneg hL hd hN hβ P ω (x i) A s₁ (2 * d * R₁) _
        by_cases hG : Good ω i
        · simp only [hG, not_true_eq_false, ite_true, ite_false, add_zero, le_rfl]
        · simp only [hG, not_false_eq_true, ite_false, ite_true]; linarith only [hex_nn]
      have hbad_prob : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ¬ Good ω i) ≤
          11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + regErr) := by
        have hor : ∀ ω, ¬ Good ω i →
            (¬ JumpFreeRound hL hd hN P ω s_blk ∨ ¬ nashGood hL hd hN P (x i) A bt.M_nash s₁ R₁ ω) ∨
            ¬ regSliceZ bt.fc.Mstar (liftBlocked (L := L) (x i) (B_tor ω)) (x i) A := by
          intro ω hng; by_contra h; push Not at h; exact hng ⟨h.1.1, h.1.2, h.2⟩
        have h1 := (cfgProb_mono hβ hN hq0 hq1 hor).trans (cfgProb_or_le hβ hN hq0 hq1 _ _)
        have h2 := cfgProb_or_le hβ hN hq0 hq1
          (fun ω => ¬ JumpFreeRound hL hd hN P ω s_blk)
          (fun ω => ¬ nashGood hL hd hN P (x i) A bt.M_nash s₁ R₁ ω)
        have h_jf := cfgProb_not_jumpFreeRound_le hL hd hN hβ hq0 hq1 P s_blk
        have h_ng : cfgProb (L := L) (N := N) (hd := hd) β q
            (fun ω => ¬ nashGood hL hd hN P (x i) A bt.M_nash s₁ R₁ ω) ≤
            10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + regErr) :=
          cfgProb_not_nashGood_of_reg bt hL hN hβ hq0 hq1 s₀ T₀ (x i) (hReg (x i)) s₁ (R := R₁) (by omega)
        have h_reg : cfgProb (L := L) (N := N) (hd := hd) β q
            (fun ω => ¬ regSliceZ bt.fc.Mstar (liftBlocked (L := L) (x i) (B_tor ω)) (x i) A) ≤ regErr :=
          hReg (x i) s_blk
        linarith only [h1, h2, h_jf, h_ng, h_reg]
      calc cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => if Good ω i then _ else 1)
          ≤ cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
              (if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
               else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))) +
              (if ¬ Good ω i then (1 : ℝ) else 0)) := cfgExp_mono hβ hN hq0 hq1 hle_sum
        _ = cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
              if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
              else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))) +
            cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ¬ Good ω i) := by
            rw [cfgExp_add, cfgExp_indicator_eq_cfgProb]
        _ ≤ exitBound + 11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + regErr) := by
            exact sum_mono_pair (hExit (x i)) hbad_prob
    calc ∑ i : Fin m, _ ≤ ∑ _i : Fin m, errBad := Finset.sum_le_sum (fun i _ => hEach i)
      _ = (m : ℝ) * errBad := by simp
  have hYjf_dir : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => dirAll (B_tor ω) (Y_jf ω)) = E_dir := by
    unfold E_dir cfgExp; apply Finset.sum_congr rfl; intro ω _; congr 1
    by_cases h : JumpFreeRound hL hd hN P ω s_blk
    · simp [Y_jf, B_tor, h]
    · simp only [Y_jf, h, ite_false]; unfold dirAll; simp
  have hYjf_norm : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_jf ω)) ≤
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_raw ω)) := by
    apply cfgExp_mono hβ hN hq0 hq1; intro ω
    by_cases h : JumpFreeRound hL hd hN P ω s_blk
    · simp [Y_jf, h]
    · simp only [Y_jf, h, ite_false]; unfold normSqT; simp; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hstep1 : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω)) ≤
      (m : ℝ) * errBad +
      (Real.sqrt ((m : ℝ) ^ 2 * bt.fc.C_dual * s ^ ((2 : ℝ) - (d : ℝ)) * E_dir) +
        bt.fc.C_dual * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
          Real.sqrt (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_jf ω)))) := by
    calc cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω))
        ≤ cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            (∑ i : Fin m, (if Good ω i then
                (if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
                 else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i)))
              else 1)) + |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v|) :=
          cfgExp_mono hβ hN hq0 hq1 hpt_decomp
      _ = cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            ∑ i : Fin m, (if Good ω i then
                (if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
                 else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i)))
              else 1)) +
          cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v|) := cfgExp_add β q _ _
      _ ≤ (m : ℝ) * errBad +
          (Real.sqrt ((m : ℝ) ^ 2 * bt.fc.C_dual * s ^ ((2 : ℝ) - (d : ℝ)) *
              cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => dirAll (B_tor ω) (Y_jf ω))) +
            bt.fc.C_dual * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
              Real.sqrt (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_jf ω)))) := by
          exact sum_mono_pair herr_exp hPairGen
      _ = _ := by rw [hYjf_dir]
  have hnorm_term : bt.fc.C_dual * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
      Real.sqrt (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_jf ω))) ≤
      bt.fc.C_dual * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
      Real.sqrt (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_raw ω))) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hYjf_norm)
      (mul_nonneg (mul_nonneg bt.fc.hC_dual.le (Nat.cast_nonneg m)) (Real.rpow_nonneg (Nat.cast_nonneg L) _))
  linarith only [hstep1, hnorm_term]

end
end TothOCW
