import Mathlib
import Conjectures.EdgePublic.TothReturnEnergyAbsorption
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingRateScales
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingDissipation

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


namespace GoodTraj

section

variable {d L N j : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
variable {x y : Tor d L} {M' K_jump : ℕ}

/-! ## Section 1: Elementary `remExp` / `remProb` Helpers & General Cross-Term Pairing -/

set_option maxHeartbeats 700000 in
lemma remExp_add (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β q : ℝ)
    (f g : SwCfg d L N hd → ℝ) :
    γ.remExp β q (fun ω => f ω + g ω) = γ.remExp β q f + γ.remExp β q g := by
  unfold remExp; simp_rw [mul_add, Finset.sum_add_distrib]

set_option maxHeartbeats 700000 in
lemma remExp_const_mul (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β q c : ℝ)
    (f : SwCfg d L N hd → ℝ) :
    γ.remExp β q (fun ω => c * f ω) = c * γ.remExp β q f := by
  unfold remExp; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring

set_option maxHeartbeats 700000 in
lemma remExp_indicator_eq_remProb (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β q : ℝ)
    (P : SwCfg d L N hd → Prop) [DecidablePred P] :
    γ.remExp β q (fun ω => if P ω then (1 : ℝ) else 0) = γ.remProb β q P := by
  unfold remExp remProb; apply Finset.sum_congr rfl; intro ω _; by_cases hp : P ω <;> simp [hp]

set_option maxHeartbeats 700000 in
lemma remExp_sum_fin {m : ℕ} (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β q : ℝ)
    (f : Fin m → SwCfg d L N hd → ℝ) :
    γ.remExp β q (fun ω => ∑ i : Fin m, f i ω) = ∑ i : Fin m, γ.remExp β q (f i) := by
  unfold remExp; simp_rw [Finset.mul_sum]; exact Finset.sum_comm

set_option maxHeartbeats 700000 in
lemma remProb_or_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (P Q : SwCfg d L N hd → Prop) :
    γ.remProb β q (fun ω => P ω ∨ Q ω) ≤ γ.remProb β q P + γ.remProb β q Q := by
  unfold remProb; rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro ω _
  have hm := γ.remMass_nonneg hβ hq0 hq1 ω
  by_cases hp : P ω <;> by_cases hq : Q ω <;> simp [hp, hq] <;> linarith

set_option maxHeartbeats 700000 in
lemma remProb_not_and_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (P Q : SwCfg d L N hd → Prop) :
    γ.remProb β q (fun ω => ¬ (P ω ∧ Q ω)) ≤ γ.remProb β q (fun ω => ¬ P ω) + γ.remProb β q (fun ω => ¬ Q ω) :=
  (γ.remProb_mono hβ hq0 hq1 (fun _ h => not_and_or.mp h)).trans (γ.remProb_or_le hβ hq0 hq1 _ _)

set_option maxHeartbeats 700000 in
/-- Event that at most `R / 10` rounds out of `R` starting at `s_start` fail
`RemJumpFreeRound ∧ nashSparseT (occAt ∪ remBlockedAtLayer)`. -/
def remNashGood (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (P : Finset (VNet d L N)) (x₀ : Fin d → ℤ) (A : ℝ) (M_nash : ℕ)
    (s_start : Fin (numLayers d N)) (R : ℕ) (ω : SwCfg d L N hd) : Prop :=
  ((Finset.univ.filter (fun r : Fin R =>
    ¬ (γ.RemJumpFreeRound P ω (cycLayer s_start (2 * d * r.val)) ∧
       nashSparseT (γ.occAt (cycLayer s_start (2 * d * r.val)) ∪
         remBlockedAtLayer hL hd hN (Equiv.swap x y) P (cycLayer s_start (2 * d * r.val)) ω)
         x₀ A M_nash (L / 4 + 2)))).card : ℝ) ≤ (R : ℝ) / 10

set_option maxHeartbeats 700000 in
/-- Markov probability bound on `¬ remNashGood`: if `K_jump ≤ R / 20` (so at most `R / 20` rounds
have a deterministic `γ`-jump) and every round satisfies the `regSliceZ` failure bound `Δ_reg`,
then `remProb (¬ remNashGood) ≤ 20 * (d * L^d * β / N + Δ_reg)`. -/
lemma remProb_not_remNashGood_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) (x₀ : Fin d → ℤ) (A : ℝ) {M_nash Mstar : ℕ} (hM : M_nash ≤ Mstar)
    (s_start : Fin (numLayers d N)) {R : ℕ} (hRpos : 0 < R)
    (hno_seam : s_start.val + 2 * d * R ≤ numLayers d N)
    (hK_small : (K_jump : ℝ) ≤ (R : ℝ) / 20)
    {Δ_reg : ℝ}
    (hreg_all : ∀ r : Fin R,
      γ.remProb β q (fun ω => ¬ regSliceZ Mstar
        (liftBlocked (L := L) x₀ (γ.occAt (cycLayer s_start (2 * d * r.val)) ∪
          remBlockedAtLayer hL hd hN (Equiv.swap x y) P (cycLayer s_start (2 * d * r.val)) ω)) x₀ A) ≤ Δ_reg) :
    γ.remProb β q (fun ω => ¬ γ.remNashGood P x₀ A M_nash s_start R ω) ≤
      20 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + Δ_reg) := by
  let hasJ : Fin R → Prop := fun r =>
    ∃ k : Fin (2 * d), γ.isJumpLayer ⟨(cycLayer s_start (2 * d * r.val)).val + k.val, by
      have hcy : (cycLayer s_start (2 * d * r.val)).val = s_start.val + 2 * d * r.val :=
        Nat.mod_eq_of_lt (by have := r.isLt; have : 2 * d * r.val < 2 * d * R := Nat.mul_lt_mul_of_pos_left this (by omega); omega)
      have := k.isLt; have : 2 * d * (r.val + 1) ≤ 2 * d * R := Nat.mul_le_mul_left _ r.isLt
      rw [Nat.mul_add, mul_one] at this; omega⟩
  have hhasJ_card : (Finset.univ.filter hasJ).card ≤ K_jump := by
    have hex : ∀ r : Fin R, hasJ r → ∃ s : Fin (numLayers d N),
        γ.isJumpLayer s ∧ s_start.val + 2 * d * r.val ≤ s.val ∧ s.val < s_start.val + 2 * d * (r.val + 1) := by
      intro r hr; obtain ⟨k, hk⟩ := hr
      have hcy : (cycLayer s_start (2 * d * r.val)).val = s_start.val + 2 * d * r.val :=
        Nat.mod_eq_of_lt (by have := r.isLt; have : 2 * d * r.val < 2 * d * R := Nat.mul_lt_mul_of_pos_left this (by omega); omega)
      refine ⟨⟨(cycLayer s_start (2 * d * r.val)).val + k.val, _⟩, hk, by dsimp; omega, by
        dsimp; rw [hcy, Nat.mul_add, mul_one]; have := k.isLt; omega⟩
    let pick : Fin R → Fin (numLayers d N) := fun r => if hr : hasJ r then (hex r hr).choose else s_start
    have hinj : Set.InjOn pick (Finset.univ.filter hasJ) := by
      intro a ha b hb heq
      have hpa := (Finset.mem_filter.mp ha).2; have hpb := (Finset.mem_filter.mp hb).2
      have hsa := (hex a hpa).choose_spec; have hsb := (hex b hpb).choose_spec
      simp only [pick, hpa, hpb, dite_true] at heq
      have hval : (hex a hpa).choose.val = (hex b hpb).choose.val := congrArg Fin.val heq
      have hlt1 : 2 * d * a.val < 2 * d * (b.val + 1) := by omega
      have hlt2 : 2 * d * b.val < 2 * d * (a.val + 1) := by omega
      have h1 : a.val < b.val + 1 := Nat.lt_of_mul_lt_mul_left hlt1
      have h2 : b.val < a.val + 1 := Nat.lt_of_mul_lt_mul_left hlt2
      exact Fin.ext (by omega)
    rw [← Finset.card_image_of_injOn hinj]
    refine (Finset.card_le_card (fun s hs => ?_)).trans γ.card_isJumpLayer_le
    rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
    have hpr := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [pick, hpr, dite_true]; exact (hex r hpr).choose_spec.1⟩
  let randBad : Fin R → SwCfg d L N hd → Prop := fun r ω =>
    ¬ hasJ r ∧ ¬ (γ.RemJumpFreeRound P ω (cycLayer s_start (2 * d * r.val)) ∧
      nashSparseT (γ.occAt (cycLayer s_start (2 * d * r.val)) ∪
        remBlockedAtLayer hL hd hN (Equiv.swap x y) P (cycLayer s_start (2 * d * r.val)) ω)
        x₀ A M_nash (L / 4 + 2))
  -- Whenever `¬ remNashGood`, at least `R / 20` rounds satisfy `randBad r ω`!
  have hmarkov : ∀ ω, ¬ γ.remNashGood P x₀ A M_nash s_start R ω →
      (R : ℝ) / 20 ≤ ∑ r : Fin R, if randBad r ω then (1 : ℝ) else 0 := by
    intro ω hng
    unfold remNashGood at hng; rw [not_le] at hng
    have hsub : Finset.univ.filter (fun r : Fin R =>
        ¬ (γ.RemJumpFreeRound P ω (cycLayer s_start (2 * d * r.val)) ∧
           nashSparseT (γ.occAt (cycLayer s_start (2 * d * r.val)) ∪
             remBlockedAtLayer hL hd hN (Equiv.swap x y) P (cycLayer s_start (2 * d * r.val)) ω)
             x₀ A M_nash (L / 4 + 2))) ⊆
        Finset.univ.filter hasJ ∪ Finset.univ.filter (fun r : Fin R => randBad r ω) := by
      intro r hr; by_cases hj : hasJ r
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, (Finset.mem_filter.mp hr).2⟩)
    have hcle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcleR := (Nat.cast_le (α := ℝ)).mpr hcle
    rw [Nat.cast_add] at hcleR
    have hJleR : ((Finset.univ.filter hasJ).card : ℝ) ≤ (K_jump : ℝ) := by exact_mod_cast hhasJ_card
    have hsum_eq : (∑ r : Fin R, if randBad r ω then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun r : Fin R => randBad r ω)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hrb_prob : ∀ r : Fin R, γ.remProb β q (randBad r) ≤ (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + Δ_reg := by
    intro r; by_cases hj : hasJ r
    · have h0 : γ.remProb β q (randBad r) = 0 := by unfold remProb; apply Finset.sum_eq_zero; intro ω _; simp [randBad, hj]
      rw [h0]
      have hΔ0 : 0 ≤ Δ_reg := (γ.remProb_nonneg hβ hq0 hq1 _).trans (hreg_all r)
      positivity
    · have hcy : (cycLayer s_start (2 * d * r.val)).val = s_start.val + 2 * d * r.val :=
        Nat.mod_eq_of_lt (by have := r.isLt; have : 2 * d * r.val < 2 * d * R := Nat.mul_lt_mul_of_pos_left this (by omega); omega)
      have hsle : (cycLayer s_start (2 * d * r.val)).val + 2 * d ≤ numLayers d N := by
        rw [hcy]; have := r.isLt; have : 2 * d * (r.val + 1) ≤ 2 * d * R := Nat.mul_le_mul_left _ this
        rw [Nat.mul_add, mul_one] at this; omega
      have hnoj : ∀ k : Fin (2 * d), ¬ γ.isJumpLayer ⟨(cycLayer s_start (2 * d * r.val)).val + k.val, by have := k.isLt; omega⟩ :=
        fun k hk => hj ⟨k, hk⟩
      have h1 : γ.remProb β q (randBad r) ≤
          γ.remProb β q (fun ω => ¬ γ.RemJumpFreeRound P ω (cycLayer s_start (2 * d * r.val))) +
          γ.remProb β q (fun ω => ¬ regSliceZ Mstar
            (liftBlocked (L := L) x₀ (γ.occAt (cycLayer s_start (2 * d * r.val)) ∪
              remBlockedAtLayer hL hd hN (Equiv.swap x y) P (cycLayer s_start (2 * d * r.val)) ω)) x₀ A) := by
        refine (γ.remProb_mono hβ hq0 hq1 fun ω hω => ?_).trans (γ.remProb_or_le hβ hq0 hq1 _ _)
        by_contra h; push Not at h
        exact hω.2 ⟨h.1, regSliceZ_imp_nashSparseT hM h.2⟩
      exact h1.trans (sum_mono_pair (γ.remProb_not_remJumpFreeRound_le hβ hq0 hq1 P hsle hnoj) (hreg_all r))
  have hR_posR : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hRpos
  have havg : (R : ℝ) / 20 * γ.remProb β q (fun ω => ¬ γ.remNashGood P x₀ A M_nash s_start R ω) ≤
      (R : ℝ) * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + Δ_reg) := by
    calc (R : ℝ) / 20 * γ.remProb β q (fun ω => ¬ γ.remNashGood P x₀ A M_nash s_start R ω)
        = γ.remExp β q (fun ω => if ¬ γ.remNashGood P x₀ A M_nash s_start R ω then (R : ℝ) / 20 else 0) := by
          unfold remExp remProb; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _
          by_cases hg : γ.remNashGood P x₀ A M_nash s_start R ω <;> simp [hg,mul_comm]
      _ ≤ γ.remExp β q (fun ω => ∑ r : Fin R, if randBad r ω then (1 : ℝ) else 0) :=
          γ.remExp_mono hβ hq0 hq1 fun ω _ => by
            by_cases hg : γ.remNashGood P x₀ A M_nash s_start R ω
            · rw [if_neg (not_not.mpr hg)]
              apply Finset.sum_nonneg
              intro r _
              split_ifs <;> norm_num
            · rw [if_pos hg]
              exact hmarkov ω hg
      _ = ∑ r : Fin R, γ.remProb β q (randBad r) := by
          rw [γ.remExp_sum_fin]; apply Finset.sum_congr rfl; intro r _; exact γ.remExp_indicator_eq_remProb β q (randBad r)
      _ ≤ ∑ _r : Fin R, ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + Δ_reg) := Finset.sum_le_sum (fun r _ => hrb_prob r)
      _ = (R : ℝ) * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + Δ_reg) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

end

set_option maxHeartbeats 700000 in
/-- Unified cross-term slice pairing lemma: reduces ANY remaining-network cross term
`remExp (ipT (M_seg *ᵥ etaT T₁) Y_raw)` at slice `s_mid` to exit mass + bad-event probability +
`exists_remSliceFlow_package` energy bound (both general-`m` and sharp sparse-`T₁`). -/
lemma remExp_cross_slice_le {d L N j : ℕ} [NeZero L] {hL : Even L} {hd3 : 3 ≤ d} {hN : 0 < N}
    {x_pt y_pt : Tor d L} {M' K_jump : ℕ}
    (γ : GoodTraj d L N j hL (by omega) hN x_pt y_pt M' K_jump)
    (rf : RemFlowConsts d)
    (hFlow : ∀ {L' N' j' : ℕ} [NeZero L'] {hL' : Even L'} {hN' : 0 < N'} {xp yp : Tor d L'} {M'' Kj : ℕ}
        (γ' : GoodTraj d L' N' j' hL' (by omega) hN' xp yp M'' Kj), rf.M_sep ≤ M'' →
        ∀ {β q : ℝ}, 0 < β → 0 ≤ q → q ≤ 1 → ∀ {A s p' : ℝ}, rf.A₀_rem ≤ A → 1 ≤ s → s ≤ A →
        100 * (A + 1) ≤ (L' : ℝ) → 0 ≤ p' → p' ≤ rf.p₀_rem →
        ∀ (s_mid : Fin (numLayers d N')) (B_rem : SwCfg d L' N' (by omega) → Finset (Tor d L')),
        (∀ ω, B_rem ω ⊆ γ'.remBlockedEAt s_mid ω) →
        (∀ F : Finset (Tor d L'), F.Nonempty → sparseT (6 * (rf.M_sp : ℝ)) F →
          γ'.remProb β q (fun ω => F ⊆ γ'.remBlockedEAt s_mid ω) ≤ p' ^ F.card) →
        ∀ {m : ℕ} (x : Fin m → (Fin d → ℤ))
        (sourceMass : SwCfg d L' N' (by omega) → Fin m → (Fin d → ℤ) → ℝ),
        (∀ ω i y, sourceMass ω i y ≠ 0 →
          regSliceZ rf.Mstar (liftBlocked (L := L') (x i) (γ'.occAt s_mid ∪ B_rem ω)) (x i) A ∧
          rhoZ y (x i) ≤ A ∧ redT (L := L') y ∉ γ'.occAt s_mid ∪ B_rem ω) →
        (∀ ω i, (Function.support (sourceMass ω i)).Finite ∧
          (∀ y : Fin d → ℤ, 0 ≤ sourceMass ω i y ∧ sourceMass ω i y ≤ rf.C₀_rem * s ^ (-(d : ℝ))) ∧
          (∑' y : Fin d → ℤ, sourceMass ω i y) ≤ 1) →
        ∀ (Y : SwCfg d L' N' (by omega) → Tor d L' → ℝ),
        let B_tot := fun ω => γ'.occAt s_mid ∪ B_rem ω
        let Λ := fun (ω : SwCfg d L' N' (by omega)) (i : Fin m) (v : Tor d L') =>
          ∑' y : Fin d → ℤ, if redT (L := L') y = v then sourceMass ω i y else 0
        (∀ i : Fin m, γ'.remProb β q (fun ω => ¬ regSliceZ rf.Mstar (liftBlocked (L := L') (x i) (B_tot ω)) (x i) A) ≤
          rf.C_rem * A ^ d * p' ^ (2 * d - 1) + rf.C_rem * Real.exp (-rf.c_rem * A ^ rf.ξ_rem)) ∧
        (γ'.remExp β q (fun ω => |∑ v : Tor d L', (∑ i : Fin m, Λ ω i v) * Y ω v|) ≤
          Real.sqrt ((m : ℝ) ^ 2 * rf.C_dual * s ^ ((2 : ℝ) - (d : ℝ)) *
            γ'.remExp β q (fun ω => dirAll (B_tot ω) (Y ω))) +
          rf.C_dual * (m : ℝ) * (L' : ℝ) ^ (-(d : ℝ) / 2) *
            Real.sqrt (γ'.remExp β q (fun ω => normSqT (Y ω)))) ∧
        (Function.Injective (fun i => redT (L := L') (x i)) →
          (∀ z : Tor d L', ∀ r : ℝ, 0 ≤ r →
            ((Finset.univ.filter (fun i : Fin m => rhoT (redT (L := L') (x i)) z ≤ r)).card : ℝ) ≤
              (6 * (rf.M_sp : ℝ)) * (1 + r) ^ ((1 : ℝ) / 100)) →
          γ'.remExp β q (fun ω => |∑ v : Tor d L', (∑ i : Fin m, Λ ω i v) * Y ω v|) ≤
          Real.sqrt (200 * rf.C_dual * (6 * (rf.M_sp : ℝ)) * (m : ℝ) *
            (A ^ ((1 : ℝ) / 100) * s ^ ((2 : ℝ) - (d : ℝ)) +
             A ^ ((2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100) +
             A ^ ((1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100)) *
            γ'.remExp β q (fun ω => dirAll (B_tot ω) (Y ω))) +
          rf.C_dual * (m : ℝ) * (L' : ℝ) ^ (-(d : ℝ) / 2) *
            Real.sqrt (γ'.remExp β q (fun ω => normSqT (Y ω)))))
    (hM'_ge : rf.M_sep ≤ M') {β q A p' : ℝ} (hβ : 1 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hA : rf.A₀_rem ≤ A) (hA_sqβ : Real.sqrt β ≤ A) (hLA : 100 * (A + 1) ≤ (L : ℝ))
    (hp'0 : 0 ≤ p') (hp'_le : p' ≤ rf.p₀_rem)
    (s_mid : Fin (numLayers d N)) (B_rem : SwCfg d L N (by omega) → Finset (Tor d L))
    (hB_sub : ∀ ω, B_rem ω ⊆ γ.remBlockedEAt s_mid ω)
    (hBoot : ∀ F : Finset (Tor d L), F.Nonempty → sparseT (6 * (rf.M_sp : ℝ)) F →
      γ.remProb β q (fun ω => F ⊆ γ.remBlockedEAt s_mid ω) ≤ p' ^ F.card)
    (T₁ : Finset (Tor d L))
    (M_seg : SwCfg d L N (by omega) → Matrix (Tor d L) (Tor d L) ℝ)
    (hMseg_nn : ∀ ω, γ.isRemCfg ω → ∀ v u, 0 ≤ M_seg ω v u)
    (hMseg_col : ∀ ω, γ.isRemCfg ω → ∀ u ∈ T₁, ∑ v : Tor d L, M_seg ω v u ≤ 1)
    (M_box : SwCfg d L N (by omega) → Tor d L → Matrix (Tor d L) (Tor d L) ℝ)
    (hMbox_nn : ∀ ω, γ.isRemCfg ω → ∀ u ∈ T₁, ∀ v, 0 ≤ M_box ω u v u)
    (hMbox_le : ∀ ω, γ.isRemCfg ω → ∀ u ∈ T₁, ∀ v, M_box ω u v u ≤ M_seg ω v u)
    (hMbox_supp : ∀ ω, γ.isRemCfg ω → ∀ u ∈ T₁, ∀ v, v ∉ boxT (liftT (L := L) 0 u) A → M_box ω u v u = 0)
    (hMbox_zeroB : ∀ ω, γ.isRemCfg ω → ∀ u ∈ T₁, ∀ v ∈ γ.occAt s_mid ∪ B_rem ω, M_box ω u v u = 0)
    (Good : SwCfg d L N (by omega) → Tor d L → Prop)
    (JEv : SwCfg d L N (by omega) → Prop)
    (hGood_spec : ∀ ω, γ.isRemCfg ω → ∀ u ∈ T₁, Good ω u →
      JEv ω ∧
      regSliceZ rf.Mstar (liftBlocked (L := L) (liftT (L := L) 0 u) (γ.occAt s_mid ∪ B_rem ω)) (liftT (L := L) 0 u) A ∧
      ∀ v, M_box ω u v u ≤ rf.C₀_rem * (Real.sqrt β) ^ (-(d : ℝ)))
    (Y_raw : SwCfg d L N (by omega) → Tor d L → ℝ)
    (hY_bd : ∀ ω, γ.isRemCfg ω → ∀ v, |Y_raw ω v| ≤ 1)
    {exitBound badBound : ℝ}
    (hExit : ∀ u ∈ T₁, γ.remExp β q (fun ω => ∑ v : Tor d L, (M_seg ω v u - M_box ω u v u)) ≤ exitBound)
    (hBad : ∀ u ∈ T₁, γ.remProb β q (fun ω => ¬ Good ω u) ≤ badBound) :
    let B_tot := fun ω => γ.occAt s_mid ∪ B_rem ω
    let E_dir := γ.remExp β q (fun ω => if JEv ω then dirAll (B_tot ω) (Y_raw ω) else 0)
    let N_sq := γ.remExp β q (fun ω => normSqT (Y_raw ω))
    (γ.remExp β q (fun ω => ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω)) ≤
      (T₁.card : ℝ) * (exitBound + badBound) +
      Real.sqrt ((T₁.card : ℝ) ^ 2 * rf.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)) * E_dir) +
      rf.C_dual * (T₁.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_sq) ∧
    (sparseT (6 * (rf.M_sp : ℝ)) T₁ →
      γ.remExp β q (fun ω => ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω)) ≤
      (T₁.card : ℝ) * (exitBound + badBound) +
      Real.sqrt (200 * rf.C_dual * (6 * (rf.M_sp : ℝ)) * (T₁.card : ℝ) *
        (A ^ ((1 : ℝ) / 100) * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)) +
         A ^ ((2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100) +
         A ^ ((1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100)) * E_dir) +
      rf.C_dual * (T₁.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_sq) := by
  intro B_tot E_dir N_sq
  have hβpos : 0 < β := by linarith
  have hsqβ1 : 1 ≤ Real.sqrt β := by rw [Real.le_sqrt (by norm_num) hβpos.le]; linarith
  have hA1 : 1 ≤ A := rf.hA₀_rem.trans hA
  let m := T₁.card
  let eT : Fin m ≃ {u : Tor d L // u ∈ T₁} := (Fintype.equivFinOfCardEq (Fintype.card_coe T₁)).symm
  let x : Fin m → (Fin d → ℤ) := fun i => liftT (L := L) 0 (eT i).1
  have hx_red : ∀ i : Fin m, redT (L := L) (x i) = (eT i).1 := fun i => redT_liftT 0 (eT i).1
  have hx_inj : Function.Injective (fun i => redT (L := L) (x i)) := fun a b h => by
    simp only [hx_red] at h; exact eT.injective (Subtype.ext h)
  let sourceMass : SwCfg d L N (by omega) → Fin m → (Fin d → ℤ) → ℝ := fun ω i yZ =>
    if γ.isRemCfg ω ∧ Good ω (eT i).1 ∧ rhoZ yZ (x i) ≤ A then
      M_box ω (eT i).1 (redT (L := L) yZ) (eT i).1 else 0
  let Y_jf : SwCfg d L N (by omega) → Tor d L → ℝ := fun ω => if JEv ω then Y_raw ω else 0
  let Λ : SwCfg d L N (by omega) → Fin m → Tor d L → ℝ := fun ω i v =>
    ∑' yZ : Fin d → ℤ, if redT (L := L) yZ = v then sourceMass ω i yZ else 0
  have hA_lt_L2 : A < (L : ℝ) / 2 := by linarith
  have hΛ_good : ∀ ω, γ.isRemCfg ω → ∀ i : Fin m, Good ω (eT i).1 → ∀ v : Tor d L,
      Λ ω i v = M_box ω (eT i).1 v (eT i).1 := by
    intro ω hω i hG v
    unfold Λ
    by_cases hv : v ∈ boxT (L := L) (x i) A
    · have hv_le : rhoT v (redT (x i)) ≤ A := (Finset.mem_filter.mp hv).2
      have huniq : ∀ yZ : Fin d → ℤ, (if redT (L := L) yZ = v then sourceMass ω i yZ else 0) =
          if yZ = liftT (x i) v then M_box ω (eT i).1 v (eT i).1 else 0 := by
        intro yZ; by_cases hy : yZ = liftT (x i) v
        · subst hy; have hrz : rhoZ (liftT (x i) v) (x i) ≤ A := by rw [rhoZ_liftT]; exact hv_le
          simp [redT_liftT, sourceMass, hω, hG, hrz]
        · simp only [hy, ite_false]; split_ifs with hred
          · unfold sourceMass; split_ifs with hc
            · exfalso; apply hy; rw [← hred]; exact (liftT_redT (hc.2.2.trans_lt hA_lt_L2)).symm
            · rfl
          · rfl
      simp_rw [huniq, tsum_ite_eq]
    · have hzero : ∀ yZ : Fin d → ℤ, (if redT (L := L) yZ = v then sourceMass ω i yZ else 0) = 0 := by
        intro yZ; split_ifs with hred
        · unfold sourceMass; split_ifs with hc
          · exfalso; apply hv; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [← hred, rhoT_redT_eq_rhoZ (hc.2.2.trans_lt hA_lt_L2)]; exact hc.2.2
          · rfl
        · rfl
      simp_rw [hzero, tsum_zero]; exact (hMbox_supp ω hω _ (eT i).2 v hv).symm
  have hsrc_reg : ∀ ω i yZ, sourceMass ω i yZ ≠ 0 →
      regSliceZ rf.Mstar (liftBlocked (L := L) (x i) (B_tot ω)) (x i) A ∧
      rhoZ yZ (x i) ≤ A ∧ redT (L := L) yZ ∉ B_tot ω := by
    intro ω i yZ hnz
    have hc : γ.isRemCfg ω ∧ Good ω (eT i).1 ∧ rhoZ yZ (x i) ≤ A := by
      by_contra h; exact hnz (by simp [sourceMass, h])
    have hsp := hGood_spec ω hc.1 (eT i).1 (eT i).2 hc.2.1
    refine ⟨hsp.2.1, hc.2.2, fun hmem => hnz ?_⟩
    simp only [sourceMass, hc, and_self, ite_true]
    exact hMbox_zeroB ω hc.1 _ (eT i).2 _ hmem
  have hsrc_bounds : ∀ ω i, (Function.support (sourceMass ω i)).Finite ∧
      (∀ yZ : Fin d → ℤ, 0 ≤ sourceMass ω i yZ ∧ sourceMass ω i yZ ≤ rf.C₀_rem * (Real.sqrt β) ^ (-(d : ℝ))) ∧
      (∑' yZ : Fin d → ℤ, sourceMass ω i yZ) ≤ 1 := by
    intro ω i
    have hfin : (Function.support (sourceMass ω i)).Finite :=
      (cubeZ (x i) (Nat.ceil A)).finite_toSet.subset fun yZ hy => by
        have hc : γ.isRemCfg ω ∧ Good ω (eT i).1 ∧ rhoZ yZ (x i) ≤ A := by
          by_contra h; exact hy (by simp [sourceMass, h])
        exact Finset.mem_coe.mpr (mem_cubeZ_iff_rhoZ_le.mpr (hc.2.2.trans (Nat.le_ceil A)))
    refine ⟨hfin, fun yZ => ?_, ?_⟩
    · unfold sourceMass; split_ifs with hc
      · exact ⟨hMbox_nn ω hc.1 _ (eT i).2 _, (hGood_spec ω hc.1 _ (eT i).2 hc.2.1).2.2 _⟩
      · exact ⟨le_rfl, mul_nonneg (by linarith [rf.hC₀_rem]) (Real.rpow_nonneg (Real.sqrt_nonneg β) _)⟩
    · by_cases hc : γ.isRemCfg ω ∧ Good ω (eT i).1
      · have hsum_eq : (∑' yZ : Fin d → ℤ, sourceMass ω i yZ) = ∑ v : Tor d L, M_box ω (eT i).1 v (eT i).1 := by
          rw [tsum_eq_sum (s := (boxT (L := L) (x i) A).image (liftT (x i)))]
          · rw [Finset.sum_image (fun a _ b _ h => liftT_injective (L := L) (x i) h)]
            rw [← Finset.sum_subset (Finset.subset_univ (boxT (L := L) (x i) A))]
            · apply Finset.sum_congr rfl; intro v hv
              have hrz : rhoZ (liftT (x i) v) (x i) ≤ A := by rw [rhoZ_liftT]; exact (Finset.mem_filter.mp hv).2
              simp [sourceMass, hc.1, hc.2, hrz, redT_liftT]
            · intro v _ hv; exact hMbox_supp ω hc.1 _ (eT i).2 v hv
          · intro yZ hy; unfold sourceMass; split_ifs with h1
            · exfalso; apply hy
              refine Finset.mem_image.mpr ⟨redT (L := L) yZ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                liftT_redT (h1.2.2.trans_lt hA_lt_L2)⟩
              rw [rhoT_redT_eq_rhoZ (h1.2.2.trans_lt hA_lt_L2)]; exact h1.2.2
            · rfl
        rw [hsum_eq]
        exact (Finset.sum_le_sum (fun v _ => hMbox_le ω hc.1 _ (eT i).2 v)).trans (hMseg_col ω hc.1 _ (eT i).2)
      · have h0 : ∀ yZ, sourceMass ω i yZ = 0 := fun yZ => by
          unfold sourceMass
          split_ifs with h1
          · exact absurd ⟨h1.1, h1.2.1⟩ hc
          · rfl
        simp [h0]
  obtain ⟨_, hPairGen, hPairSp⟩ := hFlow γ hM'_ge hβpos hq0 hq1 hA hsqβ1 hA_sqβ hLA hp'0 hp'_le
    s_mid B_rem hB_sub hBoot x sourceMass hsrc_reg hsrc_bounds Y_jf
  -- Pointwise decomposition on `γ.isRemCfg ω`:
  have hpt : ∀ ω, γ.isRemCfg ω →
      ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω) ≤
        (∑ i : Fin m, ∑ v : Tor d L, (M_seg ω v (eT i).1 - M_box ω (eT i).1 v (eT i).1)) +
        (∑ i : Fin m, if ¬ Good ω (eT i).1 then (1 : ℝ) else 0) +
        |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v| := by
    intro ω hω
    have hLHS_eq : ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω) =
        ∑ i : Fin m, ∑ v : Tor d L, M_seg ω v (eT i).1 * Y_raw ω v := by
      have hvec : ∀ v, (M_seg ω *ᵥ etaT T₁) v = ∑ i : Fin m, M_seg ω v (eT i).1 := fun v => by
        simp only [Matrix.mulVec, dotProduct, etaT]
        rw [← Finset.sum_subset (s₁ := T₁) (Finset.subset_univ _)]
        · rw [← Finset.sum_attach T₁]; exact (Fintype.sum_equiv eT _ _ (fun i => by simp [(eT i).2])).symm
        · intro u _ hu; simp [hu]
      unfold ipT; simp_rw [hvec, Finset.sum_mul]; exact Finset.sum_comm
    have hΛ_eq : ∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v =
        ∑ i : Fin m, ∑ v : Tor d L, Λ ω i v * Y_jf ω v := by simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    have hdiff : ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω) - ∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v ≤
        (∑ i : Fin m, ∑ v : Tor d L, (M_seg ω v (eT i).1 - M_box ω (eT i).1 v (eT i).1)) +
        (∑ i : Fin m, if ¬ Good ω (eT i).1 then (1 : ℝ) else 0) := by
      rw [hLHS_eq, hΛ_eq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro i _
      by_cases hG : Good ω (eT i).1
      · simp only [hG, not_true_eq_false, ite_false, add_zero]
        have hJ : Y_jf ω = Y_raw ω := by simp [Y_jf, (hGood_spec ω hω _ (eT i).2 hG).1]
        rw [hJ, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum; intro v _
        rw [hΛ_good ω hω i hG v]
        have hnn : 0 ≤ M_seg ω v (eT i).1 - M_box ω (eT i).1 v (eT i).1 := sub_nonneg.mpr (hMbox_le ω hω _ (eT i).2 v)
        have hy1 : Y_raw ω v ≤ 1 := (le_abs_self _).trans (hY_bd ω hω v)
        rw [← sub_mul]
        exact mul_le_of_le_one_right hnn hy1
      · simp only [hG, not_false_eq_true, ite_true]
        have hΛ0 : ∀ v, Λ ω i v = 0 := fun v => by unfold Λ sourceMass; simp [hG]
        simp_rw [hΛ0, zero_mul, Finset.sum_const_zero, sub_zero]
        have h1 : ∑ v : Tor d L, M_seg ω v (eT i).1 * Y_raw ω v ≤ 1 :=
          (Finset.sum_le_sum (fun v _ => by
            have hy1 : Y_raw ω v ≤ 1 := (le_abs_self _).trans (hY_bd ω hω v)
            exact mul_le_of_le_one_right (hMseg_nn ω hω v (eT i).1) hy1)).trans (hMseg_col ω hω _ (eT i).2)
        have h2 : 0 ≤ ∑ v : Tor d L, (M_seg ω v (eT i).1 - M_box ω (eT i).1 v (eT i).1) :=
          Finset.sum_nonneg (fun v _ => sub_nonneg.mpr (hMbox_le ω hω _ (eT i).2 v))
        linarith only [h1,h2]
    linarith only [hdiff,le_abs_self (∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v)]
  have hDir_eq : γ.remExp β q (fun ω => dirAll (B_tot ω) (Y_jf ω)) = E_dir := by
    unfold remExp E_dir; apply Finset.sum_congr rfl; intro ω _; congr 1
    by_cases hJ : JEv ω <;> simp [Y_jf, hJ, dirAll]
  have hNorm_le : γ.remExp β q (fun ω => normSqT (Y_jf ω)) ≤ N_sq :=
    γ.remExp_mono hβpos hq0 hq1 fun ω _ => by
      by_cases hJ : JEv ω
      · simp [Y_jf, hJ]
      · simp only [Y_jf, hJ, ite_false]; have : normSqT (0 : Tor d L → ℝ) = 0 := by unfold normSqT; simp
        rw [this]; exact normSqT_nonneg _
  have hMain : γ.remExp β q (fun ω => ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω)) ≤
      (m : ℝ) * (exitBound + badBound) + γ.remExp β q (fun ω => |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v|) := by
    have h1 := γ.remExp_mono hβpos hq0 hq1 hpt
    rw [γ.remExp_add, γ.remExp_add, γ.remExp_sum_fin, γ.remExp_sum_fin] at h1
    have h2 : ∑ i : Fin m, γ.remExp β q (fun ω => ∑ v : Tor d L, (M_seg ω v (eT i).1 - M_box ω (eT i).1 v (eT i).1)) ≤ (m : ℝ) * exitBound :=
      (Finset.sum_le_sum (fun i _ => hExit _ (eT i).2)).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have h3 : ∑ i : Fin m, γ.remExp β q (fun ω => if ¬ Good ω (eT i).1 then (1 : ℝ) else 0) ≤ (m : ℝ) * badBound := by
      simp_rw [γ.remExp_indicator_eq_remProb]
      exact (Finset.sum_le_sum (fun i _ => hBad _ (eT i).2)).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    linarith only [h1,h2,h3]
  rw [hDir_eq] at hPairGen hPairSp
  have hsqN : rf.C_dual * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (γ.remExp β q (fun ω => normSqT (Y_jf ω))) ≤
      rf.C_dual * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_sq :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNorm_le)
      (mul_nonneg (mul_nonneg rf.hC_dual.le (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg L) _))
  refine ⟨by linarith only [hMain, hPairGen, hsqN], fun hspT => ?_⟩
  have hsp_fin : ∀ z : Tor d L, ∀ r : ℝ, 0 ≤ r →
      ((Finset.univ.filter (fun i : Fin m => rhoT (redT (L := L) (x i)) z ≤ r)).card : ℝ) ≤
        6 * (rf.M_sp : ℝ) * (1 + r) ^ ((1 : ℝ) / 100) := by
    intro z r hr
    have hcle : (Finset.univ.filter (fun i : Fin m => rhoT (redT (L := L) (x i)) z ≤ r)).card ≤
        (T₁.filter (fun w => rhoT w z ≤ r)).card := by
      refine Finset.card_le_card_of_injOn (fun i => redT (L := L) (x i)) ?_ (fun a _ b _ h => hx_inj h)
      intro i hi; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨by simp only [hx_red]; exact (eT i).2, (Finset.mem_filter.mp hi).2⟩)
    exact (Nat.cast_le.mpr hcle).trans (hspT z r hr)
  linarith only [hMain, hPairSp hx_inj hsp_fin, hsqN]

/-! ## Section 2: Helper — Seam-Crossing Matrix Difference & Step 1 / Step 2 Absorption -/

set_option maxHeartbeats 700000 in
/-- Entrywise telescopic inequality for `A * M * B - A_box * M * B_box` with `0 ≤ M ≤ 1` diagonal. -/
private lemma mat_mul_diag_sub_box_sum_le {d L : ℕ} [NeZero L]
    (A A_box B B_box M : Matrix (Tor d L) (Tor d L) ℝ)
    (hAnn : ∀ v w, 0 ≤ A v w) (hAb_nn : ∀ v w, 0 ≤ A_box v w) (hAb_le : ∀ v w, A_box v w ≤ A v w)
    (hBnn : ∀ w u, 0 ≤ B w u) (hBb_nn : ∀ w u, 0 ≤ B_box w u) (hBb_le : ∀ w u, B_box w u ≤ B w u)
    (hM_diag : ∀ w z, w ≠ z → M w z = 0) (hM_nn : ∀ w, 0 ≤ M w w) (hM_le1 : ∀ w, M w w ≤ 1)
    (u : Tor d L) :
    ∑ v : Tor d L, ((A * M * B) v u - (A_box * M * B_box) v u) ≤
      ∑ v : Tor d L, ((A * B) v u - (A_box * B_box) v u) := by
  apply Finset.sum_le_sum; intro v _
  have hmulM : ∀ X Y : Matrix (Tor d L) (Tor d L) ℝ, (X * M * Y) v u = ∑ w : Tor d L, X v w * M w w * Y w u := by
    intro X Y; simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w _
    rw [Finset.sum_eq_single w]
    · intro z _ hzw; rw [hM_diag w z hzw.symm, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ w) h
  rw [hmulM A B, hmulM A_box B_box, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro w _
  have h1 : 0 ≤ A v w * B w u - A_box v w * B_box w u := by
    have := mul_le_mul (hAb_le v w) (hBb_le w u) (hBb_nn w u) (hAnn v w); linarith
  have h2 : A v w * M w w * B w u - A_box v w * M w w * B_box w u = M w w * (A v w * B w u - A_box v w * B_box w u) := by ring
  rw [h2]; nlinarith [hM_nn w, hM_le1 w]

variable {d L N j : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
variable {x y : Tor d L} {M' K_jump : ℕ}

set_option maxHeartbeats 700000 in
/-- Symmetry helper: `remSegMatSeq` along reversed schedule equals transpose of `remSegMatSeq` along forward schedule. -/
lemma remSegMatSeq_rev_eq_transpose (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) (k : ℕ) :
    γ.remSegMatSeq β P ω (fun t => cycLayer s (k - 1 - t)) k =
      (γ.remSegMatSeq β P ω (cycLayer s) k)ᵀ := by
  induction k generalizing s with
  | zero => simp [remSegMatSeq]
  | succ k ih =>
    rw [γ.remSegMatSeq_shift_one, Matrix.transpose_mul, γ.remLayerMat_symm]
    simp only [remSegMatSeq]
    have h0 : cycLayer s (k + 1 - 1 - k) = s := by rw [show k + 1 - 1 - k = 0 by omega, cycLayer_zero]
    rw [h0]; congr 1
    have hsched : ∀ m : ℕ, m ≤ k →
        γ.remSegMatSeq β P ω (fun t => cycLayer s (k - t)) m =
        γ.remSegMatSeq β P ω (fun t => cycLayer (nextLayer s) (k - 1 - t)) m := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm; simp only [remSegMatSeq, ihm (by omega)]
        congr 2
        have hs : nextLayer s = cycLayer s 1 := by rw [show 1 = 0 + 1 from rfl, cycLayer_succ, cycLayer_zero]
        rw [hs, cycLayer_add_val]
        congr 1; omega
    have h1 := hsched k le_rfl
    have h2 : (fun t => cycLayer s (k + 1 - 1 - t)) = (fun t => cycLayer s (k - t)) := by funext t; congr 1
    rw [h2, h1, ih (nextLayer s)]

set_option maxHeartbeats 700000 in
lemma remSegBoxSeq_rev_eq_transpose (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) (k : ℕ) :
    γ.remSegBoxSeq β P ω x₀ A (fun t => cycLayer s (k - 1 - t)) k =
      (γ.remSegBoxSeq β P ω x₀ A (cycLayer s) k)ᵀ := by
  induction k generalizing s with
  | zero => simp [remSegBoxSeq]
  | succ k ih =>
    have hsh : γ.remSegBoxSeq β P ω x₀ A (cycLayer s) (k + 1) =
        γ.remSegBoxSeq β P ω x₀ A (cycLayer (nextLayer s)) k * γ.remLayerBox β P ω x₀ A s := by
      have h1 := γ.remSegBoxSeq_add β P ω x₀ A s 1 k
      rw [Nat.add_comm 1 k] at h1; rw [h1, show cycLayer s 1 = nextLayer s by rw [show 1 = 0 + 1 from rfl, cycLayer_succ, cycLayer_zero]]
      simp [remSegBoxSeq, cycLayer_zero]
    rw [hsh, Matrix.transpose_mul, γ.remLayerBox_symm]
    simp only [remSegBoxSeq]
    have h0 : cycLayer s (k + 1 - 1 - k) = s := by rw [show k + 1 - 1 - k = 0 by omega, cycLayer_zero]
    rw [h0]; congr 1
    have hsched : ∀ m : ℕ, m ≤ k →
        γ.remSegBoxSeq β P ω x₀ A (fun t => cycLayer s (k - t)) m =
        γ.remSegBoxSeq β P ω x₀ A (fun t => cycLayer (nextLayer s) (k - 1 - t)) m := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm; simp only [remSegBoxSeq, ihm (by omega)]
        congr 2
        have hs : nextLayer s = cycLayer s 1 := by rw [show 1 = 0 + 1 from rfl, cycLayer_succ, cycLayer_zero]
        rw [hs, cycLayer_add_val]
        congr 1; omega
    have h2 : (fun t => cycLayer s (k + 1 - 1 - t)) = (fun t => cycLayer s (k - t)) := by funext t; congr 1
    rw [h2, hsched k le_rfl, ih (nextLayer s)]

end GoodTraj

end
end TothOCW
