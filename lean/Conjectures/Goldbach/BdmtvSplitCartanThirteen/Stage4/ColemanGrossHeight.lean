import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.Main
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocal
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayLocalGood
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayLocalThirteen

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4: Global 7-Adic Coleman–Gross Height Pairing `hGlob` & Exact Quadratic Height Identity

Assembles the local 7-adic height `h7Loc` (`Stage4.HeightLocal`), the good-prime away pairings
`interGood q` (`Stage4.AwayLocalGood`), the bad-prime `q = 13` pairing `inter13` and
`exists_smoothAt13_rep` (`Stage4.AwayLocalThirteen`), and `7`-adic Mordell–Weil saturation
(`Stage3.Main`) to prove:

1. `hAwaySum`: finite sum of all away-from-7 local intersection pairings weighted by `log7 q`,
   satisfying bound-invariance, symmetry (on `SmoothAt13`), left additivity, right additivity
   (WITHOUT `SmoothAt13` on `E1, E2`!), principal divisor laws (left and right — right WITHOUT
   `SmoothAt13` on `g`!), and vanishing on coprime-minor rational point pairs.
2. `hGlob : Stage2.Pic0 ℚ →+ Stage2.Pic0 ℚ →+ ℤ_[7]`: well-defined symmetric bi-additive global
   7-adic Coleman–Gross height pairing, with `hGlob_eq_decomp`:
     `hGlob (mkPic0 D.1 D.2) (mkPic0 E.1 E.2) = -h7Loc D E + hAwaySum D E`
   for EVERY `D, E : Div0 ℚ` with `SmoothAt13 D.1` and `Disjoint D.1.support E.1.support`
   (EVEN when `S13_pt ∈ redPts13 E.1`!).
3. `h7Loc_P6P2_P1P0_mod5`: 6th linearly independent mod-`7^5` pairing (using `P6 = (5,3,2)`),
   certifying ALL 9 entries of `trueGmat` match `LocalPsiPoly.Gmat` modulo `7^5` (`toZModPow5_trueGmat`).
4. `hGlob_eq_aCoords_trueGmat`, `aCoords_T2Endo`, `toZModPow5_hGlob_alpha1`, `toZModPow5_hGlob_alpha2`:
   exact bilinear and Quadratic Chabauty height identities for EVERY `x : Stage2.Pic0 ℚ`!
-/

namespace BdmtvSplitCartan13.Stage4

open BdmtvSplitCartan13.Stage2
open scoped Classical Matrix

/-! ## Section 1: Total Away-from-7 Height Sum `hAwaySum` -/

private lemma fact_thirteen_ne_zero_zmod {q : ℕ} (hq : q.Prime) (hq13 : q ≠ 13) :
    Fact ((13 : ZMod q) ≠ 0) := ⟨by
  intro h0
  have hd : q ∣ 13 := (ZMod.natCast_eq_zero_iff 13 q).mp h0
  have hprime13 : Nat.Prime 13 := by decide
  rcases hprime13.eq_one_or_self_of_dvd q hd with h1 | h13
  · exact hq.ne_one h1
  · exact hq13 h13⟩

/-- Good-prime local intersection pairing `interGood q D E` for prime `q ∉ {7, 13}`, and `0` otherwise. -/
noncomputable def interGoodSafe (q : ℕ) (D E : Div0 ℚ) : ℤ :=
  if hq : q.Prime ∧ q ≠ 7 ∧ q ≠ 13 then
    have : Fact q.Prime := ⟨hq.1⟩
    have : Fact ((13 : ZMod q) ≠ 0) := fact_thirteen_ne_zero_zmod hq.1 hq.2.2
    interGood q D E
  else 0

private lemma interGoodSafe_eq_interGood {q : ℕ} (hq : q.Prime) (hq7 : q ≠ 7) (hq13 : q ≠ 13)
    (D E : Div0 ℚ) :
    have : Fact q.Prime := ⟨hq⟩
    have : Fact ((13 : ZMod q) ≠ 0) := fact_thirteen_ne_zero_zmod hq hq13
    interGoodSafe q D E = interGood q D E := by
  unfold interGoodSafe
  split_ifs with h
  · rfl
  · exact absurd ⟨hq, hq7, hq13⟩ h

private lemma interGoodSafe_eq_zero_of_not {q : ℕ} (hnot : ¬ (q.Prime ∧ q ≠ 7 ∧ q ≠ 13))
    (D E : Div0 ℚ) : interGoodSafe q D E = 0 := by
  unfold interGoodSafe
  split_ifs
  rfl

/-- Finite truncation of the away-from-7 height sum up to prime bound `B`. -/
noncomputable def hAwayFin (B : ℕ) (D E : Div0 ℚ) : ℤ_[7] :=
  (∑ q ∈ Finset.range (B + 1), (interGoodSafe q D E : ℤ_[7]) * log7 (q : ℚ_[7])) +
    (inter13 D E : ℤ_[7]) * log7 (13 : ℚ_[7])

/-- **Total Away-from-7 Local Height Sum** `hAwaySum D E : ℤ_[7]`. -/
noncomputable def hAwaySum (D E : Div0 ℚ) : ℤ_[7] :=
  if hDE : Disjoint D.1.support E.1.support then
    hAwayFin (Classical.choose (interGood_eventually_zero hDE)) D E
  else 0

private lemma interGoodSafe_eventually_zero {D E : Div0 ℚ} (hDE : Disjoint D.1.support E.1.support) :
    ∃ B : ℕ, ∀ q : ℕ, B < q → interGoodSafe q D E = 0 := by
  obtain ⟨B, hB⟩ := interGood_eventually_zero hDE
  refine ⟨B, fun q hqB => ?_⟩
  by_cases hq : q.Prime ∧ q ≠ 7 ∧ q ≠ 13
  · have : Fact q.Prime := ⟨hq.1⟩
    have : Fact ((13 : ZMod q) ≠ 0) := fact_thirteen_ne_zero_zmod hq.1 hq.2.2
    rw [interGoodSafe_eq_interGood hq.1 hq.2.1 hq.2.2]
    exact hB q hqB
  · exact interGoodSafe_eq_zero_of_not hq D E

private lemma hAwayFin_eq_of_bound {D E : Div0 ℚ} {B1 B2 : ℕ}
    (h1 : ∀ q : ℕ, B1 < q → interGoodSafe q D E = 0)
    (h2 : ∀ q : ℕ, B2 < q → interGoodSafe q D E = 0) :
    hAwayFin B1 D E = hAwayFin B2 D E := by
  unfold hAwayFin
  congr 1
  set M := max B1 B2
  have hs1 : ∑ q ∈ Finset.range (B1 + 1), (interGoodSafe q D E : ℤ_[7]) * log7 (q : ℚ_[7]) =
      ∑ q ∈ Finset.range (M + 1), (interGoodSafe q D E : ℤ_[7]) * log7 (q : ℚ_[7]) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun q _ hnot => ?_
    rw [Finset.mem_range] at hnot
    rw [h1 q (by omega), Int.cast_zero, zero_mul]
  have hs2 : ∑ q ∈ Finset.range (B2 + 1), (interGoodSafe q D E : ℤ_[7]) * log7 (q : ℚ_[7]) =
      ∑ q ∈ Finset.range (M + 1), (interGoodSafe q D E : ℤ_[7]) * log7 (q : ℚ_[7]) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun q _ hnot => ?_
    rw [Finset.mem_range] at hnot
    rw [h2 q (by omega), Int.cast_zero, zero_mul]
  exact hs1.trans hs2.symm

/-- Bound invariance: `hAwaySum D E = hAwayFin B D E` for any bound `B` past which `interGoodSafe = 0`. -/
theorem hAwaySum_eq_hAwayFin {D E : Div0 ℚ} (hDE : Disjoint D.1.support E.1.support) {B : ℕ}
    (hB : ∀ q : ℕ, B < q → interGoodSafe q D E = 0) :
    hAwaySum D E = hAwayFin B D E := by
  unfold hAwaySum
  split_ifs
  set B0 := Classical.choose (interGood_eventually_zero hDE)
  have hB0 : ∀ q : ℕ, B0 < q → interGoodSafe q D E = 0 := fun q hq => by
    by_cases hp : q.Prime ∧ q ≠ 7 ∧ q ≠ 13
    · have : Fact q.Prime := ⟨hp.1⟩
      have : Fact ((13 : ZMod q) ≠ 0) := fact_thirteen_ne_zero_zmod hp.1 hp.2.2
      rw [interGoodSafe_eq_interGood hp.1 hp.2.1 hp.2.2]
      exact Classical.choose_spec (interGood_eventually_zero hDE) q hq
    · exact interGoodSafe_eq_zero_of_not hp D E
  exact hAwayFin_eq_of_bound hB0 hB

theorem hAwaySum_symm {D E : Div0 ℚ} (hD_sm : SmoothAt13 D.1) (hE_sm : SmoothAt13 E.1) :
    hAwaySum D E = hAwaySum E D := by
  by_cases hDE : Disjoint D.1.support E.1.support
  · obtain ⟨B1, hB1⟩ := interGoodSafe_eventually_zero hDE
    obtain ⟨B2, hB2⟩ := interGoodSafe_eventually_zero hDE.symm
    set B := max B1 B2
    rw [hAwaySum_eq_hAwayFin hDE (fun q hq => hB1 q (lt_of_le_of_lt (le_max_left _ _) hq)),
      hAwaySum_eq_hAwayFin hDE.symm (fun q hq => hB2 q (lt_of_le_of_lt (le_max_right _ _) hq))]
    unfold hAwayFin
    rw [inter13_symm hD_sm hE_sm]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 2
    by_cases hp : q.Prime ∧ q ≠ 7 ∧ q ≠ 13
    · have : Fact q.Prime := ⟨hp.1⟩
      have : Fact ((13 : ZMod q) ≠ 0) := fact_thirteen_ne_zero_zmod hp.1 hp.2.2
      rw [interGoodSafe_eq_interGood hp.1 hp.2.1 hp.2.2,
        interGoodSafe_eq_interGood hp.1 hp.2.1 hp.2.2, interGood_symm]
    · rw [interGoodSafe_eq_zero_of_not hp, interGoodSafe_eq_zero_of_not hp]
  · have hED : ¬ Disjoint E.1.support D.1.support := fun h => hDE h.symm
    unfold hAwaySum
    simp [hDE, hED]

theorem hAwaySum_add_left {D1 D2 E : Div0 ℚ}
    (h1_sm : SmoothAt13 D1.1) (h2_sm : SmoothAt13 D2.1)
    (h1 : Disjoint D1.1.support E.1.support) (h2 : Disjoint D2.1.support E.1.support) :
    hAwaySum (D1 + D2) E = hAwaySum D1 E + hAwaySum D2 E := by
  have h12 : Disjoint (D1 + D2).1.support E.1.support :=
    Disjoint.mono_left Finsupp.support_add (Finset.disjoint_union_left.mpr ⟨h1, h2⟩)
  obtain ⟨B1, hB1⟩ := interGoodSafe_eventually_zero h1
  obtain ⟨B2, hB2⟩ := interGoodSafe_eventually_zero h2
  obtain ⟨B12, hB12⟩ := interGoodSafe_eventually_zero h12
  set B := max B12 (max B1 B2)
  rw [hAwaySum_eq_hAwayFin h12 (fun q hq => hB12 q (lt_of_le_of_lt (le_max_left _ _) hq)),
    hAwaySum_eq_hAwayFin h1 (fun q hq => hB1 q (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hq)),
    hAwaySum_eq_hAwayFin h2 (fun q hq => hB2 q (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hq))]
  unfold hAwayFin
  rw [inter13_add_left h1_sm h2_sm h1 h2, Int.cast_add, add_mul]
  have hsum : (∑ q ∈ Finset.range (B + 1), (interGoodSafe q (D1 + D2) E : ℤ_[7]) * log7 (q : ℚ_[7])) =
      (∑ q ∈ Finset.range (B + 1), (interGoodSafe q D1 E : ℤ_[7]) * log7 (q : ℚ_[7])) +
      (∑ q ∈ Finset.range (B + 1), (interGoodSafe q D2 E : ℤ_[7]) * log7 (q : ℚ_[7])) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← add_mul, ← Int.cast_add]
    congr 2
    by_cases hp : q.Prime ∧ q ≠ 7 ∧ q ≠ 13
    · have : Fact q.Prime := ⟨hp.1⟩
      have : Fact ((13 : ZMod q) ≠ 0) := fact_thirteen_ne_zero_zmod hp.1 hp.2.2
      rw [interGoodSafe_eq_interGood hp.1 hp.2.1 hp.2.2,
        interGoodSafe_eq_interGood hp.1 hp.2.1 hp.2.2,
        interGoodSafe_eq_interGood hp.1 hp.2.1 hp.2.2, interGood_add_left q h1 h2]
    · rw [interGoodSafe_eq_zero_of_not hp, interGoodSafe_eq_zero_of_not hp,
        interGoodSafe_eq_zero_of_not hp, add_zero]
  rw [hsum]; ring

/-- **Right Additivity of `hAwaySum` (NO `SmoothAt13` needed on `E1, E2`!)**. -/
theorem hAwaySum_add_right {D E1 E2 : Div0 ℚ} (hD_sm : SmoothAt13 D.1)
    (h1 : Disjoint D.1.support E1.1.support) (h2 : Disjoint D.1.support E2.1.support) :
    hAwaySum D (E1 + E2) = hAwaySum D E1 + hAwaySum D E2 := by
  have h12 : Disjoint D.1.support (E1 + E2).1.support :=
    Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨h1, h2⟩)
  obtain ⟨B1, hB1⟩ := interGoodSafe_eventually_zero h1
  obtain ⟨B2, hB2⟩ := interGoodSafe_eventually_zero h2
  obtain ⟨B12, hB12⟩ := interGoodSafe_eventually_zero h12
  set B := max B12 (max B1 B2)
  rw [hAwaySum_eq_hAwayFin h12 (fun q hq => hB12 q (lt_of_le_of_lt (le_max_left _ _) hq)),
    hAwaySum_eq_hAwayFin h1 (fun q hq => hB1 q (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hq)),
    hAwaySum_eq_hAwayFin h2 (fun q hq => hB2 q (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hq))]
  unfold hAwayFin
  rw [inter13_add_right hD_sm h1 h2, Int.cast_add, add_mul]
  have hsum : (∑ q ∈ Finset.range (B + 1), (interGoodSafe q D (E1 + E2) : ℤ_[7]) * log7 (q : ℚ_[7])) =
      (∑ q ∈ Finset.range (B + 1), (interGoodSafe q D E1 : ℤ_[7]) * log7 (q : ℚ_[7])) +
      (∑ q ∈ Finset.range (B + 1), (interGoodSafe q D E2 : ℤ_[7]) * log7 (q : ℚ_[7])) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← add_mul, ← Int.cast_add]
    congr 2
    by_cases hp : q.Prime ∧ q ≠ 7 ∧ q ≠ 13
    · have : Fact q.Prime := ⟨hp.1⟩
      have : Fact ((13 : ZMod q) ≠ 0) := fact_thirteen_ne_zero_zmod hp.1 hp.2.2
      rw [interGoodSafe_eq_interGood hp.1 hp.2.1 hp.2.2,
        interGoodSafe_eq_interGood hp.1 hp.2.1 hp.2.2,
        interGoodSafe_eq_interGood hp.1 hp.2.1 hp.2.2, interGood_add_right q h1 h2]
    · rw [interGoodSafe_eq_zero_of_not hp, interGoodSafe_eq_zero_of_not hp,
        interGoodSafe_eq_zero_of_not hp, add_zero]
  rw [hsum]; ring

private lemma padicValRat_eq_factorization_sub (p : ℕ) [Fact p.Prime] {r : ℚ} (_hr : r ≠ 0) :
    padicValRat p r = (r.num.natAbs.factorization p : ℤ) - (r.den.factorization p : ℤ) := by
  have hp : p.Prime := Fact.out
  rw [padicValRat_def, padicValInt, Nat.factorization_def _ hp, Nat.factorization_def _ hp]

private lemma ordAt_eq_zero_of_disj_cg {f : (QfFuncField ℚ)ˣ} {E : Stage2.Div ℚ}
    (hdisj : Disjoint (divFuncRaw f).support E.support) :
    ∀ v ∈ E.support, ordAt v f = 0 := fun v hv => by
  have hnot : v ∉ (divFuncRaw f).support := Finset.disjoint_right.mp hdisj hv
  simpa [divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hnot

private lemma evalDiv_ne_zero_of_disj_cg (f : (QfFuncField ℚ)ˣ) {E : Stage2.Div ℚ}
    (hdisj : Disjoint (divFuncRaw f).support E.support) : evalDiv f E ≠ 0 := by
  unfold evalDiv
  refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
  exact zpow_ne_zero _ (normRes_ne_zero v (ordAt_eq_zero_of_disj_cg hdisj v hv))

private lemma hAwayFin_eq_log7_of_padicValRat {D E : Div0 ℚ} {r : ℚ} (hr : r ≠ 0)
    (hgood : ∀ (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)], interGood q D E = padicValRat q r)
    (h13 : inter13 D E = padicValRat 13 r)
    {B : ℕ} (hB13 : 13 ≤ B) (hBnum : r.num.natAbs ≤ B) (hBden : r.den ≤ B) :
    hAwayFin B D E = log7 (r : ℚ_[7]) := by
  let S : Finset ℕ := (Finset.range (B + 1)).filter (fun p => p.Prime ∧ p ≠ 7)
  have h7S : 7 ∉ S := by simp [S]
  have hnum_sub : r.num.natAbs.factorization.support.erase 7 ⊆ S := by
    intro p hp
    rcases Finset.mem_erase.mp hp with ⟨hp7, hps⟩
    have hpf : p ∈ r.num.natAbs.primeFactors := by rwa [← Nat.support_factorization]
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hdvd : p ∣ r.num.natAbs := Nat.dvd_of_mem_primeFactors hpf
    have hpos : 0 < r.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hr)
    have hle : p ≤ B := (Nat.le_of_dvd hpos hdvd).trans hBnum
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime, hp7⟩
  have hden_sub : r.den.factorization.support.erase 7 ⊆ S := by
    intro p hp
    rcases Finset.mem_erase.mp hp with ⟨hp7, hps⟩
    have hpf : p ∈ r.den.primeFactors := by rwa [← Nat.support_factorization]
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hdvd : p ∣ r.den := Nat.dvd_of_mem_primeFactors hpf
    have hle : p ≤ B := (Nat.le_of_dvd r.pos hdvd).trans hBden
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime, hp7⟩
  rw [log7_rat_primeFactors_formula r hr S h7S hnum_sub hden_sub]
  have h13S : 13 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide, by decide⟩
  rw [← Finset.add_sum_erase _ _ h13S]
  have h13_term : (((r.num.natAbs.factorization 13 : ℤ) - (r.den.factorization 13 : ℤ)) : ℤ_[7]) *
      log7 ((13 : ℕ) : ℚ_[7]) = (inter13 D E : ℤ_[7]) * log7 (13 : ℚ_[7]) := by
    rw [h13, padicValRat_eq_factorization_sub 13 hr]; simp
  rw [h13_term, add_comm]
  unfold hAwayFin
  congr 1
  have hsub : S.erase 13 ⊆ Finset.range (B + 1) :=
    (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  symm
  refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
  · intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqR, hqnot⟩
    have hnot : ¬ (q.Prime ∧ q ≠ 7 ∧ q ≠ 13) := by
      rintro ⟨h1, h2, h3⟩
      exact hqnot (Finset.mem_erase.mpr ⟨h3, Finset.mem_filter.mpr ⟨hqR, h1, h2⟩⟩)
    rw [interGoodSafe_eq_zero_of_not hnot, Int.cast_zero, zero_mul]
  · intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hq13, hqS⟩
    rcases Finset.mem_filter.mp hqS with ⟨_, hqp, hq7⟩
    have : Fact q.Prime := ⟨hqp⟩
    have : Fact ((13 : ZMod q) ≠ 0) := fact_thirteen_ne_zero_zmod hqp hq13
    rw [interGoodSafe_eq_interGood hqp hq7 hq13, hgood q, padicValRat_eq_factorization_sub q hr]
    simp

private lemma divFunc_val_cg (f : (QfFuncField ℚ)ˣ) : (divFunc f).1 = divFuncRaw f := rfl

/-- **Principal Divisor Left Law for `hAwaySum`**. -/
theorem hAwaySum_divFunc_left (f : (QfFuncField ℚ)ˣ) (E : Div0 ℚ)
    (hf_sm : SmoothAt13 (divFuncRaw f))
    (hdisj : Disjoint (divFuncRaw f).support E.1.support) :
    hAwaySum (divFunc f) E = log7 ((evalDiv f E.1 : ℚ) : ℚ_[7]) := by
  have hdisj' : Disjoint (divFunc f).1.support E.1.support := by rwa [divFunc_val_cg]
  set r := evalDiv f E.1
  have hr : r ≠ 0 := evalDiv_ne_zero_of_disj_cg f hdisj
  obtain ⟨B0, hB0⟩ := interGoodSafe_eventually_zero hdisj'
  set B := max B0 (max 13 (max r.num.natAbs r.den))
  rw [hAwaySum_eq_hAwayFin hdisj' (fun q hq => hB0 q (lt_of_le_of_lt (le_max_left _ _) hq))]
  exact hAwayFin_eq_log7_of_padicValRat hr
    (fun q _ _ => interGood_divFunc q f E hdisj)
    (inter13_divFunc_left f E hf_sm hdisj)
    ((le_max_left _ _).trans (le_max_right _ _))
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

/-- **Principal Divisor Right Law for `hAwaySum` (NO `SmoothAt13` needed on `g`!)**. -/
theorem hAwaySum_divFunc_right {D : Div0 ℚ} (hD_sm : SmoothAt13 D.1) (g : (QfFuncField ℚ)ˣ)
    (hdisj : Disjoint D.1.support (divFuncRaw g).support) :
    hAwaySum D (divFunc g) = log7 ((evalDiv g D.1 : ℚ) : ℚ_[7]) := by
  have hdisj' : Disjoint D.1.support (divFunc g).1.support := by rwa [divFunc_val_cg]
  set r := evalDiv g D.1
  have hr : r ≠ 0 := evalDiv_ne_zero_of_disj_cg g hdisj.symm
  obtain ⟨B0, hB0⟩ := interGoodSafe_eventually_zero hdisj'
  set B := max B0 (max 13 (max r.num.natAbs r.den))
  rw [hAwaySum_eq_hAwayFin hdisj' (fun q hq => hB0 q (lt_of_le_of_lt (le_max_left _ _) hq))]
  exact hAwayFin_eq_log7_of_padicValRat hr
    (fun q _ _ => by rw [interGood_symm, interGood_divFunc q g D hdisj.symm])
    (inter13_divFunc_right hD_sm g hdisj)
    ((le_max_left _ _).trans (le_max_right _ _))
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

/-- Coprime-minor criterion: if integer triples for `P1, P2, P3, P4` have unit-gcd `2 × 2` minors on
all four cross-pairs `(1,3), (1,4), (2,3), (2,4)`, then `hAwaySum (P1 - P2) (P3 - P4) = 0`! -/
theorem hAwaySum_four_rat_pts_zero_of_coprime
    {P1 P2 P3 P4 : QfPoint ℚ}
    (x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : ℤ)
    (h1 : ∃ hne hQ, P1 = mkPt (x1 : ℚ) (y1 : ℚ) (z1 : ℚ) hne hQ)
    (h2 : ∃ hne hQ, P2 = mkPt (x2 : ℚ) (y2 : ℚ) (z2 : ℚ) hne hQ)
    (h3 : ∃ hne hQ, P3 = mkPt (x3 : ℚ) (y3 : ℚ) (z3 : ℚ) hne hQ)
    (h4 : ∃ hne hQ, P4 = mkPt (x4 : ℚ) (y4 : ℚ) (z4 : ℚ) hne hQ)
    (g13 : Int.gcd (x1 * y3 - y1 * x3) (Int.gcd (x1 * z3 - z1 * x3) (y1 * z3 - z1 * y3)) = 1)
    (g14 : Int.gcd (x1 * y4 - y1 * x4) (Int.gcd (x1 * z4 - z1 * x4) (y1 * z4 - z1 * y4)) = 1)
    (g23 : Int.gcd (x2 * y3 - y2 * x3) (Int.gcd (x2 * z3 - z2 * x3) (y2 * z3 - z2 * y3)) = 1)
    (g24 : Int.gcd (x2 * y4 - y2 * x4) (Int.gcd (x2 * z4 - z2 * x4) (y2 * z4 - z2 * y4)) = 1) :
    hAwaySum (divDiffPt P1 P2) (divDiffPt P3 P4) = 0 := by
  have hpair_ne : ∀ (P Q : QfPoint ℚ) (ax ay az bx by_ bz : ℤ),
      (∃ hne hQ, P = mkPt (ax : ℚ) (ay : ℚ) (az : ℚ) hne hQ) →
      (∃ hne hQ, Q = mkPt (bx : ℚ) (by_ : ℚ) (bz : ℚ) hne hQ) →
      Int.gcd (ax * by_ - ay * bx) (Int.gcd (ax * bz - az * bx) (ay * bz - az * by_)) = 1 →
      (P ≠ Q) ∧
      (∀ (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)], redPt_ZMod q P ≠ redPt_ZMod q Q) ∧
      (redPt13 (mapPt (Rat.castHom Qbar) P) ≠ redPt13 (mapPt (Rat.castHom Qbar) Q)) := by
    intro P Q ax ay az bx by_ bz ⟨hneA, hQA, hP⟩ ⟨hneB, hQB, hQ⟩ hgcd
    have hQA_int : qfPoly ax ay az = 0 := Int.cast_injective (α := ℚ) (by simpa [qfPoly] using hQA)
    have hQB_int : qfPoly bx by_ bz = 0 := Int.cast_injective (α := ℚ) (by simpa [qfPoly] using hQB)
    have hnot_dvd_all : ∀ p : ℕ, p.Prime →
        ¬ ((p : ℤ) ∣ ax * by_ - ay * bx ∧ (p : ℤ) ∣ ax * bz - az * bx ∧ (p : ℤ) ∣ ay * bz - az * by_) := by
      rintro p hp ⟨hd1, hd2, hd3⟩
      have hd23 : (p : ℤ) ∣ (Int.gcd (ax * bz - az * bx) (ay * bz - az * by_) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Int.dvd_gcd hd2 hd3)
      have hd123 : p ∣ Int.gcd (ax * by_ - ay * bx) (Int.gcd (ax * bz - az * bx) (ay * bz - az * by_)) :=
        Int.dvd_gcd hd1 hd23
      rw [hgcd] at hd123
      exact hp.not_dvd_one hd123
    have hprim_mod : ∀ p : ℕ, p.Prime →
        (¬ ((p : ℤ) ∣ ax ∧ (p : ℤ) ∣ ay ∧ (p : ℤ) ∣ az)) ∧
        (¬ ((p : ℤ) ∣ bx ∧ (p : ℤ) ∣ by_ ∧ (p : ℤ) ∣ bz)) := fun p hp =>
      ⟨fun ⟨hx, hy, hz⟩ => hnot_dvd_all p hp ⟨dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _),
          dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hz _),
          dvd_sub (dvd_mul_of_dvd_left hy _) (dvd_mul_of_dvd_left hz _)⟩,
       fun ⟨hx, hy, hz⟩ => hnot_dvd_all p hp ⟨dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _),
          dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_right hx _),
          dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_right hy _)⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hPQ; rw [hP, hQ] at hPQ
      rcases mkPt_eq_iff.mp hPQ with ⟨c, _, hx, hy, hz⟩
      have hm1 : ((ax * by_ - ay * bx : ℤ) : ℚ) = 0 := by push_cast; rw [hx, hy]; ring
      have hm2 : ((ax * bz - az * bx : ℤ) : ℚ) = 0 := by push_cast; rw [hx, hz]; ring
      have hm3 : ((ay * bz - az * by_ : ℤ) : ℚ) = 0 := by push_cast; rw [hy, hz]; ring
      have hz1 : ax * by_ - ay * bx = 0 := Int.cast_injective (α := ℚ) (by simpa using hm1)
      have hz2 : ax * bz - az * bx = 0 := Int.cast_injective (α := ℚ) (by simpa using hm2)
      have hz3 : ay * bz - az * by_ = 0 := Int.cast_injective (α := ℚ) (by simpa using hm3)
      rw [hz1, hz2, hz3] at hgcd; norm_num at hgcd
    · intro q _ _
      have hpr := hprim_mod q Fact.out
      have hA_ne : (ax : ZMod q) ≠ 0 ∨ (ay : ZMod q) ≠ 0 ∨ (az : ZMod q) ≠ 0 := by
        by_contra h0; push Not at h0
        exact hpr.1 ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0.1,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0.2.1,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0.2.2⟩
      have hB_ne : (bx : ZMod q) ≠ 0 ∨ (by_ : ZMod q) ≠ 0 ∨ (bz : ZMod q) ≠ 0 := by
        by_contra h0; push Not at h0
        exact hpr.2 ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0.1,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0.2.1,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0.2.2⟩
      have hredA : redPt_ZMod q P = mkPt (ax : ZMod q) (ay : ZMod q) (az : ZMod q) hA_ne
          (by simpa [qfPoly] using congrArg (Int.castRingHom (ZMod q)) hQA_int) := by
        rw [hP]; unfold redPt_ZMod
        simpa [eq_intCast] using specPt_mkPt_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod q)) hQA_int hA_ne
      have hredB : redPt_ZMod q Q = mkPt (bx : ZMod q) (by_ : ZMod q) (bz : ZMod q) hB_ne
          (by simpa [qfPoly] using congrArg (Int.castRingHom (ZMod q)) hQB_int) := by
        rw [hQ]; unfold redPt_ZMod
        simpa [eq_intCast] using specPt_mkPt_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod q)) hQB_int hB_ne
      rw [hredA, hredB]; intro heq
      rcases mkPt_eq_iff.mp heq with ⟨c, _, hx, hy, hz⟩
      refine hnot_dvd_all q Fact.out ⟨?_, ?_, ?_⟩
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (by push_cast; rw [hx, hy]; ring)
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (by push_cast; rw [hx, hz]; ring)
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (by push_cast; rw [hy, hz]; ring)
    · have hpr := hprim_mod 13 (by decide)
      have hdiv13 : ∀ n : ℤ, ψ13 (n : O13) = 0 → (13 : ℤ) ∣ n := fun n hn => by
        have hzm : (n : ZMod 13) = 0 := by
          apply (ZMod.castHom (dvd_refl 13) k13).injective
          simpa [map_intCast, map_zero] using hn
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 13).mp hzm
      have hA_ne : ψ13 (ax : O13) ≠ 0 ∨ ψ13 (ay : O13) ≠ 0 ∨ ψ13 (az : O13) ≠ 0 := by
        by_contra h0; push Not at h0
        exact hpr.1 ⟨hdiv13 _ h0.1, hdiv13 _ h0.2.1, hdiv13 _ h0.2.2⟩
      have hB_ne : ψ13 (bx : O13) ≠ 0 ∨ ψ13 (by_ : O13) ≠ 0 ∨ ψ13 (bz : O13) ≠ 0 := by
        by_contra h0; push Not at h0
        exact hpr.2 ⟨hdiv13 _ h0.1, hdiv13 _ h0.2.1, hdiv13 _ h0.2.2⟩
      have hQA_O : qfPoly (ax : O13) (ay : O13) (az : O13) = 0 := by
        simpa [qfPoly] using congrArg (Int.castRingHom O13) hQA_int
      have hQB_O : qfPoly (bx : O13) (by_ : O13) (bz : O13) = 0 := by
        simpa [qfPoly] using congrArg (Int.castRingHom O13) hQB_int
      have hneA_bar : ((ax : O13) : Qbar) ≠ 0 ∨ ((ay : O13) : Qbar) ≠ 0 ∨ ((az : O13) : Qbar) ≠ 0 := by
        rcases hneA with h | h | h
        · exact Or.inl (by change ((ax : ℤ) : Qbar) ≠ 0; exact_mod_cast h)
        · exact Or.inr (Or.inl (by change ((ay : ℤ) : Qbar) ≠ 0; exact_mod_cast h))
        · exact Or.inr (Or.inr (by change ((az : ℤ) : Qbar) ≠ 0; exact_mod_cast h))
      have hneB_bar : ((bx : O13) : Qbar) ≠ 0 ∨ ((by_ : O13) : Qbar) ≠ 0 ∨ ((bz : O13) : Qbar) ≠ 0 := by
        rcases hneB with h | h | h
        · exact Or.inl (by change ((bx : ℤ) : Qbar) ≠ 0; exact_mod_cast h)
        · exact Or.inr (Or.inl (by change ((by_ : ℤ) : Qbar) ≠ 0; exact_mod_cast h))
        · exact Or.inr (Or.inr (by change ((bz : ℤ) : Qbar) ≠ 0; exact_mod_cast h))
      have hcoe : ∀ n : ℤ, ((n : O13) : Qbar) = (n : Qbar) := fun n => map_intCast O13.subtype n
      have hQA_bar : qfPoly ((ax : O13) : Qbar) ((ay : O13) : Qbar) ((az : O13) : Qbar) = 0 := by
        simp only [hcoe]
        simpa [qfPoly] using congrArg (Int.castRingHom Qbar) hQA_int
      have hQB_bar : qfPoly ((bx : O13) : Qbar) ((by_ : O13) : Qbar) ((bz : O13) : Qbar) = 0 := by
        simp only [hcoe]
        simpa [qfPoly] using congrArg (Int.castRingHom Qbar) hQB_int
      have hmapA : mapPt (Rat.castHom Qbar) P =
          mkPt ((ax : O13) : Qbar) ((ay : O13) : Qbar) ((az : O13) : Qbar) hneA_bar hQA_bar := by
        rw [hP]; apply mkPt_eq_iff.mpr; refine ⟨1, one_ne_zero, by simp, by simp, by simp⟩
      have hmapB : mapPt (Rat.castHom Qbar) Q =
          mkPt ((bx : O13) : Qbar) ((by_ : O13) : Qbar) ((bz : O13) : Qbar) hneB_bar hQB_bar := by
        rw [hQ]; apply mkPt_eq_iff.mpr; refine ⟨1, one_ne_zero, by simp, by simp, by simp⟩
      rw [hmapA, hmapB, redPt13_mkPt_primitive hQA_O hA_ne, redPt13_mkPt_primitive hQB_O hB_ne]
      intro heq; rcases mkPt_eq_iff.mp heq with ⟨c, _, hx, hy, hz⟩
      refine hnot_dvd_all 13 (by decide) ⟨?_, ?_, ?_⟩
      · exact hdiv13 _ (by simp only [Int.cast_sub, Int.cast_mul, map_sub, map_mul, hx, hy]; ring)
      · exact hdiv13 _ (by simp only [Int.cast_sub, Int.cast_mul, map_sub, map_mul, hx, hz]; ring)
      · exact hdiv13 _ (by simp only [Int.cast_sub, Int.cast_mul, map_sub, map_mul, hy, hz]; ring)
  obtain ⟨hne13, hq13, h13_13⟩ := hpair_ne P1 P3 x1 y1 z1 x3 y3 z3 h1 h3 g13
  obtain ⟨hne14, hq14, h13_14⟩ := hpair_ne P1 P4 x1 y1 z1 x4 y4 z4 h1 h4 g14
  obtain ⟨hne23, hq23, h13_23⟩ := hpair_ne P2 P3 x2 y2 z2 x3 y3 z3 h2 h3 g23
  obtain ⟨hne24, hq24, h13_24⟩ := hpair_ne P2 P4 x2 y2 z2 x4 y4 z4 h2 h4 g24
  have hdisj : Disjoint (divDiffPt P1 P2).1.support (divDiffPt P3 P4).1.support := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with ha | hb <;>
      rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with hc | hd
    · exact hne13 (ptPlace_injective ℚ ((Finset.mem_singleton.mp (Finsupp.support_single_subset ha)).symm.trans
        (Finset.mem_singleton.mp (Finsupp.support_single_subset hc))))
    · exact hne14 (ptPlace_injective ℚ ((Finset.mem_singleton.mp (Finsupp.support_single_subset ha)).symm.trans
        (Finset.mem_singleton.mp (Finsupp.support_single_subset hd))))
    · exact hne23 (ptPlace_injective ℚ ((Finset.mem_singleton.mp (Finsupp.support_single_subset hb)).symm.trans
        (Finset.mem_singleton.mp (Finsupp.support_single_subset hc))))
    · exact hne24 (ptPlace_injective ℚ ((Finset.mem_singleton.mp (Finsupp.support_single_subset hb)).symm.trans
        (Finset.mem_singleton.mp (Finsupp.support_single_subset hd))))
  have hgood0 : ∀ q : ℕ, interGoodSafe q (divDiffPt P1 P2) (divDiffPt P3 P4) = 0 := fun q => by
    by_cases hp : q.Prime ∧ q ≠ 7 ∧ q ≠ 13
    · have : Fact q.Prime := ⟨hp.1⟩
      have : Fact ((13 : ZMod q) ≠ 0) := fact_thirteen_ne_zero_zmod hp.1 hp.2.2
      rw [interGoodSafe_eq_interGood hp.1 hp.2.1 hp.2.2]
      exact interGood_four_rat_pts_zero q (hq13 q) (hq14 q) (hq23 q) (hq24 q)
    · exact interGoodSafe_eq_zero_of_not hp _ _
  rw [hAwaySum_eq_hAwayFin hdisj (B := 0) (fun q _ => hgood0 q)]
  unfold hAwayFin
  have h13_0 : inter13 (divDiffPt P1 P2) (divDiffPt P3 P4) = 0 :=
    inter13_four_rat_pts_zero P1 P2 P3 P4 h13_13 h13_14 h13_23 h13_24
  simp [hgood0, h13_0]

/-! ## Section 2: Global Coleman–Gross Height Pairing `hGlob : Pic0 ℚ →+ Pic0 ℚ →+ ℤ_[7]` -/

/-- Total local height sum `hTot D E := -h7Loc D E + hAwaySum D E`. -/
noncomputable def hTot (D E : Div0 ℚ) : ℤ_[7] :=
  -h7Loc D E + hAwaySum D E

private lemma hTot_divFunc_left (f : (QfFuncField ℚ)ˣ) (E : Div0 ℚ)
    (hf_sm : SmoothAt13 (divFuncRaw f))
    (hdisj : Disjoint (divFuncRaw f).support E.1.support) :
    hTot (divFunc f) E = 0 := by
  unfold hTot
  rw [h7Loc_divFunc f E hdisj, hAwaySum_divFunc_left f E hf_sm hdisj, neg_add_cancel]

private lemma hTot_divFunc_right {D : Div0 ℚ} (hD_sm : SmoothAt13 D.1) (g : (QfFuncField ℚ)ˣ)
    (hdisj : Disjoint D.1.support (divFuncRaw g).support) :
    hTot D (divFunc g) = 0 := by
  unfold hTot
  rw [h7Loc_symm, h7Loc_divFunc g D hdisj.symm, hAwaySum_divFunc_right hD_sm g hdisj, neg_add_cancel]

private lemma hTot_add_left {D1 D2 E : Div0 ℚ}
    (h1_sm : SmoothAt13 D1.1) (h2_sm : SmoothAt13 D2.1)
    (h1 : Disjoint D1.1.support E.1.support) (h2 : Disjoint D2.1.support E.1.support) :
    hTot (D1 + D2) E = hTot D1 E + hTot D2 E := by
  unfold hTot
  rw [h7Loc_add_left h1 h2, hAwaySum_add_left h1_sm h2_sm h1 h2]; ring

private lemma hTot_add_right {D E1 E2 : Div0 ℚ} (hD_sm : SmoothAt13 D.1)
    (h1 : Disjoint D.1.support E1.1.support) (h2 : Disjoint D.1.support E2.1.support) :
    hTot D (E1 + E2) = hTot D E1 + hTot D E2 := by
  unfold hTot
  rw [h7Loc_add_right h1 h2, hAwaySum_add_right hD_sm h1 h2]; ring

private lemma hTot_symm {D E : Div0 ℚ} (hD_sm : SmoothAt13 D.1) (hE_sm : SmoothAt13 E.1) :
    hTot D E = hTot E D := by
  unfold hTot
  rw [h7Loc_symm, hAwaySum_symm hD_sm hE_sm]

private lemma smoothAt13_divFunc_of_add {D1 D2 : Stage2.Div ℚ} {f : (QfFuncField ℚ)ˣ}
    (h1 : SmoothAt13 D1) (h2 : SmoothAt13 D2) (heq : D2 = D1 + divFuncRaw f) :
    SmoothAt13 (divFuncRaw f) := by
  have hf_eq : divFuncRaw f = D2 - D1 := by rw [heq]; abel
  rw [hf_eq]
  intro hmem
  rcases Finset.mem_union.mp (redPts13_sub_subset D2 D1 hmem) with h | h
  · exact h2 h
  · exact h1 h

private lemma disjoint_of_add_divFunc {A B : Stage2.Div ℚ} {f : (QfFuncField ℚ)ˣ} {E : Stage2.Div ℚ}
    (hA : Disjoint A.support E.support) (hB : Disjoint B.support E.support)
    (heq : B = A + divFuncRaw f) :
    Disjoint (divFuncRaw f).support E.support := by
  have hf_eq : divFuncRaw f = B - A := by rw [heq]; abel
  rw [hf_eq]
  exact Disjoint.mono_left Finsupp.support_sub (Finset.disjoint_union_left.mpr ⟨hB, hA⟩)

private lemma redPts13_subset_of_abs_le_cg {A B : Stage2.Div ℚ} (hB_nn : 0 ≤ B)
    (hsub : divPosPart A + divNegPart A ≤ B) : redPts13 A ⊆ redPts13 B := by
  intro q hq
  rw [redPts13_of_nonneg hB_nn, Finset.mem_image]
  rcases Finset.mem_image.mp hq with ⟨v, hv, rfl⟩
  refine ⟨v, ?_, rfl⟩
  have h1 := mapDiv_nonneg (Rat.castHom Qbar) (add_nonneg (divPosPart_nonneg A) (divNegPart_nonneg A)) v
  have hle := mapDiv_nonneg (Rat.castHom Qbar) (sub_nonneg.mpr hsub) v
  rw [map_sub, Finsupp.sub_apply] at hle
  have hne := Finsupp.mem_support_iff.mp hv
  simp only [Finsupp.zero_apply] at h1 hle
  rw [Finsupp.mem_support_iff]; omega

private lemma degDiv_zero_cg (D : Div0 ℚ) : degDiv D.1 = 0 := D.2

private lemma add_val_cg (A B : Div0 ℚ) : (A + B).1 = A.1 + B.1 := rfl

/-- Core invariance theorem: `hTot D E = hTot D' E'` whenever `D ~ D'`, `E ~ E'`, `SmoothAt13 D.1`,
`SmoothAt13 D'.1`, `Disjoint D E`, `Disjoint D' E'` (NO `SmoothAt13` needed on `E` or `E'`!). -/
private lemma hTot_well_defined {D D' E E' : Div0 ℚ}
    (hD_sm : SmoothAt13 D.1) (hD'_sm : SmoothAt13 D'.1)
    (hDE : Disjoint D.1.support E.1.support) (hD'E' : Disjoint D'.1.support E'.1.support)
    (hD_eq : mkPic0 D.1 D.2 = mkPic0 D'.1 D'.2)
    (hE_eq : mkPic0 E.1 E.2 = mkPic0 E'.1 E'.2) :
    hTot D E = hTot D' E' := by
  let S_all : Stage2.Div ℚ := (divPosPart E.1 + divNegPart E.1) + (divPosPart E'.1 + divNegPart E'.1)
  have hS_nn : 0 ≤ S_all := add_nonneg (add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _))
    (add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _))
  obtain ⟨f1, hD1_sm, hf1_all⟩ := exists_moving_func_13 D hD_sm S_all
  let D1 : Div0 ℚ := D + divFunc f1
  have hD1_val : D1.1 = D.1 + divFuncRaw f1 := rfl
  have hD1_sm' : SmoothAt13 D1.1 := by rwa [hD1_val]
  have hD1_E : Disjoint D1.1.support E.1.support := by
    rw [hD1_val]
    exact disjoint_of_disjRed13 (hf1_all.mono_right (redPts13_subset_of_abs_le_cg hS_nn
      (le_add_of_nonneg_right (add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _)))))
  have hD1_E' : Disjoint D1.1.support E'.1.support := by
    rw [hD1_val]
    exact disjoint_of_disjRed13 (hf1_all.mono_right (redPts13_subset_of_abs_le_cg hS_nn
      (le_add_of_nonneg_left (add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _)))))
  -- Step A: `hTot D E = hTot D1 E`
  have hA : hTot D E = hTot D1 E := by
    have hf1_sm : SmoothAt13 (divFuncRaw f1) := smoothAt13_divFunc_of_add hD_sm hD1_sm' hD1_val
    have hf1_sm' : SmoothAt13 (divFunc f1).1 := by rwa [divFunc_val_cg]
    have hf1_disj : Disjoint (divFuncRaw f1).support E.1.support :=
      disjoint_of_add_divFunc hDE hD1_E hD1_val
    have hf1_disj' : Disjoint (divFunc f1).1.support E.1.support := by rwa [divFunc_val_cg]
    rw [show D1 = D + divFunc f1 from rfl, hTot_add_left hD_sm hf1_sm' hDE hf1_disj',
      hTot_divFunc_left f1 E hf1_sm hf1_disj, add_zero]
  -- Step B: `hTot D1 E = hTot D1 E'`
  have hB : hTot D1 E = hTot D1 E' := by
    obtain ⟨g, hg⟩ := (mkPic0_eq_iff (degDiv_zero_cg E') (degDiv_zero_cg E)).mp hE_eq.symm
    have hE'_eq : E' = E + divFunc g := Subtype.ext (by
      change E'.1 = E.1 + divFuncRaw g; rw [hg]; abel)
    have hg_disj : Disjoint D1.1.support (divFuncRaw g).support :=
      (disjoint_of_add_divFunc hD1_E.symm hD1_E'.symm (congrArg Subtype.val hE'_eq)).symm
    have hg_disj' : Disjoint D1.1.support (divFunc g).1.support := by rwa [divFunc_val_cg]
    rw [hE'_eq, hTot_add_right hD1_sm' hD1_E hg_disj', hTot_divFunc_right hD1_sm' g hg_disj, add_zero]
  -- Step C: `hTot D1 E' = hTot D' E'`
  have hC : hTot D1 E' = hTot D' E' := by
    have hD1_eq : mkPic0 D1.1 (degDiv_zero_cg D1) = mkPic0 D'.1 (degDiv_zero_cg D') := by
      have h1 : mkPic0 D1.1 (degDiv_zero_cg D1) = mkPic0 D.1 (degDiv_zero_cg D) :=
        (mkPic0_eq_iff (degDiv_zero_cg D1) (degDiv_zero_cg D)).mpr ⟨f1, by rw [hD1_val]; abel⟩
      exact h1.trans hD_eq
    obtain ⟨f2, hf2⟩ := (mkPic0_eq_iff (degDiv_zero_cg D') (degDiv_zero_cg D1)).mp hD1_eq.symm
    have hD'_eq : D' = D1 + divFunc f2 := Subtype.ext (by
      change D'.1 = D1.1 + divFuncRaw f2; rw [hf2]; abel)
    have hf2_sm : SmoothAt13 (divFuncRaw f2) :=
      smoothAt13_divFunc_of_add hD1_sm' hD'_sm (congrArg Subtype.val hD'_eq)
    have hf2_sm' : SmoothAt13 (divFunc f2).1 := by rwa [divFunc_val_cg]
    have hf2_disj : Disjoint (divFuncRaw f2).support E'.1.support :=
      disjoint_of_add_divFunc hD1_E' hD'E' (congrArg Subtype.val hD'_eq)
    have hf2_disj' : Disjoint (divFunc f2).1.support E'.1.support := by rwa [divFunc_val_cg]
    rw [hD'_eq, hTot_add_left hD1_sm' hf2_sm' hD1_E' hf2_disj',
      hTot_divFunc_left f2 E' hf2_sm hf2_disj, add_zero]
  exact hA.trans (hB.trans hC)

private lemma exists_smooth_disj_reps (x y : Pic0 ℚ) :
    ∃ (D E : Div0 ℚ), SmoothAt13 D.1 ∧ SmoothAt13 E.1 ∧ Disjoint D.1.support E.1.support ∧
      mkPic0 D.1 D.2 = x ∧ mkPic0 E.1 E.2 = y := by
  obtain ⟨D0, hD0_sm, hD0_eq⟩ := exists_smoothAt13_rep x
  obtain ⟨E, hE_sm, hE_eq⟩ := exists_smoothAt13_rep y
  obtain ⟨f, hD1_sm, hf_disj⟩ := exists_moving_func_13 D0 hD0_sm E.1
  let D1 : Div0 ℚ := D0 + divFunc f
  have hD1_val : D1.1 = D0.1 + divFuncRaw f := rfl
  refine ⟨D1, E, by rwa [hD1_val], hE_sm, by rw [hD1_val]; exact disjoint_of_disjRed13 hf_disj, ?_, hE_eq⟩
  have h1 : mkPic0 D1.1 (degDiv_zero_cg D1) = mkPic0 D0.1 (degDiv_zero_cg D0) :=
    (mkPic0_eq_iff (degDiv_zero_cg D1) (degDiv_zero_cg D0)).mpr ⟨f, by rw [hD1_val]; abel⟩
  exact h1.trans hD0_eq

private noncomputable def hGlobRaw (x y : Pic0 ℚ) : ℤ_[7] :=
  let h := exists_smooth_disj_reps x y
  hTot (Classical.choose h) (Classical.choose (Classical.choose_spec h))

private lemma hGlobRaw_eq_hTot {D E : Div0 ℚ} (hD_sm : SmoothAt13 D.1)
    (hDE : Disjoint D.1.support E.1.support) :
    hGlobRaw (mkPic0 D.1 D.2) (mkPic0 E.1 E.2) = hTot D E := by
  unfold hGlobRaw
  set h := exists_smooth_disj_reps (mkPic0 D.1 D.2) (mkPic0 E.1 E.2)
  set D0 := Classical.choose h
  set E0 := Classical.choose (Classical.choose_spec h)
  obtain ⟨hD0_sm, _, hD0E0, hD0_eq, hE0_eq⟩ := Classical.choose_spec (Classical.choose_spec h)
  exact hTot_well_defined hD0_sm hD_sm hD0E0 hDE hD0_eq hE0_eq

private lemma hGlobRaw_symm (x y : Pic0 ℚ) : hGlobRaw x y = hGlobRaw y x := by
  obtain ⟨D, E, hD_sm, hE_sm, hDE, rfl, rfl⟩ := exists_smooth_disj_reps x y
  rw [hGlobRaw_eq_hTot hD_sm hDE, hGlobRaw_eq_hTot hE_sm hDE.symm, hTot_symm hD_sm hE_sm]

private lemma hGlobRaw_add_left (x1 x2 y : Pic0 ℚ) :
    hGlobRaw (x1 + x2) y = hGlobRaw x1 y + hGlobRaw x2 y := by
  obtain ⟨E, hE_sm, rfl⟩ := exists_smoothAt13_rep y
  obtain ⟨D1, hD1_sm, rfl⟩ := exists_smoothAt13_rep x1
  obtain ⟨D2, hD2_sm, rfl⟩ := exists_smoothAt13_rep x2
  obtain ⟨f1, h1_sm, hf1⟩ := exists_moving_func_13 D1 hD1_sm E.1
  obtain ⟨f2, h2_sm, hf2⟩ := exists_moving_func_13 D2 hD2_sm E.1
  let D1' : Div0 ℚ := D1 + divFunc f1
  let D2' : Div0 ℚ := D2 + divFunc f2
  have h1_val : D1'.1 = D1.1 + divFuncRaw f1 := rfl
  have h2_val : D2'.1 = D2.1 + divFuncRaw f2 := rfl
  have h1_sm' : SmoothAt13 D1'.1 := Eq.mpr (congrArg SmoothAt13 h1_val) h1_sm
  have h2_sm' : SmoothAt13 D2'.1 := Eq.mpr (congrArg SmoothAt13 h2_val) h2_sm
  have h1_disj : Disjoint D1'.1.support E.1.support := by rw [h1_val]; exact disjoint_of_disjRed13 hf1
  have h2_disj : Disjoint D2'.1.support E.1.support := by rw [h2_val]; exact disjoint_of_disjRed13 hf2
  have h1_pic : mkPic0 D1'.1 D1'.2 = mkPic0 D1.1 D1.2 :=
    (mkPic0_eq_iff (degDiv_zero_cg D1') (degDiv_zero_cg D1)).mpr ⟨f1, by rw [h1_val]; abel⟩
  have h2_pic : mkPic0 D2'.1 D2'.2 = mkPic0 D2.1 D2.2 :=
    (mkPic0_eq_iff (degDiv_zero_cg D2') (degDiv_zero_cg D2)).mpr ⟨f2, by rw [h2_val]; abel⟩
  let D12 : Div0 ℚ := D1' + D2'
  have h12_val : D12.1 = D1'.1 + D2'.1 := rfl
  have h12_sm : SmoothAt13 D12.1 := fun h => by
    rw [h12_val] at h
    rcases Finset.mem_union.mp (redPts13_add_subset D1'.1 D2'.1 h) with ha | hb
    · exact h1_sm' ha
    · exact h2_sm' hb
  have h12_disj : Disjoint D12.1.support E.1.support := by
    rw [h12_val]
    exact Disjoint.mono_left Finsupp.support_add (Finset.disjoint_union_left.mpr ⟨h1_disj, h2_disj⟩)
  have hsum_pic : mkPic0 D1.1 D1.2 + mkPic0 D2.1 D2.2 = mkPic0 D12.1 D12.2 := by
    rw [← h1_pic, ← h2_pic, ← mkPic0_add (degDiv_zero_cg D1') (degDiv_zero_cg D2')]
    exact mkPic0_congr h12_val.symm _ (degDiv_zero_cg D12)
  rw [hsum_pic, ← h1_pic, ← h2_pic,
    hGlobRaw_eq_hTot h12_sm h12_disj, hGlobRaw_eq_hTot h1_sm' h1_disj, hGlobRaw_eq_hTot h2_sm' h2_disj,
    show D12 = D1' + D2' from rfl, hTot_add_left h1_sm' h2_sm' h1_disj h2_disj]

private lemma hGlobRaw_zero_right (x : Pic0 ℚ) : hGlobRaw x 0 = 0 := by
  have h := hGlobRaw_add_left 0 0 x
  rw [add_zero] at h
  rw [hGlobRaw_symm]; linear_combination -h

private lemma hGlobRaw_add_right (x y1 y2 : Pic0 ℚ) :
    hGlobRaw x (y1 + y2) = hGlobRaw x y1 + hGlobRaw x y2 := by
  rw [hGlobRaw_symm, hGlobRaw_add_left, hGlobRaw_symm y1 x, hGlobRaw_symm y2 x]

/-- **Global 7-Adic Coleman–Gross Height Pairing** `hGlob : Pic0 ℚ →+ Pic0 ℚ →+ ℤ_[7]`. -/
noncomputable def hGlob : Pic0 ℚ →+ Pic0 ℚ →+ ℤ_[7] where
  toFun x :=
    { toFun := fun y => hGlobRaw x y
      map_zero' := hGlobRaw_zero_right x
      map_add' := fun y1 y2 => hGlobRaw_add_right x y1 y2 }
  map_zero' := AddMonoidHom.ext fun y => by
    change hGlobRaw 0 y = 0; rw [hGlobRaw_symm]; exact hGlobRaw_zero_right y
  map_add' x1 x2 := AddMonoidHom.ext fun y => hGlobRaw_add_left x1 x2 y

theorem hGlob_symm (x y : Pic0 ℚ) : hGlob x y = hGlob y x :=
  hGlobRaw_symm x y

/-- **Global-to-Local Decomposition Theorem** (NO `SmoothAt13` required on `E`!):
for EVERY `D, E : Div0 ℚ` with `SmoothAt13 D.1` and `Disjoint D.1.support E.1.support`,
`hGlob (mkPic0 D.1 D.2) (mkPic0 E.1 E.2) = -h7Loc D E + hAwaySum D E`. -/
theorem hGlob_eq_decomp {D E : Div0 ℚ} (hD_sm : SmoothAt13 D.1)
    (hDE : Disjoint D.1.support E.1.support) :
    hGlob (mkPic0 D.1 D.2) (mkPic0 E.1 E.2) = -h7Loc D E + hAwaySum D E :=
  hGlobRaw_eq_hTot hD_sm hDE

/-! ## Section 3: 6th Linearly Independent Mod-`7^5` Pairing `-h7Loc (P₆ - P₂) (P₁ - P₀)` -/

private noncomputable def xmYmZ_Z7 : V 1 ℤ_[7] := linFormV1 1 (-1) (-1)
private noncomputable def zLine_Z7 : V 1 ℤ_[7] := linFormV1 0 0 1
private def xmYmZ_list5 : List ℕ := [1, 16806, 16806]
private def zLine_list5 : List ℕ := [0, 0, 1]

private theorem xmYmZ_Q7_eq :
    mapV 1 (algebraMap ℤ_[7] ℚ_[7]) xmYmZ_Z7 = mapV 1 (algebraMap ℚ ℚ_[7]) certLineXmYmZ_V1 := by
  simp [xmYmZ_Z7, certLineXmYmZ_V1, linFormV1, mapV_add, mapV_neg, mapV_monToV]

private theorem zLine_Q7_eq :
    mapV 1 (algebraMap ℤ_[7] ℚ_[7]) zLine_Z7 = mapV 1 (algebraMap ℚ ℚ_[7]) certLineZ_V1 := by
  simp [zLine_Z7, certLineZ_V1, linFormV1, mapV_monToV]

private lemma xmYmZ_Q_ne : certLineXmYmZ_V1 ≠ 0 := fun h0 => by
  have h := evalV_linFormV1 (1 : ℚ) (-1) (-1) 1 0 0 (by unfold qfPoly; ring)
  change evalV 1 certLineXmYmZ_V1 1 0 0 = _ at h
  rw [h0, evalV_zero] at h; norm_num at h

private lemma zLine_Q_ne : certLineZ_V1 ≠ 0 := fun h0 => by
  have h := evalV_linFormV1 (0 : ℚ) 0 1 1 0 1 (by unfold qfPoly; ring)
  change evalV 1 certLineZ_V1 1 0 1 = _ at h
  rw [h0, evalV_zero] at h; norm_num at h

private theorem xmYmZ_Q7_ne : mapV 1 (algebraMap ℤ_[7] ℚ_[7]) xmYmZ_Z7 ≠ 0 := by
  rw [xmYmZ_Q7_eq]; intro h0; apply xmYmZ_Q_ne; ext m
  exact (algebraMap ℚ ℚ_[7]).injective ((congrFun h0 m).trans (map_zero _).symm)

private theorem zLine_Q7_ne : mapV 1 (algebraMap ℤ_[7] ℚ_[7]) zLine_Z7 ≠ 0 := by
  rw [zLine_Q7_eq]; intro h0; apply zLine_Q_ne; ext m
  exact (algebraMap ℚ ℚ_[7]).injective ((congrFun h0 m).trans (map_zero _).symm)

private noncomputable def uXmYmZQ : (QfFuncField ℚ)ˣ :=
  toFuncFieldUnit 1 certLineXmYmZ_V1 xmYmZ_Q_ne / toFuncFieldUnit 1 certLineZ_V1 zLine_Q_ne

private noncomputable def uXmYmZQ7 : (QfFuncField ℚ_[7])ˣ :=
  toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ_[7] ℚ_[7]) xmYmZ_Z7) xmYmZ_Q7_ne /
  toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ_[7] ℚ_[7]) zLine_Z7) zLine_Q7_ne

private theorem mapDiv_uXmYmZQ :
    mapDiv (algebraMap ℚ ℚ_[7]) (divFuncRaw uXmYmZQ) = divFuncRaw uXmYmZQ7 := by
  have h1 : divFuncRaw uXmYmZQ = divHom 1 certLineXmYmZ_V1 xmYmZ_Q_ne - divHom 1 certLineZ_V1 zLine_Q_ne := by
    ext v; simp only [uXmYmZQ, divHom, divFuncRaw_apply, ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
  have h2 : divFuncRaw uXmYmZQ7 =
      divHom 1 (mapV 1 (algebraMap ℤ_[7] ℚ_[7]) xmYmZ_Z7) xmYmZ_Q7_ne -
      divHom 1 (mapV 1 (algebraMap ℤ_[7] ℚ_[7]) zLine_Z7) zLine_Q7_ne := by
    ext v; simp only [uXmYmZQ7, divHom, divFuncRaw_apply, ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
  have hcongr : ∀ {u1 u2 : V 1 ℚ_[7]} (h : u1 = u2) (h1 : u1 ≠ 0) (h2 : u2 ≠ 0),
      divHom 1 u1 h1 = divHom 1 u2 h2 := by rintro _ _ rfl _ _; rfl
  rw [h1, map_sub, mapDiv_divHom, mapDiv_divHom, h2]
  exact congrArg₂ (· - ·) (hcongr xmYmZ_Q7_eq.symm _ xmYmZ_Q7_ne) (hcongr zLine_Q7_eq.symm _ zLine_Q7_ne)

private theorem xmYmZ_mod5 (i : Fin (reducedMonList 1).length) :
    PadicInt.toZModPow 5 (finOfVec 1 xmYmZ_Z7 i) = (xmYmZ_list5.getD i.1 0 : ZMod (7 ^ 5)) := by
  have h : mapV 1 (PadicInt.toZModPow 5) xmYmZ_Z7 =
      vecOfFin 1 fun j => (xmYmZ_list5.getD j.1 0 : ZMod (7 ^ 5)) := by
    have hm : mapV 1 (PadicInt.toZModPow 5) xmYmZ_Z7 = linFormV1 (1 : ZMod (7 ^ 5)) (-1) (-1) := by
      simp [xmYmZ_Z7, linFormV1, mapV_add, mapV_neg, mapV_monToV]
    rw [hm]; decide +kernel
  have hi := congrFun h ((reducedMonEquivFin 1).symm i)
  simpa [mapV, finOfVec, vecOfFin] using hi

private theorem zLine_mod5 (i : Fin (reducedMonList 1).length) :
    PadicInt.toZModPow 5 (finOfVec 1 zLine_Z7 i) = (zLine_list5.getD i.1 0 : ZMod (7 ^ 5)) := by
  have h : mapV 1 (PadicInt.toZModPow 5) zLine_Z7 =
      vecOfFin 1 fun j => (zLine_list5.getD j.1 0 : ZMod (7 ^ 5)) := by
    have hm : mapV 1 (PadicInt.toZModPow 5) zLine_Z7 = linFormV1 (0 : ZMod (7 ^ 5)) 0 1 := by
      simp [zLine_Z7, linFormV1, mapV_monToV]
    rw [hm]; decide +kernel
  have hi := congrFun h ((reducedMonEquivFin 1).symm i)
  simpa [mapV, finOfVec, vecOfFin] using hi

private theorem P6_sub_P2_relation_Q7 :
    Finsupp.single (ptPlace (P6_pt ℚ_[7])) (1 : ℤ) - Finsupp.single (ptPlace (P2_pt ℚ_[7])) 1 =
      (3 : ℤ) • (Finsupp.single (ptPlace (P1_pt ℚ_[7])) 1 - Finsupp.single (Place.inf .P0) 1) -
      (Finsupp.single (ptPlace (P2_pt ℚ_[7])) 1 - Finsupp.single (Place.inf .P0) 1) -
      (3 : ℤ) • (Finsupp.single (ptPlace (P4_pt ℚ_[7])) 1 - Finsupp.single (Place.inf .P0) 1) +
      divFuncRaw uXmYmZQ7 - divFuncRaw gRelUnitQ7 := by
  have hdivQ : divFuncRaw uXmYmZQ =
      (Finsupp.single (ptPlace (P2_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) +
      (Finsupp.single (ptPlace (P3_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) +
      (Finsupp.single (ptPlace (P6_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) -
      (Finsupp.single (ptPlace (P1_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) := by
    have h1 : divFuncRaw uXmYmZQ = divHom 1 certLineXmYmZ_V1 xmYmZ_Q_ne - divHom 1 certLineZ_V1 zLine_Q_ne := by
      ext v; simp only [uXmYmZQ, divHom, divFuncRaw_apply, ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
    rw [h1, divHom_certLineXmYmZ, divHom_certLineZ]
    simp only [H_Z, ptPlace_P1, ptPlace_P2]
    ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]; ring
  have hdivQ7 := congrArg (mapDiv (algebraMap ℚ ℚ_[7])) hdivQ
  have hP0_inf : mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (Place.inf .P0) (1 : ℤ)) =
      Finsupp.single (Place.inf .P0) 1 := by
    rw [← ptPlace_P0 ℚ, mapDiv_ptPlace]
    have hP0 : mapPt (algebraMap ℚ ℚ_[7]) (P0_pt ℚ) = P0_pt ℚ_[7] := by
      rw [P0_pt, P0_pt, mapPt]
      change mkPt (algebraMap ℚ ℚ_[7] 1) (algebraMap ℚ ℚ_[7] 0) (algebraMap ℚ ℚ_[7] 0) _ _ = mkPt 1 0 0 _ _
      rw [mkPt_eq_iff]; exact ⟨1, one_ne_zero, by simp, by simp, by simp⟩
    rw [hP0, ptPlace_P0]
  rw [mapDiv_uXmYmZQ] at hdivQ7
  simp only [map_add, map_sub, mapDiv_ptPlace, mapPt_P1, mapPt_P2, mapPt_P3, mapPt_P6, hP0_inf] at hdivQ7
  rw [D3_relation_Q7] at hdivQ7
  set d1 : Stage2.Div ℚ_[7] := Finsupp.single (ptPlace (P1_pt ℚ_[7])) 1 - Finsupp.single (Place.inf .P0) 1
  set d2 : Stage2.Div ℚ_[7] := Finsupp.single (ptPlace (P2_pt ℚ_[7])) 1 - Finsupp.single (Place.inf .P0) 1
  set d4 : Stage2.Div ℚ_[7] := Finsupp.single (ptPlace (P4_pt ℚ_[7])) 1 - Finsupp.single (Place.inf .P0) 1
  set d6 : Stage2.Div ℚ_[7] := Finsupp.single (ptPlace (P6_pt ℚ_[7])) 1 - Finsupp.single (Place.inf .P0) 1
  have h62 : Finsupp.single (ptPlace (P6_pt ℚ_[7])) (1 : ℤ) - Finsupp.single (ptPlace (P2_pt ℚ_[7])) 1 = d6 - d2 := by
    dsimp only [d6, d2]; abel
  rw [h62]
  have h6_eq : d6 = divFuncRaw uXmYmZQ7 - d2 - ((-2 : ℤ) • d1 - d2 + (3 : ℤ) • d4 + divFuncRaw gRelUnitQ7) + d1 := by
    rw [hdivQ7]; abel
  rw [h6_eq]; module

private theorem divFuncRaw_zpow_cg (u : (QfFuncField ℚ_[7])ˣ) (z : ℤ) :
    divFuncRaw (u ^ z) = z • divFuncRaw u := by
  ext v; simp [divFuncRaw_apply, ordAt_zpow]

private theorem pt_P1_Q7_eq_cg :
    P1_pt ℚ_[7] = mkPt ((0 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ((0 : ℤ) : ℚ_[7]) ptD1_ne ptD1_qfPoly := by
  rw [P1_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩

private theorem pt_P2_Q7_eq_cg :
    P2_pt ℚ_[7] = mkPt ((1 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ((0 : ℤ) : ℚ_[7]) ptD2_ne ptD2_qfPoly := by
  rw [P2_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩

private theorem pt_P4_Q7_eq_cg :
    P4_pt ℚ_[7] = mkPt ((1 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ptD4_ne ptD4_qfPoly := by
  rw [P4_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩

private theorem pairTinyA_B0_mod5 (iD : Fin 3) :
    PadicInt.toZModPow 5 (pairTinyList
      (match iD with
        | 0 => [(.P1, 0, chainResultD1.mA0), (.P2, 0, chainResultD1.mA1), (.P3, 0, chainResultD1.mA2)]
        | 1 => [(.P1, 0, chainResultD2.mA0), (.P2, 0, chainResultD2.mA1), (.P3, 0, chainResultD2.mA2)]
        | 2 => [(.P1, 0, chainResultD4.mA0), (.P2, 0, chainResultD4.mA1), (.P3, 0, chainResultD4.mA2)])
      [(.V0, 0, chainResultD1.mB0), (.V1, 0, chainResultD1.mB1), (.V2, 0, chainResultD1.mB2)]
      (by intro t₁ h1 t₂ h2; fin_cases iD <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2 <;>
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> decide)) =
      pairTinyMod5 iD 0 := by
  have h3x3 : ∀ (a0 a1 a2 : ℤ_[7]) (ca0 ca1 ca2 : ℕ),
      PadicInt.toZModPow 4 a0 = ca0 → PadicInt.toZModPow 4 a1 = ca1 → PadicInt.toZModPow 4 a2 = ca2 →
      ∀ hd : ∀ t₁ ∈ [(Disk11.P1, 0, a0), (Disk11.P2, 0, a1), (Disk11.P3, 0, a2)],
             ∀ t₂ ∈ [(Disk11.V0, 0, chainResultD1.mB0), (Disk11.V1, 0, chainResultD1.mB1), (Disk11.V2, 0, chainResultD1.mB2)],
             t₂.1 ≠ t₁.1,
      PadicInt.toZModPow 5 (pairTinyList [(Disk11.P1, 0, a0), (Disk11.P2, 0, a1), (Disk11.P3, 0, a2)]
        [(Disk11.V0, 0, chainResultD1.mB0), (Disk11.V1, 0, chainResultD1.mB1), (Disk11.V2, 0, chainResultD1.mB2)] hd) =
        ∑ r : Fin 3, ∑ s : Fin 3,
          ModBiv4.evalDoubleInt5 (bidiff4_AB r s) 0 ((![ca0, ca1, ca2] r : ℕ) : ZMod (7 ^ 5))
            0 ((chainCB 0 s : ℕ) : ZMod (7 ^ 5)) := by
    intro a0 a1 a2 ca0 ca1 ca2 ha0 ha1 ha2 hd
    simp only [pairTinyList, pairTinySingle, add_zero, map_add,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha0 chainResultD1.hmB0,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha0 chainResultD1.hmB1,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha0 chainResultD1.hmB2,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha1 chainResultD1.hmB0,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha1 chainResultD1.hmB1,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha1 chainResultD1.hmB2,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha2 chainResultD1.hmB0,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha2 chainResultD1.hmB1,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha2 chainResultD1.hmB2,
      toModBiv4_bidiffBivPS_P1_V0, toModBiv4_bidiffBivPS_P1_V1, toModBiv4_bidiffBivPS_P1_V2,
      toModBiv4_bidiffBivPS_P2_V0, toModBiv4_bidiffBivPS_P2_V1, toModBiv4_bidiffBivPS_P2_V2,
      toModBiv4_bidiffBivPS_P3_V0, toModBiv4_bidiffBivPS_P3_V1, toModBiv4_bidiffBivPS_P3_V2,
      chainCB, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  fin_cases iD
  · simpa [pairTinyMod5, chainCA, Fin.sum_univ_three] using
      h3x3 _ _ _ _ _ _ chainResultD1.hmA0 chainResultD1.hmA1 chainResultD1.hmA2 _
  · simpa [pairTinyMod5, chainCA, Fin.sum_univ_three] using
      h3x3 _ _ _ _ _ _ chainResultD2.hmA0 chainResultD2.hmA1 chainResultD2.hmA2 _
  · simpa [pairTinyMod5, chainCA, Fin.sum_univ_three] using
      h3x3 _ _ _ _ _ _ chainResultD4.hmA0 chainResultD4.hmA1 chainResultD4.hmA2 _

private def logXmYmZOnB0 : ZMod (7 ^ 5) :=
  ∑ s : Fin 3, log7RatioDiskDiff5 1 xmYmZ_list5 zLine_list5 (diskB3B s) (chainCB 0 s)

-- Individual mod-`7^5` evaluations (checked cleanly by `decide +kernel`!)
private theorem pairTiny_00_cg : pairTinyMod5 0 0 = 13916 := by decide +kernel
private theorem pairTiny_10_cg : pairTinyMod5 1 0 = 12446 := by decide +kernel
private theorem pairTiny_20_cg : pairTinyMod5 2 0 = 14602 := by decide +kernel
private theorem logChainA_00_cg : logChainAOnB5 0 0 = 10353 := by decide +kernel
private theorem logChainA_10_cg : logChainAOnB5 1 0 = 8043 := by decide +kernel
private theorem logChainA_20_cg : logChainAOnB5 2 0 = 2947 := by decide +kernel
private theorem logL10_0_cg : logL10OnB5 0 = 14308 := by decide +kernel
private theorem logGrel_0_cg : logGrelOnB5 0 = 2674 := by decide +kernel
private theorem logXmYmZ_0_cg : logXmYmZOnB0 = log7RatioDiskDiff5 1 xmYmZ_list5 zLine_list5 .V0 (chainCB 0 0) +
    log7RatioDiskDiff5 1 xmYmZ_list5 zLine_list5 .V1 (chainCB 0 1) +
    log7RatioDiskDiff5 1 xmYmZ_list5 zLine_list5 .V2 (chainCB 0 2) := by
  unfold logXmYmZOnB0; rw [Fin.sum_univ_three]; rfl
private theorem logXmYmZ_V0_cg : log7RatioDiskDiff5 1 xmYmZ_list5 zLine_list5 .V0 96 = 15687 := by decide +kernel
private theorem logXmYmZ_V1_cg : log7RatioDiskDiff5 1 xmYmZ_list5 zLine_list5 .V1 2353 = 15995 := by decide +kernel
private theorem logXmYmZ_V2_cg : log7RatioDiskDiff5 1 xmYmZ_list5 zLine_list5 .V2 1488 = 13916 := by decide +kernel
private theorem logXmYmZ_0_val : logXmYmZOnB0 = (15687 : ZMod (7 ^ 5)) + 15995 + 13916 := by
  rw [logXmYmZ_0_cg]
  change log7RatioDiskDiff5 1 xmYmZ_list5 zLine_list5 .V0 96 +
    log7RatioDiskDiff5 1 xmYmZ_list5 zLine_list5 .V1 2353 +
    log7RatioDiskDiff5 1 xmYmZ_list5 zLine_list5 .V2 1488 = _
  rw [logXmYmZ_V0_cg, logXmYmZ_V1_cg, logXmYmZ_V2_cg]
private theorem chainBLog_0_P2_cg : chainBLogPt5 (chainFSteps5 0) (chainFWB5 0) 1 1 0 = 15309 := by decide +kernel
private theorem chainBLog_0_P6_cg : chainBLogPt5 (chainFSteps5 0) (chainFWB5 0) 5 3 2 = 3766 := by decide +kernel
private theorem logL10_P2_cg : log7RatioPt5 1 L1_list5 L0_list5 1 1 0 = 10570 := by decide +kernel
private theorem logL10_P6_cg : log7RatioPt5 1 L1_list5 L0_list5 5 3 2 = 11935 := by decide +kernel

private theorem hu_u0_cg (s : Fin 3) : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
    (evalListModSer5 6 u0_cube_list5 (diskB3B s)).c0 ≠ 0 := by fin_cases s <;> decide +kernel
private theorem hu_uqA_cg (s : Fin 3) : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
    (evalListModSer5 4 uqA_list5 (diskB3B s)).c0 ≠ 0 := by fin_cases s <;> decide +kernel
private theorem hu_L1_cg (s : Fin 3) : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
    (evalListModSer5 1 L1_list5 (diskB3B s)).c0 ≠ 0 := by fin_cases s <;> decide +kernel
private theorem hu_L0_cg (s : Fin 3) : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
    (evalListModSer5 1 L0_list5 (diskB3B s)).c0 ≠ 0 := by fin_cases s <;> decide +kernel
private theorem hu_gN_cg (s : Fin 3) : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
    (evalListModSer5 2 gRelNum_list5 (diskB3B s)).c0 ≠ 0 := by fin_cases s <;> decide +kernel
private theorem hu_gD_cg (s : Fin 3) : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
    (evalListModSer5 2 gRelDen_list5 (diskB3B s)).c0 ≠ 0 := by fin_cases s <;> decide +kernel
private theorem hu_X_cg (s : Fin 3) : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
    (evalListModSer5 1 xmYmZ_list5 (diskB3B s)).c0 ≠ 0 := by fin_cases s <;> decide +kernel
private theorem hu_Z_cg (s : Fin 3) : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
    (evalListModSer5 1 zLine_list5 (diskB3B s)).c0 ≠ 0 := by fin_cases s <;> decide +kernel
private theorem hu_fS_0_cg (k : Fin 14) (s : Fin 3) : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
    (evalListModSer5 6 (chainFSteps5 0 k) (diskB3B s)).c0 ≠ 0 := by fin_cases s <;> fin_cases k <;> decide +kernel
private theorem hu_fS_1_cg (k : Fin 14) (s : Fin 3) : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
    (evalListModSer5 6 (chainFSteps5 1 k) (diskB3B s)).c0 ≠ 0 := by fin_cases s <;> fin_cases k <;> decide +kernel
private theorem hu_fS_2_cg (k : Fin 14) (s : Fin 3) : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
    (evalListModSer5 6 (chainFSteps5 2 k) (diskB3B s)).c0 ≠ 0 := by fin_cases s <;> fin_cases k <;> decide +kernel
private theorem hu_fWA_cg (iD : Fin 3) (s : Fin 3) : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
    (evalListModSer5 4 (chainFWA5 iD) (diskB3B s)).c0 ≠ 0 := by fin_cases iD <;> fin_cases s <;> decide +kernel
private theorem hu_fS0_P6_cg (k : Fin 14) : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
    (evalListPt5 6 (chainFSteps5 0 k) 5 3 2) ≠ 0 := by fin_cases k <;> decide +kernel
private theorem hu_fS0_P2_cg (k : Fin 14) : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
    (evalListPt5 6 (chainFSteps5 0 k) 1 1 0) ≠ 0 := by fin_cases k <;> decide +kernel
private theorem hu_misc_P6P2_cg :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListPt5 1 L1_list5 5 3 2) ≠ 0 ∧
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListPt5 1 L0_list5 5 3 2) ≠ 0 ∧
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListPt5 1 L1_list5 1 1 0) ≠ 0 ∧
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListPt5 1 L0_list5 1 1 0) ≠ 0 ∧
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListPt5 6 u0_cube_list5 5 3 2) ≠ 0 ∧
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListPt5 4 (chainFWB5 0) 5 3 2) ≠ 0 ∧
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListPt5 4 uqB_list5 5 3 2) ≠ 0 ∧
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListPt5 6 u0_cube_list5 1 1 0) ≠ 0 ∧
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListPt5 4 (chainFWB5 0) 1 1 0) ≠ 0 ∧
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListPt5 4 uqB_list5 1 1 0) ≠ 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- **6th Linearly Independent Mod-`7^5` Pairing**:
`-h7Loc (P₆ - P₂) (P₁ - P₀) ≡ (3, -1, -3) · Gmat · (1, 0, 0) (mod 7^5)`! -/
theorem h7Loc_P6P2_P1P0_mod5 :
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (P6_pt ℚ) (P2_pt ℚ)) (divDiffPt (P1_pt ℚ) (P0_pt ℚ))) =
      gmatPairMod5 ![3, -1, -3] ![1, 0, 0] := by
  let DQ : Div0 ℚ := divDiffPt (P6_pt ℚ) (P2_pt ℚ)
  let EQ : Div0 ℚ := divDiffPt (P1_pt ℚ) (P0_pt ℚ)
  let D7 : Div0 ℚ_[7] := mapDiv0Q7 DQ
  let E7 : Div0 ℚ_[7] := mapDiv0Q7 EQ
  have hφ : ratToQ7 = algebraMap ℚ ℚ_[7] := RingHom.ext fun q => by simp [ratToQ7]
  have hP0_map : mapPt (algebraMap ℚ ℚ_[7]) (P0_pt ℚ) = P0_pt ℚ_[7] := by
    rw [P0_pt, P0_pt, mapPt]
    change mkPt (algebraMap ℚ ℚ_[7] 1) (algebraMap ℚ ℚ_[7] 0) (algebraMap ℚ ℚ_[7] 0) _ _ = mkPt 1 0 0 _ _
    rw [mkPt_eq_iff]; exact ⟨1, one_ne_zero, by simp, by simp, by simp⟩
  have hD7_val : D7.1 = Finsupp.single (ptPlace (P6_pt ℚ_[7])) 1 - Finsupp.single (ptPlace (P2_pt ℚ_[7])) 1 := by
    simp [D7, DQ, mapDiv0Q7, mapDivQ7, hφ, divDiffPt, map_sub, mapDiv_ptPlace, mapPt_P6, mapPt_P2]
  have hE7_val : E7.1 = Finsupp.single (ptPlace (P1_pt ℚ_[7])) 1 - Finsupp.single (Place.inf .P0) 1 := by
    change mapDiv ratToQ7 (Finsupp.single (ptPlace (P1_pt ℚ)) 1 - Finsupp.single (ptPlace (P0_pt ℚ)) 1) = _
    rw [hφ, map_sub, mapDiv_ptPlace, mapDiv_ptPlace, mapPt_P1, hP0_map, ptPlace_P0]
  let tinyA0 : List (Disk11 × ℤ_[7] × ℤ_[7]) := [(.P1, 0, chainResultD1.mA0), (.P2, 0, chainResultD1.mA1), (.P3, 0, chainResultD1.mA2)]
  let tinyA1 : List (Disk11 × ℤ_[7] × ℤ_[7]) := [(.P1, 0, chainResultD2.mA0), (.P2, 0, chainResultD2.mA1), (.P3, 0, chainResultD2.mA2)]
  let tinyA2 : List (Disk11 × ℤ_[7] × ℤ_[7]) := [(.P1, 0, chainResultD4.mA0), (.P2, 0, chainResultD4.mA1), (.P3, 0, chainResultD4.mA2)]
  let tinyB0 : List (Disk11 × ℤ_[7] × ℤ_[7]) := [(.V0, 0, chainResultD1.mB0), (.V1, 0, chainResultD1.mB1), (.V2, 0, chainResultD1.mB2)]
  let L_D := tinyScale 3 tinyA0 ++ tinyScale (-1) tinyA1 ++ tinyScale (-3) tinyA2
  let f_D : (QfFuncField ℚ_[7])ˣ :=
    uL10Q7 ^ (-659 : ℤ) *
    (chainResultD1.uChainA ^ (3 : ℤ) * chainResultD2.uChainA ^ (-1 : ℤ) * chainResultD4.uChainA ^ (-3 : ℤ)) *
    (uXmYmZQ7 ^ (659 : ℤ) * gRelUnitQ7 ^ (-659 : ℤ))
  let g_E : (QfFuncField ℚ_[7])ˣ := uL10Q7 ^ (659 : ℕ) * chainResultD1.uChainB
  have hdecA0 : 659 • (Finsupp.single (ptPlace (P1_pt ℚ_[7])) (1 : ℤ) - Finsupp.single (Place.inf .P0) 1) =
      tinyDiv tinyA0 + divFuncRaw (uL10Q7 ^ (659 : ℕ) * chainResultD1.uChainA) := by
    simpa [tinyA0, ChainReadoutResult.uChainA, uL10Q7, pt_P1_Q7_eq_cg, mul_assoc] using chainResultD1.hdecompA
  have hdecA1 : 659 • (Finsupp.single (ptPlace (P2_pt ℚ_[7])) (1 : ℤ) - Finsupp.single (Place.inf .P0) 1) =
      tinyDiv tinyA1 + divFuncRaw (uL10Q7 ^ (659 : ℕ) * chainResultD2.uChainA) := by
    simpa [tinyA1, ChainReadoutResult.uChainA, uL10Q7, pt_P2_Q7_eq_cg, mul_assoc] using chainResultD2.hdecompA
  have hdecA2 : 659 • (Finsupp.single (ptPlace (P4_pt ℚ_[7])) (1 : ℤ) - Finsupp.single (Place.inf .P0) 1) =
      tinyDiv tinyA2 + divFuncRaw (uL10Q7 ^ (659 : ℕ) * chainResultD4.uChainA) := by
    simpa [tinyA2, ChainReadoutResult.uChainA, uL10Q7, pt_P4_Q7_eq_cg, mul_assoc] using chainResultD4.hdecompA
  have hg_E : 659 • E7.1 = tinyDiv tinyB0 + divFuncRaw g_E := by
    rw [hE7_val]
    simpa [tinyB0, g_E, ChainReadoutResult.uChainB, uL10Q7, pt_P1_Q7_eq_cg, mul_assoc] using chainResultD1.hdecompB
  have hf_D : 659 • D7.1 = tinyDiv L_D + divFuncRaw f_D := by
    have hns : ∀ (k : ℤ) (X : Stage2.Div ℚ_[7]), (659 : ℕ) • (k • X) = k • ((659 : ℕ) • X) := fun k X => by
      rw [← natCast_zsmul, ← natCast_zsmul, smul_comm]
    rw [hD7_val, P6_sub_P2_relation_Q7, smul_sub, smul_add, smul_sub, smul_sub,
      hns 3, hns 3, hdecA0, hdecA1, hdecA2]
    simp only [L_D, tinyDiv_append, tinyDiv_tinyScale, f_D, divFuncRaw_mul, divFuncRaw_zpow_cg]
    have hpow659 : divFuncRaw (uL10Q7 ^ (659 : ℕ)) = (659 : ℕ) • divFuncRaw uL10Q7 := by
      ext v; simp [divFuncRaw_apply, ordAt_pow]
    rw [hpow659]
    ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have hLD_disks : ∀ t ∈ L_D, t.1 = .P1 ∨ t.1 = .P2 ∨ t.1 = .P3 := by
    intro t ht; simp only [L_D, List.mem_append] at ht
    rcases ht with (h | h) | h
    · obtain ⟨s, hs, hst⟩ := mem_tinyScale_disk h; rw [← hst]
      simp only [tinyA0, List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl <;> simp
    · obtain ⟨s, hs, hst⟩ := mem_tinyScale_disk h; rw [← hst]
      simp only [tinyA1, List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl <;> simp
    · obtain ⟨s, hs, hst⟩ := mem_tinyScale_disk h; rw [← hst]
      simp only [tinyA2, List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl <;> simp
  have hLE_disks : ∀ t ∈ tinyB0, t.1 = .V0 ∨ t.1 = .V1 ∨ t.1 = .V2 := by
    intro t ht; simp only [tinyB0, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp
  have hdisj_AB : ∀ t₁ ∈ L_D, ∀ t₂ ∈ tinyB0, t₂.1 ≠ t₁.1 := fun t₁ h1 t₂ h2 => by
    rcases hLD_disks t₁ h1 with h1' | h1' | h1' <;> rcases hLE_disks t₂ h2 with h2' | h2' | h2' <;>
      rw [h1', h2'] <;> decide
  have hE_in_B : ∀ t₂ ∈ tinyB0, t₂.1 ∈ quadB.toFinset := fun t₂ h2 => by
    rcases hLE_disks t₂ h2 with h | h | h <;> rw [h] <;> decide
  have hDE_Q : Disjoint DQ.1.support EQ.1.support := by
    have hpt_ne : ∀ (P Q : QfPoint ℚ), P ≠ Q → ptPlace P ≠ ptPlace Q := fun P Q h h' => h (ptPlace_injective ℚ h')
    have h61 : P6_pt ℚ ≠ P1_pt ℚ := fun h => by
      rcases mkPt_eq_iff.mp h with ⟨c, _, hx, _, _⟩; norm_num at hx
    have h60 : P6_pt ℚ ≠ P0_pt ℚ := fun h => by
      rcases mkPt_eq_iff.mp h with ⟨c, _, _, hy, _⟩; norm_num at hy
    have h21 : P2_pt ℚ ≠ P1_pt ℚ := fun h => by
      rcases mkPt_eq_iff.mp h with ⟨c, _, hx, _, _⟩; norm_num at hx
    have h20 : P2_pt ℚ ≠ P0_pt ℚ := fun h => by
      rcases mkPt_eq_iff.mp h with ⟨c, _, _, hy, _⟩; norm_num at hy
    rw [Finset.disjoint_left]; intro v hvD hvE
    rcases Finset.mem_union.mp (Finsupp.support_sub hvD) with ha | hb <;>
      rcases Finset.mem_union.mp (Finsupp.support_sub hvE) with hc | hd
    · exact hpt_ne _ _ h61 ((Finset.mem_singleton.mp (Finsupp.support_single_subset ha)).symm.trans
        (Finset.mem_singleton.mp (Finsupp.support_single_subset hc)))
    · exact hpt_ne _ _ h60 ((Finset.mem_singleton.mp (Finsupp.support_single_subset ha)).symm.trans
        (Finset.mem_singleton.mp (Finsupp.support_single_subset hd)))
    · exact hpt_ne _ _ h21 ((Finset.mem_singleton.mp (Finsupp.support_single_subset hb)).symm.trans
        (Finset.mem_singleton.mp (Finsupp.support_single_subset hc)))
    · exact hpt_ne _ _ h20 ((Finset.mem_singleton.mp (Finsupp.support_single_subset hb)).symm.trans
        (Finset.mem_singleton.mp (Finsupp.support_single_subset hd)))
  have hDE : Disjoint D7.1.support E7.1.support := disjoint_mapDiv (algebraMap ℚ ℚ_[7]) hDE_Q
  have hP6_red : redPt7 (P6_pt ℚ_[7]) = diskPt7 .P6 := by
    have hQ : qfPoly (5 : ℤ_[7]) 3 2 = 0 := by unfold qfPoly; norm_num
    have hprim : PadicInt.toZMod (5 : ℤ_[7]) ≠ 0 ∨ PadicInt.toZMod (3 : ℤ_[7]) ≠ 0 ∨ PadicInt.toZMod (2 : ℤ_[7]) ≠ 0 :=
      Or.inl (by rw [map_ofNat]; decide)
    have h1 := specPt_mkPt_primitive (R := ℤ_[7]) (K := ℚ_[7]) PadicInt.toZMod hQ hprim
    have hp : P6_pt ℚ_[7] = mkPt (algebraMap ℤ_[7] ℚ_[7] 5) (algebraMap ℤ_[7] ℚ_[7] 3) (algebraMap ℤ_[7] ℚ_[7] 2)
        (Or.inl (by rw [map_ofNat]; norm_num)) (by simp only [qfPoly, map_ofNat]; norm_num) := by
      rw [P6_pt, mkPt_eq_iff]
      exact ⟨1, one_ne_zero, by simp only [one_mul]; exact (padicInt_coe_ofNat 5).symm,
        by simp only [one_mul]; exact (padicInt_coe_ofNat 3).symm,
        by simp only [one_mul]; exact (padicInt_coe_ofNat 2).symm⟩
    change specPt ℤ_[7] PadicInt.toZMod (P6_pt ℚ_[7]) = diskPt7 .P6
    rw [hp, h1, diskPt7, mkPt_eq_iff]
    exact ⟨1, by decide, by rw [map_ofNat]; decide, by rw [map_ofNat]; decide, by rw [map_ofNat]; decide⟩
  have hP2_red : redPt7 (P2_pt ℚ_[7]) = diskPt7 .P2 := by
    have hQ : qfPoly (1 : ℤ_[7]) 1 0 = 0 := by unfold qfPoly; norm_num
    have hprim : PadicInt.toZMod (1 : ℤ_[7]) ≠ 0 ∨ PadicInt.toZMod (1 : ℤ_[7]) ≠ 0 ∨ PadicInt.toZMod (0 : ℤ_[7]) ≠ 0 :=
      Or.inl (by simp)
    have h1 := specPt_mkPt_primitive (R := ℤ_[7]) (K := ℚ_[7]) PadicInt.toZMod hQ hprim
    have hp : P2_pt ℚ_[7] = mkPt (algebraMap ℤ_[7] ℚ_[7] 1) (algebraMap ℤ_[7] ℚ_[7] 1) (algebraMap ℤ_[7] ℚ_[7] 0)
        (Or.inl (by simp)) (by simp only [qfPoly, map_one, map_zero]; norm_num) := by
      rw [P2_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by simp, by simp, by simp⟩
    change specPt ℤ_[7] PadicInt.toZMod (P2_pt ℚ_[7]) = diskPt7 .P2
    rw [hp, h1, diskPt7, mkPt_eq_iff]
    exact ⟨1, by decide, by rw [map_one]; decide, by rw [map_one]; decide, by rw [map_zero]; decide⟩
  have hLE_D : Disjoint (tinyDiv tinyB0).support D7.1.support := by
    rw [Finset.disjoint_left]; intro v hvE hvD
    have hsub : ∀ (L : List (Disk11 × ℤ_[7] × ℤ_[7])), v ∈ (tinyDiv L).support →
        ∃ t ∈ L, v = ptPlace (diskParamPt t.1 t.2.1) ∨ v = ptPlace (diskParamPt t.1 t.2.2) := by
      intro L; induction L with
      | nil => simp [tinyDiv]
      | cons t rest ih =>
        intro hv; rw [tinyDiv_cons] at hv
        rcases Finset.mem_union.mp (Finsupp.support_add hv) with h1 | h2
        · rcases Finset.mem_union.mp (Finsupp.support_sub h1) with h1a | h1b
          · exact ⟨t, List.mem_cons_self, Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h1a))⟩
          · exact ⟨t, List.mem_cons_self, Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h1b))⟩
        · obtain ⟨s, hs, hvs⟩ := ih h2; exact ⟨s, List.mem_cons_of_mem _ hs, hvs⟩
    obtain ⟨t, ht, hvt⟩ := hsub tinyB0 hvE
    rw [hD7_val] at hvD
    have hv_62 : v = ptPlace (P6_pt ℚ_[7]) ∨ v = ptPlace (P2_pt ℚ_[7]) := by
      rcases Finset.mem_union.mp (Finsupp.support_sub hvD) with h6 | h2
      · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h6))
      · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h2))
    have hred_eq : ∀ (m : ℤ_[7]), ptPlace (diskParamPt t.1 m) ≠ ptPlace (P6_pt ℚ_[7]) ∧
        ptPlace (diskParamPt t.1 m) ≠ ptPlace (P2_pt ℚ_[7]) := fun m => by
      constructor <;> intro heq <;>
        (have hred := congrArg redPt7 (ptPlace_injective ℚ_[7] heq);
         rw [redPt7_diskParamPt] at hred;
         first | rw [hP6_red] at hred | rw [hP2_red] at hred;
         have hd := diskPt7_injective hred;
         rcases hLE_disks t ht with h | h | h <;> rw [h] at hd <;> exact absurd hd (by decide))
    rcases hvt with rfl | rfl <;> rcases hv_62 with h | h
    · exact (hred_eq t.2.1).1 h
    · exact (hred_eq t.2.1).2 h
    · exact (hred_eq t.2.2).1 h
    · exact (hred_eq t.2.2).2 h
  change PadicInt.toZModPow 5 (-h7LocQ7 D7 E7) = _
  rw [h7LocQ7_eq_h7Raw_of_in_quadB hDE hdisj_AB hE_in_B hLE_D hf_D hg_E]
  unfold h7Raw
  rw [map_neg, map_mul, map_pow, toZModPow5_inv659Z7, map_add, map_add, map_mul, map_ofNat]
  -- Term 1: `pairTinyList L_D tinyB0`
  have hT1 : PadicInt.toZModPow 5 (pairTinyList L_D tinyB0 hdisj_AB) =
      (3 : ZMod (7 ^ 5)) * pairTinyMod5 0 0 - pairTinyMod5 1 0 - 3 * pairTinyMod5 2 0 := by
    have hD01 : ∀ t₁ ∈ tinyScale 3 tinyA0 ++ tinyScale (-1) tinyA1, ∀ t₂ ∈ tinyB0, t₂.1 ≠ t₁.1 :=
      fun t₁ h1 t₂ h2 => hdisj_AB t₁ (List.mem_append_left _ h1) t₂ h2
    have hD0 : ∀ t₁ ∈ tinyScale 3 tinyA0, ∀ t₂ ∈ tinyB0, t₂.1 ≠ t₁.1 :=
      fun t₁ h1 t₂ h2 => hD01 t₁ (List.mem_append_left _ h1) t₂ h2
    have hD1 : ∀ t₁ ∈ tinyScale (-1) tinyA1, ∀ t₂ ∈ tinyB0, t₂.1 ≠ t₁.1 :=
      fun t₁ h1 t₂ h2 => hD01 t₁ (List.mem_append_right _ h1) t₂ h2
    have hD2 : ∀ t₁ ∈ tinyScale (-3) tinyA2, ∀ t₂ ∈ tinyB0, t₂.1 ≠ t₁.1 :=
      fun t₁ h1 t₂ h2 => hdisj_AB t₁ (List.mem_append_right _ h1) t₂ h2
    have hA0B : ∀ t₁ ∈ tinyA0, ∀ t₂ ∈ tinyB0, t₂.1 ≠ t₁.1 := by
      intro t₁ h1 t₂ h2; simp only [tinyA0, tinyB0, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> decide
    have hA1B : ∀ t₁ ∈ tinyA1, ∀ t₂ ∈ tinyB0, t₂.1 ≠ t₁.1 := by
      intro t₁ h1 t₂ h2; simp only [tinyA1, tinyB0, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> decide
    have hA2B : ∀ t₁ ∈ tinyA2, ∀ t₂ ∈ tinyB0, t₂.1 ≠ t₁.1 := by
      intro t₁ h1 t₂ h2; simp only [tinyA2, tinyB0, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> decide
    rw [show pairTinyList L_D tinyB0 hdisj_AB =
          pairTinyList (tinyScale 3 tinyA0 ++ tinyScale (-1) tinyA1) tinyB0 hD01 +
          pairTinyList (tinyScale (-3) tinyA2) tinyB0 hD2 from pairTinyList_append_left _ _ _ hdisj_AB,
        pairTinyList_append_left _ _ _ hD01,
        pairTinyList_tinyScale_left 3 tinyA0 tinyB0 hA0B hD0,
        pairTinyList_tinyScale_left (-1) tinyA1 tinyB0 hA1B hD1,
        pairTinyList_tinyScale_left (-3) tinyA2 tinyB0 hA2B hD2]
    simp only [map_add, map_mul, map_neg, map_one, map_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
    rw [pairTinyA_B0_mod5 0, pairTinyA_B0_mod5 1, pairTinyA_B0_mod5 2]; ring
  -- Term 2: `log7 (evalDiv f_D (tinyDiv tinyB0))`
  have hT2 : PadicInt.toZModPow 5 (log7 (evalDiv f_D (tinyDiv tinyB0))) =
      (-659 : ZMod (7 ^ 5)) * logL10OnB5 0 +
      (3 * logChainAOnB5 0 0 - logChainAOnB5 1 0 - 3 * logChainAOnB5 2 0) +
      (659 * logXmYmZOnB0 - 659 * logGrelOnB5 0) := by
    have hsp : tinyDiv tinyB0 = tinyDiv [(.V0, 0, chainResultD1.mB0)] +
        (tinyDiv [(.V1, 0, chainResultD1.mB1)] + tinyDiv [(.V2, 0, chainResultD1.mB2)]) := by
      simp [tinyB0, tinyDiv]
    have hcomb3 : ∀ (u : (QfFuncField ℚ_[7])ˣ) (v0 v1 v2 : ZMod (7 ^ 5)),
        ((∀ v ∈ (tinyDiv [(.V0, 0, chainResultD1.mB0)]).support, ordAt v u = 0) ∧
          PadicInt.toZModPow 5 (log7 (evalDiv u (tinyDiv [(.V0, 0, chainResultD1.mB0)]))) = v0) →
        ((∀ v ∈ (tinyDiv [(.V1, 0, chainResultD1.mB1)]).support, ordAt v u = 0) ∧
          PadicInt.toZModPow 5 (log7 (evalDiv u (tinyDiv [(.V1, 0, chainResultD1.mB1)]))) = v1) →
        ((∀ v ∈ (tinyDiv [(.V2, 0, chainResultD1.mB2)]).support, ordAt v u = 0) ∧
          PadicInt.toZModPow 5 (log7 (evalDiv u (tinyDiv [(.V2, 0, chainResultD1.mB2)]))) = v2) →
        (∀ v ∈ (tinyDiv tinyB0).support, ordAt v u = 0) ∧
          PadicInt.toZModPow 5 (log7 (evalDiv u (tinyDiv tinyB0))) = v0 + v1 + v2 := by
      intro u v0 v1 v2 h0 h1 h2
      have hord12 : ∀ v ∈ (tinyDiv [(.V1, 0, chainResultD1.mB1)] + tinyDiv [(.V2, 0, chainResultD1.mB2)]).support,
          ordAt v u = 0 := fun v hv => by
        rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv1 | hv2
        · exact h1.1 v hv1
        · exact h2.1 v hv2
      refine ⟨fun v hv => by
        rw [hsp] at hv
        rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv0 | hv12
        · exact h0.1 v hv0
        · exact hord12 v hv12, ?_⟩
      rw [hsp, log7_evalDiv_add h0.1 hord12, log7_evalDiv_add h1.1 h2.1, map_add, map_add, h0.2, h1.2, h2.2]; ring
    have hL10_eq : uL10Q7 =
        toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (L1_V1 ℤ_[7])) (by rw [L1_Q7_eq]; exact L1_V1_Q7_ne_zero) /
        toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (L0_V1 ℤ_[7])) (by rw [L0_Q7_eq]; exact L0_V1_Q7_ne_zero) := by
      unfold uL10Q7
      exact congrArg₂ (· / ·) (toFuncFieldUnit_congr L1_Q7_eq.symm _ _) (toFuncFieldUnit_congr L0_Q7_eq.symm _ _)
    have hL10 := hcomb3 uL10Q7 _ _ _
      (by rw [hL10_eq]; exact toZModPow5_log7_evalDiv_ratio_tiny1 L1_mod5 L0_mod5 _ _ .V0 chainResultD1.hmB0 (hu_L1_cg 0) (hu_L0_cg 0))
      (by rw [hL10_eq]; exact toZModPow5_log7_evalDiv_ratio_tiny1 L1_mod5 L0_mod5 _ _ .V1 chainResultD1.hmB1 (hu_L1_cg 1) (hu_L0_cg 1))
      (by rw [hL10_eq]; exact toZModPow5_log7_evalDiv_ratio_tiny1 L1_mod5 L0_mod5 _ _ .V2 chainResultD1.hmB2 (hu_L1_cg 2) (hu_L0_cg 2))
    have hA0 := hcomb3 chainResultD1.uChainA _ _ _
      (toZModPow5_log7_evalDiv_uChainA_tiny1 chainResultD1 .V0 chainResultD1.hmB0 (fun k => hu_fS_0_cg k 0) (hu_u0_cg 0) (hu_fWA_cg 0 0) (hu_uqA_cg 0))
      (toZModPow5_log7_evalDiv_uChainA_tiny1 chainResultD1 .V1 chainResultD1.hmB1 (fun k => hu_fS_0_cg k 1) (hu_u0_cg 1) (hu_fWA_cg 0 1) (hu_uqA_cg 1))
      (toZModPow5_log7_evalDiv_uChainA_tiny1 chainResultD1 .V2 chainResultD1.hmB2 (fun k => hu_fS_0_cg k 2) (hu_u0_cg 2) (hu_fWA_cg 0 2) (hu_uqA_cg 2))
    have hA1 := hcomb3 chainResultD2.uChainA _ _ _
      (toZModPow5_log7_evalDiv_uChainA_tiny1 chainResultD2 .V0 chainResultD1.hmB0 (fun k => hu_fS_1_cg k 0) (hu_u0_cg 0) (hu_fWA_cg 1 0) (hu_uqA_cg 0))
      (toZModPow5_log7_evalDiv_uChainA_tiny1 chainResultD2 .V1 chainResultD1.hmB1 (fun k => hu_fS_1_cg k 1) (hu_u0_cg 1) (hu_fWA_cg 1 1) (hu_uqA_cg 1))
      (toZModPow5_log7_evalDiv_uChainA_tiny1 chainResultD2 .V2 chainResultD1.hmB2 (fun k => hu_fS_1_cg k 2) (hu_u0_cg 2) (hu_fWA_cg 1 2) (hu_uqA_cg 2))
    have hA2 := hcomb3 chainResultD4.uChainA _ _ _
      (toZModPow5_log7_evalDiv_uChainA_tiny1 chainResultD4 .V0 chainResultD1.hmB0 (fun k => hu_fS_2_cg k 0) (hu_u0_cg 0) (hu_fWA_cg 2 0) (hu_uqA_cg 0))
      (toZModPow5_log7_evalDiv_uChainA_tiny1 chainResultD4 .V1 chainResultD1.hmB1 (fun k => hu_fS_2_cg k 1) (hu_u0_cg 1) (hu_fWA_cg 2 1) (hu_uqA_cg 1))
      (toZModPow5_log7_evalDiv_uChainA_tiny1 chainResultD4 .V2 chainResultD1.hmB2 (fun k => hu_fS_2_cg k 2) (hu_u0_cg 2) (hu_fWA_cg 2 2) (hu_uqA_cg 2))
    have hX := hcomb3 uXmYmZQ7 _ _ _
      (toZModPow5_log7_evalDiv_ratio_tiny1 xmYmZ_mod5 zLine_mod5 xmYmZ_Q7_ne zLine_Q7_ne .V0 chainResultD1.hmB0 (hu_X_cg 0) (hu_Z_cg 0))
      (toZModPow5_log7_evalDiv_ratio_tiny1 xmYmZ_mod5 zLine_mod5 xmYmZ_Q7_ne zLine_Q7_ne .V1 chainResultD1.hmB1 (hu_X_cg 1) (hu_Z_cg 1))
      (toZModPow5_log7_evalDiv_ratio_tiny1 xmYmZ_mod5 zLine_mod5 xmYmZ_Q7_ne zLine_Q7_ne .V2 chainResultD1.hmB2 (hu_X_cg 2) (hu_Z_cg 2))
    have hG := hcomb3 gRelUnitQ7 _ _ _
      (toZModPow5_log7_evalDiv_ratio_tiny1 gRelNum_mod5 gRelDen_mod5 gRelNum_Q7_ne gRelDen_Q7_ne .V0 chainResultD1.hmB0 (hu_gN_cg 0) (hu_gD_cg 0))
      (toZModPow5_log7_evalDiv_ratio_tiny1 gRelNum_mod5 gRelDen_mod5 gRelNum_Q7_ne gRelDen_Q7_ne .V1 chainResultD1.hmB1 (hu_gN_cg 1) (hu_gD_cg 1))
      (toZModPow5_log7_evalDiv_ratio_tiny1 gRelNum_mod5 gRelDen_mod5 gRelNum_Q7_ne gRelDen_Q7_ne .V2 chainResultD1.hmB2 (hu_gN_cg 2) (hu_gD_cg 2))
    have ho_L10 : ∀ v ∈ (tinyDiv tinyB0).support, ordAt v (uL10Q7 ^ (-659 : ℤ)) = 0 :=
      fun v hv => by rw [ordAt_zpow, hL10.1 v hv, mul_zero]
    have ho_A0 : ∀ v ∈ (tinyDiv tinyB0).support, ordAt v (chainResultD1.uChainA ^ (3 : ℤ)) = 0 :=
      fun v hv => by rw [ordAt_zpow, hA0.1 v hv, mul_zero]
    have ho_A1 : ∀ v ∈ (tinyDiv tinyB0).support, ordAt v (chainResultD2.uChainA ^ (-1 : ℤ)) = 0 :=
      fun v hv => by rw [ordAt_zpow, hA1.1 v hv, mul_zero]
    have ho_A2 : ∀ v ∈ (tinyDiv tinyB0).support, ordAt v (chainResultD4.uChainA ^ (-3 : ℤ)) = 0 :=
      fun v hv => by rw [ordAt_zpow, hA2.1 v hv, mul_zero]
    have ho_A01 : ∀ v ∈ (tinyDiv tinyB0).support, ordAt v (chainResultD1.uChainA ^ (3 : ℤ) * chainResultD2.uChainA ^ (-1 : ℤ)) = 0 :=
      fun v hv => by rw [ordAt_mul, ho_A0 v hv, ho_A1 v hv, add_zero]
    have ho_A : ∀ v ∈ (tinyDiv tinyB0).support,
        ordAt v (chainResultD1.uChainA ^ (3 : ℤ) * chainResultD2.uChainA ^ (-1 : ℤ) * chainResultD4.uChainA ^ (-3 : ℤ)) = 0 :=
      fun v hv => by rw [ordAt_mul, ho_A01 v hv, ho_A2 v hv, add_zero]
    have ho_LA : ∀ v ∈ (tinyDiv tinyB0).support,
        ordAt v (uL10Q7 ^ (-659 : ℤ) * (chainResultD1.uChainA ^ (3 : ℤ) * chainResultD2.uChainA ^ (-1 : ℤ) * chainResultD4.uChainA ^ (-3 : ℤ))) = 0 :=
      fun v hv => by rw [ordAt_mul, ho_L10 v hv, ho_A v hv, add_zero]
    have ho_X : ∀ v ∈ (tinyDiv tinyB0).support, ordAt v (uXmYmZQ7 ^ (659 : ℤ)) = 0 :=
      fun v hv => by rw [ordAt_zpow, hX.1 v hv, mul_zero]
    have ho_G : ∀ v ∈ (tinyDiv tinyB0).support, ordAt v (gRelUnitQ7 ^ (-659 : ℤ)) = 0 :=
      fun v hv => by rw [ordAt_zpow, hG.1 v hv, mul_zero]
    have ho_XG : ∀ v ∈ (tinyDiv tinyB0).support, ordAt v (uXmYmZQ7 ^ (659 : ℤ) * gRelUnitQ7 ^ (-659 : ℤ)) = 0 :=
      fun v hv => by rw [ordAt_mul, ho_X v hv, ho_G v hv, add_zero]
    change PadicInt.toZModPow 5 (log7 (evalDiv
      (uL10Q7 ^ (-659 : ℤ) * (chainResultD1.uChainA ^ (3 : ℤ) * chainResultD2.uChainA ^ (-1 : ℤ) * chainResultD4.uChainA ^ (-3 : ℤ)) *
        (uXmYmZQ7 ^ (659 : ℤ) * gRelUnitQ7 ^ (-659 : ℤ))) (tinyDiv tinyB0))) = _
    rw [log7_evalDiv_mul ho_LA ho_XG, log7_evalDiv_mul ho_L10 ho_A, log7_evalDiv_mul ho_A01 ho_A2,
      log7_evalDiv_mul ho_A0 ho_A1, log7_evalDiv_mul ho_X ho_G,
      log7_evalDiv_zpow hL10.1, log7_evalDiv_zpow hA0.1, log7_evalDiv_zpow hA1.1,
      log7_evalDiv_zpow hA2.1, log7_evalDiv_zpow hX.1, log7_evalDiv_zpow hG.1]
    have hA0_2 : PadicInt.toZModPow 5 (log7 (evalDiv chainResultD1.uChainA (tinyDiv tinyB0))) =
        chainALogDisk5 (chainFSteps5 0) (chainFWA5 0) .V0 (chainCB 0 0) +
        chainALogDisk5 (chainFSteps5 0) (chainFWA5 0) .V1 (chainCB 0 1) +
        chainALogDisk5 (chainFSteps5 0) (chainFWA5 0) .V2 (chainCB 0 2) := hA0.2
    have hA1_2 : PadicInt.toZModPow 5 (log7 (evalDiv chainResultD2.uChainA (tinyDiv tinyB0))) =
        chainALogDisk5 (chainFSteps5 1) (chainFWA5 1) .V0 (chainCB 0 0) +
        chainALogDisk5 (chainFSteps5 1) (chainFWA5 1) .V1 (chainCB 0 1) +
        chainALogDisk5 (chainFSteps5 1) (chainFWA5 1) .V2 (chainCB 0 2) := hA1.2
    have hA2_2 : PadicInt.toZModPow 5 (log7 (evalDiv chainResultD4.uChainA (tinyDiv tinyB0))) =
        chainALogDisk5 (chainFSteps5 2) (chainFWA5 2) .V0 (chainCB 0 0) +
        chainALogDisk5 (chainFSteps5 2) (chainFWA5 2) .V1 (chainCB 0 1) +
        chainALogDisk5 (chainFSteps5 2) (chainFWA5 2) .V2 (chainCB 0 2) := hA2.2
    simp only [map_add, map_mul, map_intCast, hL10.2, hA0_2, hA1_2, hA2_2, hX.2, hG.2]
    have heqL10 : logL10OnB5 0 = log7RatioDiskDiff5 1 L1_list5 L0_list5 .V0 (chainCB 0 0) +
        log7RatioDiskDiff5 1 L1_list5 L0_list5 .V1 (chainCB 0 1) +
        log7RatioDiskDiff5 1 L1_list5 L0_list5 .V2 (chainCB 0 2) := by
      unfold logL10OnB5; rw [Fin.sum_univ_three]; rfl
    have heqA0 : logChainAOnB5 0 0 = chainALogDisk5 (chainFSteps5 0) (chainFWA5 0) .V0 (chainCB 0 0) +
        chainALogDisk5 (chainFSteps5 0) (chainFWA5 0) .V1 (chainCB 0 1) +
        chainALogDisk5 (chainFSteps5 0) (chainFWA5 0) .V2 (chainCB 0 2) := by
      unfold logChainAOnB5; rw [Fin.sum_univ_three]; rfl
    have heqA1 : logChainAOnB5 1 0 = chainALogDisk5 (chainFSteps5 1) (chainFWA5 1) .V0 (chainCB 0 0) +
        chainALogDisk5 (chainFSteps5 1) (chainFWA5 1) .V1 (chainCB 0 1) +
        chainALogDisk5 (chainFSteps5 1) (chainFWA5 1) .V2 (chainCB 0 2) := by
      unfold logChainAOnB5; rw [Fin.sum_univ_three]; rfl
    have heqA2 : logChainAOnB5 2 0 = chainALogDisk5 (chainFSteps5 2) (chainFWA5 2) .V0 (chainCB 0 0) +
        chainALogDisk5 (chainFSteps5 2) (chainFWA5 2) .V1 (chainCB 0 1) +
        chainALogDisk5 (chainFSteps5 2) (chainFWA5 2) .V2 (chainCB 0 2) := by
      unfold logChainAOnB5; rw [Fin.sum_univ_three]; rfl
    have heqG : logGrelOnB5 0 = log7RatioDiskDiff5 2 gRelNum_list5 gRelDen_list5 .V0 (chainCB 0 0) +
        log7RatioDiskDiff5 2 gRelNum_list5 gRelDen_list5 .V1 (chainCB 0 1) +
        log7RatioDiskDiff5 2 gRelNum_list5 gRelDen_list5 .V2 (chainCB 0 2) := by
      unfold logGrelOnB5; rw [Fin.sum_univ_three]; rfl
    rw [heqL10, heqA0, heqA1, heqA2, logXmYmZ_0_cg, heqG]
    simp only [chainCB, Int.cast_neg, Int.cast_one, Int.cast_ofNat]; ring
  -- Term 3: `log7 (evalDiv g_E D7.1)`
  have hT3 : PadicInt.toZModPow 5 (log7 (evalDiv g_E D7.1)) =
      (659 : ZMod (7 ^ 5)) * (log7RatioPt5 1 L1_list5 L0_list5 5 3 2 - log7RatioPt5 1 L1_list5 L0_list5 1 1 0) +
      (chainBLogPt5 (chainFSteps5 0) (chainFWB5 0) 5 3 2 - chainBLogPt5 (chainFSteps5 0) (chainFWB5 0) 1 1 0) := by
    have h5q : (((5 : ℤ) : ℤ_[7]) : ℚ_[7]) = 5 := by rw [PadicInt.coe_intCast]; norm_num
    have h3q : (((3 : ℤ) : ℤ_[7]) : ℚ_[7]) = 3 := by rw [PadicInt.coe_intCast]; norm_num
    have h2q : (((2 : ℤ) : ℤ_[7]) : ℚ_[7]) = 2 := by rw [PadicInt.coe_intCast]; norm_num
    have hP6_mk : P6_pt ℚ_[7] = mkPt (((5 : ℤ) : ℤ_[7]) : ℚ_[7]) (((3 : ℤ) : ℤ_[7]) : ℚ_[7]) (((2 : ℤ) : ℤ_[7]) : ℚ_[7])
        (Or.inl (by rw [h5q]; norm_num))
        (by rw [h5q, h3q, h2q]; unfold qfPoly; norm_num) := by
      rw [P6_pt, mkPt_eq_iff]
      exact ⟨1, one_ne_zero, by rw [one_mul, h5q], by rw [one_mul, h3q], by rw [one_mul, h2q]⟩
    have hP2_mk : P2_pt ℚ_[7] = mkPt (((1 : ℤ) : ℤ_[7]) : ℚ_[7]) (((1 : ℤ) : ℤ_[7]) : ℚ_[7]) (((0 : ℤ) : ℤ_[7]) : ℚ_[7])
        (by norm_num) (by unfold qfPoly; norm_num) := by
      rw [P2_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩
    have hL10_eq : uL10Q7 =
        toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (L1_V1 ℤ_[7])) (by rw [L1_Q7_eq]; exact L1_V1_Q7_ne_zero) /
        toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (L0_V1 ℤ_[7])) (by rw [L0_Q7_eq]; exact L0_V1_Q7_ne_zero) := by
      unfold uL10Q7
      exact congrArg₂ (· / ·) (toFuncFieldUnit_congr L1_Q7_eq.symm _ _) (toFuncFieldUnit_congr L0_Q7_eq.symm _ _)
    have hL10_P6 : ordAt (ptPlace (P6_pt ℚ_[7])) uL10Q7 = 0 ∧
        PadicInt.toZModPow 5 (log7 (evalDiv uL10Q7 (Finsupp.single (ptPlace (P6_pt ℚ_[7])) 1))) =
          log7RatioPt5 1 L1_list5 L0_list5 5 3 2 := by
      rw [hP6_mk, hL10_eq]
      exact toZModPow5_log7_evalDiv_ratio_pt L1_mod5 L0_mod5 _ _ _ _ hu_misc_P6P2_cg.1 hu_misc_P6P2_cg.2.1
    have hL10_P2 : ordAt (ptPlace (P2_pt ℚ_[7])) uL10Q7 = 0 ∧
        PadicInt.toZModPow 5 (log7 (evalDiv uL10Q7 (Finsupp.single (ptPlace (P2_pt ℚ_[7])) 1))) =
          log7RatioPt5 1 L1_list5 L0_list5 1 1 0 := by
      rw [hP2_mk, hL10_eq]
      exact toZModPow5_log7_evalDiv_ratio_pt L1_mod5 L0_mod5 _ _ _ _ hu_misc_P6P2_cg.2.2.1 hu_misc_P6P2_cg.2.2.2.1
    have hCB_P6 : ordAt (ptPlace (P6_pt ℚ_[7])) chainResultD1.uChainB = 0 ∧
        PadicInt.toZModPow 5 (log7 (evalDiv chainResultD1.uChainB (Finsupp.single (ptPlace (P6_pt ℚ_[7])) 1))) =
          chainBLogPt5 (chainFSteps5 0) (chainFWB5 0) 5 3 2 := by
      rw [hP6_mk]
      exact toZModPow5_log7_evalDiv_uChainB_pt chainResultD1 _ _
        hu_fS0_P6_cg hu_misc_P6P2_cg.2.2.2.2.1 hu_misc_P6P2_cg.2.2.2.2.2.1 hu_misc_P6P2_cg.2.2.2.2.2.2.1
    have hCB_P2 : ordAt (ptPlace (P2_pt ℚ_[7])) chainResultD1.uChainB = 0 ∧
        PadicInt.toZModPow 5 (log7 (evalDiv chainResultD1.uChainB (Finsupp.single (ptPlace (P2_pt ℚ_[7])) 1))) =
          chainBLogPt5 (chainFSteps5 0) (chainFWB5 0) 1 1 0 := by
      rw [hP2_mk]
      exact toZModPow5_log7_evalDiv_uChainB_pt chainResultD1 _ _
        hu_fS0_P2_cg hu_misc_P6P2_cg.2.2.2.2.2.2.2.1 hu_misc_P6P2_cg.2.2.2.2.2.2.2.2.1 hu_misc_P6P2_cg.2.2.2.2.2.2.2.2.2
    have hord_D7 : ∀ (u : (QfFuncField ℚ_[7])ˣ),
        ordAt (ptPlace (P6_pt ℚ_[7])) u = 0 → ordAt (ptPlace (P2_pt ℚ_[7])) u = 0 →
        (∀ v ∈ D7.1.support, ordAt v u = 0) ∧
        log7 (evalDiv u D7.1) =
          log7 (evalDiv u (Finsupp.single (ptPlace (P6_pt ℚ_[7])) 1)) -
          log7 (evalDiv u (Finsupp.single (ptPlace (P2_pt ℚ_[7])) 1)) := by
      intro u h6 h2
      have h6s : ∀ v ∈ (Finsupp.single (ptPlace (P6_pt ℚ_[7])) (1 : ℤ)).support, ordAt v u = 0 :=
        fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact h6
      have h2s : ∀ v ∈ (Finsupp.single (ptPlace (P2_pt ℚ_[7])) (1 : ℤ)).support, ordAt v u = 0 :=
        fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact h2
      have h2ns : ∀ v ∈ (-Finsupp.single (ptPlace (P2_pt ℚ_[7])) (1 : ℤ)).support, ordAt v u = 0 :=
        fun v hv => h2s v (by rwa [Finsupp.support_neg] at hv)
      refine ⟨fun v hv => by
        rw [hD7_val] at hv
        rcases Finset.mem_union.mp (Finsupp.support_sub hv) with h | h
        · exact h6s v h
        · exact h2s v h, ?_⟩
      rw [hD7_val, sub_eq_add_neg, log7_evalDiv_add h6s h2ns,
        show -Finsupp.single (ptPlace (P2_pt ℚ_[7])) (1 : ℤ) = (-1 : ℤ) • Finsupp.single (ptPlace (P2_pt ℚ_[7])) 1 by simp,
        log7_evalDiv_zsmul (-1) h2s]
      simp; ring
    obtain ⟨ho_L10, hv_L10⟩ := hord_D7 uL10Q7 hL10_P6.1 hL10_P2.1
    obtain ⟨ho_CB, hv_CB⟩ := hord_D7 chainResultD1.uChainB hCB_P6.1 hCB_P2.1
    have ho_L10p : ∀ v ∈ D7.1.support, ordAt v (uL10Q7 ^ (659 : ℕ)) = 0 :=
      fun v hv => by rw [ordAt_pow, ho_L10 v hv, mul_zero]
    change PadicInt.toZModPow 5 (log7 (evalDiv (uL10Q7 ^ (659 : ℕ) * chainResultD1.uChainB) D7.1)) = _
    rw [log7_evalDiv_mul ho_L10p ho_CB,
      show uL10Q7 ^ (659 : ℕ) = uL10Q7 ^ (659 : ℤ) from (zpow_natCast _ _).symm,
      log7_evalDiv_zpow ho_L10, hv_L10, hv_CB]
    simp only [map_add, map_mul, map_sub, map_ofNat, Int.cast_ofNat, hL10_P6.2, hL10_P2.2, hCB_P6.2, hCB_P2.2]
  rw [hT1, hT2, hT3, pairTiny_00_cg, pairTiny_10_cg, pairTiny_20_cg,
    logChainA_00_cg, logChainA_10_cg, logChainA_20_cg, logL10_0_cg, logGrel_0_cg,
    logXmYmZ_0_val, chainBLog_0_P2_cg, chainBLog_0_P6_cg, logL10_P2_cg, logL10_P6_cg]
  decide

/-! ## Section 4: Exact Certification of `trueGmat` mod `7^5` -/

/-- The Mordell–Weil basis `(D₁, D₂, D₄)` of `J(Q_f)(ℚ)` indexed by `Fin 3`. -/
noncomputable def mwBasis (i : Fin 3) : Pic0 ℚ :=
  match i with
  | 0 => D1_pic0 ℚ
  | 1 => D2_pic0 ℚ
  | 2 => D4_pic0 ℚ

/-- Exact `3 × 3` global Coleman–Gross height Gram matrix on `(D₁, D₂, D₄)` over `ℤ_[7]`. -/
noncomputable def trueGmat : Matrix (Fin 3) (Fin 3) ℤ_[7] :=
  Matrix.of fun i j => hGlob (mwBasis i) (mwBasis j)

theorem trueGmat_symm : trueGmat.transpose = trueGmat :=
  Matrix.ext fun i j => hGlob_symm (mwBasis j) (mwBasis i)

theorem mkPic0_divDiffPt (P Q : QfPoint ℚ) :
    mkPic0 (divDiffPt P Q).1 (divDiffPt P Q).2 = jEmb P - jEmb Q := by
  have h1 : (divDiffPt P Q).1 =
      (Finsupp.single (ptPlace P) 1 - Finsupp.single (Place.inf .P0) 1) -
      (Finsupp.single (ptPlace Q) 1 - Finsupp.single (Place.inf .P0) 1) := by
    change Finsupp.single (ptPlace P) 1 - Finsupp.single (ptPlace Q) 1 = _
    abel
  unfold jEmb
  rw [← mkPic0_sub]
  refine (mkPic0_eq_iff (degDiv_zero_cg (divDiffPt P Q)) _).mpr ⟨1, ?_⟩
  rw [h1, sub_self]; ext v; simp [divFuncRaw_apply, ordAt_one]

theorem smoothAt13_divDiffPt (P Q : QfPoint ℚ) : SmoothAt13 (divDiffPt P Q).1 := by
  intro hmem
  rcases Finset.mem_union.mp (redPts13_sub_subset _ _ hmem) with h1 | h2
  · exact smoothAt13_ratPt P h1
  · exact smoothAt13_ratPt Q h2

private lemma hGlob_ratPt_pair_eq_neg_h7Loc
    {P1 P2 P3 P4 : QfPoint ℚ}
    (x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : ℤ)
    (h1 : ∃ hne hQ, P1 = mkPt (x1 : ℚ) (y1 : ℚ) (z1 : ℚ) hne hQ)
    (h2 : ∃ hne hQ, P2 = mkPt (x2 : ℚ) (y2 : ℚ) (z2 : ℚ) hne hQ)
    (h3 : ∃ hne hQ, P3 = mkPt (x3 : ℚ) (y3 : ℚ) (z3 : ℚ) hne hQ)
    (h4 : ∃ hne hQ, P4 = mkPt (x4 : ℚ) (y4 : ℚ) (z4 : ℚ) hne hQ)
    (g13 : Int.gcd (x1 * y3 - y1 * x3) (Int.gcd (x1 * z3 - z1 * x3) (y1 * z3 - z1 * y3)) = 1)
    (g14 : Int.gcd (x1 * y4 - y1 * x4) (Int.gcd (x1 * z4 - z1 * x4) (y1 * z4 - z1 * y4)) = 1)
    (g23 : Int.gcd (x2 * y3 - y2 * x3) (Int.gcd (x2 * z3 - z2 * x3) (y2 * z3 - z2 * y3)) = 1)
    (g24 : Int.gcd (x2 * y4 - y2 * x4) (Int.gcd (x2 * z4 - z2 * x4) (y2 * z4 - z2 * y4)) = 1) :
    hGlob (jEmb P1 - jEmb P2) (jEmb P3 - jEmb P4) = -h7Loc (divDiffPt P1 P2) (divDiffPt P3 P4) := by
  have hne : ∀ (P Q : QfPoint ℚ) (ax ay az bx by_ bz : ℤ),
      (∃ hne hQ, P = mkPt (ax : ℚ) (ay : ℚ) (az : ℚ) hne hQ) →
      (∃ hne hQ, Q = mkPt (bx : ℚ) (by_ : ℚ) (bz : ℚ) hne hQ) →
      Int.gcd (ax * by_ - ay * bx) (Int.gcd (ax * bz - az * bx) (ay * bz - az * by_)) = 1 →
      P ≠ Q := fun P Q ax ay az bx by_ bz ⟨_, _, hP⟩ ⟨_, _, hQ⟩ hg hPQ => by
    rw [hP, hQ] at hPQ
    rcases mkPt_eq_iff.mp hPQ with ⟨c, _, hx, hy, hz⟩
    have hm1 : ax * by_ - ay * bx = 0 := Int.cast_injective (α := ℚ) (by push_cast; rw [hx, hy]; ring)
    have hm2 : ax * bz - az * bx = 0 := Int.cast_injective (α := ℚ) (by push_cast; rw [hx, hz]; ring)
    have hm3 : ay * bz - az * by_ = 0 := Int.cast_injective (α := ℚ) (by push_cast; rw [hy, hz]; ring)
    rw [hm1, hm2, hm3] at hg; norm_num at hg
  have hdisj : Disjoint (divDiffPt P1 P2).1.support (divDiffPt P3 P4).1.support := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with ha | hb <;>
      rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with hc | hd
    · exact hne _ _ _ _ _ _ _ _ h1 h3 g13 (ptPlace_injective ℚ
        ((Finset.mem_singleton.mp (Finsupp.support_single_subset ha)).symm.trans
         (Finset.mem_singleton.mp (Finsupp.support_single_subset hc))))
    · exact hne _ _ _ _ _ _ _ _ h1 h4 g14 (ptPlace_injective ℚ
        ((Finset.mem_singleton.mp (Finsupp.support_single_subset ha)).symm.trans
         (Finset.mem_singleton.mp (Finsupp.support_single_subset hd))))
    · exact hne _ _ _ _ _ _ _ _ h2 h3 g23 (ptPlace_injective ℚ
        ((Finset.mem_singleton.mp (Finsupp.support_single_subset hb)).symm.trans
         (Finset.mem_singleton.mp (Finsupp.support_single_subset hc))))
    · exact hne _ _ _ _ _ _ _ _ h2 h4 g24 (ptPlace_injective ℚ
        ((Finset.mem_singleton.mp (Finsupp.support_single_subset hb)).symm.trans
         (Finset.mem_singleton.mp (Finsupp.support_single_subset hd))))
  rw [← mkPic0_divDiffPt, ← mkPic0_divDiffPt,
    hGlob_eq_decomp (smoothAt13_divDiffPt P1 P2) hdisj,
    hAwaySum_four_rat_pts_zero_of_coprime x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 h1 h2 h3 h4 g13 g14 g23 g24, add_zero]

private lemma pt_coords_P0 : ∃ hne hQ, P0_pt ℚ = mkPt ((1 : ℤ) : ℚ) ((0 : ℤ) : ℚ) ((0 : ℤ) : ℚ) hne hQ :=
  ⟨by norm_num, by unfold qfPoly; norm_num, by rw [P0_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩⟩
private lemma pt_coords_P1 : ∃ hne hQ, P1_pt ℚ = mkPt ((0 : ℤ) : ℚ) ((1 : ℤ) : ℚ) ((0 : ℤ) : ℚ) hne hQ :=
  ⟨by norm_num, by unfold qfPoly; norm_num, by rw [P1_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩⟩
private lemma pt_coords_P2 : ∃ hne hQ, P2_pt ℚ = mkPt ((1 : ℤ) : ℚ) ((1 : ℤ) : ℚ) ((0 : ℤ) : ℚ) hne hQ :=
  ⟨by norm_num, by unfold qfPoly; norm_num, by rw [P2_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩⟩
private lemma pt_coords_P3 : ∃ hne hQ, P3_pt ℚ = mkPt ((1 : ℤ) : ℚ) ((0 : ℤ) : ℚ) ((1 : ℤ) : ℚ) hne hQ :=
  ⟨by norm_num, by unfold qfPoly; norm_num, by rw [P3_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩⟩
private lemma pt_coords_P4 : ∃ hne hQ, P4_pt ℚ = mkPt ((1 : ℤ) : ℚ) ((1 : ℤ) : ℚ) ((1 : ℤ) : ℚ) hne hQ :=
  ⟨by norm_num, by unfold qfPoly; norm_num, by rw [P4_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩⟩
private lemma pt_coords_P6 : ∃ hne hQ, P6_pt ℚ = mkPt ((5 : ℤ) : ℚ) ((3 : ℤ) : ℚ) ((2 : ℤ) : ℚ) hne hQ :=
  ⟨by norm_num, by unfold qfPoly; norm_num, by rw [P6_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩⟩

private lemma jEmb_P0_eq_zero : jEmb (P0_pt ℚ) = 0 := by
  unfold jEmb
  refine (mkPic0_eq_zero_iff _).mpr ⟨1, ?_⟩
  rw [ptPlace_P0 ℚ, sub_self]; ext v; simp [divFuncRaw_apply, ordAt_one]

/-- **Exact Mod-`7^5` Global Height Matrix Theorem**:
`trueGmat ≡ LocalPsiPoly.Gmat (mod 7^5)` for ALL `i, j : Fin 3`! -/
theorem toZModPow5_trueGmat :
    (PadicInt.toZModPow 5).mapMatrix trueGmat = Gmat := by
  let δ : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 5)) :=
    (PadicInt.toZModPow 5).mapMatrix trueGmat - Gmat
  have hδ_symm : ∀ i j : Fin 3, δ i j = δ j i := fun i j => by
    change PadicInt.toZModPow 5 (trueGmat i j) - Gmat i j =
      PadicInt.toZModPow 5 (trueGmat j i) - Gmat j i
    have ht1 : trueGmat i j = trueGmat j i := by
      have := congrFun (congrFun trueGmat_symm j) i; exact this
    have ht2 : Gmat i j = Gmat j i := by
      have := congrFun (congrFun Gmat_symm j) i; exact this
    rw [ht1, ht2]
  have hlin : ∀ (u v : Fin 3 → ℤ),
      PadicInt.toZModPow 5 (hGlob
        (u 0 • D1_pic0 ℚ + u 1 • D2_pic0 ℚ + u 2 • D4_pic0 ℚ)
        (v 0 • D1_pic0 ℚ + v 1 • D2_pic0 ℚ + v 2 • D4_pic0 ℚ)) -
      gmatPairMod5 (fun i => (u i : ZMod (7 ^ 5))) (fun i => (v i : ZMod (7 ^ 5))) =
      dotProduct (fun i => (u i : ZMod (7 ^ 5))) (δ.mulVec (fun i => (v i : ZMod (7 ^ 5)))) := by
    intro u v
    simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply,
      zsmul_eq_mul, gmatPairMod5, δ, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.map_apply, map_mul, map_intCast,
      trueGmat, Matrix.of_apply, mwBasis]
    ring
  have hall8 := h7Loc_all8_match_Gmat_mod5
  -- Extract the 6 linearly independent equations on `δ`:
  have hD3_eq : D3_pic0 ℚ = (-2 : ℤ) • D1_pic0 ℚ - D2_pic0 ℚ + (3 : ℤ) • D4_pic0 ℚ := D3_pic0_eq
  have hD6_eq : D6_pic0 ℚ = (3 : ℤ) • D1_pic0 ℚ - (3 : ℤ) • D4_pic0 ℚ := D6_pic0_eq
  -- Eq 1: `(D1, D4 - D2)` → `δ 0 2 - δ 0 1 = 0`
  have heq1 : δ 0 2 - δ 0 1 = 0 := by
    have hp := hGlob_ratPt_pair_eq_neg_h7Loc 0 1 0 1 0 0 1 1 1 1 1 0
      pt_coords_P1 pt_coords_P0 pt_coords_P4 pt_coords_P2 (by decide) (by decide) (by decide) (by decide)
    have h1 := congrArg (PadicInt.toZModPow 5) hp
    rw [hall8.1] at h1
    have h2 := hlin ![1, 0, 0] ![0, -1, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
    have hL : (1 : ℤ) • D1_pic0 ℚ + (0 : ℤ) • D2_pic0 ℚ + (0 : ℤ) • D4_pic0 ℚ = jEmb (P1_pt ℚ) - jEmb (P0_pt ℚ) := by
      rw [jEmb_P0_eq_zero, sub_zero]; simp [D1_pic0]
    have hR : (0 : ℤ) • D1_pic0 ℚ + (-1 : ℤ) • D2_pic0 ℚ + (1 : ℤ) • D4_pic0 ℚ = jEmb (P4_pt ℚ) - jEmb (P2_pt ℚ) := by
      simp [D2_pic0, D4_pic0]; abel
    rw [hL, hR, h1] at h2
    have hzero : gmatPairMod5 ![1, 0, 0] ![0, -1, 1] -
        gmatPairMod5 (fun i => ((![1, 0, 0] : Fin 3 → ℤ) i : ZMod (7 ^ 5)))
          (fun i => ((![0, -1, 1] : Fin 3 → ℤ) i : ZMod (7 ^ 5))) = 0 := by decide
    rw [hzero] at h2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Int.cast_zero, Int.cast_one, Int.cast_neg] at h2
    linear_combination -h2
  -- Eq 2: `(D2, D4 - D1)` → `δ 1 2 - δ 1 0 = 0`
  have heq2 : δ 1 2 - δ 1 0 = 0 := by
    have hp := hGlob_ratPt_pair_eq_neg_h7Loc 1 1 0 1 0 0 1 1 1 0 1 0
      pt_coords_P2 pt_coords_P0 pt_coords_P4 pt_coords_P1 (by decide) (by decide) (by decide) (by decide)
    have h1 := congrArg (PadicInt.toZModPow 5) hp
    rw [hall8.2.1] at h1
    have h2 := hlin ![0, 1, 0] ![-1, 0, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
    have hL : (0 : ℤ) • D1_pic0 ℚ + (1 : ℤ) • D2_pic0 ℚ + (0 : ℤ) • D4_pic0 ℚ = jEmb (P2_pt ℚ) - jEmb (P0_pt ℚ) := by
      rw [jEmb_P0_eq_zero, sub_zero]; simp [D2_pic0]
    have hR : (-1 : ℤ) • D1_pic0 ℚ + (0 : ℤ) • D2_pic0 ℚ + (1 : ℤ) • D4_pic0 ℚ = jEmb (P4_pt ℚ) - jEmb (P1_pt ℚ) := by
      simp [D1_pic0, D4_pic0]; abel
    rw [hL, hR, h1] at h2
    have hzero : gmatPairMod5 ![0, 1, 0] ![-1, 0, 1] -
        gmatPairMod5 (fun i => ((![0, 1, 0] : Fin 3 → ℤ) i : ZMod (7 ^ 5)))
          (fun i => ((![-1, 0, 1] : Fin 3 → ℤ) i : ZMod (7 ^ 5))) = 0 := by decide
    rw [hzero] at h2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Int.cast_zero, Int.cast_one, Int.cast_neg] at h2
    linear_combination -h2
  -- Eq 3: `(D1, D3 - D2)` → `-2 δ 0 0 - 2 δ 0 1 + 3 δ 0 2 = 0`
  have heq3 : -2 * δ 0 0 - 2 * δ 0 1 + 3 * δ 0 2 = 0 := by
    have hp := hGlob_ratPt_pair_eq_neg_h7Loc 0 1 0 1 0 0 1 0 1 1 1 0
      pt_coords_P1 pt_coords_P0 pt_coords_P3 pt_coords_P2 (by decide) (by decide) (by decide) (by decide)
    have h1 := congrArg (PadicInt.toZModPow 5) hp
    rw [hall8.2.2.2.1] at h1
    have h2 := hlin ![1, 0, 0] ![-2, -2, 3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
    have hL : (1 : ℤ) • D1_pic0 ℚ + (0 : ℤ) • D2_pic0 ℚ + (0 : ℤ) • D4_pic0 ℚ = jEmb (P1_pt ℚ) - jEmb (P0_pt ℚ) := by
      rw [jEmb_P0_eq_zero, sub_zero]; simp [D1_pic0]
    have hR : (-2 : ℤ) • D1_pic0 ℚ + (-2 : ℤ) • D2_pic0 ℚ + (3 : ℤ) • D4_pic0 ℚ = jEmb (P3_pt ℚ) - jEmb (P2_pt ℚ) := by
      change _ = D3_pic0 ℚ - D2_pic0 ℚ; rw [hD3_eq]; module
    rw [hL, hR, h1] at h2
    have hzero : gmatPairMod5 ![1, 0, 0] ![-2, -2, 3] -
        gmatPairMod5 (fun i => ((![1, 0, 0] : Fin 3 → ℤ) i : ZMod (7 ^ 5)))
          (fun i => ((![-2, -2, 3] : Fin 3 → ℤ) i : ZMod (7 ^ 5))) = 0 := by decide
    rw [hzero] at h2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat] at h2
    linear_combination -h2
  -- Eq 4: `(D2, D3 - D1)` → `-3 δ 1 0 - δ 1 1 + 3 δ 1 2 = 0`
  have heq4 : -3 * δ 1 0 - δ 1 1 + 3 * δ 1 2 = 0 := by
    have hp := hGlob_ratPt_pair_eq_neg_h7Loc 1 1 0 1 0 0 1 0 1 0 1 0
      pt_coords_P2 pt_coords_P0 pt_coords_P3 pt_coords_P1 (by decide) (by decide) (by decide) (by decide)
    have h1 := congrArg (PadicInt.toZModPow 5) hp
    rw [hall8.2.2.2.2.1] at h1
    have h2 := hlin ![0, 1, 0] ![-3, -1, 3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
    have hL : (0 : ℤ) • D1_pic0 ℚ + (1 : ℤ) • D2_pic0 ℚ + (0 : ℤ) • D4_pic0 ℚ = jEmb (P2_pt ℚ) - jEmb (P0_pt ℚ) := by
      rw [jEmb_P0_eq_zero, sub_zero]; simp [D2_pic0]
    have hR : (-3 : ℤ) • D1_pic0 ℚ + (-1 : ℤ) • D2_pic0 ℚ + (3 : ℤ) • D4_pic0 ℚ = jEmb (P3_pt ℚ) - jEmb (P1_pt ℚ) := by
      change _ = D3_pic0 ℚ - D1_pic0 ℚ; rw [hD3_eq]; module
    rw [hL, hR, h1] at h2
    have hzero : gmatPairMod5 ![0, 1, 0] ![-3, -1, 3] -
        gmatPairMod5 (fun i => ((![0, 1, 0] : Fin 3 → ℤ) i : ZMod (7 ^ 5)))
          (fun i => ((![-3, -1, 3] : Fin 3 → ℤ) i : ZMod (7 ^ 5))) = 0 := by decide
    rw [hzero] at h2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat] at h2
    linear_combination -h2
  -- Eq 5: `(D4, D3 - D1)` → `-3 δ 2 0 - δ 2 1 + 3 δ 2 2 = 0`
  have heq5 : -3 * δ 2 0 - δ 2 1 + 3 * δ 2 2 = 0 := by
    have hp := hGlob_ratPt_pair_eq_neg_h7Loc 1 1 1 1 0 0 1 0 1 0 1 0
      pt_coords_P4 pt_coords_P0 pt_coords_P3 pt_coords_P1 (by decide) (by decide) (by decide) (by decide)
    have h1 := congrArg (PadicInt.toZModPow 5) hp
    rw [hall8.2.2.2.2.2.1] at h1
    have h2 := hlin ![0, 0, 1] ![-3, -1, 3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
    have hL : (0 : ℤ) • D1_pic0 ℚ + (0 : ℤ) • D2_pic0 ℚ + (1 : ℤ) • D4_pic0 ℚ = jEmb (P4_pt ℚ) - jEmb (P0_pt ℚ) := by
      rw [jEmb_P0_eq_zero, sub_zero]; simp [D4_pic0]
    have hR : (-3 : ℤ) • D1_pic0 ℚ + (-1 : ℤ) • D2_pic0 ℚ + (3 : ℤ) • D4_pic0 ℚ = jEmb (P3_pt ℚ) - jEmb (P1_pt ℚ) := by
      change _ = D3_pic0 ℚ - D1_pic0 ℚ; rw [hD3_eq]; module
    rw [hL, hR, h1] at h2
    have hzero : gmatPairMod5 ![0, 0, 1] ![-3, -1, 3] -
        gmatPairMod5 (fun i => ((![0, 0, 1] : Fin 3 → ℤ) i : ZMod (7 ^ 5)))
          (fun i => ((![-3, -1, 3] : Fin 3 → ℤ) i : ZMod (7 ^ 5))) = 0 := by decide
    rw [hzero] at h2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat] at h2
    linear_combination -h2
  -- Eq 6: `(D6 - D2, D1)` → `3 δ 0 0 - δ 1 0 - 3 δ 2 0 = 0`
  have heq6 : 3 * δ 0 0 - δ 1 0 - 3 * δ 2 0 = 0 := by
    have hp := hGlob_ratPt_pair_eq_neg_h7Loc 5 3 2 1 1 0 0 1 0 1 0 0
      pt_coords_P6 pt_coords_P2 pt_coords_P1 pt_coords_P0 (by decide) (by decide) (by decide) (by decide)
    have h1 := congrArg (PadicInt.toZModPow 5) hp
    rw [h7Loc_P6P2_P1P0_mod5] at h1
    have h2 := hlin ![3, -1, -3] ![1, 0, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
    have hL : (3 : ℤ) • D1_pic0 ℚ + (-1 : ℤ) • D2_pic0 ℚ + (-3 : ℤ) • D4_pic0 ℚ = jEmb (P6_pt ℚ) - jEmb (P2_pt ℚ) := by
      change _ = D6_pic0 ℚ - D2_pic0 ℚ; rw [hD6_eq]; module
    have hR : (1 : ℤ) • D1_pic0 ℚ + (0 : ℤ) • D2_pic0 ℚ + (0 : ℤ) • D4_pic0 ℚ = jEmb (P1_pt ℚ) - jEmb (P0_pt ℚ) := by
      rw [jEmb_P0_eq_zero, sub_zero]; simp [D1_pic0]
    rw [hL, hR, h1] at h2
    have hzero : gmatPairMod5 ![3, -1, -3] ![1, 0, 0] -
        gmatPairMod5 (fun i => ((![3, -1, -3] : Fin 3 → ℤ) i : ZMod (7 ^ 5)))
          (fun i => ((![1, 0, 0] : Fin 3 → ℤ) i : ZMod (7 ^ 5))) = 0 := by decide
    rw [hzero] at h2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat] at h2
    linear_combination -h2
  -- Solve the `6 × 6` invertible linear system over `ZMod (7^5)`!
  have hs01 : δ 1 0 = δ 0 1 := hδ_symm 1 0
  have hs02 : δ 2 0 = δ 0 2 := hδ_symm 2 0
  have hs12 : δ 2 1 = δ 1 2 := hδ_symm 2 1
  have h5_01 : 5 * δ 0 1 = 0 := by
    linear_combination -(2 * heq6 + 3 * heq3 - 3 * heq1 + 2 * hs01 + 6 * hs02)
  have hinv5 : (5 : ZMod (7 ^ 5)) * 6723 = 1 := by decide
  have hinv2 : (2 : ZMod (7 ^ 5)) * 8404 = 1 := by decide
  have hinv3 : (3 : ZMod (7 ^ 5)) * 11205 = 1 := by decide
  have h01 : δ 0 1 = 0 := by linear_combination 6723 * h5_01 - δ 0 1 * hinv5
  have h02 : δ 0 2 = 0 := by linear_combination heq1 + h01
  have h10 : δ 1 0 = 0 := by rw [hs01, h01]
  have h20 : δ 2 0 = 0 := by rw [hs02, h02]
  have h12 : δ 1 2 = 0 := by linear_combination heq2 + h10
  have h21 : δ 2 1 = 0 := by rw [hs12, h12]
  have h00 : δ 0 0 = 0 := by
    have h2_00 : 2 * δ 0 0 = 0 := by linear_combination -heq3 - 2 * h01 + 3 * h02
    linear_combination 8404 * h2_00 - δ 0 0 * hinv2
  have h11 : δ 1 1 = 0 := by linear_combination -heq4 - 3 * h10 + 3 * h12
  have h22 : δ 2 2 = 0 := by
    have h3_22 : 3 * δ 2 2 = 0 := by linear_combination heq5 + 3 * h20 + h21
    linear_combination 11205 * h3_22 - δ 2 2 * hinv3
  ext i j
  have hij : δ i j = 0 := by
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h02
    · exact h10
    · exact h11
    · exact h12
    · exact h20
    · exact h21
    · exact h22
  exact sub_eq_zero.mp hij

/-! ## Section 5: Exact Global Height & Quadratic Chabauty Formula via `7`-Adic Saturation -/

private lemma toZModPow_seven_pow (k : ℕ) :
    (PadicInt.toZModPow k (7 : ℤ_[7])) ^ k = 0 := by
  rw [← map_pow, toZModPow_eq_zero_iff_dvd_seven_pow]

private lemma zmod_seven_pow_base (k : ℕ) : (7 : ZMod (7 ^ k)) ^ k = 0 := by
  rw [show (7 : ZMod (7 ^ k)) = ((7 : ℕ) : ZMod (7 ^ k)) from rfl, ← Nat.cast_pow, ZMod.natCast_self]

private lemma zmod_seven_pow_int (k : ℕ) : (((7 ^ k : ℤ) : ZMod (7 ^ k))) = 0 := by
  rw [Int.cast_pow, Int.cast_ofNat, zmod_seven_pow_base]

/-- **Exact Bilinear Global Height Formula in `ℤ_[7]`**:
for EVERY `x, y : Pic0 ℚ`, `hGlob x y = aCoords x ⬝ᵥ (trueGmat *ᵥ aCoords y)`! -/
theorem hGlob_eq_aCoords_trueGmat (x y : Pic0 ℚ) :
    hGlob x y = dotProduct (aCoords x) (trueGmat.mulVec (aCoords y)) := by
  rw [← PadicInt.ext_of_toZModPow]
  intro k
  obtain ⟨n1, n2, n4, rx, hx⟩ := Stage3.stage3_mordell_weil_saturation k x
  obtain ⟨m1, m2, m4, ry, hy⟩ := Stage3.stage3_mordell_weil_saturation k y
  have hax : ∀ i : Fin 3, PadicInt.toZModPow k (aCoords x i) =
      ((![n1, n2, n4] i : ℤ) : ZMod (7 ^ k)) := fun i => by
    rw [hx]
    simp only [map_add, map_zsmul, Pi.add_apply, aCoords_D1, aCoords_D2, aCoords_D4]
    fin_cases i <;> simp [toZModPow_seven_pow]
  have hay : ∀ i : Fin 3, PadicInt.toZModPow k (aCoords y i) =
      ((![m1, m2, m4] i : ℤ) : ZMod (7 ^ k)) := fun i => by
    rw [hy]
    simp only [map_add, map_zsmul, Pi.add_apply, aCoords_D1, aCoords_D2, aCoords_D4]
    fin_cases i <;> simp [toZModPow_seven_pow]
  have hlhs : PadicInt.toZModPow k (hGlob x y) =
      ∑ i : Fin 3, ∑ j : Fin 3, ((![n1, n2, n4] i : ℤ) : ZMod (7 ^ k)) *
        PadicInt.toZModPow k (trueGmat i j) * ((![m1, m2, m4] j : ℤ) : ZMod (7 ^ k)) := by
    rw [hx, hy]
    simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply,
      zsmul_eq_mul, map_mul, map_intCast, zmod_seven_pow_int, zero_mul, add_zero, Fin.sum_univ_three, trueGmat, Matrix.of_apply, mwBasis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hrhs : PadicInt.toZModPow k (dotProduct (aCoords x) (trueGmat.mulVec (aCoords y))) =
      ∑ i : Fin 3, ∑ j : Fin 3, ((![n1, n2, n4] i : ℤ) : ZMod (7 ^ k)) *
        PadicInt.toZModPow k (trueGmat i j) * ((![m1, m2, m4] j : ℤ) : ZMod (7 ^ k)) := by
    simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, Finset.mul_sum, hax, hay]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  exact hlhs.trans hrhs.symm

/-- Exact matrix action of `T2Endo` on 7-adic Mordell–Weil coordinates `aCoords`. -/
theorem aCoords_T2Endo (x : Pic0 ℚ) :
    aCoords (T2Endo x) = (T2matInt.map (Int.cast : ℤ → ℤ_[7])).mulVec (aCoords x) := by
  funext i
  rw [← PadicInt.ext_of_toZModPow]
  intro k
  obtain ⟨n1, n2, n4, rx, hx⟩ := Stage3.stage3_mordell_weil_saturation k x
  have hax : ∀ j : Fin 3, PadicInt.toZModPow k (aCoords x j) =
      ((![n1, n2, n4] j : ℤ) : ZMod (7 ^ k)) := fun j => by
    rw [hx]
    simp only [map_add, map_zsmul, Pi.add_apply, aCoords_D1, aCoords_D2, aCoords_D4]
    fin_cases j <;> simp [toZModPow_seven_pow]
  have hlhs : PadicInt.toZModPow k (aCoords (T2Endo x) i) =
      ((T2matInt.mulVec ![n1, n2, n4] i : ℤ) : ZMod (7 ^ k)) := by
    rw [hx]
    simp only [map_add, map_zsmul, T2Endo_D1, T2Endo_D2, T2Endo_D4, map_sub, map_neg,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, aCoords_D1, aCoords_D2, aCoords_D4]
    fin_cases i
    · simp [T2matInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, zmod_seven_pow_base]
    · simp [T2matInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, zmod_seven_pow_base]
    · simp [T2matInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, zmod_seven_pow_base]; ring
  have hrhs : PadicInt.toZModPow k ((T2matInt.map (Int.cast : ℤ → ℤ_[7])).mulVec (aCoords x) i) =
      ((T2matInt.mulVec ![n1, n2, n4] i : ℤ) : ZMod (7 ^ k)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three,
      map_add, map_mul, map_intCast, hax, Int.cast_add, Int.cast_mul]
  exact hlhs.trans hrhs.symm

/-- Trace-zero Hecke endomorphisms `α₁ = 3 T₂ + 2` and `α₂ = -T₂² - 3 T₂` on `Pic0 ℚ`. -/
noncomputable def alpha1Endo : Pic0 ℚ →+ Pic0 ℚ where
  toFun x := (3 : ℤ) • T2Endo x + (2 : ℤ) • x
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; abel

noncomputable def alpha2Endo : Pic0 ℚ →+ Pic0 ℚ where
  toFun x := -(T2Endo (T2Endo x)) - (3 : ℤ) • T2Endo x
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; abel

/-- Constant shift classes `C₁ = 2 D₁ - D₂ + 3 D₄` and `C₂ = -D₁ + 2 D₂ - 2 D₄` in `Pic0 ℚ`. -/
noncomputable def C1_pic0 : Pic0 ℚ :=
  (2 : ℤ) • D1_pic0 ℚ - D2_pic0 ℚ + (3 : ℤ) • D4_pic0 ℚ

noncomputable def C2_pic0 : Pic0 ℚ :=
  -D1_pic0 ℚ + (2 : ℤ) • D2_pic0 ℚ - (2 : ℤ) • D4_pic0 ℚ

theorem aCoords_alpha1Endo (x : Pic0 ℚ) :
    aCoords (alpha1Endo x) = (A1matInt.map (Int.cast : ℤ → ℤ_[7])).mulVec (aCoords x) := by
  funext i
  change aCoords ((3 : ℤ) • T2Endo x + (2 : ℤ) • x) i = _
  rw [map_add, map_zsmul, map_zsmul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, zsmul_eq_mul,
    zsmul_eq_mul, aCoords_T2Endo]
  simp only [A1matInt, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [T2matInt] <;> ring

theorem aCoords_alpha2Endo (x : Pic0 ℚ) :
    aCoords (alpha2Endo x) = (A2matInt.map (Int.cast : ℤ → ℤ_[7])).mulVec (aCoords x) := by
  funext i
  change aCoords (-(T2Endo (T2Endo x)) - (3 : ℤ) • T2Endo x) i = _
  rw [map_sub, map_neg, map_zsmul, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, zsmul_eq_mul,
    aCoords_T2Endo, aCoords_T2Endo, Matrix.mulVec_mulVec]
  simp only [A2matInt, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.sub_apply,
    Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [T2matInt] <;> ring

theorem aCoords_C1 : aCoords C1_pic0 = ![2, -1, 3] := by
  funext i
  unfold C1_pic0
  simp only [map_add, map_sub, map_zsmul, Pi.add_apply, Pi.sub_apply, zsmul_eq_mul,
    aCoords_D1, aCoords_D2, aCoords_D4]
  fin_cases i <;> norm_num

theorem aCoords_C2 : aCoords C2_pic0 = ![-1, 2, -2] := by
  funext i
  unfold C2_pic0
  simp only [map_add, map_sub, map_neg, map_zsmul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    zsmul_eq_mul, aCoords_D1, aCoords_D2, aCoords_D4]
  fin_cases i <;> norm_num

/-- Exact `ℤ_[7]` Quadratic Chabauty global height quadratic forms `trueGlobalQ1, trueGlobalQ2`. -/
noncomputable def trueGlobalQ1 (a : Fin 3 → ℤ_[7]) : ℤ_[7] :=
  dotProduct a ((trueGmat * A1matInt.map (Int.cast : ℤ → ℤ_[7])).mulVec a) +
    dotProduct a (trueGmat.mulVec ![2, -1, 3])

noncomputable def trueGlobalQ2 (a : Fin 3 → ℤ_[7]) : ℤ_[7] :=
  dotProduct a ((trueGmat * A2matInt.map (Int.cast : ℤ → ℤ_[7])).mulVec a) +
    dotProduct a (trueGmat.mulVec ![-1, 2, -2])

/-- **Exact `ℤ_[7]` Quadratic Chabauty Global Height Identity 1**:
for EVERY `x : Pic0 ℚ`, `hGlob x (α₁ x + C₁) = trueGlobalQ1 (aCoords x)`. -/
theorem hGlob_alpha1_eq (x : Pic0 ℚ) :
    hGlob x (alpha1Endo x + C1_pic0) = trueGlobalQ1 (aCoords x) := by
  rw [hGlob_eq_aCoords_trueGmat, map_add, aCoords_alpha1Endo, aCoords_C1,
    Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_mulVec]; rfl

/-- **Exact `ℤ_[7]` Quadratic Chabauty Global Height Identity 2**:
for EVERY `x : Pic0 ℚ`, `hGlob x (α₂ x + C₂) = trueGlobalQ2 (aCoords x)`. -/
theorem hGlob_alpha2_eq (x : Pic0 ℚ) :
    hGlob x (alpha2Endo x + C2_pic0) = trueGlobalQ2 (aCoords x) := by
  rw [hGlob_eq_aCoords_trueGmat, map_add, aCoords_alpha2Endo, aCoords_C2,
    Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_mulVec]; rfl

/-- **Mod-`7^5` Global Height Quadratic Form Identity 1**:
`PadicInt.toZModPow 5 (hGlob x (α₁ x + C₁)) = globalQ1 (toZModPow 5 ∘ aCoords x)`! -/
theorem toZModPow5_hGlob_alpha1 (x : Pic0 ℚ) :
    PadicInt.toZModPow 5 (hGlob x (alpha1Endo x + C1_pic0)) =
      globalQ1 (fun i => PadicInt.toZModPow 5 (aCoords x i)) := by
  rw [hGlob_alpha1_eq]
  unfold trueGlobalQ1 globalQ1 GA1mat
  have hG := toZModPow5_trueGmat
  have hGA : (PadicInt.toZModPow 5).mapMatrix (trueGmat * A1matInt.map (Int.cast : ℤ → ℤ_[7])) =
      Gmat * A1mat := by
    rw [map_mul, hG]; congr 1
    ext i j; simp [A1mat]
  simp only [map_add, dotProduct, Matrix.mulVec, map_sum, map_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hij := congrFun (congrFun hGA i) j
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using congrArg (· * PadicInt.toZModPow 5 (aCoords x j)) hij
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hij := congrFun (congrFun hG i) j
    have hc : PadicInt.toZModPow 5 ((![2, -1, 3] : Fin 3 → ℤ_[7]) j) = c1Vec j := by
      fin_cases j <;> simp [c1Vec, map_ofNat]
    rw [hc]
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using congrArg (· * c1Vec j) hij

/-- **Mod-`7^5` Global Height Quadratic Form Identity 2**:
`PadicInt.toZModPow 5 (hGlob x (α₂ x + C₂)) = globalQ2 (toZModPow 5 ∘ aCoords x)`! -/
theorem toZModPow5_hGlob_alpha2 (x : Pic0 ℚ) :
    PadicInt.toZModPow 5 (hGlob x (alpha2Endo x + C2_pic0)) =
      globalQ2 (fun i => PadicInt.toZModPow 5 (aCoords x i)) := by
  rw [hGlob_alpha2_eq]
  unfold trueGlobalQ2 globalQ2 GA2mat
  have hG := toZModPow5_trueGmat
  have hGA : (PadicInt.toZModPow 5).mapMatrix (trueGmat * A2matInt.map (Int.cast : ℤ → ℤ_[7])) =
      Gmat * A2mat := by
    rw [map_mul, hG]; congr 1
    ext i j; simp [A2mat]
  simp only [map_add, dotProduct, Matrix.mulVec, map_sum, map_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hij := congrFun (congrFun hGA i) j
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using congrArg (· * PadicInt.toZModPow 5 (aCoords x j)) hij
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hij := congrFun (congrFun hG i) j
    have hc : PadicInt.toZModPow 5 ((![-1, 2, -2] : Fin 3 → ℤ_[7]) j) = c2Vec j := by
      fin_cases j <;> simp [c2Vec, map_ofNat]
    rw [hc]
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using congrArg (· * c2Vec j) hij

end BdmtvSplitCartan13.Stage4
