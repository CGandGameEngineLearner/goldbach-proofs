import Conjectures.Goldbach.DswBreachCut.CellDecomp

noncomputable section

open Polynomial Finset Filter UniqueFactorizationMonoid
open BreachPort BreachPort.CGU
open scoped BigOperators Classical Polynomial ComplexConjugate

namespace DswBreach.CellSieveDisp

open OddTwin OddTwin.AsymmetricRough
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure OddTwin.Char3Prop26Final
open Conjectures.Goldbach.DswProp26Sieve
open Conjectures.Goldbach.DswProp26Analytic
open Conjectures.Goldbach.DswProp26Bridge
open DswBreach.Zone (Region)
open DswBreach.Affine (cutoff)
open DswBreach.Types
open DswBreach.CellDisp
open DswBreach.CellSieve
open DswBreach.CellDecomp

variable {K : Type} [Field K] [Fintype K]

/-! ## Definitions: Upper-Sieve Sums, 2-Way Sieve Density, and Local Model Sums -/

def u2Way (K : Type) [Field K] [Fintype K] (h P : K[X]) : ℝ :=
  (if P ∣ h then 1 else 2 : ℝ) / (Fintype.card K : ℝ) ^ P.natDegree

def S_upper_val (K : Type) [Field K] [Fintype K] (y K_sieve : ℕ) (h : K[X]) : ℝ :=
  ∑ L ∈ validUpperSubsets K y K_sieve, (-1 : ℝ) ^ L.card * ∏ P ∈ L, u2Way K h P

def validWSets (h : K[X]) (L : Finset K[X]) : Finset (Finset K[X]) :=
  L.powerset.filter (fun W_set => ∀ P ∈ L \ W_set, ¬ P ∣ h)

def polyG1 (h : K[X]) (W_set : Finset K[X]) : K[X] :=
  ∏ P ∈ W_set.filter (fun P => P ∣ h), P

def polyW' (h : K[X]) (W_set : Finset K[X]) : K[X] :=
  ∏ P ∈ W_set.filter (fun P => ¬ P ∣ h), P

def polyT (L W_set : Finset K[X]) : K[X] :=
  ∏ P ∈ L \ W_set, P

def sliceUpperA (n y K_sieve c_cell b_cell v' u' : ℕ) (h : K[X]) : ℂ :=
  ∑ A₀ ∈ A0Good K (n - v') y h,
    ∑ B ∈ large h n u' c_cell,
      (dswMu K B - mainWeight b_cell B) *
        ∑ J : OddTwin.M K u',
          if A₀.val ∣ J.val * B - h then
            (eventUpperInd (F := K) y K_sieve (fun J' P => bad2Way h B J'.val P) J : ℂ) *
              (OddTwin.moebius K A₀.val : ℂ)
          else 0

def sliceUpperB (n y K_sieve v' u' z : ℕ) (h : K[X]) : ℂ :=
  ∑ A₀ ∈ A0Good K (n - v') y h,
    ∑ J ∈ A0Good K u' y h,
      ∑ P_star ∈ smallPrimesAt h z,
        ∑ B' : OddTwin.M K (n - u' - z),
          if A₀.val ∣ J.val * P_star.val * B'.val - h then
            (eventUpperInd (F := K) y K_sieve
              (fun B'' P => bad2Way h (J.val * P_star.val) B''.val P) B' : ℂ) *
              (OddTwin.moebius K A₀.val : ℂ)
          else 0

def sliceUpperC (n y K_sieve v' u' : ℕ) (h : K[X]) : ℂ :=
  ∑ A₀ ∈ A0Good K (n - v') y h,
    ∑ J ∈ A0Good K u' y h,
      ∑ B : OddTwin.M K (n - u'),
        if A₀.val ∣ J.val * B.val - h then
          (eventUpperInd (F := K) y K_sieve (fun B' P => bad2Way h J.val B'.val P) B : ℂ) *
            (OddTwin.moebius K A₀.val : ℂ)
        else 0

def cellUpperSum (n y K_sieve c_cell b_cell : ℕ) (V_sub U_sub : Finset ℕ) (h : K[X]) : ℂ :=
  ∑ v' ∈ V_sub, ∑ u' ∈ U_sub,
    (sliceUpperA n y K_sieve c_cell b_cell v' u' h +
      2 * (∑ z ∈ Finset.Icc c_cell b_cell, sliceUpperB n y K_sieve v' u' z h) -
      sliceUpperC n y K_sieve v' u' h)

def sliceModelA (n y K_sieve c_cell b_cell v' u' : ℕ) (h : K[X]) : ℂ :=
  (S_upper_val K y K_sieve h : ℂ) * (((Fintype.card K : ℂ) ^ (n - u' - v'))⁻¹) *
    ∑ B ∈ large h n u' c_cell,
      (dswMu K B - mainWeight b_cell B) *
        ∑ A₀ ∈ A0Good K (n - v') y h,
          if IsCoprime A₀.val B then (OddTwin.moebius K A₀.val : ℂ) else 0

def sliceModelB (n y K_sieve v' u' z : ℕ) (h : K[X]) : ℂ :=
  (S_upper_val K y K_sieve h : ℂ) * (((Fintype.card K : ℂ) ^ (z + u' - v'))⁻¹) *
    ∑ J ∈ A0Good K u' y h,
      ∑ P_star ∈ smallPrimesAt h z,
        ∑ A₀ ∈ A0Good K (n - v') y h,
          if IsCoprime A₀.val (P_star.val * J.val) then (OddTwin.moebius K A₀.val : ℂ) else 0

def sliceModelC (n y K_sieve v' u' : ℕ) (h : K[X]) : ℂ :=
  (S_upper_val K y K_sieve h : ℂ) * ((Fintype.card K : ℂ) ^ (v' - u')) *
    ∑ J ∈ A0Good K u' y h,
      ∑ A₀ ∈ A0Good K (n - v') y h,
        if IsCoprime A₀.val J.val then (OddTwin.moebius K A₀.val : ℂ) else 0

def cellModelSum (n y K_sieve c_cell b_cell : ℕ) (V_sub U_sub : Finset ℕ) (h : K[X]) : ℂ :=
  ∑ v' ∈ V_sub, ∑ u' ∈ U_sub,
    (sliceModelA n y K_sieve c_cell b_cell v' u' h +
      2 * (∑ z ∈ Finset.Icc c_cell b_cell, sliceModelB n y K_sieve v' u' z h) -
      sliceModelC n y K_sieve v' u' h)

/-! ## Section 1: Event Congruence on `smallPrimes` and Single-Shot Bonferroni Tail Bound -/

theorem eventUpperInd_expand_eq {α : Type*} (y K_sieve : ℕ) (bad : α → K[X] → Prop)
    (x : α) :
    eventUpperInd (F := K) y K_sieve bad x =
      ∑ L ∈ validUpperSubsets K y K_sieve,
        (-1 : ℝ) ^ L.card * (if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) := by
  let g : K[X] → ℝ := fun P => if bad x P then 1 else 0
  have hprod_g : ∀ L : Finset K[X], (∏ P ∈ L, g P) = if ∀ P ∈ L, bad x P then (1 : ℝ) else 0 :=
    fun L => by
      by_cases hall : ∀ P ∈ L, bad x P
      · rw [ite_eq_left hall]; exact Finset.prod_eq_one fun P hP => ite_eq_left (hall P hP)
      · rw [ite_eq_right hall]; push Not at hall; obtain ⟨P, hPL, hnot⟩ := hall
        exact Finset.prod_eq_zero hPL (ite_eq_right hnot)
  have hP1 : (∏ P ∈ (smallPrimes (F := K) y).filter (fun P => P.natDegree = 1),
        if bad x P then (0 : ℝ) else 1) =
      ∏ P ∈ (smallPrimes (F := K) y).filter (fun P => P.natDegree = 1), (1 - g P) :=
    Finset.prod_congr rfl fun P _ => by dsimp only [g]; split_ifs <;> ring
  have hBi : ∀ i ∈ Finset.range (y + 1),
      OddTwin.Bonferroni.upper
        ((dyadicBlock ((smallPrimes (F := K) y).filter (fun P => 2 ≤ P.natDegree)) y i).filter
          (bad x)).card (K_sieve + i) =
        ∑ Li ∈ (dyadicBlock ((smallPrimes (F := K) y).filter (fun P => 2 ≤ P.natDegree)) y i).powerset.filter
            (fun L => L.card ≤ 2 * (K_sieve + i)),
          (-1 : ℝ) ^ Li.card * ∏ P ∈ Li, g P := fun i _ => by
    rw [OddTwin.Bonferroni.upper_eq_subset_sum]
    let Bi := dyadicBlock ((smallPrimes (F := K) y).filter (fun P => 2 ≤ P.natDegree)) y i
    have hpart : Bi.powerset.filter (fun L => L.card ≤ 2 * (K_sieve + i)) =
        (Finset.range (2 * (K_sieve + i) + 1)).biUnion (fun r => Bi.powersetCard r) := by
      ext L; simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
      exact ⟨fun ⟨h1, h2⟩ => ⟨L.card, by omega, h1, rfl⟩, fun ⟨_, hr, h1, h2⟩ => ⟨h1, by omega⟩⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun L hL => ?_
      rw [(mem_powersetCard.mp hL).2, hprod_g L]
      by_cases hall : ∀ P ∈ L, bad x P <;> simp [hall]
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro L h1 h2; exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
  unfold eventUpperInd; dsimp only
  rw [hP1, Finset.prod_congr rfl hBi, expand_P1_P2_product (K := K) y K_sieve g]
  exact Finset.sum_congr rfl fun L _ => by rw [hprod_g L]

theorem eventUpperInd_congr_smallPrimes {α β : Type*} (y K_sieve : ℕ)
    (bad₁ : α → K[X] → Prop) (bad₂ : β → K[X] → Prop)
    (x₁ : α) (x₂ : β)
    (heq : ∀ P ∈ smallPrimes (F := K) y, bad₁ x₁ P ↔ bad₂ x₂ P) :
    eventUpperInd (F := K) y K_sieve bad₁ x₁ = eventUpperInd (F := K) y K_sieve bad₂ x₂ := by
  rw [eventUpperInd_expand_eq, eventUpperInd_expand_eq]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hLsub : L ⊆ smallPrimes (F := K) y := (mem_validUpperSubsets.mp hL).1
  have hiff : (∀ P ∈ L, bad₁ x₁ P) ↔ (∀ P ∈ L, bad₂ x₂ P) :=
    ⟨fun h P hP => (heq P (hLsub hP)).mp (h P hP), fun h P hP => (heq P (hLsub hP)).mpr (h P hP)⟩
  by_cases h1 : ∀ P ∈ L, bad₁ x₁ P
  · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]

theorem eventAvoidInd_congr_smallPrimes {α β : Type*} (y : ℕ)
    (bad₁ : α → K[X] → Prop) (bad₂ : β → K[X] → Prop)
    (x₁ : α) (x₂ : β)
    (heq : ∀ P ∈ smallPrimes (F := K) y, bad₁ x₁ P ↔ bad₂ x₂ P) :
    eventAvoidInd (F := K) y bad₁ x₁ = eventAvoidInd (F := K) y bad₂ x₂ := by
  unfold eventAvoidInd
  have hiff : (∀ P ∈ smallPrimes (F := K) y, ¬ bad₁ x₁ P) ↔
      (∀ P ∈ smallPrimes (F := K) y, ¬ bad₂ x₂ P) :=
    ⟨fun h P hP hb => h P hP ((heq P hP).mpr hb), fun h P hP hb => h P hP ((heq P hP).mp hb)⟩
  by_cases h1 : ∀ P ∈ smallPrimes (F := K) y, ¬ bad₁ x₁ P
  · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]

omit [Fintype K] in
theorem not_dvd_of_shape_ge {c_cell : ℕ} {B P : K[X]} (hBm : B.Monic)
    (hshape : ∀ m ∈ shape B, c_cell ≤ m) (hPm : P.Monic) (hPi : Irreducible P)
    (hPd : P.natDegree < c_cell) : ¬ P ∣ B := by
  intro hdvd
  have hPf : P ∈ factorSet B := (mem_factorSet hBm.ne_zero).mpr ⟨hPi, hPm, hdvd⟩
  have hmem : P.natDegree ∈ shape B :=
    Multiset.mem_map.mpr ⟨P, Multiset.mem_toFinset.mp hPf, rfl⟩
  have hge := hshape P.natDegree hmem
  omega

theorem bad2Way_iff_badAt_large {n u' y c_cell : ℕ} {h B : K[X]}
    (hyc : y < c_cell) (hB : B ∈ large h n u' c_cell) (J : OddTwin.M K u') :
    ∀ P ∈ smallPrimes (F := K) y,
      bad2Way h B J.val P ↔
        badAt h (J, ⟨B, mem_dswM_iff.mp (mem_filter.mp hB).1⟩) P := by
  intro P hP
  obtain ⟨hPm, hPi, hPle⟩ := mem_smallPrimes.mp hP
  have hBm : B.Monic := (mem_dswM_iff.mp (mem_filter.mp hB).1).1
  have hnoB : ¬ P ∣ B :=
    not_dvd_of_shape_ge hBm (mem_filter.mp hB).2.2.2 hPm hPi (by omega)
  unfold bad2Way badAt
  dsimp only
  rw [mul_comm B J.val]
  tauto

theorem bad2Way_iff_badAt_good {d₂ c₀ y : ℕ} {h : K[X]}
    {J : OddTwin.M K d₂} (hJ : J ∈ A0Good K d₂ y h) (B : OddTwin.M K c₀) :
    ∀ P ∈ smallPrimes (F := K) y, bad2Way h J.val B.val P ↔ badAt h (J, B) P := by
  intro P hP
  have hnoJ : ¬ P ∣ J.val := (mem_filter.mp hJ).2.2.1 P hP
  unfold bad2Way badAt
  dsimp only
  tauto

theorem bad2Way_iff_badAt_prime {n u' z y c_cell : ℕ} {h : K[X]}
    (hyc : y < c_cell) (hcz : c_cell ≤ z) (huz : u' + z ≤ n)
    {J : OddTwin.M K u'} (hJ : J ∈ A0Good K u' y h)
    {P_star : OddTwin.M K z} (hP_star : P_star ∈ smallPrimesAt h z)
    (B' : OddTwin.M K (n - u' - z)) :
    let B_M : OddTwin.M K (n - u') :=
      ⟨P_star.val * B'.val, P_star.2.1.mul B'.2.1,
        by rw [P_star.2.1.natDegree_mul B'.2.1, P_star.2.2, B'.2.2]; omega⟩
    ∀ P ∈ smallPrimes (F := K) y,
      bad2Way h (J.val * P_star.val) B'.val P ↔ badAt h (J, B_M) P := by
  intro B_M P hP
  obtain ⟨hPm, hPi, hPle⟩ := mem_smallPrimes.mp hP
  have hnoJ : ¬ P ∣ J.val := (mem_filter.mp hJ).2.2.1 P hP
  have hP_stari : Irreducible P_star.val := (mem_filter.mp hP_star).2.1
  have hnoP_star : ¬ P ∣ P_star.val := by
    intro hd
    have heq := Polynomial.eq_of_monic_of_associated hPm P_star.2.1
      (hPi.associated_of_dvd hP_stari hd)
    have hd_eq : P.natDegree = z := heq ▸ P_star.2.2
    omega
  have hPp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
  have hdvd_iff : P ∣ P_star.val * B'.val ↔ P ∣ B'.val :=
    ⟨fun hd => (hPp.dvd_or_dvd hd).resolve_left hnoP_star, fun hd => dvd_mul_of_dvd_right hd _⟩
  unfold bad2Way badAt
  dsimp only [B_M]
  rw [hdvd_iff, mul_assoc]
  tauto

theorem multB_le_nine {n u' c_cell b_cell : ℕ} {h : K[X]}
    (hu' : u' ≤ n) (hn10 : n < 10 * c_cell) (B_M : OddTwin.M K (n - u')) :
    (∑ z ∈ Finset.Icc c_cell b_cell,
      ∑ P_star ∈ smallPrimesAt h z,
        ∑ B' : OddTwin.M K (n - u' - z),
          if P_star.val * B'.val = B_M.val then (1 : ℝ) else 0) ≤ 9 := by
  have hinner : ∀ z ∈ Finset.Icc c_cell b_cell, ∀ P_star ∈ smallPrimesAt h z,
      (∑ B' : OddTwin.M K (n - u' - z),
        if P_star.val * B'.val = B_M.val then (1 : ℝ) else 0) ≤
        if P_star.val ∣ B_M.val then 1 else 0 := by
    intro z _ P_star _
    by_cases hd : P_star.val ∣ B_M.val
    · rw [ite_eq_left hd, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc1 : ((Finset.univ : Finset (OddTwin.M K (n - u' - z))).filter
          (fun B' => P_star.val * B'.val = B_M.val)).card ≤ 1 :=
        Finset.card_le_one.mpr fun B₁ h₁ B₂ h₂ =>
          Subtype.ext (mul_left_cancel₀ P_star.2.1.ne_zero
            ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm))
      exact_mod_cast hc1
    · rw [ite_eq_right hd]
      refine le_of_eq (Finset.sum_eq_zero fun B' _ => ite_eq_right fun heq => hd ⟨B'.val, heq.symm⟩)
  refine (Finset.sum_le_sum fun z hz => Finset.sum_le_sum (hinner z hz)).trans ?_
  let F_big := (factorSet B_M.val).filter (fun P => c_cell ≤ P.natDegree)
  have hstep : ∀ z ∈ Finset.Icc c_cell b_cell,
      (∑ P_star ∈ smallPrimesAt h z, if P_star.val ∣ B_M.val then (1 : ℝ) else 0) ≤
        ((F_big.filter (fun P => P.natDegree = z)).card : ℝ) := by
    intro z hz
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : ((smallPrimesAt h z).filter (fun P_star => P_star.val ∣ B_M.val)).image Subtype.val ⊆
        F_big.filter (fun P => P.natDegree = z) := by
      intro P hP
      obtain ⟨P_star, hP_star, rfl⟩ := mem_image.mp hP
      obtain ⟨hPo, hdvd⟩ := mem_filter.mp hP_star
      obtain ⟨_, hPi, _⟩ := mem_filter.mp hPo
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_factorSet B_M.2.1.ne_zero).mpr ⟨hPi, P_star.2.1, hdvd⟩,
          by rw [P_star.2.2]; exact (mem_Icc.mp hz).1⟩, P_star.2.2⟩
    have hc : ((smallPrimesAt h z).filter (fun P_star => P_star.val ∣ B_M.val)).card ≤
        (F_big.filter (fun P => P.natDegree = z)).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    exact_mod_cast hc
  refine (Finset.sum_le_sum hstep).trans ?_
  have hfib : (∑ z ∈ Finset.Icc c_cell b_cell, (F_big.filter (fun P => P.natDegree = z)).card) ≤
      F_big.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.card_filter_le _ _
  have hF_le9 : F_big.card ≤ 9 := by
    have hcop : (F_big : Set K[X]).Pairwise IsCoprime := fun P hP Q hQ hne => by
      have hPf := (mem_factorSet B_M.2.1.ne_zero).mp (mem_filter.mp hP).1
      have hQf := (mem_factorSet B_M.2.1.ne_zero).mp (mem_filter.mp hQ).1
      exact hPf.1.coprime_iff_not_dvd.mpr fun hd =>
        hne (Polynomial.eq_of_monic_of_associated hPf.2.1 hQf.2.1
          (hPf.1.associated_of_dvd hQf.1 hd))
    have hdvd : (∏ P ∈ F_big, P) ∣ B_M.val :=
      Finset.prod_dvd_of_coprime hcop fun P hP =>
        ((mem_factorSet B_M.2.1.ne_zero).mp (mem_filter.mp hP).1).2.2
    have hmon : ∀ P ∈ F_big, P.Monic := fun P hP =>
      ((mem_factorSet B_M.2.1.ne_zero).mp (mem_filter.mp hP).1).2.1
    have hdeg_le : (∏ P ∈ F_big, P).natDegree ≤ n - u' := by
      simpa only [B_M.2.2] using Polynomial.natDegree_le_of_dvd hdvd B_M.2.1.ne_zero
    rw [Polynomial.natDegree_prod_of_monic _ _ hmon] at hdeg_le
    have hmul_le : F_big.card * c_cell ≤ ∑ P ∈ F_big, P.natDegree := by
      calc
        F_big.card * c_cell = ∑ _P ∈ F_big, c_cell := by simp
        _ ≤ ∑ P ∈ F_big, P.natDegree := Finset.sum_le_sum fun P hP => (mem_filter.mp hP).2
    by_contra! h10
    have h10c : 10 * c_cell ≤ F_big.card * c_cell := Nat.mul_le_mul_right c_cell h10
    omega
  exact_mod_cast hfib.trans hF_le9

set_option maxHeartbeats 2000000 in
theorem cellRelaxSum_sub_cellUpperSum_le (hq : 3 ≤ Fintype.card K) {ψ : AddChar K ℂ} (hψ : ψ ≠ 1)
    {n y K_sieve D_max gap c_cell b_cell : ℕ} {V_sub U_sub : Finset ℕ}
    (hyc : y < c_cell) (hn10 : n < 10 * c_cell)
    (hK : 10 ≤ K_sieve) (hDmax : Fintype.card K + (4 * K_sieve + 6) * y ≤ D_max)
    (hV : V_sub ⊆ Finset.range (n + 1)) (hU : U_sub ⊆ Finset.range (n + 1))
    (hu_b : ∀ u' ∈ U_sub, u' + b_cell ≤ n)
    (hR₀_y : ∀ v' ∈ V_sub, Fintype.card K + 46 * y ≤ n - v')
    (hD_u : ∀ u' ∈ U_sub, D_max ≤ u' ∧ D_max ≤ n - u')
    (hD_v : ∀ v' ∈ V_sub, D_max ≤ v')
    (hgap_u : ∀ u' ∈ U_sub, gap ≤ n - u' ∧ gap ≤ u')
    (hgap_v : ∀ v' ∈ V_sub, (n - v') + gap ≤ n ∧ (n - v') + D_max ≤ 2 * (n - (n - v') - gap))
    {h : K[X]}
    {Cdiv ε₁ : ℝ} (hCdiv : 1 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : K[X], f ≠ 0 →
      ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    ‖cellRelaxSum n y c_cell b_cell V_sub U_sub h -
        cellUpperSum n y K_sieve c_cell b_cell V_sub U_sub h‖ ≤
      41 * ((n : ℝ) + 1) ^ 2 *
        (2 * Real.exp (4 * (Fintype.card K : ℝ)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
            (Fintype.card K : ℝ) ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
          4 * ((y : ℝ) + 1) * Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) *
            (Fintype.card K : ℝ) ^ ((n + 3 * D_max : ℤ) - (gap : ℤ))) := by
  let E_tail : ℝ :=
    2 * Real.exp (4 * (Fintype.card K : ℝ)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
        (Fintype.card K : ℝ) ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
      4 * ((y : ℝ) + 1) * Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) *
        (Fintype.card K : ℝ) ^ ((n + 3 * D_max : ℤ) - (gap : ℤ))
  have hE_nn : 0 ≤ E_tail := by
    dsimp only [E_tail]
    have hd_nn : 0 ≤ dswDensity K y h := by
      rw [dswDensity_eq_smallPrimes]
      refine Finset.prod_nonneg fun P hP => ?_
      have hPd := (mem_smallPrimes.mp hP).2.1.natDegree_pos
      have hq3 : (3 : ℝ) ≤ Fintype.card K := by exact_mod_cast hq
      have hqP3 : (3 : ℝ) ≤ (Fintype.card K : ℝ) ^ P.natDegree :=
        hq3.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith) hPd)
      have hnum : (if P ∣ h then 1 else 2 : ℝ) ≤ 2 := by split_ifs <;> norm_num
      have hdiv_le : (if P ∣ h then 1 else 2 : ℝ) / (Fintype.card K : ℝ) ^ P.natDegree ≤ 2 / 3 :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqP3)
      linarith
    positivity
  rw [norm_sub_rev]
  unfold cellUpperSum cellRelaxSum
  simp only [← Finset.sum_sub_distrib]
  have hslice : ∀ v' ∈ V_sub, ∀ u' ∈ U_sub,
      ‖(sliceUpperA n y K_sieve c_cell b_cell v' u' h +
          2 * (∑ z ∈ Finset.Icc c_cell b_cell, sliceUpperB n y K_sieve v' u' z h) -
          sliceUpperC n y K_sieve v' u' h) -
        (sliceRelaxA n y c_cell b_cell v' u' h +
          2 * (∑ z ∈ Finset.Icc c_cell b_cell, sliceRelaxB n y v' u' z h) -
          sliceRelaxC n y v' u' h)‖ ≤ 41 * E_tail := by
    intro v' hv' u' hu'
    have hv'n : v' ≤ n := Nat.le_of_lt_succ (mem_range.mp (hV hv'))
    have hu'n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp (hU hu'))
    have hub : u' + b_cell ≤ n := hu_b u' hu'
    let T_vu : ℝ := ∑ A₀ ∈ A0Good K (n - v') y h,
      ∑ J : OddTwin.M K u', ∑ C : OddTwin.M K (n - u'),
        if A₀.val ∣ J.val * C.val - h then
          eventUpperInd (F := K) y K_sieve (badAt h) (J, C) -
            eventAvoidInd (F := K) y (badAt h) (J, C)
        else 0
    have hT_le : T_vu ≤ E_tail :=
      fixed_deg_unsigned_tail_bound hq hψ hv'n hu'n hK hDmax (hR₀_y v' hv')
        (hD_u u' hu').1 (hD_u u' hu').2 (hD_v v' hv')
        (hgap_u u' hu').1 (hgap_u u' hu').2 (hgap_v v' hv').1 (hgap_v v' hv').2
        hCdiv hε₁ hdiv
    have hpt_nn : ∀ (J : OddTwin.M K u') (C : OddTwin.M K (n - u')),
        0 ≤ eventUpperInd (F := K) y K_sieve (badAt h) (J, C) -
          eventAvoidInd (F := K) y (badAt h) (J, C) := fun J C => by
      linarith [(eventUpperInd_bounds (F := K) y K_sieve (badAt h) (J, C)).1]
    -- 1. Bound `‖sliceUpperA - sliceRelaxA‖ ≤ 22 * T_vu`!
    have hA_diff : ‖sliceUpperA n y K_sieve c_cell b_cell v' u' h -
        sliceRelaxA n y c_cell b_cell v' u' h‖ ≤ 22 * T_vu := by
      unfold sliceUpperA sliceRelaxA
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A₀ _ => ?_
      rw [← Finset.sum_attach (large h n u' c_cell),
        ← Finset.sum_attach (large h n u' c_cell), ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hB_pt : ∀ B ∈ (large h n u' c_cell).attach,
          ‖(dswMu K B.1 - mainWeight b_cell B.1) *
              (∑ J : OddTwin.M K u',
                if A₀.val ∣ J.val * B.1 - h then
                  (eventUpperInd (F := K) y K_sieve (fun J' P => bad2Way h B.1 J'.val P) J : ℂ) *
                    (OddTwin.moebius K A₀.val : ℂ) else 0) -
            (dswMu K B.1 - mainWeight b_cell B.1) *
              (∑ J : OddTwin.M K u',
                if A₀.val ∣ J.val * B.1 - h ∧
                    (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h B.1 J.val P) then
                  (OddTwin.moebius K A₀.val : ℂ) else 0)‖ ≤
            22 * ∑ J : OddTwin.M K u',
              if A₀.val ∣ J.val * B.1 - h then
                eventUpperInd (F := K) y K_sieve (badAt h)
                    (J, ⟨B.1, mem_dswM_iff.mp (mem_filter.mp B.2).1⟩) -
                  eventAvoidInd (F := K) y (badAt h)
                    (J, ⟨B.1, mem_dswM_iff.mp (mem_filter.mp B.2).1⟩)
              else 0 := by
        intro B _
        let B_M : OddTwin.M K (n - u') := ⟨B.1, mem_dswM_iff.mp (mem_filter.mp B.2).1⟩
        rw [← mul_sub, norm_mul]
        have hw_le : ‖dswMu K B.1 - mainWeight b_cell B.1‖ ≤ 22 :=
          norm_dswMu_sub_mainWeight_le hn10 B.2
        have hJ_le :
            ‖(∑ J : OddTwin.M K u',
                if A₀.val ∣ J.val * B.1 - h then
                  (eventUpperInd (F := K) y K_sieve (fun J' P => bad2Way h B.1 J'.val P) J : ℂ) *
                    (OddTwin.moebius K A₀.val : ℂ) else 0) -
              (∑ J : OddTwin.M K u',
                if A₀.val ∣ J.val * B.1 - h ∧
                    (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h B.1 J.val P) then
                  (OddTwin.moebius K A₀.val : ℂ) else 0)‖ ≤
              ∑ J : OddTwin.M K u',
                if A₀.val ∣ J.val * B.1 - h then
                  eventUpperInd (F := K) y K_sieve (badAt h) (J, B_M) -
                    eventAvoidInd (F := K) y (badAt h) (J, B_M)
                else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
          have hcongr_up := eventUpperInd_congr_smallPrimes y K_sieve
            (fun J' P => bad2Way h B.1 J'.val P) (badAt h) J (J, B_M)
            (bad2Way_iff_badAt_large hyc B.2 J)
          have hcongr_av := eventAvoidInd_congr_smallPrimes y
            (fun J' P => bad2Way h B.1 J'.val P) (badAt h) J (J, B_M)
            (bad2Way_iff_badAt_large hyc B.2 J)
          by_cases hAd : A₀.val ∣ J.val * B.1 - h
          · have hav_eq :
                (if A₀.val ∣ J.val * B.1 - h ∧
                    (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h B.1 J.val P) then
                  (OddTwin.moebius K A₀.val : ℂ) else 0) =
                (eventAvoidInd (F := K) y (fun J' P => bad2Way h B.1 J'.val P) J : ℂ) *
                  (OddTwin.moebius K A₀.val : ℂ) := by
              unfold eventAvoidInd
              by_cases hno : ∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h B.1 J.val P
              · rw [ite_eq_left ⟨hAd, hno⟩, ite_eq_left hno, Complex.ofReal_one, one_mul]
              · rw [ite_eq_right (fun hc => hno hc.2), ite_eq_right hno, Complex.ofReal_zero, zero_mul]
            rw [ite_eq_left hAd, ite_eq_left hAd, hav_eq, hcongr_up, hcongr_av, ← sub_mul, norm_mul,
               ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (hpt_nn J B_M)]
            exact mul_le_of_le_one_right (hpt_nn J B_M) (norm_moebius_le_one A₀.val)
          · rw [ite_eq_right hAd, ite_eq_right (fun hc => hAd hc.1), ite_eq_right hAd, sub_zero, norm_zero]
        exact mul_le_mul hw_le hJ_le (norm_nonneg _) (by norm_num)
      refine (Finset.sum_le_sum hB_pt).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun J _ => ?_
      let emb : {B // B ∈ large h n u' c_cell} ↪ OddTwin.M K (n - u') :=
        ⟨fun B => ⟨B.1, mem_dswM_iff.mp (mem_filter.mp B.2).1⟩,
         fun B₁ B₂ h => Subtype.ext (congrArg (Subtype.val : OddTwin.M K (n - u') → K[X]) h)⟩
      let fC : OddTwin.M K (n - u') → ℝ := fun C =>
        if A₀.val ∣ J.val * C.val - h then
          eventUpperInd (F := K) y K_sieve (badAt h) (J, C) -
            eventAvoidInd (F := K) y (badAt h) (J, C)
        else 0
      change (∑ B ∈ (large h n u' c_cell).attach, fC (emb B)) ≤ ∑ C : OddTwin.M K (n - u'), fC C
      rw [← Finset.sum_map (large h n u' c_cell).attach emb fC]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun C _ _ => by dsimp only [fC]; split_ifs; exacts [hpt_nn J C, le_rfl]
    -- 2. Bound `‖sliceUpperC - sliceRelaxC‖ ≤ T_vu`!
    have hC_diff : ‖sliceUpperC n y K_sieve v' u' h - sliceRelaxC n y v' u' h‖ ≤ T_vu := by
      unfold sliceUpperC sliceRelaxC
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A₀ _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hJ_pt : ∀ J ∈ A0Good K u' y h,
          ‖(∑ B : OddTwin.M K (n - u'),
              if A₀.val ∣ J.val * B.val - h then
                (eventUpperInd (F := K) y K_sieve (fun B' P => bad2Way h J.val B'.val P) B : ℂ) *
                  (OddTwin.moebius K A₀.val : ℂ) else 0) -
            (∑ B : OddTwin.M K (n - u'),
              if A₀.val ∣ J.val * B.val - h ∧
                  (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h J.val B.val P) then
                (OddTwin.moebius K A₀.val : ℂ) else 0)‖ ≤
            ∑ B : OddTwin.M K (n - u'),
              if A₀.val ∣ J.val * B.val - h then
                eventUpperInd (F := K) y K_sieve (badAt h) (J, B) -
                  eventAvoidInd (F := K) y (badAt h) (J, B)
              else 0 := by
        intro J hJ
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => ?_)
        have hup := eventUpperInd_congr_smallPrimes y K_sieve
          (fun B' P => bad2Way h J.val B'.val P) (badAt h) B (J, B)
          (bad2Way_iff_badAt_good hJ B)
        have hav := eventAvoidInd_congr_smallPrimes y
          (fun B' P => bad2Way h J.val B'.val P) (badAt h) B (J, B)
          (bad2Way_iff_badAt_good hJ B)
        by_cases hAd : A₀.val ∣ J.val * B.val - h
        · have hav_eq :
              (if A₀.val ∣ J.val * B.val - h ∧
                  (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h J.val B.val P) then
                (OddTwin.moebius K A₀.val : ℂ) else 0) =
              (eventAvoidInd (F := K) y (fun B' P => bad2Way h J.val B'.val P) B : ℂ) *
                (OddTwin.moebius K A₀.val : ℂ) := by
            unfold eventAvoidInd
            by_cases hno : ∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h J.val B.val P
            · rw [ite_eq_left ⟨hAd, hno⟩, ite_eq_left hno, Complex.ofReal_one, one_mul]
            · rw [ite_eq_right (fun hc => hno hc.2), ite_eq_right hno, Complex.ofReal_zero, zero_mul]
          rw [ite_eq_left hAd, ite_eq_left hAd, hav_eq, hup, hav, ← sub_mul, norm_mul,
            ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (hpt_nn J B)]
          exact mul_le_of_le_one_right (hpt_nn J B) (norm_moebius_le_one A₀.val)
        · rw [ite_eq_right hAd, ite_eq_right (fun hc => hAd hc.1), ite_eq_right hAd, sub_zero, norm_zero]
      refine (Finset.sum_le_sum hJ_pt).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun J _ _ =>
        Finset.sum_nonneg fun B _ => by split_ifs; exacts [hpt_nn J B, le_rfl]
    -- 3. Bound `‖∑ z ∈ Icc c_cell b_cell, (sliceUpperB z - sliceRelaxB z)‖ ≤ 9 * T_vu`!
    have hB_diff :
        ‖(∑ z ∈ Finset.Icc c_cell b_cell, sliceUpperB n y K_sieve v' u' z h) -
          (∑ z ∈ Finset.Icc c_cell b_cell, sliceRelaxB n y v' u' z h)‖ ≤ 9 * T_vu := by
      rw [← Finset.sum_sub_distrib]
      unfold sliceUpperB sliceRelaxB
      simp_rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A₀ _ => ?_
      rw [Finset.sum_comm]
      refine (norm_sum_le _ _).trans ?_
      have hJ_pt : ∀ J ∈ A0Good K u' y h,
          ‖∑ z ∈ Finset.Icc c_cell b_cell,
            ∑ P_star ∈ smallPrimesAt h z,
              ∑ B' : OddTwin.M K (n - u' - z),
                ((if A₀.val ∣ J.val * P_star.val * B'.val - h then
                    (eventUpperInd (F := K) y K_sieve
                      (fun B'' P => bad2Way h (J.val * P_star.val) B''.val P) B' : ℂ) *
                      (OddTwin.moebius K A₀.val : ℂ) else 0) -
                  (if A₀.val ∣ J.val * P_star.val * B'.val - h ∧
                      (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h (J.val * P_star.val) B'.val P) then
                    (OddTwin.moebius K A₀.val : ℂ) else 0))‖ ≤
            9 * ∑ C : OddTwin.M K (n - u'),
              if A₀.val ∣ J.val * C.val - h then
                eventUpperInd (F := K) y K_sieve (badAt h) (J, C) -
                  eventAvoidInd (F := K) y (badAt h) (J, C)
              else 0 := by
        intro J hJ
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun z _ => norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun P_star _ => norm_sum_le _ _).trans ?_
        have hterm : ∀ z ∈ Finset.Icc c_cell b_cell, ∀ P_star ∈ smallPrimesAt h z,
            ∀ B' : OddTwin.M K (n - u' - z),
              ‖(if A₀.val ∣ J.val * P_star.val * B'.val - h then
                  (eventUpperInd (F := K) y K_sieve
                    (fun B'' P => bad2Way h (J.val * P_star.val) B''.val P) B' : ℂ) *
                    (OddTwin.moebius K A₀.val : ℂ) else 0) -
                (if A₀.val ∣ J.val * P_star.val * B'.val - h ∧
                    (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h (J.val * P_star.val) B'.val P) then
                  (OddTwin.moebius K A₀.val : ℂ) else 0)‖ ≤
              ∑ C : OddTwin.M K (n - u'),
                if P_star.val * B'.val = C.val then
                  (if A₀.val ∣ J.val * C.val - h then
                    eventUpperInd (F := K) y K_sieve (badAt h) (J, C) -
                      eventAvoidInd (F := K) y (badAt h) (J, C)
                  else 0)
                else 0 := by
          intro z hz P_star hP_star B'
          have hcz : c_cell ≤ z := (mem_Icc.mp hz).1
          have hzb : z ≤ b_cell := (mem_Icc.mp hz).2
          have huz : u' + z ≤ n := by omega
          let B_M : OddTwin.M K (n - u') :=
            ⟨P_star.val * B'.val, P_star.2.1.mul B'.2.1,
              by rw [P_star.2.1.natDegree_mul B'.2.1, P_star.2.2, B'.2.2]; omega⟩
          have hsum_single :
              (∑ C : OddTwin.M K (n - u'),
                  if P_star.val * B'.val = C.val then
                    (if A₀.val ∣ J.val * C.val - h then
                      eventUpperInd (F := K) y K_sieve (badAt h) (J, C) -
                        eventAvoidInd (F := K) y (badAt h) (J, C)
                    else 0)
                  else 0) =
                if A₀.val ∣ J.val * B_M.val - h then
                  eventUpperInd (F := K) y K_sieve (badAt h) (J, B_M) -
                    eventAvoidInd (F := K) y (badAt h) (J, B_M)
                else 0 := by
            rw [Finset.sum_eq_single B_M]
            · simp [B_M]
            · intro C _ hne
              exact ite_eq_right fun heq => hne (Subtype.ext heq.symm)
            · intro hnot; exact absurd (mem_univ B_M) hnot
          rw [hsum_single]
          have hup := eventUpperInd_congr_smallPrimes y K_sieve
            (fun B'' P => bad2Way h (J.val * P_star.val) B''.val P) (badAt h) B' (J, B_M)
            (bad2Way_iff_badAt_prime hyc hcz huz hJ hP_star B')
          have hav := eventAvoidInd_congr_smallPrimes y
            (fun B'' P => bad2Way h (J.val * P_star.val) B''.val P) (badAt h) B' (J, B_M)
            (bad2Way_iff_badAt_prime hyc hcz huz hJ hP_star B')
          have hmul_eq : J.val * P_star.val * B'.val = J.val * B_M.val := by
            dsimp only [B_M]; ring
          rw [hmul_eq]
          by_cases hAd : A₀.val ∣ J.val * B_M.val - h
          · have hav_eq :
                (if A₀.val ∣ J.val * B_M.val - h ∧
                    (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h (J.val * P_star.val) B'.val P) then
                  (OddTwin.moebius K A₀.val : ℂ) else 0) =
                (eventAvoidInd (F := K) y
                  (fun B'' P => bad2Way h (J.val * P_star.val) B''.val P) B' : ℂ) *
                  (OddTwin.moebius K A₀.val : ℂ) := by
              unfold eventAvoidInd
              by_cases hno : ∀ P ∈ smallPrimes (F := K) y,
                  ¬ bad2Way h (J.val * P_star.val) B'.val P
              · rw [ite_eq_left ⟨hAd, hno⟩, ite_eq_left hno, Complex.ofReal_one, one_mul]
              · rw [ite_eq_right (fun hc => hno hc.2), ite_eq_right hno, Complex.ofReal_zero, zero_mul]
            rw [ite_eq_left hAd, ite_eq_left hAd, hav_eq, hup, hav, ← sub_mul, norm_mul,
              ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (hpt_nn J B_M)]
            exact mul_le_of_le_one_right (hpt_nn J B_M) (norm_moebius_le_one A₀.val)
          · rw [ite_eq_right hAd, ite_eq_right (fun hc => hAd hc.1), ite_eq_right hAd, sub_zero, norm_zero]
        refine (Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun P_star hP_star =>
          Finset.sum_le_sum fun B' _ => hterm z hz P_star hP_star B').trans ?_
        -- Swap `C : OddTwin.M K (n - u')` outside `(z, P_star, B')` and apply `multB_le_nine`!
        have hswap :
            (∑ z ∈ Finset.Icc c_cell b_cell, ∑ P_star ∈ smallPrimesAt h z,
              ∑ B' : OddTwin.M K (n - u' - z), ∑ C : OddTwin.M K (n - u'),
                if P_star.val * B'.val = C.val then
                  (if A₀.val ∣ J.val * C.val - h then
                    eventUpperInd (F := K) y K_sieve (badAt h) (J, C) -
                      eventAvoidInd (F := K) y (badAt h) (J, C) else 0)
                else 0) =
              ∑ C : OddTwin.M K (n - u'),
                (∑ z ∈ Finset.Icc c_cell b_cell, ∑ P_star ∈ smallPrimesAt h z,
                  ∑ B' : OddTwin.M K (n - u' - z),
                    if P_star.val * B'.val = C.val then (1 : ℝ) else 0) *
                  (if A₀.val ∣ J.val * C.val - h then
                    eventUpperInd (F := K) y K_sieve (badAt h) (J, C) -
                      eventAvoidInd (F := K) y (badAt h) (J, C) else 0) := by
          refine (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun P_star _ =>
            Finset.sum_comm).trans ?_
          refine (Finset.sum_congr rfl fun z _ => Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun C _ => ?_
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => ?_
          split_ifs <;> ring
        rw [hswap, Finset.mul_sum]
        refine Finset.sum_le_sum fun C _ => ?_
        refine mul_le_mul_of_nonneg_right (multB_le_nine hu'n hn10 C) ?_
        split_ifs
        · exact hpt_nn J C
        · exact le_rfl
      refine (Finset.sum_le_sum hJ_pt).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun J _ _ =>
        Finset.sum_nonneg fun C _ => by split_ifs; exacts [hpt_nn J C, le_rfl]
    -- Combine `hA_diff`, `2 * hB_diff`, and `hC_diff`!
    have hcomb :
        (sliceUpperA n y K_sieve c_cell b_cell v' u' h +
          2 * (∑ z ∈ Finset.Icc c_cell b_cell, sliceUpperB n y K_sieve v' u' z h) -
          sliceUpperC n y K_sieve v' u' h) -
        (sliceRelaxA n y c_cell b_cell v' u' h +
          2 * (∑ z ∈ Finset.Icc c_cell b_cell, sliceRelaxB n y v' u' z h) -
          sliceRelaxC n y v' u' h) =
        (sliceUpperA n y K_sieve c_cell b_cell v' u' h - sliceRelaxA n y c_cell b_cell v' u' h) +
          2 * ((∑ z ∈ Finset.Icc c_cell b_cell, sliceUpperB n y K_sieve v' u' z h) -
            (∑ z ∈ Finset.Icc c_cell b_cell, sliceRelaxB n y v' u' z h)) -
          (sliceUpperC n y K_sieve v' u' h - sliceRelaxC n y v' u' h) := by ring
    rw [hcomb]
    refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have hVcard : (V_sub.card : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hV).trans_eq (Finset.card_range (n + 1))
  have hUcard : (U_sub.card : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hU).trans_eq (Finset.card_range (n + 1))
  calc
    ‖∑ v' ∈ V_sub, ∑ u' ∈ U_sub, _‖
      ≤ ∑ v' ∈ V_sub, ‖∑ u' ∈ U_sub, _‖ := norm_sum_le _ _
    _ ≤ ∑ v' ∈ V_sub, ∑ u' ∈ U_sub, ‖_‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ _v' ∈ V_sub, ∑ _u' ∈ U_sub, (41 * E_tail) :=
        Finset.sum_le_sum fun v' hv' => Finset.sum_le_sum fun u' hu' => hslice v' hv' u' hu'
    _ = (V_sub.card : ℝ) * ((U_sub.card : ℝ) * (41 * E_tail)) := by simp
    _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * (41 * E_tail)) :=
        mul_le_mul hVcard (mul_le_mul_of_nonneg_right hUcard (by positivity))
          (by positivity) (by positivity)
    _ = 41 * ((n : ℝ) + 1) ^ 2 * E_tail := by ring

/-! ## Section 2: 2-Way Subset Expansion, `G₁` Cancellation, and Shifted Dispersion Bound -/

omit [Fintype K] in
theorem prod_bad2Way_eq_sum_validWSets {L : Finset K[X]} (h M_mult U_val : K[X]) :
    (if ∀ P ∈ L, bad2Way h M_mult U_val P then (1 : ℂ) else 0) =
      ∑ W_set ∈ validWSets h L,
        if (∀ P ∈ W_set, P ∣ U_val) ∧ (∀ P ∈ L \ W_set, P ∣ M_mult * U_val - h) then
          (1 : ℂ)
        else 0 := by
  let f : K[X] → ℂ := fun P => if P ∣ U_val then 1 else 0
  let g : K[X] → ℂ := fun P => if ¬ P ∣ h ∧ P ∣ M_mult * U_val - h then 1 else 0
  have hpt : ∀ P : K[X], (if bad2Way h M_mult U_val P then (1 : ℂ) else 0) = f P + g P := by
    intro P
    dsimp only [f, g]
    unfold bad2Way
    by_cases h1 : P ∣ U_val
    · have hnot2 : ¬ (¬ P ∣ h ∧ P ∣ M_mult * U_val - h) := by
        rintro ⟨hnh, hsub⟩
        apply hnh
        have heq : h = M_mult * U_val - (M_mult * U_val - h) := by ring
        rw [heq]
        exact dvd_sub (dvd_mul_of_dvd_right h1 M_mult) hsub
      have hor : P ∣ U_val ∨ (¬ P ∣ h ∧ P ∣ M_mult * U_val - h) := Or.inl h1
      rw [ite_eq_left hor, ite_eq_left h1, ite_eq_right hnot2, add_zero]
    · by_cases h2 : ¬ P ∣ h ∧ P ∣ M_mult * U_val - h
      · have hor : P ∣ U_val ∨ (¬ P ∣ h ∧ P ∣ M_mult * U_val - h) := Or.inr h2
        rw [ite_eq_left hor, ite_eq_right h1, ite_eq_left h2, zero_add]
      · have hnor : ¬ (P ∣ U_val ∨ (¬ P ∣ h ∧ P ∣ M_mult * U_val - h)) := by tauto
        rw [ite_eq_right hnor, ite_eq_right h1, ite_eq_right h2, add_zero]
  have hLHS :
      (if ∀ P ∈ L, bad2Way h M_mult U_val P then (1 : ℂ) else 0) = ∏ P ∈ L, (f P + g P) := by
    simp_rw [← hpt]
    by_cases hall : ∀ P ∈ L, bad2Way h M_mult U_val P
    · rw [ite_eq_left hall]; exact (Finset.prod_eq_one fun P hP => ite_eq_left (hall P hP)).symm
    · rw [ite_eq_right hall]; push Not at hall; obtain ⟨P, hPL, hnot⟩ := hall
      exact (Finset.prod_eq_zero hPL (ite_eq_right hnot)).symm
  rw [hLHS, Finset.prod_add]
  unfold validWSets
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun W_set _ => ?_
  have hf_prod : (∏ P ∈ W_set, f P) = if ∀ P ∈ W_set, P ∣ U_val then 1 else 0 := by
    dsimp only [f]
    by_cases h1 : ∀ P ∈ W_set, P ∣ U_val
    · rw [ite_eq_left h1]; exact Finset.prod_eq_one fun P hP => ite_eq_left (h1 P hP)
    · rw [ite_eq_right h1]; push Not at h1; obtain ⟨P, hPW, hn⟩ := h1
      exact Finset.prod_eq_zero hPW (ite_eq_right hn)
  have hg_prod : (∏ P ∈ L \ W_set, g P) =
      if (∀ P ∈ L \ W_set, ¬ P ∣ h) ∧ (∀ P ∈ L \ W_set, P ∣ M_mult * U_val - h) then 1 else 0 := by
    dsimp only [g]
    by_cases h2 : (∀ P ∈ L \ W_set, ¬ P ∣ h) ∧ (∀ P ∈ L \ W_set, P ∣ M_mult * U_val - h)
    · rw [ite_eq_left h2]; exact Finset.prod_eq_one fun P hP => ite_eq_left ⟨h2.1 P hP, h2.2 P hP⟩
    · rw [ite_eq_right h2]
      have hex : ∃ P ∈ L \ W_set, ¬ (¬ P ∣ h ∧ P ∣ M_mult * U_val - h) := by
        by_contra hall; push Not at hall
        exact h2 ⟨fun P hP => (hall P hP).1, fun P hP => (hall P hP).2⟩
      obtain ⟨P, hPLW, hn⟩ := hex
      exact Finset.prod_eq_zero hPLW (ite_eq_right hn)
  rw [hf_prod, hg_prod]
  by_cases hc : ∀ P ∈ L \ W_set, ¬ P ∣ h
  · rw [ite_eq_left hc]
    by_cases h1 : ∀ P ∈ W_set, P ∣ U_val
    · by_cases h2 : ∀ P ∈ L \ W_set, P ∣ M_mult * U_val - h
      · rw [ite_eq_left h1, ite_eq_left ⟨hc, h2⟩, ite_eq_left ⟨h1, h2⟩, mul_one]
      · rw [ite_eq_left h1, ite_eq_right (fun h => h2 h.2), ite_eq_right (fun h => h2 h.2), mul_zero]
    · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 h.1)]
  · have hnot_c :
        ¬ ((∀ P ∈ L \ W_set, ¬ P ∣ h) ∧ (∀ P ∈ L \ W_set, P ∣ M_mult * U_val - h)) :=
      fun h' => hc h'.1
    rw [ite_eq_right hnot_c, ite_eq_right hc, mul_zero]

theorem validWSets_sum_inv_pow {L : Finset K[X]} (hmon : ∀ P ∈ L, P.Monic) (h : K[X]) :
    (∑ _W_set ∈ validWSets h L, (((Fintype.card K : ℂ) ^ (∏ P ∈ L, P).natDegree)⁻¹)) =
      ((∏ P ∈ L, u2Way K h P : ℝ) : ℂ) := by
  have hcard : ((validWSets h L).card : ℝ) = ∏ P ∈ L, (if P ∣ h then (1 : ℝ) else 2) := by
    have h1 : ∀ P : K[X], (if P ∣ h then (1 : ℝ) else 2) = (1 : ℝ) + (if ¬ P ∣ h then 1 else 0) :=
      fun P => by by_cases hp : P ∣ h <;> simp [hp]; norm_num
    simp_rw [h1]
    rw [Finset.prod_add]
    unfold validWSets
    have h2 : ((L.powerset.filter (fun W_set => ∀ P ∈ L \ W_set, ¬ P ∣ h)).card : ℝ) =
        ∑ W_set ∈ L.powerset, if ∀ P ∈ L \ W_set, ¬ P ∣ h then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h2]
    refine Finset.sum_congr rfl fun W_set _ => ?_
    rw [Finset.prod_const_one, one_mul]
    by_cases hc : ∀ P ∈ L \ W_set, ¬ P ∣ h
    · rw [ite_eq_left hc]; exact (Finset.prod_eq_one fun P hP => ite_eq_left (hc P hP)).symm
    · rw [ite_eq_right hc]; push Not at hc; obtain ⟨P, hP, hPh⟩ := hc
      exact (Finset.prod_eq_zero hP (ite_eq_right (not_not.mpr hPh))).symm
  have hdeg : (∏ P ∈ L, P).natDegree = ∑ P ∈ L, P.natDegree :=
    Polynomial.natDegree_prod_of_monic _ _ hmon
  have hreal :
      ((validWSets h L).card : ℝ) * (((Fintype.card K : ℝ) ^ (∏ P ∈ L, P).natDegree)⁻¹) =
        ∏ P ∈ L, u2Way K h P := by
    rw [hcard, hdeg, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P _ => ?_
    unfold u2Way
    rw [div_eq_mul_inv]
  rw [Finset.sum_const, nsmul_eq_mul, ← hreal]
  push_cast
  rfl

theorem card_validWSets_le (hq : 3 ≤ Fintype.card K) {y : ℕ} {L : Finset K[X]}
    (hL : L ⊆ smallPrimes (F := K) y) (h : K[X]) :
    ((validWSets h L).card : ℝ) ≤ (Fintype.card K : ℝ) ^ (∏ P ∈ L, P).natDegree := by
  have hmon : ∀ P ∈ L, P.Monic := fun P hP => (mem_smallPrimes.mp (hL hP)).1
  have hpos : ∀ P ∈ L, 1 ≤ P.natDegree := fun P hP =>
    (mem_smallPrimes.mp (hL hP)).2.1.natDegree_pos
  have hdeg : L.card ≤ (∏ P ∈ L, P).natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
    calc L.card = ∑ _P ∈ L, 1 := by simp
      _ ≤ ∑ P ∈ L, P.natDegree := Finset.sum_le_sum hpos
  have h1 : (validWSets h L).card ≤ 2 ^ L.card :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_powerset L)
  have h2 : 2 ^ L.card ≤ (Fintype.card K) ^ (∏ P ∈ L, P).natDegree :=
    (Nat.pow_le_pow_left (by omega : 2 ≤ Fintype.card K) L.card).trans
      (Nat.pow_le_pow_right (by omega) hdeg)
  exact_mod_cast h1.trans h2

theorem sum_M_dvd_eq {m : ℕ} {D : K[X]} (hDm : D.Monic) (hDd : D.natDegree ≤ m)
    (f : K[X] → ℂ) :
    (∑ B : OddTwin.M K m, if D ∣ B.val then f B.val else 0) =
      ∑ B'' : OddTwin.M K (m - D.natDegree), f (D * B''.val) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun B hB => ⟨B.val / D, by
      have hd := (mem_filter.mp hB).2
      have hmul := EuclideanDomain.mul_div_cancel' hDm.ne_zero hd
      have hlc : (D * (B.val / D)).leadingCoeff = 1 := by rw [hmul]; exact B.2.1.leadingCoeff
      rw [Polynomial.leadingCoeff_mul, hDm.leadingCoeff, one_mul] at hlc
      have hne : B.val / D ≠ 0 := fun hz => B.2.1.ne_zero (by rw [← hmul, hz, mul_zero])
      have hdeg := congrArg Polynomial.natDegree hmul
      rw [Polynomial.natDegree_mul hDm.ne_zero hne, B.2.2] at hdeg
      exact ⟨hlc, by omega⟩⟩)
    (fun B'' _ => ⟨D * B''.val, hDm.mul B''.2.1,
      by rw [hDm.natDegree_mul B''.2.1, B''.2.2]; omega⟩)
    (fun _ _ => mem_univ _)
    (fun B'' _ => mem_filter.mpr ⟨mem_univ _, dvd_mul_right D B''.val⟩)
    (fun B hB => Subtype.ext (EuclideanDomain.mul_div_cancel' hDm.ne_zero (mem_filter.mp hB).2))
    (fun B'' _ => Subtype.ext (mul_left_cancel₀ hDm.ne_zero
      (EuclideanDomain.mul_div_cancel' hDm.ne_zero (dvd_mul_right D B''.val))))
    fun B hB => by
      dsimp only
      rw [EuclideanDomain.mul_div_cancel' hDm.ne_zero (mem_filter.mp hB).2]

theorem prod_smallPrimes_subset_props {y : ℕ} {S : Finset K[X]}
    (hS : S ⊆ smallPrimes (F := K) y) :
    (∏ P ∈ S, P).Monic ∧
      (∀ A : K[X], (∀ P ∈ S, P ∣ A) ↔ (∏ P ∈ S, P) ∣ A) ∧
      (∀ A : K[X], (∀ P ∈ S, ¬ P ∣ A) → IsCoprime (∏ P ∈ S, P) A) := by
  have hmon : (∏ P ∈ S, P).Monic :=
    monic_prod_of_monic _ _ fun P hP => (mem_smallPrimes.mp (hS hP)).1
  refine ⟨hmon, fun A => ⟨fun hall => ?_, fun hd P hP => (Finset.dvd_prod_of_mem _ hP).trans hd⟩,
    fun A hno => IsCoprime.prod_left fun P hP =>
      (mem_smallPrimes.mp (hS hP)).2.1.coprime_iff_not_dvd.mpr (hno P hP)⟩
  have hcop : (S : Set K[X]).Pairwise IsCoprime := fun P hP Q hQ hne => by
    have hPi := (mem_smallPrimes.mp (hS hP)).2.1
    have hQi := (mem_smallPrimes.mp (hS hQ)).2.1
    exact hPi.coprime_iff_not_dvd.mpr fun hd =>
      hne (Polynomial.eq_of_monic_of_associated
        (mem_smallPrimes.mp (hS hP)).1 (mem_smallPrimes.mp (hS hQ)).1
        (hPi.associated_of_dvd hQi hd))
  exact Finset.prod_dvd_of_coprime hcop hall

omit [Fintype K] in
theorem isCoprime_div_of_mul_eq {G h₁ h Q : K[X]} (hmul : G * h₁ = h) (hcop : IsCoprime h Q) :
    IsCoprime h₁ Q := by
  rw [← hmul] at hcop
  exact hcop.of_mul_left_right

theorem polyGWT_props {y : ℕ} {L W_set : Finset K[X]} {h : K[X]}
    (hL : L ⊆ smallPrimes (F := K) y) (hW : W_set ∈ validWSets h L) :
    let G₁ := polyG1 h W_set
    let W' := polyW' h W_set
    let T := polyT L W_set
    let h₁ := h / G₁
    G₁.Monic ∧ W'.Monic ∧ T.Monic ∧
      G₁ * W' = (∏ P ∈ W_set, P) ∧
      G₁.natDegree + W'.natDegree + T.natDegree = (∏ P ∈ L, P).natDegree ∧
      G₁ ∣ h ∧ G₁ * h₁ = h ∧
      IsCoprime h W' ∧ IsCoprime h₁ W' ∧
      IsCoprime h T ∧ IsCoprime h₁ T ∧
      IsCoprime W' T := by
  obtain ⟨hWL_p, hLW_nh⟩ := mem_filter.mp hW
  have hWL : W_set ⊆ L := mem_powerset.mp hWL_p
  have hWs : W_set ⊆ smallPrimes (F := K) y := hWL.trans hL
  have hG1s : W_set.filter (fun P => P ∣ h) ⊆ smallPrimes (F := K) y :=
    (Finset.filter_subset _ _).trans hWs
  have hW's : W_set.filter (fun P => ¬ P ∣ h) ⊆ smallPrimes (F := K) y :=
    (Finset.filter_subset _ _).trans hWs
  have hTs : L \ W_set ⊆ smallPrimes (F := K) y := sdiff_subset.trans hL
  obtain ⟨hG1m, hG1dvd, _⟩ := prod_smallPrimes_subset_props hG1s
  obtain ⟨hW'm, _, hW'cop⟩ := prod_smallPrimes_subset_props hW's
  obtain ⟨hTm, _, hTcop⟩ := prod_smallPrimes_subset_props hTs
  have hG1m' : (polyG1 h W_set).Monic := hG1m
  have hW'm' : (polyW' h W_set).Monic := hW'm
  have hTm' : (polyT L W_set).Monic := hTm
  have hGW_eq : polyG1 h W_set * polyW' h W_set = ∏ P ∈ W_set, P := by
    unfold polyG1 polyW'
    exact Finset.prod_filter_mul_prod_filter_not W_set (fun P => P ∣ h) id
  have hGWT_eq : (polyG1 h W_set * polyW' h W_set) * polyT L W_set = ∏ P ∈ L, P := by
    rw [hGW_eq]
    unfold polyT
    rw [mul_comm, Finset.prod_sdiff hWL]
  have hdeg :
      (polyG1 h W_set).natDegree + (polyW' h W_set).natDegree + (polyT L W_set).natDegree =
        (∏ P ∈ L, P).natDegree := by
    rw [← hGWT_eq, (hG1m'.mul hW'm').natDegree_mul hTm', hG1m'.natDegree_mul hW'm']
  have hG1_dvd_h : polyG1 h W_set ∣ h :=
    (hG1dvd h).mp fun P hP => (mem_filter.mp hP).2
  have hmul_h1 : polyG1 h W_set * (h / polyG1 h W_set) = h :=
    EuclideanDomain.mul_div_cancel' hG1m.ne_zero hG1_dvd_h
  have hhW' : IsCoprime h (polyW' h W_set) :=
    (hW'cop h fun P hP => (mem_filter.mp hP).2).symm
  have hh1W' : IsCoprime (h / polyG1 h W_set) (polyW' h W_set) :=
    isCoprime_div_of_mul_eq hmul_h1 hhW'
  have hhT : IsCoprime h (polyT L W_set) :=
    (hTcop h hLW_nh).symm
  have hh1T : IsCoprime (h / polyG1 h W_set) (polyT L W_set) :=
    isCoprime_div_of_mul_eq hmul_h1 hhT
  have hW'T : IsCoprime (polyW' h W_set) (polyT L W_set) := by
    refine hW'cop (polyT L W_set) fun P hP hd => ?_
    have hPi := (mem_smallPrimes.mp (hW's hP)).2.1
    have hPm := (mem_smallPrimes.mp (hW's hP)).1
    have hPp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
    obtain ⟨Q, hQ, hPQ⟩ := Prime.exists_mem_finset_dvd hPp hd
    have heq := Polynomial.eq_of_monic_of_associated hPm
      (mem_smallPrimes.mp (hTs hQ)).1
      (hPi.associated_of_dvd (mem_smallPrimes.mp (hTs hQ)).2.1 hPQ)
    exact (mem_sdiff.mp hQ).2 (heq ▸ (mem_filter.mp hP).1)
  exact ⟨hG1m, hW'm, hTm, hGW_eq, hdeg, hG1_dvd_h, hmul_h1, hhW', hh1W', hhT, hh1T, hW'T⟩

theorem large_eq_shifted_large {n u' y c_cell : ℕ} {L W_set : Finset K[X]} {h : K[X]}
    (hyc : y < c_cell) (hL : L ⊆ smallPrimes (F := K) y) (hW : W_set ∈ validWSets h L)
    (hg1_u : (polyG1 h W_set).natDegree ≤ u') (hu'n : u' ≤ n) :
    large h n u' c_cell =
      large ((h / polyG1 h W_set) * polyW' h W_set)
        (n - (polyG1 h W_set).natDegree) (u' - (polyG1 h W_set).natDegree) c_cell := by
  have hWs : W_set ⊆ smallPrimes (F := K) y :=
    (mem_powerset.mp (mem_filter.mp hW).1).trans hL
  obtain ⟨_, _, hG1cop⟩ :=
    prod_smallPrimes_subset_props ((Finset.filter_subset _ _).trans hWs :
      W_set.filter (fun P => P ∣ h) ⊆ smallPrimes (F := K) y)
  obtain ⟨_, _, hW'cop⟩ :=
    prod_smallPrimes_subset_props ((Finset.filter_subset _ _).trans hWs :
      W_set.filter (fun P => ¬ P ∣ h) ⊆ smallPrimes (F := K) y)
  have hmul := (polyGWT_props hL hW).2.2.2.2.2.2.1
  have hsub_eq : n - (polyG1 h W_set).natDegree - (u' - (polyG1 h W_set).natDegree) = n - u' := by
    omega
  unfold large
  rw [hsub_eq]
  ext B
  simp only [mem_filter]
  constructor
  · rintro ⟨hBM, hsq, hcop, hsh⟩
    have hBm := (mem_dswM_iff.mp hBM).1
    have hBW' : IsCoprime B (polyW' h W_set) :=
      (hW'cop B fun P hP => not_dvd_of_shape_ge hBm hsh
        (mem_smallPrimes.mp (hWs (mem_filter.mp hP).1)).1
        (mem_smallPrimes.mp (hWs (mem_filter.mp hP).1)).2.1
        (by have := (mem_smallPrimes.mp (hWs (mem_filter.mp hP).1)).2.2; omega)).symm
    have hBh1 : IsCoprime B (h / polyG1 h W_set) := (hmul ▸ hcop).of_mul_right_right
    exact ⟨hBM, hsq, hBh1.mul_right hBW', hsh⟩
  · rintro ⟨hBM, hsq, hcop, hsh⟩
    have hBm := (mem_dswM_iff.mp hBM).1
    have hBG1 : IsCoprime B (polyG1 h W_set) :=
      (hG1cop B fun P hP => not_dvd_of_shape_ge hBm hsh
        (mem_smallPrimes.mp (hWs (mem_filter.mp hP).1)).1
        (mem_smallPrimes.mp (hWs (mem_filter.mp hP).1)).2.1
        (by have := (mem_smallPrimes.mp (hWs (mem_filter.mp hP).1)).2.2; omega)).symm
    have hBh1 : IsCoprime B (h / polyG1 h W_set) := hcop.of_mul_right_left
    exact ⟨hBM, hsq, hmul ▸ (hBG1.mul_right hBh1), hsh⟩

theorem smallPrimesAt_eq_shifted {y z : ℕ} {L W_set : Finset K[X]} {h : K[X]}
    (hyz : y < z) (hL : L ⊆ smallPrimes (F := K) y) (hW : W_set ∈ validWSets h L) :
    smallPrimesAt h z = smallPrimesAt (h / polyG1 h W_set) z := by
  have hWs : W_set ⊆ smallPrimes (F := K) y :=
    (mem_powerset.mp (mem_filter.mp hW).1).trans hL
  obtain ⟨_, _, hG1cop⟩ :=
    prod_smallPrimes_subset_props ((Finset.filter_subset _ _).trans hWs :
      W_set.filter (fun P => P ∣ h) ⊆ smallPrimes (F := K) y)
  have hmul := (polyGWT_props hL hW).2.2.2.2.2.2.1
  unfold smallPrimesAt
  ext P_star
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hPi, hcop⟩
    exact ⟨hPi, (hmul ▸ hcop).of_mul_right_right⟩
  · rintro ⟨hPi, hcop⟩
    have hPG1 : IsCoprime P_star.val (polyG1 h W_set) := by
      refine (hG1cop P_star.val fun P hP hd => ?_).symm
      obtain ⟨hPm, hQi, hPle⟩ := mem_smallPrimes.mp (hWs (mem_filter.mp hP).1)
      have heq := Polynomial.eq_of_monic_of_associated hPm P_star.2.1
        (hQi.associated_of_dvd hPi hd)
      have hd_eq : P.natDegree = z := heq ▸ P_star.2.2
      omega
    exact ⟨hPi, hmul ▸ (hPG1.mul_right hcop)⟩

set_option maxHeartbeats 2000000 in
theorem sliceUpperC_eq_sliceModelC {n y K_sieve D_max v' u' : ℕ} {h : K[X]}
    (hDmax : Fintype.card K + (4 * K_sieve + 6) * y ≤ D_max)
    (hD_c0 : D_max ≤ n - u') (huD_v : u' + D_max ≤ v') (hv'n : v' ≤ n) :
    sliceUpperC n y K_sieve v' u' h = sliceModelC n y K_sieve v' u' h := by
  unfold sliceUpperC sliceModelC S_upper_val
  simp_rw [eventUpperInd_expand_eq, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]
  -- Swap `L ∈ validUpperSubsets` and `W_set ∈ validWSets h L` outside `(A₀, J, B)`!
  have hLHS :
      (∑ A₀ ∈ A0Good K (n - v') y h, ∑ J ∈ A0Good K u' y h, ∑ B : OddTwin.M K (n - u'),
          if A₀.val ∣ J.val * B.val - h then
            (∑ x ∈ validUpperSubsets K y K_sieve,
              (-1 : ℂ) ^ x.card * ↑(if ∀ P ∈ x, bad2Way h J.val B.val P then (1 : ℝ) else 0)) *
              (OddTwin.moebius K A₀.val : ℂ)
          else 0) =
        ∑ L ∈ validUpperSubsets K y K_sieve, (-1 : ℂ) ^ L.card *
          ∑ W_set ∈ validWSets h L,
            ∑ J ∈ A0Good K u' y h, ∑ A₀ ∈ A0Good K (n - v') y h,
              (OddTwin.moebius K A₀.val : ℂ) *
                ∑ B : OddTwin.M K (n - u'),
                  if (∀ P ∈ W_set, P ∣ B.val) ∧
                      (A₀.val ∣ J.val * B.val - h ∧ ∀ P ∈ L \ W_set, P ∣ J.val * B.val - h) then
                    (1 : ℂ) else 0 := by
    have h1 : ∀ (A₀ : OddTwin.M K (n - v')) (J : OddTwin.M K u') (B : OddTwin.M K (n - u')),
        (if A₀.val ∣ J.val * B.val - h then
          (∑ L ∈ validUpperSubsets K y K_sieve,
            (-1 : ℂ) ^ L.card * ↑(if ∀ P ∈ L, bad2Way h J.val B.val P then (1 : ℝ) else 0)) *
            (OddTwin.moebius K A₀.val : ℂ)
        else 0) =
        ∑ L ∈ validUpperSubsets K y K_sieve, (-1 : ℂ) ^ L.card *
          ∑ W_set ∈ validWSets h L,
            (OddTwin.moebius K A₀.val : ℂ) *
              if (∀ P ∈ W_set, P ∣ B.val) ∧
                  (A₀.val ∣ J.val * B.val - h ∧ ∀ P ∈ L \ W_set, P ∣ J.val * B.val - h) then
                (1 : ℂ) else 0 := by
      intro A₀ J B
      have hcast : ∀ L : Finset K[X],
          ((if ∀ P ∈ L, bad2Way h J.val B.val P then (1 : ℝ) else 0 : ℝ) : ℂ) =
            if ∀ P ∈ L, bad2Way h J.val B.val P then (1 : ℂ) else 0 := fun L => by
        by_cases hc : ∀ P ∈ L, bad2Way h J.val B.val P
        · rw [ite_eq_left hc, ite_eq_left hc, Complex.ofReal_one]
        · rw [ite_eq_right hc, ite_eq_right hc, Complex.ofReal_zero]
      simp_rw [hcast, prod_bad2Way_eq_sum_validWSets h J.val B.val]
      by_cases hAd : A₀.val ∣ J.val * B.val - h
      · rw [ite_eq_left hAd, Finset.sum_mul]
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [mul_assoc, Finset.sum_mul]
        refine congrArg ((-1 : ℂ) ^ L.card * ·) (Finset.sum_congr rfl fun W_set _ => ?_)
        by_cases h1 : ∀ P ∈ W_set, P ∣ B.val
        · by_cases h2 : ∀ P ∈ L \ W_set, P ∣ J.val * B.val - h
          · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, hAd, h2⟩, mul_one, one_mul]
          · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right (fun h => h2 h.2.2), mul_zero, zero_mul]
        · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h1 h.1), mul_zero, zero_mul]
      · rw [ite_eq_right hAd]
        symm
        refine Finset.sum_eq_zero fun L _ => mul_eq_zero_of_right _
          (Finset.sum_eq_zero fun W_set _ => mul_eq_zero_of_right _ (ite_eq_right (by tauto)))
    simp_rw [h1]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := validUpperSubsets K y K_sieve)]
    simp_rw [Finset.sum_comm (s := A0Good K u' y h) (t := validUpperSubsets K y K_sieve)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ => ?_
    simp_rw [← Finset.mul_sum]
    refine congrArg ((-1 : ℂ) ^ L.card * ·) ?_
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := validWSets h L)]
    simp_rw [Finset.sum_comm (s := A0Good K u' y h) (t := validWSets h L)]
    simp_rw [Finset.mul_sum (s := validWSets h L)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W_set _ => ?_
    simp_rw [Finset.mul_sum (s := A0Good K u' y h)]
    rw [Finset.sum_comm]
  rw [hLHS]
  -- Evaluate the inner `B`-sum via `sum_M_dvd_eq` + `CompleteCount.complete`!
  have hinner : ∀ L ∈ validUpperSubsets K y K_sieve, ∀ W_set ∈ validWSets h L,
      ∀ J ∈ A0Good K u' y h, ∀ A₀ ∈ A0Good K (n - v') y h,
        (∑ B : OddTwin.M K (n - u'),
            if (∀ P ∈ W_set, P ∣ B.val) ∧
                (A₀.val ∣ J.val * B.val - h ∧ ∀ P ∈ L \ W_set, P ∣ J.val * B.val - h) then
              (1 : ℂ) else 0) =
          (if IsCoprime A₀.val J.val then (1 : ℂ) else 0) *
            ((Fintype.card K : ℂ) ^ (v' - u')) *
              (((Fintype.card K : ℂ) ^ (∏ P ∈ L, P).natDegree)⁻¹) := by
    intro L hL W_set hW J hJ A₀ hA₀
    have hLs : L ⊆ smallPrimes (F := K) y := (mem_validUpperSubsets.mp hL).1
    have hLdeg : (∏ P ∈ L, P).natDegree ≤ D_max :=
      (validUpperSubsets_natDegree_le hL).trans hDmax
    have hWs : W_set ⊆ smallPrimes (F := K) y :=
      (mem_powerset.mp (mem_filter.mp hW).1).trans hLs
    have hTs : L \ W_set ⊆ smallPrimes (F := K) y := sdiff_subset.trans hLs
    obtain ⟨hG1m, hW'm, hTm, hGW_eq, hdeg_tot, _, hmul_h1, _, hh1W', hhT, hh1T, hW'T⟩ :=
      polyGWT_props hLs hW
    set G₁ := polyG1 h W_set
    set W' := polyW' h W_set
    set T := polyT L W_set
    set h₁ := h / G₁
    obtain ⟨_, hWdvd, hWcop⟩ := prod_smallPrimes_subset_props hWs
    obtain ⟨_, hTdvd, hTcop⟩ := prod_smallPrimes_subset_props hTs
    have hTA₀ : IsCoprime T A₀.val := hTcop A₀.val fun P hP => (mem_filter.mp hA₀).2.2.1 P (hTs hP)
    have hW_A₀ : IsCoprime (G₁ * W') A₀.val :=
      hGW_eq.symm ▸ hWcop A₀.val fun P hP => (mem_filter.mp hA₀).2.2.1 P (hWs hP)
    have hW'A₀' : IsCoprime W' A₀.val := hW_A₀.of_mul_left_right
    have hTJ : IsCoprime T J.val := hTcop J.val fun P hP => (mem_filter.mp hJ).2.2.1 P (hTs hP)
    have hA₀h : IsCoprime A₀.val h := (mem_filter.mp hA₀).2.2.2
    have hTA₀_h : IsCoprime (T * A₀.val) (G₁ * h₁) := hmul_h1.symm ▸ (hhT.symm.mul_left hA₀h)
    have hh1_TA₀ : IsCoprime h₁ (T * A₀.val) := hh1T.mul_right (hmul_h1 ▸ hA₀h).of_mul_right_right.symm
    have hB_iff : ∀ B : OddTwin.M K (n - u'),
        ((∀ P ∈ W_set, P ∣ B.val) ∧
          (A₀.val ∣ J.val * B.val - h ∧ ∀ P ∈ L \ W_set, P ∣ J.val * B.val - h)) ↔
        ((G₁ * W') ∣ B.val ∧ (T * A₀.val) ∣ J.val * B.val - h) := fun B => by
      rw [hWdvd B.val, ← hGW_eq, hTdvd (J.val * B.val - h)]
      change _ ∧ (A₀.val ∣ _ ∧ T ∣ _) ↔ _
      exact and_congr_right fun _ =>
        ⟨fun ⟨h1, h2⟩ => hTA₀.mul_dvd h2 h1,
         fun hd => ⟨(dvd_mul_left A₀.val T).trans hd, (dvd_mul_right T A₀.val).trans hd⟩⟩
    have hrw_B :
        (∑ B : OddTwin.M K (n - u'),
            if (∀ P ∈ W_set, P ∣ B.val) ∧
                (A₀.val ∣ J.val * B.val - h ∧ ∀ P ∈ L \ W_set, P ∣ J.val * B.val - h) then
              (1 : ℂ) else 0) =
          ∑ B : OddTwin.M K (n - u'),
            if (G₁ * W') ∣ B.val then
              (if (T * A₀.val) ∣ J.val * B.val - h then (1 : ℂ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases h1 : (G₁ * W') ∣ B.val
      · by_cases h2 : (T * A₀.val) ∣ J.val * B.val - h
        · rw [ite_eq_left ((hB_iff B).mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
        · rw [ite_eq_right (fun hc => h2 ((hB_iff B).mp hc).2), ite_eq_left h1, ite_eq_right h2]
      · rw [ite_eq_right (fun hc => h1 ((hB_iff B).mp hc).1), ite_eq_right h1]
    have hGW_deg : (G₁ * W').natDegree ≤ n - u' := by
      rw [hG1m.natDegree_mul hW'm]; omega
    rw [hrw_B, sum_M_dvd_eq (hG1m.mul hW'm) hGW_deg
      (fun P => if T * A₀.val ∣ J.val * P - h then (1 : ℂ) else 0)]
    have hcancel : ∀ B'' : OddTwin.M K (n - u' - (G₁ * W').natDegree),
        ((T * A₀.val) ∣ J.val * ((G₁ * W') * B''.val) - h) ↔
          ((T * A₀.val) ∣ (W' * J.val) * B''.val - h₁) := fun B'' => by
      have heq : J.val * ((G₁ * W') * B''.val) - h = G₁ * ((W' * J.val) * B''.val) - G₁ * h₁ := by
        rw [hmul_h1]; ring
      rw [heq]
      exact cancel_common_congr hTA₀_h
    simp_rw [hcancel]
    change countAt (n - u' - (G₁ * W').natDegree) (T * A₀.val) (W' * J.val) h₁ = _
    have hQ_deg : (T * A₀.val).natDegree ≤ n - u' - (G₁ * W').natDegree := by
      rw [hTm.natDegree_mul A₀.2.1, A₀.2.2, hG1m.natDegree_mul hW'm]
      omega
    rw [complete (hTm.mul A₀.2.1) hQ_deg hh1_TA₀]
    have hcop_iff : IsCoprime (W' * J.val) (T * A₀.val) ↔ IsCoprime A₀.val J.val := by
      rw [IsCoprime.mul_left_iff, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff]
      exact ⟨fun ⟨_, h2⟩ => h2.2.symm, fun hAJ => ⟨⟨hW'T, hW'A₀'⟩, ⟨hTJ.symm, hAJ.symm⟩⟩⟩
    have hexp_eq :
        ((Fintype.card K : ℂ) ^ (n - u' - (G₁ * W').natDegree - (T * A₀.val).natDegree)) =
          ((Fintype.card K : ℂ) ^ (v' - u')) * (((Fintype.card K : ℂ) ^ (∏ P ∈ L, P).natDegree)⁻¹) := by
      have hq_ne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hpow_ne : (Fintype.card K : ℂ) ^ (∏ P ∈ L, P).natDegree ≠ 0 := pow_ne_zero _ hq_ne
      rw [eq_mul_inv_iff_mul_eq₀ hpow_ne, ← pow_add]
      congr 1
      rw [hG1m.natDegree_mul hW'm, hTm.natDegree_mul A₀.2.1, A₀.2.2, ← hdeg_tot]
      omega
    by_cases hAJ : IsCoprime A₀.val J.val
    · rw [ite_eq_left (hcop_iff.mpr hAJ), ite_eq_left hAJ, one_mul, hexp_eq]
    · rw [ite_eq_right (mt hcop_iff.mp hAJ), ite_eq_right hAJ, zero_mul, zero_mul]
  calc
    ∑ L ∈ validUpperSubsets K y K_sieve, (-1 : ℂ) ^ L.card *
        ∑ W_set ∈ validWSets h L,
          ∑ J ∈ A0Good K u' y h, ∑ A₀ ∈ A0Good K (n - v') y h,
            (OddTwin.moebius K A₀.val : ℂ) * _
      = ∑ L ∈ validUpperSubsets K y K_sieve, (-1 : ℂ) ^ L.card *
          ∑ W_set ∈ validWSets h L,
            ((((Fintype.card K : ℂ) ^ (∏ P ∈ L, P).natDegree)⁻¹) *
              (((Fintype.card K : ℂ) ^ (v' - u')) *
                ∑ J ∈ A0Good K u' y h, ∑ A₀ ∈ A0Good K (n - v') y h,
                  if IsCoprime A₀.val J.val then (OddTwin.moebius K A₀.val : ℂ) else 0)) := by
        refine Finset.sum_congr rfl fun L hL => congrArg ((-1 : ℂ) ^ L.card * ·)
          (Finset.sum_congr rfl fun W_set hW => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A₀ hA₀ => ?_
        rw [hinner L hL W_set hW J hJ A₀ hA₀]
        by_cases hAJ : IsCoprime A₀.val J.val
        · rw [ite_eq_left hAJ, ite_eq_left hAJ]; ring
        · rw [ite_eq_right hAJ, ite_eq_right hAJ]; ring
    _ = (∑ L ∈ validUpperSubsets K y K_sieve,
          (-1 : ℂ) ^ L.card * ((∏ P ∈ L, u2Way K h P : ℝ) : ℂ)) *
          ((Fintype.card K : ℂ) ^ (v' - u')) *
          ∑ J ∈ A0Good K u' y h, ∑ A₀ ∈ A0Good K (n - v') y h,
            if IsCoprime A₀.val J.val then (OddTwin.moebius K A₀.val : ℂ) else 0 := by
        rw [mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun L hL => ?_
        have hmon : ∀ P ∈ L, P.Monic := fun P hP =>
          (mem_smallPrimes.mp ((mem_validUpperSubsets.mp hL).1 hP)).1
        rw [← Finset.sum_mul, validWSets_sum_inv_pow hmon h, mul_assoc]
    _ = _ := by
        push_cast
        rfl

set_option maxHeartbeats 2500000 in
theorem sliceUpperA_sub_sliceModelA_eq {n y K_sieve D_max c_cell b_cell v' u' : ℕ} {h : K[X]}
    (hyc : y < c_cell)
    (hDmax : Fintype.card K + (4 * K_sieve + 6) * y ≤ D_max)
    (hD_u : D_max ≤ u') (hD_v : D_max ≤ v') (huv : u' + v' ≤ n) :
    let gA : OddTwin.M K (n - v') → ℂ := fun A₀ =>
      if A₀ ∈ A0Good K (n - v') y h then (OddTwin.moebius K A₀.val : ℂ) else 0
    sliceUpperA n y K_sieve c_cell b_cell v' u' h -
        sliceModelA n y K_sieve c_cell b_cell v' u' h =
      ∑ L ∈ validUpperSubsets K y K_sieve, (-1 : ℂ) ^ L.card *
        ∑ W_set ∈ validWSets h L,
          let G₁ := polyG1 h W_set
          let W' := polyW' h W_set
          let T := polyT L W_set
          let h₁ := h / G₁
          let n₁ := n - G₁.natDegree
          let u₁ := u' - G₁.natDegree
          let v₁ := v' - G₁.natDegree
          let H := resHeight n₁ u₁ v₁ W'.natDegree T.natDegree
          adjust K H (∑ B ∈ large (h₁ * W') n₁ u₁ c_cell,
            (dswMu K B - mainWeight b_cell B) *
              kernel (n - v') (u₁ - W'.natDegree) H W' T h₁ gA B) := by
  intro gA
  have hu'n : u' ≤ n := by omega
  have hv'n : v' ≤ n := by omega
  -- 1. Expand `sliceUpperA` over `L` and `W_set`!
  have hUp :
      sliceUpperA n y K_sieve c_cell b_cell v' u' h =
        ∑ L ∈ validUpperSubsets K y K_sieve, (-1 : ℂ) ^ L.card *
          ∑ W_set ∈ validWSets h L,
            ∑ B ∈ large h n u' c_cell,
              (dswMu K B - mainWeight b_cell B) *
                ∑ A₀ ∈ A0Good K (n - v') y h,
                  (OddTwin.moebius K A₀.val : ℂ) *
                    ∑ J : OddTwin.M K u',
                      if (∀ P ∈ W_set, P ∣ J.val) ∧
                          (A₀.val ∣ J.val * B - h ∧ ∀ P ∈ L \ W_set, P ∣ B * J.val - h) then
                        (1 : ℂ) else 0 := by
    unfold sliceUpperA
    simp_rw [eventUpperInd_expand_eq, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one]
    have h1 : ∀ (A₀ : OddTwin.M K (n - v')) (B : K[X]) (J : OddTwin.M K u'),
        (if A₀.val ∣ J.val * B - h then
          (∑ L ∈ validUpperSubsets K y K_sieve,
            (-1 : ℂ) ^ L.card * ↑(if ∀ P ∈ L, bad2Way h B J.val P then (1 : ℝ) else 0)) *
            (OddTwin.moebius K A₀.val : ℂ)
        else 0) =
        ∑ L ∈ validUpperSubsets K y K_sieve, (-1 : ℂ) ^ L.card *
          ∑ W_set ∈ validWSets h L,
            (OddTwin.moebius K A₀.val : ℂ) *
              if (∀ P ∈ W_set, P ∣ J.val) ∧
                  (A₀.val ∣ J.val * B - h ∧ ∀ P ∈ L \ W_set, P ∣ B * J.val - h) then
                (1 : ℂ) else 0 := by
      intro A₀ B J
      have hcast : ∀ L : Finset K[X],
          ((if ∀ P ∈ L, bad2Way h B J.val P then (1 : ℝ) else 0 : ℝ) : ℂ) =
            if ∀ P ∈ L, bad2Way h B J.val P then (1 : ℂ) else 0 := fun L => by
        by_cases hc : ∀ P ∈ L, bad2Way h B J.val P
        · rw [ite_eq_left hc, ite_eq_left hc, Complex.ofReal_one]
        · rw [ite_eq_right hc, ite_eq_right hc, Complex.ofReal_zero]
      simp_rw [hcast, prod_bad2Way_eq_sum_validWSets h B J.val]
      by_cases hAd : A₀.val ∣ J.val * B - h
      · rw [ite_eq_left hAd, Finset.sum_mul]
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [mul_assoc, Finset.sum_mul]
        refine congrArg ((-1 : ℂ) ^ L.card * ·) (Finset.sum_congr rfl fun W_set _ => ?_)
        by_cases h1 : ∀ P ∈ W_set, P ∣ J.val
        · by_cases h2 : ∀ P ∈ L \ W_set, P ∣ B * J.val - h
          · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, hAd, h2⟩, mul_one, one_mul]
          · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right (fun h => h2 h.2.2), mul_zero, zero_mul]
        · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h1 h.1), mul_zero, zero_mul]
      · rw [ite_eq_right hAd]
        symm
        refine Finset.sum_eq_zero fun L _ => mul_eq_zero_of_right _
          (Finset.sum_eq_zero fun W_set _ => mul_eq_zero_of_right _ (ite_eq_right (by tauto)))
    simp_rw [h1]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := validUpperSubsets K y K_sieve)]
    simp_rw [Finset.mul_sum (s := validUpperSubsets K y K_sieve)]
    simp_rw [Finset.sum_comm (s := large h n u' c_cell) (t := validUpperSubsets K y K_sieve)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ => ?_
    simp_rw [← Finset.mul_sum, mul_left_comm (dswMu K _ - mainWeight b_cell _) ((-1 : ℂ) ^ L.card),
      ← Finset.mul_sum]
    refine congrArg ((-1 : ℂ) ^ L.card * ·) ?_
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := validWSets h L)]
    simp_rw [Finset.mul_sum (s := validWSets h L)]
    simp_rw [Finset.sum_comm (s := large h n u' c_cell) (t := validWSets h L)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W_set _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← Finset.mul_sum]
  -- 2. Expand `sliceModelA` over `L` and `W_set` via `validWSets_sum_inv_pow`!
  have hMod :
      sliceModelA n y K_sieve c_cell b_cell v' u' h =
        ∑ L ∈ validUpperSubsets K y K_sieve, (-1 : ℂ) ^ L.card *
          ∑ _W_set ∈ validWSets h L,
            ((((Fintype.card K : ℂ) ^ (∏ P ∈ L, P).natDegree)⁻¹) *
              ((((Fintype.card K : ℂ) ^ (n - u' - v'))⁻¹) *
                ∑ B ∈ large h n u' c_cell,
                  (dswMu K B - mainWeight b_cell B) *
                    ∑ A₀ ∈ A0Good K (n - v') y h,
                      if IsCoprime A₀.val B then (OddTwin.moebius K A₀.val : ℂ) else 0)) := by
    unfold sliceModelA S_upper_val
    rw [mul_assoc, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun L hL => ?_
    have hmon : ∀ P ∈ L, P.Monic := fun P hP =>
      (mem_smallPrimes.mp ((mem_validUpperSubsets.mp hL).1 hP)).1
    rw [← Finset.sum_mul, validWSets_sum_inv_pow hmon h]
    push_cast
    ring
  rw [hUp, hMod, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun L hL => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg ((-1 : ℂ) ^ L.card * ·) (Finset.sum_congr rfl fun W_set hW => ?_)
  dsimp only
  have hLs : L ⊆ smallPrimes (F := K) y := (mem_validUpperSubsets.mp hL).1
  have hLdeg : (∏ P ∈ L, P).natDegree ≤ D_max :=
    (validUpperSubsets_natDegree_le hL).trans hDmax
  have hWs : W_set ⊆ smallPrimes (F := K) y :=
    (mem_powerset.mp (mem_filter.mp hW).1).trans hLs
  have hTs : L \ W_set ⊆ smallPrimes (F := K) y := sdiff_subset.trans hLs
  have hlarge_shift := large_eq_shifted_large (n := n) (u' := u') hyc hLs hW
  obtain ⟨hG1m, hW'm, hTm, hGW_eq, hdeg_tot, _, hmul_h1, _, _, hhT, hh1T, hW'T⟩ :=
    polyGWT_props hLs hW
  set G₁ := polyG1 h W_set
  set W' := polyW' h W_set
  set T := polyT L W_set
  set h₁ := h / G₁
  obtain ⟨_, hWdvd, hWcop⟩ := prod_smallPrimes_subset_props hWs
  obtain ⟨_, hTdvd, hTcop⟩ := prod_smallPrimes_subset_props hTs
  have hg1_u : G₁.natDegree ≤ u' := by omega
  have hg1_v : G₁.natDegree ≤ v' := by omega
  let n₁ := n - G₁.natDegree
  let u₁ := u' - G₁.natDegree
  let v₁ := v' - G₁.natDegree
  let H := resHeight n₁ u₁ v₁ W'.natDegree T.natDegree
  have hH_eq : H = (n - u' - v') + (∏ P ∈ L, P).natDegree := by
    dsimp only [H, n₁, u₁, v₁]
    unfold resHeight
    rw [← hdeg_tot]
    omega
  have hq_ne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqH_inv :
      (((Fintype.card K : ℂ) ^ (∏ P ∈ L, P).natDegree)⁻¹) *
        (((Fintype.card K : ℂ) ^ (n - u' - v'))⁻¹) =
      ((Fintype.card K : ℂ) ^ H)⁻¹ := by
    rw [hH_eq, pow_add, mul_inv_rev]
  rw [← mul_assoc (((Fintype.card K : ℂ) ^ (∏ P ∈ L, P).natDegree)⁻¹), hqH_inv,
    hlarge_shift hg1_u hu'n]
  change _ - ((Fintype.card K : ℂ) ^ H)⁻¹ * _ = adjust K H _
  unfold adjust
  rw [div_eq_inv_mul]
  -- Pull `((q : ℂ) ^ H)⁻¹` out by multiplying `((q : ℂ) ^ H)` inside `Fourth.centered`!
  have hqH_ne : (Fintype.card K : ℂ) ^ H ≠ 0 := pow_ne_zero H hq_ne
  rw [show (∑ B ∈ large (h₁ * W') n₁ u₁ c_cell,
        (dswMu K B - mainWeight b_cell B) *
          ∑ A₀ ∈ A0Good K (n - v') y h,
            (OddTwin.moebius K A₀.val : ℂ) *
              ∑ J : OddTwin.M K u',
                if (∀ P ∈ W_set, P ∣ J.val) ∧
                    (A₀.val ∣ J.val * B - h ∧ ∀ P ∈ L \ W_set, P ∣ B * J.val - h) then
                  (1 : ℂ) else 0) =
      ((Fintype.card K : ℂ) ^ H)⁻¹ *
        (((Fintype.card K : ℂ) ^ H) *
          ∑ B ∈ large (h₁ * W') n₁ u₁ c_cell,
            (dswMu K B - mainWeight b_cell B) *
              ∑ A₀ ∈ A0Good K (n - v') y h,
                (OddTwin.moebius K A₀.val : ℂ) *
                  ∑ J : OddTwin.M K u',
                    if (∀ P ∈ W_set, P ∣ J.val) ∧
                        (A₀.val ∣ J.val * B - h ∧ ∀ P ∈ L \ W_set, P ∣ B * J.val - h) then
                      (1 : ℂ) else 0) by rw [inv_mul_cancel_left₀ hqH_ne],
    ← mul_sub]
  refine congrArg (((Fintype.card K : ℂ) ^ H)⁻¹ * ·) ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [mul_left_comm ((Fintype.card K : ℂ) ^ H), ← mul_sub]
  refine congrArg ((dswMu K B - mainWeight b_cell B) * ·) ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- Match the sum over `A₀ ∈ A0Good` with `kernel` (`univ.filter (IsCoprime h₁ (T * A₀.val))`)!
  have hB_orig : B ∈ large h n u' c_cell := by
    rwa [hlarge_shift hg1_u hu'n]
  have hBm : B.Monic := (mem_dswM_iff.mp (mem_filter.mp hB_orig).1).1
  have hBT : IsCoprime B T :=
    (hTcop B fun P hP => not_dvd_of_shape_ge hBm (mem_filter.mp hB_orig).2.2.2
      (mem_smallPrimes.mp (hTs hP)).1 (mem_smallPrimes.mp (hTs hP)).2.1
      (by have := (mem_smallPrimes.mp (hTs hP)).2.2; omega)).symm
  unfold kernel
  have hkern_eq :
      (∑ A₀ ∈ (Finset.univ : Finset (OddTwin.M K (n - v'))).filter
          (fun A₀ => IsCoprime h₁ (T * A₀.val)),
        gA A₀ * Fourth.centered (u₁ - W'.natDegree) H (T * A₀.val) h₁ (B * W') 1) =
      ∑ A₀ ∈ A0Good K (n - v') y h,
        (OddTwin.moebius K A₀.val : ℂ) *
          Fourth.centered (u₁ - W'.natDegree) H (T * A₀.val) h₁ (B * W') 1 := by
    rw [Finset.sum_filter]
    have hsub : A0Good K (n - v') y h ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun A₀ hA₀ => ?_
      have hA₀h : IsCoprime A₀.val h := (mem_filter.mp hA₀).2.2.2
      have hcop1 : IsCoprime h₁ (T * A₀.val) :=
        hh1T.mul_right (hmul_h1 ▸ hA₀h).of_mul_right_right.symm
      rw [ite_eq_left hcop1]
      dsimp only [gA]
      rw [ite_eq_left hA₀]
    · intro A₀ _ hnot
      dsimp only [gA]
      rw [ite_eq_right hnot, zero_mul, ite_self]
  rw [hkern_eq]
  refine Finset.sum_congr rfl fun A₀ hA₀ => ?_
  have hTA₀ : IsCoprime T A₀.val := hTcop A₀.val fun P hP => (mem_filter.mp hA₀).2.2.1 P (hTs hP)
  have hW'A₀ : IsCoprime W' A₀.val :=
    (hGW_eq.symm ▸ hWcop A₀.val fun P hP => (mem_filter.mp hA₀).2.2.1 P (hWs hP)).of_mul_left_right
  have hA₀h : IsCoprime A₀.val h := (mem_filter.mp hA₀).2.2.2
  have hTA₀_h : IsCoprime (T * A₀.val) (G₁ * h₁) := hmul_h1.symm ▸ (hhT.symm.mul_left hA₀h)
  have hJ_iff : ∀ J : OddTwin.M K u',
      ((∀ P ∈ W_set, P ∣ J.val) ∧
        (A₀.val ∣ J.val * B - h ∧ ∀ P ∈ L \ W_set, P ∣ B * J.val - h)) ↔
      ((G₁ * W') ∣ J.val ∧ (T * A₀.val) ∣ B * J.val - h) := fun J => by
    rw [hWdvd J.val, ← hGW_eq, hTdvd (B * J.val - h), mul_comm J.val B]
    change _ ∧ (A₀.val ∣ _ ∧ T ∣ _) ↔ _
    exact and_congr_right fun _ =>
      ⟨fun ⟨h1, h2⟩ => hTA₀.mul_dvd h2 h1,
       fun hd => ⟨(dvd_mul_left A₀.val T).trans hd, (dvd_mul_right T A₀.val).trans hd⟩⟩
  have hrw_J :
      (∑ J : OddTwin.M K u',
          if (∀ P ∈ W_set, P ∣ J.val) ∧
              (A₀.val ∣ J.val * B - h ∧ ∀ P ∈ L \ W_set, P ∣ B * J.val - h) then
            (1 : ℂ) else 0) =
        ∑ J : OddTwin.M K u',
          if (G₁ * W') ∣ J.val then
            (if (T * A₀.val) ∣ B * J.val - h then (1 : ℂ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h1 : (G₁ * W') ∣ J.val
    · by_cases h2 : (T * A₀.val) ∣ B * J.val - h
      · rw [ite_eq_left ((hJ_iff J).mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right (fun hc => h2 ((hJ_iff J).mp hc).2), ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right (fun hc => h1 ((hJ_iff J).mp hc).1), ite_eq_right h1]
  have hGW_u : (G₁ * W').natDegree ≤ u' := by
    rw [hG1m.natDegree_mul hW'm]; omega
  have hsub_u : u' - (G₁ * W').natDegree = u₁ - W'.natDegree := by
    rw [hG1m.natDegree_mul hW'm]; dsimp only [u₁]; omega
  rw [hrw_J, sum_M_dvd_eq (hG1m.mul hW'm) hGW_u
    (fun P => if T * A₀.val ∣ B * P - h then (1 : ℂ) else 0), hsub_u]
  have hcancel : ∀ J'' : OddTwin.M K (u₁ - W'.natDegree),
      ((T * A₀.val) ∣ B * ((G₁ * W') * J''.val) - h) ↔
        ((T * A₀.val) ∣ (B * W') * 1 * J''.val - h₁) := fun J'' => by
    have heq : B * ((G₁ * W') * J''.val) - h = G₁ * ((B * W') * 1 * J''.val) - G₁ * h₁ := by
      rw [hmul_h1]; ring
    rw [heq]
    exact cancel_common_congr hTA₀_h
  simp_rw [hcancel]
  have hcop_iff : IsCoprime (B * W' * 1) (T * A₀.val) ↔ IsCoprime A₀.val B := by
    rw [mul_one, IsCoprime.mul_left_iff, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff]
    exact ⟨fun ⟨h1, _⟩ => h1.2.symm, fun hAB => ⟨⟨hBT, hAB.symm⟩, ⟨hW'T, hW'A₀⟩⟩⟩
  unfold Fourth.centered
  by_cases hAB : IsCoprime A₀.val B
  · rw [ite_eq_left hAB, ite_eq_left (hcop_iff.mpr hAB)]
    ring
  · rw [ite_eq_right hAB, ite_eq_right (mt hcop_iff.mp hAB)]
    ring

set_option maxHeartbeats 2500000 in
theorem sliceUpperB_sub_sliceModelB_eq {n y K_sieve D_max c_cell v' u' z : ℕ} {h : K[X]}
    (hyc : y < c_cell) (hcz : c_cell ≤ z)
    (hDmax : Fintype.card K + (4 * K_sieve + 6) * y ≤ D_max)
    (hD_B : z + u' + D_max ≤ n) (hv_zu : v' ≤ z + u') (hD_v : D_max ≤ v') (_hv'n : v' ≤ n) :
    let gB : OddTwin.M K u' × OddTwin.M K (n - v') → ℂ := fun i =>
      if i.1 ∈ A0Good K u' y h ∧ i.2 ∈ A0Good K (n - v') y h then
        (OddTwin.moebius K i.2.val : ℂ) else 0
    sliceUpperB n y K_sieve v' u' z h - sliceModelB n y K_sieve v' u' z h =
      ∑ L ∈ validUpperSubsets K y K_sieve, (-1 : ℂ) ^ L.card *
        ∑ W_set ∈ validWSets h L,
          let G₁ := polyG1 h W_set
          let W' := polyW' h W_set
          let T := polyT L W_set
          let h₁ := h / G₁
          let n₁ := n - G₁.natDegree
          let v₁ := v' - G₁.natDegree
          let H_B := height u' v₁ z W'.natDegree T.natDegree
          adjust K H_B (smooth n₁ u' v₁ z (n - v') (smallPrimesAt h₁ z) W' T h₁ gB) := by
  intro gB
  -- 1. Expand `sliceUpperB` over `L` and `W_set`!
  have hUp :
      sliceUpperB n y K_sieve v' u' z h =
        ∑ L ∈ validUpperSubsets K y K_sieve, (-1 : ℂ) ^ L.card *
          ∑ W_set ∈ validWSets h L,
            ∑ J ∈ A0Good K u' y h, ∑ A₀ ∈ A0Good K (n - v') y h,
              (OddTwin.moebius K A₀.val : ℂ) *
                ∑ P_star ∈ smallPrimesAt h z,
                  ∑ B' : OddTwin.M K (n - u' - z),
                    if (∀ P ∈ W_set, P ∣ B'.val) ∧
                        (A₀.val ∣ J.val * P_star.val * B'.val - h ∧
                          ∀ P ∈ L \ W_set, P ∣ (J.val * P_star.val) * B'.val - h) then
                      (1 : ℂ) else 0 := by
    unfold sliceUpperB
    simp_rw [eventUpperInd_expand_eq, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one]
    have h1 : ∀ (A₀ : OddTwin.M K (n - v')) (J : OddTwin.M K u')
        (P_star : OddTwin.M K z) (B' : OddTwin.M K (n - u' - z)),
        (if A₀.val ∣ J.val * P_star.val * B'.val - h then
          (∑ L ∈ validUpperSubsets K y K_sieve,
            (-1 : ℂ) ^ L.card *
              ↑(if ∀ P ∈ L, bad2Way h (J.val * P_star.val) B'.val P then (1 : ℝ) else 0)) *
            (OddTwin.moebius K A₀.val : ℂ)
        else 0) =
        ∑ L ∈ validUpperSubsets K y K_sieve, (-1 : ℂ) ^ L.card *
          ∑ W_set ∈ validWSets h L,
            (OddTwin.moebius K A₀.val : ℂ) *
              if (∀ P ∈ W_set, P ∣ B'.val) ∧
                  (A₀.val ∣ J.val * P_star.val * B'.val - h ∧
                    ∀ P ∈ L \ W_set, P ∣ (J.val * P_star.val) * B'.val - h) then
                (1 : ℂ) else 0 := by
      intro A₀ J P_star B'
      have hcast : ∀ L : Finset K[X],
          ((if ∀ P ∈ L, bad2Way h (J.val * P_star.val) B'.val P then (1 : ℝ) else 0 : ℝ) : ℂ) =
            if ∀ P ∈ L, bad2Way h (J.val * P_star.val) B'.val P then (1 : ℂ) else 0 := fun L => by
        by_cases hc : ∀ P ∈ L, bad2Way h (J.val * P_star.val) B'.val P
        · rw [ite_eq_left hc, ite_eq_left hc, Complex.ofReal_one]
        · rw [ite_eq_right hc, ite_eq_right hc, Complex.ofReal_zero]
      simp_rw [hcast, prod_bad2Way_eq_sum_validWSets h (J.val * P_star.val) B'.val]
      by_cases hAd : A₀.val ∣ J.val * P_star.val * B'.val - h
      · rw [ite_eq_left hAd, Finset.sum_mul]
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [mul_assoc, Finset.sum_mul]
        refine congrArg ((-1 : ℂ) ^ L.card * ·) (Finset.sum_congr rfl fun W_set _ => ?_)
        by_cases h1 : ∀ P ∈ W_set, P ∣ B'.val
        · by_cases h2 : ∀ P ∈ L \ W_set, P ∣ (J.val * P_star.val) * B'.val - h
          · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, hAd, h2⟩, mul_one, one_mul]
          · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right (fun h => h2 h.2.2), mul_zero, zero_mul]
        · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h1 h.1), mul_zero, zero_mul]
      · rw [ite_eq_right hAd]
        symm
        refine Finset.sum_eq_zero fun L _ => mul_eq_zero_of_right _
          (Finset.sum_eq_zero fun W_set _ => mul_eq_zero_of_right _ (ite_eq_right (by tauto)))
    simp_rw [h1]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := validUpperSubsets K y K_sieve)]
    simp_rw [Finset.sum_comm (s := smallPrimesAt h z) (t := validUpperSubsets K y K_sieve)]
    simp_rw [Finset.sum_comm (s := A0Good K u' y h) (t := validUpperSubsets K y K_sieve)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ => ?_
    simp_rw [← Finset.mul_sum]
    refine congrArg ((-1 : ℂ) ^ L.card * ·) ?_
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := validWSets h L)]
    simp_rw [Finset.sum_comm (s := smallPrimesAt h z) (t := validWSets h L)]
    simp_rw [Finset.sum_comm (s := A0Good K u' y h) (t := validWSets h L)]
    simp_rw [Finset.mul_sum (s := validWSets h L)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W_set _ => ?_
    simp_rw [Finset.mul_sum (s := A0Good K u' y h)]
    rw [Finset.sum_comm]
  -- 2. Expand `sliceModelB` over `L` and `W_set`!
  have hMod :
      sliceModelB n y K_sieve v' u' z h =
        ∑ L ∈ validUpperSubsets K y K_sieve, (-1 : ℂ) ^ L.card *
          ∑ _W_set ∈ validWSets h L,
            ((((Fintype.card K : ℂ) ^ (∏ P ∈ L, P).natDegree)⁻¹) *
              ((((Fintype.card K : ℂ) ^ (z + u' - v'))⁻¹) *
                ∑ J ∈ A0Good K u' y h, ∑ P_star ∈ smallPrimesAt h z,
                  ∑ A₀ ∈ A0Good K (n - v') y h,
                    if IsCoprime A₀.val (P_star.val * J.val) then
                      (OddTwin.moebius K A₀.val : ℂ) else 0)) := by
    unfold sliceModelB S_upper_val
    rw [mul_assoc, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun L hL => ?_
    have hmon : ∀ P ∈ L, P.Monic := fun P hP =>
      (mem_smallPrimes.mp ((mem_validUpperSubsets.mp hL).1 hP)).1
    rw [← Finset.sum_mul, validWSets_sum_inv_pow hmon h]
    push_cast
    ring
  rw [hUp, hMod, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun L hL => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg ((-1 : ℂ) ^ L.card * ·) (Finset.sum_congr rfl fun W_set hW => ?_)
  dsimp only
  have hLs : L ⊆ smallPrimes (F := K) y := (mem_validUpperSubsets.mp hL).1
  have hLdeg : (∏ P ∈ L, P).natDegree ≤ D_max :=
    (validUpperSubsets_natDegree_le hL).trans hDmax
  have hWs : W_set ⊆ smallPrimes (F := K) y :=
    (mem_powerset.mp (mem_filter.mp hW).1).trans hLs
  have hTs : L \ W_set ⊆ smallPrimes (F := K) y := sdiff_subset.trans hLs
  have hsp_shift := smallPrimesAt_eq_shifted (lt_of_lt_of_le hyc hcz) hLs hW
  obtain ⟨hG1m, hW'm, hTm, hGW_eq, hdeg_tot, _, hmul_h1, _, _, hhT, _, hW'T⟩ :=
    polyGWT_props hLs hW
  set G₁ := polyG1 h W_set
  set W' := polyW' h W_set
  set T := polyT L W_set
  set h₁ := h / G₁
  obtain ⟨_, hWdvd, hWcop⟩ := prod_smallPrimes_subset_props hWs
  obtain ⟨_, hTdvd, hTcop⟩ := prod_smallPrimes_subset_props hTs
  let n₁ := n - G₁.natDegree
  let v₁ := v' - G₁.natDegree
  let H_B := height u' v₁ z W'.natDegree T.natDegree
  have hHB_eq : H_B = (z + u' - v') + (∏ P ∈ L, P).natDegree := by
    dsimp only [H_B, v₁]
    unfold height
    rw [← hdeg_tot]
    omega
  have hq_ne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqHB_ne : (Fintype.card K : ℂ) ^ H_B ≠ 0 := pow_ne_zero H_B hq_ne
  have hqHB_inv :
      (((Fintype.card K : ℂ) ^ (∏ P ∈ L, P).natDegree)⁻¹) *
        (((Fintype.card K : ℂ) ^ (z + u' - v'))⁻¹) =
      ((Fintype.card K : ℂ) ^ H_B)⁻¹ := by
    rw [hHB_eq, pow_add, mul_inv_rev]
  rw [← mul_assoc (((Fintype.card K : ℂ) ^ (∏ P ∈ L, P).natDegree)⁻¹), hqHB_inv, hsp_shift]
  change _ - ((Fintype.card K : ℂ) ^ H_B)⁻¹ * _ = adjust K H_B _
  unfold adjust
  rw [div_eq_inv_mul]
  rw [show (∑ J ∈ A0Good K u' y h, ∑ A₀ ∈ A0Good K (n - v') y h,
        (OddTwin.moebius K A₀.val : ℂ) *
          ∑ P_star ∈ smallPrimesAt h₁ z,
            ∑ B' : OddTwin.M K (n - u' - z),
              if (∀ P ∈ W_set, P ∣ B'.val) ∧
                  (A₀.val ∣ J.val * P_star.val * B'.val - h ∧
                    ∀ P ∈ L \ W_set, P ∣ (J.val * P_star.val) * B'.val - h) then
                (1 : ℂ) else 0) =
      ((Fintype.card K : ℂ) ^ H_B)⁻¹ *
        (((Fintype.card K : ℂ) ^ H_B) *
          ∑ J ∈ A0Good K u' y h, ∑ A₀ ∈ A0Good K (n - v') y h,
            (OddTwin.moebius K A₀.val : ℂ) *
              ∑ P_star ∈ smallPrimesAt h₁ z,
                ∑ B' : OddTwin.M K (n - u' - z),
                  if (∀ P ∈ W_set, P ∣ B'.val) ∧
                      (A₀.val ∣ J.val * P_star.val * B'.val - h ∧
                        ∀ P ∈ L \ W_set, P ∣ (J.val * P_star.val) * B'.val - h) then
                    (1 : ℂ) else 0) by rw [inv_mul_cancel_left₀ hqHB_ne],
    ← mul_sub]
  refine congrArg (((Fintype.card K : ℂ) ^ H_B)⁻¹ * ·) ?_
  -- Rewrite `smooth` over `A0Good K u' y h` and `A0Good K (n - v') y h`!
  unfold smooth
  have hsm_eq :
      (∑ i ∈ Transfer.outer u' (n - v') W' h₁, gB i *
          ∑ P_star ∈ smallPrimesAt h₁ z,
            Fourth.centered (freeDegree n₁ u' z W'.natDegree) H_B
              (T * i.2.val) h₁ (P_star.val * W') i.1.val) =
        ∑ J ∈ A0Good K u' y h, ∑ A₀ ∈ A0Good K (n - v') y h,
          (OddTwin.moebius K A₀.val : ℂ) *
            ∑ P_star ∈ smallPrimesAt h₁ z,
              Fourth.centered (freeDegree n₁ u' z W'.natDegree) H_B
                (T * A₀.val) h₁ (P_star.val * W') J.val := by
    unfold Transfer.outer
    rw [Finset.sum_product]
    have hsubJ : A0Good K u' y h ⊆
        (Finset.univ : Finset (OddTwin.M K u')).filter (fun U => IsCoprime U.val (h₁ * W')) := by
      intro J hJ
      have hJh : IsCoprime J.val h := (mem_filter.mp hJ).2.2.2
      have hJh1 : IsCoprime J.val h₁ := (hmul_h1 ▸ hJh).of_mul_right_right
      have hJW' : IsCoprime J.val W' :=
        (hGW_eq.symm ▸ hWcop J.val fun P hP => (mem_filter.mp hJ).2.2.1 P (hWs hP)).of_mul_left_right.symm
      exact mem_filter.mpr ⟨mem_univ _, hJh1.mul_right hJW'⟩
    rw [← Finset.sum_subset hsubJ]
    · refine Finset.sum_congr rfl fun J hJ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ (A0Good K (n - v') y h))]
      · refine Finset.sum_congr rfl fun A₀ hA₀ => ?_
        dsimp only [gB]
        rw [ite_eq_left ⟨hJ, hA₀⟩]
      · intro A₀ _ hnot
        dsimp only [gB]
        rw [ite_eq_right (fun hc => hnot hc.2), zero_mul]
    · intro J _ hnot
      refine Finset.sum_eq_zero fun A₀ _ => ?_
      dsimp only [gB]
      rw [ite_eq_right (fun hc => hnot hc.1), zero_mul]
  rw [hsm_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Finset.mul_sum, Finset.sum_comm (s := smallPrimesAt h₁ z), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A₀ hA₀ => ?_
  rw [mul_left_comm ((Fintype.card K : ℂ) ^ H_B), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have hTA₀ : IsCoprime T A₀.val := hTcop A₀.val fun P hP => (mem_filter.mp hA₀).2.2.1 P (hTs hP)
  have hW'A₀ : IsCoprime W' A₀.val :=
    (hGW_eq.symm ▸ hWcop A₀.val fun P hP => (mem_filter.mp hA₀).2.2.1 P (hWs hP)).of_mul_left_right
  have hTJ : IsCoprime T J.val := hTcop J.val fun P hP => (mem_filter.mp hJ).2.2.1 P (hTs hP)
  have hA₀h : IsCoprime A₀.val h := (mem_filter.mp hA₀).2.2.2
  have hTA₀_h : IsCoprime (T * A₀.val) (G₁ * h₁) := hmul_h1.symm ▸ (hhT.symm.mul_left hA₀h)
  refine Finset.sum_congr rfl fun P_star hP_star => ?_
  have hP_stari : Irreducible P_star.val := (mem_filter.mp hP_star).2.1
  have hTP_star : IsCoprime T P_star.val := by
    refine hTcop P_star.val fun P hP hd => ?_
    obtain ⟨hPm, hPi, hPle⟩ := mem_smallPrimes.mp (hTs hP)
    have heq := Polynomial.eq_of_monic_of_associated hPm P_star.2.1
      (hPi.associated_of_dvd hP_stari hd)
    have hd_eq : P.natDegree = z := heq ▸ P_star.2.2
    omega
  have hB'_iff : ∀ B' : OddTwin.M K (n - u' - z),
      ((∀ P ∈ W_set, P ∣ B'.val) ∧
        (A₀.val ∣ J.val * P_star.val * B'.val - h ∧
          ∀ P ∈ L \ W_set, P ∣ (J.val * P_star.val) * B'.val - h)) ↔
      ((G₁ * W') ∣ B'.val ∧ (T * A₀.val) ∣ (J.val * P_star.val) * B'.val - h) := fun B' => by
    rw [hWdvd B'.val, ← hGW_eq, hTdvd ((J.val * P_star.val) * B'.val - h)]
    change _ ∧ (A₀.val ∣ _ ∧ T ∣ _) ↔ _
    exact and_congr_right fun _ =>
      ⟨fun ⟨h1, h2⟩ => hTA₀.mul_dvd h2 h1,
       fun hd => ⟨(dvd_mul_left A₀.val T).trans hd, (dvd_mul_right T A₀.val).trans hd⟩⟩
  have hrw_B' :
      (∑ B' : OddTwin.M K (n - u' - z),
          if (∀ P ∈ W_set, P ∣ B'.val) ∧
              (A₀.val ∣ J.val * P_star.val * B'.val - h ∧
                ∀ P ∈ L \ W_set, P ∣ (J.val * P_star.val) * B'.val - h) then
            (1 : ℂ) else 0) =
        ∑ B' : OddTwin.M K (n - u' - z),
          if (G₁ * W') ∣ B'.val then
            (if (T * A₀.val) ∣ (J.val * P_star.val) * B'.val - h then (1 : ℂ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun B' _ => ?_
    by_cases h1 : (G₁ * W') ∣ B'.val
    · by_cases h2 : (T * A₀.val) ∣ (J.val * P_star.val) * B'.val - h
      · rw [ite_eq_left ((hB'_iff B').mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right (fun hc => h2 ((hB'_iff B').mp hc).2), ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right (fun hc => h1 ((hB'_iff B').mp hc).1), ite_eq_right h1]
  have hGW_deg : (G₁ * W').natDegree ≤ n - u' - z := by
    rw [hG1m.natDegree_mul hW'm]; omega
  have hsub_d : n - u' - z - (G₁ * W').natDegree = freeDegree n₁ u' z W'.natDegree := by
    rw [hG1m.natDegree_mul hW'm]; dsimp only [n₁]; unfold freeDegree; omega
  rw [hrw_B', sum_M_dvd_eq (hG1m.mul hW'm) hGW_deg
    (fun P => if T * A₀.val ∣ (J.val * P_star.val) * P - h then (1 : ℂ) else 0), hsub_d]
  have hcancel : ∀ B'' : OddTwin.M K (freeDegree n₁ u' z W'.natDegree),
      ((T * A₀.val) ∣ (J.val * P_star.val) * ((G₁ * W') * B''.val) - h) ↔
        ((T * A₀.val) ∣ (P_star.val * W') * J.val * B''.val - h₁) := fun B'' => by
    have heq : (J.val * P_star.val) * ((G₁ * W') * B''.val) - h =
        G₁ * ((P_star.val * W') * J.val * B''.val) - G₁ * h₁ := by
      rw [hmul_h1]; ring
    rw [heq]
    exact cancel_common_congr hTA₀_h
  simp_rw [hcancel]
  have hcop_iff :
      IsCoprime ((P_star.val * W') * J.val) (T * A₀.val) ↔ IsCoprime A₀.val (P_star.val * J.val) := by
    rw [IsCoprime.mul_left_iff, IsCoprime.mul_left_iff, IsCoprime.mul_right_iff,
      IsCoprime.mul_right_iff, IsCoprime.mul_right_iff]
    exact ⟨fun ⟨⟨⟨_, h1⟩, _⟩, ⟨_, h2⟩⟩ => h1.symm.mul_right h2.symm,
      fun hAPJ =>
        ⟨⟨⟨hTP_star.symm, hAPJ.of_mul_right_left.symm⟩, ⟨hW'T, hW'A₀⟩⟩,
          ⟨hTJ.symm, hAPJ.of_mul_right_right.symm⟩⟩⟩
  unfold Fourth.centered
  by_cases hAPJ : IsCoprime A₀.val (P_star.val * J.val)
  · rw [ite_eq_left hAPJ, ite_eq_left (hcop_iff.mpr hAPJ)]
    ring
  · rw [ite_eq_right hAPJ, ite_eq_right (mt hcop_iff.mp hAPJ)]
    ring

set_option maxHeartbeats 2500000 in
theorem cellUpperSum_sub_cellModelSum_le (hq : 3 ≤ Fintype.card K) {η : ℝ} (hη : 0 < η)
    {n y K_sieve D_max E_disp c_cell b_cell : ℕ} {V_sub U_sub : Finset ℕ}
    (hyc : y < c_cell) (hbc2 : b_cell < 2 * c_cell)
    (hDmax : Fintype.card K + (4 * K_sieve + 6) * y ≤ D_max)
    (hD_E : D_max ≤ E_disp) (hD_n : D_max ≤ n)
    (hV : V_sub ⊆ Finset.range (n + 1)) (hU : U_sub ⊆ Finset.range (n + 1))
    (huv_sum : ∀ v' ∈ V_sub, ∀ u' ∈ U_sub, u' + v' ≤ n ∧ u' + D_max ≤ v')
    (hzu_D : ∀ u' ∈ U_sub, b_cell + u' + D_max ≤ n)
    (hD_u : ∀ u' ∈ U_sub, 2 * D_max ≤ u')
    (hv_zu : ∀ v' ∈ V_sub, ∀ u' ∈ U_sub, v' ≤ c_cell + u')
    (hregA : ∀ v' ∈ V_sub, ∀ u' ∈ U_sub, ∀ g₁ ≤ D_max,
      let n₁ := n - g₁
      let u₁ := u' - g₁
      let v₁ := v' - g₁
      Region n₁ u₁ v₁ (2 * E_disp) ∧
        cutoff n₁ v₁ E_disp ≤ c_cell ∧
        3 * b_cell < n₁ - u₁ ∧
        3 * n₁ ≤ 3 * b_cell + 5 * u₁ + v₁ + 5000 * E_disp ∧
        η * (n₁ : ℝ) ≤ (E_disp : ℝ))
    (hregB : ∀ v' ∈ V_sub, ∀ u' ∈ U_sub, ∀ g₁ ≤ D_max,
      let n₁ := n - g₁
      let v₁ := v' - g₁
      Region n₁ u' v₁ (2 * E_disp) ∧ b_cell ≤ boundary n₁ u' v₁)
    (hestA : ∀ m : ℕ, n - D_max ≤ m →
      ∀ {u v H c d E c₀ b₀ : ℕ} {W T h' : K[X]} {a' : K},
        Parameters m u v H c d W.natDegree T.natDegree E →
        cutoff m v E ≤ c₀ → b₀ < 2 * c₀ → 3 * b₀ < m - u →
        3 * m ≤ 3 * b₀ + 5 * u + v + 5000 * E →
        η * (m : ℝ) ≤ (E : ℝ) → T.Monic → W.Monic → a' ≠ 0 → h' ≠ 0 →
        h' - C (1 - a') * X ^ m ∈ dswV K m → IsCoprime h' W →
        ∀ g : OddTwin.M K c → ℂ, (∀ A, ‖g A‖ ≤ 1) →
          ‖∑ B ∈ large (h' * W) m u c₀, (dswMu K B - mainWeight b₀ B) * kernel c d H W T h' g B‖ ≤
            ((m : ℝ) + 2) ^ 10 * ((1 + 2 ^ 10 * 2 ^ 10) *
              (2 ^ 10 * ((Fintype.card K : ℝ) ^ (-(η * (m : ℝ))) * (Fintype.card K : ℝ) ^ (m - u + c)))))
    (hestB : ∀ m : ℕ, n - D_max ≤ m →
      ∀ {u v z c E : ℕ} {W T h' : K[X]} {a' : K},
        Region m u v (2 * E) → W.natDegree ≤ E → T.natDegree ≤ E → c + v = m →
        cutoff m v E ≤ z → z ≤ boundary m u v → η * (m : ℝ) ≤ (E : ℝ) →
        T.Monic → W.Monic → a' ≠ 0 → h' ≠ 0 → h' - C (1 - a') * X ^ m ∈ dswV K m →
        IsCoprime h' W →
        ∀ g : OddTwin.M K u × OddTwin.M K c → ℂ, (∀ i ∈ Transfer.outer u c W h', ‖g i‖ ≤ 1) →
          ‖smooth m u v z c (smallPrimesAt h' z) W T h' g‖ ≤
            (Fintype.card K : ℝ) ^ (-(η * (m : ℝ))) * (Fintype.card K : ℝ) ^ (z + u + c))
    {a : K} (ha : a ≠ 0) {h : K[X]} (hh0 : h ≠ 0) (hh : h - C (1 - a) * X ^ n ∈ dswV K n) :
    ‖cellUpperSum n y K_sieve c_cell b_cell V_sub U_sub h -
        cellModelSum n y K_sieve c_cell b_cell V_sub U_sub h‖ ≤
      2 * ((n : ℝ) + 1) ^ 2 * (resCost n + 2 * ((n : ℝ) + 1)) *
        (Fintype.card K : ℝ) ^ (2 * D_max) *
        (Fintype.card K : ℝ) ^ (-(η * ((n - D_max : ℕ) : ℝ))) *
        (Fintype.card K : ℝ) ^ n := by
  let q : ℝ := Fintype.card K
  have hq_ge1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := K)
  let E_disp_pt : ℝ :=
    2 * (resCost n + 2 * ((n : ℝ) + 1)) * q ^ (2 * D_max) *
      q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n
  have hcard_L : ((validUpperSubsets K y K_sieve).card : ℝ) ≤ 2 * q ^ D_max := by
    have hsub : validUpperSubsets K y K_sieve ⊆
        (smallPrimes (F := K) y).powerset.filter (fun L => (∏ P ∈ L, P).natDegree ≤ D_max) :=
      fun L hL => mem_filter.mpr ⟨mem_powerset.mpr (mem_validUpperSubsets.mp hL).1,
        (validUpperSubsets_natDegree_le hL).trans hDmax⟩
    exact (by exact_mod_cast Finset.card_le_card hsub :
      ((validUpperSubsets K y K_sieve).card : ℝ) ≤ _).trans card_smallPrimes_subsets_deg_le
  unfold cellUpperSum cellModelSum
  simp only [← Finset.sum_sub_distrib]
  have hslice : ∀ v' ∈ V_sub, ∀ u' ∈ U_sub,
      ‖(sliceUpperA n y K_sieve c_cell b_cell v' u' h +
          2 * (∑ z ∈ Finset.Icc c_cell b_cell, sliceUpperB n y K_sieve v' u' z h) -
          sliceUpperC n y K_sieve v' u' h) -
        (sliceModelA n y K_sieve c_cell b_cell v' u' h +
          2 * (∑ z ∈ Finset.Icc c_cell b_cell, sliceModelB n y K_sieve v' u' z h) -
          sliceModelC n y K_sieve v' u' h)‖ ≤ E_disp_pt := by
    intro v' hv' u' hu'
    have hv'n : v' ≤ n := Nat.le_of_lt_succ (mem_range.mp (hV hv'))
    have hu'n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp (hU hu'))
    obtain ⟨huv1, huv2⟩ := huv_sum v' hv' u' hu'
    have hDu_le : D_max ≤ u' := by have := hD_u u' hu'; omega
    have hDv_le : D_max ≤ v' := by omega
    have hDc0 : D_max ≤ n - u' := by have := hzu_D u' hu'; omega
    have hC_eq := sliceUpperC_eq_sliceModelC (h := h) hDmax hDc0 huv2 hv'n
    have hcomb :
        (sliceUpperA n y K_sieve c_cell b_cell v' u' h +
          2 * (∑ z ∈ Finset.Icc c_cell b_cell, sliceUpperB n y K_sieve v' u' z h) -
          sliceUpperC n y K_sieve v' u' h) -
        (sliceModelA n y K_sieve c_cell b_cell v' u' h +
          2 * (∑ z ∈ Finset.Icc c_cell b_cell, sliceModelB n y K_sieve v' u' z h) -
          sliceModelC n y K_sieve v' u' h) =
        (sliceUpperA n y K_sieve c_cell b_cell v' u' h -
            sliceModelA n y K_sieve c_cell b_cell v' u' h) +
          2 * ∑ z ∈ Finset.Icc c_cell b_cell,
            (sliceUpperB n y K_sieve v' u' z h - sliceModelB n y K_sieve v' u' z h) := by
      have hsubB :
          (∑ z ∈ Finset.Icc c_cell b_cell, sliceUpperB n y K_sieve v' u' z h) -
            (∑ z ∈ Finset.Icc c_cell b_cell, sliceModelB n y K_sieve v' u' z h) =
          ∑ z ∈ Finset.Icc c_cell b_cell,
            (sliceUpperB n y K_sieve v' u' z h - sliceModelB n y K_sieve v' u' z h) :=
        (Finset.sum_sub_distrib ..).symm
      rw [hC_eq, ← hsubB]
      ring
    rw [hcomb]
    -- 1. Bound `‖sliceUpperA - sliceModelA‖`!
    have hA_le :
        ‖sliceUpperA n y K_sieve c_cell b_cell v' u' h -
            sliceModelA n y K_sieve c_cell b_cell v' u' h‖ ≤
          2 * q ^ (2 * D_max) * resCost n * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n := by
      rw [sliceUpperA_sub_sliceModelA_eq hyc hDmax hDu_le hDv_le huv1]
      refine (norm_sum_le _ _).trans ?_
      have hL_pt : ∀ L ∈ validUpperSubsets K y K_sieve,
          ‖(-1 : ℂ) ^ L.card * ∑ W_set ∈ validWSets h L,
            let G₁ := polyG1 h W_set
            let W' := polyW' h W_set
            let T := polyT L W_set
            let h₁ := h / G₁
            let n₁ := n - G₁.natDegree
            let u₁ := u' - G₁.natDegree
            let v₁ := v' - G₁.natDegree
            let H := resHeight n₁ u₁ v₁ W'.natDegree T.natDegree
            adjust K H (∑ B ∈ large (h₁ * W') n₁ u₁ c_cell,
              (dswMu K B - mainWeight b_cell B) *
                kernel (n - v') (u₁ - W'.natDegree) H W' T h₁
                  (fun A₀ => if A₀ ∈ A0Good K (n - v') y h then
                    (OddTwin.moebius K A₀.val : ℂ) else 0) B)‖ ≤
            q ^ D_max * resCost n * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n := by
        intro L hL
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have hLs : L ⊆ smallPrimes (F := K) y := (mem_validUpperSubsets.mp hL).1
        have hLdeg : (∏ P ∈ L, P).natDegree ≤ D_max :=
          (validUpperSubsets_natDegree_le hL).trans hDmax
        refine (norm_sum_le _ _).trans ?_
        have hW_pt : ∀ W_set ∈ validWSets h L,
            let G₁ := polyG1 h W_set
            let W' := polyW' h W_set
            let T := polyT L W_set
            let h₁ := h / G₁
            let n₁ := n - G₁.natDegree
            let u₁ := u' - G₁.natDegree
            let v₁ := v' - G₁.natDegree
            let H := resHeight n₁ u₁ v₁ W'.natDegree T.natDegree
            ‖adjust K H (∑ B ∈ large (h₁ * W') n₁ u₁ c_cell,
              (dswMu K B - mainWeight b_cell B) *
                kernel (n - v') (u₁ - W'.natDegree) H W' T h₁
                  (fun A₀ => if A₀ ∈ A0Good K (n - v') y h then
                    (OddTwin.moebius K A₀.val : ℂ) else 0) B)‖ ≤
              resCost n * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n := by
          intro W_set hW
          dsimp only
          obtain ⟨hG1m, hW'm, hTm, _, hdeg_tot, _, hmul_h1, _, hh1W', _, _, _⟩ :=
            polyGWT_props hLs hW
          set G₁ := polyG1 h W_set
          set W' := polyW' h W_set
          set T := polyT L W_set
          set h₁ := h / G₁
          have hg1_D : G₁.natDegree ≤ D_max := by omega
          have hw'_E : W'.natDegree ≤ E_disp := by omega
          have ht_E : T.natDegree ≤ E_disp := by omega
          let n₁ := n - G₁.natDegree
          let u₁ := u' - G₁.natDegree
          let v₁ := v' - G₁.natDegree
          let H := resHeight n₁ u₁ v₁ W'.natDegree T.natDegree
          obtain ⟨hreg1, hcut1, hb1, hb2, he1⟩ := hregA v' hv' u' hu' G₁.natDegree hg1_D
          have hc_eq : n - v' = n₁ - v₁ := by dsimp only [n₁, v₁]; omega
          have hparam := (res_params hreg1 hw'_E ht_E).1
          rw [← hc_eq] at hparam
          have hh1_ne : h₁ ≠ 0 := fun hz => hh0 (by rw [← hmul_h1, hz, mul_zero])
          have hh1_V : h₁ - C (1 - a) * X ^ n₁ ∈ dswV K n₁ :=
            div_h_mem_dswV hG1m (hg1_D.trans hD_n) (hmul_h1.symm ▸ hh)
          have hn1_ge : n - D_max ≤ n₁ := by dsimp only [n₁]; omega
          have hbd := hestA n₁ hn1_ge hparam hcut1 hbc2 hb1 hb2 he1 hTm hW'm ha hh1_ne hh1_V hh1W'
            (fun A₀ => if A₀ ∈ A0Good K (n - v') y h then (OddTwin.moebius K A₀.val : ℂ) else 0)
            (fun A₀ => by split_ifs; exacts [norm_moebius_le_one A₀.val, by simp])
          unfold adjust
          rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
          refine hbd.trans ?_
          have hcost_le : ((n₁ : ℝ) + 2) ^ 10 * ((1 + 2 ^ 10 * 2 ^ 10) * 2 ^ 10) ≤ resCost n := by
            unfold resCost
            have hn1_n : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n G₁.natDegree
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (by linarith) 10) (by positivity)
          have hexp_decay : q ^ (-(η * (n₁ : ℝ))) ≤ q ^ (-(η * ((n - D_max : ℕ) : ℝ))) := by
            refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
            have hle : ((n - D_max : ℕ) : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn1_ge
            linarith [mul_le_mul_of_nonneg_left hle hη.le]
          have hpow_le : q ^ (n₁ - u₁ + (n - v')) ≤ q ^ n * q ^ H := by
            rw [← pow_add]
            refine pow_le_pow_right₀ hq_ge1 ?_
            dsimp only [H, n₁, u₁, v₁]
            unfold resHeight
            have := hD_u u' hu'
            omega
          calc
            ((n₁ : ℝ) + 2) ^ 10 * ((1 + 2 ^ 10 * 2 ^ 10) *
                (2 ^ 10 * (q ^ (-(η * (n₁ : ℝ))) * q ^ (n₁ - u₁ + (n - v')))))
              = (((n₁ : ℝ) + 2) ^ 10 * ((1 + 2 ^ 10 * 2 ^ 10) * 2 ^ 10)) *
                  q ^ (-(η * (n₁ : ℝ))) * q ^ (n₁ - u₁ + (n - v')) := by ring
            _ ≤ resCost n * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * (q ^ n * q ^ H) :=
                mul_le_mul (mul_le_mul hcost_le hexp_decay (by positivity) (cost_nn n))
                  hpow_le (by positivity) (mul_nonneg (cost_nn n) (by positivity))
            _ = resCost n * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n * q ^ H := by ring
        calc
          ∑ W_set ∈ validWSets h L, _
            ≤ ∑ _W_set ∈ validWSets h L,
                (resCost n * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n) :=
              Finset.sum_le_sum hW_pt
          _ = ((validWSets h L).card : ℝ) *
                (resCost n * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n) := by simp
          _ ≤ q ^ D_max * (resCost n * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n) := by
              refine mul_le_mul_of_nonneg_right
                ((card_validWSets_le hq hLs h).trans (pow_le_pow_right₀ hq_ge1 hLdeg)) ?_
              exact mul_nonneg (mul_nonneg (cost_nn n) (by positivity)) (by positivity)
          _ = q ^ D_max * resCost n * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n := by ring
      calc
        ∑ L ∈ validUpperSubsets K y K_sieve, _
          ≤ ∑ _L ∈ validUpperSubsets K y K_sieve,
              (q ^ D_max * resCost n * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n) :=
            Finset.sum_le_sum hL_pt
        _ = ((validUpperSubsets K y K_sieve).card : ℝ) *
              (q ^ D_max * resCost n * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n) := by simp
        _ ≤ (2 * q ^ D_max) *
              (q ^ D_max * resCost n * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n) :=
            mul_le_mul_of_nonneg_right hcard_L
              (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (cost_nn n)) (by positivity))
                (by positivity))
        _ = 2 * q ^ (2 * D_max) * resCost n * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n := by
            rw [show 2 * D_max = D_max + D_max by omega, pow_add]; ring
    -- 2. Bound `‖∑ z ∈ Icc c_cell b_cell, (sliceUpperB z - sliceModelB z)‖`!
    have hB_le :
        ‖∑ z ∈ Finset.Icc c_cell b_cell,
            (sliceUpperB n y K_sieve v' u' z h - sliceModelB n y K_sieve v' u' z h)‖ ≤
          ((n : ℝ) + 1) * (2 * q ^ (2 * D_max) * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n) := by
      refine (norm_sum_le _ _).trans ?_
      have hz_pt : ∀ z ∈ Finset.Icc c_cell b_cell,
          ‖sliceUpperB n y K_sieve v' u' z h - sliceModelB n y K_sieve v' u' z h‖ ≤
            2 * q ^ (2 * D_max) * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n := by
        intro z hz
        obtain ⟨hcz, hzb⟩ := mem_Icc.mp hz
        have hzu_le : z + u' + D_max ≤ n := by have := hzu_D u' hu'; omega
        have hv_le_zu : v' ≤ z + u' := by have := hv_zu v' hv' u' hu'; omega
        rw [sliceUpperB_sub_sliceModelB_eq hyc hcz hDmax hzu_le hv_le_zu hDv_le hv'n]
        refine (norm_sum_le _ _).trans ?_
        have hL_pt : ∀ L ∈ validUpperSubsets K y K_sieve,
            ‖(-1 : ℂ) ^ L.card * ∑ W_set ∈ validWSets h L,
              let G₁ := polyG1 h W_set
              let W' := polyW' h W_set
              let T := polyT L W_set
              let h₁ := h / G₁
              let n₁ := n - G₁.natDegree
              let v₁ := v' - G₁.natDegree
              let H_B := height u' v₁ z W'.natDegree T.natDegree
              adjust K H_B (smooth n₁ u' v₁ z (n - v') (smallPrimesAt h₁ z) W' T h₁
                (fun i => if i.1 ∈ A0Good K u' y h ∧ i.2 ∈ A0Good K (n - v') y h then
                  (OddTwin.moebius K i.2.val : ℂ) else 0))‖ ≤
              q ^ D_max * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n := by
          intro L hL
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          have hLs : L ⊆ smallPrimes (F := K) y := (mem_validUpperSubsets.mp hL).1
          have hLdeg : (∏ P ∈ L, P).natDegree ≤ D_max :=
            (validUpperSubsets_natDegree_le hL).trans hDmax
          refine (norm_sum_le _ _).trans ?_
          have hW_pt : ∀ W_set ∈ validWSets h L,
              let G₁ := polyG1 h W_set
              let W' := polyW' h W_set
              let T := polyT L W_set
              let h₁ := h / G₁
              let n₁ := n - G₁.natDegree
              let v₁ := v' - G₁.natDegree
              let H_B := height u' v₁ z W'.natDegree T.natDegree
              ‖adjust K H_B (smooth n₁ u' v₁ z (n - v') (smallPrimesAt h₁ z) W' T h₁
                (fun i => if i.1 ∈ A0Good K u' y h ∧ i.2 ∈ A0Good K (n - v') y h then
                  (OddTwin.moebius K i.2.val : ℂ) else 0))‖ ≤
                q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n := by
            intro W_set hW
            dsimp only
            obtain ⟨hG1m, hW'm, hTm, _, hdeg_tot, _, hmul_h1, _, hh1W', _, _, _⟩ :=
              polyGWT_props hLs hW
            set G₁ := polyG1 h W_set
            set W' := polyW' h W_set
            set T := polyT L W_set
            set h₁ := h / G₁
            have hg1_D : G₁.natDegree ≤ D_max := by omega
            have hw'_E : W'.natDegree ≤ E_disp := by omega
            have ht_E : T.natDegree ≤ E_disp := by omega
            let n₁ := n - G₁.natDegree
            let v₁ := v' - G₁.natDegree
            let H_B := height u' v₁ z W'.natDegree T.natDegree
            obtain ⟨_, hcut1, _, _, he1⟩ := hregA v' hv' u' hu' G₁.natDegree hg1_D
            obtain ⟨hreg2, hbnd2⟩ := hregB v' hv' u' hu' G₁.natDegree hg1_D
            have hc_v1 : (n - v') + v₁ = n₁ := by dsimp only [n₁, v₁]; omega
            have hh1_ne : h₁ ≠ 0 := fun hz' => hh0 (by rw [← hmul_h1, hz', mul_zero])
            have hh1_V : h₁ - C (1 - a) * X ^ n₁ ∈ dswV K n₁ :=
              div_h_mem_dswV hG1m (hg1_D.trans hD_n) (hmul_h1.symm ▸ hh)
            have hn1_ge : n - D_max ≤ n₁ := by dsimp only [n₁]; omega
            have hbd := hestB n₁ hn1_ge hreg2 hw'_E ht_E hc_v1 (hcut1.trans hcz)
              (hzb.trans hbnd2) he1 hTm hW'm ha hh1_ne hh1_V hh1W'
              (fun i => if i.1 ∈ A0Good K u' y h ∧ i.2 ∈ A0Good K (n - v') y h then
                (OddTwin.moebius K i.2.val : ℂ) else 0)
              (fun i _ => by split_ifs; exacts [norm_moebius_le_one i.2.val, by simp])
            unfold adjust
            rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
            refine hbd.trans ?_
            have hexp_decay : q ^ (-(η * (n₁ : ℝ))) ≤ q ^ (-(η * ((n - D_max : ℕ) : ℝ))) := by
              refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
              have hle : ((n - D_max : ℕ) : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn1_ge
              linarith [mul_le_mul_of_nonneg_left hle hη.le]
            have hpow_le : q ^ (z + u' + (n - v')) ≤ q ^ n * q ^ H_B := by
              rw [← pow_add]
              refine pow_le_pow_right₀ hq_ge1 ?_
              dsimp only [H_B, v₁]
              unfold height
              omega
            calc
              q ^ (-(η * (n₁ : ℝ))) * q ^ (z + u' + (n - v'))
                ≤ q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * (q ^ n * q ^ H_B) :=
                  mul_le_mul hexp_decay hpow_le (by positivity) (by positivity)
              _ = q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n * q ^ H_B := by ring
          calc
            ∑ W_set ∈ validWSets h L, _
              ≤ ∑ _W_set ∈ validWSets h L,
                  (q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n) := Finset.sum_le_sum hW_pt
            _ = ((validWSets h L).card : ℝ) *
                  (q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n) := by simp
            _ ≤ q ^ D_max * (q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n) :=
                mul_le_mul_of_nonneg_right
                  ((card_validWSets_le hq hLs h).trans (pow_le_pow_right₀ hq_ge1 hLdeg))
                  (by positivity)
            _ = q ^ D_max * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n := by ring
        calc
          ∑ L ∈ validUpperSubsets K y K_sieve, _
            ≤ ∑ _L ∈ validUpperSubsets K y K_sieve,
                (q ^ D_max * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n) :=
              Finset.sum_le_sum hL_pt
          _ = ((validUpperSubsets K y K_sieve).card : ℝ) *
                (q ^ D_max * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n) := by simp
          _ ≤ (2 * q ^ D_max) * (q ^ D_max * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n) :=
              mul_le_mul_of_nonneg_right hcard_L (by positivity)
          _ = 2 * q ^ (2 * D_max) * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n := by
              rw [show 2 * D_max = D_max + D_max by omega, pow_add]; ring
      have hIcc_card : ((Finset.Icc c_cell b_cell).card : ℝ) ≤ (n : ℝ) + 1 := by
        have hb_n : b_cell ≤ n := by have := hzu_D u' hu'; omega
        have hc : (Finset.Icc c_cell b_cell).card ≤ n + 1 := by rw [Nat.card_Icc]; omega
        exact_mod_cast hc
      calc
        ∑ z ∈ Finset.Icc c_cell b_cell, _
          ≤ ∑ _z ∈ Finset.Icc c_cell b_cell,
              (2 * q ^ (2 * D_max) * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n) :=
            Finset.sum_le_sum hz_pt
        _ = ((Finset.Icc c_cell b_cell).card : ℝ) *
              (2 * q ^ (2 * D_max) * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n) := by simp
        _ ≤ ((n : ℝ) + 1) *
              (2 * q ^ (2 * D_max) * q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n) :=
            mul_le_mul_of_nonneg_right hIcc_card (by positivity)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    dsimp only [E_disp_pt]
    linarith
  have hE_nn : 0 ≤ E_disp_pt := by
    dsimp only [E_disp_pt]
    have hc := cost_nn n
    positivity
  have hVcard : (V_sub.card : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hV).trans_eq (Finset.card_range (n + 1))
  have hUcard : (U_sub.card : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hU).trans_eq (Finset.card_range (n + 1))
  calc
    ‖∑ v' ∈ V_sub, ∑ u' ∈ U_sub, _‖
      ≤ ∑ v' ∈ V_sub, ‖∑ u' ∈ U_sub, _‖ := norm_sum_le _ _
    _ ≤ ∑ v' ∈ V_sub, ∑ u' ∈ U_sub, ‖_‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ _v' ∈ V_sub, ∑ _u' ∈ U_sub, E_disp_pt :=
        Finset.sum_le_sum fun v' hv' => Finset.sum_le_sum fun u' hu' => hslice v' hv' u' hu'
    _ = (V_sub.card : ℝ) * ((U_sub.card : ℝ) * E_disp_pt) := by simp
    _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * E_disp_pt) :=
        mul_le_mul hVcard (mul_le_mul_of_nonneg_right hUcard hE_nn) (by positivity) (by positivity)
    _ = 2 * ((n : ℝ) + 1) ^ 2 * (resCost n + 2 * ((n : ℝ) + 1)) * q ^ (2 * D_max) *
          q ^ (-(η * ((n - D_max : ℕ) : ℝ))) * q ^ n := by
        dsimp only [E_disp_pt]; ring

end DswBreach.CellSieveDisp

end
