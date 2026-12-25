import Conjectures.Goldbach.DswBreachCut.SmallCofactorDelete
import Conjectures.Goldbach.DswBreachCut.CellDispersion
import Conjectures.Goldbach.DswBreachCut.CellSieveTail

noncomputable section

open Polynomial Finset UniqueFactorizationMonoid
open BreachPort
open scoped BigOperators Classical Polynomial ComplexConjugate

namespace DswBreach.CellDecomp

open OddTwin OddTwin.AsymmetricRough
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure OddTwin.Char3Prop26Final
open Conjectures.Goldbach.DswProp26Sieve
open Conjectures.Goldbach.DswProp26Analytic
open Conjectures.Goldbach.DswProp26Bridge
open DswBreach.Types
open DswBreach.SmallCofactor

variable {K : Type} [Field K] [Fintype K]

def bad2Way (h M_mult U_val P : K[X]) : Prop :=
  P ∣ U_val ∨ (¬ P ∣ h ∧ P ∣ M_mult * U_val - h)

def phiD (c_cell : ℕ) (s : Multiset ℕ) : ℝ :=
  if ∃ m ∈ s, m < c_cell then ((-1 : ℝ) ^ s.card + 1) else 0

def phiE (n c_cell b_cell : ℕ) (s : Multiset ℕ) : ℝ :=
  if (∃ m ∈ s, m < c_cell) ∧ s.sum ≤ n ∧ n < 10 * c_cell then
    2 * ((s.countP (fun z => c_cell ≤ z ∧ z ≤ b_cell) : ℕ) : ℝ)
  else 0

def cellRawSum (K : Type) [Field K] [Fintype K]
    (n y : ℕ) (V_sub U_sub : Finset ℕ) (h : K[X]) : ℂ :=
  ∑ v' ∈ V_sub, ∑ u' ∈ U_sub,
    ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
      if A₀.val ∣ J.val * B.val - h ∧ dswRough K y ((J.val * B.val - h) * (J.val * B.val)) then
        (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K B.val : ℂ)
      else 0

def sliceRelaxA (n y c_cell b_cell v' u' : ℕ) (h : K[X]) : ℂ :=
  ∑ A₀ ∈ A0Good K (n - v') y h,
    ∑ B ∈ large h n u' c_cell,
      (dswMu K B - mainWeight b_cell B) *
        ∑ J : OddTwin.M K u',
          if A₀.val ∣ J.val * B - h ∧
              (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h B J.val P) then
            (OddTwin.moebius K A₀.val : ℂ)
          else 0

def sliceRelaxB (n y v' u' z : ℕ) (h : K[X]) : ℂ :=
  ∑ A₀ ∈ A0Good K (n - v') y h,
    ∑ J ∈ A0Good K u' y h,
      ∑ P_star ∈ smallPrimesAt h z,
        ∑ B' : OddTwin.M K (n - u' - z),
          if A₀.val ∣ J.val * P_star.val * B'.val - h ∧
              (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h (J.val * P_star.val) B'.val P) then
            (OddTwin.moebius K A₀.val : ℂ)
          else 0

def sliceRelaxC (n y v' u' : ℕ) (h : K[X]) : ℂ :=
  ∑ A₀ ∈ A0Good K (n - v') y h,
    ∑ J ∈ A0Good K u' y h,
      ∑ B : OddTwin.M K (n - u'),
        if A₀.val ∣ J.val * B.val - h ∧
            (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h J.val B.val P) then
          (OddTwin.moebius K A₀.val : ℂ)
        else 0

def cellRelaxSum (n y c_cell b_cell : ℕ) (V_sub U_sub : Finset ℕ) (h : K[X]) : ℂ :=
  ∑ v' ∈ V_sub, ∑ u' ∈ U_sub,
    (sliceRelaxA n y c_cell b_cell v' u' h +
      2 * (∑ z ∈ Finset.Icc c_cell b_cell, sliceRelaxB n y v' u' z h) -
      sliceRelaxC n y v' u' h)

/-! ## Section 1: Pointwise Bounds on `phiD`, `phiE`, and `dswMu - mainWeight` -/

theorem countP_ge_mul_le_sum (c : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ z, p z → c ≤ z) (s : Multiset ℕ) :
    s.countP p * c ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.countP_cons, Multiset.sum_cons]
    split_ifs with ha
    · have h1 := hp a ha
      rw [Nat.add_mul, one_mul]
      omega
    · rw [add_zero]
      exact ih.trans (Nat.le_add_left _ a)

theorem phiD_bounds (c_cell : ℕ) (s : Multiset ℕ) :
    |phiD c_cell s| ≤ 2 ∧ (phiD c_cell s ≠ 0 → ∃ m ∈ s, m < c_cell) := by
  unfold phiD
  constructor
  · split_ifs
    · refine (abs_add_le _ _).trans ?_
      rw [abs_pow, abs_neg, abs_one, one_pow]
      norm_num
    · norm_num
  · intro hnz
    by_contra hno
    exact hnz (ite_eq_right hno)

theorem phiE_bounds (n c_cell b_cell : ℕ) (s : Multiset ℕ) :
    |phiE n c_cell b_cell s| ≤ 20 ∧ (phiE n c_cell b_cell s ≠ 0 → ∃ m ∈ s, m < c_cell) := by
  unfold phiE
  constructor
  · split_ifs with hc
    · obtain ⟨_, hsum, hn10⟩ := hc
      have hcnt : s.countP (fun z => c_cell ≤ z ∧ z ≤ b_cell) * c_cell ≤ s.sum :=
        countP_ge_mul_le_sum c_cell _ (fun _ hz => hz.1) s
      have hle9 : s.countP (fun z => c_cell ≤ z ∧ z ≤ b_cell) ≤ 9 := by
        by_contra! h10
        have h10c : 10 * c_cell ≤ s.countP (fun z => c_cell ≤ z ∧ z ≤ b_cell) * c_cell :=
          Nat.mul_le_mul_right c_cell h10
        omega
      have hcast : ((s.countP (fun z => c_cell ≤ z ∧ z ≤ b_cell) : ℕ) : ℝ) ≤ 9 := by
        exact_mod_cast hle9
      rw [abs_of_nonneg (by positivity)]
      linarith
    · norm_num
  · intro hnz
    by_contra hno
    exact hnz (ite_eq_right (fun hc => hno hc.1))

omit [Fintype K] in
theorem mainWeight_eq_countP_nat (b : ℕ) (P : K[X]) :
    mainWeight b P = -1 + 2 * (((shape P).countP (fun (y : ℕ) => y ≤ b) : ℕ) : ℂ) := by
  simp [mainWeight]
  rw [Multiset.countP_map]
  simp
  rw [Multiset.countP_eq_card_filter]

theorem norm_dswMu_sub_mainWeight_le {n u' c_cell b_cell : ℕ} {h B : K[X]}
    (hn10 : n < 10 * c_cell) (hB : B ∈ large h n u' c_cell) :
    ‖dswMu K B - mainWeight b_cell B‖ ≤ 22 := by
  obtain ⟨hBm, _, _, _⟩ := mem_filter.mp hB
  obtain ⟨hm, hd⟩ := mem_dswM_iff.mp hBm
  have hsum : (shape B).sum = n - u' := (sum_shape hm).trans hd
  have hcard : (shape B).card ≤ 9 := by
    have h1 : (shape B).card * c_cell ≤ n - u' :=
      hsum ▸ bound_card (mem_filter.mp hB).2.2.2
    by_contra! h10
    have h10c : 10 * c_cell ≤ (shape B).card * c_cell := Nat.mul_le_mul_right c_cell h10
    omega
  have hcp_le : (shape B).countP (fun (y : ℕ) => y ≤ b_cell) ≤ 9 :=
    (Multiset.countP_le_card _ _).trans hcard
  have hcp_cast : (((shape B).countP (fun (y : ℕ) => y ≤ b_cell) : ℕ) : ℝ) ≤ 9 := by
    exact_mod_cast hcp_le
  have hmu : ‖dswMu K B‖ = 1 := by
    unfold dswMu
    rw [norm_pow, norm_neg, norm_one, one_pow]
  have hmw : ‖mainWeight b_cell B‖ ≤ 19 := by
    rw [mainWeight_eq_countP_nat]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    linarith
  linarith [(norm_sub_le (dswMu K B) (mainWeight b_cell B)).trans (add_le_add hmu.le hmw)]

/-! ## Section 2: Exact 5-Term Decomposition of `cellRawSum` -/

theorem sum_smallPrimesAt_dvd_eq_countP {c_cell b_cell : ℕ} {h B : K[X]}
    (hBm : B.Monic) (hBsq : Squarefree B) (hBcop : IsCoprime B h) :
    (∑ z ∈ Finset.Icc c_cell b_cell, ∑ P_star ∈ smallPrimesAt h z,
        if P_star.val ∣ B then (1 : ℂ) else 0) =
      (((shape B).countP (fun z => c_cell ≤ z ∧ z ≤ b_cell) : ℕ) : ℂ) := by
  have hnodup : (normalizedFactors B).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hBm.ne_zero).mp hBsq
  have hfs_val : (factorSet B).val = normalizedFactors B := by
    unfold factorSet
    rw [Multiset.toFinset_val, hnodup.dedup]
  have hcount_eq :
      (shape B).countP (fun z => c_cell ≤ z ∧ z ≤ b_cell) =
        ((factorSet B).filter (fun P => c_cell ≤ P.natDegree ∧ P.natDegree ≤ b_cell)).card := by
    unfold shape
    rw [← hfs_val, Multiset.countP_map, Finset.card_def, Finset.filter_val]
  rw [hcount_eq]
  set S := (factorSet B).filter (fun P => c_cell ≤ P.natDegree ∧ P.natDegree ≤ b_cell)
  have hmaps : ∀ P ∈ S, P.natDegree ∈ Finset.Icc c_cell b_cell := fun P hP =>
    mem_Icc.mpr (mem_filter.mp hP).2
  have hcard_sum : ((S.card : ℕ) : ℂ) = ∑ _P ∈ S, (1 : ℂ) := by simp
  rw [hcard_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun P_star _ => P_star.val)
    (fun P hP => ⟨P, by
      obtain ⟨hPs, hPz⟩ := mem_filter.mp hP
      have hPf := (mem_factorSet hBm.ne_zero).mp (mem_filter.mp hPs).1
      exact ⟨hPf.2.1, hPz⟩⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro P_star hP_star
    obtain ⟨hPo, hPdvd⟩ := mem_filter.mp hP_star
    obtain ⟨_, hPi, _⟩ := mem_filter.mp hPo
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨(mem_factorSet hBm.ne_zero).mpr ⟨hPi, P_star.2.1, hPdvd⟩,
        by rw [P_star.2.2]; exact mem_Icc.mp hz⟩, P_star.2.2⟩
  · intro P hP
    obtain ⟨hPs, hPz⟩ := mem_filter.mp hP
    have hPf := (mem_factorSet hBm.ne_zero).mp (mem_filter.mp hPs).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hPf.1,
      hBcop.of_isCoprime_of_dvd_left hPf.2.2⟩, hPf.2.2⟩
  · intro _ _; exact Subtype.ext rfl
  · intro _ _; rfl

theorem moebius_five_term_split {n u' c_cell b_cell : ℕ} {h : K[X]}
    (hu' : u' ≤ n) (hn10 : n < 10 * c_cell)
    (B : OddTwin.M K (n - u')) (hBsq : Squarefree B.val) (hBcop : IsCoprime B.val h) :
    (OddTwin.moebius K B.val : ℂ) =
      (if B.val ∈ large h n u' c_cell then dswMu K B.val - mainWeight b_cell B.val else 0) +
      2 * (∑ z ∈ Finset.Icc c_cell b_cell, ∑ P_star ∈ smallPrimesAt h z,
        if P_star.val ∣ B.val then (1 : ℂ) else 0) -
      1 +
      (phiD c_cell (shape B.val) : ℂ) -
      (phiE n c_cell b_cell (shape B.val) : ℂ) := by
  rw [← dswMu_eq_moebius_of_squarefree hBsq,
    sum_smallPrimesAt_dvd_eq_countP B.2.1 hBsq hBcop]
  have hB_mem_M : B.val ∈ dswM K (n - u') := mem_dswM_iff.mpr B.2
  have hl_iff : B.val ∈ large h n u' c_cell ↔ ¬ ∃ m ∈ shape B.val, m < c_cell := by
    unfold large
    rw [mem_filter]
    simp only [hB_mem_M, hBsq, hBcop, true_and]
    exact ⟨fun h ⟨m, hm, hlt⟩ => not_lt_of_ge (h m hm) hlt,
      fun h m hm => le_of_not_gt fun hlt => h ⟨m, hm, hlt⟩⟩
  have hsum_le : (shape B.val).sum ≤ n := by
    rw [(sum_shape B.2.1).trans B.2.2]
    omega
  by_cases hl : B.val ∈ large h n u' c_cell
  · have hno : ¬ ∃ m ∈ shape B.val, m < c_cell := hl_iff.mp hl
    have hall : ∀ m ∈ shape B.val, c_cell ≤ m := fun m hm =>
      le_of_not_gt fun hlt => hno ⟨m, hm, hlt⟩
    have hD0 : phiD c_cell (shape B.val) = 0 := by unfold phiD; rw [ite_eq_right hno]
    have hE0 : phiE n c_cell b_cell (shape B.val) = 0 := by
      unfold phiE; rw [ite_eq_right (fun hc => hno hc.1)]
    have hcp_eq :
        (shape B.val).countP (fun z => c_cell ≤ z ∧ z ≤ b_cell) =
          (shape B.val).countP (fun (z : ℕ) => z ≤ b_cell) := by
      have hall' : ∀ z ∈ shape B.val,
          (c_cell ≤ z ∧ z ≤ b_cell) ↔ z ≤ b_cell := by
        intro z hz
        exact ⟨fun h => h.2, fun h => ⟨hall z hz, h⟩⟩
      rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
      congr 1
      exact Multiset.filter_congr hall'
    rw [ite_eq_left hl, hD0, hE0, Complex.ofReal_zero, mainWeight_eq_countP_nat, ← hcp_eq]
    ring
  · have hex : ∃ m ∈ shape B.val, m < c_cell := Classical.not_not.mp (mt hl_iff.mpr hl)
    have hD1 : (phiD c_cell (shape B.val) : ℂ) = dswMu K B.val + 1 := by
      unfold phiD dswMu
      rw [ite_eq_left hex]
      unfold shape
      rw [Multiset.card_map]
      push_cast
      rfl
    have hE1 : (phiE n c_cell b_cell (shape B.val) : ℂ) =
        2 * (((shape B.val).countP (fun z => c_cell ≤ z ∧ z ≤ b_cell) : ℕ) : ℂ) := by
      unfold phiE
      rw [ite_eq_left ⟨hex, hsum_le, hn10⟩]
      push_cast
      rfl
    rw [ite_eq_right hl, hD1, hE1]
    ring

/-! ## Section 3: Non-Squarefree Set `BadG` and Relaxation of `A`, `B`, `C` -/

def badGSet (n y : ℕ) (h : K[X]) : Finset (OddTwin.M K n) :=
  (Finset.univ : Finset (OddTwin.M K n)).filter fun G =>
    smallAvoid K y ((G.val - h) * G.val) ∧ ¬ Squarefree ((G.val - h) * G.val)

set_option maxHeartbeats 1500000 in
theorem card_badGSet_le {n y : ℕ} {a : K} (ha : a ≠ 0) {h : K[X]} (hh_ne : h ≠ 0)
    (hh : h - C (1 - a) * X ^ n ∈ dswV K n) :
    ((badGSet n y h).card : ℝ) ≤ ((n : ℝ) + 4) * (Fintype.card K : ℝ) ^ (n - y) := by
  let B1 := (Finset.Icc (y + 1) (n / 2)).biUnion fun d =>
    (primesAtDegree K d).biUnion fun P =>
      (Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ^ 2 ∣ G.val)
  let B2 := (Finset.Icc (y + 1) (n / 2)).biUnion fun d =>
    (primesAtDegree K d).biUnion fun P =>
      (Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ^ 2 ∣ G.val - h)
  let B3 := ((factorSet h).filter (fun P => y < P.natDegree ∧ P.natDegree ≤ n)).biUnion fun P =>
    (Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ∣ G.val)
  have hsub : badGSet n y h ⊆ B1 ∪ B2 ∪ B3 := by
    intro G hG
    obtain ⟨_, hsm, hnsq⟩ := mem_filter.mp hG
    obtain ⟨hGsub_ne, hGsub_deg⟩ := sub_h_ne_zero_and_deg ha hh G.2
    have hprod_ne : (G.val - h) * G.val ≠ 0 := mul_ne_zero hGsub_ne G.2.1.ne_zero
    have hexP : ∃ P : K[X], P.Monic ∧ Irreducible P ∧ P ^ 2 ∣ (G.val - h) * G.val := by
      rw [squarefree_iff_nodup_normalizedFactors hprod_ne] at hnsq
      have hex : ∃ P, 2 ≤ (normalizedFactors ((G.val - h) * G.val)).count P := by
        by_contra hall; push Not at hall
        apply hnsq
        rw [Multiset.nodup_iff_count_le_one]
        intro P; have := hall P; omega
      obtain ⟨P, hP2⟩ := hex
      have hPmem : P ∈ normalizedFactors ((G.val - h) * G.val) :=
        Multiset.count_pos.mp (by omega)
      have hPinfo := (Polynomial.mem_normalizedFactors_iff hprod_ne).mp hPmem
      have hP2_dvd : P ^ 2 ∣ (G.val - h) * G.val := by
        have hsub_m : Multiset.replicate 2 P ≤ normalizedFactors ((G.val - h) * G.val) :=
          Multiset.le_iff_count.mpr fun q => by
            rw [Multiset.count_replicate]; split_ifs with hq
            · subst hq; exact hP2
            · exact Nat.zero_le _
        have hpd := Multiset.prod_dvd_prod_of_le hsub_m
        rw [Multiset.prod_replicate] at hpd
        exact hpd.trans (UniqueFactorizationMonoid.prod_normalizedFactors hprod_ne).dvd
      exact ⟨P, hPinfo.2.1, hPinfo.1, hP2_dvd⟩
    obtain ⟨P, hPm, hPi, hP2⟩ := hexP
    have hP_gt : y < P.natDegree := by
      by_contra hle; push Not at hle
      exact hsm P (mem_smallPrimes.mpr ⟨hPm, hPi, hle⟩)
        ((dvd_pow_self P (by decide : 2 ≠ 0)).trans hP2)
    have hPp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
    by_cases h1 : P ^ 2 ∣ G.val
    · have hd : P.natDegree ≤ n / 2 := by
        have := Polynomial.natDegree_le_of_dvd h1 G.2.1.ne_zero
        rw [Polynomial.natDegree_pow, G.2.2] at this; omega
      exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨P.natDegree,
        mem_Icc.mpr ⟨by omega, hd⟩, mem_biUnion.mpr ⟨P,
          mem_primesAtDegree_iff.mpr ⟨hPm, rfl, hPi⟩, mem_filter.mpr ⟨mem_univ _, h1⟩⟩⟩))
    · by_cases h2 : P ^ 2 ∣ G.val - h
      · have hd : P.natDegree ≤ n / 2 := by
          have := Polynomial.natDegree_le_of_dvd h2 hGsub_ne
          rw [Polynomial.natDegree_pow, hGsub_deg] at this; omega
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨P.natDegree,
          mem_Icc.mpr ⟨by omega, hd⟩, mem_biUnion.mpr ⟨P,
            mem_primesAtDegree_iff.mpr ⟨hPm, rfl, hPi⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩⟩))
      · have hP_both : P ∣ G.val - h ∧ P ∣ G.val := by
          have hP1 : P ∣ (G.val - h) * G.val := (dvd_pow_self P (by decide : 2 ≠ 0)).trans hP2
          rcases hPp.dvd_or_dvd hP1 with hA | hB
          · refine ⟨hA, ?_⟩
            obtain ⟨q, hq⟩ := hA
            have hP_qG : P ∣ q * G.val := by
              obtain ⟨r, hr⟩ := hP2
              refine ⟨r, mul_left_cancel₀ hPm.ne_zero ?_⟩
              calc P * (q * G.val) = (P * q) * G.val := by ring
                _ = (G.val - h) * G.val := by rw [← hq]
                _ = P ^ 2 * r := hr
                _ = P * (P * r) := by ring
            rcases hPp.dvd_or_dvd hP_qG with hPq | hPG
            · exfalso; apply h2; obtain ⟨s, hs⟩ := hPq; exact ⟨s, by rw [hq, hs]; ring⟩
            · exact hPG
          · refine ⟨?_, hB⟩
            obtain ⟨q, hq⟩ := hB
            have hP_qA : P ∣ (G.val - h) * q := by
              obtain ⟨r, hr⟩ := hP2
              refine ⟨r, mul_left_cancel₀ hPm.ne_zero ?_⟩
              calc P * ((G.val - h) * q) = (G.val - h) * (P * q) := by ring
                _ = (G.val - h) * G.val := by rw [← hq]
                _ = P ^ 2 * r := hr
                _ = P * (P * r) := by ring
            rcases hPp.dvd_or_dvd hP_qA with hPA | hPq
            · exact hPA
            · exfalso; apply h1; obtain ⟨s, hs⟩ := hPq; exact ⟨s, by rw [hq, hs]; ring⟩
        have hPh : P ∣ h := by
          have : h = G.val - (G.val - h) := by ring
          rw [this]; exact dvd_sub hP_both.2 hP_both.1
        have hPd_le : P.natDegree ≤ n := by
          have := Polynomial.natDegree_le_of_dvd hP_both.2 G.2.1.ne_zero; rwa [G.2.2] at this
        exact mem_union_right _ (mem_biUnion.mpr ⟨P, mem_filter.mpr
          ⟨(mem_factorSet hh_ne).mpr ⟨hPi, hPm, hPh⟩, hP_gt, hPd_le⟩,
          mem_filter.mpr ⟨mem_univ _, hP_both.2⟩⟩)
  have hq2 : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  have hB1 : (B1.card : ℝ) ≤ 2 * (Fintype.card K : ℝ) ^ (n - y) := by
    have h1 : B1.card ≤ ∑ d ∈ Finset.Icc (y + 1) (n / 2), (Fintype.card K) ^ (n - d) := by
      calc
        B1.card ≤ ∑ d ∈ Finset.Icc (y + 1) (n / 2),
            ((primesAtDegree K d).biUnion fun P =>
              (Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ^ 2 ∣ G.val)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ d ∈ Finset.Icc (y + 1) (n / 2), ∑ P ∈ primesAtDegree K d,
            ((Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ^ 2 ∣ G.val)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ d ∈ Finset.Icc (y + 1) (n / 2), (Fintype.card K) ^ (n - d) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_half : 2 * d ≤ n := by have := (mem_Icc.mp hd).2; omega
          have hpt : ∀ P ∈ primesAtDegree K d,
              ((Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ^ 2 ∣ G.val)).card =
                (Fintype.card K) ^ (n - 2 * d) := fun P hP => by
            obtain ⟨hPm, hPd, _⟩ := mem_primesAtDegree_iff.mp hP
            have hP2m : (P ^ 2).Monic := hPm.pow 2
            have hP2d : (P ^ 2).natDegree = 2 * d := by rw [Polynomial.natDegree_pow, hPd]
            rw [card_M_dvd_eq hP2m (by omega), hP2d]
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
          have hpi : (primesAtDegree K d).card ≤ (Fintype.card K) ^ d := by
            have hsub_M : primesAtDegree K d ⊆
                (Finset.univ : Finset (OddTwin.M K d)).image Subtype.val :=
              Finset.filter_subset _ _
            calc
              (primesAtDegree K d).card ≤
                  ((Finset.univ : Finset (OddTwin.M K d)).image Subtype.val).card :=
                Finset.card_le_card hsub_M
              _ ≤ (Finset.univ : Finset (OddTwin.M K d)).card := Finset.card_image_le
              _ = (Fintype.card K) ^ d := by rw [Finset.card_univ, OddTwin.card_M K d]
          calc
            (primesAtDegree K d).card * (Fintype.card K) ^ (n - 2 * d)
              ≤ (Fintype.card K) ^ d * (Fintype.card K) ^ (n - 2 * d) :=
                Nat.mul_le_mul_right _ hpi
            _ = (Fintype.card K) ^ (n - d) := by rw [← pow_add]; congr 1; omega
    have hgeom : (∑ d ∈ Finset.Icc (y + 1) (n / 2), ((Fintype.card K : ℝ) ^ (n - d))) ≤
        2 * (Fintype.card K : ℝ) ^ (n - y) := by
      have hstep : ∀ d ∈ Finset.Icc (y + 1) (n / 2),
          (Fintype.card K : ℝ) ^ (n - d) ≤
            (Fintype.card K : ℝ) ^ (n - y) * ((1 / 2 : ℝ) ^ (d - y)) := fun d hd => by
        have hdn : d ≤ n := by have := (mem_Icc.mp hd).2; omega
        have hdy : y < d := by have := (mem_Icc.mp hd).1; omega
        have hq_pow : (2 : ℝ) ^ (d - y) ≤ (Fintype.card K : ℝ) ^ (d - y) :=
          pow_le_pow_left₀ (by norm_num) hq2 _
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        calc
          (Fintype.card K : ℝ) ^ (n - d) * (2 : ℝ) ^ (d - y)
            ≤ (Fintype.card K : ℝ) ^ (n - d) * (Fintype.card K : ℝ) ^ (d - y) :=
              mul_le_mul_of_nonneg_left hq_pow (by positivity)
          _ = (Fintype.card K : ℝ) ^ (n - y) := by rw [← pow_add]; congr 1; omega
      calc
        ∑ d ∈ Finset.Icc (y + 1) (n / 2), (Fintype.card K : ℝ) ^ (n - d)
          ≤ ∑ d ∈ Finset.Icc (y + 1) (n / 2),
              (Fintype.card K : ℝ) ^ (n - y) * (1 / 2 : ℝ) ^ (d - y) :=
            Finset.sum_le_sum hstep
        _ = (Fintype.card K : ℝ) ^ (n - y) *
              ∑ d ∈ Finset.Icc (y + 1) (n / 2), (1 / 2 : ℝ) ^ (d - y) :=
            (Finset.mul_sum ..).symm
        _ ≤ (Fintype.card K : ℝ) ^ (n - y) * ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinj : (Finset.Icc (y + 1) (n / 2)).image (fun d => d - y) ⊆
                Finset.range (n + 1) := by
              intro k hk; obtain ⟨d, hd, rfl⟩ := mem_image.mp hk
              have := (mem_Icc.mp hd).2; exact mem_range.mpr (by omega)
            have heq : (∑ d ∈ Finset.Icc (y + 1) (n / 2), (1 / 2 : ℝ) ^ (d - y)) =
                ∑ k ∈ (Finset.Icc (y + 1) (n / 2)).image (fun d => d - y), (1 / 2 : ℝ) ^ k := by
              rw [Finset.sum_image]
              intro d₁ h₁ d₂ h₂ h
              simp only [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂
              dsimp only at h; omega
            rw [heq]
            exact Finset.sum_le_sum_of_subset_of_nonneg hinj fun _ _ _ => by positivity
        _ ≤ (Fintype.card K : ℝ) ^ (n - y) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
            have hrew : ((1 / 2 : ℝ) ^ (n + 1) - 1) / ((1 / 2 : ℝ) - 1) =
                2 - 2 * (1 / 2 : ℝ) ^ (n + 1) := by ring
            linarith
        _ = 2 * (Fintype.card K : ℝ) ^ (n - y) := mul_comm _ _
    exact (by exact_mod_cast h1 : (B1.card : ℝ) ≤ _).trans hgeom
  have hB2 : (B2.card : ℝ) ≤ 2 * (Fintype.card K : ℝ) ^ (n - y) := by
    have hcard_eq : B2.card = B1.card := by
      refine Finset.card_bij (fun G _ => ⟨C a⁻¹ * (G.val - h), inv_affine_mem_M ha hh G.2⟩)
        ?_ ?_ ?_
      · intro G hG
        obtain ⟨d, hd, hG1⟩ := mem_biUnion.mp hG
        obtain ⟨P, hP, hfilt⟩ := mem_biUnion.mp hG1
        have hP2 : P ^ 2 ∣ G.val - h := (mem_filter.mp hfilt).2
        exact mem_biUnion.mpr ⟨d, hd, mem_biUnion.mpr ⟨P, hP,
          mem_filter.mpr ⟨mem_univ _, dvd_mul_of_dvd_right hP2 _⟩⟩⟩
      · intro G₁ _ G₂ _ heq
        have hval : C a⁻¹ * (G₁.val - h) = C a⁻¹ * (G₂.val - h) := congrArg Subtype.val heq
        have hsub : G₁.val - h = G₂.val - h :=
          mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (inv_ne_zero ha)) hval
        exact Subtype.ext (by linear_combination hsub)
      · intro F hF
        obtain ⟨d, hd, hF1⟩ := mem_biUnion.mp hF
        obtain ⟨P, hP, hfilt⟩ := mem_biUnion.mp hF1
        have hP2 : P ^ 2 ∣ F.val := (mem_filter.mp hfilt).2
        refine ⟨⟨C a * F.val + h, affine_mem_M hh F.2⟩,
          mem_biUnion.mpr ⟨d, hd, mem_biUnion.mpr ⟨P, hP, mem_filter.mpr ⟨mem_univ _, by
            rw [add_sub_cancel_right]; exact dvd_mul_of_dvd_right hP2 _⟩⟩⟩, Subtype.ext ?_⟩
        show C a⁻¹ * (C a * F.val + h - h) = F.val
        rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
    rw [hcard_eq]; exact hB1
  have hB3 : (B3.card : ℝ) ≤ (n : ℝ) * (Fintype.card K : ℝ) ^ (n - y) := by
    have hh_deg : h.natDegree ≤ n := DswBreach.Affine.shift_size hh
    have hfac_card : ((factorSet h).filter (fun P => y < P.natDegree ∧ P.natDegree ≤ n)).card ≤ n := by
      have hsum_deg : (∑ P ∈ factorSet h, P.natDegree) ≤ h.natDegree := by
        have hprod_dvd : (∏ P ∈ factorSet h, P) ∣ h := by
          have hsub_m : (factorSet h).val ≤ normalizedFactors h := by
            unfold factorSet; rw [Multiset.toFinset_val]; exact Multiset.dedup_le _
          have hpd := Multiset.prod_dvd_prod_of_le hsub_m
          rw [show (∏ P ∈ factorSet h, P) = (factorSet h).val.prod by simp [Finset.prod_val]]
          exact hpd.trans (UniqueFactorizationMonoid.prod_normalizedFactors hh_ne).dvd
        have hmon : ∀ P ∈ factorSet h, P.Monic := fun P hP => ((mem_factorSet hh_ne).mp hP).2.1
        rw [← Polynomial.natDegree_prod_of_monic _ _ hmon]
        exact Polynomial.natDegree_le_of_dvd hprod_dvd hh_ne
      have hcard_le_sum : (factorSet h).card ≤ ∑ P ∈ factorSet h, P.natDegree := by
        calc
          (factorSet h).card = ∑ _P ∈ factorSet h, 1 := by simp
          _ ≤ ∑ P ∈ factorSet h, P.natDegree := Finset.sum_le_sum fun P hP =>
              ((mem_factorSet hh_ne).mp hP).1.natDegree_pos
      exact (Finset.card_filter_le _ _).trans (hcard_le_sum.trans (hsum_deg.trans hh_deg))
    have h1 : B3.card ≤ ((factorSet h).filter (fun P => y < P.natDegree ∧ P.natDegree ≤ n)).card *
        (Fintype.card K) ^ (n - y) := by
      calc
        B3.card ≤ ∑ P ∈ (factorSet h).filter (fun P => y < P.natDegree ∧ P.natDegree ≤ n),
            ((Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ∣ G.val)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _P ∈ (factorSet h).filter (fun P => y < P.natDegree ∧ P.natDegree ≤ n),
            (Fintype.card K) ^ (n - y) := by
          refine Finset.sum_le_sum fun P hP => ?_
          obtain ⟨hPf, hPgt, hPle⟩ := mem_filter.mp hP
          have hPm := ((mem_factorSet hh_ne).mp hPf).2.1
          rw [card_M_dvd_eq hPm hPle]
          exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
        _ = _ := by simp
    exact_mod_cast h1.trans (Nat.mul_le_mul_right _ hfac_card)
  have hcard_tot : (badGSet n y h).card ≤ B1.card + B2.card + B3.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hR : ((badGSet n y h).card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
    exact_mod_cast hcard_tot
  linarith

theorem smallAvoid_of_not_bad2Way {y : ℕ} {h M_mult U_val : K[X]}
    (hM_sm : smallAvoid K y M_mult)
    (hno : ∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h M_mult U_val P) :
    smallAvoid K y ((M_mult * U_val - h) * (M_mult * U_val)) := by
  intro P hP hdvd
  have hPp := UniqueFactorizationMonoid.irreducible_iff_prime.mp (mem_smallPrimes.mp hP).2.1
  rcases hPp.dvd_or_dvd hdvd with hsub | hMU
  · by_cases hPh : P ∣ h
    · have hPMU : P ∣ M_mult * U_val := by
        have : M_mult * U_val = (M_mult * U_val - h) + h := by ring
        rw [this]; exact dvd_add hsub hPh
      rcases hPp.dvd_or_dvd hPMU with hPM | hPU
      · exact hM_sm P hP hPM
      · exact hno P hP (Or.inl hPU)
    · exact hno P hP (Or.inr ⟨hPh, hsub⟩)
  · rcases hPp.dvd_or_dvd hMU with hPM | hPU
    · exact hM_sm P hP hPM
    · exact hno P hP (Or.inl hPU)

theorem A0Good_and_not_bad2Way_of_dswRough {n v' y : ℕ} {h M_mult U_val : K[X]}
    (A₀ : OddTwin.M K (n - v')) (hAdvd : A₀.val ∣ M_mult * U_val - h)
    (hr : dswRough K y ((M_mult * U_val - h) * (M_mult * U_val))) :
    A₀ ∈ A0Good K (n - v') y h ∧ ∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h M_mult U_val P := by
  obtain ⟨hsq, hno⟩ := dswRough_iff.mp hr
  have hA_prod : A₀.val ∣ (M_mult * U_val - h) * (M_mult * U_val) :=
    hAdvd.trans (dvd_mul_right _ _)
  refine ⟨mem_filter.mpr ⟨mem_univ _, hsq.squarefree_of_dvd hA_prod,
    fun P hP hPA => hno P hP (hPA.trans hA_prod), ?_⟩, ?_⟩
  · by_contra hnc
    have hg_nu : ¬ IsUnit (EuclideanDomain.gcd A₀.val h) := by
      rintro ⟨u, hu⟩
      apply hnc
      refine ⟨EuclideanDomain.gcdA A₀.val h * (u⁻¹ : K[X]ˣ).val,
        EuclideanDomain.gcdB A₀.val h * (u⁻¹ : K[X]ˣ).val, ?_⟩
      calc
        EuclideanDomain.gcdA A₀.val h * (u⁻¹ : K[X]ˣ).val * A₀.val +
            EuclideanDomain.gcdB A₀.val h * (u⁻¹ : K[X]ˣ).val * h
          = (A₀.val * EuclideanDomain.gcdA A₀.val h + h * EuclideanDomain.gcdB A₀.val h) *
              (u⁻¹ : K[X]ˣ).val := by ring
        _ = EuclideanDomain.gcd A₀.val h * (u⁻¹ : K[X]ˣ).val := by
              rw [← EuclideanDomain.gcd_eq_gcd_ab]
        _ = (u : K[X]ˣ).val * (u⁻¹ : K[X]ˣ).val := by rw [hu]
        _ = 1 := Units.mul_inv u
    have hg_ne : EuclideanDomain.gcd A₀.val h ≠ 0 := fun h0 =>
      A₀.2.1.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left A₀.val h))
    obtain ⟨P, hPi, hPg⟩ := WfDvdMonoid.exists_irreducible_factor hg_nu hg_ne
    have hPA : P ∣ A₀.val := hPg.trans (EuclideanDomain.gcd_dvd_left A₀.val h)
    have hPh : P ∣ h := hPg.trans (EuclideanDomain.gcd_dvd_right A₀.val h)
    have hP_sub : P ∣ M_mult * U_val - h := hPA.trans hAdvd
    have hP_MU : P ∣ M_mult * U_val := by
      have : M_mult * U_val = (M_mult * U_val - h) + h := by ring
      rw [this]; exact dvd_add hP_sub hPh
    exact hPi.not_isUnit (hsq P (mul_dvd_mul hP_sub hP_MU))
  · intro P hP hb
    rcases hb with hPU | ⟨_, hPsub⟩
    · exact hno P hP (hPU.trans ((dvd_mul_left U_val M_mult).trans (dvd_mul_left _ _)))
    · exact hno P hP (hPsub.trans (dvd_mul_right _ _))

theorem M_A0Good_of_dswRough {d y : ℕ} {h U_val : K[X]} (J : OddTwin.M K d)
    (hr : dswRough K y ((J.val * U_val - h) * (J.val * U_val))) :
    J ∈ A0Good K d y h := by
  obtain ⟨hsq, hno⟩ := dswRough_iff.mp hr
  have hJ_prod : J.val ∣ (J.val * U_val - h) * (J.val * U_val) :=
    (dvd_mul_right J.val U_val).trans (dvd_mul_left _ _)
  refine mem_filter.mpr ⟨mem_univ _, hsq.squarefree_of_dvd hJ_prod,
    fun P hP hPJ => hno P hP (hPJ.trans hJ_prod), ?_⟩
  by_contra hnc
  have hg_nu : ¬ IsUnit (EuclideanDomain.gcd J.val h) := by
    rintro ⟨u, hu⟩
    apply hnc
    refine ⟨EuclideanDomain.gcdA J.val h * (u⁻¹ : K[X]ˣ).val,
      EuclideanDomain.gcdB J.val h * (u⁻¹ : K[X]ˣ).val, ?_⟩
    calc
      EuclideanDomain.gcdA J.val h * (u⁻¹ : K[X]ˣ).val * J.val +
          EuclideanDomain.gcdB J.val h * (u⁻¹ : K[X]ˣ).val * h
        = (J.val * EuclideanDomain.gcdA J.val h + h * EuclideanDomain.gcdB J.val h) *
            (u⁻¹ : K[X]ˣ).val := by ring
      _ = EuclideanDomain.gcd J.val h * (u⁻¹ : K[X]ˣ).val := by
            rw [← EuclideanDomain.gcd_eq_gcd_ab]
      _ = (u : K[X]ˣ).val * (u⁻¹ : K[X]ˣ).val := by rw [hu]
      _ = 1 := Units.mul_inv u
  have hg_ne : EuclideanDomain.gcd J.val h ≠ 0 := fun h0 =>
    J.2.1.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left J.val h))
  obtain ⟨P, hPi, hPg⟩ := WfDvdMonoid.exists_irreducible_factor hg_nu hg_ne
  have hPJ : P ∣ J.val := hPg.trans (EuclideanDomain.gcd_dvd_left J.val h)
  have hPh : P ∣ h := hPg.trans (EuclideanDomain.gcd_dvd_right J.val h)
  have hP_JU : P ∣ J.val * U_val := hPJ.trans (dvd_mul_right J.val U_val)
  have hP_sub : P ∣ J.val * U_val - h := dvd_sub hP_JU hPh
  exact hPi.not_isUnit (hsq P (mul_dvd_mul hP_sub hP_JU))

theorem badG_triple_count {n v' u' y : ℕ} (hu' : u' ≤ n)
    {a : K} (ha : a ≠ 0) {h : K[X]} (hh_ne : h ≠ 0) (hh : h - C (1 - a) * X ^ n ∈ dswV K n)
    {Cdiv ε₁ : ℝ} (_hCdiv : 1 ≤ Cdiv) (_hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : K[X], f ≠ 0 →
      ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    let BadT := (Finset.univ : Finset (OddTwin.M K (n - v') × OddTwin.M K u' × OddTwin.M K (n - u'))).filter
      fun t => t.1.val ∣ t.2.1.val * t.2.2.val - h ∧
        smallAvoid K y ((t.2.1.val * t.2.2.val - h) * (t.2.1.val * t.2.2.val)) ∧
        ¬ Squarefree ((t.2.1.val * t.2.2.val - h) * (t.2.1.val * t.2.2.val))
    (BadT.card : ℝ) ≤
      ((n : ℝ) + 4) * Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) *
        (Fintype.card K : ℝ) ^ (n - y) := by
  intro BadT
  have hq_pos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  let proj : OddTwin.M K (n - v') × OddTwin.M K u' × OddTwin.M K (n - u') → OddTwin.M K n :=
    fun t => ⟨t.2.1.val * t.2.2.val, t.2.1.2.1.mul t.2.2.2.1,
      by rw [t.2.1.2.1.natDegree_mul t.2.2.2.1, t.2.1.2.2, t.2.2.2.2]; omega⟩
  have hmaps : ∀ t ∈ BadT, proj t ∈ badGSet n y h := fun t ht => by
    obtain ⟨_, _, hsm, hnsq⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_univ _, hsm, hnsq⟩
  have hfiber : ∀ G ∈ badGSet n y h,
      ((BadT.filter (fun t => proj t = G)).card : ℝ) ≤
        Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) := by
    intro G _
    obtain ⟨hGsub_ne, hGsub_deg⟩ := sub_h_ne_zero_and_deg ha hh G.2
    let S := BadT.filter (fun t => proj t = G)
    let T := monicDivisors (G.val - h) ×ˢ monicDivisors G.val
    have hm : Set.MapsTo
        (fun t : OddTwin.M K (n - v') × OddTwin.M K u' × OddTwin.M K (n - u') => (t.1.val, t.2.1.val))
        (S : Set _) (T : Set _) := by
      intro t ht
      obtain ⟨hbt, hJC⟩ := mem_filter.mp ht
      have hJCv : t.2.1.val * t.2.2.val = G.val := congrArg Subtype.val hJC
      have hAdvd : t.1.val ∣ G.val - h := hJCv ▸ (mem_filter.mp hbt).2.1
      have hJdvd : t.2.1.val ∣ G.val := hJCv ▸ dvd_mul_right t.2.1.val t.2.2.val
      exact mem_product.mpr ⟨(mem_monicDivisors_iff hGsub_ne).mpr ⟨t.1.2.1, hAdvd⟩,
        (mem_monicDivisors_iff G.2.1.ne_zero).mpr ⟨t.2.1.2.1, hJdvd⟩⟩
    have hinj : Set.InjOn
        (fun t : OddTwin.M K (n - v') × OddTwin.M K u' × OddTwin.M K (n - u') => (t.1.val, t.2.1.val))
        (S : Set _) := by
      intro t₁ h₁ t₂ h₂ heq
      have hA : t₁.1 = t₂.1 := Subtype.ext (congrArg Prod.fst heq)
      have hJ : t₁.2.1 = t₂.2.1 := Subtype.ext (congrArg Prod.snd heq)
      have hJC1 : t₁.2.1.val * t₁.2.2.val = G.val := congrArg Subtype.val (mem_filter.mp h₁).2
      have hJC2 : t₂.2.1.val * t₂.2.2.val = G.val := congrArg Subtype.val (mem_filter.mp h₂).2
      have hC : t₁.2.2 = t₂.2.2 :=
        Subtype.ext (mul_left_cancel₀ t₁.2.1.2.1.ne_zero (by rw [hJC1, ← hJC2, hJ]))
      exact Prod.ext hA (Prod.ext hJ hC)
    have hcard : S.card ≤ (monicDivisors (G.val - h)).card * (monicDivisors G.val).card :=
      (Finset.card_le_card_of_injOn _ hm hinj).trans_eq (Finset.card_product _ _)
    have h1 : ((monicDivisors (G.val - h)).card : ℝ) ≤
        Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ)) := by
      simpa only [hGsub_deg] using hdiv (G.val - h) hGsub_ne
    have h2 : ((monicDivisors G.val).card : ℝ) ≤
        Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ)) := by
      simpa only [G.2.2] using hdiv G.val G.2.1.ne_zero
    calc
      (S.card : ℝ) ≤ ((monicDivisors (G.val - h)).card : ℝ) * ((monicDivisors G.val).card : ℝ) := by
        exact_mod_cast hcard
      _ ≤ (Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ))) *
            (Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ))) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = Cdiv ^ 2 * ((Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ)) *
            (Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ))) := by ring
      _ = Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) := by
          rw [← Real.rpow_add hq_pos]; congr 2; ring
  have hpart : (BadT.card : ℝ) =
      ∑ G ∈ badGSet n y h, ((BadT.filter (fun t => proj t = G)).card : ℝ) := by
    have hnat : BadT.card = ∑ G ∈ badGSet n y h, (BadT.filter (fun t => proj t = G)).card := by
      rw [← Finset.card_biUnion (fun G₁ _ G₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 =>
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
      congr 1; ext t; simp only [mem_biUnion, mem_filter]
      exact ⟨fun ht => ⟨proj t, hmaps t ht, ht, rfl⟩, fun ⟨_, _, ht, _⟩ => ht⟩
    exact_mod_cast hnat
  rw [hpart]
  calc
    ∑ G ∈ badGSet n y h, ((BadT.filter (fun t => proj t = G)).card : ℝ)
      ≤ ∑ _G ∈ badGSet n y h, Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) :=
        Finset.sum_le_sum hfiber
    _ = ((badGSet n y h).card : ℝ) * (Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ))) := by
        simp
    _ ≤ (((n : ℝ) + 4) * (Fintype.card K : ℝ) ^ (n - y)) *
          (Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right (card_badGSet_le ha hh_ne hh) (by positivity)
    _ = ((n : ℝ) + 4) * Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) *
          (Fintype.card K : ℝ) ^ (n - y) := by ring

set_option maxHeartbeats 2000000 in
theorem cellRawSum_decomp_approx {n y c_cell b_cell : ℕ} {V_sub U_sub : Finset ℕ}
    (hyc : y < c_cell) (hn10 : n < 10 * c_cell)
    (hV : V_sub ⊆ Finset.range (n + 1)) (hU : U_sub ⊆ Finset.range (n + 1))
    (hu_b : ∀ u' ∈ U_sub, u' + b_cell ≤ n)
    {a : K} (ha : a ≠ 0) {h : K[X]} (hh_ne : h ≠ 0) (hh : h - C (1 - a) * X ^ n ∈ dswV K n)
    {Cdiv ε₁ : ℝ} (hCdiv : 1 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : K[X], f ≠ 0 →
      ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    ‖cellRawSum K n y V_sub U_sub h -
        (cellRelaxSum n y c_cell b_cell V_sub U_sub h +
          cofactorSliceSum K n y V_sub U_sub h (phiD c_cell) -
          cofactorSliceSum K n y V_sub U_sub h (phiE n c_cell b_cell))‖ ≤
      43 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 4) * Cdiv ^ 2 *
        (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) * (Fintype.card K : ℝ) ^ (n - y) := by
  let E_slice : ℝ := ((n : ℝ) + 4) * Cdiv ^ 2 *
    (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) * (Fintype.card K : ℝ) ^ (n - y)
  have hE_nn : 0 ≤ E_slice := by dsimp only [E_slice]; positivity
  -- Rewrite the difference sum slice-by-slice over `(v', u') ∈ V_sub × U_sub`!
  have hrew :
      cellRawSum K n y V_sub U_sub h -
          (cellRelaxSum n y c_cell b_cell V_sub U_sub h +
            cofactorSliceSum K n y V_sub U_sub h (phiD c_cell) -
            cofactorSliceSum K n y V_sub U_sub h (phiE n c_cell b_cell)) =
        ∑ v' ∈ V_sub, ∑ u' ∈ U_sub,
          ((∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
              if A₀.val ∣ J.val * B.val - h ∧
                  dswRough K y ((J.val * B.val - h) * (J.val * B.val)) then
                (OddTwin.moebius K A₀.val : ℂ) *
                  ((OddTwin.moebius K B.val : ℂ) -
                    (phiD c_cell (shape B.val) : ℂ) +
                    (phiE n c_cell b_cell (shape B.val) : ℂ))
              else 0) -
            (sliceRelaxA n y c_cell b_cell v' u' h +
              2 * (∑ z ∈ Finset.Icc c_cell b_cell, sliceRelaxB n y v' u' z h) -
              sliceRelaxC n y v' u' h)) := by
    unfold cellRawSum cellRelaxSum cofactorSliceSum shape
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun u' _ => ?_
    have h1 :
        (∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
            if A₀.val ∣ J.val * B.val - h ∧
                dswRough K y ((J.val * B.val - h) * (J.val * B.val)) then
              (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K B.val : ℂ) else 0) -
          (∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
              if A₀.val ∣ J.val * B.val - h ∧
                  dswRough K y ((J.val * B.val - h) * (J.val * B.val)) then
                (OddTwin.moebius K A₀.val : ℂ) *
                  (phiD c_cell ((normalizedFactors B.val).map Polynomial.natDegree) : ℂ) else 0) +
          (∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
              if A₀.val ∣ J.val * B.val - h ∧
                  dswRough K y ((J.val * B.val - h) * (J.val * B.val)) then
                (OddTwin.moebius K A₀.val : ℂ) *
                  (phiE n c_cell b_cell ((normalizedFactors B.val).map Polynomial.natDegree) : ℂ)
              else 0) =
          ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
            if A₀.val ∣ J.val * B.val - h ∧
                dswRough K y ((J.val * B.val - h) * (J.val * B.val)) then
              (OddTwin.moebius K A₀.val : ℂ) *
                ((OddTwin.moebius K B.val : ℂ) -
                  (phiD c_cell ((normalizedFactors B.val).map Polynomial.natDegree) : ℂ) +
                  (phiE n c_cell b_cell ((normalizedFactors B.val).map Polynomial.natDegree) : ℂ))
            else 0 := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_
      split_ifs <;> ring
    linear_combination h1
  rw [hrew]
  -- Bound each slice `(v', u')` by `43 * E_slice`!
  have hslice_bd : ∀ v' ∈ V_sub, ∀ u' ∈ U_sub,
      ‖(∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
            if A₀.val ∣ J.val * B.val - h ∧
                dswRough K y ((J.val * B.val - h) * (J.val * B.val)) then
              (OddTwin.moebius K A₀.val : ℂ) *
                ((OddTwin.moebius K B.val : ℂ) -
                  (phiD c_cell (shape B.val) : ℂ) +
                  (phiE n c_cell b_cell (shape B.val) : ℂ))
            else 0) -
          (sliceRelaxA n y c_cell b_cell v' u' h +
            2 * (∑ z ∈ Finset.Icc c_cell b_cell, sliceRelaxB n y v' u' z h) -
            sliceRelaxC n y v' u' h)‖ ≤ 43 * E_slice := by
    intro v' _ u' hu'
    have hu'n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp (hU hu'))
    have hub : u' + b_cell ≤ n := hu_b u' hu'
    let BadT := (Finset.univ : Finset (OddTwin.M K (n - v') × OddTwin.M K u' × OddTwin.M K (n - u'))).filter
      fun t => t.1.val ∣ t.2.1.val * t.2.2.val - h ∧
        smallAvoid K y ((t.2.1.val * t.2.2.val - h) * (t.2.1.val * t.2.2.val)) ∧
        ¬ Squarefree ((t.2.1.val * t.2.2.val - h) * (t.2.1.val * t.2.2.val))
    have hBadT_le : (BadT.card : ℝ) ≤ E_slice :=
      badG_triple_count hu'n ha hh_ne hh hCdiv hε₁ hdiv
    -- Apply `moebius_five_term_split` to split the exact `(A₀, J, B)` sum into `exA + 2 * exB - exC`!
    let exA : ℂ := ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
      if A₀.val ∣ J.val * B.val - h ∧ dswRough K y ((J.val * B.val - h) * (J.val * B.val)) ∧
          B.val ∈ large h n u' c_cell then
        (OddTwin.moebius K A₀.val : ℂ) * (dswMu K B.val - mainWeight b_cell B.val)
      else 0
    let exB (z : ℕ) : ℂ := ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u',
      ∑ P_star ∈ smallPrimesAt h z, ∑ B : OddTwin.M K (n - u'),
        if A₀.val ∣ J.val * B.val - h ∧ dswRough K y ((J.val * B.val - h) * (J.val * B.val)) ∧
            P_star.val ∣ B.val then
          (OddTwin.moebius K A₀.val : ℂ)
        else 0
    let exC : ℂ := ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
      if A₀.val ∣ J.val * B.val - h ∧ dswRough K y ((J.val * B.val - h) * (J.val * B.val)) then
        (OddTwin.moebius K A₀.val : ℂ)
      else 0
    have hex_split :
        (∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
            if A₀.val ∣ J.val * B.val - h ∧
                dswRough K y ((J.val * B.val - h) * (J.val * B.val)) then
              (OddTwin.moebius K A₀.val : ℂ) *
                ((OddTwin.moebius K B.val : ℂ) -
                  (phiD c_cell (shape B.val) : ℂ) +
                  (phiE n c_cell b_cell (shape B.val) : ℂ))
            else 0) =
          exA + 2 * (∑ z ∈ Finset.Icc c_cell b_cell, exB z) - exC := by
      dsimp only [exA, exB, exC]
      have hB_swap :
          (∑ z ∈ Finset.Icc c_cell b_cell,
            ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u',
              ∑ P_star ∈ smallPrimesAt h z, ∑ B : OddTwin.M K (n - u'),
                if A₀.val ∣ J.val * B.val - h ∧
                    dswRough K y ((J.val * B.val - h) * (J.val * B.val)) ∧ P_star.val ∣ B.val then
                  (OddTwin.moebius K A₀.val : ℂ) else 0) =
          ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
            if A₀.val ∣ J.val * B.val - h ∧
                dswRough K y ((J.val * B.val - h) * (J.val * B.val)) then
              (OddTwin.moebius K A₀.val : ℂ) *
                (∑ z ∈ Finset.Icc c_cell b_cell, ∑ P_star ∈ smallPrimesAt h z,
                  if P_star.val ∣ B.val then (1 : ℂ) else 0)
            else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A₀ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => ?_
        simp_rw [Finset.sum_comm (s := smallPrimesAt h _) (t := Finset.univ)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => ?_
        by_cases hc : A₀.val ∣ J.val * B.val - h ∧
            dswRough K y ((J.val * B.val - h) * (J.val * B.val))
        · rw [ite_eq_left hc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P_star _ => ?_
          by_cases hPB : P_star.val ∣ B.val
          · rw [ite_eq_left ⟨hc.1, hc.2, hPB⟩, ite_eq_left hPB, mul_one]
          · rw [ite_eq_right (fun h => hPB h.2.2), ite_eq_right hPB, mul_zero]
        · rw [ite_eq_right hc]
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩)
      rw [hB_swap]
      simp_rw [Finset.mul_sum (s := Finset.univ), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A₀ _ => Finset.sum_congr rfl fun J _ =>
        Finset.sum_congr rfl fun B _ => ?_
      by_cases hc : A₀.val ∣ J.val * B.val - h ∧
          dswRough K y ((J.val * B.val - h) * (J.val * B.val))
      · have hBgood := M_A0Good_of_dswRough B (by
          rw [mul_comm B.val J.val]; exact hc.2)
        obtain ⟨_, hBsq, _, hBcop⟩ := mem_filter.mp hBgood
        have h5 := moebius_five_term_split (b_cell := b_cell) hu'n hn10 B hBsq hBcop
        by_cases hl : B.val ∈ large h n u' c_cell
        · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2, hl⟩, ite_eq_left hc, ite_eq_left hc]
          rw [ite_eq_left hl] at h5
          linear_combination (OddTwin.moebius K A₀.val : ℂ) * h5
        · rw [ite_eq_left hc, ite_eq_right (fun h => hl h.2.2), ite_eq_left hc, ite_eq_left hc]
          rw [ite_eq_right hl] at h5
          linear_combination (OddTwin.moebius K A₀.val : ℂ) * h5
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩), ite_eq_right hc,
          ite_eq_right hc]
        ring
    rw [hex_split]
    have hdiff3 :
        (exA + 2 * (∑ z ∈ Finset.Icc c_cell b_cell, exB z) - exC) -
            (sliceRelaxA n y c_cell b_cell v' u' h +
              2 * (∑ z ∈ Finset.Icc c_cell b_cell, sliceRelaxB n y v' u' z h) -
              sliceRelaxC n y v' u' h) =
          (exA - sliceRelaxA n y c_cell b_cell v' u' h) +
            2 * (∑ z ∈ Finset.Icc c_cell b_cell, (exB z - sliceRelaxB n y v' u' z h)) -
            (exC - sliceRelaxC n y v' u' h) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hdiff3]
    -- Bound 1: `‖exA - sliceRelaxA‖ ≤ 22 * (BadT.card : ℝ)`!
    have hbdA : ‖exA - sliceRelaxA n y c_cell b_cell v' u' h‖ ≤ 22 * (BadT.card : ℝ) := by
      have hrelA :
          sliceRelaxA n y c_cell b_cell v' u' h =
            ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
              if A₀ ∈ A0Good K (n - v') y h ∧ B.val ∈ large h n u' c_cell ∧
                  A₀.val ∣ J.val * B.val - h ∧
                  (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h B.val J.val P) then
                (OddTwin.moebius K A₀.val : ℂ) * (dswMu K B.val - mainWeight b_cell B.val)
              else 0 := by
        conv_lhs =>
          unfold sliceRelaxA A0Good
          rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun A₀ _ => ?_
        by_cases hAg : Squarefree A₀.val ∧ smallAvoid K y A₀.val ∧ IsCoprime A₀.val h
        · have hAm : A₀ ∈ A0Good K (n - v') y h := mem_filter.mpr ⟨mem_univ _, hAg⟩
          rw [ite_eq_left hAg]
          have hB_bij :
              (∑ B ∈ large h n u' c_cell,
                  (dswMu K B - mainWeight b_cell B) *
                    ∑ J : OddTwin.M K u',
                      if A₀.val ∣ J.val * B - h ∧
                          (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h B J.val P) then
                        (OddTwin.moebius K A₀.val : ℂ) else 0) =
                ∑ B : OddTwin.M K (n - u'), ∑ J : OddTwin.M K u',
                  if A₀ ∈ A0Good K (n - v') y h ∧ B.val ∈ large h n u' c_cell ∧
                      A₀.val ∣ J.val * B.val - h ∧
                      (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h B.val J.val P) then
                    (OddTwin.moebius K A₀.val : ℂ) * (dswMu K B.val - mainWeight b_cell B.val)
                  else 0 := by
            have h1 :
                (∑ B ∈ large h n u' c_cell,
                    (dswMu K B - mainWeight b_cell B) *
                      ∑ J : OddTwin.M K u',
                        if A₀.val ∣ J.val * B - h ∧
                            (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h B J.val P) then
                          (OddTwin.moebius K A₀.val : ℂ) else 0) =
                  ∑ B : OddTwin.M K (n - u'),
                    if B.val ∈ large h n u' c_cell then
                      (dswMu K B.val - mainWeight b_cell B.val) *
                        ∑ J : OddTwin.M K u',
                          if A₀.val ∣ J.val * B.val - h ∧
                              (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h B.val J.val P) then
                            (OddTwin.moebius K A₀.val : ℂ) else 0
                    else 0 := by
              rw [← Finset.sum_filter]
              refine Finset.sum_bij'
                (fun B hB => ⟨B, mem_dswM_iff.mp (mem_filter.mp hB).1⟩)
                (fun B _ => B.val)
                (fun B hB => mem_filter.mpr ⟨mem_univ _, hB⟩)
                (fun B hB => (mem_filter.mp hB).2)
                (fun _ _ => rfl)
                (fun _ _ => Subtype.ext rfl)
                (fun _ _ => rfl)
            rw [h1]
            refine Finset.sum_congr rfl fun B _ => ?_
            by_cases hBl : B.val ∈ large h n u' c_cell
            · rw [ite_eq_left hBl, Finset.mul_sum]
              refine Finset.sum_congr rfl fun J _ => ?_
              by_cases hc : A₀.val ∣ J.val * B.val - h ∧
                  (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h B.val J.val P)
              · rw [ite_eq_left hc, ite_eq_left ⟨hAm, hBl, hc.1, hc.2⟩, mul_comm]
              · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.2.2.1, h.2.2.2⟩), mul_zero]
            · rw [ite_eq_right hBl]
              exact (Finset.sum_eq_zero fun J _ => ite_eq_right (fun h => hBl h.2.1)).symm
          rw [hB_bij, Finset.sum_comm]
        · have hAm : A₀ ∉ A0Good K (n - v') y h := fun h => hAg (mem_filter.mp h).2
          rw [ite_eq_right hAg]
          exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            ite_eq_right (fun h => hAm h.1)).symm
      rw [hrelA]
      dsimp only [exA]
      have hcard22 : 22 * (BadT.card : ℝ) =
          ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
            if (A₀, J, B) ∈ BadT then (22 : ℝ) else 0 := by
        have hrw : (∑ t : OddTwin.M K (n - v') × OddTwin.M K u' × OddTwin.M K (n - u'),
            if t ∈ BadT then (22 : ℝ) else 0) = 22 * (BadT.card : ℝ) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [← hrw, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
      rw [hcard22]
      simp only [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A₀ _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => ?_)))
      by_cases h1 : A₀.val ∣ J.val * B.val - h ∧
          dswRough K y ((J.val * B.val - h) * (J.val * B.val)) ∧ B.val ∈ large h n u' c_cell
      · have h2 := A0Good_and_not_bad2Way_of_dswRough A₀ (M_mult := B.val) (U_val := J.val)
          (by rw [mul_comm]; exact h1.1) (by rw [mul_comm B.val J.val]; exact h1.2.1)
        have h2' : ∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h B.val J.val P := h2.2
        rw [ite_eq_left h1, ite_eq_left ⟨h2.1, h1.2.2, h1.1, h2'⟩, sub_self, norm_zero]
        split_ifs <;> positivity
      · rw [ite_eq_right h1, zero_sub, norm_neg]
        by_cases h2 : A₀ ∈ A0Good K (n - v') y h ∧ B.val ∈ large h n u' c_cell ∧
            A₀.val ∣ J.val * B.val - h ∧
            (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h B.val J.val P)
        · rw [ite_eq_left h2]
          have hBsm : smallAvoid K y B.val := by
            intro P hP hPB
            have hPf := (mem_factorSet B.2.1.ne_zero).mpr
              ⟨(mem_smallPrimes.mp hP).2.1, (mem_smallPrimes.mp hP).1, hPB⟩
            have hdeg_in : P.natDegree ∈ shape B.val := by
              unfold shape
              exact Multiset.mem_map.mpr ⟨P, Multiset.mem_toFinset.mp hPf, rfl⟩
            have hc_le := (mem_filter.mp h2.2.1).2.2.2 P.natDegree hdeg_in
            have hle_y := (mem_smallPrimes.mp hP).2.2
            omega
          have hsm_all := smallAvoid_of_not_bad2Way hBsm h2.2.2.2
          rw [mul_comm B.val J.val] at hsm_all
          have hnsq : ¬ Squarefree ((J.val * B.val - h) * (J.val * B.val)) := fun hsq =>
            h1 ⟨h2.2.2.1, dswRough_iff.mpr ⟨hsq, hsm_all⟩, h2.2.1⟩
          have hmem : (A₀, J, B) ∈ BadT := mem_filter.mpr ⟨mem_univ _, h2.2.2.1, hsm_all, hnsq⟩
          rw [ite_eq_left hmem, norm_mul]
          exact (mul_le_mul (norm_moebius_le_one A₀.val)
            (norm_dswMu_sub_mainWeight_le hn10 h2.2.1) (norm_nonneg _) zero_le_one).trans_eq
              (one_mul 22)
        · rw [ite_eq_right h2, norm_zero]
          split_ifs <;> positivity
    -- Bound 2: `‖2 * ∑ z ∈ Icc c_cell b_cell, (exB z - sliceRelaxB z)‖ ≤ 20 * (BadT.card : ℝ)`!
    have hbdB :
        ‖(2 : ℂ) * ∑ z ∈ Finset.Icc c_cell b_cell, (exB z - sliceRelaxB n y v' u' z h)‖ ≤
          20 * (BadT.card : ℝ) := by
      have hrelB : ∀ z ∈ Finset.Icc c_cell b_cell,
          sliceRelaxB n y v' u' z h =
            ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u',
              ∑ P_star ∈ smallPrimesAt h z, ∑ B : OddTwin.M K (n - u'),
                if A₀ ∈ A0Good K (n - v') y h ∧ J ∈ A0Good K u' y h ∧ P_star.val ∣ B.val ∧
                    A₀.val ∣ J.val * B.val - h ∧
                    (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h (J.val * P_star.val) (B.val / P_star.val) P)
                then (OddTwin.moebius K A₀.val : ℂ)
                else 0 := by
        intro z hz
        have huz : u' + z ≤ n := by have := (mem_Icc.mp hz).2; omega
        conv_lhs =>
          unfold sliceRelaxB A0Good
          rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun A₀ _ => ?_
        by_cases hAg : Squarefree A₀.val ∧ smallAvoid K y A₀.val ∧ IsCoprime A₀.val h
        · have hAm : A₀ ∈ A0Good K (n - v') y h := mem_filter.mpr ⟨mem_univ _, hAg⟩
          rw [ite_eq_left hAg]
          conv_lhs =>
            rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun J _ => ?_
          by_cases hJg : Squarefree J.val ∧ smallAvoid K y J.val ∧ IsCoprime J.val h
          · have hJm : J ∈ A0Good K u' y h := mem_filter.mpr ⟨mem_univ _, hJg⟩
            rw [ite_eq_left hJg]
            refine Finset.sum_congr rfl fun P_star _ => ?_
            have hB_bij :
                (∑ B' : OddTwin.M K (n - u' - z),
                    if A₀.val ∣ J.val * P_star.val * B'.val - h ∧
                        (∀ P ∈ smallPrimes (F := K) y,
                          ¬ bad2Way h (J.val * P_star.val) B'.val P) then
                      (OddTwin.moebius K A₀.val : ℂ) else 0) =
                  ∑ B ∈ (Finset.univ : Finset (OddTwin.M K (n - u'))).filter
                      (fun B => P_star.val ∣ B.val),
                    if A₀.val ∣ J.val * B.val - h ∧
                        (∀ P ∈ smallPrimes (F := K) y,
                          ¬ bad2Way h (J.val * P_star.val) (B.val / P_star.val) P) then
                      (OddTwin.moebius K A₀.val : ℂ) else 0 := by
              refine Finset.sum_bij'
                (fun B' _ => ⟨P_star.val * B'.val, P_star.2.1.mul B'.2.1,
                  by rw [P_star.2.1.natDegree_mul B'.2.1, P_star.2.2, B'.2.2]; omega⟩)
                (fun B hB => ⟨B.val / P_star.val, by
                  have hPB := (mem_filter.mp hB).2
                  have hmul := EuclideanDomain.mul_div_cancel' P_star.2.1.ne_zero hPB
                  have hlc : (P_star.val * (B.val / P_star.val)).leadingCoeff = 1 := by
                    rw [hmul]; exact B.2.1.leadingCoeff
                  rw [Polynomial.leadingCoeff_mul, P_star.2.1.leadingCoeff, one_mul] at hlc
                  have hne : B.val / P_star.val ≠ 0 := fun h0 =>
                    B.2.1.ne_zero (by rw [← hmul, h0, mul_zero])
                  have hd := congrArg natDegree hmul
                  rw [natDegree_mul P_star.2.1.ne_zero hne, P_star.2.2, B.2.2] at hd
                  exact ⟨hlc, by omega⟩⟩)
                (fun B' _ => mem_filter.mpr ⟨mem_univ _, dvd_mul_right P_star.val B'.val⟩)
                (fun _ _ => mem_univ _)
                (fun B' _ => Subtype.ext (mul_left_cancel₀ P_star.2.1.ne_zero
                  (EuclideanDomain.mul_div_cancel' P_star.2.1.ne_zero (dvd_mul_right P_star.val B'.val))))
                (fun B hB => Subtype.ext (EuclideanDomain.mul_div_cancel' P_star.2.1.ne_zero
                  (mem_filter.mp hB).2))
                fun B' _ => by
                  have hdiv : (P_star.val * B'.val) / P_star.val = B'.val :=
                    mul_left_cancel₀ P_star.2.1.ne_zero
                      (EuclideanDomain.mul_div_cancel' P_star.2.1.ne_zero (dvd_mul_right P_star.val B'.val))
                  dsimp only
                  rw [hdiv, show J.val * (P_star.val * B'.val) = J.val * P_star.val * B'.val by ring]
            rw [hB_bij, Finset.sum_filter]
            refine Finset.sum_congr rfl fun B _ => ?_
            by_cases hPB : P_star.val ∣ B.val
            · rw [ite_eq_left hPB]
              by_cases hc : A₀.val ∣ J.val * B.val - h ∧
                  (∀ P ∈ smallPrimes (F := K) y,
                    ¬ bad2Way h (J.val * P_star.val) (B.val / P_star.val) P)
              · rw [ite_eq_left hc, ite_eq_left ⟨hAm, hJm, hPB, hc.1, hc.2⟩]
              · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.2.2.2.1, h.2.2.2.2⟩)]
            · rw [ite_eq_right hPB, ite_eq_right (fun h => hPB h.2.2.1)]
          · have hJm : J ∉ A0Good K u' y h := fun h => hJg (mem_filter.mp h).2
            rw [ite_eq_right hJg]
            exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              ite_eq_right (fun h => hJm h.2.1)).symm
        · have hAm : A₀ ∉ A0Good K (n - v') y h := fun h => hAg (mem_filter.mp h).2
          rw [ite_eq_right hAg]
          exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hAm h.1)).symm
      rw [norm_mul, Complex.norm_ofNat,
        Finset.sum_congr rfl fun z hz => by rw [hrelB z hz]]
      -- Swap `(A₀, J, B)` outside `(z, P_star)`!
      have hswapB :
          (∑ z ∈ Finset.Icc c_cell b_cell, (exB z -
            ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u',
              ∑ P_star ∈ smallPrimesAt h z, ∑ B : OddTwin.M K (n - u'),
                if A₀ ∈ A0Good K (n - v') y h ∧ J ∈ A0Good K u' y h ∧ P_star.val ∣ B.val ∧
                    A₀.val ∣ J.val * B.val - h ∧
                    (∀ P ∈ smallPrimes (F := K) y,
                      ¬ bad2Way h (J.val * P_star.val) (B.val / P_star.val) P) then
                  (OddTwin.moebius K A₀.val : ℂ) else 0)) =
          ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
            ∑ z ∈ Finset.Icc c_cell b_cell, ∑ P_star ∈ smallPrimesAt h z,
              ((if A₀.val ∣ J.val * B.val - h ∧
                    dswRough K y ((J.val * B.val - h) * (J.val * B.val)) ∧ P_star.val ∣ B.val then
                  (OddTwin.moebius K A₀.val : ℂ) else 0) -
               (if A₀ ∈ A0Good K (n - v') y h ∧ J ∈ A0Good K u' y h ∧ P_star.val ∣ B.val ∧
                    A₀.val ∣ J.val * B.val - h ∧
                    (∀ P ∈ smallPrimes (F := K) y,
                      ¬ bad2Way h (J.val * P_star.val) (B.val / P_star.val) P) then
                  (OddTwin.moebius K A₀.val : ℂ) else 0)) := by
        dsimp only [exB]
        simp only [← Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A₀ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => ?_
        simp_rw [Finset.sum_comm (s := smallPrimesAt h _) (t := Finset.univ)]
        rw [Finset.sum_comm]
      rw [hswapB]
      have hcard10 : 10 * (BadT.card : ℝ) =
          ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
            if (A₀, J, B) ∈ BadT then (10 : ℝ) else 0 := by
        have hrw : (∑ t : OddTwin.M K (n - v') × OddTwin.M K u' × OddTwin.M K (n - u'),
            if t ∈ BadT then (10 : ℝ) else 0) = 10 * (BadT.card : ℝ) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [← hrw, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
      have hinner10 :
          ‖∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
              ∑ z ∈ Finset.Icc c_cell b_cell, ∑ P_star ∈ smallPrimesAt h z,
                ((if A₀.val ∣ J.val * B.val - h ∧
                      dswRough K y ((J.val * B.val - h) * (J.val * B.val)) ∧ P_star.val ∣ B.val then
                    (OddTwin.moebius K A₀.val : ℂ) else 0) -
                 (if A₀ ∈ A0Good K (n - v') y h ∧ J ∈ A0Good K u' y h ∧ P_star.val ∣ B.val ∧
                      A₀.val ∣ J.val * B.val - h ∧
                      (∀ P ∈ smallPrimes (F := K) y,
                        ¬ bad2Way h (J.val * P_star.val) (B.val / P_star.val) P) then
                    (OddTwin.moebius K A₀.val : ℂ) else 0))‖ ≤
            10 * (BadT.card : ℝ) := by
        rw [hcard10]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A₀ _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => ?_)))
        -- Count how many `(z, P_star)` have `P_star.val ∣ B.val`: at most `9 ≤ 10`!
        have hP_count :
            (∑ z ∈ Finset.Icc c_cell b_cell,
              (((smallPrimesAt h z).filter (fun P_star => P_star.val ∣ B.val)).card : ℝ)) ≤ 10 := by
          have hdisj : (Finset.Icc c_cell b_cell : Set ℕ).PairwiseDisjoint
              fun z => ((smallPrimesAt h z).filter (fun P_star => P_star.val ∣ B.val)).image Subtype.val := by
            intro z₁ _ z₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro P h1 h2
            obtain ⟨P₁, _, rfl⟩ := mem_image.mp h1
            obtain ⟨P₂, _, heq⟩ := mem_image.mp h2
            exact hne (P₁.2.2.symm.trans (heq ▸ P₂.2.2))
          let U := (Finset.Icc c_cell b_cell).biUnion
            (fun z => ((smallPrimesAt h z).filter (fun P_star => P_star.val ∣ B.val)).image Subtype.val)
          have hU_sub : U ⊆ factorSet B.val := by
            intro P hP
            obtain ⟨z, _, hPz⟩ := mem_biUnion.mp hP
            obtain ⟨P_star, hPf, rfl⟩ := mem_image.mp hPz
            obtain ⟨hPo, hPdvd⟩ := mem_filter.mp hPf
            exact (mem_factorSet B.2.1.ne_zero).mpr ⟨(mem_filter.mp hPo).2.1, P_star.2.1, hPdvd⟩
          have hU_deg : ∀ P ∈ U, c_cell ≤ P.natDegree := by
            intro P hP
            obtain ⟨z, hz, hPz⟩ := mem_biUnion.mp hP
            obtain ⟨P_star, _, rfl⟩ := mem_image.mp hPz
            rw [P_star.2.2]
            exact (mem_Icc.mp hz).1
          have hU_card : U.card ≤ 10 := by
            have hprod_dvd : (∏ P ∈ U, P) ∣ B.val := by
              have hsub_m : U.val ≤ normalizedFactors B.val := by
                refine (Multiset.le_iff_subset U.nodup).mpr fun P hPU => ?_
                have hPf := hU_sub (Finset.mem_def.mpr hPU)
                unfold factorSet at hPf
                exact Multiset.mem_toFinset.mp hPf
              have hpd := Multiset.prod_dvd_prod_of_le hsub_m
              rw [show (∏ P ∈ U, P) = U.val.prod by simp [Finset.prod_val]]
              exact hpd.trans (UniqueFactorizationMonoid.prod_normalizedFactors B.2.1.ne_zero).dvd
            have hmon : ∀ P ∈ U, P.Monic := fun P hP =>
              ((mem_factorSet B.2.1.ne_zero).mp (hU_sub hP)).2.1
            have hdeg_le : (∑ P ∈ U, P.natDegree) ≤ n - u' := by
              rw [← Polynomial.natDegree_prod_of_monic _ _ hmon, ← B.2.2]
              exact Polynomial.natDegree_le_of_dvd hprod_dvd B.2.1.ne_zero
            have hmul_le : U.card * c_cell ≤ ∑ P ∈ U, P.natDegree := by
              calc
                U.card * c_cell = ∑ _P ∈ U, c_cell := by simp
                _ ≤ ∑ P ∈ U, P.natDegree := Finset.sum_le_sum hU_deg
            by_contra! h10
            have h10c : 10 * c_cell ≤ U.card * c_cell := Nat.mul_le_mul_right c_cell h10.le
            omega
          have hsum_eq :
              (∑ z ∈ Finset.Icc c_cell b_cell,
                ((smallPrimesAt h z).filter (fun P_star => P_star.val ∣ B.val)).card) = U.card := by
            dsimp only [U]
            rw [Finset.card_biUnion hdisj]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.card_image_of_injective _ Subtype.val_injective]
          have hnat : (∑ z ∈ Finset.Icc c_cell b_cell,
              ((smallPrimesAt h z).filter (fun P_star => P_star.val ∣ B.val)).card) ≤ 10 :=
            hsum_eq ▸ hU_card
          exact_mod_cast hnat
        refine (norm_sum_le _ _).trans ?_
        by_cases hmem : (A₀, J, B) ∈ BadT
        · rw [ite_eq_left hmem]
          refine (Finset.sum_le_sum fun z hz => (norm_sum_le _ _).trans ?_).trans hP_count
          have hptP : ∀ P_star ∈ smallPrimesAt h z,
              ‖(if A₀.val ∣ J.val * B.val - h ∧
                    dswRough K y ((J.val * B.val - h) * (J.val * B.val)) ∧ P_star.val ∣ B.val then
                  (OddTwin.moebius K A₀.val : ℂ) else 0) -
               (if A₀ ∈ A0Good K (n - v') y h ∧ J ∈ A0Good K u' y h ∧ P_star.val ∣ B.val ∧
                    A₀.val ∣ J.val * B.val - h ∧
                    (∀ P ∈ smallPrimes (F := K) y,
                      ¬ bad2Way h (J.val * P_star.val) (B.val / P_star.val) P) then
                  (OddTwin.moebius K A₀.val : ℂ) else 0)‖ ≤
              if P_star.val ∣ B.val then (1 : ℝ) else 0 := by
            intro P_star _
            have hnsq := (mem_filter.mp hmem).2.2.2
            have hnrough : ¬ dswRough K y ((J.val * B.val - h) * (J.val * B.val)) :=
              fun hr => hnsq (dswRough_iff.mp hr).1
            rw [ite_eq_right (fun hc => hnrough hc.2.1), zero_sub, norm_neg]
            by_cases hPB : P_star.val ∣ B.val
            · rw [ite_eq_left hPB]
              split_ifs
              · exact norm_moebius_le_one A₀.val
              · simp
            · rw [ite_eq_right (fun hc => hPB hc.2.2.1), ite_eq_right hPB, norm_zero]
          refine (Finset.sum_le_sum hptP).trans_eq ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        · rw [ite_eq_right hmem]
          refine (Finset.sum_le_sum (g := fun _ => (0 : ℝ)) fun z hz =>
            (norm_sum_le _ _).trans ?_).trans ?_
          · refine (Finset.sum_le_sum (g := fun _ => (0 : ℝ)) fun P_star hP_star => ?_).trans
              (by simp)
            by_cases hPB : P_star.val ∣ B.val
            · have hmul := EuclideanDomain.mul_div_cancel' P_star.2.1.ne_zero hPB
              have hJB_eq : J.val * P_star.val * (B.val / P_star.val) = J.val * B.val := by
                calc J.val * P_star.val * (B.val / P_star.val) = J.val * (P_star.val * (B.val / P_star.val)) := by ring
                  _ = J.val * B.val := by rw [hmul]
              by_cases h1 : A₀.val ∣ J.val * B.val - h ∧
                  dswRough K y ((J.val * B.val - h) * (J.val * B.val))
              · have h2 := A0Good_and_not_bad2Way_of_dswRough A₀
                  (M_mult := J.val * P_star.val) (U_val := B.val / P_star.val)
                  (by rw [hJB_eq]; exact h1.1) (by rw [hJB_eq]; exact h1.2)
                have hJm := M_A0Good_of_dswRough J h1.2
                rw [ite_eq_left ⟨h1.1, h1.2, hPB⟩, ite_eq_left ⟨h2.1, hJm, hPB, h1.1, h2.2⟩,
                  sub_self, norm_zero]
              · rw [ite_eq_right (fun hc => h1 ⟨hc.1, hc.2.1⟩), zero_sub, norm_neg]
                by_cases h2 : A₀ ∈ A0Good K (n - v') y h ∧ J ∈ A0Good K u' y h ∧
                    P_star.val ∣ B.val ∧ A₀.val ∣ J.val * B.val - h ∧
                    (∀ P ∈ smallPrimes (F := K) y,
                      ¬ bad2Way h (J.val * P_star.val) (B.val / P_star.val) P)
                · exfalso
                  have hJsm := (mem_filter.mp h2.2.1).2.2.1
                  have hPsm : smallAvoid K y P_star.val := by
                    intro P hP hPP
                    have hPi := (mem_filter.mp hP_star).2.1
                    have hQi := (mem_smallPrimes.mp hP).2.1
                    have heq := Polynomial.eq_of_monic_of_associated
                      (mem_smallPrimes.mp hP).1 P_star.2.1 (hQi.associated_of_dvd hPi hPP)
                    have h1' := (mem_smallPrimes.mp hP).2.2
                    have h2' := (mem_Icc.mp hz).1
                    rw [heq, P_star.2.2] at h1'
                    omega
                  have hJPsm : smallAvoid K y (J.val * P_star.val) := by
                    intro P hP hd
                    have hPp := UniqueFactorizationMonoid.irreducible_iff_prime.mp
                      (mem_smallPrimes.mp hP).2.1
                    rcases hPp.dvd_or_dvd hd with hJ | hP'
                    · exact hJsm P hP hJ
                    · exact hPsm P hP hP'
                  have hsm_all := smallAvoid_of_not_bad2Way hJPsm h2.2.2.2.2
                  rw [hJB_eq] at hsm_all
                  have hnsq : ¬ Squarefree ((J.val * B.val - h) * (J.val * B.val)) := fun hsq =>
                    h1 ⟨h2.2.2.2.1, dswRough_iff.mpr ⟨hsq, hsm_all⟩⟩
                  exact hmem (mem_filter.mpr ⟨mem_univ _, h2.2.2.2.1, hsm_all, hnsq⟩)
                · rw [ite_eq_right h2, norm_zero]
            · rw [ite_eq_right (fun hc => hPB hc.2.2), ite_eq_right (fun hc => hPB hc.2.2.1),
                sub_self, norm_zero]
          · simp
      linarith
    -- Bound 3: `‖exC - sliceRelaxC‖ ≤ (BadT.card : ℝ)`!
    have hbdC : ‖exC - sliceRelaxC n y v' u' h‖ ≤ (BadT.card : ℝ) := by
      have hrelC :
          sliceRelaxC n y v' u' h =
            ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
              if A₀ ∈ A0Good K (n - v') y h ∧ J ∈ A0Good K u' y h ∧
                  A₀.val ∣ J.val * B.val - h ∧
                  (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h J.val B.val P) then
                (OddTwin.moebius K A₀.val : ℂ)
              else 0 := by
        conv_lhs =>
          unfold sliceRelaxC A0Good
          rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun A₀ _ => ?_
        by_cases hAg : Squarefree A₀.val ∧ smallAvoid K y A₀.val ∧ IsCoprime A₀.val h
        · have hAm : A₀ ∈ A0Good K (n - v') y h := mem_filter.mpr ⟨mem_univ _, hAg⟩
          rw [ite_eq_left hAg]
          conv_lhs =>
            rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun J _ => ?_
          by_cases hJg : Squarefree J.val ∧ smallAvoid K y J.val ∧ IsCoprime J.val h
          · have hJm : J ∈ A0Good K u' y h := mem_filter.mpr ⟨mem_univ _, hJg⟩
            rw [ite_eq_left hJg]
            refine Finset.sum_congr rfl fun B _ => ?_
            by_cases hc : A₀.val ∣ J.val * B.val - h ∧
                (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h J.val B.val P)
            · rw [ite_eq_left hc, ite_eq_left ⟨hAm, hJm, hc.1, hc.2⟩]
            · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.2.2.1, h.2.2.2⟩)]
          · have hJm : J ∉ A0Good K u' y h := fun h => hJg (mem_filter.mp h).2
            rw [ite_eq_right hJg]
            exact (Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hJm h.2.1)).symm
        · have hAm : A₀ ∉ A0Good K (n - v') y h := fun h => hAg (mem_filter.mp h).2
          rw [ite_eq_right hAg]
          exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            ite_eq_right (fun h => hAm h.1)).symm
      rw [hrelC]
      dsimp only [exC]
      have hcard1 : (BadT.card : ℝ) =
          ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
            if (A₀, J, B) ∈ BadT then (1 : ℝ) else 0 := by
        have hrw : (∑ t : OddTwin.M K (n - v') × OddTwin.M K u' × OddTwin.M K (n - u'),
            if t ∈ BadT then (1 : ℝ) else 0) = (BadT.card : ℝ) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [← hrw, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
      rw [hcard1]
      simp only [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A₀ _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => ?_)))
      by_cases h1 : A₀.val ∣ J.val * B.val - h ∧
          dswRough K y ((J.val * B.val - h) * (J.val * B.val))
      · have h2 := A0Good_and_not_bad2Way_of_dswRough A₀ h1.1 h1.2
        have hJm := M_A0Good_of_dswRough J h1.2
        rw [ite_eq_left h1, ite_eq_left ⟨h2.1, hJm, h1.1, h2.2⟩, sub_self, norm_zero]
        split_ifs <;> positivity
      · rw [ite_eq_right h1, zero_sub, norm_neg]
        by_cases h2 : A₀ ∈ A0Good K (n - v') y h ∧ J ∈ A0Good K u' y h ∧
            A₀.val ∣ J.val * B.val - h ∧
            (∀ P ∈ smallPrimes (F := K) y, ¬ bad2Way h J.val B.val P)
        · rw [ite_eq_left h2]
          have hJsm := (mem_filter.mp h2.2.1).2.2.1
          have hsm_all := smallAvoid_of_not_bad2Way hJsm h2.2.2.2
          have hnsq : ¬ Squarefree ((J.val * B.val - h) * (J.val * B.val)) := fun hsq =>
            h1 ⟨h2.2.2.1, dswRough_iff.mpr ⟨hsq, hsm_all⟩⟩
          rw [ite_eq_left (mem_filter.mpr ⟨mem_univ _, h2.2.2.1, hsm_all, hnsq⟩)]
          exact norm_moebius_le_one A₀.val
        · rw [ite_eq_right h2, norm_zero]
          split_ifs <;> positivity
    have htri1 := norm_sub_le
      ((exA - sliceRelaxA n y c_cell b_cell v' u' h) +
        2 * ∑ z ∈ Finset.Icc c_cell b_cell, (exB z - sliceRelaxB n y v' u' z h))
      (exC - sliceRelaxC n y v' u' h)
    have htri2 := norm_add_le
      (exA - sliceRelaxA n y c_cell b_cell v' u' h)
      (2 * ∑ z ∈ Finset.Icc c_cell b_cell, (exB z - sliceRelaxB n y v' u' z h))
    linarith
  -- Sum `43 * E_slice` over `(v', u') ∈ V_sub × U_sub`!
  have hVc : (V_sub.card : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hV).trans_eq (Finset.card_range (n + 1))
  have hUc : (U_sub.card : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hU).trans_eq (Finset.card_range (n + 1))
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ v' ∈ V_sub, ‖∑ u' ∈ U_sub, _‖
      ≤ ∑ v' ∈ V_sub, ∑ u' ∈ U_sub, ‖_‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ _v' ∈ V_sub, ∑ _u' ∈ U_sub, (43 * E_slice) :=
        Finset.sum_le_sum fun v' hv' => Finset.sum_le_sum fun u' hu' => hslice_bd v' hv' u' hu'
    _ = (V_sub.card : ℝ) * ((U_sub.card : ℝ) * (43 * E_slice)) := by simp
    _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * (43 * E_slice)) :=
        mul_le_mul hVc (mul_le_mul_of_nonneg_right hUc (by positivity))
          (by positivity) (by positivity)
    _ = 43 * ((n : ℝ) + 1) ^ 2 * E_slice := by ring
    _ = _ := by dsimp only [E_slice]; ring

end DswBreach.CellDecomp

end
