import Conjectures.Goldbach.DswBreachCut.CellSieveDispersion

noncomputable section

open Polynomial Finset Filter UniqueFactorizationMonoid
open BreachPort BreachPort.CGU
open scoped BigOperators Classical Polynomial ComplexConjugate

namespace DswBreach.CellClosure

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
open DswBreach.CellSieveDisp
open DswBreach.SmallCofactor

variable {K : Type} [Field K] [Fintype K]

/-! ## Section 1: Density and Upper-Sieve Factor Bounds -/

theorem dswDensity_bounds (hq : 3 ≤ Fintype.card K) (y : ℕ) (h : K[X]) :
    0 ≤ dswDensity K y h ∧ dswDensity K y h ≤ 1 := by
  rw [dswDensity_eq_smallPrimes]
  have hq3 : (3 : ℝ) ≤ Fintype.card K := by exact_mod_cast hq
  have hterm : ∀ P ∈ smallPrimes (F := K) y,
      0 ≤ 1 - (if P ∣ h then 1 else 2 : ℝ) / (Fintype.card K : ℝ) ^ P.natDegree ∧
        1 - (if P ∣ h then 1 else 2 : ℝ) / (Fintype.card K : ℝ) ^ P.natDegree ≤ 1 := by
    intro P hP
    have hPd := (mem_smallPrimes.mp hP).2.1.natDegree_pos
    have hqP3 : (3 : ℝ) ≤ (Fintype.card K : ℝ) ^ P.natDegree :=
      hq3.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith) hPd)
    have hnum_nn : (0 : ℝ) ≤ (if P ∣ h then 1 else 2 : ℝ) := by split_ifs <;> norm_num
    have hnum_le : (if P ∣ h then 1 else 2 : ℝ) ≤ 2 := by split_ifs <;> norm_num
    have hdiv_nn : 0 ≤ (if P ∣ h then 1 else 2 : ℝ) / (Fintype.card K : ℝ) ^ P.natDegree :=
      div_nonneg hnum_nn (by positivity)
    have hdiv_le : (if P ∣ h then 1 else 2 : ℝ) / (Fintype.card K : ℝ) ^ P.natDegree ≤ 2 / 3 :=
      (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqP3)
    exact ⟨by linarith, by linarith⟩
  exact ⟨Finset.prod_nonneg fun P hP => (hterm P hP).1,
    Finset.prod_le_one₀ (fun P hP => (hterm P hP).1) (fun P hP => (hterm P hP).2)⟩

theorem S_upper_val_bounds (hq : 3 ≤ Fintype.card K) {y K_sieve : ℕ}
    (hK : 10 ≤ K_sieve) (h : K[X]) :
    0 ≤ S_upper_val K y K_sieve h ∧ S_upper_val K y K_sieve h ≤ 2 * dswDensity K y h := by
  let u : K[X] → ℝ := u2Way K h
  have hq3 : (3 : ℝ) ≤ Fintype.card K := by exact_mod_cast hq
  have hu0 : ∀ P ∈ smallPrimes (F := K) y, 0 ≤ u P := fun P _ => by
    dsimp only [u, u2Way]
    have hnum : (0 : ℝ) ≤ (if P ∣ h then 1 else 2 : ℝ) := by split_ifs <;> norm_num
    exact div_nonneg hnum (by positivity)
  have hu1 : ∀ P ∈ smallPrimes (F := K) y, u P ≤ 1 := fun P hP => by
    dsimp only [u, u2Way]
    have hPd := (mem_smallPrimes.mp hP).2.1.natDegree_pos
    have hqP3 : (3 : ℝ) ≤ (Fintype.card K : ℝ) ^ P.natDegree :=
      hq3.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith) hPd)
    have hnum : (if P ∣ h then 1 else 2 : ℝ) ≤ 2 := by split_ifs <;> norm_num
    have hdiv : (if P ∣ h then 1 else 2 : ℝ) / (Fintype.card K : ℝ) ^ P.natDegree ≤ 2 / 3 :=
      (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqP3)
    linarith
  have hu2 : ∀ P ∈ smallPrimes (F := K) y, 2 ≤ P.natDegree →
      u P ≤ 3 / (Fintype.card K : ℝ) ^ P.natDegree := fun P _ _ => by
    dsimp only [u, u2Way]
    have hnum : (if P ∣ h then 1 else 2 : ℝ) ≤ 3 := by split_ifs <;> norm_num
    exact div_le_div_of_nonneg_right hnum (by positivity)
  let P1 := (smallPrimes (F := K) y).filter (fun P => P.natDegree = 1)
  let P2 := (smallPrimes (F := K) y).filter (fun P => 2 ≤ P.natDegree)
  have hprod_eq : S_upper_val K y K_sieve h =
      (∏ P ∈ P1, (1 - u P)) *
        (∏ i ∈ Finset.range (y + 1), sieveUpper u (dyadicBlock P2 y i) (K_sieve + i)) := by
    have hBi : ∀ i ∈ Finset.range (y + 1),
        sieveUpper u (dyadicBlock P2 y i) (K_sieve + i) =
          ∑ Li ∈ (dyadicBlock P2 y i).powerset.filter (fun L => L.card ≤ 2 * (K_sieve + i)),
            (-1 : ℝ) ^ Li.card * ∏ P ∈ Li, u P :=
      fun i _ => sieveUpper_eq_filter_powerset u _ _
    rw [Finset.prod_congr rfl hBi]
    have hex := expand_P1_P2_product (K := K) y K_sieve u
    dsimp only [P1, P2] at hex ⊢
    exact hex.symm
  rw [hprod_eq]
  have hdy := sieve_dyadic_exp_bounds_three hq u y K_sieve hK hu0 hu2
  dsimp only at hdy
  have hP1_nn : 0 ≤ ∏ P ∈ P1, (1 - u P) :=
    Finset.prod_nonneg fun P hP => sub_nonneg.mpr (hu1 P (mem_filter.mp hP).1)
  have hV2_nn : 0 ≤ ∏ P ∈ P2, (1 - u P) :=
    Finset.prod_nonneg fun P hP => sub_nonneg.mpr (hu1 P (mem_filter.mp hP).1)
  have hU2_nn : 0 ≤ ∏ i ∈ Finset.range (y + 1), sieveUpper u (dyadicBlock P2 y i) (K_sieve + i) :=
    hV2_nn.trans hdy.1
  have h219 : (2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve ≤ 1 := by
    have h4 : (4 : ℝ) ^ 10 ≤ (4 : ℝ) ^ K_sieve := pow_le_pow_right₀ (by norm_num) hK
    have h10 : (2 : ℝ) ^ 19 / (4 : ℝ) ^ 10 ≤ 1 := by norm_num
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h4).trans h10
  have hU2_le :
      (∏ i ∈ Finset.range (y + 1), sieveUpper u (dyadicBlock P2 y i) (K_sieve + i)) ≤
        2 * ∏ P ∈ P2, (1 - u P) := by
    have h1 := hdy.2.1
    have h2 := mul_le_mul_of_nonneg_right h219 hV2_nn
    linarith
  have hpart : smallPrimes (F := K) y = P1 ∪ P2 := by
    ext P; simp only [P1, P2, mem_union, mem_filter]
    constructor
    · intro hP
      have hd := (mem_smallPrimes.mp hP).2.1.natDegree_pos
      by_cases h1 : P.natDegree = 1
      · exact Or.inl ⟨hP, h1⟩
      · exact Or.inr ⟨hP, by omega⟩
    · rintro (⟨hP, _⟩ | ⟨hP, _⟩) <;> exact hP
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro P h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hdens_eq : (∏ P ∈ P1, (1 - u P)) * (∏ P ∈ P2, (1 - u P)) = dswDensity K y h := by
    rw [← Finset.prod_union hdisj, ← hpart, dswDensity_eq_smallPrimes]
    rfl
  refine ⟨mul_nonneg hP1_nn hU2_nn, ?_⟩
  calc
    (∏ P ∈ P1, (1 - u P)) *
        (∏ i ∈ Finset.range (y + 1), sieveUpper u (dyadicBlock P2 y i) (K_sieve + i))
      ≤ (∏ P ∈ P1, (1 - u P)) * (2 * ∏ P ∈ P2, (1 - u P)) :=
        mul_le_mul_of_nonneg_left hU2_le hP1_nn
    _ = 2 * ((∏ P ∈ P1, (1 - u P)) * (∏ P ∈ P2, (1 - u P))) := by ring
    _ = 2 * dswDensity K y h := by rw [hdens_eq]

/-! ## Section 2: 1D Local Model Cancellation Bound (`cellModelSum_bound`) -/

set_option maxHeartbeats 2500000 in
theorem cellModelSum_bound (hq : 3 ≤ Fintype.card K)
    {n y K_sieve D_max c_cell b_cell : ℕ} {V_sub U_sub : Finset ℕ}
    (hyc : y < c_cell) (hn10 : n < 10 * c_cell)
    (hK : 10 ≤ K_sieve) (hDmax : Fintype.card K + (4 * K_sieve + 6) * y ≤ D_max)
    (hD20 : 20 * D_max ≤ n)
    (hV : V_sub ⊆ Finset.range (n + 1)) (hU : U_sub ⊆ Finset.range (n + 1))
    (hv_half : ∀ v' ∈ V_sub, 2 * v' ≤ n)
    (huv : ∀ v' ∈ V_sub, ∀ u' ∈ U_sub, u' + v' ≤ n ∧ u' ≤ v')
    (hu_b : ∀ u' ∈ U_sub, u' + b_cell ≤ n)
    (hv_zu : ∀ v' ∈ V_sub, ∀ u' ∈ U_sub, v' ≤ c_cell + u')
    (hR₀_v : ∀ v' ∈ V_sub, D_max ≤ n - v')
    (hrough_u : ∀ u' ∈ U_sub, Fintype.card K + 46 * y ≤ u' ∧ Fintype.card K + 46 * y ≤ n - u')
    {h : K[X]} (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n)
    {C_mob : ℝ} (hC_mob : 0 ≤ C_mob)
    (hmob : ∀ {N₀ : K[X]}, N₀.Monic → ∀ c' : ℕ,
      ‖∑ C ∈ (Finset.univ : Finset (OddTwin.M K c')).filter (fun C => IsCoprime C.val N₀),
          (OddTwin.moebius K C.val : ℂ)‖ ≤
        C_mob * (Fintype.card K : ℝ) ^ ((1 / 20 : ℝ) * ((c' + N₀.natDegree : ℕ) : ℝ))) :
    ‖cellModelSum n y K_sieve c_cell b_cell V_sub U_sub h‖ ≤
      172 * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * (Fintype.card K : ℝ)) *
          ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
          (Fintype.card K : ℝ) ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
        100 * C_mob * ((n : ℝ) + 1) ^ 3 *
          (Fintype.card K : ℝ) ^ (-((3 / 10 : ℝ) * (n : ℝ))) *
          (Fintype.card K : ℝ) ^ n := by
  let q : ℝ := Fintype.card K
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := K)
  obtain ⟨hS_nn, hS_le⟩ := S_upper_val_bounds hq hK h
  obtain ⟨hd_nn, hd_le1⟩ := dswDensity_bounds hq y h
  have hS_norm : ‖(S_upper_val K y K_sieve h : ℂ)‖ = S_upper_val K y K_sieve h := by
    rw [Complex.norm_real, Real.norm_of_nonneg hS_nn]
  have hS_le2 : S_upper_val K y K_sieve h ≤ 2 := by linarith
  let E_main_pt : ℝ :=
    172 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
      q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2
  let E_err_pt : ℝ :=
    100 * C_mob * ((n : ℝ) + 1) * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n
  have hexp4 : Real.exp (2 * q) * Real.exp (2 * q) = Real.exp (4 * q) := by
    rw [← Real.exp_add]; congr 1; ring
  have hc_pos : 0 < c_cell := Nat.lt_of_le_of_lt (Nat.zero_le y) hyc
  have hc_pos_R : (0 : ℝ) < (c_cell : ℝ) := by exact_mod_cast hc_pos
  unfold cellModelSum
  have hslice : ∀ v' ∈ V_sub, ∀ u' ∈ U_sub,
      ‖sliceModelA n y K_sieve c_cell b_cell v' u' h +
        2 * (∑ z ∈ Finset.Icc c_cell b_cell, sliceModelB n y K_sieve v' u' z h) -
        sliceModelC n y K_sieve v' u' h‖ ≤ E_main_pt + E_err_pt := by
    intro v' hv' u' hu'
    have hv'n : v' ≤ n := Nat.le_of_lt_succ (mem_range.mp (hV hv'))
    have hu'n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp (hU hu'))
    obtain ⟨huv1, huv2⟩ := huv v' hv' u' hu'
    have hub : u' + b_cell ≤ n := hu_b u' hu'
    have h2v : 2 * v' ≤ n := hv_half v' hv'
    let M_main : ℝ :=
      q ^ (n - v') * (Real.exp (2 * q) / ((y : ℝ) + 1)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve)
    let M_err : ℝ := 2 * C_mob * q ^ D_max * q ^ ((3 / 20 : ℝ) * (n : ℝ))
    have hA0_1d : ∀ {N₁ : K[X]}, N₁.Monic → N₁.natDegree ≤ n →
        ‖∑ A₀ ∈ A0Good K (n - v') y h,
            if IsCoprime A₀.val N₁ then (OddTwin.moebius K A₀.val : ℂ) else 0‖ ≤
          M_main + M_err := by
      intro N₁ hN₁m hN₁d
      refine (rough_moebius_1d_bound hq hK hDmax (hR₀_v v' hv') hh0 hh_deg hN₁m hN₁d
        hC_mob (by norm_num : (0 : ℝ) ≤ 1 / 20) hmob).trans ?_
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
      have hle : ((n - v' + 2 * n : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
        exact_mod_cast (show n - v' + 2 * n ≤ 3 * n by omega)
      linarith
    have hqv_Merr :
        q ^ v' * M_err ≤ 2 * C_mob * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n := by
      dsimp only [M_err]
      have hexp_le :
          q ^ v' * q ^ D_max * q ^ ((3 / 20 : ℝ) * (n : ℝ)) ≤
            q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n := by
        simp_rw [← Real.rpow_natCast q]
        rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
        refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
        have hv_le : (v' : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
          have : 2 * (v' : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2v
          linarith
        have hD_le : (D_max : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
          have : 20 * (D_max : ℝ) ≤ (n : ℝ) := by exact_mod_cast hD20
          linarith
        linarith
      calc
        q ^ v' * (2 * C_mob * q ^ D_max * q ^ ((3 / 20 : ℝ) * (n : ℝ)))
          = 2 * C_mob * (q ^ v' * q ^ D_max * q ^ ((3 / 20 : ℝ) * (n : ℝ))) := by ring
        _ ≤ 2 * C_mob * (q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = 2 * C_mob * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n := by ring
    -- Cardinality bounds for `large h n u' c_cell` and `A0Good K u' y h`:
    have hlarge_rough : ((large h n u' c_cell).card : ℝ) ≤
        2 * Real.exp (2 * q) * q ^ (n - u') / ((y : ℝ) + 1) := by
      let emb : {B // B ∈ large h n u' c_cell} ↪ OddTwin.M K (n - u') :=
        ⟨fun B => ⟨B.1, mem_dswM_iff.mp (mem_filter.mp B.2).1⟩,
         fun B₁ B₂ h => Subtype.ext (congrArg (Subtype.val : OddTwin.M K (n - u') → K[X]) h)⟩
      let img := (large h n u' c_cell).attach.map emb
      have hcard_eq : (large h n u' c_cell).card = img.card := by
        dsimp only [img]
        rw [Finset.card_map, Finset.card_attach]
      have hsub : img ⊆ (Finset.univ : Finset (OddTwin.M K (n - u'))).filter
          (fun B => ∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ B.val) := by
        intro B hB
        obtain ⟨B₀, _, rfl⟩ := mem_map.mp hB
        refine mem_filter.mpr ⟨mem_univ _, fun P hP => ?_⟩
        obtain ⟨hPm, hPi, hPle⟩ := mem_smallPrimes.mp hP
        exact not_dvd_of_shape_ge (mem_dswM_iff.mp (mem_filter.mp B₀.2).1).1
          (mem_filter.mp B₀.2).2.2.2 hPm hPi (by omega)
      rw [hcard_eq]
      exact (by exact_mod_cast Finset.card_le_card hsub : (img.card : ℝ) ≤ _).trans
        (card_rough_monic_le hq (hrough_u u' hu').2)
    have hlarge_triv : ((large h n u' c_cell).card : ℝ) ≤ q ^ (n - u') := by
      have hsub : large h n u' c_cell ⊆ dswM K (n - u') := Finset.filter_subset _ _
      have hdsw : (dswM K (n - u')).card = (Fintype.card K) ^ (n - u') := by
        rw [← OddTwin.card_M K (n - u'), ← Finset.card_univ]
        refine Finset.card_bij (fun B hB => ⟨B, mem_dswM_iff.mp hB⟩)
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun B _ => ⟨B.val, mem_dswM_iff.mpr B.2, Subtype.ext rfl⟩)
      dsimp only [q]
      exact_mod_cast (Finset.card_le_card hsub).trans_eq hdsw
    have hJ_rough : ((A0Good K u' y h).card : ℝ) ≤
        2 * Real.exp (2 * q) * q ^ u' / ((y : ℝ) + 1) := by
      have hsub : A0Good K u' y h ⊆
          (Finset.univ : Finset (OddTwin.M K u')).filter
            (fun J => ∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ J.val) :=
        fun _ hJ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hJ).2.2.1⟩
      exact (by exact_mod_cast Finset.card_le_card hsub : ((A0Good K u' y h).card : ℝ) ≤ _).trans
        (card_rough_monic_le hq (hrough_u u' hu').1)
    have hJ_triv : ((A0Good K u' y h).card : ℝ) ≤ q ^ u' := by
      have h1 : (A0Good K u' y h).card ≤ Fintype.card (OddTwin.M K u') := Finset.card_le_univ _
      rw [OddTwin.card_M K u'] at h1
      dsimp only [q]
      exact_mod_cast h1
    -- 1. Bound `‖sliceModelA‖`!
    have hModA :
        ‖sliceModelA n y K_sieve c_cell b_cell v' u' h‖ ≤
          88 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
              q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
            88 * C_mob * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n := by
      unfold sliceModelA
      rw [norm_mul, norm_mul, hS_norm, norm_inv, norm_pow, Complex.norm_natCast]
      have hsumB :
          ‖∑ B ∈ large h n u' c_cell, (dswMu K B - mainWeight b_cell B) *
              ∑ A₀ ∈ A0Good K (n - v') y h,
                if IsCoprime A₀.val B then (OddTwin.moebius K A₀.val : ℂ) else 0‖ ≤
            ((large h n u' c_cell).card : ℝ) * (22 * (M_main + M_err)) := by
        refine (norm_sum_le _ _).trans ?_
        have hpt : ∀ B ∈ large h n u' c_cell,
            ‖(dswMu K B - mainWeight b_cell B) *
                ∑ A₀ ∈ A0Good K (n - v') y h,
                  if IsCoprime A₀.val B then (OddTwin.moebius K A₀.val : ℂ) else 0‖ ≤
              22 * (M_main + M_err) := fun B hB => by
          rw [norm_mul]
          obtain ⟨hBm, hBd⟩ := mem_dswM_iff.mp (mem_filter.mp hB).1
          exact mul_le_mul (norm_dswMu_sub_mainWeight_le hn10 hB)
            (hA0_1d hBm (by omega)) (norm_nonneg _) (by norm_num)
        exact (Finset.sum_le_sum hpt).trans_eq (by simp)
      have hinv_qnu : (q ^ (n - u' - v'))⁻¹ * q ^ (n - u') = q ^ v' := by
        have hne : q ^ (n - u' - v') ≠ 0 := by positivity
        rw [inv_mul_eq_iff_eq_mul₀ hne, ← pow_add]
        congr 1; omega
      have hqn_eq : q ^ v' * q ^ (n - v') = q ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hv'n]
      calc
        S_upper_val K y K_sieve h * (q ^ (n - u' - v'))⁻¹ * ‖∑ B ∈ _, _‖
          ≤ S_upper_val K y K_sieve h * (q ^ (n - u' - v'))⁻¹ *
              (((large h n u' c_cell).card : ℝ) * (22 * (M_main + M_err))) :=
            mul_le_mul_of_nonneg_left hsumB (by positivity)
        _ = 22 * S_upper_val K y K_sieve h * ((q ^ (n - u' - v'))⁻¹ *
              ((large h n u' c_cell).card : ℝ) * M_main) +
            22 * S_upper_val K y K_sieve h * ((q ^ (n - u' - v'))⁻¹ *
              ((large h n u' c_cell).card : ℝ) * M_err) := by ring
        _ ≤ 22 * (2 * dswDensity K y h) * ((q ^ (n - u' - v'))⁻¹ *
              (2 * Real.exp (2 * q) * q ^ (n - u') / ((y : ℝ) + 1)) * M_main) +
            22 * 2 * ((q ^ (n - u' - v'))⁻¹ * q ^ (n - u') * M_err) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul (mul_le_mul_of_nonneg_left hS_le (by norm_num))
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlarge_rough (by positivity)) (by positivity))
                (by positivity) (by positivity)
            · exact mul_le_mul (mul_le_mul_of_nonneg_left hS_le2 (by norm_num))
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlarge_triv (by positivity)) (by positivity))
                (by positivity) (by norm_num)
        _ ≤ 88 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
              q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
            88 * C_mob * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n := by
            refine add_le_add ?_ ?_
            · apply le_of_eq
              dsimp only [M_main]
              have hy1 : (y : ℝ) + 1 ≠ 0 := by positivity
              calc
                22 * (2 * dswDensity K y h) *
                    ((q ^ (n - u' - v'))⁻¹ *
                      (2 * Real.exp (2 * q) * q ^ (n - u') / ((y : ℝ) + 1)) *
                      (q ^ (n - v') * (Real.exp (2 * q) / ((y : ℝ) + 1)) *
                        ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve)))
                  = 88 * (Real.exp (2 * q) * Real.exp (2 * q)) *
                      ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
                      (((q ^ (n - u' - v'))⁻¹ * q ^ (n - u')) * q ^ (n - v')) *
                      dswDensity K y h / ((y : ℝ) + 1) ^ 2 := by
                        field_simp [hy1]; ring
                _ = 88 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
                      q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 := by
                        rw [hexp4, hinv_qnu, hqn_eq]
            · rw [hinv_qnu]
              linarith [mul_le_mul_of_nonneg_left hqv_Merr (by norm_num : (0 : ℝ) ≤ 44)]
    -- 2. Bound `‖sliceModelC‖`!
    have hModC :
        ‖sliceModelC n y K_sieve v' u' h‖ ≤
          4 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
              q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
            4 * C_mob * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n := by
      unfold sliceModelC
      rw [norm_mul, norm_mul, hS_norm, norm_pow, Complex.norm_natCast]
      have hsumJ :
          ‖∑ J ∈ A0Good K u' y h, ∑ A₀ ∈ A0Good K (n - v') y h,
              if IsCoprime A₀.val J.val then (OddTwin.moebius K A₀.val : ℂ) else 0‖ ≤
            ((A0Good K u' y h).card : ℝ) * (M_main + M_err) := by
        refine (norm_sum_le _ _).trans ?_
        exact (Finset.sum_le_sum fun J _ =>
          hA0_1d J.2.1 (by rw [J.2.2]; exact hu'n)).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])
      have hqvu : q ^ (v' - u') * q ^ u' = q ^ v' := by
        rw [← pow_add, Nat.sub_add_cancel huv2]
      have hqn_eq : q ^ v' * q ^ (n - v') = q ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hv'n]
      calc
        S_upper_val K y K_sieve h * q ^ (v' - u') * ‖∑ J ∈ _, _‖
          ≤ S_upper_val K y K_sieve h * q ^ (v' - u') *
              (((A0Good K u' y h).card : ℝ) * (M_main + M_err)) :=
            mul_le_mul_of_nonneg_left hsumJ (by positivity)
        _ = S_upper_val K y K_sieve h * (q ^ (v' - u') * ((A0Good K u' y h).card : ℝ) * M_main) +
            S_upper_val K y K_sieve h * (q ^ (v' - u') * ((A0Good K u' y h).card : ℝ) * M_err) := by
              ring
        _ ≤ (2 * dswDensity K y h) *
              (q ^ (v' - u') * (2 * Real.exp (2 * q) * q ^ u' / ((y : ℝ) + 1)) * M_main) +
            2 * (q ^ (v' - u') * q ^ u' * M_err) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul hS_le
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hJ_rough (by positivity)) (by positivity))
                (by positivity) (by positivity)
            · exact mul_le_mul hS_le2
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hJ_triv (by positivity)) (by positivity))
                (by positivity) (by norm_num)
        _ ≤ 4 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
              q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
            4 * C_mob * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n := by
            refine add_le_add ?_ ?_
            · apply le_of_eq
              dsimp only [M_main]
              have hy1 : (y : ℝ) + 1 ≠ 0 := by positivity
              calc
                2 * dswDensity K y h *
                    (q ^ (v' - u') * (2 * Real.exp (2 * q) * q ^ u' / ((y : ℝ) + 1)) *
                      (q ^ (n - v') * (Real.exp (2 * q) / ((y : ℝ) + 1)) *
                        ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve)))
                  = 4 * (Real.exp (2 * q) * Real.exp (2 * q)) *
                      ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
                      ((q ^ (v' - u') * q ^ u') * q ^ (n - v')) *
                      dswDensity K y h / ((y : ℝ) + 1) ^ 2 := by
                        field_simp [hy1]; ring
                _ = 4 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
                      q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 := by
                        rw [hexp4, hqvu, hqn_eq]
            · rw [hqvu]
              linarith [mul_le_mul_of_nonneg_left hqv_Merr (by norm_num : (0 : ℝ) ≤ 2)]
    -- 3. Bound `2 * ‖∑ z ∈ Icc c_cell b_cell, sliceModelB z‖`!
    have hModB :
        2 * ‖∑ z ∈ Finset.Icc c_cell b_cell, sliceModelB n y K_sieve v' u' z h‖ ≤
          80 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
              q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
            8 * C_mob * ((n : ℝ) + 1) * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n := by
      have hz_pt : ∀ z ∈ Finset.Icc c_cell b_cell,
          ‖sliceModelB n y K_sieve v' u' z h‖ ≤
            (4 / (c_cell : ℝ)) * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
                q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
              4 * C_mob * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n := by
        intro z hz
        obtain ⟨hcz, hzb⟩ := mem_Icc.mp hz
        have hz_pos : 0 < z := lt_of_lt_of_le hc_pos hcz
        have hv_le_zu : v' ≤ z + u' := by have := hv_zu v' hv' u' hu'; omega
        unfold sliceModelB
        rw [norm_mul, norm_mul, hS_norm, norm_inv, norm_pow, Complex.norm_natCast]
        have hP_prime : ((smallPrimesAt h z).card : ℝ) ≤ q ^ z / (c_cell : ℝ) := by
          have hsub : (smallPrimesAt h z).image Subtype.val ⊆ primesAtDegree K z := by
            intro P hP
            obtain ⟨P_star, hP_star, rfl⟩ := mem_image.mp hP
            exact mem_primesAtDegree_iff.mpr ⟨P_star.2.1, P_star.2.2, (mem_filter.mp hP_star).2.1⟩
          have hc1 : (smallPrimesAt h z).card ≤ (primesAtDegree K z).card := by
            rw [← Finset.card_image_of_injective _ Subtype.val_injective]
            exact Finset.card_le_card hsub
          have hc2 := (card_primesAtDegree_bounds hq hz_pos).1
          have hmul_le : (c_cell : ℝ) * ((smallPrimesAt h z).card : ℝ) ≤ q ^ z := by
            have hnat : c_cell * (smallPrimesAt h z).card ≤ (Fintype.card K) ^ z :=
              (Nat.mul_le_mul_right _ hcz).trans ((Nat.mul_le_mul_left z hc1).trans hc2)
            dsimp only [q]
            exact_mod_cast hnat
          rwa [le_div_iff₀ hc_pos_R, mul_comm]
        have hP_triv : ((smallPrimesAt h z).card : ℝ) ≤ q ^ z := by
          have h1 : (smallPrimesAt h z).card ≤ Fintype.card (OddTwin.M K z) := Finset.card_le_univ _
          rw [OddTwin.card_M K z] at h1
          dsimp only [q]
          exact_mod_cast h1
        have hsumJP :
            ‖∑ J ∈ A0Good K u' y h, ∑ P_star ∈ smallPrimesAt h z,
                ∑ A₀ ∈ A0Good K (n - v') y h,
                  if IsCoprime A₀.val (P_star.val * J.val) then
                    (OddTwin.moebius K A₀.val : ℂ) else 0‖ ≤
              ((A0Good K u' y h).card : ℝ) * (((smallPrimesAt h z).card : ℝ) * (M_main + M_err)) := by
          refine (norm_sum_le _ _).trans ?_
          have hJ_pt : ∀ J ∈ A0Good K u' y h,
              ‖∑ P_star ∈ smallPrimesAt h z, ∑ A₀ ∈ A0Good K (n - v') y h,
                  if IsCoprime A₀.val (P_star.val * J.val) then
                    (OddTwin.moebius K A₀.val : ℂ) else 0‖ ≤
                ((smallPrimesAt h z).card : ℝ) * (M_main + M_err) := fun J _ => by
            refine (norm_sum_le _ _).trans ?_
            exact (Finset.sum_le_sum fun P_star _ =>
              hA0_1d (P_star.2.1.mul J.2.1)
                (by rw [P_star.2.1.natDegree_mul J.2.1, P_star.2.2, J.2.2]; omega)).trans_eq
                  (by rw [Finset.sum_const, nsmul_eq_mul])
          exact (Finset.sum_le_sum hJ_pt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        have hinv_qzu : (q ^ (z + u' - v'))⁻¹ * (q ^ u' * q ^ z) = q ^ v' := by
          have hne : q ^ (z + u' - v') ≠ 0 := by positivity
          rw [← pow_add, inv_mul_eq_iff_eq_mul₀ hne, ← pow_add]
          congr 1; omega
        have hqn_eq : q ^ v' * q ^ (n - v') = q ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hv'n]
        calc
          S_upper_val K y K_sieve h * (q ^ (z + u' - v'))⁻¹ * ‖∑ J ∈ _, _‖
            ≤ S_upper_val K y K_sieve h * (q ^ (z + u' - v'))⁻¹ *
                (((A0Good K u' y h).card : ℝ) * (((smallPrimesAt h z).card : ℝ) * (M_main + M_err))) :=
              mul_le_mul_of_nonneg_left hsumJP (by positivity)
          _ = S_upper_val K y K_sieve h * ((q ^ (z + u' - v'))⁻¹ *
                ((A0Good K u' y h).card : ℝ) * ((smallPrimesAt h z).card : ℝ) * M_main) +
              S_upper_val K y K_sieve h * ((q ^ (z + u' - v'))⁻¹ *
                ((A0Good K u' y h).card : ℝ) * ((smallPrimesAt h z).card : ℝ) * M_err) := by ring
          _ ≤ (2 * dswDensity K y h) * ((q ^ (z + u' - v'))⁻¹ *
                (2 * Real.exp (2 * q) * q ^ u' / ((y : ℝ) + 1)) * (q ^ z / (c_cell : ℝ)) * M_main) +
              2 * ((q ^ (z + u' - v'))⁻¹ * (q ^ u' * q ^ z) * M_err) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul hS_le
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul
                      (mul_le_mul_of_nonneg_left hJ_rough (by positivity))
                      hP_prime (Nat.cast_nonneg _) (by positivity))
                    (by positivity))
                  (by positivity) (by positivity)
              · have hassoc : (q ^ (z + u' - v'))⁻¹ * ((A0Good K u' y h).card : ℝ) *
                    ((smallPrimesAt h z).card : ℝ) =
                    (q ^ (z + u' - v'))⁻¹ * (((A0Good K u' y h).card : ℝ) *
                      ((smallPrimesAt h z).card : ℝ)) := by ring
                rw [hassoc]
                exact mul_le_mul hS_le2
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left
                      (mul_le_mul hJ_triv hP_triv (Nat.cast_nonneg _) (by positivity))
                      (by positivity))
                    (by positivity))
                  (by positivity) (by norm_num)
          _ ≤ (4 / (c_cell : ℝ)) * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
                q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
              4 * C_mob * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n := by
              refine add_le_add ?_ ?_
              · apply le_of_eq
                dsimp only [M_main]
                have hy1 : (y : ℝ) + 1 ≠ 0 := by positivity
                have hc_ne : (c_cell : ℝ) ≠ 0 := hc_pos_R.ne'
                calc
                  2 * dswDensity K y h *
                      ((q ^ (z + u' - v'))⁻¹ *
                        (2 * Real.exp (2 * q) * q ^ u' / ((y : ℝ) + 1)) *
                        (q ^ z / (c_cell : ℝ)) *
                        (q ^ (n - v') * (Real.exp (2 * q) / ((y : ℝ) + 1)) *
                          ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve)))
                    = (4 / (c_cell : ℝ)) * (Real.exp (2 * q) * Real.exp (2 * q)) *
                        ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
                        (((q ^ (z + u' - v'))⁻¹ * (q ^ u' * q ^ z)) * q ^ (n - v')) *
                        dswDensity K y h / ((y : ℝ) + 1) ^ 2 := by
                          field_simp [hy1, hc_ne]; ring
                  _ = (4 / (c_cell : ℝ)) * Real.exp (4 * q) *
                        ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
                        q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 := by
                          rw [hexp4, hinv_qzu, hqn_eq]
              · rw [hinv_qzu]
                linarith [mul_le_mul_of_nonneg_left hqv_Merr (by norm_num : (0 : ℝ) ≤ 2)]
      have hIcc_le_n : ((Finset.Icc c_cell b_cell).card : ℝ) ≤ (n : ℝ) := by
        have hnat : (Finset.Icc c_cell b_cell).card ≤ n := by
          rw [Nat.card_Icc]; omega
        exact_mod_cast hnat
      have hIcc_le_n1 : ((Finset.Icc c_cell b_cell).card : ℝ) ≤ (n : ℝ) + 1 := by
        linarith
      have hcard_div_c : ((Finset.Icc c_cell b_cell).card : ℝ) * (4 / (c_cell : ℝ)) ≤ 40 := by
        rw [← mul_div_assoc, div_le_iff₀ hc_pos_R]
        have hn10' : (n : ℝ) ≤ 10 * (c_cell : ℝ) := by exact_mod_cast hn10.le
        linarith
      have hsum_z :
          ‖∑ z ∈ Finset.Icc c_cell b_cell, sliceModelB n y K_sieve v' u' z h‖ ≤
            40 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
                q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
              4 * C_mob * ((n : ℝ) + 1) * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hz_pt).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul, mul_add]
        refine add_le_add ?_ ?_
        · have hassoc :
              ((Finset.Icc c_cell b_cell).card : ℝ) *
                  ((4 / (c_cell : ℝ)) * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
                    q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2) =
                (((Finset.Icc c_cell b_cell).card : ℝ) * (4 / (c_cell : ℝ))) *
                  (Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
                    q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2) := by ring
          rw [hassoc]
          have h1 := mul_le_mul_of_nonneg_right hcard_div_c
            (show 0 ≤ Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
              q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 by positivity)
          exact h1.trans_eq (by ring)
        · have h1 := mul_le_mul_of_nonneg_right hIcc_le_n1
            (show 0 ≤ 4 * C_mob * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n by positivity)
          exact h1.trans_eq (by ring)
      calc
        2 * ‖∑ z ∈ Finset.Icc c_cell b_cell, sliceModelB n y K_sieve v' u' z h‖
          ≤ 2 * (40 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
              q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
            4 * C_mob * ((n : ℝ) + 1) * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n) :=
            mul_le_mul_of_nonneg_left hsum_z (by norm_num)
        _ = 80 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
              q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
            8 * C_mob * ((n : ℝ) + 1) * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n := by ring
    refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    have h88_4 : 88 * C_mob * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n +
        8 * C_mob * ((n : ℝ) + 1) * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n +
        4 * C_mob * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n ≤ E_err_pt := by
      dsimp only [E_err_pt]
      have h92 : (92 : ℝ) + 8 * ((n : ℝ) + 1) ≤ 100 * ((n : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg (α := ℝ) n
        linarith
      have hnn : 0 ≤ C_mob * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n := by positivity
      have hprod := mul_le_mul_of_nonneg_right h92 hnn
      linarith
    have h172 :
        88 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
            q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
          80 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
            q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
          4 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
            q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 = E_main_pt := by
      dsimp only [E_main_pt]; ring
    linarith
  have hE_nn : 0 ≤ E_main_pt + E_err_pt := by
    dsimp only [E_main_pt, E_err_pt]; positivity
  have hVcard : (V_sub.card : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hV).trans_eq (Finset.card_range (n + 1))
  have hUcard : (U_sub.card : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hU).trans_eq (Finset.card_range (n + 1))
  calc
    ‖∑ v' ∈ V_sub, ∑ u' ∈ U_sub, _‖
      ≤ ∑ v' ∈ V_sub, ‖∑ u' ∈ U_sub, _‖ := norm_sum_le _ _
    _ ≤ ∑ v' ∈ V_sub, ∑ u' ∈ U_sub, ‖_‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ _v' ∈ V_sub, ∑ _u' ∈ U_sub, (E_main_pt + E_err_pt) :=
        Finset.sum_le_sum fun v' hv' => Finset.sum_le_sum fun u' hu' => hslice v' hv' u' hu'
    _ = (V_sub.card : ℝ) * ((U_sub.card : ℝ) * (E_main_pt + E_err_pt)) := by simp; ring
    _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * (E_main_pt + E_err_pt)) :=
        mul_le_mul hVcard (mul_le_mul_of_nonneg_right hUcard hE_nn) (by positivity) (by positivity)
    _ = 172 * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
            q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
          100 * C_mob * ((n : ℝ) + 1) ^ 3 * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n := by
        dsimp only [E_main_pt, E_err_pt]; ring

/-! ## Section 3: Exponential Power-Saving Helper & Elementary Exponential Bounds -/

theorem nat_le_two_pow (m : ℕ) : (m : ℝ) ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

theorem nat_le_four_pow (m : ℕ) : (m : ℝ) ≤ (4 : ℝ) ^ m :=
  (nat_le_two_pow m).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) m)

theorem poly_exp_le_targetScale (hq : 3 ≤ Fintype.card K)
    {C₀ α ε : ℝ} (hC₀ : 0 ≤ C₀) (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y ≤ n, ∀ h : K[X],
      C₀ * ((n : ℝ) + 1) ^ 14 * (Fintype.card K : ℝ) ^ (-(α * (n : ℝ))) *
        (Fintype.card K : ℝ) ^ n ≤ targetScale n y h ε := by
  let q : ℝ := Fintype.card K
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  let C₁ : ℝ := C₀ + 1
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; linarith
  have hv := tendsto_pow_const_div_const_pow_of_one_lt 17 (Real.one_lt_rpow hq1 hα)
  have htarget_pos : 0 < ε * (1 / 3 : ℝ) ^ (Fintype.card K + 3) / (C₁ * (2 : ℝ) ^ 17) := by
    positivity
  filter_upwards [hv.eventually (gt_mem_nhds htarget_pos), eventually_ge_atTop 1] with n hn hn1
  intro y hy h
  change (n : ℝ) ^ 17 / (q ^ α) ^ n <
    ε * (1 / 3 : ℝ) ^ (Fintype.card K + 3) / (C₁ * (2 : ℝ) ^ 17) at hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
  have hpow17 : ((n : ℝ) + 1) ^ 17 ≤ (2 : ℝ) ^ 17 * (n : ℝ) ^ 17 := by
    calc
      ((n : ℝ) + 1) ^ 17 ≤ (2 * (n : ℝ)) ^ 17 := pow_le_pow_left₀ (by positivity) hn1_le 17
      _ = (2 : ℝ) ^ 17 * (n : ℝ) ^ 17 := mul_pow 2 (n : ℝ) 17
  have hstep1 :
      C₀ * ((n : ℝ) + 1) ^ 14 * q ^ (-(α * (n : ℝ))) * (((n : ℝ) + 1) * (n : ℝ) ^ 2) ≤
        ε * (1 / 3 : ℝ) ^ (Fintype.card K + 3) := by
    have h14_3 : ((n : ℝ) + 1) ^ 14 * (((n : ℝ) + 1) * (n : ℝ) ^ 2) ≤ ((n : ℝ) + 1) ^ 17 := by
      have hsq : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      calc
        ((n : ℝ) + 1) ^ 14 * (((n : ℝ) + 1) * (n : ℝ) ^ 2)
          ≤ ((n : ℝ) + 1) ^ 14 * (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
        _ = ((n : ℝ) + 1) ^ 17 := by ring
    rw [Real.rpow_neg hq0.le, Real.rpow_mul_natCast hq0.le]
    have hle_C₁ : C₀ ≤ C₁ := by dsimp only [C₁]; linarith
    have hmul := (lt_div_iff₀ (by positivity : 0 < C₁ * (2 : ℝ) ^ 17)).mp hn
    calc
      C₀ * ((n : ℝ) + 1) ^ 14 * ((q ^ α) ^ n)⁻¹ * (((n : ℝ) + 1) * (n : ℝ) ^ 2)
        = C₀ * (((n : ℝ) + 1) ^ 14 * (((n : ℝ) + 1) * (n : ℝ) ^ 2)) * ((q ^ α) ^ n)⁻¹ := by ring
      _ ≤ C₁ * ((2 : ℝ) ^ 17 * (n : ℝ) ^ 17) * ((q ^ α) ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hle_C₁ (h14_3.trans hpow17) (by positivity) hC₁_pos.le) (by positivity)
      _ = ((n : ℝ) ^ 17 / (q ^ α) ^ n) * (C₁ * (2 : ℝ) ^ 17) := by rw [div_eq_mul_inv]; ring
      _ ≤ ε * (1 / 3 : ℝ) ^ (Fintype.card K + 3) := hmul.le
  have hd := hstep1.trans (mul_le_mul_of_nonneg_left (density_cost hq hy h) hε.le)
  have hc := mul_le_mul_of_nonneg_right hd (show 0 ≤ q ^ n by positivity)
  unfold targetScale
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
  exact le_trans (le_of_eq (by ring)) (le_trans hc (le_of_eq (by dsimp only [q]; ring)))

theorem resCost_factor_le {n : ℕ} (hn1 : 1 ≤ n) :
    2 * ((n : ℝ) + 1) ^ 2 * (resCost n + 2 * ((n : ℝ) + 1)) ≤
      (2 : ℝ) ^ 45 * ((n : ℝ) + 1) ^ 14 := by
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have h2 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith
  have hpow10 : ((n : ℝ) + 2) ^ 10 ≤ (2 : ℝ) ^ 10 * ((n : ℝ) + 1) ^ 10 := by
    calc
      ((n : ℝ) + 2) ^ 10 ≤ (2 * ((n : ℝ) + 1)) ^ 10 := pow_le_pow_left₀ (by positivity) h2 10
      _ = (2 : ℝ) ^ 10 * ((n : ℝ) + 1) ^ 10 := mul_pow 2 ((n : ℝ) + 1) 10
  have h1_le10 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 10 :=
    le_self_pow₀ (by linarith) (by decide : (10 : ℕ) ≠ 0)
  have h12_le14 : ((n : ℝ) + 1) ^ 12 ≤ ((n : ℝ) + 1) ^ 14 :=
    pow_le_pow_right₀ (by linarith) (by decide : 12 ≤ 14)
  unfold resCost
  have hconst : (2 : ℝ) * ((2 : ℝ) ^ 10 * ((1 + 2 ^ 10 * 2 ^ 10) * 2 ^ 10) + 2) ≤ (2 : ℝ) ^ 45 := by
    norm_num
  calc
    2 * ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 2) ^ 10 * ((1 + 2 ^ 10 * 2 ^ 10) * 2 ^ 10) + 2 * ((n : ℝ) + 1))
      ≤ 2 * ((n : ℝ) + 1) ^ 2 *
          ((2 : ℝ) ^ 10 * ((n : ℝ) + 1) ^ 10 * ((1 + 2 ^ 10 * 2 ^ 10) * 2 ^ 10) +
            2 * ((n : ℝ) + 1) ^ 10) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hpow10 (by positivity))
            (mul_le_mul_of_nonneg_left h1_le10 (by norm_num)))
          (by positivity)
    _ = (2 * ((2 : ℝ) ^ 10 * ((1 + 2 ^ 10 * 2 ^ 10) * 2 ^ 10) + 2)) * ((n : ℝ) + 1) ^ 12 := by ring
    _ ≤ (2 : ℝ) ^ 45 * ((n : ℝ) + 1) ^ 14 :=
        mul_le_mul hconst h12_le14 (by positivity) (by positivity)

/-! ## Section 4: Shifted Cell Geometry Lemma -/

set_option maxHeartbeats 800000 in
omit [Field K] in
theorem cell_geometry_all
    {x_u X_u x_v X_v m₀ η₀ : ℝ}
    (hm₀ : 0 < m₀) (hη₀_def : η₀ = m₀ / 1000000000)
    (hcell_m : m₀ ≤ margin x_u X_u x_v X_v)
    (hw_u : X_u - x_u ≤ 10 * η₀) (hw_v : X_v - x_v ≤ 10 * η₀)
    (hxu : 1 / 3 ≤ x_u) (huX : x_u < X_u) (hUv : X_u < x_v)
    (hvX : x_v < X_v) (hXv : X_v ≤ 19 / 40)
    {n y D_max : ℕ}
    (hn_large : 1000 ≤ η₀ * (n : ℝ))
    (hD_E : 10 * D_max ≤ level η₀ n)
    (hy_D : Fintype.card K + 46 * y ≤ D_max)
    {V_sub U_sub : Finset ℕ}
    (hV : V_sub ⊆ interval n x_v X_v)
    (hU : U_sub ⊆ interval n x_u X_u) :
    let E := level η₀ n
    let E_disp := 2 * E
    let c_cell := n - 2 * ⌊x_v * (n : ℝ)⌋₊ - 8000 * E
    let b_cell := (3 * n - (5 * ⌈X_u * (n : ℝ)⌉₊ + ⌈X_v * (n : ℝ)⌉₊) - 3 * E) / 3
    let gap := ⌊(1 / 20 : ℝ) * (n : ℝ)⌋₊
    let d_b := 1 - 2 * X_v - 3000 * η₀
    y < c_cell ∧
    n < 10 * c_cell ∧
    b_cell < 2 * c_cell ∧
    D_max ≤ E_disp ∧
    20 * D_max ≤ n ∧
    (c_cell : ℝ) ≤ d_b * (n : ℝ) ∧
    V_sub ⊆ Finset.range (n + 1) ∧
    U_sub ⊆ Finset.range (n + 1) ∧
    (∀ v' ∈ V_sub, 2 * v' ≤ n ∧ D_max ≤ v' ∧ Fintype.card K + 46 * y ≤ n - v' ∧
      D_max ≤ n - v' ∧ (n - v') + gap ≤ n ∧ (n - v') + D_max ≤ 2 * (n - (n - v') - gap)) ∧
    (∀ u' ∈ U_sub, b_cell + u' + D_max ≤ n ∧ 2 * D_max ≤ u' ∧
      Fintype.card K + 46 * y ≤ u' ∧ Fintype.card K + 46 * y ≤ n - u' ∧
      gap ≤ n - u' ∧ gap ≤ u') ∧
    (∀ v' ∈ V_sub, ∀ u' ∈ U_sub, u' + v' ≤ n ∧ u' + D_max ≤ v' ∧ v' ≤ c_cell + u') ∧
    (∀ v' ∈ V_sub, ∀ u' ∈ U_sub, ∀ g₁ ≤ D_max,
      let n₁ := n - g₁
      let u₁ := u' - g₁
      let v₁ := v' - g₁
      Region n₁ u₁ v₁ (2 * E_disp) ∧
        cutoff n₁ v₁ E_disp ≤ c_cell ∧
        3 * b_cell < n₁ - u₁ ∧
        3 * n₁ ≤ 3 * b_cell + 5 * u₁ + v₁ + 5000 * E_disp ∧
        (η₀ / 2) * (n₁ : ℝ) ≤ (E_disp : ℝ)) ∧
    (∀ v' ∈ V_sub, ∀ u' ∈ U_sub, ∀ g₁ ≤ D_max,
      let n₁ := n - g₁
      let v₁ := v' - g₁
      Region n₁ u' v₁ (2 * E_disp) ∧ b_cell ≤ boundary n₁ u' v₁) := by
  intro E E_disp c_cell b_cell gap d_b
  have hxu_pos : 0 < x_u := by linarith
  have hXu_pos : 0 < X_u := by linarith
  have hxv_pos : 0 < x_v := by linarith
  have hXv_pos : 0 < X_v := by linarith
  have hη₀_pos : 0 < η₀ := by rw [hη₀_def]; positivity
  have hm₀_eq : m₀ = 1000000000 * η₀ := by rw [hη₀_def]; ring
  have hm1 : 1000000000 * η₀ ≤ x_v - X_u :=
    hm₀_eq ▸ hcell_m.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hm2 : 1000000000 * η₀ ≤ 3 - (5 * X_v + 2 * X_u) :=
    hm₀_eq ▸ hcell_m.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hm3 : 1000000000 * η₀ ≤ 14 * x_u + 8 * x_v - 9 :=
    hm₀_eq ▸ hcell_m.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm4 : 1000000000 * η₀ ≤ x_u + 6 * x_v - 3 :=
    hm₀_eq ▸ hcell_m.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη₀_ub : η₀ ≤ 3 / 1000000000 := by linarith
  have hn_pos_R : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : (n : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg (α := ℝ) n)
    rw [hn0, mul_zero] at hn_large; linarith
  have hηn_ub : η₀ * (n : ℝ) ≤ (3 / 1000000000 : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hη₀_ub hn_pos_R.le
  have hm1_n : 1000000000 * (η₀ * (n : ℝ)) ≤ x_v * (n : ℝ) - X_u * (n : ℝ) := by
    calc 1000000000 * (η₀ * (n : ℝ)) = (1000000000 * η₀) * (n : ℝ) := by ring
      _ ≤ (x_v - X_u) * (n : ℝ) := mul_le_mul_of_nonneg_right hm1 hn_pos_R.le
      _ = x_v * (n : ℝ) - X_u * (n : ℝ) := by ring
  have hm2_n : 1000000000 * (η₀ * (n : ℝ)) ≤
      3 * (n : ℝ) - (5 * (X_v * (n : ℝ)) + 2 * (X_u * (n : ℝ))) := by
    calc 1000000000 * (η₀ * (n : ℝ)) = (1000000000 * η₀) * (n : ℝ) := by ring
      _ ≤ (3 - (5 * X_v + 2 * X_u)) * (n : ℝ) := mul_le_mul_of_nonneg_right hm2 hn_pos_R.le
      _ = 3 * (n : ℝ) - (5 * (X_v * (n : ℝ)) + 2 * (X_u * (n : ℝ))) := by ring
  have hm3_n : 1000000000 * (η₀ * (n : ℝ)) ≤
      14 * (x_u * (n : ℝ)) + 8 * (x_v * (n : ℝ)) - 9 * (n : ℝ) := by
    calc 1000000000 * (η₀ * (n : ℝ)) = (1000000000 * η₀) * (n : ℝ) := by ring
      _ ≤ (14 * x_u + 8 * x_v - 9) * (n : ℝ) := mul_le_mul_of_nonneg_right hm3 hn_pos_R.le
      _ = 14 * (x_u * (n : ℝ)) + 8 * (x_v * (n : ℝ)) - 9 * (n : ℝ) := by ring
  have hm4_n : 1000000000 * (η₀ * (n : ℝ)) ≤
      x_u * (n : ℝ) + 6 * (x_v * (n : ℝ)) - 3 * (n : ℝ) := by
    calc 1000000000 * (η₀ * (n : ℝ)) = (1000000000 * η₀) * (n : ℝ) := by ring
      _ ≤ (x_u + 6 * x_v - 3) * (n : ℝ) := mul_le_mul_of_nonneg_right hm4 hn_pos_R.le
      _ = x_u * (n : ℝ) + 6 * (x_v * (n : ℝ)) - 3 * (n : ℝ) := by ring
  have hw_u_n : X_u * (n : ℝ) - x_u * (n : ℝ) ≤ 10 * (η₀ * (n : ℝ)) := by
    calc X_u * (n : ℝ) - x_u * (n : ℝ) = (X_u - x_u) * (n : ℝ) := by ring
      _ ≤ (10 * η₀) * (n : ℝ) := mul_le_mul_of_nonneg_right hw_u hn_pos_R.le
      _ = 10 * (η₀ * (n : ℝ)) := by ring
  have hw_v_n : X_v * (n : ℝ) - x_v * (n : ℝ) ≤ 10 * (η₀ * (n : ℝ)) := by
    calc X_v * (n : ℝ) - x_v * (n : ℝ) = (X_v - x_v) * (n : ℝ) := by ring
      _ ≤ (10 * η₀) * (n : ℝ) := mul_le_mul_of_nonneg_right hw_v hn_pos_R.le
      _ = 10 * (η₀ * (n : ℝ)) := by ring
  have huX_n : x_u * (n : ℝ) ≤ X_u * (n : ℝ) := mul_le_mul_of_nonneg_right huX.le hn_pos_R.le
  have hvX_n : x_v * (n : ℝ) ≤ X_v * (n : ℝ) := mul_le_mul_of_nonneg_right hvX.le hn_pos_R.le
  have hUv_n : X_u * (n : ℝ) ≤ x_v * (n : ℝ) := mul_le_mul_of_nonneg_right hUv.le hn_pos_R.le
  have hXv_n : X_v * (n : ℝ) ≤ (19 / 40 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hXv hn_pos_R.le
  have hxu_n : (1 / 3 : ℝ) * (n : ℝ) ≤ x_u * (n : ℝ) := mul_le_mul_of_nonneg_right hxu hn_pos_R.le
  have hE_ge : η₀ * (n : ℝ) ≤ (E : ℝ) := Nat.le_ceil _
  have hE_lt : (E : ℝ) < η₀ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hE_1000 : 1000 ≤ E := (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  have hE_ub : (E : ℝ) ≤ (1001 / 1000 : ℝ) * (η₀ * (n : ℝ)) := by linarith
  have hD_R : 10 * (D_max : ℝ) ≤ (E : ℝ) := by exact_mod_cast hD_E
  have hy_R : (Fintype.card K : ℝ) + 46 * (y : ℝ) ≤ (D_max : ℝ) := by exact_mod_cast hy_D
  let u_min := ⌊x_u * (n : ℝ)⌋₊
  let u_max := ⌈X_u * (n : ℝ)⌉₊
  let v_min := ⌊x_v * (n : ℝ)⌋₊
  let v_max := ⌈X_v * (n : ℝ)⌉₊
  have hu_min_le : (u_min : ℝ) ≤ x_u * (n : ℝ) := Nat.floor_le (by positivity)
  have hu_min_gt : x_u * (n : ℝ) - 1 < (u_min : ℝ) := Nat.sub_one_lt_floor _
  have hv_min_le : (v_min : ℝ) ≤ x_v * (n : ℝ) := Nat.floor_le (by positivity)
  have hv_min_gt : x_v * (n : ℝ) - 1 < (v_min : ℝ) := Nat.sub_one_lt_floor _
  have hu_max_ge : X_u * (n : ℝ) ≤ (u_max : ℝ) := Nat.le_ceil _
  have hu_max_lt : (u_max : ℝ) < X_u * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hv_max_ge : X_v * (n : ℝ) ≤ (v_max : ℝ) := Nat.le_ceil _
  have hv_max_lt : (v_max : ℝ) < X_v * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hgap_le_R : (gap : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
  have hgap_gt_R : (1 / 20 : ℝ) * (n : ℝ) - 1 < (gap : ℝ) := Nat.sub_one_lt_floor _
  have hc_eq : c_cell + 2 * v_min + 8000 * E = n := by
    have hle : 2 * v_min + 8000 * E ≤ n := (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
    dsimp only [c_cell, v_min]
    have h1 : 2 * ⌊x_v * (n : ℝ)⌋₊ ≤ n := le_trans (Nat.le_add_right _ _) hle
    have h2 : 8000 * E ≤ n - 2 * ⌊x_v * (n : ℝ)⌋₊ := Nat.le_sub_of_add_le' hle
    omega
  have hc_R : (c_cell : ℝ) = (n : ℝ) - 2 * (v_min : ℝ) - 8000 * (E : ℝ) := by
    have hcast : ((c_cell + 2 * v_min + 8000 * E : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hc_eq
    push_cast at hcast; linarith
  have hb_div : 3 * b_cell ≤ 3 * n - (5 * u_max + v_max) - 3 * E ∧
      3 * n - (5 * u_max + v_max) - 3 * E ≤ 3 * b_cell + 2 := by
    dsimp only [b_cell, u_max, v_max]
    set M := 3 * n - (5 * ⌈X_u * (n : ℝ)⌉₊ + ⌈X_v * (n : ℝ)⌉₊) - 3 * E
    exact ⟨Nat.mul_div_le M 3,
      by have := Nat.div_add_mod M 3; have := Nat.mod_lt M (by decide : 0 < 3); omega⟩
  have h5u_lt_3n : 5 * u_max + v_max + 3 * E ≤ 3 * n :=
    (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  have hb_hi_R : 3 * (b_cell : ℝ) + 5 * (u_max : ℝ) + (v_max : ℝ) + 3 * (E : ℝ) ≤ 3 * (n : ℝ) := by
    have h1 : 3 * b_cell + (5 * u_max + v_max) + 3 * E ≤ 3 * n := by
      have := hb_div.1
      clear_value E E_disp c_cell b_cell gap d_b u_min u_max v_min v_max
      omega
    exact_mod_cast (by simpa [add_assoc] using h1 : _ ≤ _)
  have hb_lo_R : 3 * (n : ℝ) ≤
      3 * (b_cell : ℝ) + 5 * (u_max : ℝ) + (v_max : ℝ) + 3 * (E : ℝ) + 2 := by
    have h1 : 3 * n ≤ 3 * b_cell + (5 * u_max + v_max) + 3 * E + 2 := by
      have := hb_div.2
      clear_value E E_disp c_cell b_cell gap d_b u_min u_max v_min v_max
      omega
    exact_mod_cast (by simpa [add_assoc] using h1 : _ ≤ _)
  have hreg_min : Region n u_min v_min (2 * E_disp) := by
    dsimp only [E_disp]
    exact ⟨(Nat.cast_le (α := ℝ)).mp (by push_cast; linarith),
      (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith),
      (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith),
      (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith),
      (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)⟩
  have hreg_max : Region n u_max v_max (2 * E_disp) := by
    dsimp only [E_disp]
    exact ⟨(Nat.cast_le (α := ℝ)).mp (by push_cast; linarith),
      (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith),
      (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith),
      (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith),
      (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)⟩
  have hb_min := bounds hreg_min
  have hb_max := bounds hreg_max
  have hcut_min_le_c : cutoff n v_min E_disp ≤ c_cell := by
    dsimp only [c_cell, E_disp, v_min]; unfold cutoff
    exact Nat.sub_le_sub_left ((Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)) _
  have hb_le_bnd_max : b_cell ≤ boundary n u_max v_max := by
    dsimp only [b_cell, u_max, v_max]; unfold boundary
    exact Nat.div_le_div_right (Nat.sub_le _ _)
  have hbnd_max_le_min : boundary n u_max v_max ≤ boundary n u_min v_min := by
    have hu_le : u_min ≤ u_max := (Nat.cast_le (α := ℝ)).mp (by linarith)
    have hv_le : v_min ≤ v_max := (Nat.cast_le (α := ℝ)).mp (by linarith)
    unfold boundary
    exact Nat.div_le_div_right (Nat.sub_le_sub_left
      (Nat.add_le_add (Nat.mul_le_mul_left 5 hu_le) hv_le) _)
  have hn10 : n < 10 * c_cell := lt_of_lt_of_le hb_min.2.2.1 (Nat.mul_le_mul_left 10 hcut_min_le_c)
  have hbc2 : b_cell < 2 * c_cell :=
    lt_of_le_of_lt (hb_le_bnd_max.trans hbnd_max_le_min)
      (lt_of_lt_of_le hb_min.2.1 (Nat.mul_le_mul_left 2 hcut_min_le_c))
  have h3b_max_R : 3 * (b_cell : ℝ) + (u_max : ℝ) + 1 ≤ (n : ℝ) := by
    have h1 : 3 * b_cell < n - u_max :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 3 hb_le_bnd_max) hb_max.1
    have hu_le_n : u_max ≤ n := (Nat.cast_le (α := ℝ)).mp (by linarith)
    have h2 : 3 * b_cell + u_max + 1 ≤ n := by
      clear hb_min hb_max hcut_min_le_c hb_le_bnd_max hbnd_max_le_min hreg_min hreg_max hb_div
      clear_value E E_disp c_cell b_cell gap d_b u_min u_max v_min v_max
      omega
    exact_mod_cast h2
  have hyc : y < c_cell := (Nat.cast_lt (α := ℝ)).mp
    (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card K), Nat.cast_nonneg (α := ℝ) y])
  have hD_Edisp : D_max ≤ E_disp :=
    le_trans (Nat.le_mul_of_pos_left D_max (by decide : 0 < 10))
      (hD_E.trans (Nat.le_mul_of_pos_left E (by decide : 0 < 2)))
  have hD20 : 20 * D_max ≤ n :=
    (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) D_max])
  have hc_le_db : (c_cell : ℝ) ≤ d_b * (n : ℝ) := by
    have hdb_R : d_b * (n : ℝ) = (n : ℝ) - 2 * (X_v * (n : ℝ)) - 3000 * (η₀ * (n : ℝ)) := by
      dsimp only [d_b]; ring
    rw [hdb_R]; linarith
  have hV_range : V_sub ⊆ Finset.range (n + 1) := fun v' hv' => (mem_filter.mp (hV hv')).1
  have hU_range : U_sub ⊆ Finset.range (n + 1) := fun u' hu' => (mem_filter.mp (hU hu')).1
  have hv_R : ∀ v' ∈ V_sub, (v_min : ℝ) ≤ (v' : ℝ) ∧ (v' : ℝ) ≤ (v_max : ℝ) ∧
      x_v * (n : ℝ) ≤ (v' : ℝ) ∧ (v' : ℝ) ≤ X_v * (n : ℝ) := fun v' hv' => by
    obtain ⟨_, h1, h2⟩ := mem_filter.mp (hV hv')
    exact ⟨hv_min_le.trans h1, h2.trans hv_max_ge, h1, h2⟩
  have hu_R : ∀ u' ∈ U_sub, (u_min : ℝ) ≤ (u' : ℝ) ∧ (u' : ℝ) ≤ (u_max : ℝ) ∧
      x_u * (n : ℝ) ≤ (u' : ℝ) ∧ (u' : ℝ) ≤ X_u * (n : ℝ) := fun u' hu' => by
    obtain ⟨_, h1, h2⟩ := mem_filter.mp (hU hu')
    exact ⟨hu_min_le.trans h1, h2.trans hu_max_ge, h1, h2⟩
  refine ⟨hyc, hn10, hbc2, hD_Edisp, hD20, hc_le_db, hV_range, hU_range, ?_, ?_, ?_, ?_, ?_⟩
  · intro v' hv'
    obtain ⟨_, _, hv_lo, hv_hi⟩ := hv_R v' hv'
    have hv_le_n : v' ≤ n := Nat.le_of_lt_succ (mem_range.mp (hV_range hv'))
    have hnv_R : ((n - v' : ℕ) : ℝ) = (n : ℝ) - (v' : ℝ) := Nat.cast_sub hv_le_n
    have hnv_gap_le : (n - v') + gap ≤ n :=
      (Nat.cast_le (α := ℝ)).mp (by push_cast; rw [hnv_R]; linarith)
    have hsub2_R : ((n - (n - v') - gap : ℕ) : ℝ) = (v' : ℝ) - (gap : ℝ) := by
      have h1 : n - (n - v') = v' := Nat.sub_sub_self hv_le_n
      have h2 : gap ≤ v' := (Nat.cast_le (α := ℝ)).mp (by linarith)
      rw [h1, Nat.cast_sub h2]
    exact ⟨(Nat.cast_le (α := ℝ)).mp (by push_cast; linarith),
      (Nat.cast_le (α := ℝ)).mp (by linarith [Nat.cast_nonneg (α := ℝ) D_max]),
      (Nat.cast_le (α := ℝ)).mp (by push_cast; rw [hnv_R]; linarith),
      (Nat.cast_le (α := ℝ)).mp (by rw [hnv_R]; linarith [Nat.cast_nonneg (α := ℝ) D_max]),
      hnv_gap_le,
      (Nat.cast_le (α := ℝ)).mp
        (by push_cast; rw [hnv_R, hsub2_R]; linarith [Nat.cast_nonneg (α := ℝ) D_max])⟩
  · intro u' hu'
    obtain ⟨_, hu_max_i, hu_lo, hu_hi⟩ := hu_R u' hu'
    have hu_le_n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp (hU_range hu'))
    have hnu_R : ((n - u' : ℕ) : ℝ) = (n : ℝ) - (u' : ℝ) := Nat.cast_sub hu_le_n
    exact ⟨(Nat.cast_le (α := ℝ)).mp
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) D_max, Nat.cast_nonneg (α := ℝ) b_cell]),
      (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) D_max]),
      (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith),
      (Nat.cast_le (α := ℝ)).mp (by push_cast; rw [hnu_R]; linarith),
      (Nat.cast_le (α := ℝ)).mp (by rw [hnu_R]; linarith),
      (Nat.cast_le (α := ℝ)).mp (by linarith)⟩
  · intro v' hv' u' hu'
    obtain ⟨_, _, hv_lo, hv_hi⟩ := hv_R v' hv'
    obtain ⟨_, _, hu_lo, hu_hi⟩ := hu_R u' hu'
    exact ⟨(Nat.cast_le (α := ℝ)).mp (by push_cast; linarith),
      (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) D_max]),
      (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)⟩
  · intro v' hv' u' hu' g₁ hg₁
    obtain ⟨hv_min_i, hv_max_i, hv_lo, hv_hi⟩ := hv_R v' hv'
    obtain ⟨hu_min_i, hu_max_i, hu_lo, hu_hi⟩ := hu_R u' hu'
    have hg1_R : (g₁ : ℝ) ≤ (D_max : ℝ) := by exact_mod_cast hg₁
    have hg1_n : g₁ ≤ n := (Nat.cast_le (α := ℝ)).mp (by linarith [Nat.cast_nonneg (α := ℝ) D_max])
    have hg1_u : g₁ ≤ u' := (Nat.cast_le (α := ℝ)).mp (by linarith [Nat.cast_nonneg (α := ℝ) D_max])
    have hg1_v : g₁ ≤ v' := (Nat.cast_le (α := ℝ)).mp (by linarith [Nat.cast_nonneg (α := ℝ) D_max])
    have hu'_n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp (hU_range hu'))
    have hn1_R : ((n - g₁ : ℕ) : ℝ) = (n : ℝ) - (g₁ : ℝ) := Nat.cast_sub hg1_n
    have hu1_R : ((u' - g₁ : ℕ) : ℝ) = (u' : ℝ) - (g₁ : ℝ) := Nat.cast_sub hg1_u
    have hv1_R : ((v' - g₁ : ℕ) : ℝ) = (v' : ℝ) - (g₁ : ℝ) := Nat.cast_sub hg1_v
    dsimp only [E_disp]
    have hreg1 : Region (n - g₁) (u' - g₁) (v' - g₁) (2 * (2 * E)) :=
      ⟨(Nat.cast_le (α := ℝ)).mp (by push_cast; linarith),
       (Nat.cast_le (α := ℝ)).mp (by push_cast; rw [hu1_R, hv1_R]; linarith [Nat.cast_nonneg (α := ℝ) g₁]),
       (Nat.cast_le (α := ℝ)).mp (by push_cast; rw [hv1_R, hu1_R, hn1_R]; linarith [Nat.cast_nonneg (α := ℝ) g₁]),
       (Nat.cast_le (α := ℝ)).mp (by push_cast; rw [hn1_R, hu1_R, hv1_R]; linarith [Nat.cast_nonneg (α := ℝ) g₁]),
       (Nat.cast_le (α := ℝ)).mp (by push_cast; rw [hn1_R, hu1_R, hv1_R]; linarith [Nat.cast_nonneg (α := ℝ) g₁])⟩
    have hcut1 : cutoff (n - g₁) (v' - g₁) (2 * E) ≤ c_cell := by
      unfold cutoff
      by_cases hle : 2 * (v' - g₁) + 7000 * (2 * E) ≤ n - g₁
      · refine (Nat.cast_le (α := ℝ)).mp ?_
        have hsub1 : (n - g₁) - 2 * (v' - g₁) - 7000 * (2 * E) =
            (n - g₁) - (2 * (v' - g₁) + 7000 * (2 * E)) := Nat.sub_sub _ _ _
        rw [hsub1, Nat.cast_sub hle]
        push_cast; rw [hn1_R, hv1_R]; linarith [Nat.cast_nonneg (α := ℝ) g₁]
      · push Not at hle
        rw [Nat.sub_sub, Nat.sub_eq_zero_of_le hle.le]
        exact Nat.zero_le _
    have h3b_lt : 3 * b_cell < (n - g₁) - (u' - g₁) := by
      have hu1_le_n1 : u' - g₁ ≤ n - g₁ := Nat.sub_le_sub_right hu'_n g₁
      refine (Nat.cast_lt (α := ℝ)).mp ?_
      rw [Nat.cast_sub hu1_le_n1, hn1_R, hu1_R]
      push_cast; linarith
    have h3n1 : 3 * (n - g₁) ≤ 3 * b_cell + 5 * (u' - g₁) + (v' - g₁) + 5000 * (2 * E) :=
      (Nat.cast_le (α := ℝ)).mp
        (by push_cast; rw [hn1_R, hu1_R, hv1_R]; linarith [Nat.cast_nonneg (α := ℝ) g₁])
    have he1 : (η₀ / 2) * ((n - g₁ : ℕ) : ℝ) ≤ ((2 * E : ℕ) : ℝ) := by
      rw [hn1_R]; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) g₁, mul_nonneg hη₀_pos.le (Nat.cast_nonneg (α := ℝ) g₁)]
    exact ⟨hreg1, hcut1, h3b_lt, h3n1, he1⟩
  · intro v' hv' u' hu' g₁ hg₁
    obtain ⟨_, hv_max_i, hv_lo, hv_hi⟩ := hv_R v' hv'
    obtain ⟨_, hu_max_i, hu_lo, hu_hi⟩ := hu_R u' hu'
    have hg1_R : (g₁ : ℝ) ≤ (D_max : ℝ) := by exact_mod_cast hg₁
    have hg1_n : g₁ ≤ n := (Nat.cast_le (α := ℝ)).mp (by linarith [Nat.cast_nonneg (α := ℝ) D_max])
    have hg1_v : g₁ ≤ v' := (Nat.cast_le (α := ℝ)).mp (by linarith [Nat.cast_nonneg (α := ℝ) D_max])
    have hn1_R : ((n - g₁ : ℕ) : ℝ) = (n : ℝ) - (g₁ : ℝ) := Nat.cast_sub hg1_n
    have hv1_R : ((v' - g₁ : ℕ) : ℝ) = (v' : ℝ) - (g₁ : ℝ) := Nat.cast_sub hg1_v
    dsimp only [E_disp]
    have hreg2 : Region (n - g₁) u' (v' - g₁) (2 * (2 * E)) :=
      ⟨(Nat.cast_le (α := ℝ)).mp (by push_cast; linarith),
       (Nat.cast_le (α := ℝ)).mp (by push_cast; rw [hv1_R]; linarith [Nat.cast_nonneg (α := ℝ) g₁]),
       (Nat.cast_le (α := ℝ)).mp (by push_cast; rw [hv1_R, hn1_R]; linarith [Nat.cast_nonneg (α := ℝ) g₁]),
       (Nat.cast_le (α := ℝ)).mp (by push_cast; rw [hn1_R, hv1_R]; linarith [Nat.cast_nonneg (α := ℝ) g₁]),
       (Nat.cast_le (α := ℝ)).mp (by push_cast; rw [hn1_R, hv1_R]; linarith [Nat.cast_nonneg (α := ℝ) g₁])⟩
    have hbnd2 : b_cell ≤ boundary (n - g₁) u' (v' - g₁) := by
      unfold boundary
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 3)]
      have h5_le : 5 * u' + (v' - g₁) ≤ 3 * (n - g₁) :=
        (Nat.cast_le (α := ℝ)).mp
          (by push_cast; rw [hv1_R, hn1_R]; linarith [Nat.cast_nonneg (α := ℝ) g₁])
      refine (Nat.cast_le (α := ℝ)).mp ?_
      rw [Nat.cast_sub h5_le]
      push_cast; rw [hn1_R, hv1_R]; linarith [Nat.cast_nonneg (α := ℝ) g₁]
    exact ⟨hreg2, hbnd2⟩

/-! ## Section 5: Complete Single-Cell Theorem (`single_cell_raw_bound`) -/

set_option maxHeartbeats 3000000 in
theorem single_cell_raw_bound
    (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p] (hp : 3 ≤ p)
    (x_u X_u x_v X_v m₀ η₀ ε_cell : ℝ)
    (hm₀ : 0 < m₀) (hη₀_def : η₀ = m₀ / 1000000000)
    (hcell_m : m₀ ≤ margin x_u X_u x_v X_v)
    (hw_u : X_u - x_u ≤ 10 * η₀) (hw_v : X_v - x_v ≤ 10 * η₀)
    (hxu : 1 / 3 ≤ x_u) (huX : x_u < X_u) (hUv : X_u < x_v)
    (hvX : x_v < X_v) (hXv : X_v ≤ 19 / 40)
    (hε : 0 < ε_cell) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ V_sub U_sub : Finset ℕ,
      V_sub ⊆ interval n x_v X_v →
      U_sub ⊆ interval n x_u X_u →
      ∀ (a : K), a ≠ 0 → ∀ h : K[X], h ≠ 0 →
      h - C (1 - a) * X ^ n ∈ dswV K n →
      ‖cellRawSum K n y V_sub U_sub h‖ ≤ targetScale n y h ε_cell := by
  have hprime : p.Prime := CharP.char_is_prime K p
  obtain ⟨m_deg, _, hm_card⟩ := FiniteField.card K p
  have hp_odd : Odd p := hprime.odd_of_ne_two (by omega)
  have ho : Odd (Fintype.card K) := hm_card ▸ hp_odd.pow
  have hq : 3 ≤ Fintype.card K := by
    rw [hm_card]
    exact hp.trans (Nat.le_self_pow m_deg.ne_zero p)
  obtain ⟨ψ, hψ⟩ := exists_nontrivial_addChar (F := K) p
  let q : ℝ := Fintype.card K
  have hq_ge1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := K)
  have hη₀_pos : 0 < η₀ := by rw [hη₀_def]; positivity
  have hm₀_eq : m₀ = 1000000000 * η₀ := by rw [hη₀_def]; ring
  have hm2 : 1000000000 * η₀ ≤ 3 - (5 * X_v + 2 * X_u) :=
    hm₀_eq ▸ hcell_m.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη₀_ub : η₀ ≤ 3 / 1000000000 := by linarith
  -- 1. Small cofactor bounds (`phiD` with `C_φ = 2` and `phiE` with `C_φ = 20`)!
  let d_b : ℝ := 1 - 2 * X_v - 3000 * η₀
  have hdb_pos : 0 < d_b := by dsimp only [d_b]; linarith
  have hdb_lt_xv : d_b < x_v := by dsimp only [d_b]; linarith
  have hxv_nn : 0 ≤ x_v := by linarith
  have hXv_half : X_v < 1 / 2 := by linarith
  have hdb2 : d_b + 2 * X_v < 1 := by dsimp only [d_b]; linarith
  have hε7 : 0 < ε_cell / 7 := by positivity
  obtain ⟨k_D, hk_D_pos, hbd_D⟩ := small_cofactor_slice_bound K p hp
    d_b x_v X_v 2 (ε_cell / 7) hdb_pos hdb_lt_xv hxv_nn hvX hXv_half hdb2 (by norm_num) hε7
  obtain ⟨k_E, hk_E_pos, hbd_E⟩ := small_cofactor_slice_bound K p hp
    d_b x_v X_v 20 (ε_cell / 7) hdb_pos hdb_lt_xv hxv_nn hvX hXv_half hdb2 (by norm_num) hε7
  -- 2. Choose `K₀` depending ONLY on `(q, ε_cell)`!
  let C_sieve : ℝ := 1016 * Real.exp (4 * q) * (2 : ℝ) ^ 19
  let K₀ : ℕ := ⌈C_sieve / (ε_cell / 7)⌉₊ + 1
  have hK₀_bound : C_sieve / (4 : ℝ) ^ K₀ ≤ ε_cell / 7 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : C_sieve / (ε_cell / 7) ≤ (K₀ : ℝ) := by
      dsimp only [K₀]
      push_cast
      linarith [Nat.le_ceil (C_sieve / (ε_cell / 7))]
    have h2 : (K₀ : ℝ) ≤ (4 : ℝ) ^ K₀ := nat_le_four_pow K₀
    have h3 : C_sieve / (ε_cell / 7) ≤ (4 : ℝ) ^ K₀ := h1.trans h2
    rw [div_le_iff₀ hε7, mul_comm] at h3
    exact h3
  -- 3. Choose `k > 0`!
  let k_sieve1 : ℝ := (η₀ / 40) / (62 + 4 * (K₀ : ℝ))
  let k_sieve2 : ℝ := (η₀ / 640) ^ 2
  let k : ℝ := min (min k_D k_E) (min (min k_sieve1 k_sieve2) (1 / 2))
  have hk_pos : 0 < k := by
    dsimp only [k, k_sieve1, k_sieve2]
    exact lt_min (lt_min hk_D_pos hk_E_pos) (lt_min (lt_min (by positivity) (by positivity)) (by norm_num))
  refine ⟨k, hk_pos, fun κ hκ0 hκk => ?_⟩
  have hκ_D : κ < k_D := hκk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_E : κ < k_E := hκk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_s1 : κ < k_sieve1 :=
    hκk.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hκ_s2 : κ < k_sieve2 :=
    hκk.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hκ_half : κ < 1 / 2 := hκk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- 4. Inside `∀ κ`, choose `K_sieve`, `ε₁`, `Cdiv`, `C_mob`, and all `N` thresholds!
  obtain ⟨N_D, hN_D⟩ := hbd_D κ hκ0 hκ_D
  obtain ⟨N_E, hN_E⟩ := hbd_E κ hκ0 hκ_E
  let r : ℕ := ⌈1 / Real.sqrt κ⌉₊
  let K_sieve : ℕ := max 10 (K₀ + 4 * r)
  have hK10 : 10 ≤ K_sieve := le_max_left 10 _
  have hKsieve_cancel : C_sieve / (κ ^ 4 * (4 : ℝ) ^ K_sieve) ≤ ε_cell / 7 := by
    have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
    have hr1 : 1 / Real.sqrt κ ≤ (2 : ℝ) ^ r := (Nat.le_ceil _).trans (nat_le_two_pow r)
    have hr2 : 1 / κ ≤ (4 : ℝ) ^ r := by
      have hsq := pow_le_pow_left₀ (by positivity) hr1 2
      rw [div_pow, one_pow, Real.sq_sqrt hκ0.le] at hsq
      refine hsq.trans_eq ?_
      rw [sq ((2 : ℝ) ^ r), ← mul_pow]
      norm_num
    have hr4 : 1 / κ ^ 4 ≤ (4 : ℝ) ^ (4 * r) := by
      have hp4 := pow_le_pow_left₀ (by positivity) hr2 4
      rw [div_pow, one_pow, ← pow_mul, mul_comm r 4] at hp4
      exact hp4
    have h1_le : 1 ≤ κ ^ 4 * (4 : ℝ) ^ (4 * r) := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hr4
    have hpow_le : (4 : ℝ) ^ K₀ ≤ κ ^ 4 * (4 : ℝ) ^ K_sieve := by
      calc
        (4 : ℝ) ^ K₀ = (4 : ℝ) ^ K₀ * 1 := (mul_one _).symm
        _ ≤ (4 : ℝ) ^ K₀ * (κ ^ 4 * (4 : ℝ) ^ (4 * r)) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = κ ^ 4 * (4 : ℝ) ^ (K₀ + 4 * r) := by rw [pow_add]; ring
        _ ≤ κ ^ 4 * (4 : ℝ) ^ K_sieve :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num) (le_max_right 10 _)) (by positivity)
    exact (div_le_div_of_nonneg_left (by dsimp only [C_sieve]; positivity)
      (by positivity) hpow_le).trans hK₀_bound
  let ε₁ : ℝ := min (1 / 200) (κ / 8)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  obtain ⟨Cdiv0, hCdiv0_pos, hdiv0⟩ := card_monicDivisors_le_rpow (F := K) hε₁_pos
  let Cdiv : ℝ := max 1 Cdiv0
  have hCdiv_ge1 : 1 ≤ Cdiv := le_max_left 1 Cdiv0
  have hdiv : ∀ f : K[X], f ≠ 0 →
      ((monicDivisors f).card : ℝ) ≤ Cdiv * q ^ (ε₁ * (f.natDegree : ℝ)) := fun f hf =>
    (hdiv0 f hf).trans (mul_le_mul_of_nonneg_right (le_max_right 1 Cdiv0) (by positivity))
  obtain ⟨C_mob, hC_mob_pos, hmob⟩ :=
    zero_frequency_moebius_sum_bound (F := K) (show (0 : ℝ) < 1 / 20 by norm_num)
  -- Dispersion thresholds from `cell_mobius_cut` and `cell_smooth_disp` with `η = η₀ / 2`!
  have hη_half : 0 < η₀ / 2 := by positivity
  obtain ⟨N_dispA, hN_dispA⟩ := eventually_atTop.mp (cell_mobius_cut K ho hη_half)
  obtain ⟨N_dispB, hN_dispB⟩ := eventually_atTop.mp (cell_smooth_disp K ho hη_half)
  -- Power-saving thresholds from `poly_exp_le_targetScale` for Pieces 3, 5, 6, 7!
  obtain ⟨N_p3, hN_p3⟩ := eventually_atTop.mp
    (poly_exp_le_targetScale (K := K) hq
      (C₀ := 43 * 4 * Cdiv ^ 2 * q) (α := κ / 4) (ε := ε_cell / 7)
      (by positivity) (by positivity) hε7)
  obtain ⟨N_p5, hN_p5⟩ := eventually_atTop.mp
    (poly_exp_le_targetScale (K := K) hq
      (C₀ := 164 * Cdiv ^ 2 * q) (α := 1 / 50) (ε := ε_cell / 7)
      (by positivity) (by norm_num) hε7)
  obtain ⟨N_p6, hN_p6⟩ := eventually_atTop.mp
    (poly_exp_le_targetScale (K := K) hq
      (C₀ := (2 : ℝ) ^ 45) (α := η₀ / 5) (ε := ε_cell / 7)
      (by positivity) (by positivity) hε7)
  obtain ⟨N_p7, hN_p7⟩ := eventually_atTop.mp
    (poly_exp_le_targetScale (K := K) hq
      (C₀ := 100 * C_mob) (α := 3 / 10) (ε := ε_cell / 7)
      (by positivity) (by norm_num) hε7)
  -- Threshold `N_geom` ensuring `1000 ≤ η₀ * n`, `10 * D_max ≤ E`, `4 ≤ κ * n`, and `n - D_max ≥ max N_dispA N_dispB`!
  let N_geom : ℕ :=
    ⌈1000 / η₀⌉₊ + ⌈400 * ((Fintype.card K : ℝ) + 1) / η₀⌉₊ +
      ⌈4 / κ⌉₊ + 2 * (N_dispA + N_dispB) + 100
  let N_all : ℕ := max (max N_D N_E) (max (max N_p3 N_p5) (max (max N_p6 N_p7) N_geom))
  refine ⟨N_all, fun n hn => ?_⟩
  have hn_D : N_D ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_E : N_E ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn_p3 : N_p3 ≤ n := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hn
  have hn_p5 : N_p5 ≤ n := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hn
  have hn_p6 : N_p6 ≤ n :=
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hn_p7 : N_p7 ≤ n :=
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hn_geom : N_geom ≤ n :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  clear hn
  clear_value N_all
  have hn1 : 1 ≤ n := by dsimp only [N_geom] at hn_geom; omega
  have hn_ceil1 : ⌈1000 / η₀⌉₊ ≤ n := by dsimp only [N_geom] at hn_geom; omega
  have hn_ceil2 : ⌈400 * ((Fintype.card K : ℝ) + 1) / η₀⌉₊ ≤ n := by
    dsimp only [N_geom] at hn_geom; omega
  have hn_ceil3 : ⌈4 / κ⌉₊ ≤ n := by dsimp only [N_geom] at hn_geom; omega
  have hn_2disp : 2 * (N_dispA + N_dispB) ≤ n := by dsimp only [N_geom] at hn_geom; omega
  clear hn_geom
  clear_value N_geom
  intro y V_sub U_sub hV hU a ha h hh0 hh
  have hy_le_n : y ≤ n := by
    have hκn_le : κ * (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hκ_half.le (Nat.cast_nonneg (α := ℝ) n)
    have hR : (y : ℝ) ≤ (n : ℝ) := (Nat.floor_le (by positivity)).trans
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact_mod_cast hR
  have hn_large : 1000 ≤ η₀ * (n : ℝ) := by
    have h1 : (⌈1000 / η₀⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ceil1
    have h2 : 1000 / η₀ ≤ (n : ℝ) := (Nat.le_ceil _).trans h1
    rwa [div_le_iff₀ hη₀_pos, mul_comm] at h2
  let E := level η₀ n
  let E_disp := 2 * E
  let c_cell := n - 2 * ⌊x_v * (n : ℝ)⌋₊ - 8000 * E
  let b_cell := (3 * n - (5 * ⌈X_u * (n : ℝ)⌉₊ + ⌈X_v * (n : ℝ)⌉₊) - 3 * E) / 3
  let gap := ⌊(1 / 20 : ℝ) * (n : ℝ)⌋₊
  let D_max := Fintype.card K + (4 * K_sieve + 6) * y
  -- Verify `10 * D_max ≤ E`!
  have hD_E : 10 * D_max ≤ E := by
    have hK_ub : (4 * K_sieve + 6 : ℝ) ≤ (62 + 4 * (K₀ : ℝ)) + 16 / Real.sqrt κ := by
      have hK_le : K_sieve ≤ 10 + K₀ + 4 * r := by
        dsimp only [K_sieve]
        clear_value c_cell b_cell E E_disp gap D_max y r K₀
        omega
      have hK_R : (K_sieve : ℝ) ≤ 10 + (K₀ : ℝ) + 4 * (r : ℝ) := by exact_mod_cast hK_le
      have hr_lt : (r : ℝ) < 1 / Real.sqrt κ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      rw [show (16 : ℝ) / Real.sqrt κ = 16 * (1 / Real.sqrt κ) by ring]
      linarith
    have hy_ub : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
    have hs1 : (62 + 4 * (K₀ : ℝ)) * κ ≤ η₀ / 40 := by
      have h1 := hκ_s1.le
      dsimp only [k_sieve1] at h1
      rwa [le_div_iff₀ (by positivity), mul_comm] at h1
    have hs2 : 16 * Real.sqrt κ ≤ η₀ / 40 := by
      have hsq : Real.sqrt κ ≤ η₀ / 640 := by
        rw [Real.sqrt_le_left (by positivity)]
        exact hκ_s2.le
      linarith
    have hsqrt_mul : (16 / Real.sqrt κ) * κ = 16 * Real.sqrt κ := by
      have hne : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ0).ne'
      calc
        (16 / Real.sqrt κ) * κ = (16 / Real.sqrt κ) * (Real.sqrt κ * Real.sqrt κ) := by
          rw [Real.mul_self_sqrt hκ0.le]
        _ = 16 * Real.sqrt κ := by field_simp [hne]
    have hterm_y : ((4 * K_sieve + 6) * y : ℝ) ≤ (η₀ / 20) * (n : ℝ) := by
      calc
        ((4 * K_sieve + 6) * y : ℝ)
          = (4 * (K_sieve : ℝ) + 6) * (y : ℝ) := by ring
        _ ≤ ((62 + 4 * (K₀ : ℝ)) + 16 / Real.sqrt κ) * (κ * (n : ℝ)) :=
            mul_le_mul hK_ub hy_ub (Nat.cast_nonneg y) (by positivity)
        _ = ((62 + 4 * (K₀ : ℝ)) * κ + (16 / Real.sqrt κ) * κ) * (n : ℝ) := by ring
        _ = ((62 + 4 * (K₀ : ℝ)) * κ + 16 * Real.sqrt κ) * (n : ℝ) := by rw [hsqrt_mul]
        _ ≤ (η₀ / 40 + η₀ / 40) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (add_le_add hs1 hs2) (Nat.cast_nonneg n)
        _ = (η₀ / 20) * (n : ℝ) := by ring
    have hq_small : (Fintype.card K : ℝ) ≤ (η₀ / 400) * (n : ℝ) := by
      have h1 : (⌈400 * ((Fintype.card K : ℝ) + 1) / η₀⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hn_ceil2
      have h2 : 400 * ((Fintype.card K : ℝ) + 1) / η₀ ≤ (n : ℝ) := (Nat.le_ceil _).trans h1
      rw [div_le_iff₀ hη₀_pos] at h2
      linarith
    have h10D_R : 10 * (D_max : ℝ) ≤ (E : ℝ) := by
      have hE_ge : η₀ * (n : ℝ) ≤ (E : ℝ) := Nat.le_ceil _
      have hD_R : (D_max : ℝ) = (Fintype.card K : ℝ) + ((4 * K_sieve + 6) * y : ℝ) := by
        dsimp only [D_max]; push_cast; ring
      rw [hD_R]
      linarith
    exact_mod_cast h10D_R
  have hy_D : Fintype.card K + 46 * y ≤ D_max := by
    dsimp only [D_max]
    have h46 : 46 ≤ 4 * K_sieve + 6 :=
      le_trans (by decide : 46 ≤ 4 * 10 + 6) (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hK10) 6)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right y h46) _
  -- Apply `cell_geometry_all`!
  obtain ⟨hyc, hn10, hbc2, hD_Edisp, hD20, hc_le_db, hV_range, hU_range,
    hv_all, hu_all, huv_all, hregA, hregB⟩ :=
    cell_geometry_all (K := K) hm₀ hη₀_def hcell_m hw_u hw_v hxu huX hUv hvX hXv
      hn_large hD_E hy_D hV hU
  have hE_lt_n1 : (E : ℝ) < η₀ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hgap_gt_n : (1 / 20 : ℝ) * (n : ℝ) - 1 < (gap : ℝ) := Nat.sub_one_lt_floor _
  have hy_gt_n : κ * (n : ℝ) - 1 < (y : ℝ) := Nat.sub_one_lt_floor _
  have hκn_y1_n : κ * (n : ℝ) ≤ (y : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hDmax_eq : Fintype.card K + (4 * K_sieve + 6) * y ≤ D_max := le_rfl
  have hu_b_le : ∀ u' ∈ U_sub, u' + b_cell ≤ n := fun u' hu' => by
    have h1 := Nat.le_of_add_right_le (hu_all u' hu').1
    rwa [Nat.add_comm] at h1
  -- 5. Bound Pieces 1 & 2 (`cofactorSliceSum` for `phiD` and `phiE`)!
  have hPieceD :
      ‖cofactorSliceSum K n y V_sub U_sub h (phiD c_cell)‖ ≤ targetScale n y h (ε_cell / 7) :=
    hN_D n hn_D V_sub U_sub hV hU_range a ha h hh0 hh (phiD c_cell)
      (fun s => (phiD_bounds c_cell s).1)
      (fun _ _ s _ hnz => by
        obtain ⟨m, hm, hmlt⟩ := (phiD_bounds c_cell s).2 hnz
        exact ⟨m, hm, lt_of_lt_of_le (by exact_mod_cast hmlt) hc_le_db⟩)
  have hPieceE :
      ‖cofactorSliceSum K n y V_sub U_sub h (phiE n c_cell b_cell)‖ ≤
        targetScale n y h (ε_cell / 7) :=
    hN_E n hn_E V_sub U_sub hV hU_range a ha h hh0 hh (phiE n c_cell b_cell)
      (fun s => (phiE_bounds n c_cell b_cell s).1)
      (fun _ _ s _ hnz => by
        obtain ⟨m, hm, hmlt⟩ := (phiE_bounds n c_cell b_cell s).2 hnz
        exact ⟨m, hm, lt_of_lt_of_le (by exact_mod_cast hmlt) hc_le_db⟩)
  -- 6. Piece 3: `cellRawSum_decomp_approx`!
  have hDecomp := cellRawSum_decomp_approx hyc hn10 hV_range hU_range
    hu_b_le ha hh0 hh hCdiv_ge1 hε₁_pos.le hdiv
  have hPiece3 :
      43 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 4) * Cdiv ^ 2 *
          q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) ≤
        targetScale n y h (ε_cell / 7) := by
    have hκn4 : 4 ≤ κ * (n : ℝ) := by
      have h1 : (⌈4 / κ⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ceil3
      have h2 : 4 / κ ≤ (n : ℝ) := (Nat.le_ceil _).trans h1
      rwa [div_le_iff₀ hκ0, mul_comm] at h2
    have hy_gt : κ * (n : ℝ) - 1 < (y : ℝ) := hy_gt_n
    have h2ε1 : 2 * ε₁ ≤ κ / 4 := by
      have : ε₁ ≤ κ / 8 := min_le_right _ _; linarith
    have hexp_p3 :
        q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) ≤ q * q ^ (-((κ / 4) * (n : ℝ))) * q ^ n := by
      have hq_pos : 0 < q := by linarith
      conv_rhs =>
        rw [show q * q ^ (-((κ / 4) * (n : ℝ))) = q ^ (1 : ℝ) * q ^ (-((κ / 4) * (n : ℝ))) by
          rw [Real.rpow_one]]
      rw [← Real.rpow_natCast q (n - y), ← Real.rpow_natCast q n,
        ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
      rw [Nat.cast_sub hy_le_n]
      have h2ε1_n : (2 * ε₁) * (n : ℝ) ≤ (1 / 4 : ℝ) * (κ * (n : ℝ)) := by
        calc (2 * ε₁) * (n : ℝ) ≤ (κ / 4) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h2ε1 (Nat.cast_nonneg (α := ℝ) n)
          _ = (1 / 4 : ℝ) * (κ * (n : ℝ)) := by ring
      have hrew : -((κ / 4) * (n : ℝ)) = -(1 / 4 : ℝ) * (κ * (n : ℝ)) := by ring
      rw [hrew]
      linarith
    have hpoly_p3 :
        43 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 4) ≤ 43 * 4 * ((n : ℝ) + 1) ^ 14 := by
      have h4 : (n : ℝ) + 4 ≤ 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h3_14 : ((n : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + 1) ^ 14 :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by decide : 3 ≤ 14)
      calc
        43 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 4)
          ≤ 43 * ((n : ℝ) + 1) ^ 2 * (4 * ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 43 * 4 * ((n : ℝ) + 1) ^ 3 := by ring
        _ ≤ 43 * 4 * ((n : ℝ) + 1) ^ 14 := mul_le_mul_of_nonneg_left h3_14 (by norm_num)
    calc
      43 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y)
        = (43 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 4)) * Cdiv ^ 2 *
            (q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y)) := by ring
      _ ≤ (43 * 4 * ((n : ℝ) + 1) ^ 14) * Cdiv ^ 2 *
            (q * q ^ (-((κ / 4) * (n : ℝ))) * q ^ n) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpoly_p3 (by positivity))
            hexp_p3 (by positivity) (by positivity)
      _ = (43 * 4 * Cdiv ^ 2 * q) * ((n : ℝ) + 1) ^ 14 * q ^ (-((κ / 4) * (n : ℝ))) * q ^ n := by
          ring
      _ ≤ targetScale n y h (ε_cell / 7) := hN_p3 n hn_p3 y hy_le_n h
  -- 7. Pieces 4 & 5 & 7: Bonferroni tail + Local Model!
  have hTail := cellRelaxSum_sub_cellUpperSum_le hq hψ hyc hn10 hK10 hDmax_eq
    hV_range hU_range
    hu_b_le
    (fun v' hv' => (hv_all v' hv').2.2.1)
    (fun u' hu' =>
      ⟨le_trans (Nat.le_mul_of_pos_left D_max (by decide : 0 < 2)) (hu_all u' hu').2.1,
       Nat.le_sub_of_add_le (by
         have h1 := (hu_all u' hu').1
         rw [Nat.add_assoc, Nat.add_comm u' D_max] at h1
         exact Nat.le_of_add_left_le h1)⟩)
    (fun v' hv' => (hv_all v' hv').2.1)
    (fun u' hu' => (hu_all u' hu').2.2.2.2)
    (fun v' hv' => (hv_all v' hv').2.2.2.2)
    (h := h) hCdiv_ge1 hε₁_pos.le hdiv
  have hModel := cellModelSum_bound hq hyc hn10 hK10 hDmax_eq hD20
    hV_range hU_range
    (fun v' hv' => (hv_all v' hv').1)
    (fun v' hv' u' hu' => ⟨(huv_all v' hv' u' hu').1,
      Nat.le_of_add_right_le (huv_all v' hv' u' hu').2.1⟩)
    hu_b_le
    (fun v' hv' u' hu' => (huv_all v' hv' u' hu').2.2)
    (fun v' hv' => (hv_all v' hv').2.2.2.1)
    (fun u' hu' => ⟨(hu_all u' hu').2.2.1, (hu_all u' hu').2.2.2.1⟩)
    hh0 (DswBreach.Affine.shift_size hh) hC_mob_pos.le hmob
  -- Piece 4: Combined `4 ^ (-K_sieve)` main sieve terms (`82 + 172 = 254`)!
  have hPiece4 :
      254 * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
          q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 ≤
        targetScale n y h (ε_cell / 7) := by
    obtain ⟨hd_nn, _⟩ := dswDensity_bounds hq y h
    have hn1_R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_sq4 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
      calc ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = 4 * (n : ℝ) ^ 2 := by ring
    have hκn_y1 : κ * (n : ℝ) ≤ (y : ℝ) + 1 := hκn_y1_n
    have hratio :
        ((n : ℝ) + 1) ^ 2 / ((y : ℝ) + 1) ^ 2 ≤
          (4 / κ ^ 4) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) := by
      have hy1_pos : (0 : ℝ) < (y : ℝ) + 1 := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [div_le_iff₀ (by positivity), ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hp4 : (κ * (n : ℝ)) ^ 4 ≤ ((y : ℝ) + 1) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hκn_y1 4
      have hrew : 4 / κ ^ 4 * ((y : ℝ) + 1) ^ 2 * ((y : ℝ) + 1) ^ 2 =
          (4 / κ ^ 4) * ((y : ℝ) + 1) ^ 4 := by ring
      rw [hrew]
      calc
        ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2
          ≤ (4 * (n : ℝ) ^ 2) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hn_sq4 (by positivity)
        _ = (4 / κ ^ 4) * (κ * (n : ℝ)) ^ 4 := by
            have hne : κ ^ 4 ≠ 0 := pow_ne_zero 4 hκ0.ne'
            field_simp [hne]
        _ ≤ (4 / κ ^ 4) * ((y : ℝ) + 1) ^ 4 :=
            mul_le_mul_of_nonneg_left hp4 (by positivity)
    unfold targetScale
    calc
      254 * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
          q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2
        = (254 * Real.exp (4 * q) * (2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
            (((n : ℝ) + 1) ^ 2 / ((y : ℝ) + 1) ^ 2) * (q ^ n * dswDensity K y h) := by ring
      _ ≤ (254 * Real.exp (4 * q) * (2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
            ((4 / κ ^ 4) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2)) * (q ^ n * dswDensity K y h) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio (by positivity)) (by positivity)
      _ = (C_sieve / (κ ^ 4 * (4 : ℝ) ^ K_sieve)) *
            (q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2) := by
          dsimp only [C_sieve]; ring
      _ ≤ (ε_cell / 7) * (q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hKsieve_cancel (by positivity)
      _ = (ε_cell / 7) * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by ring
  -- Piece 5: Second term of `hTail`!
  have hPiece5 :
      41 * ((n : ℝ) + 1) ^ 2 *
          (4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) *
            q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ))) ≤
        targetScale n y h (ε_cell / 7) := by
    have hq_pos : 0 < q := by linarith
    have hy1_le : (y : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hy_le_n 1
    have h3_14 : ((n : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + 1) ^ 14 :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by decide : 3 ≤ 14)
    have hgap_gt : (1 / 20 : ℝ) * (n : ℝ) - 1 < (gap : ℝ) := hgap_gt_n
    have h2ε1_le : 2 * ε₁ ≤ 1 / 100 := by
      have : ε₁ ≤ 1 / 200 := min_le_left _ _; linarith
    have h3D_le : 3 * (D_max : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) := by
      have hE_lt : (E : ℝ) < η₀ * (n : ℝ) + 1 := hE_lt_n1
      have hηn_ub : η₀ * (n : ℝ) ≤ (3 / 1000000000 : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hη₀_ub (Nat.cast_nonneg (α := ℝ) n)
      have hD_R : 10 * (D_max : ℝ) ≤ (E : ℝ) := by exact_mod_cast hD_E
      linarith [hn_large]
    have hexp_p5 :
        q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) ≤
          q * q ^ (-((1 / 50 : ℝ) * (n : ℝ))) * q ^ n := by
      conv_rhs =>
        rw [show q * q ^ (-((1 / 50 : ℝ) * (n : ℝ))) =
          q ^ (1 : ℝ) * q ^ (-((1 / 50 : ℝ) * (n : ℝ))) by rw [Real.rpow_one]]
      rw [← Real.rpow_intCast q, ← Real.rpow_natCast q n,
        ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
      push_cast
      have h2ε1_n : (2 * ε₁) * (n : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h2ε1_le (Nat.cast_nonneg (α := ℝ) n)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      41 * ((n : ℝ) + 1) ^ 2 *
          (4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) *
            q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)))
        = 164 * Cdiv ^ 2 * (((n : ℝ) + 1) ^ 2 * ((y : ℝ) + 1)) *
            (q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ))) := by ring
      _ ≤ 164 * Cdiv ^ 2 * ((n : ℝ) + 1) ^ 14 *
            (q * q ^ (-((1 / 50 : ℝ) * (n : ℝ))) * q ^ n) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left hy1_le (by positivity)).trans
                (by simpa only [show ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ 3 by ring]
                  using h3_14))
              (by positivity))
            hexp_p5 (by positivity) (by positivity)
      _ = (164 * Cdiv ^ 2 * q) * ((n : ℝ) + 1) ^ 14 * q ^ (-((1 / 50 : ℝ) * (n : ℝ))) * q ^ n := by
          ring
      _ ≤ targetScale n y h (ε_cell / 7) := hN_p5 n hn_p5 y hy_le_n h
  -- Piece 7: Second term of `hModel`!
  have hPiece7 :
      100 * C_mob * ((n : ℝ) + 1) ^ 3 * q ^ (-((3 / 10 : ℝ) * (n : ℝ))) * q ^ n ≤
        targetScale n y h (ε_cell / 7) := by
    have h3_14 : ((n : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + 1) ^ 14 :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by decide : 3 ≤ 14)
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h3_14 (by positivity)) (by positivity))
      (by positivity)).trans (hN_p7 n hn_p7 y hy_le_n h)
  -- 8. Piece 6: Dispersion bound (`cellUpperSum_sub_cellModelSum_le`)!
  have hD_le_n_top : D_max ≤ n :=
    le_trans (Nat.le_mul_of_pos_left D_max (by decide : 0 < 20)) hD20
  have hn_sub_D : N_dispA ≤ n - D_max ∧ N_dispB ≤ n - D_max := by
    have h2n : 2 * ((N_dispA : ℝ) + (N_dispB : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hn_2disp
    have h20D : 20 * (D_max : ℝ) ≤ (n : ℝ) := by exact_mod_cast hD20
    exact ⟨Nat.le_sub_of_add_le ((Nat.cast_le (α := ℝ)).mp (by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) N_dispB, Nat.cast_nonneg (α := ℝ) D_max])),
      Nat.le_sub_of_add_le ((Nat.cast_le (α := ℝ)).mp (by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) N_dispA, Nat.cast_nonneg (α := ℝ) D_max]))⟩
  have hDisp := cellUpperSum_sub_cellModelSum_le hq hη_half hyc hbc2 hDmax_eq
    hD_Edisp hD_le_n_top hV_range hU_range
    (fun v' hv' u' hu' => ⟨(huv_all v' hv' u' hu').1, (huv_all v' hv' u' hu').2.1⟩)
    (fun u' hu' => (hu_all u' hu').1)
    (fun u' hu' => (hu_all u' hu').2.1)
    (fun v' hv' u' hu' => (huv_all v' hv' u' hu').2.2)
    hregA hregB
    (fun m hm => hN_dispA m (hn_sub_D.1.trans hm))
    (fun m hm => hN_dispB m (hn_sub_D.2.trans hm))
    ha hh0 hh
  have hPiece6 :
      2 * ((n : ℝ) + 1) ^ 2 * (resCost n + 2 * ((n : ℝ) + 1)) *
          q ^ (2 * D_max) * q ^ (-((η₀ / 2) * ((n - D_max : ℕ) : ℝ))) * q ^ n ≤
        targetScale n y h (ε_cell / 7) := by
    have hq_pos : 0 < q := by linarith
    have hexp_p6 :
        q ^ (2 * D_max) * q ^ (-((η₀ / 2) * ((n - D_max : ℕ) : ℝ))) ≤
          q ^ (-((η₀ / 5) * (n : ℝ))) := by
      rw [← Real.rpow_natCast q (2 * D_max), ← Real.rpow_add hq_pos]
      refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
      have hE_lt : (E : ℝ) < η₀ * (n : ℝ) + 1 := hE_lt_n1
      have hD_R : 10 * (D_max : ℝ) ≤ (E : ℝ) := by exact_mod_cast hD_E
      have hD_le_n : D_max ≤ n := hD_le_n_top
      have hηD_le : (η₀ / 2) * (D_max : ℝ) ≤ (3 / 2000000000 : ℝ) * (D_max : ℝ) := by
        have h1 : η₀ / 2 ≤ 3 / 2000000000 := by linarith
        exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) D_max)
      rw [Nat.cast_sub hD_le_n]
      push_cast
      have hrew : -((η₀ / 2) * ((n : ℝ) - (D_max : ℝ))) =
          -(1 / 2 : ℝ) * (η₀ * (n : ℝ)) + (η₀ / 2) * (D_max : ℝ) := by ring
      have hrew2 : -((η₀ / 5) * (n : ℝ)) = -(1 / 5 : ℝ) * (η₀ * (n : ℝ)) := by ring
      rw [hrew, hrew2]
      linarith [hn_large]
    calc
      2 * ((n : ℝ) + 1) ^ 2 * (resCost n + 2 * ((n : ℝ) + 1)) *
          q ^ (2 * D_max) * q ^ (-((η₀ / 2) * ((n - D_max : ℕ) : ℝ))) * q ^ n
        = (2 * ((n : ℝ) + 1) ^ 2 * (resCost n + 2 * ((n : ℝ) + 1))) *
            (q ^ (2 * D_max) * q ^ (-((η₀ / 2) * ((n - D_max : ℕ) : ℝ)))) * q ^ n := by ring
      _ ≤ ((2 : ℝ) ^ 45 * ((n : ℝ) + 1) ^ 14) * q ^ (-((η₀ / 5) * (n : ℝ))) * q ^ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (resCost_factor_le hn1) hexp_p6 (by positivity) (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ 45 * ((n : ℝ) + 1) ^ 14 * q ^ (-((η₀ / 5) * (n : ℝ))) * q ^ n := by ring
      _ ≤ targetScale n y h (ε_cell / 7) := hN_p6 n hn_p6 y hy_le_n h
  -- 9. Final Triangle Inequality Assembly (`7 * (ε_cell / 7) = ε_cell`)!
  have hsplit_raw :
      cellRawSum K n y V_sub U_sub h =
        (cellRawSum K n y V_sub U_sub h -
          (cellRelaxSum n y c_cell b_cell V_sub U_sub h +
            cofactorSliceSum K n y V_sub U_sub h (phiD c_cell) -
            cofactorSliceSum K n y V_sub U_sub h (phiE n c_cell b_cell))) +
        (cellRelaxSum n y c_cell b_cell V_sub U_sub h -
          cellUpperSum n y K_sieve c_cell b_cell V_sub U_sub h) +
        (cellUpperSum n y K_sieve c_cell b_cell V_sub U_sub h -
          cellModelSum n y K_sieve c_cell b_cell V_sub U_sub h) +
        cellModelSum n y K_sieve c_cell b_cell V_sub U_sub h +
        cofactorSliceSum K n y V_sub U_sub h (phiD c_cell) -
        cofactorSliceSum K n y V_sub U_sub h (phiE n c_cell b_cell) := by ring
  have htri :
      ‖cellRawSum K n y V_sub U_sub h‖ ≤
        ‖cellRawSum K n y V_sub U_sub h -
          (cellRelaxSum n y c_cell b_cell V_sub U_sub h +
            cofactorSliceSum K n y V_sub U_sub h (phiD c_cell) -
            cofactorSliceSum K n y V_sub U_sub h (phiE n c_cell b_cell))‖ +
        ‖cellRelaxSum n y c_cell b_cell V_sub U_sub h -
          cellUpperSum n y K_sieve c_cell b_cell V_sub U_sub h‖ +
        ‖cellUpperSum n y K_sieve c_cell b_cell V_sub U_sub h -
          cellModelSum n y K_sieve c_cell b_cell V_sub U_sub h‖ +
        ‖cellModelSum n y K_sieve c_cell b_cell V_sub U_sub h‖ +
        ‖cofactorSliceSum K n y V_sub U_sub h (phiD c_cell)‖ +
        ‖cofactorSliceSum K n y V_sub U_sub h (phiE n c_cell b_cell)‖ := by
    conv_lhs => rw [hsplit_raw]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_add_le _ _
  have h7 : 7 * targetScale n y h (ε_cell / 7) = targetScale n y h ε_cell := by
    unfold targetScale; ring
  dsimp only [q] at hPiece3 hPiece4 hPiece5 hPiece6 hPiece7
  have hcomb45 :
      41 * ((n : ℝ) + 1) ^ 2 *
          (2 * Real.exp (4 * (Fintype.card K : ℝ)) *
              ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
              (Fintype.card K : ℝ) ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
            4 * ((y : ℝ) + 1) * Cdiv ^ 2 *
              (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) *
              (Fintype.card K : ℝ) ^ ((n + 3 * D_max : ℤ) - (gap : ℤ))) +
        (172 * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * (Fintype.card K : ℝ)) *
              ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
              (Fintype.card K : ℝ) ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
          100 * C_mob * ((n : ℝ) + 1) ^ 3 *
            (Fintype.card K : ℝ) ^ (-((3 / 10 : ℝ) * (n : ℝ))) *
            (Fintype.card K : ℝ) ^ n) =
      254 * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * (Fintype.card K : ℝ)) *
          ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
          (Fintype.card K : ℝ) ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
        41 * ((n : ℝ) + 1) ^ 2 *
          (4 * ((y : ℝ) + 1) * Cdiv ^ 2 *
            (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) *
            (Fintype.card K : ℝ) ^ ((n + 3 * D_max : ℤ) - (gap : ℤ))) +
        100 * C_mob * ((n : ℝ) + 1) ^ 3 *
          (Fintype.card K : ℝ) ^ (-((3 / 10 : ℝ) * (n : ℝ))) *
          (Fintype.card K : ℝ) ^ n := by ring
  linarith

end DswBreach.CellClosure

end
