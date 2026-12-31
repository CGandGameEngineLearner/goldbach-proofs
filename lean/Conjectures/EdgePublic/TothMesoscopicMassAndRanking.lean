import Mathlib
import Conjectures.EdgePublic.TothTorusCutoffError
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingPrep
import Conjectures.EdgePublic.TothStationaryMixingOrder.StickCoupling

noncomputable section

namespace TothMeso

open Filter Topology MeasureTheory Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

/-! ### 1. Asymptotics of `Z_fn` and `Φ_fn` -/

lemma Z_fn_tendsto_atTop : Tendsto Z_fn atTop atTop := by
  have hlog_inf : Tendsto (fun t : ℝ => Real.log (Real.exp 1 + t)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop (Real.exp 1) tendsto_id)
  have hsqrt_inf : Tendsto (fun t : ℝ => Real.sqrt (Real.log (Real.exp 1 + t)) / (2 * Real.sqrt 3))
      atTop atTop := by
    have h1 : Tendsto (fun u : ℝ => Real.sqrt u) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max 0 b ^ 2, fun u hu => ?_⟩
      calc
        b ≤ max 0 b := le_max_right 0 b
        _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
        _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hu
    exact (h1.comp hlog_inf).atTop_div_const (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hsqrt_inf
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  set u : ℝ := Real.log (Real.exp 1 + t)
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hu1 : 1 ≤ u := by
    have hge : Real.exp 1 ≤ Real.exp 1 + t := by linarith
    have hlog := Real.log_le_log (Real.exp_pos 1) hge
    rwa [Real.log_exp] at hlog
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hinner_pos : 0 < Real.log (Real.exp (Real.exp 1) + t) := by
    have hgt : 1 < Real.exp (Real.exp 1) + t := by
      have : (1 : ℝ) < Real.exp (Real.exp 1) := Real.one_lt_exp_iff.mpr (by linarith)
      linarith
    exact Real.log_pos hgt
  have hpow3 : Real.exp (Real.exp 1) + t ≤ (Real.exp 1 + t) ^ 3 := by
    have hee : Real.exp (Real.exp 1) ≤ (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    have hexp : (Real.exp 1 + t) ^ 3 =
        (Real.exp 1) ^ 3 + 3 * (Real.exp 1) ^ 2 * t + 3 * Real.exp 1 * t ^ 2 + t ^ 3 := by ring
    have hterm : t ≤ 3 * (Real.exp 1) ^ 2 * t := by
      have he2 : (1 : ℝ) ≤ 3 * (Real.exp 1) ^ 2 := by nlinarith
      exact le_mul_of_one_le_left ht he2
    have hnn1 : 0 ≤ 3 * Real.exp 1 * t ^ 2 := by positivity
    have hnn2 : 0 ≤ t ^ 3 := by positivity
    linarith
  have hlog_le : Real.log (Real.exp (Real.exp 1) + t) ≤ 3 * u := by
    have h1 := Real.log_le_log (by positivity) hpow3
    rw [Real.log_pow] at h1
    simpa [u] using h1
  have hdenom_pos : 0 < Real.log (Real.log (Real.exp (Real.exp 1) + t)) := by
    have hge : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + t) := by
      have h1 : Real.exp (Real.exp 1) ≤ Real.exp (Real.exp 1) + t := by linarith
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hgt1 : 1 < Real.log (Real.exp (Real.exp 1) + t) := by linarith
    exact Real.log_pos hgt1
  have hdenom_le : Real.log (Real.log (Real.exp (Real.exp 1) + t)) ≤ 2 * Real.sqrt (3 * u) := by
    have h1 := Real.log_le_log hinner_pos hlog_le
    have h2 : Real.log (3 * u) = 2 * Real.log (Real.sqrt (3 * u)) := by
      have hsq : (Real.sqrt (3 * u)) ^ 2 = 3 * u := Real.sq_sqrt (by positivity)
      conv_lhs => rw [← hsq]
      rw [Real.log_pow]
      ring
    have h3 : Real.log (Real.sqrt (3 * u)) ≤ Real.sqrt (3 * u) := by
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 3 * u))]
    linarith
  have hdiv : u / (2 * Real.sqrt (3 * u)) ≤ Z_fn t := by
    unfold Z_fn
    exact div_le_div_of_nonneg_left hu_pos.le hdenom_pos hdenom_le
  refine le_trans (le_of_eq ?_) hdiv
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
  field_simp [hsu, hs3]
  linarith

lemma Φ_fn_tendsto_zero {d : ℕ} (hd : 3 ≤ d) : Tendsto (Φ_fn d) atTop (𝓝 0) := by
  have hexp : (2 - (d : ℝ)) < 0 := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  exact ((tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp Z_fn_tendsto_atTop).congr fun t => by
    simp [Φ_fn]

/-! ### 2. Identification `ranksK k π = TothMixing.PN k π` -/

lemma lenK_eq_cycLen {k : ℕ} (π : Equiv.Perm (Fin k)) (x : Fin k) :
    lenK k π x = TothMixing.cycLen π x := by
  set L := lenK k π x
  have hLpos : 0 < L := lenK_pos k π x
  have hLper : (π : Fin k → Fin k)^[L] x = x := iterate_lenK k π x
  let φ : Fin L → Fin k := fun r => (π : Fin k → Fin k)^[r.val] x
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ h
    by_contra hne
    have hlt : r₁.val < r₂.val ∨ r₂.val < r₁.val :=
      lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    have aux : ∀ a b : Fin L, a.val < b.val → φ a = φ b → False := by
      intro a b hab heq
      have hsub : (π : Fin k → Fin k)^[b.val - a.val] x = x := by
        apply π.injective.iterate a.val
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hab)]
        exact heq.symm
      have hmin := lenK_minimal k π x (Nat.sub_pos_of_lt hab) hsub
      omega
    rcases hlt with h1 | h2
    · exact aux r₁ r₂ h1 h
    · exact aux r₂ r₁ h2 h.symm
  have hpow_iter : ∀ (n : ℕ) (a : Fin k), (π ^ n) a = (π : Fin k → Fin k)^[n] a := by
    intro n a
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
  have himg : Finset.univ.image φ = TothMixing.cyc π x := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, TothMixing.mem_cyc_iff]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨(r.val : ℤ), ?_⟩
      rw [zpow_natCast, hpow_iter]
    · rintro ⟨m, rfl⟩
      have hL_int : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hLpos
      set r_int : ℤ := m % (L : ℤ)
      have hr0 : 0 ≤ r_int := Int.emod_nonneg m hL_int.ne'
      have hrlt : r_int < (L : ℤ) := Int.emod_lt_of_pos m hL_int
      let r : Fin L := ⟨r_int.toNat, by omega⟩
      refine ⟨r, ?_⟩
      have hper_z : ∀ q : ℤ, (π ^ (q * (L : ℤ))) x = x := by
        have hstep : (π ^ (L : ℤ)) x = x := by
          rw [zpow_natCast, hpow_iter, hLper]
        have hstep_neg : (π ^ (-(L : ℤ))) x = x := by
          have h1 := congrArg (π ^ (-(L : ℤ))) hstep
          simpa [← Equiv.Perm.mul_apply, ← zpow_add] using h1.symm
        intro q
        induction q using Int.induction_on with
        | zero => simp
        | succ n ih =>
          have heq : ((n : ℤ) + 1) * (L : ℤ) = (n : ℤ) * (L : ℤ) + (L : ℤ) := by ring
          rw [heq, zpow_add, Equiv.Perm.mul_apply, hstep, ih]
        | pred n ih =>
          have heq : (-(n : ℤ) - 1) * (L : ℤ) = (-(n : ℤ)) * (L : ℤ) + (-(L : ℤ)) := by ring
          rw [heq, zpow_add, Equiv.Perm.mul_apply, hstep_neg, ih]
      have hdiv : (m / (L : ℤ)) * (L : ℤ) + r_int = m := by
        have h := Int.mul_ediv_add_emod m (L : ℤ)
        linarith [mul_comm (L : ℤ) (m / (L : ℤ))]
      calc
        φ r = (π ^ (r.val : ℤ)) x := by rw [zpow_natCast, hpow_iter]
        _ = (π ^ r_int) x := by
            have hr_eq : (r.val : ℤ) = r_int := Int.toNat_of_nonneg hr0
            rw [hr_eq]
        _ = (π ^ r_int) ((π ^ ((m / (L : ℤ)) * (L : ℤ))) x) := by rw [hper_z]
        _ = (π ^ (r_int + (m / (L : ℤ)) * (L : ℤ))) x := by
            rw [zpow_add, Equiv.Perm.mul_apply]
        _ = (π ^ m) x := by rw [add_comm, hdiv]
  unfold TothMixing.cycLen
  rw [← himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]

lemma aboveK_eq_countP {k : ℕ} (π : Equiv.Perm (Fin k)) (j : ℕ) :
    aboveK k π j =
      ((((TothMixing.cycMultiset π).sort (· ≥ ·)).countP (fun c => decide (j ≤ c)) : ℕ) : ℝ) := by
  unfold aboveK
  have hpart :
      (∑ x : Fin k, if j ≤ lenK k π x then (1 : ℝ) / (lenK k π x : ℝ) else 0) =
        ∑ C ∈ TothMixing.cycles π,
          ∑ x ∈ C, if j ≤ lenK k π x then (1 : ℝ) / (lenK k π x : ℝ) else 0 := by
    have hbi : (TothMixing.cycles π).biUnion (fun C => C) = Finset.univ := TothMixing.biUnion_cycles π
    conv_lhs => rw [← hbi]
    exact Finset.sum_biUnion fun C₁ hC₁ C₂ hC₂ hne => TothMixing.cyc_disjoint_of_ne π hC₁ hC₂ hne
  rw [hpart]
  have hcycle_sum :
      (∑ C ∈ TothMixing.cycles π,
          ∑ x ∈ C, if j ≤ lenK k π x then (1 : ℝ) / (lenK k π x : ℝ) else 0) =
        ∑ C ∈ TothMixing.cycles π, if j ≤ C.card then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun C hC => ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC
    have hlen_C : ∀ x ∈ TothMixing.cyc π a, lenK k π x = (TothMixing.cyc π a).card := by
      intro x hx
      rw [lenK_eq_cycLen]
      unfold TothMixing.cycLen
      rw [TothMixing.cyc_eq_iff π x a |>.mpr ((TothMixing.mem_cyc_iff π a x).mp hx).symm]
    have hcongr :
        (∑ x ∈ TothMixing.cyc π a, if j ≤ lenK k π x then (1 : ℝ) / (lenK k π x : ℝ) else 0) =
          ∑ _x ∈ TothMixing.cyc π a,
            if j ≤ (TothMixing.cyc π a).card then (1 : ℝ) / ((TothMixing.cyc π a).card : ℝ) else 0 :=
      Finset.sum_congr rfl fun x hx => by rw [hlen_C x hx]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < ((TothMixing.cyc π a).card : ℝ) :=
      Nat.cast_pos.mpr (TothMixing.cycLen_pos π a)
    split_ifs
    · field_simp [hpos.ne']
    · ring
  rw [hcycle_sum, Finset.sum_boole]
  norm_cast
  set L := (TothMixing.cycMultiset π).sort (· ≥ ·)
  have hL : (L : Multiset ℕ) = (TothMixing.cycles π).val.map Finset.card := by
    rw [Multiset.sort_eq, TothMixing.cycMultiset_eq_cycles_map]
  have hfilt : (Multiset.filter (fun c => j ≤ c) (L : Multiset ℕ)).card =
      (Multiset.filter (fun c => j ≤ c) ((TothMixing.cycles π).val.map Finset.card)).card :=
    congrArg Multiset.card (congrArg (Multiset.filter (fun c => j ≤ c)) hL)
  rw [Multiset.filter_coe, Multiset.coe_card, ← List.countP_eq_length_filter] at hfilt
  rw [Multiset.filter_map, Multiset.card_map] at hfilt
  exact hfilt.symm

lemma list_countP_eq_card_filter (L : List ℕ) (p : ℕ → Bool) :
    L.countP p = ((Finset.range L.length).filter (fun r => p (L.getD r 0))).card := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.countP_cons, ih, List.length_cons]
    have hrange : Finset.range (tl.length + 1) =
        insert 0 ((Finset.range tl.length).image Nat.succ) := by
      ext r
      cases r with
      | zero => simp
      | succ s => simp
    rw [hrange, Finset.filter_insert]
    have himg : ((Finset.range tl.length).image Nat.succ).filter (fun r => p ((a :: tl).getD r 0)) =
        ((Finset.range tl.length).filter (fun r => p (tl.getD r 0))).image Nat.succ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hp⟩
        exact ⟨s, ⟨hs, by simpa using hp⟩, rfl⟩
      · rintro ⟨s, ⟨hs, hp⟩, rfl⟩
        exact ⟨⟨s, hs, rfl⟩, by simpa using hp⟩
    have hnotmem : (0 : ℕ) ∉ ((Finset.range tl.length).filter (fun r => p (tl.getD r 0))).image Nat.succ := by
      simp
    rw [himg]
    have hcard_img :
        (((Finset.range tl.length).filter (fun r => p (tl.getD r 0))).image Nat.succ).card =
          ((Finset.range tl.length).filter (fun r => p (tl.getD r 0))).card :=
      Finset.card_image_of_injective _ Nat.succ_injective
    by_cases hp : p a = true
    · simp only [List.getD_cons_zero, hp, ↓reduceIte, Finset.card_insert_of_notMem hnotmem, hcard_img]
    · have hpf : p a = false := Bool.eq_false_iff.mpr hp
      simp only [List.getD_cons_zero, hpf, Bool.false_eq_true, ↓reduceIte, add_zero, hcard_img]

lemma sup_countP_eq_getD (k : ℕ) (L : List ℕ) (hsort : L.Pairwise (· ≥ ·))
    (hbound : ∀ c ∈ L, c ≤ k) (i : ℕ) :
    ((Finset.range (k + 1)).filter (fun j => (i : ℝ) < ((L.countP (fun c => decide (j ≤ c)) : ℕ) : ℝ))).sup id =
      L.getD i 0 := by
  have hcount_iff : ∀ j : ℕ,
      ((i : ℝ) < ((L.countP (fun c => decide (j ≤ c)) : ℕ) : ℝ)) ↔
        i < L.countP (fun c => decide (j ≤ c)) := fun j => Nat.cast_lt
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ hi]
    set m : ℕ := L[i]
    have hm_le_k : m ≤ k := hbound m (List.getElem_mem hi)
    have hcount_m : i < L.countP (fun c => decide (m ≤ c)) := by
      have hsub : Finset.range (i + 1) ⊆
          (Finset.range L.length).filter (fun r => decide (m ≤ L.getD r 0)) := by
        intro r hr
        rw [Finset.mem_range] at hr
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, decide_eq_true ?_⟩
        rw [List.getD_eq_getElem _ _ (by omega)]
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl | hlt
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hsort) r i (by omega) hi hlt
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range, ← list_countP_eq_card_filter L (fun c => decide (m ≤ c))] at hle
      omega
    apply le_antisymm
    · refine Finset.sup_le fun j hj => ?_
      dsimp only [id_eq]
      rw [Finset.mem_filter] at hj
      have hj_lt : i < L.countP (fun c => decide (j ≤ c)) := (hcount_iff j).mp hj.2
      by_contra hgt
      push Not at hgt
      have hsub : (Finset.range L.length).filter (fun r => decide (j ≤ L.getD r 0)) ⊆
          Finset.range i := by
        intro r hr
        rw [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hr
        rw [Finset.mem_range]
        by_contra hge
        push Not at hge
        have hget : L.getD r 0 = L[r] := List.getD_eq_getElem _ _ hr.1
        have hle_m : L[r] ≤ m := by
          rcases eq_or_lt_of_le hge with rfl | hlt
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hsort) i r hi hr.1 hlt
        omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range, ← list_countP_eq_card_filter L (fun c => decide (j ≤ c))] at hle
      omega
    · refine Finset.le_sup (f := id) ?_
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (hcount_iff m).mpr hcount_m⟩
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun j hj => ?_
    rw [Finset.mem_filter] at hj
    have hj_lt : i < L.countP (fun c => decide (j ≤ c)) := (hcount_iff j).mp hj.2
    have hle := List.countP_le_length (l := L) (p := fun c => decide (j ≤ c))
    omega

lemma ranksK_eq_PN {k : ℕ} (π : Equiv.Perm (Fin k)) (i : ℕ) :
    ranksK k π i = TothMixing.PN k π i := by
  unfold ranksK TothMixing.PN TothMixing.multisetToY
  simp_rw [aboveK_eq_countP]
  have hsort : ((TothMixing.cycMultiset π).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort _ _
  have hbound : ∀ c ∈ (TothMixing.cycMultiset π).sort (· ≥ ·), c ≤ k := by
    intro c hc
    rw [Multiset.mem_sort, TothMixing.cycMultiset_eq_cycles_map, Multiset.mem_map] at hc
    rcases hc with ⟨C, _, rfl⟩
    simpa [Fintype.card_fin] using Finset.card_le_univ C
  rw [sup_countP_eq_getD k _ hsort hbound i]

/-! ### 3. Torus ranks lie in `[0, 1]^ℕ` -/

lemma torus_ranks_mem_Icc (d l : ℕ) (σ : Equiv.Perm (X d l)) (i : ℕ) :
    ranks d l σ i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ranks
  constructor
  · positivity
  · rw [div_le_one (Nat.cast_pos.mpr (V_pos d l))]
    have hsup : ((Finset.range (V d l + 1)).filter (fun j => (i : ℝ) < above d l σ j)).sup id ≤
        V d l := by
      refine Finset.sup_le fun j hj => ?_
      dsimp only [id_eq]
      rw [Finset.mem_filter, Finset.mem_range] at hj
      omega
    exact_mod_cast hsup

/-! ### 4. Compact `[0, 1]^ℕ` uniform Lipschitz approximation -/

def Kbox : Set (ℕ → ℝ) := Set.univ.pi fun _ : ℕ => Set.Icc (0 : ℝ) 1

lemma Kbox_compact : IsCompact Kbox :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma compact_unif_fin {f : (ℕ → ℝ) → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ x ∈ Kbox, ∀ y ∈ Kbox, (∀ i < M, |x i - y i| < δ) → |f x - f y| < ε := by
  by_contra h
  push Not at h
  have hex : ∀ n : ℕ, ∃ p : (ℕ → ℝ) × (ℕ → ℝ),
      p ∈ Kbox ×ˢ Kbox ∧ (∀ i < n, |p.1 i - p.2 i| < 1 / ((n : ℝ) + 1)) ∧
        ε ≤ |f p.1 - f p.2| := by
    intro n
    obtain ⟨x, hx, y, hy, hxy, hfe⟩ := h n (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨(x, y), ⟨hx, hy⟩, hxy, hfe⟩
  let p : ℕ → (ℕ → ℝ) × (ℕ → ℝ) := fun n => Classical.choose (hex n)
  have hp_mem : ∀ n, p n ∈ Kbox ×ˢ Kbox := fun n => (Classical.choose_spec (hex n)).1
  have hp_close : ∀ n, ∀ i < n, |(p n).1 i - (p n).2 i| < 1 / ((n : ℝ) + 1) :=
    fun n => (Classical.choose_spec (hex n)).2.1
  have hp_far : ∀ n, ε ≤ |f (p n).1 - f (p n).2| := fun n => (Classical.choose_spec (hex n)).2.2
  obtain ⟨⟨x, y⟩, _, φ, hφ_mono, hφ_lim⟩ := (Kbox_compact.prod Kbox_compact).tendsto_subseq hp_mem
  have hx_lim : Tendsto (fun k => (p (φ k)).1) atTop (𝓝 x) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hy_lim : Tendsto (fun k => (p (φ k)).2) atTop (𝓝 y) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hxy : x = y := by
    funext i
    have hxi : Tendsto (fun k => (p (φ k)).1 i) atTop (𝓝 (x i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hx_lim
    have hyi : Tendsto (fun k => (p (φ k)).2 i) atTop (𝓝 (y i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hy_lim
    have hdiff_lim : Tendsto (fun k => |(p (φ k)).1 i - (p (φ k)).2 i|) atTop (𝓝 |x i - y i|) :=
      (hxi.sub hyi).abs
    have hdiff_zero : Tendsto (fun k => |(p (φ k)).1 i - (p (φ k)).2 i|) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hinv
      filter_upwards [eventually_ge_atTop (i + 1)] with k hk
      have hle : k ≤ φ k := hφ_mono.id_le k
      have hilt : i < φ k := by omega
      exact (hp_close (φ k) i hilt).le
    have habs0 : |x i - y i| = 0 := tendsto_nhds_unique hdiff_lim hdiff_zero
    exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  have hf_lim : Tendsto (fun k => |f (p (φ k)).1 - f (p (φ k)).2|) atTop (𝓝 |f x - f y|) :=
    ((hf.continuousAt.tendsto.comp hx_lim).sub (hf.continuousAt.tendsto.comp hy_lim)).abs
  rw [hxy, sub_self, abs_zero] at hf_lim
  have hge : ε ≤ 0 := ge_of_tendsto' hf_lim fun k => hp_far (φ k)
  linarith

lemma compact_lipschitz_approx {f : (ℕ → ℝ) → ℝ} (hf : Continuous f) {B : ℝ}
    (hB1 : 1 ≤ B) (hB : ∀ x, |f x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : (ℕ → ℝ) → ℝ) (K : ℝ), 1 ≤ K ∧
      bl (fun x => g x / K) ∧ Continuous g ∧ (∀ x, |g x| ≤ B) ∧
      (∀ x ∈ Kbox, |f x - g x| ≤ ε) := by
  obtain ⟨M, δ, hδ, huc⟩ := compact_unif_fin hf hε
  let L : ℝ := 2 * B / δ
  have hL_pos : 0 < L := by positivity
  let extY : (Fin M → Set.Icc (0 : ℝ) 1) → (ℕ → ℝ) :=
    fun y i => if hi : i < M then (y ⟨i, hi⟩ : ℝ) else 0
  have hext_mem : ∀ y, extY y ∈ Kbox := by
    intro y i _
    dsimp only [extY]
    split_ifs with hi
    · exact (y ⟨i, hi⟩).2
    · exact ⟨le_rfl, zero_le_one⟩
  let g₀ : (Fin M → ℝ) → ℝ := fun v =>
    ⨅ y : Fin M → Set.Icc (0 : ℝ) 1, (f (extY y) + L * ∑ i : Fin M, |v i - (y i : ℝ)|)
  have hne : Nonempty (Fin M → Set.Icc (0 : ℝ) 1) := ⟨fun _ => ⟨0, le_rfl, zero_le_one⟩⟩
  have hbdd : ∀ v : Fin M → ℝ,
      BddBelow (Set.range fun y : Fin M → Set.Icc (0 : ℝ) 1 =>
        f (extY y) + L * ∑ i : Fin M, |v i - (y i : ℝ)|) := by
    intro v
    refine ⟨-B, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hf_lo : -B ≤ f (extY y) := (abs_le.mp (hB (extY y))).1
    have hnn : 0 ≤ L * ∑ i : Fin M, |v i - (y i : ℝ)| :=
      mul_nonneg hL_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    linarith
  have hg₀_lip : ∀ v w : Fin M → ℝ, ∀ r : ℝ, 0 ≤ r → (∀ i : Fin M, |v i - w i| ≤ r) →
      |g₀ v - g₀ w| ≤ (L * (M : ℝ)) * r := by
    have hhalf : ∀ v w : Fin M → ℝ, ∀ r : ℝ, 0 ≤ r → (∀ i : Fin M, |v i - w i| ≤ r) →
        g₀ v ≤ g₀ w + (L * (M : ℝ)) * r := by
      intro v w r hr hvw
      have hle : g₀ v - (L * (M : ℝ)) * r ≤ g₀ w := by
        refine le_ciInf fun y => ?_
        have h1 : g₀ v ≤ f (extY y) + L * ∑ i : Fin M, |v i - (y i : ℝ)| :=
          ciInf_le (hbdd v) y
        have hsum : ∑ i : Fin M, |v i - (y i : ℝ)| ≤
            (∑ i : Fin M, |w i - (y i : ℝ)|) + (M : ℝ) * r := by
          have hterm : ∀ i : Fin M, |v i - (y i : ℝ)| ≤ |w i - (y i : ℝ)| + r := fun i => by
            have htri := abs_sub_le (v i) (w i) (y i : ℝ)
            linarith [hvw i]
          calc
            ∑ i : Fin M, |v i - (y i : ℝ)|
                ≤ ∑ i : Fin M, (|w i - (y i : ℝ)| + r) := Finset.sum_le_sum fun i _ => hterm i
            _ = (∑ i : Fin M, |w i - (y i : ℝ)|) + ∑ _i : Fin M, r := Finset.sum_add_distrib
            _ = (∑ i : Fin M, |w i - (y i : ℝ)|) + (M : ℝ) * r := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hmul := mul_le_mul_of_nonneg_left hsum hL_pos.le
        linarith
      linarith
    intro v w r hr hvw
    rw [abs_le]
    constructor
    · have h2 := hhalf w v r hr fun i => by rw [abs_sub_comm]; exact hvw i
      linarith
    · have h1 := hhalf v w r hr hvw
      linarith
  let g : (ℕ → ℝ) → ℝ := fun x => max (-B) (min B (g₀ fun i : Fin M => x i.val))
  let K : ℝ := max 1 (max B (L * (M : ℝ)))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKB : B ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKLM : L * (M : ℝ) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hg_bd : ∀ x, |g x| ≤ B := by
    intro x
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_lip : ∀ a b : ℝ, |max (-B) (min B a) - max (-B) (min B b)| ≤ |a - b| := by
    intro a b
    have h1 : |min B a - min B b| ≤ |a - b| := by
      rcases le_total B a with hBa | haB <;> rcases le_total B b with hBb | hbB
      · simp [min_eq_left hBa, min_eq_left hBb]
      · rw [min_eq_left hBa, min_eq_right hbB, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right haB, min_eq_left hBb, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · simp [min_eq_right haB, min_eq_right hbB]
    have h2 : |max (-B) (min B a) - max (-B) (min B b)| ≤ |min B a - min B b| := by
      set u := min B a; set v := min B b
      rcases le_total (-B) u with hu | hu <;> rcases le_total (-B) v with hv | hv
      · simp [max_eq_right hu, max_eq_right hv]
      · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · simp [max_eq_left hu, max_eq_left hv]
    exact h2.trans h1
  have hg_bl : bl (fun x => g x / K) := by
    constructor
    · intro x
      rw [abs_div, abs_of_pos hKpos, div_le_one hKpos]
      exact (hg_bd x).trans hKB
    · intro x y r hxy
      have hr0 : 0 ≤ r := (abs_nonneg (x 0 - y 0)).trans (hxy 0)
      rw [← sub_div, abs_div, abs_of_pos hKpos, div_le_iff₀ hKpos]
      calc
        |g x - g y| ≤ |g₀ (fun i : Fin M => x i.val) - g₀ (fun i : Fin M => y i.val)| :=
            hclamp_lip _ _
        _ ≤ (L * (M : ℝ)) * r := hg₀_lip _ _ r hr0 fun i => hxy i.val
        _ ≤ K * r := mul_le_mul_of_nonneg_right hKLM hr0
        _ = r * K := mul_comm K r
  have hg_cont : Continuous g := by
    have hg₀_cont : Continuous g₀ := by
      rw [Metric.continuous_iff]
      intro v η hη
      refine ⟨η / (L * (M : ℝ) + 1), by positivity, fun w hw => ?_⟩
      rw [Real.dist_eq]
      have hcoord : ∀ i : Fin M, |w i - v i| ≤ dist w v := fun i => by
        simpa [Real.dist_eq] using dist_le_pi_dist w v i
      have h1 := hg₀_lip w v (dist w v) dist_nonneg hcoord
      have h2 : (L * (M : ℝ)) * dist w v < η := by
        have hpos : 0 < L * (M : ℝ) + 1 := by positivity
        have hmul : (L * (M : ℝ)) * dist w v ≤ (L * (M : ℝ) + 1) * dist w v :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        have hlt : (L * (M : ℝ) + 1) * dist w v < η := by
          rwa [lt_div_iff₀' hpos] at hw
        linarith
      exact lt_of_le_of_lt h1 h2
    have hproj : Continuous (fun x : ℕ → ℝ => (fun i : Fin M => x i.val)) :=
      continuous_pi fun i => continuous_apply i.val
    exact continuous_const.max (continuous_const.min (hg₀_cont.comp hproj))
  have hg_approx : ∀ x ∈ Kbox, |f x - g x| ≤ ε := by
    intro x hx
    let y₀ : Fin M → Set.Icc (0 : ℝ) 1 := fun i => ⟨x i.val, hx i.val (Set.mem_univ _)⟩
    have hupper : g₀ (fun i : Fin M => x i.val) ≤ f x + ε := by
      have h1 : g₀ (fun i : Fin M => x i.val) ≤
          f (extY y₀) + L * ∑ i : Fin M, |x i.val - (y₀ i : ℝ)| := ciInf_le (hbdd _) y₀
      have hsum0 : ∑ i : Fin M, |x i.val - (y₀ i : ℝ)| = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [y₀]
      have hclose : |f (extY y₀) - f x| < ε := by
        apply huc (extY y₀) (hext_mem y₀) x hx
        intro i hi
        simp [extY, hi, y₀, hδ]
      rw [hsum0, mul_zero, add_zero] at h1
      linarith [(abs_le.mp hclose.le).2]
    have hlower : f x - ε ≤ g₀ (fun i : Fin M => x i.val) := by
      refine le_ciInf fun y => ?_
      by_cases hall : ∀ i : Fin M, |x i.val - (y i : ℝ)| < δ
      · have hclose : |f x - f (extY y)| < ε := by
          apply huc x hx (extY y) (hext_mem y)
          intro i hi
          simpa [extY, hi] using hall ⟨i, hi⟩
        have hnn : 0 ≤ L * ∑ i : Fin M, |x i.val - (y i : ℝ)| :=
          mul_nonneg hL_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        linarith [(abs_le.mp hclose.le).2]
      · push Not at hall
        rcases hall with ⟨i₀, hi₀⟩
        have hsum_ge : δ ≤ ∑ i : Fin M, |x i.val - (y i : ℝ)| :=
          hi₀.trans (Finset.single_le_sum (f := fun i : Fin M => |x i.val - (y i : ℝ)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i₀))
        have hLmul : 2 * B ≤ L * ∑ i : Fin M, |x i.val - (y i : ℝ)| := by
          calc
            2 * B = L * δ := by dsimp only [L]; field_simp [hδ.ne']
            _ ≤ L * ∑ i : Fin M, |x i.val - (y i : ℝ)| :=
                mul_le_mul_of_nonneg_left hsum_ge hL_pos.le
        have hf_hi : f x ≤ B := (abs_le.mp (hB x)).2
        have hfy_lo : -B ≤ f (extY y) := (abs_le.mp (hB (extY y))).1
        linarith
    have hfx_bd : -B ≤ f x ∧ f x ≤ B := abs_le.mp (hB x)
    have hclamp_eq : |f x - g x| ≤ |f x - g₀ (fun i : Fin M => x i.val)| := by
      have hfx_fix : f x = max (-B) (min B (f x)) := by
        rw [min_eq_right hfx_bd.2, max_eq_right hfx_bd.1]
      conv_lhs => rw [hfx_fix]
      exact hclamp_lip (f x) (g₀ fun i : Fin M => x i.val)
    exact hclamp_eq.trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  exact ⟨g, K, hK1, hg_bl, hg_cont, hg_bd, hg_approx⟩

/-! ### 5. Stick-breaking convergence on `S_k` to `η * P` -/

lemma prod_one_sub_le_one {u : ℕ → ℝ} (hu : ∀ j, 0 < u j ∧ u j < 1) (m : ℕ) :
    ∏ j ∈ Finset.range m, (1 - u j) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have hnn : 0 ≤ ∏ j ∈ Finset.range m, (1 - u j) :=
      Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hu j).2.le
    nlinarith [ih, (hu m).1, (hu m).2]

lemma unifK_tendsto_PD {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → ℕ → ℝ} (hUm : Measurable U) (hPm : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hP : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {g : (ℕ → ℝ) → ℝ} (hg : bl g) (hgm : Measurable g) :
    Tendsto (fun k : ℕ => unifK k (fun π => g (fun i => η * ranksK k π i))) atTop
      (𝓝 (∫ θ, g (fun i => η * P θ i) ∂ν)) := by
  have hP_st : ∀ᵐ θ ∂ν, RefreshPath.State (P θ) := RefreshPath.initial_states hu hlaw hP
  have hP_eq_rank : ∀ᵐ θ ∂ν, P θ = RefreshPath.rank (fun k => U θ k * RefreshPath.remainder (U θ) k) := by
    filter_upwards [hP_st] with θ hθ
    obtain ⟨_, e, he⟩ := hP θ
    have hperm : P θ = (fun k => U θ k * RefreshPath.remainder (U θ) k) ∘ e := funext he
    rw [← RefreshPath.rank_fixed hθ.1 hθ.2.1 (fun i => by simpa using RefreshPath.sum_bound hθ.2.1 hθ.2.2 {i}),
      hperm, RefreshPath.rank_perm]
  have hrem_int : ∀ m : ℕ, ∫ θ, RefreshPath.remainder (U θ) m ∂ν = ((1 : ℝ) / 2) ^ m := by
    intro m
    have hrew : (fun θ => RefreshPath.remainder (U θ) m) =
        fun θ => (fun v : Fin m → ℝ => ∏ i : Fin m, (1 - v i)) (fun i : Fin m => U θ i.val) :=
      funext fun θ => by rw [RefreshPath.remainder, ← Fin.prod_univ_eq_prod_range]
    have hcm : Continuous (fun v : Fin m → ℝ => ∏ i : Fin m, (1 - v i)) := by fun_prop
    have hmap := integral_map (μ := ν) (φ := fun θ (i : Fin m) => U θ i.val)
      (f := fun v : Fin m → ℝ => ∏ i : Fin m, (1 - v i))
      (measurable_pi_iff.mpr fun (i : Fin m) => (measurable_pi_apply i.val).comp hUm).aemeasurable
      hcm.aestronglyMeasurable
    rw [TothMixing.law_U_fin hUm hu hlaw m] at hmap
    rw [hrew, ← hmap, TothMixing.unifN, integral_fintype_prod_eq_prod]
    have h1 : ∫ x : ℝ, (1 - x) ∂TothMixing.unif1 = 1 / 2 := by
      rw [TothMixing.unif1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun x => x)
        intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
        intervalIntegral.integral_const, integral_id]
      norm_num
    simp [h1]
  have hbound_km : ∀ k : ℕ, 0 < k → ∀ m : ℕ,
      |unifK k (fun π => g (fun i => η * ranksK k π i)) - ∫ θ, g (fun i => η * P θ i) ∂ν| ≤
        2 * (m : ℝ) / (k : ℝ) + 2 * ((1 : ℝ) / 2) ^ m := by
    intro k hk m
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    let Φ : Multiset ℕ → ℝ := fun M => g (fun i => η * TothMixing.multisetToY k M i)
    have hunif_eq : unifK k (fun π => g (fun i => η * ranksK k π i)) =
        ∫ θ, Φ (TothMixing.stickList k (U θ) : Multiset ℕ) ∂ν := by
      have h1 : unifK k (fun π => g (fun i => η * ranksK k π i)) =
          TothMixing.EN (fun π : TothMixing.G k => Φ (TothMixing.cycMultiset π)) := by
        unfold unifK TothMixing.EN
        rw [one_div]
        congr 1
        refine Finset.sum_congr rfl fun π _ => ?_
        dsimp only [Φ]
        congr 1
        funext i
        rw [ranksK_eq_PN π i]
        rfl
      rw [h1, TothMixing.integral_stickList_eq_EN hUm hu hlaw k Φ]
    rw [hunif_eq]
    have hmeas_lhs : Measurable (fun θ => Φ (TothMixing.stickList k (U θ) : Multiset ℕ)) := by
      have hrew : (fun θ => Φ (TothMixing.stickList k (U θ) : Multiset ℕ)) =
          (fun v : Fin k → ℝ => Φ (TothMixing.stickListFin k v : Multiset ℕ)) ∘
            (fun θ (i : Fin k) => U θ i.val) :=
        funext fun θ => congrArg (fun l : List ℕ => Φ (l : Multiset ℕ))
          (TothMixing.stickListFin_eq k (U θ)).symm
      rw [hrew]
      exact (TothMixing.stickListFin_measurable k Φ).comp
        (measurable_pi_iff.mpr fun (i : Fin k) => (measurable_pi_apply i.val).comp hUm)
    have hint_lhs : Integrable (fun θ => Φ (TothMixing.stickList k (U θ) : Multiset ℕ)) ν :=
      Integrable.of_bound hmeas_lhs.aestronglyMeasurable 1 (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs]; exact hg.1 _)
    have hmeas_rhs : Measurable (fun θ => g (fun i => η * P θ i)) := by
      have hscale : Measurable (fun x : ℕ → ℝ => fun i => η * x i) :=
        measurable_pi_iff.mpr fun i => measurable_const.mul (measurable_pi_apply i)
      exact hgm.comp (hscale.comp hPm)
    have hint_rhs : Integrable (fun θ => g (fun i => η * P θ i)) ν :=
      Integrable.of_bound hmeas_rhs.aestronglyMeasurable 1 (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs]; exact hg.1 _)
    have hrem_int_i : Integrable (fun θ => 2 * (m : ℝ) / (k : ℝ) + 2 * RefreshPath.remainder (U θ) m) ν := by
      have hm_rem : Measurable (fun θ => RefreshPath.remainder (U θ) m) := by
        unfold RefreshPath.remainder
        exact Finset.measurable_prod _ fun j _ => measurable_const.sub ((measurable_pi_apply j).comp hUm)
      refine (integrable_const _).add ((Integrable.of_bound hm_rem.aestronglyMeasurable 1
        (ae_of_all _ fun θ => ?_)).const_mul 2)
      unfold RefreshPath.remainder
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hu θ j).2.le)]
      exact prod_one_sub_le_one (hu θ) m
    have hpw : ∀ᵐ θ ∂ν,
        |Φ (TothMixing.stickList k (U θ) : Multiset ℕ) - g (fun i => η * P θ i)| ≤
          2 * (m : ℝ) / (k : ℝ) + 2 * RefreshPath.remainder (U θ) m := by
      filter_upwards [hP_eq_rank, hP_st] with θ hrank hθ
      set x := TothMixing.multisetToY k (TothMixing.stickList k (U θ) : Multiset ℕ)
      have hx_st : RefreshPath.State x :=
        TothMixing.multisetToY_state hk (by simp [TothMixing.stickList_sum])
      have hsumm : Summable (fun i => |x i - P θ i|) :=
        (hx_st.2.2.summable.sub hθ.2.2.summable).abs
      have hlip : |g (fun i => η * x i) - g (fun i => η * P θ i)| ≤ TothMixing.d1 x (P θ) := by
        apply hg.2
        intro i
        rw [← mul_sub, abs_mul, abs_of_nonneg hη0]
        calc
          η * |x i - P θ i| ≤ 1 * |x i - P θ i| :=
              mul_le_mul_of_nonneg_right hη1 (abs_nonneg _)
          _ = |x i - P θ i| := one_mul _
          _ ≤ TothMixing.d1 x (P θ) :=
              hsumm.le_tsum i (fun j _ => abs_nonneg _)
      refine hlip.trans ?_
      dsimp only [x]
      rw [hrank, ← TothMixing.rank_list_eq_multisetToY hk (TothMixing.stickList k (U θ))
        (TothMixing.stickList_sum k (U θ))]
      have h1_sum : Summable (fun i : ℕ => (((TothMixing.stickList k (U θ)).getD i 0 : ℕ) : ℝ) / (k : ℝ)) :=
        summable_of_ne_finset_zero (s := Finset.range (TothMixing.stickList k (U θ)).length) fun i hi => by
          rw [List.getD_eq_default _ _ (not_lt.mp (mt Finset.mem_range.mpr hi))]; simp
      have hgem_nn : ∀ i, 0 ≤ U θ i * RefreshPath.remainder (U θ) i := fun i =>
        mul_nonneg (hu θ i).1.le (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hu θ j).2.le)
      refine (TothMixing.rank_l1_contr (fun _ => by positivity) hgem_nn h1_sum
        (TothMixing.gem_summable_and_le_one (hu θ)).1).trans ?_
      have hdiv_eq : TothMixing.d1
            (fun i => (((TothMixing.stickList k (U θ)).getD i 0 : ℕ) : ℝ) / (k : ℝ))
            (fun i => U θ i * RefreshPath.remainder (U θ) i) =
          (k : ℝ)⁻¹ * ∑' i,
            |(((TothMixing.stickList k (U θ)).getD i 0 : ℕ) : ℝ) -
              (k : ℝ) * (U θ i * RefreshPath.remainder (U θ) i)| := by
        rw [TothMixing.d1, ← tsum_mul_left]
        refine tsum_congr fun i => ?_
        rw [← abs_of_pos (inv_pos.mpr hkpos), ← abs_mul, mul_sub, inv_mul_cancel_left₀ hkpos.ne',
          div_eq_inv_mul]
      rw [hdiv_eq]
      exact (mul_le_mul_of_nonneg_left (TothMixing.d1_stickList_gem m k (U θ) (hu θ))
        (inv_nonneg.mpr hkpos.le)).trans_eq (by field_simp [hkpos.ne'])
    rw [← integral_sub hint_lhs hint_rhs]
    calc
      |∫ θ, (Φ (TothMixing.stickList k (U θ) : Multiset ℕ) - g (fun i => η * P θ i)) ∂ν|
          ≤ ∫ θ, |Φ (TothMixing.stickList k (U θ) : Multiset ℕ) - g (fun i => η * P θ i)| ∂ν :=
            abs_integral_le_integral_abs
      _ ≤ ∫ θ, (2 * (m : ℝ) / (k : ℝ) + 2 * RefreshPath.remainder (U θ) m) ∂ν :=
            integral_mono_ae (hint_lhs.sub hint_rhs).abs hrem_int_i hpw
      _ = 2 * (m : ℝ) / (k : ℝ) + 2 * ((1 : ℝ) / 2) ^ m := by
            have hm_rem : Integrable (fun θ => RefreshPath.remainder (U θ) m) ν := by
              have h1 : Measurable (fun θ => RefreshPath.remainder (U θ) m) := by
                unfold RefreshPath.remainder
                exact Finset.measurable_prod _ fun j _ => measurable_const.sub ((measurable_pi_apply j).comp hUm)
              exact Integrable.of_bound h1.aestronglyMeasurable 1 (ae_of_all _ fun θ => by
                unfold RefreshPath.remainder
                rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hu θ j).2.le)]
                exact prod_one_sub_le_one (hu θ) m)
            rw [integral_add (integrable_const _) (hm_rem.const_mul 2),
              integral_const, probReal_univ, one_smul, integral_const_mul, hrem_int m]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow0 : Tendsto (fun m : ℕ => 2 * ((1 : ℝ) / 2) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : ((1 : ℝ) / 2) < 1)).const_mul 2
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hpow0 (ε / 2) (by positivity))
  have hm_lt : 2 * ((1 : ℝ) / 2) ^ m < ε / 2 := by
    have h1 := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (m : ℝ) / ε)
  refine ⟨max 1 N, fun k hk => ?_⟩
  have hk1 : 0 < k := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 N) hk)
  have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right 1 N) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hfirst : 2 * (m : ℝ) / (k : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hkpos]
    have hgt : 4 * (m : ℝ) / ε < (k : ℝ) := lt_of_lt_of_le hN hkN
    have hmul := (div_lt_iff₀ hε).mp hgt
    linarith
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hbound_km k hk1 m) (by linarith)

lemma main_parts {d : ℕ} (hd : 3 ≤ d) {b₂ β C_cut C_p c_lam_lo η : ℝ} {N_p : ℕ}
    (hβ0 : 0 ≤ β) (hβ2 : b₂ ≤ β) (hCp_pos : 0 < C_p)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hcut_all : ∀ (l n r : ℕ) (z : X d l), 1 ≤ n → n ≤ V d l → 1 ≤ r → r ≤ l + 3 →
      |avg d l β (fun σ => if n < len d l σ z then (1 : ℝ) else 0) - η| ≤
        C_cut * (Φ_fn d (n : ℝ) + (n : ℝ) / (V d l : ℝ)) ∧
      avg d l β (fun σ => |(∑ x ∈ box d l z r, if n < len d l σ x then (1 : ℝ) else 0) / (r : ℝ) ^ d - η|) ≤
        C_cut * (Φ_fn d (n : ℝ) + (r : ℝ) ^ (1 - (d : ℝ) / 2) + Real.sqrt ((n : ℝ) / (V d l : ℝ))))
    (hwp_M : ∀ (l : ℕ) (a : ℝ), N_p ≤ l → b₂ ≤ a → a ≤ β + 1 →
      WindowParamsSpec d l hd a (β + 1) C_p c_lam_lo)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → ℕ → ℝ} (hUm : Measurable U) (hPm : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hP : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j)) :
    (∀ s : ℕ → ℕ, Tendsto s atTop atTop →
      Tendsto (fun l => (s l : ℝ) / (V d l : ℝ)) atTop (𝓝 0) →
      Tendsto (fun l => avg d l β (fun σ =>
        |(∑ x : X d l, if s l ≤ len d l σ x then (1 : ℝ) else 0) / (V d l : ℝ) - η|)) atTop (𝓝 0)) ∧
    ∀ f : (ℕ → ℝ) → ℝ, Continuous f → (∃ M, ∀ x, |f x| ≤ M) →
      Tendsto (fun l => avg d l β (fun σ => f (ranks d l σ))) atTop
        (𝓝 (∫ θ, f (fun i => η * P θ i) ∂ν)) := by
  have hV_inf : Tendsto (fun l : ℕ => (V d l : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun l : ℕ => ((l + 3 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
    have hpow : Tendsto (fun x : ℝ => x ^ d) atTop atTop := tendsto_pow_atTop (by omega)
    exact (hpow.comp h1).congr fun l => by simp [V]
  have hbox_univ : ∀ l : ℕ, box d l 0 (l + 3) = Finset.univ := by
    intro l
    ext x
    unfold Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel.box
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i
    exact ZMod.val_lt _
  constructor
  · intro s hs_inf hs_sub
    have hrhs_zero : Tendsto (fun l : ℕ =>
        C_cut * (Φ_fn d ((s l - 1 : ℕ) : ℝ) + ((l + 3 : ℕ) : ℝ) ^ (1 - (d : ℝ) / 2) +
          Real.sqrt (((s l - 1 : ℕ) : ℝ) / (V d l : ℝ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun l : ℕ => Φ_fn d ((s l - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hs1 : Tendsto (fun l : ℕ => ((s l - 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1 |>.comp hs_inf)
        exact (Φ_fn_tendsto_zero hd).comp hs1
      have h2 : Tendsto (fun l : ℕ => ((l + 3 : ℕ) : ℝ) ^ (1 - (d : ℝ) / 2)) atTop (𝓝 0) := by
        have hexp : 0 < -((1 : ℝ) - (d : ℝ) / 2) := by
          have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        have hbase : Tendsto (fun l : ℕ => ((l + 3 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
        exact ((tendsto_rpow_neg_atTop hexp).comp hbase).congr fun l => by simp
      have h3 : Tendsto (fun l : ℕ => Real.sqrt (((s l - 1 : ℕ) : ℝ) / (V d l : ℝ))) atTop (𝓝 0) := by
        have hdiv0 : Tendsto (fun l : ℕ => ((s l - 1 : ℕ) : ℝ) / (V d l : ℝ)) atTop (𝓝 0) := by
          refine squeeze_zero (fun l => by positivity) (fun l => ?_) hs_sub
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le (s l) 1) (Nat.cast_nonneg _)
        have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hdiv0
        rw [Real.sqrt_zero] at hsq
        exact hsq
      have hsum := ((h1.add h2).add h3).const_mul C_cut
      simpa using hsum
    refine squeeze_zero' ?_ ?_ hrhs_zero
    · exact Eventually.of_forall fun l => avg_nonneg d l hβ0 fun _ => abs_nonneg _
    · have hev_s2 : ∀ᶠ l in atTop, 2 ≤ s l := hs_inf.eventually_ge_atTop 2
      have hev_lt1 : ∀ᶠ l in atTop, (s l : ℝ) / (V d l : ℝ) < 1 :=
        hs_sub.eventually (gt_mem_nhds zero_lt_one)
      filter_upwards [hev_s2, hev_lt1] with l hl2 hlt1
      have hs_le_V : s l ≤ V d l := by
        have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
        have h1 : (s l : ℝ) < (V d l : ℝ) := (div_lt_one hVpos).mp hlt1
        exact_mod_cast h1.le
      have hn1 : 1 ≤ s l - 1 := by omega
      have hnV : s l - 1 ≤ V d l := by omega
      have hbd := (hcut_all l (s l - 1) (l + 3) 0 hn1 hnV (by omega) le_rfl).2
      have hEq : avg d l β (fun σ => |(∑ x : X d l, if s l ≤ len d l σ x then (1 : ℝ) else 0) / (V d l : ℝ) - η|) =
          avg d l β (fun σ => |(∑ x ∈ box d l 0 (l + 3),
            if s l - 1 < len d l σ x then (1 : ℝ) else 0) / ((l + 3 : ℕ) : ℝ) ^ d - η|) := by
        congr 1; funext σ
        rw [hbox_univ l]
        have hVd : ((l + 3 : ℕ) : ℝ) ^ d = (V d l : ℝ) := by simp [V]
        rw [hVd]
        congr 2; congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : s l ≤ len d l σ x ↔ s l - 1 < len d l σ x := by omega
        simp only [hiff]
      rw [hEq]
      exact hbd
  · have heta_lim : Tendsto (fun l : ℕ => eta_L d l β) atTop (𝓝 η) := by
      have hn0_inf : Tendsto (fun l : ℕ => Nat.floor (Real.sqrt (V d l : ℝ))) atTop atTop := by
        have hsqrt : Tendsto (fun l : ℕ => Real.sqrt (V d l : ℝ)) atTop atTop := by
          rw [tendsto_atTop_atTop]
          intro c
          obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hV_inf) (max 0 c ^ 2)
          refine ⟨N, fun l hl => ?_⟩
          calc
            c ≤ max 0 c := le_max_right 0 c
            _ = Real.sqrt (max 0 c ^ 2) := (Real.sqrt_sq (le_max_left 0 c)).symm
            _ ≤ Real.sqrt (V d l : ℝ) := Real.sqrt_le_sqrt (hN l hl)
        exact tendsto_nat_floor_atTop.comp hsqrt
      have hn0_sub : Tendsto (fun l : ℕ => (Nat.floor (Real.sqrt (V d l : ℝ)) : ℝ) / (V d l : ℝ))
          atTop (𝓝 0) := by
        have hinv_sqrt : Tendsto (fun l : ℕ => (1 : ℝ) / Real.sqrt (V d l : ℝ)) atTop (𝓝 0) := by
          have hsqrt : Tendsto (fun l : ℕ => Real.sqrt (V d l : ℝ)) atTop atTop := by
            rw [tendsto_atTop_atTop]
            intro c
            obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hV_inf) (max 0 c ^ 2)
            refine ⟨N, fun l hl => ?_⟩
            calc
              c ≤ max 0 c := le_max_right 0 c
              _ = Real.sqrt (max 0 c ^ 2) := (Real.sqrt_sq (le_max_left 0 c)).symm
              _ ≤ Real.sqrt (V d l : ℝ) := Real.sqrt_le_sqrt (hN l hl)
          exact tendsto_const_nhds.div_atTop hsqrt
        refine squeeze_zero (fun l => by positivity) (fun l => ?_) hinv_sqrt
        have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
        have hfl : (Nat.floor (Real.sqrt (V d l : ℝ)) : ℝ) ≤ Real.sqrt (V d l : ℝ) :=
          Nat.floor_le (Real.sqrt_nonneg _)
        calc
          (Nat.floor (Real.sqrt (V d l : ℝ)) : ℝ) / (V d l : ℝ)
              ≤ Real.sqrt (V d l : ℝ) / (V d l : ℝ) := div_le_div_of_nonneg_right hfl hVpos.le
          _ = 1 / Real.sqrt (V d l : ℝ) := by
              have hsq : Real.sqrt (V d l : ℝ) * Real.sqrt (V d l : ℝ) = (V d l : ℝ) :=
                Real.mul_self_sqrt hVpos.le
              have hsne : Real.sqrt (V d l : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hVpos).ne'
              field_simp [hsne]
              linarith
      have hrhs : Tendsto (fun l : ℕ =>
          C_cut * (Φ_fn d (Nat.floor (Real.sqrt (V d l : ℝ)) : ℝ) +
            (Nat.floor (Real.sqrt (V d l : ℝ)) : ℝ) / (V d l : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun l : ℕ => Φ_fn d (Nat.floor (Real.sqrt (V d l : ℝ)) : ℝ)) atTop (𝓝 0) :=
          (Φ_fn_tendsto_zero hd).comp (tendsto_natCast_atTop_atTop.comp hn0_inf)
        simpa using (h1.add hn0_sub).const_mul C_cut
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hrhs
      filter_upwards [hn0_inf.eventually_ge_atTop 1] with l hl1
      have hnV : Nat.floor (Real.sqrt (V d l : ℝ)) ≤ V d l := by
        have h1 : (Nat.floor (Real.sqrt (V d l : ℝ)) : ℝ) ≤ Real.sqrt (V d l : ℝ) :=
          Nat.floor_le (Real.sqrt_nonneg _)
        have h2 : Real.sqrt (V d l : ℝ) ≤ (V d l : ℝ) := by
          have hV1 : (1 : ℝ) ≤ (V d l : ℝ) := by exact_mod_cast V_pos d l
          nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ (V d l : ℝ) by linarith), Real.sqrt_nonneg (V d l : ℝ)]
        exact_mod_cast h1.trans h2
      simpa [Real.norm_eq_abs, eta_L, pLong] using
        (hcut_all l (Nat.floor (Real.sqrt (V d l : ℝ))) (l + 3) 0 hl1 hnV (by omega) le_rfl).1
    have hk_inf : Tendsto (fun l : ℕ => k_param d l) atTop atTop := by
      have hZ_inf : Tendsto (fun l : ℕ => Z_fn (V d l : ℝ)) atTop atTop :=
        Z_fn_tendsto_atTop.comp hV_inf
      have hχ_pos : 0 < chi_exp d := by
        unfold chi_exp
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        exact div_pos (by linarith) (by linarith)
      have hinv_zero : Tendsto (fun l : ℕ => C_p * (Z_fn (V d l : ℝ)) ^ (-chi_exp d)) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop hχ_pos).comp hZ_inf).const_mul C_p
      rw [tendsto_atTop_atTop]
      intro M
      have hpos : (0 : ℝ) < 1 / Real.sqrt ((max 1 M : ℕ) : ℝ) := by positivity
      obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp hinv_zero) _ hpos
      refine ⟨max N_p L₀, fun l hl => ?_⟩
      have spec := hwp_M l β (le_trans (le_max_left _ _) hl) hβ2 (by linarith)
      have hlt := hL₀ l (le_trans (le_max_right _ _) hl)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
        exact mul_nonneg hCp_pos.le (Real.rpow_nonneg (Z_fn_pos (Nat.cast_nonneg _)).le _))] at hlt
      have h1 : 1 / Real.sqrt (k_param d l : ℝ) < 1 / Real.sqrt ((max 1 M : ℕ) : ℝ) :=
        lt_of_le_of_lt spec.hinv_sqrt_k hlt
      have hkpos : (0 : ℝ) < (k_param d l : ℝ) := Nat.cast_pos.mpr (by have := spec.hk_ge16; omega)
      have hMpos : (0 : ℝ) < ((max 1 M : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq : Real.sqrt ((max 1 M : ℕ) : ℝ) < Real.sqrt (k_param d l : ℝ) := by
        rwa [one_div_lt_one_div (Real.sqrt_pos.mpr hkpos) (Real.sqrt_pos.mpr hMpos)] at h1
      have hlt_r : ((max 1 M : ℕ) : ℝ) < (k_param d l : ℝ) := by
        have h := pow_lt_pow_left₀ hsq (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt hMpos.le, Real.sq_sqrt hkpos.le] at h
      have hle_nat : max 1 M ≤ k_param d l := by exact_mod_cast hlt_r.le
      exact le_trans (le_max_right 1 M) hle_nat
    have hbl_conv : ∀ g : (ℕ → ℝ) → ℝ, bl g → Measurable g →
        Tendsto (fun l : ℕ => avg d l β (fun σ => g (ranks d l σ))) atTop
          (𝓝 (∫ θ, g (fun i => η * P θ i) ∂ν)) := by
      intro g hg hgm
      have hterm3 : Tendsto (fun l : ℕ =>
          unifK (k_param d l) (fun π => g (fun i => η * ranksK (k_param d l) π i))) atTop
          (𝓝 (∫ θ, g (fun i => η * P θ i) ∂ν)) :=
        (unifK_tendsto_PD hUm hPm hu hlaw hP hη0 hη1 hg hgm).comp hk_inf
      have hterm1 : Tendsto (fun l : ℕ =>
          |avg d l β (fun σ => g (ranks d l σ)) -
            unifK (k_param d l) (fun π => g (fun i => eta_L d l β * ranksK (k_param d l) π i))|)
          atTop (𝓝 0) := by
        have hbd0 : Tendsto (fun l : ℕ => (3 + 3 * C_p) / Real.sqrt (k_param d l : ℝ)) atTop (𝓝 0) := by
          have hsqrt_inf : Tendsto (fun l : ℕ => Real.sqrt (k_param d l : ℝ)) atTop atTop := by
            rw [tendsto_atTop_atTop]
            intro c
            obtain ⟨L₀, hL₀⟩ := (tendsto_atTop_atTop.mp (tendsto_natCast_atTop_atTop.comp hk_inf)) (max 0 c ^ 2)
            refine ⟨L₀, fun l hl => ?_⟩
            calc
              c ≤ max 0 c := le_max_right 0 c
              _ = Real.sqrt (max 0 c ^ 2) := (Real.sqrt_sq (le_max_left 0 c)).symm
              _ ≤ Real.sqrt (k_param d l : ℝ) := Real.sqrt_le_sqrt (hL₀ l hl)
          exact tendsto_const_nhds.div_atTop hsqrt_inf
        refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hbd0
        filter_upwards [eventually_ge_atTop N_p] with l hl
        exact avg_at_a_sub_unifK_le hd hβ0 (hwp_M l β hl hβ2 (by linarith)) g hg
      have hterm2 : Tendsto (fun l : ℕ =>
          |unifK (k_param d l) (fun π => g (fun i => eta_L d l β * ranksK (k_param d l) π i)) -
            unifK (k_param d l) (fun π => g (fun i => η * ranksK (k_param d l) π i))|)
          atTop (𝓝 0) := by
        have heta0 : Tendsto (fun l : ℕ => |eta_L d l β - η|) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp heta_lim
        refine squeeze_zero (fun _ => abs_nonneg _) (fun l => ?_) heta0
        rw [← unifK_sub]
        have habs : ∀ f' : Equiv.Perm (Fin (k_param d l)) → ℝ,
            |unifK (k_param d l) f'| ≤ unifK (k_param d l) (fun π => |f' π|) := fun f' => by
          unfold unifK
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        refine (habs _).trans ((unifK_mono fun π => ?_).trans_eq (unifK_const _ _))
        apply hg.2
        intro i
        rw [← sub_mul, abs_mul, abs_of_nonneg (ranksK_nonneg _ _ _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (ranksK_le_one _ _ _)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp hterm1) (ε / 3) (by positivity)
      obtain ⟨L₂, hL₂⟩ := (Metric.tendsto_atTop.mp hterm2) (ε / 3) (by positivity)
      obtain ⟨L₃, hL₃⟩ := (Metric.tendsto_atTop.mp hterm3) (ε / 3) (by positivity)
      refine ⟨max L₁ (max L₂ L₃), fun l hl => ?_⟩
      have h1 := hL₁ l (le_trans (le_max_left _ _) hl)
      have h2 := hL₂ l (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hl))
      have h3 := hL₃ l (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hl))
      rw [Real.dist_eq, sub_zero, abs_abs] at h1 h2
      rw [Real.dist_eq] at h3 ⊢
      have htri1 := abs_sub_le
        (avg d l β (fun σ => g (ranks d l σ)))
        (unifK (k_param d l) (fun π => g (fun i => eta_L d l β * ranksK (k_param d l) π i)))
        (∫ θ, g (fun i => η * P θ i) ∂ν)
      have htri2 := abs_sub_le
        (unifK (k_param d l) (fun π => g (fun i => eta_L d l β * ranksK (k_param d l) π i)))
        (unifK (k_param d l) (fun π => g (fun i => η * ranksK (k_param d l) π i)))
        (∫ θ, g (fun i => η * P θ i) ∂ν)
      linarith
    intro f hf_cont ⟨M_f, hM_f⟩
    let B : ℝ := max 1 M_f
    have hB1 : 1 ≤ B := le_max_left _ _
    have hB : ∀ x, |f x| ≤ B := fun x => (hM_f x).trans (le_max_right _ _)
    have hP_Kbox : ∀ θ, (fun i => η * P θ i) ∈ Kbox := by
      intro θ i _
      obtain ⟨_, e, he⟩ := hP θ
      have hPi0 : 0 ≤ P θ i := by
        rw [he i]
        exact mul_nonneg (hu θ (e i)).1.le
          (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hu θ j).2.le)
      have hPi1 : P θ i ≤ 1 := by
        rw [he i]
        calc
          U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j)
              ≤ 1 * 1 := mul_le_mul (hu θ (e i)).2.le
                (prod_one_sub_le_one (hu θ) (e i))
                (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hu θ j).2.le) zero_le_one
          _ = 1 := one_mul 1
      exact ⟨mul_nonneg hη0 hPi0, (mul_le_mul hη1 hPi1 hPi0 zero_le_one).trans_eq (one_mul 1)⟩
    have hscale_meas : Measurable (fun θ => fun i => η * P θ i) :=
      measurable_pi_iff.mpr fun i => measurable_const.mul ((measurable_pi_apply i).comp hPm)
    have hint_f : Integrable (fun θ => f (fun i => η * P θ i)) ν :=
      Integrable.of_bound (hf_cont.measurable.comp hscale_meas).aestronglyMeasurable B
        (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hB _)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨g, K, hK1, hg_bl, hg_cont, hg_bd, hg_approx⟩ :=
      compact_lipschitz_approx hf_cont hB1 hB (show 0 < ε / 3 by positivity)
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
    have hg_div_meas : Measurable (fun x => g x / K) := hg_cont.measurable.div_const K
    have hg_conv_div := hbl_conv (fun x => g x / K) hg_bl hg_div_meas
    have hg_conv : Tendsto (fun l : ℕ => avg d l β (fun σ => g (ranks d l σ))) atTop
        (𝓝 (∫ θ, g (fun i => η * P θ i) ∂ν)) := by
      have hmul := hg_conv_div.const_mul K
      refine hmul.congr' (Eventually.of_forall fun l => ?_) |>.trans ?_
      · rw [← avg_mul_const]
        congr 1; funext σ
        field_simp [hKpos.ne']
      · rw [← integral_const_mul]
        have heq : (fun θ => K * (g (fun i => η * P θ i) / K)) =
            (fun θ => g (fun i => η * P θ i)) := by
          funext θ; field_simp [hKpos.ne']
        rw [heq]
    obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp hg_conv) (ε / 3) (by positivity)
    have hint_g : Integrable (fun θ => g (fun i => η * P θ i)) ν :=
      Integrable.of_bound (hg_cont.measurable.comp hscale_meas).aestronglyMeasurable B
        (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hg_bd _)
    have hint_diff : |∫ θ, f (fun i => η * P θ i) ∂ν - ∫ θ, g (fun i => η * P θ i) ∂ν| ≤ ε / 3 := by
      rw [← integral_sub hint_f hint_g]
      calc
        |∫ θ, (f (fun i => η * P θ i) - g (fun i => η * P θ i)) ∂ν|
            ≤ ∫ θ, |f (fun i => η * P θ i) - g (fun i => η * P θ i)| ∂ν :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _θ, (ε / 3) ∂ν :=
              integral_mono (hint_f.sub hint_g).abs (integrable_const _) fun θ =>
                hg_approx _ (hP_Kbox θ)
        _ = ε / 3 := by rw [integral_const, probReal_univ, one_smul]
    refine ⟨L₀, fun l hl => ?_⟩
    have havg_diff : |avg d l β (fun σ => f (ranks d l σ)) -
        avg d l β (fun σ => g (ranks d l σ))| ≤ ε / 3 := by
      rw [← avg_sub]
      refine (avg_abs_le d l hβ0 _).trans ?_
      refine (avg_mono d l β hβ0 _ (fun _ => ε / 3) fun σ => ?_).trans_eq (avg_const d l β (ε / 3))
      exact hg_approx (ranks d l σ) fun i _ => torus_ranks_mem_Icc d l σ i
    have hmid := hL₀ l hl
    rw [Real.dist_eq] at hmid ⊢
    have htri1 := abs_sub_le
      (avg d l β (fun σ => f (ranks d l σ)))
      (avg d l β (fun σ => g (ranks d l σ)))
      (∫ θ, f (fun i => η * P θ i) ∂ν)
    have htri2 := abs_sub_le
      (avg d l β (fun σ => g (ranks d l σ)))
      (∫ θ, g (fun i => η * P θ i) ∂ν)
      (∫ θ, f (fun i => η * P θ i) ∂ν)
    rw [abs_sub_comm (∫ θ, g (fun i => η * P θ i) ∂ν) (∫ θ, f (fun i => η * P θ i) ∂ν)] at htri2
    linarith

end TothMeso

theorem Conjectures.EdgePublic.TothMesoscopicMassAndRanking : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let net := fun (l n : ℕ) (e : Fin n → E l) =>
 ((List.finRange n).map (fun i => step l (e i))).prod
let avg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-(d:ℝ)*V l*t) * ∑' n : ℕ,
  t^n / (n.factorial:ℝ) * ∑ e : Fin n → E l, f (net l n e)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0
let above := fun (l : ℕ) (σ : Equiv.Perm (X l)) (j : ℕ) =>
 ∑ x : X l, if j ≤ len l σ x then (1:ℝ) / len l σ x else 0
let ranks := fun (l : ℕ) (σ : Equiv.Perm (X l)) (i : ℕ) =>
 ((((Finset.range (V l+1)).filter (fun j => (i:ℝ) < above l σ j)).sup id : ℕ) : ℝ) / V l

∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

(∀ s : ℕ → ℕ, Filter.Tendsto s Filter.atTop Filter.atTop →
 Filter.Tendsto (fun l => (s l:ℝ)/V l) Filter.atTop (nhds 0) →
 Filter.Tendsto (fun l => avg l β (fun σ =>
   |(∑ x : X l, if s l ≤ len l σ x then (1:ℝ) else 0)/V l-η|)) Filter.atTop (nhds 0)) ∧
∀ f : (ℕ → ℝ) → ℝ, Continuous f → (∃ M, ∀ x, |f x| ≤ M) →
 Filter.Tendsto (fun l => avg l β (fun σ => f (ranks l σ))) Filter.atTop
  (nhds (∫ θ, f (fun i => η*P θ i) ∂ν)))) := by
  classical
  intro d hd
  obtain ⟨b₁, hb₁, hcut_d⟩ := Conjectures.EdgePublic.TothTorusCutoffError d hd
  obtain ⟨b₂, _hb₂, hwp_d⟩ :=
    Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31.exists_window_params_spec hd
  refine ⟨max b₁ b₂, lt_of_lt_of_le hb₁ (le_max_left b₁ b₂), fun β hβ => ?_⟩
  have hβ1 : b₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hβ2 : b₂ ≤ β := le_trans (le_max_right _ _) hβ
  have hβ0 : 0 ≤ β := by linarith
  obtain ⟨C_cut, _, hcut_M⟩ := hcut_d (β + 1) (by linarith)
  obtain ⟨C_p, c_lam_lo, N_p, hCp_pos, _, _, hwp_M⟩ := hwp_d (M := β + 1) (by linarith)
  intro _X _E _tip _touches Ω _ μ _ bells _count hRange hMeas hPois _quiet _step π hπm hspec
    _orbit _hit _free η _Xt _Et _Vt _stept _nett _avgt _lent _abovet _rankst
    Θ _ ν _ U P hUm hPm hu hlaw hP
  have hcut_all := hcut_M β hβ1 (by linarith) Ω μ bells hRange hMeas hPois π hπm hspec
  have hη0 : 0 ≤ η := ENNReal.toReal_nonneg
  have hη1 : η ≤ 1 := by
    have hle : μ {ω | ∀ k : ℕ, 0 < k → Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k 0 ≠ 0} ≤ 1 :=
      (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq MeasureTheory.measure_univ
    exact ((ENNReal.toReal_le_toReal (MeasureTheory.measure_ne_top _ _) ENNReal.one_ne_top).mpr hle).trans_eq
      ENNReal.toReal_one
  exact TothMeso.main_parts hd hβ0 hβ2 hCp_pos hη0 hη1 hcut_all hwp_M hUm hPm hu hlaw hP
