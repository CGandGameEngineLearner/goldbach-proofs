import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergyFlat
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotential
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.StressUniformity
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorShift
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorShiftExp
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorPotential

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergyFlat
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotential
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.StressUniformity
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorShift
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorShiftExp
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorCount
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorBase
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorPotential

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorRepair

/-! ### Section 1: Measure Averaging, Finset Energy Form, and Combinatorial Deletion -/

/-- On a box `D = boxSet d z_D W` (`W > 0`, `2 ≤ d`), any `L¹` function attains a value at most
its box average outside any finite excluded set `S`. -/
private lemma exists_mem_sdiff_le_avg {d : ℕ} (hd : 2 ≤ d) (z_D : Ed d) {W : ℝ} (hW : 0 < W)
    (S : Finset (Ed d)) {f : Ed d → ℝ} (hf : IntegrableOn f (boxSet d z_D W) volume) :
    ∃ u ∈ boxSet d z_D W, u ∉ S ∧ f u ≤ W ^ (-(d : ℝ)) * ∫ x in boxSet d z_D W, f x ∂volume := by
  have : NeZero d := ⟨by omega⟩
  set D := boxSet d z_D W
  have hDm : MeasurableSet D := measurableSet_boxSet d z_D W
  have hvol_D : volume D = ENNReal.ofReal (W ^ d) := volume_boxSet_ennreal d z_D hW.le
  have hvol_D_real : volume.real D = W ^ d := volume_boxSet d z_D hW.le
  have hD_fin : volume D ≠ ⊤ := by rw [hvol_D]; exact ENNReal.ofReal_ne_top
  have hS_null : volume (S : Set (Ed d)) = 0 := S.finite_toSet.measure_zero volume
  let avg : ℝ := W ^ (-(d : ℝ)) * ∫ x in D, f x ∂volume
  by_contra hnone
  push Not at hnone
  have hae_gt : ∀ᵐ x ∂(volume.restrict D), avg < f x := by
    have hnotS : ∀ᵐ x ∂(volume.restrict D), x ∉ (S : Set (Ed d)) := by
      rw [ae_iff]; push Not
      have h1 : (volume.restrict D) (S : Set (Ed d)) ≤ volume (S : Set (Ed d)) :=
        Measure.restrict_apply_le _ _
      rw [hS_null] at h1; exact le_antisymm h1 bot_le
    filter_upwards [ae_restrict_mem hDm, hnotS] with x hxD hxS
    exact hnone x hxD (by simpa using hxS)
  have hsub_int : IntegrableOn (fun x => f x - avg) D volume := hf.sub (integrableOn_const hD_fin)
  have hsupp_eq : Function.support (fun x => f x - avg) =ᵐ[volume.restrict D] (Set.univ : Set (Ed d)) := by
    filter_upwards [hae_gt] with x hx
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact sub_ne_zero.mpr hx.ne'
  have hpos_int : 0 < ∫ x in D, (f x - avg) ∂volume := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (hae_gt.mono fun x hx => sub_nonneg.mpr hx.le) hsub_int]
    rw [MeasureTheory.measure_congr hsupp_eq, Measure.restrict_apply_univ, hvol_D]
    exact ENNReal.ofReal_pos.mpr (pow_pos hW d)
  have hzero_int : ∫ x in D, (f x - avg) ∂volume = 0 := by
    rw [integral_sub hf (integrableOn_const hD_fin), setIntegral_const, smul_eq_mul, hvol_D_real]
    dsimp only [avg]
    rw [Real.rpow_neg hW.le, Real.rpow_natCast]
    field_simp [(pow_pos hW d).ne']; ring
  linarith only [hpos_int, hzero_int]

/-- Rewrite `E_box_chord` on a box `D` using symmetry of `chordK`. -/
private lemma E_box_chord_eq_symm_form {d M : ℕ} (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (R : ℝ)
    (pts : Fin M → Ed d) (ρ : ℝ) (D : Set (Ed d)) :
    letI := Classical.decPred (fun p : Fin M => pts p ∈ D)
    let F := Finset.univ.filter (fun p : Fin M => pts p ∈ D)
    E_box_chord d hd U R M pts ρ D =
      (∑ p ∈ F, ∑ q ∈ F, if p = q then 0 else chordK d hd U R (pts p) (pts q))
      - 2 * ρ * (∑ p ∈ F, ∫ v in D, chordK d hd U R (pts p) v ∂volume)
      + ρ ^ 2 * ∫ u in D, ∫ v in D, chordK d hd U R u v ∂volume := by
  classical
  unfold E_box_chord bivSignedOffDiag
  set F := Finset.univ.filter (fun p : Fin M => pts p ∈ D)
  have hswap : (∑ q ∈ F, ∫ x in D, chordK d hd U R x (pts q) ∂volume) =
      ∑ p ∈ F, ∫ v in D, chordK d hd U R (pts p) v ∂volume := by
    refine Finset.sum_congr rfl fun q _ => ?_
    exact integral_congr_ae (Eventually.of_forall fun x => chordK_symm d hd U R x (pts q))
  change (∑ p ∈ F, ∑ q ∈ F, if p = q then 0 else chordK d hd U R (pts p) (pts q))
      - ρ * (∑ p ∈ F, ∫ v in D, chordK d hd U R (pts p) v ∂volume)
      - ρ * (∑ q ∈ F, ∫ x in D, chordK d hd U R x (pts q) ∂volume)
      + ρ ^ 2 * ∫ u in D, ∫ v in D, chordK d hd U R u v ∂volume = _
  rw [hswap]; ring

/-- For any `Finset (Ed d)` `S ⊆ D`, writing `S` via an equivalence `Fin S.card ≃ S` gives an
injective tuple inside `D` whose `E_box_chord` and `eucSigned` match the finset sums over `S`. -/
private lemma finset_to_tuple_energies {d : ℕ} (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (R ρ : ℝ)
    (D : Set (Ed d)) (S : Finset (Ed d)) (hSD : ∀ u ∈ S, u ∈ D) {m : ℕ} (hm : S.card = m)
    (P : Ed d → ℝ) :
    ∃ (z_rep : Fin m → Ed d), Function.Injective z_rep ∧ (∀ i : Fin m, z_rep i ∈ D) ∧
      E_box_chord d hd U R m z_rep ρ D =
        (∑ u ∈ S, ∑ v ∈ S, if u = v then 0 else chordK d hd U R u v)
        - 2 * ρ * (∑ u ∈ S, ∫ v in D, chordK d hd U R u v ∂volume)
        + ρ ^ 2 * ∫ u in D, ∫ v in D, chordK d hd U R u v ∂volume ∧
      eucSigned d m z_rep ρ D P = (∑ u ∈ S, P u) - ρ * ∫ u in D, P u ∂volume := by
  classical
  let e : Fin m ≃ S := (finCongr hm.symm).trans S.equivFin.symm
  let z_rep : Fin m → Ed d := fun i => (e i).1
  have hz_inj : Function.Injective z_rep := fun i j h => e.injective (Subtype.ext h)
  have hz_mem : ∀ i : Fin m, z_rep i ∈ D := fun i => hSD (e i).1 (e i).2
  have hfilt : Finset.univ.filter (fun i : Fin m => z_rep i ∈ D) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ => hz_mem i
  have hsum_f : ∀ g : Ed d → ℝ, (∑ i : Fin m, g (z_rep i)) = ∑ u ∈ S, g u := fun g =>
    Finset.sum_bij (fun i _ => (e i).1) (fun i _ => (e i).2) (fun i _ j _ h => hz_inj h)
      (fun u hu => ⟨e.symm ⟨u, hu⟩, Finset.mem_univ _, by simp [e]⟩) (fun _ _ => rfl)
  refine ⟨z_rep, hz_inj, hz_mem, ?_, ?_⟩
  · rw [E_box_chord_eq_symm_form hd U R z_rep ρ D]
    simp only [hfilt]
    have h1 : (∑ i : Fin m, ∑ j : Fin m, if i = j then 0 else chordK d hd U R (z_rep i) (z_rep j)) =
        ∑ u ∈ S, ∑ v ∈ S, if u = v then 0 else chordK d hd U R u v := by
      have hinner : ∀ i : Fin m,
          (∑ j : Fin m, if i = j then 0 else chordK d hd U R (z_rep i) (z_rep j)) =
          ∑ v ∈ S, if z_rep i = v then 0 else chordK d hd U R (z_rep i) v := fun i => by
        have hrw : ∀ j : Fin m, (if i = j then (0 : ℝ) else chordK d hd U R (z_rep i) (z_rep j)) =
            if z_rep i = z_rep j then 0 else chordK d hd U R (z_rep i) (z_rep j) := fun j => by
          by_cases hij : i = j
          · subst hij; simp
          · have hne : z_rep i ≠ z_rep j := fun h => hij (hz_inj h)
            simp only [hij, hne, ite_false]
        simp_rw [hrw]
        exact hsum_f (fun v => if z_rep i = v then 0 else chordK d hd U R (z_rep i) v)
      simp_rw [hinner]
      exact hsum_f (fun u => ∑ v ∈ S, if u = v then 0 else chordK d hd U R u v)
    have h2 : (∑ i : Fin m, ∫ v in D, chordK d hd U R (z_rep i) v ∂volume) =
        ∑ u ∈ S, ∫ v in D, chordK d hd U R u v ∂volume :=
      hsum_f (fun u => ∫ v in D, chordK d hd U R u v ∂volume)
    rw [h1, h2]
  · unfold eucSigned
    simp only [hfilt]
    rw [hsum_f P]

/-- Combinatorial averaging of off-diagonal pair sums over `k`-element subsets (`2 ≤ k ≤ n`):
there exists `R_del ⊆ F` of size `k` whose internal pair sum is at most `k(k-1)/(n(n-1))`
times the full pair sum of `F`. -/
private lemma exists_subset_pair_sum_le {α : Type*} [DecidableEq α] (F : Finset α)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ F.card) (K : α → α → ℝ) :
    ∃ R_del ∈ F.powersetCard k,
      (∑ a ∈ R_del, ∑ b ∈ R_del, if a = b then 0 else K a b) ≤
        ((k : ℝ) * ((k : ℝ) - 1)) / ((F.card : ℝ) * ((F.card : ℝ) - 1)) *
          (∑ a ∈ F, ∑ b ∈ F, if a = b then 0 else K a b) := by
  classical
  set n := F.card
  have hn2 : 2 ≤ n := hk2.trans hkn
  have hcho_pos : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hcount_pair : ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
      ((F.powersetCard k).filter (fun R => a ∈ R ∧ b ∈ R)).card = (n - 2).choose (k - 2) := fun a ha b hb hab => by
    have hcard_er : ((F.erase a).erase b).card = n - 2 := by
      have hb' : b ∈ F.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]; omega
    rw [← hcard_er, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun R _ => (R.erase a).erase b) ?_ ?_ ?_
    · intro R hR
      obtain ⟨hR_pc, haR, hbR⟩ := Finset.mem_filter.mp hR
      obtain ⟨hRF, hRk⟩ := Finset.mem_powersetCard.mp hR_pc
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hx' := (Finset.mem_erase.mp hx).2
        have hxa : x ≠ a := (Finset.mem_erase.mp hx').1
        exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hRF (Finset.mem_erase.mp hx').2⟩⟩
      · have hbR' : b ∈ R.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbR⟩
        rw [Finset.card_erase_of_mem hbR', Finset.card_erase_of_mem haR, hRk]; omega
    · intro R₁ hR₁ R₂ hR₂ heq
      obtain ⟨_, ha₁, hb₁⟩ := Finset.mem_filter.mp hR₁
      obtain ⟨_, ha₂, hb₂⟩ := Finset.mem_filter.mp hR₂
      have h1 : insert b ((R₁.erase a).erase b) = R₁.erase a :=
        Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hb₁⟩)
      have h2 : insert b ((R₂.erase a).erase b) = R₂.erase a :=
        Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hb₂⟩)
      have her : R₁.erase a = R₂.erase a := by rw [← h1, ← h2, heq]
      rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, her]
    · intro T hT
      obtain ⟨hTF, hTk⟩ := Finset.mem_powersetCard.mp hT
      have haT : a ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hTF h)).2).1 rfl
      have hbT : b ∉ T := fun h => (Finset.mem_erase.mp (hTF h)).1 rfl
      refine ⟨insert a (insert b T), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
          Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact ha
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact hb
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hTF hx2))
      · have ha_ib : a ∉ insert b T := fun h => by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hab h1
          · exact haT h2
        rw [Finset.card_insert_of_notMem ha_ib, Finset.card_insert_of_notMem hbT, hTk]; omega
      · have ha_ib : a ∉ insert b T := fun h => by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hab h1
          · exact haT h2
        rw [Finset.erase_insert ha_ib, Finset.erase_insert hbT]
  have hsum_id : (∑ R ∈ F.powersetCard k, ∑ a ∈ R, ∑ b ∈ R, if a = b then 0 else K a b) =
      ((n - 2).choose (k - 2) : ℝ) * ∑ a ∈ F, ∑ b ∈ F, if a = b then 0 else K a b := by
    have hstep1 : ∀ R ∈ F.powersetCard k,
        (∑ a ∈ R, ∑ b ∈ R, if a = b then 0 else K a b) =
        ∑ a ∈ F, ∑ b ∈ F, if a ∈ R ∧ b ∈ R then (if a = b then 0 else K a b) else 0 := fun R hR => by
      have hRF : R ⊆ F := (Finset.mem_powersetCard.mp hR).1
      rw [← Finset.sum_subset hRF (fun a _ haR => by
        refine Finset.sum_eq_zero fun b _ => by simp only [haR, false_and, ite_false])]
      refine Finset.sum_congr rfl fun a haR => ?_
      rw [← Finset.sum_subset hRF (fun b _ hbR => by simp only [hbR, and_false, ite_false])]
      refine Finset.sum_congr rfl fun b hbR => by simp only [haR, hbR, and_self, ite_true]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := F.powersetCard k) (t := F)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ite_false]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount_pair a ha b hb hab]
  have hcho_rel : ((n - 2).choose (k - 2) : ℝ) / (n.choose k : ℝ) =
      ((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have hnat1 : n * (n - 1).choose (k - 1) = k * n.choose k := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ k), mul_comm (n.choose k) k] at h
      exact h
    have hnat2 : (n - 1) * (n - 2).choose (k - 2) = (k - 1) * (n - 1).choose (k - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
      rw [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega, mul_comm ((n - 1).choose (k - 1)) (k - 1)] at h
      exact h
    have hnat : n * (n - 1) * (n - 2).choose (k - 2) = k * (k - 1) * n.choose k := by
      calc n * (n - 1) * (n - 2).choose (k - 2)
          = n * ((n - 1) * (n - 2).choose (k - 2)) := by ring
        _ = n * ((k - 1) * (n - 1).choose (k - 1)) := by rw [hnat2]
        _ = (k - 1) * (n * (n - 1).choose (k - 1)) := by ring
        _ = (k - 1) * (k * n.choose k) := by rw [hnat1]
        _ = k * (k - 1) * n.choose k := by ring
    have hreal : (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).choose (k - 2) : ℝ) =
        (k : ℝ) * ((k : ℝ) - 1) * (n.choose k : ℝ) := by
      have hcast : ((n * (n - 1) * (n - 2).choose (k - 2) : ℕ) : ℝ) =
          ((k * (k - 1) * n.choose k : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ k)] at hcast
      exact hcast
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    rw [div_eq_div_iff hcho_pos.ne' (mul_pos hn_pos hn1_pos).ne']
    linarith only [hreal]
  have hne : (F.powersetCard k).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_powersetCard]; exact Nat.choose_pos hkn)
  let avg : ℝ := ((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) *
      (∑ a ∈ F, ∑ b ∈ F, if a = b then 0 else K a b)
  have hsum_le : (∑ R ∈ F.powersetCard k, ∑ a ∈ R, ∑ b ∈ R, if a = b then 0 else K a b) ≤
      ∑ _R ∈ F.powersetCard k, avg := by
    rw [hsum_id, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    dsimp only [avg]
    rw [← hcho_rel]
    have hmul : (n.choose k : ℝ) * (((n - 2).choose (k - 2) : ℝ) / (n.choose k : ℝ)) =
        ((n - 2).choose (k - 2) : ℝ) := mul_div_cancel₀ _ hcho_pos.ne'
    rw [← mul_assoc, hmul]
  exact Finset.exists_le_of_sum_le hne hsum_le

/-! ### Section 2: Cardinality Repair (Deletion `m < n` and Greedy Insertion `n < m`) -/

/-- Deletion repair (`m < n`): removes `k = n - m` points from `F_Z` using combinatorial averaging
on the positive pair term and pointwise bounds on `Φ_pt`, `Q`, and `P`. -/
private lemma repair_delete_exists {d M_Z m : ℕ} (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R ρ : ℝ} (hρ : 0 < ρ) (pts_Z : Fin M_Z → Ed d) (D : Set (Ed d)) (P : Ed d → ℝ)
    (hZ_inj : ∀ a b : Fin M_Z, pts_Z a ∈ D → pts_Z b ∈ D → a ≠ b → pts_Z a ≠ pts_Z b)
    {M_Φ M_Q M_P : ℝ} (hMΦ : 0 ≤ M_Φ) (hMQ : 0 ≤ M_Q) (_hMP : 0 ≤ M_P)
    (hΦ_pt : letI := Classical.decPred (fun q : Fin M_Z => pts_Z q ∈ D)
      let F := Finset.univ.filter (fun q : Fin M_Z => pts_Z q ∈ D)
      ∀ a ∈ F,
        |(∑ b ∈ F, if a = b then 0 else chordK d hd U R (pts_Z a) (pts_Z b)) -
          ρ * ∫ v in D, chordK d hd U R (pts_Z a) v ∂volume| ≤ M_Φ)
    (hQ_bd : ∀ u ∈ D, (∫ v in D, chordK d hd U R u v ∂volume) ≤ M_Q)
    (hP_lb : ∀ u ∈ D, -M_P ≤ P u)
    (hlt : m < (letI := Classical.decPred (fun q : Fin M_Z => pts_Z q ∈ D);
      (Finset.univ.filter (fun q : Fin M_Z => pts_Z q ∈ D)).card)) :
    letI := Classical.decPred (fun q : Fin M_Z => pts_Z q ∈ D)
    let n := (Finset.univ.filter (fun q : Fin M_Z => pts_Z q ∈ D)).card
    let k := n - m
    ∃ (z_rep : Fin m → Ed d), Function.Injective z_rep ∧ (∀ i : Fin m, z_rep i ∈ D) ∧
      E_box_chord d hd U R m z_rep ρ D + 2 * eucSigned d m z_rep ρ D P ≤
        E_box_chord d hd U R M_Z pts_Z ρ D + 2 * eucSigned d M_Z pts_Z ρ D P +
          2 * (k : ℝ) * (M_Φ + M_P) + ((k : ℝ) ^ 2 / (n : ℝ)) * (M_Φ + ρ * M_Q) := by
  classical
  set F := Finset.univ.filter (fun q : Fin M_Z => pts_Z q ∈ D)
  set n := F.card
  set k := n - m
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := Nat.sub_le n m
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let K : Ed d → Ed d → ℝ := chordK d hd U R
  let Q : Ed d → ℝ := fun u => ∫ v in D, K u v ∂volume
  have hpair_F_le : (∑ a ∈ F, ∑ b ∈ F, if a = b then 0 else K (pts_Z a) (pts_Z b)) ≤
      (n : ℝ) * (M_Φ + ρ * M_Q) := by
    calc (∑ a ∈ F, ∑ b ∈ F, if a = b then 0 else K (pts_Z a) (pts_Z b))
        ≤ ∑ _a ∈ F, (M_Φ + ρ * M_Q) := Finset.sum_le_sum fun a ha => by
          have haD : pts_Z a ∈ D := (Finset.mem_filter.mp ha).2
          have h1 := (abs_le.mp (hΦ_pt a ha)).2
          have h2 : ρ * Q (pts_Z a) ≤ ρ * M_Q := mul_le_mul_of_nonneg_left (hQ_bd _ haD) hρ.le
          linarith only [h1, h2]
      _ = (n : ℝ) * (M_Φ + ρ * M_Q) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Choose `R_del ⊆ F` of size `k` with controlled internal pair sum
  have hR_ex : ∃ R_del ∈ F.powersetCard k,
      (∑ a ∈ R_del, ∑ b ∈ R_del, if a = b then 0 else K (pts_Z a) (pts_Z b)) ≤
        ((k : ℝ) ^ 2 / (n : ℝ)) * (M_Φ + ρ * M_Q) := by
    by_cases hk2 : 2 ≤ k
    · obtain ⟨R_del, hR_mem, hR_le⟩ :=
        exists_subset_pair_sum_le F hk2 hkn (fun a b => K (pts_Z a) (pts_Z b))
      refine ⟨R_del, hR_mem, hR_le.trans ?_⟩
      have hn2 : 2 ≤ n := hk2.trans hkn
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith only [h2n]
      have hk_le_n : (k : ℝ) ≤ n := by exact_mod_cast hkn
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith only [h1k]
      have hrat_le : ((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) * (n : ℝ) ≤ (k : ℝ) ^ 2 / (n : ℝ) := by
        have h1 : ((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) * (n : ℝ) =
            (k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) - 1) := by field_simp [hn_pos.ne', hn1_pos.ne']
        rw [h1, div_le_div_iff₀ hn1_pos hn_pos]
        nlinarith [hk_le_n, hk_nn]
      calc ((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) *
              (∑ a ∈ F, ∑ b ∈ F, if a = b then 0 else K (pts_Z a) (pts_Z b))
          ≤ ((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) * ((n : ℝ) * (M_Φ + ρ * M_Q)) :=
            mul_le_mul_of_nonneg_left hpair_F_le (div_nonneg (mul_nonneg hk_nn hk1_nn) (mul_nonneg hn_pos.le hn1_pos.le))
        _ = (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) * (n : ℝ)) * (M_Φ + ρ * M_Q) := by ring
        _ ≤ ((k : ℝ) ^ 2 / (n : ℝ)) * (M_Φ + ρ * M_Q) :=
            mul_le_mul_of_nonneg_right hrat_le (add_nonneg hMΦ (mul_nonneg hρ.le hMQ))
    · have hk_eq1 : k = 1 := by omega
      have hne : (F.powersetCard k).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_powersetCard]; exact Nat.choose_pos hkn)
      obtain ⟨R_del, hR_mem⟩ := hne
      refine ⟨R_del, hR_mem, ?_⟩
      have hcard1 : R_del.card = 1 := by rw [(Finset.mem_powersetCard.mp hR_mem).2, hk_eq1]
      obtain ⟨a0, rfl⟩ := Finset.card_eq_one.mp hcard1
      simp only [Finset.sum_singleton, ite_true]
      exact mul_nonneg (div_nonneg (sq_nonneg _) hn_pos.le) (add_nonneg hMΦ (mul_nonneg hρ.le hMQ))
  obtain ⟨R_del, hR_mem, hR_pair_le⟩ := hR_ex
  obtain ⟨hRF, hRcard⟩ := Finset.mem_powersetCard.mp hR_mem
  let S_idx : Finset (Fin M_Z) := F \ R_del
  have hS_card : S_idx.card = m := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRF, hRcard]; omega
  let S_pts : Finset (Ed d) := S_idx.image pts_Z
  have hS_inj : Set.InjOn pts_Z (S_idx : Set (Fin M_Z)) := fun a ha b hb heq => by
    by_contra hne
    have haD : pts_Z a ∈ D := (Finset.mem_filter.mp (Finset.sdiff_subset ha)).2
    have hbD : pts_Z b ∈ D := (Finset.mem_filter.mp (Finset.sdiff_subset hb)).2
    exact hZ_inj a b haD hbD hne heq
  have hSpts_card : S_pts.card = m := by rw [Finset.card_image_of_injOn hS_inj, hS_card]
  have hSpts_D : ∀ u ∈ S_pts, u ∈ D := fun u hu => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp (Finset.sdiff_subset ha)).2
  obtain ⟨z_rep, hz_inj, hz_mem, hE_rep, hL_rep⟩ :=
    finset_to_tuple_energies hd U R ρ D S_pts hSpts_D hSpts_card P
  -- Rewrite sums over `S_pts` back to `S_idx`
  have hsum_img : ∀ g : Ed d → ℝ, (∑ u ∈ S_pts, g u) = ∑ a ∈ S_idx, g (pts_Z a) := fun g =>
    Finset.sum_image hS_inj
  have hpair_img : (∑ u ∈ S_pts, ∑ v ∈ S_pts, if u = v then 0 else K u v) =
      ∑ a ∈ S_idx, ∑ b ∈ S_idx, if a = b then 0 else K (pts_Z a) (pts_Z b) := by
    rw [hsum_img]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hsum_img]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hab : a = b
    · subst hab; simp
    · have hne : pts_Z a ≠ pts_Z b := fun h => hab (hS_inj ha hb h)
      simp only [hab, hne, ite_false]
  -- Exact algebraic split `F = S_idx ⊔ R_del`
  have hdisj : Disjoint S_idx R_del := Finset.sdiff_disjoint
  have hunion : S_idx ∪ R_del = F := Finset.sdiff_union_of_subset hRF
  have hsum_split : ∀ g : Fin M_Z → ℝ, (∑ a ∈ S_idx, g a) - (∑ a ∈ F, g a) = -(∑ a ∈ R_del, g a) := fun g => by
    rw [← hunion, Finset.sum_union hdisj]; ring
  have hpair_split :
      (∑ a ∈ S_idx, ∑ b ∈ S_idx, if a = b then 0 else K (pts_Z a) (pts_Z b)) -
      (∑ a ∈ F, ∑ b ∈ F, if a = b then 0 else K (pts_Z a) (pts_Z b)) =
      -2 * (∑ a ∈ R_del, ∑ b ∈ F, if a = b then 0 else K (pts_Z a) (pts_Z b)) +
        (∑ a ∈ R_del, ∑ b ∈ R_del, if a = b then 0 else K (pts_Z a) (pts_Z b)) := by
    have hsplit_inner : ∀ a : Fin M_Z,
        (∑ b ∈ F, if a = b then 0 else K (pts_Z a) (pts_Z b)) =
        (∑ b ∈ S_idx, if a = b then 0 else K (pts_Z a) (pts_Z b)) +
        (∑ b ∈ R_del, if a = b then 0 else K (pts_Z a) (pts_Z b)) := fun a => by
      rw [← hunion, Finset.sum_union hdisj]
    have hF_expand : (∑ a ∈ F, ∑ b ∈ F, if a = b then 0 else K (pts_Z a) (pts_Z b)) =
        (∑ a ∈ S_idx, ∑ b ∈ S_idx, if a = b then 0 else K (pts_Z a) (pts_Z b)) +
        (∑ a ∈ S_idx, ∑ b ∈ R_del, if a = b then 0 else K (pts_Z a) (pts_Z b)) +
        (∑ a ∈ R_del, ∑ b ∈ S_idx, if a = b then 0 else K (pts_Z a) (pts_Z b)) +
        (∑ a ∈ R_del, ∑ b ∈ R_del, if a = b then 0 else K (pts_Z a) (pts_Z b)) := by
      rw [Finset.sum_congr rfl fun a _ => hsplit_inner a, Finset.sum_add_distrib,
        ← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]; ring
    have hcross_symm : (∑ a ∈ S_idx, ∑ b ∈ R_del, if a = b then 0 else K (pts_Z a) (pts_Z b)) =
        ∑ a ∈ R_del, ∑ b ∈ S_idx, if a = b then 0 else K (pts_Z a) (pts_Z b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      by_cases hab : a = b
      · subst hab; simp
      · have hne : b ≠ a := Ne.symm hab
        simp only [hab, hne, ite_false]; exact chordK_symm d hd U R _ _
    have hRF_sum : (∑ a ∈ R_del, ∑ b ∈ F, if a = b then 0 else K (pts_Z a) (pts_Z b)) =
        (∑ a ∈ R_del, ∑ b ∈ S_idx, if a = b then 0 else K (pts_Z a) (pts_Z b)) +
        (∑ a ∈ R_del, ∑ b ∈ R_del, if a = b then 0 else K (pts_Z a) (pts_Z b)) := by
      simp_rw [hsplit_inner, Finset.sum_add_distrib]
    linarith only [hF_expand, hcross_symm, hRF_sum]
  refine ⟨z_rep, hz_inj, hz_mem, ?_⟩
  rw [hE_rep, hL_rep, hpair_img, hsum_img Q, hsum_img P, E_box_chord_eq_symm_form hd U R pts_Z ρ D]
  have hLZ_eq : eucSigned d M_Z pts_Z ρ D P = (∑ a ∈ F, P (pts_Z a)) - ρ * ∫ u in D, P u ∂volume := by
    unfold eucSigned; rfl
  rw [hLZ_eq]
  have hQ_diff := hsum_split (fun a => Q (pts_Z a))
  have hP_diff := hsum_split (fun a => P (pts_Z a))
  have hΦ_sum_le : -(∑ a ∈ R_del, ((∑ b ∈ F, if a = b then 0 else K (pts_Z a) (pts_Z b)) - ρ * Q (pts_Z a))) ≤
      (k : ℝ) * M_Φ := by
    rw [← Finset.sum_neg_distrib]
    calc ∑ a ∈ R_del, -((∑ b ∈ F, if a = b then 0 else K (pts_Z a) (pts_Z b)) - ρ * Q (pts_Z a))
        ≤ ∑ _a ∈ R_del, M_Φ := Finset.sum_le_sum fun a ha => by
          have h1 := (abs_le.mp (hΦ_pt a (hRF ha))).1; linarith only [h1]
      _ = (k : ℝ) * M_Φ := by rw [Finset.sum_const, hRcard, nsmul_eq_mul]
  have hP_sum_le : -(∑ a ∈ R_del, P (pts_Z a)) ≤ (k : ℝ) * M_P := by
    rw [← Finset.sum_neg_distrib]
    calc ∑ a ∈ R_del, -P (pts_Z a)
        ≤ ∑ _a ∈ R_del, M_P := Finset.sum_le_sum fun a ha => by
          have haD : pts_Z a ∈ D := (Finset.mem_filter.mp (hRF ha)).2
          linarith only [hP_lb _ haD]
      _ = (k : ℝ) * M_P := by rw [Finset.sum_const, hRcard, nsmul_eq_mul]
  have hdiff_id :
      ((∑ a ∈ S_idx, ∑ b ∈ S_idx, if a = b then 0 else K (pts_Z a) (pts_Z b)) - 2 * ρ * ∑ a ∈ S_idx, Q (pts_Z a) +
          ρ ^ 2 * ∫ u in D, ∫ v in D, K u v ∂volume) +
        2 * ((∑ a ∈ S_idx, P (pts_Z a)) - ρ * ∫ u in D, P u ∂volume) -
      (((∑ a ∈ F, ∑ b ∈ F, if a = b then 0 else K (pts_Z a) (pts_Z b)) - 2 * ρ * ∑ a ∈ F, Q (pts_Z a) +
          ρ ^ 2 * ∫ u in D, ∫ v in D, K u v ∂volume) +
        2 * ((∑ a ∈ F, P (pts_Z a)) - ρ * ∫ u in D, P u ∂volume)) =
      2 * (-(∑ a ∈ R_del, ((∑ b ∈ F, if a = b then 0 else K (pts_Z a) (pts_Z b)) - ρ * Q (pts_Z a)))) +
      2 * (-(∑ a ∈ R_del, P (pts_Z a))) +
      (∑ a ∈ R_del, ∑ b ∈ R_del, if a = b then 0 else K (pts_Z a) (pts_Z b)) := by
    have hlin : (∑ a ∈ R_del, ((∑ b ∈ F, if a = b then 0 else K (pts_Z a) (pts_Z b)) - ρ * Q (pts_Z a))) =
        (∑ a ∈ R_del, ∑ b ∈ F, if a = b then 0 else K (pts_Z a) (pts_Z b)) - ρ * ∑ a ∈ R_del, Q (pts_Z a) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hQ_mul : 2 * ρ * (∑ a ∈ S_idx, Q (pts_Z a)) - 2 * ρ * (∑ a ∈ F, Q (pts_Z a)) =
        -2 * ρ * (∑ a ∈ R_del, Q (pts_Z a)) := by
      calc 2 * ρ * (∑ a ∈ S_idx, Q (pts_Z a)) - 2 * ρ * (∑ a ∈ F, Q (pts_Z a))
          = 2 * ρ * ((∑ a ∈ S_idx, Q (pts_Z a)) - (∑ a ∈ F, Q (pts_Z a))) := by ring
        _ = 2 * ρ * (-(∑ a ∈ R_del, Q (pts_Z a))) := by rw [hQ_diff]
        _ = -2 * ρ * (∑ a ∈ R_del, Q (pts_Z a)) := by ring
    linarith only [hpair_split, hQ_mul, hP_diff, hlin]
  linarith only [hdiff_id, hΦ_sum_le, hP_sum_le, hR_pair_le]

/-- Greedy insertion repair (`n < m`): sequentially inserts `k = m - n` points inside `D`
using `exists_mem_sdiff_le_avg` on `Φ_cont + ∑_{w ∈ T_j} K(·, w) + P`. -/
private lemma repair_insert_exists {d M_Z m : ℕ} (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R ρ W : ℝ} (hW : 0 < W) (z_D : Ed d) (pts_Z : Fin M_Z → Ed d) (P : Ed d → ℝ)
    (hZ_inj : ∀ a b : Fin M_Z, pts_Z a ∈ boxSet d z_D W → pts_Z b ∈ boxSet d z_D W → a ≠ b → pts_Z a ≠ pts_Z b)
    {M_Φ M_Q M_P : ℝ}
    (hΦ_int : letI := Classical.decPred (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W)
      let F := Finset.univ.filter (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W)
      IntegrableOn (fun u => (∑ q ∈ F, chordK d hd U R u (pts_Z q)) -
        ρ * ∫ v in boxSet d z_D W, chordK d hd U R u v ∂volume) (boxSet d z_D W) volume)
    (hΦ_L1 : letI := Classical.decPred (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W)
      let F := Finset.univ.filter (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W)
      (∫ u in boxSet d z_D W, |(∑ q ∈ F, chordK d hd U R u (pts_Z q)) -
        ρ * ∫ v in boxSet d z_D W, chordK d hd U R u v ∂volume| ∂volume) ≤ M_Φ * W ^ d)
    (hQ_int : ∀ u ∈ boxSet d z_D W,
      IntegrableOn (fun v => chordK d hd U R u v) (boxSet d z_D W) volume ∧
      (∫ v in boxSet d z_D W, chordK d hd U R u v ∂volume) ≤ M_Q)
    (hP_int : IntegrableOn P (boxSet d z_D W) volume)
    (hP_L1 : (∫ u in boxSet d z_D W, |P u| ∂volume) ≤ M_P * W ^ d)
    (hgt : (letI := Classical.decPred (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W);
      (Finset.univ.filter (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W)).card) < m) :
    letI := Classical.decPred (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W)
    let D := boxSet d z_D W
    let n := (Finset.univ.filter (fun q : Fin M_Z => pts_Z q ∈ D)).card
    let k := m - n
    ∃ (z_rep : Fin m → Ed d), Function.Injective z_rep ∧ (∀ i : Fin m, z_rep i ∈ D) ∧
      E_box_chord d hd U R m z_rep ρ D + 2 * eucSigned d m z_rep ρ D P ≤
        E_box_chord d hd U R M_Z pts_Z ρ D + 2 * eucSigned d M_Z pts_Z ρ D P +
          2 * (k : ℝ) * (M_Φ + M_P) + 2 * (k : ℝ) ^ 2 * (W ^ (-(d : ℝ)) * M_Q) := by
  classical
  set D := boxSet d z_D W
  set F := Finset.univ.filter (fun q : Fin M_Z => pts_Z q ∈ D)
  set n := F.card
  set k := m - n
  have hDm : MeasurableSet D := measurableSet_boxSet d z_D W
  let K : Ed d → Ed d → ℝ := chordK d hd U R
  let Q : Ed d → ℝ := fun u => ∫ v in D, K u v ∂volume
  let Φ_cont : Ed d → ℝ := fun u => (∑ q ∈ F, K u (pts_Z q)) - ρ * Q u
  let S0 : Finset (Ed d) := F.image pts_Z
  have hS0_inj : Set.InjOn pts_Z (F : Set (Fin M_Z)) := fun a ha b hb heq => by
    by_contra hne
    exact hZ_inj a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hne heq
  have hS0_card : S0.card = n := Finset.card_image_of_injOn hS0_inj
  have hS0_D : ∀ u ∈ S0, u ∈ D := fun u hu => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu; exact (Finset.mem_filter.mp ha).2
  have hΦ_eq_S0 : ∀ u : Ed d, Φ_cont u = (∑ w ∈ S0, K u w) - ρ * Q u := fun u => by
    dsimp only [Φ_cont]; rw [Finset.sum_image hS0_inj]
  -- Define functional `J(T)` for any `T : Finset (Ed d)`
  let J : Finset (Ed d) → ℝ := fun T =>
    ((∑ u ∈ T, ∑ v ∈ T, if u = v then 0 else K u v) - 2 * ρ * (∑ u ∈ T, Q u) +
      ρ ^ 2 * ∫ u in D, ∫ v in D, K u v ∂volume) +
    2 * ((∑ u ∈ T, P u) - ρ * ∫ u in D, P u ∂volume)
  -- Inductive greedy insertion of `j` new points disjoint from `S0`
  have hstep : ∀ j : ℕ,
      ∃ T_add : Finset (Ed d), Disjoint S0 T_add ∧ T_add.card = j ∧ (∀ w ∈ T_add, w ∈ D) ∧
        J (S0 ∪ T_add) ≤ J S0 + 2 * (j : ℝ) * (M_Φ + M_P) + 2 * (j : ℝ) ^ 2 * (W ^ (-(d : ℝ)) * M_Q) := by
    intro j
    induction j with
    | zero =>
      exact ⟨∅, Finset.disjoint_empty_right S0, Finset.card_empty, fun _ h => False.elim (Finset.notMem_empty _ h),
        by simp⟩
    | succ j ih =>
      obtain ⟨T_add, hdisj, hTcard, hTD, hJ_ih⟩ := ih
      let G : Ed d → ℝ := fun u => Φ_cont u + (∑ w ∈ T_add, K u w) + P u
      have hK_int : ∀ w ∈ T_add, IntegrableOn (fun u => K u w) D volume := fun w hw => by
        have hsym : (fun u => K u w) = fun u => K w u := funext fun u => chordK_symm d hd U R u w
        rw [hsym]; exact (hQ_int w (hTD w hw)).1
      have hsumK_int : IntegrableOn (fun u => ∑ w ∈ T_add, K u w) D volume :=
        integrable_finsetSum T_add hK_int
      have hG_int : IntegrableOn G D volume := (hΦ_int.add hsumK_int).add hP_int
      obtain ⟨u0, hu0D, hu0_not, hu0_le⟩ := exists_mem_sdiff_le_avg hd z_D hW (S0 ∪ T_add) hG_int
      have hu0_notS0 : u0 ∉ S0 := fun h => hu0_not (Finset.mem_union_left T_add h)
      have hu0_notT : u0 ∉ T_add := fun h => hu0_not (Finset.mem_union_right S0 h)
      have hG_avg_le : W ^ (-(d : ℝ)) * ∫ u in D, G u ∂volume ≤
          (M_Φ + M_P) + (j : ℝ) * (W ^ (-(d : ℝ)) * M_Q) := by
        have h1 : ∫ u in D, Φ_cont u ∂volume ≤ M_Φ * W ^ d :=
          (setIntegral_mono_on hΦ_int hΦ_int.abs hDm fun u _ => le_abs_self _).trans hΦ_L1
        have h2 : ∫ u in D, (∑ w ∈ T_add, K u w) ∂volume ≤ (j : ℝ) * M_Q := by
          rw [integral_finsetSum T_add hK_int]
          calc ∑ w ∈ T_add, ∫ u in D, K u w ∂volume
              ≤ ∑ _w ∈ T_add, M_Q := Finset.sum_le_sum fun w hw => by
                have hsym : (fun u => K u w) = fun u => K w u := funext fun u => chordK_symm d hd U R u w
                rw [hsym]; exact (hQ_int w (hTD w hw)).2
            _ = (j : ℝ) * M_Q := by rw [Finset.sum_const, hTcard, nsmul_eq_mul]
        have h3 : ∫ u in D, P u ∂volume ≤ M_P * W ^ d :=
          (setIntegral_mono_on hP_int hP_int.abs hDm fun u _ => le_abs_self _).trans hP_L1
        have hG_split : ∫ u in D, G u ∂volume =
            (∫ u in D, Φ_cont u ∂volume) + (∫ u in D, (∑ w ∈ T_add, K u w) ∂volume) + ∫ u in D, P u ∂volume := by
          have ha1 := integral_add (hΦ_int.add hsumK_int) hP_int
          have ha2 := integral_add hΦ_int hsumK_int
          calc (∫ u in D, G u ∂volume)
              = (∫ u in D, (Φ_cont + fun v => ∑ w ∈ T_add, K v w) u ∂volume) + ∫ u in D, P u ∂volume := ha1
            _ = ((∫ u in D, Φ_cont u ∂volume) + ∫ u in D, (∑ w ∈ T_add, K u w) ∂volume) + ∫ u in D, P u ∂volume :=
                congrArg (· + ∫ u in D, P u ∂volume) ha2
        rw [hG_split]
        have hWd_cancel : W ^ (-(d : ℝ)) * W ^ d = 1 := by
          rw [Real.rpow_neg hW.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hW d).ne']
        have hsum_le : (∫ u in D, Φ_cont u ∂volume) + (∫ u in D, (∑ w ∈ T_add, K u w) ∂volume) +
            (∫ u in D, P u ∂volume) ≤ (M_Φ + M_P) * W ^ d + (j : ℝ) * M_Q := by linarith only [h1, h2, h3]
        calc W ^ (-(d : ℝ)) * ((∫ u in D, Φ_cont u ∂volume) + (∫ u in D, (∑ w ∈ T_add, K u w) ∂volume) +
                ∫ u in D, P u ∂volume)
            ≤ W ^ (-(d : ℝ)) * ((M_Φ + M_P) * W ^ d + (j : ℝ) * M_Q) :=
              mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hW.le _)
          _ = (M_Φ + M_P) * (W ^ (-(d : ℝ)) * W ^ d) + (j : ℝ) * (W ^ (-(d : ℝ)) * M_Q) := by ring
          _ = (M_Φ + M_P) + (j : ℝ) * (W ^ (-(d : ℝ)) * M_Q) := by rw [hWd_cancel, mul_one]
      have hGu0_le : G u0 ≤ (M_Φ + M_P) + (j : ℝ) * (W ^ (-(d : ℝ)) * M_Q) := hu0_le.trans hG_avg_le
      -- Exact 1-point insertion identity: `J(insert u0 U_cur) - J(U_cur) = 2 * G u0`
      let U_cur : Finset (Ed d) := S0 ∪ T_add
      have hJ_ins : J (insert u0 U_cur) = J U_cur + 2 * G u0 := by
        have hpair_ins :
            (∑ u ∈ insert u0 U_cur, ∑ v ∈ insert u0 U_cur, if u = v then 0 else K u v) =
            (∑ u ∈ U_cur, ∑ v ∈ U_cur, if u = v then 0 else K u v) + 2 * ∑ w ∈ U_cur, K u0 w := by
          rw [Finset.sum_insert hu0_not, Finset.sum_insert hu0_not]; simp only [ite_true, zero_add]
          have h1 : (∑ v ∈ U_cur, if u0 = v then 0 else K u0 v) = ∑ v ∈ U_cur, K u0 v :=
            Finset.sum_congr rfl fun v hv => by
              have hne : u0 ≠ v := fun h => hu0_not (h ▸ hv)
              simp only [hne, ite_false]
          have h2 : (∑ u ∈ U_cur, ∑ v ∈ insert u0 U_cur, if u = v then 0 else K u v) =
              (∑ u ∈ U_cur, K u0 u) + ∑ u ∈ U_cur, ∑ v ∈ U_cur, if u = v then 0 else K u v := by
            have hstep_u : ∀ u ∈ U_cur,
                (∑ v ∈ insert u0 U_cur, if u = v then 0 else K u v) =
                K u0 u + ∑ v ∈ U_cur, if u = v then 0 else K u v := fun u hu => by
              rw [Finset.sum_insert hu0_not]
              have hne : u ≠ u0 := fun h => hu0_not (h ▸ hu)
              simp only [hne, ite_false]
              have hsym : K u u0 = K u0 u := chordK_symm d hd U R u u0
              rw [hsym]
            rw [Finset.sum_congr rfl hstep_u, Finset.sum_add_distrib]
          rw [h1, h2]; ring
        have hQ_ins : (∑ u ∈ insert u0 U_cur, Q u) = Q u0 + ∑ u ∈ U_cur, Q u := Finset.sum_insert hu0_not
        have hP_ins : (∑ u ∈ insert u0 U_cur, P u) = P u0 + ∑ u ∈ U_cur, P u := Finset.sum_insert hu0_not
        have hU_sum : (∑ w ∈ U_cur, K u0 w) = (∑ w ∈ S0, K u0 w) + ∑ w ∈ T_add, K u0 w :=
          Finset.sum_union hdisj
        have hG_eq : G u0 = (∑ w ∈ U_cur, K u0 w) - ρ * Q u0 + P u0 := by
          dsimp only [G]; rw [hΦ_eq_S0 u0, hU_sum]; ring
        dsimp only [J]
        rw [hpair_ins, hQ_ins, hP_ins, hG_eq]; ring
      have hMQ_nn : 0 ≤ W ^ (-(d : ℝ)) * M_Q := by
        have hq0 := (hQ_int u0 hu0D).2
        have hq_nn : 0 ≤ Q u0 := setIntegral_nonneg hDm fun v _ => chordK_nonneg d hd U R u0 v
        exact mul_nonneg (Real.rpow_nonneg hW.le _) (hq_nn.trans hq0)
      have hJ_step : J (S0 ∪ insert u0 T_add) ≤
          J S0 + 2 * ((j + 1 : ℕ) : ℝ) * (M_Φ + M_P) +
            2 * ((j + 1 : ℕ) : ℝ) ^ 2 * (W ^ (-(d : ℝ)) * M_Q) := by
        have hu_eq : S0 ∪ insert u0 T_add = insert u0 U_cur := by ext x; simp [U_cur]
        rw [hu_eq, hJ_ins]
        have hsq_inc : 2 * (j : ℝ) ^ 2 + 2 * (j : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
        have hmul_inc : (2 * (j : ℝ) ^ 2 + 2 * (j : ℝ)) * (W ^ (-(d : ℝ)) * M_Q) ≤
            2 * ((j + 1 : ℕ) : ℝ) ^ 2 * (W ^ (-(d : ℝ)) * M_Q) :=
          mul_le_mul_of_nonneg_right hsq_inc hMQ_nn
        have hj_cast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
        have hlin_inc : 2 * (j : ℝ) * (M_Φ + M_P) + 2 * (M_Φ + M_P) =
            2 * ((j + 1 : ℕ) : ℝ) * (M_Φ + M_P) := by rw [hj_cast]; ring
        have hquad_dist : 2 * (j : ℝ) ^ 2 * (W ^ (-(d : ℝ)) * M_Q) + 2 * ((j : ℝ) * (W ^ (-(d : ℝ)) * M_Q)) =
            (2 * (j : ℝ) ^ 2 + 2 * (j : ℝ)) * (W ^ (-(d : ℝ)) * M_Q) := by ring
        have hJ_ih' : J U_cur ≤ J S0 + 2 * (j : ℝ) * (M_Φ + M_P) + 2 * (j : ℝ) ^ 2 * (W ^ (-(d : ℝ)) * M_Q) := hJ_ih
        linarith only [hJ_ih', hGu0_le, hmul_inc, hlin_inc, hquad_dist]
      refine ⟨insert u0 T_add, Finset.disjoint_insert_right.mpr ⟨hu0_notS0, hdisj⟩,
        by rw [Finset.card_insert_of_notMem hu0_notT, hTcard],
        fun w hw => by rcases Finset.mem_insert.mp hw with rfl | hw' ; exacts [hu0D, hTD w hw'], hJ_step⟩
  obtain ⟨T_add, hdisj, hTcard, hTD, hJ_le⟩ := hstep k
  have hU_card : (S0 ∪ T_add).card = m := by rw [Finset.card_union_of_disjoint hdisj, hS0_card, hTcard]; omega
  have hU_D : ∀ u ∈ S0 ∪ T_add, u ∈ D := fun u hu => by
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact hS0_D u h1
    · exact hTD u h2
  obtain ⟨z_rep, hz_inj, hz_mem, hE_rep, hL_rep⟩ :=
    finset_to_tuple_energies hd U R ρ D (S0 ∪ T_add) hU_D hU_card P
  have hJS0_eq : J S0 = E_box_chord d hd U R M_Z pts_Z ρ D + 2 * eucSigned d M_Z pts_Z ρ D P := by
    rw [E_box_chord_eq_symm_form hd U R pts_Z ρ D]
    have hLZ_eq : eucSigned d M_Z pts_Z ρ D P = (∑ a ∈ F, P (pts_Z a)) - ρ * ∫ u in D, P u ∂volume := by
      unfold eucSigned; rfl
    rw [hLZ_eq]
    dsimp only [J]
    have hpair_S0 : (∑ u ∈ S0, ∑ v ∈ S0, if u = v then 0 else K u v) =
        ∑ a ∈ F, ∑ b ∈ F, if a = b then 0 else K (pts_Z a) (pts_Z b) := by
      rw [Finset.sum_image hS0_inj]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_image hS0_inj]
      refine Finset.sum_congr rfl fun b hb => ?_
      by_cases hab : a = b
      · subst hab; simp
      · have hne : pts_Z a ≠ pts_Z b := fun h => hab (hS0_inj ha hb h)
        simp only [hab, hne, ite_false]
    rw [hpair_S0, Finset.sum_image hS0_inj, Finset.sum_image hS0_inj]
  refine ⟨z_rep, hz_inj, hz_mem, ?_⟩
  have hJrep_eq : J (S0 ∪ T_add) = E_box_chord d hd U R m z_rep ρ D + 2 * eucSigned d m z_rep ρ D P := by
    rw [hE_rep, hL_rep]
  linarith only [hJ_le, hJS0_eq, hJrep_eq]

/-- Unified cardinality repair (`m = n`, `m < n`, or `n < m`): produces an injective `m`-tuple
inside `D = boxSet d z_D W` with controlled `E_box_chord + 2 * eucSigned(P)` cost. -/
private lemma repair_competitor_exists {d M_Z m : ℕ} (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R ρ W : ℝ} (hρ : 0 < ρ) (hW : 0 < W) (z_D : Ed d) (pts_Z : Fin M_Z → Ed d) (P : Ed d → ℝ)
    (hZ_inj : ∀ a b : Fin M_Z, pts_Z a ∈ boxSet d z_D W → pts_Z b ∈ boxSet d z_D W → a ≠ b → pts_Z a ≠ pts_Z b)
    {M_Φ M_Q M_P K_disc : ℝ} (hMΦ : 0 ≤ M_Φ) (hMQ : 0 ≤ M_Q) (hMP : 0 ≤ M_P) (hKd : 0 ≤ K_disc)
    (hΦ_pt : letI := Classical.decPred (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W)
      let F := Finset.univ.filter (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W)
      ∀ a ∈ F,
        |(∑ b ∈ F, if a = b then 0 else chordK d hd U R (pts_Z a) (pts_Z b)) -
          ρ * ∫ v in boxSet d z_D W, chordK d hd U R (pts_Z a) v ∂volume| ≤ M_Φ)
    (hΦ_int : letI := Classical.decPred (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W)
      let F := Finset.univ.filter (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W)
      IntegrableOn (fun u => (∑ q ∈ F, chordK d hd U R u (pts_Z q)) -
        ρ * ∫ v in boxSet d z_D W, chordK d hd U R u v ∂volume) (boxSet d z_D W) volume)
    (hΦ_L1 : letI := Classical.decPred (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W)
      let F := Finset.univ.filter (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W)
      (∫ u in boxSet d z_D W, |(∑ q ∈ F, chordK d hd U R u (pts_Z q)) -
        ρ * ∫ v in boxSet d z_D W, chordK d hd U R u v ∂volume| ∂volume) ≤ M_Φ * W ^ d)
    (hQ_int : ∀ u ∈ boxSet d z_D W,
      IntegrableOn (fun v => chordK d hd U R u v) (boxSet d z_D W) volume ∧
      (∫ v in boxSet d z_D W, chordK d hd U R u v ∂volume) ≤ M_Q)
    (hP_int : IntegrableOn P (boxSet d z_D W) volume)
    (hP_lb : ∀ u ∈ boxSet d z_D W, -M_P ≤ P u)
    (hP_L1 : (∫ u in boxSet d z_D W, |P u| ∂volume) ≤ M_P * W ^ d)
    (hn_lo : (ρ / 2) * W ^ d ≤ ((letI := Classical.decPred (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W);
      (Finset.univ.filter (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W)).card) : ℝ))
    (hdisc : |((letI := Classical.decPred (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W);
      (Finset.univ.filter (fun q : Fin M_Z => pts_Z q ∈ boxSet d z_D W)).card) : ℝ) - (m : ℝ)| ≤ K_disc) :
    ∃ (z_rep : Fin m → Ed d), Function.Injective z_rep ∧ (∀ i : Fin m, z_rep i ∈ boxSet d z_D W) ∧
      E_box_chord d hd U R m z_rep ρ (boxSet d z_D W) + 2 * eucSigned d m z_rep ρ (boxSet d z_D W) P ≤
        E_box_chord d hd U R M_Z pts_Z ρ (boxSet d z_D W) + 2 * eucSigned d M_Z pts_Z ρ (boxSet d z_D W) P +
          2 * K_disc * (M_Φ + M_P) + (2 / ρ) * K_disc ^ 2 * W ^ (-(d : ℝ)) * (M_Φ + ρ * M_Q) := by
  classical
  set D := boxSet d z_D W
  set F := Finset.univ.filter (fun q : Fin M_Z => pts_Z q ∈ D)
  set n := F.card
  have hErr_nn : 0 ≤ 2 * K_disc * (M_Φ + M_P) + (2 / ρ) * K_disc ^ 2 * W ^ (-(d : ℝ)) * (M_Φ + ρ * M_Q) := by
    have h1 : 0 ≤ 2 * K_disc * (M_Φ + M_P) := mul_nonneg (mul_nonneg zero_le_two hKd) (by linarith only [hMΦ, hMP])
    have h2 : 0 ≤ (2 / ρ) * K_disc ^ 2 * W ^ (-(d : ℝ)) * (M_Φ + ρ * M_Q) :=
      mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg zero_le_two hρ.le) (sq_nonneg K_disc))
        (Real.rpow_nonneg hW.le _)) (by nlinarith only [hMΦ, hρ, hMQ])
    linarith only [h1, h2]
  rcases lt_trichotomy m n with hlt | heq | hgt
  · obtain ⟨z_rep, hz_inj, hz_mem, hle⟩ := repair_delete_exists hd U hρ pts_Z D P hZ_inj
      hMΦ hMQ hMP hΦ_pt (fun u hu => (hQ_int u hu).2) hP_lb hlt
    have hk_le : ((n - m : ℕ) : ℝ) ≤ K_disc := by
      have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hlt.le
      rw [hcast]; exact (le_abs_self _).trans hdisc
    have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity : (0 : ℝ) < (ρ / 2) * W ^ d) hn_lo
    have hinv_n : ((n : ℝ))⁻¹ ≤ (2 / ρ) * W ^ (-(d : ℝ)) := by
      have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (ρ / 2) * W ^ d) hn_lo
      refine h1.trans_eq ?_
      rw [Real.rpow_neg hW.le, Real.rpow_natCast]
      field_simp [hρ.ne', (pow_pos hW d).ne']
    have hterm1 : 2 * ((n - m : ℕ) : ℝ) * (M_Φ + M_P) ≤ 2 * K_disc * (M_Φ + M_P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le zero_le_two) (add_nonneg hMΦ hMP)
    have hterm2 : (((n - m : ℕ) : ℝ) ^ 2 / (n : ℝ)) * (M_Φ + ρ * M_Q) ≤
        (2 / ρ) * K_disc ^ 2 * W ^ (-(d : ℝ)) * (M_Φ + ρ * M_Q) := by
      rw [div_eq_mul_inv]
      have hk2_le : ((n - m : ℕ) : ℝ) ^ 2 ≤ K_disc ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 2
      have hprod := mul_le_mul hk2_le hinv_n (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right hprod (add_nonneg hMΦ (mul_nonneg hρ.le hMQ))).trans_eq (by ring)
    exact ⟨z_rep, hz_inj, hz_mem, by linarith only [hle, hterm1, hterm2]⟩
  · let S0 : Finset (Ed d) := F.image pts_Z
    have hS0_inj : Set.InjOn pts_Z (F : Set (Fin M_Z)) := fun a ha b hb heq' => by
      by_contra hne
      exact hZ_inj a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hne heq'
    have hS0_card : S0.card = m := by rw [Finset.card_image_of_injOn hS0_inj]; exact heq.symm
    have hS0_D : ∀ u ∈ S0, u ∈ D := fun u hu => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu; exact (Finset.mem_filter.mp ha).2
    obtain ⟨z_rep, hz_inj, hz_mem, hE_rep, hL_rep⟩ :=
      finset_to_tuple_energies hd U R ρ D S0 hS0_D hS0_card P
    have hpair_S0 : (∑ u ∈ S0, ∑ v ∈ S0, if u = v then 0 else chordK d hd U R u v) =
        ∑ a ∈ F, ∑ b ∈ F, if a = b then 0 else chordK d hd U R (pts_Z a) (pts_Z b) := by
      rw [Finset.sum_image hS0_inj]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_image hS0_inj]
      refine Finset.sum_congr rfl fun b hb => ?_
      by_cases hab : a = b
      · subst hab; simp
      · have hne : pts_Z a ≠ pts_Z b := fun h => hab (hS0_inj ha hb h)
        simp only [hab, hne, ite_false]
    have hE_eq : E_box_chord d hd U R m z_rep ρ D = E_box_chord d hd U R M_Z pts_Z ρ D := by
      rw [hE_rep, E_box_chord_eq_symm_form hd U R pts_Z ρ D, hpair_S0, Finset.sum_image hS0_inj]
    have hL_eq : eucSigned d m z_rep ρ D P = eucSigned d M_Z pts_Z ρ D P := by
      rw [hL_rep, Finset.sum_image hS0_inj]; unfold eucSigned; rfl
    exact ⟨z_rep, hz_inj, hz_mem, by linarith only [hE_eq, hL_eq, hErr_nn]⟩
  · obtain ⟨z_rep, hz_inj, hz_mem, hle⟩ := repair_insert_exists hd U hW z_D pts_Z P hZ_inj
      hΦ_int hΦ_L1 hQ_int hP_int hP_L1 hgt
    have hk_le : ((m - n : ℕ) : ℝ) ≤ K_disc := by
      have hcast : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hgt.le
      rw [hcast]
      have hneg := (abs_le.mp hdisc).1
      linarith only [hneg]
    have hterm1 : 2 * ((m - n : ℕ) : ℝ) * (M_Φ + M_P) ≤ 2 * K_disc * (M_Φ + M_P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le zero_le_two) (add_nonneg hMΦ hMP)
    have hterm2 : 2 * ((m - n : ℕ) : ℝ) ^ 2 * (W ^ (-(d : ℝ)) * M_Q) ≤
        (2 / ρ) * K_disc ^ 2 * W ^ (-(d : ℝ)) * (M_Φ + ρ * M_Q) := by
      have hk2_le : ((m - n : ℕ) : ℝ) ^ 2 ≤ K_disc ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 2
      have h1 : 2 * ((m - n : ℕ) : ℝ) ^ 2 * (W ^ (-(d : ℝ)) * M_Q) ≤
          2 * K_disc ^ 2 * (W ^ (-(d : ℝ)) * M_Q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2_le zero_le_two)
          (mul_nonneg (Real.rpow_nonneg hW.le _) hMQ)
      have h2 : 2 * K_disc ^ 2 * (W ^ (-(d : ℝ)) * M_Q) =
          (2 / ρ) * K_disc ^ 2 * W ^ (-(d : ℝ)) * (ρ * M_Q) := by field_simp [hρ.ne']
      have h3 : (2 / ρ) * K_disc ^ 2 * W ^ (-(d : ℝ)) * (ρ * M_Q) ≤
          (2 / ρ) * K_disc ^ 2 * W ^ (-(d : ℝ)) * (M_Φ + ρ * M_Q) :=
        mul_le_mul_of_nonneg_left (by linarith only [hMΦ])
          (mul_nonneg (mul_nonneg (div_nonneg zero_le_two hρ.le) (sq_nonneg _)) (Real.rpow_nonneg hW.le _))
      linarith only [h1, h2, h3]
    exact ⟨z_rep, hz_inj, hz_mem, by linarith only [hle, hterm1, hterm2]⟩

/-! ### Section 3: Box Count Discrepancy, Shifted Exterior-Potential Expectation, and Power Bounds -/

/-- Cardinality discrepancy of a box `boxSet d z0 W` from `polyRegion_count_bound`. -/
private lemma box_card_discrepancy {d M : ℕ} (hd : 2 ≤ d)
    {c_sep ρ C12 C13' : ℝ} (_hc_sep : 0 < c_sep) (_hρ : 0 < ρ) (_hC12 : 0 < C12) (hC13' : 0 < C13')
    (hpoly : ∀ (M' : ℕ) (pts' : Fin M' → Ed d),
      (∀ p q : Fin M', p ≠ q → c_sep ≤ ‖pts' p - pts' q‖) →
      ∀ (R_dom R_max : ℝ), 1 ≤ R_max → CoarseCountHyp d M' pts' ρ R_dom R_max C12 →
      ∀ (u : Fin (2 * d) → Ed d), (∀ l, ‖u l‖ = 1) →
      ∀ (c : Fin (2 * d) → ℝ) (closed : Fin (2 * d) → Bool) (zc0 : Ed d) (W0 : ℝ),
        1 ≤ W0 → W0 ≤ R_max → ‖zc0‖ + 6 * W0 ≤ R_dom →
        PolyRegion d (2 * d) u c closed ⊆ Metric.closedBall zc0 W0 →
        |eucSigned d M' pts' ρ (PolyRegion d (2 * d) u c closed) (fun _ => 1)| ≤
          C13' * W0 ^ (d - 1) * Real.log (2 * W0))
    {pts : Fin M → Ed d} (hsep : ∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖)
    {R_dom R_max : ℝ} (hR_max : 1 ≤ R_max) (hCC : CoarseCountHyp d M pts ρ R_dom R_max C12)
    (z0 : Ed d) {W : ℝ} (hW1 : 1 ≤ W) (hdW_Rmax : (d : ℝ) * W ≤ R_max)
    (hdom : ‖boxCenter d z0 W‖ + 6 * ((d : ℝ) * W) ≤ R_dom) :
    letI := Classical.decPred (fun p : Fin M => pts p ∈ boxSet d z0 W)
    let K_log : ℝ := 1 + Real.log (d : ℝ) / Real.log 2
    |((Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z0 W)).card : ℝ) - ρ * W ^ d| ≤
      (C13' * (d : ℝ) ^ (d - 1) * K_log) * W ^ (d - 1) * Real.log (2 * W) := by
  classical
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hW_pos : 0 < W := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D := boxSet d z0 W
  have hD_poly : D = PolyRegion d (2 * d) (boxNormals d) (boxOffsets d z0 W) (boxClosed d) :=
    boxSet_eq_polyRegion d z0 W
  have hD_sub : D ⊆ Metric.closedBall (boxCenter d z0 W) ((d : ℝ) * W) :=
    boxSet_subset_closedBall d z0 hW_pos.le
  have h1 := hpoly M pts hsep R_dom R_max hR_max hCC (boxNormals d) (norm_boxNormals d)
    (boxOffsets d z0 W) (boxClosed d) (boxCenter d z0 W) ((d : ℝ) * W)
    (by nlinarith) hdW_Rmax hdom (by rwa [← hD_poly])
  rw [← hD_poly] at h1
  have heq_es : eucSigned d M pts ρ D (fun _ => 1) =
      ((Finset.univ.filter (fun p : Fin M => pts p ∈ D)).card : ℝ) - ρ * W ^ d := by
    unfold eucSigned
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, volume_boxSet d z0 hW_pos.le]
  rw [heq_es] at h1
  have hlog_dW : Real.log (2 * ((d : ℝ) * W)) ≤ (1 + Real.log (d : ℝ) / Real.log 2) * Real.log (2 * W) := by
    have hlog2W_ge : Real.log 2 ≤ Real.log (2 * W) := Real.log_le_log (by norm_num) (by linarith)
    rw [show 2 * ((d : ℝ) * W) = (d : ℝ) * (2 * W) by ring, Real.log_mul hd_pos.ne' (by linarith)]
    have hterm : Real.log (d : ℝ) ≤ (Real.log (d : ℝ) / Real.log 2) * Real.log (2 * W) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlog2W_ge (Real.log_nonneg (by linarith))
    linarith only [hterm]
  calc |((Finset.univ.filter (fun p : Fin M => pts p ∈ D)).card : ℝ) - ρ * W ^ d|
      ≤ C13' * ((d : ℝ) * W) ^ (d - 1) * Real.log (2 * ((d : ℝ) * W)) := h1
    _ ≤ C13' * ((d : ℝ) * W) ^ (d - 1) * ((1 + Real.log (d : ℝ) / Real.log 2) * Real.log (2 * W)) :=
        mul_le_mul_of_nonneg_left hlog_dW (by positivity)
    _ = (C13' * (d : ℝ) ^ (d - 1) * (1 + Real.log (d : ℝ) / Real.log 2)) * W ^ (d - 1) * Real.log (2 * W) := by
        rw [mul_pow]; ring

/-- Average over shifts `v_sh ∈ [0, W)^d` of `eucSigned(Z(v_sh), D, P)` equals
`((shiftTrimSet.card) * W^(-d) - ρ) * ∫_D P`, bounded by `O(W^(d - 1) * log^3(2W))`. -/
private lemma shiftPts_extPot_expectation_bound {d M : ℕ} (hd : 2 ≤ d)
    {c_sep ρ C_card C_P : ℝ} (hc_sep : 0 < c_sep) (hC_card : 0 < C_card) (_hC_P : 0 < C_P)
    {pts : Fin M → Ed d} (hsep : ∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖)
    (z_B z_D : Ed d) {W : ℝ} (hW4 : 4 ≤ W)
    (eT : Ed d ≃L[ℝ] Ed d) (hdetT : LinearMap.det eT.toLinearMap = 1) (hTinv : ‖eT.symm.toContinuousLinearMap‖ ≤ 2)
    {P : Ed d → ℝ} (hP_int : IntegrableOn P (boxSet d z_D W) volume)
    (hP_L1 : (∫ u in boxSet d z_D W, |P u| ∂volume) ≤ C_P * W ^ d * (Real.log (2 * W)) ^ 2)
    (hB_card : letI := Classical.decPred (fun p : Fin M => pts p ∈ boxSet d z_B W)
      |((Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z_B W)).card : ℝ) - ρ * W ^ d| ≤
        C_card * W ^ (d - 1) * Real.log (2 * W)) :
    let C_marg : ℝ := 2 * (d : ℝ) * ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep)
    IntegrableOn (fun v_sh : Ed d =>
        eucSigned d (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W eT v_sh)
          ρ (boxSet d z_D W) P) (boxSet d 0 W) volume ∧
    W ^ (-(d : ℝ)) * ∫ v_sh in boxSet d 0 W,
        eucSigned d (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W eT v_sh)
          ρ (boxSet d z_D W) P ∂volume ≤
      ((C_card + C_marg / Real.log 2) * C_P) * W ^ (d - 1) * (Real.log (2 * W)) ^ 3 := by
  classical
  have hW_pos : 0 < W := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2W_ge : Real.log 2 ≤ Real.log (2 * W) := Real.log_le_log (by norm_num) (by linarith)
  have hlog2W_pos : 0 < Real.log (2 * W) := lt_of_lt_of_le hlog2_pos hlog2W_ge
  set D := boxSet d z_D W
  set B := boxSet d z_B W
  set Ω := boxSet d 0 W
  have hΩ_fin : volume Ω ≠ ⊤ := by rw [volume_boxSet_ennreal d 0 hW_pos.le]; exact ENNReal.ofReal_ne_top
  have hΩ_real : volume.real Ω = W ^ d := volume_boxSet d 0 hW_pos.le
  obtain ⟨hsum_int, hsum_eq⟩ := shiftPts_expectation_sum_eq pts z_B z_D hW_pos eT hdetT hTinv hP_int
  have hfun_eq : (fun v_sh : Ed d =>
        eucSigned d (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W eT v_sh) ρ D P) =
      fun v_sh => (∑ a : Fin (shiftIndexCard d pts z_B W),
          if shiftPts d pts z_B z_D W eT v_sh a ∈ D then P (shiftPts d pts z_B z_D W eT v_sh a) else 0) -
        ρ * ∫ x in D, P x ∂volume := by
    funext v_sh; unfold eucSigned; rw [Finset.sum_filter]
  have hint_es : IntegrableOn (fun v_sh : Ed d =>
        eucSigned d (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W eT v_sh) ρ D P) Ω volume := by
    rw [hfun_eq]; exact hsum_int.sub (integrableOn_const hΩ_fin)
  refine ⟨hint_es, ?_⟩
  have hint_val : (∫ v_sh in Ω,
        eucSigned d (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W eT v_sh) ρ D P ∂volume) =
      (((shiftTrimSet d pts z_B W).card : ℝ) - ρ * W ^ d) * ∫ x in D, P x ∂volume := by
    rw [hfun_eq, integral_sub hsum_int (integrableOn_const hΩ_fin), hsum_eq,
      setIntegral_const, smul_eq_mul, hΩ_real]; ring
  -- Bound `|shiftTrimSet.card - ρ * W^d|` via `hB_card` and `trimBox_margin_card_bound`
  let F_B := Finset.univ.filter (fun p : Fin M => pts p ∈ B)
  let F_marg := Finset.univ.filter (fun p : Fin M => pts p ∈ B ∧ pts p ∉ trimBox d z_B W)
  have hcard_split : (F_B.card : ℝ) = ((shiftTrimSet d pts z_B W).card : ℝ) + (F_marg.card : ℝ) := by
    have hsub : shiftTrimSet d pts z_B W ⊆ F_B := fun p hp => by
      have hp' : pts p ∈ trimBox d z_B W := mem_shiftTrimSet.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, trimBox_subset_boxSet d z_B W hp'⟩
    have hdiff : F_B \ shiftTrimSet d pts z_B W = F_marg := by
      ext p; dsimp only [F_B, F_marg, B]
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, mem_shiftTrimSet]
    have hnat : (shiftTrimSet d pts z_B W).card + F_marg.card = F_B.card := by
      rw [add_comm, ← hdiff, Finset.card_sdiff_add_card_eq_card hsub]
    exact_mod_cast hnat.symm
  have hmarg_le := trimBox_margin_card_bound (by omega : 1 ≤ d) hc_sep hsep z_B hW4
  let C_marg : ℝ := 2 * (d : ℝ) * ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep)
  have hmarg_le' : (F_marg.card : ℝ) ≤ C_marg * W ^ (d - 1) := by
    have hcard_eq : F_marg.card =
        (letI := Classical.decPred (fun p : Fin M => pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W)
        (Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W)).card) := by
      dsimp only [F_marg, B]; congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcard_eq]; exact hmarg_le
  have htrim_disc : |((shiftTrimSet d pts z_B W).card : ℝ) - ρ * W ^ d| ≤
      (C_card + C_marg / Real.log 2) * W ^ (d - 1) * Real.log (2 * W) := by
    have h1 : ((shiftTrimSet d pts z_B W).card : ℝ) - ρ * W ^ d =
        ((F_B.card : ℝ) - ρ * W ^ d) - (F_marg.card : ℝ) := by linarith only [hcard_split]
    rw [h1]
    refine (abs_sub _ _).trans ?_
    have habs_m : |(F_marg.card : ℝ)| = (F_marg.card : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [habs_m]
    have h1_log : 1 ≤ Real.log (2 * W) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2W_ge
    have hmarg_log : C_marg * W ^ (d - 1) ≤ (C_marg / Real.log 2) * W ^ (d - 1) * Real.log (2 * W) := by
      calc C_marg * W ^ (d - 1) ≤ (C_marg * W ^ (d - 1)) * (Real.log (2 * W) / Real.log 2) :=
            le_mul_of_one_le_right (by positivity) h1_log
        _ = (C_marg / Real.log 2) * W ^ (d - 1) * Real.log (2 * W) := by ring
    linarith only [hB_card, hmarg_le', hmarg_log]
  have hint_P_abs : |∫ x in D, P x ∂volume| ≤ C_P * W ^ d * (Real.log (2 * W)) ^ 2 :=
    (abs_integral_le_integral_abs).trans hP_L1
  have hWd_cancel : W ^ (-(d : ℝ)) * W ^ d = 1 := by
    rw [Real.rpow_neg hW_pos.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hW_pos d).ne']
  rw [hint_val]
  calc W ^ (-(d : ℝ)) * ((((shiftTrimSet d pts z_B W).card : ℝ) - ρ * W ^ d) * ∫ x in D, P x ∂volume)
      ≤ W ^ (-(d : ℝ)) * |(((shiftTrimSet d pts z_B W).card : ℝ) - ρ * W ^ d) * ∫ x in D, P x ∂volume| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hW_pos.le _)
    _ = W ^ (-(d : ℝ)) * (|((shiftTrimSet d pts z_B W).card : ℝ) - ρ * W ^ d| * |∫ x in D, P x ∂volume|) := by
        rw [abs_mul]
    _ ≤ W ^ (-(d : ℝ)) * (((C_card + C_marg / Real.log 2) * W ^ (d - 1) * Real.log (2 * W)) *
          (C_P * W ^ d * (Real.log (2 * W)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul htrim_disc hint_P_abs (abs_nonneg _)
          (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hW_pos.le _)) hlog2W_pos.le))
          (Real.rpow_nonneg hW_pos.le _)
    _ = ((C_card + C_marg / Real.log 2) * C_P) * W ^ (d - 1) * (Real.log (2 * W)) ^ 3 *
          (W ^ (-(d : ℝ)) * W ^ d) := by ring
    _ = ((C_card + C_marg / Real.log 2) * C_P) * W ^ (d - 1) * (Real.log (2 * W)) ^ 3 := by
        rw [hWd_cancel, mul_one]

/-- Elementary logarithmic growth bound: for every `W ≥ 1`, `Real.log (2 * W) ≤ 80 * W ^ (1 / 40)`. -/
private lemma log_two_mul_le_rpow_40 {W : ℝ} (hW1 : 1 ≤ W) :
    Real.log (2 * W) ≤ 80 * W ^ ((1 : ℝ) / 40) := by
  have hW_pos : 0 < W := by linarith
  have h1 : Real.log (2 * W) = Real.log 2 + Real.log W := Real.log_mul (by norm_num) hW_pos.ne'
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have := Real.log_le_log (by norm_num) h2; rwa [Real.log_exp] at this
  have hlogW : Real.log W ≤ 40 * W ^ ((1 : ℝ) / 40) := by
    have h40 : Real.log (W ^ ((1 : ℝ) / 40)) ≤ W ^ ((1 : ℝ) / 40) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hW_pos ((1 : ℝ) / 40))]
    rw [Real.log_rpow hW_pos] at h40
    linarith only [h40]
  have h1_le : (1 : ℝ) ≤ W ^ ((1 : ℝ) / 40) := Real.one_le_rpow hW1 (by norm_num)
  linarith only [h1, hlog2, hlogW, h1_le]

/-- Unified comparison of all four Section 13 error scales against `W ^ (d - 1 / 20)`. -/
private lemma error_scales_le_rpow {d : ℕ} (hd : 2 ≤ d) {W L R : ℝ}
    (hW1 : 1 ≤ W) (hW2_R : W ^ 2 ≤ R)
    (hL_lo : (1 / 2 : ℝ) * W ^ ((1 : ℝ) / 10) ≤ L) (hL_hi : L ≤ W ^ ((1 : ℝ) / 10)) :
    W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 ≤ 12800 * W ^ ((d : ℝ) - 1 / 20) ∧
    (W / R) * W ^ d * L ≤ W ^ ((d : ℝ) - 1 / 20) ∧
    W ^ (d - 1) * L ^ 2 ≤ W ^ ((d : ℝ) - 1 / 20) ∧
    W ^ (d - 1) * (Real.log (2 * W)) ^ 3 ≤ 512000 * W ^ ((d : ℝ) - 1 / 20) := by
  have hW_pos : 0 < W := by linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (sq_pos_of_pos hW_pos) hW2_R
  have hL_pos : 0 < L := lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hW_pos _)) hL_lo
  have hlog_nn : 0 ≤ Real.log (2 * W) := Real.log_nonneg (by linarith)
  have hlog_bd := log_two_mul_le_rpow_40 hW1
  have hWd_sub1 : W ^ (d - 1) = W ^ ((d : ℝ) - 1) := by
    rw [show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one],
      Real.rpow_natCast]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hLinv : L⁻¹ ≤ 2 * W ^ (-(1 : ℝ) / 10) := by
      have h1 := inv_anti₀ (mul_pos (by norm_num) (Real.rpow_pos_of_pos hW_pos _)) hL_lo
      refine h1.trans_eq ?_
      rw [mul_inv, show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num, ← Real.rpow_neg hW_pos.le, neg_div]
    have hlog2_le : (Real.log (2 * W)) ^ 2 ≤ 6400 * W ^ ((1 : ℝ) / 20) := by
      have hsq := pow_le_pow_left₀ hlog_nn hlog_bd 2
      refine hsq.trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (W ^ ((1 : ℝ) / 40)) 2, ← Real.rpow_mul hW_pos.le]
      norm_num
    calc W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2
        ≤ W ^ d * (2 * W ^ (-(1 : ℝ) / 10)) * (6400 * W ^ ((1 : ℝ) / 20)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLinv (pow_nonneg hW_pos.le d)) hlog2_le
            (sq_nonneg _) (by positivity)
      _ = 12800 * (W ^ (d : ℝ) * W ^ (-(1 : ℝ) / 10) * W ^ ((1 : ℝ) / 20)) := by rw [Real.rpow_natCast]; ring
      _ = 12800 * W ^ ((d : ℝ) - 1 / 20) := by
          rw [← Real.rpow_add hW_pos, ← Real.rpow_add hW_pos]; congr 2; ring
  · have hWR : W / R ≤ W ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, div_le_iff₀ hR_pos]
      calc W = W * 1 := (mul_one W).symm
        _ ≤ W * (R / W ^ 2) := mul_le_mul_of_nonneg_left ((one_le_div (sq_pos_of_pos hW_pos)).mpr hW2_R) hW_pos.le
        _ = R / W := by field_simp [hW_pos.ne']
        _ = W⁻¹ * R := by rw [div_eq_inv_mul]
    calc (W / R) * W ^ d * L
        ≤ W ^ (-1 : ℝ) * W ^ (d : ℝ) * W ^ ((1 : ℝ) / 10) := by
          rw [Real.rpow_natCast]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hWR (pow_nonneg hW_pos.le d)) hL_hi hL_pos.le (by positivity)
      _ = W ^ ((d : ℝ) - 9 / 10) := by rw [← Real.rpow_add hW_pos, ← Real.rpow_add hW_pos]; congr 1; ring
      _ ≤ W ^ ((d : ℝ) - 1 / 20) := Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
  · have hL2 : L ^ 2 ≤ W ^ ((1 : ℝ) / 5) := by
      have hsq := pow_le_pow_left₀ hL_pos.le hL_hi 2
      refine hsq.trans_eq ?_
      rw [← Real.rpow_natCast (W ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hW_pos.le]; norm_num
    calc W ^ (d - 1) * L ^ 2
        ≤ W ^ ((d : ℝ) - 1) * W ^ ((1 : ℝ) / 5) := by
          rw [hWd_sub1]; exact mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hW_pos.le _)
      _ = W ^ ((d : ℝ) - 4 / 5) := by rw [← Real.rpow_add hW_pos]; congr 1; ring
      _ ≤ W ^ ((d : ℝ) - 1 / 20) := Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
  · have hlog3_le : (Real.log (2 * W)) ^ 3 ≤ 512000 * W ^ ((3 : ℝ) / 40) := by
      have hcb := pow_le_pow_left₀ hlog_nn hlog_bd 3
      refine hcb.trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (W ^ ((1 : ℝ) / 40)) 3, ← Real.rpow_mul hW_pos.le]
      norm_num
    calc W ^ (d - 1) * (Real.log (2 * W)) ^ 3
        ≤ W ^ ((d : ℝ) - 1) * (512000 * W ^ ((3 : ℝ) / 40)) := by
          rw [hWd_sub1]; exact mul_le_mul_of_nonneg_left hlog3_le (Real.rpow_nonneg hW_pos.le _)
      _ = 512000 * (W ^ ((d : ℝ) - 1) * W ^ ((3 : ℝ) / 40)) := by ring
      _ = 512000 * W ^ ((d : ℝ) - 37 / 40) := by rw [← Real.rpow_add hW_pos]; congr 2; ring
      _ ≤ 512000 * W ^ ((d : ℝ) - 1 / 20) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)) (by norm_num)

/-! ### Section 4: Section 13 Main Theorem (`TwoWindowCompHyp`) -/

/-- Helper bundling the pointwise-in-`v_sh` comparison on `boxSet d 0 W` for `W ≥ W_0`. -/
private lemma two_window_pointwise_shift_bound {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    (U : E d ≃ₗᵢ[ℝ] E d) {W L : ℝ} (hW4 : 4 ≤ W) (_hL1 : 1 ≤ L) (_hLW : L ≤ W)
    (z_D z_B : Ed d) (eT : Ed d ≃L[ℝ] Ed d)
    (hT_lo : ∀ v : Ed d, (1 / 2 : ℝ) * ‖v‖ ≤ ‖eT v‖)
    {C15 C15' C_fl C_fl' C16 C_Q C_Φ C_disc_tot : ℝ}
    (_hC15 : 0 < C15) (_hC15' : 0 < C15') (_hCfl : 0 < C_fl) (_hCfl' : 0 < C_fl')
    (hC16 : 0 < C16) (hCQ : 0 < C_Q) (hCΦ : 0 < C_Φ) (hCdisc : 0 < C_disc_tot)
    (hD_sub4 : boxSet d z_D W ⊆ Metric.ball 0 (R_scale d N / 4))
    (hE_pts_tr : |E_box_chord d hd U (R_scale d N) (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (boxSet d z_D W) -
        E_box_short_chord d hd U (R_scale d N) L (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (boxSet d z_D W)| ≤
        C15 * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2)
    (hE_pts_fl : |E_box_short_chord d hd U (R_scale d N) L (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (boxSet d z_D W) -
        H_box d L (chartDist d hd ((R_scale d N)⁻¹ • boxCenter d z_D W)) (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (boxSet d z_D W)| ≤
        C_fl * (W / R_scale d N) * W ^ d * L)
    (hP_int : IntegrableOn (extPot d N hd U x (boxSet d z_D W)) (boxSet d z_D W) volume)
    (hP_lb : ∀ u ∈ boxSet d z_D W, -(C16 * (Real.log (2 * W)) ^ 2) ≤ extPot d N hd U x (boxSet d z_D W) u)
    (hP_L1 : (∫ u in boxSet d z_D W, |extPot d N hd U x (boxSet d z_D W) u| ∂volume) ≤
        C16 * W ^ d * (Real.log (2 * W)) ^ 2)
    (hP_sgn : |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (boxSet d z_D W)
        (extPot d N hd U x (boxSet d z_D W))| ≤ C16 * W ^ (d - 1) * (Real.log (2 * W)) ^ 3)
    (hQ_all : ∀ u ∈ boxSet d z_D W,
      IntegrableOn (fun v => chordK d hd U (R_scale d N) u v) (boxSet d z_D W) volume ∧
      (∫ v in boxSet d z_D W, chordK d hd U (R_scale d N) u v ∂volume) ≤ C_Q * W)
    {v_sh : Ed d}
    (hZ_tr : |E_box_chord d hd U (R_scale d N) (shiftIndexCard d (chartPts d hd U N x) z_B W)
        (shiftPts d (chartPts d hd U N x) z_B z_D W eT v_sh) (ρ_sph d) (boxSet d z_D W) -
      E_box_short_chord d hd U (R_scale d N) L (shiftIndexCard d (chartPts d hd U N x) z_B W)
        (shiftPts d (chartPts d hd U N x) z_B z_D W eT v_sh) (ρ_sph d) (boxSet d z_D W)| ≤
        C15' * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2)
    (hZ_fl : |E_box_short_chord d hd U (R_scale d N) L (shiftIndexCard d (chartPts d hd U N x) z_B W)
        (shiftPts d (chartPts d hd U N x) z_B z_D W eT v_sh) (ρ_sph d) (boxSet d z_D W) -
      H_box d L (chartDist d hd ((R_scale d N)⁻¹ • boxCenter d z_D W))
        (shiftIndexCard d (chartPts d hd U N x) z_B W)
        (shiftPts d (chartPts d hd U N x) z_B z_D W eT v_sh) (ρ_sph d) (boxSet d z_D W)| ≤
        C_fl' * (W / R_scale d N) * W ^ d * L)
    (hZ_Φ : letI := Classical.decPred (fun q : Fin (shiftIndexCard d (chartPts d hd U N x) z_B W) =>
        shiftPts d (chartPts d hd U N x) z_B z_D W eT v_sh q ∈ boxSet d z_D W)
      let F_Z := Finset.univ.filter (fun q =>
        shiftPts d (chartPts d hd U N x) z_B z_D W eT v_sh q ∈ boxSet d z_D W)
      let Φ_c : Ed d → ℝ := fun u =>
        (∑ q ∈ F_Z, chordK d hd U (R_scale d N) u (shiftPts d (chartPts d hd U N x) z_B z_D W eT v_sh q)) -
        ρ_sph d * ∫ v in boxSet d z_D W, chordK d hd U (R_scale d N) u v ∂volume
      (∀ p ∈ F_Z,
        |(∑ q ∈ F_Z, if p = q then 0 else
            chordK d hd U (R_scale d N) (shiftPts d (chartPts d hd U N x) z_B z_D W eT v_sh p)
              (shiftPts d (chartPts d hd U N x) z_B z_D W eT v_sh q)) -
          ρ_sph d * ∫ v in boxSet d z_D W,
            chordK d hd U (R_scale d N) (shiftPts d (chartPts d hd U N x) z_B z_D W eT v_sh p) v ∂volume| ≤
          C_Φ * (Real.log (2 * W)) ^ 2) ∧
      IntegrableOn Φ_c (boxSet d z_D W) volume ∧
      (∫ u in boxSet d z_D W, |Φ_c u| ∂volume ≤ C_Φ * W ^ d * (Real.log (2 * W)) ^ 2))
    (hn_lo : (ρ_sph d / 2) * W ^ d ≤ ((letI := Classical.decPred (fun q : Fin (shiftIndexCard d (chartPts d hd U N x) z_B W) =>
        shiftPts d (chartPts d hd U N x) z_B z_D W eT v_sh q ∈ boxSet d z_D W);
      (Finset.univ.filter (fun q =>
        shiftPts d (chartPts d hd U N x) z_B z_D W eT v_sh q ∈ boxSet d z_D W)).card) : ℝ))
    (hdisc : |((letI := Classical.decPred (fun q : Fin (shiftIndexCard d (chartPts d hd U N x) z_B W) =>
        shiftPts d (chartPts d hd U N x) z_B z_D W eT v_sh q ∈ boxSet d z_D W);
      (Finset.univ.filter (fun q =>
        shiftPts d (chartPts d hd U N x) z_B z_D W eT v_sh q ∈ boxSet d z_D W)).card) : ℝ) -
      ((letI := Classical.decPred (fun p : Fin (chartCard d hd U N x) =>
        chartPts d hd U N x p ∈ boxSet d z_D W);
      (Finset.univ.filter (fun p =>
        chartPts d hd U N x p ∈ boxSet d z_D W)).card) : ℝ)| ≤
      C_disc_tot * W ^ (d - 1) * Real.log (2 * W)) :
    let R := R_scale d N
    let M := chartCard d hd U N x
    let pts := chartPts d hd U N x
    let D := boxSet d z_D W
    let A_D := chartDist d hd (R⁻¹ • boxCenter d z_D W)
    let M_Z := shiftIndexCard d pts z_B W
    let Z := shiftPts d pts z_B z_D W eT v_sh
    let C_rep : ℝ := 2 * C16 + 2 * C_disc_tot * (C_Φ + C16) +
      (2 / ρ_sph d) * C_disc_tot ^ 2 * (C_Φ / (Real.log 2) + ρ_sph d * C_Q / (Real.log 2))
    H_box d L A_D M pts (ρ_sph d) D ≤
      H_box d L A_D M_Z Z (ρ_sph d) D +
      2 * eucSigned d M_Z Z (ρ_sph d) D (extPot d N hd U x D) +
      (C15 + C15') * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 +
      (C_fl + C_fl') * (W / R) * W ^ d * L +
      C_rep * W ^ (d - 1) * (Real.log (2 * W)) ^ 3 := by
  classical
  have hW_pos : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hρ_pos : 0 < ρ_sph d := ρ_sph_pos d
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2W_ge : Real.log 2 ≤ Real.log (2 * W) := Real.log_le_log (by norm_num) (by linarith)
  have hlog2W_pos : 0 < Real.log (2 * W) := lt_of_lt_of_le hlog2_pos hlog2W_ge
  let R := R_scale d N
  let M := chartCard d hd U N x
  let pts := chartPts d hd U N x
  let D := boxSet d z_D W
  let A_D := chartDist d hd (R⁻¹ • boxCenter d z_D W)
  let M_Z := shiftIndexCard d pts z_B W
  let Z := shiftPts d pts z_B z_D W eT v_sh
  let P := extPot d N hd U x D
  let m : ℕ := (Finset.univ.filter (fun p : Fin M => pts p ∈ D)).card
  have hsep_pts := chartPts_separation hd hN U hx
  have hsep_Z := shiftPts_separation (div_pos (c_sep_pos hd) two_pos)
    hsep_pts z_B z_D hW4 eT hT_lo v_sh
  have hZ_inj : ∀ a b : Fin M_Z, Z a ∈ D → Z b ∈ D → a ≠ b → Z a ≠ Z b := fun a b _ _ hab heq => by
    have h1 := hsep_Z a b hab
    change (1 / 2 : ℝ) * min (c_sep d / 2) 4 ≤ ‖Z a - Z b‖ at h1
    rw [heq, sub_self, norm_zero] at h1
    have hpos : 0 < (1 / 2 : ℝ) * min (c_sep d / 2) 4 :=
      mul_pos (by norm_num) (lt_min (div_pos (c_sep_pos hd) two_pos) (by norm_num))
    linarith only [h1, hpos]
  obtain ⟨z_rep, hz_inj, hz_mem, hrep_le⟩ :=
    repair_competitor_exists (m := m) hd U hρ_pos hW_pos z_D Z P hZ_inj
      (M_Φ := C_Φ * (Real.log (2 * W)) ^ 2) (M_Q := C_Q * W) (M_P := C16 * (Real.log (2 * W)) ^ 2)
      (K_disc := C_disc_tot * W ^ (d - 1) * Real.log (2 * W))
      (by positivity) (by positivity) (by positivity) (by positivity)
      hZ_Φ.1 hZ_Φ.2.1 (by convert hZ_Φ.2.2 using 1; ring)
      hQ_all hP_int hP_lb (by convert hP_L1 using 1; ring) hn_lo hdisc
  have hmin_le := competitor_energy_comparison hd hN hx U z_D hW_pos hD_sub4 (m := m) rfl z_rep hz_inj hz_mem
  -- Simplify the quadratic repair term `(2 / ρ) * (C_disc * W^(d-1) * log(2W))^2 * W^(-d) * (C_Φ log^2 + ρ C_Q W)`
  have hW_pow_id : (W ^ (d - 1)) ^ 2 * W ^ (-(d : ℝ)) * W = W ^ (d - 1) := by
    have hWd : W ^ d = W ^ (d - 1) * W := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [Real.rpow_neg hW_pos.le, Real.rpow_natCast, hWd]
    field_simp [(pow_pos hW_pos (d - 1)).ne', hW_pos.ne']
  have hW_pow_id2 : (W ^ (d - 1)) ^ 2 * W ^ (-(d : ℝ)) ≤ W ^ (d - 1) * W⁻¹ := by
    have h1 := hW_pow_id
    have h2 : (W ^ (d - 1)) ^ 2 * W ^ (-(d : ℝ)) = W ^ (d - 1) * W⁻¹ := by
      calc (W ^ (d - 1)) ^ 2 * W ^ (-(d : ℝ))
          = ((W ^ (d - 1)) ^ 2 * W ^ (-(d : ℝ)) * W) * W⁻¹ := by field_simp [hW_pos.ne']
        _ = W ^ (d - 1) * W⁻¹ := by rw [h1]
    exact h2.le
  have hlog_inv_W : W⁻¹ * Real.log (2 * W) ≤ 1 / Real.log 2 := by
    have hlog_le : Real.log (2 * W) ≤ W := by
      have h1 : Real.log (2 * W) ≤ 2 * W - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log (2 * W) = Real.log 2 + Real.log W := Real.log_mul (by norm_num) hW_pos.ne'
      have hlog2_le : Real.log 2 ≤ 1 := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
        rwa [Real.log_exp] at this
      have hlogW_le : Real.log W ≤ W - 1 := Real.log_le_sub_one_of_pos hW_pos
      linarith only [h2, hlog2_le, hlogW_le]
    have h1_le_inv : (1 : ℝ) ≤ 1 / Real.log 2 := by
      rw [one_le_div hlog2_pos]
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
      rwa [Real.log_exp] at this
    calc W⁻¹ * Real.log (2 * W) ≤ W⁻¹ * W := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hW_pos.le)
      _ = 1 := inv_mul_cancel₀ hW_pos.ne'
      _ ≤ 1 / Real.log 2 := h1_le_inv
  have hquad_le : (2 / ρ_sph d) * (C_disc_tot * W ^ (d - 1) * Real.log (2 * W)) ^ 2 * W ^ (-(d : ℝ)) *
        (C_Φ * (Real.log (2 * W)) ^ 2 + ρ_sph d * (C_Q * W)) ≤
      ((2 / ρ_sph d) * C_disc_tot ^ 2 * (C_Φ / Real.log 2 + ρ_sph d * C_Q / Real.log 2)) *
        W ^ (d - 1) * (Real.log (2 * W)) ^ 3 := by
    have hpart1 : (W ^ (d - 1)) ^ 2 * (Real.log (2 * W)) ^ 2 * W ^ (-(d : ℝ)) * (C_Φ * (Real.log (2 * W)) ^ 2) ≤
        (C_Φ / Real.log 2) * W ^ (d - 1) * (Real.log (2 * W)) ^ 3 := by
      calc (W ^ (d - 1)) ^ 2 * (Real.log (2 * W)) ^ 2 * W ^ (-(d : ℝ)) * (C_Φ * (Real.log (2 * W)) ^ 2)
          = ((W ^ (d - 1)) ^ 2 * W ^ (-(d : ℝ))) * (C_Φ * (Real.log (2 * W)) ^ 4) := by ring
        _ ≤ (W ^ (d - 1) * W⁻¹) * (C_Φ * (Real.log (2 * W)) ^ 4) :=
            mul_le_mul_of_nonneg_right hW_pow_id2 (by positivity)
        _ = (W⁻¹ * Real.log (2 * W)) * (C_Φ * W ^ (d - 1) * (Real.log (2 * W)) ^ 3) := by ring
        _ ≤ (1 / Real.log 2) * (C_Φ * W ^ (d - 1) * (Real.log (2 * W)) ^ 3) :=
            mul_le_mul_of_nonneg_right hlog_inv_W (by positivity)
        _ = (C_Φ / Real.log 2) * W ^ (d - 1) * (Real.log (2 * W)) ^ 3 := by ring
    have hpart2 : (W ^ (d - 1)) ^ 2 * (Real.log (2 * W)) ^ 2 * W ^ (-(d : ℝ)) * (ρ_sph d * (C_Q * W)) ≤
        (ρ_sph d * C_Q / Real.log 2) * W ^ (d - 1) * (Real.log (2 * W)) ^ 3 := by
      have h1_log : 1 ≤ Real.log (2 * W) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2W_ge
      calc (W ^ (d - 1)) ^ 2 * (Real.log (2 * W)) ^ 2 * W ^ (-(d : ℝ)) * (ρ_sph d * (C_Q * W))
          = ((W ^ (d - 1)) ^ 2 * W ^ (-(d : ℝ)) * W) * (ρ_sph d * C_Q * (Real.log (2 * W)) ^ 2) := by ring
        _ = (ρ_sph d * C_Q * W ^ (d - 1) * (Real.log (2 * W)) ^ 2) * 1 := by rw [hW_pow_id]; ring
        _ ≤ (ρ_sph d * C_Q * W ^ (d - 1) * (Real.log (2 * W)) ^ 2) * (Real.log (2 * W) / Real.log 2) :=
            mul_le_mul_of_nonneg_left h1_log (by positivity)
        _ = (ρ_sph d * C_Q / Real.log 2) * W ^ (d - 1) * (Real.log (2 * W)) ^ 3 := by ring
    have hpref_nn : 0 ≤ (2 / ρ_sph d) * C_disc_tot ^ 2 := by positivity
    calc (2 / ρ_sph d) * (C_disc_tot * W ^ (d - 1) * Real.log (2 * W)) ^ 2 * W ^ (-(d : ℝ)) *
            (C_Φ * (Real.log (2 * W)) ^ 2 + ρ_sph d * (C_Q * W))
        = ((2 / ρ_sph d) * C_disc_tot ^ 2) *
            ((W ^ (d - 1)) ^ 2 * (Real.log (2 * W)) ^ 2 * W ^ (-(d : ℝ)) * (C_Φ * (Real.log (2 * W)) ^ 2) +
             (W ^ (d - 1)) ^ 2 * (Real.log (2 * W)) ^ 2 * W ^ (-(d : ℝ)) * (ρ_sph d * (C_Q * W))) := by ring
      _ ≤ ((2 / ρ_sph d) * C_disc_tot ^ 2) *
            ((C_Φ / Real.log 2) * W ^ (d - 1) * (Real.log (2 * W)) ^ 3 +
             (ρ_sph d * C_Q / Real.log 2) * W ^ (d - 1) * (Real.log (2 * W)) ^ 3) :=
          mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) hpref_nn
      _ = ((2 / ρ_sph d) * C_disc_tot ^ 2 * (C_Φ / Real.log 2 + ρ_sph d * C_Q / Real.log 2)) *
            W ^ (d - 1) * (Real.log (2 * W)) ^ 3 := by ring
  have hlin_rep : 2 * (C_disc_tot * W ^ (d - 1) * Real.log (2 * W)) *
        (C_Φ * (Real.log (2 * W)) ^ 2 + C16 * (Real.log (2 * W)) ^ 2) =
      (2 * C_disc_tot * (C_Φ + C16)) * W ^ (d - 1) * (Real.log (2 * W)) ^ 3 := by ring
  have h1 := (abs_le.mp hE_pts_tr).1
  have h2 := (abs_le.mp hE_pts_fl).1
  have h3 := (abs_le.mp hZ_tr).2
  have h4 := (abs_le.mp hZ_fl).2
  have h5 := (abs_le.mp hP_sgn).1
  dsimp only [M, pts, D, A_D, M_Z, Z, P] at hmin_le hrep_le
  dsimp only
  linarith only [hmin_le, hrep_le, hquad_le, hlin_rep, h1, h2, h3, h4, h5]

/-- Integrate a pointwise-in-`v_sh` shift bound over `boxSet d 0 W` and assemble the `W^(d - 1/20)` rate. -/
private lemma two_window_avg_of_pointwise {d : ℕ} (hd : 2 ≤ d)
    {W L R : ℝ} (hW1 : 1 ≤ W) (hW2_R : W ^ 2 ≤ R)
    (hL_lo : (1 / 2 : ℝ) * W ^ ((1 : ℝ) / 10) ≤ L) (hL_hi : L ≤ W ^ ((1 : ℝ) / 10))
    {H_D H_B C_tr C_fl C_sh C_rep C_ext : ℝ}
    (hCtr : 0 ≤ C_tr) (hCfl : 0 ≤ C_fl) (hCsh : 0 ≤ C_sh) (hCrep : 0 ≤ C_rep) (hCext : 0 ≤ C_ext)
    {fH fP : Ed d → ℝ}
    (hfH_int : IntegrableOn fH (boxSet d 0 W) volume)
    (hfH_exp : W ^ (-(d : ℝ)) * ∫ v_sh in boxSet d 0 W, fH v_sh ∂volume ≤ H_B + C_sh * W ^ (d - 1) * L ^ 2)
    (hfP_int : IntegrableOn fP (boxSet d 0 W) volume)
    (hfP_exp : 2 * (W ^ (-(d : ℝ)) * ∫ v_sh in boxSet d 0 W, fP v_sh ∂volume) ≤
      C_ext * W ^ (d - 1) * (Real.log (2 * W)) ^ 3)
    (hpt : ∀ v_sh ∈ boxSet d 0 W,
      H_D ≤ fH v_sh + 2 * fP v_sh +
        C_tr * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 +
        C_fl * (W / R) * W ^ d * L +
        C_rep * W ^ (d - 1) * (Real.log (2 * W)) ^ 3) :
    H_D ≤ H_B + (12800 * C_tr + C_fl + C_sh + 512000 * (C_rep + C_ext)) * W ^ ((d : ℝ) - 1 / 20) := by
  have hW_pos : 0 < W := by linarith only [hW1]
  set Ω := boxSet d 0 W
  have hΩm : MeasurableSet Ω := measurableSet_boxSet d 0 W
  have hΩ_fin : volume Ω ≠ ⊤ := by rw [volume_boxSet_ennreal d 0 hW_pos.le]; exact ENNReal.ofReal_ne_top
  have hΩ_real : volume.real Ω = W ^ d := by rw [Measure.real, volume_boxSet d 0 hW_pos.le]
  let E_c : ℝ := C_tr * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 +
    C_fl * (W / R) * W ^ d * L + C_rep * W ^ (d - 1) * (Real.log (2 * W)) ^ 3
  have hrhs_int : IntegrableOn (fun v_sh : Ed d => fH v_sh + 2 * fP v_sh + E_c) Ω volume :=
    (hfH_int.add (hfP_int.const_mul 2)).add (integrableOn_const hΩ_fin)
  have hint_mono := setIntegral_mono_on (integrableOn_const hΩ_fin (C := H_D)) hrhs_int hΩm
    (fun v_sh hv_sh => by dsimp only [E_c]; linarith only [hpt v_sh hv_sh])
  have hLHS_int : ∫ _v_sh in Ω, H_D ∂volume = W ^ d * H_D := by
    rw [setIntegral_const, smul_eq_mul, hΩ_real]
  have hRHS_int : ∫ v_sh in Ω, (fH v_sh + 2 * fP v_sh + E_c) ∂volume =
      (∫ v_sh in Ω, fH v_sh ∂volume) + 2 * (∫ v_sh in Ω, fP v_sh ∂volume) + W ^ d * E_c := by
    have ha1 := integral_add (hfH_int.add (hfP_int.const_mul 2)) (integrableOn_const hΩ_fin (C := E_c))
    have ha2 := integral_add hfH_int (hfP_int.const_mul 2)
    have hm2 := integral_const_mul (2 : ℝ) fP (μ := volume.restrict Ω)
    have hcE : ∫ _v_sh in Ω, E_c ∂volume = W ^ d * E_c := by rw [setIntegral_const, smul_eq_mul, hΩ_real]
    calc (∫ v_sh in Ω, (fH v_sh + 2 * fP v_sh + E_c) ∂volume)
        = (∫ v_sh in Ω, (fH v_sh + 2 * fP v_sh) ∂volume) + ∫ _v_sh in Ω, E_c ∂volume := ha1
      _ = ((∫ v_sh in Ω, fH v_sh ∂volume) + ∫ v_sh in Ω, 2 * fP v_sh ∂volume) + W ^ d * E_c := by
          rw [hcE]; exact congrArg (· + W ^ d * E_c) ha2
      _ = _ := by rw [hm2]
  rw [hLHS_int, hRHS_int] at hint_mono
  have hmul_W := mul_le_mul_of_nonneg_left hint_mono (Real.rpow_nonneg hW_pos.le (-(d : ℝ)))
  have hWd_cancel : W ^ (-(d : ℝ)) * W ^ d = 1 := by
    rw [Real.rpow_neg hW_pos.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hW_pos d).ne']
  have h1 : W ^ (-(d : ℝ)) * (W ^ d * H_D) = H_D := by rw [← mul_assoc, hWd_cancel, one_mul]
  have h2 : W ^ (-(d : ℝ)) * (W ^ d * E_c) = E_c := by rw [← mul_assoc, hWd_cancel, one_mul]
  have hre : W ^ (-(d : ℝ)) * (2 * ∫ v_sh in Ω, fP v_sh ∂volume) =
      2 * (W ^ (-(d : ℝ)) * ∫ v_sh in Ω, fP v_sh ∂volume) := by ring
  rw [h1, mul_add, mul_add, h2, hre] at hmul_W
  obtain ⟨hs1, hs2, hs3, hs4⟩ := error_scales_le_rpow hd hW1 hW2_R hL_lo hL_hi
  have he1 : C_tr * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 ≤ (12800 * C_tr) * W ^ ((d : ℝ) - 1 / 20) := by
    have := mul_le_mul_of_nonneg_left hs1 hCtr; linarith only [this]
  have he2 : C_fl * (W / R) * W ^ d * L ≤ C_fl * W ^ ((d : ℝ) - 1 / 20) := by
    have := mul_le_mul_of_nonneg_left hs2 hCfl; linarith only [this]
  have he3 : C_sh * W ^ (d - 1) * L ^ 2 ≤ C_sh * W ^ ((d : ℝ) - 1 / 20) := by
    have := mul_le_mul_of_nonneg_left hs3 hCsh; linarith only [this]
  have he4 : (C_rep + C_ext) * W ^ (d - 1) * (Real.log (2 * W)) ^ 3 ≤
      (512000 * (C_rep + C_ext)) * W ^ ((d : ℝ) - 1 / 20) := by
    have := mul_le_mul_of_nonneg_left hs4 (add_nonneg hCrep hCext); linarith only [this]
  dsimp only [E_c] at hmul_W
  linarith only [hmul_W, hfH_exp, hfP_exp, he1, he2, he3, he4]

/-- **Theorem (Section 13 — Two-Window Competitor Inequality, Eq. (17))**:
For every minimizer `x` of the Newtonian energy on `S^d` (`d ≥ 2`), comparing any box `D`
against a volume-preserving shear `T` (`‖T - id‖ ≤ 1/8`) of another box `B` satisfies
`H_D(A_D) ≤ H_B(A_D ∘ T) + C17 * W^(d - 1/20)`. -/
theorem two_window_competitor (d : ℕ) (hd : 2 ≤ d) : TwoWindowCompHyp d hd := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hρ_pos : 0 < ρ_sph d := ρ_sph_pos d
  have hcsep_pos : 0 < c_sep d / 2 := div_pos (c_sep_pos hd) two_pos
  let c_sep' : ℝ := (1 / 2 : ℝ) * min (c_sep d / 2) 4
  have hcsep'_pos : 0 < c_sep' := mul_pos (by norm_num) (lt_min hcsep_pos (by norm_num))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Collect all dimension-dependent constants once
  obtain ⟨C12_flat, hC12_pos, hC12⟩ := chartPts_coarseCountHyp d hd
  obtain ⟨C_dist, hCdist_pos, hCdist⟩ := norm_chartDist_sub_id d hd
  obtain ⟨C_H, hCH_pos, hCH⟩ := H_box_bound d hd hcsep_pos hρ_pos hC12_pos
  obtain ⟨C15, hC15_pos, hC15⟩ := short_kernel_truncation d hd hcsep_pos hρ_pos hC12_pos
  obtain ⟨C_fl, hCfl_pos, hCfl⟩ := chord_vs_flat_short_energy d hd hcsep_pos hρ_pos
  obtain ⟨C_fl', hCfl'_pos, hCfl'⟩ := chord_vs_flat_short_energy d hd hcsep'_pos hρ_pos
  obtain ⟨C16, hC16_pos, hC16⟩ := extPot_bounds_eq16 d hd
  obtain ⟨C_Q, hCQ_pos, hCQ⟩ := chord_pot_Q_bound d hd
  obtain ⟨C_sh, hCsh_pos, hCsh⟩ := shiftPts_H_box_expectation d hd hcsep_pos hρ_pos
  obtain ⟨C_Zc, hCZc_pos, hCZc⟩ := shiftPts_trunc_count_bound d hd hcsep_pos hρ_pos hC12_pos
  obtain ⟨C_Zcard, hCZcard_pos, hCZcard⟩ := shiftPts_card_bound d hd hcsep_pos hρ_pos hC12_pos
  obtain ⟨C15', hC15'_pos, hC15'⟩ := short_kernel_truncation_of_count d hd hcsep'_pos hCZc_pos
  obtain ⟨C_Φ, hCΦ_pos, hCΦ⟩ := centered_chord_pot_bounds d hd hcsep'_pos hρ_pos hCZc_pos
  obtain ⟨C13', hC13'_pos, hC13'⟩ := polyRegion_count_bound d hd (2 * d) hcsep_pos hρ_pos hC12_pos
  let K_log : ℝ := 1 + Real.log (d : ℝ) / Real.log 2
  have hKlog_pos : 0 < K_log := by
    have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith); dsimp [K_log]; positivity
  let C_card : ℝ := C13' * (d : ℝ) ^ (d - 1) * K_log
  have hCcard_pos : 0 < C_card := by positivity
  let C_disc_tot : ℝ := C_Zcard + C_card
  have hCdisc_pos : 0 < C_disc_tot := by positivity
  let C_marg : ℝ := 2 * (d : ℝ) * ((2 * (d : ℝ) * (1 + c_sep d / 2)) / (c_sep d / 2)) ^ d * (2 + c_sep d / 2)
  have hCmarg_pos : 0 < C_marg := by positivity
  -- Thresholds `c_box`, `W_0`, `N0`, and `C17`
  let c_box : ℝ := min (1 / 64) (1 / (16 * C_dist))
  have hcbox_pos : 0 < c_box := lt_min (by norm_num) (by positivity)
  have hcbox_32 : c_box ≤ 1 / 32 := (min_le_left _ _).trans (by norm_num)
  have hcbox_64 : c_box ≤ 1 / 64 := min_le_left _ _
  -- Choose `W_0` large enough that `4 ≤ W_0`, `L ≥ 1`, `W_0 ≥ 1024 * d`, and `C_Zcard * W^(d-1) * log(2W) ≤ (ρ/2) W^d`
  let W_0 : ℝ := max (1024 * (d : ℝ)) (max (1024 : ℝ) ((320 * C_Zcard / ρ_sph d) ^ 2 + 1))
  have hW0_ge_1024d : 1024 * (d : ℝ) ≤ W_0 := le_max_left _ _
  have hW0_ge_1024 : 1024 ≤ W_0 := (le_max_left _ _).trans (le_max_right _ _)
  have hW0_pos : 0 < W_0 := by linarith
  let N0 : ℕ := max 2 (Nat.ceil ((1024 * (d : ℝ) * W_0) ^ d))
  have hN0_ge2 : 2 ≤ N0 := le_max_left _ _
  let C_rep : ℝ := 2 * C16 + 2 * C_disc_tot * (C_Φ + C16) +
    (2 / ρ_sph d) * C_disc_tot ^ 2 * (C_Φ / Real.log 2 + ρ_sph d * C_Q / Real.log 2)
  let C_ext_exp : ℝ := 2 * ((C_card + C_marg / Real.log 2) * C16)
  let C17_large : ℝ := 12800 * (C15 + C15') + (C_fl + C_fl') + C_sh + 512000 * (C_rep + C_ext_exp)
  let C17_small : ℝ := 2 * C_H * W_0 ^ ((1 : ℝ) / 20)
  let C17 : ℝ := max C17_large C17_small
  have hC17_pos : 0 < C17 := lt_of_lt_of_le (by positivity : 0 < C17_small) (le_max_right _ _)
  refine ⟨c_box, C17, N0, hcbox_pos, hcbox_32, hC17_pos, hN0_ge2, ?_⟩
  intro N hN x hx U W k_L hW1 hW2_R hL_lo hL_hi z_D z_B T hz_D hz_B hdetT hT_8 R M pts A_D
  have hN2 : 2 ≤ N := hN0_ge2.trans hN
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have hW_pos : 0 < W := by linarith
  have hR_ge_big : 1024 * (d : ℝ) * W_0 ≤ R := by
    have h1 : (1024 * (d : ℝ) * W_0) ^ d ≤ (N : ℝ) := by
      have hceil : (1024 * (d : ℝ) * W_0) ^ d ≤ (Nat.ceil ((1024 * (d : ℝ) * W_0) ^ d) : ℝ) := Nat.le_ceil _
      have hN_le : (Nat.ceil ((1024 * (d : ℝ) * W_0) ^ d) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (le_max_right 2 _).trans hN
      exact hceil.trans hN_le
    rw [← R_scale_pow_d (by omega : 1 ≤ d) (by omega : 1 ≤ N)] at h1
    by_contra hlt; push Not at hlt
    have hpow := pow_lt_pow_left₀ hlt hR_pos.le (by omega : d ≠ 0)
    linarith only [h1, hpow]
  have hR_ge1 : 1 ≤ R := by
    have h1 : (1024 : ℝ) ≤ 1024 * (d : ℝ) * W_0 := by
      calc (1024 : ℝ) = 1024 * 1 * 1 := by ring
        _ ≤ 1024 * (d : ℝ) * W_0 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hd_ge2]) (by norm_num))
              (by linarith only [hW0_ge_1024]) zero_le_one (by positivity)
    linarith only [h1, hR_ge_big]
  have hR64_ge1 : 1 ≤ R / 64 := by
    have h1 : (1024 : ℝ) ≤ 1024 * (d : ℝ) * W_0 := by
      calc (1024 : ℝ) = 1024 * 1 * 1 := by ring
        _ ≤ 1024 * (d : ℝ) * W_0 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hd_ge2]) (by norm_num))
              (by linarith only [hW0_ge_1024]) zero_le_one (by positivity)
    linarith only [h1, hR_ge_big]
  have hsep_pts := chartPts_separation hd hN2 U hx
  have hCC := hC12 hN2 U hx
  set L : ℝ := (2 : ℝ) ^ k_L
  -- Operator bounds on `A_D`, `T`, and `A_D.comp T`
  let u_D : Ed d := R⁻¹ • boxCenter d z_D W
  have huD_le : ‖u_D‖ ≤ c_box := by
    dsimp only [u_D]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
    exact (mul_le_mul_of_nonneg_left hz_D (inv_nonneg.mpr hR_pos.le)).trans_eq
      (by rw [mul_comm c_box R, inv_mul_cancel_left₀ hR_pos.ne'])
  have huD_8 : ‖u_D‖ ≤ 1 / 8 := huD_le.trans (hcbox_64.trans (by norm_num))
  have hAD_16 : ‖A_D - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 16 := by
    have h1 := hCdist u_D huD_8
    have h2 : C_dist * ‖u_D‖ ≤ C_dist * (1 / (16 * C_dist)) :=
      mul_le_mul_of_nonneg_left (huD_le.trans (min_le_right _ _)) hCdist_pos.le
    exact h1.trans (h2.trans_eq (by field_simp [hCdist_pos.ne']))
  have hAD_4 : ‖A_D - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 := hAD_16.trans (by norm_num)
  have hT_4 : ‖T - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 := hT_8.trans (by norm_num)
  have hAT_4 : ‖A_D.comp T - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 := by
    have hTop : ‖T‖ ≤ 9 / 8 := by
      have h1 := norm_add_le (T - ContinuousLinearMap.id ℝ (Ed d)) (ContinuousLinearMap.id ℝ (Ed d))
      simp only [sub_add_cancel] at h1
      linarith [h1, hT_8, ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Ed d)]
    have hsplit : A_D.comp T - ContinuousLinearMap.id ℝ (Ed d) =
        (A_D - ContinuousLinearMap.id ℝ (Ed d)).comp T + (T - ContinuousLinearMap.id ℝ (Ed d)) := by
      ext v; simp
    rw [hsplit]
    calc ‖(A_D - ContinuousLinearMap.id ℝ (Ed d)).comp T + (T - ContinuousLinearMap.id ℝ (Ed d))‖
        ≤ ‖(A_D - ContinuousLinearMap.id ℝ (Ed d)).comp T‖ + ‖T - ContinuousLinearMap.id ℝ (Ed d)‖ := norm_add_le _ _
      _ ≤ ‖A_D - ContinuousLinearMap.id ℝ (Ed d)‖ * ‖T‖ + ‖T - ContinuousLinearMap.id ℝ (Ed d)‖ := by
          linarith only [ContinuousLinearMap.opNorm_comp_le (A_D - ContinuousLinearMap.id ℝ (Ed d)) T]
      _ ≤ (1 / 16) * (9 / 8) + 1 / 8 := by
          have hm := mul_le_mul hAD_16 hTop (norm_nonneg _) (by norm_num)
          linarith only [hm, hT_8]
      _ ≤ 1 / 4 := by norm_num
  -- Split into small `W < W_0` and large `W ≥ W_0`
  by_cases hW_big : W_0 ≤ W
  · -- Large `W ≥ W_0`: full Section 13 competitor + repair + shift-expectation argument
    have hW4 : 4 ≤ W := by linarith only [hW0_ge_1024, hW_big]
    have h1024dW_R : 1024 * ((d : ℝ) * W) ≤ R := by
      have h1 : 1024 * ((d : ℝ) * W) ≤ W ^ 2 := by
        calc 1024 * ((d : ℝ) * W) = (1024 * (d : ℝ)) * W := by ring
          _ ≤ W * W := mul_le_mul_of_nonneg_right (hW0_ge_1024d.trans hW_big) hW_pos.le
          _ = W ^ 2 := (sq W).symm
      exact h1.trans hW2_R
    have hdW_nn : 0 ≤ (d : ℝ) * W := mul_nonneg hd_pos.le hW_pos.le
    have hdW_64 : (d : ℝ) * W ≤ R / 64 := by linarith only [h1024dW_R, hdW_nn]
    have h2dW_64 : 2 * ((d : ℝ) * W) ≤ R / 64 := by linarith only [h1024dW_R, hdW_nn]
    have h2dW_8 : 2 * ((d : ℝ) * W) ≤ R / 8 := by linarith only [h1024dW_R, hdW_nn]
    have h8dW_64 : 8 * ((d : ℝ) * W) ≤ R / 64 := by linarith only [h1024dW_R, hdW_nn]
    have h12dW_64 : 12 * ((d : ℝ) * W) ≤ R / 64 := by linarith only [h1024dW_R, hdW_nn]
    have hL1 : 1 ≤ L := by
      have h2_10 : (2 : ℝ) ^ (10 : ℕ) ≤ W := by
        have h1024 : (2 : ℝ) ^ (10 : ℕ) = 1024 := by norm_num
        linarith only [h1024, hW0_ge_1024, hW_big]
      have hW10 : (2 : ℝ) ≤ W ^ ((1 : ℝ) / 10) := by
        have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ)) h2_10 (by norm_num : (0 : ℝ) ≤ 1 / 10)
        rw [← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_mul (by norm_num)] at h1
        norm_num at h1; exact h1
      linarith only [hL_lo, hW10]
    have hLW : L ≤ W := hL_hi.trans (Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num) |>.trans_eq (Real.rpow_one W))
    have hdom_D : ‖boxCenter d z_D W‖ + 12 * ((d : ℝ) * W) ≤ R / 16 := by
      have h1 : ‖boxCenter d z_D W‖ ≤ R / 64 := hz_D.trans (mul_le_mul_of_nonneg_right hcbox_64 hR_pos.le) |>.trans_eq (by ring)
      linarith only [h1, h12dW_64, hR_pos]
    have hdom_B : ‖boxCenter d z_B W‖ + 12 * ((d : ℝ) * W) ≤ R / 16 := by
      have h1 : ‖boxCenter d z_B W‖ ≤ R / 64 := hz_B.trans (mul_le_mul_of_nonneg_right hcbox_64 hR_pos.le) |>.trans_eq (by ring)
      linarith only [h1, h12dW_64, hR_pos]
    have hbox_R : ‖boxCenter d z_D W‖ + 4 * ((d : ℝ) * W) ≤ R / 4 := by linarith only [hdom_D, hdW_nn, hR_pos]
    have hdom_D6 : ‖boxCenter d z_D W‖ + 6 * ((d : ℝ) * W) ≤ R / 16 := by linarith only [hdom_D, hdW_nn]
    have hdom_B6 : ‖boxCenter d z_B W‖ + 6 * ((d : ℝ) * W) ≤ R / 16 := by linarith only [hdom_B, hdW_nn]
    have hD_sub4 : boxSet d z_D W ⊆ Metric.ball 0 (R / 4) := boxSet_subset_ball_quarter hd z_D hW_pos hbox_R
    have hzD_ext : ‖z_D‖ + (8 * (d : ℝ)) * W ≤ R / 16 := by
      have hdiff : ‖z_D - boxCenter d z_D W‖ ≤ (d : ℝ) * W := by
        have hmem : z_D ∈ boxSet d z_D W := fun i => ⟨le_rfl, by linarith only [hW_pos]⟩
        simpa [Metric.mem_closedBall, dist_eq_norm] using boxSet_subset_closedBall d z_D hW_pos.le hmem
      have htri := norm_add_le (z_D - boxCenter d z_D W) (boxCenter d z_D W)
      rw [sub_add_cancel] at htri
      have hassoc : (8 * (d : ℝ)) * W = 8 * ((d : ℝ) * W) := by ring
      rw [hassoc]; linarith only [htri, hdiff, hdom_D, hdW_nn]
    -- Invertible lifts `eT`, `eAD`
    obtain ⟨eT, heT, heT_inv, _⟩ :=
      clm_equiv_of_norm_sub_id_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hT_4
    obtain ⟨eAD, heAD, _, _⟩ :=
      clm_equiv_of_norm_sub_id_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hAD_4
    have hTinv2 : ‖eT.symm.toContinuousLinearMap‖ ≤ 2 := heT_inv.trans (by norm_num)
    have hT_lo : ∀ v : Ed d, (1 / 2 : ℝ) * ‖v‖ ≤ ‖eT v‖ := fun v => by
      have hd1 : ‖eT v - v‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
        have hsub_v : ‖eT v - v‖ = ‖(eT.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Ed d)) v‖ := rfl
        rw [hsub_v]
        exact ((eT.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Ed d)).le_opNorm v).trans
          (by rw [heT]; exact mul_le_mul_of_nonneg_right hT_4 (norm_nonneg v))
      have htri : ‖v‖ - ‖eT v‖ ≤ ‖eT v - v‖ := by simpa [norm_sub_rev] using norm_sub_norm_le v (eT v)
      linarith only [hd1, htri, norm_nonneg v]
    have hdet_eT : LinearMap.det eT.toLinearMap = 1 := by
      have : eT.toLinearMap = T.toLinearMap := congrArg ContinuousLinearMap.toLinearMap heT
      rw [this]; exact hdetT
    have hdet_eAD : LinearMap.det eAD.toLinearMap = 1 := by
      have : eAD.toLinearMap = A_D.toLinearMap := congrArg ContinuousLinearMap.toLinearMap heAD
      rw [this]; exact chartDist_det_eq_one d hd (huD_8.trans_lt (by norm_num))
    -- Exterior potential bounds on `D` (`extBox d z_D W = boxSet d z_D W`)
    obtain ⟨hP_int', hP_lb', hP_L1', hP_sgn'⟩ :=
      hC16 hN2 hx U z_D hW1 (by linarith only [h1024dW_R, hdW_nn]) hzD_ext
    have hbox_ext : extBox d z_D W = boxSet d z_D W := (boxSet_eq_extBox d z_D W).symm
    rw [hbox_ext] at hP_int' hP_lb' hP_L1' hP_sgn'
    -- `chartPts` truncation, flat replacement, and box count bounds
    have hE_pts_tr := hC15 U hR_ge1 M pts hsep_pts (R / 16) (R / 64) hR64_ge1 hCC z_D
      hL1 hLW hdW_64 hdom_D6 hbox_R
    have hE_pts_fl := hCfl U hR_ge1 M pts hsep_pts z_D hW1 hL1 huD_8 hAD_4 h2dW_8
    have hD_card := box_card_discrepancy hd hcsep_pos hρ_pos hC12_pos hC13'_pos hC13'
      hsep_pts hR64_ge1 hCC z_D hW1 hdW_64 hdom_D6
    have hB_card := box_card_discrepancy hd hcsep_pos hρ_pos hC12_pos hC13'_pos hC13'
      hsep_pts hR64_ge1 hCC z_B hW1 hdW_64 hdom_B6
    -- Lower bound `n ≥ (ρ/2) W^d` for every shift `v_sh ∈ boxSet d 0 W`
    have hZ_disc_half : C_Zcard * W ^ (d - 1) * Real.log (2 * W) ≤ (ρ_sph d / 2) * W ^ d := by
      have hlog_sqrt : Real.log (2 * W) ≤ 80 * W ^ ((1 : ℝ) / 2) :=
        (log_two_mul_le_rpow_40 hW1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num)) (by norm_num))
      have hW_half : 320 * C_Zcard / ρ_sph d ≤ W ^ ((1 : ℝ) / 2) := by
        have hsq_le : (320 * C_Zcard / ρ_sph d) ^ 2 ≤ W := by
          have h1 : (320 * C_Zcard / ρ_sph d) ^ 2 + 1 ≤ W_0 := (le_max_right _ _).trans (le_max_right _ _)
          linarith only [h1, hW_big]
        have h := Real.rpow_le_rpow (sq_nonneg _) hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast (320 * C_Zcard / ρ_sph d) 2, ← Real.rpow_mul (by positivity)] at h
        norm_num at h; exact h
      have h1 : C_Zcard * Real.log (2 * W) ≤ (ρ_sph d / 2) * W := by
        have h2 : C_Zcard * (80 * W ^ ((1 : ℝ) / 2)) ≤ (ρ_sph d / 2) * (W ^ ((1 : ℝ) / 2) * W ^ ((1 : ℝ) / 2)) := by
          have h3 : 80 * C_Zcard ≤ (ρ_sph d / 2) * W ^ ((1 : ℝ) / 2) := by
            have := mul_le_mul_of_nonneg_left hW_half hρ_pos.le
            have heq : ρ_sph d * (320 * C_Zcard / ρ_sph d) = 320 * C_Zcard := mul_div_cancel₀ _ hρ_pos.ne'
            linarith only [this, heq, hCZcard_pos]
          have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hW_pos.le ((1 : ℝ) / 2))
          linarith only [h4]
        have hWsq : W ^ ((1 : ℝ) / 2) * W ^ ((1 : ℝ) / 2) = W := by
          rw [← Real.rpow_add hW_pos]; norm_num
        rw [hWsq] at h2
        exact (mul_le_mul_of_nonneg_left hlog_sqrt hCZcard_pos.le).trans h2
      have hWd : W ^ d = W ^ (d - 1) * W := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      calc C_Zcard * W ^ (d - 1) * Real.log (2 * W)
          = W ^ (d - 1) * (C_Zcard * Real.log (2 * W)) := by ring
        _ ≤ W ^ (d - 1) * ((ρ_sph d / 2) * W) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hW_pos.le _)
        _ = (ρ_sph d / 2) * W ^ d := by rw [hWd]; ring
    -- Pointwise inequality for EVERY `v_sh ∈ boxSet d 0 W`
    have hpt_vsh : ∀ v_sh ∈ boxSet d 0 W,
        H_box d L A_D M pts (ρ_sph d) (boxSet d z_D W) ≤
          H_box d L A_D (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W eT v_sh) (ρ_sph d) (boxSet d z_D W) +
          2 * eucSigned d (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W eT v_sh) (ρ_sph d) (boxSet d z_D W)
            (extPot d N hd U x (boxSet d z_D W)) +
          (C15 + C15') * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 +
          (C_fl + C_fl') * (W / R) * W ^ d * L +
          C_rep * W ^ (d - 1) * (Real.log (2 * W)) ^ 3 := fun v_sh hv_sh => by
      have hsep_Z := shiftPts_separation hcsep_pos hsep_pts z_B z_D hW4 eT hT_lo v_sh
      have hZ_cnt := hCZc M pts hsep_pts (R / 16) (R / 64) hR64_ge1 hCC z_B z_D eT
        hW4 h2dW_64 hdom_B hdet_eT (by rw [heT]; exact hT_4) hv_sh
      have hZ_tr := hC15' U hR_ge1 (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W eT v_sh) hsep_Z
        (ρ_sph d) z_D hL1 hLW hbox_R (fun zc0 t B' ht1 htW _ hB' ψ hψ1 hψ2 hψ3 => hZ_cnt zc0 t B' ht1 htW hB' ψ hψ1 hψ2 hψ3)
      have hZ_fl := hCfl' U hR_ge1 (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W eT v_sh) hsep_Z
        z_D hW1 hL1 huD_8 hAD_4 h2dW_8
      have hZ_Φ := hCΦ U hR_ge1 (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W eT v_sh) hsep_Z
        z_D hW1 hbox_R hZ_cnt
      have hZ_card := hCZcard M pts hsep_pts (R / 16) (R / 64) hR64_ge1 hCC z_B z_D eT
        hW4 hdW_64 hdom_B6 hdet_eT (by rw [heT]; exact hT_4) hv_sh
      have heq_esZ : eucSigned d (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W eT v_sh)
            (ρ_sph d) (boxSet d z_D W) (fun _ => 1) =
          ((letI := Classical.decPred (fun q => shiftPts d pts z_B z_D W eT v_sh q ∈ boxSet d z_D W);
            (Finset.univ.filter (fun q => shiftPts d pts z_B z_D W eT v_sh q ∈ boxSet d z_D W)).card) : ℝ) -
            ρ_sph d * W ^ d := by
        unfold eucSigned
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, volume_boxSet d z_D hW_pos.le]
      rw [heq_esZ] at hZ_card
      have hn_lo : (ρ_sph d / 2) * W ^ d ≤ ((letI := Classical.decPred (fun q => shiftPts d pts z_B z_D W eT v_sh q ∈ boxSet d z_D W);
          (Finset.univ.filter (fun q => shiftPts d pts z_B z_D W eT v_sh q ∈ boxSet d z_D W)).card) : ℝ) := by
        have h1 := (abs_le.mp hZ_card).1; linarith only [h1, hZ_disc_half]
      have hdisc : |((letI := Classical.decPred (fun q => shiftPts d pts z_B z_D W eT v_sh q ∈ boxSet d z_D W);
            (Finset.univ.filter (fun q => shiftPts d pts z_B z_D W eT v_sh q ∈ boxSet d z_D W)).card) : ℝ) -
          ((letI := Classical.decPred (fun p => pts p ∈ boxSet d z_D W);
            (Finset.univ.filter (fun p => pts p ∈ boxSet d z_D W)).card) : ℝ)| ≤
          C_disc_tot * W ^ (d - 1) * Real.log (2 * W) := by
        have htr := abs_sub_le
          ((letI := Classical.decPred (fun q => shiftPts d pts z_B z_D W eT v_sh q ∈ boxSet d z_D W);
            (Finset.univ.filter (fun q => shiftPts d pts z_B z_D W eT v_sh q ∈ boxSet d z_D W)).card) : ℝ)
          (ρ_sph d * W ^ d)
          ((letI := Classical.decPred (fun p => pts p ∈ boxSet d z_D W);
            (Finset.univ.filter (fun p => pts p ∈ boxSet d z_D W)).card) : ℝ)
        rw [abs_sub_comm (ρ_sph d * W ^ d)] at htr
        dsimp only [C_disc_tot]
        linarith only [htr, hZ_card, hD_card]
      exact two_window_pointwise_shift_bound hd hN2 hx U hW4 hL1 hLW z_D z_B eT hT_lo
        hC15_pos hC15'_pos hCfl_pos hCfl'_pos hC16_pos hCQ_pos hCΦ_pos hCdisc_pos
        hD_sub4 hE_pts_tr hE_pts_fl hP_int' hP_lb' hP_L1' hP_sgn'
        (fun u hu => ⟨(hCQ U hR_pos z_D hW1 hbox_R u hu).1, (hCQ U hR_pos z_D hW1 hbox_R u hu).2.2⟩)
        hZ_tr hZ_fl hZ_Φ hn_lo hdisc
    -- Integrate over `v_sh ∈ boxSet d 0 W` and divide by `W^d`!
    obtain ⟨hH_int, hH_exp⟩ := hCsh M pts hsep_pts z_B z_D eT eAD hW4 hL1 hLW hdet_eT hdet_eAD
      (by rw [heT]; exact hT_4) (by rw [heAD]; exact hAD_4) (by rw [heAD, heT]; exact hAT_4)
    rw [heAD] at hH_int
    rw [heAD, heT] at hH_exp
    obtain ⟨hP_exp_int, hP_exp_le⟩ := shiftPts_extPot_expectation_bound hd hcsep_pos hCcard_pos hC16_pos
      hsep_pts z_B z_D hW4 eT hdet_eT hTinv2 hP_int' hP_L1' hB_card
    have hP2 : 2 * (W ^ (-(d : ℝ)) * ∫ v_sh in boxSet d 0 W,
          eucSigned d (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W eT v_sh) (ρ_sph d) (boxSet d z_D W)
            (extPot d N hd U x (boxSet d z_D W)) ∂volume) ≤
        C_ext_exp * W ^ (d - 1) * (Real.log (2 * W)) ^ 3 := by
      dsimp only [C_ext_exp, C_marg, pts]; linarith only [hP_exp_le]
    have hres := two_window_avg_of_pointwise hd hW1 hW2_R hL_lo hL_hi
      (add_nonneg hC15_pos.le hC15'_pos.le) (add_nonneg hCfl_pos.le hCfl'_pos.le) hCsh_pos.le
      (by dsimp only [C_rep]; positivity) (by dsimp only [C_ext_exp]; positivity)
      hH_int hH_exp hP_exp_int hP2 hpt_vsh
    have hC17_mul : C17_large * W ^ ((d : ℝ) - 1 / 20) ≤ C17 * W ^ ((d : ℝ) - 1 / 20) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hW_pos.le _)
    dsimp only [C17_large] at hC17_mul
    linarith only [hres, hC17_mul]
  · -- Small `1 ≤ W < W_0`: direct bound via `H_box_bound`
    push Not at hW_big
    have hdW_nn : 0 ≤ (d : ℝ) * W := mul_nonneg hd_pos.le hW_pos.le
    have hR_ge_big' : 1024 * ((d : ℝ) * W_0) ≤ R := by
      have hassoc : 1024 * (d : ℝ) * W_0 = 1024 * ((d : ℝ) * W_0) := by ring
      linarith only [hR_ge_big, hassoc]
    have hdW_le_dW0 : (d : ℝ) * W ≤ (d : ℝ) * W_0 := mul_le_mul_of_nonneg_left hW_big.le hd_pos.le
    have hdW_R64 : (d : ℝ) * W ≤ R / 64 := by linarith only [hR_ge_big', hdW_le_dW0, hdW_nn]
    have h6dW_64 : 6 * ((d : ℝ) * W) ≤ R / 64 := by linarith only [hR_ge_big', hdW_le_dW0, hdW_nn]
    have hdom_D : ‖boxCenter d z_D W‖ + 6 * ((d : ℝ) * W) ≤ R / 16 := by
      have h1 : ‖boxCenter d z_D W‖ ≤ R / 64 := hz_D.trans (mul_le_mul_of_nonneg_right hcbox_64 hR_pos.le) |>.trans_eq (by ring)
      linarith only [h1, h6dW_64, hR_pos]
    have hdom_B : ‖boxCenter d z_B W‖ + 6 * ((d : ℝ) * W) ≤ R / 16 := by
      have h1 : ‖boxCenter d z_B W‖ ≤ R / 64 := hz_B.trans (mul_le_mul_of_nonneg_right hcbox_64 hR_pos.le) |>.trans_eq (by ring)
      linarith only [h1, h6dW_64, hR_pos]
    have hH_D := hCH M pts hsep_pts (R / 16) (R / 64) hR64_ge1 hCC z_D k_L A_D hW1 hdW_R64 hdom_D hAD_4
    have hH_B := hCH M pts hsep_pts (R / 16) (R / 64) hR64_ge1 hCC z_B k_L (A_D.comp T) hW1 hdW_R64 hdom_B hAT_4
    have hW_pow : W ^ d ≤ W_0 ^ ((1 : ℝ) / 20) * W ^ ((d : ℝ) - 1 / 20) := by
      have h1 := Real.rpow_le_rpow hW_pos.le hW_big.le (by norm_num : (0 : ℝ) ≤ 1 / 20)
      have hEq : W ^ ((1 : ℝ) / 20) * W ^ ((d : ℝ) - 1 / 20) = W ^ d := by
        rw [← Real.rpow_add hW_pos, show (1 : ℝ) / 20 + ((d : ℝ) - 1 / 20) = (d : ℝ) by ring, Real.rpow_natCast]
      calc W ^ d = W ^ ((1 : ℝ) / 20) * W ^ ((d : ℝ) - 1 / 20) := hEq.symm
        _ ≤ W_0 ^ ((1 : ℝ) / 20) * W ^ ((d : ℝ) - 1 / 20) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hW_pos.le _)
    have hC_sm : 2 * C_H * W ^ d ≤ C17 * W ^ ((d : ℝ) - 1 / 20) := by
      have h1 := mul_le_mul_of_nonneg_left hW_pow (by positivity : 0 ≤ 2 * C_H)
      have h2 : C17_small * W ^ ((d : ℝ) - 1 / 20) ≤ C17 * W ^ ((d : ℝ) - 1 / 20) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hW_pos.le _)
      dsimp only [C17_small] at h2
      linarith only [h1, h2]
    have hD_hi := (abs_le.mp hH_D).2
    have hB_lo := (abs_le.mp hH_B).1
    linarith only [hD_hi, hB_lo, hC_sm]

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorRepair
