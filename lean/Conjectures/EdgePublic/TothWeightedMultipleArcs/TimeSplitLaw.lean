import Mathlib
import Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgBridgePrep
import Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonCylinder
import Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
import Conjectures.EdgePublic.TothWeightedMultipleArcs.MultiArcRewireMain

/-!
  Step 3 for `TothWeightedMultipleArcs`:
  1. `err_le_edit_mul_split`: edit-reduction + signed `Y = Y₊ - Y₋` split reducing `err` to
     nonnegative `multiArcDev` at the unedited endpoint `endp w`.
  2. `multiArcDev_trunc_error`: truncating `localY` to `(s, t_end]` costs `≤ M^2 * r * s` in `L^2`.
  3. `integral_perm0_post`: exact independence of the `(0, s]` permutation `σ₀ w` from the
     `(s, t_end]` σ-algebra `m_post` (proved via π-λ + `Measurable.ennreal_induction`),
     yielding `∫ w, H (σ₀ w) w ∂ρ = ∫ w, TorusModel.avg d l s (fun τ₀ => H τ₀ w) ∂ρ`.
  4. `integral_multiArcDev_sq_rewire_bound`: applies Q25 at `s = u_q_param d l` and
     `unifK_multiArcDev_sq_le`, eliminating `σ₀` and reducing the entire `L^2` error to
     `1/G^2` + `TorusModel.avg d l t_end` terms + the `partTotalWeight` `L^2` error.
-/

namespace TothWeightedMultipleArcs.TimeSplitLaw

open Finset MeasureTheory
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonCylinder
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
open Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgBridgePrep
open TothWeightedMultipleArcs.EditReduction
open TothWeightedMultipleArcs.GridArcRewire
open TothWeightedMultipleArcs.MultiArcBound
open TothWeightedMultipleArcs.MultiArcRewireMain
open scoped BigOperators Classical

noncomputable section

section EditAndSplit

lemma integrable_finset_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α ℝ μ
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma permLen_eq_torusLen {d l : ℕ} (σ : Equiv.Perm (TorusModel.X d l)) (x : TorusModel.X d l) :
    permLen σ x = TorusModel.len d l σ x := by
  rw [ArcDiscrepancyFejer.len_eq_cycleLen d l σ x]; rfl

lemma permArc_eq_arcP {d l : ℕ} (σ : Equiv.Perm (TorusModel.X d l)) (x : TorusModel.X d l) (n : ℕ) :
    permArc σ x n = arcP d l σ x n := rfl

lemma multiArcDev_nonneg {d l j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ) (η : ℝ) (μ : FinPart j → ℝ) :
    0 ≤ multiArcDev σ shiftA w η μ := by
  unfold multiArcDev
  exact Real.sSup_nonneg fun _ ⟨_, _, _, hv⟩ => hv ▸ abs_nonneg _

lemma multiArcDev_bddAbove {d l j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ) {M_w : ℝ} (hw_sum : ∑ z : TorusModel.X d l, |w z| ≤ M_w)
    {η : ℝ} (hη_lo : 1 / 8 ≤ η) (μ : FinPart j → ℝ) (hμ_sum : ∑ Pt : FinPart j, |μ Pt| ≤ M_w) :
    BddAbove {v : ℝ | ∃ (xs : Fin j → TorusModel.X d l) (ns : Fin j → ℕ),
      (∀ i, ns i ≤ TorusModel.len d l σ (xs i)) ∧
      let I := fun i => arcP d l σ (xs i) (ns i)
      v = |(∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then w z else 0) -
           (∑ Pt : FinPart j, μ Pt * ∏ B ∈ Pt.val,
             ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
               (η * (TorusModel.V d l : ℝ)))|} := by
  have hη_pos : 0 < η := by linarith
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
    simp [TorusModel.X, TorusModel.V, ZMod.card]
  refine ⟨M_w + M_w * 8 ^ j, ?_⟩
  rintro v ⟨xs, ns, _, rfl⟩
  set I := fun i => arcP d l σ (xs i) (ns i)
  have h1 : |∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then w z else 0| ≤ M_w := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun z _ => ?_).trans hw_sum
    split_ifs; exact le_rfl; rw [abs_zero]; exact abs_nonneg _
  have h2 : |∑ Pt : FinPart j, μ Pt * ∏ B ∈ Pt.val,
      ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
        (η * (TorusModel.V d l : ℝ))| ≤ M_w * 8 ^ j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper : ∀ Pt : FinPart j,
        |μ Pt * ∏ B ∈ Pt.val,
          ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
            (η * (TorusModel.V d l : ℝ))| ≤ |μ Pt| * 8 ^ j := by
      intro Pt
      have hprod_nn : 0 ≤ ∏ B ∈ Pt.val,
          ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
            (η * (TorusModel.V d l : ℝ)) := Finset.prod_nonneg fun _ _ => by positivity
      rw [abs_mul, abs_of_nonneg hprod_nn]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hfac : ∀ B ∈ Pt.val,
          ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
            (η * (TorusModel.V d l : ℝ)) ≤ 8 := fun B _ => by
        have hc : ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) ≤
            (TorusModel.V d l : ℝ) := by
          exact_mod_cast (Finset.card_le_univ _).trans_eq hcardV
        rw [div_le_iff₀ (mul_pos hη_pos hV_pos)]; nlinarith
      have hprod : ∏ B ∈ Pt.val,
          ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
            (η * (TorusModel.V d l : ℝ)) ≤ ∏ _B ∈ Pt.val, (8 : ℝ) := by
        have hgen : ∀ S : Finset (Finset (Fin j)),
            (∀ B ∈ S, ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
              (η * (TorusModel.V d l : ℝ)) ≤ 8) →
            ∏ B ∈ S, ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
              (η * (TorusModel.V d l : ℝ)) ≤ ∏ _B ∈ S, (8 : ℝ) := by
          intro S; induction S using Finset.induction_on with
          | empty => intro _; simp
          | @insert a s ha ih =>
            intro hS
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hS a (Finset.mem_insert_self a s))
              (ih fun B hB => hS B (Finset.mem_insert_of_mem hB))
              (Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)
        exact hgen Pt.val hfac
      calc _ ≤ ∏ _B ∈ Pt.val, (8 : ℝ) := hprod
        _ = (8 : ℝ) ^ Pt.val.card := by simp
        _ ≤ 8 ^ j := pow_le_pow_right₀ (by norm_num) (part_card_le Pt)
    calc _ ≤ ∑ Pt : FinPart j, |μ Pt| * 8 ^ j := Finset.sum_le_sum fun Pt _ => hper Pt
      _ = (∑ Pt : FinPart j, |μ Pt|) * 8 ^ j := (Finset.sum_mul _ _ _).symm
      _ ≤ M_w * 8 ^ j := mul_le_mul_of_nonneg_right hμ_sum (by positivity)
  have htri := abs_sub (∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then w z else 0)
    (∑ Pt : FinPart j, μ Pt * ∏ B ∈ Pt.val,
      ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
        (η * (TorusModel.V d l : ℝ)))
  linarith

lemma multiArcDev_le_bound {d l j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ) {M_w : ℝ} (hMw_nn : 0 ≤ M_w)
    (hw_sum : ∑ z : TorusModel.X d l, |w z| ≤ M_w)
    {η : ℝ} (hη_lo : 1 / 8 ≤ η) (μ : FinPart j → ℝ) (hμ_sum : ∑ Pt : FinPart j, |μ Pt| ≤ M_w) :
    multiArcDev σ shiftA w η μ ≤ M_w + M_w * 8 ^ j := by
  unfold multiArcDev
  have hne : {v : ℝ | ∃ (xs : Fin j → TorusModel.X d l) (ns : Fin j → ℕ),
      (∀ i, ns i ≤ TorusModel.len d l σ (xs i)) ∧
      let I := fun i => arcP d l σ (xs i) (ns i)
      v = |(∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then w z else 0) -
           (∑ Pt : FinPart j, μ Pt * ∏ B ∈ Pt.val,
             ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
               (η * (TorusModel.V d l : ℝ)))|}.Nonempty :=
    ⟨_, fun _ => 0, fun _ => 0, fun _ => Nat.zero_le _, rfl⟩
  have hη_pos : 0 < η := by linarith
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
    simp [TorusModel.X, TorusModel.V, ZMod.card]
  refine csSup_le hne ?_
  rintro v ⟨xs, ns, _, rfl⟩
  set I := fun i => arcP d l σ (xs i) (ns i)
  have h1 : |∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then w z else 0| ≤ M_w := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun z _ => ?_).trans hw_sum
    split_ifs; exact le_rfl; rw [abs_zero]; exact abs_nonneg _
  have h2 : |∑ Pt : FinPart j, μ Pt * ∏ B ∈ Pt.val,
      ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
        (η * (TorusModel.V d l : ℝ))| ≤ M_w * 8 ^ j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper : ∀ Pt : FinPart j,
        |μ Pt * ∏ B ∈ Pt.val,
          ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
            (η * (TorusModel.V d l : ℝ))| ≤ |μ Pt| * 8 ^ j := by
      intro Pt
      have hprod_nn : 0 ≤ ∏ B ∈ Pt.val,
          ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
            (η * (TorusModel.V d l : ℝ)) := Finset.prod_nonneg fun _ _ => by positivity
      rw [abs_mul, abs_of_nonneg hprod_nn]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hfac : ∀ B ∈ Pt.val,
          ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
            (η * (TorusModel.V d l : ℝ)) ≤ 8 := fun B _ => by
        have hc : ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) ≤
            (TorusModel.V d l : ℝ) := by
          exact_mod_cast (Finset.card_le_univ _).trans_eq hcardV
        rw [div_le_iff₀ (mul_pos hη_pos hV_pos)]; nlinarith
      have hprod : ∏ B ∈ Pt.val,
          ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
            (η * (TorusModel.V d l : ℝ)) ≤ ∏ _B ∈ Pt.val, (8 : ℝ) := by
        have hgen : ∀ S : Finset (Finset (Fin j)),
            (∀ B ∈ S, ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
              (η * (TorusModel.V d l : ℝ)) ≤ 8) →
            ∏ B ∈ S, ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
              (η * (TorusModel.V d l : ℝ)) ≤ ∏ _B ∈ S, (8 : ℝ) := by
          intro S; induction S using Finset.induction_on with
          | empty => intro _; simp
          | @insert a s ha ih =>
            intro hS
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hS a (Finset.mem_insert_self a s))
              (ih fun B hB => hS B (Finset.mem_insert_of_mem hB))
              (Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)
        exact hgen Pt.val hfac
      calc _ ≤ ∏ _B ∈ Pt.val, (8 : ℝ) := hprod
        _ = (8 : ℝ) ^ Pt.val.card := by simp
        _ ≤ 8 ^ j := pow_le_pow_right₀ (by norm_num) (part_card_le Pt)
    calc _ ≤ ∑ Pt : FinPart j, |μ Pt| * 8 ^ j := Finset.sum_le_sum fun Pt _ => hper Pt
      _ = (∑ Pt : FinPart j, |μ Pt|) * 8 ^ j := (Finset.sum_mul _ _ _).symm
      _ ≤ M_w * 8 ^ j := mul_le_mul_of_nonneg_right hμ_sum (by positivity)
  have htri := abs_sub (∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then w z else 0)
    (∑ Pt : FinPart j, μ Pt * ∏ B ∈ Pt.val,
      ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
        (η * (TorusModel.V d l : ℝ)))
  linarith

/-- Perturbation bound on `multiArcDev` with respect to the weight `w`. -/
lemma abs_multiArcDev_sub_le {d l j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w₁ w₂ : TorusModel.X d l → ℝ) {M_w : ℝ}
    (hw₁ : ∑ z : TorusModel.X d l, |w₁ z| ≤ M_w)
    (hw₂ : ∑ z : TorusModel.X d l, |w₂ z| ≤ M_w)
    {η : ℝ} (hη_lo : 1 / 8 ≤ η) (μ : FinPart j → ℝ) (hμ_sum : ∑ Pt : FinPart j, |μ Pt| ≤ M_w) :
    |multiArcDev σ shiftA w₁ η μ - multiArcDev σ shiftA w₂ η μ| ≤
      ∑ z : TorusModel.X d l, |w₁ z - w₂ z| := by
  have hone : ∀ (u v : TorusModel.X d l → ℝ),
      (∑ z : TorusModel.X d l, |v z| ≤ M_w) →
      multiArcDev σ shiftA u η μ ≤ multiArcDev σ shiftA v η μ + ∑ z : TorusModel.X d l, |u z - v z| := by
    intro u v hv_sum
    unfold multiArcDev
    have hne : {r : ℝ | ∃ (xs : Fin j → TorusModel.X d l) (ns : Fin j → ℕ),
        (∀ i, ns i ≤ TorusModel.len d l σ (xs i)) ∧
        let I := fun i => arcP d l σ (xs i) (ns i)
        r = |(∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then u z else 0) -
             (∑ Pt : FinPart j, μ Pt * ∏ B ∈ Pt.val,
               ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
                 (η * (TorusModel.V d l : ℝ)))|}.Nonempty :=
      ⟨_, fun _ => 0, fun _ => 0, fun _ => Nat.zero_le _, rfl⟩
    refine csSup_le hne ?_
    rintro r ⟨xs, ns, hns, rfl⟩
    set I := fun i => arcP d l σ (xs i) (ns i)
    set R := ∑ Pt : FinPart j, μ Pt * ∏ B ∈ Pt.val,
      ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
        (η * (TorusModel.V d l : ℝ))
    have hle_v : |(∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then v z else 0) - R| ≤
        multiArcDev σ shiftA v η μ :=
      le_csSup (multiArcDev_bddAbove σ shiftA v hv_sum hη_lo μ hμ_sum) ⟨xs, ns, hns, rfl⟩
    unfold multiArcDev at hle_v
    have hdiff : |(∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then u z else 0) -
        (∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then v z else 0)| ≤
        ∑ z : TorusModel.X d l, |u z - v z| := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      split_ifs; exact le_rfl; rw [sub_self, abs_zero]; exact abs_nonneg _
    have htri := abs_add_le
      ((∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then u z else 0) -
        (∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then v z else 0))
      ((∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then v z else 0) - R)
    have hrew : ((∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then u z else 0) -
        (∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then v z else 0)) +
        ((∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then v z else 0) - R) =
        (∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then u z else 0) - R := by ring
    rw [hrew] at htri
    linarith
  rw [abs_sub_le_iff]
  refine ⟨by linarith [hone w₁ w₂ hw₂], ?_⟩
  have hsym : ∑ z : TorusModel.X d l, |w₂ z - w₁ z| = ∑ z : TorusModel.X d l, |w₁ z - w₂ z| :=
    Finset.sum_congr rfl fun z _ => abs_sub_comm _ _
  linarith [hone w₂ w₁ hw₁, hsym]

/-- Edit reduction + positive/negative weight split: the `h`-edited supremum `err` is bounded by
`(h + 1)^j * (multiArcDev(w_pos, μ_pos) + multiArcDev(w_neg, μ_neg))`. -/
theorem err_le_edit_mul_split {d l j h : ℕ} (endp_w : Equiv.Perm (TorusModel.X d l))
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w_pos w_neg : TorusModel.X d l → ℝ) {M_w : ℝ}
    (hw_pos_sum : ∑ z : TorusModel.X d l, |w_pos z| ≤ M_w)
    (hw_neg_sum : ∑ z : TorusModel.X d l, |w_neg z| ≤ M_w)
    {η : ℝ} (hη_lo : 1 / 8 ≤ η)
    (μ_pos μ_neg : FinPart j → ℝ)
    (hμ_pos_sum : ∑ Pt : FinPart j, |μ_pos Pt| ≤ M_w)
    (hμ_neg_sum : ∑ Pt : FinPart j, |μ_neg Pt| ≤ M_w) :
    sSup {v : ℝ | ∃ σ : Equiv.Perm (TorusModel.X d l),
      (Finset.univ.filter (fun x => σ x ≠ endp_w x)).card ≤ h ∧
      ∃ I : Fin j → Finset (TorusModel.X d l),
        (∀ i, ∃ (x : TorusModel.X d l) (n : ℕ), n ≤ TorusModel.V d l ∧
          I i = (Finset.range n).image (fun k => Nat.iterate (σ : TorusModel.X d l → TorusModel.X d l) k x)) ∧
        v = |(∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then w_pos z - w_neg z else 0) -
             (∑ Pt : FinPart j, (μ_pos Pt - μ_neg Pt) * ∏ B ∈ Pt.val,
               ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
                 (η * (TorusModel.V d l : ℝ)))|} ≤
      ((h + 1 : ℝ) ^ j) *
        (multiArcDev endp_w shiftA w_pos η μ_pos + multiArcDev endp_w shiftA w_neg η μ_neg) := by
  have hne : {v : ℝ | ∃ σ : Equiv.Perm (TorusModel.X d l),
      (Finset.univ.filter (fun x => σ x ≠ endp_w x)).card ≤ h ∧
      ∃ I : Fin j → Finset (TorusModel.X d l),
        (∀ i, ∃ (x : TorusModel.X d l) (n : ℕ), n ≤ TorusModel.V d l ∧
          I i = (Finset.range n).image (fun k => Nat.iterate (σ : TorusModel.X d l → TorusModel.X d l) k x)) ∧
        v = |(∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then w_pos z - w_neg z else 0) -
             (∑ Pt : FinPart j, (μ_pos Pt - μ_neg Pt) * ∏ B ∈ Pt.val,
               ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
                 (η * (TorusModel.V d l : ℝ)))|}.Nonempty := by
    refine ⟨_, endp_w, by simp, fun _ => ∅, fun _ => ⟨0, 0, Nat.zero_le _, by simp⟩, rfl⟩
  refine csSup_le hne ?_
  rintro v ⟨σ, hedit, I, hI, rfl⟩
  -- Decompose each `σ`-arc `I i` into `h + 1` pairwise disjoint `endp_w`-arcs `J i m`:
  have hdecomp_i : ∀ i : Fin j, ∃ (xs : Fin (h + 1) → TorusModel.X d l) (ns : Fin (h + 1) → ℕ),
      (∀ m, ns m ≤ TorusModel.len d l endp_w (xs m)) ∧
      Pairwise (fun m₁ m₂ => Disjoint (arcP d l endp_w (xs m₁) (ns m₁)) (arcP d l endp_w (xs m₂) (ns m₂))) ∧
      I i = Finset.univ.biUnion (fun m => arcP d l endp_w (xs m) (ns m)) := by
    intro i
    rcases hI i with ⟨x, n, _, hIi⟩
    have hdec := decompose_edited_arc endp_w σ h hedit x n
    rcases hdec with ⟨xs, ns, hns, hdj, heq⟩
    refine ⟨xs, ns, fun m => (permLen_eq_torusLen endp_w (xs m)) ▸ hns m, hdj, ?_⟩
    rw [hIi]; exact heq
  choose xs ns hns hdisj hIeq using hdecomp_i
  let J : Fin j → Fin (h + 1) → Finset (TorusModel.X d l) := fun i m => arcP d l endp_w (xs i m) (ns i m)
  have hI_bi : I = fun i => Finset.univ.biUnion (J i) := funext hIeq
  rw [hI_bi]
  have hlhs_split :
      (∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ Finset.univ.biUnion (J i) then w_pos z - w_neg z else 0) =
      (∑ f : Fin j → Fin (h + 1), ∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ J i (f i) then w_pos z else 0) -
      (∑ f : Fin j → Fin (h + 1), ∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ J i (f i) then w_neg z else 0) := by
    rw [← lhs_biUnion shiftA w_pos J hdisj, ← lhs_biUnion shiftA w_neg J hdisj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  have hrhs_split :
      (∑ Pt : FinPart j, (μ_pos Pt - μ_neg Pt) * ∏ B ∈ Pt.val,
        ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ Finset.univ.biUnion (J i))).card : ℝ) /
          (η * (TorusModel.V d l : ℝ))) =
      (∑ f : Fin j → Fin (h + 1), ∑ Pt : FinPart j, μ_pos Pt * ∏ B ∈ Pt.val,
        ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ J i (f i))).card : ℝ) /
          (η * (TorusModel.V d l : ℝ))) -
      (∑ f : Fin j → Fin (h + 1), ∑ Pt : FinPart j, μ_neg Pt * ∏ B ∈ Pt.val,
        ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ J i (f i))).card : ℝ) /
          (η * (TorusModel.V d l : ℝ))) := by
    have hpb : ∀ Pt : FinPart j,
        (∏ B ∈ Pt.val,
          ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ Finset.univ.biUnion (J i))).card : ℝ) /
            (η * (TorusModel.V d l : ℝ))) =
        ∑ f : Fin j → Fin (h + 1), ∏ B ∈ Pt.val,
          ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ J i (f i))).card : ℝ) /
            (η * (TorusModel.V d l : ℝ)) := fun Pt =>
      prod_blocks_biUnion Pt.val Pt.property.2 (η * (TorusModel.V d l : ℝ)) J hdisj
    simp_rw [hpb, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_comm
    · exact Finset.sum_comm
  rw [hlhs_split, hrhs_split]
  rw [show (∑ f : Fin j → Fin (h + 1), ∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ J i (f i) then w_pos z else 0) -
        (∑ f : Fin j → Fin (h + 1), ∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ J i (f i) then w_neg z else 0) -
        ((∑ f : Fin j → Fin (h + 1), ∑ Pt : FinPart j, μ_pos Pt * ∏ B ∈ Pt.val,
          ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ J i (f i))).card : ℝ) /
            (η * (TorusModel.V d l : ℝ))) -
        (∑ f : Fin j → Fin (h + 1), ∑ Pt : FinPart j, μ_neg Pt * ∏ B ∈ Pt.val,
          ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ J i (f i))).card : ℝ) /
            (η * (TorusModel.V d l : ℝ)))) =
      ∑ f : Fin j → Fin (h + 1),
        (((∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ J i (f i) then w_pos z else 0) -
          (∑ Pt : FinPart j, μ_pos Pt * ∏ B ∈ Pt.val,
            ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ J i (f i))).card : ℝ) /
              (η * (TorusModel.V d l : ℝ)))) -
        ((∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ J i (f i) then w_neg z else 0) -
          (∑ Pt : FinPart j, μ_neg Pt * ∏ B ∈ Pt.val,
            ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ J i (f i))).card : ℝ) /
              (η * (TorusModel.V d l : ℝ))))) by
        simp only [Finset.sum_sub_distrib]; ring]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_f : ∀ f : Fin j → Fin (h + 1),
      |((∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ J i (f i) then w_pos z else 0) -
          (∑ Pt : FinPart j, μ_pos Pt * ∏ B ∈ Pt.val,
            ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ J i (f i))).card : ℝ) /
              (η * (TorusModel.V d l : ℝ)))) -
        ((∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ J i (f i) then w_neg z else 0) -
          (∑ Pt : FinPart j, μ_neg Pt * ∏ B ∈ Pt.val,
            ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ J i (f i))).card : ℝ) /
              (η * (TorusModel.V d l : ℝ))))| ≤
        multiArcDev endp_w shiftA w_pos η μ_pos + multiArcDev endp_w shiftA w_neg η μ_neg := by
    intro f
    have hp : |(∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ J i (f i) then w_pos z else 0) -
        (∑ Pt : FinPart j, μ_pos Pt * ∏ B ∈ Pt.val,
          ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ J i (f i))).card : ℝ) /
            (η * (TorusModel.V d l : ℝ)))| ≤ multiArcDev endp_w shiftA w_pos η μ_pos :=
      le_csSup (multiArcDev_bddAbove endp_w shiftA w_pos hw_pos_sum hη_lo μ_pos hμ_pos_sum)
        ⟨fun i => xs i (f i), fun i => ns i (f i), fun i => hns i (f i), rfl⟩
    have hn : |(∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ J i (f i) then w_neg z else 0) -
        (∑ Pt : FinPart j, μ_neg Pt * ∏ B ∈ Pt.val,
          ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ J i (f i))).card : ℝ) /
            (η * (TorusModel.V d l : ℝ)))| ≤ multiArcDev endp_w shiftA w_neg η μ_neg :=
      le_csSup (multiArcDev_bddAbove endp_w shiftA w_neg hw_neg_sum hη_lo μ_neg hμ_neg_sum)
        ⟨fun i => xs i (f i), fun i => ns i (f i), fun i => hns i (f i), rfl⟩
    exact (abs_sub _ _).trans (add_le_add hp hn)
  calc _ ≤ ∑ _f : Fin j → Fin (h + 1),
          (multiArcDev endp_w shiftA w_pos η μ_pos + multiArcDev endp_w shiftA w_neg η μ_neg) :=
        Finset.sum_le_sum fun f _ => hper_f f
    _ = ((h + 1 : ℝ) ^ j) *
          (multiArcDev endp_w shiftA w_pos η μ_pos + multiArcDev endp_w shiftA w_neg η μ_neg) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; rfl

end EditAndSplit

section IndependenceAndTimeSplit

/-- Post-`s` σ-algebra generated by finite cylinder intersections of `num u A` for `A ⊆ Set.Ioc s t_end`. -/
def GenPost {d l : ℕ} {W0 : Type} (num : TorusModel.E d l → Set ℝ → W0 → ℕ) (s t_end : ℝ) :
    Set (Set W0) :=
  {S | ∃ (m : ℕ) (u : Fin m → TorusModel.E d l) (A : Fin m → Set ℝ) (k : Fin m → ℕ),
    (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc s t_end) ∧
    S = {w | ∀ i, num (u i) (A i) w = k i}}

def mPost {d l : ℕ} {W0 : Type} (num : TorusModel.E d l → Set ℝ → W0 → ℕ) (s t_end : ℝ) :
    MeasurableSpace W0 :=
  MeasurableSpace.generateFrom (GenPost num s t_end)

lemma isPiSystem_GenPost {d l : ℕ} {W0 : Type}
    (num : TorusModel.E d l → Set ℝ → W0 → ℕ) (s t_end : ℝ) :
    IsPiSystem (GenPost num s t_end) := by
  rintro S₁ ⟨m₁, u₁, A₁, k₁, hA₁, rfl⟩ S₂ ⟨m₂, u₂, A₂, k₂, hA₂, rfl⟩ _
  refine ⟨m₁ + m₂, Fin.append u₁ u₂, Fin.append A₁ A₂, Fin.append k₁ k₂, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simpa [Fin.append_left] using hA₁ i₁
    · simpa [Fin.append_right] using hA₂ i₂
  · ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · simpa [Fin.append_left] using h1 i₁
      · simpa [Fin.append_right] using h2 i₂
    · intro hall
      exact ⟨fun i₁ => by simpa [Fin.append_left] using hall (Fin.castAdd m₂ i₁),
             fun i₂ => by simpa [Fin.append_right] using hall (Fin.natAdd m₁ i₂)⟩

lemma univ_mem_GenPost {d l : ℕ} {W0 : Type}
    (num : TorusModel.E d l → Set ℝ → W0 → ℕ) (s t_end : ℝ) :
    Set.univ ∈ GenPost num s t_end :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by ext w; simp⟩

lemma mPost_le {d l : ℕ} {W0 : Type} [m0 : MeasurableSpace W0]
    (num : TorusModel.E d l → Set ℝ → W0 → ℕ) (s t_end : ℝ)
    (hMeas : ∀ u A, MeasurableSet A → Measurable (fun w => num u A w)) :
    mPost num s t_end ≤ m0 := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro S ⟨m, u, A, k, hA, rfl⟩
  have heq : {w | ∀ i, num (u i) (A i) w = k i} = ⋂ i : Fin m, {w | num (u i) (A i) w = k i} := by
    ext w; simp
  rw [heq]
  exact MeasurableSet.iInter fun i => hMeas (u i) (A i) (hA i).1 (measurableSet_singleton (k i))

lemma measurable_num_mPost {d l : ℕ} {W0 : Type}
    (num : TorusModel.E d l → Set ℝ → W0 → ℕ) (s t_end : ℝ)
    (u : TorusModel.E d l) {A : Set ℝ} (hAm : MeasurableSet A) (hAsub : A ⊆ Set.Ioc s t_end) :
    Measurable[mPost num s t_end] (fun w => num u A w) := by
  intro S _
  have hpre : (fun w => num u A w) ⁻¹' S = ⋃ k : {k : ℕ // k ∈ S}, {w | num u A w = k.1} := by
    ext w; simp
  rw [hpre]
  refine @MeasurableSet.iUnion _ _ (mPost num s t_end) _ _ fun k => ?_
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨1, fun _ => u, fun _ => A, fun _ => k.1, fun _ => ⟨hAm, hAsub⟩, ?_⟩
  ext w; simp

/-- `endp w = σ₁ w * σ₀ w` for the split at `s`. -/
lemma endp_eq_mul_split {d l : ℕ} (N : ℕ) (e : ℕ → TorusModel.E d l) (t : ℕ → ℝ) (s : ℝ)
    (hOrd : ∀ k, k < N → ∀ j, j < k → t j < t k) :
    let n₀ := ((Finset.range N).filter (fun k => t k ≤ s)).card
    let σ₀ := ((List.range n₀).map (fun k => TorusModel.step d l (e k))).reverse.prod
    let σ₁ := ((List.range (N - n₀)).map (fun k => TorusModel.step d l (e (n₀ + k)))).reverse.prod
    ((List.range N).map (fun k => TorusModel.step d l (e k))).reverse.prod = σ₁ * σ₀ := by
  intro n₀ σ₀ σ₁
  have hn₀_le : n₀ ≤ N := (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)
  have hN : N = n₀ + (N - n₀) := (Nat.add_sub_of_le hn₀_le).symm
  conv_lhs => rw [hN]
  rw [List.range_add, List.map_append, List.reverse_append, List.prod_append, List.map_map]
  rfl

/-- `σ₁ w` is `mPost`-measurable because `hOrd` has strictly increasing times so every `w`
separates its `(s, t_end]` bells at some finite slice mesh `M ≥ 1`. -/
lemma measurable_perm1_mPost {d l : ℕ} (hd : 0 < d) {s t_end : ℝ} (hs0 : 0 < s) (hs_lt : s < t_end)
    {W0 : Type} (N : W0 → ℕ) (e : W0 → ℕ → TorusModel.E d l) (t : W0 → ℕ → ℝ)
    (hOrd : ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ t_end ∧ ∀ j, j < k → t w j < t w k) :
    let num : TorusModel.E d l → Set ℝ → W0 → ℕ := fun u A w =>
      ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card
    let n₀ : W0 → ℕ := fun w => ((Finset.range (N w)).filter (fun k => t w k ≤ s)).card
    let σ₁ : W0 → Equiv.Perm (TorusModel.X d l) := fun w =>
      ((List.range (N w - n₀ w)).map (fun k => TorusModel.step d l (e w (n₀ w + k)))).reverse.prod
    ∀ τ₁ : Equiv.Perm (TorusModel.X d l), MeasurableSet[mPost num s t_end] {w | σ₁ w = τ₁} := by
  intro num n₀ σ₁ τ₁
  have hlen : 0 < t_end - s := sub_pos.mpr hs_lt
  -- Word cylinder for `(s, t_end]`:
  let cyl1 (n : ℕ) (f : Fin n → TorusModel.E d l) : Set W0 :=
    {w | N w - n₀ w = n ∧ ∀ j : Fin n, e w (n₀ w + j.val) = f j}
  -- Slice event at mesh `M + 1` matching word `(n, f)` with at most 1 bell per slice:
  let sliceEvt1 (M n : ℕ) (f : Fin n → TorusModel.E d l) (S : Finset (Fin (M + 1))) (hS : S.card = n) :
      Set W0 :=
    {w | ∀ (m : Fin (M + 1)) (u : TorusModel.E d l),
      num u (subSlice s (t_end - s) (M + 1) m) w =
        if ∃ j : Fin n, S.orderEmbOfFin hS j = m ∧ f j = u then 1 else 0}
  have hslice_meas : ∀ M n f S hS, MeasurableSet[mPost num s t_end] (sliceEvt1 M n f S hS) := by
    intro M n f S hS
    have heq : sliceEvt1 M n f S hS =
        ⋂ (m : Fin (M + 1)), ⋂ (u : TorusModel.E d l),
          {w | num u (subSlice s (t_end - s) (M + 1) m) w =
            if ∃ j : Fin n, S.orderEmbOfFin hS j = m ∧ f j = u then 1 else 0} := by
      ext w; simp [sliceEvt1]
    rw [heq]
    refine @MeasurableSet.iInter _ _ (mPost num s t_end) _ _ fun m =>
      @MeasurableSet.iInter _ _ (mPost num s t_end) _ _ fun u => ?_
    have hsub : subSlice s (t_end - s) (M + 1) m ⊆ Set.Ioc s t_end := by
      have h := subSlice_subset s (t_end - s) hlen (Nat.succ_pos M) m
      rwa [add_sub_cancel] at h
    exact measurable_num_mPost num s t_end u (measurableSet_subSlice s (t_end - s) (M + 1) m) hsub
      (measurableSet_singleton _)
  -- Helper: for any `w`, `k < N w` satisfies `t w k ∈ Ioc s t_end ↔ n₀ w ≤ k`:
  have hpost_iff : ∀ (w : W0) (k : ℕ) (hk : k < N w), s < t w k ↔ n₀ w ≤ k := by
    intro w k hk
    constructor
    · intro hgt
      have hsub : (Finset.range (N w)).filter (fun r => t w r ≤ s) ⊆ Finset.range k := fun r hr => by
        rcases Finset.mem_filter.mp hr with ⟨hrN, hrt⟩
        refine Finset.mem_range.mpr ?_
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
        · linarith
        · have := (hOrd w r (Finset.mem_range.mp hrN)).2.2 k hlt; linarith
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range k)
    · intro hle
      by_contra hnot
      have htle : t w k ≤ s := not_lt.mp hnot
      have hsub : Finset.range (k + 1) ⊆ (Finset.range (N w)).filter (fun r => t w r ≤ s) := fun r hr => by
        have hrk := Finset.mem_range.mp hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrk) with rfl | hlt
        · exact htle
        · exact le_trans ((hOrd w k hk).2.2 r hlt).le htle
      have hc := Finset.card_le_card hsub
      rw [Finset.card_range] at hc
      dsimp only [n₀] at hle; omega
  have hcyl_eq : ∀ n f, cyl1 n f =
      ⋃ (M : ℕ), ⋃ (S : {S : Finset (Fin (M + 1)) // S.card = n}), sliceEvt1 M n f S.1 S.2 := by
    intro n f
    ext w
    simp only [cyl1, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hNn, hf⟩
      -- Choose `M` large enough that `(t_end - s) / (M + 1)` is smaller than the min gap between post-`s` bells!
      have hexM : ∃ M : ℕ, ∀ j₁ j₂ : Fin n, j₁ < j₂ →
          (t_end - s) / ((M + 1 : ℕ) : ℝ) < t w (n₀ w + j₂.val) - t w (n₀ w + j₁.val) := by
        by_cases hn2 : n ≤ 1
        · exact ⟨0, fun j₁ j₂ hlt => by omega⟩
        · let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
          have hne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < 1 by omega⟩⟩
          let δ := pairs.inf' hne (fun p => t w (n₀ w + p.2.val) - t w (n₀ w + p.1.val))
          have hδ_pos : 0 < δ := by
            rw [Finset.lt_inf'_iff]
            intro p hp
            have hlt := (Finset.mem_filter.mp hp).2
            have hn₀_le : n₀ w ≤ N w := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (N w))
            have h2lt : n₀ w + p.2.val < N w := by omega
            have := (hOrd w (n₀ w + p.2.val) h2lt).2.2 (n₀ w + p.1.val) (by omega)
            linarith
          obtain ⟨M, hM⟩ := exists_nat_gt ((t_end - s) / δ)
          refine ⟨M, fun j₁ j₂ hlt => ?_⟩
          have hδ_le : δ ≤ t w (n₀ w + j₂.val) - t w (n₀ w + j₁.val) :=
            Finset.inf'_le (f := fun p : Fin n × Fin n => t w (n₀ w + p.2.val) - t w (n₀ w + p.1.val))
              (show (j₁, j₂) ∈ pairs from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          have hMp : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
          have hdiv : (t_end - s) / ((M + 1 : ℕ) : ℝ) < δ := by
            rw [div_lt_iff₀ hMp]
            have h1 := (div_lt_iff₀ hδ_pos).mp hM
            have h2 : (M : ℝ) < ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
            nlinarith
          exact lt_of_lt_of_le hdiv hδ_le
      rcases hexM with ⟨M, hM⟩
      have hn₀_le : n₀ w ≤ N w := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (N w))
      -- Map each `j : Fin n` to its unique slice `g j : Fin (M + 1)`:
      have hg_ex : ∀ j : Fin n, ∃! m : Fin (M + 1), t w (n₀ w + j.val) ∈ subSlice s (t_end - s) (M + 1) m := by
        intro j
        have hlt : n₀ w + j.val < N w := by omega
        have hmem : t w (n₀ w + j.val) ∈ Set.Ioc s (s + (t_end - s)) := by
          rw [add_sub_cancel]
          exact ⟨(hpost_iff w (n₀ w + j.val) hlt).mpr (Nat.le_add_right _ _), (hOrd w _ hlt).2.1⟩
        exact mem_subSlice_unique s (t_end - s) hlen (Nat.succ_pos M) hmem
      let g : Fin n → Fin (M + 1) := fun j => (hg_ex j).choose
      have hg_mem : ∀ j : Fin n, t w (n₀ w + j.val) ∈ subSlice s (t_end - s) (M + 1) (g j) :=
        fun j => (hg_ex j).choose_spec.1
      have hg_mono : StrictMono g := by
        intro j₁ j₂ hlt
        have hm1 := hg_mem j₁
        have hm2 := hg_mem j₂
        simp only [subSlice, Set.mem_Ioc] at hm1 hm2
        have hgap := hM j₁ j₂ hlt
        have hMp : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        by_contra hge
        have hle : (g j₂).val ≤ (g j₁).val := not_lt.mp hge
        have hle_r : ((g j₂).val : ℝ) ≤ ((g j₁).val : ℝ) := by exact_mod_cast hle
        have hdiff_le : t w (n₀ w + j₂.val) - t w (n₀ w + j₁.val) ≤ (t_end - s) / ((M + 1 : ℕ) : ℝ) := by
          have h1 : (((g j₂).val + 1 : ℕ) : ℝ) * (t_end - s) / ((M + 1 : ℕ) : ℝ) -
              ((g j₁).val : ℝ) * (t_end - s) / ((M + 1 : ℕ) : ℝ) ≤ (t_end - s) / ((M + 1 : ℕ) : ℝ) := by
            push_cast
            have : (((g j₂).val : ℝ) + 1) * (t_end - s) / ((M : ℝ) + 1) -
                ((g j₁).val : ℝ) * (t_end - s) / ((M : ℝ) + 1) =
                (((g j₂).val : ℝ) - ((g j₁).val : ℝ) + 1) * ((t_end - s) / ((M : ℝ) + 1)) := by ring
            rw [this]
            have : (t_end - s) / ((M : ℝ) + 1) = 1 * ((t_end - s) / ((M : ℝ) + 1)) := by ring
            have hnn : 0 ≤ (t_end - s) / ((M : ℝ) + 1) := by positivity
            nlinarith
          linarith
        linarith
      let S : Finset (Fin (M + 1)) := Finset.univ.image g
      have hS_card : S.card = n := by
        rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_univ, Fintype.card_fin]
      have hS_emb : ∀ j : Fin n, S.orderEmbOfFin hS_card j = g j := by
        have heq : OrderEmbedding.ofStrictMono g hg_mono = S.orderEmbOfFin hS_card :=
          Finset.orderEmbOfFin_unique' hS_card (fun j => Finset.mem_image_of_mem g (Finset.mem_univ j))
        intro j; exact (congrArg (fun φ => φ j) heq).symm
      refine ⟨M, ⟨S, hS_card⟩, fun m u => ?_⟩
      dsimp only [num]
      by_cases hex : ∃ j : Fin n, S.orderEmbOfFin hS_card j = m ∧ f j = u
      · rw [ite_eq_left hex]
        rcases hex with ⟨j₀, hj₀m, hj₀u⟩
        rw [hS_emb j₀] at hj₀m
        have hfilt : (Finset.range (N w)).filter
            (fun k => e w k = u ∧ t w k ∈ subSlice s (t_end - s) (M + 1) m) = {n₀ w + j₀.val} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hkN, hku, hkm⟩
            have hgt : s < t w k := by
              have := subSlice_subset s (t_end - s) hlen (Nat.succ_pos M) m hkm
              exact this.1
            have hkge : n₀ w ≤ k := (hpost_iff w k hkN).mp hgt
            let j : Fin n := ⟨k - n₀ w, by omega⟩
            have hkeq : n₀ w + j.val = k := by dsimp only [j]; omega
            have hgj : g j = m := ((hg_ex j).choose_spec.2 m (hkeq.symm ▸ hkm)).symm
            have hjeq : j = j₀ := hg_mono.injective (hgj.trans hj₀m.symm)
            rw [← hkeq, hjeq]
          · rintro rfl
            refine ⟨by omega, (hf j₀).trans hj₀u, hj₀m ▸ hg_mem j₀⟩
        rw [hfilt, Finset.card_singleton]
      · rw [ite_eq_right hex]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k hkN ⟨hku, hkm⟩
        have hklt := Finset.mem_range.mp hkN
        have hgt : s < t w k := (subSlice_subset s (t_end - s) hlen (Nat.succ_pos M) m hkm).1
        have hkge : n₀ w ≤ k := (hpost_iff w k hklt).mp hgt
        let j : Fin n := ⟨k - n₀ w, by omega⟩
        have hkeq : n₀ w + j.val = k := by dsimp only [j]; omega
        have hgj : g j = m := ((hg_ex j).choose_spec.2 m (hkeq.symm ▸ hkm)).symm
        exact hex ⟨j, (hS_emb j).trans hgj, (hf j).symm.trans (hkeq.symm ▸ hku)⟩
    · rintro ⟨M, ⟨S, hS⟩, hslice⟩
      have hn₀_le : n₀ w ≤ N w := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (N w))
      -- Every `k ∈ [n₀ w, N w)` lands in a unique slice `m(k)` which must be `S.orderEmbOfFin hS j`!
      have htot_card : N w - n₀ w = n := by
        -- Count total post-`s` bells by summing over all slices `m` and edges `u`:
        have hbi : (Finset.Ico (n₀ w) (N w)) =
            (Finset.univ : Finset (Fin (M + 1) × TorusModel.E d l)).biUnion
              (fun p => (Finset.range (N w)).filter
                (fun k => e w k = p.2 ∧ t w k ∈ subSlice s (t_end - s) (M + 1) p.1)) := by
          ext k
          simp only [Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hlo, hhi⟩
            have hmem : t w k ∈ Set.Ioc s (s + (t_end - s)) := by
              rw [add_sub_cancel]; exact ⟨(hpost_iff w k hhi).mpr hlo, (hOrd w k hhi).2.1⟩
            obtain ⟨m, hm, _⟩ := mem_subSlice_unique s (t_end - s) hlen (Nat.succ_pos M) hmem
            exact ⟨(m, e w k), hhi, rfl, hm⟩
          · rintro ⟨⟨m, u⟩, hkN, _, hkm⟩
            have hgt : s < t w k := (subSlice_subset s (t_end - s) hlen (Nat.succ_pos M) m hkm).1
            exact ⟨(hpost_iff w k hkN).mp hgt, hkN⟩
        have hdisj_p : Set.PairwiseDisjoint
            ((Finset.univ : Finset (Fin (M + 1) × TorusModel.E d l)) : Set (Fin (M + 1) × TorusModel.E d l))
            (fun p => (Finset.range (N w)).filter
              (fun k => e w k = p.2 ∧ t w k ∈ subSlice s (t_end - s) (M + 1) p.1)) := by
          intro p₁ _ p₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_filter] at hk1 hk2
          apply hne; apply Prod.ext
          · by_contra hmne
            exact Set.disjoint_left.mp (subSlice_disjoint s (t_end - s) hlen (Nat.succ_pos M) hmne)
              hk1.2.2 hk2.2.2
          · exact hk1.2.1.symm.trans hk2.2.1
        have hcard1 := congrArg Finset.card hbi
        rw [Nat.card_Ico, Finset.card_biUnion hdisj_p, Fintype.sum_prod_type] at hcard1
        rw [hcard1]
        have hsum_eq : ∑ m : Fin (M + 1), ∑ u : TorusModel.E d l,
            num u (subSlice s (t_end - s) (M + 1) m) w = n := by
          have hslice' : ∀ m u, num u (subSlice s (t_end - s) (M + 1) m) w =
              if ∃ j : Fin n, S.orderEmbOfFin hS j = m ∧ f j = u then 1 else 0 := hslice
          simp_rw [hslice']
          have hper_m : ∀ m : Fin (M + 1),
              (∑ u : TorusModel.E d l, if ∃ j : Fin n, S.orderEmbOfFin hS j = m ∧ f j = u then 1 else 0) =
              if m ∈ S then 1 else 0 := by
            intro m
            by_cases hmS : m ∈ S
            · rw [ite_eq_left hmS]
              obtain ⟨j₀, hj₀⟩ := Set.mem_range.mp ((Finset.range_orderEmbOfFin S hS).symm ▸ Finset.mem_coe.mpr hmS)
              rw [Finset.sum_eq_single (f j₀)]
              · exact ite_eq_left ⟨j₀, hj₀, rfl⟩
              · intro u _ hune
                refine ite_eq_right ?_
                rintro ⟨j, hjm, hju⟩
                have hjeq : j = j₀ := (S.orderEmbOfFin hS).injective (hjm.trans hj₀.symm)
                exact hune (hju.symm.trans (congrArg f hjeq))
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [ite_eq_right hmS]
              refine Finset.sum_eq_zero fun u _ => ite_eq_right ?_
              rintro ⟨j, hjm, _⟩
              exact hmS (hjm ▸ Finset.orderEmbOfFin_mem S hS j)
          simp_rw [hper_m, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact hS
        exact hsum_eq
      refine ⟨htot_card, fun j => ?_⟩
      -- For each `j' : Fin n`, there is a unique bell `k_of j'` in slice `S.orderEmbOfFin hS j'`:
      have hbell_ex : ∀ j' : Fin n, ∃ k : ℕ, k < N w ∧ n₀ w ≤ k ∧ e w k = f j' ∧
          t w k ∈ subSlice s (t_end - s) (M + 1) (S.orderEmbOfFin hS j') := by
        intro j'
        have hc := hslice (S.orderEmbOfFin hS j') (f j')
        rw [ite_eq_left ⟨j', rfl, rfl⟩] at hc
        have hne : ((Finset.range (N w)).filter
            (fun k => e w k = f j' ∧ t w k ∈ subSlice s (t_end - s) (M + 1) (S.orderEmbOfFin hS j'))).Nonempty :=
          Finset.card_pos.mp (by dsimp only [num] at hc; omega)
        rcases hne with ⟨k, hk⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have hgt : s < t w k := (subSlice_subset s (t_end - s) hlen (Nat.succ_pos M) _ hk.2.2).1
        exact ⟨k, hk.1, (hpost_iff w k hk.1).mp hgt, hk.2.1, hk.2.2⟩
      choose kOf hkOf_lt hkOf_ge hkOf_e hkOf_t using hbell_ex
      have hkOf_mono : StrictMono kOf := by
        intro j₁ j₂ hlt
        have hm_lt : S.orderEmbOfFin hS j₁ < S.orderEmbOfFin hS j₂ := (S.orderEmbOfFin hS).strictMono hlt
        have ht1 := hkOf_t j₁; have ht2 := hkOf_t j₂
        simp only [subSlice, Set.mem_Ioc] at ht1 ht2
        have hMp : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hle_m : (((S.orderEmbOfFin hS j₁).val + 1 : ℕ) : ℝ) ≤ ((S.orderEmbOfFin hS j₂).val : ℝ) := by
          exact_mod_cast hm_lt
        have ht_lt : t w (kOf j₁) < t w (kOf j₂) := by
          have : (((S.orderEmbOfFin hS j₁).val + 1 : ℕ) : ℝ) * (t_end - s) / ((M + 1 : ℕ) : ℝ) ≤
              ((S.orderEmbOfFin hS j₂).val : ℝ) * (t_end - s) / ((M + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_m hlen.le) hMp.le
          linarith
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · rw [heq] at ht_lt; exact lt_irrefl _ ht_lt
        · have := (hOrd w (kOf j₁) (hkOf_lt j₁)).2.2 (kOf j₂) hgt; linarith
      -- Since `kOf : Fin n → ℕ` is strictly increasing into `[n₀ w, n₀ w + n)`, `kOf j = n₀ w + j.val`!
      have hkOf_eq : ∀ j' : Fin n, kOf j' = n₀ w + j'.val := by
        intro j'
        have hlo : n₀ w + j'.val ≤ kOf j' := by
          rcases j' with ⟨v, hv⟩
          induction v with
          | zero => simp [hkOf_ge ⟨0, hv⟩]
          | succ v ih =>
            have h1 := ih (by omega)
            have h2 := hkOf_mono (show (⟨v, by omega⟩ : Fin n) < ⟨v + 1, hv⟩ by simp)
            dsimp only at h1 ⊢; omega
        have hhi : kOf j' ≤ n₀ w + j'.val := by
          have hrem : ∀ d' : ℕ, ∀ hd' : j'.val + d' < n, kOf j' + d' ≤ kOf ⟨j'.val + d', hd'⟩ := by
            intro d'
            induction d' with
            | zero => intro _; simp
            | succ d' ih =>
              intro hd'
              have h1 := ih (by omega)
              have h2 := hkOf_mono (show (⟨j'.val + d', by omega⟩ : Fin n) < ⟨j'.val + (d' + 1), hd'⟩ by simp)
              omega
          have hlast := hrem (n - 1 - j'.val) (by omega)
          have htop := hkOf_lt ⟨j'.val + (n - 1 - j'.val), by omega⟩
          omega
        omega
      rw [← hkOf_eq j]
      exact hkOf_e j
  have hcyl_meas : ∀ n f, MeasurableSet[mPost num s t_end] (cyl1 n f) := by
    intro n f; rw [hcyl_eq n f]
    exact @MeasurableSet.iUnion _ _ (mPost num s t_end) _ _ fun M =>
      @MeasurableSet.iUnion _ _ (mPost num s t_end) _ _ fun S => hslice_meas M n f S.1 S.2
  have hτ_eq : {w | σ₁ w = τ₁} =
      ⋃ (p : Σ n : ℕ, Fin n → TorusModel.E d l),
        if endpL d l p.1 p.2 = τ₁ then cyl1 p.1 p.2 else ∅ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hσ
      refine ⟨⟨N w - n₀ w, fun j => e w (n₀ w + j.val)⟩, ?_⟩
      have hend : endpL d l (N w - n₀ w) (fun j => e w (n₀ w + j.val)) = σ₁ w := by
        dsimp only [endpL, runL, σ₁]
        congr 2; refine List.map_congr_left fun r hr => ?_
        rw [dite_eq_left (List.mem_range.mp hr)]
      rw [hend, hσ, ite_eq_left rfl]
      exact ⟨rfl, fun _ => rfl⟩
    · rintro ⟨⟨n, f⟩, hmem⟩
      by_cases heq : endpL d l n f = τ₁
      · rw [ite_eq_left heq] at hmem
        rcases hmem with ⟨hNn, hf⟩
        have hσeq : σ₁ w = endpL d l n f := by
          dsimp only [σ₁, endpL, runL]; rw [hNn]
          congr 2; refine List.map_congr_left fun r hr => ?_
          have hrn := List.mem_range.mp hr
          rw [dite_eq_left hrn, hf ⟨r, hrn⟩]
        exact hσeq.trans heq
      · rw [ite_eq_right heq] at hmem; exact False.elim hmem
  rw [hτ_eq]
  exact @MeasurableSet.iUnion _ _ (mPost num s t_end) _ _ fun p => by
    by_cases heq : endpL d l p.1 p.2 = τ₁
    · rw [ite_eq_left heq]; exact hcyl_meas p.1 p.2
    · rw [ite_eq_right heq]; exact @MeasurableSet.empty _ (mPost num s t_end)

/-- Key independence lemma: the `(0, s]` permutation `σ₀ w` is independent of `mPost num s t_end`
and has exact law `TorusModel.avg d l s`. -/
theorem measure_perm0_inter_mPost {d l : ℕ} (hd : 0 < d) {s t_end : ℝ} (hs0 : 0 < s) (hs_lt : s < t_end)
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : W0 → ℕ) (e : W0 → ℕ → TorusModel.E d l) (t : W0 → ℕ → ℝ)
    (hOrd : ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ t_end ∧ ∀ j, j < k → t w j < t w k)
    (hMeas : ∀ u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card))
    (hPoiss : ∀ (n : ℕ) (u : Fin n → TorusModel.E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 t_end) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, ((Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ))
    (τ₀ : Equiv.Perm (TorusModel.X d l)) :
    let num : TorusModel.E d l → Set ℝ → W0 → ℕ := fun u A w =>
      ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card
    let n₀ : W0 → ℕ := fun w => ((Finset.range (N w)).filter (fun k => t w k ≤ s)).card
    let σ₀ : W0 → Equiv.Perm (TorusModel.X d l) := fun w =>
      ((List.range (n₀ w)).map (fun k => TorusModel.step d l (e w k))).reverse.prod
    ∀ B : Set W0, MeasurableSet[mPost num s t_end] B →
      ρ ({w | σ₀ w = τ₀} ∩ B) =
        ENNReal.ofReal (TorusModel.avg d l s (fun σ => if σ = τ₀ then (1 : ℝ) else 0)) * ρ B := by
  intro num n₀ σ₀
  have ht_pos : 0 < t_end := lt_trans hs0 hs_lt
  -- Word cylinder for `(0, s]`:
  let cyl0 (n : ℕ) (f : Fin n → TorusModel.E d l) : Set W0 :=
    {w | n₀ w = n ∧ ∀ j : Fin n, e w j.val = f j}
  -- First prove for EVERY `(n, f)` and EVERY pairwise-disjoint post-`s` cylinder `D`:
  -- `ρ (cyl0 n f ∩ D) = ENNReal.ofReal (exp(-d V s) s^n / n!) * ρ D`!
  have hcyl0_disj_atom : ∀ (n : ℕ) (f : Fin n → TorusModel.E d l)
      {K : ℕ} (P : Fin K → Set ℝ)
      (hPm : ∀ a, MeasurableSet (P a) ∧ P a ⊆ Set.Ioc s t_end)
      (hPd : Pairwise (fun a b => Disjoint (P a) (P b)))
      (c : TorusModel.E d l → Fin K → ℕ),
      let D : Set W0 := {w | ∀ (u : TorusModel.E d l) (a : Fin K), num u (P a) w = c u a}
      (ρ (cyl0 n f ∩ D)).toReal =
        (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) * s ^ n / (n.factorial : ℝ)) * (ρ D).toReal := by
    intro n f K P hPm hPd c D
    have hD_prob : (ρ D).toReal =
        ∏ p : TorusModel.E d l × Fin K,
          let v := (volume (P p.2)).toReal
          Real.exp (-v) * v ^ (c p.1 p.2) / ((c p.1 p.2).factorial : ℝ) := by
      let eD : Fin (Fintype.card (TorusModel.E d l × Fin K)) ≃ TorusModel.E d l × Fin K :=
        (Fintype.equivFin _).symm
      have hDeq : D = {w | ∀ i, num (eD i).1 (P (eD i).2) w = c (eD i).1 (eD i).2} := by
        ext w; simp only [D, Set.mem_ofPred_eq]
        constructor
        · intro h i; exact h (eD i).1 (eD i).2
        · intro h u a; simpa using h (eD.symm (u, a))
      rw [hDeq, hPoiss _ (fun i => (eD i).1) (fun i => P (eD i).2) (fun i => c (eD i).1 (eD i).2)
        (fun i => ⟨(hPm _).1, (hPm _).2.trans (Set.Ioc_subset_Ioc hs0.le le_rfl)⟩)
        (fun i j hij hu => hPd (fun ha => hij (eD.injective (Prod.ext hu ha))))]
      exact Fintype.prod_equiv eD _ _ (fun _ => rfl)
    -- Approximate `cyl0 n f` by `M`-slice events on `(0, s]`:
    let G0 (M : ℕ) : Set W0 := {w | ∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice 0 s M m) w) ≤ 1}
    let sliceEvt0 (M : ℕ) (S : Finset (Fin M)) (hS : S.card = n) : Set W0 :=
      {w | ∀ (m : Fin M) (u : TorusModel.E d l),
        num u (subSlice 0 s M m) w = if ∃ j : Fin n, S.orderEmbOfFin hS j = m ∧ f j = u then 1 else 0}
    -- Helper: `k < N w ∧ t w k ≤ s ↔ k < n₀ w`:
    have hpre_iff : ∀ (w : W0) (k : ℕ), (k < N w ∧ t w k ≤ s) ↔ k < n₀ w := by
      intro w k
      have hn₀_le : n₀ w ≤ N w := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (N w))
      constructor
      · rintro ⟨hkN, hkt⟩
        have hsub : Finset.range (k + 1) ⊆ (Finset.range (N w)).filter (fun r => t w r ≤ s) := fun r hr => by
          have hrk := Finset.mem_range.mp hr
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrk) with rfl | hlt
          · exact hkt
          · exact le_trans ((hOrd w k hkN).2.2 r hlt).le hkt
        have hc := Finset.card_le_card hsub
        rw [Finset.card_range] at hc; dsimp only [n₀]; omega
      · intro hlt
        refine ⟨by omega, ?_⟩
        by_contra hgt
        have hsub : (Finset.range (N w)).filter (fun r => t w r ≤ s) ⊆ Finset.range k := fun r hr => by
          rcases Finset.mem_filter.mp hr with ⟨hrN, hrt⟩
          refine Finset.mem_range.mpr ?_
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt'
          · exact hgt hrt
          · have := (hOrd w r (Finset.mem_range.mp hrN)).2.2 k hlt'; linarith [not_le.mp hgt]
        have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_range k)
        dsimp only [n₀] at hlt; omega
    have hSlice_eq : ∀ {M : ℕ} (hM : 0 < M),
        cyl0 n f ∩ G0 M = ⋃ S : {S : Finset (Fin M) // S.card = n}, sliceEvt0 M S.1 S.2 := by
      intro M hM
      ext w; simp only [cyl0, G0, sliceEvt0, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨hn₀, hf⟩, hG⟩
        have hg_ex : ∀ j : Fin n, ∃! m : Fin M, t w j.val ∈ subSlice 0 s M m := fun j => by
          have hj_pre := (hpre_iff w j.val).mpr (by omega)
          have hmem : t w j.val ∈ Set.Ioc 0 (0 + s) := by
            rw [zero_add]; exact ⟨(hOrd w j.val hj_pre.1).1, hj_pre.2⟩
          exact mem_subSlice_unique 0 s hs0 hM hmem
        let g : Fin n → Fin M := fun j => (hg_ex j).choose
        have hg_mem : ∀ j : Fin n, t w j.val ∈ subSlice 0 s M (g j) := fun j => (hg_ex j).choose_spec.1
        have hg_inj : Function.Injective g := by
          intro j₁ j₂ heq
          by_contra hne
          have h1 := (hpre_iff w j₁.val).mpr (by omega)
          have h2 := (hpre_iff w j₂.val).mpr (by omega)
          have h2le : 2 ≤ ∑ u : TorusModel.E d l, num u (subSlice 0 s M (g j₁)) w := by
            by_cases he : e w j₁.val = e w j₂.val
            · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (e w j₁.val)))
              have hsub : ({j₁.val, j₂.val} : Finset ℕ) ⊆
                  (Finset.range (N w)).filter (fun k => e w k = e w j₁.val ∧ t w k ∈ subSlice 0 s M (g j₁)) := by
                intro k hk
                simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                rcases hk with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1.1, rfl, hg_mem j₁⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2.1, he.symm, heq ▸ hg_mem j₂⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_pair (Fin.val_ne_of_ne hne)] at hc; exact hc
            · have hp1 : 1 ≤ num (e w j₁.val) (subSlice 0 s M (g j₁)) w :=
                Finset.card_pos.mpr ⟨j₁.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1.1, rfl, hg_mem j₁⟩⟩
              have hp2 : 1 ≤ num (e w j₂.val) (subSlice 0 s M (g j₁)) w :=
                Finset.card_pos.mpr ⟨j₂.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2.1, rfl, heq ▸ hg_mem j₂⟩⟩
              have hsub : ({e w j₁.val, e w j₂.val} : Finset (TorusModel.E d l)) ⊆ Finset.univ := Finset.subset_univ _
              have hsum := Finset.sum_le_sum_of_subset (f := fun u => num u (subSlice 0 s M (g j₁)) w) hsub
              rw [Finset.sum_pair he] at hsum; omega
          have := hG (g j₁); omega
        have hg_mono : StrictMono g := by
          intro j₁ j₂ hlt
          have hne : g j₁ ≠ g j₂ := fun h => (ne_of_lt hlt) (hg_inj h)
          rcases lt_or_gt_of_ne hne with h | h
          · exact h
          · exfalso
            have ht1 := hg_mem j₁; have ht2 := hg_mem j₂
            simp only [subSlice, Set.mem_Ioc] at ht1 ht2
            have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
            have hle_m : (((g j₂).val + 1 : ℕ) : ℝ) ≤ ((g j₁).val : ℝ) := by exact_mod_cast h
            have hmul : (((g j₂).val + 1 : ℕ) : ℝ) * s / (M : ℝ) ≤ ((g j₁).val : ℝ) * s / (M : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_m hs0.le) hMp.le
            have h1 := (hpre_iff w j₂.val).mpr (by omega)
            have hord := (hOrd w j₂.val h1.1).2.2 j₁.val hlt
            linarith
        let S : Finset (Fin M) := Finset.univ.image g
        have hS : S.card = n := by
          rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
        have hS_emb : ∀ j : Fin n, S.orderEmbOfFin hS j = g j := by
          have heq : OrderEmbedding.ofStrictMono g hg_mono = S.orderEmbOfFin hS :=
            Finset.orderEmbOfFin_unique' hS (fun j => Finset.mem_image_of_mem g (Finset.mem_univ j))
          intro j; exact (congrArg (fun φ => φ j) heq).symm
        refine ⟨⟨S, hS⟩, fun m u => ?_⟩
        dsimp only [num]
        by_cases hex : ∃ j : Fin n, S.orderEmbOfFin hS j = m ∧ f j = u
        · rw [ite_eq_left hex]
          rcases hex with ⟨j₀, hj₀m, hj₀u⟩
          rw [hS_emb j₀] at hj₀m
          have hfilt : (Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ subSlice 0 s M m) = {j₀.val} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨hkN, _, hkm⟩
              have hkt : t w k ≤ s := by have h := (subSlice_subset 0 s hs0 hM m hkm).2; linarith
              have hkn : k < n := hn₀ ▸ (hpre_iff w k).mp ⟨hkN, hkt⟩
              have hgk : g ⟨k, hkn⟩ = m := ((hg_ex ⟨k, hkn⟩).choose_spec.2 m hkm).symm
              exact congrArg Fin.val (hg_inj (hgk.trans hj₀m.symm))
            · rintro rfl
              exact ⟨((hpre_iff w j₀.val).mpr (by omega)).1, (hf j₀).trans hj₀u, hj₀m ▸ hg_mem j₀⟩
          rw [hfilt, Finset.card_singleton]
        · rw [ite_eq_right hex]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k hkN ⟨hku, hkm⟩
          have hkt : t w k ≤ s := by have h := (subSlice_subset 0 s hs0 hM m hkm).2; linarith
          have hkn : k < n := hn₀ ▸ (hpre_iff w k).mp ⟨Finset.mem_range.mp hkN, hkt⟩
          have hgk : g ⟨k, hkn⟩ = m := ((hg_ex ⟨k, hkn⟩).choose_spec.2 m hkm).symm
          exact hex ⟨⟨k, hkn⟩, (hS_emb ⟨k, hkn⟩).trans hgk, (hf ⟨k, hkn⟩).symm.trans hku⟩
      · rintro ⟨⟨S, hS⟩, hslice⟩
        have hG_ok : ∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice 0 s M m) w) ≤ 1 := by
          intro m; simp_rw [hslice]
          by_cases hmS : m ∈ S
          · obtain ⟨j₀, hj₀⟩ := Set.mem_range.mp ((Finset.range_orderEmbOfFin S hS).symm ▸ Finset.mem_coe.mpr hmS)
            rw [Finset.sum_eq_single (f j₀)]
            · rw [ite_eq_left ⟨j₀, hj₀, rfl⟩]
            · intro u _ hune
              refine ite_eq_right ?_; rintro ⟨j, hjm, hju⟩
              exact hune (hju.symm.trans (congrArg f ((S.orderEmbOfFin hS).injective (hjm.trans hj₀.symm))))
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_zero fun u _ => ite_eq_right (fun ⟨j, hjm, _⟩ => hmS (hjm ▸ Finset.orderEmbOfFin_mem S hS j))]
            exact Nat.zero_le 1
        -- Count `n₀ w = n` by partitioning `(Finset.range (N w)).filter (t w k ≤ s)` over slices & edges:
        have hn₀_eq : n₀ w = n := by
          have hbi : (Finset.range (N w)).filter (fun k => t w k ≤ s) =
              (Finset.univ : Finset (Fin M × TorusModel.E d l)).biUnion
                (fun p => (Finset.range (N w)).filter (fun k => e w k = p.2 ∧ t w k ∈ subSlice 0 s M p.1)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hkN, hkt⟩
              have hmem : t w k ∈ Set.Ioc 0 (0 + s) := by rw [zero_add]; exact ⟨(hOrd w k hkN).1, hkt⟩
              obtain ⟨m, hm, _⟩ := mem_subSlice_unique 0 s hs0 hM hmem
              exact ⟨(m, e w k), hkN, rfl, hm⟩
            · rintro ⟨⟨m, u⟩, hkN, _, hkm⟩
              have hkt : t w k ≤ s := by have := (subSlice_subset 0 s hs0 hM m hkm).2; linarith
              exact ⟨hkN, hkt⟩
          have hdisj_p : Set.PairwiseDisjoint
              ((Finset.univ : Finset (Fin M × TorusModel.E d l)) : Set (Fin M × TorusModel.E d l))
              (fun p => (Finset.range (N w)).filter (fun k => e w k = p.2 ∧ t w k ∈ subSlice 0 s M p.1)) := by
            intro p₁ _ p₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro k hk1 hk2
            simp only [Finset.mem_filter] at hk1 hk2
            apply hne; apply Prod.ext
            · by_contra hmne
              exact Set.disjoint_left.mp (subSlice_disjoint 0 s hs0 hM hmne) hk1.2.2 hk2.2.2
            · exact hk1.2.1.symm.trans hk2.2.1
          dsimp only [n₀]; rw [hbi, Finset.card_biUnion hdisj_p, Fintype.sum_prod_type]
          have hper_m : ∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice 0 s M m) w) = if m ∈ S then 1 else 0 := by
            intro m; simp_rw [hslice]
            by_cases hmS : m ∈ S
            · rw [ite_eq_left hmS]
              obtain ⟨j₀, hj₀⟩ := Set.mem_range.mp ((Finset.range_orderEmbOfFin S hS).symm ▸ Finset.mem_coe.mpr hmS)
              rw [Finset.sum_eq_single (f j₀)]
              · exact ite_eq_left ⟨j₀, hj₀, rfl⟩
              · intro u _ hune; refine ite_eq_right ?_; rintro ⟨j, hjm, hju⟩
                exact hune (hju.symm.trans (congrArg f ((S.orderEmbOfFin hS).injective (hjm.trans hj₀.symm))))
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [ite_eq_right hmS]
              exact Finset.sum_eq_zero fun u _ => ite_eq_right (fun ⟨j, hjm, _⟩ => hmS (hjm ▸ Finset.orderEmbOfFin_mem S hS j))
          change ∑ m : Fin M, ∑ u : TorusModel.E d l, num u (subSlice 0 s M m) w = n
          simp_rw [hper_m, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact hS
        refine ⟨⟨hn₀_eq, fun j => ?_⟩, hG_ok⟩
        have hbell_ex : ∀ j' : Fin n, ∃ k : ℕ, k < n₀ w ∧ e w k = f j' ∧
            t w k ∈ subSlice 0 s M (S.orderEmbOfFin hS j') := by
          intro j'
          have hc := hslice (S.orderEmbOfFin hS j') (f j')
          rw [ite_eq_left ⟨j', rfl, rfl⟩] at hc
          have hne : ((Finset.range (N w)).filter
              (fun k => e w k = f j' ∧ t w k ∈ subSlice 0 s M (S.orderEmbOfFin hS j'))).Nonempty :=
            Finset.card_pos.mp (by dsimp only [num] at hc; omega)
          rcases hne with ⟨k, hk⟩
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          have hkt : t w k ≤ s := by have := (subSlice_subset 0 s hs0 hM _ hk.2.2).2; linarith
          exact ⟨k, (hpre_iff w k).mp ⟨hk.1, hkt⟩, hk.2.1, hk.2.2⟩
        choose kOf hkOf_lt hkOf_e hkOf_t using hbell_ex
        have hkOf_mono : StrictMono kOf := by
          intro j₁ j₂ hlt
          have hm_lt := (S.orderEmbOfFin hS).strictMono hlt
          have ht1 := hkOf_t j₁; have ht2 := hkOf_t j₂
          simp only [subSlice, Set.mem_Ioc] at ht1 ht2
          have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
          have hle_m : (((S.orderEmbOfFin hS j₁).val + 1 : ℕ) : ℝ) ≤ ((S.orderEmbOfFin hS j₂).val : ℝ) := by
            exact_mod_cast hm_lt
          have ht_lt : t w (kOf j₁) < t w (kOf j₂) := by
            have : (((S.orderEmbOfFin hS j₁).val + 1 : ℕ) : ℝ) * s / (M : ℝ) ≤
                ((S.orderEmbOfFin hS j₂).val : ℝ) * s / (M : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_m hs0.le) hMp.le
            linarith
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
          · rw [heq] at ht_lt; exact lt_irrefl _ ht_lt
          · have := (hOrd w (kOf j₁) ((hpre_iff w _).mpr (hkOf_lt j₁)).1).2.2 (kOf j₂) hgt; linarith
        have hkOf_eq : ∀ j' : Fin n, kOf j' = j'.val := by
          intro j'
          have hlo : j'.val ≤ kOf j' := by
            rcases j' with ⟨v, hv⟩
            induction v with
            | zero => exact Nat.zero_le _
            | succ v ih =>
              have h1 := ih (by omega)
              have h2 := hkOf_mono (show (⟨v, by omega⟩ : Fin n) < ⟨v + 1, hv⟩ by simp)
              dsimp only at h1 ⊢; omega
          have hhi : kOf j' ≤ j'.val := by
            have hrem : ∀ d' : ℕ, ∀ hd' : j'.val + d' < n, kOf j' + d' ≤ kOf ⟨j'.val + d', hd'⟩ := by
              intro d'
              induction d' with
              | zero => intro _; simp
              | succ d' ih =>
                intro hd'
                have h1 := ih (by omega)
                have h2 := hkOf_mono (show (⟨j'.val + d', by omega⟩ : Fin n) < ⟨j'.val + (d' + 1), hd'⟩ by simp)
                omega
            have hlast := hrem (n - 1 - j'.val) (by omega)
            have htop := hkOf_lt ⟨j'.val + (n - 1 - j'.val), by omega⟩
            omega
          omega
        rw [← hkOf_eq j]; exact hkOf_e j
    -- Now compute `(ρ (sliceEvt0 M S hS ∩ D)).toReal` directly from `hPoiss`!
    have hSliceD_prob : ∀ {M : ℕ} (hM : 0 < M) (S : Finset (Fin M)) (hS : S.card = n),
        MeasurableSet (sliceEvt0 M S hS ∩ D) ∧
        (ρ (sliceEvt0 M S hS ∩ D)).toReal =
          Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) * (s / (M : ℝ)) ^ n * (ρ D).toReal := by
      intro M hM S hS
      let T_idx := (Fin M × TorusModel.E d l) ⊕ (TorusModel.E d l × Fin K)
      let eT : Fin (Fintype.card T_idx) ≃ T_idx := (Fintype.equivFin T_idx).symm
      let uT : Fin (Fintype.card T_idx) → TorusModel.E d l := fun i =>
        match eT i with
        | Sum.inl p => p.2
        | Sum.inr p => p.1
      let AT : Fin (Fintype.card T_idx) → Set ℝ := fun i =>
        match eT i with
        | Sum.inl p => subSlice 0 s M p.1
        | Sum.inr p => P p.2
      let kT : Fin (Fintype.card T_idx) → ℕ := fun i =>
        match eT i with
        | Sum.inl p => if ∃ j : Fin n, S.orderEmbOfFin hS j = p.1 ∧ f j = p.2 then 1 else 0
        | Sum.inr p => c p.1 p.2
      have hAT_ok : ∀ i, MeasurableSet (AT i) ∧ AT i ⊆ Set.Ioc 0 t_end := fun i => by
        dsimp only [AT]
        cases h : eT i with
        | inl p =>
          refine ⟨measurableSet_subSlice 0 s M p.1, ?_⟩
          have h1 := subSlice_subset 0 s hs0 hM p.1
          rw [zero_add] at h1
          exact h1.trans (Set.Ioc_subset_Ioc le_rfl hs_lt.le)
        | inr p =>
          exact ⟨(hPm p.2).1, (hPm p.2).2.trans (Set.Ioc_subset_Ioc hs0.le le_rfl)⟩
      have hAT_disj : ∀ i₁ i₂, i₁ ≠ i₂ → uT i₁ = uT i₂ → Disjoint (AT i₁) (AT i₂) := by
        intro i₁ i₂ hne hu
        dsimp only [uT, AT] at hu ⊢
        cases h1 : eT i₁ with
        | inl p₁ =>
          cases h2 : eT i₂ with
          | inl p₂ =>
            rw [h1, h2] at hu
            have hmne : p₁.1 ≠ p₂.1 := fun hm => hne (eT.injective (h1.trans (by rw [h2]; exact congrArg Sum.inl (Prod.ext hm hu))))
            exact subSlice_disjoint 0 s hs0 hM hmne
          | inr p₂ =>
            rw [Set.disjoint_left]; intro x hx1 hx2
            have hx1' := subSlice_subset 0 s hs0 hM p₁.1 hx1
            have hx2' := (hPm p₂.2).2 hx2
            simp only [Set.mem_Ioc, zero_add] at hx1' hx2'; linarith
        | inr p₁ =>
          cases h2 : eT i₂ with
          | inl p₂ =>
            rw [Set.disjoint_left]; intro x hx1 hx2
            have hx1' := (hPm p₁.2).2 hx1
            have hx2' := subSlice_subset 0 s hs0 hM p₂.1 hx2
            simp only [Set.mem_Ioc, zero_add] at hx1' hx2'; linarith
          | inr p₂ =>
            rw [h1, h2] at hu
            have hane : p₁.2 ≠ p₂.2 := fun ha => hne (eT.injective (h1.trans (by rw [h2]; exact congrArg Sum.inr (Prod.ext hu ha))))
            exact hPd hane
      have hEq : sliceEvt0 M S hS ∩ D = {w | ∀ i, num (uT i) (AT i) w = kT i} := by
        ext w; simp only [sliceEvt0, D, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩ i
          dsimp only [uT, AT, kT]
          cases h : eT i with
          | inl p => exact h1 p.1 p.2
          | inr p => exact h2 p.1 p.2
        · intro hall
          refine ⟨fun m u => ?_, fun u a => ?_⟩
          · have h := hall (eT.symm (Sum.inl (m, u)))
            simpa [uT, AT, kT] using h
          · have h := hall (eT.symm (Sum.inr (u, a)))
            simpa [uT, AT, kT] using h
      have hmeas : MeasurableSet (sliceEvt0 M S hS ∩ D) := by
        rw [hEq]
        have hI : {w | ∀ i, num (uT i) (AT i) w = kT i} = ⋂ i, {w | num (uT i) (AT i) w = kT i} := by
          ext w; simp only [Set.mem_setOf_eq, Set.mem_iInter]
        rw [hI]
        exact MeasurableSet.iInter fun i => hMeas (uT i) (AT i) (hAT_ok i).1 (measurableSet_singleton _)
      refine ⟨hmeas, ?_⟩
      rw [hEq, hPoiss _ uT AT kT hAT_ok hAT_disj]
      rw [Fintype.prod_equiv eT _ (fun x =>
        match x with
        | Sum.inl p =>
          let v := (volume (subSlice 0 s M p.1)).toReal
          let k := if ∃ j : Fin n, S.orderEmbOfFin hS j = p.1 ∧ f j = p.2 then 1 else 0
          Real.exp (-v) * v ^ k / (k.factorial : ℝ)
        | Sum.inr p =>
          let v := (volume (P p.2)).toReal
          Real.exp (-v) * v ^ (c p.1 p.2) / ((c p.1 p.2).factorial : ℝ)) (fun i => by dsimp only [uT, AT, kT]; cases eT i <;> rfl)]
      rw [Fintype.prod_sum_type, ← hD_prob]
      congr 1
      -- Evaluate the left product over `Fin M × E d l`:
      have hvol : ∀ m : Fin M, (volume (subSlice 0 s M m)).toReal = s / (M : ℝ) := volume_subSlice_toReal 0 s hs0 hM
      have hleft : ∏ p : Fin M × TorusModel.E d l,
          (let v := (volume (subSlice 0 s M p.1)).toReal
           let k := if ∃ j : Fin n, S.orderEmbOfFin hS j = p.1 ∧ f j = p.2 then 1 else 0
           Real.exp (-v) * v ^ k / (k.factorial : ℝ)) =
          Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) * (s / (M : ℝ)) ^ n := by
        simp_rw [hvol]
        have hfac : ∀ p : Fin M × TorusModel.E d l,
            (Real.exp (-(s / (M : ℝ))) * (s / (M : ℝ)) ^ (if ∃ j : Fin n, S.orderEmbOfFin hS j = p.1 ∧ f j = p.2 then 1 else 0) /
              (((if ∃ j : Fin n, S.orderEmbOfFin hS j = p.1 ∧ f j = p.2 then 1 else 0) : ℕ).factorial : ℝ)) =
            Real.exp (-(s / (M : ℝ))) * (if ∃ j : Fin n, S.orderEmbOfFin hS j = p.1 ∧ f j = p.2 then s / (M : ℝ) else 1) := fun p => by
          split_ifs <;> simp
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin]
        have hcardE : Fintype.card (TorusModel.X d l) * d = d * TorusModel.V d l := by
          simp [TorusModel.X, TorusModel.V, ZMod.card, mul_comm]
        have hexp : Real.exp (-(s / (M : ℝ))) ^ (M * (Fintype.card (TorusModel.X d l) * d)) =
            Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) := by
          rw [← Real.exp_nat_mul, hcardE]
          congr 1
          have hMp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
          push_cast; field_simp [hMp]
        rw [hexp]
        congr 1
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        congr 1
        -- Cardinality of `{p | ∃ j, orderEmb j = p.1 ∧ f j = p.2}` is `n`!
        let g : Fin n → Fin M × TorusModel.E d l := fun j => (S.orderEmbOfFin hS j, f j)
        have hginj : Function.Injective g := fun j₁ j₂ h =>
          (S.orderEmbOfFin hS).injective (congrArg Prod.fst h)
        have hfeq : (Finset.univ : Finset (Fin M × TorusModel.E d l)).filter
            (fun p => ∃ j : Fin n, S.orderEmbOfFin hS j = p.1 ∧ f j = p.2) = Finset.univ.image g := by
          ext ⟨m, u⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g, Prod.mk.injEq]
        rw [hfeq, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
      exact hleft
    -- Pairwise disjointness across `S`:
    have hSlice_disj : ∀ {M : ℕ}, Pairwise fun (S₁ S₂ : {S : Finset (Fin M) // S.card = n}) =>
        Disjoint (sliceEvt0 M S₁.1 S₁.2 ∩ D) (sliceEvt0 M S₂.1 S₂.2 ∩ D) := by
      intro M S₁ S₂ hne
      rw [Set.disjoint_left]; intro w hw1 hw2
      apply hne; apply Subtype.ext; ext m
      constructor <;> intro hm
      · obtain ⟨j, hj⟩ := Set.mem_range.mp ((Finset.range_orderEmbOfFin S₁.1 S₁.2).symm ▸ Finset.mem_coe.mpr hm)
        have h1 := hw1.1 m (f j); rw [ite_eq_left ⟨j, hj, rfl⟩] at h1
        have h2 := hw2.1 m (f j); rw [h1] at h2
        have hex : ∃ j', S₂.1.orderEmbOfFin S₂.2 j' = m ∧ f j' = f j := by
          by_contra hno; rw [ite_eq_right hno] at h2; omega
        rcases hex with ⟨j', hj', _⟩; exact hj' ▸ Finset.orderEmbOfFin_mem S₂.1 S₂.2 j'
      · obtain ⟨j, hj⟩ := Set.mem_range.mp ((Finset.range_orderEmbOfFin S₂.1 S₂.2).symm ▸ Finset.mem_coe.mpr hm)
        have h2 := hw2.1 m (f j); rw [ite_eq_left ⟨j, hj, rfl⟩] at h2
        have h1 := hw1.1 m (f j); rw [h2] at h1
        have hex : ∃ j', S₁.1.orderEmbOfFin S₁.2 j' = m ∧ f j' = f j := by
          by_contra hno; rw [ite_eq_right hno] at h1; omega
        rcases hex with ⟨j', hj', _⟩; exact hj' ▸ Finset.orderEmbOfFin_mem S₁.1 S₁.2 j'
    have hEG : ∀ {M : ℕ} (hM : 0 < M),
        (ρ ((cyl0 n f ∩ D) ∩ G0 M)).toReal =
          Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) *
            ((M.choose n : ℝ) / (M : ℝ) ^ n * s ^ n) * (ρ D).toReal := by
      intro M hM
      have heq : (cyl0 n f ∩ D) ∩ G0 M = ⋃ S : {S : Finset (Fin M) // S.card = n}, (sliceEvt0 M S.1 S.2 ∩ D) := by
        rw [Set.inter_right_comm, hSlice_eq hM, Set.iUnion_inter]
      rw [heq, measure_iUnion hSlice_disj (fun S => (hSliceD_prob hM S.1 S.2).1),
        tsum_fintype, ENNReal.toReal_sum (fun _ _ => measure_ne_top ρ _)]
      simp_rw [(hSliceD_prob hM _ _).2]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_sub : Fintype.card {S : Finset (Fin M) // S.card = n} = M.choose n := by
        rw [show Fintype.card {S : Finset (Fin M) // S.card = n} =
            (Finset.powersetCard n (Finset.univ : Finset (Fin M))).card by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun x => ⟨x.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.2⟩⟩
              invFun := fun x => ⟨x.1, (Finset.mem_powersetCard.mp x.2).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl },
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcard_sub, div_pow]; ring
    have hdiff : ∀ {M : ℕ} (hM : 0 < M),
        |(ρ (cyl0 n f ∩ D)).toReal - (ρ ((cyl0 n f ∩ D) ∩ G0 M)).toReal| ≤
          2 * ((d : ℝ) * (TorusModel.V d l : ℝ) * s) ^ 2 / (M : ℝ) := by
      intro M hM
      have hG_tail := (prob_slice_collision_le (β := t_end) hd ρ num hMeas hPoiss le_rfl hs0 (by linarith) hM).2
      have hle1 : (ρ ((cyl0 n f ∩ D) ∩ G0 M)).toReal ≤ (ρ (cyl0 n f ∩ D)).toReal :=
        ENNReal.toReal_mono (measure_ne_top ρ _) (measure_mono Set.inter_subset_left)
      have hle2 : (ρ (cyl0 n f ∩ D)).toReal ≤ (ρ ((cyl0 n f ∩ D) ∩ G0 M)).toReal + (ρ (G0 M)ᶜ).toReal := by
        have hsub : cyl0 n f ∩ D ⊆ ((cyl0 n f ∩ D) ∩ G0 M) ∪ (G0 M)ᶜ := fun w hw => by
          by_cases hG : w ∈ G0 M; exact Or.inl ⟨hw, hG⟩; exact Or.inr hG
        have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ρ _, measure_ne_top ρ _⟩)
          ((measure_mono hsub).trans (measure_union_le _ _))
        rwa [ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _)] at hm
      rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
      linarith [hG_tail]
    have hchoose_lim : Filter.Tendsto (fun M : ℕ => (M.choose n : ℝ) / (M : ℝ) ^ n)
        Filter.atTop (nhds (1 / (n.factorial : ℝ))) := by
      have hprod_desc : ∀ k M : ℕ, k ≤ M → (Nat.descFactorial M k : ℝ) = ∏ i ∈ Finset.range k, ((M : ℝ) - (i : ℝ)) := by
        intro k M
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega), Nat.cast_sub (by omega)]
          ring
      have hfac : ∀ M : ℕ, n ≤ M →
          (M.choose n : ℝ) / (M : ℝ) ^ n =
            (1 / (n.factorial : ℝ)) * ∏ i ∈ Finset.range n, (1 - (i : ℝ) / (M : ℝ)) := by
        intro M hM
        have hdesc : (M.choose n : ℝ) * (n.factorial : ℝ) = (Nat.descFactorial M n : ℝ) := by
          exact_mod_cast (show M.choose n * n.factorial = Nat.descFactorial M n by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm])
        by_cases hM0 : (M : ℝ) = 0
        · have hn0 : n = 0 := by have : M = 0 := Nat.cast_eq_zero.mp hM0; omega
          subst hn0; simp
        · have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          have hdiv : (∏ i ∈ Finset.range n, ((M : ℝ) - (i : ℝ))) / (M : ℝ) ^ n =
              ∏ i ∈ Finset.range n, (1 - (i : ℝ) / (M : ℝ)) := by
            rw [show (M : ℝ) ^ n = ∏ _i ∈ Finset.range n, (M : ℝ) by simp, ← Finset.prod_div_distrib]
            exact Finset.prod_congr rfl fun i _ => by rw [sub_div, div_self hM0]
          rw [← hdiv, ← hprod_desc n M hM, ← hdesc]; field_simp [hfn, hM0]
      have hpl : ∀ m : ℕ, Filter.Tendsto (fun M : ℕ => ∏ i ∈ Finset.range m, (1 - (i : ℝ) / (M : ℝ)))
          Filter.atTop (nhds 1) := by
        intro m
        induction m with
        | zero => simp only [Finset.range_zero, Finset.prod_empty]; exact tendsto_const_nhds
        | succ k ih =>
          simp_rw [Finset.prod_range_succ]
          have h0 : Filter.Tendsto (fun M : ℕ => (k : ℝ) / (M : ℝ)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          have ht : Filter.Tendsto (fun M : ℕ => 1 - (k : ℝ) / (M : ℝ)) Filter.atTop (nhds 1) := by
            simpa using tendsto_const_nhds.sub h0
          simpa using ih.mul ht
      have hmul : Filter.Tendsto (fun M : ℕ => (1 / (n.factorial : ℝ)) * ∏ i ∈ Finset.range n, (1 - (i : ℝ) / (M : ℝ)))
          Filter.atTop (nhds (1 / (n.factorial : ℝ))) := by
        have h := (hpl n).const_mul (1 / (n.factorial : ℝ))
        rwa [mul_one] at h
      refine Filter.Tendsto.congr' ?_ hmul
      filter_upwards [Filter.eventually_ge_atTop n] with M hM
      exact (hfac M hM).symm
    have htend1 : Filter.Tendsto (fun M : ℕ => (ρ ((cyl0 n f ∩ D) ∩ G0 M)).toReal) Filter.atTop
        (nhds ((Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) * s ^ n / (n.factorial : ℝ)) * (ρ D).toReal)) := by
      have hev : (fun M : ℕ => (ρ ((cyl0 n f ∩ D) ∩ G0 M)).toReal) =ᶠ[Filter.atTop]
          (fun M : ℕ => Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) *
            ((M.choose n : ℝ) / (M : ℝ) ^ n * s ^ n) * (ρ D).toReal) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with M hM
        exact hEG hM
      refine Filter.Tendsto.congr' hev.symm ?_
      have h1 := (hchoose_lim.mul_const (s ^ n)).const_mul
        (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s))
      have h2 := h1.mul_const (ρ D).toReal
      convert h2 using 2; ring
    have htend2 : Filter.Tendsto (fun M : ℕ => (ρ ((cyl0 n f ∩ D) ∩ G0 M)).toReal) Filter.atTop
        (nhds (ρ (cyl0 n f ∩ D)).toReal) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' (a := fun M : ℕ => 2 * ((d : ℝ) * (TorusModel.V d l : ℝ) * s) ^ 2 / (M : ℝ)) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_sub_comm]
        exact hdiff hM
      · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact tendsto_nhds_unique htend2 htend1
  -- Lift from `cyl0 n f` + disjoint atoms `D` to `{w | σ₀ w = τ₀}` + ANY `S ∈ GenPost`:
  have hcyl0_meas : ∀ n f, MeasurableSet (cyl0 n f) := by
    intro n f
    -- `cyl0 n f` equals `⋃ M ≥ 1, ...` just like `cyl1` (or even simpler: use `poisson_two_interval_law`!)
    have hsplit : cyl0 n f = ⋃ (p : Σ n₂ : ℕ, Fin n₂ → TorusModel.E d l),
        {w | N w = n + p.1 ∧
          (∀ j : Fin n, t w j.val ≤ s ∧ e w j.val = f j) ∧
          (∀ j : Fin p.1, s < t w (n + j.val) ∧ e w (n + j.val) = p.2 j)} := by
      ext w; simp only [cyl0, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hn₀, hf⟩
        have hn₀_le : n₀ w ≤ N w := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (N w))
        refine ⟨⟨N w - n, fun j => e w (n + j.val)⟩, by dsimp only; omega, fun j => ?_, fun j => ?_⟩
        · refine ⟨?_, hf j⟩
          by_contra hgt
          have hsub : (Finset.range (N w)).filter (fun r => t w r ≤ s) ⊆ Finset.range j.val := fun r hr => by
            rcases Finset.mem_filter.mp hr with ⟨hrN, hrt⟩
            refine Finset.mem_range.mpr ?_
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt'
            · exact hgt hrt
            · have := (hOrd w r (Finset.mem_range.mp hrN)).2.2 j.val hlt'; linarith [not_le.mp hgt]
          have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_range j.val)
          dsimp only [n₀] at hn₀; have := j.isLt; omega
        · refine ⟨?_, rfl⟩
          by_contra hle
          have htle : t w (n + j.val) ≤ s := not_lt.mp hle
          have hjlt : j.val < N w - n := j.isLt
          have hsub : Finset.range (n + j.val + 1) ⊆ (Finset.range (N w)).filter (fun r => t w r ≤ s) := fun r hr => by
            have hrlt := Finset.mem_range.mp hr
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrlt) with rfl | hlt'
            · exact htle
            · exact le_trans ((hOrd w (n + j.val) (by omega)).2.2 r hlt').le htle
          have hc := Finset.card_le_card hsub
          rw [Finset.card_range] at hc; dsimp only [n₀] at hn₀; omega
      · rintro ⟨⟨n₂, f₂⟩, hN, h1, h2⟩
        dsimp only at hN h2
        have hfilt : (Finset.range (N w)).filter (fun k => t w k ≤ s) = Finset.range n := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hkN, hkt⟩
            by_contra hge
            have hlt2 : k - n < n₂ := by omega
            have hgt := (h2 ⟨k - n, hlt2⟩).1
            rw [show n + (k - n) = k by omega] at hgt; linarith
          · intro hkn; exact ⟨by omega, (h1 ⟨k, hkn⟩).1⟩
        exact ⟨by dsimp only [n₀]; rw [hfilt, Finset.card_range], fun j => (h1 j).2⟩
    rw [hsplit]
    exact MeasurableSet.iUnion fun p =>
      (poisson_two_interval_law hd ht_pos ρ N e t hOrd hMeas hPoiss hs0 hs_lt n p.1 f p.2).1
  have hcyl0_disj : Pairwise fun (p q : Σ n : ℕ, Fin n → TorusModel.E d l) => Disjoint (cyl0 p.1 p.2) (cyl0 q.1 q.2) := by
    intro p q hpq; rw [Set.disjoint_left]; intro w hp hq; apply hpq
    rcases p with ⟨n₁, f₁⟩; rcases q with ⟨n₂, f₂⟩
    have hn : n₁ = n₂ := hp.1.symm.trans hq.1
    subst hn
    have hf : f₁ = f₂ := funext fun j => (hp.2 j).symm.trans (hq.2 j)
    subst hf; rfl
  have hσ₀_eq : {w | σ₀ w = τ₀} =
      ⋃ (p : Σ n : ℕ, Fin n → TorusModel.E d l), if endpL d l p.1 p.2 = τ₀ then cyl0 p.1 p.2 else ∅ := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hσ
      refine ⟨⟨n₀ w, fun j => e w j.val⟩, ?_⟩
      have hend : endpL d l (n₀ w) (fun j => e w j.val) = σ₀ w := by
        dsimp only [endpL, runL, σ₀]
        congr 2; refine List.map_congr_left fun r hr => ?_
        rw [dite_eq_left (List.mem_range.mp hr)]
      rw [hend, hσ, ite_eq_left rfl]; exact ⟨rfl, fun _ => rfl⟩
    · rintro ⟨⟨n, f⟩, hmem⟩
      by_cases heq : endpL d l n f = τ₀
      · rw [ite_eq_left heq] at hmem
        rcases hmem with ⟨hn, hf⟩
        have hσeq : σ₀ w = endpL d l n f := by
          dsimp only [σ₀, endpL, runL]; rw [hn]
          congr 2; refine List.map_congr_left fun r hr => ?_
          have hrn := List.mem_range.mp hr
          rw [dite_eq_left hrn, hf ⟨r, hrn⟩]
        exact hσeq.trans heq
      · rw [ite_eq_right heq] at hmem; exact False.elim hmem
  have hσ₀_meas : MeasurableSet {w | σ₀ w = τ₀} := by
    rw [hσ₀_eq]
    exact MeasurableSet.iUnion fun p => by
      by_cases h : endpL d l p.1 p.2 = τ₀
      · rw [ite_eq_left h]; exact hcyl0_meas p.1 p.2
      · rw [ite_eq_right h]; exact MeasurableSet.empty
  -- Show `ρ ({σ₀ = τ₀} ∩ S) = ENNReal.ofReal (avg d l s (1_{= τ₀})) * ρ S` for every `S ∈ GenPost`:
  have havg_eq : ENNReal.ofReal (TorusModel.avg d l s (fun σ => if σ = τ₀ then (1 : ℝ) else 0)) =
      ∑' (p : Σ n : ℕ, Fin n → TorusModel.E d l),
        if endpL d l p.1 p.2 = τ₀ then
          ENNReal.ofReal (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) * s ^ p.1 / (p.1.factorial : ℝ))
        else 0 := by
    rw [tsum_sigma']
    have hinner : ∀ n : ℕ,
        (∑' f : Fin n → TorusModel.E d l,
          if endpL d l n f = τ₀ then
            ENNReal.ofReal (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) * s ^ n / (n.factorial : ℝ))
          else 0) =
        ENNReal.ofReal (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) * (s ^ n / (n.factorial : ℝ)) *
          ∑ f : Fin n → TorusModel.E d l, if TorusModel.net d l n f = τ₀ then (1 : ℝ) else 0) := by
      intro n
      rw [tsum_fintype]
      have hnet_eq : (∑ f : Fin n → TorusModel.E d l, if TorusModel.net d l n f = τ₀ then (1 : ℝ) else 0) =
          ∑ f : Fin n → TorusModel.E d l, if endpL d l n f = τ₀ then (1 : ℝ) else 0 := by
        let revF : (Fin n → TorusModel.E d l) ≃ (Fin n → TorusModel.E d l) :=
          { toFun := fun f i => f ⟨n - 1 - i.val, by omega⟩
            invFun := fun f i => f ⟨n - 1 - i.val, by omega⟩
            left_inv := fun f => funext fun i => congrArg f (Fin.ext (by dsimp only; omega))
            right_inv := fun f => funext fun i => congrArg f (Fin.ext (by dsimp only; omega)) }
        refine Fintype.sum_equiv revF _ _ fun f => ?_
        have heq : TorusModel.net d l n f = endpL d l n (revF f) := by
          dsimp only [TorusModel.net, endpL, runL, revF]
          congr 1
          rw [← List.map_reverse]
          refine List.ext_get (by simp) fun i h1 h2 => ?_
          have hi : i < n := by simpa using h1
          simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, List.getElem_reverse,
            List.getElem_range, List.length_range]
          have hlt : n - 1 - i < n := by omega
          rw [dite_eq_left hlt]
          congr 2; apply Fin.ext; simp only [Fin.val_cast]; omega
        rw [heq]
      rw [hnet_eq, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun f _ => by split_ifs <;> positivity)]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases h : endpL d l n f = τ₀
      · rw [ite_eq_left h, ite_eq_left h]; congr 1; ring
      · rw [ite_eq_right h, ite_eq_right h, mul_zero, ENNReal.ofReal_zero]
    simp_rw [hinner]
    have hsumm : Summable (fun n : ℕ =>
        Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) * (s ^ n / (n.factorial : ℝ)) *
          ∑ f : Fin n → TorusModel.E d l, if TorusModel.net d l n f = τ₀ then (1 : ℝ) else 0) := by
      have hdom : Summable (fun n : ℕ =>
          Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) *
            (((d : ℝ) * (TorusModel.V d l : ℝ) * s) ^ n / (n.factorial : ℝ))) :=
        (Real.summable_pow_div_factorial _).mul_left _
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
      have hsum_le : (∑ f : Fin n → TorusModel.E d l, if TorusModel.net d l n f = τ₀ then (1 : ℝ) else 0) ≤
          ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ n := by
        calc _ ≤ ∑ _f : Fin n → TorusModel.E d l, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ n := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
              have hcardE : Fintype.card (TorusModel.E d l) = d * TorusModel.V d l := by
                simp [TorusModel.E, TorusModel.X, TorusModel.V, ZMod.card, mul_comm]
              rw [hcardE]; push_cast; rfl
      calc _ ≤ Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) * (s ^ n / (n.factorial : ℝ)) *
              ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ n :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = _ := by rw [mul_pow]; ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm]
    congr 1
    unfold TorusModel.avg
    rw [← tsum_mul_left]
    refine tsum_congr fun n => by ring
  have hon_GenPost : ∀ S ∈ GenPost num s t_end,
      ρ ({w | σ₀ w = τ₀} ∩ S) =
        ENNReal.ofReal (TorusModel.avg d l s (fun σ => if σ = τ₀ then (1 : ℝ) else 0)) * ρ S := by
    rintro S ⟨m, u, A, k, hA, rfl⟩
    -- Decompose `S` into countable pairwise-disjoint union of Boolean-atom cylinders `D c`:
    let eB : Fin (Fintype.card (Fin m → Bool)) ≃ (Fin m → Bool) := (Fintype.equivFin _).symm
    let P : Fin (Fintype.card (Fin m → Bool)) → Set ℝ := fun a =>
      Set.Ioc s t_end ∩ ⋂ i : Fin m, if eB a i = true then A i else (A i)ᶜ
    have hPm : ∀ a, MeasurableSet (P a) ∧ P a ⊆ Set.Ioc s t_end := fun a =>
      ⟨measurableSet_Ioc.inter (MeasurableSet.iInter fun i => by
        by_cases hb : eB a i = true
        · rw [ite_eq_left hb]; exact (hA i).1
        · rw [ite_eq_right hb]; exact (hA i).1.compl), Set.inter_subset_left⟩
    have hPd : Pairwise (fun a b => Disjoint (P a) (P b)) := by
      intro a b hab
      rw [Set.disjoint_left]; intro x hxa hxb
      apply hab; apply eB.injective; funext i
      have ha := Set.mem_iInter.mp hxa.2 i
      have hb := Set.mem_iInter.mp hxb.2 i
      cases h1 : eB a i <;> cases h2 : eB b i
      · rfl
      · simp [h1] at ha; simp [h2] at hb; exfalso; exact ha hb
      · simp [h1] at ha; simp [h2] at hb; exfalso; exact hb ha
      · rfl
    have hnum_atom_sum : ∀ (w : W0) (i : Fin m),
        num (u i) (A i) w = ∑ a : Fin (Fintype.card (Fin m → Bool)),
          if eB a i = true then num (u i) (P a) w else 0 := by
      intro w i
      have hbi : (Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ A i) =
          ((Finset.univ : Finset (Fin (Fintype.card (Fin m → Bool)))).filter (fun a => eB a i = true)).biUnion
            (fun a => (Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ P a)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hrN, hru, hrA⟩
          let b : Fin m → Bool := fun j => decide (t w r ∈ A j)
          refine ⟨eB.symm b, by simp [b, hrA], hrN, hru, (hA i).2 hrA, Set.mem_iInter.mpr fun j => ?_⟩
          simp only [Equiv.apply_symm_apply, b]
          by_cases hj : t w r ∈ A j <;> simp [hj]
        · rintro ⟨a, ha, hrN, hru, _, hrP⟩
          have := Set.mem_iInter.mp hrP i
          rw [ite_eq_left ha] at this
          exact ⟨hrN, hru, this⟩
      have hdisj_a : Set.PairwiseDisjoint
          (↑((Finset.univ : Finset (Fin (Fintype.card (Fin m → Bool)))).filter (fun a => eB a i = true)))
          (fun a => (Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ P a)) := by
        intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro r hr1 hr2
        exact Set.disjoint_left.mp (hPd hne) (Finset.mem_filter.mp hr1).2.2 (Finset.mem_filter.mp hr2).2.2
      dsimp only [num]
      rw [hbi, Finset.card_biUnion hdisj_a, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · congr 1; ext r; simp
      · rfl
    let validC := {c : TorusModel.E d l → Fin (Fintype.card (Fin m → Bool)) → ℕ //
      ∀ i : Fin m, (∑ a : Fin (Fintype.card (Fin m → Bool)), if eB a i = true then c (u i) a else 0) = k i}
    let D (c : validC) : Set W0 := {w | ∀ (e0 : TorusModel.E d l) (a : Fin (Fintype.card (Fin m → Bool))), num e0 (P a) w = c.1 e0 a}
    have hD_meas : ∀ c : validC, MeasurableSet (D c) := fun c => by
      have heq : D c = ⋂ e0, ⋂ a, {w | num e0 (P a) w = c.1 e0 a} := by ext w; simp [D]
      rw [heq]
      exact MeasurableSet.iInter fun e0 => MeasurableSet.iInter fun a =>
        hMeas e0 (P a) (hPm a).1 (measurableSet_singleton _)
    have hD_disj : Pairwise fun c₁ c₂ : validC => Disjoint (D c₁) (D c₂) := by
      intro c₁ c₂ hne; rw [Set.disjoint_left]; intro w h1 h2
      apply hne; apply Subtype.ext; funext e0 a; exact (h1 e0 a).symm.trans (h2 e0 a)
    have hS_eq : {w | ∀ i, num (u i) (A i) w = k i} = ⋃ c : validC, D c := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, D]
      constructor
      · intro h
        refine ⟨⟨fun e0 a => num e0 (P a) w, fun i => ?_⟩, fun _ _ => rfl⟩
        rw [← hnum_atom_sum w i]; exact h i
      · rintro ⟨c, hc⟩ i
        rw [hnum_atom_sum w i]
        simpa [hc] using c.2 i
    have hσ₀_D : ∀ c : validC,
        ρ ({w | σ₀ w = τ₀} ∩ D c) =
          ENNReal.ofReal (TorusModel.avg d l s (fun σ => if σ = τ₀ then (1 : ℝ) else 0)) * ρ (D c) := by
      intro c
      rw [hσ₀_eq, Set.iUnion_inter, measure_iUnion]
      · rw [havg_eq, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun p => ?_
        by_cases h : endpL d l p.1 p.2 = τ₀
        · rw [ite_eq_left h, ite_eq_left h]
          have htr := hcyl0_disj_atom p.1 p.2 P hPm hPd c.1
          rw [← ENNReal.ofReal_toReal (measure_ne_top ρ (cyl0 p.1 p.2 ∩ D c)), htr,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top ρ (D c))]
        · rw [ite_eq_right h, ite_eq_right h, Set.empty_inter, measure_empty, zero_mul]
      · intro p q hpq
        dsimp only [Function.onFun]
        by_cases hp : endpL d l p.1 p.2 = τ₀ <;> by_cases hq : endpL d l q.1 q.2 = τ₀
        · rw [ite_eq_left hp, ite_eq_left hq]
          exact (hcyl0_disj hpq).mono Set.inter_subset_left Set.inter_subset_left
        · rw [ite_eq_right hq, Set.empty_inter]; exact disjoint_bot_right
        · rw [ite_eq_right hp, Set.empty_inter]; exact disjoint_bot_left
        · rw [ite_eq_right hp, Set.empty_inter]; exact disjoint_bot_left
      · intro p
        by_cases h : endpL d l p.1 p.2 = τ₀
        · rw [ite_eq_left h]; exact (hcyl0_meas p.1 p.2).inter (hD_meas c)
        · rw [ite_eq_right h, Set.empty_inter]; exact MeasurableSet.empty
    rw [hS_eq, Set.inter_iUnion, measure_iUnion, measure_iUnion hD_disj hD_meas, ← ENNReal.tsum_mul_left]
    · exact tsum_congr hσ₀_D
    · intro c₁ c₂ hne; exact (hD_disj hne).mono Set.inter_subset_right Set.inter_subset_right
    · intro c; exact hσ₀_meas.inter (hD_meas c)
  -- Apply Dynkin's π-λ theorem (`MeasurableSpace.induction_on_inter`)!
  intro B hB
  refine MeasurableSpace.induction_on_inter (C := fun B _ =>
      ρ ({w | σ₀ w = τ₀} ∩ B) =
        ENNReal.ofReal (TorusModel.avg d l s (fun σ => if σ = τ₀ then (1 : ℝ) else 0)) * ρ B)
    (s := GenPost num s t_end) rfl (isPiSystem_GenPost num s t_end) ?_ ?_ ?_ ?_ B hB
  · simp
  · exact fun S hS => hon_GenPost S hS
  · intro t ht ih
    have ht_amb : MeasurableSet t := mPost_le num s t_end hMeas t ht
    have hdisj_tc : Disjoint ({w | σ₀ w = τ₀} ∩ t) ({w | σ₀ w = τ₀} ∩ tᶜ) :=
      Set.disjoint_left.mpr fun w h1 h2 => h2.2 h1.2
    have h1 : ρ ({w | σ₀ w = τ₀} ∩ t) + ρ ({w | σ₀ w = τ₀} ∩ tᶜ) = ρ {w | σ₀ w = τ₀} := by
      rw [← measure_union hdisj_tc (hσ₀_meas.inter ht_amb.compl)]
      congr 1; ext w; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    have h_univ : ρ {w | σ₀ w = τ₀} =
        ENNReal.ofReal (TorusModel.avg d l s (fun σ => if σ = τ₀ then (1 : ℝ) else 0)) := by
      have h := hon_GenPost Set.univ (univ_mem_GenPost num s t_end)
      simpa using h
    have h2 : ρ t + ρ tᶜ = 1 := by
      rw [← measure_union disjoint_compl_right ht_amb.compl, Set.union_compl_self, measure_univ]
    have h3 : ENNReal.ofReal (TorusModel.avg d l s (fun σ => if σ = τ₀ then (1 : ℝ) else 0)) * ρ t +
        ENNReal.ofReal (TorusModel.avg d l s (fun σ => if σ = τ₀ then (1 : ℝ) else 0)) * ρ tᶜ =
        ENNReal.ofReal (TorusModel.avg d l s (fun σ => if σ = τ₀ then (1 : ℝ) else 0)) := by
      rw [← mul_add, h2, mul_one]
    rw [ih, h_univ] at h1
    have hfin : ENNReal.ofReal (TorusModel.avg d l s (fun σ => if σ = τ₀ then (1 : ℝ) else 0)) * ρ t ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ρ t)
    exact (ENNReal.add_right_inj hfin).mp (h1.trans h3.symm)
  · intro f hf_disj hf_m ih
    rw [Set.inter_iUnion, measure_iUnion (fun i j hij => (hf_disj hij).mono Set.inter_subset_right Set.inter_subset_right)
        (fun i => hσ₀_meas.inter (mPost_le num s t_end hMeas _ (hf_m i))),
      measure_iUnion hf_disj (fun i => mPost_le num s t_end hMeas _ (hf_m i)), ← ENNReal.tsum_mul_left]
    exact tsum_congr ih

/-- Master expectation factorization: for any `mPost`-measurable nonnegative bounded
`H : Equiv.Perm (X d l) → W0 → ℝ`,
`∫ w, H (σ₀ w) w ∂ρ = ∫ w, TorusModel.avg d l s (fun τ₀ => H τ₀ w) ∂ρ`. -/
theorem integral_perm0_post {d l : ℕ} (hd : 0 < d) {s t_end : ℝ} (hs0 : 0 < s) (hs_lt : s < t_end)
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : W0 → ℕ) (e : W0 → ℕ → TorusModel.E d l) (t : W0 → ℕ → ℝ)
    (hOrd : ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ t_end ∧ ∀ j, j < k → t w j < t w k)
    (hMeas : ∀ u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card))
    (hPoiss : ∀ (n : ℕ) (u : Fin n → TorusModel.E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 t_end) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, ((Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ))
    (H : Equiv.Perm (TorusModel.X d l) → W0 → ℝ) {B : ℝ}
    (hH_nn : ∀ τ₀ w, 0 ≤ H τ₀ w) (hH_le : ∀ τ₀ w, H τ₀ w ≤ B)
    (hH_meas : ∀ τ₀, Measurable[mPost (fun u A w =>
      ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card) s t_end] (H τ₀)) :
    let n₀ : W0 → ℕ := fun w => ((Finset.range (N w)).filter (fun k => t w k ≤ s)).card
    let σ₀ : W0 → Equiv.Perm (TorusModel.X d l) := fun w =>
      ((List.range (n₀ w)).map (fun k => TorusModel.step d l (e w k))).reverse.prod
    Integrable (fun w => H (σ₀ w) w) ρ ∧
    Integrable (fun w => TorusModel.avg d l s (fun τ₀ => H τ₀ w)) ρ ∧
    ∫ w, H (σ₀ w) w ∂ρ = ∫ w, TorusModel.avg d l s (fun τ₀ => H τ₀ w) ∂ρ := by
  intro n₀ σ₀
  let num : TorusModel.E d l → Set ℝ → W0 → ℕ := fun u A w =>
    ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card
  have hmle := mPost_le num s t_end hMeas
  have hH_amb : ∀ τ₀, Measurable (H τ₀) := fun τ₀ => (hH_meas τ₀).mono hmle le_rfl
  -- Prove `σ₀` measurability (from `measure_perm0_inter_mPost`'s proof idea: `Set.univ` case? Let's get it directly!):
  have hσ₀_meas : ∀ τ₀, MeasurableSet {w | σ₀ w = τ₀} := by
    intro τ₀
    have ht_pos : 0 < t_end := lt_trans hs0 hs_lt
    let cyl0 (n : ℕ) (f : Fin n → TorusModel.E d l) : Set W0 :=
      {w | n₀ w = n ∧ ∀ j : Fin n, e w j.val = f j}
    have hcyl_m : ∀ n f, MeasurableSet (cyl0 n f) := by
      intro n f
      have hsplit : cyl0 n f = ⋃ (p : Σ n₂ : ℕ, Fin n₂ → TorusModel.E d l),
          {w | N w = n + p.1 ∧
            (∀ j : Fin n, t w j.val ≤ s ∧ e w j.val = f j) ∧
            (∀ j : Fin p.1, s < t w (n + j.val) ∧ e w (n + j.val) = p.2 j)} := by
        ext w; simp only [cyl0, Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · rintro ⟨hn₀, hf⟩
          have hn₀_le : n₀ w ≤ N w := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (N w))
          refine ⟨⟨N w - n, fun j => e w (n + j.val)⟩, by dsimp only; omega, fun j => ?_, fun j => ?_⟩
          · refine ⟨?_, hf j⟩
            by_contra hgt
            have hsub : (Finset.range (N w)).filter (fun r => t w r ≤ s) ⊆ Finset.range j.val := fun r hr => by
              rcases Finset.mem_filter.mp hr with ⟨hrN, hrt⟩
              refine Finset.mem_range.mpr ?_
              by_contra hge
              rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt'
              · exact hgt hrt
              · have := (hOrd w r (Finset.mem_range.mp hrN)).2.2 j.val hlt'; linarith [not_le.mp hgt]
            have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_range j.val)
            dsimp only [n₀] at hn₀; have := j.isLt; omega
          · refine ⟨?_, rfl⟩
            by_contra hle
            have htle : t w (n + j.val) ≤ s := not_lt.mp hle
            have hjlt : j.val < N w - n := j.isLt
            have hsub : Finset.range (n + j.val + 1) ⊆ (Finset.range (N w)).filter (fun r => t w r ≤ s) := fun r hr => by
              have hrlt := Finset.mem_range.mp hr
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrlt) with rfl | hlt'
              · exact htle
              · exact le_trans ((hOrd w (n + j.val) (by omega)).2.2 r hlt').le htle
            have hc := Finset.card_le_card hsub
            rw [Finset.card_range] at hc; dsimp only [n₀] at hn₀; omega
        · rintro ⟨⟨n₂, f₂⟩, hN, h1, h2⟩
          dsimp only at hN h2
          have hfilt : (Finset.range (N w)).filter (fun k => t w k ≤ s) = Finset.range n := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨hkN, hkt⟩
              by_contra hge
              have hlt2 : k - n < n₂ := by omega
              have hgt := (h2 ⟨k - n, hlt2⟩).1
              rw [show n + (k - n) = k by omega] at hgt; linarith
            · intro hkn; exact ⟨by omega, (h1 ⟨k, hkn⟩).1⟩
          exact ⟨by dsimp only [n₀]; rw [hfilt, Finset.card_range], fun j => (h1 j).2⟩
      rw [hsplit]
      exact MeasurableSet.iUnion fun p =>
        (poisson_two_interval_law hd ht_pos ρ N e t hOrd hMeas hPoiss hs0 hs_lt n p.1 f p.2).1
    have heq : {w | σ₀ w = τ₀} =
        ⋃ (p : Σ n : ℕ, Fin n → TorusModel.E d l), if endpL d l p.1 p.2 = τ₀ then cyl0 p.1 p.2 else ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hσ
        refine ⟨⟨n₀ w, fun j => e w j.val⟩, ?_⟩
        have hend : endpL d l (n₀ w) (fun j => e w j.val) = σ₀ w := by
          dsimp only [endpL, runL, σ₀]; congr 2
          refine List.map_congr_left fun r hr => by rw [dite_eq_left (List.mem_range.mp hr)]
        rw [hend, hσ, ite_eq_left rfl]; exact ⟨rfl, fun _ => rfl⟩
      · rintro ⟨⟨n, f⟩, hmem⟩
        by_cases h : endpL d l n f = τ₀
        · rw [ite_eq_left h] at hmem; rcases hmem with ⟨hn, hf⟩
          have hσeq : σ₀ w = endpL d l n f := by
            dsimp only [σ₀, endpL, runL]; rw [hn]; congr 2
            refine List.map_congr_left fun r hr => by
              have hrn := List.mem_range.mp hr; rw [dite_eq_left hrn, hf ⟨r, hrn⟩]
          exact hσeq.trans h
        · rw [ite_eq_right h] at hmem; exact False.elim hmem
    rw [heq]
    exact MeasurableSet.iUnion fun p => by
      by_cases h : endpL d l p.1 p.2 = τ₀
      · rw [ite_eq_left h]; exact hcyl_m p.1 p.2
      · rw [ite_eq_right h]; exact MeasurableSet.empty
  -- First prove the `lintegral` factorization by `Measurable.ennreal_induction`:
  let pPerm : Equiv.Perm (TorusModel.X d l) → ℝ := fun τ₀ =>
    TorusModel.avg d l s (fun σ => if σ = τ₀ then (1 : ℝ) else 0)
  have hpPerm_nn : ∀ τ₀, 0 ≤ pPerm τ₀ := fun τ₀ =>
    PoissonInsertion.avg_nonneg d l hs0.le fun σ => by split_ifs <;> norm_num
  have hlint_fact : ∀ (τ₀ : Equiv.Perm (TorusModel.X d l)) (g : W0 → ENNReal),
      Measurable[mPost num s t_end] g →
      ∫⁻ w in {w | σ₀ w = τ₀}, g w ∂ρ = ENNReal.ofReal (pPerm τ₀) * ∫⁻ w, g w ∂ρ := by
    intro τ₀ g hg
    refine @Measurable.ennreal_induction W0 (mPost num s t_end)
      (fun g => ∫⁻ w in {w | σ₀ w = τ₀}, g w ∂ρ = ENNReal.ofReal (pPerm τ₀) * ∫⁻ w, g w ∂ρ)
      ?_ ?_ ?_ g hg
    · intro c B hB
      have hB_amb : MeasurableSet B := hmle B hB
      rw [lintegral_indicator hB_amb, lintegral_indicator hB_amb, Measure.restrict_restrict hB_amb,
        setLIntegral_const, setLIntegral_const, Set.inter_comm]
      rw [measure_perm0_inter_mPost hd hs0 hs_lt ρ N e t hOrd hMeas hPoiss τ₀ B hB]
      ring
    · intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
      change ∫⁻ w in {w | σ₀ w = τ₀}, (f₁ w + f₂ w) ∂ρ = ENNReal.ofReal (pPerm τ₀) * ∫⁻ w, (f₁ w + f₂ w) ∂ρ
      rw [lintegral_add_left (hf₁.mono hmle le_rfl), lintegral_add_left (hf₁.mono hmle le_rfl),
        ih₁, ih₂, mul_add]
    · intro f hf hmono ih
      rw [lintegral_iSup (fun n => (hf n).mono hmle le_rfl) hmono,
        lintegral_iSup (fun n => (hf n).mono hmle le_rfl) hmono, ENNReal.mul_iSup]
      exact iSup_congr ih
  -- Express `TorusModel.avg d l s (fun τ₀ => H τ₀ w) = ∑ τ₀, pPerm τ₀ * H τ₀ w`:
  have havg_sum : ∀ w : W0, TorusModel.avg d l s (fun τ₀ => H τ₀ w) =
      ∑ τ₀ : Equiv.Perm (TorusModel.X d l), pPerm τ₀ * H τ₀ w := by
    intro w
    have hpt : (fun σ : Equiv.Perm (TorusModel.X d l) => H σ w) =
        fun σ => ∑ τ₀ : Equiv.Perm (TorusModel.X d l), (if σ = τ₀ then (1 : ℝ) else 0) * H τ₀ w :=
      funext fun σ => by simp
    have havg_fsum : ∀ (S : Finset (Equiv.Perm (TorusModel.X d l)))
        (F : Equiv.Perm (TorusModel.X d l) → Equiv.Perm (TorusModel.X d l) → ℝ),
        TorusModel.avg d l s (fun σ => ∑ τ₀ ∈ S, F τ₀ σ) =
        ∑ τ₀ ∈ S, TorusModel.avg d l s (F τ₀) := by
      intro S F
      induction S using Finset.induction_on with
      | empty => simp [TorusModel.avg_const]
      | @insert a S' ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [PoissonInsertion.avg_add, ih]
    rw [hpt, havg_fsum]
    refine Finset.sum_congr rfl fun τ₀ _ => ?_
    rw [show (fun σ => (if σ = τ₀ then (1 : ℝ) else 0) * H τ₀ w) =
        fun σ => H τ₀ w * (if σ = τ₀ then (1 : ℝ) else 0) by funext σ; ring,
      PoissonInsertion.avg_mul_const]
    ring
  have hH_int : ∀ τ₀, Integrable (H τ₀) ρ := fun τ₀ =>
    Integrable.of_bound (hH_amb τ₀).aestronglyMeasurable (max B 0)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (hH_nn τ₀ w)]; exact (hH_le τ₀ w).trans (le_max_left _ _))
  have hH_ind_int : ∀ τ₀, Integrable (fun w => if σ₀ w = τ₀ then H τ₀ w else 0) ρ := fun τ₀ => by
    have hmeas_ind : Measurable (fun w => if σ₀ w = τ₀ then H τ₀ w else 0) :=
      Measurable.ite (hσ₀_meas τ₀) (hH_amb τ₀) measurable_const
    exact Integrable.of_bound hmeas_ind.aestronglyMeasurable (max B 0)
      (Filter.Eventually.of_forall fun w => by
        split_ifs
        · rw [Real.norm_of_nonneg (hH_nn τ₀ w)]; exact (hH_le τ₀ w).trans (le_max_left _ _)
        · rw [norm_zero]; exact le_max_right _ _)
  have hLHS_eq : (fun w => H (σ₀ w) w) = fun w => ∑ τ₀ : Equiv.Perm (TorusModel.X d l),
      if σ₀ w = τ₀ then H τ₀ w else 0 := funext fun w => by simp
  have hLHS_int : Integrable (fun w => H (σ₀ w) w) ρ := by
    rw [hLHS_eq]; exact integrable_finset_sum _ fun τ₀ _ => hH_ind_int τ₀
  have hRHS_int : Integrable (fun w => TorusModel.avg d l s (fun τ₀ => H τ₀ w)) ρ := by
    have heq : (fun w => TorusModel.avg d l s (fun τ₀ => H τ₀ w)) =
        fun w => ∑ τ₀ : Equiv.Perm (TorusModel.X d l), pPerm τ₀ * H τ₀ w := funext havg_sum
    rw [heq]
    exact integrable_finset_sum _ fun τ₀ _ => (hH_int τ₀).const_mul _
  refine ⟨hLHS_int, hRHS_int, ?_⟩
  rw [hLHS_eq, integral_finset_sum _ (fun τ₀ _ => hH_ind_int τ₀)]
  have hRHS_eq : ∫ w, TorusModel.avg d l s (fun τ₀ => H τ₀ w) ∂ρ =
      ∑ τ₀ : Equiv.Perm (TorusModel.X d l), pPerm τ₀ * ∫ w, H τ₀ w ∂ρ := by
    simp_rw [havg_sum]
    rw [integral_finset_sum _ (fun τ₀ _ => (hH_int τ₀).const_mul _)]
    refine Finset.sum_congr rfl fun τ₀ _ => integral_const_mul _ _
  rw [hRHS_eq]
  refine Finset.sum_congr rfl fun τ₀ _ => ?_
  have h1 : ∫ w, (if σ₀ w = τ₀ then H τ₀ w else 0) ∂ρ = ∫ w in {w | σ₀ w = τ₀}, H τ₀ w ∂ρ := by
    rw [← integral_indicator (hσ₀_meas τ₀)]
    congr 1; ext w; by_cases h : σ₀ w = τ₀ <;> simp [Set.indicator, h]
  rw [h1, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun w => hH_nn τ₀ w))
      (hH_amb τ₀).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun w => hH_nn τ₀ w))
      (hH_amb τ₀).aestronglyMeasurable]
  have hg_m : Measurable[mPost num s t_end] (fun w => ENNReal.ofReal (H τ₀ w)) :=
    ENNReal.measurable_ofReal.comp (hH_meas τ₀)
  rw [hlint_fact τ₀ (fun w => ENNReal.ofReal (H τ₀ w)) hg_m, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hpPerm_nn τ₀)]

end IndependenceAndTimeSplit

end

end TothWeightedMultipleArcs.TimeSplitLaw
