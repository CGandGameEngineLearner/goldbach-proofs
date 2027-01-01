import Mathlib
import Conjectures.EdgePublic.TothIntermediateArcExclusion
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
import Conjectures.EdgePublic.TothWeightedMultipleArcs.MultiArcBound

/-!
  Step 4a for `TothWeightedMultipleArcs`:
  Pure `TorusModel.avg` decay estimates for:
  1. `avg_coordSegWeight_sq_le`: 3-way split (`dist < n₀`, `n₀ ≤ dist ≤ m₀` via Q30,
     `dist > m₀` via `hwsq` Markov) for `∑ x, (coordSegWeight σ T shiftA u i x)^2`.
  2. `avg_uncutCycleSq_le`: 3-way split (`dist < n₀`, `n₀ ≤ dist ≤ m₀` via Q30,
     `dist > m₀` via `huncut` Markov) for `uncutCycleSq σ T shiftA u i`.
  3. `avg_cut_hits_short_orbit_le`: averaging over `z₀ : X d l`, the probability that
     `shiftedCut t z₀` hits a set of size `≤ n₀` is at most `k * n₀ / V`.
  4. `seqAvg_box_tv_le`: Poisson total-variation bound `|E_{t₁}[g] - E_{t₂}[g]| ≤ M * |S| * |t₁ - t₂|`
     for any bounded observable depending only on the edge word restricted to a finite set `S ⊆ E d l`.
  5. `seqAvg_path_prob_le`: probability of a monotone length-`K` nearest-neighbor path from `x`
     in `(0, t]` is at most `(2 * d * t)^K / K!`.
-/

namespace TothWeightedMultipleArcs.OverlapDecay

open Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
open TothWeightedMultipleArcs.MultiArcBound
open scoped BigOperators Classical

noncomputable section

/-- Minimal directed step from `x` to `y` along a permutation `σ` when `y ∈ cycleFinset σ x`. -/
lemma exists_firstHit_of_mem_cycleFinset {d l : ℕ} (σ : Equiv.Perm (X d l)) {x y : X d l}
    (hmem : y ∈ cycleFinset σ x) (hne : x ≠ y) :
    ∃ r : ℕ, 1 ≤ r ∧ r < len d l σ x ∧
      (σ : X d l → X d l)^[r] x = y ∧
      ∀ t : ℕ, 0 < t → t < r → (σ : X d l → X d l)^[t] x ≠ y := by
  have hex : ∃ r : ℕ, 0 < r ∧ (σ : X d l → X d l)^[r] x = y := by
    rcases (mem_cycleFinset_iff_exists_iterate σ x y).mp hmem with ⟨r, hr⟩
    by_cases hr0 : r = 0
    · subst hr0; exact absurd hr hne
    · exact ⟨r, Nat.pos_of_ne_zero hr0, hr⟩
  let r₀ := Nat.find hex
  have hr₀_spec := Nat.find_spec hex
  have hr₀_min : ∀ t : ℕ, 0 < t → t < r₀ → (σ : X d l → X d l)^[t] x ≠ y := fun t ht hlt heq =>
    Nat.find_min hex hlt ⟨ht, heq⟩
  have hr₀_lt_len : r₀ < len d l σ x := by
    by_contra hge
    have hle : len d l σ x ≤ r₀ := not_lt.mp hge
    have hper : (σ : X d l → X d l)^[len d l σ x] x = x := (len_spec d l σ x).2.2.1
    have hlen_pos : 0 < len d l σ x := len_pos d l σ x
    have hred : (σ : X d l → X d l)^[r₀ - len d l σ x] x = y := by
      have h1 : (σ : X d l → X d l)^[r₀] x =
          (σ : X d l → X d l)^[r₀ - len d l σ x] ((σ : X d l → X d l)^[len d l σ x] x) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
      rw [hper] at h1
      exact h1.symm.trans hr₀_spec.2
    by_cases hsub0 : r₀ - len d l σ x = 0
    · rw [hsub0] at hred; exact hne hred
    · exact hr₀_min (r₀ - len d l σ x) (Nat.pos_of_ne_zero hsub0) (by omega) hred
  exact ⟨r₀, hr₀_spec.1, hr₀_lt_len, hr₀_spec.2, hr₀_min⟩

/-- If `x, y ∈ inArc σ T hT s` and `x ≠ y`, then EITHER `x` hits `y` or `y` hits `x`
in `< (inArc σ T hT s).card` steps! -/
lemma exists_firstHit_of_same_inArc {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) {s : Fin k} {x y : X d l}
    (hx : x ∈ inArc σ T hT s) (hy : y ∈ inArc σ T hT s) (hne : x ≠ y) :
    (∃ r : ℕ, 1 ≤ r ∧ r < (inArc σ T hT s).card ∧
      (σ : X d l → X d l)^[r] x = y ∧
      ∀ t : ℕ, 0 < t → t < r → (σ : X d l → X d l)^[t] x ≠ y) ∨
    (∃ r : ℕ, 1 ≤ r ∧ r < (inArc σ T hT s).card ∧
      (σ : X d l → X d l)^[r] y = x ∧
      ∀ t : ℕ, 0 < t → t < r → (σ : X d l → X d l)^[t] y ≠ x) := by
  have hL : (inArc σ T hT s).card = inLen σ T hT s := card_inArc σ T hT s
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
  rw [Finset.mem_Icc] at ha hb
  have hab : a ≠ b := fun h => hne (by rw [h])
  let base : X d l := T ((segPerm σ T hT)⁻¹ s)
  have hreach : ∀ {p q : ℕ}, 1 ≤ p → p < q → q ≤ inLen σ T hT s →
      ∃ r : ℕ, 1 ≤ r ∧ r < (inArc σ T hT s).card ∧
        (σ : X d l → X d l)^[r] ((σ : X d l → X d l)^[p] base) = (σ : X d l → X d l)^[q] base ∧
        ∀ t : ℕ, 0 < t → t < r →
          (σ : X d l → X d l)^[t] ((σ : X d l → X d l)^[p] base) ≠ (σ : X d l → X d l)^[q] base := by
    intro p q hp hpq hq
    have hex : ∃ r : ℕ, 0 < r ∧
        (σ : X d l → X d l)^[r] ((σ : X d l → X d l)^[p] base) = (σ : X d l → X d l)^[q] base :=
      ⟨q - p, by omega, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hpq.le]⟩
    let r₀ := Nat.find hex
    have hr₀ := Nat.find_spec hex
    have hr₀_le : r₀ ≤ q - p := Nat.find_min' hex ⟨by omega, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hpq.le]⟩
    refine ⟨r₀, hr₀.1, by rw [hL]; omega, hr₀.2, fun t ht hlt heq => Nat.find_min hex hlt ⟨ht, heq⟩⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact Or.inl (hreach ha.1 hlt hb.2)
  · exact Or.inr (hreach hb.1 hgt ha.2)

/-- Deterministic 3-way split for `∑ x, (coordSegWeight σ T hT shiftA u i x)^2`:
bounded by `2 * n₀ * u_max + u-weighted Mid(n₀, m₀) + 1_{∃ x, m₀ < inLen σ T hT x}`. -/
lemma coordSegWeight_sq_three_way {d l k j : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T)
    (shiftA : X d l → Fin j → X d l) (hshift_inj : ∀ i, Function.Injective (fun z => shiftA z i))
    (u : X d l → ℝ) (hu_nn : ∀ z, 0 ≤ u z) (hu_sum : ∑ z : X d l, u z = 1)
    {u_max : ℝ} (hu_max : ∀ z, u z ≤ u_max) (i : Fin j) (n₀ m₀ : ℕ) (hn₀ : 1 ≤ n₀) :
    let Mid := fun x y =>
      (∃ r : ℕ, n₀ ≤ r ∧ r ≤ m₀ ∧ (σ : X d l → X d l)^[r] x = y ∧
        ∀ t : ℕ, 0 < t → t < r → (σ : X d l → X d l)^[t] x ≠ y) ∨
      (∃ r : ℕ, n₀ ≤ r ∧ r ≤ m₀ ∧ (σ : X d l → X d l)^[r] y = x ∧
        ∀ t : ℕ, 0 < t → t < r → (σ : X d l → X d l)^[t] y ≠ x)
    ∑ x : Fin k, (coordSegWeight σ T hT shiftA u i x) ^ 2 ≤
      2 * (n₀ : ℝ) * u_max +
      (∑ z₁ : X d l, ∑ z₂ : X d l, u z₁ * u z₂ *
        if Mid (shiftA z₁ i) (shiftA z₂ i) then (1 : ℝ) else 0) +
      if ∃ x : Fin k, m₀ < inLen σ T hT x then (1 : ℝ) else 0 := by
  intro Mid
  -- Expand `∑ x, (coordSegWeight i x)^2 = ∑ z₁, ∑ z₂, u z₁ * u z₂ * 1_{∃ x, shiftA z₁ i ∈ inArc x ∧ shiftA z₂ i ∈ inArc x}`:
  have hexp : ∑ x : Fin k, (coordSegWeight σ T hT shiftA u i x) ^ 2 =
      ∑ z₁ : X d l, ∑ z₂ : X d l,
        if ∃ x : Fin k, shiftA z₁ i ∈ inArc σ T hT x ∧ shiftA z₂ i ∈ inArc σ T hT x
        then u z₁ * u z₂ else 0 := by
    have h1 : ∀ x : Fin k, (coordSegWeight σ T hT shiftA u i x) ^ 2 =
        ∑ z₁ : X d l, ∑ z₂ : X d l,
          if shiftA z₁ i ∈ inArc σ T hT x ∧ shiftA z₂ i ∈ inArc σ T hT x then u z₁ * u z₂ else 0 := by
      intro x
      unfold coordSegWeight
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      by_cases h1 : shiftA z₁ i ∈ inArc σ T hT x <;> by_cases h2 : shiftA z₂ i ∈ inArc σ T hT x <;>
        simp [h1, h2]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    by_cases hex : ∃ x : Fin k, shiftA z₁ i ∈ inArc σ T hT x ∧ shiftA z₂ i ∈ inArc σ T hT x
    · rw [ite_eq_left hex]
      rcases hex with ⟨x₀, hx₀⟩
      rw [Finset.sum_eq_single x₀]
      · exact ite_eq_left hx₀
      · intro x _ hne
        refine ite_eq_right fun hx => hne (inArc_unique σ T hT hx.1 hx₀.1)
      · intro h; exact absurd (Finset.mem_univ x₀) h
    · rw [ite_eq_right hex]
      refine Finset.sum_eq_zero fun x _ => ite_eq_right fun hx => hex ⟨x, hx⟩
  rw [hexp]
  let Small (x y : X d l) : Prop :=
    (∃ r < n₀, (σ : X d l → X d l)^[r] x = y) ∨ (∃ r < n₀, (σ : X d l → X d l)^[r] y = x)
  have hpt : ∀ z₁ z₂ : X d l,
      (if ∃ x : Fin k, shiftA z₁ i ∈ inArc σ T hT x ∧ shiftA z₂ i ∈ inArc σ T hT x then u z₁ * u z₂ else 0) ≤
      (if Small (shiftA z₁ i) (shiftA z₂ i) then u z₁ * u z₂ else 0) +
      u z₁ * u z₂ * (if Mid (shiftA z₁ i) (shiftA z₂ i) then (1 : ℝ) else 0) +
      u z₁ * u z₂ * (if ∃ x : Fin k, m₀ < inLen σ T hT x then (1 : ℝ) else 0) := by
    intro z₁ z₂
    have hunn : 0 ≤ u z₁ * u z₂ := mul_nonneg (hu_nn z₁) (hu_nn z₂)
    by_cases hsame : ∃ x : Fin k, shiftA z₁ i ∈ inArc σ T hT x ∧ shiftA z₂ i ∈ inArc σ T hT x
    · rw [ite_eq_left hsame]
      by_cases hsm : Small (shiftA z₁ i) (shiftA z₂ i)
      · rw [ite_eq_left hsm]; split_ifs <;> linarith
      · by_cases hmd : Mid (shiftA z₁ i) (shiftA z₂ i)
        · rw [ite_eq_left hmd]; split_ifs <;> linarith
        · rcases hsame with ⟨x₀, hx1, hx2⟩
          have hne : shiftA z₁ i ≠ shiftA z₂ i := by
            intro heq; apply hsm; exact Or.inl ⟨0, by omega, heq⟩
          have hhit := exists_firstHit_of_same_inArc σ T hT hx1 hx2 hne
          have hbig : ∃ x : Fin k, m₀ < inLen σ T hT x := by
            refine ⟨x₀, ?_⟩
            rw [← card_inArc σ T hT x₀]
            rcases hhit with ⟨r, hr1, hrL, hreq, hrmin⟩ | ⟨r, hr1, hrL, hreq, hrmin⟩
            · have hrge : n₀ ≤ r := by
                by_contra hlt; exact hsm (Or.inl ⟨r, not_le.mp hlt, hreq⟩)
              have hrgt : m₀ < r := by
                by_contra hle; exact hmd (Or.inl ⟨r, hrge, not_lt.mp hle, hreq, hrmin⟩)
              omega
            · have hrge : n₀ ≤ r := by
                by_contra hlt; exact hsm (Or.inr ⟨r, not_le.mp hlt, hreq⟩)
              have hrgt : m₀ < r := by
                by_contra hle; exact hmd (Or.inr ⟨r, hrge, not_lt.mp hle, hreq, hrmin⟩)
              omega
          rw [ite_eq_left hbig, mul_one]; split_ifs <;> linarith
    · rw [ite_eq_right hsame]
      have h1 : 0 ≤ if Small (shiftA z₁ i) (shiftA z₂ i) then u z₁ * u z₂ else 0 := by
        split_ifs; exact hunn; exact le_rfl
      have h2 : 0 ≤ u z₁ * u z₂ * (if Mid (shiftA z₁ i) (shiftA z₂ i) then (1 : ℝ) else 0) := by
        split_ifs <;> linarith
      have h3 : 0 ≤ u z₁ * u z₂ * (if ∃ x : Fin k, m₀ < inLen σ T hT x then (1 : ℝ) else 0) := by
        split_ifs <;> linarith
      linarith
  have hsum_le := Finset.sum_le_sum fun z₁ (_ : z₁ ∈ Finset.univ) =>
    Finset.sum_le_sum fun z₂ (_ : z₂ ∈ Finset.univ) => hpt z₁ z₂
  simp_rw [Finset.sum_add_distrib] at hsum_le
  -- Bound the `Small` double sum by `2 * n₀ * u_max`:
  have hsmall_le : (∑ z₁ : X d l, ∑ z₂ : X d l,
      if Small (shiftA z₁ i) (shiftA z₂ i) then u z₁ * u z₂ else 0) ≤ 2 * (n₀ : ℝ) * u_max := by
    have hper_z1 : ∀ z₁ : X d l, (∑ z₂ : X d l,
        if Small (shiftA z₁ i) (shiftA z₂ i) then u z₁ * u z₂ else 0) ≤ u z₁ * (2 * (n₀ : ℝ) * u_max) := by
      intro z₁
      let S_z1 : Finset (X d l) := Finset.univ.filter (fun z₂ => Small (shiftA z₁ i) (shiftA z₂ i))
      have hcard_le : S_z1.card ≤ 2 * n₀ := by
        have hsub : S_z1.image (fun z₂ => shiftA z₂ i) ⊆
            (Finset.range n₀).image (fun r => (σ : X d l → X d l)^[r] (shiftA z₁ i)) ∪
            (Finset.range n₀).image (fun r => ((σ⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[r] (shiftA z₁ i)) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨z₂, hz₂, rfl⟩
          rcases (Finset.mem_filter.mp hz₂).2 with ⟨r, hr, heq⟩ | ⟨r, hr, heq⟩
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, heq⟩)
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, ?_⟩)
            rw [← heq]
            clear heq hr hz₂
            induction r with
            | zero => rfl
            | succ r ih =>
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
              simpa [Equiv.Perm.inv_def] using ih
        have h1 : S_z1.card = (S_z1.image (fun z₂ => shiftA z₂ i)).card :=
          (Finset.card_image_of_injective S_z1 (hshift_inj i)).symm
        rw [h1]
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
        have c1 := Finset.card_image_le (s := Finset.range n₀) (f := fun r => (σ : X d l → X d l)^[r] (shiftA z₁ i))
        have c2 := Finset.card_image_le (s := Finset.range n₀) (f := fun r => ((σ⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[r] (shiftA z₁ i))
        rw [Finset.card_range] at c1 c2; omega
      rw [← Finset.sum_filter]
      calc ∑ z₂ ∈ S_z1, u z₁ * u z₂
          ≤ ∑ _z₂ ∈ S_z1, u z₁ * u_max :=
            Finset.sum_le_sum fun z₂ _ => mul_le_mul_of_nonneg_left (hu_max z₂) (hu_nn z₁)
        _ = (S_z1.card : ℝ) * (u z₁ * u_max) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (n₀ : ℝ)) * (u z₁ * u_max) := by
            have hu_max_nn : 0 ≤ u_max := le_trans (hu_nn 0) (hu_max 0)
            have hc : (S_z1.card : ℝ) ≤ 2 * (n₀ : ℝ) := by exact_mod_cast hcard_le
            exact mul_le_mul_of_nonneg_right hc (mul_nonneg (hu_nn z₁) hu_max_nn)
        _ = u z₁ * (2 * (n₀ : ℝ) * u_max) := by ring
    calc _ ≤ ∑ z₁ : X d l, u z₁ * (2 * (n₀ : ℝ) * u_max) := Finset.sum_le_sum fun z₁ _ => hper_z1 z₁
      _ = (∑ z₁ : X d l, u z₁) * (2 * (n₀ : ℝ) * u_max) := (Finset.sum_mul _ _ _).symm
      _ = 2 * (n₀ : ℝ) * u_max := by rw [hu_sum, one_mul]
  have hbig_eq : (∑ z₁ : X d l, ∑ z₂ : X d l,
      u z₁ * u z₂ * (if ∃ x : Fin k, m₀ < inLen σ T hT x then (1 : ℝ) else 0)) =
      if ∃ x : Fin k, m₀ < inLen σ T hT x then (1 : ℝ) else 0 := by
    have h1 : ∀ z₁ : X d l, (∑ z₂ : X d l, u z₁ * u z₂ * (if ∃ x : Fin k, m₀ < inLen σ T hT x then (1 : ℝ) else 0)) = u z₁ * (if ∃ x : Fin k, m₀ < inLen σ T hT x then (1 : ℝ) else 0) := fun z₁ => by rw [← Finset.sum_mul, ← Finset.mul_sum, hu_sum, mul_one]
    simp_rw [h1, ← Finset.sum_mul, hu_sum, one_mul]
  linarith [hsum_le, hsmall_le, hbig_eq]

/-- Deterministic 3-way split for `uncutCycleSq σ T shiftA u i`:
bounded by `2 * n₀ * u_max + u-weighted Mid(n₀, m₀) + 1_{m₀ / V < maxUncut σ T}`. -/
lemma uncutCycleSq_three_way {d l k j : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l)
    (shiftA : X d l → Fin j → X d l) (hshift_inj : ∀ i, Function.Injective (fun z => shiftA z i))
    (u : X d l → ℝ) (hu_nn : ∀ z, 0 ≤ u z) (hu_sum : ∑ z : X d l, u z = 1)
    {u_max : ℝ} (hu_max : ∀ z, u z ≤ u_max) (i : Fin j) (n₀ m₀ : ℕ) (hn₀ : 1 ≤ n₀) :
    let Mid := fun x y =>
      (∃ r : ℕ, n₀ ≤ r ∧ r ≤ m₀ ∧ (σ : X d l → X d l)^[r] x = y ∧
        ∀ t : ℕ, 0 < t → t < r → (σ : X d l → X d l)^[t] x ≠ y) ∨
      (∃ r : ℕ, n₀ ≤ r ∧ r ≤ m₀ ∧ (σ : X d l → X d l)^[r] y = x ∧
        ∀ t : ℕ, 0 < t → t < r → (σ : X d l → X d l)^[t] y ≠ x)
    uncutCycleSq σ T shiftA u i ≤
      2 * (n₀ : ℝ) * u_max +
      (∑ z₁ : X d l, ∑ z₂ : X d l, u z₁ * u z₂ *
        if Mid (shiftA z₁ i) (shiftA z₂ i) then (1 : ℝ) else 0) +
      if (m₀ : ℝ) / (V d l : ℝ) < maxUncut σ T then (1 : ℝ) else 0 := by
  intro Mid
  unfold uncutCycleSq
  let Small (x y : X d l) : Prop :=
    (∃ r < n₀, (σ : X d l → X d l)^[r] x = y) ∨ (∃ r < n₀, (σ : X d l → X d l)^[r] y = x)
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hpt : ∀ z₁ z₂ : X d l,
      (if (∀ x : Fin k, T x ∉ cycleFinset σ (shiftA z₁ i)) ∧
          shiftA z₂ i ∈ cycleFinset σ (shiftA z₁ i)
       then u z₁ * u z₂ else 0) ≤
      (if Small (shiftA z₁ i) (shiftA z₂ i) then u z₁ * u z₂ else 0) +
      u z₁ * u z₂ * (if Mid (shiftA z₁ i) (shiftA z₂ i) then (1 : ℝ) else 0) +
      u z₁ * u z₂ * (if (m₀ : ℝ) / (V d l : ℝ) < maxUncut σ T then (1 : ℝ) else 0) := by
    intro z₁ z₂
    have hunn : 0 ≤ u z₁ * u z₂ := mul_nonneg (hu_nn z₁) (hu_nn z₂)
    by_cases hunc : (∀ x : Fin k, T x ∉ cycleFinset σ (shiftA z₁ i)) ∧
        shiftA z₂ i ∈ cycleFinset σ (shiftA z₁ i)
    · rw [ite_eq_left hunc]
      by_cases hsm : Small (shiftA z₁ i) (shiftA z₂ i)
      · rw [ite_eq_left hsm]; split_ifs <;> linarith
      · by_cases hmd : Mid (shiftA z₁ i) (shiftA z₂ i)
        · rw [ite_eq_left hmd]; split_ifs <;> linarith
        · have hne : shiftA z₁ i ≠ shiftA z₂ i := by
            intro heq; apply hsm; exact Or.inl ⟨0, by omega, heq⟩
          obtain ⟨r, hr1, hrL, hreq, hrmin⟩ := exists_firstHit_of_mem_cycleFinset σ hunc.2 hne
          have hrge : n₀ ≤ r := by by_contra hlt; exact hsm (Or.inl ⟨r, not_le.mp hlt, hreq⟩)
          have hrgt : m₀ < r := by by_contra hle; exact hmd (Or.inl ⟨r, hrge, not_lt.mp hle, hreq, hrmin⟩)
          have hmax : (m₀ : ℝ) / (V d l : ℝ) < maxUncut σ T := by
            have hle_max : (len d l σ (shiftA z₁ i) : ℝ) / (V d l : ℝ) ≤ maxUncut σ T := by
              unfold maxUncut
              refine div_le_div_of_nonneg_right ?_ hV_pos.le
              exact_mod_cast Finset.le_sup (f := len d l σ)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ (shiftA z₁ i), hunc.1⟩)
            have hlt_len : (m₀ : ℝ) / (V d l : ℝ) < (len d l σ (shiftA z₁ i) : ℝ) / (V d l : ℝ) :=
              div_lt_div_of_pos_right (by exact_mod_cast (by omega : m₀ < len d l σ (shiftA z₁ i))) hV_pos
            exact lt_of_lt_of_le hlt_len hle_max
          rw [ite_eq_left hmax, mul_one]; split_ifs <;> linarith
    · rw [ite_eq_right hunc]
      have h1 : 0 ≤ if Small (shiftA z₁ i) (shiftA z₂ i) then u z₁ * u z₂ else 0 := by
        split_ifs; exact hunn; exact le_rfl
      have h2 : 0 ≤ u z₁ * u z₂ * (if Mid (shiftA z₁ i) (shiftA z₂ i) then (1 : ℝ) else 0) := by
        split_ifs <;> linarith
      have h3 : 0 ≤ u z₁ * u z₂ * (if (m₀ : ℝ) / (V d l : ℝ) < maxUncut σ T then (1 : ℝ) else 0) := by
        split_ifs <;> linarith
      linarith
  have hsum_le := Finset.sum_le_sum fun z₁ (_ : z₁ ∈ Finset.univ) =>
    Finset.sum_le_sum fun z₂ (_ : z₂ ∈ Finset.univ) => hpt z₁ z₂
  simp_rw [Finset.sum_add_distrib] at hsum_le
  have hsmall_le : (∑ z₁ : X d l, ∑ z₂ : X d l,
      if Small (shiftA z₁ i) (shiftA z₂ i) then u z₁ * u z₂ else 0) ≤ 2 * (n₀ : ℝ) * u_max := by
    have hper_z1 : ∀ z₁ : X d l, (∑ z₂ : X d l,
        if Small (shiftA z₁ i) (shiftA z₂ i) then u z₁ * u z₂ else 0) ≤ u z₁ * (2 * (n₀ : ℝ) * u_max) := by
      intro z₁
      let S_z1 : Finset (X d l) := Finset.univ.filter (fun z₂ => Small (shiftA z₁ i) (shiftA z₂ i))
      have hcard_le : S_z1.card ≤ 2 * n₀ := by
        have hsub : S_z1.image (fun z₂ => shiftA z₂ i) ⊆
            (Finset.range n₀).image (fun r => (σ : X d l → X d l)^[r] (shiftA z₁ i)) ∪
            (Finset.range n₀).image (fun r => ((σ⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[r] (shiftA z₁ i)) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨z₂, hz₂, rfl⟩
          rcases (Finset.mem_filter.mp hz₂).2 with ⟨r, hr, heq⟩ | ⟨r, hr, heq⟩
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, heq⟩)
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, ?_⟩)
            rw [← heq]
            clear heq hr hz₂
            induction r with
            | zero => rfl
            | succ r ih =>
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
              simpa [Equiv.Perm.inv_def] using ih
        have h1 : S_z1.card = (S_z1.image (fun z₂ => shiftA z₂ i)).card :=
          (Finset.card_image_of_injective S_z1 (hshift_inj i)).symm
        rw [h1]
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
        have c1 := Finset.card_image_le (s := Finset.range n₀) (f := fun r => (σ : X d l → X d l)^[r] (shiftA z₁ i))
        have c2 := Finset.card_image_le (s := Finset.range n₀) (f := fun r => ((σ⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[r] (shiftA z₁ i))
        rw [Finset.card_range] at c1 c2; omega
      rw [← Finset.sum_filter]
      calc ∑ z₂ ∈ S_z1, u z₁ * u z₂
          ≤ ∑ _z₂ ∈ S_z1, u z₁ * u_max :=
            Finset.sum_le_sum fun z₂ _ => mul_le_mul_of_nonneg_left (hu_max z₂) (hu_nn z₁)
        _ = (S_z1.card : ℝ) * (u z₁ * u_max) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (n₀ : ℝ)) * (u z₁ * u_max) := by
            have hu_max_nn : 0 ≤ u_max := le_trans (hu_nn 0) (hu_max 0)
            have hc : (S_z1.card : ℝ) ≤ 2 * (n₀ : ℝ) := by exact_mod_cast hcard_le
            exact mul_le_mul_of_nonneg_right hc (mul_nonneg (hu_nn z₁) hu_max_nn)
        _ = u z₁ * (2 * (n₀ : ℝ) * u_max) := by ring
    calc _ ≤ ∑ z₁ : X d l, u z₁ * (2 * (n₀ : ℝ) * u_max) := Finset.sum_le_sum fun z₁ _ => hper_z1 z₁
      _ = (∑ z₁ : X d l, u z₁) * (2 * (n₀ : ℝ) * u_max) := (Finset.sum_mul _ _ _).symm
      _ = 2 * (n₀ : ℝ) * u_max := by rw [hu_sum, one_mul]
  have hbig_eq : (∑ z₁ : X d l, ∑ z₂ : X d l,
      u z₁ * u z₂ * (if (m₀ : ℝ) / (V d l : ℝ) < maxUncut σ T then (1 : ℝ) else 0)) =
      if (m₀ : ℝ) / (V d l : ℝ) < maxUncut σ T then (1 : ℝ) else 0 := by
    have h1 : ∀ z₁ : X d l, (∑ z₂ : X d l, u z₁ * u z₂ * (if (m₀ : ℝ) / (V d l : ℝ) < maxUncut σ T then (1 : ℝ) else 0)) = u z₁ * (if (m₀ : ℝ) / (V d l : ℝ) < maxUncut σ T then (1 : ℝ) else 0) := fun z₁ => by rw [← Finset.sum_mul, ← Finset.mul_sum, hu_sum, mul_one]
    simp_rw [h1, ← Finset.sum_mul, hu_sum, one_mul]
  linarith [hsum_le, hsmall_le, hbig_eq]

/-- Averaged over the cut shift `z₀ : X d l`, the fraction of shifts where `shiftedCut t z₀`
hits a fixed finite set `S : Finset (X d l)` is at most `k * S.card / V`. -/
lemma avg_shift_cut_hits_le {d l r k : ℕ} (t : BoxInj d l r k) (S : Finset (X d l)) :
    (1 / (V d l : ℝ)) * ∑ z₀ : X d l, (if ∃ x : Fin k, shiftedCut t z₀ x ∈ S then (1 : ℝ) else 0) ≤
      (k : ℝ) * (S.card : ℝ) / (V d l : ℝ) := by
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hpt : ∀ z₀ : X d l, (if ∃ x : Fin k, shiftedCut t z₀ x ∈ S then (1 : ℝ) else 0) ≤
      ∑ x : Fin k, if shiftedCut t z₀ x ∈ S then (1 : ℝ) else 0 := fun z₀ => by
    by_cases h : ∃ x : Fin k, shiftedCut t z₀ x ∈ S
    · rw [ite_eq_left h]
      rcases h with ⟨x₀, hx₀⟩
      refine le_trans ?_ (Finset.single_le_sum (fun x _ => by split_ifs <;> norm_num) (Finset.mem_univ x₀))
      rw [ite_eq_left hx₀]
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hswap : ∑ z₀ : X d l, ∑ x : Fin k, (if shiftedCut t z₀ x ∈ S then (1 : ℝ) else 0) =
      (k : ℝ) * (S.card : ℝ) := by
    rw [Finset.sum_comm]
    have heach : ∀ x : Fin k, ∑ z₀ : X d l, (if shiftedCut t z₀ x ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
      intro x
      let eTrans : X d l ≃ X d l := Equiv.addLeft (t x).1
      have heq : ∀ z₀ : X d l, shiftedCut t z₀ x = eTrans z₀ := fun z₀ => rfl
      simp_rw [heq]
      rw [Fintype.sum_equiv eTrans _ (fun y => if y ∈ S then (1 : ℝ) else 0) (fun _ => rfl)]
      simp
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (1 / (V d l : ℝ)) * ∑ z₀ : X d l, (if ∃ x : Fin k, shiftedCut t z₀ x ∈ S then (1 : ℝ) else 0)
      ≤ (1 / (V d l : ℝ)) * ∑ z₀ : X d l, ∑ x : Fin k, (if shiftedCut t z₀ x ∈ S then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z₀ _ => hpt z₀) (by positivity)
    _ = (1 / (V d l : ℝ)) * ((k : ℝ) * (S.card : ℝ)) := by rw [hswap]
    _ = (k : ℝ) * (S.card : ℝ) / (V d l : ℝ) := by ring

/-- Markov inequality for `∃ x, m₀ < inLen σ T hT x` in terms of `∑ x, (segWeight σ T hT x)^2`. -/
lemma ind_exists_inLen_gt_le {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) {m₀ : ℕ} (hm₀ : 0 < m₀) :
    (if ∃ x : Fin k, m₀ < inLen σ T hT x then (1 : ℝ) else 0) ≤
      ((V d l : ℝ) / (m₀ : ℝ)) ^ 2 * ∑ x : Fin k, (segWeight σ T hT x) ^ 2 := by
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  by_cases h : ∃ x : Fin k, m₀ < inLen σ T hT x
  · rw [ite_eq_left h]
    rcases h with ⟨x₀, hx₀⟩
    have hge : (m₀ : ℝ) / (V d l : ℝ) ≤ segWeight σ T hT x₀ := by
      unfold segWeight
      exact div_le_div_of_nonneg_right (by exact_mod_cast hx₀.le) hV_pos.le
    have hsq : ((m₀ : ℝ) / (V d l : ℝ)) ^ 2 ≤ (segWeight σ T hT x₀) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    have hsum : (segWeight σ T hT x₀) ^ 2 ≤ ∑ x : Fin k, (segWeight σ T hT x) ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ x₀)
    have hmul := mul_le_mul_of_nonneg_left (hsq.trans hsum) (by positivity : 0 ≤ ((V d l : ℝ) / (m₀ : ℝ)) ^ 2)
    have hone : ((V d l : ℝ) / (m₀ : ℝ)) ^ 2 * ((m₀ : ℝ) / (V d l : ℝ)) ^ 2 = 1 := by
      field_simp [hm₀_pos.ne', hV_pos.ne']
    linarith
  · rw [ite_eq_right h]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Markov inequality for `m₀ / V < maxUncut σ T` in terms of `maxUncut σ T`. -/
lemma ind_maxUncut_gt_le {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) {m₀ : ℕ} (hm₀ : 0 < m₀) :
    (if (m₀ : ℝ) / (V d l : ℝ) < maxUncut σ T then (1 : ℝ) else 0) ≤
      ((V d l : ℝ) / (m₀ : ℝ)) * maxUncut σ T := by
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  by_cases h : (m₀ : ℝ) / (V d l : ℝ) < maxUncut σ T
  · rw [ite_eq_left h]
    have hmul := mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ (V d l : ℝ) / (m₀ : ℝ))
    have hone : (V d l : ℝ) / (m₀ : ℝ) * ((m₀ : ℝ) / (V d l : ℝ)) = 1 := by
      field_simp [hm₀_pos.ne', hV_pos.ne']
    linarith
  · rw [ite_eq_right h]
    exact mul_nonneg (by positivity) ((by unfold maxUncut; positivity : (0 : ℝ) ≤ maxUncut σ T))

end

end TothWeightedMultipleArcs.OverlapDecay
