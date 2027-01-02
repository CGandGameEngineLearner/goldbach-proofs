import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.ClockBridge6
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.MissBitsBridge

noncomputable section
namespace FCCC.CB7

open Finset Equiv Filter MeasureTheory FTOD FTOD.FixedClock FCCC.CB FCCC.CS FCCC.CB4 FCCC.CB5 FCCC.CB6 FCCC.MB
open scoped Classical Topology

-- ============================================================================
-- Section 1: Signature decomposition and inclusion-exclusion
-- ============================================================================

abbrev ViewC (S : Finset EI') := {e : EI' // e ∈ S} → Finset ℝ

def msViewC (S : Finset EI') : MeasurableSpace (ViewC S) :=
  MeasurableSpace.comap
    (fun w : ViewC S => fun z : {e : EI' // e ∈ S} × ℚ =>
      ((w z.1).filter (fun t => t ≤ (z.2 : ℝ))).card) inferInstance

def view' (S : Finset EI') {l : ℕ} (x : X' l) (w : W' l) : ViewC S :=
  fun e => w (shiftE x e.1)

abbrev Sig (S : Finset EI') (D : ℕ) := Fin D → Option {e : EI' // e ∈ S}

def actOf {S : Finset EI'} {D : ℕ} (s : Sig S D) : Finset (Fin D) :=
  Finset.univ.filter fun j => (s j).isSome

def sliceEdgeSet (S : Finset EI') (D : ℕ) (s : Sig S D) (j : Fin D) : Finset EI' :=
  match s j with
  | none => S
  | some e0 => S.erase e0.1

def ieSet (S : Finset EI') (D : ℕ) (s : Sig S D) (T : Finset (Fin D)) (j : Fin D) : Finset EI' :=
  if j ∈ T then S else sliceEdgeSet S D s j

def patMatch (S : Finset EI') (D : ℕ) (s : Sig S D) {l : ℕ} (x : X' l) (w : W' l) : Prop :=
  (∀ j : Fin D, ∀ e ∈ sliceEdgeSet S D s j, shiftE x e ∉ (sliceW D w j).2) ∧
  (∀ j : Fin D, ∀ e0 : {e : EI' // e ∈ S}, s j = some e0 → shiftE x e0.1 ∈ (sliceW D w j).2)

def missSig (S : Finset EI') (D : ℕ) (s : Sig S D) {l : ℕ} (x : X' l) (w : W' l) : ℝ :=
  if patMatch S D s x w then 1 else 0

lemma mem_sliceW_iff_nonempty {l D : ℕ} (w : W' l) (j : Fin D) (e : E' l) :
    e ∈ (sliceW D w j).2 ↔ (sliceRaw D w j e).Nonempty := by
  simp [sliceW, toW, winW, sliceRaw]

lemma shiftEdge_eq_shiftE {l : ℕ} (x : X' l) (e : EI') :
    FCCC.DSP.shiftEdge x e = shiftE x e := rfl

lemma missSig_eq_ie (S : Finset EI') (D : ℕ) (s : Sig S D) {l : ℕ} (x : X' l) (w : W' l) :
    missSig S D s x w =
      ∑ T ∈ (actOf s).powerset, (-1 : ℝ) ^ T.card * missClockW (ieSet S D s T) x w := by
  let p (j : Fin D) : Prop := ∀ e ∈ sliceEdgeSet S D s j, shiftE x e ∉ (sliceW D w j).2
  let q (j : Fin D) : Prop :=
    match s j with
    | none => True
    | some e0 => shiftE x e0.1 ∈ (sliceW D w j).2
  have hmc (T : Finset (Fin D)) (hT : T ⊆ actOf s) :
      missClockW (ieSet S D s T) x w =
        (if ∀ j : Fin D, p j then (1 : ℝ) else 0) * (∏ j ∈ T, if ¬ q j then (1 : ℝ) else 0) := by
    dsimp [missClockW]
    have hiff : (∀ j : Fin D, ∀ e ∈ ieSet S D s T j, FCCC.DSP.shiftEdge x e ∉ (sliceW D w j).2) ↔
        (∀ j : Fin D, p j) ∧ (∀ j ∈ T, ¬ q j) := by
      constructor
      · intro h
        refine ⟨fun j e he => ?_, fun j hj hqj => ?_⟩
        · have hsub : sliceEdgeSet S D s j ⊆ ieSet S D s T j := by
            dsimp [ieSet, sliceEdgeSet]; split_ifs
            · cases s j with
              | none => exact Finset.Subset.rfl
              | some e0 => exact Finset.erase_subset _ _
            · exact Finset.Subset.rfl
          exact h j e (hsub he)
        · have hact : (s j).isSome = true := (Finset.mem_filter.mp (hT hj)).2
          cases hsj : s j with
          | none => simp [hsj] at hact
          | some e0 =>
            simp only [q, hsj] at hqj
            exact h j e0.1 (by dsimp [ieSet]; rw [ite_eq_left hj]; exact e0.2) hqj
      · rintro ⟨hp, hnq⟩ j e he
        dsimp [ieSet] at he
        by_cases hj : j ∈ T
        · rw [ite_eq_left hj] at he
          have hact : (s j).isSome = true := (Finset.mem_filter.mp (hT hj)).2
          cases hsj : s j with
          | none => simp [hsj] at hact
          | some e0 =>
            by_cases heq : e = e0.1
            · subst heq; exact fun hm => hnq j hj (by simp only [q, hsj]; exact hm)
            · exact hp j e (by dsimp [sliceEdgeSet]; rw [hsj]; exact Finset.mem_erase.mpr ⟨heq, he⟩)
        · rw [ite_eq_right hj] at he
          exact hp j e he
    have hprod_eq : (∏ j ∈ T, if ¬ q j then (1 : ℝ) else 0) = if ∀ j ∈ T, ¬ q j then (1 : ℝ) else 0 := by
      by_cases ha : ∀ j ∈ T, ¬ q j
      · rw [ite_eq_left ha]; exact Finset.prod_eq_one fun j hj => ite_eq_left (ha j hj)
      · rw [ite_eq_right ha]; push Not at ha; obtain ⟨j0, hj0, hq0⟩ := ha
        exact Finset.prod_eq_zero hj0 (ite_eq_right (not_not.mpr hq0))
    rw [hprod_eq]
    by_cases hp' : ∀ j, p j
    · by_cases hq' : ∀ j ∈ T, ¬ q j
      · rw [ite_eq_left (hiff.mpr ⟨hp', hq'⟩), ite_eq_left hp', ite_eq_left hq', mul_one]
      · rw [ite_eq_right (fun h => hq' (hiff.mp h).2), ite_eq_left hp', ite_eq_right hq', mul_zero]
    · rw [ite_eq_right (fun h => hp' (hiff.mp h).1), ite_eq_right hp', zero_mul]
  calc missSig S D s x w
      = (if ∀ j : Fin D, p j then (1 : ℝ) else 0) * (∏ j ∈ actOf s, (1 + (-1 : ℝ) * if ¬ q j then (1 : ℝ) else 0)) := by
        have hpat : patMatch S D s x w ↔ (∀ j, p j) ∧ (∀ j ∈ actOf s, q j) := by
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, fun j hj => ?_⟩
            have hact : (s j).isSome = true := (Finset.mem_filter.mp hj).2
            cases hsj : s j with
            | none => simp [hsj] at hact
            | some e0 => simp only [q, hsj]; exact h2 j e0 hsj
          · rintro ⟨h1, h2⟩
            refine ⟨h1, fun j e0 hsj => ?_⟩
            have hj : j ∈ actOf s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hsj]⟩
            have := h2 j hj; simpa only [q, hsj] using this
        have hp_act : (∏ j ∈ actOf s, (1 + (-1 : ℝ) * if ¬ q j then (1 : ℝ) else 0)) =
            if ∀ j ∈ actOf s, q j then (1 : ℝ) else 0 := by
          by_cases ha : ∀ j ∈ actOf s, q j
          · rw [ite_eq_left ha]
            exact Finset.prod_eq_one fun j hj => by rw [ite_eq_right (not_not.mpr (ha j hj))]; ring
          · rw [ite_eq_right ha]; push Not at ha; obtain ⟨j0, hj0, hnq0⟩ := ha
            exact Finset.prod_eq_zero hj0 (by rw [ite_eq_left hnq0]; ring)
        dsimp [missSig]; rw [hp_act]
        by_cases h1 : ∀ j, p j
        · by_cases h2 : ∀ j ∈ actOf s, q j
          · rw [ite_eq_left (hpat.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, mul_one]
          · rw [ite_eq_right (fun h => h2 (hpat.mp h).2), ite_eq_left h1, ite_eq_right h2, mul_zero]
        · rw [ite_eq_right (fun h => h1 (hpat.mp h).1), ite_eq_right h1, zero_mul]
    _ = (if ∀ j : Fin D, p j then (1 : ℝ) else 0) *
          ∑ T ∈ (actOf s).powerset, (-1 : ℝ) ^ T.card * (∏ j ∈ T, if ¬ q j then (1 : ℝ) else 0) := by
        congr 1
        simp_rw [add_comm (1 : ℝ)]
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
    _ = ∑ T ∈ (actOf s).powerset, (-1 : ℝ) ^ T.card * missClockW (ieSet S D s T) x w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [hmc T (Finset.mem_powerset.mp hT)]; ring

lemma patMatch_unique (S : Finset EI') (D : ℕ) {s1 s2 : Sig S D} {l : ℕ} {x : X' l} {w : W' l}
    (h1 : patMatch S D s1 x w) (h2 : patMatch S D s2 x w) : s1 = s2 := by
  funext j
  cases hs1 : s1 j with
  | none =>
    cases hs2 : s2 j with
    | none => rfl
    | some e2 =>
      exfalso
      exact h1.1 j e2.1 (by dsimp [sliceEdgeSet]; rw [hs1]; exact e2.2) (h2.2 j e2 hs2)
  | some e1 =>
    cases hs2 : s2 j with
    | none =>
      exfalso
      exact h2.1 j e1.1 (by dsimp [sliceEdgeSet]; rw [hs2]; exact e1.2) (h1.2 j e1 hs1)
    | some e2 =>
      congr 1; apply Subtype.ext; by_contra hne
      exact h1.1 j e2.1 (by dsimp [sliceEdgeSet]; rw [hs1]; exact Finset.mem_erase.mpr ⟨Ne.symm hne, e2.2⟩)
        (h2.2 j e2 hs2)

lemma sum_missSig_le_one (S : Finset EI') (D : ℕ) {l : ℕ} (x : X' l) (w : W' l) :
    0 ≤ ∑ s : Sig S D, missSig S D s x w ∧ ∑ s : Sig S D, missSig S D s x w ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun s _ => by dsimp [missSig]; split_ifs <;> norm_num
  · by_cases hex : ∃ s : Sig S D, patMatch S D s x w
    · obtain ⟨s0, hs0⟩ := hex
      rw [Finset.sum_eq_single s0]
      · dsimp [missSig]; rw [ite_eq_left hs0]
      · intro s _ hne; dsimp [missSig]
        exact ite_eq_right fun hs => hne (patMatch_unique S D hs hs0)
      · intro h; exact absurd (Finset.mem_univ s0) h
    · push Not at hex
      dsimp [missSig]
      rw [Finset.sum_eq_zero fun s _ => ite_eq_right (hex s)]; norm_num

lemma poisBd_missClockW {l D : ℕ} (U : Fin D → Finset EI') (x : X' l) :
    PoisBd (missClockW U x) := by
  refine poisBd_of_bdd 1 zero_le_one (fun w => by dsimp [missClockW]; split_ifs <;> norm_num) fun n e => ?_
  have hm_ind (j : Fin D) (e0 : EI') :
      Measurable (fun t : Fin n → ℝ => if shiftE x e0 ∉ (sliceW D (clock' e t) j).2 then (1 : ℝ) else 0) := by
    let lo : ℝ := (j.val : ℝ) / (D : ℝ)
    let hi : ℝ := ((j.val + 1 : ℕ) : ℝ) / (D : ℝ)
    let F : Finset (Fin n) := Finset.univ.filter fun i => e i = shiftE x e0
    have heq : (fun t : Fin n → ℝ => if shiftE x e0 ∉ (sliceW D (clock' e t) j).2 then (1 : ℝ) else 0) =
        fun t => ∏ i ∈ F, if lo ≤ t i ∧ t i < hi then (0 : ℝ) else 1 := by
      funext t
      have hiff : shiftE x e0 ∉ (sliceW D (clock' e t) j).2 ↔ ∀ i ∈ F, ¬ (lo ≤ t i ∧ t i < hi) := by
        rw [mem_sliceW_iff_nonempty]
        simp only [sliceRaw, clock', Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem,
          Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, F]
        constructor
        · intro h i hi hmem; exact h (t i) ⟨⟨i, hi, rfl⟩, hmem⟩
        · rintro h u ⟨⟨i, hi, rfl⟩, hmem⟩; exact h i hi hmem
      by_cases hn : shiftE x e0 ∉ (sliceW D (clock' e t) j).2
      · rw [ite_eq_left hn]; symm; exact Finset.prod_eq_one fun i hi => ite_eq_right (hiff.mp hn i hi)
      · rw [ite_eq_right hn]
        have h' : ∃ i ∈ F, lo ≤ t i ∧ t i < hi := by
          by_contra hc; push Not at hc
          exact hn (hiff.mpr fun i hi h => not_lt.mpr (hc i hi h.1) h.2)
        obtain ⟨i0, hi0, hmem⟩ := h'
        symm; exact Finset.prod_eq_zero hi0 (ite_eq_left hmem)
    rw [heq]
    refine Finset.measurable_prod F fun i _ => ?_
    exact Measurable.ite
      ((measurableSet_le measurable_const (measurable_pi_apply i)).inter
        (measurableSet_lt (measurable_pi_apply i) measurable_const))
      measurable_const measurable_const
  have heq : (fun t : Fin n → ℝ => missClockW U x (clock' e t)) =
      fun t => ∏ j : Fin D, ∏ e0 ∈ U j, if shiftE x e0 ∉ (sliceW D (clock' e t) j).2 then (1 : ℝ) else 0 := by
    funext t; dsimp [missClockW]
    by_cases h : ∀ j : Fin D, ∀ e0 ∈ U j, FCCC.DSP.shiftEdge x e0 ∉ (sliceW D (clock' e t) j).2
    · rw [ite_eq_left h]; symm
      exact Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun e0 he0 => ite_eq_left (h j e0 he0)
    · rw [ite_eq_right h]; push Not at h; obtain ⟨j0, e0, he0, hm⟩ := h
      symm; exact Finset.prod_eq_zero (Finset.mem_univ j0)
        (Finset.prod_eq_zero he0 (ite_eq_right (not_not.mpr hm)))
  rw [heq]
  exact Finset.measurable_prod Finset.univ fun j _ => Finset.measurable_prod (U j) fun e0 _ => hm_ind j e0

lemma poisBd_missSig (S : Finset EI') (D : ℕ) (s : Sig S D) {l : ℕ} (x : X' l) :
    PoisBd (missSig S D s x) := by
  refine poisBd_of_bdd 1 zero_le_one (fun w => by dsimp [missSig]; split_ifs <;> norm_num) fun n e => ?_
  have heq : (fun t : Fin n → ℝ => missSig S D s x (clock' e t)) =
      fun t => ∑ T ∈ (actOf s).powerset, (-1 : ℝ) ^ T.card * missClockW (ieSet S D s T) x (clock' e t) :=
    funext fun t => missSig_eq_ie S D s x (clock' e t)
  rw [heq]
  exact Finset.measurable_sum _ fun T _ => measurable_const.mul ((poisBd_missClockW (ieSet S D s T) x).2 n e)

-- ============================================================================
-- Section 2: Signature view, conditional mean, and measurability
-- ============================================================================

def sliceBox (D : ℕ) : Set (Fin D → ℝ) :=
  Set.pi Set.univ fun j : Fin D => Set.Ioo ((j.val : ℝ) / (D : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (D : ℝ))

lemma measurableSet_sliceBox (D : ℕ) : MeasurableSet (sliceBox D) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

lemma volume_sliceBox {D : ℕ} (hD : 0 < D) :
    (volume : Measure (Fin D → ℝ)) (sliceBox D) = ENNReal.ofReal ((1 / (D : ℝ)) ^ D) := by
  have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rw [sliceBox, volume_pi, Measure.pi_pi]
  simp_rw [Real.volume_Ioo]
  have hlen (j : Fin D) : ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) - (j.val : ℝ) / (D : ℝ) = 1 / (D : ℝ) := by
    push_cast; field_simp [hDp.ne']; ring
  simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

lemma sliceBox_strictMono {D : ℕ} {τ : Fin D → ℝ} (hτ : τ ∈ sliceBox D) : StrictMono τ := by
  intro i j hij
  have hi := hτ i (Set.mem_univ _)
  have hj := hτ j (Set.mem_univ _)
  by_cases hD : D = 0
  · exact absurd i.isLt (by omega)
  have hDp : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
  have hle : ((i.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j.val : ℝ) / (D : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hij) hDp.le
  linarith [hi.2, hj.1]

def viewOfSig (S : Finset EI') (D : ℕ) (s : Sig S D) (τ : Fin D → ℝ) : ViewC S :=
  if τ ∈ sliceBox D then fun e => (Finset.univ.filter fun j : Fin D => s j = some e).image τ
  else fun _ => ∅

lemma measurable_viewOfSig (S : Finset EI') (D : ℕ) (s : Sig S D) :
    Measurable[inferInstance, msViewC S] (viewOfSig S D s) := by
  rw [msViewC, measurable_iff_comap_le, MeasurableSpace.comap_comp]
  refine (measurable_pi_iff.mpr fun z : {e : EI' // e ∈ S} × ℚ => ?_).comap_le
  have heq : (fun τ : Fin D → ℝ => ((viewOfSig S D s τ z.1).filter (fun t => t ≤ (z.2 : ℝ))).card) =
      fun τ => if τ ∈ sliceBox D then
        ∑ j : Fin D, if s j = some z.1 ∧ τ j ≤ (z.2 : ℝ) then 1 else 0
      else 0 := by
    funext τ; dsimp [viewOfSig]
    by_cases hτ : τ ∈ sliceBox D
    · rw [ite_eq_left hτ, ite_eq_left hτ]
      have hinj : Function.Injective τ := (sliceBox_strictMono hτ).injective
      rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
      rw [show (Finset.univ.filter fun j : Fin D => s j = some z.1).filter (fun j => τ j ≤ (z.2 : ℝ)) =
          Finset.univ.filter fun j : Fin D => s j = some z.1 ∧ τ j ≤ (z.2 : ℝ) by ext j; simp]
      simp [Finset.sum_boole]
    · rw [ite_eq_right hτ, ite_eq_right hτ]; simp
  change Measurable (fun τ : Fin D → ℝ => ((viewOfSig S D s τ z.1).filter (fun t => t ≤ (z.2 : ℝ))).card)
  rw [heq]
  refine Measurable.ite (measurableSet_sliceBox D) ?_ measurable_const
  refine Finset.measurable_sum Finset.univ fun j _ => ?_
  by_cases hs : s j = some z.1
  · simp_rw [hs, true_and]
    exact Measurable.ite (measurableSet_le (measurable_pi_apply j) measurable_const) measurable_const measurable_const
  · simp_rw [hs, false_and, ite_false]; exact measurable_const

def condMean (S : Finset EI') (D : ℕ) (F : ViewC S → ℝ) (s : Sig S D) : ℝ :=
  (D : ℝ) ^ D * ∫ τ in sliceBox D, F (viewOfSig S D s τ)

lemma abs_condMean_le {S : Finset EI'} {D : ℕ} (hD : 0 < D) {F : ViewC S → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hFm : Measurable[msViewC S] F) (hF : ∀ z, |F z| ≤ M) (s : Sig S D) :
    |condMean S D F s| ≤ M := by
  have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hfin : (volume : Measure (Fin D → ℝ)) (sliceBox D) ≠ ⊤ := by
    rw [volume_sliceBox hD]; exact ENNReal.ofReal_ne_top
  have hInt : IntegrableOn (fun τ => F (viewOfSig S D s τ)) (sliceBox D) volume :=
    IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hfin)
      ((hFm.comp (measurable_viewOfSig S D s)).aestronglyMeasurable) M
      (Filter.Eventually.of_forall fun τ => by rw [Real.norm_eq_abs]; exact hF _)
  dsimp [condMean]
  rw [abs_mul, abs_of_pos (by positivity)]
  have h1 : |∫ τ in sliceBox D, F (viewOfSig S D s τ)| ≤ M * (1 / (D : ℝ)) ^ D := by
    calc |∫ τ in sliceBox D, F (viewOfSig S D s τ)|
        ≤ ∫ τ in sliceBox D, |F (viewOfSig S D s τ)| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in sliceBox D, M :=
          MeasureTheory.setIntegral_mono_on hInt.abs (integrableOn_const hfin)
            (measurableSet_sliceBox D) (fun _ _ => hF _)
      _ = M * (1 / (D : ℝ)) ^ D := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
            volume_sliceBox hD, ENNReal.toReal_ofReal (by positivity), mul_comm]
  calc (D : ℝ) ^ D * |∫ τ in sliceBox D, F (viewOfSig S D s τ)|
      ≤ (D : ℝ) ^ D * (M * (1 / (D : ℝ)) ^ D) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = M * ((D : ℝ) * (1 / (D : ℝ))) ^ D := by rw [mul_pow]; ring
    _ = M := by field_simp [hDp.ne']; simp

lemma integral_sub_condMean_eq_zero {S : Finset EI'} {D : ℕ} (hD : 0 < D)
    {F : ViewC S → ℝ} {M : ℝ} (hFm : Measurable[msViewC S] F) (hF : ∀ z, |F z| ≤ M) (s : Sig S D) :
    ∫ τ in sliceBox D, (F (viewOfSig S D s τ) - condMean S D F s) = 0 := by
  have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hfin : (volume : Measure (Fin D → ℝ)) (sliceBox D) ≠ ⊤ := by
    rw [volume_sliceBox hD]; exact ENNReal.ofReal_ne_top
  have hInt : IntegrableOn (fun τ => F (viewOfSig S D s τ)) (sliceBox D) volume :=
    IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hfin)
      ((hFm.comp (measurable_viewOfSig S D s)).aestronglyMeasurable) M
      (Filter.Eventually.of_forall fun τ => by rw [Real.norm_eq_abs]; exact hF _)
  rw [MeasureTheory.integral_sub hInt (integrableOn_const hfin),
    MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
    volume_sliceBox hD, ENNReal.toReal_ofReal (by positivity)]
  dsimp [condMean]
  have hc : (1 / (D : ℝ)) ^ D * (D : ℝ) ^ D = 1 := by
    rw [← mul_pow]; field_simp [hDp.ne']; simp
  calc (∫ τ in sliceBox D, F (viewOfSig S D s τ)) -
        (1 / (D : ℝ)) ^ D * ((D : ℝ) ^ D * ∫ τ in sliceBox D, F (viewOfSig S D s τ))
      = (1 - (1 / (D : ℝ)) ^ D * (D : ℝ) ^ D) * ∫ τ in sliceBox D, F (viewOfSig S D s τ) := by ring
    _ = 0 := by rw [hc]; ring

-- ============================================================================
-- Section 3: Measurability of `view' S x ∘ clock' e` and `Y`
-- ============================================================================

lemma measurable_view'_clock (S : Finset EI') {l n : ℕ} (x : X' l) (e : Fin n → E' l) :
    Measurable[inferInstance, msViewC S] (fun t : Fin n → ℝ => view' S x (clock' e t)) := by
  rw [msViewC, measurable_iff_comap_le, MeasurableSpace.comap_comp]
  refine (measurable_pi_iff.mpr fun z : {e : EI' // e ∈ S} × ℚ => ?_).comap_le
  let F : Finset (Fin n) := Finset.univ.filter fun i => e i = shiftE x z.1.1
  have hm_card : Measurable (fun t : Fin n → ℝ => ((F.filter fun i => t i ≤ (z.2 : ℝ)).image t).card) := by
    refine measurable_to_countable' fun k => ?_
    have heq : (fun t : Fin n → ℝ => ((F.filter fun i => t i ≤ (z.2 : ℝ)).image t).card) ⁻¹' {k} =
        ⋃ (G : Finset (Fin n)) (_ : G ⊆ F ∧ G.card = k),
          (⋂ i ∈ G, {t : Fin n → ℝ | t i ≤ (z.2 : ℝ)}) ∩
          (⋂ i ∈ G, ⋂ j ∈ G, if i = j then Set.univ else {t | t i ≠ t j}) ∩
          (⋂ i ∈ F, {t | t i ≤ (z.2 : ℝ)}ᶜ ∪ ⋃ j ∈ G, {t | t i = t j}) := by
      ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
      constructor
      · intro hc
        let s := (F.filter fun i => t i ≤ (z.2 : ℝ)).image t
        have hφ_ex : ∀ y : {y // y ∈ s}, ∃ a ∈ F.filter (fun i => t i ≤ (z.2 : ℝ)), t a = y.val :=
          fun y => Finset.mem_image.mp (show y.val ∈ (F.filter fun i => t i ≤ (z.2 : ℝ)).image t from y.property)
        choose φ hφ using hφ_ex
        let G : Finset (Fin n) := Finset.univ.image φ
        have hGF : G ⊆ F := fun i hi => by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hi; exact (Finset.mem_filter.mp (hφ y).1).1
        have hG_le : ∀ i ∈ G, t i ≤ (z.2 : ℝ) := fun i hi => by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hi; exact (Finset.mem_filter.mp (hφ y).1).2
        have hG_inj : Set.InjOn t G := fun i1 hi1 i2 hi2 heq' => by
          obtain ⟨y1, _, rfl⟩ := Finset.mem_image.mp hi1
          obtain ⟨y2, _, rfl⟩ := Finset.mem_image.mp hi2
          rw [Subtype.ext (by rw [← (hφ y1).2, ← (hφ y2).2, heq'] : y1.val = y2.val)]
        have hG_img : G.image t = s := by
          ext u; simp only [G, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, ⟨y, rfl⟩, rfl⟩; rw [(hφ y).2]; exact (show y.val ∈ s from y.property)
          · intro hu; exact ⟨φ ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩, (hφ ⟨u, hu⟩).2⟩
        refine ⟨G, ⟨hGF, by rw [← Finset.card_image_of_injOn hG_inj, hG_img]; exact hc⟩,
          ⟨fun i hi => hG_le i hi, fun i hi j hj => ?_⟩, fun i hi => ?_⟩
        · by_cases hij : i = j
          · simp [hij]
          · simp only [hij, ite_false, Set.mem_ofPred_eq]; exact fun h => hij (hG_inj hi hj h)
        · by_cases hle : t i ≤ (z.2 : ℝ)
          · right
            have hmem : t i ∈ G.image t := by
              rw [hG_img]; exact Finset.mem_image_of_mem t (Finset.mem_filter.mpr ⟨hi, hle⟩)
            obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp hmem
            exact ⟨j, hj, hjt.symm⟩
          · left; exact hle
      · rintro ⟨G, ⟨hGF, hGc⟩, ⟨hGle, hGsep⟩, hcov⟩
        have hG_inj : Set.InjOn t G := fun i hi j hj h => by
          by_contra hij; have := hGsep i hi j hj; simp [hij, h] at this
        have hG_img : G.image t = (F.filter fun i => t i ≤ (z.2 : ℝ)).image t := by
          refine Finset.Subset.antisymm
            (Finset.image_subset_image fun i hi => Finset.mem_filter.mpr ⟨hGF hi, hGle i hi⟩) ?_
          intro u hu; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨hiF, hile⟩ := Finset.mem_filter.mp hi
          rcases hcov i hiF with hn | ⟨j, hj, hjt⟩
          · exact absurd hile hn
          · exact Finset.mem_image.mpr ⟨j, hj, hjt.symm⟩
        rw [← hG_img, Finset.card_image_of_injOn hG_inj, hGc]
    rw [heq]
    refine MeasurableSet.iUnion fun G => MeasurableSet.iUnion fun _ => ?_
    refine ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_pi_apply i) measurable_const).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_)).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (measurableSet_le (measurable_pi_apply i) measurable_const).compl.union
          (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
            measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)))
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      exact (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).measurableSet
  have hfeq : (fun t : Fin n → ℝ => ((view' S x (clock' e t) z.1).filter (fun u => u ≤ (z.2 : ℝ))).card) =
      fun t => ((F.filter fun i => t i ≤ (z.2 : ℝ)).image t).card := by
    funext t; congr 1
    simp [view', clock', F, Finset.filter_image]
  change Measurable (fun t : Fin n → ℝ => ((view' S x (clock' e t) z.1).filter (fun u => u ≤ (z.2 : ℝ))).card)
  rwa [hfeq]

def Yfun (S : Finset EI') (D : ℕ) {l : ℕ} (F : ViewC S → ℝ) (a : ℝ) (x : X' l) (w : W' l) : ℝ :=
  a * (if BadD S (D := D) x w then 0
       else F (view' S x w) - ∑ s : Sig S D, condMean S D F s * missSig S D s x w)

lemma abs_Yfun_le {S : Finset EI'} {D : ℕ} (hD : 0 < D) {l : ℕ} {F : ViewC S → ℝ} {M a : ℝ}
    (hM : 0 ≤ M) (hFm : Measurable[msViewC S] F) (hF : ∀ z, |F z| ≤ M) (ha : |a| ≤ 1) (x : X' l) (w : W' l) :
    |Yfun S D F a x w| ≤ 2 * M := by
  dsimp [Yfun]; rw [abs_mul]
  calc |a| * _ ≤ 1 * (2 * M) := by
        refine mul_le_mul ha ?_ (abs_nonneg _) zero_le_one
        split_ifs
        · rw [abs_zero]; linarith
        · calc |F (view' S x w) - ∑ s : Sig S D, condMean S D F s * missSig S D s x w|
              ≤ |F (view' S x w)| + |∑ s : Sig S D, condMean S D F s * missSig S D s x w| := abs_sub _ _
            _ ≤ M + ∑ s : Sig S D, |condMean S D F s * missSig S D s x w| := add_le_add (hF _) (Finset.abs_sum_le_sum_abs _ _)
            _ ≤ M + ∑ s : Sig S D, M * missSig S D s x w := add_le_add le_rfl (Finset.sum_le_sum fun s _ => by
                  have hnn : 0 ≤ missSig S D s x w := by dsimp [missSig]; split_ifs <;> norm_num
                  rw [abs_mul, abs_of_nonneg hnn]
                  exact mul_le_mul_of_nonneg_right (abs_condMean_le hD hM hFm hF s) hnn)
            _ = M + M * ∑ s : Sig S D, missSig S D s x w := by rw [Finset.mul_sum]
            _ ≤ M + M * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_missSig_le_one S D x w).2 hM)
            _ = 2 * M := by ring
    _ = 2 * M := one_mul _

lemma poisBd_Yfun (S : Finset EI') {D : ℕ} (hD : 0 < D) {l : ℕ} {F : ViewC S → ℝ} {M a : ℝ}
    (hM : 0 ≤ M) (hFm : Measurable[msViewC S] F) (hF : ∀ z, |F z| ≤ M) (ha : |a| ≤ 1) (x : X' l) :
    PoisBd (Yfun S D F a x) := by
  refine poisBd_of_bdd (2 * M) (by linarith) (abs_Yfun_le hD hM hFm hF ha x) fun n e => ?_
  have hbad := (poisBd_badD_ind S (D := D) x).2 n e
  have hmeas_F : Measurable (fun t : Fin n → ℝ => F (view' S x (clock' e t))) :=
    hFm.comp (measurable_view'_clock S x e)
  have hmeas_sig : Measurable (fun t : Fin n → ℝ => ∑ s : Sig S D, condMean S D F s * missSig S D s x (clock' e t)) :=
    Finset.measurable_sum Finset.univ fun s _ => measurable_const.mul ((poisBd_missSig S D s x).2 n e)
  have heq : (fun t : Fin n → ℝ => Yfun S D F a x (clock' e t)) =
      fun t => a * ((1 - (if BadD S (D := D) x (clock' e t) then (1 : ℝ) else 0)) *
        (F (view' S x (clock' e t)) - ∑ s : Sig S D, condMean S D F s * missSig S D s x (clock' e t))) := by
    funext t; dsimp [Yfun]; split_ifs <;> ring
  rw [heq]
  exact measurable_const.mul ((measurable_const.sub hbad).mul (hmeas_F.sub hmeas_sig))

lemma Yfun_restrictW_bloc (S : Finset EI') (D : ℕ) {l : ℕ} (F : ViewC S → ℝ) (a : ℝ)
    (x : X' l) (w : W' l) :
    Yfun S D F a x w = Yfun S D F a x (restrictW ((nbhd S).image (shiftE x)) w) := by
  have hmemS (e : {e : EI' // e ∈ S}) : shiftE x e.1 ∈ (nbhd S).image (shiftE x) :=
    Finset.mem_image.mpr ⟨e.1, subset_nbhd S e.2, rfl⟩
  have hbad : BadD S (D := D) x w ↔ BadD S (D := D) x (restrictW ((nbhd S).image (shiftE x)) w) := by
    refine exists_congr fun j => ?_
    have htc : tickCount ((nbhd S).image (shiftE x)) (sliceRaw D (restrictW ((nbhd S).image (shiftE x)) w) j) =
        tickCount ((nbhd S).image (shiftE x)) (sliceRaw D w j) :=
      Finset.sum_congr rfl fun e he => by simp [sliceRaw, restrictW, he]
    rw [htc]
  have hview : view' S x w = view' S x (restrictW ((nbhd S).image (shiftE x)) w) :=
    funext fun e => by simp [view', restrictW, hmemS e]
  have hsig (s : Sig S D) : missSig S D s x w = missSig S D s x (restrictW ((nbhd S).image (shiftE x)) w) := by
    dsimp [missSig]; refine if_congr (and_congr ?_ ?_) rfl rfl
    · refine forall_congr' fun j => forall_congr' fun e => forall_congr' fun he => ?_
      have heS : e ∈ S := by
        dsimp [sliceEdgeSet] at he; cases hs : s j with
        | none => rwa [hs] at he
        | some e0 => rw [hs] at he; exact (Finset.mem_erase.mp he).2
      have hsr : sliceRaw D (restrictW ((nbhd S).image (shiftE x)) w) j (shiftE x e) =
          sliceRaw D w j (shiftE x e) := by simp [sliceRaw, restrictW, hmemS ⟨e, heS⟩]
      rw [mem_sliceW_iff_nonempty, mem_sliceW_iff_nonempty, hsr]
    · refine forall_congr' fun j => forall_congr' fun e0 => forall_congr' fun _ => ?_
      have hsr : sliceRaw D (restrictW ((nbhd S).image (shiftE x)) w) j (shiftE x e0.1) =
          sliceRaw D w j (shiftE x e0.1) := by simp [sliceRaw, restrictW, hmemS e0]
      rw [mem_sliceW_iff_nonempty, mem_sliceW_iff_nonempty, hsr]
  dsimp [Yfun]; rw [hbad, hview]; simp_rw [hsig]

-- ============================================================================
-- Section 4: `poisEW` single-tick expansion over `D` slices and conditional mean 0
-- ============================================================================

def mkClockK {l k : ℕ} (A : Finset (E' l)) (s : Fin k → Option {e : E' l // e ∈ A})
    (τ : Fin k → ℝ) : W' l :=
  fun e => (Finset.univ.filter fun j : Fin k => ∃ a, s j = some a ∧ a.1 = e).image τ

def boxK (k : ℕ) (lo : ℝ) (step : ℝ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ fun j : Fin k => Set.Ioo (lo + (j.val : ℝ) * step) (lo + ((j.val + 1 : ℕ) : ℝ) * step)

lemma mkClockK_support {l k : ℕ} (A : Finset (E' l))
    (s : Fin k → Option {e : E' l // e ∈ A}) (τ : Fin k → ℝ) (e : E' l) (he : e ∉ A) :
    mkClockK A s τ e = ∅ := by
  ext u; simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  rintro j ⟨a, _, rfl⟩ _; exact he a.2

private lemma poisEW_single_slice {l : ℕ} (A : Finset (E' l)) {lo hi a : ℝ}
    (hlo : lo ≤ hi) (ha : 0 ≤ a) {G : W' l → ℝ} (hG : PoisBd G)
    (hzero : ∀ w, (∀ e t, t ∈ w e → lo < t ∧ t < hi) → 2 ≤ tickCount A w → G w = 0) :
    poisEW A lo hi a G =
      G (fun _ => ∅) +
      (a / 2) * ∑ e0 : {e : E' l // e ∈ A},
        ∫ u in Set.Ioo lo hi, G (fun e => if e = e0.1 then {u} else ∅) := by
  have hsum := poisEW_summable (A := A) (a := a) hlo hG
  have htail (n : ℕ) (hn : 2 ≤ n) :
      (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
        (if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), G (clock' e t) else 0) = 0 := by
    have hsz : ∑ e : Fin n → E' l,
        (if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), G (clock' e t) else 0) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with he
      · have hnull : (volume : Measure (Fin n → ℝ))
            ({t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} ∪
             {t : Fin n → ℝ | ∃ i : Fin n, t i = lo} ∪
             {t : Fin n → ℝ | ∃ i : Fin n, t i = hi}) = 0 :=
          measure_union_null (measure_union_null
            (by
              have : {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} =
                  ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {t : Fin n → ℝ | t i = t j} := by ext t; simp
              rw [this]; exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
                measure_iUnion_null fun hij => volume_diag_zero hij)
            (by
              have : {t : Fin n → ℝ | ∃ i : Fin n, t i = lo} = ⋃ i : Fin n, {t : Fin n → ℝ | t i = lo} := by ext t; simp
              rw [this]; exact measure_iUnion_null fun i => volume_hyperplane_zero i lo))
            (by
              have : {t : Fin n → ℝ | ∃ i : Fin n, t i = hi} = ⋃ i : Fin n, {t : Fin n → ℝ | t i = hi} := by ext t; simp
              rw [this]; exact measure_iUnion_null fun i => volume_hyperplane_zero i hi)
        have hI : ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), G (clock' e t) =
            ∫ _ in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), (0 : ℝ) :=
          MeasureTheory.setIntegral_congr_ae measurableSet_Icc
            (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun t ht hmem => by
              have hinj : Function.Injective t := fun i j h => by
                by_contra hij; exact ht (Or.inl (Or.inl ⟨i, j, hij, h⟩))
              refine hzero (clock' e t) (fun e' s hs => ?_) ?_
              · simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs
                obtain ⟨i, _, rfl⟩ := hs
                exact ⟨lt_of_le_of_ne (hmem.1 i) (fun h => ht (Or.inl (Or.inr ⟨i, h.symm⟩))),
                       lt_of_le_of_ne (hmem.2 i) (fun h => ht (Or.inr ⟨i, h⟩))⟩
              · rw [tickCount_clock_of_inj A e t hinj]
                have hf : Finset.univ.filter (fun i : Fin n => e i ∈ A) = Finset.univ := by ext i; simp [he i]
                have hc : (Finset.univ.filter fun i : Fin n => e i ∈ A).card = n := by
                  rw [hf, Finset.card_univ, Fintype.card_fin]
                omega)
        rw [hI, MeasureTheory.integral_zero]
      · rfl
    rw [hsz, mul_zero]
  have hts : poisEW A lo hi a G =
      (a / 2) ^ 0 / (Nat.factorial 0 : ℝ) * ∑ e : Fin 0 → E' l,
        (if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin 0 => lo) (fun _ => hi), G (clock' e t) else 0) +
      (a / 2) ^ 1 / (Nat.factorial 1 : ℝ) * ∑ e : Fin 1 → E' l,
        (if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin 1 => lo) (fun _ => hi), G (clock' e t) else 0) := by
    dsimp [poisEW]
    rw [hsum.tsum_eq_zero_add]
    congr 1
    have hsum1 := (summable_nat_add_iff 1).mpr hsum
    rw [hsum1.tsum_eq_zero_add]
    have h0 : ∑' m : ℕ, (a / 2) ^ (m + 2) / ((m + 2).factorial : ℝ) * ∑ e : Fin (m + 2) → E' l,
        (if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin (m + 2) => lo) (fun _ => hi), G (clock' e t) else 0) = 0 := by
      rw [show (fun m : ℕ => (a / 2) ^ (m + 2) / ((m + 2).factorial : ℝ) * ∑ e : Fin (m + 2) → E' l,
          (if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin (m + 2) => lo) (fun _ => hi), G (clock' e t) else 0)) =
          fun _ => 0 from funext fun m => htail (m + 2) (by omega), tsum_zero]
    rw [h0, add_zero]
    simp only [Nat.zero_add, pow_one, Nat.factorial_one, Nat.cast_one]
  rw [hts]
  congr 1
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Fintype.sum_unique,
      IsEmpty.forall_iff, ↓reduceIte]
    simp_rw [clock'_eq_empty_zero]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      Real.volume_Icc_pi]; simp
  · simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    congr 1
    rw [← Finset.sum_filter]
    let eqv : {e : Fin 1 → E' l // ∀ i, e i ∈ A} ≃ {e0 : E' l // e0 ∈ A} :=
      { toFun := fun f => ⟨f.val 0, f.property 0⟩
        invFun := fun e0 => ⟨fun _ => e0.val, fun _ => e0.property⟩
        left_inv := fun f => Subtype.ext (funext fun i => by fin_cases i; rfl)
        right_inv := fun _ => rfl }
    rw [Finset.sum_subtype (Finset.univ.filter fun e : Fin 1 → E' l => ∀ i, e i ∈ A)
      (p := fun e : Fin 1 → E' l => ∀ i, e i ∈ A) (by simp)]
    refine Fintype.sum_equiv eqv _ _ fun f => ?_
    let p1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp : MeasurePreserving p1 volume volume := volume_preserving_funUnique (Fin 1) ℝ
    have hpre : p1 ⁻¹' Set.Icc lo hi = Set.Icc (fun _ : Fin 1 => lo) (fun _ => hi) := by
      ext t; simp [p1, Set.mem_Icc, Pi.le_def, Fin.forall_fin_one]
    have hclk (t : Fin 1 → ℝ) : clock' f.val t = fun e => if e = f.val 0 then {t 0} else ∅ := by
      funext e; ext u; simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.exists_fin_one]
      by_cases he : e = f.val 0
      · subst he; simp [eq_comm]
      · simp [he, Ne.symm he]
    calc ∫ t in Set.Icc (fun _ : Fin 1 => lo) (fun _ => hi), G (clock' f.val t)
        = ∫ t in p1 ⁻¹' Set.Icc lo hi, G (fun e => if e = f.val 0 then {p1 t} else ∅) := by
          rw [hpre]; refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
          rw [hclk]; rfl
      _ = ∫ u in Set.Icc lo hi, G (fun e => if e = f.val 0 then {u} else ∅) := by
          convert hmp.setIntegral_preimage_emb p1.measurableEmbedding
            (fun u => G (fun e => if e = f.val 0 then {u} else ∅)) (Set.Icc lo hi)
      _ = ∫ u in Set.Ioo lo hi, G (fun e => if e = f.val 0 then {u} else ∅) := by
          rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Icc.symm]

private lemma volume_boxK {k : ℕ} {lo step : ℝ} (hs : 0 ≤ step) :
    (volume : Measure (Fin k → ℝ)) (boxK k lo step) = ENNReal.ofReal (step ^ k) := by
  rw [boxK, volume_pi, Measure.pi_pi]
  simp_rw [Real.volume_Ioo]
  have hlen (j : Fin k) : lo + ((j.val + 1 : ℕ) : ℝ) * step - (lo + (j.val : ℝ) * step) = step := by
    push_cast; ring
  simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hs]

private lemma setIntegral_boxK_snoc {k : ℕ} {lo step : ℝ} (hs : 0 < step)
    {f : (Fin (k + 1) → ℝ) → ℝ} (hf : IntegrableOn f (boxK (k + 1) lo step) volume) :
    ∫ τ in boxK (k + 1) lo step, f τ =
      ∫ τ' in boxK k lo step, ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
        f (Fin.snoc τ' u) := by
  let e : (ℝ × (Fin k → ℝ)) ≃ᵐ (Fin (k + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm
  have hpre : e ⁻¹' boxK (k + 1) lo step =
      Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step) ×ˢ boxK k lo step := by
    ext ⟨u, τ'⟩; simp only [Set.mem_preimage, Set.mem_prod, boxK, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · intro h
      refine ⟨by simpa [e, Fin.last] using h (Fin.last k), fun j => ?_⟩
      simpa [e, Fin.succAbove_last] using h j.castSucc
    · rintro ⟨hu, hτ'⟩ j
      induction j using Fin.lastCases with
      | last => simpa [e, Fin.last] using hu
      | cast j0 => simpa [e, Fin.succAbove_last] using hτ' j0
  have hf_prod : IntegrableOn (f ∘ e)
      (Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step) ×ˢ boxK k lo step) (volume.prod volume) := by
    rw [← hpre]; exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hf
  calc ∫ τ in boxK (k + 1) lo step, f τ
      = ∫ p in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step) ×ˢ boxK k lo step,
          f (e p) ∂(volume.prod volume) := by
        rw [← hpre]; exact (hmp.setIntegral_preimage_emb e.measurableEmbedding f _).symm
    _ = ∫ τ' in boxK k lo step, ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
          f (e (u, τ')) := by
        have hfp : Integrable (fun p => f (e p))
            ((volume.restrict (Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step))).prod
              (volume.restrict (boxK k lo step))) := by
          rwa [Measure.prod_restrict]
        have hpr : (volume.prod volume).restrict
            (Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step) ×ˢ boxK k lo step) =
            (volume.restrict (Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step))).prod
              (volume.restrict (boxK k lo step)) := (Measure.prod_restrict _ _).symm
        rw [hpr]
        exact MeasureTheory.integral_prod_symm (fun p => f (e p)) hfp
    _ = ∫ τ' in boxK k lo step, ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
          f (Fin.snoc τ' u) := by
        refine MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun τ' _ =>
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ => congrArg f ?_
        funext j; induction j using Fin.lastCases with
        | last => simp [e]
        | cast j0 => simp [e, Fin.succAbove_last]

lemma poisEW_slices_eq_sig {l k : ℕ} (A : Finset (E' l)) {lo step a : ℝ}
    (hs : 0 < step) (ha : 0 ≤ a) {G : W' l → ℝ} (hG : PoisBd G)
    (hzero : ∀ w, (∀ e t, t ∈ w e → lo < t ∧ t < lo + (k : ℝ) * step) →
      (∃ j : Fin k, 2 ≤ tickCount A (fun e => (w e).filter fun t =>
        lo + (j.val : ℝ) * step ≤ t ∧ t < lo + ((j.val + 1 : ℕ) : ℝ) * step)) → G w = 0) :
    poisEW A lo (lo + (k : ℝ) * step) a G =
      ∑ s : Fin k → Option {e : E' l // e ∈ A},
        (a / 2) ^ (Finset.univ.filter fun j => (s j).isSome).card *
        step⁻¹ ^ (Finset.univ.filter fun j => (s j).isNone).card *
        ∫ τ in boxK k lo step, G (mkClockK A s τ) := by
  induction k generalizing G with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, poisEW_degenerate]
    have huniq : Fintype.card (Fin 0 → Option {e : E' l // e ∈ A}) = 1 := by simp
    have hbox : (volume : Measure (Fin 0 → ℝ)) (boxK 0 lo step) = 1 := by
      rw [volume_boxK hs.le]; simp
    let s0 : Fin 0 → Option {e : E' l // e ∈ A} := Fin.elim0
    have hclk (τ : Fin 0 → ℝ) : mkClockK A s0 τ = fun _ => ∅ := by
      funext e; ext u; simp [mkClockK]
    have hI : ∫ τ in boxK 0 lo step, G (mkClockK A s0 τ) = G (fun _ => ∅) := by
      have hc : ∫ τ in boxK 0 lo step, G (mkClockK A s0 τ) =
          ∫ _ in boxK 0 lo step, G (fun _ => ∅) :=
        MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun τ _ =>
          congrArg G (hclk τ)
      rw [hc, MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, hbox]
      simp
    have hsum_eq : (∑ s : Fin 0 → Option {e : E' l // e ∈ A},
        (a / 2) ^ (Finset.univ.filter fun j => (s j).isSome).card *
        step⁻¹ ^ (Finset.univ.filter fun j => (s j).isNone).card *
        ∫ τ in boxK 0 lo step, G (mkClockK A s τ)) =
      (a / 2) ^ (Finset.univ.filter fun j : Fin 0 => (s0 j).isSome).card *
      step⁻¹ ^ (Finset.univ.filter fun j : Fin 0 => (s0 j).isNone).card *
      ∫ τ in boxK 0 lo step, G (mkClockK A s0 τ) := by
      rw [Finset.sum_eq_single s0]
      · intro s _ hs; exact absurd (funext fun j => Fin.elim0 j) hs
      · intro h; exact absurd (Finset.mem_univ s0) h
    rw [hsum_eq, hI]; simp
  | succ k ih =>
    have h1 : lo ≤ lo + (k : ℝ) * step := by nlinarith
    have h2 : lo + (k : ℝ) * step ≤ lo + ((k + 1 : ℕ) : ℝ) * step := by push_cast; linarith
    rw [poisEW_split_time A h1 h2 ha hG]
    let inner (w1 : W' l) : ℝ := poisEW A (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step) a
      (fun w2 => G (mergeW w1 w2))
    have hG_m_bd (w1 : W' l) : PoisBd (fun w2 => G (mergeW w1 w2)) := by
      obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hG
      refine ⟨⟨B₀ * C ^ tickCount Finset.univ w1, C, by positivity, hC, fun w2 => by
        calc |G (mergeW w1 w2)| ≤ B₀ * C ^ tickCount Finset.univ (mergeW w1 w2) := hbd _
          _ ≤ B₀ * C ^ (tickCount Finset.univ w1 + tickCount Finset.univ w2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC (tickCount_mergeW_le _ _ _)) hB₀
          _ = (B₀ * C ^ tickCount Finset.univ w1) * C ^ tickCount Finset.univ w2 := by rw [pow_add]; ring⟩,
        fun n2 e2 => ?_⟩
      -- Express w1 as clock' e1 t1 via finite union
      let P := Finset.univ.biUnion fun e : E' l => (w1 e).image fun t => (e, t)
      let eP : Fin P.card ≃ {z : E' l × ℝ // z ∈ P} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
      let e1 : Fin P.card → E' l := fun i => (eP i).val.1
      let t1 : Fin P.card → ℝ := fun i => (eP i).val.2
      have hw1_eq : clock' e1 t1 = w1 := by
        funext a'; ext u; simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, hu⟩
          have hp := (eP i).property
          simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hp
          obtain ⟨e', t', ht', hpeq⟩ := hp
          have he' : e' = a' := by rw [← hi]; exact congrArg Prod.fst hpeq
          have ht'' : t' = u := by rw [← hu]; exact congrArg Prod.snd hpeq
          rwa [← he', ← ht'']
        · intro hu
          have hp : (a', u) ∈ P := Finset.mem_biUnion.mpr ⟨a', Finset.mem_univ _, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
          exact ⟨eP.symm ⟨(a', u), hp⟩, by simp [e1], by simp [t1]⟩
      have hfeq : (fun t2 : Fin n2 → ℝ => G (mergeW w1 (clock' e2 t2))) =
          fun t2 => G (clock' (Fin.append e1 e2) (Fin.append t1 t2)) :=
        funext fun t2 => by rw [← hw1_eq, clock'_append]
      rw [hfeq]
      exact (hmeas _ _).comp (continuous_pi fun i => by
        induction i using Fin.addCases with
        | left i0 =>
          have hf : (fun t2 : Fin n2 → ℝ => Fin.append t1 t2 (Fin.castAdd n2 i0)) = fun _ => t1 i0 :=
            funext fun t2 => Fin.append_left t1 t2 i0
          rw [hf]; exact continuous_const
        | right j0 =>
          have hf : (fun t2 : Fin n2 → ℝ => Fin.append t1 t2 (Fin.natAdd P.card j0)) = fun t2 => t2 j0 :=
            funext fun t2 => Fin.append_right t1 t2 j0
          rw [hf]; exact continuous_apply j0).measurable
    have hinner_eq : poisEW A lo (lo + (k : ℝ) * step) a inner =
        poisEW A lo (lo + (k : ℝ) * step) a (fun w1 =>
          G w1 + (a / 2) * ∑ e0 : {e : E' l // e ∈ A},
            ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
              G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))) := by
      refine poisEW_congr_open h1 fun w1 hw1 => ?_
      dsimp only [inner]
      rw [poisEW_single_slice A h2 ha (hG_m_bd w1) ?_, mergeW_empty_right]
      intro w2 hw2 htc2
      refine hzero (mergeW w1 w2) (fun e t ht => ?_) ⟨⟨k, Nat.lt_succ_self k⟩, ?_⟩
      · rcases Finset.mem_union.mp ht with ht1 | ht2
        · exact ⟨(hw1 e t ht1).1, (hw1 e t ht1).2.trans_le h2⟩
        · exact ⟨lt_of_le_of_lt h1 (hw2 e t ht2).1, (hw2 e t ht2).2⟩
      · refine htc2.trans (Finset.sum_le_sum fun e _ => Finset.card_le_card fun t ht => ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ht, (hw2 e t ht).1.le, (hw2 e t ht).2⟩
    rw [hinner_eq]
    have hG_int_bd (e0 : {e : E' l // e ∈ A}) :
        PoisBd (fun w1 => ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
          G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))) := by
      obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hG
      have hfin : (volume : Measure ℝ) (Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step)) ≠ ⊤ := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
      have hlen : lo + ((k + 1 : ℕ) : ℝ) * step - (lo + (k : ℝ) * step) = step := by push_cast; ring
      refine ⟨⟨B₀ * C * step, C, by positivity, hC, fun w1 => ?_⟩, fun n1 e1 => ?_⟩
      · calc |∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
                G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))|
            ≤ ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
                |G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))| := abs_integral_le_integral_abs
          _ ≤ ∫ _ in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
                (B₀ * C * C ^ tickCount Finset.univ w1) := by
              refine MeasureTheory.setIntegral_mono_on ?_ (integrableOn_const hfin) measurableSet_Ioo fun u _ => ?_
              · exact ((IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hfin)
                  ((hG_m_bd w1).2 1 (fun _ => e0.1) |>.comp (continuous_pi fun _ => continuous_id).measurable |>.aestronglyMeasurable |> fun hm =>
                    by
                      have heq_f : (fun u : ℝ => G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))) =
                          fun u => G (mergeW w1 (clock' (fun _ : Fin 1 => e0.1) (fun _ => u))) :=
                        funext fun u => congrArg (fun w => G (mergeW w1 w)) (funext fun e => by
                          ext t; simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                            Fin.exists_fin_one]; by_cases he : e = e0.1 <;> simp [he, eq_comm])
                      rw [heq_f]; exact hm)
                  (B₀ * C * C ^ tickCount Finset.univ w1)
                  (Filter.Eventually.of_forall fun u => by
                    rw [Real.norm_eq_abs]
                    calc |G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))|
                        ≤ B₀ * C ^ tickCount Finset.univ (mergeW w1 (fun e => if e = e0.1 then {u} else ∅)) := hbd _
                      _ ≤ B₀ * C ^ (tickCount Finset.univ w1 + 1) := by
                          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC ?_) hB₀
                          calc tickCount Finset.univ (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))
                              ≤ tickCount Finset.univ w1 + tickCount Finset.univ (fun e => if e = e0.1 then {u} else ∅) :=
                                tickCount_mergeW_le _ _ _
                            _ = tickCount Finset.univ w1 + 1 := by
                                dsimp [tickCount]
                                rw [show (∑ e : E' l, (if e = e0.1 then ({u} : Finset ℝ) else ∅).card) = 1 by
                                  rw [Finset.sum_eq_single e0.1]
                                  · simp
                                  · intro b _ hb; simp [hb]
                                  · intro h; exact absurd (Finset.mem_univ e0.1) h]
                      _ = B₀ * C * C ^ tickCount Finset.univ w1 := by rw [pow_succ]; ring)).abs)
              · calc |G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))|
                    ≤ B₀ * C ^ tickCount Finset.univ (mergeW w1 (fun e => if e = e0.1 then {u} else ∅)) := hbd _
                  _ ≤ B₀ * C ^ (tickCount Finset.univ w1 + 1) := by
                      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC ?_) hB₀
                      calc tickCount Finset.univ (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))
                          ≤ tickCount Finset.univ w1 + tickCount Finset.univ (fun e => if e = e0.1 then {u} else ∅) :=
                            tickCount_mergeW_le _ _ _
                        _ = tickCount Finset.univ w1 + 1 := by
                            dsimp [tickCount]
                            rw [show (∑ e : E' l, (if e = e0.1 then ({u} : Finset ℝ) else ∅).card) = 1 by
                              rw [Finset.sum_eq_single e0.1]
                              · simp
                              · intro b _ hb; simp [hb]
                              · intro h; exact absurd (Finset.mem_univ e0.1) h]
                  _ = B₀ * C * C ^ tickCount Finset.univ w1 := by rw [pow_succ]; ring
          _ = B₀ * C * step * C ^ tickCount Finset.univ w1 := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
                Real.volume_Ioo, hlen, ENNReal.toReal_ofReal hs.le]; ring
      · have heq_f : (fun t1 : Fin n1 → ℝ => ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
              G (mergeW (clock' e1 t1) (fun e => if e = e0.1 then {u} else ∅))) =
            fun t1 => ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
              G (clock' (Fin.snoc e1 e0.1) (Fin.snoc t1 u)) := by
          funext t1; refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ => congrArg G ?_
          funext e; ext r; simp only [mergeW, clock', Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro (⟨i, hi, rfl⟩ | h)
            · exact ⟨i.castSucc, by simpa using hi, by simp⟩
            · split_ifs at h with he
              · subst he; rw [Finset.mem_singleton.mp h]; exact ⟨Fin.last n1, by simp, by simp⟩
              · exact absurd h (Finset.notMem_empty _)
          · rintro ⟨j, hj, rfl⟩
            induction j using Fin.lastCases with
            | last =>
              right; simp only [Fin.snoc_last] at hj ⊢; rw [ite_eq_left hj.symm]; simp
            | cast i =>
              left; exact ⟨i, by simpa using hj, by simp⟩
        rw [heq_f]
        have hjm : StronglyMeasurable (Function.uncurry fun (t1 : Fin n1 → ℝ) (u : ℝ) =>
            G (clock' (Fin.snoc e1 e0.1) (Fin.snoc t1 u))) :=
          ((hmeas (n1 + 1) (Fin.snoc e1 e0.1)).comp (continuous_pi fun j => by
            induction j using Fin.lastCases with
            | last => simpa using continuous_snd
            | cast i =>
              change Continuous fun p : (Fin n1 → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2 i.castSucc
              simp_rw [Fin.snoc_castSucc]; exact (continuous_apply i).comp continuous_fst).measurable).stronglyMeasurable
        exact hjm.integral_prod_right'.measurable
    have hsum_add : poisEW A lo (lo + (k : ℝ) * step) a (fun w1 =>
          G w1 + (a / 2) * ∑ e0 : {e : E' l // e ∈ A},
            ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
              G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))) =
        poisEW A lo (lo + (k : ℝ) * step) a G +
        (a / 2) * ∑ e0 : {e : E' l // e ∈ A},
          poisEW A lo (lo + (k : ℝ) * step) a (fun w1 =>
            ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
              G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))) := by
      have hlin (T : Finset {e : E' l // e ∈ A}) :
          poisEW A lo (lo + (k : ℝ) * step) a (fun w1 =>
            ∑ e0 ∈ T, ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
              G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))) =
          ∑ e0 ∈ T, poisEW A lo (lo + (k : ℝ) * step) a (fun w1 =>
            ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
              G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))) := by
        induction T using Finset.induction with
        | empty => simp [poisEW]
        | insert e0 T he0 ihT =>
          simp_rw [Finset.sum_insert he0]
          have hb_sum : PoisBd (fun w1 => ∑ e1 ∈ T,
              ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
                G (mergeW w1 (fun e => if e = e1.1 then {u} else ∅))) := by
            clear ihT he0 e0
            induction T using Finset.induction with
            | empty => exact poisBd_of_bdd 0 le_rfl (fun _ => by simp) (fun _ _ => measurable_const)
            | insert e1 T' he1 ihT' =>
              obtain ⟨⟨B1, C1, hB1, hC1, hb1⟩, hm1⟩ := hG_int_bd e1
              obtain ⟨⟨B2, C2, hB2, hC2, hb2⟩, hm2⟩ := ihT'
              refine ⟨⟨B1 + B2, max C1 C2, by linarith, le_max_of_le_left hC1, fun w => by
                simp_rw [Finset.sum_insert he1]
                calc _ ≤ _ + _ := abs_add_le _ _
                  _ ≤ B1 * C1 ^ tickCount Finset.univ w + B2 * C2 ^ tickCount Finset.univ w := add_le_add (hb1 w) (hb2 w)
                  _ ≤ (B1 + B2) * (max C1 C2) ^ tickCount Finset.univ w := by
                      rw [add_mul]; exact add_le_add
                        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _) hB1)
                        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (le_max_right _ _) _) hB2)⟩,
                fun n e => by simp_rw [Finset.sum_insert he1]; exact (hm1 n e).add (hm2 n e)⟩
          have hs1 := poisEW_summable (A := A) (a := a) h1 (hG_int_bd e0)
          have hs2 := poisEW_summable (A := A) (a := a) h1 hb_sum
          refine (?_ : poisEW A lo (lo + (k : ℝ) * step) a (fun w1 =>
              (∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
                G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))) +
              ∑ e1 ∈ T, ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
                G (mergeW w1 (fun e => if e = e1.1 then {u} else ∅))) =
            poisEW A lo (lo + (k : ℝ) * step) a (fun w1 =>
              ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
                G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))) +
            poisEW A lo (lo + (k : ℝ) * step) a (fun w1 =>
              ∑ e1 ∈ T, ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
                G (mergeW w1 (fun e => if e = e1.1 then {u} else ∅)))).trans (by rw [ihT])
          dsimp only [poisEW]
          rw [← hs1.tsum_add hs2]
          refine tsum_congr fun n => ?_
          rw [← mul_add]; congr 1; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs
          · exact MeasureTheory.integral_add (integrable_pois_term (A := A) h1 (hG_int_bd e0))
              (integrable_pois_term (A := A) h1 hb_sum)
          · simp
      have hb_all : PoisBd (fun w1 => (a / 2) * ∑ e0 : {e : E' l // e ∈ A},
          ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
            G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))) := by
        have haux (T : Finset {e : E' l // e ∈ A}) : PoisBd (fun w1 => ∑ e0 ∈ T,
            ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
              G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))) := by
          induction T using Finset.induction with
          | empty => exact poisBd_of_bdd 0 le_rfl (fun _ => by simp) (fun _ _ => measurable_const)
          | insert e1 T' he1 ihT' =>
            obtain ⟨⟨B1, C1, hB1, hC1, hb1⟩, hm1⟩ := hG_int_bd e1
            obtain ⟨⟨B2, C2, hB2, hC2, hb2⟩, hm2⟩ := ihT'
            refine ⟨⟨B1 + B2, max C1 C2, by linarith, le_max_of_le_left hC1, fun w => by
              simp_rw [Finset.sum_insert he1]
              calc _ ≤ _ + _ := abs_add_le _ _
                _ ≤ B1 * C1 ^ tickCount Finset.univ w + B2 * C2 ^ tickCount Finset.univ w := add_le_add (hb1 w) (hb2 w)
                _ ≤ (B1 + B2) * (max C1 C2) ^ tickCount Finset.univ w := by
                    rw [add_mul]; exact add_le_add
                      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _) hB1)
                      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (le_max_right _ _) _) hB2)⟩,
              fun n e => by simp_rw [Finset.sum_insert he1]; exact (hm1 n e).add (hm2 n e)⟩
        obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hm⟩ := haux Finset.univ
        exact ⟨⟨(a / 2) * B₀, C, by positivity, hC, fun w => by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          calc (a / 2) * _ ≤ (a / 2) * (B₀ * C ^ tickCount Finset.univ w) := mul_le_mul_of_nonneg_left (hbd w) (by positivity)
            _ = (a / 2) * B₀ * C ^ tickCount Finset.univ w := by ring⟩,
          fun n e => measurable_const.mul (hm n e)⟩
      have hadd : poisEW A lo (lo + (k : ℝ) * step) a (fun w1 => G w1 + (a / 2) * ∑ e0 : {e : E' l // e ∈ A},
          ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
            G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))) =
        poisEW A lo (lo + (k : ℝ) * step) a G +
        poisEW A lo (lo + (k : ℝ) * step) a (fun w1 => (a / 2) * ∑ e0 : {e : E' l // e ∈ A},
          ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
            G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))) := by
        change ∑' n, _ = (∑' n, _) + (∑' n, _)
        rw [← (poisEW_summable h1 hG).tsum_add (poisEW_summable h1 hb_all)]
        refine tsum_congr fun n => ?_
        rw [← mul_add]; congr 1; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs
        · exact MeasureTheory.integral_add (integrable_pois_term (A := A) h1 hG)
            (integrable_pois_term (A := A) h1 hb_all)
        · simp
      rw [hadd, poisEW_mul_const, hlin Finset.univ]
    rw [hsum_add]
    rw [ih hG (fun w hw ⟨j, hj⟩ => hzero w
      (fun e t ht => ⟨(hw e t ht).1, (hw e t ht).2.trans_le h2⟩) ⟨j.castSucc, hj⟩)]
    have hterm_e0 (e0 : {e : E' l // e ∈ A}) :
        poisEW A lo (lo + (k : ℝ) * step) a (fun w1 =>
          ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
            G (mergeW w1 (fun e => if e = e0.1 then {u} else ∅))) =
        ∑ s' : Fin k → Option {e : E' l // e ∈ A},
          (a / 2) ^ (Finset.univ.filter fun j => (s' j).isSome).card *
          step⁻¹ ^ (Finset.univ.filter fun j => (s' j).isNone).card *
          ∫ τ' in boxK k lo step, ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
            G (mergeW (mkClockK A s' τ') (fun e => if e = e0.1 then {u} else ∅)) :=
      ih (hG_int_bd e0) (fun w hw ⟨j, hj⟩ => by
        have hI : ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
            G (mergeW w (fun e => if e = e0.1 then {u} else ∅)) =
          ∫ _ in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step), (0 : ℝ) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu =>
            hzero (mergeW w (fun e => if e = e0.1 then {u} else ∅))
              (fun e t ht => by
                rcases Finset.mem_union.mp ht with ht1 | ht2
                · exact ⟨(hw e t ht1).1, (hw e t ht1).2.trans_le h2⟩
                · by_cases he : e = e0.1
                  · change t ∈ (if e = e0.1 then {u} else ∅) at ht2
                    rw [ite_eq_left he, Finset.mem_singleton] at ht2; subst ht2; exact ⟨lt_of_le_of_lt h1 hu.1, hu.2⟩
                  · change t ∈ (if e = e0.1 then {u} else ∅) at ht2
                    rw [ite_eq_right he] at ht2; exact absurd ht2 (Finset.notMem_empty _))
              ⟨j.castSucc, hj.trans (Finset.sum_le_sum fun e _ => Finset.card_le_card fun t ht =>
                Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩)⟩
        rw [hI, MeasureTheory.integral_zero])
    simp_rw [hterm_e0]
    let eqv : (Fin (k + 1) → Option {e : E' l // e ∈ A}) ≃
        Option {e : E' l // e ∈ A} × (Fin k → Option {e : E' l // e ∈ A}) :=
      { toFun := fun s => (s (Fin.last k), fun j => s j.castSucc)
        invFun := fun p => Fin.snoc p.2 p.1
        left_inv := fun s => by funext j; induction j using Fin.lastCases <;> simp
        right_inv := fun ⟨o, s'⟩ => by simp }
    have hsum_split := Fintype.sum_equiv eqv
      (fun s => (a / 2) ^ (Finset.univ.filter fun j => (s j).isSome).card *
        step⁻¹ ^ (Finset.univ.filter fun j => (s j).isNone).card *
        ∫ τ in boxK (k + 1) lo step, G (mkClockK A s τ))
      (fun p => (a / 2) ^ (Finset.univ.filter fun j => (Fin.snoc (α := fun _ => Option {e : E' l // e ∈ A}) p.2 p.1 j).isSome).card *
        step⁻¹ ^ (Finset.univ.filter fun j => (Fin.snoc (α := fun _ => Option {e : E' l // e ∈ A}) p.2 p.1 j).isNone).card *
        ∫ τ in boxK (k + 1) lo step, G (mkClockK A (Fin.snoc (α := fun _ => Option {e : E' l // e ∈ A}) p.2 p.1) τ))
      (fun s => by
        dsimp only [eqv, Equiv.coe_fn_mk]
        have hs : Fin.snoc (α := fun _ => Option {e : E' l // e ∈ A}) (fun j => s j.castSucc) (s (Fin.last k)) = s :=
          funext fun j => by induction j using Fin.lastCases <;> simp
        exact congrArg (fun q : Fin (k + 1) → Option {e : E' l // e ∈ A} =>
          (a / 2) ^ (Finset.univ.filter fun j => (q j).isSome).card *
          step⁻¹ ^ (Finset.univ.filter fun j => (q j).isNone).card *
          ∫ τ in boxK (k + 1) lo step, G (mkClockK A q τ)) hs.symm)
    rw [hsum_split]
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    have hG_int_snoc (o : Option {e : E' l // e ∈ A}) (s' : Fin k → Option {e : E' l // e ∈ A}) :
        IntegrableOn (fun τ => G (mkClockK A (Fin.snoc s' o) τ)) (boxK (k + 1) lo step) volume := by
      obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hG
      have hfin : (volume : Measure (Fin (k + 1) → ℝ)) (boxK (k + 1) lo step) ≠ ⊤ := by
        rw [volume_boxK hs.le]; exact ENNReal.ofReal_ne_top
      let snocS : Fin (k + 1) → Option {e : E' l // e ∈ A} := Fin.snoc s' o
      let act := Finset.univ.filter fun j : Fin (k + 1) => (snocS j).isSome
      let eA : Fin act.card ≃ {j : Fin (k + 1) // j ∈ act} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
      let evec : Fin act.card → E' l := fun r =>
        match snocS (eA r).val with
        | some a0 => a0.1
        | none => Classical.arbitrary (E' l)
      have hmk (τ : Fin (k + 1) → ℝ) : mkClockK A snocS τ = clock' evec (fun r => τ (eA r).val) := by
        funext e; ext u; simp only [mkClockK, clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, ⟨a0, hsj, rfl⟩, rfl⟩
          have hj : j ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hsj]⟩
          refine ⟨eA.symm ⟨j, hj⟩, ?_, by simp⟩
          dsimp [evec]; rw [Equiv.apply_symm_apply]; simp [hsj]
        · rintro ⟨r, hr, rfl⟩
          have hact : (snocS (eA r).val).isSome = true := (Finset.mem_filter.mp (eA r).property).2
          cases hsj : snocS (eA r).val with
          | none => simp [hsj] at hact
          | some a0 =>
            refine ⟨(eA r).val, ⟨a0, hsj, ?_⟩, rfl⟩
            dsimp [evec] at hr; simp [hsj] at hr; exact hr
      have hmk' : ∀ τ, mkClockK A (Fin.snoc s' o) τ = clock' evec (fun r => τ (eA r).val) := hmk
      have hmeas_snoc : Measurable (fun τ : Fin (k + 1) → ℝ => G (mkClockK A (Fin.snoc s' o) τ)) := by
        simp_rw [hmk']
        exact (hmeas act.card evec).comp (continuous_pi fun r => continuous_apply (eA r).val).measurable
      refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hfin) hmeas_snoc.aestronglyMeasurable
        (B₀ * C ^ (k + 1))
        (Filter.Eventually.of_forall fun τ => by
          rw [Real.norm_eq_abs]; refine (hbd _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC ?_) hB₀)
          rw [hmk']
          calc tickCount Finset.univ (clock' evec (fun r => τ (eA r).val))
              ≤ act.card := by
                have := Fintype.card_fin act.card
                calc _ ≤ Finset.univ.card := by
                      classical
                      calc ∑ e : E' l, ((Finset.univ.filter fun r : Fin act.card => evec r = e).image (fun r => τ (eA r).val)).card
                          ≤ ∑ e : E' l, (Finset.univ.filter fun r : Fin act.card => evec r = e).card :=
                            Finset.sum_le_sum fun _ _ => Finset.card_image_le
                        _ = (Finset.univ : Finset (Fin act.card)).card := by
                            rw [← Finset.card_biUnion]
                            · congr 1; ext r; simp
                            · intro e1 _ e2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
                              intro r h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
                  _ = act.card := by simp
            _ ≤ k + 1 := (Finset.card_le_univ act).trans_eq (by simp))
    congr 1
    · refine Finset.sum_congr rfl fun s' _ => ?_
      have hcard_s : (Finset.univ.filter fun j : Fin (k + 1) => (Fin.snoc (α := fun _ => Option {e : E' l // e ∈ A}) s' none j).isSome).card =
          (Finset.univ.filter fun j : Fin k => (s' j).isSome).card := by
        rw [← Finset.card_image_of_injective _ (Fin.castSucc_injective k)]
        congr 1; ext j; induction j using Fin.lastCases with
        | last => simp
        | cast j0 => simp
      have hcard_n : (Finset.univ.filter fun j : Fin (k + 1) => (Fin.snoc (α := fun _ => Option {e : E' l // e ∈ A}) s' none j).isNone).card =
          (Finset.univ.filter fun j : Fin k => (s' j).isNone).card + 1 := by
        have h1' : (Finset.univ.filter fun j : Fin (k + 1) => (Fin.snoc (α := fun _ => Option {e : E' l // e ∈ A}) s' none j).isNone) =
            insert (Fin.last k) ((Finset.univ.filter fun j : Fin k => (s' j).isNone).image Fin.castSucc) := by
          ext j; induction j using Fin.lastCases with
          | last => simp
          | cast j0 => simp [Fin.castSucc_ne_last]
        rw [h1', Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]),
          Finset.card_image_of_injective _ (Fin.castSucc_injective k)]
      rw [hcard_s, hcard_n, pow_succ, setIntegral_boxK_snoc hs (hG_int_snoc none s')]
      have hI_eq : ∫ τ' in boxK k lo step, ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
            G (mkClockK A (Fin.snoc s' none) (Fin.snoc τ' u)) =
          step * ∫ τ' in boxK k lo step, G (mkClockK A s' τ') := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun τ' _ => ?_
        have hmk (u : ℝ) : mkClockK A (Fin.snoc s' none) (Fin.snoc τ' u) = mkClockK A s' τ' := by
          funext e; ext r; simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, ⟨a0, hsj, rfl⟩, rfl⟩; induction j using Fin.lastCases with
            | last => simp at hsj
            | cast j0 => exact ⟨j0, ⟨a0, by simpa using hsj, rfl⟩, by simp⟩
          · rintro ⟨j0, ⟨a0, hsj, rfl⟩, rfl⟩; exact ⟨j0.castSucc, ⟨a0, by simpa using hsj, rfl⟩, by simp⟩
        simp_rw [hmk]
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
          Real.volume_Ioo, show lo + ((k + 1 : ℕ) : ℝ) * step - (lo + (k : ℝ) * step) = step by push_cast; ring,
          ENNReal.toReal_ofReal hs.le]
      rw [hI_eq]; field_simp [hs.ne']
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e0 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      have hcard_s : (Finset.univ.filter fun j : Fin (k + 1) => (Fin.snoc (α := fun _ => Option {e : E' l // e ∈ A}) s' (some e0) j).isSome).card =
          (Finset.univ.filter fun j : Fin k => (s' j).isSome).card + 1 := by
        have h1' : (Finset.univ.filter fun j : Fin (k + 1) => (Fin.snoc (α := fun _ => Option {e : E' l // e ∈ A}) s' (some e0) j).isSome) =
            insert (Fin.last k) ((Finset.univ.filter fun j : Fin k => (s' j).isSome).image Fin.castSucc) := by
          ext j; induction j using Fin.lastCases with
          | last => simp
          | cast j0 => simp [Fin.castSucc_ne_last]
        rw [h1', Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]),
          Finset.card_image_of_injective _ (Fin.castSucc_injective k)]
      have hcard_n : (Finset.univ.filter fun j : Fin (k + 1) => (Fin.snoc (α := fun _ => Option {e : E' l // e ∈ A}) s' (some e0) j).isNone).card =
          (Finset.univ.filter fun j : Fin k => (s' j).isNone).card := by
        rw [← Finset.card_image_of_injective _ (Fin.castSucc_injective k)]
        congr 1; ext j; induction j using Fin.lastCases with
        | last => simp
        | cast j0 => simp
      rw [hcard_s, hcard_n, pow_succ, setIntegral_boxK_snoc hs (hG_int_snoc (some e0) s')]
      have hI_eq : ∫ τ' in boxK k lo step, ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
            G (mergeW (mkClockK A s' τ') (fun e => if e = e0.1 then {u} else ∅)) =
          ∫ τ' in boxK k lo step, ∫ u in Set.Ioo (lo + (k : ℝ) * step) (lo + ((k + 1 : ℕ) : ℝ) * step),
            G (mkClockK A (Fin.snoc s' (some e0)) (Fin.snoc τ' u)) := by
        refine MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun τ' _ =>
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ => congrArg G ?_
        funext e; ext r; simp only [mergeW, mkClockK, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (⟨j0, ⟨a0, hsj, rfl⟩, rfl⟩ | h)
          · exact ⟨j0.castSucc, ⟨a0, by simpa using hsj, rfl⟩, by simp⟩
          · split_ifs at h with he
            · subst he; rw [Finset.mem_singleton.mp h]; exact ⟨Fin.last k, ⟨e0, by simp, rfl⟩, by simp⟩
            · exact absurd h (Finset.notMem_empty _)
        · rintro ⟨j, ⟨a0, hsj, rfl⟩, rfl⟩; induction j using Fin.lastCases with
          | last =>
            right; simp only [Fin.snoc_last, Option.some.injEq] at hsj
            subst hsj; simp
          | cast j0 =>
            left; exact ⟨j0, ⟨a0, by simpa using hsj, rfl⟩, by simp⟩
      rw [hI_eq]; ring

private lemma foldl_swap_comm_move {l : ℕ} (z : E' l × ℝ) (L2 : List (E' l × ℝ))
    (hc : ∀ y ∈ L2, Equiv.swap z.1.1 (tip' z.1) * Equiv.swap y.1.1 (tip' y.1) =
                    Equiv.swap y.1.1 (tip' y.1) * Equiv.swap z.1.1 (tip' z.1))
    (p : Equiv.Perm (X' l)) :
    (z :: L2).foldl (fun q y => q.trans (Equiv.swap y.1.1 (tip' y.1))) p =
    (L2 ++ [z]).foldl (fun q y => q.trans (Equiv.swap y.1.1 (tip' y.1))) p := by
  induction L2 generalizing p with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.cons_append, List.foldl_cons]
    have hstep : (p.trans (Equiv.swap z.1.1 (tip' z.1))).trans (Equiv.swap y.1.1 (tip' y.1)) =
        (p.trans (Equiv.swap y.1.1 (tip' y.1))).trans (Equiv.swap z.1.1 (tip' z.1)) := by
      have hcy := hc y (by simp)
      apply Equiv.ext; intro x
      have := congrArg (fun σ : Equiv.Perm (X' l) => σ (p x)) hcy
      simpa only [Equiv.trans_apply, Equiv.Perm.mul_apply] using this.symm
    rw [hstep]
    exact ih (fun y' hy' => hc y' (List.mem_cons_of_mem y hy')) _

private lemma eq_of_perm_lt {α : Type*} {f : α → ℝ} :
    ∀ {l1 l2 : List α}, l1.Perm l2 → (l1.Pairwise fun a b => f a < f b) →
      (l2.Pairwise fun a b => f a < f b) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => absurd h.length_eq (by simp)
  | _ :: _, [], h, _, _ => absurd h.length_eq (by simp)
  | a :: t1, b :: t2, h, hp1, hp2 => by
    have hab : a = b := by
      have ha : a ∈ b :: t2 := h.subset (List.mem_cons_self ..)
      have hb : b ∈ a :: t1 := h.symm.subset (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exfalso
          exact lt_asymm ((List.pairwise_cons.mp hp1).1 b hb') ((List.pairwise_cons.mp hp2).1 a ha')
    subst hab
    congr 1
    exact eq_of_perm_lt (List.Perm.cons_inv h) (List.pairwise_cons.mp hp1).2 (List.pairwise_cons.mp hp2).2

private lemma pairwise_lt_of_le_nodup {α : Type*} {f : α → ℝ} {l : List α}
    (hnd : l.Nodup) (hle : l.Pairwise fun a b => f a ≤ f b)
    (htie : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    l.Pairwise fun a b => f a < f b := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnd
    refine ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) fun heq => ?_,
      ih hnd.2 hle.2 fun x hx y hy => htie x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩
    have := htie a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) heq
    exact hnd.1 (this ▸ hb)

lemma perm'_merge_sig_const {S : Finset EI'} {D l : ℕ} (hD : 0 < D)
    (hl : 2 * radOf S < l + 3) (x : X' l) (s : Sig S D)
    (w0 : W' l) (hw0_nt : noEdgeTie w0) (hw0_supp : ∀ e, e ∉ S.image (shiftE x) → w0 e = ∅ -> True)
    (hw0_out : ∀ e, e ∈ S.image (shiftE x) → w0 e = ∅)
    (hw0_buf : ∀ j ∈ actOf s, tickCount (((nbhd S).image (shiftE x)) \ (S.image (shiftE x))) (sliceRaw D w0 j) = 0)
    (τ1 τ2 : Fin D → ℝ) (hτ1 : τ1 ∈ sliceBox D) (hτ2 : τ2 ∈ sliceBox D)
    (ht1_no : ∀ j ∈ actOf s, ∀ e u, u ∈ w0 e → τ1 j ≠ u)
    (ht2_no : ∀ j ∈ actOf s, ∀ e u, u ∈ w0 e → τ2 j ≠ u)
    (hw0_open : ∀ e u, u ∈ w0 e → ∃ j : Fin D, (j.val : ℝ) / (D : ℝ) < u ∧ u < ((j.val + 1 : ℕ) : ℝ) / (D : ℝ)) :
    let Sloc : Finset (E' l) := S.image (shiftE x)
    let eS : {e : EI' // e ∈ S} ≃ {e : E' l // e ∈ Sloc} :=
      { toFun := fun e => ⟨shiftE x e.1, Finset.mem_image_of_mem _ e.2⟩
        invFun := fun e' => ⟨(Finset.mem_image.mp e'.2).choose, (Finset.mem_image.mp e'.2).choose_spec.1⟩
        left_inv := fun e => Subtype.ext (shiftE_injOn_nbhd S hl x
          (subset_nbhd S (Finset.mem_image.mp (Finset.mem_image_of_mem (shiftE x) e.2)).choose_spec.1)
          (subset_nbhd S e.2)
          (Finset.mem_image.mp (Finset.mem_image_of_mem (shiftE x) e.2)).choose_spec.2)
        right_inv := fun e' => Subtype.ext (Finset.mem_image.mp e'.2).choose_spec.2 }
    let sL : Fin D → Option {e : E' l // e ∈ Sloc} := fun j => (s j).map eS
    perm' (mergeW w0 (mkClockK Sloc sL τ1)) = perm' (mergeW w0 (mkClockK Sloc sL τ2)) := by
  intro Sloc eS sL
  have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  -- Build a common list by taking slice-by-slice: w0 events in slice j followed by the optional s j event!
  let sliceW0 (j : Fin D) : List (E' l × ℝ) :=
    (((Finset.univ : Finset (E' l)).biUnion fun e => (sliceRaw D w0 j e).image fun u => (e, u)).toList).mergeSort
      (fun a b => decide (a.2 ≤ b.2))
  let sliceS (j : Fin D) : List (E' l × ℝ) :=
    match s j with
    | none => []
    | some e0 => [(shiftE x e0.1, (0 : ℝ))]
  let canon (j : Fin D) : List (E' l × ℝ) := sliceW0 j ++ sliceS j
  have hperm_eq (τ : Fin D → ℝ) (hτ : τ ∈ sliceBox D)
      (ht_no : ∀ j ∈ actOf s, ∀ e u, u ∈ w0 e → τ j ≠ u) :
      perm' (mergeW w0 (mkClockK Sloc sL τ)) =
      ((List.finRange D).flatMap canon).foldl
        (fun (p : Equiv.Perm (X' l)) z => p.trans (Equiv.swap z.1.1 (tip' z.1))) 1 := by
    let w := mergeW w0 (mkClockK Sloc sL τ)
    let A := (Finset.univ : Finset (E' l)).biUnion fun e => (w e).image fun t => (e, t)
    let L := A.toList.mergeSort fun a b => decide (a.2 ≤ b.2)
    let sliceL (j : Fin D) : List (E' l × ℝ) :=
      L.filter fun z => decide ((j.val : ℝ) / (D : ℝ) < z.2 ∧ z.2 < ((j.val + 1 : ℕ) : ℝ) / (D : ℝ))
    have hnt_w : noEdgeTie w := by
      intro e1 e2 u1 hu1 u2 hu2 hu
      rcases Finset.mem_union.mp hu1 with h1 | h1 <;> rcases Finset.mem_union.mp hu2 with h2 | h2
      · exact hw0_nt e1 e2 u1 h1 u2 h2 hu
      · exfalso
        simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        obtain ⟨j2, ⟨a2, hs2, _⟩, hτ2⟩ := h2
        exact ht_no j2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          cases hsj : s j2 with
          | none => simp [sL, hsj] at hs2
          | some _ => simp⟩) e1 u1 h1 (hτ2.trans hu.symm)
      · exfalso
        simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1
        obtain ⟨j1, ⟨a1, hs1, _⟩, hτ1⟩ := h1
        exact ht_no j1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          cases hsj : s j1 with
          | none => simp [sL, hsj] at hs1
          | some _ => simp⟩) e2 u2 h2 (hτ1.trans hu)
      · simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨j1, ⟨a1, hs1, rfl⟩, hτ1⟩ := h1
        obtain ⟨j2, ⟨a2, hs2, rfl⟩, hτ2⟩ := h2
        have hj12 : j1 = j2 := (sliceBox_strictMono hτ).injective (hτ1.trans (hu.trans hτ2.symm))
        subst hj12; rw [hs1] at hs2; cases hs2; rfl
    have hL_flat : L = (List.finRange D).flatMap sliceL := by
      have hpw : L.Pairwise fun a b => a.2 ≤ b.2 :=
        List.Pairwise.imp (fun h => of_decide_eq_true h)
          (List.pairwise_mergeSort (le := fun a b : E' l × ℝ => decide (a.2 ≤ b.2))
            (by intro a b c hab hbc; exact le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc) |> decide_eq_true)
            (by intro a b; simpa [decide_eq_true_eq] using le_total a.2 b.2) _)
      have hmem_sl (z : E' l × ℝ) (hz : z ∈ L) :
          ∃ j : Fin D, (j.val : ℝ) / (D : ℝ) < z.2 ∧ z.2 < ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) := by
        rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList] at hz
        simp only [A, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hz
        obtain ⟨e, u, hu, hze⟩ := hz
        subst hze
        rcases Finset.mem_union.mp hu with hu0 | hu1
        · exact hw0_open e u hu0
        · simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
          obtain ⟨j, _, rfl⟩ := hu1; exact ⟨j, hτ j (Set.mem_univ _)⟩
      have hLtie : ∀ a ∈ L, ∀ b ∈ L, a.2 = b.2 → a = b := fun a ha b hb heq => by
        rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList] at ha hb
        simp only [A, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at ha hb
        obtain ⟨e1, u1, hu1, rfl⟩ := ha; obtain ⟨e2, u2, hu2, rfl⟩ := hb
        exact Prod.ext (hnt_w e1 e2 u1 hu1 u2 hu2 heq) heq
      have hpart : ∀ (M : List (E' l × ℝ)), M.Nodup → (M.Pairwise fun a b => a.2 < b.2) →
          (∀ z ∈ M, ∃ j : Fin D, (j.val : ℝ) / (D : ℝ) < z.2 ∧ z.2 < ((j.val + 1 : ℕ) : ℝ) / (D : ℝ)) →
          M = (List.finRange D).flatMap (fun j => M.filter fun z =>
            decide ((j.val : ℝ) / (D : ℝ) < z.2 ∧ z.2 < ((j.val + 1 : ℕ) : ℝ) / (D : ℝ))) := by
        intro M hMnd hmpw hmmem
        have hunq (z : E' l × ℝ) (j1 j2 : Fin D)
            (h1 : (j1.val : ℝ) / (D : ℝ) < z.2 ∧ z.2 < ((j1.val + 1 : ℕ) : ℝ) / (D : ℝ))
            (h2 : (j2.val : ℝ) / (D : ℝ) < z.2 ∧ z.2 < ((j2.val + 1 : ℕ) : ℝ) / (D : ℝ)) : j1 = j2 := by
          apply Fin.ext; by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : ((j1.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j2.val : ℝ) / (D : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hlt) hDp.le
            linarith
          · have : ((j2.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j1.val : ℝ) / (D : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hgt) hDp.le
            linarith
        have hnd2 : ((List.finRange D).flatMap fun j => M.filter fun z =>
            decide ((j.val : ℝ) / (D : ℝ) < z.2 ∧ z.2 < ((j.val + 1 : ℕ) : ℝ) / (D : ℝ))).Nodup := by
          rw [List.nodup_flatMap]
          refine ⟨fun j _ => hMnd.filter _, ?_⟩
          refine (List.nodup_finRange D).pairwise_of_forall_ne fun j1 _ j2 _ hne z h1 h2 => ?_
          simp only [List.mem_filter, decide_eq_true_eq] at h1 h2
          exact hne (hunq z j1 j2 h1.2 h2.2)
        have hperm : M.Perm ((List.finRange D).flatMap fun j => M.filter fun z =>
            decide ((j.val : ℝ) / (D : ℝ) < z.2 ∧ z.2 < ((j.val + 1 : ℕ) : ℝ) / (D : ℝ))) := by
          rw [List.perm_ext_iff_of_nodup hMnd hnd2]
          intro z; simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter, decide_eq_true_eq]
          constructor
          · intro hz; obtain ⟨j, hj⟩ := hmmem z hz; exact ⟨j, hz, hj⟩
          · rintro ⟨_, hz, _⟩; exact hz
        have hpw2 : ((List.finRange D).flatMap fun j => M.filter fun z =>
            decide ((j.val : ℝ) / (D : ℝ) < z.2 ∧ z.2 < ((j.val + 1 : ℕ) : ℝ) / (D : ℝ))).Pairwise fun a b => a.2 < b.2 := by
          rw [List.pairwise_flatMap]
          refine ⟨fun j _ => hmpw.filter _, ?_⟩
          refine List.pairwise_iff_getElem.mpr fun i1 i2 hi1 hi2 hlt a ha b hb => ?_
          simp only [List.mem_filter, decide_eq_true_eq, List.getElem_finRange, Fin.val_cast] at ha hb
          have hstep : ((i1 + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (i2 : ℝ) / (D : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hlt) hDp.le
          linarith [ha.2.2, hb.2.1]
        exact eq_of_perm_lt hperm hmpw hpw2
      have hLnd : L.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr A.nodup_toList
      exact hpart L hLnd (pairwise_lt_of_le_nodup hLnd hpw hLtie) hmem_sl
    have hfold_flat : ∀ (js : List (Fin D)) (p : Equiv.Perm (X' l)),
        (js.flatMap sliceL).foldl (fun q y => q.trans (Equiv.swap y.1.1 (tip' y.1))) p =
        (js.flatMap canon).foldl (fun q y => q.trans (Equiv.swap y.1.1 (tip' y.1))) p := by
      intro js; induction js with
      | nil => intro p; rfl
      | cons j js ih =>
        intro p
        simp only [List.flatMap_cons, List.foldl_append]
        rw [show (sliceL j).foldl (fun q y => q.trans (Equiv.swap y.1.1 (tip' y.1))) p =
            (canon j).foldl (fun q y => q.trans (Equiv.swap y.1.1 (tip' y.1))) p from ?_]
        · exact ih _
        · dsimp [canon, sliceS]
          cases hsj : s j with
          | none =>
            have hseq : sliceL j = sliceW0 j := by
              have hnd1 : (sliceL j).Nodup :=
                ((List.mergeSort_perm _ _).nodup_iff.mpr A.nodup_toList).filter _
              have hnd2 : (sliceW0 j).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
              have hpw1 : (sliceL j).Pairwise fun a b => a.2 ≤ b.2 :=
                (List.Pairwise.imp (fun h => of_decide_eq_true h)
                  (List.pairwise_mergeSort (le := fun a b : E' l × ℝ => decide (a.2 ≤ b.2))
                    (by intro a b c hab hbc; exact le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc) |> decide_eq_true)
                    (by intro a b; simpa [decide_eq_true_eq] using le_total a.2 b.2) _)).filter _
              have hpw2 : (sliceW0 j).Pairwise fun a b => a.2 ≤ b.2 :=
                List.Pairwise.imp (fun h => of_decide_eq_true h)
                  (List.pairwise_mergeSort (le := fun a b : E' l × ℝ => decide (a.2 ≤ b.2))
                    (by intro a b c hab hbc; exact le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc) |> decide_eq_true)
                    (by intro a b; simpa [decide_eq_true_eq] using le_total a.2 b.2) _)
              have hiff (z : E' l × ℝ) : z ∈ sliceL j ↔ z ∈ sliceW0 j := by
                simp only [sliceL, sliceW0, L, A, w, mergeW, sliceRaw, List.mem_filter, decide_eq_true_eq,
                  (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList,
                  Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_union]
                constructor
                · rintro ⟨⟨e, u, hu | hu, rfl⟩, hlo, hhi⟩
                  · exact ⟨e, u, Finset.mem_filter.mpr ⟨hu, hlo.le, hhi⟩, rfl⟩
                  · exfalso
                    simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                    obtain ⟨j', ⟨a', hsj', _⟩, hτeq⟩ := hu
                    have hj' : j' = j := by
                      apply Fin.ext; by_contra hne
                      rcases lt_or_gt_of_ne hne with hlt | hgt
                      · have : ((j'.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j.val : ℝ) / (D : ℝ) :=
                          div_le_div_of_nonneg_right (by exact_mod_cast hlt) hDp.le
                        linarith [(hτ j' (Set.mem_univ _)).2]
                      · have : ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j'.val : ℝ) / (D : ℝ) :=
                          div_le_div_of_nonneg_right (by exact_mod_cast hgt) hDp.le
                        linarith [(hτ j' (Set.mem_univ _)).1]
                    subst hj'
                    simp only [sL, hsj, Option.map_none] at hsj'
                    cases hsj'
                · rintro ⟨e, u, hu, rfl⟩
                  obtain ⟨hu0, _, _⟩ := Finset.mem_filter.mp hu
                  obtain ⟨j', hj1, hj2⟩ := hw0_open e u hu0
                  have hj' : j' = j := by
                    apply Fin.ext; by_contra hne
                    rcases lt_or_gt_of_ne hne with hlt | hgt
                    · have : ((j'.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j.val : ℝ) / (D : ℝ) :=
                        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hDp.le
                      linarith
                    · have : ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j'.val : ℝ) / (D : ℝ) :=
                        div_le_div_of_nonneg_right (by exact_mod_cast hgt) hDp.le
                      linarith
                  subst hj'; exact ⟨⟨e, u, Or.inl hu0, rfl⟩, hj1, hj2⟩
              have htie1 (a : E' l × ℝ) (ha : a ∈ sliceL j) (b : E' l × ℝ) (hb : b ∈ sliceL j) (he : a.2 = b.2) : a = b := by
                have ha' := (List.mem_filter.mp ha).1; have hb' := (List.mem_filter.mp hb).1
                rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList] at ha' hb'
                simp only [A, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at ha' hb'
                obtain ⟨e1, u1, hu1, rfl⟩ := ha'; obtain ⟨e2, u2, hu2, rfl⟩ := hb'
                exact Prod.ext (hnt_w e1 e2 u1 hu1 u2 hu2 he) he
              have htie2 (a : E' l × ℝ) (ha : a ∈ sliceW0 j) (b : E' l × ℝ) (hb : b ∈ sliceW0 j) (he : a.2 = b.2) : a = b := by
                rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList] at ha hb
                simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, sliceRaw, Finset.mem_filter] at ha hb
                obtain ⟨e1, u1, ⟨hu1, _⟩, rfl⟩ := ha; obtain ⟨e2, u2, ⟨hu2, _⟩, rfl⟩ := hb
                exact Prod.ext (hw0_nt e1 e2 u1 hu1 u2 hu2 he) he
              exact eq_of_perm_lt ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hiff)
                (pairwise_lt_of_le_nodup hnd1 hpw1 htie1) (pairwise_lt_of_le_nodup hnd2 hpw2 htie2)
            rw [hseq, List.append_nil]
          | some e0 =>
            let z0 : E' l × ℝ := (shiftE x e0.1, τ j)
            have hj_act : j ∈ actOf s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hsj]⟩
            have hz0_mem : z0 ∈ sliceL j := by
              rw [List.mem_filter]
              refine ⟨?_, by simpa [decide_eq_true_eq] using hτ j (Set.mem_univ _)⟩
              rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
              refine Finset.mem_biUnion.mpr ⟨shiftE x e0.1, Finset.mem_univ _,
                Finset.mem_image.mpr ⟨τ j, Finset.mem_union_right _ ?_, rfl⟩⟩
              simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨j, ⟨eS e0, by simp [sL, hsj], rfl⟩, rfl⟩
            obtain ⟨L1, L2, hsplit⟩ := List.append_of_mem hz0_mem
            have hL12_eq : L1 ++ L2 = sliceW0 j := by
              have hnd_s : (sliceL j).Nodup :=
                ((List.mergeSort_perm _ _).nodup_iff.mpr A.nodup_toList).filter _
              rw [hsplit] at hnd_s
              have hnd12 : (L1 ++ L2).Nodup := by
                rw [List.nodup_append] at hnd_s ⊢
                refine ⟨hnd_s.1, (List.nodup_cons.mp hnd_s.2.1).2, fun a ha b hb =>
                  hnd_s.2.2 a ha b (List.mem_cons_of_mem z0 hb)⟩
              have hnd2 : (sliceW0 j).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
              have hpw_s : (sliceL j).Pairwise fun a b => a.2 ≤ b.2 :=
                (List.Pairwise.imp (fun h => of_decide_eq_true h)
                  (List.pairwise_mergeSort (le := fun a b : E' l × ℝ => decide (a.2 ≤ b.2))
                    (by intro a b c hab hbc; exact le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc) |> decide_eq_true)
                    (by intro a b; simpa [decide_eq_true_eq] using le_total a.2 b.2) _)).filter _
              have hpw12 : (L1 ++ L2).Pairwise fun a b => a.2 ≤ b.2 := by
                rw [hsplit] at hpw_s
                rw [List.pairwise_append] at hpw_s ⊢
                exact ⟨hpw_s.1, (List.pairwise_cons.mp hpw_s.2.1).2, fun a ha b hb =>
                  hpw_s.2.2 a ha b (List.mem_cons_of_mem z0 hb)⟩
              have hpw2 : (sliceW0 j).Pairwise fun a b => a.2 ≤ b.2 :=
                List.Pairwise.imp (fun h => of_decide_eq_true h)
                  (List.pairwise_mergeSort (le := fun a b : E' l × ℝ => decide (a.2 ≤ b.2))
                    (by intro a b c hab hbc; exact le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc) |> decide_eq_true)
                    (by intro a b; simpa [decide_eq_true_eq] using le_total a.2 b.2) _)
              have hiff (z : E' l × ℝ) : z ∈ L1 ++ L2 ↔ z ∈ sliceW0 j := by
                have hz_ne : z ∈ L1 ++ L2 ↔ z ∈ sliceL j ∧ z ≠ z0 := by
                  constructor
                  · intro hm
                    refine ⟨by rw [hsplit]; rcases List.mem_append.mp hm with h1 | h2
                               · exact List.mem_append_left _ h1
                               · exact List.mem_append_right _ (List.mem_cons_of_mem z0 h2),
                           fun heq => by
                             subst heq; rw [List.nodup_append] at hnd_s
                             rcases List.mem_append.mp hm with h1 | h2
                             · exact hnd_s.2.2 z0 h1 z0 List.mem_cons_self rfl
                             · exact (List.nodup_cons.mp hnd_s.2.1).1 h2⟩
                  · rintro ⟨hm, hne⟩; rw [hsplit] at hm
                    rcases List.mem_append.mp hm with h1 | h2
                    · exact List.mem_append_left _ h1
                    · rcases List.mem_cons.mp h2 with rfl | h2'
                      · exact absurd rfl hne
                      · exact List.mem_append_right _ h2'
                rw [hz_ne]
                simp only [sliceL, sliceW0, L, A, w, mergeW, sliceRaw, List.mem_filter, decide_eq_true_eq,
                  (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList,
                  Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_union]
                constructor
                · rintro ⟨⟨⟨e, u, hu | hu, rfl⟩, hlo, hhi⟩, hne⟩
                  · exact ⟨e, u, Finset.mem_filter.mpr ⟨hu, hlo.le, hhi⟩, rfl⟩
                  · exfalso
                    simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                    obtain ⟨j', ⟨a', hsj', ha'⟩, hτeq⟩ := hu
                    have hj' : j' = j := by
                      apply Fin.ext; by_contra hne'
                      rcases lt_or_gt_of_ne hne' with hlt | hgt
                      · have : ((j'.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j.val : ℝ) / (D : ℝ) :=
                          div_le_div_of_nonneg_right (by exact_mod_cast hlt) hDp.le
                        linarith [(hτ j' (Set.mem_univ _)).2]
                      · have : ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j'.val : ℝ) / (D : ℝ) :=
                          div_le_div_of_nonneg_right (by exact_mod_cast hgt) hDp.le
                        linarith [(hτ j' (Set.mem_univ _)).1]
                    subst hj'; subst hτeq; subst ha'
                    simp only [sL, hsj, Option.map_some, Option.some.injEq] at hsj'
                    subst hsj'; exact hne rfl
                · rintro ⟨e, u, hu, rfl⟩
                  obtain ⟨hu0, _, _⟩ := Finset.mem_filter.mp hu
                  obtain ⟨j', hj1, hj2⟩ := hw0_open e u hu0
                  have hj' : j' = j := by
                    apply Fin.ext; by_contra hne'
                    rcases lt_or_gt_of_ne hne' with hlt | hgt
                    · have : ((j'.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j.val : ℝ) / (D : ℝ) :=
                        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hDp.le
                      linarith
                    · have : ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j'.val : ℝ) / (D : ℝ) :=
                        div_le_div_of_nonneg_right (by exact_mod_cast hgt) hDp.le
                      linarith
                  subst hj'
                  exact ⟨⟨⟨e, u, Or.inl hu0, rfl⟩, hj1, hj2⟩, fun heq =>
                    ht_no j' hj_act e u hu0 (congrArg Prod.snd heq).symm⟩
              have htie12 (a : E' l × ℝ) (ha : a ∈ L1 ++ L2) (b : E' l × ℝ) (hb : b ∈ L1 ++ L2) (he : a.2 = b.2) : a = b := by
                have hmem (z : E' l × ℝ) (hz : z ∈ L1 ++ L2) : z ∈ sliceL j := by
                  rw [hsplit]; rcases List.mem_append.mp hz with h1 | h2
                  · exact List.mem_append_left _ h1
                  · exact List.mem_append_right _ (List.mem_cons_of_mem z0 h2)
                have ha' := (List.mem_filter.mp (hmem a ha)).1; have hb' := (List.mem_filter.mp (hmem b hb)).1
                rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList] at ha' hb'
                simp only [A, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at ha' hb'
                obtain ⟨e1, u1, hu1, rfl⟩ := ha'; obtain ⟨e2, u2, hu2, rfl⟩ := hb'
                exact Prod.ext (hnt_w e1 e2 u1 hu1 u2 hu2 he) he
              have htie2 (a : E' l × ℝ) (ha : a ∈ sliceW0 j) (b : E' l × ℝ) (hb : b ∈ sliceW0 j) (he : a.2 = b.2) : a = b := by
                rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList] at ha hb
                simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, sliceRaw, Finset.mem_filter] at ha hb
                obtain ⟨e1, u1, ⟨hu1, _⟩, rfl⟩ := ha; obtain ⟨e2, u2, ⟨hu2, _⟩, rfl⟩ := hb
                exact Prod.ext (hw0_nt e1 e2 u1 hu1 u2 hu2 he) he
              exact eq_of_perm_lt ((List.perm_ext_iff_of_nodup hnd12 hnd2).mpr hiff)
                (pairwise_lt_of_le_nodup hnd12 hpw12 htie12) (pairwise_lt_of_le_nodup hnd2 hpw2 htie2)
            have hcomm : ∀ y ∈ L2, Equiv.swap z0.1.1 (tip' z0.1) * Equiv.swap y.1.1 (tip' y.1) =
                Equiv.swap y.1.1 (tip' y.1) * Equiv.swap z0.1.1 (tip' z0.1) := by
              intro y hy
              have hym : y ∈ L1 ++ L2 := List.mem_append_right L1 hy
              rw [hL12_eq] at hym
              rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList] at hym
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hym
              obtain ⟨e', u', hu', rfl⟩ := hym
              have hnotB : e' ∉ (nbhd S).image (shiftE x) := by
                intro hmemB
                by_cases hmemS : e' ∈ S.image (shiftE x)
                · exact absurd (Finset.mem_filter.mp hu').1 (by rw [hw0_out e' hmemS]; exact Finset.notMem_empty _)
                · have hbuf0 := hw0_buf j hj_act
                  have hcard0 : (sliceRaw D w0 j e').card = 0 :=
                    Finset.sum_eq_zero_iff.mp hbuf0 e' (Finset.mem_sdiff.mpr ⟨hmemB, hmemS⟩)
                  exact absurd (Finset.card_pos.mpr ⟨u', hu'⟩) (by omega)
              exact swap_comm_outside_nbhd S x e0.2 hnotB
            rw [hsplit, List.foldl_append, foldl_swap_comm_move z0 L2 hcomm,
              ← List.foldl_append, ← List.append_assoc, hL12_eq, List.foldl_append, List.foldl_append]
            rfl
    change L.foldl _ 1 = _
    rw [hL_flat, hfold_flat]
  rw [hperm_eq τ1 hτ1 ht1_no, hperm_eq τ2 hτ2 ht2_no]


end FCCC.CB7
end
