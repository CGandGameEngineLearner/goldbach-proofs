import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.Frame
import Conjectures.Erdos.DissociatedRankDescent.Quotient
import Conjectures.Erdos.DissociatedRankDescent.Welch
import Conjectures.Erdos.DissociatedRankDescent.Debt
import Conjectures.Erdos.DissociatedRankDescent.Suffix
import Conjectures.Erdos.DissociatedRankDescent.Image
import Conjectures.Erdos.DissociatedRankDescent.Partition
import Conjectures.Erdos.DissociatedRankDescent.Lines

/-! A quotient frame controls weighted projection loss on projective lines. -/

namespace RankDescent
open Finset Submodule Module
open scoped RealInnerProductSpace

variable {ι E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- A nonempty support that can be put in approximate radial position. -/
theorem projection_frame (S : Finset ι) (v : ι → E) (w : ι → ℕ)
    (hr : 0 < finrank ℝ E) (hspan : span ℝ (v '' (S : Set ι)) = ⊤)
    (hw : ∀ i ∈ S, 0 < w i) {ε : ℝ} (he : 0 < ε) :
    ∃ (r : ℕ) (T : E →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
      (u : ι → EuclideanSpace ℝ (Fin r)) (I : Finset ι),
      I.Nonempty ∧ (∀ i, i ∈ I ↔ i ∈ S ∧ T (v i) ≠ 0) ∧
      (∀ i, u i ∈ ℝ ∙ T (v i)) ∧ (∀ i ∈ I, ‖u i‖ = 1) ∧
      ∀ x, ‖x‖ = 1 → (finrank ℝ E : ℝ) *
        (∑ i ∈ I, (w i : ℝ) * ⟪x, u i⟫ ^ 2) ≤ mass S w + ε := by
  obtain ⟨r, Q, I, hpos, hI, hwt, htop, hbal⟩ := sparse_quotient S v w hr hspan hw
  have hne : I.Nonempty := by
    by_contra! h
    subst I
    rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty] at htop
    have heq := congrArg (fun p : Submodule ℝ (EuclideanSpace ℝ (Fin r)) => finrank ℝ (↥p)) htop
    simp at heq
    omega
  have ht : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hr
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hpos
  have hv (i : ι) (hi : i ∈ I) : (Q ∘ v) i ≠ 0 := ((hI i).mp hi).2
  obtain ⟨F, hd, hF⟩ := radial_frame I (Q ∘ v) w hv htop (by simpa using hbal) (div_pos he ht)
  refine ⟨r, F.comp Q, fun i => radial (F (Q (v i))), I, hne, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hI]
    refine and_congr_right fun _ => ⟨fun h => map_ne_zero hd h, ?_⟩
    intro h h0
    exact h (by simp [h0])
  · intro i
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  · exact fun i hi => radial_norm (map_ne_zero hd (hv i hi))
  · intro x hx
    specialize hF x hx
    simp only [finrank_euclideanSpace_fin, Function.comp_apply] at hF
    have hh : mass I w * finrank ℝ E ≤ mass S w * r := by
      unfold mass
      exact_mod_cast hwt
    apply le_of_mul_le_mul_left _ (by linarith : (0 : ℝ) < r)
    unfold mass at hh ⊢
    linarith only [mul_le_mul_of_nonneg_left hF ht.le, hh, div_mul_cancel₀ ε ht.ne',
      mul_le_mul_of_nonneg_right hr' he.le]


variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def energy (B : Finset ι) (u : ι → F) (w : ι → ℕ) : ℝ :=
  ∑ i ∈ B, ∑ j ∈ B, ((w i : ℝ) * (w j : ℝ)) * ⟪u i,u j⟫ ^ 2

section
variable [DecidableEq ι]

/-- The incidence and energy data used in charging a pencil. -/
structure Support (S : Finset ι) (D : Finset (Finset ι)) (w : ι → ℕ)
    (I : Finset ι) (u : ι → F) (z : ℝ) : Prop where
  sub : I ⊆ S
  live : I.Nonempty
  unit : ∀ i ∈ I, ‖u i‖ = 1
  inc : ∀ L ∈ D, L ⊆ S
  pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃! L, L ∈ D ∧ i ∈ L ∧ j ∈ L
  pos : ∀ i ∈ S, 0 < w i
  two : ∀ L ∈ D, 2 ≤ L.card
  plane : ∀ L ∈ D, L ⊆ I → finrank ℝ (span ℝ (u '' (L : Set ι))) ≤ 2
  tip : ∀ L ∈ D, ¬ L ⊆ I → (L ∩ I).Nonempty →
    ∃ k ∈ L, L ∩ I = L.erase k ∧
      ∀ i ∈ L.erase k, ∀ j ∈ L.erase k, ⟪u i, u j⟫^2 = 1
  row : ∀ i ∈ I, (∑ j ∈ I, (w j : ℝ) * ⟪u i, u j⟫ ^ 2) ≤ z

theorem support_exists (S : Finset ι) (v : ι → E) (w : ι → ℕ)
    (hr : 0 < finrank ℝ E) (hspan : span ℝ (v '' (S : Set ι)) = ⊤)
    (hv : ∀ i ∈ S, v i ≠ 0) (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v j ∉ ℝ ∙ v i)
    (hw : ∀ i ∈ S, 0 < w i) {ε : ℝ} (he : 0 < ε) :
    ∃ (r : ℕ) (I : Finset ι) (u : ι → EuclideanSpace ℝ (Fin r)),
      Support S (lines S v) w I u ((mass S w + ε) / (finrank ℝ E : ℝ)) := by
  obtain ⟨r, T, u, I, hn, hi, hu, hunit, hrow⟩ := projection_frame S v w hr hspan hw he
  refine ⟨r, I, u, fun i h => ((hi i).mp h).1, hn, hunit, fun _ h => line_subset h,
    fun _ h _ h' ne => line_unique hv hp h h' ne, hw, fun _ h => line_two h, ?_, ?_, ?_⟩
  · intro L hL _
    exact projected_plane L v T u (line_plane hL) (fun i _ => hu i)
  · intro L hL hk hnon
    obtain ⟨k, hkl, hki⟩ := Set.not_subset.mp hk
    have hz : T (v k) = 0 := by
      by_contra h
      exact hki ((hi k).mpr ⟨line_subset hL hkl, h⟩)
    obtain ⟨j, hj⟩ := hnon
    obtain ⟨hjL, hjI⟩ := mem_inter.mp hj
    obtain ⟨hke, hcol⟩ := projected_collapse L v T u (line_plane hL)
      (fun i h => hv i (line_subset hL h))
      (fun i h i' h' => hp i (line_subset hL h) i' (line_subset hL h'))
      (fun i _ => hu i) k hkl hz ⟨j, hjL, ((hi j).mp hjI).2⟩
    have hit (i : ι) (h : i ∈ L.erase k) : i ∈ I :=
      (hi i).mpr ⟨line_subset hL (mem_of_mem_erase h), hke i h⟩
    refine ⟨k, hkl, ?_, fun i h i' h' => hcol i h i' h' (hunit i (hit i h)) (hunit i' (hit i' h'))⟩
    ext i
    constructor
    · intro h
      obtain ⟨a, b⟩ := mem_inter.mp h
      exact mem_erase.mpr ⟨fun e => hki (e ▸ b), a⟩
    · exact fun h => mem_inter.mpr ⟨mem_of_mem_erase h, hit i h⟩
  · intro i hi'
    rw [le_div_iff₀' (by exact_mod_cast hr : (0 : ℝ) < finrank ℝ E)]
    exact hrow (u i) (hunit i hi')

end

section
variable [DecidableEq ι]
variable {S I : Finset ι} {D : Finset (Finset ι)} {w : ι → ℕ} {u : ι → F} {z : ℝ}

theorem Support.cost_cap (H : Support S D w I u z) {L : Finset ι}
    (hL : L ∈ D) {i : ι} (hi : i ∈ L ∩ I) :
    mass (L.erase i) w - (↑((L.erase i).sup w) : ℝ) ≤ mass ((L ∩ I).erase i) w := by
  by_cases hs : L ⊆ I
  · rw [inter_eq_left.mpr hs]
    exact sub_le_self _ (Nat.cast_nonneg _)
  obtain ⟨k, hk, hb, _⟩ := H.tip L hL hs ⟨i, hi⟩
  rw [hb, erase_right_comm]
  have hki : k ≠ i := by
    intro h
    rw [hb, h] at hi
    exact notMem_erase _ _ hi
  have hkm := mem_erase.mpr ⟨hki, hk⟩
  have hsup : (w k : ℝ) ≤ ↑((L.erase i).sup w) := by exact_mod_cast le_sup (f := w) hkm
  unfold mass
  rw [← sum_erase_add _ _ hkm]
  linarith

theorem Support.loss_le (H : Support S D w I u z) {i : ι} (hi : i ∈ I) :
    loss D w i ≤ mass I w := by
  unfold loss
  have hp := pencil_sum H.inc H.pair (H.sub hi) H.sub (fun j => (w j : ℝ))
  rw [mass, ← add_sum_erase _ _ hi, ← hp]
  exact add_le_add le_rfl <| sum_le_sum fun L hl =>
    H.cost_cap (mem_filter.mp hl).1 (mem_inter.mpr ⟨(mem_filter.mp hl).2, hi⟩)

theorem Support.off_diagonal (H : Support S D w I u z) (B : Finset ι) (hb : B ⊆ I) :
    energy B u w - (∑ i ∈ B, (w i : ℝ) ^ 2) =
      ∑ i ∈ B, ∑ j ∈ B.erase i, ((w i : ℝ) * (w j : ℝ)) * ⟪u i, u j⟫ ^ 2 := by
  unfold energy
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_erase_add _ _ hi, real_inner_self_eq_norm_sq, H.unit i (hb hi)]
  ring

/-- Sum an arbitrary line charge using one row of the frame per index. -/
theorem Support.pay (H : Support S D w I u z) (p : ι → Finset ι → ℝ)
    (hcap : ∀ L ∈ D, ∀ i ∈ L ∩ I,
      p i L ≤ mass ((L ∩ I).erase i) w)
    (hfull : ∀ L ∈ D, L ⊆ I →
      (∑ i ∈ L, (w i : ℝ) * p i L) + (∑ i ∈ L, (w i : ℝ) ^ 2) ≤ energy L u w) :
    (∑ i ∈ I, (w i : ℝ) * (∑ L ∈ D with i ∈ L, p i L)) +
      (∑ i ∈ I, (w i : ℝ) ^ 2) ≤ mass I w * z := by
  let g (i j : ι) := ((w i : ℝ) * (w j : ℝ)) * ⟪u i, u j⟫ ^ 2
  have hline (L : Finset ι) (hl : L ∈ D) :
      (∑ i ∈ L ∩ I, (w i : ℝ) * p i L) ≤
        ∑ i ∈ L ∩ I, ∑ j ∈ (L ∩ I).erase i, g i j := by
    by_cases hs : L ⊆ I
    · rw [inter_eq_left.mpr hs]
      exact (le_sub_iff_add_le.mpr (hfull L hl hs)).trans_eq (H.off_diagonal L hs)
    refine sum_le_sum fun i hi => ?_
    obtain ⟨k, _, hb, hpar⟩ := H.tip L hl hs ⟨i, hi⟩
    refine (mul_le_mul_of_nonneg_left (hcap L hl i hi) (Nat.cast_nonneg _)).trans ?_
    rw [mass, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hx := mem_of_mem_erase hj
    rw [hb] at hi hx
    unfold g
    rw [hpar i hi j hx, mul_one]
  have hall := sum_le_sum hline
  rw [← line_sum_swap D I (fun i L => (w i : ℝ) * p i L),
    ← line_sum_swap D I (fun i L => ∑ j ∈ (L ∩ I).erase i, g i j)] at hall
  simp_rw [← mul_sum] at hall
  refine (add_le_add_left hall _).trans ?_
  rw [← sum_add_distrib, mass, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [pencil_sum H.inc H.pair (H.sub hi) H.sub (g i)]
  have hd : (w i : ℝ) ^ 2 = g i i := by
    unfold g
    rw [real_inner_self_eq_norm_sq, H.unit i hi]
    ring
  rw [hd, sum_erase_add _ _ hi]
  have hrow := mul_le_mul_of_nonneg_left (H.row i hi) (Nat.cast_nonneg (α := ℝ) (w i))
  rw [mul_sum] at hrow
  simpa only [g, mul_assoc] using hrow

end

section
variable [LinearOrder ι]
variable {S I : Finset ι} {D : Finset (Finset ι)} {w : ι → ℕ} {u : ι → F} {z : ℝ}

theorem Support.net_loss (H : Support S D w I u z) {i : ι} (hi : i ∈ I) :
    max (loss D w i - suffix I w i) 0 ≤
      ∑ L ∈ D with i ∈ L, debt L (L ∩ I) w i := by
  have hsub := H.sub hi
  let f (j : ι) : ℝ := if i < j then w j else 0
  have hf (B : Finset ι) : future B w i = ∑ j ∈ B.erase i, f j := by
    rw [future, sum_filter]
    by_cases h : i ∈ B
    · change (∑ j ∈ B, f j) = _
      rw [← sum_erase_add _ _ h, show f i = 0 by simp [f], add_zero]
    · rw [erase_eq_of_notMem h]
  have hs : suffix I w i = (w i : ℝ) + future I w i := by
    have he : I.filter (fun j => i ≤ j) = insert i (I.filter fun j => i < j) := by
      ext j
      simp only [mem_filter, mem_insert]
      grind
    rw [suffix, he, sum_insert (by simp), future]
  have hu : future I w i = ∑ L ∈ D with i ∈ L, future (L ∩ I) w i := by
    simp_rw [hf]
    exact (pencil_sum H.inc H.pair hsub H.sub f).symm
  rw [hs, hu, loss, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  exact max_le (sum_le_sum (fun _ _ => le_max_left _ _))
    (sum_nonneg (fun _ _ => le_max_right _ _))

theorem Support.debt_energy [FiniteDimensional ℝ F] (H : Support S D w I u z)
    (hw : Antitone w) :
    (∑ i ∈ I, (w i : ℝ) * max (loss D w i - suffix I w i) 0) +
        (∑ i ∈ I, (w i : ℝ) ^ 2) ≤ mass I w * z := by
  refine (add_le_add_left (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (H.net_loss hi) (Nat.cast_nonneg (α := ℝ) (w i))) _).trans ?_
  refine H.pay (fun i L => debt L (L ∩ I) w i) ?_ ?_
  · intro L hL i hi
    have hg : 0 ≤ future (L ∩ I) w i := by unfold future; positivity
    exact max_le ((sub_le_self _ hg).trans (H.cost_cap hL hi)) (by unfold mass; positivity)
  · intro L hL hs
    rw [inter_eq_left.mpr hs]
    have hn : L.Nonempty := card_pos.mp (by have := H.two L hL; omega)
    let m := L.min' hn
    have hm : m ∈ L := min'_mem L hn
    have hf (i : ι) (hi : i ∈ L) : m ≤ i := min'_le _ _ hi
    have h1 := debt_bound L L w m hm (erase_subset _ _) (by rfl) (fun _ => hf)
    have h2 := tail_energy L w m hm (fun j hj => hw (hf j hj))
    have h3 := plane_energy L u w (fun j hj => H.unit j (hs hj)) (H.plane L hL hs) m hm
    dsimp only at h3
    unfold mass at h1 h2
    unfold energy
    linarith only [h1, h2, h3]

theorem Support.square [FiniteDimensional ℝ F] (H : Support S D w I u z)
    (hw : Antitone w) (a : ℝ) (ha : 0 ≤ a) (hl : ∀ i ∈ S, a ≤ loss D w i) :
    a ^ 2 + mass S w ≤ 2 * mass S w * z := by
  have haI : a ≤ mass I w := by
    obtain ⟨i, hi⟩ := H.live
    exact (hl i (H.sub hi)).trans (H.loss_le hi)
  have hp : 0 < mass I w :=
    sum_pos (fun i hi => Nat.cast_pos.mpr (H.pos i (H.sub hi))) H.live
  have hms : mass I w ≤ mass S w :=
    sum_le_sum_of_subset_of_nonneg H.sub (by intros; positivity)
  have hd : mass I w ≤ ∑ i ∈ I, (w i : ℝ) ^ 2 := by
    exact sum_le_sum fun i _ => by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (w i)
  have ht := suffix_charge I w a ha haI
  rw [sum_add_distrib] at ht
  simp_rw [mul_assoc (2 : ℝ), ← mul_sum] at ht
  have hs : (∑ i ∈ I, (w i : ℝ) * max (a - suffix I w i) 0) ≤
      ∑ i ∈ I, (w i : ℝ) * max (loss D w i - suffix I w i) 0 :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub (hl i (H.sub hi)) le_rfl) le_rfl) (Nat.cast_nonneg _)
  have hbound : a^2 ≤ mass I w * (2*z-1) := by
    linarith only [hd, ht, hs, H.debt_energy hw]
  have hn : 0 ≤ 2*z-1 := nonneg_of_mul_nonneg_right ((sq_nonneg a).trans hbound) hp
  linarith only [hbound.trans (mul_le_mul_of_nonneg_right hms hn)]

end

/-- An upper bound for the minimum weighted loss of projection. -/
theorem projection_loss [de : DecidableEq ι] (S : Finset ι) (v : ι → E) (w : ι → ℕ)
    (hr : 0 < finrank ℝ E) (hspan : span ℝ (v '' (S : Set ι)) = ⊤)
    (hv : ∀ i ∈ S, v i ≠ 0) (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v j ∉ ℝ ∙ v i)
    (hw : ∀ i ∈ S, 0 < w i) :
    ∃ i ∈ S, (finrank ℝ E : ℝ) * (loss (lines S v) w i ^ 2 + mass S w) ≤
      2 * mass S w ^ 2 := by
  obtain ⟨o, ho⟩ := weight_order w
  let : LinearOrder ι := o
  have heq : de = o.toDecidableEq := Subsingleton.elim _ _
  subst de
  have hn : S.Nonempty := by
    obtain ⟨_, _, _, H⟩ := support_exists S v w hr hspan hv hp hw zero_lt_one
    exact H.live.mono H.sub
  let f := loss (lines S v) w
  obtain ⟨i, hi, hmin⟩ := exists_min_image S f hn
  have hf : 0 ≤ f i := by
    unfold f loss
    refine add_nonneg (by positivity) (sum_nonneg fun L _ => sub_nonneg.mpr ?_)
    unfold mass
    norm_cast
    exact Finset.sup_le (fun j hj => single_le_sum (fun a _ => Nat.zero_le (w a)) hj)
  refine ⟨i, hi, ?_⟩
  have hM : 0 < mass S w := sum_pos (fun j hj => Nat.cast_pos.mpr (hw j hj)) hn
  have ht : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hr
  apply le_of_forall_pos_lt_add
  intro δ hδ
  obtain ⟨_, _, _, H⟩ := support_exists S v w hr hspan hv hp hw
    (div_pos hδ (show 0 < 4 * mass S w by positivity))
  have h := H.square ho (f i) hf hmin
  rw [← mul_div_assoc, le_div_iff₀' ht] at h
  have hc := div_mul_cancel₀ δ (show 4 * mass S w ≠ 0 by positivity)
  change (finrank ℝ E : ℝ) * (f i ^ 2 + mass S w) < _
  linarith only [h, hc, hδ]

end RankDescent
