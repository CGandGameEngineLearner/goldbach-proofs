import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.Bridge

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

/-!
Window lower bound Case A, Part 1: bounded-energy cube trial families (`EarnB`),
complex spin-ladder operators (`Lp`, `Lm`, `T`, `Z`, `U`), exact commutator
`T Lm^h`, top-chain norm formula, `(Ex6)` bound, and `U_±` twist energy bound,
following Chapter 30 §2 of LUOLINGc325/EDGE-Public
papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

section LowerA1

/-! ### 1. Bounded-energy cube trial families (`EarnB`) -/

def EarnB (G : Board) (t : ℝ) (p : ℕ) (r C : ℝ) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (f : I → Config G → ℝ) (c : I → ℝ),
    (∀ i, Top (G := G) p (f i)) ∧
    (∀ v, ∑ i, dotProduct v (f i) ^ 2 ≤ mass v) ∧
    (∀ i, 0 ≤ c i ∧ c i ≤ C) ∧
    (∀ i, form G (deficitWall G) t 0 (f i) ≤ c i * mass (f i)) ∧
    Real.exp r ≤ ∑ i, mass (f i) * Real.exp (-c i)

private lemma symWeight_pos {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} (k : Fin p → B) :
    0 < symWeight k := by
  unfold symWeight
  refine div_pos ?_ (by positivity)
  have h1 : (1 : ℝ) ≤ ∑ τ : Equiv.Perm (Fin p), if k ∘ τ = k then (1 : ℝ) else 0 := by
    have := Finset.single_le_sum (f := fun τ : Equiv.Perm (Fin p) => if k ∘ τ = k then (1 : ℝ) else 0)
      (fun τ _ => by by_cases h : k ∘ τ = k <;> simp [h]) (Finset.mem_univ (1 : Equiv.Perm (Fin p)))
    simpa using this
  exact lt_of_lt_of_le zero_lt_one (by
    refine h1.trans_eq (Finset.sum_congr rfl fun τ _ => ?_)
    split_ifs <;> simp_all)

lemma box_available_bd {β : ℕ → ℝ} {m : ℕ → ℕ} {F r : ℝ} {p : ℕ}
    (hp : ∀ l, 0 < β l) (hβ : Tendsto β atTop atTop)
    (hm : Tendsto m atTop atTop) (hF : 0 < F)
    (hr : Tendsto (fun l => (m l : ℝ) / Real.sqrt (β l)) atTop (𝓝 F))
    (h : Available F p r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l in atTop, EarnB (rectBox (fun _ => m l)) (β l) p r C := by
  obtain ⟨s, hs, he⟩ := h
  let L := fun l (_ : Fin 3) => m l
  let N := fun l => (V (rectBox (L l)) : ℝ)
  have hL (i) : Tendsto (fun l => L l i) atTop atTop := hm
  have hv : Tendsto (fun l => V (rectBox (L l))) atTop atTop := by
    simpa only [show ∀ l, Fintype.card (Rect (L l)) = V (rectBox (L l)) from
      fun l => card_X (rectBox (L l))] using rect_volume_tendsto hL
  have hn : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hv
  have ht : Tendsto (fun l => β l / N l) atTop (𝓝 0) := by
    have h0 := ((hr.pow 2).inv₀ (by positivity)).div_atTop (tendsto_natCast_atTop_atTop.comp hm)
    refine h0.congr fun l => ?_
    have eq : N l = (m l : ℝ) ^ 3 := by simp [N, V, rectBox, L]
    simp only [Function.comp_apply]
    rw [eq, div_pow, Real.sq_sqrt (hp l).le, inv_div]; ring
  have hR (i) : Tendsto (fun l => ((L l i : ℝ) + 1) / Real.sqrt (β l)) atTop (𝓝 F) := by
    have h0 : Tendsto (fun l => 1 / Real.sqrt (β l)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hβ)
    simpa only [← add_div, add_zero] using hr.add h0
  let C0 : ℝ := (p : ℝ) * (∑ n : s, (modeCost F n.val + 1))
  let C1 : ℝ := 4 * C0 + 4
  have hC0_nn : 0 ≤ C0 := mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun n _ => by
      have : 0 ≤ modeCost F n.val := by unfold modeCost spacing waveSq; positivity
      linarith)
  have hC1_nn : 0 ≤ C1 := by dsimp [C1]; linarith
  have hfc_bd : ∀ᶠ l in atTop, ∀ n : s, finiteCost (L l) (β l) n.val ≤ modeCost F n.val + 1 :=
    eventually_all.mpr fun n =>
      (finiteCost_tendsto hF hp hL hR n.val).eventually (gt_mem_nhds (lt_add_one _))
        |>.mono fun _ h => h.le
  have hcut_ev : ∀ᶠ l in atTop, ∀ k : Fin p → s,
      cutLoss p (sizeC s) / N l ≤ symWeight k / 2 :=
    eventually_all.mpr fun k =>
      (tendsto_const_nhds.div_atTop hn).eventually (gt_mem_nhds (half_pos (symWeight_pos k)))
        |>.mono fun _ h => h.le
  have hproj_ev : ∀ᶠ l in atTop, ∀ k : Fin p → s,
      (1 + 1 / Real.sqrt (β l / N l)) * (3 * (p : ℝ)) * projConst p (sizeC s) * (β l / N l) ≤
        symWeight k := by
    refine eventually_all.mpr fun k => ?_
    have hsqrt_t : Tendsto (fun l => Real.sqrt (β l / N l)) atTop (𝓝 0) := by
      have h0 := Real.continuous_sqrt.continuousAt.tendsto.comp ht
      rwa [Real.sqrt_zero] at h0
    have hlim : Tendsto (fun l => (Real.sqrt (β l / N l) * (β l / N l) + (β l / N l)) *
        (3 * (p : ℝ) * projConst p (sizeC s))) atTop (𝓝 0) := by
      simpa using ((hsqrt_t.mul ht).add ht).mul_const _
    have hlim' : Tendsto (fun l => (1 + 1 / Real.sqrt (β l / N l)) * (3 * (p : ℝ)) *
        projConst p (sizeC s) * (β l / N l)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun l => (Real.sqrt (β l / N l) + 1) * Real.sqrt (β l / N l) *
          (3 * (p : ℝ) * projConst p (sizeC s))) atTop (𝓝 0) := by
        simpa using ((hsqrt_t.add tendsto_const_nhds).mul hsqrt_t).mul_const _
      refine hsq.congr' ?_
      filter_upwards [hn.eventually_gt_atTop 0] with l hnl
      have hs_pos : 0 < Real.sqrt (β l / N l) := Real.sqrt_pos.mpr (div_pos (hp l) hnl)
      have hss : Real.sqrt (β l / N l) ^ 2 = β l / N l :=
        Real.sq_sqrt (div_nonneg (hp l).le hnl.le)
      field_simp [hs_pos.ne']
      rw [hss]; field_simp [hnl.ne']
    exact (hlim'.eventually (gt_mem_nhds (symWeight_pos k))).mono fun _ h => h.le
  have hs' : Tendsto (fun l => ∑ k : Fin p → s, credit p (sizeC s) (Real.sqrt (β l / N l))
      (β l) (N l) (∑ i, finiteCost (L l) (β l) (k i).val) (symWeight k)) atTop
      (𝓝 (bose s F p)) := by
    unfold bose
    simp only [Finset.sum_neg_distrib]
    refine tendsto_finsetSum _ fun k _ => ?_
    exact cred_limit p (sizeC s) (symWeight k) hn ht (tendsto_finsetSum _ fun i _ =>
      finiteCost_tendsto hF hp hL hR (k i).val)
  have hf : ∀ᶠ l in atTop, ∀ n : s, ∀ i, freqIndex n.val i < L l i :=
    eventually_all.mpr fun n => eventually_all.mpr fun i => hm.eventually (eventually_gt_atTop _)
  refine ⟨C1, hC1_nn, ?_⟩
  filter_upwards [hs'.eventually_const_lt he, hf, hfc_bd, hcut_ev, hproj_ev,
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hm.eventually (eventually_gt_atTop 0),
    hv.eventually (eventually_ge_atTop (2 * p)), hn.eventually (eventually_gt_atTop 0)]
    with l h1 h2 hfc hcut hproj ht1 h3 h4 h5
  let _ : Nonempty (Rect (L l)) := ⟨fun i => ⟨0, h3⟩⟩
  obtain ⟨u, hu, hb, hz⟩ := choose_rot (L l) (fun _ => h3) hs h2
  let fEmb := embedModes s (L l) h2
  let Fk := fun k : Fin p → s => fEmb ∘ k
  let v : (Fin p → s) → HSec (rectBox (L l)) p → ℝ := fun k => spinTrial u (Fk k)
  have hn' : 0 < V (rectBox (L l)) := (Fintype.card_pos (α := Rect (L l))).trans_eq (card_X (rectBox (L l)))
  choose w hw herr he_w using fun k => project_spin h4 hn' u (Fk k) (fun i => (hz (k i)).1)
    (show 0 ≤ sizeC s by unfold sizeC; positivity) hb
  let a : (Fin p → s) → ℝ := fun k => ∑ i : Fin p, β l * dBoxEig (L l) (fEmb (k i))
  let wf : (Fin p → s) → Config (rectBox (L l)) → ℝ := fun k => extendSector (w k)
  let c : (Fin p → s) → ℝ := fun k => form (rectBox (L l)) (deficitWall (rectBox (L l))) (β l) 0 (wf k) / mass (wf k)
  have hd_pos : 0 < Real.sqrt (β l / N l) := Real.sqrt_pos.mpr (div_pos (hp l) h5)
  have hd_le1 : Real.sqrt (β l / N l) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1.le
  have hwf_mass : ∀ k, symWeight k / 2 ≤ mass (wf k) := fun k => by
    rw [ext_mass]
    have hbb : ∀ i x, |u i x| ≤ Real.sqrt (sizeC s / (Fintype.card (Rect (L l)) : ℝ)) := by
      rw [show Fintype.card (Rect (L l)) = V (rectBox (L l)) from card_X (rectBox (L l))]; exact hb
    have hh := spinTrial_mass u hu (sizeC s) (by unfold sizeC; positivity) hbb (Fk k)
    rw [show symWeight (Fk k) = symWeight k from symWeight_map fEmb k,
      show Fintype.card (Rect (L l)) = V (rectBox (L l)) from card_X (rectBox (L l))] at hh
    change _ ≤ mass (v k) at hh
    have hpn : mass (w k) + mass (v k - w k) = mass (v k) := proj_norm (hw k)
    have hq : mass (v k - w k) ≤ projConst p (sizeC s) / V (rectBox (L l)) := herr k
    rw [cutLoss, add_div] at *
    linarith only [hh, hpn, hq, hcut k]
  have hwf_en : ∀ k, form (rectBox (L l)) (deficitWall (rectBox (L l))) (β l) 0 (wf k) ≤
      ((1 + Real.sqrt (β l / N l)) * a k * symWeight k +
        (1 + 1 / Real.sqrt (β l / N l)) * (3 * (p : ℝ)) * projConst p (sizeC s) * (β l / N l)) := by
    intro k
    have he0 : hardCoreForm (rectLap true (L l)) (v k) ≤
        (∑ i, dBoxEig (L l) (fEmb (k i))) * symWeight k := by
      apply (restrictSym_energy _ (rectLap_wall_nonneg true (L l)) (rectLap_symm true (L l))
        (rectLap_offdiag true (L l)) _ (symTrial_symm u (Fk k))).trans
      erw [sym_energy u hu (Matrix.of (rectLap true (L l))) (rectLap_symm true (L l)) (Fk k),
        show symWeight (Fk k) = symWeight k from symWeight_map fEmb k]
      exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => (hz (k i)).2) (symWeight_nonneg _)
    rw [ext_form]
    erw [← rect_boundary_eq (L l), ← hardCoreForm_rect true (L l) p (w k)]
    have hwb := mul_le_mul_of_nonneg_left (wall_bound (v k) (w k) hd_pos (he_w k)) (hp l).le
    have hq := mul_le_mul_of_nonneg_left (herr k)
      (show 0 ≤ (1 + 1 / Real.sqrt (β l / N l)) * (3 * (p : ℝ)) by positivity)
    change (1 + 1 / Real.sqrt (β l / N l)) * (3 * (p : ℝ)) * mass (v k - w k) ≤ _ at hq
    have h1 := mul_le_mul_of_nonneg_left he0 (show 0 ≤ 1 + Real.sqrt (β l / N l) by positivity)
    have hsum12 : (1 + Real.sqrt (β l / N l)) * hardCoreForm (rectLap true (L l)) (v k) +
        (1 + 1 / Real.sqrt (β l / N l)) * (3 * (p : ℝ)) * mass (v k - w k) ≤
        (1 + Real.sqrt (β l / N l)) * ((∑ i, dBoxEig (L l) (fEmb (k i))) * symWeight k) +
        (1 + 1 / Real.sqrt (β l / N l)) * (3 * (p : ℝ)) * (projConst p (sizeC s) / V (rectBox (L l))) := by
      linarith only [h1, hq]
    have h2 := mul_le_mul_of_nonneg_left hsum12 (hp l).le
    have ha_eq : β l * (∑ i, dBoxEig (L l) (fEmb (k i))) = a k := by dsimp [a]; rw [Finset.mul_sum]
    refine hwb.trans (h2.trans_eq ?_)
    dsimp [N]; rw [← ha_eq]; ring
  have hwf_pos : ∀ k, 0 < mass (wf k) := fun k => lt_of_lt_of_le (half_pos (symWeight_pos k)) (hwf_mass k)
  refine ⟨Fin p → s, inferInstance, wf, c,
    fun k => top_ext (w k) (hw k).1, ?_, ?_, ?_, ?_⟩
  · intro z
    have hpf := proj_frame h4 v w hw (fun z0 => by
      change (∑ k, (∑ A, spinTrial u (Fk k) A * z0 A) ^ 2) ≤ ∑ A, z0 A * z0 A
      erw [← spinTrial_frame u hu z0]
      have hinj : Function.Injective Fk := fun _ _ h => funext fun i => fEmb.injective (congrFun h i)
      rw [← Finset.sum_image hinj.injOn (s := Finset.univ) (f := fun k => (∑ A, spinTrial u k A * z0 A) ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
      (fun A : HSec (rectBox (L l)) p => z A.val)
    have hmass_le : mass (fun A : HSec (rectBox (L l)) p => z A.val) ≤ mass z := by
      unfold mass dotProduct
      have heq_sub : ∑ A : HSec (rectBox (L l)) p, z A.val * z A.val =
          ∑ A ∈ Finset.univ.filter (fun A : Config (rectBox (L l)) => A.card = p), z A * z A :=
        Finset.sum_bij (fun A _ => A.val)
          (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.property⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [heq_sub]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun A _ _ => mul_self_nonneg (z A))
    calc ∑ k, dotProduct z (wf k) ^ 2
        = ∑ k, dotProduct (w k) (fun A : HSec (rectBox (L l)) p => z A.val) ^ 2 :=
          Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) <| by
            unfold dotProduct wf extendSector
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config (rectBox (L l)) => A.card = p))
              (fun A _ hna => by
                have hc : A.card ≠ p := fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                simp [hc])]
            exact (Finset.sum_bij (fun A _ => A.val)
              (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.property⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
              (fun A _ => by simp [A.property, mul_comm])).symm
      _ ≤ mass (fun A : HSec (rectBox (L l)) p => z A.val) := hpf
      _ ≤ mass z := hmass_le
  · intro k
    constructor
    · refine div_nonneg ?_ (hwf_pos k).le
      rw [ext_form]
      refine mul_nonneg (hp l).le (add_nonneg (quad_HMat_nonneg (w k)) ?_)
      refine Finset.sum_nonneg fun A _ => mul_nonneg ?_ (sq_nonneg _)
      rw [← rect_boundary_eq (L l)]
      exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => by
        unfold endPenalty; split_ifs <;> norm_num
    · rw [div_le_iff₀ (hwf_pos k)]
      have ha_le : a k ≤ C0 := by
        calc a k = ∑ i : Fin p, finiteCost (L l) (β l) (k i).val :=
              Finset.sum_congr rfl fun i _ => (finiteCost_embed s (L l) h2 (β l) (k i)).symm
          _ ≤ ∑ i : Fin p, (modeCost F (k i).val + 1) := Finset.sum_le_sum fun i _ => hfc (k i)
          _ ≤ ∑ _i : Fin p, ∑ n : s, (modeCost F n.val + 1) :=
              Finset.sum_le_sum fun i _ =>
                Finset.single_le_sum (f := fun n : s => modeCost F n.val + 1) (fun n _ => by
                  have : 0 ≤ modeCost F n.val := by unfold modeCost spacing waveSq; positivity
                  linarith only [this]) (Finset.mem_univ (k i))
          _ = C0 := by simp [C0]
      have ha_nn : 0 ≤ a k := Finset.sum_nonneg fun i _ => mul_nonneg (hp l).le (dBoxEig_nonneg _ _)
      have hbd := hwf_en k
      have hm_lo := hwf_mass k
      have hpr := hproj k
      have hsw := (symWeight_pos k).le
      have hC1_eq : C1 = 4 * C0 + 4 := rfl
      rw [hC1_eq]
      have h1_le : (1 + Real.sqrt (β l / N l)) * a k ≤ 2 * C0 := by
        nlinarith only [ha_le, ha_nn, hd_le1]
      have h1_mul : (1 + Real.sqrt (β l / N l)) * a k * symWeight k ≤ 2 * C0 * symWeight k :=
        mul_le_mul_of_nonneg_right h1_le hsw
      have h2_mul : (4 * C0 + 4) * (symWeight k / 2) ≤ (4 * C0 + 4) * mass (wf k) :=
        mul_le_mul_of_nonneg_left hm_lo (by linarith only [hC0_nn])
      linarith only [hbd, h1_mul, hpr, h2_mul, hsw]
  · intro k; exact (div_mul_cancel₀ _ (hwf_pos k).ne').ge
  · refine h1.le.trans (Finset.sum_le_sum fun k _ => ?_)
    have ha_eq : ∑ i, finiteCost (L l) (β l) (k i).val = a k :=
      Finset.sum_congr rfl fun i _ => finiteCost_embed s (L l) h2 (β l) (k i)
    rw [ha_eq]
    have htan : (1 + a k - c k) * Real.exp (-a k) ≤ Real.exp (-c k) := by
      have := Real.add_one_le_exp (a k - c k)
      have := mul_le_mul_of_nonneg_right this (Real.exp_pos (-a k)).le
      have he : Real.exp (a k - c k) * Real.exp (-a k) = Real.exp (-c k) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith only [this, he]
    have hmul := mul_le_mul_of_nonneg_left htan (hwf_pos k).le
    have hf_eq : mass (wf k) * (1 + a k - c k) =
        (1 + a k) * mass (wf k) - form (rectBox (L l)) (deficitWall (rectBox (L l))) (β l) 0 (wf k) := by
      dsimp [c]; field_simp [(hwf_pos k).ne']
    have hcut_m : symWeight k - cutLoss p (sizeC s) / N l ≤ mass (wf k) := by
      rw [ext_mass]
      have hbb : ∀ i x, |u i x| ≤ Real.sqrt (sizeC s / (Fintype.card (Rect (L l)) : ℝ)) := by
        rw [show Fintype.card (Rect (L l)) = V (rectBox (L l)) from card_X (rectBox (L l))]; exact hb
      have hh := spinTrial_mass u hu (sizeC s) (by unfold sizeC; positivity) hbb (Fk k)
      rw [show symWeight (Fk k) = symWeight k from symWeight_map fEmb k,
        show Fintype.card (Rect (L l)) = V (rectBox (L l)) from card_X (rectBox (L l))] at hh
      change _ ≤ mass (v k) at hh
      have hpn : mass (w k) + mass (v k - w k) = mass (v k) := proj_norm (hw k)
      have hq : mass (v k - w k) ≤ projConst p (sizeC s) / V (rectBox (L l)) := herr k
      rw [cutLoss, add_div]; linarith only [hh, hpn, hq]
    have ha_nn : 0 ≤ a k := Finset.sum_nonneg fun i _ => mul_nonneg (hp l).le (dBoxEig_nonneg _ _)
    have hcr_le : credit p (sizeC s) (Real.sqrt (β l / N l)) (β l) (N l) (a k) (symWeight k) ≤
        ((1 + a k) * mass (wf k) - form (rectBox (L l)) (deficitWall (rectBox (L l))) (β l) 0 (wf k)) * Real.exp (-a k) := by
      unfold credit
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h1' := mul_le_mul_of_nonneg_left hcut_m (show 0 ≤ 1 + a k by linarith)
      linarith only [h1', hwf_en k]
    have heq_f : ((1 + a k) * mass (wf k) -
        form (rectBox (L l)) (deficitWall (rectBox (L l))) (β l) 0 (wf k)) * Real.exp (-a k) =
        mass (wf k) * ((1 + a k - c k) * Real.exp (-a k)) := by
      rw [← mul_assoc, hf_eq]
    rw [heq_f] at hcr_le
    exact hcr_le.trans hmul

end LowerA1

end FerroHelix
