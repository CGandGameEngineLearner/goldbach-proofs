import Mathlib
import Conjectures.EdgePublic.TothJointBridgesEndPieces.LayeredNetwork
import Conjectures.EdgePublic.TothJointBridgesEndPieces.DiscreteHeat
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MultiClockBase

/-!
# Section 16.3 Multi-Path & Intermediate-Slice Clock Discretization Transfer Theorems

Exports the three upper-bound continuous-to-discrete coupling theorems:
- `exists_D4_coupling`: multi-path entropy tail `(D4)` on arbitrary `A ⊆ T ⊂ ℤ^d`.
- `exists_D5_seam_coupling`: extra pins `F` disjoint from `T` at seam `t = 0`.
- `exists_D5_inter_coupling`: extra pins `F` at any intermediate slice `t ∈ [h, β - h]`.
-/

namespace TothJBE

open scoped Classical

noncomputable section

/-- Helper: truncate a monotone `ℕ`-union of sets to `≤ K₀` with measure loss `≤ ε / 4`. -/
private lemma exists_truncation_K0 {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (hmono : Monotone E) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ (μ (⋃ k : ℕ, E k)).toReal ≤ (μ (E K₀)).toReal + ε / 4 := by
  have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmono
  have htendR : Filter.Tendsto (fun k => (μ (E k)).toReal) Filter.atTop (nhds (μ (⋃ k : ℕ, E k)).toReal) :=
    (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top μ _)).tendsto.comp htend
  rw [Metric.tendsto_atTop] at htendR
  obtain ⟨K, hK⟩ := htendR (ε / 4) (by positivity)
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  have h := hK (max 1 K) (le_max_right _ _)
  rw [Real.dist_eq, abs_lt] at h; linarith

/-- Helper: bound radius of a finite set `S ⊂ ℤ^d`. -/
private lemma exists_cubeZ_superset {d : ℕ} (S : Finset (Fin d → ℤ)) :
    ∃ R : ℕ, ∀ x ∈ S, x ∈ cubeZ (0 : Fin d → ℤ) R := by
  refine ⟨S.sup (fun x => Finset.univ.sup (fun j => (x j).natAbs)), fun x hx => ?_⟩
  rw [mem_cubeZ_zero_iff]; intro j
  have h1 : (x j).natAbs ≤ Finset.univ.sup (fun i => (x i).natAbs) :=
    Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ j)
  have h2 : Finset.univ.sup (fun i => (x i).natAbs) ≤ S.sup (fun y => Finset.univ.sup (fun i => (y i).natAbs)) :=
    Finset.le_sup (f := fun y => Finset.univ.sup (fun i => (y i).natAbs)) hx
  have h3 := h1.trans h2
  have hle1 := Int.le_natAbs (a := x j)
  have hle2 : -(x j) ≤ ((x j).natAbs : ℤ) := by
    simpa [Int.natAbs_neg] using Int.le_natAbs (a := -(x j))
  exact ⟨by omega, by omega⟩

/-- Upper-bound clock coupling for `(D4)` (multi-path entropy tail). -/
theorem exists_D4_coupling {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (T A : Finset (Fin d → ℤ)) (hAT : A ⊆ T) (N_ent : ℕ)
    {ε q_max : ℝ} (hε : 0 < ε) (hq_max0 : 0 < q_max) (hq_max1 : q_max < 1) :
    let orbit := fun ω n (x : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) n x
    let hit := fun ω (T : Finset (Fin d → ℤ)) x y (j : ℕ) =>
      0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
    let good := fun ω (j : (Fin d → ℤ) → ℕ) => ∀ x ∈ A, ∃ y ∈ T, hit ω T x y (j x)
    ∃ (q L_coup : ℝ), 0 < q ∧ q ≤ q_max ∧ 100 ≤ L_coup ∧
      ∀ {L : ℕ} [NeZero L] (hL : Even L), L_coup ≤ (L : ℝ) →
        let T₀ : Finset (Tor d L) := T.image (redT (L := L))
        let A₀ : Finset (Tor d L) := A.image (redT (L := L))
        T₀.card = T.card ∧ A₀.card = A.card ∧ A₀ ⊆ T₀ ∧
        ∃ N_coup : ℝ, 1 ≤ N_coup ∧
          ∀ {N : ℕ} (hN : 0 < N), N_coup ≤ (N : ℝ) →
            let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
            let P := softPins d L N ∪ testPins s₀ T₀
            (μ {ω | ∃ j, good ω j ∧ N_ent < ∑ x ∈ A, j x}).toReal ≤
              cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
                (∀ a ∈ A₀, nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀) ∧
                N_ent * (numLayers d N + 1) < ∑ a ∈ A₀, hitStep hL hd hN P ω (Sum.inl (s₀, a))) + ε := by
  intro orbit hit good
  let E_all : Set Ω := {ω | ∃ j, good ω j ∧ N_ent < ∑ x ∈ A, j x}
  let E_K : ℕ → Set Ω := fun K => {ω | ∃ j, good ω j ∧ N_ent < ∑ x ∈ A, j x ∧ ∑ x ∈ A, j x ≤ K}
  have hE_eq : E_all = ⋃ K : ℕ, E_K K := by
    ext ω; simp only [E_all, E_K, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hg, hgt⟩; exact ⟨∑ x ∈ A, j x, j, hg, hgt, le_rfl⟩
    · rintro ⟨_, j, hg, hgt, _⟩; exact ⟨j, hg, hgt⟩
  have hE_mono : Monotone E_K := fun _ _ hle _ ⟨j, hg, hgt, hsum⟩ => ⟨j, hg, hgt, hsum.trans hle⟩
  obtain ⟨K₀, _, hK0_trunc⟩ := exists_truncation_K0 μ E_K hE_mono hε
  obtain ⟨R_init, hR_init⟩ := exists_cubeZ_superset T
  obtain ⟨q, L_coup, R_box, hq0, hq_max, hK0q, hR_le, hL_ge, hbase⟩ :=
    exists_multi_coupling_base hd hβ Ω μ bells hbells_ran hcount_m hcount_law π hπdef
      K₀ R_init le_rfl hβ.le hε hq_max0 hq_max1
  have hq1 : q < 1 := lt_of_le_of_lt hq_max hq_max1
  refine ⟨q, L_coup, hq0, hq_max, (le_max_left _ _).trans hL_ge, ?_⟩
  intro L _ hL hL_big T₀ A₀
  have hRL_box : 2 * R_box < L := by
    have h1 : ((2 * (R_box + 3) : ℕ) : ℝ) ≤ (L : ℝ) := ((le_max_right _ _).trans hL_ge).trans hL_big
    have h2 : 2 * (R_box + 3) ≤ L := by exact_mod_cast h1
    omega
  have hT_box : ∀ x ∈ T, x ∈ cubeZ (0 : Fin d → ℤ) R_box := fun x hx => by
    have h := mem_cubeZ_zero_iff.mp (hR_init x hx); rw [mem_cubeZ_zero_iff]; intro j; have := h j; omega
  have hinjT : Set.InjOn (redT (L := L)) (T : Set (Fin d → ℤ)) := fun x hx y hy heq =>
    redT_inj_on_cubeZ hRL_box (hT_box x hx) (hT_box y hy) heq
  have hTcard : T₀.card = T.card := Finset.card_image_of_injOn hinjT
  have hAcard : A₀.card = A.card := Finset.card_image_of_injOn (hinjT.mono (Finset.coe_subset.mpr hAT))
  have hAT0 : A₀ ⊆ T₀ := Finset.image_subset_image hAT
  obtain ⟨N_coup, hNc1, hN_all⟩ := hbase hL hL_big
  refine ⟨hTcard, hAcard, hAT0, N_coup, hNc1, ?_⟩
  intro N hN hN_big s₀ P
  obtain ⟨hdisc_all, BadAll, hBad_prob, hgood_all⟩ := hN_all hN hN_big
  let sliceA : EdgeSw d L N hd → ℝ := fun e => (roundOf e.1.1 : ℝ) * (β / (N : ℝ))
  let sliceB : EdgeSw d L N hd → ℝ := fun e => ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))
  let disc : Ω → EdgeCfg d L N hd := fun ω e =>
    decide (0 < ((bells (edgeOfSw e) ω).filter (fun u => sliceA e < u ∧ u ≤ sliceB e)).card)
  let E_disc : EdgeCfg d L N hd → Prop := fun ωe =>
    ∃ j' : Tor d L → ℕ,
      (∀ a ∈ A₀, 0 < j' a ∧ ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j' a]) a ∈ T₀ ∧
        ∀ k : ℕ, 0 < k → k < j' a → ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k]) a ∉ T₀) ∧
      N_ent < ∑ a ∈ A₀, j' a ∧ ∑ a ∈ A₀, j' a ≤ K₀
  have hsub_set : E_K K₀ ⊆ {ω | E_disc (disc ω)} ∪ BadAll := by
    intro ω hω
    by_cases hbad : ω ∈ BadAll
    · exact Or.inr hbad
    · left
      obtain ⟨j, hgj, hNgt, hKle⟩ := hω
      have horb := (hgood_all ω hbad).1
      let j' : Tor d L → ℕ := fun a =>
        if h : ∃ x ∈ A, redT (L := L) x = a then j (Classical.choose h) else 0
      have hj'_eq : ∀ x ∈ A, j' (redT (L := L) x) = j x := by
        intro x hx
        have hex : ∃ y ∈ A, redT (L := L) y = redT (L := L) x := ⟨x, hx, rfl⟩
        simp only [j', hex, dite_true]
        have hch := Classical.choose_spec hex
        have heq : Classical.choose hex = x := hinjT (hAT hch.1) (hAT hx) hch.2
        rw [heq]
      have hsum_j' : ∑ a ∈ A₀, j' a = ∑ x ∈ A, j x := by
        dsimp only [A₀]
        rw [Finset.sum_image (fun x hx y hy h => hinjT (hAT hx) (hAT hy) h)]
        exact Finset.sum_congr rfl (fun x hx => hj'_eq x hx)
      refine ⟨j', ?_, hsum_j'.symm ▸ hNgt, hsum_j'.symm ▸ hKle⟩
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨x, hxA, rfl⟩
      obtain ⟨y, hyT, hjpos, horb_y, hno_T⟩ := hgj x hxA
      have hjk : j x ≤ K₀ := (Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) hxA).trans hKle
      rw [hj'_eq x hxA]
      refine ⟨hjpos, ?_, ?_⟩
      · have h1 := (horb x (hR_init x (hAT hxA)) (j x) hjk).2
        dsimp only at h1; dsimp only [orbit] at horb_y
        rw [← h1, horb_y]; exact Finset.mem_image.mpr ⟨y, hyT, rfl⟩
      · intro k hk0 hkj hmemT0
        rcases Finset.mem_image.mp hmemT0 with ⟨z, hzT, hz_eq⟩
        have h1 := horb x (hR_init x (hAT hxA)) k (by omega)
        have hred_eq : redT (L := L) z = redT (L := L) (orbit ω k x) := hz_eq.trans h1.2.symm
        have hzx : z = orbit ω k x := redT_inj_on_cubeZ hRL_box (hT_box z hzT) h1.1 hred_eq
        exact hno_T k hk0 hkj (hzx ▸ hzT)
  -- Measure union bound + exact `disc` law + soft-pin product transfer:
  have hmeas_E : (μ (E_K K₀)).toReal ≤ (μ {ω | E_disc (disc ω)}).toReal + ε / 2 := by
    have hmu := (MeasureTheory.measure_mono (μ := μ) hsub_set).trans (MeasureTheory.measure_union_le (μ := μ) _ _)
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨MeasureTheory.measure_ne_top μ _, MeasureTheory.measure_ne_top μ _⟩) hmu
    rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_ne_top μ _)] at hto
    linarith only [hto, hBad_prob]
  have hdisc_sum : (μ {ω | E_disc (disc ω)}).toReal =
      ∑ ωe : EdgeCfg d L N hd, if E_disc ωe then edgeMass β ωe else 0 := by
    have heq : {ω | E_disc (disc ω)} = ⋃ ωe ∈ Finset.univ.filter E_disc, {ω | disc ω = ωe} := by
      ext ω; simp [Finset.mem_filter]
    rw [heq, MeasureTheory.measure_biUnion_finset
      (fun a _ b _ hne => Set.disjoint_left.mpr (fun ω (h1 : disc ω = a) (h2 : disc ω = b) => hne (h1.symm.trans h2)))
      (fun ωe _ => (hdisc_all ωe).2),
      ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top μ _)]
    rw [← Finset.sum_filter]
    exact Finset.sum_congr rfl (fun ωe _ => (hdisc_all ωe).1)
  have hsoft_trans := edgeProb_le_cfgProb_add hβ hN hq0.le hq1.le K₀ E_disc
    (fun ω => (∀ a ∈ A₀, nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀) ∧
      N_ent * (numLayers d N + 1) < ∑ a ∈ A₀, hitStep hL hd hN P ω (Sum.inl (s₀, a)))
    (fun ωe ⟨j', hj', hNgt, hKle⟩ => by
      let S_vis : Finset (Tor d L) :=
        A₀.biUnion (fun a => (Finset.Icc 1 (j' a)).image (fun k => ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k]) a))
      have hScard : S_vis.card ≤ K₀ := by
        calc S_vis.card ≤ ∑ a ∈ A₀, ((Finset.Icc 1 (j' a)).image (fun k => ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k]) a)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ a ∈ A₀, (Finset.Icc 1 (j' a)).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
          _ = ∑ a ∈ A₀, j' a := Finset.sum_congr rfl (fun a _ => by simp)
          _ ≤ K₀ := hKle
      refine ⟨S_vis, hScard, fun ωs hωs => ?_⟩
      let ω := mkSwCfg ωe ωs
      let S := numLayers d N
      have hhit_a : ∀ a ∈ A₀,
          hitStep hL hd hN P ω (Sum.inl (s₀, a)) = j' a * (S + 1) ∧
          nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀ := by
        intro a ha
        obtain ⟨hjpos, hreach, hno_T⟩ := hj' a ha
        have hper := netPerm_periods_of_soft_false hL hd hN ωe ωs a (j' a)
          (fun k hk1 hkj => hωs _ (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkj⟩, rfl⟩⟩))
        have haP : (Sum.inl (s₀, a) : VNet d L N) ∈ P := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, hAT0 ha, rfl⟩)
        have hspec := hitStep_spec hL hd hN P ω haP
        have hstep_eq : hitStep hL hd hN P ω (Sum.inl (s₀, a)) = j' a * (S + 1) := by
          apply le_antisymm
          · exact hspec.2.2.2 (j' a * (S + 1)) (by positivity)
              (hper.1.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hreach, rfl⟩))
          · by_contra hlt; push Not at hlt
            have hnot_soft := hper.2 _ hspec.1 hlt.le
            have hmemT : ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[hitStep hL hd hN P ω (Sum.inl (s₀, a))]) (Sum.inl (s₀, a)) ∈ testPins s₀ T₀ := by
              rcases Finset.mem_union.mp hspec.2.2.1 with hs | ht
              · exact False.elim (hnot_soft hs)
              · exact ht
            rcases Finset.mem_image.mp hmemT with ⟨z, hzT, hz_eq⟩
            set m' := hitStep hL hd hN P ω (Sum.inl (s₀, a))
            let q' := m' / (S + 1); let r' := m' % (S + 1)
            have hm_eq : m' = r' + q' * (S + 1) := by
              have := Nat.div_add_mod m' (S + 1); dsimp only [q', r']; nlinarith only [this]
            have hq_lt : q' < j' a := Nat.div_lt_of_lt_mul (by nlinarith only [hlt])
            have hper_q := netPerm_periods_of_soft_false hL hd hN ωe ωs a q'
              (fun k hk1 hkq => hωs _ (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩, rfl⟩⟩))
            have hm_pos : 0 < m' := hspec.1
            rw [hm_eq, Function.iterate_add_apply, hper_q.1] at hz_eq
            have hr_lt : r' < S + 1 := Nat.mod_lt m' (by omega)
            by_cases hrS : r' < S
            · rw [netPerm_iterate_inl hL hd hN ω 0 r' (by omega)] at hz_eq
              injection hz_eq with h'
              have hr0 : r' = 0 := by simpa [s₀] using (congrArg Fin.val (Prod.mk.inj h').1).symm
              have hz_eq2 : ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[q']) a = z := by
                have h2 := (Prod.mk.inj h').2
                have hseg0 : segPerm hL hd ω 0 r' (by omega) (((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[q']) a) =
                    ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[q']) a := by
                  generalize_proofs hp; revert hp; rw [hr0]; intro _; simp [segPerm]
                rw [hseg0] at h2; exact h2.symm
              have hq_pos : 0 < q' := by
                by_contra hq0; have hq0' : q' = 0 := Nat.eq_zero_of_not_pos hq0
                rw [hq0', hr0] at hm_eq; simp at hm_eq; omega
              exact hno_T q' hq_pos hq_lt (hz_eq2.symm ▸ hzT)
            · have hr_eq : r' = S := by omega
              rw [hr_eq, netPerm_period_from_zero] at hz_eq; exact Sum.inl_ne_inr hz_eq
        refine ⟨hstep_eq, ?_⟩
        unfold nextPinV; rw [hstep_eq, hper.1]
        exact Finset.mem_image.mpr ⟨_, hreach, rfl⟩
      refine ⟨fun a ha => (hhit_a a ha).2, ?_⟩
      have hsum_step : ∑ a ∈ A₀, hitStep hL hd hN P ω (Sum.inl (s₀, a)) = (∑ a ∈ A₀, j' a) * (S + 1) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun a ha => (hhit_a a ha).1)
      rw [hsum_step]; exact Nat.mul_lt_mul_of_pos_right hNgt (Nat.succ_pos S))
  change (μ E_all).toReal ≤ _
  rw [hE_eq]
  linarith only [hK0_trunc, hmeas_E, hdisc_sum, hsoft_trans, hK0q]

/-- Upper-bound clock coupling for `(D5)` at seam `t = 0` (`Disjoint F T`). -/
theorem exists_D5_seam_coupling {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (T A F : Finset (Fin d → ℤ)) (hAT : A ⊆ T) (hdisj : Disjoint F T)
    {ε q_max : ℝ} (hε : 0 < ε) (hq_max0 : 0 < q_max) (hq_max1 : q_max < 1) :
    let orbit := fun ω n (x : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) n x
    let hit := fun ω (T : Finset (Fin d → ℤ)) x y (j : ℕ) =>
      0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
    let good := fun ω (j : (Fin d → ℤ) → ℕ) => ∀ x ∈ A, ∃ y ∈ T, hit ω T x y (j x)
    ∃ (q L_coup : ℝ), 0 < q ∧ q ≤ q_max ∧ 100 ≤ L_coup ∧
      ∀ {L : ℕ} [NeZero L] (hL : Even L), L_coup ≤ (L : ℝ) →
        let T₀ : Finset (Tor d L) := T.image (redT (L := L))
        let A₀ : Finset (Tor d L) := A.image (redT (L := L))
        let F₀ : Finset (Tor d L) := F.image (redT (L := L))
        T₀.card = T.card ∧ A₀.card = A.card ∧ F₀.card = F.card ∧ A₀ ⊆ T₀ ∧ Disjoint F₀ T₀ ∧
        ∃ N_coup : ℝ, 1 ≤ N_coup ∧
          ∀ {N : ℕ} (hN : 0 < N), N_coup ≤ (N : ℝ) →
            let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
            let P := softPins d L N ∪ testPins s₀ (T₀ ∪ F₀)
            (μ {ω | ∃ j, good ω j ∧
              ∀ z ∈ F, ∃ x ∈ A, ∃ n : ℕ, n < j x ∧ π 0 ω (orbit ω n x) = z}).toReal ≤
              cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
                ∀ v ∈ testPins s₀ (A₀ ∪ F₀), nextPinV hL hd hN P ω v ∈ testPins s₀ (T₀ ∪ F₀)) + ε := by
  intro orbit hit good
  let E_all : Set Ω := {ω | ∃ j, good ω j ∧ ∀ z ∈ F, ∃ x ∈ A, ∃ n : ℕ, n < j x ∧ π 0 ω (orbit ω n x) = z}
  let E_K : ℕ → Set Ω := fun K =>
    {ω | ∃ j, good ω j ∧ ∑ x ∈ A, j x ≤ K ∧ ∀ z ∈ F, ∃ x ∈ A, ∃ n : ℕ, n < j x ∧ π 0 ω (orbit ω n x) = z}
  have hE_eq : E_all = ⋃ K : ℕ, E_K K := by
    ext ω; simp only [E_all, E_K, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hg, hF⟩; exact ⟨∑ x ∈ A, j x, j, hg, le_rfl, hF⟩
    · rintro ⟨_, j, hg, _, hF⟩; exact ⟨j, hg, hF⟩
  have hE_mono : Monotone E_K := fun _ _ hle _ ⟨j, hg, hsum, hF⟩ => ⟨j, hg, hsum.trans hle, hF⟩
  obtain ⟨K₀, _, hK0_trunc⟩ := exists_truncation_K0 μ E_K hE_mono hε
  obtain ⟨R_init, hR_init⟩ := exists_cubeZ_superset (T ∪ F)
  obtain ⟨q, L_coup, R_box, hq0, hq_max, hK0q, hR_le, hL_ge, hbase⟩ :=
    exists_multi_coupling_base hd hβ Ω μ bells hbells_ran hcount_m hcount_law π hπdef
      K₀ R_init le_rfl hβ.le hε hq_max0 hq_max1
  have hq1 : q < 1 := lt_of_le_of_lt hq_max hq_max1
  refine ⟨q, L_coup, hq0, hq_max, (le_max_left _ _).trans hL_ge, ?_⟩
  intro L _ hL hL_big T₀ A₀ F₀
  have hRL_box : 2 * R_box < L := by
    have h1 : ((2 * (R_box + 3) : ℕ) : ℝ) ≤ (L : ℝ) := ((le_max_right _ _).trans hL_ge).trans hL_big
    have h2 : 2 * (R_box + 3) ≤ L := by exact_mod_cast h1
    omega
  have hTF_box : ∀ x ∈ T ∪ F, x ∈ cubeZ (0 : Fin d → ℤ) R_box := fun x hx => by
    have h := mem_cubeZ_zero_iff.mp (hR_init x hx); rw [mem_cubeZ_zero_iff]; intro j; have := h j; omega
  have hinjTF : Set.InjOn (redT (L := L)) ((T ∪ F : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) :=
    fun x hx y hy heq => redT_inj_on_cubeZ hRL_box (hTF_box x hx) (hTF_box y hy) heq
  have hTcard : T₀.card = T.card := Finset.card_image_of_injOn (hinjTF.mono (Finset.coe_subset.mpr Finset.subset_union_left))
  have hAcard : A₀.card = A.card := Finset.card_image_of_injOn (hinjTF.mono (Finset.coe_subset.mpr (hAT.trans Finset.subset_union_left)))
  have hFcard : F₀.card = F.card := Finset.card_image_of_injOn (hinjTF.mono (Finset.coe_subset.mpr Finset.subset_union_right))
  have hAT0 : A₀ ⊆ T₀ := Finset.image_subset_image hAT
  have hdisj0 : Disjoint F₀ T₀ := by
    rw [Finset.disjoint_left]; intro z hzF hzT
    rcases Finset.mem_image.mp hzF with ⟨x, hxF, rfl⟩
    rcases Finset.mem_image.mp hzT with ⟨y, hyT, heq⟩
    have hxy : y = x := hinjTF (Finset.mem_union_left _ hyT) (Finset.mem_union_right _ hxF) heq
    exact Finset.disjoint_left.mp hdisj hxF (hxy ▸ hyT)
  obtain ⟨N_coup, hNc1, hN_all⟩ := hbase hL hL_big
  refine ⟨hTcard, hAcard, hFcard, hAT0, hdisj0, N_coup, hNc1, ?_⟩
  intro N hN hN_big s₀ P
  obtain ⟨hdisc_all, BadAll, hBad_prob, hgood_all⟩ := hN_all hN hN_big
  let sliceA : EdgeSw d L N hd → ℝ := fun e => (roundOf e.1.1 : ℝ) * (β / (N : ℝ))
  let sliceB : EdgeSw d L N hd → ℝ := fun e => ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))
  let disc : Ω → EdgeCfg d L N hd := fun ω e =>
    decide (0 < ((bells (edgeOfSw e) ω).filter (fun u => sliceA e < u ∧ u ≤ sliceB e)).card)
  let E_disc : EdgeCfg d L N hd → Prop := fun ωe =>
    ∃ j' : Tor d L → ℕ,
      (∀ a ∈ A₀, 0 < j' a ∧ ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j' a]) a ∈ T₀) ∧
      ∑ a ∈ A₀, j' a ≤ K₀ ∧
      ∀ z ∈ F₀, ∃ a ∈ A₀, ∃ n : ℕ, n < j' a ∧ ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[n]) a = z
  have hsub_set : E_K K₀ ⊆ {ω | E_disc (disc ω)} ∪ BadAll := by
    intro ω hω
    by_cases hbad : ω ∈ BadAll
    · exact Or.inr hbad
    · left
      obtain ⟨j, hgj, hKle, hF⟩ := hω
      have horb := (hgood_all ω hbad).1
      have hπ0 := (hgood_all ω hbad).2.1 rfl
      let j' : Tor d L → ℕ := fun a =>
        if h : ∃ x ∈ A, redT (L := L) x = a then j (Classical.choose h) else 0
      have hj'_eq : ∀ x ∈ A, j' (redT (L := L) x) = j x := by
        intro x hx
        have hex : ∃ y ∈ A, redT (L := L) y = redT (L := L) x := ⟨x, hx, rfl⟩
        simp only [j', hex, dite_true]
        have hch := Classical.choose_spec hex
        rw [hinjTF (Finset.mem_union_left _ (hAT hch.1)) (Finset.mem_union_left _ (hAT hx)) hch.2]
      have hsum_j' : ∑ a ∈ A₀, j' a = ∑ x ∈ A, j x := by
        dsimp only [A₀]
        rw [Finset.sum_image (fun x hx y hy h => hinjTF (Finset.mem_union_left _ (hAT hx)) (Finset.mem_union_left _ (hAT hy)) h)]
        exact Finset.sum_congr rfl (fun x hx => hj'_eq x hx)
      refine ⟨j', ?_, hsum_j'.symm ▸ hKle, ?_⟩
      · intro a ha; rcases Finset.mem_image.mp ha with ⟨x, hxA, rfl⟩
        obtain ⟨y, hyT, hjpos, horb_y, _⟩ := hgj x hxA
        have hjk : j x ≤ K₀ := (Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) hxA).trans hKle
        rw [hj'_eq x hxA]
        refine ⟨hjpos, ?_⟩
        have h1 := (horb x (hR_init x (Finset.mem_union_left _ (hAT hxA))) (j x) hjk).2
        dsimp only at h1; dsimp only [orbit] at horb_y
        rw [← h1, horb_y]; exact Finset.mem_image.mpr ⟨y, hyT, rfl⟩
      · intro z₀ hz₀; rcases Finset.mem_image.mp hz₀ with ⟨z, hzF, rfl⟩
        obtain ⟨x, hxA, n, hnj, hπeq⟩ := hF z hzF
        rw [hπ0] at hπeq
        have hjk : j x ≤ K₀ := (Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) hxA).trans hKle
        refine ⟨redT (L := L) x, Finset.mem_image.mpr ⟨x, hxA, rfl⟩, n, by rwa [hj'_eq x hxA], ?_⟩
        have h1 := (horb x (hR_init x (Finset.mem_union_left _ (hAT hxA))) n (by omega)).2
        dsimp only at h1; dsimp only [orbit] at hπeq
        rw [← h1, hπeq]
  have hmeas_E : (μ (E_K K₀)).toReal ≤ (μ {ω | E_disc (disc ω)}).toReal + ε / 2 := by
    have hmu := (MeasureTheory.measure_mono (μ := μ) hsub_set).trans (MeasureTheory.measure_union_le (μ := μ) _ _)
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨MeasureTheory.measure_ne_top μ _, MeasureTheory.measure_ne_top μ _⟩) hmu
    rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_ne_top μ _)] at hto
    linarith only [hto, hBad_prob]
  have hdisc_sum : (μ {ω | E_disc (disc ω)}).toReal =
      ∑ ωe : EdgeCfg d L N hd, if E_disc ωe then edgeMass β ωe else 0 := by
    have heq : {ω | E_disc (disc ω)} = ⋃ ωe ∈ Finset.univ.filter E_disc, {ω | disc ω = ωe} := by
      ext ω; simp [Finset.mem_filter]
    rw [heq, MeasureTheory.measure_biUnion_finset
      (fun a _ b _ hne => Set.disjoint_left.mpr (fun ω (h1 : disc ω = a) (h2 : disc ω = b) => hne (h1.symm.trans h2)))
      (fun ωe _ => (hdisc_all ωe).2),
      ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top μ _)]
    rw [← Finset.sum_filter]
    exact Finset.sum_congr rfl (fun ωe _ => (hdisc_all ωe).1)
  have hsoft_trans := edgeProb_le_cfgProb_add hβ hN hq0.le hq1.le K₀ E_disc
    (fun ω => ∀ v ∈ testPins s₀ (A₀ ∪ F₀), nextPinV hL hd hN P ω v ∈ testPins s₀ (T₀ ∪ F₀))
    (fun ωe ⟨j', hj', hKle, hF'⟩ => by
      let S_vis : Finset (Tor d L) :=
        A₀.biUnion (fun a => (Finset.Icc 1 (j' a)).image (fun k => ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k]) a))
      have hScard : S_vis.card ≤ K₀ := by
        calc S_vis.card ≤ ∑ a ∈ A₀, ((Finset.Icc 1 (j' a)).image (fun k => ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k]) a)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ a ∈ A₀, (Finset.Icc 1 (j' a)).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
          _ = ∑ a ∈ A₀, j' a := Finset.sum_congr rfl (fun a _ => by simp)
          _ ≤ K₀ := hKle
      refine ⟨S_vis, hScard, fun ωs hωs v hv => ?_⟩
      rcases Finset.mem_image.mp hv with ⟨w, hwAF, rfl⟩
      have hwP : (Sum.inl (s₀, w) : VNet d L N) ∈ P :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, (Finset.union_subset_union_left hAT0) hwAF, rfl⟩)
      rcases Finset.mem_union.mp hwAF with hwA | hwF
      · obtain ⟨hjpos, hreach⟩ := hj' w hwA
        have hper := netPerm_periods_of_soft_false hL hd hN ωe ωs w (j' w)
          (fun k hk1 hkj => hωs _ (Finset.mem_biUnion.mpr ⟨w, hwA, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkj⟩, rfl⟩⟩))
        exact nextPinV_mem_of_avoid_softPins hL hd hN (mkSwCfg ωe ωs) hwP (by positivity)
          (hper.1.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_union_left _ hreach, rfl⟩) hper.2
      · obtain ⟨a, haA, n, hnj, heqw⟩ := hF' w hwF
        obtain ⟨_, hreach⟩ := hj' a haA
        have hper := netPerm_periods_of_soft_false hL hd hN ωe ωs w (j' a - n)
          (fun k hk1 hkj => by
            have heq_it : ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k]) w =
                ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k + n]) a := by
              rw [← heqw, Function.iterate_add_apply]
            rw [heq_it]
            exact hωs _ (Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_image.mpr ⟨k + n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩))
        have hreach_w : ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j' a - n]) w ∈ T₀ := by
          rw [← heqw, ← Function.iterate_add_apply, Nat.sub_add_cancel hnj.le]; exact hreach
        exact nextPinV_mem_of_avoid_softPins hL hd hN (mkSwCfg ωe ωs) hwP
          (Nat.mul_pos (by omega) (Nat.succ_pos _))
          (hper.1.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_union_left _ hreach_w, rfl⟩) hper.2)
  change (μ E_all).toReal ≤ _
  rw [hE_eq]
  linarith only [hK0_trunc, hmeas_E, hdisc_sum, hsoft_trans, hK0q]

/-- Upper-bound clock coupling for `(D5)` at intermediate slice `t ∈ [h, β - h]` (`1 ≤ h`, `2*h ≤ β`). -/
theorem exists_D5_inter_coupling {d : ℕ} (hd : 0 < d) {β h t : ℝ} (hβ : 0 < β)
    (hh1 : 1 ≤ h) (ht_lo : h ≤ t) (ht_hi : t ≤ β - h)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t', Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t')).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπdef : ∀ s : ℝ, 0 ≤ s → s ≤ β →
      μ {ω | ¬ (∀ x y, π s ω x = y ↔
        (∃ a : ℝ, a ≤ s ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ s → u ≤ a))} = 0)
    (T A F : Finset (Fin d → ℤ)) (hAT : A ⊆ T)
    {ε q_max : ℝ} (hε : 0 < ε) (hq_max0 : 0 < q_max) (hq_max1 : q_max < 1) :
    let orbit := fun ω n (x : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) n x
    let hit := fun ω (T : Finset (Fin d → ℤ)) x y (j : ℕ) =>
      0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
    let good := fun ω (j : (Fin d → ℤ) → ℕ) => ∀ x ∈ A, ∃ y ∈ T, hit ω T x y (j x)
    ∃ (q L_coup : ℝ), 0 < q ∧ q ≤ q_max ∧ 100 ≤ L_coup ∧
      ∀ {L : ℕ} [NeZero L] (hL : Even L), L_coup ≤ (L : ℝ) →
        let T₀ : Finset (Tor d L) := T.image (redT (L := L))
        let A₀ : Finset (Tor d L) := A.image (redT (L := L))
        let F₀ : Finset (Tor d L) := F.image (redT (L := L))
        T₀.card = T.card ∧ A₀.card = A.card ∧ F₀.card = F.card ∧ A₀ ⊆ T₀ ∧
        ∃ N_coup : ℝ, 1 ≤ N_coup ∧
          ∀ {N : ℕ} (hN : 0 < N), N_coup ≤ (N : ℝ) →
            let r_t : ℕ := Nat.floor (t * (N : ℝ) / β)
            2 ≤ r_t ∧ 2 ≤ N - r_t ∧
            h / 2 ≤ (r_t : ℝ) * β / (N : ℝ) ∧ h / 2 ≤ ((N - r_t : ℕ) : ℝ) * β / (N : ℝ) ∧
            ∀ (hrt_lt : r_t < N),
              let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
              let s_t : Fin (numLayers d N) := ⟨2 * d * r_t, by unfold numLayers; exact Nat.mul_lt_mul_of_pos_left hrt_lt (by positivity)⟩
              let P := softPins d L N ∪ testPins s₀ T₀ ∪ testPins s_t F₀
              (μ {ω | ∃ j, good ω j ∧
                ∀ z ∈ F, ∃ x ∈ A, ∃ n : ℕ, n < j x ∧ π t ω (orbit ω n x) = z}).toReal ≤
                cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
                  ∀ v ∈ testPins s₀ A₀ ∪ testPins s_t F₀,
                    nextPinV hL hd hN P ω v ∈ testPins s₀ T₀ ∪ testPins s_t F₀) + ε := by
  intro orbit hit good
  have hhpos : 0 < h := lt_of_lt_of_le zero_lt_one hh1
  have ht0 : 0 ≤ t := by linarith only [hhpos, ht_lo]
  have htβ : t ≤ β := by linarith only [hhpos, ht_hi]
  have ht_lt_β : t < β := by linarith only [hhpos, ht_hi]
  let E_all : Set Ω := {ω | ∃ j, good ω j ∧ ∀ z ∈ F, ∃ x ∈ A, ∃ n : ℕ, n < j x ∧ π t ω (orbit ω n x) = z}
  let E_K : ℕ → Set Ω := fun K =>
    {ω | ∃ j, good ω j ∧ ∑ x ∈ A, j x ≤ K ∧ ∀ z ∈ F, ∃ x ∈ A, ∃ n : ℕ, n < j x ∧ π t ω (orbit ω n x) = z}
  have hE_eq : E_all = ⋃ K : ℕ, E_K K := by
    ext ω; simp only [E_all, E_K, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hg, hF⟩; exact ⟨∑ x ∈ A, j x, j, hg, le_rfl, hF⟩
    · rintro ⟨_, j, hg, _, hF⟩; exact ⟨j, hg, hF⟩
  have hE_mono : Monotone E_K := fun _ _ hle _ ⟨j, hg, hsum, hF⟩ => ⟨j, hg, hsum.trans hle, hF⟩
  obtain ⟨K₀, _, hK0_trunc⟩ := exists_truncation_K0 μ E_K hE_mono hε
  obtain ⟨R_init, hR_init⟩ := exists_cubeZ_superset (T ∪ F)
  obtain ⟨q, L_coup, R_box, hq0, hq_max, hK0q, hR_le, hL_ge, hbase⟩ :=
    exists_multi_coupling_base hd hβ Ω μ bells hbells_ran hcount_m hcount_law π hπdef
      K₀ R_init ht0 htβ hε hq_max0 hq_max1
  have hq1 : q < 1 := lt_of_le_of_lt hq_max hq_max1
  refine ⟨q, L_coup, hq0, hq_max, (le_max_left _ _).trans hL_ge, ?_⟩
  intro L _ hL hL_big T₀ A₀ F₀
  have hRL_box : 2 * R_box < L := by
    have h1 : ((2 * (R_box + 3) : ℕ) : ℝ) ≤ (L : ℝ) := ((le_max_right _ _).trans hL_ge).trans hL_big
    have h2 : 2 * (R_box + 3) ≤ L := by exact_mod_cast h1
    omega
  have hTF_box : ∀ x ∈ T ∪ F, x ∈ cubeZ (0 : Fin d → ℤ) R_box := fun x hx => by
    have h := mem_cubeZ_zero_iff.mp (hR_init x hx); rw [mem_cubeZ_zero_iff]; intro j; have := h j; omega
  have hinjTF : Set.InjOn (redT (L := L)) ((T ∪ F : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) :=
    fun x hx y hy heq => redT_inj_on_cubeZ hRL_box (hTF_box x hx) (hTF_box y hy) heq
  have hTcard : T₀.card = T.card := Finset.card_image_of_injOn (hinjTF.mono (Finset.coe_subset.mpr Finset.subset_union_left))
  have hAcard : A₀.card = A.card := Finset.card_image_of_injOn (hinjTF.mono (Finset.coe_subset.mpr (hAT.trans Finset.subset_union_left)))
  have hFcard : F₀.card = F.card := Finset.card_image_of_injOn (hinjTF.mono (Finset.coe_subset.mpr Finset.subset_union_right))
  have hAT0 : A₀ ⊆ T₀ := Finset.image_subset_image hAT
  obtain ⟨N_base, hNb1, hN_all⟩ := hbase hL hL_big
  let N_coup : ℝ := max N_base (4 * β / h)
  refine ⟨hTcard, hAcard, hFcard, hAT0, N_coup, hNb1.trans (le_max_left _ _), ?_⟩
  intro N hN hN_big r_t
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_4 : 4 * β / h ≤ (N : ℝ) := (le_max_right _ _).trans hN_big
  have hβN_le : β / (N : ℝ) ≤ h / 4 := by
    rw [div_le_div_iff₀ hNpos (by norm_num)]
    have hmul := (div_le_iff₀ hhpos).mp hN_4
    linarith
  have hfl_le : (r_t : ℝ) ≤ t * (N : ℝ) / β := Nat.floor_le (by positivity)
  have hfl_lt : t * (N : ℝ) / β < (r_t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hrt_t_lo : (r_t : ℝ) * (β / (N : ℝ)) ≤ t := by
    have h1 := mul_le_mul_of_nonneg_right hfl_le (div_pos hβ hNpos).le
    have h2 : t * (N : ℝ) / β * (β / (N : ℝ)) = t := by field_simp
    linarith only [h1, h2]
  have hrt_t_hi : t ≤ ((r_t + 1 : ℕ) : ℝ) * (β / (N : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hfl_lt.le (div_pos hβ hNpos).le
    have h2 : t * (N : ℝ) / β * (β / (N : ℝ)) = t := by field_simp
    push_cast; linarith only [h1, h2]
  have hrt_ge2 : 2 ≤ r_t := by
    have h1 : (3 : ℝ) ≤ (r_t : ℝ) := by
      have h4 : 4 ≤ h * (N : ℝ) / β := by
        rw [le_div_iff₀ hβ]
        have hmul := (div_le_iff₀ hhpos).mp hN_4
        linarith
      have htN : h * (N : ℝ) / β ≤ t * (N : ℝ) / β :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht_lo hNpos.le) hβ.le
      linarith only [h4, htN, hfl_lt]
    have h2 : (2 : ℝ) ≤ (r_t : ℝ) := by linarith only [h1]
    exact_mod_cast h2
  have hNsub_ge2 : 2 ≤ N - r_t := by
    have h1 : (r_t : ℝ) + 4 ≤ (N : ℝ) := by
      have h4 : 4 ≤ h * (N : ℝ) / β := by
        rw [le_div_iff₀ hβ]; have hmul := (div_le_iff₀ hhpos).mp hN_4; linarith
      have htN : t * (N : ℝ) / β ≤ (β - h) * (N : ℝ) / β :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht_hi hNpos.le) hβ.le
      have hsp : (β - h) * (N : ℝ) / β = (N : ℝ) - h * (N : ℝ) / β := by field_simp
      linarith only [hfl_le, htN, hsp, h4]
    have h2 : r_t + 2 ≤ N := by exact_mod_cast (show (r_t : ℝ) + 2 ≤ (N : ℝ) by linarith only [h1])
    omega
  have hh_fwd : h / 2 ≤ (r_t : ℝ) * β / (N : ℝ) := by
    have h1 : t - β / (N : ℝ) ≤ (r_t : ℝ) * (β / (N : ℝ)) := by
      have := hrt_t_hi; push_cast at this; linarith
    have heq : (r_t : ℝ) * β / (N : ℝ) = (r_t : ℝ) * (β / (N : ℝ)) := by ring
    linarith only [h1, heq, ht_lo, hβN_le, hhpos]
  have hh_bwd : h / 2 ≤ ((N - r_t : ℕ) : ℝ) * β / (N : ℝ) := by
    have hleN : r_t ≤ N := by omega
    have hcast : ((N - r_t : ℕ) : ℝ) * β / (N : ℝ) = β - (r_t : ℝ) * (β / (N : ℝ)) := by
      rw [Nat.cast_sub hleN]; field_simp
    rw [hcast]; linarith only [hrt_t_lo, ht_hi, hhpos]
  refine ⟨hrt_ge2, hNsub_ge2, hh_fwd, hh_bwd, ?_⟩
  intro hrt_lt s₀ s_t P
  obtain ⟨hdisc_all, BadAll, hBad_prob, hgood_all⟩ := hN_all hN ((le_max_left _ _).trans hN_big)
  have hmin_eq : min (N - 1) r_t = r_t := min_eq_right (by omega)
  let sliceA : EdgeSw d L N hd → ℝ := fun e => (roundOf e.1.1 : ℝ) * (β / (N : ℝ))
  let sliceB : EdgeSw d L N hd → ℝ := fun e => ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))
  let disc : Ω → EdgeCfg d L N hd := fun ω e =>
    decide (0 < ((bells (edgeOfSw e) ω).filter (fun u => sliceA e < u ∧ u ≤ sliceB e)).card)
  let E_disc : EdgeCfg d L N hd → Prop := fun ωe =>
    ∃ j' : Tor d L → ℕ,
      (∀ a ∈ A₀, 0 < j' a ∧ ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j' a]) a ∈ T₀) ∧
      ∑ a ∈ A₀, j' a ≤ K₀ ∧
      ∀ z ∈ F₀, ∃ a ∈ A₀, ∃ n : ℕ, n < j' a ∧
        segPerm hL hd (mkSwCfg ωe (fun _ => false)) 0 (2 * d * r_t) (by unfold numLayers; nlinarith)
          (((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[n]) a) = z
  have hsub_set : E_K K₀ ⊆ {ω | E_disc (disc ω)} ∪ BadAll := by
    intro ω hω
    by_cases hbad : ω ∈ BadAll
    · exact Or.inr hbad
    · left
      obtain ⟨j, hgj, hKle, hF⟩ := hω
      have horb := (hgood_all ω hbad).1
      have hπt := (hgood_all ω hbad).2.2 ht_lt_β (hmin_eq.symm ▸ hrt_t_lo) (hmin_eq.symm ▸ hrt_t_hi)
      let j' : Tor d L → ℕ := fun a =>
        if h : ∃ x ∈ A, redT (L := L) x = a then j (Classical.choose h) else 0
      have hj'_eq : ∀ x ∈ A, j' (redT (L := L) x) = j x := by
        intro x hx
        have hex : ∃ y ∈ A, redT (L := L) y = redT (L := L) x := ⟨x, hx, rfl⟩
        simp only [j', hex, dite_true]
        have hch := Classical.choose_spec hex
        rw [hinjTF (Finset.mem_union_left _ (hAT hch.1)) (Finset.mem_union_left _ (hAT hx)) hch.2]
      have hsum_j' : ∑ a ∈ A₀, j' a = ∑ x ∈ A, j x := by
        dsimp only [A₀]
        rw [Finset.sum_image (fun x hx y hy h => hinjTF (Finset.mem_union_left _ (hAT hx)) (Finset.mem_union_left _ (hAT hy)) h)]
        exact Finset.sum_congr rfl (fun x hx => hj'_eq x hx)
      refine ⟨j', ?_, hsum_j'.symm ▸ hKle, ?_⟩
      · intro a ha; rcases Finset.mem_image.mp ha with ⟨x, hxA, rfl⟩
        obtain ⟨y, hyT, hjpos, horb_y, _⟩ := hgj x hxA
        have hjk : j x ≤ K₀ := (Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) hxA).trans hKle
        rw [hj'_eq x hxA]
        refine ⟨hjpos, ?_⟩
        have h1 := (horb x (hR_init x (Finset.mem_union_left _ (hAT hxA))) (j x) hjk).2
        dsimp only at h1; dsimp only [orbit] at horb_y
        rw [← h1, horb_y]; exact Finset.mem_image.mpr ⟨y, hyT, rfl⟩
      · intro z₀ hz₀; rcases Finset.mem_image.mp hz₀ with ⟨z, hzF, rfl⟩
        obtain ⟨x, hxA, n, hnj, hπeq⟩ := hF z hzF
        have hjk : j x ≤ K₀ := (Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) hxA).trans hKle
        have hnk : n < K₀ := lt_of_lt_of_le hnj hjk
        refine ⟨redT (L := L) x, Finset.mem_image.mpr ⟨x, hxA, rfl⟩, n, by rwa [hj'_eq x hxA], ?_⟩
        have h1 := (horb x (hR_init x (Finset.mem_union_left _ (hAT hxA))) n (by omega)).2
        have h2 := (hπt x (hR_init x (Finset.mem_union_left _ (hAT hxA))) n hnk).2
        rw [← h1]
        have h2' : redT (L := L) (π t ω (orbit ω n x)) =
            segPerm hL hd (mkSwCfg (disc ω) (fun _ => false)) 0 (2 * d * r_t) (by unfold numLayers; nlinarith)
              (redT (L := L) (orbit ω n x)) := by
          dsimp only [orbit]; generalize_proofs hp1; revert hp1; rw [← hmin_eq]; intro _; exact h2
        rw [← h2', hπeq]
  have hmeas_E : (μ (E_K K₀)).toReal ≤ (μ {ω | E_disc (disc ω)}).toReal + ε / 2 := by
    have hmu := (MeasureTheory.measure_mono (μ := μ) hsub_set).trans (MeasureTheory.measure_union_le (μ := μ) _ _)
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨MeasureTheory.measure_ne_top μ _, MeasureTheory.measure_ne_top μ _⟩) hmu
    rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_ne_top μ _)] at hto
    linarith only [hto, hBad_prob]
  have hdisc_sum : (μ {ω | E_disc (disc ω)}).toReal =
      ∑ ωe : EdgeCfg d L N hd, if E_disc ωe then edgeMass β ωe else 0 := by
    have heq : {ω | E_disc (disc ω)} = ⋃ ωe ∈ Finset.univ.filter E_disc, {ω | disc ω = ωe} := by
      ext ω; simp [Finset.mem_filter]
    rw [heq, MeasureTheory.measure_biUnion_finset
      (fun a _ b _ hne => Set.disjoint_left.mpr (fun ω (h1 : disc ω = a) (h2 : disc ω = b) => hne (h1.symm.trans h2)))
      (fun ωe _ => (hdisc_all ωe).2),
      ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top μ _)]
    rw [← Finset.sum_filter]
    exact Finset.sum_congr rfl (fun ωe _ => (hdisc_all ωe).1)
  have hP_eq : P = softPins d L N ∪ (testPins s₀ T₀ ∪ testPins s_t F₀) := Finset.union_assoc _ _ _
  have hsoft_trans := edgeProb_le_cfgProb_add hβ hN hq0.le hq1.le K₀ E_disc
    (fun ω => ∀ v ∈ testPins s₀ A₀ ∪ testPins s_t F₀,
      nextPinV hL hd hN P ω v ∈ testPins s₀ T₀ ∪ testPins s_t F₀)
    (fun ωe ⟨j', hj', hKle, hF'⟩ => by
      let S_vis : Finset (Tor d L) :=
        A₀.biUnion (fun a => (Finset.Icc 1 (j' a)).image (fun k => ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k]) a))
      have hScard : S_vis.card ≤ K₀ := by
        calc S_vis.card ≤ ∑ a ∈ A₀, ((Finset.Icc 1 (j' a)).image (fun k => ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k]) a)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ a ∈ A₀, (Finset.Icc 1 (j' a)).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
          _ = ∑ a ∈ A₀, j' a := Finset.sum_congr rfl (fun a _ => by simp)
          _ ≤ K₀ := hKle
      refine ⟨S_vis, hScard, fun ωs hωs v hv => ?_⟩
      rw [hP_eq]
      rcases Finset.mem_union.mp hv with hv0 | hvt
      · rcases Finset.mem_image.mp hv0 with ⟨a, haA, rfl⟩
        obtain ⟨hjpos, hreach⟩ := hj' a haA
        have haP : (Sum.inl (s₀, a) : VNet d L N) ∈ softPins d L N ∪ (testPins s₀ T₀ ∪ testPins s_t F₀) :=
          Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, hAT0 haA, rfl⟩))
        have hper := netPerm_periods_of_soft_false hL hd hN ωe ωs a (j' a)
          (fun k hk1 hkj => hωs _ (Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkj⟩, rfl⟩⟩))
        exact nextPinV_mem_of_avoid_softPins hL hd hN (mkSwCfg ωe ωs) haP (by positivity)
          (hper.1.symm ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hreach, rfl⟩)) hper.2
      · rcases Finset.mem_image.mp hvt with ⟨z, hzF, rfl⟩
        obtain ⟨a, haA, n, hnj, heqz⟩ := hF' z hzF
        obtain ⟨_, hreach⟩ := hj' a haA
        have hzP : (Sum.inl (s_t, z) : VNet d L N) ∈ softPins d L N ∪ (testPins s₀ T₀ ∪ testPins s_t F₀) :=
          Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hzF, rfl⟩))
        set u := ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[n]) a
        set k_rem := j' a - n - 1
        have hrem_eq : k_rem + 1 + n = j' a := by omega
        have hinter := netPerm_from_inter_of_soft_false hL hd hN ωe ωs hrt_lt u k_rem
          (fun j hj1 hjk => by
            have heq_it : ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j]) u =
                ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j + n]) a := by
              dsimp only [u]; rw [← Function.iterate_add_apply]
            rw [heq_it]
            exact hωs _ (Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_image.mpr ⟨j + n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩))
        have hreach_u : ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k_rem + 1]) u ∈ T₀ := by
          dsimp only [u]; rw [← Function.iterate_add_apply, hrem_eq]; exact hreach
        rw [← heqz] at hzP ⊢
        exact nextPinV_mem_of_avoid_softPins hL hd hN (mkSwCfg ωe ωs) hzP hinter.1
          (hinter.2.1.symm ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hreach_u, rfl⟩)) hinter.2.2)
  change (μ E_all).toReal ≤ _
  rw [hE_eq]
  linarith only [hK0_trunc, hmeas_E, hdisc_sum, hsoft_trans, hK0q]

end
end TothJBE
