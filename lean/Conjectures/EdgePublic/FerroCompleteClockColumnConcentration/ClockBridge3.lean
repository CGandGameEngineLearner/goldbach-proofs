import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.ClockBridge2

noncomputable section
namespace FCCC.CB

open Finset Equiv Filter MeasureTheory FTOD FTOD.FixedClock
open scoped Classical Topology

-- ============================================================================
-- Section 4: Edge-weighted Poisson tilt, tick-count tails, parameter transfer
-- ============================================================================

/-- Total number of ticks of `w` on edges in `E₀`. -/
def tickCount {l : ℕ} (E₀ : Finset (E' l)) (w : W' l) : ℕ :=
  ∑ e ∈ E₀, (w e).card

/-- For a vector of distinct times, `tickCount E₀ (clock' e t) = #{i | e i ∈ E₀}`. -/
lemma tickCount_clock_of_inj {l n : ℕ} (E₀ : Finset (E' l)) (e : Fin n → E' l) (t : Fin n → ℝ)
    (hinj : Function.Injective t) :
    tickCount E₀ (clock' e t) = (Finset.univ.filter fun i : Fin n => e i ∈ E₀).card := by
  unfold tickCount clock'
  have h1 (a : E' l) :
      (((Finset.univ : Finset (Fin n)).filter fun i => e i = a).image t).card =
      ((Finset.univ : Finset (Fin n)).filter fun i => e i = a).card :=
    Finset.card_image_of_injective _ hinj
  simp_rw [h1]
  rw [← Finset.card_biUnion]
  · congr 1; ext i; simp
  · intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact hab ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)

/-- General version: removing any subset `A` of indices from `p * (L.map e) * q` changes
`FTOD.weight b` by at most `4 ^ |A|`. -/
lemma weight_remove_sublist {l : ℕ} (b : ℝ) {α : Type} (f : α → E' l)
    (P : α → Bool) (L : List α) (p q : Equiv.Perm (X' l)) :
    let m := (L.filter P).length
    let full := p * (L.map fun i => FTOD.tau l (f i)).prod * q
    let red := p * ((L.filter fun i => !P i).map fun i => FTOD.tau l (f i)).prod * q
    (1 / 4 : ℝ) ^ m * FTOD.weight b red ≤ FTOD.weight b full ∧
    FTOD.weight b full ≤ (4 : ℝ) ^ m * FTOD.weight b red := by
  induction L generalizing p with
  | nil => simp
  | cons a as ih =>
    by_cases ha : P a = true
    · have h1 : ((a :: as).filter P).length = (as.filter P).length + 1 := by simp [ha]
      have h2 : (a :: as).filter (fun i => !P i) = as.filter (fun i => !P i) := by simp [ha]
      dsimp only
      rw [h1, h2, List.map_cons, List.prod_cons, pow_succ', pow_succ']
      have hih := ih p
      have hsw := wt'_swap_ratio_mid b p ((as.map fun i => FTOD.tau l (f i)).prod * q)
        (f a).1 (FSM.tip (f a))
      simp only [FTOD.tau, FSM.tau, mul_assoc] at hsw hih ⊢
      constructor
      · calc (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ (as.filter P).length *
              FTOD.weight b (p * (((as.filter (fun i => !P i)).map (fun i => swap (f i).1 (FSM.tip (f i)))).prod * q)))
            ≤ (1 / 4 : ℝ) * FTOD.weight b (p * ((as.map (fun i => swap (f i).1 (FSM.tip (f i)))).prod * q)) :=
              mul_le_mul_of_nonneg_left hih.1 (by norm_num)
          _ ≤ FTOD.weight b (p * (swap (f a).1 (FSM.tip (f a)) *
              ((as.map (fun i => swap (f i).1 (FSM.tip (f i)))).prod * q))) := hsw.1
      · calc FTOD.weight b (p * (swap (f a).1 (FSM.tip (f a)) *
              ((as.map (fun i => swap (f i).1 (FSM.tip (f i)))).prod * q)))
            ≤ 4 * FTOD.weight b (p * ((as.map (fun i => swap (f i).1 (FSM.tip (f i)))).prod * q)) := hsw.2
          _ ≤ 4 * (4 ^ (as.filter P).length *
              FTOD.weight b (p * (((as.filter (fun i => !P i)).map (fun i => swap (f i).1 (FSM.tip (f i)))).prod * q))) :=
              mul_le_mul_of_nonneg_left hih.2 (by norm_num)
    · have ha' : P a = false := by cases h : P a <;> simp_all
      have h1 : ((a :: as).filter P).length = (as.filter P).length := by simp [ha']
      have h2 : (a :: as).filter (fun i => !P i) = a :: as.filter (fun i => !P i) := by simp [ha']
      dsimp only
      rw [h1, h2, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      have hih := ih (p * FTOD.tau l (f a))
      simpa only [mul_assoc] using hih

/-- Note: `FSM.net` uses `foldl (p.trans σ) = reverse-prod`; state `weight_remove_sublist`
directly for `foldl (fun acc i => acc.trans (tau l (f i)))`! -/
lemma foldl_trans_eq_reverse_prod {α β : Type} (g : α → Equiv.Perm β) (L : List α)
    (acc : Equiv.Perm β) :
    L.foldl (fun (p : Equiv.Perm β) a => p.trans (g a)) acc = (L.reverse.map g).prod * acc := by
  induction L generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, ih, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    rfl

lemma weight_remove_net {l n : ℕ} (b : ℝ) (e : Fin n → E' l) (A : Finset (Fin n)) :
    let full := FSM.net (FTOD.tau l) e
    let rest := ((List.finRange n).filter fun i => decide (i ∉ A)).foldl
      (fun (p : Equiv.Perm (X' l)) i => p.trans (FTOD.tau l (e i))) 1
    (1 / 4 : ℝ) ^ A.card * FTOD.weight b rest ≤ FTOD.weight b full ∧
    FTOD.weight b full ≤ (4 : ℝ) ^ A.card * FTOD.weight b rest := by
  intro full rest
  have hfull : full = ((List.finRange n).reverse.map fun i => FTOD.tau l (e i)).prod := by
    simpa [full, FSM.net] using foldl_trans_eq_reverse_prod (fun i => FTOD.tau l (e i)) (List.finRange n) 1
  have hrest : rest = (((List.finRange n).reverse.filter fun i => !(decide (i ∈ A))).map
      fun i => FTOD.tau l (e i)).prod := by
    have := foldl_trans_eq_reverse_prod (fun i => FTOD.tau l (e i))
      ((List.finRange n).filter fun i => decide (i ∉ A)) 1
    rw [mul_one] at this
    change ((List.finRange n).filter fun i => decide (i ∉ A)).foldl _ 1 = _
    rw [this, ← List.filter_reverse]
    congr 2
  have hcard : ((List.finRange n).reverse.filter fun i => decide (i ∈ A)).length = A.card := by
    rw [List.filter_reverse, List.length_reverse]
    have hnd : ((List.finRange n).filter fun i => decide (i ∈ A)).Nodup :=
      (List.nodup_finRange n).filter _
    have hset : ((List.finRange n).filter fun i => decide (i ∈ A)).toFinset = A := by
      ext i; simp
    exact (List.toFinset_card_of_nodup hnd).symm.trans (congrArg Finset.card hset)
  have h := weight_remove_sublist b e (fun i => decide (i ∈ A)) (List.finRange n).reverse 1 1
  simp only [one_mul, mul_one, hcard, ← hfull, ← hrest] at h
  exact h

/-- Sorting an injective clock restricted to `Bᶜ` gives the exact same permutation as
filtering `B' = π.symm '' B` out of the sorted full list. -/
private lemma perm'_remove_eq {l n : ℕ} (e : Fin n → E' l) (t : Fin n → ℝ)
    (hinj : Function.Injective t) (π : Equiv.Perm (Fin n)) (hmono : StrictMono (t ∘ π))
    (B : Finset (Fin n)) (eB : {j : Fin n // j ∉ B} ≃ Fin (n - B.card)) :
    let B' := B.image π.symm
    let rest := ((List.finRange n).filter fun i => decide (i ∉ B')).foldl
      (fun (p : Equiv.Perm (X' l)) i => p.trans (FTOD.tau l (e (π i)))) 1
    rest = perm' (clock' (fun k => e (eB.symm k).val) (fun k => t (eB.symm k).val)) := by
  intro B' rest
  let fl : List (Fin n) := (List.finRange n).filter fun i => decide (i ∉ B')
  have hmem_fl (i : Fin n) : i ∈ fl ↔ π i ∉ B := by
    simp only [fl, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, B',
      Finset.mem_image, not_exists, not_and]
    constructor
    · intro h hb; exact h (π i) hb (by simp)
    · intro h j hj he
      have hπj := congrArg π he
      rw [Equiv.apply_symm_apply] at hπj
      exact h (hπj ▸ hj)
  let mkSub (i : {i : Fin n // i ∈ fl}) : {j : Fin n // j ∉ B} := ⟨π i.val, (hmem_fl i.val).mp i.property⟩
  let mapped : List (Fin (n - B.card)) := fl.attach.map fun i => eB (mkSub i)
  have hfl_nd : fl.Nodup := (List.nodup_finRange n).filter _
  have hmap_nd : mapped.Nodup := by
    refine List.Nodup.map ?_ (List.nodup_attach.mpr hfl_nd)
    intro ⟨i1, h1⟩ ⟨i2, h2⟩ he
    exact Subtype.ext (π.injective (congrArg Subtype.val (eB.injective he)))
  have hmap_card : mapped.toFinset = Finset.univ := by
    ext k
    simp only [mapped, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
      Finset.mem_univ, iff_true]
    let j := eB.symm k
    refine ⟨⟨π.symm j.val, (hmem_fl _).mpr (by simpa using j.property)⟩, ?_⟩
    simp [mkSub, j]
  have hmap_len : mapped.length = n - B.card := by
    rw [← List.toFinset_card_of_nodup hmap_nd, hmap_card, Finset.card_univ, Fintype.card_fin]
  have hfl_len : fl.length = n - B.card := by simpa [mapped] using hmap_len
  let g : Fin (n - B.card) → Fin (n - B.card) := fun k => mapped[k.val]'(by omega)
  have hg_inj : Function.Injective g := fun k1 k2 he =>
    Fin.ext ((List.Nodup.getElem_inj_iff hmap_nd).mp he)
  let σ : Equiv.Perm (Fin (n - B.card)) :=
    Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have ht_inj : Function.Injective (fun k => t (eB.symm k).val) := fun k1 k2 he =>
    eB.symm.injective (Subtype.ext (hinj he))
  have hfl_mono : fl.Pairwise (fun i1 i2 => i1 < i2) :=
    (List.pairwise_lt_finRange n).filter _
  have hσ_mono : StrictMono ((fun k => t (eB.symm k).val) ∘ σ) := by
    intro k1 k2 hlt
    simp only [Function.comp_apply, σ, Equiv.ofBijective_apply, g, mapped,
      List.getElem_map, List.getElem_attach, mkSub, Equiv.symm_apply_apply]
    have h1 : fl[k1.val]'(by omega) < fl[k2.val]'(by omega) :=
      (List.pairwise_iff_getElem.mp hfl_mono) k1.val k2.val (by omega) (by omega) hlt
    exact hmono h1
  rw [perm'_clock_eq_sort (fun k => e (eB.symm k).val) (fun k => t (eB.symm k).val) ht_inj σ hσ_mono]
  have hlist_eq : (List.finRange (n - B.card)).map (fun k => e (eB.symm (σ k)).val) =
      fl.map (fun i => e (π i)) := by
    apply List.ext_getElem
    · simp [hfl_len]
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, σ, Equiv.ofBijective_apply, g,
        mapped, List.getElem_attach, mkSub, Equiv.symm_apply_apply, Fin.val_cast]
  change fl.foldl (fun (p : Equiv.Perm (X' l)) i => p.trans (FTOD.tau l (e (π i)))) 1 =
    (List.finRange (n - B.card)).foldl
      (fun (a : Equiv.Perm (X' l)) i => a.trans (FTOD.tau l (e (eB.symm (σ i)).val))) 1
  rw [← List.foldl_map (f := fun i => e (π i)) (g := fun (p : Equiv.Perm (X' l)) x => p.trans (FTOD.tau l x)),
      ← List.foldl_map (f := fun k => e (eB.symm (σ k)).val) (g := fun (p : Equiv.Perm (X' l)) x => p.trans (FTOD.tau l x)),
      hlist_eq]

/-- Helper: integrability of `wt' b (clock' e t)` on `[0, 1]^n`. -/
lemma integrable_wt_clock {l n : ℕ} (b : ℝ) (e : Fin n → E' l) :
    IntegrableOn (fun t : Fin n → ℝ => wt' b (clock' e t))
      (Set.Icc (0 : Fin n → ℝ) (fun _ => 1)) := by
  simpa only [mul_one] using integrable_wt_mul_of_meas b e (F := fun _ => 1) (M := 1)
    (fun _ => by norm_num) measurable_const

/-- Helper: `tickCount E₀ (clock' e t)` is a.e. constant on `[0, 1]^n`. -/
lemma integrable_wt_mul_tick_fn {l n : ℕ} (b : ℝ) (e : Fin n → E' l) (E₀ : Finset (E' l))
    (g : ℕ → ℝ) :
    IntegrableOn (fun t : Fin n → ℝ => wt' b (clock' e t) * g (tickCount E₀ (clock' e t)))
      (Set.Icc (0 : Fin n → ℝ) (fun _ => 1)) := by
  let k0 : ℕ := (Finset.univ.filter fun i : Fin n => e i ∈ E₀).card
  have hnull : volume {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 :=
    measure_mono_null (fun t ht => Or.inl ht) (volume_badTimes_zero n 1)
  have hae : (fun t : Fin n → ℝ => wt' b (clock' e t) * g (tickCount E₀ (clock' e t))) =ᵐ[
      volume.restrict (Set.Icc (0 : Fin n → ℝ) (fun _ => 1))]
      fun t => wt' b (clock' e t) * g k0 := by
    refine ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun t ht => ?_)
    have hinj : Function.Injective t := fun i j he => by by_contra hij; exact ht ⟨i, j, hij, he⟩
    dsimp only
    rw [tickCount_clock_of_inj E₀ e t hinj]
  exact ((integrable_wt_clock b e).mul_const (g k0)).congr hae.symm

/-- Helper: measure-preserving equivalence splitting `Fin n → ℝ` into `B` and `Bᶜ ≃ Fin (n - B.card)`. -/
private def dropCoordsEquiv {n : ℕ} (B : Finset (Fin n))
    (eB : {j : Fin n // j ∉ B} ≃ Fin (n - B.card)) :
    (Fin n → ℝ) ≃ᵐ ({j : Fin n // j ∈ B} → ℝ) × (Fin (n - B.card) → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (fun j : Fin n => j ∈ B)).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eB))

private lemma dropCoordsEquiv_fst {n : ℕ} (B : Finset (Fin n))
    (eB : {j : Fin n // j ∉ B} ≃ Fin (n - B.card)) (t : Fin n → ℝ) :
    (dropCoordsEquiv B eB t).1 = fun i => t i.val := rfl

private lemma dropCoordsEquiv_snd {n : ℕ} (B : Finset (Fin n))
    (eB : {j : Fin n // j ∉ B} ≃ Fin (n - B.card)) (t : Fin n → ℝ) :
    (dropCoordsEquiv B eB t).2 = fun k => t (eB.symm k).val := by
  funext k
  change (Equiv.piCongrLeft (fun _ => ℝ) eB (fun j : {j : Fin n // j ∉ B} => t j.val)) k = _
  rw [Equiv.piCongrLeft_apply_eq_cast]
  rfl

private lemma dropCoordsEquiv_preimage {n : ℕ} (B : Finset (Fin n))
    (eB : {j : Fin n // j ∉ B} ≃ Fin (n - B.card)) :
    dropCoordsEquiv B eB ⁻¹' (Set.Icc (0 : {j : Fin n // j ∈ B} → ℝ) (fun _ => 1) ×ˢ
      Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => 1)) = Set.Icc (0 : Fin n → ℝ) (fun _ => 1) := by
  ext t
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
    dropCoordsEquiv_fst, dropCoordsEquiv_snd]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨fun i => if hi : i ∈ B then h1 ⟨i, hi⟩ else by
              simpa using h3 (eB ⟨i, hi⟩),
           fun i => if hi : i ∈ B then h2 ⟨i, hi⟩ else by
              simpa using h4 (eB ⟨i, hi⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun i => h1 i.val, fun i => h2 i.val⟩,
           ⟨fun k => h1 (eB.symm k).val, fun k => h2 (eB.symm k).val⟩⟩

private lemma dropCoordsEquiv_mp {n : ℕ} (B : Finset (Fin n))
    (eB : {j : Fin n // j ∉ B} ≃ Fin (n - B.card)) :
    MeasurePreserving (dropCoordsEquiv B eB)
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
      ((Measure.pi fun _ : {j : Fin n // j ∈ B} => (volume : Measure ℝ)).prod
        (Measure.pi fun _ : Fin (n - B.card) => (volume : Measure ℝ))) := by
  let e1 : (Fin n → ℝ) ≃ᵐ ({j : Fin n // j ∈ B} → ℝ) × ({j : Fin n // j ∉ B} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (fun j : Fin n => j ∈ B)
  have h1 : MeasurePreserving e1
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
      ((Measure.pi fun _ : {j : Fin n // j ∈ B} => (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {j : Fin n // j ∉ B} => (volume : Measure ℝ))) := by
    refine MeasurePreserving.symm e1.symm ⟨e1.symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    have hpre : e1.symm ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun i : {j : Fin n // j ∈ B} => s i.val) ×ˢ
        (Set.univ.pi fun i : {j : Fin n // j ∉ B} => s i.val) :=
      Equiv.preimage_piEquivPiSubtypeProd_symm_pi (fun j : Fin n => j ∈ B) s
    rw [e1.symm.map_apply, hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    convert Fintype.prod_subtype_mul_prod_subtype (fun j : Fin n => j ∈ B) fun i => volume (s i)
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (n - B.card) => ℝ) eB)
      (Measure.pi fun _ : {j : Fin n // j ∉ B} => (volume : Measure ℝ))
      (Measure.pi fun _ : Fin (n - B.card) => (volume : Measure ℝ)) := by
    refine ⟨(MeasurableEquiv.piCongrLeft (fun _ : Fin (n - B.card) => ℝ) eB).measurable,
      (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [(MeasurableEquiv.piCongrLeft (fun _ : Fin (n - B.card) => ℝ) eB).map_apply,
      MeasurableEquiv.coe_piCongrLeft eB,
      Equiv.piCongrLeft_preimage_univ_pi, Measure.pi_pi,
      eB.prod_comp (fun i => volume (s i))]
  exact h1.trans ((MeasurePreserving.id _).prod h2)

/-- Helper: integrating a function of `t ∘ eB.symm` over `[0, 1]^n` drops the `B` coordinates. -/
private lemma setIntegral_drop_coords {n : ℕ} (B : Finset (Fin n))
    (eB : {j : Fin n // j ∉ B} ≃ Fin (n - B.card)) (f : (Fin (n - B.card) → ℝ) → ℝ) :
    ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), f (fun k => t (eB.symm k).val) =
      ∫ s in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => 1), f s := by
  have hmp := dropCoordsEquiv_mp B eB
  have hset := hmp.setIntegral_preimage_emb (dropCoordsEquiv B eB).measurableEmbedding
    (fun p : ({j : Fin n // j ∈ B} → ℝ) × (Fin (n - B.card) → ℝ) => (1 : ℝ) * f p.2)
    (Set.Icc 0 (fun _ => 1) ×ˢ Set.Icc 0 (fun _ => 1))
  rw [dropCoordsEquiv_preimage B eB] at hset
  simp_rw [one_mul, dropCoordsEquiv_snd B eB] at hset
  change ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), f (fun k => t (eB.symm k).val) ∂
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) =
    ∫ s in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => 1), f s ∂
    (Measure.pi fun _ : Fin (n - B.card) => (volume : Measure ℝ))
  rw [hset]
  have hpm := MeasureTheory.setIntegral_prod_mul (μ := Measure.pi fun _ : {j : Fin n // j ∈ B} => (volume : Measure ℝ))
    (ν := Measure.pi fun _ : Fin (n - B.card) => (volume : Measure ℝ))
    (fun _ => (1 : ℝ)) f (Set.Icc 0 (fun _ => 1)) (Set.Icc 0 (fun _ => 1))
  rw [show (∫ p : ({j : Fin n // j ∈ B} → ℝ) × (Fin (n - B.card) → ℝ) in
      Set.Icc 0 (fun _ => 1) ×ˢ Set.Icc 0 (fun _ => 1), f p.2 ∂
      ((Measure.pi fun _ => (volume : Measure ℝ)).prod (Measure.pi fun _ => (volume : Measure ℝ)))) =
      ∫ p : ({j : Fin n // j ∈ B} → ℝ) × (Fin (n - B.card) → ℝ) in
      Set.Icc 0 (fun _ => 1) ×ˢ Set.Icc 0 (fun _ => 1), (1 : ℝ) * f p.2 ∂
      ((Measure.pi fun _ => (volume : Measure ℝ)).prod (Measure.pi fun _ => (volume : Measure ℝ))) by
    simp_rw [one_mul]]
  rw [hpm]
  have hvol : ∫ _x in Set.Icc (0 : {j : Fin n // j ∈ B} → ℝ) (fun _ => 1), (1 : ℝ) ∂
      (Measure.pi fun _ : {j : Fin n // j ∈ B} => (volume : Measure ℝ)) = 1 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def]
    change ((volume : Measure ({j : Fin n // j ∈ B} → ℝ))
      (Set.Icc 0 (fun _ => 1))).toReal = 1
    rw [Real.volume_Icc_pi]
    simp
  rw [hvol, one_mul]

private lemma integrable_drop_coords {n : ℕ} (B : Finset (Fin n))
    (eB : {j : Fin n // j ∉ B} ≃ Fin (n - B.card)) (f : (Fin (n - B.card) → ℝ) → ℝ)
    (hf : IntegrableOn f (Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => 1))) :
    IntegrableOn (fun t : Fin n → ℝ => f (fun k => t (eB.symm k).val))
      (Set.Icc (0 : Fin n → ℝ) (fun _ => 1)) := by
  have hmp := dropCoordsEquiv_mp B eB
  have hbox := dropCoordsEquiv_preimage B eB
  have hi1 : IntegrableOn (fun _ : {j : Fin n // j ∈ B} → ℝ => (1 : ℝ))
      (Set.Icc 0 (fun _ => 1)) (Measure.pi fun _ : {j : Fin n // j ∈ B} => (volume : Measure ℝ)) :=
    integrableOn_const (by
      change (volume : Measure ({j : Fin n // j ∈ B} → ℝ)) (Set.Icc 0 (fun _ => 1)) ≠ ⊤
      rw [Real.volume_Icc_pi]
      exact (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top).ne)
  have hprod : IntegrableOn
      (fun p : ({j : Fin n // j ∈ B} → ℝ) × (Fin (n - B.card) → ℝ) => (1 : ℝ) * f p.2)
      (Set.Icc 0 (fun _ => 1) ×ˢ Set.Icc 0 (fun _ => 1))
      ((Measure.pi fun _ : {j : Fin n // j ∈ B} => (volume : Measure ℝ)).prod
        (Measure.pi fun _ : Fin (n - B.card) => (volume : Measure ℝ))) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact Integrable.mul_prod hi1 hf
  have hcomp := (hmp.restrict_preimage_emb (dropCoordsEquiv B eB).measurableEmbedding
    (Set.Icc 0 (fun _ => 1) ×ˢ Set.Icc 0 (fun _ => 1))).integrable_comp_of_integrable hprod
  rw [hbox] at hcomp
  exact hcomp.congr (Filter.Eventually.of_forall fun t => by
    simp only [Function.comp_apply, one_mul, dropCoordsEquiv_snd B eB])

/-- For any `c ≥ 0` and any edge set `E₀`, deleting subsets `B ⊆ {i | e i ∈ E₀}` gives
`raw' l a b (fun w => (1 + c) ^ tickCount E₀ w) ≤ exp(2 * a * c * |E₀|) * raw' l a b 1`. -/
theorem raw'_weight_subset_le {l : ℕ} {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (E₀ : Finset (E' l)) {c : ℝ} (hc : 0 ≤ c) :
    raw' l a b (fun w => (1 + c) ^ tickCount E₀ w) ≤
      Real.exp (2 * a * c * (E₀.card : ℝ)) * raw' l a b (fun _ => 1) := by
  let term (m : ℕ) : ℝ := (a / 2) ^ m / (m.factorial : ℝ) * ∑ e : Fin m → E' l,
    ∫ t in Set.Icc (0 : Fin m → ℝ) (fun _ => 1), wt' b (clock' e t)
  have hterm_nn (m : ℕ) : 0 ≤ term m :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => (wt'_pos b _).le)
  have hsum_term : Summable term := by
    have := raw'_term_summable l a b ha zero_le_one (F := fun _ => 1) (fun _ => by norm_num)
    simpa [term, mul_one] using this
  let lam : ℝ := 2 * a * c * (E₀.card : ℝ)
  have hsum_exp : Summable (fun k : ℕ => lam ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial lam
  have hbound_n (n : ℕ) :
      (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
        ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
          wt' b (clock' e t) * (1 + c) ^ tickCount E₀ (clock' e t) ≤
      ∑ k ∈ Finset.range (n + 1), (lam ^ k / (k.factorial : ℝ)) * term (n - k) := by
    let eSub (B : Finset (Fin n)) : {j : Fin n // j ∉ B} ≃ Fin (n - B.card) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_fin])
    have hstep_e (e : Fin n → E' l) :
        ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
          wt' b (clock' e t) * (1 + c) ^ tickCount E₀ (clock' e t) ≤
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
          if ∀ i ∈ B, e i ∈ E₀ then
            (4 * c) ^ B.card *
              ∫ s in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => 1),
                wt' b (clock' (fun k => e ((eSub B).symm k).val) s)
          else 0 := by
      have hnull : volume {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 :=
        measure_mono_null (fun t ht => Or.inl ht) (volume_badTimes_zero n 1)
      let rhs (t : Fin n → ℝ) : ℝ :=
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
          if ∀ i ∈ B, e i ∈ E₀ then
            (4 * c) ^ B.card *
              wt' b (clock' (fun k => e ((eSub B).symm k).val) (fun k => t ((eSub B).symm k).val))
          else 0
      have hae_sub : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : Fin n → ℝ) (fun _ => 1))),
          wt' b (clock' e t) * (1 + c) ^ tickCount E₀ (clock' e t) ≤ rhs t := by
        refine ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun t ht => ?_)
        have hinj : Function.Injective t := fun i j he => by by_contra hij; exact ht ⟨i, j, hij, he⟩
        have hex_π : ∃ π : Equiv.Perm (Fin n), StrictMono (t ∘ π) := by
          let lsort := (List.finRange n).mergeSort (fun i j => decide (t i ≤ t j))
          have hp : List.Perm lsort (List.finRange n) := List.mergeSort_perm _ _
          have hlen : lsort.length = n := by rw [hp.length_eq, List.length_finRange]
          let f : Fin n → Fin n := fun i => lsort[i.val]'(by omega)
          have hfinj : Function.Injective f := fun i j he =>
            Fin.ext ((List.Nodup.getElem_inj_iff (hp.nodup_iff.mpr (List.nodup_finRange n))).mp he)
          let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
          have hpair : lsort.Pairwise (fun i j => t i ≤ t j) := by
            have := List.pairwise_mergeSort (le := fun i j : Fin n => decide (t i ≤ t j))
              (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
              (by intro a b; exact by simpa [decide_eq_true_eq] using le_total (t a) (t b)) (List.finRange n)
            exact this.imp fun h => by simpa using h
          refine ⟨π, fun i j hij => lt_of_le_of_ne
            ((List.pairwise_iff_getElem.mp hpair) i.val j.val (by omega) (by omega) hij)
            (fun he => hij.ne (hfinj (hinj he)))⟩
        obtain ⟨π, hπ⟩ := hex_π
        let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n => e i ∈ E₀
        rw [tickCount_clock_of_inj E₀ e t hinj]
        have hbinom : (1 + c) ^ A.card = ∑ B ∈ A.powerset, c ^ B.card := by
          have := Finset.prod_add (s := A) (f := fun _ => c) (g := fun _ => (1 : ℝ))
          simpa [add_comm] using this
        rw [hbinom, Finset.mul_sum]
        have hpow_eq : ∑ B ∈ A.powerset, wt' b (clock' e t) * c ^ B.card =
            ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
              if ∀ i ∈ B, e i ∈ E₀ then wt' b (clock' e t) * c ^ B.card else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext B; simp [A, Finset.mem_powerset, Finset.subset_iff]
        rw [hpow_eq]
        refine Finset.sum_le_sum fun B _ => ?_
        split_ifs with hB
        · let B' := B.image π.symm
          have hB'_card : B'.card = B.card := Finset.card_image_of_injective B π.symm.injective
          have hrm := (weight_remove_net b (e ∘ π) B').2
          rw [hB'_card] at hrm
          have hfull : wt' b (clock' e t) = FTOD.weight b (FSM.net (FTOD.tau l) (e ∘ π)) := by
            rw [wt'_eq_weight, perm'_clock_eq_sort e t hinj π hπ]
          have hrest : ((List.finRange n).filter fun i => decide (i ∉ B')).foldl
              (fun (p : Equiv.Perm (X' l)) i => p.trans (FTOD.tau l (e (π i)))) 1 =
              perm' (clock' (fun k => e ((eSub B).symm k).val) (fun k => t ((eSub B).symm k).val)) :=
            perm'_remove_eq e t hinj π hπ B (eSub B)
          rw [hfull]
          have hwt_le : FTOD.weight b (FSM.net (FTOD.tau l) (e ∘ π)) ≤
              (4 : ℝ) ^ B.card *
                wt' b (clock' (fun k => e ((eSub B).symm k).val) (fun k => t ((eSub B).symm k).val)) := by
            rw [wt'_eq_weight, ← hrest]; exact hrm
          calc FTOD.weight b (FSM.net (FTOD.tau l) (e ∘ π)) * c ^ B.card
              ≤ ((4 : ℝ) ^ B.card *
                  wt' b (clock' (fun k => e ((eSub B).symm k).val) (fun k => t ((eSub B).symm k).val))) *
                  c ^ B.card := mul_le_mul_of_nonneg_right hwt_le (by positivity)
            _ = (4 * c) ^ B.card *
                  wt' b (clock' (fun k => e ((eSub B).symm k).val) (fun k => t ((eSub B).symm k).val)) := by
                rw [mul_pow]; ring
        · exact le_rfl
      have hInt_B (B : Finset (Fin n)) :
          IntegrableOn (fun t : Fin n → ℝ =>
            wt' b (clock' (fun k => e ((eSub B).symm k).val) (fun k => t ((eSub B).symm k).val)))
            (Set.Icc (0 : Fin n → ℝ) (fun _ => 1)) :=
        integrable_drop_coords B (eSub B)
          (fun s => wt' b (clock' (fun k => e ((eSub B).symm k).val) s))
          (integrable_wt_clock b _)
      have h_ite (B : Finset (Fin n)) :
          IntegrableOn (fun t : Fin n → ℝ =>
            if ∀ i ∈ B, e i ∈ E₀ then
              (4 * c) ^ B.card *
                wt' b (clock' (fun k => e ((eSub B).symm k).val) (fun k => t ((eSub B).symm k).val))
            else 0) (Set.Icc (0 : Fin n → ℝ) (fun _ => 1)) := by
        by_cases h : ∀ i ∈ B, e i ∈ E₀
        · rw [show (fun t : Fin n → ℝ => if ∀ i ∈ B, e i ∈ E₀ then
              (4 * c) ^ B.card *
                wt' b (clock' (fun k => e ((eSub B).symm k).val) (fun k => t ((eSub B).symm k).val))
            else 0) = fun t => (4 * c) ^ B.card *
              wt' b (clock' (fun k => e ((eSub B).symm k).val) (fun k => t ((eSub B).symm k).val))
            from funext fun _ => ite_eq_left h]
          exact (hInt_B B).const_mul _
        · rw [show (fun t : Fin n → ℝ => if ∀ i ∈ B, e i ∈ E₀ then
              (4 * c) ^ B.card *
                wt' b (clock' (fun k => e ((eSub B).symm k).val) (fun k => t ((eSub B).symm k).val))
            else 0) = fun _ => 0 from funext fun _ => ite_eq_right h]
          exact integrableOn_zero
      have hsum_int (S : Finset (Finset (Fin n))) :
          IntegrableOn (fun t : Fin n → ℝ => ∑ B ∈ S,
            if ∀ i ∈ B, e i ∈ E₀ then
              (4 * c) ^ B.card *
                wt' b (clock' (fun k => e ((eSub B).symm k).val) (fun k => t ((eSub B).symm k).val))
            else 0) (Set.Icc (0 : Fin n → ℝ) (fun _ => 1)) := by
        induction S using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
        | @insert B S hBS ih =>
          simp_rw [Finset.sum_insert hBS]
          exact Integrable.add (h_ite B) ih
      have hInt_rhs : IntegrableOn rhs (Set.Icc (0 : Fin n → ℝ) (fun _ => 1)) := hsum_int _
      have hInt_lhs := integrable_wt_mul_tick_fn b e E₀ (fun m => (1 + c) ^ m)
      have hmono := MeasureTheory.integral_mono_ae hInt_lhs hInt_rhs hae_sub
      refine hmono.trans_eq ?_
      have hsum_eq (S : Finset (Finset (Fin n))) :
          (∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), ∑ B ∈ S,
            if ∀ i ∈ B, e i ∈ E₀ then
              (4 * c) ^ B.card *
                wt' b (clock' (fun k => e ((eSub B).symm k).val) (fun k => t ((eSub B).symm k).val))
            else 0) =
          ∑ B ∈ S, ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
            if ∀ i ∈ B, e i ∈ E₀ then
              (4 * c) ^ B.card *
                wt' b (clock' (fun k => e ((eSub B).symm k).val) (fun k => t ((eSub B).symm k).val))
            else 0 := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert B S hBS ih =>
          simp_rw [Finset.sum_insert hBS]
          rw [MeasureTheory.integral_add (h_ite B) (hsum_int S), ih]
      rw [hsum_eq]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases h : ∀ i ∈ B, e i ∈ E₀
      · rw [show (fun t : Fin n → ℝ => if ∀ i ∈ B, e i ∈ E₀ then
              (4 * c) ^ B.card *
                wt' b (clock' (fun k => e ((eSub B).symm k).val) (fun k => t ((eSub B).symm k).val))
            else 0) = fun t => (4 * c) ^ B.card *
              wt' b (clock' (fun k => e ((eSub B).symm k).val) (fun k => t ((eSub B).symm k).val))
            from funext fun _ => ite_eq_left h,
          ite_eq_left h, MeasureTheory.integral_const_mul,
          setIntegral_drop_coords B (eSub B)
            (fun s => wt' b (clock' (fun k => e ((eSub B).symm k).val) s))]
      · rw [show (fun t : Fin n → ℝ => if ∀ i ∈ B, e i ∈ E₀ then
              (4 * c) ^ B.card *
                wt' b (clock' (fun k => e ((eSub B).symm k).val) (fun k => t ((eSub B).symm k).val))
            else 0) = fun _ => 0 from funext fun _ => ite_eq_right h,
          ite_eq_right h, MeasureTheory.integral_zero]
    calc (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
            ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
              wt' b (clock' e t) * (1 + c) ^ tickCount E₀ (clock' e t)
        ≤ (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
            ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
              if ∀ i ∈ B, e i ∈ E₀ then
                (4 * c) ^ B.card *
                  ∫ s in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => 1),
                    wt' b (clock' (fun k => e ((eSub B).symm k).val) s)
              else 0 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hstep_e e) (by positivity)
      _ = (a / 2) ^ n / (n.factorial : ℝ) *
            ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
              (4 * c) ^ B.card * ((E₀.card : ℝ) ^ B.card *
                ∑ e' : Fin (n - B.card) → E' l,
                  ∫ s in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => 1), wt' b (clock' e' s)) := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun B _ => ?_
            let eqE : (Fin n → E' l) ≃ ({j : Fin n // j ∈ B} → E' l) × (Fin (n - B.card) → E' l) :=
              (Equiv.piEquivPiSubtypeProd (fun j : Fin n => j ∈ B) (fun _ => E' l)).trans
                ((Equiv.refl _).prodCongr (Equiv.piCongrLeft (fun _ => E' l) (eSub B)))
            rw [← eqE.symm.sum_comp, Fintype.sum_prod_type]
            have hinner (e1 : {j : Fin n // j ∈ B} → E' l) :
                (∑ e2 : Fin (n - B.card) → E' l,
                  if ∀ i ∈ B, eqE.symm (e1, e2) i ∈ E₀ then
                    (4 * c) ^ B.card *
                      ∫ s in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => 1),
                        wt' b (clock' (fun k => eqE.symm (e1, e2) ((eSub B).symm k).val) s)
                  else 0) =
                if ∀ i : {j : Fin n // j ∈ B}, e1 i ∈ E₀ then
                  (4 * c) ^ B.card * ∑ e2 : Fin (n - B.card) → E' l,
                    ∫ s in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => 1), wt' b (clock' e2 s)
                else 0 := by
              have hcond (e2 : Fin (n - B.card) → E' l) :
                  (∀ i ∈ B, eqE.symm (e1, e2) i ∈ E₀) ↔
                  ∀ i : {j : Fin n // j ∈ B}, e1 i ∈ E₀ := by
                constructor
                · intro h i; simpa [eqE] using h i.val i.property
                · intro h i hi; simpa [eqE, hi] using h ⟨i, hi⟩
              split_ifs with h1
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun e2 _ => ?_
                have h2 : ∀ i ∈ B, eqE.symm (e1, e2) i ∈ E₀ := (hcond e2).mpr h1
                rw [ite_eq_left h2]
                have hfun : (fun k => eqE.symm (e1, e2) ((eSub B).symm k).val) = e2 := by
                  funext k
                  have hnb : ((eSub B).symm k).val ∉ B := ((eSub B).symm k).property
                  simp only [eqE, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
                    Equiv.prodCongr_apply, Equiv.piEquivPiSubtypeProd_symm_apply,
                    dite_eq_right hnb]
                  change (Equiv.piCongrLeft (fun _ => E' l) (eSub B)).symm e2 ((eSub B).symm k) = e2 k
                  rw [Equiv.piCongrLeft_symm_apply]
                  simp
                rw [hfun]
              · refine Finset.sum_eq_zero fun e2 _ => ?_
                exact ite_eq_right (fun h2 => h1 ((hcond e2).mp h2))
            have hsum_e1 :
                (∑ e1 : {j : Fin n // j ∈ B} → E' l,
                  if ∀ i : {j : Fin n // j ∈ B}, e1 i ∈ E₀ then
                    (4 * c) ^ B.card * ∑ e2 : Fin (n - B.card) → E' l,
                      ∫ s in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => 1), wt' b (clock' e2 s)
                  else 0) =
                (E₀.card : ℝ) ^ B.card * ((4 * c) ^ B.card * ∑ e2 : Fin (n - B.card) → E' l,
                  ∫ s in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => 1), wt' b (clock' e2 s)) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
              congr 1
              have hcard_fn : (Finset.univ.filter fun e1 : {j : Fin n // j ∈ B} → E' l =>
                  ∀ i, e1 i ∈ E₀).card = E₀.card ^ B.card := by
                let eqS : {e1 : {j : Fin n // j ∈ B} → E' l // ∀ i, e1 i ∈ E₀} ≃
                    ({j : Fin n // j ∈ B} → {x : E' l // x ∈ E₀}) :=
                  { toFun := fun f i => ⟨f.val i, f.property i⟩
                    invFun := fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
                rw [← Fintype.card_subtype, Fintype.card_congr eqS, Fintype.card_fun,
                  Fintype.card_coe, Fintype.card_coe]
              exact_mod_cast hcard_fn
            calc _ = ∑ e1 : {j : Fin n // j ∈ B} → E' l,
                    if ∀ i : {j : Fin n // j ∈ B}, e1 i ∈ E₀ then
                      (4 * c) ^ B.card * ∑ e2 : Fin (n - B.card) → E' l,
                        ∫ s in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => 1), wt' b (clock' e2 s)
                    else 0 := Finset.sum_congr rfl fun e1 _ => hinner e1
              _ = _ := hsum_e1
              _ = _ := by ring
      _ = ∑ k ∈ Finset.range (n + 1), (lam ^ k / (k.factorial : ℝ)) * term (n - k) := by
            have hgrp : ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
                (4 * c) ^ B.card * ((E₀.card : ℝ) ^ B.card *
                  ∑ e' : Fin (n - B.card) → E' l,
                    ∫ s in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => 1), wt' b (clock' e' s)) =
              ∑ k ∈ Finset.range (n + 1),
                (n.choose k : ℝ) * ((4 * c * (E₀.card : ℝ)) ^ k *
                  ∑ e' : Fin (n - k) → E' l,
                    ∫ s in Set.Icc (0 : Fin (n - k) → ℝ) (fun _ => 1), wt' b (clock' e' s)) := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
                (fun B _ => Finset.mem_range.mpr (by
                  have := Finset.card_le_univ B; simp at this; omega))]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hcongr : ∀ B ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun B => B.card = k),
                  (4 * c) ^ B.card * ((E₀.card : ℝ) ^ B.card *
                    ∑ e' : Fin (n - B.card) → E' l,
                      ∫ s in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => 1), wt' b (clock' e' s)) =
                  (4 * c * (E₀.card : ℝ)) ^ k *
                    ∑ e' : Fin (n - k) → E' l,
                      ∫ s in Set.Icc (0 : Fin (n - k) → ℝ) (fun _ => 1), wt' b (clock' e' s) := by
                intro B hB
                rw [(Finset.mem_filter.mp hB).2, mul_pow, mul_pow]; ring
              rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
              congr 1
              have hpc : ((Finset.univ : Finset (Fin n)).powerset.filter (fun B => B.card = k)).card =
                  n.choose k := by
                rw [show (Finset.univ : Finset (Fin n)).powerset.filter (fun B => B.card = k) =
                    Finset.powersetCard k Finset.univ by ext B; simp [Finset.mem_powersetCard],
                  Finset.card_powersetCard, Finset.card_fin]
              exact_mod_cast hpc
            rw [hgrp, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
            have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
                (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
            have hk_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
            have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.factorial_pos (n - k)).ne'
            have hn_ne : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
            dsimp only [lam, term]
            have hpow_a : (a / 2) ^ n = (a / 2) ^ k * (a / 2) ^ (n - k) := by
              rw [← pow_add, Nat.add_sub_cancel' hkn]
            rw [hpow_a]
            field_simp [hk_ne, hnk_ne, hn_ne]
            rw [← hch]
            have : (a / 2) ^ k * (4 * c * (E₀.card : ℝ)) ^ k = (a * 2 * c * (E₀.card : ℝ)) ^ k := by
              rw [← mul_pow]; congr 1; ring
            calc ((a / 2) ^ k * (a / 2) ^ (n - k) * (n.choose k : ℝ) *
                    (4 * c * (E₀.card : ℝ)) ^ k *
                      ∑ e' : Fin (n - k) → E' l,
                        ∫ s in Set.Icc (0 : Fin (n - k) → ℝ) (fun _ => 1), wt' b (clock' e' s)) *
                    (k.factorial : ℝ) * ((n - k).factorial : ℝ)
                = ((a / 2) ^ (n - k) * ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) *
                    ∑ e' : Fin (n - k) → E' l,
                      ∫ s in Set.Icc (0 : Fin (n - k) → ℝ) (fun _ => 1), wt' b (clock' e' s)) *
                    ((a / 2) ^ k * (4 * c * (E₀.card : ℝ)) ^ k) := by ring
              _ = _ := by rw [this]
  have hcauchy : HasSum (fun n : ℕ => ∑ k ∈ Finset.range (n + 1),
      (lam ^ k / (k.factorial : ℝ)) * term (n - k))
      (Real.exp lam * raw' l a b (fun _ => 1)) := by
    have hlam_nn (k : ℕ) : 0 ≤ lam ^ k / (k.factorial : ℝ) := by positivity
    have hnorm1 : Summable fun k : ℕ => ‖lam ^ k / (k.factorial : ℝ)‖ := by
      refine hsum_exp.congr fun k => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hlam_nn k)]
    have hnorm2 : Summable fun m : ℕ => ‖term m‖ := by
      refine hsum_term.congr fun m => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hterm_nn m)]
    have hprod := hasSum_sum_range_mul_of_summable_norm hnorm1 hnorm2
    have hexp : ∑' k : ℕ, lam ^ k / (k.factorial : ℝ) = Real.exp lam := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [show (∑' k : ℕ, lam ^ k / (k.factorial : ℝ)) * (∑' m : ℕ, term m) =
        Real.exp lam * raw' l a b (fun _ => 1) by
      rw [hexp]; simp [raw', term, mul_one]] at hprod
    exact hprod
  have hlhs_nn (n : ℕ) : 0 ≤ (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
      ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
        wt' b (clock' e t) * (1 + c) ^ tickCount E₀ (clock' e t) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ =>
        mul_nonneg (wt'_pos b _).le (by positivity))
  have hsum_lhs := Summable.of_nonneg_of_le hlhs_nn hbound_n hcauchy.summable
  exact (hsum_lhs.tsum_le_tsum hbound_n hcauchy.summable).trans_eq hcauchy.tsum_eq

theorem tick_tail_edges {l : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ) (E₀ : Finset (E' l)) :
    let C₀ : ℝ := 4 * a + 2
    av' l a b (fun w => if C₀ * (E₀.card : ℝ) < (tickCount E₀ w : ℝ) then 1 else 0) ≤
      Real.exp (-2 * (E₀.card : ℝ)) := by
  intro C₀
  have h1 := raw'_weight_subset_le ha.le b E₀ (c := Real.exp 1 - 1)
    (by linarith [Real.one_le_exp zero_le_one])
  have heq_f : (fun w : W' l => (1 + (Real.exp 1 - 1)) ^ tickCount E₀ w) =
      fun w : W' l => Real.exp (tickCount E₀ w : ℝ) := by
    funext w; rw [show 1 + (Real.exp 1 - 1) = Real.exp 1 by ring, ← Real.exp_nat_mul, mul_one]
  rw [heq_f] at h1
  have hZ := raw'_pos l ha b
  have hterm_le (n : ℕ) :
      (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
        ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
          wt' b (clock' e t) *
            (if C₀ * (E₀.card : ℝ) < (tickCount E₀ (clock' e t) : ℝ) then 1 else 0) ≤
      Real.exp (-(C₀ * (E₀.card : ℝ))) *
        ((a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
          ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
            wt' b (clock' e t) * Real.exp (tickCount E₀ (clock' e t) : ℝ)) := by
    have hcoeff_nn : 0 ≤ (a / 2) ^ n / (n.factorial : ℝ) :=
      div_nonneg (pow_nonneg (by linarith) n) (Nat.cast_nonneg _)
    rw [show Real.exp (-(C₀ * (E₀.card : ℝ))) *
          ((a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
            ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
              wt' b (clock' e t) * Real.exp (tickCount E₀ (clock' e t) : ℝ)) =
        (a / 2) ^ n / (n.factorial : ℝ) *
          (Real.exp (-(C₀ * (E₀.card : ℝ))) * ∑ e : Fin n → E' l,
            ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
              wt' b (clock' e t) * Real.exp (tickCount E₀ (clock' e t) : ℝ)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on
      (integrable_wt_mul_tick_fn b e E₀ fun m => if C₀ * (E₀.card : ℝ) < (m : ℝ) then 1 else 0)
      ((integrable_wt_mul_tick_fn b e E₀ fun m => Real.exp (m : ℝ)).const_mul _)
      measurableSet_Icc fun t _ => ?_
    have hpt : (if C₀ * (E₀.card : ℝ) < (tickCount E₀ (clock' e t) : ℝ) then (1 : ℝ) else 0) ≤
        Real.exp (-(C₀ * (E₀.card : ℝ))) * Real.exp (tickCount E₀ (clock' e t) : ℝ) := by
      split_ifs with h
      · rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      · positivity
    have hw := (wt'_pos b (clock' e t)).le
    have := mul_le_mul_of_nonneg_left hpt hw
    linarith
  have hsum_L := raw'_term_summable l a b ha.le zero_le_one
    (F := fun w : W' l => if C₀ * (E₀.card : ℝ) < (tickCount E₀ w : ℝ) then 1 else 0)
    (fun w => by split_ifs <;> norm_num)
  have hsum_R : Summable fun n : ℕ =>
      Real.exp (-(C₀ * (E₀.card : ℝ))) *
        ((a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
          ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
            wt' b (clock' e t) * Real.exp (tickCount E₀ (clock' e t) : ℝ)) := by
    let B : ℝ := (2 * Real.exp (|b| / 2)) ^ V' l
    let g (n : ℕ) : ℝ := Real.exp (-(C₀ * (E₀.card : ℝ))) *
      (B * (a / 2 * (Real.exp 1 * (3 * (V' l : ℝ)))) ^ n / (n.factorial : ℝ))
    refine Summable.of_nonneg_of_le (f := g) (fun n => by
      have h1' : 0 ≤ Real.exp (-(C₀ * (E₀.card : ℝ))) := (Real.exp_pos _).le
      have h2' : 0 ≤ (a / 2) ^ n / (n.factorial : ℝ) :=
        div_nonneg (pow_nonneg (by linarith) n) (Nat.cast_nonneg _)
      have h3' : 0 ≤ ∑ e : Fin n → E' l,
          ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
            wt' b (clock' e t) * Real.exp (tickCount E₀ (clock' e t) : ℝ) :=
        Finset.sum_nonneg fun _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ =>
          mul_nonneg (wt'_pos b _).le (Real.exp_pos _).le
      exact mul_nonneg h1' (mul_nonneg h2' h3')) (fun n => ?_) ?_
    · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hcard : (Fintype.card (Fin n → E' l) : ℝ) = (3 * (V' l : ℝ)) ^ n := by
        simp [E', V', mul_comm]
      have hnull : volume {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 :=
        measure_mono_null (fun t ht => Or.inl ht) (volume_badTimes_zero n 1)
      have hsum_le : ∑ e : Fin n → E' l,
          ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
            wt' b (clock' e t) * Real.exp (tickCount E₀ (clock' e t) : ℝ) ≤
          (3 * (V' l : ℝ)) ^ n * (B * (Real.exp 1) ^ n) := by
        calc ∑ e : Fin n → E' l,
                ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
                  wt' b (clock' e t) * Real.exp (tickCount E₀ (clock' e t) : ℝ)
            ≤ ∑ _e : Fin n → E' l, (B * (Real.exp 1) ^ n) := Finset.sum_le_sum fun e _ => by
              have hmono := MeasureTheory.integral_mono_ae
                (integrable_wt_mul_tick_fn b e E₀ fun m => Real.exp (m : ℝ))
                (integrableOn_const (C := B * (Real.exp 1) ^ n) (by
                  rw [Real.volume_Icc_pi]
                  exact (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top).ne))
                (ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun t ht => by
                  have hinj : Function.Injective t := fun i j he => by by_contra hij; exact ht ⟨i, j, hij, he⟩
                  have htc : tickCount E₀ (clock' e t) ≤ n := by
                    rw [tickCount_clock_of_inj E₀ e t hinj]
                    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
                  have he_le : Real.exp (tickCount E₀ (clock' e t) : ℝ) ≤ (Real.exp 1) ^ n := by
                    rw [← Real.exp_nat_mul, mul_one]
                    exact Real.exp_le_exp.mpr (by exact_mod_cast htc)
                  exact mul_le_mul (wt'_le_bound b _) he_le (Real.exp_pos _).le (by positivity)))
              refine hmono.trans_eq ?_
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
                Real.volume_Icc_pi]
              simp
          _ = (3 * (V' l : ℝ)) ^ n * (B * (Real.exp 1) ^ n) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      calc (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l, _
          ≤ (a / 2) ^ n / (n.factorial : ℝ) * ((3 * (V' l : ℝ)) ^ n * (B * (Real.exp 1) ^ n)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = B * (a / 2 * (Real.exp 1 * (3 * (V' l : ℝ)))) ^ n / (n.factorial : ℝ) := by
            rw [mul_pow, mul_pow, div_pow]; ring
    · have := Real.summable_pow_div_factorial (a / 2 * (Real.exp 1 * (3 * (V' l : ℝ))))
      simpa [g, mul_div_assoc] using (this.mul_left B).mul_left (Real.exp (-(C₀ * (E₀.card : ℝ))))
  have hnum : raw' l a b (fun w => if C₀ * (E₀.card : ℝ) < (tickCount E₀ w : ℝ) then 1 else 0) ≤
      Real.exp (-(C₀ * (E₀.card : ℝ))) * raw' l a b (fun w => Real.exp (tickCount E₀ w : ℝ)) := by
    have := hsum_L.tsum_le_tsum hterm_le hsum_R
    simpa only [raw', tsum_mul_left] using this
  have he_lt : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
  have hstep := hnum.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add] at hstep
  have hexp : -(C₀ * (E₀.card : ℝ)) + 2 * a * (Real.exp 1 - 1) * (E₀.card : ℝ) ≤
      -2 * (E₀.card : ℝ) := by
    have h1' : 2 * a * (Real.exp 1 - 1) ≤ 4 * a := by nlinarith [he_lt, ha]
    have h2' := mul_le_mul_of_nonneg_right h1' (Nat.cast_nonneg (α := ℝ) E₀.card)
    dsimp [C₀]; linarith
  have hfin := hstep.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) hZ.le)
  rw [av', div_le_iff₀ hZ]
  exact hfin

private lemma period_pos_fin' {α : Type} [Fintype α] (σ : Equiv.Perm α) (x : α) :
    0 < Function.minimalPeriod σ x := by
  have h : ∃ i j : ℕ, i < j ∧ (σ ^ i) x = (σ ^ j) x := by
    have hn : ¬ Function.Injective (fun n : ℕ => (σ ^ n) x) := not_injective_infinite_finite _
    obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, he⟩
    · exact ⟨j, i, hgt, he.symm⟩
  obtain ⟨i, j, hlt, he⟩ := h
  have hp : Function.IsPeriodicPt σ (j - i) x := by
    change (σ ^ (j - i)) x = x
    have := congrArg (⇑(σ ^ i)⁻¹) he
    have hmul : (σ ^ i)⁻¹ * (σ ^ j) = σ ^ (j - i) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_natCast]
      congr 1; omega
    simpa [Equiv.Perm.coe_mul, ← hmul] using this.symm
  exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨j - i, by omega, hp⟩

lemma wt'_le_exp_wt'_zero {l : ℕ} (b : ℝ) (w : W' l) :
    wt' b w ≤ Real.exp (|b| * (V' l : ℝ) / 2) * wt' 0 w := by
  rw [wt'_eq_weight, wt'_eq_weight, FTOD.weight, FTOD.weight]
  have h0 : ∏ x : X' l, (2 * Real.cosh (0 * (Function.minimalPeriod (perm' w) x : ℝ) / 2)) ^
      ((1 : ℝ) / Function.minimalPeriod (perm' w) x) =
      ∏ x : X' l, (2 : ℝ) ^ ((1 : ℝ) / Function.minimalPeriod (perm' w) x) :=
    Finset.prod_congr rfl fun x _ => by simp
  rw [h0]
  have hexp : Real.exp (|b| * (V' l : ℝ) / 2) = ∏ _x : X' l, Real.exp (|b| / 2) := by
    rw [Finset.prod_const, Finset.card_univ, show Fintype.card (X' l) = V' l by simp [X', V'],
      ← Real.exp_nat_mul]
    congr 1; ring
  rw [hexp, ← Finset.prod_mul_distrib]
  gcongr with x
  set L := Function.minimalPeriod (perm' w) x
  have hL : 0 < L := period_pos_fin' (perm' w) x
  have hcb := (cosh_two_bounds b (L : ℝ) (Nat.cast_nonneg _)).2
  calc (2 * Real.cosh (b * (L : ℝ) / 2)) ^ ((1 : ℝ) / (L : ℝ))
      ≤ (2 * Real.exp (|b| * (L : ℝ) / 2)) ^ ((1 : ℝ) / (L : ℝ)) :=
        Real.rpow_le_rpow (by linarith [Real.one_le_cosh (b * (L : ℝ) / 2)]) hcb (by positivity)
    _ = Real.exp (|b| / 2) * (2 : ℝ) ^ ((1 : ℝ) / (L : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm]
        congr 2; field_simp [show (L : ℝ) ≠ 0 by exact_mod_cast hL.ne']

/-- Helper: `raw' l a b` of any nonnegative bounded function is nonnegative. -/
lemma raw'_nonneg {l : ℕ} {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {F : W' l → ℝ} (hF : ∀ w, 0 ≤ F w) :
    0 ≤ raw' l a b F :=
  tsum_nonneg fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => mul_nonneg (wt'_pos b _).le (hF _))

/-- Helper: `raw'` of `tickCount univ` is summable and bounded by `12 * β * V' l * raw' l β 0 1`. -/
lemma raw'_tickCount_le {l : ℕ} {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℕ => (β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
      ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * (n : ℝ)) ∧
    (∑' n : ℕ, (β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
      ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * (n : ℝ)) ≤
      12 * β * (V' l : ℝ) * raw' l β 0 (fun _ => 1) := by
  have hVp : (0 : ℝ) < (V' l : ℝ) := by dsimp [V']; positivity
  let c : ℝ := 1 / (6 * β * (V' l : ℝ))
  have hc : 0 < c := by positivity
  have h1 := raw'_weight_subset_le hβ.le 0 (Finset.univ : Finset (E' l)) hc.le
  have hcardU : ((Finset.univ : Finset (E' l)).card : ℝ) = 3 * (V' l : ℝ) := by
    simp [E', V', mul_comm]
  rw [hcardU, show 2 * β * c * (3 * (V' l : ℝ)) = 1 by dsimp [c]; field_simp [hβ.ne', hVp.ne']; ring] at h1
  have hsum_pow : Summable fun n : ℕ => (β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
      ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
        wt' 0 (clock' e t) * (1 + c) ^ tickCount Finset.univ (clock' e t) := by
    let B : ℝ := (2 * Real.exp (|(0 : ℝ)| / 2)) ^ V' l
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ =>
        mul_nonneg (wt'_pos 0 _).le (by positivity))) (fun n => ?_)
      (by
        have := Real.summable_pow_div_factorial (β / 2 * ((1 + c) * (3 * (V' l : ℝ))))
        simpa [mul_div_assoc] using this.mul_left B)
    have hcard : (Fintype.card (Fin n → E' l) : ℝ) = (3 * (V' l : ℝ)) ^ n := by
      simp [E', V', mul_comm]
    have hnull : volume {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 :=
      measure_mono_null (fun t ht => Or.inl ht) (volume_badTimes_zero n 1)
    have hsum_le : ∑ e : Fin n → E' l,
        ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
          wt' 0 (clock' e t) * (1 + c) ^ tickCount Finset.univ (clock' e t) ≤
        (3 * (V' l : ℝ)) ^ n * (B * (1 + c) ^ n) := by
      calc _ ≤ ∑ _e : Fin n → E' l, (B * (1 + c) ^ n) := Finset.sum_le_sum fun e _ => by
            have hmono := MeasureTheory.integral_mono_ae
              (integrable_wt_mul_tick_fn 0 e Finset.univ fun m => (1 + c) ^ m)
              (integrableOn_const (C := B * (1 + c) ^ n) (by
                rw [Real.volume_Icc_pi]
                exact (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top).ne))
              (ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun t ht => by
                have hinj : Function.Injective t := fun i j he => by by_contra hij; exact ht ⟨i, j, hij, he⟩
                have htc : tickCount Finset.univ (clock' e t) ≤ n := by
                  rw [tickCount_clock_of_inj Finset.univ e t hinj]
                  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
                exact mul_le_mul (wt'_le_bound 0 _)
                  (pow_le_pow_right₀ (by linarith) htc) (by positivity) (by positivity)))
            refine hmono.trans_eq ?_
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
              Real.volume_Icc_pi]; simp
        _ = (3 * (V' l : ℝ)) ^ n * (B * (1 + c) ^ n) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    calc _ ≤ (β / 2) ^ n / (n.factorial : ℝ) * ((3 * (V' l : ℝ)) ^ n * (B * (1 + c) ^ n)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = B * (β / 2 * ((1 + c) * (3 * (V' l : ℝ)))) ^ n / (n.factorial : ℝ) := by
          rw [mul_pow, mul_pow, mul_pow, div_pow]; ring
      _ = B * ((β / 2 * ((1 + c) * (3 * ((l : ℝ) + 3) ^ 3))) ^ n / (n.factorial : ℝ)) := by
          dsimp [V']; push_cast; ring
  have hsum_1 := raw'_term_summable l β 0 hβ.le zero_le_one (F := fun _ => 1) (fun _ => by norm_num)
  have hterm_le (n : ℕ) :
      (β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
        ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * (1 + c * (n : ℝ)) ≤
      (β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
        ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
          wt' 0 (clock' e t) * (1 + c) ^ tickCount Finset.univ (clock' e t) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by positivity)
    have hnull : volume {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 :=
      measure_mono_null (fun t ht => Or.inl ht) (volume_badTimes_zero n 1)
    refine MeasureTheory.integral_mono_ae
      ((integrable_wt_clock 0 e).mul_const _)
      (integrable_wt_mul_tick_fn 0 e Finset.univ fun m => (1 + c) ^ m)
      (ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun t ht => ?_))
    have hinj : Function.Injective t := fun i j he => by by_contra hij; exact ht ⟨i, j, hij, he⟩
    have htc : tickCount Finset.univ (clock' e t) = n := by
      rw [tickCount_clock_of_inj Finset.univ e t hinj]; simp
    dsimp only
    rw [htc]
    refine mul_le_mul_of_nonneg_left ?_ (wt'_pos 0 _).le
    have hbern : ∀ m : ℕ, 1 + (m : ℝ) * c ≤ (1 + c) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        push_cast; rw [pow_succ]
        have hmc : 0 ≤ (m : ℝ) * c * c := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hc.le) hc.le
        nlinarith [ihm, hc, hmc]
    linarith [hbern n]
  have hsum_n : Summable fun n : ℕ => (β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
      ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * (n : ℝ) := by
    have hsum_lin : Summable fun n : ℕ => (β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
        ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * (1 + c * (n : ℝ)) :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ =>
          mul_nonneg (wt'_pos 0 _).le (by positivity))) hterm_le hsum_pow
    have hdiff := (hsum_lin.sub hsum_1).mul_left c⁻¹
    refine hdiff.congr fun n => ?_
    simp only [mul_one, mul_add, MeasureTheory.integral_add (integrable_wt_clock 0 _)
      ((integrable_wt_clock 0 _).mul_const _), Finset.sum_add_distrib, mul_add, add_sub_cancel_left]
    rw [show (∑ e : Fin n → E' l, ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
          wt' 0 (clock' e t) * (c * (n : ℝ))) =
        c * ∑ e : Fin n → E' l, ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
          wt' 0 (clock' e t) * (n : ℝ) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)]
    field_simp [hc.ne']
    have hswap : (∑ e : Fin n → E' l, ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
          wt' 0 (clock' e t) * (n : ℝ)) =
        ∑ e : Fin n → E' l, ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
          (n : ℝ) * wt' 0 (clock' e t) :=
      Finset.sum_congr rfl fun e _ =>
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
    rw [hswap]
  refine ⟨hsum_n, ?_⟩
  have hts : raw' l β 0 (fun _ => 1) + c * (∑' n : ℕ, (β / 2) ^ n / (n.factorial : ℝ) *
      ∑ e : Fin n → E' l, ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
        wt' 0 (clock' e t) * (n : ℝ)) ≤
      Real.exp 1 * raw' l β 0 (fun _ => 1) := by
    have hsum_lin : Summable fun n : ℕ => (β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
        ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * (1 + c * (n : ℝ)) :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ =>
          mul_nonneg (wt'_pos 0 _).le (by positivity))) hterm_le hsum_pow
    have hle := (hsum_lin.tsum_le_tsum hterm_le hsum_pow).trans h1
    have hsplit : (∑' n : ℕ, (β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
        ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * (1 + c * (n : ℝ))) =
      raw' l β 0 (fun _ => 1) + c * (∑' n : ℕ, (β / 2) ^ n / (n.factorial : ℝ) *
        ∑ e : Fin n → E' l, ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
          wt' 0 (clock' e t) * (n : ℝ)) := by
      dsimp only [raw']
      rw [← tsum_mul_left, ← hsum_1.tsum_add (hsum_n.mul_left c)]
      refine tsum_congr fun n => ?_
      simp only [mul_one, mul_add, MeasureTheory.integral_add (integrable_wt_clock 0 _)
        ((integrable_wt_clock 0 _).mul_const _), Finset.sum_add_distrib, mul_add]
      congr 1
      rw [show c * ((β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
            ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * (n : ℝ)) =
          (β / 2) ^ n / (n.factorial : ℝ) * (c * ∑ e : Fin n → E' l,
            ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * (n : ℝ)) by ring]
      refine congrArg ((β / 2) ^ n / (n.factorial : ℝ) * ·) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
    rwa [hsplit] at hle
  have he2 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
  have hcle : c * (∑' n : ℕ, (β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
      ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * (n : ℝ)) ≤
      2 * raw' l β 0 (fun _ => 1) := by
    nlinarith [hts, he2, raw'_pos l hβ 0]
  have := mul_le_mul_of_nonneg_left hcle (show 0 ≤ c⁻¹ by positivity)
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this
  refine this.trans_eq ?_
  dsimp [c]; field_simp [hβ.ne', hVp.ne']; ring

/-- Parameter transfer: for every `β > 0` and `η > 0`, there exists `δ > 0` such that
whenever `|a - β| ≤ δ` (`a > 0`) and `|b| ≤ δ`, any bounded measurable `[0,1]` event `E` satisfies
`av' l a b E ≤ exp(η * V' l) * av' l β 0 E + exp(-2 * V' l)` uniformly in `l`. -/
theorem param_transfer_le {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ min 1 (β / 2) ∧
      ∀ (l : ℕ) (a b : ℝ) (E : W' l → ℝ),
        0 < a → |a - β| ≤ δ → |b| ≤ δ →
        (∀ w, 0 ≤ E w ∧ E w ≤ 1) →
        (∀ n (e : Fin n → E' l), Measurable (fun t : Fin n → ℝ => E (clock' e t))) →
        av' l a b E ≤ Real.exp (η * (V' l : ℝ)) * av' l β 0 E + Real.exp (-2 * (V' l : ℝ)) := by
  let C₀ : ℝ := 4 * (β + 1) + 2
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  let δ : ℝ := min (min 1 (β / 2)) (η / (3 * C₀ / β + 25))
  have hδ_pos : 0 < δ := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  have hδ_min : δ ≤ min 1 (β / 2) := min_le_left _ _
  have hδ_η : (3 * C₀ / β + 25) * δ ≤ η := by
    have := (le_div_iff₀ (by positivity : 0 < 3 * C₀ / β + 25)).mp
      (min_le_right _ _ : δ ≤ η / (3 * C₀ / β + 25))
    linarith
  refine ⟨δ, hδ_pos, hδ_min, fun l a b E ha hab hb hE hEm => ?_⟩
  have ha_hi : a ≤ β + 1 := by linarith [(abs_le.mp hab).2, hδ_min.trans (min_le_left _ _)]
  have ha_lo : β / 2 ≤ a := by linarith [(abs_le.mp hab).1, hδ_min.trans (min_le_right _ _)]
  have hCa : 4 * a + 2 ≤ C₀ := by dsimp [C₀]; linarith
  have hcardU : ((Finset.univ : Finset (E' l)).card : ℝ) = 3 * (V' l : ℝ) := by
    simp [E', V', mul_comm]
  let bad (w : W' l) : ℝ := if C₀ * ((Finset.univ : Finset (E' l)).card : ℝ) <
      (tickCount Finset.univ w : ℝ) then 1 else 0
  have hbad_b (w : W' l) : 0 ≤ bad w ∧ bad w ≤ 1 := by
    dsimp only [bad]
    split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hbad_int (b' : ℝ) (n : ℕ) (e : Fin n → E' l) :
      IntegrableOn (fun t : Fin n → ℝ => wt' b' (clock' e t) * bad (clock' e t))
        (Set.Icc (0 : Fin n → ℝ) (fun _ => 1)) :=
    integrable_wt_mul_tick_fn b' e Finset.univ fun m =>
      if C₀ * ((Finset.univ : Finset (E' l)).card : ℝ) < (m : ℝ) then 1 else 0
  have hE_int (b' : ℝ) (n : ℕ) (e : Fin n → E' l) :
      IntegrableOn (fun t : Fin n → ℝ => wt' b' (clock' e t) * E (clock' e t))
        (Set.Icc (0 : Fin n → ℝ) (fun _ => 1)) :=
    integrable_wt_mul_of_meas b' e (fun w => by rw [abs_of_nonneg (hE w).1]; exact (hE w).2) (hEm n e)
  have hgood_int (b' : ℝ) (n : ℕ) (e : Fin n → E' l) :
      IntegrableOn (fun t : Fin n → ℝ => wt' b' (clock' e t) * (E (clock' e t) * (1 - bad (clock' e t))))
        (Set.Icc (0 : Fin n → ℝ) (fun _ => 1)) := by
    let k0 : ℕ := (Finset.univ.filter fun i : Fin n => e i ∈ (Finset.univ : Finset (E' l))).card
    have hnull : volume {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 :=
      measure_mono_null (fun t ht => Or.inl ht) (volume_badTimes_zero n 1)
    have hae : (fun t : Fin n → ℝ => wt' b' (clock' e t) * (E (clock' e t) * (1 - bad (clock' e t)))) =ᵐ[
        volume.restrict (Set.Icc (0 : Fin n → ℝ) (fun _ => 1))]
        fun t => (1 - if C₀ * ((Finset.univ : Finset (E' l)).card : ℝ) < (k0 : ℝ) then (1 : ℝ) else 0) *
          (wt' b' (clock' e t) * E (clock' e t)) := by
      refine ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun t ht => ?_)
      have hinj : Function.Injective t := fun i j he => by by_contra hij; exact ht ⟨i, j, hij, he⟩
      simp only [bad, tickCount_clock_of_inj Finset.univ e t hinj, k0]; ring
    exact ((hE_int b' n e).const_mul _).congr hae.symm
  have hbad_tail : av' l a b bad ≤ Real.exp (-2 * (V' l : ℝ)) := by
    have h1 := tick_tail_edges ha b (Finset.univ : Finset (E' l))
    rw [hcardU] at h1
    let badA (w : W' l) : ℝ := if (4 * a + 2) * ((Finset.univ : Finset (E' l)).card : ℝ) <
        (tickCount Finset.univ w : ℝ) then 1 else 0
    have hbadA_b (w : W' l) : 0 ≤ badA w ∧ badA w ≤ 1 := by
      dsimp only [badA]
      split_ifs <;> exact ⟨by norm_num, by norm_num⟩
    have hmono := av'_mono (G := badA) ha b zero_le_one
      (fun w => by rw [abs_of_nonneg (hbad_b w).1]; exact (hbad_b w).2)
      (fun w => by rw [abs_of_nonneg (hbadA_b w).1]; exact (hbadA_b w).2)
      (fun w => by
        dsimp only [bad, badA]
        split_ifs with h1' h2'
        · exact le_rfl
        · exfalso; exact h2' (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCa (Nat.cast_nonneg _)) h1')
        · norm_num
        · exact le_rfl)
      (hbad_int b)
      (fun n e => integrable_wt_mul_tick_fn b e Finset.univ fun m =>
        if (4 * a + 2) * ((Finset.univ : Finset (E' l)).card : ℝ) < (m : ℝ) then 1 else 0)
    have hexp_le : Real.exp (-2 * (3 * (V' l : ℝ))) ≤ Real.exp (-2 * (V' l : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (V' l)])
    have hbadA_eq : badA = fun w : W' l =>
        if (4 * a + 2) * (3 * (V' l : ℝ)) < (tickCount Finset.univ w : ℝ) then 1 else 0 :=
      funext fun w => by dsimp only [badA]; rw [hcardU]
    have h1' : av' l a b badA ≤ Real.exp (-2 * (3 * (V' l : ℝ))) := by
      rw [hbadA_eq]; exact h1
    exact hmono.trans (h1'.trans hexp_le)
  have hgood_num : raw' l a b (fun w => E w * (1 - bad w)) ≤
      Real.exp ((3 * C₀ / β + 1) * δ * (V' l : ℝ)) * raw' l β 0 E := by
    have hsum_L := raw'_term_summable l a b ha.le zero_le_one
      (F := fun w => E w * (1 - bad w))
      (fun w => by
        have hb0 := hbad_b w
        rw [abs_of_nonneg (mul_nonneg (hE w).1 (by linarith))]
        nlinarith [(hE w).1, (hE w).2, hb0.1, hb0.2])
    have hsum_R := (raw'_term_summable l β 0 hβ.le zero_le_one
      (F := E) (fun w => by rw [abs_of_nonneg (hE w).1]; exact (hE w).2)).mul_left
      (Real.exp ((3 * C₀ / β + 1) * δ * (V' l : ℝ)))
    dsimp only [raw']
    rw [← tsum_mul_left]
    refine hsum_L.tsum_le_tsum (fun n => ?_) hsum_R
    by_cases hn : C₀ * (3 * (V' l : ℝ)) < (n : ℝ)
    · have hz : ∀ e : Fin n → E' l,
          ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
            wt' b (clock' e t) * (E (clock' e t) * (1 - bad (clock' e t))) = 0 := fun e => by
        have hnull : volume {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 :=
          measure_mono_null (fun t ht => Or.inl ht) (volume_badTimes_zero n 1)
        refine MeasureTheory.integral_eq_zero_of_ae (ae_restrict_of_ae
          (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun t ht => ?_))
        have hinj : Function.Injective t := fun i j he => by by_contra hij; exact ht ⟨i, j, hij, he⟩
        have htc : tickCount Finset.univ (clock' e t) = n := by
          rw [tickCount_clock_of_inj Finset.univ e t hinj]; simp
        have hb1 : bad (clock' e t) = 1 := by
          dsimp only [bad]; rw [htc, hcardU, ite_eq_left hn]
        dsimp only [Pi.zero_apply]
        rw [hb1]; ring
      simp only [hz, Finset.sum_const_zero, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Icc
          fun _ _ => mul_nonneg (wt'_pos 0 _).le (hE _).1))
    · push Not at hn
      have ha_pow : (a / 2) ^ n ≤ Real.exp (3 * C₀ / β * δ * (V' l : ℝ)) * (β / 2) ^ n := by
        have hr : a / β ≤ Real.exp (δ / β) := by
          calc a / β = 1 + (a - β) / β := by field_simp [hβ.ne']; ring
            _ ≤ 1 + δ / β := by linarith [div_le_div_of_nonneg_right (abs_le.mp hab).2 hβ.le]
            _ ≤ Real.exp (δ / β) := by linarith [Real.add_one_le_exp (δ / β)]
        have hp : (a / β) ^ n ≤ Real.exp (3 * C₀ / β * δ * (V' l : ℝ)) := by
          calc (a / β) ^ n ≤ (Real.exp (δ / β)) ^ n := pow_le_pow_left₀ (by positivity) hr n
            _ = Real.exp ((n : ℝ) * (δ / β)) := (Real.exp_nat_mul _ _).symm
            _ ≤ Real.exp (3 * C₀ / β * δ * (V' l : ℝ)) := Real.exp_le_exp.mpr (by
                have h1 := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ δ / β)
                have h2 : C₀ * (3 * (V' l : ℝ)) * (δ / β) = 3 * C₀ / β * δ * (V' l : ℝ) := by ring
                linarith)
        rw [show (a / 2) ^ n = (a / β) ^ n * (β / 2) ^ n by
          rw [← mul_pow]; congr 1; field_simp [hβ.ne']]
        exact mul_le_mul_of_nonneg_right hp (by positivity)
      have hwt_e (e : Fin n → E' l) :
          ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
            wt' b (clock' e t) * (E (clock' e t) * (1 - bad (clock' e t))) ≤
          Real.exp (δ * (V' l : ℝ)) *
            ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * E (clock' e t) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_mono_on (hgood_int b n e) ((hE_int 0 n e).const_mul _)
          measurableSet_Icc fun t _ => ?_
        have h1m : E (clock' e t) * (1 - bad (clock' e t)) ≤ E (clock' e t) := by
          nlinarith [(hE (clock' e t)).1, (hbad_b (clock' e t)).1]
        have hwt : wt' b (clock' e t) ≤ Real.exp (δ * (V' l : ℝ)) * wt' 0 (clock' e t) :=
          (wt'_le_exp_wt'_zero b (clock' e t)).trans
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
              have h1 : |b| * (V' l : ℝ) / 2 ≤ δ * (V' l : ℝ) / 2 := by
                nlinarith [hb, Nat.cast_nonneg (α := ℝ) (V' l)]
              have h2 : 0 ≤ δ * (V' l : ℝ) / 2 := by positivity
              linarith)) (wt'_pos 0 _).le)
        calc wt' b (clock' e t) * (E (clock' e t) * (1 - bad (clock' e t)))
            ≤ wt' b (clock' e t) * E (clock' e t) :=
              mul_le_mul_of_nonneg_left h1m (wt'_pos b _).le
          _ ≤ (Real.exp (δ * (V' l : ℝ)) * wt' 0 (clock' e t)) * E (clock' e t) :=
              mul_le_mul_of_nonneg_right hwt (hE _).1
          _ = Real.exp (δ * (V' l : ℝ)) * (wt' 0 (clock' e t) * E (clock' e t)) := by ring
      have hsum_e := (Finset.sum_le_sum (s := Finset.univ) fun e _ => hwt_e e).trans_eq
        (Finset.mul_sum Finset.univ _ _).symm
      have hsum_nn : 0 ≤ ∑ e : Fin n → E' l,
          ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * E (clock' e t) :=
        Finset.sum_nonneg fun _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Icc
          fun _ _ => mul_nonneg (wt'_pos 0 _).le (hE _).1
      calc (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l, _
          ≤ (Real.exp (3 * C₀ / β * δ * (V' l : ℝ)) * (β / 2) ^ n) / (n.factorial : ℝ) *
              (Real.exp (δ * (V' l : ℝ)) * ∑ e : Fin n → E' l,
                ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * E (clock' e t)) :=
            mul_le_mul (div_le_div_of_nonneg_right ha_pow (Nat.cast_nonneg _)) hsum_e
              (Finset.sum_nonneg fun e _ => MeasureTheory.setIntegral_nonneg measurableSet_Icc
                fun t _ => mul_nonneg (wt'_pos b (clock' e t)).le (mul_nonneg (hE (clock' e t)).1 (by
                  linarith [(hbad_b (clock' e t)).2]))) (by positivity)
        _ = (Real.exp (3 * C₀ / β * δ * (V' l : ℝ)) * Real.exp (δ * (V' l : ℝ))) *
              ((β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
                ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * E (clock' e t)) := by
            ring
        _ = Real.exp ((3 * C₀ / β + 1) * δ * (V' l : ℝ)) * _ := by
            rw [← Real.exp_add]; congr 2; ring
  have hden_lb : raw' l β 0 (fun _ => 1) ≤ Real.exp (24 * δ * (V' l : ℝ)) * raw' l a b (fun _ => 1) := by
    have hZβ := raw'_pos l hβ 0
    have hr_pos : 0 < a / β := div_pos ha hβ
    have hinv_le : β / a ≤ Real.exp (2 * δ / β) := by
      have h1 : β / a = 1 + (β - a) / a := by field_simp [ha.ne']; ring
      have h2 : (β - a) / a ≤ 2 * δ / β := by
        have hba : β - a ≤ δ := by linarith [(abs_le.mp hab).1]
        by_cases hpos : 0 ≤ β - a
        · calc (β - a) / a ≤ δ / (β / 2) := by
                exact (div_le_div_of_nonneg_right hba ha.le).trans
                  (div_le_div_of_nonneg_left hδ_pos.le (by positivity) ha_lo)
            _ = 2 * δ / β := by ring
        · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le).trans (by positivity)
      linarith [Real.add_one_le_exp (2 * δ / β)]
    have hlog_le : -Real.log (a / β) ≤ 2 * δ / β := by
      rw [← Real.log_inv, inv_div]
      calc Real.log (β / a) ≤ Real.log (Real.exp (2 * δ / β)) :=
            Real.log_le_log (div_pos hβ ha) hinv_le
        _ = 2 * δ / β := Real.log_exp _
    obtain ⟨hsum_n, hEn_le⟩ := raw'_tickCount_le (l := l) hβ
    have hsum_β := raw'_term_summable l β 0 hβ.le zero_le_one (F := fun _ => 1) (fun _ => by norm_num)
    have hsum_ab := raw'_term_summable l a b ha.le zero_le_one (F := fun _ => 1) (fun _ => by norm_num)
    let μ : ℝ := (∑' n : ℕ, (β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
      ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * (n : ℝ)) /
      raw' l β 0 (fun _ => 1)
    have hμ_le : μ ≤ 12 * β * (V' l : ℝ) := (div_le_iff₀ hZβ).mpr hEn_le
    -- Pointwise tangent line at μ: exp(s * (n - μ)) ≥ 1 + s * (n - μ), i.e., (a/β)^n ≥ (a/β)^μ * (1 + log(a/β) * (n - μ))
    let s : ℝ := Real.log (a / β)
    have htan (n : ℕ) : (a / β) ^ μ * (1 + s * ((n : ℝ) - μ)) ≤ (a / β) ^ n := by
      have hl : (a / β) ^ n = Real.exp (s * (n : ℝ)) := by
        rw [Real.exp_mul, Real.exp_log hr_pos, Real.rpow_natCast]
      have hm : (a / β) ^ μ = Real.exp (s * μ) := by
        rw [Real.rpow_def_of_pos hr_pos]
      rw [hl, hm, show Real.exp (s * (n : ℝ)) = Real.exp (s * μ) * Real.exp (s * ((n : ℝ) - μ)) by
        rw [← Real.exp_add]; congr 1; ring]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (s * ((n : ℝ) - μ))])
        (Real.exp_pos _).le
    have hsum_lin : Summable fun n : ℕ =>
        (a / β) ^ μ * ((1 - s * μ) * ((β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
          ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * 1) +
        s * ((β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
          ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * (n : ℝ))) :=
      (((hsum_β.mul_left (1 - s * μ)).add (hsum_n.mul_left s)).mul_left ((a / β) ^ μ))
    have hterm_j (n : ℕ) :
        (a / β) ^ μ * ((1 - s * μ) * ((β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
          ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * 1) +
        s * ((β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
          ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * (n : ℝ))) ≤
        (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
          ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' b (clock' e t) * 1 := by
      have hL : (a / β) ^ μ * ((1 - s * μ) * ((β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
            ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * 1) +
          s * ((β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
            ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * (n : ℝ))) =
          ((a / β) ^ μ * (1 + s * ((n : ℝ) - μ))) * ((β / 2) ^ n / (n.factorial : ℝ) *
            ∑ e : Fin n → E' l, ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t)) := by
        simp only [mul_one]
        have hsn : (∑ e : Fin n → E' l, ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
            wt' 0 (clock' e t) * (n : ℝ)) =
            (n : ℝ) * ∑ e : Fin n → E' l, ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
              wt' 0 (clock' e t) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
          rw [← MeasureTheory.integral_const_mul]
          exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
        rw [hsn]; ring
      rw [hL]
      have hnn : 0 ≤ (β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
          ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
          MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => (wt'_pos 0 _).le)
      calc _ ≤ (a / β) ^ n * ((β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
              ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t)) :=
            mul_le_mul_of_nonneg_right (htan n) hnn
        _ = (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
              ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) := by
            rw [← mul_assoc]; congr 1
            rw [show (a / β) ^ n * ((β / 2) ^ n / (n.factorial : ℝ)) =
                ((a / β) * (β / 2)) ^ n / (n.factorial : ℝ) by rw [mul_pow]; ring]
            congr 2; field_simp [hβ.ne']
        _ ≤ (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
              ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' b (clock' e t) * 1 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by positivity)
            simp_rw [mul_one]
            exact MeasureTheory.setIntegral_mono_on (integrable_wt_clock 0 e) (integrable_wt_clock b e)
              measurableSet_Icc fun _ _ => wt'_ge_wt'_zero b _
    have hts := hsum_lin.tsum_le_tsum hterm_j hsum_ab
    have hL_eq : (∑' n : ℕ, (a / β) ^ μ * ((1 - s * μ) * ((β / 2) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → E' l, ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * 1) +
        s * ((β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
          ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * (n : ℝ)))) =
      (a / β) ^ μ * raw' l β 0 (fun _ => 1) := by
      rw [tsum_mul_left, (hsum_β.mul_left (1 - s * μ)).tsum_add (hsum_n.mul_left s),
        tsum_mul_left, tsum_mul_left]
      have hμ_eq : ∑' n : ℕ, (β / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
          ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' 0 (clock' e t) * (n : ℝ) =
          μ * raw' l β 0 (fun _ => 1) := by
        dsimp [μ]; rw [div_mul_cancel₀ _ hZβ.ne']
      rw [hμ_eq]; dsimp only [raw']; ring
    rw [hL_eq] at hts
    have hpow_lb : Real.exp (-(24 * δ * (V' l : ℝ))) ≤ (a / β) ^ μ := by
      rw [Real.rpow_def_of_pos hr_pos]
      refine Real.exp_le_exp.mpr ?_
      have hμ_nn : 0 ≤ μ := div_nonneg (tsum_nonneg fun _ => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Icc
          fun _ _ => mul_nonneg (wt'_pos 0 _).le (Nat.cast_nonneg _))) hZβ.le
      calc -(24 * δ * (V' l : ℝ)) = -(2 * δ / β * (12 * β * (V' l : ℝ))) := by
            field_simp [hβ.ne']; ring
        _ ≤ -(2 * δ / β * μ) := by
              have h2δ : 0 ≤ 2 * δ / β := by positivity
              linarith [mul_le_mul_of_nonneg_left hμ_le h2δ]
        _ = (-2 * δ / β) * μ := by ring
        _ ≤ Real.log (a / β) * μ := mul_le_mul_of_nonneg_right
              (by rw [show -2 * δ / β = -(2 * δ / β) by ring]; linarith [hlog_le]) hμ_nn
    have hmul := mul_le_mul_of_nonneg_left hts (Real.exp_pos (24 * δ * (V' l : ℝ))).le
    calc raw' l β 0 (fun _ => 1)
        = Real.exp (24 * δ * (V' l : ℝ)) * (Real.exp (-(24 * δ * (V' l : ℝ))) *
            raw' l β 0 (fun _ => 1)) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (24 * δ * (V' l : ℝ)) * ((a / β) ^ μ * raw' l β 0 (fun _ => 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_lb hZβ.le) (Real.exp_pos _).le
      _ ≤ Real.exp (24 * δ * (V' l : ℝ)) * raw' l a b (fun _ => 1) := hmul
  have hZa := raw'_pos l ha b
  have hZβ := raw'_pos l hβ 0
  have hEβ_nn : 0 ≤ raw' l β 0 E := raw'_nonneg hβ.le 0 fun w => (hE w).1
  have hgood_av : av' l a b (fun w => E w * (1 - bad w)) ≤
      Real.exp (η * (V' l : ℝ)) * av' l β 0 E := by
    rw [av', av', div_le_iff₀ hZa]
    have h2 : raw' l β 0 E = av' l β 0 E * raw' l β 0 (fun _ => 1) := by
      rw [av', div_mul_cancel₀ _ hZβ.ne']
    calc raw' l a b (fun w => E w * (1 - bad w))
        ≤ Real.exp ((3 * C₀ / β + 1) * δ * (V' l : ℝ)) * raw' l β 0 E := hgood_num
      _ = Real.exp ((3 * C₀ / β + 1) * δ * (V' l : ℝ)) *
            (av' l β 0 E * raw' l β 0 (fun _ => 1)) := by rw [h2]
      _ ≤ Real.exp ((3 * C₀ / β + 1) * δ * (V' l : ℝ)) *
            (av' l β 0 E * (Real.exp (24 * δ * (V' l : ℝ)) * raw' l a b (fun _ => 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hden_lb (div_nonneg hEβ_nn hZβ.le))
            (Real.exp_pos _).le
      _ = Real.exp (((3 * C₀ / β + 25) * δ) * (V' l : ℝ)) *
            (av' l β 0 E * raw' l a b (fun _ => 1)) := by
          rw [show Real.exp ((3 * C₀ / β + 1) * δ * (V' l : ℝ)) *
                (av' l β 0 E * (Real.exp (24 * δ * (V' l : ℝ)) * raw' l a b (fun _ => 1))) =
              (Real.exp ((3 * C₀ / β + 1) * δ * (V' l : ℝ)) * Real.exp (24 * δ * (V' l : ℝ))) *
                (av' l β 0 E * raw' l a b (fun _ => 1)) by ring, ← Real.exp_add]
          congr 2; ring
      _ ≤ Real.exp (η * (V' l : ℝ)) * (av' l β 0 E * raw' l a b (fun _ => 1)) :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hδ_η (Nat.cast_nonneg _)))
            (mul_nonneg (div_nonneg hEβ_nn hZβ.le) hZa.le)
      _ = Real.exp (η * (V' l : ℝ)) * av' l β 0 E * raw' l a b (fun _ => 1) := by ring
  have hsplit_av : av' l a b E ≤ av' l a b (fun w => E w * (1 - bad w)) + av' l a b bad := by
    rw [av', av', av', ← add_div]
    refine div_le_div_of_nonneg_right ?_ hZa.le
    rw [← raw'_add ha.le b zero_le_one
      (fun w => by
        have hb0 := hbad_b w
        rw [abs_of_nonneg (mul_nonneg (hE w).1 (by linarith))]
        nlinarith [(hE w).1, (hE w).2, hb0.1, hb0.2])
      (fun w => by rw [abs_of_nonneg (hbad_b w).1]; exact (hbad_b w).2)
      (hgood_int b) (hbad_int b)]
    refine raw'_mono ha.le b (M := 2) (by norm_num)
      (fun w => by rw [abs_of_nonneg (hE w).1]; linarith [(hE w).2])
      (fun w => by
        have hb0 := hbad_b w
        rw [abs_of_nonneg (add_nonneg (mul_nonneg (hE w).1 (by linarith)) hb0.1)]
        nlinarith [(hE w).1, (hE w).2, hb0.1, hb0.2])
      (fun w => by nlinarith [(hE w).2, (hbad_b w).1])
      (hE_int b)
      (fun n e => by
        have h := (hgood_int b n e).add (hbad_int b n e)
        exact h.congr_fun (fun t _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Icc)
  exact hsplit_av.trans (add_le_add hgood_av hbad_tail)

end FCCC.CB
end
