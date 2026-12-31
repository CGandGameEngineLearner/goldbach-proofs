import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.MassAndArcs

/-
Positive-mass concentration (bigMass_le_eta, bigMass_ge_eta), infinite
positive cycles (cycle_rank_pos_lower), two-swap variance preservation
(two_swap_Z9), uniform arc equidistribution, unhit-mass bound, and the
main ordered distinct cycle moments theorem.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology MeasureTheory intervalIntegral
open scoped Classical BigOperators Matrix

section MassAndArcs2

/-! ### Closed-form bounds for `ak k η` -/

lemma ak_eq_closed_form (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ak k η = (((1 + η) / 2) ^ (k + 1) - ((1 - η) / 2) ^ (k + 1)) / (((k + 1 : ℕ) : ℝ) * η) := by
  rw [ak_eq_integral]
  have hderiv : ∀ z ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (2 / (((k + 1 : ℕ) : ℝ) * η)) * ((1 + η * t) / 2) ^ (k + 1))
        (((1 + η * z) / 2) ^ k) z := fun z _ => by
    have hlin : HasDerivAt (fun t : ℝ => (1 + η * t) / 2) (η / 2) z := by
      have := (hasDerivAt_const z (1 : ℝ)).add ((hasDerivAt_id z).const_mul η)
      simpa using this.div_const 2
    have hpow := hlin.pow (k + 1)
    have hmul := hpow.const_mul (2 / (((k + 1 : ℕ) : ℝ) * η))
    convert hmul using 1
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hη' : η ≠ 0 := hη.ne'
    simp only [Nat.add_sub_cancel]
    field_simp
  have hint : IntervalIntegrable (fun z : ℝ => ((1 + η * z) / 2) ^ k) volume (-1 : ℝ) 1 :=
    (((continuous_const.add (continuous_const.mul continuous_id)).div_const 2).pow k).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_neg]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hη' : η ≠ 0 := hη.ne'
  rw [show 1 + -η = 1 - η by ring]
  field_simp

lemma ak_le_pow (k : ℕ) {η : ℝ} (hη0 : 0 ≤ η) :
    ak k η ≤ ((1 + η) / 2) ^ k := by
  rw [ak_eq_integral]
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (-1 : ℝ) ≤ 1)
    ((((continuous_const.add (continuous_const.mul continuous_id)).div_const 2).pow k).intervalIntegrable _ _)
    (intervalIntegrable_const)
    (fun z hz => by
      have habs : |(1 + η * z) / 2| ≤ (1 + η) / 2 := abs_le.mpr
        ⟨by nlinarith [hz.1, hη0], by nlinarith [hz.2, hη0]⟩
      calc ((1 + η * z) / 2) ^ k
          ≤ |((1 + η * z) / 2) ^ k| := le_abs_self _
        _ = |(1 + η * z) / 2| ^ k := abs_pow _ k
        _ ≤ ((1 + η) / 2) ^ k := pow_le_pow_left₀ (abs_nonneg _) habs k)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hmono' : ∫ z in (-1 : ℝ)..1, ((1 + η * z) / 2) ^ k ≤ (1 - -1) * ((1 + η) / 2) ^ k := hmono
  linarith

lemma ak_ge_pow (k : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ((1 + η) / 2) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ ak k η := by
  rw [ak_eq_closed_form k hη0]
  have hu : 0 < (1 + η) / 2 := by linarith
  have hv0 : 0 ≤ (1 - η) / 2 := by linarith
  have hrat : (1 - η) / 2 ≤ (1 - η) * ((1 + η) / 2) := by nlinarith
  have hpow : ((1 - η) / 2) ^ (k + 1) ≤ (1 - η) * ((1 + η) / 2) ^ (k + 1) := by
    calc ((1 - η) / 2) ^ (k + 1)
        ≤ ((1 - η) * ((1 + η) / 2)) ^ (k + 1) := pow_le_pow_left₀ hv0 hrat (k + 1)
      _ = (1 - η) ^ (k + 1) * ((1 + η) / 2) ^ (k + 1) := mul_pow _ _ _
      _ ≤ (1 - η) * ((1 + η) / 2) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right
            (by
              calc (1 - η) ^ (k + 1) = (1 - η) ^ k * (1 - η) := pow_succ _ _
                _ ≤ 1 * (1 - η) := mul_le_mul_of_nonneg_right
                    (pow_le_one₀ (by linarith) (by linarith)) (by linarith)
                _ = 1 - η := one_mul _)
            (by positivity)
  have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [div_le_div_iff₀ hk_pos (by positivity)]
  nlinarith

lemma ak_pos_of_pos (k : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) : 0 < ak k η :=
  lt_of_lt_of_le (by positivity) (ak_ge_pow k hη0 hη1)

lemma unhit_ak_ratio_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ((1 + η) * ak k η - 2 * ak (k + 1) η) / ak k η ≤ ε := by
  intro ε hε
  set u := (1 + η) / 2
  set v := (1 - η) / 2
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hv_nn : 0 ≤ v := by dsimp only [v]; linarith
  have hvu_lt : v / u < 1 := (div_lt_one hu_pos).mpr (by dsimp only [u, v]; linarith)
  have hlim : Tendsto (fun k : ℕ => (v / u) ^ (k + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hv_nn hu_pos.le) hvu_lt).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨k1, hk1⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 / 2) (by norm_num))
  refine ⟨max k1 (Nat.ceil (4 / ε)), fun k hk => ?_⟩
  have h1 : (v / u) ^ (k + 1) ≤ 1 / 2 := (hk1 k (le_trans (le_max_left _ _) hk)).le
  have hvu_pow : v ^ (k + 1) ≤ (1 / 2 : ℝ) * u ^ (k + 1) := by
    rw [div_pow, div_le_iff₀ (pow_pos hu_pos (k + 1))] at h1; linarith
  have hak_lo : u ^ (k + 1) / (2 * ((k + 1 : ℕ) : ℝ) * η) ≤ ak k η := by
    rw [ak_eq_closed_form k hη0]
    change _ ≤ (u ^ (k + 1) - v ^ (k + 1)) / (((k + 1 : ℕ) : ℝ) * η)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * η by positivity]
  have hnum_hi : (1 + η) * ak k η - 2 * ak (k + 1) η ≤
      2 * u ^ (k + 2) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * η) := by
    have hident : 2 * u * ((u ^ (k + 1) - v ^ (k + 1)) / (((k + 1 : ℕ) : ℝ) * η)) -
        2 * ((u ^ (k + 1 + 1) - v ^ (k + 1 + 1)) / (((k + 1 + 1 : ℕ) : ℝ) * η)) =
        2 * u ^ (k + 2) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * η) -
        (2 / η) * v ^ (k + 1) * (u / ((k + 1 : ℕ) : ℝ) - v / ((k + 2 : ℕ) : ℝ)) := by
      have hu2 : u * u ^ (k + 1) = u ^ (k + 2) := by rw [← pow_succ']
      have hv2 : v * v ^ (k + 1) = v ^ (k + 2) := by rw [← pow_succ']
      rw [show k + 1 + 1 = k + 2 from rfl]
      push_cast; field_simp; nlinarith [hu2, hv2]
    rw [ak_eq_closed_form k hη0, ak_eq_closed_form (k + 1) hη0,
      show 1 + η = 2 * u by dsimp only [u]; ring,
      mul_div_cancel_left₀ u two_ne_zero]
    change 2 * u * ((u ^ (k + 1) - v ^ (k + 1)) / (((k + 1 : ℕ) : ℝ) * η)) -
        2 * ((u ^ (k + 1 + 1) - v ^ (k + 1 + 1)) / (((k + 1 + 1 : ℕ) : ℝ) * η)) ≤ _
    rw [hident]
    have hsub_nn : 0 ≤ u / ((k + 1 : ℕ) : ℝ) - v / ((k + 2 : ℕ) : ℝ) := by
      have hpos1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      rw [sub_nonneg, div_le_div_iff₀ hpos2 hpos1]
      have : v ≤ u := by dsimp only [u, v]; linarith
      have : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
      nlinarith
    have hdrop : 0 ≤ (2 / η) * v ^ (k + 1) * (u / ((k + 1 : ℕ) : ℝ) - v / ((k + 2 : ℕ) : ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hv_nn _)) hsub_nn
    linarith
  have hak_pos : 0 < ak k η := ak_pos_of_pos k hη0 hη1
  rw [div_le_iff₀ hak_pos]
  have hk2_ge : 4 / ε ≤ ((k + 2 : ℕ) : ℝ) := by
    have ha : Nat.ceil (4 / ε) ≤ k := le_trans (le_max_right _ _) hk
    have hb : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil (4 / ε)
    have hc : (Nat.ceil (4 / ε) : ℝ) ≤ (k : ℝ) := by exact_mod_cast ha
    push_cast; linarith
  have h4u : 4 * u ≤ ε * ((k + 2 : ℕ) : ℝ) := by
    have hu1 : u ≤ 1 := by dsimp only [u]; linarith
    have := (div_le_iff₀ hε).mp hk2_ge
    nlinarith
  calc (1 + η) * ak k η - 2 * ak (k + 1) η
      ≤ 2 * u ^ (k + 2) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * η) := hnum_hi
    _ = (4 * u / ((k + 2 : ℕ) : ℝ)) * (u ^ (k + 1) / (2 * ((k + 1 : ℕ) : ℝ) * η)) := by
        rw [pow_succ]; push_cast; field_simp; ring
    _ ≤ ε * (u ^ (k + 1) / (2 * ((k + 1 : ℕ) : ℝ) * η)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ (by positivity)]; exact h4u
    _ ≤ ε * ak k η := mul_le_mul_of_nonneg_left hak_lo hε.le

/-! ### Helper: torus shift invariance of `av` and cycle partition helpers -/

lemma av_conj_torShift (l : ℕ) (β : ℝ) (x : Tor l) (F : Perm (Tor l) → ℝ) :
    av l β 0 (fun π => F ((Equiv.addLeft x).permCongr π)) = av l β 0 F := by
  have hnet : ∀ {m : ℕ} (f : Fin m → Edge l),
      net (fun i => (x + (f i).1, (f i).2)) = torShift l x * net f * (torShift l x)⁻¹ := by
    intro m; induction m with
    | zero => intro f; simp [net]
    | succ m ihm =>
      intro f
      have hf : f = Fin.snoc (Fin.init f) (f (Fin.last m)) := (Fin.snoc_init_self f).symm
      have hfs : (fun i : Fin (m + 1) => (x + (f i).1, (f i).2)) =
          Fin.snoc (fun i : Fin m => (x + (Fin.init f i).1, (Fin.init f i).2))
            (x + (f (Fin.last m)).1, (f (Fin.last m)).2) := by
        funext i; refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp [Fin.init]
      have hsw : edgeSwap (x + (f (Fin.last m)).1, (f (Fin.last m)).2) =
          torShift l x * edgeSwap (f (Fin.last m)) * (torShift l x)⁻¹ := by
        apply Equiv.ext; intro z
        simp only [Perm.mul_apply, torShift, Equiv.coe_addLeft, edgeSwap]
        have htip : x + tip (f (Fin.last m)) =
            tip (x + (f (Fin.last m)).1, (f (Fin.last m)).2) := by
          funext i; simp only [tip, Pi.add_apply]; by_cases hi : i = (f (Fin.last m)).2 <;> simp [hi]; ring
        by_cases h1 : z = x + (f (Fin.last m)).1
        · subst h1; simp [htip]
        · by_cases h2 : z = tip (x + (f (Fin.last m)).1, (f (Fin.last m)).2)
          · subst h2; rw [Equiv.swap_apply_right, ← htip]
            change _ = x + (Equiv.swap (f (Fin.last m)).1 (tip (f (Fin.last m)))) (-x + (x + tip (f (Fin.last m))))
            simp
          · have h1' : -x + z ≠ (f (Fin.last m)).1 := fun h => h1 (by rw [← h]; abel)
            have h2' : -x + z ≠ tip (f (Fin.last m)) := fun h => h2 (by rw [← htip, ← h]; abel)
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            have hinv_z : (Equiv.addLeft x)⁻¹ z = -x + z := by simp
            rw [hinv_z, Equiv.swap_apply_of_ne_of_ne h1' h2']; abel
      have hne_rhs : net f = edgeSwap (f (Fin.last m)) * net (Fin.init f) := by
        conv_lhs => rw [hf]
        rw [net_snoc]; rfl
      rw [hfs, net_snoc]
      change edgeSwap (x + (f (Fin.last m)).1, (f (Fin.last m)).2) *
          net (fun i : Fin m => (x + (Fin.init f i).1, (Fin.init f i).2)) = _
      rw [hsw, ihm (Fin.init f), hne_rhs]; group
  have hww_shift : ∀ σ : Perm (Tor l),
      ww l β (torShift l x * σ * (torShift l x)⁻¹) = ww l β σ := fun σ => by
    unfold ww
    refine tsum_congr fun n => congrArg _ ?_
    let shiftE : (Fin n → Edge l) ≃ (Fin n → Edge l) :=
      Equiv.arrowCongr (Equiv.refl (Fin n)) (Equiv.prodCongr (Equiv.addLeft x) (Equiv.refl (Fin 3)))
    rw [← shiftE.sum_comp]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hns : net (shiftE e) = torShift l x * net e * (torShift l x)⁻¹ := hnet e
    have hcond : net (shiftE e) = torShift l x * σ * (torShift l x)⁻¹ ↔ net e = σ := by
      rw [hns]; constructor
      · intro h0
        have h1 := congrArg (fun p => (torShift l x)⁻¹ * p * torShift l x) h0
        change (torShift l x)⁻¹ * (torShift l x * net e * (torShift l x)⁻¹) * torShift l x =
          (torShift l x)⁻¹ * (torShift l x * σ * (torShift l x)⁻¹) * torShift l x at h1
        simpa [mul_assoc] using h1
      · intro h0; rw [h0]
    exact if_congr hcond rfl rfl
  let conj : Perm (Tor l) ≃ Perm (Tor l) := {
    toFun := fun π => (Equiv.addLeft x).permCongr π
    invFun := fun π => (Equiv.addLeft x).symm.permCongr π
    left_inv := fun π => by apply Equiv.ext; intro z; simp
    right_inv := fun π => by apply Equiv.ext; intro z; simp
  }
  rw [av_eq_sum_prob, av_eq_sum_prob, ← conj.symm.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hcs : conj (conj.symm σ) = σ := conj.apply_symm_apply σ
  have hprob : prob l β (conj.symm σ) = prob l β σ := by
    have hnc : numCyc (conj.symm σ) = numCyc σ := numCyc_conj (Equiv.addLeft x).symm σ
    have h1 : torShift l x * conj.symm σ * (torShift l x)⁻¹ = σ := by
      rw [← hcs]; apply Equiv.ext; intro z; simp [conj, torShift, Perm.mul_apply]
    symm
    calc prob l β σ
        = ww l β (torShift l x * conj.symm σ * (torShift l x)⁻¹) * wt 0 σ / tot l β (wt 0) := by
          unfold prob; rw [h1]
      _ = ww l β (conj.symm σ) * wt 0 (conj.symm σ) / tot l β (wt 0) := by
          rw [hww_shift (conj.symm σ), wt_zero_eq_pow, wt_zero_eq_pow, hnc]
      _ = prob l β (conj.symm σ) := rfl
  rw [show (Equiv.addLeft x).permCongr (conj.symm σ) = σ from hcs, hprob]

private lemma cycSet_pairwiseDisjoint {l : ℕ} (π : Perm (Tor l)) :
    Set.PairwiseDisjoint (univ.image (cycSet π) : Set (Finset (Tor l))) id := by
  intro C1 h1 C2 h2 hne
  obtain ⟨x1, _, rfl⟩ := mem_image.mp h1
  obtain ⟨x2, _, rfl⟩ := mem_image.mp h2
  refine Finset.disjoint_left.mpr fun y hy1 hy2 => hne ?_
  have hs1 := (mem_cycSet π x1 y).mp hy1; have hs2 := (mem_cycSet π x2 y).mp hy2
  ext w; simp only [mem_cycSet]
  exact ⟨fun hw => hs2.trans (hs1.symm.trans hw), fun hw => hs1.trans (hs2.symm.trans hw)⟩

private lemma cycSet_biUnion_univ {l : ℕ} (π : Perm (Tor l)) :
    (univ.image (cycSet π)).biUnion id = univ := by
  ext y; simp only [mem_biUnion, id_eq, mem_image, mem_univ, true_and, iff_true]
  exact ⟨cycSet π y, ⟨y, rfl⟩, (mem_cycSet _ _ _).mpr SameCycle.rfl⟩

private lemma av_Z9f_eq_zero (l r : ℕ) (β : ℝ) (z : Tor l) :
    av l β 0 (fun π => ∑ C ∈ univ.image (cycSet π),
      (((C ∩ boxSet l r z).card : ℝ) / ((boxSet l r z).card : ℝ) - (C.card : ℝ) / (Vol l : ℝ)) ^ 2) =
    av l β 0 (fun π => ∑ C ∈ univ.image (cycSet π),
      (((C ∩ boxSet l r 0).card : ℝ) / ((boxSet l r 0).card : ℝ) - (C.card : ℝ) / (Vol l : ℝ)) ^ 2) := by
  rw [← av_conj_torShift l β z]
  congr 1; funext π
  let sh := Equiv.addLeft z
  have hcyc_sh : ∀ x : Tor l, cycSet (sh.permCongr π) (sh x) = (cycSet π x).image sh := fun x => by
    ext y; simp only [mem_cycSet, mem_image]
    constructor
    · intro hsc
      refine ⟨sh.symm y, ?_, sh.apply_symm_apply y⟩
      have h1 : (sh.permCongr π).SameCycle (sh x) (sh (sh.symm y)) := by
        simpa [sh.apply_symm_apply] using hsc
      exact (sameCycle_conj sh π x (sh.symm y)).mp h1
    · rintro ⟨w, hw, rfl⟩; exact (sameCycle_conj sh π x w).mpr hw
  have hbox_sh : boxSet l r z = (boxSet l r 0).image sh := by
    ext y; simp only [boxSet, mem_image, mem_univ, true_and, sh, Equiv.coe_addLeft]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨boxEmbed l r 0 x, ⟨x, rfl⟩, ?_⟩
      rw [← hx]; funext i; change z i + (0 + ((x i).val : ZMod (l + 3))) = z i + ((x i).val : ZMod (l + 3)); ring
    · rintro ⟨_, ⟨x, rfl⟩, hy⟩
      refine ⟨x, ?_⟩
      rw [← hy]; funext i; change z i + ((x i).val : ZMod (l + 3)) = z i + (0 + ((x i).val : ZMod (l + 3))); ring
  symm
  refine Finset.sum_bij (fun C _ => C.image sh)
    (fun C hC => by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hC
      exact mem_image.mpr ⟨sh x, mem_univ _, hcyc_sh x⟩)
    (fun C1 _ C2 _ heq => by
      ext x; constructor
      · intro hx; obtain ⟨y, hy, hxy⟩ := mem_image.mp (heq ▸ mem_image_of_mem sh hx)
        exact (sh.injective hxy) ▸ hy
      · intro hx; obtain ⟨y, hy, hxy⟩ := mem_image.mp (heq.symm ▸ mem_image_of_mem sh hx)
        exact (sh.injective hxy) ▸ hy)
    (fun C hC => by
      obtain ⟨y, _, rfl⟩ := mem_image.mp hC
      exact ⟨cycSet π (sh.symm y), mem_image_of_mem _ (mem_univ _), by rw [← hcyc_sh, sh.apply_symm_apply]⟩)
    (fun C _ => by
      have hcard_inter : (C.image sh ∩ boxSet l r z).card = (C ∩ boxSet l r 0).card := by
        rw [hbox_sh]
        symm
        exact Finset.card_bij (fun x _ => sh x)
          (fun x hx => mem_inter.mpr ⟨mem_image_of_mem sh (mem_inter.mp hx).1,
            mem_image_of_mem sh (mem_inter.mp hx).2⟩)
          (fun _ _ _ _ he => sh.injective he)
          (fun y hy => by
            obtain ⟨x1, hx1, rfl⟩ := mem_image.mp (mem_inter.mp hy).1
            obtain ⟨x2, hx2, hx12⟩ := mem_image.mp (mem_inter.mp hy).2
            exact ⟨x1, mem_inter.mpr ⟨hx1, (sh.injective hx12) ▸ hx2⟩, rfl⟩)
      rw [hcard_inter, hbox_sh, Finset.card_image_of_injective _ sh.injective,
        Finset.card_image_of_injective _ sh.injective])

/-! ### Helper: averaging `2^{-|hitCycs π f|}` over boxes vs i.i.d. -/

lemma avg_box_hitCycs_eq_swapAvg {l r k : ℕ} (π : Perm (Tor l)) (z : Tor l) :
    swapAvg l r k z (fun _ => (1 : ℝ)) π =
    ((k + 1 : ℕ) : ℝ) * (((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
      ∑ f ∈ injTuples k (boxSet l r z), (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ))) := by
  unfold swapAvg
  have hsum_eq : ∑ f ∈ (injTuples k (boxSet l r z)).attach, (k.factorial : ℝ)⁻¹ *
      ∑ τ : Perm (Fin k),
        (2 : ℝ) ^ ((numCyc (π * embPerm (fun i => (f.1 i).1)
          (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)) τ) : ℤ) - (numCyc π : ℤ)) * 1 =
      ∑ f ∈ (injTuples k (boxSet l r z)).attach,
        ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((hitCycs π (fun i => (f.1 i).1)).card : ℤ)) :=
    Finset.sum_congr rfl fun f _ => by
      simp_rw [mul_one]
      have h := avg_embPerm_weight π (fun i => (f.1 i).1)
        (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h))
      exact h
  rw [hsum_eq, ← Finset.mul_sum,
    Finset.sum_attach (injTuples k (boxSet l r z))
      (fun f => (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)))]
  ring

lemma av_hitCycs_box_vs_iid_weighted {β : ℝ} (hβ : 0 ≤ β) {l r k h : ℕ}
    (hr : r ≤ l + 2) (hk : k ≤ (r + 1) ^ 3) (hh : 1 ≤ h) {Z9_bd : ℝ} (_hZ9_nn : 0 ≤ Z9_bd)
    (w : Perm (Tor l) → ℝ) (hw0 : ∀ π, 0 ≤ w π) (hw1 : ∀ π, w π ≤ 1)
    (hZ9 : av l β 0 (fun σ => ∑ C ∈ univ.image (cycSet σ),
      (((C ∩ boxSet l r 0).card : ℝ) / ((boxSet l r 0).card : ℝ) - (C.card : ℝ) / (Vol l : ℝ)) ^ 2)
      < Z9_bd) :
    |av l β 0 (fun π => w π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l,
        ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
          ∑ f ∈ injTuples k (boxSet l r z), (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)))) -
      av l β 0 (fun π => w π * ((Vol l : ℝ) ^ (-(k : ℤ)) *
        ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))))| ≤
    (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
    2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9_bd) +
    (k : ℝ) ^ 2 * (3 / (h : ℝ) + 2 * Z9_bd) := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  let g_iid : Perm (Tor l) → ℝ := fun π => (Vol l : ℝ) ^ (-(k : ℤ)) *
    ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))
  let g_box : Tor l → Perm (Tor l) → ℝ := fun z π =>
    ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
      ∑ f ∈ injTuples k (boxSet l r z), (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ))
  let Z9f : Tor l → Perm (Tor l) → ℝ := fun z π =>
    ∑ C ∈ univ.image (cycSet π),
      (((C ∩ boxSet l r z).card : ℝ) / ((boxSet l r z).card : ℝ) - (C.card : ℝ) / (Vol l : ℝ)) ^ 2
  have htrans : ∀ z : Tor l, av l β 0 (Z9f z) = av l β 0 (Z9f 0) :=
    fun z => av_Z9f_eq_zero l r β z
  have hZ9_avg : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9f z π) < Z9_bd := by
    have hsw : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9f z π) =
        (Vol l : ℝ)⁻¹ * ∑ z : Tor l, av l β 0 (Z9f z) := by
      simp_rw [av_eq_sum_prob, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun π _ => by ring
    rw [hsw]
    simp_rw [htrans]
    rw [Finset.sum_const, card_univ, card_tor, nsmul_eq_mul, inv_mul_cancel_left₀ hVpos.ne']
    exact hZ9
  have hstep : |av l β 0 (fun π => w π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, g_box z π)) -
        av l β 0 (fun π => w π * g_iid π)| ≤
      av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
        ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
         2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9f z π) +
         (k : ℝ) ^ 2 * (3 / (h : ℝ) + 2 * Z9f z π))) := by
    rw [av_eq_sum_prob, av_eq_sum_prob, av_eq_sum_prob, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (prob_nonneg hβ π),
      abs_of_nonneg (hw0 π)]
    refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg hβ π)
    have hgiid_eq : g_iid π = (Vol l : ℝ)⁻¹ * ∑ _z : Tor l, g_iid π := by
      rw [Finset.sum_const, card_univ, card_tor, nsmul_eq_mul, inv_mul_cancel_left₀ hVpos.ne']
    have hinner : |(Vol l : ℝ)⁻¹ * ∑ z : Tor l, g_box z π - g_iid π| ≤
        (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
          ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
           2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9f z π) +
           (k : ℝ) ^ 2 * (3 / (h : ℝ) + 2 * Z9f z π)) := by
      rw [hgiid_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
      refine Finset.sum_le_sum fun z _ => ?_
      have hb := sample_box_vs_iid_bound hr hk hh π z
      simpa [g_box, g_iid, Z9f, card_boxSet hr z] using hb
    have hnn : 0 ≤ (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
        ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
         2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9f z π) +
         (k : ℝ) ^ 2 * (3 / (h : ℝ) + 2 * Z9f z π)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => by
        have : 0 ≤ Z9f z π := Finset.sum_nonneg fun _ _ => sq_nonneg _
        positivity)
    calc w π * |(Vol l : ℝ)⁻¹ * ∑ z : Tor l, g_box z π - g_iid π|
        ≤ 1 * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, _) := mul_le_mul (hw1 π) hinner (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hlin : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
        ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
         2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9f z π) +
         (k : ℝ) ^ 2 * (3 / (h : ℝ) + 2 * Z9f z π))) =
      (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
      2 * (k : ℝ) * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt ((h : ℝ) * Z9f z π)) +
      (k : ℝ) ^ 2 * (3 / (h : ℝ) + 2 * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9f z π)) := by
    simp_rw [av_eq_sum_prob]
    have hprob1 : ∑ π : Perm (Tor l), prob l β π = 1 := prob_sum_one hβ
    have hexp : ∀ π : Perm (Tor l),
        (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
          ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
           2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9f z π) +
           (k : ℝ) ^ 2 * (3 / (h : ℝ) + 2 * Z9f z π)) =
        ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) + (k : ℝ) ^ 2 * (3 / (h : ℝ))) +
        2 * (k : ℝ) * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt ((h : ℝ) * Z9f z π)) +
        2 * (k : ℝ) ^ 2 * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9f z π) := fun π => by
      have hsplit : ∑ z : Tor l,
          ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
           2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9f z π) +
           (k : ℝ) ^ 2 * (3 / (h : ℝ) + 2 * Z9f z π)) =
          (Vol l : ℝ) * ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) + (k : ℝ) ^ 2 * (3 / (h : ℝ))) +
          2 * (k : ℝ) * (∑ z : Tor l, Real.sqrt ((h : ℝ) * Z9f z π)) +
          2 * (k : ℝ) ^ 2 * (∑ z : Tor l, Z9f z π) := by
        have hrew : ∀ z : Tor l,
            (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
            2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9f z π) +
            (k : ℝ) ^ 2 * (3 / (h : ℝ) + 2 * Z9f z π) =
            ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) + (k : ℝ) ^ 2 * (3 / (h : ℝ))) +
            2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9f z π) +
            2 * (k : ℝ) ^ 2 * Z9f z π := fun z => by ring
        simp_rw [hrew]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
          card_univ, card_tor l, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsplit]
      have hVne : (Vol l : ℝ) ≠ 0 := hVpos.ne'
      field_simp
    have hmul_sum : ∀ c : ℝ, ∀ f : Perm (Tor l) → ℝ,
        ∑ π : Perm (Tor l), prob l β π * (c * f π) = c * ∑ π : Perm (Tor l), prob l β π * f π :=
      fun c f => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hexp, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hprob1, one_mul, hmul_sum]
    ring
  have hsqrt_le : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt ((h : ℝ) * Z9f z π)) ≤
      Real.sqrt ((h : ℝ) * Z9_bd) := by
    have hZ9_nn_pt : ∀ z π, 0 ≤ Z9f z π := fun z π => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs_sq : (av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt ((h : ℝ) * Z9f z π))) ^ 2 ≤
        (h : ℝ) * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9f z π) := by
      have h1 : ∀ π : Perm (Tor l),
          ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt ((h : ℝ) * Z9f z π)) ^ 2 ≤
          (h : ℝ) * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9f z π) := fun π => by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Tor l))
          (fun _ => (1 : ℝ)) (fun z => Real.sqrt ((h : ℝ) * Z9f z π))
        simp only [one_mul, one_pow, Finset.sum_const, card_univ, card_tor, nsmul_eq_mul, mul_one] at hcs
        have hsq : ∑ z : Tor l, Real.sqrt ((h : ℝ) * Z9f z π) ^ 2 = (h : ℝ) * ∑ z : Tor l, Z9f z π := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ =>
            Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hZ9_nn_pt z π))
        rw [hsq] at hcs
        rw [mul_pow, show ((Vol l : ℝ)⁻¹) ^ 2 = (Vol l : ℝ)⁻¹ * (Vol l : ℝ)⁻¹ by ring]
        calc (Vol l : ℝ)⁻¹ * (Vol l : ℝ)⁻¹ * (∑ z : Tor l, Real.sqrt ((h : ℝ) * Z9f z π)) ^ 2
            ≤ (Vol l : ℝ)⁻¹ * (Vol l : ℝ)⁻¹ * ((Vol l : ℝ) * ((h : ℝ) * ∑ z : Tor l, Z9f z π)) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = (h : ℝ) * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9f z π) := by
              field_simp
      rw [av_eq_sum_prob, av_eq_sum_prob]
      have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Perm (Tor l)))
        (fun π => Real.sqrt (prob l β π))
        (fun π => Real.sqrt (prob l β π) * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt ((h : ℝ) * Z9f z π)))
      have hL : ∑ π : Perm (Tor l), Real.sqrt (prob l β π) *
          (Real.sqrt (prob l β π) * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt ((h : ℝ) * Z9f z π))) =
          ∑ π : Perm (Tor l), prob l β π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt ((h : ℝ) * Z9f z π)) :=
        Finset.sum_congr rfl fun π _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (prob_nonneg hβ π)]
      have hR1 : ∑ π : Perm (Tor l), Real.sqrt (prob l β π) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt (prob_nonneg hβ _)]; exact prob_sum_one hβ
      have hR2 : ∑ π : Perm (Tor l),
          (Real.sqrt (prob l β π) * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt ((h : ℝ) * Z9f z π))) ^ 2 =
          ∑ π : Perm (Tor l), prob l β π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt ((h : ℝ) * Z9f z π)) ^ 2 :=
        Finset.sum_congr rfl fun π _ => by rw [mul_pow, Real.sq_sqrt (prob_nonneg hβ π)]
      rw [hL, hR1, hR2, one_mul] at hcs2
      calc _ ≤ ∑ π : Perm (Tor l), prob l β π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt ((h : ℝ) * Z9f z π)) ^ 2 := hcs2
        _ ≤ ∑ π : Perm (Tor l), prob l β π * ((h : ℝ) * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9f z π)) :=
            Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (h1 π) (prob_nonneg hβ π)
        _ = (h : ℝ) * ∑ π : Perm (Tor l), prob l β π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9f z π) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    exact Real.le_sqrt_of_sq_le (hcs_sq.trans (mul_le_mul_of_nonneg_left hZ9_avg.le (Nat.cast_nonneg _)))
  rw [hlin] at hstep
  have h1 : 2 * (k : ℝ) * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt ((h : ℝ) * Z9f z π)) ≤
      2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9_bd) := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have h2 : (k : ℝ) ^ 2 * (3 / (h : ℝ) + 2 * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9f z π)) ≤
      (k : ℝ) ^ 2 * (3 / (h : ℝ) + 2 * Z9_bd) :=
    mul_le_mul_of_nonneg_left (by linarith [hZ9_avg]) (sq_nonneg _)
  linarith

lemma av_hitCycs_box_vs_iid {β : ℝ} (hβ : 0 ≤ β) {l r k h : ℕ}
    (hr : r ≤ l + 2) (hk : k ≤ (r + 1) ^ 3) (hh : 1 ≤ h) {Z9_bd : ℝ} (hZ9_nn : 0 ≤ Z9_bd)
    (hZ9 : av l β 0 (fun σ => ∑ C ∈ univ.image (cycSet σ),
      (((C ∩ boxSet l r 0).card : ℝ) / ((boxSet l r 0).card : ℝ) - (C.card : ℝ) / (Vol l : ℝ)) ^ 2)
      < Z9_bd) :
    |av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
        ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
          ∑ f ∈ injTuples k (boxSet l r z), (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ))) -
      av l β 0 (fun π => (Vol l : ℝ) ^ (-(k : ℤ)) *
        ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)))| ≤
    (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
    2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9_bd) +
    (k : ℝ) ^ 2 * (3 / (h : ℝ) + 2 * Z9_bd) := by
  simpa using av_hitCycs_box_vs_iid_weighted hβ hr hk hh hZ9_nn (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => le_rfl) hZ9

/-! ### Step 1: `bigMass_le_eta` and `av_iid_hitCycs_tendsto` -/

lemma av_iid_hitCycs_tendsto {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    (k : ℕ) :
    Tendsto (fun j : ℕ => av (2 * j + 1) β 0 (fun π => (Vol (2 * j + 1) : ℝ) ^ (-(k : ℤ)) *
      ∑ f : Fin k → Tor (2 * j + 1), (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))))
      atTop (nhds (ak k (2 * m))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have h1 : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  set h : ℕ := max 1 (Nat.ceil (24 * (k : ℝ) ^ 2 / ε))
  set Z9_bd : ℝ := min (ε ^ 2 / (256 * (k : ℝ) ^ 2 * (h : ℝ) + 1)) (ε / (16 * (k : ℝ) ^ 2 + 1))
  have hZ9_pos : 0 < Z9_bd := lt_min (by positivity) (by positivity)
  obtain ⟨r1, hr1⟩ := local_swap_Z10 hβ hm hm_pos hsat k (ε / 2) (by linarith)
  obtain ⟨r2, hr2⟩ := block_spin_Z9 hβ hm hm_pos hsat Z9_bd hZ9_pos
  set r := max (max (max r1 r2) k) (Nat.ceil (8 * (k : ℝ) ^ 2 / ε))
  obtain ⟨j1, hj1⟩ := hr1 r (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  obtain ⟨j2, hj2⟩ := hr2 r (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
  refine ⟨max (max j1 j2) r, fun j hj => ?_⟩
  set l := 2 * j + 1
  have hr_le : r ≤ l + 2 := by have := le_trans (le_max_right _ _) hj; omega
  have hk_le : k ≤ (r + 1) ^ 3 := by
    have : k ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
    nlinarith [sq_nonneg (r + 1)]
  have hswap := hj1 j (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hj)) (fun _ => 1)
    (fun _ => by norm_num)
  have hswap_eq : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z (fun _ => 1) π) =
      ((k + 1 : ℕ) : ℝ) * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
        ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
          ∑ f ∈ injTuples k (boxSet l r z), (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ))) := by
    simp_rw [avg_box_hitCycs_eq_swapAvg, av_eq_sum_prob, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hswap_eq, show av l β 0 (fun _ => (1 : ℝ)) = 1 by
    simp [av_eq_sum_prob, prob_sum_one hβ.le], mul_one] at hswap
  have hbox_err : |av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
        ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
          ∑ f ∈ injTuples k (boxSet l r z), (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ))) -
      ak k (2 * m)| < ε / 2 := by
    set X := av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
        ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
          ∑ f ∈ injTuples k (boxSet l r z), (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)))
    have hdiv : |X - ak k (2 * m)| = |((k + 1 : ℕ) : ℝ) * X - ((k + 1 : ℕ) : ℝ) * ak k (2 * m)| / ((k + 1 : ℕ) : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_pos h1, mul_div_cancel_left₀ _ h1.ne']
    rw [hdiv, div_lt_iff₀ h1]
    exact hswap.trans_le (by nlinarith [show (1 : ℝ) ≤ (k + 1 : ℕ) by exact_mod_cast Nat.succ_pos k])
  have hcmp := av_hitCycs_box_vs_iid (h := h) hβ.le hr_le hk_le (le_max_left 1 (Nat.ceil (24 * (k : ℝ) ^ 2 / ε))) hZ9_pos.le
    (hj2 j (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hj)))
  have ht1 : (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) ≤ ε / 8 := by
    have hr3 : 8 * (k : ℝ) ^ 2 / ε ≤ (r + 1 : ℝ) ^ 3 := by
      have ha : Nat.ceil (8 * (k : ℝ) ^ 2 / ε) ≤ r := le_max_right _ _
      have hb := Nat.le_ceil (8 * (k : ℝ) ^ 2 / ε)
      have hc : (Nat.ceil (8 * (k : ℝ) ^ 2 / ε) : ℝ) ≤ r := by exact_mod_cast ha
      have hge1 : (1 : ℝ) ≤ r + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
      nlinarith [sq_nonneg (r + 1 : ℝ)]
    rw [div_le_iff₀ (by positivity)]; have := (div_le_iff₀ hε).mp hr3; linarith
  have ht2 : 2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9_bd) ≤ ε / 8 := by
    have hb : Z9_bd ≤ ε ^ 2 / (256 * (k : ℝ) ^ 2 * (h : ℝ) + 1) := min_le_left _ _
    have hsq : (2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9_bd)) ^ 2 ≤ (ε / 8) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hZ9_pos.le)]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * (k : ℝ) ^ 2 * (h : ℝ) + 1)).mp hb
      nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) (Nat.cast_nonneg (α := ℝ) h), hZ9_pos]
    exact le_of_sq_le_sq hsq (by positivity)
  have ht3 : (k : ℝ) ^ 2 * (3 / (h : ℝ)) ≤ ε / 8 := by
    have ha : Nat.ceil (24 * (k : ℝ) ^ 2 / ε) ≤ h := le_max_right 1 _
    have hb := Nat.le_ceil (24 * (k : ℝ) ^ 2 / ε)
    have hc : (Nat.ceil (24 * (k : ℝ) ^ 2 / ε) : ℝ) ≤ h := by exact_mod_cast ha
    have hh_pos : (0 : ℝ) < h := by exact_mod_cast lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)
    have : 24 * (k : ℝ) ^ 2 / ε ≤ (h : ℝ) := hb.trans hc
    have := (div_le_iff₀ hε).mp this
    rw [show (k : ℝ) ^ 2 * (3 / (h : ℝ)) = 3 * (k : ℝ) ^ 2 / (h : ℝ) by ring, div_le_iff₀ hh_pos]
    linarith
  have ht4 : (k : ℝ) ^ 2 * (2 * Z9_bd) ≤ ε / 8 := by
    have hb : Z9_bd ≤ ε / (16 * (k : ℝ) ^ 2 + 1) := min_le_right _ _
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (k : ℝ) ^ 2 + 1)).mp hb
    nlinarith [sq_nonneg (k : ℝ), hZ9_pos]
  rw [Real.dist_eq]
  set A := av l β 0 (fun π => (Vol l : ℝ) ^ (-(k : ℤ)) *
    ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)))
  set B := av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
    ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
      ∑ f ∈ injTuples k (boxSet l r z), (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)))
  have habs := abs_sub_le A B (ak k (2 * m))
  have hcomm : |A - B| = |B - A| := abs_sub_comm A B
  linarith

/-! ### Step 1: Upper bound on large cycle mass (`bigMass_le_eta`) -/

private lemma bigMass_le_eta_pt {l k : ℕ} (π : Perm (Tor l)) {η ε δ : ℝ}
    (hδ : 0 < δ) (hη_pos : 0 < η) (hε : 0 < ε) (hgt1 : η + ε ≤ 1) :
    (2 : ℝ) ^ (-(Nat.floor (1 / δ) : ℤ)) * ((1 + η + ε) / 2) ^ k *
      (if η + ε < bigMass δ π then (1 : ℝ) else 0) ≤
    (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  by_cases hbig : η + ε < bigMass δ π
  · rw [ite_eq_left hbig, mul_one]
    let H : Finset (Finset (Tor l)) := (univ.image (cycSet π)).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)
    have hdisj : Set.PairwiseDisjoint (H : Set (Finset (Tor l))) id :=
      (cycSet_pairwiseDisjoint π).subset (Finset.filter_subset _ _)
    have hsum_H : (∑ C ∈ H, (C.card : ℝ)) / (Vol l : ℝ) = bigMass δ π := by
      unfold bigMass; congr 1
      have heq_s : H.biUnion id = univ.filter (fun x : Tor l => δ * (Vol l : ℝ) ≤ (len π x : ℝ)) := by
        ext x; simp only [mem_biUnion, id_eq, mem_filter, mem_image, mem_univ, true_and, H]
        constructor
        · rintro ⟨_, ⟨⟨x0, rfl⟩, hle⟩, hx⟩
          have hsc := (mem_cycSet π x0 x).mp hx
          have hc : (cycSet π x0).card = len π x := by
            rw [card_cycSet, ← len_eq_minimalPeriod, len_same hsc]
          rwa [← hc]
        · intro hle
          refine ⟨cycSet π x, ⟨⟨x, rfl⟩, ?_⟩, (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
          rwa [card_cycSet, ← len_eq_minimalPeriod]
      rw [Finset.sum_boole, ← heq_s, Finset.card_biUnion hdisj, Nat.cast_sum]; rfl
    have hH_card : H.card ≤ Nat.floor (1 / δ) := by
      have hle1 : (H.card : ℝ) * (δ * (Vol l : ℝ)) ≤ ∑ C ∈ H, (C.card : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun C hC => (mem_filter.mp hC).2
      have hle2 : ∑ C ∈ H, (C.card : ℝ) ≤ (Vol l : ℝ) := by
        have hc : ∑ C ∈ H, C.card = (H.biUnion id).card := (Finset.card_biUnion hdisj).symm
        rw [← Nat.cast_sum, hc]
        exact_mod_cast (Finset.card_le_univ (H.biUnion id)).trans_eq (card_tor l)
      have hle3 : (H.card : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; nlinarith
      exact Nat.le_floor hle3
    have hlo := iid_hitCycs_lower (k := k) (h := Nat.floor (1 / δ)) (s := η + ε) π (by linarith) hgt1 H
      (Finset.filter_subset _ _) hH_card (by rw [hsum_H]; exact hbig.le)
    rw [show 1 + (η + ε) = 1 + η + ε by ring] at hlo
    exact hlo
  · rw [ite_eq_right hbig, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

lemma bigMass_le_eta {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      av (2 * j + 1) β 0 (fun π => if 2 * m + ε < bigMass δ π then (1 : ℝ) else 0) < ε := by
  set η := 2 * m
  have hη_pos : 0 < η := by positivity
  by_cases hgt1 : 1 < η + ε
  · refine Eventually.of_forall fun j => ?_
    have h0 : av (2 * j + 1) β 0 (fun π => if η + ε < bigMass δ π then (1 : ℝ) else 0) = 0 := by
      rw [av_eq_sum_prob]; refine Finset.sum_eq_zero fun π _ => ?_
      have hle := (bigMass_mem_Icc δ π).2
      rw [ite_eq_right (by linarith), mul_zero]
    rw [h0]; exact hε
  push Not at hgt1
  set h : ℕ := Nat.floor (1 / δ)
  have hrat_gt : 1 < (1 + η + ε) / (1 + η) := (one_lt_div (by linarith)).mpr (by linarith)
  have htend : Tendsto (fun k : ℕ => ((1 + η + ε) / (1 + η)) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hrat_gt
  obtain ⟨k, hk_big⟩ := eventually_atTop.mp (htend.eventually_gt_atTop ((2 / ε) * (2 : ℝ) ^ h))
  have hk_gt := hk_big k le_rfl
  have hfac_gt : (2 / ε) * ak k η < (2 : ℝ) ^ (-(h : ℤ)) * ((1 + η + ε) / 2) ^ k := by
    have h1 := ak_le_pow k hη_pos.le
    have h2 : (2 / ε) * ((1 + η) / 2) ^ k < (2 : ℝ) ^ (-(h : ℤ)) * ((1 + η + ε) / 2) ^ k := by
      have hp1 : 0 < ((1 + η) / 2) ^ k := by positivity
      have hpow_eq : ((1 + η + ε) / 2) ^ k = ((1 + η + ε) / (1 + η)) ^ k * ((1 + η) / 2) ^ k := by
        rw [← mul_pow]; congr 1; field_simp
      rw [hpow_eq, r_zpow_neg, zpow_natCast]
      have h2h_pos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
      have : (2 / ε) < ((2 : ℝ) ^ h)⁻¹ * ((1 + η + ε) / (1 + η)) ^ k := by
        rw [lt_inv_mul_iff₀ h2h_pos]; linarith
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_lt h2
  have hak_pos : 0 < ak k η := ak_pos_of_pos k hη_pos (eta_le_one hβ hm)
  have hlim := av_iid_hitCycs_tendsto hβ hm hm_pos hsat k
  refine ((tendsto_order.mp hlim).2 (2 * ak k η) (by linarith)).mono fun j hj => ?_
  set l := 2 * j + 1
  have havg : (2 : ℝ) ^ (-(h : ℤ)) * ((1 + η + ε) / 2) ^ k *
      av l β 0 (fun π => if η + ε < bigMass δ π then (1 : ℝ) else 0) ≤
      av l β 0 (fun π => (Vol l : ℝ) ^ (-(k : ℤ)) *
        ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))) := by
    rw [av_eq_sum_prob, av_eq_sum_prob, Finset.mul_sum]
    refine Finset.sum_le_sum fun π _ => ?_
    have hpt := bigMass_le_eta_pt (k := k) π hδ hη_pos hε hgt1
    calc (2 : ℝ) ^ (-(h : ℤ)) * ((1 + η + ε) / 2) ^ k *
          (prob l β π * if η + ε < bigMass δ π then (1 : ℝ) else 0)
        = prob l β π * ((2 : ℝ) ^ (-(h : ℤ)) * ((1 + η + ε) / 2) ^ k *
            if η + ε < bigMass δ π then (1 : ℝ) else 0) := by ring
      _ ≤ prob l β π * ((Vol l : ℝ) ^ (-(k : ℤ)) *
            ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))) :=
          mul_le_mul_of_nonneg_left hpt (prob_nonneg hβ.le π)
  have hcomb : (2 : ℝ) ^ (-(h : ℤ)) * ((1 + η + ε) / 2) ^ k *
      av l β 0 (fun π => if η + ε < bigMass δ π then (1 : ℝ) else 0) < 2 * ak k η :=
    havg.trans_lt hj
  have : ((2 / ε) * ak k η) * av l β 0 (fun π => if η + ε < bigMass δ π then (1 : ℝ) else 0) < 2 * ak k η := by
    have hnn : 0 ≤ av l β 0 (fun π => if η + ε < bigMass δ π then (1 : ℝ) else 0) := by
      rw [av_eq_sum_prob]
      exact Finset.sum_nonneg fun π _ => mul_nonneg (prob_nonneg hβ.le π) (by split_ifs <;> norm_num)
    exact (mul_le_mul_of_nonneg_right hfac_gt.le hnn).trans_lt hcomb
  have hpos_c : 0 < (2 / ε) * ak k η := by positivity
  have hdiv : (2 / ε) * ak k η * av l β 0 (fun π => if η + ε < bigMass δ π then (1 : ℝ) else 0) <
      (2 / ε) * ak k η * ε := by
    calc _ < 2 * ak k η := this
      _ = (2 / ε) * ak k η * ε := by field_simp
  exact lt_of_mul_lt_mul_left hdiv hpos_c.le

/-! ### Step 2: Lower bound on large cycle mass (`bigMass_ge_eta`) -/

private lemma av_le_one_of_le_one {l : ℕ} {β : ℝ} (hβ : 0 ≤ β) (F : Perm (Tor l) → ℝ)
    (hF : ∀ π, F π ≤ 1) : av l β 0 F ≤ 1 := by
  rw [av_eq_sum_prob]
  calc ∑ π : Perm (Tor l), prob l β π * F π
      ≤ ∑ π : Perm (Tor l), prob l β π * 1 :=
        Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hF π) (prob_nonneg hβ π)
    _ = 1 := by simp_rw [mul_one]; exact prob_sum_one hβ

private lemma bigMass_ge_eta_step {β η bhi α δ err_t Z9_bd : ℝ}
    {l r k h : ℕ} (hβ : 0 < β) (hr_le : r ≤ l + 2) (hk_le : k ≤ (r + 1) ^ 3) (hh : 1 ≤ h)
    (hδ_pos : 0 < δ) (hZ9_pos : 0 < Z9_bd) (hak_pos : 0 < ak k η)
    (herr_def : err_t = (3 / 8 : ℝ) * (α / 4) * ak k η)
    (hk_pow : ((1 + bhi) / 2) ^ k ≤ (1 / 2 : ℝ) * ak k η)
    (hk2δ_le : (k : ℝ) ^ 2 * δ ≤ (1 / 4 : ℝ) * ((1 + bhi) / 2) ^ k)
    (hbox_err : (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
      2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9_bd) +
      (k : ℝ) ^ 2 * (3 / (h : ℝ) + 2 * Z9_bd) ≤ err_t / 2)
    (hZ9_j : av l β 0 (fun σ => ∑ C ∈ univ.image (cycSet σ),
      (((C ∩ boxSet l r 0).card : ℝ) / ((boxSet l r 0).card : ℝ) - (C.card : ℝ) / (Vol l : ℝ)) ^ 2) < Z9_bd)
    (hswap_fn : ∀ F : Perm (Tor l) → ℝ, (∀ π, |F π| ≤ 1) →
      |(av l β 0 fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z F π) -
        ((k + 1 : ℕ) : ℝ) * ak k η * av l β 0 F| < ((k + 1 : ℕ) : ℝ) * (err_t / 2))
    {a b : ℝ} (hab : a + (k : ℝ) * δ ≤ b) (hb_le : b ≤ bhi) :
    av l β 0 (fun π => if bigMass δ π ≤ a then (1 : ℝ) else 0) ≤
    (5 / 8 : ℝ) * av l β 0 (fun π => if bigMass δ π ≤ b then (1 : ℝ) else 0) + (3 / 8 : ℝ) * (α / 4) := by
  let Fs : Perm (Tor l) → ℝ := fun π => if bigMass δ π ≤ a then 1 else 0
  let Ws : Perm (Tor l) → ℝ := fun π => if bigMass δ π ≤ b then 1 else 0
  have hswap := (abs_lt.mp (hswap_fn Fs (fun π => by dsimp only [Fs]; split_ifs <;> norm_num))).1
  have hsw_le : ∀ π : Perm (Tor l), ∀ z : Tor l,
      swapAvg l r k z Fs π ≤
      ((k + 1 : ℕ) : ℝ) * (Ws π * (((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
        ∑ f ∈ injTuples k (boxSet l r z),
          (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)))) := fun π z => by
    by_cases hw : bigMass δ π ≤ b
    · rw [show Ws π = 1 from ite_eq_left hw, one_mul, ← avg_box_hitCycs_eq_swapAvg]
      unfold swapAvg
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => ?_) (by positivity)) (by positivity)
      have hF1 : Fs (π * embPerm (fun i => (f.1 i).1)
          (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)) τ) ≤ 1 := by
        dsimp only [Fs]; split_ifs <;> norm_num
      have hw_nn : (0 : ℝ) ≤ (2 : ℝ) ^ ((numCyc (π * embPerm (fun i => (f.1 i).1)
          (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)) τ) : ℤ) - (numCyc π : ℤ)) :=
        by positivity
      exact mul_le_mul_of_nonneg_left hF1 hw_nn
    · rw [show Ws π = 0 from ite_eq_right hw, zero_mul, mul_zero]
      unfold swapAvg
      have hz0 : ∀ (f : Fin k → Tor l) (hf : Function.Injective f) (τ : Perm (Fin k)),
          Fs (π * embPerm f hf τ) = 0 := fun f hf τ => by
        have hd := (abs_le.mp (bigMass_mul_embPerm_diff hδ_pos.le π f hf τ)).1
        dsimp only [Fs]; exact ite_eq_right (by linarith)
      refine le_of_eq (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun f _ =>
        mul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => by
          rw [hz0 (fun i => (f.1 i).1) (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)) τ,
            mul_zero])))
  have hav_le : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z Fs π) ≤
      ((k + 1 : ℕ) : ℝ) * av l β 0 (fun π => Ws π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l,
        ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
          ∑ f ∈ injTuples k (boxSet l r z),
            (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)))) := by
    rw [av_eq_sum_prob, av_eq_sum_prob, Finset.mul_sum]
    refine Finset.sum_le_sum fun π _ => ?_
    have hinner : (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z Fs π ≤
        ((k + 1 : ℕ) : ℝ) * (Ws π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l,
          ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
            ∑ f ∈ injTuples k (boxSet l r z),
              (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)))) := by
      calc (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z Fs π
          ≤ (Vol l : ℝ)⁻¹ * ∑ z : Tor l, ((k + 1 : ℕ) : ℝ) * (Ws π *
              (((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
                ∑ f ∈ injTuples k (boxSet l r z),
                  (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hsw_le π z) (by positivity)
        _ = _ := by simp_rw [← Finset.mul_sum]; ring
    calc prob l β π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z Fs π)
        ≤ prob l β π * (((k + 1 : ℕ) : ℝ) * (Ws π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l,
            ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
              ∑ f ∈ injTuples k (boxSet l r z),
                (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ))))) :=
          mul_le_mul_of_nonneg_left hinner (prob_nonneg hβ.le π)
      _ = _ := by ring
  have hcmp := av_hitCycs_box_vs_iid_weighted (h := h) hβ.le hr_le hk_le hh hZ9_pos.le
    Ws (fun π => by dsimp only [Ws]; split_ifs <;> norm_num)
    (fun π => by dsimp only [Ws]; split_ifs <;> norm_num) hZ9_j
  have hiid_le : av l β 0 (fun π => Ws π * ((Vol l : ℝ) ^ (-(k : ℤ)) *
        ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)))) ≤
      (5 / 8 : ℝ) * ak k η * av l β 0 Ws := by
    have hpt : ∀ π : Perm (Tor l),
        Ws π * ((Vol l : ℝ) ^ (-(k : ℤ)) *
          ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))) ≤
        ((5 / 8 : ℝ) * ak k η) * Ws π := fun π => by
      by_cases hw : bigMass δ π ≤ b
      · rw [show Ws π = 1 from ite_eq_left hw, one_mul, mul_one]
        have hu := iid_hitCycs_upper (k := k) π hδ_pos.le
        have hp : ((1 + bigMass δ π) / 2) ^ k ≤ ((1 + bhi) / 2) ^ k :=
          pow_le_pow_left₀ (by linarith [(bigMass_mem_Icc δ π).1]) (by linarith) k
        linarith
      · rw [show Ws π = 0 from ite_eq_right hw, zero_mul, mul_zero]
    rw [av_eq_sum_prob, av_eq_sum_prob, Finset.mul_sum]
    refine Finset.sum_le_sum fun π _ => ?_
    calc prob l β π * (Ws π * ((Vol l : ℝ) ^ (-(k : ℤ)) *
            ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))))
        ≤ prob l β π * (((5 / 8 : ℝ) * ak k η) * Ws π) :=
          mul_le_mul_of_nonneg_left (hpt π) (prob_nonneg hβ.le π)
      _ = (5 / 8 : ℝ) * ak k η * (prob l β π * Ws π) := by ring
  have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  set Y := av l β 0 (fun π => Ws π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l,
    ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
      ∑ f ∈ injTuples k (boxSet l r z), (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ))))
  have h1 : ak k η * av l β 0 Fs - err_t / 2 < Y := by
    have hcomb := hswap.trans_le (sub_le_sub_right hav_le _)
    have hmul' : ((k + 1 : ℕ) : ℝ) * (ak k η * av l β 0 Fs - err_t / 2) < ((k + 1 : ℕ) : ℝ) * Y := by
      linarith
    exact lt_of_mul_lt_mul_left hmul' hkp1_pos.le
  have h2 : ak k η * av l β 0 Fs ≤ (5 / 8 : ℝ) * ak k η * av l β 0 Ws + err_t := by
    linarith [(abs_le.mp hcmp).2]
  have hmul : ak k η * av l β 0 Fs ≤ ak k η * ((5 / 8 : ℝ) * av l β 0 Ws + (3 / 8 : ℝ) * (α / 4)) :=
    h2.trans_eq (by rw [herr_def]; ring)
  exact le_of_mul_le_mul_left hmul hak_pos

lemma bigMass_ge_eta {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ᶠ j : ℕ in atTop,
        av (2 * j + 1) β 0 (fun π => if bigMass δ π < 2 * m - ε then (1 : ℝ) else 0) < α := by
  set η := 2 * m
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := eta_le_one hβ hm
  by_cases hle : η ≤ ε
  · refine ⟨1, one_pos, fun δ _ _ => Eventually.of_forall fun j => ?_⟩
    have h0 : av (2 * j + 1) β 0 (fun π => if bigMass δ π < η - ε then (1 : ℝ) else 0) = 0 := by
      rw [av_eq_sum_prob]; refine Finset.sum_eq_zero fun π _ => ?_
      rw [ite_eq_right (by linarith [(bigMass_mem_Icc δ π).1]), mul_zero]
    rw [h0]; exact hα
  push Not at hle
  set bhi := η - ε / 2
  have hbhi_pos : 0 < bhi := by dsimp only [bhi]; linarith
  have hrat_gt : 1 < (1 + η) / (1 + bhi) := (one_lt_div (by linarith)).mpr (by dsimp only [bhi]; linarith)
  set t := (1 + η) / (1 + bhi) - 1
  have ht_pos : 0 < t := by linarith
  -- Choose k ≥ 1 so that ((1 + bhi)/2)^k ≤ (1/2) * ak k η
  set k : ℕ := max 2 (Nat.ceil (8 / (t ^ 2 * ((1 + η) / 2))) + 2)
  have hk_pos : 1 ≤ k := by omega
  have hk_pow : ((1 + bhi) / 2) ^ k ≤ (1 / 2 : ℝ) * ak k η := by
    have hbin : ((k * (k - 1) / 2 : ℕ) : ℝ) * t ^ 2 ≤ (1 + t) ^ k := by
      have := Finset.single_le_sum (s := Finset.range (k + 1))
        (f := fun i => t ^ i * 1 ^ (k - i) * (k.choose i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by omega : 2 < k + 1))
      rw [← add_pow, add_comm t 1] at this
      simpa [Nat.choose_two_right, mul_comm] using this
    have hk_ge : (k - 1 : ℕ) = k - 1 := rfl
    have hkr : (k : ℝ) - 1 ≥ 8 / (t ^ 2 * ((1 + η) / 2)) + 1 := by
      have h1 : Nat.ceil (8 / (t ^ 2 * ((1 + η) / 2))) + 2 ≤ k := le_max_right 2 _
      have h2 := Nat.le_ceil (8 / (t ^ 2 * ((1 + η) / 2)))
      have h3 : (Nat.ceil (8 / (t ^ 2 * ((1 + η) / 2))) : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast h1
      linarith
    have hrat_pow : 2 * ((k + 1 : ℕ) : ℝ) / ((1 + η) / 2) ≤ ((1 + η) / (1 + bhi)) ^ k := by
      rw [show (1 + η) / (1 + bhi) = 1 + t by dsimp only [t]; ring]
      have hch : (k : ℝ) * ((k : ℝ) - 1) / 2 ≤ ((k * (k - 1) / 2 : ℕ) : ℝ) := by
        have hdvd : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
        have hmul : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hdvd
        have hreal : 2 * ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
          have h1 : (2 * ((k * (k - 1) / 2 : ℕ) : ℝ)) = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h1
          exact h1
        linarith
      have h1 : (k : ℝ) * ((k : ℝ) - 1) / 2 * t ^ 2 ≤ (1 + t) ^ k :=
        (mul_le_mul_of_nonneg_right hch (sq_nonneg t)).trans hbin
      have h2 : 2 * ((k + 1 : ℕ) : ℝ) / ((1 + η) / 2) ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * t ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h3 : 8 / (t ^ 2 * ((1 + η) / 2)) ≤ (k : ℝ) - 1 := by linarith
        have h4 : 8 ≤ ((k : ℝ) - 1) * (t ^ 2 * ((1 + η) / 2)) :=
          (div_le_iff₀ (by positivity)).mp h3
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left 2 _
        push_cast; nlinarith
      exact h2.trans h1
    have hge_ak := ak_ge_pow k hη_pos hη_le1
    have hpow_eq : ((1 + η) / 2) ^ k = ((1 + η) / (1 + bhi)) ^ k * ((1 + bhi) / 2) ^ k := by
      rw [← mul_pow]; congr 1; field_simp
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hmul : 2 * ((1 + bhi) / 2) ^ k ≤ ((1 + η) / 2) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hk1_pos, pow_succ, hpow_eq]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (1 + η) / 2)).mp hrat_pow
      nlinarith [pow_pos (show (0 : ℝ) < (1 + bhi) / 2 by positivity) k]
    linarith
  have hak_pos : 0 < ak k η := ak_pos_of_pos k hη_pos hη_le1
  have h58 : Tendsto (fun M : ℕ => (5 / 8 : ℝ) ^ M) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨M, hM_lt⟩ := eventually_atTop.mp
    ((tendsto_order.mp h58).2 (α / 4) (by linarith) |>.and (eventually_ge_atTop 1))
  have hM_pow : (5 / 8 : ℝ) ^ M < α / 4 := (hM_lt M le_rfl).1
  have hM_pos : 1 ≤ M := (hM_lt M le_rfl).2
  set δ₀ : ℝ := min (ε / (2 * (M : ℝ) * (k : ℝ))) (((1 + bhi) / 2) ^ k / (4 * (k : ℝ) ^ 2))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  refine ⟨δ₀, hδ₀_pos, fun δ hδ_pos hδ_le => ?_⟩
  set err_t : ℝ := (3 / 8 : ℝ) * (α / 4) * ak k η
  have herr_pos : 0 < err_t := by positivity
  set h : ℕ := max 1 (Nat.ceil (24 * (k : ℝ) ^ 2 / err_t))
  set Z9_bd : ℝ := min (err_t ^ 2 / (256 * (k : ℝ) ^ 2 * (h : ℝ) + 1)) (err_t / (16 * (k : ℝ) ^ 2 + 1))
  have hZ9_pos : 0 < Z9_bd := lt_min (by positivity) (by positivity)
  obtain ⟨r1, hr1⟩ := local_swap_Z10 hβ hm hm_pos hsat k
    (((k + 1 : ℕ) : ℝ) * (err_t / 2)) (by positivity)
  obtain ⟨r2, hr2⟩ := block_spin_Z9 hβ hm hm_pos hsat Z9_bd hZ9_pos
  set r := max (max (max r1 r2) k) (Nat.ceil (8 * (k : ℝ) ^ 2 / err_t))
  obtain ⟨j1, hj1⟩ := hr1 r (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  obtain ⟨j2, hj2⟩ := hr2 r (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
  refine eventually_atTop.mpr ⟨max (max j1 j2) r, fun j hj => ?_⟩
  set l := 2 * j + 1
  have hr_le : r ≤ l + 2 := by have := le_trans (le_max_right _ _) hj; omega
  have hk_le : k ≤ (r + 1) ^ 3 := by
    have : k ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
    nlinarith [sq_nonneg (r + 1)]
  have hZ9_j := hj2 j (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hj))
  have hbox_err : (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
      2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9_bd) +
      (k : ℝ) ^ 2 * (3 / (h : ℝ) + 2 * Z9_bd) ≤ err_t / 2 := by
    have ht1 : (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) ≤ err_t / 8 := by
      have ha : Nat.ceil (8 * (k : ℝ) ^ 2 / err_t) ≤ r := le_max_right _ _
      have hb := Nat.le_ceil (8 * (k : ℝ) ^ 2 / err_t)
      have hc : (Nat.ceil (8 * (k : ℝ) ^ 2 / err_t) : ℝ) ≤ r := by exact_mod_cast ha
      have hge1 : (1 : ℝ) ≤ r + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
      have hr3 : 8 * (k : ℝ) ^ 2 / err_t ≤ (r + 1 : ℝ) ^ 3 := by nlinarith [sq_nonneg (r + 1 : ℝ)]
      rw [div_le_iff₀ (by positivity)]; have := (div_le_iff₀ herr_pos).mp hr3; linarith
    have ht2 : 2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9_bd) ≤ err_t / 8 := by
      have hb : Z9_bd ≤ err_t ^ 2 / (256 * (k : ℝ) ^ 2 * (h : ℝ) + 1) := min_le_left _ _
      have hsq : (2 * (k : ℝ) * Real.sqrt ((h : ℝ) * Z9_bd)) ^ 2 ≤ (err_t / 8) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hZ9_pos.le)]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * (k : ℝ) ^ 2 * (h : ℝ) + 1)).mp hb
        nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) (Nat.cast_nonneg (α := ℝ) h), hZ9_pos]
      exact le_of_sq_le_sq hsq (by positivity)
    have ht3 : (k : ℝ) ^ 2 * (3 / (h : ℝ)) ≤ err_t / 8 := by
      have ha : Nat.ceil (24 * (k : ℝ) ^ 2 / err_t) ≤ h := le_max_right 1 _
      have hb := Nat.le_ceil (24 * (k : ℝ) ^ 2 / err_t)
      have hc : (Nat.ceil (24 * (k : ℝ) ^ 2 / err_t) : ℝ) ≤ h := by exact_mod_cast ha
      have hh_pos : (0 : ℝ) < h := by exact_mod_cast lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)
      have := (div_le_iff₀ herr_pos).mp (hb.trans hc)
      rw [show (k : ℝ) ^ 2 * (3 / (h : ℝ)) = 3 * (k : ℝ) ^ 2 / (h : ℝ) by ring, div_le_iff₀ hh_pos]
      linarith
    have ht4 : (k : ℝ) ^ 2 * (2 * Z9_bd) ≤ err_t / 8 := by
      have hb : Z9_bd ≤ err_t / (16 * (k : ℝ) ^ 2 + 1) := min_le_right _ _
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (k : ℝ) ^ 2 + 1)).mp hb
      nlinarith [sq_nonneg (k : ℝ), hZ9_pos]
    linarith
  let b : ℕ → ℝ := fun s => η - ε + (s : ℝ) * (ε / (2 * (M : ℝ)))
  let P : ℕ → ℝ := fun s => av l β 0 (fun π => if bigMass δ π ≤ b s then (1 : ℝ) else 0)
  have hkδ_le : (k : ℝ) * δ ≤ ε / (2 * (M : ℝ)) := by
    have h1 : δ ≤ ε / (2 * (M : ℝ) * (k : ℝ)) := hδ_le.trans (min_le_left _ _)
    have h2 : δ * (2 * (M : ℝ) * (k : ℝ)) ≤ ε := (le_div_iff₀ (by positivity)).mp h1
    rw [le_div_iff₀ (by positivity)]; linarith
  have hk2δ_le : (k : ℝ) ^ 2 * δ ≤ (1 / 4 : ℝ) * ((1 + bhi) / 2) ^ k := by
    have h1 : δ ≤ ((1 + bhi) / 2) ^ k / (4 * (k : ℝ) ^ 2) := hδ_le.trans (min_le_right _ _)
    have h2 : δ * (4 * (k : ℝ) ^ 2) ≤ ((1 + bhi) / 2) ^ k := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hstep : ∀ s : ℕ, s < M → P s ≤ (5 / 8 : ℝ) * P (s + 1) + (3 / 8 : ℝ) * (α / 4) := by
    intro s hs
    have hbs_eq : b s + ε / (2 * (M : ℝ)) = b (s + 1) := by dsimp only [b]; push_cast; ring
    have hbs1_le : b (s + 1) ≤ bhi := by
      dsimp only [b, bhi]
      have hsM : ((s + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hs
      have h1 : ((s + 1 : ℕ) : ℝ) * (ε / (2 * (M : ℝ))) ≤ (M : ℝ) * (ε / (2 * (M : ℝ))) :=
        mul_le_mul_of_nonneg_right hsM (by positivity)
      have h2 : (M : ℝ) * (ε / (2 * (M : ℝ))) = ε / 2 := by field_simp
      linarith
    exact bigMass_ge_eta_step hβ hr_le hk_le (le_max_left 1 _) hδ_pos hZ9_pos hak_pos rfl
      hk_pow hk2δ_le hbox_err hZ9_j
      (hj1 j (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hj)))
      (by linarith) hbs1_le
  have hind : ∀ t' : ℕ, t' ≤ M → P (M - t') ≤ (5 / 8 : ℝ) ^ t' + α / 4 := by
    intro t'; induction t' with
    | zero =>
      intro _
      have hP1 : P M ≤ 1 := av_le_one_of_le_one hβ.le _ fun π => by split_ifs <;> norm_num
      rw [Nat.sub_zero, pow_zero]; linarith
    | succ t' ih =>
      intro ht'
      have hlt : M - (t' + 1) < M := by omega
      have hs := hstep (M - (t' + 1)) hlt
      rw [show M - (t' + 1) + 1 = M - t' by omega] at hs
      have hprev := ih (by omega)
      rw [pow_succ']; linarith
  have h0 := hind M le_rfl
  rw [Nat.sub_self] at h0
  have hlt_le : av l β 0 (fun π => if bigMass δ π < η - ε then (1 : ℝ) else 0) ≤ P 0 := by
    rw [show P 0 = av l β 0 _ from rfl, av_eq_sum_prob, av_eq_sum_prob]
    refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg hβ.le π)
    have hb0 : b 0 = η - ε := by simp [b]
    rw [hb0]; split_ifs with h1 h2 <;> norm_num
    linarith
  linarith

/-! ### Step 3: Infinitely many large cycles (`cycle_rank_pos_lower`) -/

private lemma sm_var_le_delta {l : ℕ} (π : Perm (Tor l)) {δ : ℝ} (hδ_pos : 0 < δ)
    (Sm : Finset (cycRep π))
    (hsm_small : ∀ C ∈ Sm, (C.1.card : ℝ) / (Vol l : ℝ) ≤ δ) :
    (2 : ℝ) ^ (-(Sm.card : ℤ)) *
      ∑ t' : Sm → Bool, (∑ C : Sm, (if t' C then (1 : ℝ) else -1) * ((C.1.1.card : ℝ) / (Vol l : ℝ))) ^ 2 ≤ δ := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hsq : ∑ t' : Sm → Bool,
      (∑ C : Sm, (if t' C then (1 : ℝ) else -1) * ((C.1.1.card : ℝ) / (Vol l : ℝ))) ^ 2 =
      (2 : ℝ) ^ Sm.card * ∑ C : Sm, ((C.1.1.card : ℝ) / (Vol l : ℝ)) ^ 2 := by
    have hexp : ∀ t' : Sm → Bool,
        (∑ C : Sm, (if t' C then (1 : ℝ) else -1) * ((C.1.1.card : ℝ) / (Vol l : ℝ))) ^ 2 =
        ∑ C1 : Sm, ∑ C2 : Sm,
          ((if t' C1 then (1 : ℝ) else -1) * ((C1.1.1.card : ℝ) / (Vol l : ℝ))) *
          ((if t' C2 then (1 : ℝ) else -1) * ((C2.1.1.card : ℝ) / (Vol l : ℝ))) := fun t' => by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun C1 _ => Finset.mul_sum _ _ _
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ C1 : Sm,
        ∑ t' : Sm → Bool, ∑ C2 : Sm,
          ((if t' C1 then (1 : ℝ) else -1) * ((C1.1.1.card : ℝ) / (Vol l : ℝ))) *
          ((if t' C2 then (1 : ℝ) else -1) * ((C2.1.1.card : ℝ) / (Vol l : ℝ))) =
        ∑ C2 : Sm, ∑ t' : Sm → Bool,
          ((if t' C1 then (1 : ℝ) else -1) * ((C1.1.1.card : ℝ) / (Vol l : ℝ))) *
          ((if t' C2 then (1 : ℝ) else -1) * ((C2.1.1.card : ℝ) / (Vol l : ℝ))) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C1 _ => ?_
    rw [Finset.sum_eq_single C1]
    · have hdiag : ∀ t' : Sm → Bool,
          ((if t' C1 then (1 : ℝ) else -1) * ((C1.1.1.card : ℝ) / (Vol l : ℝ))) *
          ((if t' C1 then (1 : ℝ) else -1) * ((C1.1.1.card : ℝ) / (Vol l : ℝ))) =
          ((C1.1.1.card : ℝ) / (Vol l : ℝ)) ^ 2 := fun t' => by cases t' C1 <;> simp <;> ring
      simp_rw [hdiag, Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    · intro C2 _ hne
      let fl : (Sm → Bool) ≃ (Sm → Bool) := {
        toFun := fun t' C => if C = C2 then !t' C else t' C
        invFun := fun t' C => if C = C2 then !t' C else t' C
        left_inv := fun t' => funext fun C => by by_cases hC : C = C2 <;> simp [hC]
        right_inv := fun t' => funext fun C => by by_cases hC : C = C2 <;> simp [hC]
      }
      have hneg := fl.sum_comp (fun t' : Sm → Bool =>
        ((if t' C1 then (1 : ℝ) else -1) * ((C1.1.1.card : ℝ) / (Vol l : ℝ))) *
        ((if t' C2 then (1 : ℝ) else -1) * ((C2.1.1.card : ℝ) / (Vol l : ℝ))))
      have hpt_f : ∀ t' : Sm → Bool,
          ((if fl t' C1 then (1 : ℝ) else -1) * ((C1.1.1.card : ℝ) / (Vol l : ℝ))) *
          ((if fl t' C2 then (1 : ℝ) else -1) * ((C2.1.1.card : ℝ) / (Vol l : ℝ))) =
          -(((if t' C1 then (1 : ℝ) else -1) * ((C1.1.1.card : ℝ) / (Vol l : ℝ))) *
            ((if t' C2 then (1 : ℝ) else -1) * ((C2.1.1.card : ℝ) / (Vol l : ℝ)))) :=
        fun t' => by
          have h1 : fl t' C1 = t' C1 := ite_eq_right hne.symm
          have h2 : fl t' C2 = !t' C2 := ite_eq_left rfl
          rw [h1, h2]; cases t' C2 <;> simp
      simp_rw [hpt_f, Finset.sum_neg_distrib] at hneg
      linarith
    · intro hn; exact (hn (mem_univ C1)).elim
  rw [hsq, ← mul_assoc, r_zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), one_mul]
  have hdisj := cycSet_pairwiseDisjoint π
  have htot : ∑ C : cycRep π, (C.1.card : ℝ) / (Vol l : ℝ) = 1 := by
    rw [← Finset.sum_div, Finset.sum_coe_sort (cycRep π) (fun C => (C.card : ℝ)), ← Nat.cast_sum]
    have hc : ∑ C ∈ univ.image (cycSet π), C.card = ((univ.image (cycSet π)).biUnion id).card :=
      (Finset.card_biUnion hdisj).symm
    change ((∑ C ∈ univ.image (cycSet π), C.card : ℕ) : ℝ) / (Vol l : ℝ) = 1
    rw [hc, cycSet_biUnion_univ π, card_univ, card_tor l, div_self hVpos.ne']
  have hsum_le1 : ∑ C : Sm, (C.1.1.card : ℝ) / (Vol l : ℝ) ≤ 1 := by
    rw [← htot, Finset.sum_coe_sort Sm (fun C : cycRep π => (C.1.card : ℝ) / (Vol l : ℝ))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sm) fun _ _ _ => by positivity
  calc ∑ C : Sm, ((C.1.1.card : ℝ) / (Vol l : ℝ)) ^ 2
      ≤ ∑ C : Sm, δ * ((C.1.1.card : ℝ) / (Vol l : ℝ)) := Finset.sum_le_sum fun C _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hsm_small C.1 C.2) (by positivity)
    _ = δ * ∑ C : Sm, (C.1.1.card : ℝ) / (Vol l : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hsum_le1 hδ_pos.le
    _ = δ := mul_one δ

private lemma colorMag_eq_sum_cyc {l : ℕ} (π : Perm (Tor l)) (s : cycRep π → Bool) :
    colorMag π s = ∑ C : cycRep π, (if s C then (1 : ℝ) else -1) * ((C.1.card : ℝ) / (Vol l : ℝ)) := by
  let g : Tor l → cycRep π := fun x => ⟨cycSet π x, mem_image_of_mem _ (mem_univ x)⟩
  have hfib : ∀ C : cycRep π, univ.filter (fun x : Tor l => g x = C) = C.1 := fun C => by
    ext x; simp only [mem_filter, mem_univ, true_and, g, Subtype.ext_iff]
    constructor
    · intro h; rw [← h]; exact (mem_cycSet _ _ _).mpr SameCycle.rfl
    · intro hx
      obtain ⟨x0, _, hx0⟩ := mem_image.mp C.2
      rw [← hx0] at hx ⊢
      have hsc := (mem_cycSet π x0 x).mp hx
      ext y; simp only [mem_cycSet]
      exact ⟨fun hy => hsc.trans hy, fun hy => hsc.symm.trans hy⟩
  unfold colorMag
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := g) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun C _ => ?_
  have heq : ∑ x ∈ univ.filter (fun x : Tor l => g x = C), (Vol l : ℝ)⁻¹ * (if s (g x) then (1 : ℝ) else -1) =
      ∑ _x ∈ C.1, (Vol l : ℝ)⁻¹ * (if s C then (1 : ℝ) else -1) := by
    rw [← hfib C]
    exact Finset.sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [heq, Finset.sum_const, nsmul_eq_mul]; ring

private lemma bigMass_eq_sum_heavy {l : ℕ} (π : Perm (Tor l)) (δ : ℝ)
    (H : Finset (cycRep π)) (hH : ∀ C : cycRep π, C ∈ H ↔ δ * (Vol l : ℝ) ≤ (C.1.card : ℝ)) :
    ∑ C ∈ H, (C.1.card : ℝ) / (Vol l : ℝ) = bigMass δ π := by
  have hdisjH : Set.PairwiseDisjoint (H : Set (cycRep π)) (fun C => C.1) :=
    fun C1 _ C2 _ hne => cycSet_pairwiseDisjoint π C1.2 C2.2 fun he => hne (Subtype.ext he)
  have heq_s : H.biUnion (fun C => C.1) = univ.filter (fun x : Tor l => δ * (Vol l : ℝ) ≤ (len π x : ℝ)) := by
    ext x; simp only [mem_biUnion, mem_filter, mem_univ, true_and, hH]
    constructor
    · rintro ⟨C, hle, hx⟩
      obtain ⟨x0, _, hx0⟩ := mem_image.mp C.2
      rw [← hx0] at hx hle
      have hsc := (mem_cycSet π x0 x).mp hx
      rwa [card_cycSet, ← len_eq_minimalPeriod, len_same hsc] at hle
    · intro hle
      exact ⟨⟨cycSet π x, mem_image_of_mem _ (mem_univ x)⟩,
        by rwa [card_cycSet, ← len_eq_minimalPeriod], (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
  rw [← Finset.sum_div]; unfold bigMass; congr 1
  rw [Finset.sum_boole, ← heq_s, Finset.card_biUnion hdisjH, Nat.cast_sum]

private lemma sum_prod_single_le {A B : Type*} [Fintype A] [Fintype B]
    (F : A × B → ℝ) (hF : ∀ p, 0 ≤ F p) (a₀ : A) :
    ∑ b : B, F (a₀, b) ≤ ∑ p : A × B, F p := by
  rw [Fintype.sum_prod_type]
  exact Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => hF _) (mem_univ a₀)

private lemma cycle_rank_pos_pt {l h : ℕ} (π : Perm (Tor l)) {η ε δ : ℝ}
    (hε_pos : 0 < ε) (hδ_pos : 0 < δ) (hδ_ε : δ ≤ ε ^ 2 / 2)
    (g : ℝ → ℝ) (hg_def : ∀ w, g w = max 0 (min 1 ((w - (η - 2 * ε)) / (ε / 2)))) :
    (if ((univ.image (cycSet π)).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)).card < h ∧
        η - ε / 2 ≤ bigMass δ π then (2 : ℝ) ^ (-(h : ℤ)) else 0) ≤
    (2 : ℝ) ^ (-(numCyc π : ℤ)) * ∑ s : cycRep π → Bool, g (colorMag π s) := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hg_nn : ∀ w, 0 ≤ g w := fun w => by rw [hg_def]; exact le_max_left 0 _
  by_cases hcond : ((univ.image (cycSet π)).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)).card < h ∧
      η - ε / 2 ≤ bigMass δ π
  · rw [ite_eq_left hcond]
    let H : Finset (cycRep π) := univ.filter fun C => δ * (Vol l : ℝ) ≤ (C.1.card : ℝ)
    let Sm : Finset (cycRep π) := univ \ H
    have hH_card : H.card ≤ h - 1 := by
      have hc : H.card = ((univ.image (cycSet π)).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)).card :=
        Finset.card_bij (fun C _ => C.1)
          (fun C hC => mem_filter.mpr ⟨C.2, (mem_filter.mp hC).2⟩)
          (fun _ _ _ _ he => Subtype.ext he)
          (fun C hC => ⟨⟨C, (mem_filter.mp hC).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hC).2⟩, rfl⟩)
      omega
    let eC : (cycRep π → Bool) ≃ (H → Bool) × (Sm → Bool) := {
      toFun := fun s => (fun C => s C.1, fun C => s C.1)
      invFun := fun ⟨a, b⟩ C => if hC : C ∈ H then a ⟨C, hC⟩ else b ⟨C, mem_sdiff.mpr ⟨mem_univ _, hC⟩⟩
      left_inv := fun s => funext fun C => by by_cases hC : C ∈ H <;> simp [hC]
      right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun ⟨C, hC⟩ => by simp [hC])
        (funext fun ⟨C, hC⟩ => by simp [(mem_sdiff.mp hC).2])
    }
    have hsm_var := sm_var_le_delta π hδ_pos Sm fun C hC => by
      have hn := (mem_sdiff.mp hC).2
      simp only [H, mem_filter, mem_univ, true_and, not_le] at hn
      exact (div_le_iff₀ hVpos).mpr hn.le
    let smSum : (Sm → Bool) → ℝ := fun t' =>
      ∑ C : Sm, (if t' C then (1 : ℝ) else -1) * ((C.1.1.card : ℝ) / (Vol l : ℝ))
    have hgood_sm : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(Sm.card : ℤ)) *
        ∑ t' : Sm → Bool, (if |smSum t'| ≤ ε then (1 : ℝ) else 0) := by
      have hbad_le : (2 : ℝ) ^ (-(Sm.card : ℤ)) *
          ∑ t' : Sm → Bool, (if ε < |smSum t'| then (1 : ℝ) else 0) ≤ 1 / 2 := by
        have h1 : ∀ t' : Sm → Bool,
            ε ^ 2 * (if ε < |smSum t'| then (1 : ℝ) else 0) ≤ smSum t' ^ 2 := fun t' => by
          by_cases hlt : ε < |smSum t'|
          · simp only [hlt, ite_true, mul_one]
            exact (pow_le_pow_left₀ hε_pos.le hlt.le 2).trans_eq (sq_abs (smSum t'))
          · simp only [hlt, ite_false, mul_zero]; exact sq_nonneg _
        have h2 : ε ^ 2 * ((2 : ℝ) ^ (-(Sm.card : ℤ)) *
            ∑ t' : Sm → Bool, (if ε < |smSum t'| then (1 : ℝ) else 0)) ≤ δ := by
          have hpull : ε ^ 2 * ((2 : ℝ) ^ (-(Sm.card : ℤ)) *
              ∑ t' : Sm → Bool, (if ε < |smSum t'| then (1 : ℝ) else 0)) =
              (2 : ℝ) ^ (-(Sm.card : ℤ)) *
              ∑ t' : Sm → Bool, (ε ^ 2 * (if ε < |smSum t'| then (1 : ℝ) else 0)) := by
            rw [← mul_assoc, mul_comm (ε ^ 2), mul_assoc, Finset.mul_sum]
          rw [hpull]
          exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t' _ => h1 t') (by positivity)).trans hsm_var
        exact le_of_mul_le_mul_left (h2.trans (hδ_ε.trans_eq (by ring))) (sq_pos_of_pos hε_pos)
      have hsum1 : (2 : ℝ) ^ (-(Sm.card : ℤ)) *
          ((∑ t' : Sm → Bool, (if |smSum t'| ≤ ε then (1 : ℝ) else 0)) +
           (∑ t' : Sm → Bool, (if ε < |smSum t'| then (1 : ℝ) else 0))) = 1 := by
        rw [← Finset.sum_add_distrib]
        have hpt1 : ∀ t' : Sm → Bool,
            (if |smSum t'| ≤ ε then (1 : ℝ) else 0) +
            (if ε < |smSum t'| then (1 : ℝ) else 0) = 1 := fun t' => by
          by_cases hle : |smSum t'| ≤ ε
          · simp only [hle, not_lt.mpr hle, ite_true, ite_false, add_zero]
          · simp only [hle, lt_of_not_ge hle, ite_false, ite_true, zero_add]
        simp_rw [hpt1]
        rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
          nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
          r_zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
      linarith
    have hcard_eq : numCyc π = H.card + Sm.card := by
      have h1 : H.card + Sm.card = (univ : Finset (cycRep π)).card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ H)]
      rw [h1, card_univ, Fintype.card_coe]; rfl
    have hmag_split : ∀ t' : Sm → Bool,
        colorMag π (eC.symm (fun _ => true, t')) = bigMass δ π + smSum t' := fun t' => by
      rw [colorMag_eq_sum_cyc π (eC.symm (fun _ => true, t')),
        ← Finset.sum_sdiff (Finset.subset_univ H), add_comm]
      congr 1
      · have hH_eq : ∑ C ∈ H, (if eC.symm (fun _ => true, t') C then (1 : ℝ) else -1) *
            ((C.1.card : ℝ) / (Vol l : ℝ)) = ∑ C ∈ H, (C.1.card : ℝ) / (Vol l : ℝ) :=
          Finset.sum_congr rfl fun C hC => by simp [eC, hC]
        rw [hH_eq]
        exact bigMass_eq_sum_heavy π δ H fun C => by simp [H]
      · rw [← Finset.sum_coe_sort Sm (fun C => _)]
        exact Finset.sum_congr rfl fun C _ => by simp [eC, (mem_sdiff.mp C.2).2]
    calc (2 : ℝ) ^ (-(h : ℤ))
        ≤ (2 : ℝ) ^ (-(H.card : ℤ)) * (1 / 2 : ℝ) := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℤ)) by norm_num,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ ≤ (2 : ℝ) ^ (-(H.card : ℤ)) * ((2 : ℝ) ^ (-(Sm.card : ℤ)) *
            ∑ t' : Sm → Bool, if |smSum t'| ≤ ε then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left hgood_sm (by positivity)
      _ = (2 : ℝ) ^ (-(numCyc π : ℤ)) * ∑ t' : Sm → Bool, if |smSum t'| ≤ ε then (1 : ℝ) else 0 := by
          rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hcard_eq]; congr 2; omega
      _ ≤ (2 : ℝ) ^ (-(numCyc π : ℤ)) * ∑ t' : Sm → Bool,
            g (colorMag π (eC.symm (fun _ => true, t'))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t' _ => ?_) (by positivity)
          split_ifs with hs_le
          · rw [hmag_split t', hg_def]
            have hw_ge : η - 3 * ε / 2 ≤ bigMass δ π + smSum t' := by
              linarith [(abs_le.mp hs_le).1, hcond.2]
            have hdiv : 1 ≤ (bigMass δ π + smSum t' - (η - 2 * ε)) / (ε / 2) :=
              (one_le_div (by linarith)).mpr (by linarith)
            rw [min_eq_left hdiv, max_eq_right zero_le_one]
          · exact hg_nn _
      _ ≤ (2 : ℝ) ^ (-(numCyc π : ℤ)) * ∑ s : cycRep π → Bool, g (colorMag π s) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← eC.symm.sum_comp]
          exact sum_prod_single_le (fun p => g (colorMag π (eC.symm p))) (fun _ => hg_nn _) (fun _ => true)
  · rw [ite_eq_right hcond]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hg_nn _)

lemma cycle_rank_pos_lower {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    (h : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j : ℕ in atTop,
      av (2 * j + 1) β 0 (fun π =>
        if ((univ.image (cycSet π)).filter fun C => δ * (Vol (2 * j + 1) : ℝ) ≤ (C.card : ℝ)).card < h
        then (1 : ℝ) else 0) < α := by
  set η := 2 * m
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := eta_le_one hβ hm
  set ε := min (η / 4) (α * η * (2 : ℝ) ^ (-(h + 3 : ℤ)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε4 : ε ≤ η / 4 := min_le_left _ _
  obtain ⟨δ₀, hδ₀_pos, hge⟩ := bigMass_ge_eta hβ hm hm_pos hsat (ε := ε / 2) (α := α / 4)
    (by linarith) (by linarith)
  set δ := min δ₀ (ε ^ 2 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
  refine ⟨δ, hδ_pos, ?_⟩
  let g : ℝ → ℝ := fun w => max 0 (min 1 ((w - (η - 2 * ε)) / (ε / 2)))
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) :=
    (continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))).continuousOn
  have hlim_g := colorMag_continuous_tendsto hβ hm hm_pos hsat g hg_cont
  have hI_lt : (2 * η)⁻¹ * ∫ w in (-η)..η, g w < α * (2 : ℝ) ^ (-(h + 2 : ℤ)) := by
    have hsub1 : Set.uIcc (-η) (η - 2 * ε) ⊆ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by linarith)]; exact fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hsub2 : Set.uIcc (η - 2 * ε) η ⊆ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by linarith)]; exact fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hsplit : ∫ w in (-η)..η, g w =
        (∫ w in (-η)..(η - 2 * ε), g w) + (∫ w in (η - 2 * ε)..η, g w) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.mono hsub1).intervalIntegrable
        (hg_cont.mono hsub2).intervalIntegrable).symm
    have hzero : ∫ w in (-η)..(η - 2 * ε), g w = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
      dsimp only [g]
      have hnp : (w - (η - 2 * ε)) / (ε / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hw.2]) (by linarith)
      rw [min_eq_right (by linarith), max_eq_left hnp]
    have hbd : ∫ w in (η - 2 * ε)..η, g w ≤ 2 * ε := by
      have hm' := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : η - 2 * ε ≤ η)
        (hg_cont.mono hsub2).intervalIntegrable
        intervalIntegrable_const
        (fun w _ => show g w ≤ 1 from max_le (by norm_num) (min_le_left 1 _))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm'; linarith
    have hε_bd : ε ≤ α * η * (2 : ℝ) ^ (-(h + 3 : ℤ)) := min_le_right _ _
    have hlt_eq : (2 * η)⁻¹ * (2 * ε) = ε / η := by field_simp
    have hpow : (2 : ℝ) ^ (-(h + 3 : ℤ)) < (2 : ℝ) ^ (-(h + 2 : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    rw [hsplit, hzero, zero_add]
    calc (2 * η)⁻¹ * ∫ w in (η - 2 * ε)..η, g w
        ≤ (2 * η)⁻¹ * (2 * ε) := mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = ε / η := hlt_eq
      _ ≤ α * (2 : ℝ) ^ (-(h + 3 : ℤ)) := (div_le_iff₀ hη_pos).mpr (by linarith)
      _ < α * (2 : ℝ) ^ (-(h + 2 : ℤ)) := mul_lt_mul_of_pos_left hpow hα
  have h1 := (tendsto_order.mp hlim_g).2 (α * (2 : ℝ) ^ (-(h + 2 : ℤ))) hI_lt
  have h2 := hge δ hδ_pos (min_le_left _ _)
  refine (h1.and h2).mono fun j ⟨hg_lt, hmass_lt⟩ => ?_
  set l := 2 * j + 1
  have havg_le : (2 : ℝ) ^ (-(h : ℤ)) *
      av l β 0 (fun π => if ((univ.image (cycSet π)).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)).card < h ∧
          η - ε / 2 ≤ bigMass δ π then (1 : ℝ) else 0) ≤
      av l β 0 (fun π => (2 : ℝ) ^ (-(numCyc π : ℤ)) * ∑ s : cycRep π → Bool, g (colorMag π s)) := by
    rw [av_eq_sum_prob, av_eq_sum_prob, Finset.mul_sum]
    refine Finset.sum_le_sum fun π _ => ?_
    rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-(h : ℤ))) (prob l β π), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg hβ.le π)
    have hpt := cycle_rank_pos_pt (h := h) π hε_pos hδ_pos (min_le_right _ _) g (fun _ => rfl)
    split_ifs at hpt ⊢ <;> simpa using hpt
  have hboth : av l β 0 (fun π =>
      if ((univ.image (cycSet π)).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)).card < h ∧
          η - ε / 2 ≤ bigMass δ π then (1 : ℝ) else 0) < α / 4 := by
    have h1' := havg_le.trans_lt hg_lt
    have hpow : (2 : ℝ) ^ (-(h + 2 : ℤ)) = (2 : ℝ) ^ (-(h : ℤ)) * (1 / 4 : ℝ) := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℤ)) by norm_num,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    rw [hpow] at h1'
    have hc : 0 < (2 : ℝ) ^ (-(h : ℤ)) := by positivity
    nlinarith
  have hsplit_ev : av l β 0 (fun π =>
      if ((univ.image (cycSet π)).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)).card < h
      then (1 : ℝ) else 0) ≤
      av l β 0 (fun π =>
        if ((univ.image (cycSet π)).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)).card < h ∧
            η - ε / 2 ≤ bigMass δ π then (1 : ℝ) else 0) +
      av l β 0 (fun π => if bigMass δ π < η - ε / 2 then (1 : ℝ) else 0) := by
    rw [av_eq_sum_prob, av_eq_sum_prob, av_eq_sum_prob, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun π _ => ?_
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg hβ.le π)
    by_cases h1 : ((univ.image (cycSet π)).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)).card < h
    · by_cases h2 : η - ε / 2 ≤ bigMass δ π
      · simp [h1, h2, not_lt.mpr h2]
      · simp [h1, h2, lt_of_not_ge h2]
    · simp only [h1, false_and, ite_false, zero_add]; split_ifs <;> norm_num
  linarith

/-! ### Step 4: `two_swap_Z9` (Z9 preserved after two independent box swaps) -/

def Z9Of {l r : ℕ} (z : Tor l) (π : Perm (Tor l)) : ℝ :=
  ∑ C ∈ univ.image (cycSet π),
    (((C ∩ boxSet l r z).card : ℝ) / ((boxSet l r z).card : ℝ) - (C.card : ℝ) / (Vol l : ℝ)) ^ 2

lemma Z9Of_mem_Icc {l r : ℕ} (hr : r ≤ l + 2) (z : Tor l) (π : Perm (Tor l)) :
    Z9Of (r := r) z π ∈ Set.Icc (0 : ℝ) 2 := by
  have hBpos : (0 : ℝ) < (boxSet l r z).card := by rw [card_boxSet hr z]; positivity
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hdisj : Set.PairwiseDisjoint (univ.image (cycSet π) : Set (Finset (Tor l))) id := by
    intro C1 h1 C2 h2 hne
    obtain ⟨x1, _, rfl⟩ := mem_image.mp h1; obtain ⟨x2, _, rfl⟩ := mem_image.mp h2
    refine Finset.disjoint_left.mpr fun y hy1 hy2 => hne ?_
    have hs1 := (mem_cycSet π x1 y).mp hy1; have hs2 := (mem_cycSet π x2 y).mp hy2
    ext w; simp only [mem_cycSet]
    exact ⟨fun hw => hs2.trans (hs1.symm.trans hw), fun hw => hs1.trans (hs2.symm.trans hw)⟩
  have hun : (univ.image (cycSet π)).biUnion id = univ := by
    ext y; simp only [mem_biUnion, id_eq, mem_image, mem_univ, true_and, iff_true]
    exact ⟨cycSet π y, ⟨y, rfl⟩, (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
  have hsumB : ∑ C ∈ univ.image (cycSet π), ((C ∩ boxSet l r z).card : ℝ) / ((boxSet l r z).card : ℝ) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hdj : Set.PairwiseDisjoint (univ.image (cycSet π) : Set (Finset (Tor l))) (fun C => C ∩ boxSet l r z) :=
      fun C1 h1 C2 h2 hne => (hdisj h1 h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hb : (univ.image (cycSet π)).biUnion (fun C => C ∩ boxSet l r z) = boxSet l r z := by
      ext y; simp only [mem_biUnion, mem_inter]
      exact ⟨fun ⟨_, _, _, hy⟩ => hy, fun hy => ⟨cycSet π y, mem_image_of_mem _ (mem_univ y),
        (mem_cycSet _ _ _).mpr SameCycle.rfl, hy⟩⟩
    rw [← Finset.card_biUnion hdj, hb, div_self hBpos.ne']
  have hsumV : ∑ C ∈ univ.image (cycSet π), (C.card : ℝ) / (Vol l : ℝ) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hc : ∑ C ∈ univ.image (cycSet π), C.card = ((univ.image (cycSet π)).biUnion id).card :=
      (Finset.card_biUnion hdisj).symm
    rw [hc, hun, card_univ, card_tor l, div_self hVpos.ne']
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  calc Z9Of z π
      ≤ ∑ C ∈ univ.image (cycSet π),
          (((C ∩ boxSet l r z).card : ℝ) / ((boxSet l r z).card : ℝ) + (C.card : ℝ) / (Vol l : ℝ)) := by
        refine Finset.sum_le_sum fun C _ => ?_
        have h1 : 0 ≤ ((C ∩ boxSet l r z).card : ℝ) / ((boxSet l r z).card : ℝ) := by positivity
        have h2 : 0 ≤ (C.card : ℝ) / (Vol l : ℝ) := by positivity
        have h3 : ((C ∩ boxSet l r z).card : ℝ) / ((boxSet l r z).card : ℝ) ≤ 1 :=
          (div_le_one hBpos).mpr (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
        have h4 : (C.card : ℝ) / (Vol l : ℝ) ≤ 1 :=
          (div_le_one hVpos).mpr (by exact_mod_cast (Finset.card_le_univ C).trans_eq (card_tor l))
        nlinarith
    _ = 2 := by rw [Finset.sum_add_distrib, hsumB, hsumV]; norm_num

def avgTwoSwap (l r : ℕ) (F : Perm (Tor l) → ℝ) (π : Perm (Tor l)) : ℝ :=
  (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
    ((injTuples 2 (boxSet l r z)).card : ℝ)⁻¹ *
      ∑ f ∈ (injTuples 2 (boxSet l r z)).attach,
        F (π * Equiv.swap (f.1 0).1 (f.1 1).1)

lemma two_swap_Z9 {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      av l β 0 (fun π =>
        (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l,
          avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π) < ε := by
  obtain ⟨r1, hr1⟩ := local_swap_unweighted_two hβ hm hm_pos hsat (ε := ε / 200) (by linarith)
  obtain ⟨r2, hr2⟩ := block_spin_Z9 hβ hm hm_pos hsat (ε / 100) (by linarith)
  refine ⟨max (max r1 r2) 2, fun r hr => ?_⟩
  obtain ⟨j1, hj1⟩ := hr1 r (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr)
  obtain ⟨j2, hj2⟩ := hr2 r (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr)
  refine ⟨max (max j1 j2) r, fun j hj => ?_⟩
  dsimp only
  set l := 2 * j + 1
  have hr_le : r ≤ l + 2 := by have := le_trans (le_max_right _ _) hj; omega
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hswap_av : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l,
        avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π) =
      2 * ((Vol l : ℝ)⁻¹ * ∑ z3 : Tor l,
        av l β 0 (avgTwoSwap l r (avgTwoSwap l r (fun π => Z9Of (r := r) z3 π / 2)))) := by
    have hscale : ∀ (F : Perm (Tor l) → ℝ) (π : Perm (Tor l)),
        avgTwoSwap l r (fun σ => 2 * F σ) π = 2 * avgTwoSwap l r F π := fun F π => by
      unfold avgTwoSwap
      have : ∀ z : Tor l, ((injTuples 2 (boxSet l r z)).card : ℝ)⁻¹ *
          ∑ f ∈ (injTuples 2 (boxSet l r z)).attach, 2 * F (π * Equiv.swap (f.1 0).1 (f.1 1).1) =
          2 * (((injTuples 2 (boxSet l r z)).card : ℝ)⁻¹ *
            ∑ f ∈ (injTuples 2 (boxSet l r z)).attach, F (π * Equiv.swap (f.1 0).1 (f.1 1).1)) :=
        fun z => by rw [← Finset.mul_sum]; ring
      simp_rw [this, ← Finset.mul_sum]; ring
    have h2 : ∀ z3 : Tor l, ∀ π : Perm (Tor l),
        avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π =
        2 * avgTwoSwap l r (avgTwoSwap l r (fun σ => Z9Of (r := r) z3 σ / 2)) π := fun z3 π => by
      have heq : (Z9Of (r := r) z3 : Perm (Tor l) → ℝ) = fun σ => 2 * (Z9Of (r := r) z3 σ / 2) :=
        funext fun σ => by ring
      conv_lhs => rw [heq]
      rw [show avgTwoSwap l r (fun σ => 2 * (Z9Of (r := r) z3 σ / 2)) =
          fun τ => 2 * avgTwoSwap l r (fun σ => Z9Of (r := r) z3 σ / 2) τ from funext (hscale _)]
      exact hscale _ π
    simp_rw [h2, av_eq_sum_prob, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z3 _ => Finset.sum_congr rfl fun π _ => by ring
  have hper_z : ∀ z3 : Tor l,
      av l β 0 (avgTwoSwap l r (avgTwoSwap l r (fun π => Z9Of (r := r) z3 π / 2))) ≤
      16 * av l β 0 (fun π => Z9Of (r := r) z3 π / 2) + 20 * (ε / 200) := fun z3 => by
    let F0 : Perm (Tor l) → ℝ := fun π => Z9Of (r := r) z3 π / 2
    have hF0_0 : ∀ π, 0 ≤ F0 π := fun π => div_nonneg (Z9Of_mem_Icc hr_le z3 π).1 (by norm_num)
    have hF0_1 : ∀ π, F0 π ≤ 1 := fun π => (div_le_one (by norm_num)).mpr (Z9Of_mem_Icc hr_le z3 π).2
    let F1 : Perm (Tor l) → ℝ := avgTwoSwap l r F0
    have hcard_pos : ∀ z : Tor l, 0 < (injTuples 2 (boxSet l r z)).card := fun z => by
      rw [card_injTuples, card_boxSet hr_le z]
      exact Nat.descFactorial_pos.mpr (by have : 2 ≤ r := le_trans (le_max_right _ _) hr; nlinarith [sq_nonneg (r + 1)])
    have hF1_0 : ∀ π, 0 ≤ F1 π := fun π =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hF0_0 _))
    have hF1_1 : ∀ π, F1 π ≤ 1 := fun π => by
      calc F1 π
          ≤ (Vol l : ℝ)⁻¹ * ∑ z : Tor l, ((injTuples 2 (boxSet l r z)).card : ℝ)⁻¹ *
              ∑ _f ∈ (injTuples 2 (boxSet l r z)).attach, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hF0_1 _) (by positivity)) (by positivity)
        _ = 1 := by
            have : ∀ z : Tor l, ((injTuples 2 (boxSet l r z)).card : ℝ)⁻¹ *
                ∑ _f ∈ (injTuples 2 (boxSet l r z)).attach, (1 : ℝ) = 1 := fun z => by
              rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one,
                inv_mul_cancel₀ (by exact_mod_cast (hcard_pos z).ne')]
            simp_rw [this, Finset.sum_const, card_univ, card_tor l, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ hVpos.ne']
    have s1 : av l β 0 (avgTwoSwap l r F1) ≤ 4 * av l β 0 F1 + 4 * (ε / 200) :=
      hj1 j (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hj)) F1 hF1_0 hF1_1
    have s2 : av l β 0 F1 ≤ 4 * av l β 0 F0 + 4 * (ε / 200) :=
      hj1 j (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hj)) F0 hF0_0 hF0_1
    calc av l β 0 (avgTwoSwap l r (avgTwoSwap l r F0))
        = av l β 0 (avgTwoSwap l r F1) := rfl
      _ ≤ 4 * av l β 0 F1 + 4 * (ε / 200) := s1
      _ ≤ 4 * (4 * av l β 0 F0 + 4 * (ε / 200)) + 4 * (ε / 200) := by linarith
      _ = 16 * av l β 0 F0 + 20 * (ε / 200) := by ring
  have hZ9_z : ∀ z3 : Tor l, av l β 0 (fun π => Z9Of (r := r) z3 π / 2) =
      av l β 0 (fun π => Z9Of (r := r) 0 π) / 2 := fun z3 => by
    have hhalf : av l β 0 (fun π => Z9Of (r := r) z3 π / 2) =
        av l β 0 (Z9Of (r := r) z3) / 2 := by
      rw [av_eq_sum_prob, av_eq_sum_prob, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hhalf]
    exact congrArg (· / 2) (by unfold Z9Of; exact av_Z9f_eq_zero l r β z3)
  have hZ9_lt : av l β 0 (fun π => Z9Of (r := r) 0 π) < ε / 100 :=
    hj2 j (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hj))
  rw [hswap_av]
  calc 2 * ((Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, av l β 0 (avgTwoSwap l r (avgTwoSwap l r (fun π => Z9Of (r := r) z3 π / 2))))
      ≤ 2 * ((Vol l : ℝ)⁻¹ * ∑ _z3 : Tor l, (16 * (av l β 0 (fun π => Z9Of (r := r) 0 π) / 2) + 20 * (ε / 200))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun z3 _ => by rw [← hZ9_z z3]; exact hper_z z3) (by positivity)) (by norm_num)
    _ = 16 * av l β 0 (fun π => Z9Of (r := r) 0 π) + ε / 5 := by
        rw [Finset.sum_const, card_univ, card_tor l, nsmul_eq_mul, inv_mul_cancel_left₀ hVpos.ne']; ring
    _ < ε := by linarith

end MassAndArcs2

end FerroODCM
end
