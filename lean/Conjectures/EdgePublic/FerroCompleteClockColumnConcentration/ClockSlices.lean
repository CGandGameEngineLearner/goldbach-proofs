import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.ClockBridge3
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.DiscreteSpinProxy

noncomputable section
namespace FCCC.CS

open Finset Equiv Filter MeasureTheory FTOD FTOD.FixedClock FCCC.CB
open scoped Classical Topology Matrix.Norms.L2Operator

-- ============================================================================
-- Section 1: Continuous-time slices and FixedClock.ker identification
-- ============================================================================

def winW {l : ℕ} (s t : ℝ) (w : W' l) : W' l :=
  fun e => (w e).filter fun u => s ≤ u ∧ u < t

def toW {l : ℕ} (w : W' l) : W l :=
  (perm' w, Finset.univ.filter fun e => (w e).Nonempty)

def sliceW {l : ℕ} (M : ℕ) (w : W' l) (j : Fin M) : W l :=
  toW (winW ((j.val : ℝ) / M) (((j.val + 1 : ℕ) : ℝ) / M) w)

private lemma integrable_sum_finset {α ι : Type} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma int_finset_sum {α ι : Type} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have hsub : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add h1 (integrable_sum_finset s f hsub), ih hsub]

private lemma tsum_finset_sum' {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    ∑' n : ℕ, ∑ i ∈ s, f i n = ∑ i ∈ s, ∑' n : ℕ, f i n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h2 : Summable fun n => ∑ i ∈ s, f i n :=
      summable_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [(hf a (Finset.mem_insert_self a s)).tsum_add h2,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma foldl_trans_append {α β : Type} (g : α → Equiv.Perm β) (L1 L2 : List α) :
    (L1 ++ L2).foldl (fun (p : Equiv.Perm β) z => p.trans (g z)) 1 =
      (L2.foldl (fun (p : Equiv.Perm β) z => p.trans (g z)) 1) *
        (L1.foldl (fun (p : Equiv.Perm β) z => p.trans (g z)) 1) := by
  rw [foldl_trans_eq_reverse_prod, foldl_trans_eq_reverse_prod, foldl_trans_eq_reverse_prod,
    List.reverse_append, List.map_append, List.prod_append]
  simp only [mul_one]

lemma foldl_trans_eq_fsm_net {l n : ℕ} (a : Fin n → E' l) :
    ((List.finRange n).map a).foldl (fun (p : Equiv.Perm (X' l)) e => p.trans (tau l e)) 1 =
      FSM.net (tau l) a := by
  induction n with
  | zero => simp [FSM.net]
  | succ n ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil,
      foldl_trans_append]
    have hsnoc : a = Fin.snocEquiv (fun _ : Fin (n + 1) => E' l)
        (a (Fin.last n), fun i => a i.castSucc) := by
      funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snocEquiv_apply]
    conv_rhs => rw [hsnoc, FSM.snoc]
    rw [← ih (fun i => a i.castSucc), List.map_map]
    simp only [List.foldl_cons, List.foldl_nil]
    rfl

lemma fsm_net_rev {l n : ℕ} (a : Fin n → E' l) :
    FSM.net (tau l) (a ∘ Fin.rev) = (FSM.net (tau l) a)⁻¹ := by
  rw [← foldl_trans_eq_fsm_net, ← foldl_trans_eq_fsm_net,
    foldl_trans_eq_reverse_prod, foldl_trans_eq_reverse_prod]
  have hrev : ((List.finRange n).map (a ∘ Fin.rev)).reverse = (List.finRange n).map a := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < n := by simpa using h2
      simp only [List.getElem_reverse, List.getElem_map, List.getElem_finRange,
        List.length_map, List.length_finRange, Function.comp_apply, Fin.rev]
      congr 1; apply Fin.ext; dsimp; omega
  rw [hrev]
  have hinv (L : List (E' l)) :
      (L.map (tau l)).prod⁻¹ = (L.reverse.map (tau l)).prod := by
    induction L with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons,
        List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one, ih]
      simp [tau, FSM.tau]
  have h := hinv ((List.finRange n).map a).reverse
  simp only [List.reverse_reverse] at h
  exact h.symm

lemma ker_inv_eq (l : ℕ) (s : ℝ) (w : W l) :
    ker l s (w.1⁻¹, w.2) = ker l s w := by
  have h1 := ker_series (l := l) (fun u => if u = (w.1⁻¹, w.2) then 1 else 0) s
  have h2 := ker_series (l := l) (fun u => if u = w then 1 else 0) s
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1 h2
  rw [h1, h2]
  refine tsum_congr fun n => ?_
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl (E' l))) _ _ fun a => ?_
  have hrw : readWord (a ∘ Fin.rev) = ((readWord a).1⁻¹, (readWord a).2) := by
    refine Prod.ext (fsm_net_rev a) ?_
    ext e; simp only [readWord, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.rev, hi⟩, fun ⟨i, hi⟩ => ⟨i.rev, by simpa using hi⟩⟩
  change (if readWord a = (w.1⁻¹, w.2) then (1 : ℝ) else 0) =
    if readWord (a ∘ Fin.rev) = w then 1 else 0
  rw [hrw]
  have hiff : readWord a = (w.1⁻¹, w.2) ↔ ((readWord a).1⁻¹, (readWord a).2) = w := by
    constructor
    · intro h; rcases Prod.mk.inj h with ⟨ha, hb⟩; exact Prod.ext (by rw [show (readWord a).1 = w.1⁻¹ from ha, inv_inv]) hb
    · intro h; rcases Prod.mk.inj h with ⟨ha, hb⟩; exact Prod.ext (by rw [← show (readWord a).1⁻¹ = w.1 from ha, inv_inv]) hb
  exact if_congr hiff rfl rfl

lemma weight_inv_eq {l : ℕ} (b : ℝ) (σ : Equiv.Perm (X' l)) :
    FTOD.weight b σ⁻¹ = FTOD.weight b σ := by
  have hper (x : X' l) : Function.minimalPeriod (⇑(σ⁻¹)) x = Function.minimalPeriod (⇑σ) x := by
    have hiff (n : ℕ) : Function.IsPeriodicPt (⇑(σ⁻¹)) n x ↔ Function.IsPeriodicPt (⇑σ) n x := by
      have hp1 : (⇑(σ⁻¹))^[n] x = (σ⁻¹ ^ n) x := by simp only [Equiv.Perm.coe_pow]
      have hp2 : (⇑σ)^[n] x = (σ ^ n) x := by simp only [Equiv.Perm.coe_pow]
      change (⇑(σ⁻¹))^[n] x = x ↔ (⇑σ)^[n] x = x
      rw [hp1, hp2, inv_pow]
      exact ⟨fun h => by simpa using congrArg (σ ^ n) h.symm,
        fun h => by simpa using congrArg (σ⁻¹ ^ n) h.symm⟩
    exact le_antisymm
      (by
        by_cases hp : Function.minimalPeriod (⇑σ) x = 0
        · have : Function.minimalPeriod (⇑(σ⁻¹)) x = 0 := by
            by_contra hne
            obtain ⟨k, hk, hfix⟩ : x ∈ Function.periodicPts (⇑(σ⁻¹)) :=
              ⟨_, Nat.pos_of_ne_zero hne, Function.isPeriodicPt_minimalPeriod (⇑(σ⁻¹)) x⟩
            exact (Function.minimalPeriod_pos_of_mem_periodicPts ⟨k, hk, (hiff k).mp hfix⟩).ne' hp
          omega
        · exact Function.IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero hp)
            ((hiff _).mpr (Function.isPeriodicPt_minimalPeriod (⇑σ) x)))
      (by
        by_cases hp : Function.minimalPeriod (⇑(σ⁻¹)) x = 0
        · have : Function.minimalPeriod (⇑σ) x = 0 := by
            by_contra hne
            obtain ⟨k, hk, hfix⟩ : x ∈ Function.periodicPts (⇑σ) :=
              ⟨_, Nat.pos_of_ne_zero hne, Function.isPeriodicPt_minimalPeriod (⇑σ) x⟩
            exact (Function.minimalPeriod_pos_of_mem_periodicPts ⟨k, hk, (hiff k).mpr hfix⟩).ne' hp
          omega
        · exact Function.IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero hp)
            ((hiff _).mp (Function.isPeriodicPt_minimalPeriod (⇑(σ⁻¹)) x)))
  rw [FTOD.weight, FTOD.weight]
  exact Finset.prod_congr rfl fun x _ => by rw [hper x]

lemma eq_of_strictMono_comp {n : ℕ} {t : Fin n → ℝ} {σ τ : Equiv.Perm (Fin n)}
    (hσ : StrictMono (t ∘ σ)) (hτ : StrictMono (t ∘ τ)) : σ = τ := by
  have hord (i j : Fin n) : i < j ↔ σ.symm (τ i) < σ.symm (τ j) := by
    have h1 : t (τ i) < t (τ j) ↔ i < j := hτ.lt_iff_lt
    have h2 : t (τ i) < t (τ j) ↔ σ.symm (τ i) < σ.symm (τ j) := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        (hσ.lt_iff_lt (a := σ.symm (τ i)) (b := σ.symm (τ j)))
    exact h1.symm.trans h2
  have hmono : StrictMono (σ.symm * τ : Equiv.Perm (Fin n)) := fun i j h => (hord i j).mp h
  have hfix : ∀ k : Fin n, (σ.symm * τ) k = k := by
    intro k
    have hle : ∀ m : ℕ, (hm : m < n) → m ≤ ((σ.symm * τ) ⟨m, hm⟩).val := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have hlt : (σ.symm * τ) ⟨m, by omega⟩ < (σ.symm * τ) ⟨m + 1, hm⟩ :=
          hmono (by simp [Fin.lt_def])
        have := ih (by omega)
        change ((σ.symm * τ) ⟨m, by omega⟩).val < ((σ.symm * τ) ⟨m + 1, hm⟩).val at hlt
        omega
    have hge : ∀ m : ℕ, (hm : m < n) → ((σ.symm * τ) ⟨n - 1 - m, by omega⟩).val ≤ n - 1 - m := by
      intro m
      induction m with
      | zero => intro hm; have := ((σ.symm * τ) ⟨n - 1 - 0, by omega⟩).isLt; omega
      | succ m ih =>
        intro hm
        have hlt : (σ.symm * τ) ⟨n - 1 - (m + 1), by omega⟩ <
            (σ.symm * τ) ⟨n - 1 - m, by omega⟩ :=
          hmono (by simp [Fin.lt_def]; omega)
        have := ih (by omega)
        change ((σ.symm * τ) ⟨n - 1 - (m + 1), by omega⟩).val <
            ((σ.symm * τ) ⟨n - 1 - m, by omega⟩).val at hlt
        omega
    have h1 := hle k.val k.isLt
    have h2 := hge (n - 1 - k.val) (by omega)
    have h2' : ((σ.symm * τ) k).val ≤ k.val := by
      have hk : (⟨n - 1 - (n - 1 - k.val), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      rw [hk] at h2; omega
    exact Fin.ext (le_antisymm h2' h1)
  ext i
  have := hfix i
  simp only [Equiv.Perm.mul_apply] at this
  exact ((Equiv.symm_apply_eq σ).mp this).symm |> fun h => by
    exact congrArg Fin.val h

lemma exists_strictMono_perm {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (t ∘ σ) := by
  let L := (List.finRange n).mergeSort (fun i j => decide (t i ≤ t j))
  have hperm : List.Perm L (List.finRange n) := List.mergeSort_perm _ _
  have hlen : L.length = n := by rw [hperm.length_eq, List.length_finRange]
  have hpw : L.Pairwise (fun i j => t i ≤ t j) := by
    simpa using List.pairwise_mergeSort
      (le := fun i j : Fin n => decide (t i ≤ t j))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; exact le_trans h1 h2)
      (fun a b => by simp; exact le_total (t a) (t b)) (List.finRange n)
  let f : Fin n → Fin n := fun k => L[k.val]'(by omega)
  have hnd : L.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hf_inj : Function.Injective f := fun i j he =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp he)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, fun i j hij => ?_⟩
  have hle : t (f i) ≤ t (f j) := (List.pairwise_iff_getElem.mp hpw) i.val j.val
    (by omega) (by omega) hij
  have hne : f i ≠ f j := fun he => hij.ne (hf_inj he)
  exact lt_of_le_of_ne hle fun he => hne (ht he)

lemma perm'_clock_eq_fsm_net {l n : ℕ} (e : Fin n → E' l) (t : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (hmono : StrictMono (t ∘ σ)) :
    perm' (clock' e t) = FSM.net (tau l) (e ∘ σ) :=
  perm'_clock_eq_sort e t (fun i j he => by
    have h1 : t (σ (σ.symm i)) = t (σ (σ.symm j)) := by
      simpa only [Equiv.apply_symm_apply] using he
    have h2 : σ.symm i = σ.symm j := hmono.injective h1
    simpa only [Equiv.apply_symm_apply] using congrArg σ h2) σ hmono

lemma toW_clock_eq_readWord {l n : ℕ} (e : Fin n → E' l) (t : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (hmono : StrictMono (t ∘ σ)) :
    toW (clock' e t) = readWord (e ∘ σ) := by
  refine Prod.ext (perm'_clock_eq_fsm_net e t σ hmono) ?_
  ext a
  simp only [toW, clock', readWord, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.Nonempty, Finset.mem_image, Function.comp_apply]
  exact ⟨fun ⟨_, i, hi, _⟩ => ⟨σ.symm i, by simpa using hi⟩,
    fun ⟨i, hi⟩ => ⟨t (σ i), σ i, hi, rfl⟩⟩

def simplex (n : ℕ) (r : ℝ) (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  Set.Icc (0 : Fin n → ℝ) (fun _ => r) ∩ {t | StrictMono (t ∘ σ)}

lemma measurableSet_simplex (n : ℕ) (r : ℝ) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (simplex n r σ) := by
  refine measurableSet_Icc.inter ?_
  have heq : {t : Fin n → ℝ | StrictMono (t ∘ σ)} =
      ⋂ p : {p : Fin n × Fin n // p.1 < p.2}, {t | t (σ p.1.1) < t (σ p.1.2)} := by
    ext t; simp only [Set.mem_setOf_eq, Set.mem_iInter, StrictMono, Function.comp_apply,
      Subtype.forall, Prod.forall]
  rw [heq]
  exact MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

lemma pairwise_disjoint_simplex (n : ℕ) (r : ℝ) :
    Pairwise (fun σ τ : Equiv.Perm (Fin n) => Disjoint (simplex n r σ) (simplex n r τ)) := by
  intro σ τ hne; rw [Set.disjoint_left]; intro t ⟨_, hσ⟩ ⟨_, hτ⟩
  exact hne (eq_of_strictMono_comp hσ hτ)

lemma volume_union_simplex {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    ∑ σ : Equiv.Perm (Fin n), (volume (simplex n r σ)).toReal = r ^ n := by
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Equiv.Perm (Fin n))))
      fun σ τ => Disjoint (simplex n r σ) (simplex n r τ) :=
    fun σ _ τ _ hne => pairwise_disjoint_simplex n r hne
  have hvol_eq := measure_biUnion_finset (μ := (volume : Measure (Fin n → ℝ))) hdisj
    fun σ _ => measurableSet_simplex n r σ
  have hnull_diag : volume {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 :=
    measure_mono_null (fun _ ht => Or.inl ht) (volume_badTimes_zero n 1)
  have hsub1 : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), simplex n r σ) ⊆
      Set.Icc (0 : Fin n → ℝ) (fun _ => r) :=
    Set.iUnion₂_subset fun _ _ => Set.inter_subset_left
  have hsub2 : Set.Icc (0 : Fin n → ℝ) (fun _ => r) \
      {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} ⊆
      ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), simplex n r σ := by
    intro t ⟨ht, hnd⟩
    have hinj : Function.Injective t := fun i j he => by by_contra hij; exact hnd ⟨i, j, hij, he⟩
    obtain ⟨σ, hσ⟩ := exists_strictMono_perm hinj
    exact Set.mem_biUnion (Finset.mem_univ σ) ⟨ht, hσ⟩
  have hvol_box : volume (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), simplex n r σ) =
      volume (Set.Icc (0 : Fin n → ℝ) (fun _ => r)) :=
    le_antisymm (measure_mono hsub1) (by
      rw [← measure_diff_null hnull_diag (s := Set.Icc (0 : Fin n → ℝ) (fun _ => r))]
      exact measure_mono hsub2)
  have hfin (σ : Equiv.Perm (Fin n)) : volume (simplex n r σ) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by
      rw [Real.volume_Icc_pi]; exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)).ne
  rw [← ENNReal.toReal_sum fun σ _ => hfin σ, ← hvol_eq, hvol_box, Real.volume_Icc_pi]
  simp [hr]

lemma simplex_sum_eq {l n : ℕ} {r : ℝ} (hr : 0 ≤ r) (G : W l → ℝ) :
    ∑ e : Fin n → E' l, ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => r), G (toW (clock' e t)) =
    r ^ n * ∑ a : Fin n → E' l, G (readWord a) := by
  have hnull : volume {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 :=
    measure_mono_null (fun _ ht => Or.inl ht) (volume_badTimes_zero n 1)
  have hfin (σ : Equiv.Perm (Fin n)) : volume (simplex n r σ) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by
      rw [Real.volume_Icc_pi]; exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)).ne
  have heq_e (e : Fin n → E' l) :
      ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => r), G (toW (clock' e t)) =
      ∑ σ : Equiv.Perm (Fin n), G (readWord (e ∘ σ)) * (volume (simplex n r σ)).toReal := by
    let hU := ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), simplex n r σ
    have hae : Set.Icc (0 : Fin n → ℝ) (fun _ => r) =ᵐ[volume] hU := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · refine measure_mono_null (fun t ⟨ht, hn⟩ => ?_) hnull
        by_contra hnd
        have hinj : Function.Injective t := fun i j he => by by_contra hij; exact hnd ⟨i, j, hij, he⟩
        obtain ⟨σ, hσ⟩ := exists_strictMono_perm hinj
        exact hn (Set.mem_biUnion (Finset.mem_univ σ) ⟨ht, hσ⟩)
      · exact measure_mono_null (fun t ⟨ht, hn⟩ => False.elim (hn (by
          obtain ⟨_, _, hmem⟩ := Set.mem_iUnion₂.mp ht; exact hmem.1))) measure_empty
    rw [MeasureTheory.setIntegral_congr_set hae]
    have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Equiv.Perm (Fin n))))
        fun σ τ => Disjoint (simplex n r σ) (simplex n r τ) :=
      fun σ _ τ _ hne => pairwise_disjoint_simplex n r hne
    rw [MeasureTheory.integral_biUnion_finset Finset.univ
      (fun σ _ => measurableSet_simplex n r σ) hdisj fun σ _ =>
        (integrableOn_const (C := G (readWord (e ∘ σ))) (hfin σ)).congr_fun
          (fun t ⟨_, hm⟩ => congrArg G (toW_clock_eq_readWord e t σ hm).symm)
          (measurableSet_simplex n r σ)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_simplex n r σ)
      (fun t ⟨_, hm⟩ => congrArg G (toW_clock_eq_readWord e t σ hm)),
      MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, mul_comm]
  simp_rw [heq_e]; rw [Finset.sum_comm]
  have hreidx (σ : Equiv.Perm (Fin n)) :
      ∑ e : Fin n → E' l, G (readWord (e ∘ σ)) * (volume (simplex n r σ)).toReal =
      (volume (simplex n r σ)).toReal * ∑ a : Fin n → E' l, G (readWord a) := by
    rw [← Finset.sum_mul, mul_comm]; congr 1
    exact Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (E' l))) _ _ fun e =>
      congrArg (fun f => G (readWord f)) (funext fun i => by simp [Equiv.arrowCongr_apply])
  simp_rw [hreidx]; rw [← Finset.sum_mul, volume_union_simplex hr]

lemma sliceSum_eq_ker {l : ℕ} (c : ℝ) {r : ℝ} (hr : 0 ≤ r) (G : W l → ℝ) :
    ∑' n : ℕ, c ^ n / (n.factorial : ℝ) *
      ∑ e : Fin n → E' l, ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => r), G (toW (clock' e t)) =
    ∑ w : W l, ker l (c * r) w * G w := by
  rw [ker_series G (c * r)]; refine tsum_congr fun n => ?_
  rw [simplex_sum_eq hr G, mul_pow]; ring

private lemma perm'_winW_mul {l n : ℕ} (e : Fin n → E' l) (t : Fin n → ℝ)
    (s r : ℝ) (hinj : Function.Injective t) (hbd : ∀ i, 0 ≤ t i ∧ t i < s + r) :
    perm' (clock' e t) = perm' (winW s (s + r) (clock' e t)) * perm' (winW 0 s (clock' e t)) := by
  obtain ⟨σ, hσ⟩ := exists_strictMono_perm hinj
  let B : Finset (Fin n) := Finset.univ.filter fun i => t (σ i) < s
  have hBC : B.card ≤ n := (Finset.card_le_univ B).trans_eq (Fintype.card_fin n)
  have hpref : ∀ i j : Fin n, i ∈ B → j ∉ B → i < j := fun i j hi hj =>
    hσ.lt_iff_lt.mp (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 (by
      have := (Finset.mem_filter.not.mp hj); simpa using this))
  have hB_eq (i : Fin n) : i ∈ B ↔ i.val < B.card := by
    constructor
    · intro hi
      have hsub : (Finset.univ.filter fun k : Fin n => k ≤ i) ⊆ B := fun k hk => by
        by_contra hkn; exact not_lt_of_ge (Finset.mem_filter.mp hk).2 (hpref i k hi hkn)
      have hcard : (Finset.univ.filter fun k : Fin n => k ≤ i).card = i.val + 1 := by
        simpa using Finset.card_bij (fun k _ => k.val)
          (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2))
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := Finset.mem_range.mp hm; change m ≤ i.val; omega⟩, rfl⟩)
      have := Finset.card_le_card hsub; omega
    · intro hi; by_contra hni
      have hsub : B ⊆ Finset.univ.filter fun k : Fin n => k.val < i.val := fun k hk =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpref k i hk hni⟩
      have hcard : (Finset.univ.filter fun k : Fin n => k.val < i.val).card = i.val := by
        simpa using Finset.card_bij (fun k _ => k.val)
          (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      have := Finset.card_le_card hsub; omega
  let L := (List.finRange n).map fun i => e (σ i)
  have h1_eq : perm' (winW 0 s (clock' e t)) =
      (L.take B.card).foldl (fun (p : Equiv.Perm (X' l)) a => p.trans (tau l a)) 1 := by
    let e1 : Fin B.card → E' l := fun k => e (σ ⟨k.val, by omega⟩)
    let t1 : Fin B.card → ℝ := fun k => t (σ ⟨k.val, by omega⟩)
    have hcl : winW 0 s (clock' e t) = clock' e1 t1 := by
      funext a; ext u; simp only [winW, clock', Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, _, hus⟩
        have hlt : (σ.symm i).val < B.card :=
          (hB_eq _).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [Equiv.apply_symm_apply] using hus⟩)
        refine ⟨⟨(σ.symm i).val, hlt⟩, ?_, ?_⟩
        · dsimp [e1]; rw [Equiv.apply_symm_apply]; exact hi
        · dsimp [t1]; rw [Equiv.apply_symm_apply]
      · rintro ⟨k, hk, rfl⟩
        have hkB := (hB_eq (⟨k.val, by omega⟩ : Fin n)).mpr k.isLt
        exact ⟨⟨σ ⟨k.val, by omega⟩, hk, rfl⟩, (hbd _).1, (Finset.mem_filter.mp hkB).2⟩
    have hm1 : StrictMono (t1 ∘ Equiv.refl (Fin B.card)) := fun i j h =>
      hσ (show (⟨i.val, by omega⟩ : Fin n) < ⟨j.val, by omega⟩ from h)
    rw [hcl, perm'_clock_eq_fsm_net e1 t1 (Equiv.refl _) hm1, ← foldl_trans_eq_fsm_net]
    congr 1; apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, List.length_take, L]; exact (Nat.min_eq_left hBC).symm
    · intro i h1 h2; simp [L, e1, List.getElem_take, List.getElem_finRange]
  have h2_eq : perm' (winW s (s + r) (clock' e t)) =
      (L.drop B.card).foldl (fun (p : Equiv.Perm (X' l)) a => p.trans (tau l a)) 1 := by
    let e2 : Fin (n - B.card) → E' l := fun k => e (σ ⟨B.card + k.val, by omega⟩)
    let t2 : Fin (n - B.card) → ℝ := fun k => t (σ ⟨B.card + k.val, by omega⟩)
    have hcl : winW s (s + r) (clock' e t) = clock' e2 t2 := by
      funext a; ext u; simp only [winW, clock', Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hus, _⟩
        have hsi : σ.symm i ∉ B := fun h => by
          have := (Finset.mem_filter.mp h).2; simp only [Equiv.apply_symm_apply] at this; linarith
        have hge : B.card ≤ (σ.symm i).val := by by_contra hlt; push Not at hlt; exact hsi ((hB_eq _).mpr hlt)
        have hfin : (⟨B.card + ((σ.symm i).val - B.card), by omega⟩ : Fin n) = σ.symm i :=
          Fin.ext (by dsimp; omega)
        refine ⟨⟨(σ.symm i).val - B.card, by omega⟩, ?_, ?_⟩
        · dsimp [e2]; rw [hfin, Equiv.apply_symm_apply, hi]
        · dsimp [t2]; rw [hfin, Equiv.apply_symm_apply]
      · rintro ⟨k, hk, rfl⟩
        have hkC : (⟨B.card + k.val, by omega⟩ : Fin n) ∉ B := fun h => by
          have := (hB_eq _).mp h; dsimp at this; omega
        have hge : s ≤ t (σ ⟨B.card + k.val, by omega⟩) := by
          by_contra hlt; push Not at hlt; exact hkC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        exact ⟨⟨σ ⟨B.card + k.val, by omega⟩, hk, rfl⟩, hge, (hbd _).2⟩
    have hm2 : StrictMono (t2 ∘ Equiv.refl (Fin (n - B.card))) := fun i j h =>
      hσ (by change B.card + i.val < B.card + j.val; omega)
    rw [hcl, perm'_clock_eq_fsm_net e2 t2 (Equiv.refl _) hm2, ← foldl_trans_eq_fsm_net]
    congr 1; apply List.ext_getElem
    · simp [L]
    · intro i h1 h2; simp only [List.getElem_drop, List.getElem_map, List.getElem_finRange, L, e2]; rfl
  rw [perm'_clock_eq_fsm_net e t σ hσ, ← foldl_trans_eq_fsm_net, h1_eq, h2_eq]
  change L.foldl (fun (p : Equiv.Perm (X' l)) a => p.trans (tau l a)) 1 = _
  conv_lhs => rw [← List.take_append_drop B.card L]
  rw [foldl_trans_append]

private lemma toW_shift_eq_inj {l n : ℕ} (e : Fin n → E' l) (t : Fin n → ℝ)
    (hinj : Function.Injective t) (s : ℝ) :
    toW (fun a => (clock' e t a).image (· + s)) = toW (clock' e t) := by
  obtain ⟨σ, hσ⟩ := exists_strictMono_perm hinj
  have hσs : StrictMono ((fun i => t i + s) ∘ σ) := fun i j h => by
    have hij := hσ h; change t (σ i) < t (σ j) at hij; change t (σ i) + s < t (σ j) + s; linarith
  have hcl : (fun a => (clock' e t a).image (· + s)) = clock' e (fun i => t i + s) := by
    funext a; ext u; simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨t i, ⟨i, hi, rfl⟩, rfl⟩
  rw [hcl, toW_clock_eq_readWord e (fun i => t i + s) σ hσs, toW_clock_eq_readWord e t σ hσ]

private lemma winW_clock_eq_of_lt {l n : ℕ} (e : Fin n → E' l) (t : Fin n → ℝ)
    (s : ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i < s) : winW 0 s (clock' e t) = clock' e t := by
  funext a; ext u; simp only [winW, clock', Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun h => h.1, fun ⟨i, hi, he⟩ => ⟨⟨i, hi, he⟩, he ▸ ht i⟩⟩

private lemma clock'_union_shift {l n : ℕ} (e : Fin n → E' l) (t : Fin n → ℝ)
    (B : Finset (Fin n)) (eB : {j : Fin n // j ∈ B} ≃ Fin B.card)
    (eC : {j : Fin n // j ∉ B} ≃ Fin (n - B.card))
    (s r : ℝ) (hB : ∀ j ∈ B, 0 ≤ t j ∧ t j < s) (hC : ∀ j ∉ B, s ≤ t j ∧ t j < s + r) :
    let e1 : Fin B.card → E' l := fun k => e (eB.symm k).val
    let t1 : Fin B.card → ℝ := fun k => t (eB.symm k).val
    let e2 : Fin (n - B.card) → E' l := fun k => e (eC.symm k).val
    let t2 : Fin (n - B.card) → ℝ := fun k => t (eC.symm k).val - s
    winW 0 s (clock' e t) = clock' e1 t1 ∧
    winW s (s + r) (clock' e t) = (fun a => (clock' e2 t2 a).image (· + s)) := by
  intro e1 t1 e2 t2
  refine ⟨funext fun a => ?_, funext fun a => ?_⟩
  · ext u; simp only [winW, clock', Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, _, hus⟩
      have hiB : i ∈ B := by by_contra h; linarith [(hC i h).1]
      exact ⟨eB ⟨i, hiB⟩, by simp [e1, hi], by simp [t1]⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨(eB.symm k).val, hk, rfl⟩, hB _ (eB.symm k).property⟩
  · ext u; simp only [winW, clock', Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hus, _⟩
      have hiC : i ∉ B := fun h => by linarith [(hB i h).2]
      exact ⟨t i - s, ⟨eC ⟨i, hiC⟩, by simp [e2, hi], by simp [t2]⟩, by ring⟩
    · rintro ⟨v, ⟨k, hk, rfl⟩, rfl⟩
      have hkc := hC (eC.symm k).val (eC.symm k).property
      exact ⟨⟨(eC.symm k).val, hk, by dsimp [t2]; ring⟩, by dsimp [t2]; linarith, by dsimp [t2]; linarith⟩

private def splitCoordsEquiv {n : ℕ} (B : Finset (Fin n))
    (eB : {j : Fin n // j ∈ B} ≃ Fin B.card)
    (eC : {j : Fin n // j ∉ B} ≃ Fin (n - B.card)) :
    (Fin n → ℝ) ≃ᵐ (Fin B.card → ℝ) × (Fin (n - B.card) → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (fun j : Fin n => j ∈ B)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) eB).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eC))

private lemma splitCoordsEquiv_mp {n : ℕ} (B : Finset (Fin n))
    (eB : {j : Fin n // j ∈ B} ≃ Fin B.card)
    (eC : {j : Fin n // j ∉ B} ≃ Fin (n - B.card)) :
    MeasurePreserving (splitCoordsEquiv B eB eC)
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
      ((Measure.pi fun _ : Fin B.card => (volume : Measure ℝ)).prod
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
        (Set.univ.pi fun i : {j : Fin n // j ∉ B} => s i.val) := by
      ext ⟨a, b⟩; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, e1]
      constructor
      · intro h; exact ⟨fun i => by simpa [i.property] using h i.val,
          fun i => by simpa [i.property] using h i.val⟩
      · rintro ⟨h1, h2⟩ i; by_cases hi : i ∈ B
        · simpa [hi] using h1 ⟨i, hi⟩
        · simpa [hi] using h2 ⟨i, hi⟩
    rw [e1.symm.map_apply, hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    convert Fintype.prod_subtype_mul_prod_subtype (fun j : Fin n => j ∈ B) fun i => volume (s i)
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin B.card => ℝ) eB)
      (Measure.pi fun _ : {j : Fin n // j ∈ B} => (volume : Measure ℝ))
      (Measure.pi fun _ : Fin B.card => (volume : Measure ℝ)) := by
    refine ⟨(MeasurableEquiv.piCongrLeft (fun _ : Fin B.card => ℝ) eB).measurable,
      (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [(MeasurableEquiv.piCongrLeft (fun _ : Fin B.card => ℝ) eB).map_apply,
      MeasurableEquiv.coe_piCongrLeft eB, Equiv.piCongrLeft_preimage_univ_pi,
      Measure.pi_pi, eB.prod_comp (fun i => volume (s i))]
  have h3 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (n - B.card) => ℝ) eC)
      (Measure.pi fun _ : {j : Fin n // j ∉ B} => (volume : Measure ℝ))
      (Measure.pi fun _ : Fin (n - B.card) => (volume : Measure ℝ)) := by
    refine ⟨(MeasurableEquiv.piCongrLeft (fun _ : Fin (n - B.card) => ℝ) eC).measurable,
      (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [(MeasurableEquiv.piCongrLeft (fun _ : Fin (n - B.card) => ℝ) eC).map_apply,
      MeasurableEquiv.coe_piCongrLeft eC, Equiv.piCongrLeft_preimage_univ_pi,
      Measure.pi_pi, eC.prod_comp (fun i => volume (s i))]
  exact h1.trans (h2.prod h3)

private lemma shiftPi_mp (k : ℕ) (c : ℝ) :
    MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin k => MeasurableEquiv.addRight c)
      (Measure.pi fun _ : Fin k => (volume : Measure ℝ))
      (Measure.pi fun _ : Fin k => (volume : Measure ℝ)) := by
  let f := MeasurableEquiv.piCongrRight fun _ : Fin k => MeasurableEquiv.addRight c
  refine ⟨f.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  have hpre : f ⁻¹' Set.univ.pi s = Set.univ.pi fun i => (· + c) ⁻¹' s i := by
    ext t; simp only [Set.mem_preimage, Set.mem_univ_pi, f]; exact Iff.rfl
  rw [f.map_apply, hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => (measurePreserving_add_right volume c).measure_preimage_emb
    (MeasurableEquiv.addRight c).measurableEmbedding (s i)

private lemma ae_Icc_eq_pi_Ico (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Set.Icc (0 : Fin k → ℝ) (fun _ => r) =ᵐ[volume]
      Set.univ.pi fun _ : Fin k => Set.Ico (0 : ℝ) r := by
  have hnull : volume {t : Fin k → ℝ | ∃ i : Fin k, t i = r} = 0 := by
    have : {t : Fin k → ℝ | ∃ i : Fin k, t i = r} = ⋃ i : Fin k, {t | t i = r} := by ext t; simp
    rw [this]; exact measure_iUnion_null fun i => volume_hyperplane_zero i r
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · refine measure_mono_null (fun t ⟨ht, hn⟩ => ?_) hnull
    by_contra hne
    exact hn fun i _ => ⟨ht.1 i, lt_of_le_of_ne (ht.2 i) (fun he => hne ⟨i, he⟩)⟩
  · exact measure_mono_null (fun t ⟨ht, hn⟩ => False.elim (hn
      ⟨fun i => (ht i (Set.mem_univ i)).1, fun i => (ht i (Set.mem_univ i)).2.le⟩)) measure_empty

private lemma integrable_on_toW {l k : ℕ} (a : ℝ) (e : Fin k → E' l) (f : W l → ℝ) :
    IntegrableOn (fun t : Fin k → ℝ => f (toW (clock' e t)))
      (Set.Icc (0 : Fin k → ℝ) (fun _ => a)) := by
  have hnull : volume {t : Fin k → ℝ | ∃ i j : Fin k, i ≠ j ∧ t i = t j} = 0 :=
    measure_mono_null (fun _ ht => Or.inl ht) (volume_badTimes_zero k 1)
  let U := ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), simplex k a σ
  have hae : Set.Icc (0 : Fin k → ℝ) (fun _ => a) =ᵐ[volume] U := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · refine measure_mono_null (fun t ⟨ht, hn⟩ => ?_) hnull
      by_contra hnd
      have hinj : Function.Injective t := fun i j he => by by_contra hij; exact hnd ⟨i, j, hij, he⟩
      obtain ⟨σ, hσ⟩ := exists_strictMono_perm hinj
      exact hn (Set.mem_biUnion (Finset.mem_univ σ) ⟨ht, hσ⟩)
    · exact measure_mono_null (fun t ⟨ht, hn⟩ => False.elim (hn (by
        obtain ⟨_, _, hm⟩ := Set.mem_iUnion₂.mp ht; exact hm.1))) measure_empty
  rw [IntegrableOn, Measure.restrict_congr_set hae]
  refine integrableOn_finset_iUnion.mpr fun σ _ => ?_
  have hfs : volume (simplex k a σ) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by
      rw [Real.volume_Icc_pi]; exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)).ne
  exact (integrableOn_const (C := f (readWord (e ∘ σ))) hfs).congr_fun
    (fun t ⟨_, hm⟩ => congrArg f (toW_clock_eq_readWord e t σ hm).symm)
    (measurableSet_simplex k a σ)

/-- Two-interval splitting for Poisson clock sums with `s ≥ 0`, `r ≥ 0`. -/
lemma sliceSum_split {l : ℕ} (c : ℝ) (hc : 0 ≤ c) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    {M : ℝ} (hM : 0 ≤ M) (G : W' l → W l → ℝ)
    (hG_bd : ∀ w u, |G w u| ≤ M)
    (hG_meas : ∀ n (e : Fin n → E' l) (u : W l),
      AEStronglyMeasurable (fun t : Fin n → ℝ => G (clock' e t) u)
        (volume.restrict (Set.Icc (0 : Fin n → ℝ) (fun _ => s)))) :
    ∑' n : ℕ, c ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
      ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => s + r),
        G (winW 0 s (clock' e t)) (toW (winW s (s + r) (clock' e t))) =
    ∑ u : W l, ker l (c * r) u *
      (∑' n : ℕ, c ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
        ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => s), G (clock' e t) u) := by
  have hfin_box (k : ℕ) (a : ℝ) : volume (Set.Icc (0 : Fin k → ℝ) (fun _ => a)) ≠ ⊤ := by
    rw [Real.volume_Icc_pi]; exact (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top).ne
  have hint_G (k : ℕ) (e : Fin k → E' l) (u : W l) :
      IntegrableOn (fun t : Fin k → ℝ => G (clock' e t) u)
        (Set.Icc (0 : Fin k → ℝ) (fun _ => s)) :=
    Integrable.mono' (integrableOn_const (C := M) (hfin_box k s))
      (hG_meas k e u)
      (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hG_bd _ _)
  have hterm_n (n : ℕ) :
      c ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
        ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => s + r),
          G (winW 0 s (clock' e t)) (toW (winW s (s + r) (clock' e t))) =
      ∑ k ∈ Finset.range (n + 1),
        (c ^ k / (k.factorial : ℝ) * ∑ e1 : Fin k → E' l,
          ∫ t1 in Set.Icc (0 : Fin k → ℝ) (fun _ => s),
            (c ^ (n - k) / ((n - k).factorial : ℝ) * ∑ e2 : Fin (n - k) → E' l,
              ∫ t2 in Set.Icc (0 : Fin (n - k) → ℝ) (fun _ => r),
                G (clock' e1 t1) (toW (clock' e2 t2)))) := by
    let eSub (B : Finset (Fin n)) : {j : Fin n // j ∈ B} ≃ Fin B.card :=
      Fintype.equivFinOfCardEq (by simp)
    let eCmp (B : Finset (Fin n)) : {j : Fin n // j ∉ B} ≃ Fin (n - B.card) :=
      Fintype.equivFinOfCardEq (by simp [Finset.card_compl])
    let boxB (B : Finset (Fin n)) : Set (Fin n → ℝ) :=
      Set.univ.pi fun i => if i ∈ B then Set.Ico (0 : ℝ) s else Set.Ico s (s + r)
    have hmeas_box (B : Finset (Fin n)) : MeasurableSet (boxB B) :=
      MeasurableSet.univ_pi fun i => by by_cases hi : i ∈ B <;> simp [hi, measurableSet_Ico]
    have hdisj_box : Set.Pairwise (↑(Finset.univ : Finset (Finset (Fin n))))
        fun B1 B2 => Disjoint (boxB B1) (boxB B2) := by
      intro B1 _ B2 _ hne; rw [Set.disjoint_left]; intro t h1 h2; apply hne; ext i
      have hi1 := h1 i (Set.mem_univ i); have hi2 := h2 i (Set.mem_univ i)
      by_cases hb1 : i ∈ B1 <;> by_cases hb2 : i ∈ B2 <;> simp [hb1, hb2] at hi1 hi2 ⊢
      · linarith
      · linarith
    have hae_box : Set.Icc (0 : Fin n → ℝ) (fun _ => s + r) =ᵐ[volume]
        ⋃ B ∈ (Finset.univ : Finset (Finset (Fin n))), boxB B := by
      have hnull_end : volume {t : Fin n → ℝ | ∃ i : Fin n, t i = s + r} = 0 := by
        have : {t : Fin n → ℝ | ∃ i : Fin n, t i = s + r} = ⋃ i : Fin n, {t | t i = s + r} := by ext t; simp
        rw [this]; exact measure_iUnion_null fun i => volume_hyperplane_zero i (s + r)
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · refine measure_mono_null (fun t ⟨ht, hn⟩ => ?_) hnull_end
        by_contra hne
        let B : Finset (Fin n) := Finset.univ.filter fun i => t i < s
        apply hn; refine Set.mem_biUnion (Finset.mem_univ B) fun i _ => ?_
        by_cases hi : t i < s
        · have h0 : 0 ≤ t i := ht.1 i; simp [B, hi, h0]
        · push Not at hi
          have hlt : t i < s + r := lt_of_le_of_ne (ht.2 i) (fun he => hne ⟨i, he⟩)
          simp [B, not_lt.mpr hi, hi, hlt]
      · refine measure_mono_null (fun t ⟨ht, hn⟩ => False.elim (hn ?_)) measure_empty
        obtain ⟨B, _, hmem⟩ := Set.mem_iUnion₂.mp ht
        refine ⟨fun i => ?_, fun i => ?_⟩
        · have hi : t i ∈ if i ∈ B then Set.Ico 0 s else Set.Ico s (s + r) := hmem i (Set.mem_univ i)
          by_cases hB : i ∈ B
          · rw [ite_eq_left hB] at hi; exact hi.1
          · rw [ite_eq_right hB] at hi; change 0 ≤ t i; linarith [hi.1]
        · have hi : t i ∈ if i ∈ B then Set.Ico 0 s else Set.Ico s (s + r) := hmem i (Set.mem_univ i)
          by_cases hB : i ∈ B
          · rw [ite_eq_left hB] at hi; linarith [hi.2]
          · rw [ite_eq_right hB] at hi; linarith [hi.2]
    have hbox_both (e : Fin n → E' l) (B : Finset (Fin n)) :
        IntegrableOn (fun t : Fin n → ℝ =>
          G (winW 0 s (clock' e t)) (toW (winW s (s + r) (clock' e t)))) (boxB B) ∧
        ∫ t in boxB B, G (winW 0 s (clock' e t)) (toW (winW s (s + r) (clock' e t))) =
        ∫ t1 in Set.Icc (0 : Fin B.card → ℝ) (fun _ => s),
          ∫ t2 in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => r),
            G (clock' (fun k => e ((eSub B).symm k).val) t1)
              (toW (clock' (fun k => e ((eCmp B).symm k).val) t2)) := by
      let eB := eSub B; let eC := eCmp B
      let sh : (Fin B.card → ℝ) × (Fin (n - B.card) → ℝ) ≃ᵐ
          (Fin B.card → ℝ) × (Fin (n - B.card) → ℝ) :=
        (MeasurableEquiv.refl _).prodCongr
          (MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.addRight (-s))
      let ψ : (Fin n → ℝ) ≃ᵐ (Fin B.card → ℝ) × (Fin (n - B.card) → ℝ) :=
        (splitCoordsEquiv B eB eC).trans sh
      have hmp : MeasurePreserving ψ
          (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
          ((Measure.pi fun _ : Fin B.card => (volume : Measure ℝ)).prod
            (Measure.pi fun _ : Fin (n - B.card) => (volume : Measure ℝ))) :=
        ((MeasurePreserving.id _).prod (shiftPi_mp (n - B.card) (-s))).comp
          (splitCoordsEquiv_mp B eB eC)
      have hψ1 (t : Fin n → ℝ) (k : Fin B.card) : (ψ t).1 k = t (eB.symm k).val := by
        change (Equiv.piCongrLeft (fun _ => ℝ) eB (fun j : {j // j ∈ B} => t j.val)) k = _
        rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
      have hψ2 (t : Fin n → ℝ) (k : Fin (n - B.card)) : (ψ t).2 k = t (eC.symm k).val - s := by
        change (Equiv.piCongrLeft (fun _ => ℝ) eC (fun j : {j // j ∉ B} => t j.val)) k + (-s) = _
        rw [Equiv.piCongrLeft_apply_eq_cast]; change t (eC.symm k).val + (-s) = _; ring
      let R1 := Set.univ.pi fun _ : Fin B.card => Set.Ico (0 : ℝ) s
      let R2 := Set.univ.pi fun _ : Fin (n - B.card) => Set.Ico (0 : ℝ) r
      have hpre : ψ ⁻¹' (R1 ×ˢ R2) = boxB B := by
        ext t; simp only [Set.mem_preimage, Set.mem_prod, R1, R2, boxB, Set.mem_univ_pi]
        constructor
        · rintro ⟨h1, h2⟩ i
          by_cases hi : i ∈ B
          · simp only [hi, ite_true]
            have := h1 (eB ⟨i, hi⟩); rwa [hψ1, Equiv.symm_apply_apply] at this
          · simp only [hi, ite_false]
            have := h2 (eC ⟨i, hi⟩); rw [hψ2, Equiv.symm_apply_apply] at this
            exact ⟨by linarith [this.1], by linarith [this.2]⟩
        · intro h
          refine ⟨fun k => ?_, fun k => ?_⟩
          · rw [hψ1]; have := h (eB.symm k).val; simp only [(eB.symm k).property, ite_true] at this; exact this
          · rw [hψ2]; have := h (eC.symm k).val; simp only [(eC.symm k).property, ite_false] at this
            exact ⟨by linarith [this.1], by linarith [this.2]⟩
      let e1 : Fin B.card → E' l := fun k => e (eB.symm k).val
      let e2 : Fin (n - B.card) → E' l := fun k => e (eC.symm k).val
      have hprod_int : IntegrableOn
          (fun p : (Fin B.card → ℝ) × (Fin (n - B.card) → ℝ) =>
            G (clock' e1 p.1) (toW (clock' e2 p.2))) (R1 ×ˢ R2)
          ((Measure.pi fun _ : Fin B.card => (volume : Measure ℝ)).prod
            (Measure.pi fun _ : Fin (n - B.card) => (volume : Measure ℝ))) := by
        have hsum_eq : (fun p : (Fin B.card → ℝ) × (Fin (n - B.card) → ℝ) =>
              G (clock' e1 p.1) (toW (clock' e2 p.2))) =
            fun p => ∑ u : W l, G (clock' e1 p.1) u * (if toW (clock' e2 p.2) = u then 1 else 0) := by
          funext p; simp
        rw [hsum_eq]
        refine integrable_sum_finset Finset.univ _ fun u _ => ?_
        change Integrable _ (((Measure.pi fun _ : Fin B.card => (volume : Measure ℝ)).prod
          (Measure.pi fun _ : Fin (n - B.card) => (volume : Measure ℝ))).restrict (R1 ×ˢ R2))
        rw [← Measure.prod_restrict]
        have hi1 : IntegrableOn (fun t1 => G (clock' e1 t1) u) R1 := by
          unfold IntegrableOn; rw [← Measure.restrict_congr_set (ae_Icc_eq_pi_Ico B.card hs)]
          exact hint_G B.card e1 u
        have hi2 : IntegrableOn (fun t2 => if toW (clock' e2 t2) = u then (1 : ℝ) else 0) R2 := by
          unfold IntegrableOn; rw [← Measure.restrict_congr_set (ae_Icc_eq_pi_Ico (n - B.card) hr)]
          exact integrable_on_toW r e2 (fun v => if v = u then 1 else 0)
        let μ1 : Measure (Fin B.card → ℝ) := (Measure.pi fun _ : Fin B.card => (volume : Measure ℝ)).restrict R1
        let μ2 : Measure (Fin (n - B.card) → ℝ) := (Measure.pi fun _ : Fin (n - B.card) => (volume : Measure ℝ)).restrict R2
        have hfin1 : μ1 Set.univ ≠ ⊤ := by
          rw [Measure.restrict_apply_univ]
          change volume R1 ≠ ⊤
          rw [← measure_congr (ae_Icc_eq_pi_Ico B.card hs)]; exact hfin_box B.card s
        have hfin2 : μ2 Set.univ ≠ ⊤ := by
          rw [Measure.restrict_apply_univ]
          change volume R2 ≠ ⊤
          rw [← measure_congr (ae_Icc_eq_pi_Ico (n - B.card) hr)]; exact hfin_box (n - B.card) r
        have : IsFiniteMeasure μ1 := ⟨lt_top_iff_ne_top.mpr hfin1⟩
        have : IsFiniteMeasure μ2 := ⟨lt_top_iff_ne_top.mpr hfin2⟩
        have h1m : AEStronglyMeasurable (fun p : (Fin B.card → ℝ) × (Fin (n - B.card) → ℝ) =>
            G (clock' e1 p.1) u) (μ1.prod μ2) :=
          hi1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
        have h2m : AEStronglyMeasurable (fun p : (Fin B.card → ℝ) × (Fin (n - B.card) → ℝ) =>
            if toW (clock' e2 p.2) = u then (1 : ℝ) else 0) (μ1.prod μ2) :=
          hi2.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        exact Integrable.mono' (integrable_const (μ := μ1.prod μ2) M) (h1m.mul h2m)
          (Filter.Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_mul]
            have h2b : |if toW (clock' e2 p.2) = u then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
            calc |G (clock' e1 p.1) u| * |if toW (clock' e2 p.2) = u then (1 : ℝ) else 0|
                ≤ M * 1 := mul_le_mul (hG_bd _ _) h2b (abs_nonneg _) hM
              _ = M := mul_one M)
      have hnull_d : volume {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 :=
        measure_mono_null (fun _ ht => Or.inl ht) (volume_badTimes_zero n 1)
      have hae_fn : (fun t : Fin n → ℝ =>
            G (winW 0 s (clock' e t)) (toW (winW s (s + r) (clock' e t)))) =ᵐ[volume.restrict (boxB B)]
          fun t => G (clock' e1 (ψ t).1) (toW (clock' e2 (ψ t).2)) := by
        filter_upwards [ae_restrict_mem (hmeas_box B),
          ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull_d)] with t ht hnd
        have hinj : Function.Injective t := fun i j he => by by_contra hij; exact hnd ⟨i, j, hij, he⟩
        have hB : ∀ j ∈ B, 0 ≤ t j ∧ t j < s := fun j hj => by
          have := ht j (Set.mem_univ j); simp only [hj, ite_true] at this; exact this
        have hC : ∀ j ∉ B, s ≤ t j ∧ t j < s + r := fun j hj => by
          have := ht j (Set.mem_univ j); simp only [hj, ite_false] at this; exact this
        have hcl := clock'_union_shift e t B eB eC s r hB hC
        have hinj2 : Function.Injective (fun k : Fin (n - B.card) => t (eC.symm k).val - s) :=
          fun i j he => eC.symm.injective (Subtype.ext (hinj (by linarith)))
        rw [hcl.1, hcl.2, toW_shift_eq_inj e2 _ hinj2 s,
          show (ψ t).1 = fun k => t (eB.symm k).val from funext (hψ1 t),
          show (ψ t).2 = fun k => t (eC.symm k).val - s from funext (hψ2 t)]
      refine ⟨?_, ?_⟩
      · have hcomp := (hmp.restrict_preimage_emb ψ.measurableEmbedding (R1 ×ˢ R2)).integrable_comp_of_integrable hprod_int
        rw [hpre] at hcomp; exact hcomp.congr hae_fn.symm
      · rw [MeasureTheory.integral_congr_ae hae_fn]
        have hset := hmp.setIntegral_preimage_emb ψ.measurableEmbedding
          (fun p : (Fin B.card → ℝ) × (Fin (n - B.card) → ℝ) => G (clock' e1 p.1) (toW (clock' e2 p.2)))
          (R1 ×ˢ R2)
        rw [hpre] at hset
        change ∫ t in boxB B, G (clock' e1 (ψ t).1) (toW (clock' e2 (ψ t).2)) ∂
          (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) = _
        have hstep1 := MeasureTheory.setIntegral_prod _ hprod_int
        rw [hset, hstep1]
        change (∫ x in Set.univ.pi fun _ : Fin B.card => Set.Ico (0 : ℝ) s,
          ∫ y in Set.univ.pi fun _ : Fin (n - B.card) => Set.Ico (0 : ℝ) r,
            G (clock' e1 x) (toW (clock' e2 y))) = _
        rw [MeasureTheory.setIntegral_congr_set (ae_Icc_eq_pi_Ico B.card hs).symm]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun _ _ =>
          MeasureTheory.setIntegral_congr_set (ae_Icc_eq_pi_Ico (n - B.card) hr).symm
    have hsum_e : ∑ e : Fin n → E' l,
        ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => s + r),
          G (winW 0 s (clock' e t)) (toW (winW s (s + r) (clock' e t))) =
      ∑ B : Finset (Fin n),
        (∑ e1 : Fin B.card → E' l, ∫ t1 in Set.Icc (0 : Fin B.card → ℝ) (fun _ => s),
          ∑ e2 : Fin (n - B.card) → E' l, ∫ t2 in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => r),
            G (clock' e1 t1) (toW (clock' e2 t2))) := by
      have hstep (e : Fin n → E' l) :
          ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => s + r),
            G (winW 0 s (clock' e t)) (toW (winW s (s + r) (clock' e t))) =
          ∑ B : Finset (Fin n),
            ∫ t1 in Set.Icc (0 : Fin B.card → ℝ) (fun _ => s),
              ∫ t2 in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => r),
                G (clock' (fun k => e ((eSub B).symm k).val) t1)
                  (toW (clock' (fun k => e ((eCmp B).symm k).val) t2)) := by
        rw [MeasureTheory.setIntegral_congr_set hae_box,
          MeasureTheory.integral_biUnion_finset Finset.univ (fun B _ => hmeas_box B) hdisj_box
            (fun B _ => (hbox_both e B).1)]
        exact Finset.sum_congr rfl fun B _ => (hbox_both e B).2
      simp_rw [hstep]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      let eB := eSub B; let eC := eCmp B
      let eqE : (Fin n → E' l) ≃ (Fin B.card → E' l) × (Fin (n - B.card) → E' l) :=
        { toFun := fun e => (fun k => e (eB.symm k).val, fun k => e (eC.symm k).val)
          invFun := fun p i => if hi : i ∈ B then p.1 (eB ⟨i, hi⟩) else p.2 (eC ⟨i, hi⟩)
          left_inv := fun e => funext fun i => by
            by_cases hi : i ∈ B <;> simp [hi]
          right_inv := fun ⟨p1, p2⟩ => Prod.ext
            (funext fun k => by simp [(eB.symm k).property])
            (funext fun k => by simp [(eC.symm k).property]) }
      rw [← eqE.symm.sum_comp, Fintype.sum_prod_type]
      have he1 (p1 : Fin B.card → E' l) (p2 : Fin (n - B.card) → E' l) :
          (fun k => eqE.symm (p1, p2) (eB.symm k).val) = p1 := by
        funext k; change (eqE (eqE.symm (p1, p2))).1 k = p1 k; rw [eqE.apply_symm_apply]
      have he2 (p1 : Fin B.card → E' l) (p2 : Fin (n - B.card) → E' l) :
          (fun k => eqE.symm (p1, p2) (eC.symm k).val) = p2 := by
        funext k; change (eqE (eqE.symm (p1, p2))).2 k = p2 k; rw [eqE.apply_symm_apply]
      rw [Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => by
        rw [he1 e1 e2, he2 e1 e2]]
      refine Finset.sum_congr rfl fun e1 _ => (int_finset_sum Finset.univ _ fun e2 _ => ?_).symm
      have hsum_eq : (fun t1 => ∫ t2 in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => r),
            G (clock' e1 t1) (toW (clock' e2 t2))) =
          fun t1 => ∑ u : W l, G (clock' e1 t1) u *
            ∫ t2 in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => r),
              (if toW (clock' e2 t2) = u then (1 : ℝ) else 0) := by
        funext t1
        have hpt : (fun t2 => G (clock' e1 t1) (toW (clock' e2 t2))) =
            fun t2 => ∑ u : W l, G (clock' e1 t1) u * (if toW (clock' e2 t2) = u then 1 else 0) := by
          funext t2; simp
        rw [hpt, int_finset_sum Finset.univ _ fun u _ =>
          (integrable_on_toW r e2 (fun v => if v = u then 1 else 0)).const_mul _]
        exact Finset.sum_congr rfl fun _ _ => MeasureTheory.integral_const_mul _ _
      rw [hsum_eq]
      exact integrable_sum_finset Finset.univ _ fun u _ => (hint_G B.card e1 u).mul_const _
    rw [hsum_e]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Finset (Fin n)))) (t := Finset.range (n + 1))
      (g := fun B : Finset (Fin n) => B.card)
      (fun B _ => Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ B).trans_eq (Fintype.card_fin n))))
      (fun B : Finset (Fin n) =>
        ∑ e1 : Fin B.card → E' l, ∫ t1 in Set.Icc (0 : Fin B.card → ℝ) (fun _ => s),
          ∑ e2 : Fin (n - B.card) → E' l, ∫ t2 in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => r),
            G (clock' e1 t1) (toW (clock' e2 t2)))
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hconst : ∑ B ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun B => B.card = k),
        (∑ e1 : Fin B.card → E' l, ∫ t1 in Set.Icc (0 : Fin B.card → ℝ) (fun _ => s),
          ∑ e2 : Fin (n - B.card) → E' l, ∫ t2 in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => r),
            G (clock' e1 t1) (toW (clock' e2 t2))) =
        (Nat.choose n k : ℝ) *
        (∑ e1 : Fin k → E' l, ∫ t1 in Set.Icc (0 : Fin k → ℝ) (fun _ => s),
          ∑ e2 : Fin (n - k) → E' l, ∫ t2 in Set.Icc (0 : Fin (n - k) → ℝ) (fun _ => r),
            G (clock' e1 t1) (toW (clock' e2 t2))) := by
      have htermB : ∀ B ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun B => B.card = k),
          (∑ e1 : Fin B.card → E' l, ∫ t1 in Set.Icc (0 : Fin B.card → ℝ) (fun _ => s),
            ∑ e2 : Fin (n - B.card) → E' l, ∫ t2 in Set.Icc (0 : Fin (n - B.card) → ℝ) (fun _ => r),
              G (clock' e1 t1) (toW (clock' e2 t2))) =
          (∑ e1 : Fin k → E' l, ∫ t1 in Set.Icc (0 : Fin k → ℝ) (fun _ => s),
            ∑ e2 : Fin (n - k) → E' l, ∫ t2 in Set.Icc (0 : Fin (n - k) → ℝ) (fun _ => r),
              G (clock' e1 t1) (toW (clock' e2 t2))) := by
        intro B hB; have hBk : B.card = k := (Finset.mem_filter.mp hB).2; subst hBk; rfl
      rw [Finset.sum_congr rfl htermB, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have : ((Finset.univ : Finset (Finset (Fin n))).filter (fun B => B.card = k)) =
          (Finset.univ : Finset (Fin n)).powersetCard k := by ext B; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hconst]
    have hch : (Nat.choose n k : ℝ) * (c ^ n / (n.factorial : ℝ)) =
        (c ^ k / (k.factorial : ℝ)) * (c ^ (n - k) / ((n - k).factorial : ℝ)) := by
      have hf : (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
      have hnkf : ((n - k).factorial : ℝ) ≠ 0 := by positivity
      have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
      have hpow : c ^ n = c ^ k * c ^ (n - k) := by rw [← pow_add, show k + (n - k) = n by omega]
      rw [hpow]; field_simp [hkf, hnkf, hnf]; rw [← hf]; ring
    rw [← mul_assoc, mul_comm (c ^ n / (n.factorial : ℝ)), hch, mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun e1 _ => ?_
    rw [MeasureTheory.integral_const_mul]
  simp_rw [hterm_n]
  let A (u : W l) (k : ℕ) : ℝ := c ^ k / (k.factorial : ℝ) *
    ∑ e1 : Fin k → E' l, ∫ t1 in Set.Icc (0 : Fin k → ℝ) (fun _ => s), G (clock' e1 t1) u
  let B (u : W l) (m : ℕ) : ℝ := c ^ m / (m.factorial : ℝ) *
    ∑ e2 : Fin m → E' l, ∫ t2 in Set.Icc (0 : Fin m → ℝ) (fun _ => r),
      if toW (clock' e2 t2) = u then (1 : ℝ) else 0
  have hterm_eq (n : ℕ) :
      ∑ k ∈ Finset.range (n + 1),
        (c ^ k / (k.factorial : ℝ) * ∑ e1 : Fin k → E' l,
          ∫ t1 in Set.Icc (0 : Fin k → ℝ) (fun _ => s),
            (c ^ (n - k) / ((n - k).factorial : ℝ) * ∑ e2 : Fin (n - k) → E' l,
              ∫ t2 in Set.Icc (0 : Fin (n - k) → ℝ) (fun _ => r),
                G (clock' e1 t1) (toW (clock' e2 t2)))) =
      ∑ u : W l, ∑ k ∈ Finset.range (n + 1), A u k * B u (n - k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner (e1 : Fin k → E' l) :
        ∫ t1 in Set.Icc (0 : Fin k → ℝ) (fun _ => s),
          (c ^ (n - k) / ((n - k).factorial : ℝ) * ∑ e2 : Fin (n - k) → E' l,
            ∫ t2 in Set.Icc (0 : Fin (n - k) → ℝ) (fun _ => r),
              G (clock' e1 t1) (toW (clock' e2 t2))) =
        ∑ u : W l, (∫ t1 in Set.Icc (0 : Fin k → ℝ) (fun _ => s), G (clock' e1 t1) u) * B u (n - k) := by
      have hpt : (fun t1 : Fin k → ℝ =>
            c ^ (n - k) / ((n - k).factorial : ℝ) * ∑ e2 : Fin (n - k) → E' l,
              ∫ t2 in Set.Icc (0 : Fin (n - k) → ℝ) (fun _ => r),
                G (clock' e1 t1) (toW (clock' e2 t2))) =
          fun t1 => ∑ u : W l, G (clock' e1 t1) u * B u (n - k) := by
        funext t1
        have he2 (e2 : Fin (n - k) → E' l) :
            ∫ t2 in Set.Icc (0 : Fin (n - k) → ℝ) (fun _ => r),
              G (clock' e1 t1) (toW (clock' e2 t2)) =
            ∑ u : W l, G (clock' e1 t1) u *
              ∫ t2 in Set.Icc (0 : Fin (n - k) → ℝ) (fun _ => r),
                (if toW (clock' e2 t2) = u then (1 : ℝ) else 0) := by
          have : (fun t2 => G (clock' e1 t1) (toW (clock' e2 t2))) =
              fun t2 => ∑ u : W l, G (clock' e1 t1) u * (if toW (clock' e2 t2) = u then 1 else 0) := by
            funext t2; simp
          rw [this, int_finset_sum Finset.univ _ fun u _ =>
            (integrable_on_toW r e2 (fun v => if v = u then 1 else 0)).const_mul _]
          exact Finset.sum_congr rfl fun _ _ => MeasureTheory.integral_const_mul _ _
        simp_rw [he2]; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.mul_sum]; dsimp [B]; ring
      rw [hpt, int_finset_sum Finset.univ _ fun u _ => (hint_G k e1 u).mul_const _]
      exact Finset.sum_congr rfl fun _ _ => MeasureTheory.integral_mul_const _ _
    simp_rw [hinner]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul]; dsimp [A]; ring
  simp_rw [hterm_eq]
  have hsumA (u : W l) : Summable fun k => ‖A u k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (f := fun k => M * (c * (3 * (V' l : ℝ)) * s) ^ k / (k.factorial : ℝ)) (fun k => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c ^ k / (k.factorial : ℝ))]
      have hcard : (Fintype.card (Fin k → E' l) : ℝ) = (3 * (V' l : ℝ)) ^ k := by
        simp [E', V', mul_comm]
      have hle : |∑ e1 : Fin k → E' l,
          ∫ t1 in Set.Icc (0 : Fin k → ℝ) (fun _ => s), G (clock' e1 t1) u| ≤
          (3 * (V' l : ℝ)) ^ k * (M * s ^ k) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ e1 : Fin k → E' l,
              |∫ t1 in Set.Icc (0 : Fin k → ℝ) (fun _ => s), G (clock' e1 t1) u|
            ≤ ∑ _e1 : Fin k → E' l, M * s ^ k := Finset.sum_le_sum fun e1 _ => by
              refine (MeasureTheory.norm_integral_le_integral_norm
                (f := fun t1 : Fin k → ℝ => G (clock' e1 t1) u)).trans ?_
              refine (MeasureTheory.setIntegral_mono_on (hint_G k e1 u).norm
                (integrableOn_const (C := M) (hfin_box k s)) measurableSet_Icc fun _ _ => by
                  rw [Real.norm_eq_abs]; exact hG_bd _ _).trans_eq ?_
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
                Real.volume_Icc_pi]; simp [hs, mul_comm]
          _ = (3 * (V' l : ℝ)) ^ k * (M * s ^ k) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      calc c ^ k / (k.factorial : ℝ) * _
          ≤ c ^ k / (k.factorial : ℝ) * ((3 * (V' l : ℝ)) ^ k * (M * s ^ k)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = M * (c * (3 * (V' l : ℝ)) * s) ^ k / (k.factorial : ℝ) := by
            rw [mul_pow, mul_pow]; ring
    · simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (c * (3 * (V' l : ℝ)) * s)).mul_left M
  have hsumB (u : W l) : Summable fun m => ‖B u m‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (f := fun m => (c * (3 * (V' l : ℝ)) * r) ^ m / (m.factorial : ℝ)) (fun m => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c ^ m / (m.factorial : ℝ))]
      have hcard : (Fintype.card (Fin m → E' l) : ℝ) = (3 * (V' l : ℝ)) ^ m := by
        simp [E', V', mul_comm]
      have hle : |∑ e2 : Fin m → E' l,
          ∫ t2 in Set.Icc (0 : Fin m → ℝ) (fun _ => r),
            if toW (clock' e2 t2) = u then (1 : ℝ) else 0| ≤
          (3 * (V' l : ℝ)) ^ m * r ^ m := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ e2 : Fin m → E' l, _
            ≤ ∑ _e2 : Fin m → E' l, r ^ m := Finset.sum_le_sum fun e2 _ => by
              refine (MeasureTheory.norm_integral_le_integral_norm
                (f := fun t2 : Fin m → ℝ => if toW (clock' e2 t2) = u then (1 : ℝ) else 0)).trans ?_
              refine (MeasureTheory.setIntegral_mono_on
                (integrable_on_toW r e2 (fun v => if v = u then 1 else 0)).norm
                (integrableOn_const (C := (1 : ℝ)) (hfin_box m r)) measurableSet_Icc fun _ _ => by
                  rw [Real.norm_eq_abs]; split_ifs <;> norm_num).trans_eq ?_
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
                Real.volume_Icc_pi]; simp [hr]
          _ = (3 * (V' l : ℝ)) ^ m * r ^ m := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      calc c ^ m / (m.factorial : ℝ) * _
          ≤ c ^ m / (m.factorial : ℝ) * ((3 * (V' l : ℝ)) ^ m * r ^ m) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (c * (3 * (V' l : ℝ)) * r) ^ m / (m.factorial : ℝ) := by
            rw [mul_pow, mul_pow]; ring
    · exact Real.summable_pow_div_factorial (c * (3 * (V' l : ℝ)) * r)
  have hsum_conv (u : W l) : Summable fun n => ∑ k ∈ Finset.range (n + 1), A u k * B u (n - k) :=
    (hasSum_sum_range_mul_of_summable_norm (hsumA u) (hsumB u)).summable
  rw [tsum_finset_sum' Finset.univ _ fun u _ => hsum_conv u]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hsumA u) (hsumB u), mul_comm]
  congr 1
  have hbu := sliceSum_eq_ker c hr (fun v : W l => if v = u then (1 : ℝ) else 0)
  simpa only [B, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hbu

/-- Multi-slice Poisson clock decomposition over `M` equal subintervals. -/
lemma rawOn_slices_eq {l : ℕ} (c : ℝ) (hc : 0 ≤ c) (M : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (G : (Fin M → W l) → ℝ) :
    ∑' n : ℕ, c ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
      ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => (M : ℝ) * r),
        G (fun j => toW (winW ((j.val : ℝ) * r) (((j.val + 1 : ℕ) : ℝ) * r) (clock' e t))) =
    ∑ p : Fin M → W l, (∏ j : Fin M, ker l (c * r) (p j)) * G p := by
  induction M with
  | zero =>
    have h0 (n : ℕ) (hn : 0 < n) :
        ∑ e : Fin n → E' l, ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => (0 : ℝ)),
          G (fun j : Fin 0 => toW (winW ((j.val : ℝ) * r) (((j.val + 1 : ℕ) : ℝ) * r) (clock' e t))) = 0 := by
      refine Finset.sum_eq_zero fun _ _ => ?_
      have hvol : volume (Set.Icc (0 : Fin n → ℝ) (fun _ => (0 : ℝ))) = 0 := by
        rw [Real.volume_Icc_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp)
      rw [MeasureTheory.setIntegral_measure_zero _ hvol]
    rw [tsum_eq_single 0 fun n hn => by
      simp only [Nat.cast_zero, zero_mul]
      rw [h0 n (Nat.pos_of_ne_zero hn), mul_zero]]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.cast_zero, zero_mul]
    rw [Fintype.sum_unique, Fintype.sum_unique,
      show (fun t : Fin 0 → ℝ => G _) = fun _ => G Fin.elim0 from
        funext fun _ => congrArg G (Subsingleton.elim _ _),
      MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Icc_pi]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.toReal_one, one_mul]
    exact congrArg G (Subsingleton.elim _ _)
  | succ M ih =>
    let Mval : ℝ := Finset.univ.sup' ⟨fun _ => zeroW l, Finset.mem_univ _⟩
      (fun p : Fin (M + 1) → W l => |G p|)
    have hG_bd : ∀ p : Fin (M + 1) → W l, |G p| ≤ Mval := fun p =>
      Finset.le_sup' (f := fun p : Fin (M + 1) → W l => |G p|) (Finset.mem_univ p)
    have hMval : 0 ≤ Mval := (abs_nonneg _).trans (hG_bd (fun _ => zeroW l))
    let sliceM (w : W' l) : Fin M → W l := fun j =>
      toW (winW ((j.val : ℝ) * r) (((j.val + 1 : ℕ) : ℝ) * r) w)
    let H (w : W' l) (u : W l) : ℝ := G (Fin.snocEquiv (fun _ : Fin (M + 1) => W l) (u, sliceM w))
    have hslice_eq (w : W' l) (j : Fin M) :
        winW ((j.val : ℝ) * r) (((j.val + 1 : ℕ) : ℝ) * r) (winW 0 ((M : ℝ) * r) w) =
        winW ((j.val : ℝ) * r) (((j.val + 1 : ℕ) : ℝ) * r) w := by
      funext a; ext t; simp only [winW, Finset.mem_filter]
      have h1 : 0 ≤ (j.val : ℝ) * r := by positivity
      have h2 : ((j.val + 1 : ℕ) : ℝ) * r ≤ (M : ℝ) * r :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) hr
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith, by linarith⟩, h.2⟩⟩
    have hH_eq (w : W' l) :
        G (fun j : Fin (M + 1) => toW (winW ((j.val : ℝ) * r) (((j.val + 1 : ℕ) : ℝ) * r) w)) =
        H (winW 0 ((M : ℝ) * r) w) (toW (winW ((M : ℝ) * r) ((M : ℝ) * r + r) w)) := by
      dsimp only [H, sliceM]; congr 1; funext j
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snocEquiv_apply, Fin.snoc_last, Fin.val_last]; congr 2; push_cast; ring
      · intro i; simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.val_castSucc, hslice_eq]
    have hH_meas (n : ℕ) (e : Fin n → E' l) (u : W l) :
        AEStronglyMeasurable (fun t : Fin n → ℝ => H (clock' e t) u)
          (volume.restrict (Set.Icc (0 : Fin n → ℝ) (fun _ => (M : ℝ) * r))) := by
      let Key := (Fin n → Fin M → Bool) × (Fin n → Fin n → Bool)
      let mkKey (t : Fin n → ℝ) : Key :=
        (fun i j => decide ((j.val : ℝ) * r ≤ t i ∧ t i < ((j.val + 1 : ℕ) : ℝ) * r),
         fun i j => decide (t i < t j))
      let mkSlice (K : Key) (j : Fin M) : W l :=
        let B : Finset (Fin n) := Finset.univ.filter fun i => K.1 i j = true
        let eB : {i : Fin n // i ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (by simp)
        let ord : Finset (Equiv.Perm (Fin B.card)) := Finset.univ.filter fun σ =>
          ∀ a b : Fin B.card, a < b → K.2 (eB.symm (σ a)).val (eB.symm (σ b)).val = true
        let σ := if h : ord.Nonempty then h.choose else 1
        readWord (fun a : Fin B.card => e (eB.symm (σ a)).val)
      have hnull_d : volume {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 :=
        measure_mono_null (fun _ ht => Or.inl ht) (volume_badTimes_zero n 1)
      have hae_eq : (fun t : Fin n → ℝ => H (clock' e t) u) =ᵐ[
          volume.restrict (Set.Icc (0 : Fin n → ℝ) (fun _ => (M : ℝ) * r))]
          fun t => G (Fin.snocEquiv (fun _ : Fin (M + 1) => W l) (u, mkSlice (mkKey t))) := by
        filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull_d)] with t hnd
        have hinj : Function.Injective t := fun i j he => by by_contra hij; exact hnd ⟨i, j, hij, he⟩
        dsimp only [H, sliceM]
        suffices hs : (fun j : Fin M => toW (winW ((j.val : ℝ) * r) (((j.val + 1 : ℕ) : ℝ) * r) (clock' e t))) = mkSlice (mkKey t) by
          rw [hs]
        funext j; dsimp only [mkSlice]
        let B : Finset (Fin n) := Finset.univ.filter fun i => (mkKey t).1 i j = true
        let eB : {i : Fin n // i ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (by simp)
        let e1 : Fin B.card → E' l := fun k => e (eB.symm k).val
        let t1 : Fin B.card → ℝ := fun k => t (eB.symm k).val
        have hinj1 : Function.Injective t1 := fun a b he => eB.symm.injective (Subtype.ext (hinj he))
        obtain ⟨σ0, hσ0⟩ := exists_strictMono_perm hinj1
        have hne : (Finset.univ.filter fun σ : Equiv.Perm (Fin B.card) =>
            ∀ a b : Fin B.card, a < b → (mkKey t).2 (eB.symm (σ a)).val (eB.symm (σ b)).val = true).Nonempty :=
          ⟨σ0, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkKey, decide_eq_true_eq]
                  intro a b hab; exact hσ0 hab⟩
        have hσ_eq : hne.choose = σ0 := eq_of_strictMono_comp
          (fun a b hab => by simpa [mkKey, t1] using (Finset.mem_filter.mp hne.choose_spec).2 a b hab) hσ0
        have hcl : winW ((j.val : ℝ) * r) (((j.val + 1 : ℕ) : ℝ) * r) (clock' e t) = clock' e1 t1 := by
          funext a; ext v; simp only [winW, clock', Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨i, hi, rfl⟩, h1, h2⟩
            have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp only [mkKey, decide_eq_true_eq]; exact ⟨h1, by exact_mod_cast h2⟩⟩
            exact ⟨eB ⟨i, hiB⟩, by simp [e1, hi], by simp [t1]⟩
          · rintro ⟨k, hk, rfl⟩
            have hkp := (Finset.mem_filter.mp (eB.symm k).property).2
            simp only [mkKey, decide_eq_true_eq] at hkp
            exact ⟨⟨(eB.symm k).val, hk, rfl⟩, hkp⟩
        rw [hcl, toW_clock_eq_readWord e1 t1 σ0 hσ0]
        have hchoose : (if h : (Finset.univ.filter fun σ : Equiv.Perm (Fin B.card) =>
            ∀ a b : Fin B.card, a < b → (mkKey t).2 (eB.symm (σ a)).val (eB.symm (σ b)).val = true).Nonempty
            then h.choose else 1) = σ0 := by
          rw [dif_pos hne]; exact hσ_eq
        exact congrArg (fun σ : Equiv.Perm (Fin B.card) => readWord (e1 ∘ σ)) hchoose.symm
      have hmeas_key : Measurable mkKey := by
        refine Measurable.prodMk ?_ ?_
        · refine Measurable.of_eval (f := fun t : Fin n → ℝ => (mkKey t).1) fun i =>
            Measurable.of_eval fun j => ?_
          have hmi : Measurable (fun t : Fin n → ℝ => t i) := measurable_pi_apply i
          rw [show (fun t : Fin n → ℝ => (mkKey t).1 i j) =
              fun t => if (j.val : ℝ) * r ≤ t i ∧ t i < ((j.val + 1 : ℕ) : ℝ) * r then true else false by
            funext t; dsimp [mkKey]; by_cases h : (j.val : ℝ) * r ≤ t i ∧ t i < ((j.val + 1 : ℕ) : ℝ) * r <;> simp [h]]
          exact Measurable.ite
            ((measurableSet_le measurable_const hmi).inter (measurableSet_lt hmi measurable_const))
            measurable_const measurable_const
        · refine Measurable.of_eval (f := fun t : Fin n → ℝ => (mkKey t).2) fun i =>
            Measurable.of_eval fun j => ?_
          have hmi : Measurable (fun t : Fin n → ℝ => t i) := measurable_pi_apply i
          have hmj : Measurable (fun t : Fin n → ℝ => t j) := measurable_pi_apply j
          rw [show (fun t : Fin n → ℝ => (mkKey t).2 i j) =
              fun t => if t i < t j then true else false by
            funext t; dsimp [mkKey]; by_cases h : t i < t j <;> simp [h]]
          exact Measurable.ite (measurableSet_lt hmi hmj)
            measurable_const measurable_const
      have hmeas_comp : Measurable fun t : Fin n → ℝ =>
          G (Fin.snocEquiv (fun _ : Fin (M + 1) => W l) (u, mkSlice (mkKey t))) := by
        have hstep (K : Key) : MeasurableSet (mkKey ⁻¹' {K}) := by
          have : mkKey ⁻¹' {K} =
              (⋂ i : Fin n, ⋂ j : Fin M, {t | (mkKey t).1 i j = K.1 i j}) ∩
              (⋂ i : Fin n, ⋂ j : Fin n, {t | (mkKey t).2 i j = K.2 i j}) := by
            ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
              Set.mem_iInter, Set.mem_setOf_eq]
            exact ⟨fun h => ⟨fun i j => by rw [h], fun i j => by rw [h]⟩,
              fun ⟨h1, h2⟩ => Prod.ext (funext fun i => funext (h1 i)) (funext fun i => funext (h2 i))⟩
          rw [this]
          refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter
            (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
          · exact measurableSet_eq_fun (Measurable.comp (measurable_pi_apply j)
              ((measurable_pi_apply i).comp hmeas_key.fst)) measurable_const
          · exact measurableSet_eq_fun (Measurable.comp (measurable_pi_apply j)
              ((measurable_pi_apply i).comp hmeas_key.snd)) measurable_const
        exact fun s _ => by
          have heq : (fun t => G (Fin.snocEquiv (fun _ => W l) (u, mkSlice (mkKey t)))) ⁻¹' s =
              ⋃ K ∈ (Finset.univ : Finset Key).filter
                (fun K => G (Fin.snocEquiv (fun _ => W l) (u, mkSlice K)) ∈ s), mkKey ⁻¹' {K} := by
            ext t; simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter,
              Finset.mem_univ, true_and, Set.mem_singleton_iff]
            exact ⟨fun h => ⟨mkKey t, h, rfl⟩, fun ⟨K, hK, he⟩ => he.symm ▸ hK⟩
          rw [heq]; exact Finset.measurableSet_biUnion _ fun K _ => hstep K
      exact hmeas_comp.aestronglyMeasurable.congr hae_eq.symm
    have hsp := sliceSum_split c hc (by positivity : 0 ≤ (M : ℝ) * r) hr hMval H
      (fun _ _ => hG_bd _) hH_meas
    rw [show ((M + 1 : ℕ) : ℝ) * r = (M : ℝ) * r + r by push_cast; ring]
    simp_rw [hH_eq]; rw [hsp]
    conv_rhs => rw [← (Fin.snocEquiv (fun _ : Fin (M + 1) => W l)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ih (fun p => G (Fin.snocEquiv (fun _ : Fin (M + 1) => W l) (u, p))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Fin.prod_univ_castSucc, Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]; ring

theorem raw'_slices_eq (l M : ℕ) (hM : 0 < M) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : (Fin M → W l) → ℝ) :
    raw' l a b (fun w => G (sliceW M w)) =
      ∑ p : Fin M → W l, (∏ j : Fin M, ker l (a / (2 * (M : ℝ))) (p j)) *
        FTOD.weight b (FTOD.Clock.joined fun j => (p (Fin.rev j)).1) * G p := by
  let r : ℝ := 1 / (M : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hMr : (M : ℝ) * r = 1 := by dsimp [r]; field_simp
  let G' (p : Fin M → W l) : ℝ :=
    FTOD.weight b (FTOD.Clock.joined fun j => (p (Fin.rev j)).1) * G p
  have hwin_eq (j : Fin M) :
      (j.val : ℝ) * r = (j.val : ℝ) / (M : ℝ) ∧
      ((j.val + 1 : ℕ) : ℝ) * r = ((j.val + 1 : ℕ) : ℝ) / (M : ℝ) := by
    dsimp [r]; constructor <;> ring
  have hperm_slices {n : ℕ} (e : Fin n → E' l) (t : Fin n → ℝ)
      (hinj : Function.Injective t) (hbd : ∀ i, 0 ≤ t i ∧ t i < 1) :
      perm' (clock' e t) = FTOD.Clock.joined fun j => (sliceW M (clock' e t) (Fin.rev j)).1 := by
    have haux (k : ℕ) (hk : k ≤ M) :
        perm' (winW 0 ((k : ℝ) * r) (clock' e t)) =
        ((List.finRange k).map fun i : Fin k =>
          (sliceW M (clock' e t) ⟨k - 1 - i.val, by omega⟩).1).prod := by
      induction k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, List.finRange_zero, List.map_nil, List.prod_nil]
        have he : winW 0 0 (clock' e t) = fun _ => ∅ := by
          funext a; ext u; simp only [winW, Finset.mem_filter, Finset.notMem_empty, iff_false]
          intro h; linarith [h.2.1, h.2.2]
        rw [he]
        have hempty : ((Finset.univ : Finset (E' l)).biUnion fun e : E' l => (∅ : Finset ℝ).image fun t => (e, t)) = ∅ := by
          ext x; simp
        have hempty : ((Finset.univ : Finset (E' l)).biUnion fun e : E' l => (∅ : Finset ℝ).image fun t => (e, t)) = ∅ := by
          ext x; simp
        change ((Finset.univ.biUnion fun e : E' l => (∅ : Finset ℝ).image fun t => (e, t)).toList.mergeSort
          (fun a b => decide (a.2 ≤ b.2))).foldl (fun (p : Equiv.Perm (X' l)) z => p.trans (Equiv.swap z.1.1 (tip' z.1))) 1 = 1
        rw [hempty, Finset.toList_empty, List.mergeSort_nil, List.foldl_nil]
      | succ k ihk =>
        let B : Finset (Fin n) := Finset.univ.filter fun i => t i < ((k + 1 : ℕ) : ℝ) * r
        let eB : {i : Fin n // i ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (by simp)
        let eC : {i : Fin n // i ∉ B} ≃ Fin (n - B.card) := Fintype.equivFinOfCardEq (by simp [Finset.card_compl])
        let e1 : Fin B.card → E' l := fun j => e (eB.symm j).val
        let t1 : Fin B.card → ℝ := fun j => t (eB.symm j).val
        have hcl_sub := (clock'_union_shift e t B eB eC (((k + 1 : ℕ) : ℝ) * r)
          (1 - ((k + 1 : ℕ) : ℝ) * r)
          (fun j hj => ⟨(hbd j).1, (Finset.mem_filter.mp hj).2⟩)
          (fun j hj => ⟨by have := (Finset.mem_filter.not.mp hj); simpa using this,
            by linarith [(hbd j).2]⟩)).1
        have hsp := perm'_winW_mul e1 t1 ((k : ℝ) * r) r
          (fun i j he => eB.symm.injective (Subtype.ext (hinj he)))
          (fun j => ⟨(hbd _).1, by
            have hlt := (Finset.mem_filter.mp (eB.symm j).property).2
            push_cast at hlt ⊢; linarith⟩)
        have hwin_sub : winW 0 ((k : ℝ) * r) (winW 0 (((k + 1 : ℕ) : ℝ) * r) (clock' e t)) =
            winW 0 ((k : ℝ) * r) (clock' e t) := by
          funext a; ext u; simp only [winW, Finset.mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, by push_cast; linarith [h.2.2]⟩, h.2⟩⟩
        have hwin_sub2 : winW ((k : ℝ) * r) ((k : ℝ) * r + r) (winW 0 (((k + 1 : ℕ) : ℝ) * r) (clock' e t)) =
            winW ((k : ℝ) * r) ((k : ℝ) * r + r) (clock' e t) := by
          funext a; ext u; simp only [winW, Finset.mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2.1, show 0 ≤ (k : ℝ) * r by positivity],
            by push_cast; linarith [h.2.2]⟩, h.2⟩⟩
        rw [← hcl_sub, show (k : ℝ) * r + r = ((k + 1 : ℕ) : ℝ) * r by push_cast; ring] at hsp
        rw [show (k : ℝ) * r + r = ((k + 1 : ℕ) : ℝ) * r by push_cast; ring] at hwin_sub2
        rw [hsp, hwin_sub2, hwin_sub, ihk (by omega), List.finRange_succ, List.map_cons, List.prod_cons]
        congr 1
        · dsimp [sliceW, toW]
          rw [show (k : ℝ) * r = (k : ℝ) / (M : ℝ) by dsimp [r]; ring,
              show ((k + 1 : ℕ) : ℝ) * r = ((k + 1 : ℕ) : ℝ) / (M : ℝ) by dsimp [r]; ring]
        · rw [List.map_map]
          have hlen_eq : ((List.finRange k).map fun i => (sliceW M (clock' e t) ⟨k - 1 - i.val, by omega⟩).1).length =
              ((List.finRange k).map ((fun i : Fin (k + 1) => (sliceW M (clock' e t) ⟨k + 1 - 1 - i.val, by omega⟩).1) ∘ Fin.succ)).length := by
            simp
          refine congrArg List.prod (List.ext_getElem hlen_eq fun i h1 h2 => ?_)
          simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, Fin.val_succ,
            Fin.val_cast]
          exact congrArg (fun j : Fin M => (sliceW M (clock' e t) j).1) (Fin.ext (by dsimp; omega))
    have hfull := haux M le_rfl
    rw [hMr, winW_clock_eq_of_lt e t 1 hbd] at hfull
    rw [hfull]; dsimp [FTOD.Clock.joined]
    have hlen_full : ((List.finRange M).map fun i => (sliceW M (clock' e t) ⟨M - 1 - i.val, by omega⟩).1).length =
        ((List.finRange M).map fun j => (sliceW M (clock' e t) j.rev).1).length := by simp
    refine congrArg List.prod (List.ext_getElem hlen_full fun i h1 h2 => ?_)
    simp only [List.getElem_map, List.getElem_finRange, Fin.rev]
    exact congrArg (fun j : Fin M => (sliceW M (clock' e t) j).1) (Fin.ext (by dsimp; omega))
  have hraw : raw' l a b (fun w => G (sliceW M w)) =
      ∑' n : ℕ, (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
        ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => (M : ℝ) * r),
          G' (fun j => toW (winW ((j.val : ℝ) * r) (((j.val + 1 : ℕ) : ℝ) * r) (clock' e t))) := by
    rw [raw']; simp_rw [hMr]
    refine tsum_congr fun n => congrArg ((a / 2) ^ n / (n.factorial : ℝ) * ·)
      (Finset.sum_congr rfl fun e _ => MeasureTheory.integral_congr_ae ?_)
    have hnull_d : volume {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 :=
      measure_mono_null (fun _ ht => Or.inl ht) (volume_badTimes_zero n 1)
    have hnull_e : volume {t : Fin n → ℝ | ∃ i : Fin n, t i = 1} = 0 := by
      have : {t : Fin n → ℝ | ∃ i : Fin n, t i = 1} = ⋃ i : Fin n, {t | t i = 1} := by ext t; simp
      rw [this]; exact measure_iUnion_null fun i => volume_hyperplane_zero i 1
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull_d),
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull_e)] with t ht hnd hne
    have hinj : Function.Injective t := fun i j he => by by_contra hij; exact hnd ⟨i, j, hij, he⟩
    have hbd : ∀ i, 0 ≤ t i ∧ t i < 1 := fun i =>
      ⟨ht.1 i, lt_of_le_of_ne (ht.2 i) (fun he => hne ⟨i, he⟩)⟩
    have hslice_eq : (fun j : Fin M => toW (winW ((j.val : ℝ) * r) (((j.val + 1 : ℕ) : ℝ) * r) (clock' e t))) =
        sliceW M (clock' e t) := by
      funext j; dsimp [sliceW]; rw [(hwin_eq j).1, (hwin_eq j).2]
    rw [hslice_eq, wt'_eq_weight, hperm_slices e t hinj hbd]
  rw [hraw, rawOn_slices_eq (a / 2) (by linarith) M hr.le G']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show a / 2 * r = a / (2 * (M : ℝ)) by dsimp [r]; ring]; dsimp [G']; ring

theorem raw'_slices_eq_net (l M : ℕ) (hM : 0 < M) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : (Fin M → W l) → ℝ) :
    raw' l a b (fun w => G (sliceW M w)) =
      ∑ p : Fin M → W l, (∏ j : Fin M, ker l (a / (2 * (M : ℝ))) (p j)) *
        FTOD.weight b (FTOD.Clock.joined fun j => (p j).1) *
        G (fun j => p (Fin.rev j)) := by
  rw [raw'_slices_eq l M hM ha b G]
  let revE : (Fin M → W l) ≃ (Fin M → W l) :=
    Equiv.arrowCongr Fin.revPerm (Equiv.refl (W l))
  refine (Fintype.sum_equiv revE _ _ fun p => ?_).symm
  have hprod : (∏ j : Fin M, ker l (a / (2 * (M : ℝ))) (revE p j)) =
      ∏ j : Fin M, ker l (a / (2 * (M : ℝ))) (p j) := by
    rw [← Equiv.prod_comp Fin.revPerm (fun j => ker l (a / (2 * (M : ℝ))) (p j))]
    rfl
  have hjoin : (fun j => (revE p (Fin.rev j)).1) = fun j => (p j).1 := by
    funext j; change (p (Fin.rev (Fin.rev j))).1 = (p j).1; rw [Fin.rev_rev]
  rw [hprod, hjoin]; rfl

def missClockW {l D : ℕ} (U : Fin D → Finset EI') (x : X' l) (w : W' l) : ℝ :=
  if ∀ j : Fin D, ∀ e ∈ U j, FCCC.DSP.shiftEdge x e ∉ (sliceW D w j).2 then 1 else 0

/-- Identification of `raw' l β 0 (missClockW U x)` with `FTOD.FLC.law β` and `FCCC.DSP.missBits`. -/
theorem raw'_missBits_eq {l D K : ℕ} (hK : 0 < K) (hD : 0 < D)
    (U : Fin D → Finset EI') (x : X' l) (β : ℝ) (hβ : 0 ≤ β) :
    raw' l β 0 (missClockW U x) =
      ∑ p : FTOD.FixedClock.Path l (K * D - 1),
        FTOD.FLC.law β p * FTOD.weight 0 (FTOD.FixedClock.net p) *
          FCCC.DSP.missBits hK hD (fun r => U (Fin.rev r)) x (FTOD.FLC.mask p) := by
  have hKD : 0 < K * D := Nat.mul_pos hK hD
  have hlen : K * D - 1 + 1 = K * D := Nat.sub_add_cancel hKD
  let G (q : Fin (K * D) → W l) : ℝ :=
    if ∀ i : Fin (K * D), ∀ e ∈ U ⟨i.val / K, Nat.div_lt_of_lt_mul (by omega)⟩,
      FCCC.DSP.shiftEdge x e ∉ (q i).2
    then 1 else 0
  have hG_eq (w : W' l) : missClockW U x w = G (sliceW (K * D) w) := by
    dsimp [missClockW, G]
    have hiff : (∀ j : Fin D, ∀ e ∈ U j, FCCC.DSP.shiftEdge x e ∉ (sliceW D w j).2) ↔
        (∀ i : Fin (K * D), ∀ e ∈ U ⟨i.val / K, Nat.div_lt_of_lt_mul (by omega)⟩,
          FCCC.DSP.shiftEdge x e ∉ (sliceW (K * D) w i).2) := by
      constructor
      · intro h i e he hmem
        let j : Fin D := ⟨i.val / K, Nat.div_lt_of_lt_mul (by omega)⟩
        apply h j e he
        simp only [sliceW, toW, winW, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.Nonempty] at hmem ⊢
        obtain ⟨t, ht, ht1, ht2⟩ := hmem
        have hj1 : (j.val : ℝ) / (D : ℝ) ≤ (i.val : ℝ) / ((K * D : ℕ) : ℝ) := by
          have : (j.val : ℝ) * (K : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast Nat.div_mul_le_self i.val K
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith
        have hj2 : ((i.val + 1 : ℕ) : ℝ) / ((K * D : ℕ) : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) := by
          have hle : i.val + 1 ≤ (j.val + 1) * K := by
            have := Nat.lt_div_mul_add hK (a := i.val)
            have hjv : j.val = i.val / K := rfl
            rw [hjv, Nat.add_mul, one_mul]; omega
          have hleR : ((i.val + 1 : ℕ) : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) * (K : ℝ) := by exact_mod_cast hle
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc ((i.val + 1 : ℕ) : ℝ) * (D : ℝ)
              ≤ (((j.val + 1 : ℕ) : ℝ) * (K : ℝ)) * (D : ℝ) := mul_le_mul_of_nonneg_right hleR (Nat.cast_nonneg D)
            _ = ((j.val + 1 : ℕ) : ℝ) * ((K * D : ℕ) : ℝ) := by push_cast; ring
        exact ⟨t, ht, le_trans hj1 ht1, lt_of_lt_of_le ht2 hj2⟩
      · intro h j e he hmem
        simp only [sliceW, toW, winW, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.Nonempty] at hmem
        obtain ⟨t, ht, ht1, ht2⟩ := hmem
        have hDp : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
        have hKDp : (0 : ℝ) < ((K * D : ℕ) : ℝ) := Nat.cast_pos.mpr hKD
        have ht0 : 0 ≤ t := le_trans (div_nonneg (Nat.cast_nonneg j.val) hDp.le) ht1
        have hfl : ⌊t * ((K * D : ℕ) : ℝ)⌋₊ < K * D := by
          have hj2 : ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ 1 := by
            rw [div_le_one hDp]; exact_mod_cast j.isLt
          have htlt : t < 1 := lt_of_lt_of_le ht2 hj2
          exact (Nat.floor_lt (mul_nonneg ht0 hKDp.le)).mpr (by nlinarith)
        let i : Fin (K * D) := ⟨⌊t * ((K * D : ℕ) : ℝ)⌋₊, hfl⟩
        have hi1 : (i.val : ℝ) / ((K * D : ℕ) : ℝ) ≤ t := by
          rw [div_le_iff₀ hKDp]; exact Nat.floor_le (mul_nonneg ht0 hKDp.le)
        have hi2 : t < ((i.val + 1 : ℕ) : ℝ) / ((K * D : ℕ) : ℝ) := by
          rw [lt_div_iff₀ hKDp]
          simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t * ((K * D : ℕ) : ℝ))
        have hdiv : i.val / K = j.val := by
          have hlo : j.val * K ≤ i.val := Nat.le_floor (by
            calc ((j.val * K : ℕ) : ℝ) = (j.val : ℝ) * (K : ℝ) := by push_cast; ring
              _ = ((j.val : ℝ) / (D : ℝ)) * ((K * D : ℕ) : ℝ) := by push_cast; field_simp [hDp.ne']
              _ ≤ t * ((K * D : ℕ) : ℝ) := mul_le_mul_of_nonneg_right ht1 hKDp.le)
          have hhi : i.val < (j.val + 1) * K := (Nat.floor_lt (mul_nonneg ht0 hKDp.le)).mpr (by
            calc t * ((K * D : ℕ) : ℝ)
                < (((j.val + 1 : ℕ) : ℝ) / (D : ℝ)) * ((K * D : ℕ) : ℝ) :=
                  mul_lt_mul_of_pos_right ht2 hKDp
              _ = (((j.val + 1) * K : ℕ) : ℝ) := by push_cast; field_simp [hDp.ne'])
          have hhi' : i.val < K * (j.val + 1) :=
            calc i.val < (j.val + 1) * K := hhi
              _ = K * (j.val + 1) := mul_comm _ _
          have h1 : j.val ≤ i.val / K := (Nat.le_div_iff_mul_le hK).mpr hlo
          have h2 : i.val / K < j.val + 1 := Nat.div_lt_of_lt_mul hhi'
          omega
        refine h i e (by rw [show (⟨i.val / K, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin D) = j from Fin.ext hdiv]; exact he) ?_
        simp only [sliceW, toW, winW, Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty]
        exact ⟨t, ht, hi1, hi2⟩
    by_cases hp : ∀ j : Fin D, ∀ e ∈ U j, FCCC.DSP.shiftEdge x e ∉ (sliceW D w j).2
    · rw [if_pos hp, if_pos (hiff.mp hp)]
    · rw [if_neg hp, if_neg (hiff.not.mp hp)]
  rw [show missClockW U x = fun w => G (sliceW (K * D) w) from funext hG_eq,
    raw'_slices_eq_net l (K * D) hKD hβ 0 G]
  let eIdx : FTOD.FixedClock.T (K * D - 1) ≃ Fin (K * D) := finCongr hlen
  refine Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => W l) eIdx.symm) _ _ fun q => ?_
  have hdt : β / (2 * ((K * D : ℕ) : ℝ)) = FTOD.FLC.dt β (K * D - 1) := by
    dsimp [FTOD.FLC.dt]
    rw [show ((K * D - 1 : ℕ) : ℝ) + 1 = ((K * D : ℕ) : ℝ) by exact_mod_cast hlen]; ring
  have hlaw : (∏ j : Fin (K * D), ker l (β / (2 * ((K * D : ℕ) : ℝ))) (q j)) =
      FTOD.FLC.law β (Equiv.piCongrLeft (fun _ => W l) eIdx.symm q) := by
    rw [hdt]; dsimp [FTOD.FLC.law]; rw [← eIdx.prod_comp]
    refine Finset.prod_congr rfl fun i _ => by simp [Equiv.piCongrLeft_apply_eq_cast]
  have hnet : FTOD.Clock.joined (fun j => (q j).1) =
      FTOD.FixedClock.net (Equiv.piCongrLeft (fun _ => W l) eIdx.symm q) := by
    dsimp [FTOD.FixedClock.net, FTOD.Clock.joined]; congr 1; apply List.ext_getElem
    · simp [hlen]
    · intro i _ _; simp [List.getElem_finRange, Equiv.piCongrLeft_apply_eq_cast, eIdx]
  rw [hlaw, hnet]; congr 1; dsimp [G, FCCC.DSP.missBits, FTOD.FLC.mask]
  have hrev_div (m : ℕ) (hm : m < K * D) : (K * D - (m + 1)) / K = D - 1 - m / K := by
    have hd : K * (m / K) + Nat.mod m K = m := Nat.div_add_mod m K
    have hrm : Nat.mod m K < K := Nat.mod_lt m hK
    have hqlt : m / K < D := Nat.div_lt_of_lt_mul hm
    have hsum : K * (D - 1 - m / K) + (K - 1 - Nat.mod m K) + (m + 1) = K * D := by
      have h1 : K * (D - 1 - m / K) + K * (m / K) + K = K * D := by
        rw [← mul_add, show D - 1 - m / K + m / K = D - 1 by omega, ← mul_add_one,
          show D - 1 + 1 = D by omega]
      omega
    have hsub : K * D - (m + 1) = K * (D - 1 - m / K) + (K - 1 - Nat.mod m K) := by omega
    rw [hsub, Nat.mul_add_div hK, Nat.div_eq_of_lt (show K - 1 - Nat.mod m K < K by omega), add_zero]
  have hiff : (∀ i : Fin (K * D), ∀ e ∈ U ⟨i.val / K, Nat.div_lt_of_lt_mul i.isLt⟩,
        FCCC.DSP.shiftEdge x e ∉ (q i.rev).2) ↔
      (∀ j : FTOD.FixedClock.T (K * D - 1),
        ∀ e ∈ U (Fin.rev ⟨j.val / K, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt hlen)⟩),
          decide (FCCC.DSP.shiftEdge x e ∈ (Equiv.piCongrLeft (fun _ => W l) eIdx.symm q j).2) = false) := by
    constructor
    · intro h j e he
      simp only [decide_eq_false_iff_not]
      have hj : j.val < K * D := lt_of_lt_of_eq j.isLt hlen
      have hi : (eIdx j).rev.val / K = (Fin.rev ⟨j.val / K, Nat.div_lt_of_lt_mul hj⟩).val := by
        change (K * D - (j.val + 1)) / K = D - (j.val / K + 1)
        rw [hrev_div j.val hj]; omega
      have hhe : e ∈ U ⟨(eIdx j).rev.val / K, Nat.div_lt_of_lt_mul (eIdx j).rev.isLt⟩ := by
        rwa [show (⟨(eIdx j).rev.val / K, Nat.div_lt_of_lt_mul (eIdx j).rev.isLt⟩ : Fin D) =
          Fin.rev ⟨j.val / K, Nat.div_lt_of_lt_mul hj⟩ from Fin.ext hi]
      have hq := h (eIdx j).rev e hhe
      rw [Fin.rev_rev] at hq
      simpa only [Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm] using hq
    · intro h i e he
      let j : FTOD.FixedClock.T (K * D - 1) := eIdx.symm i.rev
      have hdiv : (Fin.rev ⟨j.val / K, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt hlen)⟩).val = i.val / K := by
        have h1 : j.val / K = D - 1 - i.val / K := hrev_div i.val i.isLt
        have hqlt : i.val / K < D := Nat.div_lt_of_lt_mul i.isLt
        change D - (j.val / K + 1) = i.val / K
        rw [h1]
        have hstep : D - 1 - i.val / K + 1 + i.val / K = D := by
          have := Nat.sub_add_cancel (show i.val / K ≤ D - 1 by exact Nat.le_sub_one_of_lt hqlt)
          have := Nat.sub_add_cancel (show 1 ≤ D by exact hD)
          omega
        exact Nat.sub_eq_of_eq_add (by omega : D = i.val / K + (D - 1 - i.val / K + 1))
      have hhe : e ∈ U (Fin.rev ⟨j.val / K, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt hlen)⟩) := by
        rwa [show Fin.rev ⟨j.val / K, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt hlen)⟩ =
          ⟨i.val / K, Nat.div_lt_of_lt_mul i.isLt⟩ from Fin.ext hdiv]
      have hq := h j e hhe
      simp only [decide_eq_false_iff_not, Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm] at hq
      change FCCC.DSP.shiftEdge x e ∉ (q (eIdx (eIdx.symm i.rev))).2 at hq
      rwa [Equiv.apply_symm_apply] at hq
  by_cases hp : ∀ i : Fin (K * D), ∀ e ∈ U ⟨i.val / K, Nat.div_lt_of_lt_mul i.isLt⟩,
      FCCC.DSP.shiftEdge x e ∉ (q i.rev).2
  · rw [ite_eq_left hp]
    symm; exact ite_eq_left (hiff.mp hp)
  · rw [ite_eq_right hp]
    symm; exact ite_eq_right (fun h => hp (hiff.mpr h))

/-- Matrix-exponential trace formula for `raw' l β 0 (missClockW U 0)`. -/
theorem raw'_missProd_trace {l D : ℕ} (hD : 0 < D) (U : Fin D → Finset EI')
    (β : ℝ) (hβ : 0 < β) :
    let dt : ℝ := 1 / (D : ℝ)
    let HB := fun j : Fin D => (β / 2) • ∑ e ∈ (U (Fin.rev j)).image (FCCC.DSP.shiftEdge 0),
      FSM.T (tau l e)
    raw' l β 0 (missClockW U 0) =
      Matrix.trace (((List.finRange D).map fun j => NormedSpace.exp (dt • (FTOD.spinH l β - HB j))).prod) := by
  intro dt HB
  let s : ℝ := β / (2 * (D : ℝ))
  let B (j : Fin D) : Finset (E' l) := (U (Fin.rev j)).image (FCCC.DSP.shiftEdge 0)
  let C (j : Fin D) : Finset (E' l) := Finset.univ.filter fun e : E' l => e ∉ B j
  have hsingle (j : Fin D) :
      ∑ w : W l, (if Disjoint w.2 (B j) then ker l s w else 0) • FSM.T w.1 =
      NormedSpace.exp (dt • (FTOD.spinH l β - HB j)) := by
    have hs : s = dt * (β / 2) := by dsimp [s, dt]; ring
    have hmat_eq : dt • (FTOD.spinH l β - HB j) = s • ∑ e ∈ C j, FSM.T (tau l e) := by
      have hsplit : (∑ e ∈ B j, FSM.T (tau l e)) + ∑ e ∈ C j, FSM.T (tau l e) =
          ∑ e : E' l, FSM.T (tau l e) := by
        simpa [C, Finset.filter_mem_eq_inter] using
          Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : E' l => e ∈ B j)
            (fun e : E' l => FSM.T (tau l e))
      have hsub := (eq_sub_of_add_eq' hsplit).symm
      rw [hs, mul_smul]; congr 1
      change (β / 2) • (∑ e : E' l, FSM.T (tau l e)) - (β / 2) • (∑ e ∈ B j, FSM.T (tau l e)) = _
      rw [← smul_sub, hsub]
    rw [hmat_eq]
    have hnet_pow (k : ℕ) :
        (∑ e ∈ C j, FSM.T (tau l e)) ^ k =
        ∑ a : Fin k → E' l, (if ∀ i : Fin k, a i ∈ C j then (1 : ℝ) else 0) • FSM.T (FSM.net (tau l) a) := by
      induction k with
      | zero => simp [FSM.net]; ext u v; simp [FSM.T, Matrix.one_apply, eq_comm]
      | succ k ih =>
        rw [pow_succ', ih, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) => E' l)).sum_comp, Fintype.sum_prod_type]
        have hstep : ∑ e ∈ C j, ∑ a : Fin k → E' l,
            FSM.T (tau l e) * ((if ∀ i, a i ∈ C j then (1 : ℝ) else 0) • FSM.T (FSM.net (tau l) a)) =
          ∑ e : E' l, ∑ a : Fin k → E' l,
            (if e ∈ C j ∧ ∀ i, a i ∈ C j then (1 : ℝ) else 0) •
              FSM.T (tau l e * FSM.net (tau l) a) := by
          rw [← Finset.sum_subset (s₁ := C j) (s₂ := Finset.univ) (Finset.subset_univ _)]
          · refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun a _ => ?_
            rw [Matrix.mul_smul, ← FSM.T_mul]
            by_cases ha : ∀ i, a i ∈ C j <;> simp [he, ha]
          · intro e _ he
            refine Finset.sum_eq_zero fun a _ => ?_
            simp [he]
        rw [hstep]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
        have hsnoc : (∀ i : Fin (k + 1), Fin.snocEquiv (fun _ : Fin (k + 1) => E' l) (e, a) i ∈ C j) ↔
            e ∈ C j ∧ ∀ i : Fin k, a i ∈ C j :=
          ⟨fun h => ⟨by simpa [Fin.snocEquiv_apply] using h (Fin.last k),
              fun i => by simpa [Fin.snocEquiv_apply] using h i.castSucc⟩,
           fun ⟨he, ha⟩ i => Fin.lastCases (by simp [Fin.snocEquiv_apply, he])
              (fun j => by simp [Fin.snocEquiv_apply, ha j]) i⟩
        simp only [FSM.snoc, hsnoc]
    ext u v
    have hker := ker_series (l := l) (fun w => if Disjoint w.2 (B j) then FSM.T w.1 u v else 0) s
    have hlhs : (∑ w : W l, (if Disjoint w.2 (B j) then ker l s w else 0) • FSM.T w.1) u v =
        ∑ w : W l, ker l s w * (if Disjoint w.2 (B j) then FSM.T w.1 u v else 0) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hlhs, hker]
    let M : FSM.Mat (X' l → Bool) := s • ∑ e ∈ C j, FSM.T (tau l e)
    let _ : NormedAlgebra ℚ (FSM.Mat (X' l → Bool)) := .restrictScalars ℚ ℝ _
    have hexp : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • M ^ k) (NormedSpace.exp M) := by
      rw [NormedSpace.exp_eq_tsum ℝ]
      exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) M).hasSum
    have he := Pi.hasSum.mp (Pi.hasSum.mp hexp u) v
    rw [← he.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [show M ^ k = s ^ k • (∑ e ∈ C j, FSM.T (tau l e)) ^ k from smul_pow _ _ _, hnet_pow]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hdisj : Disjoint (readWord a).2 (B j) ↔ ∀ i : Fin k, a i ∈ C j := by
      simp only [readWord, C, Finset.disjoint_left, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_filter]
      exact ⟨fun h i => h ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ => hi ▸ h i⟩
    by_cases hd : ∀ i : Fin k, a i ∈ C j
    · rw [if_pos (hdisj.mpr hd), if_pos hd]; simp [readWord]; ring
    · rw [if_neg (mt hdisj.mp hd), if_neg hd]; ring
  have htr_join (p : Fin D → W l) :
      FTOD.weight 0 (FTOD.Clock.joined fun j => (p (Fin.rev j)).1) =
      Matrix.trace (((List.finRange D).map fun j => FSM.T (p (Fin.rev j)).1).prod) := by
    have hprod : ((List.finRange D).map fun j => FSM.T (p (Fin.rev j)).1).prod =
        FSM.T (FTOD.Clock.joined fun j => (p (Fin.rev j)).1) := by
      dsimp [FTOD.Clock.joined]; generalize List.finRange D = L
      induction L with
      | nil => simp; ext u v; simp [FSM.T, Matrix.one_apply, eq_comm]
      | cons j js ih => simp only [List.map_cons, List.prod_cons, ih, FSM.T_mul]
    rw [hprod]
    have hw0 := FTOD.weight_zero (l := l) (FTOD.Clock.joined fun j => (p (Fin.rev j)).1)
    rw [hw0]
    change ∑ u : X' l → Bool, _ = ∑ u : X' l → Bool, FSM.T _ u u
    exact Finset.sum_congr rfl fun u _ => by simp [FSM.T, eq_comm]
  let G (q : Fin D → W l) : ℝ :=
    if ∀ j : Fin D, ∀ e ∈ U j, FCCC.DSP.shiftEdge 0 e ∉ (q j).2 then 1 else 0
  rw [show missClockW U 0 = fun w => G (sliceW D w) from rfl,
    raw'_slices_eq l D hD hβ.le 0 G]
  have hterm (p : Fin D → W l) :
      (∏ j : Fin D, ker l s (p j)) *
        FTOD.weight 0 (FTOD.Clock.joined fun j => (p (Fin.rev j)).1) * G p =
      Matrix.trace (((List.finRange D).map fun j =>
        (if Disjoint (p (Fin.rev j)).2 (B j) then ker l s (p (Fin.rev j)) else 0) •
          FSM.T (p (Fin.rev j)).1).prod) := by
    have hcond : (∀ j : Fin D, ∀ e ∈ U j, FCCC.DSP.shiftEdge 0 e ∉ (p j).2) ↔
        ∀ j : Fin D, Disjoint (p (Fin.rev j)).2 (B j) :=
      ⟨fun h j => Finset.disjoint_right.mpr fun _ hb => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb; exact h (Fin.rev j) e he,
       fun h j e he hmem => by
          have hj := h (Fin.rev j); rw [Fin.rev_rev, Finset.disjoint_right] at hj
          exact hj (Finset.mem_image.mpr ⟨e, by simpa only [Fin.rev_rev] using he, rfl⟩) hmem⟩
    have hite : (if ∀ j : Fin D, ∀ e ∈ U j, FCCC.DSP.shiftEdge 0 e ∉ (p j).2 then (1 : ℝ) else 0) =
        if ∀ j : Fin D, Disjoint (p (Fin.rev j)).2 (B j) then 1 else 0 := by
      by_cases hp : ∀ j : Fin D, ∀ e ∈ U j, FCCC.DSP.shiftEdge 0 e ∉ (p j).2
      · rw [if_pos hp, if_pos (hcond.mp hp)]
      · rw [if_neg hp, if_neg (hcond.not.mp hp)]
    dsimp [G]; rw [hite, htr_join p]
    have hpull (L : List (Fin D)) :
        (L.map fun j =>
          (if Disjoint (p (Fin.rev j)).2 (B j) then ker l s (p (Fin.rev j)) else 0) •
            FSM.T (p (Fin.rev j)).1).prod =
        (L.map fun j =>
          if Disjoint (p (Fin.rev j)).2 (B j) then ker l s (p (Fin.rev j)) else 0).prod •
        (L.map fun j => FSM.T (p (Fin.rev j)).1).prod := by
      induction L with
      | nil => simp
      | cons j js ih =>
        simp only [List.map_cons, List.prod_cons, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          mul_comm]
    rw [hpull, Matrix.trace_smul, smul_eq_mul]
    have hprod_eq : ((List.finRange D).map fun j =>
        if Disjoint (p (Fin.rev j)).2 (B j) then ker l s (p (Fin.rev j)) else 0).prod =
      (∏ j : Fin D, ker l s (p j)) *
        if ∀ j : Fin D, Disjoint (p (Fin.rev j)).2 (B j) then 1 else 0 := by
      rw [show ((List.finRange D).map _).prod = ∏ j : Fin D,
          if Disjoint (p (Fin.rev j)).2 (B j) then ker l s (p (Fin.rev j)) else 0 by
        simp [Fin.prod_univ_def]]
      by_cases hall : ∀ j : Fin D, Disjoint (p (Fin.rev j)).2 (B j)
      · rw [ite_eq_left hall, mul_one]
        have hrp : ∏ j : Fin D, ker l s (p j) = ∏ j : Fin D, ker l s (p (Fin.rev j)) :=
          (Equiv.prod_comp Fin.revPerm (fun j => ker l s (p j))).symm
        rw [hrp]
        exact Finset.prod_congr rfl fun j _ => by simp [hall j]
      · rw [ite_eq_right hall, mul_zero]; push Not at hall; obtain ⟨j0, hj0⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ j0) (ite_eq_right hj0)
    rw [hprod_eq]; ring
  have hterm' : ∀ p : Fin D → W l,
      (∏ j : Fin D, ker l (β / (2 * (D : ℝ))) (p j)) *
        FTOD.weight 0 (FTOD.Clock.joined fun j => (p (Fin.rev j)).1) * G p =
      Matrix.trace (((List.finRange D).map fun j =>
        (if Disjoint (p (Fin.rev j)).2 (B j) then ker l s (p (Fin.rev j)) else 0) •
          FSM.T (p (Fin.rev j)).1).prod) := hterm
  simp_rw [hterm']
  rw [show (∑ p : Fin D → W l, Matrix.trace (((List.finRange D).map fun j =>
      (if Disjoint (p (Fin.rev j)).2 (B j) then ker l s (p (Fin.rev j)) else 0) •
        FSM.T (p (Fin.rev j)).1).prod)) =
    Matrix.trace (∑ p : Fin D → W l, ((List.finRange D).map fun j =>
      (if Disjoint (p (Fin.rev j)).2 (B j) then ker l s (p (Fin.rev j)) else 0) •
        FSM.T (p (Fin.rev j)).1).prod) from (map_sum (Matrix.traceLinearMap _ ℝ ℝ) _ _).symm]
  congr 1; simp_rw [← hsingle]
  let f (j : Fin D) (w : W l) : FSM.Mat (X' l → Bool) :=
    (if Disjoint w.2 (B j) then ker l s w else 0) • FSM.T w.1
  have hexp (L : List (Fin D)) :
      (L.map fun j => ∑ w : W l, f j w).prod =
      ∑ q : Fin L.length → W l,
        ((List.finRange L.length).map fun k => f L[k] (q k)).prod := by
    induction L with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil, List.finRange_zero]
      rw [Fintype.sum_unique]
    | cons j js ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      let e : (Fin (j :: js).length → W l) ≃ W l × (Fin js.length → W l) :=
        { toFun := fun q => (q ⟨0, Nat.succ_pos _⟩, fun k => q ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
          invFun := fun r => Fin.cons r.1 r.2
          left_inv := fun q => funext fun k => by
            cases k using Fin.cases with
            | zero => rfl
            | succ k => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      conv_rhs => rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun q _ => ?_
      simp [e, List.finRange_succ, List.map_map, Function.comp_def]
  rw [hexp (List.finRange D)]
  have hcast_eq : ∀ (g : Fin D → W l → FSM.Mat (X' l → Bool)),
      (∑ q : Fin (List.finRange D).length → W l,
        ((List.finRange (List.finRange D).length).map fun k => g (List.finRange D)[k] (q k)).prod) =
      ∑ p : Fin D → W l, ((List.finRange D).map fun j => g j (p j.rev)).prod := by
    intro g
    let eIdx : (Fin (List.finRange D).length → W l) ≃ (Fin D → W l) :=
      Equiv.arrowCongr (finCongr List.length_finRange) (Equiv.refl (W l))
    let eRev : (Fin D → W l) ≃ (Fin D → W l) :=
      Equiv.arrowCongr Fin.revPerm (Equiv.refl (W l))
    refine Fintype.sum_equiv (eIdx.trans eRev) _ _ fun q => ?_
    congr 1; apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < D := by simpa using h2
      simp only [List.getElem_map, List.getElem_finRange]
      have hgi : (List.finRange D)[Fin.cast List.length_finRange.symm ⟨i, hi⟩] = Fin.cast rfl ⟨i, hi⟩ :=
        Fin.ext (by change ((List.finRange D)[i]'(by simp [hi])).val = i; simp [List.getElem_finRange])
      have hr : (eIdx.trans eRev) q (Fin.rev ⟨i, hi⟩) = q (Fin.cast List.length_finRange.symm ⟨i, hi⟩) := by
        change q (Fin.cast List.length_finRange.symm (Fin.rev (Fin.rev ⟨i, hi⟩))) = _
        rw [Fin.rev_rev]
      exact congrArg₂ g hgi (by
        have hidx : (⟨i, by simpa using hi⟩ : Fin (List.finRange D).length) =
            Fin.cast List.length_finRange.symm ⟨i, hi⟩ := Fin.ext rfl
        exact (congrArg q hidx).trans hr.symm)
  exact (hcast_eq f).symm

end FCCC.CS
end
