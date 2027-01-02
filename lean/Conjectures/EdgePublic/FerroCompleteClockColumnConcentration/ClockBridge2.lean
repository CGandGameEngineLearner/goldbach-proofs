import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.ClockBridge

noncomputable section
namespace FCCC.CB

open Finset Equiv Filter MeasureTheory FTOD FTOD.FixedClock
open scoped Classical Topology

-- ============================================================================
-- Section 3: Exact chronological permutation, ker identity, and raw'_slices_eq
-- ============================================================================

lemma raw'_eq_zero_of_bound {l : ℕ} (a b : ℝ) {F : W' l → ℝ} (hF : ∀ w, F w = 0) :
    raw' l a b F = 0 := by
  simp [raw', hF]

lemma raw'_mono {l : ℕ} {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {F G : W' l → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hFb : ∀ w, |F w| ≤ M) (hGb : ∀ w, |G w| ≤ M)
    (hFG : ∀ w, F w ≤ G w)
    (hFi : ∀ n (e : Fin n → E' l), IntegrableOn (fun t : Fin n → ℝ =>
      wt' b (clock' e t) * F (clock' e t)) (Set.Icc 0 fun _ => 1))
    (hGi : ∀ n (e : Fin n → E' l), IntegrableOn (fun t : Fin n → ℝ =>
      wt' b (clock' e t) * G (clock' e t)) (Set.Icc 0 fun _ => 1)) :
    raw' l a b F ≤ raw' l a b G := by
  refine (raw'_term_summable l a b ha hM hFb).tsum_le_tsum (fun n => ?_)
    (raw'_term_summable l a b ha hM hGb)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by positivity)
  exact MeasureTheory.setIntegral_mono_on (hFi n e) (hGi n e) measurableSet_Icc fun t _ =>
    mul_le_mul_of_nonneg_left (hFG _) (wt'_pos b _).le

lemma raw'_add {l : ℕ} {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {F G : W' l → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hFb : ∀ w, |F w| ≤ M) (hGb : ∀ w, |G w| ≤ M)
    (hFi : ∀ n (e : Fin n → E' l), IntegrableOn (fun t : Fin n → ℝ =>
      wt' b (clock' e t) * F (clock' e t)) (Set.Icc 0 fun _ => 1))
    (hGi : ∀ n (e : Fin n → E' l), IntegrableOn (fun t : Fin n → ℝ =>
      wt' b (clock' e t) * G (clock' e t)) (Set.Icc 0 fun _ => 1)) :
    raw' l a b (fun w => F w + G w) = raw' l a b F + raw' l a b G := by
  unfold raw'
  rw [← (raw'_term_summable l a b ha hM hFb).tsum_add (raw'_term_summable l a b ha hM hGb)]
  refine tsum_congr fun n => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  simp_rw [mul_add]
  exact MeasureTheory.integral_add (hFi n e) (hGi n e)

lemma raw'_mul_const {l : ℕ} (a b c : ℝ) (F : W' l → ℝ) :
    raw' l a b (fun w => c * F w) = c * raw' l a b F := by
  unfold raw'
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← mul_assoc, mul_comm c, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)

lemma raw'_sub {l : ℕ} {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {F G : W' l → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hFb : ∀ w, |F w| ≤ M) (hGb : ∀ w, |G w| ≤ M)
    (hFi : ∀ n (e : Fin n → E' l), IntegrableOn (fun t : Fin n → ℝ =>
      wt' b (clock' e t) * F (clock' e t)) (Set.Icc 0 fun _ => 1))
    (hGi : ∀ n (e : Fin n → E' l), IntegrableOn (fun t : Fin n → ℝ =>
      wt' b (clock' e t) * G (clock' e t)) (Set.Icc 0 fun _ => 1)) :
    raw' l a b (fun w => F w - G w) = raw' l a b F - raw' l a b G := by
  have hGnb : ∀ w, |-G w| ≤ M := fun w => by simpa using hGb w
  have hGni : ∀ n (e : Fin n → E' l), IntegrableOn (fun t : Fin n → ℝ =>
      wt' b (clock' e t) * (-G (clock' e t))) (Set.Icc 0 fun _ => 1) := fun n e => by
    have h := (hGi n e).neg
    exact h.congr_fun (fun t _ => by dsimp only [Pi.neg_apply]; ring) measurableSet_Icc
  have h := raw'_add ha b hM hFb hGnb hFi hGni
  have hneg : raw' l a b (fun w => -G w) = -raw' l a b G := by
    simpa using raw'_mul_const a b (-1) G
  simpa only [sub_eq_add_neg, hneg] using h

lemma av'_mono {l : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ) {F G : W' l → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hFb : ∀ w, |F w| ≤ M) (hGb : ∀ w, |G w| ≤ M)
    (hFG : ∀ w, F w ≤ G w)
    (hFi : ∀ n (e : Fin n → E' l), IntegrableOn (fun t : Fin n → ℝ =>
      wt' b (clock' e t) * F (clock' e t)) (Set.Icc 0 fun _ => 1))
    (hGi : ∀ n (e : Fin n → E' l), IntegrableOn (fun t : Fin n → ℝ =>
      wt' b (clock' e t) * G (clock' e t)) (Set.Icc 0 fun _ => 1)) :
    av' l a b F ≤ av' l a b G :=
  div_le_div_of_nonneg_right (raw'_mono ha.le b hM hFb hGb hFG hFi hGi) (raw'_pos l ha b).le

lemma av'_one {l : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ) : av' l a b (fun _ => 1) = 1 :=
  div_self (raw'_pos l ha b).ne'

/-- Lebesgue measure of a hyperplane `{t : Fin n → ℝ | t i = c}` is zero. -/
lemma volume_hyperplane_zero {n : ℕ} (i : Fin n) (c : ℝ) :
    volume {t : Fin n → ℝ | t i = c} = 0 := by
  have heq : {t : Fin n → ℝ | t i = c} =
      Set.univ.pi (fun j : Fin n => if j = i then ({c} : Set ℝ) else Set.univ) := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro h j; split_ifs with hj
      · subst hj; exact h
      · trivial
    · intro h; simpa using h i
  rw [heq]
  have hpi : volume (Set.univ.pi fun j : Fin n =>
      if j = i then ({c} : Set ℝ) else Set.univ) =
    ∏ j : Fin n, volume (if j = i then ({c} : Set ℝ) else Set.univ) := by
    exact MeasureTheory.volume_pi_pi _
  rw [hpi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Lebesgue measure of the diagonal `{t : Fin n → ℝ | t i = t j}` (`i ≠ j`) is zero. -/
lemma volume_diag_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    volume {t : Fin n → ℝ | t i = t j} = 0 := by
  let S : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {t : Fin n → ℝ | t i = t j}, add_mem' := fun {a b} ha hb => by change a i + b i = a j + b j; rw [ha, hb]
      zero_mem' := rfl
      smul_mem' := fun r {a} ha => by change r * a i = r * a j; rw [ha] }
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ S := by rw [htop]; trivial
    have hmem' : (Pi.single i (1 : ℝ) : Fin n → ℝ) i = (Pi.single i (1 : ℝ) : Fin n → ℝ) j := hmem
    simp [hij.symm] at hmem'
  exact MeasureTheory.Measure.addHaar_submodule volume S hne

/-- Lebesgue measure of the set where two coordinates agree or hit any `r / D`. -/
lemma volume_badTimes_zero (n D : ℕ) :
    volume {t : Fin n → ℝ |
      (∃ i j : Fin n, i ≠ j ∧ t i = t j) ∨
      (∃ i : Fin n, ∃ r : Fin (D + 1), t i = (r.val : ℝ) / (D : ℝ))} = 0 := by
  have hsub : {t : Fin n → ℝ |
      (∃ i j : Fin n, i ≠ j ∧ t i = t j) ∨
      (∃ i : Fin n, ∃ r : Fin (D + 1), t i = (r.val : ℝ) / (D : ℝ))} ⊆
    (⋃ i : Fin n, ⋃ j : Fin n, if i ≠ j then {t : Fin n → ℝ | t i = t j} else ∅) ∪
    (⋃ i : Fin n, ⋃ r : Fin (D + 1), {t : Fin n → ℝ | t i = (r.val : ℝ) / (D : ℝ)}) := by
    intro t ht
    rcases ht with ⟨i, j, hij, he⟩ | ⟨i, r, he⟩
    · left; exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, by simp [hij, he]⟩⟩
    · right; exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨r, he⟩⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · exact measure_iUnion_null fun i => measure_iUnion_null fun j => by
      split_ifs with h
      · exact volume_diag_zero h
      · simp
  · exact measure_iUnion_null fun i => measure_iUnion_null fun r => volume_hyperplane_zero i _

/-- For `t` with pairwise distinct values, `perm' (clock' e t)` equals the chronological
`FSM.net` obtained by permuting `e` by the unique permutation sorting `t`. -/
lemma perm'_clock_eq_sort {l n : ℕ} (e : Fin n → E' l) (t : Fin n → ℝ)
    (hinj : Function.Injective t) (π : Equiv.Perm (Fin n)) (hmono : StrictMono (t ∘ π)) :
    perm' (clock' e t) = FSM.net (FTOD.tau l) (e ∘ π) := by
  unfold perm'
  set A : Finset (E' l × ℝ) :=
    (Finset.univ : Finset (E' l)).biUnion (fun a => (clock' e t a).image (fun s => (a, s)))
  have hA_eq : A = (Finset.univ : Finset (Fin n)).image (fun i => (e i, t i)) := by
    ext ⟨a, s⟩
    simp only [A, clock', Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨a', s', ⟨i, hi, hs1⟩, ha1, hs2⟩
      exact ⟨i, hi.trans ha1, hs1.trans hs2⟩
    · rintro ⟨i, hi, hs⟩
      exact ⟨e i, t i, ⟨i, rfl, rfl⟩, hi, hs⟩
  let ref : List (E' l × ℝ) := (List.finRange n).map fun i => (e (π i), t (π i))
  have hperm_list : A.toList.mergeSort (fun a b => decide (a.2 ≤ b.2)) = ref := by
    have hnd_ref : ref.Nodup := by
      refine List.Nodup.map (fun i j he => π.injective (hinj (congrArg Prod.snd he)))
        (List.nodup_finRange n)
    have hmem_iff (z : E' l × ℝ) : z ∈ A.toList ↔ z ∈ ref := by
      rw [Finset.mem_toList, hA_eq, Finset.mem_image]
      constructor
      · rintro ⟨i, _, rfl⟩
        exact List.mem_map.mpr ⟨π.symm i, List.mem_finRange _, by simp⟩
      · intro hz
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
        exact ⟨π i, Finset.mem_univ _, rfl⟩
    have hperm0 : List.Perm A.toList ref :=
      (List.perm_ext_iff_of_nodup (Finset.nodup_toList A) hnd_ref).mpr hmem_iff
    have hsorted1 : (A.toList.mergeSort (fun a b => decide (a.2 ≤ b.2))).Pairwise
        (fun a b => a.2 ≤ b.2) := by
      have := List.pairwise_mergeSort (le := fun a b : E' l × ℝ => decide (a.2 ≤ b.2))
        (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
        (by intro a b; exact by simpa [decide_eq_true_eq] using le_total a.2 b.2) A.toList
      exact this.imp fun h => by simpa using h
    have hsorted2 : ref.Pairwise (fun a b => a.2 ≤ b.2) := by
      dsimp [ref]
      rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange n).imp fun h => (hmono h).le
    have hperm_ms : List.Perm (A.toList.mergeSort (fun a b => decide (a.2 ≤ b.2))) ref :=
      (List.mergeSort_perm A.toList _).trans hperm0
    have hpeq : ∀ l1 l2 : List (E' l × ℝ),
        (∀ a ∈ l2, ∀ b ∈ l2, a.2 ≤ b.2 → b.2 ≤ a.2 → a = b) →
        l1.Pairwise (fun a b => a.2 ≤ b.2) → l2.Pairwise (fun a b => a.2 ≤ b.2) →
        List.Perm l1 l2 → l1 = l2 := by
      intro l1 l2 hanti h1 h2 hp
      induction l1 generalizing l2 with
      | nil => exact hp.nil_eq
      | cons a as ih =>
        cases l2 with
        | nil => exact (List.cons_ne_nil _ _ hp.symm.nil_eq.symm).elim
        | cons b bs =>
          have hab : a = b := by
            have ha_in : a ∈ b :: bs := hp.subset (List.mem_cons_self ..)
            have hb_in : b ∈ a :: as := hp.symm.subset (List.mem_cons_self ..)
            have hle1 : b.2 ≤ a.2 := by
              rcases List.mem_cons.mp ha_in with rfl | hm
              · exact le_rfl
              · exact (List.pairwise_cons.mp h2).1 a hm
            have hle2 : a.2 ≤ b.2 := by
              rcases List.mem_cons.mp hb_in with rfl | hm
              · exact le_rfl
              · exact (List.pairwise_cons.mp h1).1 b hm
            exact hanti a ha_in b (List.mem_cons_self ..) hle2 hle1
          subst hab
          congr 1
          exact ih bs (fun x hx y hy => hanti x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
            (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2 hp.cons_inv
    refine hpeq _ _ ?_ hsorted1 hsorted2 hperm_ms
    intro a ha b hb hab hba
    have hle_eq : a.2 = b.2 := le_antisymm hab hba
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    have : i = j := π.injective (hinj hle_eq)
    subst this; rfl
  change (A.toList.mergeSort (fun a b => decide (a.2 ≤ b.2))).foldl _ 1 = _
  rw [hperm_list]
  dsimp [ref, FSM.net, FTOD.tau, FSM.tau, tip', FSM.tip]
  rw [List.foldl_map]
  rfl

-- Helper: total tick mass on a measurable clock event of `n` ticks
lemma integrable_wt_mul_of_meas {l n : ℕ} (b : ℝ) (e : Fin n → E' l)
    {F : W' l → ℝ} {M : ℝ} (hF : ∀ w, |F w| ≤ M)
    (hFm : Measurable (fun t : Fin n → ℝ => F (clock' e t))) :
    IntegrableOn (fun t : Fin n → ℝ => wt' b (clock' e t) * F (clock' e t))
      (Set.Icc (0 : Fin n → ℝ) (fun _ => 1)) := by
  have hwt_m : AEMeasurable (fun t : Fin n → ℝ => wt' b (clock' e t)) volume := by
    let S_bad : Set (Fin n → ℝ) := {t | ∃ i j : Fin n, i ≠ j ∧ t i = t j}
    let g (π : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
      ⋂ i : Fin n, ⋂ j : Fin n, if i < j then {t | t (π i) < t (π j)} else Set.univ
    have hg_m (π : Equiv.Perm (Fin n)) : MeasurableSet (g π) :=
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => by
        split_ifs
        · exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
        · exact MeasurableSet.univ
    have hg_iff (π : Equiv.Perm (Fin n)) (t : Fin n → ℝ) :
        t ∈ g π ↔ StrictMono (t ∘ π) := by
      simp only [g, Set.mem_iInter, StrictMono, Function.comp_apply]
      constructor
      · intro h i j hij; simpa [hij] using h i j
      · intro h i j; split_ifs with hij
        · exact h hij
        · trivial
    have huniq (π1 π2 : Equiv.Perm (Fin n)) (t : Fin n → ℝ)
        (h1 : StrictMono (t ∘ π1)) (h2 : StrictMono (t ∘ π2)) : π1 = π2 := by
      let f : Fin n → Fin n := π1.symm ∘ π2
      have hf_mono : StrictMono f := by
        intro a b hab
        have hlt : t (π2 a) < t (π2 b) := h2 hab
        by_contra hle; push Not at hle
        rcases hle.eq_or_lt with he | hgt
        · have := congrArg (t ∘ π1) he
          simp [f] at this; exact hlt.ne this.symm
        · have := h1 hgt
          simp [f] at this; exact (hlt.trans this).false
      have hfi : ∀ a : Fin n, a.val ≤ (f a).val := by
        intro ⟨a, ha⟩
        induction a with
        | zero => exact Nat.zero_le _
        | succ a ih =>
          have hlt : (f ⟨a, by omega⟩).val < (f ⟨a + 1, ha⟩).val :=
            hf_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a))
          have := ih (by omega); exact Nat.succ_le_of_lt (lt_of_le_of_lt this hlt)
      have hfd : ∀ a : Fin n, (f a).val ≤ a.val := by
        have hsurj : ∀ (k : ℕ) (hk : k < n), (f ⟨n - 1 - k, by omega⟩).val ≤ n - 1 - k := by
          intro k
          induction k with
          | zero => intro _; have := (f ⟨n - 1, by omega⟩).isLt; omega
          | succ k ih =>
            intro hk
            have hlt : (f ⟨n - 1 - (k + 1), by omega⟩).val < (f ⟨n - 1 - k, by omega⟩).val :=
              hf_mono (Fin.mk_lt_mk.mpr (by omega))
            have := ih (by omega); omega
        intro a
        have hle := hsurj (n - 1 - a.val) (by omega)
        have heq : (⟨n - 1 - (n - 1 - a.val), by omega⟩ : Fin n) = a := Fin.ext (by dsimp; omega)
        rw [heq] at hle
        exact hle.trans (by omega)
      ext a
      have hf_id : f a = a := Fin.ext (le_antisymm (hfd a) (hfi a))
      have h1' := congrArg π1 hf_id
      exact congrArg Fin.val (by simpa [f] using h1'.symm)
    let wtOf (π : Equiv.Perm (Fin n)) : ℝ := FTOD.weight b (FSM.net (FTOD.tau l) (e ∘ π))
    have hstep (L : List (Equiv.Perm (Fin n))) :
        Measurable (fun t : Fin n → ℝ => L.foldr (fun π acc => if t ∈ g π then wtOf π else acc) 0) := by
      induction L with
      | nil => exact measurable_const
      | cons π πs ihL => exact Measurable.ite (hg_m π) measurable_const ihL
    let F_simp : (Fin n → ℝ) → ℝ := fun t =>
      (Finset.univ : Finset (Equiv.Perm (Fin n))).toList.foldr
        (fun π acc => if t ∈ g π then wtOf π else acc) 0
    have hae : (fun t : Fin n → ℝ => wt' b (clock' e t)) =ᵐ[volume] F_simp := by
      have hnull : volume S_bad = 0 :=
        measure_mono_null (fun t ht => Or.inl ht) (volume_badTimes_zero n 1)
      refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun t ht => ?_
      have hinj : Function.Injective t := by
        intro i j he; by_contra hij; exact ht ⟨i, j, hij, he⟩
      have hex : ∃ π : Equiv.Perm (Fin n), StrictMono (t ∘ π) := by
        let lsort := (List.finRange n).mergeSort (fun i j => decide (t i ≤ t j))
        have hp : List.Perm lsort (List.finRange n) := List.mergeSort_perm _ _
        have hlen : lsort.length = n := by rw [hp.length_eq, List.length_finRange]
        let f : Fin n → Fin n := fun i => lsort[i.val]'(by omega)
        have hfinj : Function.Injective f := by
          intro i j he
          have hnd : lsort.Nodup := hp.nodup_iff.mpr (List.nodup_finRange n)
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp he)
        let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
        have hpair : lsort.Pairwise (fun i j => t i ≤ t j) := by
          have := List.pairwise_mergeSort (le := fun i j : Fin n => decide (t i ≤ t j))
            (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
            (by intro a b; exact by simpa [decide_eq_true_eq] using le_total (t a) (t b)) (List.finRange n)
          exact this.imp fun h => by simpa using h
        refine ⟨π, fun i j hij => ?_⟩
        have hle : t (f i) ≤ t (f j) := (List.pairwise_iff_getElem.mp hpair) i.val j.val
          (by omega) (by omega) hij
        have hne : t (f i) ≠ t (f j) := fun he => hij.ne (hfinj (hinj he))
        exact lt_of_le_of_ne hle hne
      obtain ⟨π0, hπ0⟩ := hex
      have hfold (L : List (Equiv.Perm (Fin n))) (hmem : π0 ∈ L) :
          L.foldr (fun π acc => if t ∈ g π then wtOf π else acc) 0 = wtOf π0 := by
        induction L with
        | nil => cases hmem
        | cons π πs ihL =>
          simp only [List.foldr_cons]
          by_cases hp : t ∈ g π
          · rw [ite_eq_left hp, huniq π π0 t ((hg_iff π t).mp hp) hπ0]
          · rw [ite_eq_right hp]
            rcases List.mem_cons.mp hmem with rfl | hm'
            · exact (hp ((hg_iff π0 t).mpr hπ0)).elim
            · exact ihL hm'
      dsimp only [F_simp]
      rw [hfold _ (Finset.mem_toList.mpr (Finset.mem_univ π0)), wt'_eq_weight,
        perm'_clock_eq_sort e t hinj π0 hπ0]
    exact (hstep _).aemeasurable.congr hae.symm
  refine Integrable.mono' (integrableOn_const (C := (2 * Real.exp (|b| / 2)) ^ V' l * M)
    (by rw [Real.volume_Icc_pi]; exact (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top).ne))
    (hwt_m.mul hFm.aemeasurable).aestronglyMeasurable.restrict (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wt'_pos b _)]
  exact mul_le_mul (wt'_le_bound b _) (hF _) (abs_nonneg _) (by positivity)

end FCCC.CB
end
