import Mathlib

namespace StickRanking

def before (x : ℕ → ℝ) (i j : ℕ) : Prop :=
  x j < x i ∨ (x j = x i ∧ i < j)

lemma comp {x : ℕ → ℝ} {i j k : ℕ} (h : before x i j) (g : before x j k) :
    before x i k := by
  unfold before at *
  rcases h with h|⟨h, h'⟩ <;> rcases g with g|⟨g,g'⟩
  · exact Or.inl (g.trans h)
  · exact Or.inl (g.trans_lt h)
  · exact Or.inl (g.trans_eq h)
  · exact Or.inr ⟨g.trans h, h'.trans g'⟩

lemma total {x : ℕ → ℝ} {i j : ℕ} (hne : i ≠ j) : before x i j ∨ before x j i := by
  rcases lt_trichotomy (x j) (x i) with h | h | h
  · exact .inl (.inl h)
  · rcases lt_or_gt_of_ne hne with g|g
    · exact .inl (.inr ⟨h,g⟩)
    · exact .inr (.inr ⟨h.symm,g⟩)
  · exact .inr (.inl h)

noncomputable def rank (x : ℕ → ℝ) (j : ℕ) := {i | before x i j}.ncard

lemma finite_pre {x : ℕ → ℝ} (hp : ∀ i, 0 < x i) (hs : HasSum x 1) (j : ℕ) :
    {i | before x i j}.Finite := by
  have h : ∀ᶠ i in Filter.atTop, x i < x j :=
    (tendsto_order.mp hs.summable.tendsto_atTop_zero).2 _ (hp j)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp h
  refine (Set.finite_Iio N).subset ?_
  intro i hi
  change i < N
  exact lt_of_not_ge (fun g => (not_le_of_gt (hN i g)) (hi.elim le_of_lt (fun he => he.1.le)))

lemma rank_lt {x : ℕ → ℝ} (hp : ∀ i, 0 < x i) (hs : HasSum x 1) {i j : ℕ}
    (h : before x i j) : rank x i < rank x j := by
  apply Set.ncard_lt_ncard _ (finite_pre hp hs j)
  refine ⟨fun _ g => comp g h, fun hf => ?_⟩
  have t : before x i i := hf h
  simp [before] at t

lemma inj {x : ℕ → ℝ} (hp : ∀ i, 0 < x i) (hs : HasSum x 1) : Function.Injective (rank x) := by
  intro i j he
  by_contra h
  exact (total (x := x) h).elim (fun g => (rank_lt hp hs g).ne he)
    (fun g => (rank_lt hp hs g).ne he.symm)

lemma surj {x : ℕ → ℝ} (hp : ∀ i, 0 < x i) (hs : HasSum x 1) : Function.Surjective (rank x) := by
  classical
  intro n
  have hu : ∃ m, n ≤ m ∧ ∃ j, rank x j = m := by
    by_contra! hn
    apply Set.infinite_range_of_injective (inj hp hs)
    apply (Set.finite_Iio n).subset
    rintro _ ⟨i,rfl⟩
    exact lt_of_not_ge (fun h => hn _ h i rfl)
  obtain ⟨hn,j,hj⟩ := Nat.find_spec hu
  have hsub : rank x '' {i | before x i j} ⊆ Set.Iio n := by
    rintro _ ⟨i,hi,rfl⟩
    exact lt_of_not_ge (fun h => (Nat.find_min hu ((rank_lt hp hs hi).trans_eq hj)) ⟨h,i,rfl⟩)
  have hcard := Set.ncard_le_ncard hsub (Set.finite_Iio n)
  rw [Set.ncard_image_of_injective _ (inj hp hs), Set.ncard_Iio_nat] at hcard
  exact ⟨j, le_antisymm hcard (hj.symm ▸ hn)⟩

lemma arrange {Ω : Type} [MeasurableSpace Ω] (x : Ω → ℕ → ℝ)
    (hm : ∀ i, Measurable (fun ω => x ω i))
    (hp : ∀ ω i, 0 < x ω i) (hs : ∀ ω, HasSum (x ω) 1) :
    ∃ P : Ω → ℕ → ℝ, Measurable P ∧
      (∀ ω, Antitone (P ω) ∧ ∃ e : Equiv.Perm ℕ, ∀ i, P ω i = x ω (e i)) ∧
      (∀ ω, HasSum (P ω) 1) := by
  classical
  let e := fun ω => (Equiv.ofBijective (rank (x ω))
    ⟨inj (hp ω) (hs ω), surj (hp ω) (hs ω)⟩).symm
  have hei (ω) (i) : rank (x ω) (e ω i) = i := (e ω).symm_apply_apply i
  have hr (j) : Measurable (fun ω => rank (x ω) j) := by
    apply measurable_ncard.comp (f := fun ω => {i | before (x ω) i j})
    apply measurable_set_iff.mpr
    intro i
    apply measurableSet_setOfPred.mp
    change MeasurableSet {ω | x ω j < x ω i ∨ x ω j = x ω i ∧ i < j}
    exact (measurableSet_lt (hm j) (hm i)).union
      ((measurableSet_eq_fun (hm j) (hm i)).inter (MeasurableSet.const _))
  refine ⟨fun ω i => x ω (e ω i), ?_, ?_, ?_⟩
  · apply Measurable.of_eval
    intro i s hS
    have hset : (fun ω => x ω (e ω i)) ⁻¹' s =
        ⋃ j, {ω | rank (x ω) j = i} ∩ (fun ω => x ω j) ⁻¹' s := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨e ω i,hei ω i,h⟩
      · rintro ⟨j,hj,h⟩
        rwa [show e ω i = j from inj (hp ω) (hs ω) ((hei ω i).trans hj.symm)]
    rw [hset]
    exact MeasurableSet.iUnion fun j => (measurableSet_eq_fun (hr j) measurable_const).inter (hm j hS)
  · intro ω
    refine ⟨?_, e ω, fun _ => rfl⟩
    intro i j hij
    by_contra! h
    have hlt := rank_lt (hp ω) (hs ω) (i := e ω j) (j := e ω i) (Or.inl h)
    rw [hei, hei] at hlt
    exact (not_lt.mpr hij) hlt
  · exact fun ω => (e ω).hasSum_iff.mpr (hs ω)

def stick (u : ℕ → ℝ) (i : ℕ) := u i * ∏ j ∈ Finset.range i, (1-u j)

lemma sticks (u : ℕ → ℝ) (h : ∀ i, 0 < u i ∧ u i < 1)
    (hbig : ∀ N : ℕ, ∃ i ≥ N, 1/2 ≤ u i) :
    (∀ i, 0 < stick u i) ∧ HasSum (stick u) 1 := by
  let R := fun n => ∏ i ∈ Finset.range n, (1-u i)
  have hR (n) : 0 < R n := Finset.prod_pos fun i _ => sub_pos.mpr (h i).2
  have hS (n) : R (n+1) = R n * (1-u n) := Finset.prod_range_succ _ _
  have hm : Antitone R := antitone_nat_of_succ_le fun n => by
    rw [hS]
    exact mul_le_of_le_one_right (hR n).le (by linarith [(h n).1])
  have hb : BddBelow (Set.range R) := ⟨0, by rintro _ ⟨i,rfl⟩; exact (hR i).le⟩
  have ht := tendsto_atTop_ciInf hm hb
  have hz : iInf R = 0 := by
    have hn : 0 ≤ iInf R := le_ciInf fun n => (hR n).le
    by_contra hne
    have hp : 0 < iInf R := lt_of_le_of_ne hn (Ne.symm hne)
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp ht).2 (2*iInf R) (by linarith))
    obtain ⟨i,hi,hui⟩ := hbig N
    have hlo := ciInf_le hb (i+1)
    rw [hS] at hlo
    linarith [hN i hi, mul_le_mul_of_nonneg_left hui (hR i).le]
  have hpos (i) : 0 < stick u i := mul_pos (h i).1 (hR i)
  refine ⟨hpos,(hasSum_iff_tendsto_nat_of_nonneg (fun i => (hpos i).le) 1).mpr ?_⟩
  have hs (n) : (∑ i ∈ Finset.range n, stick u i) = 1 - R n := by
    induction n with
    | zero => simp [R]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hS]
      change 1 - R n + u n * R n = _
      ring
  simp_rw [hs]
  rw [hz] at ht
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht

open MeasureTheory

noncomputable def uniform : Measure ℝ := volume.restrict (Set.Ioo 0 1)

local instance uniProb : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Ioo]

lemma uniform_bound (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    uniform (Set.Iic t) = ENNReal.ofReal t := by
  rw [uniform, Measure.restrict_apply measurableSet_Iic]
  rcases ht.2.eq_or_lt with h|h
  · subst t
    rw [Set.inter_eq_self_of_subset_right (show Set.Ioo (0:ℝ) 1 ⊆ Set.Iic 1 from fun _ hx => hx.2.le), Real.volume_Ioo]
    simp
  · have he : Set.Iic t ∩ Set.Ioo (0:ℝ) 1 = Set.Ioc 0 t := by
      ext x
      exact ⟨fun hx => ⟨hx.2.1,hx.1⟩,fun hx => ⟨hx.2,hx.1,hx.2.trans_lt h⟩⟩
    rw [he, Real.volume_Ioc, sub_zero]

noncomputable def law : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => uniform)

lemma prefix_law (n : ℕ) (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) :
    (law {θ | ∀ i, θ i.val ≤ t i}).toReal = ∏ i, t i := by
  let u := fun j : ℕ => if h : j < n then t ⟨j,h⟩ else 1
  have hu (i : Fin n) : u i.val = t i := by simp [u,i.isLt]
  have hset : {θ : ℕ → ℝ | ∀ i, θ i.val ≤ t i} =
      Set.pi (↑(Finset.range n) : Set ℕ) (fun j => Set.Iic (u j)) := by
    ext θ
    constructor
    · intro h j hj
      have h' : j < n := Finset.mem_range.mp hj
      change θ j ≤ u j
      simpa [u,h'] using h ⟨j,h'⟩
    · intro h i
      rw [← hu i]
      exact h i.val (Finset.mem_range.mpr i.isLt)
  rw [hset, law, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iic),
    Finset.prod_range, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [hu i, uniform_bound _ (ht i), ENNReal.toReal_ofReal (ht i).1]

def good (θ : ℕ → ℝ) :=
  (∀ i, 0 < θ i ∧ θ i < 1) ∧ ∀ N : ℕ, ∃ i ≥ N, 1/2 ≤ θ i

lemma good_meas : MeasurableSet {θ | good θ} := by
  unfold good
  simp only [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_exists]
  exact (MeasurableSet.iInter fun i =>
    (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) measurable_const)).inter
    (MeasurableSet.iInter fun N => MeasurableSet.iUnion fun i =>
      (MeasurableSet.const _).inter (measurableSet_le measurable_const (measurable_pi_apply i)))

lemma good_ae : ∀ᵐ θ ∂law, good θ := by
  have h1 : ∀ᵐ θ ∂law, ∀ i, θ i ∈ Set.Ioo (0:ℝ) 1 := by
    apply ae_all_iff.mpr
    intro i
    have h : ∀ᵐ z ∂law.map (fun θ => θ i), z ∈ Set.Ioo (0:ℝ) 1 := by
      rw [law,Measure.infinitePi_map_eval]
      exact ae_restrict_mem measurableSet_Ioo
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h
  have h2 : ∀ᵐ θ ∂law, ∀ N : ℕ, ∃ i ≥ N, 1/2 ≤ θ i := by
    apply ae_all_iff.mpr
    intro N
    rw [ae_iff]
    let B := {θ : ℕ → ℝ | ¬∃ i ≥ N, 1/2 ≤ θ i}
    have hle (n : ℕ) : law B ≤ (ENNReal.ofReal (1/2)) ^ n := by
      let S := Finset.Ico N (N+n)
      have hsub : B ⊆ Set.pi (S : Set ℕ) (fun _ => Set.Iic ((1:ℝ)/2)) := by
        intro θ hθ i hi
        exact le_of_not_ge (fun h => hθ ⟨i,(Finset.mem_Ico.mp hi).1,h⟩)
      refine (measure_mono hsub).trans_eq ?_
      rw [law, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iic)]
      rw [Finset.prod_const, uniform_bound (1/2) (by constructor <;> norm_num)]
      simp [S]
    have hl := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show ENNReal.ofReal (1/2) < 1 by rw [ENNReal.ofReal_lt_one]; norm_num)
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto' hl hle)
  exact h1.and h2

end StickRanking

open StickRanking MeasureTheory

theorem Conjectures.EdgePublic.TothPdRankedRealization : (by
  classical
  exact (let Θ := ℕ → ℝ
∃ ν : MeasureTheory.Measure Θ, MeasureTheory.IsProbabilityMeasure ν ∧
∃ U P : Θ → ℕ → ℝ, Measurable U ∧ Measurable P ∧
 (∀ θ i, 0 < U θ i ∧ U θ i < 1) ∧
 (∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
   (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) ∧
 (∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
   ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) ∧
 (∀ θ, HasSum (P θ) 1))) := by
  classical
  let U := fun θ : (ℕ → ℝ) => if good θ then θ else fun _ : ℕ => (1:ℝ)/2
  have hu : Measurable U := Measurable.ite good_meas measurable_id measurable_const
  have hg (θ) : good (U θ) := by
    dsimp [U]
    split
    · assumption
    · exact ⟨fun i => by norm_num,fun N => ⟨N,le_rfl,le_rfl⟩⟩
  have hs (θ) := sticks (U θ) (hg θ).1 (hg θ).2
  have hm (i) : Measurable (fun θ => stick (U θ) i) := by
    unfold stick
    fun_prop
  obtain ⟨P,hP,hr,hps⟩ := arrange (fun θ => stick (U θ)) hm
    (fun θ => (hs θ).1) (fun θ => (hs θ).2)
  have hprob : IsProbabilityMeasure law := by
    let _ := StickRanking.uniProb
    unfold law
    infer_instance
  refine ⟨law,hprob,U,P,hu,hP,fun θ => (hg θ).1,?_,hr,hps⟩
  intro n t ht
  have he : {θ | ∀ i, U θ i.val ≤ t i} =ᵐ[law] {θ | ∀ i, θ i.val ≤ t i} := by
    filter_upwards [good_ae] with θ hθ
    simp [U,hθ]
  rw [measure_congr he]
  exact prefix_law n t ht
