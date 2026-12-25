import Mathlib
import Conjectures.Bsd.ClosureUpperWaveBV1

theorem Conjectures.Bsd.UpperWbMGameFork : (Conjectures.Bsd.UpperWaveBV1.WaveBMGameFork) := by
  intro ι g Q a p q ha hp hq hgp hgq
  have charge_empty :
      ∀ (r : Set (Conjectures.Bsd.HwCoreMega.M.Sample ι) → ℝ),
        Conjectures.Bsd.HwCoreMega.M.Charge r → r ∅ = 0 := by
    intro r hr
    have h := hr.split ∅ MeasurableSet.empty
    simp only [Set.inter_empty, Set.sdiff_empty] at h
    linarith
  have charge_inter :
      ∀ (r : Set (Conjectures.Bsd.HwCoreMega.M.Sample ι) → ℝ)
        (b : Set (Conjectures.Bsd.HwCoreMega.M.Sample ι)),
        Conjectures.Bsd.HwCoreMega.M.Charge r → MeasurableSet b →
        Conjectures.Bsd.HwCoreMega.M.Charge (fun s => r (s ∩ b)) := by
    intro r b hr _
    refine ⟨?_, ?_⟩
    · intro s t ht
      have e1 : (s ∩ t) ∩ b = (s ∩ b) ∩ t := by ext x; simp only [Set.mem_inter_iff]; tauto
      have e2 : (s \ t) ∩ b = (s ∩ b) \ t := by ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
      rw [e1, e2]
      exact hr.split (s ∩ b) ht
    · intro f hf
      have hm : Monotone (fun n => f n ∩ b) := fun _ _ hmn => Set.inter_subset_inter_left b (hf hmn)
      have hu : (⋃ n, f n) ∩ b = ⋃ n, (f n ∩ b) := Set.iUnion_inter b f
      rw [hu]
      exact hr.cont hm
  have charge_diff :
      ∀ (r : Set (Conjectures.Bsd.HwCoreMega.M.Sample ι) → ℝ)
        (b : Set (Conjectures.Bsd.HwCoreMega.M.Sample ι)),
        Conjectures.Bsd.HwCoreMega.M.Charge r → MeasurableSet b →
        Conjectures.Bsd.HwCoreMega.M.Charge (fun s => r (s \ b)) := by
    intro r b hr _
    refine ⟨?_, ?_⟩
    · intro s t ht
      have e1 : (s ∩ t) \ b = (s \ b) ∩ t := by ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
      have e2 : (s \ t) \ b = (s \ b) \ t := by ext x; simp only [Set.mem_sdiff]; tauto
      rw [e1, e2]
      exact hr.split (s \ b) ht
    · intro f hf
      have hm : Monotone (fun n => f n \ b) := fun _ _ hmn => Set.sdiff_subset_sdiff_left (hf hmn)
      have hu : (⋃ n, f n) \ b = ⋃ n, (f n \ b) := Set.iUnion_sdiff b f
      rw [hu]
      exact hr.cont hm
  have charge_add :
      ∀ (r₁ r₂ : Set (Conjectures.Bsd.HwCoreMega.M.Sample ι) → ℝ),
        Conjectures.Bsd.HwCoreMega.M.Charge r₁ → Conjectures.Bsd.HwCoreMega.M.Charge r₂ →
        Conjectures.Bsd.HwCoreMega.M.Charge (fun s => r₁ s + r₂ s) := by
    intro r₁ r₂ h1 h2
    refine ⟨?_, ?_⟩
    · intro s t ht
      have s1 := h1.split s ht
      have s2 := h2.split s ht
      linarith
    · intro f hf
      exact (h1.cont hf).add (h2.cont hf)
  let CanSplit : Set (Conjectures.Bsd.HwCoreMega.M.Sample ι) → Prop := fun b =>
    MeasurableSet b ∧
      ∀ r₁ r₂ : Set (Conjectures.Bsd.HwCoreMega.M.Sample ι) → ℝ,
        Conjectures.Bsd.HwCoreMega.M.Charge r₁ → Conjectures.Bsd.HwCoreMega.M.Charge r₂ →
        g.Gets Q r₁ → g.Gets Q r₂ →
        g.Gets Q (fun s => r₁ (s ∩ b) + r₂ (s \ b))
  have cs_empty : CanSplit ∅ := by
    refine ⟨MeasurableSet.empty, fun r₁ r₂ h1 _ _ h2g h hQ => ?_⟩
    simp only [Set.inter_empty, Set.sdiff_empty, charge_empty r₁ h1, zero_add]
    exact h2g h hQ
  have cs_compl : ∀ b, CanSplit b → CanSplit bᶜ := by
    intro b ⟨hbm, hb⟩
    refine ⟨hbm.compl, fun r₁ r₂ h1 h2 h1g h2g h hQ => ?_⟩
    have e1 : h.event ∩ bᶜ = h.event \ b := rfl
    have e2 : h.event \ bᶜ = h.event ∩ b := by ext x; simp
    dsimp only
    rw [e1, e2, add_comm]
    exact hb r₂ r₁ h2 h1 h2g h1g h hQ
  have cs_union : ∀ b₁ b₂, CanSplit b₁ → CanSplit b₂ → CanSplit (b₁ ∪ b₂) := by
    intro b₁ b₂ ⟨h1m, h1s⟩ ⟨h2m, h2s⟩
    refine ⟨h1m.union h2m, fun r₁ r₂ h1 h2 h1g h2g h hQ => ?_⟩
    let r : Set (Conjectures.Bsd.HwCoreMega.M.Sample ι) → ℝ := fun s => r₁ (s ∩ b₂) + r₂ (s \ b₂)
    have hr : Conjectures.Bsd.HwCoreMega.M.Charge r :=
      charge_add _ _ (charge_inter r₁ b₂ h1 h2m) (charge_diff r₂ b₂ h2 h2m)
    have hrg : g.Gets Q r := h2s r₁ r₂ h1 h2 h1g h2g
    have hstep := h1s r₁ r h1 hr h1g hrg h hQ
    have hsp := h1.split (h.event ∩ (b₁ ∪ b₂)) h1m
    have e1 : (h.event ∩ (b₁ ∪ b₂)) ∩ b₁ = h.event ∩ b₁ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
    have e2 : (h.event ∩ (b₁ ∪ b₂)) \ b₁ = (h.event \ b₁) ∩ b₂ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]; tauto
    have e3 : (h.event \ b₁) \ b₂ = h.event \ (b₁ ∪ b₂) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union]; tauto
    rw [e1, e2] at hsp
    have heq : r₁ (h.event ∩ (b₁ ∪ b₂)) + r₂ (h.event \ (b₁ ∪ b₂)) =
        r₁ (h.event ∩ b₁) + r (h.event \ b₁) := by
      dsimp only [r]
      rw [e3]
      linarith
    dsimp only
    rw [heq]
    exact hstep
  have cs_iUnion :
      ∀ f : ℕ → Set (Conjectures.Bsd.HwCoreMega.M.Sample ι),
        (∀ n, CanSplit (f n)) → CanSplit (⋃ n, f n) := by
    intro f hf
    let F : ℕ → Set (Conjectures.Bsd.HwCoreMega.M.Sample ι) :=
      fun n => Nat.rec ∅ (fun k acc => acc ∪ f k) n
    have hF_cs : ∀ n, CanSplit (F n) := fun n => by
      induction n with
      | zero => exact cs_empty
      | succ k ih => exact cs_union (F k) (f k) ih (hf k)
    have hF_mono : Monotone F := monotone_nat_of_le_succ fun _ => Set.subset_union_left
    have hF_eq : (⋃ n, F n) = ⋃ n, f n := by
      ext x; constructor
      · rintro ⟨_, ⟨n, rfl⟩, hx⟩
        induction n with
        | zero => exact False.elim hx
        | succ k ih =>
          rcases hx with hx | hx
          · exact ih hx
          · exact Set.mem_iUnion.mpr ⟨k, hx⟩
      · rintro ⟨_, ⟨k, rfl⟩, hx⟩
        exact Set.mem_iUnion.mpr ⟨k + 1, Or.inr hx⟩
    refine ⟨MeasurableSet.iUnion fun n => (hf n).1, fun r₁ r₂ h1 h2 h1g h2g h hQ => ?_⟩
    have hm_inter : Monotone (fun n => h.event ∩ F n) :=
      fun _ _ hmn => Set.inter_subset_inter_right h.event (hF_mono hmn)
    have hu_inter : (⋃ n, h.event ∩ F n) = h.event ∩ ⋃ n, f n := by
      rw [← Set.inter_iUnion, hF_eq]
    have ht1 : Filter.Tendsto (fun n => r₁ (h.event ∩ F n)) Filter.atTop
        (nhds (r₁ (h.event ∩ ⋃ n, f n))) := by
      rw [← hu_inter]; exact h1.cont hm_inter
    have ht2 : Filter.Tendsto (fun n => r₂ (h.event \ F n)) Filter.atTop
        (nhds (r₂ (h.event \ ⋃ n, f n))) := by
      have heq : ∀ n, r₂ (h.event \ F n) = r₂ h.event - r₂ (h.event ∩ F n) := by
        intro n; linarith [h2.split h.event (hF_cs n).1]
      have heq_lim : r₂ (h.event \ ⋃ n, f n) = r₂ h.event - r₂ (h.event ∩ ⋃ n, f n) := by
        linarith [h2.split h.event (MeasurableSet.iUnion fun n => (hf n).1)]
      simp_rw [heq, heq_lim]
      exact tendsto_const_nhds.sub (by rw [← hu_inter]; exact h2.cont hm_inter)
    have ht : Filter.Tendsto (fun n => r₁ (h.event ∩ F n) + r₂ (h.event \ F n)) Filter.atTop
        (nhds (r₁ (h.event ∩ ⋃ n, f n) + r₂ (h.event \ ⋃ n, f n))) := ht1.add ht2
    exact le_of_tendsto ht (Filter.Eventually.of_forall fun n => (hF_cs n).2 r₁ r₂ h1 h2 h1g h2g h hQ)
  let ms : MeasurableSpace (Conjectures.Bsd.HwCoreMega.M.Sample ι) :=
    { MeasurableSet' := CanSplit
      measurableSet_empty := cs_empty
      measurableSet_compl := cs_compl
      measurableSet_iUnion := cs_iUnion }
  have hle : Conjectures.Bsd.HwCoreMega.M.fields Q ≤ ms := by
    refine iSup_le fun i => ?_
    change MeasurableSpace.comap (fun ω : Conjectures.Bsd.HwCoreMega.M.Sample ι => ω i.val)
      Real.measurableSpace ≤ ms
    have hreal : Real.measurableSpace =
        MeasurableSpace.generateFrom (Set.range (fun r : ℚ => Set.Ici (r : ℝ))) := by
      change borel ℝ = _
      rw [Real.borel_eq_generateFrom_Ici_rat]
      congr 1
      ext s
      simp
    rw [hreal, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro s ⟨_, ⟨r, rfl⟩, rfl⟩
    change CanSplit {ω : Conjectures.Bsd.HwCoreMega.M.Sample ι | (r : ℝ) ≤ ω i.val}
    refine ⟨measurableSet_Ici.preimage (measurable_pi_apply i.val), fun r₁ r₂ _ _ h1g h2g h hQ => ?_⟩
    have h1Q : Conjectures.Bsd.HwCoreMega.M.History.uses (⟨i.val, (r : ℝ), true⟩ :: h) Q := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact i.property
      · exact hQ x hx
    have h2Q : Conjectures.Bsd.HwCoreMega.M.History.uses (⟨i.val, (r : ℝ), false⟩ :: h) Q := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact i.property
      · exact hQ x hx
    have hp1 : r₁ (h.event ∩ {ω | (r : ℝ) ≤ ω i.val}) ≤ g.budget (⟨i.val, (r : ℝ), true⟩ :: h) :=
      h1g _ h1Q
    have hq1 : r₂ (h.event \ {ω | (r : ℝ) ≤ ω i.val}) ≤ g.budget (⟨i.val, (r : ℝ), false⟩ :: h) :=
      h2g _ h2Q
    exact (add_le_add hp1 hq1).trans (g.branch h i.val (r : ℝ))
  exact (hle a ha).2 p q hp hq hgp hgq
