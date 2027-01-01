import Conjectures.EdgePublic.FerroTrueOrbitDensity.Basic

noncomputable section

namespace FTOD

open Filter MeasureTheory
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {π : Ω → Equiv.Perm Z}

theorem measurable_pow (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) (x y : Z) (j : ℕ) :
    MeasurableSet {ω | (π ω ^ j) x = y} := by
  induction j generalizing y with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply]
    exact MeasurableSet.const _
  | succ j ih =>
    have he : {ω | (π ω ^ (j+1)) x = y} =
        ⋃ z : Z, {ω | (π ω ^ j) x = z} ∩ {ω | π ω z = y} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        pow_succ', Equiv.Perm.mul_apply]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => e.symm ▸ h⟩
    rw [he]
    exact MeasurableSet.iUnion fun z => (ih z).inter (hm z y)

theorem measurable_alive (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) (z : Z) (k : ℕ) :
    MeasurableSet {ω | Alive (π ω) z k} := by
  unfold Alive
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => (measurable_pow hm z z j).compl

theorem measurable_esc (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) (z : Z) :
    MeasurableSet {ω | Esc (π ω) z} := by
  unfold Esc
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (measurable_pow hm z z j).compl

theorem md_ne_eventually {x y : Z} (hxy : x ≠ y) :
    ∀ᶠ l : ℕ in atTop, md l x ≠ md l y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  filter_upwards [eventually_ge_atTop (y i - x i).natAbs] with l hl
  intro h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) (l+3)).mp (congrFun h i)
  have hle := Nat.le_of_dvd (show 0 < (y i - x i).natAbs by omega)
    (Int.natAbs_dvd_natAbs.mpr hd)
  omega

section

variable {ι : Type} [Fintype ι]

def orbitTrace {A : Type} (u : ι → A) (k : ℕ) (σ : Equiv.Perm A) :
    ι × Fin (k+1) → A := fun ij => (σ ^ ij.2.val) (u ij.1)

def traceSites (u : ι → Z) (k : ℕ) (ρ : Equiv.Perm Z) : Finset Z :=
  Finset.univ.image (fun ij : ι × Fin k => (ρ ^ ij.2.val) (u ij.1))

theorem traceSites_iff {A : Type} (f : Z → A) (u : ι → Z) (k : ℕ)
    (ρ : Equiv.Perm Z) (σ : Equiv.Perm A) :
    (∀ y ∈ traceSites u k ρ, σ (f y) = f (ρ y)) ↔
      orbitTrace (f ∘ u) k σ = f ∘ orbitTrace u k ρ := by
  constructor
  · intro h
    have he (i : ι) (j : ℕ) (hj : j ≤ k) : (σ ^ j) (f (u i)) = f ((ρ ^ j) (u i)) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), pow_succ', Equiv.Perm.mul_apply]
        exact h _ (Finset.mem_image.mpr ⟨(i, ⟨j, hj⟩), Finset.mem_univ _, rfl⟩)
    funext ij
    exact he ij.1 ij.2.val (Nat.le_of_lt_succ ij.2.isLt)
  · intro h y hy
    obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp hy
    have h₀ : (σ ^ j.val) (f (u i)) = f ((ρ ^ j.val) (u i)) :=
      congrFun h (i, j.castSucc)
    have h₁ : (σ ^ (j.val+1)) (f (u i)) = f ((ρ ^ (j.val+1)) (u i)) :=
      congrFun h (i, j.succ)
    rw [pow_succ', Equiv.Perm.mul_apply, h₀, pow_succ', Equiv.Perm.mul_apply] at h₁
    exact h₁

theorem measurable_trace (hm : ∀ x y, MeasurableSet {ω | π ω x = y})
    (u : ι → Z) (k : ℕ) (t : ι × Fin (k+1) → Z) :
    MeasurableSet {ω | orbitTrace u k (π ω) = t} := by
  rw [show {ω | orbitTrace u k (π ω) = t} =
      ⋂ ij, {ω | orbitTrace u k (π ω) ij = t ij} by ext; simp [funext_iff]]
  exact MeasurableSet.iInter fun ij => measurable_pow hm (u ij.1) (t ij) ij.2.val

end

end FTOD

end

noncomputable section

namespace FTOD

open Filter MeasureTheory
open scoped Classical

variable {Ω ι : Type} [MeasurableSpace Ω]

private theorem cyl_fibres (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Type} [Countable A] (f : Ω → A)
    (hm : ∀ t, MeasurableSet {ω | f ω = t}) (P : A → Prop) :
    MeasurableSet {ω | P (f ω)} ∧
    HasSum (fun t : {t : A // P t ∧ t ∈ Set.range f} => (μ {ω | f ω = t.val}).toReal)
      (μ {ω | P (f ω)}).toReal := by
  let B := {t : A // P t ∧ t ∈ Set.range f}
  let G : B → Set Ω := fun t => {ω | f ω = t.val}
  have hcover : {ω | P (f ω)} = ⋃ t, G t := by
    ext ω
    simp only [Set.mem_iUnion, G, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨f ω, h, ω, rfl⟩, rfl⟩, fun ⟨t, ht⟩ => ht.symm ▸ t.property.1⟩
  have hg : Pairwise (Function.onFun Disjoint G) := by
    intro t s h
    exact Set.disjoint_left.mpr fun _ ht hs => h (Subtype.ext (Eq.trans (Eq.symm ht) hs))
  have hmg : ∀ t, MeasurableSet (G t) := fun t => hm _
  rw [hcover, measure_iUnion hg hmg, ENNReal.tsum_toReal_eq (fun t => measure_ne_top μ (G t))]
  refine ⟨MeasurableSet.iUnion hmg, ?_⟩
  have hfin : (∑' t, μ (G t)) ≠ ⊤ := by
    rw [← measure_iUnion hg hmg]
    exact measure_ne_top _ _
  exact (ENNReal.summable_toReal hfin).hasSum

private theorem cyl_atom (μ : Measure Ω) (π : Ω → Equiv.Perm Z) {β : ℝ}
    (hc : Cyl μ π β) [Fintype ι] (u : ι → Z) (k : ℕ)
    (t : ι × Fin (k+1) → Z) (ht : t ∈ Set.range (fun ω => orbitTrace u k (π ω))) :
    Tendsto (fun l => av l β (fun σ =>
      if orbitTrace (md l ∘ u) k σ = md l ∘ t then 1 else 0))
      atTop (nhds (μ {ω | orbitTrace u k (π ω) = t}).toReal) := by
  obtain ⟨ω, rfl⟩ := ht
  have he (η : Ω) : (∀ y ∈ traceSites u k (π ω), π η y = π ω y) ↔
      orbitTrace u k (π η) = orbitTrace u k (π ω) :=
    traceSites_iff id u k (π ω) (π η)
  simpa only [he, traceSites_iff] using hc (traceSites u k (π ω)) (π ω)

private theorem cyl_distinct {A : Type} (u : A → Z) (v : A → Z) (h : u ≠ v) :
    ∀ᶠ l : ℕ in atTop, md l ∘ u ≠ md l ∘ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  filter_upwards [md_ne_eventually hi] with l hl
  exact fun e => hl (congrFun e i)

private theorem cyl_sum_le {A D : Type} [DecidableEq D] (s : Finset A) (f : A → D)
    (Q : D → Prop) (hq : ∀ i ∈ s, Q (f i))
    (hi : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ f j) (y : D) :
    (∑ i ∈ s, if y = f i then (1 : ℝ) else 0) ≤ if Q y then 1 else 0 := by
  by_cases hp : ∃ i ∈ s, y = f i
  · obtain ⟨i, his, rfl⟩ := hp
    rw [Finset.sum_eq_single_of_mem i his, ite_eq_left rfl, ite_eq_left (hq i his)]
    intro j hjs hji
    exact ite_eq_right (hi i his j hjs (Ne.symm hji))
  · rw [Finset.sum_eq_zero (fun i his => ite_eq_right (fun he => hp ⟨i, his, he⟩))]
    split <;> simp

private theorem cyl_lower (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    {β : ℝ} (hb : 0 < β) (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) (hc : Cyl μ π β)
    [Fintype ι] (u : ι → Z) (k : ℕ) (P : (ι × Fin (k+1) → Z) → Prop)
    (Q : ∀ l, (ι × Fin (k+1) → X l) → Prop)
    (hp : ∀ t, P t → ∀ᶠ l : ℕ in atTop, Q l (md l ∘ t))
    (b : ℝ) (h : b < (μ {ω | P (orbitTrace u k (π ω))}).toReal) :
    ∀ᶠ l : ℕ in atTop, b < av l β (fun σ =>
      if Q l (orbitTrace (md l ∘ u) k σ) then 1 else 0) := by
  let f : Ω → ι × Fin (k+1) → Z := fun ω => orbitTrace u k (π ω)
  let B := {t : ι × Fin (k+1) → Z // P t ∧ t ∈ Set.range f}
  have ha := (cyl_fibres μ f (measurable_trace hm u k) P).2
  have hs : Tendsto (fun s : Finset B => ∑ t ∈ s, (μ {ω | f ω = t.val}).toReal)
      atTop (nhds (μ {ω | P (f ω)}).toReal) := ha
  obtain ⟨s, hs'⟩ := (hs.eventually_const_lt h).exists
  let cost : B → ℕ → ℝ := fun t l => av l β (fun σ =>
    if orbitTrace (md l ∘ u) k σ = md l ∘ t.val then 1 else 0)
  have tsum : Tendsto (fun l => ∑ t ∈ s, cost t l)
      atTop (nhds (∑ t ∈ s, (μ {ω | f ω = t.val}).toReal)) := by
    exact tendsto_finsetSum s fun t _ => cyl_atom μ π hc u k t.val t.property.2
  have hq : ∀ᶠ l : ℕ in atTop, ∀ t ∈ s, Q l (md l ∘ t.val) :=
    s.eventually_all.mpr fun t _ => hp t.val t.property.1
  have hi : ∀ᶠ l : ℕ in atTop, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → md l ∘ i.val ≠ md l ∘ j.val := by
    refine s.eventually_all.mpr fun i _ => s.eventually_all.mpr fun j _ => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hij => (hij he).elim
    filter_upwards [cyl_distinct i.val j.val (fun e => he (Subtype.ext e))] with l hl _
    exact hl
  filter_upwards [tsum.eventually_const_lt hs', hq, hi] with l hlt hql hil
  refine lt_of_lt_of_le hlt ?_
  simp only [cost, av_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (cyl_sum_le s (fun t => md l ∘ t.val)
    (Q l) hql hil (orbitTrace (md l ∘ u) k σ)) (mass_nonneg l hb σ)

private theorem cyl_not (l : ℕ) {β : ℝ} (hb : 0 < β)
    (P Q : Equiv.Perm (X l) → Prop) (hd : ∀ σ, Q σ ↔ ¬P σ) :
    av l β (fun σ => if Q σ then 1 else 0) + av l β (fun σ => if P σ then 1 else 0) = 1 := by
  rw [av_eq, av_eq, ← Finset.sum_add_distrib]
  refine Eq.trans ?_ (mass_sum l hb)
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : P σ <;> simp [hd σ, h]

/-- Every finite collection of finite orbits transfers, provided the tested
predicate is eventually unchanged on each fixed path under reduction. -/
theorem tendsto_orbit_event (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    {β : ℝ} (hb : 0 < β) (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) (hc : Cyl μ π β)
    [Fintype ι] (u : ι → Z) (k : ℕ) (P : (ι × Fin (k+1) → Z) → Prop)
    (Q : ∀ l, (ι × Fin (k+1) → X l) → Prop)
    (hp : ∀ t, ∀ᶠ l : ℕ in atTop, Q l (md l ∘ t) ↔ P t) :
    Tendsto (fun l => av l β (fun σ =>
      if Q l (orbitTrace (md l ∘ u) k σ) then 1 else 0))
      atTop (nhds (μ {ω | P (orbitTrace u k (π ω))}).toReal) := by
  refine tendsto_order.mpr ⟨cyl_lower μ π hb hm hc u k P Q
    (fun t ht => (hp t).mono fun _ h => h.mpr ht), ?_⟩
  intro b h
  have hp' (t) (ht : ¬P t) : ∀ᶠ l : ℕ in atTop, ¬Q l (md l ∘ t) :=
    (hp t).mono fun _ h => mt h.mp ht
  have hm' := (cyl_fibres μ (fun ω => orbitTrace u k (π ω)) (measurable_trace hm u k) P).1
  have h' : 1 - b < (μ {ω | ¬P (orbitTrace u k (π ω))}).toReal := by
    change 1 - b < μ.real {ω | P (orbitTrace u k (π ω))}ᶜ
    rw [measureReal_compl hm', probReal_univ]
    exact sub_lt_sub_left h _
  filter_upwards [cyl_lower μ π hb hm hc u k (fun t => ¬ P t)
    (fun l v => ¬ Q l v) hp' (1-b) h'] with l hl
  have he := cyl_not l hb (fun σ => Q l (orbitTrace (md l ∘ u) k σ))
    (fun σ => ¬ Q l (orbitTrace (md l ∘ u) k σ)) (fun _ => Iff.rfl)
  linarith only [he, hl]

end FTOD

end
