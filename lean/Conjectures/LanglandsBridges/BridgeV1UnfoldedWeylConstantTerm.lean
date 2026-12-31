import Mathlib

open MeasureTheory in
lemma ct293 {G U X : Type} [Group G] [MeasurableSpace U] (μ : Measure U)
    (u : U → G) (E : X → G → ℂ) (hi : ∀ x g, Integrable (fun t => E x (u t * g)) μ) :
    ∃ ct : (G → ℂ) →ₗ[ℂ] (G → ℂ), ∀ x g, ct (E x) g = ∫ t, E x (u t * g) ∂μ := by
  let S : Submodule ℂ (G → ℂ) := ⟨⟨⟨{f | ∀ g, Integrable (fun t => f (u t * g)) μ}, fun hf hh g => (hf g).add (hh g)⟩, fun _ => integrable_zero _ _ _⟩, fun c _ hf g => (hf g).const_mul c⟩
  let L : S →ₗ[ℂ] (G → ℂ) := {
    toFun := fun f g => ∫ t, f.val (u t * g) ∂μ
    map_add' := fun f h => funext fun g => integral_add (f.property g) (h.property g)
    map_smul' := fun c f => funext fun g =>
      integral_const_mul (μ := μ) c (fun t => f.val (u t * g)) }
  obtain ⟨ct,he⟩ := L.exists_extend
  exact ⟨ct,fun x g => congrFun (LinearMap.congr_fun he (⟨E x,hi x⟩ : S)) g⟩

open MeasureTheory in
private lemma scale293 {A : Type} [MeasurableSpace A] (m : Measure A) (S : Set A)
    (_hS : MeasurableSet S) (F H : A → ℂ) (c : ℝ) (v : ℂ) (θ : A → A) (hc : 0 < c)
    (hi : Integrable F m)
    (ht : Measurable θ ∧ Measure.map θ (m.restrict S) = ENNReal.ofReal c • m.restrict S)
    (he : ∀ᵐ p ∂(m.restrict S), H p = v * F (θ p)) :
    (∫ p in S, H p ∂m) = ((c:ℂ)*v) * ∫ p in S, F p ∂m := by
  have hf : AEStronglyMeasurable F (Measure.map θ (m.restrict S)) := by
    rw [ht.2]
    exact hi.restrict.aestronglyMeasurable.smul_measure (ENNReal.ofReal c)
  rw [integral_congr_ae he, integral_const_mul, ← integral_map ht.1.aemeasurable hf,
    ht.2, integral_smul_measure, ENNReal.toReal_ofReal hc.le, Complex.real_smul]
  ring

open MeasureTheory in
open scoped Classical in
lemma dec293 {U D : Type} [MeasurableSpace U] [Countable D]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    (μ : Measure U) [IsProbabilityMeasure μ] (o : D) (b : ℕ)
    (tag : D → Option (Fin b)) (T : D × U → ℂ) (v : ℂ) :
    let m := (Measure.count : Measure D).prod μ
    tag o = none → (∀ t, T (o,t) = v) → Integrable T m →
    ((∫ p, (if tag p.1 = none ∧ p.1 ≠ o then T p else 0) ∂m) = 0) →
    (∫ p, T p ∂m) = v + ∑ i : Fin b, ∫ p, (if tag p.1 = some i then T p else 0) ∂m := by
  intro m ho ht hi hz
  let A := ({o} : Set D) ×ˢ (Set.univ : Set U)
  let f := A.indicator (fun _ => v)
  let g := fun p : D × U => if tag p.1 = none ∧ p.1 ≠ o then T p else 0
  let C := fun i : Fin b => fun p : D × U => if tag p.1 = some i then T p else 0
  have ha : MeasurableSet A := (measurableSet_singleton o).prod MeasurableSet.univ
  have hma : m A = 1 := by simp [m, A, Measure.prod_prod]
  have hf : Integrable f m := by
    have eq : f = A.indicator T := by
      ext1 p
      by_cases hp : p ∈ A
      · rw [show f p = v from Set.indicator_of_mem hp _, Set.indicator_of_mem hp]
        rcases p with ⟨d,t⟩
        have hd : d = o := hp.1
        subst d
        exact (ht t).symm
      · simp [f, hp]
    rw [eq]
    exact hi.indicator ha
  have hf' : (∫ p, f p ∂m) = v := by
    dsimp [f]
    rw [integral_indicator ha, setIntegral_const]
    simp [Measure.real, hma]
  have hint (P : D → Prop) [DecidablePred P] : Integrable (fun p => if P p.1 then T p else 0) m := by
    have hiP := hi.indicator (measurable_fst (Set.to_countable {x | P x}).measurableSet)
    apply hiP.congr
    apply Filter.Eventually.of_forall
    intro p
    by_cases h : P p.1 <;> simp [Set.indicator, h]
  have hg : Integrable g m := hint (fun x => tag x = none ∧ x ≠ o)
  have hc : ∀ i ∈ Finset.univ, Integrable (C i) m := fun i _ => hint (fun x => tag x = some i)
  have he (p : D × U) : T p = f p + g p + ∑ i, C i p := by
    rcases p with ⟨d,t⟩
    by_cases hd : d = o
    · subst d
      simp [f, A, g, C, ho, ht]
    cases h : tag d with
    | none => simp [f, A, g, C, hd, h]
    | some i => simp [f, A, g, C, hd, h]
  calc
    _ = ∫ p, (f p + g p + ∑ i, C i p) ∂m := integral_congr_ae (Filter.Eventually.of_forall he)
    _ = _ := by
      change (∫ p, (f p + g p + ∑ i, C i p) ∂m) = v + ∑ i, ∫ p, C i p ∂m
      change (∫ p, g p ∂m) = 0 at hz
      have hfg : Integrable (fun p => f p + g p) m := hf.add hg
      rw [integral_add hfg (integrable_finsetSum _ hc), integral_finsetSum _ hc]
      rw [integral_add hf hg, hf', hz, add_zero]

open MeasureTheory
set_option maxHeartbeats 3000000 in

theorem Conjectures.LanglandsBridges.BridgeV1UnfoldedWeylConstantTerm : (by
  classical
  exact
    ∀ (G U D X Z : Type) [Group G] [MeasurableSpace U] [Countable D]
      [MeasurableSpace D] [MeasurableSingletonClass D]
      (μ : MeasureTheory.Measure U) [MeasureTheory.IsProbabilityMeasure μ]
      (u : U → G) (δ : D → G) (o : D) (b : ℕ)
      (tag : D → Option (Fin b)) (z : Z → G)
      (F : X → G → ℂ) (mu : X → Z → ℂ) (nu : X → Fin b → Z → ℂ)
      (c : Fin b → Z → ℝ) (θ : Fin b → Z → D × U → D × U),
      let m := (MeasureTheory.Measure.count : MeasureTheory.Measure D).prod μ
      let mass := fun i => m.restrict {p | tag p.1 = some i}
      let term := fun x g (p : D × U) => F x (δ p.1 * (u p.2 * g))
      let cell := fun i x g (p : D × U) =>
        if tag p.1 = some i then term x g p else 0
      let E := fun x g => ∑' d, F x (δ d * g)
      tag o = none →
      (∀ x g t, term x g (o,t) = F x g) →
      (∀ x g, MeasureTheory.Integrable (term x g) m) →
      (∀ x g, (∫ p, (if tag p.1 = none ∧ p.1 ≠ o then term x g p else 0) ∂m) = 0) →
      (∀ x a g, F x (z a * g) = mu x a * F x g) →
      (∀ i a, 0 < c i a) →
      (∀ i a, Measurable (θ i a) ∧ MeasureTheory.Measure.map (θ i a) (mass i) = ENNReal.ofReal (c i a) • mass i) →
      (∀ i a x g, ∀ᵐ p ∂(mass i),
        term x (z a * g) p = nu x i a * term x g (θ i a p)) →
      ∃ (ct : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (w : X → Fin b → G → ℂ),
        (∀ x g, ct (E x) g = ∫ t, E x (u t * g) ∂μ) ∧
        (∀ x, ct (E x) = F x + ∑ i, w x i) ∧
        (∀ x i g, w x i g = ∫ p, cell i x g p ∂m) ∧
        (∀ x i a g, w x i (z a * g) = ((c i a : ℂ) * nu x i a) * w x i g) ∧
        ∀ x a g, (ct (E x) - ∑ i, w x i) (z a * g) =
          mu x a * (ct (E x) - ∑ i, w x i) g) := by
  classical
  intro G U D X Z _ _ _ _ _ μ _ u δ o b tag z F mu nu c θ m mass term cell E ho ht hi hv hmu hc hθ hs
  have eq (x g) : (fun t => ∫ d, term x g (d,t) ∂Measure.count) =ᵐ[μ]
      (fun t => E x (u t * g)) := by
    filter_upwards [(hi x g).prod_left_ae] with t h
    rw [integral_countable h]
    simp [measureReal_def,E,term]
  obtain ⟨ct,hct⟩ := ct293 μ u E (fun x g => (hi x g).integral_prod_right.congr (eq x g))
  let w := fun x i g => ∫ p, cell i x g p ∂m
  have he (x) : ct (E x) = F x + ∑ i, w x i := by
    funext g
    rw [hct,← integral_congr_ae (eq x g),← integral_prod_symm _ (hi x g),Pi.add_apply,Finset.sum_apply]
    exact dec293 μ o b tag (term x g) (F x g) ho (ht x g) (hi x g) (hv x g)
  refine ⟨ct,w,hct,he,fun _ _ _ => rfl,?_,?_⟩
  · intro x i a g
    let S := {p : D × U | tag p.1 = some i}
    have hS : MeasurableSet S := (Set.to_countable {d | tag d = some i}).measurableSet.preimage measurable_fst
    have H (y) : w x i y = ∫ p in S, term x y p ∂m := by
      rw [← integral_indicator hS]
      unfold w
      apply integral_congr_ae
      filter_upwards with p
      by_cases h : tag p.1 = some i <;> simp [Set.indicator, S, cell, h]
    rw [H,H]
    exact scale293 m S hS _ _ _ _ _ (hc i a) (hi x g) (hθ i a) (hs i a x g)
  · intro x a g
    rw [he,add_sub_cancel_right,hmu]
