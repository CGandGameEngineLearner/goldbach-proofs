import Mathlib

namespace X475
open MeasureTheory

theorem balance : (by
  classical
  exact
    ∀ (G Q I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [PartialOrder Q] [OrderTop Q] (H : Q → Subgroup G) (J : Subgroup G)
      (Z : Q → Type),
      let Y := fun q => DoubleCoset.Quotient (H q : Set G) (J : Set G)
      let cl := fun q => DoubleCoset.mk (H q) J
      IsOpen (J : Set G) →
      ∀ (D : Q → Q → Type) [∀ p q, TopologicalSpace (D p q)]
        [∀ p q, CompactSpace (D p q)] [∀ p q, MeasurableSpace (D p q)]
        [∀ p q, BorelSpace (D p q)] [∀ p q, SecondCountableTopology (D p q)]
        (μ : ∀ p q, MeasureTheory.Measure (D p q))
        [∀ p q, MeasureTheory.IsProbabilityMeasure (μ p q)]
        (u : ∀ p q, D p q → G) (deg : ∀ q, Y q → Z q),
      (∀ p q, p ≤ q → Continuous (u p q)) →
      (∀ q t, u q q t ∈ H q) →
      (∀ p q, p ≤ q → ∀ γ ∈ H p, ∃ k : D p q → D p q,
        MeasureTheory.MeasurePreserving k (μ p q) (μ p q) ∧
        ∀ t, u p q t * γ * (u p q (k t))⁻¹ ∈ H q) →
      (∀ p q, p < q → ∃ k : D p q × D q ⊤ → D p ⊤,
        MeasureTheory.MeasurePreserving k ((μ p q).prod (μ q ⊤)) (μ p ⊤) ∧
        ∀ t s, u q ⊤ s * u p q t * (u p ⊤ (k (t,s)))⁻¹ ∈ H ⊤) →
      (∀ p q, p < q → ∀ t a, deg q (cl q (u p q t * a)) = deg q (cl q a)) →
      ∀ (n : I → ℕ) (g : ∀ i, Fin (n i) → G) (rev : I → I),
      (∀ i, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (n i)), ∀ j, (g i (e j))⁻¹*k*g i j ∈ J) →
      (∀ i, ∃ e : Fin (n i) ≃ Fin (n (rev i)), ∀ j, ∃ a : ↥J, ∃ b : ↥J,
        (g i j)⁻¹ = a.val * g (rev i) (e j) * b.val) →
      ∀ (B : Q → Type) [∀ q, MeasurableSpace (B q)]
        (ν : ∀ q, MeasureTheory.Measure (B q))
        (proj : ∀ q, G → B q) (π : ∀ q, B q → Y q) (right : ∀ q, G → B q → B q),
      let cell := fun q y => {b : B q | π q b = y}
      let mass := fun q y => (ν q (cell q y)).toReal
      (∀ q, Function.Surjective (proj q) ∧ ∀ x, π q (proj q x) = cl q x) →
      (∀ q a, MeasureTheory.MeasurePreserving (right q a) (ν q) (ν q) ∧
        ∀ x, right q a (proj q x) = proj q (x*a)) →
      (∀ q y, MeasurableSet (cell q y) ∧ 0 < ν q (cell q y) ∧ ν q (cell q y) ≠ ⊤) →
      ∀ (K : ∀ q, I → Y q → (Y q →₀ ℂ)),
        let T := fun q i (f : Y q → ℂ) (x : Y q) => Finsupp.linearCombination ℂ f (K q i x)
        (∀ q i f a, T q i f (cl q a) = ∑ j, f (cl q (a * g i j))) →
        ∀ q i x y, (mass q x : ℂ) * K q i x y = (mass q y : ℂ) * K q (rev i) y x) := by
  classical
  intro G Q I _ _ _ _ _ H J Z Y cl _ D _ _ _ _ _ μ _ u deg _ _ _ _ _
    n g rev _ hrev B _ ν proj π right cell mass hp hr hc K T hT q i x y
  let A (x y : Y q) (a : G) := cell q x ∩ (right q a ⁻¹' cell q y)
  have mA (x y : Y q) (a : G) : MeasurableSet (A x y a) :=
    (hc q x).1.inter ((hr q a).1.measurable (hc q y).1)
  have formula (i : I) (x y : Y q) :
      (mass q x : ℂ) * K q i x y = ∑ j, ((ν q).real (A x y (g i j)) : ℂ) := by
    let F (j : Fin (n i)) := (A x y (g i j)).indicator (fun _ => (1:ℂ))
    have int (j) : Integrable (F j) (ν q) :=
      (integrable_indicator_iff (mA x y _)).mpr
        (integrableOn_const (ne_top_of_le_ne_top (hc q x).2.2 (measure_mono Set.inter_subset_left)))
    have e : (cell q x).indicator (fun _ => K q i x y) =
        (fun b : B q => ∑ j, F j b) := by
      funext b
      obtain ⟨a,rfl⟩ := (hp q).1 b
      by_cases h : proj q a ∈ cell q x
      · rw [Set.indicator_of_mem h]
        have hax : cl q a = x := ((hp q).2 a).symm.trans h
        have he := hT q i (Pi.single y (1:ℂ)) a
        rw [hax] at he
        unfold T at he
        rw [Finsupp.linearCombination_single_index, smul_eq_mul, mul_one] at he
        rw [he]
        refine Finset.sum_congr rfl fun j _ => ?_
        have iffA : proj q a ∈ A x y (g i j) ↔ cl q (a * g i j) = y := by
          change (_ ∧ π q (right q (g i j) (proj q a)) = y) ↔ _
          rw [(hr q _).2, (hp q).2]
          exact and_iff_right h
        simp [Pi.single_apply, F, Set.indicator, iffA]
      · rw [Set.indicator_of_notMem h]
        exact (Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem
          (show proj q a ∉ A x y (g i j) from fun hj => h hj.1) _).symm
    calc
      _ = ∫ b, (cell q x).indicator (fun _ => K q i x y) b ∂ν q := by
        rw [integral_indicator_const _ (hc q x).1, Complex.real_smul]
        rfl
      _ = _ := by
        rw [e, integral_finsetSum _ (fun j _ => int j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold F
        rw [integral_indicator_const _ (mA _ _ _), Complex.real_smul, mul_one]
  obtain ⟨e,he⟩ := hrev i
  rw [formula, formula, ← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨a,b,hab⟩ := he j
  have eq : A x y (g i j) = right q (g i j * a.val) ⁻¹' A y x (g (rev i) (e j)) := by
    ext z
    obtain ⟨t,rfl⟩ := (hp q).1 z
    change (π q (proj q t) = x ∧ π q (right q (g i j) (proj q t)) = y) ↔
      (π q (right q (g i j * a.val) (proj q t)) = y ∧
        π q (right q (g (rev i) (e j)) (right q (g i j * a.val) (proj q t))) = x)
    simp only [(hr q _).2, (hp q).2]
    have e₁ : cl q (t * g i j) = cl q (t * (g i j * a.val)) :=
      DoubleCoset.eq.mpr ⟨1,(H q).one_mem,a.val,a.property,by group⟩
    have e₂ : cl q (t * (g i j * a.val) * g (rev i) (e j)) = cl q t :=
      DoubleCoset.eq.mpr ⟨1,(H q).one_mem,b.val,b.property,by
        rw [one_mul, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc a.val, ← hab, mul_inv_cancel, mul_one]⟩
    rw [e₁,e₂,and_comm]
  rw [eq, (hr q _).1.measureReal_preimage (mA _ _ _).nullMeasurableSet]

end X475

namespace X475

open MeasureTheory

theorem fub : (by
  classical
  exact
    ∀ (G Q I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [PartialOrder Q] [OrderTop Q] (H : Q → Subgroup G) (J : Subgroup G)
      (Z : Q → Type),
      let Y := fun q => DoubleCoset.Quotient (H q : Set G) (J : Set G)
      let cl := fun q => DoubleCoset.mk (H q) J
      IsOpen (J : Set G) →
      ∀ (D : Q → Q → Type) [∀ p q, TopologicalSpace (D p q)]
        [∀ p q, CompactSpace (D p q)] [∀ p q, MeasurableSpace (D p q)]
        [∀ p q, BorelSpace (D p q)] [∀ p q, SecondCountableTopology (D p q)]
        (μ : ∀ p q, MeasureTheory.Measure (D p q))
        [∀ p q, MeasureTheory.IsProbabilityMeasure (μ p q)]
        (u : ∀ p q, D p q → G) (deg : ∀ q, Y q → Z q),
      (∀ p q, p ≤ q → Continuous (u p q)) →
      (∀ q t, u q q t ∈ H q) →
      (∀ p q, p ≤ q → ∀ γ ∈ H p, ∃ k : D p q → D p q,
        MeasureTheory.MeasurePreserving k (μ p q) (μ p q) ∧
        ∀ t, u p q t * γ * (u p q (k t))⁻¹ ∈ H q) →
      (∀ p q, p < q → ∃ k : D p q × D q ⊤ → D p ⊤,
        MeasureTheory.MeasurePreserving k ((μ p q).prod (μ q ⊤)) (μ p ⊤) ∧
        ∀ t s, u q ⊤ s * u p q t * (u p ⊤ (k (t,s)))⁻¹ ∈ H ⊤) →
      (∀ p q, p < q → ∀ t a, deg q (cl q (u p q t * a)) = deg q (cl q a)) →
      ∀ (n : I → ℕ) (g : ∀ i, Fin (n i) → G) (rev : I → I),
      (∀ i, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (n i)), ∀ j, (g i (e j))⁻¹*k*g i j ∈ J) →
      (∀ i, ∃ e : Fin (n i) ≃ Fin (n (rev i)), ∀ j, ∃ a : ↥J, ∃ b : ↥J,
        (g i j)⁻¹ = a.val * g (rev i) (e j) * b.val) →
      ∀ (B : Q → Type) [∀ q, MeasurableSpace (B q)]
        (ν : ∀ q, MeasureTheory.Measure (B q))
        (proj : ∀ q, G → B q) (π : ∀ q, B q → Y q) (right : ∀ q, G → B q → B q),
      let cell := fun q y => {b : B q | π q b = y}
      let _mass := fun q y => (ν q (cell q y)).toReal
      (∀ q, Function.Surjective (proj q) ∧ ∀ x, π q (proj q x) = cl q x) →
      (∀ q a, MeasureTheory.MeasurePreserving (right q a) (ν q) (ν q) ∧
        ∀ x, right q a (proj q x) = proj q (x*a)) →
      (∀ q y, MeasurableSet (cell q y) ∧ 0 < ν q (cell q y) ∧ ν q (cell q y) ≠ ⊤) →
      ∀ (R : ∀ p q, Y p → (Y q →₀ ℂ)) (K : ∀ q, I → Y q → (Y q →₀ ℂ)),
        let C := fun p q (f : Y q → ℂ) (x : Y p) => Finsupp.linearCombination ℂ f (R p q x)
        let T := fun q i (f : Y q → ℂ) (x : Y q) => Finsupp.linearCombination ℂ f (K q i x)
        (∀ p q, p ≤ q → ∀ a f, C p q f (cl p a) =
          ∫ t, f (cl q (u p q t * a)) ∂(μ p q)) →
        (∀ q i f a, T q i f (cl q a) = ∑ j, f (cl q (a * g i j))) →
        (∀ p q, p < q → ∀ f, C p q (C q ⊤ f) = C p ⊤ f) ∧
        (∀ p q, p ≤ q → ∀ i f, C p q (T q i f) = T p i (C p q f))) := by
  classical
  intro G Q I _ _ _ _ _ H J Z Y cl ho D _ _ _ _ _ μ _ u deg hu _ _ hprod _
    n g rev _ _ B _ ν proj π right cell mass _ _ _ R K C T hC hT
  have hcont (q : Q) (f : Y q → ℂ) : Continuous (fun x : G => f (cl q x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hn := (continuous_const.mul continuous_id : Continuous (fun y : G => x⁻¹ * y))
      |>.continuousAt (x := x) (ho.mem_nhds (show x⁻¹ * x ∈ (J : Set G) by simp))
    refine (continuousAt_const (y := f (cl q x))).congr ?_
    filter_upwards [hn] with y hy
    apply congrArg f
    exact DoubleCoset.eq.mpr ⟨1, (H q).one_mem, x⁻¹ * y, hy, by simp⟩
  constructor
  · intro p q hpq f
    funext y
    obtain ⟨a,rfl⟩ : ∃ a, cl p a = y := ⟨y.out, DoubleCoset.out_eq' y⟩
    obtain ⟨k, hk, he⟩ := hprod p q hpq
    let F := fun w : D p q × D q ⊤ => f (cl ⊤ (u q ⊤ w.2 * (u p q w.1 * a)))
    let M := fun w : D p ⊤ => f (cl ⊤ (u p ⊤ w * a))
    have hF : Continuous F := (hcont ⊤ f).comp
      (((hu q ⊤ le_top).comp continuous_snd).mul
        (((hu p q hpq.le).comp continuous_fst).mul continuous_const))
    have hM : Continuous M := (hcont ⊤ f).comp ((hu p ⊤ le_top).mul continuous_const)
    have hfk : ∀ w, F w = M (k w) := by
      rintro ⟨t,s⟩
      apply congrArg f
      symm
      apply DoubleCoset.eq.mpr
      exact ⟨_, he t s, 1, J.one_mem, by group⟩
    rw [hC p q hpq.le, hC p ⊤ le_top]
    simp_rw [hC q ⊤ le_top]
    calc
      _ = ∫ w, F w ∂((μ p q).prod (μ q ⊤)) :=
        (integral_prod F (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F))).symm
      _ = ∫ w, M (k w) ∂((μ p q).prod (μ q ⊤)) := by simp_rw [hfk]
      _ = ∫ w, M w ∂μ p ⊤ := by
        rw [← hk.map_eq]
        exact (integral_map hk.measurable.aemeasurable hM.aestronglyMeasurable).symm
  · intro p q hpq i f
    funext y
    obtain ⟨a,rfl⟩ : ∃ a, cl p a = y := ⟨y.out, DoubleCoset.out_eq' y⟩
    rw [hC p q hpq, hT p i]
    simp_rw [hT q i, hC p q hpq, mul_assoc]
    apply integral_finsetSum
    intro j _
    have hh : Continuous (fun t => f (cl q (u p q t * (a * g i j)))) :=
      (hcont q f).comp ((hu p q hpq).mul continuous_const)
    exact hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end X475

namespace X475
open MeasureTheory

theorem row : (by
  classical
  exact
    ∀ (G Q I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [PartialOrder Q] [OrderTop Q] (H : Q → Subgroup G) (J : Subgroup G)
      (Z : Q → Type),
      let Y := fun q => DoubleCoset.Quotient (H q : Set G) (J : Set G)
      let cl := fun q => DoubleCoset.mk (H q) J
      IsOpen (J : Set G) →
      ∀ (D : Q → Q → Type) [∀ p q, TopologicalSpace (D p q)]
        [∀ p q, CompactSpace (D p q)] [∀ p q, MeasurableSpace (D p q)]
        [∀ p q, BorelSpace (D p q)] [∀ p q, SecondCountableTopology (D p q)]
        (μ : ∀ p q, MeasureTheory.Measure (D p q))
        [∀ p q, MeasureTheory.IsProbabilityMeasure (μ p q)]
        (u : ∀ p q, D p q → G) (deg : ∀ q, Y q → Z q),
      (∀ p q, p ≤ q → Continuous (u p q)) →
      (∀ q t, u q q t ∈ H q) →
      (∀ p q, p ≤ q → ∀ γ ∈ H p, ∃ k : D p q → D p q,
        MeasureTheory.MeasurePreserving k (μ p q) (μ p q) ∧
        ∀ t, u p q t * γ * (u p q (k t))⁻¹ ∈ H q) →
      (∀ p q, p < q → ∃ k : D p q × D q ⊤ → D p ⊤,
        MeasureTheory.MeasurePreserving k ((μ p q).prod (μ q ⊤)) (μ p ⊤) ∧
        ∀ t s, u q ⊤ s * u p q t * (u p ⊤ (k (t,s)))⁻¹ ∈ H ⊤) →
      (∀ p q, p < q → ∀ t a, deg q (cl q (u p q t * a)) = deg q (cl q a)) →
      ∀ (n : I → ℕ) (g : ∀ i, Fin (n i) → G) (rev : I → I),
      (∀ i, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (n i)), ∀ j, (g i (e j))⁻¹*k*g i j ∈ J) →
      (∀ i, ∃ e : Fin (n i) ≃ Fin (n (rev i)), ∀ j, ∃ a : ↥J, ∃ b : ↥J,
        (g i j)⁻¹ = a.val * g (rev i) (e j) * b.val) →
      ∀ (B : Q → Type) [∀ q, MeasurableSpace (B q)]
        (ν : ∀ q, MeasureTheory.Measure (B q))
        (proj : ∀ q, G → B q) (π : ∀ q, B q → Y q) (right : ∀ q, G → B q → B q),
      let cell := fun q y => {b : B q | π q b = y}
      let _mass := fun q y => (ν q (cell q y)).toReal
      (∀ q, Function.Surjective (proj q) ∧ ∀ x, π q (proj q x) = cl q x) →
      (∀ q a, MeasureTheory.MeasurePreserving (right q a) (ν q) (ν q) ∧
        ∀ x, right q a (proj q x) = proj q (x*a)) →
      (∀ q y, MeasurableSet (cell q y) ∧ 0 < ν q (cell q y) ∧ ν q (cell q y) ≠ ⊤) →
      ∃ (R : ∀ p q, Y p → (Y q →₀ ℂ)),
        let C := fun p q (f : Y q → ℂ) (x : Y p) => Finsupp.linearCombination ℂ f (R p q x)
        (∀ p q, p ≤ q → ∀ a f, C p q f (cl p a) =
          ∫ t, f (cl q (u p q t * a)) ∂(μ p q))) := by
  classical
  intro G Q I _ _ _ _ _ H J Z Y cl hJ D _ _ _ _ _ μ _ u deg hu _ hk _ _ n g rev _ _
    B _ ν proj π right cell mass _ _ _
  have hc (q : Q) : IsLocallyConstant (cl q) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hmem : ∀ᶠ y : G in nhds x, x⁻¹ * y ∈ J :=
      ((continuous_const.mul continuous_id).continuousAt :
          ContinuousAt (fun y => x⁻¹ * y) x).eventually
        (hJ.eventually_mem (by simp))
    exact hmem.mono fun y hy => (DoubleCoset.eq.mpr ⟨1,(H q).one_mem,_,hy,by simp⟩).symm
  have rr (p q : Q) (x : Y p) : ∃ r : Y q →₀ ℂ, p ≤ q → ∀ a : G, cl p a = x →
      ∀ f : Y q → ℂ, Finsupp.linearCombination ℂ f r = ∫ t, f (cl q (u p q t * a)) ∂μ p q := by
    by_cases hp : p ≤ q
    · let w := fun (a : G) (t : D p q) => cl q (u p q t * a)
      have hw (a : G) : IsLocallyConstant (w a) :=
        (hc q).comp_continuous ((hu p q hp).mul continuous_const)
      let S := (hw x.out).range_finite.toFinset
      let b := fun (y : Y q) (t : D p q) => if w x.out t = y then (1:ℂ) else 0
      have hb (y : Y q) : Continuous (b y) :=
        ((hw x.out).comp (fun z => if z = y then (1:ℂ) else 0)).continuous
      refine ⟨∑ y ∈ S, Finsupp.single y (∫ t, b y t ∂μ p q), fun _ a ha f => ?_⟩
      have hx : cl p a = cl p x.out := ha.trans (DoubleCoset.out_eq' x).symm
      obtain ⟨γ,hγ,j,hj,he⟩ := DoubleCoset.eq.mp hx
      obtain ⟨k,hm,hk'⟩ := hk p q hp γ hγ
      have heq (t : D p q) : w x.out t = w a (k t) := by
        apply Eq.symm
        apply DoubleCoset.eq.mpr
        exact ⟨_,hk' t,_,hj,by rw [he]; simp [mul_assoc]⟩
      have hfm : Continuous (fun t => f (w a t)) := ((hw a).comp f).continuous
      calc
        _ = ∑ y ∈ S, (∫ t, b y t ∂μ p q) * f y := by
          simp only [map_sum,Finsupp.linearCombination_single,smul_eq_mul]
        _ = ∑ y ∈ S, ∫ t, b y t * f y ∂μ p q := by simp_rw [integral_mul_const]
        _ = ∫ t, ∑ y ∈ S, b y t * f y ∂μ p q := by
          symm
          apply integral_finsetSum
          intro y _
          refine (integrable_const ‖f y‖).mono' ((hb y).mul continuous_const).aestronglyMeasurable ?_
          refine Filter.Eventually.of_forall fun t => ?_
          by_cases hy : w x.out t = y <;> simp [b,hy]
        _ = ∫ t, f (w a (k t)) ∂μ p q := by
          apply integral_congr_ae
          refine Filter.Eventually.of_forall fun t => ?_
          have ht : w x.out t ∈ S := (hw x.out).range_finite.mem_toFinset.mpr ⟨t,rfl⟩
          dsimp only
          rw [← heq t]
          simp [b,ite_mul,Finset.sum_ite_eq,ht]
        _ = ∫ t, f (w a t) ∂μ p q := by
          have hmap := integral_map hm.measurable.aemeasurable
            (hfm.aestronglyMeasurable (μ := (μ p q).map k))
          rw [hm.map_eq] at hmap
          exact hmap.symm
    · exact ⟨0,fun h => (hp h).elim⟩
  choose R hR using rr
  exact ⟨R,fun p q hp a f => hR p q _ hp a rfl f⟩

end X475

namespace X475

open scoped Classical

theorem point {V : Type} (y : V) (v : V →₀ ℂ) :
    Finsupp.linearCombination ℂ (fun a : V => if a = y then 1 else 0) v = v y := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add,hv,hw,Finsupp.add_apply]
  | single a b => simp [Finsupp.linearCombination_single, Finsupp.single_apply]

end X475

theorem Conjectures.LanglandsBridges.BridgeV1CompactConstantTermsAndQuotientVolumes : (by
  classical
  exact
    ∀ (G Q I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [PartialOrder Q] [OrderTop Q] (H : Q → Subgroup G) (J : Subgroup G)
      (Z : Q → Type),
      let Y := fun q => DoubleCoset.Quotient (H q : Set G) (J : Set G)
      let cl := fun q => DoubleCoset.mk (H q) J
      IsOpen (J : Set G) →
      ∀ (D : Q → Q → Type) [∀ p q, TopologicalSpace (D p q)]
        [∀ p q, CompactSpace (D p q)] [∀ p q, MeasurableSpace (D p q)]
        [∀ p q, BorelSpace (D p q)] [∀ p q, SecondCountableTopology (D p q)]
        (μ : ∀ p q, MeasureTheory.Measure (D p q))
        [∀ p q, MeasureTheory.IsProbabilityMeasure (μ p q)]
        (u : ∀ p q, D p q → G) (deg : ∀ q, Y q → Z q),
      (∀ p q, p ≤ q → Continuous (u p q)) →
      (∀ q t, u q q t ∈ H q) →
      (∀ p q, p ≤ q → ∀ γ ∈ H p, ∃ k : D p q → D p q,
        MeasureTheory.MeasurePreserving k (μ p q) (μ p q) ∧
        ∀ t, u p q t * γ * (u p q (k t))⁻¹ ∈ H q) →
      (∀ p q, p < q → ∃ k : D p q × D q ⊤ → D p ⊤,
        MeasureTheory.MeasurePreserving k ((μ p q).prod (μ q ⊤)) (μ p ⊤) ∧
        ∀ t s, u q ⊤ s * u p q t * (u p ⊤ (k (t,s)))⁻¹ ∈ H ⊤) →
      (∀ p q, p < q → ∀ t a, deg q (cl q (u p q t * a)) = deg q (cl q a)) →
      ∀ (n : I → ℕ) (g : ∀ i, Fin (n i) → G) (rev : I → I),
      (∀ i, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (n i)), ∀ j, (g i (e j))⁻¹*k*g i j ∈ J) →
      (∀ i, ∃ e : Fin (n i) ≃ Fin (n (rev i)), ∀ j, ∃ a : ↥J, ∃ b : ↥J,
        (g i j)⁻¹ = a.val * g (rev i) (e j) * b.val) →
      ∀ (B : Q → Type) [∀ q, MeasurableSpace (B q)]
        (ν : ∀ q, MeasureTheory.Measure (B q))
        (proj : ∀ q, G → B q) (π : ∀ q, B q → Y q) (right : ∀ q, G → B q → B q),
      let cell := fun q y => {b : B q | π q b = y}
      let mass := fun q y => (ν q (cell q y)).toReal
      (∀ q, Function.Surjective (proj q) ∧ ∀ x, π q (proj q x) = cl q x) →
      (∀ q a, MeasureTheory.MeasurePreserving (right q a) (ν q) (ν q) ∧
        ∀ x, right q a (proj q x) = proj q (x*a)) →
      (∀ q y, MeasurableSet (cell q y) ∧ 0 < ν q (cell q y) ∧ ν q (cell q y) ≠ ⊤) →
      ∃ (R : ∀ p q, Y p → (Y q →₀ ℂ)) (K : ∀ q, I → Y q → (Y q →₀ ℂ)),
        let C := fun p q (f : Y q → ℂ) (x : Y p) => Finsupp.linearCombination ℂ f (R p q x)
        let T := fun q i (f : Y q → ℂ) (x : Y q) => Finsupp.linearCombination ℂ f (K q i x)
        (∀ p q, p ≤ q → ∀ a f, C p q f (cl p a) =
          ∫ t, f (cl q (u p q t * a)) ∂(μ p q)) ∧
        (∀ q x, R q q x = Finsupp.single x 1) ∧
        (∀ p q, p ≤ q → ∀ x, ∑ y ∈ (R p q x).support, R p q x y = 1) ∧
        (∀ p q, p < q → ∀ x y, R p q x y ≠ 0 →
          (∀ z, R p q x z ≠ 0 → deg q y = deg q z) ∧ star (R p q x y) = R p q x y) ∧
        (∀ p q, p < q → ∀ f, C p q (C q ⊤ f) = C p ⊤ f) ∧
        (∀ q i f a, T q i f (cl q a) = ∑ j, f (cl q (a * g i j))) ∧
        (∀ p q, p ≤ q → ∀ i f, C p q (T q i f) = T p i (C p q f)) ∧
        (∀ q x, 0 < mass q x) ∧
        ∀ q i x y, (mass q x : ℂ) * K q i x y = (mass q y : ℂ) * K q (rev i) y x) := by
  classical
  intro G Q I _ _ _ _ _ H J Z Y cl hJ D _ _ _ _ _ μ _ u deg hc he hm hf hd n g rev hp hr B _ ν proj π right cell mass hj hk hl
  obtain ⟨R, hR⟩ := X475.row G Q I H J Z hJ D μ u deg hc he hm hf hd n g rev hp hr B ν proj π right hj hk hl
  let K := fun q i (x : Y q) => ∑ j, Finsupp.single (cl q (x.out * g i j)) (1:ℂ)
  have hT (q : Q) (i : I) (f : Y q → ℂ) (a : G) :
      Finsupp.linearCombination ℂ f (K q i (cl q a)) = ∑ j, f (cl q (a * g i j)) := by
    obtain ⟨v,hv,k,hk',h⟩ := DoubleCoset.mk_out_eq_mul (H q) J a
    obtain ⟨e,hg⟩ := hp i k hk'
    simp only [K, cl, map_sum, Finsupp.linearCombination_single, one_smul, h]
    apply Eq.trans _ (Equiv.sum_comp e (fun j => f (cl q (a * g i j))))
    refine Finset.sum_congr rfl fun j _ => congrArg f ?_
    symm
    exact DoubleCoset.eq.mpr ⟨v,hv,_,hg j,by group⟩
  obtain ⟨hcomp,hcomm⟩ := X475.fub G Q I H J Z hJ D μ u deg hc he hm hf hd n g rev hp hr B ν proj π right hj hk hl R K hR hT
  have hbal := X475.balance G Q I H J Z hJ D μ u deg hc he hm hf hd n g rev hp hr B ν proj π right hj hk hl K hT
  have uni (p q : Q) (l : p ≤ q) (x : Y p) (y : Y q) :
      R p q x y = ∫ t, if cl q (u p q t * x.out) = y then (1:ℂ) else 0 ∂(μ p q) := by
    have e := hR p q l x.out (fun a => if a = y then 1 else 0)
    simp only [DoubleCoset.out_eq'] at e
    exact (X475.point y _).symm.trans e
  refine ⟨R,K,hR,?_,?_,?_,hcomp,hT,hcomm,?_,hbal⟩
  · intro q x
    ext y
    have h (t) : cl q (u q q t * x.out) = x :=
      (DoubleCoset.eq.mpr ⟨_,he q t,1,J.one_mem,by simp⟩ :
       cl q x.out = cl q (u q q t * x.out)).symm.trans (DoubleCoset.out_eq' x)
    rw [uni q q le_rfl x y]
    simp [h, Finsupp.single_apply]
  · intro p q l x
    have e := hR p q l x.out (fun _ => 1)
    simp only [DoubleCoset.out_eq'] at e
    simpa [Finsupp.linearCombination_apply,Finsupp.sum] using e
  · intro p q l x y hxy
    have hd' (z) (hz : R p q x z ≠ 0) : deg q z = deg q (cl q x.out) := by
      by_contra hn
      have no (t) : cl q (u p q t * x.out) ≠ z := fun e => hn (e ▸ hd p q l t x.out)
      exact hz (by rw [uni _ _ l.le]; simp [no])
    refine ⟨fun z hz => (hd' _ hxy).trans (hd' _ hz).symm,?_⟩
    rw [uni _ _ l.le, ← starRingEnd_apply, ← integral_conj]
    simp [apply_ite]
  · exact fun q x => ENNReal.toReal_pos (hl q x).2.1.ne' (hl q x).2.2
