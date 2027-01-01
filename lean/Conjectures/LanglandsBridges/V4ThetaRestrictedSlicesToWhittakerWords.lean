import Mathlib

open MeasureTheory
set_option maxHeartbeats 7000000 in

theorem Conjectures.LanglandsBridges.V4ThetaRestrictedSlicesToWhittakerWords : (by
  classical
  exact
    ∀ (I A M : Type) [TopologicalSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
      [AddCommGroup M] [Module ℂ M] (U : Set I)
      (X : I → Type) [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
      [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
      (Y : I → Type) [∀ i, MeasurableSpace (Y i)]
      (μ : MeasureTheory.Measure A) [MeasureTheory.IsFiniteMeasureOnCompacts μ]
      (ν : ∀ i, MeasureTheory.Measure (X i)) [∀ i, MeasureTheory.SigmaFinite (ν i)]
      (τ : ∀ i, MeasureTheory.Measure (Y i)) [∀ i, MeasureTheory.SigmaFinite (τ i)]
      (coord : ∀ i, A → X i) (C : ∀ i, Set (X i)) (split : ∀ i, A ≃ᵐ X i × Y i)
      (H : I → Type) [∀ i, Monoid (H i)] (χ : ∀ i, H i →* ℂ)
      (κ : ∀ i, H i → X i → ℂ) (W : A → ℂ) (w c : ℂ)
      (Θ : (∀ i, H i) → M) (L : M →ₗ[ℂ] ℂ) (T : ∀ i, H i →* Module.End ℂ M),
    let box := fun (D : ∀ i, Set (X i)) => {x : A | ∀ i, coord i x ∈ D i}
    let support := fun h : (∀ i, H i) => {i | h i ≠ 1}
    let good := fun h => (support h).Finite ∧ support h ⊆ U
    let addAt := fun (h : ∀ i, H i) (i : I) (a : H i) => Function.update h i (a * h i)
    let kernel := fun (s : Finset I) (h : ∀ i, H i) (x : A) =>
      if ∀ i ∉ s, coord i x ∈ C i then W x * ∏ i ∈ s, κ i (h i) (coord i x) else 0
    let sites := Σ i : U, H i.val
    let op := fun u : sites => T u.1.val u.2
    let val := fun u : sites => χ u.1.val u.2
    (∀ i, Continuous (coord i)) → (∀ x : A, {i | coord i x ∉ C i}.Finite) →
    (∀ i, IsCompact (C i) ∧ IsOpen (C i)) →
    (∀ D : ∀ i, Set (X i), (∀ i, IsCompact (D i)) → {i | D i ≠ C i}.Finite → IsCompact (box D)) →
    μ (box C) ≠ 0 → Continuous W → w ≠ 0 → c ≠ 0 → (∀ x ∈ box C, W x = w) →
    (∀ i a, Continuous (κ i a) ∧ HasCompactSupport (κ i a)) →
    (∀ i, κ i 1 = (C i).indicator (fun _ => (1 : ℂ))) →
    (∀ i ∈ U, MeasureTheory.MeasurePreserving (split i) μ ((ν i).prod (τ i))) →
    (∀ i ∈ U, ∀ x y, coord i ((split i).symm (x,y)) = x) →
    (∀ i ∈ U, ∀ j, j ≠ i → ∀ x x' y, coord j ((split i).symm (x,y)) = coord j ((split i).symm (x',y))) →
    (∀ i ∈ U, ∀ a : H i, ∀ᵐ y ∂(τ i),
      (∫ x, W ((split i).symm (x,y)) * κ i a x ∂(ν i)) =
        χ i a * (∫ x, W ((split i).symm (x,y)) * κ i 1 x ∂(ν i))) →
    (∀ h, ∀ hh : good h, L (Θ h) = c * ∫ x, kernel hh.1.toFinset h x ∂μ) →
    (∀ i ∈ U, ∀ (a : H i) h, good h → T i a (Θ h) = Θ (addAt h i a)) →
    (∀ h, good h → ∀ s : Finset I, support h ⊆ (s : Set I) →
      MeasureTheory.Integrable (kernel s h) μ ∧
      L (Θ h) = c * (∫ x, kernel s h x ∂μ) ∧
      L (Θ h) = (∏ i ∈ s, χ i (h i)) * (c * w * (μ (box C)).toReal)) ∧
    L (Θ 1) ≠ 0 ∧
    (∀ l : List sites, L ((l.map op).prod (Θ 1)) = (l.map val).prod * L (Θ 1)) ∧
    ∀ (S : Finset ℕ) (b : ℕ → ℂ) (l : ℕ → List sites),
      (∑ i ∈ S, b i • (List.map op (l i)).prod (Θ 1)) = 0 →
        ∑ i ∈ S, b i * (List.map val (l i)).prod = 0) := by
  classical
  intro I A M _ _ _ _ _ _ U X _ _ _ _ Y _ μ _ ν _ τ _ coord C split H _ χ κ W w c Θ L T
  intro box support good addAt kernel sites op val hco _ hC hb hm hw hn hc he hk h1 hp hx hy hslice hint hop
  obtain ⟨x₀,_⟩ := nonempty_of_measure_ne_zero hm
  have compact : IsCompact (box C) :=
    hb C (fun i => (hC i).1) (by simp)
  have int (s : Finset I) (h : ∀ i, H i) : Integrable (kernel s h) μ := by
    let D := fun i => if i ∈ s then tsupport (κ i (h i)) else C i
    have cp : IsCompact (box D) := by
      apply hb
      · intro i
        unfold D
        split
        · exact (hk _ _).2.isCompact
        · exact (hC i).1
      · apply s.finite_toSet.subset
        intro i (hi : D i ≠ C i)
        by_contra hh
        exact hi (if_neg hh)
    let F := fun x => W x * ∏ i ∈ s, κ i (h i) (coord i x)
    have cf : Continuous F := hw.mul (continuous_finsetProd _ fun i _ => (hk i (h i)).1.comp (hco i))
    have eq : kernel s h = (box D).indicator F := by
      funext x
      by_cases hx : x ∈ box D
      · rw [Set.indicator_of_mem hx]
        exact if_pos fun i hi => by simpa [D,hi] using (show coord i x ∈ D i from hx i)
      · rw [Set.indicator_of_notMem hx]
        unfold kernel
        split
        · rename_i htail
          by_contra hne
          apply hx
          intro i
          by_cases hi : i ∈ s
          · simp only [D,hi,↓reduceIte]
            apply subset_tsupport
            intro h0
            exact hne (by rw [Finset.prod_eq_zero hi (show κ i (h i) (coord i x) = 0 from h0),mul_zero])
          · simpa [D,hi] using htail i hi
        · rfl
    rw [eq]
    exact (integrable_indicator_iff cp.measurableSet).mpr (cf.continuousOn.integrableOn_compact cp)
  have grow (s : Finset I) (i : I) (hi : i ∉ s) (h : ∀ i, H i) (e : h i = 1) :
      kernel (insert i s) h = kernel s h := by
    funext x
    have eq : (∀ j ∉ s, coord j x ∈ C j) ↔
        (∀ j ∉ insert i s, coord j x ∈ C j) ∧ coord i x ∈ C i := by
      constructor
      · intro h
        exact ⟨fun j hj => h j (fun h => hj (Finset.mem_insert_of_mem h)), h _ hi⟩
      · rintro ⟨hh,h⟩ j hj
        by_cases ji : j = i
        · subst j; exact h
        exact hh _ (by simp [ji,hj])
    unfold kernel
    by_cases ht : ∀ j ∉ insert i s, coord j x ∈ C j
    · by_cases hix : coord i x ∈ C i <;> simp [eq,ht,hix,Finset.prod_insert hi,e,h1,Set.indicator]
    · rw [if_neg ht,if_neg (fun g => ht (eq.mp g).1)]
  have extend (h) (hh : good h) (s : Finset I) (hs : support h ⊆ (s : Set I)) :
      L (Θ h) = c * ∫ x, kernel s h x ∂μ := by
    let t := hh.1.toFinset
    have sub : t ⊆ s := fun i hi => hs (by simpa [t] using hi)
    rw [hint h hh]
    suffices kernel t h = kernel s h by rw [this]
    have aux (u : Finset I) : kernel (u ∪ t) h = kernel t h := by
      induction u using Finset.induction_on with
      | empty => simp
      | @insert i u hi ih =>
        rw [Finset.insert_union]
        by_cases hv : i ∈ u ∪ t
        · rw [Finset.insert_eq_of_mem hv,ih]
        have ei : h i = 1 := by
          by_contra he
          exact hv (Finset.mem_union_right _ (by simpa [t] using (show i ∈ support h from he)))
        rw [grow _ _ hv _ ei,ih]
    simpa only [Finset.union_eq_left.mpr sub] using (aux s).symm
  have evals (h : ∀ i, H i) (s : Finset I) (hs : (s : Set I) ⊆ U) :
      (∫ x, kernel s h x ∂μ) = (∏ i ∈ s, χ i (h i)) * (w * (μ (box C)).toReal) := by
    induction s using Finset.induction_on with
    | empty =>
      have eq : kernel ∅ h = (box C).indicator (fun _ => w) := by
        funext x
        by_cases hx : x ∈ box C
        · rw [Set.indicator_of_mem hx]
          simp [kernel, he x hx,show ∀ i, coord i x ∈ C i from hx]
        · rw [Set.indicator_of_notMem hx]
          simp [kernel,show ¬∀ i, coord i x ∈ C i from hx]
      rw [eq,integral_indicator_const _ compact.measurableSet]
      simp [Measure.real,Complex.real_smul,mul_comm]
    | @insert i s hi ih =>
      have iu := hs (Finset.mem_insert_self i s)
      have su : (s : Set I) ⊆ U := fun j hj => hs (Finset.mem_insert_of_mem hj)
      let t := insert i s
      let h' := Function.update h i (1 : H i)
      have out (j) (hj : j ∈ s) : j ≠ i := fun e => hi (e ▸ hj)
      have eq : kernel t h' = kernel s h := by
        rw [grow s i hi h' (Function.update_self ..)]
        funext x
        unfold kernel
        congr 1
        · congr 1
          exact Finset.prod_congr rfl fun j hj => by simp [h',Function.update_of_ne (out j hj)]
      let b := coord i x₀
      let rest := fun y : Y i =>
        if ∀ j ∉ t, coord j ((split i).symm (b,y)) ∈ C j then
          ∏ j ∈ s, κ j (h j) (coord j ((split i).symm (b,y))) else 0
      have factor (l : ∀ j, H j) (hl : ∀ j ∈ s, l j = h j) (y : Y i) (x : X i) :
          kernel t l ((split i).symm (x,y)) =
          W ((split i).symm (x,y)) * κ i (l i) x * rest y := by
        have same j (hj : j ≠ i) := hy i iu j hj x b y
        have cond : (∀ j ∉ t, coord j ((split i).symm (x,y)) ∈ C j) ↔
            (∀ j ∉ t, coord j ((split i).symm (b,y)) ∈ C j) := by
          apply forall_congr'
          intro j
          apply forall_congr'
          intro hj
          rw [same j (fun e => hj (e.symm ▸ Finset.mem_insert_self i s))]
        have pro : (∏ j ∈ s, κ j (l j) (coord j ((split i).symm (x,y)))) =
            ∏ j ∈ s, κ j (h j) (coord j ((split i).symm (b,y))) :=
          Finset.prod_congr rfl fun j hj => by rw [same j (out j hj), hl j hj]
        unfold kernel rest
        simp only [cond]
        split
        · rw [Finset.prod_insert hi,pro,hx i iu, mul_assoc]
        · rw [mul_zero]
      have fub (l : ∀ j, H j) :
          (∫ x, kernel t l x ∂μ) =
            ∫ y, ∫ x, kernel t l ((split i).symm (x,y)) ∂(ν i) ∂(τ i) := by
        have mp := (hp i iu).symm
        rw [← mp.integral_comp' (kernel t l)]
        exact integral_prod_symm _ ((mp.integrable_comp_emb (split i).symm.measurableEmbedding).mpr (int _ _))
      have fac : (∫ x, kernel t h x ∂μ) = χ i (h i) * ∫ x, kernel t h' x ∂μ := by
        rw [fub,fub,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hslice i iu (h i)] with y hy
        have lt : ∀ j ∈ s, h' j = h j := fun j hj => Function.update_of_ne (out j hj) .. 
        simp only [factor h (fun _ _ => rfl), factor h' lt, show h' i = 1 from Function.update_self ..,
          integral_mul_const,hy]
        rw [mul_assoc]
      rw [fac,eq,ih su,Finset.prod_insert hi,mul_assoc]
  let K := c * w * (μ (box C)).toReal
  have formula (h) (hh : good h) (s : Finset I) (hs : support h ⊆ (s : Set I)) :
      L (Θ h) = (∏ i ∈ s, χ i (h i)) * K := by
    let t := hh.1.toFinset
    have sub : t ⊆ s := fun i hi => hs (by simpa [t] using hi)
    have q : (t : Set I) ⊆ U := by simpa [t] using hh.2
    have prod : (∏ i ∈ t, χ i (h i)) = ∏ i ∈ s, χ i (h i) := by
      refine Finset.prod_subset sub ?_
      intro i _ hi
      have e : h i = 1 := by simpa [t,support] using hi
      rw [e,map_one]
    rw [hint h hh,evals h t q,prod]
    unfold K
    ring
  have base : good 1 := by simp [good,support]
  have one : L (Θ 1) = K := by simpa using formula 1 base ∅ (by simp [support])
  have nz : L (Θ 1) ≠ 0 := by
    have nn := ENNReal.toReal_ne_zero.mpr ⟨hm,compact.measure_lt_top.ne⟩
    rw [one]
    unfold K
    exact mul_ne_zero (mul_ne_zero hc hn) (by exact_mod_cast nn)
  have words (l : List sites) : ∃ h, good h ∧
      (l.map op).prod (Θ 1) = Θ h ∧ L (Θ h) = (l.map val).prod * L (Θ 1) := by
    induction l with
    | nil => exact ⟨1,base,rfl,by simp⟩
    | cons u l ih =>
      obtain ⟨h,hh,eq,ev⟩ := ih
      let i := u.1.val
      let a := u.2
      let b := addAt h i a
      have eqb (j) (hj : j ≠ i) : b j = h j := Function.update_of_ne hj ..
      have sb : support b ⊆ insert i (support h) := by
        intro j hj
        by_cases ji : j = i
        · exact Or.inl ji
        exact Or.inr (show h j ≠ 1 by rw [← eqb j ji]; exact hj)
      have gb : good b := ⟨(hh.1.insert i).subset sb,sb.trans (Set.insert_subset u.1.property hh.2)⟩
      refine ⟨b,gb,?_,?_⟩
      · rw [List.map_cons,List.prod_cons,Module.End.mul_apply,eq]
        exact hop i u.1.property a h hh
      · let t := hh.1.toFinset.erase i
        have ni : i ∉ t := Finset.notMem_erase _ _
        have sub : support h ⊆ (↑(insert i t) : Set I) := by
          intro j hj
          by_cases e : j = i <;> simp [t,hj,e]
        have sub' : support b ⊆ (↑(insert i t) : Set I) :=
          sb.trans (Set.insert_subset (Finset.mem_insert_self i t) sub)
        have same : (∏ j ∈ t, χ j (b j)) = ∏ j ∈ t, χ j (h j) :=
          Finset.prod_congr rfl fun j hj => by rw [eqb j (Finset.mem_erase.mp hj).1]
        rw [List.map_cons,List.prod_cons,mul_assoc,← ev,formula b gb _ sub',formula h hh _ sub,
          Finset.prod_insert ni,Finset.prod_insert ni,same,
          show b i = a * h i from Function.update_self .., map_mul]
        simp only [mul_assoc]
        rfl
  have lval (l : List sites) : L ((l.map op).prod (Θ 1)) = (l.map val).prod * L (Θ 1) := by
    obtain ⟨h,_,e,a⟩ := words l
    rw [e,a]
  refine ⟨fun h hh s hs => ⟨int s h,extend h hh s hs,formula h hh s hs⟩,nz,lval,?_⟩
  intro S b l h
  have q := congrArg L h
  rw [map_sum,map_zero] at q
  simp only [map_smul,lval,smul_eq_mul,← mul_assoc,← Finset.sum_mul] at q
  exact (mul_eq_zero.mp q).resolve_right nz
