import Mathlib

private theorem finiteSpanValues {k X : Type} [Field k] {s : Set (X → k)}
    (h : ∀ v ∈ s, (Set.range v).Finite) (u : X → k) (hu : u ∈ Submodule.span k s) :
    (Set.range u).Finite := by
  induction hu using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => exact (Set.finite_singleton 0).subset (by rintro _ ⟨x,rfl⟩; rfl)
  | add v w _ _ hv hw =>
    exact (hv.image2 (· + ·) hw).subset (by rintro _ ⟨x,rfl⟩; exact ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩)
  | smul a v _ hv =>
    exact (hv.image (a • ·)).subset (by rintro _ ⟨x,rfl⟩; exact ⟨_,⟨x,rfl⟩,rfl⟩)

private theorem finiteSamples {k X : Type} [Field k] (P : Submodule k (X → k))
    (fg : P.FG) (hf : ∀ v ∈ P, (Set.range v).Finite) :
    ∃ S : Finset X, ∀ v ∈ P, (∀ x ∈ S, v x = 0) → v = 0 := by
  classical
  obtain ⟨t, ht⟩ := fg
  haveI : ∀ i : t, Fintype (Set.range i.val) := fun i =>
    (hf i.val (by rw [← ht]; exact Submodule.subset_span i.property)).fintype
  let p : X → (∀ i : t, Set.range i.val) := fun x i => ⟨i.val x, x, rfl⟩
  let r : Set.range p → X := fun y => y.property.choose
  refine ⟨(Set.finite_range r).toFinset, ?_⟩
  intro v hv hz
  funext x
  let y : Set.range p := ⟨p x, x, rfl⟩
  have he : p (r y) = p x := y.property.choose_spec
  suffices v (r y) = v x from this.symm.trans (hz _ ((Set.finite_range r).mem_toFinset.mpr ⟨y,rfl⟩))
  clear hz
  rw [← ht] at hv
  induction hv using Submodule.span_induction with
  | mem w hw => exact congrArg Subtype.val (congrFun he (⟨w,hw⟩ : t))
  | zero => rfl
  | add _ _ _ _ h₁ h₂ => exact congrArg₂ (· + ·) h₁ h₂
  | smul a _ _ h₁ => exact congrArg (a • ·) h₁

private theorem descendLI {E L X : Type} [Field E] [Field L] [Algebra E L]
    (n : ℕ) (u : Fin n → X → E) (hu : LinearIndependent E u) :
    LinearIndependent L (fun i x => algebraMap E L (u i x)) := by
  classical
  let b := Module.Free.chooseBasis E L
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro a ha i
  apply b.repr.injective
  ext j
  rw [map_zero, Finsupp.zero_apply]
  refine hu (fun m => b.coord j (a m)) ?_ i
  funext x
  have h := congrFun ha x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  have e := congrArg (b.coord j) h
  rw [map_sum, map_zero] at e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro m _
  rw [mul_comm (a m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem descendSpan {E L X : Type} [Field E] [Field L] [Algebra E L]
    (v : X → L) (hv : (Set.range v).Finite) (P : Submodule L (X → L))
    (h : ∀ d : L →ₗ[E] E, (fun x => algebraMap E L (d (v x))) ∈ P) : v ∈ P := by
  classical
  let b := Module.Free.chooseBasis E L
  let t := hv.toFinset.biUnion fun y => (b.repr y).support
  have he : v = ∑ i ∈ t, b i • (fun x => algebraMap E L (b.coord i (v x))) := by
    funext x
    rw [Finset.sum_apply]
    have hs : (b.repr (v x)).support ⊆ t := fun i hi =>
      Finset.mem_biUnion.mpr ⟨v x, hv.mem_toFinset.mpr ⟨x,rfl⟩, hi⟩
    have hb := b.linearCombination_repr (v x)
    rw [Finsupp.linearCombination_apply] at hb
    refine hb.symm.trans ?_
    change (∑ i ∈ (b.repr (v x)).support, b.repr (v x) i • b i) = _
    rw [Finset.sum_subset hs (by intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi, zero_smul])]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [he]
  exact P.sum_mem fun i _ => P.smul_mem _ (h (b.coord i))

private theorem latticeFinite {R E X : Type} [CommRing R] [IsNoetherianRing R]
    [IsDomain R] [Field E] [Algebra R E] [IsFractionRing R E]
    (M : Submodule R (X → E)) (S : Finset X)
    (hi : ∀ u ∈ M, ∀ x, ∃ a : R, algebraMap R E a = u x)
    (hs : ∀ u ∈ M, (∀ x ∈ S, u x = 0) → u = 0) : M.FG := by
  classical
  choose c hc using fun (u : M) (x : S) => hi u u.property x
  have inj := IsFractionRing.injective R E
  let e : M →ₗ[R] (S → R) :=
    { toFun := c
      map_add' := by
        intro u v; funext x; apply inj
        rw [hc, Pi.add_apply, map_add, hc, hc]; rfl
      map_smul' := by
        intro a u; funext x; apply inj
        simp only [hc, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        change a • (u.val x.val) = _
        rw [Algebra.smul_def] }
  have hinj : Function.Injective e := by
    intro u v huv
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hs _ (M.sub_mem u.property v.property)
    intro x hx
    exact sub_eq_zero.mpr ((hc u ⟨x,hx⟩).symm.trans
      ((congrArg (algebraMap R E) (congrFun huv ⟨x,hx⟩)).trans (hc v ⟨x,hx⟩)))
  haveI : IsNoetherian R M := isNoetherian_of_injective e hinj
  exact Module.Finite.iff_fg.mp inferInstance

theorem Conjectures.LanglandsBridges.V3LevelIntegralOrbitDescent : (by
  classical
  exact
    ∀ (R E L X G : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
      [Field E] [Algebra R E] [IsFractionRing R E] [Field L] [Algebra E L]
      [Group G] [MulAction G X] (f : X → E),
    let tr := fun (g : G) (u : X → E) (x : X) => u (g⁻¹ • x)
    let lift := fun (u : X → E) (x : X) => algebraMap E L (u x)
    let V := Submodule.span E (Set.range fun g : G => tr g f)
    let W := Submodule.span L (Set.range fun g : G => lift (tr g f))
    let fix := fun (K : Subgroup G) (u : X → E) => ∀ g ∈ K, tr g u = u
    let fixedL := fun (K : Subgroup G) (u : X → L) => ∀ g ∈ K, ∀ x, u (g⁻¹ • x) = u x
    let integral := fun (u : X → E) => ∀ x, ∃ a : R, algebraMap R E a = u x
    (Set.range f).Finite →
    (∀ (n : ℕ) (u : Fin n → X → E), LinearIndependent E u →
      LinearIndependent L (fun i => lift (u i))) ∧
    (∀ u ∈ V, (Set.range u).Finite ∧ lift u ∈ W) ∧
    ∀ K : Subgroup G,
    Submodule.FG (Submodule.span L {u | u ∈ W ∧ fixedL K u}) →
    ∃ (M : Submodule R (X → E)) (S : Finset X),
      M.FG ∧ (∀ u, u ∈ M ↔ u ∈ V ∧ fix K u ∧ integral u) ∧
      (∀ u ∈ V, fix K u → (∀ x ∈ S, u x = 0) → u = 0) ∧
      (∀ u ∈ V, fix K u → ∃ a : R, a ≠ 0 ∧ a • u ∈ M) ∧
      (∀ u ∈ W, fixedL K u → u ∈ Submodule.span L (lift '' (M : Set (X → E)))) ∧
      ∀ (n : ℕ) (g : Fin n → G) (a : Fin n → R) (u : X → E),
        u ∈ M → fix K (∑ i, a i • tr (g i) u) → (∑ i, a i • tr (g i) u) ∈ M) := by
  classical
  intro R E L X G _ _ _ _ _ _ _ _ _ _ f tr lift V W fix fixedL integral hf
  have ft : ∀ g, (Set.range (tr g f)).Finite := fun g =>
    hf.subset (by rintro _ ⟨x,rfl⟩; exact ⟨g⁻¹ • x,rfl⟩)
  have fv : ∀ u ∈ V, (Set.range u).Finite ∧ lift u ∈ W := by
    intro u hu
    refine ⟨finiteSpanValues (by rintro _ ⟨g,rfl⟩; exact ft g) u hu, ?_⟩
    induction hu using Submodule.span_induction with
    | mem v hv => obtain ⟨g,rfl⟩ := hv; exact Submodule.subset_span ⟨g,rfl⟩
    | zero => simp only [lift, Pi.zero_apply, map_zero]; exact W.zero_mem
    | add v w _ _ ih ik =>
      rw [show lift (v+w) = lift v + lift w by ext; simp [lift]]
      exact W.add_mem ih ik
    | smul a v _ ih =>
      rw [show lift (a • v) = algebraMap E L a • lift v by ext; simp [lift]]
      exact W.smul_mem _ ih
  refine ⟨descendLI, fv, ?_⟩
  intro K fg
  have fw : ∀ u ∈ W, (Set.range u).Finite := by
    intro u hu
    apply finiteSpanValues _ u hu
    rintro _ ⟨g,rfl⟩
    exact ((ft g).image (algebraMap E L)).subset (by rintro _ ⟨x,rfl⟩; exact ⟨_,⟨x,rfl⟩,rfl⟩)
  obtain ⟨S,hS⟩ := finiteSamples _ fg (finiteSpanValues (fun v hv => fw v hv.1))
  have sep : ∀ u ∈ V, fix K u → (∀ x ∈ S, u x = 0) → u = 0 := by
    intro u hu hk hz
    have hl : fixedL K (lift u) := fun g hg x =>
      congrArg (algebraMap E L) (congrFun (hk g hg) x)
    have he := hS (lift u) (Submodule.subset_span ⟨(fv u hu).2,hl⟩)
      (fun x hx => by simp [lift,hz x hx])
    funext x
    apply (algebraMap E L).injective
    simpa [lift] using congrFun he x
  have sm : ∀ (a : R) u, u ∈ V → a • u ∈ V := fun a u hu =>
    (V.restrictScalars R).smul_mem a hu
  let M := Submodule.span R {u | u ∈ V ∧ fix K u ∧ integral u}
  have mem : ∀ u, u ∈ M ↔ u ∈ V ∧ fix K u ∧ integral u := by
    intro w
    refine ⟨?_, fun h => Submodule.subset_span h⟩
    intro hw
    induction hw using Submodule.span_induction with
    | mem _ h => exact h
    | zero => exact ⟨V.zero_mem, fun _ _ => rfl, fun _ => ⟨0,map_zero _⟩⟩
    | add u v _ _ hu hv =>
        refine ⟨V.add_mem hu.1 hv.1, fun g hg => congrArg₂ (· + ·) (hu.2.1 g hg) (hv.2.1 g hg), ?_⟩
        intro x
        obtain ⟨a,ha⟩ := hu.2.2 x
        obtain ⟨b,hb⟩ := hv.2.2 x
        exact ⟨a+b, by rw [map_add, ha, hb]; rfl⟩
    | smul a u _ hu =>
        refine ⟨sm a u hu.1, fun g hg => congrArg (a • ·) (hu.2.1 g hg), ?_⟩
        intro x
        obtain ⟨b,hb⟩ := hu.2.2 x
        exact ⟨a*b, by rw [map_mul, hb, Pi.smul_apply, Algebra.smul_def]⟩
  have clearDen : ∀ u ∈ V, fix K u → ∃ a : R, a ≠ 0 ∧ a • u ∈ M := by
    intro u hu hk
    have aux : ∀ s : Finset E, ∃ a : R, a ≠ 0 ∧ ∀ y ∈ s, ∃ b : R, algebraMap R E b = algebraMap R E a * y := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1,one_ne_zero,by simp⟩
      | @insert z s _ ih =>
        obtain ⟨a,ha,h⟩ := ih
        obtain ⟨⟨p,q⟩,he⟩ := IsLocalization.surj (nonZeroDivisors R) z
        change z * algebraMap R E q.val = algebraMap R E p at he
        refine ⟨a*q.val,mul_ne_zero ha (nonZeroDivisors.ne_zero q.property),?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · refine ⟨a*p,?_⟩
          rw [map_mul,map_mul,← he]; ring
        · obtain ⟨b,hb⟩ := h y hy
          exact ⟨q.val*b, by rw [map_mul,hb,map_mul]; ring⟩
    obtain ⟨a,ha,h⟩ := aux (fv u hu).1.toFinset
    refine ⟨a, ha, (mem _).mpr ⟨sm _ _ hu,
      fun g hg => congrArg (a • ·) (hk g hg), ?_⟩⟩
    intro x
    rw [Pi.smul_apply,Algebra.smul_def]
    exact h _ ((fv u hu).1.mem_toFinset.mpr ⟨x,rfl⟩)
  refine ⟨M,S,latticeFinite M S (fun _ h => ((mem _).mp h).2.2)
    (fun u h => sep u ((mem _).mp h).1 ((mem _).mp h).2.1), mem, sep, clearDen, ?_, ?_⟩
  · intro v hv hk
    let P := Submodule.span L (lift '' (M : Set (X → E)))
    refine descendSpan (E := E) v (fw v hv) P ?_
    intro d
    have proj : ∀ w ∈ W, ∀ c : L, (fun x => d (c * w x)) ∈ V := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨g,rfl⟩ := hw
        intro c
        have he : (fun x => d (c * lift (tr g f) x)) = d c • tr g f := by
          funext x
          simp only [lift,Pi.smul_apply,smul_eq_mul]
          rw [mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
        rw [he]
        exact V.smul_mem _ (Submodule.subset_span ⟨g,rfl⟩)
      | zero => intro c; simp only [Pi.zero_apply, mul_zero, map_zero]; exact V.zero_mem
      | add w z _ _ ih ik =>
        intro c
        simp only [Pi.add_apply,mul_add,map_add]
        exact V.add_mem (ih c) (ik c)
      | smul a w _ ih => intro c; simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc] using ih (c*a)
    let u := fun x => d (v x)
    have hu : u ∈ V := by simpa [u] using proj v hv 1
    have hku : fix K u := fun g hg => funext fun x => congrArg d (hk g hg x)
    obtain ⟨a,ha,hm⟩ := clearDen u hu hku
    have hp : lift (a • u) ∈ P := Submodule.subset_span ⟨_,hm,rfl⟩
    let c := algebraMap E L (algebraMap R E a)
    have hc : c ≠ 0 := (map_ne_zero_iff _ (algebraMap E L).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr ha)
    rw [show lift (a • u) = c • lift u by funext x; simp [lift,c,Algebra.smul_def]] at hp
    simpa only [inv_smul_smul₀ hc] using P.smul_mem c⁻¹ hp
  · intro n g a u hu hk
    rw [mem] at hu ⊢
    have stable : ∀ b : G, tr b u ∈ V := by
      intro b
      have h : u ∈ V := hu.1
      clear hk hu
      induction h using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨c,rfl⟩ := hv
        exact Submodule.subset_span ⟨b*c, by funext x; simp [tr,mul_smul]⟩
      | zero => exact V.zero_mem
      | add _ _ _ _ ih ik => exact V.add_mem ih ik
      | smul a _ _ ih => exact V.smul_mem a ih
    refine ⟨V.sum_mem (fun i _ => sm _ _ (stable _)),hk,?_⟩
    intro x
    choose b hb using fun i => hu.2.2 ((g i)⁻¹ • x)
    exact ⟨∑ i, a i * b i, by simp [map_sum,Finset.sum_apply,Algebra.smul_def,hb,tr]⟩
