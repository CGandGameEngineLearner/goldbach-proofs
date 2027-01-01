import Mathlib

open MeasureTheory

private theorem periodAvg {G E X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
    (T : G → E →ₗ[ℂ] E) (one : ∀ z, T 1 z = z)
    (mul : ∀ a b z, T (a*b) z = T a (T b z))
    (smooth : ∀ z, ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ a ∈ U, T a z = z)
    (W : Submodule ℂ E) (stable : ∀ a z, z ∈ W → T a z ∈ W)
    (q : E →ₗ[ℂ] X) (x : X) (z : E) (hz : z ∈ W) (H : Subgroup G)
    (hc : IsCompact (H : Set G)) (hq : ∀ a ∈ H, q (T a z) = x) :
    ∃ f ∈ W, q f = x ∧ ∃ K : Subgroup G, IsOpen (K : Set G) ∧ H ≤ K ∧ ∀ a ∈ K, T a f = f := by
  classical
  obtain ⟨U, hu, hfix⟩ := smooth z
  let O := fun a : G => {b : G | a⁻¹ * b ∈ U}
  have ho : ∀ a, IsOpen (O a) := fun a => hu.preimage (continuous_const.mul continuous_id)
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover O ho (by
    intro b _; exact Set.mem_iUnion.mpr ⟨b, by simp [O]⟩)
  let A := (fun a => T a z) '' (H : Set G)
  have hf : A.Finite := by
    apply (s.finite_toSet.image (fun a => T a z)).subset
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨a,ha,hab⟩ := Set.mem_iUnion₂.mp (hs hb)
    exact ⟨a,ha, (congrArg (T a) (hfix (a⁻¹*b) hab)).symm.trans (by rw [← mul, mul_inv_cancel_left])⟩
  let S := hf.toFinset
  have mem : ∀ y, y ∈ S ↔ y ∈ A := fun y => hf.mem_toFinset
  have pos : S.Nonempty := ⟨_, (mem _).2 ⟨1,H.one_mem,rfl⟩⟩
  have ne : (S.card : ℂ) ≠ 0 := by exact_mod_cast pos.card_pos.ne'
  let f := (S.card : ℂ)⁻¹ • ∑ y ∈ S, y
  have perm : ∀ a ∈ H, ∀ y ∈ S, T a y ∈ S := by
    intro a ha y hy
    obtain ⟨b,hb,rfl⟩ := (mem y).1 hy
    exact (mem _).2 ⟨a*b,H.mul_mem ha hb,mul a b z⟩
  have fixed : ∀ a ∈ H, T a f = f := by
    intro a ha
    dsimp [f]; rw [map_smul,map_sum]
    congr 1
    exact Finset.sum_nbij' (T a) (T a⁻¹) (perm a ha) (perm _ (H.inv_mem ha))
      (fun y _ => by rw [← mul, inv_mul_cancel, one])
      (fun y _ => by rw [← mul, mul_inv_cancel, one]) (fun _ _ => rfl)
  let K : Subgroup G := {
    carrier := {a | T a f = f}
    one_mem' := one f
    mul_mem' := by intro a b ha hb; change T a f = f at ha; change T b f = f at hb
                   change T (a*b) f = f; rw [mul,hb,ha]
    inv_mem' := by intro a ha; change T a f = f at ha
                   change T a⁻¹ f = f; exact (congrArg (T a⁻¹) ha).symm.trans (by rw [← mul,inv_mul_cancel,one]) }
  refine ⟨f, W.smul_mem _ (W.sum_mem ?_), ?_, K, ?_, fun a ha => fixed a ha, fun _ h => h⟩
  · intro y hy; obtain ⟨a,_,rfl⟩ := (mem y).1 hy; exact stable a z hz
  · have eq : ∀ y ∈ S, q y = x := by
      intro y hy; obtain ⟨a,ha,rfl⟩ := (mem y).1 hy; exact hq a ha
    dsimp [f]; rw [map_smul,map_sum,Finset.sum_congr rfl eq,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ ne, one_smul]
  · obtain ⟨L,hl,hL⟩ := smooth f
    exact K.isOpen_of_mem_nhds (Filter.mem_of_superset (hl.mem_nhds L.one_mem) (show (L : Set G) ⊆ K from fun a ha => hL a ha))

theorem Conjectures.LanglandsBridges.V3SourceFirstPeriodCuspidalLift : (by
  classical
  exact
    ∀ (G X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [AddCommGroup X] [Module ℂ X] [Nontrivial X]
      (Γ : Subgroup G) (V : Submodule ℂ (G → ℂ)) (π : Representation ℂ G X)
      (q : V →ₗ[ℂ] X) (n : ℕ) (N : Fin n → Subgroup G)
      (M D : Fin n → Type) [∀ i, Group (M i)] (ι : ∀ i, M i →* G)
      [∀ i, TopologicalSpace (D i)] [∀ i, CompactSpace (D i)] [∀ i, SecondCountableTopology (D i)]
      [∀ i, MeasurableSpace (D i)] [∀ i, BorelSpace (D i)]
      (μ : ∀ i, MeasureTheory.Measure (D i)) [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
      (u : ∀ i, D i → G) (J : Fin n → Type) (B : ∀ i, J i → Type)
      [∀ i l, TopologicalSpace (B i l)] [∀ i l, CompactSpace (B i l)]
      [∀ i l, SecondCountableTopology (B i l)] [∀ i l, MeasurableSpace (B i l)]
      [∀ i l, BorelSpace (B i l)]
      (ν : ∀ i l, MeasureTheory.Measure (B i l)) [∀ i l, MeasureTheory.IsProbabilityMeasure (ν i l)]
      (v : ∀ i l, B i l → M i) (δ : ∀ i, M i →* ℂˣ),
    let R := fun (a : G) (f : G → ℂ) (g : G) => f (g*a)
    let ct := fun (i : Fin n) (f : G → ℂ) (g : G) => ∫ d, f (u i d * g) ∂(μ i)
    let low := fun i (f : G → ℂ) => ∀ j, j < i → ct j f = 0
    let cut := fun i (f : G → ℂ) g (m : M i) => f (ι i m * g)
    let norm := fun i (f : M i → ℂ) m => (δ i m : ℂ)⁻¹ * f m
    let cusp := fun i (f : M i → ℂ) => ∀ l m,
      MeasureTheory.Integrable (fun t => f (v i l t * m)) (ν i l) ∧
      (∫ t, f (v i l t * m) ∂(ν i l)) = 0
    Function.Surjective q →
    (∀ a (f : V), ∃ h : V, h.val = R a f.val ∧ q h = π a (q f)) →
    (∀ y : X, y ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a y)) = ⊤) →
    (∀ f : V, Continuous f.val ∧ (∀ γ ∈ Γ, ∀ g, f.val (γ*g) = f.val g) ∧
      ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ a ∈ K, R a f.val = f.val) →
    (∀ i, Continuous (u i)) → (∃ k, ∀ d, u k d ∈ Γ) →
    (∀ i, ∀ a ∈ N i, ∃ σ : D i → D i, MeasureTheory.MeasurePreserving σ (μ i) (μ i) ∧
      ∀ d, u i d * a * (u i (σ d))⁻¹ ∈ Γ) →
    (∀ i l, Continuous (fun t => ι i (v i l t)) ∧ (∀ t, δ i (v i l t) = 1) ∧
      ∃ j, j < i ∧ ∃ σ : D i × B i l → D j,
        MeasureTheory.MeasurePreserving σ ((μ i).prod (ν i l)) (μ j) ∧
        ∀ d t, u i d * ι i (v i l t) * (u j (σ (d,t)))⁻¹ ∈ Γ) →
    ∃ i, (∀ f : V, low i f.val → ct i f.val = 0 → q f = 0) ∧
      ∀ (x : X) (H : Subgroup G), x ≠ 0 → IsCompact (H : Set G) → (∀ a ∈ H, π a x = x) →
      ∃ (f : V) (K : Subgroup G), q f = x ∧ low i f.val ∧ IsOpen (K : Set G) ∧ H ≤ K ∧
        (∀ a ∈ K, R a f.val = f.val) ∧
        let φ := ct i f.val
        φ ≠ 0 ∧ (∀ a ∈ N i, ∀ g, φ (a*g) = φ g) ∧ (∀ a ∈ K, R a φ = φ) ∧
        (∀ (r : ℕ) (b : Fin r → G) (c : Fin r → ℂ),
          (∀ g, ∑ t, c t * φ (g * b t) = 0) → ∑ t, c t • π (b t) x = 0) ∧
        ∀ w ∈ Submodule.span ℂ (Set.range (cut i φ)), cusp i w ∧ cusp i (norm i w)) := by
  classical
  intro G X _ _ _ _ _ _ Γ V π q n N M D _ ι _ _ _ _ _ μ _ u J B _ _ _ _ _ ν _ v δ
  intro R ct low cut norm cusp sur tr irr reg cu hk hn hv
  choose t ht hq using tr
  let T : G → V →ₗ[ℂ] V := fun a => {
    toFun := t a
    map_add' := by intro f g; apply Subtype.ext; simp only [Submodule.coe_add,ht]; rfl
    map_smul' := by
      intro c f; apply Subtype.ext
      change (t a (c • f)).val = c • (t a f).val
      rw [ht,ht]; rfl }
  have tv : ∀ a f, (T a f).val = R a f.val := ht
  have cont (i : Fin n) (f : V) (g : G) : Continuous (fun d => f.val (u i d * g)) :=
    (reg f).1.comp ((cu i).mul continuous_const)
  let C : Fin n → V →ₗ[ℂ] (G → ℂ) := fun i => {
    toFun := fun f => ct i f.val
    map_add' := by
      intro f g; funext a
      exact integral_add ((cont i f a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((cont i g a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    map_smul' := by intro c f; funext a; exact integral_const_mul c (fun d => f.val (u i d * a)) }
  have equiv (j : Fin n) (a : G) (f : V) : C j (T a f) = R a (C j f) := by
    change ct j (T a f).val = R a (ct j f.val)
    rw [tv]; simp only [ct,R,mul_assoc]
  have first (f : V) (hf : q f ≠ 0) : ∃ i, low i f.val ∧ C i f ≠ 0 := by
    obtain ⟨k,hk'⟩ := hk
    let S := Finset.univ.filter fun j => C j f ≠ 0
    have sk : k ∈ S := by
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
      intro h; apply hf
      have e : C k f = f.val := by
        funext g; change (∫ d, f.val (u k d * g) ∂μ k) = f.val g
        simp [fun d => (reg f).2.1 _ (hk' d) g]
      rw [show f = 0 from Subtype.ext (e.symm.trans h),map_zero]
    have hs : S.Nonempty := ⟨k,sk⟩
    refine ⟨S.min' hs, ?_, (Finset.mem_filter.mp (S.min'_mem hs)).2⟩
    intro j hj; change C j f = 0; by_contra h
    exact (not_le_of_gt hj) (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  let A := Finset.univ.filter fun i => ∃ f : V, low i f.val ∧ q f ≠ 0
  have ha : A.Nonempty := by
    obtain ⟨y,hy⟩ := exists_ne (0 : X)
    obtain ⟨z,rfl⟩ := sur y
    obtain ⟨j,hj,_⟩ := first z hy
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hj,hy⟩⟩
  let i := A.max' ha
  have kill : ∀ f : V, low i f.val → ct i f.val = 0 → q f = 0 := by
    intro f h h0; by_contra H
    obtain ⟨j,hj,hne⟩ := first f H
    have le : j ≤ i := A.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,hj,H⟩)
    exact hne (le.eq_or_lt.elim (fun e => e.symm ▸ h0) (h j))
  refine ⟨i,kill,?_⟩
  intro x H hx hc fixx
  let W : Submodule ℂ V := ⨅ j, ⨅ (_ : j < i), LinearMap.ker (C j)
  have wm (z : V) : z ∈ W ↔ low i z.val := by
    simp only [W,Submodule.mem_iInf,LinearMap.mem_ker]; rfl
  have st : ∀ a z, z ∈ W → T a z ∈ W := by
    intro a z hz; apply (wm _).2; intro j hj; change C j (T a z) = 0
    rw [equiv,show C j z = 0 from (wm z).1 hz j hj]; rfl
  obtain ⟨y,hy,hny⟩ := (Finset.mem_filter.mp (A.max'_mem ha)).2
  have full : ⊤ ≤ W.map q := by
    rw [← irr _ hny]; apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩; exact ⟨T a y, st a y ((wm y).2 hy),hq a y⟩
  obtain ⟨z,hz,hzx⟩ := full (show x ∈ (⊤ : Submodule ℂ X) from Submodule.mem_top)
  have one : ∀ z, T 1 z = z := by intro z; apply Subtype.ext; rw [tv]; simp [R]
  have mul : ∀ a b z, T (a*b) z = T a (T b z) := by
    intro a b z; apply Subtype.ext; simp only [tv,R,mul_assoc]
  have sm : ∀ z, ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ a ∈ U, T a z = z := by
    intro z; obtain ⟨U,ho,hu⟩ := (reg z).2.2
    exact ⟨U,ho,fun a h => Subtype.ext ((tv a z).trans (hu a h))⟩
  obtain ⟨f,hf,fx,K,ko,hle,kf⟩ := periodAvg T one mul sm W st q x z hz H hc
    (fun a h => (hq a z).trans (by rw [hzx,fixx a h]))
  have lf := (wm f).1 hf
  refine ⟨f,K,fx,lf,ko,hle,fun a h => (tv a f).symm.trans (congrArg Subtype.val (kf a h)),?_⟩
  intro φ
  have left (a b g : G) (h : a*b⁻¹ ∈ Γ) : f.val (a*g) = f.val (b*g) := by
    simpa only [mul_assoc,inv_mul_cancel_left] using (reg f).2.1 _ h (b*g)
  have transfer {Y : Type} [MeasurableSpace Y] {ρ : Measure Y} (j : Fin n) (g : G)
      (σ : Y → D j) (hp : MeasurePreserving σ ρ (μ j)) :
      (∫ y, f.val (u j (σ y)*g) ∂ρ) = ct j f.val g := by
    have e := integral_map hp.measurable.aemeasurable
      ((cont j f g).aestronglyMeasurable (μ := Measure.map σ ρ))
    rw [hp.map_eq] at e; exact e.symm
  refine ⟨fun h => hx (fx.symm.trans (kill f lf h)),?_,?_,?_,?_⟩
  · intro a ha g; obtain ⟨σ,hp,hs⟩ := hn i a ha
    refine Eq.trans ?_ (transfer i g σ hp)
    apply integral_congr_ae; filter_upwards with d
    simpa only [mul_assoc] using left _ _ g (hs d)
  · intro a ha; exact (equiv i a f).symm.trans (congrArg (C i) (kf a ha))
  · intro r b c h
    let p := ∑ t, c t • T (b t) f
    have pw : p ∈ W := W.sum_mem fun t _ => W.smul_mem _ (st _ f hf)
    have pc : C i p = 0 := by
      dsimp [p]; rw [map_sum]; funext g
      simp only [Finset.sum_apply,map_smul,equiv,Pi.smul_apply,smul_eq_mul]; exact h g
    have e := kill p ((wm p).1 pw) pc
    have qt (a : G) : q (T a f) = π a x := (hq a f).trans (by rw [fx])
    simpa only [p,map_sum,map_smul,qt] using e
  · intro w hw
    have cw : cusp i w := by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨g,rfl⟩ := hw
        intro l m
        obtain ⟨cv,_,j,hji,σ,hp,hs⟩ := hv i l
        let b := ι i m * g
        let F := fun p : D i × B i l => f.val (u i p.1 * (ι i (v i l p.2) * b))
        have cf : Continuous F := (reg f).1.comp (( (cu i).comp continuous_fst).mul
          ((cv.comp continuous_snd).mul continuous_const))
        have fi : Integrable F ((μ i).prod (ν i l)) := cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have eq : (fun t => cut i φ g (v i l t * m)) = fun t => ∫ d, F (d,t) ∂μ i := by
          funext t; simp only [cut,φ,ct,F,b,map_mul,mul_assoc]
        rw [eq]; refine ⟨fi.integral_prod_right,?_⟩
        rw [← integral_prod_symm F fi]
        refine Eq.trans ?_ ((transfer j b σ hp).trans (congrFun (lf j hji) b))
        apply integral_congr_ae; filter_upwards with p
        simpa only [F,mul_assoc] using left _ _ b (hs p.1 p.2)
      | zero => intro l m; simp
      | add a b _ _ ha hb =>
        intro l m; obtain ⟨ia,ea⟩ := ha l m; obtain ⟨ib,eb⟩ := hb l m
        refine ⟨ia.add ib,?_⟩; simp only [Pi.add_apply,integral_add ia ib,ea,eb,add_zero]
      | smul c a _ ha =>
        intro l m; obtain ⟨ia,ea⟩ := ha l m
        refine ⟨ia.const_mul c,?_⟩; simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,ea,mul_zero]
    refine ⟨cw,?_⟩
    intro l m
    have eq : (fun t => norm i w (v i l t * m)) = fun t => (δ i m : ℂ)⁻¹ * w (v i l t * m) := by
      funext t; simp only [norm,map_mul,(hv i l).2.1,one_mul]
    rw [eq]; exact ⟨(cw l m).1.const_mul _,by rw [integral_const_mul,(cw l m).2,mul_zero]⟩
