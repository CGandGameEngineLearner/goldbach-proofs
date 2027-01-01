import Mathlib

open scoped TensorProduct in
lemma tensor413 {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (s : Finset (TensorProduct ℂ V W)) :
    ∃ L : Finset (W →ₗ[ℂ] ℂ), ∀ y ∈ Submodule.span ℂ
      {t | ∃ R : V →ₗ[ℂ] V, ∃ x ∈ s, t = TensorProduct.map R (LinearMap.id : W →ₗ[ℂ] W) x},
      (∀ l ∈ L, TensorProduct.rid ℂ V
        (TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) l y) = 0) → y = 0 := by
  classical
  let b := Module.Free.chooseBasis ℂ W
  have expand (x : TensorProduct ℂ V W) :
      ∃ t : Finset (Module.Free.ChooseBasisIndex ℂ W), ∀ u, t ⊆ u → ∀ R : V →ₗ[ℂ] V,
        TensorProduct.map R (LinearMap.id : W →ₗ[ℂ] W) x =
          ∑ i ∈ u, (TensorProduct.rid ℂ V (TensorProduct.map R (b.coord i) x)) ⊗ₜ[ℂ] b i := by
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      refine ⟨(b.repr w).support,?_⟩
      intro u hu R
      have hw : ∑ i ∈ u, b.repr w i • b i = w := by
        rw [← Finset.sum_subset hu (f := fun i => b.repr w i • b i)
          (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, zero_smul])]
        exact b.linearCombination_repr w
      simp only [TensorProduct.map_tmul,LinearMap.id_apply,TensorProduct.rid_tmul,
        Module.Basis.coord_apply,TensorProduct.smul_tmul,← TensorProduct.tmul_sum,hw]
    | add x y hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨d,hd⟩ := hy
      refine ⟨a ∪ d,?_⟩
      intro u hu R
      simp only [map_add,TensorProduct.add_tmul,Finset.sum_add_distrib]
      rw [ha u (Finset.subset_union_left.trans hu) R,hd u (Finset.subset_union_right.trans hu) R]
  choose t ht using expand
  let u := s.biUnion t
  refine ⟨u.image b.coord,?_⟩
  intro y hy hl
  have he : y = ∑ i ∈ u, (TensorProduct.rid ℂ V
      (TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) (b.coord i) y)) ⊗ₜ[ℂ] b i := by
    clear hl
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨R,x,hx,rfl⟩ := hz
      have hu : t x ⊆ u := fun i hi => Finset.mem_biUnion.mpr ⟨x,hx,hi⟩
      have hcomp (l : W →ₗ[ℂ] ℂ) : TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) l
          (TensorProduct.map R (LinearMap.id : W →ₗ[ℂ] W) x) = TensorProduct.map R l x := by
        clear hx hu
        induction x using TensorProduct.inductionOn with
        | tmul v w => simp
        | add x y h₁ h₂ => simp only [map_add,h₁,h₂]
      simp only [hcomp]
      exact ht x u hu R
    | zero => simp
    | add x y _ _ h₁ h₂ =>
      simp only [map_add,TensorProduct.add_tmul,Finset.sum_add_distrib,← h₁,← h₂]
    | smul c x _ h =>
      simp only [map_smul,← TensorProduct.smul_tmul',← Finset.smul_sum,← h]
  refine he.trans (Finset.sum_eq_zero fun i hi => ?_)
  rw [hl _ (Finset.mem_image_of_mem _ hi),TensorProduct.zero_tmul]

set_option maxHeartbeats 1400000 in
lemma sep413 :
    ∀ (G D V W X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [AddCommGroup X] [Module ℂ X]
      (P : Subgroup G) (Q : Subgroup D)
      (σ : Representation ℂ P V) (τ : Representation ℂ Q W)
      (π : Representation ℂ G X) (x : X)
      (Y : Submodule ℂ (G × D → TensorProduct ℂ V W)) (p : Y →ₗ[ℂ] X),
    let tr := fun (a : G) (f : G × D → TensorProduct ℂ V W) (b : G × D) =>
      f (b.1 * a, b.2)
    let shift := fun (a : G) (u : G → V) (g : G) => u (g * a)
    let cut := fun (i : D × (W →ₗ[ℂ] ℂ)) (f : G × D → TensorProduct ℂ V W) (g : G) =>
      TensorProduct.rid ℂ V (TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) i.2 (f (g,i.1)))
    (∃ C : Set G, IsCompact C ∧ ∀ g : G, ∃ b : P, ∃ c ∈ C, g = b.val * c) →
    (∃ C : Set D, IsCompact C ∧ ∀ d : D, ∃ b : Q, ∃ c ∈ C, d = b.val * c) →
    (∀ (f : Y) (b : P) (c : Q) g d,
      f.val (b.val * g,c.val * d) = TensorProduct.map (σ b) (τ c) (f.val (g,d))) →
    (∀ f : Y, ∃ (K : Subgroup G) (L : Subgroup D), IsOpen (K : Set G) ∧
      IsOpen (L : Set D) ∧ ∀ g d (k : K) (l : L), f.val (g*k.val,d*l.val) = f.val (g,d)) →
    (∀ (a : G) (f : Y), ∃ h : Y, h.val = tr a f.val ∧ p h = π a (p f)) →
    Function.Surjective p → x ≠ 0 →
    (∀ y : X, y ≠ 0 → Submodule.span ℂ (Set.range fun a => π a y) = ⊤) →
    ∀ f : Y, p f = x →
    let A := Submodule.span ℂ (Set.range fun a => tr a f.val)
    (∀ s : Finset (TensorProduct ℂ V W), ∃ L : Finset (W →ₗ[ℂ] ℂ),
      ∀ y ∈ Submodule.span ℂ {t | ∃ R : V →ₗ[ℂ] V, ∃ x ∈ s,
        t = TensorProduct.map R (LinearMap.id : W →ₗ[ℂ] W) x},
        (∀ l ∈ L, TensorProduct.rid ℂ V
          (TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) l y) = 0) → y = 0) →
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (P K : Subgroup G),
      (∃ C : Set G, IsCompact C ∧ ∀ g : G, ∃ b : P, ∃ c ∈ C, g = b.val * c) →
      IsOpen (K : Set G) → ∃ T : Finset G,
        ∀ g : G, ∃ b : P, ∃ c ∈ T, ∃ k : K, g = b.val * c * k.val) →
    ∃ S : Finset (D × (W →ₗ[ℂ] ℂ)),
      (∀ h ∈ A, (∀ i ∈ S, cut i h = 0) → h = 0) := by
  classical
  intro G D V W X _ _ _ _ _ _ _ _ _ _ _ _ P Q σ τ π x Y p tr shift cut
    hP hQ he hs _ _ _ _ f _ A tensor reps
  obtain ⟨K,L,hK,hL,hf⟩ := hs f
  obtain ⟨S,hS⟩ := reps G P K hP hK
  obtain ⟨T,hT⟩ := reps D Q L hQ hL
  let s := (S ×ˢ T).image f.val
  obtain ⟨M,hM⟩ := tensor s
  let U := Submodule.span ℂ {t | ∃ R : V →ₗ[ℂ] V, ∃ x ∈ s,
    t = TensorProduct.map R (LinearMap.id : W →ₗ[ℂ] W) x}
  refine ⟨T ×ˢ M, ?_⟩
  intro h hh hz
  funext ⟨g,d⟩
  obtain ⟨c,t,ht,l,rfl⟩ := hT d
  let B := TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) (τ c)
  have haux : h (g,t) ∈ U ∧ h (g,c.val*t*l.val) = B (h (g,t)) := by
    clear hz
    induction hh using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨a,rfl⟩ := hh
      dsimp only [tr]
      constructor
      · obtain ⟨b,v,hv,k,hga⟩ := hS (g*a)
        have hk := hf (b.val*v) t k 1
        rw [Subgroup.coe_one,mul_one] at hk
        have hb := he f b 1 v t
        rw [Subgroup.coe_one, one_mul, map_one] at hb
        rw [hga,hk,hb]
        exact Submodule.subset_span ⟨σ b, f.val (v,t),
          Finset.mem_image.mpr ⟨(v,t), Finset.mem_product.mpr ⟨hv,ht⟩, rfl⟩, rfl⟩
      · have hl := hf (g*a) (c.val*t) 1 l
        rw [Subgroup.coe_one,mul_one] at hl
        have hc := he f 1 c (g*a) t
        rw [Subgroup.coe_one, one_mul, map_one] at hc
        rw [hl,hc]
        rfl
    | zero => exact ⟨U.zero_mem,(map_zero B).symm⟩
    | add x y _ _ hx hy =>
      refine ⟨U.add_mem hx.1 hy.1,?_⟩
      rw [Pi.add_apply, Pi.add_apply, hx.2, hy.2, map_add]
    | smul a x _ hx =>
      refine ⟨U.smul_mem a hx.1,?_⟩
      rw [Pi.smul_apply, Pi.smul_apply, hx.2, map_smul]
  have ht0 : h (g,t) = 0 := by
    apply hM _ haux.1
    intro φ hφ
    exact congrFun (hz (t,φ) (Finset.mem_product.mpr ⟨ht,hφ⟩)) g
  rw [haux.2, ht0, map_zero]
  rfl

private lemma factor413 {M N X : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [AddCommGroup X] [Module ℂ X] (f : M →ₗ[ℂ] N) (g : M →ₗ[ℂ] X)
    (hg : ∀ x, f x = 0 → g x = 0) :
    ∃ q : LinearMap.range f →ₗ[ℂ] X, ∀ u : LinearMap.range f, ∀ x, u.val = f x → q u = g x := by
  choose s hs using fun u : LinearMap.range f => LinearMap.mem_range.mp u.property
  have eq (u : LinearMap.range f) (x : M) (h : u.val = f x) : g (s u) = g x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hg _ (by rw [map_sub,hs,h,sub_self])
  let q : LinearMap.range f →ₗ[ℂ] X :=
    { toFun := fun u => g (s u)
      map_add' := fun u v => by
        rw [← map_add]
        apply eq
        rw [map_add,hs,hs]; rfl
      map_smul' := fun c u => by
        change g (s (c • u)) = c • g (s u)
        rw [← map_smul]
        apply eq
        rw [map_smul,hs]; rfl }
  exact ⟨q,eq⟩

set_option maxHeartbeats 1600000 in
lemma quot413 :
    ∀ (G D V W X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [AddCommGroup X] [Module ℂ X]
      (P : Subgroup G) (Q : Subgroup D)
      (σ : Representation ℂ P V) (τ : Representation ℂ Q W)
      (π : Representation ℂ G X) (x : X)
      (Y : Submodule ℂ (G × D → TensorProduct ℂ V W)) (p : Y →ₗ[ℂ] X),
    let tr := fun (a : G) (f : G × D → TensorProduct ℂ V W) (b : G × D) =>
      f (b.1 * a, b.2)
    let shift := fun (a : G) (u : G → V) (g : G) => u (g * a)
    let cut := fun (i : D × (W →ₗ[ℂ] ℂ)) (f : G × D → TensorProduct ℂ V W) (g : G) =>
      TensorProduct.rid ℂ V (TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) i.2 (f (g,i.1)))
    (∃ C : Set G, IsCompact C ∧ ∀ g : G, ∃ b : P, ∃ c ∈ C, g = b.val * c) →
    (∃ C : Set D, IsCompact C ∧ ∀ d : D, ∃ b : Q, ∃ c ∈ C, d = b.val * c) →
    (∀ (f : Y) (b : P) (c : Q) g d,
      f.val (b.val * g,c.val * d) = TensorProduct.map (σ b) (τ c) (f.val (g,d))) →
    (∀ f : Y, ∃ (K : Subgroup G) (L : Subgroup D), IsOpen (K : Set G) ∧
      IsOpen (L : Set D) ∧ ∀ g d (k : K) (l : L), f.val (g*k.val,d*l.val) = f.val (g,d)) →
    (∀ (a : G) (f : Y), ∃ h : Y, h.val = tr a f.val ∧ p h = π a (p f)) →
    Function.Surjective p → x ≠ 0 →
    (∀ y : X, y ≠ 0 → Submodule.span ℂ (Set.range fun a => π a y) = ⊤) →
    ∀ f : Y, p f = x →
    let A := Submodule.span ℂ (Set.range fun a => tr a f.val)
    ∀ (_S : Finset (D × (W →ₗ[ℂ] ℂ))) (i : D × (W →ₗ[ℂ] ℂ)) (T : Finset (D × (W →ₗ[ℂ] ℂ))),
      (∀ h : Y, h.val ∈ A → (∀ j ∈ T, cut j h.val = 0) → cut i h.val = 0 → p h = 0) →
      (∃ h : Y, h.val ∈ A ∧ (∀ j ∈ T, cut j h.val = 0) ∧ p h ≠ 0) →
      ∃ (B : Submodule ℂ (G → V)) (q : B →ₗ[ℂ] X),
        Function.Surjective q ∧
        (∀ (u : B) (b : P) g, u.val (b.val*g) = σ b (u.val g)) ∧
        (∀ u : B, ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ k : K, shift k.val u.val = u.val) ∧
        (∀ (a : G) (u : B), ∃ v : B, v.val = shift a u.val ∧ q v = π a (q u)) ∧
        (∀ h : Y, h.val ∈ A → (∀ j ∈ T, cut j h.val = 0) →
          ∃ u : B, u.val = cut i h.val ∧ q u = p h) ∧
        ∀ u : B, ∃ h : Y, h.val ∈ A ∧ (∀ j ∈ T, cut j h.val = 0) ∧ u.val = cut i h.val := by
  intro G D V W X _ _ _ _ _ _ _ _ _ _ _ _ P Q σ τ π x Y p tr shift cut _ _ hcov
    hsmooth htr _ _ hirr f _ A _ i T hker hn
  let δ (j : D × (W →ₗ[ℂ] ℂ)) : Y →ₗ[ℂ] G → V :=
    { toFun := fun y => cut j y.val
      map_add' := by intro u v; funext g; simp [cut]
      map_smul' := by intro c u; funext g; simp [cut] }
  let C : Submodule ℂ Y :=
    ⟨⟨⟨{y : Y | y.val ∈ A ∧ ∀ j ∈ T, δ j y = 0},fun {a b} ha hb => ⟨A.add_mem ha.1 hb.1,fun j hj => by
        rw [map_add,ha.2 j hj,hb.2 j hj,add_zero]⟩⟩,⟨A.zero_mem, fun _ _ => map_zero _⟩⟩,
      fun c u hu => ⟨A.smul_mem c hu.1,fun j hj => by
        rw [map_smul,hu.2 j hj,smul_zero]⟩⟩
  let R := (δ i).comp C.subtype
  let B := LinearMap.range R
  obtain ⟨q,hq⟩ := factor413 R (p.comp C.subtype) (fun (y : C) => hker y.val y.property.1 y.property.2)
  have hA (a : G) (y : G × D → TensorProduct ℂ V W) (hy : y ∈ A) : tr a y ∈ A := by
    induction hy using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨b,rfl⟩ := hx
      exact Submodule.subset_span ⟨a*b, by funext g; simp [tr,mul_assoc]⟩
    | zero => exact A.zero_mem
    | add _ _ _ _ hu hv => exact A.add_mem hu hv
    | smul c _ _ hu => exact A.smul_mem c hu
  have action (a : G) (u : B) : ∃ v : B, v.val = shift a u.val ∧ q v = π a (q u) := by
    obtain ⟨y,hy⟩ := LinearMap.mem_range.mp u.property
    obtain ⟨w,hw,hw'⟩ := htr a y.val
    have hwC : w ∈ C := by
      refine ⟨hw.symm ▸ hA a _ y.property.1,fun j hj => ?_⟩
      change cut j w.val = 0
      rw [hw]
      exact congrArg (shift a) (y.property.2 j hj)
    let v : B := ⟨R ⟨w,hwC⟩, LinearMap.mem_range.mpr ⟨_,rfl⟩⟩
    refine ⟨v,?_,?_⟩
    · rw [← hy]
      change cut i w.val = _
      rw [hw]
      rfl
    · rw [hq v ⟨w,hwC⟩ rfl, hq u y hy.symm]
      exact hw'
  refine ⟨B,q,?_,?_,?_,action,?_,?_⟩
  · obtain ⟨y,ha,ht,hy⟩ := hn
    let w : C := ⟨y,ha,ht⟩
    let u : B := ⟨R w,LinearMap.mem_range.mpr ⟨_,rfl⟩⟩
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hirr (p y) hy]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    obtain ⟨v,_,hv⟩ := action a u
    exact ⟨v,by rw [hv,hq u w rfl]; rfl⟩
  · intro u b g
    obtain ⟨y,hy⟩ := LinearMap.mem_range.mp u.property
    rw [← hy]
    change cut i y.val.val (b.val*g) = σ b (cut i y.val.val g)
    have he := hcov y.val b 1 g i.1
    rw [Subgroup.coe_one,one_mul,map_one] at he
    unfold cut
    rw [he]
    generalize y.val.val (g,i.1) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a w => simp
    | add a b ha hb => simp only [map_add,ha,hb]
  · intro u
    obtain ⟨y,hy⟩ := LinearMap.mem_range.mp u.property
    obtain ⟨K,L,hK,_,he⟩ := hsmooth y.val
    refine ⟨K,hK, fun k => ?_⟩
    rw [← hy]
    funext g
    have e := he g i.1 k 1
    rw [Subgroup.coe_one,mul_one] at e
    change cut i y.val.val (g*k.val) = cut i y.val.val g
    unfold cut
    rw [e]
  · intro y ha ht
    let w : C := ⟨y,ha,ht⟩
    exact ⟨⟨R w,LinearMap.mem_range.mpr ⟨_,rfl⟩⟩,rfl,hq _ w rfl⟩
  · intro u
    obtain ⟨y,hy⟩ := LinearMap.mem_range.mp u.property
    exact ⟨y.val,y.property.1,y.property.2,hy.symm⟩

lemma compact413 (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (P K : Subgroup G)
    (h : ∃ C : Set G, IsCompact C ∧ ∀ g : G, ∃ b : P, ∃ c ∈ C, g = b.val * c)
    (ho : IsOpen (K : Set G)) : ∃ T : Finset G, ∀ g : G, ∃ b : P, ∃ c ∈ T, ∃ k : K, g = b.val * c * k.val := by
  classical
  obtain ⟨C,hc,h⟩ := h
  let U := fun x : G => (fun y => x⁻¹ * y) ⁻¹' (K : Set G)
  obtain ⟨T,ht⟩ := hc.elim_finite_subcover U (fun x => ho.preimage (continuous_const.mul continuous_id))
    (fun x _ => Set.mem_iUnion.mpr ⟨x,show x⁻¹*x ∈ K by simp⟩)
  refine ⟨T, fun g => ?_⟩
  obtain ⟨b,c,hm,rfl⟩ := h g
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (ht hm)
  obtain ⟨hyt,hc'⟩ := Set.mem_iUnion.mp hy
  exact ⟨b,y,hyt,⟨y⁻¹*c,hc'⟩,by simp [mul_assoc]⟩

set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V4FunInducedConstituentLocalization : (by
  classical
  exact
    ∀ (G D V W X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [AddCommGroup X] [Module ℂ X]
      (P : Subgroup G) (Q : Subgroup D)
      (σ : Representation ℂ P V) (τ : Representation ℂ Q W)
      (π : Representation ℂ G X) (x : X)
      (Y : Submodule ℂ (G × D → TensorProduct ℂ V W)) (p : Y →ₗ[ℂ] X),
    let tr := fun (a : G) (f : G × D → TensorProduct ℂ V W) (b : G × D) =>
      f (b.1 * a, b.2)
    let shift := fun (a : G) (u : G → V) (g : G) => u (g * a)
    let cut := fun (i : D × (W →ₗ[ℂ] ℂ)) (f : G × D → TensorProduct ℂ V W) (g : G) =>
      TensorProduct.rid ℂ V (TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) i.2 (f (g,i.1)))
    (∃ C : Set G, IsCompact C ∧ ∀ g : G, ∃ b : P, ∃ c ∈ C, g = b.val * c) →
    (∃ C : Set D, IsCompact C ∧ ∀ d : D, ∃ b : Q, ∃ c ∈ C, d = b.val * c) →
    (∀ (f : Y) (b : P) (c : Q) g d,
      f.val (b.val * g,c.val * d) = TensorProduct.map (σ b) (τ c) (f.val (g,d))) →
    (∀ f : Y, ∃ (K : Subgroup G) (L : Subgroup D), IsOpen (K : Set G) ∧
      IsOpen (L : Set D) ∧ ∀ g d (k : K) (l : L), f.val (g*k.val,d*l.val) = f.val (g,d)) →
    (∀ (a : G) (f : Y), ∃ h : Y, h.val = tr a f.val ∧ p h = π a (p f)) →
    Function.Surjective p → x ≠ 0 →
    (∀ y : X, y ≠ 0 → Submodule.span ℂ (Set.range fun a => π a y) = ⊤) →
    ∀ f : Y, p f = x →
    let A := Submodule.span ℂ (Set.range fun a => tr a f.val)
    ∃ S : Finset (D × (W →ₗ[ℂ] ℂ)),
      (∀ h ∈ A, (∀ i ∈ S, cut i h = 0) → h = 0) ∧
      ∃ i ∈ S, ∃ T : Finset (D × (W →ₗ[ℂ] ℂ)), T ⊆ S ∧ i ∉ T ∧
      ∃ (B : Submodule ℂ (G → V)) (q : B →ₗ[ℂ] X),
        Function.Surjective q ∧
        (∀ (u : B) (b : P) g, u.val (b.val*g) = σ b (u.val g)) ∧
        (∀ u : B, ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ k : K, shift k.val u.val = u.val) ∧
        (∀ (a : G) (u : B), ∃ v : B, v.val = shift a u.val ∧ q v = π a (q u)) ∧
        (∀ h : Y, h.val ∈ A → (∀ j ∈ T, cut j h.val = 0) →
          ∃ u : B, u.val = cut i h.val ∧ q u = p h) ∧
        ∀ u : B, ∃ h : Y, h.val ∈ A ∧ (∀ j ∈ T, cut j h.val = 0) ∧ u.val = cut i h.val) := by
  classical
  intro G D V W X _ _ _ _ _ _ _ _ _ _ _ _ P Q σ τ π x Y p tr shift cut
    hg hd he ho ht hp hx hir f hf A
  obtain ⟨S,hS⟩ := sep413 G D V W X P Q σ τ π x Y p hg hd he ho ht hp hx hir f hf tensor413 compact413
  refine ⟨S,hS,?_⟩
  let good := fun T : Finset (D × (W →ₗ[ℂ] ℂ)) =>
    ∀ h : Y, h.val ∈ A → (∀ j ∈ T, cut j h.val = 0) → p h = 0
  have hs : good S := by
    intro h hh eh
    have e : h = 0 := Subtype.ext (hS _ hh eh)
    rw [e,map_zero]
  have hn : (S.powerset.filter good).Nonempty := ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl S),hs⟩⟩
  obtain ⟨T,hT,hmin⟩ := Finset.exists_min_image _ Finset.card hn
  obtain ⟨hts,hgood⟩ := Finset.mem_filter.mp hT
  have hsub := Finset.mem_powerset.mp hts
  have hm : f.val ∈ A := by
    have h1 : tr 1 f.val = f.val := by funext a; simp [tr]
    exact Submodule.subset_span ⟨1,h1⟩
  have hne : T.Nonempty := by
    by_contra h
    apply hx
    exact hf.symm.trans (hgood f hm fun i hi => (h ⟨i,hi⟩).elim)
  obtain ⟨i,hi⟩ := hne
  have heS := (Finset.erase_subset i T).trans hsub
  refine ⟨i,hsub hi,T.erase i,heS,Finset.notMem_erase _ _,?_⟩
  apply quot413 G D V W X P Q σ τ π x Y p hg hd he ho ht hp hx hir f hf S i (T.erase i)
  · intro y hy hz heq
    apply hgood y hy
    intro j hj
    by_cases hji : j = i
    · exact hji.symm ▸ heq
    · exact hz j (Finset.mem_erase.mpr ⟨hji,hj⟩)
  · by_contra! h
    have hz : good (T.erase i) := fun y hy hh => h y hy hh
    exact (Finset.card_erase_lt_of_mem hi).not_ge
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr heS,hz⟩))
