import Mathlib

private lemma compare258 {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Module.Free R B] {m : ℕ} {b : Fin m → A}
    (hb : LinearIndependent R b) (f g : Fin m → B)
    (h : (∑ i, TensorProduct.tmul R (b i) (f i)) = ∑ i, TensorProduct.tmul R (b i) (g i)) :
    f = g := by
  classical
  let c := Module.Free.chooseBasis R B
  funext i
  apply c.repr.injective
  ext j
  let φ := (TensorProduct.rid R A).toLinearMap.comp ((c.coord j).lTensor A)
  have he := congrArg φ h
  simp only [map_sum,φ,LinearMap.comp_apply,LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe,TensorProduct.rid_tmul] at he
  exact Fintype.linearIndependent_iffₛ.mp hb _ _ he i

lemma laws258 {R A : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing A] [Algebra R A] [Coalgebra R A] [Module.Free R A]
    [Algebra.FiniteType R A] {m : ℕ} {b : Fin m → A} (c : Fin m × Fin m → A)
    (hb : LinearIndependent R b)
    (h : ∀ j, Coalgebra.comul (R := R) (b j) = ∑ i, TensorProduct.tmul R (b i) (c (i,j))) :
    (∀ i j, Coalgebra.counit (R := R) (c (i,j)) = if i = j then 1 else 0) ∧
    (∀ i j, Coalgebra.comul (R := R) (c (i,j)) =
      ∑ l, TensorProduct.tmul R (c (i,l)) (c (l,j))) := by
  constructor
  · intro i j
    have he := Coalgebra.lTensor_counit_comul (R:=R) (b j)
    rw [h] at he
    simp only [map_sum,LinearMap.lTensor_tmul] at he
    refine congrFun (compare258 hb (fun l => Coalgebra.counit (R:=R) (c (l,j)))
      (fun l => if l = j then 1 else 0) ?_) i
    rw [he]
    symm
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  · intro i j
    have he := Coalgebra.coassoc_apply (R:=R) (b j)
    rw [h] at he
    simp only [map_sum,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,h,
      TensorProduct.sum_tmul,TensorProduct.assoc_tmul] at he
    rw [Finset.sum_comm] at he
    refine congrFun (compare258 hb (fun l => Coalgebra.comul (R:=R) (c (l,j)))
      (fun l => ∑ u, TensorProduct.tmul R (c (l,u)) (c (u,j))) ?_) i
    simp only [TensorProduct.tmul_sum]
    exact he.symm

open scoped TensorProduct

private noncomputable def slice258 {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (B : Type) [AddCommGroup B] [Module R B] (f : A →ₗ[R] R) :
    (B ⊗[R] A) →ₗ[R] B :=
  (TensorProduct.rid R B).toLinearMap.comp (f.lTensor B)

private lemma slice258_tmul {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (f : A →ₗ[R] R) (x : B) (y : A) :
    slice258 B f (x ⊗ₜ[R] y) = f y • x := by
  simp [slice258]

private lemma expand258 {R A I : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (b : Module.Basis I R A) (z : A ⊗[R] A) :
    ∃ U : Finset I, ∀ T : Finset I, U ⊆ T →
      (∑ i ∈ T, slice258 A (b.coord i) z ⊗ₜ[R] b i) = z := by
  classical
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    refine ⟨(b.repr y).support,fun T hT => ?_⟩
    have hy := b.linearCombination_repr y
    rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ hT _ (by simp)] at hy
    simp only [slice258_tmul,Module.Basis.coord_apply,TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum,hy]
  | add x y ihx ihy =>
    obtain ⟨U,hU⟩ := ihx
    obtain ⟨V,hV⟩ := ihy
    refine ⟨U ∪ V,fun T hT => ?_⟩
    rw [Finset.union_subset_iff] at hT
    simp only [map_add,TensorProduct.add_tmul,Finset.sum_add_distrib,hU T hT.1,hV T hT.2]

private lemma coassoc258 {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [Coalgebra R A] (f : A →ₗ[R] R) (a : A) :
    let Δ := Coalgebra.comul (R := R) (A := A)
    Δ (slice258 A f (Δ a)) = ((slice258 A f).comp Δ).lTensor A (Δ a) := by
  intro Δ
  let L := slice258 (A ⊗[R] A) f
  have h₁ (z : A ⊗[R] A) : Δ (slice258 A f z) = L (Δ.rTensor A z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp only [L,LinearMap.rTensor_tmul,slice258_tmul,map_smul]
    | add x y hx hy => simp only [map_add,hx,hy]
  have h₂ (x : A) (z : A ⊗[R] A) :
      L ((TensorProduct.assoc R A A A).symm (x ⊗ₜ[R] z)) = x ⊗ₜ[R] slice258 A f z := by
    induction z using TensorProduct.inductionOn with
    | tmul y u =>
      simp only [L,TensorProduct.assoc_symm_tmul,slice258_tmul,TensorProduct.tmul_smul]
    | add y u hy hu => simp only [map_add,TensorProduct.tmul_add,hy,hu]
  have h₃ (z : A ⊗[R] A) :
      L ((TensorProduct.assoc R A A A).symm (Δ.lTensor A z)) =
        ((slice258 A f).comp Δ).lTensor A z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp only [LinearMap.lTensor_tmul,LinearMap.comp_apply,h₂]
    | add x y hx hy => simp only [map_add,hx,hy]
  rw [h₁,← h₃]
  exact congrArg L (Coalgebra.coassoc_symm_apply (R := R) a).symm

set_option maxHeartbeats 1000000 in
lemma stable258 (R : Type) {A : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing A] [Algebra R A] [Coalgebra R A] [Module.Free R A]
    [Algebra.FiniteType R A] (S : Finset A) :
    let Δ := Coalgebra.comul (R := R) (A := A)
    ∃ V : Submodule R A, V.FG ∧ (∀ a ∈ S, a ∈ V) ∧
      ∀ x ∈ V, Δ x ∈ LinearMap.range (TensorProduct.map V.subtype (LinearMap.id : A →ₗ[R] A)) := by
  classical
  intro Δ
  let b := Module.Free.chooseBasis R A
  choose U hU using fun a : A => expand258 b (Δ a)
  let v (a : A) (i : Module.Free.ChooseBasisIndex R A) := slice258 A (b.coord i) (Δ a)
  let T := S.biUnion fun a => (U a).image (v a)
  let V := Submodule.span R (T : Set A)
  have hv (a : A) (ha : a ∈ S) (i) (hi : i ∈ U a) : v a i ∈ V :=
    Submodule.subset_span (Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩)
  refine ⟨V,Submodule.fg_span T.finite_toSet,?_,?_⟩
  · intro a ha
    let ε := Coalgebra.counit (R := R) (A := A)
    have he : slice258 A ε (Δ a) = a := by simp [slice258,ε,Δ]
    rw [← he,← hU a _ (Finset.Subset.refl _),map_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [slice258_tmul]
    exact V.smul_mem _ (hv a ha i hi)
  · let W := LinearMap.range (TensorProduct.map V.subtype (LinearMap.id : A →ₗ[R] A))
    suffices V ≤ W.comap Δ from fun _ hx => this hx
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨a,ha,hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    change Δ (slice258 A (b.coord i) (Δ a)) ∈ W
    have he : Δ (slice258 A (b.coord i) (Δ a)) =
        ((slice258 A (b.coord i)).comp Δ).lTensor A (Δ a) :=
      coassoc258 (b.coord i) a
    rw [he,← hU a _ (Finset.Subset.refl _),map_sum]
    apply Submodule.sum_mem
    intro j hj
    rw [LinearMap.lTensor_tmul]
    refine ⟨(⟨v a j,hv a ha j hj⟩ : V) ⊗ₜ[R] ((slice258 A (b.coord i)).comp Δ) (b j),?_⟩
    rw [TensorProduct.map_tmul]
    rfl

set_option maxHeartbeats 3000000 in

theorem Conjectures.LanglandsBridges.BridgeV1IntegralCoalgebraMatrixGenerators : (by
  classical
  exact
    ∀ (R A : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
      [CommRing A] [Algebra R A] [Coalgebra R A] [Module.Free R A]
      [Algebra.FiniteType R A] (S : Finset A),
    let Δ := Coalgebra.comul (R := R) (A := A)
    let ε := Coalgebra.counit (R := R) (A := A)
    ∃ (m : ℕ) (b : Fin m → A) (c : Fin m × Fin m → A),
      LinearIndependent R b ∧ (∀ a ∈ S, a ∈ Submodule.span R (Set.range b)) ∧
      (∀ j, Δ (b j) = ∑ i, TensorProduct.tmul R (b i) (c (i,j))) ∧
      (∀ i j, ε (c (i,j)) = if i = j then 1 else 0) ∧
      (∀ i j, Δ (c (i,j)) = ∑ l, TensorProduct.tmul R (c (i,l)) (c (l,j))) ∧
      Algebra.adjoin R (Set.range c) = ⊤ ∧
      ∀ (B : Type) [CommRing B] [Algebra R B],
      let rep := fun x : A →ₐ[R] B => Matrix.of (fun i j => x (c (i,j)))
      Function.Injective rep ∧
      ∀ x y z : A →ₐ[R] B,
        (∀ a, z a = LinearMap.mul' R B (TensorProduct.map x.toLinearMap y.toLinearMap (Δ a))) →
        rep z = rep x * rep y) := by
  classical
  intro R A _ _ _ _ _ _ _ _ S Δ ε
  obtain ⟨U,hU⟩ := Algebra.FiniteType.out (R := R) (A := A)
  obtain ⟨V,hV,hS,hst⟩ := stable258 R (S ∪ U)
  letI : Module.Finite R V := Module.Finite.iff_fg.mpr hV
  let m := Module.finrank R V
  let w : Module.Basis (Fin m) R V := Module.finBasis R V
  let b : Fin m → A := fun i => (w i).val
  have hb : LinearIndependent R b := w.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hv : V ≤ Submodule.span R (Set.range b) := by
    intro x hx
    have h := congrArg V.subtype (w.sum_repr (⟨x,hx⟩ : V))
    simp only [map_sum,map_smul] at h
    change (∑ i, (w.repr (⟨x,hx⟩ : V)) i • b i) = x at h
    rw [←h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  have repr (z : TensorProduct R V A) : ∃ f : Fin m → A,
      TensorProduct.map V.subtype (LinearMap.id : A →ₗ[R] A) z =
        ∑ i, TensorProduct.tmul R (b i) (f i) := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨fun _ => 0,by simp⟩
    | tmul x y =>
      refine ⟨fun i => (w.repr x) i • y,?_⟩
      conv_lhs => rw [← w.sum_repr x]
      simp only [TensorProduct.sum_tmul,map_sum,TensorProduct.map_tmul,map_smul,
        LinearMap.id_apply,TensorProduct.smul_tmul,TensorProduct.tmul_smul,b,Submodule.subtype_apply]
    | add x y hx hy =>
      obtain ⟨f,hf⟩ := hx
      obtain ⟨g,hg⟩ := hy
      exact ⟨fun i => f i + g i,by rw [map_add,hf,hg];simp [TensorProduct.tmul_add,Finset.sum_add_distrib]⟩
  have ex (j : Fin m) : ∃ f : Fin m → A, Δ (b j) = ∑ i, TensorProduct.tmul R (b i) (f i) := by
    obtain ⟨z,hz⟩ := hst _ (w j).property
    obtain ⟨f,hf⟩ := repr z
    exact ⟨f,hz.symm.trans hf⟩
  choose f hf using ex
  let c : Fin m × Fin m → A := fun z => f z.2 z.1
  have hm (j) : Δ (b j) = ∑ i, TensorProduct.tmul R (b i) (c (i,j)) := hf j
  obtain ⟨hc,hd⟩ := laws258 c hb hm
  let D := Algebra.adjoin R (Set.range c)
  have hD : D = ⊤ := by
    have hsub : Submodule.span R (Set.range b) ≤ D.toSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      have h := Coalgebra.rTensor_counit_comul (R := R) (b j)
      rw [hm] at h
      have he := congrArg (TensorProduct.lid R A) h
      simp only [map_sum,LinearMap.rTensor_tmul,TensorProduct.lid_tmul,one_smul] at he
      rw [←he]
      exact D.sum_mem fun i _ => D.smul_mem (Algebra.subset_adjoin (Set.mem_range_self (i,j))) _
    apply top_unique
    have hu : Algebra.adjoin R (↑U : Set A) ≤ D := Algebra.adjoin_le (fun x hx =>
      hsub (hv (hS x (Finset.mem_union_right _ hx))))
    rwa [hU] at hu
  refine ⟨m,b,c,hb,fun x hx => hv (hS x (Finset.mem_union_left _ hx)),hm,hc,hd,hD,?_⟩
  intro B _ _ rep
  constructor
  · intro x y h
    apply AlgHom.ext_of_adjoin_eq_top hD
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact congrArg (fun M : Matrix (Fin m) (Fin m) B => M i j) h
  intro x y z hz
  apply Matrix.ext
  intro i j
  change z (c (i,j)) = _
  rw [hz,hd,Matrix.mul_apply]
  simp [map_sum,rep]
