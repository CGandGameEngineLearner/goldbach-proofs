import Mathlib

open Filter
set_option maxHeartbeats 4200000 in

theorem Conjectures.LanglandsBridges.V4HyperspecialCoordinateTransport : (by
  classical
  exact
    ∀ (P : Type) (H : P → Type) [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
      (K K' : ∀ v, Subgroup (H v)) (e : ∀ v, H v ≃ₜ* H v),
    let A := RestrictedProduct H (fun v => (K v : Set (H v))) Filter.cofinite
    let F := A → ℂ
    let B := Submodule ℂ F
    let loc := fun v (b : H v) => RestrictedProduct.mulSingle K v b
    let tr := fun (a : A) (f : F) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    let adm := fun (f : F) =>
      ∀ J : Subgroup A, IsOpen (J : Set A) → ∃ Y : B,
        FiniteDimensional ℂ Y ∧ ∀ g∈span f, (∀ j∈J, tr j g=g) → g∈Y
    let source := fun (rat : A → Prop) (f : F) (N : B) =>
      N ≤ span f ∧ f∉N ∧ (∀ g∈N, ∀ a, tr a g∈N) ∧
      (∀ b, rat b → ∀ x, f (b*x)=f x) ∧
      (∀ g∈span f, IsLocallyConstant (fun a => tr a g) ∧ (g∉N → span g ⊔ N=span f)) ∧
      adm f
    let fixed := fun v (J : Subgroup (H v)) (N : B) (y : F) =>
      ∀ b∈J, tr (loc v b) y - y∈N
    let good := fun v (J : Subgroup (H v)) (f : F) (N : B) =>
      ∃ y∈span f, y∉N ∧ fixed v J N y
    let prodFix := fun (U : Set P) (J : ∀ v, Subgroup (H v)) (y : F) (N : B) =>
      ∀ a : A, (∀ v∈U, a v∈J v) → (∀ v∉U, a v=1) → tr a y - y∈N
    let reps := fun v (J : Subgroup (H v)) (b : H v) (R : Finset (H v)) =>
      (∀ a∈R, a∈DoubleCoset.doubleCoset b J J) ∧
      ∀ a : H v, a∈DoubleCoset.doubleCoset b J J → ∃! y : ↥R, y.val⁻¹ * a∈J
    let eig := fun v (J : Subgroup (H v)) (f : F) (N : B) (χ : H v → ℂ) =>
      ∀ b R, reps v J b R → ∀ y∈span f, fixed v J N y →
        (∑ a∈R, tr (loc v a) y) - χ b • y∈N
    let sums := fun v (J : Subgroup (H v)) (f : F) (N : B) (φ : H v → ℂ) =>
      ∀ b : H v, (∃ R, reps v J b R) ∧ ∀ R, reps v J b R →
        ∀ z∈span f, fixed v J N z →
          (∑ y∈R, tr (loc v y) z) - (∑ y∈R, φ y) • z∈N
    let sat := fun v (J : Subgroup (H v)) (f : F) (N : B)
        (X : Type) (upper : H v → X → Prop) (val : X → ℂ) =>
      (∀ x : H v, ∃ b t, upper b t ∧ ∃ a∈J, x=b*a) ∧
      ∃ φ : H v → ℂ, (∀ b t, upper b t → ∀ a∈J, φ (b*a)=val t) ∧ sums v J f N φ
    (∀ᶠ v in Filter.cofinite, ∀ b, e v b=b) →
    (∀ v b, b∈K' v ↔ e v b∈K v) →
    ∃ (E : A ≃ₜ* A) (D : F ≃ₗ[ℂ] F),
      (∀ x : A, ∀ v, E x v=e v (x v)) ∧
      (∀ x : A, ∀ v, E.symm x v=(e v).symm (x v)) ∧
      (∀ v b, E (loc v b)=loc v (e v b)) ∧
      (∀ f x, D f x=f (E.symm x)) ∧ (∀ f x, D f (E x)=f x) ∧
      (∀ a f, D (tr a f)=tr (E a) (D f)) ∧
      ∀ (f : F) (N : B),
        let f' := D f
        let N' := N.map D.toLinearMap
        (∀ y, D y∈N' ↔ y∈N) ∧ (span f).map D.toLinearMap=span f' ∧
        (adm f ↔ adm f') ∧
        (∀ rat rat' : A → Prop, (∀ x, rat x ↔ rat' (E x)) →
          (source rat f N ↔ source rat' f' N')) ∧
        (∀ U y, prodFix U K' y N ↔ prodFix U K (D y) N') ∧
        (∀ U, (∃ y∈span f, y∉N ∧ prodFix U K' y N) ↔
          ∃ z∈span f', z∉N' ∧ prodFix U K z N') ∧
        ∀ v : P,
          (∀ y, fixed v (K' v) N y ↔ fixed v (K v) N' (D y)) ∧
          (good v (K' v) f N ↔ good v (K v) f' N') ∧
          (∀ b R, reps v (K' v) b R ↔ reps v (K v) (e v b) (R.image (e v))) ∧
          (∀ χ, eig v (K' v) f N (χ ∘ e v) ↔ eig v (K v) f' N' χ) ∧
          (∀ φ, sums v (K' v) f N (φ ∘ e v) ↔ sums v (K v) f' N' φ) ∧
          ∀ (X : Type) (upper : H v → X → Prop) (val : X → ℂ),
            (sat v (K' v) f N X (upper ∘ e v) val ↔ sat v (K v) f' N' X upper val)) := by
  classical

  intro P H _ _ K K' e A F B loc tr span adm source fixed good prodFix reps eig sums sat h hk
  have mp : ∀ᶠ i in cofinite, Set.MapsTo (e i) (K i : Set _) (K i) :=
    h.mono fun i hi x hx => by rw [hi];exact hx
  have mi : ∀ᶠ i in cofinite, Set.MapsTo (e i).symm (K i : Set _) (K i) :=
    h.mono fun i hi x hx => by rw [show (e i).symm x = x by exact (e i).injective (by rw [ContinuousMulEquiv.apply_symm_apply,hi])];exact hx
  let E : A ≃ₜ* A := {
    toFun := RestrictedProduct.mapAlong H H id tendsto_id (fun i => e i) mp
    invFun := RestrictedProduct.mapAlong H H id tendsto_id (fun i => (e i).symm) mi
    left_inv := fun x => RestrictedProduct.ext _ _ fun i => (e i).symm_apply_apply _
    right_inv := fun x => RestrictedProduct.ext _ _ fun i => (e i).apply_symm_apply _
    map_mul' := fun x y => RestrictedProduct.ext _ _ fun i => map_mul (e i) (x i) (y i)
    continuous_toFun := RestrictedProduct.mapAlong_continuous H H id tendsto_id _ mp fun i => (e i).continuous
    continuous_invFun := RestrictedProduct.mapAlong_continuous H H id tendsto_id _ mi fun i => (e i).symm.continuous }
  let D : F ≃ₗ[ℂ] F := {
    toFun := fun f x => f (E.symm x)
    invFun := fun f x => f (E x)
    left_inv := fun f => funext fun x => congrArg f (E.symm_apply_apply x)
    right_inv := fun f => funext fun x => congrArg f (E.apply_symm_apply x)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have es (v) (b : H v) : E (loc v b) = loc v (e v b) := by
    apply RestrictedProduct.ext
    intro i
    change e i (RestrictedProduct.mulSingle K v b i) = RestrictedProduct.mulSingle K v (e v b) i
    by_cases h : i = v
    · subst i;simp
    simp [h,Ne.symm h]
  have de (f : F) (x) : D f (E x) = f x := congrArg f (E.symm_apply_apply x)
  have dt (a f) : D (tr a f) = tr (E a) (D f) := by
    ext x
    obtain ⟨y,rfl⟩ := E.surjective x
    rw [de]
    change f (y*a) = D f (E y * E a)
    rw [← map_mul,de]
  have ds (f : F) : (span f).map D.toLinearMap = span (D f) := by
    unfold span
    rw [Submodule.map_span,← Set.range_comp]
    change Submodule.span ℂ (Set.range fun a => D (tr a f)) = _
    simp only [dt]
    rw [show (fun a => tr (E a) (D f)) = (fun y => tr y (D f)) ∘ E from rfl,
      E.surjective.range_comp]
  have dm (N : B) (y : F) : D y ∈ N.map D.toLinearMap ↔ y ∈ N :=
    by rw [Submodule.mem_map_equiv,D.symm_apply_apply]
  have sm (f y : F) : D y ∈ span (D f) ↔ y ∈ span f := by rw [← ds];exact dm _ _
  have dmj := show Function.Injective (Submodule.map D.toLinearMap) from
    Submodule.map_injective_of_injective D.injective
  refine ⟨E,D,fun _ _ => rfl,fun _ _ => rfl,es,fun _ _ => rfl,de,dt,?_⟩
  intro f N f' N'
  refine ⟨dm _ ,ds _,?_⟩


  have ad : adm f ↔ adm (D f) := by
    have su : Function.Surjective (fun J : Subgroup A => J.comap E.symm.toMonoidHom) := by
      intro J
      refine ⟨J.comap E.toMonoidHom,?_⟩
      ext x
      change E (E.symm x) ∈ J ↔ _
      rw [E.apply_symm_apply]
    have sd : Function.Surjective (Submodule.map D.toLinearMap) := by
      intro Y
      refine ⟨Y.comap D.toLinearMap,?_⟩
      ext x
      obtain ⟨x,rfl⟩ := D.surjective x
      rw [dm]; rfl
    unfold adm
    conv_rhs => rw [su.forall]
    refine forall_congr' fun J => imp_congr ?_ ?_
    · exact (E.symm.toHomeomorph.isOpen_preimage).symm
    conv_rhs => rw [sd.exists]
    refine exists_congr fun Y => and_congr ?_ ?_
    · exact ⟨fun h => Module.Finite.equiv (D.submoduleMap Y),
        fun h => Module.Finite.equiv (D.submoduleMap Y).symm⟩
    conv_rhs => rw [D.surjective.forall]
    refine forall_congr' fun g => imp_congr (sm f g).symm (imp_congr ?_ (dm Y g).symm)
    conv_rhs => rw [E.surjective.forall]
    refine forall_congr' fun j => ?_
    change (j ∈ J → _) ↔ (E.symm (E j) ∈ J → _)
    rw [E.symm_apply_apply,← dt,D.injective.eq_iff]
  have pf (U y) : prodFix U K' y N ↔ prodFix U K (D y) N' := by
    unfold prodFix N'
    conv_rhs => rw [E.surjective.forall]
    refine forall_congr' fun a => imp_congr ?_ (imp_congr ?_ ?_)
    · exact forall_congr' fun v => imp_congr Iff.rfl (hk v _)
    · refine forall_congr' fun v => imp_congr Iff.rfl ?_
      change a v = 1 ↔ e v (a v) = 1
      simp
    rw [← dt,← map_sub,dm]
  refine ⟨ad,?_,pf,?_,?_⟩
  · intro rat rat' eq
    have lc (g : F) : IsLocallyConstant (fun a => tr a g) ↔
        IsLocallyConstant (fun a => tr a (D g)) := by
      constructor
      · intro u
        simpa only [Function.comp_def,dt,E.apply_symm_apply] using
          ((u.comp D).comp_continuous (show Continuous (⇑E.symm) from E.symm.continuous))
      intro u
      simpa only [Function.comp_def,← dt,D.symm_apply_apply] using ((u.comp D.symm).comp_continuous (show Continuous (⇑E) from E.continuous))
    unfold source f' N'
    refine and_congr ?_ (and_congr (not_congr (dm N f).symm) (and_congr ?_
      (and_congr ?_ (and_congr ?_ ad))))
    · rw [← ds];exact (Submodule.map_le_map_iff_of_injective D.injective _ _).symm
    · conv_rhs => rw [D.surjective.forall]
      refine forall_congr' fun g => imp_congr (dm N g).symm ?_
      conv_rhs => rw [E.surjective.forall]
      simp only [← dt,dm]
    · conv_rhs => rw [E.surjective.forall]
      refine forall_congr' fun b => imp_congr (eq b) ?_
      conv_rhs => rw [E.surjective.forall]
      simp only [← map_mul,de]
    · conv_rhs => rw [D.surjective.forall]
      refine forall_congr' fun g => imp_congr (sm f g).symm (and_congr (lc g)
        (imp_congr (not_congr (dm N g).symm) ?_))
      rw [← ds,← ds,← Submodule.map_sup,dmj.eq_iff]
  · intro U
    unfold f' N'
    conv_rhs => rw [D.surjective.exists]
    simp only [sm,dm,pf,N']
    rfl
  intro v


  have fx (y) : fixed v (K' v) N y ↔ fixed v (K v) N' (D y) := by
    unfold fixed N'
    conv_rhs => rw [(e v).surjective.forall]
    refine forall_congr' fun b => imp_congr (hk v _) ?_
    rw [← es,← dt,← map_sub,dm]
  have dc (b x) : x ∈ DoubleCoset.doubleCoset b (K' v) (K' v) ↔
      e v x ∈ DoubleCoset.doubleCoset (e v b) (K v) (K v) := by
    rw [DoubleCoset.mem_doubleCoset,DoubleCoset.mem_doubleCoset]
    conv_rhs => rw [(e v).surjective.exists]
    refine exists_congr fun a => and_congr (hk v _) ?_
    conv_rhs => rw [(e v).surjective.exists]
    refine exists_congr fun c => and_congr (hk v _) ?_
    rw [← map_mul,← map_mul,(e v).injective.eq_iff]
  have sr : Function.Surjective (fun R : Finset (H v) => R.image (e v)) := by
    exact fun R => ⟨R.image (e v).symm,by simp [Finset.image_image]⟩
  have rr (b R) : reps v (K' v) b R ↔ reps v (K v) (e v b) (R.image (e v)) := by
    unfold reps
    refine and_congr ?_ ?_
    · simp only [Finset.forall_mem_image,dc]
    conv_rhs => rw [(e v).surjective.forall]
    refine forall_congr' fun a => imp_congr (dc b _) ?_
    let z : ↥R → ↥(R.image (e v)) := fun y => ⟨_,Finset.mem_image_of_mem (e v) y.property⟩
    have bz : Function.Bijective z := by
      refine ⟨fun i j eq => Subtype.ext ((e v).injective (congrArg Subtype.val eq)),?_⟩
      rintro ⟨x,hx⟩
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨⟨y,hy⟩,rfl⟩
    apply (Equiv.ofBijective z bz).existsUnique_congr
    intro y
    change _ ↔ (e v y.val)⁻¹ * e v a ∈ K v
    rw [← map_inv,← map_mul,← hk]
  have ss (R : Finset (H v)) (y : F) (z : ℂ) :
      (∑ a∈R, tr (loc v a) y) - z • y ∈ N ↔
      (∑ a∈R.image (e v), tr (loc v a) (D y)) - z • D y ∈ N' := by
    unfold N'
    rw [← dm N, map_sub,map_sum,map_smul,Finset.sum_image (e v).injective.injOn]
    simp only [dt,es]
  have smv (φ : H v → ℂ) : sums v (K' v) f N (φ ∘ e v) ↔ sums v (K v) f' N' φ := by
    unfold sums f'
    conv_rhs => rw [(e v).surjective.forall]
    refine forall_congr' fun b => and_congr ?_ ?_
    · conv_rhs => rw [sr.exists]
      exact exists_congr (rr b)
    conv_rhs => rw [sr.forall]
    refine forall_congr' fun R => imp_congr (rr _ _) ?_
    conv_rhs => rw [D.surjective.forall]
    refine forall_congr' fun y => imp_congr (sm _ _).symm (imp_congr (fx _) ?_)
    rw [show (∑ y ∈ R.image (e v), φ y) = ∑ y ∈ R, φ (e v y) from Finset.sum_image (e v).injective.injOn]
    exact ss R y _
  refine ⟨fx,?_,rr,?_,smv,?_⟩
  · unfold good f' N'
    conv_rhs => rw [D.surjective.exists]
    exact exists_congr fun y => and_congr (sm _ _).symm (and_congr (not_congr (dm _ _).symm) (fx _))
  · intro χ
    unfold eig f'
    conv_rhs => rw [(e v).surjective.forall]
    refine forall_congr' fun b => ?_
    conv_rhs => rw [sr.forall]
    refine forall_congr' fun R => imp_congr (rr _ _) ?_
    conv_rhs => rw [D.surjective.forall]
    exact forall_congr' fun y => imp_congr (sm _ _).symm (imp_congr (fx _) (ss _ _ _))
  intro X upper val
  unfold sat
  refine and_congr ?_ ?_
  · conv_rhs => rw [(e v).surjective.forall]
    refine forall_congr' fun x => ?_
    conv_rhs => rw [(e v).surjective.exists]
    refine exists_congr fun b => exists_congr fun t => and_congr Iff.rfl ?_
    conv_rhs => rw [(e v).surjective.exists]
    refine exists_congr fun a => and_congr (hk v _) ?_
    rw [← map_mul,(e v).injective.eq_iff]
  have ps : Function.Surjective (fun φ : H v → ℂ => φ ∘ e v) :=
    fun ψ => ⟨ψ ∘ (e v).symm,by ext;simp⟩
  rw [ps.exists]
  refine exists_congr fun φ => and_congr ?_ (smv _)
  conv_rhs => rw [(e v).surjective.forall]
  refine forall_congr' fun b => forall_congr' fun t => imp_congr Iff.rfl ?_
  conv_rhs => rw [(e v).surjective.forall]
  refine forall_congr' fun a => imp_congr (hk v _) ?_
  simp only [Function.comp_apply,map_mul]
