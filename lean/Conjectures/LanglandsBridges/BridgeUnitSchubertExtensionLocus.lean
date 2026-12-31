import Mathlib

theorem Conjectures.LanglandsBridges.BridgeUnitSchubertExtensionLocus : (by
  classical
  exact
    ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (t : A),
    Function.Injective (fun x : A => t * x) →
    ∀ (D : Type) [CommRing D] [Algebra R D] [Module.Finite R D] [Module.Projective R D]
      (p : A →ₐ[R] D), Function.Surjective p →
    RingHom.ker p.toRingHom = Ideal.span ({t} : Set A) →
    ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
      (s : B →ₐ[A] Localization.Away t),
    let extn := fun (E : Type) [CommRing E] [Algebra R E] =>
      let M := TensorProduct R A E
      let a := algebraMap A M
      let h : Localization.Away t →+* Localization.Away (a t) :=
        IsLocalization.Away.map (Localization.Away t) (Localization.Away (a t)) a t
      fun v : B →ₐ[A] M => ∀ b, algebraMap M (Localization.Away (a t)) (v b) = h (s b)
    ∃! I : Ideal R, I.FG ∧
      (∀ (E : Type) [CommRing E] [Algebra R E],
        (∃ v, extn E v) ↔ I ≤ RingHom.ker (algebraMap R E)) ∧
      (∀ (E : Type) [CommRing E] [Algebra R E], ∀ v w, extn E v → extn E w → v = w) ∧
      (∀ (E : Type) [CommRing E] [Algebra R E], ∀ (F : Type) [CommRing F]
        [Algebra E F] [Algebra R F] [IsScalarTower R E F],
        (∃ v, extn F v) ↔ I.map (algebraMap R E) ≤ RingHom.ker (algebraMap E F))) := by
  classical
  intro R A _ _ _ t ht D _ _ _ _ p hp hk B _ _ _ s extn
  have hpt : p t = 0 := by
    change t ∈ RingHom.ker p.toRingHom
    rw [hk]
    exact Ideal.subset_span (Set.mem_singleton t)
  obtain ⟨j,hj⟩ := LinearMap.exists_rightInverse_of_surjective p.toLinearMap
    (LinearMap.range_eq_top.mpr hp)
  have hj' (x) : p (j x) = x := DFunLike.congr_fun hj x
  have hd (x : A) : ∃ y, x - j (p x) = t * y := by
    apply Ideal.mem_span_singleton.mp
    rw [← hk]
    change p _ = 0
    rw [map_sub,hj',sub_self]
  choose l hl using hd
  let L : A →ₗ[R] A :=
    { toFun := l
      map_add' := by
        intro x y
        apply ht
        change t * l (x+y) = t * (l x + l y)
        rw [mul_add,← hl,← hl,← hl,map_add,map_add]
        abel
      map_smul' := by
        intro r x
        apply ht
        change t * l (r • x) = t * (r • l x)
        rw [← hl,mul_smul_comm,← hl,map_smul,map_smul,smul_sub] }
  have hL (x) : L (t*x) = x := by
    apply ht
    change t * l (t*x) = t*x
    rw [← hl,map_mul,hpt,zero_mul,map_zero,sub_zero]
  have hin (E : Type) [CommRing E] [Algebra R E] :
      IsLeftRegular (algebraMap A (TensorProduct R A E) t) := by
    have e (x : TensorProduct R A E) :
        L.rTensor E (algebraMap A (TensorProduct R A E) t * x) = x := by
      induction x using TensorProduct.induction_on with
      | zero => rw [mul_zero,map_zero]
      | add x y hx hy => rw [mul_add,map_add,hx,hy]
      | tmul x y =>
        change L.rTensor E (TensorProduct.tmul R t 1 * TensorProduct.tmul R x y) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,LinearMap.rTensor_tmul,hL]
    exact Function.LeftInverse.injective (g := L.rTensor E) e
  obtain ⟨u,hu⟩ := Module.projective_def.mp (inferInstance : Module.Projective R D)
  have crit (n : ℕ) (x : A) : ∃ S : Finset R, ∀ (E : Type) [CommRing E] [Algebra R E],
      (algebraMap A (TensorProduct R A E) t ^ n ∣ algebraMap A (TensorProduct R A E) x) ↔
      ∀ r ∈ S, algebraMap R E r = 0 := by
    induction n generalizing x with
    | zero => exact ⟨∅,by intros; simp⟩
    | succ n ih =>
      obtain ⟨S,hS⟩ := ih (l x)
      let v := u (p x)
      refine ⟨S ∪ v.support.image v, ?_⟩
      intro E _ _
      let M := TensorProduct R A E
      let a := algebraMap A M
      constructor
      · rintro ⟨y,hy⟩
        change a x = a t ^ (n+1) * y at hy
        rw [pow_succ',mul_assoc] at hy
        have hn : a (l x) = a t ^ n * y := by
          have e := congrArg (L.rTensor E) hy
          change L.rTensor E (TensorProduct.tmul R x 1) = _ at e
          rw [LinearMap.rTensor_tmul] at e
          have he (z : M) : L.rTensor E (a t * z) = z := by
            induction z using TensorProduct.induction_on with
            | zero => rw [mul_zero,map_zero]
            | add x y hx hy => rw [mul_add,map_add,hx,hy]
            | tmul x y =>
              change L.rTensor E (TensorProduct.tmul R t 1 * TensorProduct.tmul R x y) = _
              rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,LinearMap.rTensor_tmul,hL]
          rw [he] at e
          exact e
        have hz : a (j (p x)) = 0 := by
          have e := congrArg a (hl x)
          rw [map_sub,map_mul,hy,hn] at e
          exact sub_eq_self.mp e
        intro r hr
        rcases Finset.mem_union.mp hr with h | h
        · exact (hS E).mp ⟨y,hn⟩ r h
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        let f : A →ₗ[R] R := (Finsupp.lapply i).comp (u.comp p.toLinearMap)
        have e := congrArg (fun z => TensorProduct.lid R E (f.rTensor E z)) hz
        change TensorProduct.lid R E (f.rTensor E (TensorProduct.tmul R (j (p x)) 1)) = _ at e
        rw [LinearMap.rTensor_tmul,TensorProduct.lid_tmul,Algebra.smul_def,mul_one] at e
        change algebraMap R E (u (p (j (p x))) i) = _ at e
        rw [hj',map_zero,map_zero] at e
        exact e
      · intro h
        obtain ⟨y,hy⟩ := (hS E).mpr fun r hr => h r (Finset.mem_union_left _ hr)
        have hz : a (j (p x)) = 0 := by
          have ev : Finsupp.linearCombination R id v = p x := hu _
          rw [← ev,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_sum]
          apply Finset.sum_eq_zero
          intro i hi
          rw [map_smul]
          change TensorProduct.tmul R (v i • j i) (1 : E) = 0
          rw [TensorProduct.smul_tmul,Algebra.smul_def,
            h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem v hi)),zero_mul,TensorProduct.tmul_zero]
        refine ⟨y,?_⟩
        have e := congrArg a (hl x)
        change a (l x) = a t ^ n * y at hy
        rw [map_sub,hz,sub_zero,map_mul,hy,← mul_assoc,← pow_succ'] at e
        exact e
  choose N X hX using fun b => IsLocalization.Away.surj t (s b)
  choose S hS using fun b => crit (N b) (X b)
  obtain ⟨G,hG⟩ := (Algebra.FiniteType.out (R := A) (A := B))
  let I := Ideal.span (↑(G.biUnion S) : Set R)
  have inj (E : Type) [CommRing E] [Algebra R E] :
      Function.Injective (algebraMap (TensorProduct R A E)
        (Localization.Away (algebraMap A (TensorProduct R A E) t))) := by
    apply IsLocalization.injective (M := Submonoid.powers (algebraMap A (TensorProduct R A E) t))
    rintro _ ⟨n,rfl⟩
    apply pow_mem
    apply IsRegular.mem_nonZeroDivisors
    exact ⟨hin E, fun x y e => hin E (by change _ * x = _ * y; rw [mul_comm _ x,mul_comm _ y]; exact e)⟩
  have he (E : Type) [CommRing E] [Algebra R E] :
      (∃ v, extn E v) ↔ I ≤ RingHom.ker (algebraMap R E) := by
    let M := TensorProduct R A E
    let a := algebraMap A M
    let Q := Localization.Away (a t)
    let f := algebraMap M Q
    let h := IsLocalization.Away.map (Localization.Away t) Q a t
    have hf (x) : h (algebraMap A (Localization.Away t) x) = f (a x) := by
      unfold h IsLocalization.Away.map
      exact IsLocalization.map_eq _ _
    letI : Algebra A Q := (f.comp a).toAlgebra
    let F : M →ₐ[A] Q := ⟨f,fun r => rfl⟩
    let H : B →ₐ[A] Q := ⟨h.comp s.toRingHom,fun r => by
      change h (s (algebraMap A B r)) = f (a r)
      rw [s.commutes,hf]⟩
    have e (b) : H b ∈ F.range ↔ ∀ r ∈ S b, algebraMap R E r = 0 := by
      rw [← hS b E]
      have eq := congrArg h (hX b)
      rw [map_mul,map_pow,hf,hf] at eq
      change (∃ z, f z = h (s b)) ↔ a t ^ N b ∣ a (X b)
      constructor
      · rintro ⟨z,hz⟩
        refine ⟨z,inj E ?_⟩
        change f (a (X b)) = f (a t ^ N b * z)
        rw [map_mul,map_pow,hz,mul_comm,eq]
      · rintro ⟨z,hz⟩
        refine ⟨z,((IsLocalization.Away.algebraMap_isUnit (S := Q) (a t)).pow (N b)).mul_left_inj.mp ?_⟩
        change f z * f (a t) ^ N b = h (s b) * f (a t) ^ N b
        change a (X b) = a t ^ N b * z at hz
        rw [eq,hz,map_mul,map_pow,mul_comm]
    unfold I
    rw [Ideal.span_le]
    constructor
    · rintro ⟨v,hv⟩ r hr
      obtain ⟨b,hb,hr⟩ := Finset.mem_biUnion.mp hr
      exact (e b).mp ⟨v b,hv b⟩ r hr
    · intro hI
      have le : (⊤ : Subalgebra A B) ≤ F.range.comap H := by
        rw [← hG]
        apply Algebra.adjoin_le
        intro b hb
        exact (e b).mpr fun r hr => hI (Finset.mem_biUnion.mpr ⟨b,hb,hr⟩)
      let w := H.codRestrict F.range (fun b => le (Algebra.mem_top))
      let q := AlgEquiv.ofInjective F (inj E)
      exact ⟨q.symm.toAlgHom.comp w,fun b => congrArg Subtype.val (q.apply_symm_apply (w b))⟩
  have uni (E : Type) [CommRing E] [Algebra R E] : ∀ v w, extn E v → extn E w → v = w :=
    fun v w hv hw => AlgHom.ext fun b => inj E ((hv b).trans (hw b).symm)
  refine ⟨I,⟨Submodule.fg_span (Finset.finite_toSet _),he,uni,?_⟩,?_⟩
  · intro E _ _ F _ _ _ _
    rw [he,Ideal.map_le_iff_le_comap]
    have e : Ideal.comap (algebraMap R E) (RingHom.ker (algebraMap E F)) =
        RingHom.ker (algebraMap R F) := by
      ext x
      change algebraMap E F (algebraMap R E x) = 0 ↔ algebraMap R F x = 0
      rw [IsScalarTower.algebraMap_apply R E F]
    rw [e]
  · intro J hJ
    have eq (K : Ideal R) : J ≤ K ↔ I ≤ K := by
      have e := (hJ.2.1 (R ⧸ K)).symm.trans (he (R ⧸ K))
      rwa [Ideal.Quotient.algebraMap_eq,Ideal.mk_ker] at e
    exact le_antisymm ((eq I).mpr le_rfl) ((eq J).mp le_rfl)
