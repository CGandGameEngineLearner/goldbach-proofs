import Mathlib

private lemma act261 {X W : Type} [CommGroup X] [Group W] (σ : W →* MulAut X) :
    let T := MonoidAlgebra ℂ X
    ∃ (_ : MulSemiringAction W T), ∀ w (t : T),
      w • t = MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom t := by
  let F := fun w => MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom
  have hid (x) : F 1 x = x := by
    unfold F
    rw [map_one,show (1 : MulAut X).toMonoidHom = MonoidHom.id X from rfl,
      MonoidAlgebra.mapDomainAlgHom_id]
    rfl
  have hm (u v : W) (x) : F (u*v) x = F u (F v x) := by
    unfold F
    rw [map_mul,show (σ u * σ v).toMonoidHom =
      (σ u).toMonoidHom.comp (σ v).toMonoidHom from rfl,
      MonoidAlgebra.mapDomainAlgHom_comp]
    rfl
  let act : MulSemiringAction W (MonoidAlgebra ℂ X) := {
    smul := fun w x => F w x
    one_smul := hid
    mul_smul := hm
    smul_zero := fun w => map_zero (F w)
    smul_add := fun w => map_add (F w)
    smul_one := fun w => map_one (F w)
    smul_mul := fun w => map_mul (F w)
  }
  exact ⟨act,fun _ _ => rfl⟩

lemma sub261 {T J : Type} [CommRing T] [Algebra ℂ T] (P : J → T)
    [Algebra (MvPolynomial J ℂ) T] [IsScalarTower ℂ (MvPolynomial J ℂ) T]
    (hx : ∀ j, algebraMap (MvPolynomial J ℂ) T (MvPolynomial.X j) = P j)
    (hint : ∀ t : T, IsIntegral (MvPolynomial J ℂ) t) :
    let A := MvPolynomial J ℂ
    ∀ B : Subalgebra ℂ T, (∀ j, P j ∈ B) →
      ∃ (_ : Algebra A B), IsScalarTower ℂ A B ∧
        (∀ j, (algebraMap A B (MvPolynomial.X j)).val = P j) ∧
        (∀ b : B, IsIntegral A b) ∧
        ∃ i : B →ₐ[A] T, Function.Injective i ∧ ∀ b, i b = b.val := by
  intro A B hb
  let q : A →ₐ[ℂ] B := MvPolynomial.aeval (fun j => (⟨P j,hb j⟩ : B))
  have hq (j : J) : q (MvPolynomial.X j) = (⟨P j,hb j⟩ : B) := MvPolynomial.aeval_X _ _
  have he : B.val.comp q = IsScalarTower.toAlgHom ℂ A T := by
    apply MvPolynomial.algHom_ext
    intro j
    change (q (MvPolynomial.X j)).val = algebraMap (MvPolynomial J ℂ) T (MvPolynomial.X j)
    rw [hq,hx]
  let _ : Algebra A B := q.toRingHom.toAlgebra
  let i : B →ₐ[A] T :=
    { B.val.toRingHom with
      commutes' := fun a => DFunLike.congr_fun he a }
  have hi : Function.Injective i := Subtype.val_injective
  refine ⟨inferInstance,IsScalarTower.of_algebraMap_eq (fun z => (q.commutes z).symm),?_,?_,
    i,hi,fun _ => rfl⟩
  · intro j
    exact congrArg Subtype.val (hq j)
  · intro b
    exact (isIntegral_algHom_iff i hi).mp (hint (i b))

lemma span261 {X W J : Type} [CommGroup X] [Group W] [Fintype W]
    (σ : W →* MulAut X) (P : J → MonoidAlgebra ℂ X) (ht : X → ℕ)
    (hh : ∀ w m, ht (σ w m) = ht m)
    (hi : ∀ j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (P j) = P j)
    (hp : ∀ m, ∃ j, (P j).coeff m ≠ 0 ∧ ∀ x, (P j).coeff x ≠ 0 →
      ht x < ht m ∨ ∃ w, x = σ w m) :
    ∀ t : MonoidAlgebra ℂ X,
      (∀ w : W, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom t = t) ↔
        t ∈ Submodule.span ℂ (Set.range P) := by
  classical
  let C := Submodule.span ℂ (Set.range P)
  let inv := fun u : MonoidAlgebra ℂ X =>
    ∀ w : W, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom u = u
  have eqc (u : MonoidAlgebra ℂ X) (hu : inv u) (w : W) (m : X) :
      u.coeff (σ w m) = u.coeff m := by
    conv => lhs; rw [← hu w]
    exact Finsupp.mapDomain_apply_of_injective (σ w).injective u.coeff m
  have aux (n : ℕ) : ∀ u, inv u → (∀ x, u.coeff x ≠ 0 → ht x < n) → u ∈ C := by
    induction n with
    | zero =>
      intro u _ hu
      have he : u = 0 := by
        ext x
        change u.coeff x = 0
        by_contra hn
        exact Nat.not_lt_zero _ (hu x hn)
      rw [he]
      exact C.zero_mem
    | succ n ih =>
      have step (s : Finset X) : ∀ u, inv u →
          (∀ x, u.coeff x ≠ 0 → ht x < n ∨ ht x = n ∧ x ∈ s) → u ∈ C := by
        induction s using Finset.induction_on with
        | empty =>
          intro u hu hb
          exact ih u hu (fun x hx => by simpa using hb x hx)
        | @insert a s _ is =>
          intro u hu hb
          by_cases hn : ht a = n
          · obtain ⟨j,hj,hb'⟩ := hp a
            let c := u.coeff a / (P j).coeff a
            let z := u - c • P j
            have hz : inv z := by
              intro w
              unfold z
              rw [map_sub,map_smul,hu w,hi j w]
            have hza : z.coeff a = 0 := by
              change u.coeff a - c * (P j).coeff a = 0
              rw [sub_eq_zero]
              exact (div_mul_cancel₀ _ hj).symm
            have hzc : z ∈ C := by
              apply is z hz
              intro x hx
              by_cases hx' : (P j).coeff x = 0
              · have hux : u.coeff x ≠ 0 := by
                  intro he
                  apply hx
                  change u.coeff x - c * (P j).coeff x = 0
                  rw [he,hx',mul_zero,sub_zero]
                have he : x ≠ a := fun e => hx (e.symm ▸ hza)
                simpa only [Finset.mem_insert,he,false_or] using hb x hux
              · rcases hb' x hx' with he|⟨w,rfl⟩
                · exact Or.inl (he.trans_eq hn)
                · exact (hx ((eqc z hz w a).trans hza)).elim
            have hc : c • P j ∈ C := C.smul_mem c (Submodule.subset_span ⟨j,rfl⟩)
            simpa only [z,sub_add_cancel] using C.add_mem hzc hc
          · apply is u hu
            intro x hx
            rcases hb x hx with hl|⟨hl,hm⟩
            · exact Or.inl hl
            · exact Or.inr ⟨hl,(Finset.mem_insert.mp hm).resolve_left
                (fun e => hn (e ▸ hl))⟩
      intro u hu hb
      apply step u.coeff.support u hu
      intro x hx
      have := hb x hx
      by_cases hlt : ht x < n
      · exact Or.inl hlt
      exact Or.inr ⟨by omega,Finsupp.mem_support_iff.mpr hx⟩
  intro t
  constructor
  · intro h
    exact aux (t.coeff.support.sup ht + 1) t h
      (fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f:=ht) (Finsupp.mem_support_iff.mpr hx)))
  · intro h
    induction h using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨j,rfl⟩ := ht
      exact hi j
    | zero => intro w; exact map_zero _
    | add x y _ _ hx hy => intro w; rw [map_add,hx w,hy w]
    | smul a x _ hx => intro w; rw [map_smul,hx w]

set_option maxHeartbeats 3000000 in

theorem Conjectures.LanglandsBridges.BridgeV1WeylSatakeInvariantAlgebra : (by
  classical
  exact
    ∀ (X W J : Type) [CommGroup X] [Group W] [Fintype W]
      (σ : W →* MulAut X) (P : J → MonoidAlgebra ℂ X) (ht : X → ℕ),
    (∀ w m, ht (σ w m) = ht m) →
    (∀ j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (P j) = P j) →
    (∀ m, ∃ j, (P j).coeff m ≠ 0 ∧ ∀ x, (P j).coeff x ≠ 0 →
      ht x < ht m ∨ ∃ w, x = σ w m) →
    let T := MonoidAlgebra ℂ X
    let A := MvPolynomial J ℂ
    ∃ (_ : Algebra A T) (_ : MulSemiringAction W T),
      IsScalarTower ℂ A T ∧ SMulCommClass W A T ∧ Algebra.IsInvariant A T W ∧
      (∀ w (t : T), w • t = MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom t) ∧
      (∀ j, algebraMap A T (MvPolynomial.X j) = P j) ∧
      (∀ t : T, (∀ w : W, w • t = t) ↔ t ∈ Submodule.span ℂ (Set.range P)) ∧
      ∀ B : Subalgebra ℂ T, (∀ j, P j ∈ B) →
        ∃ (_ : Algebra A B), IsScalarTower ℂ A B ∧
          (∀ j, (algebraMap A B (MvPolynomial.X j)).val = P j) ∧
          (∀ b : B, IsIntegral A b) ∧
          ∃ i : B →ₐ[A] T, Function.Injective i ∧ ∀ b, i b = b.val) := by
  classical
  intro X W J _ _ _ σ P ht hh hi hp T A
  let a : A →ₐ[ℂ] T := MvPolynomial.aeval P
  letI alg : Algebra A T := a.toRingHom.toAlgebra
  have he (j : J) : a (MvPolynomial.X j) = P j := MvPolynomial.aeval_X P j
  have hx (j : J) : algebraMap A T (MvPolynomial.X j) = P j := he j
  letI tower : IsScalarTower ℂ A T := IsScalarTower.of_algebraMap_eq (fun z => (a.commutes z).symm)
  obtain ⟨act,hact⟩ := act261 σ
  letI : MulSemiringAction W T := act
  have fix (t : T) : (∀ w : W, w • t = t) ↔ t ∈ Submodule.span ℂ (Set.range P) := by
    simp only [hact]
    exact span261 σ P ht hh hi hp t
  have comm : SMulCommClass W A T := by
    constructor
    intro w f t
    let g : T →ₐ[ℂ] T := MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom
    have comp : g.comp a = a := MvPolynomial.algHom_ext fun j => by
      rw [AlgHom.comp_apply,he]
      exact hi j w
    have hfa : g (a f) = a f := DFunLike.congr_fun comp f
    rw [Algebra.smul_def,Algebra.smul_def,hact,hact]
    change g (a f * t) = a f * g t
    rw [map_mul,hfa]
  have hsp : Submodule.span ℂ (Set.range P) ≤ a.range.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (a.mem_range).mpr ⟨_,he j⟩
  letI inv : Algebra.IsInvariant A T W := ⟨fun t h => (a.mem_range).mp (hsp ((fix t).mp h))⟩
  have hint : Algebra.IsIntegral A T := Algebra.IsInvariant.isIntegral A T W
  exact ⟨alg,act,tower,comm,inv,hact,hx,fix,sub261 P hx hint.isIntegral⟩
