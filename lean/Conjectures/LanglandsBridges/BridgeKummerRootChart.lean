import Mathlib
open Polynomial
set_option maxHeartbeats 2400000 in

theorem Conjectures.LanglandsBridges.BridgeKummerRootChart : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] (u : Rˣ),
      IsUnit (2 : R) →
      let A := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C u.val)
      let t : A := AdjoinRoot.root _
      Module.Finite R A ∧ Algebra.Etale R A ∧
      (∃ b : Module.Basis (Fin 2) R A, b 0 = 1 ∧ b 1 = t) ∧
      ∀ (S : Type) [CommRing S] [Algebra R S],
        ∃ e : (A →ₐ[R] S) ≃ {x : Sˣ // x.val ^ 2 = algebraMap R S u.val},
          ∀ f, (e f).val.val = f t) := by
  classical
  intro R _ u htwo A t
  let f : R[X] := X ^ 2 - C u.val
  have hm : f.Monic := monic_X_pow_sub_C _ (by decide)
  have hz : aeval t f = 0 := by
    change aeval (AdjoinRoot.root f) f = 0
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero]
  have ht : t^2 = algebraMap R A u.val := by
    simpa only [f,map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero] using hz
  have hu : IsUnit t := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (ht.symm ▸ u.isUnit.map (algebraMap R A))
  have lift (S : Type) [CommRing S] [Algebra R S] (x : S) (h : aeval x f = 0) :
      ∃ v : A →ₐ[R] S, v t = x := by
    let v := AdjoinRoot.liftAlgHom f (Algebra.ofId R S) x
      (show eval₂ _ x f = 0 from h)
    exact ⟨v,AdjoinRoot.liftAlgHom_root _ _ _ _⟩
  refine ⟨Module.Finite.of_basis (AdjoinRoot.powerBasis' hm).basis,?_,?_,?_⟩
  · let P : StandardEtalePair R :=
      ⟨f,hm,derivative f,1,0,1,by simp⟩
    have hP : P.HasMap t := by
      refine ⟨hz,?_⟩
      have ht2 := htwo.map (algebraMap R A)
      change IsUnit (aeval t (derivative f))
      simpa [f,derivative_pow] using ht2.mul hu
    obtain ⟨l,hl⟩ := lift P.Ring P.X P.hasMap_X.1
    let m := P.lift t hP
    have hmt : m P.X = t := P.lift_X t hP
    apply Algebra.Etale.of_equiv (AlgEquiv.ofAlgHom m l ?_ ?_)
    · apply AdjoinRoot.algHom_ext
      change m (l t) = t
      rw [hl,hmt]
    · apply StandardEtalePair.hom_ext (P:=P)
      change l (m P.X) = P.X
      rw [hmt,hl]
  · cases subsingleton_or_nontrivial R with
    | inl h =>
      letI : Subsingleton A := Module.subsingleton R A
      exact ⟨Module.Basis.ofEquivFun (LinearEquiv.ofSubsingleton _ _),Subsingleton.elim _ _,Subsingleton.elim _ _⟩
    | inr h =>
      let b := AdjoinRoot.powerBasis' hm
      have hd : b.dim = 2 := natDegree_X_pow_sub_C _
      refine ⟨b.basis.reindex (finCongr hd),?_,?_⟩
      · rw [Module.Basis.reindex_apply,b.basis_eq_pow]
        exact pow_zero b.gen
      · rw [Module.Basis.reindex_apply,b.basis_eq_pow]
        exact pow_one b.gen
  · intro S _ _
    have eq (v : A →ₐ[R] S) : (v t)^2 = algebraMap R S u.val := by
      rw [←map_pow,ht,v.commutes]
    have unit (v : A →ₐ[R] S) : IsUnit (v t) := hu.map v
    let F : (A →ₐ[R] S) → {x : Sˣ // x.val ^ 2 = algebraMap R S u.val} :=
      fun v => ⟨(unit v).unit,eq v⟩
    have bij : Function.Bijective F := by
      constructor
      · intro v w h
        apply AdjoinRoot.algHom_ext
        exact congrArg (fun x : {x : Sˣ // x.val ^ 2 = algebraMap R S u.val} => x.val.val) h
      · intro z
        obtain ⟨v,hv⟩ := lift S z.val.val (by simp [f,z.property])
        exact ⟨v,Subtype.ext (Units.ext hv)⟩
    exact ⟨Equiv.ofBijective F bij,fun _ => rfl⟩
