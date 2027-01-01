import Mathlib

namespace TS
noncomputable section

private theorem fixed_descent {F : Type} [Field F] (x : AlgebraicClosure F)
    (hs : IsSeparable F x) (hf : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, g x = x) :
    ∃ t : F, algebraMap F (AlgebraicClosure F) t = x := by
  let S := separableClosure F (AlgebraicClosure F)
  let y : S := ⟨x,mem_separableClosure_iff.mpr hs⟩
  have h : y ∈ Set.range (algebraMap F S) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr
    intro g
    have surj : Function.Surjective (AlgEquiv.restrictNormalHom
        (F := F) (K₁ := AlgebraicClosure F) S) := AlgEquiv.restrictNormalHom_surjective _
    obtain ⟨s,rfl⟩ := surj g
    apply Subtype.ext
    exact (AlgEquiv.restrictNormalHom_apply S s y).trans (hf s)
  obtain ⟨t,ht⟩ := h
  exact ⟨t,congrArg (fun z : S => z.val) ht⟩

private theorem matrix_closure {E : Type} [TopologicalSpace E] (s : Set E)
    (x : Matrix (Fin 2) (Fin 2) E) :
    x ∈ closure {a : Matrix (Fin 2) (Fin 2) E | ∀ i j, a i j ∈ s} ↔
      ∀ i j, x i j ∈ closure s := by
  let S : Set (Fin 2 → E) := Set.pi Set.univ (fun _ => s)
  have hs : {a : Matrix (Fin 2) (Fin 2) E | ∀ i j, a i j ∈ s} =
      (Set.pi Set.univ (fun _ : Fin 2 => S) : Set (Fin 2 → Fin 2 → E)) := by
    ext a
    exact ⟨fun h i _ j _ => h i j,fun h i j => h i (Set.mem_univ _) j (Set.mem_univ _)⟩
  rw [hs]
  change (x : Fin 2 → Fin 2 → E) ∈ closure (Set.pi Set.univ (fun _ : Fin 2 => S)) ↔ _
  let u : Fin 2 → Set E := fun _ => s
  let v : Fin 2 → Set (Fin 2 → E) := fun _ => S
  have hh := mem_closure_pi (I := Set.univ) (s := v) (x := fun i j => x i j)
  refine hh.trans ⟨?_,?_⟩
  · intro h i j
    exact (mem_closure_pi (I := Set.univ) (s := u) (x := x i)).mp (h i (Set.mem_univ _)) j (Set.mem_univ _)
  · intro h i _
    exact (mem_closure_pi (I := Set.univ) (s := u) (x := x i)).mpr (fun j _ => h i j)

private abbrev LMat (E : Type) := Matrix (Fin 2) (Fin 2) E

private def baseGroup {E : Type} [Field E] (A : Subfield E) : Subgroup (LMat E)ˣ where
  carrier := {x | ∀ i j, x.val i j ∈ A}
  one_mem' := by
    intro i j
    change (1 : LMat E) i j ∈ A
    rw [Matrix.one_apply]
    split <;> simp
  mul_mem' := by
    intro x y hx hy i j
    change (x.val * y.val) i j ∈ A
    rw [Matrix.mul_apply]
    exact A.sum_mem fun l _ => A.mul_mem (hx i l) (hy l j)
  inv_mem' := by
    intro x hx i j
    change (↑x⁻¹ : LMat E) i j ∈ A
    rw [Matrix.coe_units_inv,Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv]
    apply A.mul_mem
    · apply A.inv_mem
      rw [Matrix.det_fin_two]
      exact A.sub_mem (A.mul_mem (hx 0 0) (hx 1 1)) (A.mul_mem (hx 0 1) (hx 1 0))
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact hx 1 1
    · exact A.neg_mem (hx 0 1)
    · exact A.neg_mem (hx 1 0)
    · exact hx 0 0

private def integralGroup {E : Type} [Field E] (H : Subgroup (LMat E)ˣ)
    (O : ValuationSubring E) : Subgroup H where
  carrier := {x | ∀ i j, x.val.val i j ∈ O ∧ x.val.inv i j ∈ O}
  one_mem' := by
    intro i j
    change (1 : LMat E) i j ∈ O ∧ (1 : LMat E) i j ∈ O
    rw [Matrix.one_apply]
    split <;> simp
  mul_mem' := by
    intro x y hx hy i j
    change (x.val.val * y.val.val) i j ∈ O ∧ (y.val.inv * x.val.inv) i j ∈ O
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact ⟨O.sum_mem fun l _ => O.toSubring.mul_mem (hx i l).1 (hy l j).1,
      O.sum_mem fun l _ => O.toSubring.mul_mem (hy i l).2 (hx l j).2⟩
  inv_mem' := by
    intro x hx i j
    exact (hx i j).symm

set_option maxHeartbeats 400000 in
theorem localData {F : Type} [Field F] (V : ValuationSubring (AlgebraicClosure F)) : (by
  classical
  exact
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let I := Fin 2
    let M := fun R : Type => Matrix I I R
    let σ : Γ →* Equiv.Perm I := 1
    let E := V.valuation.Completion
    let O := (Valued.v (R := E)).valuationSubring
    let inc := fun x: B => (↑(WithVal.toVal V.valuation x): E)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := closure {a: M E | ∃ b, desc b ∧ ∀ i j, a i j=inc (b i j)}
    let base := closure (Set.range fun x: F => inc (algebraMap F B x))
    ∃ (A : Subfield E) (H : Subgroup (M E)ˣ) (K : Subgroup H), (↑A : Set E) = base ∧
      (∀ x, x ∈ H ↔ x.val ∈ loc) ∧ (∀ x, x ∈ H ↔ ∀ i j, x.val i j ∈ A) ∧
      (∀ x : H, x ∈ K ↔ ∀ i j, x.val.val i j ∈ O ∧ x.val.inv i j ∈ O)) := by
  classical
  intro B Γ I M σ E O inc desc loc base
  let f : F →+* E := UniformSpace.Completion.coeRingHom.comp
    ((WithVal.equiv V.valuation).symm.toRingHom.comp (algebraMap F B))
  let A := f.fieldRange.topologicalClosure
  let H := baseGroup A
  refine ⟨A,H,integralGroup H O,rfl,?_,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  have hset : {a : M E | ∃ b, desc b ∧ ∀ i j, a i j = inc (b i j)} =
      {a : M E | ∀ i j, a i j ∈ Set.range f} := by
    ext a
    constructor
    · rintro ⟨b,⟨hs,hg⟩,ha⟩ i j
      obtain ⟨x,hx⟩ := fixed_descent (b i j) (hs i j) (fun g => (hg g i j).symm)
      exact ⟨x,(congrArg inc hx).trans (ha i j).symm⟩
    · intro ha
      change ∀ i j, ∃ x : F, f x = a i j at ha
      choose b hb using ha
      refine ⟨Matrix.of fun i j => algebraMap F B (b i j),⟨?_,?_⟩,fun i j => (hb i j).symm⟩
      · intro i j
        exact isSeparable_algebraMap _
      · intro g i j
        exact (g.commutes (b i j)).symm
  intro x
  unfold loc
  rw [hset,matrix_closure]
  rfl

end
end TS
