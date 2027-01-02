import Conjectures.LanglandsBridges.Assembly.LiuV4.TransportDesc
namespace LiuGlobalTransfer.Extension
open ICv MvPolynomial
set_option maxHeartbeats 3000000
variable {I J B E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field B] [IsAlgClosed B] [Field E]
  {S : Set (MvPolynomial (Z I) ℤ)} {T : Set (MvPolynomial (Z J) ℤ)}
  {G₀ : Subgroup (G I B)} {H₀ : Subgroup (G J B)}
theorem spread (ι : B →+* E) (hG : ∀ g, g∈G₀ ↔ good S g)
    (P : ∀ {A : Type} [CommRing A], G I A → G I A → A)
    (nat : ∀ {A D : Type} [CommRing A] [CommRing D] (i : A →+* D) (x y : G I A),
      i (P x y) = P (mp i x) (mp i y))
    (hz : ∀ x y : G₀, P x.val y.val = 0)
    {x y : G I E} (hx : good S x) (hy : good S y) : P x y = 0 := by
  classical
  by_contra he
  let := ι.toAlgebra
  let t := P x y
  let D := insert t⁻¹ (Set.range (coord x) ∪ Set.range (coord y))
  let A := Algebra.adjoin B D
  have : Algebra.FiniteType B A :=
    Algebra.FiniteType.adjoin_of_finite (((Set.finite_range _).union (Set.finite_range _)).insert _)
  let i := A.val.toRingHom
  obtain ⟨a,ha⟩ := lift A x (fun z => Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Or.inl (Set.mem_range_self z))))
  obtain ⟨b,hb⟩ := lift A y (fun z => Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Or.inr (Set.mem_range_self z))))
  have inj : Function.Injective i := fun _ _ h => Subtype.ext h
  have aa : good S a := fun p hp => inj (by rw [evmap,show mp i a = x from ha,hx p hp,map_zero])
  have bb : good S b := fun p hp => inj (by rw [evmap,show mp i b = y from hb,hy p hp,map_zero])
  obtain ⟨φ⟩ := point B A
  have m0 : φ (P a b) = 0 := by
    rw [nat]
    exact hz ⟨_,(hG _).mpr (go φ aa)⟩ ⟨_,(hG _).mpr (go φ bb)⟩
  let u : A := ⟨t⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have r : P a b * u = 1 := inj (by
    rw [map_mul,nat,show mp i a = x from ha,show mp i b = y from hb,map_one]
    exact mul_inv_cancel₀ he)
  have z := congrArg φ r
  rw [map_mul,m0,zero_mul,map_one] at z
  exact zero_ne_one z


abbrev Pol (I J : Type) := Z J → MvPolynomial (Z I) ℤ
noncomputable def applyP {A : Type} [CommRing A] (f : Pol I J) (x : G I A) (i : Z J) :=
  ev x (f i)

omit [Fintype J] [DecidableEq J] [IsAlgClosed B] in theorem subst {A : Type} [CommRing A] [Algebra B A] (f : Pol I J)
    (x : G I A) (p : MvPolynomial (Z J) B) :
    aeval (coord x) (aeval (fun j => MvPolynomial.map (algebraMap ℤ B) (f j)) p) =
      aeval (applyP f x) p := by
  rw [← AlgHom.comp_apply,comp_aeval]
  simp only [aeval_map_algebraMap]
  rfl
variable {F : Type} [Field F]

variable {G₁ : Subgroup (G I (AlgebraicClosure F))} {H₁ : Subgroup (G J (AlgebraicClosure F))}
theorem image (ι : AlgebraicClosure F →+* E) (hG : ∀ g, g∈G₁ ↔ good S g) (hH : ∀ g, g∈H₁ ↔ good T g)
    (e : G₁ ≃* H₁) (f : Pol I J) (hf : ∀ x : G₁, applyP f x.val = coord (e x).val)
    {x : G I E} (hx : good S x) :
    ∃ y : G J E, good T y ∧ coord y = applyP f x := by
  let := ι.toAlgebra
  apply EnvB.isPoint hH
  intro p hp
  rw [← subst]
  apply EnvB.vanE hG x hx
  apply EnvB.memI.mpr
  intro z hz
  rw [subst,hf ⟨z,hz⟩]
  exact EnvB.memI.mp hp _ (e ⟨z,hz⟩).property
end LiuGlobalTransfer.Extension
