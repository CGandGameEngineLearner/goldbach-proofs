import Lib.Shimura.AbelianScheme.FiniteMultiplication

/-! # Integral lifts of residue points of finite flat schemes

Over an integrally closed domain with algebraically closed fraction field,
each residue point of a finite flat algebra lies on a component whose
coordinate ring is the base. The generic fibre may be disconnected.
-/

noncomputable section

namespace New.Raynaud

/-- A finite flat algebra over a normal domain with algebraically closed
fraction field lifts each specified point of a residue field, including a
point on a nonreduced fibre. -/
theorem exists_lift_of_finiteFlat {R B K L : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Flat R B]
    [Field L] [Algebra R L] (x : B →ₐ[R] L) :
    ∃ y : B →ₐ[R] R, (Algebra.ofId R L).comp y = x := by
  let Q := RingHom.ker x.toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨J,le,hJ,hOver⟩ := Q.exists_ideal_le_liesOver_of_le (q := Q.under R) (p := ⊥) bot_le
  let q := Ideal.Quotient.mkₐ R J
  have inj : Function.Injective (algebraMap R (B ⧸ J)) := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply le_antisymm _ bot_le
    intro a ha
    apply (J.mem_of_liesOver (⊥ : Ideal R) a).mpr
    exact Ideal.Quotient.eq_zero_iff_mem.mp ha
  let := (faithfulSMul_iff_algebraMap_injective R (B ⧸ J)).mpr inj
  have onto (a : B ⧸ J) : ∃ t : R, algebraMap R (B ⧸ J) t = a := by
    have int := Algebra.IsIntegral.isIntegral (R := R) a
    apply RingHom.mem_range.mp (minpoly.mem_range_of_degree_eq_one R a ?_)
    rw [← (minpoly.monic int).degree_map (algebraMap R K)]
    exact IsAlgClosed.degree_eq_one_of_irreducible K
      (((minpoly.monic int).irreducible_iff_irreducible_map_fraction_map).mp (minpoly.irreducible int))
  let e := AlgEquiv.ofBijective (Algebra.ofId R (B ⧸ J)) ⟨inj,onto⟩
  let y := e.symm.toAlgHom.comp q
  refine ⟨y,AlgHom.ext fun b ↦ ?_⟩
  have equal : q (algebraMap R B (y b)) = q b := (q.commutes _).trans (e.apply_symm_apply (q b))
  have mem : algebraMap R B (y b) - b ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp
    (show q (algebraMap R B (y b) - b) = 0 by rw [map_sub,equal,sub_self])
  have vanish : x (algebraMap R B (y b) - b) = 0 := le mem
  rw [map_sub,sub_eq_zero,x.commutes] at vanish
  exact vanish

open AlgebraicGeometry CategoryTheory CommRingCat MorphismProperty

/-- Lift a prescribed point in the special fibre of a finite flat map along
an integral point of the target. The lift retains both its image and its
specified reduction. -/
theorem exists_lift_square {R K L : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    [Field L] [Algebra R L] {X Y : Scheme} (f : X ⟶ Y) [IsFinite f] [Flat f]
    (x : Spec (of R) ⟶ Y) (v : Spec (of L) ⟶ X)
    (sq : v ≫ f = specMap (algebraMap R L) ≫ x) :
    ∃ u : Spec (of R) ⟶ X, u ≫ f = x ∧ specMap (algebraMap R L) ≫ u = v := by
  obtain ⟨B,φ,i,pb⟩ := Variety.exists_isPullback_SpecMap f x
  let : Algebra R B := φ.hom.toAlgebra
  have : Module.Finite R B := (IsFinite.SpecMap_iff φ).mp (of_isPullback pb inferInstance)
  have : Module.Flat R B := Flat.SpecMap_iff.mp (of_isPullback pb inferInstance)
  let a := specMap (algebraMap R L)
  let t : specOver R L ⟶ specOver R B := Over.homMk (pb.lift v a sq) (pb.lift_snd ..)
  obtain ⟨g,hg⟩ := specOver.map_bijective.surjective t
  obtain ⟨r,hr⟩ := exists_lift_of_finiteFlat (K := K) g
  let u := (specOver.map r).left
  have base : u ≫ Spec.map φ = 𝟙 _ := (specOver.map r).w.trans (Spec.map_id _)
  have red : a ≫ u = t.left := congrArg CommaMorphism.left
    ((specOver.map_comp r (Algebra.ofId R L)).trans ((congrArg specOver.map hr).trans hg))
  refine ⟨u ≫ i,?_,?_⟩
  · rw [Category.assoc,pb.w,← Category.assoc,base]
    exact Category.id_comp x
  · rw [← Category.assoc,red]
    exact pb.lift_fst ..

open CartesianMonoidalCategory

/-- Division by a nonzero integer in the kernel of reduction of an abelian
scheme over an algebraically closed valued field. The lift reduces to the
identity even at residue characteristic divisors of the integer. -/
theorem exists_division_specializing_to_zero {O R K L : Type} [CommRing O] [IsLocalRing O]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
    [IsFractionRing R K] [IsAlgClosed K] [Field L] [Algebra O R] [Algebra O L]
    (reduction : R →ₐ[O] L) (A : Over (Spec (of O))) [IsAbelianScheme A]
    {n : ℕ} (hn : n ≠ 0) (x : specOver O R ⟶ A) (hx : specOver.map reduction ≫ x = 0) :
    ∃ y : specOver O R ⟶ A, n • y = x ∧ specOver.map reduction ≫ y = 0 := by
  let : Algebra R L := reduction.toRingHom.toAlgebra
  let a := specOver.map reduction
  let f := n • 𝟙 A
  have : IsFinite f.left := Variety.isFinite_nsmul_id A hn
  have : IsAdditive f := isAdditive_of_universal (by simp [f,comp_nsmul,smul_add])
  have : IsIsogeny f := Variety.isIsogeny_of_locallyQuasiFinite f inferInstance
    (IsAbelianScheme.nsmul_surjective n hn)
  have square : (0 : specOver O L ⟶ A).left ≫ f.left = specMap (algebraMap R L) ≫ x.left := by
    apply congrArg CommaMorphism.left (show (0 : specOver O L ⟶ A) ≫ f = a ≫ x from ?_)
    rw [hx]
    simp [f,comp_nsmul]
  obtain ⟨u,multiple,red⟩ := exists_lift_square (K := K) f.left x.left _ square
  have base : u ≫ A.hom = (specOver O R).hom := by rw [← f.w,← Category.assoc,multiple,x.w]
  let y : specOver O R ⟶ A := Over.homMk u base
  refine ⟨y,?_,Over.OverMorphism.ext red⟩
  have m : y ≫ f = x := Over.OverMorphism.ext multiple
  simpa only [f,comp_nsmul,Category.comp_id] using m

/-- A specified formal torsion point is the first level of a compatible
division tower in the same abelian scheme. Every chosen lift specializes to zero. -/
theorem exists_division_tower {O R K L : Type} [CommRing O] [IsLocalRing O]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
    [IsFractionRing R K] [IsAlgClosed K] [Field L] [Algebra O R] [Algebra O L]
    (reduction : R →ₐ[O] L) (A : Over (Spec (of O))) [IsAbelianScheme A]
    {n : ℕ} (hn : n ≠ 0) (x : specOver O R ⟶ A) (torsion : n • x = 0)
    (special : specOver.map reduction ≫ x = 0) :
    ∃ y : ℕ → (specOver O R ⟶ A), y 0 = 0 ∧ y 1 = x ∧
      (∀ m, n • y (m + 1) = y m) ∧ ∀ m, specOver.map reduction ≫ y m = 0 := by
  let a := specOver.map reduction
  let T := {u : specOver O R ⟶ A // a ≫ u = 0}
  have lift (t : T) := exists_division_specializing_to_zero (K := K) reduction A hn t.val t.property
  let next (t : T) : T := ⟨(lift t).choose,(lift t).choose_spec.2⟩
  let tail : ℕ → T := Nat.rec ⟨x,special⟩ (fun _ t ↦ next t)
  let y : ℕ → (specOver O R ⟶ A) := fun m ↦ Nat.casesOn m 0 (fun i ↦ (tail i).val)
  refine ⟨y,rfl,rfl,?_,?_⟩
  · rintro (_ | i)
    · exact torsion
    · exact (lift (tail i)).choose_spec.1
  · rintro (_ | i)
    · exact comp_zero a
    · exact (tail i).property

end New.Raynaud
