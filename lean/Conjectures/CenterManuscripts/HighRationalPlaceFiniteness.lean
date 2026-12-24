import Mathlib
import Conjectures.CenterManuscripts.PointedBirationalGenus
import Conjectures.CenterManuscripts.FieldSplitFactorFinite
import Conjectures.CenterManuscripts.FieldPlaceGenusComparison
import Conjectures.CenterManuscripts.FieldPlaceResidueDegree
import Conjectures.CenterManuscripts.FieldSmoothHighFinite

/- Uses the Goldbach archive (closure 9e2cfa629ff6), in particular the
plane finiteness theorem through FieldSmoothHighFinite from Alpöge et al.,
lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16 (Apache-2.0). -/

/- The only fibres lost in passing from rational places to affine
coordinates are finite pole sets. Over a specified x-coordinate the poles
of 1 / (x - c) contain the entire fibre, including singular centres. -/
namespace PlaceProjection
open MvPolynomial IntermediateField
variable {K F : Type} [Field K] [Field F] [Algebra K F]

lemma generators (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F] :
    ∃ (x y : F) (G : MvPolynomial (Fin 2) K), Transcendental K x ∧
      adjoin K ({x,y} : Set F) = ⊤ ∧ Irreducible G ∧ aeval ![x,y] G = 0 := by
  let j := IsScalarTower.toAlgHom K (RatFunc K) F
  let x := j RatFunc.X
  obtain ⟨y,hy⟩ := Field.exists_primitive_element (RatFunc K) F
  have hg : adjoin K ({x,y} : Set F) = ⊤ := by
    let E := adjoin K ({x,y} : Set F)
    have sub : adjoin K ({RatFunc.X} : Set (RatFunc K)) ≤ E.comap j :=
      adjoin_simple_le_iff.mpr (subset_adjoin K _ (Set.mem_insert x _))
    rw [RatFunc.adjoin_X] at sub
    let E' : IntermediateField (RatFunc K) F :=
      { E.toSubfield with algebraMap_mem' := fun p => sub (show p ∈ ⊤ from trivial) }
    have e : adjoin (RatFunc K) ({y} : Set F) ≤ E' :=
      adjoin_simple_le_iff.mpr (subset_adjoin K _ (by simp))
    rw [hy] at e
    exact top_unique (fun z _ => e (show z ∈ ⊤ from trivial))
  have ht : Transcendental K x :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc K) F).injective).mpr
      RatFunc.transcendental_X
  let f := (aeval ![x,y] : MvPolynomial (Fin 2) K →ₐ[K] F)
  have ne : RingHom.ker f ≠ ⊥ := by
    intro e
    have hi : AlgebraicIndependent K ![x,y] :=
      algebraicIndependent_iff_injective_aeval.mpr ((RingHom.injective_iff_ker_eq_bot f).mpr e)
    have base : IsTranscendenceBasis K (fun _ : Unit => (RatFunc.X : RatFunc K)) := by
      refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
        ⟨algebraicIndependent_unique_type_iff.mpr RatFunc.transcendental_X,?_⟩
      rw [← IntermediateField.isAlgebraic_adjoin_iff_top,Set.range_const,RatFunc.adjoin_X]
      infer_instance
    have h := hi.cardinalMk_le_trdeg
    rw [← (base.algebraMap_comp (A := F)).cardinalMk_eq_trdeg] at h
    norm_num at h
  obtain ⟨G,hG,hp⟩ := (RingHom.ker_isPrime f).exists_mem_prime_of_ne_bot ne
  exact ⟨x,y,G,ht,hg,hp.irreducible,RingHom.mem_ker.mp hG⟩


open PoleFiltration Conjectures.CenterManuscripts
abbrev rational (K F : Type) [Field K] [Field F] [Algebra K F] :=
  {v : Place K F | Nonempty (↥v.1 →ₐ[K] K)}

lemma specialize {x y : F} {G : MvPolynomial (Fin 2) K}
    (he : aeval ![x,y] G = 0) (v : Place K F) (φ : v.1 →ₐ[K] K)
    (hx : x ∈ v.1) (hy : y ∈ v.1) :
    aeval ![φ ⟨x,hx⟩,φ ⟨y,hy⟩] G = 0 := by
  let f : Fin 2 → v.1 := ![⟨x,hx⟩,⟨y,hy⟩]
  have e : aeval f G = 0 := by
    apply (show Function.Injective v.1.val from Subtype.val_injective)
    rw [comp_aeval_apply,map_zero]
    have eq : (fun i => v.1.val (f i)) = ![x,y] := by funext i; fin_cases i <;> rfl
    rwa [eq]
  have h := congrArg φ e
  rw [comp_aeval_apply,map_zero] at h
  have eq : (fun i => φ (f i)) = ![φ ⟨x,hx⟩,φ ⟨y,hy⟩] := by funext i; fin_cases i <;> rfl
  rwa [eq] at h

lemma fibre {x : F} (ht : Transcendental K x) (v : Place K F)
    (φ : v.1 →ₐ[K] K) (hx : x ∈ v.1) :
    (x - algebraMap K F (φ ⟨x,hx⟩))⁻¹ ∉ v.1 := by
  let u : v.1 := ⟨x,hx⟩
  let c := φ u
  have hne : x - algebraMap K F c ≠ 0 := by
    intro h
    apply ht
    rw [sub_eq_zero.mp h]
    exact isAlgebraic_algebraMap c
  intro h
  let t : v.1 := ⟨_,h⟩
  have e : (u - algebraMap K v.1 c) * t = 1 := Subtype.ext (mul_inv_cancel₀ hne)
  have bad := congrArg φ e
  rw [map_mul,map_one,map_sub,φ.commutes,show algebraMap K K c = c from rfl,show φ u = c from rfl,
    sub_self,zero_mul] at bad
  exact zero_ne_one bad


variable [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
  [FiniteDimensional (RatFunc K) F]

lemma many_points [NumberField K] {x y : F} {G : MvPolynomial (Fin 2) K}
    (ht : Transcendental K x) (he : aeval ![x,y] G = 0) (hi : (rational K F).Infinite) :
    {u : Fin 2 → K | aeval u G = 0}.Infinite := by
  intro hf
  let poles (z : F) := {v : Place K F | z ∉ v.1}
  have hp (z : F) : (poles z).Finite := FieldPlaceFinitePoles K F z
  let fibreAt (u : Fin 2 → K) := poles (x - algebraMap K F (u 0))⁻¹
  have fin : (⋃ u ∈ {u : Fin 2 → K | aeval u G = 0}, fibreAt u).Finite :=
    hf.biUnion fun _ _ => hp _
  apply hi
  apply (((hp x).union (hp y)).union fin).subset
  rintro v ⟨φ⟩
  by_cases hx : x ∈ v.1
  · by_cases hy : y ∈ v.1
    · right
      exact Set.mem_biUnion (specialize he v φ hx hy) (fibre ht v φ hx)
    · exact Or.inl (Or.inr hy)
  · exact Or.inl (Or.inl hx)

noncomputable def g (K F : Type) [Field K] [Field F] [Algebra K F] : ℕ :=
  let A := Submodule.span K {f : Place K F → F | {v | f v ∉ v.1}.Finite}
  let B := Submodule.span K {f : Place K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}
  Module.finrank K (A ⧸ B.comap A.subtype)


open CurveDescent Conjectures.CenterManuscripts.PlaneHighAux

theorem genus_of_many [NumberField K] (hi : (rational K F).Infinite) : g K F ≤ 1 := by
  classical
  obtain ⟨x,y,G,ht,hg,hp,he⟩ := generators K F
  have pts := many_points ht he hi
  let L := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ K L
  have geom := FactorDescent.geometric L hp pts
  have low : ¬FieldSmoothHighAux.High (MvPolynomial.map (algebraMap K L) G) := by
    intro hh
    apply pts
    simpa only [aeval_eq_eval] using FieldSmoothHighAux.finite (algebraMap K L) G geom hh
  unfold FieldSmoothHighAux.High at low
  simp only [not_forall] at low
  obtain ⟨E,heE,r,s,hd,hnm⟩ := low
  obtain ⟨v,⟨φ⟩⟩ := hi.nonempty
  have hno := transfer (P := G) (K := K) (L := L) (M := E.toAffine.FunctionField)
    (x := x) (y := y) (r := r) (s := s) v φ he (fun alg => ht alg.1) hg geom ⟨hd,hnm⟩
    (fun hz hw hm => elliptic_obstruction E.toAffine hz hw hm)
  let X : RatFunc K := RatFunc.X
  have gen : IntermediateField.adjoin K ({X} : Set (RatFunc K)) = ⊤ := RatFunc.adjoin_X
  have inv : IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K)) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have a := (IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K))).inv_mem
      (IntermediateField.mem_adjoin_simple_self K X⁻¹)
    rwa [inv_inv] at a
  obtain ⟨hl,hg⟩ := CurveParts.affine (F := F) X gen
  have hr := (CurveParts.affine (F := F) X⁻¹ inv).1
  rw [map_inv₀] at hr
  refine genus_le_one (Conjectures.CenterManuscripts.FieldPlaceFinitePoles K F)
    ((map_ne_zero_iff _ (algebraMap (RatFunc K) F).injective).mpr RatFunc.X_ne_zero) hl hr hg ?_ hno
  exact (transcendental_algebraMap_iff (algebraMap (RatFunc K) F).injective).mpr
    RatFunc.transcendental_X

theorem finite [NumberField K] (h : 2 ≤ g K F) : (rational K F).Finite := by
  by_contra hi
  exact (by decide : ¬ (2:ℕ) ≤ 1) (h.trans (genus_of_many hi))

end PlaceProjection

theorem Conjectures.CenterManuscripts.HighRationalPlaceFiniteness : (by
  classical
  exact let V := fun (F : Type) [Field F] [Algebra ℚ F] => {v : Subalgebra ℚ F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (F : Type) [Field F] [Algebra ℚ F] => {v : V F | Nonempty (↥v.1 →ₐ[ℚ] ℚ)}; let genus := fun (F : Type) [Field F] [Algebra ℚ F] => let A := Submodule.span ℚ {f : V F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span ℚ {f : V F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank ℚ (A ⧸ B.comap A.subtype); ∀ (F : Type) [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F] [IsScalarTower ℚ (RatFunc ℚ) F] [FiniteDimensional (RatFunc ℚ) F], 2 ≤ genus F → (R F).Finite) := by
  intro V R genus F _ _ _ _ _ h
  exact PlaceProjection.finite (K := ℚ) (F := F) h
