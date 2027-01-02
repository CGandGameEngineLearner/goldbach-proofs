import Mathlib
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.GroupModel

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs on GitHub (Goldbach contributors).
Verified source files and SHA-256 digests
lean/Conjectures/GeneralizedRamanujan/InnerAdelicPresentation.lean 9c29af6508fc13b4030b12422d4a29dd49734ab058e01b719042d1694662e103
Modifications for this proof: renamed the overlapping C3, PI or InnerForms namespaces where applicable,
selected lemmas needed for this argument and adjusted their imports and references.
Licensed under Apache-2.0, see LICENSE in the root of goldbach-proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100 Field
open IntermediateField Filter
open Matrix.GeneralLinearGroup
noncomputable section
namespace InnerFormsIntegral100
variable {F K L : Type} [Field F] [Field K] [Field L] {n : ℕ} {H : GroupModel F n}

lemma lift_matrix (f : F →+* K) (x : MatGroup n K)
    (h : ∀ i j, ∃ t, f t = x.val i j) : ∃ y : MatGroup n F, map f y = x := by
  choose a ha using h
  let M : Matrix (Fin n) (Fin n) F := Matrix.of a
  have hm : f.mapMatrix M = x.val := Matrix.ext fun i j => ha i j
  have hu : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← map_ne_zero_iff f f.injective,
      RingHom.map_det, hm, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
    exact x.isUnit
  exact ⟨hu.unit, Units.ext hm⟩

lemma sep_inv {x : MatGroup n (AlgebraicClosure F)} (h : SepEntries x) :
    SepEntries (F := F) x⁻¹ := by
  let S := separableClosure F (AlgebraicClosure F)
  obtain ⟨y,rfl⟩ := lift_matrix (algebraMap S (AlgebraicClosure F)) x
    (fun i j => ⟨⟨_,mem_separableClosure_iff.mpr (h i j)⟩,rfl⟩)
  rw [← map_inv]
  exact fun i j => mem_separableClosure_iff.mp ((y⁻¹).val i j).property

lemma artin_span {V I : Type} [AddCommGroup V] [Module L V] [Fintype I]
    (f : I → K →+* L) (hf : Function.Injective f) (v : I → V)
    (W : Submodule L V) (h : ∀ x : K, ∑ i, f i x • v i ∈ W) (i : I) : v i ∈ W := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := W), Submodule.mem_dualCoannihilator]
  intro l hl
  have li : LinearIndependent L (fun j => ⇑(f j)) :=
    (linearIndependent_monoidHom K L).comp (fun j => (f j).toMonoidHom)
      (fun x y e => hf (RingHom.ext fun a => DFunLike.congr_fun e a))
  apply Fintype.linearIndependent_iff.mp li (fun j => l (v j)) _ i
  funext x
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    mul_comm] using (Submodule.mem_dualAnnihilator l).mp hl _ (h x)

lemma one_z (a : InnerCocycle H) : a.z 1 = 1 := by
  have h := a.cocycle 1 1
  rw [one_mul] at h
  have he : galMatrix (1 : absoluteGaloisGroup F) (a.z 1) = a.z 1 := by
    apply Units.ext
    exact Matrix.ext fun _ _ => rfl
  rw [he] at h
  exact mul_left_cancel ((mul_one _).trans h).symm

set_option maxHeartbeats 1000000 in
lemma matrix90 (a : InnerCocycle H) :
    ∃ u, SepEntries (F := F) u ∧ ∀ g, u⁻¹ * galMatrix g u = a.z g := by
  classical
  let A := AlgebraicClosure F
  obtain ⟨E,hfin,he⟩ := (krullTopology_mem_nhds_one_iff F A {g | a.z g = a.z 1}).mp
    ((a.smooth.isOpen_fiber _).mem_nhds (show a.z 1 = a.z 1 from rfl))
  let I := E →ₐ[F] A
  let : Fintype I := Fintype.ofFinite _
  let S := separableClosure F E
  let f : I → S →+* A := fun i => i.toRingHom.comp (algebraMap S E)
  have hf : Function.Injective f := by
    intro i j h
    exact AlgHom.ext fun t => DFunLike.congr_fun
      (IsPurelyInseparable.injective_comp_algebraMap S E A
        (a₁ := i.toRingHom) (a₂ := j.toRingHom) h) t
  let lift : I → Gal(A/F) := fun i =>
    AlgEquiv.ofBijective (i.liftNormal A) (Algebra.IsAlgebraic.algHom_bijective _)
  have hl (i : I) (x : E) : lift i x = i x := i.liftNormal_commutes A x
  have ha (g : Gal(A/F)) (i : I) (h : ∀ x : E, g x = i x) :
      a.z g = a.z (lift i) := by
    have hm : (lift i)⁻¹ * g ∈ E.fixingSubgroup := by
      intro x
      change (lift i).symm (g x.val) = x.val
      exact (lift i).symm_apply_eq.mpr ((h ⟨_,x.property⟩).trans (hl i ⟨_,x.property⟩).symm)
    have hy : a.z ((lift i)⁻¹ * g) = 1 := Eq.trans (he hm) (one_z a)
    have hh := a.cocycle (lift i) ((lift i)⁻¹ * g)
    rw [hy, map_one, mul_one] at hh
    exact (congrArg a.z (mul_inv_cancel_left (lift i) g).symm).trans hh
  let c (j : Fin n) (i : I) := (a.z (lift i)).val.col j
  let w (j : Fin n) (x : S) := ∑ i, f i x • c j i
  let T := {v | ∃ j x, w j x = v}
  have htop : Submodule.span A T = ⊤ := by
    have h (j : Fin n) := artin_span f hf (c j) (Submodule.span A T)
      (fun x => Submodule.subset_span ⟨j,x,rfl⟩) E.val
    have ho := ha 1 E.val (fun _ => rfl)
    have ho : (1 : MatGroup n A) = a.z (lift E.val) := (one_z a).symm.trans ho
    apply top_unique
    rw [← (Pi.basisFun A (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    have hj : (Pi.basisFun A (Fin n)) j = c j E.val := by
      funext i
      simp [c,← ho, Matrix.one_apply, Pi.single_apply]
    rw [hj]
    exact h j
  obtain ⟨B,hb,hs,hi⟩ := exists_linearIndependent A T
  have hsp : ⊤ ≤ Submodule.span A (Set.range (Subtype.val : B → _)) := by
    rw [Subtype.range_coe, hs, htop]
  let b := Module.Basis.mk hi hsp
  let e := b.indexEquiv (Pi.basisFun A (Fin n))
  let M : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => (e.symm j).val i
  have hM : IsUnit M := Matrix.linearIndependent_col_iff_isUnit.mp (hi.comp _ e.symm.injective)
  have hw (j : Fin n) : ∃ l x, w l x = M.col j := hb (e.symm j).property
  have hsep : SepEntries (F := F) hM.unit := by
    intro i j
    change IsSeparable F (M.col j i)
    obtain ⟨l,x,hx⟩ := hw j
    rw [← hx]
    apply mem_separableClosure_iff.mp
    simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply sum_mem
    intro t _
    exact mul_mem (mem_separableClosure_iff.mpr (IsSeparable.map t t.injective
      (mem_separableClosure_iff.mp x.property)))
      (mem_separableClosure_iff.mpr (a.separable (lift t) i l))
  refine ⟨hM.unit⁻¹, sep_inv hsep, fun g => ?_⟩
  change Gal(A/F) at g
  rw [inv_inv, map_inv, mul_inv_eq_iff_eq_mul]
  apply Units.ext
  apply Matrix.ext
  intro i j
  change M.col j i = (a.z g).val.mulVec (fun r => g (M.col j r)) i
  obtain ⟨l,x,hx⟩ := hw j
  rw [← hx]
  let d : I ≃ I := AlgEquiv.arrowCongr (AlgEquiv.refl : E ≃ₐ[F] E) g
  simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm, ← d.sum_comp (fun t => f t x * c l t i)]
  apply Finset.sum_congr rfl
  intro t _
  have hz : a.z (lift (d t)) = a.z g * galMatrix g (a.z (lift t)) :=
    (ha (g * lift t) (d t) (fun y => congrArg g (hl t y))).symm.trans (a.cocycle g (lift t))
  change g (f t x) * (a.z (lift (d t))).val i l = _
  rw [hz, Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  change g (f t x) * (_ * g ((a.z (lift t)).val r l)) = _
  rw [mul_left_comm]
  rfl

lemma descend_scalar {x : AlgebraicClosure F} (hs : IsSeparable F x)
    (h : ∀ g : Gal(AlgebraicClosure F/F), g x = x) :
    ∃ t : F, algebraMap F (AlgebraicClosure F) t = x := by
  let S := separableClosure F (AlgebraicClosure F)
  let y : S := ⟨x,mem_separableClosure_iff.mpr hs⟩
  have hy : y ∈ Set.range (algebraMap F S) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr
    intro i
    apply (algebraMap S (AlgebraicClosure F)).injective
    rw [← i.liftNormal_commutes (AlgebraicClosure F)]
    exact h _
  obtain ⟨t,ht⟩ := hy
  exact ⟨t,congrArg Subtype.val ht⟩

lemma local_triv (a : InnerCocycle H) (u : MatGroup n (AlgebraicClosure F))
    (hs : SepEntries u) (hu : ∀ g, u⁻¹ * galMatrix g u = a.z g)
    (v : ResearchSupport.Defs.Ramanujan.Place F) (h : SplitAt a v) :
    letI : Algebra F (LocalField v) := (embedLocal v).toAlgebra
    ∃ b : MatGroup n (LocalField v), ∃ i : AlgebraicClosure F →ₐ[F] AlgebraicClosure (LocalField v),
      map (algebraMap (LocalField v) (AlgebraicClosure (LocalField v))) b *
        map i.toRingHom u ∈ H.points (AlgebraicClosure (LocalField v)) := by
  let K := LocalField v
  let : Algebra F K := (embedLocal v).toAlgebra
  let L := AlgebraicClosure K
  obtain ⟨i,x,hx,hsep,he⟩ := h
  let y := map i.toRingHom u
  let b := x * y⁻¹
  have hb (s : Gal(L/K)) : galMatrix (F := K) s b = b := by
    let : Algebra (AlgebraicClosure F) L := i.toRingHom.toAlgebra
    let : IsScalarTower F (AlgebraicClosure F) L :=
      IsScalarTower.of_algebraMap_eq fun r => (i.commutes r).symm
    let g := (s.restrictScalars F).restrictNormal (AlgebraicClosure F)
    have hc (t) : s (i t) = i (g t) :=
      ((s.restrictScalars F).restrictNormal_commutes (AlgebraicClosure F) t).symm
    have hh : galMatrix (F := K) s y = map i.toRingHom (galMatrix (F := F) g u) :=
      Units.ext (Matrix.ext fun r t => hc _)
    have hz := he s g hc
    erw [← hu g, map_mul, map_inv, ← hh] at hz
    change y⁻¹ * galMatrix (F := K) s y = _ at hz
    unfold b
    rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul.mp hz]
    group
  have hbs : SepEntries (F := K) b := by
    intro r t
    apply mem_separableClosure_iff.mp
    unfold b
    rw [Units.val_mul, Matrix.mul_apply]
    apply sum_mem
    intro j _
    apply mul_mem (mem_separableClosure_iff.mpr (hsep r j))
    unfold y
    rw [← map_inv, Matrix.GeneralLinearGroup.map_apply]
    exact mem_separableClosure_iff.mpr
      ((IsSeparable.map i i.injective (sep_inv hs j t)).tower_top K)
  obtain ⟨z,hz⟩ := lift_matrix (algebraMap K L) b (fun r t => descend_scalar (hbs r t)
    (fun s => congrArg (fun c : MatGroup n L => c.val r t) (hb s)))
  refine ⟨z,i,?_⟩
  change map (algebraMap K L) z * y ∈ H.points L
  rw [hz, show b = x * y⁻¹ from rfl, inv_mul_cancel_right]
  exact hx

open MvPolynomial hiding map

def block {R : Type} (t : MatrixSlot n → R) (b : Bool) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => t (b,i,j)

def newVars (l r : MatGroup n K) : MatrixSlot n → Reg n K :=
  let f : K →+* Reg n K := C
  fun t => ((if t.1 then (map f l).val else (map f r⁻¹).val) *
    block (X : MatrixSlot n → Reg n K) t.1 * (if t.1 then (map f r).val else (map f l⁻¹).val)) t.2.1 t.2.2

def changeVars (l r : MatGroup n K) : Reg n K →+* Reg n K :=
  eval₂Hom C (newVars l r)

lemma change_eval {R : Type} [CommRing R] (l r : MatGroup n K) (f : K →+* R)
    (t : MatrixSlot n → R) (p : Reg n K) :
    eval₂Hom f t (changeVars l r p) =
      eval₂Hom f (fun i => ((if i.1 then (map f l).val else (map f r⁻¹).val) *
        block t i.1 * (if i.1 then (map f r).val else (map f l⁻¹).val)) i.2.1 i.2.2) p := by
  unfold changeVars newVars
  dsimp only
  rw [map_eval₂Hom]
  apply eval₂Hom_congr _ _ rfl
  · exact RingHom.ext fun a => eval₂Hom_C _ _ _
  funext i
  cases i with
  | mk b z =>
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply, block,
      map_sum, map_mul, Matrix.of_apply, Matrix.GeneralLinearGroup.map_apply, eval₂Hom_C, eval₂Hom_X']

lemma change_points (l r : MatGroup n K) (f : K →+* L) (x : MatGroup n L)
    (p : Reg n K) : eval₂Hom f (entriesInv x) (changeVars l r p) =
      eval₂Hom f (entriesInv (map f l * x * map f r)) p := by
  rw [change_eval]
  apply eval₂Hom_congr rfl _ rfl
  funext i
  rcases i with ⟨b,i,j⟩
  cases b
  · simp only [entriesInv, Bool.false_eq_true, ↓reduceIte, mul_inv_rev, map_inv,
      ← mul_assoc, Units.val_mul]
    rfl
  · rfl

lemma change_cancel (l r : MatGroup n K) (p : Reg n K) :
    changeVars l r (changeVars l⁻¹ r⁻¹ p) = p := by
  suffices h : (changeVars l r).comp (changeVars l⁻¹ r⁻¹) = RingHom.id _ from
    DFunLike.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [changeVars]
  rintro ⟨b,i,j⟩
  rw [RingHom.comp_apply]
  let f : K →+* Reg n K := C
  rw [show changeVars l r = eval₂Hom C (newVars l r) from rfl, change_eval]
  cases b <;> simp only [RingHom.id_apply, eval₂Hom_X', Bool.false_eq_true, ↓reduceIte,
    inv_inv, map_inv]

  · change ((map f r).val * (((map f r)⁻¹).val * block (X : MatrixSlot n → Reg n K) false * ((map f l)⁻¹).val) *
      (map f l).val) i j = _
    rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.inv_mul, mul_one]
    rfl
  · change (((map f l)⁻¹).val * ((map f l).val * block (X : MatrixSlot n → Reg n K) true * (map f r).val) *
      ((map f r)⁻¹).val) i j = _
    rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one]
    rfl

lemma change_map (l r : MatGroup n K) (f : K →+* L) (p : Reg n K) :
    MvPolynomial.map f (changeVars l r p) =
      changeVars (map f l) (map f r) (MvPolynomial.map f p) := by
  unfold changeVars newVars
  dsimp only
  rw [map_eval₂Hom,eval₂Hom_map_hom]
  apply eval₂Hom_congr _ _ rfl
  · exact RingHom.ext fun c => map_C f c
  funext t
  rcases t with ⟨b,i,j⟩
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, ← map_inv] <;>
    simp only [Matrix.mul_apply, block, map_sum, map_mul, Matrix.of_apply,
      Matrix.GeneralLinearGroup.map_apply, map_C, map_X]

abbrev base (F : Type) [Field F] := algebraMap F (AlgebraicClosure F)

def eqns (T : Set (MatGroup n (AlgebraicClosure F))) : Set (Reg n F) :=
  {p | ∀ x ∈ T, eval (entriesInv x) (MvPolynomial.map (base F) p) = 0}

def extIdeal (T : Set (MatGroup n (AlgebraicClosure F))) :=
  Ideal.span (MvPolynomial.map (base F) '' eqns T)

set_option maxHeartbeats 600000 in
lemma poly_descent (T : Set (MatGroup n (AlgebraicClosure F)))
    (ht : ∀ (g : Gal(AlgebraicClosure F/F)) x, x ∈ T →
      map g.toRingEquiv.toRingHom x ∈ T)
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    [Algebra.IsSeparable F E] (p : Reg n E)
    (hp : ∀ x ∈ T, eval (entriesInv x) (MvPolynomial.map E.val.toRingHom p) = 0) :
    MvPolynomial.map E.val.toRingHom p ∈ extIdeal T := by
  classical
  let A := AlgebraicClosure F
  let I := E →ₐ[F] A
  let : Fintype I := Fintype.ofFinite _
  let f : I → E →+* A := fun i => i.toRingHom
  let v (i : I) := MvPolynomial.map (f i) p
  have hv (i : I) (x) (hx : x ∈ T) : eval (entriesInv x) (v i) = 0 := by
    let g : Gal(A/F) := AlgEquiv.ofBijective (i.liftNormal A)
      (Algebra.IsAlgebraic.algHom_bijective _)
    let r := g.toRingEquiv.toRingHom
    let s := g.symm.toRingEquiv.toRingHom
    have e : r.comp E.val.toRingHom = f i := RingHom.ext fun z => i.liftNormal_commutes A z
    have he : r ∘ entriesInv (map s x) = entriesInv x := by
      funext t
      unfold entriesInv
      rw [← map_inv,Function.comp_apply]
      split <;> exact g.apply_symm_apply _
    have hy := hp _ (ht g.symm x hx)
    rw [← eval₂_eq_eval_map] at hy
    have hh := congrArg r hy
    rw [eval₂_comp_left,e,he,map_zero,eval₂_eq_eval_map] at hh
    exact hh
  apply artin_span f (fun i j h => AlgHom.ext fun x => DFunLike.congr_fun h x) v
    ((extIdeal T).restrictScalars A) _ E.val
  intro z
  let P := ∑ i, f i z • v i
  have hm : P ∈ Set.range (MvPolynomial.map (base F)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m,_,rfl⟩ := mem_coeffs_iff.mp hc
    simp only [P, v, coeff_sum, coeff_smul, coeff_map, smul_eq_mul]
    apply descend_scalar
    · apply mem_separableClosure_iff.mp
      apply sum_mem
      intro i _
      rw [← map_mul]
      exact mem_separableClosure_iff.mpr
        (IsSeparable.map i i.injective (Algebra.IsSeparable.isSeparable F _))
    intro g
    let d : I ≃ I := AlgEquiv.arrowCongr (AlgEquiv.refl : E ≃ₐ[F] E) g
    rw [map_sum]
    simp only [map_mul]
    exact d.sum_comp (fun i => f i z * f i (p.coeff m))
  obtain ⟨q,hq⟩ := hm
  change P ∈ extIdeal T
  apply Ideal.subset_span
  refine ⟨q,?_,hq⟩
  intro x hx
  rw [hq]
  simp only [P, smul_eq_C_mul, map_sum, map_mul, hv _ x hx, mul_zero, Finset.sum_const_zero]

variable (H) (u : MatGroup n (AlgebraicClosure F))

def twistSet := {x | u⁻¹ * x * u ∈ H.geom}

lemma stable (hn : ∀ g, u⁻¹ * galMatrix g u ∈ H.geom)
    (g : Gal(AlgebraicClosure F/F)) (x) (hx : x ∈ twistSet H u) :
    map g.toRingEquiv.toRingHom x ∈ twistSet H u := by
  let t := galMatrix (n := n) (F := F) g
  have h : t (u⁻¹ * x * u) ∈ H.geom := (modelBaseChange H g.toAlgHom _).mpr hx
  have hm : u⁻¹ * t u ∈ H.geom := hn g
  change u⁻¹ * t x * u ∈ H.geom
  convert H.geom.mul_mem (H.geom.mul_mem hm h) (H.geom.inv_mem hm) using 1
  rw [map_mul,map_mul,map_inv]
  group

lemma id_map (y : MatGroup n K) : map (RingHom.id K) y = y :=
  Units.ext (Matrix.ext fun _ _ => rfl)

lemma change_ev (l r x : MatGroup n K) (p : Reg n K) :
    eval (entriesInv x) (changeVars l r p) = eval (entriesInv (l * x * r)) p := by
  simpa only [id_map] using! change_points l r (RingHom.id K) x p

lemma change_span (hs : SepEntries u) (hn : ∀ g, u⁻¹ * galMatrix g u ∈ H.geom) :
    Ideal.span (MvPolynomial.map (base F) '' H.equations) ≤
      Ideal.comap (changeVars u⁻¹ u) (extIdeal (twistSet H u)) := by
  let A := AlgebraicClosure F
  let s := Set.range (fun t : Fin n × Fin n => u.val t.1 t.2)
  let E := IntermediateField.adjoin F s
  have : Finite s := Set.finite_range _
  have : FiniteDimensional F E := finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : Algebra.IsSeparable F E := by
    apply (le_separableClosure_iff F A E).mp
    apply adjoin_le_iff.mpr
    rintro _ ⟨t,rfl⟩
    exact mem_separableClosure_iff.mpr (hs _ _)
  obtain ⟨v,hv⟩ := lift_matrix E.val.toRingHom u (fun i j =>
    ⟨⟨_,subset_adjoin F s (show u.val i j ∈ s from ⟨(i,j),rfl⟩)⟩,rfl⟩)
  apply Ideal.span_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  let q := changeVars v⁻¹ v (MvPolynomial.map (algebraMap F E) p)
  have hq : MvPolynomial.map E.val.toRingHom q = changeVars u⁻¹ u (MvPolynomial.map (base F) p) := by
    unfold q
    rw [change_map, map_inv, hv, MvPolynomial.map_map]
    rfl
  rw [SetLike.mem_coe, Ideal.mem_comap, ← hq]
  apply poly_descent _ (stable H u hn)
  intro x hx
  rw [hq,change_ev,← eval₂_eq_eval_map]
  exact (H.cut _ _).mp hx p hp

lemma change_ideal (hs : SepEntries u) (hn : ∀ g, u⁻¹ * galMatrix g u ∈ H.geom)
    (p : Reg n (AlgebraicClosure F)) (hp : ∀ x ∈ twistSet H u, eval (entriesInv x) p = 0) :
    p ∈ extIdeal (twistSet H u) := by
  have h : changeVars u u⁻¹ p ∈ Ideal.span (MvPolynomial.map (base F) '' H.equations) := by
    apply H.geometricIdeal
    intro y hy
    rw [change_ev]
    apply hp
    change u⁻¹ * (u * y * u⁻¹) * u ∈ H.geom
    rwa [← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
  have hh := Ideal.mem_comap.mp (change_span H u hs hn h)
  rw [show changeVars u⁻¹ u (changeVars u u⁻¹ p) = p by
    simpa only [inv_inv] using change_cancel u⁻¹ u p] at hh
  exact hh

variable (hs : SepEntries u) (hn : ∀ g, u⁻¹ * galMatrix g u ∈ H.geom)

lemma base_eq [Algebra F L] (i : AlgebraicClosure F →ₐ[F] L)
    (x : MatGroup n L) (p : Reg n F) :
    eval₂Hom i.toRingHom (entriesInv x) (MvPolynomial.map (base F) p) =
      eval₂ (algebraMap F L) (entriesInv x) p := by
  rw [eval₂Hom_map_hom,show i.toRingHom.comp (base F) = algebraMap F L from
    RingHom.ext fun a => i.commutes a]
  rfl

include hs hn in
lemma chart_cut [Algebra F L] (i : AlgebraicClosure F →ₐ[F] L) (x : MatGroup n L) :
    (∀ p ∈ eqns (twistSet H u), eval₂ (algebraMap F L) (entriesInv x) p = 0) ↔
      (map i.toRingHom u)⁻¹ * x * map i.toRingHom u ∈ H.points L := by
  let y := (map i.toRingHom u)⁻¹ * x * map i.toRingHom u
  let ev (z : MatGroup n L) := eval₂Hom i.toRingHom (entriesInv z)
  constructor
  · intro hx
    have hi : extIdeal (twistSet H u) ≤ RingHom.ker (ev x) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨p,hp,rfl⟩
      exact (base_eq i x p).trans (hx p hp)
    rw [H.cut]
    intro p hp
    have h := hi (Ideal.mem_comap.mp (change_span H u hs hn (Ideal.subset_span
      (Set.mem_image_of_mem _ hp))))
    rw [RingHom.mem_ker] at h
    unfold ev at h
    rw [change_points, map_inv, base_eq] at h
    exact h
  · intro hy p hp
    have hi : Ideal.span (MvPolynomial.map (base F) '' H.equations) ≤ RingHom.ker (ev y) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨q,hq,rfl⟩
      exact (base_eq i y q).trans ((H.cut _ _).mp hy q hq)
    have h : changeVars u u⁻¹ (MvPolynomial.map (base F) p) ∈ RingHom.ker (ev y) := by
      apply hi
      apply H.geometricIdeal
      intro z hz
      rw [change_ev]
      apply hp
      change u⁻¹ * (u * z * u⁻¹) * u ∈ H.geom
      rwa [← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
    rw [RingHom.mem_ker] at h
    unfold ev y at h
    rw [change_points, map_inv, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right,
      base_eq] at h
    exact h

include hs hn in
lemma cut_ext [Algebra F K] [Algebra F L] (i : AlgebraicClosure F →ₐ[F] L)
    (j : K →ₐ[F] L) (x : MatGroup n K) :
    (∀ p ∈ eqns (twistSet H u), eval₂ (algebraMap F K) (entriesInv x) p = 0) ↔
      (map i.toRingHom u)⁻¹ * map j.toRingHom x * map i.toRingHom u ∈ H.points L := by
  rw [← chart_cut H u hs hn i]
  have e : entriesInv (map j.toRingHom x) = j.toRingHom ∘ entriesInv x := by
    funext t
    unfold entriesInv
    rw [← map_inv,Function.comp_apply]
    split <;> rfl
  rw [e]
  have he : j.toRingHom.comp (algebraMap F K) = algebraMap F L := RingHom.ext fun a => j.commutes a
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  rw [← he, ← eval₂_comp_left]
  exact (map_eq_zero_iff _ j.injective).symm

def innerPts (H : GroupModel F n) (u : MatGroup n (AlgebraicClosure F))
    (K : Type) [Field K] [Algebra F K] : Subgroup (MatGroup n K) :=
  let L := AlgebraicClosure K
  let i : AlgebraicClosure F →ₐ[F] L := IsAlgClosed.lift
  let j : K →ₐ[F] L := IsScalarTower.toAlgHom F K L
  (H.points L).comap ((MulAut.conj (map i.toRingHom u)⁻¹).toMonoidHom.comp (map j.toRingHom))

include hs hn in
lemma inner_cut [Algebra F K] (x : MatGroup n K) :
    x ∈ innerPts H u K ↔ ∀ p ∈ eqns (twistSet H u), eval₂ (algebraMap F K) (entriesInv x) p = 0 := by
  let i : AlgebraicClosure F →ₐ[F] AlgebraicClosure K := IsAlgClosed.lift
  let j := IsScalarTower.toAlgHom F K (AlgebraicClosure K)
  rw [cut_ext H u hs hn i j]
  change MulAut.conj (map i.toRingHom u)⁻¹ (map j.toRingHom x) ∈ H.points _ ↔ _
  rw [MulAut.conj_apply,inv_inv]

include hs hn in
lemma inner_geom (x : MatGroup n (AlgebraicClosure F)) :
    x ∈ innerPts H u (AlgebraicClosure F) ↔ x ∈ twistSet H u := by
  rw [inner_cut H u hs hn,chart_cut H u hs hn (AlgHom.id F (AlgebraicClosure F))]
  change (map (RingHom.id _) u)⁻¹ * x * map (RingHom.id _) u ∈ H.geom ↔ _
  rw [id_map]
  rfl

def innerModel (hs : SepEntries u) (hn : ∀ g, u⁻¹ * galMatrix g u ∈ H.geom) : GroupModel F n where
  equations := eqns (twistSet H u)
  points := innerPts H u
  cut _ _ _ := inner_cut H u hs hn
  geometricIdeal p hp := change_ideal H u hs hn p fun x hx =>
    hp x ((inner_geom H u hs hn x).mpr hx)

abbrev Places (F : Type) [Field F] := ResearchSupport.Defs.Ramanujan.Place F

def Chart (v : Places F) (b : MatGroup n (LocalField v)) : Prop :=
  let K := LocalField v
  letI : Algebra F K := (embedLocal v).toAlgebra
  ∃ i : AlgebraicClosure F →ₐ[F] AlgebraicClosure K,
    map (algebraMap K (AlgebraicClosure K)) b * map i.toRingHom u ∈ H.points (AlgebraicClosure K)

include hs hn in
lemma conjugation (v : Places F) (b : MatGroup n (LocalField v)) (hb : Chart H u v b)
    (x : MatGroup n (LocalField v)) :
    x ∈ (innerModel H u hs hn).localPoints v ↔ b * x * b⁻¹ ∈ H.localPoints v := by
  let K := LocalField v
  let : Algebra F K := (embedLocal v).toAlgebra
  let L := AlgebraicClosure K
  let j := IsScalarTower.toAlgHom F K L
  obtain ⟨i,hi⟩ := hb
  change x ∈ innerPts H u K ↔ b * x * b⁻¹ ∈ H.points K
  rw [inner_cut H u hs hn, cut_ext H u hs hn i j, ← modelBaseChange H j,
    map_mul, map_mul, map_inv]
  let c := map j.toRingHom b
  let d := map i.toRingHom u
  let y := map j.toRingHom x
  change d⁻¹ * y * d ∈ H.points L ↔ c * y * c⁻¹ ∈ H.points L
  have hm : c * d ∈ H.points L := hi
  constructor
  · intro h
    convert (H.points L).mul_mem ((H.points L).mul_mem hm h) ((H.points L).inv_mem hm) using 1
    group
  · intro h
    convert (H.points L).mul_mem ((H.points L).mul_mem ((H.points L).inv_mem hm) h) hm using 1
    group

variable {H} {D : GroupModel F n}

def conjAt (b : ∀ v : Places F, MatGroup n (LocalField v))
    (h : ∀ v x, x ∈ D.localPoints v → b v * x * (b v)⁻¹ ∈ H.localPoints v)
    (v : Places F) (x : D.localPoints v) : H.localPoints v := ⟨_, h v _ x.property⟩

lemma conjAt_cts (b : ∀ v : Places F, MatGroup n (LocalField v))
    (h : ∀ v x, x ∈ D.localPoints v → b v * x * (b v)⁻¹ ∈ H.localPoints v)
    (v : Places F) : Continuous (conjAt b h v) :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

lemma conjAt_level (b : ∀ v : Places F, MatGroup n (LocalField v))
    (h : ∀ v x, x ∈ D.localPoints v → b v * x * (b v)⁻¹ ∈ H.localPoints v)
    (hb : ∀ᶠ v in cofinite, b v ∈ integralGL (LocalIntegers v) n) :
    ∀ᶠ v in cofinite, Set.MapsTo (conjAt b h v) (D.level v) (H.level v) := by
  filter_upwards [hb] with v hv
  intro x hx
  let J := integralGL (LocalIntegers v) n
  exact J.mul_mem (J.mul_mem hv hx) (J.inv_mem hv)

def conjMap (b : ∀ v : Places F, MatGroup n (LocalField v))
    (h : ∀ v x, x ∈ D.localPoints v → b v * x * (b v)⁻¹ ∈ H.localPoints v)
    (hb : ∀ᶠ v in cofinite, b v ∈ integralGL (LocalIntegers v) n) : D.adelic → H.adelic :=
  RestrictedProduct.mapAlong (fun v => ↥(D.localPoints v)) (fun v => ↥(H.localPoints v))
    id tendsto_id (conjAt b h) (conjAt_level b h hb)

lemma conjMap_cts (b : ∀ v : Places F, MatGroup n (LocalField v))
    (h : ∀ v x, x ∈ D.localPoints v → b v * x * (b v)⁻¹ ∈ H.localPoints v)
    (hb : ∀ᶠ v in cofinite, b v ∈ integralGL (LocalIntegers v) n) :
    Continuous (conjMap b h hb) :=
  RestrictedProduct.mapAlong_continuous _ _ id tendsto_id _ (conjAt_level b h hb) (conjAt_cts b h)

lemma transfer_exists (b : ∀ v : Places F, MatGroup n (LocalField v))
    (h : ∀ v x, x ∈ D.localPoints v ↔ b v * x * (b v)⁻¹ ∈ H.localPoints v)
    (hb : ∀ᶠ v in cofinite, b v ∈ integralGL (LocalIntegers v) n) :
    ∃ e : D.adelic ≃ₜ* H.adelic, ∀ x v, (e x v).val = b v * (x v).val * (b v)⁻¹ := by
  have hf := fun v x => (h v x).mp
  have hi (v) (x) (hx : x ∈ H.localPoints v) :
      (b v)⁻¹ * x * ((b v)⁻¹)⁻¹ ∈ D.localPoints v := by
    rw [h, inv_inv, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]
    exact hx
  have hk : ∀ᶠ v in cofinite, (b v)⁻¹ ∈ integralGL (LocalIntegers v) n :=
    hb.mono fun _ hv => Subgroup.inv_mem _ hv
  refine ⟨{ toFun := conjMap b hf hb
            invFun := conjMap (fun v => (b v)⁻¹) hi hk
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_
            continuous_toFun := conjMap_cts b hf hb
            continuous_invFun := conjMap_cts _ hi hk }, fun _ _ => rfl⟩
  · intro x
    apply RestrictedProduct.ext
    intro v
    apply Subtype.ext
    change (b v)⁻¹ * (b v * (x v).val * (b v)⁻¹) * ((b v)⁻¹)⁻¹ = (x v).val
    group
  · intro x
    apply RestrictedProduct.ext
    intro v
    apply Subtype.ext
    change b v * ((b v)⁻¹ * (x v).val * ((b v)⁻¹)⁻¹) * (b v)⁻¹ = (x v).val
    group
  · intro x y
    apply RestrictedProduct.ext
    intro v
    apply Subtype.ext
    change b v * ((x v).val * (y v).val) * (b v)⁻¹ =
      b v * (x v).val * (b v)⁻¹ * (b v * (y v).val * (b v)⁻¹)
    group

def Good (H : GroupModel F n) (u : MatGroup n (AlgebraicClosure F)) (v : Places F) :=
  ∃ b ∈ integralGL (LocalIntegers v) n, Chart H u v b

lemma finish (a : InnerCocycle H) (ha : ∀ v, SplitAt a v) (hs : SepEntries u)
    (hu : ∀ g, u⁻¹ * galMatrix g u = a.z g)
    (hg : ∀ᶠ v in cofinite, Good H u v) : Nonempty (InnerPresentation a) := by
  classical
  have hn (g) : u⁻¹ * galMatrix g u ∈ H.geom := (hu g).symm ▸ a.inside g
  have hh (v : Places F) : ∃ b, Chart H u v b ∧ (Good H u v → b ∈ integralGL (LocalIntegers v) n) := by
    by_cases h : Good H u v
    · obtain ⟨b,hb,hc⟩ := h
      exact ⟨b,hc,fun _ => hb⟩
    obtain ⟨b,hb⟩ := local_triv a u hs hu v (ha v)
    exact ⟨b,hb,fun h' => (h h').elim⟩
  choose b hchart hint using hh
  obtain ⟨e,he⟩ := transfer_exists b (fun v => conjugation H u hs hn v (b v) (hchart v))
    (hg.mono hint)
  exact ⟨⟨innerModel H u hs hn,u,hs,hu,inner_geom H u hs hn,b,hchart,e,he⟩⟩

section

lemma integral_vtest {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j : S →+* K) (hj : Function.Injective j) {x : S}
    (h : ∀ V : ValuationSubring K, (∀ a, j (f a) ∈ V) → j x ∈ V) :
    f.IsIntegralElem x := by
  apply RingHom.IsIntegralElem.of_map hj
  let T := (j.comp f).range
  have h1 : IsIntegral T (j x) := by
    have h2 := iInf_valuationSubring_superset (s := (T : Set K))
    rw [Subring.closure_eq] at h2
    change j x ∈ (integralClosure T K).toSubring
    rw [← h2, Subring.mem_iInf]
    exact fun V => h V.val (fun a => V.property ⟨a,rfl⟩)
  let e : R →+* T := (j.comp f).rangeRestrict
  let : Algebra R T := e.toAlgebra
  let : Algebra R K := (j.comp f).toAlgebra
  let : IsScalarTower R T K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral R T := ⟨RingHom.isIntegral_of_surjective e (j.comp f).rangeRestrict_surjective⟩
  exact isIntegral_trans (j x) h1

lemma integral_family {R I J : Type} [CommRing R] [IsDomain R] [Fintype I] [Fintype J]
    (f : R →+* R) (x : I → R) (s t : I → J → I) {q : ℕ} (hq : 1 < q)
    (h : ∀ i, x i ^ q = ∑ j, x (s i j) * f (x (t i j))) (i : I) :
    f.IsIntegralElem (x i) := by
  let g := algebraMap R (FractionRing R)
  apply integral_vtest f g (IsFractionRing.injective _ _)
  intro V hV
  let v := V.valuation
  obtain ⟨k,_,hk⟩ := Finset.univ.exists_max_image (fun i => v (g (x i))) ⟨i,Finset.mem_univ i⟩
  apply V.mem_of_valuation_le_one
  refine (hk i (Finset.mem_univ _)).trans ?_
  by_contra! he
  have hh : v (g (x k)) ^ q ≤ v (g (x k)) := by
    rw [← map_pow, ← map_pow, h, map_sum]
    apply v.map_sum_le
    intro j _
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).mpr (hV _))).trans
      (hk _ (Finset.mem_univ _))
  exact (pow_lt_pow_right₀ he hq).not_ge (by rwa [pow_one])

lemma injective_integral {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {f : R →+* R} (hf : f.IsIntegral) : Function.Injective f := by
  have hh (I : Ideal R) : I.IsPrime → ¬ I < I.comap f := by
    induction I using WellFoundedGT.induction with
    | ind I ih =>
      intro hI h
      obtain ⟨x,hx,hn⟩ := IsConcreteLE.exists_of_lt h
      obtain ⟨p,hp,he⟩ := hf x
      apply ih (I.comap f) h (Ideal.comap_isPrime _ _)
      exact Ideal.comap_lt_comap_of_root_mem_sdiff h.le ⟨show x ∈ I.comap f from hx,hn⟩
        (Polynomial.map_monic_ne_zero hp) (he.symm ▸ I.zero_mem)
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_comap_bot]
  exact (bot_lt_iff_ne_bot.not.mp (hh ⊥ inferInstance) |> not_not.mp)

def zeros {ι : Type} (T : Set (ι → K)) := vanishingIdeal K T

lemma zeros_mem {ι : Type} {T : Set (ι → K)} {p : MvPolynomial ι K} :
    p ∈ zeros T ↔ ∀ t ∈ T, eval t p = 0 := by
  simp only [zeros, mem_vanishingIdeal_iff, aeval_eq_eval]

lemma closed_image [IsAlgClosed K] {ι : Type} [Finite ι] {T : Set (ι → K)}
    [hp : (zeros T).IsPrime] (B : ι → MvPolynomial ι K)
    (hs : ∀ t ∈ T, (fun i => eval t (B i)) ∈ T)
    (hi : ∀ (R : Type) [CommRing R] [IsDomain R] (f : R →+* R) (j : MvPolynomial ι K →+* R),
      Function.Surjective j → RingHom.ker j = zeros T →
      (∀ p, f (j p) = j (eval₂Hom C B p)) → f.IsIntegral)
    (y) (hy : y ∈ T) : ∃ t, (∀ p ∈ zeros T, eval t p = 0) ∧ (fun i => eval t (B i)) = y := by
  let I := zeros T
  let R := MvPolynomial ι K ⧸ I
  let j := Ideal.Quotient.mk I
  let P := eval₂Hom (C : K →+* MvPolynomial ι K) B
  have he (t : ι → K) (p) : eval t (P p) = eval (fun i => eval t (B i)) p := by
    unfold P
    rw [map_eval₂Hom, show (eval t).comp (C : K →+* MvPolynomial ι K) = RingHom.id K from
      RingHom.ext fun z => eval_C _]
    rfl
  have hm (p) (h : p ∈ I) : j (P p) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact zeros_mem.mpr fun t ht => (he t p).trans (zeros_mem.mp h _ (hs t ht))
  let f := Ideal.Quotient.lift I (j.comp P) hm
  have hf := hi R f j Ideal.Quotient.mk_surjective (Ideal.mk_ker) (fun _ => rfl)
  let m := vanishingIdeal K {y}
  have hmax : m.IsMaximal := isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨y,rfl⟩
  have hi' : (f.comp j).IsIntegral := RingHom.IsIntegral.trans j f
    (RingHom.isIntegral_of_surjective j Ideal.Quotient.mk_surjective) hf
  have hker : RingHom.ker (f.comp j) ≤ m := by
    intro p h
    have hh : j p = 0 := injective_integral hf (show f (j p) = f 0 from
      h.trans (map_zero _).symm)
    apply zeros_mem.mpr
    rintro _ rfl
    exact zeros_mem.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh) _ hy
  let : Algebra (MvPolynomial ι K) R := (f.comp j).toAlgebra
  have : Algebra.IsIntegral (MvPolynomial ι K) R := ⟨hi'⟩
  obtain ⟨M,hM,hEq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := R) m hker
  have hN := Ideal.comap_isMaximal_of_surjective (K := M) j Ideal.Quotient.mk_surjective
  obtain ⟨t,ht⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hN
  have ht' (p) : j p ∈ M ↔ eval t p = 0 := by
    change p ∈ Ideal.comap j M ↔ _
    rw [ht, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
  refine ⟨t,fun p h => (ht' p).mp ?_,?_⟩
  · rw [show j p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h]
    exact M.zero_mem
  funext i
  have h : X i - C (y i) ∈ m := by
    rw [show m = zeros {y} from rfl, zeros_mem]
    rintro _ rfl
    simp
  rw [← hEq] at h
  change j (P (X i - C (y i))) ∈ M at h
  simpa [P, sub_eq_zero] using (ht' _).mp h

lemma recover_entries (t : MatrixSlot n → K)
    (h : ∀ p : Reg n K, (∀ x : MatGroup n K, eval (entriesInv x) p = 0) → eval t p = 0) :
    ∃ x : MatGroup n K, entriesInv x = t := by
  have he (b : Bool) : block t b * block t (!b) = 1 := by
    ext i j
    let p : Reg n K := (∑ k, X (b,i,k) * X (!b,k,j)) -
      C ((1 : Matrix (Fin n) (Fin n) K) i j)
    have e (y : MatrixSlot n → K) : eval y p = 0 ↔
        (block y b * block y (!b)) i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
      simp [p, sub_eq_zero, block, Matrix.mul_apply]
    apply (e t).mp
    apply h
    intro x
    apply (e _).mpr
    cases b
    · exact congrArg (fun m : Matrix (Fin n) (Fin n) K => m i j) (Units.inv_mul x)
    · exact congrArg (fun m : Matrix (Fin n) (Fin n) K => m i j) (Units.mul_inv x)
  refine ⟨⟨block t true,block t false,he true,he false⟩,?_⟩
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> rfl

def Irr (T : Set (MatGroup n K)) : Prop :=
  ∀ p q : Reg n K, (∃ x ∈ T, eval (entriesInv x) p ≠ 0) →
    (∃ x ∈ T, eval (entriesInv x) q ≠ 0) →
    ∃ x ∈ T, eval (entriesInv x) p ≠ 0 ∧ eval (entriesInv x) q ≠ 0

lemma irr_prime {T : Set (MatGroup n K)} (h : Irr T) (h1 : (1 : MatGroup n K) ∈ T) :
    (zeros (entriesInv '' T)).IsPrime := by
  constructor
  · intro he
    have h' : (1 : Reg n K) ∈ zeros (entriesInv '' T) := by rw [he]; exact Submodule.mem_top
    simpa using zeros_mem.mp h' _ (Set.mem_image_of_mem _ h1)
  intro p q hpq
  by_contra! hn
  simp only [zeros_mem, Set.forall_mem_image] at hn
  push Not at hn
  obtain ⟨x,hx,hp,hq⟩ := h p q hn.1 hn.2
  exact (mul_ne_zero hp hq) ((map_mul (eval (entriesInv x)) p q).symm.trans
    (zeros_mem.mp hpq _ (Set.mem_image_of_mem _ hx)))

def identityPart (D : Subgroup (MatGroup n K)) :=
  {x | ∃ T : Set (MatGroup n K), Irr T ∧ T ⊆ D ∧ 1 ∈ T ∧ x ∈ T}

lemma irr_prod {S T : Set (MatGroup n K)} (hs : Irr S) (ht : Irr T) :
    Irr (Set.image2 (· * ·) S T) := by
  rintro p q ⟨_,⟨a,ha,b,hb,rfl⟩,hp⟩ ⟨_,⟨c,hc,d,hd,rfl⟩,hq⟩
  obtain ⟨x,hx,h1,h2⟩ := hs (changeVars 1 b p) (changeVars 1 d q)
    ⟨a,ha,by rwa [change_ev,one_mul]⟩ ⟨c,hc,by rwa [change_ev,one_mul]⟩
  rw [change_ev,one_mul] at h1 h2
  obtain ⟨y,hy,h3,h4⟩ := ht (changeVars x 1 p) (changeVars x 1 q)
    ⟨b,hb,by rwa [change_ev,mul_one]⟩ ⟨d,hd,by rwa [change_ev,mul_one]⟩
  rw [change_ev,mul_one] at h3 h4
  exact ⟨_,⟨x,hx,y,hy,rfl⟩,h3,h4⟩

lemma irr_part (D : Subgroup (MatGroup n K)) : Irr (identityPart D) := by
  rintro p q ⟨x,⟨S,hs,hsD,hs1,hx⟩,hp⟩ ⟨y,⟨T,ht,htD,ht1,hy⟩,hq⟩
  have h := irr_prod hs ht
  obtain ⟨z,hz,hz'⟩ := h p q ⟨x,⟨x,hx,1,ht1,mul_one _⟩,hp⟩ ⟨y,⟨1,hs1,y,hy,one_mul _⟩,hq⟩
  refine ⟨z,⟨_,h,?_,⟨1,hs1,1,ht1,one_mul _⟩,hz⟩,hz'⟩
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact D.mul_mem (hsD ha) (htD hb)

def langVars (q : ℕ) (t : MatrixSlot n) : Reg n K :=
  if t.1 then ∑ r, X (false,t.2.1,r) * X (true,r,t.2.2) ^ q
  else ∑ r, X (false,t.2.1,r) ^ q * X (true,r,t.2.2)

variable (σ : K →+* K) (q : ℕ) (hq : 1 < q) (hσ : ∀ a, σ a = a ^ q)
def lang (x : MatGroup n K) := x⁻¹ * map σ x

include hσ in
lemma lang_eval (x : MatGroup n K) (t : MatrixSlot n) :
    eval (entriesInv x) (langVars q t) = entriesInv (lang σ x) t := by
  rcases t with ⟨b,i,j⟩
  cases b <;> simp only [langVars, entriesInv, Bool.false_eq_true, ↓reduceIte, map_sum,
    map_mul, map_pow, eval_X, lang, mul_inv_rev, inv_inv, ← map_inv, Units.val_mul,
    Matrix.mul_apply, Matrix.GeneralLinearGroup.map_apply, hσ]

include hσ in
lemma lang_part (D : Subgroup (MatGroup n K)) (hD : ∀ x ∈ D, map σ x ∈ D)
    (x : MatGroup n K) (hx : x ∈ identityPart D) : lang σ x ∈ identityPart D := by
  obtain ⟨S,hS,hSD,h1,hx⟩ := hx
  refine ⟨lang σ '' S,?_,Set.image_subset_iff.mpr (fun y hy => D.mul_mem (D.inv_mem (hSD hy))
    (hD _ (hSD hy))),⟨1,h1,by simp [lang]⟩,Set.mem_image_of_mem _ hx⟩
  let P : Reg n K →+* Reg n K := eval₂Hom C (langVars q)
  have he (y : MatGroup n K) (p) : eval (entriesInv y) (P p) = eval (entriesInv (lang σ y)) p := by
    unfold P
    rw [map_eval₂Hom, show (eval (entriesInv y)).comp (C : K →+* Reg n K) = RingHom.id K from
      RingHom.ext fun _ => eval_C _]
    simp_rw [lang_eval σ q hσ]
    rfl
  rintro p r ⟨_,⟨a,ha,rfl⟩,hp⟩ ⟨_,⟨b,hb,rfl⟩,hr⟩
  obtain ⟨c,hc,hp',hr'⟩ := hS (P p) (P r) ⟨a,ha,by rwa [he]⟩ ⟨b,hb,by rwa [he]⟩
  exact ⟨_,⟨c,hc,rfl⟩,by rwa [he] at hp',by rwa [he] at hr'⟩

def lhsIdx (t : MatrixSlot n) (r : Fin n) : MatrixSlot n :=
  if t.1 then (true,t.2.1,r) else (false,r,t.2.2)
def rhsIdx (t : MatrixSlot n) (r : Fin n) : MatrixSlot n :=
  if t.1 then (true,r,t.2.2) else (false,t.2.1,r)

include hσ in
lemma lang_rel (x : MatGroup n K) (t : MatrixSlot n) :
    (entriesInv x t) ^ q =
      ∑ r, entriesInv x (lhsIdx t r) * entriesInv (lang σ x) (rhsIdx t r) := by
  rw [← hσ]
  rcases t with ⟨b,i,j⟩
  cases b
  · have e : map σ x⁻¹ = (lang σ x)⁻¹ * x⁻¹ := by simp [lang,mul_assoc]
    change σ ((x⁻¹).val i j) = ∑ r, (x⁻¹).val r j * ((lang σ x)⁻¹).val i r
    rw [← Matrix.GeneralLinearGroup.map_apply,e,Units.val_mul,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · have e : map σ x = x * lang σ x := by simp [lang]
    change σ (x.val i j) = ∑ r, x.val i r * (lang σ x).val r j
    rw [← Matrix.GeneralLinearGroup.map_apply,e,Units.val_mul,Matrix.mul_apply]

include hq hσ in
set_option maxHeartbeats 800000 in
lemma lang_surj [IsAlgClosed K] (D : Subgroup (MatGroup n K)) (hc : ZClosed D)
    (hD : ∀ x ∈ D, map σ x ∈ D) (z) (hz : z ∈ identityPart D) :
    ∃ x ∈ D, x⁻¹ * map σ x = z := by
  have h1 : (1 : MatGroup n K) ∈ identityPart D := by
    obtain ⟨T,hT,hTD,ht,_⟩ := hz
    exact ⟨T,hT,hTD,ht,ht⟩
  have hi := irr_prime (irr_part D) h1
  let T := entriesInv '' identityPart D
  have ht (t) (h : t ∈ T) : (fun i => eval t (langVars q i)) ∈ T := by
    obtain ⟨x,hx,rfl⟩ := h
    simp_rw [lang_eval σ q hσ]
    exact Set.mem_image_of_mem _ (lang_part σ q hσ D hD x hx)
  have hs : ∃ t, (∀ p ∈ zeros T, eval t p = 0) ∧ (fun i => eval t (langVars q i)) = entriesInv z := by
    apply closed_image _ ht _ _ (Set.mem_image_of_mem _ hz)
    intro R _ _ f j hj hk he
    have rel (i : MatrixSlot n) :
        (j (X i)) ^ q = ∑ r, j (X (lhsIdx i r)) * f (j (X (rhsIdx i r))) := by
      simp_rw [he,eval₂Hom_X']
      simp only [← map_mul, ← map_sum, ← map_pow]
      rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, hk,zeros_mem]
      rintro _ ⟨x,_,rfl⟩
      simp only [map_sub, map_sum, map_mul, map_pow, eval_X, lang_eval σ q hσ, sub_eq_zero]
      exact lang_rel σ q hσ x i
    intro a
    obtain ⟨p,rfl⟩ := hj a
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hh : f (j (C a)) = j (C a) := by rw [he,eval₂Hom_C]
      exact hh ▸ f.isIntegralElem_map (x := j (C a))
    | add p r h g => rw [map_add]; exact RingHom.IsIntegralElem.add f h g
    | mul_X p i h =>
      rw [map_mul]
      exact RingHom.IsIntegralElem.mul f h (integral_family f (fun i => j (X i))
        lhsIdx rhsIdx hq rel i)
  obtain ⟨t,ht,he⟩ := hs
  obtain ⟨x,rfl⟩ := recover_entries t (fun p hp => ht p (zeros_mem.mpr (by
    rintro _ ⟨x,_,rfl⟩
    exact hp x)))
  refine ⟨x,hc x ?_,?_⟩
  · intro p hp
    apply ht p
    apply zeros_mem.mpr
    rintro _ ⟨a,⟨S,_,hS,_,ha⟩,rfl⟩
    exact hp _ (hS ha)
  apply Units.ext
  exact Matrix.ext fun i j => (lang_eval σ q hσ x (true,i,j)).symm.trans
    (congrFun he (true,i,j))

section

lemma hypersurface (K L : Type) [Field K] [PerfectField K] [Field L] [Algebra K L]
    [Algebra.EssFiniteType K L] :
    ∃ (J : Type) (_ : Finite J) (y : J → L) (p : MvPolynomial J K),
      Irreducible p ∧ (∀ r, aeval y r = 0 ↔ p ∣ r) ∧
      IntermediateField.adjoin K (Set.range y) = ⊤ := by
  classical
  obtain ⟨s,hs,hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K L
  let t : s → L := Subtype.val
  let E := IntermediateField.adjoin K (s : Set L)
  have := Algebra.EssFiniteType.of_comp K E L
  have : FiniteDimensional E L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨a,ha⟩ := Field.exists_primitive_element E L
  let R := MvPolynomial s K
  let j : R →ₐ[K] L := aeval t
  let : Algebra R L := j.toRingHom.toAlgebra
  have hj : Function.Injective (algebraMap R L) := hs.1
  have : Module.IsTorsionFree R L := Module.isTorsionFree_iff_algebraMap_injective.mpr hj
  have hh : IsAlgebraic R a := by
    have H := hs.isAlgebraic
    exact IsAlgebraic.of_ringHom_of_comp_eq hs.1.aevalEquiv (RingHom.id L)
      (Algebra.IsAlgebraic.isAlgebraic _) hs.1.aevalEquiv.surjective Function.injective_id rfl
  obtain ⟨r,hr,hi⟩ := hh.exists_integral_multiple
  let b := r • a
  let y := fun i : Option s => i.elim b t
  let e := optionEquivLeft K s
  let P := minpoly R b
  have hd : ∀ q : MvPolynomial (Option s) K,
      aeval y q = Polynomial.aeval b (e q) := by
    have h : (aeval y : MvPolynomial (Option s) K →ₐ[K] L).toRingHom =
        (Polynomial.aeval b : Polynomial R →ₐ[R] L).toRingHom.comp e.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change aeval y (C c) = Polynomial.aeval b (optionEquivLeft K s (C c))
        rw [aeval_C,optionEquivLeft_C,Polynomial.aeval_C]
        exact (aeval_C (R := K) (f := t) c).symm
      intro i
      change aeval y (X i) = Polynomial.aeval b (optionEquivLeft K s (X i))
      cases i with
      | none => rw [aeval_X,optionEquivLeft_X_none,Polynomial.aeval_X]; rfl
      | some i =>
        rw [aeval_X,optionEquivLeft_X_some,Polynomial.aeval_C]
        exact (aeval_X (R := K) (f := t) i).symm
    exact fun q => DFunLike.congr_fun h q
  refine ⟨Option s,inferInstance,y,e.symm P,(minpoly.irreducible hi).map e.symm,?_,?_⟩
  · intro q
    rw [hd,← map_dvd_iff e,e.apply_symm_apply]
    constructor
    · exact minpoly.isIntegrallyClosed_dvd hi
    rintro ⟨f,hf⟩
    rw [hf,map_mul]
    exact mul_eq_zero_of_left (minpoly.aeval _ _) _
  let D := IntermediateField.adjoin K (Set.range y)
  have hE : E ≤ D := by
    apply adjoin_le_iff.mpr
    intro x hx
    exact subset_adjoin _ _ ⟨some ⟨x,hx⟩,rfl⟩
  have hb : b ∈ D := subset_adjoin _ _ ⟨none,rfl⟩
  have hr' : algebraMap R L r ∈ D := by
    apply hE
    apply Algebra.adjoin_le (S := E.toSubalgebra) (s := Set.range t) _ (show
      j r ∈ Algebra.adjoin K (Set.range t) by
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨r,rfl⟩)
    rintro _ ⟨i,rfl⟩
    exact subset_adjoin _ _ i.property
  have ha' : a ∈ D := by
    have h := D.div_mem hb hr'
    rwa [show b = algebraMap R L r * a from Algebra.smul_def _ _,
      mul_div_cancel_left₀ _ ((map_ne_zero_iff _ hj).mpr hr)] at h
  change D = ⊤
  apply top_unique
  intro x _
  have hx : x ∈ IntermediateField.adjoin E {a} := by rw [ha]; exact mem_top
  exact ((adjoin_subset_adjoin_iff E (F' := K) (S := {a}) (S' := Set.range y)).mpr ⟨by rintro _ ⟨c,rfl⟩; exact hE c.property,
    Set.singleton_subset_iff.mpr ha'⟩) hx

variable {J ι : Type} [Algebra K L]

lemma ratio_of_top {y : J → L} (h : IntermediateField.adjoin K (Set.range y) = ⊤)
    (a : L) : ∃ f g : MvPolynomial J K, aeval y g ≠ 0 ∧ aeval y f / aeval y g = a := by
  obtain ⟨r,hr,s,hs,ha⟩ := mem_adjoin_iff_div.mp (show a ∈ IntermediateField.adjoin K
    (Set.range y) by rw [h]; exact mem_top)
  by_cases e : s = 0
  · exact ⟨0,1,by simp,by simp [ha,e]⟩
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨f,rfl⟩ := hr
  obtain ⟨g,rfl⟩ := hs
  exact ⟨f,g,e,ha.symm⟩

def Subst (x : ι → L) (t : ι → K) := ∀ p : MvPolynomial ι K, aeval x p = 0 → eval t p = 0

lemma ratio_poly (a b : ι → MvPolynomial J K) (p : MvPolynomial ι K) :
    ∃ r s : MvPolynomial J K, ∀ (M : Type) [Field M] [Algebra K M] (t : J → M),
      (∀ i, aeval t (b i) ≠ 0) → aeval t s ≠ 0 ∧
      aeval t r / aeval t s = aeval (fun i => aeval t (a i) / aeval t (b i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c,1,by intros; simp⟩
  | add p q hp hq =>
    obtain ⟨f,g,h⟩ := hp
    obtain ⟨r,s,k⟩ := hq
    refine ⟨f*s+g*r,g*s,fun M _ _ t ht => ?_⟩
    obtain ⟨hg,he⟩ := h M t ht
    obtain ⟨hs,he'⟩ := k M t ht
    rw [map_mul,map_add,map_add,map_mul,map_mul,← he,← he',div_add_div _ _ hg hs]
    exact ⟨mul_ne_zero hg hs,rfl⟩
  | mul_X p i hp =>
    obtain ⟨f,g,h⟩ := hp
    refine ⟨f*a i,g*b i,fun M _ _ t ht => ?_⟩
    obtain ⟨hg,he⟩ := h M t ht
    rw [map_mul,map_mul,map_mul,aeval_X,← he,div_mul_div_comm]
    exact ⟨mul_ne_zero hg (ht i),rfl⟩

lemma subst_ratio {y : J → L} {t : J → K} (h : Subst y t)
    {a b : ι → MvPolynomial J K}
    (hb : ∀ i, aeval y (b i) ≠ 0) (ht : ∀ i, eval t (b i) ≠ 0) :
    Subst (fun i => aeval y (a i) / aeval y (b i))
      (fun i => eval t (a i) / eval t (b i)) := by
  intro p hp
  obtain ⟨r,s,e⟩ := ratio_poly a b p
  obtain ⟨hs,he⟩ := e L y hb
  rw [hp,div_eq_zero_iff] at he
  have ht' := e K t (by simpa only [aeval_eq_eval] using ht)
  simp only [aeval_eq_eval,h r (he.resolve_right hs),zero_div] at ht'
  exact ht'.2.symm

lemma subst_div {y : J → L} {t : J → K} (h : Subst y t)
    (a b c d : MvPolynomial J K) (hb : aeval y b ≠ 0) (hd : aeval y d ≠ 0)
    (hb' : eval t b ≠ 0) (hd' : eval t d ≠ 0)
    (he : aeval y a / aeval y b = aeval y c / aeval y d) :
    eval t a / eval t b = eval t c / eval t d := by
  rw [div_eq_div_iff hb hd] at he
  rw [div_eq_div_iff hb' hd',← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub]
  apply h
  rw [map_sub,map_mul,map_mul,he,sub_self]

lemma parametrise [Finite ι] [PerfectField K] [Algebra.EssFiniteType K L]
    (x : ι → L) (hx : IntermediateField.adjoin K (Set.range x) = ⊤) :
    ∃ (J : Type) (_ : Finite J) (p : MvPolynomial J K) (a b : ι → MvPolynomial J K)
      (f : MvPolynomial ι K), Irreducible p ∧ aeval x f ≠ 0 ∧
      (∀ t, eval t p = 0 → (∀ i, eval t (b i) ≠ 0) →
        Subst x (fun i => eval t (a i) / eval t (b i))) ∧
      ∀ w, Subst x w → eval w f ≠ 0 → ∃ t, eval t p = 0 ∧
        (∀ i, eval t (b i) ≠ 0) ∧ (fun i => eval t (a i) / eval t (b i)) = w := by
  classical
  obtain ⟨J,hJ,y,p,hp,he,hy⟩ := hypersurface K L
  choose a b hb ha using fun i => ratio_of_top hy (x i)
  choose c d hd hc using fun j => ratio_of_top hx (y j)
  have hu : (fun i => aeval y (a i) / aeval y (b i)) = x := funext ha
  have hv : (fun j => aeval x (c j) / aeval x (d j)) = y := funext hc
  choose r s e using fun i => ratio_poly c d (a i)
  choose v w g using fun i => ratio_poly c d (b i)
  have H (i) := e i L x hd
  have G (i) := g i L x hd
  simp only [hv] at H G
  have hV (i) : aeval x (v i) ≠ 0 := fun h => hb i (by rw [← (G i).2,h,zero_div])
  let _ := Fintype.ofFinite J
  let _ := Fintype.ofFinite ι
  let f := (∏ j, d j) * ∏ i, v i
  refine ⟨J,hJ,p,a,b,f,hp,?_,?_,?_⟩
  · simp only [f,map_mul,map_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
      (Finset.prod_ne_zero_iff.mpr fun i _ => hV i)
  · intro t ht ht'
    have h : Subst y t := by
      intro q hq
      obtain ⟨l,rfl⟩ := (he _).mp hq
      rw [map_mul,ht,zero_mul]
    exact hu ▸ subst_ratio (a := a) h hb ht'
  intro z hz hf
  simp only [f,map_mul,map_prod,ne_eq,mul_eq_zero,not_or] at hf
  have hD (j) := Finset.prod_ne_zero_iff.mp hf.1 j (Finset.mem_univ _)
  have hW (i) := Finset.prod_ne_zero_iff.mp hf.2 i (Finset.mem_univ _)
  let t := fun j => eval z (c j) / eval z (d j)
  have hyt : Subst y t := hv ▸ subst_ratio (a := c) hz hd hD
  have E (i) : eval z (s i) ≠ 0 ∧ eval z (r i) / eval z (s i) = eval t (a i) := by
    simpa only [aeval_eq_eval] using e i K z (by simpa only [aeval_eq_eval] using hD)
  have B (i) : eval z (w i) ≠ 0 ∧ eval z (v i) / eval z (w i) = eval t (b i) := by
    simpa only [aeval_eq_eval] using g i K z (by simpa only [aeval_eq_eval] using hD)
  refine ⟨t,hyt _ ((he _).mpr dvd_rfl),fun i => ?_,?_⟩
  · rw [← (B i).2]
    exact div_ne_zero (hW i) (B i).1
  funext i
  have h := ha i
  rw [← (H i).2,← (G i).2,div_div_div_eq] at h
  have hh := subst_div hz (r i * w i) (s i * v i) (X i) 1
    (by rw [map_mul]; exact mul_ne_zero (H i).1 (hV i)) (by simp)
    (by rw [map_mul]; exact mul_ne_zero (E i).1 (hW i)) (by simp)
    (by simpa only [map_mul,aeval_X,map_one,div_one] using h)
  rw [← (E i).2,← (B i).2,div_div_div_eq]
  simpa only [map_mul,eval_X,map_one,div_one] using hh

def generic {ι : Type} (P : Ideal (MvPolynomial ι K)) [P.IsPrime] (i : ι) :
    FractionRing (MvPolynomial ι K ⧸ P) :=
  algebraMap _ _ (Ideal.Quotient.mk P (X i))

lemma generic_spec {ι : Type} (P : Ideal (MvPolynomial ι K)) [P.IsPrime] :
    (∀ p, aeval (generic P) p = 0 ↔ p ∈ P) ∧
    IntermediateField.adjoin K (Set.range (generic P)) = ⊤ := by
  let R := MvPolynomial ι K ⧸ P
  let L := FractionRing R
  let j := IsScalarTower.toAlgHom K R L
  have he : (aeval (generic P) : MvPolynomial ι K →ₐ[K] L) = j.comp (Ideal.Quotient.mkₐ K P) := by
    ext i
    rw [aeval_X]
    rfl
  constructor
  · intro p
    rw [he,AlgHom.comp_apply, map_eq_zero_iff j (show Function.Injective j from IsFractionRing.injective R L)]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hm (r : R) : algebraMap R L r ∈ IntermediateField.adjoin K (Set.range (generic P)) := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (Algebra.adjoin_le (S := (IntermediateField.adjoin K (Set.range (generic P))).toSubalgebra)
      (s := Set.range (generic P)) (subset_adjoin _ _)) (by
        rw [Algebra.adjoin_range_eq_range_aeval,he]
        exact ⟨p,rfl⟩)
  apply top_unique
  intro a _
  obtain ⟨r,s,_,rfl⟩ := IsFractionRing.div_surjective (A := R) a
  exact div_mem (hm r) (hm s)

def Patch (p : MvPolynomial J K) (a b : ι → MvPolynomial J K) : Set (ι → K) :=
  {v | ∃ t, eval t p = 0 ∧ (∀ i, eval t (b i) ≠ 0) ∧
    (fun i => eval t (a i) / eval t (b i)) = v}

set_option maxHeartbeats 800000 in
lemma cover_pair [IsAlgClosed K] (D : Subgroup (MatGroup n K))
    (hi : Irr (D : Set (MatGroup n K))) (hc : ZClosed D) {z} (hz : z ∈ D) :
    ∃ (J : Type) (_ : Finite J) (p : MvPolynomial J K)
      (a b : MatrixSlot n → MvPolynomial J K), Irreducible p ∧
      Patch p a b ⊆ entriesInv '' (D : Set (MatGroup n K)) ∧ ∃ w : MatGroup n K,
        entriesInv w ∈ Patch p a b ∧ entriesInv (z * w) ∈ Patch p a b := by
  let T := entriesInv '' (D : Set (MatGroup n K))
  let P := zeros T
  have hP : P.IsPrime := irr_prime hi D.one_mem
  let R := Reg n K ⧸ P
  let L := FractionRing R
  have : Algebra.EssFiniteType R L := Algebra.EssFiniteType.of_isLocalization L (nonZeroDivisors R)
  have : Algebra.EssFiniteType K L := Algebra.EssFiniteType.comp K R L
  obtain ⟨hker,htop⟩ := generic_spec P
  obtain ⟨J,hJ,p,a,b,f,hp,hf,h₁,h₂⟩ := parametrise (generic P) htop
  refine ⟨J,hJ,p,a,b,hp,?_,?_⟩
  · rintro _ ⟨t,ht,hb,rfl⟩
    have e := h₁ t ht hb
    obtain ⟨x,hx⟩ := recover_entries _ (fun r hr => e r ((hker _).mpr (zeros_mem.mpr (by
      rintro _ ⟨y,_,rfl⟩
      exact hr y))))
    refine ⟨x,hc x ?_,hx⟩
    intro r hr
    rw [hx]
    apply e
    apply (hker _).mpr
    apply zeros_mem.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact hr y hy
  have hu : ∃ w ∈ D, eval (entriesInv w) f ≠ 0 := by
    by_contra! h
    apply hf
    rw [hker,zeros_mem]
    rintro _ ⟨y,hy,rfl⟩
    exact h y hy
  have hv : ∃ w ∈ D, eval (entriesInv w) (changeVars z 1 f) ≠ 0 := by
    obtain ⟨w,hw,h⟩ := hu
    exact ⟨_,D.mul_mem (D.inv_mem hz) hw,by rwa [change_ev,mul_one,mul_inv_cancel_left]⟩
  obtain ⟨w,hw,hf,hf'⟩ := hi f (changeVars z 1 f) hu hv
  rw [change_ev,mul_one] at hf'
  have hsub (x) (hx : x ∈ D) : Subst (generic P) (entriesInv x) :=
    fun r hr => zeros_mem.mp ((hker r).mp hr) _ ⟨x,hx,rfl⟩
  exact ⟨w,h₂ _ (hsub _ hw) hf,h₂ _ (hsub _ (D.mul_mem hz hw)) hf'⟩

lemma patch_irr [Finite J] [Finite ι] [IsAlgClosed K] {p : MvPolynomial J K}
    (hp : Irreducible p) (a b : ι → MvPolynomial J K) (f g : MvPolynomial ι K)
    (hf : ∃ x ∈ Patch p a b, eval x f ≠ 0)
    (hg : ∃ x ∈ Patch p a b, eval x g ≠ 0) :
    ∃ x ∈ Patch p a b, eval x f ≠ 0 ∧ eval x g ≠ 0 := by
  classical
  let _ := Fintype.ofFinite ι
  let Q := Ideal.span ({p} : Set (MvPolynomial J K))
  have hQ : Q.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp)
  have mem (r) : r ∈ Q ↔ ∀ t, eval t p = 0 → eval t r = 0 := by
    have he : zeroLocus K Q = {t | eval t p = 0} := by
      rw [show Q = Ideal.span ({p} : Set (MvPolynomial J K)) from rfl,zeroLocus_span]
      ext
      simp [aeval_eq_eval]
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) Q,he]
    exact zeros_mem
  have h (r : MvPolynomial ι K) (hr : ∃ x ∈ Patch p a b, eval x r ≠ 0) :
      ∃ s, s ∉ Q ∧ ∀ t, eval t s ≠ 0 → (∀ i, eval t (b i) ≠ 0) ∧
        eval (fun i => eval t (a i) / eval t (b i)) r ≠ 0 := by
    obtain ⟨u,v,e⟩ := ratio_poly a b r
    have H (t : J → K) (ht : ∀ i, eval t (b i) ≠ 0) :
        eval t v ≠ 0 ∧ eval t u / eval t v = eval (fun i => eval t (a i) / eval t (b i)) r := by
      simpa only [aeval_eq_eval] using e K t (by simpa only [aeval_eq_eval] using ht)
    refine ⟨u * ∏ i, b i,?_,?_⟩
    · obtain ⟨_,⟨t,ht,hb,rfl⟩,hr⟩ := hr
      intro hu
      have he := (mem _).mp hu t ht
      rw [map_mul,map_prod] at he
      rw [← (H t hb).2,(mul_eq_zero.mp he).resolve_right
        (Finset.prod_ne_zero_iff.mpr (fun i _ => hb i)), zero_div] at hr
      exact hr rfl
    intro t ht
    rw [map_mul,map_prod] at ht
    have hb (i) := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) i (Finset.mem_univ _)
    rw [← (H t hb).2]
    exact ⟨hb,div_ne_zero (left_ne_zero_of_mul ht) (H t hb).1⟩
  obtain ⟨u,hu,hu'⟩ := h _ hf
  obtain ⟨v,hv,hv'⟩ := h _ hg
  have hn : u*v ∉ Q := fun he => (hQ.mem_or_mem he).elim hu hv
  rw [mem] at hn
  push Not at hn
  obtain ⟨t,ht,hne⟩ := hn
  rw [map_mul] at hne
  obtain ⟨h1,h2⟩ := hu' t (left_ne_zero_of_mul hne)
  exact ⟨_,⟨t,ht,h1,rfl⟩,h2,(hv' t (right_ne_zero_of_mul hne)).2⟩

end

variable {I ι : Type} (U : Ultrafilter I)
abbrev Ultra (U : Ultrafilter I) (K : Type) := Germ (U : Filter I) K
abbrev ulim : (I → K) →+* Ultra U K := Germ.coeRingHom _
abbrev atIdx (i : I) : (I → K) →+* K := Pi.evalRingHom _ i

lemma ulim_eq (a b : I → K) : ulim U a = ulim U b ↔ ∀ᶠ i in (U : Filter I), a i = b i :=
  Germ.coe_eq

lemma ulim_surj : Function.Surjective (ulim U (K := K)) :=
  fun x => Germ.inductionOn x fun y => ⟨y,rfl⟩

lemma some_seq {α : Type} [Nonempty α] {p : I → α → Prop}
    (h : ∀ᶠ i in (U : Filter I), ∃ t, p i t) :
    ∃ t : I → α, ∀ᶠ i in (U : Filter I), p i (t i) := by
  classical
  exact ⟨fun i => if e : ∃ t, p i t then e.choose else Classical.arbitrary _,
    h.mono fun i hi => by simp only [dite_eq_left hi]; exact hi.choose_spec⟩

lemma uall {α : Type} [Nonempty α] {p : I → α → Prop}
    (h : ∀ t : I → α, ∀ᶠ i in (U : Filter I), p i (t i)) :
    ∀ᶠ i in (U : Filter I), ∀ t, p i t := by
  by_contra hn
  have hn := Ultrafilter.eventually_not.mpr hn
  simp only [not_forall] at hn
  obtain ⟨t,ht⟩ := some_seq U hn
  exact Ultrafilter.eventually_not.mp ht (h t)

lemma uclosed [IsAlgClosed K] : IsAlgClosed (Ultra U K) := by
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  obtain ⟨f,hf⟩ := Polynomial.map_surjective (ulim U) (ulim_surj U) p
  have hex : ∀ᶠ i in (U : Filter I), ∃ t, (f.map (atIdx i)).eval t = 0 := by
    have h : ∀ᶠ i in (U : Filter I), f.coeff p.natDegree i ≠ 0 := by
      rw [Ultrafilter.eventually_not]
      intro he
      apply Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero
      change p.coeff p.natDegree = 0
      have hh := congrArg (fun z : Polynomial (Ultra U K) => z.coeff p.natDegree) hf
      rw [Polynomial.coeff_map] at hh
      exact hh.symm.trans ((ulim_eq U _ 0).mpr he)
    filter_upwards [h] with i hi
    apply IsAlgClosed.exists_root
    have hle := Polynomial.le_degree_of_ne_zero
      (show (f.map (atIdx i)).coeff p.natDegree ≠ 0 by rw [Polynomial.coeff_map]; exact hi)
    have hp' := Polynomial.degree_pos_of_irreducible hp
    rw [Polynomial.degree_eq_natDegree hp.ne_zero] at hp'
    exact ne_of_gt (lt_of_lt_of_le hp' hle)
  obtain ⟨t,ht⟩ := some_seq U hex
  refine ⟨ulim U t,?_⟩
  rw [← hf, ← Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_at_apply]
  apply (ulim_eq U _ 0).mpr
  filter_upwards [ht] with i hi
  change atIdx i (f.eval t) = 0
  rwa [← Polynomial.eval₂_at_apply,Polynomial.eval₂_eq_eval_map]

abbrev fibre (p : MvPolynomial ι (I → K)) (i : I) := MvPolynomial.map (atIdx i) p
abbrev upoly (p : MvPolynomial ι (I → K)) := MvPolynomial.map (ulim U) p

lemma poly_eq (p r : MvPolynomial ι (I → K)) :
    upoly U p = upoly U r ↔ ∀ᶠ i in (U : Filter I), fibre p i = fibre r i := by
  classical
  constructor
  · intro he
    have h : ∀ᶠ i in (U : Filter I), ∀ m ∈ p.support ∪ r.support, p.coeff m i = r.coeff m i := by
      rw [eventually_all_finset]
      intro m _
      apply (ulim_eq U _ _).mp
      simpa only [upoly,coeff_map] using congrArg (fun z : MvPolynomial ι (Ultra U K) => z.coeff m) he
    filter_upwards [h] with i hi
    apply MvPolynomial.ext
    intro m
    rw [coeff_map,coeff_map]
    by_cases hm : m ∈ p.support ∪ r.support
    · exact hi m hm
    simp only [Finset.mem_union,mem_support_iff,ne_eq,not_or,not_not] at hm
    rw [hm.1,hm.2]
  intro h
  apply MvPolynomial.ext
  intro m
  rw [coeff_map,coeff_map]
  apply (ulim_eq U _ _).mpr
  filter_upwards [h] with i hi
  have he := congrArg (fun z : MvPolynomial ι K => z.coeff m) hi
  rw [coeff_map,coeff_map] at he
  exact he

lemma lift_bounded [Finite ι] (d : ℕ) (p : I → MvPolynomial ι K) :
    ∃ P : MvPolynomial ι (I → K), ∀ i, (p i).totalDegree ≤ d → fibre P i = p i := by
  classical
  let m : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => d
  refine ⟨∑ j ∈ Finset.Iic m, monomial j (fun i => (p i).coeff j),fun i hi => ?_⟩
  unfold fibre
  rw [map_sum]
  simp only [map_monomial, atIdx, Pi.evalRingHom_apply]
  conv_rhs => rw [(p i).as_sum]
  symm
  apply Finset.sum_subset
  · intro j hj
    apply Finset.mem_Iic.mpr
    intro k
    exact (monomial_le_degreeOf k hj).trans ((degreeOf_le_totalDegree _ _).trans hi)
  intro j _ hj
  simp only [mem_support_iff, ne_eq, not_not] at hj
  simp [hj]

lemma spread_unit (p : MvPolynomial ι (I → K)) :
    IsUnit (upoly U p) → ∀ᶠ i in (U : Filter I), IsUnit (fibre p i) := by
  rw [isUnit_iff_dvd_one]
  rintro ⟨r,hr⟩
  obtain ⟨R,rfl⟩ := MvPolynomial.map_surjective _ (ulim_surj U) r
  have h : upoly U 1 = upoly U (p * R) := by simpa only [upoly,map_one,map_mul] using hr
  filter_upwards [(poly_eq U _ _).mp h] with i hi
  rw [isUnit_iff_dvd_one]
  exact ⟨fibre R i,by simpa only [fibre,map_one,map_mul] using hi⟩

lemma spread_irred [Finite ι] (p : MvPolynomial ι (I → K)) (h : Irreducible (upoly U p)) :
    ∀ᶠ i in (U : Filter I), Irreducible (fibre p i) := by
  have h0 : ∀ᶠ i in (U : Filter I), fibre p i ≠ 0 := by
    rw [Ultrafilter.eventually_not]
    intro he
    exact h.ne_zero (by simpa [upoly] using (poly_eq U p 0).mpr (by simpa [fibre] using he))
  have hu : ∀ᶠ i in (U : Filter I), ¬IsUnit (fibre p i) := by
    rw [Ultrafilter.eventually_not]
    intro he
    apply h.not_isUnit
    rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced,totalDegree_eq_zero_iff_eq_C]
    have h' : upoly U p = upoly U (C (p.coeff 0)) := by
      rw [poly_eq]
      filter_upwards [he] with i hi
      rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced,totalDegree_eq_zero_iff_eq_C] at hi
      simpa only [fibre, coeff_map,map_C] using hi.2
    refine ⟨?_,by simpa only [upoly, coeff_map,map_C] using h'⟩
    rw [isUnit_iff_ne_zero, coeff_map]
    intro hc
    apply Ultrafilter.eventually_not.mp _ ((ulim_eq U _ 0).mp hc)
    filter_upwards [he] with i hi
    rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced] at hi
    have hh := hi.1.ne_zero
    rw [coeff_map] at hh
    exact hh
  have hd : ∀ᶠ i in (U : Filter I), ∀ f g, fibre p i = f * g → IsUnit f ∨ IsUnit g := by
    apply uall U
    intro f
    apply uall U
    intro g
    by_cases he : ∀ᶠ i in (U : Filter I), fibre p i = f i * g i
    · obtain ⟨F,hF⟩ := lift_bounded p.totalDegree f
      obtain ⟨G,hG⟩ := lift_bounded p.totalDegree g
      have ht : ∀ᶠ i in (U : Filter I), fibre F i = f i ∧ fibre G i = g i := by
        filter_upwards [h0,he] with i hi hi'
        have hh : (fibre p i).totalDegree ≤ p.totalDegree := by
          rw [totalDegree_eq, totalDegree_eq]
          exact Finset.sup_mono (support_map_subset _ _)
        rw [hi'] at hi
        rw [hi',totalDegree_mul_of_isDomain (left_ne_zero_of_mul hi) (right_ne_zero_of_mul hi)] at hh
        exact ⟨hF i (by omega), hG i (by omega)⟩
      have hfg : upoly U p = upoly U (F * G) := by
        rw [poly_eq]
        filter_upwards [ht,he] with i hi hi'
        rw [hi', ← hi.1, ← hi.2, fibre, fibre, fibre,map_mul]
      simp only [upoly,map_mul] at hfg
      rcases h.isUnit_or_isUnit hfg with hF'|hG'
      · filter_upwards [ht,spread_unit U F hF'] with i hi hfi _
        exact Or.inl (hi.1 ▸ hfi)
      · filter_upwards [ht,spread_unit U G hG'] with i hi hgi _
        exact Or.inr (hi.2 ▸ hgi)
    filter_upwards [Ultrafilter.eventually_not.mpr he] with i hi e
    exact (hi e).elim
  filter_upwards [hu,hd] with i hi hi'
  exact ⟨hi,fun {a b} => hi' a b⟩

variable {J : Type}

def tup (x : I → ι → K) : ι → Ultra U K := fun r => ulim U (fun i => x i r)

lemma tup_eq [Finite ι] (x y : I → ι → K) :
    tup U x = tup U y ↔ ∀ᶠ i in (U : Filter I), x i = y i := by
  simp only [funext_iff,tup,ulim_eq,eventually_all]

lemma eval_up (p : MvPolynomial ι (I → K)) (x : I → ι → K) :
    eval (tup U x) (upoly U p) = ulim U (fun i => eval (x i) (fibre p i)) := by
  let y := fun r i => x i r
  have e (i : I) : eval (x i) (fibre p i) = eval y p i := by
    change _ = atIdx i (eval y p)
    rw [eval_map, eval₂_comp]
    rfl
  simp_rw [e]
  change _ = ulim U (eval y p)
  rw [eval_map,eval₂_comp]
  rfl

lemma patch_up [Finite ι] {p : MvPolynomial J (I → K)}
    {a b : ι → MvPolynomial J (I → K)} (x : I → ι → K) :
    tup U x ∈ Patch (upoly U p) (upoly U ∘ a) (upoly U ∘ b) ↔
      ∀ᶠ i in (U : Filter I), x i ∈ Patch (fibre p i) (fun r => fibre (a r) i)
        (fun r => fibre (b r) i) := by
  have e (t : I → J → K) :
      (eval (tup U t) (upoly U p) = 0 ∧ (∀ r, eval (tup U t) (upoly U (b r)) ≠ 0) ∧
        (fun r => eval (tup U t) (upoly U (a r)) / eval (tup U t) (upoly U (b r))) = tup U x) ↔
        ∀ᶠ i in (U : Filter I), eval (t i) (fibre p i) = 0 ∧
        (∀ r, eval (t i) (fibre (b r) i) ≠ 0) ∧
        (fun r => eval (t i) (fibre (a r) i) / eval (t i) (fibre (b r) i)) = x i := by
    have ez (z : I → K) : ulim U z = 0 ↔ ∀ᶠ i in (U : Filter I), z i = 0 := ulim_eq U z 0
    simp only [eval_up, ez,ne_eq,← Ultrafilter.eventually_not, eventually_and,eventually_all]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [← tup_eq]
    rfl
  constructor
  · rintro ⟨t,ht⟩
    choose y hy using fun r => ulim_surj U (t r)
    let z := fun i r => y r i
    rw [← show tup U z = t from funext hy] at ht
    exact ((e z).mp ht).mono fun i hi => ⟨z i,hi⟩
  intro h
  obtain ⟨t,ht⟩ := some_seq U h
  exact ⟨_,(e t).mpr ht⟩

def mseq (x : I → Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) (I → K) :=
  Matrix.of fun i j k => x k i j

lemma mseq_ext {x y : Matrix (Fin n) (Fin n) (I → K)}
    (h : ∀ i, (atIdx i).mapMatrix x = (atIdx i).mapMatrix y) : x = y :=
  Matrix.ext fun r s => funext fun i => congrArg (fun m : Matrix (Fin n) (Fin n) K => m r s) (h i)

def glseq (x : I → MatGroup n K) : Matrix.GeneralLinearGroup (Fin n) (I → K) where
  val := mseq fun i => (x i).val
  inv := mseq fun i => ((x i)⁻¹).val
  val_inv := mseq_ext fun i => by rw [map_mul,map_one]; exact Units.mul_inv (x i)
  inv_val := mseq_ext fun i => by rw [map_mul,map_one]; exact Units.inv_mul (x i)

def glUp : (I → MatGroup n K) →* MatGroup n (Ultra U K) where
  toFun x := map (ulim U) (glseq x)
  map_one' := by
    have h : glseq (1 : I → MatGroup n K) = 1 := Units.ext (mseq_ext fun i => by
      rw [Units.val_one,map_one]; rfl)
    rw [h,map_one]
  map_mul' x y := by
    have h : glseq (x*y) = glseq x * glseq y := Units.ext (mseq_ext fun i => by
      rw [Units.val_mul,map_mul]; rfl)
    rw [h,map_mul]

lemma gl_entries (x : I → MatGroup n K) :
    entriesInv (glUp U x) = tup U (fun i => entriesInv (x i)) := by
  funext t
  rcases t with ⟨b,r,s⟩
  cases b
  · rw [entriesInv,← map_inv]
    rfl
  · rfl

lemma gl_eq (x y : I → MatGroup n K) :
    glUp U x = glUp U y ↔ ∀ᶠ i in (U : Filter I), x i = y i := by
  have he {L : Type} [Field L] (a b : MatGroup n L) :
      a = b ↔ entriesInv a = entriesInv b :=
    ⟨fun h => congrArg _ h,fun h => Units.ext (Matrix.ext fun i j => congrFun h (true,i,j))⟩
  simp_rw [he,gl_entries,tup_eq]

lemma gl_surj : Function.Surjective (glUp U (n := n) (K := K)) := by
  intro x
  choose t ht using fun j => ulim_surj U (entriesInv x j)
  let m (b : Bool) (i : I) : Matrix (Fin n) (Fin n) K := Matrix.of fun r s => t (b,r,s) i
  have he (b : Bool) : ∀ᶠ i in (U : Filter I), m b i * m (!b) i = 1 := by
    suffices H : ∀ᶠ i in (U : Filter I), ∀ r s, (m b i * m (!b) i) r s =
        (1 : Matrix (Fin n) (Fin n) K) r s from H.mono fun _ => Matrix.ext
    simp only [eventually_all]
    intro r s
    let P := mseq (m b) * mseq (m (!b))
    have hm (c : Bool) : (ulim U).mapMatrix (mseq (m c)) =
        if c then x.val else (x⁻¹).val := by
      cases c <;> exact Matrix.ext fun i j => ht _
    have h : (ulim U).mapMatrix P = 1 := by
      unfold P
      rw [map_mul,hm,hm]
      cases b
      · exact Units.inv_mul _
      · exact Units.mul_inv _
    have ht : ulim U (P r s) = ulim U ((1 : Matrix (Fin n) (Fin n) (I → K)) r s) :=
      congrArg (fun M : Matrix (Fin n) (Fin n) (Ultra U K) => M r s)
        (h.trans (map_one ((ulim U (K := K)).mapMatrix (m := Fin n))).symm)
    filter_upwards [(ulim_eq U _ _).mp ht] with i hi
    have ha : (atIdx i).mapMatrix P = m b i * m (!b) i := by unfold P; rw [map_mul]; rfl
    rw [← ha,← map_one ((atIdx i (K := K)).mapMatrix (m := Fin n))]
    exact hi
  obtain ⟨y,hy⟩ := some_seq U (p := fun i (z : MatGroup n K) => z.val = m true i)
    ((he true |>.and (he false)).mono fun i hi => ⟨⟨_,_,hi.1,hi.2⟩,rfl⟩)
  refine ⟨y,Units.ext (Matrix.ext fun r s => ?_)⟩
  exact ((ulim_eq U _ (t (true,r,s))).mpr (hy.mono fun i hi =>
    congrArg (fun M => (M : Matrix (Fin n) (Fin n) K) r s) hi)).trans (ht (true,r,s))

lemma incl_up [Finite ι] {s t : I → Set (ι → K)}
    (h : ∀ x : I → ι → K, (∀ᶠ i in (U : Filter I), x i ∈ s i) →
      ∀ᶠ i in (U : Filter I), x i ∈ t i) :
    ∀ᶠ i in (U : Filter I), s i ⊆ t i := by
  apply uall U
  intro x
  rcases U.em (fun i => x i ∈ s i) with hx|hx
  · exact (h x hx).mono fun i hi _ => hi
  exact hx.mono fun i hi he => (hi he).elim

lemma irr_shift [Finite J] [IsAlgClosed K] {p : MvPolynomial J K} (hp : Irreducible p)
    (a b : MatrixSlot n → MvPolynomial J K) {D : Subgroup (MatGroup n K)}
    (h : Patch p a b ⊆ entriesInv '' (D : Set (MatGroup n K))) (w z : MatGroup n K)
    (h1 : entriesInv w ∈ Patch p a b) (h2 : entriesInv (z*w) ∈ Patch p a b) :
    z ∈ identityPart D := by
  have mem x (hx : entriesInv x ∈ Patch p a b) : x ∈ D := by
    obtain ⟨y,hy,he⟩ := h hx
    rwa [← show y = x from Units.ext (Matrix.ext fun i j => congrFun he (true,i,j))]
  refine ⟨{x | entriesInv (x*w) ∈ Patch p a b},?_,?_,by simpa using h1,h2⟩
  · rintro f g ⟨x,hx,hf⟩ ⟨y,hy,hg⟩
    obtain ⟨t,ht,hf',hg'⟩ := patch_irr hp a b (changeVars 1 w⁻¹ f) (changeVars 1 w⁻¹ g)
      ⟨_,hx,by rwa [change_ev,one_mul,mul_inv_cancel_right]⟩
      ⟨_,hy,by rwa [change_ev,one_mul,mul_inv_cancel_right]⟩
    obtain ⟨r,hr,rfl⟩ := h ht
    rw [change_ev,one_mul] at hf' hg'
    exact ⟨r*w⁻¹,by change entriesInv (r*w⁻¹*w) ∈ Patch p a b; rwa [inv_mul_cancel_right],hf',hg'⟩
  intro x hx
  simpa using D.mul_mem (mem (x*w) hx) (D.inv_mem (mem w h1))

set_option maxHeartbeats 600000 in
lemma up_component [IsAlgClosed K] (D : Subgroup (MatGroup n (Ultra U K)))
    (hi : Irr (D : Set (MatGroup n (Ultra U K)))) (hc : ZClosed D)
    (d : I → Subgroup (MatGroup n K))
    (hd : ∀ x, glUp U x ∈ D ↔ ∀ᶠ i in (U : Filter I), x i ∈ d i)
    (z : I → MatGroup n K) (hz : glUp U z ∈ D) :
    ∀ᶠ i in (U : Filter I), z i ∈ identityPart (d i) := by
  have : IsAlgClosed (Ultra U K) := uclosed U
  obtain ⟨J,hJ,p,a,b,hp,hsub,w,hw,hzw⟩ := cover_pair D hi hc hz
  obtain ⟨P,rfl⟩ := MvPolynomial.map_surjective _ (ulim_surj U) p
  choose A ha using fun i => MvPolynomial.map_surjective _ (ulim_surj U) (a i)
  choose B hb using fun i => MvPolynomial.map_surjective _ (ulim_surj U) (b i)
  have ha' : a = upoly U ∘ A := (funext ha).symm
  have hb' : b = upoly U ∘ B := (funext hb).symm
  subst a b
  obtain ⟨W,rfl⟩ := gl_surj U w
  rw [gl_entries] at hw
  rw [← map_mul,gl_entries] at hzw
  let S i := Patch (fibre P i) (fun j => fibre (A j) i) (fun j => fibre (B j) i)
  have hh : ∀ᶠ i in (U : Filter I), S i ⊆ entriesInv '' (d i : Set (MatGroup n K)) := by
    apply incl_up U
    intro x hx
    obtain ⟨m,hm,he⟩ := hsub ((patch_up U x).mpr hx)
    obtain ⟨M,rfl⟩ := gl_surj U m
    rw [gl_entries,tup_eq] at he
    filter_upwards [(hd M).mp hm,he] with i hi e
    exact ⟨_,hi,e⟩
  filter_upwards [hh,spread_irred U P hp,(patch_up U _).mp hw,
    (patch_up U _).mp hzw] with i h hP hw' hzw'
  exact irr_shift hP _ _ h (W i) _ hw' hzw'

lemma finite_cut (D : Subgroup (MatGroup n K)) (hc : ZClosed D) :
    ∃ s : Finset (Reg n K), ∀ x, x ∈ D ↔ ∀ p ∈ s, eval (entriesInv x) p = 0 := by
  let Q := zeros (entriesInv '' (D : Set (MatGroup n K)))
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian Q
  refine ⟨s,fun x => ?_⟩
  constructor
  · intro hx p hp
    exact zeros_mem.mp (show p ∈ Q by rw [← hs];exact Submodule.subset_span hp) _
      ⟨x,hx,rfl⟩
  intro h
  have hq : Q ≤ RingHom.ker (eval (entriesInv x)) := by
    rw [← hs]
    exact Submodule.span_le.mpr fun p hp => h p hp
  apply hc
  intro p hp
  apply hq
  apply zeros_mem.mpr
  rintro _ ⟨a,ha,rfl⟩
  exact hp a ha

def sigmaUp (s : I → K →+* K) : Ultra U K →+* Ultra U K where
  toFun := Quotient.map' (fun f i => s i (f i))
    (fun f g h => (show ∀ᶠ i in (U : Filter I), f i = g i from h).mono
      fun i hi => congrArg (s i) hi)
  map_zero' := (ulim_eq U _ 0).mpr (Eventually.of_forall fun i => map_zero (s i))
  map_one' := (ulim_eq U _ 1).mpr (Eventually.of_forall fun i => map_one (s i))
  map_add' := by
    intro x y
    obtain ⟨a,rfl⟩ := ulim_surj U x
    obtain ⟨b,rfl⟩ := ulim_surj U y
    exact (ulim_eq U (fun i => s i (a i+b i)) (fun i => s i (a i) + s i (b i))).mpr
      (Eventually.of_forall fun i => map_add _ _ _)
  map_mul' := by
    intro x y
    obtain ⟨a,rfl⟩ := ulim_surj U x
    obtain ⟨b,rfl⟩ := ulim_surj U y
    exact (ulim_eq U (fun i => s i (a i*b i)) (fun i => s i (a i) * s i (b i))).mpr
      (Eventually.of_forall fun i => map_mul _ _ _)

lemma up_sigma (s : I → K →+* K) (x : I → MatGroup n K) :
    map (sigmaUp U s) (glUp U x) = glUp U (fun i => map (s i) (x i)) :=
  Units.ext (Matrix.ext fun _ _ => rfl)

set_option maxHeartbeats 600000 in
lemma spread_group (D : Subgroup (MatGroup n (Ultra U K))) (hc : ZClosed D)
    (s : I → K →+* K) (hs : ∀ x ∈ D, map (sigmaUp U s) x ∈ D) :
    ∃ d : I → Subgroup (MatGroup n K),
      (∀ x, glUp U x ∈ D ↔ ∀ᶠ i in (U : Filter I), x i ∈ d i) ∧
      ∀ᶠ i in (U : Filter I), ZClosed (d i) ∧ ∀ x ∈ d i, map (s i) x ∈ d i := by
  classical
  obtain ⟨r,hr⟩ := finite_cut D hc
  choose p hp using fun j : r => MvPolynomial.map_surjective _ (ulim_surj U) j.val
  let T (i : I) (x : MatGroup n K) := ∀ j, eval (entriesInv x) (fibre (p j) i) = 0
  have he (x : I → MatGroup n K) : glUp U x ∈ D ↔ ∀ᶠ i in (U : Filter I), T i (x i) := by
    rw [hr,gl_entries]
    have e (a : Reg n (Ultra U K) → Prop) : (∀ p ∈ r, a p) ↔ ∀ p : r, a p :=
      ⟨fun h p => h _ p.2,fun h p hp => h ⟨p,hp⟩⟩
    rw [e (fun p => eval (tup U (fun i => entriesInv (x i))) p = 0)]
    unfold T
    rw [eventually_all]
    apply forall_congr'
    intro j
    rw [← hp j,show MvPolynomial.map (ulim U) (p j) = upoly U (p j) from rfl, eval_up]
    exact ulim_eq U _ 0
  have h1 : ∀ᶠ i in (U : Filter I), T i 1 := (he 1).mp (by rw [map_one]; exact D.one_mem)
  have h2 : ∀ᶠ i in (U : Filter I), ∀ x, T i x → T i x⁻¹ ∧ T i (map (s i) x) := by
    apply uall U
    intro x
    by_cases h : glUp U x ∈ D
    · have a := D.inv_mem h
      have b := hs _ h
      rw [← map_inv,he] at a
      rw [up_sigma,he] at b
      exact (a.and b).mono fun i e _ => e
    rw [he] at h
    exact (Ultrafilter.eventually_not.mpr h).mono fun i e h' => (e h').elim
  have h3 : ∀ᶠ i in (U : Filter I), ∀ x y, T i x → T i y → T i (x*y) := by
    apply uall U
    intro x
    apply uall U
    intro y
    by_cases h : glUp U x ∈ D ∧ glUp U y ∈ D
    · have e := D.mul_mem h.1 h.2
      rw [← map_mul,he] at e
      exact e.mono fun i h _ _ => h
    rw [he,he,← eventually_and] at h
    exact (Ultrafilter.eventually_not.mpr h).mono fun i e hx hy => (e ⟨hx,hy⟩).elim
  have hd : ∀ᶠ i in (U : Filter I), ∃ d : Subgroup (MatGroup n K),
      (∀ x, x ∈ d ↔ T i x) ∧ ∀ x ∈ d, map (s i) x ∈ d := by
    filter_upwards [h1,h2,h3] with i e a b
    exact ⟨⟨⟨⟨{x | T i x},fun {x y} => b x y⟩,e⟩,fun h => (a _ h).1⟩,
      fun _ => Iff.rfl,fun x h => (a x h).2⟩
  obtain ⟨d,h⟩ := some_seq U hd
  refine ⟨d,fun x => (he x).trans (eventually_congr (h.mono fun i hi => (hi.1 _).symm)),?_⟩
  filter_upwards [h] with i hi
  refine ⟨fun x hx => (hi.1 x).mpr fun j => hx _ (fun y hy => (hi.1 y).mp hy j),hi.2⟩

lemma up_lang [IsAlgClosed K] (D : Subgroup (MatGroup n (Ultra U K)))
    (hi : Irr (D : Set (MatGroup n (Ultra U K)))) (hc : ZClosed D)
    (s : I → K →+* K) (hq : ∀ i, ∃ q : ℕ, 1 < q ∧ ∀ a, s i a = a ^ q)
    (hs : ∀ x ∈ D, map (sigmaUp U s) x ∈ D) (z) (hz : z ∈ D) :
    ∃ x ∈ D, x⁻¹ * map (sigmaUp U s) x = z := by
  obtain ⟨d,hd,hc'⟩ := spread_group U D hc s hs
  obtain ⟨Z,rfl⟩ := gl_surj U z
  have hex : ∀ᶠ i in (U : Filter I), ∃ x ∈ d i, x⁻¹ * map (s i) x = Z i := by
    filter_upwards [hc',up_component U D hi hc d hd Z hz] with i h hZ
    obtain ⟨q,hq,e⟩ := hq i
    exact lang_surj (s i) q hq e _ h.1 h.2 _ hZ
  obtain ⟨x,hx⟩ := some_seq U hex
  refine ⟨_,(hd x).mpr (hx.mono fun i h => h.1),?_⟩
  rw [up_sigma,← map_inv,← map_mul,gl_eq]
  exact hx.mono fun i h => h.2

end
end InnerFormsIntegral100
end



open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100 Field
open IntermediateField Filter
open Matrix.GeneralLinearGroup
noncomputable section
namespace InnerFormsIntegral100
variable {F K L : Type} [Field F] [Field K] [Field L] {n : ℕ}
open MvPolynomial hiding map
variable {H : GroupModel F n} {u : MatGroup n (AlgebraicClosure F)}

def shift (l r : MatGroup n K) : Reg n K ≃ₐ[K] Reg n K where
  __ := changeVars l r
  invFun := changeVars l⁻¹ r⁻¹
  left_inv p := by simpa only [inv_inv] using! change_cancel l⁻¹ r⁻¹ p
  right_inv p := change_cancel l r p
  commutes' _ := eval₂Hom_C _ _ _

def van (T : Set (MatGroup n K)) := zeros (entriesInv '' T)

lemma mem_van {T : Set (MatGroup n K)} {p : Reg n K} :
    p ∈ van T ↔ ∀ x ∈ T, eval (entriesInv x) p = 0 := by
  simp only [van,zeros_mem,Set.forall_mem_image]

lemma shift_ideal (S T : Set (MatGroup n K)) (l r : MatGroup n K)
    (e : ∀ x, x ∈ T ↔ l*x*r ∈ S) :
    van T = Ideal.map (shift l r : Reg n K →ₐ[K] Reg n K) (van S) := by
  have he (p) : shift l r p ∈ van T ↔ p ∈ van S := by
    rw [mem_van,mem_van]
    simp only [show ∀ p, shift l r p = changeVars l r p from fun _ => rfl,change_ev,e]
    constructor
    · intro h x hx
      have hh := h (l⁻¹*x*r⁻¹)
      rw [← mul_assoc,mul_inv_cancel_left,inv_mul_cancel_right] at hh
      exact hh hx
    exact fun h _ => h _
  ext p
  rw [Ideal.mem_map_iff_of_surjective (shift l r).toAlgHom (shift l r).surjective]
  constructor
  · intro h
    exact ⟨_,(he _).mp (by rwa [AlgEquiv.apply_symm_apply]),(shift l r).apply_symm_apply p⟩
  rintro ⟨a,ha,rfl⟩
  exact (he _).mpr ha

lemma generic_smooth (K R : Type) [Field K] [PerfectField K] [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra.FinitePresentation K R] :
    ∃ f : R, f ≠ 0 ∧ Algebra.Smooth K (Localization.Away f) := by
  have h : Algebra.IsSmoothAt K (⊥ : Ideal R) := by
    have : Algebra.EssFiniteType R (FractionRing R) :=
      Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors R)
    have := Algebra.EssFiniteType.comp K R (FractionRing R)
    have h : IsLocalization (⊥ : Ideal R).primeCompl (FractionRing R) := by
      rw [Ideal.primeCompl_bot]
      infer_instance
    exact Algebra.FormallySmooth.of_equiv
      ((IsLocalization.algEquiv (⊥ : Ideal R).primeCompl (FractionRing R)
        (Localization.AtPrime (⊥ : Ideal R))).restrictScalars K)
  exact Algebra.IsSmoothAt.exists_notMem_smooth K ⊥

lemma smooth_geom [IsAlgClosed K] (D : Subgroup (MatGroup n K))
    (hi : Irr (D : Set (MatGroup n K))) (hc : ZClosed D) :
    Algebra.Smooth K (Reg n K ⧸ van (D : Set (MatGroup n K))) := by
  let T := (D : Set (MatGroup n K))
  let P := van T
  have : P.IsPrime := irr_prime hi D.one_mem
  let R := Reg n K ⧸ P
  let π := Ideal.Quotient.mk P
  have hf : Algebra.FinitePresentation K R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f,h,hs⟩ := generic_smooth K R
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective f
  have hy : ∃ y ∈ D, eval (entriesInv y) p ≠ 0 := by
    by_contra! hh
    exact h (Ideal.Quotient.eq_zero_iff_mem.mpr (mem_van.mpr hh))
  obtain ⟨y,hy,hp⟩ := hy
  refine ⟨?_,hf⟩
  change Algebra.FormallySmooth K R
  rw [← Algebra.smoothLocus_eq_univ_iff,Set.eq_univ_iff_forall]
  intro m
  obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal _ m.isPrime.ne_top
  have hN := Ideal.comap_isMaximal_of_surjective (K := M) π Ideal.Quotient.mk_surjective
  obtain ⟨t,ht⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hN
  have he (q) : π q ∈ M ↔ eval t q = 0 := by
    change q ∈ Ideal.comap π M ↔ _
    rw [ht,mem_vanishingIdeal_singleton_iff,aeval_eq_eval]
  have hv (q) (hq : ∀ x ∈ D, eval (entriesInv x) q = 0) : eval t q = 0 := by
    rw [← he,show π q = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (mem_van.mpr hq)]
    exact M.zero_mem
  obtain ⟨x,rfl⟩ := recover_entries t fun q hq => hv q fun x _ => hq x
  have hx := hc x hv
  let l := y*x⁻¹
  have hl := D.mul_mem hy (D.inv_mem hx)
  have heq := shift_ideal T T l 1 (by
    intro z
    rw [mul_one]
    exact (Subgroup.mul_mem_cancel_left D hl).symm)
  let e : R ≃ₐ[K] R := Ideal.quotientEquivAlg P P (shift l 1) heq
  have hn : e (π p) ∉ M := by
    change π (changeVars l 1 p) ∉ M
    rwa [he,change_ev,mul_one,show l * x = y from inv_mul_cancel_right y x]
  have ha : Algebra.Smooth K (Localization.Away (e (π p))) :=
    Algebra.Smooth.of_equiv (IsLocalization.algEquivOfAlgEquiv (Localization.Away (π p))
      (Localization.Away (e (π p))) e (Submonoid.map_powers e (π p)))
  exact Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr ha
    ((PrimeSpectrum.mem_basicOpen _ _).mpr (fun h => hn (hm h)))

def cos (H : GroupModel F n) (u : MatGroup n (AlgebraicClosure F)) := {x | x*u ∈ H.geom}

lemma cos_stable (hn : ∀ g, u⁻¹ * galMatrix g u ∈ H.geom)
    (g : Gal(AlgebraicClosure F/F)) (x) (hx : x ∈ cos H u) :
    map g.toRingEquiv.toRingHom x ∈ cos H u := by
  let t := galMatrix (n := n) (F := F) g
  have h : t (x*u) ∈ H.geom := (modelBaseChange H g.toAlgHom _).mpr hx
  have hm : u⁻¹ * t u ∈ H.geom := hn g
  change t x * u ∈ H.geom
  convert H.geom.mul_mem h (H.geom.inv_mem hm) using 1
  rw [map_mul]
  group

lemma cos_span (hs : SepEntries u) (hn : ∀ g, u⁻¹ * galMatrix g u ∈ H.geom) :
    Ideal.span (MvPolynomial.map (base F) '' H.equations) ≤
      Ideal.comap (changeVars 1 u) (extIdeal (cos H u)) := by
  let A := AlgebraicClosure F
  let s := Set.range (fun t : Fin n × Fin n => u.val t.1 t.2)
  let E := IntermediateField.adjoin F s
  have : Finite s := Set.finite_range _
  have : FiniteDimensional F E := finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : Algebra.IsSeparable F E := by
    apply (le_separableClosure_iff F A E).mp
    apply adjoin_le_iff.mpr
    rintro _ ⟨t,rfl⟩
    exact mem_separableClosure_iff.mpr (hs _ _)
  obtain ⟨v,hv⟩ := lift_matrix E.val.toRingHom u (fun i j =>
    ⟨⟨_,subset_adjoin F s (show u.val i j ∈ s from ⟨(i,j),rfl⟩)⟩,rfl⟩)
  apply Ideal.span_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  let q := changeVars 1 v (MvPolynomial.map (algebraMap F E) p)
  have hq : MvPolynomial.map E.val.toRingHom q = changeVars 1 u (MvPolynomial.map (base F) p) := by
    unfold q
    rw [change_map, map_one, hv, MvPolynomial.map_map]
    rfl
  rw [SetLike.mem_coe, Ideal.mem_comap, ← hq]
  apply poly_descent _ (cos_stable hn)
  intro x hx
  rw [hq,change_ev,one_mul,← eval₂_eq_eval_map]
  exact (H.cut _ _).mp hx p hp

lemma cos_ideal (hs : SepEntries u) (hn : ∀ g, u⁻¹ * galMatrix g u ∈ H.geom) :
    van (cos H u) = extIdeal (cos H u) := by
  apply le_antisymm
  · intro p hp
    have h : changeVars 1 u⁻¹ p ∈ Ideal.span (MvPolynomial.map (base F) '' H.equations) := by
      apply H.geometricIdeal
      intro y hy
      rw [change_ev,one_mul]
      apply mem_van.mp hp
      change y*u⁻¹*u ∈ H.geom
      rwa [inv_mul_cancel_right]
    have hh := Ideal.mem_comap.mp (cos_span hs hn h)
    have e := change_cancel 1 u p
    rw [inv_one] at e
    rwa [e] at hh
  apply Ideal.span_le.mpr
  rintro _ ⟨q,hq,rfl⟩
  exact mem_van.mpr hq

lemma smooth_descend {ι : Type} [Algebra F K] (s : Set (MvPolynomial ι F))
    [Algebra.Smooth K (MvPolynomial ι K ⧸ Ideal.span (MvPolynomial.map (algebraMap F K) '' s))] :
    Algebra.Smooth F (MvPolynomial ι F ⧸ Ideal.span s) := by
  let e := Algebra.TensorProduct.tensorQuotientEquiv (R := F) K (MvPolynomial ι F) K (Ideal.span s)
  let h := algebraTensorAlgEquiv (σ := ι) F K
  have eq : Ideal.span (MvPolynomial.map (algebraMap F K) '' s) =
      Ideal.map h.toAlgHom (Ideal.map Algebra.TensorProduct.includeRight (Ideal.span s)) := by
    rw [Ideal.map_span,Ideal.map_span, Set.image_image]
    congr 2
    funext p
    change _ = algebraTensorAlgEquiv F K (TensorProduct.tmul F 1 p)
    rw [algebraTensorAlgEquiv_tmul,one_smul]
  have := Algebra.Smooth.of_equiv (e.trans (Ideal.quotientEquivAlg _ _ h eq)).symm
  exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K

lemma cos_smooth (hi : ZIrreducible H.geom) (hs : SepEntries u)
    (hn : ∀ g, u⁻¹ * galMatrix g u ∈ H.geom) :
    Algebra.Smooth F (Reg n F ⧸ Ideal.span (eqns (cos H u))) := by
  have h := smooth_geom H.geom hi (modelClosed H)
  have e := shift_ideal (H.geom : Set (MatGroup n (AlgebraicClosure F))) (cos H u)
    1 u (fun x => by rw [one_mul]; rfl)
  rw [cos_ideal hs hn] at e
  have : Algebra.Smooth (AlgebraicClosure F) (Reg n (AlgebraicClosure F) ⧸
      Ideal.span (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) '' eqns (cos H u))) :=
    Algebra.Smooth.of_equiv (Ideal.quotientEquivAlg _ _ (shift 1 u) e)
  exact smooth_descend (K := AlgebraicClosure F) _

lemma cos_cut [Algebra F L] (hs : SepEntries u) (hn : ∀ g, u⁻¹ * galMatrix g u ∈ H.geom)
    (i : AlgebraicClosure F →ₐ[F] L) (x : MatGroup n L) :
    (∀ p ∈ eqns (cos H u), eval₂ (algebraMap F L) (entriesInv x) p = 0) ↔
      x * map i.toRingHom u ∈ H.points L := by
  let y := x * map i.toRingHom u
  let ev (z : MatGroup n L) := eval₂Hom i.toRingHom (entriesInv z)
  constructor
  · intro hx
    have hi : extIdeal (cos H u) ≤ RingHom.ker (ev x) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨p,hp,rfl⟩
      exact (base_eq i x p).trans (hx p hp)
    rw [H.cut]
    intro p hp
    have h := hi (Ideal.mem_comap.mp (cos_span hs hn (Ideal.subset_span
      (Set.mem_image_of_mem _ hp))))
    rw [RingHom.mem_ker] at h
    unfold ev at h
    rw [change_points,map_one,one_mul,base_eq] at h
    exact h
  · intro hy p hp
    have hi : Ideal.span (MvPolynomial.map (base F) '' H.equations) ≤ RingHom.ker (ev y) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨q,hq,rfl⟩
      exact (base_eq i y q).trans ((H.cut _ _).mp hy q hq)
    have h : changeVars 1 u⁻¹ (MvPolynomial.map (base F) p) ∈ RingHom.ker (ev y) := by
      apply hi
      apply H.geometricIdeal
      intro z hz
      rw [change_ev,one_mul]
      apply hp
      change z*u⁻¹*u ∈ H.geom
      rwa [inv_mul_cancel_right]
    rw [RingHom.mem_ker] at h
    unfold ev y at h
    rw [change_points,map_one,one_mul,map_inv,mul_inv_cancel_right,base_eq] at h
    exact h

lemma specialize (K R : Type) [Field K] [IsAlgClosed K] [CommRing R] [Nontrivial R]
    [Algebra K R] [Algebra.FiniteType K R] : Nonempty (R →ₐ[K] K) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  exact ⟨(IsAlgClosed.lift : (R ⧸ m) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m)⟩

set_option maxHeartbeats 600000 in
lemma spec_poly [Algebra F K] [IsAlgClosed K] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (H : GroupModel F n) (p : Reg n L)
    (x : MatGroup n L) (hx : x ∈ H.points L) (hp : eval (entriesInv x) p ≠ 0) :
    ∃ q : Reg n K, (∃ y ∈ H.points K, eval (entriesInv y) q ≠ 0) ∧
      ∀ y : MatGroup n K, eval (entriesInv (map (algebraMap K L) y)) p = 0 →
        eval (entriesInv y) q = 0 := by
  classical
  let S := insert (eval (entriesInv x) p)⁻¹ ((p.coeffs : Set L) ∪ Set.range (entriesInv x))
  let R := Algebra.adjoin K S
  have : Algebra.FiniteType K R := Algebra.FiniteType.adjoin_of_finite
    ((p.coeffs.finite_toSet.union (Set.finite_range _)).insert _)
  let j := R.val.toRingHom
  obtain ⟨r,hr⟩ : p ∈ Set.range (MvPolynomial.map j) :=
    mem_range_map_iff_coeffs_subset.mpr fun c hc =>
      ⟨⟨c,Algebra.subset_adjoin (show c ∈ S from Or.inr (Or.inl hc))⟩,rfl⟩
  let X : Matrix.GeneralLinearGroup (Fin n) R :=
    { val := Matrix.of fun i l => ⟨x.val i l,Algebra.subset_adjoin (show x.val i l ∈ S from
          Or.inr (Or.inr ⟨(true,i,l),rfl⟩))⟩
      inv := Matrix.of fun i l => ⟨(x⁻¹).val i l,Algebra.subset_adjoin (show (x⁻¹).val i l ∈ S from
          Or.inr (Or.inr ⟨(false,i,l),rfl⟩))⟩
      val_inv := by
        apply Matrix.ext
        intro i l
        apply Subtype.ext
        change j _ = j _
        rw [show j ((1 : Matrix (Fin n) (Fin n) R) i l) = (1 : Matrix (Fin n) (Fin n) L) i l from
          congrArg (fun m : Matrix (Fin n) (Fin n) L => m i l) (map_one (j.mapMatrix (m := Fin n)))]
        simp only [Matrix.mul_apply,map_sum,map_mul]
        exact congrArg (fun M : Matrix (Fin n) (Fin n) L => M i l) (Units.mul_inv x)
      inv_val := by
        apply Matrix.ext
        intro i l
        apply Subtype.ext
        change j _ = j _
        rw [show j ((1 : Matrix (Fin n) (Fin n) R) i l) = (1 : Matrix (Fin n) (Fin n) L) i l from
          congrArg (fun m : Matrix (Fin n) (Fin n) L => m i l) (map_one (j.mapMatrix (m := Fin n)))]
        simp only [Matrix.mul_apply,map_sum,map_mul]
        exact congrArg (fun M : Matrix (Fin n) (Fin n) L => M i l) (Units.inv_mul x) }
  obtain ⟨a⟩ := specialize K R
  let t (i : MatrixSlot n) := if i.1 then X.val i.2.1 i.2.2 else (X⁻¹).val i.2.1 i.2.2
  let y := map a.toRingHom X
  have ht : ⇑j ∘ t = entriesInv x := by
    funext i
    rcases i with ⟨b,i,l⟩
    cases b <;> rfl
  have hy : entriesInv y = ⇑a.toRingHom ∘ t := by
    funext i
    unfold entriesInv y
    rw [← map_inv]
    rcases i with ⟨b,i,l⟩
    cases b <;> rfl
  have ez (z : R) (h : j z = 0) : a.toRingHom z = 0 := by
    rw [show z = 0 from Subtype.ext h,map_zero]
  refine ⟨MvPolynomial.map a.toRingHom r,⟨y,?_,?_⟩,?_⟩
  · rw [H.cut]
    intro f hf
    let c := (algebraMap K R).comp (algebraMap F K)
    have h : j.comp c = algebraMap F L := (IsScalarTower.algebraMap_eq F K L).symm
    rw [hy,← show a.toRingHom.comp c = algebraMap F K from
      RingHom.ext fun z => a.commutes _, ← eval₂_comp_left]
    apply ez
    rw [eval₂_comp_left,ht,h]
    exact (H.cut _ _).mp hx f hf
  · rw [hy,eval_map,← eval₂_comp]
    have h : j (eval t r) = eval (entriesInv x) p := by
      rw [eval₂_comp,ht,← hr,eval_map]
    let v : R := ⟨_,Algebra.subset_adjoin (show _ ∈ S from Set.mem_insert _ _)⟩
    have e : eval t r * v = 1 := by
      apply Subtype.ext
      change j (eval t r * v) = j 1
      rw [map_mul,h,map_one]
      exact mul_inv_cancel₀ hp
    exact ((isUnit_iff_exists_inv.mpr ⟨v,e⟩).map a.toRingHom).ne_zero
  intro z h
  let w := ⇑(algebraMap K R) ∘ entriesInv z
  have he : entriesInv (map (algebraMap K L) z) = ⇑j ∘ w := by
    funext i
    unfold entriesInv
    rw [← map_inv]
    rcases i with ⟨b,i,l⟩
    cases b <;> rfl
  have hw : a.toRingHom ∘ w = entriesInv z := funext fun i => a.commutes _
  rw [← hr,eval_map,he,← eval₂_comp] at h
  rw [eval_map,← hw,← eval₂_comp]
  exact ez _ h

lemma irr_ext [Algebra F L] [IsAlgClosed L] (H : GroupModel F n) (hi : ZIrreducible H.geom) :
    Irr (H.points L : Set (MatGroup n L)) := by
  let i : AlgebraicClosure F →ₐ[F] L := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure F) L := i.toRingHom.toAlgebra
  let : IsScalarTower F (AlgebraicClosure F) L :=
    IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  rintro p q ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
  obtain ⟨r,hr,hr'⟩ := spec_poly (K := AlgebraicClosure F) H p x hx hp
  obtain ⟨s,hs,hs'⟩ := spec_poly (K := AlgebraicClosure F) H q y hy hq
  obtain ⟨z,hz,h1,h2⟩ := hi r s hr hs
  exact ⟨_,(modelBaseChange H i z).mpr hz,mt (hr' z) h1,mt (hs' z) h2⟩

lemma lang_point {I : Type} [IsAlgClosed K] (U : Ultrafilter I) [Algebra F (Ultra U K)]
    (s : I → K →+* K) (hq : ∀ i, ∃ q : ℕ, 1 < q ∧ ∀ a, s i a = a ^ q)
    (hf : ∀ a : F, sigmaUp U s (algebraMap F (Ultra U K) a) = algebraMap F (Ultra U K) a)
    (hi : ZIrreducible H.geom) (hs : SepEntries u)
    (hn : ∀ g, u⁻¹ * galMatrix g u ∈ H.geom) :
    ∃ x : MatGroup n (Ultra U K), (∀ j, sigmaUp U s (entriesInv x j) = entriesInv x j) ∧
      ∀ p ∈ eqns (cos H u), eval₂ (algebraMap F (Ultra U K)) (entriesInv x) p = 0 := by
  let L := Ultra U K
  have : IsAlgClosed L := uclosed U
  let e : L →ₐ[F] L := { sigmaUp U s with commutes' := hf }
  let i : AlgebraicClosure F →ₐ[F] L := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure F) L := i.toRingHom.toAlgebra
  let : IsScalarTower F (AlgebraicClosure F) L :=
    IsScalarTower.of_algebraMap_eq fun t => (i.commutes t).symm
  let g := e.restrictNormal (AlgebraicClosure F)
  let a : Gal(AlgebraicClosure F/F) :=
    AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g)
  let y := map i.toRingHom u
  have he : map (sigmaUp U s) y = map i.toRingHom (galMatrix (F := F) a u) :=
    Units.ext (Matrix.ext fun j l =>
      (e.restrictNormal_commutes (AlgebraicClosure F) (u.val j l)).symm)
  have hz : y⁻¹ * map (sigmaUp U s) y ∈ H.points L := by
    rw [he,show y = map i.toRingHom u from rfl,← map_inv,← map_mul]
    exact (modelBaseChange H i _).mpr (hn a)
  obtain ⟨x,hx,heq⟩ := up_lang U (H.points L) (irr_ext H hi) (modelClosed H) s hq
    (fun z h => (modelBaseChange H e z).mpr h) _ hz
  have hfix : map (sigmaUp U s) (x*y⁻¹) = x*y⁻¹ := by
    rw [map_mul,map_inv,inv_mul_eq_iff_eq_mul.mp heq]
    group
  refine ⟨x*y⁻¹,?_,(cos_cut hs hn i _).mpr ?_⟩
  · rintro ⟨b,j,l⟩
    cases b
    · have h := congrArg (fun z : MatGroup n L => (z⁻¹).val j l) hfix
      rw [← map_inv] at h
      exact h
    · exact congrArg (fun z : MatGroup n L => z.val j l) hfix
  change x*y⁻¹*y ∈ H.points L
  rwa [inv_mul_cancel_right]

lemma good_of_solution (hs : SepEntries u) (hn : ∀ g, u⁻¹ * galMatrix g u ∈ H.geom)
    (v : Places F) (t : MatrixSlot n → LocalField v) (ht : ∀ i, t i ∈ LocalIntegers v)
    (he : ∀ p ∈ eqns (cos H u), eval₂ (embedLocal v) t p = 0) : Good H u v := by
  let K := LocalField v
  let : Algebra F K := (embedLocal v).toAlgebra
  have h (b : Bool) : block t b * block t (!b) = 1 := by
    ext i j
    let p : Reg n F := (∑ k, X (b,i,k) * X (!b,k,j)) -
      C ((1 : Matrix (Fin n) (Fin n) F) i j)
    have e (L : Type) [Field L] (f : F →+* L) (y : MatrixSlot n → L) :
        eval₂ f y p = 0 ↔ (block y b * block y (!b)) i j =
          (1 : Matrix (Fin n) (Fin n) L) i j := by
      rw [eval₂_eq_eval_map]
      simp [p,sub_eq_zero,block,Matrix.mul_apply,Matrix.one_apply]
    apply (e K (embedLocal v) t).mp
    apply he
    intro x _
    rw [← eval₂_eq_eval_map]
    apply (e _ _ _).mpr
    cases b
    · exact congrArg (fun m : Matrix (Fin n) (Fin n) (AlgebraicClosure F) => m i j) (Units.inv_mul x)
    · exact congrArg (fun m : Matrix (Fin n) (Fin n) (AlgebraicClosure F) => m i j) (Units.mul_inv x)
  let b : MatGroup n K := ⟨block t true,block t false,h true,h false⟩
  have hb : entriesInv b = t := by
    funext q
    rcases q with ⟨c,i,j⟩
    cases c <;> rfl
  let i : AlgebraicClosure F →ₐ[F] AlgebraicClosure K := IsAlgClosed.lift
  let j := IsScalarTower.toAlgHom F K (AlgebraicClosure K)
  refine ⟨b,⟨fun r l => ht (true,r,l),fun r l => ht (false,r,l)⟩,i,?_⟩
  apply (cos_cut hs hn i (map j.toRingHom b)).mp
  intro p hp
  have h' := congrArg j.toRingHom (he p hp)
  rw [eval₂_comp_left,map_zero] at h'
  have eq : entriesInv (map j.toRingHom b) = j.toRingHom ∘ t := by
    rw [← hb]
    funext a
    unfold entriesInv
    rw [← map_inv,Function.comp_apply]
    split <;> rfl
  rw [eq,← show j.toRingHom.comp (embedLocal v) = algebraMap F (AlgebraicClosure K)
    from RingHom.ext fun a => j.commutes a]
  exact h'


end InnerFormsIntegral100
end


open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100 Field
open IntermediateField Filter
open Matrix.GeneralLinearGroup
noncomputable section
namespace InnerFormsIntegral100
variable {F K L : Type} [Field F] [Field K] [Field L] {n : ℕ}
open MvPolynomial hiding map
variable {H : GroupModel F n} {u : MatGroup n (AlgebraicClosure F)}

open UniformSpace
open scoped Valued
lemma integral_comp {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] [Valued L Γ]
    [hd : IsDiscreteValuationRing 𝒪[L]] [hf : Finite 𝓀[L]] :
    IsCompact ((Valued.v (R := Completion L)).valuationSubring : Set (Completion L)) := by
  have : IsDiscreteValuationRing (Valued.v (R := L)).valuationSubring := hd
  have : (Valued.v (R := L)).IsRankOneDiscrete :=
    (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := L))).isRankOneDiscrete_iff.mpr
      (ValuationSubring.isRankOneDiscrete_valuation _)
  let : (Valued.v (R := L)).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (e := 2) (by norm_num)
  have ht : TotallyBounded (Set.univ (α := 𝒪[L])) :=
    Valued.integer.totallyBounded_iff_finite_residueField.mpr hf
  let j : 𝒪[L] → Completion L := fun x => ((x : L) : Completion L)
  have hj : UniformContinuous j :=
    (Completion.uniformContinuous_coe L).comp uniformContinuous_subtype_val
  refine isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(ht.image hj).closure.subset ?_, (Valued.isClosed_valuationSubring (Completion L)).isComplete⟩
  intro x hx
  apply mem_closure_iff.mpr
  intro U hU hxU
  obtain ⟨y,hyU,hy⟩ := Completion.denseRange_coe.exists_mem_open
    (hU.inter (Valued.isOpen_valuationSubring (Completion L))) ⟨x,hxU,hx⟩
  have hyo : y ∈ 𝒪[L] := by
    change Valued.v (y : Completion L) ≤ 1 at hy
    rw [Valued.valuedCompletion_apply] at hy
    exact hy
  exact ⟨(y : Completion L),hyU,⟨⟨y,hyo⟩,Set.mem_univ _,rfl⟩⟩

def integer_equiv (A : ValuationSubring F) : 𝒪[WithVal A.valuation] ≃+* A where
  toFun x := ⟨WithVal.equiv A.valuation x.val, A.mem_of_valuation_le_one _ x.property⟩
  invFun x := ⟨WithVal.toVal A.valuation x.val, A.valuation_le_one x⟩
  left_inv x := Subtype.ext ((WithVal.equiv A.valuation).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((WithVal.equiv A.valuation).apply_symm_apply x.val)
  map_mul' x y := Subtype.ext ((WithVal.equiv A.valuation).map_mul x.val y.val)
  map_add' x y := Subtype.ext ((WithVal.equiv A.valuation).map_add x.val y.val)

lemma integers_compact (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] (v : Places F) :
    IsCompact (LocalIntegers v : Set (LocalField v)) := by
  let : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsDiscreteValuationRing v.val := v.property
  let w := asCurvePlace k v.val
  obtain ⟨_,htr,hfd,hsep⟩ := coordinateFromLocalParameter w
  have := AlgebraicCurve.isCurveOver_of_transcendental htr hfd hsep
  have : Module.Finite k w.ResidueField := AlgebraicCurve.IsCurveOver.finite_residueField w
  have : Finite (IsLocalRing.ResidueField v.val) :=
    show Finite w.ResidueField from Module.finite_of_finite k
  let e := integer_equiv v.val
  have : IsDiscreteValuationRing 𝒪[WithVal v.val.valuation] :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
  have : Finite 𝓀[WithVal v.val.valuation] :=
    Finite.of_injective _ (IsLocalRing.ResidueField.mapEquiv e).injective
  exact integral_comp (L := WithVal v.val.valuation)

abbrev V (v : Places F) := (Valued.v (R := LocalField v)).restrict
abbrev O (v : Places F) := (Valued.v (R := LocalField v)).integer
abbrev κ (v : Places F) := IsLocalRing.ResidueField (O v)

lemma red_zero (v : Places F) (x : O v) :
    IsLocalRing.residue (O v) x = 0 ↔ V v x.val < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff,Valuation.restrict_lt_one_iff]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

set_option synthInstance.maxHeartbeats 80000 in
lemma finite_κ (v : Places F) (hc : IsCompact (LocalIntegers v : Set (LocalField v))) :
    Finite (κ v) := by
  let B (x : O v) := {y : O v | V v (y.val - x.val) < 1}
  have hb (x) : IsOpen (B x) :=
    (Valued.isOpen_ball (LocalField v) 1).preimage (continuous_subtype_val.sub continuous_const)
  have hc' : CompactSpace (O v) := isCompact_iff_compactSpace.mp hc
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover B hb (by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,by simp [B]⟩)
  have hf : Function.Surjective (fun i : s => IsLocalRing.residue (O v) i.val) := by
    intro z
    obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨x,hx,he⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    refine ⟨⟨x,hx⟩,Eq.symm (sub_eq_zero.mp ?_)⟩
    rw [← map_sub (IsLocalRing.residue (O v)) y x,red_zero]
    exact he
  exact Finite.of_surjective _ hf

lemma fixed_finite [Fintype K] (f : K →+* L) (x : L) (hx : x ^ Fintype.card K = x) :
    ∃ a, f a = x := by
  have h : (Polynomial.X ^ Fintype.card K - Polynomial.X : Polynomial K).Splits := by
    rw [Polynomial.splits_iff_card_roots, Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card,
      FiniteField.roots_X_pow_card_sub_X K, ← Finset.card_def,Finset.card_univ]
  exact h.mem_range_of_isRoot (Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card)
    (i := f) (x := x) (by simp [Polynomial.IsRoot,hx])

lemma residual_data (K : Type) [Field K] [IsAlgClosed K] (k : Type) [Field k] [Finite k]
    (j : k →+* K) (v : Places F) (e : k →+* LocalField v)
    (hc : IsCompact (LocalIntegers v : Set (LocalField v))) :
    ∃ (r : O v →+* K) (s : K →+* K),
      (∀ x, r x = 0 ↔ V v x.val < 1) ∧
      (∃ q : ℕ, 1 < q ∧ ∀ x, s x = x ^ q) ∧ ∀ x, s x = x ↔ ∃ a, r a = x := by
  classical
  have := finite_κ v hc
  let _ := Fintype.ofFinite (κ v)
  let : Algebra k K := j.toAlgebra
  let c : k →+* O v := e.codRestrict (O v) (finiteConstants (LocalIntegers v) e)
  let : Algebra k (κ v) := ((IsLocalRing.residue (O v)).comp c).toAlgebra
  have : Module.Finite k (κ v) := Module.Finite.of_finite
  let i := (IsAlgClosed.lift : κ v →ₐ[k] K).toRingHom
  let : Algebra (κ v) K := i.toAlgebra
  let s := (FiniteField.frobeniusAlgHom (κ v) K).toRingHom
  refine ⟨i.comp (IsLocalRing.residue _), s, fun x => ?_, ⟨_,Fintype.one_lt_card
    (α := κ v),fun _ => rfl⟩,fun x => ?_⟩
  · rw [RingHom.comp_apply,map_eq_zero_iff _ i.injective,red_zero]
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := fixed_finite i x h
    obtain ⟨b,rfl⟩ := IsLocalRing.residue_surjective a
    exact ⟨b,rfl⟩
  rintro ⟨a,rfl⟩
  exact (FiniteField.frobeniusAlgHom (κ v) K).commutes _


end InnerFormsIntegral100
end


open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100 Field
open GroupModel Matrix.GeneralLinearGroup Filter
noncomputable section
namespace LocalCorrection
variable {F : Type} [Field F] {n : ℕ} {H J : GroupModel F n}

open MvPolynomial hiding map
variable {ι : Type}

lemma correction (I : Ideal (MvPolynomial ι F))
    [Algebra.FormallySmooth F (MvPolynomial ι F ⧸ I)] :
    ∃ t : ι → MvPolynomial ι F, ∀ p ∈ I, aeval t p ∈ I * I := by
  let Q := Ideal.Quotient.mkₐ F I
  let R := Ideal.Quotient.mkₐ F (I * I)
  let h : I * I ≤ I := Ideal.mul_le_right
  let f := Ideal.Quotient.factorₐ F h
  have hf : Function.Surjective f := Ideal.Quotient.factor_surjective h
  have hn : IsNilpotent (RingHom.ker f) := by
    refine ⟨2,(pow_two (RingHom.ker f)).trans ?_⟩
    apply eq_bot_iff.mpr
    apply Ideal.mul_le.mpr
    intro x hx y hy
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective F (I * I) x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective F (I * I) y
    change Ideal.Quotient.mk I a = 0 at hx
    change Ideal.Quotient.mk I b = 0 at hy
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp hx)
        (Ideal.Quotient.eq_zero_iff_mem.mp hy))
  let e := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id F _) f hf hn
  choose t ht using fun i : ι => Ideal.Quotient.mkₐ_surjective F (I * I) (e (Q (X i)))
  have he : R.comp (aeval t) = e.comp Q := by
    ext i
    rw [AlgHom.comp_apply,aeval_X]
    exact ht i
  refine ⟨t,fun p hp => ?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change R.comp (aeval t) p = 0
  rw [he,AlgHom.comp_apply,show Q p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]

abbrev Plc (F : Type) [Field F] := ResearchSupport.Defs.Ramanujan.Place F
abbrev valAt (v : Plc F) := (Valued.v (R := LocalField v)).restrict
abbrev ev (v : Plc F) (x : ι → LocalIntegers v) :=
  eval₂Hom (embedLocal v) (fun i => (x i).val)
def err (s : Finset (MvPolynomial ι F)) (v : Plc F) (x : ι → LocalIntegers v) :=
  s.sup fun p => valAt v (ev v x p)

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

include k in
lemma bounded (p : MvPolynomial ι F) :
    ∀ᶠ v : Plc F in cofinite, ∀ x : ι → LocalIntegers v,
      valAt v (ev v x p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    filter_upwards [integralAlmostEverywhere k c] with v hv x
    rw [ev,eval₂Hom_C]
    exact (Valuation.restrict_le_one_iff _).mpr hv
  | add p q hp hq =>
    filter_upwards [hp,hq] with v h h' x
    rw [map_add]
    exact ((valAt v).map_add _ _).trans (max_le (h x) (h' x))
  | mul_X p i hp =>
    filter_upwards [hp] with v h x
    rw [map_mul,map_mul]
    apply (mul_le_of_le_one_right zero_le _).trans (h x)
    rw [ev,eval₂Hom_X']
    exact (Valuation.restrict_le_one_iff _).mpr (x i).property

include k in
lemma boundIdeal (s : Finset (MvPolynomial ι F)) (p : MvPolynomial ι F)
    (hp : p ∈ Ideal.span (s : Set (MvPolynomial ι F))) :
    ∀ᶠ v : Plc F in cofinite, ∀ x : ι → LocalIntegers v,
      valAt v (ev v x p) ≤ err s v x := by
  induction hp using Submodule.span_induction with
  | mem p hp => exact Eventually.of_forall fun v x => Finset.le_sup (f := fun q =>
      valAt v (ev v x q)) hp
  | zero => exact Eventually.of_forall fun v x => by rw [map_zero,map_zero]; exact zero_le
  | add p q _ _ hp hq =>
    filter_upwards [hp,hq] with v h h' x
    rw [map_add]
    exact ((valAt v).map_add _ _).trans (max_le (h x) (h' x))
  | smul p q _ hq =>
    filter_upwards [bounded k p,hq] with v h h' x
    rw [smul_eq_mul,map_mul,map_mul]
    exact (mul_le_of_le_one_left zero_le (h x)).trans (h' x)

include k in
lemma boundSquare (s : Finset (MvPolynomial ι F)) (p : MvPolynomial ι F)
    (hp : p ∈ Ideal.span (s : Set (MvPolynomial ι F)) * Ideal.span (s : Set (MvPolynomial ι F))) :
    ∀ᶠ v : Plc F in cofinite, ∀ x : ι → LocalIntegers v,
      valAt v (ev v x p) ≤ err s v x * err s v x := by
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro p hp q hq
    filter_upwards [boundIdeal k s p hp,boundIdeal k s q hq] with v h h' x
    rw [map_mul,map_mul]
    exact mul_le_mul (h x) (h' x) zero_le zero_le
  · intro p q hp hq
    filter_upwards [hp,hq] with v h h' x
    rw [map_add]
    exact ((valAt v).map_add _ _).trans (max_le (h x) (h' x))

lemma ev_cont (p : MvPolynomial ι F) (v : Plc F) :
    Continuous (fun x : ι → LocalIntegers v => ev v x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [ev,eval₂Hom_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul]
    apply hp.mul
    simp only [ev,eval₂Hom_X']
    fun_prop

open WithZeroTopology

include k in
lemma localSolution [Finite ι] (s : Finset (MvPolynomial ι F))
    [Algebra.FormallySmooth F (MvPolynomial ι F ⧸ Ideal.span (s : Set (MvPolynomial ι F)))] :
    ∀ᶠ v : Plc F in cofinite, IsCompact (LocalIntegers v : Set (LocalField v)) →
      (∃ x : ι → LocalIntegers v, ∀ p ∈ s, Valued.v (ev v x p) < 1) →
      ∃ x : ι → LocalIntegers v, ∀ p ∈ s, ev v x p = 0 := by
  obtain ⟨t,ht⟩ := correction (Ideal.span (s : Set (MvPolynomial ι F)))
  have h1 : ∀ᶠ v : Plc F in cofinite, ∀ i x, valAt v (ev v x (t i)) ≤ 1 :=
    eventually_all.mpr fun i => bounded k (t i)
  have h2 : ∀ᶠ v : Plc F in cofinite, ∀ p ∈ s, ∀ x : ι → LocalIntegers v,
      valAt v (ev v x (bind₁ t p)) ≤ err s v x * err s v x :=
    (eventually_all_finite s.finite_toSet).mpr fun p hp =>
      boundSquare k s _ (ht p (Ideal.subset_span hp))
  filter_upwards [h1,h2] with v h h' hc he
  let _ : CompactSpace (LocalIntegers v) := isCompact_iff_compactSpace.mp hc
  obtain ⟨x,hx⟩ := he
  have hlt : err s v x < 1 :=
    (Finset.sup_lt_iff (show (⊥ : _) < _ from zero_lt_one)).mpr fun p hp =>
      (Valuation.restrict_lt_one_iff _).mpr (hx p hp)
  have hct : Continuous (err s v) := Continuous.finset_sup_apply
    (f := fun p x => valAt v (ev v x p))
    fun p _ => Valued.continuous_valuation.comp (ev_cont p v)
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty) hct.continuousOn
  have hy1 := (hy (Set.mem_univ x)).trans_lt hlt
  let z : ι → LocalIntegers v := fun i =>
    ⟨ev v y (t i),(Valuation.restrict_le_one_iff _).mp (h i y)⟩
  have hle : err s v z ≤ err s v y * err s v y := by
    apply Finset.sup_le
    intro p hp
    have h0 := h' p hp y
    rw [ev,eval₂Hom_bind₁] at h0
    exact h0
  have hz : err s v y = 0 := by
    by_contra hn
    exact (not_lt_of_ge ((hy (Set.mem_univ z)).trans hle))
      (mul_lt_of_lt_one_right (pos_of_ne_zero hn) hy1)
  refine ⟨y,fun p hp => ?_⟩
  have hle' : valAt v (ev v y p) ≤ err s v y :=
    Finset.le_sup (f := fun q => valAt v (ev v y q)) hp
  rw [hz] at hle'
  exact by_contra fun hn => ((valAt v).ne_zero_iff.mpr hn) (le_antisymm hle' zero_le)

end LocalCorrection
end


open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100 Field
open IntermediateField Filter Matrix.GeneralLinearGroup
open MvPolynomial hiding map
noncomputable section
namespace InnerFormsIntegral100
variable {F K L : Type} [Field F] [Field K] [Field L] {n : ℕ}
variable {H : GroupModel F n} {u : MatGroup n (AlgebraicClosure F)}
variable (U : Ultrafilter (Places F)) (hU : (U : Filter (Places F)) ≤ cofinite)
    (r : ∀ v : Places F, O v →+* K)

def reduceAt (v : Places F) (x : LocalField v) : K := by
  classical
  exact if h : x ∈ O v then r v ⟨x,h⟩ else 0

lemma redAt (v : Places F) (x : LocalField v) (hx : x ∈ O v) :
    reduceAt r v x = r v ⟨x,hx⟩ := by rw [reduceAt,dite_eq_left hx]

lemma redAdd (v : Places F) {x y : LocalField v} (hx : x ∈ O v) (hy : y ∈ O v) :
    reduceAt r v (x+y) = reduceAt r v x + reduceAt r v y := by
  rw [redAt _ _ _ (add_mem hx hy),redAt _ _ _ hx,redAt _ _ _ hy]
  exact map_add (r v) ⟨x,hx⟩ ⟨y,hy⟩

lemma subringMul (A : Subring L) (f : A →+* K) (x y : L) (hx : x ∈ A) (hy : y ∈ A) :
    f ⟨x*y,mul_mem hx hy⟩ = f ⟨x,hx⟩ * f ⟨y,hy⟩ :=
  map_mul f ⟨x,hx⟩ ⟨y,hy⟩

lemma redMul (v : Places F) {x y : LocalField v} (hx : x ∈ O v) (hy : y ∈ O v) :
    reduceAt r v (x*y) = reduceAt r v x * reduceAt r v y := by
  rw [redAt _ _ _ (mul_mem hx hy),redAt _ _ _ hx,redAt _ _ _ hy]
  exact subringMul (O v) (r v) x y hx hy

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

def rho (hU : (U : Filter (Places F)) ≤ cofinite) (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] : F →+* Ultra U K where
  toFun a := ulim U (fun v => reduceAt r v (embedLocal v a))
  map_zero' := by
    apply (ulim_eq U _ 0).mpr
    refine Eventually.of_forall fun v => ?_
    rw [map_zero,redAt _ _ _ (zero_mem _)]
    exact map_zero (r v)
  map_one' := by
    apply (ulim_eq U _ 1).mpr
    refine Eventually.of_forall fun v => ?_
    rw [map_one,redAt _ _ _ (one_mem _)]
    exact map_one (r v)
  map_add' a b := by
    rw [← map_add,ulim_eq]
    apply hU
    filter_upwards [integralAlmostEverywhere k a,integralAlmostEverywhere k b] with v ha hb
    rw [map_add, Pi.add_apply]
    exact redAdd r v ha hb
  map_mul' a b := by
    rw [← map_mul,ulim_eq]
    apply hU
    filter_upwards [integralAlmostEverywhere k a,integralAlmostEverywhere k b] with v ha hb
    rw [map_mul, Pi.mul_apply]
    exact redMul r v ha hb

variable {ι : Type}

lemma redEval (x : ∀ v : Places F, ι → LocalIntegers v) (p : MvPolynomial ι F) :
    eval₂Hom (rho U r hU k) (fun i => ulim U (fun v => r v (x v i))) p =
      ulim U (fun v => reduceAt r v (LocalCorrection.ev v (x v) p)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [LocalCorrection.ev,eval₂Hom_C]
    rfl
  | add p q hp hq =>
    rw [map_add,hp,hq,← map_add,ulim_eq]
    apply hU
    filter_upwards [LocalCorrection.bounded k p,LocalCorrection.bounded k q] with v a b
    rw [Pi.add_apply,map_add]
    exact (redAdd r v ((Valuation.restrict_le_one_iff _).mp (a _))
      ((Valuation.restrict_le_one_iff _).mp (b _))).symm
  | mul_X p i hp =>
    rw [map_mul,hp,eval₂Hom_X',← map_mul,ulim_eq]
    apply hU
    filter_upwards [LocalCorrection.bounded k p] with v a
    rw [Pi.mul_apply,map_mul,redMul r v ((Valuation.restrict_le_one_iff _).mp (a _))
      (by rw [LocalCorrection.ev,eval₂Hom_X'];exact (x v i).property)]
    simp only [LocalCorrection.ev,eval₂Hom_X']
    rw [redAt r v _ (x v i).property]
    rfl

lemma fixedLift (s : Places F → K →+* K) (hs : ∀ v x, s v x = x ↔ ∃ a, r v a = x)
    (x : Ultra U K) (hx : sigmaUp U s x = x) :
    ∃ y : ∀ v : Places F, LocalIntegers v, ulim U (fun v => r v (y v)) = x := by
  classical
  obtain ⟨x,rfl⟩ := ulim_surj U x
  have he := (ulim_eq U (fun v => s v (x v)) x).mp hx
  let y (v) : O v := if h : s v (x v) = x v then ((hs v _).mp h).choose else 0
  refine ⟨y,(ulim_eq U (fun v => r v (y v)) x).mpr ?_⟩
  filter_upwards [he] with v hv
  unfold y
  rw [dite_eq_left hv]
  exact ((hs v _).mp hv).choose_spec

lemma rhoFix (s : Places F → K →+* K) (hs : ∀ v x, s v x = x ↔ ∃ a, r v a = x)
    (x : F) : sigmaUp U s (rho U r hU k x) = rho U r hU k x := by
  let a := fun v => reduceAt r v (embedLocal v x)
  apply (ulim_eq U (fun v => s v (a v)) a).mpr
  apply hU
  filter_upwards [integralAlmostEverywhere k x] with v hv
  exact (hs v _).mpr ⟨_,(redAt r v _ hv).symm⟩

set_option maxHeartbeats 600000 in
lemma liftSolutions [Finite ι] (S : Set (MvPolynomial ι F))
    [Algebra.FormallySmooth F (MvPolynomial ι F ⧸ Ideal.span S)]
    (hr : ∀ v x, r v x = 0 ↔ V v x.val < 1)
    (s : Places F → K →+* K) (hs : ∀ v x, s v x = x ↔ ∃ a, r v a = x)
    (x : ι → Ultra U K) (hx : ∀ i, sigmaUp U s (x i) = x i)
    (he : ∀ p ∈ S, eval₂Hom (rho U r hU k) x p = 0) :
    ∀ᶠ v in (U : Filter (Places F)), ∃ t : ι → LocalIntegers v,
      ∀ p ∈ S, LocalCorrection.ev v t p = 0 := by
  classical
  choose y hy using fun i => fixedLift U r s hs (x i) (hx i)
  let z (v : Places F) (i : ι) := y i v
  have ht (p) (hp : p ∈ Ideal.span S) :
      ∀ᶠ v in (U : Filter (Places F)), Valued.v (LocalCorrection.ev v (z v) p) < 1 := by
    have hi : Ideal.span S ≤ RingHom.ker (eval₂Hom (rho U r hU k) x) :=
      Ideal.span_le.mpr fun q hq => he q hq
    have h := (RingHom.mem_ker).mp (hi hp)
    rw [← funext hy,redEval U hU r k z] at h
    have he' := (ulim_eq U (fun v => reduceAt r v (LocalCorrection.ev v (z v) p)) 0).mp h
    have hb : ∀ᶠ v in (U : Filter (Places F)), LocalCorrection.valAt v
        (LocalCorrection.ev v (z v) p) ≤ 1 :=
      hU ((LocalCorrection.bounded k p).mono fun v hv => hv _)
    filter_upwards [he',hb] with v hv h'
    rw [redAt r v _ ((Valuation.restrict_le_one_iff _).mp h')] at hv
    rw [← Valuation.restrict_lt_one_iff]
    exact (hr v ⟨LocalCorrection.ev v (z v) p,(Valuation.restrict_le_one_iff _).mp h'⟩).mp hv
  obtain ⟨T,hT⟩ := IsNoetherian.noetherian (Ideal.span S)
  have hh : Algebra.FormallySmooth F (MvPolynomial ι F ⧸ Ideal.span (T : Set (MvPolynomial ι F))) := by
    change Algebra.FormallySmooth F (MvPolynomial ι F ⧸ Submodule.span (MvPolynomial ι F) (T : Set (MvPolynomial ι F)))
    rw [hT]
    infer_instance
  have hm : ∀ᶠ v in (U : Filter (Places F)), ∀ p ∈ T, Valued.v
      (LocalCorrection.ev v (z v) p) < 1 :=
    (eventually_all_finite T.finite_toSet).mpr fun p hp => ht p (by rw [← hT]; exact Submodule.subset_span hp)
  filter_upwards [hm,show ∀ᶠ v in (U : Filter (Places F)), _ from
    (LocalCorrection.localSolution k T).filter_mono hU] with v hv hv'
  obtain ⟨t,ht⟩ := hv' (integers_compact k v) ⟨z v,hv⟩
  have hle : Ideal.span S ≤ RingHom.ker (LocalCorrection.ev v t) := by
    rw [← hT]
    exact Submodule.span_le.mpr fun p hp => ht p hp
  exact ⟨t,fun p hp => hle (Ideal.subset_span hp)⟩

lemma integral_charts (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (hi : ZIrreducible H.geom) (hs : SepEntries u)
    (hn : ∀ g, u⁻¹ * galMatrix g u ∈ H.geom) : ∀ᶠ v in cofinite, Good H u v := by
  classical
  let K := AlgebraicClosure k
  have hc := integers_compact (F := F) k
  let c := (algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))
  choose r s hr hq hs' using fun v : Places F =>
    residual_data K k (algebraMap k K) v ((embedLocal v).comp c) (hc v)
  apply Filter.mem_iff_ultrafilter.mpr
  intro U hU
  let L := Ultra U K
  let : Algebra F L := (rho U r hU k).toAlgebra
  have hf (a : F) : sigmaUp U s (algebraMap F L a) = algebraMap F L a :=
    rhoFix U hU r k s hs' a
  obtain ⟨x,hx,hp⟩ := lang_point U s hq hf hi hs hn
  have := cos_smooth hi hs hn
  have he := liftSolutions U hU r k (eqns (cos H u)) hr s hs' (entriesInv x) hx hp
  filter_upwards [he] with v hv
  obtain ⟨t,ht⟩ := hv
  exact good_of_solution hs hn v (fun j => (t j).val) (fun j => (t j).property) ht

end InnerFormsIntegral100
end
