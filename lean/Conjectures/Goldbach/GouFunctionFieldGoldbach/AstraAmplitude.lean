import Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_SawinDegOne
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIncD1
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSMkAffine
import Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_GWXOnePointRealJ
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberObj
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraClosedSES
import Mathlib.RingTheory.Adjoin.Tower
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAll
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.BaseChangeSquare
import Mathlib.RingTheory.KrullDimension.Polynomial

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHermite
section
open GouDiscrIncidenceCodim Polynomial
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] (L r j : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
set_option maxHeartbeats 800000 in
abbrev P := AstraIncD1.AmbPoly0 k (L,r) j
set_option maxHeartbeats 800000 in
def assoc : P k L r j ≃+* AmbPoly k L r j :=
  (MvPolynomial.renameEquiv k (Equiv.sumAssoc _ _ _)).toRingEquiv

set_option maxHeartbeats 800000 in
def loc : P k L r j →+* AmbRing k L r j :=
  (algebraMap (AmbPoly k L r j) (AmbRing k L r j)).comp (assoc k L r j).toRingHom

set_option maxHeartbeats 800000 in
lemma loc_inf (I J : Ideal (P k L r j)) :
    Ideal.map (loc k L r j) (I ⊓ J) =
      Ideal.map (loc k L r j) I ⊓ Ideal.map (loc k L r j) J := by
  unfold loc
  rw [← Ideal.map_map, ideal_map_inf_of_ringEquiv, IsLocalization.map_inf
    (Submonoid.powers (diagProd k L r j)), Ideal.map_map, Ideal.map_map]

set_option maxHeartbeats 800000 in
lemma loc_iInf (I : Fin s → Ideal (P k L r j)) :
    Ideal.map (loc k L r j) (⨅ i, I i) = ⨅ i, Ideal.map (loc k L r j) (I i) := by
  let h : InfTopHom (Ideal (P k L r j)) (Ideal (AmbRing k L r j)) :=
    { toFun := Ideal.map (loc k L r j)
      map_inf' := loc_inf k L r j
      map_top' := Ideal.map_top _ }
  simpa [Finset.inf_eq_iInf, h] using map_finset_inf h Finset.univ I

set_option maxHeartbeats 800000 in
lemma locC : (loc k L r j).comp MvPolynomial.C = algebraMap k (AmbRing k L r j) := by
  ext c
  change algebraMap (AmbPoly k L r j) (AmbRing k L r j)
    (MvPolynomial.rename (Equiv.sumAssoc _ _ _) (MvPolynomial.C c)) = _
  rw [MvPolynomial.rename_C]
  rfl

set_option maxHeartbeats 800000 in
lemma locX (ν : Fin j) : loc k L r j (MvPolynomial.X (Sum.inr ν)) = xVar k ν := by
  change algebraMap (AmbPoly k L r j) (AmbRing k L r j)
    (MvPolynomial.rename (Equiv.sumAssoc _ _ _) (MvPolynomial.X (Sum.inr ν))) = _
  rw [MvPolynomial.rename_X]
  rfl

set_option maxHeartbeats 800000 in
lemma locF (i : Fin s) :
    (AstraIncD1.Fpoly0Poly (L := (L,r)) (j := j) a b i).map (loc k L r j) =
      Fpoly k a b i := by
  unfold AstraIncD1.Fpoly0Poly Fpoly
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map, locC]
  congr 2
  unfold AstraIncD1.Wpoly0Poly Wpoly
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Polynomial.map_monomial]
  congr 1
  change algebraMap (AmbPoly k L r j) (AmbRing k L r j)
    (MvPolynomial.rename (Equiv.sumAssoc _ _ _) (MvPolynomial.X (Sum.inl (Sum.inl ℓ)))) = _
  rw [MvPolynomial.rename_X]
  rfl

set_option maxHeartbeats 800000 in
lemma locG (i : Fin s) :
    (AstraIncD1.Gpoly0Poly (L := (L,r)) (j := j) a b i).map (loc k L r j) =
      Gpoly k a b i := by
  unfold AstraIncD1.Gpoly0Poly Gpoly
  rw [Polynomial.map_add, ← Polynomial.derivative_map, locF, Polynomial.map_mul,
    Polynomial.map_map, locC]
  congr 2
  unfold AstraIncD1.Vpoly Vpoly
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Polynomial.map_monomial]
  congr 1
  change algebraMap (AmbPoly k L r j) (AmbRing k L r j)
    (MvPolynomial.rename (Equiv.sumAssoc _ _ _) (MvPolynomial.X (Sum.inl (Sum.inr ℓ)))) = _
  rw [MvPolynomial.rename_X]
  rfl

set_option maxHeartbeats 800000 in
lemma map_pair {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u v : A) :
    Ideal.map f (Ideal.span (Set.insert u {v})) = Ideal.span {f u, f v} := by
  rw [Ideal.map_span]
  exact congrArg Ideal.span (Set.image_pair f u v)

set_option maxHeartbeats 800000 in
theorem loc_incidence :
    Ideal.map (loc k L r j) (AstraIncD1.incidencePolyIdeal0 (L,r) a b D hs j) =
      incidenceIdeal k a b D hs := by
  unfold AstraIncD1.incidencePolyIdeal0 incidenceIdeal
  rw [Ideal.map_iSup]
  refine iSup_congr fun ν => ?_
  rw [AstraIncD1.markIdeal0Poly, loc_inf, loc_iInf]
  congr 1
  · refine iInf_congr fun i => ?_
    rw [map_pair, ← Polynomial.eval_map_apply,
      ← Polynomial.eval_map_apply, locF, locG, locX]
  · rw [map_pair, ← Polynomial.eval_map_apply,
      ← Polynomial.eval_map_apply, Polynomial.map_map, locC, locF, locX]

set_option maxHeartbeats 800000 in
theorem hermite_incidence (hj : 2*j ≤ L) :
    Ideal.map (hermiteShiftAlgEquiv k L r j).toRingHom (incidenceIdealZeroProd k a b D hs) =
      Ideal.map (loc k L r j) (AstraIncD1.incidencePolyIdeal0 (L,r) a b D hs j) := by
  rw [loc_incidence, hermiteShift_map_incidenceIdealZeroProd k hj]

end
end AstraHermite

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDescent
section
open GouDiscrIncidenceCodim Polynomial
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] (L r j : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
set_option maxHeartbeats 600000 in
lemma loc_perm (σ : Equiv.Perm (Fin j)) :
    (permAmbRing k L r j σ).toRingHom.comp (loc k L r j) =
      (loc k L r j).comp (AstraIncD1.reindexAmbPoly0 (L := (L,r)) σ).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    have hc := RingHom.congr_fun (locC k L r j) c
    rw [RingHom.comp_apply] at hc
    simp only [RingHom.comp_apply, AstraIncD1.reindexAmbPoly0, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.rename_C, hc]
    exact AlgEquiv.commutes _ _
  · intro i
    simp only [RingHom.comp_apply, AstraIncD1.reindexAmbPoly0,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X]
    have h (u : (Fin L ⊕ Fin r) ⊕ Fin j) :
        loc k L r j (MvPolynomial.X u) =
          algebraMap (AmbPoly k L r j) (AmbRing k L r j)
            (MvPolynomial.X (Equiv.sumAssoc _ _ _ u)) := by
      change algebraMap (AmbPoly k L r j) (AmbRing k L r j)
        (MvPolynomial.rename (Equiv.sumAssoc _ _ _) (MvPolynomial.X u)) = _
      rw [MvPolynomial.rename_X]
    rw [h, h]
    rcases i with (ℓ|m)|ν
    · exact permAmbRing_wVar k (r := r) σ ℓ
    · exact permAmbRing_vVar k (L := L) σ m
    · exact permAmbRing_xVar k (L := L) (r := r) σ ν

set_option maxHeartbeats 600000 in
abbrev IW : Ideal (AmbRing k L r j) :=
  (AstraIncD1.incidencePolyIdeal0 (L,r) a b D hs j).map (loc k L r j)
set_option maxHeartbeats 600000 in
abbrev IZ : Ideal (AmbRing k L r j) := incidenceIdealZeroProd k a b D hs
set_option maxHeartbeats 600000 in
def permW (σ : Equiv.Perm (Fin j)) :
    (AmbRing k L r j ⧸ IW k L r j a b D hs) →+* (AmbRing k L r j ⧸ IW k L r j a b D hs) :=
  Ideal.quotientMap _ (permAmbRing k L r j σ).toRingHom (by
    rw [← Ideal.map_le_iff_le_comap]
    unfold IW
    rw [Ideal.map_map, loc_perm, ← Ideal.map_map]
    exact Ideal.map_mono (AstraIncD1.map_incidencePolyIdeal0_reindex_le (L,r) a b D hs σ))

set_option maxHeartbeats 600000 in
def shift (hj : 2*j ≤ L) : (AmbRing k L r j ⧸ IZ k L r j a b D hs) ≃ₐ[k]
    (AmbRing k L r j ⧸ IW k L r j a b D hs) :=
  Ideal.quotientEquivAlg _ _ (hermiteShiftAlgEquiv k L r j)
    (hermite_incidence k L r j a b D hs hj).symm

set_option maxHeartbeats 600000 in
def permZ (hj : 2*j ≤ L) (σ : Equiv.Perm (Fin j)) :
    (AmbRing k L r j ⧸ IZ k L r j a b D hs) →+* (AmbRing k L r j ⧸ IZ k L r j a b D hs) :=
  let e := shift k L r j a b D hs hj
  e.symm.toRingHom.comp ((permW k L r j a b D hs σ).comp e.toRingHom)

set_option maxHeartbeats 600000 in
lemma permZ_mk (hj : 2*j ≤ L) (σ : Equiv.Perm (Fin j)) (x : AmbRing k L r j) :
    permZ k L r j a b D hs hj σ (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (permAmbRing k L r j σ x) := by
  let e := shift k L r j a b D hs hj
  change e.symm (Ideal.Quotient.mk _ (permAmbRing k L r j σ (hermiteShiftAlgEquiv k L r j x))) = _
  rw [← hermiteShiftAlgEquiv_equivariant]
  exact e.symm_apply_apply (Ideal.Quotient.mk _ (permAmbRing k L r j σ x))

set_option maxHeartbeats 600000 in
def fixed {A G : Type} [CommRing A] (ρ : G → A →+* A) : Subring A :=
  { carrier := {x | ∀ g, ρ g x = x}
    , one_mem' := fun g => map_one _
    , zero_mem' := fun g => map_zero _
    , add_mem' := fun {x y} hx hy g => by rw [map_add, hx g, hy g]
    , mul_mem' := fun {x y} hx hy g => by rw [map_mul, hx g, hy g]
    , neg_mem' := fun {x} hx g => by rw [map_neg, hx g] }

set_option maxHeartbeats 600000 in
def unordered (hj : 2*j ≤ L) :
    fixed (permZ k L r j a b D hs hj) ≃+* fixed (permW k L r j a b D hs) :=
  let e := shift k L r j a b D hs hj
  { toFun := fun x => ⟨e x, fun g => e.symm.injective
      (show e.symm (permW k L r j a b D hs g (e x)) = e.symm (e x) from
        (x.property g).trans (e.symm_apply_apply x).symm)⟩
    invFun := fun y => ⟨e.symm y, fun g => by
      change e.symm (permW k L r j a b D hs g (e (e.symm y))) = _
      rw [e.apply_symm_apply, y.property g]⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y)
    map_add' := fun x y => Subtype.ext (map_add e x.val y.val)
    map_mul' := fun x y => Subtype.ext (map_mul e x.val y.val) }

set_option maxHeartbeats 600000 in
lemma perm_v (σ : Equiv.Perm (Fin j)) (p : CoordV k r) :
    permAmbRing k L r j σ (fromCoordV k L r j p) = fromCoordV k L r j p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show fromCoordV k L r j (MvPolynomial.C c) = algebraMap k (AmbRing k L r j) c from
      AlgHom.commutes (fromCoordV k L r j) c, AlgEquiv.commutes]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p m hp =>
    rw [map_mul, map_mul, hp]
    have hm : fromCoordV k L r j (MvPolynomial.X m) = vVar k m := by
      simp [fromCoordV, vVar]
    rw [hm, permAmbRing_vVar]

set_option maxHeartbeats 600000 in
theorem over_V (hj : 2*j ≤ L) (p : CoordV k r) :
    unordered k L r j a b D hs hj
      ⟨Ideal.Quotient.mk _ (fromCoordV k L r j p), fun σ => by
        rw [permZ_mk, perm_v]⟩ =
      ⟨Ideal.Quotient.mk _ (fromCoordV k L r j p), fun σ => by
        change Ideal.Quotient.mk _ (permAmbRing k L r j σ (fromCoordV k L r j p)) = _
        rw [perm_v]⟩ := by
  apply Subtype.ext
  change Ideal.Quotient.mk _ (hermiteShiftAlgEquiv k L r j (fromCoordV k L r j p)) =
    Ideal.Quotient.mk _ (fromCoordV k L r j p)
  rw [hermiteShiftAlgEquiv_over_V]

set_option maxHeartbeats 600000 in
def toOpen : AstraIncJ.R_Pj (L,r) a b D hs j →+* (AmbRing k L r j ⧸ IW k L r j a b D hs) :=
  Ideal.quotientMap _ (loc k L r j) (Ideal.le_comap_map)

set_option maxHeartbeats 600000 in
lemma toOpen_perm (σ : Equiv.Perm (Fin j)) (x : AstraIncJ.R_Pj (L,r) a b D hs j) :
    permW k L r j a b D hs σ (toOpen k L r j a b D hs x) =
      toOpen k L r j a b D hs (AstraIncJ.σPjRingHom (L,r) a b D hs j σ x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun (loc_perm k L r j σ) x)

set_option maxHeartbeats 600000 in
def toUnordered : AstraIncJ.R_Pbarj (L,r) a b D hs j →+* fixed (permW k L r j a b D hs) :=
  ((toOpen k L r j a b D hs).comp (AstraIncJ.R_PbarjSubring (L,r) a b D hs j).subtype).codRestrict
    _ (fun x σ => by
      change permW k L r j a b D hs σ (toOpen k L r j a b D hs x.val) = _
      rw [toOpen_perm, x.property σ]
      rfl)





end
end AstraHermite

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFixed
section
namespace AstraHermite
noncomputable section
variable {A B G : Type} [CommRing A] [CommRing B] [Fintype G]
    (ρ : G → A →+* A) (τ : G → B →+* B)
    [Algebra A B] [Algebra (fixed ρ) (fixed τ)]
theorem fixedAway (d : fixed ρ) [IsLocalization.Away d.val B]
    (comm : ∀ g x, τ g (algebraMap A B x) = algebraMap A B (ρ g x))
    (alg : ∀ x : fixed ρ, (algebraMap (fixed ρ) (fixed τ) x).val = algebraMap A B x.val) :
    IsLocalization.Away d (fixed τ) := by
  have hD : ∀ g, τ g (algebraMap A B d.val) = algebraMap A B d.val :=
    fun g => (comm g _).trans (congrArg _ (d.property g))
  apply IsLocalization.Away.mk
  · let v : B := IsLocalization.Away.invSelf d.val
    have hv : algebraMap A B d.val * v = 1 := IsLocalization.Away.mul_invSelf _
    have hi : ∀ g, τ g v = v := by
      intro g
      apply (IsLocalization.Away.algebraMap_isUnit (S := B) d.val).mul_left_cancel
      rw [← hD g, ← map_mul, hv, map_one, hD, hv]
    refine ⟨Units.mkOfMulEqOne _ (⟨v, hi⟩ : fixed τ) ?_, rfl⟩
    apply Subtype.ext
    change (algebraMap (fixed ρ) (fixed τ) d).val * v = 1
    rw [alg, hv]
  · intro z
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj d.val z.val
    have hh : ∀ g, ∃ m : ℕ, d.val ^ m * ρ g a = d.val ^ m * a := by
      intro g
      apply IsLocalization.Away.exists_of_eq (S := B) d.val
      rw [← comm, ← ha, map_mul, map_pow, hD, z.property]
    choose m hm using hh
    let M := Finset.univ.sup m
    have hM : ∀ g, ρ g (d.val ^ M * a) = d.val ^ M * a := by
      intro g
      rw [map_mul, map_pow, d.property g]
      obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show m g ≤ M from Finset.le_sup (Finset.mem_univ g))
      rw [hl, add_comm, pow_add, mul_assoc, hm, mul_assoc]
    refine ⟨n+M, ⟨_,hM⟩, Subtype.ext ?_⟩
    change z.val * (algebraMap (fixed ρ) (fixed τ) d).val ^ (n+M) =
      (algebraMap (fixed ρ) (fixed τ) ⟨_,hM⟩).val
    rw [alg, alg, pow_add, ← mul_assoc, ha, map_mul, map_pow, mul_comm]
  · intro x y h
    have he := congrArg Subtype.val h
    rw [alg, alg] at he
    obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq d.val he
    exact ⟨n, Subtype.ext hn⟩

end
end AstraHermite

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLocalized
section
open GouDiscrIncidenceCodim Polynomial AstraIncJ
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] (L r j : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
set_option maxHeartbeats 900000 in
def diag : P k L r j :=
  ∏ p ∈ (Finset.univ : Finset (Fin j)).offDiag,
    (MvPolynomial.X (Sum.inr p.1) - MvPolynomial.X (Sum.inr p.2))

set_option maxHeartbeats 900000 in
lemma diag_assoc : assoc k L r j (diag k L r j) = diagProd k L r j := by
  unfold diag diagProd
  rw [map_prod]
  refine Finset.prod_congr ?_ ?_
  · ext p; simp [diagPairs]
  · intro p _
    rw [map_sub]
    change MvPolynomial.rename (Equiv.sumAssoc _ _ _) (MvPolynomial.X (Sum.inr p.1)) -
      MvPolynomial.rename (Equiv.sumAssoc _ _ _) (MvPolynomial.X (Sum.inr p.2)) = _
    rw [MvPolynomial.rename_X, MvPolynomial.rename_X]
    rfl

set_option maxHeartbeats 900000 in
abbrev Q := AmbRing k L r j ⧸ IW k L r j a b D hs
set_option maxHeartbeats 900000 in
theorem awayW :
    letI := (toOpen k L r j a b D hs).toAlgebra
    IsLocalization.Away (dPj (L,r) a b D hs j) (Q k L r j a b D hs) := by
  letI := (toOpen k L r j a b D hs).toAlgebra
  letI := (loc k L r j).toAlgebra
  haveI : IsLocalization (Submonoid.powers (diag k L r j)) (AmbRing k L r j) :=
    IsLocalization.of_ringEquiv_left (assoc k L r j)
      (M₁ := Submonoid.powers (diagProd k L r j))
      (by rw [Submonoid.map_powers, diag_assoc]) (fun _ => rfl)
  let I := AstraIncD1.incidencePolyIdeal0 (L,r) a b D hs j
  have H := IsLocalization.of_surjective (Submonoid.powers (diag k L r j)) (AmbRing k L r j)
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (IW k L r j a b D hs)) Ideal.Quotient.mk_surjective
    (by rfl) (by rw [Ideal.mk_ker, Ideal.mk_ker]; exact le_rfl)
  have hd : Ideal.Quotient.mk I (diag k L r j) = dPj (L,r) a b D hs j := by
    unfold diag dPj xPj
    rw [map_prod]
    exact Finset.prod_congr rfl fun _ _ => map_sub _ _ _
  rw [Submonoid.map_powers, hd] at H
  exact H

set_option maxHeartbeats 900000 in
def ringIsoW :
    R_Ij (L,r) a b D hs j ≃+* fixed (permW k L r j a b D hs) := by
  letI := (toOpen k L r j a b D hs).toAlgebra
  letI := (toUnordered k L r j a b D hs).toAlgebra
  haveI : IsLocalization.Away (dPj (L,r) a b D hs j) (Q k L r j a b D hs) :=
    awayW k L r j a b D hs
  letI : Algebra (fixed (σPjRingHom (L,r) a b D hs j)) (fixed (permW k L r j a b D hs)) :=
    (toUnordered k L r j a b D hs).toAlgebra
  haveI : IsLocalization.Away ((dPbarj (L,r) a b D hs j).val) (Q k L r j a b D hs) :=
    awayW k L r j a b D hs
  haveI : IsLocalization.Away (dPbarj (L,r) a b D hs j) (fixed (permW k L r j a b D hs)) :=
    fixedAway (σPjRingHom (L,r) a b D hs j) (permW k L r j a b D hs)
      (dPbarj (L,r) a b D hs j) (toOpen_perm k L r j a b D hs) (fun _ => rfl)
  exact (IsLocalization.algEquiv (Submonoid.powers (dPbarj (L,r) a b D hs j))
    (R_Ij (L,r) a b D hs j) (fixed (permW k L r j a b D hs))).toRingEquiv

set_option maxHeartbeats 900000 in
def realHermite (hj : 2*j ≤ L) : R_Ij (L,r) a b D hs j ≃+* fixed (permZ k L r j a b D hs hj) :=
  (ringIsoW k L r j a b D hs).trans (unordered k L r j a b D hs hj).symm


end
end AstraHermite

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPoly
section
open GouDiscrIncidenceCodim Polynomial
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] (L r j : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
set_option maxHeartbeats 600000 in
abbrev T := MvPolynomial (Fin r) (AmbRing0 k L j)
set_option maxHeartbeats 600000 in
def splitPoly : AmbPoly k L r j →+* T k L r j :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k (AmbRing0 k L j)))
    (Sum.elim (fun ℓ => MvPolynomial.C (wVar0 k ℓ))
      (Sum.elim MvPolynomial.X (fun ν => MvPolynomial.C (xVar0 k ν))))
set_option maxHeartbeats 600000 in
lemma unitDiag : IsUnit (splitPoly k L r j (diagProd k L r j)) := by
  have h : splitPoly k L r j (diagProd k L r j) = MvPolynomial.C
      (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) (diagProd0 k L j)) := by
    simp [splitPoly, diagProd, diagProd0, map_prod, xVar0]
  rw [h]
  exact (IsLocalization.Away.algebraMap_isUnit (diagProd0 k L j)).map _
set_option maxHeartbeats 600000 in
def splitV : AmbRing k L r j →+* T k L r j :=
  IsLocalization.Away.lift _ (unitDiag k L r j)
set_option maxHeartbeats 600000 in
lemma splitV_embed :
    (splitV k L r j).comp (embedAmbRing0 k L r j).toRingHom = MvPolynomial.C := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (diagProd0 k L j))
  apply MvPolynomial.ringHom_ext
  · intro c
    change splitV k L r j (embedAmbRing0 k L r j (algebraMap k (AmbRing0 k L j) c)) = _
    rw [AlgHom.commutes]
    change splitV k L r j (algebraMap (AmbPoly k L r j) (AmbRing k L r j) (MvPolynomial.C c)) = _
    rw [splitV, IsLocalization.Away.lift_eq, splitPoly, MvPolynomial.eval₂Hom_C]
    rfl
  · rintro (ℓ|ν)
    · change splitV k L r j (embedAmbRing0 k L r j (wVar0 k ℓ)) = MvPolynomial.C (wVar0 k ℓ)
      rw [embedAmbRing0_wVar0]
      simp [splitV, wVar, IsLocalization.Away.lift_eq, splitPoly]
    · change splitV k L r j (embedAmbRing0 k L r j (xVar0 k ν)) = MvPolynomial.C (xVar0 k ν)
      rw [embedAmbRing0_xVar0]
      simp [splitV, xVar, IsLocalization.Away.lift_eq, splitPoly]

set_option maxHeartbeats 600000 in
lemma coeff_pair {A B : Type} [CommRing A] [CommRing B] {ι : Type}
    (f : A →+* MvPolynomial ι B) (x y : A) (u v : B)
    (hx : f x = MvPolynomial.C u) (hy : f y = MvPolynomial.C v)
    (z : A) (hz : z ∈ Ideal.span {x,y}) (m : ι →₀ ℕ) :
    (f z).coeff m ∈ Ideal.span {u,v} := by
  let I : Ideal B := Ideal.span {u,v}
  have h : Ideal.span {x,y} ≤ RingHom.ker ((MvPolynomial.map (Ideal.Quotient.mk I)).comp f) := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, hx, MvPolynomial.map_C,
        (Ideal.Quotient.eq_zero_iff_mem.mpr (show u ∈ I from Ideal.subset_span (Set.mem_insert _ _))), map_zero]
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, hy, MvPolynomial.map_C,
        (Ideal.Quotient.eq_zero_iff_mem.mpr (show v ∈ I from Ideal.subset_span (Set.mem_insert_of_mem _ rfl))), map_zero]
  have he : MvPolynomial.map (Ideal.Quotient.mk I) (f z) = 0 := h hz
  change (f z).coeff m ∈ I
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← MvPolynomial.coeff_map, he, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

set_option maxHeartbeats 600000 in
abbrev I0 : Ideal (AmbRing0 k L j) := incidenceIdealSlice0 k a b D hs
set_option maxHeartbeats 600000 in
abbrev Q0 := AmbRing0 k L j ⧸ I0 k L j a b D hs
set_option maxHeartbeats 600000 in
def preInverse : AmbRing k L r j →+* MvPolynomial (Fin r) (Q0 k L j a b D hs) :=
  (MvPolynomial.map (Ideal.Quotient.mk _)).comp (splitV k L r j)
set_option maxHeartbeats 600000 in
lemma kill : IZ k L r j a b D hs ≤ RingHom.ker (preInverse k L r j a b D hs) := by
  let e := (embedAmbRing0 k L r j).toRingHom
  have h (x : AmbRing0 k L j) : splitV k L r j (e x) = MvPolynomial.C x :=
    RingHom.congr_fun (splitV_embed k L r j) x
  unfold IZ incidenceIdealZeroProd
  refine iSup_le fun ν => ?_
  have hx : e (xVar0 k ν) = xVar k ν := embedAmbRing0_xVar0 k ν
  have hF (i : Fin s) : splitV k L r j ((Fpoly k a b i).eval (xVar k ν)) =
      MvPolynomial.C ((Fpoly0 k a b i).eval (xVar0 k ν)) := by
    rw [← h]
    congr 1
    symm
    rw [← Polynomial.eval_map_apply, hx, embedAmbRing0_Fpoly0]
  have hG (i : Fin s) : splitV k L r j ((Fpoly k a b i).derivative.eval (xVar k ν)) =
      MvPolynomial.C ((Fpoly0 k a b i).derivative.eval (xVar0 k ν)) := by
    rw [← h]
    congr 1
    symm
    rw [← Polynomial.eval_map_apply, hx, ← Polynomial.derivative_map, embedAmbRing0_Fpoly0]
  have hD : splitV k L r j ((D.map (algebraMap k _)).eval (xVar k ν)) =
      MvPolynomial.C ((D.map (algebraMap k _)).eval (xVar0 k ν)) := by
    rw [← h]
    congr 1
    symm
    rw [← Polynomial.eval_map_apply, hx, Polynomial.map_map,
      show e.comp (algebraMap k (AmbRing0 k L j)) = algebraMap k (AmbRing k L r j) from (embedAmbRing0 k L r j).comp_algebraMap]
  intro z hz
  rw [RingHom.mem_ker, preInverse, RingHom.comp_apply]
  ext m
  rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
  unfold I0 incidenceIdealSlice0
  refine Ideal.mem_iSup_of_mem ν ⟨?_, coeff_pair _ _ _ _ _ hD (hF _) z hz.2 m⟩
  apply Ideal.mem_iInf.mpr
  intro i
  exact coeff_pair _ _ _ _ _ (hF i) (hG i) z (Ideal.mem_iInf.mp hz.1 i) m

set_option maxHeartbeats 600000 in
def inverseV : (AmbRing k L r j ⧸ IZ k L r j a b D hs) →+* MvPolynomial (Fin r) (Q0 k L j a b D hs) :=
  Ideal.Quotient.lift _ _ (kill k L r j a b D hs)

set_option maxHeartbeats 600000 in
lemma inverse_left :
    (inverseV k L r j a b D hs).comp (zeroProdFromMvPoly k a b D hs) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [RingHom.comp_apply, zeroProdFromMvPoly, MvPolynomial.eval₂Hom_C]
    change MvPolynomial.map (Ideal.Quotient.mk _) (splitV k L r j ((embedAmbRing0 k L r j).toRingHom x)) =
      MvPolynomial.C (Ideal.Quotient.mk _ x)
    have hh := RingHom.congr_fun (splitV_embed k L r j) x
    rw [RingHom.comp_apply] at hh
    rw [hh, MvPolynomial.map_C]
  · intro i
    simp only [RingHom.comp_apply, zeroProdFromMvPoly, MvPolynomial.eval₂Hom_X']
    change MvPolynomial.map (Ideal.Quotient.mk _) (splitV k L r j (vVar k i)) = MvPolynomial.X i
    simp [splitV, vVar, IsLocalization.Away.lift_eq, splitPoly]
set_option maxHeartbeats 600000 in
def polyEquiv : MvPolynomial (Fin r) (Q0 k L j a b D hs) ≃+* (AmbRing k L r j ⧸ IZ k L r j a b D hs) :=
  RingEquiv.ofBijective (zeroProdFromMvPoly k a b D hs)
    ⟨Function.LeftInverse.injective (g := inverseV k L r j a b D hs)
      (fun x => RingHom.congr_fun (inverse_left k L r j a b D hs) x),
      zeroProdFromMvPoly_surjective k a b D hs⟩

end
end AstraHermite

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraZeroRing
section
open GouDiscrIncidenceCodim Polynomial GouGWXOnePointRealJ
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] (L j : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
set_option maxHeartbeats 700000 in
def loc0 : AmbPoly0 k L j →+* AmbRing0 k L j := algebraMap _ _
set_option maxHeartbeats 700000 in
lemma inf0 (I J : Ideal (AmbPoly0 k L j)) :
    Ideal.map (loc0 k L j) (I ⊓ J) = Ideal.map (loc0 k L j) I ⊓ Ideal.map (loc0 k L j) J :=
  IsLocalization.map_inf (Submonoid.powers (diagProd0 k L j)) _ _ _
set_option maxHeartbeats 700000 in
lemma iInf0 (I : Fin s → Ideal (AmbPoly0 k L j)) :
    Ideal.map (loc0 k L j) (⨅ i, I i) = ⨅ i, Ideal.map (loc0 k L j) (I i) := by
  let h : InfTopHom (Ideal (AmbPoly0 k L j)) (Ideal (AmbRing0 k L j)) :=
    { toFun := Ideal.map (loc0 k L j)
      map_inf' := inf0 k L j
      map_top' := Ideal.map_top _ }
  simpa [Finset.inf_eq_iInf, h] using map_finset_inf h Finset.univ I


set_option maxHeartbeats 700000 in
lemma loc0C : (loc0 k L j).comp MvPolynomial.C = algebraMap k (AmbRing0 k L j) := rfl
set_option maxHeartbeats 700000 in
lemma loc0X (ν : Fin j) : loc0 k L j (MvPolynomial.X (Sum.inr ν)) = xVar0 k ν := rfl
set_option maxHeartbeats 700000 in
lemma loc0F (i : Fin s) :
    (GouGWXOnePointRealD1.Fpoly0Poly (L := L) (j := j) a b i).map (loc0 k L j) =
      Fpoly0 k a b i := by
  unfold GouGWXOnePointRealD1.Fpoly0Poly Fpoly0
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map, loc0C]
  congr 2
  unfold GouGWXOnePointRealD1.Wpoly0Poly Wpoly0
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Polynomial.map_monomial]
  rfl

set_option maxHeartbeats 700000 in
theorem loc_incidence0 :
    Ideal.map (loc0 k L j) (GouGWXOnePointRealD1.incidencePolyIdeal0 L a b D hs j) =
      incidenceIdealSlice0 k a b D hs := by
  unfold GouGWXOnePointRealD1.incidencePolyIdeal0 incidenceIdealSlice0
  rw [Ideal.map_iSup]
  refine iSup_congr fun ν => ?_
  rw [GouGWXOnePointRealD1.markIdeal0Poly, inf0, iInf0]
  congr 1
  · refine iInf_congr fun i => ?_
    rw [map_pair, ← Polynomial.eval_map_apply,
      ← Polynomial.eval_map_apply, ← Polynomial.derivative_map, loc0F, loc0X]
  · rw [map_pair, ← Polynomial.eval_map_apply,
      ← Polynomial.eval_map_apply, Polynomial.map_map, loc0C, loc0F, loc0X]


set_option maxHeartbeats 700000 in
def to0 : R_Pj L a b D hs j →+* Q0 k L j a b D hs :=
  Ideal.quotientMap _ (loc0 k L j) (by
    rw [← Ideal.map_le_iff_le_comap, loc_incidence0] )
set_option maxHeartbeats 700000 in
theorem away0 :
    letI := (to0 k L j a b D hs).toAlgebra
    IsLocalization.Away (dPj L a b D hs j) (Q0 k L j a b D hs) := by
  letI := (to0 k L j a b D hs).toAlgebra
  let I := GouGWXOnePointRealD1.incidencePolyIdeal0 L a b D hs j
  have H := IsLocalization.of_surjective (Submonoid.powers (diagProd0 k L j)) (AmbRing0 k L j)
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (I0 k L j a b D hs)) Ideal.Quotient.mk_surjective
    (by rfl) (by rw [Ideal.mk_ker, Ideal.mk_ker]; exact (loc_incidence0 k L j a b D hs).ge)
  have hd : Ideal.Quotient.mk I (diagProd0 k L j) = dPj L a b D hs j := by
    unfold diagProd0 dPj xPj
    rw [map_prod]
    refine Finset.prod_congr ?_ (fun _ _ => map_sub _ _ _)
    ext p; simp [diagPairs]
  rw [Submonoid.map_powers, hd] at H
  exact H

set_option maxHeartbeats 700000 in
def act0 (σ : Equiv.Perm (Fin j)) : Q0 k L j a b D hs →+* Q0 k L j a b D hs := by
  letI := (to0 k L j a b D hs).toAlgebra
  haveI : IsLocalization.Away (dPj L a b D hs j) (Q0 k L j a b D hs) := away0 k L j a b D hs
  exact IsLocalization.Away.lift (dPj L a b D hs j)
    (g := (to0 k L j a b D hs).comp (σPjRingHom L a b D hs j σ))
    (by rw [RingHom.comp_apply, σPjRingHom_dPj]; exact IsLocalization.Away.algebraMap_isUnit (S := Q0 k L j a b D hs) (dPj L a b D hs j))

set_option maxHeartbeats 700000 in
lemma act0_perm (σ : Equiv.Perm (Fin j)) (x : R_Pj L a b D hs j) :
    act0 k L j a b D hs σ (to0 k L j a b D hs x) =
      to0 k L j a b D hs (σPjRingHom L a b D hs j σ x) := by
  letI := (to0 k L j a b D hs).toAlgebra
  haveI : IsLocalization.Away (dPj L a b D hs j) (Q0 k L j a b D hs) := away0 k L j a b D hs
  unfold act0
  change IsLocalization.Away.lift _ _ (algebraMap (R_Pj L a b D hs j) (Q0 k L j a b D hs) x) = _
  rw [IsLocalization.Away.lift_eq]
  rfl
set_option maxHeartbeats 700000 in
def toBar0 : R_Pbarj L a b D hs j →+* fixed (act0 k L j a b D hs) :=
  ((to0 k L j a b D hs).comp (R_PbarjSubring L a b D hs j).subtype).codRestrict
    _ (fun x σ => by
      change act0 k L j a b D hs σ (to0 k L j a b D hs x.val) = _
      rw [act0_perm, x.property σ]
      rfl)

set_option maxHeartbeats 700000 in
def ringIso0 :
    R_Ij L a b D hs j ≃+* fixed (act0 k L j a b D hs) := by
  letI := (to0 k L j a b D hs).toAlgebra
  letI := (toBar0 k L j a b D hs).toAlgebra
  haveI : IsLocalization.Away (dPj L a b D hs j) (Q0 k L j a b D hs) :=
    away0 k L j a b D hs
  letI : Algebra (fixed (σPjRingHom L a b D hs j)) (fixed (act0 k L j a b D hs)) :=
    (toBar0 k L j a b D hs).toAlgebra
  haveI : IsLocalization.Away ((dPbarj L a b D hs j).val) (Q0 k L j a b D hs) :=
    away0 k L j a b D hs
  haveI : IsLocalization.Away (dPbarj L a b D hs j) (fixed (act0 k L j a b D hs)) :=
    fixedAway (σPjRingHom L a b D hs j) (act0 k L j a b D hs)
      (dPbarj L a b D hs j) (act0_perm k L j a b D hs) (fun _ => rfl)
  exact (IsLocalization.algEquiv (Submonoid.powers (dPbarj L a b D hs j))
    (R_Ij L a b D hs j) (fixed (act0 k L j a b D hs))).toRingEquiv



end
end AstraHermite

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFixedPoly
section
namespace AstraHermite
noncomputable section
variable {A B G ι : Type} [CommRing A] [CommRing B]
    (ρ : G → A →+* A) (τ : G → B →+* B) (e : MvPolynomial ι A ≃+* B)
    (comm : ∀ g x, τ g (e x) = e (MvPolynomial.map (ρ g) x))
include comm in
lemma fixed_poly_iff (p : MvPolynomial ι A) : e p ∈ fixed τ ↔
    ∀ m, p.coeff m ∈ fixed ρ := by
  constructor
  · intro h m g
    have h' := e.injective ((comm g p).symm.trans (h g))
    rw [← MvPolynomial.coeff_map, h']
  · intro h g
    rw [comm]
    congr 1
    ext m
    rw [MvPolynomial.coeff_map]
    exact h m g

def fixedPoly (comm : ∀ g x, τ g (e x) = e (MvPolynomial.map (ρ g) x)) :
    MvPolynomial ι (fixed ρ) ≃+* fixed τ := by
  let f := (fixed ρ).subtype
  let u : MvPolynomial ι (fixed ρ) →+* fixed τ :=
    (e.toRingHom.comp (MvPolynomial.map f)).codRestrict _ (fun p => by
      apply (fixed_poly_iff ρ τ e comm _).mpr
      intro m
      rw [MvPolynomial.coeff_map]
      exact (p.coeff m).property)
  apply RingEquiv.ofBijective u
  constructor
  · intro p q h
    exact MvPolynomial.map_injective f (fun _ _ eq => Subtype.ext eq)
      (e.injective (congrArg Subtype.val h))
  · intro y
    let p := e.symm y
    have hp : ∀ m, p.coeff m ∈ fixed ρ :=
      (fixed_poly_iff ρ τ e comm p).mp (by rw [show e p = y.val from e.apply_symm_apply _]; exact y.property)
    let q : MvPolynomial ι (fixed ρ) := ∑ m ∈ p.support, MvPolynomial.monomial m ⟨_,hp m⟩
    have hq : MvPolynomial.map f q = p := by
      unfold q
      rw [map_sum]
      conv_rhs => rw [p.as_sum]
      exact Finset.sum_congr rfl (fun m _ => MvPolynomial.map_monomial f m _)
    refine ⟨q, Subtype.ext ?_⟩
    change e (MvPolynomial.map f q) = y.val
    rw [hq]
    exact e.apply_symm_apply _

end
end AstraHermite

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraProduct
section
open GouDiscrIncidenceCodim Polynomial
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] (L r j : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)

set_option maxHeartbeats 800000 in
def incl0 : AmbPoly0 k L j →+* AmbRing k L r j :=
  (embedAmbRing0 k L r j).toRingHom.comp (loc0 k L j)
set_option maxHeartbeats 800000 in
lemma incl0_perm (σ : Equiv.Perm (Fin j)) :
    (permAmbRing k L r j σ).toRingHom.comp (incl0 k L r j) =
      (incl0 k L r j).comp (GouGWXOnePointRealD1.reindexAmbPoly0 (L := L) σ).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    have hc : incl0 k L r j (MvPolynomial.C c) = algebraMap k (AmbRing k L r j) c :=
      (embedAmbRing0 k L r j).commutes c
    simp only [RingHom.comp_apply, GouGWXOnePointRealD1.reindexAmbPoly0,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_C, hc]
    exact AlgEquiv.commutes _ _
  · intro i
    simp only [RingHom.comp_apply, GouGWXOnePointRealD1.reindexAmbPoly0,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X]
    rcases i with ℓ|ν
    · change permAmbRing k L r j σ (embedAmbRing0 k L r j (wVar0 k ℓ)) =
        embedAmbRing0 k L r j (wVar0 k ℓ)
      rw [embedAmbRing0_wVar0, permAmbRing_wVar]
    · change permAmbRing k L r j σ (embedAmbRing0 k L r j (xVar0 k ν)) =
        embedAmbRing0 k L r j (xVar0 k (σ ν))
      rw [embedAmbRing0_xVar0, permAmbRing_xVar, embedAmbRing0_xVar0]

set_option maxHeartbeats 800000 in
abbrev QZ := AmbRing k L r j ⧸ IZ k L r j a b D hs
set_option maxHeartbeats 800000 in
def incQ : Q0 k L j a b D hs →+* QZ k L r j a b D hs :=
  (polyEquiv k L r j a b D hs).toRingHom.comp MvPolynomial.C
set_option maxHeartbeats 800000 in
lemma incQ_to0 (p : AmbPoly0 k L j) :
    incQ k L r j a b D hs (to0 k L j a b D hs (Ideal.Quotient.mk _ p)) =
      Ideal.Quotient.mk _ (incl0 k L r j p) := by
  change zeroProdFromMvPoly k a b D hs (MvPolynomial.C
    (Ideal.Quotient.mk (I0 k L j a b D hs) (loc0 k L j p))) = _
  rw [zeroProdFromMvPoly, MvPolynomial.eval₂Hom_C]
  rfl
set_option maxHeartbeats 800000 in
lemma permC (hj : 2*j ≤ L) (σ : Equiv.Perm (Fin j)) :
    (permZ k L r j a b D hs hj σ).comp (incQ k L r j a b D hs) =
      (incQ k L r j a b D hs).comp (act0 k L j a b D hs σ) := by
  letI := (to0 k L j a b D hs).toAlgebra
  haveI : IsLocalization.Away (GouGWXOnePointRealJ.dPj L a b D hs j) (Q0 k L j a b D hs) :=
    away0 k L j a b D hs
  apply IsLocalization.ringHom_ext (Submonoid.powers (GouGWXOnePointRealJ.dPj L a b D hs j))
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, incQ_to0, permZ_mk, act0_perm]
  change _ = incQ k L r j a b D hs (to0 k L j a b D hs (Ideal.Quotient.mk _
    ((GouGWXOnePointRealD1.reindexAmbPoly0 (L := L) σ).toRingHom p)))
  rw [incQ_to0]
  exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun (incl0_perm k L r j σ) p)

set_option maxHeartbeats 800000 in
lemma polyX (i : Fin r) :
    polyEquiv k L r j a b D hs (MvPolynomial.X i) = Ideal.Quotient.mk _ (vVar k i) := by
  change zeroProdFromMvPoly k a b D hs (MvPolynomial.X i) = _
  rw [zeroProdFromMvPoly, MvPolynomial.eval₂Hom_X']

set_option maxHeartbeats 800000 in
lemma poly_perm (hj : 2*j ≤ L) (σ : Equiv.Perm (Fin j)) (x : MvPolynomial (Fin r) (Q0 k L j a b D hs)) :
    permZ k L r j a b D hs hj σ (polyEquiv k L r j a b D hs x) =
      polyEquiv k L r j a b D hs (MvPolynomial.map (act0 k L j a b D hs σ) x) := by
  induction x using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C]
    exact RingHom.congr_fun (permC k L r j a b D hs hj σ) c
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul, MvPolynomial.map_X, polyX, permZ_mk]
    rw [show (permAmbRing k L r j σ) (vVar k i) = vVar k i from permAmbRing_vVar k σ i]

set_option maxHeartbeats 800000 in
def productRing (hj : 2*j ≤ L) :
    MvPolynomial (Fin r) (GouGWXOnePointRealJ.R_Ij L a b D hs j) ≃+*
      AstraIncJ.R_Ij (L,r) a b D hs j :=
  (MvPolynomial.mapEquiv (Fin r) (ringIso0 k L j a b D hs)).trans
    ((fixedPoly (act0 k L j a b D hs) (permZ k L r j a b D hs hj)
      (polyEquiv k L r j a b D hs) (poly_perm k L r j a b D hs hj)).trans
        (realHermite k L r j a b D hs hj).symm)

end
end AstraHermite

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOverV
section
open GouDiscrIncidenceCodim Polynomial
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] (L r j : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
set_option maxHeartbeats 800000 in
abbrev B0 := GouGWXOnePointRealJ.R_Ij L a b D hs j
set_option maxHeartbeats 800000 in
abbrev BW := AstraIncJ.R_Ij (L,r) a b D hs j
set_option maxHeartbeats 800000 in
def coeff0 : k →+* B0 k L j a b D hs :=
  (algebraMap (GouGWXOnePointRealJ.R_Pbarj L a b D hs j) (B0 k L j a b D hs)).comp
    ((GouGWXOnePointRealJ.qBarjRingHom L a b D hs j).comp MvPolynomial.C)
set_option maxHeartbeats 800000 in
def toV : CoordV k r →+* BW k L r j a b D hs :=
  (algebraMap (AstraIncJ.R_Pbarj (L,r) a b D hs j) (BW k L r j a b D hs)).comp
    ((AstraIncJ.qBarjRingHom (L,r) a b D hs j).comp (MvPolynomial.rename Sum.inr).toRingHom)

set_option maxHeartbeats 800000 in
lemma ringIsoW_base (x : AstraIncJ.R_Pbarj (L,r) a b D hs j) :
    ringIsoW k L r j a b D hs (algebraMap _ (BW k L r j a b D hs) x) =
      toUnordered k L r j a b D hs x := by
  letI := (toUnordered k L r j a b D hs).toAlgebra
  exact AlgEquiv.commutes (R := AstraIncJ.R_Pbarj (L,r) a b D hs j)
    (show BW k L r j a b D hs ≃ₐ[AstraIncJ.R_Pbarj (L,r) a b D hs j] _ from
      { ringIsoW k L r j a b D hs with
        commutes' := by
          intro y
          unfold ringIsoW
          exact AlgEquiv.commutes _ y }) x

set_option maxHeartbeats 800000 in
lemma ringIso0_base (x : GouGWXOnePointRealJ.R_Pbarj L a b D hs j) :
    ringIso0 k L j a b D hs (algebraMap _ (B0 k L j a b D hs) x) =
      toBar0 k L j a b D hs x := by
  letI := (toBar0 k L j a b D hs).toAlgebra
  unfold ringIso0
  exact AlgEquiv.commutes _ x

set_option maxHeartbeats 800000 in
lemma vw (p : CoordV k r) :
    (ringIsoW k L r j a b D hs (toV k L r j a b D hs p)).val =
      Ideal.Quotient.mk _ (fromCoordV k L r j p) := by
  rw [toV, RingHom.comp_apply, ringIsoW_base]
  change Ideal.Quotient.mk _ (loc k L r j
      (MvPolynomial.rename Sum.inl (MvPolynomial.rename Sum.inr p))) = _
  congr 1
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.rename_C, MvPolynomial.rename_C]
    exact (RingHom.congr_fun (locC k L r j) c).trans ((fromCoordV k L r j).commutes c).symm
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,map_mul,MvPolynomial.rename_X,MvPolynomial.rename_X]
    congr 1
    change algebraMap (AmbPoly k L r j) (AmbRing k L r j)
      (MvPolynomial.rename (Equiv.sumAssoc _ _ _) (MvPolynomial.X (Sum.inl (Sum.inr i)))) = _
    rw [MvPolynomial.rename_X]
    simp [fromCoordV]

set_option maxHeartbeats 800000 in
lemma zeroC (c : k) :
    (ringIso0 k L j a b D hs (coeff0 k L j a b D hs c)).val =
      Ideal.Quotient.mk _ (algebraMap k (AmbRing0 k L j) c) := by
  rw [coeff0, RingHom.comp_apply, ringIso0_base]
  change Ideal.Quotient.mk _ (loc0 k L j (MvPolynomial.rename Sum.inl (MvPolynomial.C c))) = _
  rw [MvPolynomial.rename_C]
  rfl

set_option maxHeartbeats 800000 in
lemma polyC (x : Q0 k L j a b D hs) :
    polyEquiv k L r j a b D hs (MvPolynomial.C x) = incQ k L r j a b D hs x := rfl

set_option maxHeartbeats 800000 in
lemma v0 (p : CoordV k r) :
    polyEquiv k L r j a b D hs
      (MvPolynomial.map (fixed (act0 k L j a b D hs)).subtype
        (MvPolynomial.map (ringIso0 k L j a b D hs).toRingHom
          (MvPolynomial.map (coeff0 k L j a b D hs) p))) =
      Ideal.Quotient.mk _ (fromCoordV k L r j p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C,MvPolynomial.map_C,MvPolynomial.map_C]
    change polyEquiv k L r j a b D hs (MvPolynomial.C
      (ringIso0 k L j a b D hs (coeff0 k L j a b D hs c)).val) = _
    rw [zeroC]
    change zeroProdFromMvPoly k a b D hs (MvPolynomial.C
      (Ideal.Quotient.mk (I0 k L j a b D hs) (algebraMap k (AmbRing0 k L j) c))) = _
    rw [zeroProdFromMvPoly, MvPolynomial.eval₂Hom_C]
    change Ideal.Quotient.mk _ (embedAmbRing0 k L r j (algebraMap k (AmbRing0 k L j) c)) = _
    rw [AlgHom.commutes, show fromCoordV k L r j (MvPolynomial.C c) =
      algebraMap k (AmbRing k L r j) c from AlgHom.commutes _ c]
  | add p q hp hq =>
    rw [(MvPolynomial.map (coeff0 k L j a b D hs)).map_add,
      (MvPolynomial.map (ringIso0 k L j a b D hs).toRingHom).map_add,
      (MvPolynomial.map (fixed (act0 k L j a b D hs)).subtype).map_add,
      (polyEquiv k L r j a b D hs).map_add,hp,hq]
    exact (((Ideal.Quotient.mk (IZ k L r j a b D hs)).comp
      (fromCoordV k L r j).toRingHom).map_add p q).symm
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,map_mul,map_mul,
      MvPolynomial.map_X,MvPolynomial.map_X,MvPolynomial.map_X,polyX]
    simp [fromCoordV,vVar]

set_option maxHeartbeats 800000 in
theorem product_overV (hj : 2*j ≤ L) (p : CoordV k r) :
    productRing k L r j a b D hs hj (MvPolynomial.map (coeff0 k L j a b D hs) p) =
      toV k L r j a b D hs p := by
  apply (ringIsoW k L r j a b D hs).injective
  let u := unordered k L r j a b D hs hj
  let f := fixedPoly (act0 k L j a b D hs) (permZ k L r j a b D hs hj)
    (polyEquiv k L r j a b D hs) (poly_perm k L r j a b D hs hj)
  let t := f ((MvPolynomial.mapEquiv (Fin r) (ringIso0 k L j a b D hs))
    (MvPolynomial.map (coeff0 k L j a b D hs) p))
  change ringIsoW k L r j a b D hs ((ringIsoW k L r j a b D hs).symm (u t)) = _
  rw [RingEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [vw]
  change shift k L r j a b D hs hj t.val = _
  have ht : t.val = Ideal.Quotient.mk _ (fromCoordV k L r j p) := v0 k L r j a b D hs p
  rw [ht]
  change Ideal.Quotient.mk _ (hermiteShiftAlgEquiv k L r j (fromCoordV k L r j p)) = _
  rw [hermiteShiftAlgEquiv_over_V]

end
end AstraHermite

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCartesian
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open GouDiscrIncidenceCodim Polynomial
namespace AstraHermite
noncomputable section

set_option maxHeartbeats 800000 in
lemma polyPush {k A : Type} [CommRing k] [CommRing A] (φ : k →+* A) (r : ℕ) :
    IsPushout (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin r) k))
      (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin r) A))
      (CommRingCat.ofHom (MvPolynomial.map φ)) := by
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun t => CommRingCat.ofHom (MvPolynomial.eval₂Hom t.inl.hom
      (fun i => t.inr.hom (MvPolynomial.X i)))) ?_ ?_ ?_⟩⟩
  · apply CommRingCat.hom_ext
    apply RingHom.ext; intro c
    exact (MvPolynomial.map_C φ c).symm
  · intro t
    apply CommRingCat.hom_ext
    ext c
    exact MvPolynomial.eval₂Hom_C _ _ _
  · intro t
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.eval₂Hom t.inl.hom _ (MvPolynomial.map φ (MvPolynomial.C c)) = _
      rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
      exact congrArg (fun f => CommRingCat.Hom.hom f c) t.condition
    · intro i
      change MvPolynomial.eval₂Hom t.inl.hom _ (MvPolynomial.map φ (MvPolynomial.X i)) = _
      rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
  · intro t m h₁ h₂
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change m.hom (MvPolynomial.C c) = MvPolynomial.eval₂Hom t.inl.hom _ (MvPolynomial.C c)
      rw [MvPolynomial.eval₂Hom_C]
      exact congrArg (fun f => CommRingCat.Hom.hom f c) h₁
    · intro i
      change m.hom (MvPolynomial.X i) = MvPolynomial.eval₂Hom t.inl.hom _ (MvPolynomial.X i)
      rw [MvPolynomial.eval₂Hom_X']
      have h := congrArg (fun f => CommRingCat.Hom.hom f (MvPolynomial.X i)) h₂
      change m.hom (MvPolynomial.map φ (MvPolynomial.X i)) = _ at h
      rw [MvPolynomial.map_X] at h
      exact h

variable (k : Type) [Field k] (L r j : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
set_option maxHeartbeats 800000 in
def vProj : AstraIncD1.Y_gwx (k := k) (L,r) ⟶ Spec (.of (CoordV k r)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inr).toRingHom)
set_option maxHeartbeats 800000 in
def toZero (hj : 2*j ≤ L) :
    AstraIncJ.I_gwx_j (L,r) a b D hs j ⟶ Spec (.of (GouGWXOnePointRealJ.R_Ij L a b D hs j)) :=
  Spec.map (CommRingCat.ofHom ((productRing k L r j a b D hs hj).toRingHom.comp MvPolynomial.C))

set_option maxHeartbeats 800000 in
theorem realCartesian (hj : 2*j ≤ L) :
    IsPullback (toZero k L r j a b D hs hj)
      (AstraIncJ.jI_gwx_j (L,r) a b D hs j ≫ AstraIncJ.qbar_gwx_j (L,r) a b D hs j ≫ vProj k L r)
      (Spec.map (CommRingCat.ofHom (coeff0 k L j a b D hs)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* CoordV k r))) := by
  unfold AstraIncJ.jI_gwx_j AstraIncJ.qbar_gwx_j vProj
  rw [← Spec.map_comp, ← Spec.map_comp]
  change IsPullback _ (Spec.map (CommRingCat.ofHom (toV k L r j a b D hs))) _ _
  apply isPullback_SpecMap_of_isPushout
  refine (polyPush (coeff0 k L j a b D hs) r).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (productRing k L r j a b D hs hj).toCommRingCatIso (by simp) (by simp) ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    rfl
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    exact RingHom.ext (product_overV k L r j a b D hs hj)

end
end AstraHermite

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraStrata
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open GouDiscrIncidenceCodim Polynomial AstraGWX GouGWXOnePointSheafComplex
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsSepClosed k] (L r : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)

include hb hdeg hD in
set_option maxHeartbeats 1400000 in
lemma ft_zero (j : ℕ) : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (coeff0 k L j a b D hs))) := by
  classical
  letI : Algebra (CoordX0 k L) (GouGWXOnePointRealJ.R_Pj L a b D hs j) :=
    (GouGWXOnePointRealD1.baseToQuot L a b D hs j).toAlgebra
  letI : Algebra (CoordX0 k L) (GouGWXOnePointRealJ.R_Pbarj L a b D hs j) :=
    (GouGWXOnePointRealJ.qBarjRingHom L a b D hs j).toAlgebra
  letI : Algebra (GouGWXOnePointRealJ.R_Pbarj L a b D hs j)
      (GouGWXOnePointRealJ.R_Pj L a b D hs j) :=
    (GouGWXOnePointRealJ.ϖBarjRingHom L a b D hs j).toAlgebra
  haveI : IsScalarTower (CoordX0 k L) (GouGWXOnePointRealJ.R_Pbarj L a b D hs j)
      (GouGWXOnePointRealJ.R_Pj L a b D hs j) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have htop : Algebra.adjoin (CoordX0 k L)
      (Set.range (GouGWXOnePointRealJ.xPj L a b D hs j)) = ⊤ := by
    rw [eq_top_iff]
    intro r htop_r
    clear htop_r
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : Ideal.Quotient.mk (GouGWXOnePointRealD1.incidencePolyIdeal0 L a b D hs j)
          (MvPolynomial.C c) = algebraMap (CoordX0 k L)
          (GouGWXOnePointRealJ.R_Pj L a b D hs j) (MvPolynomial.C c) := by
        change _ = GouGWXOnePointRealD1.baseToQuot L a b D hs j (MvPolynomial.C c)
        simp [GouGWXOnePointRealD1.baseToQuot]
      rw [hc]; exact Subalgebra.algebraMap_mem _ _
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add]; exact Subalgebra.add_mem _ h₁ h₂
    | mul_X p v hp =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ hp ?_
      rcases v with ℓ | ν
      · have hℓ : Ideal.Quotient.mk (GouGWXOnePointRealD1.incidencePolyIdeal0 L a b D hs j)
            (MvPolynomial.X (Sum.inl ℓ)) = algebraMap (CoordX0 k L)
            (GouGWXOnePointRealJ.R_Pj L a b D hs j) (MvPolynomial.X ℓ) := by
          change _ = GouGWXOnePointRealD1.baseToQuot L a b D hs j (MvPolynomial.X ℓ)
          simp [GouGWXOnePointRealD1.baseToQuot]
        rw [hℓ]; exact Subalgebra.algebraMap_mem _ _
      · exact Algebra.subset_adjoin ⟨ν, rfl⟩
  have hAC : (⊤ : Subalgebra (CoordX0 k L) (GouGWXOnePointRealJ.R_Pj L a b D hs j)).FG :=
    Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, htop⟩
  have hBC : (⊤ : Submodule (GouGWXOnePointRealJ.R_Pbarj L a b D hs j)
      (GouGWXOnePointRealJ.R_Pj L a b D hs j)).FG :=
    Module.finite_def.mp (GouGWXOnePointRealJ.finite_ϖBarjRingHom L a b D hs j)
  have hAB := fg_of_fg_of_fg (CoordX0 k L) (GouGWXOnePointRealJ.R_Pbarj L a b D hs j)
    (GouGWXOnePointRealJ.R_Pj L a b D hs j) hAC hBC (by
      exact Subtype.val_injective)
  have hq : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (GouGWXOnePointRealJ.qBarjRingHom L a b D hs j))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 ⟨hAB⟩
  have hloc : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (GouGWXOnePointRealJ.R_Pbarj L a b D hs j) (B0 k L j a b D hs)))) :=
    IsOpenImmersion.of_isLocalization (GouGWXOnePointRealJ.dPbarj L a b D hs j)
  have hC : LocallyOfFiniteType (aC k (Fin L)) := ftC k _
  have h : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap (GouGWXOnePointRealJ.R_Pbarj L a b D hs j)
        (B0 k L j a b D hs))) ≫
      Spec.map (CommRingCat.ofHom (GouGWXOnePointRealJ.qBarjRingHom L a b D hs j)) ≫ aC k (Fin L)) :=
    inferInstance
  unfold aC at h
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  exact h

set_option maxHeartbeats 1400000 in
theorem actualStrata (m : ℕ) (hm : 2*m ≤ L) (q : ℤ) :
    Sheaf.IsConstant (aff k (Fin r)).smallEtaleTopology
      ((DerivedCategory.homologyFunctor _ q).obj
        (R(pV k L r)_![ModuleCat.{1} Λ₂.{0}].obj ((sing Λ₂.{0} (aff k (Fin L ⊕ Fin r))).obj
          ((AstraIncComplex.realGWXMod2SimplexSheafComplex (L,r) a b D hs hb hdeg hD).F m)))) := by
  cases m with
  | zero => exact baseConstant k L r Λ₂.{0} q
  | succ j =>
    have : IsFinite (AstraIncJ.qbar_gwx_j (L,r) a b D hs (j+1)) :=
      AstraIncJ.isFinite_qbar_gwx_j (L,r) a b D hs (j+1) hb hdeg hD
    have : LocallyOfFiniteType (pV k L r) := ftV k L r
    have := ft_zero k L a b D hs hb hdeg hD (j+1)
    exact stratumUnit Λ₂.{0} (aC k (Fin r))
      (AstraIncJ.jI_gwx_j (L,r) a b D hs (j+1))
      (AstraIncJ.qbar_gwx_j (L,r) a b D hs (j+1))
      (pV k L r) (realCartesian k L r (j+1) a b D hs hm) q


end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraRealConsumer
section
section
open scoped ZeroObject
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open Polynomial AstraGWX GouGWXOnePointSheafComplex
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsSepClosed k] (L r K : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)
    [HasExt.{1} (Sheaf (aff k (Fin r)).smallEtaleTopology AddCommGrpCat.{1})]
set_option maxHeartbeats 1800000 in
theorem realInduction (hK : 2*(K+1) ≤ L)
    (h1 : ∀ F : Sheaf (aff k (Fin r)).smallEtaleTopology A₂.{0},
      Sheaf.IsConstant (aff k (Fin r)).smallEtaleTopology F →
      Subsingleton (Sheaf.H ((astraForget Λ₂.{0} (aff k (Fin r))).obj F) 1))
    (top : ∀ q : ℤ, 2*((L:ℤ)-K-2) < q → IsZero
      ((astraH A₂.{0} (pV k L r) q).obj (cokernel ((AstraIncComplex.realGWXMod2SimplexSheafComplex (L,r) a b D hs hb hdeg hD).d K)))) :
    ∀ q : ℤ, 2*(L:ℤ)-(K+1:ℕ) ≤ q → Sheaf.IsConstant (aff k (Fin r)).smallEtaleTopology
      ((astraH A₂.{0} (pV k L r) q).obj (kernel ((AstraIncComplex.realGWXMod2SimplexSheafComplex (L,r) a b D hs hb hdeg hD).d 0))) := by
  exact constantSimplex (AstraIncComplex.realGWXMod2SimplexSheafComplex (L,r) a b D hs hb hdeg hD)
    (pV k L r) L K h1 (fun j hj q => actualStrata k L r a b D hs hb hdeg hD j (by omega) q) top

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAfter
section
section
open scoped ZeroObject
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open Polynomial AstraGWX GouGWXOnePointSheafComplex
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (L r K : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)
set_option maxHeartbeats 1800000 in
theorem realAfterH1 (hK : 2*(K+1) ≤ L)
    (hn : (2 : k) ≠ 0)
    (top : ∀ q : ℤ, 2*((L:ℤ)-K-2) < q → IsZero
      ((astraH A₂.{0} (pV k L r) q).obj (cokernel ((AstraIncComplex.realGWXMod2SimplexSheafComplex (L,r) a b D hs hb hdeg hD).d K)))) :
    ∀ q : ℤ, 2*(L:ℤ)-(K+1:ℕ) ≤ q → Sheaf.IsConstant (aff k (Fin r)).smallEtaleTopology
      ((astraH A₂.{0} (pV k L r) q).obj (kernel ((AstraIncComplex.realGWXMod2SimplexSheafComplex (L,r) a b D hs hb hdeg hD).d 0))) := by
  refine realInduction k L r K a b D hs hb hdeg hD hK ?_ top
  intro F hf
  obtain ⟨M, ⟨e⟩⟩ := hf.mem_essImage
  let G := forget₂ (ModuleCat.{1} Λ₂.{0}) AddCommGrpCat.{1}
  have hadj := ModuleCat.forget₂CoinduceAdj.{1} Λ₂.{0}
  have : PreservesLimitsOfSize.{0,1} (ModuleCat.coinduce.{1} Λ₂.{0}) := hadj.rightAdjoint_preservesLimits
  have : (aff k (Fin r)).smallEtaleTopology.HasSheafCompose (ModuleCat.coinduce.{1} Λ₂.{0}) :=
    hasSheafCompose_of_preservesLimitsOfSize _
  have : (aff k (Fin r)).smallEtaleTopology.PreservesSheafification G :=
    Sheaf.preservesSheafification_of_adjunction _ hadj
  let i := (astraForget Λ₂.{0} (aff k (Fin r))).mapIso e.symm ≪≫
    (constantCommuteCompose (aff k (Fin r)).smallEtaleTopology G).app M
  exact @Equiv.subsingleton _ _ ((Sheaf.functorH _ 1).mapIso i).addCommGroupIsoToAddEquiv.toEquiv
    (AstraKummer.allH1 k r Λ₂.{0} M (n := 2) (by simpa using hn)
      (by apply Λ₂EquivZMod2.injective; rw [map_natCast, map_zero]; exact ZMod.natCast_self 2))

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDim
section
section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open Polynomial MvPolynomial
open GouGWXOnePointRealD1 GouGWXOnePointRealJ

namespace AstraDim

section IncidenceDim

variable {k : Type} [Field k]
variable (L : ℕ) {s : ℕ} (a b : Fin s → Polynomial k) (D : Polynomial k) (hs : 1 ≤ s)



theorem injective_ϖjRingHom (j : ℕ) :
    Function.Injective (ϖjRingHom (k := k) L a b D hs j) := by
  intro z₁ z₂ h
  obtain ⟨⟨r₁, s₁⟩, hz₁⟩ := IsLocalization.surj (Submonoid.powers (dPbarj L a b D hs j)) z₁
  obtain ⟨⟨r₂, s₂⟩, hz₂⟩ := IsLocalization.surj (Submonoid.powers (dPbarj L a b D hs j)) z₂
  obtain ⟨n₁, hn₁⟩ := s₁.2
  obtain ⟨n₂, hn₂⟩ := s₂.2
  dsimp only at hz₁ hz₂
  rw [← hn₁] at hz₁
  rw [← hn₂] at hz₂
  change z₁ * algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j) ((dPbarj L a b D hs j) ^ n₁) =
    algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j) r₁ at hz₁
  change z₂ * algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j) ((dPbarj L a b D hs j) ^ n₂) =
    algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j) r₂ at hz₂
  rw [map_pow] at hz₁ hz₂
  have hdiff : algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)
      (ϖBarjRingHom L a b D hs j (r₁ * (dPbarj L a b D hs j) ^ n₂ - r₂ * (dPbarj L a b D hs j) ^ n₁)) = 0 := by
    rw [← ϖjRingHom_algebraMap, map_sub, map_mul, map_mul, map_pow, map_pow, map_sub,
      map_mul, map_mul, map_pow, map_pow]
    have h1 := congrArg (ϖjRingHom L a b D hs j) hz₁
    have h2 := congrArg (ϖjRingHom L a b D hs j) hz₂
    rw [map_mul, map_pow] at h1 h2
    rw [← h1, ← h2, h]
    ring
  obtain ⟨⟨c, ⟨m, rfl⟩⟩, hc⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (dPj L a b D hs j)) (R_Uj L a b D hs j) _).mp hdiff
  dsimp only at hc
  have hbar : (dPbarj L a b D hs j) ^ m *
      (r₁ * (dPbarj L a b D hs j) ^ n₂ - r₂ * (dPbarj L a b D hs j) ^ n₁) = 0 := by
    apply Subtype.ext
    simpa [ϖBarjRingHom, dPbarj] using hc
  have hloc0 : algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j)
      (r₁ * (dPbarj L a b D hs j) ^ n₂ - r₂ * (dPbarj L a b D hs j) ^ n₁) = 0 := by
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (dPbarj L a b D hs j)) (R_Ij L a b D hs j)]
    exact ⟨⟨(dPbarj L a b D hs j) ^ m, ⟨m, rfl⟩⟩, hbar⟩
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← hz₁, ← hz₂] at hloc0
  have hunit : IsUnit ((algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j)
      (dPbarj L a b D hs j)) ^ (n₁ + n₂)) :=
    (IsLocalization.Away.algebraMap_isUnit (dPbarj L a b D hs j)).pow (n₁ + n₂)
  have hprod : (algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j)
      (dPbarj L a b D hs j)) ^ (n₁ + n₂) * (z₁ - z₂) = 0 := by
    rw [pow_add]
    linear_combination hloc0
  exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hprod)



theorem ringKrullDim_R_Ij_eq_R_Uj (j : ℕ) :
    ringKrullDim (R_Ij (k := k) L a b D hs j) = ringKrullDim (R_Uj (k := k) L a b D hs j) :=
  (GouDiscrIncidenceCodim.ringKrullDim_eq_of_isIntegral_of_injective
    (ϖjRingHom L a b D hs j)
    (injective_ϖjRingHom L a b D hs j)
    (RingHom.IsIntegral.of_finite (finite_ϖjRingHom L a b D hs j))).symm


lemma mk_diagProd0_eq_dPj (j : ℕ) :
    Ideal.Quotient.mk (incidencePolyIdeal0 (k := k) L a b D hs j)
      (GouDiscrIncidenceCodim.diagProd0 k L j) = dPj (k := k) L a b D hs j := by
  rw [GouDiscrIncidenceCodim.diagProd0, dPj, map_prod]
  refine Finset.prod_congr ?_ fun p _ ↦ by
    simp [xPj]
  ext ⟨a₁, a₂⟩
  simp [GouDiscrIncidenceCodim.diagPairs, Finset.mem_offDiag]



def ambRing0ToRUj (j : ℕ) :
    GouDiscrIncidenceCodim.AmbRing0 k L j →+* R_Uj (k := k) L a b D hs j :=
  IsLocalization.Away.lift (GouDiscrIncidenceCodim.diagProd0 k L j)
    (g := (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)).comp
      (Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs j)))
    (by
      change IsUnit (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)
        (Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs j)
          (GouDiscrIncidenceCodim.diagProd0 k L j)))
      rw [mk_diagProd0_eq_dPj]
      exact IsLocalization.Away.algebraMap_isUnit (dPj L a b D hs j))

lemma ambRing0ToRUj_algebraMap (j : ℕ) (p : AmbPoly0 k L j) :
    ambRing0ToRUj L a b D hs j (algebraMap (AmbPoly0 k L j) (GouDiscrIncidenceCodim.AmbRing0 k L j) p) =
      algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)
        (Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs j) p) :=
  IsLocalization.Away.lift_eq (GouDiscrIncidenceCodim.diagProd0 k L j) _ p


theorem ambRing0ToRUj_surjective (j : ℕ) :
    Function.Surjective (ambRing0ToRUj (k := k) L a b D hs j) := by
  intro z
  obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (dPj L a b D hs j)) z
  obtain ⟨n, hn⟩ := s.2
  dsimp only at hz
  rw [← hn] at hz
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  let invDiag : GouDiscrIncidenceCodim.AmbRing0 k L j :=
    IsLocalization.mk' (GouDiscrIncidenceCodim.AmbRing0 k L j) 1
      (⟨(GouDiscrIncidenceCodim.diagProd0 k L j) ^ n, ⟨n, rfl⟩⟩ :
        Submonoid.powers (GouDiscrIncidenceCodim.diagProd0 k L j))
  refine ⟨algebraMap (AmbPoly0 k L j) (GouDiscrIncidenceCodim.AmbRing0 k L j) p * invDiag, ?_⟩
  have hunit : IsUnit ((algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (dPj L a b D hs j)) ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit (dPj L a b D hs j)).pow n
  have hinv_eq : ambRing0ToRUj L a b D hs j invDiag *
      (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (dPj L a b D hs j)) ^ n = 1 := by
    have hmk : invDiag * algebraMap (AmbPoly0 k L j) (GouDiscrIncidenceCodim.AmbRing0 k L j)
        ((GouDiscrIncidenceCodim.diagProd0 k L j) ^ n) = 1 := by
      rw [mul_comm]
      exact (IsLocalization.mk'_spec' (GouDiscrIncidenceCodim.AmbRing0 k L j) 1
        (⟨(GouDiscrIncidenceCodim.diagProd0 k L j) ^ n, ⟨n, rfl⟩⟩ :
          Submonoid.powers (GouDiscrIncidenceCodim.diagProd0 k L j))).trans (map_one _)
    have hmap := congrArg (ambRing0ToRUj L a b D hs j) hmk
    rw [map_mul, map_one, ambRing0ToRUj_algebraMap, map_pow, mk_diagProd0_eq_dPj, map_pow] at hmap
    exact hmap
  rw [map_mul, ambRing0ToRUj_algebraMap]
  apply hunit.mul_right_cancel
  calc algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)
          (Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs j) p) *
          ambRing0ToRUj L a b D hs j invDiag *
          (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (dPj L a b D hs j)) ^ n
      = algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)
          (Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs j) p) *
          (ambRing0ToRUj L a b D hs j invDiag *
            (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (dPj L a b D hs j)) ^ n) := by ring
    _ = algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)
          (Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs j) p) := by rw [hinv_eq, mul_one]
    _ = z * (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (dPj L a b D hs j)) ^ n := by
          rw [← map_pow, hz]

lemma map_Fpoly0Poly_eq_Fpoly0 (j : ℕ) (i : Fin s) :
    (Fpoly0Poly (k := k) (L := L) (j := j) a b i).map
      (algebraMap (AmbPoly0 k L j) (GouDiscrIncidenceCodim.AmbRing0 k L j)) =
      GouDiscrIncidenceCodim.Fpoly0 k (L := L) (j := j) a b i := by
  simp only [Fpoly0Poly, GouDiscrIncidenceCodim.Fpoly0, Wpoly0Poly, GouDiscrIncidenceCodim.Wpoly0,
    GouDiscrIncidenceCodim.wVar0, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sum,
    Polynomial.map_monomial, Polynomial.map_map]
  rfl





theorem incidenceIdealSlice0_le_ker_ambRing0ToRUj (j : ℕ) :
    GouDiscrIncidenceCodim.incidenceIdealSlice0 k (L := L) (j := j) a b D hs ≤
      RingHom.ker (ambRing0ToRUj (k := k) L a b D hs j) := by
  rw [GouDiscrIncidenceCodim.incidenceIdealSlice0, iSup_le_iff]
  intro ν z hz
  rw [RingHom.mem_ker]
  let g := GouDiscrIncidenceCodim.diagProd0 k L j
  let loc := algebraMap (AmbPoly0 k L j) (GouDiscrIncidenceCodim.AmbRing0 k L j)
  obtain ⟨⟨p, ⟨_, ⟨n, rfl⟩⟩⟩, hpz⟩ := IsLocalization.surj (Submonoid.powers g) z
  dsimp only at hpz
  have hp_mem : loc p ∈
      (⨅ i : Fin s, Ideal.span
        {(GouDiscrIncidenceCodim.Fpoly0 k (L := L) (j := j) a b i).eval (GouDiscrIncidenceCodim.xVar0 k ν),
         (GouDiscrIncidenceCodim.Fpoly0 k (L := L) (j := j) a b i).derivative.eval (GouDiscrIncidenceCodim.xVar0 k ν)}) ⊓
      Ideal.span
        {(D.map (algebraMap k _)).eval (GouDiscrIncidenceCodim.xVar0 k ν),
         (GouDiscrIncidenceCodim.Fpoly0 k (L := L) (j := j) a b ⟨0, hs⟩).eval (GouDiscrIncidenceCodim.xVar0 k ν)} := by
    rw [← hpz]
    exact Ideal.mul_mem_right _ _ hz
  have hclear : ∀ (I : Ideal (AmbPoly0 k L j)), loc p ∈ Ideal.map loc I →
      ∃ m : ℕ, g ^ m * p ∈ I := by
    intro I hI
    obtain ⟨⟨⟨q, hq⟩, ⟨_, ⟨m, rfl⟩⟩⟩, hmq⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g)
        (GouDiscrIncidenceCodim.AmbRing0 k L j)).mp hI
    dsimp only at hmq
    have hdiff0 : loc (g ^ m * p - q) = 0 := by
      rw [map_sub, map_mul]
      exact sub_eq_zero.mpr (by simpa [mul_comm] using hmq)
    obtain ⟨⟨_, ⟨m', rfl⟩⟩, hm'⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers g)
        (GouDiscrIncidenceCodim.AmbRing0 k L j) _).mp hdiff0
    dsimp only at hm'
    refine ⟨m' + m, ?_⟩
    have heq : g ^ (m' + m) * p = g ^ m' * q := by
      rw [pow_add, mul_assoc]
      exact sub_eq_zero.mp (by simpa [mul_sub] using hm')
    rw [heq]
    exact Ideal.mul_mem_left _ _ hq
  have hmem_F : ∀ i : Fin s, ∃ m : ℕ, g ^ m * p ∈
      Ideal.span (Set.insert
        ((Fpoly0Poly (k := k) (L := L) (j := j) a b i).eval (MvPolynomial.X (Sum.inr ν)))
        {(Fpoly0Poly (k := k) (L := L) (j := j) a b i).derivative.eval (MvPolynomial.X (Sum.inr ν))}) := by
    intro i
    apply hclear
    have h1 : loc p ∈ Ideal.span
        {(GouDiscrIncidenceCodim.Fpoly0 k (L := L) (j := j) a b i).eval (GouDiscrIncidenceCodim.xVar0 k ν),
         (GouDiscrIncidenceCodim.Fpoly0 k (L := L) (j := j) a b i).derivative.eval (GouDiscrIncidenceCodim.xVar0 k ν)} :=
      Ideal.mem_iInf.mp hp_mem.1 i
    have hev1 : loc ((Fpoly0Poly (k := k) (L := L) (j := j) a b i).eval (MvPolynomial.X (Sum.inr ν))) =
        (GouDiscrIncidenceCodim.Fpoly0 k (L := L) (j := j) a b i).eval (GouDiscrIncidenceCodim.xVar0 k ν) := by
      rw [← map_Fpoly0Poly_eq_Fpoly0, Polynomial.eval_map]
      exact Polynomial.hom_eval₂ (Fpoly0Poly (k := k) (L := L) (j := j) a b i) (RingHom.id _) loc _
    have hev2 : loc ((Fpoly0Poly (k := k) (L := L) (j := j) a b i).derivative.eval (MvPolynomial.X (Sum.inr ν))) =
        (GouDiscrIncidenceCodim.Fpoly0 k (L := L) (j := j) a b i).derivative.eval (GouDiscrIncidenceCodim.xVar0 k ν) := by
      rw [← map_Fpoly0Poly_eq_Fpoly0, Polynomial.derivative_map, Polynomial.eval_map]
      exact Polynomial.hom_eval₂ (Fpoly0Poly (k := k) (L := L) (j := j) a b i).derivative (RingHom.id _) loc _
    have hmap_eq : Ideal.map loc (Ideal.span (Set.insert
        ((Fpoly0Poly (k := k) (L := L) (j := j) a b i).eval (MvPolynomial.X (Sum.inr ν)))
        {(Fpoly0Poly (k := k) (L := L) (j := j) a b i).derivative.eval (MvPolynomial.X (Sum.inr ν))})) =
        Ideal.span
          {(GouDiscrIncidenceCodim.Fpoly0 k (L := L) (j := j) a b i).eval (GouDiscrIncidenceCodim.xVar0 k ν),
           (GouDiscrIncidenceCodim.Fpoly0 k (L := L) (j := j) a b i).derivative.eval (GouDiscrIncidenceCodim.xVar0 k ν)} := by
      rw [Ideal.map_span]; congr 1; ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hx with rfl | rfl
        · left; exact hev1
        · right; exact hev2
      · rintro (rfl | rfl)
        · exact ⟨_, Or.inl rfl, hev1⟩
        · exact ⟨_, Or.inr rfl, hev2⟩
    rwa [hmap_eq]
  have hmem_D : ∃ m : ℕ, g ^ m * p ∈
      Ideal.span (Set.insert
        ((D.map (MvPolynomial.C : k →+* AmbPoly0 k L j)).eval (MvPolynomial.X (Sum.inr ν)))
        {(Fpoly0Poly (k := k) (L := L) (j := j) a b ⟨0, hs⟩).eval (MvPolynomial.X (Sum.inr ν))}) := by
    apply hclear
    have h1 : loc p ∈ Ideal.span
        {(D.map (algebraMap k _)).eval (GouDiscrIncidenceCodim.xVar0 k ν),
         (GouDiscrIncidenceCodim.Fpoly0 k (L := L) (j := j) a b ⟨0, hs⟩).eval (GouDiscrIncidenceCodim.xVar0 k ν)} :=
      hp_mem.2
    have hev1 : loc ((D.map (MvPolynomial.C : k →+* AmbPoly0 k L j)).eval (MvPolynomial.X (Sum.inr ν))) =
        (D.map (algebraMap k _)).eval (GouDiscrIncidenceCodim.xVar0 k ν) := by
      rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
      rfl
    have hev2 : loc ((Fpoly0Poly (k := k) (L := L) (j := j) a b ⟨0, hs⟩).eval (MvPolynomial.X (Sum.inr ν))) =
        (GouDiscrIncidenceCodim.Fpoly0 k (L := L) (j := j) a b ⟨0, hs⟩).eval (GouDiscrIncidenceCodim.xVar0 k ν) := by
      rw [← map_Fpoly0Poly_eq_Fpoly0, Polynomial.eval_map]
      exact Polynomial.hom_eval₂ (Fpoly0Poly (k := k) (L := L) (j := j) a b ⟨0, hs⟩) (RingHom.id _) loc _
    have hmap_eq : Ideal.map loc (Ideal.span (Set.insert
        ((D.map (MvPolynomial.C : k →+* AmbPoly0 k L j)).eval (MvPolynomial.X (Sum.inr ν)))
        {(Fpoly0Poly (k := k) (L := L) (j := j) a b ⟨0, hs⟩).eval (MvPolynomial.X (Sum.inr ν))})) =
        Ideal.span
          {(D.map (algebraMap k _)).eval (GouDiscrIncidenceCodim.xVar0 k ν),
           (GouDiscrIncidenceCodim.Fpoly0 k (L := L) (j := j) a b ⟨0, hs⟩).eval (GouDiscrIncidenceCodim.xVar0 k ν)} := by
      rw [Ideal.map_span]; congr 1; ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hx with rfl | rfl
        · left; exact hev1
        · right; exact hev2
      · rintro (rfl | rfl)
        · exact ⟨_, Or.inl rfl, hev1⟩
        · exact ⟨_, Or.inr rfl, hev2⟩
    rwa [hmap_eq]
  choose mF hmF using hmem_F
  obtain ⟨mD, hmD⟩ := hmem_D
  let M : ℕ := max (Finset.univ.sup mF) mD
  have hMp_in : g ^ M * p ∈ markIdeal0Poly (k := k) L a b D hs j ν := by
    refine ⟨Ideal.mem_iInf.mpr fun i ↦ ?_, ?_⟩
    · have hle : mF i ≤ M := le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_left _ _)
      have hpow : g ^ M * p = g ^ (M - mF i) * (g ^ mF i * p) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [hpow]
      exact Ideal.mul_mem_left _ _ (hmF i)
    · have hle : mD ≤ M := le_max_right _ _
      have hpow : g ^ M * p = g ^ (M - mD) * (g ^ mD * p) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [hpow]
      exact Ideal.mul_mem_left _ _ hmD
  have hMp_inc : g ^ M * p ∈ incidencePolyIdeal0 (k := k) L a b D hs j :=
    Ideal.mem_iSup_of_mem ν hMp_in
  have hMp_zero : ambRing0ToRUj L a b D hs j (loc (g ^ M * p)) = 0 := by
    rw [ambRing0ToRUj_algebraMap, (Ideal.Quotient.eq_zero_iff_mem).mpr hMp_inc, map_zero]
  rw [map_mul, map_mul, ← hpz, map_mul] at hMp_zero
  have hunit : IsUnit (ambRing0ToRUj L a b D hs j (loc (g ^ M)) *
      ambRing0ToRUj L a b D hs j (loc (g ^ n))) := by
    have hg_u : IsUnit (ambRing0ToRUj L a b D hs j (loc g)) := by
      dsimp only [loc, g]
      rw [ambRing0ToRUj_algebraMap, mk_diagProd0_eq_dPj]
      exact IsLocalization.Away.algebraMap_isUnit (dPj L a b D hs j)
    rw [map_pow, map_pow, map_pow, map_pow]
    exact (hg_u.pow M).mul (hg_u.pow n)
  have hmul0 : (ambRing0ToRUj L a b D hs j (loc (g ^ M)) * ambRing0ToRUj L a b D hs j (loc (g ^ n))) *
      ambRing0ToRUj L a b D hs j z = 0 := by
    linear_combination hMp_zero
  exact hunit.mul_right_eq_zero.mp hmul0


theorem ringKrullDim_R_Uj_le_ambRing0_quot (j : ℕ) :
    ringKrullDim (R_Uj (k := k) L a b D hs j) ≤
      ringKrullDim (GouDiscrIncidenceCodim.AmbRing0 k L j ⧸
        GouDiscrIncidenceCodim.incidenceIdealSlice0 k (L := L) (j := j) a b D hs) := by
  let ψ := Ideal.Quotient.lift
    (GouDiscrIncidenceCodim.incidenceIdealSlice0 k (L := L) (j := j) a b D hs)
    (ambRing0ToRUj L a b D hs j)
    (fun z hz ↦ incidenceIdealSlice0_le_ker_ambRing0ToRUj L a b D hs j hz)
  have hψ_surj : Function.Surjective ψ := by
    intro y
    obtain ⟨x, rfl⟩ := ambRing0ToRUj_surjective L a b D hs j y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  exact GouDiscrIncidenceCodim.ringKrullDim_le_of_surjective ψ hψ_surj




theorem topologicalKrullDim_I_gwx_j_le
    (hcop : ∀ t : Fin s, IsCoprime (a t) (b t)) (hD : D ≠ 0)
    (j : ℕ) (hjL : 2 * j ≤ L) :
    topologicalKrullDim (Spec (.of (R_Ij (k := k) L a b D hs j))) ≤ ((L - j : ℕ) : WithBot ℕ∞) := by
  change topologicalKrullDim (PrimeSpectrum (R_Ij L a b D hs j)) ≤ _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_R_Ij_eq_R_Uj]
  calc ringKrullDim (R_Uj L a b D hs j)
      ≤ ringKrullDim (GouDiscrIncidenceCodim.AmbRing0 k L j ⧸
          GouDiscrIncidenceCodim.incidenceIdealSlice0 k (L := L) (j := j) a b D hs) :=
        ringKrullDim_R_Uj_le_ambRing0_quot L a b D hs j
    _ = ringKrullDim (GouDiscrIncidenceCodim.AmbRing0 k L j ⧸
          (GouDiscrIncidenceCodim.incidenceIdealSlice0 k (L := L) (j := j) a b D hs).radical) :=
        (GouDiscrIncidenceCodim.ringKrullDim_quotient_radical _).symm
    _ ≤ ((L - j : ℕ) : WithBot ℕ∞) :=
        GouDiscrIncidenceCodim.dim_zeroSlice_incidence_le k hjL a b D hs hcop hD

end IncidenceDim
end AstraDim

end
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraClosed
section
section
open scoped ZeroObject
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open Polynomial AstraGWX GouGWXOnePointSheafComplex
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (L r K : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)
set_option maxHeartbeats 1800000 in
theorem realConstant (hK : 2*(K+2) ≤ L)
    (hn : (2 : k) ≠ 0)
    (hcop : ∀ t : Fin s, IsCoprime (a t) (b t)) :
    ∀ q : ℤ, 2*(L:ℤ)-(K+1:ℕ) ≤ q → Sheaf.IsConstant (aff k (Fin r)).smallEtaleTopology
      ((astraH A₂.{0} (pV k L r) q).obj (kernel ((AstraIncComplex.realGWXMod2SimplexSheafComplex (L,r) a b D hs hb hdeg hD).d 0))) := by
  refine realAfterH1 k L r K a b D hs hb hdeg hD (by omega) hn ?_
  intro q hq
  have : IsFinite (AstraIncJ.qbar_gwx_j (L,r) a b D hs (K+2)) :=
    AstraIncJ.isFinite_qbar_gwx_j (L,r) a b D hs (K+2) hb hdeg hD
  have : LocallyOfFiniteType (pV k L r) := ftV k L r
  have := ft_zero k L a b D hs hb hdeg hD (K+2)
  exact relativeSupportZero Λ₂.{0} (AstraIncJ.jI_gwx_j (L,r) a b D hs (K+2))
    (AstraIncJ.qbar_gwx_j (L,r) a b D hs (K+2)) (pV k L r)
    (realCartesian k L r (K+2) a b D hs hK)
    (cokernel ((AstraIncComplex.realGWXMod2SimplexSheafComplex (L,r) a b D hs hb hdeg hD).d K))
    (L-(K+2)) (AstraDim.topologicalKrullDim_I_gwx_j_le L a b D hs hcop hD (K+2) hK)
    (fun u h => cokerOff (L,r) a b D hs hb hdeg hD K u h) q (by omega)

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraW
section
section
open scoped ZeroObject AlgebraicGeometry.Etale CategoryTheory.MonoidalCategory CategoryTheory.Functor
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open Polynomial AstraGWX GouGWXOnePointSheafComplex
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (L r K : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)
set_option maxHeartbeats 1800000 in
theorem realW (hK : 2*(K+2) ≤ L)
    (hn : (2 : k) ≠ 0)
    (hcop : ∀ t : Fin s, IsCoprime (a t) (b t)) :
    ∀ q : ℤ, 2*(L:ℤ)-(K+1:ℕ) ≤ q → Sheaf.IsConstant (aff k (Fin r)).smallEtaleTopology
      ((astraH A₂.{0} (pV k L r) q).obj (((W (L,r) a b D hs hb hdeg hD).ι)_!open[A₂.{0}].obj (𝟙_ _))) := by
  intro q hq
  obtain ⟨N,⟨e⟩⟩ := (realConstant k L r K a b D hs hb hdeg hD hK hn hcop q hq).mem_essImage
  exact ⟨N,⟨e ≪≫ (astraH A₂.{0} (pV k L r) q).mapIso (kernelW (L,r) a b D hs hb hdeg hD)⟩⟩

section
omit [IsAlgClosed k]
set_option maxHeartbeats 1800000 in
def origin : Spec (.of k) ⟶ aff k (Fin r) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin r => (0:k))))
set_option maxHeartbeats 1800000 in
def zeroMap : aff k (Fin L) ⟶ aff k (Fin L ⊕ Fin r) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim (fun i : Fin L => MvPolynomial.X i) (fun _ : Fin r => 0))))
set_option maxHeartbeats 1800000 in
theorem zeroSquare :
    IsPullback (zeroMap k L r) (aC k (Fin L)) (pV k L r) (origin k r) := by
  refine IsPullback.of_right ?_ ?_ (affineCartesian k L r)
  · have h : zeroMap k L r ≫ pW k L r = 𝟙 _ := by
      unfold zeroMap pW
      rw [← Spec.map_comp, ← Spec.map_id]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext <;> intro i <;> simp
    have g : origin k r ≫ aC k (Fin r) = 𝟙 _ := by
      unfold origin aC
      rw [← Spec.map_comp, ← Spec.map_id]
      apply congrArg Spec.map
      ext; simp
    rw [h,g]
    exact IsPullback.id_horiz _
  · unfold zeroMap pV aC origin
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp

end
end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraZeroBC
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open Polynomial AstraGWX GouGWXOnePointSheafComplex
open scoped AlgebraicGeometry.Etale MonoidalCategory CategoryTheory.Functor
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] (L r : ℕ)
set_option maxHeartbeats 2000000 in
instance compactC : HasCompactification (aC k (Fin L)) := by
  have := ftC k (Fin L)
  exact HasCompactification.of_isQuasiAffine _
set_option maxHeartbeats 2000000 in
def zeroIdentification (O : (aff k (Fin L ⊕ Fin r)).Opens) (q : ℤ) :
    (origin k r)^*[A₂.{0}].obj ((astraH A₂.{0} (pV k L r) q).obj
      ((O.ι)_!open[A₂.{0}].obj (𝟙_ _))) ≅
      (astraH A₂.{0} (aC k (Fin L)) q).obj
        (((zeroMap k L r ⁻¹ᵁ O).ι)_!open[A₂.{0}].obj (𝟙_ _)) := by
  let A := A₂.{0}
  let z := zeroMap k L r
  let x := origin k r
  let p := aC k (Fin L)
  let sq := zeroSquare k L r
  have := wave3_narrow_isIso_rightDerivedLowerShriekBaseChangeMap Λ₂.{0} sq
  let F := (O.ι)_!open[A].obj (𝟙_ _)
  let e := (asIso (rightDerivedLowerShriekBaseChangeMap Λ₂.{0} sq)).app ((sing Λ₂.{0} _).obj F)
  let K := R(pV k L r)_![A].obj ((sing Λ₂.{0} _).obj F)
  let s := isPullback_morphismRestrict z O
  have := Etale.isIso_openImmersionLowerShriekBaseChangeMap A s
  let t := (asIso (Etale.openImmersionLowerShriekBaseChangeMap A s.toCommSq)).app (𝟙_ _)
  exact (((x)^*[A]).mapDerivedCategoryHomologyFunctorIso q).app K ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso
      ((leftDerivedUpperStarIsoMapDerivedCategory A x).app K).symm ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso e ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso
      (R(p)_![A].mapIso
        ((leftDerivedUpperStarIsoMapDerivedCategory A z).app _ ≪≫
         (((z)^*[A]).mapDerivedCategorySingleFunctor 0).app _ ≪≫
         (sing Λ₂.{0} _).mapIso (t.symm ≪≫
           ((z ⁻¹ᵁ O).ι)_!open[A].mapIso (Functor.Monoidal.εIso (z ∣_ O)^*[A]).symm)))

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAmplitude
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] (r : ℕ)
set_option maxHeartbeats 1600000 in
lemma dimV : topologicalKrullDim (aff k (Fin r)) = (r : WithBot ℕ∞) := by
  change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin r) k)) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k)]
  simp
variable (Λ : Type 1) [CommRing Λ] [Finite Λ]
    (K : DerivedCategory (Sheaf (aff k (Fin r)).smallEtaleTopology (ModuleCat.{1} Λ))) (n : ℤ)
set_option maxHeartbeats 1600000 in
lemma geV (hk : K.IsGE n) :
    (R(aC k (Fin r))_![ModuleCat.{1} Λ].obj K).IsGE n := by
  let c := HasCompactification.compactification (aC k (Fin r))
  have : (D((c.i)_!open[ModuleCat.{1} Λ]).obj K).IsGE n :=
    ((c.i)_!open[ModuleCat.{1} Λ]).isGE_mapDerivedCategory_obj K n
  exact isGE_rightDerivedLowerStar_obj Λ c.g _ n
set_option maxHeartbeats 1600000 in
lemma leV (hk : K.IsLE n) :
    (R(aC k (Fin r))_![ModuleCat.{1} Λ].obj K).IsLE (n + 2*(r:ℤ)) := by
  have := AstraGWX.ftC k (Fin r)
  obtain ⟨T,g,j,hg,hj,he,hden,hd⟩ := exists_dense_compactification (aC k (Fin r))
  let c : Compactification (aC k (Fin r)) := ⟨T,g,j,he.symm,hg,hj⟩
  have : (D((j)_!open[ModuleCat.{1} Λ]).obj K).IsLE n :=
    ((j)_!open[ModuleCat.{1} Λ]).isLE_mapDerivedCategory_obj K n
  have hΛ : IsAddTorsion Λ := isAddTorsion_of_finite
  have : (Rf_!(c)[ModuleCat.{1} Λ].obj K).IsLE (n + 2*(r:ℤ)) := isLE_rightDerivedLowerStar_obj Λ hΛ g (𝟙 _) g (Category.comp_id _) r
    (hd.trans (dimV k r)).le (D((j)_!open[ModuleCat.{1} Λ]).obj K) n
  exact DerivedCategory.TStructure.t.isLE_of_iso ((rightDerivedLowerShriekIso Λ c).app K) _


end
end AstraHermite

end
end
