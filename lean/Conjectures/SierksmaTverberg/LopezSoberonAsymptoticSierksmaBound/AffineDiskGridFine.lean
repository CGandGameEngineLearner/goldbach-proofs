import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskGridCellSlant
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskGridSuspension
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskPartitions
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineMixedNaturality
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.CharacterFourier
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.EquivariantStarApproximation
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.OrderedJoinComplex
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.SingleSupportedPrime
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.UniformTupleCupProduct

/-
Adapted from Pablo Soberón's formalization of A. Lopez and P. Soberón,
Asymptotically sharp bounds for the number of Tverberg partitions, arXiv:2612.22686.
SPDX-License-Identifier: Apache-2.0
License: https://www.apache.org/licenses/LICENSE-2.0
Source and license at the exact revision:
https://github.com/psoberon-math/asymptotic-sierksma-lean/tree/1709524d166daa31cb7108233faaafb819f62c0e
Each named section corresponds to the source file of that name in AsymptoticSierksma.
Changed module boundaries, library interfaces, selected proofs and instances for
the 4.36 environment. The quantitative prime input is furnished separately by
the public SubfishMediumPnt theorem. Only the affine lower bounds are targeted.
-/

/-! ### AffineMovingCarry -/
section PortAffineMovingCarry
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The explicit least-lift scalar correction on one edge. -/
def carryTupleScaleCorrection {V : Type*} (p : ℕ) (t : ZMod p) (b : V → ZMod p) :
    TupleCochain (ZMod p) V 1 := fun c=>liftScaleCorrection p t (b (c 0)-b (c 1))

theorem carryTupleScaleCorrection_coboundary {V : Type*} (p : ℕ) [Fact p.Prime]
    (t : ZMod p) (b : V → ZMod p) :
    tupleCoboundary (ZMod p) V 1 (carryTupleScaleCorrection p t b)=
      carryTupleFactor p (fun v=>t*b v)-t • carryTupleFactor p b := by
  funext c
  have h := carry_scale_coboundary p t (b (c 0)) (b (c 1)) (b (c 2))
  convert h using 1 <;>
    norm_num [tupleCoboundary,carryTupleScaleCorrection,carryTupleFactor,
      Fin.sum_univ_succ,Fin.succAbove,Pi.smul_apply,smul_eq_mul] <;> ring

/-- Varying a character-equivariant label and scaling its basic character both
have explicit corrections; this is their sum on actual edges. -/
def carryTupleCharacterCorrection {V : Type*} (p : ℕ) (t : ZMod p)
    (b a : V → ZMod p) : TupleCochain (ZMod p) V 1 :=
  carryTupleCorrection p (fun v=>t*b v) a + carryTupleScaleCorrection p t b

theorem carryTupleCharacterCorrection_coboundary {V : Type*} (p : ℕ) [Fact p.Prime]
    (t : ZMod p) (b a : V → ZMod p) :
    tupleCoboundary (ZMod p) V 1 (carryTupleCharacterCorrection p t b a)=
      carryTupleFactor p a-t • carryTupleFactor p b := by
  rw [carryTupleCharacterCorrection,map_add,carryTupleCorrection_coboundary,
    carryTupleScaleCorrection_coboundary]
  abel

/-- The scalar correction is invariant under any common color translation. -/
theorem carryTupleScaleCorrection_invariant {G V : Type*} [Group G] [MulAction G V]
    (p : ℕ) (χ : G → ZMod p) (t : ZMod p) (b : V → ZMod p)
    (hb : ∀g v,b (g • v)=b v+χ g) : TupleInvariant G (carryTupleScaleCorrection p t b) := by
  intro g c
  change liftScaleCorrection p t (b (g • c 0)-b (g • c 1))=_
  rw [hb,hb,add_sub_add_right_eq_sub]
  rfl

theorem carryTupleCharacterCorrection_invariant {G V : Type*} [Group G] [MulAction G V]
    (p : ℕ) (χ : G → ZMod p) (t : ZMod p) (b a : V → ZMod p)
    (hb : ∀g v,b (g • v)=b v+χ g) (ha : ∀g v,a (g • v)=a v+t*χ g) :
    TupleInvariant G (carryTupleCharacterCorrection p t b a) := by
  intro g c
  change carryTupleCorrection p (fun v=>t*b v) a (fun i=>g • c i)+
      carryTupleScaleCorrection p t b (fun i=>g • c i)=_
  rw [carryTupleCorrection_invariant p (fun g=>t*χ g) _ a
      (by intro g v;rw [hb,mul_add]) ha g c,
    carryTupleScaleCorrection_invariant p χ t b hb g c]
  rfl

/-- Ordered AW multiplication is multilinear in its entire finite factor family. -/
theorem uniformTupleCup_scalars {F V : Type*} [Field F] (e n : ℕ)
    (t : Fin n → F) (u : Fin n → TupleCochain F V (e+1))
    (c : Fin ((e+1)*n+1) → V) :
    uniformTupleCup e n (fun j=>t j • u j) c=
      (∏j,t j)*uniformTupleCup e n u c := by
  induction n with
  | zero => simp [uniformTupleCup]
  | succ n ih =>
    simp only [uniformTupleCup,Pi.smul_apply,smul_eq_mul,ih,Fin.prod_univ_succ]
    ring

/-- A constant family of actual degree-two carries is precisely the raw
winding cup coefficient, with the manuscript's consecutive triples. -/
theorem uniformTupleCup_carry {V : Type*} (p n : ℕ) [Fact p.Prime]
    (b : V → ZMod p) (c : Fin (2*n+1) → V) :
    uniformTupleCup 1 n (fun _=>carryTupleFactor p b) c=
      carryCupCoefficient p n (fun i=>b (c i)) := by
  induction n with
  | zero => simp [uniformTupleCup,carryCupCoefficient]
  | succ n ih =>
    rw [uniformTupleCup,ih]
    unfold carryCupCoefficient
    rw [Fin.prod_univ_succ]
    simp only [carryTupleFactor]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    congr 1 <;> apply congrArg b <;> apply congrArg c <;> apply Fin.ext <;>
      simp <;> omega

/-- Scalars pull out of the actual homogeneous list cup as their product. -/
theorem uniformListCup_scaled_carry {V : Type*} (p n : ℕ) [Fact p.Prime]
    (t : Fin n → ZMod p) (b : V → ZMod p) (l : List V) :
    uniformListCup 1 n (fun j=>t j • carryTupleFactor p b) l=
      (∏j,t j)*listCarryCochain p n b l := by
  unfold uniformListCup listCarryCochain tupleListCochain
  split_ifs with h
  · rw [uniformTupleCup_scalars,uniformTupleCup_carry]
  · simp

/-- The actual finite moving-character transgression.  The zero-factor case
has the zero primitive; positive families use the explicit AW telescope. -/
def affineMovingCarryPrimitive {V : Type*} (p : ℕ) [Fact p.Prime] : (M : ℕ) →
    (Fin M → ZMod p) → (V → ZMod p) → (Fin M → V → ZMod p) → List V → ZMod p
  | 0, _, _, _ => fun _=>0
  | n+1, t, b, a => uniformListCupPrimitive 1 n
      (fun j=>carryTupleFactor p (a j)) (fun j=>t j • carryTupleFactor p b)
      (fun j=>carryTupleCharacterCorrection p (t j) b (a j))

/-- Every actual moving chart cup differs from the raw cyclic winding cup
by a genuine coboundary, with scalar the product of its character scalars. -/
theorem affineMovingCarryPrimitive_coboundary {V : Type*} (p M : ℕ) [Fact p.Prime]
    (t : Fin M → ZMod p) (b : V → ZMod p) (a : Fin M → V → ZMod p) (l : List V) :
    evalListCochain (affineMovingCarryPrimitive p M t b a) (orderedListBoundaryWord l)=
      uniformListCup 1 M (fun j=>carryTupleFactor p (a j)) l-
        (∏j,t j)*listCarryCochain p M b l := by
  cases M with
  | zero =>
    simp [affineMovingCarryPrimitive,uniformListCup,listCarryCochain,
      tupleListCochain,uniformTupleCup,carryCupCoefficient,evalListCochain,
      Finsupp.linearCombination_apply]
  | succ n =>
    rw [affineMovingCarryPrimitive,
      uniformListCupPrimitive_coboundary_all 1 n _ _ _
        (fun j=>carryTupleCharacterCorrection_coboundary p (t j) b (a j))
        (fun j=>carryTupleFactor_closed p (a j))
        (fun j=>by rw [map_smul,carryTupleFactor_closed,smul_zero]),
      uniformListCup_scaled_carry]

/-- The same comparison as a linear-map identity on all integral list chains. -/
theorem affineMovingCarryPrimitive_comp_boundary {V : Type*} (p M : ℕ) [Fact p.Prime]
    (t : Fin M → ZMod p) (b : V → ZMod p) (a : Fin M → V → ZMod p) :
    (evalListCochain (affineMovingCarryPrimitive p M t b a)).comp (orderedListBoundary V)=
      evalListCochain (uniformListCup 1 M (fun j=>carryTupleFactor p (a j)))-
        evalListCochain (fun l=>(∏j,t j)*listCarryCochain p M b l) := by
  ext l
  simp [Finsupp.lsingle_apply,affineMovingCarryPrimitive_coboundary]

/-- The transgression is invariant on all ordered lists under the same
cyclic action as the actual labels. -/
theorem affineMovingCarryPrimitive_invariant {G V : Type*} [Group G] [MulAction G V]
    (p M : ℕ) [Fact p.Prime] (χ : G → ZMod p) (t : Fin M → ZMod p)
    (b : V → ZMod p) (a : Fin M → V → ZMod p)
    (hb : ∀g v,b (g • v)=b v+χ g)
    (ha : ∀j g v,a j (g • v)=a j v+t j*χ g) (g : G) (l : List V) :
    affineMovingCarryPrimitive p M t b a (l.map (fun v=>g • v))=
      affineMovingCarryPrimitive p M t b a l := by
  cases M with
  | zero => rfl
  | succ n =>
    simp only [affineMovingCarryPrimitive]
    apply uniformListCupPrimitive_invariant 1 n
    · intro j
      exact carryTupleFactor_invariant p (fun g=>t j*χ g) (a j) (ha j)
    · intro j g c
      change t j*carryTupleFactor p b (fun i=>g • c i)=_
      rw [carryTupleFactor_invariant p χ b hb g c]
      rfl
    · intro j
      exact carryTupleCharacterCorrection_invariant p χ (t j) b (a j) hb (ha j)

/-- Nonzero characters give a nonzero coefficient of the raw winding cup. -/
theorem affineMovingCarry_scalar_ne_zero (p M : ℕ) [Fact p.Prime]
    (t : Fin M → ZMod p) (ht : ∀j,t j≠0) : (∏j,t j)≠0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun j _=>ht j)

end AsymptoticSierksma
end
end PortAffineMovingCarry

/-! ### AffineMovingCharacters -/
section PortAffineMovingCharacters
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- A character of the cyclic axis is its single coefficient. -/
def affineMovingCharacterScalar (p a : ℕ) (j : CharacterIndex p 1 a) : ZMod p :=
  characterVector p 1 a j 0

@[simp] theorem affineMovingCharacterScalar_eq (p a : ℕ) (j : CharacterIndex p 1 a) :
    affineMovingCharacterScalar p a j=(j.2.2.val+1 : ℕ) := by
  have hj : j.1=(0 : Fin 1) := Subsingleton.elim _ _
  simpa only [affineMovingCharacterScalar,hj] using characterVector_lead p 1 a j

theorem affineMovingCharacterScalar_ne_zero (p a : ℕ) [Fact p.Prime]
    (ha : a< p) (j : CharacterIndex p 1 a) : affineMovingCharacterScalar p a j≠0 := by
  have hj : j.1=(0 : Fin 1) := Subsingleton.elim _ _
  simpa only [affineMovingCharacterScalar,hj] using characterVector_lead_ne_zero p 1 a ha j

/-- The actual vector character used in the geometric chart is multiplication
by this nonzero scalar on the cyclic color axis. -/
theorem vectorLinearCharacter_cyclic (p a : ℕ) (j : CharacterIndex p 1 a) (c : ZMod p) :
    vectorLinearCharacter p 1 (characterVector p 1 a j) (fun _=>c)=
      affineMovingCharacterScalar p a j*c := by
  simp [vectorLinearCharacter,affineMovingCharacterScalar]

/-- A finite repeated ordering of the moving characters has a unit product. -/
def affineMovingCharacterUnit {J : Type*} (p a M : ℕ)
    (e : Fin M ≃ J × CharacterIndex p 1 a) : ZMod p :=
  ∏j,affineMovingCharacterScalar p a (e j).2

theorem affineMovingCharacterUnit_ne_zero {J : Type*} (p a M : ℕ) [Fact p.Prime]
    (ha : a< p) (e : Fin M ≃ J × CharacterIndex p 1 a) :
    affineMovingCharacterUnit p a M e≠0 := by
  exact Finset.prod_ne_zero_iff.mpr
    (fun j _=>affineMovingCharacterScalar_ne_zero p a ha (e j).2)

/-- There are exactly `a` chosen inverse-pair characters on one cyclic axis. -/
def cyclicCharacterIndexEquiv (p a : ℕ) : CharacterIndex p 1 a ≃ Fin a where
  toFun j := j.2.2
  invFun j := ⟨0,(Fin.elim0,j)⟩
  left_inv j := by
    rcases j with ⟨i,f,j⟩
    have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
    subst i
    have hf : f=Fin.elim0 := by
      funext z
      have hz := z.isLt
      simp at hz
    subst f
    rfl
  right_inv j := rfl

theorem affineMovingCharacter_count {J : Type*} [Fintype J] (p a M : ℕ)
    [NeZero p] (e : Fin M ≃ J × CharacterIndex p 1 a) : M=Fintype.card J*a := by
  have h := Fintype.card_congr e
  simpa only [Fintype.card_fin,Fintype.card_prod,
    Fintype.card_congr (cyclicCharacterIndexEquiv p a)] using h

/-- The actual chart-to-reference primitive for any ordering of repeated
cyclic moving characters. -/
def affineMovingCharacterPrimitive {J V : Type*} (p a M : ℕ) [Fact p.Prime]
    (e : Fin M ≃ J × CharacterIndex p 1 a) (b : V → ZMod p)
    (label : Fin M → V → ZMod p) : List V → ZMod p :=
  affineMovingCarryPrimitive p M (fun j=>affineMovingCharacterScalar p a (e j).2) b label

theorem affineMovingCharacterPrimitive_coboundary {J V : Type*}
    (p a M : ℕ) [Fact p.Prime] (e : Fin M ≃ J × CharacterIndex p 1 a)
    (b : V → ZMod p) (label : Fin M → V → ZMod p) (l : List V) :
    evalListCochain (affineMovingCharacterPrimitive p a M e b label) (orderedListBoundaryWord l)=
      uniformListCup 1 M (fun j=>carryTupleFactor p (label j)) l-
        affineMovingCharacterUnit p a M e*listCarryCochain p M b l :=
  affineMovingCarryPrimitive_coboundary p M _ b label l

theorem affineMovingCharacterPrimitive_invariant {G J V : Type*}
    [Group G] [MulAction G V] (p a M : ℕ) [Fact p.Prime]
    (e : Fin M ≃ J × CharacterIndex p 1 a) (χ : G → ZMod p)
    (b : V → ZMod p) (label : Fin M → V → ZMod p)
    (hb : ∀g v,b (g • v)=b v+χ g)
    (hlabel : ∀j g v,label j (g • v)=label j v+
      vectorLinearCharacter p 1 (characterVector p 1 a (e j).2) (fun _=>χ g))
    (g : G) (l : List V) :
    affineMovingCharacterPrimitive p a M e b label (l.map (fun v=>g • v))=
      affineMovingCharacterPrimitive p a M e b label l := by
  apply affineMovingCarryPrimitive_invariant p M χ _ b label hb
  intro j g v
  simpa only [vectorLinearCharacter_cyclic] using hlabel j g v

end AsymptoticSierksma
end
end PortAffineMovingCharacters

/-! ### AffineMovingNormalize -/
section PortAffineMovingNormalize
noncomputable section
namespace AsymptoticSierksma

/-- Normalize the actual moving character product back to the winding
cochain, subtracting the explicit least-lift comparison before dividing by
its proved nonzero character coefficient. -/
def affineMovingNormalizedPrimitive {J V:Type*} (p a M:ℕ) [Fact p.Prime]
    (e:Fin M≃J×CharacterIndex p 1 a) (b:V→ ZMod p)
    (label:Fin M→ V→ ZMod p) (P:List V→ ZMod p) : List V→ ZMod p :=
  fun l=>(affineMovingCharacterUnit p a M e)⁻¹ *
    (P l-affineMovingCharacterPrimitive p a M e b label l)

theorem affineMovingNormalizedPrimitive_eval {J V:Type*} (p a M:ℕ) [Fact p.Prime]
    (e:Fin M≃J×CharacterIndex p 1 a) (b:V→ ZMod p)
    (label:Fin M→ V→ ZMod p) (P:List V→ ZMod p) (z:OrderedListChain V) :
    evalListCochain (affineMovingNormalizedPrimitive p a M e b label P) z=
      (affineMovingCharacterUnit p a M e)⁻¹ *
        (evalListCochain P z-evalListCochain (affineMovingCharacterPrimitive p a M e b label) z) := by
  have he : evalListCochain (affineMovingNormalizedPrimitive p a M e b label P)=
      (affineMovingCharacterUnit p a M e)⁻¹ •
        (evalListCochain P-evalListCochain (affineMovingCharacterPrimitive p a M e b label)) := by
    ext l
    simp [Finsupp.lsingle_apply,affineMovingNormalizedPrimitive]
  exact congrArg (fun f:OrderedListChain V→ₗ[ℤ]ZMod p=>f z) he

/-- A primitive of the actual moving product on a chosen cell yields the
literal winding primitive on that cell. No cohomology comparison is assumed. -/
theorem affineMovingNormalizedPrimitive_boundary {J V:Type*}
    (p a M:ℕ) [Fact p.Prime] (ha:a< p) (e:Fin M≃J×CharacterIndex p 1 a)
    (b:V→ ZMod p) (label:Fin M→ V→ ZMod p) (P:List V→ ZMod p) (l:List V)
    (hP:evalListCochain P (orderedListBoundaryWord l)=
      uniformListCup 1 M (fun j=>carryTupleFactor p (label j)) l) :
    evalListCochain (affineMovingNormalizedPrimitive p a M e b label P)
      (orderedListBoundaryWord l)=listCarryCochain p M b l := by
  rw [affineMovingNormalizedPrimitive_eval,affineMovingCharacterPrimitive_coboundary,hP]
  have hunit:=affineMovingCharacterUnit_ne_zero p a M ha e
  field_simp
  ring

/-- Normalization preserves invariance on every cell on which the given
moving-product primitive is invariant. -/
theorem affineMovingNormalizedPrimitive_invariant {G J V:Type*}
    [Group G] [MulAction G V] (p a M:ℕ) [Fact p.Prime]
    (e:Fin M≃J×CharacterIndex p 1 a) (χ:G→ ZMod p)
    (b:V→ ZMod p) (label:Fin M→ V→ ZMod p) (P:List V→ ZMod p)
    (hb:∀g v,b (g • v)=b v+χ g)
    (hlabel:∀j g v,label j (g • v)=label j v+
      vectorLinearCharacter p 1 (characterVector p 1 a (e j).2) (fun _=>χ g))
    (g:G) (l:List V) (hP:P (l.map (g • ·))=P l) :
    affineMovingNormalizedPrimitive p a M e b label P (l.map (g • ·))=
      affineMovingNormalizedPrimitive p a M e b label P l := by
  unfold affineMovingNormalizedPrimitive
  rw [hP,affineMovingCharacterPrimitive_invariant p a M e χ b label hb hlabel g l]

end AsymptoticSierksma
end
end PortAffineMovingNormalize

/-! ### AffineDiskGeometricPrimitive -/
section PortAffineDiskGeometricPrimitive
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable (a:ℕ) [Fact (2*a+1).Prime] (F J:Type*) [Fintype F] [Fintype J]
local instance : DistribMulAction (Multiplicative (ZMod (2*a+1)))
    (EuclideanSpace ℝ ((ZMod (2*a+1)⊕F)×J)):=affineDiskTargetAction (ZMod (2*a+1)) F J
local instance : SMulCommClass (Multiplicative (ZMod (2*a+1))) ℝ
    (EuclideanSpace ℝ ((ZMod (2*a+1)⊕F)×J)):=affineDiskTargetComm (ZMod (2*a+1)) F J

local instance (L m q:ℕ) : MulAction (Multiplicative (ZMod (2*a+1)))
    (affineGridCubeSlots L (Fin (m+1)×ZMod (2*a+1)) (q+1)) :=
  affineGridCubeColorAction L (q+1) (Fin (m+1)) (ZMod (2*a+1))

/-- The full relative geometric bridge on the actual finite bad-grid complex.
Only literal reduced, nonzero section geometry and inward coordinate signs
are assumed; character primitives, subdivisions, relative descent, disk
integration, and the nonzero scalar comparison are all proved constructions. -/
theorem grid_bad_primitive_of_geometric_data {N R d:ℕ} {D:Type*}
    (ha:0< a) (n q L:ℕ) (hL:0< L)
    (f:RealSimplex (Fin (N+1))→ D) (t:Fin (N+1)→ ZMod (2*a+1))
    (eM:Fin (n+1)≃J×CharacterIndex (2*a+1) 1 a) (eQ:Fin (q+1)≃J×F)
    (P:affineGridCubeSlots L (Fin (2*n+2+1)×ZMod (2*a+1)) (q+1)→
      EuclideanSpace ℝ ((ZMod (2*a+1)⊕F)×J))
    (hP:∀(g:Multiplicative (ZMod (2*a+1))) v,P (g • v)=g • P v)
    (hred:∀v,P v∈affineEuclideanReducedSpace (ZMod (2*a+1)⊕F) J)
    (hzero:∀x∈finiteGeometricCarrier
      (affineBadGridEquivariant (r:=R) (d:=d) f t (2*n+2) L (q+1) P hP).geometry,x≠0)
    (hside:∀(i:Fin (q+1)) (s:Bool) v,v∈affineGridSideSet L (q+1) (i,s) →
      if s then P v (Sum.inr (eQ i).2,(eQ i).1)<0 else 0< P v (Sum.inr (eQ i).2,(eQ i).1)) :
    ∃φ:List (Fin (2*n+2+1)×ZMod (2*a+1))→ ZMod (2*a+1),
      (∀g l,φ (l.map (fun v=>(v.1,v.2+g)))=φ l) ∧
      ∀σ:OrderedJoinFace (2*n+2) (2*n+2) (ZMod (2*a+1)),
        affineDiskBadFace (r:=R) d f t (2*n+2) σ →
        listCarryCochain (2*a+1) (n+1) Prod.snd σ.vertexWord=
          evalListCochain φ (orderedListBoundaryWord σ.vertexWord) := by
  classical
  by_cases hbad:∃u:Fin (2*n+2+1)→ ZMod (2*a+1),¬AffineDiskGoodWord (r:=R) d f t u
  · let K:=affineBadGridEquivariant (r:=R) (d:=d) f t (2*n+2) L (q+1) P hP
    have hne:Nonempty (BarycentricVertex K.geometry.complex):=
      (affineGridBadComplex_nonempty_iff (r:=R) (d:=d) f t (2*n+2) L (q+1) hL).mpr hbad
    let fallback:BarycentricVertex K.geometry.complex:=Classical.choice hne
    have hfne:=(K.geometry.complex.isRelLowerSet_faces fallback.property).1
    letI:Inhabited K.geometry.Vertex:=⟨hfne.choose⟩
    have hredK:∀x∈finiteGeometricCarrier K.geometry,
        x∈affineEuclideanReducedSpace (ZMod (2*a+1)⊕F) J:=by
      intro x hx
      obtain ⟨s,hs⟩:=Set.mem_iUnion.mp hx
      apply convexHull_min _ (Submodule.convex _) hs
      rintro y ⟨v,hv,rfl⟩
      exact hred v
    have hfree:=affineGridBadComplex_face_free (r:=R) (d:=d) f t (2*n+2) L (q+1)
    obtain ⟨r,sel,hC,hCf,hseleq,hsel,hcover⟩:=
      exists_affine_refined_chart_selectors a F J K hredK hzero hfree q eQ
    let label:Fin (n+1)→(Fin (2*n+2+1)×ZMod (2*a+1))→ ZMod (2*a+1):=
      fun j v=>vectorLinearCharacter (2*a+1) 1 (characterVector (2*a+1) 1 a (eM j).2) (fun _=>v.2)
    let χ:Fin (n+1)→ Multiplicative (ZMod (2*a+1))→ ZMod (2*a+1):=
      fun j g=>affineMovingCharacter a 1 J (eM j) (fun _=>g.toAdd)
    let b:Fin (L+1)→ ZMod (2*a+1):=affineGridEndpointValue L
    have hb:b (Fin.last L)-b 0=1:=affineGridEndpointValue_normalized hL
    have hz:(0:Fin (L+1))≠Fin.last L:=by
      intro he
      have hh:=congrArg Fin.val he
      simp only [Fin.val_zero,Fin.val_last] at hh
      omega
    have hlabel:∀j g v,label j (gridCubeBase L (q+1) (g • v))=
        label j (gridCubeBase L (q+1) v)+χ j g:=by
      intro j g v
      calc
        _ = label j ((gridCubeBase L (q+1) v).1,g.toAdd+(gridCubeBase L (q+1) v).2) :=
          congrArg (label j) (gridCubeBase_smul L (q+1) g v)
        _ = _ := by
          simp only [label,χ,affineMovingCharacter]
          rw [show (fun _ : Fin 1=>g.toAdd+(gridCubeBase L (q+1) v).2)=
            (fun _ : Fin 1=>g.toAdd)+(fun _ : Fin 1=>(gridCubeBase L (q+1) v).2) from rfl,map_add]
          exact add_comm _ _
    obtain ⟨Φ,hΦi,hΦ,hΦside⟩:=exists_affine_mixed_descended_primitive a 1 n q ha F J K fallback
      hfree (r+1) (fun j=>affineDiskMovingStageComplex a F J K hredK hzero r (eM j))
      (fun _ _ hs=>hs.1) (fun j=>hC (eM j)) χ
      (fun j v=>label j (gridCubeBase L (q+1) v)) hlabel
      (fun j=>sel (eM j)) (fun j=>hsel (eM j)) (fun j=>hseleq (eM j)) eQ
      (fun i v=>b (gridCubeCoordinates L (q+1) v i)) (by
        intro g i v
        exact congrArg (fun z=>b (z i)) (gridCubeCoordinates_smul L (q+1) g v))
      (affineDiskCentroidTarget a F J K hredK hzero r) (fun g _=>g.toAdd)
      (affineDiskCentroidTarget_equivariant a F J K hredK hzero r) (by
        intro s hs
        rcases hcover s hs with ⟨j,hj⟩ | hfix
        · exact Or.inl ⟨eM.symm j,by simpa using hj⟩
        · exact Or.inr hfix)
      (affineGridSideSet L (q+1)) (by
        intro i s v hv
        change b (gridCubeCoordinates L (q+1) v i)=_
        rw [show gridCubeCoordinates L (q+1) v i=(if s then Fin.last L else 0) from hv]
        cases s <;> simp [b,affineGridEndpointValue,affineFixedSignValue,hz]) (by
        intro i s v hv
        exact affineDiskCentroidTarget_inward_side a F J K hredK hzero
          (affineGridSideSet L (q+1) (i,s)) (eQ i) s (hside i s) r v hv)
    obtain ⟨φ,hφi,hφ⟩:=affineGridSlant_of_cell_primitive (r:=R) (d:=d) f t (2*n+2) L (q+1) b hb
      (affineMovingTupleProduct (2*a+1) n label)
      (affineGridBadComplex_smul (r:=R) (d:=d) f t (2*n+2) L (q+1)) Φ hΦi (by
        intro z hz
        have hh:=hΦ z hz
        have he:affineMixedListReference (2*a+1) n q
            (fun j v=>label j (gridCubeBase L (q+1) v))
            (fun i v=>b (gridCubeCoordinates L (q+1) v i))=
          tupleListCochain ((2*n+2)+(q+1)+1)
            (affineGridCubeSuspension b (affineMovingTupleProduct (2*a+1) n label) (q+1)):=by
          funext w
          exact affineMixedListReference_grid (2*a+1) n q L label b w
        exact (congrArg (fun u=>evalListCochain u z) he.symm).trans hh) (by rintro ⟨i,s⟩;exact hΦside i s)
    refine ⟨affineMovingNormalizedPrimitive (2*a+1) a (n+1) eM Prod.snd label φ,?_,?_⟩
    · intro g w
      have hnorm:=affineMovingNormalizedPrimitive_invariant (2*a+1) a (n+1) eM
        (fun g:Multiplicative (ZMod (2*a+1))=>g.toAdd) Prod.snd label φ
        (by intro h v;change h.toAdd+v.2=v.2+h.toAdd;exact add_comm _ _) (by
          intro j h v
          change vectorLinearCharacter _ _ _ (fun _=>h.toAdd+v.2)=_
          rw [show (fun _ : Fin 1=>h.toAdd+v.2)=(fun _ : Fin 1=>v.2)+(fun _ : Fin 1=>h.toAdd) by
            funext i;exact add_comm _ _,map_add]
          ) (Multiplicative.ofAdd g) w (by
            change φ (w.map (fun v=>(v.1,g+v.2)))=φ w
            simpa only [add_comm g] using hφi g w)
      change affineMovingNormalizedPrimitive (2*a+1) a (n+1) eM Prod.snd label φ
        (w.map (fun v=>(v.1,g+v.2)))=_ at hnorm
      simpa only [add_comm g] using hnorm
    · intro σ hσ
      symm
      apply affineMovingNormalizedPrimitive_boundary (2*a+1) a (n+1) (by omega) eM Prod.snd label φ
      rw [←affineMovingTupleProduct_list]
      exact (hφ σ hσ).symm
  · refine ⟨0,by simp,?_⟩
    intro σ hσ
    exact False.elim (hbad ⟨σ.colors,(affineDiskBadFace_top d f t σ).mp hσ⟩)

end AsymptoticSierksma
end
end PortAffineDiskGeometricPrimitive

/-! ### AffineDiskPath -/
section PortAffineDiskPath
/-! Actual monotone product paths for the affine fixed-direction disk.
The output position is the sum of the input position and disk rank. -/


noncomputable section
namespace AsymptoticSierksma

/-- The disk rank after an output step is the number of earlier non-input steps. -/
def affineDiskRank {n m : ℕ} (o:AffineDiskStepOrder n m) (j:Fin (n+1)) : Fin (n-m+1) :=
  ⟨(o.valᶜ.filter (fun i=>i.val< j.val)).card,by
    apply Nat.lt_succ_of_le
    have h := Finset.card_filter_le o.valᶜ (fun i=>i.val< j.val)
    simpa only [Finset.card_compl,Finset.card_univ,Fintype.card_fin,o.property] using h⟩

/-- At every path vertex, input position plus disk rank is exactly the
original output label, independent of which disk simplex carries the path. -/
theorem affineDisk_positions_sum {n m : ℕ} (o:AffineDiskStepOrder n m) (j:Fin (n+1)) :
    (affineDiskInputPosition o j).val+(affineDiskRank o j).val=j.val := by
  classical
  let s := Finset.univ.filter (fun i:Fin n=>i.val< j.val)
  have h := Finset.card_filter_add_card_filter_not (s:=s) (fun i=>i∈o.val)
  have h₁ : s.filter (fun i=>i∈o.val)=o.val.filter (fun i=>i.val< j.val) := by
    ext i
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_comm
  have h₂ : s.filter (fun i=>i∉o.val)=o.valᶜ.filter (fun i=>i.val< j.val) := by
    ext i
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl]
    exact and_comm
  rw [h₁,h₂] at h
  simp only [affineDiskInputPosition,affineDiskRank]
  rw [h]
  exact Fin.card_filter_val_lt.trans (Nat.min_eq_right (Nat.le_of_lt_succ j.isLt))

@[simp] theorem affineDiskRank_zero {n m : ℕ} (o:AffineDiskStepOrder n m) :
    affineDiskRank o 0=0 := by
  apply Fin.ext
  simp [affineDiskRank]

@[simp] theorem affineDiskInputPosition_last {n m : ℕ} (o:AffineDiskStepOrder n m) :
    affineDiskInputPosition o (Fin.last n)=Fin.last m := by
  apply Fin.ext
  simp only [affineDiskInputPosition,Fin.val_last]
  have he : o.val.filter (fun i:Fin n=>i.val< n)=o.val := by
    ext i
    simp [i.isLt]
  rw [he,o.property]

@[simp] theorem affineDiskRank_last {n m : ℕ} (o:AffineDiskStepOrder n m) :
    affineDiskRank o (Fin.last n)=Fin.last (n-m) := by
  apply Fin.ext
  simp only [affineDiskRank,Fin.val_last]
  have he : o.valᶜ.filter (fun i:Fin n=>i.val< n)=o.valᶜ := by
    ext i
    simp [i.isLt]
  rw [he,Finset.card_compl,o.property]
  simp

/-- The complete actual product path. -/
def affineDiskPath {n m : ℕ} (o:AffineDiskStepOrder n m) :
    Fin (n+1)→ Fin (m+1)×Fin (n-m+1) := fun j=>
  (affineDiskInputPosition o j,affineDiskRank o j)

theorem affineDiskPath_injective {n m : ℕ} (o:AffineDiskStepOrder n m) :
    Function.Injective (affineDiskPath o) := by
  intro i j hij
  have h := congrArg (fun x:Fin (m+1)×Fin (n-m+1)=>x.1.val+x.2.val) hij
  simp only [affineDiskPath,affineDisk_positions_sum] at h
  exact Fin.ext h

/-- Summing the product ranks uses every original output position exactly once. -/
theorem affineDisk_outputPosition_eq {n m : ℕ} (o:AffineDiskStepOrder n m) :
    (fun j:Fin (n+1)=>((affineDiskPath o j).1.val+(affineDiskPath o j).2.val))=Fin.val := by
  funext j
  exact affineDisk_positions_sum o j

/-- The selected input-direction positions form a monotone path. -/
theorem affineDiskInputPosition_monotone {n m : ℕ} (o:AffineDiskStepOrder n m) :
    Monotone (affineDiskInputPosition o) := by
  intro i j hij
  change (o.val.filter _).card≤(o.val.filter _).card
  apply Finset.card_le_card
  intro t ht
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
    lt_of_lt_of_le (Finset.mem_filter.mp ht).2 hij⟩

theorem affineDiskRank_monotone {n m : ℕ} (o:AffineDiskStepOrder n m) :
    Monotone (affineDiskRank o) := by
  intro i j hij
  change (o.valᶜ.filter _).card≤(o.valᶜ.filter _).card
  apply Finset.card_le_card
  intro t ht
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
    lt_of_lt_of_le (Finset.mem_filter.mp ht).2 hij⟩

/-- Actual output colors of an orbit selector: `none` uses the moving orbit,
while `some` uses a fixed color. The selector may come from any disk simplex. -/
def affineDiskOutputColor {n m r p : ℕ} [NeZero p] {F:Type*}
    (moving:ZMod p ↪ Fin r) (fixed:F→ Fin r) (orbit:Fin (n+1)→ Option F)
    (u:Fin (m+1)→ ZMod p) (o:AffineDiskStepOrder n m) (t:Fin (n+1)→ ZMod p) :
    Fin (n+1)→ Fin r := fun j=>match orbit j with
      | none => moving (u (affineDiskInputPosition o j)+t j)
      | some a => fixed a

/-- Once an output block has a moving color, its independent shift is forced.
This formula holds for every disk simplex and every orbit selector at once. -/
theorem affineDiskOutputColor_compatible {n m r p : ℕ} [NeZero p] {F:Type*}
    (moving:ZMod p ↪ Fin r) (fixed:F→ Fin r)
    (hdisjoint:∀a c,fixed a≠moving c) (orbit:Fin (n+1)→ Option F)
    (u:Fin (m+1)→ ZMod p) (o:AffineDiskStepOrder n m) (t:Fin (n+1)→ ZMod p) :
    AffineDiskShiftCompatible u o (affineDiskOutputColor moving fixed orbit u o t) moving t := by
  intro j c hj
  cases ho:orbit j with
  | none =>
    have he : moving (u (affineDiskInputPosition o j)+t j)=moving c := by
      simpa only [affineDiskOutputColor,ho] using hj
    have hc := moving.injective he
    exact eq_sub_of_add_eq' hc
  | some a =>
    have he : fixed a=moving c := by simpa only [affineDiskOutputColor,ho] using hj
    exact False.elim (hdisjoint a c he)

end AsymptoticSierksma
end
end PortAffineDiskPath

/-! ### AffineDiskPathRecognition -/
section PortAffineDiskPathRecognition
/-! Recognition of actual unit-step base paths as the precise finite
staircase orders used by the disk-independent counting theorem. -/


noncomputable section
namespace AsymptoticSierksma

theorem finset_prefixCard_succ {n:ℕ} (s:Finset (Fin n)) (j:Fin n) :
    (s.filter (fun i=>i.val< j.val+1)).card=
      (s.filter (fun i=>i.val< j.val)).card+if j∈s then 1 else 0 := by
  classical
  by_cases hj:j∈s
  · have he : s.filter (fun i=>i.val< j.val+1)=insert j (s.filter (fun i=>i.val< j.val)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · intro hi
        by_cases h:i=j
        · exact Or.inl h
        · exact Or.inr ⟨hi.1,by have hn:i.val≠j.val := fun hn=>h (Fin.ext hn);omega⟩
      · rintro (rfl|hi)
        · exact ⟨hj,by omega⟩
        · exact ⟨hi.1,by omega⟩
    rw [he,Finset.card_insert_of_notMem (by simp),ite_eq_left hj]
  · have he : s.filter (fun i=>i.val< j.val+1)=s.filter (fun i=>i.val< j.val) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · intro hi
        refine ⟨hi.1,?_⟩
        have hn:i.val≠j.val := by intro hn;exact hj ((Fin.ext hn) ▸ hi.1)
        omega
      · intro hi
        exact ⟨hi.1,by omega⟩
    rw [he,ite_eq_right hj,add_zero]

/-- A base coordinate with unit or stationary steps is exactly the initial segment
count of its increasing-step set. In particular, it determines an actual
staircase order with the prescribed number of input steps. -/
theorem exists_affineDiskStepOrder_of_unit_path {n m:ℕ}
    (ρ:Fin (n+1)→ Fin (m+1)) (hzero:ρ 0=0) (hlast:ρ (Fin.last n)=Fin.last m)
    (hstep:∀i:Fin n,(ρ i.succ).val=(ρ i.castSucc).val ∨
      (ρ i.succ).val=(ρ i.castSucc).val+1) :
    ∃o:AffineDiskStepOrder n m,∀j,affineDiskInputPosition o j=ρ j := by
  classical
  let s:Finset (Fin n) := Finset.univ.filter (fun i=>(ρ i.succ).val=(ρ i.castSucc).val+1)
  have hpref (j:ℕ) (hj:j≤ n) :
      (s.filter (fun i=>i.val< j)).card=(ρ ⟨j,by omega⟩).val := by
    induction j with
    | zero => simpa [hzero]
    | succ j ih =>
      let i:Fin n := ⟨j,by omega⟩
      have hi := ih (by omega)
      have hi' : (s.filter (fun a=>a.val< j)).card=(ρ i.castSucc).val := hi
      have hcard := finset_prefixCard_succ s i
      change (s.filter (fun a=>a.val< j+1)).card=_ at hcard
      rw [hcard,hi']
      change (ρ i.castSucc).val+(if i∈s then 1 else 0)=(ρ i.succ).val
      rcases hstep i with he|he
      · have hn:i∉s := by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and];omega
        rw [ite_eq_right hn,add_zero,he]
      · have hm:i∈s := by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and];exact he
        rw [ite_eq_left hm,he]
  have hs:s.card=m := by
    have h := hpref n (le_refl n)
    have he:s.filter (fun i:Fin n=>i.val< n)=s := by ext i;simp
    rw [he] at h
    change s.card=(ρ (Fin.last n)).val at h
    simpa only [hlast,Fin.val_last] using h
  refine ⟨⟨s,hs⟩,?_⟩
  intro j
  apply Fin.ext
  exact hpref j.val (Nat.le_of_lt_succ j.isLt)

/-- The same recognition interface with adjacent monotonicity and a unit
upper bound, convenient for geometric prism-support induction. -/
theorem exists_affineDiskStepOrder_of_adjacent_bounds {n m:ℕ}
    (ρ:Fin (n+1)→ Fin (m+1)) (hzero:ρ 0=0) (hlast:ρ (Fin.last n)=Fin.last m)
    (hstep:∀i:Fin n,(ρ i.castSucc).val≤(ρ i.succ).val ∧
      (ρ i.succ).val≤(ρ i.castSucc).val+1) :
    ∃o:AffineDiskStepOrder n m,∀j,affineDiskInputPosition o j=ρ j := by
  apply exists_affineDiskStepOrder_of_unit_path ρ hzero hlast
  intro i
  have h := hstep i
  omega

end AsymptoticSierksma
end
end PortAffineDiskPathRecognition

/-! ### AffineDiskGridSupportPath -/
section PortAffineDiskGridSupportPath
noncomputable section
namespace AsymptoticSierksma

/-- The base-index projection of one ordinary prism staircase. -/
def gridPrismBaseIndex {n : ℕ} (j : Fin (n+1)) (t : Fin (n+2)) : Fin (n+1) :=
  if h : t.val≤ j.val then ⟨t.val,by omega⟩ else ⟨t.val-1,by omega⟩

@[simp] theorem gridPrismBaseIndex_zero {n : ℕ} (j : Fin (n+1)) : gridPrismBaseIndex j 0=0 := by
  simp [gridPrismBaseIndex]

@[simp] theorem gridPrismBaseIndex_last {n : ℕ} (j : Fin (n+1)) :
    gridPrismBaseIndex j (Fin.last (n+1))=Fin.last n := by
  apply Fin.ext
  simp [gridPrismBaseIndex,show ¬n+1≤ j.val by omega]

theorem gridPrismBaseIndex_step {n : ℕ} (j : Fin (n+1)) (i : Fin (n+1)) :
    gridPrismBaseIndex j i.succ=gridPrismBaseIndex j i.castSucc ∨
      ∃k:Fin n,gridPrismBaseIndex j i.castSucc=k.castSucc ∧
        gridPrismBaseIndex j i.succ=k.succ := by
  by_cases hij : i.val< j.val
  · right
    refine ⟨⟨i.val,by omega⟩,?_,?_⟩ <;> apply Fin.ext <;>
      simp [gridPrismBaseIndex,show i.val≤ j.val by omega,show i.val+1≤ j.val by omega]
  · by_cases he : i.val=j.val
    · left
      apply Fin.ext
      simp [gridPrismBaseIndex,he]
    · right
      refine ⟨⟨i.val-1,by omega⟩,?_,?_⟩ <;> apply Fin.ext <;>
        simp [gridPrismBaseIndex,show ¬i.val≤ j.val by omega,
          show ¬i.val+1≤ j.val by omega] <;> omega

theorem intervalPrism_fst {V : Type*} {n : ℕ} (u : Fin (n+1)→ V)
    (j : Fin (n+1)) (t : Fin (n+2)) :
    (affineIntervalPrismVertex u j t).1=u (gridPrismBaseIndex j t) := by
  unfold affineIntervalPrismVertex gridPrismBaseIndex
  split <;> rfl

/-- The actual base indices along each generated prism simplex start at0,
end at m, and either stay put or advance by exactly one at each step. -/
theorem GridPrismTuple_base_indices {V : Type*} {L m q : ℕ}
    {x : Fin (m+1)→ V} {w : Fin (m+q+1)→ affineGridCubeSlots L V q}
    (hw : GridPrismTuple L x q w) :
    ∃ρ:Fin (m+q+1)→ Fin (m+1),
      (∀j,gridCubeBase L q (w j)=x (ρ j)) ∧ ρ 0=0 ∧ ρ (Fin.last (m+q))=Fin.last m ∧
      ∀i:Fin (m+q),(ρ i.succ).val=(ρ i.castSucc).val ∨
        (ρ i.succ).val=(ρ i.castSucc).val+1 := by
  induction q with
  | zero =>
    subst w
    exact ⟨id,fun _=>rfl,rfl,rfl,fun _=>Or.inr rfl⟩
  | succ q ih =>
    obtain ⟨u,hu,a,j,rfl⟩ := hw
    obtain ⟨ρ,hρ,hzero,hlast,hstep⟩ := ih hu
    refine ⟨ρ ∘ gridPrismBaseIndex j,?_,?_,?_,?_⟩
    · intro t
      change gridCubeBase L q (affineIntervalPrismVertex u j t).1=x (ρ (gridPrismBaseIndex j t))
      rw [intervalPrism_fst,hρ]
    · simpa only [Function.comp_apply,gridPrismBaseIndex_zero] using hzero
    · change ρ (gridPrismBaseIndex j (Fin.last ((m+q)+1)))=Fin.last m
      rw [gridPrismBaseIndex_last]
      exact hlast
    · intro i
      rcases gridPrismBaseIndex_step j i with h | ⟨k,hk,hk'⟩
      · left
        simp only [Function.comp_apply,h]
      · simpa only [Function.comp_apply,hk,hk'] using hstep k

/-- Every actual supported prism tuple determines one of exactly the
manuscript's subset-valued step orders; its base colors are the given word
read at that order's initial segment counts. -/
theorem GridPrismTuple_stepOrder {V : Type*} {L m q : ℕ}
    {x : Fin (m+1)→ V} {w : Fin (m+q+1)→ affineGridCubeSlots L V q}
    (hw : GridPrismTuple L x q w) :
    ∃o:AffineDiskStepOrder (m+q) m,
      ∀j,gridCubeBase L q (w j)=x (affineDiskInputPosition o j) := by
  obtain ⟨ρ,hρ,hzero,hlast,hstep⟩ := GridPrismTuple_base_indices hw
  obtain ⟨o,ho⟩ := exists_affineDiskStepOrder_of_unit_path ρ hzero hlast hstep
  exact ⟨o,fun j=>by rw [ho];exact hρ j⟩

/-- One actual adjacent grid cube contains all disk coordinates of a
supported prism simplex, independent of its base word. -/
theorem GridPrismTuple_cell_bounds {V : Type*} {L m q : ℕ}
    {x : Fin (m+1)→ V} {w : Fin (m+q+1)→ affineGridCubeSlots L V q}
    (hw : GridPrismTuple L x q w) :
    ∃a:Fin q→ Fin L,∀t i,
      (a i).val≤(gridCubeCoordinates L q (w t) i).val ∧
        (gridCubeCoordinates L q (w t) i).val≤(a i).val+1 := by
  induction q with
  | zero => exact ⟨Fin.elim0,fun _ i=>Fin.elim0 i⟩
  | succ q ih =>
    obtain ⟨u,hu,a,j,rfl⟩ := hw
    obtain ⟨b,hb⟩ := ih hu
    refine ⟨Fin.snoc b a,?_⟩
    intro t i
    refine Fin.lastCases ?_ (fun i=>?_) i
    · simp only [gridCubeCoordinates,Fin.snoc_last,Function.comp_apply]
      change a.val≤(gridEdgeMap a (affineIntervalPrismVertex u j t).2).val ∧
        (gridEdgeMap a (affineIntervalPrismVertex u j t).2).val≤ a.val+1
      by_cases ht : t.val≤ j.val
      · simpa [affineIntervalPrismVertex,ht,gridEdgeMap] using
          (show a.val≤(gridEvenEndpoint a).val ∧ (gridEvenEndpoint a).val≤ a.val+1 from
            ⟨(gridEndpoint_bounds a).1,(gridEndpoint_bounds a).2.1⟩)
      · simpa [affineIntervalPrismVertex,ht,gridEdgeMap] using
          (show a.val≤(gridOddEndpoint a).val ∧ (gridOddEndpoint a).val≤ a.val+1 from
            ⟨(gridEndpoint_bounds a).2.2.1,(gridEndpoint_bounds a).2.2.2⟩)
    · simp only [gridCubeCoordinates,Fin.snoc_castSucc,Function.comp_apply]
      change (b i).val≤(gridCubeCoordinates L q (affineIntervalPrismVertex u j t).1 i).val ∧
        (gridCubeCoordinates L q (affineIntervalPrismVertex u j t).1 i).val≤(b i).val+1
      rw [intervalPrism_fst]
      exact hb _ i

end AsymptoticSierksma
end
end PortAffineDiskGridSupportPath

/-! ### AffineDiskGridSupportGeometry -/
section PortAffineDiskGridSupportGeometry
noncomputable section
namespace AsymptoticSierksma

/-- In an actual prism simplex the disk rank is exactly the complementary
initial segment count of the extracted manuscript step order. -/
theorem GridPrismTuple_stepOrder_geometry {V : Type*} {L m q : ℕ}
    {x : Fin (m+1)→ V} {w : Fin (m+q+1)→ affineGridCubeSlots L V q}
    (hw : GridPrismTuple L x q w) (pos : V→ℕ) (hx : ∀i,pos (x i)=i.val) :
    ∃o:AffineDiskStepOrder (m+q) m,
      (∀j,gridCubeBase L q (w j)=x (affineDiskInputPosition o j)) ∧
      (∀j,gridRank (gridCubeCoordinates L q (w j))=(affineDiskRank o j).val) ∧
      ∃a:Fin q→ Fin L,∀j i,
        (a i).val≤(gridCubeCoordinates L q (w j) i).val ∧
          (gridCubeCoordinates L q (w j) i).val≤(a i).val+1 := by
  obtain ⟨o,ho⟩ := GridPrismTuple_stepOrder hw
  refine ⟨o,ho,?_,GridPrismTuple_cell_bounds hw⟩
  intro j
  have hpos := GridPrismTuple_position_rank hw pos hx j
  rw [ho,hx] at hpos
  have hsum := affineDisk_positions_sum o j
  omega

/-- Complete geometric extraction from the support of the actual signed
prism chain: the precise input word, actual step order, disk parity ranks,
and an adjacent grid cube. No simplex count enters this statement. -/
theorem affineGridCubePrism_support_geometry {V : Type*} {m : ℕ}
    (L q : ℕ) (x : Fin (m+1)→ V) (pos : V→ℕ) (hx : ∀i,pos (x i)=i.val)
    (l : List (affineGridCubeSlots L V q))
    (hl : l∈(affineGridCubePrism L q (Finsupp.single (List.ofFn x) 1)).support) :
    ∃w:Fin (m+q+1)→ affineGridCubeSlots L V q,∃o:AffineDiskStepOrder (m+q) m,
      l=List.ofFn w ∧
      (∀j,gridCubeBase L q (w j)=x (affineDiskInputPosition o j)) ∧
      (∀j,gridRank (gridCubeCoordinates L q (w j))=(affineDiskRank o j).val) ∧
      (∀j,pos (gridCubeBase L q (w j))+gridRank (gridCubeCoordinates L q (w j))=j.val) ∧
      Function.Injective w ∧
      ∃a:Fin q→ Fin L,∀j i,
        (a i).val≤(gridCubeCoordinates L q (w j) i).val ∧
          (gridCubeCoordinates L q (w j) i).val≤(a i).val+1 := by
  obtain ⟨w,hw,hlw⟩ := affineGridCubePrism_support_word L q x l hl
  obtain ⟨o,ho,hrank,hcell⟩ := GridPrismTuple_stepOrder_geometry hw pos hx
  exact ⟨w,o,hlw,ho,hrank,GridPrismTuple_position_rank hw pos hx,
    GridPrismTuple_injective hw pos hx,hcell⟩

end AsymptoticSierksma
end
end PortAffineDiskGridSupportGeometry

/-! ### AffineDiskGridShell -/
section PortAffineDiskGridShell
/-! A concrete outer grid shell with even offset. The inner grid is translated
by two lattice units, preserving the global parity rank. Every simplex meeting
the shell clamps into a single proper boundary side; its inner product vertices
therefore omit an actual original output position. -/


noncomputable section
namespace AsymptoticSierksma

def gridEvenEmbed {L q : ℕ} (v : Fin q → Fin (L+1)) : Fin q → Fin (L+5) :=
  fun i => ⟨(v i).val+2,by omega⟩

def gridEvenClamp {L q : ℕ} (v : Fin q → Fin (L+5)) : Fin q → Fin (L+1) :=
  fun i => ⟨min L ((v i).val-2),by omega⟩

def GridInnerVertex {L q : ℕ} (v : Fin q → Fin (L+5)) : Prop :=
  ∀ i, 2 ≤ (v i).val ∧ (v i).val ≤ L+2

@[simp] theorem gridEvenClamp_embed {L q : ℕ} (v : Fin q → Fin (L+1)) :
    gridEvenClamp (gridEvenEmbed v) = v := by
  funext i
  apply Fin.ext
  simp only [gridEvenClamp,gridEvenEmbed]
  omega

theorem gridEvenEmbed_clamp {L q : ℕ} (v : Fin q → Fin (L+5)) (hv : GridInnerVertex v) :
    gridEvenEmbed (gridEvenClamp v) = v := by
  funext i
  apply Fin.ext
  have hi := hv i
  simp only [gridEvenClamp,gridEvenEmbed]
  omega

@[simp] theorem gridRank_evenEmbed {L q : ℕ} (v : Fin q → Fin (L+1)) :
    gridRank (gridEvenEmbed v) = gridRank v := by
  unfold gridRank
  apply Finset.sum_congr rfl
  intro i _
  simp [gridEvenEmbed,Nat.add_mod]

theorem gridRank_evenClamp_of_inner {L q : ℕ} (v : Fin q → Fin (L+5))
    (hv : GridInnerVertex v) : gridRank (gridEvenClamp v) = gridRank v := by
  rw [← gridRank_evenEmbed,gridEvenEmbed_clamp v hv]

/-- Every vertex of a grid simplex lies in the same literal adjacent cube. -/
theorem gridComplex_coordinate_bounds {L q : ℕ} (t : Finset (Fin q → Fin (L+1)))
    (ht : t ∈ gridComplex L q) :
    ∃ a : Fin q → Fin L, ∀ v ∈ t, ∀ i, (a i).val ≤ (v i).val ∧ (v i).val ≤ (a i).val+1 := by
  obtain ⟨a,σ,hsub⟩ := ht.2
  refine ⟨a,?_⟩
  intro v hv i
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp (hsub hv)
  unfold gridPathVertex gridCorner
  split
  · exact ⟨(gridEndpoint_bounds (a i)).2.2.1,(gridEndpoint_bounds (a i)).2.2.2⟩
  · exact ⟨(gridEndpoint_bounds (a i)).1,(gridEndpoint_bounds (a i)).2.1⟩

/-- One outside vertex forces the entire clamped simplex onto one common
inner-cube boundary side, including all its inside and outside vertices. -/
theorem gridEvenClamp_shell_boundary_of_bounds {L q : ℕ}
    (t : Finset (Fin q → Fin (L+5)))
    (hcell : ∃ a : Fin q → Fin (L+4), ∀ v ∈ t, ∀ i,
      (a i).val ≤ (v i).val ∧ (v i).val ≤ (a i).val+1)
    (hout : ∃ v ∈ t, ¬ GridInnerVertex v) :
    GridBoundaryFace (t.image gridEvenClamp) := by
  classical
  obtain ⟨a,ha⟩ := hcell
  obtain ⟨u,hu,hou⟩ := hout
  simp only [GridInnerVertex,not_forall,not_and_or,not_le] at hou
  obtain ⟨i,hi⟩ := hou
  have hui := ha u hu i
  refine ⟨i,?_⟩
  rcases hi with hlo | hhi
  · left
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    have hvi := ha v hv i
    change min L ((v i).val-2) = 0
    omega
  · right
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    have hvi := ha v hv i
    change min L ((v i).val-2) = L
    omega

theorem gridEvenClamp_shell_boundary {L q : ℕ}
    (t : Finset (Fin q → Fin (L+5))) (ht : t ∈ gridComplex (L+4) q)
    (hout : ∃ v ∈ t, ¬ GridInnerVertex v) : GridBoundaryFace (t.image gridEvenClamp) :=
  gridEvenClamp_shell_boundary_of_bounds t (gridComplex_coordinate_bounds t ht) hout

/-- The full extended-grid rank omits an extreme value on all inner vertices
of a shell simplex. No rank of a clamped outside vertex is used. -/
theorem gridShell_inner_rank_extreme_of_bounds {L q : ℕ}
    (t : Finset (Fin q → Fin (L+5)))
    (hcell : ∃ a : Fin q → Fin (L+4), ∀ v ∈ t, ∀ i,
      (a i).val ≤ (v i).val ∧ (v i).val ≤ (a i).val+1)
    (hout : ∃ v ∈ t, ¬ GridInnerVertex v) :
    (∀ v ∈ t, GridInnerVertex v → gridRank v < q) ∨
      (∀ v ∈ t, GridInnerVertex v → 0 < gridRank v) := by
  classical
  have h := gridBoundary_rank_extreme (t.image gridEvenClamp)
    (gridEvenClamp_shell_boundary_of_bounds t hcell hout)
  rcases h with h | h
  · left
    intro v hv hin
    have hh := h (gridEvenClamp v) (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
    rwa [gridRank_evenClamp_of_inner v hin] at hh
  · right
    intro v hv hin
    have hh := h (gridEvenClamp v) (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
    rwa [gridRank_evenClamp_of_inner v hin] at hh

theorem gridShell_inner_rank_extreme {L q : ℕ}
    (t : Finset (Fin q → Fin (L+5))) (ht : t ∈ gridComplex (L+4) q)
    (hout : ∃ v ∈ t, ¬ GridInnerVertex v) :
    (∀ v ∈ t, GridInnerVertex v → gridRank v < q) ∨
      (∀ v ∈ t, GridInnerVertex v → 0 < gridRank v) :=
  gridShell_inner_rank_extreme_of_bounds t (gridComplex_coordinate_bounds t ht) hout

/-- Actual output positions `input position + full grid rank` miss a common
original label on the entire inner part of each mixed shell product simplex. -/
theorem gridShell_inner_output_missing_of_bounds {L q : ℕ} (m : ℕ)
    (t : Finset (Fin q → Fin (L+5)))
    (hcell : ∃ a : Fin q → Fin (L+4), ∀ v ∈ t, ∀ i,
      (a i).val ≤ (v i).val ∧ (v i).val ≤ (a i).val+1)
    (hout : ∃ v ∈ t, ¬ GridInnerVertex v) :
    ∃ j₀ : Fin (m+q+1), ∀ (i : Fin (m+1)) (v), v ∈ t → GridInnerVertex v →
      i.val + gridRank v ≠ j₀.val := by
  rcases gridShell_inner_rank_extreme_of_bounds t hcell hout with h | h
  · refine ⟨Fin.last (m+q),?_⟩
    intro i v hv hin
    have hh := h v hv hin
    have hi := i.isLt
    simp only [Fin.val_last]
    omega
  · refine ⟨0,?_⟩
    intro i v hv hin
    have hh := h v hv hin
    simp only [Fin.val_zero]
    omega

theorem gridShell_inner_output_missing {L q : ℕ} (m : ℕ)
    (t : Finset (Fin q → Fin (L+5))) (ht : t ∈ gridComplex (L+4) q)
    (hout : ∃ v ∈ t, ¬ GridInnerVertex v) :
    ∃ j₀ : Fin (m+q+1), ∀ (i : Fin (m+1)) (v), v ∈ t → GridInnerVertex v →
      i.val + gridRank v ≠ j₀.val :=
  gridShell_inner_output_missing_of_bounds m t (gridComplex_coordinate_bounds t ht) hout

/-- Clamping is nonexpansive on the integer coordinates of one adjacent cube. -/
theorem gridEvenClamp_coordinate_step_of_bounds {L q : ℕ}
    (t : Finset (Fin q → Fin (L+5)))
    (hcell : ∃ a : Fin q → Fin (L+4), ∀ v ∈ t, ∀ i,
      (a i).val ≤ (v i).val ∧ (v i).val ≤ (a i).val+1)
    (v w : Fin q → Fin (L+5)) (hv : v ∈ t) (hw : w ∈ t) (i : Fin q) :
    (gridEvenClamp v i).val ≤ (gridEvenClamp w i).val+1 ∧
      (gridEvenClamp w i).val ≤ (gridEvenClamp v i).val+1 := by
  obtain ⟨a,ha⟩ := hcell
  have hvi := ha v hv i
  have hwi := ha w hw i
  simp only [gridEvenClamp]
  omega

theorem gridEvenClamp_coordinate_step {L q : ℕ}
    (t : Finset (Fin q → Fin (L+5))) (ht : t ∈ gridComplex (L+4) q)
    (v w : Fin q → Fin (L+5)) (hv : v ∈ t) (hw : w ∈ t) (i : Fin q) :
    (gridEvenClamp v i).val ≤ (gridEvenClamp w i).val+1 ∧
      (gridEvenClamp w i).val ≤ (gridEvenClamp v i).val+1 :=
  gridEvenClamp_coordinate_step_of_bounds t (gridComplex_coordinate_bounds t ht) v w hv hw i

/-- The clamped shell simplex has the same mesh bound as an inner grid cell,
even when its clamped vertices repeat or do not fill an inner top simplex. -/
theorem gridEvenClamp_mesh_of_bounds {L q : ℕ} (hL : 0 < L)
    (t : Finset (Fin q → Fin (L+5)))
    (hcell : ∃ a : Fin q → Fin (L+4), ∀ v ∈ t, ∀ i,
      (a i).val ≤ (v i).val ∧ (v i).val ≤ (a i).val+1) :
    Metric.diam (gridPoint '' ((t.image gridEvenClamp : Finset (Fin q → Fin (L+1))) :
      Set (Fin q → Fin (L+1)))) ≤ 2/L := by
  classical
  have hLp : (0:ℝ) < L := by exact_mod_cast hL
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  obtain ⟨u₀,hu₀,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨v₀,hv₀,rfl⟩ := Finset.mem_image.mp hv
  apply (dist_pi_le_iff (by positivity : (0:ℝ) ≤ 2/L)).mpr
  intro i
  obtain ⟨huv,hvu⟩ := gridEvenClamp_coordinate_step_of_bounds t hcell u₀ v₀ hu₀ hv₀ i
  have huv' : ((gridEvenClamp u₀ i).val:ℝ) ≤ (gridEvenClamp v₀ i).val+1 := by exact_mod_cast huv
  have hvu' : ((gridEvenClamp v₀ i).val:ℝ) ≤ (gridEvenClamp u₀ i).val+1 := by exact_mod_cast hvu
  have habs : |((gridEvenClamp u₀ i).val:ℝ)-(gridEvenClamp v₀ i).val| ≤ 1 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  rw [Real.dist_eq,show gridPoint (gridEvenClamp u₀) i-gridPoint (gridEvenClamp v₀) i =
    (2/(L:ℝ))*((gridEvenClamp u₀ i).val-(gridEvenClamp v₀ i).val) by unfold gridPoint; ring,
    abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2/(L:ℝ))]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left habs (by positivity : (0:ℝ) ≤ 2/(L:ℝ))

theorem gridEvenClamp_mesh {L q : ℕ} (hL : 0 < L)
    (t : Finset (Fin q → Fin (L+5))) (ht : t ∈ gridComplex (L+4) q) :
    Metric.diam (gridPoint '' ((t.image gridEvenClamp : Finset (Fin q → Fin (L+1))) :
      Set (Fin q → Fin (L+1)))) ≤ 2/L :=
  gridEvenClamp_mesh_of_bounds hL t (gridComplex_coordinate_bounds t ht)

end AsymptoticSierksma
end
end PortAffineDiskGridShell

/-! ### AffineDiskGridFine -/
section PortAffineDiskGridFine
noncomputable section
namespace AsymptoticSierksma
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual unit direction in the fixed subspace associated to a cube point. -/
def embeddedGridDirection {q : ℕ} (e : (Fin q→ℝ) ≃ₗ[ℝ] E) (y : Fin q→ℝ) : E :=
  NormedSpace.normalize (e y)

/-- Every sufficiently fine grid, not just one chosen grid, gives the required
uniform boundary estimate in the inherited norm of the actual fixed space. -/
theorem exists_grid_boundary_radial_threshold {q : ℕ}
    (e : (Fin q→ℝ) ≃ₗ[ℝ] E) (ε : ℝ) (hε : 0<ε) :
    ∃N:ℕ,0< N ∧ ∀L:ℕ,N≤ L → ∀t∈gridBoundaryComplex L q,
      ∀y∈convexHull ℝ (gridPoint '' (t : Set (Fin q→ Fin (L+1)))),∀v∈t,
      dist (embeddedGridDirection e y) (embeddedGridDirection e (gridPoint v))<ε := by
  have hecont := e.toLinearMap.continuous_of_finiteDimensional
  let S : Set (Fin q→ℝ) := Metric.sphere 0 1
  have hnonzero (z : Fin q→ℝ) (hz : z∈S) : e z≠0 := by
    intro h
    have hz0 : z=0 := e.injective (by simpa using h)
    simpa [S,hz0] using hz
  have hcont : ContinuousOn (embeddedGridDirection e) S := by
    exact (hecont.norm.continuousOn.inv₀
      (fun z hz=>norm_ne_zero_iff.mpr (hnonzero z hz))).smul hecont.continuousOn
  have huc := (isCompact_sphere (0 : Fin q→ℝ) 1).uniformContinuousOn_of_continuous hcont
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1:ℝ) (2/δ))
  have hN0 : 0< N := by
    have hh := (le_max_left (1:ℝ) (2/δ)).trans_lt hN
    exact_mod_cast (show (0:ℝ)< N by linarith)
  refine ⟨N,hN0,?_⟩
  intro L hNL t ht y hy v hv
  have hL : 0< L := hN0.trans_le hNL
  have hLp : (0:ℝ)< L := by exact_mod_cast hL
  have hNL' : (N:ℝ)≤ L := by exact_mod_cast hNL
  have hstep : (2:ℝ)/L<δ := by
    apply (div_lt_iff₀ hLp).mpr
    have hNδ := (div_lt_iff₀ hδ).mp ((le_max_right (1:ℝ) (2/δ)).trans_lt hN)
    nlinarith
  have hyS : y∈S := by
    simpa [S] using gridBoundary_hull_norm hL t ht.2 y hy
  have hvh := subset_convexHull ℝ _ (Set.mem_image_of_mem gridPoint hv)
  have hvS : gridPoint v∈S := by
    simpa [S] using gridBoundary_hull_norm hL t ht.2 (gridPoint v) hvh
  apply hclose y hyS (gridPoint v) hvS
  have hdist := Metric.dist_le_diam_of_mem
    (isBounded_convexHull.mpr (t.finite_toSet.image gridPoint).isBounded) hy hvh
  rw [convexHull_diam] at hdist
  exact hdist.trans_lt ((gridComplex_mesh hL t ht.1).trans_lt hstep)

/-- The radial directions really are unit vectors, with no unproved
normalization or nonzero premise at boundary points. -/
theorem embeddedGridDirection_unit {q L : ℕ} (e : (Fin q→ℝ) ≃ₗ[ℝ] E)
    (hL : 0< L) (t : Finset (Fin q→ Fin (L+1))) (ht : GridBoundaryFace t)
    (y : Fin q→ℝ) (hy : y∈convexHull ℝ (gridPoint '' (t : Set (Fin q→ Fin (L+1))))) :
    ‖embeddedGridDirection e y‖=1 := by
  apply NormedSpace.norm_normalize
  intro hz
  have hy0 : y=0 := e.injective (by simpa using hz)
  have hnorm := gridBoundary_hull_norm hL t ht y hy
  simp [hy0] at hnorm

/-- The manuscript's actual Euclidean fixed subspace admits an arbitrarily
fine parity grid with the required uniform boundary direction estimate. -/
theorem exists_affineDisk_grid_radial_threshold (p r d : ℕ) [NeZero p]
    (ε : ℝ) (hε : 0<ε) :
    ∃N:ℕ,0< N ∧ ∀L:ℕ,N≤ L → ∀t∈gridBoundaryComplex L ((r-p)*(d+1)),
      ∀y∈convexHull ℝ (gridPoint '' (t : Set (Fin ((r-p)*(d+1))→ Fin (L+1)))),∀v∈t,
      dist (embeddedGridDirection (affineDiskFixedCoordinates p r d) y)
        (embeddedGridDirection (affineDiskFixedCoordinates p r d) (gridPoint v))<ε :=
  exists_grid_boundary_radial_threshold (affineDiskFixedCoordinates p r d) ε hε

end AsymptoticSierksma
end
end PortAffineDiskGridFine
