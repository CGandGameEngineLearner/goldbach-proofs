import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.EquivariantRefinement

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

/-! ### OrderedListChains -/
section PortOrderedListChains
/-! Integral augmented ordered-list chains. These are the actual alternating
deletion chains before passing to the normalized (degenerate-free) quotient.
Their cone identity supplies signed barycentric subdivision directly. -/


noncomputable section
namespace AsymptoticSierksma

abbrev OrderedListChain (V : Type*) := List V →₀ ℤ

def orderedListCone {V : Type*} (v : V) : OrderedListChain V →ₗ[ℤ] OrderedListChain V :=
  Finsupp.lmapDomain ℤ ℤ (List.cons v)

@[simp] theorem orderedListCone_single {V : Type*} (v : V) (l : List V) (a : ℤ) :
    orderedListCone v (Finsupp.single l a) = Finsupp.single (v::l) a := by
  simp [orderedListCone]

/-- The empty list is the augmented degree -1 generator. -/
def orderedListBoundaryWord {V : Type*} : List V → OrderedListChain V
  | [] => 0
  | v::l => Finsupp.single l 1 - orderedListCone v (orderedListBoundaryWord l)

def orderedListBoundary (V : Type*) : OrderedListChain V →ₗ[ℤ] OrderedListChain V :=
  Finsupp.linearCombination ℤ orderedListBoundaryWord

@[simp] theorem orderedListBoundary_single {V : Type*} (l : List V) (a : ℤ) :
    orderedListBoundary V (Finsupp.single l a) = a • orderedListBoundaryWord l := by
  simp [orderedListBoundary]

/-- The signed cone contraction, including augmented degree zero. -/
theorem orderedListBoundary_cone {V : Type*} (v : V) (z : OrderedListChain V) :
    orderedListBoundary V (orderedListCone v z) =
      z - orderedListCone v (orderedListBoundary V z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single l a =>
    simp only [orderedListCone_single, orderedListBoundary_single, orderedListBoundaryWord,
      smul_sub, map_smul]
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem orderedListBoundaryWord_squared {V : Type*} (l : List V) :
    orderedListBoundary V (orderedListBoundaryWord l) = 0 := by
  induction l with
  | nil => simp [orderedListBoundaryWord]
  | cons v l ih =>
    rw [orderedListBoundaryWord, map_sub, orderedListBoundary_single, one_smul,
      orderedListBoundary_cone, ih, map_zero, sub_zero, sub_self]

/-- Genuine alternating deletion squares to zero on every integral chain. -/
theorem orderedListBoundary_squared {V : Type*} (z : OrderedListChain V) :
    orderedListBoundary V (orderedListBoundary V z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single l a => simp [orderedListBoundaryWord_squared]

/-- Vertex maps act on actual list chains, including possible degeneracies. -/
def orderedListChainMap {V W : Type*} (f : V → W) :
    OrderedListChain V →ₗ[ℤ] OrderedListChain W :=
  Finsupp.lmapDomain ℤ ℤ (List.map f)

@[simp] theorem orderedListChainMap_single {V W : Type*} (f : V → W)
    (l : List V) (a : ℤ) :
    orderedListChainMap f (Finsupp.single l a) = Finsupp.single (l.map f) a := by
  simp [orderedListChainMap]

theorem orderedListChainMap_cone {V W : Type*} (f : V → W) (v : V)
    (z : OrderedListChain V) :
    orderedListChainMap f (orderedListCone v z) =
      orderedListCone (f v) (orderedListChainMap f z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l a => simp

theorem orderedListChainMap_boundaryWord {V W : Type*} (f : V → W) (l : List V) :
    orderedListChainMap f (orderedListBoundaryWord l) =
      orderedListBoundaryWord (l.map f) := by
  induction l with
  | nil => simp [orderedListBoundaryWord]
  | cons v l ih =>
    simp only [orderedListBoundaryWord, map_sub, orderedListChainMap_single,
      orderedListChainMap_cone, ih, List.map_cons]

/-- Actual vertex maps commute with the signed integral boundary. -/
theorem orderedListChainMap_boundary {V W : Type*} (f : V → W) (z : OrderedListChain V) :
    orderedListChainMap f (orderedListBoundary V z) =
      orderedListBoundary W (orderedListChainMap f z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l a => simp [orderedListChainMap_boundaryWord]

end AsymptoticSierksma
end
end PortOrderedListChains

/-! ### BarycentricChains -/
section PortBarycentricChains
/-! Explicit signed barycentric subdivision on augmented ordered chains.
The parameter counts vertices (so a q-simplex has parameter q+1). -/


noncomputable section
namespace AsymptoticSierksma

/-- Recursively cone the subdivided boundary to the whole face barycenter.
Faces are represented by their actual vertex finite sets. -/
def barycentricChainWord {V : Type*} [DecidableEq V] : ℕ → List V → OrderedListChain (Finset V)
  | 0, _ => Finsupp.single [] 1
  | n+1, l => by
    classical
    exact orderedListCone l.toFinset
      (Finsupp.linearCombination ℤ (barycentricChainWord n) (orderedListBoundaryWord l))

def barycentricChainMap (V : Type*) [DecidableEq V] (n : ℕ) :
    OrderedListChain V →ₗ[ℤ] OrderedListChain (Finset V) :=
  Finsupp.linearCombination ℤ (barycentricChainWord n)

@[simp] theorem barycentricChainMap_single {V : Type*} [DecidableEq V] (n : ℕ) (l : List V) (a : ℤ) :
    barycentricChainMap V n (Finsupp.single l a) = a • barycentricChainWord n l := by
  simp [barycentricChainMap]

theorem barycentricChainWord_succ {V : Type*} [DecidableEq V] (n : ℕ) (l : List V) :
    barycentricChainWord (n+1) l =
      orderedListCone l.toFinset (barycentricChainMap V n (orderedListBoundaryWord l)) := by
  classical
  rfl

theorem boundary_barycentricChainMap_zero {V : Type*} [DecidableEq V] (z : OrderedListChain V) :
    orderedListBoundary (Finset V) (barycentricChainMap V 0 z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l a => simp [barycentricChainWord, orderedListBoundaryWord]

/-- The signed recursive subdivision really commutes with the boundary.
This holds on arbitrary integral chains, before quotienting degeneracies. -/
theorem barycentricChainMap_boundary {V : Type*} [DecidableEq V] (n : ℕ) (z : OrderedListChain V) :
    orderedListBoundary (Finset V) (barycentricChainMap V (n+1) z) =
      barycentricChainMap V n (orderedListBoundary V z) := by
  induction n generalizing z with
  | zero =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | single l a =>
      simp only [barycentricChainMap_single, map_smul, barycentricChainWord_succ,
        orderedListBoundary_cone, boundary_barycentricChainMap_zero, map_zero, sub_zero,
        orderedListBoundary_single]
  | succ n ih =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | single l a =>
      simp only [barycentricChainMap_single, map_smul, barycentricChainWord_succ,
        orderedListBoundary_cone, ih, orderedListBoundaryWord_squared, map_zero,
        sub_zero, orderedListBoundary_single]

end AsymptoticSierksma
end
end PortBarycentricChains

/-! ### OrderedListChainSupport -/
section PortOrderedListChainSupport
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Integral list chains of exact length whose vertices lie in a fixed carrier. -/
def orderedListSupported (V : Type*) (n : ℕ) (S : Set V) : Submodule ℤ (OrderedListChain V) :=
  Finsupp.supported ℤ ℤ {l | l.length=n ∧ ∀ v∈l, v∈S}

/-- Checking the generators in the actual support suffices for any linear map. -/
theorem orderedListMap_mem_of_supported {V W : Type*}
    (L : OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (P : Set (List V)) (U : Submodule ℤ (OrderedListChain W))
    (z : OrderedListChain V) (hz : z∈Finsupp.supported ℤ ℤ P)
    (hword : ∀ l∈P, L (Finsupp.single l 1)∈U) : L z∈U := by
  classical
  have he : z=∑ l∈z.support, z l • Finsupp.single l 1 := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single z).symm
  rw [he,map_sum]
  apply U.sum_mem
  intro l hl
  rw [map_smul]
  exact U.smul_mem _ (hword l ((Finsupp.mem_supported ℤ z).mp hz hl))

/-- Cone support is the image of the old support under cons. -/
theorem orderedListCone_supported {V : Type*} (v : V) (P : Set (List V))
    (z : OrderedListChain V) (hz : z∈Finsupp.supported ℤ ℤ P) :
    orderedListCone v z∈Finsupp.supported ℤ ℤ (List.cons v '' P) := by
  apply orderedListMap_mem_of_supported (orderedListCone v) P _ z hz
  intro l hl
  rw [orderedListCone_single]
  exact Finsupp.single_mem_supported ℤ 1 ⟨l,hl,rfl⟩

/-- Every boundary word is an actual one-vertex deletion in length and carrier. -/
theorem orderedListBoundaryWord_supported {V : Type*} (l : List V) :
    orderedListBoundaryWord l∈Finsupp.supported ℤ ℤ
      {m : List V | m.length+1=l.length ∧ ∀ v∈m, v∈l} := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons v l ih =>
    rw [orderedListBoundaryWord]
    apply Submodule.sub_mem
    · apply Finsupp.single_mem_supported
      exact ⟨rfl,fun x hx => List.mem_cons_of_mem v hx⟩
    · have hcone := orderedListCone_supported v _ _ ih
      apply (Finsupp.supported_mono (M:=ℤ) (R:=ℤ) ?_) hcone
      rintro m ⟨s,hs,rfl⟩
      refine ⟨by have hh := hs.1; simp only [List.length_cons]; omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem v (hs.2 x hx)

/-- Boundary lowers exact list length by one and preserves the vertex carrier. -/
theorem orderedListBoundary_supported {V : Type*} (n : ℕ) (S : Set V)
    (z : OrderedListChain V) (hz : z∈orderedListSupported V (n+1) S) :
    orderedListBoundary V z∈orderedListSupported V n S := by
  apply orderedListMap_mem_of_supported (orderedListBoundary V)
    {l | l.length=n+1 ∧ ∀ v∈l,v∈S} _ z hz
  intro l hl
  rw [orderedListBoundary_single,one_smul]
  apply (Finsupp.supported_mono (M:=ℤ) (R:=ℤ) ?_)
    (orderedListBoundaryWord_supported l)
  intro m hm
  exact ⟨by have hh := hm.1; have hh' := hl.1; omega,fun v hv => hl.2 v (hm.2 v hv)⟩

/-- Coning raises exact list length and adjoins only its apex to the carrier. -/
theorem orderedListCone_length_carrier {V : Type*} (v : V) (n : ℕ) (S : Set V)
    (z : OrderedListChain V) (hz : z∈orderedListSupported V n S) :
    orderedListCone v z∈orderedListSupported V (n+1) (insert v S) := by
  have hcone := orderedListCone_supported v _ z hz
  apply (Finsupp.supported_mono (M:=ℤ) (R:=ℤ) ?_) hcone
  rintro m ⟨l,hl,rfl⟩
  refine ⟨by simp [hl.1],?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (hl.2 x hx)

/-- If the apex is already allowed, coning preserves that same carrier. -/
theorem orderedListCone_length_supported {V : Type*} (v : V) (n : ℕ) (S : Set V)
    (hv : v∈S) (z : OrderedListChain V) (hz : z∈orderedListSupported V n S) :
    orderedListCone v z∈orderedListSupported V (n+1) S := by
  simpa only [Set.insert_eq_of_mem hv] using orderedListCone_length_carrier v n S z hz

end AsymptoticSierksma
end
end PortOrderedListChainSupport

/-! ### CarrierHomotopy -/
section PortCarrierHomotopy
noncomputable section
namespace AsymptoticSierksma

/-- Equality of linear maps on the actual supported generators extends to
all chains with that support, allowing arbitrary cancellations. -/
theorem orderedListMap_eq_of_supported {V W : Type*}
    (L K : OrderedListChain V →ₗ[ℤ] OrderedListChain W) (P : Set (List V))
    (z : OrderedListChain V) (hz : z∈Finsupp.supported ℤ ℤ P)
    (hword : ∀l∈P,L (Finsupp.single l 1)=K (Finsupp.single l 1)) : L z=K z := by
  have h := orderedListMap_mem_of_supported (L-K) P ⊥ z hz (by
    intro l hl
    simpa only [LinearMap.sub_apply,Submodule.mem_bot,sub_eq_zero] using hword l hl)
  simpa only [LinearMap.sub_apply,Submodule.mem_bot,sub_eq_zero] using h

/-- Recursive cone construction of a carrier homotopy; the parameter is
the number of vertices, including the augmented empty generator. -/
def carrierHomotopyWord {V : Type*}
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V) :
    ℕ → List V → OrderedListChain V
  | 0, _ => 0
  | n+1, l => orderedListCone (anchor l)
      (A (n+1) (Finsupp.single l 1) - Finsupp.single l 1 -
        Finsupp.linearCombination ℤ (carrierHomotopyWord A anchor n) (orderedListBoundaryWord l))

def carrierHomotopy {V : Type*}
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V) (n : ℕ) :
    OrderedListChain V →ₗ[ℤ] OrderedListChain V :=
  Finsupp.linearCombination ℤ (carrierHomotopyWord A anchor n)

@[simp]
theorem carrierHomotopy_single {V : Type*}
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V)
    (n : ℕ) (l : List V) (c : ℤ) :
    carrierHomotopy A anchor n (Finsupp.single l c) = c • carrierHomotopyWord A anchor n l := by
  simp [carrierHomotopy]

@[simp]
theorem carrierHomotopy_zero {V : Type*}
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V) :
    carrierHomotopy A anchor 0 = 0 := by
  ext l c
  simp [carrierHomotopyWord]

theorem carrierHomotopy_succ_single {V : Type*}
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V)
    (n : ℕ) (l : List V) :
    carrierHomotopy A anchor (n+1) (Finsupp.single l 1) =
      orderedListCone (anchor l) (A (n+1) (Finsupp.single l 1) - Finsupp.single l 1 -
        carrierHomotopy A anchor n (orderedListBoundaryWord l)) := by
  rw [carrierHomotopy_single,one_smul]
  rfl

/-- The actual chain homotopy identity from an augmented degreewise chain
map to the identity, proved on every chain of the indicated degree. -/
theorem carrierHomotopy_identity {V : Type*}
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V)
    (hA : ∀n z,orderedListBoundary V (A (n+1) z)=A n (orderedListBoundary V z))
    (haug : A 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (n : ℕ) (z : OrderedListChain V) (hz : z∈orderedListSupported V n Set.univ) :
    orderedListBoundary V (carrierHomotopy A anchor n z) +
      carrierHomotopy A anchor (n-1) (orderedListBoundary V z) = A n z-z := by
  induction n generalizing z with
  | zero =>
    have hw (l : List V) (hl : l.length=0 ∧ ∀v∈l,v∈(Set.univ : Set V)) :
        ((orderedListBoundary V).comp (carrierHomotopy A anchor 0) +
          (carrierHomotopy A anchor (0-1)).comp (orderedListBoundary V)) (Finsupp.single l 1) =
        (A 0 - (LinearMap.id : OrderedListChain V →ₗ[ℤ] OrderedListChain V)) (Finsupp.single l 1) := by
      have hl0 : l=[] := List.length_eq_zero_iff.mp hl.1
      subst l
      simp [haug]
    have he := orderedListMap_eq_of_supported
      ((orderedListBoundary V).comp (carrierHomotopy A anchor 0) +
        (carrierHomotopy A anchor (0-1)).comp (orderedListBoundary V))
      (A 0 - (LinearMap.id : OrderedListChain V →ₗ[ℤ] OrderedListChain V)) _ z hz hw
    simpa only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply] using he
  | succ n ih =>
    have hw (l : List V) (hl : l.length=n+1 ∧ ∀v∈l,v∈(Set.univ : Set V)) :
        ((orderedListBoundary V).comp (carrierHomotopy A anchor (n+1)) +
          (carrierHomotopy A anchor ((n+1)-1)).comp (orderedListBoundary V)) (Finsupp.single l 1) =
        (A (n+1) - (LinearMap.id : OrderedListChain V →ₗ[ℤ] OrderedListChain V)) (Finsupp.single l 1) := by
      have hb : orderedListBoundaryWord l∈orderedListSupported V n Set.univ := by
        have hs : Finsupp.single l (1:ℤ)∈orderedListSupported V (n+1) Set.univ :=
          Finsupp.single_mem_supported ℤ 1 hl
        simpa only [orderedListBoundary_single,one_smul] using orderedListBoundary_supported n Set.univ _ hs
      have hi := ih (orderedListBoundaryWord l) hb
      simp only [orderedListBoundaryWord_squared,map_zero,add_zero] at hi
      have he : orderedListBoundary V
          (A (n+1) (Finsupp.single l 1)-Finsupp.single l 1-
            carrierHomotopy A anchor n (orderedListBoundaryWord l)) = 0 := by
        rw [map_sub,map_sub,hA,orderedListBoundary_single,one_smul,hi]
        abel
      simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
        Nat.add_sub_cancel]
      rw [carrierHomotopy_succ_single,orderedListBoundary_cone,he,map_zero,sub_zero,
        orderedListBoundary_single,one_smul]
      abel
    have he := orderedListMap_eq_of_supported
      ((orderedListBoundary V).comp (carrierHomotopy A anchor (n+1)) +
        (carrierHomotopy A anchor ((n+1)-1)).comp (orderedListBoundary V))
      (A (n+1) - (LinearMap.id : OrderedListChain V →ₗ[ℤ] OrderedListChain V)) _ z hz hw
    simpa only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply] using he

/-- If the chain map preserves a carrier, the recursive homotopy does too.
The apex is chosen from the original nonempty simplex. -/
theorem carrierHomotopy_supported {V : Type*}
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V)
    (hanchor : ∀l,l≠[]→anchor l∈l) (S : Set V)
    (hA : ∀n z,z∈orderedListSupported V n S → A n z∈orderedListSupported V n S)
    (n : ℕ) (z : OrderedListChain V) (hz : z∈orderedListSupported V n S) :
    carrierHomotopy A anchor n z∈orderedListSupported V (n+1) S := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    apply orderedListMap_mem_of_supported (carrierHomotopy A anchor (n+1)) _ _ z hz
    intro l hl
    rw [carrierHomotopy_succ_single]
    have hlne : l≠[] := by intro he; simp [he] at hl
    apply orderedListCone_length_supported _ (n+1) S (hl.2 _ (hanchor l hlne))
    apply Submodule.sub_mem
    · apply Submodule.sub_mem
      · exact hA _ _ (Finsupp.single_mem_supported ℤ 1 hl)
      · exact Finsupp.single_mem_supported ℤ 1 hl
    · apply ih
      have hs := orderedListBoundary_supported n S (Finsupp.single l 1)
        (Finsupp.single_mem_supported ℤ 1 hl)
      simpa only [orderedListBoundary_single,one_smul] using hs

/-- The recursive carrier homotopy respects vertex maps whenever the
chain maps do and the nonempty-simplex apex choices agree. -/
theorem carrierHomotopy_natural {V W : Type*}
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V)
    (B : ℕ → OrderedListChain W →ₗ[ℤ] OrderedListChain W)
    (a : List V → V) (b : List W → W) (f : V → W)
    (hA : ∀n z,z∈orderedListSupported V n Set.univ →
      orderedListChainMap f (A n z)=B n (orderedListChainMap f z))
    (hab : ∀l,l≠[]→f (a l)=b (l.map f))
    (n : ℕ) (z : OrderedListChain V) (hz : z∈orderedListSupported V n Set.univ) :
    orderedListChainMap f (carrierHomotopy A a n z) =
      carrierHomotopy B b n (orderedListChainMap f z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hw (l : List V) (hl : l.length=n+1 ∧ ∀v∈l,v∈(Set.univ : Set V)) :
        ((orderedListChainMap f).comp (carrierHomotopy A a (n+1))) (Finsupp.single l 1) =
          ((carrierHomotopy B b (n+1)).comp (orderedListChainMap f)) (Finsupp.single l 1) := by
      have hb : orderedListBoundaryWord l∈orderedListSupported V n Set.univ := by
        have hs := orderedListBoundary_supported n Set.univ (Finsupp.single l 1)
          (Finsupp.single_mem_supported ℤ 1 hl)
        simpa only [orderedListBoundary_single,one_smul] using hs
      have hlne : l≠[] := by intro he; simp [he] at hl
      simp only [LinearMap.comp_apply,carrierHomotopy_succ_single,orderedListChainMap_single]
      have hAs := hA (n+1) (Finsupp.single l 1) (Finsupp.single_mem_supported ℤ 1 hl)
      simp only [orderedListChainMap_cone,map_sub,hAs,
        orderedListChainMap_single,ih _ hb,orderedListChainMap_boundaryWord,hab l hlne]
    have he := orderedListMap_eq_of_supported
      ((orderedListChainMap f).comp (carrierHomotopy A a (n+1)))
      ((carrierHomotopy B b (n+1)).comp (orderedListChainMap f)) _ z hz hw
    simpa only [LinearMap.comp_apply] using he

/-- The first listed original vertex is a carrier-preserving apex. The
arbitrary default is used only for the empty list, where the homotopy is zero. -/
def firstListAnchor {V : Type*} [Inhabited V] (l : List V) : V := l.headD default

theorem firstListAnchor_mem {V : Type*} [Inhabited V] (l : List V) (hl : l≠[]) :
    firstListAnchor l∈l := by
  cases l with
  | nil => contradiction
  | cons v l => simp [firstListAnchor]

/-- In particular, the chosen first-vertex apex is compatible with every
simultaneous color translation, without needing an invariant default vertex. -/
theorem firstListAnchor_natural {V W : Type*} [Inhabited V] [Inhabited W]
    (f : V → W) (l : List V) (hl : l≠[]) :
    f (firstListAnchor l)=firstListAnchor (l.map f) := by
  cases l with
  | nil => contradiction
  | cons v l => rfl

/-- Concrete first-vertex carrier homotopy, equivariant for every vertex
map compatible with the original degreewise chain maps. -/
theorem firstVertexHomotopy_natural {V W : Type*} [Inhabited V] [Inhabited W]
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V)
    (B : ℕ → OrderedListChain W →ₗ[ℤ] OrderedListChain W) (f : V → W)
    (hA : ∀n z,z∈orderedListSupported V n Set.univ →
      orderedListChainMap f (A n z)=B n (orderedListChainMap f z))
    (n : ℕ) (z : OrderedListChain V) (hz : z∈orderedListSupported V n Set.univ) :
    orderedListChainMap f (carrierHomotopy A firstListAnchor n z) =
      carrierHomotopy B firstListAnchor n (orderedListChainMap f z) :=
  carrierHomotopy_natural A B firstListAnchor firstListAnchor f hA
    (firstListAnchor_natural f) n z hz

end AsymptoticSierksma
end
end PortCarrierHomotopy

/-! ### BarycentricChainSupport -/
section PortBarycentricChainSupport
noncomputable section
namespace AsymptoticSierksma

/-- Each boundary term is literally a one-vertex sublist, not merely an
arbitrary list with the same vertex carrier. -/
theorem orderedListBoundaryWord_sublist {V : Type*} (l : List V) :
    orderedListBoundaryWord l ∈ Finsupp.supported ℤ ℤ
      {m : List V | m.length+1=l.length ∧ m.Sublist l} := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons v l ih =>
    rw [orderedListBoundaryWord]
    apply Submodule.sub_mem
    · exact Finsupp.single_mem_supported ℤ 1 ⟨rfl,List.sublist_cons_self v l⟩
    · have hcone := orderedListCone_supported v _ _ ih
      apply (Finsupp.supported_mono (M:=ℤ) (R:=ℤ) ?_) hcone
      rintro m ⟨s,hs,rfl⟩
      exact ⟨by have hh := hs.1; simp only [List.length_cons]; omega, hs.2.cons₂ v⟩

/-- Subdivision uses decreasing nonempty chains of actual subfaces. -/
def IsBarycentricWord {V : Type*} (S : Finset V) (n : ℕ) (w : List (Finset V)) : Prop :=
  w.length=n ∧ w.Pairwise (fun s t => t ⊂ s) ∧ ∀ s∈w, s.Nonempty ∧ s ⊆ S

/-- Every term of the actual signed subdivision is a genuine barycentric
simplex inside the original face, with exactly the original vertex count. -/
theorem barycentricChainWord_supported {V : Type*} [DecidableEq V]
    (n : ℕ) (l : List V) (hlen : l.length=n) (hnd : l.Nodup) :
    barycentricChainWord n l ∈ Finsupp.supported ℤ ℤ
      {w | IsBarycentricWord l.toFinset n w} := by
  induction n generalizing l with
  | zero =>
    exact Finsupp.single_mem_supported ℤ 1 (by simp [IsBarycentricWord])
  | succ n ih =>
    rw [barycentricChainWord_succ]
    change ((orderedListCone l.toFinset).comp (barycentricChainMap V n))
      (orderedListBoundaryWord l) ∈ _
    apply orderedListMap_mem_of_supported _
      {m : List V | m.length+1=l.length ∧ m.Sublist l} _ _
      (orderedListBoundaryWord_sublist l)
    intro m hm
    have hmn : m.length=n := by have hh := hm.1; omega
    have hmnd : m.Nodup := hm.2.nodup hnd
    have hmSub : m.toFinset ⊆ l.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (hm.2.subset (List.mem_toFinset.mp hx))
    have hmProper : m.toFinset ⊂ l.toFinset := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hmSub, ?_⟩
      intro he
      have hc := congrArg Finset.card he
      rw [List.toFinset_card_of_nodup hmnd, List.toFinset_card_of_nodup hnd] at hc
      omega
    simp only [LinearMap.comp_apply, barycentricChainMap_single, one_smul]
    have hcone := orderedListCone_supported l.toFinset _ _ (ih m hmn hmnd)
    apply (Finsupp.supported_mono (M:=ℤ) (R:=ℤ) ?_) hcone
    rintro w ⟨t,ht,rfl⟩
    refine ⟨by simp [ht.1], List.pairwise_cons.mpr ⟨?_,ht.2.1⟩, ?_⟩
    · intro s hs
      exact Finset.ssubset_of_subset_of_ssubset (ht.2.2 s hs).2 hmProper
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · refine ⟨?_,Finset.Subset.refl _⟩
        have hc : 0 < l.toFinset.card := by rw [List.toFinset_card_of_nodup hnd,hlen]; omega
        exact Finset.card_pos.mp hc
      · exact ⟨(ht.2.2 s hs).1, (ht.2.2 s hs).2.trans hmSub⟩

end AsymptoticSierksma
end
end PortBarycentricChainSupport

/-! ### BarycentricChainNaturality -/
section PortBarycentricChainNaturality
noncomputable section
namespace AsymptoticSierksma

/-- Subdivision commutes with every vertex map, including group actions.
Possible repeated vertices remain in the unnormalized ordered chain model. -/
theorem barycentricChainMap_natural {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (n : ℕ) (z : OrderedListChain V) :
    orderedListChainMap (Finset.image f) (barycentricChainMap V n z) =
      barycentricChainMap W n (orderedListChainMap f z) := by
  induction n generalizing z with
  | zero =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | single l a => simp [barycentricChainWord]
  | succ n ih =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | single l a =>
      simp only [barycentricChainMap_single, orderedListChainMap_single, map_smul,
        barycentricChainWord_succ, orderedListChainMap_cone, ih,
        orderedListChainMap_boundaryWord]
      have he : Finset.image f l.toFinset = (l.map f).toFinset := by
        ext w
        simp
      rw [he]

end AsymptoticSierksma
end
end PortBarycentricChainNaturality

/-! ### BarycentricCellChains -/
section PortBarycentricCellChains
/-! Signed subdivision into the actual vertices of a finite face complex.
The auxiliary fallback is never used on a genuine subdivision term. -/


noncomputable section
namespace AsymptoticSierksma
variable {V : Type*} [Fintype V]

def faceVertex (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (s : Finset V) : BarycentricVertex K := by
  classical
  exact if h : s ∈ K then ⟨s,h⟩ else fallback

theorem faceVertex_val (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (s : Finset V) (hs : s ∈ K) : (faceVertex K fallback s).val = s := by
  simp [faceVertex,hs]

def cellBarycentricChainMap (K : PreAbstractSimplicialComplex V)
    (fallback : BarycentricVertex K) (n : ℕ) :
    OrderedListChain V →ₗ[ℤ] OrderedListChain (BarycentricVertex K) := by
  classical
  exact (orderedListChainMap (faceVertex K fallback)).comp (barycentricChainMap V n)

theorem cellBarycentricChainMap_boundary (K : PreAbstractSimplicialComplex V)
    (fallback : BarycentricVertex K) (n : ℕ) (z : OrderedListChain V) :
    orderedListBoundary (BarycentricVertex K) (cellBarycentricChainMap K fallback (n+1) z) =
      cellBarycentricChainMap K fallback n (orderedListBoundary V z) := by
  classical
  simp only [cellBarycentricChainMap, LinearMap.comp_apply,
    ← orderedListChainMap_boundary, barycentricChainMap_boundary]

/-- Augmented valid ordered cells; the empty generator is retained in degree -1. -/
def IsOrderedComplexWord (K : PreAbstractSimplicialComplex V) (l : List V) : Prop := by
  classical
  exact l.Nodup ∧ (l=[] ∨ l.toFinset ∈ K)

theorem barycentricWord_faces_valid (K : PreAbstractSimplicialComplex V)
    (S : Finset V) (hS : S ∈ K) (n : ℕ) (w : List (Finset V))
    (hw : IsBarycentricWord S n w) : ∀ s∈w, s∈K := by
  intro s hs
  exact (K.isRelLowerSet_faces hS).2 (hw.2.2 s hs).2 (hw.2.2 s hs).1

/-- A genuine descending face-chain becomes a genuine subdivision cell.
In particular, no fallback vertex occurs in this conversion. -/
theorem barycentricWord_to_cell (K : PreAbstractSimplicialComplex V)
    (fallback : BarycentricVertex K) (S : Finset V) (hS : S ∈ K)
    (n : ℕ) (w : List (Finset V)) (hw : IsBarycentricWord S n w) :
    IsOrderedComplexWord (barycentricSubdivision K).toPreAbstractSimplicialComplex
      (w.map (faceVertex K fallback)) := by
  classical
  letI : DecidableEq (BarycentricVertex K) := Classical.decEq _
  have hvalid := barycentricWord_faces_valid K S hS n w hw
  have hval (s) (hs : s∈w) : (faceVertex K fallback s).val=s := faceVertex_val K fallback s (hvalid s hs)
  have hnd : w.Nodup := hw.2.1.imp (fun h => ne_of_gt h)
  refine ⟨hnd.map_on ?_, ?_⟩
  · intro s hs t ht he
    have hh := congrArg Subtype.val he
    simpa only [hval s hs,hval t ht] using hh
  · by_cases hnil : w=[]
    · exact Or.inl (by simp [hnil])
    · right
      refine ⟨?_,?_⟩
      · obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil w hnil
        exact ⟨faceVertex K fallback s, List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,hs,rfl⟩)⟩
      · intro s hs t ht hne
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
        have hab : a≠b := fun he => hne (congrArg (faceVertex K fallback) he)
        letI : Std.Symm (fun s t : Finset V => s⊆t ∨ t⊆s) := ⟨fun _ _ h => h.symm⟩
        have hp : w.Pairwise (fun s t => s⊆t ∨ t⊆s) := hw.2.1.imp (fun h => Or.inr h.le)
        have hrel := hp.forall ha hb hab
        simpa only [hval a ha,hval b hb] using hrel


/-- Integral augmented chains supported on actual ordered cells of a fixed length. -/
def orderedComplexChains (K : PreAbstractSimplicialComplex V) (n : ℕ) :
    Submodule ℤ (OrderedListChain V) :=
  Finsupp.supported ℤ ℤ {l | l.length=n ∧ IsOrderedComplexWord K l}

theorem IsOrderedComplexWord.sublist (K : PreAbstractSimplicialComplex V)
    {l m : List V} (hl : IsOrderedComplexWord K l) (hm : m.Sublist l) :
    IsOrderedComplexWord K m := by
  classical
  refine ⟨hm.nodup hl.1,?_⟩
  rcases hl.2 with rfl | hl
  · exact Or.inl (List.sublist_nil.mp hm)
  · by_cases he : m=[]
    · exact Or.inl he
    · right
      apply (K.isRelLowerSet_faces hl).2
      · intro v hv
        exact List.mem_toFinset.mpr (hm.subset (List.mem_toFinset.mp hv))
      · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil m he
        exact ⟨v,List.mem_toFinset.mpr hv⟩

/-- Signed boundary stays on genuine cells and lowers their exact length. -/
theorem orderedComplexChains_boundary (K : PreAbstractSimplicialComplex V)
    (n : ℕ) (z : OrderedListChain V) (hz : z∈orderedComplexChains K (n+1)) :
    orderedListBoundary V z∈orderedComplexChains K n := by
  apply orderedListMap_mem_of_supported (orderedListBoundary V)
    {l | l.length=n+1 ∧ IsOrderedComplexWord K l} _ z hz
  intro l hl
  rw [orderedListBoundary_single,one_smul]
  apply (Finsupp.supported_mono (M:=ℤ) (R:=ℤ) ?_) (orderedListBoundaryWord_sublist l)
  intro m hm
  exact ⟨by have := hl.1; have := hm.1; omega, hl.2.sublist K hm.2⟩

/-- Signed subdivision lands on actual subdivision cells of the same length. -/
theorem cellBarycentricChainMap_supported (K : PreAbstractSimplicialComplex V)
    (fallback : BarycentricVertex K) (n : ℕ) (z : OrderedListChain V)
    (hz : z∈orderedComplexChains K n) :
    cellBarycentricChainMap K fallback n z∈
      orderedComplexChains (barycentricSubdivision K).toPreAbstractSimplicialComplex n := by
  classical
  letI : Fintype (BarycentricVertex K) := Fintype.ofFinite _
  apply orderedListMap_mem_of_supported (cellBarycentricChainMap K fallback n)
    {l | l.length=n ∧ IsOrderedComplexWord K l} _ z hz
  intro l hl
  simp only [cellBarycentricChainMap,LinearMap.comp_apply,barycentricChainMap_single,one_smul]
  apply orderedListMap_mem_of_supported (orderedListChainMap (faceVertex K fallback))
    {w | IsBarycentricWord l.toFinset n w} _ _ (barycentricChainWord_supported n l hl.1 hl.2.1)
  intro w hw
  rw [orderedListChainMap_single]
  apply Finsupp.single_mem_supported
  refine ⟨by simpa using hw.1,?_⟩
  rcases hl.2.2 with he | hface
  · have hn : n=0 := by rw [he] at hl; exact hl.1.symm
    have hwempty : w=[] := List.length_eq_zero_iff.mp (by have := hw.1; omega)
    subst w
    exact ⟨by simp,Or.inl rfl⟩
  · exact barycentricWord_to_cell K fallback l.toFinset hface n w hw

/-- Agreement on the generators in the actual support gives equality. -/
theorem orderedListMaps_eq_of_supported {A B : Type*}
    (L M : OrderedListChain A →ₗ[ℤ] OrderedListChain B) (P : Set (List A))
    (z : OrderedListChain A) (hz : z∈Finsupp.supported ℤ ℤ P)
    (h : ∀ l∈P,L (Finsupp.single l 1)=M (Finsupp.single l 1)) : L z=M z := by
  have he : (L-M) z∈(⊥ : Submodule ℤ (OrderedListChain B)) := by
    apply orderedListMap_mem_of_supported (L-M) P _ z hz
    intro l hl
    simp only [LinearMap.sub_apply,h l hl,sub_self,Submodule.zero_mem]
  simpa only [Submodule.mem_bot,LinearMap.sub_apply,sub_eq_zero] using he

/-- Fallbacks have no effect on subdivision of actual ordered cells. -/
theorem cellBarycentricChainMap_fallback_independent (K : PreAbstractSimplicialComplex V)
    (f₁ f₂ : BarycentricVertex K) (n : ℕ) (z : OrderedListChain V)
    (hz : z∈orderedComplexChains K n) :
    cellBarycentricChainMap K f₁ n z=cellBarycentricChainMap K f₂ n z := by
  classical
  apply orderedListMaps_eq_of_supported _ _ {l | l.length=n ∧ IsOrderedComplexWord K l} z hz
  intro l hl
  simp only [cellBarycentricChainMap,LinearMap.comp_apply,barycentricChainMap_single,one_smul]
  apply orderedListMaps_eq_of_supported _ _ {w | IsBarycentricWord l.toFinset n w} _
    (barycentricChainWord_supported n l hl.1 hl.2.1)
  intro w hw
  simp only [orderedListChainMap_single]
  congr 1
  apply List.map_congr_left
  intro s hs
  have hvalid : s∈K := by
    rcases hl.2.2 with he | hface
    · have hempty : l.toFinset=∅ := by simp [he]
      have hsub := (hw.2.2 s hs).2
      rw [hempty] at hsub
      have hs0 := Finset.subset_empty.mp hsub
      exact False.elim ((hw.2.2 s hs).1.ne_empty hs0)
    · exact barycentricWord_faces_valid K l.toFinset hface n w hw s hs
  apply Subtype.ext
  rw [faceVertex_val K f₁ s hvalid,faceVertex_val K f₂ s hvalid]

end AsymptoticSierksma
end
end PortBarycentricCellChains

/-! ### CarrierComplexHomotopy -/
section PortCarrierComplexHomotopy
noncomputable section
namespace AsymptoticSierksma

/-- Equivariance of the actual cone homotopy only needs equivariance of
its chain map on genuine ordered complex cells. The recursive inputs are
boundaries, so no compatibility on arbitrary invalid faces is assumed. -/
theorem carrierHomotopy_natural_on_complex {V W : Type*} [Fintype V]
    (K : PreAbstractSimplicialComplex V)
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V)
    (B : ℕ → OrderedListChain W →ₗ[ℤ] OrderedListChain W)
    (a : List V → V) (b : List W → W) (f : V → W)
    (hA : ∀n z,z∈orderedComplexChains K n →
      orderedListChainMap f (A n z)=B n (orderedListChainMap f z))
    (hab : ∀l,IsOrderedComplexWord K l → l≠[]→f (a l)=b (l.map f))
    (n : ℕ) (z : OrderedListChain V) (hz : z∈orderedComplexChains K n) :
    orderedListChainMap f (carrierHomotopy A a n z) =
      carrierHomotopy B b n (orderedListChainMap f z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hw (l : List V) (hl : l.length=n+1 ∧ IsOrderedComplexWord K l) :
        ((orderedListChainMap f).comp (carrierHomotopy A a (n+1))) (Finsupp.single l 1) =
          ((carrierHomotopy B b (n+1)).comp (orderedListChainMap f)) (Finsupp.single l 1) := by
      have hb : orderedListBoundaryWord l∈orderedComplexChains K n := by
        have hs := orderedComplexChains_boundary K n (Finsupp.single l 1)
          (Finsupp.single_mem_supported ℤ 1 hl)
        simpa only [orderedListBoundary_single,one_smul] using hs
      have hlne : l≠[] := by intro he; simp [he] at hl
      simp only [LinearMap.comp_apply,carrierHomotopy_succ_single,orderedListChainMap_single]
      have hAs := hA (n+1) (Finsupp.single l 1) (Finsupp.single_mem_supported ℤ 1 hl)
      simp only [orderedListChainMap_cone,map_sub,hAs,
        orderedListChainMap_single,ih _ hb,orderedListChainMap_boundaryWord,hab l hl.2 hlne]
    have he := orderedListMap_eq_of_supported
      ((orderedListChainMap f).comp (carrierHomotopy A a (n+1)))
      ((carrierHomotopy B b (n+1)).comp (orderedListChainMap f)) _ z hz hw
    simpa only [LinearMap.comp_apply] using he

/-- First-vertex contraction commutes with a vertex action on every valid
cell, without an equivariant default vertex or assumptions on invalid lists. -/
theorem firstVertexHomotopy_natural_on_complex {V W : Type*} [Fintype V]
    [Inhabited V] [Inhabited W] (K : PreAbstractSimplicialComplex V)
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V)
    (B : ℕ → OrderedListChain W →ₗ[ℤ] OrderedListChain W) (f : V → W)
    (hA : ∀n z,z∈orderedComplexChains K n →
      orderedListChainMap f (A n z)=B n (orderedListChainMap f z))
    (n : ℕ) (z : OrderedListChain V) (hz : z∈orderedComplexChains K n) :
    orderedListChainMap f (carrierHomotopy A firstListAnchor n z) =
      carrierHomotopy B firstListAnchor n (orderedListChainMap f z) :=
  carrierHomotopy_natural_on_complex K A B firstListAnchor firstListAnchor f hA
    (fun l _ hl=>firstListAnchor_natural f l hl) n z hz

/-- The explicit primitive correction for any augmented degreewise chain
map homotopic to identity. This applies once to a whole finite subdivision
iterate; no inverse subdivision or normalization of degenerate lists is used. -/
def carrierDescendedPrimitive {V W M : Type*} [AddCommGroup M] [Module ℤ M]
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V)
    (S : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (u : OrderedListChain V →ₗ[ℤ] M) (ψ : OrderedListChain W →ₗ[ℤ] M) (n : ℕ) :
    OrderedListChain V →ₗ[ℤ] M :=
  ψ.comp (S n) - u.comp (carrierHomotopy A anchor n)

/-- An actual primitive after subdivision descends to the original chains.
Closure is stated on all list chains, allowing homotopies with repeated
vertices; the primitive assumption is required only at the chosen input. -/
theorem carrierHomotopy_primitive_descent {V W M : Type*} [AddCommGroup M] [Module ℤ M]
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V)
    (hA : ∀n z,orderedListBoundary V (A (n+1) z)=A n (orderedListBoundary V z))
    (haug : A 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (S : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hS : ∀n z,orderedListBoundary W (S (n+1) z)=S n (orderedListBoundary V z))
    (n : ℕ) (u : OrderedListChain V →ₗ[ℤ] M) (ψ : OrderedListChain W →ₗ[ℤ] M)
    (hclosed : ∀y,u (orderedListBoundary V y)=0)
    (z : OrderedListChain V) (hz : z∈orderedListSupported V (n+1) Set.univ)
    (hprimitive : u (A (n+1) z)=ψ (orderedListBoundary W (S (n+1) z))) :
    u z = carrierDescendedPrimitive A anchor S u ψ n (orderedListBoundary V z) := by
  have hh := congrArg u (carrierHomotopy_identity A anchor hA haug (n+1) z hz)
  simp only [Nat.add_sub_cancel,map_add,map_sub,hclosed,zero_add,hprimitive,hS] at hh
  simp only [carrierDescendedPrimitive,LinearMap.sub_apply,LinearMap.comp_apply]
  rw [hh]
  abel

/-- The same descent theorem directly on genuine ordered cells. -/
theorem carrierHomotopy_primitive_descent_on_complex {V W M : Type*} [Fintype V]
    [AddCommGroup M] [Module ℤ M] (K : PreAbstractSimplicialComplex V)
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V)
    (hA : ∀n z,orderedListBoundary V (A (n+1) z)=A n (orderedListBoundary V z))
    (haug : A 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (S : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hS : ∀n z,orderedListBoundary W (S (n+1) z)=S n (orderedListBoundary V z))
    (n : ℕ) (u : OrderedListChain V →ₗ[ℤ] M) (ψ : OrderedListChain W →ₗ[ℤ] M)
    (hclosed : ∀y,u (orderedListBoundary V y)=0)
    (z : OrderedListChain V) (hz : z∈orderedComplexChains K (n+1))
    (hprimitive : u (A (n+1) z)=ψ (orderedListBoundary W (S (n+1) z))) :
    u z = carrierDescendedPrimitive A anchor S u ψ n (orderedListBoundary V z) := by
  apply carrierHomotopy_primitive_descent A anchor hA haug S hS n u ψ hclosed z ?_ hprimitive
  apply (Finsupp.supported_mono (M:=ℤ) (R:=ℤ) (show
    {l : List V | l.length=n+1 ∧ IsOrderedComplexWord K l} ⊆
    {l : List V | l.length=n+1 ∧ ∀v∈l,v∈(Set.univ : Set V)} from by
      intro l hl
      exact ⟨hl.1,by simp⟩)) hz

/-- The descended primitive is itself invariant on genuine ordered cells.
Thus descent produces a quotient cochain, rather than merely a primitive
on the unquotiented complex. -/
theorem carrierDescendedPrimitive_invariant_on_complex {V W M : Type*}
    [Fintype V] [Inhabited V] [AddCommGroup M] [Module ℤ M]
    (K : PreAbstractSimplicialComplex V)
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V)
    (S : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (u : OrderedListChain V →ₗ[ℤ] M) (ψ : OrderedListChain W →ₗ[ℤ] M)
    (f : V → V) (g : W → W)
    (hA : ∀n z,z∈orderedComplexChains K n →
      orderedListChainMap f (A n z)=A n (orderedListChainMap f z))
    (hS : ∀n z,z∈orderedComplexChains K n →
      orderedListChainMap g (S n z)=S n (orderedListChainMap f z))
    (hu : ∀z,u (orderedListChainMap f z)=u z)
    (hψ : ∀z,ψ (orderedListChainMap g z)=ψ z)
    (n : ℕ) (z : OrderedListChain V) (hz : z∈orderedComplexChains K n) :
    carrierDescendedPrimitive A firstListAnchor S u ψ n (orderedListChainMap f z) =
      carrierDescendedPrimitive A firstListAnchor S u ψ n z := by
  simp only [carrierDescendedPrimitive,LinearMap.sub_apply,LinearMap.comp_apply]
  rw [← hS n z hz,hψ,← firstVertexHomotopy_natural_on_complex K A A f hA n z hz,hu]

end AsymptoticSierksma
end
end PortCarrierComplexHomotopy

/-! ### BoundaryNormalization -/
section PortBoundaryNormalization
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable (B C : Type*) [Fintype B] [Fintype C] [Nonempty C]

/-- Barycentric realization of the finite join of boundaries of color simplices. -/
abbrev BoundaryJoinRealization := {z : RealSimplex (B × C) // ∀ b, ∃ c, z.val (b,c) = 0}

def blockMinimum (g : C → B → ℝ) (b : B) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun c => g c b)

def boundaryOffset (g : C → B → ℝ) (bc : B × C) : ℝ :=
  g bc.2 bc.1 - blockMinimum B C g bc.1

def boundaryTotal (g : C → B → ℝ) : ℝ := ∑ bc, boundaryOffset B C g bc

theorem boundaryOffset_nonneg (g : C → B → ℝ) (bc : B × C) :
    0 ≤ boundaryOffset B C g bc := by
  apply sub_nonneg.mpr
  exact Finset.inf'_le _ (Finset.mem_univ bc.2)

theorem boundaryTotal_pos (g : C → B → ℝ) (hg : centerValues C B g ≠ 0) :
    0 < boundaryTotal B C g := by
  have hn : 0 ≤ boundaryTotal B C g := Finset.sum_nonneg
    (fun bc _ => boundaryOffset_nonneg B C g bc)
  apply lt_of_le_of_ne hn
  intro hz
  apply hg
  apply (centerValues_eq_zero_iff C B g).mpr
  have hall : ∀ bc, boundaryOffset B C g bc = 0 := by
    exact fun bc => (Finset.sum_eq_zero_iff_of_nonneg
      (fun bc _ => boundaryOffset_nonneg B C g bc)).mp hz.symm bc (Finset.mem_univ bc)
  intro c d
  funext b
  have hc := hall (b,c)
  have hd := hall (b,d)
  change g c b - blockMinimum B C g b = 0 at hc
  change g d b - blockMinimum B C g b = 0 at hd
  linarith

/-- Direct normalization into the explicit finite free target. This avoids
any sphere or bundle identification: subtract each block minimum and normalize. -/
def boundaryNormalization (g : C → B → ℝ) (hg : centerValues C B g ≠ 0) :
    BoundaryJoinRealization B C :=
  ⟨⟨fun bc => boundaryOffset B C g bc / boundaryTotal B C g, by
    constructor
    · intro bc
      exact div_nonneg (boundaryOffset_nonneg B C g bc) (boundaryTotal_pos B C g hg).le
    · rw [← Finset.sum_div]
      exact div_self (boundaryTotal_pos B C g hg).ne'⟩, by
    intro b
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun c => g c b)
    refine ⟨c, ?_⟩
    change (g c b - blockMinimum B C g b) / boundaryTotal B C g = 0
    rw [show blockMinimum B C g b = g c b from hc, sub_self, zero_div]⟩

theorem continuous_blockMinimum (b : B) : Continuous (fun g : C → B → ℝ => blockMinimum B C g b) := by
  apply Continuous.finset_inf'_apply
  intro c hc
  exact (continuous_apply b).comp (continuous_apply c)

theorem continuous_boundaryOffset (bc : B × C) :
    Continuous (fun g : C → B → ℝ => boundaryOffset B C g bc) := by
  unfold boundaryOffset
  have h1 : Continuous (fun g : C → B → ℝ => g bc.2 bc.1) := by fun_prop
  exact h1.sub (continuous_blockMinimum B C bc.1)

theorem continuous_boundaryTotal : Continuous (boundaryTotal B C) := by
  unfold boundaryTotal
  exact continuous_finsetSum _ (fun bc _ => continuous_boundaryOffset B C bc)

/-- The normalization is continuous on all nonconstant color arrays. -/
theorem continuous_boundaryNormalization :
    Continuous (fun g : {g : C → B → ℝ // centerValues C B g ≠ 0} =>
      boundaryNormalization B C g.val g.property) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro bc
  change Continuous (fun g : {g : C → B → ℝ // centerValues C B g ≠ 0} =>
    boundaryOffset B C g.val bc / boundaryTotal B C g.val)
  exact ((continuous_boundaryOffset B C bc).comp continuous_subtype_val).div
    ((continuous_boundaryTotal B C).comp continuous_subtype_val)
    (fun g => (boundaryTotal_pos B C g.val g.property).ne')

/-- Centering commutes with every color relabeling. -/
theorem centerValues_colorPermutation (e : Equiv.Perm C) (g : C → B → ℝ) :
    centerValues C B (fun c => g (e.symm c)) =
      fun c => centerValues C B g (e.symm c) := by
  funext c b
  simp only [centerValues]
  rw [e.symm.sum_comp (fun c => g c b)]

/-- Finite block minima are unchanged by color permutations. -/
theorem blockMinimum_colorPermutation (e : Equiv.Perm C) (g : C → B → ℝ) (b : B) :
    blockMinimum B C (fun c => g (e.symm c)) b = blockMinimum B C g b := by
  unfold blockMinimum
  apply le_antisymm
  · apply Finset.le_inf'
    intro c hc
    have h := Finset.inf'_le (fun c => g (e.symm c) b) (Finset.mem_univ (e c))
    simp only [Equiv.symm_apply_apply] at h
    exact h
  · apply Finset.le_inf'
    intro c hc
    exact Finset.inf'_le _ (Finset.mem_univ (e.symm c))

theorem boundaryOffset_colorPermutation (e : Equiv.Perm C) (g : C → B → ℝ) (bc : B × C) :
    boundaryOffset B C (fun c => g (e.symm c)) bc =
      boundaryOffset B C g (bc.1,e.symm bc.2) := by
  simp only [boundaryOffset, blockMinimum_colorPermutation]

theorem boundaryTotal_colorPermutation (e : Equiv.Perm C) (g : C → B → ℝ) :
    boundaryTotal B C (fun c => g (e.symm c)) = boundaryTotal B C g := by
  simp only [boundaryTotal, Fintype.sum_prod_type, boundaryOffset_colorPermutation]
  apply Finset.sum_congr rfl
  intro b hb
  exact e.symm.sum_comp (fun c => boundaryOffset B C g (b,c))

/-- Pointwise equivariance of the direct finite-target normalization. -/
theorem boundaryNormalization_colorPermutation (e : Equiv.Perm C) (g : C → B → ℝ)
    (hg : centerValues C B g ≠ 0)
    (he : centerValues C B (fun c => g (e.symm c)) ≠ 0) (bc : B × C) :
    (boundaryNormalization B C (fun c => g (e.symm c)) he).val.val bc =
      (boundaryNormalization B C g hg).val.val (bc.1,e.symm bc.2) := by
  simp only [boundaryNormalization, boundaryOffset_colorPermutation,
    boundaryTotal_colorPermutation]

variable (I D : Type*) [Fintype I] [Fintype D] [Nonempty I]

/-- The actual test map on the closed zero-free subcomplex lands continuously
in the finite join of color-simplex boundaries. -/
def zeroFreeTargetMap (f : RealSimplex I → D → ℝ)
    (z : {z : DeletedJoin I C // InZeroFreeRealization I C f z}) :
    BoundaryJoinRealization (Option D) C :=
  boundaryNormalization (Option D) C (deletedJoinTestValues I C D f z.val)
    (testMap_ne_zero_on_zeroFreeRealization I C f z.property)

theorem continuous_zeroFreeTargetMap (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    Continuous (zeroFreeTargetMap C I D f) := by
  have hv : Continuous (fun z : {z : DeletedJoin I C // InZeroFreeRealization I C f z} =>
      (⟨deletedJoinTestValues I C D f z.val,
        testMap_ne_zero_on_zeroFreeRealization I C f z.property⟩ :
          {g : C → Option D → ℝ // centerValues C (Option D) g ≠ 0})) :=
    ((continuous_deletedJoinTestValues I C D f hf).comp continuous_subtype_val).subtype_mk _
  have hc := (continuous_boundaryNormalization (Option D) C).comp hv
  unfold zeroFreeTargetMap
  simpa only [Function.comp_def] using hc

end AsymptoticSierksma
end
end PortBoundaryNormalization

/-! ### FiniteTargetStars -/
section PortFiniteTargetStars
noncomputable section
namespace AsymptoticSierksma
open scoped BigOperators
variable (B C : Type*) [Fintype B] [Fintype C]

/-- The usual open vertex star in the barycentric realization of the target. -/
def boundaryVertexStar (bc : B × C) : Set (BoundaryJoinRealization B C) :=
  {z | 0 < z.val.val bc}

theorem isOpen_boundaryVertexStar (bc : B × C) : IsOpen (boundaryVertexStar B C bc) :=
  isOpen_lt continuous_const
    ((continuous_simplex_coordinate (B × C) bc).comp continuous_subtype_val)

/-- Every target point is in at least one open vertex star. -/
theorem boundaryVertexStars_cover :
    (⋃ bc : B × C, boundaryVertexStar B C bc) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  have hp : ∃ bc : B × C, 0 < z.val.val bc := by
    by_contra h
    push_neg at h
    have hs : (∑ bc : B × C, z.val.val bc) ≤ 0 := Finset.sum_nonpos (fun bc _ => h bc)
    rw [z.val.property.2] at hs
    norm_num at hs
  obtain ⟨bc,hbc⟩ := hp
  exact Set.mem_iUnion.mpr ⟨bc,hbc⟩

variable (I D : Type*) [Fintype I] [Fintype D] [Nonempty I] [Nonempty C]

/-- Pullback of a target vertex star along the genuine normalized test map. -/
def zeroFreeVertexStar (f : RealSimplex I → D → ℝ) (v : Option D × C) :
    Set {z : DeletedJoin I C // InZeroFreeRealization I C f z} :=
  (zeroFreeTargetMap C I D f) ⁻¹' boundaryVertexStar (Option D) C v

theorem isOpen_zeroFreeVertexStar (f : RealSimplex I → D → ℝ) (hf : Continuous f)
    (v : Option D × C) : IsOpen (zeroFreeVertexStar C I D f v) :=
  (isOpen_boundaryVertexStar (Option D) C v).preimage (continuous_zeroFreeTargetMap C I D f hf)

theorem zeroFreeVertexStars_cover (f : RealSimplex I → D → ℝ) :
    (⋃ v : Option D × C, zeroFreeVertexStar C I D f v) = Set.univ := by
  simp only [zeroFreeVertexStar, ← Set.preimage_iUnion, boundaryVertexStars_cover,
    Set.preimage_univ]

/-- A positive uniform radius for the actual open-star cover. This is the
compactness step used by simplicial approximation, proved for every continuous f. -/
theorem exists_zeroFree_star_radius (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ z : {z : DeletedJoin I C // InZeroFreeRealization I C f z},
        ∃ v : Option D × C, Metric.ball z δ ⊆ zeroFreeVertexStar C I D f v := by
  obtain ⟨δ,hδ,hcover⟩ := lebesgue_number_lemma_of_metric
    (s := Set.univ) isCompact_univ (isOpen_zeroFreeVertexStar C I D f hf)
    (by rw [zeroFreeVertexStars_cover])
  exact ⟨δ,hδ,fun z => hcover z (Set.mem_univ z)⟩

/-- Every sufficiently small nonempty geometric set fits in one pulled-back
vertex star; in particular this applies to stars in a sufficiently fine refinement. -/
theorem exists_zeroFree_star_mesh (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ S : Set {z : DeletedJoin I C // InZeroFreeRealization I C f z},
        S.Nonempty → Metric.diam S ≤ ε →
        ∃ v : Option D × C, S ⊆ zeroFreeVertexStar C I D f v :=
  CompactSpace.lebesgue_number_lemma (zeroFreeVertexStar C I D f)
    (isOpen_zeroFreeVertexStar C I D f hf) (zeroFreeVertexStars_cover C I D f)

end AsymptoticSierksma
end
end PortFiniteTargetStars

/-! ### FiniteStarApproximation -/
section PortFiniteStarApproximation
noncomputable section
namespace AsymptoticSierksma
variable (B C : Type*)

/-- The actual finite boundary-join target complex. -/
def boundaryJoinComplex : PreAbstractSimplicialComplex (B × C) where
  faces := {s | s.Nonempty ∧ ∀ b, ∃ c, (b,c) ∉ s}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro t hts ht
    refine ⟨ht, ?_⟩
    intro b
    obtain ⟨c,hc⟩ := hs.2 b
    exact ⟨c,fun h => hc (hts h)⟩

variable (I D : Type*) [Fintype I] [Fintype C] [Fintype D] [Nonempty I] [Nonempty C]
variable {V : Type*}
local instance : DecidableEq (Option D × C) := Classical.decEq _

/-- The open-star criterion for simpliciality: a common geometric point
forces all selected target vertices into one genuine target face. -/
theorem boundary_face_of_common_star (f : RealSimplex I → D → ℝ)
    (s : Finset V) (hs : s.Nonempty) (a : V → Option D × C)
    (z : {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (h : ∀ v ∈ s, z ∈ zeroFreeVertexStar C I D f (a v)) :
    s.image a ∈ boundaryJoinComplex (Option D) C := by
  classical
  refine ⟨Finset.image_nonempty.mpr hs, ?_⟩
  intro b
  obtain ⟨c,hc⟩ := (zeroFreeTargetMap C I D f z).property b
  refine ⟨c, ?_⟩
  intro hm
  obtain ⟨v,hv,ha⟩ := Finset.mem_image.mp hm
  have hp := h v hv
  change 0 < (zeroFreeTargetMap C I D f z).val.val (a v) at hp
  rw [ha,hc] at hp
  exact (lt_irrefl 0) hp

/-- A sufficiently fine finite family of vertex carriers admits a simplicial
star selector. The hypotheses state precisely the refinement data still needed. -/
theorem exists_finite_star_selector (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (L : PreAbstractSimplicialComplex V)
        (carrier : V → Set {z : DeletedJoin I C // InZeroFreeRealization I C f z}),
        (∀ v, (carrier v).Nonempty) → (∀ v, Metric.diam (carrier v) ≤ ε) →
        (∀ s ∈ L, ∃ z, ∀ v ∈ s, z ∈ carrier v) →
        ∃ a : V → Option D × C,
          (∀ v, carrier v ⊆ zeroFreeVertexStar C I D f (a v)) ∧
          ∀ s ∈ L, s.image a ∈ boundaryJoinComplex (Option D) C := by
  classical
  obtain ⟨ε,hε,hmesh⟩ := exists_zeroFree_star_mesh C I D f hf
  refine ⟨ε,hε,?_⟩
  intro L carrier hne hdiam hcommon
  choose a ha using fun v => hmesh (carrier v) (hne v) (hdiam v)
  refine ⟨a,ha,?_⟩
  intro s hs
  obtain ⟨z,hz⟩ := hcommon s hs
  exact boundary_face_of_common_star C I D f s (L.isRelLowerSet_faces hs).1 a z
    (fun v hv => ha v (hz v hv))

/-- Equivariant star selection uses a free source action and transported
allowed target stars. It assumes no target freeness and performs no averaging. -/
theorem exists_equivariant_finite_star_selector
    {G : Type*} [Group G] [MulAction G V] [MulAction G (Option D × C)]
    (hfree : ∀ g : G, ∀ v : V, g • v = v → g = 1)
    (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (L : PreAbstractSimplicialComplex V)
        (carrier : V → Set {z : DeletedJoin I C // InZeroFreeRealization I C f z}),
        (∀ v, (carrier v).Nonempty) → (∀ v, Metric.diam (carrier v) ≤ ε) →
        (∀ s ∈ L, ∃ z, ∀ v ∈ s, z ∈ carrier v) →
        (∀ (g : G) v w, carrier v ⊆ zeroFreeVertexStar C I D f w →
          carrier (g • v) ⊆ zeroFreeVertexStar C I D f (g • w)) →
        ∃ a : V → Option D × C,
          (∀ v, carrier v ⊆ zeroFreeVertexStar C I D f (a v)) ∧
          (∀ (g : G) (v : V), a (g • v) = g • a v) ∧
          ∀ s ∈ L, s.image a ∈ boundaryJoinComplex (Option D) C := by
  classical
  obtain ⟨ε,hε,hmesh⟩ := exists_zeroFree_star_mesh C I D f hf
  refine ⟨ε,hε,?_⟩
  intro L carrier hne hdiam hcommon htransport
  obtain ⟨a,ha,hequiv⟩ := exists_equivariant_choice hfree
    (fun v => {w | carrier v ⊆ zeroFreeVertexStar C I D f w})
    (fun v => hmesh (carrier v) (hne v) (hdiam v)) htransport
  refine ⟨a,ha,hequiv,?_⟩
  intro s hs
  obtain ⟨z,hz⟩ := hcommon s hs
  exact boundary_face_of_common_star C I D f s (L.isRelLowerSet_faces hs).1 a z
    (fun v hv => ha v (hz v hv))

end AsymptoticSierksma
end
end PortFiniteStarApproximation
