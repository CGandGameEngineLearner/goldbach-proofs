import Conjectures.BenGreen.InverseSieveExceptions.SievePart005

-- SPDX-License-Identifier: Apache-2.0
/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

-- LeafCover
/-!
Every pair of distinct leaves is separated by all spectators at its first branching point.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

abbrev Coord := ∀ q : ℕ, (ZMod q)ˣ
abbrev Lenses (I : Type) := ∀ q : ℕ, Lens I (ZMod q)ˣ
abbrev Views (I : Type) := ∀ q : ℕ, LocalView I q

variable {I : Type} {P D L R : Finset ℕ} {t : ℕ}

structure Detects (P : Finset ℕ) (t : ℕ) (f : Lenses I) : Prop where
  active : ∀ q ∈ P, ∃ i j, sees (f q) i j
  separate : ∀ i j, i ≠ j → ∃ T ⊆ P, t ≤ T.card ∧
    ∀ q ∈ T, sees (f q) i j ∨ sees (f q) j i

def atInputs (f : Lenses I) (x y d : Coord) (b : ℕ → Bool := fun _ => false) : Views I :=
  fun q => ⟨d q, b q, f q (x q) (y q)⟩

structure Spread (P : Finset ℕ) (t : ℕ) (v : Views I) : Prop where
  active : ∀ q ∈ P, (v q).active
  separate : ∀ i j, i ≠ j → ∃ T ⊆ P, t ≤ T.card ∧
    ∀ q ∈ T, (v q).splits i j ∨ (v q).splits j i

lemma Detects.spread {f : Lenses I} (hf : Detects P t f) (x y d : Coord)
    (b : ℕ → Bool := fun _ => false) : Spread P t (atInputs f x y d b) where
  active q hq := by
    obtain ⟨i,j,h⟩ := hf.active q hq
    exact ⟨i,j,h (x q) (y q)⟩
  separate i j h := by
    obtain ⟨T,hT,ht,hq⟩ := hf.separate i j h
    exact ⟨T,hT,ht,fun q h' => (hq q h').imp (· (x q) (y q)) (· (x q) (y q))⟩

lemma covers_nil (t : ℕ) (f : Lenses Unit) : Detects ∅ t f where
  active := by simp
  separate := by simp

variable [Fintype I]

def forkLens (D L : Finset ℕ) (a b c : Coord) (f g : Lenses I) : Lenses (I ⊕ I) :=
  fun q => if q ∈ D then rootRatio (a q) else
           if q ∈ L then leftBelow (b q) (f q) else rightBelow (c q) (g q)

lemma covers_fork [Nonempty I] {a b c : Coord} {f g : Lenses I}
    (hd : t ≤ D.card) (h : Disjoint D (L ∪ R)) (h' : Disjoint L R)
    (hf : Detects L t f) (hg : Detects R t g) :
    Detects (D ∪ (L ∪ R)) t (forkLens D L a b c f g) := by
  have hl (q) (hq : q ∈ L) :
      forkLens D L a b c f g q = leftBelow (b q) (f q) := by
    have hn := Finset.disjoint_right.mp h (mem_union_left R hq)
    simp only [forkLens,hn,hq,ite_false,ite_true]
  have hr (q) (hq : q ∈ R) :
      forkLens D L a b c f g q = rightBelow (c q) (g q) := by
    have hn := Finset.disjoint_right.mp h (mem_union_right L hq)
    have hm := Finset.disjoint_right.mp h' hq
    simp only [forkLens,hn,hm,ite_false]
  have hroot (q) (hq : q ∈ D) :
      forkLens D L a b c f g q = rootRatio (a q) := by simp [forkLens,hq]
  constructor
  · intro q hq
    rcases mem_union.mp hq with hz | hz
    · obtain ⟨i⟩ := ‹Nonempty I›
      rw [hroot _ hz]
      exact ⟨_,_,sees_root _ i i⟩
    rcases mem_union.mp hz with hx | hx
    · obtain ⟨i,j,hij⟩ := hf.active _ hx
      rw [hl _ hx]
      exact ⟨_,_,sees_left _ hij⟩
    · obtain ⟨i,j,hij⟩ := hg.active _ hx
      rw [hr _ hx]
      exact ⟨_,_,sees_right _ hij⟩
  · rintro (i|i) (j|j) hij
    · obtain ⟨T,hT,ht,hs⟩ := hf.separate i j (fun e => hij (congrArg Sum.inl e))
      refine ⟨T,fun q hq => mem_union_right _ (mem_union_left _ (hT hq)),ht,?_⟩
      intro q hq; rw [hl q (hT hq)]
      exact (hs q hq).imp (sees_left _) (sees_left _)
    · refine ⟨D,subset_union_left,hd,?_⟩
      intro q hq; rw [hroot _ hq]; exact .inl (sees_root _ i j)
    · refine ⟨D,subset_union_left,hd,?_⟩
      intro q hq; rw [hroot _ hq]; exact .inr (sees_root _ j i)
    · obtain ⟨T,hT,ht,hs⟩ := hg.separate i j (fun e => hij (congrArg Sum.inr e))
      refine ⟨T,fun q hq => mem_union_right _ (mem_union_right _ (hT hq)),ht,?_⟩
      intro q hq; rw [hr q (hT hq)]
      exact (hs q hq).imp (sees_right _) (sees_right _)

end
end Inverse47

-- BranchPair
/-!
Rewrite both Fourier factors in terms of the parent argument and a multiplicative ratio. A vanishing restored residue is handled separately.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {q : ℕ} [Fact q.Prime]

lemma pair_conjugate (A : Finset (ZMod q)) (a u : ZMod q) :
    locPair (spectrum A) (-a) u = conj (locPair (spectrum A) a u) := by
  rw [locPair,locPair,neg_div,←neg_add,spectrum_neg,spectrum_neg,map_mul]

lemma pair_same {A : Finset (ZMod q)} (hc : A.card < q) (a : ZMod q) :
    locPair (spectrum A) a 1 = 0 := by simp [locPair,spectrum_zero hc]

lemma branch_pair {A : Finset (ZMod q)} (hc : A.card < q)
    {s v w D u L R p : ZMod q} (hs : s ≠ 0) (hw : w ≠ 0) (hD : D ≠ 0)
    (hu : u ≠ 0) (hL : L ≠ 0) (hR : R ≠ 0)
    (hp : p * (s * u) = v * R - w * L) :
    spectrum A (childArgument v D u L p) * conj (spectrum A (childArgument w D u R p)) =
      locPair (spectrum A) (parentArgument s D L R) (v / w * (R / L)) := by
  by_cases h : p = 0
  · subst p
    rw [zero_mul,eq_comm,sub_eq_zero] at hp
    have he : v / w * (R / L) = 1 := by
      rw [div_mul_div_comm,hp,div_self (mul_ne_zero hw hL)]
    simp [he,pair_same hc,childArgument,spectrum_zero hc]
  have hd := tree_child_difference s v w D u L R p hD hu hL hR h hp
  have hb := congrArg Prod.snd
    (tree_children_eq_pair_coordinates s v w D u L R p hs hw hD hu hL hR h hp)
  dsimp only at hb
  rw [locPair,←hb,←hd,add_sub_cancel]

lemma pair_right (A : Finset (ZMod q)) (a u : ZMod q) :
    conj (locPair (spectrum A) (-a) u) = locPair (spectrum A) a u := by
  rw [pair_conjugate,starRingEnd_self_apply]

end
end Inverse47

-- SmallProducts
/-!
Separate the spectator, compensation and remaining nonbulk prime products at one split.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

def zunit (q : ℕ) (x : ZMod q) : (ZMod q)ˣ :=
  if h : IsUnit x then h.unit else 1

def iz (x : ℤ) : Coord := fun q => zunit q x

def massOf (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

def cof (q : ℕ) (P : Finset ℕ) : ZMod q := massOf (P.erase q)

def primeList (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p

variable {q : ℕ} {P L R : Finset ℕ}

lemma massOf_union (h : Disjoint L R) : massOf (L ∪ R) = massOf L * massOf R :=
  prod_union h

lemma cof_union (h : Disjoint L R) :
    cof q (L ∪ R) = cof q L * cof q R := by
  rw [cof,erase_union_distrib,massOf_union
    (h.mono (erase_subset q L) (erase_subset q R)),Nat.cast_mul]
  rfl

lemma cof_eq (h : q ∉ P) : cof q P = massOf P := by rw [cof,erase_eq_of_notMem h]

lemma massOf_dvd (h : q ∈ P) : q ∣ massOf P := dvd_prod_of_mem id h

lemma massOf_zero (h : q ∈ P) : (massOf P:ZMod q) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr (massOf_dvd h)

lemma primeList.mono (h : primeList P) (hL : L ⊆ P) : primeList L :=
  fun p hp => h p (hL hp)

lemma primeList.union (h : primeList L) (h' : primeList R) : primeList (L ∪ R) :=
  fun p hp => (mem_union.mp hp).elim (h p) (h' p)

lemma massOf_pos (h : primeList P) : 0 < massOf P :=
  prod_pos fun p hp => (h p hp).pos

variable [Fact q.Prime]

lemma zunit_val {x : ZMod q} (h : x ≠ 0) : ↑(zunit q x) = x := by
  rw [zunit,dite_eq_left (isUnit_iff_ne_zero.mpr h)]
  exact IsUnit.unit_spec _

lemma iz_val {x : ℤ} (h : (x:ZMod q) ≠ 0) : ↑(iz x q) = (x:ZMod q) :=
  zunit_val h

lemma small_nz {x : ℤ} (h : x ≠ 0) (hx : x.natAbs < q) : (x:ZMod q) ≠ 0 := by
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hd
  have hh := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at hh
  exact hx.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h) hh)

lemma massOf_nz (h : primeList P) (hn : q ∉ P) : (massOf P:ZMod q) ≠ 0 := by
  rw [massOf,Nat.cast_prod]
  refine prod_ne_zero_iff.mpr ?_
  intro p hp
  rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq
    (Fact.out : q.Prime) (h _ hp)]
  exact fun e => hn (e.symm ▸ hp)

lemma cof_nz (h : primeList P) : cof q P ≠ 0 :=
  massOf_nz (h.mono (erase_subset q P)) (notMem_erase _ _)

end
end Inverse47

-- Pieces
/-!
Nonbulk lists at a split. Top and child arrangements preserve labelled positions through their products.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

structure Pieces where
  D : Finset ℕ
  U : Finset ℕ
  L : Finset ℕ
  R : Finset ℕ

def Pieces.parent (b : Pieces) := b.D ∪ (b.L ∪ b.R)
def Pieces.sonL (b : Pieces) := b.D ∪ (b.U ∪ b.L)
def Pieces.sonR (b : Pieces) := b.D ∪ (b.U ∪ b.R)
def Pieces.factors (b : Pieces) : Factors := ⟨massOf b.L, massOf b.R, massOf b.U⟩

structure SafeParts (N : ℕ) (b : Pieces) : Prop where
  primes : primeList (b.parent ∪ b.U)
  large : ∀ p ∈ b.parent ∪ b.U, N < p
  d : Disjoint b.D (b.L ∪ b.R)
  lr : Disjoint b.L b.R
  u : Disjoint b.U b.parent

variable {b : Pieces} {q N : ℕ}

lemma inD (h : q ∈ b.D) : q ∈ b.parent := mem_union_left _ h
lemma inL (h : q ∈ b.L) : q ∈ b.parent := mem_union_right _ (mem_union_left _ h)
lemma inR (h : q ∈ b.R) : q ∈ b.parent := mem_union_right _ (mem_union_right _ h)
lemma inParent (h : q ∈ b.parent) : q ∈ b.parent ∪ b.U := mem_union_left _ h

namespace SafeParts

variable (h : SafeParts N b)
include h

lemma primesD : primeList b.D := h.primes.mono fun _ hp => inParent (inD hp)
lemma primesL : primeList b.L := h.primes.mono fun _ hp => inParent (inL hp)
lemma primesR : primeList b.R := h.primes.mono fun _ hp => inParent (inR hp)
lemma primesU : primeList b.U := h.primes.mono subset_union_right
lemma primesP : primeList b.parent := h.primes.mono subset_union_left

lemma parent_cof (q : ℕ) :
    cof q b.parent = cof q b.D * (cof q b.L * cof q b.R) := by
  rw [Pieces.parent,cof_union h.d,cof_union h.lr]

lemma left_cof (q : ℕ) :
    cof q b.sonL = cof q b.D * (cof q b.U * cof q b.L) := by
  have hd : Disjoint b.D (b.U ∪ b.L) := disjoint_union_right.mpr
    ⟨h.u.symm.mono_left subset_union_left,h.d.mono_right subset_union_left⟩
  have hu : Disjoint b.U b.L := h.u.mono_right fun _ hp => inL hp
  rw [Pieces.sonL,cof_union hd,cof_union hu]

lemma right_cof (q : ℕ) :
    cof q b.sonR = cof q b.D * (cof q b.U * cof q b.R) := by
  have hd : Disjoint b.D (b.U ∪ b.R) := disjoint_union_right.mpr
    ⟨h.u.symm.mono_left subset_union_left,h.d.mono_right subset_union_right⟩
  have hu : Disjoint b.U b.R := h.u.mono_right fun _ hp => inR hp
  rw [Pieces.sonR,cof_union hd,cof_union hu]

lemma d_excl (hq : q ∈ b.D) : q ∉ b.L ∧ q ∉ b.R ∧ q ∉ b.U :=
  ⟨fun hu => disjoint_left.mp h.d hq (mem_union_left _ hu),
   fun hu => disjoint_left.mp h.d hq (mem_union_right _ hu),disjoint_right.mp h.u (inD hq)⟩

lemma l_excl (hq : q ∈ b.L) : q ∉ b.D ∧ q ∉ b.R ∧ q ∉ b.U :=
  ⟨disjoint_right.mp h.d (mem_union_left _ hq),disjoint_left.mp h.lr hq,
    disjoint_right.mp h.u (inL hq)⟩

lemma r_excl (hq : q ∈ b.R) : q ∉ b.D ∧ q ∉ b.L ∧ q ∉ b.U :=
  ⟨disjoint_right.mp h.d (mem_union_right _ hq),disjoint_right.mp h.lr hq,
    disjoint_right.mp h.u (inR hq)⟩

end SafeParts

end
end Inverse47

-- NodeAt
/-!
Constants for the three cases of the observer, and the split equation at a single prime.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

def ratioTop (s : NodeFrequencies) (b : Pieces) : Coord :=
  fun q => iz s.left q / iz s.right q * (zunit q (massOf b.R) / zunit q (massOf b.L))

def ratioL (s : NodeFrequencies) (b : Pieces) : Coord :=
  fun q => iz s.left q * zunit q (massOf b.R) / (iz s.root q * zunit q (massOf b.U))

def ratioR (s : NodeFrequencies) (b : Pieces) : Coord :=
  fun q => -(iz s.right q) * zunit q (massOf b.L) / (iz s.root q * zunit q (massOf b.U))

structure NodeAt (q : ℕ) (s : NodeFrequencies) : Prop where
  root : (s.root:ZMod q) ≠ 0
  left : (s.left:ZMod q) ≠ 0
  right : (s.right:ZMod q) ≠ 0

variable {q N : ℕ} {s : NodeFrequencies} {b : Pieces}

def ResidueStep (s : NodeFrequencies) (b : Pieces) (p x y l r : ZMod q) :=
  p * (s.root * (massOf b.U:ZMod q)) =
    s.left * (y * massOf b.R * r) - s.right * (x * massOf b.L * l)

lemma residueStep_of_eq {p x y l r : ℤ}
    (he : numerator s b.factors x y l r = s.root * (b.factors.pivot*p)) :
    ResidueStep s b (p:ZMod q) x y l r := by
  have h := congrArg (Int.cast : ℤ → ZMod q) he
  simp only [numerator,Pieces.factors,Int.cast_mul,Int.cast_natCast,Int.cast_sub] at h
  unfold ResidueStep
  linear_combination -h

variable [Fact q.Prime]

def axisVal (s : ℤ) (C : Finset ℕ) (x y l : ZMod q) :=
  s / (cof q C * x * y * l)

lemma axis_nonzero {v : ℤ} {C : Finset ℕ} {x y l : ZMod q}
    (hc : primeList C) (hv : (v:ZMod q) ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hl : l ≠ 0) :
    axisVal v C x y l ≠ 0 :=
  div_ne_zero hv (mul_ne_zero (mul_ne_zero (mul_ne_zero (cof_nz hc) hx) hy) hl)

lemma ratio_top_eq (h : SafeParts N b) (a : NodeAt q s) (hq : q ∈ b.D) :
    (↑(ratioTop s b q):ZMod q) =
    s.left / (s.right:ZMod q) * ((massOf b.R:ZMod q) / massOf b.L) := by
  obtain ⟨hl,hr,_⟩ := h.d_excl hq
  rw [ratioTop,Units.val_mul,Units.val_div_eq_div_val,iz_val a.left,iz_val a.right,
    Units.val_div_eq_div_val,zunit_val (massOf_nz h.primesR hr),
    zunit_val (massOf_nz h.primesL hl)]

lemma ratio_l_eq (h : SafeParts N b) (a : NodeAt q s) (hq : q ∈ b.L) :
    (↑(ratioL s b q):ZMod q) =
    s.left * (massOf b.R:ZMod q) / (s.root * (massOf b.U:ZMod q)) := by
  obtain ⟨_,hr,hu⟩ := h.l_excl hq
  rw [ratioL,Units.val_div_eq_div_val,Units.val_mul,Units.val_mul,iz_val a.left,iz_val a.root,
    zunit_val (massOf_nz h.primesR hr),zunit_val (massOf_nz h.primesU hu)]

lemma ratio_r_eq (h : SafeParts N b) (a : NodeAt q s) (hq : q ∈ b.R) :
    (↑(ratioR s b q):ZMod q) =
    -(s.right:ZMod q) * (massOf b.L:ZMod q) / (s.root * (massOf b.U:ZMod q)) := by
  obtain ⟨_,hl,hu⟩ := h.r_excl hq
  rw [ratioR,Units.val_div_eq_div_val,Units.val_mul,Units.val_mul,Units.val_neg,iz_val a.right,
    iz_val a.root,zunit_val (massOf_nz h.primesL hl),zunit_val (massOf_nz h.primesU hu)]

end
end Inverse47

-- BranchTransport
/-!
On an inherited prime, the restored entry is a unit and the phase is transmitted with a minus sign precisely on the right.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {q N : ℕ} [Fact q.Prime] {s : NodeFrequencies} {b : Pieces}
    {p x y l r : ZMod q}

lemma restore_left (h : SafeParts N b) (a : NodeAt q s) (hq : q ∈ b.L)
    (he : ResidueStep s b p x y l r) :
    p = (ratioL s b q : ZMod q) * y * r := by
  have hU := massOf_nz h.primesU (h.l_excl hq).2.2
  unfold ResidueStep at he
  rw [massOf_zero hq,mul_zero,zero_mul,mul_zero,sub_zero] at he
  rw [ratio_l_eq h a hq,div_mul_eq_mul_div,div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero a.root hU),he]
  ring

lemma restore_right (h : SafeParts N b) (a : NodeAt q s) (hq : q ∈ b.R)
    (he : ResidueStep s b p x y l r) :
    p = (ratioR s b q : ZMod q) * x * l := by
  have hU := massOf_nz h.primesU (h.r_excl hq).2.2
  unfold ResidueStep at he
  rw [massOf_zero hq,mul_zero,zero_mul,mul_zero,zero_sub] at he
  rw [ratio_r_eq h a hq,div_mul_eq_mul_div,div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero a.root hU),he]
  ring

lemma pass_left (h : SafeParts N b) (a : NodeAt q s) (hq : q ∈ b.L)
    (he : ResidueStep s b p x y l r) :
    axisVal s.left b.sonL p x l = axisVal s.root b.parent x y (l*r) := by
  obtain ⟨_,hr,hu⟩ := h.l_excl hq
  have hv := a.left
  have hU := massOf_nz h.primesU hu
  rw [axisVal,axisVal,h.left_cof,h.parent_cof,cof_eq hu,cof_eq hr,restore_left h a hq he,
    ratio_l_eq h a hq]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  field_simp

lemma pass_right (h : SafeParts N b) (a : NodeAt q s) (hq : q ∈ b.R)
    (he : ResidueStep s b p x y l r) :
    axisVal s.right b.sonR p y r = -axisVal s.root b.parent x y (l*r) := by
  obtain ⟨_,hl,hu⟩ := h.r_excl hq
  have hw := a.right
  have hU := massOf_nz h.primesU hu
  rw [axisVal,axisVal,h.right_cof,h.parent_cof,cof_eq hu,cof_eq hl,restore_right h a hq he,
    ratio_r_eq h a hq]
  simp only [div_eq_mul_inv,mul_inv,inv_inv,inv_neg,mul_neg,neg_mul]
  field_simp

end
end Inverse47

-- HeldPair
/-!
At a prime held fixed while squaring, recover the two factors from the parent argument and ratio.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {q N : ℕ} [Fact q.Prime] {s : NodeFrequencies} {b : Pieces}
    {p x y l r : ZMod q}

def localHeld (A : Finset (ZMod q)) (s : NodeFrequencies) (b : Pieces)
    (p x y l r : ZMod q) :=
  spectrum A (axisVal s.left b.sonL p x l) *
    conj (spectrum A (axisVal s.right b.sonR p y r))

lemma held_eq {A : Finset (ZMod q)} (hc : A.card < q)
    (h : SafeParts N b) (a : NodeAt q s) (hq : q ∈ b.D)
    (hx : x ≠ 0) (hy : y ≠ 0) (hl : l ≠ 0) (hr : r ≠ 0)
    (he : ResidueStep s b p x y l r) :
    localHeld A s b p x y l r = locPair (spectrum A) (axisVal s.root b.parent x y (l*r))
      ((ratioTop s b q : ZMod q)*(y*r)/(x*l)) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.d_excl hq
  have hL := massOf_nz h.primesL h₁
  have hR := massOf_nz h.primesR h₂
  have hU := massOf_nz h.primesU h₃
  have he' := branch_pair hc a.root a.right (cof_nz h.primesD) hU
    (mul_ne_zero (mul_ne_zero hx hL) hl) (mul_ne_zero (mul_ne_zero hy hR) hr) he
  have eqv : axisVal s.left b.sonL p x l =
      childArgument (s.left:ZMod q) (cof q b.D) (massOf b.U) (x*massOf b.L*l) p := by
    rw [axisVal,h.left_cof,cof_eq h₃,cof_eq h₁,childArgument];congr 1; ring
  have eqw : axisVal s.right b.sonR p y r =
      childArgument (s.right:ZMod q) (cof q b.D) (massOf b.U) (y*massOf b.R*r) p := by
    rw [axisVal,h.right_cof,cof_eq h₃,cof_eq h₂,childArgument];congr 1; ring
  rw [localHeld,eqv,eqw,he',ratio_top_eq h a hq]
  congr 1
  · rw [parentArgument,axisVal,h.parent_cof,cof_eq h₁,cof_eq h₂];congr 1;ring
  · simp only [div_eq_mul_inv,mul_inv,mul_left_comm,mul_comm,mul_assoc]

lemma held_zero {A : Finset (ZMod q)} (hc : A.card < q) :
    localHeld A s b 0 x y l r = 0 := by simp [localHeld,axisVal,spectrum_zero hc]

end
end Inverse47

-- ReadSplit
/-!
A single local pair read at the parent gives the required value on either inherited branch, including the conjugation on the right.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {I : Type} [Fintype I] {q N : ℕ} [Fact q.Prime] {s : NodeFrequencies} {b : Pieces}
    {p x y : ZMod q} {A : Finset (ZMod q)}

def leafMul (z : I → (ZMod q)ˣ) : ZMod q := (∏ i, z i : (ZMod q)ˣ)

def readAt (A : Finset (ZMod q)) (a : ℤ) (C : Finset ℕ) (f : Lens I (ZMod q)ˣ)
    (x y : ZMod q) (z : I → (ZMod q)ˣ) :=
  locPair (spectrum A) (axisVal a C x y (leafMul z)) ↑(f (zunit q x) (zunit q y) z)

lemma leafMul_fork (z : I ⊕ I → (ZMod q)ˣ) :
    leafMul z = leafMul (z ∘ Sum.inl) * leafMul (z ∘ Sum.inr) := by
  rw [leafMul,Fintype.prod_sum_type,Units.val_mul];rfl

lemma leafMul_ne (z : I → (ZMod q)ˣ) : leafMul z ≠ 0 := Units.ne_zero _

lemma zunit_of_eq {w : (ZMod q)ˣ} (h : p = w) : zunit q p = w := by
  subst p
  exact Units.ext (zunit_val w.ne_zero)

variable {z : I ⊕ I → (ZMod q)ˣ}
    (h : SafeParts N b) (a : NodeAt q s) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : ResidueStep s b p x y (leafMul (z ∘ Sum.inl)) (leafMul (z ∘ Sum.inr)))

include h a hx hy he in
lemma read_root (hc : A.card < q) (hq : q ∈ b.D) :
    readAt A s.root b.parent (rootRatio (ratioTop s b q)) x y z =
      localHeld A s b p x y (leafMul (z ∘ Sum.inl)) (leafMul (z ∘ Sum.inr)) := by
  rw [readAt,leafMul_fork,held_eq hc h a hq hx hy (leafMul_ne _) (leafMul_ne _) he,
    rootRatio,Units.val_div_eq_div_val,Units.val_mul,Units.val_mul,Units.val_mul,
    zunit_val hx,zunit_val hy]
  rfl

include h a hy he in
lemma read_left (hq : q ∈ b.L) (f : Lens I (ZMod q)ˣ) :
    readAt A s.root b.parent (leftBelow (ratioL s b q) f) x y z =
      readAt A s.left b.sonL f p x (z ∘ Sum.inl) := by
  have hp : p = ↑(ratioL s b q * zunit q y * ∏ i, (z ∘ Sum.inr) i) := by
    rw [Units.val_mul,Units.val_mul,zunit_val hy,restore_left h a hq he];rfl
  rw [readAt,readAt,leafMul_fork,pass_left h a hq he,zunit_of_eq hp]
  rfl

include h a hx he in
lemma read_right (hq : q ∈ b.R) (f : Lens I (ZMod q)ˣ) :
    readAt A s.root b.parent (rightBelow (ratioR s b q) f) x y z =
      conj (readAt A s.right b.sonR f p y (z ∘ Sum.inr)) := by
  have hp : p = ↑(ratioR s b q * zunit q x * ∏ i, (z ∘ Sum.inl) i) := by
    rw [Units.val_mul,Units.val_mul,zunit_val hx,restore_right h a hq he];rfl
  rw [readAt,readAt,leafMul_fork,pass_right h a hq he,zunit_of_eq hp,pair_right]
  rfl

end
end Inverse47

-- BranchTree
/-!
Specify a tree of prime sets independently of the bulk samples and attach an observer to each inactive prime.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

abbrev SplitTree := Forks Pieces

def dormant : (n : ℕ) → SplitTree n → Finset ℕ
  | 0, _ => ∅
  | n+1, a => a.1.D ∪ (dormant n a.2.1 ∪ dormant n a.2.2)

def profiles : (n : ℕ) → SplitTree n → Forks Factors n
  | 0, _ => ()
  | n+1, a => (a.1.factors,profiles n a.2.1, profiles n a.2.2)

def Arranged (N t : ℕ) : (n : ℕ) → Finset ℕ → SplitTree n → Prop
  | 0, C, _ => primeList C ∧ ∀ q ∈ C, N < q
  | n+1, C, a =>
      C = a.1.parent ∧ SafeParts N a.1 ∧ t ≤ a.1.D.card ∧
      dormant n a.2.1 ⊆ a.1.L ∧ dormant n a.2.2 ⊆ a.1.R ∧
      Arranged N t n a.1.sonL a.2.1 ∧ Arranged N t n a.1.sonR a.2.2

def observers (S : Finset ℤ) :
    (n : ℕ) → FrequencyTree S n → SplitTree n → Lenses (TreeLeafIndex n)
  | 0, _, _ => fun _ _ _ _ => 1
  | n+1, s, a =>
      let u := rootTriple S n s
      forkLens a.1.D (dormant n a.2.1) (ratioTop u a.1) (ratioL u a.1) (ratioR u a.1)
        (observers S n s.2.1 a.2.1) (observers S n s.2.2 a.2.2)

variable {S : Finset ℤ} {N t n q : ℕ} {C : Finset ℕ} {a : SplitTree n} {D : ℝ}

lemma Arranged.primes (h : Arranged N t n C a) : primeList C ∧ ∀ q ∈ C, N < q := by
  cases n with
  | zero => exact h
  | succ n =>
    rw [Arranged] at h
    obtain ⟨rfl,hb,_⟩ := h
    exact ⟨hb.primesP,fun _ hq => hb.large _ (inParent hq)⟩

lemma Arranged.dormant_sub (h : Arranged N t n C a) : dormant n a ⊆ C := by
  cases n with
  | zero => exact empty_subset _
  | succ n =>
    rw [Arranged] at h
    obtain ⟨rfl,_,_,hL,hR,_⟩ := h
    exact union_subset_union (Subset.refl _) (union_subset_union hL hR)

lemma Arranged.detects (h : Arranged N t n C a) (s : FrequencyTree S n) :
    Detects (dormant n a) t (observers S n s a) := by
  induction n generalizing C with
  | zero => exact covers_nil _ _
  | succ n ih =>
    rw [Arranged] at h
    obtain ⟨_,hb,hd,hL,hR,hl,hr⟩ := h
    rw [dormant,observers]
    exact covers_fork hd (hb.d.mono_right (union_subset_union hL hR)) (hb.lr.mono hL hR)
      (ih hl _) (ih hr _)

variable [Fact q.Prime]

lemma root_nz (B : FreqBudget S N D) (hq : N < q) (s : S) : (s.val:ZMod q) ≠ 0 := by
  have hu := B.size _ s.property
  exact small_nz hu.1 (lt_of_le_of_lt hu.2 hq)

lemma triple_at (B : FreqBudget S N D) (hq : N < q) (s : FrequencyTree S (n+1)) :
    NodeAt q (rootTriple S n s) :=
  ⟨root_nz B hq s.1,root_nz B hq (frequencyRoot n s.2.1),
    root_nz B hq (frequencyRoot n s.2.2)⟩

end
end Inverse47

-- CommonRow
/-!
A nonzero family of homogeneous linear congruences has a common class precisely when all leading coefficients survive and all pairwise minors vanish.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


structure Row (K : Type*) where
  a : K
  b : K

namespace Row
variable {K H J : Type*} [CommRing K] [CommRing H] [CommRing J]

def atXY (r : Row K) (x y : K) := r.a*x + r.b*y
def valid (r : Row K) := r.a ≠ 0 ∨ r.b ≠ 0
def minor (r s : Row K) := r.a*s.b - r.b*s.a
def map (σ : K →+* H) (r : Row K) : Row H := ⟨σ r.a,σ r.b⟩

lemma map_at (σ : K →+* H) (r : Row K) (x y : K) :
    σ (r.atXY x y) = (r.map σ).atXY (σ x) (σ y) := by
  rw [atXY,map_add,map_mul,map_mul];rfl

lemma map_minor (σ : K →+* H) (r s : Row K) :
    σ (r.minor s) = (r.map σ).minor (s.map σ) := by
  rw [minor,map_sub,map_mul,map_mul];rfl

lemma map_map (σ : K →+* H) (τ : H →+* J) (r : Row K) :
    (r.map σ).map τ = r.map (τ.comp σ) := rfl

end Row

variable {I K : Type*}

def Aligned [CommRing K] (R : I → Row K) :=
  (∀ i, (R i).a ≠ 0) ∧ ∀ i j, (R i).minor (R j) = 0

variable [Field K] {R : I → Row K} {x x' y : K}

lemma aligned_of_root (h : ∀ i, (R i).valid) (hy : y ≠ 0) (hr : ∀ i, (R i).atXY x y = 0) :
    Aligned R := by
  simp only [Row.atXY] at hr
  constructor
  · intro i hi
    have hb := (h i).resolve_left (not_not.mpr hi)
    exact mul_ne_zero hb hy (by simpa only [hi,zero_mul,zero_add] using hr i)
  · intro i j
    apply mul_right_cancel₀ hy
    rw [Row.minor,zero_mul]
    linear_combination (R i).a * hr j - (R j).a * hr i

lemma Aligned.has_root [Nonempty I] (h : Aligned R) (y : K) :
    ∃ x, ∀ i, (R i).atXY x y = 0 := by
  obtain ⟨j⟩ := ‹Nonempty I›
  refine ⟨-((R j).b*y)/(R j).a,fun i => ?_⟩
  have hm := h.2 j i
  rw [Row.minor] at hm
  have hn := h.1 j
  rw [Row.atXY]
  field_simp
  linear_combination y * hm

lemma Aligned.unique [Nonempty I] (h : Aligned R)
    (hr : ∀ i, (R i).atXY x y = 0) (hr' : ∀ i, (R i).atXY x' y = 0) : x = x' := by
  obtain ⟨j⟩ := ‹Nonempty I›
  apply mul_left_cancel₀ (h.1 j)
  exact add_right_cancel (show (R j).a*x + (R j).b*y = (R j).a*x' + (R j).b*y from
    (hr j).trans (hr' j).symm)

end
end Inverse47

-- PullRow
/-!
Clear each denominator on the path from the root. Pulling back a row only multiplies it by an ancestor denominator, a unit at the prime in question.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


namespace Row

variable {K H : Type*} [CommRing K] [CommRing H]

def pullL (v : Row K) (d : K) (r : Row K) : Row K := ⟨r.a*v.a + r.b*d,r.a*v.b⟩
def pullR (v : Row K) (d : K) (r : Row K) : Row K := ⟨r.a*v.a,r.a*v.b + r.b*d⟩

lemma map_pullL (σ : K →+* H) (v : Row K) (d : K) (r : Row K) :
    (v.pullL d r).map σ = (v.map σ).pullL (σ d) (r.map σ) := by
  simp [pullL,map]

lemma map_pullR (σ : K →+* H) (v : Row K) (d : K) (r : Row K) :
    (v.pullR d r).map σ = (v.map σ).pullR (σ d) (r.map σ) := by
  simp [pullR,map]

lemma at_pullL {v : Row K} {p d x y : K} (h : v.atXY x y = d*p) (r : Row K) :
    (v.pullL d r).atXY x y = d * r.atXY p x := by
  rw [pullL,atXY,atXY];dsimp
  change v.a*x + v.b*y = d*p at h
  linear_combination r.a*h

lemma at_pullR {v : Row K} {p d x y : K} (h : v.atXY x y = d*p) (r : Row K) :
    (v.pullR d r).atXY x y = d * r.atXY p y := by
  rw [pullR,atXY,atXY];dsimp
  change v.a*x + v.b*y = d*p at h
  linear_combination r.a*h

variable [NoZeroDivisors K] {v r : Row K} {d : K}

lemma valid_pullL (h : r.valid) (hb : v.b ≠ 0) (hd : d ≠ 0) :
    (v.pullL d r).valid := by
  by_cases ha : r.a = 0
  · have hc := h.resolve_left (not_not.mpr ha)
    exact Or.inl (show r.a*v.a+r.b*d ≠ 0 by rw [ha,zero_mul,zero_add];exact mul_ne_zero hc hd)
  · exact Or.inr (mul_ne_zero ha hb)

lemma valid_pullR (h : r.valid) (ha : v.a ≠ 0) (hd : d ≠ 0) :
    (v.pullR d r).valid := by
  by_cases hh : r.a = 0
  · have hc := h.resolve_left (not_not.mpr hh)
    exact Or.inr (show r.a*v.b+r.b*d ≠ 0 by rw [hh,zero_mul,zero_add];exact mul_ne_zero hc hd)
  · exact Or.inl (mul_ne_zero hh ha)

end Row

end
end Inverse47

-- TreeRows
/-!
One linear numerator on the original two inputs for each internal node of the frequency tree. The formulas are polynomial over any commutative ring.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

def Junction : ℕ → Type
  | 0 => Empty
  | n+1 => Option (Junction n ⊕ Junction n)

instance junctionFintype (n : ℕ) : Fintype (Junction n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ n ih =>
    letI : Fintype (Junction n) := ih
    exact inferInstanceAs (Fintype (Option (Junction n ⊕ Junction n)))

lemma junction_card (n : ℕ) : Fintype.card (Junction n) + 1 = 2^n := by
  induction n with
  | zero => change Fintype.card Empty + 1 = _;simp
  | succ n ih =>
    change Fintype.card (Option (Junction n ⊕ Junction n)) + 1 = _
    rw [Fintype.card_option,Fintype.card_sum,pow_succ];omega

def pieceAt : (n : ℕ) → SplitTree n → Junction n → Pieces
  | 0, _, j => Empty.elim j
  | n+1, a, j =>
    match (show Option (Junction n ⊕ Junction n) from j) with
    | none => a.1
    | some (.inl i) => pieceAt n a.2.1 i
    | some (.inr i) => pieceAt n a.2.2 i

variable {K : Type*} [CommRing K] {I : Type} [Fintype I]

def headRow (s : NodeFrequencies) (b : Pieces) (M : I ⊕ I → K) : Row K :=
  ⟨-(s.right:K)*massOf b.L*(∏ i, M (.inl i)),(s.left:K)*massOf b.R*∏ i, M (.inr i)⟩

def headDen (s : NodeFrequencies) (b : Pieces) := s.root * (massOf b.U:ℤ)

def treeRows (S : Finset ℤ) : (n : ℕ) → FrequencyTree S n → SplitTree n →
    (TreeLeafIndex n → K) → Junction n → Row K
  | 0, _, _, _, j => Empty.elim j
  | n+1, s, a, M, j =>
    let u := rootTriple S n s
    let v := headRow (I:=TreeLeafIndex n) u a.1 M
    let d : K := headDen u a.1
    match (show Option (Junction n ⊕ Junction n) from j) with
    | none => v
    | some (.inl i) => v.pullL d (treeRows S n s.2.1 a.2.1 (M ∘ Sum.inl) i)
    | some (.inr i) => v.pullR d (treeRows S n s.2.2 a.2.2 (M ∘ Sum.inr) i)

lemma head_numerator (s : NodeFrequencies) (b : Pieces) (M : I ⊕ I → ℤ) (x y : ℤ) :
    (headRow s b M).atXY x y = numerator s b.factors x y
      (∏ i, M (.inl i)) (∏ i, M (.inr i)) := by
  simp only [headRow,Row.atXY,numerator,Pieces.factors,Int.cast_id];ring

end
end Inverse47

-- Reserve
/-!
Compensation primes can be reused in incomparable subtrees. Each prime is disjoint from the original nonbulk list and from all compensation lists on its path.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

def Reserved : (n : ℕ) → Finset ℕ → SplitTree n → Prop
  | 0, _, _ => True
  | n+1, C, a => Disjoint a.1.U C ∧ Reserved n (a.1.U ∪ C) a.2.1 ∧ Reserved n (a.1.U ∪ C) a.2.2

def pivots : (n : ℕ) → SplitTree n → Finset ℕ
  | 0, _ => ∅
  | n+1, a => a.1.U ∪ (pivots n a.2.1 ∪ pivots n a.2.2)

variable {n N t q : ℕ} {C F : Finset ℕ} {a : SplitTree n}

lemma pivot_mem : q ∈ pivots n a ↔ ∃ j, q ∈ (pieceAt n a j).U := by
  induction n with
  | zero =>
    rw [pivots]
    exact ⟨fun h => (notMem_empty _ h).elim,fun ⟨j,_⟩ => Empty.elim j⟩
  | succ n ih =>
    rw [pivots,mem_union,mem_union,ih,ih]
    constructor
    · rintro (h|⟨i,h⟩|⟨i,h⟩)
      · exact ⟨(none : Option (Junction n ⊕ Junction n)),h⟩
      · exact ⟨(some (.inl i) : Option (Junction n ⊕ Junction n)),h⟩
      · exact ⟨(some (.inr i) : Option (Junction n ⊕ Junction n)),h⟩
    · rintro ⟨j,h⟩
      change Option (Junction n ⊕ Junction n) at j
      rcases j with _|i
      · exact .inl h
      rcases i with i|i
      · exact .inr (.inl ⟨i,h⟩)
      · exact .inr (.inr ⟨i,h⟩)

lemma Reserved.mono (h : Reserved n F a) (hs : C ⊆ F) : Reserved n C a := by
  induction n generalizing C F with
  | zero => trivial
  | succ n ih =>
    rw [Reserved] at h ⊢
    exact ⟨h.1.mono_right hs,ih h.2.1 (union_subset_union (Subset.refl _) hs),
      ih h.2.2 (union_subset_union (Subset.refl _) hs)⟩

lemma Reserved.free (h : Reserved n F a) : Disjoint (pivots n a) F := by
  induction n generalizing F with
  | zero => simp [pivots]
  | succ n ih =>
    rw [Reserved] at h
    rw [pivots,disjoint_union_left,disjoint_union_left]
    exact ⟨h.1,(ih h.2.1).mono_right subset_union_right,(ih h.2.2).mono_right subset_union_right⟩

lemma Arranged.pivots_ok (h : Arranged N t n C a) (hq : q ∈ pivots n a) :
    q.Prime ∧ N < q := by
  induction n generalizing C with
  | zero => exact (notMem_empty _ hq).elim
  | succ n ih =>
    rw [Arranged] at h
    rw [pivots,mem_union,mem_union] at hq
    rcases hq with hq|hq|hq
    · exact ⟨h.2.1.primesU _ hq,h.2.1.large _ (mem_union_right _ hq)⟩
    · exact ih h.2.2.2.2.2.1 hq
    · exact ih h.2.2.2.2.2.2 hq

lemma sonL_sub (b : Pieces) : b.sonL ⊆ b.U ∪ b.parent := by
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · exact mem_union_right _ (inD hp)
  rcases mem_union.mp hp with hp|hp
  · exact mem_union_left _ hp
  · exact mem_union_right _ (inL hp)

lemma sonR_sub (b : Pieces) : b.sonR ⊆ b.U ∪ b.parent := by
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · exact mem_union_right _ (inD hp)
  rcases mem_union.mp hp with hp|hp
  · exact mem_union_left _ hp
  · exact mem_union_right _ (inR hp)

end
end Inverse47

-- RowsValid
/-!
A descendant compensation prime sees a nonsingular change of input coordinates at each ancestor.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {n N t q : ℕ} [Fact q.Prime] {S : Finset ℤ} {D : ℝ} {C : Finset ℕ}

lemma headDen_nonzero {s : NodeFrequencies} {b : Pieces} (h : SafeParts N b)
    (hf : NodeAt q s) (hq : q ∉ b.U) : (headDen s b:ZMod q) ≠ 0 := by
  rw [headDen,Int.cast_mul,Int.cast_natCast]
  exact mul_ne_zero hf.root (massOf_nz h.primesU hq)

lemma headRow_nonzero {I : Type} [Fintype I] {s : NodeFrequencies} {b : Pieces}
    (h : SafeParts N b) (hf : NodeAt q s) (hq : q ∉ b.parent)
    {M : I ⊕ I → ZMod q} (hm : ∀ i, M i ≠ 0) :
    (headRow s b M).a ≠ 0 ∧ (headRow s b M).b ≠ 0 := by
  have hl := massOf_nz h.primesL (q:=q) (fun hq' => hq (inL hq'))
  have hr := massOf_nz h.primesR (q:=q) (fun hq' => hq (inR hq'))
  exact ⟨mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hf.right) hl)
    (prod_ne_zero_iff.mpr (fun i _ => hm (.inl i))),
    mul_ne_zero (mul_ne_zero hf.left hr) (prod_ne_zero_iff.mpr (fun i _ => hm (.inr i)))⟩

theorem treeRows_valid (B : FreqBudget S N D) (s : FrequencyTree S n)
    {a : SplitTree n} (ha : Arranged N t n C a) (h : Reserved n C a)
    (M : TreeLeafIndex n → ZMod q) (hm : ∀ i, M i ≠ 0) (j : Junction n)
    (hq : q ∈ (pieceAt n a j).U) : (treeRows S n s a M j).valid := by
  induction n generalizing C with
  | zero => exact Empty.elim j
  | succ n ih =>
    have htop := pivot_mem.mpr (show ∃ i, q ∈ (pieceAt (n+1) a i).U from ⟨j,hq⟩)
    have hf := triple_at B (ha.pivots_ok htop).2 s
    have hq' := disjoint_left.mp h.free htop
    rw [Arranged] at ha
    obtain ⟨rfl,hb,_,_,_,hl,hr⟩ := ha
    rw [Reserved] at h
    have hv := headRow_nonzero (I:=TreeLeafIndex n) (M:=M) hb hf hq' hm
    change Option (Junction n ⊕ Junction n) at j
    rcases j with _|i
    · exact Or.inl hv.1
    rcases i with i|i
    · have hu : q ∉ a.1.U := fun he => disjoint_left.mp h.2.1.free
        (pivot_mem.mpr ⟨i,hq⟩) (mem_union_left _ he)
      have hh := ih s.2.1 hl (h.2.1.mono (sonL_sub _)) (M ∘ Sum.inl) (fun i => hm _) i hq
      exact Row.valid_pullL hh hv.2 (headDen_nonzero hb hf hu)
    · have hu : q ∉ a.1.U := fun he => disjoint_left.mp h.2.2.free
        (pivot_mem.mpr ⟨i,hq⟩) (mem_union_left _ he)
      have hh := ih s.2.2 hr (h.2.2.mono (sonR_sub _)) (M ∘ Sum.inr) (fun i => hm _) i hq
      exact Row.valid_pullR hh hv.1 (headDen_nonzero hb hf hu)

end
end Inverse47

-- LiftCount
/-!
For a fixed unit second input, all occurrences of a compensation prime must agree on a single residue class. Each row excludes at most one lift.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I]
abbrev SqRing (q : ℕ) := ZMod (q^2)

def rowMod (R : I → Row (SqRing q)) := fun i => (R i).map (squareReduction q)
def rowTest (R : I → Row (SqRing q)) (x y : SqRing q) :=
  ∀ i, squareReduction q ((R i).atXY x y) = 0 ∧ (R i).atXY x y ≠ 0

def allowed (R : I → Row (SqRing q)) (y : SqRing q) :=
  univ.filter fun x => rowTest R x y

def forbidden (R : I → Row (SqRing q)) (y : SqRing q) :=
  univ.biUnion fun i => univ.filter fun x => (R i).atXY x y = 0

def redFiber (a : ZMod q) := univ.filter fun x => squareReduction q x = a

variable {R : I → Row (SqRing q)} {x y : SqRing q}

lemma redFiber_card (a : ZMod q) : (redFiber a).card = q := by
  rw [redFiber,← Fintype.card_subtype]
  exact card_squareReduction_fiber a

omit [Fintype I] in
lemma reduced_test (ht : rowTest R x y) :
    ∀ i, (rowMod R i).atXY (squareReduction q x) (squareReduction q y) = 0 := by
  intro i
  rw [rowMod,←Row.map_at]
  exact (ht i).1

omit [Fintype I] in
lemma allowed_empty (h : ∀ i, (rowMod R i).valid) (hy : squareReduction q y ≠ 0)
    (hn : ¬Aligned (rowMod R)) : allowed R y = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  exact hn (aligned_of_root h hy (reduced_test (mem_filter.mp hx).2))

lemma forbidden_card (h : Aligned (rowMod R)) (y : SqRing q) :
    (forbidden R y).card ≤ Fintype.card I := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i : I, 1 := by
      refine sum_le_sum fun i _ => card_le_one.mpr ?_
      intro x hx x' hx'
      have hu : IsUnit (R i).a := (isUnit_square_iff _).mpr (h.1 i)
      apply hu.mul_right_inj.mp
      apply add_right_cancel (b:=(R i).b*y)
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm
    _ = _ := by simp

lemma allowed_eq [Nonempty I] (h : Aligned (rowMod R)) {a : ZMod q}
    (ha : ∀ i, (rowMod R i).atXY a (squareReduction q y) = 0) :
    allowed R y = redFiber a \ forbidden R y := by
  ext x
  simp only [allowed,mem_filter,mem_univ,true_and,mem_sdiff,redFiber,forbidden,mem_biUnion]
  constructor
  · intro ht
    exact ⟨h.unique (reduced_test ht) ha,fun ⟨i,hi⟩ => (ht i).2 hi⟩
  · rintro ⟨he,hn⟩ i
    refine ⟨?_,fun hu => hn ⟨i,hu⟩⟩
    rw [Row.map_at,he]
    exact ha i

lemma allowed_bounds [Nonempty I] (h : Aligned (rowMod R)) (y : SqRing q) :
    (allowed R y).card ≤ q ∧ q ≤ (allowed R y).card + Fintype.card I := by
  obtain ⟨a,ha⟩ := h.has_root (squareReduction q y)
  rw [allowed_eq h ha]
  refine ⟨(card_le_card sdiff_subset).trans_eq (redFiber_card a),?_⟩
  have ht := card_le_card (show redFiber a ⊆ (redFiber a \ forbidden R y) ∪ forbidden R y by
    intro x hx
    by_cases hh : x ∈ forbidden R y
    · exact mem_union_right _ hh
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hh⟩))
  exact (redFiber_card a).symm.le.trans (ht.trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (forbidden_card h y) _)))

end
end Inverse47

-- FiniteAverage
/-!
Uniform averages of independent finite coordinates, with normalization by cardinality.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] {K : Type*} [Semifield K]

def uavg (f : ι → K) : K := (Fintype.card ι:K)⁻¹ * ∑ i, f i

lemma uavg_pi [DecidableEq ι] {T : ι → Type*} [∀ i, Fintype (T i)] (f : ∀ i, T i → K) :
    uavg (fun x : ∀ i, T i => ∏ i, f i (x i)) = ∏ i, uavg (f i) := by
  rw [uavg,← Fintype.prod_sum, Fintype.card_pi,Nat.cast_prod,← prod_inv_distrib,
    ← prod_mul_distrib]
  rfl

lemma uavg_const [CharZero K] [Nonempty ι] (c : K) : uavg (fun _ : ι => c) = c := by
  rw [uavg,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]

lemma uavg_norm_le [Nonempty ι] {f : ι → ℂ} {r : ℝ}
    (hf : ‖∑ i, f i‖ ≤ r*(Fintype.card ι:ℝ)) : ‖uavg f‖ ≤ r := by
  rw [uavg,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),mul_comm]
  exact hf

lemma sum_cross_le {f g : ι → ℂ} {r : ℝ}
    (hf : ∑ i, ‖f i‖^2 ≤ r) (hg : ∑ i, ‖g i‖^2 ≤ r) :
    ‖∑ i, f i * conj (g i)‖ ≤ r := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, (‖f i‖^2 + ‖g i‖^2) / 2 := by
      apply sum_le_sum
      intro i _
      rw [norm_mul,RCLike.norm_conj]
      nlinarith [sq_nonneg (‖f i‖-‖g i‖)]
    _ ≤ r := by rw [←sum_div,sum_add_distrib];linarith

lemma uavg_cross_le [Nonempty ι] {f g : ι → ℂ} {r : ℝ}
    (hf : ∑ i, ‖f i‖^2 ≤ r*(Fintype.card ι:ℝ)) (hg : ∑ i, ‖g i‖^2 ≤ r*(Fintype.card ι:ℝ)) :
    ‖uavg (fun i => f i * conj (g i))‖ ≤ r := uavg_norm_le (sum_cross_le hf hg)

lemma uavg_pi_cross [DecidableEq ι] {T : ι → Type*} [∀ i, Fintype (T i)] (f g : ∀ i, T i → ℂ) :
    uavg (fun x : ∀ i, T i => (∏ i, f i (x i)) * conj (∏ i, g i (x i))) =
       ∏ i, uavg (fun x => f i x * conj (g i x)) := by
  simp only [map_prod,←prod_mul_distrib]
  exact uavg_pi (fun i x => f i x * conj (g i x))

end
end Inverse47

-- FiniteLaw
/-!
Elementary finite distributions for independent draws with an arbitrary common set of labels.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {α β I : Type*} [Fintype α] [Fintype β] [Fintype I]

structure Law (α : Type*) [Fintype α] where
  wt : α → ℝ
  nn : ∀ a, 0 ≤ wt a
  total : ∑ a, wt a = 1

namespace Law

def avg (μ : Law α) (f : α → ℝ) := ∑ a, μ.wt a * f a
def integral (μ : Law α) (f : α → ℂ) := ∑ a, (μ.wt a:ℂ) * f a

lemma avg_const (μ : Law α) (r : ℝ) : μ.avg (fun _ => r) = r := by
  rw [avg,←sum_mul,μ.total,one_mul]

lemma integral_const (μ : Law α) (r : ℂ) : μ.integral (fun _ => r) = r := by
  rw [integral,←sum_mul,←Complex.ofReal_sum,μ.total,Complex.ofReal_one,one_mul]

lemma avg_add (μ : Law α) (f g : α → ℝ) :
    μ.avg (fun a => f a + g a) = μ.avg f + μ.avg g := by simp [avg,mul_add,sum_add_distrib]

lemma avg_mono (μ : Law α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (μ.nn a)

lemma avg_le (μ : Law α) {f : α → ℝ} {r : ℝ} (h : ∀ a, f a ≤ r) : μ.avg f ≤ r :=
  (μ.avg_mono (g:=fun _ => r) h).trans_eq (μ.avg_const _)

lemma norm_integral (μ : Law α) (f : α → ℂ) :
    ‖μ.integral f‖ ≤ μ.avg (fun a => ‖f a‖) := by
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun a _ => by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (μ.nn a)]

lemma single_le (μ : Law α) (a : α) : μ.wt a ≤ 1 := by
  rw [←μ.total]
  exact single_le_sum (fun b _ => μ.nn b) (mem_univ a)

def pi [DecidableEq I] (μ : I → Law α) : Law (I → α) where
  wt x := ∏ i, (μ i).wt (x i)
  nn x := prod_nonneg fun i _ => (μ i).nn (x i)
  total := by
    rw [←Fintype.prod_sum]
    simp only [total,prod_const_one]

def iid (I : Type*) [Fintype I] [DecidableEq I] (μ : Law α) :
    Law (I → α) := pi fun _ => μ

def subset (U : Finset α) (h : U.Nonempty) : Law α where
  wt x := if x ∈ U then (U.card:ℝ)⁻¹ else 0
  nn x := by split <;> positivity
  total := by
    have hn : 0 < U.card := card_pos.mpr h
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

lemma subset_avg (U : Finset α) (h : U.Nonempty) (f : α → ℝ) :
    (subset U h).avg f = (U.card:ℝ)⁻¹ * ∑ a ∈ U, f a := by
  simp only [avg,subset,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]

end Law

end
end Inverse47

-- TopMass
/-!
A distribution with each atom of weight at most 1/m is dominated, for each fixed test separately, by the uniform law on some m points.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {α : Type*}

lemma top_points (f : α → ℝ) {m : ℕ} {U : Finset α} (hm : m ≤ U.card) :
    ∃ V ⊆ U, V.card = m ∧ ∀ a ∈ V, ∀ b ∈ U, b ∉ V → f b ≤ f a := by
  induction m generalizing U with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ m ih =>
    obtain ⟨a,ha,hmax⟩ := U.exists_max_image f (card_pos.mp (by omega))
    have hcard : m ≤ (U.erase a).card := by rw [card_erase_of_mem ha];omega
    obtain ⟨V,hv,hmv,hV⟩ := ih hcard
    have hn : a ∉ V := fun h => notMem_erase _ _ (hv h)
    refine ⟨insert a V,insert_subset ha (hv.trans (erase_subset _ _)),by
      rw [card_insert_of_notMem hn,hmv],?_⟩
    intro x hx y hy hy'
    rcases mem_insert.mp hx with rfl | hx
    · exact hmax _ hy
    · exact hV _ hx _ (mem_erase.mpr ⟨fun e => hy' (mem_insert.mpr (.inl e)),hy⟩)
        (fun hh => hy' (mem_insert_of_mem hh))

namespace Law
variable [Fintype α] {m : ℕ} {μ : Law α}

lemma card_of_cap (hm : 0 < m) (h : ∀ a, μ.wt a ≤ (m:ℝ)⁻¹) : m ≤ Fintype.card α := by
  have ht : (1:ℝ) ≤ Fintype.card α * (m:ℝ)⁻¹ := by
    rw [←μ.total]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) (fun a _ => h a))
  rw [←div_eq_mul_inv,one_le_div (by positivity)] at ht
  exact_mod_cast ht

lemma top_law (hm : 0 < m) (h : ∀ a, μ.wt a ≤ (m:ℝ)⁻¹) (f : α → ℝ) :
    ∃ V : Finset α, V.card = m ∧ ∃ hv : V.Nonempty, μ.avg f ≤ (subset V hv).avg f := by
  obtain ⟨V,_,hV,ht⟩ := top_points (m:=m) f (U:=univ) (by rw [card_univ];exact card_of_cap hm h)
  have hv : V.Nonempty := card_pos.mp (by omega)
  obtain ⟨b,hb,hmin⟩ := V.exists_min_image f hv
  refine ⟨V,hV,hv,?_⟩
  have hpoint (a : α) : μ.wt a * (f a - f b) ≤
      (subset V hv).wt a * (f a - f b) := by
    change _ ≤ (if a ∈ V then (V.card:ℝ)⁻¹ else 0) * _
    split
    next ha =>
      rw [hV]
      exact mul_le_mul_of_nonneg_right (h _) (sub_nonneg.mpr (hmin _ ha))
    next ha =>
      rw [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (μ.nn a) (sub_nonpos.mpr (ht b hb a (mem_univ _) ha))
  have hh := sum_le_sum (s:=univ) (fun a _ => hpoint a)
  simp only [mul_sub,sum_sub_distrib,←sum_mul,total,one_mul,sub_le_sub_iff_right] at hh
  exact hh

end Law

end
end Inverse47

-- SpreadLaw
/-!
Choose a uniform support in each coordinate while increasing a fixed test of the independent samples.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


namespace Law

variable {I α : Type*} [Fintype I] [DecidableEq I] [Fintype α] {m : ℕ}

def fiber (μ : I → Law α) (i : I) (f : (I → α) → ℝ) (a : α) :=
  ∑ x : I → α, if x i = a then (∏ j ∈ univ.erase i, (μ j).wt (x j))*f x else 0

lemma pi_fiber {μ ν : I → Law α} {i : I} (h : ∀ j, j ≠ i → μ j = ν j)
    (f : (I → α) → ℝ) :
    (pi ν).avg f = (ν i).avg (fiber μ i f) := by
  simp only [avg,fiber,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (f:=fun a x => if x i = a then (ν i).wt a *
    ((∏ j ∈ univ.erase i, (μ j).wt (x j))*f x) else 0)]
  refine sum_congr rfl ?_
  intro x _
  rw [sum_ite_eq,ite_eq_left (mem_univ _),←mul_assoc]
  change (∏ j, (ν j).wt (x j)) * f x = _
  rw [←mul_prod_erase _ (fun j => (ν j).wt (x j)) (mem_univ i)]
  apply congrArg (· * f x)
  apply congrArg ((ν i).wt (x i) * ·)
  exact prod_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1]

lemma select_coords (μ : I → Law α) (hm : 0 < m) (h : ∀ i a, (μ i).wt a ≤ (m:ℝ)⁻¹)
    (f : (I → α) → ℝ) (J : Finset I) :
    ∃ ν : I → Law α, (pi μ).avg f ≤ (pi ν).avg f ∧
      (∀ i ∈ J, ∃ V : Finset α, V.card = m ∧ ∃ hv : V.Nonempty, ν i = subset V hv) ∧
      (∀ i ∉ J, ν i = μ i) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨μ,le_rfl,by simp,by simp⟩
  | @insert i J hi ih =>
    obtain ⟨ν,hν,hon,hoff⟩ := ih
    obtain ⟨V,hV,hv,ht⟩ := top_law hm (h i) (fiber ν i f)
    let ρ := Function.update ν i (subset V hv)
    have hout (j) (hj : j ≠ i) : ρ j = ν j := Function.update_of_ne hj _ _
    have hin : ρ i = subset V hv := Function.update_self _ _ _
    refine ⟨ρ,hν.trans ?_,?_,?_⟩
    · rw [pi_fiber (μ:=ν) (i:=i) (fun _ _ => rfl),hoff _ hi,
          pi_fiber (μ:=ν) (ν:=ρ) (i:=i) (fun j hj => (hout j hj).symm),hin]
      exact ht
    · intro j hj
      by_cases he : j=i
      · subst j; exact ⟨V,hV,hv,hin⟩
      · rw [hout _ he]
        exact hon j ((mem_insert.mp hj).resolve_left he)
    · intro j hj
      exact (hout _ fun e => hj (mem_insert.mpr (.inl e))).trans
        (hoff j fun hj' => hj (mem_insert_of_mem hj'))

lemma uniform_majorant (μ : I → Law α) (hm : 0 < m) (h : ∀ i a, (μ i).wt a ≤ (m:ℝ)⁻¹)
    (f : (I → α) → ℝ) :
    ∃ V : I → Finset α, (∀ i, (V i).card = m) ∧
      ∃ hv : ∀ i, (V i).Nonempty, (pi μ).avg f ≤ (pi fun i => subset (V i) (hv i)).avg f := by
  obtain ⟨ν,hν,hs,_⟩ := select_coords μ hm h f univ
  choose V hV hrest using fun i => hs i (mem_univ _)
  choose hv he using hrest
  exact ⟨V,hV,hv,hν.trans_eq (congrArg (fun ρ => (pi ρ).avg f) (funext he))⟩

end Law

end
end Inverse47

-- GridCount
/-!
Uniform grids and Mathlib's Schwartz–Zippel inequality in real normalization.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open MvPolynomial
variable {I α K : Type*} [Fintype I] [DecidableEq I] [Fintype α] {m n : ℕ}

lemma subset_pi_avg (V : I → Finset α) (hv : ∀ i, (V i).Nonempty)
    (f : (I → α) → ℝ) :
    (Law.pi (fun i => Law.subset (V i) (hv i))).avg f =
      (∑ x ∈ Fintype.piFinset V, f x) / ∏ i, ((V i).card:ℝ) := by
  rw [Law.avg,div_eq_inv_mul,mul_sum]
  simp only [Law.pi,Law.subset,Fintype.prod_ite_zero,prod_inv_distrib,ite_mul,zero_mul]
  simp_rw [← Fintype.mem_piFinset]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

lemma subset_pi_prob (V : I → Finset α) (hv : ∀ i, (V i).Nonempty)
    (hV : ∀ i, (V i).card = m) (f : (I → α) → Prop) [DecidablePred f] :
    (Law.pi (fun i => Law.subset (V i) (hv i))).avg (fun x => if f x then 1 else 0) =
      ((Fintype.piFinset V).filter f).card / (m:ℝ)^Fintype.card I := by
  rw [subset_pi_avg,sum_boole]
  simp only [hV,prod_const,card_univ]

variable [CommRing K] [IsDomain K] [DecidableEq K]

lemma grid_roots {p : MvPolynomial (Fin n) K} (hp : p ≠ 0)
    (S : Fin n → Finset K) (hS : ∀ i, (S i).card = m) :
    ((Fintype.piFinset S).filter (fun x => eval x p = 0)).card / (m:ℝ)^n ≤
      (n:ℝ)*p.totalDegree / m := by
  have hw := (NNRat.cast_le (K:=ℝ)).mpr (schwartz_zippel_sum_degreeOf hp S)
  simp only [NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_pow,NNRat.cast_sum,hS,
    prod_const,card_univ,Fintype.card_fin] at hw
  refine hw.trans ?_
  calc
    _ ≤ ∑ _i : Fin n, (p.totalDegree:ℝ)/m := by
      apply sum_le_sum
      intro i _
      exact div_le_div_of_nonneg_right (by exact_mod_cast degreeOf_le_totalDegree p i) (by positivity)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_assoc]

end
end Inverse47

-- WeightedRoots
/-!
A weighted root bound for independent labelled variables, allowing a different injection into the field at each position.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open MvPolynomial
variable {I α K : Type*} [Fintype I] [DecidableEq I] [Fintype α] {m n : ℕ}
  [CommRing K] [IsDomain K] [DecidableEq K]

omit [Fintype α] in
lemma roots_reindex {p : MvPolynomial I K} (hp : p ≠ 0)
    (e : I ≃ Fin n) (z : I → α → K) (hz : ∀ i, Function.Injective (z i))
    (V : I → Finset α) (hV : ∀ i, (V i).card = m) :
    ((Fintype.piFinset V).filter (fun x => eval (fun i => z i (x i)) p = 0)).card / (m:ℝ)^n ≤
      (n:ℝ)*p.totalDegree / m := by
  let S := fun i : Fin n => (V (e.symm i)).image (z (e.symm i))
  have hS (i) : (S i).card = m := (card_image_of_injective _ (hz _)).trans (hV _)
  have hp' : rename e p ≠ 0 := fun he => hp (rename_injective e e.injective
    (he.trans (map_zero _).symm))
  let g (x : I → α) := fun i => z (e.symm i) (x (e.symm i))
  have hh : Function.Injective g := by
    intro x y he
    funext i; apply hz i
    simpa only [g,Equiv.symm_apply_apply] using congrFun he (e i)
  have hb : ((Fintype.piFinset V).filter (fun x => eval (fun i => z i (x i)) p = 0)).card ≤
      ((Fintype.piFinset S).filter (fun x => eval x (rename e p) = 0)).card := by
    refine card_le_card_of_injOn g ?_ hh.injOn
    intro x hx
    have ha := mem_filter.mp hx
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i =>
      mem_image_of_mem _ (Fintype.mem_piFinset.mp ha.1 (e.symm i))),?_⟩
    rw [eval_rename]
    simpa only [Function.comp_def,g,Equiv.symm_apply_apply] using ha.2
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity : (0:ℝ) ≤ (m:ℝ)^n)).trans
    ((grid_roots hp' S hS).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (totalDegree_rename_le e p)) (by positivity))
      (by positivity)))

theorem weighted_roots {p : MvPolynomial I K} (hp : p ≠ 0)
    (μ : I → Law α) (hm : 0 < m) (h : ∀ i a, (μ i).wt a ≤ (m:ℝ)⁻¹)
    (z : I → α → K) (hz : ∀ i, Function.Injective (z i)) :
    (Law.pi μ).avg (fun x => if eval (fun i => z i (x i)) p = 0 then 1 else 0) ≤
      (Fintype.card I:ℝ) * p.totalDegree / m := by
  obtain ⟨V,hV,hv,hf⟩ := Law.uniform_majorant μ hm h
    (fun x => if eval (fun i => z i (x i)) p = 0 then 1 else 0)
  refine hf.trans ?_
  rw [subset_pi_prob _ _ hV (fun x => eval (fun i => z i (x i)) p = 0)]
  exact roots_reindex hp (Fintype.equivFin I) z hz V hV

end
end Inverse47

-- LiftMass
/-!
The normalized exact divisibility factor at a prime square and its difference from the determinant test.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {q : ℕ} [Fact q.Prime] {I : Type*}

def liftFactor (R : I → Row (SqRing q)) (y : SqRing q) : ℝ :=
  q * uavg fun x => flag (rowTest R x y)

lemma liftFactor_card (R : I → Row (SqRing q)) (y : SqRing q) :
    liftFactor R y = ((allowed R y).card:ℝ)/q := by
  have hp := (Fact.out : q.Prime).pos
  rw [liftFactor,uavg,ZMod.card,Nat.cast_pow]
  simp only [flag,sum_boole,allowed]
  field_simp

lemma liftFactor_nn (R : I → Row (SqRing q)) (y : SqRing q) :
    0 ≤ liftFactor R y := by rw [liftFactor_card];positivity

variable [Fintype I] [Nonempty I] {R : I → Row (SqRing q)} {y : SqRing q}

lemma lift_to_flag (h : ∀ i, (rowMod R i).valid) (hy : squareReduction q y ≠ 0) :
    liftFactor R y ≤ flag (Aligned (rowMod R)) ∧
    flag (Aligned (rowMod R)) ≤ liftFactor R y + (Fintype.card I:ℝ)/q := by
  have hp := (Fact.out : q.Prime).pos
  rw [liftFactor_card,flag]
  split
  next ha =>
    obtain ⟨h₁,h₂⟩ := allowed_bounds ha y
    rw [div_le_one (by positivity),←add_div,one_le_div (by positivity)]
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  next ha =>
    rw [allowed_empty h hy ha,card_empty,Nat.cast_zero,zero_div,zero_add]
    exact ⟨le_rfl,by positivity⟩

lemma lift_le (h : ∀ i, (rowMod R i).valid) (hy : squareReduction q y ≠ 0) :
    liftFactor R y ≤ 1 := (lift_to_flag h hy).1.trans (flag_le _)

lemma lift_gap (h : ∀ i, (rowMod R i).valid) (hy : squareReduction q y ≠ 0) :
    |liftFactor R y - flag (Aligned (rowMod R))| ≤ (Fintype.card I:ℝ)/q := by
  have hh := lift_to_flag h hy
  rw [abs_of_nonpos (sub_nonpos.mpr hh.1)];linarith [hh.2]

end
end Inverse47

-- ExactPivot
/-!
An exact valuation-one test survives every cleared ancestor denominator. Split the full system into head and child conditions on integral input.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {S : Finset ℤ} {n N t q : ℕ} {D : ℝ} {C : Finset ℕ}
    {a : SplitTree n} {x y p d : ℤ}

def once (q : ℕ) (v : ℤ) := (v:ZMod q) = 0 ∧ (v:SqRing q) ≠ 0

lemma once_dvd (q : ℕ) (v : ℤ) : once q v ↔ (q:ℤ) ∣ v ∧ ¬(q:ℤ)^2 ∣ v := by
  rw [once,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_pow]

lemma once_mul [Fact q.Prime] (hd : (d:ZMod q) ≠ 0) (v : ℤ) :
    once q (d*v) ↔ once q v := by
  have hu : IsUnit (d:SqRing q) :=
    (isUnit_square_iff _).mpr (by rw [map_intCast];exact hd)
  have he (u : SqRing q) : (d:SqRing q)*u = 0 ↔ u = 0 :=
    (show (d:SqRing q)*u = 0 ↔ (d:SqRing q)*u = d*(0:SqRing q) by rw [mul_zero]).trans hu.mul_right_inj
  simp only [once,Int.cast_mul,mul_eq_zero,hd,false_or,Ne,he]

def pivotTests (s : FrequencyTree S n) (a : SplitTree n) (M : TreeLeafIndex n → ℤ)
    (x y : ℤ) := ∀ j q, q ∈ (pieceAt n a j).U → once q ((treeRows S n s a M j).atXY x y)

lemma pivotTests_nil (s : FrequencyTree S 0) (a : SplitTree 0) (M : TreeLeafIndex 0 → ℤ) :
    pivotTests s a M x y := fun j => Empty.elim j

lemma denom_clear {A : Finset ℕ} {b : Pieces} (h : SafeParts N b)
    (hl : Arranged N t n A a) (hr : Reserved n (b.U ∪ C) a) (B : FreqBudget S N D)
    (s : FrequencyTree S (n+1)) {j : Junction n} (hq : q ∈ (pieceAt n a j).U) (v : ℤ) :
    once q (headDen (rootTriple S n s) b * v) ↔ once q v := by
  have hu := pivot_mem.mpr (show ∃ i, q ∈ (pieceAt n a i).U from ⟨j,hq⟩)
  have : Fact q.Prime := ⟨(hl.pivots_ok hu).1⟩
  have hn : q ∉ b.U := fun hc => disjoint_left.mp hr.free hu (mem_union_left _ hc)
  exact once_mul (headDen_nonzero h (triple_at B (hl.pivots_ok hu).2 s) hn) _

theorem pivotTests_succ (B : FreqBudget S N D) (s : FrequencyTree S (n+1))
    {a : SplitTree (n+1)} (ha : Arranged N t (n+1) C a) (h : Reserved (n+1) C a)
    (M : TreeLeafIndex (n+1) → ℤ)
    (he : (headRow (I:=TreeLeafIndex n) (rootTriple S n s) a.1 M).atXY x y =
      headDen (rootTriple S n s) a.1 * p) :
    pivotTests s a M x y ↔
      (∀ q ∈ a.1.U, once q (headDen (rootTriple S n s) a.1 * p)) ∧
      pivotTests s.2.1 a.2.1 (M ∘ Sum.inl) p x ∧ pivotTests s.2.2 a.2.2 (M ∘ Sum.inr) p y := by
  rw [Arranged] at ha
  obtain ⟨_,hb,_,_,_,hl,hr⟩ := ha
  rw [Reserved] at h
  let u := rootTriple S n s
  let v := headRow (I:=TreeLeafIndex n) u a.1 M
  have ht : v.atXY x y = (headDen u a.1:ℤ)*p := he
  have hL (j : Junction n) (q) (hq : q ∈ (pieceAt n a.2.1 j).U) (r : Row ℤ) :
      once q ((v.pullL (headDen u a.1) r).atXY x y) ↔ once q (r.atXY p x) := by
    rw [Row.at_pullL ht]
    exact denom_clear hb hl h.2.1 B s (j:=j) hq _
  have hR (j : Junction n) (q) (hq : q ∈ (pieceAt n a.2.2 j).U) (r : Row ℤ) :
      once q ((v.pullR (headDen u a.1) r).atXY x y) ↔ once q (r.atXY p y) := by
    rw [Row.at_pullR ht]
    exact denom_clear hb hr h.2.2 B s (j:=j) hq _
  let ι : Option (Junction n ⊕ Junction n) → Junction (n+1) := fun j => j
  constructor
  · intro htst
    refine ⟨?_,fun j q hq => (hL j q hq _).mp (htst (ι (some (.inl j))) q hq),
      fun j q hq => (hR j q hq _).mp (htst (ι (some (.inr j))) q hq)⟩
    rw [←he]; exact htst (ι none)
  · rintro ⟨hd,h₁,h₂⟩ j q hq
    change Option (Junction n ⊕ Junction n) at j
    rcases j with _|i
    · rw [←he] at hd
      exact hd q hq
    rcases i with i|i
    · exact (hL i q hq _).mpr (h₁ i q hq)
    · exact (hR i q hq _).mpr (h₂ i q hq)

end
end Inverse47

-- Observe
/-!
Evaluate an observer on integer leaf products. Restriction to the selected primes keeps the expression total.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {I : Type} [Fintype I] {q n : ℕ}

def leafUnits (M : I → ℤ) (q : ℕ) : I → (ZMod q)ˣ := fun i => iz (M i) q

def bulkNZ (P : Finset ℕ) (M : I → ℤ) := ∀ q ∈ P, ∀ i, (M i:ZMod q) ≠ 0
def inputNZ (P : Finset ℕ) (x : ℤ) := ∀ q ∈ P, (x:ZMod q) ≠ 0

omit [Fintype I] in
lemma bulkNZ.mono {P Q : Finset ℕ} {M : I → ℤ} (h : bulkNZ P M) (hs : Q ⊆ P) :
    bulkNZ Q M := fun q hq i => h q (hs hq) i

lemma inputNZ.mono {P Q : Finset ℕ} {x : ℤ} (h : inputNZ P x) (hs : Q ⊆ P) :
    inputNZ Q x := fun q hq => h q (hs hq)

omit [Fintype I] in
lemma bulkNZ.restrict {P : Finset ℕ} {M : I → ℤ} (h : bulkNZ P M)
    {J : Type} (f : J → I) : bulkNZ P (M ∘ f) :=
  fun q hq j => h q hq (f j)

lemma leafUnits_prod [Fact q.Prime] {M : I → ℤ} (h : ∀ i, (M i:ZMod q) ≠ 0) :
    leafMul (leafUnits M q) = ((∏ i, M i : ℤ):ZMod q) := by
  rw [leafMul,Units.coe_prod,Int.cast_prod]
  exact prod_congr rfl fun i _ => iz_val (h i)

def reading (A : MasksFamily) (u : ℤ) (C : Finset ℕ) (f : Lenses I) (x y : ℤ)
    (M : I → ℤ) (q : ℕ) :=
  if h : q.Prime then
    letI := Fact.mk h
    readAt (A q) u C (f q) (x:ZMod q) y (leafUnits M q)
  else 0

def heldAt (A : MasksFamily) (s : NodeFrequencies) (b : Pieces) (p x y l r : ℤ) (q : ℕ) :=
  if h : q.Prime then
    letI := Fact.mk h
    localHeld (A q) s b p x y l r
  else 0

lemma reading_eq [Fact q.Prime] (A : MasksFamily) (u : ℤ) (C : Finset ℕ) (f : Lenses I)
    (x y : ℤ) (M : I → ℤ) :
    reading A u C f x y M q = readAt (A q) u C (f q) x y (leafUnits M q) := by
  rw [reading,dite_eq_left (Fact.out : q.Prime)]

lemma heldAt_eq [Fact q.Prime] (A : MasksFamily) (s : NodeFrequencies) (b : Pieces)
    (p x y l r : ℤ) :
    heldAt A s b p x y l r q = localHeld (A q) s b p x y l r := by
  rw [heldAt,dite_eq_left (Fact.out : q.Prime)]

variable {S : Finset ℤ}

def viewPrime (A : MasksFamily) (n : ℕ) (s : FrequencyTree S n) (a : SplitTree n)
    (C : Finset ℕ) (x y : ℤ) (M : TreeLeafIndex n → ℤ) :=
  reading A (frequencyRoot n s).val C (observers S n s a) x y M

def viewProd (A : MasksFamily) (n : ℕ) (s : FrequencyTree S n) (a : SplitTree n)
    (C : Finset ℕ) (x y : ℤ) (M : TreeLeafIndex n → ℤ) :=
  ∏ q ∈ dormant n a, viewPrime A n s a C x y M q

def leftMass (M : I ⊕ I → ℤ) : ℤ := ∏ i, M (.inl i)
def rightMass (M : I ⊕ I → ℤ) : ℤ := ∏ i, M (.inr i)

end
end Inverse47

-- OnceHead
/-!
The separate valuation-one tests imply integrality once the frequency divides. On a restored input the same tests are exactly coprimality to the compensation set.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {U C : Finset ℕ} {q : ℕ} {s v p x : ℤ}

lemma massOf_dvd_int (h : primeList U) (hd : ∀ q ∈ U, (q:ℤ) ∣ v) : (massOf U:ℤ) ∣ v := by
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  refine prod_primes_dvd _ (fun a ha => Nat.prime_iff.mp (h _ ha)) ?_
  intro a ha
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (hd a ha)

lemma nz_iff_coprime (hp : q.Prime) :
    (x:ZMod q) ≠ 0 ↔ q.Coprime x.natAbs := by
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast,
    hp.coprime_iff_not_dvd]

lemma inputNZ_iff (h : primeList C) :
    inputNZ C x ↔ IsCoprime (massOf C:ℤ) x := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,massOf,Nat.coprime_prod_left_iff]
  exact forall_congr' fun q => forall_congr' fun hq => nz_iff_coprime (h q hq)

lemma inputNZ_frequency (h : primeList C) (hs : s ≠ 0) (hl : ∀ q ∈ C, s.natAbs < q) :
    inputNZ C s := by
  intro q hq
  have : Fact q.Prime := ⟨h _ hq⟩
  exact small_nz hs (hl q hq)

lemma once_integral (h : primeList U) (hs : inputNZ U s) (hd : s ∣ v)
    (ht : ∀ q ∈ U, once q v) : ∃ p, v = s * massOf U * p := by
  have hu := massOf_dvd_int h (v:=v) (fun q hq => ((once_dvd q v).mp (ht q hq)).1)
  exact ((inputNZ_iff h).mp hs).symm.mul_dvd hd hu

lemma once_q_self [Fact q.Prime] (v : ℤ) : once q (q*v) ↔ (v:ZMod q) ≠ 0 := by
  rw [once_dvd,and_iff_right (dvd_mul_right _ _),sq,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact not_congr (mul_dvd_mul_iff_left (by exact_mod_cast (Fact.out : q.Prime).ne_zero))

lemma once_head (h : primeList U) (hs : inputNZ U s) :
    (∀ q ∈ U, once q (s * massOf U * p)) ↔ inputNZ U p := by
  refine forall_congr' fun q => forall_congr' fun hq => ?_
  have : Fact q.Prime := ⟨h _ hq⟩
  have hc : ((massOf (U.erase q):ℤ):ZMod q) ≠ 0 := by
    rw [Int.cast_natCast];exact cof_nz h
  have he : (massOf U:ℤ) = (massOf (U.erase q):ℤ)*q := by
    rw [←Nat.cast_mul];exact congrArg (Nat.cast : ℕ → ℤ) (prod_erase_mul U id hq).symm
  rw [he,show s*((massOf (U.erase q):ℤ)*q)*p = s*((massOf (U.erase q):ℤ)*(q*p)) by ring,
    once_mul (hs _ hq),once_mul hc,once_q_self]

end
end Inverse47

-- IntegerTree
/-!
An integral history requires only its own frequency at each node. The restored entry is kept coprime to the current compensation product.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

def Wide (Q N : ℕ) := ∀ q : ℕ, q.Prime → N < q → q.Coprime Q

def Reverses {S : Finset ℤ} {n : ℕ} (s : FrequencyTree S (n+1)) (a : SplitTree (n+1))
    (M : TreeLeafIndex (n+1) → ℤ) (x y p : ℤ) :=
  numerator (rootTriple S n s) a.1.factors x y (leftMass (I:=TreeLeafIndex n) M)
    (rightMass (I:=TreeLeafIndex n) M) = s.1.val * (a.1.factors.pivot*p)

def IntegerTree (S : Finset ℤ) (V : ℕ) : (n : ℕ) → FrequencyTree S n → SplitTree n →
    (TreeLeafIndex n → ℤ) → ℤ → ℤ → Prop
  | 0, s, _, _, x, y => s.val.natAbs ≤ V ∧ IsCoprime x s.val ∧ IsCoprime y s.val
  | n+1, s, a, M, x, y =>
    (IsCoprime y s.1.val ∧ IsCoprime x s.1.val) ∧
    ∃ p, Reverses s a M x y p ∧ inputNZ a.1.U p ∧
      IntegerTree S V n s.2.1 a.2.1 (M ∘ Sum.inl) p x ∧
      IntegerTree S V n s.2.2 a.2.2 (M ∘ Sum.inr) p y

variable {Q N n t R V : ℕ} {S : Finset ℤ} {C : Finset ℕ} {D : ℝ} {x y p : ℤ}

lemma Wide.coprime (hw : Wide Q N) (h : primeList C) (hc : ∀ q ∈ C, N < q) :
    (massOf C).Coprime Q :=
  Nat.Coprime.prod_left fun i hi => hw i (h i hi) (hc i hi)

lemma Wide.history (B : FreqBudget S N D) (s : FrequencyTree S n) :
    Wide (historyFrequencyProduct S n s) N := fun _ h h' => history_coprime B h h' s

lemma Wide.combine {Q' : ℕ} (h : Wide Q N) (h' : Wide Q' N) (d : ℕ) :
    Wide ((Q*Q')^d) N :=
  fun q hq ht => ((h q hq ht).mul_right (h' q hq ht)).pow_right _

lemma coprime_freq (B : FreqBudget S N D) (h : primeList C) (hc : ∀ q ∈ C, N < q) (s : S) :
    IsCoprime (massOf C:ℤ) s.val :=
  (inputNZ_iff h).mp (inputNZ_frequency h (B.size _ s.property).1
    fun q hq => ((B.size _ s.property).2).trans_lt (hc q hq))

variable {s : FrequencyTree S (n+1)} {a : SplitTree (n+1)} {M : TreeLeafIndex (n+1) → ℤ}

lemma Reverses.at_head (h : Reverses s a M x y p) :
    (headRow (I:=TreeLeafIndex n) (rootTriple S n s) a.1 M).atXY x y =
      headDen (rootTriple S n s) a.1 * p := by
  rw [head_numerator (I:=TreeLeafIndex n) _ _ M,headDen,mul_assoc]
  exact h

lemma IntegerTree.head {n : ℕ} {s : FrequencyTree S n} {a : SplitTree n}
    {M : TreeLeafIndex n → ℤ} (h : IntegerTree S V n s a M x y) :
    IsCoprime x (frequencyRoot n s).val ∧ IsCoprime y (frequencyRoot n s).val := by
  cases n with
  | zero => rw [IntegerTree] at h;exact h.2
  | succ n => rw [IntegerTree] at h;exact h.1.symm

end
end Inverse47

-- FrequencyResidue
/-!
The residue leaves used by the frequency test match the integer products at the same positions in the two subtrees.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

def Realizes {Q n : ℕ} (z : UnitBlock Q n) (M : TreeLeafIndex n → ℤ) :=
  ∀ i, (M i:ZMod Q) = ↑(treeLeafTupleEquiv (ZMod Q)ˣ n z i)

variable {Q n : ℕ}

lemma Realizes.total {z : UnitBlock Q n} {M : TreeLeafIndex n → ℤ} (h : Realizes z M) :
    ((∏ i, M i : ℤ):ZMod Q) = ↑(treeLeafProduct n z) := by
  have he := treeLeafProduct_indexed n (treeLeafTupleEquiv (ZMod Q)ˣ n z)
  rw [Equiv.symm_apply_apply] at he
  rw [he,Units.coe_prod,Int.cast_prod]
  exact prod_congr rfl fun i _ => h i

lemma realizes_blocks {m : ℕ} {Z : Slots n m → ℤ} {z : Slots n m → (ZMod Q)ˣ}
    (h : ∀ i, (Z i:ZMod Q) = ↑(z i)) : Realizes (blocks n m z) (bulkBlockProduct Z) := by
  intro i
  rw [blocks,Equiv.apply_symm_apply,bulkBlockProduct,bulkBlockProduct,Int.cast_prod,Units.coe_prod]
  exact prod_congr rfl fun j _ => h _

variable {z : UnitBlock Q (n+1)} {M : TreeLeafIndex (n+1) → ℤ}

lemma Realizes.left (h : Realizes z M) :
    Realizes (n:=n) z.1 (M ∘ Sum.inl) :=
  fun i => h (.inl i : TreeLeafIndex n ⊕ TreeLeafIndex n)

lemma Realizes.right (h : Realizes z M) :
    Realizes (n:=n) z.2 (M ∘ Sum.inr) :=
  fun i => h (.inr i : TreeLeafIndex n ⊕ TreeLeafIndex n)

lemma Realizes.left_total (h : Realizes z M) :
    ((leftMass (I:=TreeLeafIndex n) M:ℤ):ZMod Q) = ↑(treeLeafProduct n z.1) :=
  h.left.total

lemma Realizes.right_total (h : Realizes z M) :
    ((rightMass (I:=TreeLeafIndex n) M:ℤ):ZMod Q) = ↑(treeLeafProduct n z.2) :=
  h.right.total

end
end Inverse47

-- IntegralStep
/-!
The two tests determine an integer root reversal. At a chosen exact reversal the combined tests reduce to the own-frequency gates and the two descendant tests.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {Q N n t R V : ℕ} {S : Finset ℤ} {C : Finset ℕ} {D : ℝ} {x y p : ℤ}
    {s : FrequencyTree S (n+1)} {a : SplitTree (n+1)}
    {M : TreeLeafIndex (n+1) → ℤ} {z : UnitBlock Q (n+1)}

def BothTests {n : ℕ} (Q V : ℕ) (s : FrequencyTree S n) (a : SplitTree n)
    (M : TreeLeafIndex n → ℤ) (z : UnitBlock Q n) (x y : ℤ) :=
  testTree Q S V n s (profiles n a) x y z ∧ pivotTests s a M x y

lemma current_coprime (B : FreqBudget S N D) (hb : SafeParts N a.1) :
    inputNZ a.1.U s.1.val :=
  (inputNZ_iff hb.primesU).mpr (coprime_freq B hb.primesU
    (fun _ h => hb.large _ (mem_union_right _ h)) s.1)

lemma currently_reduced (B : FreqBudget S N D) (hb : SafeParts N a.1) :
    (IsCoprime (y*a.1.factors.right:ℤ) s.1.val ∧
      IsCoprime (x*a.1.factors.left:ℤ) s.1.val) ↔
    (IsCoprime y s.1.val ∧ IsCoprime x s.1.val) := by
  have hl := coprime_freq B hb.primesL
    (fun _ h => hb.large _ (inParent (inL h))) s.1
  have hr := coprime_freq B hb.primesR
    (fun _ h => hb.large _ (inParent (inR h))) s.1
  exact ⟨fun h => ⟨h.1.of_mul_left_left,h.2.of_mul_left_left⟩,
    fun h => ⟨h.1.mul_left hr,h.2.mul_left hl⟩⟩

variable [NeZero Q]

lemma BothTests.restore (B : FreqBudget S N D) (ha : Arranged N t (n+1) C a)
    (hd : historyFrequencyProduct S (n+1) s ∣ R) (hp : R^(n+2) ∣ Q) (hz : Realizes z M)
    (ht : BothTests Q V s a M z x y) : ∃ p, Reverses s a M x y p := by
  rw [Arranged] at ha
  have hb := ha.2.1
  have hv := frequency_root_dvd (c:=profiles (n+1) a) B hd hp hz.left_total hz.right_total ht.1
  let g := headRow (I:=TreeLeafIndex n) (rootTriple S n s) a.1 M
  have ho (q) (hq : q ∈ a.1.U) : once q (g.atXY x y) :=
    ht.2 (none : Option (Junction n ⊕ Junction n)) q hq
  unfold g at ho
  simp only [head_numerator (I:=TreeLeafIndex n) _ _ M] at ho
  obtain ⟨p,he⟩ := once_integral hb.primesU (current_coprime (s:=s) B hb) hv ho
  rw [mul_assoc] at he
  exact ⟨p,he⟩

lemma BothTests.step (B : FreqBudget S N D) (ha : Arranged N t (n+1) C a)
    (h : Reserved (n+1) C a) (hw : Wide Q N)
    (hd : historyFrequencyProduct S (n+1) s ∣ R) (hp : R^(n+2) ∣ Q) (hz : Realizes z M)
    (he : Reverses s a M x y p) :
    BothTests Q V s a M z x y ↔
    (IsCoprime y s.1.val ∧ IsCoprime x s.1.val) ∧ inputNZ a.1.U p ∧
      BothTests Q V s.2.1 a.2.1 (M ∘ Sum.inl) z.1 p x ∧
      BothTests Q V s.2.2 a.2.2 (M ∘ Sum.inr) z.2 p y := by
  have hpiv := pivotTests_succ B s ha h M he.at_head
  rw [Arranged] at ha
  have hb := ha.2.1
  have hu := hw.coprime hb.primesU (fun q hq => hb.large q (mem_union_right _ hq))
  have ht := test_reversal (V:=V) (c:=profiles (n+1) a) (x:=x) (y:=y) (d:=p) B hd hp
    hz.left_total hz.right_total hu he
  have hr := currently_reduced (s:=s) (x:=x) (y:=y) B hb
  have hs := once_head (p:=p) hb.primesU (current_coprime (s:=s) B hb)
  rw [BothTests,ht,hpiv]
  simp only [BothTests,profiles,headDen,rootTriple,hr,hs]
  exact ⟨fun ⟨⟨a,b,c⟩,d,e,f⟩ => ⟨a,d,⟨b,e⟩,c,f⟩, fun ⟨a,d,⟨b,e⟩,c,f⟩ => ⟨⟨a,b,c⟩,d,e,f⟩⟩

end
end Inverse47

-- IntegralTests
/-!
Exact equivalence between residue tests and the full recursive system of integral reversals and reduced frequencies.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {Q N n t R V : ℕ} {S : Finset ℤ} {C : Finset ℕ} {D : ℝ} {x y : ℤ}
    {s : FrequencyTree S n} {a : SplitTree n} {M : TreeLeafIndex n → ℤ}
    {z : UnitBlock Q n} [NeZero Q]

theorem integral_iff (B : FreqBudget S N D) (ha : Arranged N t n C a)
    (h : Reserved n C a) (hw : Wide Q N)
    (hd : historyFrequencyProduct S n s ∣ R) (hp : R^(n+1) ∣ Q) (hz : Realizes z M) :
    BothTests Q V s a M z x y ↔ IntegerTree S V n s a M x y := by
  induction n generalizing x y C with
  | zero =>
    rw [BothTests,and_iff_left (pivotTests_nil _ _ _),IntegerTree,testTree]
  | succ n ih =>
    have hstep (p : ℤ) (he : Reverses s a M x y p) :=
      BothTests.step (V:=V) B ha h hw hd hp hz he
    have hrest := fun he => BothTests.restore (V:=V) (x:=x) (y:=y) B ha hd hp hz he
    rw [Arranged] at ha
    obtain ⟨rfl,_,_,_,_,hl,hr⟩ := ha
    rw [Reserved] at h
    obtain ⟨h₁,h₂⟩ := child_frequencies hd
    have hp' : R^(n+1) ∣ Q := (pow_dvd_pow R (by omega : n+1 ≤ n+2)).trans hp
    have il (p) := ih (x:=p) (y:=x) hl (h.2.1.mono (sonL_sub _)) h₁ hp' hz.left
    have ir (p) := ih (x:=p) (y:=y) hr (h.2.2.mono (sonR_sub _)) h₂ hp' hz.right
    rw [IntegerTree]
    constructor
    · intro ht
      obtain ⟨p,he⟩ := hrest ht
      obtain ⟨hc,hn,hpL,hpR⟩ := (hstep p he).mp ht
      exact ⟨hc,p,he,hn,(il p).mp hpL,(ir p).mp hpR⟩
    · rintro ⟨hc,p,he,hn,hpL,hpR⟩
      exact (hstep p he).mpr ⟨hc,hn,(il p).mpr hpL,(ir p).mpr hpR⟩

end
end Inverse47

-- FreshData
/-!
Keep coprimality of the two variable inputs separate from disjointness and support conditions on the fixed prime lists.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

structure Fresh {I : Type} (C : Finset ℕ) (M : I → ℤ) (x : ℤ) : Prop where
  small : inputNZ C x
  bulk : ∀ i, IsCoprime x (M i)

structure ClearPair {I : Type} (C : Finset ℕ) (M : I → ℤ) (x y : ℤ) : Prop where
  xy : IsCoprime x y
  left : Fresh C M x
  right : Fresh C M y

structure LeafOK {I : Type} (S : Finset ℤ) (F : Finset ℕ) (M : I → ℤ) : Prop where
  nonzero : bulkNZ F M
  freq : ∀ i, ∀ s : S, IsCoprime (M i) s.val
  sep : ∀ i j, i ≠ j → IsCoprime (M i) (M j)

variable {I J : Type} {C F P : Finset ℕ} {M : I → ℤ} {S : Finset ℤ} {x y : ℤ}

lemma Fresh.restrict (h : Fresh C M x) (hs : P ⊆ C) (ι : J → I) :
    Fresh P (M ∘ ι) x :=
  ⟨h.small.mono hs,fun i => h.bulk (ι i)⟩

lemma LeafOK.restrict (h : LeafOK S F M) (hs : P ⊆ F) {ι : J → I}
    (hi : Function.Injective ι) : LeafOK S P (M ∘ ι) :=
  ⟨(h.nonzero.mono hs).restrict _,fun i => h.freq (ι i),
    fun _ _ he => h.sep _ _ (fun e => he (hi e))⟩

lemma disjoint_coprime (hc : primeList C) (hp : primeList P) (h : Disjoint C P) :
    IsCoprime (massOf C:ℤ) (massOf P) := by
  rw [←inputNZ_iff hc]
  intro q hq
  have : Fact q.Prime := ⟨hc _ hq⟩
  rw [Int.cast_natCast]
  exact massOf_nz hp (disjoint_left.mp h hq)

lemma inputNZ.union (h : inputNZ C x) (h' : inputNZ P x) : inputNZ (C ∪ P) x :=
  fun q hq => (mem_union.mp hq).elim (h q) (h' q)

lemma inputNZ_union_iff : inputNZ (C ∪ P) x ↔ inputNZ C x ∧ inputNZ P x :=
  ⟨fun h => ⟨h.mono subset_union_left,h.mono subset_union_right⟩,fun h => h.1.union h.2⟩

variable [Fintype I]

def partSize (C : Finset ℕ) (M : I → ℤ) (x : ℤ) := x*massOf C*(∏ i, M i)

lemma Fresh.part (h : Fresh C M x) (hc : primeList C) (hy : IsCoprime x y) :
    IsCoprime x (partSize C M y) :=
  (hy.mul_right ((inputNZ_iff hc).mp h.small).symm).mul_right
    (IsCoprime.prod_right fun i _ => h.bulk i)

lemma part_fresh (h : IsCoprime x (partSize C M y)) (hc : primeList C) :
    IsCoprime x y ∧ Fresh C M x := by
  unfold partSize at h
  exact ⟨h.of_mul_right_left.of_mul_right_left, (inputNZ_iff hc).mpr
    h.of_mul_right_left.of_mul_right_right.symm,fun i =>
    h.of_mul_right_right.of_prod_right i (mem_univ _)⟩

lemma part_freq {N : ℕ} {D : ℝ} (B : FreqBudget S N D) (h : LeafOK S F M) (s : S)
    (hx : IsCoprime y s.val) (hc : primeList C) (hh : ∀ q ∈ C, N < q) :
    IsCoprime s.val (partSize C M y) :=
  ((hx.mul_left (coprime_freq B hc hh s)).mul_left
    (IsCoprime.prod_left fun i _ => h.freq i s)).symm

lemma part_pair [Fintype J] {L : J → ℤ}
    (hc : primeList C) (hp : primeList P) (hd : Disjoint C P)
    (hxy : IsCoprime x y) (hx : Fresh P L x) (hy : Fresh C M y)
    (hm : bulkNZ P M) (hl : bulkNZ C L) (hs : ∀ i j, IsCoprime (M i) (L j)) :
    IsCoprime (partSize C M x) (partSize P L y) := by
  have hy' := (inputNZ_iff hc).mp hy.small
  have hc' : IsCoprime (massOf C:ℤ) (partSize P L y) :=
    (hy'.mul_right (disjoint_coprime hc hp hd)).mul_right
      (IsCoprime.prod_right fun j _ => (inputNZ_iff hc).mp fun q hq => hl q hq j)
  have hm' (i) : IsCoprime (M i) (partSize P L y) :=
    ((hy.bulk i).symm.mul_right ((inputNZ_iff hp).mp (fun q hq => hm q hq i)).symm).mul_right
      (IsCoprime.prod_right fun j _ => hs i j)
  exact ((hx.part hp hxy).mul_left hc').mul_left (IsCoprime.prod_left fun i _ => hm' i)

end
end Inverse47

-- PrimeCRT
/-!
Prime products, prime squares and the explicit residue equivalences for the averaging modulus.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open scoped Function

variable {E P B : Finset ℕ} {Q N : ℕ}

abbrev PrimeResidues (P : Finset ℕ) := ∀ p : P, ZMod p.val

lemma power_mass (P : Finset ℕ) (k : ℕ) :
    (massOf P)^k = ∏ p : P, p.val ^ k := by
  rw [prod_pow,massOf,←prod_attach]
  rfl

lemma pairwise_pow (hp : primeList P) (k : ℕ) :
    Pairwise (Nat.Coprime on (fun p : P => p.val^k)) := by
  intro a b hab
  have he : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  exact (((Nat.coprime_primes (hp _ a.property) (hp _ b.property)).mpr he).pow_left k).pow_right k

def primePowersCRT (hp : primeList P) (k : ℕ) :
    ZMod ((massOf P)^k) ≃+* ∀ p : P, ZMod (p.val ^ k) :=
  (ZMod.ringEquivCongr (power_mass P k)).trans (ZMod.prodEquivPi _ (pairwise_pow hp k))

def primesCRT (hp : primeList P) : ZMod (massOf P) ≃+* PrimeResidues P :=
  (ZMod.ringEquivCongr (show massOf P = ∏ p : P, p.val by rw [massOf,←prod_attach];rfl)).trans
    (ZMod.prodEquivPi _ fun a b hab =>
      (Nat.coprime_primes (hp _ a.property) (hp _ b.property)).mpr
        (fun h => hab (Subtype.ext h)))

def totalMod (Q : ℕ) (B P E : Finset ℕ) :=
  (Q * (massOf B)^2) * (massOf P * massOf E)

abbrev JointResidues (Q : ℕ) (B P E : Finset ℕ) :=
  (ZMod Q × (∀ b : B, SqRing b.val)) × ZMod (massOf P) × PrimeResidues E

structure CRTok (Q : ℕ) (B P E : Finset ℕ) : Prop where
  pB : primeList B
  pP : primeList P
  pE : primeList E
  qb : Q.Coprime (massOf B)
  qp : Q.Coprime (massOf P)
  qe : Q.Coprime (massOf E)
  bp : Disjoint B P
  be : Disjoint B E
  pe : Disjoint P E

namespace CRTok

def crt (h : CRTok Q B P E) : ZMod (totalMod Q B P E) ≃+* JointResidues Q B P E := by
  have hbp := Nat.isCoprime_iff_coprime.mp (disjoint_coprime h.pB h.pP h.bp)
  have hbe := Nat.isCoprime_iff_coprime.mp (disjoint_coprime h.pB h.pE h.be)
  have hpe := Nat.isCoprime_iff_coprime.mp (disjoint_coprime h.pP h.pE h.pe)
  let c := ZMod.chineseRemainder
    ((h.qp.mul_right h.qe).mul_left ((hbp.mul_right hbe).pow_left 2))
  let e := (ZMod.chineseRemainder (h.qb.pow_right 2)).trans
    (RingEquiv.prodCongr (RingEquiv.refl _) (primePowersCRT h.pB 2))
  let f := (ZMod.chineseRemainder hpe).trans
    (RingEquiv.prodCongr (RingEquiv.refl _) (primesCRT h.pE))
  exact c.trans (RingEquiv.prodCongr e f)

lemma crt_int (h : CRTok Q B P E) (x : ℤ) :
    h.crt x = (((x:ZMod Q),fun b : B => (x:SqRing b.val)),(x:ZMod (massOf P)),fun p : E => (x:ZMod p.val)) := by
  rw [map_intCast]
  rfl

end CRTok

end
end Inverse47

