import Conjectures.ChromaticTrees.DiameterSevenReconstruction.LawIterate
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecMixed

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowRecGraded
/-!
# Successive homogeneous polynomial rings

The centre product uses the coordinates z_i, the common translation
variable w and the marked variable E. Each has degree one. Keeping
the last two as ordinary polynomials allows the two coefficients to
be extracted separately.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type} [CommRing R]

structure Grading (R : Type) [CommRing R] where
  piece : ℕ → R → Prop
  zero : ∀ n, piece n 0
  one : piece 0 1
  add : ∀ {n a b}, piece n a → piece n b → piece n (a+b)
  sub : ∀ {n a b}, piece n a → piece n b → piece n (a-b)
  mul : ∀ {n m a b}, piece n a → piece m b → piece (n+m) (a*b)

variable (g : Grading R)

def Grading.fibre (n : ℕ) (p : R[X]) : Prop :=
  p.natDegree≤n ∧ ∀ d, d≤n → g.piece (n-d) (p.coeff d)

lemma Grading.sum {I : Type} (s : Finset I) (f : I → R) (n : ℕ)
    (h : ∀ i∈s, g.piece n (f i)) : g.piece n (∑ i∈s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact g.zero n
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact g.add (h _ (Finset.mem_insert_self ..)) (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma Grading.constant {n : ℕ} {x : R} (h : g.piece n x) : g.fibre n (C x) := by
  refine ⟨by simp,?_⟩
  intro d _
  rw [coeff_C]
  split
  next he => subst d; exact h
  exact g.zero _

lemma Grading.variable : g.fibre 1 X := by
  refine ⟨natDegree_X_le,?_⟩
  intro d _
  rw [coeff_X]
  split
  next he => subst d; exact g.one
  exact g.zero _

lemma Grading.product {n m : ℕ} {p q : R[X]} (f : g.fibre n p) (h : g.fibre m q) :
    g.fibre (n+m) (p*q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add f.1 h.1),?_⟩
  intro d _
  rw [coeff_mul]
  apply g.sum
  rintro ⟨i,j⟩ hmem
  have eq : i+j=d := Finset.mem_antidiagonal.mp hmem
  change g.piece _ (p.coeff i*q.coeff j)
  by_cases a : i≤n
  · by_cases b : j≤m
    · rw [show n+m-d=(n-i)+(m-j) by omega]
      exact g.mul (f.2 i a) (h.2 j b)
    rw [coeff_eq_zero_of_natDegree_lt (h.1.trans_lt (lt_of_not_ge b)),mul_zero]
    exact g.zero _
  rw [coeff_eq_zero_of_natDegree_lt (f.1.trans_lt (lt_of_not_ge a)),zero_mul]
  exact g.zero _

def Grading.polys : Grading R[X] where
  piece := g.fibre
  zero := fun n => ⟨by simp,fun d _ => by rw [coeff_zero];exact g.zero _⟩
  one := by simpa only [map_one] using g.constant g.one
  add := fun f h => ⟨(natDegree_add_le _ _).trans (max_le f.1 h.1),fun d hd =>
    by rw [coeff_add]; exact g.add (f.2 d hd) (h.2 d hd)⟩
  sub := fun f h => ⟨(natDegree_sub_le _ _).trans (max_le f.1 h.1),fun d hd =>
    by rw [coeff_sub]; exact g.sub (f.2 d hd) (h.2 d hd)⟩
  mul := fun h k => g.product h k

def coordsGrade : Grading SeriesOps.MP where
  piece n f := f.IsHomogeneous n
  zero := MvPolynomial.isHomogeneous_zero _ _
  one := MvPolynomial.isHomogeneous_one _ _
  add := fun a b => a.add b
  sub := fun a b => a.sub b
  mul := fun a b => a.mul b

end D7.RowRec
end

-- Original module D7.RowRecDet
/-!
# A denominator-free difference of normalized zero-row products

In H the inside variable w occurs once per terminal and the outside
variable E once per row. The crossed difference is homogeneous,
vanishes at E=0, and detects unequal multisets of nonempty rows.
-/

noncomputable section
open Polynomial OrderDual
namespace D7.RowRec
open SeriesOps (MP)

abbrev FormPair := Polynomial (Polynomial MP)

def formalZed (i : ℕ) : MP := MvPolynomial.X (toDual i)

def translatedZed {R : Type} [CommRing R] (z : ℕ → R) (i : ℕ) := X+C (z i)

def zeroProduct (W : Side) : FormPair := full (translatedZed formalZed) W

def centreDiff {R : Type} [CommRing R] (x : ℕ → R) (W U : Side) :=
  full x W*C ((full x U).coeff 0)-full x U*C ((full x W).coeff 0)

def discrepancy (W U : Side) : FormPair := centreDiff (translatedZed formalZed) W U

lemma translated_linear (c : Row) :
    coordsGrade.fibre 1 (form (translatedZed formalZed) c) := by
  induction c using Multiset.induction_on with
  | empty => rw [form,Multiset.map_zero,Multiset.sum_zero]; exact coordsGrade.polys.zero _
  | cons i c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons]
    exact coordsGrade.polys.add (coordsGrade.polys.add coordsGrade.variable
      (coordsGrade.constant (MvPolynomial.isHomogeneous_X _ _))) ih

lemma zeroProduct_linear (W : Side) : coordsGrade.polys.fibre W.card (zeroProduct W) := by
  induction W using Multiset.induction_on with
  | empty =>
    rw [zeroProduct,full,Multiset.map_zero,product,Multiset.map_zero,Multiset.prod_zero,
      Multiset.card_zero]
    exact coordsGrade.polys.polys.one
  | cons c W ih =>
    rw [zeroProduct,full,Multiset.map_cons,product_cons,Multiset.card_cons,add_comm]
    exact coordsGrade.polys.product (coordsGrade.polys.polys.add coordsGrade.polys.variable
      (coordsGrade.polys.constant (translated_linear c))) ih

lemma discrepancy_linear (W U : Side) :
    coordsGrade.polys.fibre (W.card+U.card) (discrepancy W U) := by
  have left := zeroProduct_linear W
  have right := zeroProduct_linear U
  have other := coordsGrade.polys.product right (coordsGrade.polys.constant (left.2 0 (by omega)))
  rw [Nat.sub_zero,add_comm] at other
  exact coordsGrade.polys.polys.sub
    (coordsGrade.polys.product left (coordsGrade.polys.constant (right.2 0 (by omega)))) other

lemma discrepancy_zero (W U : Side) : (discrepancy W U).coeff 0=0 := by
  rw [discrepancy,centreDiff,coeff_sub,coeff_mul_C,coeff_mul_C,mul_comm,sub_self]

lemma translated_inj : Function.Injective (form (translatedZed formalZed)) := by
  let φ : MP →+* Poly := MvPolynomial.eval₂Hom C (fun i => curve (ofDual i))
  let ψ := φ.comp (evalRingHom (0:MP))
  have h : ψ ∘ translatedZed formalZed=curve := by
    funext i
    simp [translatedZed,formalZed,ψ,φ]
  intro c d e
  apply curve_injective
  have k := congrArg ψ e
  rwa [specialize_form,specialize_form,h] at k

lemma zeroProduct_constant {W : Side} (h : Seat.Positive W) : (zeroProduct W).coeff 0≠0 := by
  induction W using Multiset.induction_on with
  | empty => simp [zeroProduct,full,product]
  | cons c W ih =>
    rw [zeroProduct,full,Multiset.map_cons,product_cons,coeff_zero_eq_eval_zero,eval_mul,
      ←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero]
    apply mul_ne_zero _ (ih fun d hd => h _ (Multiset.mem_cons_of_mem hd))
    rw [coeff_add,coeff_X_zero,zero_add,coeff_C_zero]
    intro z
    exact Multiset.card_pos.mp (h c (Multiset.mem_cons_self ..)) (translated_inj
      (z.trans (by simp [form])))

lemma zeroProduct_monic (W : Side) : (zeroProduct W).Monic := product_monic _

theorem discrepancy_ne {W U : Side} (hu : Seat.Positive U) (ne : W≠U) :
    discrepancy W U≠0 := by
  intro h
  change zeroProduct W*C ((zeroProduct U).coeff 0)-
    zeroProduct U*C ((zeroProduct W).coeff 0)=0 at h
  rw [sub_eq_zero] at h
  have e := congrArg Polynomial.leadingCoeff h
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,
    (zeroProduct_monic W).leadingCoeff,(zeroProduct_monic U).leadingCoeff,one_mul,one_mul] at e
  rw [←e] at h
  have eq := mul_right_cancel₀ (C_ne_zero.mpr (zeroProduct_constant hu)) h
  exact ne (Multiset.map_injective translated_inj (product_injective eq))

end D7.RowRec
end

-- Original module D7.RowRecTranslate
/-!
# Translation of the common variable

Shifting all the ratios by the same amount is a Taylor translation
in w. Any coefficient at the common upper degree bound is unchanged,
including when specialization lowers the degree.
-/

noncomputable section
open Polynomial OrderDual
namespace D7.RowRec
open SeriesOps (MP PS Invariant)

variable {R L : Type} [CommRing R] [CommRing L]

lemma centreDiff_map (e : R →+* L) (x : ℕ → R) (W U : Side) :
    (centreDiff x W U).map e=centreDiff (e ∘ x) W U := by
  rw [centreDiff,centreDiff,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
    map_C,map_C,←coeff_map e,←coeff_map e,specialize_full,specialize_full]

lemma discrepancy_map (φ : MP →+* R) (W U : Side) :
    (discrepancy W U).map (mapRingHom φ) =
      centreDiff (translatedZed (φ ∘ formalZed)) W U := by
  rw [discrepancy,centreDiff_map]
  have eq : mapRingHom φ ∘ translatedZed formalZed=translatedZed (φ ∘ formalZed) := by
    funext i
    simp [translatedZed]
  rw [eq]

lemma centreDiff_taylor (z : ℕ → R) (a : R) (W U : Side) :
    (centreDiff (translatedZed z) W U).map (taylorAlgHom a).toRingHom =
      centreDiff (translatedZed (fun i => z i+a)) W U := by
  rw [centreDiff_map]
  have eq : (taylorAlgHom a).toRingHom ∘ translatedZed z =
      translatedZed (fun i => z i+a) := by
    funext i
    change taylor a (X+C (z i))=X+C (z i+a)
    rw [map_add,taylor_X,taylor_C,map_add,add_assoc,add_comm (C a)]
  rw [eq]

lemma top_taylor {p : R[X]} (a : R) {n : ℕ} (h : p.natDegree≤n) :
    (taylor a p).coeff n=p.coeff n := by
  rcases lt_or_eq_of_le h with lt|rfl
  · rw [coeff_eq_zero_of_natDegree_lt lt,
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact lt)]
  have he := leadingCoeff_taylor a p
  rwa [leadingCoeff,leadingCoeff,natDegree_taylor] at he

def onSeries (z : ℕᵒᵈ → PS) : MP →+* PS := MvPolynomial.eval₂Hom MvPowerSeries.C z

lemma series_formula (z : ℕᵒᵈ → PS) (W U : Side) (d : ℕ) :
    ((discrepancy W U).coeff d).map (onSeries z) =
      (centreDiff (translatedZed (fun i => z (toDual i))) W U).coeff d := by
  have he := congrArg (fun P : Polynomial (Polynomial PS) => P.coeff d)
    (discrepancy_map (onSeries z) W U)
  have k : onSeries z ∘ formalZed=fun i => z (toDual i) := funext fun _ =>
    MvPolynomial.eval₂Hom_X' _ _ _
  rw [coeff_map,k] at he
  exact he

lemma discrepancy_invariant (W U : Side) (d n : ℕ)
    (le : ((discrepancy W U).coeff d).natDegree≤n) :
    Invariant (((discrepancy W U).coeff d).coeff n) := by
  intro z a
  let P := (discrepancy W U).coeff d
  have e : P.map (onSeries (fun i => z i+a)) = taylor a (P.map (onSeries z)) := by
    unfold P
    rw [series_formula,series_formula,←centreDiff_taylor (fun i => z (toDual i)) a,coeff_map]
    rfl
  change onSeries _ (P.coeff n) = onSeries z (P.coeff n)
  rw [←coeff_map,←coeff_map,e,top_taylor _ (natDegree_map_le.trans le)]

end D7.RowRec
end

-- Original module D7.RowRecSurface
/-!
# The first nonzero family of homogeneous coefficients

Choose the maximum w-degree among all E-coefficients. Retain only
the terms of that degree. Their z-degrees are the total degree minus
the sum of the two extracted indices, hence pairwise distinct.
-/

noncomputable section
open Polynomial OrderDual
namespace D7.RowRec
open SeriesOps (MP Invariant)

def face (D : FormPair) (n d : ℕ) := (D.coeff d).coeff n
def activeFace (D : FormPair) (n : ℕ) := D.support.filter fun d => face D n d≠0

structure FormLayer (D : FormPair) (n : ℕ) : Prop where
  pos : ∀ d∈D.support, 0<d
  bound : ∀ d∈D.support, (D.coeff d).natDegree≤n
  nonempty : (activeFace D n).Nonempty
  forms : ∃ r : ℕ → ℕ, Set.InjOn r (activeFace D n:Set ℕ) ∧
    ∀ d∈activeFace D n, face D n d ≠ 0 ∧ Invariant (face D n d) ∧ (face D n d).IsHomogeneous (r d)

theorem first_family {W U : Side} (hu : Seat.Positive U) (neq : W≠U) :
    ∃ n, FormLayer (discrepancy W U) n := by
  classical
  let D := discrepancy W U
  have ne : D≠0 := discrepancy_ne hu neq
  have has : D.support.Nonempty := ⟨_,natDegree_mem_support_of_ne_zero ne⟩
  obtain ⟨i,mem,bound⟩ := Finset.exists_max_image D.support (fun d => (D.coeff d).natDegree) has
  let n := (D.coeff i).natDegree
  have live : i∈activeFace D n :=
    Finset.mem_filter.mpr ⟨mem,leadingCoeff_ne_zero.mpr (mem_support_iff.mp mem)⟩
  have gr := discrepancy_linear W U
  have grades (d : ℕ) (hd : d∈activeFace D n) :
      d+n≤W.card+U.card ∧ (face D n d).IsHomogeneous (W.card+U.card-d-n) := by
    obtain ⟨h,k⟩ := Finset.mem_filter.mp hd
    have t := (le_natDegree_of_mem_supp d h).trans gr.1
    have v : coordsGrade.fibre (W.card+U.card-d) (D.coeff d) := gr.2 d t
    have hn := (le_natDegree_of_mem_supp _ (mem_support_iff.mpr k)).trans v.1
    exact ⟨by omega,v.2 n hn⟩
  refine ⟨n,?_,bound,⟨_,live⟩,fun d => W.card+U.card-d-n,?_,?_⟩
  · intro d hd
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact mem_support_iff.mp hd (discrepancy_zero W U)
  · intro d hd e he same
    have a := (grades d hd).1
    have b := (grades e he).1
    dsimp at same
    omega
  · intro d hd
    obtain ⟨k,g⟩ := Finset.mem_filter.mp hd
    exact ⟨g,discrepancy_invariant W U d n (bound d k),(grades d hd).2⟩

def place : MP →+* Pole.Laurent :=
  (MvPolynomial.aeval (fun i : ℕᵒᵈ => Pole.z (ofDual i))).toRingHom

def readFace (D : FormPair) (n : ℕ) (w : ℕ → Pole.Laurent) :=
  ∑ d∈D.support, place (face D n d)*w d

variable {D : FormPair} {n : ℕ}

lemma face_sum (D : FormPair) (n : ℕ) (w : ℕ → Pole.Laurent) :
    readFace D n w=∑ d∈activeFace D n, place (face D n d)*w d := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro d hd ne
  have eq : face D n d=0 := by_contra fun h => ne (Finset.mem_filter.mpr ⟨hd,h⟩)
  rw [eq,map_zero,zero_mul]

lemma FormLayer.plain (L : FormLayer D n) (law : PlainLaw) : readFace D n Pole.y≠0 := by
  obtain ⟨r,inj,forms⟩ := L.forms
  rw [face_sum]
  exact law L.nonempty (fun d hd => L.pos d (Finset.mem_filter.mp hd).1)
    (face D n) r inj forms

lemma FormLayer.marked (L : FormLayer D n) (law : CommonLaw) {j : ℕ} {A B : Deck.Bag}
    (ha : Pole.Layer j A) (hb : Pole.Layer j B) (ne : A≠B) {t : ℚ} (ht : t≠1) :
    readFace D n (Seat.responseAt A B) ≠
      t • (readFace D n Pole.y * Pole.b 1 * Seat.responseAt A B 1) := by
  obtain ⟨r,inj,forms⟩ := L.forms
  have h := law ha hb ne ht L.nonempty (fun d hd => L.pos d (Finset.mem_filter.mp hd).1)
    (face D n) r inj forms
  rw [face_sum,face_sum,Finset.sum_mul,Finset.sum_mul,Finset.smul_sum,←sub_ne_zero,
    ←Finset.sum_sub_distrib]
  convert h using 1
  apply Finset.sum_congr rfl
  intro d _
  change _=place (face D n d)*_
  simp only [mul_sub,mul_smul_comm,mul_assoc]

end D7.RowRec
end

-- Original module D7.RowRecObserve
/-!
# Reading a homogeneous family against the actual marked shifts

Expand in E before specializing the coefficient ring. This retains
the original support even when some coefficients vanish in the new
ring. The two linear readings correspond to the ordinary centre and
to the marked difference of a layer.
-/

noncomputable section
open Polynomial OrderDual
namespace D7.RowRec
open Symbol (Head model ask)
open Seat (signal responseAt)
open Trunk (zeroRows leaves)

def realized (D : FormPair) : Symbol.Dual := D.map (mapRingHom place)

lemma realized_difference (W U : Side) :
    realized (discrepancy W U) =
      Seat.H W*C ((Seat.H U).coeff 0) - Seat.H U*C ((Seat.H W).coeff 0) := by
  rw [realized,discrepancy_map]
  have eq : translatedZed (place ∘ formalZed) = coord model := by
    funext i
    have hp : place (formalZed i)=Pole.z i := MvPolynomial.aeval_X _ _
    rw [translatedZed,Function.comp_apply,hp,coord,Pole.z_eq]
    simp [model,add_comm]
  rw [eq]
  rfl

def closing (D : FormPair) (q : Symbol.Dual) := Hub.psi model.y (realized D*q)

lemma closing_formula (D : FormPair) (q : Symbol.Dual) :
    closing D q = ∑ d∈D.support, (D.coeff d).map place*ask d q := by
  rw [closing,realized]
  nth_rw 1 [as_sum_support_C_mul_X_pow D]
  rw [Polynomial.map_sum,Finset.sum_mul,D7.HomRules.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,mul_assoc,Hub.scalar]
  rfl

lemma head_finset {I : Type} {n : ℕ} {f : I → Symbol.Poly} {g : I → Pole.Laurent}
    (S : Finset I) (e : ∀ i∈S, Head (f i) n (g i)) :
    Head (∑ i∈S, f i) n (∑ i∈S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Head]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (e i (Finset.mem_insert_self ..)).add (ih fun j hj => e _ (Finset.mem_insert_of_mem hj))

variable {D : FormPair} {n j : ℕ} {A B : Deck.Bag}

lemma FormLayer.read (L : FormLayer D n) (q : Symbol.Dual) (w : ℕ → Pole.Laurent)
    (h : ∀ d, 0<d → Head (ask d q) j (w d)) :
    Head (closing D q) (n+j) (readFace D n w) := by
  rw [closing_formula,readFace]
  apply head_finset
  intro d hd
  have a : Head ((D.coeff d).map place) n (place (face D n d)) :=
    ⟨natDegree_map_le.trans (L.bound d hd),coeff_map _ _⟩
  exact a.mul (h d (L.pos d hd))

lemma FormLayer.ordinary (L : FormLayer D n) : Head (closing D 1) n (readFace D n Pole.y) := by
  apply L.read (j:=0)
  intro d hd
  rw [←Seat.H_empty,Seat.ask_empty d hd]
  exact Symbol.head_C _

lemma mark_head (a : Pole.Layer j A) (b : Pole.Layer j B) (d : ℕ) :
    Head (Seat.markShift d A B) (j+1) (responseAt A B d) := by
  rw [Seat.shift_response]
  simpa only [zero_add,responseAt] using (Seat.shifted_head a b (d+1)).next.add (Seat.shifted_head a b d).shift

lemma FormLayer.mark (L : FormLayer D n) (a : Pole.Layer j A) (b : Pole.Layer j B) :
    Head (closing D (signal A B)) (n+(j+1)) (readFace D n (responseAt A B)) := by
  apply L.read
  intro d _
  rw [signal,FD.delta,Seat.ask_sub,Seat.ask_total,Seat.ask_total]
  exact mark_head a b d

variable {s t : Trunk.Side}

lemma closing_equation (l : leaves s=0) (r : leaves t=0) (e : Seat.mixedEq s t 0 A B) :
    Seat.G t*closing (discrepancy (zeroRows s) (zeroRows t)) (signal A B)=
    closing (discrepancy (zeroRows s) (zeroRows t)) 1 * Seat.act t A B := by
  have h := e
  rw [Seat.mixedEq,mul_zero,zero_add,sub_eq_zero] at h
  have k (q : Symbol.Dual) :
      closing (discrepancy (zeroRows s) (zeroRows t)) q =
        (Seat.H (zeroRows t)).coeff 0 * Hub.psi model.y (Seat.start s*q) -
        (Seat.H (zeroRows s)).coeff 0 * Hub.psi model.y (Seat.start t*q) := by
    rw [closing,realized_difference,Seat.start_zero l,Seat.start_zero r]
    rw [←Hub.scalar,←Hub.scalar,←map_sub]
    apply congrArg (Hub.psi model.y)
    ring
  rw [k,k,mul_one,mul_one]
  change Seat.G t*(_ * Seat.act s A B-_*Seat.act t A B)=
    (_*Seat.G s-_*Seat.G t)*Seat.act t A B
  linear_combination (Seat.H (zeroRows t)).coeff 0 * h

end D7.RowRec
end

-- Original module D7.RowRecCancel
/-!
# Cancellation of the total free term for equal reciprocal sums

The leading terms of the two marked readings cancel because their
ratios A/P agree. The free term lies on the actual line of differences
of layers, so its leading coefficient determines the entire term.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Symbol (Head)
open Seat (responseAt act)
open Trunk (zeroRows leaves)

local instance : CharZero Pole.Laurent := Pole.char0

variable {j : ℕ} {A B : Deck.Bag} {s t : Trunk.Side} {p : Symbol.Poly} {v u : Seat.Stats}

lemma line_head (e : Seat.Line j p) : Head p j (p.coeff j) := by
  obtain ⟨n,hn,X₀,X₁,x,y,_,eq⟩ := e
  have h := ((Symbol.total_head x).sub (Symbol.total_head y)).1
  rw [nsmul_eq_mul,←map_natCast (C : Pole.Laurent →+* Symbol.Poly)] at eq
  rw [←show C (n:Pole.Laurent)*p=FD.total X₀ Symbol.D-FD.total X₁ Symbol.D from eq] at h
  refine ⟨?_,rfl⟩
  by_cases z : p=0
  · simp [z]
  rwa [natDegree_mul (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')) z,natDegree_C,zero_add] at h

lemma ratio_identity (a : Seat.Data (zeroRows s) u) (b : Seat.Data (zeroRows t) v)
    (eq : weight (profile (zeroRows s))=weight (profile (zeroRows t))) :
    (v.A:Pole.Laurent)*u.P=(u.A:Pole.Laurent)*v.P := by
  have h : (v.A:ℚ)*u.P=(u.A:ℚ)*v.P := by
    rw [a.ratio (Seat.positive s),b.ratio (Seat.positive t),eq]
    ring
  exact_mod_cast (show v.A*u.P=u.A*v.P by exact_mod_cast h)

lemma bare_G_head (l : leaves s=0) (a : Seat.Data (zeroRows s) u) :
    Head (X*Seat.G s) (zeroRows s).card (u.A*Pole.y 1) := by
  rw [Seat.bare_G l]
  exact a.bare

lemma bare_act_head (l : leaves s=0) (a : Seat.Data (zeroRows s) u)
    (e : Seat.Moment j A B) :
    Head (act s A B) ((zeroRows s).card+j)
      (u.P*responseAt A B 1+u.A*responseAt A B 1) := by
  rw [Seat.bare_act l]
  exact e.low.leading0 a

lemma total_degree (l : leaves s=0) (r : leaves t=0)
    (a : Seat.Data (zeroRows s) u) (b : Seat.Data (zeroRows t) v)
    (line : Seat.Line (j+1) p) (e : Seat.Moment j A B)
    (h : Seat.mixedEq s t p A B) :
    u.A*Pole.y 1*(v.A*Pole.y 1)*p.coeff (j+1) +
      v.A*Pole.y 1*(u.P*responseAt A B 1+u.A*responseAt A B 1) -
      u.A*Pole.y 1*(v.P*responseAt A B 1+v.A*responseAt A B 1) = 0 := by
  have ga := bare_G_head l a
  have gb := bare_G_head r b
  have core := (ga.mul gb).mul (line_head line)
  have x := (gb.mul (bare_act_head l a e)).shift
  have y := (ga.mul (bare_act_head r b e)).shift
  rw [show (zeroRows t).card+((zeroRows s).card+j)+1 =
    (zeroRows s).card+(zeroRows t).card+(j+1) by omega] at x
  rw [show (zeroRows s).card+((zeroRows t).card+j)+1 =
    (zeroRows s).card+(zeroRows t).card+(j+1) by omega] at y
  apply Seat.Head_vanish ((core.add x).sub y)
  unfold Seat.mixedEq at h
  linear_combination (X:Symbol.Poly)^2 * h

theorem equal_line (l : leaves s=0) (r : leaves t=0)
    (hs : zeroRows s≠0) (ht : zeroRows t≠0)
    (eq : weight (profile (zeroRows s))=weight (profile (zeroRows t)))
    (line : Seat.Line (j+1) p) (e : Seat.Moment j A B)
    (h : Seat.mixedEq s t p A B) : p=0 := by
  obtain ⟨u,a⟩ := Seat.data_exists (zeroRows s)
  obtain ⟨v,b⟩ := Seat.data_exists (zeroRows t)
  have pos := e.pos
  apply line.unique (by omega)
  have na : (u.A:Pole.Laurent)≠0 := Nat.cast_ne_zero.mpr (a.a_pos (Seat.positive s) hs).ne'
  have nb : (v.A:Pole.Laurent)≠0 := Nat.cast_ne_zero.mpr (b.a_pos (Seat.positive t) ht).ne'
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero na (Seat.y_ne 1)) (mul_ne_zero nb (Seat.y_ne 1)))
  rw [mul_zero]
  linear_combination total_degree l r a b line e h -
    Pole.y 1 * responseAt A B 1 * ratio_identity a b eq

end D7.RowRec
end

-- Original module D7.RowRecUnmarked
/-!
# The possible extra coefficient at layer zero

For a positive layer the unshifted reading vanishes identically.
At layer zero the crossed identity has an extra power of w on only
one side. Its coefficient contains the ordinary reading of the first
family. This forces the same vanishing without an incidence hypothesis.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Symbol (Head)
open Seat (signal responseAt act)
open Trunk (zeroRows leaves)

local instance : CharZero Pole.Laurent := Pole.char0

variable {j n : ℕ} {A B : Deck.Bag} {s t : Trunk.Side} {W : Side} {v : Seat.Stats}

lemma hit_raw (a : Pole.Layer j A) (b : Pole.Layer j B) (d : Seat.Data W v) (i : ℕ) :
    Head (Seat.hit A B i W) (W.card+j+1) (v.P*responseAt A B i) := by
  induction d generalizing i with
  | nil => rw [Seat.hit_empty]; simpa using mark_head a b i
  | @cons W v c d ih =>
    rw [Seat.hit_step,Multiset.card_cons,Seat.step,Nat.cast_mul,mul_assoc]
    have f := (Seat.form_head c).mul (ih i)
    rw [show 1+(W.card+j+1)=W.card+1+j+1 by omega] at f
    have e := (ih (i+1)).next
    rw [show W.card+j+1+1=W.card+1+j+1 by omega] at e
    simpa only [zero_add] using e.add f

lemma response_drop (law : PlainLaw) (l : leaves s=0) (r : leaves t=0)
    (L : FormLayer (discrepancy (zeroRows s) (zeroRows t)) n)
    (a : Pole.Layer j A) (b : Pole.Layer j B) (h : Seat.mixedEq s t 0 A B) :
    responseAt A B 0=0 := by
  obtain ⟨v,d⟩ := Seat.data_exists (zeroRows t)
  have raw := hit_raw a b d 0
  rw [←Seat.bare_act r] at raw
  have left := ((bare_G_head r d).mul (L.mark a b)).next
  have right := (L.ordinary.mul raw).shift
  rw [show (zeroRows t).card+(n+(j+1))+1=n+((zeroRows t).card+j+1)+1 by omega] at left
  have z := Seat.Head_vanish (right.sub left) (by
    rw [←closing_equation l r h,mul_assoc,sub_self])
  rw [sub_zero] at z
  have hn : (v.P:Pole.Laurent)≠0 := Nat.cast_ne_zero.mpr (d.p_pos (Seat.positive t)).ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (L.plain law))).resolve_left hn

lemma zero_layer_shift (a : Pole.Layer 0 A) (b : Pole.Layer 0 B)
    (z : responseAt A B 0=0) : Seat.markShift 0 A B=Seat.shifted 1 A B := by
  have he : Seat.shifted 0 A B=0 := by
    have e := Seat.shifted_head a b 0
    ext1
    apply Finsupp.ext
    intro i
    rw [coeff_zero]
    rcases eq_zero_or_pos i with rfl|hi
    · exact e.2.trans z
    exact coeff_eq_zero_of_natDegree_lt (e.1.trans_lt hi)
  rw [Seat.shift_response,he,mul_zero,add_zero,zero_add]

lemma common_low (a : Pole.Layer j A) (b : Pole.Layer j B)
    (z : Seat.markShift 0 A B=Seat.shifted 1 A B) :
    Seat.Low (Seat.hit A B) j (responseAt A B) (responseAt A B 1) (responseAt A B 2)
      (Seat.shifted 1 A B) (Seat.shifted 2 A B) := by
  refine ⟨⟨Seat.hit_step A B,fun i _ => by rw [Seat.hit_empty];exact mark_head a b i⟩,
    ?_,?_,Seat.shifted_head a b 1,Seat.shifted_head a b 2⟩
  · rw [Seat.hit_empty,z];exact Seat.shifted_head a b 1
  rw [Seat.hit_empty,Seat.shift_response,add_comm]

lemma marked_comparison (l : leaves s=0) (r : leaves t=0)
    (L : FormLayer (discrepancy (zeroRows s) (zeroRows t)) n)
    (d : Seat.Data (zeroRows t) v) (a : Pole.Layer j A) (b : Pole.Layer j B)
    (z : Seat.markShift 0 A B=Seat.shifted 1 A B) (h : Seat.mixedEq s t 0 A B) :
    v.A*Pole.y 1 * readFace (discrepancy (zeroRows s) (zeroRows t)) n (responseAt A B)=
    readFace (discrepancy (zeroRows s) (zeroRows t)) n Pole.y *
      (v.P*responseAt A B 1+v.A*responseAt A B 1) := by
  have actHead := (common_low a b z).leading0 d
  rw [←Seat.bare_act r] at actHead
  have left := (bare_G_head r d).mul (L.mark a b)
  have right := (L.ordinary.mul actHead).shift
  rw [show (zeroRows t).card+(n+(j+1))=n+((zeroRows t).card+j)+1 by omega] at left
  apply sub_eq_zero.mp
  apply Seat.Head_vanish (left.sub right)
  rw [mul_assoc,closing_equation l r h,sub_self]

end D7.RowRec
end

-- Original module D7.RowRecNoChange
/-!
# Different zero-row collections with an equal reciprocal sum

This reduction uses only the common shift tests and the actual mixed
coefficient identity. It allows the first change to be at level zero.
There is no prior identification of the positive types on each side.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Trunk (zeroRows leaves)
open Seat (responseAt)

local instance : CharZero Pole.Laurent := Pole.char0

lemma scalar_multiple {P A : ℕ} (pos : 0<A) {F R S : Pole.Laurent}
    (eq : A*Pole.y 1 * R=F*(P*S+A*S)) :
    R=((P+A:ℚ)/A) • (F*Pole.b 1*S) := by
  have hn : (A:ℚ)≠0 := Nat.cast_ne_zero.mpr pos.ne'
  have hA : (A:Pole.Laurent)≠0 := Nat.cast_ne_zero.mpr pos.ne'
  have t : (A:ℚ)*((P+A:ℚ)/A)=P+A := by field_simp
  apply mul_left_cancel₀ (mul_ne_zero hA (Seat.y_ne 1))
  rw [eq,mul_comm (A:Pole.Laurent) (Pole.y 1),mul_assoc]
  conv =>
    rhs
    rw [←nsmul_eq_mul A,←Nat.cast_smul_eq_nsmul ℚ,←mul_smul,t,add_smul,Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul,nsmul_eq_mul,nsmul_eq_mul]
  linear_combination -F*(P*S+A*S)*Pole.yb 1

variable {j : ℕ} {p : Symbol.Poly} {A B : Deck.Bag} {s t : Trunk.Side}

theorem normalized_impossible (law : CommonLaw)
    (l : leaves s=0) (r : leaves t=0) (ht : zeroRows t≠0) (diff : zeroRows s≠zeroRows t)
    (a : Pole.Layer j A) (b : Pole.Layer j B) (ne : A≠B)
    (low : Seat.markShift 0 A B=Seat.shifted 1 A B) (h : Seat.mixedEq s t 0 A B) : False := by
  obtain ⟨n,L⟩ := first_family (Seat.positive t) diff
  obtain ⟨v,d⟩ := Seat.data_exists (zeroRows t)
  have ha := d.a_pos (Seat.positive t) ht
  have hp := d.p_pos (Seat.positive t)
  have bad : (v.P+v.A:ℚ)/v.A≠1 := by
    rw [Ne,div_eq_iff (show (v.A:ℚ)≠0 by positivity),one_mul]
    exact ne_of_gt (lt_add_of_pos_left _ (by positivity))
  exact L.marked law a b ne bad
    (scalar_multiple ha (marked_comparison l r L d a b low h))

theorem equal_mixed_positive (law : CommonLaw)
    (l : leaves s=0) (r : leaves t=0) (hs : zeroRows s≠0) (ht : zeroRows t≠0)
    (diff : zeroRows s≠zeroRows t)
    (eq : weight (profile (zeroRows s))=weight (profile (zeroRows t)))
    (line : Seat.Line (j+1) p) (e : Seat.Moment j A B) (ne : A≠B)
    (h : Seat.mixedEq s t p A B) : False := by
  rw [equal_line l r hs ht eq line e h] at h
  exact normalized_impossible law l r ht diff e.left e.right ne
    (Seat.no_zero_shift e.pos e.left e.right) h

theorem equal_mixed_zero (plain : PlainLaw) (law : CommonLaw)
    (l : leaves s=0) (r : leaves t=0) (ht : zeroRows t≠0) (diff : zeroRows s≠zeroRows t)
    (a : Pole.Layer 0 A) (b : Pole.Layer 0 B) (ne : A≠B)
    (h : Seat.mixedEq s t 0 A B) : False := by
  obtain ⟨n,L⟩ := first_family (Seat.positive t) diff
  have low := zero_layer_shift a b (response_drop plain l r L a b h)
  exact normalized_impossible law l r ht diff a b ne low h

end D7.RowRec
end

-- Original module D7.RowRecSame
/-!
# Returning equal reciprocal sums to the positive subrow tables

The pooled incidence table controls the first free coefficient.
No individual type matching is needed to begin at layer zero.
-/

noncomputable section
namespace D7.RowRec
open Trunk (zeroRows allChildren)
open Deck (bright slice)

variable {s t u v : Trunk.Side}

lemma first_free_zero (e : MixedData s t u v) : Seat.coeffFree 1 s t u v=0 := by
  let _ := Pole.char0
  exact PowerSeries.X_pow_dvd_iff.mp (Machine.free_first Symbol.model e.total.low).1 1 (by decide)

theorem MixedData.equal_bright (e : MixedData s t u v) (plain : PlainLaw) (law : CommonLaw)
    (diff : zeroRows s≠zeroRows t)
    (eq : weight (profile (zeroRows s))=weight (profile (zeroRows t))) :
    bright s=bright u ∧ bright t=bright v := by
  obtain ⟨r,q⟩ := e.ready
  obtain ⟨l,k⟩ := e.bare
  obtain ⟨hs,ht⟩ := e.nonempty
  apply Seat.solve_regular e.trees e.left e.right r q e.total
  intro j a b
  obtain ⟨line,h⟩ := Seat.first_mixed e.trees e.left e.right r q e.total a.1 b
  have x := Pole.slice_layer (Machine.bright_valid s) j
  have y := Pole.slice_layer (Machine.bright_valid u) j
  rcases eq_zero_or_pos j with rfl|pos
  · rw [zero_add,first_free_zero e] at h
    exact equal_mixed_zero plain law l k ht diff x y a.2 h
  exact equal_mixed_positive law l k hs ht diff eq line ⟨x,y,pos⟩ a.2 h

theorem MixedData.equal_children (e : MixedData s t u v) (plain : PlainLaw) (law : CommonLaw)
    (diff : zeroRows s≠zeroRows t)
    (eq : weight (profile (zeroRows s))=weight (profile (zeroRows t))) :
    allChildren s t=allChildren u v := by
  obtain ⟨a,b⟩ := e.equal_bright plain law diff eq
  exact Seat.child_eq e.left e.right (by rw [Seat.all,Seat.all,a,b])

end D7.RowRec
end
