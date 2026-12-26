import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPSlots
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPTransitions
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Oriented
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPCharges
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPGarden
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPGenerators

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPCube
section
-- Adapted from DswStepPerturbedSawinSum/Cube by @xiao-qiu-qiu 10423e4295.


/- NuclearCube -/
section
open GammaDwork Finset Equiv GpFruit.Rank.Tate
open GpFruit.Fiber.Koszul (parity parity_insert)
open GpFruit.Digits (send send_card mem_send send_mul)
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear.Cube

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type}

abbrev Face (J : Type) (t : ℕ) := {I : Finset J // I.card = t}

abbrev Slice (J : Type) (b : Bool) (t : ℕ) :=
  {u : J × Face J t // if b then u.1 ∈ u.2.val else u.1 ∉ u.2.val}

abbrev Whole (J : Type) (X : ℕ → Type) (t : ℕ) := Face J t × X t

abbrev Marked (J : Type) (X : ℕ → Type) (b : Bool) (t : ℕ) := Slice J b t × X t

abbrev Op (p : ℕ) [Fact p.Prime] (X : ℕ → Type) (t : ℕ) :=
  Ball p (X t) →L[ℂ_[p]] Ball p (X t)

/- Signs of the column permutation belong to T. The Koszul sign of
   deleting a column is inserted here once, on the target face. -/
structure Data (p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] [LinearOrder J]
    (X : ℕ → Type) where
  π : Perm J
  D : ∀ t, J → Ball p (X (t+1)) →L[ℂ_[p]] Ball p (X t)
  T : ∀ t, Finset J → Op p X t
  proj : ∀ t, Op p X t
  nuclear : ∀ t (I : Finset J), I.card = t → IsNuclear (T t I)
  square : ∀ t i j x, D t i (D (t+1) j x) = D t j (D (t+1) i x)
  chain : ∀ t (I : Finset J), I.card = t → ∀ i ∉ I, ∀ x,
    T t I (parity ℂ_[p] i I • D t i x) =
      parity ℂ_[p] (π i) (send π I) • D t (π i) (T (t+1) (insert i I) x)
  idem : ∀ t x, proj t (proj t x) = proj t x
  proj_op : ∀ t (I : Finset J), I.card = t →
    ∀ x, proj t (T t I x) = T t I (proj t x)
  proj_d : ∀ t i x, proj t (D t i x) = D t i (proj (t+1) x)

namespace Data
variable (C : Data p J X)

def iterate (t : ℕ) (I : Finset J) : ℕ → Op p X t
  | 0 => 1
  | k+1 => (C.T t (send (C.π^k) I)).comp (iterate t I k)

def term (t k : ℕ) :=
  ∑ I ∈ univ.filter (fun I : Finset J => I.card = t ∧ send (C.π^k) I = I),
    nuclearTrace ((C.proj t).comp (C.iterate t I k))

def alternating (k : ℕ) :=
  ∑ t ∈ range (Fintype.card J + 1), (-1 : ℂ_[p])^t * C.term t k

end Data


namespace Flat

variable {I A B : Type}

private lemma prod_inj (i : I) : Function.Injective (Prod.mk i : A → I × A) :=
  fun _ _ h => congrArg Prod.snd h

def get (i : I) : Ball p (I × A) →L[ℂ_[p]] Ball p A :=
  let L : Ball p (I × A) →ₗ[ℂ_[p]] Ball p A :=
    ⟨⟨fun x => ⟨fun a => x (i,a),x.tendsto_zero.comp (prod_inj i).tendsto_cofinite⟩,
      fun _ _ => rfl⟩,fun _ _ => rfl⟩
  L.mkContinuous 1 fun x => by
    rw [one_mul]
    apply (WeightedC0.norm_le_iff (norm_nonneg _)).mpr
    intro a
    exact WeightedC0.term_le_norm x (i,a)

def put (i : I) : Ball p A →L[ℂ_[p]] Ball p (I × A) :=
  Raw.along p (Prod.mk i)

lemma get_apply (i : I) (x : Ball p (I × A)) (a : A) : get i x a = x (i,a) := rfl

lemma get_put (i : I) (x : Ball p A) : get i (put i x) = x :=
  WeightedC0.ext fun a => Raw.along_coord (prod_inj i) x a

lemma get_other {i j : I} (h : i ≠ j) (x : Ball p A) : get i (put j x) = 0 := by
  apply WeightedC0.ext
  intro a
  exact Raw.along_miss (Prod.mk j) (i := (i,a))
    (by rintro ⟨_,he⟩; exact h (congrArg Prod.fst he).symm) x

lemma ext {x y : Ball p (I × A)} (he : ∀ i, get i x = get i y) : x = y := by
  apply WeightedC0.ext
  rintro ⟨i,a⟩
  exact DFunLike.congr_fun (he i) a

variable [Fintype I]

def join (x : I → Ball p A) : Ball p (I × A) := ∑ i, put i (x i)

lemma get_join (x : I → Ball p A) (i : I) : get i (join x) = x i := by
  rw [join,map_sum,sum_eq_single_of_mem i (mem_univ _)]
  · exact get_put i _
  · exact fun j _ hj => get_other hj.symm _

lemma expand (x : Ball p (I × A)) : ∑ i, put i (get i x) = x :=
  ext fun i => get_join (fun j => get j x) i

def coords : Ball p (I × A) ≃ₗ[ℂ_[p]] (I → Ball p A) := by
  let l : Ball p (I × A) →ₗ[ℂ_[p]] (I → Ball p A) :=
    LinearMap.pi fun i => (get i).toLinearMap
  exact LinearEquiv.ofBijective l
    ⟨fun _ _ h => ext (congrFun h),fun x => ⟨join x,funext (get_join x)⟩⟩

def build (f : I → Ball p B →L[ℂ_[p]] Ball p A) : Ball p B →L[ℂ_[p]] Ball p (I × A) :=
  ∑ i, (put i).comp (f i)

lemma get_build (f : I → Ball p B →L[ℂ_[p]] Ball p A) (i : I) (x : Ball p B) :
    get i (build f x) = f i x := by
  rw [build,sum_apply]
  exact get_join (fun j => f j x) i

variable (π : Perm I) (T : I → Ball p A →L[ℂ_[p]] Ball p A)

def permute : Ball p (I × A) →L[ℂ_[p]] Ball p (I × A) :=
  ∑ i, (put (π i)).comp ((T i).comp (get i))

theorem nuclear (h : ∀ i, IsNuclear (T i)) : IsNuclear (permute π T) :=
  sum_nuclear _ _ fun i => ((h i).comp_right _).comp_left _

lemma get_permute (i : I) (x : Ball p (I × A)) :
    get (π i) (permute π T x) = T i (get i x) := by
  rw [permute,sum_apply,map_sum,sum_eq_single_of_mem i (mem_univ _)]
  · exact get_put (π i) _
  · exact fun j _ hj => get_other (π.injective.ne hj.symm) _

lemma permute_put (i : I) (x : Ball p A) :
    permute π T (put i x) = put (π i) (T i x) := by
  rw [permute,sum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · simp only [ContinuousLinearMap.comp_apply,get_put]
  · intro j _ hj
    simp only [ContinuousLinearMap.comp_apply,get_other hj,map_zero]

def across (P : Ball p A →L[ℂ_[p]] Ball p A) :
    Ball p (I × A) →L[ℂ_[p]] Ball p (I × A) :=
  permute (Equiv.refl I) (fun _ => P)

lemma get_across (P : Ball p A →L[ℂ_[p]] Ball p A)
    (i : I) (x : Ball p (I × A)) : get i (across P x) = P (get i x) :=
  get_permute (Equiv.refl I) (fun _ => P) i x

lemma across_put (P : Ball p A →L[ℂ_[p]] Ball p A)
    (i : I) (x : Ball p A) : across P (put i x) = put i (P x) :=
  permute_put (Equiv.refl I) (fun _ => P) i x

abbrev projected (P : Ball p A →L[ℂ_[p]] Ball p A) (h : ∀ i, IsNuclear (T i))
    (hi : ∀ x, P (P x) = P x) (hc : ∀ i x, P (T i x) = T i (P x)) :
    Projected p where
  raw := ⟨_,_,permute π T,nuclear π T h⟩
  proj := across P
  idem x := by
    apply ext
    intro i
    rw [get_across,get_across,hi]
  comm x := by
    apply ext
    intro j
    obtain ⟨i,rfl⟩ := π.surjective j
    change get (π i) (across P (permute π T x)) = get (π i) (permute π T (across P x))
    rw [get_across,get_permute,get_permute,get_across,hc]

theorem trace (U : Ball p (I × A) →L[ℂ_[p]] Ball p (I × A)) (h : IsNuclear U) :
    nuclearTrace U = ∑ i : I, nuclearTrace (((get i).comp U).comp (put i)) := by
  let g (i : I) := (put i).comp ((get i).comp U)
  have hg (i : I) : IsNuclear (g i) := (h.comp_left _).comp_left _
  have he : ∑ i, g i = U := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply]
    exact expand (U x)
  calc
    _ = nuclearTrace (∑ i, g i) := congrArg _ he.symm
    _ = _ := by
      rw [trace_sum univ g hg]
      exact sum_congr rfl fun i _ =>
        (nuclearTrace_comp_comm (h.comp_left (get i)) (put i)).symm

end Flat

def facePerm (π : Perm J) (t : ℕ) : Perm (Face J t) where
  toFun I := ⟨send π I.val,(send_card _ _).trans I.property⟩
  invFun I := ⟨send π.symm I.val,(send_card _ _).trans I.property⟩
  left_inv I := by
    apply Subtype.ext
    change send π.symm (send π I.val) = I.val
    ext j
    obtain ⟨i,rfl⟩ := π.symm.surjective j
    rw [mem_send]
    obtain ⟨u,rfl⟩ := π.surjective i
    rw [mem_send,π.symm_apply_apply]
  right_inv I := by
    apply Subtype.ext
    change send π (send π.symm I.val) = I.val
    ext j
    obtain ⟨i,rfl⟩ := π.surjective j
    rw [mem_send]
    obtain ⟨u,rfl⟩ := π.symm.surjective i
    rw [mem_send,π.apply_symm_apply]

def slicePerm (π : Perm J) (b : Bool) (t : ℕ) : Perm (Slice J b t) :=
  (Equiv.prodCongr π (facePerm π t)).subtypeEquiv (by
    rintro ⟨j,I⟩
    change (if b then j ∈ I.val else j ∉ I.val) ↔
      (if b then π j ∈ send π I.val else π j ∉ send π I.val)
    rw [mem_send])

namespace Data

variable (C : Data p J X)

abbrev fullStage (t : ℕ) : Projected p :=
  Flat.projected (facePerm C.π t) (fun I => C.T t I.val) (C.proj t)
    (fun I => C.nuclear _ _ I.property) (C.idem t) (fun I => C.proj_op _ _ I.property)

abbrev cutStage (b : Bool) (t : ℕ) : Projected p :=
  Flat.projected (slicePerm C.π b t) (fun u => C.T t u.val.2.val) (C.proj t)
    (fun u => C.nuclear _ _ u.val.2.property) (C.idem t)
    (fun u => C.proj_op _ _ u.val.2.property)

end Data


section Differential

open Flat

variable {t : ℕ}

def above (I : Face J t) (i : J) (hi : i ∉ I.val) : Face J (t+1) :=
  ⟨insert i I.val,by rw [card_insert_of_notMem hi,I.property]⟩

omit [Fintype J] in
lemma above_val (I : Face J t) (i : J) (hi : i ∉ I.val) :
    (above I i hi).val = insert i I.val := rfl

omit [Fintype J] [LinearOrder J] in
lemma face_val (π : Perm J) (I : Face J t) : (facePerm π t I).val = send π I.val := rfl

omit [Fintype J] in
lemma face_insert (π : Perm J) (I : Face J t) (i : J) (hi : i ∉ I.val)
    (h : π i ∉ (facePerm π t I).val) :
    above (facePerm π t I) (π i) h = facePerm π (t+1) (above I i hi) := by
  apply Subtype.ext
  rw [above_val,face_val,face_val,above_val,send,send,map_insert]
  rfl

namespace Data
variable (C : Data p J X)

def edge (I : Face J t) (i : J) :
    Ball p (Whole J X (t+1)) →L[ℂ_[p]] Ball p (X t) :=
  if hi : i ∉ I.val then
    parity ℂ_[p] i I.val • (C.D t i).comp (get (above I i hi))
  else 0

lemma edge_in (I : Face J t) (i : J) (hi : i ∈ I.val) (x : Ball p (Whole J X (t+1))) :
    C.edge I i x = 0 := by
  rw [edge,dite_eq_right (not_not.mpr hi),zero_apply]

lemma edge_out (I : Face J t) (i : J) (hi : i ∉ I.val) (x : Ball p (Whole J X (t+1))) :
    C.edge I i x = parity ℂ_[p] i I.val • C.D t i (get (above I i hi) x) := by
  rw [edge,dite_eq_left hi,smul_apply,ContinuousLinearMap.comp_apply]

def lower (t : ℕ) :
    Ball p (Whole J X (t+1)) →L[ℂ_[p]] Ball p (Whole J X t) :=
  build fun I => ∑ i, C.edge I i

lemma lower_apply (I : Face J t) (x : Ball p (Whole J X (t+1))) :
    get I (C.lower t x) = ∑ i, C.edge I i x := by
  rw [lower,get_build,sum_apply]

def path (I : Face J t) (i j : J) (x : Ball p (Whole J X (t+2))) : Ball p (X t) :=
  if hi : i ∉ I.val then
    parity ℂ_[p] i I.val • C.D t i (C.edge (above I i hi) j x)
  else 0

lemma path_in (I : Face J t) {i j : J} (hi : i ∈ I.val)
    (x : Ball p (Whole J X (t+2))) : C.path I i j x = 0 := by
  rw [path,dite_eq_right (not_not.mpr hi)]

lemma path_second (I : Face J t) {i j : J} (hj : j ∈ insert i I.val)
    (x : Ball p (Whole J X (t+2))) : C.path I i j x = 0 := by
  rw [path]
  split
  · rename_i hi
    rw [edge_in _ _ _ (show j ∈ (above I i hi).val from hj),map_zero,smul_zero]
  · rfl

lemma path_sum (I : Face J t) (i : J) (x : Ball p (Whole J X (t+2))) :
    C.edge I i (C.lower (t+1) x) = ∑ j, C.path I i j x := by
  by_cases hi : i ∈ I.val
  · rw [edge_in _ _ _ hi]
    exact (sum_eq_zero fun _ _ => C.path_in I hi x).symm
  rw [edge_out _ _ _ hi,lower_apply,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [path,dite_eq_left hi]

set_option maxHeartbeats 500000 in
lemma path_pair (I : Face J t) (i j : J) (x : Ball p (Whole J X (t+2))) :
    C.path I i j x + C.path I j i x = 0 := by
  by_cases hi : i ∈ I.val
  · rw [C.path_in I hi,C.path_second I (mem_insert_of_mem hi),zero_add]
  by_cases hj : j ∈ I.val
  · rw [C.path_second I (mem_insert_of_mem hj),C.path_in I hj,zero_add]
  by_cases hij : i = j
  · subst j
    rw [C.path_second I (mem_insert_self _ _),zero_add]
  have hji : j ∉ (above I i hi).val := by simp [above_val,Ne.symm hij,hj]
  have hij' : i ∉ (above I j hj).val := by simp [above_val,hij,hi]
  have hsame : above (above I i hi) j hji = above (above I j hj) i hij' :=
    Subtype.ext (Finset.insert_comm j i I.val)
  rw [path,dite_eq_left hi,path,dite_eq_left hj,C.edge_out _ _ hji,C.edge_out _ _ hij',
    hsame,map_smul,map_smul,C.square t i j,smul_smul,smul_smul,← add_smul,
    above_val,above_val,parity_insert _ _ hi,parity_insert _ _ hj]
  have hz : parity ℂ_[p] i I.val *
      ((if i < j then -1 else 1 : ℂ_[p]) * parity ℂ_[p] j I.val) +
      parity ℂ_[p] j I.val *
      ((if j < i then -1 else 1 : ℂ_[p]) * parity ℂ_[p] i I.val) = 0 := by
    rcases lt_or_gt_of_ne hij with h|h
    · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h.le)]
      ring
    · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h.le)]
      ring
  rw [hz,zero_smul]

theorem lower_square (t : ℕ) (x : Ball p (Whole J X (t+2))) :
    C.lower t (C.lower (t+1) x) = 0 := by
  apply Flat.ext
  intro I
  rw [map_zero,lower_apply]
  simp_rw [C.path_sum]
  let y := ∑ i, ∑ j, C.path I i j x
  have h : (2:ℂ_[p]) • y = 0 := by
    rw [two_smul]
    unfold y
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_eq_zero fun j _ => C.path_pair I i j x
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

abbrev fullOp (t : ℕ) : Ball p (Whole J X t) →L[ℂ_[p]] Ball p (Whole J X t) :=
  (C.fullStage t).raw.op

abbrev fullProj (t : ℕ) : Ball p (Whole J X t) →L[ℂ_[p]] Ball p (Whole J X t) :=
  (C.fullStage t).proj

lemma move (I : Face J t) (x : Ball p (Whole J X t)) :
    get (facePerm C.π t I) (C.fullOp t x) = C.T t I.val (get I x) :=
  get_permute (facePerm C.π t) (fun a => C.T t a.val) I x

lemma project (I : Face J t) (x : Ball p (Whole J X t)) :
    get I (C.fullProj t x) = C.proj t (get I x) := get_across _ _ _

theorem lower_op (t : ℕ) (x : Ball p (Whole J X (t+1))) :
    C.lower t (C.fullOp (t+1) x) = C.fullOp t (C.lower t x) := by
  apply Flat.ext
  intro M
  obtain ⟨I,rfl⟩ := (facePerm C.π t).surjective M
  rw [C.move,lower_apply,lower_apply,map_sum,← Equiv.sum_comp C.π]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I.val
  · have hi' : C.π i ∈ (facePerm C.π t I).val := (mem_send _ _ _).mpr hi
    rw [C.edge_in _ _ hi',C.edge_in _ _ hi,map_zero]
  have hi' : C.π i ∉ (facePerm C.π t I).val := (mem_send _ _ _).not.mpr hi
  rw [C.edge_out _ _ hi',C.edge_out _ _ hi,face_insert _ _ _ hi,C.move,
    C.chain t I.val I.property i hi,face_val,above_val]

theorem lower_proj (t : ℕ) (x : Ball p (Whole J X (t+1))) :
    C.fullProj t (C.lower t x) = C.lower t (C.fullProj (t+1) x) := by
  apply Flat.ext
  intro I
  rw [project,lower_apply,lower_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I.val
  · rw [C.edge_in _ _ hi,C.edge_in _ _ hi,map_zero]
  rw [C.edge_out _ _ hi,C.edge_out _ _ hi,map_smul,proj_d,project]

end Data
end Differential

end GpFruit.Nuclear.Cube
end
end

/- NuclearCubeSlice -/
section
open GammaDwork Finset Equiv GpFruit.Rank.Tate
open GpFruit.Digits (send mem_send)
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear.Cube

open Flat

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {t : ℕ} {b : Bool}

def matchesSide (b : Bool) (j : J) (I : Face J t) : Prop :=
  if b then j ∈ I.val else j ∉ I.val

omit [Fintype J] [LinearOrder J] in
lemma matches_move (π : Perm J) (b : Bool) (j : J) (I : Face J t) :
    matchesSide b (π j) (facePerm π t I) ↔ matchesSide b j I := by
  unfold matchesSide
  rw [face_val,mem_send]

def spread (b : Bool) (j : J) :
    Ball p (Marked J X b t) →L[ℂ_[p]] Ball p (Whole J X t) :=
  build fun I => if h : matchesSide b j I then get (⟨(j,I),h⟩ : Slice J b t) else 0

omit [LinearOrder J] in
lemma spread_on {j : J} {I : Face J t} (h : matchesSide b j I) (x : Ball p (Marked J X b t)) :
    get I (spread b j x) = get (⟨(j,I),h⟩ : Slice J b t) x := by
  rw [spread,get_build,dite_eq_left h]

omit [LinearOrder J] in
lemma spread_off {j : J} {I : Face J t} (h : ¬ matchesSide b j I)
    (x : Ball p (Marked J X b t)) : get I (spread b j x) = 0 := by
  rw [spread,get_build,dite_eq_right h,zero_apply]

omit [LinearOrder J] in
theorem spread_ext {x y : Ball p (Marked J X b t)}
    (h : ∀ j, spread b j x = spread b j y) : x = y := by
  apply Flat.ext
  rintro ⟨⟨j,I⟩,hi⟩
  have hh := congrArg (get I) (h j)
  rwa [spread_on (show matchesSide b j I from hi),spread_on (show matchesSide b j I from hi)] at hh

def collect (b : Bool) : (J → Ball p (Whole J X t)) →ₗ[ℂ_[p]] Ball p (Marked J X b t) :=
  Flat.coords.symm.toLinearMap.comp (LinearMap.pi fun u =>
    (get u.val.2).toLinearMap.comp (LinearMap.proj u.val.1))

lemma get_collect (u : Slice J b t) (x : J → Ball p (Whole J X t)) :
    get u (collect b x) = get u.val.2 (x u.val.1) := by
  let y (v : Slice J b t) := get v.val.2 (x v.val.1)
  exact congrFun ((Flat.coords (I := Slice J b t)).apply_symm_apply y) u

lemma spread_collect {j : J} {I : Face J t} (h : matchesSide b j I)
    (x : J → Ball p (Whole J X t)) : get I (spread b j (collect b x)) = get I (x j) := by
  rw [spread_on h,get_collect]

lemma collect_spread (b : Bool) (x : Ball p (Marked J X b t)) :
    collect b (fun j => spread b j x) = x := by
  apply Flat.ext
  rintro ⟨⟨j,I⟩,hi⟩
  rw [get_collect]
  exact spread_on (show matchesSide b j I from hi) x

lemma spread_sum (x : J → Ball p (Whole J X t)) (j : J) :
    spread false j (collect false x) + spread true j (collect true x) = x j := by
  apply Flat.ext
  intro I
  rw [map_add]
  by_cases hj : j ∈ I.val
  · rw [spread_off (show ¬matchesSide false j I from not_not.mpr hj),
      spread_collect (show matchesSide true j I from hj),zero_add]
  rw [spread_off (show ¬matchesSide true j I from hj),
    spread_collect (show matchesSide false j I from hj),add_zero]

def splitLevel (p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] [LinearOrder J]
    (X : ℕ → Type) (t : ℕ) :
    (Ball p (Marked J X false t) × Ball p (Marked J X true t)) ≃ₗ[ℂ_[p]]
      (J → Ball p (Whole J X t)) := by
  let f := (collect (p := p) (J := J) (X := X) (t := t) false).prod (collect true)
  refine (LinearEquiv.ofBijective f ⟨?_,?_⟩).symm
  · intro x y h
    have hl : collect false x = collect false y := congrArg Prod.fst h
    have hr : collect true x = collect true y := congrArg Prod.snd h
    funext j
    exact (spread_sum x j).symm.trans (by rw [hl,hr,spread_sum])
  · rintro ⟨x,y⟩
    refine ⟨fun j => spread false j x + spread true j y,?_⟩
    apply Prod.ext
    · change collect false (fun j => spread false j x + spread true j y) = x
      apply Flat.ext
      rintro ⟨⟨j,I⟩,h⟩
      have hi : j ∉ I.val := h
      rw [get_collect]
      change get I (spread false j x + spread true j y) = _
      rw [map_add,spread_on (show matchesSide false j I from hi),
        spread_off (show ¬matchesSide true j I from hi),add_zero]
    · change collect true (fun j => spread false j x + spread true j y) = y
      apply Flat.ext
      rintro ⟨⟨j,I⟩,h⟩
      have hi : j ∈ I.val := h
      rw [get_collect]
      change get I (spread false j x + spread true j y) = _
      rw [map_add,spread_off (show ¬matchesSide false j I from not_not.mpr hi),
        spread_on (show matchesSide true j I from hi),zero_add]

lemma split_left (x : Ball p (Marked J X false t)) (j : J) :
    splitLevel p J X t (x,0) j = spread false j x := by
  let v := splitLevel p J X t (x,0)
  have he : (collect false v,collect true v) = (x,0) :=
    (splitLevel p J X t).symm_apply_apply _
  have hl : collect false v = x := congrArg Prod.fst he
  have hr : collect true v = 0 := congrArg Prod.snd he
  have h := spread_sum v j
  rw [hl,hr,map_zero,add_zero] at h
  exact h.symm

lemma split_right (x : J → Ball p (Whole J X t)) :
    ((splitLevel p J X t).symm x).2 = collect true x := rfl

namespace Data

variable (C : Data p J X)

abbrev cutOp (b : Bool) (t : ℕ) : Ball p (Marked J X b t) →L[ℂ_[p]] Ball p (Marked J X b t) :=
  (C.cutStage b t).raw.op

abbrev cutProj (b : Bool) (t : ℕ) : Ball p (Marked J X b t) →L[ℂ_[p]] Ball p (Marked J X b t) :=
  (C.cutStage b t).proj

lemma cut_move (u : Slice J b t) (x : Ball p (Marked J X b t)) :
    get (slicePerm C.π b t u) (C.cutOp b t x) = C.T t u.val.2.val (get u x) :=
  get_permute (slicePerm C.π b t) (fun a => C.T t a.val.2.val) u x

lemma cut_project (u : Slice J b t) (x : Ball p (Marked J X b t)) :
    get u (C.cutProj b t x) = C.proj t (get u x) := get_across _ _ _

lemma spread_op (x : Ball p (Marked J X b t)) (j : J) :
    spread b (C.π j) (C.cutOp b t x) = C.fullOp t (spread b j x) := by
  apply Flat.ext
  intro I
  obtain ⟨I,rfl⟩ := (facePerm C.π t).surjective I
  rw [C.move]
  by_cases hi : matchesSide b j I
  · rw [spread_on ((matches_move C.π b j I).mpr hi),spread_on hi]
    exact C.cut_move ⟨(j,I),hi⟩ x
  rw [spread_off ((matches_move C.π b j I).not.mpr hi),spread_off hi,map_zero]

lemma spread_proj (x : Ball p (Marked J X b t)) (j : J) :
    spread b j (C.cutProj b t x) = C.fullProj t (spread b j x) := by
  apply Flat.ext
  intro I
  rw [C.project]
  by_cases hi : matchesSide b j I
  · rw [spread_on hi,spread_on hi,C.cut_project]
  rw [spread_off hi,spread_off hi,map_zero]

lemma collect_op (b : Bool) (x : J → Ball p (Whole J X t)) :
    collect b (fun j => C.fullOp t (x (C.π.symm j))) = C.cutOp b t (collect b x) := by
  apply Flat.ext
  intro u
  obtain ⟨u,rfl⟩ := (slicePerm C.π b t).surjective u
  rw [get_collect,C.cut_move,get_collect]
  change get (facePerm C.π t u.val.2) (C.fullOp t (x (C.π.symm (C.π u.val.1)))) = _
  rw [C.π.symm_apply_apply,C.move]

lemma collect_proj (b : Bool) (x : J → Ball p (Whole J X t)) :
    collect b (fun j => C.fullProj t (x j)) = C.cutProj b t (collect b x) := by
  apply Flat.ext
  intro u
  rw [get_collect,C.cut_project,get_collect,C.project]

def cutLower (b : Bool) (t : ℕ) :
    Ball p (Marked J X b (t+1)) →L[ℂ_[p]] Ball p (Marked J X b t) :=
  build fun u => (get u.val.2).comp ((C.lower t).comp (spread b u.val.1))

lemma cutLower_apply (u : Slice J b t) (x : Ball p (Marked J X b (t+1))) :
    get u (C.cutLower b t x) = get u.val.2 (C.lower t (spread b u.val.1 x)) := by
  rw [cutLower,get_build]
  rfl

lemma spread_lower (x : Ball p (Marked J X false (t+1))) (j : J) :
    spread false j (C.cutLower false t x) = C.lower t (spread false j x) := by
  apply Flat.ext
  intro I
  by_cases hi : j ∉ I.val
  · rw [spread_on (show matchesSide false j I from hi),C.cutLower_apply]
  rw [spread_off (show ¬matchesSide false j I from hi),C.lower_apply]
  symm
  apply sum_eq_zero
  intro i _
  by_cases h : i ∈ I.val
  · exact C.edge_in I i h _
  have hbad : ¬matchesSide false j (above I i h) := by
    change ¬j ∉ insert i I.val
    exact not_not.mpr (mem_insert_of_mem (not_not.mp hi))
  rw [C.edge_out I i h,spread_off hbad,map_zero,smul_zero]

lemma collect_lower (x : J → Ball p (Whole J X (t+1))) :
    collect true (fun j => C.lower t (x j)) = C.cutLower true t (collect true x) := by
  apply Flat.ext
  rintro ⟨⟨j,I⟩,hj⟩
  rw [get_collect,C.cutLower_apply]
  change get I (C.lower t (x j)) = get I (C.lower t (spread true j (collect true x)))
  rw [C.lower_apply,C.lower_apply]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ I.val
  · rw [C.edge_in I i h,C.edge_in I i h]
  have ha : matchesSide true j (above I i h) := mem_insert_of_mem (show j ∈ I.val from hj)
  rw [C.edge_out I i h,C.edge_out I i h,spread_collect ha]

lemma cut_square (b : Bool) (t : ℕ) (x : Ball p (Marked J X b (t+2))) :
    C.cutLower b t (C.cutLower b (t+1) x) = 0 := by
  cases b with
  | false =>
    apply spread_ext
    intro j
    rw [spread_lower,spread_lower,lower_square,map_zero]
  | true =>
    let v := fun j => spread true j x
    have h : collect true v = x := collect_spread _ _
    rw [← h,← collect_lower,← collect_lower]
    simp only [lower_square]
    exact map_zero (collect true)

lemma cut_chain (b : Bool) (t : ℕ) (x : Ball p (Marked J X b (t+1))) :
    C.cutLower b t (C.cutOp b (t+1) x) = C.cutOp b t (C.cutLower b t x) := by
  cases b with
  | false =>
    apply spread_ext
    intro j
    obtain ⟨j,rfl⟩ := C.π.surjective j
    rw [spread_lower,spread_op,spread_op,spread_lower,lower_op]
  | true =>
    let v := fun j => spread true j x
    have h : collect true v = x := collect_spread _ _
    rw [← h,← collect_op,← collect_lower,← collect_lower,← collect_op]
    simp only [lower_op]

lemma cut_proj (b : Bool) (t : ℕ) (x : Ball p (Marked J X b (t+1))) :
    C.cutProj b t (C.cutLower b t x) = C.cutLower b t (C.cutProj b (t+1) x) := by
  cases b with
  | false =>
    apply spread_ext
    intro j
    rw [spread_proj,spread_lower,spread_lower,spread_proj,lower_proj]
  | true =>
    let v := fun j => spread true j x
    have h : collect true v = x := collect_spread _ _
    rw [← h,← collect_lower,← collect_proj,← collect_proj,← collect_lower]
    simp only [lower_proj]

end Data


namespace Delete

open GpFruit.Fiber.Koszul (parity parity_insert)

variable {R : Type} [CommRing R]

def twist (R : Type) [CommRing R] (j : J) (I : Finset J) : R :=
  (-1:R)^((I.filter fun i => j < i).card)

omit [Fintype J] in
lemma twist_square (j : J) (I : Finset J) : twist R j I * twist R j I = 1 := by
  rw [twist,← mul_pow,neg_mul_neg,one_mul,one_pow]

omit [Fintype J] in
lemma twist_insert (j : J) (I : Finset J) (i : J) (hi : i ∉ I) :
    twist R j (insert i I) = (if j < i then -1 else 1 : R) * twist R j I := by
  rw [twist,twist,filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => hi (mem_filter.mp h).1),pow_succ']
  · rw [one_mul]

omit [Fintype J] in
lemma twist_edge (j : J) (I : Finset J) (hj : j ∉ I) (i : J) (hi : i ∉ I) :
    twist R j I * parity R i (insert j I) = parity R i I * twist R j (insert i I) := by
  rw [parity_insert i j hj,twist_insert j I i hi]
  ring

def extras (j : J) (I : Face J t) (hj : j ∉ I.val) : Slice J true (t+1) :=
  ⟨(j,above I j hj),show j ∈ insert j I.val from mem_insert_self _ _⟩

def read (j : J) (I : Face J t) (hj : j ∉ I.val)
    (x : Ball p (Marked J X true (t+1))) :=
  twist ℂ_[p] j I.val • get (extras j I hj) x

omit [Fintype J] in
lemma read_twice (j : J) (I : Face J t) (hj : j ∉ I.val)
    (x : Ball p (Marked J X true (t+1))) :
    twist ℂ_[p] j I.val • read j I hj x = get (extras j I hj) x := by
  rw [read,smul_smul,twist_square,one_smul]

def term (C : Data p J X) (j : J) (I : Face J t) (i : J)
    (x : Ball p (Marked J X true (t+2))) : Ball p (X (t+1)) :=
  if hi : i ∉ I.val then
    if hj : j ∉ (above I i hi).val then
      parity ℂ_[p] i I.val • C.D (t+1) i (read j (above I i hi) hj x)
    else 0
  else 0

set_option maxHeartbeats 600000 in
lemma term_eq (C : Data p J X) (j : J) (I : Face J t) (hj : j ∉ I.val) (i : J)
    (x : Ball p (Marked J X true (t+2))) :
    twist ℂ_[p] j I.val • C.edge (above I j hj) i (spread true j x) = term C j I i x := by
  by_cases h : i ∈ I.val
  · have hh : i ∈ (above I j hj).val := mem_insert_of_mem h
    rw [C.edge_in _ _ hh,smul_zero,term,dite_eq_right (not_not.mpr h)]
  by_cases he : i = j
  · subst i
    have hh : j ∈ (above I j hj).val := mem_insert_self _ _
    rw [C.edge_in _ _ hh,smul_zero,term,dite_eq_left h]
    split
    · rename_i hm
      exact (hm hh).elim
    · rfl
  have hi' : i ∉ (above I j hj).val := by simp [above_val,he,h]
  have hj' : j ∉ (above I i h).val := by simp [above_val,Ne.symm he,hj]
  have hh : above (above I j hj) i hi' = above (above I i h) j hj' :=
    Subtype.ext (Finset.insert_comm i j I.val)
  have ht : matchesSide true j (above (above I i h) j hj') := mem_insert_self _ _
  rw [C.edge_out _ _ hi',hh,spread_on ht,term,dite_eq_left h,dite_eq_left hj',
    read,map_smul,smul_smul,smul_smul,above_val,above_val,twist_edge _ _ hj _ h]
  rfl

theorem boundary (C : Data p J X) (j : J) (I : Face J t) (hj : j ∉ I.val)
    (x : Ball p (Marked J X true (t+2))) :
    read j I hj (C.cutLower true (t+1) x) =
      ∑ i ∈ univ \ insert j I.val, term C j I i x := by
  unfold read
  rw [C.cutLower_apply]
  change twist ℂ_[p] j I.val • get (above I j hj) (C.lower (t+1) (spread true j x)) = _
  rw [C.lower_apply,smul_sum]
  calc
    _ = ∑ i, term C j I i x := sum_congr rfl fun i _ => term_eq C j I hj i x
    _ = _ := by
      symm
      refine sum_subset sdiff_subset ?_
      intro i hi ho
      have hm : i ∈ insert j I.val := by
        by_contra hh
        exact ho (mem_sdiff.mpr ⟨hi,hh⟩)
      rw [← term_eq C j I hj,C.edge_in _ _ (show i ∈ (above I j hj).val from hm),smul_zero]

end Delete

end GpFruit.Nuclear.Cube
end
end

/- NuclearCubeGrade -/
section
open GammaDwork Module Finset Equiv
open GpFruit.Rank.Tate (Ball)
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear.Cube

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {m : ℕ}

structure Levels (p : ℕ) [Fact p.Prime] where
  space : ℕ → Projected p
  delta : ∀ t, (space (t+1)).space →ₗ[ℂ_[p]] (space t).space
  squared : ∀ t x, delta t (delta (t+1) x) = 0
  chain : ∀ t x, delta t ((space (t+1)).raw.op x) = (space t).raw.op (delta t x)
  project : ∀ t x, (space t).proj (delta t x) = delta t ((space (t+1)).proj x)

abbrev Index (m : ℕ) := Fin (m+1)
def prev (m : ℕ) := (finRotate (m+1)).symm
def evenDeg (i : Index m) := 2*i.val
def oddDeg (i : Index m) := 2*i.val+1

lemma step_prev {i : Index m} (hi : i ≠ 0) : evenDeg i = oddDeg (prev m i) + 1 := by
  have h : 0 < i.val := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
  rw [evenDeg,oddDeg,prev,coe_finRotate_symm_of_ne_zero hi]
  omega

lemma prev_first (m : ℕ) : prev m 0 = Fin.last m :=
  (Equiv.symm_apply_eq (finRotate (m+1))).mpr finRotate_last.symm

namespace Levels

variable (A : Levels p)

/- This definition also supplies the zero wraparound arrow.
   The indices in the graded object never require an equality cast. -/
def jump (s t : ℕ) : (A.space s).space →ₗ[ℂ_[p]] (A.space t).space :=
  if h : s = t+1 then h.symm ▸ A.delta t else 0

lemma jump_succ (t : ℕ) : A.jump (t+1) t = A.delta t := by
  rw [jump,dite_eq_left rfl]

lemma jump_miss {s t : ℕ} (h : s ≠ t+1) : A.jump s t = 0 := by
  rw [jump,dite_eq_right h]

lemma jump_square (r s t : ℕ) (x : (A.space r).space) :
    A.jump s t (A.jump r s x) = 0 := by
  by_cases h : s = t+1
  · subst s
    by_cases k : r = t+1+1
    · subst r
      rw [jump_succ,jump_succ,A.squared]
    rw [jump_miss _ k,LinearMap.zero_apply,map_zero]
  rw [jump_miss _ h,LinearMap.zero_apply]

lemma jump_chain (s t : ℕ) (x : (A.space s).space) :
    A.jump s t ((A.space s).raw.op x) = (A.space t).raw.op (A.jump s t x) := by
  by_cases h : s = t+1
  · subst s
    rw [jump_succ,A.chain]
  rw [jump_miss _ h,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

lemma jump_proj (s t : ℕ) (x : (A.space s).space) :
    (A.space t).proj (A.jump s t x) = A.jump s t ((A.space s).proj x) := by
  by_cases h : s = t+1
  · subst s
    rw [jump_succ,A.project]
  rw [jump_miss _ h,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

abbrev graded (m : ℕ) : Graded p (Index m) where
  even i := A.space (evenDeg i)
  odd i := A.space (oddDeg i)
  σ := prev m
  d i := A.jump (evenDeg i) (oddDeg (prev m i))
  e i := A.delta (evenDeg i)
  de i y := by
    change A.jump (evenDeg i) (oddDeg (prev m i)) (A.delta (evenDeg i) y) = 0
    rw [← jump_succ]
    exact A.jump_square _ _ _ y
  ed i x := by
    change A.delta (evenDeg (prev m i)) (A.jump (evenDeg i) (oddDeg (prev m i)) x) = 0
    rw [← jump_succ]
    exact A.jump_square _ _ _ x
  d_op i := A.jump_chain _ _
  e_op i := A.chain _
  d_proj i := A.jump_proj _ _
  e_proj i := A.project _

/- Shift the quotient down by one. Pair its old even term i with its old
   odd predecessor. This makes the new bottom term the old
   term of degree one and leaves all deletion signs unchanged. -/
abbrev shifted (m : ℕ) : Graded p (Index m) where
  even i := (A.graded m).odd (prev m i)
  odd i := (A.graded m).even i
  σ := prev m
  d i := (A.graded m).e (prev m i)
  e i := (A.graded m).d i
  de i := (A.graded m).ed i
  ed i := (A.graded m).de (prev m i)
  d_op i := (A.graded m).e_op (prev m i)
  e_op i := (A.graded m).d_op i
  d_proj i := (A.graded m).e_proj (prev m i)
  e_proj i := (A.graded m).d_proj i

end Levels

namespace Data
variable (C : Data p J X)

abbrev fullLevels : Levels p :=
  ⟨C.fullStage,fun t => (C.lower t).toLinearMap,C.lower_square,C.lower_op,C.lower_proj⟩

abbrev cutLevels (b : Bool) : Levels p :=
  ⟨C.cutStage b,fun t => (C.cutLower b t).toLinearMap,C.cut_square b,C.cut_chain b,C.cut_proj b⟩

abbrev total := C.fullLevels.graded (Fintype.card J)
abbrev left := (C.cutLevels false).graded (Fintype.card J)
abbrev right := (C.cutLevels true).shifted (Fintype.card J)

end Data


namespace Data

open Flat GpFruit.Digits
variable (C : Data p J X) {t k : ℕ}

omit [Fintype J] [LinearOrder J] in
lemma iter_face (π : Perm J) (k : ℕ) (I : Face J t) :
    (((facePerm π t)^k) I).val = send (π^k) I.val := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    change I.val = send 1 I.val
    ext j
    exact (mem_send 1 I.val j).symm
  | succ k ih =>
    rw [pow_succ',pow_succ' π,Perm.mul_apply,face_val,ih,send_mul]

lemma full_pow (k : ℕ) (I : Face J t) (x : Ball p (X t)) :
    (C.fullOp t ^ k) (put I x) =
      put (((facePerm C.π t)^k) I) (C.iterate t I.val k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,pow_succ' (facePerm C.π t),Perm.mul_apply,
      iterate,ContinuousLinearMap.comp_apply]
    have h := permute_put (p := p) (facePerm C.π t) (fun a => C.T t a.val)
      (((facePerm C.π t)^k) I) (C.iterate t I.val k x)
    rw [iter_face] at h
    exact h

lemma diagonal_trace (I : Face J t) (k : ℕ) :
    nuclearTrace (((get I).comp ((C.fullProj t).comp (C.fullOp t ^ k))).comp (put I)) =
      if send (C.π^k) I.val = I.val then
        nuclearTrace ((C.proj t).comp (C.iterate t I.val k)) else 0 := by
  have h (x : Ball p (X t)) :
      C.fullProj t ((C.fullOp t ^ k) (put I x)) =
        put (((facePerm C.π t)^k) I) (C.proj t (C.iterate t I.val k x)) := by
    rw [full_pow]
    exact across_put _ _ _
  split
  · rename_i he
    have hi : ((facePerm C.π t)^k) I = I := Subtype.ext ((iter_face C.π k I).trans he)
    congr 1
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply,h,hi,get_put]
  · rename_i he
    have hi : I ≠ ((facePerm C.π t)^k) I := fun hh =>
      he ((iter_face C.π k I).symm.trans (congrArg Subtype.val hh.symm))
    have hz : ((get I).comp ((C.fullProj t).comp (C.fullOp t ^ k))).comp (put I) = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.comp_apply,h,get_other hi,zero_apply]
    rw [hz,nuclearTrace_zero]

theorem trace_level (t : ℕ) (hk : 1 ≤ k) :
    nuclearTrace ((C.fullProj t).comp (C.fullOp t ^ k)) = C.term t k := by
  rw [Flat.trace _ (((C.fullStage t).raw.nuc.pow hk).comp_left (C.fullProj t))]
  let g (I : Finset J) := if send (C.π^k) I = I then
    nuclearTrace ((C.proj t).comp (C.iterate t I k)) else 0
  let s := univ.filter (fun I : Finset J => I.card = t)
  calc
    _ = ∑ I : Face J t, g I.val := sum_congr rfl fun I _ => C.diagonal_trace I k
    _ = ∑ I ∈ s, g I :=
      (Finset.sum_subtype (p := fun I => I.card = t) s (by simp [s]) g).symm
    _ = _ := by
      unfold g s term
      rw [← sum_filter,filter_filter]

lemma term_zero (ht : Fintype.card J < t) (k : ℕ) : C.term t k = 0 := by
  apply sum_eq_zero
  intro I hi
  have h := (mem_filter.mp hi).2.1
  exact (ht.not_ge (h ▸ I.card_le_univ)).elim

lemma pair_sum {K : Type} [CommRing K] (g : ℕ → K) (n : ℕ) :
    ∑ i ∈ range n, (g (2*i) - g (2*i+1)) =
      ∑ i ∈ range (2*n), (-1:K)^i * g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,sum_range_succ,sum_range_succ,
      pow_succ (-1:K) (2*n),pow_mul,neg_one_sq,one_pow]
    ring

theorem trace_eq (hk : 1 ≤ k) : C.total.supertrace k = C.alternating k := by
  let n := Fintype.card J + 1
  change (∑ i : Fin n, nuclearTrace ((C.fullProj (2*i.val)).comp (C.fullOp (2*i.val)^k))) -
    (∑ i : Fin n, nuclearTrace ((C.fullProj (2*i.val+1)).comp (C.fullOp (2*i.val+1)^k))) = _
  simp_rw [C.trace_level _ hk]
  rw [← sum_sub_distrib]
  change (∑ i : Fin n, (fun a => C.term (2*a) k - C.term (2*a+1) k) i.val) = _
  refine (Fin.sum_univ_eq_sum_range (fun a => C.term (2*a) k - C.term (2*a+1) k) n).trans ?_
  refine (pair_sum (fun i => C.term i k) n).trans ?_
  symm
  apply sum_subset (range_mono (show Fintype.card J + 1 ≤ 2*n by unfold n; omega))
  intro i _ hi
  have ht : Fintype.card J < i := by rw [mem_range] at hi; omega
  rw [C.term_zero ht,mul_zero]

end Data

end GpFruit.Nuclear.Cube
end
end

/- NuclearCubePartition -/
section
open GammaDwork Module Equiv Finset GpFruit.Rank.Tate
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear.Cube

open Block
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {ι : Type} [Fintype ι]

namespace Data
variable (C : Data p J X)

abbrev W (s : ι → ℕ) (i : ι) := (C.fullStage (s i)).part
abbrev L (s : ι → ℕ) (i : ι) := (C.cutStage false (s i)).part
abbrev H (s : ι → ℕ) (η : Perm ι) (i : ι) := (C.cutStage true (s (η i))).part

abbrev FSpace (s : ι → ℕ) := Block.total (C.W s)
abbrev LSpace (s : ι → ℕ) := Block.total (C.L s)
abbrev HSpace (s : ι → ℕ) (η : Perm ι) := Block.total (C.H s η)

variable (s : ι → ℕ) (η : Perm ι)

def cutPair : (J → C.FSpace s) →ₗ[ℂ_[p]] (C.LSpace s × C.HSpace s η) :=
  let ev (i : ι) : (J → C.FSpace s) →ₗ[ℂ_[p]] (J → Ball p (Whole J X (s i))) :=
    LinearMap.pi fun j => (pull (C.W s) i).toLinearMap.comp (LinearMap.proj j)
  let l := (components (C.L s)).symm.toLinearMap.comp
    (LinearMap.pi fun i => (collect false).comp (ev i))
  let r := (components (C.H s η)).symm.toLinearMap.comp
    (LinearMap.pi fun i => (collect true).comp (ev (η i)))
  l.prod r

lemma cutPair_left (x : J → C.FSpace s) (i : ι) :
    pull (C.L s) i (C.cutPair s η x).1 = collect false (fun j => pull (C.W s) i (x j)) := by
  let f (i : ι) := collect false (fun j => pull (C.W s) i (x j))
  exact congrFun ((components (C.L s)).apply_symm_apply f) i

lemma cutPair_right (x : J → C.FSpace s) (i : ι) :
    pull (C.H s η) i (C.cutPair s η x).2 =
      collect true (fun j => pull (C.W s) (η i) (x j)) := by
  let f (i : ι) := collect true (fun j => pull (C.W s) (η i) (x j))
  exact congrFun ((components (C.H s η)).apply_symm_apply f) i

theorem cutPair_bijective : Function.Bijective (C.cutPair s η) := by
  constructor
  · intro x y h
    funext j
    apply by_components
    intro i
    let f (k : J) := pull (C.W s) i (x k)
    let g (k : J) := pull (C.W s) i (y k)
    have hl : collect false f = collect false g := by
      unfold f g
      rw [← C.cutPair_left s η,← C.cutPair_left s η,h]
    have hr (k : ι) : collect true (fun a => pull (C.W s) (η k) (x a)) =
        collect true (fun a => pull (C.W s) (η k) (y a)) := by
      rw [← C.cutPair_right,← C.cutPair_right,h]
    have hh : collect true f = collect true g := by
      have hh := hr (η.symm i)
      rw [η.apply_symm_apply] at hh
      exact hh
    exact (spread_sum f j).symm.trans (by rw [hl,hh]; exact spread_sum g j)
  · rintro ⟨x,y⟩
    let r := (LinearEquiv.piCongrLeft ℂ_[p] (fun i => (C.cutStage true (s i)).space) η)
      (components (C.H s η) y)
    let f (i : ι) := splitLevel p J X (s i) (pull (C.L s) i x,r i)
    let z (j : J) := (components (C.W s)).symm (fun i => f i j)
    have hz (i : ι) (j : J) : pull (C.W s) i (z j) = f i j :=
      congrFun ((components (C.W s)).apply_symm_apply _) i
    have he (i : ι) : (collect false (f i),collect true (f i)) =
        (pull (C.L s) i x,r i) :=
      (splitLevel p J X (s i)).symm_apply_apply _
    refine ⟨z,Prod.ext ?_ ?_⟩
    · apply by_components
      intro i
      rw [C.cutPair_left]
      simp_rw [hz]
      exact congrArg Prod.fst (he i)
    · apply by_components
      intro i
      rw [C.cutPair_right]
      simp_rw [hz]
      have hr : (fun i => r (η i)) = components (C.H s η) y :=
        (LinearEquiv.piCongrLeft ℂ_[p] (fun i => (C.cutStage true (s i)).space) η).symm_apply_apply _
      exact (congrArg Prod.snd (he (η i))).trans (congrFun hr i)

def merge : (C.LSpace s × C.HSpace s η) ≃ₗ[ℂ_[p]] (J → C.FSpace s) :=
  (LinearEquiv.ofBijective _ (C.cutPair_bijective s η)).symm

lemma merge_left (x : C.LSpace s) (j : J) (i : ι) :
    pull (C.W s) i (C.merge s η (x,0) j) = spread false j (pull (C.L s) i x) := by
  let z := C.merge s η (x,0)
  have hp : C.cutPair s η z = (x,0) := (C.merge s η).symm_apply_apply _
  have hl := C.cutPair_left s η z i
  rw [hp] at hl
  have hr : collect true (fun k => pull (C.W s) i (z k)) = 0 := by
    obtain ⟨a,rfl⟩ := η.surjective i
    rw [← C.cutPair_right s η,hp]
    exact map_zero _
  have he := spread_sum (fun k => pull (C.W s) i (z k)) j
  rw [← hl,hr,map_zero,add_zero] at he
  exact he.symm

lemma merge_right (x : J → C.FSpace s) (i : ι) :
    pull (C.H s η) i ((C.merge s η).symm x).2 =
      collect true (fun j => pull (C.W s) (η i) (x j)) :=
  C.cutPair_right s η x i

lemma period_left (x : C.LSpace s) (j : J) :
    C.merge s η ((pack (C.L s)).op x,0) (C.π j) = (pack (C.W s)).op (C.merge s η (x,0) j) := by
  apply by_components
  intro i
  rw [pull_op,merge_left,pull_op,merge_left]
  change spread false (C.π j) (C.cutProj false (s i) (C.cutOp false (s i) _)) =
    C.fullProj (s i) (C.fullOp (s i) _)
  rw [spread_proj,spread_op]

lemma period_right (x : J → C.FSpace s) :
    ((C.merge s η).symm (fun j => (pack (C.W s)).op (x (C.π.symm j)))).2 =
      (pack (C.H s η)).op ((C.merge s η).symm x).2 := by
  apply by_components
  intro i
  rw [pull_op,merge_right,merge_right]
  have hh : (fun j => pull (C.W s) (η i) ((pack (C.W s)).op (x (C.π.symm j)))) =
      fun j => (C.W s (η i)).op (pull (C.W s) (η i) (x (C.π.symm j))) :=
    funext fun j => pull_op _ _ _
  rw [hh]
  let y := fun j => pull (C.W s) (η i) (x j)
  change collect true (fun j => C.fullProj (s (η i)) (C.fullOp (s (η i)) (y (C.π.symm j)))) =
    C.cutProj true (s (η i)) (C.cutOp true (s (η i)) (collect true y))
  rw [collect_proj,collect_op]

lemma jump_left (u v : ℕ) (x : Ball p (Marked J X false u)) (j : J) :
    C.fullLevels.jump u v (spread false j x) =
      spread false j ((C.cutLevels false).jump u v x) := by
  by_cases h : u = v+1
  · subst u
    rw [Levels.jump_succ,Levels.jump_succ]
    exact (C.spread_lower x j).symm
  rw [Levels.jump_miss _ h,Levels.jump_miss _ h,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

lemma jump_right (u v : ℕ) (x : J → Ball p (Whole J X u)) :
    (C.cutLevels true).jump u v (collect true x) =
      collect true (fun j => C.fullLevels.jump u v (x j)) := by
  by_cases h : u = v+1
  · subst u
    rw [Levels.jump_succ,Levels.jump_succ]
    exact (C.collect_lower x).symm
  rw [Levels.jump_miss _ h,Levels.jump_miss _ h,LinearMap.zero_apply]
  exact (map_zero (collect true)).symm

variable (m : ℕ)

abbrev evenMerge := C.merge (evenDeg (m := m)) (Equiv.refl _)
abbrev oddMerge := C.merge (oddDeg (m := m)) (prev m)

set_option maxHeartbeats 800000 in
lemma even_d_left (x : C.LSpace (evenDeg (m := m))) (j : J) :
    (C.fullLevels.graded m).down (C.evenMerge m (x,0) j) =
      C.oddMerge m (((C.cutLevels false).graded m).down x,0) j := by
  apply by_components (C.W (oddDeg (m := m)))
  intro k
  obtain ⟨i,rfl⟩ := (prev m).surjective k
  unfold Graded.down evenMerge oddMerge
  rw [merge_left]
  have hw := Block.pull_assemble (C.W evenDeg) (C.W oddDeg) (prev m)
    (C.fullLevels.graded m).d i (C.merge evenDeg (Equiv.refl _) (x,0) j)
  have hl := Block.pull_assemble (C.L evenDeg) (C.L oddDeg) (prev m)
    ((C.cutLevels false).graded m).d i x
  refine hw.trans ?_
  rw [merge_left]
  exact (C.jump_left _ _ _ _).trans (congrArg (spread false j) hl.symm)

set_option maxHeartbeats 800000 in
lemma odd_e_left (x : C.LSpace (oddDeg (m := m))) (j : J) :
    (C.fullLevels.graded m).up (C.oddMerge m (x,0) j) =
      C.evenMerge m (((C.cutLevels false).graded m).up x,0) j := by
  apply by_components (C.W (evenDeg (m := m)))
  intro i
  unfold Graded.up evenMerge oddMerge
  rw [merge_left]
  have hw := Block.pull_assemble (C.W oddDeg) (C.W evenDeg) (Equiv.refl _)
    (C.fullLevels.graded m).e i (C.merge oddDeg (prev m) (x,0) j)
  have hl := Block.pull_assemble (C.L oddDeg) (C.L evenDeg) (Equiv.refl _)
    ((C.cutLevels false).graded m).e i x
  refine hw.trans ?_
  rw [merge_left]
  exact (C.spread_lower _ _).symm.trans (congrArg (spread false j) hl.symm)

set_option maxHeartbeats 800000 in
lemma even_d_right (x : J → C.FSpace (evenDeg (m := m))) :
    ((C.cutLevels true).shifted m).up ((C.evenMerge m).symm x).2 =
      ((C.oddMerge m).symm (fun j => (C.fullLevels.graded m).down (x j))).2 := by
  apply by_components (C.H (oddDeg (m := m)) (prev m))
  intro i
  have hr := Block.pull_assemble (C.H evenDeg (Equiv.refl _)) (C.H oddDeg (prev m))
    (Equiv.refl _) ((C.cutLevels true).shifted m).e i ((C.evenMerge m).symm x).2
  have hw (j : J) := Block.pull_assemble (C.W evenDeg) (C.W oddDeg)
    (prev m) (C.fullLevels.graded m).d i (x j)
  refine hr.trans ?_
  unfold oddMerge evenMerge Graded.down
  rw [merge_right,merge_right]
  refine (C.jump_right (evenDeg i) (oddDeg (prev m i))
    (fun j => pull (C.W evenDeg) i (x j))).trans ?_
  exact congrArg (collect true) (funext fun j => (hw j).symm)

set_option maxHeartbeats 800000 in
lemma odd_e_right (x : J → C.FSpace (oddDeg (m := m))) :
    ((C.cutLevels true).shifted m).down ((C.oddMerge m).symm x).2 =
      ((C.evenMerge m).symm (fun j => (C.fullLevels.graded m).up (x j))).2 := by
  apply by_components (C.H (evenDeg (m := m)) (Equiv.refl _))
  intro k
  obtain ⟨i,rfl⟩ := (prev m).surjective k
  have hr := Block.pull_assemble (C.H oddDeg (prev m)) (C.H evenDeg (Equiv.refl _))
    (prev m) ((C.cutLevels true).shifted m).d i ((C.oddMerge m).symm x).2
  have hw (j : J) := Block.pull_assemble (C.W oddDeg) (C.W evenDeg)
    (Equiv.refl _) (C.fullLevels.graded m).e (prev m i) (x j)
  refine hr.trans ?_
  unfold oddMerge evenMerge Graded.up
  rw [merge_right,merge_right]
  refine (C.collect_lower (t := evenDeg (prev m i))
    (fun j => pull (C.W oddDeg) (prev m i) (x j))).symm.trans ?_
  exact congrArg (collect true) (funext fun j => (hw j).symm)

set_option maxHeartbeats 1600000 in
def partition : PeriodComplex.Partition C.π C.total.folded C.left.folded C.right.folded.shift where
  even := C.evenMerge _
  odd := C.oddMerge _
  d_left := C.even_d_left _
  e_left := C.odd_e_left _
  d_right := C.even_d_right _
  e_right := C.odd_e_right _
  even_left := C.period_left evenDeg (Equiv.refl _)
  odd_left := C.period_left oddDeg (prev _)
  even_right := C.period_right evenDeg (Equiv.refl _)
  odd_right := C.period_right oddDeg (prev _)

end Data
end GpFruit.Nuclear.Cube
end
end

/- NuclearCubeControl -/
section
open GammaDwork Module Equiv Finset GpFruit.Rank.Tate
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear.Cube

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {m b d n : ℕ} {R : ℝ} {r : ℂ_[p]}

namespace Levels
variable (A : Levels p)

def Low (t : ℕ) (r : ℂ_[p]) (b d : ℕ) : Prop :=
  let V := coinvariants (A.delta t) (A.space t).proj
  Carries V V (A.space t).raw.op r b d

def High (t : ℕ) (R : ℝ) : Prop :=
  Shrink (A.delta (t+1)) (A.delta (t+1)) (A.delta t).ker (A.delta t).ker
    (A.space (t+1)).raw.op (A.space (t+2)).raw.op (1/R)

lemma high_even {s t : ℕ} (h : s = t+1) (ha : A.High t R) :
    Shrink (A.delta s) (A.delta s) (A.jump s t).ker (A.jump s t).ker
      (A.space s).raw.op (A.space (s+1)).raw.op (1/R) := by
  subst s
  rw [jump_succ]
  exact ha

lemma high_odd {s t : ℕ} (h : s = t+1+1) (ha : A.High t R) :
    Shrink (A.jump s (t+1)) (A.jump s (t+1)) (A.delta t).ker (A.delta t).ker
      (A.space (t+1)).raw.op (A.space s).raw.op (1/R) := by
  subst s
  rw [jump_succ]
  exact ha

lemma vacant {U V : Block p} (D : V.space →ₗ[ℂ_[p]] U.space)
    (Z : Submodule ℂ_[p] U.space) (hr : 0 < R)
    (hz : ∀ x : U.space, x = 0) : Shrink D D Z Z U.op V.op (1/R) := by
  refine ⟨by positivity,fun x => (hz _).trans (hz _).symm,?_,?_,?_⟩
  · exact fun x _ => (hz (U.op x)).symm ▸ Z.zero_mem
  · exact fun y => (hz (D y)).symm ▸ Z.zero_mem
  · intro x _
    exact ⟨0,by rw [hz x,map_zero,map_zero,sub_zero,norm_zero,mul_zero]⟩

def VacantAfter (m : ℕ) := ∀ t, m < t → ∀ x : (A.space t).space, x = 0

lemma all_odd (hr : 0 < R) (hz : A.VacantAfter m)
    (h : ∀ t, t+1 ≤ m → A.High t R) : (A.graded m).OddShrink R := by
  intro i
  by_cases hi : i = 0
  · subst i
    apply vacant (U := (A.space (oddDeg (prev m 0))).raw) (V := (A.space 0).raw) _ _ hr
    apply hz
    rw [prev_first,oddDeg,Fin.val_last]
    omega
  by_cases ht : oddDeg (prev m i) ≤ m
  · exact A.high_odd (t := evenDeg (prev m i)) (step_prev hi) (h _ ht)
  exact vacant (U := (A.space (oddDeg (prev m i))).raw) (V := (A.space (evenDeg i)).raw)
    _ _ hr (hz _ (lt_of_not_ge ht))

lemma all_even (hr : 0 < R) (hz : A.VacantAfter m)
    (h : ∀ t, t+1 ≤ m → A.High t R) : (A.graded m).EvenShrink 0 R := by
  intro i hi
  have he := step_prev hi
  by_cases ht : evenDeg i ≤ m
  · exact A.high_even he (h _ (he ▸ ht))
  exact vacant (U := (A.space (evenDeg i)).raw) (V := (A.space (oddDeg i)).raw)
    _ _ hr (hz _ (lt_of_not_ge ht))

def control_left (hr : 0 < ‖r‖^d) (hz : A.VacantAfter m)
    (l : A.Low 0 r b d) (h : ∀ t, t+1 ≤ m → A.High t (‖r‖^d)) :
    PeriodComplex.Controlled (A.graded m).folded r b d :=
  (A.graded m).controlled 0 hr l (A.all_odd hr hz h) (A.all_even hr hz h)

def start (m : ℕ) : Index m := (prev m).symm 0

lemma prev_start (m : ℕ) : prev m (start m) = 0 := (prev m).apply_symm_apply _

lemma first_ne (hm : 0 < m) : start m ≠ 0 := by
  intro h
  have he := prev_start m
  rw [h,prev_first] at he
  have hi := congrArg Fin.val he
  rw [Fin.val_last,Fin.val_zero] at hi
  exact hm.ne' hi

lemma start_degree (m : ℕ) : oddDeg (prev m (start m)) = 1 := by
  rw [prev_start,oddDeg,Fin.val_zero]

lemma shifted_odd (hr : 0 < R) (hz : A.VacantAfter m)
    (h0 : ∀ x : (A.space 0).space, x = 0)
    (h : ∀ t, 1 ≤ t → t+1 ≤ m → A.High t R) :
    (A.shifted m).OddShrink R := by
  intro i
  let j := prev m i
  by_cases hj : j = 0
  · have he : evenDeg j = 0 := by rw [hj,evenDeg,Fin.val_zero,Nat.mul_zero]
    have hs : ∀ x : (A.space (evenDeg j)).space, x = 0 := by rw [he]; exact h0
    exact vacant (U := (A.space (evenDeg j)).raw) (V := (A.space (oddDeg j)).raw) _ _ hr hs
  have he := step_prev hj
  by_cases ht : evenDeg j ≤ m
  · exact A.high_even he (h _ (by unfold oddDeg; omega) (he ▸ ht))
  exact vacant (U := (A.space (evenDeg j)).raw) (V := (A.space (oddDeg j)).raw)
    _ _ hr (hz _ (lt_of_not_ge ht))

lemma shifted_even (hr : 0 < R) (hz : A.VacantAfter m)
    (h : ∀ t, 1 ≤ t → t+1 ≤ m → A.High t R) :
    (A.shifted m).EvenShrink (start m) R := by
  intro i hi
  by_cases ht : oddDeg (prev m i) ≤ m
  · have h0 : i ≠ 0 := by
      intro he
      rw [he,prev_first,oddDeg,Fin.val_last] at ht
      omega
    have h1 : (prev m i).val ≠ 0 := by
      intro he
      exact hi ((prev m).injective ((Fin.ext he).trans (prev_start m).symm))
    exact A.high_odd (t := evenDeg (prev m i)) (step_prev h0)
      (h _ (by unfold evenDeg; omega) ht)
  exact vacant (U := (A.space (oddDeg (prev m i))).raw) (V := (A.space (evenDeg i)).raw)
    _ _ hr (hz _ (lt_of_not_ge ht))

lemma low_jump {s t : ℕ} (hs : s = t+1) (ht : t = 1) (h : A.Low 1 r b d) :
    let V := coinvariants (A.jump s t) (A.space t).proj
    Carries V V (A.space t).raw.op r b d := by
  subst s
  subst t
  rw [jump_succ]
  exact h

def control_right (hm : 0 < m) (hr : 0 < ‖r‖^d) (hz : A.VacantAfter m)
    (h0 : ∀ x : (A.space 0).space, x = 0)
    (l : A.Low 1 r b d) (h : ∀ t, 1 ≤ t → t+1 ≤ m → A.High t (‖r‖^d)) :
    PeriodComplex.Controlled (A.shifted m).folded r b d :=
  (A.shifted m).controlled (start m) hr
    (A.low_jump (step_prev (first_ne hm)) (start_degree m) l)
    (A.shifted_odd hr hz h0 h) (A.shifted_even hr hz h)

end Levels

def bottom (b : Bool) : ℕ := if b then 1 else 0

namespace Data
variable (C : Data p J X)

lemma cut_vacant (b : Bool) : (C.cutLevels b).VacantAfter (Fintype.card J) := by
  intro t ht x
  apply WeightedC0.ext
  rintro ⟨u,a⟩
  exact (ht.not_ge (u.val.2.property ▸ u.val.2.val.card_le_univ)).elim

lemma cut_zero (x : ((C.cutLevels true).space 0).space) : x = 0 := by
  apply WeightedC0.ext
  rintro ⟨⟨⟨j,I⟩,hj⟩,a⟩
  have h : j ∈ I.val := hj
  rw [card_eq_zero.mp I.property] at h
  exact (notMem_empty _ h).elim

def Low (side : Bool) (r : ℂ_[p]) (b d : ℕ) :=
  (C.cutLevels side).Low (bottom side) r b d

def High (side : Bool) (R : ℝ) :=
  ∀ t, bottom side ≤ t → t+1 ≤ Fintype.card J → (C.cutLevels side).High t R

structure Certificate (side : Bool) (r : ℂ_[p]) (b d : ℕ) : Prop where
  low : C.Low side r b d
  high : C.High side (‖r‖^d)

def left_control (hr : 0 < ‖r‖^d) (h : C.Certificate false r b d) :
    PeriodComplex.Controlled C.left.folded r b d :=
  (C.cutLevels false).control_left hr (C.cut_vacant false) h.low
    (fun t => h.high t (Nat.zero_le _))

def right_control (hm : 0 < Fintype.card J) (hr : 0 < ‖r‖^d)
    (h : C.Certificate true r b d) : PeriodComplex.Controlled C.right.folded r b d :=
  (C.cutLevels true).control_right hm hr (C.cut_vacant true) C.cut_zero h.low h.high

set_option maxHeartbeats 1200000 in
theorem charges (j : J) (hr : 0 < ‖r‖^d) (l : C.Certificate false r b d)
    (u : C.Certificate true r b d) {U V : Block p}
    (he : ∀ k, 1 ≤ k → U.trace k - V.trace k = C.alternating k) :
    RootBound U.op V.op (‖r‖^d) ((‖r‖^d)^b) ∧
    RootBound V.op U.op (‖r‖^d) ((‖r‖^d)^b) :=
  C.total.raw_charges j C.partition (C.left_control hr l)
    (C.right_control (Fintype.card_pos_iff.mpr ⟨j⟩) hr u)
    fun k hk => (he k hk).trans (C.trace_eq hk).symm

set_option maxHeartbeats 1200000 in
theorem model {k : ℕ} (j : J) (hm : Fintype.card J = m)
    (hr : ‖r‖ = (Real.sqrt p)^(n-m+3))
    (l : C.Certificate false r (Rank.endpoint n m k) d)
    (u : C.Certificate true r (Rank.endpoint n m k) d)
    {T : ℕ → ℤ} (he : ∀ k, 1 ≤ k → (T k : ℂ_[p]) = C.alternating k) :
    Spectrum.Model p ((Real.sqrt p ^ d)^(n-m+3))
      (((Real.sqrt p ^ d)^(n-m+3))^(2*m*(n-m+2)*Rank.columnBound n (m-1) k)) T := by
  have hR : 0 < ‖r‖^d := by
    rw [hr]
    exact zero_lt_one.trans_le (one_le_pow₀ (one_le_pow₀ (sqrt_base p)))
  have hpos : 0 < m := (Fintype.card_pos_iff.mpr ⟨j⟩).trans_eq hm
  exact C.total.ordered_model j C.partition hr (C.left_control hR l)
    (C.right_control (hm.symm ▸ hpos) hR u) fun k hk => (he k hk).trans (C.trace_eq hk).symm

end Data
end GpFruit.Nuclear.Cube
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPTransport
section
-- Adapted from DswStepPerturbedSawinSum/Transport by @xiao-qiu-qiu 10423e4295.


/- ThinOrderedLattice -/
section
open GammaDwork
open scoped Classical
noncomputable section
namespace GpFruit.Thin.Ordered

variable {p : ℕ} [Fact p.Prime] {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {I J : Type} {w : I → PosReal} {v : J → PosReal}

/-- A basis of the integral height truncation, indexed by its actual
low rows in the completed space. -/
structure LowBasis (τ : R →+* ℂ_[p]) (M : Type*) [AddCommGroup M] [Module R M]
    {I : Type} (w : I → PosReal) where
  rows : Finset I
  basis : Module.Basis rows R M
  unit : ∀ i ∈ rows, (w i).1 = 1

namespace LowBasis

variable {τ : R →+* ℂ_[p]} (A : LowBasis τ M w) (B : LowBasis τ N v)

/-- Only finite sums are used in extending the integral homotopy. -/
def point (x : M) : WeightedC0 p I w :=
  ∑ i : A.rows, τ (A.basis.repr x i) • WeightedC0.single i.val 1

theorem point_in (x : M) (i : A.rows) :
    A.point x i.val = τ (A.basis.repr x i) := by
  rw [point, WeightedC0.sum_apply, Finset.sum_eq_single i]
  · rw [WeightedC0.smul_apply, WeightedC0.single_apply_same, mul_one]
  · intro j _ hji
    have hn : i.val ≠ j.val := fun h => hji (Subtype.ext h.symm)
    rw [WeightedC0.smul_apply, WeightedC0.single_apply_ne hn, mul_zero]
  · simp

theorem point_out (x : M) {i : I} (hi : i ∉ A.rows) : A.point x i = 0 := by
  rw [point, WeightedC0.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hn : i ≠ j.val := by
    rintro rfl
    exact hi j.property
  rw [WeightedC0.smul_apply, WeightedC0.single_apply_ne hn, mul_zero]

theorem point_basis (i : A.rows) :
    A.point (A.basis i) = WeightedC0.single i.val 1 := by
  rw [point, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Finsupp.single_apply, Ne.symm hji]
  · simp

theorem point_norm (ht : ∀ c, ‖τ c‖ ≤ 1) (x : M) : ‖A.point x‖ ≤ 1 := by
  apply (WeightedC0.norm_le_iff zero_le_one).mpr
  intro i
  by_cases hi : i ∈ A.rows
  · rw [A.unit i hi, mul_one]
    change ‖A.point x (⟨i,hi⟩ : A.rows).val‖ ≤ 1
    rw [A.point_in]
    exact ht _
  · rw [A.point_out x hi, norm_zero, zero_mul]
    exact zero_le_one

theorem expansion (x : WeightedC0 p I w) :
    truncProj A.rows x = ∑ i : A.rows, x i.val • A.point (A.basis i) := by
  apply WeightedC0.ext
  intro i
  rw [truncProj_apply, WeightedC0.sum_apply]
  by_cases hi : i ∈ A.rows
  · rw [if_pos hi, Finset.sum_eq_single (⟨i,hi⟩ : A.rows)]
    · rw [WeightedC0.smul_apply, A.point_basis, WeightedC0.single_apply_same, mul_one]
    · intro j _ hji
      have hn : i ≠ j.val := fun h => hji (Subtype.ext h.symm)
      rw [WeightedC0.smul_apply, A.point_basis, WeightedC0.single_apply_ne hn, mul_zero]
    · simp
  · rw [if_neg hi]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [WeightedC0.smul_apply, A.point_out _ hi, mul_zero]).symm

theorem point_cut (x : M) : truncProj A.rows (A.point x) = A.point x := by
  apply WeightedC0.ext
  intro i
  by_cases hi : i ∈ A.rows
  · rw [truncProj_apply,if_pos hi]
  · rw [truncProj_apply,if_neg hi,A.point_out _ hi]

theorem on_cut {X : Type*} [AddCommGroup X] [Module ℂ_[p] X]
    (f : WeightedC0 p I w →ₗ[ℂ_[p]] X)
    (h : ∀ i, f (A.point (A.basis i)) = 0) (x : WeightedC0 p I w) :
    f (truncProj A.rows x) = 0 := by
  rw [A.expansion, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, h i, smul_zero]

/-- A basis test for agreement with an integral arrow. -/
theorem point_map (f : M →ₗ[R] N)
    (F : WeightedC0 p I w →ₗ[ℂ_[p]] WeightedC0 p J v)
    (h : ∀ i, F (A.point (A.basis i)) = B.point (f (A.basis i))) (x : M) :
    F (A.point x) = B.point (f x) := by
  have ha := A.expansion (A.point x)
  rw [A.point_cut] at ha
  rw [ha, map_sum]
  simp only [A.point_in, map_smul, h]
  apply WeightedC0.ext
  intro j
  rw [WeightedC0.sum_apply]
  by_cases hj : j ∈ B.rows
  · let k : B.rows := ⟨j,hj⟩
    change (∑ i : A.rows, (τ (A.basis.repr x i) • B.point (f (A.basis i))) k.val) =
      B.point (f x) k.val
    simp only [WeightedC0.smul_apply, B.point_in]
    conv_rhs => rw [← A.basis.sum_repr x]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul, map_mul]
  · rw [B.point_out _ hj]
    exact Finset.sum_eq_zero fun i _ => by
      rw [WeightedC0.smul_apply, B.point_out _ hj, mul_zero]

theorem point_add (x y : M) : A.point (x+y) = A.point x + A.point y := by
  simp only [point,map_add,Finsupp.add_apply,add_smul,Finset.sum_add_distrib]

theorem point_zero : A.point 0 = 0 := by simp [point]

def entries (f : M →ₗ[R] N) (i : I) : WeightedC0 p J v :=
  if hi : i ∈ A.rows then B.point (f (A.basis ⟨i,hi⟩)) else 0

variable (ht : ∀ c, ‖τ c‖ ≤ 1) (f : M →ₗ[R] N)

include ht in
theorem entries_norm (i : I) : ‖A.entries B f i‖ ≤ 1 * (w i).1 := by
  by_cases hi : i ∈ A.rows
  · rw [entries, dif_pos hi, A.unit i hi, mul_one]
    exact B.point_norm ht _
  · rw [entries, dif_neg hi, norm_zero, one_mul]
    exact (w i).2.le

def liftMap (ht : ∀ c, ‖τ c‖ ≤ 1) (f : M →ₗ[R] N) :
    WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v :=
  WeightedC0.mkCLM (A.entries B f) 1 zero_le_one (A.entries_norm B ht f)

theorem lift_bound : ‖A.liftMap B ht f‖ ≤ 1 :=
  WeightedC0.norm_mkCLM_le _ _ _ _

theorem lift_point (x : M) : A.liftMap B ht f (A.point x) = B.point (f x) := by
  refine A.point_map B f (A.liftMap B ht f).toLinearMap ?_ x
  intro i
  change A.liftMap B ht f (A.point (A.basis i)) = _
  rw [A.point_basis, liftMap, WeightedC0.mkCLM_single, one_smul, entries, dif_pos i.property]

theorem lift_norm (x : WeightedC0 p I w) : ‖A.liftMap B ht f x‖ ≤ ‖x‖ :=
  ((A.liftMap B ht f).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (A.lift_bound B ht f))

end LowBasis

end GpFruit.Thin.Ordered
end
end

/- ThinOrderedTransfer -/
section
open GammaDwork GpFruit.Nuclear
open scoped Classical
noncomputable section
namespace GpFruit.Thin.Ordered

variable {p : ℕ} [Fact p.Prime] {I J L : Type}
    {w : I → PosReal} {v : J → PosReal} {u : L → PosReal}

/-- At the incoming position it suffices to know that the differential
sends the finite cutoff into the finite cutoff. -/
structure LowContraction
    (D : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p I w)
    (E : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p L u)
    (s : Finset I) (t : Finset J) where
  up : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v
  down : WeightedC0 p L u →L[ℂ_[p]] WeightedC0 p I w
  up_norm : ∀ x, ‖up x‖ ≤ ‖x‖
  down_norm : ∀ x, ‖down x‖ ≤ ‖x‖
  hom : ∀ x, D (up (truncProj s x)) + down (E (truncProj s x)) = truncProj s x
  subcomplex : ∀ y, truncProj s (D (truncProj t y)) = D (truncProj t y)
  supports : ∀ x, truncProj t (up (truncProj s x)) = up (truncProj s x)

variable {D : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p I w}
    {E : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p L u} {s : Finset I} {t : Finset J}

section Extend

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {τ : R →+* ℂ_[p]} {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- A finite integral splitting, together with a calculation on each
low basis vector, gives the required bounded homotopy on the completion. -/
def SplitAt.complete (S : SplitAt f g) (ht : ∀ c, ‖τ c‖ ≤ 1)
    (A : LowBasis τ M v) (B : LowBasis τ N w) (C : LowBasis τ P u)
    (hd : ∀ i, D (A.point (A.basis i)) = B.point (f (A.basis i)))
    (he : ∀ i, E (B.point (B.basis i)) = C.point (g (B.basis i))) :
    LowContraction D E B.rows A.rows := by
  let k := B.liftMap A ht S.up
  let l := C.liftMap B ht S.down
  have hD (x : M) : D (A.point x) = B.point (f x) :=
    A.point_map B f D.toLinearMap hd x
  refine ⟨k,l,B.lift_norm A ht _,C.lift_norm B ht _,?_,?_,?_⟩
  · intro x
    rw [B.expansion, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul, ← smul_add]
    unfold k l
    rw [B.lift_point, hD, he i, C.lift_point, ← B.point_add, S.hom]
  · intro y
    rw [A.expansion, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, hD, B.point_cut]
  · intro x
    rw [B.expansion, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold k
    rw [map_smul, map_smul, B.lift_point, A.point_cut]

end Extend

namespace LowContraction

variable (S : LowContraction D E s t)

def lower : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w :=
  ContinuousLinearMap.id ℂ_[p] _ - D.comp S.up - S.down.comp E

def discarded : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p J v :=
  (ContinuousLinearMap.id ℂ_[p] _ - S.up.comp D).comp (truncProj t)

def upper : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p J v :=
  ContinuousLinearMap.id ℂ_[p] _ - S.up.comp D - S.discarded

theorem lower_eq (x : WeightedC0 p I w) :
    S.lower x = x - D (S.up x) - S.down (E x) := rfl

theorem upper_eq (y : WeightedC0 p J v) :
    S.upper y = y - S.up (D y) - S.discarded y := rfl

theorem lower_zero (x : WeightedC0 p I w) : S.lower (truncProj s x) = 0 := by
  rw [S.lower_eq, sub_sub, S.hom, sub_self]

theorem upper_zero (y : WeightedC0 p J v) : S.upper (truncProj t y) = 0 := by
  have h : truncProj t (truncProj t y) = truncProj t y := by
    apply WeightedC0.ext
    intro j
    by_cases hj : j ∈ t <;> simp [hj]
  rw [S.upper_eq, discarded, ContinuousLinearMap.comp_apply, h]
  exact sub_self _

theorem discard_cycle (hd : ∀ y, E (D y) = 0) (y : WeightedC0 p J v) :
    D (S.discarded y) = 0 := by
  have h := S.hom (D (truncProj t y))
  rw [S.subcomplex, hd, map_zero, add_zero] at h
  change D (truncProj t y - S.up (D (truncProj t y))) = 0
  rw [map_sub, h, sub_self]

theorem lower_norm (hd : ∀ y, ‖D y‖ ≤ ‖y‖) (he : ∀ x, ‖E x‖ ≤ ‖x‖)
    (x : WeightedC0 p I w) : ‖S.lower x‖ ≤ ‖x‖ :=
  contraction_of_formula S.lower (D.comp S.up).toLinearMap (S.down.comp E).toLinearMap
    S.lower_eq (fun y => (hd _).trans (S.up_norm y))
      (fun y => (S.down_norm _).trans (he y)) x

theorem upper_norm (hd : ∀ y, ‖D y‖ ≤ ‖y‖) (y : WeightedC0 p J v) :
    ‖S.upper y‖ ≤ ‖y‖ := by
  have hk (x : WeightedC0 p J v) : ‖S.up (D x)‖ ≤ ‖x‖ :=
    (S.up_norm _).trans (hd _)
  refine contraction_of_formula S.upper (S.up.comp D).toLinearMap S.discarded.toLinearMap
    S.upper_eq hk ?_ y
  intro x
  have hh : ‖truncProj t x‖ ≤ ‖x‖ :=
    ((truncProj t).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_truncProj_le_one t))
  change ‖truncProj t x - S.up (D (truncProj t x))‖ ≤ ‖x‖
  rw [sub_eq_add_neg]
  exact (WeightedC0.norm_add_le_max _ _).trans
    (max_le hh (by rw [norm_neg]; exact (hk _).trans hh))

variable {I' J' : Type} {w' : I' → PosReal} {v' : J' → PosReal}
    {D' : WeightedC0 p J' v' →ₗ[ℂ_[p]] WeightedC0 p I' w'}
    {Z : Submodule ℂ_[p] (WeightedC0 p I' w')}
    {T : WeightedC0 p I' w' →L[ℂ_[p]] WeightedC0 p I w}
    {F : WeightedC0 p J' v' →L[ℂ_[p]] WeightedC0 p J v}

/-- One step, before the character projector. The incoming map needs
no exactness assumption at its own source degree. -/
theorem transfer (hd : ∀ y, ‖D y‖ ≤ ‖y‖) (he : ∀ x, ‖E x‖ ≤ ‖x‖)
    (hz : ∀ y, E (D y) = 0)
    (hc : ∀ y, D (F y) = T (D' y)) (hy : ∀ x ∈ Z, E (T x) = 0)
    {ρ : ℝ} (hr : 0 < ρ)
    (ht : ∀ i ∉ s, rowSup T i * ρ ≤ 1)
    (hf : ∀ i ∉ t, rowSup F i * ρ ≤ 1) :
    Transfer D' D.toLinearMap Z E.toLinearMap.ker
      T (S.lower.comp T) F (S.upper.comp F) (1/ρ) := by
  refine transfer_of_retract S.lower S.upper S.up.toLinearMap
    (S.down.comp E).toLinearMap S.discarded.toLinearMap
    S.lower_eq S.upper_eq ?_ (S.discard_cycle hz) hz hc hy
    (weighted_retract T _ s (S.lower_norm hd he) S.lower_zero hr ht)
    (weighted_retract F _ t (S.upper_norm hd) S.upper_zero hr hf)
  intro x hx
  change E x = 0 at hx
  change S.down (E x) = 0
  rw [hx, map_zero]

end LowContraction
end GpFruit.Thin.Ordered
end
end

/- ThinOrderedLocal -/
section
noncomputable section
namespace GpFruit.Thin.Ordered

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Turn a surjective sum of the two homotopy terms into an identity.
The second use of the finite module lemma takes place on the image of
the outgoing differential, which need not be free in advance. -/
theorem split_of_surjective [Module.Finite R N] (D : M →ₗ[R] N) (E : N →ₗ[R] P)
    (K : N →ₗ[R] M) (L : P →ₗ[R] N) (hd : ∀ y, E (D y) = 0)
    (hs : Function.Surjective (D.comp K + L.comp E)) : Nonempty (SplitAt D E) := by
  let T := D.comp K + L.comp E
  let e := LinearEquiv.ofBijective T (OrzechProperty.bijective_of_surjective_endomorphism T hs)
  have hv (x : N) : E (L (E (e.symm x))) = E x := by
    have h : D (K (e.symm x)) + L (E (e.symm x)) = x := e.apply_symm_apply x
    simpa only [map_add,hd,zero_add] using congrArg E h
  let B := E.rangeRestrict.comp (L.comp (LinearMap.range E).subtype)
  have hB : Function.Surjective B := by
    intro z
    obtain ⟨x,hx⟩ := z.property
    exact ⟨E.rangeRestrict (e.symm x),Subtype.ext ((hv x).trans hx)⟩
  have hi := OrzechProperty.injective_of_surjective_endomorphism B hB
  have hu (x : N) : E (e.symm (L (E x))) = E x := by
    have h : B (E.rangeRestrict (e.symm (L (E x)))) = B (E.rangeRestrict x) :=
      Subtype.ext (hv (L (E x)))
    exact congrArg Subtype.val (hi h)
  let l := e.symm.toLinearMap.comp L
  let z : N →ₗ[R] N := LinearMap.id - l.comp E
  have hz (x : N) : E (e.symm (z x)) = 0 := by
    have h : B (E.rangeRestrict (e.symm (z x))) = B 0 := by
      rw [map_zero]
      apply Subtype.ext
      change E (L (E (e.symm (z x)))) = 0
      rw [hv]
      change E (x - e.symm (L (E x))) = 0
      rw [map_sub, hu, sub_self]
    exact congrArg Subtype.val (hi h)
  refine ⟨⟨K.comp (e.symm.toLinearMap.comp z), l, ?_⟩⟩
  intro x
  have h : D (K (e.symm (z x))) + L (E (e.symm (z x))) = z x := e.apply_symm_apply (z x)
  rw [hz, map_zero, add_zero] at h
  change D (K (e.symm (z x))) + l (E x) = x
  rw [h]
  exact sub_add_cancel _ _

section Residue

variable {k A B C : Type*} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] {φ : R →+* k}

theorem lift_arrow [Module.Free R N] (x : N →ₛₗ[φ] B) (y : M →ₛₗ[φ] A)
    (hy : Function.Surjective y) (f : B →ₗ[k] A) :
    ∃ F : N →ₗ[R] M, ∀ z, y (F z) = f (x z) := by
  let b := Module.Free.chooseBasis R N
  choose w hw using fun i => hy (f (x (b i)))
  let F := b.constr R w
  have he : y.comp F = f.comp x := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    unfold F
    rw [Module.Basis.constr_basis, hw]
  exact ⟨F, fun z => LinearMap.congr_fun he z⟩

/-- This lifting criterion works for the full valuation ring of the
completed algebraic closure. Only the middle reduction must detect the
Jacobson radical and only the middle module must be finite. -/
theorem split_of_residue [Module.Finite R N] [Module.Free R N] [Module.Free R P]
    (D : M →ₗ[R] N) (E : N →ₗ[R] P) (d : A →ₗ[k] B) (e : B →ₗ[k] C)
    (x : M →ₛₗ[φ] A) (y : N →ₛₗ[φ] B) (z : P →ₛₗ[φ] C)
    (hx : Function.Surjective x) (hy : Function.Surjective y)
    (hk : ∀ n, y n = 0 → n ∈ Ring.jacobson R • (⊤ : Submodule R N))
    (hd : ∀ m, y (D m) = d (x m)) (he : ∀ n, z (E n) = e (y n))
    (hz : ∀ m, E (D m) = 0) (ha : LinearMap.ker e ≤ LinearMap.range d) :
    Nonempty (SplitAt D E) := by
  obtain ⟨s⟩ := split_at d e ha
  obtain ⟨K,hK⟩ := lift_arrow y x hx s.up
  obtain ⟨L,hL⟩ := lift_arrow z y hy s.down
  apply split_of_surjective D E K L hz
  apply LinearMap.surjective_of_surjective_comp_mkQ _ (Ring.jacobson R) le_rfl
  intro t
  let J := Ring.jacobson R • (⊤ : Submodule R N)
  obtain ⟨n,rfl⟩ := J.mkQ_surjective t
  refine ⟨n,?_⟩
  change J.mkQ (D (K n) + L (E n)) = J.mkQ n
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  apply hk
  rw [map_sub,map_add,hd,hK,hL,he,s.hom,sub_self]

end Residue

namespace SplitAt

variable {D : M →ₗ[R] N} {E : N →ₗ[R] P}

theorem exact_cycle (S : SplitAt D E) (x : N) (hx : E x = 0) :
    ∃ y, D y = x := by
  refine ⟨S.up x,?_⟩
  simpa only [hx,map_zero,add_zero] using S.hom x

theorem range_projector (S : SplitAt D E) (h : ∀ y, E (D y) = 0) (x : N) :
    E (S.down (E x)) = E x := by
  simpa only [map_add,h,zero_add] using congrArg E (S.hom x)

theorem quotient_split (S : SplitAt D E) (h : ∀ y, E (D y) = 0) :
    ∃ u : (P ⧸ LinearMap.range E) →ₗ[R] P,
      ∀ x, (LinearMap.range E).mkQ (u x) = x := by
  let Q := LinearMap.range E
  let g : P →ₗ[R] P := LinearMap.id - E.comp S.down
  have hg : Q ≤ LinearMap.ker g := by
    rintro _ ⟨x,rfl⟩
    change E x - E (S.down (E x)) = 0
    rw [S.range_projector h, sub_self]
  refine ⟨Q.liftQ g hg,?_⟩
  intro x
  obtain ⟨z,rfl⟩ := Q.mkQ_surjective x
  change Q.mkQ (z - E (S.down z)) = Q.mkQ z
  have hz : Q.mkQ (E (S.down z)) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨_,rfl⟩
  rw [map_sub, hz, sub_zero]

end SplitAt

end GpFruit.Thin.Ordered
end

open GammaDwork Finset
open scoped Classical
noncomputable section
namespace GpFruit.Thin.Ordered.Slices

variable {I J L k : Type} [Field k]

def level [Fintype I] (w : I → ℕ) (h : ℕ) := univ.filter fun i => w i = h

def Below (w : I → ℕ) (h : ℕ) (x : I → k) : Prop := ∀ i, h ≤ w i → x i = 0

def Lower (w : I → ℕ) (v : J → ℕ) (A : Matrix J I k) : Prop :=
  ∀ j i, w i < v j → A j i = 0

variable [Fintype I] [Fintype J] [Fintype L]
    {w : I → ℕ} {v : J → ℕ} {u : L → ℕ} {A : Matrix J I k} {B : Matrix L J k}

/-- The matrix of the differential at a single height. -/
def block (w : I → ℕ) (v : J → ℕ) (A : Matrix J I k) (h : ℕ) :
    Matrix (level v h) (level w h) k :=
  A.submatrix Subtype.val Subtype.val

omit [Fintype J] in
lemma Lower.below (ha : Lower w v A) {h : ℕ} {x : I → k} (hx : Below w h x) :
    Below v h (A.mulVecLin x) := by
  intro j hj
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_apply_eq_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : h ≤ w i
  · rw [hx i hi,mul_zero]
  · rw [ha j i (by omega),zero_mul]

theorem Lower.at_level (ha : Lower w v A) {h : ℕ} {x : I → k}
    (hx : Below w (h+1) x) (j : level v h) :
    A.mulVecLin x j.val = (block w v A h).mulVecLin (fun i => x i.val) j := by
  have hj : v j.val = h := (mem_filter.mp j.property).2
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum,
    Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum]
  change (∑ i, A j.val i * x i) = ∑ i : level w h, A j.val i.val * x i.val
  rw [Finset.sum_coe_sort (level w h) (fun i => A j.val i * x i)]
  symm
  refine Finset.sum_subset (subset_univ _) ?_
  intro i _ hi
  have hne : w i ≠ h := by simpa only [level,mem_filter,mem_univ,true_and] using hi
  rcases hne.lt_or_gt with hl | hg
  · rw [ha _ _ (by omega),zero_mul]
  · rw [hx i hg,mul_zero]

def ExactLevels (w : I → ℕ) (v : J → ℕ) (u : L → ℕ)
    (A : Matrix J I k) (B : Matrix L J k) (H : ℕ) : Prop :=
  ∀ h ≤ H, LinearMap.ker (block v u B h).mulVecLin ≤
    LinearMap.range (block w v A h).mulVecLin

/-- Lift one leading residue cycle by a primitive supported in exactly
the same layer. Then subtract and pass to the next lower layer. -/
theorem ExactLevels.exact_at {H : ℕ} (h : ExactLevels w v u A B H)
    (ha : Lower w v A) (hb : Lower v u B)
    (hz : ∀ x, B.mulVecLin (A.mulVecLin x) = 0) (hv : ∀ j, v j ≤ H) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
  have recStep (n : ℕ) (hn : n ≤ H+1) (x : J → k) (hx : Below v n x)
      (hbdy : B.mulVecLin x = 0) : ∃ y, A.mulVecLin y = x := by
    induction n generalizing x with
    | zero =>
      refine ⟨0,?_⟩
      rw [map_zero]
      exact funext fun j => (hx j (Nat.zero_le _)).symm
    | succ n ih =>
      have hc : (fun i : level v n => x i.val) ∈ LinearMap.ker (block v u B n).mulVecLin := by
        apply LinearMap.mem_ker.mpr
        funext j
        rw [← hb.at_level hx, hbdy, Pi.zero_apply, Pi.zero_apply]
      obtain ⟨y,hy⟩ := h n (by omega) hc
      let z : I → k := fun i => if hi : i ∈ level w n then y ⟨i,hi⟩ else 0
      have hzt : Below w (n+1) z := by
        intro i hi
        have hm : i ∉ level w n := by simp [level,show w i ≠ n by omega]
        exact dite_eq_right hm
      have hzr : (fun i : level w n => z i.val) = y :=
        funext fun i => dite_eq_left i.property
      have hr : Below v n (x - A.mulVecLin z) := by
        intro j hj
        rw [Pi.sub_apply]
        by_cases he : v j = n
        · let l : level v n := ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩⟩
          have heq := ha.at_level hzt l
          rw [hzr,hy] at heq
          exact sub_eq_zero.mpr heq.symm
        · rw [hx j (by omega),ha.below hzt j (by omega),sub_zero]
      obtain ⟨q,hq⟩ := ih (by omega) _ hr (by rw [map_sub,hbdy,hz,sub_zero])
      exact ⟨q+z,by rw [map_add,hq,sub_add_cancel]⟩
  intro x hx
  exact recStep (H+1) le_rfl x (fun j hj => False.elim ((Nat.not_succ_le_self H)
    (hj.trans (hv j)))) (LinearMap.mem_ker.mp hx)

section Integral

variable {p : ℕ} [Fact p.Prime]

lemma red_radical (a : padicValSubring p) (ha : padicRed p a = 0) :
    a ∈ Ring.jacobson (padicValSubring p) := by
  rw [← Ideal.jacobson_bot,Ideal.mem_jacobson_iff]
  intro y
  have hlt : ‖(y : ℂ_[p]) * (a : ℂ_[p])‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) y.property).trans_lt
      ((padicRed_eq_zero_iff p a).mp ha)
  have hn : ‖(y : ℂ_[p]) * (a : ℂ_[p]) + 1‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hlt.ne),
      norm_one,max_eq_right hlt.le]
  let z : padicValSubring p :=
    ⟨((y : ℂ_[p]) * (a : ℂ_[p]) + 1)⁻¹, by rw [mem_padicValSubring,norm_inv,hn,inv_one]⟩
  have he : z * (y*a+1) = 1 := by
    apply Subtype.ext
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero))
  refine ⟨z,?_⟩
  rw [mul_add,mul_one,← mul_assoc] at he
  rw [he,sub_self]
  exact zero_mem _

def residue (p : ℕ) [Fact p.Prime] (I : Type) :
    (I → padicValSubring p) →ₛₗ[padicRed p] (I → PadicResidueField p) := by
  refine ⟨⟨fun x i => padicRed p (x i),?_⟩,?_⟩
  · intro x y
    exact funext fun i => map_add (padicRed p) (x i) (y i)
  · intro c x
    exact funext fun i => map_mul (padicRed p) c (x i)

lemma residue_onto (p : ℕ) [Fact p.Prime] (I : Type) :
    Function.Surjective (residue p I) := by
  intro x
  choose y hy using fun i => (Ideal.Quotient.mk_surjective (x i))
  exact ⟨y,funext hy⟩

lemma residue_ker (x : I → padicValSubring p) (hx : residue p I x = 0) :
    x ∈ Ring.jacobson (padicValSubring p) • (⊤ : Submodule (padicValSubring p)
      (I → padicValSubring p)) := by
  let b := Pi.basisFun (padicValSubring p) I
  rw [← b.sum_repr x]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem_smul (red_radical (x i) (congrFun hx i)) Submodule.mem_top

def red (A : Matrix J I (padicValSubring p)) : Matrix J I (PadicResidueField p) :=
  A.map (padicRed p)

omit [Fintype J] in
lemma residue_mul (A : Matrix J I (padicValSubring p)) (x : I → padicValSubring p) :
    residue p J (A.mulVecLin x) = (red A).mulVecLin (residue p I x) := by
  funext j
  change padicRed p (A.mulVecLin x j) = _
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_apply_eq_sum,Matrix.mulVecLin_apply,
    Matrix.mulVec_apply_eq_sum,map_sum]
  simp only [map_mul]
  rfl

theorem integral_split {H : ℕ} (D : Matrix J I (padicValSubring p))
    (E : Matrix L J (padicValSubring p))
    (h : ExactLevels w v u (red D) (red E) H)
    (ha : Lower w v (red D)) (hb : Lower v u (red E))
    (hz : ∀ x, E.mulVecLin (D.mulVecLin x) = 0) (hv : ∀ j, v j ≤ H) :
    Nonempty (SplitAt D.mulVecLin E.mulVecLin) := by
  have hz' (x : I → PadicResidueField p) : (red E).mulVecLin ((red D).mulVecLin x) = 0 := by
    obtain ⟨y,rfl⟩ := residue_onto p I x
    rw [← residue_mul,← residue_mul,hz,map_zero]
  exact split_of_residue D.mulVecLin E.mulVecLin (red D).mulVecLin (red E).mulVecLin
    (residue p I) (residue p J) (residue p L) (residue_onto _ _) (residue_onto _ _)
    residue_ker (residue_mul D) (residue_mul E) hz (h.exact_at ha hb hz' hv)

end Integral
end GpFruit.Thin.Ordered.Slices
end
end

/- ThinOrderedTate -/
section
open GammaDwork GpFruit.Rank GpFruit.Nuclear
open scoped Classical
noncomputable section
namespace GpFruit.Thin.Ordered.Slices

variable {p : ℕ} [Fact p.Prime] {I J L : Type}

/-- The low coordinates are the full initial segment, including the
last allowed height. -/
structure Cut (I : Type) (H : ℕ) where
  height : I → ℕ
  low : Finset I
  mem : ∀ i, i ∈ low ↔ height i ≤ H

namespace Cut

variable {H : ℕ} (A : Cut I H) (B : Cut J H) (C : Cut L H)

def weight (i : A.low) := A.height i.val

abbrev frame (p : ℕ) [Fact p.Prime] :
    LowBasis (padicValSubring p).subtype (A.low → padicValSubring p)
      (fun _ : I => PosReal.one) :=
  ⟨A.low,Pi.basisFun _ _,fun _ _ => rfl⟩

lemma coordinate (x : A.low → padicValSubring p) (i : A.low) :
    (A.frame p).point x i.val = (x i : ℂ_[p]) := by
  have he := (A.frame p).point_in x i
  rw [he]
  change (((Pi.basisFun (padicValSubring p) A.low).repr x i : padicValSubring p) :
    ℂ_[p]) = _
  rw [Pi.basisFun_repr]

lemma point_injective (p : ℕ) [Fact p.Prime] : Function.Injective (A.frame p).point := by
  intro x y hx
  funext i
  apply Subtype.ext
  exact (A.coordinate x i).symm.trans ((congrArg (fun z : Tate.Ball p I => z i.val) hx).trans
    (A.coordinate y i))

variable (D : Tate.Lattice p I →ₗ[padicValSubring p] Tate.Lattice p J)
    (E : Tate.Lattice p J →ₗ[padicValSubring p] Tate.Lattice p L)

def matrix : Matrix B.low A.low (padicValSubring p) :=
  fun j i => D (Finsupp.single i.val 1) j.val

lemma decreases (hd : Tate.Lower A.height B.height D) :
    Lower A.weight B.weight (red (A.matrix B D)) := by
  intro j i hij
  change padicRed p (D (Finsupp.single i.val 1) j.val) = 0
  rw [hd _ _ hij,map_zero]

lemma on_basis (hd : Tate.Lower A.height B.height D) (i : A.low) :
    Tate.extend D ((A.frame p).point ((A.frame p).basis i)) =
      (B.frame p).point ((A.matrix B D).mulVecLin ((A.frame p).basis i)) := by
  rw [(A.frame p).point_basis i]
  change Tate.extend D (Tate.basis p i.val) =
    (B.frame p).point ((A.matrix B D).mulVecLin (Pi.basisFun _ _ i))
  rw [Pi.basisFun_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  apply WeightedC0.ext
  intro j
  rw [Tate.extend_matrix]
  by_cases hj : j ∈ B.low
  · exact (B.coordinate (p := p) ((A.matrix B D).col i) ⟨j,hj⟩).symm
  have hi := (A.mem i.val).mp i.property
  have hlt : A.height i.val < B.height j :=
    hi.trans_lt (lt_of_not_ge (fun h => hj ((B.mem j).mpr h)))
  rw [hd _ _ hlt,(B.frame p).point_out _ (i := j) hj] <;> rfl

lemma on_point (hd : Tate.Lower A.height B.height D) (x : A.low → padicValSubring p) :
    Tate.extend D ((A.frame p).point x) =
      (B.frame p).point ((A.matrix B D).mulVecLin x) :=
  (A.frame p).point_map (B.frame p) _ (Tate.extend D).toLinearMap (A.on_basis B D hd) x

lemma square (hd : Tate.Lower A.height B.height D) (he : Tate.Lower B.height C.height E)
    (hz : E.comp D = 0) (x : A.low → padicValSubring p) :
    (B.matrix C E).mulVecLin ((A.matrix B D).mulVecLin x) = 0 := by
  apply C.point_injective p
  rw [← B.on_point C E he, ← A.on_point B D hd,
    ← ContinuousLinearMap.comp_apply, ← Tate.extend_comp, hz, Tate.extend_zero,
    zero_apply, LowBasis.point_zero]

def Symbols : Prop :=
  ExactLevels A.weight B.weight C.weight (red (A.matrix B D)) (red (B.matrix C E)) H

theorem contracted (hd : Tate.Lower A.height B.height D)
    (he : Tate.Lower B.height C.height E) (hz : E.comp D = 0)
    (hs : A.Symbols B C D E) :
    Nonempty (LowContraction (Tate.extend D) (Tate.extend E) B.low A.low) := by
  obtain ⟨S⟩ := integral_split (A.matrix B D) (B.matrix C E) hs
    (A.decreases B D hd) (B.decreases C E he) (A.square B C D E hd he hz)
    (fun j => (B.mem _).mp j.property)
  exact ⟨S.complete (τ := (padicValSubring p).subtype) (D := Tate.extend D) (E := Tate.extend E)
    (fun c => c.property) (A.frame p) (B.frame p) (C.frame p)
    (A.on_basis B D hd) (B.on_basis C E he)⟩

variable {ρ R : ℝ} {I' J' : Type}

lemma row_bound {T : Tate.Ball p I' →L[ℂ_[p]] Tate.Ball p I}
    (ht : Tate.Travel ρ A.height T) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hr : 0 < R) (hcost : ρ^(H+1) * R ≤ 1) (i : I) (hi : i ∉ A.low) :
    rowSup T i * R ≤ 1 := by
  have hh : H+1 ≤ A.height i := lt_of_not_ge fun h => hi ((A.mem i).mpr h)
  suffices rowSup T i ≤ ρ^(H+1) from
    (mul_le_mul_of_nonneg_right this hr.le).trans hcost
  apply (rowSup_le_iff (pow_nonneg hρ _)).mpr
  intro j
  change ‖T (Tate.basis p j) i‖ * (1 / 1 : ℝ) ≤ _
  rw [div_one,mul_one]
  exact (ht j i).trans (pow_le_pow_of_le_one hρ hρ' hh)

lemma bounded (x : Tate.Ball p I) : ‖Tate.extend D x‖ ≤ ‖x‖ :=
  ((Tate.extend D).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Tate.norm_extend D))

/-- Direct input to the positive spectral comparison. The two low
matrices and their reductions are computed from the ordered arrows. -/
theorem transfer (hd : Tate.Lower A.height B.height D)
    (he : Tate.Lower B.height C.height E) (hz : E.comp D = 0)
    (hs : A.Symbols B C D E)
    {D' : Tate.Ball p I' →ₗ[ℂ_[p]] Tate.Ball p J'}
    {Z : Submodule ℂ_[p] (Tate.Ball p J')}
    {T : Tate.Ball p J' →L[ℂ_[p]] Tate.Ball p J}
    {F : Tate.Ball p I' →L[ℂ_[p]] Tate.Ball p I}
    (hc : ∀ y, Tate.extend D (F y) = T (D' y))
    (hy : ∀ x ∈ Z, Tate.extend E (T x) = 0)
    (ht : Tate.Travel ρ B.height T) (hf : Tate.Travel ρ A.height F)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hr : 0 < R) (hcost : ρ^(H+1) * R ≤ 1) :
    ∃ U V, Transfer D' (Tate.extend D).toLinearMap Z (Tate.extend E).toLinearMap.ker
      T U F V (1/R) := by
  obtain ⟨S⟩ := A.contracted B C D E hd he hz hs
  have hsq (y : Tate.Ball p I) : Tate.extend E (Tate.extend D y) = 0 := by
    rw [← ContinuousLinearMap.comp_apply, ← Tate.extend_comp, hz, Tate.extend_zero,
      zero_apply]
  exact ⟨_,_,S.transfer (bounded D) (bounded E) hsq hc hy hr
    (B.row_bound ht hρ hρ' hr hcost) (A.row_bound hf hρ hρ' hr hcost)⟩

end Cut
end GpFruit.Thin.Ordered.Slices
end
end

/- NuclearCubeSteps -/
section
open GammaDwork Finset Equiv GpFruit.Rank.Tate
open GpFruit.Fiber.Koszul (parity)
open GpFruit.Digits (send send_mul mem_send)
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear.Cube

open Flat

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {t : ℕ} {side : Bool} {r : ℂ_[p]} {b d e : ℕ}

structure Transport (p : ℕ) [Fact p.Prime] (J : Type) (X : ℕ → Type) where
  π : Perm J
  T : ∀ t, Finset J → Op p X t

namespace Data
variable (C : Data p J X)

def action : Transport p J X := ⟨C.π,C.T⟩

def resting (D : ∀ t, J → Ball p (X (t+1)) →L[ℂ_[p]] Ball p (X t))
    (P : ∀ t, Op p X t) (hs : ∀ t i j x, D t i (D (t+1) j x) = D t j (D (t+1) i x))
    (hi : ∀ t x, P t (P t x) = P t x)
    (hc : ∀ t i x, P t (D t i x) = D t i (P (t+1) x)) : Data p J X :=
  ⟨1,D,fun _ _ => 0,P,fun _ _ _ => IsNuclear.zero,hs,by intros; simp,hi,
    by intros; simp,hc⟩

abbrev kernel (side : Bool) (t : ℕ) :=
  coinvariants (C.cutLower side t).toLinearMap (C.cutProj side t)

end Data

namespace Transport
variable (F G : Transport p J X)

abbrev whole (t : ℕ) : Ball p (Whole J X t) →L[ℂ_[p]] Ball p (Whole J X t) :=
  permute (facePerm F.π t) (fun I => F.T t I.val)

abbrev cut (side : Bool) (t : ℕ) :
    Ball p (Marked J X side t) →L[ℂ_[p]] Ball p (Marked J X side t) :=
  permute (slicePerm F.π side t) (fun u => F.T t u.val.2.val)

def comp : Transport p J X :=
  ⟨G.π * F.π,fun t I => (G.T t (send F.π I)).comp (F.T t I)⟩

def initial (p : ℕ) [Fact p.Prime] (J : Type) (X : ℕ → Type) : Transport p J X :=
  ⟨1,fun _ _ => 1⟩

omit [LinearOrder J] in
lemma move (I : Face J t) (x : Ball p (Whole J X t)) :
    get (facePerm F.π t I) (F.whole t x) = F.T t I.val (get I x) :=
  get_permute _ _ _ _

lemma move_cut (u : Slice J side t) (x : Ball p (Marked J X side t)) :
    get (slicePerm F.π side t u) (F.cut side t x) = F.T t u.val.2.val (get u x) :=
  get_permute _ _ _ _

omit [Fintype J] [LinearOrder J] in
lemma slice_mul (π τ : Perm J) (u : Slice J side t) :
    slicePerm (τ * π) side t u = slicePerm τ side t (slicePerm π side t u) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact Subtype.ext (send_mul π τ u.val.2.val)

omit [Fintype J] [LinearOrder J] in
lemma slice_one (u : Slice J side t) : slicePerm 1 side t u = u := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    ext j
    exact mem_send 1 u.val.2.val j

theorem cut_comp (side : Bool) (t : ℕ) :
    (F.comp G).cut side t = (G.cut side t).comp (F.cut side t) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Flat.ext
  intro u
  obtain ⟨u,rfl⟩ := (slicePerm (F.comp G).π side t).surjective u
  rw [move_cut,ContinuousLinearMap.comp_apply]
  change G.T t (send F.π u.val.2.val) (F.T t u.val.2.val (get u x)) =
    get (slicePerm (G.π * F.π) side t u) (G.cut side t (F.cut side t x))
  rw [slice_mul,G.move_cut,F.move_cut]
  rfl

lemma cut_initial (side : Bool) (t : ℕ) : (initial p J X).cut side t = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Flat.ext
  intro u
  have h := (initial p J X).move_cut u x
  change get (slicePerm 1 side t u) ((initial p J X).cut side t x) = get u x at h
  rwa [slice_one] at h

def run (f : ℕ → Transport p J X) : ℕ → Transport p J X
  | 0 => initial p J X
  | n+1 => (run f n).comp (f n)

omit [Fintype J] [LinearOrder J] in
lemma run_succ (f : ℕ → Transport p J X) (n : ℕ) :
    run f (n+1) = (run f n).comp (f n) := rfl

structure Chain (F : Transport p J X) (C E : Data p J X) : Prop where
  edge : ∀ t (I : Finset J), I.card = t → ∀ i ∉ I, ∀ x,
    F.T t I (parity ℂ_[p] i I • C.D t i x) =
      parity ℂ_[p] (F.π i) (send F.π I) • E.D t (F.π i) (F.T (t+1) (insert i I) x)
  project : ∀ t (I : Finset J), I.card = t → ∀ x, E.proj t (F.T t I x) = F.T t I (C.proj t x)

variable {F G} {C E H : Data p J X}

theorem Chain.full (h : F.Chain C E) (t : ℕ) (x : Ball p (Whole J X (t+1))) :
    E.lower t (F.whole (t+1) x) = F.whole t (C.lower t x) := by
  apply Flat.ext
  intro M
  obtain ⟨I,rfl⟩ := (facePerm F.π t).surjective M
  rw [F.move,E.lower_apply,C.lower_apply,map_sum,← Equiv.sum_comp F.π]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I.val
  · have hi' : F.π i ∈ (facePerm F.π t I).val := (mem_send _ _ _).mpr hi
    rw [E.edge_in _ _ hi',C.edge_in _ _ hi,map_zero]
  have hi' : F.π i ∉ (facePerm F.π t I).val := (mem_send _ _ _).not.mpr hi
  rw [E.edge_out _ _ hi',C.edge_out _ _ hi,face_insert _ _ _ hi,F.move,
    h.edge t I.val I.property i hi,face_val,above_val]

lemma spread_move (F : Transport p J X) (x : Ball p (Marked J X side t)) (j : J) :
    spread side (F.π j) (F.cut side t x) = F.whole t (spread side j x) := by
  apply Flat.ext
  intro I
  obtain ⟨I,rfl⟩ := (facePerm F.π t).surjective I
  rw [F.move]
  by_cases hi : matchesSide side j I
  · rw [spread_on ((matches_move F.π side j I).mpr hi),spread_on hi]
    exact F.move_cut ⟨(j,I),hi⟩ x
  rw [spread_off ((matches_move F.π side j I).not.mpr hi),spread_off hi,map_zero]

theorem Chain.lower (h : F.Chain C E) (side : Bool) (t : ℕ)
    (x : Ball p (Marked J X side (t+1))) :
    E.cutLower side t (F.cut side (t+1) x) = F.cut side t (C.cutLower side t x) := by
  apply Flat.ext
  intro u
  obtain ⟨u,rfl⟩ := (slicePerm F.π side t).surjective u
  rw [F.move_cut,E.cutLower_apply,C.cutLower_apply]
  change get (facePerm F.π t u.val.2)
    (E.lower t (spread side (F.π u.val.1) (F.cut side (t+1) x))) = _
  rw [F.spread_move,h.full,F.move]

theorem Chain.projection (h : F.Chain C E) (side : Bool) (t : ℕ)
    (x : Ball p (Marked J X side t)) :
    E.cutProj side t (F.cut side t x) = F.cut side t (C.cutProj side t x) := by
  apply Flat.ext
  intro u
  obtain ⟨u,rfl⟩ := (slicePerm F.π side t).surjective u
  rw [E.cut_project,F.move_cut,F.move_cut,C.cut_project,h.project _ _ u.val.2.property]

theorem Chain.relations (h : F.Chain C E) (side : Bool) (t : ℕ) :
    C.kernel side t ≤ (E.kernel side t).comap (F.cut side t).toLinearMap :=
  carries_coinvariants _ _ _ _ (fun x => ⟨_,(h.lower side t x).symm⟩) (h.projection side t)

def Low (F : Transport p J X) (C E : Data p J X) (side : Bool) (r : ℂ_[p]) (b d : ℕ) :=
  Carries (C.kernel side (bottom side)) (E.kernel side (bottom side))
    (F.cut side (bottom side)) r b d

def High (F : Transport p J X) (C E : Data p J X) (side : Bool) (t : ℕ) (R : ℝ) :=
  Shrink (C.cutLower side (t+1)).toLinearMap (E.cutLower side (t+1)).toLinearMap
    (C.cutLower side t).toLinearMap.ker (E.cutLower side t).toLinearMap.ker
    (F.cut side (t+1)) (F.cut side (t+2)) (1/R)

structure Paid (F : Transport p J X) (C E : Data p J X) (side : Bool)
    (r : ℂ_[p]) (b d : ℕ) : Prop where
  low : F.Low C E side r b d
  high : ∀ t, bottom side ≤ t → t+1 ≤ Fintype.card J → F.High C E side t (‖r‖^d)

theorem Paid.comp (f : F.Paid C E side r b d) (g : G.Paid E H side r b e) :
    (F.comp G).Paid C H side r b (d+e) where
  low := by
    unfold Low
    rw [cut_comp]
    exact g.low.comp f.low
  high t ht h := by
    unfold High
    have he : 1/‖r‖^(d+e) = 1/‖r‖^e * (1/‖r‖^d) := by
      rw [pow_add,one_div,one_div,one_div,mul_inv,mul_comm]
    rw [cut_comp,cut_comp,he]
    exact (g.high t ht h).comp (f.high t ht h)

theorem initial_paid (C : Data p J X) (side : Bool) (r : ℂ_[p]) (b : ℕ) :
    (initial p J X).Paid C C side r b 0 where
  low := by
    unfold Low
    rw [cut_initial]
    exact Carries.start _ _ _
  high t _ _ := by
    unfold High
    rw [cut_initial,cut_initial,pow_zero,div_one]
    refine ⟨zero_le_one,fun _ => rfl,fun _ hx => hx,C.cut_square side t,?_⟩
    exact fun x _ => ⟨0,by rw [one_apply_eq_self,map_zero,sub_zero,one_mul]⟩

theorem run_paid (f : ℕ → Transport p J X) (c : ℕ → Data p J X)
    (h : ∀ i < d, (f i).Paid (c i) (c (i+1)) side r b 1) :
    (run f d).Paid (c 0) (c d) side r b d := by
  induction d with
  | zero => exact initial_paid _ _ _ _
  | succ d ih =>
    exact (ih fun i hi => h i (by omega)).comp (h d (Nat.lt_succ_self _))

theorem Chain.low (hc : F.Chain C E)
    {s : Finset (Marked J X side (bottom side))}
    (h : RowCut (F.cut side (bottom side)) s ‖r‖) (hr : 1 ≤ ‖r‖)
    (W : Submodule ℂ_[p] (Ball p (Marked J X side (bottom side)) ⧸ E.kernel side (bottom side)))
    (hw : Within W b) (hl : ∀ x, (E.kernel side (bottom side)).mkQ (truncProj s x) ∈ W) :
    F.Low C E side r b 1 :=
  h.carries hr (hc.relations side _) W hw hl

theorem Chain.high (hc : F.Chain C E)
    {s : Finset (Marked J X side (t+1))} {u : Finset (Marked J X side (t+2))}
    (S : Thin.Ordered.LowContraction (E.cutLower side (t+1)) (E.cutLower side t) s u)
    (hd : ∀ y, ‖E.cutLower side (t+1) y‖ ≤ ‖y‖)
    (he : ∀ x, ‖E.cutLower side t x‖ ≤ ‖x‖)
    {R : ℝ} (hr : 0 < R) (ht : ∀ j ∉ s, rowSup (F.cut side (t+1)) j * R ≤ 1) :
    F.High C E side t R := by
  have hy (x : Ball p (Marked J X side (t+1))) (hx : C.cutLower side t x = 0) :
      E.cutLower side t (F.cut side (t+1) x) = 0 := by
    rw [hc.lower,hx,map_zero]
  refine ⟨by positivity,hc.lower side (t+1),hy,E.cut_square side t,?_⟩
  intro x hx
  have h := weighted_retract _ S.lower s (S.lower_norm hd he) S.lower_zero hr ht
  have h' := ((S.lower.comp (F.cut side (t+1))).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [ContinuousLinearMap.comp_apply,S.lower_eq,hy x hx,map_zero,sub_zero] at h'
  exact ⟨S.up (F.cut side (t+1) x),h'⟩

theorem paid (hl : F.Low C E side r b 1)
    (hh : ∀ t, bottom side ≤ t → t+1 ≤ Fintype.card J → F.High C E side t ‖r‖) :
    F.Paid C E side r b 1 :=
  ⟨hl,by rw [pow_one]; exact hh⟩

theorem cut_ext (hπ : F.π = G.π)
    (ht : ∀ t (I : Finset J), I.card = t → F.T t I = G.T t I)
    (side : Bool) (t : ℕ) : F.cut side t = G.cut side t := by
  have he : (fun u : Slice J side t => F.T t u.val.2.val) =
      fun u => G.T t u.val.2.val := funext fun u => ht t _ u.val.2.property
  unfold cut
  rw [hπ,he]

theorem close (C : Data p J X) (h : F.Paid C C side r b d)
    (hπ : F.π = C.π)
    (ht : ∀ t (I : Finset J), I.card = t → F.T t I = C.T t I) :
    C.Certificate side r b d := by
  have he : ∀ t, F.cut side t = C.cutOp side t :=
    cut_ext (G := C.action) hπ ht side
  constructor
  · have hl := h.low
    unfold Low at hl
    rw [he] at hl
    exact hl
  · intro t ht' hm
    have hh := h.high t ht' hm
    unfold High at hh
    rw [he,he] at hh
    exact hh

theorem certificate (C : Data p J X) (f : ℕ → Transport p J X) (c : ℕ → Data p J X)
    (h₀ : c 0 = C) (hd : c d = C)
    (h : ∀ i < d, (f i).Paid (c i) (c (i+1)) side r b 1)
    (hπ : (run f d).π = C.π)
    (ht : ∀ t (I : Finset J), I.card = t → (run f d).T t I = C.T t I) :
    C.Certificate side r b d := by
  have he := run_paid f c h
  rw [h₀,hd] at he
  exact close C he hπ ht

end Transport

section Decay

variable {I A : Type} [Fintype I] {h : A → ℕ} {ρ : ℝ}

omit [Fintype I] in
lemma Flat.basis_pair (i : I) (a : A) :
    put i (basis p a) = basis p (i,a) := Raw.along_basis p (Prod.mk i) a

theorem Flat.travel (π : Perm I) (T : I → Ball p A →L[ℂ_[p]] Ball p A)
    (hρ : 0 ≤ ρ) (ht : ∀ i, Travel ρ h (T i)) :
    Travel ρ (fun z : I × A => h z.2) (permute π T) := by
  rintro ⟨i,a⟩ ⟨j,u⟩
  rw [← Flat.basis_pair i a,permute_put]
  change ‖get j (put (π i) (T i (basis p a))) u‖ ≤ ρ ^ h u
  by_cases he : j = π i
  · subst j
    rw [get_put]
    exact ht i a u
  rw [get_other he,WeightedC0.zero_apply,norm_zero]
  exact pow_nonneg hρ _

def marks (I : Type) [Fintype I] (s : Finset A) := (univ : Finset I) ×ˢ s

theorem Flat.travel_rows {T : Ball p (I × A) →L[ℂ_[p]] Ball p (I × A)}
    (ht : Travel (Raw.Canonical.rate p) (fun z : I × A => h z.2) T)
    {n : ℕ} (s : Finset A) (hs : 8 ≤ n) (hl : ∀ a ∉ s, n+2 ≤ h a)
    (hn : IsNuclear T) :
    RowCut T (marks I s) ((Real.sqrt p)^(n+3)) := by
  have hρ := (Raw.Canonical.rate_pos p).le
  have hu := (Raw.Canonical.rate_lt_one p).le
  apply cut_of_rows _ hs hn
  · intro j i
    exact (ht i j).trans (pow_le_one₀ hρ hu)
  · rintro ⟨j,a⟩ hj i
    have ha : a ∉ s := fun h => hj (mem_product.mpr ⟨mem_univ _,h⟩)
    exact (ht i (j,a)).trans (pow_le_pow_of_le_one hρ hu (hl a ha))

end Decay

namespace Transport
variable {F : Transport p J X} {C E : Data p J X}
    {h : X t → ℕ} {n m k : ℕ}

theorem travel (F : Transport p J X) (side : Bool) (t : ℕ) {w : X t → ℕ}
    (ht : ∀ I : Finset J, I.card = t → Travel (Raw.Canonical.rate p) w (F.T t I)) :
    Travel (Raw.Canonical.rate p) (fun z : Marked J X side t => w z.2) (F.cut side t) :=
  Flat.travel _ _ (Raw.Canonical.rate_pos p).le fun u => ht _ u.val.2.property

theorem rows (F : Transport p J X) (side : Bool) (t : ℕ) {w : X t → ℕ}
    (ht : ∀ I : Finset J, I.card = t → Travel (Raw.Canonical.rate p) w (F.T t I))
    (hn : ∀ I : Finset J, I.card = t → IsNuclear (F.T t I))
    (s : Finset (X t)) (hs : 8 ≤ n) (hl : ∀ a ∉ s, n+2 ≤ w a) :
    RowCut (F.cut side t) (marks (Slice J side t) s) ((Real.sqrt p)^(n+3)) :=
  Flat.travel_rows (F.travel side t ht) s hs hl
    (Flat.nuclear _ _ fun u => hn _ u.val.2.property)

set_option maxHeartbeats 650000 in
theorem Chain.low_columns (hc : F.Chain C E) (hm : J ≃ Fin m)
    (hr : ‖r‖ = (Real.sqrt p)^(n-m+3))
    {w : X (bottom side) → ℕ} (s : Finset (X (bottom side)))
    (hR : RowCut (F.cut side (bottom side)) (marks (Slice J side (bottom side)) s)
      ((Real.sqrt p)^(n-m+3)))
    (hs : ∀ a ∈ s, w a < n-m+2)
    (hb : let U := columnSpan (E.kernel side (bottom side)) (marks (Slice J side (bottom side)) s)
            (fun z => hm z.1.val.1) (fun z => w z.2)
          ∀ i h, h ≤ n-m+1 → LayerCost (U i h) (U i (h+1)) (Rank.columnBound n (m-1) k)) :
    F.Low C E side r (Rank.endpoint n m k) 1 := by
  rw [← hr] at hR
  have h1 : 1 ≤ ‖r‖ := by rw [hr]; exact one_le_pow₀ (sqrt_base p)
  have hh (z : Marked J X side (bottom side)) (hz : z ∈ marks (Slice J side (bottom side)) s) :
      w z.2 < n-m+2 := hs _ (mem_product.mp hz).2
  exact RowCut.graded (n := n) (m := m) (t := k) (U := C.kernel side (bottom side))
    (V := E.kernel side (bottom side)) (tag := fun z => hm z.1.val.1)
    (height := fun z => w z.2) hR h1 (hc.relations side _) hh hb

end Transport


namespace Transport

variable {C E H : Data p J X} {F G : Transport p J X}

lemma Chain.comp (f : F.Chain C E) (g : G.Chain E H) : (F.comp G).Chain C H where
  edge t I ht i hi x := by
    have h₁ : (send F.π I).card = t := (Digits.send_card _ _).trans ht
    have h₂ : F.π i ∉ send F.π I := (mem_send _ _ _).not.mpr hi
    have h₃ : send F.π (insert i I) = insert (F.π i) (send F.π I) := by
      rw [send,map_insert]
      rfl
    simp only [Transport.comp,ContinuousLinearMap.comp_apply,f.edge t I ht i hi,
      g.edge t _ h₁ _ h₂,send_mul,Perm.mul_apply,h₃]
  project t I ht x := by
    change H.proj t (G.T t (send F.π I) (F.T t I x)) = _
    rw [g.project _ _ ((Digits.send_card _ _).trans ht),f.project t I ht]
    rfl

lemma initial_chain (C : Data p J X) : (initial p J X).Chain C C where
  edge t I _ i _ x := by
    have he : send (1 : Perm J) I = I := by
      ext j
      exact mem_send 1 I j
    change parity ℂ_[p] i I • C.D t i x = parity ℂ_[p] i (send 1 I) • C.D t i x
    rw [he]
  project _ _ _ _ := rfl

theorem run_chain (f : ℕ → Transport p J X) (c : ℕ → Data p J X)
    (h : ∀ i < d, (f i).Chain (c i) (c (i+1))) :
    (run f d).Chain (c 0) (c d) := by
  induction d with
  | zero => exact initial_chain _
  | succ d ih =>
    exact (ih fun i hi => h i (by omega)).comp (h d (Nat.lt_succ_self _))

def NuclearAt (F : Transport p J X) := ∀ t (I : Finset J), I.card = t → IsNuclear (F.T t I)

omit [Fintype J] [LinearOrder J] in
theorem NuclearAt.finish (hn : G.NuclearAt) (F : Transport p J X) : (F.comp G).NuclearAt :=
  fun t _ hi => (hn t _ ((Digits.send_card _ _).trans hi)).comp_right _

omit [Fintype J] [LinearOrder J] in
lemma run_nuclear (f : ℕ → Transport p J X) (hd : 0 < d) (h : (f (d-1)).NuclearAt) :
    (run f d).NuclearAt := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact h.finish (run f u)

def Chain.closeData (h : F.Chain C C) (hn : F.NuclearAt) : Data p J X :=
  ⟨F.π,C.D,F.T,C.proj,hn,C.square,h.edge,C.idem,h.project,C.proj_d⟩

lemma Paid.to_certificate (h : F.Paid C C side r b d) (hc : F.Chain C C) (hn : F.NuclearAt) :
    (hc.closeData hn).Certificate side r b d :=
  ⟨h.low,h.high⟩

def runData (f : ℕ → Transport p J X) (c : ℕ → Data p J X) (hd : 0 < d)
    (hend : c d = c 0) (hc : ∀ i < d, (f i).Chain (c i) (c (i+1)))
    (hn : (f (d-1)).NuclearAt) : Data p J X :=
  (show (run f d).Chain (c 0) (c 0) by
    have h := run_chain f c hc
    rw [hend] at h
    exact h).closeData (run_nuclear f hd hn)

theorem runData_cert (f : ℕ → Transport p J X) (c : ℕ → Data p J X) (hd : 0 < d)
    (hend : c d = c 0) (hc : ∀ i < d, (f i).Chain (c i) (c (i+1)))
    (hn : (f (d-1)).NuclearAt)
    (h : ∀ i < d, (f i).Paid (c i) (c (i+1)) side r b 1) :
    (runData f c hd hend hc hn).Certificate side r b d := by
  have h' := run_paid f c h
  rw [hend] at h'
  exact ⟨h'.low,h'.high⟩

end Transport


namespace Transport

variable (f : ℕ → Transport p J X)

omit [Fintype J] [LinearOrder J] in
lemma run_perm {n : ℕ} (h : ∀ i < n, (f i).π = 1) : (run f n).π = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n).π * (run f n).π = 1
    rw [h n (Nat.lt_succ_self _),one_mul]
    exact ih fun i hi => h i (by omega)

omit [Fintype J] [LinearOrder J] in
lemma last_perm {n : ℕ} (h : ∀ i < n, (f i).π = 1) : (run f (n+1)).π = (f n).π := by
  change (f n).π * (run f n).π = (f n).π
  rw [run_perm f h,mul_one]

omit [Fintype J] [LinearOrder J] in
lemma word {n : ℕ} (h : ∀ i < n, (f i).π = 1) (t : ℕ) (I : Finset J) :
    (run f (n+1)).T t I = Word.compose (fun i => (f i).T t I) (n+1) := by
  have he : send (1 : Perm J) I = I := by
    ext j
    exact mem_send 1 I j
  induction n with
  | zero =>
    change ((f 0).T t (send 1 I)).comp 1 = _
    rw [he]
    rfl
  | succ n ih =>
    change ((f (n+1)).T t (send (run f (n+1)).π I)).comp ((run f (n+1)).T t I) = _
    rw [run_perm f h,he,ih (fun i hi => h i (by omega))]
    rfl

theorem word_certificate (C : Data p J X) (c : ℕ → Data p J X)
    (h₀ : c 0 = C) (hd : c (d+1) = C)
    (h : ∀ i < d+1, (f i).Paid (c i) (c (i+1)) side r b 1)
    (hi : ∀ i < d, (f i).π = 1) (hπ : (f d).π = C.π)
    (ht : ∀ t (I : Finset J), I.card = t →
      Word.compose (fun i => (f i).T t I) (d+1) = C.T t I) :
    C.Certificate side r b (d+1) :=
  certificate C f c h₀ hd h ((last_perm f hi).trans hπ)
    fun t I hI => (word f hi t I).trans (ht t I hI)

end Transport

end GpFruit.Nuclear.Cube
end
end

/- NuclearCubeSymbols -/
section
open GammaDwork Finset Equiv GpFruit.Rank
open GpFruit.Rank.Tate (Ball Lattice Lower Travel basis)
open GpFruit.Thin.Ordered.Slices (Cut)
open GpFruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear.Cube

open Flat

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {t n m k : ℕ} {side : Bool} {r : ℂ_[p]}

section IntegralMatrix

variable {I K : Type}

structure Bounded (a : I → ℕ) (b : K → ℕ)
    (F : Ball p I →L[ℂ_[p]] Ball p K) : Prop where
  norm : ∀ i j, ‖F (basis p i) j‖ ≤ 1
  lower : ∀ i j, a i < b j → F (basis p i) j = 0

namespace Bounded
variable {a : I → ℕ} {b : K → ℕ} {F : Ball p I →L[ℂ_[p]] Ball p K}

theorem from_lower {L : Lattice p I →ₗ[padicValSubring p] Lattice p K}
    (h : Lower a b L) : Bounded a b (Tate.extend L) where
  norm i j := by
    rw [Tate.extend_matrix]
    exact (L (Finsupp.single i 1) j).property
  lower i j hij := by rw [Tate.extend_matrix,h i j hij]; rfl

variable (hf : ∀ h, {j | b j ≤ h}.Finite) (h : Bounded a b F)

def column (i : I) : Lattice p K :=
  Finsupp.onFinset (hf (a i)).toFinset (fun j => ⟨F (basis p i) j,h.norm i j⟩) (by
    intro j hj
    apply (hf (a i)).mem_toFinset.mpr
    exact le_of_not_gt fun hl => hj (Subtype.ext (h.lower i j hl)))

def integral : Lattice p I →ₗ[padicValSubring p] Lattice p K :=
  Finsupp.linearCombination _ (column hf h)

lemma entry (i : I) (j : K) :
    (integral hf h (Finsupp.single i 1) j : ℂ_[p]) = F (basis p i) j := by
  rw [integral,Finsupp.linearCombination_single,one_smul]
  rfl

lemma integral_lower : Lower a b (integral hf h) := by
  intro i j hij
  exact Subtype.ext ((entry hf h i j).trans (h.lower i j hij))

lemma recover : Tate.extend (integral hf h) = F := by
  apply ext_single
  intro i
  apply WeightedC0.ext
  intro j
  change Tate.extend (integral hf h) (basis p i) j = F (basis p i) j
  rw [Tate.extend_matrix,entry]

end Bounded

theorem extend_faithful (L : Lattice p I →ₗ[padicValSubring p] Lattice p K)
    (h : Tate.extend L = 0) : L = 0 := by
  apply Tate.linear_test
  intro i
  ext j
  change (L (Finsupp.single i 1) j : ℂ_[p]) = 0
  rw [← Tate.extend_matrix,h,zero_apply,WeightedC0.zero_apply]

end IntegralMatrix

structure Heights (X : ℕ → Type) where
  h : ∀ t, X t → ℕ
  finite : ∀ t h', {j | h t j ≤ h'}.Finite

namespace Heights

variable (w : Heights X)

def onMark (t : ℕ) (z : Marked J X side t) := w.h t z.2

omit [LinearOrder J] in
theorem onMark_finite (side : Bool) (t H : ℕ) :
    {z : Marked J X side t | w.onMark t z ≤ H}.Finite := by
  exact (Set.finite_univ.prod (w.finite t H)).subset fun z hz => ⟨Set.mem_univ _,hz⟩

def initial (J : Type) [Fintype J] [LinearOrder J] (side : Bool) (t H : ℕ) :
    Cut (Marked J X side t) H where
  height := w.onMark t
  low := marks (Slice J side t) (w.finite t H).toFinset
  mem z := by simp only [marks,mem_product,mem_univ,true_and,Set.Finite.mem_toFinset]; rfl

end Heights

section Coefficients

omit [Fintype J] in
lemma parity_unit (p : ℕ) [Fact p.Prime] (i : J) (I : Finset J) :
    ‖parity ℂ_[p] i I‖ = 1 := by rw [parity,norm_pow,norm_neg,norm_one,one_pow]

omit [Fintype J] in
lemma sum_unit (s : Finset J) (f : J → ℂ_[p]) (h : ∀ i, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,norm_zero]; exact zero_le_one
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i) ih)

lemma spread_put (u : Slice J side t) (x : Ball p (X t)) (j : J) (I : Face J t) :
    get I (spread side j (put u x)) = if j = u.val.1 ∧ I = u.val.2 then x else 0 := by
  by_cases h : matchesSide side j I
  · rw [spread_on h]
    split
    · rename_i he
      have he' : (⟨(j,I),h⟩ : Slice J side t) = u := Subtype.ext (Prod.ext he.1 he.2)
      rw [he',get_put]
    · rename_i he
      exact get_other (fun e => he ⟨congrArg (fun z => z.val.1) e,congrArg (fun z => z.val.2) e⟩) _
  rw [spread_off h]
  split
  · rename_i he
    exact (h (by rw [he.1,he.2]; exact u.property)).elim
  · rfl

lemma face_point (u : Slice J side t) (a : X t) (j : J) (I : Face J t) :
    get I (spread side j (basis p (u,a))) =
      if j = u.val.1 ∧ I = u.val.2 then basis p a else 0 := by
  rw [← Flat.basis_pair,spread_put]

namespace Data

variable (C : Data p J X)

theorem bounded_cut (w : Heights X) (side : Bool) (t : ℕ)
    (hd : ∀ i, Bounded (w.h (t+1)) (w.h t) (C.D t i)) :
    Bounded (w.onMark (side := side) (t+1)) (w.onMark t) (C.cutLower side t) := by
  constructor
  · rintro ⟨u,a⟩ ⟨v,b⟩
    rw [← get_apply v,cutLower_apply,C.lower_apply,WeightedC0.sum_apply]
    apply sum_unit
    intro i
    by_cases hi : i ∈ v.val.2.val
    · rw [C.edge_in _ _ hi,WeightedC0.zero_apply,norm_zero]
      exact zero_le_one
    rw [C.edge_out _ _ hi,face_point,WeightedC0.smul_apply,norm_mul,parity_unit,one_mul]
    split
    · exact (hd i).norm a b
    · rw [map_zero,WeightedC0.zero_apply,norm_zero]
      exact zero_le_one
  · rintro ⟨u,a⟩ ⟨v,b⟩ hab
    rw [← get_apply v,cutLower_apply,C.lower_apply,WeightedC0.sum_apply]
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ v.val.2.val
    · rw [C.edge_in _ _ hi,WeightedC0.zero_apply]
    rw [C.edge_out _ _ hi,face_point,WeightedC0.smul_apply]
    split
    · rw [(hd i).lower a b hab,mul_zero]
    · rw [map_zero,WeightedC0.zero_apply,mul_zero]

end Data
end Coefficients

/- The caller supplies integral, degree-nonincreasing individual
   arrows. The matrix for all marked copies is computed from these. -/
structure Integral (C : Data p J X) (w : Heights X) : Prop where
  edge : ∀ t i, Bounded (w.h (t+1)) (w.h t) (C.D t i)

namespace Integral
variable {C : Data p J X} {w : Heights X} (A : Integral C w)

def matrix (side : Bool) (t : ℕ) :
    Lattice p (Marked J X side (t+1)) →ₗ[padicValSubring p] Lattice p (Marked J X side t) :=
  Bounded.integral (w.onMark_finite side t) (C.bounded_cut w side t (A.edge t))

lemma lower (side : Bool) (t : ℕ) :
    Lower (w.onMark (side := side) (t+1)) (w.onMark t) (A.matrix side t) :=
  Bounded.integral_lower _ _

lemma recover (side : Bool) (t : ℕ) :
    Tate.extend (A.matrix side t) = C.cutLower side t :=
  Bounded.recover _ _

lemma entry (side : Bool) (t : ℕ) (u : Marked J X side (t+1)) (v : Marked J X side t) :
    (A.matrix side t (Finsupp.single u 1) v : ℂ_[p]) = C.cutLower side t (basis p u) v :=
  Bounded.entry _ _ u v

lemma square (side : Bool) (t : ℕ) :
    (A.matrix side t).comp (A.matrix side (t+1)) = 0 := by
  apply extend_faithful
  rw [Tate.extend_comp,recover,recover]
  exact ContinuousLinearMap.ext (C.cut_square side t)

def Symbols (side : Bool) (t H : ℕ) : Prop :=
  (w.initial J side (t+2) H).Symbols (w.initial J side (t+1) H) (w.initial J side t H)
    (A.matrix side (t+1)) (A.matrix side t)

theorem contraction {H : ℕ} (hs : A.Symbols side t H) :
    Nonempty (Thin.Ordered.LowContraction (C.cutLower side (t+1)) (C.cutLower side t)
      (w.initial J side (t+1) H).low (w.initial J side (t+2) H).low) := by
  have h := (w.initial J side (t+2) H).contracted (w.initial J side (t+1) H)
    (w.initial J side t H) _ _ (A.lower side (t+1)) (A.lower side t) (A.square side t) hs
  rwa [A.recover,A.recover] at h

include A in
lemma norm (side : Bool) (t : ℕ) (x : Ball p (Marked J X side (t+1))) :
    ‖C.cutLower side t x‖ ≤ ‖x‖ := by
  rw [← A.recover side t]
  exact Cut.bounded _ _

end Integral

namespace Transport

variable {C E : Data p J X} {F : Transport p J X} {w : Heights X}

theorem Chain.high_symbols (hc : F.Chain C E) (A : Integral E w)
    (hn : 8 ≤ n) (hs : A.Symbols side t (n+1))
    (ht : ∀ I : Finset J, I.card = t+1 → Travel (Raw.Canonical.rate p) (w.h (t+1)) (F.T (t+1) I)) :
    F.High C E side t ((Real.sqrt p)^(n+3)) := by
  have hr : 0 < (Real.sqrt p)^(n+3) := zero_lt_one.trans_le (one_le_pow₀ (sqrt_base p))
  obtain ⟨S⟩ := A.contraction hs
  exact hc.high S (A.norm side (t+1)) (A.norm side t) hr
    ((w.initial J side (t+1) (n+1)).row_bound (F.travel side (t+1) ht)
      (Raw.Canonical.rate_pos p).le (Raw.Canonical.rate_lt_one p).le hr (rate_gap p hn le_rfl))

theorem rows_of_height (F : Transport p J X) (w : Heights X) (side : Bool) (t : ℕ)
    (hn : 8 ≤ n) (ht : ∀ I : Finset J, I.card = t →
      Travel (Raw.Canonical.rate p) (w.h t) (F.T t I)) :
    RowCut (F.cut side t) (w.initial J side t (n+1)).low ((Real.sqrt p)^(n+3)) := by
  apply travel_cut (F.travel side t ht)
    (finite_height (fun h => (w.onMark_finite side t h).subset fun _ hx => Nat.le_of_lt hx)) hn
  intro j hj
  exact lt_of_not_ge fun hj' => hj (((w.initial J side t (n+1)).mem j).mpr hj')

def Layers (E : Data p J X) (w : Heights X) (side : Bool) (a : J ≃ Fin m)
    (n k : ℕ) : Prop :=
  let u := bottom side
  let U := columnSpan (E.kernel side u) (w.initial J side u (n-m+1)).low
    (fun z => a z.1.val.1) (w.onMark u)
  ∀ i h, h ≤ n-m+1 → LayerCost (U i h) (U i (h+1)) (Rank.columnBound n (m-1) k)

theorem Chain.paid_symbols (hc : F.Chain C E) (A : Integral E w)
    (hm : J ≃ Fin m) (hp : 0 < m) (hn : 8 ≤ n-m) (hr : ‖r‖ = (Real.sqrt p)^(n-m+3))
    (ht : ∀ t, bottom side ≤ t → t ≤ Fintype.card J →
      ∀ I : Finset J, I.card = t → Travel (Raw.Canonical.rate p) (w.h t) (F.T t I))
    (hs : ∀ t, bottom side ≤ t → t+1 ≤ Fintype.card J → A.Symbols side t (n-m+1))
    (hl : Layers E w side hm n k) :
    F.Paid C E side r (Rank.endpoint n m k) 1 := by
  have hbase : bottom side ≤ Fintype.card J := by
    have h := Fintype.card_congr hm
    rw [Fintype.card_fin] at h
    cases side <;> simp [bottom]
    omega
  refine paid ?_ ?_
  · have hcut := F.rows_of_height w side (bottom side) hn (ht _ le_rfl hbase)
    exact hc.low_columns hm hr (w := w.h (bottom side)) (w.finite _ (n-m+1)).toFinset
      hcut (fun a ha => Nat.lt_succ_of_le ((w.finite _ _).mem_toFinset.mp ha)) hl
  intro t h₁ h₂
  rw [hr]
  exact hc.high_symbols A hn (hs t h₁ h₂) (ht _ (by omega) h₂)

end Transport

namespace Transport

variable {d : ℕ} {f : ℕ → Transport p J X} {c : ℕ → Data p J X} {w : ℕ → Heights X}

/- Only the target heights enter the decay and the symbol tests.
   Each phase can use its own differential and projection. -/
structure Schedule (f : ℕ → Transport p J X) (c : ℕ → Data p J X)
    (w : ℕ → Heights X) (d : ℕ) : Prop where
  positive : 0 < d
  back : c d = c 0
  chain : ∀ i < d, (f i).Chain (c i) (c (i+1))
  integral : ∀ i < d, Integral (c (i+1)) (w (i+1))
  travel : ∀ i < d, ∀ t (I : Finset J), I.card = t →
    Travel (Raw.Canonical.rate p) ((w (i+1)).h t) ((f i).T t I)

namespace Schedule

variable (S : Schedule f c w d)

include S in
lemma nuclear (i : ℕ) (hi : i < d) : (f i).NuclearAt := by
  intro t I ht
  let a := w (i+1)
  have hs := finite_height (h := a.h t)
    (fun h => (a.finite t h).subset fun _ hx => Nat.le_of_lt hx)
  have hp := (Raw.Canonical.rate_pos p).le
  refine IsNuclear.of_tendsto_row_bound (b := fun j => Raw.Canonical.rate p ^ a.h t j)
    (fun j => pow_nonneg hp _) (fun j k => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hp (Raw.Canonical.rate_lt_one p)).comp hs)
  change ‖(f i).T t I (basis p k) j‖ * (1 / 1 : ℝ) ≤ _
  rw [div_one,mul_one]
  exact S.travel i hi t I ht k j

def period : Data p J X :=
  runData f c S.positive S.back S.chain (S.nuclear _ (Nat.sub_lt S.positive Nat.one_pos))

lemma period_perm : S.period.π = (run f d).π := rfl

lemma period_op (t : ℕ) (I : Finset J) : S.period.T t I = (run f d).T t I := rfl

lemma period_proj (t : ℕ) : S.period.proj t = (c 0).proj t := rfl

structure Tests (a : J ≃ Fin m) (n k : ℕ) (side : Bool) : Prop where
  high : ∀ i (hi : i < d), ∀ t, bottom side ≤ t → t+1 ≤ Fintype.card J →
    (S.integral i hi).Symbols side t (n-m+1)
  low : ∀ i < d, Layers (c (i+1)) (w (i+1)) side a n k

variable {a : J ≃ Fin m}

theorem certificate (hp : 0 < m) (hn : 8 ≤ n-m)
    (hr : ‖r‖ = (Real.sqrt p)^(n-m+3)) (h : S.Tests a n k side) :
    S.period.Certificate side r (Rank.endpoint n m k) d := by
  apply runData_cert
  intro i hi
  exact (S.chain i hi).paid_symbols (S.integral i hi) a hp hn hr
    (fun t _ _ => S.travel i hi t) (h.high i hi) (h.low i hi)

theorem charges (hp : 0 < m) (hn : 8 ≤ n-m)
    (hr : ‖r‖ = (Real.sqrt p)^(n-m+3)) (h : ∀ side, S.Tests a n k side)
    {U V : Block p} (he : ∀ l, 1 ≤ l → U.trace l - V.trace l = S.period.alternating l) :
    RootBound U.op V.op (‖r‖^d) ((‖r‖^d)^Rank.endpoint n m k) ∧
    RootBound V.op U.op (‖r‖^d) ((‖r‖^d)^Rank.endpoint n m k) := by
  have hR : 0 < ‖r‖^d := by
    rw [hr]
    exact zero_lt_one.trans_le (one_le_pow₀ (one_le_pow₀ (sqrt_base p)))
  exact S.period.charges (a.symm ⟨0,hp⟩) hR
    (S.certificate hp hn hr (h false)) (S.certificate hp hn hr (h true)) he

theorem model (hp : 0 < m) (hn : 8 ≤ n-m)
    (hr : ‖r‖ = (Real.sqrt p)^(n-m+3)) (h : ∀ side, S.Tests a n k side)
    {T : ℕ → ℤ} (he : ∀ l, 1 ≤ l → (T l : ℂ_[p]) = S.period.alternating l) :
    Spectrum.Model p ((Real.sqrt p ^ d)^(n-m+3))
      (((Real.sqrt p ^ d)^(n-m+3))^(2*m*(n-m+2)*Rank.columnBound n (m-1) k)) T := by
  have hm := (Fintype.card_congr a).trans (Fintype.card_fin m)
  exact S.period.model (a.symm ⟨0,hp⟩) hm hr
    (S.certificate hp hn hr (h false)) (S.certificate hp hn hr (h true)) he

end Schedule
end Transport

end GpFruit.Nuclear.Cube
end
end

end
