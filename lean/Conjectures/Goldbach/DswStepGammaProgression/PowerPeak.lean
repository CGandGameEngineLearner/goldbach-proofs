import Conjectures.Goldbach.DswStepGammaProgression.Peak
import Conjectures.Goldbach.DswStepGammaProgression.Excision
import Conjectures.Goldbach.DswStepGammaProgression.Folded

/- Screen -/
section
noncomputable section
open Module GammaDwork Equiv Finset
open scoped Classical
namespace GpFruit.Nuclear.PeriodComplex
variable {p : ℕ} [Fact p.Prime] {P M L Q : PeriodComplex p} {z : ℂ_[p]} {R : ℝ}

structure Screen (P : PeriodComplex p) where
  u : P.even.space →L[ℂ_[p]] P.even.space
  v : P.odd.space →L[ℂ_[p]] P.odd.space
  uu : ∀ x, u (u x) = u x
  vv : ∀ y, v (v y) = v y
  du : ∀ x, v (P.chain.d (u x)) = v (P.chain.d x)
  ev : ∀ y, u (P.chain.e (v y)) = u (P.chain.e y)
  even : ∀ x, u (P.even.op (u x)) = u (P.even.op x)
  odd : ∀ y, v (P.odd.op (v y)) = v (P.odd.op y)

namespace Screen
variable (S : Screen P)

abbrev block (X : Block p) (u : X.space →L[ℂ_[p]] X.space) : Block p :=
  ⟨_,_,u.comp X.op,X.nuc.comp_left _⟩

abbrev cut : PeriodComplex p where
  even := block P.even S.u
  odd := block P.odd S.v
  chain := {
    d := S.v.toLinearMap.comp P.chain.d
    e := S.u.toLinearMap.comp P.chain.e
    de := fun y => (S.du (P.chain.e y)).trans (by rw [P.chain.de,map_zero])
    ed := fun x => (S.ev (P.chain.d x)).trans (by rw [P.chain.ed,map_zero]) }
  even_map x := by
    change S.v (P.chain.d (S.u (P.even.op x))) = S.v (P.odd.op (S.v (P.chain.d x)))
    rw [S.du,P.even_map,S.odd]
  odd_map y := by
    change S.u (P.chain.e (S.v (P.odd.op y))) = S.u (P.even.op (S.u (P.chain.e y)))
    rw [S.ev,P.odd_map,S.even]

def morph : P.Map S.cut where
  chain := ⟨S.u.toLinearMap,S.v.toLinearMap,S.du,S.ev⟩
  even x := (S.even x).symm
  odd x := (S.odd x).symm

lemma power (X : Block p) (u : X.space →L[ℂ_[p]] X.space)
    (hu : ∀ x, u (X.op (u x)) = u (X.op x)) {n : ℕ} (hn : 1 ≤ n) :
    (block X u).op ^ n = u.comp (X.op ^ n) := by
  induction n,hn using Nat.le_induction with
  | base => rw [pow_one,pow_one]
  | succ n _ ih =>
    rw [pow_succ',ih,pow_succ']
    exact ContinuousLinearMap.ext fun x => hu ((X.op^n) x)

lemma fixed (X : Block p) (u : X.space →L[ℂ_[p]] X.space)
    (hu : ∀ x, u (u x) = u x) (x : X.space) (hx : Root (block X u).op z x) : u x = x := by
  obtain ⟨n,hn⟩ := hx
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hn
    change x = 0 at hn
    rw [hn,map_zero]
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at hn
    have h := ih _ hn
    change u (x - z • u (X.op x)) = x - z • u (X.op x) at h
    rw [map_sub,map_smul,hu] at h
    exact sub_left_inj.mp h

end Screen

structure Selection (D : Deletion P M L Q) (S : Screen P) where
  put : Map P M
  back : M.chain.Arrow P.chain
  re : ∀ x, back.f (put.chain.f x) = x
  ro : ∀ y, back.g (put.chain.g y) = y
  left : ∀ u, S.u (back.f (D.left.chain.f u)) = 0
  zero : ∀ x, S.u x = 0 → D.right.chain.f (put.chain.f x) = 0
  zero' : ∀ y, S.v y = 0 → D.right.chain.g (put.chain.g y) = 0

namespace Selection
variable {D : Deletion P M L Q} {S : Screen P} (A : Selection D S)
include A

lemma killed (hq : Q.Killed R id) : S.cut.Killed R id := by
  intro z hz ht x hx hd
  have hf := Screen.fixed P.even S.u S.uu x hx
  let X : roots S.cut.even.op z := ⟨x,hx⟩
  obtain ⟨w,hw⟩ := Block.mapRoot_lift hz S.morph.chain.f S.morph.even X ⟨x,hf⟩
  have hw' : S.u w.val = x := congrArg Subtype.val hw
  have hu : S.v (P.chain.d w.val) = 0 := by
    rw [← S.du,hw']
    exact hd
  let v := (D.right.localize z).f ((A.put.localize z).f w)
  have hv : Q.chain.d v.val = 0 := by
    change Q.chain.d (D.right.chain.f (A.put.chain.f w.val)) = 0
    rw [D.right.chain.df,A.put.chain.df]
    exact A.zero' _ hu
  obtain ⟨b,hb⟩ := hq z hz ht _ v.property hv
  obtain ⟨a,rfl⟩ := D.surjOdd b
  change Q.chain.e (D.right.chain.g a) = D.right.chain.f (A.put.chain.f w.val) at hb
  obtain ⟨c,hc⟩ := D.kerEven (M.chain.e a - A.put.chain.f w.val)
    (by rw [map_sub,← D.right.chain.eg,hb,sub_self])
  have he := A.left c
  rw [hc,map_sub,← A.back.eg,A.re,map_sub,hw',sub_eq_zero] at he
  exact ⟨A.back.g a,he⟩

lemma reflect (hl : L.shift.Killed R id) (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖ * R)
    (x : roots P.odd.op z) (hx : P.chain.e x.val = 0)
    (v : P.even.space) (hv : S.v (P.chain.d v) = S.v x.val) :
    ∃ y, P.chain.d y = x.val := by
  let u := (A.put.localize z).g x
  let w := (D.right.localize z).g u
  have he : Q.chain.d (D.right.chain.f (A.put.chain.f v)) = w.val := by
    rw [D.right.chain.df,A.put.chain.df]
    have he := A.zero' (P.chain.d v - x.val) (by rw [map_sub,hv,sub_self])
    rw [map_sub,map_sub,sub_eq_zero] at he
    exact he
  obtain ⟨b,hb⟩ := Block.mapRoot_lift hz Q.chain.d Q.even_map w ⟨_,he⟩
  obtain ⟨a,rfl⟩ := Block.mapRoot_surjective hz _ D.right.even D.surjEven b
  let f := D.right.localize z
  have hc : f.g (u - (M.localChain z).d a) = 0 := by
    rw [map_sub,← f.df]
    change w - (Q.localChain z).d (f.f a) = 0
    exact sub_eq_zero.mpr hb.symm
  obtain ⟨c,hc'⟩ := Block.mapRoot_lift hz _ D.left.odd (u - (M.localChain z).d a)
    (D.kerOdd _ (congrArg Subtype.val hc))
  have he' : D.left.chain.g c.val = A.put.chain.g x.val - M.chain.d a.val := congrArg Subtype.val hc'
  have hu : L.chain.e c.val = 0 := by
    apply D.injEven
    rw [← D.left.chain.eg,he',map_sub,A.put.chain.eg,hx,M.chain.ed,map_zero,map_zero,sub_zero]
  obtain ⟨d,hd⟩ := hl z hz ht _ c.property hu
  change L.chain.d d = c.val at hd
  refine ⟨A.back.f (D.left.chain.f d + a.val),?_⟩
  erw [A.back.df,map_add,D.left.chain.df,hd,he',sub_add_cancel,A.ro]

lemma inject (hl : L.shift.Killed R id) (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖ * R) :
    (P.localChain z).flip.hdim ≤ (S.cut.localChain z).flip.hdim := by
  have h₁ := (resolved_nuclear P.odd.nuc hz).1
  have h₂ := (resolved_nuclear S.cut.odd.nuc hz).1
  refine ((S.morph.localize z).flip).reflect fun x hx v hv => ?_
  exact Block.mapRoot_lift hz _ P.even_map x
    (A.reflect hl hz ht x (congrArg Subtype.val hx) v.val (congrArg Subtype.val hv))

lemma dim_bound (hl : L.shift.Killed R id) (hq : Q.Killed R id)
    (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖ * R) :
    (P.localChain z).flip.hdim ≤ S.cut.odd.dim z - S.cut.even.dim z := by
  refine (A.inject hl hz ht).trans ?_
  have h₁ := (resolved_nuclear S.cut.even.nuc hz).1
  have h₂ := (resolved_nuclear S.cut.odd.nuc hz).1
  have he := (A.killed hq).local_exact hz ht
  let T := S.cut.localChain z
  have hk : T.d.ker ≤ T.e.range := fun x hx => he x hx
  have hd := Submodule.finrank_mono hk
  have h := T.d.finrank_range_add_finrank_ker
  have h' := T.e.finrank_range_add_finrank_ker
  rw [Folded.hdim_eq]
  change finrank ℂ_[p] T.e.ker - finrank ℂ_[p] T.d.range ≤
    finrank ℂ_[p] (roots S.cut.odd.op z) - finrank ℂ_[p] (roots S.cut.even.op z)
  omega
end Selection
end PeriodComplex
end Nuclear
end GpFruit
end
end

/- SingletonMap -/
section
noncomputable section
open Module GammaDwork Equiv Finset
open scoped Classical
namespace GpFruit.Nuclear.PeriodComplex
variable {p : ℕ} [Fact p.Prime] {P M L Q : PeriodComplex p} {z : ℂ_[p]} {R : ℝ}

open Block

def select (F : P.Map Q) (u : P.even.space →L[ℂ_[p]] P.even.space)
    (v : P.odd.space →L[ℂ_[p]] P.odd.space)
    (hu : ∀ x, u x = 0 ↔ F.chain.f x = 0)
    (hv : ∀ x, v x = 0 ↔ F.chain.g x = 0)
    (uu : ∀ x, u (u x) = u x) (vv : ∀ x, v (v x) = v x) : P.Screen := by
  have hf (x) : F.chain.f (u x - x) = 0 := (hu _).mp (by rw [map_sub,uu,sub_self])
  have hg (x) : F.chain.g (v x - x) = 0 := (hv _).mp (by rw [map_sub,vv,sub_self])
  refine ⟨u,v,uu,vv,?_,?_,?_,?_⟩
  · intro x
    rw [← sub_eq_zero,← map_sub,← map_sub,hv,← F.chain.df,hf,map_zero]
  · intro x
    rw [← sub_eq_zero,← map_sub,← map_sub,hu,← F.chain.eg,hg,map_zero]
  · intro x
    rw [← sub_eq_zero,← map_sub,← map_sub,hu,F.even,hf,map_zero]
  · intro x
    rw [← sub_eq_zero,← map_sub,← map_sub,hv,F.odd,hg,map_zero]

def Map.after (G : M.Map Q) (F : P.Map M) : P.Map Q where
  chain := {
    f := G.chain.f.comp F.chain.f
    g := G.chain.g.comp F.chain.g
    df := fun x => by rw [LinearMap.comp_apply,G.chain.df,F.chain.df];rfl
    eg := fun x => by rw [LinearMap.comp_apply,G.chain.eg,F.chain.eg];rfl }
  even x := by rw [LinearMap.comp_apply,F.even,G.even];rfl
  odd x := by rw [LinearMap.comp_apply,F.odd,G.odd];rfl

variable {J : Type} [Fintype J] {τ : Perm J} {j : J}

def oneCopy (τ : Perm J) (B : Block p) (j : J) :
    B.space →ₗ[ℂ_[p]] (copies τ B).space :=
  (coordinates τ B).symm.toLinearMap.comp (LinearMap.pi fun i =>
    if i = j then LinearMap.id else 0)

lemma single_eq (B : Block p) (x : B.space) (i : J) :
    coordinates τ B (oneCopy τ B j x) i = if i = j then x else 0 := by
  change coordinates τ B ((coordinates τ B).symm _) i = _
  rw [LinearEquiv.apply_symm_apply,LinearMap.pi_apply]
  split <;> rfl

lemma single_chain {A B : Block p} (D : A.space →ₗ[ℂ_[p]] B.space) (x : A.space) :
    copyMap (X:=A) (Y:=B) τ D (oneCopy τ A j x) = oneCopy τ B j (D x) := by
  apply (coordinates τ B).injective
  funext i
  rw [copyMap_apply,single_eq,single_eq]
  split <;> simp

lemma single_op (hj : τ j = j) (B : Block p) (x : B.space) :
    oneCopy τ B j (B.op x) = (copies τ B).op (oneCopy τ B j x) := by
  apply (coordinates τ B).injective
  funext i
  obtain ⟨i,rfl⟩ := τ.surjective i
  rw [single_eq,coord_op,single_eq,show τ i = j ↔ i = j from by
    conv_lhs => rhs; rw [← hj]
    exact τ.injective.eq_iff]
  split <;> simp

def embed (P : PeriodComplex p) (hj : τ j = j) : P.Map (repeated τ P) where
  chain := ⟨oneCopy τ P.even j,oneCopy τ P.odd j,single_chain P.chain.d,single_chain P.chain.e⟩
  even := single_op hj P.even
  odd := single_op hj P.odd

lemma embed_eval (hj : τ j = j) (x : P.even.space) :
    (evaluation τ P j).f ((embed P hj).chain.f x) = x := by
  change coordinates τ P.even (oneCopy τ P.even j x) j = x
  rw [single_eq,ite_eq_left rfl]

lemma embed_eval_odd (hj : τ j = j) (x : P.odd.space) :
    (evaluation τ P j).g ((embed P hj).chain.g x) = x := by
  change coordinates τ P.odd (oneCopy τ P.odd j x) j = x
  rw [single_eq,ite_eq_left rfl]
end PeriodComplex
end Nuclear
end GpFruit
end
end

/- SelectFace -/
section
noncomputable section
open Finset Equiv GammaDwork GpFruit.Rank.Tate
open scoped Classical
namespace GpFruit.Nuclear.Cube
open Block PeriodComplex Levels
variable {p m t : ℕ} [Fact p.Prime] {J ι : Type} [Fintype J] [Fintype ι]
    [LinearOrder J] {X : ℕ → Type} (j : J)

def retain (X : ℕ → Type) (t : ℕ) :
    Ball p (Whole J X t) →L[ℂ_[p]] Ball p (Whole J X t) :=
  Flat.build fun I => if j ∈ I.val then Flat.get I else 0

lemma get_retain (x : Ball p (Whole J X t)) (I : Face J t) :
    Flat.get I (retain j X t x) = if j ∈ I.val then Flat.get I x else 0 := by
  rw [retain,Flat.get_build]
  split <;> rfl

lemma retain_idem (x : Ball p (Whole J X t)) :
    retain j X t (retain j X t x) = retain j X t x := by
  apply Flat.ext
  intro I
  rw [get_retain,get_retain]
  split <;> rfl

lemma retain_absent (x : Ball p (Marked J X false t)) :
    retain j X t (spread false j x) = 0 := by
  apply Flat.ext
  intro I
  rw [get_retain,map_zero]
  split
  · rename_i h
    exact spread_off (show ¬matchesSide false j I from not_not.mpr h) _
  · rfl

lemma retain_iff (x : Ball p (Whole J X t)) :
    retain j X t x = 0 ↔ ∀ I : Face J t, j ∈ I.val → Flat.get I x = 0 := by
  constructor
  · intro h I hI
    have he := get_retain j x I
    rwa [h,map_zero,ite_eq_left hI,eq_comm] at he
  · intro h
    apply Flat.ext
    intro I
    rw [get_retain,map_zero]
    split
    · exact h I ‹_›
    · rfl

namespace Data
variable (C : Data p J X) (s : ι → ℕ) (η : Perm ι)

def keep : C.FSpace s →L[ℂ_[p]] C.FSpace s :=
  ∑ i, (push (C.W s) i).comp ((retain j X (s i)).comp (pull (C.W s) i))

lemma keep_pull (x : C.FSpace s) (i : ι) :
    pull (C.W s) i (C.keep j s x) = retain j X (s i) (pull (C.W s) i x) := by
  rw [keep,sum_apply,map_sum,sum_eq_single_of_mem i (mem_univ _)]
  · exact pull_push (C.W s) i _
  intro k _ hk
  exact pull_push_other (C.W s) hk _

lemma keep_idem (x : C.FSpace s) : C.keep j s (C.keep j s x) = C.keep j s x := by
  apply by_components
  intro i
  rw [keep_pull,keep_pull,retain_idem]

lemma keep_zero (x : C.FSpace s) :
    C.keep j s x = 0 ↔ ∀ i (I : Face J (s i)), j ∈ I.val → Flat.get I (pull (C.W s) i x) = 0 := by
  simp_rw [← retain_iff,← C.keep_pull]
  exact ⟨fun he i => by rw [he,map_zero],fun he =>
    by_components _ (fun i => (he i).trans (map_zero _).symm)⟩

lemma keep_left (x : C.LSpace s) :
    C.keep j s (C.merge s η (x,0) j) = 0 := by
  apply by_components
  intro i
  rw [keep_pull,merge_left,retain_absent,map_zero]

lemma keep_right (x : C.FSpace s) :
    C.keep j s x = 0 ↔ ((C.merge s η).symm (fun k => if k = j then x else 0)).2 = 0 := by
  rw [C.keep_zero]
  let y (k : J) := if k = j then x else 0
  constructor
  · intro hx
    apply by_components (C.H s η)
    intro i
    rw [C.merge_right,map_zero]
    apply Flat.ext
    rintro ⟨⟨k,I⟩,hk⟩
    rw [get_collect,map_zero]
    change Flat.get I (pull (C.W s) (η i) (if k = j then x else 0)) = 0
    by_cases he : k = j
    · subst k
      rw [ite_eq_left rfl]
      exact hx _ I hk
    rw [ite_eq_right he,map_zero,map_zero]
  · intro h i I hi
    obtain ⟨k,rfl⟩ := η.surjective i
    let v : Slice J true (s (η k)) := ⟨(j,I),hi⟩
    have h0 := congrArg (fun u => Flat.get v (pull (C.H s η) k u)) h
    change Flat.get v (pull (C.H s η) k ((C.merge s η).symm y).2) =
      Flat.get v (pull (C.H s η) k 0) at h0
    rw [merge_right,get_collect,map_zero,map_zero] at h0
    simpa only [v,y,ite_true] using h0

variable {j}
def ontoMark (h : C.π j = j) :
    C.total.folded.Map C.right.folded.shift :=
  C.partition.right.after (embed C.total.folded h)

lemma keep_f (h : C.π j = j) (x : C.total.folded.even.space) :
    C.keep j evenDeg x = 0 ↔ (C.ontoMark h).chain.f x = 0 := by
  let P := C.total.folded
  change _ ↔ (C.partition.even.symm
    (coordinates C.π P.even (oneCopy C.π P.even j x))).2 = 0
  rw [show coordinates C.π P.even (oneCopy C.π P.even j x) =
    (fun k => if k = j then x else 0) by funext k; rw [single_eq]; congr 1]
  exact C.keep_right j _ (Equiv.refl _) _

lemma keep_g (h : C.π j = j) (x : C.total.folded.odd.space) :
    C.keep j oddDeg x = 0 ↔ (C.ontoMark h).chain.g x = 0 := by
  let P := C.total.folded
  change _ ↔ (C.partition.odd.symm
    (coordinates C.π P.odd (oneCopy C.π P.odd j x))).2 = 0
  rw [show coordinates C.π P.odd (oneCopy C.π P.odd j x) =
    (fun k => if k = j then x else 0) by funext k; rw [single_eq]; congr 1]
  exact C.keep_right j _ (prev _) _

abbrev screen (h : C.π j = j) : Screen C.total.folded :=
  PeriodComplex.select (C.ontoMark h) (C.keep j evenDeg) (C.keep j oddDeg)
    (C.keep_f h) (C.keep_g h) (C.keep_idem j _) (C.keep_idem j _)

def selection (h : C.π j = j) :
    Selection (C.partition.deletion j) (C.screen h) where
  put := embed _ h
  back := evaluation _ _ j
  re := embed_eval h
  ro := embed_eval_odd h
  left x := by
    let P := C.total.folded
    let q := coordinates C.π P.even
    change C.keep j evenDeg (q (q.symm (C.partition.even (x,0))) j) = 0
    rw [LinearEquiv.apply_symm_apply]
    exact C.keep_left j _ (Equiv.refl _) x
  zero x := (C.keep_f h x).mp
  zero' x := (C.keep_g h x).mp

theorem selected_bound (hj : C.π j = j) {z : ℂ_[p]} {R : ℝ}
    (hr : 0 < R) (hl : C.High false R) (hq : C.High true R)
    (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖ * R) :
    (C.total.folded.localChain z).flip.hdim ≤
      (C.screen hj).cut.odd.dim z - (C.screen hj).cut.even.dim z := by
  apply (C.selection hj).dim_bound _ _ hz ht
  · exact C.left.odd_killed hr ((C.cutLevels false).all_odd hr (C.cut_vacant false)
      (fun t => hl t (Nat.zero_le _)))
  · exact C.right.odd_killed hr ((C.cutLevels true).shifted_odd hr (C.cut_vacant true)
      C.cut_zero hq)
end Data
end Cube
end Nuclear
end GpFruit
end
end

/- FaceTrace -/
section
-- Trace over selected faces, adapting Data.trace_eq from
-- DswStepPerturbedSawinSum/Cube by @xiao-qiu-qiu 10423e4295.

noncomputable section
open Finset Equiv GammaDwork GpFruit.Rank.Tate
open scoped Classical
namespace GpFruit.Nuclear.Cube
open Block PeriodComplex Levels
variable {p m t k : ℕ} [Fact p.Prime] {J ι : Type} [Fintype J] [Fintype ι]
    [LinearOrder J] {X : ℕ → Type} (j : J)

open GpFruit.Digits GammaProg.Pins
namespace Data
variable (C : Data p J X)

lemma push_power {I : Type} [Fintype I] (F : I → Block p) (i : I) (k : ℕ) (x : (F i).space) :
    ((pack F).op ^ k) (push F i x) = push F i (((F i).op^k) x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',pow_succ' (F i).op,mul_apply_eq_comp,ih,op_push,mul_apply_eq_comp]

lemma trace_keep (s : ι → ℕ) (hk : 1 ≤ k) :
    nuclearTrace ((C.keep j s).comp ((pack (C.W s)).op ^ k)) =
      ∑ i, nuclearTrace ((retain j X (s i)).comp
        ((C.fullProj (s i)).comp (C.fullOp (s i)^k))) := by
  rw [trace_components (C.W s) _ (((pack (C.W s)).nuc.pow hk).comp_left _)]
  refine sum_congr rfl fun i _ => ?_
  apply congrArg nuclearTrace
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,push_power,keep_pull,pull_push]
  rw [Projected.pow (A:=C.fullStage (s i)) hk]
  rfl

def selectedTerm (t k : ℕ) :=
  ∑ I ∈ univ.filter (fun I : Finset J => I.card = t ∧ send (C.π^k) I = I ∧ j ∈ I),
    nuclearTrace ((C.proj t).comp (C.iterate t I k))

lemma one_diag (I : Face J t) (k : ℕ) :
    nuclearTrace (((Flat.get I).comp ((retain j X t).comp
      ((C.fullProj t).comp (C.fullOp t ^ k)))).comp (Flat.put I)) =
      if send (C.π^k) I.val = I.val ∧ j ∈ I.val then
        nuclearTrace ((C.proj t).comp (C.iterate t I.val k)) else 0 := by
  by_cases hj : j ∈ I.val
  · have he : (Flat.get I).comp ((retain j X t).comp ((C.fullProj t).comp (C.fullOp t ^ k))) =
        (Flat.get I).comp ((C.fullProj t).comp (C.fullOp t ^ k)) := by
      apply ContinuousLinearMap.ext
      intro x
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,get_retain,ite_eq_left hj]
      rfl
    rw [he,C.diagonal_trace]
    simp only [hj,and_true]
  have he : ((Flat.get I).comp ((retain j X t).comp
      ((C.fullProj t).comp (C.fullOp t ^ k)))).comp (Flat.put I) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,get_retain,ite_eq_right hj]
    rfl
  rw [he,nuclearTrace_zero,ite_eq_right (fun h => hj h.2)]

lemma trace_retain (t : ℕ) (hk : 1 ≤ k) :
    nuclearTrace ((retain j X t).comp ((C.fullProj t).comp (C.fullOp t ^ k))) =
      C.selectedTerm j t k := by
  rw [Flat.trace _ ((((C.fullStage t).raw.nuc.pow hk).comp_left (C.fullProj t)).comp_left _)]
  let g (I : Finset J) := if send (C.π^k) I = I ∧ j ∈ I then
    nuclearTrace ((C.proj t).comp (C.iterate t I k)) else 0
  let s := univ.filter (fun I : Finset J => I.card = t)
  calc
    _ = ∑ I : Face J t, g I.val := sum_congr rfl fun I _ => C.one_diag j I k
    _ = ∑ I ∈ s, g I :=
      (Finset.sum_subtype (p := fun I => I.card = t) s (by simp [s]) g).symm
    _ = _ := by
      unfold g s selectedTerm
      rw [← sum_filter,filter_filter]

lemma selected_total (k n : ℕ) (hn : Fintype.card J < n) :
    (∑ t ∈ range n, (-1:ℂ_[p])^t * C.selectedTerm j t k) = selectedSum C k j := by
  simp only [selectedTerm,selectedSum,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  rw [sum_eq_single_of_mem I.card (mem_range.mpr (I.card_le_univ.trans_lt hn))]
  · simp only [true_and,eq_self,mul_ite,mul_zero]
  · intro t _ ht
    rw [ite_eq_right (fun h => ht h.1.symm),mul_zero]

lemma trace_sides (S : Screen (C.total.folded))
    (hk : 1 ≤ k) :
    S.cut.even.trace k - S.cut.odd.trace k =
    nuclearTrace (S.u.comp (C.total.folded.even.op ^ k)) -
      nuclearTrace (S.v.comp (C.total.folded.odd.op ^ k)) :=
  congrArg₂ (· - ·) (congrArg nuclearTrace (Screen.power _ _ S.even hk))
    (congrArg nuclearTrace (Screen.power _ _ S.odd hk))

lemma trace_component (s : ι → ℕ) (hk : 1 ≤ k) :
    nuclearTrace ((C.keep j s).comp ((pack (C.W s)).op ^ k)) =
    ∑ i, C.selectedTerm j (s i) k := by
  rw [trace_keep _ _ _ hk]
  exact sum_congr rfl fun i _ => C.trace_retain j _ hk

lemma degree_sum (_hk : 1 ≤ k) :
    (∑ i : Index (Fintype.card J), C.selectedTerm j (evenDeg i) k) -
    (∑ i : Index (Fintype.card J), C.selectedTerm j (oddDeg i) k) = selectedSum C k j := by
  let n := Fintype.card J + 1
  rw [← sum_sub_distrib]
  change (∑ i : Fin n, (fun a => C.selectedTerm j (2*a) k -
    C.selectedTerm j (2*a+1) k) i.val) = _
  refine (Fin.sum_univ_eq_sum_range (fun a => C.selectedTerm j (2*a) k -
    C.selectedTerm j (2*a+1) k) n).trans ?_
  exact (pair_sum (fun a => C.selectedTerm j a k) n).trans
    (C.selected_total j k _ (by unfold n;omega))

variable {j} in
theorem trace_screen (hj : C.π j = j) (hk : 1 ≤ k) :
    (C.screen hj).cut.even.trace k - (C.screen hj).cut.odd.trace k = selectedSum C k j := by
  exact (C.trace_sides (C.screen hj) hk).trans
    ((congrArg₂ (· - ·) (C.trace_component j (evenDeg (m:=Fintype.card J)) hk)
      (C.trace_component j (oddDeg (m:=Fintype.card J)) hk)).trans (C.degree_sum j hk))
end Data
end Cube
end Nuclear
end GpFruit
end
end

/- AlgebraicMass -/
section
noncomputable section
open Module GammaDwork Equiv Finset
open scoped Classical
namespace GpFruit.Nuclear
variable {p : ℕ} [Fact p.Prime] {P : PeriodComplex p} {z w : ℂ_[p]} {n : ℕ}

lemma Root.power {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ_[p] Y]
    {T : Y →L[ℂ_[p]] Y} {x : Y} (h : Root T z x) (k : ℕ) :
    Root (T^k) (z^k) x := by
  obtain ⟨m,hm⟩ := h
  let A := z • T
  have he : Commute (∑ i ∈ range k, A^i) (1-A) :=
    (geom_sum_mul_neg A k).trans (mul_neg_geom_sum A k).symm
  refine ⟨m,?_⟩
  rw [← smul_pow,← geom_sum_mul_neg,he.mul_pow,mul_apply_eq_comp,hm,map_zero]

namespace PeriodComplex
variable (P)

def onQuot : Module.End ℂ_[p] (P.even.space ⧸ P.chain.e.range) :=
  P.chain.e.range.mapQ _ P.even.op.toLinearMap (by
    rintro _ ⟨x,rfl⟩
    exact ⟨P.odd.op x,P.odd_map x⟩)

def toQuot (z : ℂ_[p]) : roots P.even.op z →ₗ[ℂ_[p]] P.even.space ⧸ P.chain.e.range :=
  P.chain.e.range.mkQ.comp (roots P.even.op z).subtype

def weight (z : ℂ_[p]) := (P.localChain z).d.ker.map (P.toQuot z)

lemma weight_ne (hz : z ≠ 0) :
    (P.toQuot z).ker = (P.localChain z).e.range := by
  ext x
  rw [LinearMap.mem_ker,toQuot,LinearMap.comp_apply,← LinearMap.mem_ker,
    Submodule.ker_mkQ]
  constructor
  · exact Block.mapRoot_lift hz P.chain.e P.odd_map x
  rintro ⟨y,rfl⟩
  exact ⟨y.val,rfl⟩

lemma weight_dim (hz : z ≠ 0) :
    finrank ℂ_[p] (P.weight z) = (P.localChain z).hdim := by
  have h := (resolved_nuclear P.even.nuc hz).1
  have he : (P.localChain z).e.range ≤ (P.localChain z).d.ker := by
    rintro _ ⟨y,rfl⟩
    exact (P.localChain z).de y
  rw [weight,image_dimension,P.weight_ne hz,inf_eq_right.mpr he,Folded.hdim_eq]

lemma weight_finite (hz : z ≠ 0) : FiniteDimensional ℂ_[p] (P.weight z) := by
  have h := (resolved_nuclear P.even.nuc hz).1
  unfold weight
  infer_instance

lemma weight_le (hz : z ≠ 0) : P.weight z ≤ P.onQuot.maxGenEigenspace z⁻¹ := by
  rintro _ ⟨y,_,rfl⟩
  exact Root.image (T:=P.onQuot) hz P.chain.e.range.mkQ (fun _ => rfl)
    (A:=P.even.op) (y:=y.val) y.property

lemma collect (s : Finset ℂ_[p]) (hs : 0 ∉ s) :
    FiniteDimensional ℂ_[p] ↥(s.sup P.weight) ∧
    finrank ℂ_[p] ↥(s.sup P.weight) = ∑ z ∈ s, (P.localChain z).hdim ∧
    s.sup P.weight ≤ pieces P.onQuot s := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty,sum_empty]
    exact ⟨inferInstance,finrank_bot _ _,bot_le⟩
  | @insert z s hz ih =>
    have h0 : z ≠ 0 := by rintro rfl;exact hs (mem_insert_self _ _)
    obtain ⟨hf,hm,hle⟩ := ih fun h => hs (mem_insert_of_mem h)
    have he := P.weight_finite h0
    have hd := (separate_pieces (T:=P.onQuot) hz).mono (P.weight_le h0) hle
    have hh := Submodule.finrank_sup_add_finrank_inf_eq (P.weight z) (s.sup P.weight)
    rw [hd.eq_bot,finrank_bot,add_zero,hm,P.weight_dim h0] at hh
    rw [sup_insert,sum_insert hz]
    refine ⟨inferInstance,hh,?_⟩
    unfold pieces
    rw [sup_insert]
    exact sup_le_sup (P.weight_le h0) hle

lemma merged_rank (s : Finset ℂ_[p]) (hs : 0 ∉ s)
    (W : Submodule ℂ_[p] (P.even.space ⧸ P.chain.e.range)) [FiniteDimensional ℂ_[p] W]
    (hc : ∀ z ∈ s, P.weight z ≤ W) :
    (∑ z ∈ s, (P.localChain z).hdim) ≤ finrank ℂ_[p] W := by
  rw [← (P.collect s hs).2.1]
  exact Submodule.finrank_mono (Finset.sup_le hc)

abbrev mult (n : ℕ) (hn : 1 ≤ n) (B : Block p) : Block p :=
  ⟨_,_,B.op ^ n,B.nuc.pow hn⟩

lemma sequence {A B : Block p} (f : A.space →ₗ[ℂ_[p]] B.space)
    (h : ∀ x, f (A.op x) = B.op (f x)) (n : ℕ) (x : A.space) :
    f ((A.op ^ n) x) = (B.op ^ n) (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,h,ih,pow_succ',mul_apply_eq_comp]

abbrev power (n : ℕ) (hn : 1 ≤ n) : PeriodComplex p where
  even := mult n hn P.even
  odd := mult n hn P.odd
  chain := P.chain
  even_map := sequence _ P.even_map n
  odd_map := sequence _ P.odd_map n

lemma weight_power (hn : 1 ≤ n) (x : ℂ_[p]) :
    P.weight x ≤ (P.power n hn).weight (x ^ n) := by
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨⟨y.val,Root.power (T:=P.even.op) (z:=x) (x:=y.val) y.property n⟩,?_,rfl⟩
  have he : P.chain.d y.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hy)
  exact Subtype.ext he

lemma merge_power (hn : 1 ≤ n) (s : Finset ℂ_[p]) (hs : 0 ∉ s)
    (hw : w ≠ 0) (hc : ∀ z ∈ s, z^n = w) :
    (∑ z ∈ s, (P.localChain z).hdim) ≤ ((P.power n hn).localChain w).hdim := by
  let Q := P.power n hn
  have hf := Q.weight_finite hw
  rw [← Q.weight_dim hw]
  apply P.merged_rank s hs (Q.weight w)
  intro x hx
  rw [← hc x hx]
  exact P.weight_power hn _
end PeriodComplex
end Nuclear
end GpFruit
end
end

/- Repeated -/
section
noncomputable section
open Finset Equiv GammaDwork GpFruit.Rank.Tate
open scoped Classical
namespace GpFruit.Nuclear.Cube
open Block PeriodComplex Levels
variable {p m t : ℕ} [Fact p.Prime] {J ι : Type} [Fintype J] [Fintype ι]
    [LinearOrder J] {X : ℕ → Type} (j : J)

namespace Data
variable {k : ℕ} (C E : Data p J X)

structure Runs (k : ℕ) : Prop where
  perm : E.π = C.π^k
  iter : ∀ t (I : Finset J), I.card = t → E.T t I = C.iterate t I k
  edge : E.D = C.D
  proj : E.proj = C.proj

variable {C E}

lemma Runs.full (h : C.Runs E k) (t : ℕ) : C.fullOp t ^ k = E.fullOp t := by
  have he (I : Face J t) (x : Ball p (X t)) :
      (C.fullOp t ^ k) (Flat.put I x) = E.fullOp t (Flat.put I x) := by
    rw [C.full_pow]
    have hi : (facePerm C.π t ^ k) I = facePerm E.π t I := by
      apply Subtype.ext
      rw [iter_face,face_val,h.perm]
    rw [hi,← h.iter _ _ I.property]
    exact (Flat.permute_put (facePerm E.π t) (fun a => E.T t a.val) I x).symm
  apply ContinuousLinearMap.ext
  intro x
  rw [← Flat.expand x,map_sum,map_sum]
  exact sum_congr rfl fun I _ => he I _


def coords (C : Data p J X) (s : ι → ℕ) :
    C.FSpace s ≃ₗ[ℂ_[p]] (∀ i, Ball p (Whole J X (s i))) :=
  components (C.W s)

def moveTo (C E : Data p J X) (s : ι → ℕ) := (C.coords s).trans (E.coords s).symm

lemma pull_move (C E : Data p J X) (s : ι → ℕ) (i : ι) (x : C.FSpace s) :
    E.coords s (C.moveTo E s x) i = C.coords s x i :=
  congrFun ((E.coords s).apply_symm_apply (C.coords s x)) i

def raised (C : Data p J X) (t k : ℕ) :
    Ball p (Whole J X t) →L[ℂ_[p]] Ball p (Whole J X t) :=
  (Flat.across (C.proj t)).comp (C.fullOp t ^ k)

lemma rises (C : Data p J X) (s : ι → ℕ) (hk : 1 ≤ k) (i : ι) (x : C.FSpace s) :
    C.coords s (((pack (C.W s)).op ^ k) x) i =
      C.raised (s i) k (C.coords s x i) := by
  have he (k : ℕ) : pull (C.W s) i (((pack (C.W s)).op ^ k) x) =
      ((C.W s i).op ^ k) (pull (C.W s) i x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp,pull_op,ih,pow_succ',mul_apply_eq_comp]
  refine (he k).trans ?_
  exact DFunLike.congr_fun (Projected.pow (A:=C.fullStage (s i)) hk) _

lemma Runs.raised (h : C.Runs E k) (t : ℕ) : C.raised t k = E.raised t 1 := by
  unfold Data.raised
  rw [pow_one,h.full,← h.proj]

lemma Runs.period (h : C.Runs E k) (hk : 1 ≤ k) (s : ι → ℕ) (x : C.FSpace s) :
    C.moveTo E s (((pack (C.W s)).op ^ k) x) = (pack (E.W s)).op (C.moveTo E s x) := by
  apply (E.coords s).injective
  funext i
  have he := E.rises s (le_refl 1) i (C.moveTo E s x)
  rw [pow_one] at he
  rw [pull_move,he,C.rises s hk,h.raised,pull_move]

def fallAt (C : Data p J X) (s t : ℕ) :
    Ball p (Whole J X s) →ₗ[ℂ_[p]] Ball p (Whole J X t) :=
  C.fullLevels.jump s t

lemma Runs.lower (h : C.Runs E k) (t : ℕ) : C.lower t = E.lower t := by
  unfold Data.lower Data.edge
  rw [h.edge]

lemma Runs.fall (h : C.Runs E k) (s t : ℕ) : C.fallAt s t = E.fallAt s t := by
  by_cases hh : s = t+1
  · subst s
    unfold fallAt
    rw [jump_succ,jump_succ]
    exact congrArg ContinuousLinearMap.toLinearMap (h.lower t)
  unfold fallAt
  rw [jump_miss _ hh,jump_miss _ hh]

lemma peek_down (C : Data p J X) (i : Index (Fintype.card J)) (x : C.total.folded.even.space) :
    C.coords oddDeg (C.total.folded.chain.d x) (prev _ i) =
      C.fallAt (evenDeg i) (oddDeg (prev _ i)) (C.coords evenDeg x i) :=
  pull_assemble C.total.E C.total.O C.total.σ C.total.d i x

lemma peek_up (C : Data p J X) (i : Index (Fintype.card J)) (x : C.total.folded.odd.space) :
    C.coords evenDeg (C.total.folded.chain.e x) i =
      C.lower (evenDeg i) (C.coords oddDeg x i) :=
  pull_assemble C.total.O C.total.E (Equiv.refl _) C.total.e i x

lemma Runs.down (h : C.Runs E k) (x : C.total.folded.even.space) :
    E.total.folded.chain.d (C.moveTo E evenDeg x) = C.moveTo E oddDeg (C.total.folded.chain.d x) := by
  apply (E.coords oddDeg).injective
  funext i
  obtain ⟨a,rfl⟩ := (prev (Fintype.card J)).surjective i
  rw [peek_down,pull_move,pull_move,peek_down,h.fall]

lemma Runs.up (h : C.Runs E k) (x : C.total.folded.odd.space) :
    E.total.folded.chain.e (C.moveTo E oddDeg x) = C.moveTo E evenDeg (C.total.folded.chain.e x) := by
  apply (E.coords evenDeg).injective
  funext i
  rw [peek_up,pull_move,pull_move,peek_up,h.lower]

def Runs.chain (h : C.Runs E k) (hk : 1 ≤ k) :
    Map (C.total.folded.shift.power k hk) E.total.folded.shift where
  chain := ⟨(C.moveTo E oddDeg).toLinearMap,(C.moveTo E evenDeg).toLinearMap,h.up,h.down⟩
  even := h.period hk (oddDeg (m:=(Fintype.card J)))
  odd := h.period hk (evenDeg (m:=(Fintype.card J)))

theorem Runs.bound (h : C.Runs E k) (hk : 1 ≤ k) {w : ℂ_[p]}
    (s : Finset ℂ_[p]) (hs : 0 ∉ s) (hw : w ≠ 0) (hc : ∀ z ∈ s, z^k = w) :
    (∑ z ∈ s, (C.total.folded.localChain z).flip.hdim) ≤
      (E.total.folded.localChain w).flip.hdim := by
  let Q := C.total.folded.shift.power k hk
  let u := C.moveTo E (oddDeg (m:=Fintype.card J))
  let v := C.moveTo E (evenDeg (m:=Fintype.card J))
  have hu (x) : C.total.folded.chain.e (u.symm x) = v.symm (E.total.folded.chain.e x) := by
    apply v.injective
    rw [v.apply_symm_apply,← show E.total.folded.chain.e (u (u.symm x)) =
      v (C.total.folded.chain.e (u.symm x)) from h.up _,u.apply_symm_apply]
  have hv (x) : C.total.folded.chain.d (v.symm x) = u.symm (E.total.folded.chain.d x) := by
    apply u.injective
    rw [u.apply_symm_apply,← show E.total.folded.chain.d (v (v.symm x)) =
      u (C.total.folded.chain.d (v.symm x)) from h.down _,v.apply_symm_apply]
  let r : E.total.folded.shift.chain.Arrow Q.chain :=
    ⟨u.symm.toLinearMap,v.symm.toLinearMap,hu,hv⟩
  exact (C.total.folded.shift.merge_power hk s hs hw hc).trans
    ((h.chain hk).reflect r (fun x => u.symm_apply_apply x) hw)
end Data
end Cube
end Nuclear
end GpFruit
end
end

/- PowerPeak -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
variable {D : ℕ} [NeZero D]

def board (n d : ℕ) [LinearOrder (Positions n d)] (hp : 2 ≤ p)
    (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y) :=
  Stage.cube (Equiv.refl (Positions n d)) hp ht (place_cycle h.based)

theorem board_runs (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
    (D : ℕ) [NeZero D] :
    (board n d hp ht h).Runs (board n d hp ht (h.power D)) D where
  perm := rotate_pow _ _
  iter t I hi := by
    rw [board,board,Stage.iterate_cube _ _ _ _ hi D (NeZero.pos _)]
    change Stage.transfer _ _ _ _ _ _ (rotate (τ^D)) _ _ = _
    rw [rotate_pow]
  edge := rfl
  proj := rfl

lemma stationary (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
    (hD : τ^D = 1) : (board n d hp ht (h.power D)).π none = none := by
  change rotate (τ^D) none = _
  simp [hD,rotate,permCongr_apply]

omit [NeZero D] [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))] in
lemma sign_split (p n : ℕ) [Fact p.Prime] (hD : τ^D = 1) : sign p τ n ^ D = 1 := by
  have hh : (((Perm.sign τ : ℤ) : ℂ_[p])^D) = 1 := by
    rw [← Int.cast_pow,← Units.val_pow_eq_pow_val,← map_pow,hD,map_one,Units.val_one,Int.cast_one]
  rw [sign,Marked.twist,mul_pow,hh,← pow_mul,Nat.mul_comm,pow_mul,hh,one_pow,one_mul]

variable (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
variable (hD : τ^D = 1)
abbrev endpoint (n d : ℕ) [LinearOrder (Positions n d)] (hp : 2 ≤ p)
    (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y) (hD : τ^D = 1) :=
  ((board n d hp ht (h.power D)).screen (stationary hp ht h hD)).cut

theorem endpoint_trace (hd : d < n) (j : ℕ) [NeZero j] :
    let M := endpoint n d hp ht h hD
    (1 - (p^(b*D*j):ℕ) : ℂ_[p]) * (M.odd.trace j - M.even.trace j) =
      (band (b*D*j) (n-d) d x y:ℂ_[p]) := by
  have h0 := excision hp ht hd (h.power D) (show (τ^D)^j = 1 by rw [hD,one_pow])
  have he := (board n d hp ht (h.power D)).trace_screen (stationary hp ht h hD) (NeZero.pos j)
  dsimp only
  erw [← neg_sub _ (1:ℂ_[p]),← neg_sub ((endpoint n d hp ht h hD).even.trace j)
    ((endpoint n d hp ht h hD).odd.trace j),neg_mul_neg,he]
  exact h0

lemma board_high (hd : d ≤ n) (hn : t+1 ≤ n) (side : Bool) :
    (board n d hp ht h).High side (GpFruit.radius p (n-(t+1))^b) := by
  let a := Fintype.equivFinOfCardEq (show Fintype.card (Option (Fin t)) = t+1 by simp)
  exact Stage.high _ hp ht a (cardPos hd) (by simpa using hn)
    side (place_cycle h.based) (place_clear h.distinct h.units 0)

theorem low_minus (hd : d < t) (hn : t+1 ≤ n) (w : ℂ_[p])
    (hw : Limited p (b*D) (n-(t+1)) w)
    (u : Finset ℂ_[p]) (hu : ∀ z ∈ u, z^D = w)
    {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hd₀ : PowerData (signal b n d τ x y) r a c)
    (hr : u ⊆ r) : (∑ z ∈ u,c z) ≤
      (endpoint n d hp ht h hD).odd.dim w⁻¹ - (endpoint n d hp ht h hD).even.dim w⁻¹ := by
  let f (z : ℂ_[p]) := z⁻¹ * sign p τ n
  have hf : Function.Injective f := fun _ _ hij =>
    inv_injective (mul_right_cancel₀ (sign_ne p τ n) hij)
  have ha (z) (hz : z ∈ u) : f z ≠ 0 := mul_ne_zero
    (inv_ne_zero (by rintro rfl;exact hd₀.1 (hr hz))) (sign_ne _ _ _)
  have h0 : 0 ∉ u.image f := by
    intro h'
    obtain ⟨z,hz,he⟩ := mem_image.mp h'
    exact ha z hz he
  have h1 (v) (hv : v ∈ u.image f) : v^D = w⁻¹ := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    rw [show f z = z⁻¹ * sign p τ n from rfl,mul_pow,sign_split p n hD,mul_one,inv_pow,hu z hz]
  have hw' := inv_ne_zero hw.ne
  have h2 := (board_runs (n:=n) (d:=d) hp ht h D).bound (NeZero.pos D) _ h0 hw' h1
  rw [sum_image hf.injOn] at h2
  let H := h.power D
  have hb := board_high (n:=n) (d:=d) hp ht H (by omega) hn
  refine le_trans (sum_le_sum fun z hz => ?_) (h2.trans
    ((board n d hp ht H).selected_bound (stationary hp ht h hD)
      (pow_pos (GpFruit.radius_pos _ _) _) (hb false) (hb true) hw' (by rw [inv_inv]; exact hw)))
  rw [((signed h hp ht hd (by omega : d < n)).orders hd₀ (hr hz)).2,scale_dim,scale_dim]
  exact (period n d hp ht h).shift.local_euler (ha z hz)
end Labels
end GammaProg
end
end
