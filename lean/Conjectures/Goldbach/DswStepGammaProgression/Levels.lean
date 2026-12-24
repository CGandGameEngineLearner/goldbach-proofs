import Conjectures.Goldbach.DswStepGammaProgression.Weave

/- Tower -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block

structure Tower (p : ℕ) [Fact p.Prime] where
  X : ℕ → Block p
  N : ℕ
  empty : ∀ t, N < t → ∀ x : (X t).space, x = 0
namespace Tower
variable (T : Tower p)

abbrev V (t : ℕ) := (T.X t).space
abbrev W := weights T.X
abbrev join (t : ℕ) := push T.X t
abbrev get (t : ℕ) := pull T.X t
abbrev Hom (t s : ℕ) := T.V t →L[ℂ_[p]] T.V s
abbrev Step (a b : ℕ) := ∀ t, T.Hom (t+a) (t+b)
abbrev Walk := ∀ t, T.Hom (t+1) t
abbrev Rise := ∀ t, T.Hom t (t+1)
abbrev Top := ∀ t, T.Hom t t

lemma ext {f g : Endo p T.W} (h : ∀ t x, f (T.join t x) = g (T.join t x)) :
    f = g := by
  apply ext_single
  rintro ⟨t,i⟩
  rw [← push_single]
  exact h t _

lemma jnorm (t : ℕ) : ‖T.join t‖ ≤ 1 := WeightedC0.norm_mkCLM_le _ _ _ _
lemma gnorm (t : ℕ) : ‖T.get t‖ ≤ 1 := WeightedC0.norm_mkCLM_le _ _ _ _

def fold {a b : ℕ} (f : T.Step a b) : Endo p T.W :=
  ∑ t ∈ range (T.N+1), (T.join (t+b)).comp ((f t).comp (T.get (t+a)))

def diag (f : T.Top) := T.fold (a:=0) (b:=0) f
def down (f : T.Walk) := T.fold (a:=1) (b:=0) f
def send (f : T.Rise) := T.fold (a:=0) (b:=1) f

lemma fold_norm {a b : ℕ} {f : T.Step a b} (hf : ∀ t, ‖f t‖ ≤ 1) : ‖T.fold f‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [fold,sum_apply,one_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro i _
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  exact (stiff (T.jnorm _) _).trans ((stiff (hf _) _).trans (stiff (T.gnorm _) _))

lemma fold_at {a b : ℕ} (f : T.Step a b) (t : ℕ) (x : T.V (t+a)) :
    T.fold f (T.join (t+a) x) = T.join (t+b) (f t x) := by
  by_cases ht : t ≤ T.N
  · rw [fold,sum_apply,sum_eq_single_of_mem t (mem_range.mpr (by omega))]
    · rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,get,join,pull_push]
    intro j _ hj
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,get,join,
      pull_push_other T.X (show t+a ≠ j+a by omega),map_zero,map_zero]
  rw [T.empty _ (by omega) x,map_zero,map_zero,map_zero,map_zero]

lemma diag_at (f : T.Top) (t : ℕ) (x : T.V t) :
    T.diag f (T.join t x) = T.join t (f t x) := T.fold_at (a:=0) (b:=0) f t x
lemma down_at (f : T.Walk) (t : ℕ) (x : T.V (t+1)) :
    T.down f (T.join (t+1) x) = T.join t (f t x) := T.fold_at (a:=1) (b:=0) f t x
lemma send_at (f : T.Rise) (t : ℕ) (x : T.V t) :
    T.send f (T.join t x) = T.join (t+1) (f t x) := T.fold_at (a:=0) (b:=1) f t x
lemma down_zero (f : T.Walk) (x : T.V 0) : T.down f (T.join 0 x) = 0 := by
  rw [down,fold,sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,get,join,
    pull_push_other T.X (show 0 ≠ i+1 by omega),map_zero,map_zero]

def signMap : T.Top := fun t => (-1:ℂ_[p])^t • (1:T.Hom t t)
def sign := T.diag T.signMap
lemma sign_at (t : ℕ) (x : T.V t) :
    T.sign (T.join t x) = (-1:ℂ_[p])^t • T.join t x := by
  rw [sign,diag_at,signMap,smul_apply,one_apply_eq_self,map_smul]

lemma sign_norm : ‖T.sign‖ ≤ 1 := by
  apply T.fold_norm (a:=0) (b:=0) (f:=T.signMap)
  intro t
  rw [signMap,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact ContinuousLinearMap.norm_id_le

lemma sign_down (f : T.Walk) (x : Sp p T.W) :
    T.sign (T.down f x) = -T.down f (T.sign x) := by
  suffices T.sign * T.down f = -(T.down f * T.sign) from DFunLike.congr_fun this x
  apply T.ext
  rintro (_|t) y
  · rw [mul_apply_eq_comp,down_zero,map_zero,neg_apply,mul_apply_eq_comp,sign_at,map_smul,
      down_zero,smul_zero,neg_zero]
  rw [mul_apply_eq_comp,down_at,sign_at,neg_apply,mul_apply_eq_comp,sign_at,map_smul,down_at,
    pow_succ,mul_neg_one,neg_smul,neg_neg]

lemma sign_diag (f : T.Top) (x : Sp p T.W) :
    T.diag f (T.sign x) = T.sign (T.diag f x) := by
  suffices T.diag f * T.sign = T.sign * T.diag f from DFunLike.congr_fun this x
  apply T.ext
  intro t y
  rw [mul_apply_eq_comp,mul_apply_eq_comp,diag_at,sign_at,sign_at,map_smul,diag_at]

lemma sign_send (f : T.Rise) (x : Sp p T.W) :
    T.sign (T.send f x) = -T.send f (T.sign x) := by
  suffices T.sign * T.send f = -(T.send f * T.sign) from DFunLike.congr_fun this x
  apply T.ext
  intro t y
  rw [mul_apply_eq_comp,send_at,sign_at,neg_apply,mul_apply_eq_comp,sign_at,map_smul,send_at,
      pow_succ,mul_neg_one,neg_smul]

lemma sign_sq (x : Sp p T.W) : T.sign (T.sign x) = x := by
  suffices T.sign * T.sign = 1 from DFunLike.congr_fun this x
  apply T.ext
  intro t y
  rw [mul_apply_eq_comp,sign_at,map_smul,sign_at,smul_smul,← mul_pow,neg_mul_neg,one_mul,
    one_pow,one_smul,one_apply_eq_self]

structure Ladder where
  D : T.Walk
  A : T.Walk
  k : T.Rise
  R : T.Top
  Y : T.Top
  nd : ∀ i, ‖D i‖ ≤ 1
  na : ∀ i, ‖A i‖ ≤ 1
  nk : ∀ i, ‖k i‖ ≤ 1
  ny : ∀ i, ‖Y i‖ ≤ 1
  dd : ∀ i x, D i (D (i+1) x) = 0
  da : ∀ i x, D i (A (i+1) x) = -A i (D (i+1) x)
  aa : ∀ i x, A i (A (i+1) x) = 0
  dk : ∀ i x, D i (k i (D i x)) = D i x
  cycle : ∀ i x, D i x = 0 → D (i+1) (k (i+1) x) = x
  rd : ∀ i x, R i (D i x) = D i (R (i+1) x)
  ra : ∀ i x, R i (A i x) = A i (R (i+1) x)
  rr : ∀ i x, R i (R i x) = R i x
  yd : ∀ i x, Y i (D i x) = D i (Y (i+1) x)
  ya : ∀ i x, Y i (A i x) = A i (Y (i+1) x) - A i x
  ry : ∀ i x, R i (Y i (R i x)) = R i (Y i x)

variable {T}
namespace Ladder
variable (C : T.Ladder)

def h : T.Rise
  | 0 => C.k 0
  | i+1 => (C.k (i+1)).comp (1 - (C.k i).comp (C.D i))
def P : T.Top
  | 0 => 1 - (C.D 0).comp (C.k 0)
  | _+1 => 0

lemma short {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ_[p] U]
    [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [IsUltrametricDist U]
    (D : V →L[ℂ_[p]] U) (k : U →L[ℂ_[p]] V) (nd : ‖D‖ ≤ 1) (nk : ‖k‖ ≤ 1) :
    ‖1-D.comp k‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  apply (Mahler.op_ultra _ _).trans
  rw [norm_neg]
  exact max_le ContinuousLinearMap.norm_id_le
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (one_bound nd (norm_nonneg _) nk))

lemma h_norm (i : ℕ) : ‖C.h i‖ ≤ 1 := by
  cases i with
  | zero => exact C.nk 0
  | succ i =>
    rw [h]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (one_bound (C.nk _) (norm_nonneg _) (short _ _ (C.nk _) (C.nd _)))

lemma p_norm (i : ℕ) : ‖C.P i‖ ≤ 1 := by
  cases i with
  | zero => exact short _ _ (C.nd _) (C.nk _)
  | succ i => rw [P,norm_zero];norm_num

lemma h_d (t : ℕ) (x : T.V (t+1)) : C.h t (C.D t x) = C.k t (C.D t x) := by
  cases t with
  | zero => rfl
  | succ i =>
    rw [h,ContinuousLinearMap.comp_apply,sub_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,
      C.dd,map_zero,sub_zero]

lemma d_h (t : ℕ) (x : T.V (t+1)) :
    C.D (t+1) (C.h (t+1) x) = x - C.k t (C.D t x) := by
  rw [h,ContinuousLinearMap.comp_apply,sub_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply]
  exact C.cycle t _ (by rw [map_sub,C.dk,sub_self])

lemma hom (x : Sp p T.W) :
    T.down C.D (T.send C.h x) + T.send C.h (T.down C.D x) + T.diag C.P x = x := by
  suffices T.down C.D * T.send C.h + T.send C.h * T.down C.D + T.diag C.P = 1 from
    DFunLike.congr_fun this x
  apply T.ext
  rintro (_|i) y
  · rw [add_apply,add_apply,mul_apply_eq_comp,mul_apply_eq_comp,T.send_at,T.down_at,
      T.down_zero,map_zero,T.diag_at,P,sub_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,
      map_sub,h,one_apply_eq_self]
    abel
  rw [add_apply,add_apply,mul_apply_eq_comp,mul_apply_eq_comp,T.send_at,T.down_at,
    T.down_at,T.send_at,T.diag_at,C.h_d,C.d_h,P,zero_apply,map_zero,map_sub,one_apply_eq_self]
  abel

lemma kill (f : T.Walk) (x : Sp p T.W) : T.down f (T.diag C.P x) = 0 := by
  suffices T.down f * T.diag C.P = 0 from DFunLike.congr_fun this x
  apply T.ext
  rintro (_|i) y
  · rw [mul_apply_eq_comp,T.diag_at,T.down_zero,zero_apply]
  rw [mul_apply_eq_comp,T.diag_at,P,zero_apply,map_zero,map_zero,zero_apply]

lemma p_d (x : Sp p T.W) : T.diag C.P (T.down C.D x) = 0 := by
  suffices T.diag C.P * T.down C.D = 0 from DFunLike.congr_fun this x
  apply T.ext
  rintro (_|(_|i)) y
  · rw [mul_apply_eq_comp,T.down_zero,map_zero,zero_apply]
  · rw [mul_apply_eq_comp,T.down_at,T.diag_at,P,sub_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,
      C.dk,sub_self,map_zero,zero_apply]
  rw [mul_apply_eq_comp,T.down_at,T.diag_at,P,zero_apply,map_zero,zero_apply]

lemma sign_p (x : Sp p T.W) : T.sign (T.diag C.P x) = T.diag C.P x := by
  suffices T.sign * T.diag C.P = T.diag C.P from DFunLike.congr_fun this x
  apply T.ext
  rintro (_|i) y
  · rw [mul_apply_eq_comp,T.diag_at,T.sign_at,pow_zero,one_smul]
  rw [mul_apply_eq_comp,T.diag_at,P,zero_apply,map_zero,map_zero]

def frame : Frame p T.W where
  D := T.down C.D
  A := T.down C.A
  h := T.send C.h
  P := T.diag C.P
  R := T.diag C.R
  Y := T.diag C.Y
  G := T.sign
  nd := T.fold_norm (f:=C.D) (a:=1) (b:=0) C.nd
  na := T.fold_norm (f:=C.A) (a:=1) (b:=0) C.na
  nh := T.fold_norm (f:=C.h) (a:=0) (b:=1) C.h_norm
  np := T.fold_norm (f:=C.P) (a:=0) (b:=0) C.p_norm
  ng := T.sign_norm
  ny := T.fold_norm (f:=C.Y) (a:=0) (b:=0) C.ny
  hom := C.hom
  dp := C.kill _
  pd := C.p_d
  ap := C.kill _
  gd := T.sign_down _
  ga := T.sign_down _
  gh := T.sign_send _
  gg := T.sign_sq
  pg x := (T.sign_diag _ x).trans (C.sign_p x)
  gp := C.sign_p
  rg := T.sign_diag _
  yg := T.sign_diag _
  dd x := by
    suffices (T.down C.D)*(T.down C.D) = 0 from DFunLike.congr_fun this x
    apply T.ext
    rintro (_|(_|i)) y
    all_goals simp only [mul_apply_eq_comp,zero_apply,T.down_at,T.down_zero,map_zero,C.dd]

  da x := by
    suffices (T.down C.D)*(T.down C.A) = -((T.down C.A)*(T.down C.D)) from DFunLike.congr_fun this x
    apply T.ext
    rintro (_|(_|i)) y
    all_goals simp only [mul_apply_eq_comp,neg_apply,T.down_at,T.down_zero,map_zero,neg_zero,C.da,map_neg]

  aa x := by
    suffices (T.down C.A)*(T.down C.A) = 0 from DFunLike.congr_fun this x
    apply T.ext
    rintro (_|(_|i)) y
    all_goals simp only [mul_apply_eq_comp,zero_apply,T.down_at,T.down_zero,map_zero,C.aa]

  rd x := by
    suffices (T.diag C.R)*(T.down C.D) = (T.down C.D)*(T.diag C.R) from DFunLike.congr_fun this x
    apply T.ext
    rintro (_|i) y
    all_goals simp only [mul_apply_eq_comp,T.diag_at,T.down_at,T.down_zero,map_zero,C.rd]

  ra x := by
    suffices (T.diag C.R)*(T.down C.A) = (T.down C.A)*(T.diag C.R) from DFunLike.congr_fun this x
    apply T.ext
    rintro (_|i) y
    all_goals simp only [mul_apply_eq_comp,T.diag_at,T.down_at,T.down_zero,map_zero,C.ra]

  rr x := by
    suffices (T.diag C.R)*(T.diag C.R) = (T.diag C.R) from DFunLike.congr_fun this x
    apply T.ext
    rintro i y
    all_goals simp only [mul_apply_eq_comp,T.diag_at,C.rr]

  yd x := by
    suffices (T.diag C.Y)*(T.down C.D) = (T.down C.D)*(T.diag C.Y) from DFunLike.congr_fun this x
    apply T.ext
    rintro (_|i) y
    all_goals simp only [mul_apply_eq_comp,T.diag_at,T.down_at,T.down_zero,map_zero,C.yd]

  ya x := by
    suffices (T.diag C.Y)*(T.down C.A) = (T.down C.A)*(T.diag C.Y)-(T.down C.A) from DFunLike.congr_fun this x
    apply T.ext
    rintro (_|i) y
    all_goals simp only [mul_apply_eq_comp,sub_apply,T.diag_at,T.down_at,T.down_zero,map_zero,sub_zero,C.ya,map_sub]

  ry x := by
    suffices (T.diag C.R)*((T.diag C.Y)*(T.diag C.R)) = (T.diag C.R)*(T.diag C.Y) from DFunLike.congr_fun this x
    apply T.ext
    rintro i y
    all_goals simp only [mul_apply_eq_comp,T.diag_at,C.ry]


end Ladder
end Tower
end GammaProg.Interior
end
end

/- GradeY -/
section
noncomputable section
open Finset GammaDwork Equiv
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Interior Silent.Tate Digits
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

def charge (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) : Maps p A B t t :=
  (trim p A B t).comp (along p A B t) + (t:ℂ_[p]) • (1:Maps p A B t t)

variable {A}
omit [DecidableEq B] in
lemma charge_val (x : Sheet p A B t) :
    charge A p B t x = trim p A B t (along p A B t x) + (t:ℂ_[p]) • x := by
  rw [charge,add_apply,ContinuousLinearMap.comp_apply,smul_apply,one_apply_eq_self]

omit [DecidableEq B] in
lemma charge_norm (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype A] [Fintype B] (t : ℕ) :
    ‖charge A p B t‖ ≤ 1 := by
  apply (Mahler.op_ultra _ _).trans
  refine max_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (one_bound (trim_norm _ _ _ _) (norm_nonneg _) (along_norm _ _ _ _))) ?_
  rw [norm_smul]
  exact one_bound (IsUltrametricDist.norm_natCast_le_one _ _) (norm_nonneg _)
    ContinuousLinearMap.norm_id_le

omit [DecidableEq B] in
lemma center_trim (x : Sheet p A B t) :
    trim p A B t (along p A B t (trim p A B t x)) = trim p A B t (along p A B t x) := by
  cases t with
  | zero => simp only [along,sum_apply,map_sum,trim_pass]
  | succ t => rfl

lemma mid_shift (ht : t+1 ≤ Fintype.card B+1)
    (j : Option (Option B)) (i : Option B) (x : Sheet p A B (t+1)) :
    mulVar i (plain A hb S ht j x) = plain A hb S ht j (mulVar i x) +
      (if some i = j then plain A hb S ht j x else 0) := by
  have H := Drift.allRows_var A (Drift.translate p j) (step hb S ht j) i x
  change plain A hb S ht j (mulVar i x) = (1:ℂ_[p]) • mulVar i (plain A hb S ht j x) +
    Raw.shiftBy p j i • plain A hb S ht j x at H
  rw [H,one_smul,Raw.shiftBy]
  split <;> simp

lemma modelLane_charge (ht : t+1 ≤ Fintype.card B+1)
    (j : Option (Option B)) (x : Sheet p A B (t+1)) :
    charge A p B t (modelLane A hb S ht j x) = modelLane A hb S ht j (charge A p B (t+1) x) -
      (if j = none then modelLane A hb S ht j x else 0) := by
  have he : along p A B t (plain A hb S ht j x) =
      plain A hb S ht j (along p A B (t+1) x) + if j = none then 0 else plain A hb S ht j x := by
    simp only [along,sum_apply,map_sum,mid_shift hb S ht j,sum_add_distrib]
    cases j <;> simp
  have hf : modelLane A hb S ht j = (trim p A B t).comp (plain A hb S ht j) := rfl
  rw [charge_val,charge_val,hf,ContinuousLinearMap.comp_apply,center_trim,he,trim_pos,
    map_add,map_add,map_smul,Nat.cast_succ,add_smul,one_smul]
  split <;> simp only [map_zero,ContinuousLinearMap.comp_apply] <;> abel

lemma family_charge (b : ℂ_[p]) (t : ℕ) (i : Option B) (x : Sheet p A B (t+1)) :
    charge A p B t (scaled A hb S b t i x) =
      scaled A hb S b t i (charge A p B (t+1) x) +
        (scaled A hb S 0 t i x - scaled A hb S b t i x) := by
  by_cases ht : t+1 ≤ Fintype.card B+1
  · simp only [scaled_apply A hb S _ ht,map_sub,map_smul,modelLane_charge hb S ht,
      reduceCtorEq,↓reduceIte,sub_zero,zero_mul,zero_smul,smul_sub]
    abel
  simp only [scaled,dite_eq_right ht,zero_apply,map_zero,sub_zero,add_zero]

omit [Fintype A] [DecidableEq B] in
lemma all_reorder (σ : Perm A) (i : Option B) (x : Sheet p A B t) :
    reorder σ (mulVar i x) = mulVar i (reorder σ x) := by
  suffices h : ((reorder σ).comp (mulVar i) : Maps p A B t t) =
      (mulVar i).comp (reorder σ) from DFunLike.congr_fun h x
  apply ext_basis
  intro a m
  simp only [ContinuousLinearMap.comp_apply,mulVar,reorder_basis,shift_basis]

variable (e : A ≃ Fin d ⊕ Fin l)

omit [DecidableEq B] in
lemma charge_perm (σ : Perm A) (x : Sheet p A B t) :
    permute A p B t σ (charge A p B t x) = charge A p B t (permute A p B t σ x) := by
  rw [charge_val,charge_val,map_add,map_smul,← ContinuousLinearMap.comp_apply,
    descend_permute,permute,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,center_trim]
  simp only [along,sum_apply,map_sum,all_reorder]

omit [DecidableEq B] in
lemma charge_proj (x : Sheet p A B t) :
    project e p B t (charge A p B t x) = charge A p B t (project e p B t x) := by
  simp only [project,Nuclear.average_apply,acting_apply,map_smul,map_sum,charge_perm]

variable [LinearOrder (Option B)]

lemma across_small {I J : Type} [Fintype I] {M : Rank.Tate.Ball p J →L[ℂ_[p]] Rank.Tate.Ball p J}
    (hm : ‖M‖ ≤ 1) : ‖across (I:=I) M‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (WeightedC0.norm_le_iff (norm_nonneg _)).mpr
  rintro ⟨i,a⟩
  rw [← get_apply i,get_across]
  have hg : ‖get i x‖ ≤ ‖x‖ := (WeightedC0.norm_le_iff (norm_nonneg _)).mpr
    fun j => x.term_le_norm (i,j)
  exact ((M (get i x)).term_le_norm a).trans ((Splice.stiff hm _).trans hg)

abbrev sCharge (A : Type) [Fintype A] (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) :
    Rank.Tate.Ball p (Letters B A t) →L[ℂ_[p]] Rank.Tate.Ball p (Letters B A t) :=
  charge A p B t

abbrev dCharge (A : Type) [Fintype A] (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B]
    [LinearOrder (Option B)] (t : ℕ) :=
  across (I:=Face (Option B) t) (sCharge A p B t)

lemma charge_edge (b : ℂ_[p]) (I : Face (Option B) t) (i : Option B)
    (x : Rank.Tate.Ball p (Room A B (t+1))) :
    sCharge A p B t ((family hb S e b).edge I i x) =
      (family hb S e b).edge I i (dCharge A p B (t+1) x) +
      ((family hb S e 0).edge I i x - (family hb S e b).edge I i x) := by
  by_cases hi : i ∈ I.val
  · rw [Data.edge_in _ _ _ hi,Data.edge_in _ _ _ hi,Data.edge_in _ _ _ hi,map_zero,
      sub_zero,add_zero]
  rw [Data.edge_out _ _ _ hi,Data.edge_out _ _ _ hi,Data.edge_out _ _ _ hi,
    dCharge,get_across,map_smul,← smul_sub,← smul_add]
  apply congrArg (fun z : Rank.Tate.Ball p (Letters B A t) => Fiber.Koszul.parity ℂ_[p] i I.val • z)
  exact family_charge hb S b t i (get (above I i hi) x)

lemma whole_charge (b : ℂ_[p]) (t : ℕ) (x : Rank.Tate.Ball p (Room A B (t+1))) :
    dCharge A p B t ((family hb S e b).lower t x) =
      (family hb S e b).lower t (dCharge A p B (t+1) x) +
      ((family hb S e 0).lower t x - (family hb S e b).lower t x) := by
  apply Flat.ext
  intro I
  rw [dCharge,get_across,map_add,map_sub,Data.lower_apply,Data.lower_apply,Data.lower_apply,map_sum]
  simp only [charge_edge hb S e b,sum_add_distrib,sum_sub_distrib]

lemma delta_charge (t : ℕ) (x : Rank.Tate.Ball p (Room A B (t+1))) :
    dCharge A p B t (delta hb S e t x) =
      delta hb S e t (dCharge A p B (t+1) x) - delta hb S e t x := by
  have he := whole_charge hb S e 1 t x
  rw [family_one] at he
  rw [delta,sub_apply,map_sub,he,whole_charge,sub_apply,sub_self,add_zero]
  abel

lemma comm_proj (b : ℂ_[p]) (t : ℕ) (x : Rank.Tate.Ball p (Room A B t)) :
    (family hb S e b).fullProj t (dCharge A p B t x) =
    dCharge A p B t ((family hb S e b).fullProj t x) := by
  apply Flat.ext
  intro I
  rw [dCharge,Data.project,get_across,get_across,Data.project]
  exact charge_proj e _
end Stage
end GpFruit
end
end

/- Levels -/
section
noncomputable section
open Finset GammaDwork Equiv
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Interior Silent.Tate Digits
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

variable {A} [LinearOrder (Option B)] (e : A ≃ Fin d ⊕ Fin l)

def storey : Tower p where
  X t := ((family hb S e 0).fullStage t).raw
  N := Fintype.card (Option B)
  empty t ht x := by
    apply WeightedC0.ext
    intro j
    exact (ht.not_ge (j.1.property ▸ card_le_univ j.1.val)).elim

lemma delta_proj (i : ℕ) (x : Rank.Tate.Ball p (Room A B (i+1))) :
    (family hb S e 0).fullProj i (delta hb S e i x) =
      delta hb S e i ((family hb S e 0).fullProj (i+1) x) := by
  have ht := (modelStill e hb S).lower_proj i x
  change (family hb S e 0).fullProj i ((modelStill e hb S).lower i x) =
    (modelStill e hb S).lower i ((family hb S e 0).fullProj (i+1) x) at ht
  rw [delta,sub_apply,map_sub,Data.lower_proj,ht,sub_apply]

lemma y_proj (i : ℕ) (x : Rank.Tate.Ball p (Room A B i)) :
    (family hb S e 0).fullProj i (dCharge A p B i ((family hb S e 0).fullProj i x)) =
      (family hb S e 0).fullProj i (dCharge A p B i x) := by
  rw [comm_proj,comm_proj]
  exact congrArg (dCharge A p B i) (((family hb S e 0).fullStage i).idem x)

def ladder : (storey hb S e).Ladder where
  D := (family hb S e 0).lower
  A := delta hb S e
  k := backD hb S e
  R := (family hb S e 0).fullProj
  Y := dCharge A p B
  nd i := (contract hb S e i).nE
  na i := delta_norm hb S e i
  nk i := (contract hb S e i).nk
  ny i := across_small (M:=sCharge A p B i) (charge_norm _ _ _ _)
  dd i x := (contract hb S e i).sq x
  da i x := eq_neg_of_add_eq_zero_left ((delta_square hb S e i x).1)
  aa i x := (delta_square hb S e i x).2
  dk i x := (contract hb S e i).split.fix x
  cycle i x hx := by
    have h := (contract hb S e i).hom x
    erw [hx,map_zero,add_zero] at h
    exact (congrArg (fun y => (family hb S e 0).lower (i+1) (backD hb S e (i+1) y)) h.symm).trans
      (((contract hb S e (i+1)).split.fix _).trans h)
  rd i x := (family hb S e 0).lower_proj i x
  ra i x := delta_proj hb S e i x
  rr i x := ((family hb S e 0).fullStage i).idem x
  yd i x := by
    have h := whole_charge hb S e 0 i x
    rw [sub_self,add_zero] at h
    exact h
  ya i x := delta_charge hb S e i x
  ry i x := y_proj hb S e i x
end Stage
end GpFruit
end
end
