import Conjectures.Goldbach.DswStepGammaProgression.Levels

/- Lowest -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block

namespace Tower.Ladder
variable {T : Tower p} (C : T.Ladder)

lemma first (x : T.V 0) :
    C.frame.Z (T.join 0 x) = C.frame.P (T.join 0 (C.R 0 x)) := by
  change C.frame.P (C.frame.R (C.frame.P _)) = _
  rw [C.frame.pr _ (T.down_zero C.D x)]
  exact congrArg C.frame.P (T.diag_at C.R 0 x)

lemma first_kill (x : T.V 1) : C.frame.Z (T.join 0 (C.D 0 x)) = 0 := by
  rw [C.first,C.rd,← T.down_at]
  exact C.frame.pd _

lemma concentrated (x : Sp p T.W) : C.frame.Z (T.join 0 (T.get 0 x)) = C.frame.Z x := by
  suffices C.frame.P.comp ((T.join 0).comp (T.get 0)) = C.frame.P by
    change C.frame.P (C.frame.R (C.frame.P _)) = C.frame.P (C.frame.R (C.frame.P _))
    rw [show C.frame.P (T.join 0 (T.get 0 x)) = C.frame.P x from DFunLike.congr_fun this x]
  apply T.ext
  rintro (_|i) y
  · rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,Tower.get,Tower.join,pull_push]
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  have hg : T.get 0 (T.join (i+1) y) = 0 := pull_push_other T.X (by omega) _
  rw [hg,map_zero,map_zero]
  change 0 = T.diag C.P _
  rw [T.diag_at,P,zero_apply,map_zero]

end Tower.Ladder
end GammaProg.Interior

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

def toLowest : Sheet p A B 0 →L[ℂ_[p]] Sp p (storey hb S e).W :=
  (ladder hb S e).frame.Z.comp (((storey hb S e).join 0).comp (put (origin (Option B))))

lemma lowest_witness : Witness e hb S 0 (toLowest hb S e) := by
  have hp (x : Sheet p A B 0) (hx : project e p B 0 x = 0) : toLowest hb S e x = 0 := by
    change (ladder hb S e).frame.Z ((storey hb S e).join 0 (put (origin (Option B)) x)) = 0
    refine ((ladder hb S e).first (put (origin (Option B)) x)).trans ?_
    have hz : (ladder hb S e).R 0 (put (origin (Option B)) x) = 0 :=
      (family hb S e 0).project_origin x hx
    rw [hz,map_zero,map_zero]
  refine ⟨hp,?_⟩
  intro i x
  rw [Pi.zero_apply,zero_smul]
  have hk (y : Sheet p A B 0) : toLowest hb S e (trim p A B 0 y) = toLowest hb S e y := by
    rw [← sub_eq_zero,← map_sub]
    apply hp
    rw [map_sub,project_trim,sub_self]
  obtain ⟨u,hu⟩ := (family hb S e 0).edge_origin i x
  have he := (ladder hb S e).first_kill u
  have he' : toLowest hb S e (scaled A hb S 0 0 i x) = 0 := by
    change (ladder hb S e).frame.Z ((storey hb S e).join 0
      (put (origin (Option B)) ((family hb S e 0).D 0 i x))) = 0
    rw [← hu]
    exact he
  rw [origin_step A hb S (Nat.succ_le_succ (Nat.zero_le _))] at he'
  exact (hk _).symm.trans he'

variable {r : ℕ} [LinearOrder A] (e' : A ≃ Fin d ⊕ Fin (r-d))

lemma lowest_bound (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B) :
    Nuclear.Within (ladder hb S e').frame.Z.toLinearMap.range
      (Ranks.row (Fintype.card B+1) d (r-(Fintype.card B+1))) := by
  apply ((lowest_witness hb S e').at_zero hr hd).sub
  rintro _ ⟨x,rfl⟩
  let y : Rank.Tate.Ball p (Room A B 0) := (storey hb S e').get 0 x
  refine ⟨get (origin (Option B)) y,?_⟩
  change (ladder hb S e').frame.Z ((storey hb S e').join 0 (put _ (get _ y))) = _
  rw [Data.put_origin]
  exact (ladder hb S e').concentrated x
end Stage
end GpFruit
end
end

/- Crops -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block

namespace Tower.Ladder
variable {T : Tower p} (C : T.Ladder)

structure Crop (M : T.Top) : Prop where
  norm : ∀ t, ‖M t‖ ≤ 1
  idem : ∀ t x, M t (M t x) = M t x
  d : ∀ t x, M (t+1) x = x → M t (C.D t x) = C.D t x
  a : ∀ t x, M (t+1) x = x → M t (C.A t x) = C.A t x
  k : ∀ t x, M t x = x → M (t+1) (C.k t x) = C.k t x

variable {C} {M : T.Top}
open Frame

lemma Crop.steps (c : C.Crop M) (L : T.Walk)
    (h : ∀ t x, M (t+1) x = x → M t (L t x) = L t x) :
    Preserves (T.down L) (T.diag M) := by
  apply T.ext
  rintro (_|i) x
  · change T.diag M (T.down L (T.diag M _)) = T.down L (T.diag M _)
    rw [T.diag_at,T.down_zero,map_zero]
  change T.diag M (T.down L (T.diag M _)) = T.down L (T.diag M _)
  rw [T.diag_at,T.down_at,T.diag_at,h _ _ (c.idem _ _)]

lemma Crop.h (c : C.Crop M) (t : ℕ) (x : T.V t) (hx : M t x = x) :
    M (t+1) (C.h t x) = C.h t x := by
  cases t with
  | zero => exact c.k 0 x hx
  | succ i =>
    rw [Ladder.h,ContinuousLinearMap.comp_apply]
    apply c.k
    rw [sub_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,map_sub,hx,c.k _ _ (c.d _ _ hx)]

lemma Crop.P (c : C.Crop M) (t : ℕ) (x : T.V t) (hx : M t x = x) :
    M t (C.P t x) = C.P t x := by
  cases t with
  | zero =>
    rw [Ladder.P,sub_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,map_sub,hx,
      c.d _ _ (c.k _ _ hx)]
  | succ i => rw [Ladder.P,zero_apply,map_zero]

lemma Crop.stable (c : C.Crop M) : C.frame.Stable (T.diag M) where
  small := T.fold_norm (f:=M) (a:=0) (b:=0) c.norm
  idem := by
    apply T.ext
    intro t x
    change T.diag M (T.diag M _) = _
    rw [T.diag_at,T.diag_at,c.idem]
  hd := c.steps C.D c.d
  ha := c.steps C.A c.a
  hg := by
    apply T.ext
    intro t x
    change T.diag M (T.sign (T.diag M _)) = T.sign (T.diag M _)
    rw [T.diag_at,T.sign_at,map_smul,T.diag_at,c.idem]
  hh := by
    apply T.ext
    intro t x
    change T.diag M (T.send C.h (T.diag M _)) = T.send C.h (T.diag M _)
    rw [T.diag_at,T.send_at,T.diag_at,c.h _ _ (c.idem _ _)]
  hp := by
    apply T.ext
    intro t x
    change T.diag M (T.diag C.P (T.diag M _)) = T.diag C.P (T.diag M _)
    rw [T.diag_at,T.diag_at,T.diag_at,c.P _ _ (c.idem _ _)]

end Tower.Ladder
end GammaProg.Interior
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

def crop (n : ℕ) : (storey hb S e).Top := fun t => cutoff p A B t n

lemma starts (t n : ℕ) :
    (cutoff p A B t n).comp (((family hb S e 0).lower t).comp (cutoff p A B (t+1) n)) =
      ((family hb S e 0).lower t).comp (cutoff p A B (t+1) n) := by
  rw [← base_eq]
  exact (initial A B (t+1)).bounded (initial A B t) (A:=baseD hb S e t) (Body.lower _ _) n

lemma carry_fix {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ_[p] U]
    [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] {P : U →L[ℂ_[p]] U} {Q : V →L[ℂ_[p]] V}
    {X : U →L[ℂ_[p]] V} (he : Q.comp (X.comp P) = X.comp P) (x : U) (hx : P x = x) :
    Q (X x) = X x := by
  simpa only [ContinuousLinearMap.comp_apply,hx] using DFunLike.congr_fun he x

lemma crop_valid (n : ℕ) : (ladder hb S e).Crop (crop hb S e n) where
  norm t := (initial A B t).mask_norm p n
  idem t x := DFunLike.congr_fun ((initial A B t).idem p n) x
  d t x hx := carry_fix (starts hb S e t n) x hx
  a t x hx := carry_fix (limit_delta hb S e t n) x hx
  k t x hx := carry_fix
    ((initial A B t).bounded (initial A B (t+1)) (chosen hb S e t).falls.lower n) x hx
end Stage
end GpFruit
end
end

/- Seeds -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block

namespace Frame
variable (F : Frame p w)

lemma trunc_atom (s : Finset I) (i : I) :
    truncProj s (atom p w i) = if i ∈ s then atom p w i else 0 := by
  apply WeightedC0.ext
  intro j
  by_cases hi : i ∈ s <;> by_cases hj : j = i <;>
    simp [hi,hj,truncProj_apply,atom,WeightedC0.single]

lemma trunc_finite (s : Finset I) :
    FiniteDimensional ℂ_[p] (truncProj (p:=p) (w:=w) s).toLinearMap.range := by
  let U := (truncProj (p:=p) (w:=w) s).toLinearMap.range
  let r : U →ₗ[ℂ_[p]] (s → ℂ_[p]) :=
    ⟨⟨fun x i => x.val i.val,fun _ _ => rfl⟩, fun _ _ => rfl⟩
  apply FiniteDimensional.of_injective r
  rintro ⟨x,a,rfl⟩ ⟨y,b,rfl⟩ he
  apply Subtype.ext
  apply WeightedC0.ext
  intro i
  by_cases hi : i ∈ s
  · exact congrFun he ⟨i,hi⟩
  change truncProj s a i = truncProj s b i
  simp [hi]

lemma trunc_cross (s : Finset I) (t : Finset J) :
    kron (truncProj (p:=p) (w:=w) s) (truncProj (w:=v) t) = truncProj (s ×ˢ t) := by
  apply ext_single
  rintro ⟨i,j⟩
  change kron _ _ (atom p (cross w v) (i,j)) = truncProj _ (atom p (cross w v) (i,j))
  rw [on_atom,trunc_atom,trunc_atom,trunc_atom]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ t <;>
    simp [hi,hj,pair_atom] <;> apply WeightedC0.ext <;> intro k <;> simp [pair_apply]

structure Seeds (F : Frame p w) : Prop where
  base : FiniteDimensional ℂ_[p] F.Base
  extend : ∀ s : Finset I, ∃ t, s ⊆ t ∧ F.Stable (truncProj t)

variable {F} {L : Frame p v}

theorem Seeds.prod (f : F.Seeds) (l : L.Seeds) : (F.product L).Seeds where
  base := F.product_base L f.base l.base
  extend s := by
    obtain ⟨t,ht,ft⟩ := f.extend (s.image Prod.fst)
    obtain ⟨u,hu,lu⟩ := l.extend (s.image Prod.snd)
    refine ⟨t ×ˢ u,fun i hi => mem_product.mpr
      ⟨ht (mem_image_of_mem _ hi),hu (mem_image_of_mem _ hi)⟩,?_⟩
    simpa only [trunc_cross] using ft.tensor lu

lemma Seeds.ready (h : F.Seeds) (A : Arrow p v w) (ha : IsNuclear A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Endo p w, F.Stable P ∧ ‖A - P.comp A‖ ≤ ε ∧
      Available fun f : Scene p => Gate f.W (F.A.comp F.h) P := by
  let s := (Filter.eventually_cofinite.mp (ha.eventually (gt_mem_nhds hε))).toFinset
  obtain ⟨t,ht,hs⟩ := h.extend s
  refine ⟨truncProj t,hs,?_,hs.access (trunc_finite t)⟩
  apply norm_sub_truncProj_comp_le _ _ hε.le
  intro i hi
  by_contra hh
  exact hi (ht (by simpa [s] using not_lt.mpr (le_of_not_ge hh)))

end Frame

namespace Tower
variable (T : Tower p)

lemma cut_diag (s : ∀ t, Finset (T.X t).index) :
    T.diag (fun t => truncProj (s t)) = truncProj ((range (T.N+1)).sigma s) := by
  apply ext_single
  rintro ⟨t,i⟩
  have hi : t ≤ T.N := by
    by_contra! h
    have he := T.empty t h (atom p (T.X t).weight i)
    have hn := congrArg (fun a : T.V t => a i) he
    simp [atom,WeightedC0.single] at hn
  change T.diag _ (atom p T.W ⟨t,i⟩) = truncProj _ (atom p T.W ⟨t,i⟩)
  rw [Frame.trunc_atom,atom,← push_single]
  change T.diag _ (T.join t (atom p (T.X t).weight i)) = _
  rw [T.diag_at,Frame.trunc_atom]
  simp only [mem_sigma,mem_range,Nat.lt_succ_iff,hi,true_and]
  split <;> simp [atom,join]

end Tower
end GammaProg.Interior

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

def picks (n t : ℕ) : Finset ((storey hb S e).X t).index := ((initial A B t).cut n).low

lemma picks_eq (n : ℕ) (t : ℕ) : crop hb S e n t = truncProj (picks hb S e n t) := by
  change (initial A B t).mask p n = truncProj ((initial A B t).cut n).low
  apply ContinuousLinearMap.ext
  intro x
  apply WeightedC0.ext
  intro i
  rw [truncProj_apply,Floor.mask,GpFruit.Cut.mask_val,((initial A B t).cut n).mem,Floor.value]

variable {r : ℕ} [LinearOrder A] (e' : A ≃ Fin d ⊕ Fin (r-d))

lemma sown (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B) :
    (ladder hb S e').frame.Seeds where
  base := (lowest_bound hb S e' hr hd).1
  extend s := by
    let T := storey hb S e'
    let a (k : Block.tags T.X) : ℕ := (initial A B k.1).height k.2
    let n := s.sup a
    refine ⟨(range (T.N+1)).sigma (picks hb S e' n),?_,?_⟩
    · rintro ⟨t,j⟩ hj
      apply mem_sigma.mpr
      refine ⟨mem_range.mpr ?_,?_⟩
      · change t < Fintype.card (Option B) + 1
        exact Nat.lt_succ_of_le (j.1.property ▸ card_le_univ j.1.val)
      change j ∈ ((initial A B t).cut n).low
      apply (((initial A B t).cut n).mem _).mpr
      exact le_trans (le_of_eq ((initial A B t).value n j)) (le_sup (f:=a) hj)
    have he : crop hb S e' n = fun t => truncProj (picks hb S e' n t) :=
      funext (picks_eq hb S e' n)
    have hs := (crop_valid hb S e' n).stable
    rw [he,Tower.cut_diag] at hs
    exact hs
end Stage
end GpFruit
end
end

/- The degree-zero comparison uses the original finite filtrations. The analytic family
   uses a perturbed differential at zero and a bounded perturbation of its splitting. -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p : ℕ} [Fact p.Prime] {I J K : Type} {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}

def Close (X Y : Arrow p w v) := ‖X-Y‖ ≤ 1/2
namespace Close
variable {X Y : Arrow p w v} {A B : Arrow p v u}

lemma same (X : Arrow p w v) : Close X X := by simp [Close]
lemma symm (h : Close X Y) : Close Y X := by rwa [Close,norm_sub_rev]
lemma apply (h : Close X Y) (x : Sp p w) : ‖X x - Y x‖ ≤ 1/2 * ‖x‖ :=
  (X-Y).le_of_opNorm_le h x

lemma of_apply (h : ∀ x, ‖X x - Y x‖ ≤ 1/2 * ‖x‖) : Close X Y :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) h

lemma norm (h : Close X Y) (hy : ‖Y‖ ≤ 1) : ‖X‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,← sub_add_cancel (X x) (Y x)]
  exact (WeightedC0.norm_add_le_max _ _).trans (max_le
    ((h.apply x).trans (mul_le_of_le_one_left (norm_nonneg _) (by norm_num))) (stiff hy _))

lemma comp (a : Close A B) (x : Close X Y) (ha : ‖A‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    Close (A.comp X) (B.comp Y) := by
  apply of_apply
  intro z
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← sub_add_sub_cancel (A (X z)) (A (Y z)) (B (Y z)),← map_sub]
  exact (WeightedC0.norm_add_le_max _ _).trans (max_le ((stiff ha _).trans (x.apply z))
    ((a.apply _).trans (mul_le_mul_of_nonneg_left (stiff hy _) (by norm_num))))

lemma sub {X' Y' : Arrow p w v} (x : Close X Y) (x' : Close X' Y') :
    Close (X-X') (Y-Y') := by
  apply of_apply
  intro z
  rw [sub_apply,sub_apply,sub_sub_sub_comm]
  exact (Splice.nonarch _ _).trans (max_le (x.apply _) (x'.apply _))

lemma plus {X' Y' : Arrow p w v} (x : Close X Y) (x' : Close X' Y') :
    Close (X+X') (Y+Y') := by
  apply of_apply
  intro z
  rw [add_apply,add_apply,add_sub_add_comm]
  exact (WeightedC0.norm_add_le_max _ _).trans (max_le (x.apply _) (x'.apply _))

lemma change (h : Close X Y) (k : Arrow p v w) (hk : ‖k‖ ≤ 1) :
    ∃ V : Endo p v, ‖V‖ ≤ 1 ∧ (∀ z, V z + (X-Y) (k (V z)) = z) ∧
      (∀ z, V (z + (X-Y) (k z)) = z) ∧ Close V 1 := by
  let U := (X-Y).comp k
  have hu : ‖U‖ ≤ 1/2 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hk).trans h)
  obtain ⟨g,he,_,hl,hn⟩ := neumann_isUnit_ultra U (lt_of_le_of_lt hu (by norm_num))
    WeightedC0.norm_add_le_max
  have hg (x) : g x = x + (X-Y) (k x) := DFunLike.congr_fun he x
  have ha (x) : g.symm x + (X-Y) (k (g.symm x)) = x := (hg _).symm.trans (g.apply_symm_apply x)
  refine ⟨g.symm.toContinuousLinearMap,hn,ha,fun x => ?_,of_apply fun x => ?_⟩
  · rw [← hg]
    exact g.symm_apply_apply x
  change ‖g.symm x - x‖ ≤ _
  rw [norm_sub_rev,show x - g.symm x = U (g.symm x) from sub_eq_iff_eq_add'.mpr (ha x).symm]
  exact (U.le_of_opNorm_le hu _).trans (mul_le_mul_of_nonneg_left (hl x) (by norm_num))

end Close
namespace Tower
variable {T : Tower p}

lemma fold_close {a b : ℕ} {f g : T.Step a b} (h : ∀ t, Close (f t) (g t)) :
    Close (T.fold f) (T.fold g) := by
  apply Close.of_apply
  intro x
  rw [fold,fold,sum_apply,sum_apply,← sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro t _
  simp only [ContinuousLinearMap.comp_apply,← map_sub]
  exact (stiff (T.jnorm _) _).trans (((h t).apply _).trans
    (mul_le_mul_of_nonneg_left (stiff (T.gnorm _) _) (by norm_num)))

namespace Ladder
variable (C : T.Ladder) (D : T.Walk)

structure Adjustment where
  V : T.Top
  norm : ∀ i, ‖V i‖ ≤ 1
  right : ∀ i z, V i z + (D i-C.D i) (C.k i (V i z)) = z
  left : ∀ i z, V i (z + (D i-C.D i) (C.k i z)) = z
  near : ∀ i, Close (V i) 1

theorem adjust (h : ∀ i, Close (D i) (C.D i)) : Nonempty (C.Adjustment D) := by
  choose V hn hr hl hc using fun i => (h i).change (C.k i) (C.nk i)
  exact ⟨⟨V,hn,hr,hl,hc⟩⟩

variable {C D}
namespace Adjustment
variable (U : C.Adjustment D)

def back : T.Rise := fun t => (C.k t).comp (U.V t)
lemma near_back (i : ℕ) : Close (U.back i) (C.k i) := by
  apply Close.of_apply
  intro x
  change ‖C.k i (U.V i x) - C.k i x‖ ≤ _
  rw [← map_sub]
  exact (stiff (C.nk i) _).trans ((U.near i).apply x)

def remnant (i : ℕ) : T.Hom i i := 1 - (D i).comp (U.back i)

lemma remnant_eq (i : ℕ) (z : T.V i) :
    U.remnant i z = U.V i z - C.D i (C.k i (U.V i z)) := by
  have h := U.right i z
  rw [sub_apply] at h
  rw [remnant,sub_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,back,
    ContinuousLinearMap.comp_apply]
  conv_lhs => lhs; rw [← h]
  abel


lemma kill_k (i : ℕ) (z : T.V (i+1)) :
    U.remnant i (D i (C.k i (C.D i z))) = 0 := by
  rw [U.remnant_eq]
  have he := U.left i (C.D i z)
  rw [sub_apply,C.dk,add_sub_cancel] at he
  rw [he,C.dk,sub_self]

lemma split (hd : ∀ i, Close (D i) (C.D i)) (sq : ∀ i x, D i (D (i+1) x) = 0)
    (i : ℕ) (z : T.V (i+1)) : D i (U.back i (D i z)) = D i z := by
  let E := (U.remnant i).comp (D i)
  have h (x : T.V (i+1)) : ‖E x‖ ≤ (‖E‖ * (1/2)) * ‖x‖ := by
    let y := x - C.k i (C.D i x)
    have hy : C.D i y = 0 := by rw [show y = _ - _ from rfl,map_sub,C.dk,sub_self]
    have ht : ‖y‖ ≤ ‖x‖ := (Splice.nonarch _ _).trans
      (max_le le_rfl ((stiff (C.nk i) _).trans (stiff (C.nd i) _)))
    have he : E x = E ((C.D (i+1) - D (i+1)) (C.k (i+1) y)) := by
      rw [sub_apply,C.cycle i y hy,map_sub]
      have he₁ : E (D (i+1) (C.k (i+1) y)) = 0 := by
        unfold E
        rw [ContinuousLinearMap.comp_apply,sq,map_zero]
      rw [he₁,sub_zero,show y = _ - _ from rfl,map_sub,show E (C.k i (C.D i x)) = 0
        from U.kill_k i x,sub_zero]
    calc
      ‖E x‖ = _ := congrArg (fun a => ‖a‖) he
      _ ≤ _ := E.le_opNorm _
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (((hd _).symm.apply _).trans
          (mul_le_mul_of_nonneg_left ((stiff (C.nk _) _).trans ht) (by norm_num))) (norm_nonneg _)
  have hl := E.opNorm_le_bound (by positivity : 0 ≤ ‖E‖ * (1/2)) h
  have he : E = 0 := norm_eq_zero.mp (by linarith [norm_nonneg E])
  have hh : D i z - D i (U.back i (D i z)) = 0 := DFunLike.congr_fun he z
  exact (sub_eq_zero.mp hh).symm

lemma cycle (hd : ∀ i, Close (D i) (C.D i)) (sq : ∀ i x, D i (D (i+1) x) = 0)
    (i : ℕ) (z : T.V (i+1)) (hz : D i z = 0) : D (i+1) (U.back (i+1) z) = z := by
  let y := U.remnant (i+1) z
  have hy : D i y = 0 := by
    change D i (z - D (i+1) (U.back (i+1) z)) = 0
    rw [map_sub,sq,hz,sub_zero]
  have h0 : C.D (i+1) (C.k (i+1) y) = 0 := by
    rw [show y = U.remnant _ _ from rfl,remnant_eq,map_sub,map_sub,C.dk,sub_self]
  have hx : C.D i (y - C.k i (C.D i y)) = 0 := by rw [map_sub,C.dk,sub_self]
  have he := C.cycle i _ hx
  rw [map_sub,map_sub,h0] at he
  have h1 : ‖C.k i (C.D i y)‖ ≤ 1/2 * ‖y‖ := by
    have hh := (hd i).symm.apply y
    rw [hy,sub_zero] at hh
    exact (stiff (C.nk _) _).trans hh
  have h2 : ‖y‖ ≤ 1/2 * ‖y‖ := by
    have eq : y = C.k i (C.D i y) - C.D (i+1) (C.k (i+1) (C.k i (C.D i y))) := by
      rw [zero_sub] at he
      exact (sub_eq_iff_eq_add.mp he.symm).trans (by abel)
    conv_lhs => rw [eq]
    exact (Splice.nonarch _ _).trans (max_le h1 ((stiff (C.nd _) _).trans
      ((stiff (C.nk _) _).trans h1)))
  have hh : y = 0 := norm_eq_zero.mp (by linarith [norm_nonneg y])
  exact (sub_eq_zero.mp hh).symm

end Adjustment
end Ladder
end Tower
end GammaProg.Interior
end
end

section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Interior.Tower.Ladder
open GammaProg.Joint
variable {p : ℕ} [Fact p.Prime] {T : Tower p} (C : T.Ladder)

def revise (D A : T.Walk)
    (hd : ∀ t, Close (D t) (C.D t)) (ha : ∀ t, Close (A t) (C.A t))
    (dd : ∀ i x, D i (D (i+1) x) = 0)
    (da : ∀ i x, D i (A (i+1) x) = -A i (D (i+1) x))
    (aa : ∀ i x, A i (A (i+1) x) = 0)
    (rd : ∀ i x, C.R i (D i x) = D i (C.R (i+1) x))
    (ra : ∀ i x, C.R i (A i x) = A i (C.R (i+1) x))
    (yd : ∀ i x, C.Y i (D i x) = D i (C.Y (i+1) x))
    (ya : ∀ i x, C.Y i (A i x) = A i (C.Y (i+1) x) - A i x) : T.Ladder where
  D := D
  A := A
  k := (Classical.choice (C.adjust D hd)).back
  R := C.R
  Y := C.Y
  nd i := (hd i).norm (C.nd i)
  na i := (ha i).norm (C.na i)
  nk i := ((Classical.choice (C.adjust D hd)).near_back i).norm (C.nk i)
  ny := C.ny
  dd := dd
  da := da
  aa := aa
  dk := (Classical.choice (C.adjust D hd)).split hd dd
  cycle := (Classical.choice (C.adjust D hd)).cycle hd dd
  rd := rd
  ra := ra
  rr := C.rr
  yd := yd
  ya := ya
  ry := C.ry
end GammaProg.Interior.Tower.Ladder
end
end

/- Variant -/
section
-- Adapted from DswStepPerturbedSawinSum by @xiao-qiu-qiu 10423e4295.

noncomputable section
open Finset GammaDwork Equiv GammaProg.RH GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Stage.Deformed
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

def scaled (b : ℂ_[p]) (t : ℕ) (i : Option B) : Maps p A B (t+1) t :=
  if ht : t+1 ≤ Fintype.card B+1 then
    lane A hb S ht (some i) - (b * S.scalar i) • lane A hb S ht none
  else 0

lemma scaled_apply (b : ℂ_[p]) (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Sheet p A B (t+1)) :
    scaled A hb S b t i x =
      lane A hb S ht (some i) x - (b * S.scalar i) • lane A hb S ht none x := by
  rw [scaled,dite_eq_left ht]
  rfl

theorem scaled_comm (b : ℂ_[p]) (t : ℕ) (i j : Option B) (x : Sheet p A B (t+2)) :
    scaled A hb S b t i (scaled A hb S b (t+1) j x) = scaled A hb S b t j (scaled A hb S b (t+1) i x) := by
  by_cases ht : t+2 ≤ Fintype.card B+1
  · have hl : t+1 ≤ Fintype.card B+1 := by omega
    simp only [scaled_apply A hb S b hl,scaled_apply A hb S b ht,map_sub,map_smul,smul_sub]
    rw [lane_comm A hb S ht (some i) (some j),lane_comm A hb S ht (some i) none,
      lane_comm A hb S ht none (some j),smul_comm (b * S.scalar i) (b * S.scalar j)]
    abel
  have he (k) : scaled A hb S b (t+1) k = 0 := dite_eq_right ht
  rw [he,he,zero_apply,map_zero,map_zero]

lemma scaled_perm (b : ℂ_[p]) (t : ℕ) (i : Option B) (σ : Perm A) (x : Sheet p A B (t+1)) :
    permute A p B t σ (scaled A hb S b t i x) =
      scaled A hb S b t i (permute A p B (t+1) σ x) := by
  by_cases ht : t+1 ≤ Fintype.card B+1
  · rw [scaled_apply A hb S b ht,scaled_apply A hb S b ht,map_sub,map_smul,lane_perm,lane_perm]
  simp [scaled,ht]


lemma origin_step (ht : t+1 ≤ Fintype.card B+1) (i : Option B) :
    scaled A hb S 0 t i = lane A hb S ht (some i) := by
  rw [scaled,dite_eq_left ht,zero_mul,zero_smul,sub_zero]

lemma affine (b : ℂ_[p]) (t : ℕ) (i : Option B) :
    scaled A hb S b t i = scaled A hb S 0 t i -
      b • (scaled A hb S 0 t i - diff A hb S t i) := by
  by_cases ht : t+1 ≤ Fintype.card B+1
  · rw [origin_step A hb S ht,scaled,dite_eq_left ht,diff,dite_eq_left ht,sub_sub_cancel,mul_smul]
  simp only [scaled,diff,dite_eq_right ht,sub_zero,smul_zero]

variable {A} [LinearOrder (Option B)] (e : A ≃ Fin d ⊕ Fin l)

lemma scaled_proj (b : ℂ_[p]) (t : ℕ) (i : Option B) (x : Sheet p A B (t+1)) :
    project e p B t (scaled A hb S b t i x) = scaled A hb S b t i (project e p B (t+1) x) := by
  simp only [project,Nuclear.average_apply,acting_apply,scaled_perm,map_smul,map_sum]

def family (b : ℂ_[p]) : Data p (Option B) (Letters B A) :=
  Data.resting (scaled A hb S b) (project e p B)
    (scaled_comm A hb S b) (fun _ => project_idem e) (scaled_proj hb S e b)

lemma family_one : family hb S e 1 = still e hb S := by
  have he : scaled A hb S 1 = diff A hb S := by
    funext t i
    simp only [scaled,diff,one_mul]
  simp only [family,still,Data.resting,he]

lemma affine_edge (I : Face (Option B) t) (i : Option B) (b : ℂ_[p])
    (x : Rank.Tate.Ball p (Room A B (t+1))) :
    (family hb S e b).edge I i x =
      (family hb S e 0).edge I i x -
      b • ((family hb S e 0).edge I i x - (still e hb S).edge I i x) := by
  by_cases h : i ∈ I.val
  · rw [Data.edge_in _ _ _ h,Data.edge_in _ _ _ h,Data.edge_in _ _ _ h,
      sub_zero,smul_zero,sub_zero]
  have hd : (family hb S e b).D t i = (family hb S e 0).D t i -
      b • ((family hb S e 0).D t i - (still e hb S).D t i) := affine A hb S b t i
  rw [Data.edge_out _ _ _ h,Data.edge_out _ _ _ h,Data.edge_out _ _ _ h,hd,
    sub_apply,smul_apply,sub_apply,smul_sub,smul_comm _ b,smul_sub]

def delta (t : ℕ) := (family hb S e 0).lower t - (still e hb S).lower t

lemma affine_body (t : ℕ) (b : ℂ_[p]) (x : Rank.Tate.Ball p (Room A B (t+1))) :
    (family hb S e b).lower t x =
      (family hb S e 0).lower t x - b • delta hb S e t x := by
  apply Flat.ext
  intro I
  rw [delta,sub_apply,map_sub,map_smul,map_sub,Data.lower_apply,Data.lower_apply,
    Data.lower_apply]
  simp only [affine_edge hb S e (b:=b),sum_sub_distrib,← Finset.smul_sum]

lemma delta_square (t : ℕ) (x : Rank.Tate.Ball p (Room A B (t+2))) :
    (family hb S e 0).lower t (delta hb S e (t+1) x) +
      delta hb S e t ((family hb S e 0).lower (t+1) x) = 0 ∧
      delta hb S e t (delta hb S e (t+1) x) = 0 := by
  let D := (family hb S e 0).lower
  let E := delta hb S e
  let y := D t (E (t+1) x) + E t (D (t+1) x)
  let v := E t (E (t+1) x)
  have h (b : ℂ_[p]) (hb' : b ≠ 0) : y = b • v := by
    have he := (family hb S e b).lower_square t x
    rw [affine_body,affine_body hb S e (t+1) b,map_sub,map_sub,map_smul,map_smul,Data.lower_square] at he
    apply smul_right_injective _ hb'
    dsimp only [y,v,D,E]
    rw [smul_add]
    rw [smul_sub,zero_sub,sub_eq_zero] at he
    exact eq_of_sub_eq_zero (by rw [add_sub_assoc,← he,add_neg_cancel])
  have hv := h 1 one_ne_zero
  rw [one_smul] at hv
  have hu := h 2 (by norm_num)
  rw [two_smul,hv] at hu
  have ht := (add_left_cancel (show v + 0 = v + v by rwa [add_zero])).symm
  exact ⟨hv.trans ht,ht⟩

end GpFruit.Stage.Deformed
end
end

section
noncomputable section
open Finset GammaDwork Equiv
open scoped Classical
namespace GpFruit.Stage.Deformed
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Interior Silent.Tate Digits
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

def plain (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) : Maps p A B (t+1) t :=
  Drift.allRows A (Drift.translate p j) (correctedStep hb S ht j)
variable {A}
lemma mid_shift (ht : t+1 ≤ Fintype.card B+1)
    (j : Option (Option B)) (i : Option B) (x : Sheet p A B (t+1)) :
    mulVar i (plain A hb S ht j x) = plain A hb S ht j (mulVar i x) +
      (if some i = j then plain A hb S ht j x else 0) := by
  have H := Drift.allRows_var A (Drift.translate p j) (correctedStep hb S ht j) i x
  change plain A hb S ht j (mulVar i x) = (1:ℂ_[p]) • mulVar i (plain A hb S ht j x) +
    Raw.shiftBy p j i • plain A hb S ht j x at H
  rw [H,one_smul,Raw.shiftBy]
  split <;> simp

lemma lane_charge (ht : t+1 ≤ Fintype.card B+1)
    (j : Option (Option B)) (x : Sheet p A B (t+1)) :
    charge A p B t (lane A hb S ht j x) = lane A hb S ht j (charge A p B (t+1) x) -
      (if j = none then lane A hb S ht j x else 0) := by
  have he : along p A B t (plain A hb S ht j x) =
      plain A hb S ht j (along p A B (t+1) x) + if j = none then 0 else plain A hb S ht j x := by
    simp only [along,sum_apply,map_sum,mid_shift hb S ht j,sum_add_distrib]
    cases j <;> simp
  have hf : lane A hb S ht j = (trim p A B t).comp (plain A hb S ht j) := rfl
  rw [charge_val,charge_val,hf,ContinuousLinearMap.comp_apply,center_trim,he,trim_pos,
    map_add,map_add,map_smul,Nat.cast_succ,add_smul,one_smul]
  split <;> simp only [map_zero,ContinuousLinearMap.comp_apply] <;> abel

lemma family_charge (b : ℂ_[p]) (t : ℕ) (i : Option B) (x : Sheet p A B (t+1)) :
    charge A p B t (scaled A hb S b t i x) =
      scaled A hb S b t i (charge A p B (t+1) x) +
        (scaled A hb S 0 t i x - scaled A hb S b t i x) := by
  by_cases ht : t+1 ≤ Fintype.card B+1
  · simp only [scaled_apply A hb S _ ht,map_sub,map_smul,lane_charge hb S ht,
      reduceCtorEq,↓reduceIte,sub_zero,zero_mul,zero_smul,smul_sub]
    abel
  simp only [scaled,dite_eq_right ht,zero_apply,map_zero,sub_zero,add_zero]

variable (e : A ≃ Fin d ⊕ Fin l)
variable [LinearOrder (Option B)]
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
lemma delta_proj (i : ℕ) (x : Rank.Tate.Ball p (Room A B (i+1))) :
    (family hb S e 0).fullProj i (delta hb S e i x) =
      delta hb S e i ((family hb S e 0).fullProj (i+1) x) := by
  have ht := (still e hb S).lower_proj i x
  change (family hb S e 0).fullProj i ((still e hb S).lower i x) =
    (still e hb S).lower i ((family hb S e 0).fullProj (i+1) x) at ht
  rw [delta,sub_apply,map_sub,Data.lower_proj,ht,sub_apply]

lemma y_proj (i : ℕ) (x : Rank.Tate.Ball p (Room A B i)) :
    (family hb S e 0).fullProj i (dCharge A p B i ((family hb S e 0).fullProj i x)) =
      (family hb S e 0).fullProj i (dCharge A p B i x) := by
  rw [comm_proj,comm_proj]
  exact congrArg (dCharge A p B i) (((family hb S e 0).fullStage i).idem x)

end GpFruit.Stage.Deformed
end
end

section
noncomputable section
open Finset GammaDwork Equiv
open scoped Classical
namespace GpFruit.Nuclear.Cube.Data
open Flat GammaProg.Interior
open GpFruit.Raw.Canonical (Near rate)
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {C M : Data p J X} (t : ℕ)

lemma close_lower (hd : ∀ i, Near (C.D t i) (M.D t i)) :
    Close (C.lower t) (M.lower t) := by
  have hr : rate p ≤ 1/2 := by
    rw [rate,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).two_le)
  apply Close.of_apply
  intro x
  apply (WeightedC0.norm_le_iff (by positivity)).mpr
  rintro ⟨u,a⟩
  rw [← get_apply u,map_sub,C.lower_apply,M.lower_apply,← sum_sub_distrib]
  apply le_trans ((∑ i, (C.edge u i x - M.edge u i x)).term_le_norm a)
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i _
  by_cases hi : i ∈ u.val
  · rw [C.edge_in _ _ hi,M.edge_in _ _ hi,sub_self,norm_zero]
    positivity
  rw [C.edge_out _ _ hi,M.edge_out _ _ hi,← smul_sub,norm_smul,parity_unit,one_mul]
  have h : ‖get (above u i hi) x‖ ≤ ‖x‖ := (WeightedC0.norm_le_iff (norm_nonneg _)).mpr
    fun j => x.term_le_norm (above u i hi,j)
  have ha : Close (C.D t i) (M.D t i) := (show ‖C.D t i - M.D t i‖ ≤ rate p from hd i).trans hr
  exact (ha.apply _).trans (mul_le_mul_of_nonneg_left h (by norm_num))

end GpFruit.Nuclear.Cube.Data
namespace GpFruit.Stage.Deformed
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Interior Silent.Tate Digits
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (hb : 1 ≤ Fintype.card B) (S : Stage p B)
variable [LinearOrder (Option B)] (e : A ≃ Fin d ⊕ Fin l)

lemma origin_close (i : ℕ) :
    Close ((family hb S e 0).lower i) ((Stage.family hb S e 0).lower i) := by
  apply Data.close_lower
  intro j
  change Raw.Canonical.Near (scaled A hb S 0 i j) (Stage.scaled A hb S 0 i j)
  by_cases h : i+1 ≤ Fintype.card B+1
  · rw [origin_step A hb S h,Stage.origin_step A hb S h]
    exact lane_near _ _ _ _ _
  rw [scaled,Stage.scaled,dite_eq_right h,dite_eq_right h]
  exact .refl _

lemma delta_close (i : ℕ) : Close (delta hb S e i) (Stage.delta hb S e i) :=
  (origin_close hb S e i).sub (Data.close_lower (C:=still e hb S) (M:=modelStill e hb S) i
    (diff_near A hb S i))

def adjustment : (Stage.ladder hb S e).Adjustment (family hb S e 0).lower :=
  Classical.choice ((Stage.ladder hb S e).adjust _ (origin_close hb S e))

def ladder : (storey hb S e).Ladder :=
  (Stage.ladder hb S e).revise (family hb S e 0).lower (delta hb S e)
    (origin_close hb S e) (delta_close hb S e)
    (family hb S e 0).lower_square
    (fun i x => eq_neg_of_add_eq_zero_left ((delta_square hb S e i x).1))
    (fun i x => (delta_square hb S e i x).2)
    (family hb S e 0).lower_proj (delta_proj hb S e)
    (fun i x => by
      have h := whole_charge hb S e 0 i x
      rw [sub_self,add_zero] at h
      exact h)
    (delta_charge hb S e)

end GpFruit.Stage.Deformed
end
end
