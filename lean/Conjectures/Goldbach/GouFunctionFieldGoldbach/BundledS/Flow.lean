import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Corners

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Weave
section
/- Interior -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

structure Frame (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) where
  D : Endo p w
  A : Endo p w
  h : Endo p w
  P : Endo p w
  G : Endo p w
  R : Endo p w
  Y : Endo p w
  nd : ‖D‖ ≤ 1
  na : ‖A‖ ≤ 1
  nh : ‖h‖ ≤ 1
  np : ‖P‖ ≤ 1
  ng : ‖G‖ ≤ 1
  ny : ‖Y‖ ≤ 1
  dd : ∀ x, D (D x) = 0
  da : ∀ x, D (A x) = -A (D x)
  aa : ∀ x, A (A x) = 0
  hom : ∀ x, D (h x) + h (D x) + P x = x
  dp : ∀ x, D (P x) = 0
  pd : ∀ x, P (D x) = 0
  ap : ∀ x, A (P x) = 0
  gd : ∀ x, G (D x) = -D (G x)
  ga : ∀ x, G (A x) = -A (G x)
  gh : ∀ x, G (h x) = -h (G x)
  gg : ∀ x, G (G x) = x
  pg : ∀ x, P (G x) = P x
  gp : ∀ x, G (P x) = P x
  rd : ∀ x, R (D x) = D (R x)
  ra : ∀ x, R (A x) = A (R x)
  rr : ∀ x, R (R x) = R x
  rg : ∀ x, R (G x) = G (R x)
  yd : ∀ x, Y (D x) = D (Y x)
  ya : ∀ x, Y (A x) = A (Y x) - A x
  yg : ∀ x, Y (G x) = G (Y x)
  ry : ∀ x, R (Y (R x)) = R (Y x)

namespace Frame
variable (F : Frame p w)

lemma closed (x : Sp p w) (hx : F.D x = 0) : F.D (F.h x) + F.P x = x := by
  simpa only [hx,map_zero,add_zero] using F.hom x

lemma range (x : Sp p w) (hx : F.D x = 0) : F.A (F.D (F.h x)) = F.A x := by
  have he := congrArg F.A (F.closed x hx)
  rwa [map_add,F.ap,add_zero] at he

lemma split : Split F.D F.A F.h := by
  refine ⟨F.nd,F.na,F.nh,?_,?_⟩
  · intro x
    exact (by simpa only [F.pd,add_zero] using F.closed _ (F.dd x))
  intro x hx
  exact ⟨- F.A (F.h x),by rw [map_neg,F.da,neg_neg,F.range x hx],
    by rw [map_neg,F.aa,neg_zero]⟩

def Closed (x : ℕ → Sp p w) := F.D (x 0) = 0 ∧ ∀ n, F.D (x (n+1)) = F.A (x n)

lemma normal_closed {x : ℕ → Sp p w} (hx : F.Closed x) (n : ℕ) :
    F.D (normal F.A F.h x n) = 0 ∧ F.A (normal F.A F.h x n) = F.A (x n) := by
  induction n with
  | zero => exact ⟨hx.1,rfl⟩
  | succ n ih =>
    rw [normal,map_add,hx.2,F.da,F.range _ ih.1,ih.2,add_neg_cancel,map_add,F.aa,add_zero]
    exact ⟨rfl,rfl⟩

def Free (x : ℕ → Sp p w) :=
  ∀ n y, F.D y = 0 → Holds F.D F.A x n y → F.P y = 0

lemma free_at {x : ℕ → Sp p w} (hc : F.Closed x) (hf : F.Free x) (n : ℕ) :
    F.D (F.h (normal F.A F.h x n)) = normal F.A F.h x n := by
  have h (m) (hm : Holds F.D F.A x m (normal F.A F.h x m)) :
      F.D (F.h (normal F.A F.h x m)) = normal F.A F.h x m := by
    have he := (F.normal_closed hc m).1
    simpa only [hf m _ he hm,add_zero] using F.closed _ he
  apply h
  induction n with
  | zero => exact fun t => ⟨t.b 0,t.start.symm,rfl⟩
  | succ n ih =>
    intro t
    obtain ⟨c,hc',ha⟩ := ih t
    have he : F.D (t.M n (F.h (normal F.A F.h x n)) - c) = 0 := by
      rw [map_sub,← t.base,h n ih,hc',sub_self]
    obtain ⟨u,hu,hv⟩ := F.split.lift _ he
    refine ⟨t.b (n+1)+u,?_,by rw [map_add,hv,add_zero]⟩
    rw [map_add,hu,map_sub,ha,normal,map_add,t.next,t.step]
    abel

def Z : Endo p w := F.P * F.R * F.P
def ind : Endo p w := F.P * F.R * F.Y

lemma pr (x : Sp p w) (hx : F.D x = 0) : F.P (F.R (F.P x)) = F.P (F.R x) := by
  have he := congrArg (fun y => F.P (F.R y)) (F.closed x hx)
  simpa only [map_add,F.rd,F.pd,zero_add] using he

lemma ind_reduce (x : Sp p w) (hx : F.D x = 0) :
    F.ind (F.P x) = F.P (F.R (F.Y x)) := by
  have he := congrArg (fun y => F.P (F.R (F.Y y))) (F.closed x hx)
  change F.P (F.R (F.Y (F.P x))) = _
  simpa only [map_add,F.yd,F.rd,F.pd,zero_add] using he

def rate (κ : ℂ_[p]) (n : ℕ) : Endo p w :=
  F.R * (F.Y - (κ - n) • (1:Endo p w))

lemma rate_apply (κ : ℂ_[p]) (n : ℕ) (x : Sp p w) :
    F.rate κ n x = F.R (F.Y x) - (κ-n) • F.R x := by
  rw [rate,mul_apply_eq_comp,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul]

lemma rate_D (κ : ℂ_[p]) (n : ℕ) (x : Sp p w) :
    F.rate κ n (F.D x) = F.D (F.rate κ n x) := by
  rw [rate_apply,rate_apply,F.yd,F.rd,F.rd,map_sub,map_smul]

lemma rate_A (κ : ℂ_[p]) (n : ℕ) (x : Sp p w) :
    F.rate κ (n+1) (F.A x) = F.A (F.rate κ n x) := by
  rw [rate_apply,rate_apply,F.ya,map_sub,F.ra,F.ra,map_sub,map_smul,Nat.cast_succ]
  module

abbrev Base := F.Z.toLinearMap.range

def action : Module.End ℂ_[p] F.Base :=
  F.Z.toLinearMap.rangeRestrict.comp (F.Y.toLinearMap.comp F.Base.subtype)

lemma eigen {x : Sp p w} (hx : F.D x = 0) (hr : F.P (F.R x) = F.P x)
    {z : ℂ_[p]} (he : F.P (F.R (F.Y x)) = z • F.P x) (hne : F.P x ≠ 0) :
    F.action.HasEigenvalue z := by
  have hm : F.P x ∈ F.Base := ⟨x,(F.pr x hx).trans hr⟩
  apply Module.End.hasEigenvalue_of_hasEigenvector (x:=⟨F.P x,hm⟩)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
  · apply Subtype.ext
    change F.P (F.R (F.P (F.Y (F.P x)))) = z • F.P x
    rw [F.pr _ (by rw [← F.yd,F.dp,map_zero])]
    exact (F.ind_reduce x hx).trans he
  exact fun h : (⟨F.P x,hm⟩ : F.Base) = 0 => hne (congrArg Subtype.val h)

variable {F} {x : ℕ → Sp p w} {κ : ℂ_[p]}

def projection (F : Frame p w) (h : ∀ n, F.R (x n) = x n) : Test F.D F.A x where
  L _ := 1-F.R
  M _ := 1-F.R
  b _ := 0
  base n y := by simp only [sub_apply,one_apply_eq_self,F.rd,map_sub]
  step n y := by simp only [sub_apply,one_apply_eq_self,F.ra,map_sub]
  start := by simp only [sub_apply,one_apply_eq_self,h,sub_self,map_zero]
  next _ := by simp only [sub_apply,one_apply_eq_self,h,sub_self,map_zero]

lemma odd (h : ∀ n, F.G (x n) = -x n) : F.Free x := by
  let t : Test F.D F.A x :=
    { L := fun _ => 1+F.G
      M := fun _ => 1-F.G
      b := fun _ => 0
      base := fun _ _ => by simp only [add_apply,one_apply_eq_self,F.gd,map_sub,sub_eq_add_neg,neg_apply,map_add,map_neg]
      step := fun _ _ => by simp only [add_apply,one_apply_eq_self,F.ga,map_sub,sub_eq_add_neg,neg_apply,map_add,map_neg]
      start := by simp only [add_apply,one_apply_eq_self,h,add_neg_cancel,map_zero]
      next := fun _ => by simp only [add_apply,one_apply_eq_self,h,add_neg_cancel,map_zero,sub_self] }
  intro n y _ hy
  obtain ⟨u,hu,_⟩ := hy t
  change F.D u = y + F.G y at hu
  have hh := congrArg F.P hu
  rw [F.pd,map_add,F.pg,← two_smul ℂ_[p] (F.P y)] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_left (by norm_num)

lemma horizontal (h : ∀ n, F.R (x n) = x n)
    (ha : ∀ n : ℕ, ¬ F.action.HasEigenvalue (κ - n))
    (b : ℕ → Sp p w) (hb : F.rate κ 0 (x 0) = F.D (b 0))
    (hs : ∀ n, F.rate κ (n+1) (x (n+1)) = F.D (b (n+1)) - F.A (b n)) :
    F.Free x := by
  let t : Test F.D F.A x := ⟨F.rate κ,F.rate κ,b,F.rate_D κ,F.rate_A κ,hb,hs⟩
  intro n y he hy
  obtain ⟨u,hu,_⟩ := hy (F.projection h)
  change F.D u = y - F.R y at hu
  have hh := congrArg F.P hu
  rw [F.pd,map_sub] at hh
  have hr := (sub_eq_zero.mp hh.symm).symm
  obtain ⟨a,hz,_⟩ := hy t
  change F.D a = F.rate κ n y at hz
  have hq := congrArg F.P hz
  rw [F.pd,rate_apply,map_sub,map_smul,hr] at hq
  by_contra hy'
  exact ha n (F.eigen he hr (sub_eq_zero.mp hq.symm) hy')

variable {W : Window p B} {u : Sp p (cross W.w w)}

lemma begin_at (D A : Endo p w) (z : Sp p (cross W.w w)) :
    readout W (vary W D A z) 0 = D (readout W z 0) := by
  have h : W.read w 0 (lin W A z) = 0 := DFunLike.congr_fun (W.start A) z
  rw [vary,sub_apply,readout,map_sub,h,sub_zero]
  exact read_up D z _

lemma continue_at (D A : Endo p w) (z : Sp p (cross W.w w)) (n : ℕ) :
    readout W (vary W D A z) (n+1) = D (readout W z (n+1)) - A (readout W z n) := by
  have h : W.read w (n+1) (lin W A z) = A (readout W z n) := DFunLike.congr_fun (W.next n A) z
  rw [vary,sub_apply,readout,map_sub,h]
  exact congrArg (· - _) (read_up D z _)

def edge (F : Frame p w) (W : Window p B) := vary W F.D F.A

lemma is_closed (h : F.edge W u = 0) : F.Closed (readout W u) := by
  unfold edge at h
  constructor
  · rw [← begin_at F.D F.A,h,readout,map_zero]
  intro n
  apply sub_eq_zero.mp
  rw [← continue_at,h,readout,map_zero]

def axis (F : Frame p w) (W : Window p B) (κ : ℂ_[p]) :=
  up W F.R * joint W.H (Family.offset F.Y κ)

lemma axis_read (F : Frame p w) (κ : ℂ_[p]) (n : ℕ) (z : Sp p (cross W.w w)) :
    readout W (F.axis W κ z) n = F.rate κ n (readout W z n) := by
  have he : W.read w n (joint W.H (Family.offset F.Y κ) z) =
      ((n:ℂ_[p]) • (1 : Endo p w)+Family.offset F.Y κ) (W.read w n z) :=
    DFunLike.congr_fun (W.weight_step n (Family.offset F.Y κ)) z
  rw [axis,mul_apply_eq_comp,read_up,rate_apply,readout,he,Family.offset,add_apply,
    sub_apply,smul_apply,smul_apply,one_apply_eq_self,map_add,map_sub,map_smul,map_smul,readout]
  module

lemma is_free (h : up W F.R u = u)
    (ha : ∀ n : ℕ, ¬ F.action.HasEigenvalue (κ - n))
    (b : Sp p (cross W.w w)) (hb : F.axis W κ u = F.edge W b) :
    F.Free (readout W u) := by
  apply horizontal _ ha (readout W b)
  · rw [← axis_read,hb,edge,begin_at]
  · intro n
    rw [← axis_read,hb,edge,continue_at]
  · intro n
    rw [← read_up,h]

lemma residual {E A k : Endo p w} (hs : Split E A k) {z y : Sp p (cross W.w w)}
    (hx : ∀ n, E (k (normal A k (readout W z) n)) = normal A k (readout W z) n) (n : ℕ) :
    ‖readout W (z - vary W E A (up W k y)) n‖ ≤ ‖z - gauge W (A.comp k) y‖ := by
  let b := gauge W (A.comp k) y
  have h (i) : ‖readout W z i - readout W b i‖ ≤ ‖z - b‖ := by
    rw [readout,readout,← map_sub]
    apply W.read_small
  have h' := hs.closeness h n
  dsimp only [b] at h'
  rw [normal_gauge] at h'
  have he : z - vary W E A (up W k y) =
      z - b + (y - up W E (up W k y)) := by
    rw [vary,sub_apply,lin_comp]
    dsimp only [b,Splice.gauge]
    rw [sub_apply,one_apply_eq_self]
    abel
  rw [he]
  have ee : ‖readout W y n - E (k (readout W y n))‖ ≤ ‖z - b‖ := by
    let d := normal A k (readout W z) n - readout W y n
    have hd : readout W y n - E (k (readout W y n)) = E (k d) + -d := by
      dsimp only [d]
      rw [map_sub,map_sub,hx]
      abel
    rw [hd]
    apply (WeightedC0.norm_add_le_max _ _).trans
    rw [norm_neg]
    exact max_le ((stiff hs.base _).trans ((stiff hs.back _).trans h')) h'
  change ‖W.read w n _‖ ≤ _
  rw [map_add,map_sub,map_sub]
  apply (WeightedC0.norm_add_le_max _ _).trans
  refine max_le (h n) ?_
  change ‖readout W y n - readout W (up W E (up W k y)) n‖ ≤ _
  rw [read_up,read_up]
  exact ee

theorem small (F : Frame p w) {X : Endo p w} (hg : Gate W (F.A.comp F.h) X)
    (hc : F.edge W u = 0) (hf : F.Free (readout W u)) :
    ∃ z, (∀ n, ‖W.read w n (u - F.edge W z)‖ ≤ ‖u - up W X u‖) ∧
        ‖u - F.edge W z‖ ≤ W.r * (2*‖u‖) := by
  obtain ⟨y,_,he,hy⟩ := hg.solve u
  refine ⟨up W F.h y,?_,?_⟩
  · have ht := residual (z:=u) (y:=y) F.split (F.free_at (is_closed hc) hf)
    rw [he] at ht
    exact ht
  refine (Splice.nonarch _ _).trans (max_le ?_ ((vary_bound F.nd F.na _).trans
    (mul_le_mul_of_nonneg_left ((stiff_up F.nh _).trans hy) W.pos.le)))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [W.large])

lemma null_odd (h : up W F.G u = -u) : F.Free (readout W u) := by
  apply odd
  intro n
  rw [← read_up,h,readout,map_neg];rfl

lemma boundary_square (F : Frame p w) (W : Window p B) (x : Sp p (cross W.w w)) :
    F.edge W (F.edge W x) = 0 := by
  suffices (F.edge W).comp (F.edge W) = 0 from DFunLike.congr_fun this x
  apply by_pairs
  intro f y
  simp only [edge,vary,ContinuousLinearMap.comp_apply,sub_apply,map_sub,up_pair,lin_pair,
    F.dd,F.da,F.aa,zero_apply]
  rw [← right_apply f,← right_apply (W.shift f) (-F.A (F.D y)),
    ← right_apply (W.shift (W.shift f)),map_zero,map_zero,map_neg,right_apply]
  abel

end Frame
end GammaProg.Interior
end
end

/- Weave -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

namespace Frame
variable (F : Frame p w) (L : Frame p v)

lemma p0 (y : Sp p v) : pair (0 : Sp p w) y = 0 := (left y).map_zero
lemma q0 (x : Sp p w) : pair x (0 : Sp p v) = 0 := (right x).map_zero
lemma pn (x : Sp p w) (y : Sp p v) : pair (-x) y = - pair x y := (left y).map_neg _
lemma qn (x : Sp p w) (y : Sp p v) : pair x (-y) = - pair x y := (right x).map_neg _
lemma pa (x z : Sp p w) (y : Sp p v) : pair (x+z) y = pair x y + pair z y := (left y).map_add _ _
lemma qa (x : Sp p w) (y z : Sp p v) : pair x (y+z) = pair x y + pair x z := (right x).map_add _ _
lemma ps (x z : Sp p w) (y : Sp p v) : pair (x-z) y = pair x y - pair z y := (left y).map_sub _ _
lemma qs (x : Sp p w) (y z : Sp p v) : pair x (y-z) = pair x y - pair x z := (right x).map_sub _ _

lemma kn {U : Endo p w} {V : Endo p v} (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) :
    ‖kron U V‖ ≤ 1 := (Joint.bound _ _).trans (one_bound hu (norm_nonneg _) hv)

def weave (D G : Endo p w) (A : Endo p v) :=
  kron D (1:Endo p v) + kron G A

lemma wn {D G : Endo p w} {A : Endo p v} (hd : ‖D‖ ≤ 1) (hg : ‖G‖ ≤ 1) (ha : ‖A‖ ≤ 1) :
    ‖weave D G A‖ ≤ 1 := (Mahler.op_ultra _ _).trans
  (max_le (kn hd ContinuousLinearMap.norm_id_le) (kn hg ha))

lemma wv (D G : Endo p w) (A : Endo p v) (x : Sp p w) (y : Sp p v) :
    weave D G A (pair x y) = pair (D x) y + pair (G x) (A y) := by
  rw [weave,add_apply,act,act,one_apply_eq_self]

lemma hom' (x : Sp p w) : F.D (F.h x) = x - F.P x - F.h (F.D x) := by
  rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq]
  exact F.hom x

def product : Frame p (cross w v) where
  D := weave F.D F.G L.D
  A := weave F.A F.G L.A
  h := weave F.h F.P L.h
  P := kron F.P L.P
  G := kron F.G L.G
  R := kron F.R L.R
  Y := joint F.Y L.Y
  nd := wn F.nd F.ng L.nd
  na := wn F.na F.ng L.na
  nh := wn F.nh F.np L.nh
  np := kn F.np L.np
  ng := kn F.ng L.ng
  ny := joint_norm F.ny L.ny
  dd x := by
    suffices (weave F.D F.G L.D)*(weave F.D F.G L.D) = 0 from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,zero_apply,map_add,wv,F.dd,L.dd,F.gd,F.gg,p0,q0,pn]
    abel
  da x := by
    suffices (weave F.D F.G L.D)*(weave F.A F.G L.A) = -((weave F.A F.G L.A)*(weave F.D F.G L.D)) from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,neg_apply,map_add,wv,F.da,L.da,F.gd,F.ga,F.gg,pn,qn]
    abel
  aa x := by
    suffices (weave F.A F.G L.A)*(weave F.A F.G L.A) = 0 from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,zero_apply,map_add,wv,F.aa,L.aa,F.ga,F.gg,p0,q0,pn]
    abel
  hom x := by
    suffices (weave F.D F.G L.D)*(weave F.h F.P L.h)+(weave F.h F.P L.h)*(weave F.D F.G L.D)+(kron F.P L.P) = 1 from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,add_apply,one_apply_eq_self,map_add,wv,act,F.hom',L.hom',F.gh,F.dp,F.pd,F.pg,F.gp,p0,pn,ps,qs]
    abel
  dp x := by
    suffices (weave F.D F.G L.D)*(kron F.P L.P) = 0 from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,zero_apply,wv,act,F.dp,L.dp,p0,q0]
    abel
  pd x := by
    suffices (kron F.P L.P)*(weave F.D F.G L.D) = 0 from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,zero_apply,map_add,wv,act,F.pd,L.pd,p0,q0]
    abel
  ap x := by
    suffices (weave F.A F.G L.A)*(kron F.P L.P) = 0 from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,zero_apply,wv,act,F.ap,L.ap,p0,q0]
    abel
  gd x := by
    suffices (kron F.G L.G)*(weave F.D F.G L.D) = -((weave F.D F.G L.D)*(kron F.G L.G)) from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,neg_apply,map_add,wv,act,F.gd,L.gd,F.gg,pn,qn]
    abel
  ga x := by
    suffices (kron F.G L.G)*(weave F.A F.G L.A) = -((weave F.A F.G L.A)*(kron F.G L.G)) from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,neg_apply,map_add,wv,act,F.ga,L.ga,F.gg,pn,qn]
    abel
  gh x := by
    suffices (kron F.G L.G)*(weave F.h F.P L.h) = -((weave F.h F.P L.h)*(kron F.G L.G)) from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,neg_apply,map_add,wv,act,F.gh,L.gh,F.pg,F.gp,pn,qn]
    abel
  gg x := by
    suffices (kron F.G L.G)*(kron F.G L.G) = 1 from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,one_apply_eq_self,act,F.gg,L.gg]
  pg x := by
    suffices (kron F.P L.P)*(kron F.G L.G) = (kron F.P L.P) from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,act,F.pg,L.pg]
  gp x := by
    suffices (kron F.G L.G)*(kron F.P L.P) = (kron F.P L.P) from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,act,F.gp,L.gp]
  rd x := by
    suffices (kron F.R L.R)*(weave F.D F.G L.D) = (weave F.D F.G L.D)*(kron F.R L.R) from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,map_add,wv,act,F.rd,L.rd,F.rg]
  ra x := by
    suffices (kron F.R L.R)*(weave F.A F.G L.A) = (weave F.A F.G L.A)*(kron F.R L.R) from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,map_add,wv,act,F.ra,L.ra,F.rg]
  rr x := by
    suffices (kron F.R L.R)*(kron F.R L.R) = (kron F.R L.R) from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,act,F.rr,L.rr]
  rg x := by
    suffices (kron F.R L.R)*(kron F.G L.G) = (kron F.G L.G)*(kron F.R L.R) from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,act,F.rg,L.rg]
  yd x := by
    suffices (joint F.Y L.Y)*(weave F.D F.G L.D) = (weave F.D F.G L.D)*(joint F.Y L.Y) from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,map_add,wv,joint_apply,F.yd,L.yd,F.yg]
    abel
  ya x := by
    suffices (joint F.Y L.Y)*(weave F.A F.G L.A) = (weave F.A F.G L.A)*(joint F.Y L.Y)-(weave F.A F.G L.A) from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,sub_apply,map_add,wv,joint_apply,F.ya,L.ya,F.yg,ps,qs]
    abel
  yg x := by
    suffices (joint F.Y L.Y)*(kron F.G L.G) = (kron F.G L.G)*(joint F.Y L.Y) from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,map_add,act,joint_apply,F.yg,L.yg]
  ry x := by
    suffices (kron F.R L.R)*((joint F.Y L.Y)*(kron F.R L.R)) = (kron F.R L.R)*(joint F.Y L.Y) from DFunLike.congr_fun this x
    apply by_pairs
    intro a b
    simp only [mul_apply_eq_comp,map_add,act,joint_apply,F.ry,L.ry,F.rr,L.rr]



lemma product_Z : (F.product L).Z = kron F.Z L.Z := by
  change (kron F.P L.P) * (kron F.R L.R) * kron F.P L.P = _
  rw [Joint.mul,Joint.mul];rfl

def tensors : F.Base →ₗ[ℂ_[p]] L.Base →ₗ[ℂ_[p]] Sp p (cross w v) where
  toFun x := (right x.val).toLinearMap.comp L.Base.subtype
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact pa x.val y.val z.val
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    exact (left z.val).map_smul c x.val

theorem product_base (hf : FiniteDimensional ℂ_[p] F.Base) (hl : FiniteDimensional ℂ_[p] L.Base) :
    FiniteDimensional ℂ_[p] (F.product L).Base := by
  let S := (TensorProduct.lift (F.tensors L)).range
  have hs : FiniteDimensional ℂ_[p] S := by unfold S; infer_instance
  have hc : IsClosed (S : Set (Sp p (cross w v))) := S.isClosed_of_finiteDimensional
  have he : S.mkQL.comp (F.product L).Z = 0 := by
    rw [product_Z]
    apply by_pairs
    intro x y
    rw [ContinuousLinearMap.comp_apply,act,zero_apply]
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    exact ⟨TensorProduct.tmul ℂ_[p] (F.Z.toLinearMap.rangeRestrict x)
      (L.Z.toLinearMap.rangeRestrict y),rfl⟩
  have hle : (F.product L).Base ≤ S := by
    rintro z ⟨x,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero S).mp (DFunLike.congr_fun he x)
  exact FiniteDimensional.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective _)

def Preserves (X P : Endo p w) := P * (X * P) = X * P

lemma Preserves.sums {X Y P : Endo p w} (hx : Preserves X P) (hy : Preserves Y P) :
    Preserves (X+Y) P := by
  unfold Preserves at *
  rw [add_mul,mul_add,hx,hy]

lemma Preserves.prod {X P : Endo p w} {Y R : Endo p v} (hx : Preserves X P)
    (hy : Preserves Y R) : Preserves (kron X Y) (kron P R) := by
  unfold Preserves at *
  rw [Joint.mul,Joint.mul,hx,hy]

lemma Preserves.comp {X Y P : Endo p w} (hx : Preserves X P) (hy : Preserves Y P) :
    Preserves (X.comp Y) P := by
  change P * (X * Y * P) = X * Y * P
  rw [mul_assoc X,← show P * (Y * P) = Y * P from hy,← mul_assoc X,← mul_assoc P,
    show P*(X*P) = X*P from hx,mul_assoc X,show P * (Y * P) = Y * P from hy]

structure Stable (F : Frame p w) (P : Endo p w) : Prop where
  small : ‖P‖ ≤ 1
  idem : P * P = P
  hd : Preserves F.D P
  ha : Preserves F.A P
  hg : Preserves F.G P
  hh : Preserves F.h P
  hp : Preserves F.P P

variable {F L} {P : Endo p w} {R : Endo p v}
lemma Stable.one (h : F.Stable P) : Preserves 1 P := by
  rw [Preserves,one_mul,h.idem]

lemma Stable.tensor (h : F.Stable P) (k : L.Stable R) :
    (F.product L).Stable (kron P R) where
  small := kn h.small k.small
  idem := by rw [Joint.mul,h.idem,k.idem]
  hd := (h.hd.prod k.one).sums (h.hg.prod k.hd)
  ha := (h.ha.prod k.one).sums (h.hg.prod k.ha)
  hg := h.hg.prod k.hg
  hh := (h.hh.prod k.one).sums (h.hp.prod k.hh)
  hp := h.hp.prod k.hp

theorem Stable.access (h : F.Stable P) (hf : FiniteDimensional ℂ_[p] P.toLinearMap.range) :
    Available fun f : Scene p => Gate f.W (F.A.comp F.h) P := by
  have hn : ‖(F.A.comp F.h).comp P‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (one_bound ((ContinuousLinearMap.opNorm_comp_le _ _).trans (one_bound F.na
        (norm_nonneg _) F.nh)) (norm_nonneg _) h.small)
  have he : FiniteDimensional ℂ_[p] ((F.A.comp F.h).comp P).toLinearMap.range := by
    change FiniteDimensional ℂ_[p] (((F.A.comp F.h).toLinearMap.comp P.toLinearMap).range)
    rw [LinearMap.range_comp];infer_instance
  exact (Available.invert hn he).monotone fun _ hi => ⟨h.small,h.idem,h.ha.comp h.hh,hi⟩

end Frame
end GammaProg.Interior
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Levels
section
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

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Seeds
section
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

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Flow
section
/- Compare -/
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

variable {n m : ℕ} {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}

lemma Steps.shrink (h : Steps S D n π) (a : Bar p) :
    Steps (S.shrink a) (D.shrink (a^(p^n))) n π := by
  induction h generalizing a with
  | unit h =>
    refine Steps.unit ⟨h.1,fun i => ?_⟩
    simp only [Stage.shrink,h.2,mul_pow]
  | @join S D H π τ n m f g ih iu =>
    rw [pow_add,pow_mul]
    exact Steps.join (ih a) (iu _)

lemma read_shrink (a : Bar p) (ht : t ≤ Fintype.card B+1) :
    read hb (S.shrink a) t ht = read hb S t ht := by
  cases t <;> rfl

lemma lane_shrink (a : Bar p) (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    lane A hb (S.shrink a) ht j = lane A hb S ht j := by
  apply Stage.compare A hb S (by omega) rfl
  intro x
  have h := correctedStep_read hb (S.shrink a) ht j x
  rw [read_shrink,read_shrink] at h
  rw [h,correctedStep_read]
  rfl

lemma diff_shrink [LinearOrder (Option B)] (a : Bar p) :
    diff A hb (S.shrink a) = Deformed.scaled A hb S (teichLift p a) := by
  funext t i
  by_cases ht : t+1 ≤ Fintype.card B+1
  · rw [diff,Deformed.scaled,dite_eq_left ht,dite_eq_left ht,lane_shrink,lane_shrink,shrink_scalar]
  rw [diff,Deformed.scaled,dite_eq_right ht,dite_eq_right ht]

variable [LinearOrder (Option B)] (e : A ≃ Fin d ⊕ Fin l)

lemma still_shrink (a : Bar p) :
    still e hb (S.shrink a) = Deformed.family hb S e (teichLift p a) := by
  simp only [still,Data.resting,Deformed.family,diff_shrink]

variable (hp : 2 ≤ p) [NeZero n]

lemma branch_shrink (h : Steps S D n π) (a : Bar p) (hi : I.card = t)
    (z : Darts (p^n) I) :
    branch A hp hb (h.shrink a).move hi z = branch A hp hb h.move hi z := by
  apply Stage.compare A hb D (available hi) rfl
  intro x
  have he := selected_read hp hb (h.shrink a).move (available hi) hi z x
  rw [read_shrink,read_shrink] at he
  rw [he,selected_read]
  rfl

def totalDigits {J : Type} [Fintype J] [LinearOrder J] {I : Finset J} {q : ℕ}
    (z : Darts q I) : ℕ := ∑ i ∈ Iᶜ, Grid.digits z.val i

lemma ink_shrink (a : Bar p) (π : Perm (Option B)) (z : Darts (p^n) I) :
    ink (S.shrink a).scalar π I (Grid.digits z.val) =
    teichLift p a ^ totalDigits z * ink S.scalar π I (Grid.digits z.val) := by
  simp only [ink,shrink_scalar,mul_pow,prod_mul_distrib,← prod_pow_eq_pow_sum,totalDigits]
  ac_rfl

def mark (h : Move S D n π) (hi : I.card = t) (z : Darts (p^n) I) : Maps p A B t t :=
  ink S.scalar π I (Grid.digits z.val) • branch A hp hb h hi z

theorem scaled_transfer (h : Steps S D n π) (a : Bar p) (hi : I.card = t) :
    transfer A hp hb (S.shrink a) (D.shrink (a^(p^n))) n π t I =
      ∑ z : Darts (p^n) I, teichLift p a ^ totalDigits z • mark A hb hp h.move hi z := by
  rw [transfer_eq A hp hb (h.shrink a).move hi]
  unfold blend
  refine Finset.sum_congr (by ext; simp) ?_
  intro z _
  rw [ink_shrink,branch_shrink A hb hp h,mark,smul_smul]
end Stage
end GpFruit
end
end

/- Marker -/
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

variable {n m : ℕ} {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}

variable [LinearOrder (Option B)] (hp : 2 ≤ p) [NeZero n]

open GammaProg.Mahler

lemma digit_sum {J : Type} [Fintype J] [LinearOrder J] {I : Finset J} {q : ℕ}
    (hq : 1 ≤ q) (hi : I.card = t) (z : Darts q I) :
    (∑ i, Grid.digits z.val i) + t = totalDigits z + q*t := by
  have he : ∑ i ∈ I, Grid.digits z.val i = t*(q-1) := by
    calc
      _ = ∑ _i ∈ I, (q-1) := sum_congr rfl fun i hi => z.property i hi
      _ = t*(q-1) := by rw [sum_const,smul_eq_mul,hi]
  rw [← sum_add_sum_compl I (Grid.digits z.val),he,totalDigits,add_comm (t*(q-1)),
    Nat.add_assoc,mul_comm q t,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hq]

lemma branch_move (h : Move S S n 1) (hi : I.card = t) (z : Darts (p^n) I)
    (x : Sheet p A B t) :
    branch A hp hb h hi z (along p A B t x) =
      ((p^n:ℕ):ℂ_[p]) • trim p A B t (along p A B t (branch A hp hb h hi z x)) +
        (↑(∑ i, Grid.digits z.val i):ℂ_[p]) • branch A hp hb h hi z x := by
  let f := Drift.cartier p (1 : Perm (Option B)) (p^n) (Grid.digits z.val)
  let M := (selected hp hb h (available hi) hi z).base
  have he : Drift.allRows A f M (along p A B t x) =
      ((p^n:ℕ):ℂ_[p]) • along p A B t (Drift.allRows A f M x) +
      (↑(∑ i, Grid.digits z.val i):ℂ_[p]) • Drift.allRows A f M x := by
    have hv (i : Option B) := Drift.allRows_var A f M i x
    simp only [along,sum_apply,map_sum,hv]
    simp only [f,Drift.cartier,Perm.one_apply,
      Nat.cast_sum,sum_add_distrib,Finset.smul_sum,Finset.sum_smul]
  change trim p A B t (Drift.allRows A f M (along p A B t x)) =
    _ • trim p A B t (along p A B t (trim p A B t (Drift.allRows A f M x))) +
    _ • trim p A B t (Drift.allRows A f M x)
  rw [he,map_add,map_smul,map_smul,center_trim]

lemma branch_charge (h : Move S S n 1) (hi : I.card = t) (z : Darts (p^n) I)
    (x : Sheet p A B t) :
    branch A hp hb h hi z (charge A p B t x) =
    digit (charge A p B t) (p^n) (totalDigits z) (branch A hp hb h hi z x) := by
  have hd : Down A (branch A hp hb h hi z) :=
    descend_board (selected hp hb h (available hi) hi z)
  have hh := digit_sum (Nat.one_le_pow n p (Fact.out : p.Prime).pos) hi z
  rw [charge_val,map_add,hd.value,map_smul,branch_move,digit,add_apply,smul_apply,smul_apply,
    one_apply_eq_self,charge_val,smul_add,smul_smul,add_assoc,← add_smul,← Nat.cast_add,hh]
  simp only [Nat.cast_add,Nat.cast_mul,add_comm,add_assoc,add_left_comm,add_smul]

lemma mark_charge (h : Move S S n 1) (hi : I.card = t) (z : Darts (p^n) I)
    (x : Sheet p A B t) :
    mark A hb hp h hi z (charge A p B t x) =
    digit (charge A p B t) (p^n) (totalDigits z) (mark A hb hp h hi z x) := by
  rw [mark,smul_apply,smul_apply,map_smul,branch_charge]

lemma mark_norm (h : Move S S n 1) (hi : I.card = t) (z : Darts (p^n) I) :
    ‖mark A hb hp h hi z‖ ≤ 1 := by
  rw [mark,norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_ink (scalar_le S) _ _ _)).trans ?_
  exact fanout_bound _ (norm_base hb _ hp (selected hp hb h (available hi) hi z))
end Stage
end GpFruit
end
end

/- Bundle -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Joint.Family
open GammaProg.Mahler
variable {p Q : ℕ} [Fact p.Prime] {I K : Type} {w : I → PosReal} {J : K → Type}
    {v : ∀ k, J k → PosReal} {C : K → Type}
variable (F : ∀ k, Family p (v k) (C k)) (U : ∀ k, Arrow p (v k) w) (V : ∀ k, Arrow p w (v k))

def bundle : Family p w (Σ k, C k) where
  ex z := (F z.1).ex z.2
  op z := (U z.1).comp (((F z.1).op z.2).comp (V z.1))
  nu z := (((F z.1).nu z.2).comp_right (V z.1)).comp_left (U z.1)

lemma bundle_rule {D : Endo p w} {d : ∀ k, Endo p (v k)}
    (hn : ‖D‖ ≤ 1) (hu : ∀ k, ‖U k‖ ≤ 1) (hv : ∀ k, ‖V k‖ ≤ 1)
    (hf : ∀ k, (F k).Covariant Q (d k))
    (hd : ∀ k x, U k (d k x) = D (U k x))
    (he : ∀ k x, V k (D x) = d k (V k x)) : (bundle F U V).Covariant Q D := by
  refine ⟨hn,?_,?_⟩
  · rintro ⟨k,a⟩
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (one_bound (hu k) (norm_nonneg _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (one_bound ((hf k).short a) (norm_nonneg _) (hv k))))
  rintro ⟨k,a⟩ x
  change U k ((F k).op a (V k (D x))) =
    digit D Q ((F k).ex a) (U k ((F k).op a (V k x)))
  rw [he,(hf k).rule]
  simp only [digit,add_apply,smul_apply,one_apply_eq_self,map_add,map_smul,hd]

variable [Fintype K] [∀ k, Fintype (C k)]

lemma bundle_eval (x : ℂ_[p]) (y : Sp p w) :
    (bundle F U V).atPoint x y = ∑ k, U k ((F k).atPoint x (V k y)) := by
  rw [atPoint,sum_apply,Fintype.sum_sigma]
  simp only [bundle,atPoint,smul_apply,ContinuousLinearMap.comp_apply,sum_apply,map_sum,map_smul]

lemma bundle_in (hi : ∀ k x, V k (U k x) = x)
    (ho : ∀ k l, k ≠ l → ∀ x, V k (U l x) = 0)
    (x : ℂ_[p]) (k : K) (y : Sp p (v k)) :
    (bundle F U V).atPoint x (U k y) = U k ((F k).atPoint x y) := by
  rw [bundle_eval,sum_eq_single_of_mem k (mem_univ _),hi]
  exact fun i _ hk => by rw [ho _ _ hk,map_zero,map_zero]

lemma bundle_out (hi : ∀ k x, V k (U k x) = x)
    (ho : ∀ k l, k ≠ l → ∀ x, V k (U l x) = 0)
    (x : ℂ_[p]) (k : K) (y : Sp p w) :
    V k ((bundle F U V).atPoint x y) = (F k).atPoint x (V k y) := by
  rw [bundle_eval,map_sum,sum_eq_single_of_mem k (mem_univ _),hi]
  exact fun i _ hk => ho _ _ hk.symm _

end GammaProg.Joint.Family
open Finset GammaDwork Equiv
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Interior Silent.Tate Digits
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

variable {n m : ℕ} {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}

variable [LinearOrder (Option B)] (hp : 2 ≤ p) [NeZero n]

def marked (h : Move S S n 1) (I : Face (Option B) t) :
    Family p (massless A B t) (Darts (p^n) I.val) where
  ex := totalDigits
  op := mark A hb hp h I.property
  nu z := (branch_nuc A hp hb h I.property z).smul _

lemma marked_rule (h : Move S S n 1) (I : Face (Option B) t) :
    (marked A hb hp h I).Covariant (p^n) (charge A p B t) :=
  ⟨charge_norm p A B t,mark_norm A hb hp h I.property,mark_charge A hb hp h I.property⟩

abbrev Keys (p n : ℕ) (B : Type) [Fintype B] [LinearOrder (Option B)] (t : ℕ) :=
  Σ i : Face (Option B) t, Darts (p^n) i.val

def shelfOp (h : Move S S n 1) (t : ℕ) :
    Family p (flat (Room A B t)) (Keys p n B t) :=
  Family.bundle (marked A hb hp h) put get

lemma shelf_rule (h : Move S S n 1) (t : ℕ) :
    (shelfOp A hb hp h t).Covariant (p^n) (dCharge A p B t) := by
  refine Family.bundle_rule _ _ _ (across_small (M:=sCharge A p B t) (charge_norm _ _ _ _))
    ?_ ?_ (fun I => marked_rule A hb hp h I) ?_ ?_
  · intro i
    exact WeightedC0.norm_mkCLM_le _ _ zero_le_one (fun j =>
      by simp [Raw.basis,RH.Toric.pt_norm,WeightedC0.norm_single,PosReal.one_val])
  · intro i
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    apply (WeightedC0.norm_le_iff (norm_nonneg _)).mpr
    exact fun a => WeightedC0.term_le_norm x (i,a)
  · exact fun i x => (across_put (sCharge A p B t) i x).symm
  · exact fun i x => get_across (sCharge A p B t) i x

lemma shelf_move (h : Steps S S n 1) (a : Bar p) (t : ℕ) :
    (shelfOp A hb hp h.move t).atPoint (teichLift p a) =
      (ride hp hb A (S.shrink a) (S.shrink (a^(p^n))) n 1).whole t := by
  apply ContinuousLinearMap.ext
  intro x
  apply Flat.ext
  intro I
  have he := Family.bundle_out (marked A hb hp h.move (t:=t)) (w:=flat (Room A B t)) put get
    get_put (fun _ _ hi => get_other hi) (teichLift p a) I x
  refine he.trans ?_
  let R := ride hp hb A (S.shrink a) (S.shrink (a^(p^n))) n 1
  have hf : facePerm R.π t I = I := by
    apply Subtype.ext
    ext i
    exact Digits.mem_send 1 I.val i
  have hm := R.move I x
  rw [hf] at hm
  refine Eq.trans ?_ hm.symm
  change _ = transfer A hp hb (S.shrink a) (S.shrink (a^(p^n))) n 1 t I.val (get I x)
  rw [scaled_transfer A hb hp h a I.property]
  unfold Family.atPoint
  simp only [marked]
  congr 3
  all_goals exact Subsingleton.elim _ _
end Stage
end GpFruit
end
end

/- Shelves -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block


namespace Tower
variable (T : Tower p) {K : ℕ → Type} (F : ∀ i, Family p (T.X i).weight (K i))

abbrev Labels (N : ℕ) (K : ℕ → Type) := Σ i : Fin (N+1), K i.val

def packed : Family p T.W (Labels T.N K) :=
  Family.bundle (fun i : Fin (T.N+1) => F i.val) (fun i => T.join i.val) (fun i => T.get i.val)

lemma get_diag (f : T.Top) (t : ℕ) (x : Sp p T.W) :
    T.get t (T.diag f x) = f t (T.get t x) := by
  by_cases ht : t ≤ T.N
  · rw [diag,fold,sum_apply,map_sum,sum_eq_single_of_mem t (mem_range.mpr (by omega))]
    · exact pull_push T.X t (f t (T.get t x))
    intro i _ hi
    exact pull_push_other T.X hi (f i (T.get i x))
  exact (T.empty _ (by omega) _).trans (T.empty _ (by omega) _).symm

lemma packed_rule (d : T.Top) (hn : ∀ t, ‖d t‖ ≤ 1)
    (hd : ∀ t, (F t).Covariant Q (d t)) : (T.packed F).Covariant Q (T.diag d) :=
  Family.bundle_rule _ _ _ (T.fold_norm (a:=0) (b:=0) (f:=d) hn)
    (fun i => T.jnorm i.val) (fun i => T.gnorm i.val) (fun i => hd i.val)
    (fun i x => (T.diag_at d i.val x).symm) (fun i => T.get_diag d i.val)

variable [∀ t, Fintype (K t)]

lemma packed_eval (z : ℂ_[p]) (t : ℕ) (x : T.V t) :
    (T.packed F).atPoint z (T.join t x) = T.join t ((F t).atPoint z x) := by
  by_cases ht : t ≤ T.N
  · exact Family.bundle_in (fun i : Fin (T.N+1) => F i.val)
      (fun i => T.join i.val) (fun i => T.get i.val)
      (fun i => pull_push _ _) (fun _ _ h => pull_push_other _ (mt Fin.ext h.symm))
      z ⟨t,by omega⟩ x
  rw [T.empty _ (by omega) x,map_zero,map_zero,map_zero,map_zero]

end Tower

namespace Frame
open GammaProg.Word
def move (F : Frame p w) (a : ℂ_[p]) : Endo p w := F.D - a • F.A

structure Morph (F : Frame p w) (Q : ℕ) (X : ℂ_[p] → Endo p w) : Prop where
  edge : ∀ (a : Bar p) y, X (teichLift p a) (F.move (teichLift p a) y) =
    F.move (teichLift p a ^ Q) (X (teichLift p a) y)
  sign : ∀ (a : Bar p) y, X (teichLift p a) (F.G y) = F.G (X (teichLift p a) y)
  proj : ∀ (a : Bar p) y, X (teichLift p a) (F.R y) = F.R (X (teichLift p a) y)

end Frame
end GammaProg.Interior

namespace GammaProg.Interior.Tower.Ladder
open GammaProg.Joint GammaProg.Word
variable {p Q : ℕ} [Fact p.Prime] {T : Tower p} (L : T.Ladder) {K : ℕ → Type}
    (F : ∀ i, Family p (T.X i).weight (K i)) [∀ t, Fintype (K t)]

lemma floor_move (a : ℂ_[p]) (t : ℕ) (x : T.V (t+1)) :
    L.frame.move a (T.join (t+1) x) = T.join t (L.D t x - a • L.A t x) := by
  change (T.down L.D - a • T.down L.A) _ = _
  rw [sub_apply,smul_apply,T.down_at,T.down_at,map_sub,map_smul]

lemma morph
    (he : ∀ (a : Bar p) t (x : T.V (t+1)),
      (F t).atPoint (teichLift p a) (L.D t x - teichLift p a • L.A t x) =
      L.D t ((F (t+1)).atPoint (teichLift p a) x) -
        teichLift p a ^ Q • L.A t ((F (t+1)).atPoint (teichLift p a) x))
    (hr : ∀ (a : Bar p) t (x : T.V t), (F t).atPoint (teichLift p a) (L.R t x) =
      L.R t ((F t).atPoint (teichLift p a) x)) :
    L.frame.Morph Q (T.packed F).atPoint where
  edge a := by
    suffices ((T.packed F).atPoint (teichLift p a)).comp (L.frame.move (teichLift p a)) =
        (L.frame.move (teichLift p a ^ Q)).comp ((T.packed F).atPoint (teichLift p a)) from
      DFunLike.congr_fun this
    apply T.ext
    rintro (_|t) x
    · have hz (c : ℂ_[p]) (y : T.V 0) : L.frame.move c (T.join 0 y) = 0 := by
        change (T.down L.D - c • T.down L.A) _ = _
        rw [sub_apply,smul_apply,T.down_zero,T.down_zero,smul_zero,sub_zero]
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hz,map_zero,T.packed_eval,hz]
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,floor_move,T.packed_eval,
      T.packed_eval,floor_move,he]
  sign a := by
    suffices ((T.packed F).atPoint (teichLift p a)).comp T.sign =
        T.sign.comp ((T.packed F).atPoint (teichLift p a)) from DFunLike.congr_fun this
    apply T.ext
    intro t x
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,T.sign_at,map_smul,
      T.packed_eval,T.sign_at]
  proj a := by
    suffices ((T.packed F).atPoint (teichLift p a)).comp (T.diag L.R) =
        (T.diag L.R).comp ((T.packed F).atPoint (teichLift p a)) from DFunLike.congr_fun this
    apply T.ext
    intro t x
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,T.diag_at,T.packed_eval,
      T.packed_eval,T.diag_at,hr]
end Ladder
end Tower
end Interior
end GammaProg
end
end

/- Flow -/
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

variable {n m : ℕ} {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}

variable [LinearOrder (Option B)] (hp : 2 ≤ p) [NeZero n]

variable {A} (e : A ≃ Fin d ⊕ Fin l)

abbrev sOp (h : Move S S n 1) (t : ℕ) :
    Family p ((storey hb S e).X t).weight (Keys p n B t) := shelfOp A hb hp h t

def flow (h : Steps S S n 1) := (storey hb S e).packed (sOp hb hp e h.move)

lemma flow_rule (h : Steps S S n 1) :
    (flow hb hp e h).Covariant (p^n) (Deformed.ladder hb S e).frame.Y :=
  (storey hb S e).packed_rule (sOp hb hp e h.move) (Deformed.ladder hb S e).Y (Deformed.ladder hb S e).ny
    (shelf_rule A hb hp h.move)

lemma shelf_proj (h : Steps S S n 1) (a : Bar p) (t : ℕ) (x : Rank.Tate.Ball p (Room A B t)) :
    (shelfOp A hb hp h.move t).atPoint (teichLift p a) ((Deformed.family hb S e 0).fullProj t x) =
    (Deformed.family hb S e 0).fullProj t ((shelfOp A hb hp h.move t).atPoint (teichLift p a) x) := by
  rw [shelf_move A hb hp h a]
  let R := ride hp hb A (S.shrink a) (S.shrink (a^(p^n))) n 1
  apply Flat.ext
  intro I
  obtain ⟨i,rfl⟩ := (facePerm R.π t).surjective I
  rw [R.move,Data.project,Data.project,R.move]
  exact (ride_chain e hp hb (h.shrink a)).project t _ i.property _ |>.symm

lemma shelf_edge (h : Steps S S n 1) (a : Bar p) (t : ℕ) (x : Rank.Tate.Ball p (Room A B (t+1))) :
    (shelfOp A hb hp h.move t).atPoint (teichLift p a)
      ((Deformed.family hb S e 0).lower t x - teichLift p a • Deformed.delta hb S e t x) =
    (Deformed.family hb S e 0).lower t ((shelfOp A hb hp h.move (t+1)).atPoint (teichLift p a) x) -
      teichLift p a ^ (p^n) • Deformed.delta hb S e t ((shelfOp A hb hp h.move (t+1)).atPoint (teichLift p a) x) := by
  rw [← Deformed.affine_body,← Deformed.affine_body,shelf_move A hb hp h a,shelf_move A hb hp h a,
    ← teichLift_pow,← still_shrink,← still_shrink]
  exact ((ride_chain e hp hb (h.shrink a)).full t x).symm

theorem flow_morph (h : Steps S S n 1) :
    (Deformed.ladder hb S e).frame.Morph (p^n) (flow hb hp e h).atPoint :=
  (Deformed.ladder hb S e).morph (sOp hb hp e h.move) (shelf_edge hb hp e h) (shelf_proj hb hp e h)
end Stage
end GpFruit
end
end

section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Interior
open Poles Joint Splice
variable {p : ℕ} [Fact p.Prime] {I J : Type} {w : I → PosReal} {v : J → PosReal}
namespace Close

lemma kron' {X Y : Endo p w} {A B : Endo p v} (x : Close X Y) (a : Close A B)
    (hx : ‖X‖ ≤ 1) (hb : ‖B‖ ≤ 1) : Close (kron X A) (kron Y B) := by
  have he : kron X A - kron Y B = kron X (A-B) + kron (X-Y) B := by
    apply by_pairs
    intro u t
    rw [sub_apply,add_apply,act,act,act,act,sub_apply,sub_apply,Frame.ps,Frame.qs]
    abel
  rw [Close,he]
  exact (Mahler.op_ultra _ _).trans (max_le
    ((Joint.bound _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans a))
    ((Joint.bound _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans x)))
end Close
namespace Frame

structure Related (F G : Frame p w) : Prop where
  a : Close F.A G.A
  g : Close F.G G.G
  h : Close F.h G.h
  out : Close F.P G.P

variable {F G : Frame p w} {L M : Frame p v}

lemma Related.tensor (f : F.Related G) (l : L.Related M) :
    (F.product L).Related (G.product M) where
  a := (f.a.kron' (Close.same (1:Endo p v)) F.na ContinuousLinearMap.norm_id_le).plus
    (f.g.kron' l.a F.ng M.na)
  g := f.g.kron' l.g F.ng M.ng
  h := (f.h.kron' (Close.same (1:Endo p v)) F.nh ContinuousLinearMap.norm_id_le).plus
    (f.out.kron' l.h F.np M.nh)
  out := f.out.kron' l.out F.np M.np

structure Prepared (F : Frame p w) : Prop where
  base : FiniteDimensional ℂ_[p] F.Base
  reference : ∃ G, G.Seeds ∧ F.Related G

theorem Prepared.prod (f : F.Prepared) (l : L.Prepared) : (F.product L).Prepared where
  base := F.product_base L f.base l.base
  reference := by
    obtain ⟨G,hg,fg⟩ := f.reference
    obtain ⟨M,hm,lm⟩ := l.reference
    exact ⟨G.product M,hg.prod hm,fg.tensor lm⟩

end Frame
namespace Tower.Ladder
variable {T : Tower p} {C L : T.Ladder}

lemma related (hd : ∀ t, Close (L.D t) (C.D t)) (ha : ∀ t, Close (L.A t) (C.A t))
    (hk : ∀ t, Close (L.k t) (C.k t)) : L.frame.Related C.frame where
  a := fold_close (T:=T) (a:=1) (b:=0) (f:=L.A) (g:=C.A) ha
  g := Close.same _
  h := by
    apply fold_close (T:=T) (a:=0) (b:=1) (f:=L.h) (g:=C.h)
    rintro (_|i)
    · exact hk 0
    rw [h,h]
    exact (hk _).comp ((Close.same _).sub ((hk i).comp (hd i) (L.nk _) (C.nd _)))
      (L.nk _) (short _ _ (C.nk _) (C.nd _))
  out := by
    apply fold_close (T:=T) (a:=0) (b:=0) (f:=L.P) (g:=C.P)
    rintro (_|i)
    · rw [P,P]
      exact (Close.same _).sub ((hd 0).comp (hk 0) (L.nd _) (C.nk _))
    exact Close.same _
end Tower.Ladder
end GammaProg.Interior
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
variable {p t d l r : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (hb : 1 ≤ Fintype.card B) (S : Stage p B)
variable [LinearOrder (Option B)] (e : A ≃ Fin d ⊕ Fin l)

lemma related : (ladder hb S e).frame.Related (Stage.ladder hb S e).frame :=
  Tower.Ladder.related (origin_close hb S e) (delta_close hb S e) (adjustment hb S e).near_back

def out : Sheet p A B 0 →L[ℂ_[p]] Sp p (storey hb S e).W :=
  (ladder hb S e).frame.Z.comp (((storey hb S e).join 0).comp (put (origin (Option B))))

lemma out_zero (x : Sheet p A B 0) (hx : project e p B 0 x = 0) : out hb S e x = 0 := by
  refine ((ladder hb S e).first (put (origin (Option B)) x)).trans ?_
  have hz : (ladder hb S e).R 0 (put (origin (Option B)) x) = 0 :=
    (Stage.family hb S e 0).project_origin x hx
  rw [hz,map_zero,map_zero]

lemma out_edge (i : Option B) (x : Sheet p A B 1) :
    out hb S e (diff A hb (S.shrink 0) 0 i x) = 0 := by
  rw [diff_shrink,teichLift_zero]
  obtain ⟨u,hu⟩ := (family hb S e 0).edge_origin i x
  change (ladder hb S e).frame.Z ((storey hb S e).join 0
    (put (origin (Option B)) ((family hb S e 0).D 0 i x))) = 0
  rw [← hu]
  exact (ladder hb S e).first_kill _

variable [LinearOrder A] (e' : A ≃ Fin d ⊕ Fin (r-d))

theorem finite_via (hs : S.Past) (hr : Fintype.card B + 1 ≤ r) {N : ℕ}
    (H : ∀ T : Stage p B, ∀ F : Sheet p A B 0 →L[ℂ_[p]] Sp p (storey hb S e').W,
      Witness e' hb T 0 F → Nuclear.Within F.toLinearMap.range N) :
    Nuclear.Within (ladder hb S e').frame.Base N := by
  have ha := Fintype.card_congr e'
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ha
  letI : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T,_,ht⟩ := hs
  have h : Move (T.shrink 0) (S.shrink 0) 2 1 := by
    refine ⟨ht.1,fun i => ?_⟩
    simp only [Stage.shrink,ht.2,zero_mul,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have hn : Nuclear.Within (out hb S e').toLinearMap.range N := by
    refine convert_rank hb h (out hb S e') ?_ (H (T.shrink 0) _ ?_)
    · intro x
      rw [← sub_eq_zero,← map_sub]
      apply out_zero
      rw [map_sub,project_trim,sub_self]
    have hz : (T.shrink 0).scalar = 0 := funext fun i => T.shrink_zero i
    rw [← hz]
    apply of_model_edges
    · intro x hx
      change out hb S e' (convertRows hb h A x) = 0
      apply out_zero
      rw [convert_project,hx,map_zero]
    intro i x
    change out hb S e' (convertRows hb h A (modelDiff A hb (T.shrink 0) 0 i x)) = 0
    rw [convert_edge]
    exact out_edge _ _ _ _ _
  apply hn.sub
  rintro _ ⟨x,rfl⟩
  let y : Rank.Tate.Ball p (Room A B 0) := (storey hb S e').get 0 x
  refine ⟨get (origin (Option B)) y,?_⟩
  change (ladder hb S e').frame.Z ((storey hb S e').join 0 (put _ (get _ y))) = _
  rw [Data.put_origin]
  exact (ladder hb S e').concentrated x

lemma prepared (hs : S.Past) (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B) :
    (ladder hb S e').frame.Prepared where
  base := (finite_via hb S e' hs hr (fun _ _ hw => hw.at_zero hr hd)).1
  reference := ⟨_,sown hb S e' hr hd,related hb S e'⟩
end GpFruit.Stage.Deformed
end
end

section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg
open Poles Joint Poles.Window
variable {p Q : ℕ} [Fact p.Prime] {B I : Type} {w : I → PosReal}

namespace Available
lemma tighter {A : Joint.Endo p w} (h : ‖A‖ ≤ 1)
    (hf : FiniteDimensional ℂ_[p] A.toLinearMap.range) :
    Available fun F : Scene p => BoundedInv (Splice.gauge F.W A) (5/4) := by
  obtain ⟨l,hn,he⟩ := Roll.kill h hf
  obtain ⟨t,ht,b,_,_,_,hg⟩ := Affinoid.select l.toFinset
    (fun a ha => hn a (List.mem_toFinset.mp ha))
  have hp : ∀ᶠ r : ℝ in 𝓝 1, r^(2*l.length) < 5/4 :=
    ((continuousAt_id.pow (2*l.length)).tendsto).eventually (gt_mem_nhds (by norm_num))
  refine ⟨t,ht,?_⟩
  filter_upwards [hg,hp] with r hr hz
  rintro F rfl hs
  have fit (x) (hx : x ∈ l) : F.W.Fits x := by
    rcases hr F.W.large x (List.mem_toFinset.mpr hx) with h|⟨a,ha,hb⟩
    · exact .inl h
    obtain ⟨b,hh⟩ := hs.2 a.val a.property
    exact .inr ⟨b,ha,by rw [hh];exact hb⟩
  obtain ⟨V,hv,h₁,h₂⟩ := Roll.resolvent F.W h he hs.1 fit
  exact ⟨V,hv.trans hz.le,h₁,h₂⟩

end Available

end GammaProg
end
end
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p : ℕ} [Fact p.Prime] {I B : Type} {w : I → PosReal}
variable {W : Window p B} {U P : Joint.Endo p w}
structure ExactCut (W : Window p B) (U P : Joint.Endo p w)  : Prop extends Gate W U P where
  tight : Window.BoundedInv (gauge W (U.comp P)) (5/4)
lemma ExactCut.solve (g : ExactCut W U P) (x : Sp p (cross W.w w)) :
    ∃ y, up W P y = y ∧ gauge W U y = up W P x ∧ ‖y‖ ≤ 5/4 * ‖x‖ := by
  obtain ⟨V,hv,_,hr⟩ := g.tight
  let y := V (up W P x)
  have he : gauge W (U.comp P) y = up W P x := by
    rw [show y = V _ from rfl,← mul_apply_eq_comp,hr,one_apply_eq_self]
  have hs : up W P y = y := by
    have h := congrArg (up W P) he
    rw [g.project,Splice.gauge,sub_apply,one_apply_eq_self,map_sub,comp_lin,g.keep] at h
    rw [Splice.gauge,sub_apply,one_apply_eq_self] at he
    exact sub_left_injective (h.trans he.symm)
  refine ⟨y,hs,(g.exact hs).symm.trans he,?_⟩
  exact (V.le_of_opNorm_le hv _).trans
    (mul_le_mul_of_nonneg_left (stiff ((up_norm _).trans g.small) _) (by norm_num))
namespace Frame
variable {F : Frame p w}
theorem Stable.exact_cut (h : F.Stable P) (hf : FiniteDimensional ℂ_[p] P.toLinearMap.range) :
    Available fun f : Scene p => ExactCut f.W (F.A.comp F.h) P := by
  have hn : ‖(F.A.comp F.h).comp P‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (one_bound ((ContinuousLinearMap.opNorm_comp_le _ _).trans (one_bound F.na
        (norm_nonneg _) F.nh)) (norm_nonneg _) h.small)
  have he : FiniteDimensional ℂ_[p] ((F.A.comp F.h).comp P).toLinearMap.range := by
    change FiniteDimensional ℂ_[p] (((F.A.comp F.h).toLinearMap.comp P.toLinearMap).range)
    rw [LinearMap.range_comp];infer_instance
  exact (Available.tighter hn he).monotone fun _ hi => ⟨⟨h.small,h.idem,h.ha.comp h.hh,by
    obtain ⟨u,hu,he,hv⟩ := hi
    exact ⟨u,hu.trans (by norm_num),he,hv⟩⟩,hi⟩

end Frame
end GammaProg.Interior
end
end

section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p : ℕ} [Fact p.Prime] {I B : Type} {w : I → PosReal}
variable {W : Window p B} {U V P R : Endo p w}

def Approx (W : Window p B) (U P : Endo p w) (η : ℝ) : Prop :=
  ∀ x : Sp p (cross W.w w), ∃ y, ‖y‖ ≤ 2 * ‖x‖ ∧
    ‖up W P x - Splice.gauge W U y‖ ≤ η * ‖x‖

lemma lin_diff (U V : Endo p w) (x : Sp p (cross W.w w)) :
    lin W U x - lin W V x = lin W (U-V) x := by
  suffices lin W U - lin W V = lin W (U-V) from DFunLike.congr_fun this x
  apply by_pairs
  intro f z
  rw [sub_apply,lin_pair,lin_pair,lin_pair,sub_apply,Frame.qs]

lemma lin_small (hr : W.r ≤ 5/4) {η : ℝ} (hv : ‖V‖ ≤ η)
    {x y : Sp p (cross W.w w)} (hy : ‖y‖ ≤ 5/4 * ‖x‖) :
    ‖lin W V y‖ ≤ 5/4 * η * (5/4 * ‖x‖) := by
  have h : ‖lin W V‖ ≤ 5/4 * η := (Joint.bound _ _).trans
    (mul_le_mul (W.shift_bound.trans hr) hv (norm_nonneg _) (by norm_num))
  exact (ContinuousLinearMap.le_of_opNorm_le _ h _).trans
    (mul_le_mul_of_nonneg_left hy ((norm_nonneg _).trans h))

lemma ExactCut.improve {η : ℝ} (hη : 0 ≤ η) (h : ExactCut W V P)
    (hr : W.r ≤ 5/4) (hc : Close U V)
    (ht : ‖(U-V).comp P - R.comp ((U-V).comp P)‖ ≤ ((4/5)*η)/2)
    (ha : Approx W U R η) : Approx W U P ((4/5)*η) := by
  intro x
  obtain ⟨y,hp,he,hy⟩ := h.solve x
  let z := up W P x - Splice.gauge W U y
  have hz : z = lin W (U-V) y := by
    unfold z
    rw [← he,Splice.gauge,Splice.gauge,sub_apply,sub_apply,sub_sub_sub_cancel_left,lin_diff]
  have hz' : z = lin W ((U-V).comp P) y := by rw [hz,← lin_comp,hp]
  have hs : ‖z‖ ≤ 4/5 * ‖x‖ := by
    rw [hz]
    refine (lin_small hr (show ‖U-V‖ ≤ 1/2 from hc) hy).trans ?_
    linarith [norm_nonneg x]
  have hs' : ‖z - up W R z‖ ≤ 4/5 * η * ‖x‖ := by
    rw [hz',comp_lin,lin_diff]
    refine (lin_small hr ht hy).trans ?_
    nlinarith [mul_nonneg hη (norm_nonneg x)]
  obtain ⟨u,hu,he'⟩ := ha z
  refine ⟨y+u,(WeightedC0.norm_add_le_max _ _).trans (max_le ?_ ?_),?_⟩
  · linarith [norm_nonneg x]
  · linarith [norm_nonneg x]
  rw [map_add,← sub_sub]
  change ‖z - Splice.gauge W U u‖ ≤ _
  rw [← sub_add_sub_cancel z (up W R z)]
  apply (WeightedC0.norm_add_le_max _ _).trans
  refine max_le hs' (he'.trans ?_)
  rw [mul_right_comm (4/5),mul_comm _ η]
  exact mul_le_mul_of_nonneg_left hs hη

namespace Frame
variable {F G : Frame p w}

lemma Seeds.next_cut (h : G.Seeds) (A : Endo p w) (ha : IsNuclear A) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset I, G.Stable (truncProj t) ∧ ‖A - (truncProj t).comp A‖ ≤ ε := by
  let s := (Filter.eventually_cofinite.mp (ha.eventually (gt_mem_nhds hε))).toFinset
  obtain ⟨t,ht,hs⟩ := h.extend s
  refine ⟨t,hs,?_⟩
  apply norm_sub_truncProj_comp_le _ _ hε.le
  intro i hi
  by_contra hh
  exact hi (ht (by simpa [s] using not_lt.mpr (le_of_not_ge hh)))

lemma Related.approx (h : F.Related G) (hg : G.Seeds) (n : ℕ)
    {s : Finset I} (hs : G.Stable (truncProj s)) :
    Available fun f : Scene p => Approx f.W (F.A.comp F.h) (truncProj s) ((4/5)^n) := by
  induction n generalizing s with
  | zero =>
    refine ⟨∅,notMem_empty _,Eventually.of_forall fun r f _ _ x => ⟨0,by simp,?_⟩⟩
    rw [map_zero,sub_zero,pow_zero,one_mul]
    exact stiff_up hs.small _
  | succ n ih =>
    let U := F.A.comp F.h
    let V := G.A.comp G.h
    have hi : IsNuclear (truncProj (p:=p) (w:=w) s) :=
      IsNuclear.of_truncProj_comp s (1:Endo p w)
    obtain ⟨t,ht,hn⟩ := hg.next_cut _ (hi.comp_left (U-V))
      (by positivity : 0 < ((4/5)*((4/5:ℝ)^n))/2)
    have hw : ∀ᶠ r : ℝ in 𝓝 1, r ≤ 5/4 := eventually_le_nhds (by norm_num)
    have hp := hs.exact_cut (trunc_finite s)
    refine ((hp.joint (ih ht)).joint (Available.near hw)).monotone ?_
    intro f h'
    rw [pow_succ']
    exact h'.1.1.improve (by positivity) h'.2 (h.a.comp h.h F.na G.nh) hn h'.1.2

lemma Related.gates (h : F.Related G) (hg : G.Seeds) {s : Finset I}
    (hs : G.Stable (truncProj s)) {ε : ℝ} (hε : 0 < ε) :
    Available fun f : Scene p => Approx f.W (F.A.comp F.h) (truncProj s) ε := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (4/5:ℝ) < 1)
  refine (h.approx hg n hs).monotone ?_
  intro f ha x
  obtain ⟨y,hy,he⟩ := ha x
  exact ⟨y,hy,he.trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))⟩

end Frame
end GammaProg.Interior
end
end


end
