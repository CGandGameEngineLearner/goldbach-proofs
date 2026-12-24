import Conjectures.Goldbach.DswStepGammaProgression.Corners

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
