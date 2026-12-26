import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecStarLimit
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroStarPassive

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowRecStarGroups
/-! # All terminal aggregates on the zero star -/

noncomputable section
namespace D7.RowRec
open Trunk (widths zeroRows degree direct)
open D7.Zero (LabelField JointField formalZ varY constY labelZ rowWeight bucket phi psi plain
  chosen labelSum typeValue)

variable {K : Type} [Field K] (y z a : K) {s t u v : Trunk.Side}

lemma grouped_star (s t : Trunk.Side) :
    rawStar y z a s t = rowWeight z (spokeTest y a s) s +
      (a*chosen y s)*typeValue y z (markedHeads s t) := by
  have add : rowWeight z (spokeTest y a s) s =
      rowWeight z (fun p => plain y a s*phi y a p) s +
        rowWeight z (fun p => (a*chosen y s)*psi y p) s := by
    simp only [rowWeight,spokeTest,add_mul,Multiset.sum_map_add]
  rw [rawStar,starLoad,add,D7.Zero.row_weight_scale,D7.Zero.row_weight_scale]
  ring

lemma StarData.marked_eq (e : StarData s t u v) (hs : (zeroRows s).sum=(zeroRows u).sum) :
    markedHeads s t=markedHeads u v := by
  have h := e.upper_heads
  rw [upperHeads,upperHeads,hs] at h
  exact add_right_cancel h

lemma StarData.equal_test (e : StarData s t u v) (hs : (zeroRows s).sum=(zeroRows u).sum)
    (hy : y≠0) (hy' : y≠1) (rule : y+a=z*(1+a)) (reg : D7.Zero.RegularShares y a) :
    rowWeight z (spokeTest y a s) s=rowWeight z (spokeTest y a s) u := by
  have k := e.raw_star y z a hy hy' rule reg
  have b : plain y a s=plain y a u := by rw [plain,plain,e.spokes]
  have c : chosen y s=chosen y u := by rw [chosen,chosen,e.radius,e.spokes]
  have w : spokeTest y a s=spokeTest y a u := by
    funext p;rw [spokeTest,spokeTest,b,c]
  rw [grouped_star,grouped_star,e.marked_eq hs,c,←w] at k
  exact add_right_cancel k

theorem StarData.spoke_groups (e : StarData s t u v) (h : 2≤(zeroRows s).card) (p : ℕ) :
    bucket s p=bucket u p := by
  by_cases m : p ∈ widths s
  · let S := (widths s).toFinset
    have pos : ∀ q ∈ S, 0<q := fun _ hm => Trunk.widths_positive s _ (Multiset.mem_toFinset.mp hm)
    let f := fun j => form curve (bucket s j)-form curve (bucket u j)
    apply curve_injective
    apply sub_eq_zero.mp
    have hd : 0<degree s := Trunk.centre_positive e.trees.left
    apply independent_limit (last_multiplier s hd) pos (spokeTest labelZ lastTilt s)
      (fun _ hj => last_spoke s (pos _ hj)) f _ p (Multiset.mem_toFinset.mpr m)
    have un : labelZ≠1 := by
      intro r
      have w : AtValue 0 labelZ formalZ := at_literal _ _
      rw [r] at w
      exact D7.Zero.formalZ_ne (w.unique (at_one _))
    have hw : ∀ q ∈ widths s, q∈S := fun _ hm => Multiset.mem_toFinset.mpr hm
    have hv : ∀ q ∈ widths u, q∈S := by rw [←e.spokes];exact hw
    have k := e.equal_test labelZ (varY LabelField)⁻¹ lastTilt (e.spoke_total h)
      (constY_ne (D7.Zero.varY_ne _)) un last_rule last_regular
    rw [D7.Zero.bucket_sum _ s S _ hw,D7.Zero.bucket_sum _ u S _ hv] at k
    simp only [f,map_sub,reLabel_row,mul_sub,Finset.sum_sub_distrib,k,sub_self]
  rw [D7.Zero.bucket_empty m,D7.Zero.bucket_empty (show p ∉ widths u from e.spokes ▸ m)]

end D7.RowRec
end

-- Original module D7.RowRecStarOne
/-!
# Structural information for a single zero edge

At a single spoke, its complete list of labels together with those
of the zero centre is known. The rows of the other side are already
known individually by the marked rising product.
-/

noncomputable section
namespace D7.RowRec
open Trunk (degree widths leaves zeroRows positive direct centreType childType)
open State (effective)

structure OneSpoke (s t u v : Trunk.Side) : Prop extends StarData s t u v where
  edge : (zeroRows s).card=1

variable {s t u v : Trunk.Side}

def lowerTips (s : Trunk.Side) := ((positive s).map Prod.snd).sum

def outerTips (s t : Trunk.Side) := lowerTips s + (direct t + lowerTips t)

lemma OneSpoke.right (e : OneSpoke s t u v) : (zeroRows u).card=1 := e.count.symm.trans e.edge

lemma OneSpoke.reverse (e : OneSpoke s t u v) : OneSpoke u v s t := ⟨e.reversed,e.right⟩

lemma OneSpoke.spoke_eq (e : OneSpoke s t u v) : spoke s=spoke u := by
  have h := e.spokes
  rwa [one_width e.edge,one_width e.right,Multiset.singleton_inj] at h

lemma star_effective (s : Trunk.Side) : degree s=effective s+(zeroRows s).card := by
  rw [Trunk.direct_total,Trunk.zero_widths,effective]
  omega

lemma OneSpoke.effective_eq (e : OneSpoke s t u v) : effective s=effective u := by
  have h := e.radius
  rw [star_effective,star_effective,e.count] at h
  exact add_right_cancel h

lemma OneSpoke.direct_count (e : OneSpoke s t u v) : (direct s).card=(direct u).card := by
  have h := congrArg Multiset.card e.bare_labels
  rw [bareLabels,bareLabels,Multiset.card_add,Multiset.card_add] at h
  exact add_right_cancel (h.trans (congrArg ((direct u).card+·) e.spoke_eq.symm))

lemma OneSpoke.other (e : OneSpoke s t u v) : zeroRows t=zeroRows v := by
  by_cases ht : zeroRows t=0
  · exact ht.trans (e.no_other ht).symm
  have h := star_single_factor e.toOne e.edge e.right
  rw [show leaves t=leaves v from congrArg Prod.snd (e.mark ht)] at h
  exact formal_known _ h

lemma outer_tips (s t : Trunk.Side) :
    Trunk.terminals s+Trunk.terminals t=bareLabels s + (zeroRows t).sum + outerTips s t := by
  rw [Trunk.terminals,Trunk.terminals,State.tip_split,State.tip_split]
  unfold outerTips lowerTips bareLabels
  ac_rfl

lemma OneSpoke.outer (e : OneSpoke s t u v) : outerTips s t=outerTips u v := by
  have h := e.trees.tips
  rw [outer_tips,outer_tips,e.bare_labels,e.other] at h
  exact add_left_cancel h

lemma OneSpoke.completed (e : OneSpoke s t u v) (h : direct s=direct u) :
    Single.Prepared s t u v := by
  refine ⟨?_,e.other,h,e.near,e.far,e.mark⟩
  have k := e.bare_labels
  rw [bareLabels,bareLabels,h] at k
  rw [one_row e.edge,one_row e.right,oneRow,oneRow,add_left_cancel k]

end D7.RowRec
end

-- Original module D7.RowRecStarOneRoot
/-!
# Exact factors at equal ordinary variables

The lit head and its zero children form one term in the product
over the positive neighbours. When it has no zero children it
can be included without specifying which marked type belongs to it.
-/

noncomputable section
namespace D7.RowRec
open Trunk (degree leaves zeroRows direct positive centreType childType)
open State (terminalProd starProd effective darkTerm litTerm thirdChild)

variable {K : Type} [CommRing K] (x y z g k : K) {s t u v : Trunk.Side}

def rootEntry (a : Trunk.Kind) := k + x*y^a.1*z^a.2

def rootSet (s : Trunk.Side) := (((positive s).map childType).map (rootEntry x y z k)).prod

def darkSet (t : Trunk.Side) :=
  ((zeroRows t).map (darkTerm x x y z g k x)).prod

def headSet (t : Trunk.Side) :=
  k*darkSet x y z g 1 t + x*y^effective t*z^leaves t*darkSet x y z g y t

def jointSet (s t : Trunk.Side) := rootSet x y z k s * headSet x y z g k t

def fixedSet (s t : Trunk.Side) := terminalProd x z (outerTips s t) * rootSet x y z 1 t

lemma joint_empty (s : Trunk.Side) (ht : zeroRows t=0) :
    jointSet x y z g k s t=((starInner s t).map (rootEntry x y z k)).prod := by
  have d : degree t=effective t := by rw [star_effective,ht,Multiset.card_zero,add_zero]
  rw [jointSet,headSet,starInner,Multiset.map_cons,Multiset.prod_cons,rootEntry,
    show (centreType t).1=degree t from rfl,show (centreType t).2=leaves t from rfl,d]
  simp [darkSet,ht,rootSet,mul_comm]

lemma OneSpoke.joint (e : OneSpoke s t u v) : jointSet x y z g k s t=jointSet x y z g k u v := by
  by_cases ht : zeroRows t=0
  · rw [joint_empty _ _ _ _ _ s ht,joint_empty _ _ _ _ _ u (e.no_other ht),e.inner_first]
  have same := e.inner_first
  rw [starInner,starInner,e.mark ht] at same
  have ce := (Multiset.cons_inj_right _).mp same
  have d := e.head_degree ht
  rw [star_effective,star_effective,e.other_count] at d
  simp only [jointSet,headSet,rootSet,ce,add_right_cancel d,
    show leaves t=leaves v from congrArg Prod.snd (e.mark ht),darkSet,e.other]

lemma OneSpoke.fixed (e : OneSpoke s t u v) : fixedSet x y z s t=fixedSet x y z u v := by
  rw [fixedSet,fixedSet,e.outer,rootSet,rootSet,e.inner_last]

lemma terminal_add (c d : Row) :
    terminalProd x z (c+d)=terminalProd x z c * terminalProd x z d := by
  simp [terminalProd]

lemma star_add (c d : Row) : starProd x y z (c+d)=starProd x y z c * starProd x y z d := by
  simp [starProd]

lemma terminal_rows (L : Multiset Trunk.Tag) :
    (L.map (fun a => terminalProd x z a.2)).prod=terminalProd x z (L.map Prod.snd).sum := by
  induction L using Multiset.induction_on with
  | empty => simp [terminalProd]
  | cons a L ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.map_cons,Multiset.sum_cons,terminal_add]

lemma root_ordinary (s : Trunk.Side) :
    ((positive s).map (litTerm x x y z x)).prod =
      rootSet x y z 1 s * terminalProd x z (lowerTips s) := by
  have h : litTerm x x y z x = fun a =>
      rootEntry x y z 1 (childType a) * terminalProd x z a.2 := by
    funext a;rw [litTerm,rootEntry,add_mul,one_mul];rfl
  rw [h,Multiset.prod_map_mul,terminal_rows,rootSet,Multiset.map_map];rfl

lemma root_third (s : Trunk.Side) :
    ((positive s).map (thirdChild x x y z)).prod =
      rootSet x y z y s * terminalProd x z (lowerTips s) := by
  have h : thirdChild x x y z = fun a =>
      rootEntry x y z y (childType a) * terminalProd x z a.2 := by
    funext a;rw [thirdChild,rootEntry,add_mul];rfl
  rw [h,Multiset.prod_map_mul,terminal_rows,rootSet,Multiset.map_map];rfl

end D7.RowRec
end

-- Original module D7.RowRecStarOneCore
/-! # The exact joined evaluation on a single-spoke tree -/

noncomputable section
namespace D7.RowRec
open Trunk (leaves zeroRows direct)
open State (terminalProd starProd effective darkTerm upperThree)
open D7.Zero (darkThird)

variable {K : Type} [CommRing K] (x y z g : K) {s t u v : Trunk.Side}

def litBase (t : Trunk.Side) :=
  terminalProd x z (direct t) * (rootSet x y z 1 t * terminalProd x z (lowerTips t))

def edgeCore (s t : Trunk.Side) :=
  y * jointSet x y z g 1 s t * terminalProd x z (direct s) *
      (darkTerm x x y z g 1 x (oneRow s) + x*y^effective s*darkTerm x x y z g y x (oneRow s)) +
    g * jointSet x y z g y s t * starProd x y z (direct s) * darkThird x z y (oneRow s)

lemma star_joined (s : Trunk.Side) (ht : leaves t≠0) :
    State.scaledCore (n:=2) x x y z g s t =
      y*(upperThree x x y z g s 0+x*upperThree x x y z g s 1)*
        (upperThree x x y z g t 0+x*upperThree x x y z g t 1) +
      g*upperThree x x y z g s 2*(y*upperThree x x y z g t 0+x*upperThree x x y z g t 1) := by
  change State.joined x x y g (upperThree x x y z g s) (upperThree x x y z g t) = _
  simp [State.joined,State.vertex,State.transfer,Fin.sum_univ_three,State.no_third x x y z g ht]
  ring

lemma lit_joined (t : Trunk.Side) (k : K) :
    k*upperThree x x y z g t 0+x*upperThree x x y z g t 1 =
      litBase x y z t*headSet x y z g k t := by
  obtain ⟨a,b⟩ := State.upper_states x x y z g t
  rw [a,b,State.leftState,State.rightState,State.ordinaryTerm,State.ordinaryTerm,root_ordinary,
    litBase,headSet,darkSet,darkSet]
  ring

lemma edge_core (hs : leaves s=0) (ht : leaves t≠0) (h : (zeroRows s).card=1) :
    State.scaledCore (n:=2) x x y z g s t=fixedSet x y z s t*edgeCore x y z g s t := by
  have a := lit_joined x y z g t 1
  rw [one_mul] at a
  obtain ⟨l,r⟩ := State.upper_states x x y z g s
  rw [star_joined _ _ _ _ s ht,a,lit_joined,l,r,D7.Zero.third_formula _ _ _ _ hs,
    State.leftState,State.rightState,State.ordinaryTerm,State.ordinaryTerm,root_ordinary,
    hs,pow_zero,root_third,one_row h,Multiset.map_singleton,Multiset.map_singleton,
    Multiset.map_singleton,Multiset.prod_singleton,Multiset.prod_singleton,Multiset.prod_singleton,
    fixedSet,outerTips,terminal_add,terminal_add,litBase,edgeCore,jointSet,jointSet]
  ring

theorem OneSpoke.core (e : OneSpoke s t u v) [IsDomain K] (h : y*(1+x)+g=z*(1+x+g))
    (n : fixedSet x y z s t≠0) : edgeCore x y z g s t=edgeCore x y z g u v := by
  have k := e.trees.core x x y z g h
  rw [edge_core _ _ _ _ e.bare e.lit e.edge,edge_core _ _ _ _ e.bare' e.lit' e.right,←e.fixed] at k
  exact mul_left_cancel₀ n k

end D7.RowRec
end

-- Original module D7.RowRecStarOneCross
/-!
# The two mixed products on the zero edge

After subtracting the terms with matching endpoint factors the
remaining expression is divisible by yg. Division takes place in the
field first, so the resulting identity survives at y=g=0.
-/

noncomputable section
namespace D7.RowRec
open Trunk (zeroRows direct)
open State (terminalProd starProd effective darkTerm)
open D7.Zero (darkThird)

variable {K : Type} [Field K] (x y z g : K) {s t u v : Trunk.Side}

def edgeSame (s t : Trunk.Side) :=
  y * jointSet x y z g 1 s t * (1+x*y^spoke s)*(1+x*y^effective s*y) *
      terminalProd x z (bareLabels s) -
    g * jointSet x y z g y s t * (y+x) * starProd x y z (bareLabels s)

def edgeMixed (s t : Trunk.Side) :=
  jointSet x y z g 1 s t * (1+x*y^effective s) *
      terminalProd x z (direct s) * starProd x y z (oneRow s) +
    jointSet x y z g y s t * (1+x*y^(spoke s-1)) *
      starProd x y z (direct s) * terminalProd x z (oneRow s)

lemma edge_split (h : (zeroRows s).card=1) (t : Trunk.Side) :
    edgeCore x y z g s t=edgeSame x y z g s t + y*g*edgeMixed x y z g s t := by
  rw [edgeCore,darkTerm,darkTerm,darkThird,edgeSame,edgeMixed,bareLabels,
    terminal_add,star_add,←oneRow,←spoke]
  have r : y * y^(spoke s-1) = y^spoke s := by
    rw [←pow_succ',Nat.sub_add_cancel (spoke_positive h)]
  linear_combination -g*x*jointSet x y z g y s t * starProd x y z (direct s) *
    terminalProd x z (oneRow s) * r

lemma OneSpoke.same (e : OneSpoke s t u v) :
    edgeSame x y z g s t=edgeSame x y z g u v := by
  rw [edgeSame,edgeSame,e.joint,e.joint,e.spoke_eq,e.effective_eq,e.bare_labels]

theorem OneSpoke.mixed (e : OneSpoke s t u v) (h : y*(1+x)+g=z*(1+x+g))
    (n : fixedSet x y z s t≠0) (hy : y≠0) (hg : g≠0) :
    edgeMixed x y z g s t=edgeMixed x y z g u v := by
  have k := e.core x y z g h n
  rw [edge_split _ _ _ _ e.edge,edge_split _ _ _ _ e.right,e.same] at k
  exact mul_left_cancel₀ (mul_ne_zero hy hg) (add_left_cancel k)

end D7.RowRec
end

-- Original module D7.RowRecStarOneAt
/-! # Regular specialization of the mixed endpoint terms -/

noncomputable section
namespace D7.RowRec
open Trunk (direct)
open State (terminalProd starProd effective darkTerm)
open D7.Zero (RatY)

variable {K : Type} [Field K] {r x y z g k : K} {U V Z G B : RatY K}

lemma AtValue.terminal_at (hx : AtValue r U x) (hz : AtValue r Z z) (c : Row) :
    AtValue r (terminalProd U Z c) (terminalProd x z c) :=
  at_product _ _ _ fun i _ => (at_one _).add (hx.mul (hz.pow i))

lemma AtValue.star_at (hx : AtValue r U x) (hy : AtValue r V y) (hz : AtValue r Z z) (c : Row) :
    AtValue r (starProd U V Z c) (starProd x y z c) :=
  at_product _ _ _ fun i _ => hy.add (hx.mul (hz.pow i))

lemma AtValue.roots_at (hx : AtValue r U x) (hy : AtValue r V y) (hz : AtValue r Z z)
    (hk : AtValue r B k) (s : Trunk.Side) :
    AtValue r (rootSet U V Z B s) (rootSet x y z k s) :=
  at_product _ _ _ fun a _ => hk.add ((hx.mul (hy.pow a.1)).mul (hz.pow a.2))

lemma AtValue.darks_at (hx : AtValue r U x) (hy : AtValue r V y) (hz : AtValue r Z z)
    (hg : AtValue r G g) (hk : AtValue r B k) (t : Trunk.Side) :
    AtValue r (darkSet U V Z G B t) (darkSet x y z g k t) :=
  at_product _ _ _ fun c _ => (hk.mul ((hx.terminal_at hz c).add
    ((hx.mul (hy.pow c.card)).mul (hx.terminal_at hz c)))).add
      (hg.mul (hx.star_at hy hz c))

lemma AtValue.joint_at (hx : AtValue r U x) (hy : AtValue r V y) (hz : AtValue r Z z)
    (hg : AtValue r G g) (hk : AtValue r B k) (s t : Trunk.Side) :
    AtValue r (jointSet U V Z G B s t) (jointSet x y z g k s t) :=
  (hx.roots_at hy hz hk s).mul ((hk.mul (hx.darks_at hy hz hg (at_one _) t)).add
    (((hx.mul (hy.pow (effective t))).mul (hz.pow _)).mul (hx.darks_at hy hz hg hy t)))

lemma AtValue.mixed_at (hx : AtValue r U x) (hy : AtValue r V y) (hz : AtValue r Z z)
    (hg : AtValue r G g) (s t : Trunk.Side) :
    AtValue r (edgeMixed U V Z G s t) (edgeMixed x y z g s t) :=
  ((((hx.joint_at hy hz hg (at_one _) s t).mul
        ((at_one _).add (hx.mul (hy.pow (effective s))))).mul
      (hx.terminal_at hz (direct s))).mul (hx.star_at hy hz (oneRow s))).add
    ((((hx.joint_at hy hz hg hy s t).mul ((at_one _).add (hx.mul (hy.pow (spoke s-1))))).mul
      (hx.star_at hy hz (direct s))).mul (hx.terminal_at hz (oneRow s)))

end D7.RowRec
end

-- Original module D7.RowRecStarOneZero
/-!
# The boundary value x=-1, y=g=0

The lit head cannot contribute to the selected entry at this point.
If its effective degree is zero then it has an isolated zero child,
which kills the selected entry instead.
-/

noncomputable section
namespace D7.RowRec
open Trunk (degree zeroRows positive direct)
open State (terminalProd starProd effective darkTerm)
open D7.Zero (LabelField formalZ)

variable {K : Type} [Field K] (z : K) {s t u v : Trunk.Side}

def isoTerminals (t : Trunk.Side) := ((zeroRows t).map (terminalProd (-1) z)).prod

lemma roots_origin (s : Trunk.Side) : rootSet (-1) 0 z 1 s=1 := by
  apply Multiset.prod_eq_one
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hb
  simp [rootEntry,Trunk.childType,zero_pow (State.positive_size hj).ne']

lemma dark_origin (t : Trunk.Side) (k : K) :
    darkSet (-1) 0 z 0 k t=k^(zeroRows t).card*isoTerminals z t := by
  have w : (zeroRows t).map (darkTerm (-1) (-1) 0 z 0 k (-1)) =
      (zeroRows t).map fun c => k*terminalProd (-1) z c := by
    apply Multiset.map_congr rfl
    intro c hc
    simp [darkTerm,zero_pow (D7.Zero.zero_row_positive hc).ne']
  rw [darkSet,w,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,isoTerminals]

lemma head_origin (ht : Trunk.children t≠0) (k : K) :
    headSet (-1) 0 z 0 k t=k*isoTerminals z t := by
  have h : degree t≠0 := (Trunk.centre_positive ht).ne'
  rw [star_effective] at h
  rw [headSet,dark_origin,dark_origin,one_pow,one_mul]
  by_cases e : effective t=0
  · rw [zero_pow (show (zeroRows t).card≠0 by omega),zero_mul,mul_zero,add_zero]
  rw [zero_pow e,mul_zero,zero_mul,zero_mul,add_zero]

lemma mixed_origin (hs : effective s≠0) (ht : Trunk.children t≠0) :
    edgeMixed (-1) 0 z 0 s t =
      isoTerminals z t * (terminalProd (-1) z (direct s)*starProd (-1) 0 z (oneRow s)) := by
  rw [edgeMixed,jointSet,jointSet,head_origin _ ht,head_origin _ ht,roots_origin,zero_pow hs]
  ring

lemma iso_ne (t : Trunk.Side) : isoTerminals formalZ t≠0 := by
  rw [isoTerminals,Ne,Multiset.prod_eq_zero_iff]
  intro h
  obtain ⟨c,hc,e⟩ := Multiset.mem_map.mp h
  obtain ⟨i,hi,q⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp e)
  rw [neg_one_mul,←sub_eq_add_neg] at q
  exact formal_powers i ((State.valid_zero hc).2 i hi) (sub_eq_zero.mp q).symm

end D7.RowRec
end

-- Original module D7.RowRecStarOneRay
/-!
# Taking the boundary value along x=y-1

The two endpoint types may have the same degree. The boundary
evaluation below works uniformly, since the mixed terms have already
been divided by yg.
-/

noncomputable section
namespace D7.RowRec
open Trunk (direct)
open State (effective terminalProd starProd)
open D7.Zero (formalZ formalY formalA labelZ LabelField varY_ne)

variable {s t u v : Trunk.Side}

lemma ray_x (r : LabelField) : AtValue r (formalY-1) (r-1) := (at_var _).sub (at_one _)

lemma ray_g : AtValue 0 (formalY*formalA) 0 := by
  have q := (at_var 0).mul (at_poly 0 (D7.Zero.tiltPoly formalZ))
  rw [zero_mul] at q
  exact q

lemma ray_identity :
    formalY*(1+(formalY-1))+formalY*formalA=labelZ*(1+(formalY-1)+formalY*formalA) := by
  have e : formalY+formalA=labelZ*(1+formalA) := D7.Zero.tilt_condition D7.Zero.formalZ_ne
  linear_combination formalY*e

lemma ray_fixed (s t : Trunk.Side) : fixedSet (formalY-1) formalY labelZ s t≠0 := by
  have w := (ray_x 1).terminal_at (at_literal _ formalZ) (outerTips s t)
  have k := (ray_x 0).roots_at (at_var _) (at_literal _ formalZ) (at_one _) t
  apply mul_ne_zero
  · exact w.nonzero (by simp [terminalProd,Multiset.map_const'])
  exact k.nonzero (by rw [zero_sub,roots_origin];exact one_ne_zero)

lemma ray_mixed (hs : effective s≠0) (ht : Trunk.children t≠0) :
    AtValue 0 (edgeMixed (formalY-1) formalY labelZ (formalY*formalA) s t)
      (isoTerminals formalZ t * (terminalProd (-1) formalZ (direct s)*
        starProd (-1) 0 formalZ (oneRow s))) := by
  have h := (ray_x 0).mixed_at (at_var _) (at_literal _ formalZ) ray_g s t
  rw [zero_sub,mixed_origin _ hs ht] at h
  exact h

theorem OneSpoke.origin (e : OneSpoke s t u v) (hs : effective s≠0) :
    terminalProd (-1) formalZ (direct s)*starProd (-1) 0 formalZ (oneRow s) =
      terminalProd (-1) formalZ (direct u)*starProd (-1) 0 formalZ (oneRow u) := by
  have k := e.mixed _ _ _ _ ray_identity (ray_fixed s t) (varY_ne _)
    (mul_ne_zero (varY_ne _) (D7.Zero.embedY_ne (D7.Zero.tilt_ne D7.Zero.formalZ_ne)))
  have a := ray_mixed hs e.trees.right
  rw [k] at a
  have w := a.unique (ray_mixed (e.effective_eq ▸ hs : effective u≠0) e.trees.right')
  have r : isoTerminals formalZ t=isoTerminals formalZ v := by rw [isoTerminals,isoTerminals,e.other]
  rw [←r] at w
  exact mul_left_cancel₀ (iso_ne t) w

end D7.RowRec
end

-- Original module D7.RowRecStarOneSolved
/-!
# Reading the direct labels at a single zero edge

Dividing by the known product over both endpoints leaves exactly
the reciprocal univariate product on the direct labels. Its factors
recover their exponents with multiplicities.
-/

noncomputable section
namespace D7.RowRec
open Trunk (direct zeroRows)
open State (terminalProd starProd effective univariate)
open D7.Zero (formalZ varY_ne)

variable {s t u v : Trunk.Side}

lemma reflected_zero {P Q : Poly} (h : reflectAt ℚ P=reflectAt ℚ Q) : P=Q := by
  have k : AtValue 0 (reflectAt ℚ (P-Q)) 0 := by rw [map_sub,h,sub_self];exact at_zero _
  have r := bounded_reflection k
  rw [map_zero] at r
  exact sub_eq_zero.mp r

lemma direct_reflection (c : Row) : terminalProd (-1) formalZ c =
    reflectAt ℚ (univariate c) * starProd (-1) 0 formalZ c := by
  have nz : formalZ≠0 := varY_ne _
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,univariate,starProd]
  | cons i c ih =>
    have q : 1 + -1*formalZ^i = (1-(formalZ⁻¹)^i)*(0 + -1*formalZ^i) := by
      rw [inv_pow,sub_mul,zero_add,one_mul,neg_one_mul,mul_neg,
        inv_mul_cancel₀ (pow_ne_zero _ nz)]
      ring
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,
      State.univariate_cons,map_mul,map_sub,map_one,map_pow,reflectAt_X,
      starProd,Multiset.map_cons,Multiset.prod_cons,←starProd,ih,q,←D7.Zero.formalZ]
    ring

lemma star_origin_ne (c : Row) : starProd (-1) 0 formalZ c≠0 := by
  rw [starProd,Ne,Multiset.prod_eq_zero_iff]
  intro h
  obtain ⟨i,_,eq⟩ := Multiset.mem_map.mp h
  rw [zero_add,neg_one_mul] at eq
  exact (neg_ne_zero.mpr (pow_ne_zero i (show formalZ≠0 from varY_ne _))) eq

theorem OneSpoke.tips (e : OneSpoke s t u v) : direct s=direct u := by
  by_cases hs : effective s=0
  · have h := (State.bare_parts hs).1
    have k := e.direct_count
    rw [h,Multiset.card_zero] at k
    exact h.trans (Multiset.card_eq_zero.mp k.symm).symm
  have w := e.origin hs
  rw [direct_reflection,direct_reflection,mul_assoc,mul_assoc,←star_add,←star_add,
    oneRow,oneRow,←bareLabels,←bareLabels,e.bare_labels] at w
  exact State.univariate_injective (fun _ hi => State.direct_pos s hi)
    (fun _ hi => State.direct_pos u hi)
    (reflected_zero (mul_right_cancel₀ (star_origin_ne _) w))

theorem OneSpoke.prepared (e : OneSpoke s t u v) : Single.Prepared s t u v :=
  e.completed e.tips

end D7.RowRec
end

-- Original module D7.RowRecStarTriple
/-!
# The untruncated factor cannot change first in order at least three

At one active width remove the factors common to all summands of
its column. The remaining power of the linear factor must divide the
truncated size product. A third power would give a simultaneous zero
of the first two derivatives of a split polynomial away from its roots.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L M : Multiset ℕ} {p h : ℕ}

lemma star_lin_prime (p : ℕ) : Prime (lin p) := by
  rw [lin,show X+C (p:ℚ) = X-C (-(p:ℚ)) by rw [map_neg,sub_neg_eq_add]]
  exact prime_X_sub_C _

lemma divisor_from_column {D : Poly} {f : ℕ → ℚ} (hh : 0<h)
    (hf : supported M h f) (hp : f p≠0) (hd : base M ∣ D*column M h f) : lin p^h ∣ D := by
  have le : h ≤ M.count p := le_of_not_gt fun he => hp (hf p he)
  have hm := Multiset.count_pos.mp (hh.trans_le le)
  have h₁ := (dvd_mul_right (lin p^M.count p) (base (others M p))).trans
    (by rw [←base_split];exact hd : lin p^M.count p * base (others M p) ∣ D*column M h f)
  have h₂ := dvd_mul_of_dvd_right (remainder_dvd h f hm) D
  have h₃ := dvd_sub h₁ h₂
  rw [mul_sub,sub_sub_cancel,kernel,mul_left_comm (C _) (_^_),mul_left_comm D] at h₃
  have h₄ := (pow_dvd_pow (lin p)
    (show M.count p-h+h ≤ M.count p by omega)).trans h₃
  rw [pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (star_lin_prime p).ne_zero)] at h₄
  apply (star_lin_prime p).pow_dvd_of_dvd_mul_right h _ h₄
  intro hq
  have k := at_root hq
  rw [eval_mul,eval_C] at k
  exact mul_ne_zero hp (others_nonzero _ _) k

lemma size_split_real (L : Multiset ℕ) :
    ((base L).map (Rat.castHom ℝ)).Splits := by
  have split : (base L).Splits := by
    rw [base_product]
    apply Splits.prod
    intro i _
    exact (Splits.of_natDegree_le_one (natDegree_X_add_C (i:ℚ)).le).pow _
  exact split.map _

lemma no_third_power (hl : 0<L.card) (pos : ∀ k ∈ L, 0<k) (p : ℕ) :
    ¬lin p^3 ∣ (base L).divX := by
  rintro ⟨R,hr⟩
  let φ := Rat.castHom ℝ
  have e : base L = lin p^3*(R*X)+C (eval 0 (base L)) := by
    rw [←mul_assoc,←hr,undiv,sub_add_cancel]
  have k := congrArg (Polynomial.map φ) e
  rw [lin,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,
    map_C,map_X,map_C] at k
  let a := -(φ (p:ℚ))
  have l : eval a (X+C (φ (p:ℚ)))=0 := by simp [a]
  have dn : 0<((base L).map φ).natDegree := by rw [natDegree_map,base_degree];exact hl
  have v : eval a ((base L).map φ)=0 := by
    apply D7.Jets.multiple (size_split_real L) dn
    · rw [k]
      simp [derivative_mul,derivative_pow,eval_mul,eval_pow,a]
    rw [k]
    simp [derivative_mul,derivative_pow,eval_mul,eval_pow,a]
  rw [k,eval_add,eval_mul,eval_pow,l,zero_pow (by decide : 3≠0),zero_mul,zero_add,eval_C] at v
  exact (map_ne_zero φ).mpr (base_at_zero pos) v

theorem long_column_zero {f : ℕ → ℚ} (hl : 0<L.card) (pos : ∀ k ∈ L, 0<k) (hh : 3≤h)
    (hf : supported M h f) (hd : base M ∣ (base L).divX*column M h f) :
    ∀ p, f p=0 := by
  intro p
  by_contra hp
  exact no_third_power hl pos p ((pow_dvd_pow _ hh).trans
    (divisor_from_column (by omega) hf hp hd))

end D7.RowRec
end

-- Original module D7.RowRecStarDivide
/-!
# Isolate columns from the full times truncated product

Lower jets of the isolate factor are enough to force lower jets of
the truncated factor. No bound involving the length of the truncated
side is needed.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {A B U V : Side} {z : ℕ → ℚ} {h b : ℕ}

lemma initial_product_dvd {P Q R S : Bi} (nz : jet 0 Q≠0)
    (e : P*R+Q*S=0) (low : Before h R) :
    jet 0 Q ∣ jet 0 P*jet h R := by
  have l : Before h S := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro lt
      have r : Before i R := fun j hj => low j (hj.trans lt)
      have s : Before i S := fun j hj => ih j hj (hj.trans lt)
      have a := congrArg (jet i) e
      rw [jet_add,jet_start r,jet_start s,jet_zero,low i lt,mul_zero,zero_add] at a
      exact (mul_eq_zero.mp a).resolve_left nz
  have a := congrArg (jet h) e
  rw [jet_add,jet_start low,jet_start l,jet_zero] at a
  exact ⟨-jet h S,by rw [mul_neg];exact eq_neg_of_add_eq_zero_left a⟩

lemma star_product_jet (same : profile B=profile V) (hk : 0<h) (low : earlier z B V h)
    (eq : G labels A * F b labels B=G labels U * F b labels V) :
    base (profile B) ∣ (base (profile A)).divX * column (profile B) h (entries z B V h) := by
  let op := transform (displacement z) b
  have k : trim z (input z A)*op (input z B)=trim z (input z U)*op (input z V) := by
    have t := congrArg (Polynomial.map (atLabels (direction z))) eq
    simp only [Polynomial.map_mul,labels_G,labels_F] at t
    have u := congrArg (fun p : Bi => p.comp (X-1)) t
    rw [mul_comp,mul_comp,←trim_G,←trim_G,F,F,translate_transform,translate_transform] at u
    exact u
  have e : trim z (input z A)*op (input z B-input z V) +
      op (input z V)*(trim z (input z A)-trim z (input z U))=0 := by
    rw [map_sub]
    linear_combination k
  have b₀ : jet 0 (op (input z V))=base (profile B) := by
    rw [first_transform z b 0 _ (fun _ h => by omega),jet_base,same]
  have l := jet_before same low
  have t : Before h (op (input z B-input z V)) := fun i hi =>
    (first_transform z b i _ (fun j hj => l j (hj.trans hi))).trans (l i hi)
  have d := initial_product_dvd (by rw [b₀];exact (base_monic _).ne_zero) e t
  rw [b₀,trim_base,first_transform z b h _ l,normalized_jet same hk low] at d
  exact d

theorem star_product_column (pos : ∀ k ∈ profile A, 0<k) (nonempty : 0<A.card)
    (same : profile B=profile V) (hk : 3≤h) (low : earlier z B V h)
    (eq : G labels A * F b labels B=G labels U * F b labels V) :
    ∀ p, change z B V h p=0 := by
  have q := star_product_jet same (by omega : 0<h) low eq
  have a : 0<(profile A).card := by rw [profile_card];exact nonempty
  have r := long_column_zero a pos hk (entries_support same low) q
  intro p
  exact (mul_eq_zero.mp (r p)).resolve_left (scalar_ne (by omega))

end D7.RowRec
end

-- Original module D7.RowRecStarFar
/-!
# Separating the isolate rows using their quadratic observations

Only directions of the form i ↦ r^i are needed. The existing square
polynomial gives exactly the quadratic moment along each such
direction. Higher moments then follow from the product.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Trunk (leaves zeroRows)
open D7.Zero (squareRows)

variable {A B U V : Side} {s t u v : Trunk.Side} {b : ℕ}

lemma star_quadratic (r : ℚ) (B : Side) (p : ℕ) :
    moment (values (fun i => r^i) B p) 2=eval r (squareRows B p) := by
  rw [moment,values,Multiset.map_map,squareRows]
  change _=evalRingHom r _
  rw [map_multiset_sum,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c _
  rw [Function.comp_apply,Function.comp_apply,map_pow]
  exact congrArg (·^2) (curve_at r c).symm

theorem star_full_separation (pos : ∀ k ∈ profile A, 0<k) (nonempty : 0<A.card)
    (same : profile B=profile V)
    (first : ∀ p, (group B p).sum=(group V p).sum)
    (sq : ∀ p, squareRows B p=squareRows V p)
    (eq : G labels A * F b labels B=G labels U * F b labels V) : B=V := by
  apply groups_injective
  intro p
  apply separate_rows
  intro r
  let z : ℕ → ℚ := fun i => r^i
  have all (h : ℕ) : 0<h → ∀ j, change z B V h j=0 := by
    induction h using Nat.strong_induction_on with
    | ind h ih =>
      intro ph
      by_cases high : 3≤h
      · exact star_product_column pos nonempty same high (fun i pi hi => ih i hi pi) eq
      have alt : h=1 ∨ h=2 := by omega
      rcases alt with rfl|rfl
      · exact first_from_labels z first
      intro j
      rw [change,show z=(fun i => r^i) from rfl,star_quadratic,star_quadratic,sq,sub_self]
  change values z B p=values z V p
  apply moments_determine
  · rw [values_card,values_card,same]
  exact fun h ph _ => sub_eq_zero.mp (all h ph p)

theorem star_far (e : D7.Zero.Spoked s t u v) (ht : zeroRows t≠0)
    (sq : ∀ p, squareRows (zeroRows t) p=squareRows (zeroRows v) p) :
    zeroRows t=zeroRows v := by
  have k := star_factors e.toOne
  rw [show leaves t=leaves v from congrArg Prod.snd (e.mark ht)] at k
  exact star_full_separation (Trunk.widths_positive s) (Multiset.card_pos.mpr e.present)
    e.isolates e.away sq k

end D7.RowRec
end
