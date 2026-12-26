import Conjectures.ChromaticTrees.DiameterSevenReconstruction.SingleLinked
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroPrivatePrepared

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.SingleDiagonal
/-! # The linear part and the diagonal terms of the second coefficient -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero

variable {K : Type} [Field K] (y z r : K)

def sumData (L : Multiset Entry) (b f g : Kind → K) :=
  ((L.map Prod.fst).map b).sum +
  ((incidences L).map fun p => f p.1*response (z^p.2)+g p.1*(response (z^p.2))^2).sum

lemma sum_formula (L : Multiset Entry) (b f g : Kind → K) :
    sumData z L b f g =
    (L.map fun p => b p.1+f p.1*tipShares z p.2+g p.1*tipSquare z p.2).sum := by
  induction L using Multiset.induction_on with
  | empty => simp [sumData,incidences]
  | cons p L ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,←ih]
    simp only [sumData,incidences,Multiset.cons_bind,Multiset.map_cons,
      Multiset.sum_cons,Multiset.map_add,Multiset.sum_add,Multiset.map_map,Function.comp_def,
      Multiset.sum_map_add,Multiset.sum_map_mul_left,tipSquare,tipShares]
    ring

def linearTotal (L : Multiset Entry) :=
  sumData z L (fun k => -r*typeShare y z k) (fun k => -y+typeShare y z k*(y-z)) (fun _ => 0)

def diagonal (L : Multiset Entry) :=
  sumData z L (fun k => (variance (typeShare y z k)-typeShare y z k)*r^2)
    (fun k => -2*r*variance (typeShare y z k)*(y-z))
    (fun k => -(y^2)+typeShare y z k*(y^2-z^2))

def squares (L : Multiset Entry) :=
  (L.map fun p => variance (typeShare y z p.1)*(tipShares z p.2)^2).sum

lemma linear_formula (L : Multiset Entry) :
    (L.map (firstAt y z r)).sum=linearTotal y z r L := by
  rw [linearTotal,sum_formula]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro p _
  rw [firstAt]
  ring

lemma second_formula (L : Multiset Entry) :
    (L.map (secondAt y z r)).sum=diagonal y z r L+(y-z)^2*squares y z L := by
  rw [diagonal,sum_formula,squares,←Multiset.sum_map_mul_left,←Multiset.sum_map_add]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro p _
  rw [secondAt]
  ring

lemma product_formula (L : Multiset Entry) :
    (L.map (massAt y z)).prod=edgeMass y z (L.map Prod.fst)*
      startMass z ((incidences L).map Prod.snd) := by
  induction L using Multiset.induction_on with
  | empty => simp [edgeMass,startMass,incidences]
  | cons p L ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih]
    simp only [massAt,incidences,Multiset.cons_bind,Multiset.map_cons,Multiset.map_map,
      Function.comp_def,Multiset.map_add,Multiset.prod_add,Multiset.prod_cons,edgeMass,startMass]
    ring

variable {s t u v : Trunk.Side} {j : Tag}

lemma Linked.product_eq (e : Linked s t u v j) :
    ((network s t).map (massAt y z)).prod=((network u v).map (massAt y z)).prod := by
  rw [product_formula,product_formula,e.kinds,e.incidence]

lemma Linked.first_eq (e : Linked s t u v j) :
    linearTotal y z r (network s t)=linearTotal y z r (network u v) := by
  rw [linearTotal,linearTotal,sumData,sumData,e.kinds,e.incidence]

lemma Linked.diagonal_eq (e : Linked s t u v j) :
    diagonal y z r (network s t)=diagonal y z r (network u v) := by
  rw [diagonal,diagonal,sumData,sumData,e.kinds,e.incidence]

end D7.Single
end

-- Original module D7.SingleBundle
/-! # The conditional product with the edge to the sole positive child -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero

variable {K : Type} [Field K] (y z r : K)
variable {s t u v : Trunk.Side} {j : Tag}

def bundle (s t : Trunk.Side) (j : Tag) :=
  linkedLeg y z r (marked t) (entry j) * ((nodes s).map (leg y z r)).prod

def coefficientMass (s t : Trunk.Side) (j : Tag) :=
  ((network s t).map (massAt y z)).prod * massAt y z (entry j)

def coefficientSlope (s t : Trunk.Side) (j : Tag) :=
  linearTotal y z r (network s t) + firstExtra y z (centreType t) (entry j)

def commonSecond (s t : Trunk.Side) (j : Tag) :=
  diagonal y z r (network s t) + secondExtra y z r (centreType t) (entry j)

def signal (s t : Trunk.Side) (j : Tag) :=
  squares y z (network s t) + linkedCorrection y z (marked t) (entry j)

lemma Linked.coefficients (e : Linked s t u v j) (h : regularEdge y z) :
    TwoTerms (bundle y z r s t j) (coefficientMass y z s t j) (coefficientSlope y z r s t j)
      (commonSecond y z r s t j+(y-z)^2*signal y z s t j) := by
  have a := two_terms_prod (p:=leg y z r) (b:=massAt y z) (l:=firstAt y z r) (q:=secondAt y z r)
    (nodes s) (fun p hp => leg_moment y z r h (nodes_ok _ _ hp))
  have b := link_moment y z r h (mark_ok e.trees.right) e.ok
  have c := second_formula y z r (network s t)
  rw [network,Multiset.map_cons,Multiset.sum_cons] at c
  unfold bundle
  convert b.mul a using 1
  · rw [coefficientMass,network,Multiset.map_cons,Multiset.prod_cons]
    ring
  · rw [coefficientSlope,←linear_formula,network,Multiset.map_cons,Multiset.sum_cons]
    rw [show (marked t).1=centreType t from rfl]
    ring
  rw [commonSecond,signal,show (marked t).1=centreType t from rfl]
  unfold network
  linear_combination -c

lemma Linked.mass_ne (e : Linked s t u v j) (h : regularEdge y z) :
    coefficientMass y z s t j≠0 := by
  apply mul_ne_zero _ (massAt_ne y z h e.ok)
  apply Multiset.prod_ne_zero
  intro hm
  obtain ⟨p,hp,f⟩ := Multiset.mem_map.mp hm
  exact massAt_ne y z h (network_ok s e.trees.right p hp) f

lemma Linked.mass_eq (e : Linked s t u v j) :
    coefficientMass y z s t j=coefficientMass y z u v j := by
  rw [coefficientMass,coefficientMass,e.product_eq]

lemma Linked.slope_eq (e : Linked s t u v j) :
    coefficientSlope y z r s t j=coefficientSlope y z r u v j := by
  rw [coefficientSlope,coefficientSlope,e.first_eq,e.identify]

lemma Linked.common_eq (e : Linked s t u v j) :
    commonSecond y z r s t j=commonSecond y z r u v j := by
  rw [commonSecond,commonSecond,e.diagonal_eq,e.identify]

end D7.Single
end

-- Original module D7.SingleBinary
/-! # The two-state identity on a line through the independent vertex point -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero

variable {K : Type} [Field K] (y z r : K)
variable {s t u v : Trunk.Side} {j : Tag}

lemma binary_product (s : Trunk.Side) :
    State.halfTerm (line y) (line z) (C y) (C z) (line r) s =
    rowPoly r z (direct s) * ((nodes s).map (leg y z r)).prod := by
  rw [State.halfTerm,rowPoly,nodes,childData,Multiset.map_map,Multiset.map_map]
  refine congrArg (_ * ·) (congrArg Multiset.prod (Multiset.map_congr rfl ?_))
  intro b _
  simp only [State.limbTerm,Function.comp_apply,leg,entry,childType,tag,edgeWeight,rowPoly,
    map_mul,map_pow,mul_assoc]

lemma binary_mark (h : childData t={j}) :
    State.halfTerm (line y) (line z) (C y) (C z) (line y) t +
      line r*C (edgeWeight y z (centreType t))*
        State.halfTerm (line y) (line z) (C y) (C z) (line z) t =
    linkedLeg y z r (marked t) (entry j) := by
  rw [binary_product,binary_product,nodes,h,Multiset.map_singleton,Multiset.map_singleton,
    Multiset.map_singleton,Multiset.prod_singleton,Multiset.prod_singleton]
  rfl

def conditioned (s t : Trunk.Side) (j : Tag) :=
  rowPoly r z (direct s)*bundle y z r s t j

def binaryTotal (s t : Trunk.Side) (j : Tag) :=
  conditioned y z y s t j + line y*C (edgeWeight y z (centreType s))*conditioned y z z s t j

lemma weight_image (s : Trunk.Side) :
    (C y)^ (active s).card*(C z)^leaves s = C (edgeWeight y z (centreType s)) := by
  rw [edgeWeight,map_mul,map_pow,map_pow]
  rfl

lemma binary_expand (s : Trunk.Side) (h : childData t={j}) :
    State.scaledCore (n:=2) (line y) (line z) (C y) (C z) 0 s t =
    C y*binaryTotal y z s t j := by
  rw [State.binary_core,State.twoJoin,weight_image,weight_image,
    ←mul_assoc (line y) (C (edgeWeight y z (centreType t))),
    ←mul_assoc (line z) (C (edgeWeight y z (centreType t))),
    binary_mark y z y h,binary_mark y z z h,binary_product,binary_product,
    binaryTotal,conditioned,conditioned,bundle,bundle]
  ring

theorem Linked.binary (e : Linked s t u v j) (hy : y≠0) :
    binaryTotal y z s t j=binaryTotal y z u v j := by
  have p := e.trees.core (line y) (line z) (C y) (C z) 0 (by rw [line,line];simp;ring)
  rw [binary_expand y z s e.child,binary_expand y z u e.otherChild] at p
  exact mul_left_cancel₀ (C_ne_zero.mpr hy) p

end D7.Single
end

-- Original module D7.SingleSignal
/-! # Equality of the marked quadratic expression -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero

variable {K : Type} [Field K] {f g : Polynomial K} {b d l q m n : K}

lemma propagate (p : Polynomial K) (h : TwoTerms f b l (q+d*m))
    (k : TwoTerms g b l (q+d*n)) :
    2*((p*f).coeff 2-(p*g).coeff 2) = p.coeff 0*b*d*(m-n) := by
  rw [two_product_coeff,two_product_coeff,h.base,h.slope,k.base,k.slope]
  linear_combination p.coeff 0 * (h.twice-k.twice)

variable {s t u v : Trunk.Side} {j : Tag} (y z r : K)

lemma Linked.difference (e : Linked s t u v j) (h : regularEdge y z) (p : Polynomial K) :
    2*((p*conditioned y z r s t j).coeff 2-(p*conditioned y z r u v j).coeff 2) =
    p.coeff 0*startMass z (direct s)*coefficientMass y z s t j*(y-z)^2*
      (signal y z s t j-signal y z u v j) := by
  have a := e.coefficients y z r h
  have b := e.swap.coefficients y z r h
  rw [←e.mass_eq y z,←e.slope_eq y z r,←e.common_eq y z r] at b
  rw [conditioned,conditioned,←e.tips,←mul_assoc,←mul_assoc,propagate _ a b,zero_product_coeff,
    (row_moment r z (valid_tips y z h) (fun _ => State.direct_pos s)).base]

lemma terminal_mass_ne (h : regularEdge y z) (s : Trunk.Side) :
    startMass z (direct s)≠0 := by
  apply Multiset.prod_ne_zero
  intro hm
  obtain ⟨i,hi,f⟩ := Multiset.mem_map.mp hm
  exact valid_tips y z h i (State.direct_pos _ hi) (sub_eq_zero.mp f).symm

theorem Linked.signal_eq (e : Linked s t u v j) (h : regularEdge y z)
    (hy : y≠0) (hd : y≠z) : signal y z s t j=signal y z u v j := by
  have db := e.binary y z hy
  rw [binaryTotal,binaryTotal,←e.dark_type e.toOne] at db
  have k := congrArg (fun f : Polynomial K => f.coeff 2) db
  simp only [coeff_add] at k
  have a := e.difference y z y h 1
  rw [one_mul,one_mul,show (1:Polynomial K).coeff 0=1 by simp,one_mul] at a
  have b := e.difference y z z h (line y*C (edgeWeight y z (centreType s)))
  rw [zero_product_coeff,(minus_line y).base,show (C (edgeWeight y z (centreType s))).coeff 0=edgeWeight y z (centreType s) by simp] at b
  have hw := edge_regular_centre y z h e.trees.left
  have ne := mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hw.symm)
    (terminal_mass_ne y z h s)) (e.mass_ne y z h)) (pow_ne_zero 2 (sub_ne_zero.mpr hd))
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ ne
  rw [mul_zero]
  linear_combination 2*k-a-b

end D7.Single
end

-- Original module D7.SingleRatio
/-! # Constant and linear coefficients at a regular rational specialization -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open D7.Zero

variable {F : Type} [Field F]

def Ratio (f : RatY F) (a b : F) : Prop :=
  ∃ p q : Polynomial F, q.coeff 0≠0 ∧ f*embedY F q=embedY F p ∧
    p.coeff 0=a*q.coeff 0 ∧ p.coeff 1=b*q.coeff 0+a*q.coeff 1

variable {f g : RatY F} {a b c d : F}

lemma polynomial_ratio (p : Polynomial F) : Ratio (embedY F p) (p.coeff 0) (p.coeff 1) :=
  ⟨p,1,by simp,by simp,by simp,by simp [coeff_one]⟩

lemma fixed_ratio (a : F) : Ratio (constY a) a 0 := by
  simpa [constY] using polynomial_ratio (C a)

lemma zero_ratio (F : Type) [Field F] : Ratio (0:RatY F) 0 0 := by
  simpa using polynomial_ratio (0:Polynomial F)

lemma Ratio.add (h : Ratio f a b) (k : Ratio g c d) : Ratio (f+g) (a+c) (b+d) := by
  obtain ⟨p,q,m,e,u,v⟩ := h
  obtain ⟨r,s,n,t,w,x⟩ := k
  refine ⟨p*s+r*q,q*s,by rw [zero_product_coeff];exact mul_ne_zero m n,?_,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,←e,←t];ring
  · rw [coeff_add,zero_product_coeff,zero_product_coeff,zero_product_coeff,u,w];ring
  rw [coeff_add,one_product_coeff,one_product_coeff,zero_product_coeff,one_product_coeff,u,v,w,x]
  ring

lemma Ratio.mul (h : Ratio f a b) (k : Ratio g c d) : Ratio (f*g) (a*c) (a*d+b*c) := by
  obtain ⟨p,q,m,e,u,v⟩ := h
  obtain ⟨r,s,n,t,w,x⟩ := k
  refine ⟨p*r,q*s,by rw [zero_product_coeff];exact mul_ne_zero m n,?_,?_,?_⟩
  · rw [map_mul,map_mul,←e,←t];ring
  · rw [zero_product_coeff,zero_product_coeff,u,w];ring
  rw [one_product_coeff,zero_product_coeff,one_product_coeff,u,v,w,x]
  ring

lemma Ratio.sub (h : Ratio f a b) (k : Ratio g c d) : Ratio (f-g) (a-c) (b-d) := by
  simpa [sub_eq_add_neg,constY] using h.add ((fixed_ratio (-1)).mul k)

lemma Ratio.unique (h : Ratio f a b) (k : Ratio f c d) : a=c ∧ b=d := by
  obtain ⟨p,q,m,e,u,v⟩ := h
  obtain ⟨r,s,n,t,w,x⟩ := k
  have eq : p*s=r*q := by
    apply embedY_inj F
    rw [map_mul,map_mul,←e,←t];ring
  have z : a=c := by
    have g := congrArg (fun l : Polynomial F => l.coeff 0) eq
    simp only [zero_product_coeff,u,w] at g
    apply mul_right_cancel₀ (mul_ne_zero m n)
    linear_combination g
  subst c
  refine ⟨rfl,?_⟩
  have g := congrArg (fun l : Polynomial F => l.coeff 1) eq
  simp only [one_product_coeff,u,v,w,x] at g
  apply mul_right_cancel₀ (mul_ne_zero m n)
  linear_combination g

end D7.Single
end

-- Original module D7.SingleVariance
/-! # Removing the double pole by multiplication with the local parameter squared -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open D7.Zero

variable {F : Type} [Field F] {w : F}

lemma variance_fraction (h : w≠1) : variance (response w)*(w-1)^2= -w := by
  unfold variance response
  field_simp
  ring

lemma flat_off {P : Polynomial F} (ne : P.coeff 0≠1) :
    Ratio (varY F^2 *variance (response (embedY F P))) 0 0 := by
  have hn : embedY F P≠1 := by
    rw [←map_one (embedY F)]
    apply (embedY_inj _).ne
    rintro rfl
    exact ne (by simp)
  refine ⟨X^2*(-P),(P-1)^2,?_,?_,?_,?_⟩
  · rw [pow_two,zero_product_coeff,coeff_sub]
    simpa using mul_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr ne)
  · rw [map_pow,map_sub,map_one,mul_assoc,variance_fraction hn,map_mul,map_pow,map_neg]
    rfl
  · simp
  simp [coeff_X_pow_mul']

lemma binomial_half (F : Type) [Field F] (n : ℕ) :
    2*((n.choose 2:F))=(n:F)*((n:F)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n.succ.choose 2=n.choose 1+n.choose 2 from Nat.choose_succ_succ _ _,
      Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
    linear_combination ih

def localFactor (F : Type) [Field F] (n : ℕ) :=
  divX ((1+X : Polynomial F)^n-1)

lemma local_mul (F : Type) [Field F] (n : ℕ) :
    localFactor F n*X=(1+X)^n-1 := by
  have h := divX_mul_X_add ((1+X : Polynomial F)^n-1)
  rw [coeff_zero_eq_eval_zero] at h
  simpa [localFactor] using h

lemma local_square (F : Type) [Field F] (n : ℕ) :
    ((localFactor F n)^2).coeff 0=(n:F)^2 ∧
    ((localFactor F n)^2).coeff 1=(n:F)^2*((n:F)-1) := by
  have k : (localFactor F n).coeff 0=n := by
    simp [localFactor,coeff_divX,coeff_one_add_X_pow,coeff_one]
  have d : (localFactor F n).coeff 1=n.choose 2 := by
    simp [localFactor,coeff_divX,coeff_one_add_X_pow,coeff_one]
  rw [pow_two,zero_product_coeff,one_product_coeff,k,d,pow_two]
  refine ⟨rfl,?_⟩
  linear_combination (n:F)*binomial_half F n

lemma flat_on [CharZero F] {n : ℕ} (hp : 0<n) :
    Ratio (varY F^2 * variance (response (embedY F ((1+X)^n)))) (-1/(n:F)^2) (-1/(n:F)^2) := by
  have hn : (n:F)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  have non : embedY F ((1+X)^n)≠1 := by
    rw [←map_one (embedY F)]
    apply (embedY_inj F).ne
    intro h
    have d := congrArg (fun p : Polynomial F => p.coeff 1) h
    exact hn (by simpa [coeff_one_add_X_pow,coeff_one] using d)
  obtain ⟨u,v⟩ := local_square F n
  refine ⟨-((1+X)^n),(localFactor F n)^2,by rw [u];exact pow_ne_zero _ hn,?_,?_,?_⟩
  · rw [mul_comm _ (variance _),mul_assoc]  
    rw [map_pow (embedY F) (localFactor F n),show varY F=embedY F X by rfl,←mul_pow,←map_mul,mul_comm X,
      local_mul,map_sub,map_one,variance_fraction non,map_neg]
  · rw [u,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    simp [coeff_one_add_X_pow]
  rw [u,v,←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  simp [coeff_one_add_X_pow]
  ring

end D7.Single
end

-- Original module D7.SingleScale
/-! # Rational coordinates centred at the pole of a specified kind -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero

def scaleA (b : Kind) := (formalZ^b.2)⁻¹
def scaleB (b : Kind) := formalZ^b.1
def scaleY (b : Kind) := constY (scaleA b)*(1+varY LabelField)
def scaleZ (b : Kind) := constY (scaleB b)
def scalar (b k : Kind) := scaleA b ^ k.1 * scaleB b ^ k.2
def scalePoly (b k : Kind) : RecordPoly := C (scalar b k)*(1+X)^k.1

lemma scale_form (b k : Kind) :
    edgeWeight (scaleY b) (scaleZ b) k=embedY LabelField (scalePoly b k) := by
  simp only [edgeWeight,scaleY,scaleZ,scalePoly,scalar,constY,varY,map_mul,map_add,map_one,
    map_pow,mul_pow]
  ring

lemma scalar_ne (b k : Kind) : scalar b k≠0 := by
  have h : formalZ≠0 := varY_ne _
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ h)))
    (pow_ne_zero _ (pow_ne_zero _ h))

lemma main_scalar (b : Kind) : scalar b b=1 := by
  rw [scalar,scaleA,scaleB,inv_pow,←pow_mul,←pow_mul,mul_comm b.2]
  exact inv_mul_cancel₀ (pow_ne_zero _ (show formalZ≠0 from varY_ne _))

lemma scale_jet (b k : Kind) :
    Ratio (edgeWeight (scaleY b) (scaleZ b) k) (scalar b k) (scalar b k*k.1) := by
  rw [scale_form]
  simpa [scalePoly,coeff_one_add_X_pow] using polynomial_ratio (scalePoly b k)

lemma scaleY_ne (b : Kind) : scaleY b≠0 ∧ scaleY b≠scaleZ b := by
  have h := scale_jet b (1,0)
  simp only [edgeWeight,pow_one,pow_zero,mul_one,Nat.cast_one] at h
  exact ⟨fun e => scalar_ne b (1,0) (h.unique (e.symm ▸ zero_ratio _)).1,
    fun e => scalar_ne b (1,0) (h.unique (show Ratio (scaleY b) (scaleB b) 0 from by rw [e];exact fixed_ratio _)).2⟩

lemma scale_regular {b : Kind} (hb : 0<b.1) : regularEdge (scaleY b) (scaleZ b) := by
  let _ := label_char_zero
  intro p i hp
  change edgeWeight (scaleY b) (scaleZ b) (p,i)≠1
  intro he
  have h := scale_jet b (p,i)
  rw [he] at h
  have k := h.unique (show Ratio (1:JointField) 1 0 by simpa [constY] using fixed_ratio (1:LabelField))
  have pz : (p:LabelField)=0 := (mul_eq_zero.mp k.2).resolve_left (scalar_ne _ _)
  have e : p=0 := Nat.cast_eq_zero.mp pz
  subst p
  have f := k.1
  simp only [scalar,pow_zero,one_mul,scaleB,←pow_mul] at f
  have g := independent_powers ℚ (show formalZ^(b.1*i)=formalZ^0 by rw [f,pow_zero])
  exact (Nat.mul_pos hb (by omega : 0 < i)).ne' g

end D7.Single
end

-- Original module D7.SingleLocal
/-! # The two lowest coefficients of every normalized unmarked sum agree -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero

def EqualPair (f : JointField) := ∃ a : LabelField, Ratio f a a

variable {f g : JointField}

lemma EqualPair.add (h : EqualPair f) (k : EqualPair g) : EqualPair (f+g) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ⟨a+b,h.add k⟩

lemma EqualPair.sub (h : EqualPair f) (k : EqualPair g) : EqualPair (f-g) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ⟨a-b,h.sub k⟩

lemma EqualPair.scale (h : EqualPair f) (c : LabelField) : EqualPair (f*constY c) := by
  obtain ⟨a,h⟩ := h
  exact ⟨a*c,by simpa using h.mul (fixed_ratio c)⟩

def localVar (b k : Kind) :=
  formalY^2 * variance (typeShare (scaleY b) (scaleZ b) k)

lemma local_main {b : Kind} (hb : 0<b.1) :
    ∃ a : LabelField, a≠0 ∧ Ratio (localVar b b) a a := by
  let _ := label_char_zero
  refine ⟨-1/(b.1:LabelField)^2,div_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hb.ne')),?_⟩
  rw [localVar,typeShare,scale_form,scalePoly,main_scalar,map_one,one_mul]
  exact flat_on hb

lemma local_var (b : Kind) {k : Kind} (hk : 0<k.1) : EqualPair (localVar b k) := by
  let _ := label_char_zero
  rw [localVar,typeShare,scale_form]
  by_cases h : scalar b k=1
  · rw [scalePoly,h,map_one,one_mul]
    exact ⟨_,flat_on hk⟩
  exact ⟨0,flat_off (by simpa [scalePoly,Polynomial.coeff_zero_eq_eval_zero] using h)⟩

lemma local_tips (b : Kind) (c : Row) :
    tipShares (scaleZ b) c=constY (tipShares (scaleB b) c) := by
  induction c using Multiset.induction_on with
  | empty => simp [tipShares,constY]
  | cons i c ih =>
    simp only [tipShares,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    rw [ih,const_sum,scaleZ,terminal_const]

lemma local_sum (b : Kind) {L : Multiset Entry} (h : ∀ p∈L, admissible p) :
    EqualPair (formalY^2*squares (scaleY b) (scaleZ b) L) := by
  induction L using Multiset.induction_on with
  | empty =>
    rw [squares,Multiset.map_zero,Multiset.sum_zero,mul_zero]
    exact ⟨0,zero_ratio _⟩
  | cons p L ih =>
    rw [squares,Multiset.map_cons,Multiset.sum_cons,←squares,mul_add,←mul_assoc,local_tips,
      show (constY (tipShares (scaleB b) p.2))^2=constY ((tipShares (scaleB b) p.2)^2)
        by rw [constY,constY,map_pow,map_pow]]
    exact ((local_var b (h p (Multiset.mem_cons_self ..)).1).scale _).add
      (ih (fun k hk => h k (Multiset.mem_cons_of_mem hk)))

end D7.Single
end

-- Original module D7.SingleResidue
/-! # The marked term cannot have the same coefficient pair -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero

variable {F : Type} [Field F]

lemma ratio_obstruction {f g w : RatY F} {a b c d : F}
    (h : Ratio f a a) (k : Ratio g b b) (j : Ratio w c d) (hd : d≠0)
    (e : f*w=g*(w-1)) : a=0 := by
  have p := h.mul j
  rw [e] at p
  have t := k.mul (j.sub (show Ratio (1:RatY F) 1 0 by simpa [constY] using fixed_ratio (1:F)))
  obtain ⟨m,n⟩ := p.unique t
  have ab : a=b := by
    apply mul_right_cancel₀ hd
    linear_combination n-m
  rw [←ab] at m
  linear_combination m

lemma marked_obstruction {b k : Kind} (hb : 0<b.1) (hk : 0<k.1) {D : LabelField}
    (h : EqualPair ((localVar b b*constY D)*typeShare (scaleY b) (scaleZ b) k)) : D=0 := by
  let _ := label_char_zero
  obtain ⟨m,hm,e⟩ := local_main hb
  have p : Ratio (localVar b b*constY D) (m*D) (m*D) := by
    simpa using e.mul (fixed_ratio D)
  obtain ⟨a,ha⟩ := h
  have hd : scalar b k*(k.1:LabelField)≠0 :=
    mul_ne_zero (scalar_ne _ _) (Nat.cast_ne_zero.mpr hk.ne')
  have w : edgeWeight (scaleY b) (scaleZ b) k≠1 :=
    scale_regular hb _ _ (Nat.add_pos_left hk _)
  have r := ratio_obstruction p ha (scale_jet b k) hd (by
    rw [mul_assoc (localVar b b*constY D),typeShare,response,div_mul_cancel₀ _ (sub_ne_zero.mpr w)])
  exact (mul_eq_zero.mp r).resolve_left hm

variable {s t u v : Trunk.Side} {j : Tag}

lemma Linked.marked_pair (e : Linked s t u v j) :
    let b := centreType t
    let D := 2*(tipShares (scaleB b) (direct t)-tipShares (scaleB b) (direct v))
    EqualPair ((localVar b b*constY D)*typeShare (scaleY b) (scaleZ b) (childType j)) := by
  let b := centreType t
  let y := scaleY b
  let z := scaleZ b
  have r : regularEdge y z := scale_regular (centre_positive e.trees.right)
  have q := e.signal_eq y z r (scaleY_ne b).1 (scaleY_ne b).2
  have h := (local_sum b (network_ok u e.trees.right')).sub
    (local_sum b (network_ok s e.trees.right))
  simp only [signal,linkedCorrection,entry,marked,←e.identify] at q
  let D := 2*(tipShares (scaleB b) (direct t)-tipShares (scaleB b) (direct v))
  have hd : constY D=2*(tipShares z (direct t)-tipShares z (direct v)) := by
    simp only [z,local_tips,D,constY,map_mul,map_sub,map_ofNat]
  change EqualPair ((localVar b b*constY D)*typeShare y z (childType j))
  rw [hd,localVar]
  convert h using 1
  change formalY^2*variance (typeShare y z (centreType t)) *
    (2*(tipShares z (direct t)-tipShares z (direct v)))*typeShare y z (childType j) =
    formalY^2*squares y z (network u v)-formalY^2*squares y z (network s t)
  linear_combination formalY^2*q

end D7.Single
end

-- Original module D7.SinglePrepared
/-! # Section 12, including the individual marked row -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero

lemma scaled_tips (d : ℕ) (c : Row) :
    tipShares formalZ (c.map (d*·))=tipShares (formalZ^d) c := by
  simp [tipShares,pow_mul]

lemma positive_scaled {c : Row} (p : ∀ i ∈ c, 0 < i) {d : ℕ} (hd : 0<d) :
    ∀ i ∈ c.map (d*·), 0 < i := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hi
  exact Nat.mul_pos hd (p _ hj)

variable {s t u v : Trunk.Side} {j : Tag}

theorem Linked.direct_eq (e : Linked s t u v j) : direct t=direct v := by
  let _ := label_char_zero
  have hp : 0<(centreType t).1 := centre_positive e.trees.right
  have h := marked_obstruction hp e.ok.1 e.marked_pair
  have k := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)
  apply Multiset.map_injective (show Function.Injective ((centreType t).1 * · : ℕ → ℕ)
    from fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h)
  refine tipShares_inj (positive_scaled (fun _ => State.direct_pos t) hp)
    (positive_scaled (fun _ => State.direct_pos v) hp) ?_
  rw [←formalZ,scaled_tips,scaled_tips]
  exact k

theorem Free.recover (e : Free s t u v) : allChildren s t=allChildren u v := by
  by_cases h : 2≤(children t).card
  · exact e.branching h
  have ht := Multiset.card_pos.mpr e.trees.right
  obtain ⟨j,p⟩ := e.linked (by omega)
  exact Placed.recover ⟨e.placed,p.direct_eq⟩

theorem prepared_children (e : One s t u v) (p : Prepared s t u v) :
    allChildren s t=allChildren u v := by
  by_cases h : zeroRows t=0
  · exact Free.recover ⟨e,p,h⟩
  exact with_zero_child e p h

theorem isolated_children (e : One s t u v) (h : zeroRows s=0) :
    allChildren s t=allChildren u v :=
  prepared_children e (single_independent e h)

end D7.Single
end
