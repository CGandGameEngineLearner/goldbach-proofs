import Conjectures.ChromaticTrees.DiameterSevenReconstruction.WeightedForest

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.Hub
/-!
# Unrestricted linear functionals on a cut table

No interpolation or choice of colour nodes is needed. For any linear
functional L on R[X], take the size-d weight L((X-L(1))^(d-1)).
The open component gives an honest polynomial and is closed only once.
This also works over rings of truncated series.
-/

noncomputable section
open Polynomial
namespace D7.Hub
open Graph Cuts Edges

variable {R : Type} [CommRing R] (L : R[X] →ₗ[R] R)

def step : R[X] := X - C (L 1)
def block (n : ℕ) := L (step L ^ (n-1))
def parts (s : Part) := (s.map (block L)).prod
def marked (r : Record) := C (parts L r.closed) * step L ^ r.extra
def entries (s : Table) := (s.map (marked L)).sum
def branch (W : R[X]) := C (L W) + step L * W
def total (d : Data) := (d.map (parts L)).sum

lemma scalar (a : R) (p : R[X]) : L (C a * p)=a * L p := by
  rw [C_mul',map_smul,smul_eq_mul]

lemma forget (r : Record) : L (marked L r) = parts L (close r) := by
  rw [marked,scalar,close,parts,parts,Multiset.map_cons,Multiset.prod_cons,block,Nat.add_sub_cancel,mul_comm]

lemma total_entries (s : Table) : total L (data s) = L (entries L s) := by
  simp only [entries,map_list_sum,List.map_map,Function.comp_def,forget,
    total,data,Multiset.map_coe,Multiset.sum_coe]

lemma append_parts (p q : Part) : parts L (p+q)=parts L p * parts L q := by
  simp [parts]

lemma grow (a b : Record) : marked L (join a b) + marked L (dropEdge a b) =
    marked L a * branch L (marked L b) := by
  rw [branch,forget]
  simp only [marked,join,dropEdge,pow_add,append_parts,map_mul,pow_one]
  ring

lemma branch_list {α : Type} (l : List α) (f : α → R[X]) :
    (l.map fun i => branch L (f i)).sum = branch L ((l.map f).sum) := by
  simp [branch,map_list_sum,List.sum_map_add,List.sum_map_mul_left,Function.comp_def]

lemma entries_graft (s t : Table) :
    entries L (graft s t) = entries L s * branch L (entries L t) := by
  simp only [entries,graft,sum_flat,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,grow,List.sum_map_mul_left,List.sum_map_mul_right,branch_list]

lemma entries_leaf : entries L leaf = 1 := by
  simp [entries,leaf,marked,parts]

lemma entries_sprout {α : Type} (f : α → Table) (l : List α) :
    entries L (sprout f l) = (l.map fun x => branch L (entries L (f x))).prod := by
  induction l with
  | nil => exact entries_leaf L
  | cons x l ih =>
    rw [sprout,entries_graft,ih,List.map_cons,List.prod_cons,mul_comm]

lemma entries_centre {n : ℕ} (s : Multiset (Shape n)) :
    entries L (centre s) = (s.map fun a => branch L (entries L (rooted n a))).prod := by
  rw [centre,entries_sprout,←Multiset.prod_coe,←Multiset.map_coe,Multiset.coe_toList]

def joined (P Q : R[X]) := L P * L Q + L (step L * P * Q)

theorem join_formula {n : ℕ} (s t : Multiset (Shape n)) :
    total L (cutTable s t) = joined L (entries L (centre s)) (entries L (centre t)) := by
  rw [cutTable,total_entries,entries_graft,joined,branch,mul_add,map_add,
    mul_comm _ (C _),scalar,mul_comm (L _)]
  congr 1
  ring_nf

lemma leaf_factor : branch L 1 = X := by simp [branch,step]

/-- A terminal with k original leaves. This also covers k=0. -/
lemma star_entry (b : Trunk.Star) : entries L (rooted 1 b) = X ^ b.card := by
  change entries L (centre (n:=0) b) = _
  refine (entries_centre L (n:=0) b).trans ?_
  change (b.map (fun _ : Unit => branch L (entries L leaf))).prod = _
  rw [entries_leaf,leaf_factor,Multiset.map_const',Multiset.prod_replicate]

def limb (a : Trunk.Tag) : R[X] :=
  X ^ a.1 * (a.2.map fun k => branch L (X^k)).prod

theorem limb_entry (b : Trunk.Limb) : entries L (rooted 2 b) = limb L (Trunk.tag b) := by
  change entries L (centre (n:=1) b) = _
  refine (entries_centre L (n:=1) b).trans ?_
  change (b.map (fun s : Trunk.Star => branch L (entries L (rooted 1 s)))).prod = _
  simp only [star_entry]
  conv_lhs => rw [←Trunk.split_null b]
  rw [Multiset.map_add,Multiset.prod_add,Multiset.map_replicate,Multiset.prod_replicate,
    Multiset.card_zero,pow_zero,leaf_factor]
  simp only [limb,Trunk.tag,Trunk.row,Trunk.label,Multiset.map_map,Function.comp_def]

def side (s : Trunk.Side) := ((s.map Trunk.tag).map (fun a => branch L (limb L a))).prod

theorem side_entry (s : Trunk.Side) : entries L (centre (n:=2) s)=side L s := by
  refine (entries_centre L (n:=2) s).trans ?_
  change (s.map (fun b : Trunk.Limb => branch L (entries L (rooted 2 b)))).prod = _
  simp [limb_entry,side]

theorem edge {s t u v : Trunk.Side} (m : Trunk.Match s t u v) :
    joined L (side L s) (side L t)=joined L (side L u) (side L v) := by
  rw [←side_entry,←side_entry,←side_entry,←side_entry]
  exact (join_formula L (n:=2) s t).symm.trans ((congrArg (total L) m.cuts).trans
    (join_formula L (n:=2) u v))

end D7.Hub
end

-- Original module D7.StarScale
/-!
# Star coordinates over a general coefficient ring

Scale the open variable by t before closing. This realizes the same
normalization as dividing the positive moments by t but introduces
no negative powers. Specialization at t=0 will be a ring homomorphism.
-/

noncomputable section
open Polynomial
namespace D7.Hub

variable {R S : Type} [CommRing R] [CommRing S]

def functional (f : ℕ → R) : R[X] →ₗ[R] R :=
  lsum fun i => LinearMap.mulRight R (f i)

lemma on_power (f : ℕ → R) (i : ℕ) : functional f (X^i) = f i := by
  rw [←monomial_one_right_eq_X_pow,functional,lsum_apply,sum_monomial_index]
  · simp
  simp

lemma natural (σ : R →+* S) (f : ℕ → R) (g : ℕ → S) (h : ∀ i, σ (f i)=g i)
    (p : R[X]) : σ (functional f p) = functional g (p.map σ) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [ha,hb]
  | monomial i a =>
    rw [←C_mul_X_pow_eq_monomial,scalar,on_power,map_mul,h]
    simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      scalar,on_power]

variable (t u : R) (y : ℕ → R)

def moments (i : ℕ) : R := if i=0 then t*u else y i
def phi : R[X] →ₗ[R] R := functional (moments t u y)
def psi := phi 0 (0:R) y
def line : R[X] →ₐ[R] R[X] := aeval (C t * X)
def moved : R[X] →ₗ[R] R := (phi t u y).comp (line t).toLinearMap
def edgeVar : R[X] := X - C u

lemma phi_one : phi t u y 1=t*u := by
  simpa [phi,moments] using on_power (moments t u y) 0

lemma phi_power {i : ℕ} (hi : i≠0) : phi t u y (X^i)=y i := by
  rw [phi,on_power,moments,ite_eq_right hi]

lemma line_X : line t X=C t * X := aeval_X _

lemma line_C (a : R) : line t (C a)=C a := aeval_C _ _

lemma apply_moved (p : R[X]) : moved t u y p = phi t u y (line t p) := rfl

lemma moved_step : line t (step (moved t u y)) = C t * edgeVar u := by
  rw [step,map_sub,line_X,line_C,apply_moved,map_one,phi_one,map_mul,edgeVar]
  ring

lemma move_branch (p q : R[X]) (a : R) (h : line t p=C a*q) :
    line t (branch (moved t u y) p)=
      C a * (C (phi t u y q)+ C t * edgeVar u * q) := by
  rw [branch,map_add,line_C,map_mul,moved_step,apply_moved,h,scalar,map_mul]
  ring

def combine (p q : R[X]) : R :=
  phi t u y p * phi t u y q + t * phi t u y (edgeVar u * p * q)

lemma move_pair (p q f g : R[X]) (a b : R) (hp : line t p=C a*f)
    (hq : line t q=C b*g) :
    joined (moved t u y) p q = a*b * combine t u y f g := by
  have hv : line t (step (moved t u y) * p * q)=C (a*b*t)*(edgeVar u*f*g) := by
    rw [map_mul,map_mul,moved_step,hp,hq,map_mul,map_mul]
    ring
  rw [joined,apply_moved,apply_moved,apply_moved,hv,hp,hq,scalar,scalar,scalar,combine]
  ring

lemma natural_phi (σ : R →+* S) (p : R[X]) :
    σ (phi t u y p)=phi (σ t) (σ u) (σ ∘ y) (p.map σ) := by
  apply natural
  intro i
  by_cases h : i=0 <;> simp [moments,h]

lemma kill_t (σ : R →+* S) (h : σ t=0) (p : R[X]) :
    σ (phi t u y p)=psi (σ ∘ y) (p.map σ) := by
  apply natural
  intro i
  by_cases hn : i=0 <;> simp [moments,h,hn]

lemma specialize_pair (σ : R →+* S) (h : σ t=0) (p q : R[X]) :
    σ (combine t u y p q)=psi (σ ∘ y) (p.map σ)*psi (σ ∘ y) (q.map σ) := by
  rw [combine,map_add,map_mul,map_mul,h,zero_mul,add_zero,kill_t t u y σ h,kill_t t u y σ h]

end D7.Hub
end

-- Original module D7.StarBranch
/-!
# Exact branch factors, with the difference quotient carried as data

The product for a terminal list has a constant part M and a remainder
t D.  Carrying D directly makes it possible to close a zero root without
cancelling a non-unit in the coefficient ring.
-/
noncomputable section
open Polynomial
namespace D7.Hub
open Trunk

variable {R : Type} [CommRing R] (t u : R) (y : ℕ → R)

def base (c : Row) := (c.map y).prod
def shifted (i : ℕ) := edgeVar u * X^i
def lower (i : ℕ) := C (y i) + C t * shifted u i
def bundle (c : Row) := (c.map (lower t u y)).prod

def quotient : List ℕ → R[X]
  | [] => 0
  | i::l => shifted u i * bundle t u y (↑l) + C (y i)*quotient l

def remainder (c : Row) := quotient t u y c.toList

lemma base_cons (i : ℕ) (c : Row) : base y (i ::ₘ c)=y i * base y c := by
  simp [base]

lemma bundle_cons (i : ℕ) (c : Row) :
    bundle t u y (i ::ₘ c)=lower t u y i * bundle t u y c := by simp [bundle]

lemma expand_list (l : List ℕ) :
    bundle t u y (↑l)=C (base y (↑l)) + C t * quotient t u y l := by
  induction l with
  | nil => simp [bundle,base,quotient]
  | cons i l ih =>
    rw [show (↑(i::l) : Row)=i ::ₘ ↑l from rfl,bundle_cons,base_cons,map_mul,quotient,lower]
    linear_combination C (y i) * ih

lemma expand_row (c : Row) :
    bundle t u y c=C (base y c) + C t * remainder t u y c := by
  simpa only [remainder,Multiset.coe_toList] using expand_list t u y c.toList

lemma phi_bundle (c : Row) :
    phi t u y (bundle t u y c)=t*(u*base y c + phi t u y (remainder t u y c)) := by
  have aux : phi t u y (C (base y c))=base y c*(t*u) := by
    simpa only [mul_one,phi_one] using scalar (phi t u y) (base y c) 1
  rw [expand_row,map_add,aux,scalar]
  ring

def sitting (a : Tag) := X^a.1 * bundle t u y a.2

def attached (a : Tag) : R[X] :=
  if a.1=0 then
    C (u*base y a.2 + phi t u y (remainder t u y a.2)) + edgeVar u * bundle t u y a.2
  else C (phi t u y (sitting t u y a)) + C t * edgeVar u * sitting t u y a

def leavesBelow (a : Tag) := a.1 + a.2.sum
def cost (a : Tag) := leavesBelow a + if a.1=0 then 1 else 0

lemma move_tip (i : ℕ) (hi : i≠0) :
    line t (branch (moved t u y) (X^i))=C (t^i)*lower t u y i := by
  have h : line t (X^i)=C (t^i)*X^i := by rw [map_pow,line_X,mul_pow,map_pow]
  rw [move_branch t u y _ _ _ h,phi_power _ _ _ hi,lower,shifted,mul_assoc (C t)]

lemma move_row (c : Row) (hc : ∀ i ∈ c, i≠0) :
    line t (c.map fun i => branch (moved t u y) (X^i)).prod=C (t^c.sum)*bundle t u y c := by
  induction c using Multiset.induction_on with
  | empty => simp [bundle]
  | cons i c ih =>
    have h := hc i (Multiset.mem_cons_self ..)
    have h' : ∀ j ∈ c, j≠0 := fun j hj => hc j (Multiset.mem_cons_of_mem hj)
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,move_tip _ _ _ _ h,ih h',
      Multiset.sum_cons,pow_add,map_mul,bundle_cons]
    ring

lemma move_limb (b : Limb) :
    line t (limb (moved t u y) (tag b))=C (t^leavesBelow (tag b))*sitting t u y (tag b) := by
  have h : ∀ i ∈ (tag b).2, i≠0 := fun i hi => (row_pos b i hi).ne'
  rw [limb,map_mul,map_pow,line_X,mul_pow,move_row t u y _ h,leavesBelow,pow_add,map_mul,
    sitting]
  simp only [map_pow]
  ring

theorem move_factor (b : Limb) :
    line t (branch (moved t u y) (limb (moved t u y) (tag b))) =
      C (t^cost (tag b)) * attached t u y (tag b) := by
  rw [move_branch _ _ _ _ _ _ (move_limb t u y b),cost,pow_add,map_mul,attached]
  by_cases h : (tag b).1=0
  · rw [ite_eq_left h,ite_eq_left h,sitting,h,pow_zero,one_mul,phi_bundle]
    simp only [map_mul,pow_one]
    ring
  rw [ite_eq_right h,ite_eq_right h,pow_zero,map_one,mul_one]

def arm (s : Trunk.Side) := ((s.map tag).map (attached t u y)).prod
def charge (s : Trunk.Side) := ((s.map tag).map cost).sum

theorem move_side (s : Trunk.Side) :
    line t (side (moved t u y) s)=C (t^charge s)*arm t u y s := by
  induction s using Multiset.induction_on with
  | empty => simp [side,arm,charge]
  | cons b s ih =>
    simp only [side,arm,charge,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,
      map_mul,move_factor,pow_add] at ih ⊢
    rw [ih]
    ring

theorem whole_formula (s v : Trunk.Side) :
    total (moved t u y) (Cuts.cutTable (n:=2) s v)=
      t^(charge s + charge v)*combine t u y (arm t u y s) (arm t u y v) := by
  refine (join_formula _ _ _).trans ?_
  rw [side_entry,side_entry,pow_add]
  exact move_pair _ _ _ _ _ _ _ _ _ (move_side t u y s) (move_side t u y v)

end D7.Hub
end

-- Original module D7.StarCharge
/-!
# The common scaling factors are known from the type list

The extra cost of a zero centre is kept separate. It is not assumed
that the number of zero centres agrees before classification.
-/

noncomputable section
namespace D7.Hub
open Trunk

def nullity (i : ℕ) : ℕ := if i=0 then 1 else 0
def costList (m : Multiset Kind) := (m.map fun a => a.2+nullity a.2).sum

lemma cost_add (m n : Multiset Kind) : costList (m+n)=costList m+costList n := by
  simp [costList]

lemma limb_cost (b : Limb) :
    costList (State.below 2 b)+(if b=0 then 1 else 0) = cost (tag b) := by
  have hr : costList ((row b).map tipType) = (row b).sum := by
    apply congrArg Multiset.sum
    rw [Multiset.map_map]
    refine Eq.trans ?_ (Multiset.map_id _)
    apply Multiset.map_congr rfl
    intro i hi
    simp [tipType,nullity,(row_pos b i hi).ne']
  rw [branch_level,cost_add,hr]
  by_cases h : b=0
  · subst b
    simp [costList,cost,leavesBelow,tag_nil,nil_row]
  simp [h,costList,cost,leavesBelow,childType,nullity,tag,add_right_comm]
  rfl

lemma total_charge (s : Side) :
    costList (State.types (n:=2) s)=charge s+nullity (leaves s) := by
  have a : costList (s.map fun b : Limb => State.below 2 b).sum + leaves s=charge s := by
    induction s using Multiset.induction_on with
    | empty => simp [leaves,charge,costList]
    | cons b s h =>
      have hf : leaves (b ::ₘ s)=(if b=0 then 1 else 0) + leaves s := by
        by_cases hb : b=0 <;> simp [leaves,hb,add_comm,eq_comm]
      rw [Multiset.map_cons,Multiset.sum_cons,cost_add,hf,add_add_add_comm,limb_cost,h]
      simp [charge]
  change costList (State.label (n:=2) s ::ₘ (s.map fun b : Limb => State.below 2 b).sum)=_
  rw [side_level,←Multiset.singleton_add,cost_add,←a]
  simp [costList,centreType,add_assoc,add_left_comm,add_comm]

def bareCount (s t : Side) := nullity (leaves s)+nullity (leaves t)

variable {s r p q : Side}

theorem charge_invariant (m : Match s r p q) :
    charge s+charge r+bareCount s r=charge p+charge q+bareCount p q := by
  have h := congrArg costList m.types
  rw [cost_add,cost_add,total_charge,total_charge,total_charge,total_charge] at h
  unfold bareCount
  omega

variable {R : Type} [CommRing R] (y : ℕ → R)

def rate (h : ℕ) := if h=0 then 1 else y h
def massList (m : Multiset Kind) := (m.map fun a => rate y a.2).prod
def localMass (b : Limb) := rate y (label b) * base y (row b)
def unheaded (s : Side) := (s.map (localMass y)).prod
def mass (s : Side) := rate y (leaves s) * unheaded y s

lemma mass_add (m n : Multiset Kind) :
    massList y (m+n)=massList y m*massList y n := by simp [massList]

lemma limb_mass (b : Limb) : massList y (State.below 2 b)=localMass y b := by
  have hr : massList y ((row b).map tipType) = base y (row b) := by
    apply congrArg Multiset.prod
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun i hi => ite_eq_right (row_pos b i hi).ne'
  rw [branch_level,mass_add,hr]
  by_cases h : b=0
  · subst b
    simp [massList,localMass,label,rate]
  simp [h,massList,localMass,childType,tag]

lemma types_mass (s : Side) : massList y (State.types (n:=2) s)=mass y s := by
  have e : massList y (s.map fun b : Limb => State.below 2 b).sum=unheaded y s := by
    induction s using Multiset.induction_on with
    | empty => simp [unheaded,massList]
    | cons b s h =>
      rw [Multiset.map_cons,Multiset.sum_cons,mass_add,limb_mass,h]
      simp [unheaded]
  change massList y (State.label (n:=2) s ::ₘ (s.map fun b : Limb => State.below 2 b).sum)=_
  rw [side_level,←Multiset.singleton_add,mass_add,e]
  simp [massList,centreType,mass]

theorem mass_invariant (m : Match s r p q) :
    mass y s * mass y r=mass y p * mass y q := by
  rw [←types_mass,←types_mass,←types_mass,←types_mass,←mass_add,←mass_add,m.types]

variable [IsDomain R]

lemma mass_ne (h : ∀ i, i≠0 → y i≠0) (s : Side) : mass y s ≠ 0 := by
  rw [←types_mass,massList]
  apply Multiset.prod_ne_zero
  intro he
  obtain ⟨v,_,hv⟩ := Multiset.mem_map.mp he
  by_cases hz : v.2=0
  · simp [rate,hz] at hv
  exact h v.2 hz (by simpa only [rate,ite_eq_right hz] using hv)

theorem normalized (m : Match s r p q) (hc : bareCount s r=bareCount p q)
    {t : R} (ht : t≠0) (u : R) :
    combine t u y (arm t u y s) (arm t u y r)=combine t u y (arm t u y p) (arm t u y q) := by
  have e := congrArg (total (moved t u y)) m.cuts
  rw [whole_formula,whole_formula] at e
  have h := charge_invariant m
  rw [hc] at h
  rw [add_right_cancel h] at e
  exact mul_left_cancel₀ (pow_ne_zero _ ht) e

end D7.Hub
end

-- Original module D7.FirstBranch
/-!
# Reading the leading branch terms

Specializing t to zero leaves a positive branch as a scalar. For a zero
branch the divided difference contributes one summand for every occurrence
of a terminal, even if several have the same label.
-/

noncomputable section
open Polynomial
namespace D7.Hub
open Trunk

variable {R S : Type} [CommRing R] [CommRing S]
  (t u : R) (y : ℕ → R) (σ : R →+* S) (ht : σ t=0)

lemma map_base (c : Row) : σ (base y c)=base (σ ∘ y) c := by
  simp [base,map_multiset_prod]

include ht in
lemma base_term (c : Row) : (bundle t u y c).map σ=C (base (σ ∘ y) c) := by
  rw [expand_row]
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,ht,map_zero,zero_mul,add_zero,map_base]

def Follows (a : S) (y x : ℕ → S) :=
  ∀ i, 0 < i → y (i+1)=(a + x i)*y i

lemma psi_shift (a : S) (z x : ℕ → S) (rule : Follows a z x) {i : ℕ} (hi : 0 < i) :
    psi z (shifted a i)=z i * x i := by
  rw [shifted,edgeVar,sub_mul,←pow_succ',psi,map_sub,scalar,phi_power _ _ _ (Nat.succ_ne_zero i),
    phi_power _ _ _ hi.ne',rule i hi]
  ring

variable (x : ℕ → S) (rule : Follows (σ u) (σ ∘ y) x)

include ht rule in
lemma quotient_at (l : List ℕ) (hp : ∀ i ∈ l, 0 < i) :
    σ (phi t u y (quotient t u y l)) =
    base (σ ∘ y) (↑l) * RowRec.form x (↑l) := by
  induction l with
  | nil => simp [quotient,RowRec.form]
  | cons i l ih =>
    have h := hp i (List.mem_cons_self ..)
    have hh := ih (fun j hj => hp j (List.mem_cons_of_mem i hj))
    have e : (shifted u i).map σ=shifted (σ u) i := by simp [shifted,edgeVar]
    rw [quotient,map_add,scalar,D7.HomRules.map_add,D7.HomRules.map_mul σ,hh,
      kill_t t u y σ ht,Polynomial.map_mul,e,base_term _ _ _ _ ht,mul_comm _ (C _),scalar,
      psi_shift _ _ _ rule h]
    rw [show (↑(i::l) : Row)=i ::ₘ ↑l from rfl,base_cons,RowRec.form,RowRec.form,Multiset.map_cons,
      Multiset.sum_cons,←RowRec.form]
    simp only [Function.comp_apply]
    ring

include ht rule in
lemma remainder_at (b : Limb) : σ (phi t u y (remainder t u y (row b))) =
    base (σ ∘ y) (row b) * RowRec.form x (row b) := by
  simpa only [remainder,Multiset.coe_toList] using
    quotient_at t u y σ ht x rule (row b).toList
      (fun i hi => row_pos b i (Multiset.mem_toList.mp hi))

def leadBranch (x : ℕ → S) (b : Limb) : S[X] :=
  if label b=0 then X+C (RowRec.form x (row b)) else 1

include ht rule in
lemma factor_at (b : Limb) :
    (attached t u y (tag b)).map σ = C (localMass (σ ∘ y) b) * leadBranch x b := by
  unfold attached leadBranch localMass rate
  by_cases h : label b=0
  · rw [ite_eq_left (show (tag b).1=0 from h),ite_eq_left h,ite_eq_left h]
    change (C (u*base y (row b)+phi t u y (remainder t u y (row b)))+edgeVar u*bundle t u y (row b)).map σ=_
    rw [Polynomial.map_add,
      Polynomial.map_C,Polynomial.map_mul,base_term _ _ _ _ ht,
      D7.HomRules.map_add,D7.HomRules.map_mul,map_base,remainder_at t u y σ ht x rule]
    simp only [edgeVar,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,
      D7.HomRules.map_add,D7.HomRules.map_mul,one_mul]
    ring
  rw [ite_eq_right (show (tag b).1≠0 from h),ite_eq_right h,ite_eq_right h,Polynomial.map_add,
    Polynomial.map_C,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,ht,map_zero,
    zero_mul,zero_mul,add_zero,mul_one,kill_t t u y σ ht]
  change C (psi (σ ∘ y) ((X^label b * bundle t u y (row b)).map σ))=_
  rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,base_term _ _ _ _ ht,
    mul_comm _ (C _),scalar,psi,phi_power _ _ _ h,mul_comm]

lemma factor_empty (z : ℕ → S) : localMass z 0=1 := by
  simp [localMass,label,rate,nil_row,base]

def peak (x : ℕ → S) (s : Side) := X^(leaves s) * RowRec.full x (zeroRows s)

lemma peaks_cons (x : ℕ → S) (b : Limb) (s : Side) :
    peak x (b ::ₘ s)=leadBranch x b * peak x s := by
  have h : b≠0 → label b=0 → row b≠0 := by
    intro hb hl hr
    exact hb (tag_injective ((show tag b=(0,0) from Prod.ext hl hr).trans tag_nil.symm))
  by_cases hb : b=0
  · subst b
    simp [leadBranch,peak,leaves,nil_row,label,RowRec.form,pow_succ',children,zeroRows,mul_assoc]
  have hl : leaves (b ::ₘ s)=leaves s := by simp [leaves,Ne.symm hb]
  by_cases he : label b=0
  · simp [peak,leadBranch,he,hl,zeroRows,children,h hb he,RowRec.full,RowRec.product,mul_left_comm]
  by_cases hr : row b=0 <;> simp [peak,leadBranch,he,hl,zeroRows,children,hr]

lemma product_peak (x : ℕ → S) (s : Side) :
    (s.map (leadBranch x)).prod=peak x s := by
  induction s using Multiset.induction_on with
  | empty => simp [peak,leaves,zeroRows,children,RowRec.full,RowRec.product]
  | cons b s ih => rw [Multiset.map_cons,Multiset.prod_cons,peaks_cons,ih]

include ht rule in
theorem arm_at (s : Side) :
    (arm t u y s).map σ=C (unheaded (σ ∘ y) s)*peak x s := by
  change mapRingHom σ (arm t u y s)=_
  simp only [arm,map_multiset_prod,Multiset.map_map,Function.comp_def,coe_mapRingHom,
    factor_at t u y σ ht x rule,Multiset.prod_map_mul,product_peak,unheaded]

end D7.Hub
end

-- Original module D7.Ladder
/-!
# Two possible readings of the rising-product transform

A positive head retains all powers; at a bare head the sole loss is
the constant monomial. The coefficient domain may be a polynomial ring.
-/
noncomputable section
open Polynomial
namespace D7.Hub
open RowRec (rising transform)

variable {R : Type} [CommRing R] (x : ℕ → R)

def ladder (n : ℕ) := rising x 1 (n-1)

lemma ladder_one : ladder x 1=1 := by simp [ladder,rising]

lemma ladder_next (n : ℕ) (h : 0<n) :
    ladder x (n+1)=(X+C (x n))*ladder x n := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [ladder,rising,Nat.add_sub_cancel,Finset.prod_range_succ,
      show 1+k=k+1 by omega]
    rw [mul_comm]

lemma follow_ladder : Follows X (ladder x) (C ∘ x) := ladder_next x

lemma ladder_prod {h : ℕ} (hh : 0<h) (n : ℕ) :
    ladder x (h+n)=ladder x h * rising x h n := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [←Nat.add_assoc,ladder_next x _ (by omega),ih]
    simp only [rising,Finset.prod_range_succ]
    ring

lemma transform_mono (a : R) (n h : ℕ) :
    transform x h (monomial n a)=C a * rising x h n := by
  rw [RowRec.transform_apply,sum_monomial_index]
  simp

lemma positive_eval {h : ℕ} (hh : 0<h) (p : R[X]) :
    psi (ladder x) (X^h * p.map (C : R →+* R[X]))=ladder x h * transform x h p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [Polynomial.map_add,mul_add,map_add,ha,hb,map_add,mul_add]
  | monomial n a =>
    rw [transform_mono,←C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,mul_left_comm,←pow_add,scalar,psi,
      phi_power _ _ _ (by omega : h+n≠0),ladder_prod _ hh]
    ring

lemma bare_eval (p : R[X]) :
    psi (ladder x) (p.map (C : R →+* R[X]))=transform x 1 p.divX := by
  have he := positive_eval x (by decide : 0<1) p.divX
  rw [pow_one,ladder_one,one_mul,mul_comm] at he
  have hz : psi (ladder x) (C (C (p.coeff 0)))=0 := by
    simpa [psi,phi_one] using scalar (psi (ladder x)) (C (p.coeff 0)) 1
  conv_lhs => rw [←divX_mul_X_add p]
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,
      map_add,hz,add_zero,he]

lemma map_form (c : Trunk.Row) :
    C (RowRec.form x c) = RowRec.form (C ∘ x) c := by
  simp [RowRec.form,map_multiset_sum]

lemma map_full (a : RowRec.Side) :
    (RowRec.full x a).map (C : R →+* R[X]) = RowRec.full (C ∘ x) a := by
  induction a using Multiset.induction_on with
  | empty => simp [RowRec.full,RowRec.product]
  | cons c a ih =>
    rw [RowRec.full,Multiset.map_cons,RowRec.product_cons,Polynomial.map_mul,
      Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,map_form,←RowRec.full,ih,
      RowRec.full,RowRec.full,Multiset.map_cons,RowRec.product_cons]

open Trunk

def first (s : Side) :=
  if leaves s=0 then RowRec.G x (zeroRows s)
  else RowRec.F (leaves s) x (zeroRows s)

theorem read_peak (s : Side) :
    psi (ladder x) (peak (C ∘ x) s)=rate (ladder x) (leaves s)*first x s := by
  rw [peak,←map_full,first,rate]
  by_cases h : leaves s=0
  · rw [ite_eq_left h,ite_eq_left h,h,pow_zero,one_mul,one_mul,bare_eval]
    rfl
  rw [ite_eq_right h,ite_eq_right h,positive_eval _ (Nat.pos_of_ne_zero h)]
  rfl

end D7.Hub
end

-- Original module D7.StarProduct
/-!
# Leading products from the two original trees

Use two polynomial variables. One carries the freely chosen star
coordinate u. The other records the scale and is set to zero only
after equal powers have been cancelled.
-/
noncomputable section
open Polynomial
namespace D7.Hub
open Trunk

variable {R : Type} [CommRing R] (x : ℕ → R)

def dropScale : R[X][X] →+* R[X] := evalRingHom 0

lemma drop_C (a : R[X]) : dropScale (C a)=a := eval_C
lemma drop_X : dropScale (R:=R) X=0 := eval_X

lemma drop_y : dropScale ∘ (C ∘ ladder x) = ladder x := by
  funext i
  simp only [Function.comp_apply,drop_C]

lemma rising_arm (s : Side) :
    (arm X (C X) (C ∘ ladder x) s).map dropScale =
    C (unheaded (ladder x) s)*peak (C ∘ x) s := by
  have hr : Follows (dropScale (C X)) (dropScale ∘ (C ∘ ladder x)) (C ∘ x) := by
    rw [drop_C,drop_y]
    exact follow_ladder x
  rw [arm_at _ _ _ _ drop_X _ hr,drop_y]

def ordered (s t : Side) := combine X (C X) (C ∘ ladder x)
  (arm X (C X) (C ∘ ladder x) s) (arm X (C X) (C ∘ ladder x) t)

lemma leading (s t : Side) :
    dropScale (ordered x s t) = mass (ladder x) s * mass (ladder x) t *
      (first x s * first x t) := by
  rw [ordered,specialize_pair _ _ _ _ drop_X,rising_arm,rising_arm,drop_y,
      scalar,scalar,read_peak,read_peak,mass,mass]
  ring

variable [IsDomain R] {s t u w : Side}

lemma nonzero_ladder (i : ℕ) (_ : i≠0) : ladder x i ≠ 0 :=
  (RowRec.rising_monic x 1 (i-1)).ne_zero

theorem ordered_eq (m : Match s t u w) (hc : bareCount s t=bareCount u w) :
    ordered x s t=ordered x u w :=
  normalized (C ∘ ladder x) m hc X_ne_zero (C X)

theorem leading_product (m : Match s t u w) (hc : bareCount s t=bareCount u w) :
    first x s * first x t = first x u * first x w := by
  have e := congrArg dropScale (ordered_eq x m hc)
  rw [leading,leading,mass_invariant _ m] at e
  have k := mass_ne (ladder x) (nonzero_ladder x)
  exact mul_left_cancel₀ (mul_ne_zero (k u) (k w)) e

theorem bare_product (m : Match s t u w) (hs : leaves s=0) (ht : leaves t=0)
    (hu : leaves u=0) (hw : leaves w=0) :
    RowRec.G x (zeroRows s)*RowRec.G x (zeroRows t) =
    RowRec.G x (zeroRows u)*RowRec.G x (zeroRows w) := by
  have hc : bareCount s t=bareCount u w := by simp [bareCount,hs,ht,hu,hw]
  simpa [first,hs,ht,hu,hw] using leading_product x m hc

theorem double_product (m : Match s t u w) (h : nu s t=2) :
    RowRec.G x (zeroRows s)*RowRec.G x (zeroRows t) =
    RowRec.G x (zeroRows u)*RowRec.G x (zeroRows w) := by
  obtain ⟨a,b,c,d⟩ := m.both_bare h
  exact bare_product x m a b c d

theorem positive_product (m : Match s t u w) (hs : leaves s≠0) (ht : leaves t≠0)
    (hu : leaves u≠0) (hw : leaves w≠0) :
    RowRec.F (leaves s) x (zeroRows s)*RowRec.F (leaves t) x (zeroRows t) =
    RowRec.F (leaves u) x (zeroRows u)*RowRec.F (leaves w) x (zeroRows w) := by
  have hc : bareCount s t=bareCount u w := by simp [bareCount,nullity,hs,ht,hu,hw]
  simpa [first,hs,ht,hu,hw] using leading_product x m hc

theorem mixed_product (m : Match s t u w) (hs : leaves s=0) (ht : leaves t≠0)
    (hu : leaves u=0) (hw : leaves w≠0) :
    RowRec.G x (zeroRows s)*RowRec.F (leaves t) x (zeroRows t) =
    RowRec.G x (zeroRows u)*RowRec.F (leaves w) x (zeroRows w) := by
  have hc : bareCount s t=bareCount u w := by simp [bareCount,nullity,hs,ht,hu,hw]
  simpa [first,hs,ht,hu,hw] using leading_product x m hc

end D7.Hub
end
