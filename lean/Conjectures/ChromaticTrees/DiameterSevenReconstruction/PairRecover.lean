import Conjectures.ChromaticTrees.DiameterSevenReconstruction.PairCommon

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.PoleProjection
/-! # Additive projection onto a prescribed power of a Laurent variable -/
noncomputable section
open scoped Classical
namespace D7.Pole
open Trunk Deck

def proj (h : ℕ) (n : ℤ) : Laurent →+ Laurent where
  toFun p := Finsupp.linearCombination ℚ (fun v : Vector => if v h=n then unit v else 0) p.coeff
  map_zero' := by simp
  map_add' p q := by simp

def atVec (v : Vector) : Laurent →+ ℚ where
  toFun p := p.coeff v
  map_zero' := by simp
  map_add' p q := by simp

lemma at_unit (v w : Vector) : atVec v (unit w)=if w=v then 1 else 0 := by
  change (unit w).coeff v=_
  rw [unit,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]

lemma proj_unit (h : ℕ) (n : ℤ) (v : Vector) : proj h n (unit v)=if v h=n then unit v else 0 := by
  change Finsupp.linearCombination ℚ (fun u : Vector => if u h=n then unit u else 0)
    (unit v).coeff=_
  rw [unit,AddMonoidAlgebra.coeff_single,Finsupp.linearCombination_single,one_smul]
  rfl

lemma proj_shift (h : ℕ) (n : ℤ) (v : Vector) (p : Laurent) :
    proj h n (unit v*p)=unit v*proj h (n-v h) p := by
  induction p using AddMonoidAlgebra.induction_on with
  | of w =>
    change proj h n (unit v*unit w)=unit v*proj h (n-v h) (unit w)
    rw [plus,proj_unit,proj_unit,Pi.add_apply]
    split_ifs with e t t
    · exact (plus v w).symm
    · omega
    · omega
    · exact (mul_zero _).symm
  | add a b ha hb => rw [mul_add,map_add,map_add,ha,hb,mul_add]
  | smul r a ha => rw [mul_smul_comm,map_rat_smul,map_rat_smul,ha,mul_smul_comm]

lemma proj_term (h r : ℕ) (n : ℤ) (L P : Row) :
    proj h n (term r L P)=if expo r L P h=n then term r L P else 0 := proj_unit _ _ _

lemma read_L {r : ℕ} {K : Row → Laurent} (k : Kernel r K) {L : Row}
    (v : valid L) (len : 2≤L.card) (q : Laurent →+ Laurent)
    (u : ∀ P, valid P → P.sum=L.sum → 1<P.card → P.card<L.card → q (term r L P)=0) :
    q (K L)=sign L.card • q (single r L) + L.card • q (block r L) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro w
  have z : Blind r L ((atVec w).comp q) := by
    intro P a b c d
    rw [AddMonoidHom.comp_apply,u P a b c d,map_zero]
  change atVec w (q (K L))=atVec w (sign L.card • q (single r L) + L.card • q (block r L))
  rw [map_add,map_rat_smul,map_nsmul,smul_eq_mul,nsmul_eq_mul]
  exact k.read v len z

lemma pos_single {L : Row} (v : valid L) (big : 0<L.card) : valid ({L.sum}:Row) := by
  intro i hi
  rw [Multiset.mem_singleton.mp hi]
  exact valid_sum v (Multiset.card_pos.mp big)

end D7.Pole
end

-- Original module D7.PoleShift
/-! # The most singular power of a marked shift at any contributing root -/
noncomputable section
open scoped Classical
namespace D7.Pole
open Trunk Deck Symbol

def S (d h : ℕ) (L : Row) := y d*K h (d ::ₘ L)
def lowest (j s : ℕ) : ℤ := -((j:ℤ)+1)-s
def raw (h : ℕ) (L : Row) := b h*single h L
def maximal (h s : ℕ) (a : Tag) := a.1=h ∧ a.2.count h=s
def initial (h s r : ℕ) (L : Row) := if r=h ∧ L.count h=s then raw h L else 0
def ceiling (h s : ℕ) (a : Tag) := a.1=h → a.2.count h≤s

lemma S_eq (d h : ℕ) (hp : 0<h) (L : Row) :
    S d h L=(L.card+1:Laurent)*R d h L := by
  rw [S,append_K h hp,mul_left_comm,←mul_assoc (y d),yb,one_mul]

lemma extra_single (d h : ℕ) (L : Row) :
    y d*single h (d ::ₘ L)=y (h+d)*raw h L := by
  have t : single h (d ::ₘ L)=block h {d}*single h L := by
    rw [single,single,block_term,Multiset.sum_singleton,Multiset.singleton_add]
  rw [t,block_eq,Multiset.map_singleton,Multiset.prod_singleton,Multiset.sum_singleton,raw]
  linear_combination (y (h+d)*b h*single h L)*(yb d)

variable {a : Tag} {h j d s : ℕ} {n : ℤ}

lemma app_root {P : Row} (v : valid P) (L : Row) :
    (basis d+expo h (d ::ₘ L) P) h=-(P.card:ℤ)-L.count h := by
  rw [Pi.add_apply,top_root _ _ v,Multiset.count_cons,basis]
  split_ifs <;> omega

lemma app_above {P : Row} (ne : h≠a.1) (l : a.2.card=j) :
    lowest j s < (basis d+expo a.1 (d ::ₘ a.2) P) h := by
  have t := other_root (d ::ₘ a.2) P ne
  have z := Multiset.count_le_card h a.2
  rw [Multiset.count_cons] at t
  rw [lowest,Pi.add_apply,basis]
  by_cases e : h=d <;> simp [e] at t z ⊢ <;> omega

lemma app_lead (v : Regular j a) (m : ceiling h s a) {P : Row} (hp : valid P)
    (card : P.card≤j+1) (l : n≤lowest j s)
    (e : (basis d+expo a.1 (d ::ₘ a.2) P) h=n) :
    n=lowest j s ∧ maximal h s a ∧ P.card=j+1 := by
  by_cases t : h=a.1
  · rw [←t,app_root hp] at e
    have b := m t.symm
    unfold lowest at *
    exact ⟨by omega,⟨t.symm,by omega⟩,by omega⟩
  have u := app_above (s:=s) (d:=d) (P:=P) t v.2.2
  omega

lemma valid_add {L : Row} (hl : valid L) (hd : 0<d) : valid (d ::ₘ L) := by
  intro i hi
  rcases Multiset.mem_cons.mp hi with rfl|k
  · exact hd
  exact hl _ k

lemma proj_term_mul (n : ℤ) (r : ℕ) (L P : Row) :
    proj h n (y d*term r L P) =
      if (basis d+expo r L P) h=n then y d*term r L P else 0 := by
  rw [term,y,plus,proj_unit]

lemma shift_projection (v : Regular j a) (m : ceiling h s a)
    (hj : 0<j) (hd : 0<d) (l : n≤lowest j s) :
    proj h n (S d a.1 a.2)=if n=lowest j s then
      sign (j+1) • (y (h+d)*initial h s a.1 a.2) else 0 := by
  let q := (proj h n).comp (AddMonoidHom.mulLeft (y d))
  have he : (d ::ₘ a.2).card=j+1 := by rw [Multiset.card_cons,v.2.2]
  have vanish (P : Row) (hp : valid P) (short : P.card<j+1) :
      q (term a.1 (d ::ₘ a.2) P)=0 := by
    change proj h n (y d*term _ _ _)=0
    rw [proj_term_mul,ite_eq_right (fun e => short.ne (app_lead v m hp short.le l e).2.2)]
  have w := valid_add v.2.1 hd
  have z := read_L (kernel a.1 v.1) w (by omega) q
    (fun P hp _ _ short => vanish P hp (short.trans_eq he))
  rw [block,vanish _ (pos_single w (by omega)) (by simp;omega),smul_zero,add_zero,he] at z
  change q (K _ _)=_
  rw [z]
  change sign (j+1) • proj h n (y d*term a.1 (d ::ₘ a.2) (d ::ₘ a.2))=_
  rw [proj_term_mul,initial]
  split
  next e =>
    obtain ⟨hn,⟨hr,hc⟩,_⟩ := app_lead v m w he.le l e
    rw [ite_eq_left hn,ite_eq_left ⟨hr,hc⟩,hr]
    exact congrArg (sign (j+1) • ·) (extra_single d h a.2)
  next e =>
    rw [smul_zero]
    split
    next hn =>
      rw [ite_eq_right (by
        rintro ⟨hr,hc⟩
        apply e
        rw [hr,app_root w,he,hc,hn,lowest,Nat.cast_succ]),mul_zero,smul_zero]
    rfl

end D7.Pole
end

-- Original module D7.PolePacket
/-! # A leading coefficient common to all shifts at a fixed root -/
noncomputable section
open scoped Classical
namespace D7.Pole
open Trunk Deck

def NoCommon (A B : Bag) := ∀ a∈A+B, A.count a≠B.count a

structure Packet (j : ℕ) (A B : Bag) : Prop where
  pos : 0<j
  layer : Layer j (A+B)
  diff : NoCommon A B
  nz : A+B≠0

structure Peak (A B : Bag) (h s : ℕ) : Prop where
  hit : ∃ a∈A+B, maximal h s a
  cap : ∀ a∈A+B, ceiling h s a

def out (d : ℕ) (A B : Bag) := FD.delta A B (S d)
def core (h s j : ℕ) (A B : Bag) := sign (j+1) • FD.delta A B (initial h s)

variable {A B : Bag} {j h s d : ℕ}

lemma peak_of {a : Tag} (ha : a∈A+B) : ∃ c, Peak A B a.1 c := by
  let W := ((A+B).toFinset.filter fun b => b.1=a.1)
  obtain ⟨b,hb,max⟩ := Finset.exists_max_image W (fun b => b.2.count a.1)
    ⟨a,Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ha,rfl⟩⟩
  obtain ⟨m,e⟩ := Finset.mem_filter.mp hb
  refine ⟨_,⟨b,Multiset.mem_toFinset.mp m,e,rfl⟩,?_⟩
  intro c hc k
  exact max _ (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hc,k⟩)

lemma Packet.hit (p : Packet j A B) : ∃ h s, Peak A B h s := by
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero p.nz
  exact ⟨_,peak_of ha⟩

lemma Packet.positive (p : Packet j A B) (k : Peak A B h s) : 0<h := by
  obtain ⟨a,ha,e,_⟩ := k.hit
  exact (p.layer _ ha).1.trans_eq e

lemma initial_detect {a c : Tag} (hd : 0<h) (m : maximal h s a) (x : Regular j a)
    (z : Regular j c) :
    atVec (-basis h+expo h a.2 a.2) (initial h s c.1 c.2)=if c=a then 1 else 0 := by
  rw [initial]
  by_cases e : c=a
  · subst c
    unfold maximal at m
    rw [ite_eq_left m,ite_eq_left rfl,raw,b,single,term,plus,at_unit,ite_eq_left rfl]
  rw [ite_eq_right e]
  split
  next g =>
    rw [raw,b,single,term,plus,at_unit,ite_eq_right]
    exact fun eq => e (Prod.ext (g.1.trans m.1.symm)
      (inject hd (z.2.2.trans x.2.2.symm) (add_left_cancel eq)))
  exact map_zero _

lemma Packet.nonzero (p : Packet j A B) (k : Peak A B h s) : core h s j A B≠0 := by
  obtain ⟨a,ha,m⟩ := k.hit
  let q := atVec (-basis h+expo h a.2 a.2)
  have step (T : Bag) (ht : ∀ c∈T, c∈A+B) : q (FD.total T (initial h s))=T.count a := by
    rw [FD.total,map_multiset_sum,Multiset.map_map]
    have f := sum_at T a 1
    rw [mul_one] at f
    refine Eq.trans ?_ f
    apply congrArg Multiset.sum
    exact Multiset.map_congr rfl (fun c hc =>
      initial_detect (p.positive k) m (p.layer a ha) (p.layer c (ht c hc)))
  rw [core]
  apply smul_ne_zero (sign_ne (by omega))
  intro e
  have t := congrArg q (sub_eq_zero.mp e)
  rw [step A (fun _ hc => Multiset.mem_add.mpr (.inl hc)),
    step B (fun _ hc => Multiset.mem_add.mpr (.inr hc))] at t
  exact p.diff _ ha (Nat.cast_injective (R:=ℚ) t)

lemma Packet.coefficient (p : Packet j A B) (k : Peak A B h s) (hd : 0<d)
    {n : ℤ} (lo : n≤lowest j s) :
    proj h n (out d A B)=if n=lowest j s then y (h+d)*core h s j A B else 0 := by
  have step (T : Bag) (ht : ∀ a∈T, a∈A+B) :
      proj h n (FD.total T (S d))=
        if n=lowest j s then y (h+d)*(sign (j+1) • FD.total T (initial h s)) else 0 := by
    induction T using Multiset.induction_on with
    | empty => simp [FD.total]
    | cons a T ih =>
      have g := ht a (Multiset.mem_cons_self ..)
      rw [FD.total_cons,FD.total_cons,map_add,shift_projection (p.layer a g) (k.cap a g)
        p.pos hd lo,ih (fun _ hi => ht _ (Multiset.mem_cons_of_mem hi))]
      split <;> simp [smul_add,mul_add]
  rw [out,FD.delta,map_sub,step A (fun _ ha => Multiset.mem_add.mpr (.inl ha)),
    step B (fun _ ha => Multiset.mem_add.mpr (.inr ha))]
  split <;> simp [core,FD.delta,smul_sub,mul_sub]

end D7.Pole
end

-- Original module D7.PoleHighest
/-! # The largest numerator in a shift with just one contributing root -/
noncomputable section
open scoped Classical
namespace D7.Pole
open Trunk Deck Symbol

def oneRoot (A B : Bag) (h : ℕ) := ∀ a ∈ A+B, a.1=h
def highest (A B : Bag) (N : ℕ) :=
  (∃ a∈A+B, a.2.sum=N) ∧ ∀ a∈A+B, a.2.sum≤N

lemma has_highest {A B : Bag} (n : A+B ≠ 0) : ∃ N, highest A B N := by
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero n
  obtain ⟨b,hb,m⟩ := Finset.exists_max_image (A+B).toFinset (fun a => a.2.sum)
    ⟨a,Multiset.mem_toFinset.mpr ha⟩
  exact ⟨_,⟨b,Multiset.mem_toFinset.mp hb,rfl⟩,fun _ hc => m _ (Multiset.mem_toFinset.mpr hc)⟩

def full (h d : ℕ) (L : Row) := b h*(L.map b).prod*y (h+L.sum+d)

lemma full_eq (h d : ℕ) (L : Row) : y d*block h (d ::ₘ L)=full h d L := by
  rw [block_eq,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,
    show h+(d+L.sum)=h+L.sum+d by omega,full]
  linear_combination (b h*(L.map b).prod*y (h+L.sum+d))*(yb d)

variable {j h d t N : ℕ} {L : Row} {A B : Bag}

lemma high_term {P : Row} (_hd : 0<d) (high : h+L.sum+d≤t)
    (hp : P.sum=(d ::ₘ L).sum) (ht : ∀ i∈P, i < (d ::ₘ L).sum ∨ h+L.sum+d<t) :
    proj t 1 (y d*term h (d ::ₘ L) P)=0 := by
  have miss : t∉P.map (h+·) := by
    intro e
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp e
    have c := ht i hi
    have b := Multiset.le_sum_of_mem hi
    rw [hp,Multiset.sum_cons] at b
    rw [Multiset.sum_cons] at c
    omega
  rw [proj_term_mul,ite_eq_right]
  rw [Pi.add_apply,basis,expo,Multiset.count_eq_zero.mpr miss,Multiset.count_cons]
  split_ifs <;> omega

lemma high_S (hh : 0<h) (hd : 0<d) (v : valid L) (big : 0<L.card)
    (high : h+L.sum+d≤t) :
    proj t 1 (S d h L)=if h+L.sum+d=t then (L.card+1) • full h d L else 0 := by
  let q := (proj t 1).comp (AddMonoidHom.mulLeft (y d))
  have he : (d ::ₘ L).card=L.card+1 := Multiset.card_cons ..
  have w := valid_add v hd
  have van (P : Row) (vp : valid P) (hp : P.sum=(d ::ₘ L).sum) (num : 1<P.card) :
      q (term h (d ::ₘ L) P)=0 :=
    high_term hd high hp (fun _ m => .inl ((taller vp num m).trans_eq hp))
  have z := read_L (kernel h hh) w (by omega) q (fun P p e n _ => van P p e n)
  rw [single,van _ w rfl (by omega),smul_zero,zero_add,he] at z
  change q (K h (d ::ₘ L))=_
  rw [z]
  change (L.card+1) • proj t 1 (y d*block h (d ::ₘ L))=_
  split
  next e =>
    rw [block,proj_term_mul,ite_eq_left,←block,full_eq]
    have t1 : t∉d ::ₘ L := by
      intro m
      have k := Multiset.le_sum_of_mem m
      rw [Multiset.sum_cons] at k
      omega
    rw [Pi.add_apply,basis,ite_eq_right (by omega),expo,Multiset.map_singleton,
      Multiset.sum_cons,show h+(d+L.sum)=t by omega,Multiset.count_singleton_self,
      ite_eq_right (by omega),Multiset.count_eq_zero.mpr t1]
    simp
  next e =>
    rw [block,high_term hd high (Multiset.sum_singleton _) (fun _ _ => .inr (lt_of_le_of_ne high e)),smul_zero]

def highPart (h d N r : ℕ) (L : Row) :=
  if h=r ∧ L.sum=N then full h d L else 0

lemma Packet.at_high (p : Packet j A B) (hh : oneRoot A B h) (m : highest A B N)
    (hd : 0<d) (lt : h+N+d≤t) :
    proj t 1 (out d A B)=if h+N+d=t then
      (j+1) • FD.delta A B (highPart h d N) else 0 := by
  have step (T : Bag) (ht : ∀ a∈T, a∈A+B) :
      proj t 1 (FD.total T (S d))=
        if h+N+d=t then (j+1) • FD.total T (highPart h d N) else 0 := by
    induction T using Multiset.induction_on with
    | empty => simp [FD.total]
    | cons a T ih =>
      have g := ht a (Multiset.mem_cons_self ..)
      obtain ⟨pos,v,l⟩ := p.layer a g
      have ah := hh a g
      have z := m.2 a g
      have lj := p.pos
      rw [FD.total_cons,FD.total_cons,map_add,ih (fun _ hi => ht _ (Multiset.mem_cons_of_mem hi)),
        hh a g,high_S (by omega) hd v (by omega) (by omega),highPart,l]
      split_ifs <;> first | omega | simp
  rw [out,FD.delta,map_sub,step A (fun _ ha => Multiset.mem_add.mpr (.inl ha)),
    step B (fun _ ha => Multiset.mem_add.mpr (.inr ha))]
  split <;> simp [FD.delta,mul_sub]

end D7.Pole
end

-- Original module D7.PoleLast
/-! # The one-block contribution at the last occupied variable -/
noncomputable section
open scoped Classical
namespace D7.Pole
open Trunk Deck

def denom (L : Row) : Vector := fun i => -(L.count i:ℤ)
def topExp (h d : ℕ) (L : Row) : Vector := -basis h+denom L+basis (h+L.sum+d)

lemma denom_prod (L : Row) : (L.map b).prod=unit (denom L) := by
  induction L using Multiset.induction_on with
  | empty => rw [show denom 0=0 by funext i; simp [denom],unit_zero];simp
  | cons i L ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,b,plus]
    apply congrArg unit
    funext k
    simp [basis,denom,Multiset.count_cons]

lemma top_unit (h d : ℕ) (L : Row) : full h d L=unit (topExp h d L) := by
  rw [full,denom_prod,b,y,plus,plus,topExp]

lemma top_inj (h d : ℕ) {A B : Row} (e : A.sum=B.sum)
    (eq : topExp h d A=topExp h d B) : A=B := by
  rw [topExp,topExp,e] at eq
  have z := add_left_cancel (add_right_cancel eq)
  apply Multiset.ext.mpr
  intro i
  have r := congrFun z i
  rw [denom,denom] at r
  omega

variable {j h d t N : ℕ} {A B : Bag}

lemma high_count (h d : ℕ) (c : Row) (A : Bag) :
    atVec (topExp h d c) (FD.total A (highPart h d c.sum))=A.count (h,c) := by
  rw [FD.total,map_multiset_sum,Multiset.map_map]
  refine Eq.trans ?_ ((sum_at A (h,c) 1).trans (mul_one _))
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  rintro ⟨r,L⟩ _
  simp only [Function.comp_apply,highPart]
  by_cases x : (r,L)=(h,c)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj x
    simp [top_unit,at_unit]
  rw [ite_eq_right x]
  split
  next k =>
    rw [top_unit,at_unit,ite_eq_right]
    exact fun he => x (Prod.ext k.1.symm (top_inj h d k.2 he))
  exact map_zero _

lemma Packet.highest_ne (p : Packet j A B) (hh : oneRoot A B h) (m : highest A B N)
    (hd : 0<d) : proj (h+N+d) 1 (out d A B)≠0 := by
  obtain ⟨a,ha,eq⟩ := m.1
  rw [p.at_high hh m hd le_rfl,ite_eq_left rfl,←eq]
  let _ := char0
  rw [nsmul_eq_mul]
  apply mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  intro he
  have e := congrArg (atVec (topExp h d a.2)) (sub_eq_zero.mp he)
  rw [high_count,high_count,←hh _ ha,Prod.mk.eta] at e
  exact p.diff _ ha (Nat.cast_injective (R:=ℚ) e)

lemma Packet.sum_pos (p : Packet j A B) (m : highest A B N) : 0<N := by
  obtain ⟨a,ha,rfl⟩ := m.1
  have r := p.layer _ ha
  exact valid_sum r.2.1 (Multiset.card_pos.mp (p.pos.trans_eq r.2.2.symm))

lemma Packet.gone (p : Packet j A B) (hh : oneRoot A B h) (m : highest A B N)
    (hd : 0<d) (lt : h+N+d<t) : proj t 1 (out d A B)=0 := by
  rw [p.at_high hh m hd lt.le,ite_eq_right lt.ne]

end D7.Pole
end

-- Original module D7.PoleLinear
/-! # Linear forms in consecutive ratios, split at one root -/
noncomputable section
namespace D7.Pole
open Trunk

def jump (i : ℕ) := basis (i+1) - basis i
def z (i : ℕ) := unit (jump i)
def Fixed (h : ℕ) (w : Laurent) :=
  ∀ n a, proj h n (w*a)=w*proj h n a

def Linear (w : Laurent) := ∀ h, 0<h →
  ∃ (a c : ℚ) (l : Laurent), Fixed h l ∧ w=a • z h+(l+c • z (h-1))

lemma jump_at (h : ℕ) : jump h h = -1 := by simp [jump,basis]
lemma jump_next (h : ℕ) : jump h (h+1) = 1 := by simp [jump,basis]
lemma jump_far {h i : ℕ} (a : h≠i) (b : h≠i+1) : jump i h=0 := by simp [jump,basis,a,b]

lemma z_eq (i : ℕ) : z i=y (i+1)*b i := by rw [z,jump,sub_eq_add_neg,y,b,plus]
lemma z_ne (i : ℕ) : z i≠0 := by
  rw [z_eq]
  exact mul_ne_zero (left_ne_zero_of_mul_eq_one (yb _)) (right_ne_zero_of_mul_eq_one (yb i))

lemma Fixed.zero (h : ℕ) : Fixed h 0 := by intro n a; simp
lemma Fixed.one (h : ℕ) : Fixed h 1 := by intro n a; simp

variable {w u : Laurent} {h i : ℕ}

lemma Fixed.add (x : Fixed h w) (y : Fixed h u) : Fixed h (w+u) := by
  intro n a
  rw [add_mul,map_add,x,y,add_mul]

lemma Fixed.scale (x : Fixed h w) (q : ℚ) : Fixed h (q • w) := by
  intro n a
  rw [smul_mul_assoc,map_rat_smul,x,smul_mul_assoc]

lemma fixed_unit {e : Vector} (t : e h=0) : Fixed h (unit e) := by
  intro n a
  rw [proj_shift,t,sub_zero]

lemma fixed_z (p : h≠i) (q : h≠i+1) : Fixed h (z i) := fixed_unit (jump_far p q)

lemma Linear.zero : Linear 0 := by
  intro h _
  exact ⟨0,0,0,Fixed.zero h,by simp⟩

lemma linear_z (i : ℕ) : Linear (z i) := by
  intro h _
  by_cases e : h=i
  · exact ⟨1,0,0,Fixed.zero h,by simp [e]⟩
  by_cases f : h=i+1
  · exact ⟨0,1,0,Fixed.zero h,by simp [f]⟩
  exact ⟨0,0,z i,fixed_z e f,by simp⟩

lemma Linear.add (x : Linear w) (y : Linear u) : Linear (w+u) := by
  intro h p
  obtain ⟨a,c,l,e,rfl⟩ := x h p
  obtain ⟨b,d,m,f,rfl⟩ := y h p
  exact ⟨a+b,c+d,l+m,e.add f,by rw [add_smul,add_smul];abel⟩

lemma Linear.scale (x : Linear w) (q : ℚ) : Linear (q • w) := by
  intro h p
  obtain ⟨a,c,l,e,rfl⟩ := x h p
  exact ⟨q*a,q*c,q • l,e.scale q,by simp only [smul_add,mul_smul]⟩

lemma Linear.sub (x : Linear w) (y : Linear u) : Linear (w-u) := by
  simpa [sub_eq_add_neg] using x.add (y.scale (-1))

lemma proj_tail (r : ℚ) (p : Laurent) (n : ℤ) (v : Vector) :
    proj h n (r • unit v*p)=r • (unit v*proj h (n-v h) p) := by
  rw [smul_mul_assoc,map_rat_smul,proj_shift]

lemma project_z (r : ℚ) (p : Laurent) (n : ℤ) :
    proj h n (r • z i*p)=r • (z i*proj h (n-jump i h) p) := proj_tail _ _ _ _

lemma project_single (h : ℕ) (n : ℤ) (i : ℕ) :
    proj h n (z i)=if jump i h=n then z i else 0 := proj_unit _ _ _

end D7.Pole
end

-- Original module D7.PoleLeading
/-! # Reading a linear multiplier against the leading shift -/
noncomputable section
namespace D7.Pole
open Trunk Deck

variable {A B : Bag} {h j s d : ℕ} {n : ℤ} {w l : Laurent} {a c γ : ℚ}

lemma nonzero_y (i : ℕ) : y i≠0 := left_ne_zero_of_mul_eq_one (yb i)
lemma nonzero_b (i : ℕ) : b i≠0 := right_ne_zero_of_mul_eq_one (yb i)
lemma jump_prev (hh : 0<h) : jump (h-1) h=1 := by
  simpa only [Nat.sub_add_cancel hh] using jump_next (h-1)

lemma Packet.lt_proj (p : Packet j A B) (k : Peak A B h s) (hd : 0<d)
    (lo : n<lowest j s) : proj h n (out d A B)=0 := by
  rw [p.coefficient k hd lo.le,ite_eq_right lo.ne]

lemma Packet.at_proj (p : Packet j A B) (k : Peak A B h s) (hd : 0<d) :
    proj h (lowest j s) (out d A B)=y (h+d)*core h s j A B := by
  rw [p.coefficient k hd le_rfl,ite_eq_left rfl]

lemma Packet.out_ne (p : Packet j A B) (hd : 0<d) : out d A B≠0 := by
  obtain ⟨h,s,k⟩ := p.hit
  intro e
  have r := p.at_proj k hd
  rw [e,map_zero] at r
  exact mul_ne_zero (nonzero_y _) (p.nonzero k) r.symm

lemma Packet.remove (p : Packet j A B) (k : Peak A B h s)
    (f : Fixed h l) (e : w=a • z h+(l+c • z (h-1)))
    (q : proj h (lowest j s-1) (w*out 1 A B)=0) : w=l+c • z (h-1) := by
  rw [e,add_mul,add_mul,map_add,map_add,project_z,project_z,jump_at,
    jump_prev (p.positive k),f,sub_neg_eq_add,sub_add_cancel,
    p.at_proj k (by decide),p.lt_proj k (by decide) (by omega),
    p.lt_proj k (by decide) (by omega),mul_zero,mul_zero,smul_zero,add_zero,add_zero] at q
  have ha : a=0 := by
    by_contra v
    exact smul_ne_zero v (mul_ne_zero (z_ne _) (mul_ne_zero (nonzero_y _) (p.nonzero k))) q
  rw [e,ha,zero_smul,zero_add]

lemma Packet.regular (p : Packet j A B) (k : Peak A B h s)
    (f : Fixed h l) (e : w=l+c • z (h-1)) :
    proj h (lowest j s) (w*out 1 A B+γ • out 2 A B)=
      (l*y (h+1)+γ • y (h+2))*core h s j A B := by
  rw [e,add_mul,map_add,map_add,f,project_z,jump_prev (p.positive k),p.at_proj k (by decide),
    p.lt_proj k (by decide) (by omega),mul_zero,smul_zero,add_zero,
    map_rat_smul,p.at_proj k (by decide), add_mul,mul_assoc,smul_mul_assoc]

lemma Packet.pin (p : Packet j A B) (k : Peak A B h s) (x : Linear w)
    (u : proj h (lowest j s-1) (w*out 1 A B)=0)
    (v : proj h (lowest j s) (w*out 1 A B+γ • out 2 A B)=0) :
    ∃ c : ℚ, w=(-γ) • z (h+1)+ c • z (h-1) := by
  obtain ⟨a,c,l,f,e⟩ := x h (p.positive k)
  have t := p.remove k f e u
  rw [p.regular k f t] at v
  have r := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp v).resolve_right (p.nonzero k))
  have b := congrArg (· * Pole.b (h+1)) r
  rw [mul_assoc,yb,mul_one,neg_mul,smul_mul_assoc,←z_eq] at b
  exact ⟨c,by rw [t,b,neg_smul]⟩

end D7.Pole
end

-- Original module D7.PoleTwo
/-! # Two shifted cumulants have no nontrivial linear relation -/
noncomputable section
namespace D7.Pole
open Trunk Deck

variable {A B : Bag} {j h s r : ℕ} {w : Laurent} {γ : ℚ}

lemma Packet.simple (p : Packet j A B) (k : Peak A B h s) (x : Linear w)
    (e : w*out 1 A B+γ • out 2 A B=0) :
    ∃ c : ℚ, w=(-γ) • z (h+1)+c • z (h-1) := by
  apply p.pin k x
  · have u := congrArg (proj h (lowest j s-1)) e
    rw [map_add,map_rat_smul,p.lt_proj k (by decide) (by omega),smul_zero,add_zero,
      map_zero] at u
    exact u
  rw [e,map_zero]

lemma distinct_pins (g : γ≠0)
    (u : ∃ c : ℚ, w=(-γ) • z (h+1)+c • z (h-1))
    (v : ∃ c : ℚ, w=(-γ) • z (r+1)+c • z (r-1)) : r≤h := by
  by_contra! m
  obtain ⟨b,e⟩ := u
  obtain ⟨c,f⟩ := v
  have q := congrArg (proj (r+2) 1) (e.symm.trans f)
  simp only [map_add,map_rat_smul,project_single] at q
  rw [jump_far (h:=r+2) (i:=h+1) (by omega) (by omega),
    jump_far (h:=r+2) (i:=h-1) (by omega) (by omega),
    jump_far (h:=r+2) (i:=r-1) (by omega) (by omega),jump_next] at q
  simp only [zero_ne_one,ite_false,ite_true,smul_zero,add_zero] at q
  exact smul_ne_zero (neg_ne_zero.mpr g) (z_ne _) q.symm

lemma fixed_pinned {t : ℕ} (m : h+2<t)
    (u : ∃ c : ℚ, w=(-γ) • z (h+1)+c • z (h-1)) : Fixed t w := by
  obtain ⟨c,rfl⟩ := u
  exact ((fixed_z (i:=h+1) (by omega) (by omega)).scale _).add
    ((fixed_z (i:=h-1) (by omega) (by omega)).scale _)

theorem Packet.two (p : Packet j A B) (x : Linear w)
    (e : w*out 1 A B+γ • out 2 A B=0) : γ=0 ∧ w=0 := by
  suffices g : γ=0 by
    rw [g,zero_smul,add_zero] at e
    exact ⟨g,(mul_eq_zero.mp e).resolve_right (p.out_ne (by decide))⟩
  by_contra g
  obtain ⟨h,s,k⟩ := p.hit
  have u := p.simple k x e
  have hh : oneRoot A B h := by
    intro a ha
    obtain ⟨n,b⟩ := peak_of ha
    have v := p.simple b x e
    exact le_antisymm (distinct_pins g u v) (distinct_pins g v u)
  obtain ⟨N,m⟩ := has_highest p.nz
  have t := p.sum_pos m
  have q := congrArg (proj (h+N+2) 1) e
  rw [map_add,fixed_pinned (by omega) u,p.gone hh m (by decide) (by omega),
    mul_zero,zero_add,map_rat_smul,map_zero] at q
  exact smul_ne_zero g (p.highest_ne hh m (by decide)) q

end D7.Pole
end

-- Original module D7.PoleReduce
/-! # Cancelling common rows preserves every evaluated shift simultaneously -/
noncomputable section
namespace D7.Pole
open Trunk Deck Symbol

variable {A B : Bag} {j : ℕ} {w : Laurent} {γ : ℚ}

theorem reduce_packet (v : Layer j (A+B)) (hj : 0<j) (ne : A≠B) :
    ∃ U V, Packet j U V ∧ ∀ d, out d A B=out d U V := by
  induction A using Multiset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases c : ∃ a∈A, a∈B
    · obtain ⟨a,ha,hb⟩ := c
      obtain ⟨A',rfl⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨B',rfl⟩ := Multiset.exists_cons_of_mem hb
      have sub : Layer j (A'+B') := by
        intro b hb
        apply v
        rcases Multiset.mem_add.mp hb with h|h
        · exact Multiset.mem_add.mpr (.inl (Multiset.mem_cons_of_mem h))
        exact Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem h))
      obtain ⟨U,V,p,t⟩ := ih A' (Multiset.lt_cons_self _ _) sub
        (fun e => ne (congrArg (Multiset.cons a) e))
      refine ⟨U,V,p,fun d => Eq.trans ?_ (t d)⟩
      rw [out,out,FD.delta,FD.delta,FD.total_cons,FD.total_cons,add_sub_add_left_eq_sub]
    have diff (a : Tag) (ha : a∈A+B) : A.count a≠B.count a := by
      intro h
      rcases Multiset.mem_add.mp ha with l|r
      · exact c ⟨a,l,Multiset.count_pos.mp (h ▸ Multiset.count_pos.mpr l)⟩
      exact c ⟨a,Multiset.count_pos.mp (h.symm ▸ Multiset.count_pos.mpr r),r⟩
    have nz : A+B≠0 := by
      intro e
      obtain ⟨a,b⟩ : A=0 ∧ B=0 := by simpa using e
      exact ne (a.trans b.symm)
    exact ⟨A,B,⟨hj,v,diff,nz⟩,fun _ => rfl⟩

lemma out_sum (u : Layer j A) (d : ℕ) :
    FD.total A (S d) = (j+1:Laurent)*FD.total A (R d) := by
  rw [←FD.total_scale]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a ha
  obtain ⟨hp,_,l⟩ := u _ ha
  change S d a.1 a.2 = _ * R d a.1 a.2
  rw [S_eq _ _ hp,l]

lemma out_delta (u : Layer j A) (v : Layer j B) (d : ℕ) :
    out d A B=(j+1:Laurent)*FD.delta A B (R d) := by
  rw [out,FD.delta,out_sum u,out_sum v,FD.delta,mul_sub]

theorem two_shifts (u : Layer j A) (v : Layer j B) (hj : 0<j) (ne : A≠B)
    (x : Linear w) (e : w*FD.delta A B (R 1)+γ • FD.delta A B (R 2)=0) :
    γ=0 ∧ w=0 := by
  have lay : Layer j (A+B) := fun a ha => (Multiset.mem_add.mp ha).elim (u a) (v a)
  obtain ⟨U,V,p,q⟩ := reduce_packet lay hj ne
  apply p.two x
  rw [←q,←q,out_delta u v,out_delta u v,mul_left_comm,←mul_smul_comm,←mul_add,e,mul_zero]

end D7.Pole
end

-- Original module D7.PoleExtra
/-! # The pole at the specified centre label in the four-term relation -/
noncomputable section
namespace D7.Pole
open Trunk Deck

variable {A B : Bag} {j h i s d : ℕ} {w : Laurent} {γ η : ℚ} {n : ℤ}

def Cross (A B : Bag) (w : Laurent) (γ η : ℚ) (i : ℕ) :=
  w*out 1 A B+γ • out 2 A B=
    η • (y 1*b i*(out (i+1) A B-z i*out i A B))

lemma fixed_y (m : h≠i) : Fixed h (y i) := fixed_unit (by simp [basis,m])
lemma fixed_b (m : h≠i) : Fixed h (b i) := fixed_unit (by simp [basis,m])
lemma Fixed.mul {l r : Laurent} (u : Fixed h l) (v : Fixed h r) : Fixed h (l*r) := by
  intro n a
  rw [mul_assoc,u,v,mul_assoc]

lemma Fixed.proj_eq {l : Laurent} (u : Fixed h l) (m : n≠0) : proj h n l=0 := by
  have t := u n 1
  have e : proj h n 1=0 := by
    rw [←unit_zero,proj_unit,Pi.zero_apply,ite_eq_right m.symm]
  rwa [e,mul_one,mul_zero] at t

lemma Linear.unit_part (x : Linear w) (m : 0<h) : ∃ c : ℚ, proj h 1 w=c • z (h-1) := by
  obtain ⟨a,c,l,f,rfl⟩ := x h m
  refine ⟨c,?_⟩
  rw [map_add,map_add,map_rat_smul,map_rat_smul,f.proj_eq one_ne_zero,
    project_single,project_single,jump_at,jump_prev m,ite_eq_left rfl,
    ite_eq_right (by decide),smul_zero,zero_add,zero_add]

lemma Packet.lower (p : Packet j A B) (k : Peak A B h s) (x : Linear w)
    (lo : n<lowest j s-1) : proj h n (w*out 1 A B+γ • out 2 A B)=0 := by
  obtain ⟨a,c,l,f,rfl⟩ := x h (p.positive k)
  rw [add_mul,add_mul,map_add,map_add,map_add,project_z,project_z,jump_at,
    jump_prev (p.positive k),f,map_rat_smul]
  repeat' rw [p.lt_proj k (by decide) (by omega)]
  simp

lemma cross_at (hi : 2 ≤ i) (T : Laurent) (n : ℤ) :
    proj i n (y 1*b i*T)=y 1*b i*proj i (n+1) T := by
  rw [mul_assoc,fixed_y (by omega),b,proj_shift,Pi.neg_apply,
    show basis i i=1 by simp [basis],sub_neg_eq_add,mul_assoc]

lemma Packet.not_centre (p : Packet j A B) (k : Peak A B i s)
    (hi : 2 ≤ i) (he : η≠0) (x : Linear w) (e : Cross A B w γ η i) : False := by
  have t := congrArg (proj i (lowest j s-2)) e
  rw [p.lower k x (by omega),map_rat_smul,cross_at hi,map_sub,
    p.lt_proj k (by omega) (by omega),z,proj_shift,jump_at,
    show lowest j s-2+1 - -1=lowest j s by omega,p.at_proj k (by omega),
    zero_sub] at t
  exact smul_ne_zero he (mul_ne_zero (mul_ne_zero (nonzero_y _) (nonzero_b _))
    (neg_ne_zero.mpr (mul_ne_zero (z_ne _) (mul_ne_zero (nonzero_y _) (p.nonzero k))))) t.symm

end D7.Pole
end

-- Original module D7.PoleMiddle
/-! # Reading the coefficient at a root other than the centre label -/
noncomputable section
namespace D7.Pole
open Trunk Deck

variable {A B : Bag} {j h i s : ℕ} {w : Laurent} {γ η : ℚ} {n : ℤ}

def kept (h i : ℕ) := if h=i+1 then (0:Laurent) else z i

lemma fix_kept {t : ℕ} (p : t≠i) (q : t≠i+1) : Fixed t (kept h i) := by
  unfold kept
  split
  · exact Fixed.zero _
  exact fixed_z p q

lemma Packet.second_proj (p : Packet j A B) (k : Peak A B h s)
    (hi : 2 ≤ i) (ne : h≠i) (lo : n≤lowest j s) :
    proj h n (out (i+1) A B-z i*out i A B)=
      if n=lowest j s then (y (h+i+1)-kept h i*y (h+i))*core h s j A B else 0 := by
  rw [map_sub,p.coefficient k (by omega) lo,←Nat.add_assoc,kept]
  by_cases t : h=i+1
  · have g : jump i h=1 := by rw [t,jump_next]
    rw [ite_eq_left t,z,proj_shift,g,p.lt_proj k (by omega) (by omega)]
    simp
  rw [ite_eq_right t,fixed_z ne t,p.coefficient k (by omega) lo]
  split <;> simp [sub_mul,mul_assoc]

lemma Packet.right_low (p : Packet j A B) (k : Peak A B h s)
    (hi : 2 ≤ i) (ne : h≠i) (e : Cross A B w γ η i) :
    proj h (lowest j s-1) (w*out 1 A B)=0 := by
  have q := congrArg (proj h (lowest j s-1)) e
  rw [map_add,map_rat_smul,p.lt_proj k (by decide) (by omega),smul_zero,add_zero,
    map_rat_smul,mul_assoc (y 1),y,proj_shift,fixed_b ne,p.second_proj k hi ne
      (by simp only [basis];split <;> omega),ite_eq_right (by
        simp only [basis];split <;> omega),mul_zero,mul_zero,smul_zero] at q
  exact q

lemma Packet.one_pin (p : Packet j A B) (k : Peak A B 1 s)
    (hi : 2 ≤ i) (x : Linear w) (e : Cross A B w γ η i) :
    ∃ c : ℚ, w=(-γ) • z (1+1)+c • z (1-1) := by
  apply p.pin k x (p.right_low k hi (by omega) e)
  rw [show w*out 1 A B+γ • out 2 A B=_ from e,
    map_rat_smul,mul_assoc (y 1),y,proj_shift,fixed_b (by omega),
    p.second_proj k hi (by omega) (by simp [basis]),
    ite_eq_right (by simp [basis]),mul_zero,mul_zero,smul_zero]

lemma Packet.middle (p : Packet j A B) (k : Peak A B h s)
    (hi : 2 ≤ i) (hh : 2≤h) (ne : h≠i) (x : Linear w) (e : Cross A B w γ η i) :
    ∃ l, Linear l ∧ l*y (h+1)+γ • y (h+2)=
      η • (y 1*b i*(y (h+i+1)-kept h i*y (h+i))) := by
  obtain ⟨a,c,l,f,r⟩ := x h (by omega)
  have q := p.remove k f r (p.right_low k hi ne e)
  have xl : Linear l := by
    rw [q] at x
    simpa using x.sub ((linear_z (h-1)).scale c)
  refine ⟨l,xl,?_⟩
  have u := congrArg (proj h (lowest j s)) e
  rw [p.regular k f q,map_rat_smul,(fixed_y (by omega)).mul (fixed_b ne),
    p.second_proj k hi ne le_rfl,ite_eq_left rfl,←mul_assoc,←smul_mul_assoc] at u
  exact mul_right_cancel₀ (p.nonzero k) u

end D7.Pole
end

-- Original module D7.PoleCross
/-! # Exclusion of the extra centre shift by separate variable projections -/
noncomputable section
namespace D7.Pole
open Trunk Deck Symbol

variable {A B : Bag} {j h i s : ℕ} {w : Laurent} {γ η : ℚ}

lemma proj_y_self (t : ℕ) : proj t 1 (y t)=y t := by simp [y,proj_unit,basis]

lemma proj_y_far {t r : ℕ} (m : t≠r) : proj t 0 (y r)=y r := by simp [y,proj_unit,basis,m]

lemma impossible_middle (hi : 2 ≤ i) (hh : 2≤h) (he : η≠0) (x : Linear w)
    (q : w*y (h+1)+γ • y (h+2)=η • (y 1*b i*(y (h+i+1)-kept h i*y (h+i)))) :
    False := by
  have t := congrArg (proj (h+i+1) 1) q
  obtain ⟨c,r⟩ := x.unit_part (h:=h+i+1) (by omega)
  rw [map_add,mul_comm w,fixed_y (by omega),r,Nat.add_sub_cancel,map_rat_smul,
    (fixed_y (by omega)).proj_eq one_ne_zero,smul_zero,add_zero,map_rat_smul,
    (fixed_y (by omega)).mul (fixed_b (by omega)),map_sub,proj_y_self,
    ((fix_kept (by omega) (by omega)).mul (fixed_y (by omega))).proj_eq one_ne_zero,
    sub_zero] at t
  have u := congrArg (proj (h+i) 0) t
  rw [fixed_y (by omega),map_rat_smul,project_single,jump_at,ite_eq_right (by decide),
    smul_zero,mul_zero,map_rat_smul,(fixed_y (by omega)).mul (fixed_b (by omega)),
    proj_y_far (by omega)] at u
  exact smul_ne_zero he (mul_ne_zero (mul_ne_zero (nonzero_y _) (nonzero_b _))
    (nonzero_y _)) u.symm

theorem Packet.cross (p : Packet j A B) (hi : 2 ≤ i) (he : η≠0) (x : Linear w)
    (e : Cross A B w γ η i) : False := by
  have hh : oneRoot A B 1 := by
    intro a ha
    obtain ⟨s,k⟩ := peak_of ha
    by_contra z
    have m := p.positive k
    by_cases n : a.1=i
    · subst i
      exact p.not_centre k hi he x e
    obtain ⟨l,y,t⟩ := p.middle k hi (by omega) n x e
    exact impossible_middle hi (by omega) he y t
  obtain ⟨h,s,k⟩ := p.hit
  obtain ⟨a,ha,eq,_⟩ := k.hit
  rw [hh _ ha] at eq
  subst h
  obtain ⟨N,m⟩ := has_highest p.nz
  have t := p.sum_pos m
  have q := congrArg (proj (1+N+(i+1)) 1) e
  rw [map_add,fixed_pinned (by omega) (p.one_pin k hi x e),
    p.gone hh m (by decide) (by omega),mul_zero,zero_add,map_rat_smul,
    p.gone hh m (by decide) (by omega),smul_zero,map_rat_smul,
    (fixed_y (by omega)).mul (fixed_b (by omega)),map_sub,
    fixed_z (by omega) (by omega),p.gone hh m (d:=i) (by omega) (by omega),
    mul_zero,sub_zero] at q
  exact smul_ne_zero he (mul_ne_zero (mul_ne_zero (nonzero_y _) (nonzero_b _))
    (p.highest_ne hh m (by omega))) q.symm

theorem cross_shifts (u : Layer j A) (v : Layer j B) (hj : 0<j) (ne : A≠B)
    (hi : 2 ≤ i) (he : η≠0) (x : Linear w)
    (e : w*FD.delta A B (R 1)+γ • FD.delta A B (R 2)=
      η • (y 1*b i*(FD.delta A B (R (i+1))-z i*FD.delta A B (R i)))) : False := by
  have lay : Layer j (A+B) := fun a ha => (Multiset.mem_add.mp ha).elim (u a) (v a)
  obtain ⟨U,V,p,q⟩ := reduce_packet lay hj ne
  apply p.cross (γ:=γ) hi he x
  simp only [Cross,←q,out_delta u v]
  rw [mul_left_comm w,←mul_smul_comm,←mul_add,e,mul_left_comm (z i),←mul_sub,
    mul_left_comm (y 1*b i),mul_smul_comm]

end D7.Pole
end

-- Original module D7.PairEmpty
/-! # The zero-order test at an empty zero centre -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

def display (L : Row) := (L.map z).sum

lemma display_linear (L : Row) : Linear (display L) := by
  induction L using Multiset.induction_on with
  | empty => simpa [display] using Linear.zero
  | cons i L ih =>
    rw [display,Multiset.map_cons,Multiset.sum_cons]
    exact (linear_z i).add ih

lemma jump_inj : Function.Injective jump := by
  intro i k e
  by_contra m
  have u := congrFun e i
  rw [jump_at,jump,Pi.sub_apply,basis,basis,ite_eq_right m] at u
  split at u <;> omega

lemma display_count (L : Row) (i : ℕ) :
    atVec (jump i) (display L)=L.count i := by
  induction L using Multiset.induction_on with
  | empty => simp [display]
  | cons k L ih =>
    change atVec _ (L.map z).sum=_ at ih
    rw [display,Multiset.map_cons,Multiset.sum_cons,map_add,ih,z,at_unit,
      jump_inj.eq_iff,Multiset.count_cons,Nat.cast_add]
    split_ifs <;> simp [add_comm] <;> omega

lemma display_inj : Function.Injective display := by
  intro L M e
  apply Multiset.ext.mpr
  intro i
  exact Nat.cast_injective (R:=ℚ) ((display_count L i).symm.trans
    ((congrArg (atVec (jump i)) e).trans (display_count M i)))

lemma form_eq (L : Row) : form L=(L.card:Poly)*X+C (display L) := by
  induction L using Multiset.induction_on with
  | empty => simp [form,RowRec.form,display]
  | cons i L ih =>
    have eq : form (i ::ₘ L)=X+C (z i)+form L := by
      simp [form,RowRec.form,RowRec.coord,model,z_eq,add_comm]
    rw [eq,ih,Multiset.card_cons,Nat.cast_succ,display,display,Multiset.map_cons,
      Multiset.sum_cons,map_add]
    ring

variable {s u : Side} {j : ℕ}

lemma impact_empty (h : Isolated s) (j : ℕ) (u : Side) :
    impact j s u=Hub.psi model.y (change j s u) := by
  rw [impact,start_isolated h,one_mul]

lemma impact_zero (h : Isolated s) (a : Seat.Fixed s u) :
    impact 0 s u=form (RowRec.buds s)-form (RowRec.buds u) := by
  have g := (closed (j:=0) a (fun _ m => (Nat.not_lt_zero _ m).elim)).leading
  have u0 : Isolated u := ⟨a.1.symm.trans h.1,a.2.symm.trans h.2⟩
  rw [zero_add,map_sub,linear_iso h,linear_iso u0,add_sub_add_right_eq_sub] at g
  exact g.symm

lemma buds_zero (s : Side) :
    slice 0 (bright s)=(RowRec.buds s).map (fun i => (i,(0:Row))) := by
  rw [slice_zero,RowRec.buds,Multiset.map_map];rfl

lemma impact_ne (h : Isolated s) (a : Seat.Fixed s u) (e : First j (bright s) (bright u)) :
    impact j s u≠0 := by
  intro eq
  by_cases p : j=0
  · subst j
    rw [impact_zero h a,form_eq,form_eq] at eq
    have z := congrArg constantCoeff (sub_eq_zero.mp eq)
    simp at z
    apply e.2
    rw [buds_zero,buds_zero,display_inj z]
  have k := Nat.pos_of_ne_zero p
  have g := (change_head s u k).2
  rw [←impact_empty h,eq,coeff_zero] at g
  exact selected_ne (allowed s) (allowed u) e k (by decide : 0<1) g.symm

end D7.Seat
end

-- Original module D7.PairCollision
/-! # The only possible collision of orders with two empty zero centres -/
noncomputable section
open PowerSeries
namespace D7.Seat
open Trunk Deck Machine Symbol Ordered

def coeffFree (k : ℕ) (s t u v : Side) := coeff k (freePart s t-freePart u v)
def Test (k j : ℕ) (s u : Side) :=
  Below j (bright s) (bright u) ∧ (k<j ∨ slice j (bright s)≠slice j (bright u))

lemma test_exists (k : ℕ) (s u : Side) : ∃ j, Test k j s u := by
  by_cases e : bright s=bright u
  · exact ⟨k+1,fun _ _ => by rw [e],.inl (Nat.lt_succ_self _)⟩
  obtain ⟨j,p,d⟩ := first_exists e
  exact ⟨j,p,.inr d⟩

variable {s t u v : Side} {j k l : ℕ}

lemma Test.first (e : Test k j s u) (h : j≤k) : First j (bright s) (bright u) :=
  ⟨e.1,e.2.resolve_left (not_lt.mpr h)⟩

lemma coeff_ne (g : Good (all s t) (all u v)) (d : First k (all s t) (all u v)) :
    (coeffFree k s t u v).coeff k≠0 :=
  (first_nonzero (allowed_add (allowed s) (allowed t)) (allowed_add (allowed u) (allowed v)) g d).2

lemma Common.leading_empty (q : Common s t u v) (h : Isolated s)
    (d : Below k (all s t) (all u v)) :
    At (k+1) ((freePart s t-freePart u v)*cross s t)
      (coeffFree k s t u v*Polynomial.C (Pole.y 1)) := by
  have x := (free_change d).mul (first_cross t h)
  rw [gain_empty s (q.isolated_right h)] at x
  exact x

theorem Common.collision (q : Common s t u v) (m : Match s t u v) (h : Isolated s)
    (g : Good (all s t) (all u v)) (d : First k (all s t) (all u v))
    (e : Test k j s u) (f : Test k l s v) :
    k=j+l+1 ∧ coeffFree k s t u v*Polynomial.C (Pole.y 1)=impact j s u*impact l s v := by
  have a := q.leading_empty h d.1
  rcases lt_or_ge (j+1+(l+1)) (k+1) with early|late
  · have b := q.empty_cross h e.1 f.1 d.1 early.le le_rfl
    rw [ite_eq_left rfl] at b
    have z := ((a.lower early).add (b.left (freePart u v))).vanish (value_zero m)
    rw [free_const,one_mul,zero_add,neg_eq_zero] at z
    exact (mul_ne_zero (impact_ne h q.left' (e.first (by omega)))
      (impact_ne h q.right' (f.first (by omega))) z).elim
  have b := q.empty_cross h e.1 f.1 d.1 le_rfl late
  have z := (a.add (b.left (freePart u v))).vanish (value_zero m)
  rw [free_const,one_mul] at z
  rcases lt_or_eq_of_le late with early|same
  · rw [ite_eq_right early.ne,add_zero] at z
    have n := (mul_eq_zero.mp z).resolve_right (Polynomial.C_ne_zero.mpr (y_ne _))
    exact (coeff_ne g d (by rw [n,Polynomial.coeff_zero])).elim
  rw [ite_eq_left same,←sub_eq_add_neg,sub_eq_zero] at z
  exact ⟨by omega,z⟩

end D7.Seat
end

-- Original module D7.PairEqual
/-! # Two empty zero centres with equally many positive neighbours -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

variable {s t u v : Side} {j k l : ℕ}

lemma types_zero {A B : Bag} (e : A.map childType=B.map childType) :
    slice 0 A=slice 0 B := by
  have r := congrArg (Multiset.map (fun i : Kind => (i.2,(0:Row)))) e
  rw [Multiset.map_map,Multiset.map_map] at r
  rw [slice_zero,slice_zero]
  exact r

lemma buds_card (s : Side) : (RowRec.buds s).card=(bright s).card := Multiset.card_map _ _

lemma same_card (e : slice 0 (bright s)=slice 0 (bright u)) :
    (RowRec.buds s).card=(RowRec.buds u).card := by
  rw [buds_zero,buds_zero] at e
  simpa only [Multiset.card_map] using congrArg Multiset.card e

lemma impact_small (h : Isolated s) (u : Side) (hj : 0<j) :
    (impact j s u).natDegree≤j := by
  rw [impact_empty h]
  exact (change_head s u hj).1

lemma impact_equal (h : Isolated s) (a : Seat.Fixed s u)
    (e : (bright s).card=(bright u).card) (j : ℕ) : (impact j s u).natDegree≤j := by
  by_cases t : j=0
  · subst j
    rw [impact_zero h a,form_eq,form_eq,buds_card,buds_card,e,add_sub_add_left_eq_sub,
      ←map_sub,natDegree_C]
  exact impact_small h u (Nat.pos_of_ne_zero t)

lemma collision_large (g : Good (all s t) (all u v)) (d : First k (all s t) (all u v))
    (a : k=j+l+1) (b : coeffFree k s t u v*C (y 1)=impact j s u*impact l s v)
    (p : (impact j s u).natDegree≤j) (q : (impact l s v).natDegree≤l) : False := by
  have n := (natDegree_mul_le (p:=impact j s u) (q:=impact l s v)).trans (Nat.add_le_add p q)
  have r := coeff_eq_zero_of_natDegree_lt (p:=impact j s u*impact l s v) (n:=k) (by omega)
  rw [←b,coeff_mul_C] at r
  exact mul_ne_zero (coeff_ne g d) (y_ne _) r

theorem Common.equal_empty (q : Common s t u v) (m : Match s t u v) (h : Isolated s)
    (g : Good (all s t) (all u v)) (e : slice 0 (bright s)=slice 0 (bright u))
    (same : (bright s).card=(bright v).card) : all s t=all u v := by
  by_contra ne
  obtain ⟨k,d⟩ := first_exists ne
  obtain ⟨j,ej⟩ := test_exists k s u
  obtain ⟨l,el⟩ := test_exists k s v
  obtain ⟨a,b⟩ := q.collision m h g d ej el
  have hj : 0<j := by
    by_contra! y
    have t := (ej.first (by omega)).2
    rw [show j=0 by omega] at t
    exact t e
  exact collision_large g d a b (impact_small h _ hj) (impact_equal h q.right' same l)

end D7.Seat
end

-- Original module D7.MarkLine
/-! # Passing from one leading coefficient to the entire polynomial -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

def ExactLine (j : ℕ) (p : Poly) :=
  ∃ A B : Bag, Layer j A ∧ Layer j B ∧ incidence A=incidence B ∧ p=FD.delta A B D
def Line (j : ℕ) (p : Poly) := ∃ n : ℕ, 0<n ∧ ExactLine j (n • p)

variable {j : ℕ} {p q : Poly}

lemma layer_plus {A B : Bag} (u : Layer j A) (v : Layer j B) : Layer j (A+B) :=
  fun a ha => (Multiset.mem_add.mp ha).elim (u a) (v a)

lemma ExactLine.zero (j : ℕ) : ExactLine j 0 :=
  ⟨0,0,by simp [Layer],by simp [Layer],rfl,by rw [FD.delta,sub_self]⟩

lemma ExactLine.add (a : ExactLine j p) (b : ExactLine j q) : ExactLine j (p+q) := by
  obtain ⟨A,B,u,v,g,rfl⟩ := a
  obtain ⟨U,V,x,y,f,rfl⟩ := b
  refine ⟨A+U,B+V,layer_plus u x,layer_plus v y,by rw [incidence_add,incidence_add,g,f],?_⟩
  rw [FD.delta,FD.delta,FD.delta,FD.total_add,FD.total_add,sub_add_sub_comm]

lemma ExactLine.neg (a : ExactLine j p) : ExactLine j (-p) := by
  obtain ⟨A,B,u,v,g,rfl⟩ := a
  exact ⟨B,A,v,u,g.symm,by rw [FD.delta,FD.delta,neg_sub]⟩

lemma ExactLine.multiple (a : ExactLine j p) (n : ℕ) : ExactLine j (n • p) := by
  induction n with
  | zero => simpa using ExactLine.zero j
  | succ n ih => rw [succ_nsmul]; exact ih.add a

lemma ExactLine.unique (a : ExactLine j p) (h : 2≤j) (e : p.coeff j=0) : p=0 := by
  obtain ⟨A,B,u,v,g,rfl⟩ := a
  have r := (total_head u).sub (total_head v)
  have z := r.2.symm.trans e
  have t : Balance j K A B := ⟨h,kernel,layer_plus u v,g,sub_eq_zero.mp z⟩
  rw [t.unique,FD.delta,sub_self]

lemma Line.add (a : Line j p) (b : Line j q) : Line j (p+q) := by
  obtain ⟨n,u,f⟩ := a
  obtain ⟨m,v,g⟩ := b
  refine ⟨n*m,Nat.mul_pos u v,?_⟩
  rw [smul_add,mul_smul,mul_smul,smul_comm n m p]
  exact (f.multiple m).add (g.multiple n)

lemma Line.neg (a : Line j p) : Line j (-p) := by
  obtain ⟨n,u,f⟩ := a
  exact ⟨n,u,by rw [smul_neg];exact f.neg⟩

lemma Line.sub (a : Line j p) (b : Line j q) : Line j (p-q) := by
  rw [sub_eq_add_neg];exact a.add b.neg

lemma Line.nat (a : Line j p) (n : ℕ) : Line j ((n:Poly)*p) := by
  obtain ⟨m,u,f⟩ := a
  exact ⟨m,u,by rw [←nsmul_eq_mul,smul_comm];exact f.multiple n⟩

lemma Line.unique (a : Line j p) (h : 2≤j) (e : p.coeff j=0) : p=0 := by
  let _ := Pole.char0
  obtain ⟨n,u,f⟩ := a
  have z := f.unique h (by rw [nsmul_eq_mul,←map_natCast (C : Laurent →+* Poly),coeff_C_mul,e,mul_zero])
  rw [nsmul_eq_mul] at z
  exact (mul_eq_zero.mp z).resolve_left (Nat.cast_ne_zero.mpr u.ne')

end D7.Seat
end

-- Original module D7.MarkExtend
/-! # Augmented selections preserve all the required incidence equations -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

def insertLabel (i : ℕ) (A : Bag) := A.map fun a => (a.1,i ::ₘ a.2)
def frequencies (j : ℕ) (k : Kind) := Multiset.replicate (k.1.choose j) k.2

lemma freq_eq (j : ℕ) (A : Bag) :
    (slice j A).map Prod.fst=(A.map childType).bind (frequencies j) := by
  induction A using Multiset.induction_on with
  | empty => simp [slice]
  | cons a A ih =>
    rw [Deck.one,Multiset.map_add,ih,Multiset.map_cons,Multiset.cons_bind]
    simp [pick,Multiset.map_map,Multiset.map_const',childType,frequencies]

lemma insert_edges (i : ℕ) (A : Bag) :
    incidence (insertLabel i A) =
    (A.map Prod.fst).map (fun r => (r,i))+incidence A := by
  induction A using Multiset.induction_on with
  | empty => simp [insertLabel,incidence]
  | cons a A ih =>
    simp only [insertLabel,incidence,Multiset.map_cons,Multiset.cons_bind] at ih ⊢
    rw [ih]
    simp only [Multiset.cons_add]
    rw [show (fun x : ℕ => (a.1,x))=Prod.mk a.1 from rfl]
    ac_rfl

variable {A B : Bag} {j i : ℕ}

lemma insert_layer (u : Layer j A) (hi : 0 < i) : Layer (j+1) (insertLabel i A) := by
  intro a ha
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨p,v,l⟩ := u c hc
  exact ⟨p,valid_add v hi,by simp [l]⟩

lemma selected_incidence (g : Good A B) (hj : 0<j) :
    incidence (slice j A)=incidence (slice j B) := by
  cases j with
  | zero => omega
  | succ k => exact g.all_incidence k

lemma insert_equal (g : Good A B) (hj : 0<j) (i : ℕ) :
    incidence (insertLabel i (slice j A))=incidence (insertLabel i (slice j B)) := by
  rw [insert_edges,insert_edges,selected_incidence g hj,freq_eq,freq_eq,g.1]

def markShift (i : ℕ) (A B : Bag) := FD.delta A B (fun h => responseD h i)
def normShift (i : ℕ) (A B : Bag) := C (b i)*markShift i A B

lemma insert_total (u : Layer j A) (i : ℕ) :
    FD.total (insertLabel i A) D=((j+1:ℕ):Poly)*(C (b i)*FD.total A (fun h => responseD h i)) := by
  rw [←FD.total_scale,←FD.total_scale,FD.total,insertLabel,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a ha
  simp only [Function.comp_apply,Symbol.append,(u a ha).2.2,Nat.cast_succ]
  rfl

lemma norm_line (x : Allowed A) (y : Allowed B) (g : Good A B) (hj : 0<j) (hi : 0 < i) :
    Line (j+1) (normShift i (slice j A) (slice j B)) := by
  have p := slice_layer x j
  have q := slice_layer y j
  refine ⟨j+1,by omega,_,_,insert_layer p hi,insert_layer q hi,insert_equal g hj i,?_⟩
  rw [nsmul_eq_mul,normShift,markShift,FD.delta,FD.delta,insert_total p,insert_total q,
    mul_sub,mul_sub]

end D7.Seat
end

-- Original module D7.MarkResponse
/-! # The two scalar responses and the exact marked shift -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

def shifted (i : ℕ) (A B : Bag) := FD.delta A B (fun h => responseQ h i)

variable {A B : Bag} {s t u v : Side} {j i : ℕ}

lemma total_response (i : ℕ) (A : Bag) :
    FD.total A (fun h => responseD h i)=
      FD.total A (fun h => responseQ h (i+1))+X*FD.total A (fun h => responseQ h i) := by
  induction A using Multiset.induction_on with
  | empty => simp [FD.total]
  | cons a A ih =>
    rw [FD.total_cons,FD.total_cons,FD.total_cons,responseD_eq,ih,mul_add]
    abel

lemma shift_response (i : ℕ) (A B : Bag) :
    markShift i A B=shifted (i+1) A B+X*shifted i A B := by
  rw [markShift,FD.delta,total_response,total_response,shifted,shifted,FD.delta,FD.delta,
    mul_sub,add_sub_add_comm]

lemma shifted_head (u : Layer j A) (v : Layer j B) (i : ℕ) :
    Head (shifted i A B) j (FD.delta A B (R i)) := by
  have t (W : Bag) (w : Layer j W) :
      Head (FD.total W (fun h => responseQ h i)) j (FD.total W (R i)) := by
    apply head_sum
    intro a ha
    rw [←(w a ha).2.2]
    exact quotient_head _ (w a ha).1 _ _
  exact (t _ u).sub (t _ v)

lemma norm_head (u : Layer j A) (v : Layer j B) (i : ℕ) :
    Head (normShift i A B) (j+1) (b i*FD.delta A B (R i)) := by
  have g := (shifted_head u v (i+1)).next.add (shifted_head u v i).shift
  rw [zero_add,←shift_response] at g
  exact g.scale _

lemma ask_total (i : ℕ) (A : Bag) :
    ask i (FD.total A (Machine.marked model))=FD.total A (fun h => responseD h i) := by
  rw [ask,FD.total,sum_multiply,map_multiset_sum,Multiset.map_map];rfl

lemma ask_sub (i : ℕ) (p q : Dual) : ask i (p-q)=ask i p-ask i q := by
  rw [ask,ask,ask,←map_sub]
  apply congrArg (Hub.psi model.y)
  ring

lemma ask_change (j i : ℕ) (s u : Side) :
    ask i (change j s u)=markShift i (slice j (bright s)) (slice j (bright u)) := by
  rw [change,FD.delta,ask_sub,ask_total,ask_total];rfl

lemma no_zero_shift (hj : 0<j) (u : Layer j A) (v : Layer j B) :
    markShift 0 A B=shifted 1 A B := by
  have t (W : Bag) (w : Layer j W) :
      FD.total W (fun h => responseQ h 0)=0 := by
    rw [FD.total,Multiset.sum_eq_zero]
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hp
    exact responseQ_zero _ (Multiset.card_pos.mp (hj.trans_eq (w a ha).2.2.symm))
  have r : shifted 0 A B=0 := by rw [shifted,FD.delta,t A u,t B v,sub_self]
  rw [shift_response,r,mul_zero,add_zero]

lemma empty_shift (h : Isolated s) (hj : 0<j) (u : Side) :
    impact j s u=shifted 1 (slice j (bright s)) (slice j (bright u)) := by
  rw [impact_empty h,←ask_zero,ask_change,no_zero_shift hj
    (slice_layer (allowed s) j) (slice_layer (allowed u) j)]

lemma free_line (d : Below j (all s t) (all u v)) (hj : 0<j)
    (g : Good (all s t) (all u v)) : Line j (coeffFree j s t u v) := by
  let _ := Pole.char0
  refine ⟨j,hj,_,_,slice_layer (allowed_add (allowed s) (allowed t)) j,
    slice_layer (allowed_add (allowed u) (allowed v)) j,selected_incidence g hj,?_⟩
  rw [nsmul_eq_mul]
  exact (Machine.free_first model d).2

end D7.Seat
end

-- Original module D7.PairUnequal
/-! # The exceptional order-zero term for unequal numbers of neighbours -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

variable {A B : Bag} {j n m : ℕ} {p : Poly} {w : Laurent}

lemma remove_y (A B : Bag) (i : ℕ) : normShift i A B*C (y i)=markShift i A B := by
  rw [normShift,mul_comm _ (C (y i)),←mul_assoc,←map_mul,yb,map_one,one_mul]

lemma cancel_empty (e : p*C (y 1)=shifted 1 A B*
    ((n:Poly)*X+C w-(m:Poly)*X)) :
    (p+(m:Poly)*normShift 1 A B-(n:Poly)*normShift 1 A B)*C (y 1)=
      C w*shifted 1 A B+(m:Poly)*shifted 2 A B-(n:Poly)*shifted 2 A B := by
  rw [sub_mul,add_mul,e,mul_assoc (m:Poly),mul_assoc (n:Poly),
    remove_y,shift_response]
  ring

lemma transfer_lower (x : Line (j+1) p) (hj : 0<j) {q : Poly} {i : ℕ}
    (e : p*C (y i)=q) (lo : q.natDegree≤j) : q=0 := by
  have r := coeff_eq_zero_of_natDegree_lt (p:=q) (n:=j+1) (by omega)
  rw [←e,coeff_mul_C] at r
  have t := x.unique (by omega) ((mul_eq_zero.mp r).resolve_right (y_ne _))
  rw [←e,t,zero_mul]

theorem unequal_empty (u : Layer j A) (v : Layer j B) (hj : 0<j) (ne : A≠B)
    (x : Line (j+1) p) (a : Line (j+1) (normShift 1 A B)) (lin : Linear w)
    (e : p*C (y 1)=shifted 1 A B*((n:Poly)*X+C w-(m:Poly)*X)) :
    m=n := by
  have t := cancel_empty e
  have b := shifted_head u v 2
  have r := (((shifted_head u v 1).scale w).add (nat_head b m)).sub (nat_head b n)
  have z := transfer_lower ((x.add (a.nat m)).sub (a.nat n)) hj t r.1
  have f := r.2
  rw [z,coeff_zero] at f
  have q : w*FD.delta A B (R 1)+((m:ℚ)-n) • FD.delta A B (R 2)=0 := by
    rw [sub_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,
      nsmul_eq_mul,nsmul_eq_mul,←add_sub_assoc]
    exact f.symm
  exact Nat.cast_injective (R:=ℚ) (sub_eq_zero.mp (two_shifts u v hj ne lin q).1)

end D7.Seat
end

-- Original module D7.PairRecover
/-! # Positive recovery for two isolated zero centres -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

variable {s t u v : Side} {j k : ℕ}

lemma Common.empty_last (q : Common s t u v) (h : Isolated s)
    (g : Good (all s t) (all u v)) (d : First (j+1) (all s t) (all u v))
    (e : First j (bright s) (bright u)) (a : Good (bright s) (bright u))
    (b : coeffFree (j+1) s t u v*C (y 1)=impact j s u*impact 0 s v) :
    (bright s).card=(bright v).card := by
  have hj : 0<j := by
    by_contra! n
    exact e.2 (a.low _ (by omega))
  rw [empty_shift h hj,impact_zero h q.right',form_eq,form_eq,buds_card,buds_card,
    show ∀ (x y u v : Poly), x+y-(u+v)=x+(y-v)-u by intros;ring,←map_sub] at b
  exact (unequal_empty (slice_layer (allowed s) j) (slice_layer (allowed u) j) hj e.2
    (free_line d.1 (by omega) g) (norm_line (allowed s) (allowed u) a hj (by decide))
    ((display_linear _).sub (display_linear _)) b).symm

theorem Common.empty (q : Common s t u v) (m : Match s t u v) (h : Isolated s)
    (g : Good (all s t) (all u v)) (e : slice 0 (bright s)=slice 0 (bright u))
    (a : (bright s).card≠(bright v).card → Good (bright s) (bright u)) :
    all s t=all u v := by
  by_cases same : (bright s).card=(bright v).card
  · exact q.equal_empty m h g e same
  by_contra ne
  obtain ⟨k,d⟩ := first_exists ne
  obtain ⟨j,ej⟩ := test_exists k s u
  obtain ⟨l,el⟩ := test_exists k s v
  obtain ⟨z,b⟩ := q.collision m h g d ej el
  have f := ej.first (by omega)
  have hj : 0<j := by
    by_contra! n
    exact f.2 ((a same).low _ (by omega))
  by_cases r : l=0
  · subst l
    rw [Nat.add_zero] at z
    subst k
    exact same (q.empty_last h g d f (a same) b)
  exact collision_large g d z b (impact_small h _ hj) (impact_small h _ (Nat.pos_of_ne_zero r))

theorem empty_children (m : Match s t u v) (p : Seat.Fixed s u) (r : Seat.Fixed t v)
    (hs : Isolated s) (ht : Isolated t) (g : Good (all s t) (all u v))
    (es : Zero.neighbours s=Zero.neighbours u) (et : Zero.neighbours t=Zero.neighbours v)
    (side : (bright s).card≠(bright t).card → Good (bright s) (bright u)) :
    allChildren s t=allChildren u v := by
  have w : Seat.Fixed s t := ⟨hs.1.trans ht.1.symm,hs.2.trans ht.2.symm⟩
  have q : Common s t u v := ⟨w,p,⟨w.1.trans r.1,w.2.trans r.2⟩⟩
  rw [←bright_types,←bright_types] at es et
  apply child_eq p r
  apply q.empty m hs g (types_zero es)
  intro n
  have d := congrArg Multiset.card et
  rw [Multiset.card_map,Multiset.card_map] at d
  exact side (fun e => n (e.trans d))

end D7.Seat
end
