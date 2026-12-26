import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.CentralMachine

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.CumulantRing
/-! # Laurent exponents of unmarked cumulant blocks -/
noncomputable section
open scoped Classical
namespace D7.Pole
open Trunk

abbrev Vector := ℕ → ℤ
abbrev Laurent := AddMonoidAlgebra ℚ Vector

def unit (v : Vector) : Laurent := AddMonoidAlgebra.single v 1
def basis (i : ℕ) : Vector := fun k => if k=i then 1 else 0
def y (i : ℕ) := unit (basis i)
def b (i : ℕ) := unit (-basis i)
def valid (s : Row) := ∀ i ∈ s, 0 < i

lemma plus (a b : Vector) : unit a*unit b=unit (a+b) := by
  rw [unit,unit,AddMonoidAlgebra.single_mul_single,unit,mul_one]

lemma unit_zero : unit 0=1 := AddMonoidAlgebra.one_def.symm
lemma yb (i : ℕ) : y i*b i=1 := by rw [y,b,plus,add_neg_cancel,unit_zero]

def observe (f : Vector → ℚ) : Laurent →+ ℚ where
  toFun p := Finsupp.linearCombination ℚ f p.coeff
  map_zero' := by simp
  map_add' p q := by simp

lemma see (f : Vector → ℚ) (v : Vector) : observe f (unit v)=f v := by
  change Finsupp.linearCombination ℚ f (unit v).coeff=f v
  rw [unit,AddMonoidAlgebra.coeff_single,Finsupp.linearCombination_single,one_smul]

lemma char0 : CharZero Laurent := by
  have o : observe (fun _ => 1) 1=1 := by rw [←unit_zero,see]
  constructor
  intro m n e
  have q := congrArg (observe (fun _ => 1)) e
  rw [←nsmul_one,←nsmul_one (A:=Laurent) n,map_nsmul,map_nsmul,o] at q
  simpa using q

def expo (h : ℕ) (L P : Row) : Vector := fun k =>
  (((P.map (h+·)).count k):ℤ)-(if k=h then (P.card:ℤ) else 0)-(L.count k:ℤ)
def term (h : ℕ) (L P : Row) := unit (expo h L P)
def block (h : ℕ) (L : Row) := term h L {L.sum}
def single (h : ℕ) (L : Row) := term h L L

lemma exp_add (h : ℕ) (A B P Q : Row) :
    expo h (A+B) (P+Q)=expo h A P+expo h B Q := by
  funext k
  simp only [expo,Multiset.map_add,Multiset.count_add,Multiset.card_add,Pi.add_apply]
  split <;> omega

lemma term_add (h : ℕ) (A B P Q : Row) :
    term h A P*term h B Q=term h (A+B) (P+Q) := by
  rw [term,term,term,plus,exp_add]

lemma block_term (h : ℕ) (A B P : Row) :
    block h A*term h B P=term h (A+B) (A.sum ::ₘ P) := by
  rw [block,term_add,Multiset.singleton_add]

lemma block_nil (h : ℕ) : block h 0=1 := by
  have e : expo h 0 {Multiset.sum (0 : Row)}=0 := by
    funext k
    simp [expo,Multiset.count_singleton]
  rw [block,term,e,unit_zero]

lemma block_eq (h : ℕ) (L : Row) :
    block h L = b h * (L.map b).prod * y (h+L.sum) := by
  have sum (r : Row) : (r.map b).prod=unit (fun i => -(r.count i:ℤ)) := by
    induction r using Multiset.induction_on with
    | empty => simp [unit_zero,show (fun _ : ℕ => (0:ℤ))=0 from rfl]
    | cons i r ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,ih,b,plus]
      apply congrArg unit
      funext k
      simp [basis,Multiset.count_cons]
  rw [block,term,sum,b,y,plus,plus]
  apply congrArg unit
  funext k
  simp [expo,basis,Multiset.count_singleton]
  split_ifs <;> omega

lemma top_root {P : Row} (h : ℕ) (L : Row) (hp : valid P) :
    expo h L P h=-(P.card:ℤ)-(L.count h:ℤ) := by
  have hx : h∉P.map (h+·) := by
    intro e
    obtain ⟨i,hi,he⟩ := Multiset.mem_map.mp e
    have := hp i hi
    omega
  simp [expo,Multiset.count_eq_zero.mpr hx]

lemma other_root (L P : Row) {h s : ℕ} (ne : h≠s) :
    -(L.count h:ℤ) ≤ expo s L P h := by
  rw [expo,ite_eq_right ne]
  omega

lemma valid_parts {A B L : Row} (h : valid L) (e : A+B=L) : valid A ∧ valid B := by
  subst L
  exact ⟨fun i hi => h i (Multiset.mem_add.mpr (Or.inl hi)),
    fun i hi => h i (Multiset.mem_add.mpr (Or.inr hi))⟩

lemma valid_sum {L : Row} (h : valid L) (ne : L≠0) : 0<L.sum := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero ne
  exact (h _ hi).trans_le (Multiset.le_sum_of_mem hi)

end D7.Pole
end

-- Original module D7.CumulantParts
/-!
# Recurrence for the two exposed parts of a cumulant

The Euler logarithmic derivative gives the singleton coefficient
(-1)^(j-1) j! and the one-block coefficient j. Antidiagonals count
positions even when their values are identical.
-/
noncomputable section
namespace D7.Pole
open Trunk

def Kernel (h : ℕ) (K : Row → Laurent) :=
  ∀ L, FD.conv (block h) K L=L.card • block h L

def only (L : Row) := L.antidiagonal.filter fun p => p.1≠0
def sign : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n+2 => -((n:ℚ)+2)*sign (n+1)

lemma sign_ne {n : ℕ} (h : 0<n) : sign n≠0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => exact one_ne_zero
    | k+2 => rw [sign]; exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) (ih _ (by omega) (by omega))

lemma sign_eq {n : ℕ} (h : 2≤n) : sign n=-(n:ℚ)*sign (n-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm 2,sign]
  simp

lemma antidiag_left (L : Row) : L.antidiagonal.map Prod.fst=L.powerset := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons i L ih =>
    rw [Multiset.antidiagonal_cons,Multiset.map_add,Multiset.powerset_cons,←ih,
      Multiset.map_map,Multiset.map_map,Multiset.map_map]
    rfl

lemma one_left (L : Row) :
    ((only L).filter (fun p => p.1.card=1)).card=L.card := by
  have h : (only L).filter (fun p => p.1.card=1)=
      L.antidiagonal.filter (fun p => p.1.card=1) := by
    rw [only,Multiset.filter_filter]
    apply Multiset.filter_congr
    intro p _
    exact and_iff_left_of_imp (fun q => fun e => by simp [e] at q)
  have eq := FD.select_card L 1
  rw [←antidiag_left,Multiset.filter_map] at eq
  rw [h,←Multiset.card_map Prod.fst]
  change (((L.antidiagonal.filter ((fun a : Row => a.card=1) ∘ Prod.fst)).map Prod.fst).card)=_
  rw [eq,Multiset.card_powersetCard,Nat.choose_one_right]

lemma restricted_sum (L : Row) (f : Row × Row → ℚ) (a : ℚ)
    (h : ∀ p∈only L, f p=if p.1.card=1 then a else 0) :
    ((only L).map f).sum=L.card*a := by
  have eq (S : Multiset (Row × Row)) :
      (S.map (fun p => if p.1.card=1 then a else 0)).sum=
        ((S.filter (fun p => p.1.card=1)).card:ℚ)*a := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons p S ih =>
      by_cases k : p.1.card=1 <;> simp [ih,k]; ring
  rw [Multiset.map_congr rfl h,eq,one_left]

variable {K : Row → Laurent} {h : ℕ}

lemma Kernel.rest (k : Kernel h K) (L : Row) : K L=
    L.card • block h L-((only L).map fun p => block h p.1*K p.2).sum := by
  have e := k L
  rw [FD.conv,FD.parts,Multiset.map_cons,Multiset.sum_cons,block_nil,one_mul] at e
  exact eq_sub_of_add_eq e

lemma Kernel.empty (k : Kernel h K) : K 0=0 := by
  simpa [FD.conv,block_nil] using k 0

lemma Kernel.one (k : Kernel h K) {L : Row} (len : L.card=1) : K L=single h L := by
  have z : ((only L).map fun p => block h p.1*K p.2).sum=0 := by
    apply Multiset.sum_eq_zero
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨eq,ne⟩ := Multiset.mem_filter.mp hp
    have := FD.split_size eq
    have := Multiset.card_pos.mpr ne
    rw [Multiset.card_eq_zero.mp (show p.2.card=0 by omega),k.empty,mul_zero]
  rw [k.rest,z,len,one_smul,sub_zero]
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp len
  simp [block,single]

def Blind (h : ℕ) (L : Row) (q : Laurent →+ ℚ) :=
  ∀ P : Row, valid P → P.sum=L.sum → 1<P.card → P.card<L.card → q (term h L P)=0

def pref (h : ℕ) (L : Row) (q : Laurent →+ ℚ) := q.comp (AddMonoidHom.mulLeft (block h L))

lemma pref_apply (h : ℕ) (A B P : Row) (q : Laurent →+ ℚ) :
    pref h A q (term h B P)=q (term h (A+B) (A.sum ::ₘ P)) := by
  exact congrArg q (block_term h A B P)

lemma Blind.next {A B : Row} {q : Laurent →+ ℚ} (u : Blind h (A+B) q)
    (a : valid A) (ne : A≠0) : Blind h B (pref h A q) := by
  intro P v e n l
  rw [pref_apply]
  apply u
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl|t
    · exact valid_sum a ne
    exact v x t
  · rw [Multiset.sum_cons,Multiset.sum_add,e]
  · rw [Multiset.card_cons];omega
  have := Multiset.card_pos.mpr ne
  rw [Multiset.card_cons,Multiset.card_add]
  omega

end D7.Pole
end

-- Original module D7.CumulantTrace
/-! # Reading the extreme partitions by additive probes -/
noncomputable section
namespace D7.Pole
open Trunk

variable {h : ℕ} {K : Row → Laurent} {A B L : Row} {q : Laurent →+ ℚ}

lemma cons_positive (a : valid A) (ha : A≠0) (b : valid B) : valid (A.sum ::ₘ B) := by
  intro i hi
  rcases Multiset.mem_cons.mp hi with rfl|hb
  · exact valid_sum a ha
  exact b i hb

lemma Blind.short (u : Blind h (A+B) q) (a : valid A) (ha : A≠0)
    (b : valid B) (hb : 1<B.card) : pref h A q (block h B)=0 := by
  rw [block,pref_apply]
  apply u
  · apply cons_positive a ha
    intro i hi
    rw [Multiset.mem_singleton.mp hi]
    exact valid_sum b (Multiset.card_pos.mp (by omega))
  · simp
  · simp
  have := Multiset.card_pos.mpr ha
  rw [Multiset.card_add]
  simp only [Multiset.card_cons,Multiset.card_singleton]
  omega

lemma Blind.wide (u : Blind h (A+B) q) (a : valid A) (ha : 1<A.card)
    (b : valid B) (hb : 0<B.card) : pref h A q (single h B)=0 := by
  rw [single,pref_apply]
  apply u _ (cons_positive a (Multiset.card_pos.mp (by omega)) b)
  · simp
  · rw [Multiset.card_cons];omega
  rw [Multiset.card_cons,Multiset.card_add]
  omega

lemma just_one (one : A.card=1) : pref h A q (single h B)=q (single h (A+B)) := by
  rw [single,pref_apply]
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp one
  rw [Multiset.singleton_add,Multiset.sum_singleton,single]

def Exposed (h : ℕ) (K : Row → Laurent) (L : Row) :=
  ∀ q : Laurent →+ ℚ, Blind h L q →
    q (K L)=sign L.card*q (single h L)+
      if 1<L.card then L.card*q (block h L) else 0

lemma prefix_trace (u : Blind h (A+B) q) (a : valid A) (ha : A≠0)
    (b : valid B) (e : Exposed h K B) :
    q (block h A*K B)=if A.card=1 then sign ((A+B).card-1)*q (single h (A+B)) else 0 := by
  have x := e _ (u.next a ha)
  have s : (if 1<B.card then (B.card:ℚ)*pref h A q (block h B) else 0)=0 := by
    split
    next hb => rw [u.short a ha b hb,mul_zero]
    rfl
  rw [s,add_zero] at x
  change pref h A q (K B)=_
  rw [x]
  by_cases one : A.card=1
  · rw [ite_eq_left one,just_one one,Multiset.card_add,one,Nat.add_sub_cancel_left]
  rw [ite_eq_right one]
  by_cases t : 0<B.card
  · have := Multiset.card_pos.mpr ha
    rw [u.wide a (by omega) b t,mul_zero]
  rw [show B.card=0 by omega,sign,zero_mul]

theorem Kernel.exposed (k : Kernel h K) (L : Row) (v : valid L) : Exposed h K L := by
  induction L using Multiset.strongInductionOn with
  | _ L ih =>
    intro q u
    by_cases z : L=0
    · subst L
      simp [k.empty,sign]
    have hpos := Multiset.card_pos.mpr z
    by_cases e : L.card=1
    · rw [k.one e,e,sign,one_mul,ite_eq_right (by decide),add_zero]
    have big : 2≤L.card := by omega
    have g (p : Row × Row) (hp : p∈only L) :
        q (block h p.1*K p.2)=
        if p.1.card=1 then sign (L.card-1)*q (single h L) else 0 := by
      obtain ⟨hp,ne⟩ := Multiset.mem_filter.mp hp
      have he := Multiset.mem_antidiagonal.mp hp
      obtain ⟨a,b⟩ := valid_parts v he
      have lt : p.2<L := by
        rw [←he]
        exact lt_add_of_pos_left _ (bot_lt_iff_ne_bot.mpr ne)
      have ex := ih p.2 lt b
      rw [←he] at u ⊢
      exact prefix_trace u a ne b ex
    rw [k.rest,map_sub,map_nsmul,nsmul_eq_mul,map_multiset_sum,Multiset.map_map]
    simp only [Function.comp_def]
    rw [restricted_sum L _ _ g,sign_eq big,ite_eq_left (by omega)]
    ring

lemma Kernel.read (k : Kernel h K) (v : valid L) (len : 2≤L.card) (u : Blind h L q) :
    q (K L)=sign L.card*q (single h L)+L.card*q (block h L) := by
  rw [k.exposed L v q u,ite_eq_left (by omega)]

end D7.Pole
end

-- Original module D7.CumulantIsolate
/-! # Isolating a maximal pole at a chosen root -/
noncomputable section
open scoped Classical
namespace D7.Pole
open Trunk Deck

lemma shift_count (h k : ℕ) (L : Row) :
    (L.map (h+·)).count k=if h≤k then L.count (k-h) else 0 := by
  by_cases t : h≤k
  · rw [ite_eq_left t]
    conv => lhs; lhs; rw [←Nat.add_sub_of_le t]
    exact Multiset.count_map_eq_count' _ L (fun _ _ e => Nat.add_left_cancel e) _
  rw [ite_eq_right t]
  apply Multiset.count_eq_zero.mpr
  intro hx
  obtain ⟨i,_,e⟩ := Multiset.mem_map.mp hx
  omega

lemma inject {h : ℕ} (hp : 0<h) {A B : Row} (len : A.card=B.card)
    (e : expo h A A=expo h B B) : A=B := by
  apply Multiset.ext.mpr
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have u := congrFun e i
    rw [expo,expo,shift_count,shift_count,len] at u
    by_cases t : h ≤ i
    · rw [ite_eq_left t,ite_eq_left t,ih (i-h) (by omega)] at u
      omega
    rw [ite_eq_right t,ite_eq_right t] at u
    omega

def atom (v : Vector) := observe (fun t => if t=v then 1 else 0)

lemma atom_term (v : Vector) (h : ℕ) (L P : Row) :
    atom v (term h L P)=if expo h L P=v then 1 else 0 := see _ _

def Regular (j : ℕ) (a : Tag) := 0<a.1 ∧ valid a.2 ∧ a.2.card=j
def Layer (j : ℕ) (S : Bag) := ∀ a ∈ S, Regular j a

def Below (d : Tag) (a : Tag) :=
  if a.1=d.1 then a.2.count d.1≤d.2.count d.1
  else a.2.count d.1<d.2.card+d.2.count d.1

variable {a d : Tag} {j : ℕ} {P : Row}

lemma cap_excludes (rd : Regular j d) (below : Below d a) (vp : valid P)
    (lt : P.card<j) : expo a.1 a.2 P≠expo d.1 d.2 d.2 := by
  intro same
  have eq := congrFun same d.1
  rw [top_root _ _ rd.2.1,rd.2.2] at eq
  unfold Below at below
  split at below
  next r =>
    rw [r,top_root _ _ vp] at eq
    omega
  next r =>
    have e := other_root a.2 P (Ne.symm r)
    rw [rd.2.2] at below
    omega

lemma cap_identifies (rd : Regular j d) (ra : Regular j a) (below : Below d a)
    (e : expo a.1 a.2 a.2=expo d.1 d.2 d.2) : a=d := by
  by_cases r : a.1=d.1
  · rw [r] at e
    exact Prod.ext r (inject rd.1 (ra.2.2.trans rd.2.2.symm) e)
  have z := congrFun e d.1
  rw [top_root _ _ rd.2.1] at z
  rw [Below,ite_eq_right r] at below
  have u := other_root a.2 a.2 (Ne.symm r)
  omega

def Laws (K : ℕ → Row → Laurent) := ∀ h, 0<h → Kernel h (K h)

lemma isolated {K : ℕ → Row → Laurent} (law : Laws K) (len : 2≤j)
    (rd : Regular j d) (ra : Regular j a) (below : Below d a) :
    atom (expo d.1 d.2 d.2) (K a.1 a.2) = if a=d then sign j else 0 := by
  have p := ra.2.2
  have vanish (P : Row) (v : valid P) (l : P.card<j) :
      atom (expo d.1 d.2 d.2) (term a.1 a.2 P)=0 := by
    rw [atom_term,ite_eq_right (cap_excludes rd below v l)]
  have u : Blind a.1 a.2 (atom (expo d.1 d.2 d.2)) :=
    fun P v _ _ l => vanish P v (l.trans_eq p)
  have nul : valid ({a.2.sum}:Row) := by
    intro i hi
    rw [Multiset.mem_singleton.mp hi]
    exact valid_sum ra.2.1 (Multiset.card_pos.mp (by omega))
  rw [(law _ ra.1).read ra.2.1 (by omega) u,block,vanish _ nul (by simp;omega),mul_zero,add_zero,
      single,atom_term,p]
  by_cases e : a=d
  · subst a; simp
  rw [ite_eq_right e,ite_eq_right (fun k => e (cap_identifies rd ra below k)),mul_zero]

end D7.Pole
end

-- Original module D7.CumulantClean
/-! # Elimination of rows that contain their own root -/
noncomputable section
open scoped Classical
namespace D7.Pole
open Trunk Deck

def sumOn (A : Bag) (F : Tag → ℚ) := (A.map F).sum

lemma sum_at (A : Bag) (d : Tag) (v : ℚ) :
    sumOn A (fun a => if a=d then v else 0)=(A.count d:ℚ)*v := by
  induction A using Multiset.induction_on with
  | empty => simp [sumOn]
  | cons a A ih =>
    by_cases e : a=d
    · subst a
      simp [sumOn] at ih ⊢
      rw [ih];ring
    simp [sumOn,e,Ne.symm e] at ih ⊢
    exact ih

lemma sum_of (A : Bag) (F G : Tag → ℚ) (e : ∀ a∈A, F a=G a) :
    sumOn A F=sumOn A G := congrArg Multiset.sum (Multiset.map_congr rfl e)

lemma sum_add (A : Bag) (F G : Tag → ℚ) :
    sumOn A (fun a => F a+G a)=sumOn A F+sumOn A G := by rw [sumOn,Multiset.sum_map_add];rfl

structure Balance (j : ℕ) (K : ℕ → Row → Laurent) (A B : Bag) : Prop where
  len : 2≤j
  law : Laws K
  lay : Layer j (A+B)
  i : incidence A=incidence B
  eq : FD.total A K=FD.total B K

variable {j : ℕ} {K : ℕ → Row → Laurent} {A B : Bag} {d : Tag}

lemma Balance.probe (e : Balance j K A B) (q : Laurent →+ ℚ) (F : Tag → ℚ)
    (p : ∀ a∈A+B, q (K a.1 a.2)=F a) : sumOn A F=sumOn B F := by
  have t := congrArg q e.eq
  simp only [FD.total,map_multiset_sum,Multiset.map_map,Function.comp_def] at t
  exact (sum_of _ _ _ (fun a ha => (p a (Multiset.mem_add.mpr (Or.inl ha))).symm)).trans
    (t.trans (sum_of _ _ _ (fun a ha => p a (Multiset.mem_add.mpr (Or.inr ha)))))

lemma Balance.forbid (e : Balance j K A B) (hd : d ∈ A+B)
    (diff : ∀ a∈A+B, A.count a≠B.count a)
    (below : ∀ a∈A+B, Below d a) : False := by
  have u := e.probe (atom (expo d.1 d.2 d.2)) (fun a => if a=d then sign j else 0)
    (fun a ha => isolated e.law e.len (e.lay _ hd) (e.lay _ ha) (below a ha))
  rw [sum_at,sum_at] at u
  exact diff d hd (Nat.cast_injective (R:=ℚ)
    (mul_right_cancel₀ (sign_ne (by have := e.len;omega)) u))

def own (a : Tag) := a.2.count a.1

lemma Balance.clean (e : Balance j K A B)
    (diff : ∀ a∈A+B, A.count a≠B.count a) (hd : d ∈ A+B) : own d=0 := by
  by_contra bad
  obtain ⟨r,hr,max⟩ := Finset.exists_max_image (A+B).toFinset own
    ⟨d,Multiset.mem_toFinset.mpr hd⟩
  have hmem := Multiset.mem_toFinset.mp hr
  have rd := e.lay _ hmem
  have hs := max d (Multiset.mem_toFinset.mpr hd)
  apply e.forbid hmem diff
  intro a ha
  have k := max a (Multiset.mem_toFinset.mpr ha)
  unfold own at k hs bad
  rw [Below]
  split
  next eq => rw [eq] at k; exact k
  have bound := Multiset.count_le_card r.1 a.2
  have a1 := (e.lay _ ha).2.2
  have a2 := rd.2.2
  omega

lemma Balance.pure (e : Balance j K A B)
    (diff : ∀ a∈A+B, A.count a≠B.count a) (hd : d ∈ A+B) :
    ∃ s, (s,Multiset.replicate j d.1)∈A+B := by
  by_contra bad
  apply e.forbid hd diff
  intro a ha
  have z := e.clean diff ha
  unfold own at z
  rw [Below]
  split
  next eq => rw [eq] at z;omega
  have t := Multiset.count_le_card d.1 a.2
  have la := (e.lay a ha).2.2
  have ld := (e.lay d hd).2.2
  by_contra! hn
  have eq : a.2=Multiset.replicate j d.1 := Multiset.eq_replicate.mpr ⟨la,fun _ k =>
    (Multiset.count_eq_card.mp (show a.2.count d.1=a.2.card by omega) _ k).symm⟩
  exact bad ⟨a.1,(Prod.ext rfl eq : a=(a.1,Multiset.replicate j d.1)) ▸ ha⟩

end D7.Pole
end

-- Original module D7.CumulantDerivative
/-!
# Differentiating the highest pole coefficient

After common rows have been removed, rows at h are free of h.
The order-j pole in Y_h of a different root can only come from h^j.
Choose the largest such root s. At all remaining variables equal to
one, differentiate in Y_(s+jh). At h this depends only on incidences.
Among the other roots it reads exactly the one-block term at s.
-/
noncomputable section
namespace D7.Pole
open Trunk Deck

def deriv (h j t : ℕ) := observe (fun v => if v h=-(j:ℤ) then (v t:ℚ) else 0)
def pureRow (j h : ℕ) : Row := Multiset.replicate j h

lemma deriv_term (h j t r : ℕ) (L P : Row) : deriv h j t (term r L P)=
    if expo r L P h=-(j:ℤ) then (expo r L P t:ℚ) else 0 := see _ _

lemma sum_rep (j h : ℕ) : (pureRow j h).sum=j*h := by
  simp [pureRow,Multiset.sum_replicate]

lemma taller {P : Row} (v : valid P) (l : 1<P.card) {i : ℕ} (hi : i∈P) : i<P.sum := by
  obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem hi
  have u : valid T := fun a ha => v a (Multiset.mem_cons_of_mem ha)
  rw [Multiset.card_cons] at l
  have := valid_sum u (Multiset.card_pos.mp (by omega))
  rw [Multiset.sum_cons]
  omega

variable {h j t r s : ℕ} {L : Row} {K : Row → Laurent}

lemma own_deriv (k : Kernel h K) (v : valid L) (z : L.count h=0)
    (l : L.card=j) (big : 2≤j) (hi : h<t) : deriv h j t (K L)=
    sign j*((L.count (t-h):ℚ)-L.count t) := by
  have vanish (P : Row) (hp : valid P) (len : P.card<j) :
      deriv h j t (term h L P)=0 := by
    rw [deriv_term,top_root _ _ hp,z,ite_eq_right (by omega)]
  have u : Blind h L (deriv h j t) := fun P vp _ _ a => vanish P vp (a.trans_eq l)
  have w : valid ({L.sum}:Row) := by
    intro i hx
    rw [Multiset.mem_singleton.mp hx]
    exact valid_sum v (Multiset.card_pos.mp (by omega))
  rw [k.read v (by omega) u,block,vanish _ w (by simp;omega),mul_zero,add_zero,single,
    deriv_term,top_root _ _ v,l,z,Nat.cast_zero,sub_zero,ite_eq_left rfl,expo,shift_count,ite_eq_left hi.le,
    ite_eq_right (Ne.symm hi.ne),sub_zero]
  push_cast
  rfl

lemma absent (k : Kernel r K) (v : valid L) (l : L.card=j) (big : 2≤j) (ne : h≠r)
    (off : L≠pureRow j h) : deriv h j t (K L)=0 := by
  have lt : L.count h<j := by
    have := Multiset.count_le_card h L
    by_contra! b
    exact off (Multiset.eq_replicate.mpr ⟨l,fun _ hq =>
      (Multiset.count_eq_card.mp (show L.count h=L.card by omega) _ hq).symm⟩)
  have vanish (P : Row) : deriv h j t (term r L P)=0 := by
    have := other_root L P ne
    rw [deriv_term,ite_eq_right (by omega)]
  rw [k.read v (by omega) (fun P _ _ _ _ => vanish P),single,block,vanish,vanish,mul_zero,mul_zero,add_zero]

lemma pure_values (k : Kernel r K) (v : valid (pureRow j h)) (len : 2≤j)
    (hp : 0<h) (ne : h≠r) (le : r≤s) (hi : h<s+j*h) :
    deriv h j (s+j*h) (K (pureRow j h))=if r=s then (j:ℚ) else 0 := by
  have l : (pureRow j h).card=j := Multiset.card_replicate ..
  have ht : r<s+j*h := le.trans_lt (Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hp))
  have ht0 : (pureRow j h).count (s+j*h)=0 := by
    rw [pureRow,Multiset.count_replicate,ite_eq_right hi.ne]
  have vanish (P : Row) (a : valid P) (b : P.sum=(pureRow j h).sum)
      (w : 1<P.card) : deriv h j (s+j*h) (term r (pureRow j h) P)=0 := by
    have z : s+j*h∉P.map (r+·) := by
      intro he
      obtain ⟨i,hi',eq⟩ := Multiset.mem_map.mp he
      have c := taller a w hi'
      rw [b,sum_rep] at c
      omega
    rw [deriv_term]
    split
    · rw [expo,Multiset.count_eq_zero.mpr z,ht0,ite_eq_right (Ne.symm ht.ne)]
      simp
    rfl
  have bl : Blind r (pureRow j h) (deriv h j (s+j*h)) := fun P a b w _ => vanish P a b w
  rw [k.read v (by omega) bl,single,vanish _ v rfl (by omega),mul_zero,zero_add,
    block,deriv_term,sum_rep,l]
  have t : expo r (pureRow j h) {j*h} h=-(j:ℤ) := by
    have hh := Nat.mul_le_mul_right h len
    simp [expo,pureRow,ne,show h≠r+j*h by omega]
  rw [ite_eq_left t,expo,ht0,ite_eq_right (Ne.symm ht.ne)]
  by_cases e : r=s
  · subst r; simp
  simp [e,Ne.symm e]

end D7.Pole
end

-- Original module D7.CumulantDetect
/-! # Incidence cancellation and the impossibility of a reduced relation -/
noncomputable section
namespace D7.Pole
open Trunk Deck

def linearPart (j h t : ℕ) (a : Tag) :=
  if h=a.1 then sign j*((a.2.count (t-h):ℚ)-a.2.count t) else 0

lemma linear_count (A : Bag) (j h t : ℕ) :
    sumOn A (linearPart j h t)=sign j*(((incidence A).count (h,t-h):ℚ)-(incidence A).count (h,t)) := by
  have term (r i : ℕ) (c : Row) :
      (c.map (Prod.mk r)).count (h,i)=if h=r then c.count i else 0 := by
    by_cases z : h=r
    · subst r
      rw [ite_eq_left rfl]
      exact Multiset.count_map_eq_count' _ c (fun _ _ e => (Prod.mk.inj e).2) _
    rw [ite_eq_right z,Multiset.count_eq_zero.mpr]
    intro e
    obtain ⟨a,_,e⟩ := Multiset.mem_map.mp e
    exact z (Prod.mk.inj e).1.symm
  induction A using Multiset.induction_on with
  | empty => simp [sumOn,incidence]
  | cons a A ih =>
    rw [sumOn,Multiset.map_cons,Multiset.sum_cons,←sumOn,ih,incidence,incidence,Multiset.cons_bind,
      Multiset.count_add,Multiset.count_add,term,term,linearPart]
    split <;> push_cast <;> ring

variable {j h s : ℕ} {A B : Bag} {K : ℕ → Row → Laurent}

lemma Balance.detect (e : Balance j K A B) (diff : ∀ a∈A+B, A.count a≠B.count a)
    (ph : 0<h)
    (max : ∀ r, (r,pureRow j h)∈A+B → r≤s) (a : Tag) (ha : a∈A+B) :
    deriv h j (s+j*h) (K a.1 a.2)= linearPart j h (s+j*h) a+
      if a=(s,pureRow j h) then (j:ℚ) else 0 := by
  obtain ⟨p,v,l⟩ := e.lay a ha
  have lg := e.len
  have k := e.law a.1 p
  have hi : h<s+j*h := by have := Nat.mul_le_mul_right h lg;omega
  have z := e.clean diff ha
  unfold own at z
  by_cases eq : h=a.1
  · have ne : a≠(s,pureRow j h) := by
      intro he
      rw [←eq,he,pureRow,Multiset.count_replicate_self] at z
      omega
    rw [linearPart,ite_eq_left eq,ite_eq_right ne,add_zero,eq]
    exact own_deriv k v z l lg (by rwa [←eq])
  rw [linearPart,ite_eq_right eq,zero_add]
  by_cases b : a.2=pureRow j h
  · have ha' : (a.1,pureRow j h)∈A+B := by rw [←b]; exact ha
    rw [b,pure_values k (b ▸ v) lg ph eq (max _ ha') hi]
    exact if_congr (by rw [Prod.ext_iff]; simp [b]) rfl rfl
  rw [absent k v l lg eq b,ite_eq_right (fun z => b (congrArg Prod.snd z))]

theorem Balance.reduced (e : Balance j K A B) (diff : ∀ a∈A+B, A.count a≠B.count a)
    {d : Tag} (hd : d∈A+B) : False := by
  have ph := (e.lay d hd).1
  obtain ⟨r,hr⟩ := e.pure diff hd
  let roots := ((A+B).toFinset.image Prod.fst).filter fun u => (u,pureRow j d.1)∈A+B
  have mem (u : ℕ) (hu : (u,pureRow j d.1)∈A+B) : u∈roots :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,Multiset.mem_toFinset.mpr hu,rfl⟩,hu⟩
  let s := roots.max' ⟨r,mem _ hr⟩
  have hs : (s,pureRow j d.1)∈A+B := (Finset.mem_filter.mp (show s∈roots from Finset.max'_mem roots _)).2
  have hi : ∀ u, (u,pureRow j d.1)∈A+B → u≤s :=
    fun u hu => Finset.le_max' _ _ (mem u hu)
  have z := e.probe _ _ (e.detect diff ph hi)
  rw [sum_add,sum_add,sum_at,sum_at,linear_count,linear_count,e.i] at z
  have hp : (j:ℚ)≠0 := Nat.cast_ne_zero.mpr (by have := e.len;omega)
  exact diff _ hs (Nat.cast_injective (R:=ℚ) (mul_right_cancel₀ hp (add_left_cancel z)))

end D7.Pole
end

-- Original module D7.CumulantIndependent
/-! # Independence on the incidence kernel, in all orders at least two -/
noncomputable section
namespace D7.Pole
open Trunk Deck

variable {A B : Bag} {j : ℕ} {K : ℕ → Row → Laurent}

lemma Balance.peel {a : Tag} (e : Balance j K (a ::ₘ A) (a ::ₘ B)) : Balance j K A B := by
  have he := e.eq
  rw [FD.total_cons,FD.total_cons] at he
  have hi := e.i
  rw [←Multiset.singleton_add,←Multiset.singleton_add,incidence_add,incidence_add] at hi
  refine ⟨e.len,e.law,?_,add_left_cancel hi,add_left_cancel he⟩
  intro b hb
  apply e.lay
  rcases Multiset.mem_add.mp hb with h|h
  · exact Multiset.mem_add.mpr (.inl (Multiset.mem_cons_of_mem h))
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem h))

theorem Balance.unique (e : Balance j K A B) : A=B := by
  induction A using Multiset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases c : ∃ a∈A, a∈B
    · obtain ⟨a,ha,hb⟩ := c
      obtain ⟨A',rfl⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨B',rfl⟩ := Multiset.exists_cons_of_mem hb
      exact congrArg (Multiset.cons a) (ih A' (Multiset.lt_cons_self _ _) e.peel)
    have diff (a : Tag) (ha : a∈A+B) : A.count a≠B.count a := by
      intro h
      rcases Multiset.mem_add.mp ha with l|r
      · exact c ⟨a,l,Multiset.count_pos.mp (h ▸ Multiset.count_pos.mpr l)⟩
      exact c ⟨a,Multiset.count_pos.mp (h.symm ▸ Multiset.count_pos.mpr r),r⟩
    have z : A+B=0 := Multiset.eq_zero_of_forall_notMem (fun _ => e.reduced diff)
    obtain ⟨a,b⟩ : A=0 ∧ B=0 := by simpa using z
    exact a.trans b.symm

lemma slice_layer {A : Bag} (h : ∀ a∈A, 0<a.1 ∧ valid a.2) (j : ℕ) : Layer j (slice j A) := by
  intro a ha
  obtain ⟨b,hb,r,le,l⟩ := picked ha
  exact ⟨(h b hb).1.trans_eq r.symm,fun i hi => (h b hb).2 i (Multiset.mem_of_le le hi),l⟩

theorem nonzero (law : Laws K) (h : ∀ a∈A+B, 0<a.1 ∧ valid a.2)
    (data : Good A B) (first : First j A B) :
    FD.delta (slice j A) (slice j B) K≠0 := by
  intro hz
  have l : 2≤j := le_of_not_gt fun b => first.2 (data.low _ b)
  have m : Layer j (slice j A+slice j B) := by
    rw [←Deck.plus]; exact slice_layer h j
  have hi : incidence (slice j A)=incidence (slice j B) := by
    cases j with
    | zero => omega
    | succ n => exact data.all_incidence n
  exact first.2 (Balance.unique ⟨l,law,m,hi,sub_eq_zero.mp hz⟩)

end D7.Pole
end

-- Original module D7.CumulantSymbol
/-! # The top w-coefficient of a selected branch in the exact model -/
noncomputable section
open Polynomial
namespace D7.Symbol
open Pole Trunk

abbrev Poly := Polynomial Laurent
abbrev Dual := Polynomial Poly

def model : Machine.Model Poly where
  u := -X
  y i := C (y i)
  b i := C (b i)
  inv i _ := by rw [←map_mul,yb,map_one]

def Head (p : Poly) (n : ℕ) (x : Laurent) := p.natDegree≤n ∧ p.coeff n=x

variable {p q : Poly} {a u : Laurent} {m n : ℕ}

lemma Head.mul (f : Head p m a) (g : Head q n u) : Head (p*q) (m+n) (a*u) := by
  refine ⟨(natDegree_mul_le).trans (Nat.add_le_add f.1 g.1),?_⟩
  rw [coeff_mul_add_eq_of_natDegree_le f.1 g.1,f.2,g.2]

lemma Head.add (f : Head p n a) (g : Head q n u) : Head (p+q) n (a+u) :=
  ⟨natDegree_add_le _ _ |>.trans (max_le f.1 g.1),by rw [coeff_add,f.2,g.2]⟩

lemma Head.sub (f : Head p n a) (g : Head q n u) : Head (p-q) n (a-u) :=
  ⟨natDegree_sub_le _ _ |>.trans (max_le f.1 g.1),by rw [coeff_sub,f.2,g.2]⟩

lemma Head.next (f : Head p n a) : Head p (n+1) 0 :=
  ⟨Nat.le_succ_of_le f.1,coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le f.1)⟩

lemma Head.scale (f : Head p n a) (v : Laurent) : Head (C v*p) n (v*a) :=
  ⟨(natDegree_C_mul_le _ _).trans f.1,by rw [coeff_C_mul,f.2]⟩

lemma Head.shift (f : Head p n a) : Head (X*p) (n+1) a := by
  simpa [add_comm 1 n] using (Head.mul (p:=X) (m:=1) (a:=1) (by simp [Head]) f)

lemma head_C (x : Laurent) : Head (C x) 0 x := by simp [Head]

lemma head_sum {α : Type} (n : ℕ) {S : Multiset α} {f : α → Poly} {g : α → Laurent}
    (h : ∀ i∈S, Head (f i) n (g i)) : Head (S.map f).sum n (S.map g).sum := by
  induction S using Multiset.induction_on with
  | empty => simp [Head]
  | cons i S ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons]
    exact (h i (Multiset.mem_cons_self ..)).add (ih fun _ k => h _ (Multiset.mem_cons_of_mem k))

def response (h d : ℕ) (L : Row) := Hub.psi model.y
  (X^d*(Machine.root model h*(L.map (Machine.terminal model)).prod))

lemma response_nil (h d : ℕ) (hp : 0<h) : response h d 0=C (b h*y (h+d)) := by
  rw [response,Multiset.map_zero,Multiset.prod_zero,mul_one,Machine.root,
    mul_left_comm,←pow_add,Hub.scalar,Hub.psi,Hub.phi_power _ _ _ (by omega),add_comm d h]
  simp [model]

lemma response_step (h d i : ℕ) (L : Row) :
    response h d (i ::ₘ L)=C (b i)*(response h (d+i+1) L + X*response h (d+i) L) := by
  unfold response
  rw [Multiset.map_cons,Multiset.prod_cons]
  have t : Machine.terminal model i = (X + C X) * (C (C (b i))*X^i) := by
    rw [Machine.terminal,Machine.root,Hub.edgeVar]
    simp [model]
  rw [t,←Hub.scalar (Hub.psi model.y) X,←map_add,←Hub.scalar]
  apply congrArg (Hub.psi model.y)
  rw [pow_succ,pow_add]
  ring

lemma response_head (h : ℕ) (hp : 0<h) (d : ℕ) (L : Row) :
    Head (response h d L) L.card (b h * (L.map b).prod*y (h+L.sum+d)) := by
  induction L using Multiset.induction_on generalizing d with
  | empty =>
    rw [response_nil _ _ hp]
    simpa using head_C (b h*y (h+d))
  | cons i L ih =>
    have e := ((ih (d+i+1)).next.add (ih (d+i)).shift).scale (b i)
    rw [response_step,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,Multiset.card_cons]
    rw [show h+(i+L.sum)+d=h+L.sum+(d+i) by omega,
      show b h*(b i*(L.map b).prod)*y (h+L.sum+(d+i))=
        b i*(0+b h*(L.map b).prod*y (h+L.sum+(d+i))) by ring]
    exact e

def A (h : ℕ) := FD.top (Machine.cut model h)
def D (h : ℕ) := Machine.cumulant model h

lemma cut_head (h : ℕ) (hp : 0<h) (L : Row) : Head (A h L) L.card (block h L) := by
  rw [A,Machine.cut_top,Machine.index,max_eq_left hp,block_eq]
  simpa only [response,pow_zero,one_mul,add_zero] using response_head h hp 0 L

lemma cut_zero (h : ℕ) : A h 0=1 := by
  rw [A,FD.top,FD.empty,Multiset.card_zero,PowerSeries.coeff_zero_eq_constantCoeff,
    Machine.cut_unit model h 0]

end D7.Symbol
end

-- Original module D7.CumulantTransfer
/-! # Nonvanishing at the first possible order in the positive product -/
noncomputable section
open Polynomial
namespace D7.Symbol
open Trunk Pole Deck

def K (h : ℕ) (L : Row) : Laurent := (D h L).coeff L.card

lemma nat_head {p : Poly} {n : ℕ} {a : Laurent} (h : Head p n a) (m : ℕ) :
    Head ((m:Poly)*p) n ((m:Laurent)*a) := by
  simpa using h.scale (m:Laurent)

lemma invert (P Q R : Row → Poly) (head : P 0=1)
    (e : ∀ L, FD.conv P Q L=R L) (L : Row) :
    Q L = R L-((only L).map fun p => P p.1 * Q p.2).sum := by
  have z := e L
  rw [FD.conv,FD.parts,Multiset.map_cons,Multiset.sum_cons,head,one_mul] at z
  exact eq_sub_of_add_eq z

lemma equation (h : ℕ) (L : Row) : FD.conv (A h) (D h) L=(L.card:Poly)*A h L :=
  FD.equation (Machine.cut_reg model h) (Machine.cut_unit model h) L

lemma log_step (h : ℕ) (hp : 0<h) (L : Row) :
    Head (D h L) L.card (K h L) ∧
    K h L=(L.card:Laurent)*block h L-((only L).map fun p => block h p.1*K h p.2).sum := by
  induction L using Multiset.strongInductionOn with
  | _ L ih =>
    have z := invert (A h) (D h) (fun T => (T.card:Poly)*A h T) (cut_zero h) (equation h) L
    have t := head_sum L.card (S:=only L) (f:=fun p => A h p.1*D h p.2)
      (g:=fun p => block h p.1*K h p.2) (fun p a => by
        obtain ⟨b,ne⟩ := Multiset.mem_filter.mp a
        have ht : p.2<L := by
          rw [←Multiset.mem_antidiagonal.mp b]
          exact lt_add_of_pos_left _ (bot_lt_iff_ne_bot.mpr ne)
        rw [←FD.split_size b]
        exact (cut_head h hp _).mul (ih _ ht).1)
    have u := (nat_head (cut_head h hp L) L.card).sub t
    rw [←z] at u
    exact ⟨⟨u.1,rfl⟩,u.2⟩

theorem kernel : Laws K := by
  intro h hp L
  rw [FD.conv,FD.parts,Multiset.map_cons,Multiset.sum_cons,block_nil,one_mul,
    (log_step h hp L).2,nsmul_eq_mul,only,sub_add_cancel]

lemma selection (h : ℕ) (hp : 0<h) (L : Row) : Head (D h L) L.card (K h L) :=
  (log_step h hp L).1

lemma total_head {j : ℕ} {A : Bag} (v : Layer j A) :
    Head (FD.total A D) j (FD.total A K) := by
  apply head_sum
  intro a ha
  obtain ⟨p,_,e⟩ := v a ha
  rw [←e]
  exact selection _ p _

def Allowed (U : Bag) := ∀ a∈U, 0<a.1 ∧ valid a.2

lemma allowed (s : Side) : Allowed (bright s) := Machine.bright_valid s

lemma allowed_add {U V : Bag} (u : Allowed U) (v : Allowed V) : Allowed (U+V) :=
  fun a ha => (Multiset.mem_add.mp ha).elim (u a) (v a)

variable {U V : Bag} {j : ℕ}

lemma trace (u : Allowed U) (v : Allowed V) (j : ℕ) :
    Head (FD.delta (slice j U) (slice j V) D) j (FD.delta (slice j U) (slice j V) K) :=
  (total_head (slice_layer u j)).sub (total_head (slice_layer v j))

theorem first_nonzero (u : Allowed U) (v : Allowed V) (e : Good U V) (f : First j U V) :
    PowerSeries.X^j ∣ Machine.free model U-Machine.free model V ∧
    (PowerSeries.coeff j (Machine.free model U-Machine.free model V)).coeff j≠0 := by
  let _ := Pole.char0
  obtain ⟨a,b⟩ := Machine.free_first model f.1
  refine ⟨a,?_⟩
  have z := (trace u v j).2
  change (FD.delta (slice j U) (slice j V) (Machine.cumulant model)).coeff j=_ at z
  rw [←b,←map_natCast (C : Laurent →+* Poly),coeff_C_mul] at z
  intro bad
  rw [bad,mul_zero] at z
  exact Pole.nonzero kernel (allowed_add u v) e f z.symm

theorem free_injective (u : Allowed U) (v : Allowed V) (e : Good U V)
    (eq : Machine.free model U=Machine.free model V) : U=V := by
  by_contra ne
  obtain ⟨j,f⟩ := first_exists ne
  have r := (first_nonzero u v e f).2
  rw [eq,sub_self,map_zero,coeff_zero] at r
  exact r rfl

end D7.Symbol
end

-- Original module D7.ShiftDetect
/-! # Independence with one fixed extra label, without incidence data -/
noncomputable section
namespace D7.Pole
open Trunk Deck

structure Shifted (j i : ℕ) (K : ℕ → Row → Laurent) (A B : Bag) : Prop where
  len : 2≤j
  law : Laws K
  lay : Layer j (A+B)
  extra : ∀ a∈A+B, i∈a.2
  eq : FD.total A K=FD.total B K

variable {j i : ℕ} {A B : Bag} {K : ℕ → Row → Laurent}

lemma Shifted.blocked (e : Shifted j i K A B) {d : Tag} (hd : d∈A+B)
    (diff : ∀ a∈A+B, A.count a≠B.count a)
    (below : ∀ a∈A+B, Below d a) : False := by
  let q := atom (expo d.1 d.2 d.2)
  have f (S : Bag) (hs : ∀ a∈S, a∈A+B) :
      q (FD.total S K)=(S.count d:ℚ)*sign j := by
    rw [←sum_at,FD.total,map_multiset_sum,Multiset.map_map,sumOn]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro a ha
    exact isolated e.law e.len (e.lay _ hd) (e.lay _ (hs a ha)) (below a (hs a ha))
  have g := congrArg q e.eq
  rw [f A (fun _ ha => Multiset.mem_add.mpr (.inl ha)),
    f B (fun _ hb => Multiset.mem_add.mpr (.inr hb))] at g
  exact diff _ hd (Nat.cast_injective (R:=ℚ) (mul_right_cancel₀
    (sign_ne (by have := e.len;omega)) g))

lemma Shifted.reduced (e : Shifted j i K A B)
    (diff : ∀ a∈A+B, A.count a≠B.count a) {d : Tag} (hd : d∈A+B) : False := by
  obtain ⟨r,hr,top⟩ := Finset.exists_max_image (A+B).toFinset own
    ⟨d,Multiset.mem_toFinset.mpr hd⟩
  have hm := Multiset.mem_toFinset.mp hr
  apply e.blocked hm diff
  intro a ha
  have t := top a (Multiset.mem_toFinset.mpr ha)
  have k := (e.lay _ hm).2.2
  have l := (e.lay _ ha).2.2
  unfold own at t
  rw [Below]
  split
  next eq => rw [eq] at t; exact t
  have le := Multiset.count_le_card r.1 a.2
  by_contra! h
  have g := Multiset.count_eq_card.mp (show a.2.count r.1=a.2.card by omega) _ (e.extra _ ha)
  have y := Multiset.count_pos.mpr (e.extra _ hm)
  rw [←g] at y
  omega

lemma Shifted.peel {a : Tag} (e : Shifted j i K (a ::ₘ A) (a ::ₘ B)) : Shifted j i K A B := by
  have he := e.eq
  rw [FD.total_cons,FD.total_cons] at he
  have r (b : Tag) (hb : b∈A+B) : b∈(a ::ₘ A)+(a ::ₘ B) := by
    rcases Multiset.mem_add.mp hb with h|h
    · exact Multiset.mem_add.mpr (.inl (Multiset.mem_cons_of_mem h))
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem h))
  exact ⟨e.len,e.law,fun b hb => e.lay _ (r b hb),fun b hb => e.extra _ (r b hb),add_left_cancel he⟩
 
theorem Shifted.unique (e : Shifted j i K A B) : A=B := by
  induction A using Multiset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases c : ∃ a∈A, a∈B
    · obtain ⟨a,ha,hb⟩ := c
      obtain ⟨A',rfl⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨B',rfl⟩ := Multiset.exists_cons_of_mem hb
      exact congrArg (Multiset.cons a) (ih A' (Multiset.lt_cons_self _ _) e.peel)
    have diff (a : Tag) (ha : a∈A+B) : A.count a≠B.count a := by
      intro h
      rcases Multiset.mem_add.mp ha with l|r
      · exact c ⟨a,l,Multiset.count_pos.mp (h ▸ Multiset.count_pos.mpr l)⟩
      exact c ⟨a,Multiset.count_pos.mp (h.symm ▸ Multiset.count_pos.mpr r),r⟩
    have z : A+B=0 := Multiset.eq_zero_of_forall_notMem (fun _ => e.reduced diff)
    obtain ⟨a,b⟩ : A=0 ∧ B=0 := by simpa using z
    exact a.trans b.symm


def addLabel (i : ℕ) (a : Tag) : Tag := (a.1,i ::ₘ a.2)

lemma addLabel_injective (i : ℕ) : Function.Injective (addLabel i) := by
  rintro ⟨h,L⟩ ⟨r,P⟩ e
  simpa [addLabel] using e

theorem append_injective (law : Laws K) (hi : 0 < i) (v : Layer j (A+B)) (len : 0<j)
    (e : FD.total A (fun h L => K h (i ::ₘ L))=FD.total B (fun h L => K h (i ::ₘ L))) :
    A=B := by
  apply Multiset.map_injective (addLabel_injective i)
  apply Shifted.unique (i:=i) (j:=j+1) (K:=K)
  refine ⟨by omega,law,?_,?_,?_⟩
  · rw [←Multiset.map_add]
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨x,y,z⟩ := v b hb
    refine ⟨x,?_,by simp [addLabel,z]⟩
    intro k hk
    rcases Multiset.mem_cons.mp hk with rfl|m
    · exact hi
    exact y k m
  · rw [←Multiset.map_add]
    intro a ha
    obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ha
    exact Multiset.mem_cons_self ..
  simpa only [FD.total,Multiset.map_map,Function.comp_def,addLabel] using e

end D7.Pole
end

-- Original module D7.MarkedQuotient
/-! # The marked-block polynomial and its shifts -/
noncomputable section
open Polynomial
namespace D7.Symbol
open Trunk Pole Machine

def unmark (h : ℕ) (c : Row) := openRow model h c * FD.inv1 (Machine.scalar (cut model h c))
def B (h : ℕ) := FD.top (unmark h)
def ask (d : ℕ) (V : Dual) := Hub.psi model.y (X^d*V)
def responseQ (h d : ℕ) (L : Row) := ask d (B h L)
def responseD (h d : ℕ) (L : Row) := ask d (marked model h L)

lemma sum_multiply {T : Type} [CommRing T] {α : Type} (p : T)
    (f : α → T) (S : Multiset α) :
    p*(S.map f).sum=(S.map (fun i => p*f i)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons i S ih => rw [Multiset.map_cons,Multiset.sum_cons,mul_add,ih,
      Multiset.map_cons,Multiset.sum_cons]

lemma unmark_eq (h : ℕ) (c : Row) : Machine.scalar (cut model h c)*unmark h c=openRow model h c := by
  rw [unmark,mul_left_comm,FD.mul_inv (scalar_unit model h c),mul_one]

lemma marked_eq (h : ℕ) (L : Row) : marked model h L=(X+C X)*B h L := by
  have e : attach model h=(fun c => PowerSeries.C (X+C X)*unmark h c) := by
    funext c
    rw [attach,meet,unmark,mul_assoc]
    simp [Hub.edgeVar,model]
  rw [marked,e,FD.top,FD.scalar,PowerSeries.coeff_C_mul]
  rfl

lemma unmark_top (h : ℕ) (hp : 0<h) (L : Row) :
    FD.conv (fun T => C (A h T)) (B h) L=
      root model h*(L.map (terminal model)).prod := by
  apply mul_left_cancel₀ (monic_X_add_C (X:Poly)).ne_zero
  have z := attach_equation model h L
  rw [index,max_eq_left hp,show Hub.edgeVar model.u=X+C X by simp [Hub.edgeVar,model]] at z
  rw [←z,FD.conv,FD.conv,sum_multiply]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro p _
  change (X+C X)*(C (A h p.1)*B h p.2)=C (A h p.1)*marked model h p.2
  rw [marked_eq]
  exact mul_left_comm (X+C (X:Poly)) (C (A h p.1)) (B h p.2)

lemma responseD_eq (h d : ℕ) (L : Row) :
    responseD h d L=responseQ h (d+1) L+X*responseQ h d L := by
  rw [responseD,marked_eq,responseQ,responseQ,ask,ask,ask,←Hub.scalar,←map_add,pow_succ]
  apply congrArg (Hub.psi model.y)
  ring

lemma responseQ_eq (h : ℕ) (hp : 0<h) (d : ℕ) (L : Row) :
    FD.conv (A h) (responseQ h d) L=response h d L := by
  rw [response,←unmark_top h hp,FD.conv,FD.conv,sum_multiply,map_multiset_sum,
    Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro p _
  simp only [Function.comp_apply,responseQ,ask]
  rw [mul_left_comm (X^d),Hub.scalar]

lemma normalized (h : ℕ) (c : Row) :
    Machine.read model.y (unmark h c)=1 := by
  have e := congrArg (Machine.read model.y) (unmark_eq h c)
  rw [Machine.read,linear_pull,←Machine.read] at e
  have t : cut model h c*Machine.read model.y (unmark h c)=cut model h c := e
  have f := congrArg (FD.inv1 (cut model h c) * ·) t
  rw [←mul_assoc,FD.inv_mul (cut_unit model h c),one_mul] at f
  exact f

lemma responseQ_zero (h : ℕ) {L : Row} (hne : L≠0) :
    responseQ h 0 L=0 := by
  have e := FD.top_lift (Hub.psi model.y).toAddMonoidHom (unmark h) L
  change FD.top (fun c => Machine.read model.y (unmark h c)) L=Hub.psi model.y (B h L) at e
  rw [responseQ,ask,pow_zero,one_mul,←e,show (fun c => Machine.read model.y (unmark h c))=
    (fun _ => 1) from funext (normalized h),FD.top]
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨c,rfl⟩ := Multiset.exists_cons_of_mem hi
  rw [FD.step,show FD.diff c (fun _ => (1:PowerSeries Poly)) (i ::ₘ 0)=
      FD.diff c (fun _ => (1:PowerSeries Poly)) 0 from rfl,sub_self,map_zero]

lemma no_mark (h : ℕ) {L : Row} (hne : L≠0) :
    Hub.psi model.y (marked model h L) = responseQ h 1 L := by
  have e := responseD_eq h 0 L
  rw [responseQ_zero h hne,mul_zero,add_zero,responseD,ask,pow_zero,one_mul] at e
  exact e

end D7.Symbol
end

-- Original module D7.MarkedAppend
/-! # Appending a terminal and the Euler logarithmic derivative -/
noncomputable section
open PowerSeries
namespace D7.Symbol
open Trunk Machine

def extra (h i : ℕ) (c : Row) :=
  C (model.b i) * Machine.read model.y (C (Polynomial.X^i)*attach model h c)

lemma extra_reg (h i : ℕ) : FD.Regular (extra h i) :=
  (((attach_reg model h).scale (C (Polynomial.X^i))).transport
    (Hub.psi model.y).toAddMonoidHom).scale (C (model.b i))

lemma extra_top (h i : ℕ) (L : Row) :
    FD.top (extra h i) L=model.b i*responseD h i L := by
  unfold extra Machine.read
  rw [FD.top,FD.scalar,coeff_C_mul]
  change model.b i*FD.top (fun c => FD.lift (Hub.psi model.y).toAddMonoidHom
    (C (Polynomial.X^i)*attach model h c)) L=_
  rw [FD.top_lift,FD.top,FD.scalar,coeff_C_mul]
  rfl

lemma read_scalar (p : PowerSeries Dual) (a : PowerSeries Poly) :
    Machine.read model.y (Machine.scalar a*p)=a*Machine.read model.y p := linear_pull _ _ _

lemma open_cons (h i : ℕ) (c : Row) : openRow model h (i ::ₘ c)=
    openRow model h c+X*C (terminal model i)*openRow model h c := by
  simp only [openRow,FD.chain,Multiset.map_cons,Multiset.prod_cons,FD.linear]
  ring

lemma terminal_change (h i : ℕ) (c : Row) :
    X*C (terminal model i)*openRow model h c=
    Machine.scalar (cut model h c * (X*C (model.b i)))*
      (C (Polynomial.X^i)*attach model h c) := by
  rw [map_mul Machine.scalar,map_mul Machine.scalar,
    show Machine.scalar (X:PowerSeries Poly)=X from PowerSeries.map_X _,
    show Machine.scalar (C (model.b i))=C (Polynomial.C (model.b i)) from PowerSeries.map_C _ _,
    ←mul_assoc,←mul_assoc]
  rw [terminal,root,map_mul C,map_mul C]
  have e := attach_eq model h c
  rw [meet] at e
  linear_combination -(X*C (Polynomial.C (model.b i))*C (Polynomial.X^i))*e

lemma cut_cons (h i : ℕ) (c : Row) :
    cut model h (i ::ₘ c)=cut model h c*FD.join (extra h i) c := by
  rw [cut,open_cons,map_add,terminal_change,read_scalar,FD.join,extra,←cut]
  ring

lemma append (h i : ℕ) (L : Row) :
    D h (i ::ₘ L)=(L.card+1:Poly)*(model.b i*responseD h i L) := by
  have e : (fun c => FD.D (cut model h (i ::ₘ c))-FD.D (cut model h c))=
      (fun c => X*FD.rate (extra h i) c) := by
    funext c
    rw [cut_cons,FD.D_mul (cut_unit model h c) (FD.join_unit (extra h i) c),
      FD.join_D,add_sub_cancel_left]
  rw [D,cumulant,FD.top,FD.extension,e,FD.scalar,Multiset.card_cons,mul_comm X,←pow_one X,
    coeff_mul_X_pow]
  exact (FD.rate_top (extra_reg h i) L).trans (by rw [extra_top])

end D7.Symbol
end

-- Original module D7.MarkedShift
/-! # Exact top coefficients of shifted marked terms -/
noncomputable section
open Polynomial
namespace D7.Symbol
open Trunk Pole Machine Deck

def R (i h : ℕ) (L : Row) : Laurent := (responseQ h i L).coeff L.card

lemma quotient_head (h : ℕ) (hp : 0<h) (d : ℕ) (L : Row) :
    Head (responseQ h d L) L.card (R d h L) := by
  induction L using Multiset.strongInductionOn with
  | _ L ih =>
    have z := invert (A h) (responseQ h d) (response h d) (cut_zero h) (responseQ_eq h hp d) L
    have t := head_sum L.card (S:=only L) (f:=fun p => A h p.1*responseQ h d p.2)
      (g:=fun p => block h p.1*R d h p.2) (fun p a => by
        obtain ⟨b,ne⟩ := Multiset.mem_filter.mp a
        have ht : p.2<L := by
          rw [←Multiset.mem_antidiagonal.mp b]
          exact lt_add_of_pos_left _ (bot_lt_iff_ne_bot.mpr ne)
        rw [←FD.split_size b]
        exact (cut_head h hp _).mul (ih _ ht))
    have u := (response_head h hp d L).sub t
    rw [←z] at u
    exact ⟨u.1,rfl⟩

lemma marked_head (h : ℕ) (hp : 0<h) (d : ℕ) (L : Row) :
    Head (responseD h d L) (L.card+1) (R d h L) := by
  rw [responseD_eq]
  simpa only [zero_add] using
    (quotient_head h hp (d+1) L).next.add (quotient_head h hp d L).shift

lemma zero_head (h : ℕ) (hp : 0<h) {L : Row} (l : L≠0) :
    Head (Hub.psi model.y (marked model h L)) L.card (R 1 h L) := by
  rw [no_mark h l]
  exact quotient_head h hp _ _

lemma append_K (h : ℕ) (hp : 0<h) (i : ℕ) (L : Row) :
    K h (i ::ₘ L)=(L.card+1:Laurent)*(b i*R i h L) := by
  rw [K,append,Multiset.card_cons,show (L.card+1:Poly)=C (L.card+1:Laurent) by simp,
    show model.b i=C (b i) from rfl,coeff_C_mul,coeff_C_mul,(marked_head h hp i L).2]

variable {U V : Bag} {j : ℕ}

lemma shift_sum (u : Layer j U) (i : ℕ) :
    FD.total U (fun h L => K h (i ::ₘ L)) =
      ((j+1:Laurent)*b i)*FD.total U (R i) := by
  rw [←FD.total_scale]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a ha
  obtain ⟨p,_,l⟩ := u _ ha
  change K a.1 (i ::ₘ a.2) = _ * R i a.1 a.2
  rw [append_K _ p,l,mul_assoc]

theorem shifted_ne (u : Layer j U) (v : Layer j V) (ne : U≠V)
    (hj : 0<j) {i : ℕ} (hi : 0 < i) : FD.delta U V (R i)≠0 := by
  intro e
  apply ne
  apply append_injective kernel hi _ hj
  · rw [shift_sum u,shift_sum v,sub_eq_zero.mp e]
  intro a ha
  exact (Multiset.mem_add.mp ha).elim (u a) (v a)

theorem selected_ne (u : Allowed U) (v : Allowed V) (first : First j U V) (hj : 0<j)
    {i : ℕ} (hi : 0 < i) : FD.delta (slice j U) (slice j V) (R i)≠0 :=
  shifted_ne (slice_layer u j) (slice_layer v j) first.2 hj hi

end D7.Symbol
end
