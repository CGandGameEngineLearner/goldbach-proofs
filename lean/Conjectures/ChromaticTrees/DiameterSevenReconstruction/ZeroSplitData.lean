import Mathlib.Algebra.DualNumber
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroIncRecover

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ZeroMarkJet
/-!
# First-order arithmetic for weighted incidences

The ordinary first-order term is split into a contribution depending
only on the zero forest and a marked contribution. The marked part
tracks the change of a factor at a selected zero vertex. All product
identities remain valid at zero constant terms.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K]

def pin : K →+* DualNumber K := TrivSqZeroExt.inlHom _ _
def increment (x : K) : DualNumber K := ⟨1,x⟩

@[simp] lemma pin_fst (a : K) : (pin a).fst = a := rfl
@[simp] lemma pin_snd (a : K) : (pin a).snd = 0 := rfl
@[simp] lemma increment_fst (a : K) : (increment a).fst = 1 := rfl
@[simp] lemma increment_snd (a : K) : (increment a).snd = a := rfl

@[simp] lemma increment_zero : increment (0:K) = 1 := rfl

lemma increment_add (a b : K) : increment (a+b) = increment a * increment b := by
  apply TrivSqZeroExt.ext <;> simp [add_comm]

lemma increment_unit (a : K) : IsUnit (increment a) := by
  apply isUnit_of_dvd_one
  refine ⟨increment (-a),?_⟩
  rw [← increment_add,add_neg_cancel,increment_zero]

lemma increment_eps (a : K) : 1 + eps * pin a = increment a := by
  apply TrivSqZeroExt.ext <;> simp

structure Expansion (δ : K) (x base marked : DualNumber K) : Prop where
  main : x.fst = base.fst
  constant : base.fst = marked.fst
  slope : x.snd = base.snd + δ * marked.snd

variable {δ : K} {x y b c u v : DualNumber K}

lemma fixed_expansion (δ a : K) : Expansion δ (pin a) (pin a) (pin a) :=
  ⟨rfl,rfl,by simp⟩

lemma eps_expansion (δ : K) : Expansion δ eps eps 0 :=
  ⟨rfl,rfl,by simp⟩

lemma shift_expansion (δ a : K) : Expansion δ (increment (δ*a)) 1 (increment a) :=
  ⟨rfl,rfl,by simp⟩

lemma one_expansion (δ : K) : Expansion δ 1 1 1 := ⟨rfl,rfl,by simp⟩

lemma Expansion.add (hx : Expansion δ x b u) (hy : Expansion δ y c v) :
    Expansion δ (x+y) (b+c) (u+v) := by
  constructor
  · simp [hx.main,hy.main]
  · simp [hx.constant,hy.constant]
  · simp [hx.slope,hy.slope]
    ring

lemma Expansion.sub (hx : Expansion δ x b u) (hy : Expansion δ y c v) :
    Expansion δ (x-y) (b-c) (u-v) := by
  constructor
  · simp [hx.main,hy.main]
  · simp [hx.constant,hy.constant]
  · simp [hx.slope,hy.slope]
    ring

lemma Expansion.mul (hx : Expansion δ x b u) (hy : Expansion δ y c v) :
    Expansion δ (x*y) (b*c) (u*v) := by
  constructor
  · simp [hx.main,hy.main]
  · simp [hx.constant,hy.constant]
  · simp only [DualNumber.snd_mul,hx.main,hy.main,hx.constant,hy.constant,hx.slope,hy.slope]
    ring

lemma Expansion.pow (hx : Expansion δ x b u) (n : ℕ) :
    Expansion δ (x^n) (b^n) (u^n) := by
  induction n with
  | zero => simpa using one_expansion δ
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ]
    exact ih.mul hx

lemma Expansion.prod {α : Type} {f g h : α → DualNumber K}
    (hp : ∀ i, Expansion δ (f i) (g i) (h i)) (s : Multiset α) :
    Expansion δ (s.map f).prod (s.map g).prod (s.map h).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using one_expansion δ
  | cons a s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    exact (hp a).mul ih

lemma read_mark {x' b' u' : DualNumber K} (h : Expansion δ x b u)
    (k : Expansion δ x' b' u') (hn : δ ≠ 0) (he : x = x') (hb : b = b') : u = u' := by
  subst x'
  subst b'
  apply TrivSqZeroExt.ext
  · exact h.constant.symm.trans k.constant
  exact mul_left_cancel₀ hn (add_left_cancel (h.slope.symm.trans k.slope))

def jetCore (y z a : K) (s t : Trunk.Side) : DualNumber K :=
  State.scaledCore (n:=2) eps eps (pin y) (pin z) ((1+eps)*pin a) s t

open Polynomial in
/-- First specialize into a polynomial ring, then evaluate on the dual
numbers. No integral-domain property of the latter is needed. -/
lemma jet_core_eq {s t u v : Trunk.Side} (m : Trunk.Match s t u v)
    {y z a : K} (h : y+a=z*(1+a)) : jetCore y z a s t = jetCore y z a u v := by
  have e := m.core (X : Polynomial K) X (C y) (C z) ((1+X)*C a) (by
    have he := congrArg (C : K →+* Polynomial K) h
    simp only [map_add,map_mul,map_one] at he
    linear_combination (1+X)*he)
  have k := congrArg (eval₂RingHom pin eps) e
  rw [State.map_scaledCore _ _ _ _ _ _ (n:=2) s t,
    State.map_scaledCore _ _ _ _ _ _ (n:=2) u v] at k
  simp only [map_mul,map_add,map_one,coe_eval₂RingHom,eval₂_C,eval₂_X] at k
  exact k

end D7.Zero
end

-- Original module D7.ZeroMarkBranch
/-!
# Ordinary and selected contributions of a single branch

After its ordinary type factors are removed, a positive branch marks
only the third state of its parent. A zero child is still summed over
three states, and its third entry is marked by its own terminal row.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K] (y z a : K)

def labelSum (c : Row) := (c.map fun j => z^j).sum

def neighbour (b : Limb) := y^(row b).card * z^label b

def posMark (b : Limb) := if label b=0 then 0 else neighbour y z b

def baseSum (b : Limb) := labelSum z (row b) + posMark y z b

def delta := y⁻¹-1

def selected (p : ℕ) (d : DualNumber K) : DualNumber K := pin (y^p) * d

def childJet (x : DualNumber K) (p : ℕ) (d : DualNumber K) :=
  State.transfer x x (pin y) ((1+x)*pin a) ![1,pin (y^p),selected y p d]

def litJet (d : DualNumber K) : Fin 3 → DualNumber K := ![1,pin y,pin y*d]

def actualLimb (b : Limb) :=
  State.message eps eps (pin y) (pin z) ((1+eps)*pin a) 2 b

lemma terminal_jet (c : Row) :
    State.terminalProd eps (pin z) c = increment (labelSum z c) := by
  induction c using Multiset.induction_on with
  | empty => simp [State.terminalProd,labelSum]
  | cons i c ih =>
    rw [State.terminalProd,Multiset.map_cons,Multiset.prod_cons,← State.terminalProd,
      ih,← map_pow,increment_eps]
    simp [labelSum,increment_add]

lemma select_one (hy : y ≠ 0) (d : K) :
    pin y + eps * pin d = increment d * (pin y * increment (delta y*d)) := by
  apply TrivSqZeroExt.ext
  · simp
  simp only [TrivSqZeroExt.snd_add,DualNumber.snd_mul,pin_fst,pin_snd,increment_snd,
    increment_fst,TrivSqZeroExt.fst_mul,DualNumber.fst_eps,DualNumber.snd_eps,delta]
  field_simp
  ring

lemma selected_terminals (hy : y ≠ 0) (c : Row) :
    State.starProd eps (pin y) (pin z) c =
      increment (labelSum z c) * selected y c.card (increment (delta y*labelSum z c)) := by
  induction c using Multiset.induction_on with
  | empty => simp [State.starProd,labelSum,selected]
  | cons i c ih =>
    rw [State.starProd,Multiset.map_cons,Multiset.prod_cons,← State.starProd,ih,
      ← map_pow,select_one y hy]
    simp only [selected,labelSum,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,
      mul_add,increment_add,pow_succ,map_mul]
    ring

lemma trim_limb (hy : y ≠ 0) {b : Limb} (hb : b ≠ 0) (i : Fin 3) :
    actualLimb y z a b i =
      increment (labelSum z (row b)) *
      State.transfer eps eps (pin y) ((1+eps)*pin a)
        ![1, pin (neighbour y z b), if label b = 0 then
          selected y (row b).card (increment (delta y * labelSum z (row b))) else 0] i := by
  let L := State.lowThree eps eps (pin y) (pin z) ((1+eps)*pin a) b
  let M : Fin 3 → DualNumber K := ![1,pin (neighbour y z b),if label b=0 then
    selected y (row b).card (increment (delta y * labelSum z (row b))) else 0]
  have e : L = fun j => increment (labelSum z (row b)) * M j := by
    obtain ⟨u,v,w⟩ := State.three_below eps eps (pin y) (pin z) ((1+eps)*pin a) b
    funext j
    rcases State.states j with rfl|rfl|rfl
    · simp [L,M,u,terminal_jet]
    · simp [L,M,v,neighbour,terminal_jet,mul_comm]
    · by_cases hl : label b = 0
      · simp [L,M,w,hl,selected_terminals y z hy]
      simp [L,M,w,hl,zero_pow hl]
  unfold L at e
  rw [actualLimb,State.three_limb _ _ _ _ _ hb, e,State.transfer_scale]

lemma lit_transfer (hy : y ≠ 0) (d : K) (i : Fin 3) :
    State.transfer eps eps (pin y) ((1+eps)*pin a) ![1,pin d,0] i =
      increment d * litJet y (increment (delta y*d)) i := by
  rcases State.states i with rfl|rfl|rfl
  · simp [State.transfer,litJet,increment_eps]
  · simp [State.transfer,litJet]
    rw [← increment_eps]
    ring
  · simpa [State.transfer,litJet] using select_one y hy d

lemma dark_limb_jet (hy : y ≠ 0) {b : Limb} (hb : b ≠ 0) (hl : label b = 0) (i : Fin 3) :
    actualLimb y z a b i = increment (baseSum y z b) *
      childJet y a eps (row b).card (increment (delta y * labelSum z (row b))) i := by
  rw [trim_limb y z a hy hb]
  simp [baseSum,posMark,hl,neighbour,childJet]

lemma lit_limb_jet (hy : y ≠ 0) {b : Limb} (hl : label b ≠ 0) (i : Fin 3) :
    actualLimb y z a b i = increment (baseSum y z b) *
      litJet y (increment (delta y*posMark y z b)) i := by
  have hb : b ≠ 0 := by rintro rfl; exact hl (by simp [label])
  rw [trim_limb y z a hy hb,ite_eq_right hl,lit_transfer y a hy]
  simp [baseSum,posMark,hl,increment_add,mul_assoc]

end D7.Zero
end

-- Original module D7.ZeroMarkSide
/-!
# Removing the common ordinary factor from a pair of zero centres

The full profile supplies the slope of the common factor. The other
entries retain the zero rows individually and sum the ordinary
neighbour contributions at their own centre.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K] (y z a : K)

def commonSum (s : Trunk.Side) : K := (s.map (baseSum y z)).sum
def centreSum (s : Trunk.Side) : K := (s.map (posMark y z)).sum

def typeSum (m : Multiset Kind) :=
  (m.map fun p => if p.2=0 then 0 else y^p.1*z^p.2).sum

lemma type_sum_add (m n : Multiset Kind) : typeSum y z (m+n) = typeSum y z m + typeSum y z n := by
  simp [typeSum]

lemma limb_sum (b : Limb) : typeSum y z (State.below 2 b) = baseSum y z b := by
  have e : typeSum y z ((row b).map tipType) = labelSum z (row b) := by
    rw [typeSum,Multiset.map_map,labelSum]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro i hi
    simp [tipType,(row_pos b i hi).ne']
  rw [branch_level,type_sum_add,e]
  by_cases hb : b = 0
  · subst b
    simp [typeSum,baseSum,posMark,label]
  simp [hb,typeSum,childType,tag,baseSum,posMark,neighbour,add_comm]

lemma common_profile {s : Trunk.Side} (hs : leaves s = 0) :
    typeSum y z (State.types (n:=2) s) = commonSum y z s := by
  have e (v : Trunk.Side) :
      typeSum y z (v.map fun b : Limb => State.below 2 b).sum = commonSum y z v := by
    induction v using Multiset.induction_on with
    | empty => simp [typeSum,commonSum]
    | cons b v ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,type_sum_add,limb_sum,ih]
      simp [commonSum]
  change typeSum y z (State.label (n:=2) s ::ₘ (s.map fun b : Limb => State.below 2 b).sum) = _
  rw [side_level s,← Multiset.singleton_add,type_sum_add,e]
  simp [typeSum,centreType,hs]

def sideJet (x : DualNumber K) (r : K) (s : Trunk.Side) (i : Fin 3) :=
  ![1, pin y ^ (posStars s).card,
    pin y ^ (posStars s).card * increment (r * centreSum y z s)] i *
  ((zeroRows s).map fun c => childJet y a x c.card (increment (r * labelSum z c)) i).prod

def normalJet (x : DualNumber K) (r : K) (s t : Trunk.Side) :=
  State.joined x x (pin y) ((1+x)*pin a) (sideJet y z a x r s) (sideJet y z a x r t)

lemma jet_dark_cons (x : DualNumber K) (r : K) {b : Limb} (hb : b ≠ 0) (hl : label b = 0)
    (s : Trunk.Side) (i : Fin 3) :
    sideJet y z a x r (b ::ₘ s) i =
      childJet y a x (row b).card (increment (r * labelSum z (row b))) i * sideJet y z a x r s i := by
  have hr : row b ≠ 0 := by
    intro e
    apply hb
    rw [simple_eq e,hl,Multiset.replicate_zero]
  simp [sideJet,posStars_cons,hl,centreSum,posMark,zeroRows,children,hr]
  ring

lemma jet_lit_cons (x : DualNumber K) (r : K) {b : Limb} (hl : label b ≠ 0)
    (s : Trunk.Side) (i : Fin 3) :
    sideJet y z a x r (b ::ₘ s) i =
      litJet y (increment (r*posMark y z b)) i * sideJet y z a x r s i := by
  have e : zeroRows (b ::ₘ s) = zeroRows s := by
    by_cases h : row b = 0 <;> simp [zeroRows,children,h,hl]
  rcases State.states i with rfl|rfl|rfl <;>
    simp [sideJet,e,posStars_cons,hl,centreSum,mul_add,increment_add,litJet,pow_succ] <;> ring

lemma actual_side (hy : y ≠ 0) {s : Trunk.Side} (hs : leaves s = 0) (i : Fin 3) :
    State.upperThree eps eps (pin y) (pin z) ((1+eps)*pin a) s i =
      increment (commonSum y z s) * sideJet y z a eps (delta y) s i := by
  induction s using Multiset.induction_on with
  | empty =>
    rcases State.states i with rfl|rfl|rfl <;>
      simp [State.upperThree,commonSum,sideJet,posStars,zeroRows,children,centreSum]
  | cons b s ih =>
    have hb : b ≠ 0 := by rintro rfl; simp [leaves] at hs
    have hs' : leaves s = 0 := by simpa [leaves,hb,Ne.symm hb] using hs
    have e : commonSum y z (b ::ₘ s) = baseSum y z b + commonSum y z s := by simp [commonSum]
    rw [State.upper_cons,ih hs',e,increment_add]
    by_cases hl : label b = 0
    · rw [jet_dark_cons y z a _ _ hb hl,← actualLimb,dark_limb_jet y z a hy hb hl]
      ring
    rw [jet_lit_cons y z a _ _ hl,← actualLimb,lit_limb_jet y z a hy hl]
    ring

lemma normal_core (hy : y ≠ 0) {s t : Trunk.Side} (hs : leaves s = 0) (ht : leaves t = 0) :
    jetCore y z a s t =
      increment (commonSum y z s + commonSum y z t) * normalJet y z a eps (delta y) s t := by
  have e (u : Trunk.Side) (hu : leaves u = 0) :
      State.side (n:=2) eps eps (pin y) (pin z) ((1+eps)*pin a) u =
      fun i => increment (commonSum y z u) * sideJet y z a eps (delta y) u i :=
    funext (actual_side y z a hy hu)
  change State.joined eps eps (pin y) ((1+eps)*pin a)
    (State.side (n:=2) eps eps (pin y) (pin z) ((1+eps)*pin a) s)
    (State.side (n:=2) eps eps (pin y) (pin z) ((1+eps)*pin a) t) = _
  rw [e s hs, e t ht, normalJet, State.joined, State.joined,
    increment_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [State.transfer_scale]
  ring

theorem normal_jet_eq {s t u v : Trunk.Side} (m : Trunk.Match s t u v)
    (hs : BarePair s t) (hu : BarePair u v) (hy : y ≠ 0) (h : y+a = z*(1+a)) :
    normalJet y z a eps (delta y) s t = normalJet y z a eps (delta y) u v := by
  have e := congrArg (typeSum y z) m.types
  rw [type_sum_add,type_sum_add,common_profile y z hs.1,common_profile y z hs.2,
    common_profile y z hu.1,common_profile y z hu.2] at e
  have he := jet_core_eq m h
  rw [normal_core y z a hy hs.1 hs.2,normal_core y z a hy hu.1 hu.2,e] at he
  exact (increment_unit _).mul_left_cancel he

end D7.Zero
end

-- Original module D7.ZeroMarkExpansion
/-!
# Marked evaluation from an oriented pair of weighted zero sides

The ordinary perturbation at zero marks is fixed by the two centre
weights and their zero-child weight multisets. It can therefore be
subtracted. The remaining marked evaluation has x = 0 and arbitrary
neighbour marks supplied by the actual side data.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K] (y z a δ : K)

lemma inc_expansion (v : K) :
    Expansion δ (increment (δ*v)) (increment (0*v)) (increment (1*v)) := by
  simpa using shift_expansion δ v

lemma transfer_expansion {A B C : State.Vector3 (DualNumber K)}
    (e : ∀ i, Expansion δ (A i) (B i) (C i)) (i : Fin 3) :
    Expansion δ
      (State.transfer eps eps (pin y) ((1+eps)*pin a) A i)
      (State.transfer eps eps (pin y) ((1+eps)*pin a) B i)
      (State.transfer 0 0 (pin y) ((1+0)*pin a) C i) := by
  have x := eps_expansion δ
  have p := fixed_expansion δ y
  have g := ((one_expansion δ).add x).mul (fixed_expansion δ a)
  rcases State.states i with rfl|rfl|rfl
  · exact ((e 0).add (x.mul (e 1))).add (g.mul (e 2))
  · exact ((p.mul (e 0)).add ((x.mul p).mul (e 1))).add (g.mul (e 2))
  exact ((p.mul (e 0)).add (x.mul (e 1))).sub ((p.add x).mul (e 2))

lemma child_expansion (p : ℕ) (v : K) (i : Fin 3) :
    Expansion δ (childJet y a eps p (increment (δ*v)) i)
      (childJet y a eps p (increment (0*v)) i) (childJet y a 0 p (increment (1*v)) i) := by
  apply transfer_expansion
  intro j
  rcases State.states j with rfl|rfl|rfl
  · exact one_expansion δ
  · exact fixed_expansion δ _
  exact (fixed_expansion δ (y^p)).mul (inc_expansion δ v)

lemma side_expansion (s : Trunk.Side) (i : Fin 3) :
    Expansion δ (sideJet y z a eps δ s i) (sideJet y z a eps 0 s i)
      (sideJet y z a 0 1 s i) := by
  rw [sideJet,sideJet,sideJet]
  apply Expansion.mul
  · have p := (fixed_expansion δ y).pow (posStars s).card
    rcases State.states i with rfl|rfl|rfl
    · exact one_expansion δ
    · exact p
    exact p.mul (inc_expansion δ _)
  apply Expansion.prod
  intro c
  exact child_expansion y a δ c.card (labelSum z c) i

lemma total_expansion (s t : Trunk.Side) :
    Expansion δ (normalJet y z a eps δ s t) (normalJet y z a eps 0 s t)
      (normalJet y z a 0 1 s t) := by
  have k (i : Fin 3) : Expansion δ
      (State.vertex eps (pin y) ((1+eps)*pin a) i)
      (State.vertex eps (pin y) ((1+eps)*pin a) i)
      (State.vertex 0 (pin y) ((1+0)*pin a) i) := by
    rcases State.states i with rfl|rfl|rfl
    · exact fixed_expansion δ y
    · exact eps_expansion δ
    exact ((one_expansion δ).add (eps_expansion δ)).mul (fixed_expansion δ a)
  simp only [normalJet,State.joined,Fin.sum_univ_three]
  apply Expansion.add
  · apply Expansion.add
    · exact (k 0).mul ((side_expansion y z a δ s 0).mul
        (transfer_expansion y a δ (side_expansion y z a δ t) 0))
    · exact (k 1).mul ((side_expansion y z a δ s 1).mul
        (transfer_expansion y a δ (side_expansion y z a δ t) 1))
  exact (k 2).mul ((side_expansion y z a δ s 2).mul
      (transfer_expansion y a δ (side_expansion y z a δ t) 2))

lemma unmarked_side {s u : Trunk.Side} (hd : degree s = degree u) (hm : widths s = widths u) :
    sideJet y z a eps 0 s = sideJet y z a eps 0 u := by
  have h : (posStars s).card = (posStars u).card := by
    rw [active_count, active_count, hm] at hd
    exact add_right_cancel hd
  have e (t : Trunk.Side) (i : Fin 3) :
      ((zeroRows t).map fun c => childJet y a eps c.card (increment (0*labelSum z c)) i).prod =
      ((widths t).map fun p => childJet y a eps p 1 i).prod := by simp [widths]
  funext i
  rw [sideJet,sideJet,e,e,hm,h]
  simp

lemma delta_ne (h : y ≠ 1) : delta y ≠ 0 := by
  rw [delta,sub_ne_zero]
  exact fun e => h (inv_eq_one.mp e)

theorem marks_equal {s t u v : Trunk.Side} (m : Trunk.Match s t u v)
    (hs : BarePair s t) (hu : BarePair u v)
    (hd : degree s = degree u) (he : degree t = degree v)
    (hm : widths s = widths u) (hn : widths t = widths v)
    (hy : y ≠ 0) (hy' : y ≠ 1) (h : y+a = z*(1+a)) :
    normalJet y z a 0 1 s t = normalJet y z a 0 1 u v := by
  have hb : normalJet y z a eps 0 s t = normalJet y z a eps 0 u v := by
    rw [normalJet,normalJet,unmarked_side y z a hd hm,unmarked_side y z a he hn]
  exact read_mark (total_expansion y z a (delta y) s t) (total_expansion y z a (delta y) u v)
    (delta_ne y hy') (normal_jet_eq y z a m hs hu hy h) hb

end D7.Zero
end

-- Original module D7.ZeroMarkShares
/-!
# Conditional shares of zero children

The two conditional factors are 1+aY^p and 1−Y^p. Their marked
coefficients divided by these factors are φ and ψ respectively.
The gap H will separate the centre contribution from individual rows.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K] (y z a : K)

def offFactor (p : ℕ) := 1+a*y^p
def onFactor (p : ℕ) := 1-y^p
def phi (p : ℕ) := a*y^p / offFactor y a p
def psi (p : ℕ) := -y^p / onFactor y p
def gap (p : ℕ) := phi y a p - psi y p

def RegularShares := ∀ p : ℕ, 0 < p → offFactor y a p ≠ 0 ∧ onFactor y p ≠ 0

def rowWeight (f : ℕ → K) (s : Trunk.Side) :=
  ((zeroRows s).map fun c => f c.card * labelSum z c).sum

def offWeight (m : Weights) := (m.map (offFactor y a)).prod
def onWeight (d : ℕ) (m : Weights) := y^d * (m.map (onFactor y)).prod

def plain (s : Trunk.Side) := offWeight y a (widths s)
def chosen (s : Trunk.Side) := onWeight y (degree s) (widths s)

def residualSum (s : Trunk.Side) := centreSum y z s - rowWeight z (gap y a) s

lemma gap_formula (p : ℕ) (hf : offFactor y a p ≠ 0) (hq : onFactor y p ≠ 0) :
    gap y a p = (1+a)*y^p / ((1-y^p)*(1+a*y^p)) := by
  change phi y a p - psi y p = (1+a)*y^p / (onFactor y p * offFactor y a p)
  rw [phi,psi]
  field_simp
  unfold offFactor onFactor
  ring

lemma row_weight_sub (f g : ℕ → K) (s : Trunk.Side) :
    rowWeight z (fun p => f p - g p) s = rowWeight z f s - rowWeight z g s := by
  unfold rowWeight
  simp only [sub_mul,Multiset.sum_map_sub]

lemma split_sum (s : Trunk.Side) :
    centreSum y z s + rowWeight z (psi y) s =
      rowWeight z (phi y a) s + residualSum y z a s := by
  rw [residualSum, show gap y a = fun p => phi y a p - psi y p from rfl,row_weight_sub]
  ring

lemma zero_row_positive {s : Trunk.Side} {c : Row} (h : c ∈ zeroRows s) : 0 < c.card := by
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp h
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp (Multiset.mem_filter.mp hb).1).2

lemma off_share {p : ℕ} (hf : offFactor y a p ≠ 0) (c : K) :
    childJet y a 0 p (increment c) 0 =
      pin (offFactor y a p) * increment (phi y a p*c) := by
  have e : offFactor y a p * phi y a p = a*y^p := by
    rw [phi,mul_div_cancel₀ _ hf]
  apply TrivSqZeroExt.ext
  · simp [childJet, State.transfer,selected,offFactor]
  simp [childJet,State.transfer,selected,← mul_assoc,e]

lemma on_share {p : ℕ} (hq : onFactor y p ≠ 0) (c : K) :
    childJet y a 0 p (increment c) 2 =
      pin y * pin (onFactor y p) * increment (psi y p*c) := by
  have e : onFactor y p * psi y p = -y^p := by
    rw [psi,mul_div_cancel₀ _ hq]
  apply TrivSqZeroExt.ext
  · simp [childJet,State.transfer,selected,onFactor]
    ring
  simp [childJet,State.transfer,selected,mul_assoc]
  linear_combination -y*c*e

lemma share_product (m : Multiset Row) (f g : Row → K) :
    (m.map fun c => pin (f c) * increment (g c)).prod =
      pin (m.map f).prod * increment (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons c m ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.map_cons,Multiset.prod_cons,
        map_mul,Multiset.map_cons,Multiset.sum_cons,increment_add]
    ring

lemma off_side (h : RegularShares y a) (s : Trunk.Side) :
    sideJet y z a 0 1 s 0 = pin (plain y a s) * increment (rowWeight z (phi y a) s) := by
  have e : (zeroRows s).map (fun c => childJet y a 0 c.card (increment (1*labelSum z c)) 0) =
      (zeroRows s).map fun c => pin (offFactor y a c.card) * increment (phi y a c.card * labelSum z c) := by
    apply Multiset.map_congr rfl
    intro c hc
    rw [one_mul,off_share y a (h _ (zero_row_positive hc)).1]
  rw [sideJet,e,share_product]
  simp [plain,offWeight,widths,rowWeight]

lemma on_side (h : RegularShares y a) (s : Trunk.Side) :
    sideJet y z a 0 1 s 2 = pin (chosen y s) *
      increment (rowWeight z (phi y a) s + residualSum y z a s) := by
  have e : (zeroRows s).map (fun c => childJet y a 0 c.card (increment (1*labelSum z c)) 2) =
      (zeroRows s).map fun c =>
        pin (y * onFactor y c.card) * increment (psi y c.card * labelSum z c) := by
    apply Multiset.map_congr rfl
    intro c hc
    rw [one_mul,on_share y a (h _ (zero_row_positive hc)).2,map_mul]
  rw [sideJet,e,share_product,← split_sum y z a s,increment_add]
  have k : ((zeroRows s).map fun c => y * onFactor y c.card).prod =
      y^(widths s).card * ((widths s).map (onFactor y)).prod := by
    simp [Multiset.prod_map_mul,widths,Multiset.map_const']
  rw [k,chosen,onWeight,active_count,pow_add]
  simp [rowWeight]
  ring

end D7.Zero
end

-- Original module D7.ZeroMarkWeight
/-!
# The first incidence identity with the actual centre weights

The weights Wₐ and Wᵦ include the configuration selecting both
centres. Their difference cancels that configuration. Conditional
on the centre, a child contributes either φ or ψ; hence its weight is
the total times φ minus the corresponding centre weight times H.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K] (y z a : K)

def totalW (s t : Trunk.Side) :=
  plain y a s * plain y a t +
    a * (chosen y s * plain y a t + plain y a s * chosen y t - chosen y s * chosen y t)

def centreW (s t : Trunk.Side) := a * chosen y s * (plain y a t - chosen y t)

def childW (s t : Trunk.Side) (p : ℕ) :=
  totalW y a s t * phi y a p - centreW y a s t * gap y a p

def incidenceSum (s t : Trunk.Side) :=
  centreW y a s t * centreSum y z s + centreW y a t s * centreSum y z t +
    rowWeight z (childW y a s t) s + rowWeight z (childW y a t s) t

def compressed (s t : Trunk.Side) :=
  totalW y a s t * (rowWeight z (phi y a) s + rowWeight z (phi y a) t) +
    centreW y a s t * residualSum y z a s + centreW y a t s * residualSum y z a t

lemma totalW_swap (s t : Trunk.Side) : totalW y a s t = totalW y a t s := by
  unfold totalW
  ring

theorem centre_difference (s t : Trunk.Side) :
    centreW y a s t - centreW y a t s =
      a * (chosen y s * plain y a t - chosen y t * plain y a s) := by
  unfold centreW
  ring

lemma conditional_child (s t : Trunk.Side) (p : ℕ) :
    childW y a s t p =
      (totalW y a s t - centreW y a s t) * phi y a p + centreW y a s t * psi y p := by
  rw [childW,gap]
  ring

lemma row_weight_scale (r : K) (f : ℕ → K) (s : Trunk.Side) :
    rowWeight z (fun p => r*f p) s = r*rowWeight z f s := by
  rw [rowWeight,rowWeight]
  simp only [mul_assoc,Multiset.sum_map_mul_left]

lemma compress_eq (s t : Trunk.Side) : incidenceSum y z a s t = compressed y z a s t := by
  have e (s t : Trunk.Side) : rowWeight z (childW y a s t) s =
      totalW y a s t * rowWeight z (phi y a) s - centreW y a s t * rowWeight z (gap y a) s := by
    unfold childW
    rw [row_weight_sub,row_weight_scale,row_weight_scale]
  rw [incidenceSum,e,e,totalW_swap y a t s,compressed,residualSum,residualSum]
  ring

lemma incidence_slope (h : RegularShares y a) (s t : Trunk.Side) :
    (normalJet y z a 0 1 s t).snd = y * compressed y z a s t := by
  have e : normalJet y z a 0 1 s t =
      pin y * (sideJet y z a 0 1 s 0 * sideJet y z a 0 1 t 0 +
      pin a * (sideJet y z a 0 1 s 2 * sideJet y z a 0 1 t 0 +
        sideJet y z a 0 1 s 0 * sideJet y z a 0 1 t 2 -
        sideJet y z a 0 1 s 2 * sideJet y z a 0 1 t 2)) := by
    simp [normalJet,State.joined,State.vertex,State.transfer,Fin.sum_univ_three]
    ring
  rw [e,off_side y z a h s,off_side y z a h t,on_side y z a h s,on_side y z a h t]
  simp only [DualNumber.snd_mul,TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_add,
    TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_sub,TrivSqZeroExt.fst_sub,pin_fst,
    pin_snd,increment_fst,increment_snd,compressed,totalW,centreW]
  ring

variable {s t u v : Trunk.Side}

structure Aligned (s t u v : Trunk.Side) : Prop where
  left : BarePair s t
  right : BarePair u v
  headA : degree s = degree u
  headB : degree t = degree v
  sizesA : widths s = widths u
  sizesB : widths t = widths v

theorem first_variation (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (hy : y ≠ 0) (hy' : y ≠ 1) (h : y+a=z*(1+a)) (reg : RegularShares y a) :
    incidenceSum y z a s t = incidenceSum y z a u v := by
  have k := congrArg TrivSqZeroExt.snd
    (marks_equal y z a m e.left e.right e.headA e.headB e.sizesA e.sizesB hy hy' h)
  rw [incidence_slope y z a reg,incidence_slope y z a reg] at k
  rw [compress_eq,compress_eq]
  exact mul_left_cancel₀ hy k

lemma weights_align (e : Aligned s t u v) :
    totalW y a s t = totalW y a u v ∧ centreW y a s t = centreW y a u v ∧
    centreW y a t s = centreW y a v u := by
  simp [totalW,centreW,plain,chosen,e.headA,e.headB,e.sizesA,e.sizesB]

theorem residual_eq_of_total (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (hy : y ≠ 0) (hy' : y ≠ 1) (h : y+a=z*(1+a)) (reg : RegularShares y a)
    (centres : centreSum y z s + centreSum y z t = centreSum y z u + centreSum y z v)
    (rows : ∀ f : ℕ → K, rowWeight z f s + rowWeight z f t = rowWeight z f u + rowWeight z f v)
    (ne : centreW y a s t ≠ centreW y a t s) :
    residualSum y z a s = residualSum y z a u ∧ residualSum y z a t = residualSum y z a v := by
  have k := first_variation y z a m e hy hy' h reg
  obtain ⟨d,b,c⟩ := weights_align y a e
  rw [compress_eq,compress_eq,compressed,compressed,← d,← b,← c,← rows] at k
  have sum : residualSum y z a s + residualSum y z a t =
      residualSum y z a u + residualSum y z a v := by
    unfold residualSum
    linear_combination centres - rows (gap y a)
  have l : residualSum y z a s = residualSum y z a u := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination k - centreW y a t s * sum
  rw [l] at sum
  exact ⟨l,add_left_cancel sum⟩

end D7.Zero
end

-- Original module D7.ZeroSplitField
/-!
# Rational functions for separating the side aggregates

Use an independent variable Y over any coefficient field containing z.
For a = (Y−z)/(z−1), the numerator and denominator used for Hₚ have
degrees p+1 and 2p+1. Their low terms start at orders p and zero.
This permits a direct proof of independence without roots of unity.
-/

noncomputable section
open Polynomial
namespace D7.Zero

abbrev RatY (F : Type) [Field F] := FractionRing (Polynomial F)

variable {F : Type} [Field F]

def embedY (F : Type) [Field F] : Polynomial F →+* RatY F := algebraMap _ _
def varY (F : Type) [Field F] : RatY F := embedY F X
def constY (z : F) : RatY F := embedY F (C z)
def tiltPoly (z : F) : Polynomial F := (X-C z)*C (z-1)⁻¹
def tilt (z : F) : RatY F := embedY F (tiltPoly z)

lemma embedY_inj (F : Type) [Field F] : Function.Injective (embedY F) :=
  IsFractionRing.injective _ _

lemma embedY_ne {p : Polynomial F} (hp : p ≠ 0) : embedY F p ≠ 0 := by
  rw [← map_zero (embedY F)]
  exact (embedY_inj F).ne hp

lemma varY_ne (F : Type) [Field F] : varY F ≠ 0 := embedY_ne X_ne_zero

lemma varY_ne_one (F : Type) [Field F] : varY F ≠ 1 := by
  rw [varY,← map_one (embedY F)]
  apply (embedY_inj F).ne
  intro h
  simpa using congrArg natDegree h

variable {z : F}

lemma tilt_condition (hz : z ≠ 1) :
    varY F + tilt z = constY z * (1+tilt z) := by
  have e : (C z - 1) * tiltPoly z = X-C z := by
    rw [tiltPoly,mul_left_comm,← map_one (C : F →+* Polynomial F),
      ← map_sub,← map_mul,mul_inv_cancel₀ (sub_ne_zero.mpr hz),map_one,mul_one]
  rw [varY,tilt,constY,← map_add,← map_one (embedY F),← map_add,← map_mul]
  apply congrArg (embedY F)
  linear_combination -e

lemma tilt_degree (hz : z ≠ 1) : (tiltPoly z).natDegree = 1 := by
  rw [tiltPoly,natDegree_mul_C (inv_ne_zero (sub_ne_zero.mpr hz)),natDegree_X_sub_C]

lemma tilt_ne (hz : z ≠ 1) : tiltPoly z ≠ 0 := by
  intro h
  have e := tilt_degree hz
  rw [h,natDegree_zero] at e
  contradiction

lemma tilt_constant (hz : z ≠ 1) : 1 + eval 0 (tiltPoly z) ≠ 0 := by
  simp only [tiltPoly,eval_mul,eval_sub,eval_X,eval_C,zero_sub]
  have h : z-1 ≠ 0 := sub_ne_zero.mpr hz
  have e : 1 + -z * (z-1)⁻¹ = -(z-1)⁻¹ := by
    field_simp
    ring
  rw [e]
  exact neg_ne_zero.mpr (inv_ne_zero h)

def offPoly (z : F) (p : ℕ) : Polynomial F := 1 + tiltPoly z * X^p
def onPoly (F : Type) [Field F] (p : ℕ) : Polynomial F := 1-X^p
def gapDen (z : F) (p : ℕ) := onPoly F p * offPoly z p
def gapNum (z : F) (p : ℕ) := (1+tiltPoly z)*X^p

lemma off_const (z : F) {p : ℕ} (hp : 0 < p) : eval 0 (offPoly z p) = 1 := by
  simp [offPoly,eval_mul,eval_pow,zero_pow hp.ne']

lemma on_const (F : Type) [Field F] {p : ℕ} (hp : 0 < p) :
    eval 0 (onPoly F p) = 1 := by
  simp [onPoly,eval_pow,zero_pow hp.ne']

lemma off_ne (z : F) {p : ℕ} (hp : 0 < p) : offPoly z p ≠ 0 := by
  intro h
  have e := off_const z hp
  rw [h,eval_zero] at e
  exact zero_ne_one e

lemma on_ne (F : Type) [Field F] {p : ℕ} (hp : 0 < p) : onPoly F p ≠ 0 := by
  intro h
  have e := on_const F hp
  rw [h,eval_zero] at e
  exact zero_ne_one e

lemma den_const (z : F) {p : ℕ} (hp : 0 < p) : eval 0 (gapDen z p) = 1 := by
  rw [gapDen, eval_mul,off_const z hp,on_const F hp,one_mul]

lemma den_ne (z : F) {p : ℕ} (hp : 0 < p) : gapDen z p ≠ 0 :=
  mul_ne_zero (on_ne F hp) (off_ne z hp)

lemma off_deg (hz : z ≠ 1) (p : ℕ) : (offPoly z p).natDegree = 1+p := by
  have e : (tiltPoly z * X^p).natDegree = 1+p := by
    rw [natDegree_mul (tilt_ne hz) (pow_ne_zero _ X_ne_zero),tilt_degree hz,natDegree_X_pow]
  rw [offPoly,natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_one,e]; omega),e]

lemma on_deg {p : ℕ} (hp : 0 < p) : (onPoly F p).natDegree = p := by
  rw [onPoly,natDegree_sub_eq_right_of_natDegree_lt
    (by rw [natDegree_one,natDegree_X_pow]; exact hp),natDegree_X_pow]

lemma den_deg (hz : z ≠ 1) {p : ℕ} (hp : 0 < p) :
    (gapDen z p).natDegree = p+(1+p) := by
  rw [gapDen,natDegree_mul (on_ne F hp) (off_ne z hp),on_deg hp,off_deg hz]

lemma off_embed (z : F) (p : ℕ) : offFactor (varY F) (tilt z) p = embedY F (offPoly z p) := by
  simp only [offFactor,varY,tilt,offPoly,map_add,map_one,map_mul,map_pow]

lemma on_embed (F : Type) [Field F] (p : ℕ) : onFactor (varY F) p = embedY F (onPoly F p) := by
  simp only [onFactor,varY,onPoly,map_sub,map_one,map_pow]

lemma formal_shares (z : F) : RegularShares (varY F) (tilt z) := by
  intro p hp
  rw [off_embed,on_embed]
  exact ⟨embedY_ne (off_ne z hp),embedY_ne (on_ne F hp)⟩

lemma gap_quotient (z : F) {p : ℕ} (hp : 0 < p) :
    gap (varY F) (tilt z) p = embedY F (gapNum z p) / embedY F (gapDen z p) := by
  obtain ⟨a,b⟩ := formal_shares z p hp
  rw [gap_formula _ _ p a b]
  simp only [gapNum,gapDen,onPoly,offPoly,varY,tilt,map_add,map_one,map_mul,map_pow,map_sub]

end D7.Zero
end

-- Original module D7.ZeroSplitUnique
/-!
# Uniqueness for Hₚ against polynomial terms

Clearing denominators gives one equation in F[Y]. Its right side
has degree strictly less than the common denominator. Its coefficient
at the first changing index is a nonzero common scalar times that
change. The argument includes p = 1.
-/

noncomputable section
open Polynomial
namespace D7.Zero

variable {F : Type} [Field F] (z : F) (S : Finset ℕ) (c : ℕ → F)

def gapBase := ∏ p ∈ S, gapDen z p

def gapTerm (p : ℕ) : Polynomial F :=
  (C (c p) * (1+tiltPoly z) * gapBase z (S.erase p)) * X^p

def gapSum := ∑ p ∈ S, gapTerm z S c p

variable {S z}

lemma gap_base_ne (z : F) (pos : ∀ p ∈ S, 0 < p) : gapBase z S ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p hp => den_ne z (pos p hp))

lemma gap_base_const (z : F) (pos : ∀ p ∈ S, 0 < p) : eval 0 (gapBase z S) = 1 := by
  rw [gapBase,eval_prod]
  exact Finset.prod_eq_one fun p hp => den_const z (pos p hp)

lemma gap_step (z : F) {p : ℕ} (hp : p ∈ S) :
    gapBase z (S.erase p) * gapDen z p = gapBase z S := Finset.prod_erase_mul _ _ hp

lemma gap_clear (z : F) (pos : ∀ p ∈ S, 0 < p) {p : ℕ} (hp : p ∈ S) :
    gap (varY F) (tilt z) p * constY (c p) * embedY F (gapBase z S) =
    embedY F (gapTerm z S c p) := by
  rw [gap_quotient z (pos p hp),constY,← gap_step z hp,map_mul (embedY F) _ (gapDen z p)]
  have h : embedY F (gapDen z p) ≠ 0 := embedY_ne (den_ne z (pos p hp))
  rw [gapTerm,gapNum]
  simp only [map_mul]
  field_simp

lemma gap_clear_sum (z : F) (pos : ∀ p ∈ S, 0 < p) {f : Polynomial F}
    (h : embedY F f = ∑ p ∈ S, gap (varY F) (tilt z) p * constY (c p)) :
    f * gapBase z S = gapSum z S c := by
  apply embedY_inj F
  rw [map_mul,h,Finset.sum_mul,gapSum,map_sum]
  exact Finset.sum_congr rfl (fun _ hp => gap_clear c z pos hp)

lemma gap_degree_step (hz : z ≠ 1) (pos : ∀ p ∈ S, 0 < p) {p : ℕ} (hp : p ∈ S) :
    (gapBase z S).natDegree = (gapBase z (S.erase p)).natDegree + (p+(1+p)) := by
  have h : ∀ j ∈ S.erase p, 0 < j := fun j hj => pos j (Finset.mem_erase.mp hj).2
  rw [← gap_step z hp,natDegree_mul (gap_base_ne z h) (den_ne z (pos p hp)),den_deg hz (pos p hp)]

lemma gap_degree (hz : z ≠ 1) (pos : ∀ p ∈ S, 0 < p) {p : ℕ} (hp : p ∈ S) :
    (gapTerm z S c p).natDegree < (gapBase z S).natDegree := by
  rw [gapTerm,gap_degree_step hz pos hp]
  have a := natDegree_add_le (1 : Polynomial F) (tiltPoly z)
  rw [natDegree_one,tilt_degree hz] at a
  have b := natDegree_C_mul_le (c p) (1+tiltPoly z)
  have d := natDegree_mul_le (p:=C (c p)*(1+tiltPoly z)) (q:=gapBase z (S.erase p))
  apply lt_of_le_of_lt natDegree_mul_le
  rw [natDegree_X_pow]
  have := pos p hp
  omega

lemma gap_polynomial_zero (hz : z ≠ 1) (pos : ∀ p ∈ S, 0 < p) {f : Polynomial F}
    (h : f * gapBase z S = gapSum z S c) : f = 0 := by
  by_cases hs : S.Nonempty
  · obtain ⟨p,hp⟩ := hs
    have deg := gap_degree c hz pos hp
    have d : (gapSum z S c).natDegree ≤ (gapBase z S).natDegree-1 :=
      natDegree_sum_le_of_forall_le _ _ fun i hi => by have := gap_degree c hz pos hi; omega
    by_contra ne
    rw [← h,natDegree_mul ne (gap_base_ne z pos)] at d
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp hs,gapBase,gapSum,Finset.prod_empty,Finset.sum_empty,
    mul_one] at h
  exact h

lemma gap_low (z : F) (pos : ∀ p ∈ S, 0 < p) {p : ℕ} :
    (gapTerm z S c p).coeff p = c p * (1 + eval 0 (tiltPoly z)) := by
  rw [gapTerm, coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,
    eval_mul,eval_mul,eval_C,eval_add,eval_one,
    gap_base_const z (fun j hj => pos j (Finset.mem_erase.mp hj).2),mul_one]

lemma gap_coefficients_zero (hz : z ≠ 1) (pos : ∀ p ∈ S, 0 < p)
    (h : gapSum z S c = 0) : ∀ p ∈ S, c p = 0 := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp
    have he := congrArg (fun f : Polynomial F => f.coeff p) h
    simp only [gapSum,finsetSum_coeff,coeff_zero] at he
    rw [Finset.sum_eq_single_of_mem p hp, gap_low c z pos] at he
    · exact (mul_eq_zero.mp he).resolve_right (tilt_constant hz)
    intro j hj ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [gapTerm,ih j lt hj,map_zero,zero_mul,zero_mul,zero_mul,coeff_zero]
    rw [gapTerm,coeff_mul_X_pow',ite_eq_right (not_le.mpr gt)]

/-- No nonzero polynomial lies in the span of the gaps, and the
coefficients of a vanishing linear combination vanish individually. -/
theorem gap_unique (hz : z ≠ 1) (pos : ∀ p ∈ S, 0 < p) {f : Polynomial F}
    (h : embedY F f = ∑ p ∈ S, gap (varY F) (tilt z) p * constY (c p)) :
    f = 0 ∧ ∀ p ∈ S, c p = 0 := by
  have he := gap_clear_sum c z pos h
  have hf := gap_polynomial_zero c hz pos he
  rw [hf,zero_mul] at he
  exact ⟨hf,gap_coefficients_zero c hz pos he.symm⟩

end D7.Zero
end

-- Original module D7.ZeroSplitWeights
/-!
# When do the centre weights coincide?

After a = (Y−z)/(z−1) the comparison can be made in F[Y].
Constant terms determine the head exponent. At a least remaining
weight p the coefficient of Y^p sees its exact multiplicity, with
multiplier 1+a(0), which never vanishes. Cancelling one occurrence
at a time covers repeated weights.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {F : Type} [Field F] {z : F}

def columnProduct (A : Polynomial F) (M : Weights) :=
  (M.map fun j => 1+A*X^j).prod

lemma column_cons (A : Polynomial F) (p : ℕ) (M : Weights) :
    columnProduct A (p ::ₘ M) = (1+A*X^p) * columnProduct A M := by
  simp [columnProduct]

lemma column_unit (A : Polynomial F) {M : Weights} (hm : Positive M) :
    eval 0 (columnProduct A M) = 1 := by
  induction M using Multiset.induction_on with
  | empty => simp [columnProduct]
  | cons p M ih =>
    have hp := hm p (Multiset.mem_cons_self _ _)
    have hs : Positive M := fun i hi => hm i (Multiset.mem_cons_of_mem hi)
    rw [column_cons,eval_mul,ih hs]
    simp [eval_mul,eval_pow,zero_pow hp.ne']

lemma column_coeff (A B : Polynomial F) {p : ℕ} (hp : 0 < p) (hB : eval 0 B=1)
    {M : Weights} (hm : ∀ j ∈ M, p ≤ j) :
    (columnProduct A M * B).coeff p = B.coeff p + M.count p * eval 0 A := by
  induction M using Multiset.induction_on with
  | empty => simp [columnProduct]
  | cons j M ih =>
    have hj := hm j (Multiset.mem_cons_self _ _)
    have hs : ∀ i ∈ M, p ≤ i := fun i hi => hm i (Multiset.mem_cons_of_mem hi)
    have hv : eval 0 (columnProduct A M) = 1 := column_unit A fun i hi => hp.trans_le (hs i hi)
    rw [column_cons, mul_assoc, add_mul, one_mul, coeff_add,ih hs,
      mul_right_comm A (X^j),coeff_mul_X_pow',Multiset.count_cons]
    by_cases eq : p=j
    · subst j
      rw [ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,eval_mul,eval_mul,hv,hB]
      simp
      ring
    rw [ite_eq_right (by omega : ¬j≤p),ite_eq_right eq]
    simp

lemma cross_low (A B : Polynomial F) {p : ℕ} (hp : 0 < p)
    {M N : Weights} (hm : ∀ j ∈ M, p ≤ j) (hn : ∀ j ∈ N, p ≤ j) :
    (columnProduct A M * columnProduct B N).coeff p =
      N.count p * eval 0 B + M.count p * eval 0 A := by
  rw [column_coeff A _ hp (column_unit B (fun i hi => hp.trans_le (hn i hi))) hm]
  have e := column_coeff B 1 hp eval_one hn
  rw [mul_one,coeff_one,ite_eq_right hp.ne',zero_add] at e
  rw [e]

lemma column_count [CharZero F] (hz : z ≠ 1) {p : ℕ} (hp : 0 < p)
    {M N : Weights} (hm : ∀ j ∈ M, p ≤ j) (hn : ∀ j ∈ N, p ≤ j)
    (h : columnProduct (-1) M * columnProduct (tiltPoly z) N =
      columnProduct (-1) N * columnProduct (tiltPoly z) M) : M.count p = N.count p := by
  have e := congrArg (fun f : Polynomial F => f.coeff p) h
  rw [cross_low _ _ hp hm hn, cross_low _ _ hp hn hm,eval_neg,eval_one] at e
  apply Nat.cast_injective (R:=F)
  apply mul_right_cancel₀ (tilt_constant hz)
  linear_combination -e

lemma column_cancel {p : ℕ} (hp : 0 < p) {M N : Weights}
    (h : columnProduct (-1) (p ::ₘ M) * columnProduct (tiltPoly z) (p ::ₘ N) =
      columnProduct (-1) (p ::ₘ N) * columnProduct (tiltPoly z) (p ::ₘ M)) :
    columnProduct (-1) M * columnProduct (tiltPoly z) N =
      columnProduct (-1) N * columnProduct (tiltPoly z) M := by
  have ne : (1 + (-1 : Polynomial F)*X^p) ≠ 0 := by
    simpa only [onPoly,neg_one_mul,← sub_eq_add_neg] using (on_ne F hp)
  rw [column_cons,column_cons,column_cons,column_cons] at h
  apply mul_left_cancel₀ (mul_ne_zero ne (off_ne z hp))
  rw [offPoly]
  linear_combination h

lemma column_recover [CharZero F] (hz : z ≠ 1) {M N : Weights} (hm : Positive M)
    (hn : Positive N) (h : columnProduct (-1) M * columnProduct (tiltPoly z) N =
      columnProduct (-1) N * columnProduct (tiltPoly z) M) : M = N := by
  suffices k : ∀ d, ∀ U V : Weights, U.card + V.card ≤ d → Positive U → Positive V →
      columnProduct (-1) U * columnProduct (tiltPoly z) V =
        columnProduct (-1) V * columnProduct (tiltPoly z) U → U=V from
    k _ _ _ le_rfl hm hn h
  intro d
  induction d with
  | zero =>
    intro U V hc _ _ _
    rw [Multiset.card_eq_zero.mp (show U.card=0 by omega),
      Multiset.card_eq_zero.mp (show V.card=0 by omega)]
  | succ d ih =>
    intro U V hc hu hv eq
    by_cases he : U+V=0
    · have e := congrArg Multiset.card he
      rw [Multiset.card_add,Multiset.card_zero,Nat.add_eq_zero_iff] at e
      rw [Multiset.card_eq_zero.mp e.1,Multiset.card_eq_zero.mp e.2]
    obtain ⟨p,hp,least⟩ := Multiset.exists_min_image id he
    have hpos : 0 < p := (Multiset.mem_add.mp hp).elim (hu p) (hv p)
    have same := column_count hz hpos
      (fun j hj => least j (Multiset.mem_add.mpr (.inl hj)))
      (fun j hj => least j (Multiset.mem_add.mpr (.inr hj))) eq
    have h₁ : p ∈ U := (Multiset.mem_add.mp hp).elim id fun h₂ =>
      Multiset.count_pos.mp (same.symm ▸ Multiset.count_pos.mpr h₂)
    have h₂ : p ∈ V := Multiset.count_pos.mp (same ▸ Multiset.count_pos.mpr h₁)
    obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem h₁
    obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem h₂
    rw [Multiset.card_cons,Multiset.card_cons] at hc
    exact (Multiset.cons_inj_right _).mpr (ih U V (by omega)
      (fun j hj => hu _ (Multiset.mem_cons_of_mem hj))
      (fun j hj => hv _ (Multiset.mem_cons_of_mem hj)) (column_cancel hpos eq))

lemma initial_power {m n : ℕ} {A B : Polynomial F} (ha : eval 0 A = 1) (hb : eval 0 B = 1)
    (h : X^m * A = X^n * B) : m=n ∧ A=B := by
  have l : n ≤ m := State.exact_order (by rw [ha]; exact one_ne_zero) h
  have r : m ≤ n := State.exact_order (by rw [hb]; exact one_ne_zero) h.symm
  have e := le_antisymm r l
  subst n
  exact ⟨rfl,mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h⟩

lemma plain_column (z : F) (s : Trunk.Side) :
    plain (varY F) (tilt z) s = embedY F (columnProduct (tiltPoly z) (widths s)) := by
  have e : offFactor (varY F) (tilt z) = fun p => embedY F (1+tiltPoly z*X^p) :=
    funext (off_embed z)
  simp only [plain,offWeight,e,columnProduct,map_multiset_prod,Multiset.map_map]
  rfl

lemma chosen_column (F : Type) [Field F] (s : Trunk.Side) :
    chosen (varY F) s = embedY F (X^Trunk.degree s * columnProduct (-1) (widths s)) := by
  have e : onFactor (varY F) = fun p => embedY F (1-X^p) := funext (on_embed F)
  simp only [chosen,onWeight,e,columnProduct,map_mul,map_pow,map_multiset_prod,Multiset.map_map,
    Function.comp_def,neg_one_mul,← sub_eq_add_neg]
  rfl

theorem centre_equal_iff [CharZero F] (hz : z ≠ 1) (s t : Trunk.Side) :
    centreW (varY F) (tilt z) s t = centreW (varY F) (tilt z) t s ↔
      Trunk.degree s = Trunk.degree t ∧ widths s = widths t := by
  constructor
  · intro eq
    have ne : tilt z ≠ 0 := embedY_ne (tilt_ne hz)
    have e := centre_difference (varY F) (tilt z) s t
    rw [eq,sub_self] at e
    have k := sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left ne)
    rw [chosen_column,chosen_column,plain_column,plain_column,← map_mul,← map_mul] at k
    have u := embedY_inj F k
    rw [mul_assoc,mul_assoc] at u
    have one (v w : Trunk.Side) :
        eval 0 (columnProduct (-1) (widths v) * columnProduct (tiltPoly z) (widths w)) = 1 := by
      rw [eval_mul,column_unit _ (widths_positive v),column_unit _ (widths_positive w),one_mul]
    obtain ⟨d,f⟩ := initial_power (one s t) (one t s) u
    exact ⟨d,column_recover hz (widths_positive s) (widths_positive t) f⟩
  rintro ⟨h₁,h₂⟩
  simp [centreW,chosen,plain,h₁,h₂]

end D7.Zero
end

-- Original module D7.ZeroSplitData
/-!
# Grouped terminal rows and centre neighbours

A centre-neighbour type is the pair (number of terminals, original
leaf label), with first entry zero allowed. A zero-child aggregate
is the multiset sum of rows of the specified size, using RowRec.group.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def neighbours (s : Trunk.Side) : Multiset Kind :=
  (s.filter fun b => label b ≠ 0).map (childType ∘ tag)

def bucket (s : Trunk.Side) (p : ℕ) := (RowRec.group (zeroRows s) p).sum

def Combined (s t u v : Trunk.Side) : Prop := ∀ p,
  (RowRec.group (zeroRows s + zeroRows t) p).sum =
    (RowRec.group (zeroRows u + zeroRows v) p).sum

def SideData (s u : Trunk.Side) : Prop :=
  neighbours s = neighbours u ∧ ∀ p, bucket s p = bucket u p

lemma bucket_add {s t u v : Trunk.Side} (h : Combined s t u v) (p : ℕ) :
    bucket s p + bucket t p = bucket u p + bucket v p := by
  simpa only [bucket,RowRec.group,Multiset.filter_add,Multiset.sum_add] using h p

lemma bucket_empty {s : Trunk.Side} {p : ℕ} (h : p ∉ widths s) : bucket s p = 0 := by
  have hg : (RowRec.group (zeroRows s) p).card = 0 := by
    rw [RowRec.group_card]
    exact Multiset.count_eq_zero.mpr h
  rw [bucket,Multiset.card_eq_zero.mp hg,Multiset.sum_zero]

lemma neighbours_parts (s : Trunk.Side) :
    neighbours s = (direct s).map tipType + (positive s).map childType := by
  have e : neighbours s =
      ((active s).map (childType ∘ tag)).filter (fun p => p.2 ≠ 0) := by
    rw [neighbours,active,Multiset.filter_map,Multiset.filter_filter]
    apply congrArg (Multiset.map (childType ∘ tag))
    apply Multiset.filter_congr
    intro b _
    change label b ≠ 0 ↔ label b ≠ 0 ∧ b ≠ 0
    exact ⟨fun h => ⟨h,by rintro rfl; exact h (by simp [label])⟩,And.left⟩
  rw [e,split_types,Multiset.filter_add]
  have left : ((direct s).map tipType).filter (fun p => p.2 ≠ 0) = (direct s).map tipType := by
    apply Multiset.filter_eq_self.mpr
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hi
    obtain ⟨hb,hr⟩ := Multiset.mem_filter.mp hb
    intro he
    exact (Multiset.mem_filter.mp hb).2 (by
      change label b = 0 at he
      rw [simple_eq hr,he,Multiset.replicate_zero])
  rw [left]
  simp only [positive,childData,Multiset.filter_map,Multiset.map_map]
  rfl

variable {F : Type} [Field F] (y z : F)

lemma label_sum_add (b c : Row) : labelSum z (b+c) = labelSum z b + labelSum z c := by
  simp [labelSum]

lemma grouped_sum (A : Multiset Row) (S : Finset ℕ) (f : ℕ → F)
    (hs : ∀ c ∈ A, c.card ∈ S) :
    (A.map (fun c => f c.card * labelSum z c)).sum =
      ∑ p ∈ S, f p * labelSum z (RowRec.group A p).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [labelSum,RowRec.group]
  | cons c A ih =>
    have hc := hs c (Multiset.mem_cons_self _ _)
    have he (p : ℕ) : labelSum z (RowRec.group (c ::ₘ A) p).sum =
        (if p=c.card then labelSum z c else 0) + labelSum z (RowRec.group A p).sum := by
      by_cases h : p=c.card <;> simp [RowRec.group,h,label_sum_add]
    rw [Multiset.map_cons,Multiset.sum_cons,ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))]
    simp only [he,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',hc,ite_true]

lemma bucket_sum (s : Trunk.Side) (S : Finset ℕ) (f : ℕ → F)
    (hs : ∀ p ∈ widths s, p ∈ S) :
    rowWeight z f s = ∑ p ∈ S, f p * labelSum z (bucket s p) :=
  grouped_sum z (zeroRows s) S f (fun c hc => hs _ (Multiset.mem_map.mpr ⟨c,hc,rfl⟩))

lemma combined_rows {s t u v : Trunk.Side} (h : Combined s t u v) (f : ℕ → F) :
    rowWeight z f s + rowWeight z f t = rowWeight z f u + rowWeight z f v := by
  let S := (widths s + widths t + widths u + widths v).toFinset
  rw [bucket_sum z s S f (by intro p hp; simp [S,hp]),bucket_sum z t S f (by intro p hp; simp [S,hp]),
    bucket_sum z u S f (by intro p hp; simp [S,hp]),bucket_sum z v S f (by intro p hp; simp [S,hp]),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← mul_add,← mul_add,← label_sum_add,← label_sum_add,bucket_add h]

def typeValue (m : Multiset Kind) := (m.map fun p => y^p.1 * z^p.2).sum

lemma centre_value (s : Trunk.Side) : centreSum y z s = typeValue y z (neighbours s) := by
  induction s using Multiset.induction_on with
  | empty => simp [centreSum,typeValue,neighbours]
  | cons b s ih =>
    rw [centreSum,Multiset.map_cons,Multiset.sum_cons,← centreSum,ih]
    by_cases h : label b=0 <;>
      simp [typeValue,neighbours,posMark,neighbour,childType,tag,h]

lemma neighbours_total {s t u v : Trunk.Side} (h : neighbours s + neighbours t =
    neighbours u + neighbours v) :
    centreSum y z s + centreSum y z t = centreSum y z u + centreSum y z v := by
  rw [centre_value,centre_value,centre_value,centre_value]
  simpa only [typeValue,Multiset.map_add,Multiset.sum_add] using congrArg (typeValue y z) h

end D7.Zero
end
