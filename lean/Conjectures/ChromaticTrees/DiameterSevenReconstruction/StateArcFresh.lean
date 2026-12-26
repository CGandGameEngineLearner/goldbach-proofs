import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StateArcGeneric

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.StateArcFilled
/-!
# Completely filled sides

At a fixed moving root, only a side all of whose positive children
are hit has a selected contribution. A monic degree comparison at
z = 0 detects the change from no filled side to one filled side.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] {c : Row} {r : Arc K}

lemma degree_loss {l k d : Row} {n : ℕ} (hc : validRow c)
    (hu : l.card = k.card) (hv : l.card = d.card+n) :
    (terminalPolynomial l-terminalPolynomial k)^c.card ≠
      terminalPolynomial (c.card • d + n • c) := by
  intro e
  have hn : terminalPolynomial l-terminalPolynomial k ≠ 0 := by
    intro h
    rw [h,zero_pow hc.1.ne'] at e
    exact (monic_terminals _).ne_zero e.symm
  have eq : (terminalPolynomial l).degree = (terminalPolynomial k).degree := by
    rw [degree_eq_natDegree (monic_terminals _).ne_zero,
      degree_eq_natDegree (monic_terminals _).ne_zero,terminal_degree,terminal_degree,hu]
  have h := natDegree_lt_natDegree hn (degree_sub_lt_left eq (monic_terminals _).ne_zero
    ((monic_terminals _).leadingCoeff.trans (monic_terminals _).leadingCoeff.symm))
  rw [terminal_degree,hv] at h
  have k := congrArg Polynomial.natDegree e
  rw [natDegree_pow,terminal_degree,Multiset.card_add,Multiset.card_nsmul,
    Multiset.card_nsmul,mul_comm n,←Nat.mul_add] at k
  exact (Nat.mul_lt_mul_of_pos_left h hc.1).ne k

lemma Arc.A_add (r : Arc K) (l m : Row) : r.A (l+m) = r.A l*r.A m := by
  simp [Arc.A]

lemma Arc.Generic.loss (h : r.Generic) (hc : validRow c) (e : r.hit c)
    {l k d : Row} {n : ℕ} (hu : l.card = k.card) (hv : l.card = d.card+n) :
    r.A l-r.A k ≠ r.A d * r.b^n := by
  intro eq
  obtain ⟨f,hf,he⟩ := h
  apply degree_loss hc hu hv
  apply hf
  rw [D7.HomRules.map_pow,D7.HomRules.map_sub,Arc.lift_row he,Arc.lift_row he,Arc.lift_row he,
    eq,r.A_add,r.row_pow,r.row_pow,mul_pow,show r.A c = r.b^c.card from e,
    ←pow_mul,←pow_mul,mul_comm n]

def Arc.whole (r : Arc K) (s : Side) : Prop := ∀ p ∈ positive s, r.hit p.2
def Arc.group (r : Arc K) (s : Side) :=
  (positive s).filter fun p => r.hit p.2
def Arc.profile (r : Arc K) (s : Side) := direct s + (r.group s).map Prod.fst

lemma Arc.whole_rows (r : Arc K) (s : Side) :
    r.whole s ↔ ∀ c ∈ unpadded s, r.hit c := by
  unfold Arc.whole unpadded
  simp
  exact ⟨fun h b a => h a b,fun h a b => h b a⟩

lemma Arc.flags_eq (r : Arc K) (l : Multiset Tag) :
    (l.map r.flag).prod = if ∀ p ∈ l, r.hit p.2 then r.b^l.card else 0 := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons p l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih]
    by_cases a : r.hit p.2 <;> simp [Arc.flag,a,pow_succ,mul_comm]

lemma Arc.back_eq (r : Arc K) (s : Side) :
    r.back s = if r.whole s then r.b^effective s else 0 := by
  rw [Arc.back,Arc.flags,r.flags_eq,Arc.whole,effective,pow_add]
  split <;> simp

lemma Arc.profile_all {s : Side} (h : r.whole s) : (r.profile s).card = effective s := by
  have k : r.group s = positive s := Multiset.filter_eq_self.mpr h
  rw [Arc.profile,k,Multiset.card_add,Multiset.card_map,effective]

lemma Arc.line_zero (r : Arc K) (l : Multiset Tag) :
    (l.map (r.lin 0)).prod = r.A ((l.filter fun p => r.hit p.2).map Prod.fst) := by
  induction l using Multiset.induction_on with
  | empty => simp [Arc.A]
  | cons p l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih]
    by_cases h : r.hit p.2 <;> simp [Arc.A,Arc.lin,h]

lemma Arc.front_zero (r : Arc K) (s : Side) : r.front 0 s = r.A (r.profile s) := by
  rw [Arc.profile,r.A_add,Arc.front,Arc.lines,r.line_zero]
  rfl

lemma Arc.profile_count (r : Arc K) (s : Side) :
    (r.profile s).card = (direct s).card + ((unpadded s).filter r.hit).card := by
  rw [Arc.profile,Multiset.card_add,Multiset.card_map,unpadded,Multiset.filter_map,
    Multiset.card_map]
  rfl

lemma Arc.profile_pair (r : Arc K) {s t u w : Side}
    (d : directPair s t = directPair u w)
    (p : unpadded s + unpadded t = unpadded u + unpadded w) :
    (r.profile s+r.profile t).card = (r.profile u+r.profile w).card := by
  have e := congrArg (fun l => (l.map Multiset.card).sum) d
  have f := congrArg (fun l => (l.filter r.hit).card) p
  simp only [directPair,Multiset.map_add,Multiset.map_singleton,Multiset.sum_add,
    Multiset.sum_singleton,Multiset.filter_add,Multiset.card_add] at e f
  rw [Multiset.card_add,Multiset.card_add,r.profile_count,r.profile_count,
    r.profile_count,r.profile_count]
  omega

end D7.State
end

-- Original module D7.StateArcOpen
/-!
# Comparison of unfilled groups

The moving-root identity holds for every slope z. A root hitting
neither entire side on the first tree also hits neither entire side
on the second. Thus all the corresponding linear factors are known.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open scoped Classical

structure Window (s t u w : Side) : Prop where
  compare : Match s t u w
  lit : bothLit s t
  es : 0 < effective s
  et : 0 < effective t

variable {K : Type} [Field K] {r : Arc K} {s t u w : Side}

lemma Window.lists (m : Window s t u w) :
    directPair s t = directPair u w ∧ unpadded s + unpadded t = unpadded u + unpadded w :=
  regular_lists m.compare m.lit m.es m.et

lemma Window.swap (m : Window s t u w) : Window s t w u :=
  ⟨Zero.exchange_right m.compare,m.lit,m.es,m.et⟩

lemma Window.inverse (m : Window s t u w) : Window u w s t := by
  obtain ⟨a,b⟩ := (effective_iff m.compare m.lit).mp ⟨m.es,m.et⟩
  exact ⟨m.compare.symm,(recognize m.compare).mp m.lit,a,b⟩

structure Arc.Focus (r : Arc K) : Prop where
  gen : r.Generic
  target : ∃ c, validRow c ∧ r.hit c

variable [CharZero K]

lemma Arc.Focus.read (h : r.Focus) (m : Window s t u w) (z : K) :
    r.test z s*r.test z t = r.test z u*r.test z w := by
  obtain ⟨c,hc,e⟩ := h.target
  exact (r.cal c z).compare (h.gen.ready hc e z) m.compare m.lit m.es m.et

lemma Arc.Focus.raw (h : r.Focus) (m : Window s t u w) (z : K) :
    (r.front z s-r.back s)*(r.front z t-r.back t) =
      (r.front z u-r.back u)*(r.front z w-r.back w) := by
  have e (v : Side) : r.front z v-r.back v = r.A (direct v) * r.test z v := by
    unfold Arc.test Arc.front
    have hn := r.A_nonzero h.gen.away (direct v)
    field_simp
  have a := congrArg (fun l => (l.map r.A).prod) m.lists.1
  simp only [directPair,Multiset.map_add,Multiset.map_singleton,
    Multiset.prod_add,Multiset.prod_singleton] at a
  rw [e,e,e,e,mul_mul_mul_comm,mul_mul_mul_comm (r.A (direct u)),a,h.read m]

lemma Arc.Focus.no_single (h : r.Focus) (m : Window s t u w)
    (a : ¬ r.whole s) (b : ¬ r.whole t) (k : r.whole u) (l : ¬ r.whole w) : False := by
  obtain ⟨c,hc,e⟩ := h.target
  have eq := h.raw m 0
  simp only [Arc.front_zero,Arc.back_eq,ite_eq_right a,ite_eq_right b,
    ite_eq_left k,ite_eq_right l,sub_zero] at eq
  have n := r.profile_pair m.lists.1 m.lists.2
  apply h.gen.loss hc e (d:=r.profile w) (n:=effective u) n.symm
    (by rw [Multiset.card_add,Arc.profile_all k,add_comm])
  rw [r.A_add,r.A_add,eq]
  ring

theorem Arc.Focus.unfilled (h : r.Focus) (m : Window s t u w)
    (a : ¬ r.whole s) (b : ¬ r.whole t) : ¬ r.whole u ∧ ¬ r.whole w := by
  have k : r.whole u → r.whole w → False := by
    intro p q
    apply a
    rw [r.whole_rows]
    intro c hc
    have b : c ∈ unpadded u + unpadded w := by
      rw [←m.lists.2]
      exact Multiset.mem_add.mpr (.inl hc)
    exact (Multiset.mem_add.mp b).elim ((r.whole_rows u).mp p c) ((r.whole_rows w).mp q c)
  exact ⟨fun i => h.no_single m a b i (k i),
    fun j => h.no_single m.swap a b j (fun i => k i j)⟩

theorem Arc.Focus.line_pair (h : r.Focus) (m : Window s t u w)
    (a : ¬ r.whole s) (b : ¬ r.whole t) (z : K) :
    r.lines z s*r.lines z t = r.lines z u*r.lines z w := by
  obtain ⟨i,j⟩ := h.unfilled m a b
  simpa only [Arc.test,Arc.back_eq,ite_eq_right a,ite_eq_right b,ite_eq_right i,ite_eq_right j,
    zero_div,sub_zero] using h.read m z

end D7.State
end

-- Original module D7.StateArcLines
/-!
# Decoding the linear factors

Since a is transcendental, equality of (a−h)/p forces equality of
both integers p and h. On one moving root a common p then forces
the same terminal row.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] {r : Arc K} {p q : Tag} {s t u w : Side}

def Arc.ray (r : Arc K) (p : Tag) : K[X] := C (r.a-p.1)-C (p.2.card:K)*X
def Arc.rays (r : Arc K) (l : Multiset Tag) : K[X] := (l.map r.ray).prod

lemma Arc.ray_eval (r : Arc K) (z : K) (p : Tag) :
    eval z (r.ray p) = r.a - p.2.card*z - p.1 := by
  simp only [Arc.ray,eval_sub,eval_C,eval_mul,eval_X]
  ring

lemma Arc.rays_eval (r : Arc K) (z : K) (l : Multiset Tag) :
    eval z (r.rays (l.filter fun p => r.hit p.2)) = (l.map (r.lin z)).prod := by
  induction l using Multiset.induction_on with
  | empty => simp [Arc.rays]
  | cons p l ih =>
    rw [Multiset.filter_cons,Multiset.map_cons,Multiset.prod_cons,←ih]
    by_cases h : r.hit p.2
    · rw [ite_eq_left h,Multiset.singleton_add,Arc.rays,Multiset.map_cons,Multiset.prod_cons,←Arc.rays,
        eval_mul,r.ray_eval,Arc.lin,ite_eq_left h]
    rw [ite_eq_right h,zero_add,Arc.lin,ite_eq_right h,one_mul]

lemma Arc.one_ray (r : Arc K) (s : Side) (z : K) :
    eval z (r.rays (r.group s)) = r.lines z s := r.rays_eval _ _

lemma Arc.rays_add (r : Arc K) (l k : Multiset Tag) : r.rays (l+k) = r.rays l*r.rays k := by
  simp [Arc.rays]

lemma Arc.Generic.ray_ne (h : r.Generic) (p : Tag) : r.ray p ≠ 0 := by
  intro e
  apply sub_ne_zero.mpr (h.away p.1)
  simpa [Arc.ray] using congrArg (eval 0) e

lemma Arc.Generic.distinguish (h : r.Generic) (hp : 0 < p.2.card)
    (a : r.hit p.2) (b : r.hit q.2)
    (e : (r.a-p.1)*q.2.card = (r.a-q.1)*p.2.card) : p=q := by
  have eq : (X-(p.1:Uni))*(q.2.card:Uni) = (X-(q.1:Uni))*(p.2.card:Uni) := by
    obtain ⟨f,hf,he⟩ := h
    apply hf
    simp only [D7.HomRules.map_mul,D7.HomRules.map_sub,map_natCast,he]
    exact e
  have e₀ := congrArg (eval 0) eq
  have e₁ := congrArg (eval 1) eq
  simp only [eval_mul,eval_sub,eval_X,eval_natCast] at e₀ e₁
  have n : (p.2.card:ℚ) = q.2.card := by linear_combination e₀-e₁
  have m : p.2.card = q.2.card := by exact_mod_cast n
  have k : (p.1:ℚ) = q.1 := by
    rw [←n] at e₀
    have g := mul_right_cancel₀ (Nat.cast_ne_zero (R:=ℚ) |>.mpr hp.ne') e₀
    exact sub_right_injective g
  unfold Arc.hit at a b
  rw [m] at a
  exact Prod.ext (by exact_mod_cast k) (h.inj (a.trans b.symm))

variable [CharZero K]

lemma Arc.Generic.ray_mem (h : r.Generic) (hp : 0 < p.2.card) (a : r.hit p.2)
    {l : Multiset Tag} (hl : ∀ q ∈ l, r.hit q.2) (hd : r.ray p ∣ r.rays l) : p ∈ l := by
  let z := (r.a-p.1)/(p.2.card:K)
  have ne : (p.2.card:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have he : eval z (r.ray p) = 0 := by
    rw [Arc.ray_eval]
    unfold z
    field_simp
    ring
  obtain ⟨f,ef⟩ := hd
  have ex : eval z (r.rays l) = 0 := by rw [ef,eval_mul,he,zero_mul]
  rw [Arc.rays,eval_multiset_prod,Multiset.prod_eq_zero_iff] at ex
  obtain ⟨u,hu,eu⟩ := Multiset.mem_map.mp ex
  obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hu
  rw [h.distinguish hp a (hl q hq) ?_]
  · exact hq
  rw [r.ray_eval] at eu
  unfold z at eu
  field_simp at eu
  linear_combination -eu

lemma Arc.Generic.rays_le (h : r.Generic) {l k : Multiset Tag}
    (hl : ∀ p ∈ l, 0 < p.2.card ∧ r.hit p.2) (hk : ∀ q ∈ k, r.hit q.2)
    (e : r.rays l = r.rays k) : l ≤ k := by
  induction l using Multiset.induction_on generalizing k with
  | empty => exact Multiset.zero_le _
  | cons p l ih =>
    have a := hl p (Multiset.mem_cons_self _ _)
    have hd : r.ray p ∣ r.rays k := by
      rw [←e,Arc.rays,Multiset.map_cons,Multiset.prod_cons]
      exact dvd_mul_right _ _
    obtain ⟨k',rfl⟩ := Multiset.exists_cons_of_mem (h.ray_mem a.1 a.2 hk hd)
    simp only [Arc.rays,Multiset.map_cons,Multiset.prod_cons] at e
    exact Multiset.cons_le_cons _ (ih (fun p hp => hl p (Multiset.mem_cons_of_mem hp))
      (fun q hq => hk q (Multiset.mem_cons_of_mem hq)) (mul_left_cancel₀ (h.ray_ne _) e))

omit [CharZero K] in
lemma Arc.valid_group (r : Arc K) (s t : Side) :
    ∀ p ∈ r.group s+r.group t, 0 < p.2.card ∧ r.hit p.2 := by
  have f {v : Side} {p : Tag} (h : p ∈ r.group v) : 0 < p.2.card ∧ r.hit p.2 :=
    ⟨positive_size (Multiset.mem_filter.mp h).1,(Multiset.mem_filter.mp h).2⟩
  intro p hp
  exact (Multiset.mem_add.mp hp).elim f f

theorem Arc.Focus.group_pair (h : r.Focus) (m : Window s t u w)
    (a : ¬ r.whole s) (b : ¬ r.whole t) :
    r.group s+r.group t = r.group u+r.group w := by
  have e : r.rays (r.group s+r.group t) = r.rays (r.group u+r.group w) := by
    apply Polynomial.funext
    intro z
    rw [r.rays_add,r.rays_add,eval_mul,eval_mul,r.one_ray,r.one_ray,r.one_ray,r.one_ray]
    exact h.line_pair m a b z
  exact le_antisymm (h.gen.rays_le (r.valid_group s t)
    (fun p hp => (r.valid_group u w p hp).2) e) (h.gen.rays_le (r.valid_group u w)
      (fun p hp => (r.valid_group s t p hp).2) e.symm)

end D7.State
end

-- Original module D7.StateArcWitness
/-!
# Necessary conditions for a discrepancy of positive tags

A changed row must hit a whole side for every choice of moving
root. If the total type multiset is known, a second changed row
of the very same width is forced. The two different rows must
then account for opposite sides.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open scoped Classical

variable {s t u w : Side} {p q : Tag}

def Changes (s t u w : Side) (p : Tag) :=
  (positive s+positive t).count p ≠ (positive u+positive w).count p

def Covers (c : Row) (s : Side) :=
  ∀ p ∈ positive s, p.2.card • c = c.card • p.2

def Varied (s : Side) :=
  ∃ p ∈ positive s, ∃ q ∈ positive s, p.2.card • q.2 ≠ q.2.card • p.2

lemma valid_positive (hp : p ∈ positive s) : validRow p.2 := by
  refine ⟨positive_size hp,?_⟩
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp hp
  exact row_pos b

lemma Changes.symm (e : Changes s t u w p) : Changes u w s t p := Ne.symm e

lemma Changes.valid (e : Changes s t u w p) : validRow p.2 := by
  have h : p ∈ positive s+positive t ∨ p ∈ positive u+positive w := by
    rw [←Multiset.count_pos,←Multiset.count_pos]
    unfold Changes at e
    omega
  exact h.elim (fun k => (Multiset.mem_add.mp k).elim valid_positive valid_positive)
    (fun k => (Multiset.mem_add.mp k).elim valid_positive valid_positive)

lemma Window.changed (m : Window s t u w)
    (e : allChildren s t ≠ allChildren u w) : ∃ p, Changes s t u w p := by
  by_contra! h
  apply e
  apply regular_pool m.compare m.lit m.es m.et
  exact Multiset.ext.mpr fun p => of_not_not (h p)

lemma Window.whole {K : Type} [Field K] [CharZero K] {r : Arc K}
    (m : Window s t u w) (e : Changes s t u w p) (h : r.Generic) (a : r.hit p.2) :
    r.whole s ∨ r.whole t := by
  by_contra! k
  have f : r.Focus := ⟨h,_,e.valid,a⟩
  have eq := congrArg (Multiset.count p) (f.group_pair m k.1 k.2)
  apply e
  simpa only [Arc.group,←Multiset.filter_add,Multiset.count_filter,ite_eq_left a] using eq

lemma Window.covers (m : Window s t u w) (e : Changes s t u w p) :
    Covers p.2 s ∨ Covers p.2 t := by
  obtain ⟨r,h,a⟩ := moving_root e.valid
  exact (m.whole e h a).imp (fun b j hj => h.ratio a (b j hj))
    (fun b j hj => h.ratio a (b j hj))

lemma row_cancel {a b : Row} {n : ℕ} (hn : 0<n) (h : n • a = n • b) : a=b := by
  apply Multiset.ext.mpr
  intro i
  have e := congrArg (Multiset.count i) h
  rw [Multiset.count_nsmul,Multiset.count_nsmul] at e
  exact Nat.eq_of_mul_eq_mul_left hn e

lemma Covers.unique {c d : Row} (h : Covers c s) (k : Covers d s)
    (hs : positive s ≠ 0) (e : c.card = d.card) : c=d := by
  obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero hs
  apply row_cancel (positive_size hp)
  rw [h p hp,k p hp,e]

lemma Varied.active (h : Varied s) : positive s ≠ 0 := by
  obtain ⟨p,hp,_⟩ := h
  intro e
  rw [e] at hp
  exact Multiset.notMem_zero _ hp

lemma Varied.avoids (h : Varied s) {c : Row} (hc : validRow c) : ¬ Covers c s := by
  intro k
  obtain ⟨p,hp,q,hq,e⟩ := h
  apply e
  apply row_cancel hc.1
  rw [smul_comm c.card p.2.card,smul_comm c.card q.2.card,←k q hq,←k p hp,smul_comm]

lemma changes_in_fibre (e : Changes s t u w p)
    (k : (positive s+positive t).map childType = (positive u+positive w).map childType) :
    ∃ q, Changes s t u w q ∧ p.2.card = q.2.card ∧ p.2 ≠ q.2 := by
  let pred := fun j => childType p = childType j
  have f := congrArg (Multiset.count (childType p)) k
  rw [Multiset.count_map,Multiset.count_map] at f
  have ex (a b : Multiset Tag) (h : a.count p < b.count p)
      (hh : (a.filter pred).card = (b.filter pred).card) :
      ∃ q, b.count q < a.count q ∧ pred q := by
    by_contra! g
    have he : a.filter pred ≤ b.filter pred := by
      apply Multiset.le_iff_count.mpr
      intro j
      rw [Multiset.count_filter,Multiset.count_filter]
      split
      next hj => exact le_of_not_gt (fun hn => g j hn hj)
      exact le_refl _
    have hq := congrArg (Multiset.count p) (Multiset.eq_of_le_of_card_le he hh.ge)
    rw [Multiset.count_filter,Multiset.count_filter,ite_eq_left (show pred p from rfl),
      ite_eq_left (show pred p from rfl)] at hq
    exact h.ne hq
  have a : ∃ q, Changes s t u w q ∧ q ≠ p ∧ pred q := by
    unfold Changes at *
    rcases Ne.lt_or_gt e with g|g
    · obtain ⟨q,hq,i⟩ := ex _ _ g f
      exact ⟨q,hq.ne',by rintro rfl; omega,i⟩
    obtain ⟨q,hq,i⟩ := ex _ _ g f.symm
    exact ⟨q,hq.ne,by rintro rfl; omega,i⟩
  obtain ⟨q,hq,hp,i⟩ := a
  exact ⟨q,hq,congrArg Prod.fst i,fun j => hp (Prod.ext (congrArg Prod.snd i).symm j.symm)⟩

theorem Window.varied (m : Window s t u w) (a : Varied s) (b : Varied t) :
    allChildren s t = allChildren u w := by
  by_contra h
  obtain ⟨p,hp⟩ := m.changed h
  exact (m.covers hp).elim (a.avoids hp.valid) (b.avoids hp.valid)

theorem Window.one_varied (m : Window s t u w) (a : Varied s ∨ Varied t)
    (hs : positive s ≠ 0) (ht : positive t ≠ 0) (c : centres s t = centres u w) :
    allChildren s t = allChildren u w := by
  by_contra h
  obtain ⟨p,hp⟩ := m.changed h
  obtain ⟨q,hq,n,k⟩ := changes_in_fibre hp (m.compare.positive_types c)
  rcases a with a|a
  · exact k (((m.covers hp).resolve_left (a.avoids hp.valid)).unique
      ((m.covers hq).resolve_left (a.avoids hq.valid)) ht n)
  exact k (((m.covers hp).resolve_right (a.avoids hp.valid)).unique
    ((m.covers hq).resolve_right (a.avoids hq.valid)) hs n)

end D7.State
end

-- Original module D7.StateArcSides
/-!
# Isolating two different changed rows

The two short positive packets identify the two centre records.
A discrepancy on each of two distinct row ratios orients both
trees by those ratios. The remaining uncertainty is an exchange
of the centre records relative to that orientation.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open scoped Classical

variable {s t u w : Side} {p q : Tag} {c d : Row}

def SameHead (s u : Side) := effective s = effective u ∧ direct s = direct u
def Avoids (c : Row) (s : Side) :=
  ∀ p ∈ positive s, p.2.card • c ≠ c.card • p.2

lemma active_rate (h : positive s ≠ 0) : 0 < effective s :=
  Nat.add_pos_right _ (Multiset.card_pos.mpr h)

lemma Window.active (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0) :
    positive u ≠ 0 ∧ positive w ≠ 0 := by
  have e := congrArg Multiset.card (active_packets m.compare m.lit m.es m.et)
  by_cases hu : positive u=0 <;> by_cases hw : positive w=0 <;>
    simp [activePacket,hs,ht,hu,hw] at e ⊢

lemma Window.heads (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0) :
    SameHead s u ∧ SameHead t w ∨ SameHead s w ∧ SameHead t u := by
  obtain ⟨hu,hw⟩ := m.active hs ht
  have e := active_packets m.compare m.lit m.es m.et
  simp only [activePacket,ite_eq_right hs,ite_eq_right ht,ite_eq_right hu,ite_eq_right hw,
    Multiset.singleton_add] at e
  have k : (effective s,direct s) ∈ ((effective u,direct u) ::ₘ {(effective w,direct w)} :
      Multiset Tag) := by rw [←e]; simp
  simp only [Multiset.mem_cons,Multiset.mem_singleton] at k
  rcases k with a|a
  · rw [a] at e
    have b := Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp e)
    exact .inl ⟨Prod.mk.inj a,Prod.mk.inj b⟩
  rw [a,show (effective u,direct u) ::ₘ ({(effective w,direct w)} : Multiset Tag) = (effective w,direct w) ::ₘ {(effective u,direct u)} from Multiset.cons_swap _ _ 0] at e
  have b := Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp e)
  exact .inr ⟨Prod.mk.inj a,Prod.mk.inj b⟩

lemma Window.turn (m : Window s t u w) : Window t s w u :=
  ⟨Zero.exchange_right (Zero.exchange_left m.compare),⟨m.lit.2,m.lit.1⟩,m.et,m.es⟩

lemma Changes.turn (e : Changes s t u w p) : Changes t s w u p := by
  unfold Changes at *
  rw [add_comm (positive t),add_comm (positive w)]
  exact e

lemma Covers.avoids (h : Covers c s) (n : c.card=d.card) (e : c ≠ d) : Avoids d s := by
  intro p hp he
  apply e
  apply row_cancel (positive_size hp)
  rw [h p hp,he,n]

lemma Avoids.no_hit {K : Type} [Field K] {r : Arc K}
    (a : Avoids c s) (h : r.Generic) (e : r.hit c) {p : Tag} (hp : p ∈ positive s) :
    ¬r.hit p.2 := fun k => a p hp (h.ratio e k)

lemma Avoids.not_whole {K : Type} [Field K] {r : Arc K}
    (a : Avoids c s) (h : r.Generic) (e : r.hit c) (hs : positive s ≠ 0) :
    ¬r.whole s := by
  obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero hs
  exact fun k => a.no_hit h e hp (k _ hp)

structure Split (p : Tag) (s t u w : Side) : Prop where
  win : Window s t u w
  change : Changes s t u w p
  hs : positive s ≠ 0
  ht : positive t ≠ 0
  away : Avoids p.2 t
  away' : Avoids p.2 w

lemma Split.inverse (m : Split p s t u w) : Split p u w s t :=
  ⟨m.win.inverse,m.change.symm,(m.win.active m.hs m.ht).1,(m.win.active m.hs m.ht).2,
    m.away',m.away⟩

lemma Split.whole {K : Type} [Field K] [CharZero K] {r : Arc K} (m : Split p s t u w)
    (h : r.Generic) (e : r.hit p.2) : r.whole s :=
  (m.win.whole m.change h e).resolve_right (m.away.not_whole h e m.ht)

lemma Split.cover (m : Split p s t u w) : Covers p.2 s := by
  obtain ⟨r,h,a⟩ := moving_root m.change.valid
  exact fun j hj => h.ratio a (m.whole h a j hj)

lemma Split.no_mem (m : Split p s t u w) : p ∉ positive t :=
  fun hp => m.away p hp rfl

lemma Split.ne (m : Split p s t u w) : positive s ≠ positive u := by
  intro e
  apply m.change
  rw [Multiset.count_add,Multiset.count_add,e,Multiset.count_eq_zero.mpr m.no_mem,
    Multiset.count_eq_zero.mpr m.inverse.no_mem]

lemma Split.rows (m : Split p s t u w) : unpadded s = unpadded u ∧ unpadded t = unpadded w := by
  obtain ⟨r,h,e⟩ := moving_root m.change.valid
  have aux {a b c d : Side} (k : Split p a b c d) :
      (unpadded a+unpadded b).filter r.hit = unpadded a := by
    have hit := Multiset.filter_eq_self.mpr ((r.whole_rows _).mp (k.whole h e))
    have miss : (unpadded b).filter r.hit = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro j hj
      obtain ⟨hm,g⟩ := Multiset.mem_filter.mp hj
      obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hm
      exact k.away.no_hit h e hq g
    rw [Multiset.filter_add,hit,miss,add_zero]
  have a : unpadded s = unpadded u := by rw [←aux m,m.win.lists.2,aux m.inverse]
  have b := m.win.lists.2
  rw [a] at b
  exact ⟨a,add_left_cancel b⟩

lemma Split.card (m : Split p s t u w) :
    (positive s).card = (positive u).card ∧ (positive t).card = (positive w).card := by
  simpa only [unpadded,Multiset.card_map] using And.intro
    (congrArg Multiset.card m.rows.1) (congrArg Multiset.card m.rows.2)

end D7.State
end

-- Original module D7.StateArcExchange
/-!
# The forced exchange

On the affected ratio the two products of affine factors differ by
a nonzero constant in z. This forces an exchange of the short packets,
so both positive sides have the same number of children.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] {s t u w : Side} {r : Arc K} {p : Tag}

def Arc.cost (r : Arc K) (s : Side) := r.b^effective s / r.A (direct s)
def Arc.push (r : Arc K) (z : K) (s : Side) :=
  ((positive s).map fun j => r.a-j.2.card*z-j.1).prod

lemma Arc.whole_eq (e : r.whole s) (z : K) :
    r.test z s = r.push z s - r.cost s := by
  have k : r.lines z s = r.push z s :=
    congrArg Multiset.prod (Multiset.map_congr rfl fun p hp =>
      show r.lin z p = _ from ite_eq_left (e p hp))
  rw [Arc.test,k,r.back_eq,ite_eq_left e,Arc.cost]

lemma Avoids.test_eq {c : Row} (k : Avoids c s) (hs : positive s ≠ 0)
    (h : r.Generic) (e : r.hit c) (z : K) : r.test z s = 1 := by
  have a : r.lines z s = 1 := by
    apply Multiset.prod_eq_one
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hi
    exact ite_eq_right (k.no_hit h e hj)
  rw [Arc.test,a,r.back_eq,ite_eq_right (k.not_whole h e hs),zero_div,sub_zero]

lemma Arc.push_eval (r : Arc K) (z : K) (s : Side) :
    eval z (r.rays (positive s)) = r.push z s := by
  simp [Arc.rays,Arc.push,eval_multiset_prod,Multiset.map_map,Arc.ray_eval]

variable [CharZero K]

lemma Split.raw (m : Split p s t u w) (h : r.Generic) (e : r.hit p.2) (z : K) :
    r.push z s-r.cost s = r.push z u-r.cost u := by
  have f : r.Focus := ⟨h,_,m.change.valid,e⟩
  have g := f.read m.win z
  rw [Arc.whole_eq (m.whole h e),Arc.whole_eq (m.inverse.whole h e),
    m.away.test_eq m.ht h e,m.away'.test_eq m.inverse.ht h e,mul_one,mul_one] at g
  exact g

lemma Split.cost_ne (m : Split p s t u w) (h : r.Generic) (e : r.hit p.2) :
    r.cost s ≠ r.cost u := by
  intro eq
  have hr : r.rays (positive s) = r.rays (positive u) := by
    apply Polynomial.funext
    intro z
    rw [r.push_eval,r.push_eval]
    have f := m.raw h e z
    rw [eq] at f
    exact sub_left_injective f
  apply m.ne
  apply Multiset.eq_of_le_of_card_le _ m.card.1.ge
  exact h.rays_le (fun j hj => ⟨positive_size hj,m.whole h e j hj⟩)
    (m.inverse.whole h e) hr

lemma Split.diff (m : Split p s t u w) (h : r.Generic) (e : r.hit p.2) (z : K) :
    r.push z s-r.push z u = r.cost s-r.cost u := by
  linear_combination m.raw h e z

omit [CharZero K] in
lemma SameHead.cost (k : SameHead s t) (r : Arc K) : r.cost s = r.cost t := by
  rw [Arc.cost,Arc.cost,k.1,k.2]

lemma Split.exchange (m : Split p s t u w) : SameHead s w ∧ SameHead t u := by
  obtain ⟨r,h,e⟩ := moving_root m.change.valid
  exact (m.win.heads m.hs m.ht).resolve_left (fun a => m.cost_ne h e (a.1.cost r))

lemma Split.equal_size (m : Split p s t u w) : (positive s).card = (positive t).card := by
  have g := m.exchange.1.1
  rw [effective,effective,m.exchange.1.2] at g
  exact (Nat.add_left_cancel g).trans m.card.2.symm

end D7.State
end

-- Original module D7.StateArcCross
/-!
# Two generic parameters

Choose two independent copies of the root. Equality of the two
normalized values for a row can occur only at the prescribed
ratio. This is the only independence property needed in the
comparison of initial terms.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K : Type} [Field K] {x y : Arc K} {c : Row}

structure Cross (x y : Arc K) (c : Row) : Prop where
  valid : validRow c
  first : x.Generic
  other : y.Generic
  left : x.hit c
  right : y.hit c
  distinct : ∀ d : Row, ∀ n : ℕ, x.A d * y.b^n = y.A d * x.b^n →
    d.card = n ∧ d.card • c = c.card • d

def bridge (x y : Arc K) := x.b / y.b
def shiftTerm (x y : Arc K) (d : Row) := x.A d - bridge x y ^ d.card * y.A d
def transferCost (x y : Arc K) (s : Side) := x.cost s / y.cost s

lemma Arc.Generic.nonzero (h : x.Generic) (hc : validRow c) (e : x.hit c) : x.b ≠ 0 := by
  intro k
  apply x.A_nonzero h.away c
  rw [show x.A c = _ from e,k,zero_pow hc.1.ne']

lemma Arc.Generic.cost (h : x.Generic) (hc : validRow c) (e : x.hit c) (s : Side) :
    x.cost s ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (h.nonzero hc e)) (x.A_nonzero h.away _)

lemma Cross.xb (k : Cross x y c) : x.b ≠ 0 := k.first.nonzero k.valid k.left
lemma Cross.yb (k : Cross x y c) : y.b ≠ 0 := k.other.nonzero k.valid k.right
lemma Cross.shift (k : Cross x y c) : bridge x y ≠ 0 := div_ne_zero k.xb k.yb

lemma Cross.dist (k : Cross x y c) : bridge x y ≠ 1 := by
  intro h
  have e := (div_eq_one_iff_eq k.yb).mp h
  have f := k.distinct 0 1 (by simp [Arc.A,e])
  exact Nat.zero_ne_one f.1

lemma Cross.transverse (k : Cross x y c) : bridge x y * y.a ≠ x.a := by
  intro h
  unfold bridge at h
  have hn := k.yb
  field_simp at h
  have e : x.A {0} * y.b^1 = y.A {0} * x.b^1 := by
    simp [Arc.A]
    linear_combination -h
  have g := (k.distinct _ _ e).2
  rw [Multiset.card_singleton,one_smul] at g
  have i : 0 ∈ c := by
    rw [g]
    exact Multiset.mem_nsmul.mpr ⟨k.valid.1.ne',by simp⟩
  exact Nat.lt_irrefl _ (k.valid.2 _ i)

lemma Cross.shift_ne (k : Cross x y c) {s : Side} (a : Avoids c s)
    {j : Tag} (hj : j ∈ positive s) : shiftTerm x y j.2 ≠ 0 := by
  intro e
  rw [shiftTerm,sub_eq_zero,bridge,div_pow] at e
  have hn := pow_ne_zero j.2.card k.yb
  have g : x.A j.2 * y.b^j.2.card = y.A j.2 * x.b^j.2.card := by
    rw [e]
    field_simp
  exact a j hj (k.distinct _ _ g).2

lemma Cross.cost_left (k : Cross x y c) (s : Side) : x.cost s ≠ 0 :=
  k.first.cost k.valid k.left _
lemma Cross.cost_right (k : Cross x y c) (s : Side) : y.cost s ≠ 0 :=
  k.other.cost k.valid k.right _

lemma Cross.normal (k : Cross x y c) (s : Side) :
    x.A (direct s) * transferCost x y s = bridge x y ^ effective s * y.A (direct s) := by
  have hn := x.A_nonzero k.first.away (direct s)
  have hg := y.A_nonzero k.other.away (direct s)
  have hb := k.yb
  unfold transferCost Arc.cost bridge
  rw [div_pow]
  field_simp

lemma Cross.not_one (k : Cross x y c) {s : Side} (h : positive s ≠ 0) :
    transferCost x y s ≠ 1 := by
  intro e
  have g := k.normal s
  rw [e,mul_one,bridge,div_pow] at g
  have a : x.A (direct s) * y.b^effective s = y.A (direct s) * x.b^effective s := by
    have hn := k.yb
    rw [g]
    field_simp
  have i := (k.distinct _ _ a).1
  have j := Multiset.card_pos.mpr h
  unfold effective at i
  omega

lemma Cross.relate (k : Cross x y c) {d : Row} (a : x.hit d) (b : y.hit d) :
    bridge x y ^ d.card * y.A d = x.A d := by
  unfold Arc.hit at a b
  rw [a,b,bridge,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ k.yb)]

end D7.State
end

-- Original module D7.StateArcShift
/-!
# Positive branch on a two-parameter curve

Use the same cubic terminal curve at both parameters. Moving Y
with the difference of their corrections simultaneously calibrates
both affine factors.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K : Type} [Field K] (x y : Arc K) (c : Row) (z : K)

def crossSlope := (x.cal c z).z - (y.cal c 0).z
def crossY := C (bridge x y) + X^3*C (bridge x y*crossSlope x y c z)
def crossG := crossY x y c z*C y.a - arcZ*C x.a

lemma cross_rule :
    crossY x y c z * (1+y.x) + crossG x y c z =
      arcZ * (1+x.x+crossG x y c z) := by
  unfold crossG arcZ Arc.x
  ring

lemma cross_y_slot :
    Slot (crossY x y c z) (bridge x y) 0 (bridge x y*crossSlope x y c z) :=
  ⟨C _,by simp [crossY],eval_C⟩

lemma cross_y_pow (n : ℕ) :
    Slot (crossY x y c z ^ n) (bridge x y ^ n) 0
      (bridge x y ^ n * n * crossSlope x y c z) := by
  induction n with
  | zero => simpa using (slot_one (K:=K))
  | succ n ih =>
    have k := ih.mul (cross_y_slot x y c z)
    rw [pow_succ,pow_succ,Nat.cast_succ]
    convert k using 1 <;> ring

def crossFactor (w : Arc K) (j : Tag) := x.Urow j.2 +
  w.x * crossY x y c z ^ j.2.card * arcZ^j.1 * y.Urow j.2

lemma cross_lit_rule (w : Arc K) (j : Tag) :
    litTerm x.x y.x (crossY x y c z) arcZ w.x j =
      X^(3*j.2.card) * crossFactor x y c z w j := by
  rw [litTerm,x.Urow_rule,y.Urow_rule,crossFactor]
  ring

variable {x y c}

lemma Cross.factor_zero (k : Cross x y c) (w : Arc K) (j : Tag) :
    eval 0 (crossFactor x y c z w j) = shiftTerm x y j.2 := by
  simp only [crossFactor,eval_add,eval_mul,eval_pow,(x.Urow_slot k.first.away _).eval,
    (y.Urow_slot k.other.away _).eval,w.x_slot.eval,(cross_y_slot x y c z).eval]
  simp [shiftTerm,arcZ,sub_eq_add_neg]

variable [CharZero K]

lemma Cross.tuned (k : Cross x y c) {d : Row} (a : x.hit d) (b : y.hit d) :
    (d.card:K)*crossSlope x y c z + y.E d = x.E d + d.card*z := by
  have l := ((k.first.ready k.valid k.left z).tune d a).2
  have r := ((k.other.ready k.valid k.right 0).tune d b).2
  rw [x.cal_E] at l
  rw [y.cal_E] at r
  unfold crossSlope
  linear_combination l-r

lemma Cross.factor_start (k : Cross x y c) (w : Arc K) (j : Tag)
    (a : x.hit j.2) (b : y.hit j.2) :
    Starts 3 (x.A j.2 * (w.a-j.2.card*z-j.1)) (crossFactor x y c z w j) := by
  have h := (x.Urow_slot k.first.away j.2).add
    (((w.x_slot.mul (cross_y_pow x y c z j.2.card)).mul (slot_z_pow j.1)).mul
      (y.Urow_slot k.other.away j.2))
  apply Slot.cube
  unfold crossFactor arcZ
  convert h using 1
  · linear_combination k.relate a b
  · ring
  have e := k.tuned z a b
  rw [←k.relate a b]
  linear_combination (bridge x y ^ j.2.card * y.A j.2) * e

end D7.State
end

-- Original module D7.StateArcDouble
/-!
# Simultaneous initial terms at two parameters

The order is exactly the earlier height. The transfer of a child
outside the ratio contributes the same factor in both centre states.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] (x y : Arc K) (z : K)

def crossShadow (d : Row) := (bridge x y*y.a-x.a)*(bridge x y-1)^d.card
def crossWeight (d : Row) := if x.hit d then x.A d else shiftTerm x y d
def crossLine (w : Arc K) (j : Tag) :=
  if x.hit j.2 then w.a - j.2.card*z - j.1 else 1
def crossLines (w : Arc K) (s : Side) := ((positive s).map (crossLine x z w)).prod
def crossScale (s : Side) := ((unpadded s).map (crossWeight x y)).prod *
  ((zeroRows s).map (crossShadow x y)).prod
def crossCommon (s : Side) := crossScale x y s*x.A (direct s)
def crossTest (s : Side) := crossLines x z x s-transferCost x y s*crossLines x z y s
def Follows (s : Side) := ∀ j ∈ positive s, x.hit j.2 → y.hit j.2

variable {x y} {c d : Row} {s t u w : Side}

lemma cross_dark (x y : Arc K) (c : Row) (k w : K[X]) (hd : 0 < d.card) :
    eval 0 (darkTerm x.x y.x (crossY x y c z) arcZ (crossG x y c z) k w d) =
      crossShadow x y d := by
  have hx := x.x_slot.eval
  have hy := (cross_y_slot x y c z).eval
  have hz : eval 0 (arcZ : K[X]) = 1 := by simp [arcZ]
  have hs : eval 0 (starProd x.x (crossY x y c z) arcZ d) = (bridge x y-1)^d.card := by
    simp [starProd,eval_multiset_prod,Multiset.map_map,hx,hy,hz,Multiset.map_const',
      sub_eq_add_neg]
  have hn : 3*d.card ≠ 0 := by omega
  rw [darkTerm,x.Urow_rule,y.Urow_rule]
  simp [crossShadow,hs,hy,hn,crossG,hz]

lemma cross_dark_prod (x y : Arc K) (c : Row) (k w : K[X]) (s : Side) :
    eval 0 ((zeroRows s).map
      (darkTerm x.x y.x (crossY x y c z) arcZ (crossG x y c z) k w)).prod =
        ((zeroRows s).map (crossShadow x y)).prod := by
  rw [eval_multiset_prod,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun _ hd =>
    cross_dark z x y c k w (zero_size hd))

variable [CharZero K]

lemma Cross.branch (k : Cross x y c) (w : Arc K) (j : Tag) (a : x.hit j.2 → y.hit j.2) :
    Starts (x.level j.2) (crossWeight x y j.2*crossLine x z w j)
      (litTerm x.x y.x (crossY x y c z) arcZ w.x j) := by
  rw [cross_lit_rule]
  have h : Starts (x.depth j.2) (crossWeight x y j.2*crossLine x z w j)
      (crossFactor x y c z w j) := by
    by_cases e : x.hit j.2
    · simp only [Arc.depth,crossWeight,crossLine,ite_eq_left e]
      exact k.factor_start z w j e (a e)
    simp only [Arc.depth,crossWeight,crossLine,ite_eq_right e,mul_one]
    exact starts_zero (k.factor_zero z w j)
  have f : Starts (3*j.2.card) (1:K) (X^(3*j.2.card)) := ⟨1,by simp,eval_one⟩
  simpa only [one_mul,Arc.level] using f.mul h

lemma Cross.side (k : Cross x y c) (w : Arc K) (hw : w.Generic)
    (v : K[X]) (a : Follows x y s) :
    Starts (x.height s) (crossScale x y s*w.A (direct s)*crossLines x z w s)
      (ordinaryTerm x.x y.x (crossY x y c z) arcZ (crossG x y c z) v w.x s) := by
  have d : Starts (3*(direct s).card) (w.A (direct s)) (terminalProd w.x arcZ (direct s)) :=
    ⟨_,w.Urow_rule _,(w.Urow_slot hw.away _).eval⟩
  have f := starts_prod (positive s) (fun p => x.level p.2)
    (fun p => crossWeight x y p.2 * crossLine x z w p)
    (litTerm x.x y.x (crossY x y c z) arcZ w.x)
    (fun p hp => k.branch z w p (a p hp))
  rw [Multiset.prod_map_mul] at f
  have g := (d.mul f).mul (starts_zero (cross_dark_prod z x y c v w.x s))
  rw [add_zero] at g
  simp only [Arc.height,crossScale,crossLines,unpadded,Multiset.map_map,
    Function.comp_def,ordinaryTerm]
  convert g using 1
  ring

lemma Cross.lead (k : Cross x y c) (a : Follows x y s) (v : K[X]) (hv : eval 0 v = -1) :
    Starts (x.height s) (crossCommon x y s * crossTest x y z s)
      (leftState x.x y.x (crossY x y c z) arcZ (crossG x y c z) s +
        v*rightState x.x y.x (crossY x y c z) arcZ (crossG x y c z) s) := by
  have he : eval 0 (crossY x y c z ^ effective s * arcZ^Trunk.leaves s) =
      bridge x y ^ effective s := by simp [arcZ,(cross_y_slot x y c z).eval]
  have g := (k.side z x k.first 1 a).add
    (((k.side z y k.other (crossY x y c z) a).scale he).scale hv)
  unfold crossCommon crossTest leftState rightState
  convert g using 1
  linear_combination -(crossScale x y s * crossLines x z y s) * k.normal s

end D7.State
end

-- Original module D7.StateArcPair
/-!
# A second identity for an exchanged ratio

The first parameter supplies the linear factors at an unselected
centre. The second supplies them at a selected centre. The opposite
side has no factor from the ratio and contributes just its normalized
centre difference.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] (x y : Arc K) (c : Row) (z : K)

def crossTotal (s t : Side) :=
  scaledCore (n:=2) x.x y.x (crossY x y c z) arcZ (crossG x y c z) s t

variable {x y c} {s t u w : Side} {p : Tag}

lemma cross_common (x y : Arc K) (m : Window s t u w) :
    crossCommon x y s * crossCommon x y t = crossCommon x y u * crossCommon x y w := by
  have f := congrArg (fun l => (l.map x.A).prod) m.lists.1
  have k := congrArg (fun l => (l.map (crossWeight x y)).prod) m.lists.2
  have a := congrArg (fun l => (l.map (crossShadow x y)).prod)
    (regular_zero_rows m.compare m.lit m.es m.et)
  simp only [directPair,Multiset.map_add,Multiset.map_singleton,
    Multiset.prod_add,Multiset.prod_singleton] at f k a
  unfold crossCommon
  rw [mul_mul_mul_comm (crossScale x y s),mul_mul_mul_comm (crossScale x y u),f]
  unfold crossScale
  rw [mul_mul_mul_comm ((unpadded s).map (crossWeight x y)).prod,
    mul_mul_mul_comm ((unpadded u).map (crossWeight x y)).prod,k,a]

lemma Cross.nonzero (k : Cross x y c) (h : x.whole s ∨ Avoids c s) :
    crossCommon x y s ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (x.A_nonzero k.first.away _)
  · apply Multiset.prod_ne_zero
    intro e
    obtain ⟨d,hd,i⟩ := Multiset.mem_map.mp e
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hd
    unfold crossWeight at i
    split at i
    · exact x.A_nonzero k.first.away _ i
    next he => exact k.shift_ne (h.resolve_left (fun a => he (a _ hj))) hj i
  apply Multiset.prod_ne_zero
  intro e
  obtain ⟨d,_,g⟩ := Multiset.mem_map.mp e
  exact mul_ne_zero (sub_ne_zero.mpr k.transverse) (pow_ne_zero _ (sub_ne_zero.mpr k.dist)) g

lemma cross_full (y : Arc K) (hx : x.whole s) :
    crossTest x y z s = x.push z s - transferCost x y s*y.push z s := by
  have e (v : Arc K) : crossLines x z v s = v.push z s :=
    congrArg Multiset.prod (Multiset.map_congr rfl fun j hj =>
      show crossLine x z v j = _ from ite_eq_left (hx j hj))
  rw [crossTest,e,e]

lemma Cross.empty (k : Cross x y c) (a : Avoids c s) :
    crossTest x y z s = 1-transferCost x y s := by
  have e (v : Arc K) : crossLines x z v s = 1 := by
    apply Multiset.prod_eq_one
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hi
    exact ite_eq_right (a.no_hit k.first k.left hj)
  rw [crossTest,e,e,mul_one]

variable [CharZero K]

lemma Cross.join (k : Cross x y c) (h : bothLit s t) (a : Follows x y s) (b : Follows x y t) :
    Starts (x.height s+x.height t)
      (bridge x y * (crossCommon x y s * crossCommon x y t) *
        (crossTest x y z s * crossTest x y z t)) (crossTotal x y c z s t) := by
  rw [crossTotal,positive_centres _ _ _ _ _ h.1 h.2,twoJoin]
  have g := k.side z x k.first 1 a
  have he : eval 0 (crossY x y c z ^ effective s * arcZ^Trunk.leaves s) =
      bridge x y ^ effective s := by simp [arcZ,(cross_y_slot x y c z).eval]
  have j := ((k.side z y k.other (crossY x y c z) a).scale he).scale x.x_slot.eval
  have eq := (g.add j).eq (k.lead z a x.x x.x_slot.eval)
  have w := ((g.mul (k.lead z b x.x x.x_slot.eval)).add
    (j.mul (k.lead z b y.x y.x_slot.eval))).scale (cross_y_slot x y c z).eval
  rw [←add_mul,eq] at w
  unfold leftState rightState at w ⊢
  convert w using 1
  ring

lemma Split.follow (m : Split p s t u w) (k : Cross x y p.2) :
    Follows x y s ∧ Follows x y t :=
  ⟨fun i hi _ => m.whole k.other k.right i hi,
    fun _ hi h => (m.away.no_hit k.first k.left hi h).elim⟩

lemma Split.cross (m : Split p s t u w) (k : Cross x y p.2) :
    (x.push z s-transferCost x y s*y.push z s)*(1-transferCost x y t) =
    (x.push z u-transferCost x y u*y.push z u)*(1-transferCost x y w) := by
  obtain ⟨a,b⟩ := m.follow k
  obtain ⟨i,j⟩ := m.inverse.follow k
  have g := k.join z m.win.lit a b
  have d := regular_zero_rows m.win.compare m.win.lit m.win.es m.win.et
  have e := (x.common_pair m.win.lists.1 m.win.lists.2 d).1
  rw [e,cross_common _ _ m.win] at g
  have l := g.of_eq (k.join z m.win.inverse.lit i j)
    (m.win.compare.core _ _ _ _ _ (cross_rule _ _ _ _))
  have f := mul_left_cancel₀ (mul_ne_zero k.shift (mul_ne_zero
    (k.nonzero (.inl (m.inverse.whole k.first k.left))) (k.nonzero (.inr m.away')))) l
  rw [cross_full z y (m.whole k.first k.left),
    cross_full z y (m.inverse.whole k.first k.left),
    k.empty z m.away,k.empty z m.away'] at f
  exact f

end D7.State
end

-- Original module D7.StateArcFresh
/-!
# An indeterminate over the first coefficient field

The second parameter is free even over the algebraic closure used
for the first root. All coefficient comparisons below take place in
the polynomial ring of that second parameter.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K L : Type} [Field K] [Field L]

def rootForm (l : Multiset K) := (l.map fun a => X-C a).prod

lemma rootForm_inj : Function.Injective (rootForm (K:=K)) := by
  intro c d h
  simpa only [rootForm,roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots h

lemma rootForm_cons (a : K) (l : Multiset K) :
    rootForm (a ::ₘ l) = (X-C a)*rootForm l := by simp [rootForm]

lemma rootForm_mul (n : ℕ) (l : Multiset K) : rootForm (n • l) = rootForm l ^ n := by
  rw [rootForm,Multiset.map_nsmul,Multiset.prod_nsmul]
  rfl

def axes (K : Type) [Field K] (l : Row) : K[X] := rootForm (l.map Nat.cast)

lemma axes_monic (K : Type) [Field K] (l : Row) : (axes K l).Monic :=
  monic_multisetProd_X_sub_C _

lemma axes_degree (K : Type) [Field K] (l : Row) : (axes K l).natDegree = l.card := by
  rw [axes,rootForm,natDegree_multiset_prod_X_sub_C_eq_card,Multiset.card_map]

lemma axes_add (K : Type) [Field K] (l m : Row) :
    axes K (l+m) = axes K l*axes K m := by simp [axes,rootForm]

lemma axes_nsmul (K : Type) [Field K] (n : ℕ) (l : Row) :
    axes K (n • l) = axes K l^n := by rw [axes,Multiset.map_nsmul,rootForm_mul,axes]

lemma axes_inj (K : Type) [Field K] [CharZero K] : Function.Injective (axes K) := by
  intro c d e
  exact Multiset.map_injective Nat.cast_injective (rootForm_inj e)

structure Fresh (K : Type) [Field K] (y : Arc L) where
  poly : K[X] →+* L
  inj : Function.Injective poly
  axis : poly X = y.a

variable {y : Arc L} (f : Fresh K y)

def Fresh.up : K →+* L := f.poly.comp C
def Fresh.lift (x : Arc K) : Arc L := ⟨f.up x.a,f.up x.b,0,0⟩

lemma Fresh.constant (a : K) : f.poly (C a) = f.up a := rfl

lemma Fresh.read (c : Row) : f.poly (axes K c) = y.A c := by
  induction c using Multiset.induction_on with
  | empty => simp [axes,rootForm,Arc.A]
  | cons i c ih =>
    rw [axes,Multiset.map_cons,rootForm_cons,←axes,D7.HomRules.map_mul,ih,
      D7.HomRules.map_sub,f.axis,f.constant,D7.HomRules.map_natCast]
    simp [Arc.A]

lemma Fresh.lift_A (x : Arc K) (c : Row) : (f.lift x).A c = f.up (x.A c) := by
  induction c using Multiset.induction_on with
  | empty => simp [Arc.A]
  | cons i c ih =>
    unfold Arc.A at *
    rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.map_cons,Multiset.prod_cons,
      D7.HomRules.map_mul,D7.HomRules.map_sub,D7.HomRules.map_natCast]
    rfl

lemma Fresh.lift_cost (x : Arc K) (s : Side) : (f.lift x).cost s = f.up (x.cost s) := by
  rw [Arc.cost,Arc.cost,map_div₀,D7.HomRules.map_pow,f.lift_A]
  rfl

lemma Fresh.lift_push (x : Arc K) (z : K) (s : Side) :
    (f.lift x).push (f.up z) s = f.up (x.push z s) := by
  unfold Arc.push
  generalize positive s = l
  induction l using Multiset.induction_on with
  | empty => simp
  | cons j l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.map_cons,Multiset.prod_cons,
      D7.HomRules.map_mul,D7.HomRules.map_sub,D7.HomRules.map_sub,D7.HomRules.map_mul,
      D7.HomRules.map_natCast,D7.HomRules.map_natCast]
    rfl

lemma Fresh.lift_generic {x : Arc K} (h : x.Generic) : (f.lift x).Generic := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨f.up.comp g,f.up.injective.comp hg,by rw [RingHom.comp_apply,he]; rfl⟩

lemma Fresh.lift_hit {x : Arc K} {c : Row} (h : x.hit c) : (f.lift x).hit c := by
  unfold Arc.hit at *
  rw [f.lift_A,h,D7.HomRules.map_pow]
  rfl

include f in
lemma Fresh.generic [CharZero K] : y.Generic := by
  let g := algebraMap ℚ K
  refine ⟨f.poly.comp (mapRingHom g),f.inj.comp (map_injective g g.injective),?_⟩
  change f.poly (Polynomial.map g X) = _
  rw [map_X,f.axis]

abbrev NextField (K : Type) [Field K] := AlgebraicClosure (FractionRing K[X])

lemma fresh_root (K : Type) [Field K] {c : Row} (h : validRow c) :
    ∃ y : Arc (NextField K), Nonempty (Fresh K y) ∧ y.hit c := by
  let g := (algebraMap (FractionRing K[X]) (NextField K)).comp
    (algebraMap K[X] (FractionRing K[X]))
  have hg : Function.Injective g :=
    (algebraMap (FractionRing K[X]) (NextField K)).injective.comp
      (IsFractionRing.injective K[X] (FractionRing K[X]))
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (g (axes K c)) h.1
  let y : Arc (NextField K) := ⟨g X,b,0,0⟩
  let f : Fresh K y := ⟨g,hg,rfl⟩
  exact ⟨y,⟨f⟩,(f.read c).symm.trans hb.symm⟩

end D7.State
end
