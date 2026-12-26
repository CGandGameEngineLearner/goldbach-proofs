import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecSecond

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.TwoRadii
/-!
# The two-radii obstruction

Given two nonzero complex shifts of different moduli on the circle
through zero, a product with positive real sizes cannot take its value
at zero at both shifts unless all sizes equal the circle radius.
-/

noncomputable section
namespace D7.Radii

lemma strict_log {a u v : ℝ} (hu : 0<u) (huv : u<v) (hv : 0 < 1+a*v) (ha : a≠0) :
    u/v * Real.log (1+a*v) < Real.log (1+a*u) := by
  have pos : 0<v := hu.trans huv
  have ne : (1:ℝ) ≠ 1+a*v := by
    exact fun h => mul_ne_zero ha pos.ne' (by linarith)
  have h' := strictConcaveOn_log_Ioi.2 (show (1:ℝ) ∈ Set.Ioi 0 from (show (0:ℝ)<1 by norm_num))
    (show 1+a*v ∈ Set.Ioi 0 from hv) ne
    (show 0 < 1-u/v by rw [sub_pos,div_lt_one pos]; exact huv)
    (div_pos hu pos) (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,Real.log_one,
      mul_zero,zero_add] at h'
  rwa [show (1-u/v)*1 + u/v*(1+a*v) = 1+a*u by field_simp; ring] at h'

theorem two_values {I : Type} [Fintype I] {a : I → ℝ} {u v : ℝ}
    (hu : 0<u) (huv : u<v)
    (posU : ∀ i, 0 < 1+a i*u) (posV : ∀ i, 0 < 1+a i*v)
    (hU : ∏ i, (1+a i*u) = 1) (hV : ∏ i, (1+a i*v) = 1) :
    ∀ i, a i=0 := by
  intro i
  by_contra hi
  have hle (j : I) (_ : j ∈ Finset.univ) :
      u/v * Real.log (1+a j*v) ≤ Real.log (1+a j*u) := by
    by_cases h : a j=0
    · simp [h]
    exact (strict_log hu huv (posV j) h).le
  have h := Finset.sum_lt_sum hle ⟨i,Finset.mem_univ i, strict_log hu huv (posV i) hi⟩
  rw [←Finset.mul_sum, ←Real.log_prod (fun j _ => (posV j).ne'),
    ←Real.log_prod (fun j _ => (posU j).ne'),hU,hV,Real.log_one,mul_zero] at h
  exact lt_irrefl _ h

open Complex

def slope (p t : ℝ) := (p-t)/(p*t^2)

lemma ratio {p t : ℝ} {w : ℂ} (hp : 0<p) (ht : 0<t)
    (hw : normSq (w + p) = p^2) :
    1+slope p t*normSq w = normSq (w + t) / t^2 := by
  simp only [normSq_apply,add_re,add_im,ofReal_re,ofReal_im,add_zero] at hw ⊢
  unfold slope
  field_simp
  linear_combination -t * hw

lemma root_product {I : Type} [Fintype I] {p : ℝ} (t : I → ℝ) {w : ℂ}
    (hp : 0<p) (ht : ∀ i, 0<t i) (hw : normSq (w + p) = p^2)
    (eq : ∏ i, (w + (t i:ℂ)) = ∏ i, (t i:ℂ)) :
    (∀ i, 0 < 1+slope p (t i)*normSq w) ∧
    ∏ i, (1+slope p (t i)*normSq w) = 1 := by
  have hn : ∏ i, (t i:ℂ) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => ofReal_ne_zero.mpr (ht i).ne')
  constructor
  · intro i
    have nz := Finset.prod_ne_zero_iff.mp (eq ▸ hn : ∏ i, (w+(t i:ℂ)) ≠ 0)
      i (Finset.mem_univ _)
    rw [ratio hp (ht i) hw]
    exact div_pos (normSq_pos.mpr nz) (pow_pos (ht i) 2)
  · simp_rw [fun i => ratio hp (ht i) hw]
    rw [Finset.prod_div_distrib,←map_prod,eq,map_prod]
    simp only [normSq_ofReal,←pow_two]
    exact div_self (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (ht i).ne'))

theorem uniform {I : Type} [Fintype I] {p : ℝ} (t : I → ℝ) {w z : ℂ}
    (hp : 0<p) (ht : ∀ i, 0<t i) (hw : normSq (w + p) = p^2)
    (hz : normSq (z + p) = p^2) (wn : w≠0) (zn : z≠0)
    (different : normSq w ≠ normSq z)
    (ew : ∏ i, (w + (t i:ℂ)) = ∏ i, (t i:ℂ))
    (ez : ∏ i, (z + (t i:ℂ)) = ∏ i, (t i:ℂ)) : ∀ i, t i=p := by
  obtain ⟨pw,w0⟩ := root_product t hp ht hw ew
  obtain ⟨pz,z0⟩ := root_product t hp ht hz ez
  have zero : ∀ i, slope p (t i)=0 := by
    rcases different.lt_or_gt with l|l
    · exact two_values (a:=fun i => slope p (t i)) (normSq_pos.mpr wn) l pw pz w0 z0
    · exact two_values (a:=fun i => slope p (t i)) (normSq_pos.mpr zn) l pz pw z0 w0
  intro i
  have e := zero i
  unfold slope at e
  have h := ht i
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right (by positivity))).symm

end D7.Radii
end

-- Original module D7.Uniform
section
/-!
# Uniform profiles

For the orders three and four that survive the first bounds, write
d = m - h. Then 0 < 2d < m. The first two powers of a primitive root
give two different, uncancelled radii in the cross equation. This
proves the uniform-side implication without a choice of test points
as part of its hypotheses.
-/

open Complex
namespace D7.Uniform

lemma different {m : ℕ} (hm : 4 ≤ m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (hz : normSq ζ = 1) : normSq (ζ-1) ≠ normSq (ζ^2-1) := by
  intro he
  rw [show ζ^2-1=(ζ-1)*(ζ+1) by ring, map_mul] at he
  have hne : normSq (ζ-1) ≠ 0 :=
    (normSq_pos.mpr (sub_ne_zero.mpr (hζ.ne_one (by omega)))).ne'
  have hp : normSq (ζ+1)=1 := mul_left_cancel₀ hne (he.symm.trans (mul_one _).symm)
  have hy := mul_conj (ζ+1)
  rw [map_add,map_one,hp,ofReal_one] at hy
  have hx := mul_conj ζ
  rw [hz,ofReal_one] at hx
  have hu : ζ^2+ζ+1=0 := by linear_combination ζ*hy - (ζ+1)*hx
  apply hζ.pow_ne_one_of_pos_of_lt (l:=3) (by decide) (by omega)
  linear_combination (ζ-1)*hu

variable {I : Type} [Fintype I]

def cross {m d : ℕ} (p : ℝ) (t : I → ℝ) (Z : ℂ → ℂ) : Prop :=
  ∀ w : ℂ, ((w+p)^d-(p:ℂ)^d) * ((∏ i, (w+(t i:ℂ))) - ∏ i, (t i:ℂ)) =
    ((w+p)^m-(p:ℂ)^m)* Z w

lemma at_shift {m d : ℕ} {p : ℝ} (hp : 0<p) {t : I → ℝ} {Z : ℂ → ℂ}
    (hc : cross (m:=m) (d:=d) p t Z) {z : ℂ} (hm : z^m=1) (hd : z^d≠1)
    (hn : normSq z = 1) (hz : z ≠ 1) :
    normSq (p*(z-1)+p) = p^2 ∧ (p:ℂ)*(z-1) ≠ 0 ∧
    ∏ i, ((p:ℂ)*(z-1)+(t i:ℂ)) = ∏ i, (t i:ℂ) := by
  have hp' := ofReal_ne_zero.mpr hp.ne'
  have eq : p*(z-1)+p = (p:ℂ)*z := by ring
  refine ⟨?_,mul_ne_zero hp' (sub_ne_zero.mpr hz),?_⟩
  · rw [eq,map_mul,hn,mul_one,normSq_ofReal,pow_two]
  have e := hc (p*(z-1))
  rw [eq,mul_pow,mul_pow,hm,mul_one,sub_self,zero_mul] at e
  have hne : (p:ℂ)^d * z^d - (p:ℂ)^d ≠ 0 := by
    rw [←mul_sub_one]
    exact mul_ne_zero (pow_ne_zero d hp') (sub_ne_zero.mpr hd)
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hne)

theorem collapse {m d : ℕ} (hm : 4≤m) (hd : 0<d) (hs : 2*d<m)
    {p : ℝ} (hp : 0<p) {t : I → ℝ} (ht : ∀ i, 0<t i) {Z : ℂ → ℂ}
    (hc : cross (m:=m) (d:=d) p t Z) : ∀ i, t i=p := by
  have h0 : m≠0 := by omega
  let ζ := exp (2 * Real.pi * Complex.I / (m:ℂ))
  have hζ : IsPrimitiveRoot ζ m := isPrimitiveRoot_exp m h0
  have hn : normSq ζ=1 := by
    rw [normSq_eq_norm_sq,norm_eq_one_of_pow_eq_one hζ.pow_eq_one h0,one_pow]
  have nd := hζ.pow_ne_one_of_pos_of_lt (l:=d) hd.ne' (by omega)
  obtain ⟨hw,wn,ew⟩ := at_shift hp hc hζ.pow_eq_one nd hn (hζ.ne_one (by omega))
  have nd' : (ζ^2)^d ≠ 1 := by
    rw [←pow_mul]
    exact hζ.pow_ne_one_of_pos_of_lt (by omega) hs
  have he : (ζ^2)^m=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
  obtain ⟨hz,zn,ez⟩ := at_shift hp hc he nd' (by rw [map_pow,hn,one_pow])
    (hζ.pow_ne_one_of_pos_of_lt (by decide) (by omega))
  apply D7.Radii.uniform t hp ht hw hz wn zn _ ew ez
  rw [map_mul,map_mul]
  intro heq
  exact different hm hζ hn (mul_left_cancel₀
    (normSq_pos.mpr (ofReal_ne_zero.mpr hp.ne')).ne' heq)

theorem low_orders {m h : ℕ} (hh : h=3 ∨ h=4) (hm : h<m) (hl : m≤2*h-1)
    {p : ℝ} (hp : 0<p) {t : I → ℝ} (ht : ∀ i, 0<t i) {Z : ℂ → ℂ}
    (hc : cross (m:=m) (d:=m-h) p t Z) : ∀ i, t i=p :=
  collapse (by omega) (by omega) (by omega) hp ht hc

end D7.Uniform
end

-- Original module D7.RowRecNarrow
/-!
# The unique moving size and its two independent flags

The combined entry at the distinguished size may cancel. The separate
activity flag on the larger side is retained even when this happens.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def movingSide (A U : Side) (h : ℕ) := moving (profile A) (differences A U h)

structure Narrow (A B U V : Side) (h p : ℕ) : Prop where
  data : DifferentData A B U V
  order : ChangeOrder A B U V h
  weak : Weak (A+B) (U+V)
  range : h=2 ∨ h=3 ∨ h=4
  second : h=2 → A.card≤5
  higher : h=3 ∨ h=4 → A.card≤2*h-1
  single : movingSide A U h={p}
  rank : rho (differences A U h) (differences B V h)=1
  small : ∀ q, q≠p → (profile A).count q<h

variable {A B U V : Side} {h p : ℕ}

theorem DifferentData.narrow (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) : ∃ p, Narrow A B U V h p := by
  have lower := o.lower
  have upper := e.exclude_high o data
  have w := e.family o
  rcases (show h=2 ∨ h=3 ∨ h=4 by omega) with rfl|high
  · obtain ⟨lim,⟨q,hq,count⟩,one⟩ := e.order_two o data
    refine ⟨q,e,o,data,Or.inl rfl,fun _ => lim,by omega,hq,one,?_⟩
    intro r ne
    have cost := pair_count_upper (profile A) ne
    rw [profile_card] at cost
    omega
  · obtain ⟨lim,⟨q,hq⟩,one⟩ := e.orders_three_four o data high
    refine ⟨q,e,o,data,Or.inr high,by omega,fun _ => lim,hq,one,?_⟩
    intro r ne
    have hq' : q∈moving (profile A) (differences A U h) := by rw [hq]; simp
    have price := moving_cost (fun z => (w.valid z).left) hq'
    have cost := pair_count_upper (profile A) ne
    rw [profile_card] at cost
    omega

lemma Narrow.onLeft (e : Narrow A B U V h p) : p∈movingSide A U h := by
  rw [e.single]; simp

lemma Narrow.cost (e : Narrow A B U V h p) : h≤(profile A).count p :=
  moving_cost (fun z => (e.data.relation e.order z).left) e.onLeft

lemma Narrow.first_zero (e : Narrow A B U V h p) {q : ℕ} (ne : q≠p) (z : Vector) :
    differences A U h z q=0 :=
  (e.data.relation e.order z).left q (e.small q ne)

lemma Narrow.outside (e : Narrow A B U V h p) {q : ℕ} (ne : q≠p) :
    q∈totalSizes A B U V h ↔ q∈movingSide B V h := by
  constructor
  · intro hm
    exact ((e.data.family e.order).moving_cases hm).resolve_left (by
      change q∉movingSide A U h
      rw [e.single,Finset.mem_singleton]
      exact ne)
  · intro hm
    obtain ⟨h₁,z,hz⟩ := moving_mem.mp hm
    exact moving_mem.mpr ⟨Multiset.mem_add.mpr (Or.inr h₁),z,
      by rw [Pi.add_apply,Pi.add_apply,e.first_zero ne z,zero_add]; exact hz⟩

lemma Narrow.cancellation (e : Narrow A B U V h p)
    (off : p∉totalSizes A B U V h) : p∈movingSide B V h := by
  obtain ⟨ha,z,hz⟩ := moving_mem.mp e.onLeft
  have hn : differences B V h z p≠0 := by
    intro h₀
    exact off (moving_mem.mpr ⟨Multiset.mem_add.mpr (Or.inl ha),z,
      by rw [Pi.add_apply,Pi.add_apply,h₀,add_zero]; exact hz⟩)
  have ge : h≤(profile B).count p :=
    le_of_not_gt (fun lt => hn ((e.data.relation e.order z).right p lt))
  exact moving_mem.mpr ⟨Multiset.count_pos.mp ((e.data.sizes e.order).pos.trans_le ge),z,hn⟩

def remaining (B V : Side) (h p : ℕ) := (movingSide B V h).erase p

lemma Narrow.same_remaining (e : Narrow A B U V h p) :
    remaining B V h p=(totalSizes A B U V h).erase p := by
  ext q
  rw [remaining,Finset.mem_erase,Finset.mem_erase]
  by_cases ne : q=p
  · simp [ne]
  · rw [e.outside ne]

lemma Narrow.min_size (e : Narrow A B U V h p) {q : ℕ} (hq : q∈remaining B V h p) :
    minimumRows h≤(profile B).count q := by
  obtain ⟨ne,hq'⟩ := Finset.mem_erase.mp hq
  have known := short_group e.data.left e.order.lowA (e.small q ne)
  exact isolated_minimum e.order.lower e.data.positiveB e.data.right e.order.lowB
    e.weak.flip known hq'

def mark (S : Finset ℕ) (p : ℕ) : ℕ := if p∈S then 1 else 0

lemma mark_mem {S : Finset ℕ} : mark S p=1 ↔ p∈S := by simp [mark]
lemma mark_zero {S : Finset ℕ} : mark S p=0 ↔ p∉S := by simp [mark]
lemma mark_bound (S : Finset ℕ) (p : ℕ) : mark S p≤1 := by unfold mark; split <;> decide

lemma card_mark (S : Finset ℕ) (p : ℕ) : (S.erase p).card+mark S p=S.card := by
  by_cases hp : p∈S
  · rw [mark_mem.mpr hp,Finset.card_erase_add_one hp]
  · rw [mark_zero.mpr hp,Finset.erase_eq_of_notMem hp,add_zero]

end D7.RowRec
end

-- Original module D7.RowRecFeasible
/-!
# Feeding the finite profile cases

The multiplicity list, the spare count, and both flags are computed from
the actual two sides. The feasibility constraints therefore carry no
unstated witness about which sizes changed.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def copies (B V : Side) (h p : ℕ) : List ℕ :=
  (remaining B V h p).toList.map fun q => (profile B).count q

def unused (B V : Side) (h p : ℕ) :=
  B.card-((profile B).count p+(copies B V h p).sum)

lemma copies_length (B V : Side) (h p : ℕ) :
    (copies B V h p).length=(remaining B V h p).card := by
  rw [copies,List.length_map,Finset.length_toList]

lemma copies_sum (B V : Side) (h p : ℕ) :
    (copies B V h p).sum=∑ q ∈ remaining B V h p, (profile B).count q := by
  rw [copies,←Multiset.sum_coe,←Multiset.map_coe,Finset.coe_toList]
  rfl

lemma copies_count (B V : Side) (h p k : ℕ) :
    (copies B V h p).count k =
      ((remaining B V h p).filter fun q => (profile B).count q=k).card := by
  rw [copies,←Multiset.coe_count,←Multiset.map_coe,Finset.coe_toList,Multiset.count_map]
  have e : (fun q => k=(profile B).count q) = (fun q => (profile B).count q=k) := by
    funext q; exact propext eq_comm
  simp only [e]
  rfl

lemma copies_total (B V : Side) (h p : ℕ) :
    (profile B).count p+(copies B V h p).sum+unused B V h p=B.card := by
  unfold unused
  apply Nat.add_sub_of_le
  have le := subset_cost (profile B) (insert p (remaining B V h p))
  rw [Finset.sum_insert (by simp [remaining] : p∉remaining B V h p),profile_card] at le
  rwa [copies_sum]

variable {A B U V : Side} {h p : ℕ}

lemma Narrow.copy_min (e : Narrow A B U V h p) :
    ∀ x∈copies B V h p, minimumRows h≤x := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  exact e.min_size (Finset.mem_toList.mp hq)

lemma Narrow.total_count (e : Narrow A B U V h p) :
    (copies B V h p).length+mark (totalSizes A B U V h) p=(totalSizes A B U V h).card := by
  rw [copies_length,e.same_remaining,card_mark]

lemma Narrow.copy_cost (e : Narrow A B U V h p) :
    B.card≤h*((copies B V h p).length+mark (movingSide B V h) p)+(A.card-1) := by
  rw [copies_length,remaining,card_mark]
  have hb := (e.data.budgets e.order).2.2
  rw [e.rank] at hb
  unfold movingSide
  omega

def tripleSet (B V : Side) (p : ℕ) :=
  (remaining B V 2 p).filter fun q => (profile B).count q=3

lemma Narrow.others_triple (e : Narrow A B U V 2 p) :
    tripleSet B V p ⊆ totalSizes A B U V 2 ∧ ∀ q∈tripleSet B V p, tripleAt A B q := by
  constructor
  · intro q hq
    have hm := (Finset.mem_filter.mp hq).1
    rw [e.same_remaining] at hm
    exact Finset.mem_of_mem_erase hm
  · intro q hq
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hq
    exact Or.inr ⟨hc,(e.small q (Finset.mem_erase.mp hm).1).le⟩

theorem Narrow.feasible (e : Narrow A B U V h p) :
    Profiles.Feasible h (minimumRows h) A.card ((profile A).count p) ((profile B).count p)
      (mark (movingSide B V h) p) (mark (totalSizes A B U V h) p)
      (unused B V h p) (copies B V h p) := by
  have lim (hr : mark (totalSizes A B U V h) p=1) :=
    e.data.initial_bound e.order e.weak p (mark_mem.mp hr) (Or.inr e.rank)
  refine ⟨e.order.upper,e.cost,(Multiset.count_le_card _ _).trans (profile_card A).le,
    mark_bound _ _,mark_bound _ _,?_,?_,?_,?_,?_,e.copy_min,?_,?_,?_,?_,?_,?_⟩
  · intro hr
    exact mark_mem.mpr (e.cancellation (mark_zero.mp hr))
  · intro hg
    exact moving_cost (fun z => (e.data.relation e.order z).right) (mark_mem.mp hg)
  · intro hr
    simpa only [group_card] using! (lim hr).1 e.onLeft
  · intro hr hg
    simpa only [group_card] using! (lim hr).2 (mark_mem.mp hg)
  · intro _ hg low
    have off := group_identified e.data.right e.order.lowB (e.data.sizes e.order).pos
      low (mark_zero.mp hg)
    exact isolated_minimum e.order.lower e.data.positiveA e.data.left e.order.lowA e.weak off e.onLeft
  · rw [e.total_count,←e.rank]
    exact (e.data.budgets e.order).2.1
  · rw [copies_total]; exact e.copy_cost
  · rw [copies_total]; exact e.data.ordered
  · intro hc hp
    rw [e.total_count] at hc
    have he := e.data.no_extra e.order hc p
    rw [group_card,group_card] at he
    exact he.resolve_left (not_le.mpr hp)
  · rintro rfl
    rw [copies_count]
    exact e.data.all_triples e.order e.weak _ e.others_triple.1 e.rank e.others_triple.2
  · rintro rfl ha hr _ hb
    rw [copies_count]
    have co := e.data.all_triples e.order e.weak (insert p (tripleSet B V p))
      (Finset.insert_subset (mark_mem.mp hr) e.others_triple.1) e.rank (by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl|hm
        · exact Or.inl ⟨ha,hb⟩
        · exact e.others_triple.2 _ hm)
    rw [Finset.card_insert_of_notMem (by simp [tripleSet,remaining] : p∉tripleSet B V p)] at co
    change (tripleSet B V p).card≤1
    omega

end D7.RowRec
end

-- Original module D7.RowRecFlow
/-!
# The distinguished fraction and the full-cost comparison

After cancelling the nonzero scalar at the unique moving position,
the numerator is exactly the quotient obtained by deleting h copies.
At full cost, the common factor U can be cancelled directly in the
cross equation. No extra coprimality hypothesis is required.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

def Flow (D N Q U : Poly) : Prop :=
  U.Monic ∧ eval 0 Q≠0 ∧ U ∣ Q ∧ ∃ j : ℚ, ∃ Z : Poly, U ∣ Z ∧
    N*(Q-C (eval 0 Q))=D*(C (eval 0 Q*j)-Z)

def Forced (D N Q U : Poly) : Prop :=
  D ∣ Q-C (eval 0 Q) ∧ ∃ c : ℚ, c≠0 ∧ U=D+C c*N

variable {D N Q U : Poly}

lemma Flow.cancel {R : Poly} (e : Flow (R*D) (R*N) Q U) (hr : R≠0) : Flow D N Q U := by
  obtain ⟨h₁,h₂,h₃,j,Z,h₄,h₅⟩ := e
  rw [mul_assoc,mul_assoc,mul_right_inj' hr] at h₅
  exact ⟨h₁,h₂,h₃,j,Z,h₄,h₅⟩

lemma Flow.short (e : Flow D N Q U) (hd : D.Monic) (hn : N ≠ 0) (lt : N.natDegree<D.natDegree) :
    U.natDegree≤D.natDegree := by
  obtain ⟨_,hb,hq,_,_,hz,h⟩ := e
  exact Low.cost_bound hd hn lt hb hq hz h

lemma Flow.unit (e : Flow D 1 Q U) : D ∣ Q-C (eval 0 Q) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := e
  rw [one_mul] at h
  exact ⟨_,h⟩

theorem Flow.full (e : Flow D N Q U) (hd : D.Monic) (hn : N ≠ 0)
    (lt : N.natDegree<D.natDegree) (deg : U.natDegree=D.natDegree) : Forced D N Q U := by
  obtain ⟨hu,hb,hq,j,Z,hz,h⟩ := e
  have hlow := Low.projected_nonzero hd hn lt j
  have hdeg := Low.projected_degree lt j
  have htop := Low.projected_leading hd lt j
  obtain ⟨p,hp⟩ := Low.projected_divisibility hb hq hz h
  rw [hp] at hlow hdeg htop
  have hp₀ := right_ne_zero_of_mul hlow
  rw [natDegree_mul hu.ne_zero hp₀,deg] at hdeg
  have hconst := eq_C_of_natDegree_eq_zero (p:=p) (by omega)
  rw [hconst,coeff_mul_C,←deg,hu.coeff_natDegree,one_mul] at htop
  rw [hconst,htop] at hp
  have hj : j≠0 := by
    intro eq
    rw [eq,map_zero,zero_mul,add_zero,mul_zero] at hp
    exact hn hp
  constructor
  · obtain ⟨R,hR⟩ := dvd_sub (dvd_mul_of_dvd_right hq (C j)) hz
    have he : C j*(Q-C (eval 0 Q))=D*R := by
      apply mul_left_cancel₀ hu.ne_zero
      rw [map_mul] at h
      linear_combination h - (Q-C (eval 0 Q))*hp + D*hR
    exact (Low.constant_unit hj).dvd_mul_left.mp ⟨_,he⟩
  · refine ⟨j⁻¹,inv_ne_zero hj,?_⟩
    have hh : C j⁻¹*C j=(1:Poly) := by rw [←map_mul,inv_mul_cancel₀ hj,map_one]
    linear_combination -C j⁻¹*hp + (D-U)*hh

variable {A B W V : Side} {h p : ℕ}

def unusedPolynomial (B V : Side) (h : ℕ) :=
  residual (profile B) h (movingSide B V h)

lemma Narrow.residual_cost (e : Narrow A B W V h p) :
    ∀ q∈movingSide B V h, h≤(profile B).count q :=
  fun _ hq => moving_cost (fun z => (e.data.relation e.order z).right) hq

lemma Narrow.unused_eq (e : Narrow A B W V h p) :
    unusedPolynomial B V h * (∏ q ∈ movingSide B V h, lin q^h) = base (profile B) :=
  residual_factor (moving_sub _ _) e.residual_cost

lemma Narrow.unused_degree (e : Narrow A B W V h p) :
    (unusedPolynomial B V h).natDegree+h*((copies B V h p).length+mark (movingSide B V h) p)=B.card := by
  rw [copies_length,remaining,card_mark,←profile_card B]
  exact residual_degree (moving_sub _ _) e.residual_cost

lemma Narrow.single_column (e : Narrow A B W V h p) (z : Vector) :
    column (profile A) h (differences A W h z) =
      C (differences A W h z p)*kernel (profile A) h p := by
  rw [column,Finset.sum_eq_single_of_mem p (Multiset.mem_toFinset.mpr (moving_mem.mp e.onLeft).1)]
  intro q _ ne
  rw [e.first_zero ne z,map_zero,zero_mul]

theorem Narrow.flow (e : Narrow A B W V h p) :
    Flow (base (profile A)).divX (kernel (profile A) h p).divX
      (base (profile B)) (unusedPolynomial B V h) := by
  obtain ⟨_,z,hn⟩ := moving_mem.mp e.onLeft
  let a := differences A W h z p
  let g := differences B V h z
  let b := eval 0 (base (profile B))
  have he := Relation.cleared (e.data.sizes e.order) (e.data.relation e.order z)
  change (column (profile A) h (differences A W h z)).divX *
      (base (profile B)-C b)=(base (profile A)).divX *
      (C (b*offset (profile B) h g)-column (profile B) h g) at he
  rw [e.single_column z,divX_C_mul] at he
  have hu : unusedPolynomial B V h ∣ column (profile B) h g := by
    apply residual_divides (moving_sub _ _) e.residual_cost
    intro q off
    by_contra bad
    have hc : h≤(profile B).count q :=
      le_of_not_gt (fun lt => bad ((e.data.relation e.order z).right q lt))
    exact off (moving_mem.mpr ⟨Multiset.count_pos.mp ((e.data.sizes e.order).pos.trans_le hc),z,bad⟩)
  refine ⟨residual_monic _ _ _,base_at_zero e.data.positiveB,⟨_,e.unused_eq.symm⟩,
    a⁻¹*offset (profile B) h g,C a⁻¹*column (profile B) h g,dvd_mul_of_dvd_right hu _,?_⟩
  have ha : C a⁻¹*C a=(1:Poly) := by rw [←map_mul,inv_mul_cancel₀ hn,map_one]
  change (kernel (profile A) h p).divX * (base (profile B)-C b) =
    (base (profile A)).divX*(C (b*(a⁻¹*offset (profile B) h g))-C a⁻¹*column (profile B) h g)
  change C a * (kernel (profile A) h p).divX * _ = _ at he
  simp only [map_mul] at he ⊢
  linear_combination C a⁻¹*he - (kernel (profile A) h p).divX*(base (profile B)-C b)*ha

end D7.RowRec
end

-- Original module D7.RowRecUniform
/-!
# Excluding a uniform shorter profile in orders three and four

The two-radii identity is obtained by evaluating the cleared comparison
at complex points. Every entry of the larger profile occurs with its
actual multiplicity in the product.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

variable {L M : Multiset ℕ} {h p : ℕ} {U : Poly}

lemma uniform_base (hL : L.count p=L.card) : base L=lin p^L.card := by
  have ho : others L p=0 := Multiset.filter_eq_nil.mpr
    (fun q hq => not_not.mpr (Multiset.count_eq_card.mp hL q hq).symm)
  rw [base_split L p,ho,hL,show base 0=1 by simp [base,product],mul_one]

lemma uniform_kernel (hL : L.count p=L.card) (hh : h≤L.card) :
    kernel L h p=lin p^(L.card-h) := by
  apply kernel_top (hh.trans hL.ge)
  rw [uniform_base hL,←pow_add,Nat.add_sub_of_le hh]

def atComplex (w : ℂ) : Poly →+* ℂ :=
  (evalRingHom w).comp (mapRingHom (Rat.castHom ℂ))

lemma complex_lin (w : ℂ) (p : ℕ) : atComplex w (lin p)=w+p := by
  change eval w ((lin p).map (Rat.castHom ℂ))=_
  rw [lin,Polynomial.map_add,map_X,map_C,eval_add,eval_X,eval_C]
  exact congrArg (w+·) (Rat.cast_natCast p)

lemma complex_const (w : ℂ) (P : Poly) : atComplex w (C (eval 0 P)) = atComplex 0 P := by
  change eval w ((C (eval 0 P)).map (Rat.castHom ℂ))=eval 0 (P.map (Rat.castHom ℂ))
  rw [map_C,eval_C,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,coeff_map]

lemma complex_base (w : ℂ) (M : Multiset ℕ) :
    atComplex w (base M)=∏ i : Fin M.toList.length, (w+(M.toList.get i:ℂ)) := by
  have h : M=↑(List.ofFn M.toList.get) := by rw [List.ofFn_get,Multiset.coe_toList]
  have e : base M=(M.map lin).prod := by rw [base,product,Multiset.map_map]; rfl
  rw [e,D7.HomRules.map_multiset_prod,Multiset.map_map]
  conv_lhs => rw [h,Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  exact complex_lin w _

lemma force_uniform (ord : h=3 ∨ h=4) (lower : h<L.card) (upper : L.card≤2*h-1)
    (pos : 0<p) (positive : ∀ q∈M, 0<q) (hL : L.count p=L.card)
    (e : Flow (base L).divX (kernel L h p).divX (base M) U) :
    ∀ q∈M, p=q := by
  obtain ⟨_,_,_,j,Z,_,he⟩ := e
  let R := C (eval 0 (base M)*j)-Z
  have eq : (kernel L h p-C (eval 0 (kernel L h p)))*(base M-C (eval 0 (base M))) =
      (base L-C (eval 0 (base L)))*R := by
    rw [←undiv (kernel L h p),←undiv (base L)]
    unfold R
    linear_combination X*he
  let t := fun i : Fin M.toList.length => (M.toList.get i:ℝ)
  have ht (i) : 0<t i := Nat.cast_pos.mpr
    (positive _ (Multiset.mem_toList.mp (List.get_mem _ _)))
  have hc : Uniform.cross (m:=L.card) (d:=L.card-h) (p:ℝ) t (fun w => atComplex w R) := by
    intro w
    have ew := congrArg (atComplex w) eq
    rw [uniform_kernel hL lower.le,uniform_base hL] at ew
    simp only [map_mul,map_sub,complex_const,map_pow,complex_lin,complex_base,zero_add] at ew
    simpa only [t,Complex.ofReal_natCast] using ew
  have all := Uniform.low_orders ord lower upper (Nat.cast_pos.mpr pos) ht hc
  intro q hq
  have hm : q ∈ List.ofFn M.toList.get := by rw [List.ofFn_get]; exact Multiset.mem_toList.mpr hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
  exact Nat.cast_injective (R:=ℝ) (all i).symm

variable {A B W V : Side}

theorem Narrow.not_uniform (e : Narrow A B W V h p) (ord : h=3 ∨ h=4) :
    (profile A).count p≠A.card := by
  intro hA
  rw [←profile_card A] at hA
  have pos := e.data.positiveA p (moving_mem.mp e.onLeft).1
  have hB := force_uniform ord (by rw [profile_card]; exact e.order.upper)
    (by rw [profile_card]; exact e.higher ord) pos e.data.positiveB hA e.flow
  have sub : totalSizes A B W V h ⊆ {p} := by
    intro q hq
    rw [Finset.mem_singleton]
    exact ((Multiset.mem_add.mp (moving_mem.mp hq).1).elim
      (Multiset.count_eq_card.mp hA q) (hB q)).symm
  have small := Finset.card_le_card sub
  rw [Finset.card_singleton] at small
  have hc := (e.data.budgets e.order).2.1
  change A.card-h+rho (differences A W h) (differences B V h) ≤ (totalSizes A B W V h).card at hc
  rw [e.rank] at hc
  have := e.order.upper
  omega

theorem Narrow.not_three (e : Narrow A B W V 3 p) : False :=
  e.not_uniform (Or.inl rfl) (Profiles.third e.feasible (e.higher (Or.inl rfl))).1

end D7.RowRec
end

-- Original module D7.RowRecScale
/-!
# Normalization by the distinguished size

The map P(v) ↦ a^(-n)P(av) is indexed by the assigned degree.
Multiplication adds the indices; deletion of the constant lowers the
index by one. Therefore the full-cost relation survives normalization.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def scale (a : ℚ) (n : ℕ) (P : Poly) : Poly := C ((a^n)⁻¹)*P.comp (C a*X)

lemma scale_mul (a : ℚ) (n m : ℕ) (P Q : Poly) :
    scale a (n+m) (P*Q)=scale a n P*scale a m Q := by
  simp only [scale,mul_comp,pow_add,mul_inv_rev,map_mul]
  ring

lemma scale_pow (a : ℚ) (n m : ℕ) (P : Poly) :
    scale a (n*m) (P^n)=(scale a m P)^n := by
  simp only [scale,pow_comp,mul_pow,←map_pow,inv_pow,←pow_mul,Nat.mul_comm n m]

lemma scale_lin (a : ℚ) (ha : a≠0) (p : ℕ) :
    scale a 1 (lin p)=Low.lin ((p:ℚ)/a) := by
  rw [scale,lin,Low.lin,add_comp,X_comp,C_comp,pow_one,mul_add,←mul_assoc,
    ←map_mul,inv_mul_cancel₀ ha,map_one,one_mul,←map_mul,div_eq_inv_mul]

lemma scale_lin_pow (a : ℚ) (ha : a≠0) (p k : ℕ) :
    scale a k (lin p^k)=Low.lin ((p:ℚ)/a)^k := by
  have h := scale_pow a k 1 (lin p)
  rwa [Nat.mul_one,scale_lin a ha p] at h

lemma scale_X (a : ℚ) (ha : a≠0) : scale a 1 X=X := by
  rw [scale,pow_one,X_comp,←mul_assoc,←map_mul,inv_mul_cancel₀ ha,map_one,one_mul]

lemma scale_sub (a : ℚ) (n : ℕ) (P : Poly) :
    scale a n (P-C (eval 0 P))=scale a n P-C (eval 0 (scale a n P)) := by
  simp [scale,sub_comp,mul_sub,eval_mul,eval_comp]

lemma scale_div (a : ℚ) (ha : a≠0) (n : ℕ) (P : Poly) :
    scale a n P.divX=(scale a (n+1) P).divX := by
  apply mul_right_cancel₀ (show (X:Poly)≠0 from X_ne_zero)
  rw [undiv,←scale_sub,←undiv P,scale_mul,scale_X a ha]

lemma scale_dvd {D Q : Poly} (h : D ∣ Q-C (eval 0 Q))
    (a : ℚ) (ha : a≠0) (n d : ℕ) :
    scale a n D ∣ scale a d Q-C (eval 0 (scale a d Q)) := by
  rw [←scale_sub,scale,scale]
  obtain ⟨R,he⟩ := h
  rw [he,mul_comp]
  have h₀ : C (a^n)⁻¹*C (a^n)=(1:Poly) := by
    rw [←map_mul,inv_mul_cancel₀ (pow_ne_zero n ha),map_one]
  refine ⟨C (a^n)*C (a^d)⁻¹*R.comp (C a*X),?_⟩
  linear_combination -C (a^d)⁻¹*D.comp (C a*X)*R.comp (C a*X)*h₀

lemma Forced.normalized {D N Q U : Poly} (e : Forced D N Q U)
    (a : ℚ) (ha : a≠0) (n m d : ℕ) :
    Forced (scale a n D) (scale a m N) (scale a d Q) (scale a n U) := by
  obtain ⟨h,c,hc,eq⟩ := e
  refine ⟨scale_dvd h a ha n d,(a^n)⁻¹*c*a^m,mul_ne_zero
    (mul_ne_zero (inv_ne_zero (pow_ne_zero n ha)) hc) (pow_ne_zero m ha),?_⟩
  have h₀ : C (a^m)*C (a^m)⁻¹=(1:Poly) := by
    rw [←map_mul,mul_inv_cancel₀ (pow_ne_zero m ha),map_one]
  rw [eq,scale,scale,scale,add_comp,mul_comp,C_comp,map_mul,map_mul]
  linear_combination -C (a^n)⁻¹*C c*N.comp (C a*X)*h₀

lemma scale_unit (a : ℚ) (ha : a≠0) (n : ℕ) (P : Poly) :
    scale a n (P+C (a^n))=scale a n P+1 := by
  rw [scale,scale,add_comp,C_comp,mul_add,←map_mul,inv_mul_cancel₀ (pow_ne_zero n ha),map_one]

end D7.RowRec
end

-- Original module D7.RowRecBook
/-!
# Reading factors from the multiplicity list

Separate the distinguished size, the other moving sizes, and every
remaining copy. No disjointness between the two original profiles is
assumed. A spare factor can be the distinguished size itself.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

def outside (L : Multiset ℕ) (S : Finset ℕ) := L.filter fun p => p∉S

lemma factor_subset (L : Multiset ℕ) (S : Finset ℕ) :
    base L=(∏ p ∈ S, lin p^L.count p)*base (outside L S) := by
  let K := S∪L.toFinset
  let T := K.filter (fun p => p∉S)
  have sub : S ⊆ K := Finset.subset_union_left
  have ht : ∀ p∈outside L S, p∈T := by
    intro p hp
    obtain ⟨hm,hn⟩ := Multiset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr (Multiset.mem_toFinset.mpr hm)),hn⟩
  have he := Finset.prod_filter_mul_prod_filter_not (s:=K) (fun p => p∈S) (fun p => lin p^L.count p)
  rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub] at he
  rw [base_on L K (fun _ hp => Finset.mem_union.mpr (Or.inr (Multiset.mem_toFinset.mpr hp))),
    ←he,base_on _ T ht]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [outside,Multiset.count_filter,ite_eq_left (Finset.mem_filter.mp hp).2]

lemma outside_card (L : Multiset ℕ) (S : Finset ℕ) :
    (∑ p ∈ S, L.count p)+(outside L S).card=L.card := by
  have hm : (∏ p ∈ S,lin p^L.count p).Monic :=
    monic_prod_of_monic _ _ (fun p _ => (monic_X_add_C (p:ℚ)).pow _)
  have h := congrArg natDegree (factor_subset L S)
  rw [hm.natDegree_mul (base_monic _),base_degree,base_degree,
    natDegree_prod_of_monic S (fun p => lin p^L.count p)
      (fun p _ => (monic_X_add_C (p:ℚ)).pow _)] at h
  simpa only [lin,natDegree_pow,natDegree_X_add_C,mul_one] using h.symm

def extra (B V : Side) (h p : ℕ) := outside (profile B) (insert p (remaining B V h p))

lemma extra_card (B V : Side) (h p : ℕ) : (extra B V h p).card=unused B V h p := by
  have hc := outside_card (profile B) (insert p (remaining B V h p))
  rw [Finset.sum_insert (by simp [remaining] : p∉remaining B V h p),←copies_sum,
    profile_card,←extra] at hc
  have := copies_total B V h p
  omega

lemma larger_base (B V : Side) (h p : ℕ) :
    base (profile B)=lin p^((profile B).count p)*
      (∏ q ∈ remaining B V h p, lin q^((profile B).count q))*base (extra B V h p) := by
  rw [factor_subset (profile B) (insert p (remaining B V h p)),
    Finset.prod_insert (by simp [remaining] : p∉remaining B V h p)]
  rfl

lemma product_mark (S : Finset ℕ) (h p : ℕ) :
    (∏ q ∈ S, lin q^h)=lin p^(h*mark S p)*(∏ q ∈ S.erase p, lin q^h) := by
  by_cases hp : p ∈ S
  · rw [mark_mem.mpr hp,mul_one,Finset.mul_prod_erase _ (fun q => lin q^h) hp]
  · rw [mark_zero.mpr hp,mul_zero,pow_zero,one_mul,Finset.erase_eq_of_notMem hp]

variable {A B W V : Side} {h p : ℕ}

lemma Narrow.residual_formula (e : Narrow A B W V h p) :
    unusedPolynomial B V h=lin p^((profile B).count p-h*mark (movingSide B V h) p)*
      (∏ q ∈ remaining B V h p, lin q^((profile B).count q-h))*base (extra B V h p) := by
  have hp : h*mark (movingSide B V h) p≤(profile B).count p := by
    by_cases hm : p∈movingSide B V h
    · rw [mark_mem.mpr hm,mul_one]; exact e.residual_cost _ hm
    · rw [mark_zero.mpr hm,mul_zero]; exact Nat.zero_le _
  have factors :
      (∏ q ∈ remaining B V h p, lin q^((profile B).count q-h)) *
      (∏ q ∈ remaining B V h p, lin q^h) =
      (∏ q ∈ remaining B V h p, lin q^((profile B).count q)) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    rw [←pow_add,Nat.sub_add_cancel (e.residual_cost q (Finset.mem_of_mem_erase hq))]
  have hn : (∏ q ∈ movingSide B V h, lin q^h) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (X_add_C_ne_zero _))
  apply mul_right_cancel₀ hn
  rw [e.unused_eq,larger_base B V h p,product_mark _ h p,←remaining]
  have ep : lin p^((profile B).count p-h*mark (movingSide B V h) p)*
      lin p^(h*mark (movingSide B V h) p)=lin p^((profile B).count p) := by
    rw [←pow_add,Nat.sub_add_cancel hp]
  rw [←factors,←ep]
  ring

lemma Narrow.distinguished_pos (e : Narrow A B W V h p) : 0<p :=
  e.data.positiveA _ (moving_mem.mp e.onLeft).1

lemma Narrow.remaining_pos (e : Narrow A B W V h p) {q : ℕ} (hq : q∈remaining B V h p) :
    0<q ∧ q≠p :=
  ⟨e.data.positiveB _ (moving_mem.mp (Finset.mem_erase.mp hq).2).1,(Finset.mem_erase.mp hq).1⟩

lemma empty_base {L : Multiset ℕ} (h : L.card=0) : base L=1 := by
  rw [Multiset.card_eq_zero.mp h]
  simp [base,product]

lemma Narrow.extra_one (e : Narrow A B W V h p)
    (len : (profile B).count p + unused B V h p=1) :
    ∃ q, 0<q ∧ lin p^((profile B).count p)*base (extra B V h p)=lin q := by
  by_cases hp : (profile B).count p=0
  · have hc : (extra B V h p).card=1 := by rw [extra_card]; omega
    obtain ⟨q,hq⟩ := Multiset.card_eq_one.mp hc
    have hm : q∈extra B V h p := by rw [hq]; simp
    exact ⟨q,e.data.positiveB q (Multiset.mem_filter.mp hm).1,by
      rw [hp,pow_zero,one_mul,hq]; simp [base,product,lin]⟩
  · have hc : (extra B V h p).card=0 := by rw [extra_card]; omega
    exact ⟨p,e.distinguished_pos,by rw [show (profile B).count p=1 by omega,
      pow_one,empty_base hc,mul_one]⟩

end D7.RowRec
end

-- Original module D7.RowRecAssign
/-!
# Naming the moving sizes without losing multiplicities

A permutation of the list of counts determines a corresponding ordering
of distinct sizes. Equal counts do not force equal sizes.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

variable {B V : Side} {h p a b c : ℕ}

lemma copies_map {xs : List ℕ} (perm : (copies B V h p).Perm xs) :
    (remaining B V h p).val.map (fun q => (profile B).count q)=↑xs := by
  rw [←Finset.coe_toList,Multiset.map_coe]
  exact Multiset.coe_eq_coe.mpr perm

lemma copies_one (eq : copies B V h p=[a]) :
    ∃ x, remaining B V h p={x} ∧ (profile B).count x=a := by
  have hc := copies_map (B:=B) (V:=V) (h:=h) (p:=p) (List.Perm.of_eq eq)
  rw [Multiset.coe_singleton] at hc
  obtain ⟨x,hx,ha⟩ := Multiset.map_eq_singleton.mp hc
  exact ⟨x,Finset.val_injective hx,ha⟩

lemma copies_two (perm : (copies B V h p).Perm [a,b]) :
    ∃ x y, x≠y ∧ remaining B V h p={x,y} ∧ (profile B).count x=a ∧ (profile B).count y=b := by
  let K := remaining B V h p
  have hc := copies_map perm
  obtain ⟨x,hx,ha,ht⟩ := (Multiset.map_eq_cons _ _ {b} a).mpr hc
  obtain ⟨y,hy,hb⟩ := Multiset.map_eq_singleton.mp ht
  have eq : K.val=x ::ₘ {y} := by rw [←hy,Multiset.cons_erase hx]
  have ne : x≠y := by
    have hn := K.nodup
    rw [eq] at hn
    simpa using hn
  refine ⟨x,y,ne,?_,ha,hb⟩
  change K={x,y}
  ext i
  change i∈K.val ↔ _
  rw [eq]
  simp

lemma copies_three (perm : (copies B V h p).Perm [a,b,c]) :
    ∃ x y z, x≠y ∧ x≠z ∧ y≠z ∧ remaining B V h p={x,y,z} ∧
      (profile B).count x=a ∧ (profile B).count y=b ∧ (profile B).count z=c := by
  let K := remaining B V h p
  have hc := copies_map perm
  obtain ⟨x,hx,ha,ht⟩ := (Multiset.map_eq_cons _ _ (b ::ₘ {c}) a).mpr hc
  obtain ⟨y,hy,hb,hu⟩ := (Multiset.map_eq_cons _ _ {c} b).mpr ht
  obtain ⟨z,hz,hc'⟩ := Multiset.map_eq_singleton.mp hu
  have eq : K.val=x ::ₘ y ::ₘ {z} := by
    rw [←hz,Multiset.cons_erase hy,Multiset.cons_erase hx]
  have ne : (x≠y ∧ x≠z) ∧ y≠z := by
    have hn := K.nodup
    rw [eq] at hn
    simpa using hn
  refine ⟨x,y,z,ne.1.1,ne.1.2,ne.2,?_,ha,hb,hc'⟩
  change K={x,y,z}
  ext i
  change i∈K.val ↔ _
  rw [eq]
  simp

lemma larger_empty (hg : mark (movingSide B V h) p=0)
    (zero : (profile B).count p+unused B V h p=0) :
    lin p^((profile B).count p)*base (extra B V h p)=1 ∧
    lin p^((profile B).count p-h*mark (movingSide B V h) p)*base (extra B V h p)=1 := by
  have he : (extra B V h p).card=0 := by rw [extra_card]; omega
  rw [hg,mul_zero,Nat.sub_zero,show (profile B).count p=0 by omega,pow_zero,empty_base he]
  simp

lemma extra_factors {A W : Side} (e : Narrow A B W V h p)
    (hg : mark (movingSide B V h) p=0) :
    let Q := ∏ q ∈ remaining B V h p, lin q^((profile B).count q)
    let U := ∏ q ∈ remaining B V h p, lin q^((profile B).count q-h)
    let R := lin p^((profile B).count p)*base (extra B V h p)
    base (profile B)=Q*R ∧ unusedPolynomial B V h=U*R := by
  dsimp only
  rw [larger_base B V h p,e.residual_formula,hg,mul_zero,Nat.sub_zero]
  constructor <;> ring

end D7.RowRec
end
