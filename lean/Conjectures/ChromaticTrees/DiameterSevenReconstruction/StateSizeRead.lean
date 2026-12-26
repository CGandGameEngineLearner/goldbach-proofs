import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StateDiscPrime

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.StateDiscRead
/-!
# Reading the positive rows on the active side

The primitive-root test separates the largest remaining width.
After cancellation the centre multiplier itself is known, including
the singleton correction of the bare centre.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side} {c d : Row} {A B : Multiset Row}

lemma prime_disc {f : Bi} (h : Prime f) (e : f ∣ discs A) :
    ∃ c ∈ A, f ∣ disc c := by
  induction A using Multiset.induction_on with
  | empty => exact (h.not_dvd_one (by simpa [discs] using e)).elim
  | cons c l ih =>
    rw [discs,Multiset.map_cons,Multiset.prod_cons,←discs] at e
    rcases h.dvd_or_dvd e with g|g
    · exact ⟨c,Multiset.mem_cons_self _ _,g⟩
    obtain ⟨d,hd,hk⟩ := ih g
    exact ⟨d,Multiset.mem_cons_of_mem hd,hk⟩

lemma disc_match {f : Bi} {ζ : Closure} (a : validRow c) (b : validRow d)
    (le : d.card≤c.card) (hp : IsPrimitiveRoot ζ c.card)
    (he : lensPoint ζ f=0) (hd : f ∣ disc c) (hk : f ∣ disc d) : c=d := by
  have h : lensPoint ζ (disc d)=0 := by
    obtain ⟨q,hq⟩ := hk
    rw [hq,D7.HomRules.map_mul,he,zero_mul]
  have e := (le.eq_or_lt.resolve_right fun l =>
    hp.pow_ne_one_of_pos_of_lt b.1.ne' l ((disc_point d ζ).mp h)).symm
  apply lens_same e
  have k := dvd_sub hd hk
  rw [disc,disc,e,sub_sub_sub_cancel_right,←map_sub] at k
  by_contra n
  have g := natDegree_le_of_dvd k (C_ne_zero.mpr (sub_ne_zero.mpr n))
  rw [natDegree_C] at g
  exact (disc_divisor a.1 he hd).not_ge g

lemma disc_max (a : ∀ c ∈ A, validRow c) (b : ∀ d ∈ B, validRow d)
    (e : discs A*lockTerm s = discs B*lockTerm u) (hc : c ∈ A)
    (le : ∀ d ∈ B, d.card≤c.card) : c ∈ B := by
  have hv := a c hc
  let : NeZero c.card := ⟨hv.1.ne'⟩
  obtain ⟨ζ,hp⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Closure c.card
  obtain ⟨f,hf,hd,he⟩ := lens_prime ζ (disc_nonzero c hv.1)
    ((disc_point c ζ).mpr hp.pow_eq_one)
  have m : f ∣ discs B*lockTerm u := by
    rw [←e]
    exact (hd.trans (Multiset.dvd_prod (show disc c ∈ A.map disc from
      Multiset.mem_map.mpr ⟨c,hc,rfl⟩))).trans (dvd_mul_right _ _)
  have p := (hf.dvd_or_dvd m).resolve_right (disc_prime_lock hv hp hf hd he _)
  obtain ⟨d,hg,hh⟩ := prime_disc hf p
  rw [disc_match hv (b d hg) (le d hg) hp he hd hh]
  exact hg

theorem discs_compare (a : ∀ c ∈ A, validRow c) (b : ∀ d ∈ B, validRow d)
    (e : discs A*lockTerm s = discs B*lockTerm u) : A=B ∧ lockTerm s=lockTerm u := by
  induction A using Multiset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases h : A+B=0
    · obtain ⟨ha,hb⟩ : A=0 ∧ B=0 := by simpa using h
      exact ⟨ha.trans hb.symm,by simpa [ha,hb,discs] using e⟩
    obtain ⟨c,hc,hm⟩ := Multiset.exists_max_image Multiset.card h
    have hh : c ∈ A ∧ c ∈ B := by
      rcases Multiset.mem_add.mp hc with ha|hb
      · exact ⟨ha,disc_max a b e ha fun j hj => hm j (Multiset.mem_add.mpr (.inr hj))⟩
      exact ⟨disc_max b a e.symm hb fun j hj => hm j (Multiset.mem_add.mpr (.inl hj)),hb⟩
    have hn := disc_nonzero c (a c hh.1).1
    obtain ⟨A',rfl⟩ := Multiset.exists_cons_of_mem hh.1
    obtain ⟨B',rfl⟩ := Multiset.exists_cons_of_mem hh.2
    simp only [discs,Multiset.map_cons,Multiset.prod_cons,mul_assoc] at e
    obtain ⟨i,j⟩ := ih A' (Multiset.lt_cons_self _ _)
      (fun _ hj => a _ (Multiset.mem_cons_of_mem hj))
      (fun _ hj => b _ (Multiset.mem_cons_of_mem hj)) (mul_left_cancel₀ hn e)
    exact ⟨congrArg (c ::ₘ ·) i,j⟩

lemma valid_unpadded (t : Side) : ∀ c ∈ unpadded t, validRow c := by
  intro c hc
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hc
  exact valid_positive hj

theorem Singular.many (m : Singular s t u w) (n : 2 ≤ (positive t).card) :
    unpadded t=unpadded w ∧ lockTerm s=lockTerm u :=
  discs_compare (valid_unpadded _) (valid_unpadded _) (m.many_eq n)

end D7.State
end

-- Original module D7.StateBareShift
/-!
# The bare centre on a moving-root curve

Its first nonzero unselected coefficient occurs three orders later.
Each zero child of size one contributes 1 + ℓ/(b−a). No larger
zero child contributes at this order.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] {f g : K[X]} {n m : ℕ} {a b : K}

lemma Starts.lower (h : Starts m a f) (e : n<m) : Starts n 0 f := by
  obtain ⟨q,rfl,_⟩ := h
  refine ⟨X^(m-n)*q,?_,?_⟩
  · rw [←mul_assoc,←pow_add,Nat.add_sub_of_le e.le]
  rw [eval_mul,eval_X_pow,zero_pow (Nat.sub_pos_of_lt e).ne',zero_mul]

lemma Starts.sub (h : Starts n a f) (k : Starts n b g) : Starts n (a-b) (f-g) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact ⟨p-q,(mul_sub _ _ _).symm,eval_sub _ _ _⟩

lemma starts_gap {ι : Type} (l : Multiset ι) (f g : ι → K[X]) (u d : ι → K)
    (hf : ∀ i ∈ l, eval 0 (f i) = u i) (hg : ∀ i ∈ l, eval 0 (g i) = u i)
    (hd : ∀ i ∈ l, Starts 3 (u i*d i) (f i-g i)) :
    Starts 3 ((l.map u).prod*(l.map d).sum) ((l.map f).prod-(l.map g).prod) := by
  induction l using Multiset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | cons i l ih =>
    have hi := Multiset.mem_cons_self i l
    have r := ih (fun j hj => hf j (Multiset.mem_cons_of_mem hj))
      (fun j hj => hg j (Multiset.mem_cons_of_mem hj))
      (fun j hj => hd j (Multiset.mem_cons_of_mem hj))
    have e : eval 0 (l.map g).prod = (l.map u).prod := by
      rw [eval_multiset_prod,Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun j hj =>
        hg j (Multiset.mem_cons_of_mem hj))
    have k := (r.scale (hf _ hi)).add ((hd _ hi).scale e)
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
    convert k using 1 <;> ring

variable (r : Arc K)

def Arc.gap (c : Row) : K :=
  if c.card = 1 then 1+(c.sum:K)/(r.b-r.a) else 0

def Arc.zeroCost (s : Side) := ((zeroRows s).map r.shadow).prod
def Arc.offset (s : Side) := r.a - Trunk.leaves s +
  ((singleRows s).card:K) + (singleLabels s:K)/(r.b-r.a)

lemma Arc.dark_gap (h : r.b ≠ r.a) (ha : ∀ i : ℕ, r.a ≠ i)
    {c : Row} (hc : 0<c.card) :
    Starts 3 (r.shadow c*r.gap c)
      (darkTerm r.x arcV r.y arcZ r.g 1 r.x c -
        darkTerm r.x arcV r.y arcZ r.g r.y arcV c) := by
  have eq : darkTerm r.x arcV r.y arcZ r.g 1 r.x c -
      darkTerm r.x arcV r.y arcZ r.g r.y arcV c =
      X^(3*c.card)*((1-r.y)*r.Urow c+(r.x-r.y*arcV)*r.Wrow c) := by
    rw [darkTerm,darkTerm,r.Urow_rule]
    linear_combination (r.x-r.y*arcV)*r.Wrow_rule c
  rw [eq]
  by_cases e : c.card=1
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp e
    rw [e,mul_one]
    refine ⟨_,rfl,?_⟩
    have ne := sub_ne_zero.mpr h
    simp only [eval_add,eval_sub,eval_mul,eval_one,(r.Urow_slot ha _).eval,r.x_slot.eval,
      (r.Wrow_slot _).eval,show eval 0 r.y=0 by simp [Arc.y]]
    simp [Arc.shadow,Arc.gap,Arc.A]
    field_simp
    ring
  rw [Arc.gap,ite_eq_right e,mul_zero]
  exact (show Starts (3*c.card) _ _ from ⟨_,rfl,rfl⟩).lower (by omega)

lemma Arc.gap_sum (s : Side) :
    ((zeroRows s).map r.gap).sum =
      ((singleRows s).card:K)+(singleLabels s:K)/(r.b-r.a) := by
  unfold singleLabels singleRows
  generalize zeroRows s = l
  induction l using Multiset.induction_on with
  | empty => simp
  | cons c l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.filter_cons]
    by_cases e : c.card=1 <;> simp [Arc.gap,e]
    ring

lemma Arc.bare_change (h : r.b ≠ r.a) (ha : ∀ i : ℕ, r.a ≠ i)
    {s : Side} (b : effective s=0) :
    Starts 3 (r.zeroCost s*(r.offset s-r.a))
      (leftState r.x arcV r.y arcZ r.g s - rightState r.x arcV r.y arcZ r.g s) := by
  let R := ((zeroRows s).map (darkTerm r.x arcV r.y arcZ r.g r.y arcV)).prod
  have g := starts_gap (zeroRows s) (darkTerm r.x arcV r.y arcZ r.g 1 r.x)
    (darkTerm r.x arcV r.y arcZ r.g r.y arcV) r.shadow r.gap
    (fun _ hi => r.dark_at _ _ (zero_size hi)) (fun _ hi => r.dark_at _ _ (zero_size hi))
    (fun _ hi => r.dark_gap h ha (zero_size hi))
  rw [r.gap_sum] at g
  have i := slot_z_pow (K:=K) (Trunk.leaves s)
  obtain ⟨p,hp,he⟩ := i
  have d : Starts 3 (Trunk.leaves s:K) (arcZ^Trunk.leaves s-1) :=
    ⟨p,by rw [arcZ,hp]; simp,he⟩
  have e : eval 0 R = r.zeroCost s := r.dark_prod _ _ _
  have k := g.sub (d.scale e)
  simp only [leftState,rightState,ordinaryTerm,(bare_parts b).1,(bare_parts b).2,
    terminalProd,Multiset.map_zero,Multiset.prod_zero,one_mul,pow_zero,b]
  unfold Arc.zeroCost Arc.offset
  unfold R Arc.zeroCost at k
  convert k using 1 <;> ring

end D7.State
end

-- Original module D7.StateBareOffset
/-!
# Nonvanishing of the corrected bare factor

At a moving root b the correction would express b as a rational
function of a with a simple pole at the resident label. The equation
b^p = A(a) forbids this: clear denominators and evaluate at that
label.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K : Type} [Field K] {r : Arc K} {s t u w : Side} {z : K}

lemma Arc.bare_right (r : Arc K) (b : effective s=0) :
    eval 0 (rightState r.x arcV r.y arcZ r.g s) = r.zeroCost s := by
  simp only [rightState,ordinaryTerm,(bare_parts b).1,(bare_parts b).2,
    terminalProd,Multiset.map_zero,Multiset.prod_zero,one_mul,pow_zero,b]
  rw [eval_mul,r.dark_prod]
  simp [Arc.zeroCost,arcZ]

lemma Arc.low_switch (h : r.Ready z) (b : effective s=0) :
    Starts 3 (r.zeroCost s*r.offset s)
      (leftState r.x arcV r.y arcZ r.g s + r.x*rightState r.x arcV r.y arcZ r.g s) := by
  have e : Starts 3 r.a (1+r.x) := by
    refine ⟨C r.a,?_,eval_C⟩
    unfold Arc.x
    ring
  have k := (r.bare_change h.distinct h.away b).add (e.scale (r.bare_right b))
  convert k using 1 <;> ring

lemma Arc.high_switch (h : r.Ready z) (b : effective s=0) :
    Starts 1 (r.zeroCost s)
      (leftState r.x arcV r.y arcZ r.g s + arcV*rightState r.x arcV r.y arcZ r.g s) := by
  have e : Starts 1 (1:K) (1+arcV) := ⟨1,by simp [arcV],eval_one⟩
  have k := ((r.bare_change h.distinct h.away b).lower (n:=1) (by decide)).add
    (e.scale (r.bare_right b))
  rw [mul_one,zero_add] at k
  convert k using 1
  ring

lemma Arc.offset_eval {f : Uni →+* K} (h : f X=r.a) (s : Side) :
    r.offset s = f (X-C (resident s)) + (singleLabels s:K)/(r.b-r.a) := by
  rw [Arc.offset,resident,D7.HomRules.map_sub,D7.HomRules.map_sub,h,D7.HomRules.map_sub,
    D7.HomRules.map_natCast,D7.HomRules.map_natCast,D7.HomRules.map_natCast,D7.HomRules.map_natCast]
  ring

lemma Arc.Focus.offset (h : r.Focus) (s : Side) : r.offset s ≠ 0 := by
  obtain ⟨c,hc,e⟩ := h.target
  obtain ⟨f,hf,ha⟩ := h.gen
  obtain ⟨i,p⟩ := And.intro (h.gen.distinct hc e) hc.1.ne'
  let P : Uni := X-C (resident s)
  have hn : f P ≠ 0 := fun g => X_sub_C_ne_zero (resident s) (hf (g.trans (map_zero _).symm))
  intro eq
  rw [Arc.offset_eval ha] at eq
  have g : r.b * f P = f X * f P - (singleLabels s:K) := by
    change f P + _ = _ at eq
    have j := sub_ne_zero.mpr i
    field_simp at eq
    rw [ha]
    linear_combination eq
  have k : terminalPolynomial c * P^c.card =
      (X*P-C (singleLabels s:ℚ))^c.card := by
    apply hf
    rw [D7.HomRules.map_mul,D7.HomRules.map_pow,D7.HomRules.map_pow,D7.HomRules.map_sub f (X*P),D7.HomRules.map_mul,
      D7.HomRules.map_natCast,D7.HomRules.map_natCast,Arc.lift_row ha,show r.A c = _ from e,←mul_pow,g]
  have t := congrArg (eval (resident s)) k
  simp [P,p] at t
  have e0 : singleLabels s = 0 := by simpa using (eq_zero_of_pow_eq_zero t.symm)
  rw [e0,Nat.cast_zero,zero_div,add_zero] at eq
  exact hn eq

lemma lock_invariants (h : lockTerm s = lockTerm u) :
    resident s = resident u ∧ singleLabels s=singleLabels u := by
  have g := congrArg (eval 1) h
  have f : singleLabels s=singleLabels u := by
    simp [lockTerm] at g
    exact g
  have q := congrArg (eval 0) h
  simp only [lockTerm,eval_add,eval_mul,eval_sub,eval_X,eval_one,eval_C,f,add_left_inj] at q
  exact ⟨by simpa using q,f⟩

lemma Arc.Generic.offset_eq (h : r.Generic) (g : lockTerm s = lockTerm u) :
    r.offset s = r.offset u := by
  obtain ⟨f,_,a⟩ := h
  obtain ⟨i,j⟩ := lock_invariants g
  rw [Arc.offset_eval a,Arc.offset_eval a,i,j]

end D7.State
end

-- Original module D7.StateBareDelay
/-!
# A two-order delay for each unhit positive row

When a group does not fill the active side, its selected state is at
least two orders later than the unselected one. The coefficient at
that delayed order depends only on the unlabelled rows.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk
open scoped Classical

variable {K : Type} [Field K] (r : Arc K) {s t u w : Side}

def Arc.extra (c : Row) := if r.hit c then 0 else 2
def Arc.delay (s : Side) := ((unpadded s).map r.extra).sum

lemma Arc.delay_ge (a : ¬r.whole t) : 2 ≤ r.delay t := by
  rw [r.whole_rows] at a
  push Not at a
  obtain ⟨c,hc,he⟩ := a
  apply Multiset.le_sum_of_mem
  exact Multiset.mem_map.mpr ⟨c,hc,ite_eq_right he⟩

lemma Arc.high_child (j : Tag) (h : ∀ i : ℕ, r.a ≠ i) :
    Starts (r.level j.2+r.extra j.2) (r.weight j.2*r.b)
      (r.y*litTerm r.x arcV r.y arcZ arcV j) := by
  by_cases e : r.hit j.2
  · have k := r.child_back j h
    simpa only [Arc.flag,Arc.extra,ite_eq_left e,add_zero] using k
  rw [r.lit_rule,mul_left_comm]
  have f : Starts (3*j.2.card) (1:K) (X^(3*j.2.card)) := ⟨1,by simp,eval_one⟩
  have k : Starts 2 r.b r.y := ⟨_,rfl,r.base_slot.eval⟩
  have i := starts_zero (r.factor_zero arcV (by simp [arcV]) j h)
  rw [Arc.level,Arc.weight,Arc.depth,Arc.extra,ite_eq_right e,ite_eq_right e,
    ite_eq_right e,add_zero,mul_comm _ r.b]
  simpa only [one_mul,add_zero] using f.mul (k.mul i)

lemma Arc.high_side (s : Side) (h : ∀ i : ℕ, r.a ≠ i) :
    Starts (r.height s+r.delay s) (r.scale s*r.b^effective s)
      (rightState r.x arcV r.y arcZ r.g s) := by
  have d : Starts (3*(direct s).card) (r.b^(direct s).card)
      (r.y^(direct s).card*terminalProd arcV arcZ (direct s)) :=
    ⟨_,r.Wrow_rule _,(r.Wrow_slot _).eval⟩
  have a := starts_prod (positive s) (fun p => r.level p.2+r.extra p.2)
    (fun p => r.weight p.2 * r.b) (fun p => r.y*litTerm r.x arcV r.y arcZ arcV p)
    (fun p _ => r.high_child p h)
  rw [Multiset.prod_map_mul,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,
    Multiset.map_const',Multiset.prod_replicate,Multiset.sum_map_add] at a
  have e := ((d.mul a).mul (starts_zero (r.dark_prod r.y arcV s))).scale
    (show eval 0 (arcZ^Trunk.leaves s : K[X]) = 1 by simp [arcZ])
  rw [add_zero,one_mul,←add_assoc] at e
  simp only [Arc.height,Arc.scale,Arc.delay,unpadded,Multiset.map_map,
    Function.comp_def,rightState,ordinaryTerm,effective,pow_add]
  convert e using 1 <;> ring

def Arc.bareScale (s t : Side) := r.zeroCost s * r.scale t
def Arc.bareFactor (z : K) (s t : Side) :=
  r.offset s * r.front z t - (if r.delay t=2 then r.b^effective t else 0)
def Arc.response (s t : Side) :=
    (leftState r.x arcV r.y arcZ r.g s + r.x * rightState r.x arcV r.y arcZ r.g s) *
      leftState r.x arcV r.y arcZ r.g t +
    r.x * (leftState r.x arcV r.y arcZ r.g s + arcV * rightState r.x arcV r.y arcZ r.g s) *
      rightState r.x arcV r.y arcZ r.g t

lemma Arc.bare_start {z : K} (h : r.Ready z) (b : effective s=0) (i : ¬ r.whole t) :
    Starts (3+r.height t) (r.bareScale s t*r.bareFactor z s t) (r.response s t) := by
  have e := (Arc.low_switch h b).mul
    (r.front_start z t h.away (fun p _ => h.tune p.2))
  have f := ((Arc.high_switch h b).scale r.x_slot.eval).mul (r.high_side t h.away)
  have q : Starts (3+r.height t)
      (-(r.zeroCost s*r.scale t) * (if r.delay t=2 then r.b^effective t else 0))
      (r.x * (leftState r.x arcV r.y arcZ r.g s + arcV * rightState r.x arcV r.y arcZ r.g s) *
        rightState r.x arcV r.y arcZ r.g t) := by
    have g := r.delay_ge i
    by_cases v : r.delay t=2
    · rw [ite_eq_left v]
      rw [show 1+(r.height t + r.delay t)=3+r.height t by omega] at f
      convert f using 1;ring
    rw [ite_eq_right v,mul_zero]
    exact f.lower (by omega)
  unfold Arc.bareScale Arc.bareFactor Arc.response
  convert e.add q using 1;ring

end D7.State
end

-- Original module D7.StateBareRead
/-!
# Assigning the original a priori labels on the active side

After cancellation the delayed term is identical for the two trees.
Each proper group therefore gives its complete linear factor list.
If all positive rows lie in a group, the already known type table
suffices. This includes every singular case with at least two positive
children, independently of the zero-child allocation.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] (r : Arc K) {s t u w : Side} {z : K}

lemma Arc.total_response (h : bothLit s t) : r.total s t = r.y*r.response s t := by
  rw [Arc.total,positive_centres _ _ _ _ _ h.1 h.2,twoJoin,Arc.response]
  ring

lemma Arc.response_eq (h : r.Ready z) (m : Singular s t u w) :
    r.response s t=r.response u w := by
  have hn : r.y ≠ 0 := mul_ne_zero (pow_ne_zero 2 X_ne_zero)
    (fun e => h.root (r.base_slot.eval.symm.trans (by rw [e,eval_zero])))
  have e : r.total s t=r.total u w := m.compare.core _ _ _ _ _ r.rule
  rw [r.total_response m.lit,r.total_response m.right_lit] at e
  exact mul_left_cancel₀ hn e

lemma Arc.shadow_pair (m : Singular s t u w) :
    r.zeroCost s*r.zeroCost t=r.zeroCost u*r.zeroCost w := by
  have k := packet_weights m.compare m.lit
  have a := congrArg (fun l => (l.map fun n : ℕ => (r.b-r.a)*(-1)^n).prod) k
  simp only [widths,Multiset.map_add,Multiset.prod_add,Multiset.map_map] at a
  exact a

lemma Arc.bareScale_eq (m : Singular s t u w) (p : unpadded t=unpadded w) :
    r.bareScale s t = r.bareScale u w := by
  rw [Arc.bareScale,Arc.bareScale,Arc.scale,Arc.scale,p]
  change r.zeroCost s*(_*r.zeroCost t) = r.zeroCost u*(_*r.zeroCost w)
  rw [mul_left_comm,mul_left_comm (r.zeroCost u),r.shadow_pair m]

lemma Arc.bareScale_ne (h : r.Ready z) : r.bareScale s t ≠ 0 := by
  have g := (mul_ne_zero_iff.mp (r.common_nonzero h s)).1
  exact mul_ne_zero (mul_ne_zero_iff.mp g).2 (mul_ne_zero_iff.mp (r.common_nonzero h t)).1

variable {r} [CharZero K]

lemma Arc.Focus.bare_equation (h : r.Focus) (m : Singular s t u w) (n : 2 ≤ (positive t).card)
    (i : ¬ r.whole t) (z : K) : r.bareFactor z s t = r.bareFactor z u w := by
  obtain ⟨c,hc,e⟩ := h.target
  have ready := h.gen.ready hc e z
  let a := r.cal c z
  have v : ¬a.whole w := by
    rw [a.whole_rows,←(m.many n).1,←a.whole_rows]
    exact i
  have k : a.height t = a.height w := by
    rw [Arc.height,Arc.height,(m.many n).1,m.direct_size]
  have g := a.bare_start ready m.es i
  rw [k,a.bareScale_eq m (m.many n).1] at g
  exact mul_left_cancel₀ (a.bareScale_ne ready)
    (g.of_eq (a.bare_start ready m.eu v) (a.response_eq ready m))

lemma Arc.Focus.bare_lines (h : r.Focus) (m : Singular s t u w) (n : 2 ≤ (positive t).card)
    (i : ¬ r.whole t) (z : K) : r.lines z t=r.lines z w := by
  have g := h.bare_equation m n i z
  obtain ⟨e,f⟩ := m.many n
  have d : r.delay t=r.delay w := by rw [Arc.delay,Arc.delay,e]
  rw [Arc.bareFactor,Arc.bareFactor,Arc.front,Arc.front,d,m.rate,
    m.active_direct (Multiset.card_pos.mp (by omega)),h.gen.offset_eq f] at g
  exact mul_left_cancel₀ (r.A_nonzero h.gen.away _) (mul_left_cancel₀
    (h.offset u) (sub_left_injective g))

lemma Arc.Focus.bare_group (h : r.Focus) (m : Singular s t u w) (n : 2 ≤ (positive t).card)
    (i : ¬ r.whole t) : r.group t = r.group w := by
  have e : r.rays (r.group t) = r.rays (r.group w) := by
    apply Polynomial.funext
    intro z
    rw [r.one_ray,r.one_ray]
    exact h.bare_lines m n i z
  have g (v : Side) : ∀ j ∈ r.group v, 0 < j.2.card ∧ r.hit j.2 :=
    fun _ hj => ⟨positive_size (Multiset.mem_filter.mp hj).1,(Multiset.mem_filter.mp hj).2⟩
  exact le_antisymm (h.gen.rays_le (g t) (fun j hj => (g w j hj).2) e)
    (h.gen.rays_le (g w) (fun j hj => (g t j hj).2) e.symm)

lemma Singular.must_cover (m : Singular s t u w) (n : 2 ≤ (positive t).card)
    {p : Tag} (e : Changes s t u w p) : Covers p.2 t := by
  obtain ⟨r,h,a⟩ := moving_root e.valid
  have k : r.Focus := ⟨h,_,e.valid,a⟩
  have i : r.whole t := by
    by_contra g
    apply e
    simpa only [(bare_parts m.es).2,(bare_parts m.eu).2,zero_add,Arc.group,
      Multiset.count_filter,ite_eq_left a] using congrArg (Multiset.count p) (k.bare_group m n g)
  exact fun j hj => h.ratio a (i _ hj)

theorem Singular.many_tags (m : Singular s t u w) (n : 2 ≤ (positive t).card) :
    positive t=positive w := by
  apply Multiset.ext.mpr
  intro p
  by_contra h
  have e : Changes s t u w p := by
    unfold Changes
    rwa [(bare_parts m.es).2,(bare_parts m.eu).2,zero_add,zero_add]
  obtain ⟨q,g,i,j⟩ := changes_in_fibre e (m.compare.positive_types m.heads)
  exact j ((m.must_cover n e).unique (m.must_cover n g)
    (Multiset.card_pos.mp (by omega)) i)

end D7.State
end

-- Original module D7.StatePeak
/-!
# A homogeneous comparison with the second state left free

Let r=1/Y, b=rX and a=rg. The unselected and selected half-tree
contributions have the same clearing exponent. At r=0 one obtains
a three-term expression, with the two variables b and V still
available for the size filter.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K : Type} [CommRing K] (r b z v a : K)

def ground (r b z : K) (c : Row) := (c.map fun i => r + b*z^i).prod

def shadeL (c : Row) :=
  r*ground r b z c + b*terminalProd v z c + a*terminalProd b z c
def shadeR (c : Row) :=
  ground r b z c + v*terminalProd v z c + a*terminalProd b z c
def shineL (j : Tag) :=
  r*ground r b z j.2 + b*z^j.1*terminalProd v z j.2
def shineR (j : Tag) :=
  ground r b z j.2 + v*z^j.1*terminalProd v z j.2

def levelL (s : Side) := ground r b z (direct s) *
  ((positive s).map (shineL r b z v)).prod * ((zeroRows s).map (shadeL r b z v a)).prod
def levelR (s : Side) := z^Trunk.leaves s * terminalProd v z (direct s) *
  ((positive s).map (shineR r b z v)).prod * ((zeroRows s).map (shadeR r b z v a)).prod

def levelJoin (s t : Side) := r * levelL r b z v a s * levelL r b z v a t +
  b * (levelL r b z v a s * levelR r b z v a t +
    levelR r b z v a s * levelL r b z v a t +
    v*levelR r b z v a s*levelR r b z v a t)

variable (x y g : K) (e : r*y=1)

lemma ground_clear (c : Row) :
    r^c.card * terminalProd x z c = ground r (r*x) z c := by
  induction c using Multiset.induction_on with
  | empty => simp [ground,terminalProd]
  | cons i c ih =>
    simp only [ground,terminalProd,Multiset.map_cons,Multiset.prod_cons,
      Multiset.card_cons,pow_succ] at *
    rw [←ih]
    ring

include e in
lemma shineL_clear (j : Tag) :
    r^(j.2.card+1) * litTerm x v y z x j = shineL r (r*x) z v j := by
  have h : r^j.2.card*y^j.2.card=1 := by rw [←mul_pow,e,one_pow]
  rw [shineL,litTerm,←ground_clear,pow_succ]
  linear_combination r*x*z^j.1*terminalProd v z j.2*h

include e in
lemma shineR_clear (j : Tag) :
    r^j.2.card * litTerm x v y z v j = shineR r (r*x) z v j := by
  have h : r^j.2.card*y^j.2.card=1 := by rw [←mul_pow,e,one_pow]
  rw [shineR,litTerm,←ground_clear]
  linear_combination v*z^j.1*terminalProd v z j.2*h

include e in
lemma shadeL_clear (c : Row) :
    r^(c.card+1) * darkTerm x v y z g 1 x c = shadeL r (r*x) z v (r*g) c := by
  have h : r^c.card*y^c.card=1 := by rw [←mul_pow,e,one_pow]
  rw [shadeL,darkTerm,←ground_clear,mul_comm r x,←star_reverse x z r y e,pow_succ]
  linear_combination r*x*terminalProd v z c*h

include e in
lemma shadeR_clear (c : Row) :
    r^(c.card+1) * darkTerm x v y z g y v c = shadeR r (r*x) z v (r*g) c := by
  have h : r^c.card*y^c.card=1 := by rw [←mul_pow,e,one_pow]
  rw [shadeR,darkTerm,←ground_clear,mul_comm r x,←star_reverse x z r y e,pow_succ]
  linear_combination r^c.card*terminalProd x z c*e +
    v*terminalProd v z c*(r^c.card*y^c.card*e+h)

include e in
lemma levelL_clear (s : Side) :
    r^exponent s * leftState x v y z g s = levelL r (r*x) z v (r*g) s := by
  rw [levelL,←ground_clear,←funext (shineL_clear r z v x y e),
    ←funext (shadeL_clear r z v x y g e),Multiset.prod_map_mul,Multiset.prod_map_mul,
    product_powers,product_powers,dim_sum,leftState,ordinaryTerm,exponent,effective,
    Multiset.sum_map_add,Multiset.map_const',Multiset.sum_replicate,smul_eq_mul,mul_one,
    lightCount,pow_add,pow_add,pow_add,pow_add]
  ring

include e in
lemma levelR_clear (s : Side) :
    r^exponent s * rightState x v y z g s = levelR r (r*x) z v (r*g) s := by
  have h : r^effective s*y^effective s=1 := by rw [←mul_pow,e,one_pow]
  rw [levelR,←funext (shineR_clear r z v x y e),
    ←funext (shadeR_clear r z v x y g e),Multiset.prod_map_mul,Multiset.prod_map_mul,
    product_powers,product_powers,dim_sum,rightState,ordinaryTerm,exponent,
    lightCount,pow_add,pow_add]
  rw [mul_assoc _ (r^effective s),←mul_assoc (r^effective s),←mul_assoc (r^effective s),h]
  ring

include e in
lemma levelJoin_clear {s t : Side} (h : bothLit s t) :
    r^(exponent s+exponent t+2) * scaledCore (n:=2) x v y z g s t =
      levelJoin r (r*x) z v (r*g) s t := by
  rw [positive_centres _ _ _ _ _ h.1 h.2,twoJoin,levelJoin,←levelL_clear r z v x y g e,
    ←levelL_clear r z v x y g e,←levelR_clear r z v x y g e,←levelR_clear r z v x y g e]
  rw [pow_add,pow_add,pow_two,mul_assoc _ (r*r),←mul_assoc (r*r),mul_assoc r r y,e]
  ring

end D7.State
end

-- Original module D7.StateRoof
/-!
# Highest homogeneous comparison

No centre degree restriction is imposed. A second specialization
of this polynomial identity will separate the widths of the zero
children. The scalar b is kept until after specialization.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side}

lemma top_level (m : Match s t u w) (h : bothLit s t) (b z v a : ℚ)
    (he : 1+v+a=z*(b+a)) : levelJoin 0 b z v a s t = levelJoin 0 b z v a u w := by
  let f := fun i j => levelJoin X (C b-X) (C z) (C v) (C a) i j
  have e (r : ℚ) (i j : Side) : eval r (f i j) = levelJoin r (b-r) z v a i j := by
    unfold f levelJoin levelL levelR shineL shineR shadeL shadeR terminalProd ground
    simp [eval_multiset_prod,Multiset.map_map,eval_mul,eval_pow]
  have k : f s t = f u w := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro r hr
    change 0 < r at hr
    change eval r _ = eval r _
    rw [e,e]
    let x := (b-r)/r
    let g := a/r
    have hx : r*x=b-r := mul_div_cancel₀ _ hr.ne'
    have hg : r*g=a := mul_div_cancel₀ _ hr.ne'
    have hy : r*r⁻¹=1 := mul_inv_cancel₀ hr.ne'
    have ee : r⁻¹*(1+v)+g=z*(1+x+g) := by
      apply mul_left_cancel₀ hr.ne'
      linear_combination he + (1+v)*hy - z*hx + (1-z)*hg
    rw [←hx,←hg,←levelJoin_clear r z v x r⁻¹ g hy h,
      ←levelJoin_clear r z v x r⁻¹ g hy ((recognize m).mp h),exponent_total m,
      m.core _ _ _ _ _ ee]
  simpa only [e,sub_zero] using congrArg (eval 0) k

variable {K : Type} [CommRing K] (b z v a : K)

def roof (s t : Side) :=
    levelL 0 b z v a s * levelR 0 b z v a t +
    levelR 0 b z v a s * levelL 0 b z v a t +
    v*levelR 0 b z v a s*levelR 0 b z v a t

lemma level_ground (s t : Side) : levelJoin 0 b z v a s t = b*roof b z v a s t := by
  simp only [levelJoin,roof,zero_mul,zero_add]

lemma ground_zero (c : Row) : ground 0 b z c = b^c.card*z^c.sum := by
  induction c using Multiset.induction_on with
  | empty => simp [ground]
  | cons i c ih =>
    rw [ground,Multiset.map_cons,Multiset.prod_cons,←ground,ih,Multiset.card_cons,
      Multiset.sum_cons,pow_add,pow_succ,zero_add]
    ring

theorem roof_poly (m : Match s t u w) (h : bothLit s t) (b z v a : Uni)
    (hb : b ≠ 0) (he : 1+v+a=z*(b+a)) :
    roof b z v a s t = roof b z v a u w := by
  apply mul_left_cancel₀ hb
  rw [←level_ground,←level_ground]
  apply Polynomial.funext
  intro r
  have e := congrArg (eval r) he
  simp only [eval_add,eval_one,eval_mul] at e
  have g (i j : Side) : eval r (levelJoin 0 b z v a i j) =
      levelJoin 0 (eval r b) (eval r z) (eval r v) (eval r a) i j := by
    unfold levelJoin levelL levelR shineL shineR shadeL shadeR terminalProd ground
    simp [eval_multiset_prod,Multiset.map_map,eval_mul,eval_pow]
  rw [g,g,top_level m h _ _ _ _ e]

end D7.State
end

-- Original module D7.StateSizeBase
/-!
# A size filter for zero rows

Along this polynomial curve a row of width q has a common factor
T^min(p,q). The normalized ordinary right term starts at
λ^q−∏(λ−ℓ), and the normalized third state starts at the free marker.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable (p : ℕ) (l w : ℚ)

def selector := C l - X^p*C w
def markB := X*selector p l w
def markV := C l*X*(1+X)-1
def markA := X^p*C w*(1+X)
def lensTip (l : ℚ) (i : ℕ) : Uni := shortened l i+X*C l*(1+X)^i
def lensRow (l : ℚ) (c : Row) := (c.map (lensTip l)).prod

lemma mark_rule : 1+markV l+markA p w = (1+X)*(markB p l w+markA p w) := by
  unfold markV markA markB selector
  ring

lemma mark_ne (h : 0<p) (hl : 0<l) : markB p l w ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  intro e
  have k := congrArg (eval 0) e
  simp [selector,h.ne',hl.ne'] at k

lemma mark_eq {s t u v : Side} (m : Match s t u v) (h : bothLit s t)
    (hp : 0<p) (hl : 0<l) :
    roof (markB p l w) (1+X) (markV l) (markA p w) s t =
      roof (markB p l w) (1+X) (markV l) (markA p w) u v :=
  roof_poly m h _ _ _ _ (mark_ne p l w hp hl) (mark_rule p l w)

lemma lens_tip (i : ℕ) : 1+markV l*(1+X)^i = X*lensTip l i := by
  have h := shorten l i
  unfold pulse at h
  unfold markV lensTip
  linear_combination h

lemma lens_row (c : Row) : terminalProd (markV l) (1+X) c = X^c.card*lensRow l c := by
  induction c using Multiset.induction_on with
  | empty => simp [lensRow,terminalProd]
  | cons i c ih =>
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,lens_tip,ih,
      Multiset.card_cons,pow_succ]
    simp only [lensRow,Multiset.map_cons,Multiset.prod_cons]
    ring

lemma lens_at (c : Row) : eval 0 (lensRow l c) = residue l c := by
  simp [lensRow,lensTip,eval_multiset_prod,Multiset.map_map,shortened_zero,residue]

def cutLoss (l : ℚ) (c : Row) := l^c.card-residue l c

def markOrd (h : ℕ) (c : Row) :=
  selector p l w ^ c.card * (1+X)^c.sum + markV l * (1+X)^h * lensRow l c

def markLit (j : Tag) := X*selector p l w * (1+X)^j.1 * lensRow l j.2
def markStar (c : Row) := C w*(1+X)*terminalProd (markB p l w) (1+X) c

def markLeft (c : Row) := X^(c.card-p)*(X*selector p l w*lensRow l c) +
  X^(p-c.card)*markStar p l w c
def markRight (c : Row) := X^(c.card-p)*markOrd p l w 0 c +
  X^(p-c.card)*markStar p l w c

lemma mark_ord_at (hp : 0<p) (h : ℕ) (c : Row) :
    eval 0 (markOrd p l w h c) = cutLoss l c := by
  simp [markOrd,selector,markV,lens_at,hp.ne',cutLoss,sub_eq_add_neg]

lemma mark_star_at (c : Row) : eval 0 (markStar p l w c) = w := by
  simp [markStar,markB,terminalProd,eval_multiset_prod,Multiset.map_map,Multiset.map_const']

lemma mark_lit_low (j : Tag) :
    shineL 0 (markB p l w) (1+X) (markV l) j = X^j.2.card * markLit p l w j := by
  rw [shineL,zero_mul,zero_add,lens_row,markB,markLit]
  ring

lemma mark_lit_high (j : Tag) :
    shineR 0 (markB p l w) (1+X) (markV l) j = X^j.2.card * markOrd p l w j.1 j.2 := by
  rw [shineR,ground_zero,lens_row,markOrd,markB,mul_pow]
  ring

lemma mark_low (c : Row) :
    shadeL 0 (markB p l w) (1+X) (markV l) (markA p w) c =
      X^(min c.card p) * markLeft p l w c := by
  rw [shadeL,zero_mul,zero_add,lens_row,markLeft,mul_add,
    ←mul_assoc (X^min c.card p),←pow_add,show min c.card p+(c.card-p)=c.card by omega,
    ←mul_assoc (X^min c.card p),←pow_add,show min c.card p+(p-c.card)=p by omega,
    markStar,markA,markB]
  ring

lemma mark_high (c : Row) :
    shadeR 0 (markB p l w) (1+X) (markV l) (markA p w) c =
      X^(min c.card p) * markRight p l w c := by
  rw [shadeR,ground_zero,lens_row,markRight,mul_add,
    ←mul_assoc (X^min c.card p),←pow_add,show min c.card p+(c.card-p)=c.card by omega,
    ←mul_assoc (X^min c.card p),←pow_add,show min c.card p+(p-c.card)=p by omega,
    markStar,markOrd,markA,markB,pow_zero,mul_pow]
  ring

end D7.State
end

-- Original module D7.StateSizeJoin
/-!
# Cancelling the known powers in the size filter

The normalization depends only on the number of terminals below
positive parents and the known zero-row widths. For a bare centre
the unselected term is the product of the normalized left factors.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable (p : ℕ) (l w : ℚ)

def sizePower (s : Side) := litCount s+((widths s).map fun d => min d p).sum
def markSideL (s : Side) :=
  selector p l w ^ (direct s).card * (1+X)^(direct s).sum *
  ((positive s).map (markLit p l w)).prod * ((zeroRows s).map (markLeft p l w)).prod
def markSideR (s : Side) :=
  (1+X)^Trunk.leaves s * lensRow l (direct s) *
  ((positive s).map fun j => markOrd p l w j.1 j.2).prod *
  ((zeroRows s).map (markRight p l w)).prod
def markSum (s : Side) := markSideL p l w s + markV l*markSideR p l w s
def markRoof (s t : Side) :=
  markSum p l w s*markSideR p l w t + markSideR p l w s*markSideL p l w t

lemma clear_left (s : Side) :
    levelL 0 (markB p l w) (1+X) (markV l) (markA p w) s =
      X^sizePower p s*markSideL p l w s := by
  rw [levelL,ground_zero,funext (mark_lit_low p l w),funext (mark_low p l w),
    Multiset.prod_map_mul,Multiset.prod_map_mul,product_powers,product_powers,
    markSideL,sizePower,widths,Multiset.map_map,litCount,pow_add,pow_add,markB,mul_pow]
  simp only [Function.comp_def]
  ring

lemma clear_right (s : Side) :
    levelR 0 (markB p l w) (1+X) (markV l) (markA p w) s =
      X^sizePower p s*markSideR p l w s := by
  rw [levelR,lens_row,funext (mark_lit_high p l w),funext (mark_high p l w),
    Multiset.prod_map_mul,Multiset.prod_map_mul,product_powers,product_powers,
    markSideR,sizePower,widths,Multiset.map_map,litCount,pow_add,pow_add]
  simp only [Function.comp_def]
  ring

lemma clear_roof (s t : Side) :
    roof (markB p l w) (1+X) (markV l) (markA p w) s t =
      X^(sizePower p s+sizePower p t)*markRoof p l w s t := by
  rw [roof,clear_right,clear_right,clear_left,clear_left,markRoof,markSum,pow_add]
  ring

variable {s t u v : Side}

lemma size_total (m : Match s t u v) (h : bothLit s t) :
    sizePower p s+sizePower p t = sizePower p u+sizePower p v := by
  have e := congrArg (fun a => (a.map (fun d => min d p)).sum) (packet_weights m h)
  simp only [Multiset.map_add,Multiset.sum_add] at e
  unfold sizePower
  rw [add_add_add_comm,lit_count_eq m h,e,add_add_add_comm]

theorem filter_eq (m : Match s t u v) (h : bothLit s t) (hp : 0<p) (hl : 0<l) :
    markRoof p l w s t = markRoof p l w u v := by
  have e := mark_eq p l w m h hp hl
  rw [clear_roof,clear_roof,size_total p m h] at e
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) e

lemma mark_swap (s t : Side) : markRoof p l w s t = markRoof p l w t s := by
  unfold markRoof markSum
  ring

lemma mark_behind (s t : Side) :
    markV l * markRoof p l w s t =
      markSum p l w s * markSum p l w t - markSideL p l w s * markSideL p l w t := by
  unfold markRoof markSum
  ring

end D7.State
end

-- Original module D7.StateSizeLayer
/-!
# First layer at one specified width

The unselected term survives if there are no positive children
and no smaller zero children. A row on the selected side contributes
its loss, the marker plus its loss, or the marker alone.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

def above (p : ℕ) (s : Side) := ∀ c ∈ zeroRows s, p ≤ c.card
def tall (p : ℕ) (s : Side) := positive s = 0 ∧ above p s
def visibleL (p : ℕ) (l w : ℚ) (s : Side) :=
  if tall p s then l^(direct s).card*w^(zeroRows s).card else 0

def piece (p : ℕ) (l w : ℚ) (c : Row) :=
  if c.card<p then cutLoss l c else if c.card=p then w+cutLoss l c else w

def brightLoss (l : ℚ) (s : Side) :=
  residue l (direct s) * ((unpadded s).map (cutLoss l)).prod
def visibleR (p : ℕ) (l w : ℚ) (s : Side) :=
  brightLoss l s * ((zeroRows s).map (piece p l w)).prod

variable (p : ℕ) (l w : ℚ) {s t u v : Side}

lemma left_zero (c : Row) : eval 0 (markLeft p l w c) = if p ≤ c.card then w else 0 := by
  rw [markLeft,eval_add,eval_mul,eval_mul,eval_mul,eval_mul,
    eval_X,zero_mul,zero_mul,mul_zero,zero_add,eval_X_pow,mark_star_at]
  split
  next h => rw [Nat.sub_eq_zero_of_le h,pow_zero,one_mul]
  next h => rw [zero_pow (by omega),zero_mul]

lemma right_zero (hp : 0<p) (c : Row) :
    eval 0 (markRight p l w c) = piece p l w c := by
  rw [markRight,eval_add,eval_mul,eval_mul,eval_X_pow,eval_X_pow,mark_ord_at _ _ _ hp,mark_star_at]
  rcases lt_trichotomy c.card p with e|e|e
  · simp [piece,e,Nat.sub_eq_zero_of_le e.le,(Nat.sub_pos_of_lt e).ne']
  · simp [piece,e,add_comm]
  simp [piece,e.not_gt,e.ne',Nat.sub_eq_zero_of_le e.le,(Nat.sub_pos_of_lt e).ne']

lemma mark_side_low (hp : 0<p) (s : Side) :
    eval 0 (markSideL p l w s) = visibleL p l w s := by
  rw [markSideL,eval_mul,eval_mul,eval_mul,eval_pow,eval_pow,eval_multiset_prod,
    eval_multiset_prod,Multiset.map_map,Multiset.map_map]
  have e : eval 0 (selector p l w) = l := by simp [selector,hp.ne']
  rw [e,eval_add,eval_one,eval_X,add_zero,one_pow,mul_one]
  by_cases a : positive s=0
  · rw [a,Multiset.map_zero,Multiset.prod_zero,mul_one]
    by_cases b : above p s
    · have k : (zeroRows s).map (eval 0 ∘ markLeft p l w) =
          (zeroRows s).map (fun _ => w) :=
        Multiset.map_congr rfl fun c hc => (left_zero p l w c).trans (ite_eq_left (b c hc))
      rw [k,Multiset.map_const',Multiset.prod_replicate,visibleL,ite_eq_left (show tall p s from ⟨a,b⟩)]
    have x : ¬ tall p s := fun h => b h.2
    unfold above at b
    push Not at b
    obtain ⟨c,hc,hn⟩ := b
    have g : 0 ∈ (zeroRows s).map (eval 0 ∘ markLeft p l w) :=
      Multiset.mem_map.mpr ⟨c,hc,(left_zero p l w _).trans (ite_eq_right hn.not_ge)⟩
    rw [Multiset.prod_eq_zero g,mul_zero,visibleL,ite_eq_right x]
  have x : ¬ tall p s := fun h => a h.1
  obtain ⟨j,hj⟩ := Multiset.exists_mem_of_ne_zero a
  have g : 0 ∈ (positive s).map (eval 0 ∘ markLit p l w) :=
    Multiset.mem_map.mpr ⟨j,hj,by simp [markLit]⟩
  rw [Multiset.prod_eq_zero g,mul_zero,zero_mul,visibleL,ite_eq_right x]

lemma mark_side_high (hp : 0<p) (s : Side) :
    eval 0 (markSideR p l w s) = visibleR p l w s := by
  simp [markSideR,visibleR,brightLoss,unpadded,lens_at,eval_multiset_prod,Multiset.map_map,
    mark_ord_at p l w hp,right_zero p l w hp]

lemma mark_sum_zero (hp : 0<p) (s : Side) :
    eval 0 (markSum p l w s) = visibleL p l w s-visibleR p l w s := by
  rw [markSum,eval_add,eval_mul,mark_side_high _ _ _ hp,mark_side_low _ _ _ hp]
  simp [markV,sub_eq_add_neg]

lemma both_tall : tall p s ∧ tall p t ↔ positive s+positive t=0 ∧
    ∀ q ∈ widths s+widths t, p≤q := by
  have e (a : Side) : above p a ↔ ∀ q ∈ widths a, p≤q := by simp [above,widths]
  have g : positive s+positive t=0 ↔ positive s=0 ∧ positive t=0 := by simp
  simp only [tall,e,g,Multiset.mem_add]
  constructor
  · rintro ⟨⟨x,u⟩,y,v⟩
    exact ⟨⟨x,y⟩,fun i hi => hi.elim (u i) (v i)⟩
  rintro ⟨⟨x,y⟩,q⟩
  exact ⟨⟨x,fun i hi => q i (.inl hi)⟩,y,fun i hi => q i (.inr hi)⟩

lemma Singular.L_total (m : Singular s t u v) :
    visibleL p l w s*visibleL p l w t=visibleL p l w u*visibleL p l w v := by
  have e : tall p s ∧ tall p t ↔ tall p u ∧ tall p v := by
    rw [both_tall,both_tall,packet_weights m.compare m.lit,(bare_parts m.es).2,
      (bare_parts m.eu).2,zero_add,zero_add]
    exact and_congr ⟨m.quiet,m.inverse.quiet⟩ Iff.rfl
  have d := congrArg Multiset.card (packet_weights m.compare m.lit)
  rw [Multiset.card_add,Multiset.card_add,zero_widths,zero_widths,zero_widths,zero_widths] at d
  have g (a b : Side) :
      visibleL p l w a*visibleL p l w b =
        if tall p a ∧ tall p b then l^((direct a).card+(direct b).card)*
          w^((zeroRows a).card+(zeroRows b).card) else 0 := by
    by_cases i : tall p a <;> by_cases j : tall p b <;>
      simp [visibleL,i,j,pow_add]
    ring
  rw [g,g,d,(bare_parts m.es).1,(bare_parts m.eu).1,m.direct_size]
  simp only [e]

theorem Singular.width_value (m : Singular s t u v) (hp : 0<p) (hl : 0<l) :
    (visibleR p l w s-visibleL p l w s)*(visibleR p l w t-visibleL p l w t) =
    (visibleR p l w u-visibleL p l w u)*(visibleR p l w v-visibleL p l w v) := by
  have e := congrArg (fun f => eval 0 (markV l*f)) (filter_eq p l w m.compare m.lit hp hl)
  simp only [mark_behind,eval_sub,eval_mul,mark_sum_zero _ _ _ hp,
    mark_side_low _ _ _ hp] at e
  rw [m.L_total] at e
  linear_combination e

end D7.State
end

-- Original module D7.StateSizeSample
/-!
# Positive and separating values for the width filter

All sufficiently large rational samples make each row loss positive.
Outside a finite exceptional set the samples also distinguish every
pair of equal-width rows in the two trees.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial Filter

def lossPoly (c : Row) : Uni := X^c.card-terminalPolynomial c
def rich (l : ℚ) (s : Side) :=
  0<l ∧ (Trunk.leaves s:ℚ)<l ∧ (∀ i ∈ direct s, (i:ℚ)<l) ∧
    (∀ c ∈ zeroRows s, 0<cutLoss l c) ∧ (∀ c ∈ unpadded s, 0<cutLoss l c)

variable {l : ℚ} {s t u v : Side} {c d : Row} {A B : Multiset Row}

lemma loss_pos (h : validRow c) (k : ∀ i ∈ c, (i:ℚ)<l) : 0 < cutLoss l c := by
  have e := Multiset.prod_map_lt_prod_map (Multiset.card_pos.mp h.1)
    (fun i : ℕ => l-i) (fun _ => l) (fun i hi => sub_pos.mpr (k i hi))
    (fun i hi => sub_lt_self _ (Nat.cast_pos.mpr (h.2 i hi)))
  rw [Multiset.map_const',Multiset.prod_replicate] at e
  exact sub_pos.mpr e

lemma large_rows (c : Row) : ∀ᶠ l : ℚ in atTop, ∀ i ∈ c, (i:ℚ)<l :=
  (eventually_all_finite c.finite_toSet).mpr (fun i _ => eventually_gt_atTop (i:ℚ))

lemma valid_losses (hv : ∀ c ∈ A, validRow c) :
    ∀ᶠ l : ℚ in atTop, ∀ c ∈ A, 0<cutLoss l c :=
  (eventually_all_finite A.finite_toSet).mpr (fun c hc =>
    (large_rows c).mono (fun _ h => loss_pos (hv c hc) h))

lemma large_rich (s : Side) : ∀ᶠ l : ℚ in atTop, rich l s :=
  (eventually_gt_atTop _).and ((eventually_gt_atTop _).and ((large_rows _).and
    ((valid_losses fun _ hc => valid_zero hc).and (valid_losses (valid_unpadded s)))))

lemma rich.hi (h : rich l s) : (Trunk.leaves s:ℚ)<l := h.2.1
lemma rich.loss (h : rich l s) (e : c ∈ zeroRows s) : 0<cutLoss l c := h.2.2.2.1 _ e

lemma rich.positive (h : rich l s) : 0<brightLoss l s :=
  mul_pos (rational_prod_pos _ _ (fun i hi => sub_pos.mpr (h.2.2.1 i hi)))
    (rational_prod_pos _ _ h.2.2.2.2)

lemma rich.direct (h : rich l s) (e : direct s ≠ 0) :
    0<residue l (direct s) ∧ residue l (direct s)<l^(direct s).card :=
  ⟨rational_prod_pos _ _ (fun i hi => sub_pos.mpr (h.2.2.1 i hi)),
    sub_pos.mp (loss_pos ⟨Multiset.card_pos.mpr e,fun _ => direct_pos s⟩ h.2.2.1)⟩

lemma loss_eval (l : ℚ) (c : Row) : eval l (lossPoly c) = cutLoss l c := by
  rw [lossPoly,eval_sub,eval_X_pow,terminal_eval,cutLoss]

lemma separate_l (c d : Row) : ∀ᶠ l in atTop,
    c.card=d.card → cutLoss l c=cutLoss l d → c=d := by
  by_cases e : c.card=d.card
  · by_cases k : c=d
    · exact Eventually.of_forall (fun _ _ _ => k)
    have hn : lossPoly c - lossPoly d ≠ 0 := by
      intro g
      rw [sub_eq_zero,lossPoly,lossPoly,e] at g
      exact k (terminal_injective (sub_right_injective g))
    have t : ∀ᶠ l in cofinite, ¬(lossPoly c - lossPoly d).IsRoot l := by
      rw [eventually_cofinite]
      simpa only [not_not] using finite_setOfPred_isRoot hn
    apply (t.filter_mono atTop_le_cofinite).mono
    intro l h _ he
    exact (h (by rw [Polynomial.IsRoot.def,eval_sub,loss_eval,loss_eval,he,sub_self])).elim
  exact Eventually.of_forall (fun _ i => (e i).elim)

def separates (l : ℚ) (A B : Multiset Row) :=
  ∀ c ∈ A, ∀ d ∈ B, c.card=d.card → cutLoss l c=cutLoss l d → c=d

lemma large_separates (A B : Multiset Row) : ∀ᶠ l in atTop, separates l A B :=
  (eventually_all_finite A.finite_toSet).mpr (fun c _ =>
    (eventually_all_finite B.finite_toSet).mpr (fun d _ => separate_l c d))

lemma sampling (s t u v : Side) : ∃ l, rich l s ∧ rich l t ∧ rich l u ∧ rich l v ∧
    separates l (zeroRows s+zeroRows t) (zeroRows u+zeroRows v) :=
  ((large_rich s).and ((large_rich t).and ((large_rich u).and ((large_rich v).and
    (large_separates _ _))))).exists

lemma sample_rows {p : ℕ} (h : separates l A B)
    (e : (RowRec.group A p).map (cutLoss l) = (RowRec.group B p).map (cutLoss l)) :
    RowRec.group A p = RowRec.group B p := by
  suffices aux : ∀ a b : Multiset Row, a ≤ RowRec.group A p → b ≤ RowRec.group B p →
      a.map (cutLoss l) = b.map (cutLoss l) → a=b from aux _ _ le_rfl le_rfl e
  intro a b
  induction a using Multiset.induction_on generalizing b with
  | empty => intro _ _ hb; exact (Multiset.map_eq_zero.mp hb.symm).symm
  | cons c a ih =>
    intro ha hb he
    have hc := Multiset.mem_filter.mp (Multiset.mem_of_le ha (Multiset.mem_cons_self _ _))
    have hg : cutLoss l c ∈ b.map (cutLoss l) := by rw [←he]; simp
    obtain ⟨d,hd,k⟩ := Multiset.mem_map.mp hg
    have hi := Multiset.mem_filter.mp (Multiset.mem_of_le hb hd)
    have g := h c hc.1 d hi.1 (hc.2.symm.trans hi.2) k.symm
    subst d
    obtain ⟨b',rfl⟩ := Multiset.exists_cons_of_mem hd
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.cons_inj_right] at he
    exact congrArg (c ::ₘ ·) (ih b' ((Multiset.le_cons_self _ _).trans ha)
      ((Multiset.le_cons_self _ _).trans hb) he)

end D7.State
end

-- Original module D7.StateSizeRead
/-!
# Reading exactly the negative marker roots

The selected product at a width has one negative root for every
row of that width. Scalar units, powers of the marker, and linear
factors with nonnegative roots are immaterial.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (group)

def Reads (f : ℚ → ℚ) (a : Multiset ℚ) : Prop :=
  ∃ (k : ℚ) (b : Multiset ℚ), k ≠ 0 ∧ b.filter (fun q => 0<q) = a ∧
    ∀ w, f w = k*eval w (RowRec.product b)

variable {f g : ℚ → ℚ} {a b : Multiset ℚ}

lemma Reads.mul (h : Reads f a) (k : Reads g b) : Reads (fun w => f w*g w) (a+b) := by
  obtain ⟨x,l,hx,hl,he⟩ := h
  obtain ⟨y,m,hy,hm,hg⟩ := k
  refine ⟨x*y,l+m,mul_ne_zero hx hy,by rw [Multiset.filter_add,hl,hm],fun w => ?_⟩
  dsimp only
  rw [he,hg,RowRec.product_add,eval_mul]
  ring

lemma Reads.change (h : Reads f a) (e : ∀ w, f w=g w) : Reads g a := funext e ▸ h

lemma Reads.equal (h : Reads f a) (k : Reads g b) (e : ∀ w, f w=g w) : a=b := by
  obtain ⟨x,l,hx,hl,he⟩ := h
  obtain ⟨y,m,hy,hm,hg⟩ := k
  have i : C x*RowRec.product l = C y*RowRec.product m := by
    apply Polynomial.funext
    intro w
    rw [eval_mul,eval_mul,eval_C,eval_C,←he,←hg,e]
  have j := (associated_unit_mul_left (RowRec.product l) (C x)
    ((isUnit_iff_ne_zero.mpr hx).map C)).symm
  rw [i] at j
  have eq := RowRec.product_injective (eq_of_monic_of_associated
    (RowRec.product_monic l) (RowRec.product_monic m)
    (j.trans (associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr hy).map C))))
  rw [←hl,eq,hm]

lemma reads_fixed {x : ℚ} (h : x ≠ 0) : Reads (fun _ => x) 0 :=
  ⟨x,0,h,by simp,fun _ => by simp [RowRec.product]⟩

lemma reads_rise {x : ℚ} (h : 0 < x) : Reads (fun w => w+x) {x} :=
  ⟨1,{x},one_ne_zero,by simp [h],fun _ => by simp [RowRec.product]⟩

lemma reads_linear {x y : ℚ} (h : 0<x) (i : 0≤y) : Reads (fun w => x*w-y) 0 := by
  have k : -y/x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr i) h.le
  refine ⟨x,{-y/x},h.ne',by simpa using k,fun w => ?_⟩
  simp [RowRec.product]
  field_simp
  ring

lemma reads_power (n : ℕ) : Reads (fun w => w^n) 0 :=
  ⟨1,Multiset.replicate n 0,one_ne_zero,by simp [Multiset.mem_replicate],fun _ => by simp [RowRec.product]⟩

def payload (p : ℕ) (l : ℚ) (A : Multiset Row) := (group A p).map (cutLoss l)

lemma payload_add (p : ℕ) (l : ℚ) (A B : Multiset Row) :
    payload p l (A+B) = payload p l A + payload p l B := by
  simp [payload,group]

variable {p : ℕ} {l : ℚ} {s : Side}

lemma reads_pieces (p : ℕ) {A : Multiset Row} (h : ∀ c ∈ A, 0<cutLoss l c) :
    Reads (fun w => (A.map (piece p l w)).prod) (payload p l A) := by
  induction A using Multiset.induction_on with
  | empty => simpa [payload,group] using reads_fixed (x:=1) one_ne_zero
  | cons c A ih =>
    have k := ih fun d hd => h d (Multiset.mem_cons_of_mem hd)
    have g := h c (Multiset.mem_cons_self _ _)
    have e : Reads (fun w => piece p l w c) (payload p l {c}) := by
      rw [payload,group,show ({c} : Multiset Row) = c ::ₘ 0 from rfl,Multiset.filter_cons]
      rcases lt_trichotomy c.card p with i|i|i
      · simpa [piece,i,i.ne'] using reads_fixed g.ne'
      · simpa [piece,i] using reads_rise g
      simpa [piece,i.ne',i.not_gt,i.ne] using reads_power 1
    have eq : payload p l {c}+payload p l A=payload p l (c ::ₘ A) := by
      rw [←payload_add,Multiset.singleton_add]
    simpa only [Multiset.map_cons,Multiset.prod_cons,←eq] using e.mul k

lemma reads_selected (p : ℕ) (h : rich l s) :
    Reads (fun w => visibleR p l w s) (payload p l (zeroRows s)) := by
  simpa only [visibleR,zero_add] using
    (reads_fixed h.positive.ne').mul (reads_pieces p h.2.2.2.1)

lemma reads_short (h : rich l s) (i : ¬tall p s) :
    Reads (fun w => visibleR p l w s-visibleL p l w s) (payload p l (zeroRows s)) :=
  (reads_selected p h).change fun _ => by rw [visibleL,ite_eq_right i,sub_zero]

end D7.State
end
