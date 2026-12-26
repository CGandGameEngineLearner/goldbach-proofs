import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StateRecognize

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.StatePacket
/-!
# Positive row factors with the zero children removed

For a centre, the first coordinate is its number of direct terminals
plus its number of positive children. For a positive child this is
the size of its row. The second coordinate is its terminal multiset.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def packet (s : Side) : Multiset Tag :=
  (effective s,direct s) ::ₘ ((positive s).map fun j => (j.2.card,j.2))

def packetValue (a b y : ℚ) (p : Tag) :=
  residue a p.2 - y^p.1 * residue b p.2

def packetProduct (a b y : ℚ) (e : Multiset Tag) := (e.map (packetValue a b y)).prod

def bothLit (s t : Side) := Trunk.leaves s ≠ 0 ∧ Trunk.leaves t ≠ 0

lemma packet_side (a b y : ℚ) (s : Side) :
    packetProduct a b y (packet s) = centreFactor a b y s * litScale a b y s := by
  rw [packetProduct,packet,Multiset.map_cons,Multiset.prod_cons,Multiset.map_map]
  rfl

lemma packet_add (a b y : ℚ) (e f : Multiset Tag) :
    packetProduct a b y (e+f) = packetProduct a b y e * packetProduct a b y f := by
  simp [packetProduct]

lemma packet_jet (a b y : ℚ) {s t : Side} (h : bothLit s t) :
    (deformation a b y s t).coeff (litCount s + litCount t) =
      y * (darkScale a b y s * darkScale a b y t) *
      packetProduct a b y (packet s + packet t) := by
  rw [positive_leading a b y h.1 h.2,packet_add,packet_side,packet_side,sideScale,sideScale]
  ring

lemma packet_weights {s t u w : Side} (m : Match s t u w) (h : bothLit s t) :
    widths s + widths t = widths u + widths w := by
  obtain ⟨a,b⟩ := (recognize m).mp h
  have e := m.weights
  rw [config_pool,config_pool] at e
  simpa [zside,zhead,h.1,h.2,a,b] using e

lemma terminal_card_parts (s : Side) : (terminals s).card = litCount s + (widths s).sum := by
  rw [terminals,Multiset.card_add,tip_split,Multiset.card_add,dark_size,litCount]
  have e : ((positive s).map Prod.snd).sum.card =
      ((positive s).map fun p => p.2.card).sum := by
    generalize positive s = l
    induction l using Multiset.induction_on with
    | empty => simp
    | cons p l ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_add,ih,Multiset.map_cons,
        Multiset.sum_cons]
  rw [e]
  omega

theorem lit_count_eq {s t u w : Side} (m : Match s t u w) (h : bothLit s t) :
    litCount s + litCount t = litCount u + litCount w := by
  have ht := congrArg Multiset.card m.tips
  simp only [Multiset.card_add,terminal_card_parts] at ht
  have hw := congrArg Multiset.sum (packet_weights m h)
  simp only [Multiset.sum_add] at hw
  omega

lemma darkScale_product (a b y : ℚ) (s t : Side) :
    darkScale a b y s * darkScale a b y t =
      (y*b-a)^(widths s + widths t).card * (y-1)^(widths s + widths t).sum := by
  simp only [Multiset.card_add,Multiset.sum_add,pow_add,zero_widths,darkScale,dark_total]
  ring

theorem packet_product_eq {s t u w : Side} (m : Match s t u w) (h : bothLit s t)
    (a b y : ℚ) (hy : y ≠ 0) (hy' : y ≠ 1) (hg : y*b-a ≠ 0) :
    packetProduct a b y (packet s + packet t) = packetProduct a b y (packet u + packet w) := by
  have e := packet_jet a b y h
  rw [deformation_eq a b y m,lit_count_eq m h,packet_jet a b y ((recognize m).mp h),
    darkScale_product,darkScale_product,packet_weights m h] at e
  exact mul_left_cancel₀ (mul_ne_zero hy
    (mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ (sub_ne_zero.mpr hy')))) e.symm

lemma packet_pos {s : Side} (h : 0 < effective s) : ∀ p ∈ packet s, 0 < p.1 := by
  intro p hp
  rw [packet,Multiset.mem_cons] at hp
  rcases hp with rfl|hp
  · exact h
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨l,hl,rfl⟩ := Multiset.mem_map.mp ha
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp (Multiset.mem_filter.mp hl).1).2

end D7.State
end

-- Original module D7.StateBinomial
/-!
# A two-variable polynomial for the positive row multiset

Fix the second sample at b = -1, avoiding every nonnegative label.
The equation is still valid on the infinite grid a > 0, y > 1.
The two independent variables in the polynomial are a and y.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def binomial (p : Tag) : Bi :=
  C (terminalPolynomial p.2) - C (C (residue (-1) p.2))*X^p.1

def bivariate (l : Multiset Tag) : Bi := (l.map binomial).prod

lemma negative_sample (c : Row) : residue (-1) c ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro e
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp e
  linarith [Nat.cast_nonneg (α:=ℚ) i]

lemma binomial_eval (p : Tag) (a y : ℚ) :
    atPair a y (binomial p) = packetValue a (-1) y p := by
  have h (q : Uni) : atPair a y (C q) = eval a q := eval₂_C _ _
  have e : atPair a y X = y := eval₂_X _ _
  rw [binomial,D7.HomRules.map_sub,h,D7.HomRules.map_mul,D7.HomRules.map_pow,e,h,terminal_eval,
    eval_C,packetValue,mul_comm]

lemma bivariate_eval (l : Multiset Tag) (a y : ℚ) :
    atPair a y (bivariate l) = packetProduct a (-1) y l := by
  simp [bivariate,map_multiset_prod,Multiset.map_map,binomial_eval,packetProduct]

lemma positive_ext {p q : Bi}
    (h : ∀ a y : ℚ, 0 < a → 1 < y → atPair a y p = atPair a y q) : p = q := by
  ext i : 2
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℚ)).mono
  intro a ha
  have he : p.map (evalRingHom a) = q.map (evalRingHom a) := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (1:ℚ)).mono
    intro y hy
    change eval y _ = eval y _
    rw [eval_map,eval_map]
    exact h a y ha hy
  change evalRingHom a _ = evalRingHom a _
  rw [←coeff_map,←coeff_map,he]

theorem bivariate_eq {s t u w : Side} (m : Match s t u w) (h : bothLit s t) :
    bivariate (packet s + packet t) = bivariate (packet u + packet w) := by
  apply positive_ext
  intro a y ha hy
  rw [bivariate_eval,bivariate_eval]
  exact packet_product_eq m h _ _ _ (zero_lt_one.trans hy).ne' hy.ne' (by linarith)

lemma binomial_nonzero {p : Tag} (hp : 0 < p.1) : binomial p ≠ 0 := by
  intro e
  have h := congrArg (atPair (-1) 0) e
  rw [binomial_eval,map_zero,packetValue,zero_pow hp.ne',zero_mul,sub_zero] at h
  exact negative_sample p.2 h

def specialPoint (ζ : Closure) : Bi →+* Closure :=
  eval₂RingHom ((algebraMap ℚ Closure).comp (evalRingHom (-1))) ζ

lemma point_const (ζ : Closure) (p : Uni) :
    specialPoint ζ (C p) = algebraMap ℚ Closure (eval (-1) p) := eval₂_C _ _

lemma binomial_root (p : Tag) (ζ : Closure) :
    specialPoint ζ (binomial p) = 0 ↔ ζ^p.1 = 1 := by
  have hx : specialPoint ζ X = ζ := eval₂_X _ _
  have hn := (D7.HomRules.map_ne_zero (algebraMap ℚ Closure)).mpr (negative_sample p.2)
  rw [binomial,D7.HomRules.map_sub,point_const,D7.HomRules.map_mul,D7.HomRules.map_pow,hx,point_const,
    terminal_eval,eval_C,sub_eq_zero]
  exact ⟨fun e => mul_left_cancel₀ hn (e.symm.trans (mul_one _).symm),
    fun e => by rw [e,mul_one]⟩

end D7.State
end

-- Original module D7.StateBinPrime
/-!
# Separating positive rows by a prime factor

At a=-1 the factor with first coordinate d is a nonzero scalar
times 1-y^d. Choose a prime passing through a primitive d-th root.
A matched factor at the current maximal degree must have the same
degree. Eliminating y then forces equality of the two monic terminal
polynomials, without introducing fractional powers.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

lemma point_prime {r : Bi} (ζ : Closure) (hr : r ≠ 0) (h : specialPoint ζ r = 0) :
    ∃ f : Bi, Prime f ∧ f ∣ r ∧ specialPoint ζ f = 0 := by
  induction r using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hr rfl).elim
  | h₂ a ha => exact ((ha.map (specialPoint ζ)).ne_zero h).elim
  | h₃ a f ha hf ih =>
    rw [D7.HomRules.map_mul,mul_eq_zero] at h
    rcases h with hx|hx
    · exact ⟨f,hf,dvd_mul_right _ _,hx⟩
    obtain ⟨g,hg,hd,he⟩ := ih ha hx
    exact ⟨g,hg,hd.trans (dvd_mul_left _ _),he⟩

lemma point_divisor {p : Tag} (hp : 0 < p.1) {f : Bi} {ζ : Closure}
    (he : specialPoint ζ f = 0) (hd : f ∣ binomial p) : 0 < f.natDegree := by
  apply Nat.pos_of_ne_zero
  intro h
  have hh := eq_C_of_natDegree_eq_zero h
  rw [hh,point_const,map_eq_zero_iff _ (algebraMap ℚ Closure).injective] at he
  have e : atPair (-1) 0 f = 0 := by
    rw [hh]
    exact (eval₂_C _ _).trans he
  obtain ⟨a,ha⟩ := hd
  have eq := congrArg (atPair (-1) 0) ha
  rw [binomial_eval,D7.HomRules.map_mul,e,zero_mul,packetValue,zero_pow hp.ne',
    zero_mul,sub_zero] at eq
  exact negative_sample p.2 eq

lemma monic_terminals (c : Row) : (terminalPolynomial c).Monic :=
  monic_multisetProd_X_sub_C _

lemma terminal_injective : Function.Injective terminalPolynomial := by
  intro c d h
  have e := congrArg Polynomial.roots h
  rw [terminalPolynomial,terminalPolynomial,roots_multiset_prod_X_sub_C,
    roots_multiset_prod_X_sub_C] at e
  exact Multiset.map_injective Nat.cast_injective e

lemma proportional {c d : Row}
    (h : C (residue (-1) d)*terminalPolynomial c =
         C (residue (-1) c)*terminalPolynomial d) : c=d := by
  have e := congrArg Polynomial.leadingCoeff h
  simp only [leadingCoeff_mul,leadingCoeff_C,(monic_terminals _).leadingCoeff,mul_one] at e
  rw [e] at h
  exact terminal_injective (mul_left_cancel₀ (C_ne_zero.mpr (negative_sample _)) h)

lemma binomial_match {p q : Tag} (hp : 0 < p.1) (hq : 0 < q.1) (hle : q.1 ≤ p.1)
    {ζ : Closure} (hζ : IsPrimitiveRoot ζ p.1) {f : Bi} (he : specialPoint ζ f = 0)
    (ha : f ∣ binomial p) (hb : f ∣ binomial q) : p = q := by
  have hh : specialPoint ζ (binomial q) = 0 := by
    obtain ⟨a,e⟩ := hb
    rw [e,D7.HomRules.map_mul,he,zero_mul]
  have eq : p.1 = q.1 := (hle.eq_or_lt.resolve_right fun hlt =>
    hζ.pow_ne_one_of_pos_of_lt hq.ne' hlt ((binomial_root q ζ).mp hh)).symm
  refine Prod.ext eq (proportional ?_)
  have hd : f ∣ C (C (residue (-1) q.2)*terminalPolynomial p.2 -
      C (residue (-1) p.2)*terminalPolynomial q.2) := by
    have e := dvd_sub (dvd_mul_of_dvd_right ha (C (C (residue (-1) q.2))))
      (dvd_mul_of_dvd_right hb (C (C (residue (-1) p.2))))
    refine e.trans (dvd_of_eq ?_)
    rw [binomial,binomial,eq,D7.HomRules.map_sub,D7.HomRules.map_mul,D7.HomRules.map_mul]
    ring
  by_contra hn
  have bound := natDegree_le_of_dvd hd (C_ne_zero.mpr (sub_ne_zero.mpr hn))
  rw [natDegree_C] at bound
  exact (point_divisor hp he ha).not_ge bound

end D7.State
end

-- Original module D7.StatePackets
/-!
# Recovering all positive (effective degree, terminal row) pairs

A vanishing product is exactly the case of a bare effective centre.
Consequently the regular case needs positivity assumptions only on
the first tree.
-/

noncomputable section
namespace D7.State
open D7.Trunk

lemma prime_packet {f : Bi} (hf : Prime f) {s : Multiset Tag} (h : f ∣ bivariate s) :
    ∃ p ∈ s, f ∣ binomial p := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [bivariate,Multiset.map_zero,Multiset.prod_zero] at h
    exact (hf.not_dvd_one h).elim
  | cons p s ih =>
    rw [bivariate,Multiset.map_cons,Multiset.prod_cons,←bivariate] at h
    rcases hf.dvd_or_dvd h with hp|hs
    · exact ⟨p,Multiset.mem_cons_self _ _,hp⟩
    obtain ⟨q,hq,hd⟩ := ih hs
    exact ⟨q,Multiset.mem_cons_of_mem hq,hd⟩

lemma packet_max {s t : Multiset Tag} (hs : ∀ p ∈ s, 0 < p.1) (ht : ∀ q ∈ t, 0 < q.1)
    (h : bivariate s = bivariate t) {p : Tag} (hp : p ∈ s)
    (hle : ∀ q ∈ t, q.1 ≤ p.1) : p ∈ t := by
  have hn := hs p hp
  let : NeZero p.1 := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Closure p.1
  obtain ⟨f,hf,hd,he⟩ := point_prime ζ (binomial_nonzero hn)
    ((binomial_root p ζ).mpr hζ.pow_eq_one)
  have hh : f ∣ bivariate s :=
    hd.trans (Multiset.dvd_prod (Multiset.mem_map.mpr ⟨p,hp,rfl⟩))
  rw [h] at hh
  obtain ⟨q,hq,hq'⟩ := prime_packet hf hh
  rw [binomial_match hn (ht q hq) (hle q hq) hζ he hd hq']
  exact hq

theorem bivariate_injective {s t : Multiset Tag}
    (hs : ∀ p ∈ s, 0 < p.1) (ht : ∀ q ∈ t, 0 < q.1)
    (h : bivariate s = bivariate t) : s = t := by
  induction s using Multiset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hn : s+t = 0
    · have hc := congrArg Multiset.card hn
      rw [Multiset.card_add,Multiset.card_zero] at hc
      rw [Multiset.card_eq_zero.mp (show s.card = 0 by omega),
        Multiset.card_eq_zero.mp (show t.card = 0 by omega)]
    obtain ⟨p,hp,hle⟩ := Multiset.exists_max_image Prod.fst hn
    have both : p ∈ s ∧ p ∈ t := by
      rcases Multiset.mem_add.mp hp with hp|hp
      · exact ⟨hp,packet_max hs ht h hp (fun q hq => hle q (Multiset.mem_add.mpr (.inr hq)))⟩
      exact ⟨packet_max ht hs h.symm hp (fun q hq => hle q (Multiset.mem_add.mpr (.inl hq))),hp⟩
    have hne := binomial_nonzero (hs p both.1)
    obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem both.1
    obtain ⟨t',rfl⟩ := Multiset.exists_cons_of_mem both.2
    simp only [bivariate,Multiset.map_cons,Multiset.prod_cons] at h
    exact congrArg (p ::ₘ ·) (ih s' (Multiset.lt_cons_self _ _)
      (fun i hi => hs i (Multiset.mem_cons_of_mem hi))
      (fun i hi => ht i (Multiset.mem_cons_of_mem hi)) (mul_left_cancel₀ hne h))

variable {s t u w : Side}

lemma packet_nonzero (s : Side) : bivariate (packet s) ≠ 0 ↔ 0 < effective s := by
  constructor
  · intro h
    apply Nat.pos_of_ne_zero
    intro he
    have e : binomial (effective s,direct s) = 0 := by
      simp [binomial,he,(bare_parts he).1,residue,terminalPolynomial]
    apply h
    rw [bivariate,packet,Multiset.map_cons,Multiset.prod_cons,e,zero_mul]
  intro h
  apply Multiset.prod_ne_zero
  intro he
  obtain ⟨p,hp,hz⟩ := Multiset.mem_map.mp he
  exact binomial_nonzero (packet_pos h _ hp) hz

theorem effective_iff (m : Match s t u w) (h : bothLit s t) :
    (0 < effective s ∧ 0 < effective t) ↔ (0 < effective u ∧ 0 < effective w) := by
  have e := bivariate_eq m h
  have k (p q : Multiset Tag) : bivariate (p+q) = bivariate p * bivariate q := by
    simp [bivariate]
  rw [k,k] at e
  rw [←packet_nonzero,←packet_nonzero,←packet_nonzero,←packet_nonzero,←mul_ne_zero_iff,
    ←mul_ne_zero_iff,e]

theorem positive_packets (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t) :
    packet s + packet t = packet u + packet w := by
  obtain ⟨hu,hw⟩ := (effective_iff m h).mp ⟨hs,ht⟩
  exact bivariate_injective
    (fun p hp => (Multiset.mem_add.mp hp).elim (packet_pos hs p) (packet_pos ht p))
    (fun p hp => (Multiset.mem_add.mp hp).elim (packet_pos hu p) (packet_pos hw p))
    (bivariate_eq m h)

end D7.State
end

-- Original module D7.StateCrest
/-!
# The polynomial carried by one zero child at highest y degree

Use Z = 1+D and reverse the x variable. The resulting polynomial is
T^p(T+1) + D ∏(T+(1+D)^i). Its constant has a simple zero at D=0.
Any proper monic factor not vanishing there would have to be a
linear lift of T+1.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def powers (c : Row) : Multiset Uni := c.map fun i => (1+X)^i

def crest (c : Row) : Bi :=
  X^c.card * (X+1) + C X * RowRec.product (powers c)

lemma crest_monic (c : Row) : (crest c).Monic ∧ (crest c).natDegree = c.card+1 := by
  have ht : (X+1 : Bi).Monic := by simpa using (monic_X_add_C (1:Uni))
  have hd : (X+1 : Bi).natDegree = 1 := by simp
  have h : (X^c.card * (X+1) : Bi).natDegree = c.card+1 := by
    rw [natDegree_mul (monic_X_pow _).ne_zero ht.ne_zero,natDegree_X_pow,hd]
  have lt : (C X * RowRec.product (powers c)).natDegree <
      (X^c.card * (X+1) : Bi).natDegree := by
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    rw [RowRec.product_degree,h,powers,Multiset.card_map]
    omega
  exact ⟨((monic_X_pow _).mul ht).add_of_left (degree_lt_degree lt),
    (natDegree_add_eq_left_of_natDegree_lt lt).trans h⟩

lemma powers_eval (c : Row) (q : Uni) :
    eval q (RowRec.product (powers c)) = (c.map fun i => q+(1+X)^i).prod := by
  simp [RowRec.product,powers,eval_multiset_prod,Multiset.map_map]

lemma crest_zero {c : Row} (hc : 0 < c.card) :
    (crest c).coeff 0 = X * (1+X)^c.sum := by
  rw [coeff_zero_eq_eval_zero,crest,eval_add,eval_mul,eval_X_pow,zero_pow hc.ne',
    zero_mul,zero_add,eval_mul,eval_C,powers_eval]
  simp only [zero_add,product_powers c (1+X : Uni) (fun i => i),Multiset.map_id']

def collapse (p : Bi) := p.map (evalRingHom 0)
lemma collapse_coeff (p : Bi) (i : ℕ) : (collapse p).coeff i = eval 0 (p.coeff i) :=
  coeff_map _ _

lemma collapse_crest (c : Row) : collapse (crest c) = X^c.card * (X+1) := by
  simp [collapse,crest]

lemma simple_constant {c : Row} (hc : 0 < c.card) {f g : Bi} (he : f*g = crest c) :
    eval 0 (f.coeff 0) ≠ 0 ∨ eval 0 (g.coeff 0) ≠ 0 := by
  have h := crest_zero hc
  rw [←he,coeff_zero_eq_eval_zero,eval_mul,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero] at h
  have hh := congrArg (fun p : Uni => p.coeff 1) h
  change (f.coeff 0*g.coeff 0).coeff 1 = (X*(1+X)^c.sum : Uni).coeff 1 at hh
  rw [linear_product,coeff_X_mul _ 0,coeff_one_add_X_pow] at hh
  by_contra! hn
  simp [hn.1,hn.2] at hh

lemma candidate_linear {c : Row} {f : Bi} (hm : f.Monic) (hd : f ∣ crest c)
    (hu : eval 0 (f.coeff 0) ≠ 0) (hp : f.natDegree ≠ 0) :
    f = X + C (f.coeff 0) ∧ eval 0 (f.coeff 0) = 1 := by
  have h : collapse f ∣ collapse (crest c) := Polynomial.map_dvd _ hd
  have cop : IsCoprime (collapse f) X := by
    apply IsCoprime.symm
    rw [prime_X.coprime_iff_not_dvd,X_dvd_iff,collapse_coeff]
    exact hu
  rw [collapse_crest] at h
  have hdiv := cop.pow_right.dvd_of_dvd_mul_left h
  have hm' : (collapse f).Monic := hm.map _
  have h1 : (X+1 : Uni).Monic := by simpa using (monic_X_add_C (1:ℚ))
  have hd1 : (X+1 : Uni).natDegree = 1 := by simp
  have hn : (collapse f).natDegree = f.natDegree := hm.natDegree_map _
  have e := eq_of_monic_of_dvd_of_natDegree_le hm' h1 hdiv (by omega)
  have ec := congrArg (fun p : Uni => p.coeff 0) e
  have ed := congrArg Polynomial.natDegree e
  rw [hd1,hn] at ed
  refine ⟨hm.eq_X_add_C ed.symm,?_⟩
  change (X+1 : Uni).coeff 0 = (collapse f).coeff 0 at ec
  rw [collapse_coeff] at ec
  simpa using ec.symm

end D7.State
end

-- Original module D7.StateIrreducible
/-!
# Irreducibility and recovery of a terminal row from its crest

A monic linear lift would have the form T+(1+D)^k, since its
constant divides D(1+D)^s and has value one at zero. Substitution
and the linear coefficient in D force k=0. The value T=-1 is
excluded because every terminal label is positive.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def validRow (c : Row) := 0 < c.card ∧ ∀ i ∈ c, 0 < i

lemma valid_zero {s : Side} {c : Row} (hc : c ∈ zeroRows s) : validRow c := by
  refine ⟨zero_size hc,?_⟩
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp hc
  exact row_pos b

lemma unit_at_origin {p : Uni} (hu : IsUnit p) (he : eval 0 p = 1) : p=1 := by
  obtain ⟨a,_,rfl⟩ := Polynomial.isUnit_iff.mp hu
  rw [eval_C] at he
  rw [he,map_one]

lemma divisor_power {s : ℕ} {p : Uni} (he : eval 0 p = 1)
    (hd : p ∣ X * (1+X)^s) : ∃ k : ℕ, p = (1+X)^k := by
  have cop : IsCoprime p X := by
    apply IsCoprime.symm
    rw [prime_X.coprime_iff_not_dvd,X_dvd_iff,coeff_zero_eq_eval_zero,he]
    exact one_ne_zero
  have prime : Prime (1+X : Uni) := by
    simpa [sub_eq_add_neg,add_comm] using prime_X_sub_C (-1:ℚ)
  obtain ⟨k,_,ha⟩ := (dvd_prime_pow prime s).mp (cop.dvd_of_dvd_mul_left hd)
  obtain ⟨u,hu⟩ := ha.symm
  have hv := congrArg (eval 0) hu
  rw [eval_mul,eval_pow,eval_add,eval_X,eval_one,add_zero,one_pow,one_mul,he] at hv
  refine ⟨k,?_⟩
  rw [←hu,unit_at_origin u.isUnit hv,mul_one]

lemma powers_at_origin {c : Row} (hc : 0 < c.card) (k : ℕ) :
    eval 0 (eval (-(1+X)^k) (RowRec.product (powers c))) = 0 := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hc)
  obtain ⟨d,rfl⟩ := Multiset.exists_cons_of_mem hi
  rw [powers_eval,Multiset.map_cons,Multiset.prod_cons,eval_mul]
  simp [eval_pow]

lemma lift_excluded {c : Row} (hc : validRow c) (k : ℕ) :
    eval (-(1+X)^k) (crest c) ≠ 0 := by
  intro h
  rw [crest,eval_add,eval_mul,eval_mul,eval_C,eval_X_pow,eval_add,eval_X,eval_one] at h
  have f := congrArg (fun p : Uni => p.coeff 1) h
  change (_ + _ : Uni).coeff 1 = (0:Uni).coeff 1 at f
  rw [coeff_add,linear_product,coeff_X_mul _ 0,coeff_zero,
    coeff_zero_eq_eval_zero (eval _ _),powers_at_origin hc.1] at f
  simp only [eval_add,eval_neg,eval_pow,eval_X,eval_one,add_zero,one_pow,neg_add_cancel,
    mul_zero,coeff_add,coeff_neg,coeff_one_add_X_pow,Nat.choose_one_right,coeff_one,
    ite_eq_right one_ne_zero] at f
  have hk : k=0 := by simpa using f
  subst k
  simp only [pow_zero,neg_add_cancel,mul_zero,zero_add] at h
  have he := (mul_eq_zero.mp h).resolve_left X_ne_zero
  rw [powers_eval] at he
  obtain ⟨i,hi,hh⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp he)
  have e := congrArg (fun p : Uni => p.coeff 1) hh
  have hn := (hc.2 i hi).ne'
  simp [coeff_one_add_X_pow,coeff_one,hn] at e

lemma proper_lift {c : Row} (hc : validRow c) {f : Bi} (hm : f.Monic)
    (hd : f ∣ crest c) (hu : eval 0 (f.coeff 0) ≠ 0) : f.natDegree = 0 := by
  by_contra hn
  obtain ⟨h,e⟩ := candidate_linear hm hd hu hn
  have d : f.coeff 0 ∣ X * (1+X)^c.sum := by
    rw [←crest_zero hc.1,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]
    exact (D7.HomRules.map_dvd (evalRingHom 0) hd)
  obtain ⟨k,hk⟩ := divisor_power e d
  apply lift_excluded hc k
  obtain ⟨g,he⟩ := hd
  rw [he,eval_mul,h,hk,eval_add,eval_X,eval_C,neg_add_cancel,zero_mul]

theorem crest_irreducible {c : Row} (hc : validRow c) : Irreducible (crest c) := by
  obtain ⟨hm,hd⟩ := crest_monic c
  rw [hm.irreducible_iff_natDegree]
  refine ⟨?_,fun f g hf hg he => ?_⟩
  · intro h
    rw [h,natDegree_one] at hd
    omega
  rcases simple_constant hc.1 he with h|h
  · exact .inl (proper_lift hc hf ⟨g,he.symm⟩ h)
  exact .inr (proper_lift hc hg ⟨f,he.symm.trans (mul_comm _ _)⟩ h)

theorem crest_injective : Function.Injective crest := by
  intro c d h
  have e := congrArg Polynomial.natDegree h
  rw [(crest_monic c).2,(crest_monic d).2] at e
  rw [crest,crest,Nat.succ.inj e] at h
  have hp := RowRec.product_injective (mul_left_cancel₀ (C_ne_zero.mpr X_ne_zero)
    (add_left_cancel h))
  apply Multiset.map_injective (f:=fun i => (1+X : Uni)^i) _ hp
  intro i j he
  have hh := congrArg (fun p : Uni => p.coeff 1) he
  simpa [coeff_one_add_X_pow] using hh

end D7.State
end

-- Original module D7.StateFlip
/-!
# Reversing the variable y at v = x

The common powers can be read directly from the number of children
and the terminal count. At the origin of the reversed coordinate,
a centre with positive effective degree retains just its selected
state. This separates all zero child rows in a single product.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {K : Type} [CommRing K] (x z a r : K)

def flippedLit (x z r : K) (j : Tag) :=
  (r^j.2.card + x*z^j.1) * terminalProd x z j.2

def flippedDark (k : K) (c : Row) :=
  k*(r^c.card+x) * terminalProd x z c + a*terminalProd (x*r) z c

def flippedBase (x z r : K) (s : Side) :=
  terminalProd x z (direct s) * ((positive s).map (flippedLit x z r)).prod

def flipped (s : Side) :=
  flippedBase x z r s *
    (r^effective s * ((zeroRows s).map (flippedDark x z a r r)).prod +
      x * z^Trunk.leaves s * ((zeroRows s).map (flippedDark x z a r 1)).prod)

def dimCount (s : Side) := darkCount s + (zeroRows s).card
def lightCount (s : Side) := ((positive s).map fun j => j.2.card).sum
def exponent (s : Side) := (lightCount s + dimCount s) + effective s

lemma exponent_eq (s : Side) : exponent s = (terminals s).card + (children s).card := by
  rw [exponent,lightCount,dimCount,effective,terminal_card_parts,litCount,
    zero_child_count,dark_total,zero_widths]
  omega

lemma exponent_total {s t u w : Side} (m : Match s t u w) :
    exponent s + exponent t = exponent u + exponent w := by
  have h := congrArg Multiset.card m.tips
  rw [Multiset.card_add,Multiset.card_add] at h
  have he := m.count
  simp only [allChildren,childData,Multiset.card_add,Multiset.card_map] at he
  rw [exponent_eq,exponent_eq,exponent_eq,exponent_eq]
  omega

variable (y g : K) (hr : r*y=1)

include hr in
lemma star_reverse (c : Row) :
    r^c.card * starProd x y z c = terminalProd (x*r) z c := by
  induction c using Multiset.induction_on with
  | empty => simp [starProd,terminalProd]
  | cons i c ih =>
    simp only [starProd,terminalProd,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,
      pow_succ] at ih ⊢
    rw [←ih]
    linear_combination r^c.card * (c.map fun j => y+x*z^j).prod * hr

include hr in
lemma lit_reverse (j : Tag) :
    r^j.2.card * litTerm x x y z x j = flippedLit x z r j := by
  have h : r^j.2.card * y^j.2.card = 1 := by rw [←mul_pow,hr,one_pow]
  rw [litTerm,flippedLit]
  linear_combination x*z^j.1 * terminalProd x z j.2 * h

include hr in
lemma dark_reverse (k : K) (c : Row) :
    r^(c.card+1) * darkTerm x x y z g k x c = flippedDark x z (r*g) r (r*k) c := by
  have h : r^c.card * y^c.card = 1 := by rw [←mul_pow,hr,one_pow]
  rw [darkTerm,flippedDark,pow_succ,←star_reverse x z r y hr]
  linear_combination r*k*x * terminalProd x z c * h

lemma dim_sum (s : Side) : ((zeroRows s).map fun c => c.card+1).sum = dimCount s := by
  rw [Multiset.sum_map_add,Multiset.map_const',Multiset.sum_replicate,dimCount,darkCount]
  simp

include hr in
lemma term_reverse (s : Side) (k : K) :
    r^(lightCount s + dimCount s) * ordinaryTerm x x y z g k x s =
      flippedBase x z r s * ((zeroRows s).map (flippedDark x z (r*g) r (r*k))).prod := by
  have e := funext (lit_reverse x z r y hr)
  have f := funext (dark_reverse x z r y g hr k)
  rw [ordinaryTerm,flippedBase,←e,←f,Multiset.prod_map_mul,Multiset.prod_map_mul,
    product_powers,product_powers,dim_sum,pow_add,lightCount]
  ring

include hr in
lemma side_reverse (s : Side) :
    r^exponent s * (leftState x x y z g s + x*rightState x x y z g s) =
      flipped x z (r*g) r s := by
  have e := term_reverse x z r y g hr s 1
  have f := term_reverse x z r y g hr s y
  rw [mul_one] at e
  rw [hr] at f
  have h : r^effective s * y^effective s = 1 := by rw [←mul_pow,hr,one_pow]
  rw [exponent,pow_add,leftState,rightState,flipped]
  linear_combination r^effective s * e + x*z^Trunk.leaves s*f +
    x*z^Trunk.leaves s * r^(lightCount s + dimCount s) * ordinaryTerm x x y z g y x s * h

end D7.State
end

-- Original module D7.StateHigh
/-!
# Highest-degree identity at two positive centres

Specialize at v = x. The y-scaled side products agree, first away
from the origin and hence identically as polynomials in 1/y.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side}

lemma fixed_core (x y z g : ℚ) (h : bothLit s t) :
    scaledCore (n:=2) x x y z g s t =
      y * ((leftState x x y z g s + x * rightState x x y z g s) *
        (leftState x x y z g t + x * rightState x x y z g t)) := by
  rw [positive_centres _ _ _ _ _ h.1 h.2,twoJoin]
  ring

lemma flipped_eq (m : Match s t u w) (h : bothLit s t)
    (x z a r : ℚ) (ha : (z-1)*a = 1+x) (hr : r ≠ 0) :
    flipped x z (a*(1-z*r)) r s * flipped x z (a*(1-z*r)) r t =
      flipped x z (a*(1-z*r)) r u * flipped x z (a*(1-z*r)) r w := by
  let g := a*(r⁻¹-z)
  have he : r⁻¹*(1+x)+g=z*(1+x+g) := by
    unfold g
    linear_combination (z-r⁻¹)*ha
  have e := m.core x x r⁻¹ z g he
  rw [fixed_core x _ _ _ h,fixed_core x _ _ _ ((recognize m).mp h)] at e
  have k := mul_left_cancel₀ (inv_ne_zero hr) e
  have f (b : Side) := side_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr) b
  have hg : r*g=a*(1-z*r) := by
    unfold g
    rw [←mul_assoc,mul_comm r a,mul_assoc,mul_sub,mul_inv_cancel₀ hr]
    ring
  rw [←hg,←f,←f,←f,←f,mul_mul_mul_comm,mul_mul_mul_comm (r^exponent u),
    ←pow_add,←pow_add,exponent_total m,k]

def flipPoly (x z a : ℚ) (s : Side) :=
  flipped (C x) (C z) (C a*(1-C z*X)) X s

lemma eval_flip (x z a r : ℚ) (s : Side) :
    eval r (flipPoly x z a s) = flipped x z (a*(1-z*r)) r s := by
  unfold flipPoly flipped flippedBase flippedDark flippedLit terminalProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]

theorem high_product (m : Match s t u w) (h : bothLit s t)
    (x z a : ℚ) (ha : (z-1)*a=1+x) :
    flipped x z a 0 s * flipped x z a 0 t = flipped x z a 0 u * flipped x z a 0 w := by
  have e : flipPoly x z a s * flipPoly x z a t = flipPoly x z a u * flipPoly x z a w := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro r hr
    change 0 < r at hr
    change eval r _ = eval r _
    rw [eval_mul,eval_mul,eval_flip,eval_flip,eval_flip,eval_flip]
    exact flipped_eq m h _ _ _ _ ha hr.ne'
  simpa only [eval_mul,eval_flip,mul_zero,sub_zero,mul_one] using congrArg (eval 0) e

end D7.State
end

-- Original module D7.StateMass
/-!
# Removing the known factors from the highest y coefficient

The ordinary factors at positive terminals are determined by the
positive row packets. The remaining powers of x and z depend only
on the original labels of positive vertices in the twice-pruned tree.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable (x z a : ℚ)

def positiveMass (s : Side) :=
  x*z^Trunk.leaves s * ((positive s).map fun p => x*z^p.1).prod

def terminalMass (l : Multiset Tag) := (l.map fun p => terminalProd x z p.2).prod
def darkMass (c : Row) := x*terminalProd x z c + a
def darkFactors (l : Multiset Row) := (l.map (darkMass x z a)).prod

lemma positive_size {s : Side} {p : Tag} (hp : p ∈ positive s) : 0 < p.2.card := by
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hp
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp (Multiset.mem_filter.mp hb).1).2

lemma flipped_base_zero (s : Side) :
    flippedBase x z 0 s =
      ((positive s).map fun p => x*z^p.1).prod * terminalMass x z (packet s) := by
  have e : (positive s).map (flippedLit x z 0) =
      (positive s).map (fun p => x*z^p.1 * terminalProd x z p.2) :=
    Multiset.map_congr rfl fun p hp => by
      simp only [flippedLit,zero_pow (positive_size hp).ne',zero_add]
  rw [flippedBase,e,Multiset.prod_map_mul,terminalMass,packet,Multiset.map_cons,
    Multiset.prod_cons,Multiset.map_map]
  simp only [Function.comp_def]
  ring

lemma dark_selected_zero (s : Side) :
    ((zeroRows s).map (flippedDark x z a 0 1)).prod = darkFactors x z a (zeroRows s) := by
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro c hc
  simp [flippedDark,zero_pow (zero_size hc).ne',darkMass,terminalProd,Multiset.map_const']

lemma flipped_regular {s : Side} (hs : 0 < effective s) :
    flipped x z a 0 s =
      positiveMass x z s * terminalMass x z (packet s) * darkFactors x z a (zeroRows s) := by
  rw [flipped,zero_pow hs.ne',zero_mul,zero_add,flipped_base_zero,dark_selected_zero,
    positiveMass]
  ring

lemma positiveMass_eq {s t u w : Side} (m : Match s t u w) (h : bothLit s t) :
    positiveMass x z s * positiveMass x z t = positiveMass x z u * positiveMass x z w := by
  obtain ⟨hu,hw⟩ := (recognize m).mp h
  have he := congrArg (fun l => ((l.filter fun k : Kind => k.2 ≠ 0).map
    (fun k => x*z^k.2)).prod) m.interior
  have hf {v : Side} (hv : Trunk.leaves v ≠ 0) :
      (({centreType v} : Multiset Kind).filter fun k => k.2 ≠ 0) = {centreType v} :=
    Multiset.filter_eq_self.mpr (by simp [centreType,hv])
  simp only [inner,centres,allChildren,Multiset.map_add,Multiset.filter_add,
    hf h.1,hf h.2,hf hu,hf hw,positive_types,Multiset.prod_add,Multiset.map_singleton,
    Multiset.prod_singleton,Multiset.map_map,Function.comp_def,childType] at he
  rw [positiveMass,positiveMass,positiveMass,positiveMass,mul_mul_mul_comm,
    mul_mul_mul_comm (x*z^Trunk.leaves u)]
  exact he

lemma rational_prod_pos {α : Type} (l : Multiset α) (f : α → ℚ)
    (h : ∀ a ∈ l, 0 < f a) : 0 < (l.map f).prod := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons]
    exact mul_pos (h a (Multiset.mem_cons_self _ _))
      (ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)))

lemma positiveMass_pos (hx : 0 < x) (hz : 0 < z) (s : Side) : 0 < positiveMass x z s :=
  mul_pos (by positivity) (rational_prod_pos _ _ (by intros; positivity))

lemma terminalMass_pos (hx : 0 < x) (hz : 0 < z) (l : Multiset Tag) :
    0 < terminalMass x z l := by
  apply rational_prod_pos
  intro p _
  apply rational_prod_pos
  intro i _
  positivity

end D7.State
end
