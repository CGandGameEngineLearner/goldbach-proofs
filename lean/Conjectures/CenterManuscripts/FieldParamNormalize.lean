import Mathlib
import Conjectures.CenterManuscripts.FieldParamUnique

namespace PointedGenerator

noncomputable section
open MvPolynomial IntermediateField
variable {K : Type} [Field K]
abbrev A (K : Type) [Field K] := MvPolynomial (Fin 2) K

variable {P : A K} {u : Fin 2 → K} {x : Fin 2 → RatFunc K} {i j : Fin 2}

/-- A nonmaximal prime containing the plane equation is the curve ideal. -/
lemma curve_ideal (hp : Irreducible P) {I : Ideal (A K)} (hi : I.IsPrime) (hpi : P ∈ I)
    {M : Ideal (A K)} (hm : M.IsPrime) (hlt : I < M) : I = Ideal.span {P} := by
  let J := Ideal.span ({P} : Set (A K))
  have hj : J.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have hJ : (⊥ : Ideal (A K)) < J := bot_lt_iff_ne_bot.mpr
    (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)
  have hji : J ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpi)
  by_contra hn
  have ha := Ideal.height_add_one_le_of_lt_of_isPrime hJ
  have hb := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hji (Ne.symm hn))
  have hc := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have bound : (3 : ℕ∞) ≤ M.height := by
    calc
      _ = (0 : ℕ∞) + 1 + 1 + 1 := by norm_num
      _ ≤ (⊥ : Ideal (A K)).height + 1 + 1 + 1 := by gcongr; exact bot_le
      _ ≤ _ := by grw [ha, hb, hc]
  have dim := (WithBot.coe_le_coe.mpr bound).trans
    (Ideal.height_le_ringKrullDim_of_isPrime (I := M))
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField K), Nat.card_fin] at dim
  norm_num at dim

lemma kernel [IsAlgClosed K] (hp : Irreducible P) (hx : aeval x P = 0)
    (hn : ¬ (IsAlgebraic K (x 0) ∧ IsAlgebraic K (x 1))) :
    RingHom.ker (aeval x : A K →ₐ[K] RatFunc K) = Ideal.span {P} := by
  let I := RingHom.ker (aeval x : A K →ₐ[K] RatFunc K)
  have hi : I.IsPrime := RingHom.ker_isPrime _
  obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal I hi.ne_top
  refine curve_ideal hp hi (RingHom.mem_ker.mpr hx) hm.isPrime (lt_of_le_of_ne hle ?_)
  intro he
  obtain ⟨v,hv⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hm
  have ha (l : Fin 2) : IsAlgebraic K (x l) := by
    have h : X l - C (v l) ∈ I := by
      unfold I
      rw [he,hv,mem_vanishingIdeal_singleton_iff]
      simp
    have hh := RingHom.mem_ker.mp h
    rw [map_sub, aeval_X, aeval_C] at hh
    rw [sub_eq_zero.mp hh]
    exact isAlgebraic_algebraMap _
  exact hn ⟨ha 0,ha 1⟩

/-- Functions of the generic point defined at the marked point, with residue. -/
def Value (x : Fin 2 → RatFunc K) (u : Fin 2 → K) (r : RatFunc K) (a : K) : Prop :=
  ∃ p q : A K, aeval u q ≠ 0 ∧ aeval u p = a * aeval u q ∧
    aeval x p = r * aeval x q

def Compatible (x : Fin 2 → RatFunc K) (u : Fin 2 → K) : Prop :=
  ∀ p : A K, aeval x p = 0 → aeval u p = 0

variable {r s : RatFunc K} {a b : K}

lemma Value.poly (x : Fin 2 → RatFunc K) (u : Fin 2 → K) (p : A K) :
    Value x u (aeval x p) (aeval u p) :=
  ⟨p,1,by simp,by simp,by simp⟩

lemma Value.coord (x : Fin 2 → RatFunc K) (u : Fin 2 → K) (l : Fin 2) :
    Value x u (x l) (u l) := by simpa using Value.poly x u (X l)

lemma Value.const (x : Fin 2 → RatFunc K) (u : Fin 2 → K) (a : K) :
    Value x u (algebraMap _ _ a) a := by simpa using Value.poly x u (C a)

lemma Value.zero : Value x u 0 0 := by simpa using Value.const x u 0

lemma Value.one : Value x u 1 1 := by simpa using Value.const x u 1

lemma Value.plus (h : Value x u r a) (g : Value x u s b) : Value x u (r+s) (a+b) := by
  obtain ⟨p,q,hq,hp,he⟩ := h
  obtain ⟨m,n,hn,hm,hf⟩ := g
  refine ⟨p*n+q*m,q*n,by rw [map_mul]; exact mul_ne_zero hq hn,?_,?_⟩
  · simp only [map_add,map_mul,hp,hm]
    ring
  · simp only [map_add,map_mul,he,hf]
    ring

lemma Value.times (h : Value x u r a) (g : Value x u s b) : Value x u (r*s) (a*b) := by
  obtain ⟨p,q,hq,hp,he⟩ := h
  obtain ⟨m,n,hn,hm,hf⟩ := g
  refine ⟨p*m,q*n,by rw [map_mul]; exact mul_ne_zero hq hn,?_,?_⟩
  · simp only [map_mul,hp,hm]
    ring
  · simp only [map_mul,he,hf]
    ring

lemma Value.minus (h : Value x u r a) (g : Value x u s b) : Value x u (r-s) (a-b) := by
  simpa [sub_eq_add_neg] using h.plus ((Value.const x u (-1)).times g)

lemma Value.nz (h : Value x u r a) (hc : Compatible x u) (ha : a ≠ 0) : r ≠ 0 := by
  obtain ⟨p,q,hq,hp,he⟩ := h
  rintro rfl
  rw [zero_mul] at he
  exact mul_ne_zero ha hq (hp.symm.trans (hc p he))

lemma Value.unique (h : Value x u r a) (g : Value x u r b) (hc : Compatible x u) : a = b := by
  by_contra hn
  exact (h.minus g).nz hc (sub_ne_zero.mpr hn) (sub_self _)

lemma Value.recip (h : Value x u r a) (hc : Compatible x u) (ha : a ≠ 0) :
    Value x u r⁻¹ a⁻¹ := by
  have hr := h.nz hc ha
  obtain ⟨p,q,hq,hp,he⟩ := h
  refine ⟨q,p,by rw [hp]; exact mul_ne_zero ha hq,?_,?_⟩
  · rw [hp,inv_mul_cancel_left₀ ha]
  · rw [he,inv_mul_cancel_left₀ hr]

lemma Value.power (h : Value x u r a) (n : ℕ) : Value x u (r^n) (a^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .one
  | succ _ ih => simp only [pow_succ]; exact ih.times h

lemma Value.aeval_poly (h : Value x u r a) (p : Polynomial K) :
    Value x u (Polynomial.aeval r p) (p.eval a) := by
  induction p using Polynomial.induction_on' with
  | add _ _ i j => rw [map_add,Polynomial.eval_add]; exact i.plus j
  | monomial n d =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact (Value.const x u d).times (h.power n)


abbrev c := algebraMap K (RatFunc K)

structure Center (x : Fin 2 → RatFunc K) (u : Fin 2 → K) (d : RatFunc K) : Prop where
  compat : Compatible x u
  van : Value x u d 0
  nz : d ≠ 0
  strip : ∀ {r a}, Value x u r a → ∃ z b, Value x u z b ∧ r - c a = d*z

lemma center [IsAlgClosed K] (hp : Irreducible P) (hx : aeval x P = 0)
    (hn : ¬ (IsAlgebraic K (x 0) ∧ IsAlgebraic K (x 1))) (hu : aeval u P = 0)
    (hij : i ≠ j) (hi : aeval u (pderiv i P) ≠ 0) : Center x u (x j - c (u j)) := by
  have hc : Compatible x u := by
    intro p h
    have hg : p ∈ RingHom.ker (aeval x : A K →ₐ[K] RatFunc K) := RingHom.mem_ker.mpr h
    rw [kernel hp hx hn] at hg
    obtain ⟨q,eq⟩ := Ideal.mem_span_singleton.mp hg
    rw [eq,map_mul,hu,zero_mul]
  obtain ⟨A,B,ha,e⟩ := PairedGerms.linearize u hij P
  have hv : aeval u A ≠ 0 := ha.symm ▸ hi
  have hA := Value.poly x u A
  have hB := Value.poly x u B
  have hw := ((Value.const x u (-1)).times hB).times (hA.recip hc hv)
  let d := x j - c (u j)
  have hd : Value x u d 0 := by
    simpa [d,c] using (Value.coord x u j).minus (Value.const x u (u j))
  have he : x i - c (u i) = d*(c (-1)*aeval x B*(aeval x A)⁻¹) := by
    have e' := congrArg (aeval x) e
    simp only [map_sub,map_add,map_mul,aeval_C,aeval_X,hx,hu,map_zero,sub_zero] at e'
    have hn' := hA.nz hc hv
    simp only [d,c,map_neg,map_one]
    field_simp
    linear_combination -e'
  have hz : d ≠ 0 := by
    intro h
    have hr (l : Fin 2) : IsAlgebraic K (x l) := by
      have hh : x l = c (u l) := by
        rcases PairedGerms.two_coords hij l with rfl | rfl
        · rw [h,zero_mul] at he
          exact sub_eq_zero.mp he
        · exact sub_eq_zero.mp h
      rw [hh]
      exact isAlgebraic_algebraMap _
    exact hn ⟨hr 0,hr 1⟩
  have split (p : PointedGenerator.A K) :
      ∃ s b, Value x u s b ∧ aeval x p - c (aeval u p) = d*s := by
    obtain ⟨D,E,_,ef⟩ := PairedGerms.linearize u hij p
    refine ⟨_,_, (hw.times (Value.poly x u D)).plus (Value.poly x u E),?_⟩
    have z := congrArg (aeval x) ef
    simp only [map_sub,map_add,map_mul,aeval_C,aeval_X] at z
    rw [z,he,mul_assoc,← mul_add]
  refine ⟨hc,hd,hz,?_⟩
  rintro r a ⟨p,q,hq,hp,hr⟩
  obtain ⟨s,b,hs,es⟩ := split p
  obtain ⟨t,z,ht,et⟩ := split q
  refine ⟨_,_, (hs.minus ((Value.const x u a).times ht)).times ((Value.poly x u q).recip hc hq),?_⟩
  have hq' := (Value.poly x u q).nz hc hq
  rw [hp,map_mul] at es
  change r - c a = d*((s-c a*t)*(aeval x q)⁻¹)
  field_simp
  linear_combination es - c a * et - hr


variable {d : RatFunc K}
def Deep (x : Fin 2 → RatFunc K) (u : Fin 2 → K) (d r : RatFunc K) : Prop :=
  ∀ n : ℕ, ∃ s b, Value x u s b ∧ r = d^n*s

def Order (x : Fin 2 → RatFunc K) (u : Fin 2 → K) (d r : RatFunc K) : Prop :=
  ∃ n : ℕ, ∃ s b, Value x u s b ∧ b ≠ 0 ∧ r = d^n*s

lemma deep_zero : Deep x u d 0 := fun n => ⟨0,0,.zero,by simp⟩

lemma Order.times (h : Order x u d r) (g : Order x u d s) : Order x u d (r*s) := by
  obtain ⟨n,t,b,ht,hb,rfl⟩ := h
  obtain ⟨m,v,a,hv,ha,rfl⟩ := g
  exact ⟨n+m,t*v,b*a,ht.times hv,mul_ne_zero hb ha,by rw [pow_add]; ring⟩

/-- An ideal formed by polynomials whose images vanish to every order. -/
def flat (x : Fin 2 → RatFunc K) (u : Fin 2 → K) (d : RatFunc K) : Ideal (A K) := by
  refine ⟨⟨⟨{p | Deep x u d (aeval x p)}, ?_⟩, ?_⟩, ?_⟩
  · intro p q hp hq n
    obtain ⟨s,a,hs,hp⟩ := hp n
    obtain ⟨t,b,ht,hq⟩ := hq n
    exact ⟨_,_,hs.plus ht,by rw [map_add,hp,hq,mul_add]⟩
  · change Deep x u d (aeval x 0)
    rw [map_zero]
    exact deep_zero
  · intro p q hq n
    obtain ⟨t,b,ht,hq⟩ := hq n
    exact ⟨_,_,(Value.poly x u p).times ht,by rw [smul_eq_mul,map_mul,hq]; ring⟩

namespace Center
variable (H : Center x u d)
include H

lemma finite_order (v : Value x u r a) (hn : ¬ Deep x u d r) : Order x u d r := by
  by_contra hf
  apply hn
  intro n
  induction n generalizing r a with
  | zero => exact ⟨r,a,v,by simp⟩
  | succ n ih =>
    have ha : a = 0 := by
      by_contra h
      exact hf ⟨0,r,a,v,h,by simp⟩
    obtain ⟨s,b,hs,e⟩ := H.strip v
    rw [ha,map_zero,sub_zero] at e
    have hn' : ¬ Deep x u d s := by
      intro hh
      apply hn
      intro n
      obtain ⟨t,c,ht,g⟩ := hh n
      exact ⟨_,_,H.van.times ht,by rw [e,g]; ring⟩
    have hf' : ¬ Order x u d s := by
      rintro ⟨m,t,c,ht,hc,g⟩
      exact hf ⟨m+1,t,c,ht,hc,by rw [e,g,pow_succ]; ring⟩
    obtain ⟨t,c,ht,g⟩ := ih hs hn' hf'
    exact ⟨t,c,ht,by rw [e,g,pow_succ]; ring⟩

lemma exclusive (hr : Order x u d r) (hf : Deep x u d r) : False := by
  obtain ⟨n,s,b,hs,hb,e⟩ := hr
  obtain ⟨t,a,ht,g⟩ := hf (n+1)
  rw [e,pow_succ,mul_assoc] at g
  have h := mul_left_cancel₀ (pow_ne_zero n H.nz) g
  rw [h] at hs
  exact hb (by simpa using hs.unique (H.van.times ht) H.compat)

lemma prime : (flat x u d).IsPrime := by
  constructor
  · intro hh
    have hf : (1 : A K) ∈ flat x u d := by rw [hh]; trivial
    change Deep x u d (aeval x 1) at hf
    rw [map_one] at hf
    exact H.exclusive ⟨0,1,1,.one,one_ne_zero,by simp⟩ hf
  · intro p q hpq
    by_contra! hh
    change Deep x u d (aeval x (p*q)) at hpq
    rw [map_mul] at hpq
    exact H.exclusive ((H.finite_order (Value.poly x u p) hh.1).times
      (H.finite_order (Value.poly x u q) hh.2)) hpq

lemma ideal_eq (hp : Irreducible P) (hx : aeval x P = 0)
    (hd : d = x j - c (u j)) : flat x u d = Ideal.span {P} := by
  have hm : (RingHom.ker (aeval u : A K →ₐ[K] K)).IsPrime := RingHom.ker_isPrime _
  refine curve_ideal hp H.prime ?_ hm (lt_of_le_not_ge ?_ ?_)
  · change Deep x u d (aeval x P)
    rw [hx]
    exact deep_zero
  · intro p h
    obtain ⟨s,b,v,e⟩ := h 1
    rw [pow_one] at e
    have vv := Value.poly x u p
    rw [e] at vv
    exact RingHom.mem_ker.mpr (by simpa using vv.unique (H.van.times v) H.compat)
  · intro h
    have hg := h (show X j - C (u j) ∈ RingHom.ker (aeval u : A K →ₐ[K] K) from
      RingHom.mem_ker.mpr (by simp))
    change Deep x u d (aeval x (X j - C (u j))) at hg
    rw [map_sub,aeval_X,aeval_C,← hd] at hg
    exact H.exclusive ⟨1,1,1,.one,one_ne_zero,by simp⟩ hg


lemma local_fraction (hp : Irreducible P) (hx : aeval x P = 0)
    (hd : d = x j - c (u j)) {z : RatFunc K} (hz : z ∈ adjoin K (Set.range x)) :
    (∃ b, Value x u z b) ∨ (∃ b, Value x u z⁻¹ b) := by
  by_cases h : z = 0
  · exact Or.inl ⟨0,h.symm ▸ Value.zero⟩
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_range_iff K x _).mp hz
  have aux (p : A K) (hn : aeval x p ≠ 0) : Order x u d (aeval x p) := by
    apply H.finite_order (Value.poly x u p)
    intro h
    change p ∈ flat x u d at h
    rw [H.ideal_eq hp hx hd] at h
    obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp h
    exact hn (by rw [map_mul,hx,zero_mul])
  obtain ⟨n,s,b,v,hb,e⟩ := aux p (by intro e; exact h (by rw [e,zero_div]))
  obtain ⟨m,t,a,w,ha,g⟩ := aux q (by intro e; exact h (by rw [e,div_zero]))
  have cancel {n m : ℕ} (hle : m ≤ n) {s t a b} (v : Value x u s b) (w : Value x u t a)
      (ha : a ≠ 0) : ∃ c, Value x u ((d^n*s)/(d^m*t)) c := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [pow_add,mul_assoc,mul_div_mul_left _ _ (pow_ne_zero m H.nz),div_eq_mul_inv]
    exact ⟨_, ((H.van.power k).times v).times (w.recip H.compat ha)⟩
  rw [e,g,inv_div]
  rcases le_total m n with hm|hn
  · exact Or.inl (cancel hm v w ha)
  · exact Or.inr (cancel hn w v hb)

omit H in
lemma invert (z : RatFunc K) : adjoin K {z⁻¹} = adjoin K {z} := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr ((adjoin K {z}).inv_mem (mem_adjoin_simple_self K z))
  · apply adjoin_simple_le_iff.mpr
    simpa using (adjoin K {z⁻¹}).inv_mem (mem_adjoin_simple_self K z⁻¹)

lemma generator (hp : Irreducible P) (hx : aeval x P = 0) (hd : d = x j - c (u j)) :
    ∃ z, Value x u z 0 ∧ adjoin K (Set.range x) = adjoin K {z} := by
  let E := adjoin K (Set.range x)
  let g := RatFunc.Luroth.generator E
  have hg : E = adjoin K {g} := RatFunc.Luroth.eq_adjoin_generator
  have mem : g ∈ E := hg.symm ▸ mem_adjoin_simple_self K g
  have aux : ∃ t b, Value x u t b ∧ E = adjoin K {t} := by
    rcases H.local_fraction hp hx hd mem with ⟨b,v⟩|⟨b,v⟩
    · exact ⟨g,b,v,hg⟩
    · exact ⟨_,_,v,hg.trans (invert g).symm⟩
  obtain ⟨t,b,v,he⟩ := aux
  refine ⟨t+c (-b), by simpa using v.plus (Value.const x u (-b)), ?_⟩
  exact he.trans (adjoin_simple_add_algebraMap t (-b)).symm

lemma transcendental (hd : d = x j - c (u j)) {z : RatFunc K}
    (he : adjoin K (Set.range x) = adjoin K {z}) : Transcendental K z := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨b,hb⟩
  have hm : d ∈ adjoin K (Set.range x) := by
    rw [hd]
    exact (adjoin K (Set.range x)).sub_mem (subset_adjoin K _ ⟨j,rfl⟩)
      ((adjoin K (Set.range x)).algebraMap_mem _)
  rw [he,hb,← RatFunc.algebraMap_eq_C,adjoin_simple_eq_bot_iff.mpr
    ((⊥ : IntermediateField K (RatFunc K)).algebraMap_mem b)] at hm
  obtain ⟨a,ha⟩ := mem_bot.mp hm
  have vv := Value.const x u a
  rw [ha] at vv
  exact H.nz (by rw [← ha,vv.unique H.van H.compat,map_zero])

end Center


variable {z : RatFunc K}

def substGen (z : RatFunc K) (hz : Transcendental K z) : RatFunc K →ₐ[K] RatFunc K :=
  (adjoin K {z}).val.comp (RatFunc.algEquivOfTranscendental z hz).toAlgHom

lemma subst_X (hz : Transcendental K z) : substGen z hz RatFunc.X = z :=
  RatFunc.algEquivOfTranscendental_X z hz

lemma subst_poly (hz : Transcendental K z) (p : Polynomial K) :
    substGen z hz (algebraMap (Polynomial K) (RatFunc K) p) = Polynomial.aeval z p := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap, ← Polynomial.aeval_algHom_apply, subst_X]

lemma subst_range (hz : Transcendental K z) :
    Set.range (substGen z hz) = (adjoin K {z} : Set (RatFunc K)) := by
  ext s
  constructor
  · rintro ⟨r,rfl⟩
    exact (RatFunc.algEquivOfTranscendental z hz r).property
  · intro h
    obtain ⟨r,e⟩ := (RatFunc.algEquivOfTranscendental z hz).surjective ⟨s,h⟩
    exact ⟨r, congrArg Subtype.val e⟩

lemma Value.mem (h : Value x u r a) (hc : Compatible x u) :
    r ∈ adjoin K (Set.range x) := by
  obtain ⟨p,q,hq,_,he⟩ := h
  have hq' : aeval x q ≠ 0 := fun e => hq (hc q e)
  exact (mem_adjoin_range_iff K x _).mpr ⟨p,q,(eq_div_iff hq').mpr he.symm⟩

lemma regular (hc : Compatible x u) (hz : Transcendental K z) (vz : Value x u z 0)
    (v : Value x u (substGen z hz r) a) :
    r.denom.eval 0 ≠ 0 ∧ r.num.eval 0 = a * r.denom.eval 0 := by
  have hdn := RatFunc.algebraMap_ne_zero r.denom_ne_zero
  have he := congrArg (substGen z hz) ((div_eq_iff hdn).mp r.num_div_denom)
  rw [map_mul,subst_poly,subst_poly] at he
  have vv := vz.aeval_poly r.num
  rw [he] at vv
  have h := vv.unique (v.times (vz.aeval_poly r.denom)) hc
  refine ⟨?_,h⟩
  intro hn
  have hn' : r.num.eval 0 = 0 := by rw [h,hn,mul_zero]
  exact (r.isCoprime_num_denom.map (Polynomial.evalRingHom 0)).ne_zero_or_ne_zero.elim
    (fun g => g hn') (fun g => g hn)

lemma vanishes (hc : Compatible x u) (hz : Transcendental K z) (vz : Value x u z 0)
    (v : Value x u r 0) (hm : r ∈ adjoin K {z}) :
    ∃ s a, Value x u s a ∧ r = z*s := by
  rw [← SetLike.mem_coe, ← subst_range hz] at hm
  obtain ⟨q,rfl⟩ := hm
  obtain ⟨hd,hn⟩ := regular hc hz vz v
  rw [zero_mul] at hn
  have h : Polynomial.X ∣ q.num := by
    simpa using (Polynomial.dvd_iff_isRoot (p := q.num) (a := (0:K))).mpr hn
  obtain ⟨p,hp⟩ := h
  refine ⟨_,_,(vz.aeval_poly p).times ((vz.aeval_poly q.denom).recip hc hd),?_⟩
  have e : substGen z hz q = Polynomial.aeval z q.num / Polynomial.aeval z q.denom :=
    RatFunc.algEquivOfTranscendental_apply z hz q
  rw [e,hp,map_mul,Polynomial.aeval_X,div_eq_mul_inv,mul_assoc]

lemma mobius (z : RatFunc K) (a b : K) (ha : a ≠ 0) (hn : c a + c b*z ≠ 0) :
    adjoin K {z} = adjoin K {z / (c a+c b*z)} := by
  let w := z / (c a+c b*z)
  let E := adjoin K {w}
  have hw := mem_adjoin_simple_self K w
  have ha' : c a ≠ 0 := (map_ne_zero_iff (c (K := K)) (c (K := K)).injective).mpr ha
  have e : 1 - c b*w = c a / (c a+c b*z) := by
    unfold w
    field_simp
    ring
  have hz : z = c a * w / (1 - c b*w) := by
    rw [e]
    unfold w
    field_simp
    rw [mul_div_cancel_right₀ _ (by rwa [mul_comm z])]
  apply le_antisymm
  · apply adjoin_simple_le_iff.mpr
    change z ∈ E
    rw [hz]
    exact E.div_mem (E.mul_mem (E.algebraMap_mem a) hw)
      (E.sub_mem E.one_mem (E.mul_mem (E.algebraMap_mem b) hw))
  · apply adjoin_simple_le_iff.mpr
    let F := adjoin K {z}
    have h := mem_adjoin_simple_self K z
    exact F.div_mem h (F.add_mem (F.algebraMap_mem a) (F.mul_mem (F.algebraMap_mem b) h))

lemma normalize (H : Center x u d) (hd : d = x j - c (u j))
    (vz : Value x u z 0) (he : adjoin K (Set.range x) = adjoin K {z}) :
    ∃ w, Value x u w 0 ∧ adjoin K (Set.range x) = adjoin K {w} ∧
      ∃ s a, Value x u s a ∧ d - w = w^3*s := by
  have hz := H.transcendental hd he
  obtain ⟨v,a,hv,ez⟩ := H.strip vz
  rw [map_zero,sub_zero] at ez
  obtain ⟨t,b,ht,ev⟩ := H.strip hv
  obtain ⟨l,k,hl,et⟩ := H.strip ht
  obtain ⟨m,n,hm,em⟩ := vanishes H.compat hz vz H.van (he ▸ H.van.mem H.compat)
  have one : v*m = 1 := by
    apply mul_left_cancel₀ H.nz
    rw [← mul_assoc,← ez,← em,mul_one]
  have ha : a ≠ 0 := by
    have g := hv.times hm
    rw [one] at g
    exact left_ne_zero_of_mul (by rw [g.unique .one H.compat]; exact one_ne_zero)
  let B := b/a
  let D := c a+c B*z
  have vd : Value x u D a := by
    simpa [D,c] using (Value.const x u a).plus ((Value.const x u B).times vz)
  have nd := vd.nz H.compat ha
  let w := z/D
  have vw : Value x u w 0 := by
    simpa [w,div_eq_mul_inv] using vz.times (vd.recip H.compat ha)
  have ew := he.trans (mobius z a B ha nd)
  refine ⟨w,vw,ew,?_⟩
  obtain ⟨r,p,vr,er⟩ := vanishes H.compat (H.transcendental hd ew) vw H.van
    (ew ▸ H.van.mem H.compat)
  have Hb : c B * c a = c b := by rw [← map_mul,show B*a = b from div_mul_cancel₀ b ha]
  have e : d - w = d^3*((c B*t-l)*D⁻¹) := by
    unfold w
    apply mul_right_cancel₀ nd
    rw [sub_mul,div_mul_cancel₀ _ nd,mul_assoc,mul_assoc,inv_mul_cancel₀ nd,mul_one]
    unfold D
    linear_combination (d*c B-1)*ez + (d^2*c B-d)*ev - d^2*et + d^2*Hb
  exact ⟨_,_, (vr.power 3).times (((Value.const x u B).times ht).minus hl |>.times
    (vd.recip H.compat ha)), by rw [e,er,mul_pow]; ring⟩


lemma jet {p s : RatFunc K} (a : K) (hs : PairedGerms.Reg s)
    (e : p - c a - RatFunc.X = RatFunc.X^3*s) :
    Polynomial.X^3 ∣ p.num - (Polynomial.C a + Polynomial.X)*p.denom := by
  apply PairedGerms.multiple (hs.times (PairedGerms.AtZero.poly p.denom).reg)
  have hdn := RatFunc.algebraMap_ne_zero p.denom_ne_zero
  have eh := (div_eq_iff hdn).mp p.num_div_denom
  simp only [PairedGerms.ι, PairedGerms.t, map_sub, map_mul, map_add,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X, eh]
  change p * PairedGerms.ι p.denom - (c a + RatFunc.X)*PairedGerms.ι p.denom =
    RatFunc.X^3*(s*PairedGerms.ι p.denom)
  linear_combination PairedGerms.ι p.denom * e

theorem pointed [IsAlgClosed K] (hp : Irreducible P) (hx : aeval x P = 0)
    (hn : ¬ (IsAlgebraic K (x 0) ∧ IsAlgebraic K (x 1))) (hu : aeval u P = 0)
    (hij : i ≠ j) (hi : aeval u (pderiv i P) ≠ 0) :
    ∃ y : Fin 2 → RatFunc K, aeval y P = 0 ∧ adjoin K (Set.range y) = ⊤ ∧
      (∀ l, (y l).denom.eval 0 ≠ 0 ∧ (y l).num.eval 0 = u l * (y l).denom.eval 0) ∧
      Polynomial.X^3 ∣ (y j).num - (Polynomial.C (u j) + Polynomial.X)*(y j).denom := by
  have H := center hp hx hn hu hij hi
  obtain ⟨z,vz,he⟩ := H.generator hp hx (j := j) rfl
  obtain ⟨w,vw,ew,s,b,vs,es⟩ := normalize H (j := j) rfl vz he
  have hw := H.transcendental (j := j) rfl ew
  let e := substGen w hw
  have hr : ∀ t ∈ adjoin K (Set.range x), ∃ r, e r = t := by
    intro t ht
    change t ∈ Set.range (substGen w hw)
    rw [subst_range, ← ew]
    exact ht
  choose y hy using fun l => hr (x l) (subset_adjoin K _ ⟨l,rfl⟩)
  refine ⟨y,?_,?_,?_,?_⟩
  · apply (show Function.Injective e from e.injective)
    rw [← AlgHom.comp_apply,comp_aeval,funext hy,hx,map_zero]
  · apply IntermediateField.map_injective e
    have he' : e ∘ y = x := funext hy
    rw [adjoin_map,← Set.range_comp,he',ew,← RatFunc.adjoin_X,adjoin_map,Set.image_singleton]
    rw [show e RatFunc.X = w from subst_X hw]
  · intro l
    apply regular H.compat hw vw
    rw [show substGen w hw (y l) = x l from hy l]
    exact Value.coord _ _ _
  · obtain ⟨q,rfl⟩ := hr s (vs.mem H.compat)
    obtain ⟨hd,hq⟩ := regular H.compat hw vw vs
    have hq' : PairedGerms.AtZero q b := ⟨_,_,hd,hq,q.num_div_denom.symm⟩
    apply jet _ hq'.reg
    apply (show Function.Injective e from e.injective)
    rw [map_sub,map_sub,hy,show c (u j) = algebraMap K (RatFunc K) (u j) from rfl,
      e.commutes,show e RatFunc.X = w from subst_X hw,map_mul,map_pow,show e RatFunc.X = w from subst_X hw]
    exact es

end
end PointedGenerator

theorem Conjectures.CenterManuscripts.FieldParamNormalize : (by
  classical
  exact let family := fun {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) (x : Fin 2 → RatFunc k) => MvPolynomial.aeval x p = 0 ∧ ¬ (IsAlgebraic k (x 0) ∧ IsAlgebraic k (x 1)); let norm := fun {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) (u : Fin 2 → k) (j : Fin 2) (x : Fin 2 → RatFunc k) => MvPolynomial.aeval x p = 0 ∧ IntermediateField.adjoin k (Set.range x) = ⊤ ∧ (∀ a, (x a).denom.eval 0 ≠ 0 ∧ (x a).num.eval 0 = u a * (x a).denom.eval 0) ∧ (Polynomial.X : Polynomial k)^3 ∣ (x j).num - (Polynomial.C (u j) + Polynomial.X) * (x j).denom; ∀ (K : Type) [Field K] [NumberField K] (h : MvPolynomial (Fin 2) K), let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) h; Irreducible f → ∀ (u : Fin 2 → K) (i j : Fin 2), i ≠ j → MvPolynomial.aeval u h = 0 → MvPolynomial.aeval u (MvPolynomial.pderiv i h) ≠ 0 → (∃ y, family f y) → ∃ x, norm f (fun a => algebraMap K L (u a)) j x) := by
  intro family norm K _ _ h L f hf u i j hij hu hi hpar
  obtain ⟨x,hx,hn⟩ := hpar
  let v := fun l => algebraMap K L (u l)
  have hv : MvPolynomial.aeval v f = 0 := by
    unfold v f
    rw [PairedGerms.base_change,hu,map_zero]
  have hv' : MvPolynomial.aeval v (MvPolynomial.pderiv i f) ≠ 0 := by
    unfold v f
    rw [MvPolynomial.pderiv_map,PairedGerms.base_change]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hi
  exact PointedGenerator.pointed hf hx hn hv hij hv'
