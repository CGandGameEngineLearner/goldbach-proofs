import Conjectures.ChromaticTrees.DiameterSevenReconstruction.PairRecover
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroBareInputs

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ZeroBareFinish
/-!
# Reconstruction of a single zero star with at least two positive children

Both sides may have positive children, or they may all be attached to
the distinguished leaf. An isolated centre in the two-centre model
means that it has no zero child; it may have arbitrarily many positive
neighbours.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

lemma isolated_by_rows (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (le : zeroRows s=zeroRows u) (ri : zeroRows t=zeroRows v)
    (hs : widths s ≠ 0) (ht : widths t=0) : allChildren s t=allChildren u v := by
  obtain ⟨a,b⟩ := bare_star_neighbours m e le ri hs ht
  have k := good_from_neighbours m e a.1 b.1
  have f : Seat.Fixed s u := ⟨e.left.1.trans e.right.1.symm,le⟩
  have g : Seat.Fixed t v := ⟨e.left.2.trans e.right.2.symm,ri⟩
  have h : Seat.Isolated t := ⟨e.left.2,State.width_empty ht⟩
  have r : Seat.Ready s := .inr (fun hz => hs (by simp [widths,hz]))
  have q : BrightGood t s v u := by
    rw [BrightGood,add_comm (Deck.bright t),add_comm (Deck.bright v)]
    exact k
  rw [show allChildren s t=allChildren t s from add_comm _ _,
    show allChildren u v=allChildren v u from add_comm _ _]
  exact Seat.isolated_children (exchange_left (exchange_right m)) g f h r q b.1 a.1

theorem BareStar.children_two (m : BareStar s t u v) (h : 2 ≤ countBright s t) :
    allChildren s t=allChildren u v := by
  have le := m.rows h
  have ri := (State.width_empty m.short).trans (State.width_empty m.short').symm
  exact isolated_by_rows m.compare (m.align_of_row le) le ri m.long m.short

theorem BareMatch.star_children_two (m : BareMatch s t u v) (hs : widths s ≠ 0)
    (ht : widths t=0) (h : 2 ≤ countBright s t) : allChildren s t=allChildren u v := by
  rcases m.orient_star hs ht with a|b
  · exact a.children_two h
  rw [show allChildren u v=allChildren v u from add_comm _ _]
  exact b.children_two h

theorem stars_two_children (m : Trunk.Match s t u v) (p : BarePair s t)
    (n : nu s t=1) (hs : widths s ≠ 0 ∨ widths t ≠ 0) (h : 2 ≤ countBright s t) :
    allChildren s t=allChildren u v := by
  have k : BareMatch s t u v := ⟨m,p,(star_centre_count m n).mp p⟩
  have no : ¬(widths s≠0 ∧ widths t≠0) := by
    intro h
    have h2 := (nu_two s t).mpr ⟨p.1,p.2,h⟩
    omega
  rcases hs with l|r
  · exact k.star_children_two l (not_not.mp (fun h => no ⟨l,h⟩)) h
  rw [show allChildren s t=allChildren t s from add_comm _ _,
    show allChildren u v=allChildren v u from add_comm _ _]
  exact k.flip.star_children_two r (not_not.mp (fun h => no ⟨h,r⟩))
    (by rwa [countBright,add_comm])

end D7.Zero
end

-- Original module D7.ZeroBareSolo
/-!
# A single positive child on the distinguished leaf

The location is forced by the depth of that half. The type of the
child, the number of zero children, and the direct count at the star
centre are already known before the distinguished weight is known.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

structure StarSolo (s t u v : Trunk.Side) (j k : Tag) : Prop extends BareStar s t u v where
  none : positive s=0
  none' : positive u=0
  child : positive t={j}
  child' : positive v={k}
  types : childType j=childType k

variable {s t u v : Trunk.Side} {j k : Tag}

lemma BareStar.solo (m : BareStar s t u v) (h : countBright s t=1) :
    ∃ j k, StarSolo s t u v j k := by
  have a := (solo_cases h).resolve_left (fun z => m.opp.1 z.other)
  have b := (solo_cases (m.count.symm.trans h)).resolve_left (fun z => m.opp.2 z.other)
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp a.one
  obtain ⟨k,hk⟩ := Multiset.card_eq_one.mp b.one
  have eq := m.roots
  rw [a.other,b.other,zero_add,zero_add,hj,hk,Multiset.map_singleton,Multiset.map_singleton] at eq
  exact ⟨j,k,m,a.other,b.other,hj,hk,Multiset.singleton_inj.mp eq⟩

lemma StarSolo.swap (m : StarSolo s t u v j k) : StarSolo u v s t k j :=
  ⟨⟨m.symm,m.long',m.short',m.long,m.short,m.head.symm,m.spokes.symm⟩,
    m.none',m.none,m.child',m.child,m.types.symm⟩

lemma StarSolo.lone (m : StarSolo s t u v j k) : Solo t s :=
  ⟨by rw [m.child,Multiset.card_singleton],m.none⟩

lemma StarSolo.darks (m : StarSolo s t u v j k) :
    (zeroRows s).card=(zeroRows u).card := by
  simpa only [zero_widths] using m.counts

lemma StarSolo.direct_count (m : StarSolo s t u v j k) :
    (Trunk.direct s).card=(Trunk.direct u).card := m.passive_direct m.none m.none'

lemma StarSolo.sizes (m : StarSolo s t u v j k) : j.2.card=k.2.card := congrArg Prod.fst m.types
lemma StarSolo.roots_eq (m : StarSolo s t u v j k) : j.1=k.1 := congrArg Prod.snd m.types

lemma StarSolo.size (m : StarSolo s t u v j k) : 0 < j.2.card :=
  State.positive_size (s:=t) (by rw [m.child];simp)

lemma StarSolo.child_known (m : StarSolo s t u v j k) (ha : Trunk.direct t=0)
    (hb : Trunk.direct v=0) : j=k := by
  have h : degree t=degree v := by
    rw [direct_total,direct_total,m.short,m.short',m.child,m.child',Multiset.card_singleton,
      Multiset.card_singleton,ha,hb]
  have e := m.align_of_weight h
  have ff : Aligned t s v u :=
    ⟨e.left.symm,e.right.symm,e.headB,e.headA,e.sizesB,e.sizesA⟩
  have h' := m.lone.equal m.swap.lone m.flip.compare ff
  rw [m.child,m.child'] at h'
  exact Multiset.singleton_inj.mp h'

lemma StarSolo.high_value (m : StarSolo s t u v j k) (x z a : ℚ) (ha : (z-1)*a=1+x) :
    x^2 * testMass x z a t s + rarePart x z a t s =
    x^2 * testMass x z a v u + rarePart x z a v u := by
  rw [←rare_limit _ _ _ m.lone m.first.symm,←rare_limit _ _ _ m.swap.lone m.second.symm]
  exact m.flip.high (by rw [m.lone.count];omega) x z a ha

end D7.Zero
end

-- Original module D7.ZeroBareSoloJet
/-!
# Removing all irrelevant factors from the endpoint expansion

The parameter x is kept as an indeterminate. Multiplication by
(z-1)^q clears the pole in the part which survives the reversal only
at the singleton boundary. The regular test mass has a known constant,
so the first three coefficients of the residual polynomial agree.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

def emptySwitch (s : Trunk.Side) : ℚ := 0^(direct s).card
def shortSwitch (p : ℕ) : ℚ := 0^(p-1)
def signedPower (q : ℕ) (z : ℚ) := (-1:ℚ)^q * (z-1)^q
def residualKey (q : ℕ) (A z : ℚ) : R :=
  C A * (1+X)^q - C (signedPower q z)

def singletonProbe (q : ℕ) (A z H τ I : ℚ) (l : Row) : R :=
  ((C τ + X*C H)*residualKey q A z + X*C (H*signedPower q z*I)) * terminalSeries 1 z l

def soloProbe (s t : Trunk.Side) (j : Tag) (z : ℚ) :=
  singletonProbe (zeroRows s).card (emptySwitch s) z (z^j.1) (shortSwitch j.2.card)
    (emptySwitch t) j.2

def reversedParam (z : ℚ) : R := C ((z-1)⁻¹) * (1+X)
def leadingSample (z : ℚ) (s t : Trunk.Side) : R := testMass X (C z) (reversedParam z) t s

lemma terminal_sample (x z : ℚ) (c : Row) :
    eval x (terminalSeries 1 z c) = terminalProd x z c := by
  simp [terminalSeries,terminalProd,eval_multiset_prod,Multiset.map_map]

lemma parameter_sample (x z : ℚ) :
    eval x (reversedParam z) = (z-1)⁻¹*(1+x) := by simp [reversedParam]

lemma leading_sample (x z : ℚ) (s t : Trunk.Side) :
    eval x (leadingSample z s t) = testMass x z ((z-1)⁻¹*(1+x)) t s := by
  have k (s : Trunk.Side) :
      eval x (adjustment (reversedParam z) s) = adjustment ((z-1)⁻¹*(1+x)) s := by
    unfold adjustment
    split_ifs <;> simp [eval_mul,eval_pow,parameter_sample]
  simp only [leadingSample,testMass,eval_add,eval_mul,eval_X,k]
  unfold selectedMass terminalProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map,parameter_sample]

variable {s t u v : Trunk.Side} {j k : Tag}

lemma StarSolo.probe_sample (m : StarSolo s t u v j k) (x z : ℚ) (hz : z ≠ 1) :
    eval x (reversedParam z) * eval x (soloProbe s t j z) =
      (z-1)^(zeroRows s).card * rarePart x z ((z-1)⁻¹*(1+x)) t s := by
  have h : (0:ℚ)^j.2.card = 0 := zero_pow m.size.ne'
  have e : (z-1)^(zeroRows s).card * ((z-1)⁻¹*(1+x))^(zeroRows s).card =
      (1+x)^(zeroRows s).card := by
    rw [←mul_pow,←mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hz),one_mul]
  rw [rarePart,third_empty _ _ m.none,rare_shape,rare_shape,third_shape,soloProbe,
    singletonProbe,residualKey,parameter_sample,eval_mul,terminal_sample]
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_sub,eval_one,m.child,
    State.width_empty m.short,Multiset.card_zero,pow_zero,Multiset.map_singleton,
    Multiset.prod_singleton,m.none,Multiset.map_zero,Multiset.prod_zero,
    flippedLit,topLit,h,emptySwitch,shortSwitch,signedPower]
  linear_combination -((z-1)⁻¹*(1+x)*(0:ℚ)^(direct s).card*
    (0^(j.2.card-1)+x*z^j.1)*terminalProd x z j.2)*e

lemma StarSolo.sample_identity (m : StarSolo s t u v j k) {z : ℚ} (hz : z ≠ 1) :
    C ((z-1)^(zeroRows s).card) * (X^2 * leadingSample z s t) +
      reversedParam z * soloProbe s t j z =
    C ((z-1)^(zeroRows s).card) * (X^2 * leadingSample z u v) +
      reversedParam z * soloProbe u v k z := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℚ)).mono
  intro x _
  change eval x _ = eval x _
  simp only [eval_add,eval_mul,eval_X_pow,eval_C,leading_sample]
  rw [m.probe_sample _ _ hz,m.swap.probe_sample _ _ hz,←m.darks,←mul_add,←mul_add]
  apply congrArg (_ * ·)
  exact m.high_value _ _ _ (by rw [←mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hz),one_mul])

end D7.Zero
end

-- Original module D7.ZeroBareSoloTest
/-!
# Cancellation through the quadratic coefficient at x = 0

The leading mass term carries a factor x². Its constant before that
factor is known at both trees. Since the reverse parameter has nonzero
constant, equality holds through degree two for the residual probes.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

lemma same_two_cancel {P U V : R} (hp : P.coeff 0 ≠ 0)
    (e : SameTwo (P*U) (P*V)) : SameTwo U V := by
  obtain ⟨a,b,c⟩ := e
  rw [zero_product_coeff,zero_product_coeff] at a
  have k := mul_left_cancel₀ hp a
  rw [one_product_coeff,one_product_coeff,k] at b
  have l := mul_left_cancel₀ hp (add_right_cancel b)
  rw [two_product_coeff,two_product_coeff,k,l] at c
  exact ⟨k,l,mul_left_cancel₀ hp (add_right_cancel c)⟩

lemma remove_quadratic {P Q A B U V : R} (hp : P.coeff 0 ≠ 0)
    (hb : A.coeff 0=B.coeff 0)
    (he : Q*(X^2*A) + P*U = Q*(X^2*B) + P*V) : SameTwo U V := by
  apply same_two_cancel hp
  have eq (i : ℕ) (hi : i≤2) : (P*U).coeff i = (P*V).coeff i := by
    have r := congrArg (fun p : R => p.coeff i) he
    rw [coeff_add,coeff_add,←mul_assoc,←mul_assoc,mul_comm Q,mul_assoc,mul_assoc,
      coeff_X_pow_mul',coeff_X_pow_mul'] at r
    have k : i-2=0 := by omega
    rw [k,zero_product_coeff,zero_product_coeff,hb] at r
    exact add_left_cancel r
  exact ⟨eq 0 (by decide),eq 1 (by decide),eq 2 le_rfl⟩

variable {s t u v : Trunk.Side} {j k : Tag}

lemma selected_empty (z a : ℚ) (ht : widths t=0) (hj : positive t={j}) :
    selectedMass 0 z a t=z^j.1 := by
  simp [selectedMass,hj,width_empty ht,terminalProd,Multiset.map_const']

lemma StarSolo.leading_equal (m : StarSolo s t u v j k) (z : ℚ) :
    (leadingSample z s t).coeff 0 = (leadingSample z u v).coeff 0 := by
  rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,leading_sample,leading_sample,
    testMass,testMass,selected_empty _ _ m.short m.child,selected_empty _ _ m.short' m.child',
    clean_lit m.opp.1 _,clean_lit m.opp.2 _,m.roots_eq]
  simp [adjustment,m.none,m.none',m.direct_count,m.darks,effective]

theorem StarSolo.probe (m : StarSolo s t u v j k) {z : ℚ} (hz : z≠1) :
    SameTwo (singletonProbe (zeroRows s).card (emptySwitch s) z (z^j.1)
          (shortSwitch j.2.card) (emptySwitch t) j.2)
        (singletonProbe (zeroRows s).card (emptySwitch s) z (z^j.1)
          (shortSwitch j.2.card) (emptySwitch v) k.2) := by
  have h : (reversedParam z).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,parameter_sample,add_zero,mul_one]
    exact inv_ne_zero (sub_ne_zero.mpr hz)
  have e := remove_quadratic h (m.leading_equal z) (m.sample_identity hz)
  have f : emptySwitch s=emptySwitch u := by rw [emptySwitch,emptySwitch,m.direct_count]
  simpa only [soloProbe,m.darks,m.roots_eq,m.sizes,f] using e

end D7.Zero
end

-- Original module D7.ZeroBareSoloSlope
/-!
# The two equations on the singleton row

The switch τ is one exactly for a one-terminal row. In the quadratic
equation it multiplies that row's second elementary coefficient, which
is zero in either case.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

lemma key_base (q : ℕ) (A z : ℚ) :
    (residualKey q A z).coeff 0 = A - signedPower q z := by
  simp [residualKey,coeff_one_add_X_pow]

lemma key_slope (q : ℕ) (A z : ℚ) : (residualKey q A z).coeff 1 = q*A := by
  simp [residualKey,coeff_one_add_X_pow,mul_comm]

lemma series_base (z : ℚ) (c : Row) : (terminalSeries 1 z c).coeff 0 = 1 := by
  simpa using (terminals_two (one_ne_zero : (1:ℚ) ≠ 0) z c).base

lemma series_linear (z : ℚ) (c : Row) : (terminalSeries 1 z c).coeff 1 = labelSum z c := by
  simpa using (terminals_two (one_ne_zero : (1:ℚ) ≠ 0) z c).slope

lemma switch_zero {p : ℕ} (h : 2 ≤ p) : shortSwitch p=0 :=
  zero_pow (by omega)

lemma series_quad (z : ℚ) {c : Row} (hc : 0 < c.card) :
    shortSwitch c.card * (terminalSeries 1 z c).coeff 2 = 0 := by
  by_cases h : 2 ≤ c.card
  · rw [switch_zero h,zero_mul]
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp (show c.card=1 by omega)
  rw [terminalSeries,Multiset.map_singleton,Multiset.prod_singleton,coeff_add,
    coeff_X_mul _ 1,coeff_C,coeff_C]
  simp

lemma probe_linear (q : ℕ) (A z H τ I : ℚ) (c : Row) :
    (singletonProbe q A z H τ I c).coeff 1 =
      τ*(A-signedPower q z)*labelSum z c +
        (τ*(q*A)+H*(A-signedPower q z)+H*signedPower q z*I) := by
  rw [singletonProbe,one_product_coeff,series_base,series_linear,coeff_add,coeff_add,
    zero_product_coeff,one_product_coeff,key_base,key_slope]
  simp

lemma probe_quadratic (q : ℕ) (A z H τ I : ℚ) (c : Row)
    (hc : τ*(terminalSeries 1 z c).coeff 2 = 0) :
    (singletonProbe q A z H τ I c).coeff 2 =
      (τ*(q*A)+H*(A-signedPower q z)+H*signedPower q z*I)*labelSum z c +
        (τ*(residualKey q A z).coeff 2+H*(q*A)) := by
  rw [singletonProbe,two_product_coeff,series_base,series_linear,
    coeff_add,coeff_add,coeff_add,zero_product_coeff,one_product_coeff,two_product_coeff,
    key_base,key_slope]
  simp
  rcases mul_eq_zero.mp hc with h|h
  · exact .inl (.inl h)
  exact .inr h

variable {s t u v : Trunk.Side} {j k : Tag}

lemma StarSolo.first_probe (m : StarSolo s t u v j k) {z : ℚ} (hz : z ≠ 1) :
    let q := (zeroRows s).card
    let A := emptySwitch s
    let τ := shortSwitch j.2.card
    let H := z^j.1
    let r := signedPower q z
    τ*(A-r)*(labelSum z j.2-labelSum z k.2)+H*r*(emptySwitch t-emptySwitch v)=0 := by
  have e := (m.probe hz).slope
  rw [probe_linear,probe_linear] at e
  dsimp only
  linear_combination e

lemma StarSolo.second_probe (m : StarSolo s t u v j k) {z : ℚ} (hz : z ≠ 1) :
    let q := (zeroRows s).card
    let A := emptySwitch s
    let τ := shortSwitch j.2.card
    let H := z^j.1
    let r := signedPower q z
    (τ*(q*A)+H*(A-r)+H*r*emptySwitch t)*labelSum z j.2 =
      (τ*(q*A)+H*(A-r)+H*r*emptySwitch v)*labelSum z k.2 := by
  have e := (m.probe hz).quad
  rw [probe_quadratic _ _ _ _ _ _ _ (series_quad z m.size),
    probe_quadratic _ _ _ _ _ _ _ (by rw [m.sizes];exact series_quad z m.swap.size)] at e
  exact add_right_cancel e

end D7.Zero
end

-- Original module D7.ZeroBareSoloSwitch
/-!
# Detecting whether the distinguished centre has direct terminals

A change of the switch forces the positive child to have size one.
The two coefficient equations then imply a polynomial identity whose
value at z = 1 forces the other switch to vanish. Substitution back
into the linear equation would change the number of terminal labels.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

lemma switch_on {s : Trunk.Side} (h : direct s=0) : emptySwitch s=1 := by
  simp [emptySwitch,h]

lemma switch_off {s : Trunk.Side} (h : direct s≠0) : emptySwitch s=0 :=
  zero_pow (mt Multiset.card_eq_zero.mp h)

lemma value_one (l : Row) : eval 1 (labelColumn l) = l.card := by
  induction l using Multiset.induction_on with
  | empty => simp [labelColumn,RowRec.form]
  | cons i l ih =>
    simp [labelColumn,RowRec.form,RowRec.curve,add_comm] at ih ⊢
    rw [ih,add_comm]

lemma value_sample (l : Row) (z : ℚ) : eval z (labelColumn l) = labelSum z l := by
  induction l using Multiset.induction_on with
  | empty => simp [labelColumn,RowRec.form,labelSum]
  | cons i l ih =>
    simp [labelColumn,RowRec.form,RowRec.curve,labelSum] at ih ⊢
    exact ih

lemma signed_ne {z : ℚ} (hz : 1<z) (q : ℕ) : signedPower q z ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (sub_ne_zero.mpr hz.ne'))

lemma polynomial_on_grid {P Q : R} (h : ∀ z : ℚ, 1<z → eval z P=eval z Q) : P=Q := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (1:ℚ)).mono
  exact fun _ hz => h _ hz

variable {s t u v : Trunk.Side} {j k : Tag}

lemma StarSolo.switch_condition (m : StarSolo s t u v j k)
    (ht : direct t=0) (hv : direct v≠0) {z : ℚ} (hz : 1<z) :
    let q := (zeroRows s).card
    let A := emptySwitch s
    let r := signedPower q z
    j.2.card=1 ∧ (A-r)*(labelSum z j.2-z^j.1) = q*A ∧
      (A-r)*(labelSum z j.2-labelSum z k.2)+z^j.1*r=0 := by
  have a := m.first_probe hz.ne'
  have b := m.second_probe hz.ne'
  dsimp only at a b ⊢
  rw [switch_on ht,switch_off hv,sub_zero,mul_one] at a
  rw [switch_on ht,switch_off hv,mul_one,mul_zero,add_zero] at b
  have h : z^j.1 * signedPower (zeroRows s).card z ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (zero_lt_one.trans hz).ne') (signed_ne hz _)
  have l : j.2.card=1 := by
    have hp := m.size
    by_contra hn
    rw [switch_zero (by omega),zero_mul,zero_mul,zero_add] at a
    exact h a
  have e : shortSwitch j.2.card=1 := by simp [l,shortSwitch]
  rw [e,one_mul] at a b
  have ne : labelSum z j.2-labelSum z k.2 ≠ 0 := by
    intro he
    rw [he,mul_zero,zero_add] at a
    exact h a
  refine ⟨l,?_,a⟩
  apply mul_right_cancel₀ ne
  linear_combination labelSum z j.2*a-b

lemma StarSolo.switch_impossible (m : StarSolo s t u v j k) (ht : direct t=0) (hv : direct v≠0) :
    False := by
  let q := (zeroRows s).card
  let A := emptySwitch s
  have size := (m.switch_condition ht hv (z:=2) (by norm_num)).1
  have hp : 0 < q := by
    have k := Multiset.card_pos.mpr m.long
    rwa [zero_widths] at k
  have e : (C A-(-1:R)^q*(X-1)^q)*(labelColumn j.2-X^j.1) = C ((q:ℚ)*A) := by
    apply polynomial_on_grid
    intro z hz
    simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_neg,eval_one,eval_X,value_sample]
    exact (m.switch_condition ht hv hz).2.1
  have g := congrArg (eval 1) e
  rw [eval_mul,eval_sub (p:=labelColumn _),value_one,size,Nat.cast_one,eval_X_pow,
    one_pow,sub_self,mul_zero,eval_C] at g
  have ha := (mul_eq_zero.mp g.symm).resolve_left (Nat.cast_ne_zero.mpr hp.ne')
  have u : labelColumn j.2-labelColumn k.2 = X^j.1 := by
    apply polynomial_on_grid
    intro z hz
    rw [eval_sub,value_sample,value_sample,eval_X_pow]
    have r := (m.switch_condition ht hv hz).2.2
    change (A-signedPower q z)*_ + z^j.1*signedPower q z=0 at r
    rw [ha] at r
    apply mul_left_cancel₀ (signed_ne hz q)
    linear_combination -r
  have l := congrArg (eval 1) u
  rw [eval_sub,value_one,value_one,m.sizes,sub_self,eval_X_pow,one_pow] at l
  exact zero_ne_one l

lemma StarSolo.switch (m : StarSolo s t u v j k) : direct t=0 ↔ direct v=0 :=
  ⟨fun h => not_not.mp (m.switch_impossible h),fun h => not_not.mp (m.swap.switch_impossible h)⟩

end D7.Zero
end

-- Original module D7.ZeroBareSoloRecover
/-!
# Recovering the unique positive child and the remaining star

When the distinguished centre has no direct terminal its degree is
known. Otherwise the coefficient of the label sum is nonzero for all
z > 2. In either case the additional singleton terms agree, leaving
exactly the same mass equation as in the larger case.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side} {j k : Tag}

lemma switch_bound (s : Trunk.Side) : |emptySwitch s| ≤ 1 := by
  by_cases h : direct s=0
  · rw [switch_on h,abs_one]
  rw [switch_off h,abs_zero];exact zero_le_one

lemma key_nz (s : Trunk.Side) {q : ℕ} (hq : 0 < q) {z : ℚ} (hz : 2<z) :
    emptySwitch s - signedPower q z ≠ 0 := by
  have h : 1 < |signedPower q z| := by
    rw [signedPower,abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_pos (by linarith : 0 < z-1)]
    exact one_lt_pow₀ (by linarith) hq.ne'
  intro h'
  rw [←sub_eq_zero.mp h'] at h
  exact (switch_bound s).not_gt h

lemma StarSolo.switch_eq (m : StarSolo s t u v j k) : emptySwitch t=emptySwitch v := by
  by_cases h : direct t=0
  · rw [switch_on h,switch_on (m.switch.mp h)]
  rw [switch_off h,switch_off (mt m.switch.mpr h)]

lemma StarSolo.label_value (m : StarSolo s t u v j k) (ht : direct t≠0)
    {z : ℚ} (hz : 2<z) : labelSum z j.2=labelSum z k.2 := by
  have hp := Multiset.card_pos.mpr m.long
  rw [zero_widths] at hp
  have h := key_nz s hp hz
  have h' : z≠1 := by linarith
  by_cases hc : j.2.card=1
  · have f : shortSwitch j.2.card=1 := by simp [hc,shortSwitch]
    have a := m.first_probe h'
    dsimp only at a
    rw [f,one_mul,m.switch_eq,sub_self,mul_zero,add_zero] at a
    exact sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left h)
  have b := m.second_probe h'
  have hn : 2 ≤ j.2.card := by have := m.size;omega
  dsimp only at b
  rw [switch_zero hn,zero_mul,zero_add,←m.switch_eq,switch_off ht,mul_zero,add_zero] at b
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by linarith : z≠0)) h) b

lemma StarSolo.child_eq (m : StarSolo s t u v j k) : j=k := by
  by_cases h : direct t=0
  · exact m.child_known h (m.switch.mp h)
  refine Prod.ext m.roots_eq (RowRec.curve_injective ?_)
  change labelColumn j.2 = labelColumn k.2
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (2:ℚ)).mono
  intro z hz
  change eval z _ = eval z _
  rw [value_sample,value_sample]
  exact m.label_value h hz

lemma StarSolo.rare (m : StarSolo s t u v j k) (x z a : ℚ) :
    rarePart x z a t s = rarePart x z a v u := by
  have h : (0:ℚ)^(direct t).card=0^(direct v).card := m.switch_eq
  simp only [rarePart,rare_shape,third_shape,m.child,m.child',m.child_eq,m.none,m.none',
    m.darks,m.direct_count,State.width_empty m.short,State.width_empty m.short',h]

lemma StarSolo.mass (m : StarSolo s t u v j k) : MassPair t s v u := by
  refine ⟨m.flip.compare,m.flip.dark,m.flip.roots,?_⟩
  intro x z a hx ha
  have e := m.high_value x z a ha
  rw [m.rare] at e
  exact mul_left_cancel₀ (pow_ne_zero _ hx) (add_right_cancel e)

theorem StarSolo.rows_eq (m : StarSolo s t u v j k) :
    zeroRows t + zeroRows s = zeroRows v + zeroRows u := by
  have ht := Multiset.card_pos.mpr m.long
  rw [zero_widths] at ht
  have he : direct s=0 ↔ direct u=0 := by
    rw [←Multiset.card_eq_zero,←Multiset.card_eq_zero,m.direct_count]
  by_cases nt : 1 < (zeroRows s).card ∨ direct s ≠ 0
  · have nv : 1 < (zeroRows u).card ∨ direct u ≠ 0 :=
      nt.imp (fun h => h.trans_eq m.darks) (mt he.mpr)
    have ps : Passive s := ⟨m.none,ht,nt⟩
    have pu : Passive u := ⟨m.none',ht.trans_eq m.darks,nv⟩
    have eq := m.mass.coupled m.opp.1 m.opp.2 ps pu
    have hp := (active_extracted ps pu eq).2.1
    have e := m.align_of_weight (m.weight_from_packets m.none m.none' hp)
    obtain ⟨l,r,_⟩ := m.mass.corrected m.opp.1 m.opp.2 ps pu (congrArg₂ (·+·) e.sizesB e.sizesA)
    rw [l,r]
  have hd : direct s=0 := not_not.mp (fun h => nt (.inr h))
  have hs : (zeroRows s).card=1 := by omega
  exact m.mass.clean_rows ⟨clean_lit m.opp.1,solitary_clean m.none hs hd⟩
    ⟨clean_lit m.opp.2,solitary_clean m.none' (m.darks.symm.trans hs) (he.mp hd)⟩

theorem StarSolo.recover (m : StarSolo s t u v j k) :
    allChildren s t = allChildren u v := by
  apply Trunk.combine
  · rw [add_comm,add_comm (zeroRows u),m.rows_eq]
  rw [m.child,m.child',m.none,m.none',m.child_eq]

end D7.Zero
end

-- Original module D7.ZeroBareStarGraph
/-!
# The graph conclusion with a nontrivial single star at two zero centres

Only the presentation of the first tree is classified. Its opposite
centre has a positive child, so the singleton boundary and the higher
cases exhaust the possibilities.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

theorem BareStar.recover (m : BareStar s t u v) :
    allChildren s t = allChildren u v := by
  by_cases h : 2 ≤ countBright s t
  · exact m.children_two h
  have ht := Multiset.card_pos.mpr m.opp.1
  obtain ⟨_,_,e⟩ := m.solo (by unfold countBright at *;omega)
  exact e.recover

theorem BareMatch.star_children (m : BareMatch s t u v) (hs : widths s ≠ 0) (ht : widths t=0) :
    allChildren s t=allChildren u v := by
  rcases m.orient_star hs ht with a|b
  · exact a.recover
  rw [show allChildren u v=allChildren v u from add_comm _ _]
  exact b.recover

theorem bare_star_children (m : Trunk.Match s t u v) (p : BarePair s t)
    (n : nu s t=1) (hs : widths s ≠ 0 ∨ widths t ≠ 0) :
    allChildren s t=allChildren u v := by
  have k : BareMatch s t u v := ⟨m,p,(star_centre_count m n).mp p⟩
  have no : ¬(widths s≠0 ∧ widths t≠0) := by
    intro h
    have h2 := (nu_two s t).mpr ⟨p.1,p.2,h⟩
    omega
  rcases hs with l|r
  · exact k.star_children l (not_not.mp (fun h => no ⟨l,h⟩))
  rw [show allChildren s t=allChildren t s from add_comm _ _,
    show allChildren u v=allChildren v u from add_comm _ _]
  exact k.flip.star_children r (not_not.mp (fun h => no ⟨h,r⟩))

open SimpleGraph
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem bare_star_graph (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7)
    (e : OrdinaryCSFEq G H) (p : Geometry.Presentation G 2) (a : BarePair p.s p.t)
    (n : nu p.s p.t=1) (hs : widths p.s ≠ 0 ∨ widths p.t ≠ 0) : Nonempty (G ≃g H) := by
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact bare_star_children (observations hg hh hd e p q) a n hs

end D7.Zero
end

-- Original module D7.ZeroPairBase
/-!
# Two zero centres with no other zero vertex

Orient the centres using the edge weights. When the weights agree the
edge table determines the total of the direct terminal lists. The
quadratic comparison then orients the neighbour types up to reversal,
and the equal-size two-centre reconstruction applies.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

structure EdgePair (s t u v : Trunk.Side) : Prop extends Aligned s t u v where
  compare : Trunk.Match s t u v
  free : widths s=0
  other : widths t=0

variable {s t u v : Trunk.Side}

lemma bare_edge_case (h : BarePair s t) (hs : widths s=0) (ht : widths t=0) :
    configuration s t = .single 0 (degree t) {degree s} := by
  simp [configuration,h.1,h.2,twoHeads,hs,ht]

lemma BareMatch.orient_edge (m : BareMatch s t u v) (hs : widths s=0) (ht : widths t=0) :
    EdgePair s t u v ∨ EdgePair s t v u := by
  have h := m.dark
  simp only [State.width_empty hs,State.width_empty ht,Multiset.card_zero] at h
  have a : widths u=0 := by
    rw [←Multiset.card_eq_zero,zero_widths]
    omega
  have b : widths v=0 := by
    rw [←Multiset.card_eq_zero,zero_widths]
    omega
  have k := m.compare.weighted
  rw [bare_edge_case m.first hs ht,bare_edge_case m.second a b,same] at k
  rcases k.2 with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨⟨m.first,m.second,Multiset.singleton_inj.mp r,l,hs.trans a.symm,ht.trans b.symm⟩,
      m.compare,hs,ht⟩
  exact .inr ⟨⟨m.first,m.second.symm,Multiset.singleton_inj.mp l,(Multiset.singleton_inj.mp r).symm,
    hs.trans b.symm,ht.trans a.symm⟩,exchange_right m.compare,hs,ht⟩

lemma EdgePair.free' (m : EdgePair s t u v) : widths u=0 := m.sizesA.symm.trans m.free
lemma EdgePair.other' (m : EdgePair s t u v) : widths v=0 := m.sizesB.symm.trans m.other

lemma EdgePair.flip (m : EdgePair s t u v) : EdgePair t s v u :=
  ⟨⟨m.left.symm,m.right.symm,m.headB,m.headA,m.sizesB,m.sizesA⟩,
    exchange_left (exchange_right m.compare),m.other,m.free⟩

lemma EdgePair.inverse (m : EdgePair s t u v) : EdgePair u v s t :=
  ⟨⟨m.right,m.left,m.headA.symm,m.headB.symm,m.sizesA.symm,m.sizesB.symm⟩,
    m.compare.symm,m.free',m.other'⟩

lemma EdgePair.no_dark (m : EdgePair s t u v) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v :=
  ⟨(State.width_empty m.free).trans (State.width_empty m.free').symm,
    (State.width_empty m.other).trans (State.width_empty m.other').symm⟩

lemma edge_count (h : widths s=0) : (Deck.bright s).card=degree s := by
  have e := congrArg Multiset.card (Deck.bright_types s)
  rw [Multiset.card_map,neighbours_card,h,Multiset.card_zero,Nat.sub_zero] at e
  exact e

lemma empty_finish (m : EdgePair s t u v) (e : Oriented s t u v)
    (a : degree s ≠ degree t → Deck.Good (Deck.bright s) (Deck.bright u)) :
    allChildren s t=allChildren u v := by
  have l : Seat.Fixed s u := ⟨m.left.1.trans m.right.1.symm,m.no_dark.1⟩
  have r : Seat.Fixed t v := ⟨m.left.2.trans m.right.2.symm,m.no_dark.2⟩
  apply Seat.empty_children m.compare l r ⟨m.left.1,State.width_empty m.free⟩
    ⟨m.left.2,State.width_empty m.other⟩ (e.good m.compare) e.first.1 e.second.1
  rw [edge_count m.free,edge_count m.other]
  exact a

theorem EdgePair.equal_degree (m : EdgePair s t u v) (d : degree s=degree t) :
    allChildren s t=allChildren u v := by
  have rows := congrArg₂ (·+·) m.no_dark.1 m.no_dark.2
  have h := direct_from_edges m.compare m.toAligned (same_heads_place m.toAligned d) rows
  rcases orient_from_totals m.compare m.toAligned ⟨rows,h⟩ with e|e
  · exact empty_finish m e (fun ne => (ne d).elim)
  have n : EdgePair s t v u := ⟨e.toAligned,exchange_right m.compare,m.free,m.other⟩
  rw [show allChildren u v=allChildren v u from add_comm _ _]
  exact empty_finish n e (fun ne => (ne d).elim)

end D7.Zero
end

-- Original module D7.ZeroPairIncidence
/-!
# The unequal-weight edge incidence

Orient the lower degree first. The incidence equation divided by its
lowest possible power determines the direct terminals of that side.
A possible discrepancy on the higher side must occur at a centre
with a unique positive child in both trees.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk

def centreChange (s u : Trunk.Side) :=
  neighbourPoly (neighbours s) - neighbourPoly (neighbours u)

def directChange (s u : Trunk.Side) := labelSum formalZ (direct s) - labelSum formalZ (direct u)

variable {s t u v : Trunk.Side}

lemma edge_weight (a y : JointField) (hs : widths s=0) (ht : widths t=0) :
    centreW y a s t = a*y^degree s*(1-y^degree t) := by
  simp [centreW,chosen,plain,onWeight,offWeight,hs,ht]

lemma EdgePair.polynomial (m : EdgePair s t u v) :
    X^degree s * (1-X^degree t) * centreChange s u +
      X^degree t * (1-X^degree s) * centreChange t v = 0 := by
  have h := observed_centres formalY labelZ formalA m.compare m.toAligned
    m.no_dark.1 m.no_dark.2 (varY_ne _) (varY_ne_one _) (tilt_condition formalZ_ne)
    (formal_shares formalZ)
  rw [edge_weight _ _ m.free m.other,edge_weight _ _ m.other m.free,
    neighbour_lift,neighbour_lift,neighbour_lift,neighbour_lift] at h
  apply embedY_inj LabelField
  apply mul_left_cancel₀ (show formalA ≠ 0 from embedY_ne (tilt_ne formalZ_ne))
  simp only [centreChange,map_add,map_mul,map_pow,map_sub,map_zero,map_one]
  unfold formalY varY at h
  linear_combination h

lemma EdgePair.divided (m : EdgePair s t u v) (d : degree s < degree t) :
    (1-X^degree t) * centreChange s u +
      X^(degree t-degree s) * (1-X^degree s) * centreChange t v = 0 := by
  have h := m.polynomial
  apply mul_left_cancel₀ (pow_ne_zero (degree s) X_ne_zero)
  rw [mul_zero,mul_add,←mul_assoc,←mul_assoc _ (_ * _),←mul_assoc,←pow_add,
    Nat.add_sub_of_le d.le]
  exact h

lemma neighbour_add (a b : Multiset Kind) :
    neighbourPoly (a+b) = neighbourPoly a + neighbourPoly b := by simp [neighbourPoly]

lemma direct_term (s : Trunk.Side) : neighbourPoly (neighbours s) =
    C (labelSum formalZ (direct s)) + neighbourPoly ((positive s).map childType) := by
  rw [neighbours_parts,neighbour_add]
  simp [neighbourPoly,labelSum,Multiset.map_map,Function.comp_def,tipType,map_multiset_sum]

lemma direct_at_zero (s : Trunk.Side) :
    eval 0 (neighbourPoly (neighbours s)) = labelSum formalZ (direct s) := by
  rw [direct_term,eval_add,eval_C]
  have h : (neighbourPoly ((positive s).map childType)).coeff 0 = 0 := by
    rw [coefficient_labels]
    have k : labelsAt ((positive s).map childType) 0 = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hi
      obtain ⟨hj,h⟩ := Multiset.mem_filter.mp hj
      obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hj
      exact (State.positive_size hp).ne h
    simp [k,labelSum]
  rw [←coeff_zero_eq_eval_zero,h,add_zero]

lemma EdgePair.direct_first (m : EdgePair s t u v) (d : degree s < degree t) :
    direct s=direct u := by
  have e := congrArg (eval 0) (m.divided d)
  have ht : 0 < degree t := centre_positive m.compare.right
  rw [eval_add,eval_mul,eval_sub,eval_one,eval_X_pow,zero_pow ht.ne',sub_zero,one_mul,
    eval_mul,eval_mul,eval_X_pow,zero_pow (Nat.sub_pos_of_lt d).ne',zero_mul,zero_mul, add_zero,eval_zero,centreChange,eval_sub,direct_at_zero,direct_at_zero] at e
  exact label_injective (sub_eq_zero.mp e)

lemma EdgePair.combined_change (m : EdgePair s t u v) (d : degree s < degree t) :
    centreChange s u + centreChange t v = C (directChange t v) := by
  have h := congrArg neighbourPoly (m.compare.positive_types (aligned_centres m.toAligned))
  rw [Multiset.map_add,Multiset.map_add,neighbour_add,neighbour_add] at h
  rw [centreChange,centreChange,direct_term,direct_term,direct_term,direct_term,
    m.direct_first d,directChange,map_sub]
  linear_combination h

lemma EdgePair.high_single (m : EdgePair s t u v) (d : degree s < degree t)
    (h : direct t ≠ direct v) : (positive t).card=1 := by
  have ht : 0 < (children t).card := Multiset.card_pos.mpr m.compare.right
  have hl : ¬ 2 ≤ (children t).card := by
    intro k
    rcases State.branching_centres m.compare with ⟨_,b⟩|⟨_,b⟩
    · exact h (b.2 k)
    have e : degree t=degree u := by rw [degree_eq,degree_eq,b.1,b.2 k]
    exact d.ne (m.headA.trans e.symm)
  rw [zero_child_count,m.other,Multiset.card_zero] at ht hl
  omega

end D7.Zero
end

-- Original module D7.ZeroPairPossible
/-!
# The only possible discrepancy on an unequal edge

The two candidate higher centres each have one positive child. At
Z = 1 the row sizes agree. Comparing the lowest powers of Y and
then cancelling the nonzero change forces both child degrees to be
the smaller centre degree, and the higher degree is twice as large.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk

structure Exchange (s t u v : Trunk.Side) (j k : Tag) : Prop extends EdgePair s t u v where
  smaller : degree s < degree t
  different : direct t ≠ direct v
  first : positive t={j}
  second : positive v={k}

variable {s t u v : Trunk.Side} {j k : Tag}

lemma EdgePair.exchange (m : EdgePair s t u v) (d : degree s < degree t)
    (h : direct t ≠ direct v) : ∃ j k, Exchange s t u v j k := by
  have h' : degree u < degree v := by rwa [←m.headA,←m.headB]
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp (m.high_single d h)
  obtain ⟨k,hk⟩ := Multiset.card_eq_one.mp (m.inverse.high_single h' (Ne.symm h))
  exact ⟨j,k,m,d,h,hj,hk⟩

lemma Exchange.same_card (m : Exchange s t u v j k) :
    (direct t).card=(direct v).card :=
  solo_counts m.headB (congrArg Multiset.card m.sizesB) (by rw [m.first,m.second];simp)

lemma Exchange.change_ne (m : Exchange s t u v j k) : directChange t v ≠ 0 :=
  sub_ne_zero.mpr (label_injective.ne m.different)

def childColumn (j : Tag) := (X:Polynomial LabelField)^j.2.card * C (formalZ^j.1)

lemma Exchange.high_change (m : Exchange s t u v j k) :
    centreChange t v = C (directChange t v) + (childColumn j-childColumn k) := by
  rw [centreChange,direct_term,direct_term,m.first,m.second,directChange,map_sub]
  simp only [neighbourPoly,Multiset.map_singleton,Multiset.sum_singleton,childType,childColumn]
  ring

lemma Exchange.key (m : Exchange s t u v j k) :
    X^(degree t-degree s) * ((1-X^degree s)*C (directChange t v)) =
      (1-X^(degree t-degree s)) * (childColumn j-childColumn k) := by
  have e := m.divided m.smaller
  have h := m.combined_change m.smaller
  rw [m.high_change] at h e
  have k := eq_sub_of_add_eq h
  rw [k,show 1-(X:Polynomial LabelField)^degree t =
      1-X^(degree t-degree s)*X^degree s by rw [←pow_add,Nat.sub_add_cancel m.smaller.le]] at e
  linear_combination e

lemma Exchange.first_test (m : Exchange s t u v j k) :
    (2:R)^(degree t-degree s) * ((1-2^degree s)*(labelColumn (direct t)-labelColumn (direct v))) =
      (1-(2:R)^(degree t-degree s)) *
        (2^j.2.card*X^j.1 - 2^k.2.card*X^k.1) := by
  have q := congrArg (eval 2) m.key
  simp only [eval_mul,eval_sub,eval_one,eval_C,eval_X_pow,childColumn,directChange] at q
  have f (c : Row) : labelSum formalZ c = embedY ℚ (labelColumn c) := by
    simp [labelSum,formalZ,varY,labelColumn,RowRec.form,RowRec.curve,map_multiset_sum,
      Function.comp_def]
  apply embedY_inj ℚ
  let _ := label_char_zero
  simp only [map_mul,map_pow,map_ofNat,map_sub,map_one]
  rw [f,f] at q
  exact q

lemma Exchange.equal_size (m : Exchange s t u v j k) : j.2.card=k.2.card := by
  have k := congrArg (eval 1) m.first_test
  simp only [eval_mul,eval_sub,eval_one,eval_pow,eval_ofNat,value_one,m.same_card,
    sub_self,mul_zero,eval_X,one_pow,mul_one] at k
  have e := one_lt_pow₀ (by norm_num : (1:ℚ)<2) (Nat.sub_pos_of_lt m.smaller).ne'
  have v := (mul_eq_zero.mp k.symm).resolve_left (sub_ne_zero.mpr e.ne)
  exact (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).injective (sub_eq_zero.mp v)

lemma Exchange.monomial (m : Exchange s t u v j k) :
    X^(degree t-degree s) * ((1-X^degree s)*C (directChange t v)) =
      X^j.2.card * ((1-X^(degree t-degree s))*C (formalZ^j.1-formalZ^k.1)) := by
  rw [m.key,childColumn,childColumn,←m.equal_size,map_sub]
  ring

lemma Exchange.relation (m : Exchange s t u v j k) :
    j.2.card=degree s ∧ k.2.card=degree s ∧ degree t=degree s+degree s ∧
      directChange t v=formalZ^j.1-formalZ^k.1 := by
  have hs : 0 < degree s := centre_positive m.compare.left
  have hr := Nat.sub_pos_of_lt m.smaller
  have hn : formalZ^j.1-formalZ^k.1 ≠ 0 := by
    intro h
    have e := m.monomial
    rw [h,map_zero,mul_zero,mul_zero] at e
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (mul_ne_zero (on_ne LabelField hs) (C_ne_zero.mpr m.change_ne)) e
  have a : eval 0 ((1-X^degree s)*C (directChange t v)) ≠ 0 := by
    simpa only [eval_mul,eval_sub,eval_one,eval_X_pow,zero_pow hs.ne',sub_zero,one_mul,eval_C]
      using m.change_ne
  have b : eval 0 ((1-X^(degree t-degree s))*C (formalZ^j.1-formalZ^k.1)) ≠ 0 := by
    simpa only [eval_mul,eval_sub,eval_one,eval_X_pow,zero_pow hr.ne',sub_zero,one_mul,eval_C]
      using hn
  have u := le_antisymm (State.exact_order a m.monomial) (State.exact_order b m.monomial.symm)
  have e := m.monomial
  rw [u] at e
  have q := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) e
  have diff := congrArg (eval 0) q
  simp only [eval_mul,eval_sub,eval_one,eval_X_pow,zero_pow hs.ne',zero_pow hr.ne',sub_zero,
    one_mul,eval_C] at diff
  rw [diff] at q
  have p := mul_right_cancel₀ (C_ne_zero.mpr hn) q
  have l := congrArg natDegree (sub_right_inj.mp p)
  rw [natDegree_X_pow,natDegree_X_pow] at l
  have hh := m.equal_size
  exact ⟨by omega,by omega,by omega,diff⟩

end D7.Zero
end

-- Original module D7.ZeroPairExchange
/-!
# Resolving the double-degree exception by the ordinary edge derivative

The product (q_{2d} - q_d) q_{d,h} is a signed sum of six terminal
edge scores. Keep the positive and negative terms as two finite
multisets. The entry of parent type (d,0) on the negative side has
label 2h, so the table comparison detects every alleged exchange.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

def extraPositive (d h : ℕ) : TypedTable :=
  {((d,h),h),((d+d,0),h+h),((d+d,0),h+h)}

def extraNegative (d h : ℕ) : TypedTable :=
  {((d,h),h+h),((d,0),h+h),((d+d,0),h)}

lemma extra_valid {d h : ℕ} (hd : 0<d) (hh : 0<h) :
    ValidTable (extraPositive d h) ∧ ValidTable (extraNegative d h) := by
  simp [ValidTable,extraPositive,extraNegative,hd,hh]

lemma ValidTable.add {a b : TypedTable} (ha : ValidTable a) (hb : ValidTable b) :
    ValidTable (a+b) := fun i hi => (Multiset.mem_add.mp hi).elim (ha i) (hb i)

variable {K : Type} [Field K]

lemma response_components {x a : K} (hx : x≠1) (ha : a≠1) (hx2 : x*x≠1) (ha2 : a*a≠1)
    (h : x*a≠1) :
    (response (x*x)-response x)*response (x*a) =
      response (x*a)*response a + response (x*x)*response (a*a) +
        response (x*x)*response (a*a) -
      (response (x*a)*response (a*a) + response x*response (a*a) + response (x*x)*response a) := by
  have p := sub_ne_zero.mpr hx
  have q := sub_ne_zero.mpr ha
  have r := sub_ne_zero.mpr hx2
  have w := sub_ne_zero.mpr ha2
  have k := sub_ne_zero.mpr h
  rw [←sq x] at r
  rw [←sq a] at w
  unfold response
  field_simp [r,w,p,q,k]
  ring

lemma extra_scores (y z : K) (reg : regularEdge y z) {d h : ℕ} (hd : 0<d) (hh : 0<h) :
    (typeShare y z (d+d,0)-typeShare y z (d,0))*typeShare y z (d,h) =
      tableCost y z (extraPositive d h)-tableCost y z (extraNegative d h) := by
  have hx : y^d≠1 := by simpa using reg d 0 (by omega)
  have ha : z^h≠1 := by simpa using reg 0 h (by omega)
  have hx2 : y^d*y^d≠1 := by simpa [pow_add] using reg (d+d) 0 (by omega)
  have ha2 : z^h*z^h≠1 := by simpa [pow_add] using reg 0 (h+h) (by omega)
  have e := response_components hx ha hx2 ha2 (reg d h (by omega))
  simp only [tableCost,extraPositive,extraNegative,Multiset.insert_eq_cons,Multiset.map_cons,Multiset.map_singleton,
    Multiset.sum_cons,Multiset.sum_singleton,typeShare,edgeWeight,pow_zero,mul_one,pow_add]
  linear_combination e

variable {s t u v : Trunk.Side} {j k : Tag}

lemma only_kind (hw : widths t=0) (h : positive t={j}) :
    childKinds t = {childType j} := by simp [child_kinds_split,hw,h]

lemma positive_label {t : Trunk.Side} {j : Tag} (h : positive t={j}) : 0<j.1 := by
  have he : j ∈ positive t := by rw [h];simp
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp he
  exact Nat.pos_of_ne_zero (Multiset.mem_filter.mp hb).2

lemma Exchange.score (m : Exchange s t u v j k) (y z : K) (h : regularEdge y z)
    (hy : y ≠ 0) (hd : y ≠ z) :
    tableCost y z (typedTable s+typedTable t) +
      (typeShare y z (degree s+degree s,0)-typeShare y z (degree s,0)) *
        typeShare y z (degree s,j.1) =
    tableCost y z (typedTable u+typedTable v) +
      (typeShare y z (degree s+degree s,0)-typeShare y z (degree s,0)) *
        typeShare y z (degree s,k.1) := by
  have a := all_edges_eq y z m.compare h hy hd
  obtain ⟨l,r⟩ := m.toAligned.centres
  have f : centreType s=(degree s,0) := Prod.ext rfl m.left.1
  have g : centreType t=(degree s+degree s,0) := Prod.ext m.relation.2.2.1 m.left.2
  rw [allEdges,allEdges,side_table,side_table,side_table,side_table,←l,←r,f,g,
    only_kind m.other m.first,only_kind m.other' m.second] at a
  have e := m.compare.child_types (aligned_centres m.toAligned)
  rw [allChildren,allChildren,Multiset.map_add,Multiset.map_add,
    ←childKinds,←childKinds,←childKinds,←childKinds,
    only_kind m.other m.first,only_kind m.other' m.second] at e
  have b := congrArg (shares y z) e
  rw [share_add,share_add] at b
  have u (j : Tag) : shares y z {childType j} = typeShare y z (j.2.card,j.1) := by
    simp [shares,childType]
  rw [u,u,m.relation.1,m.relation.2.1] at a b
  rw [table_add,table_add]
  linear_combination a-typeShare y z (degree s,0)*b

end D7.Zero
end

-- Original module D7.ZeroPairDirect
/-!
# The direct terminal lists on an unequal isolated edge are fixed

After adding the signed correction to opposite sides the tables are
equal. At the smaller centre type, all true contributions are the
known direct terminals. The correction then forces equality of the
two allegedly distinct labels. This includes the endpoint degrees
one and two.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

lemma tip_row_add (a b : TypedTable) (k : Kind) :
    tipRow (a+b) k = tipRow a k + tipRow b k := by simp [tipRow]

lemma tip_row_extra_pos {d h : ℕ} (hd : 0 < d) (hh : 0 < h) :
    tipRow (extraPositive d h) (d,0) = 0 := by
  simp [tipRow,extraPositive,hd.ne',hh.ne']

lemma tip_row_extra_neg {d h : ℕ} (hd : 0 < d) (hh : 0 < h) :
    tipRow (extraNegative d h) (d,0) = {h+h} := by
  simp [tipRow,extraNegative,hd.ne',hh.ne',Multiset.filter_singleton]

lemma no_bright_zero (s : Trunk.Side) (d : ℕ) :
    tipRow (Deck.edges (positive s)) (d,0) = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro i hi
  obtain ⟨a,ha,_⟩ := Multiset.mem_map.mp hi
  obtain ⟨ha,he⟩ := Multiset.mem_filter.mp ha
  obtain ⟨j,hj,ha⟩ := Multiset.mem_bind.mp ha
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hj
  obtain ⟨l,_,rfl⟩ := Multiset.mem_map.mp ha
  exact (Multiset.mem_filter.mp hb).2 (congrArg Prod.snd he)

variable {s t u v : Trunk.Side} {j k : Tag}

lemma zero_type_row (hs : leaves s=0) (hw : widths s=0) (d : ℕ) :
    tipRow (typedTable s) (d,0) = if degree s=d then direct s else 0 := by
  have he : childData s=positive s := by rw [←split_children,State.width_empty hw,
    Multiset.map_zero,zero_add]
  rw [typedTable,tip_row_add,he,no_bright_zero,add_zero]
  have hc : centreType s=(degree s,0) := Prod.ext rfl hs
  rw [hc]
  by_cases e : degree s=d <;> simp [tipRow,Multiset.filter_map,e,Multiset.map_map]

lemma Exchange.tables (m : Exchange s t u v j k) :
    typedTable s + typedTable t + extraPositive (degree s) j.1 + extraNegative (degree s) k.1 =
    typedTable u + typedTable v + extraPositive (degree s) k.1 + extraNegative (degree s) j.1 := by
  have reg : regularEdge formalY labelZ := edge_regular_form formalZ (independent_powers _)
  have hd : 0 < degree s := centre_positive m.compare.left
  have hj := positive_label m.first
  have hk := positive_label m.second
  obtain ⟨a,b⟩ := extra_valid hd hj
  obtain ⟨c,d⟩ := extra_valid hd hk
  apply table_cost_injective (((valid_joint_table m.compare.left m.compare.right).add a).add d)
    (((valid_joint_table m.compare.left' m.compare.right').add c).add b)
  have e := m.score formalY labelZ reg (varY_ne _) (variable_constant_ne _)
  rw [extra_scores _ _ reg hd hj,extra_scores _ _ reg hd hk] at e
  simp only [table_add] at e ⊢
  linear_combination e

lemma Exchange.impossible (m : Exchange s t u v j k) : False := by
  have hd : 0 < degree s := centre_positive m.compare.left
  have hj := positive_label m.first
  have hk := positive_label m.second
  have h := congrArg (fun l => tipRow l (degree s,0)) m.tables
  simp only [tip_row_add,tip_row_extra_pos hd hj,tip_row_extra_pos hd hk,tip_row_extra_neg hd hj,
    tip_row_extra_neg hd hk,zero_type_row m.left.1 m.free,zero_type_row m.left.2 m.other,
    zero_type_row m.right.1 m.free',zero_type_row m.right.2 m.other',←m.headA,←m.headB,
    ite_eq_right (Ne.symm m.smaller.ne),ite_true,add_zero,m.direct_first m.smaller] at h
  have k' := Multiset.singleton_inj.mp (add_left_cancel h)
  have e : j.1=k.1 := by omega
  apply m.change_ne
  rw [m.relation.2.2.2,e,sub_self]

theorem EdgePair.direct_both (m : EdgePair s t u v) (d : degree s < degree t) :
    direct s=direct u ∧ direct t=direct v := by
  refine ⟨m.direct_first d,?_⟩
  by_contra h
  obtain ⟨_,_,e⟩ := m.exchange d h
  exact e.impossible

theorem EdgePair.ordered (m : EdgePair s t u v) (d : degree s < degree t) :
    Oriented s t u v := by
  have h : MixedTotals s t u v :=
    ⟨congrArg₂ (·+·) m.no_dark.1 m.no_dark.2,
     congrArg₂ (·+·) (m.direct_both d).1 (m.direct_both d).2⟩
  obtain ⟨a,b⟩ := split_asymmetric m.compare m.toAligned (.inl d.ne)
    h.combined (h.neighbours_eq m.compare m.toAligned)
  exact ⟨m.toAligned,h.1,a,b⟩

end D7.Zero
end
