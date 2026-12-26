import Conjectures.ChromaticTrees.DiameterSevenReconstruction.LawFinal
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecStarFar
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.SinglePrepared
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroStarBalance

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowRecStarWord
/-!
# Weighted projections of the terminal polynomials

An ordered list of test directions supplies a product of row forms.
Agreement of the coordinate moments gives agreement for every such
list shorter than the number of rows.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open D7.Zero (terminalSeries)

variable {A U : Side} {m : ℕ}

def multiForm (L : List Vector) (c : Row) := (L.map (fun v => form v c)).prod

def wordValue (A : Side) (L : List Vector) (I : Row) :=
  mass A (fun c => atom c I * multiForm L c)

lemma multi_cons (L : List Vector) (v : Vector) (c : Row) :
    multiForm (v :: L) c=form v c*multiForm L c := by simp [multiForm]

lemma word_value_step {S : Finset ℕ} (w : Covers A S) (L : List Vector) (I : Row) (v : Vector) :
    wordValue A (v::L) I = ∑ i∈S, v i*wordValue A L (i ::ₘ I) := by
  unfold wordValue
  simp only [←mass_scale]
  rw [←mass_sum]
  apply mass_congr
  intro c hc
  rw [multi_cons,form_sum_finite c S (w c hc) v,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [atom_cons,col]
  ring

lemma Agree.words (h : Agree A U m) (L : List Vector) (I : Row)
    (lt : L.length + I.card < m) : wordValue A L I=wordValue U L I := by
  induction L generalizing I with
  | nil =>
    simpa [wordValue,mass,multiForm,table] using h I (by simpa using lt)
  | cons v L ih =>
    let S := A.sum.toFinset ∪ U.sum.toFinset
    have a : Covers A S := (cover_self A).enlarge Finset.subset_union_left
    have b : Covers U S := (cover_self U).enlarge Finset.subset_union_right
    rw [word_value_step a,word_value_step b]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih _ (by rw [Multiset.card_cons];rw [List.length_cons] at lt;omega)]

lemma Agree.projections (h : Agree A U m) (L : List Vector) (lt : L.length<m) :
    mass A (multiForm L)=mass U (multiForm L) := by
  simpa [wordValue,atom] using h.words L 0 (by simpa using lt)

def sampleCoeff (A : Side) (z : ℚ) (j n : ℕ) (L : List Vector) :=
  mass A (fun c => multiForm L c * ((terminalSeries 1 z c)^j).coeff n)

lemma sample_empty (A : Side) (z : ℚ) (j n : ℕ) :
    sampleCoeff A z j n [] = ((A.map fun c => terminalSeries 1 z c^j).sum).coeff n := by
  induction A using Multiset.induction_on with
  | empty => simp [sampleCoeff,mass]
  | cons c A ih =>
    rw [sampleCoeff,mass_cons,←sampleCoeff,ih,Multiset.map_cons,Multiset.sum_cons,coeff_add]
    simp [multiForm]

lemma sample_power (A : Side) (z : ℚ) (j : ℕ) (L : List Vector) :
    sampleCoeff A z j 0 L=mass A (multiForm L) := by
  apply mass_congr
  intro c _
  rw [coeff_zero_eq_eval_zero,eval_pow,←coeff_zero_eq_eval_zero]
  have r := (D7.Zero.terms_at_one z c).base
  rw [r,one_pow,mul_one]

end D7.RowRec
end

-- Original module D7.RowRecStarNewton
/-!
# Newton's relation with auxiliary row forms

An index i in the logarithmic derivative adds one row form and
removes i+1 powers of X. Only index zero preserves the total order.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open D7.Zero (terminalSeries)

def starDirection (z : ℚ) (i : ℕ) : Vector := fun j => (z^j)^i

lemma terminal_elementary (z : ℚ) (c : Row) (j : ℕ) :
    elementary (j • (c.map fun i => z^i)) = (terminalSeries 1 z c)^j := by
  rw [elementary,Multiset.map_nsmul,Multiset.prod_nsmul,Multiset.map_map]
  simp only [terminalSeries,map_one,Function.comp_def,mul_comm X]

lemma terminal_moment (z : ℚ) (c : Row) (j i : ℕ) :
    moment (j • (c.map fun l => z^l)) i = (j:ℚ)*form (starDirection z i) c := by
  rw [moment,Multiset.map_nsmul,Multiset.sum_nsmul,nsmul_eq_mul,Multiset.map_map]
  rfl

lemma terminal_newton (z : ℚ) (c : Row) (j n : ℕ) :
    ((n:ℚ)+1)*((terminalSeries 1 z c)^j).coeff (n+1) =
      ∑ i∈Finset.range (n+1), (-1:ℚ)^i*j *
        (form (starDirection z (i+1)) c * ((terminalSeries 1 z c)^j).coeff (n-i)) := by
  rw [mul_comm,←terminal_elementary,newton]
  simp only [terminal_moment,mul_assoc]

lemma sample_newton (A : Side) (z : ℚ) (j n : ℕ) (L : List Vector) :
    ((n:ℚ)+1)*sampleCoeff A z j (n+1) L =
      ∑ i∈Finset.range (n+1), (-1:ℚ)^i*j *
        sampleCoeff A z j (n-i) (starDirection z (i+1)::L) := by
  unfold sampleCoeff
  simp only [←mass_scale]
  rw [←mass_sum]
  apply mass_congr
  intro c _
  rw [mul_left_comm,terminal_newton,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [multi_cons]
  ring

variable {A U : Side} {m : ℕ}

lemma Agree.low_sample (h : Agree A U m) (z : ℚ) (j n : ℕ) (L : List Vector)
    (lt : n+L.length<m) : sampleCoeff A z j n L=sampleCoeff U z j n L := by
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    cases n with
    | zero =>
      rw [sample_power,sample_power,h.projections _ (by omega)]
    | succ n =>
      apply mul_left_cancel₀ (show (n:ℚ)+1≠0 by positivity)
      rw [sample_newton,sample_newton]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (n-i) (by omega) _ (by rw [List.length_cons];omega)]

lemma Agree.raise_sample (h : Agree A U m) (z : ℚ) (n : ℕ) (L : List Vector)
    (le : n+1+L.length≤m) (eq : sampleCoeff A z 1 (n+1) L=sampleCoeff U z 1 (n+1) L) :
    sampleCoeff A z 1 n (starDirection z 1::L)=sampleCoeff U z 1 n (starDirection z 1::L) := by
  have e := congrArg (((n:ℚ)+1)*·) eq
  rw [sample_newton,sample_newton,←sub_eq_zero,←Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))] at e
  · simpa only [pow_zero,Nat.cast_one,one_mul,Nat.sub_zero,zero_add,sub_eq_zero] using e
  intro i hi ne
  have w := Finset.mem_range.mp hi
  rw [h.low_sample z 1 _ _ (by rw [List.length_cons];omega),sub_self]

end D7.RowRec
end

-- Original module D7.RowRecStarProject
/-!
# Recovering the last missing row moment

At the row count, each Newton step moves one power of X onto one
copy of the same test vector. All other terms are already fixed by
the truncated product. This avoids a formula for the leading scalar.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open D7.Zero (terminalSeries)

variable {A U : Side} {m : ℕ}

lemma Agree.last_projection (h : Agree A U m) (z : ℚ) (n : ℕ) (L : List Vector)
    (le : n+L.length≤m) (eq : sampleCoeff A z 1 n L=sampleCoeff U z 1 n L) :
    mass A (multiForm (List.replicate n (starDirection z 1) ++ L))=
      mass U (multiForm (List.replicate n (starDirection z 1) ++ L)) := by
  induction n generalizing L with
  | zero => simpa only [sample_power,List.replicate_zero,List.nil_append] using eq
  | succ n ih =>
    have k := ih (starDirection z 1::L) (by rw [List.length_cons];omega)
      (h.raise_sample z n L le eq)
    have r : List.replicate (n+1) (starDirection z 1) ++ L =
        List.replicate n (starDirection z 1) ++ (starDirection z 1::L) := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [r]
    exact k

lemma star_projection (v : Vector) (n : ℕ) (A : Side) :
    mass A (multiForm (List.replicate n v)) = rowMoment A v n := by
  rw [mass,rowMoment,moment,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c _
  simp [multiForm]

lemma terminal_projection (h : Agree A U m) (z : ℚ)
    (e : X^(m+1) ∣ ((A.map (terminalSeries 1 z)).sum-(U.map (terminalSeries 1 z)).sum)) :
    rowMoment A (fun i => z^i) m=rowMoment U (fun i => z^i) m := by
  have k := X_pow_dvd_iff.mp e m (by omega)
  rw [coeff_sub,sub_eq_zero] at k
  have d : sampleCoeff A z 1 m []=sampleCoeff U z 1 m [] := by
    simpa only [sample_empty,pow_one] using k
  have a := h.last_projection z m [] (by simp) d
  rw [List.append_nil,star_projection,star_projection,show starDirection z 1=(fun i => z^i) by
    funext i;rw [starDirection,pow_one]] at a
  exact a

lemma separate_above (e : ∀ r : ℚ, 1<r →
    A.map (form (fun i => r^i))=U.map (form (fun i => r^i))) : A=U := by
  apply Multiset.map_injective curve_injective
  apply product_injective
  change full curve A=full curve U
  ext1
  apply Finsupp.ext
  intro n
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (1:ℚ)).mono
  intro r hr
  change evalRingHom r ((full curve A).coeff n)=evalRingHom r ((full curve U).coeff n)
  rw [←coeff_map,←coeff_map,full_curve_at,full_curve_at,full,full,e r hr]

theorem star_moments (A U : Side) (eq : A.card=U.card) (_q : 2≤A.card)
    (h : G labels A=G labels U)
    (variation : ∀ z : ℚ, 1<z →
      X^(A.card+1) ∣ ((A.map (terminalSeries 1 z)).sum-(U.map (terminalSeries 1 z)).sum)) :
    A=U := by
  apply separate_above
  intro z hz
  apply moments_determine
  · rw [Multiset.card_map,Multiset.card_map,eq]
  intro n _ hn
  rw [Multiset.card_map] at hn
  rcases hn.eq_or_lt with rfl|lt
  · exact terminal_projection (G_entries rfl eq.symm h) z (variation z hz)
  exact G_lower eq h (fun i => z^i) n (by omega) lt

end D7.RowRec
end

-- Original module D7.RowRecStarOuter
/-!
# Newton's relation over the polynomial coefficient ring

Specializing the inner variable at every rational value transfers
the elementary relation already proved over the rationals.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def outerElementary (L : Multiset Poly) : Bi :=
  (L.map fun a => 1+C a*X).prod

def outerMoment (L : Multiset Poly) (j : ℕ) : Poly := (L.map fun p => p^j).sum

lemma outer_at (L : Multiset Poly) (r : ℚ) :
    (outerElementary L).map (evalRingHom r)=elementary (L.map (evalRingHom r)) := by
  induction L using Multiset.induction_on with
  | empty => simp [outerElementary,elementary]
  | cons a L ih =>
    rw [outerElementary,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,←outerElementary,
      ih,Multiset.map_cons,elementary_cons,Polynomial.map_add,Polynomial.map_one,
      Polynomial.map_mul,map_C,map_X]

lemma outer_value (L : Multiset Poly) (j : ℕ) (r : ℚ) :
    eval r ((outerElementary L).coeff j)=(elementary (L.map (evalRingHom r))).coeff j := by
  rw [←outer_at,coeff_map]
  rfl

lemma outer_power (L : Multiset Poly) (j : ℕ) (r : ℚ) :
    eval r (outerMoment L j)=moment (L.map (evalRingHom r)) j := by
  change evalRingHom r _=_
  simp [outerMoment,moment,Multiset.map_map,map_multiset_sum]

lemma outer_newton (L : Multiset Poly) (n : ℕ) :
    (outerElementary L).coeff (n+1)*C ((n:ℚ)+1) =
    ∑ i∈Finset.range (n+1), C ((-1:ℚ)^i)*outerMoment L (i+1)*(outerElementary L).coeff (n-i) := by
  apply Polynomial.funext
  intro r
  rw [eval_mul,outer_value,eval_C,newton,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_mul,eval_C,outer_value,outer_power]

lemma outer_zero (L : Multiset Poly) : (outerElementary L).coeff 0=1 := by
  apply Polynomial.funext
  intro r
  rw [outer_value,elementary_zero,eval_one]

lemma outer_last (L : Multiset Poly) : (outerElementary L).coeff L.card=L.prod := by
  induction L using Multiset.induction_on with
  | empty => simp [outerElementary]
  | cons a L ih =>
    have d : (outerElementary L).coeff (L.card+1)=0 := by
      apply Polynomial.funext
      intro r
      rw [outer_value,eval_zero]
      apply coeff_eq_zero_of_natDegree_lt
      apply lt_of_le_of_lt (elementary_bound _)
      rw [Multiset.card_map];omega
    rw [outerElementary,Multiset.map_cons,Multiset.prod_cons,←outerElementary,
      Multiset.card_cons,add_mul,one_mul,coeff_add,d,zero_add,mul_assoc,coeff_C_mul,coeff_X_mul,
      ih,Multiset.prod_cons]

lemma star_congr_product {D P Q R S : Poly} (h : D ∣ P-Q) (k : D ∣ R-S) :
    D ∣ P*R-Q*S := by
  rw [show P*R-Q*S=(P-Q)*R+Q*(R-S) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right k _)

lemma outer_congr {D : Poly} {L M : Multiset Poly}
    (h : ∀ j, D ∣ outerMoment L j-outerMoment M j) (n : ℕ) :
    D ∣ (outerElementary L).coeff n-(outerElementary M).coeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [outer_zero,outer_zero,sub_self];exact dvd_zero _
    | succ n =>
      have u : IsUnit (C ((n:ℚ)+1) : Poly) := (isUnit_iff_ne_zero.mpr
        (show (n:ℚ)+1≠0 by positivity)).map C
      apply u.dvd_mul_right.mp
      rw [sub_mul,outer_newton,outer_newton,←Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro i _
      exact star_congr_product (by rw [←mul_sub];exact dvd_mul_of_dvd_right (h _) _)
        (ih _ (by omega))

lemma outer_product_congr {D : Poly} {L M : Multiset Poly} (e : L.card=M.card)
    (h : ∀ j, D ∣ outerMoment L j-outerMoment M j) : D ∣ L.prod-M.prod := by
  have a := outer_congr h L.card
  rw [outer_last,e,outer_last] at a
  exact a

end D7.RowRec
end

-- Original module D7.RowRecStarMoments
/-!
# Agreement of the shifted dark product

Every occurrence of a terminal polynomial carries an extra X.
Thus moments known below the row count give the product through
the row count. The companion result star_moments recovers all rows
once the unshifted sum is also fixed there.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open D7.Zero (terminalSeries)

def terminalList (z : ℚ) (A : Side) := A.map (terminalSeries 1 z)

lemma power_sum_sample (z : ℚ) (A : Side) (j n : ℕ) :
    (outerMoment (terminalList z A) j).coeff n=sampleCoeff A z j n [] := by
  rw [sample_empty,outerMoment,terminalList,Multiset.map_map]
  rfl

lemma terminal_low {A U : Side} (z : ℚ) (j : ℕ) (h : Agree A U A.card) :
    X^A.card ∣ outerMoment (terminalList z A) j - outerMoment (terminalList z U) j := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  rw [coeff_sub,power_sum_sample,power_sum_sample,h.low_sample _ _ _ _ (by simpa using hn),sub_self]

def affineOuter (a : Poly) (L : Multiset Poly) := L.map fun p => X*p+a

lemma outer_cons (p : Poly) (L : Multiset Poly) (j : ℕ) :
    outerMoment (p ::ₘ L) j = p^j+outerMoment L j := by simp [outerMoment]

lemma affine_power (a : Poly) (L : Multiset Poly) (j : ℕ) :
    outerMoment (affineOuter a L) j =
      ∑ i∈Finset.range (j+1), a^(j-i)*(j.choose i:Poly) * (X^i * outerMoment L i) := by
  induction L using Multiset.induction_on with
  | empty => simp [affineOuter,outerMoment]
  | cons p L ih =>
    rw [affineOuter,Multiset.map_cons,outer_cons,←affineOuter,ih,add_pow]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [outer_cons,mul_pow]
    ring

lemma affine_change {L M : Multiset Poly} {q : ℕ} (e : L.card=M.card)
    (h : ∀ j, X^q ∣ outerMoment L j - outerMoment M j) (a : Poly) (j : ℕ) :
    X^(q+1) ∣ outerMoment (affineOuter a L) j - outerMoment (affineOuter a M) j := by
  rw [affine_power,affine_power,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [←mul_sub,←mul_sub]
  apply dvd_mul_of_dvd_right
  rcases eq_or_ne i 0 with rfl|hi
  · have v : outerMoment L 0=outerMoment M 0 := by simp [outerMoment,Multiset.map_const',e]
    rw [v,sub_self,mul_zero];exact dvd_zero _
  rw [add_comm,pow_add]
  exact mul_dvd_mul (pow_dvd_pow _ (Nat.pos_of_ne_zero hi)) (h i)

theorem star_darks (z : ℚ) (a : Poly) (A U : Side) (eq : A.card=U.card) (_q : 2≤A.card)
    (h : G labels A=G labels U) :
    X^(A.card+1) ∣ (A.map fun c => X * terminalSeries 1 z c + a).prod -
      (U.map fun c => X * terminalSeries 1 z c + a).prod := by
  have k : (terminalList z A).card=(terminalList z U).card := by simp [terminalList,eq]
  have l := G_entries rfl eq.symm h
  have p := outer_product_congr (by simp only [affineOuter,Multiset.card_map,k])
    (affine_change k (fun j => terminal_low z j l) a)
  simpa only [affineOuter,terminalList,Multiset.map_map,Function.comp_def] using p

end D7.RowRec
end

-- Original module D7.CoreDouble
/-! # Unequal reciprocal sums cannot give a cancelling allocation -/
noncomputable section
namespace D7.Seat
open Trunk Symbol Deck Pole

lemma positive_pair {a b p q d f : ℚ} (ha : 0<a) (hb : 0<b) (hq : 0<q) (hd : 0≤d)
    (z : b*b*(a*(d-p))=a*a*(b*(f-q)))
    (l : b*b*(a*p-(p+a)*d)=a*a*(b*q-(q+b)*f)) :
    b*p=a*q := by
  have e : b*(d-p)=a*(f-q) := by
    apply mul_left_cancel₀ (mul_pos ha hb).ne'
    linear_combination z
  have h : b*b*(p*d)=a*a*(q*f) := by linear_combination -l-z
  apply mul_right_cancel₀ (add_pos_of_nonneg_of_pos (mul_nonneg hb.le hd) (mul_pos ha hq)).ne'
  linear_combination (norm:=ring) h-a*q*e

variable {W U : RowRec.Side} {x y : Stats}

lemma same_ratio (d : Data W x) (e : Data U y) (hw : Positive W) (hu : Positive U)
    (w : W≠0) (u : U≠0)
    (z : ((y.A*y.A:ℕ):ℚ)*x.beta=((x.A*x.A:ℕ):ℚ)*y.beta)
    (l : ((y.A*y.A:ℕ):Laurent)*x.linear=((x.A*x.A:ℕ):Laurent)*y.linear) :
    RowRec.weight (RowRec.profile W)=RowRec.weight (RowRec.profile U) := by
  have q := congrArg atOne l
  rw [at_nat,at_nat,d.evaluate,e.evaluate,Nat.cast_mul,Nat.cast_mul] at q
  rw [Stats.beta,Stats.beta,Nat.cast_mul,Nat.cast_mul] at z
  have f := positive_pair (Nat.cast_pos.mpr (d.a_pos hw w))
    (Nat.cast_pos.mpr (e.a_pos hu u)) (Nat.cast_pos.mpr (e.p_pos hu))
    (Nat.cast_nonneg _) z q
  rw [d.ratio hw,e.ratio hu] at f
  apply mul_left_cancel₀ (mul_pos (Nat.cast_pos.mpr (d.p_pos hw))
    (Nat.cast_pos.mpr (e.p_pos hu)) : (0:ℚ)<x.P*y.P).ne'
  linear_combination -f

variable {s t : Side} {j : ℕ} {A B : Bag} {p : Poly}

lemma Relation.proportional (e : Relation j s t p A B)
    (a : leaves s=0) (b : leaves t=0) (hs : zeroRows s≠0) (ht : zeroRows t≠0)
    (d : Data (zeroRows s) x) (f : Data (zeroRows t) y) :
    ((y.A*y.A:ℕ):ℚ)*x.beta=((x.A*x.A:ℕ):ℚ)*y.beta ∧
    ((y.A*y.A:ℕ):Laurent)*x.linear=((x.A*x.A:ℕ):Laurent)*y.linear := by
  have r := e.eliminate (bare_fits e.toMoment d a hs) (bare_fits e.toMoment f b ht)
  simp only [bareProfile] at r
  have l := (nat_linear d.linear_form (y.A*y.A)).sub (nat_linear f.linear_form (x.A*x.A))
  apply And.imp sub_eq_zero.mp sub_eq_zero.mp
  apply e.toMoment.double e.nonzero l
  apply mul_right_cancel₀ (y_ne 1)
  rw [zero_mul,sub_smul,mul_smul,mul_smul,Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_mul,Nat.cast_mul]
  linear_combination r

end D7.Seat
end

-- Original module D7.CoreDistinct
/-! # The double-star case with different reciprocal sums -/
noncomputable section
open SimpleGraph
namespace D7.Seat
open Trunk Symbol Deck Pole

def distinct (s t : Side) :=
  RowRec.weight (RowRec.profile (zeroRows s))≠RowRec.weight (RowRec.profile (zeroRows t))

variable {s t u v : Side}

theorem different (e : RowRec.MixedData s t u v) (h : distinct s t) :
    bright s=bright u ∧ bright t=bright v := by
  obtain ⟨x,d⟩ := data_exists (zeroRows s)
  obtain ⟨y,f⟩ := data_exists (zeroRows t)
  obtain ⟨r,q⟩ := e.ready
  obtain ⟨a,b⟩ := e.bare
  obtain ⟨hs,ht⟩ := e.nonempty
  apply solve_regular e.trees e.left e.right r q e.total
  intro j h1 h2
  have z := make_relation e.trees e.left e.right r q e.total h1 h2 (e.aggregate h).1
  obtain ⟨k,l⟩ := z.proportional a b hs ht d f
  exact h (same_ratio d f (positive s) (positive t) hs ht k l)

lemma distinct_small (m : Match s t u v) (n : nu s t=2) (h : Zero.countBright s t≤1) :
    allChildren s t=allChildren u v := by
  rcases Nat.lt_or_eq_of_le h with z|z
  · have w : Trunk.positive s+Trunk.positive t=0 := by
      rw [←Multiset.card_eq_zero,Multiset.card_add]
      unfold Zero.countBright at z
      omega
    exact RowRec.pure_match m n w
  exact Zero.solo_children m n z

theorem distinct_children (m : Match s t u v) (n : nu s t=2) (h : distinct s t) :
    allChildren s t=allChildren u v := by
  by_cases k : Zero.countBright s t≤1
  · exact distinct_small m n k
  rcases RowRec.mixed_inputs m n (by omega) with e|e
  · obtain ⟨a,b⟩ := different e h
    exact child_eq e.left e.right (by rw [all,all,a,b])
  obtain ⟨a,b⟩ := different e h
  exact (child_eq e.left e.right (by rw [all,all,a,b])).trans (add_comm _ _)

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {K : SimpleGraph W}

theorem distinct_graph (hg : G.IsTree) (hk : K.IsTree) (hd : G.diam=7) (e : OrdinaryCSFEq G K)
    (h : ∃ p : Geometry.Presentation G 2, nu p.s p.t=2 ∧ distinct p.s p.t) :
    Nonempty (G ≃g K) := by
  obtain ⟨p,n,z⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hk ((Distance.diameter hg hk e).symm.trans hd)).2
  rw [graph_criterion hg hk hd e,childPool_eq p,childPool_eq q]
  exact distinct_children (observations hg hk hd e p q) n z

end D7.Seat
end

-- Original module D7.CoreAsymmetric
/-! # A complete comparison when the two zero sides differ -/
noncomputable section
open SimpleGraph
namespace D7.Seat
open Trunk Deck

variable {s t u v : Side}

theorem asymmetric (e : RowRec.MixedData s t u v) (h : zeroRows s≠zeroRows t) :
    bright s=bright u ∧ bright t=bright v := by
  by_cases k : distinct s t
  · exact different e k
  exact e.equal_bright Arc.plain Arc.common h (not_not.mp k)

theorem asymmetric_pool (e : RowRec.MixedData s t u v) (h : zeroRows s≠zeroRows t) :
    allChildren s t=allChildren u v := by
  obtain ⟨l,r⟩ := asymmetric e h
  exact child_eq e.left e.right (by rw [all,all,l,r])

theorem asymmetric_children (m : Match s t u v) (n : nu s t=2) (h : zeroRows s≠zeroRows t) :
    allChildren s t=allChildren u v := by
  by_cases k : Zero.countBright s t≤1
  · exact distinct_small m n k
  rcases RowRec.mixed_inputs m n (by omega) with e|e
  · exact asymmetric_pool e h
  exact (asymmetric_pool e h).trans (add_comm _ _)

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {K : SimpleGraph W}

theorem asymmetric_graph (hg : G.IsTree) (hk : K.IsTree) (hd : G.diam=7) (e : OrdinaryCSFEq G K)
    (h : ∃ p : Geometry.Presentation G 2, nu p.s p.t=2 ∧ zeroRows p.s≠zeroRows p.t) :
    Nonempty (G ≃g K) := by
  obtain ⟨p,n,z⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hk ((Distance.diameter hg hk e).symm.trans hd)).2
  rw [graph_criterion hg hk hd e,childPool_eq p,childPool_eq q]
  exact asymmetric_children (observations hg hk hd e p q) n z

end D7.Seat
end

-- Original module D7.DoubleComplete
/-!
# The full zero-double-star case

The incidence and allocation information, including its orientation,
is obtained from the original comparison. No multiplicity, activity,
reciprocal-sum or distribution restriction is placed on the input.
-/
noncomputable section
open SimpleGraph
namespace D7.Trunk

variable {s t u v : Side}

lemma double_mixed (e : RowRec.MixedData s t u v) : allChildren s t=allChildren u v := by
  by_cases h : zeroRows s=zeroRows t
  · exact e.same_children h
  exact Seat.asymmetric_pool e h

theorem double_children (m : Match s t u v) (n : nu s t=2) :
    allChildren s t=allChildren u v := by
  by_cases k : Zero.countBright s t≤1
  · exact Seat.distinct_small m n k
  rcases RowRec.mixed_inputs m n (by omega) with e|e
  · exact double_mixed e
  exact (double_mixed e).trans (add_comm _ _)

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem double_graph (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7) (e : OrdinaryCSFEq G H)
    (h : ∃ p : Geometry.Presentation G 2, nu p.s p.t=2) : Nonempty (G ≃g H) := by
  obtain ⟨p,n⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact double_children (observations hg hh hd e p q) n

end D7.Trunk
end

-- Original module D7.BareComplete
/-! # Both centres bare, without assumptions on the zero forest -/
noncomputable section
open SimpleGraph
namespace D7.Trunk

variable {s t u v : Side}

theorem bare_children (m : Match s t u v) (b : Zero.BarePair s t) :
    allChildren s t=allChildren u v := by
  rcases nu_cases s t with h|h|h
  · exact (((nu_zero s t).mp h).1.elim (· b.1) (· b.2)).elim
  · exact Zero.bare_one_children m b h
  exact double_children m h

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem bare_graph (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7) (e : OrdinaryCSFEq G H)
    (h : ∃ p : Geometry.Presentation G 2, Zero.BarePair p.s p.t) : Nonempty (G ≃g H) := by
  obtain ⟨p,b⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact bare_children (observations hg hh hd e p q) b

end D7.Trunk
end

-- Original module D7.ZeroStarVariation
/-!
# The last observable coefficient at a star

As a polynomial in x, the multiplier of the sum of terminal products
has nonzero constant coefficient. Its divisibility by x to the desired
order follows from the corresponding divisibility for the dark product.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side} (z : ℚ)

def starSumSeries (A : Multiset Row) := (A.map (terminalSeries 1 z)).sum

def starDarkSeries (A : Multiset Row) :=
  (A.map fun c => X*terminalSeries 1 z c+reversedParam z).prod

def starScale (s t : Trunk.Side) : R :=
  reversedParam z*(-1)^(zeroRows s).card*reversedParam z^(zeroRows t).card

lemma star_sum_eval (x : ℚ) (A : Multiset Row) :
    eval x (starSumSeries z A) = termSum x z A := by
  change evalRingHom x _=_
  rw [starSumSeries,map_multiset_sum,Multiset.map_map,termSum]
  exact congrArg Multiset.sum (Multiset.map_congr rfl (fun c _ => terminal_sample x z c))

lemma star_dark_eval (x : ℚ) (A : Multiset Row) :
    eval x (starDarkSeries z A)=darkFactors x z ((z-1)⁻¹*(1+x)) A := by
  rw [starDarkSeries,eval_multiset_prod,Multiset.map_map,darkFactors]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro c _
  rw [Function.comp_apply,eval_add,eval_mul,eval_X,terminal_sample,parameter_sample]
  rfl

theorem Spoked.still_series (e : Spoked s t u v) (hp : positive s=0) (ht : effective t=0)
    (eq : zeroRows t=zeroRows v) (hz : 1<z) :
    terminalSeries 1 z (direct s)*(starDarkSeries z (zeroRows s)-starDarkSeries z (zeroRows u))*
      (reversedParam z^(zeroRows t).card +
        X*C (z^leaves t)*starDarkSeries z (zeroRows t)) =
    starScale z s t*(starSumSeries z (zeroRows s)-starSumSeries z (zeroRows u)) := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℚ)).mono
  intro x hx
  change 0<x at hx
  change eval x _=eval x _
  have ha : (z-1)*((z-1)⁻¹*(1+x))=1+x := mul_inv_cancel_left₀ (sub_ne_zero.mpr hz.ne') _
  simp only [starScale,eval_mul,eval_add,eval_sub,eval_neg,eval_pow,eval_one,eval_X,eval_C,
    terminal_sample,parameter_sample,star_dark_eval,star_sum_eval]
  exact e.still_point x z _ hp ht eq ha hx.ne'

lemma star_scale_unit (hz : 1<z) (s t : Trunk.Side) : eval 0 (starScale z s t)≠0 := by
  have h : (z-1)⁻¹≠0 := inv_ne_zero (sub_ne_zero.mpr hz.ne')
  simp only [starScale,eval_mul,eval_pow,eval_neg,eval_one,parameter_sample,add_zero,mul_one]
  exact mul_ne_zero (mul_ne_zero h (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) (pow_ne_zero _ h)

lemma star_order_cancel {p q : R} {n : ℕ} (hp : eval 0 p≠0) (h : X^n ∣ p*q) :
    X^n ∣ q := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h ⊢
    have hn : ¬X ∣ p := by rw [X_dvd_iff,coeff_zero_eq_eval_zero];exact hp
    have k : X ∣ p*q := (dvd_mul_right _ _).trans h
    obtain ⟨b,rfl⟩ := (prime_X.dvd_or_dvd k).resolve_left hn
    rw [mul_left_comm p] at h
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left X_ne_zero).mp h))

theorem Spoked.still_variation (e : Spoked s t u v) (hp : positive s=0) (ht : effective t=0)
    (eq : zeroRows t=zeroRows v) (hz : 1<z)
    (h : X^((zeroRows s).card+1) ∣ starDarkSeries z (zeroRows s)-starDarkSeries z (zeroRows u)) :
    X^((zeroRows s).card+1) ∣ starSumSeries z (zeroRows s)-starSumSeries z (zeroRows u) := by
  apply star_order_cancel (star_scale_unit z hz s t)
  rw [←e.still_series z hp ht eq hz]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _

theorem Spoked.isolates_eq (e : Spoked s t u v) (hp : positive s=0) (ht : effective t=0) :
    zeroRows t=zeroRows v := by
  have hn : zeroRows t≠0 := fun k =>
    empty_width_lit e.trees.right (by simp [Trunk.widths,k]) (effective_zero ht).1
  exact RowRec.star_far e hn (e.squares hp ht)

theorem Spoked.remaining_G (e : Spoked s t u v) (ht : effective t=0)
    (eq : zeroRows t=zeroRows v) :
    RowRec.G RowRec.labels (zeroRows s)=RowRec.G RowRec.labels (zeroRows u) := by
  have h := RowRec.star_factors e.toOne
  rw [eq,show leaves t=leaves v from congrArg Prod.snd (e.head ht)] at h
  apply mul_right_cancel₀ _ h
  intro hz
  rw [RowRec.F,←map_zero (RowRec.transform RowRec.labels (leaves v))] at hz
  exact (RowRec.product_monic _).ne_zero (RowRec.transform_injective _ _ hz)

end D7.Zero
end

-- Original module D7.ZeroStarRows
/-!
# Separating all zero rows of a star with at least two spokes

At positive effective degree the reversed products distinguish the
rows directly. In the remaining case the isolate square sums recover
the entire opposite side. The next reversed coefficient recovers the
last star moment, including for a constant spoke width.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

theorem Spoked.rows (e : Spoked s t u v) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v := by
  by_cases h : positive s≠0 ∨ State.effective t≠0
  · exact e.nonempty h
  push Not at h
  obtain ⟨hp,ht⟩ := h
  have right := e.isolates_eq hp ht
  have g := e.remaining_G ht right
  refine ⟨RowRec.star_moments _ _ e.count e.many g ?_,right⟩
  intro z hz
  exact e.still_variation z hp ht right hz
    (RowRec.star_darks z (reversedParam z) _ _ e.count e.many g)

theorem star_rows (e : RowRec.StarData s t u v) (h : 2≤(zeroRows s).card)
    (bs : ∀ p, bucket s p=bucket u p) (bt : ∀ p, bucket t p=bucket v p)
    (tips : direct s=direct u)
    (near : centreType t ::ₘ childKinds s=centreType v ::ₘ childKinds u)
    (far : childKinds t=childKinds v) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v :=
  Spoked.rows ⟨e,h,bs,bt,tips,near,far⟩

end D7.Zero
end

-- Original module D7.RowRecStarPrepared
/-!
# All one-zero-centre comparisons containing a zero edge

The orientation, neighbours and terminal aggregates are consequences
of the tree comparison. The single-spoke calculation and the separation
of the two row factors complete exactly the interface of Section 12.
-/

noncomputable section
namespace D7.RowRec
open Trunk (zeroRows)

variable {s t u v : Trunk.Side}

theorem star_prepared (e : Single.One s t u v) (hs : zeroRows s≠0) :
    Single.Prepared s t u v := by
  have a := star_data e hs
  by_cases h : 2≤(zeroRows s).card
  · have tips := a.direct_eq h
    obtain ⟨left,right⟩ := D7.Zero.star_rows a h (a.spoke_groups h) a.isolate_groups tips a.near a.far
    exact ⟨left,right,tips,a.near,a.far,a.mark⟩
  have k := Multiset.card_pos.mpr hs
  exact OneSpoke.prepared ⟨a,by omega⟩

end D7.RowRec
end

-- Original module D7.OneComplete
/-!
# Recovery whenever some centre has no original leaf

Both possible orientations of the comparison are deduced from the
cut table. The distinction between a single spoke and a wider star
has already been resolved in the comparison data.
-/
noncomputable section
open SimpleGraph
namespace D7.Trunk

variable {s t u v : Side}

theorem one_oriented (o : Single.One s t u v) : allChildren s t=allChildren u v := by
  by_cases h : zeroRows s=0
  · exact Single.isolated_children o h
  exact Single.prepared_children o (RowRec.star_prepared o h)

theorem one_left (m : Match s t u v) (hs : leaves s=0) (ht : leaves t≠0) :
    allChildren s t=allChildren u v := by
  rcases State.centre_status m with ⟨a,b⟩|⟨a,b⟩
  · exact one_oriented ⟨m,hs,ht,a.mp hs,fun h => ht (b.mpr h)⟩
  exact (one_oriented ⟨Zero.exchange_right m,hs,ht,a.mp hs,fun h => ht (b.mpr h)⟩).trans
    (add_comm _ _)

theorem some_bare (m : Match s t u v) (h : leaves s=0 ∨ leaves t=0) :
    allChildren s t=allChildren u v := by
  by_cases hs : leaves s=0
  · by_cases ht : leaves t=0
    · exact bare_children m ⟨hs,ht⟩
    exact one_left m hs ht
  exact (add_comm _ _).trans (one_left (Zero.exchange_left m) (h.resolve_left hs) hs)

lemma positive_matching_bare (h : 0<nu s t) : leaves s=0 ∨ leaves t=0 := by
  by_contra! a
  exact h.ne' ((nu_zero s t).mpr ⟨.inl a.1,fun k => (a.1 k).elim,fun k => (a.2 k).elim⟩)

theorem nonzero_matching (m : Match s t u v) (h : 0<nu s t) :
    allChildren s t=allChildren u v := some_bare m (positive_matching_bare h)

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem some_bare_graph (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7) (e : OrdinaryCSFEq G H)
    (h : ∃ p : Geometry.Presentation G 2, leaves p.s=0 ∨ leaves p.t=0) :
    Nonempty (G ≃g H) := by
  obtain ⟨p,b⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact some_bare (observations hg hh hd e p q) b

end D7.Trunk
end
