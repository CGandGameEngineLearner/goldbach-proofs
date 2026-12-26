import Conjectures.ChromaticTrees.DiameterSevenReconstruction.LawIterate

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.LawResponse
/-! # Specializing the response of the positive branches -/
noncomputable section
namespace D7.Arc
open Trunk Pole Symbol SeriesOps

def den (L : Row) := (L.map fun i => 1+SeriesOps.y i).prod
def numerator (d h : ℕ) (L : Row) :=
  iterate (1+SeriesOps.y h) (fun t => Y (h+t)) d (L.card+1) L

variable {L : Row} {N n h d : ℕ}

lemma eval_den (le : L.sum≤N) : evaluate N (L.map b).prod=den L := by
  rw [map_multiset_prod,Multiset.map_map,den]
  apply congrArg Multiset.prod
  exact Multiset.map_congr rfl fun i hi => eval_b ((Multiset.le_sum_of_mem hi).trans le)

lemma eval_block (le : h+L.sum≤N) :
    evaluate N (block h L)=(1+SeriesOps.y h)*den L*Y (h+L.sum) := by
  rw [block_eq,map_mul,map_mul,eval_y le,eval_b (by omega),eval_den (by omega)]

lemma eval_full (le : h+L.sum+d≤N) :
    evaluate N (full h d L)=(1+SeriesOps.y h)*den L*Y (h+(L.sum+d)) := by
  rw [full,map_mul,map_mul,eval_y le,eval_b (by omega),eval_den (by omega),Nat.add_assoc]

lemma eval_iter (hp : 0<h) (le : h+L.sum+d≤N) (big : L.card<n) :
    evaluate N (R d h L)=den L*iterate (1+SeriesOps.y h) (fun t => Y (h+t)) d n L := by
  induction n generalizing L with
  | zero => omega
  | succ n ih =>
    rw [R_rest d h hp,map_sub,eval_full le,iterate,mul_sub,mul_left_comm (den L),
      ←mul_assoc, map_multiset_sum,Multiset.map_map,sum_multiply]
    congr 1
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro p ha
    have z := Multiset.mem_antidiagonal.mp (Multiset.mem_filter.mp ha).1
    have g := congrArg Multiset.sum z
    rw [Multiset.sum_add] at g
    have b := only_smaller ha
    have den_eq : den L=den p.1*den p.2 := by rw [←z,den,den,den,Multiset.map_add,Multiset.prod_add]
    rw [Function.comp_apply,map_mul,eval_block (by omega),ih (by omega) (by omega),den_eq]
    ring

lemma eval_response (hp : 0<h) (le : h+L.sum+d≤N) :
    evaluate N (R d h L)=den L*numerator d h L := eval_iter hp le (Nat.lt_succ_self _)

end D7.Arc
end

-- Original module D7.LawLevel
/-! # Restoring numerator variables by their indices -/
noncomputable section
namespace D7.Arc
open Trunk Pole Symbol SeriesOps Cutoff

variable {L : Row} {N n h d : ℕ}

lemma iter_eq (u : PS) (F G : ℕ → PS) (v : Pole.valid L) (hd : 0<d)
    (e : ∀ i, 0 < i → i ≤ L.sum+d → F i=G i) :
    iterate u F d n L=iterate u G d n L := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [iterate,iterate,e _ (by omega) le_rfl]
    congr 1
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro p hp
    obtain ⟨a,b⟩ := Multiset.mem_filter.mp hp
    have z := Multiset.mem_antidiagonal.mp a
    obtain ⟨s,t⟩ := valid_parts v z
    have eq := congrArg Multiset.sum z
    rw [Multiset.sum_add] at eq
    rw [e _ (valid_sum s b) (by omega),ih t (fun i hi le => e i hi (by omega))]

lemma iter_diff (u : PS) (F G : ℕ → PS) (a : PS) (e : ∀ i, a ∣ F i-G i) :
    a ∣ iterate u F d n L-iterate u G d n L := by
  induction n generalizing L with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate,iterate,sub_sub_sub_comm,←mul_sub,←Multiset.sum_map_sub]
    apply dvd_sub (dvd_mul_of_dvd_right (e _) _)
    apply Multiset.dvd_sum
    intro z hz
    obtain ⟨p,_,rfl⟩ := Multiset.mem_map.mp hz
    rw [show ∀ x y z t : PS, x*y-z*t=(x-z)*y+z*(y-t) by intros;ring,←mul_sub]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (e _) _) _)
      (dvd_mul_of_dvd_right ih _)

lemma cap_sum (L : Row) (N : ℕ) :
    min N (L.map (min N)).sum=min N L.sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons i L ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons]
    omega

lemma iter_cut (u : PS) (hh : 0<h) (d n N : ℕ) (L : Row) :
    iterate u (fun a => useLevel N (h+a)) d n (L.map (min N))=
      iterate u (fun a => useLevel N (h+a)) d n L := by
  have step (L : Row) (k : ℕ) :
      useLevel N (h+((L.map (min N)).sum+k))=useLevel N (h+(L.sum+k)) := by
    have c := cap_sum L N
    unfold useLevel
    split_ifs <;> first | rfl | omega | exact congrArg Y (by omega)
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [iterate,iterate,step,map_only,Multiset.map_map]
    congr 1
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro p _
    simp only [mapped,Function.comp_apply,ih]
    exact congrArg (fun r => u*r*_) (step p.1 0)

end D7.Arc
end

-- Original module D7.LawVectors
/-! # Recovering the labelled row from its exponent vector -/
noncomputable section
open OrderDual
namespace D7.Arc
open Trunk Pole SeriesOps Cutoff Initial

def vec (L : Row) : Mon := (L.map fun i => Finsupp.single (toDual i) 1).sum

lemma vec_cons (i : ℕ) (L : Row) :
    vec (i ::ₘ L)=vec L+Finsupp.single (toDual i) 1 := by
  rw [vec,vec,Multiset.map_cons,Multiset.sum_cons,add_comm]

lemma vec_count (L : Row) (i : ℕ) : vec L (toDual i)=L.count i := by
  induction L using Multiset.induction_on with
  | empty => simp [vec]
  | cons k L ih =>
    simp only [vec_cons,Finsupp.add_apply,ih,Multiset.count_cons,Finsupp.single_apply]
    by_cases e : i=k
    · simp [e]
    simp [e,Ne.symm e]

lemma vec_inj : Function.Injective vec := by
  intro L M e
  apply Multiset.ext.mpr
  intro i
  rw [←vec_count,←vec_count,e]

lemma vec_card (L : Row) : weight (vec L)=L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [vec]
  | cons i L ih => rw [vec_cons,map_add,ih,Multiset.card_cons];simp [weight,Finsupp.weight_apply]

lemma vec_den (L : Row) : bs (vec L)=den L := by
  induction L using Multiset.induction_on with
  | empty => simp [vec,den,bs]
  | cons i L ih =>
    rw [vec_cons,bs_single,ih,mul_comm,den,den,Multiset.map_cons,Multiset.prod_cons];rfl

def padded (j N : ℕ) (n : Mon) : Row :=
  (Finset.univ : Finset (Fin j)).val.map (fun i => max 1 (cap n i.val N))

lemma padded_positive (j N : ℕ) (n : Mon) : Pole.valid (padded j N n) := by
  intro i hi
  obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hi
  omega

lemma padded_card (j N : ℕ) (n : Mon) : (padded j N n).card=j := by
  simp [padded]

lemma actual_row {L : Row} {j : ℕ} (l : L.card=j) :
    (Finset.univ : Finset (Fin j)).val.map (fun i => value (vec L) i.val)=L := by
  apply Multiset.ext.mpr
  intro i
  rw [Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
  have e := multiplicity ((vec_card L).trans l) i
  rw [vec_count] at e
  refine Eq.trans ?_ e
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro k _
  exact eq_comm

lemma padded_eq {L : Row} {j N : ℕ} (v : Pole.valid L) (l : L.card=j) (h : L.sum≤N) :
    padded j N (vec L)=L := by
  have g := actual_row l
  rw [padded]
  refine Eq.trans ?_ g
  apply Multiset.map_congr rfl
  intro i hi
  have k : value (vec L) i.val ∈ L :=
    Eq.mp (congrArg (fun K => value (vec L) i.val ∈ K) g) (Multiset.mem_map.mpr ⟨i,hi,rfl⟩)
  have p := v _ k
  have m := Multiset.le_sum_of_mem k
  rw [cap,ite_eq_left (has_of_lt (by rw [vec_card,l];exact i.isLt))]
  omega

end D7.Arc
end

-- Original module D7.LawLadder
/-! # The step at each numerator cutoff -/
noncomputable section
open OrderDual
namespace D7.Arc
open Trunk Pole SeriesOps Cutoff Initial

def readLevel (j h d N : ℕ) (n : Mon) :=
  iterate (1+SeriesOps.y h) (fun t => useLevel N (h+t)) d (j+1) (padded j N n)
def rise (j h d N : ℕ) (n : Mon) := readLevel j h d (N+1) n-readLevel j h d N n

variable {j h d N : ℕ}

lemma read_ignore (j h d N : ℕ) : ignores (readLevel j h d N) N := by
  intro i hi n
  simp only [readLevel,padded,cap_high hi]

lemma rise_ignore (j h d N : ℕ) : ignores (rise j h d N) (N+1) := by
  intro i hi n
  rw [rise,rise,read_ignore j h d _ i hi,read_ignore j h d _ i (by omega)]

lemma padded_down (j N : ℕ) (n : Mon) :
    (padded j (N+1) n).map (min N)=(padded j N n).map (min N) := by
  rw [padded,padded,Multiset.map_map,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  have u := cap_down n i.val N
  simp only [Function.comp_apply]
  omega

lemma rise_dvd (hp : 0<h) (j d N : ℕ) (n : Mon) :
    SeriesOps.y (N+1) ∣ rise j h d N n := by
  rw [rise,readLevel,readLevel,←iter_cut _ hp d _ N,←padded_down,iter_cut _ hp]
  exact iter_diff _ _ _ _ (fun i => level_div _ _)

lemma read_end {L : Row} (hd : 0<d) (v : Pole.valid L) (l : L.card=j)
    (le : h+L.sum+d≤N) : readLevel j h d N (vec L)=numerator d h L := by
  rw [readLevel,padded_eq v l (by omega),numerator,l]
  apply iter_eq _ _ _ v hd
  intro i _ hi
  rw [useLevel,ite_eq_left (by omega)]

def startValue {T : Type} [CommRing T] (j : ℕ) (u : T) :=
  iterate u (fun _ => 1) 0 (j+1) (Multiset.replicate j 1)

lemma read_base (j : ℕ) (hd : 0<d) (le : N≤h) (n : Mon) :
    readLevel j h d N n=startValue j (1+SeriesOps.y h) := by
  rw [readLevel,startValue]
  refine Eq.trans (iter_eq _ _ (fun _ => 1) (padded_positive j N n) hd
    (fun i hi _ => by rw [useLevel,ite_eq_right (by omega)])) ?_
  have e := same_constant (1+SeriesOps.y h) 0 d (j+1) (padded j N n) (fun _ => 1)
  rwa [Multiset.map_const',padded_card,eq_comm] at e

end D7.Arc
end

-- Original module D7.LawSeed
/-! # The last coefficient with all numerator variables set to one -/
noncomputable section
open Polynomial
namespace D7.Arc
open Trunk Pole

def seed (j : ℕ) := startValue j (1+X : ℚ[X])
def amplitude : ℕ → ℚ
  | 0 => 1
  | k+1 => -((k+1:ℕ):ℚ)*amplitude k

lemma amp_ne (n : ℕ) : amplitude n≠0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    rw [amplitude]
    exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) ih

def PeakAt (n : ℕ) (p : ℚ[X]) (a : ℚ) := p.natDegree≤n ∧ p.coeff n=a

lemma sum_peak {T : Type} {s : Multiset T} {n : ℕ} {f : T → ℚ[X]} {g : T → ℚ}
    (h : ∀ i∈s, PeakAt n (f i) (g i)) :
    PeakAt n (s.map f).sum (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [PeakAt]
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons]
    have u := h a (Multiset.mem_cons_self ..)
    have v := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    exact ⟨(natDegree_add_le _ _).trans (max_le u.1 v.1),by rw [coeff_add,u.2,v.2]⟩

lemma seed_start : PeakAt 1 (1+X) 1 := by
  rw [add_comm]
  exact ⟨by simp,by rw [coeff_add,coeff_X_one,coeff_one,ite_eq_right (by decide),add_zero]⟩

lemma seed_mul {n : ℕ} {p : ℚ[X]} {v : ℚ} (h : PeakAt n p v) :
    PeakAt (n+1) ((1+X)*p) v := by
  rw [add_comm n]
  exact ⟨natDegree_mul_le.trans (Nat.add_le_add seed_start.1 h.1),
    by rw [coeff_mul_add_eq_of_natDegree_le seed_start.1 h.1,seed_start.2,h.2,one_mul]⟩

lemma iteration_peak (n : ℕ) (L : Row) (h : L.card<n) :
    PeakAt (L.card+1) (iterate (1+X) (fun _ => 1) 0 n L) (amplitude L.card) := by
  induction n generalizing L with
  | zero => omega
  | succ n ih =>
    rw [iterate]
    simp only [mul_one]
    by_cases z : L=0
    · subst L
      have u : only 0=0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro p hp
        obtain ⟨g,e⟩ := Multiset.mem_filter.mp hp
        have k := FD.split_size g
        rw [Multiset.card_zero] at k
        exact e (Multiset.card_eq_zero.mp (by omega))
      rw [u,Multiset.map_zero,Multiset.sum_zero,sub_zero];exact seed_start
    have lt := Multiset.card_pos.mpr z
    let g := fun p : Row × Row => if p.1.card=1 then amplitude (L.card-1) else 0
    have t := sum_peak (n:=L.card+1) (s:=only L) (g:=g)
      (f:=fun p => (1+X)*iterate (1+X) (fun _ => 1) 0 n p.2) (by
        intro p hp
        have s := only_smaller hp
        have r := seed_mul (ih p.2 (by omega))
        have eq := FD.split_size (Multiset.mem_filter.mp hp).1
        dsimp only [g]
        by_cases one : p.1.card=1
        · rw [ite_eq_left one,show L.card-1=p.2.card by omega,show L.card=p.2.card+1 by omega]
          exact r
        rw [ite_eq_right one]
        exact ⟨by have := r.1; omega,coeff_eq_zero_of_natDegree_lt (by have := r.1; omega)⟩)
    have a := seed_start.1
    refine ⟨(natDegree_sub_le _ _).trans (max_le (by omega) t.1),?_⟩
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : natDegree (1+X:ℚ[X])<L.card+1),
      t.2,restricted_sum L g (amplitude (L.card-1)) (fun _ _ => rfl)]
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero lt.ne'
    rw [hm,Nat.succ_eq_add_one,Nat.add_sub_cancel,zero_sub,amplitude,neg_mul]

lemma seed_peak (j : ℕ) : PeakAt (j+1) (seed j) (amplitude j) := by
  have h := iteration_peak (j+1) (Multiset.replicate j 1) (by simp)
  rw [Multiset.card_replicate] at h
  exact h

end D7.Arc
end

-- Original module D7.LawInitial
/-! # A common surviving term for the recursively defined seed -/
noncomputable section
open scoped Classical
open OrderDual MvPowerSeries
namespace D7.Arc
open Initial SeriesOps

lemma value_sum (j h : ℕ) :
    startValue j (1+y h)=∑ r ∈ Finset.range (j+2), C ((seed j).coeff r)*y h^r := by
  let ev : Polynomial ℚ →+* PS := Polynomial.eval₂RingHom C (y h)
  have k : ev (seed j)=startValue j (1+y h) := by
    rw [seed,startValue,map_iterate,map_add,map_one,
      show ev Polynomial.X=y h from Polynomial.eval₂_X _ _]
    simp only [Function.comp_def,map_one,startValue]
  rw [←k]
  exact Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (seed_peak j).1) _

variable {j : ℕ} (a : Input j)

def principal : PS :=
  ∑ p ∈ a.terms, C (a.coef p) * mon p.2 * startValue j (1+y p.1)

lemma main_sum (m : Mon) : MvPowerSeries.coeff m (principal a)=
    ∑ p ∈ a.terms, ∑ r ∈ Finset.range (j+2),
      if bump p r=m then a.coef p*(seed j).coeff r else 0 := by
  rw [principal,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [value_sum,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have mm : mon p.2*y p.1^r=mon (bump p r) := by
    rw [mon,y,X_pow_eq,monomial_mul_monomial,one_mul]
    rfl
  rw [mul_mul_mul_comm,mm,←map_mul,coeff_C_mul,mon,coeff_monomial]
  by_cases e : bump p r=m
  · simp [e]
  simp [e,Ne.symm e]

lemma main_support {m : Mon} (h : MvPowerSeries.coeff m (principal a)≠0) :
    m∈candidates a := by
  rw [main_sum] at h
  obtain ⟨p,hp,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨r,hr,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have e : bump p r=m := by_contra fun ne => nz (ite_eq_right ne)
  exact Finset.mem_image.mpr ⟨(p,r),Finset.mem_product.mpr ⟨hp,hr⟩,e⟩

lemma main_witness {p : Entry} (hp : Preferred a p) :
    MvPowerSeries.coeff (bump p (j+1)) (principal a)≠0 := by
  rw [main_sum,Finset.sum_eq_single_of_mem p hp.1]
  · rw [Finset.sum_eq_single_of_mem (j+1) (Finset.mem_range.mpr (by omega))]
    · rw [ite_eq_left rfl,(seed_peak j).2]
      exact mul_ne_zero (a.present p hp.1) (amp_ne _)
    intro r hr ne
    rw [Finset.mem_range] at hr
    exact ite_eq_right (fun hit => ne (unique_top a hp hp.1 (by omega) hit).2)
  intro q hq ne
  refine Finset.sum_eq_zero (fun r hr => ?_)
  rw [Finset.mem_range] at hr
  exact ite_eq_right (fun hit => ne (unique_top a hp hq (by omega) hit).1)

end D7.Arc
end

-- Original module D7.LawEarliest
/-! # No increment modifies a monomial below all the barriers -/
noncomputable section
open scoped Classical
open OrderDual MvPowerSeries
namespace D7.Arc
open SeriesOps Initial Cutoff

variable {j : ℕ}

lemma earliest (a : Input j) :
    ∃ m c, InitialTerm (principal a) m c ∧ ∀ p ∈ a.terms, toLex m < toLex (barrier j p) := by
  obtain ⟨p,hp⟩ := choose_term a
  have hw := main_witness a hp
  let S := (candidates a).filter (fun u => MvPowerSeries.coeff u (principal a)≠0)
  have mem : bump p (j+1) ∈ S := Finset.mem_filter.mpr ⟨main_support a hw,hw⟩
  obtain ⟨m,hm,best⟩ := S.exists_min_image toLex ⟨_,mem⟩
  refine ⟨m,MvPowerSeries.coeff m (principal a),⟨rfl,(Finset.mem_filter.mp hm).2,?_⟩,?_⟩
  · intro u hu
    by_contra ne
    exact hu.not_ge (best u (Finset.mem_filter.mpr ⟨main_support a ne,ne⟩))
  intro v hv
  exact lt_of_le_of_lt (best _ mem) ((before_barrier a hp.1).trans_le (hp.2.1 v hv))

variable (T : Table j)

def totalLevel (d N : ℕ) := ∑ h ∈ T.roots, op (readLevel j h d N) (T.poly h)

lemma total_zero {d : ℕ} (hd : 0<d) : totalLevel T d 0=principal (collect T) := by
  rw [totalLevel,principal,collect_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [apply_op]
  simp only [read_base j hd (Nat.zero_le h),←Finset.sum_mul,shifted_sum]
  rfl

lemma total_rise (d N : ℕ) :
    totalLevel T d (N+1)-totalLevel T d N=∑ h ∈ T.roots, op (rise j h d N) (T.poly h) := by
  rw [totalLevel,totalLevel,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  simp only [apply_op,←Finset.sum_sub_distrib,rise,mul_sub]

lemma rise_late {d : ℕ} (hd : 0<d) (N : ℕ) {v : Mon}
    (e : MvPowerSeries.coeff v (totalLevel T d (N+1))≠MvPowerSeries.coeff v (totalLevel T d N)) :
    ∃ p∈(collect T).terms, toLex (barrier j p)<toLex v := by
  have nz := sub_ne_zero.mpr e
  rw [←map_sub,total_rise,map_sum] at nz
  obtain ⟨h,hh,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have lt : h<N+1 := by
    by_contra! g
    have u : op (rise j h d N) (T.poly h)=0 := by
      rw [apply_op]
      exact Finset.sum_eq_zero fun n _ => by
        rw [rise,read_base _ hd g,read_base _ hd (by omega),sub_self,mul_zero]
    rw [u,map_zero] at ne
    exact ne rfl
  obtain ⟨n,hn,q⟩ := changed (j:=j) _ lt (rise_ignore j h d N)
    (rise_dvd (T.pos h hh) j d N) _ ne
  exact ⟨(h,n),Finset.mem_biUnion.mpr ⟨h,hh,Finset.mem_image.mpr ⟨n,hn,rfl⟩⟩,q⟩

end D7.Arc
end

-- Original module D7.LawInput
/-! # The actual signed subrow table as a homogeneous input -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace D7.Arc
open Trunk Pole Deck SeriesOps Initial

def piece (h : ℕ) (a : Tag) : MP :=
  if a.1=h then monomial (vec a.2) 1 else 0
def encode (A : Bag) (h : ℕ) := (A.map (piece h)).sum
def indices (A B : Bag) := ((A+B).map Prod.fst).toFinset

lemma encode_add (a : Tag) (A : Bag) (h : ℕ) :
    encode (a ::ₘ A) h=piece h a+encode A h := by
  rw [encode,Multiset.map_cons,Multiset.sum_cons,encode]

lemma encode_count (A : Bag) (h : ℕ) (L : Row) :
    (encode A h).coeff (vec L)=A.count (h,L) := by
  induction A using Multiset.induction_on with
  | empty => simp [encode]
  | cons a A ih =>
    rw [encode_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih,Multiset.count_cons,Nat.cast_add,piece,add_comm]
    by_cases g : h=a.1
    · subst h
      rw [ite_eq_left rfl,coeff_monomial]
      simp only [vec_inj.eq_iff]
      by_cases n : L=a.2
      · simp [n]
      simp [n,Ne.symm n,Prod.ext_iff]
    rw [ite_eq_right (Ne.symm g),AddMonoidAlgebra.coeff_zero,ite_eq_right (fun e => g (congrArg Prod.fst e))]
    simp

variable {j h : ℕ} {A B : Bag}

lemma encode_degree (e : Layer j A) (h : ℕ) : (encode A h).IsHomogeneous j := by
  induction A using Multiset.induction_on with
  | empty => simpa [encode] using isHomogeneous_zero ℕᵒᵈ ℚ j
  | cons a A ih =>
    rw [encode_add]
    apply IsHomogeneous.add _ (ih (fun x t => e _ (Multiset.mem_cons_of_mem t)))
    intro d hd
    rw [piece] at hd
    split at hd
    · rw [coeff_monomial] at hd
      have eq : vec a.2=d := by_contra fun ne => hd (ite_eq_right ne)
      rw [←eq]
      exact (vec_card _).trans (e _ (Multiset.mem_cons_self ..)).2.2
    exact (hd (by simp)).elim

lemma as_input (l : Layer j A) (r : Layer j B) (ne : A≠B) :
    ∃ T : Table j, T.roots=indices A B ∧ T.poly=fun h => encode A h-encode B h := by
  have g : ∀ h, h∈indices A B ↔ ∃ a∈A+B, a.1=h :=
    fun _ => Multiset.mem_toFinset.trans Multiset.mem_map
  have x : ∃ a, A.count a≠B.count a := by
    by_contra! q
    exact ne (Multiset.ext.mpr q)
  obtain ⟨a,ha⟩ := x
  have t : a∈A+B := by
    by_contra w
    have b := not_or.mp (mt Multiset.mem_add.mpr w)
    exact ha ((Multiset.count_eq_zero.mpr b.1).trans (Multiset.count_eq_zero.mpr b.2).symm)
  refine ⟨⟨indices A B,(fun h => encode A h-encode B h),?_,?_,
    (fun _ _ => (encode_degree l _).sub (encode_degree r _))⟩,rfl,rfl⟩
  · intro h hh
    obtain ⟨u,hu,rfl⟩ := (g _).mp hh
    exact (Seat.layer_plus l r u hu).1
  refine ⟨a.1,(g _).mpr ⟨a,t,rfl⟩,?_⟩
  intro z
  have e := congrArg (fun w : MP => w.coeff (vec a.2)) (sub_eq_zero.mp z)
  rw [encode_count,encode_count,Prod.mk.eta] at e
  exact ha (Nat.cast_injective (R:=ℚ) e)

end D7.Arc
end

-- Original module D7.LawLink
/-! # Linking the stabilized cutoff sum to the ordinary response -/
noncomputable section
open scoped Classical
open Filter
namespace D7.Arc
open Trunk Pole SeriesOps Initial Cutoff Deck Symbol

def settled (d h : ℕ) (L : Row) := den L*numerator d h L
def value (A B : Bag) (d : ℕ) := FD.delta A B (settled d)
def readBag (j d N : ℕ) (S : Finset ℕ) (A : Bag) :=
  ∑ h ∈ S, op (readLevel j h d N) (encode A h)

variable {j d : ℕ} {A B : Bag} {S : Finset ℕ}

lemma stabilize (a : Layer j A) (hd : 0<d) (incl : ∀ t∈A, t.1∈S) :
    ∀ᶠ N in atTop, readBag j d N S A=FD.total A (settled d) ∧
      evaluate N (FD.total A (R d))=FD.total A (settled d) := by
  induction A using Multiset.induction_on with
  | empty => simp [readBag,encode,FD.total]
  | cons t A ih =>
    have g := a t (Multiset.mem_cons_self ..)
    have k := incl _ (Multiset.mem_cons_self t A)
    have prev := ih (fun x hx => a x (Multiset.mem_cons_of_mem hx))
      (fun x hx => incl x (Multiset.mem_cons_of_mem hx))
    filter_upwards [prev,eventually_ge_atTop (t.1+t.2.sum+d)] with N q le
    rw [FD.total_cons,FD.total_cons,map_add,q.2,eval_response g.1 le]
    refine ⟨?_,rfl⟩
    simp only [readBag,encode_add,map_add,Finset.sum_add_distrib]
    rw [←readBag,q.1,Finset.sum_eq_single_of_mem t.1 k]
    · rw [piece,ite_eq_left rfl,on_monomial,map_one,one_mul,vec_den,read_end hd g.2.1 g.2.2 le]
      rfl
    intro h _ ne
    rw [piece,ite_eq_right (Ne.symm ne),map_zero]

lemma linked (l : Layer j A) (r : Layer j B) (hd : 0<d)
    {T : Table j} (roots : T.roots=indices A B) (f : T.poly=fun h => encode A h-encode B h) :
    ∀ᶠ N in atTop, totalLevel T d N=value A B d ∧
      evaluate N (Seat.responseAt A B d)=value A B d := by
  have a := stabilize (S:=indices A B) l hd (fun t ht =>
    Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨t,Multiset.mem_add.mpr (.inl ht),rfl⟩))
  have b := stabilize (S:=indices A B) r hd (fun t ht =>
    Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨t,Multiset.mem_add.mpr (.inr ht),rfl⟩))
  filter_upwards [a,b] with N x y
  rw [totalLevel,roots,f,value,FD.delta,Seat.responseAt,FD.delta,map_sub,x.2,y.2]
  simp only [map_sub,Finset.sum_sub_distrib]
  rw [←readBag,←readBag,x.1,y.1]
  exact ⟨rfl,trivial⟩

end D7.Arc
end

-- Original module D7.LawFinal
/-! # A simultaneous first coefficient for the actual marked responses -/
noncomputable section
open Filter
namespace D7.Arc
open Trunk Pole SeriesOps Initial Deck

variable {j d : ℕ} {A B : Bag}

lemma stable_coeff (T : Table j) (hd : 0<d) {v : Mon}
    (h : ∀ p∈(collect T).terms, toLex v<toLex (barrier j p)) (N : ℕ) :
    MvPowerSeries.coeff v (totalLevel T d N)=MvPowerSeries.coeff v (principal (collect T)) := by
  induction N with
  | zero => rw [total_zero _ hd]
  | succ n ih =>
    rw [←ih]
    by_contra ne
    obtain ⟨p,hp,e⟩ := rise_late T hd n ne
    exact (h p hp).not_ge e.le

theorem common_initial (l : Layer j A) (r : Layer j B) (n : A≠B) :
    coherent (Seat.responseAt A B) := by
  obtain ⟨T,u,f⟩ := as_input l r n
  obtain ⟨m,c,h,low⟩ := earliest (collect T)
  refine ⟨value A B,fun d hd => (linked l r hd u f).mono (fun _ e => e.2),m,c,?_⟩
  intro d hd
  obtain ⟨N,eq,_⟩ := (linked l r hd u f).exists
  rw [←eq]
  exact ⟨(stable_coeff T hd low N).trans h.1,h.2.1,fun v hv =>
    (stable_coeff T hd (fun p hp => hv.trans (low p hp)) N).trans (h.2.2 v hv)⟩

theorem common : RowRec.CommonLaw := law_of common_initial

end D7.Arc
end
