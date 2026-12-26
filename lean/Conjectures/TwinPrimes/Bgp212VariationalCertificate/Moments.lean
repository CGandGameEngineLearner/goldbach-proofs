import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Reduction

section
noncomputable section
namespace Bgp212.C3
open Bgp212Simplex
open MonoSym (extWord initWord last_ext init_ext ext_init)
open Moments (uZ)
variable {n : ℕ}

def initMask (s : FinMask212 (n+1)) : FinMask212 n := Finset.univ.filter (fun i => i.castSucc ∈ s)
def stepWeight (g : ℤ) (r i : ℕ) : ℤ :=
  (r.choose i : ℤ) * g ^ (r-i) * i.factorial
def stepKernel (s t : FinMask212 (n+1)) (r : ℕ) (F : ℕ → ℕ → ℤ) (u v : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (r+1), stepWeight (Moments.uZ s t (Fin.last n)) r i *
    (if Fin.last n ∈ s then F (u+i) v else F u (v+i))
def shiftMoment (s t : FinMask212 n) (p : Fin n → ℕ) (F : ℕ → ℕ → ℤ) : ℤ :=
  ∑ k ∈ Bgp212Simplex.powers p, (∏ i, stepWeight (Moments.uZ s t i) (p i) (k i)) *
    F (∑ i ∈ s, k i) (∑ i ∈ sᶜ, k i)

@[simp] lemma stepKernel_zero (s t : FinMask212 (n+1)) (F : ℕ → ℕ → ℤ) :
    stepKernel s t 0 F = F := by
  ext u v
  simp [stepKernel,stepWeight]

theorem shiftMoment_zero (s t : FinMask212 0) (p : Fin 0 → ℕ) (F : ℕ → ℕ → ℤ) :
    shiftMoment s t p F = F 0 0 := by
  have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i
  have hp : powers p = {p} := by
    ext k
    simp [powers,Subsingleton.elim k p]
    exact Subsingleton.elim _ _
  simp [shiftMoment,hp,hs]

@[simp] lemma mem_initMask (s : FinMask212 (n+1)) (i : Fin n) :
    i ∈ initMask s ↔ i.castSucc ∈ s := by simp [initMask]

lemma sum_extWord (s : FinMask212 (n+1)) (p : Fin n → ℕ) (k : ℕ) :
    (∑ i ∈ s, extWord p k i) = (∑ i ∈ initMask s, p i) +
      if Fin.last n ∈ s then k else 0 := by
  rw [← Finset.univ_inter s,← Finset.sum_ite_mem, Fin.sum_univ_castSucc,Finset.univ_inter]
  simp [extWord,initMask,Finset.sum_filter]

lemma powers_sum (p : Fin n → ℕ) (r : ℕ) (g : (Fin (n+1) → ℕ) → ℤ) :
    (∑ w ∈ powers (extWord p r), g w) =
    ∑ k ∈ powers p, ∑ i ∈ Finset.range (r+1), g (extWord k i) := by
  symm
  rw [← Finset.sum_product']
  have hm (v : Fin (n+1) → ℕ) : v ∈ powers (extWord p r) ↔
      (initWord v, v (Fin.last n)) ∈ powers p ×ˢ Finset.range (r+1) := by
    simp only [powers, Fintype.mem_piFinset, Finset.mem_product]
    rw [Fin.forall_iff_castSucc]
    simp [extWord,initWord,Fin.init,and_comm]
  refine Finset.sum_nbij' (fun w => extWord w.1 w.2) (fun v => (initWord v,v (Fin.last n)))
    ?_ (fun v hv => (hm v).mp hv) ?_ (fun v _ => ext_init v) (fun _ _ => rfl)
  · rintro ⟨k,i⟩ h
    rw [hm,init_ext,last_ext]
    exact h
  · rintro ⟨k,i⟩ _
    simp

theorem shiftMoment_step (s t : FinMask212 (n+1)) (p : Fin n → ℕ) (r : ℕ) (F : ℕ → ℕ → ℤ) :
    shiftMoment s t (MonoSym.extWord p r) F =
      shiftMoment (initMask s) (initMask t) p (stepKernel s t r F) := by
  have hc : initMask sᶜ = (initMask s)ᶜ := by ext; simp
  have hu (i : Fin n) : uZ s t i.castSucc = uZ (initMask s) (initMask t) i := by
    simp [uZ]
  rw [shiftMoment,powers_sum,shiftMoment]
  apply Finset.sum_congr rfl
  intro k _
  rw [stepKernel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.prod_univ_castSucc, sum_extWord, sum_extWord, hc]
  by_cases h : Fin.last n ∈ s <;> simp [extWord,hu,h,mul_assoc]

end Bgp212.C3
end
end

section
noncomputable section
namespace Bgp212.SquareH
open MonoSym Finset

def evalRows {n : ℕ} (r : List B2.Row) (x : V n) (w : ℝ) : ℝ :=
  (r.map fun a => (a.2.map fun t => (t.2 : ℝ)*w^t.1*symm a.1 x).sum).sum

variable {n : ℕ}

private def scalar (t : Term) (x : V n) (w : ℝ) :=
  (t.coeff : ℝ)*w^t.pow*symm t.shape x

private def values (l : List Term) (x : V n) (w : ℝ) :=
  (l.map fun t => scalar t x w).sum

private lemma rows_values (r : List B2.Row) (x : V n) (w : ℝ) :
    evalRows r x w = values (r.flatMap B2.expand) x w := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    simp only [evalRows,values,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,B2.expand,List.map_map,Function.comp_def,scalar] at ih ⊢
    rw [ih]

private lemma reduced_values (l : List Term) (x : V n) (w : ℝ) :
    values (B2.reduceTerms l) x w = values l x w := by
  have add (t : Term) (s : List Term) :
      values (B2.insertTerm t s) x w = scalar t x w + values s x w := by
    cases s with
    | nil => rfl
    | cons y s =>
      rw [B2.insertTerm]
      split
      · rename_i h
        simp only [Bool.and_eq_true,beq_iff_eq] at h
        simp only [values,List.map_cons,List.sum_cons,scalar,Int.cast_add,h.1,h.2]
        ring
      · rfl
  have fold (s : List Term) : values (s.foldr B2.insertTerm []) x w = values s x w := by
    induction s with
    | nil => rfl
    | cons t s ih => rw [List.foldr_cons,add,ih]; rfl
  rw [B2.reduceTerms,fold]
  exact ((B2.tsort_perm 12 l).map fun t => scalar t x w).sum_eq

private lemma run_values (P : List BiTerm) (x : V n) (w : ℝ) :
    run P x w 1 = values (P.map B2.ht) x w := by
  simp [run,values,B2.ht,scalar,BiTerm.eval,Function.comp_def]

theorem evalRows_hdata (x : V n) (w : ℝ) :
    evalRows B2.hdata x w = run (compilePoly .full corpus.flatten) x w 1 := by
  have inject : Function.Injective B2.codeTerm := by
    rintro ⟨p,a,c⟩ ⟨q,b,d⟩ h
    simp only [B2.codeTerm,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl
  rw [rows_values, ← (List.map_injective_iff.mpr inject) B2.h_input, reduced_values]
  exact (run_values _ x w).symm

private def power (k : ℕ) (v : Fin n → ℕ) : Option (Fin n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => i.elim k v

private lemma power_same {k j : ℕ} {u v : Fin n → ℕ} :
    power k u = power j v ↔ u = v ∧ k = j := by
  constructor
  · intro he
    exact ⟨funext fun i => DFunLike.congr_fun he (some i),DFunLike.congr_fun he none⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private def onePoly (n : ℕ) (t : Term) : MvPolynomial (Option (Fin n)) ℝ :=
  ∑ v ∈ words n t.shape, MvPolynomial.monomial (power t.pow v) (t.coeff : ℝ)

private def allPoly (n : ℕ) (l : List Term) : MvPolynomial (Option (Fin n)) ℝ :=
  (l.map (onePoly n)).sum

private lemma one_eval (t : Term) (z : Option (Fin n) → ℝ) :
    MvPolynomial.eval z (onePoly n t) = scalar t (fun i => z (some i)) (z none) := by
  rw [onePoly,map_sum,scalar,symm_words,mul_sum]
  refine sum_congr rfl ?_
  intro v _
  rw [MvPolynomial.eval_monomial]
  have hp (d : Option (Fin n) →₀ ℕ) :
      d.prod (fun i e => z i ^ e) = ∏ i, z i ^ d i := by
    unfold Finsupp.prod
    apply prod_subset (subset_univ _)
    intro i _ h
    simp only [Finsupp.notMem_support_iff.mp h, pow_zero]
  rw [hp,Fintype.prod_option,mul_assoc]
  rfl

private lemma all_eval (l : List Term) (z : Option (Fin n) → ℝ) :
    MvPolynomial.eval z (allPoly n l) = values l (fun i => z (some i)) (z none) := by
  simp only [allPoly,values,map_list_sum,List.map_map,Function.comp_def,one_eval]

private abbrev MonomialKey := Multiset ℕ × ℕ
private def keyOf (t : Term) : MonomialKey := (↑t.shape,t.pow)

private def exponent (n : ℕ) (u : MonomialKey) :=
  power u.2 (pad n u.1.toList)

private lemma one_coeff (t : Term) (u : MonomialKey) (hn : u.1.toList.length ≤ n) :
    (onePoly n t).coeff (exponent n u) =
      ((if keyOf t = u then t.coeff else 0 : ℤ) : ℝ) := by
  rw [onePoly,MvPolynomial.coeff_sum]
  let v := pad n u.1.toList
  have hv : bag v = u.1 := (pad_bag _ hn).trans (Multiset.coe_toList _)
  by_cases he : keyOf t = u
  · rw [ite_eq_left he]
    have hs : (↑t.shape : Multiset ℕ) = u.1 := congrArg Prod.fst he
    have hk : t.pow = u.2 := congrArg Prod.snd he
    have hm : v ∈ words n t.shape := mem_words.mpr (hv.trans hs.symm)
    rw [sum_eq_single_of_mem v hm]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left]
      exact power_same.mpr ⟨rfl,hk⟩
    · intro y _ h
      rw [MvPolynomial.coeff_monomial,ite_eq_right]
      exact fun e => h (power_same.mp e).1
  · rw [ite_eq_right he,Int.cast_zero]
    refine sum_eq_zero fun y hy => ?_
    rw [MvPolynomial.coeff_monomial,ite_eq_right]
    intro h
    obtain ⟨hyv,hk⟩ := power_same.mp h
    apply he
    exact Prod.ext ((mem_words.mp hy).symm.trans ((congrArg bag hyv).trans hv)) hk

private def weight (l : List Term) (u : MonomialKey) : ℤ :=
  (l.map fun t => if keyOf t = u then t.coeff else 0).sum

private lemma all_coeff (l : List Term) (u : MonomialKey) (hn : u.1.toList.length ≤ n) :
    (allPoly n l).coeff (exponent n u) = (weight l u : ℝ) := by
  induction l with
  | nil => simp [allPoly,weight]
  | cons t l ih =>
    simp only [allPoly,weight,List.map_cons,List.sum_cons,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Int.cast_add] at ih ⊢
    rw [ih,one_coeff t u hn]

private lemma weight_eq {l r : List Term}
    (h : ∀ (n : ℕ) (x : V n) (w : ℝ), values l x w = values r x w) (u : MonomialKey) :
    weight l u = weight r u := by
  let n := u.1.toList.length
  have he : allPoly n l = allPoly n r := by
    apply MvPolynomial.funext
    intro z
    rw [all_eval,all_eval]
    apply h
  have hreal := congrArg (fun p : MvPolynomial (Option (Fin n)) ℝ => p.coeff (exponent n u)) he
  rw [all_coeff l u le_rfl,all_coeff r u le_rfl] at hreal
  exact_mod_cast hreal

private def evalZ (l : List Term) (f : List ℕ → ℕ → ℤ) : ℤ :=
  (l.map fun t => t.coeff * f t.shape t.pow).sum

private lemma by_keys (l : List Term) (s : Finset MonomialKey) (hs : ∀ t ∈ l, keyOf t ∈ s)
    (f : List ℕ → ℕ → ℤ)
    (hf : ∀ (a b : List ℕ) (k : ℕ), a.Perm b → f a k = f b k) :
    evalZ l f = ∑ u ∈ s, weight l u * f u.1.toList u.2 := by
  induction l with
  | nil => simp [evalZ,weight]
  | cons t l ih =>
    have ht := hs t (List.mem_cons_self ..)
    have hl (a : Term) (ha : a ∈ l) := hs a (List.mem_cons_of_mem _ ha)
    have hstep (u : MonomialKey) :
        weight (t::l) u * f u.1.toList u.2 =
          (if keyOf t = u then t.coeff * f u.1.toList u.2 else 0) + weight l u * f u.1.toList u.2 := by
      simp only [weight,List.map_cons,List.sum_cons,add_mul,ite_mul,zero_mul]
    change t.coeff * f t.shape t.pow + evalZ l f = _
    simp_rw [hstep]
    rw [sum_add_distrib, sum_ite_eq,ite_eq_left ht,ih hl]
    have hp : t.shape.Perm (keyOf t).1.toList :=
      Multiset.coe_eq_coe.mp (Multiset.coe_toList (keyOf t).1).symm
    rw [hf _ _ _ hp]
    rfl

private theorem transfer (l r : List Term)
    (h : ∀ (n : ℕ) (x : V n) (w : ℝ), values l x w = values r x w)
    (f : List ℕ → ℕ → ℤ)
    (hf : ∀ (a b : List ℕ) (k : ℕ), a.Perm b → f a k = f b k) :
    evalZ l f = evalZ r f := by
  let s := ((l ++ r).map keyOf).toFinset
  have hl : ∀ t ∈ l, keyOf t ∈ s := fun t ht =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,List.mem_append_left _ ht,rfl⟩)
  have hr : ∀ t ∈ r, keyOf t ∈ s := fun t ht =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,List.mem_append_right _ ht,rfl⟩)
  rw [by_keys l s hl f hf,by_keys r s hr f hf]
  exact sum_congr rfl fun u _ => by rw [weight_eq h u]

private lemma evalZ_rows (r : List B2.Row) (f : List ℕ → ℕ → ℤ) :
    evalZ (r.flatMap B2.expand) f = Bgp212Simplex.rowsZ f r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    simp only [evalZ,List.flatMap_cons,List.map_append,List.sum_append,
      Bgp212Simplex.rowsZ,Bgp212Simplex.seriesZ,List.map_cons,List.sum_cons,
      B2.expand,List.map_map,Function.comp_def] at ih ⊢
    rw [ih]

theorem liftAny (P : List BiTerm) (r : List B2.Row)
    (h : ∀ (n : ℕ) (x : V n) (w : ℝ), run P x w 1 = evalRows r x w)
    (f : List ℕ → ℕ → ℤ) (hf : ∀ (a b : List ℕ) (k : ℕ), a.Perm b → f a k = f b k) :
    (P.map (fun t => t.coeff * f t.shape t.p)).sum = Bgp212Simplex.rowsZ f r := by
  have hv (n : ℕ) (x : V n) (w : ℝ) :
      values (P.map B2.ht) x w = values (r.flatMap B2.expand) x w := by
    rw [← run_values,← rows_values,h]
  rw [← evalZ_rows,← transfer _ _ hv f hf]
  simp only [evalZ,List.map_map,B2.ht,Function.comp_def]

theorem liftRows (r : List B2.Row)
    (h : ∀ (n : ℕ) (x : V n) (w : ℝ), evalRows r x w = (evalRows B2.hdata x w)^2)
    (f : List ℕ → ℕ → ℤ) (hf : ∀ (a b : List ℕ) (k : ℕ), a.Perm b → f a k = f b k) :
    (C3.sq.map (fun t => t.coeff * f t.shape t.p)).sum = Bgp212Simplex.rowsZ f r := by
  refine liftAny C3.sq r ?_ f hf
  intro n x w
  rw [h,evalRows_hdata,C3.sq,deltaV,run_square]

end Bgp212.SquareH
end
end

section
noncomputable section
namespace Bgp212.C3
open MeasureTheory Set Bgp212Simplex
open Moments (uZ roomZ roomZ_cast facZ blockZ blockZ_cast atomZ wedgeZ)
variable {n : ℕ}

inductive Side where
  | none | left | right | all
  deriving DecidableEq

def mask (s : FinMask212 n) : Side → FinMask212 n
  | .none => ∅
  | .left => s
  | .right => sᶜ
  | .all => Finset.univ

def rad (n a : ℕ) (R d C : ℤ) (e i j : ℕ) : ℤ :=
  if a < n then
    if a = 0 then
      if 0 ≤ min C (R-d) then atomZ 90 R d (n+j-1) e else 0
    else
      wedgeZ 90 R d 0 (a+i-1) (n-a+j-1) e -
      wedgeZ 90 R d (max 0 C) (a+i-1) (n-a+j-1) e
  else
    let b := max d (R-C)
    if 0 ≤ min 0 (R-b) then atomZ 90 R b (n+i+j-1) e else 0

def orient (n a : ℕ) (u : Side) (R d C : ℤ) (e i j : ℕ) : ℤ :=
  match u with
  | .none => rad n 0 R d C e 0 (i+j)
  | .left => rad n a R d C e i j
  | .right => rad n (n-a) R d C e j i
  | .all => rad n n R d C e (i+j) 0

def fac (k : Fin n → ℕ) : ℤ := ∏ i, ((k i).factorial : ℤ)

lemma fac_split (s : FinMask212 n) (k : Fin n → ℕ) :
    fac k = facZ s k * facZ sᶜ k := (Finset.prod_mul_prod_compl s _).symm

lemma radial_block (u : FinMask212 n) (hu : u.card < n) (R d C : ℤ) (e : ℕ) (k : Fin n → ℕ) :
    fac k * rad n u.card R d C e (∑ i ∈ u, k i) (∑ i ∈ uᶜ, k i) =
      blockZ 90 u k R d C e := by
  rw [rad,ite_eq_left hu,blockZ]
  by_cases hz : u.card = 0
  · have he := Finset.card_eq_zero.mp hz
    subst u
    simp only [Finset.card_empty,zero_add,Finset.compl_empty,Moments.deg,Finset.card_univ,
      Fintype.card_fin,ite_true]
    split <;> simp [facZ,fac]
  · rw [ite_eq_right hz,ite_eq_right hz,fac_split u]
    simp only [Moments.deg,Finset.card_compl,Fintype.card_fin,mul_assoc]

lemma radial_full (hn : 0 < n) (R d C : ℤ) (e : ℕ) (k : Fin n → ℕ) :
    fac k * rad n n R d C e (∑ i, k i) 0 =
      blockZ 90 ∅ k R (max d (R-C)) 0 e := by
  rw [← radial_block ∅ (by simpa)]
  simp [rad,hn]

def raw (s t : FinMask212 n) (k : Fin n → ℕ) (e : ℕ) (x : V n) : ℝ :=
  mon k x * vSlack s t x ^ e
lemma raw_cont (s t : FinMask212 n) (k : Fin n → ℕ) (e : ℕ) : Continuous (raw s t k e) :=
  (mon_cont k).mul ((show Continuous (vSlack s t) from continuous_const.sub total_cont).pow _)

lemma unshifted_block_eval (s t u : FinMask212 n) (hu : u.card < n) (d C : ℤ)
    (k : Fin n → ℕ) (e : ℕ) (h : n + (∑ i, k i) + e ≤ 90) :
    (blockZ 90 u k (roomZ s t) d C e : ℝ) =
      f90 * ∫ x in zone s t u d C, raw s t k e x := by
  have hk : k ∈ powers k := by simp [powers]
  rw [blockZ_cast u hu hk _ _ _ h,roomZ_cast]
  exact congrArg (f90 * ·)
    (show (∫ x in zone s t u d C, raw s t k e x) =
      Moments.cellCoeff u k (roomU s t) d C e by
      have hc : IntegrableOn (raw s t k e) (zone s t u d C) := (raw_cont s t k e).continuousOn.integrableOn_compact (compact_zone s t u d C)
      have hh : Continuous (Function.uncurry (fun a b : ℝ => (roomU s t - a - b)^e)) := by
        unfold Function.uncurry; fun_prop
      have he (x : V n) : roomU s t - mass u x - (total x - mass u x) = vSlack s t x := by
        unfold vSlack; ring
      have h' : IntegrableOn (fun x => mon k x * (roomU s t - mass u x -
          (total x - mass u x))^e) (zone s t u d C) := by simp_rw [he]; exact hc
      have hw := lower_cell u C (roomU s t - d) k _ hh.measurable h'
      simp only [he,Moments.block_triangle u hu] at hw
      exact hw).symm

theorem radial_eval (hn : 0 < n) (s t u : FinMask212 n) (d C : ℤ)
    (k : Fin n → ℕ) (e : ℕ) (h : n + (∑ i, k i) + e ≤ 90) :
    ((fac k * rad n u.card (roomZ s t) d C e (∑ i ∈ u, k i) (∑ i ∈ uᶜ, k i) : ℤ) : ℝ) =
      f90 * ∫ x in zone s t u d C, raw s t k e x := by
  by_cases hu : u.card < n
  · rw [radial_block _ hu,unshifted_block_eval _ _ _ hu _ _ _ _ h]
  have hh : u = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin]
    have hc : u.card ≤ n := by simpa using Finset.card_le_univ u
    omega
  subst u
  simp only [Finset.card_univ,Fintype.card_fin,Finset.compl_univ,Finset.sum_empty]
  rw [radial_full hn,unshifted_block_eval _ _ _ (by simpa) _ _ _ _ h]
  unfold zone
  rw [whole_cell,Int.cast_max,Int.cast_sub,roomZ_cast,Int.cast_zero]

lemma orient_eval (hn : 0 < n) (s t : FinMask212 n) (u : Side) (d C : ℤ)
    (k : Fin n → ℕ) (e : ℕ) (h : n + (∑ i, k i) + e ≤ 90) :
    ((fac k * orient n s.card u (roomZ s t) d C e (∑ i ∈ s, k i) (∑ i ∈ sᶜ, k i) : ℤ) : ℝ) =
      f90 * ∫ x in zone s t (mask s u) d C, raw s t k e x := by
  rw [← radial_eval hn _ _ _ _ _ _ _ h]
  cases u <;> simp [mask,orient,Finset.sum_add_sum_compl,Finset.card_compl]

end Bgp212.C3
end
end

section
noncomputable section
namespace Bgp212.C3
open Bgp212Simplex
open Moments (uZ)
variable {n : ℕ}

lemma step_succ (g : ℤ) (r i : ℕ) :
    stepWeight g (r+1) i = g * stepWeight g r i + (i:ℤ) * stepWeight g r (i-1) := by
  cases i with
  | zero => simp [stepWeight,pow_succ,mul_comm]
  | succ i =>
    unfold stepWeight
    rw [Nat.choose_succ_succ,Nat.succ_sub_succ_eq_sub,Nat.add_sub_cancel,Nat.factorial_succ i]
    push_cast
    by_cases h : i < r
    · rw [show r-i = r-(i+1)+1 by omega,pow_succ]
      ring
    · rw [Nat.choose_eq_zero_of_lt (show r < i+1 by omega), Nat.cast_zero]
      ring

def bump (i : Fin n) : Fin n → ℕ := Pi.single i 1

@[simp] lemma bump_self (i : Fin n) : bump i i = 1 := by simp [bump]
lemma bump_other (i j : Fin n) (h : j ≠ i) : bump i j = 0 := by simp [bump,h]

def weightAt (g : Fin n → ℤ) (p k : Fin n → ℕ) : ℤ :=
  ∏ i, stepWeight (g i) (p i) (k i)

lemma weightAt_add (g : Fin n → ℤ) (p k : Fin n → ℕ) (i : Fin n) :
    weightAt g (p+bump i) k =
      g i * weightAt g p k + (k i:ℤ)*weightAt g p (k-bump i) := by
  let left := fun j : Fin n => stepWeight (g j) (p j) (k j)
  have hl : (∏ j ∈ Finset.univ.erase i, stepWeight (g j) ((p+bump i) j) (k j)) =
      ∏ j ∈ Finset.univ.erase i, left j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [bump_other i j (Finset.mem_erase.mp hj).1,left]
  have hr : (∏ j ∈ Finset.univ.erase i, stepWeight (g j) (p j) ((k-bump i) j)) =
      ∏ j ∈ Finset.univ.erase i, left j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [bump_other i j (Finset.mem_erase.mp hj).1,left]
  unfold weightAt
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),hl,
    ← Finset.prod_erase_mul _ left (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => stepWeight (g j) (p j) ((k - bump i) j)) (Finset.mem_univ i),hr]
  simp only [Pi.add_apply,Pi.sub_apply,bump_self,step_succ,left]
  ring

lemma mem_powers {p k : Fin n → ℕ} :
    k ∈ powers p ↔ ∀ i, k i ≤ p i := by simp [powers]

lemma bump_subset (p : Fin n → ℕ) (i : Fin n) : powers p ⊆ powers (p+bump i) := by
  intro k hk
  exact mem_powers.mpr fun j => (mem_powers.mp hk j).trans (Nat.le_add_right _ _)

lemma bump_drop (p k : Fin n → ℕ) (i : Fin n) (hk : k ∈ powers (p+bump i)) :
    k-bump i ∈ powers p := by
  exact mem_powers.mpr fun j => Nat.sub_le_iff_le_add.mpr (mem_powers.mp hk j)

lemma bump_total (p k : Fin n → ℕ) (i : Fin n) (_hk : k ∈ powers (p+bump i))
    (hi : 0 < k i) : k - bump i + bump i = k := by
  ext j
  by_cases h : j = i
  · subst j; simp only [Pi.add_apply, Pi.sub_apply,bump_self]; omega
  · simp [bump_other i j h]

lemma extra_zero (g : Fin n → ℤ) (p k : Fin n → ℕ) (hk : k ∉ powers p) :
    weightAt g p k = 0 := by
  rw [mem_powers] at hk
  push Not at hk
  obtain ⟨i,hi⟩ := hk
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    simp [stepWeight,Nat.choose_eq_zero_of_lt hi])

lemma weighted_bump (g : Fin n → ℤ) (p : Fin n → ℕ) (i : Fin n)
    (G : (Fin n → ℕ) → ℤ) :
    (∑ k ∈ powers (p+bump i), weightAt g (p+bump i) k * G k) =
      g i * (∑ k ∈ powers p, weightAt g p k * G k) +
      ∑ k ∈ powers p, weightAt g p k * (((k i:ℤ)+1) * G (k+bump i)) := by
  simp only [weightAt_add,add_mul,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    symm
    simp only [mul_assoc]
    exact Finset.sum_subset (bump_subset p i) (fun k _ hk => by simp [extra_zero g p k hk])
  · let P := powers (p+bump i)
    have ho (k : Fin n → ℕ) (hk : k ∈ P) (hi : ¬0 < k i) :
        (k i:ℤ)*weightAt g p (k-bump i)*G k = 0 := by
      rw [show k i = 0 by omega]; simp
    rw [← Finset.sum_filter_of_ne (p:=fun k : Fin n → ℕ => 0 < k i)
      (fun k hk h => by_contra fun hh => h (ho k hk hh))]
    symm
    refine Finset.sum_nbij' (fun k => k+bump i) (fun k => k-bump i) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      apply Finset.mem_filter.mpr
      exact ⟨mem_powers.mpr (fun j => Nat.add_le_add_right (mem_powers.mp hk j) _),by simp⟩
    · intro k hk
      exact bump_drop p k i (Finset.mem_filter.mp hk).1
    · intro k _
      ext j; simp
    · intro k hk
      exact bump_total p k i (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2
    · intro k _
      have he : k+bump i-bump i = k := by ext j; simp
      rw [he]
      simp only [Pi.add_apply,bump_self,Nat.cast_add,Nat.cast_one]
      ring

end Bgp212.C3
end
end

section
noncomputable section
namespace Bgp212.A3
open C3 MonoSym
variable {n : ℕ}

abbrev Weight := ℕ → ℕ → ℤ
def outer (s t : FinMask212 n) (a : List ℕ) (F : Weight) : ℤ :=
  ∑ p ∈ words n a, shiftMoment s t p F

lemma word_split (a : List ℕ) (g : (Fin (n+1) → ℕ) → ℤ) :
    (∑ p ∈ words (n+1) a, g p) =
    ∑ r ∈ choices a, ∑ q ∈ words n (dropExp a r), g (extWord q r) := by
  have hm (p : Fin (n+1) → ℕ) (hp : p ∈ words (n+1) a) :
      p (Fin.last n) ∈ choices a := last_choice hp
  rw [← Finset.sum_fiberwise_of_maps_to (g:=fun p => p (Fin.last n)) hm]
  refine Finset.sum_congr rfl ?_
  intro r hr
  symm
  refine Finset.sum_nbij' (fun v => extWord v r) initWord
    (fun v hv => Finset.mem_filter.mpr ⟨(ex_word a r v).mpr ⟨hr,hv⟩,last_ext v r⟩) ?_
    (fun v _ => init_ext v r) ?_ (fun v _ => rfl)
  · intro v hv
    obtain ⟨hv,he⟩ := Finset.mem_filter.mp hv
    apply ((ex_word a r _).mp ?_).2
    rw [← he, ext_init]; exact hv
  · intro v hv
    rw [← (Finset.mem_filter.mp hv).2,ext_init]

theorem outer_step (s t : FinMask212 (n+1)) (a : List ℕ) (F : Weight) :
    outer s t a F =
      ∑ r ∈ choices a, outer (initMask s) (initMask t) (dropExp a r) (stepKernel s t r F) := by
  rw [outer,word_split]
  simp only [shiftMoment_step,outer]

theorem outer_distinct (s t : FinMask212 (n+1)) (a : List ℕ) (F : Weight) :
    outer s t a F = outer (initMask s) (initMask t) a F +
      ∑ e ∈ a.toFinset, outer (initMask s) (initMask t) (a.erase e) (stepKernel s t (e+1) F) := by
  rw [outer_step,choices,Finset.sum_insert (by simp),
    Finset.sum_image Nat.succ_injective.injOn,dropExp,stepKernel_zero]
  rfl

lemma outer_linear {ι : Type} (s t : FinMask212 n) (a : List ℕ) (S : Finset ι)
    (c : ι → ℤ) (G : ι → Weight) :
    outer s t a (fun i j => ∑ k ∈ S, c k * G k i j) =
      ∑ k ∈ S, c k * outer s t a (G k) := by
  simp only [outer,shiftMoment,Finset.mul_sum]
  rw [Finset.sum_comm (s:=S)]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rw [Finset.sum_comm (s:=S)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _


end Bgp212.A3
end
end

section
noncomputable section
namespace Bgp212.C3
open Bgp212Simplex
open Moments (uZ roomZ blockZ triangleSumZ shiftZ)
variable {n : ℕ}

lemma weightAt_fac (g : Fin n → ℤ) (p k : Fin n → ℕ) :
    weightAt g p k = shiftZ p g k * fac k := by
  simp only [weightAt,stepWeight,Finset.prod_mul_distrib,shiftZ,fac]

lemma orient_rad (s : FinMask212 n) (u : Side) (R d C : ℤ) (e : ℕ) (k : Fin n → ℕ) :
    orient n s.card u R d C e (∑ i ∈ s, k i) (∑ i ∈ sᶜ, k i) =
      rad n (mask s u).card R d C e (∑ i ∈ mask s u, k i) (∑ i ∈ (mask s u)ᶜ, k i) := by
  cases u <;> simp [mask,orient,Finset.card_compl,Finset.sum_add_sum_compl]

theorem triZ_shift (hn : 0 < n) (s t : FinMask212 n) (u : Side) (d C : ℤ) (p : Fin n → ℕ) (e : ℕ) :
    triZ s t (mask s u) d C p e =
      shiftMoment s t p (orient n s.card u (roomZ s t) d C e) := by
  change _ = ∑ k ∈ powers p, weightAt (uZ s t) p k *
    orient n s.card u (roomZ s t) d C e (∑ i ∈ s, k i) (∑ i ∈ sᶜ, k i)
  simp_rw [orient_rad,weightAt_fac,mul_assoc]
  set v := mask s u
  rw [triZ]
  split
  next h => simp_rw [radial_block _ h]; rfl
  next h =>
    have hv : v = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Fintype.card_fin]
      have hc : v.card ≤ n := by simpa using Finset.card_le_univ v
      omega
    simp only [hv,Finset.card_univ,Fintype.card_fin,Finset.compl_univ,Finset.sum_empty,
      radial_full hn,triangleSumZ]

def incA (a : ℕ) (F : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := ((a+i:ℕ):ℤ) * F (i+1) j
def incB (b : ℕ) (F : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := ((b+j:ℕ):ℤ) * F i (j+1)

def increment (n a : ℕ) (m : Side) (F : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  match m with
  | .none => 0
  | .left => incA a F i j
  | .right => incB (n-a) F i j
  | .all => incA a F i j + incB (n-a) F i j

def profile (s : FinMask212 n) (F : ℕ → ℕ → ℤ) (k : Fin n → ℕ) : ℤ :=
  F (∑ i ∈ s, k i) (∑ i ∈ sᶜ, k i)

lemma sum_bump (s : FinMask212 n) (k : Fin n → ℕ) (i : Fin n) :
    (∑ j ∈ s, (k+bump i) j) = (∑ j ∈ s, k j) + if i ∈ s then 1 else 0 := by
  simp only [Pi.add_apply,Finset.sum_add_distrib,bump,Pi.single_apply,Finset.sum_ite_eq']

lemma factor_sum (s : FinMask212 n) (k : Fin n → ℕ) (z : ℤ) :
    (∑ i ∈ s, ((k i:ℤ)+1)*z) = ((s.card+(∑ i ∈ s, k i):ℕ):ℤ) * z := by
  rw [← Finset.sum_mul, Finset.sum_add_distrib]
  simp [add_comm]

lemma profile_sum (s : FinMask212 n) (m : Side) (F : ℕ → ℕ → ℤ) (k : Fin n → ℕ) :
    (∑ i ∈ mask s m, ((k i:ℤ)+1) * profile s F (k+bump i)) =
    profile s (increment n s.card m F) k := by
  have ha : (∑ i ∈ s, ((k i:ℤ)+1) * profile s F (k+bump i)) =
      profile s (incA s.card F) k := by
    unfold profile incA
    rw [← factor_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [sum_bump,sum_bump]; simp [hi])
  have hb : (∑ i ∈ sᶜ, ((k i:ℤ)+1) * profile s F (k+bump i)) =
      profile s (incB (n-s.card) F) k := by
    unfold profile incB
    rw [← show sᶜ.card = n - s.card by simp [Finset.card_compl],← factor_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [sum_bump,sum_bump]; simp [Finset.mem_compl.mp hi])
  cases m with
  | none => simp [profile,mask,increment]
  | left => exact ha
  | right => exact hb
  | all =>
    rw [mask,← Finset.sum_add_sum_compl s,ha,hb]
    rfl

lemma shift_sum (s t : FinMask212 n) (m : Side) (p : Fin n → ℕ) (F : ℕ → ℕ → ℤ) :
    (∑ i ∈ mask s m, shiftMoment s t (p+bump i) F) =
    (∑ i ∈ mask s m, uZ s t i) * shiftMoment s t p F +
      shiftMoment s t p (increment n s.card m F) := by
  change (∑ i ∈ mask s m, ∑ k ∈ powers (p+bump i),
    weightAt (uZ s t) (p+bump i) k * profile s F k) = _
  simp_rw [weighted_bump]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_comm (s := mask s m) (t := powers p)]
  simp_rw [← Finset.mul_sum,profile_sum]
  rfl

def affineKernel (n a : ℕ) (u : Side) (R d C : ℤ) (m : Side) (Z : ℤ)
    (e i j : ℕ) : ℤ :=
  let F := orient n a u R d C e
  Z * F i j - increment n a m F i j

theorem linZ_shift (hn : 0 < n) (s t : FinMask212 n) (u : Side) (d C : ℤ) (m : Side)
    (Z : ℤ) (p : Fin n → ℕ) (e : ℕ) :
    linZ s t (mask s u) d C (mask s m) Z p e =
      shiftMoment s t p (affineKernel n s.card u (roomZ s t) d C m Z e) := by
  simp only [linZ,triZ_shift hn,← show ∀ i : Fin n, bump i = Pi.single i 1 from fun _ => rfl]
  rw [shift_sum]
  simp only [shiftMoment,affineKernel,mul_sub,Finset.sum_sub_distrib]
  have h (w y : ℤ) : w * (Z*y) = Z * (w*y) := mul_left_comm _ _ _
  simp_rw [h,← Finset.mul_sum]
  ring

end Bgp212.C3
end
end

section
noncomputable section
namespace Bgp212.A3
open C3 MonoSym Bgp212Simplex
variable {n : ℕ}

lemma no_shift (p : Fin n → ℕ) (F : Weight) :
    shiftMoment ∅ ∅ p F = (B2.Wt.wt p : ℤ) * F 0 (∑ i, p i) := by
  rw [shiftMoment,Finset.sum_eq_single_of_mem p (by simp [powers])]
  · simp [Moments.uZ, stepWeight,B2.Wt.wt]
  · intro k hk hne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have hlo : k i < p i + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hk i)
    have hpos : p i - k i ≠ 0 := by omega
    apply mul_eq_zero_of_left
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Moments.uZ,stepWeight,zero_pow hpos]

theorem outer_base (m : ℕ) (a : List ℕ) (F : Weight) :
    outer (n:=m) ∅ ∅ a F = ((nmon a m * B2.shapeFac a : ℕ) : ℤ) * F 0 (deg a) := by
  have he (p : Fin m → ℕ) (hp : p ∈ words m a) :
      shiftMoment ∅ ∅ p F = (B2.shapeFac a : ℤ) * F 0 (deg a) := by
    rw [no_shift,B2.Wt.wt_shape (mem_words.mp hp),deg_word (mem_words.mp hp)]
  rw [outer,Finset.sum_congr rfl he,Finset.sum_const,words_card,nsmul_eq_mul,Nat.cast_mul,mul_assoc]


end Bgp212.A3
end
end

section
noncomputable section
namespace Bgp212.A3
open C3 MonoSym Bgp212Simplex
variable {n : ℕ}

def pull (σ : Equiv.Perm (Fin n)) (s : FinMask212 n) := s.map σ.symm.toEmbedding
@[simp] lemma mem_pull (σ : Equiv.Perm (Fin n)) (s : FinMask212 n) (i : Fin n) :
    i ∈ pull σ s ↔ σ i ∈ s := by
  simp [pull]
lemma pull_comp (σ : Equiv.Perm (Fin n)) (s : FinMask212 n) :
    (pull σ s)ᶜ = pull σ sᶜ := by ext; simp
lemma pull_sum (σ : Equiv.Perm (Fin n)) (s : FinMask212 n) (q : Fin n → ℕ) :
    (∑ i ∈ pull σ s, (q ∘ σ) i) = ∑ i ∈ s, q i := by
  rw [pull,Finset.sum_map]
  simp

lemma shiftMoment_perm (σ : Equiv.Perm (Fin n)) (s t : FinMask212 n) (p : Fin n → ℕ) (F : ℕ → ℕ → ℤ) :
    shiftMoment (pull σ s) (pull σ t) (p ∘ σ) F = shiftMoment s t p F := by
  symm
  unfold shiftMoment
  refine Finset.sum_nbij' (fun q => q ∘ σ) (fun q => q ∘ σ.symm) ?_ ?_
    (fun q _ => by ext; simp) (fun q _ => by ext; simp) ?_
  · intro q hq
    exact Fintype.mem_piFinset.mpr fun i => (Fintype.mem_piFinset.mp hq) (σ i)
  · intro q hq
    refine Fintype.mem_piFinset.mpr fun i => ?_
    simpa using (Fintype.mem_piFinset.mp hq) (σ.symm i)
  · intro q _
    have hu (i : Fin n) : Moments.uZ (pull σ s) (pull σ t) i = Moments.uZ s t (σ i) := by
      simp [Moments.uZ]
    rw [pull_sum, pull_comp, pull_sum]
    simp only [hu,Function.comp_apply]
    rw [Equiv.prod_comp σ (fun j => stepWeight (Moments.uZ s t j) (p j) (q j))]

lemma init_card (s : FinMask212 (n+1)) :
    s.card = (initMask s).card + if Fin.last n ∈ s then 1 else 0 := by
  have h := sum_extWord s (fun _ => 1) 1
  have he : extWord (fun _ : Fin n => 1) 1 = fun _ => 1 := by
    ext i; cases i using Fin.lastCases <;> simp [extWord]
  rw [he] at h
  simpa using h

lemma pull_card (σ : Equiv.Perm (Fin n)) (s : FinMask212 n) : (pull σ s).card = s.card :=
  Finset.card_map _

lemma init_disj {s t : FinMask212 (n+1)} (h : Disjoint s t) : Disjoint (initMask s) (initMask t) :=
  Finset.disjoint_left.mpr fun _ hi hj =>
    Finset.disjoint_left.mp h ((mem_initMask ..).mp hi) ((mem_initMask ..).mp hj)

lemma pull_disj (σ : Equiv.Perm (Fin n)) {s t : FinMask212 n} (h : Disjoint s t) :
    Disjoint (pull σ s) (pull σ t) := Finset.disjoint_left.mpr fun _ hi hj =>
    Finset.disjoint_left.mp h ((mem_pull ..).mp hi) ((mem_pull ..).mp hj)

lemma outer_perm (σ : Equiv.Perm (Fin n)) (s t : FinMask212 n) (a : List ℕ) (F : Weight) :
    outer (pull σ s) (pull σ t) a F = outer s t a F := by
  symm
  refine Finset.sum_nbij' (fun p => p ∘ σ) (fun p => p ∘ σ.symm) ?_ ?_
    (fun p _ => by ext; simp) (fun p _ => by ext; simp)
    (fun p _ => (shiftMoment_perm σ s t p F).symm)
  · intro p hp; rw [mem_words,bag_comp,mem_words.mp hp]
  · intro p hp; rw [mem_words,bag_comp,mem_words.mp hp]

theorem outer_mark {s t : FinMask212 (n+1)} (hst : Disjoint s t)
    (h : 0 < s.card ∨ 0 < t.card) :
    ∃ s' t' : FinMask212 (n+1), Disjoint s' t' ∧ s'.card = s.card ∧ t'.card = t.card ∧
      (Fin.last n ∈ s' ∪ t') ∧ (Fin.last n ∈ s' ↔ 0 < s.card) ∧
      ∀ a F, outer s t a F = outer s' t' a F := by
  have hex : ∃ i : Fin (n+1), i ∈ s ∪ t ∧ (i ∈ s ↔ 0 < s.card) := by
    by_cases hs : 0 < s.card
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp hs
      exact ⟨i,Finset.mem_union_left _ hi,iff_of_true hi hs⟩
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp (h.resolve_left hs)
      exact ⟨i,Finset.mem_union_right _ hi,iff_of_false
        (fun hh => Finset.disjoint_left.mp hst hh hi) hs⟩
  obtain ⟨i,hi,he⟩ := hex
  let σ := Equiv.swap i (Fin.last n)
  refine ⟨pull σ s,pull σ t,pull_disj σ hst,pull_card σ s,pull_card σ t,?_,?_,
    fun a F => (outer_perm σ s t a F).symm⟩
  · simpa [σ] using hi
  · simpa [σ] using he


end Bgp212.A3
end
end

section
noncomputable section
namespace Bgp212.A3
open C3 MonoSym

abbrev State := List ℕ → ℕ → ℕ → ℤ

def step (left : Bool) (g : State) (a : List ℕ) (u v : ℕ) : ℤ :=
  g a u v + ∑ e ∈ a.toFinset,
    ∑ i ∈ Finset.range (e+2), stepWeight 82 (e+1) i *
      (if left then g (a.erase e) (u+i) v else g (a.erase e) u (v+i))

def idle (m : ℕ) (F : Weight) : State :=
  fun a u v => ((nmon a m * B2.shapeFac a : ℕ) : ℤ) * F u (v + deg a)

def repeatStep (left : Bool) : ℕ → State → State
  | 0,g => g
  | r+1,g => step left (repeatStep left r g)

def eval (s t m : ℕ) (a : List ℕ) (F : Weight) (u v : ℕ) : ℤ :=
  repeatStep true s (repeatStep false t (idle m F)) a u v

@[simp] theorem eval_zero (m : ℕ) (a : List ℕ) (F : Weight) (u v : ℕ) :
    eval 0 0 m a F u v = ((nmon a m * B2.shapeFac a : ℕ) : ℤ) * F u (v + deg a) := rfl

theorem eval_succ_left (s t m : ℕ) (a : List ℕ) (F : Weight) (u v : ℕ) :
    eval (s+1) t m a F u v =
      eval s t m a F u v + ∑ e ∈ a.toFinset, ∑ i ∈ Finset.range (e+2),
        stepWeight 82 (e+1) i * eval s t m (a.erase e) F (u+i) v := rfl

theorem eval_succ_right (t m : ℕ) (a : List ℕ) (F : Weight) (u v : ℕ) :
    eval 0 (t+1) m a F u v =
      eval 0 t m a F u v + ∑ e ∈ a.toFinset, ∑ i ∈ Finset.range (e+2),
        stepWeight 82 (e+1) i * eval 0 t m (a.erase e) F u (v+i) := rfl

end Bgp212.A3
end
end

section
namespace Bgp212.B2
noncomputable section
open MonoSym
open Moments (HZ roomZ)

def wordPrice (s t : FinMask212 44) (v : Fin 44 → ℕ) (k : ℕ) : ℤ :=
  let R := fun u d C m Z => C3.linZ s t u d C m Z v k
  let B := C3.boundB s t
  let all := R ∅ 80 0 ∅ 5000
  if s.card < 8 then
    all - R s 80 (HZ s.card) ∅ 5000 + ((s.card:ℤ)+1) *
    (R s 82 (HZ s.card) Finset.univ (roomZ s t - 82) -
     R s 82 (HZ (s.card+1)) s (HZ (s.card+1)) +
     R sᶜ 82 B sᶜ B - R ∅ 82 0 sᶜ B)
  else all

def shapePrice (s t : FinMask212 44) (c : List ℕ) (k : ℕ) : ℤ :=
  ∑ p ∈ words 44 c, wordPrice s t p k

def joinPrice (g : List ℕ → ℕ → ℤ) : Rule :=
  fun a b k => ∑ c ∈ mmulSupport a b, (mmulCoeff a b c:ℤ)*g c k

lemma rule_shape (s t : FinMask212 44) : lowerRule s t = joinPrice (shapePrice s t) := by
  funext a b k
  unfold lowerRule joinPrice rule shapePrice wordPrice merged localDensity
  by_cases hs : s.card < 8
  · have hm (x y : ℤ) : x * (((s.card:ℤ)+1)*y) = ((s.card:ℤ)+1) * (x*y) :=
      mul_left_comm _ _ _
    simp only [hs,ite_true,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,mul_add,mul_sub,hm]
  · simp only [hs,ite_false]

def supportOf (l : List Row) : Finset (List ℕ) :=
  l.toFinset.biUnion (fun a => l.toFinset.biUnion (fun b => mmulSupport a.1 b.1))
def hSupport := supportOf hdata
lemma support_inc {l : List Row} {a b : Row} (ha : a ∈ l) (hb : b ∈ l) :
    mmulSupport a.1 b.1 ⊆ supportOf l := by
  intro c h
  simp only [supportOf,Finset.mem_biUnion,List.mem_toFinset]
  exact ⟨a,ha,b,hb,h⟩

def mix (a b : Row) (c : List ℕ) : ℤ :=
  if c ∈ mmulSupport a.1 b.1 then (mmulCoeff a.1 b.1 c : ℤ) else 0

def hCoeff (c : List ℕ) (e : ℕ) : ℤ :=
  (hdata.map fun a => (hdata.map fun b =>
    atDigit e (conv a.2 b.2) * mix a b c).sum).sum

lemma list_finset {α β : Type} (l : List α) (s : Finset β) (f : α → β → ℤ) :
    (l.map (fun x => ∑ y ∈ s, f x y)).sum = ∑ y ∈ s, (l.map (fun x => f x y)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih,Finset.sum_add_distrib]

lemma join_support (g : List ℕ → ℕ → ℤ) {a b : Row} (ha : a ∈ hdata) (hb : b ∈ hdata) (e : ℕ) :
    joinPrice g a.1 b.1 e = ∑ c ∈ hSupport, mix a b c * g c e := by
  let S := mmulSupport a.1 b.1
  have hs : S ⊆ hSupport := support_inc ha hb
  rw [← Finset.sum_subset hs (f:=fun c => mix a b c * g c e)
    (fun c _ h => by simp [mix,show c ∉ mmulSupport a.1 b.1 from h])]
  exact Finset.sum_congr rfl (fun c hc => by rw [mix,ite_eq_left (show c ∈ mmulSupport a.1 b.1 from hc)])

lemma cross_table (g : List ℕ → ℕ → ℤ) {a b : Row} (ha : a ∈ hdata) (hb : b ∈ hdata) :
    cross (joinPrice g) a b = ∑ c ∈ hSupport, ∑ e ∈ Finset.range 45,
      atDigit e (conv a.2 b.2) * mix a b c * g c e := by
  simp only [cross,atDigit,conv,sum_pairs,List.map_map,Function.comp_def,
    ← List.sum_map_mul_right,← list_finset]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro x hx
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro y hy
  have he : x.1+y.1 ∈ Finset.range 45 := by
    have := (h_valid a ha).2.2 x hx
    have := (h_valid b hb).2.2 y hy
    rw [Finset.mem_range]; omega
  rw [join_support g ha hb,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single_of_mem _ he (fun j _ h => by simp [Ne.symm h]),ite_eq_left rfl]
  ring

theorem shape_sum (g : List ℕ → ℕ → ℤ) :
    act (joinPrice g) = ∑ c ∈ hSupport, ∑ e ∈ Finset.range 45, hCoeff c e * g c e := by
  simp only [act,hCoeff,← List.sum_map_mul_right,← list_finset]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro a ha
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro b hb
  exact cross_table g ha hb

theorem lower_via_table (s t : FinMask212 44) (hst : Disjoint s t) :
    lowerCellZ s t = ∑ c ∈ hSupport, ∑ e ∈ Finset.range 45, hCoeff c e * shapePrice s t c e := by
  rw [lower_as_act _ _ hst,rule_shape,shape_sum]


end
end Bgp212.B2
end

section
noncomputable section
namespace Bgp212.A3
open C3 MonoSym
variable {n : ℕ}

def shifted (s t : FinMask212 n) (F : Weight) : State :=
  fun a u v => outer s t a (fun i j => F (u+i) (v+j))

lemma shifted_empty (m : ℕ) (F : Weight) : shifted (n:=m) ∅ ∅ F = idle m F := by
  funext a u v
  simp only [shifted,outer_base,Nat.add_zero,idle]

lemma shifted_left {s t : FinMask212 (n+1)} (h : Fin.last n ∈ s) (F : Weight) :
    shifted s t F = step true (shifted (initMask s) (initMask t) F) := by
  funext a u v
  rw [shifted,outer_distinct,step]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl ?_)
  intro e _
  let G : ℕ → Weight := fun i r q => F (u+i+r) (v+q)
  have he : stepKernel s t (e+1) (fun i j => F (u+i) (v+j)) =
      fun r q => ∑ i ∈ Finset.range (e+2), stepWeight 82 (e+1) i * G i r q := by
    funext r q
    simp only [stepKernel,Moments.uZ,Finset.mem_union,h,true_or,ite_true,G]
    simp [Nat.add_assoc,Nat.add_comm r]
  rw [he,outer_linear]
  rfl

lemma shifted_right {s t : FinMask212 (n+1)} (h : Fin.last n ∉ s) (ht : Fin.last n ∈ t) (F : Weight) :
    shifted s t F = step false (shifted (initMask s) (initMask t) F) := by
  funext a u v
  rw [shifted,outer_distinct,step]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl ?_)
  intro e _
  let G : ℕ → Weight := fun i r q => F (u+r) (v+i+q)
  have he : stepKernel s t (e+1) (fun i j => F (u+i) (v+j)) =
      fun r q => ∑ i ∈ Finset.range (e+2), stepWeight 82 (e+1) i * G i r q := by
    funext r q
    simp only [stepKernel,Moments.uZ,Finset.mem_union,h,ht,false_or,ite_true,ite_false,G]
    simp [Nat.add_assoc,Nat.add_comm q]
  rw [he,outer_linear]
  rfl

lemma shifted_rec (s t : FinMask212 n) (F : Weight) (hst : Disjoint s t) :
    shifted s t F =
      repeatStep true s.card (repeatStep false t.card (idle (n-s.card-t.card) F)) := by
  induction n with
  | zero =>
    have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i
    have ht : t = ∅ := Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i
    subst s t
    exact shifted_empty 0 F
  | succ n ih =>
    by_cases h : 0 < s.card ∨ 0 < t.card
    · obtain ⟨s',t',hst',hs',ht',hm,hleft,ho⟩ := outer_mark hst h
      have hshift : shifted s t F = shifted s' t' F := by
        funext a u v
        exact ho a _
      have hz := init_card s'
      have hw := init_card t'
      rw [hshift]
      by_cases hs : 0 < s.card
      · have hil := hleft.mpr hs
        have hir : Fin.last n ∉ t' := Finset.disjoint_left.mp hst' hil
        rw [ite_eq_left hil] at hz
        rw [ite_eq_right hir] at hw
        have l : s.card = (initMask s').card+1 := by omega
        have r : t.card = (initMask t').card := by omega
        rw [shifted_left hil,ih _ _ (init_disj hst'),l,r,
          Nat.succ_sub_succ_eq_sub,repeatStep]
      · have hil := mt hleft.mp hs
        have hir : Fin.last n ∈ t' := (Finset.mem_union.mp hm).resolve_left hil
        rw [ite_eq_right hil] at hz
        rw [ite_eq_left hir] at hw
        have l : s.card = 0 := by omega
        have l' : (initMask s').card = 0 := by omega
        have r : t.card = (initMask t').card + 1 := by omega
        rw [shifted_right hil hir,ih _ _ (init_disj hst'),l,l',r,
          Nat.sub_zero,Nat.sub_zero,Nat.succ_sub_succ_eq_sub,repeatStep,repeatStep,repeatStep]
    · have hs : s = ∅ := Finset.card_eq_zero.mp (by omega)
      have ht : t = ∅ := Finset.card_eq_zero.mp (by omega)
      subst s t
      exact shifted_empty (n+1) F

theorem outer_eq_eval (s t : FinMask212 n) (a : List ℕ) (F : Weight) (hst : Disjoint s t) :
    outer s t a F = eval s.card t.card (n-s.card-t.card) a F 0 0 := by
  have h := congrFun (congrFun (congrFun (shifted_rec s t F hst) a) 0) 0
  simpa only [shifted,Nat.zero_add,eval] using h

theorem head_tail_eval (s t : ℕ) (h : s+t ≤ n) (a : List ℕ) (F : Weight) :
    (∑ p ∈ words n a, shiftMoment (head n s) (tail n s t) p F) =
      eval s t (n-s-t) a F 0 0 := by
  change outer (head n s) (tail n s t) a F = _
  rw [outer_eq_eval _ _ _ _ (head_disj n s t),head_card (show s ≤ n by omega),tail_card h]



end Bgp212.A3
end
end

section
namespace Bgp212.B2
noncomputable section
open MonoSym

lemma list_zero {α : Type} (l : List α) (f : α → ℤ) (h : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  rw [List.map_congr_left h,List.sum_map_zero]

lemma hCoeff_zero (c : List ℕ) {e : ℕ} (h : 44 < deg c + e) : hCoeff c e = 0 := by
  unfold hCoeff
  apply list_zero
  intro a ha
  apply list_zero
  intro b hb
  by_cases hc : c ∈ mmulSupport a.1 b.1
  · rw [deg_mmul hc] at h
    apply mul_eq_zero_of_left
    rw [atDigit,conv,sum_pairs]
    apply list_zero
    intro x hx
    rw [List.map_map]
    apply list_zero
    intro y hy
    have := (h_valid a ha).2.2 x hx
    have := (h_valid b hb).2.2 y hy
    simp only [Function.comp_def,ite_eq_right (show x.1+y.1 ≠ e by omega)]
  · simp [mix,hc]

theorem lower_outer (s t : FinMask212 44) (hst : Disjoint s t) (F : ℕ → ℕ → ℕ → ℤ)
    (hw : ∀ (p : Fin 44 → ℕ) (e : ℕ), 44 + (∑ i, p i) + e + 1 ≤ 90 →
      wordPrice s t p e = C3.shiftMoment s t p (F e)) :
    lowerCellZ s t = ∑ c ∈ hSupport, ∑ e ∈ Finset.range (45-deg c),
      hCoeff c e * A3.outer s t c (F e) := by
  rw [lower_via_table s t hst]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_subset (Finset.range_mono (show 45-deg c ≤ 45 by omega))
    (f:=fun e => hCoeff c e * shapePrice s t c e) (by
      intro e _ hn
      simp only [Finset.mem_range] at hn
      rw [hCoeff_zero c (by omega),zero_mul])]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.mem_range] at he
  apply congrArg (hCoeff c e * ·)
  apply Finset.sum_congr rfl
  intro p hp
  exact hw p e (by rw [← deg_word (mem_words.mp hp)]; omega)

def hFlat (c : List ℕ) : Series :=
  hdata.flatMap fun a => hdata.flatMap fun b => scaleP (mix a b c).toNat (conv a.2 b.2)

lemma mix_nonneg (a b : Row) (c : List ℕ) : 0 ≤ mix a b c := by
  unfold mix
  split <;> simp

lemma hCoeff_flat (c : List ℕ) (e : ℕ) : hCoeff c e = atDigit e (hFlat c) := by
  simp only [hCoeff,hFlat,atDigit,sum_pairs,scaleP,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro a _
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro b _
  rw [← List.sum_map_mul_right,Int.toNat_of_nonneg (mix_nonneg a b c)]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro x _
  split <;> simp

def shapePacked (c : List ℕ) :=
  (hdata.map (fun a => enc a.2 *
    (hdata.map (fun b => enc b.2 * mix a b c)).sum)).sum

lemma hFlat_enc (c : List ℕ) : enc (hFlat c) = shapePacked c := by
  simp only [hFlat,enc_flat,shapePacked]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro a _
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro b _
  rw [← evalZ_enc,eval_scaleP,eval_conv,evalZ_enc,evalZ_enc,Int.toNat_of_nonneg (mix_nonneg a b c),mul_assoc]

theorem shape_read (c : List ℕ) (e : ℕ) (hm : 2 * massP (hFlat c) < radix) :
    (((shapePacked c + (radix:ℤ)^(e+1)/2)/(radix:ℤ)^(e+1)).bmod radix) = hCoeff c (e+1) := by
  rw [← hFlat_enc,← evalZ_enc,read_signed _ _ hm,hCoeff_flat]



end
end Bgp212.B2
end

section
namespace Bgp212.A3
open C3

/-- Direct natural product avoids evaluation of the Pascal triangle. -/
def transWeight (r i : ℕ) : ℤ := ((r.descFactorial i * 82^(r-i) : ℕ) : ℤ)

lemma transWeight_spec (r i : ℕ) : transWeight r i = stepWeight 82 r i := by
  rw [transWeight, Nat.descFactorial_eq_factorial_mul_choose, stepWeight]
  push_cast
  ring

def baseMass (m : ℕ) (a : List ℕ) : ℕ :=
  if a.length ≤ m then
    m.factorial / ((m-a.length).factorial *
      (a.dedup.map fun j => (a.count j).factorial).prod) *
      (a.map fun j => (j+1).factorial).prod
  else 0

lemma baseMass_spec (m : ℕ) (a : List ℕ) : baseMass m a = nmon a m * B2.shapeFac a := by
  rw [baseMass,nmon,repeats, ← List.toFinset_dedup (l:=a),List.prod_toFinset _ (List.nodup_dedup _)]
  split <;> simp [B2.shapeFac]

def linearStep (left : Bool) (g : State) (a : List ℕ) (u v : ℕ) : ℤ :=
  g a u v + (a.dedup.map fun e =>
    ((List.range (e+2)).map fun i => transWeight (e+1) i *
       (if left then g (a.erase e) (u+i) v else g (a.erase e) u (v+i))).sum).sum

lemma linearStep_spec (left : Bool) (g : State) : linearStep left g = step left g := by
  funext a u v
  rw [linearStep,step,← List.toFinset_dedup (l:=a),List.sum_toFinset _ (List.nodup_dedup _)]
  congr 1
  apply congrArg List.sum
  refine List.map_inj_left.mpr ?_
  intro e _
  rw [← List.sum_toFinset _ (List.nodup_range),List.toFinset_range]
  simp_rw [transWeight_spec]

def layer (left : Bool) : ℕ → State → State
  | 0,g => g
  | r+1,g => linearStep left (layer left r g)

lemma layer_spec (left : Bool) (r : ℕ) (g : State) : layer left r g = repeatStep left r g := by
  induction r with
  | zero => rfl
  | succ r ih => rw [layer,repeatStep,linearStep_spec,ih]

def fastEval (s t m : ℕ) (a : List ℕ) (F : Weight) (u v : ℕ) : ℤ :=
  layer true s (layer false t fun c i j =>
    (baseMass m c : ℤ) * F i (j + (c.map Nat.succ).sum)) a u v

theorem fastEval_spec (s t m : ℕ) (a : List ℕ) (F : Weight) (u v : ℕ) :
    fastEval s t m a F u v = eval s t m a F u v := by
  simp only [fastEval,eval,layer_spec,baseMass_spec]
  rfl

theorem outer_eq_fast {n : ℕ} (s t : FinMask212 n) (a : List ℕ) (F : Weight) (hst : Disjoint s t) :
    outer s t a F = fastEval s.card t.card (n-s.card-t.card) a F 0 0 := by
  rw [fastEval_spec,outer_eq_eval _ _ _ _ hst]


end Bgp212.A3
end

section
noncomputable section
namespace Bgp212.A3

lemma degree_same (a : List ℕ) : deg a = B2.deg a := by
  induction a with
  | nil => rfl
  | cons e a ih =>
    simp only [deg,B2.deg,List.sum_cons,List.map_cons,List.length_cons] at *
    omega

lemma eval_congr (s t m : ℕ) (F G : Weight) (a : List ℕ) (u v : ℕ)
    (h : ∀ i j, i+j ≤ u+v+deg a → F i j = G i j) :
    eval s t m a F u v = eval s t m a G u v := by
  induction s generalizing a u v with
  | zero =>
    induction t generalizing a u v with
    | zero => rw [eval_zero,eval_zero,h _ _ (by omega)]
    | succ t ih =>
      rw [eval_succ_right,eval_succ_right,ih _ _ _ h]
      refine congrArg₂ (·+·) rfl (Finset.sum_congr rfl ?_)
      intro e he
      have hd := deg_erase (List.mem_toFinset.mp he)
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.mem_range] at hi
      exact congrArg (_ * ·) (ih _ _ _ (fun k l hk => h _ _ (by omega)))
  | succ s ih =>
    rw [eval_succ_left,eval_succ_left,ih _ _ _ h]
    refine congrArg₂ (·+·) rfl (Finset.sum_congr rfl ?_)
    intro e he
    have hd := deg_erase (List.mem_toFinset.mp he)
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Finset.mem_range] at hi
    exact congrArg (_ * ·) (ih _ _ _ (fun k l hk => h _ _ (by omega)))


end Bgp212.A3
end
end

section
noncomputable section
namespace Bgp212.C3
open Moments (HZ roomZ)

def lowerKernel (a b e i j : ℕ) : ℤ :=
  let R := 1325 - ((a:ℤ)+b)*82
  let A := HZ a
  let L := HZ (a+1)
  let B := R-82-L
  let f := fun u d C m Z => affineKernel 44 a u R d C m Z e i j
  let full := f .none 80 0 .none 5000
  if a < 8 then
    full - f .left 80 A .none 5000 + ((a:ℤ)+1) *
      (f .left 82 A .all (R-82) - f .left 82 L .left L +
       f .right 82 B .right B - f .none 82 0 .right B)
  else full

lemma shift_linear (s t : FinMask212 44) (p : Fin 44 → ℕ) (a b c d g h : ℕ → ℕ → ℤ) (z : ℤ) :
    shiftMoment s t p (fun i j => a i j - b i j + z*(c i j - d i j + g i j - h i j)) =
    shiftMoment s t p a - shiftMoment s t p b + z * (shiftMoment s t p c -
      shiftMoment s t p d + shiftMoment s t p g - shiftMoment s t p h) := by
  have he (x y : ℤ) : x * (z*y) = z * (x*y) := mul_left_comm _ _ _
  simp only [shiftMoment,he,mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.mul_sum]

theorem wordPrice_eq (s t : FinMask212 44) (p : Fin 44 → ℕ) (e : ℕ) :
    B2.wordPrice s t p e = shiftMoment s t p (lowerKernel s.card t.card e) := by
  have hf (u : Side) (d C : ℤ) (m : Side) (Z : ℤ) :=
    linZ_shift (by decide) s t u d C m Z p e
  have h0 := hf .none 80 0 .none 5000
  have h1 := hf .left 80 (HZ s.card) .none 5000
  have h2 := hf .left 82 (HZ s.card) .all (roomZ s t - 82)
  have h3 := hf .left 82 (HZ (s.card+1)) .left (HZ (s.card+1))
  have h4 := hf .right 82 (boundB s t) .right (boundB s t)
  have h5 := hf .none 82 0 .right (boundB s t)
  simp only [mask] at h0 h1 h2 h3 h4 h5
  by_cases hs : s.card < 8
  · simp only [B2.wordPrice,h0,h1,h2,h3,h4,h5,hs,ite_true]
    rw [← shift_linear]
    apply congrArg (shiftMoment s t p)
    funext i j
    simp only [lowerKernel,hs,ite_true,roomZ,boundB]
  · simp only [B2.wordPrice,h0,hs,ite_false]
    apply congrArg (shiftMoment s t p)
    funext i j
    simp only [lowerKernel,hs,ite_false,roomZ]

theorem shapePrice_eq (s t : FinMask212 44) (hst : Disjoint s t) (c : List ℕ) (e : ℕ) :
    B2.shapePrice s t c e =
      A3.eval s.card t.card (44-s.card-t.card) c (lowerKernel s.card t.card e) 0 0 := by
  rw [← A3.outer_eq_eval s t c _ hst]
  exact Finset.sum_congr rfl fun p _ => wordPrice_eq s t p e

def shiftedRow (a b : ℕ) : ℤ :=
  ∑ c ∈ B2.hSupport, ∑ e ∈ Finset.range (45 - B2.deg c),
    B2.hCoeff c e * A3.eval a b (44-a-b) c (lowerKernel a b e) 0 0

theorem lower_as_fast (s t : FinMask212 44) (hst : Disjoint s t) :
    lowerCellZ s t = shiftedRow s.card t.card := by
  rw [B2.lower_outer s t hst (lowerKernel s.card t.card) (fun p e _ => wordPrice_eq s t p e)]
  simp only [A3.outer_eq_eval _ _ _ _ hst,shiftedRow]

theorem lower_entry (a b : ℕ) (hab : a+b ≤ 44) :
    lowerCellZ (head 44 a) (tail 44 a b) = shiftedRow a b := by
  rw [lower_as_fast _ _ (head_disj ..),head_card (by omega),tail_card hab]

end Bgp212.C3
end
end

section
noncomputable section
namespace Bgp212.C3
open B2 Bgp212Simplex

abbrev PList := List (ℕ × ℕ × ℤ)
abbrev ProfileFn := ℕ → List ℕ → PList
abbrev Table := ℕ → ℕ → B2.Series

def validTable (b : ℕ) (T : Table) : Prop :=
  ∀ e i j : ℕ, e+i+j ≤ 44 →
    ((T i j).map fun y => if e+y.1=44 then y.2 else 0).sum = lowerKernel 1 b e i j
def validProfile (b : ℕ) (W : ProfileFn) : Prop :=
  ∀ (c : List ℕ) (F : ℕ → ℕ → ℤ),
    A3.eval 1 b (43-b) c F 0 0 = ((W b c).map fun z => z.2.2 * F z.1 z.2.1).sum
def validRows (rs : List B2.Row) :=
  ∀ r ∈ rs, ∀ u ∈ r.2, B2.deg r.1 + u.1 ≤ 44

def tabOf (K : ℕ → ℕ → ℕ → ℤ) (i j : ℕ) : Series :=
  (List.range (45-i-j)).map (fun e => (44-e,K e i j))

lemma valid_tabOf {b : ℕ} {K : ℕ → ℕ → ℕ → ℤ}
    (h : ∀ e i j, e+i+j ≤ 44 → K e i j = lowerKernel 1 b e i j) :
    validTable b (tabOf K) := by
  intro e i j he
  simp only [tabOf,List.map_map,Function.comp_def,← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_range.mpr (by omega)),ite_eq_left (by omega),h e i j he]
  intro a ha hn
  rw [Finset.mem_range] at ha
  rw [ite_eq_right (by omega)]

def rowPrice (b : ℕ) (c : List ℕ) (e : ℕ) :=
  A3.eval 1 b (43-b) c (lowerKernel 1 b e) 0 0

def atPower (T : Table) (e i j : ℕ) : ℤ :=
  ((T i j).map fun y => if e+y.1=44 then y.2 else 0).sum

lemma eval_price (b : ℕ) (hb : b ≤ 2) {T : Table} (ht : validTable b T)
    (c : List ℕ) (e : ℕ) (h : B2.deg c + e ≤ 44) :
    A3.eval 1 b (43-b) c (atPower T e) 0 0 = rowPrice b c e := by
  let s := head 44 1
  let t := tail 44 1 b
  have hs : s.card = 1 := head_card (by decide)
  have hy : t.card = b := tail_card (by omega)
  have hd : Disjoint s t := head_disj ..
  have he (F : A3.Weight) :
      A3.eval 1 b (43-b) c F 0 0 = A3.outer s t c F := by
    rw [A3.outer_eq_eval _ _ _ _ hd,hs,hy]
  rw [rowPrice,he,he]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  apply ht
  have hle : (∑ i, k i) ≤ ∑ i, p i :=
    Finset.sum_le_sum fun i _ => by simpa using Fintype.mem_piFinset.mp hk i
  rw [B2.deg_word (MonoSym.mem_words.mp hp)] at h
  rw [add_assoc,Finset.sum_add_sum_compl]
  omega

def scaleSigned (z : ℤ) (v : Series) := v.map (fun x => (x.1,x.2*z))
def transfer (W : ProfileFn) (T : Table) (b : ℕ) (rs : List B2.Row) : Series :=
  rs.flatMap fun r => (W b r.1).flatMap fun p =>
    scaleSigned p.2.2 (conv r.2 (T p.1 p.2.1))

def packTotal (W : ProfileFn) (K : ℕ → ℕ → ℤ) (b : ℕ) (rs : List B2.Row) : ℤ :=
  (rs.map fun r => enc r.2 * ((W b r.1).map fun p => p.2.2 * K p.1 p.2.1).sum).sum
def massTotal (W : ProfileFn) (M : ℕ → ℕ → ℕ) (b : ℕ) (rs : List B2.Row) : ℕ :=
  (rs.map fun r => massP r.2 * ((W b r.1).map fun p => p.2.2.natAbs * M p.1 p.2.1).sum).sum

lemma enc_scaleSigned (z : ℤ) (v : Series) : enc (scaleSigned z v) = z * enc v := by
  simp only [enc,scaleSigned,List.map_map,Function.comp_def,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro u _
  ring

lemma mass_scaleSigned (z : ℤ) (v : Series) :
    massP (scaleSigned z v) = z.natAbs * massP v := by
  simp only [massP,scaleSigned,List.map_map,Function.comp_def,Int.natAbs_mul,
    List.sum_map_mul_left,Nat.mul_comm]

lemma enc_transfer (W : ProfileFn) (T : Table) (b : ℕ) (rs : List B2.Row) :
    enc (transfer W T b rs) = packTotal W (fun i j => enc (T i j)) b rs := by
  rw [transfer,enc_flat,packTotal]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro r _
  rw [enc_flat,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro p _
  rw [enc_scaleSigned,← evalZ_enc, eval_conv, evalZ_enc, evalZ_enc, mul_left_comm]

lemma mass_transfer (W : ProfileFn) (T : Table) (b : ℕ) (rs : List B2.Row) :
    massP (transfer W T b rs) = massTotal W (fun i j => massP (T i j)) b rs := by
  rw [transfer,mass_flat,massTotal]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro r _
  rw [mass_flat,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro p _
  rw [mass_scaleSigned,mass_conv,mul_left_comm]

lemma single_transfer (c : Series) (z : ℤ) (T : Table) (i j : ℕ) :
    atDigit 44 (scaleSigned z (conv c (T i j))) =
      (c.map fun x => x.2 * (z * atPower T x.1 i j)).sum := by
  rw [atDigit,scaleSigned,List.map_map,conv,sum_pairs]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro x _
  rw [atPower,List.map_map,← List.sum_map_mul_left,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro y _
  simp only [Function.comp_def]
  split <;> ring

lemma at_transfer (b : ℕ) (hb : b ≤ 2) {W : ProfileFn} (hw : validProfile b W)
    {T : Table} (ht : validTable b T) (rs : List B2.Row) (hr : validRows rs) :
    atDigit 44 (transfer W T b rs) = rowsZ (rowPrice b) rs := by
  rw [transfer,atDigit,sum_pairs,rowsZ]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro r h
  rw [sum_pairs]
  change ((W b r.1).map fun p => atDigit 44 (scaleSigned p.2.2 (conv r.2 (T p.1 p.2.1)))).sum = _
  simp_rw [single_transfer]
  rw [swap_lists,seriesZ]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro u hu
  rw [← eval_price b hb ht _ _ (hr _ h _ hu),hw,List.sum_map_mul_left]

theorem extracted (b : ℕ) (hb : b ≤ 2) {W : ProfileFn} (hw : validProfile b W)
    {T : Table} (ht : validTable b T) (rs : List B2.Row) (hr : validRows rs)
    (hm : 2 * massTotal W (fun i j => massP (T i j)) b rs < radix) :
    (((packTotal W (fun i j => enc (T i j)) b rs + (radix:ℤ)^44/2) /
      (radix:ℤ)^44).bmod radix) = rowsZ (rowPrice b) rs := by
  rw [← at_transfer b hb hw ht rs hr, ← read_signed 43 _ (by rwa [mass_transfer]),
    evalZ_enc, enc_transfer]

end Bgp212.C3
end
end
