import Mathlib
import Conjectures.Oeis.A085044.Reduction
import Conjectures.Oeis.A085044.Sieve

/- SPDX-License-Identifier: Apache-2.0 -/

/- Main -/

namespace Pipeline
open Finset Concrete Reduction

def Estimates (V : Type) [Fintype V] : Prop :=
  ∀ a b : V → ℕ, (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ i, ¬p ∣ b i+z*a i) →
    (∀ i j : V, i ≠ j → b i*a j ≠ b j*a i) →
    ∀ B : ℕ, Nonempty (Window a b B)

theorem sieve_from_estimates {V : Type} [Fintype V] [Nonempty V]
    (sz : Fintype.card V ≤ (2:ℕ)^2560) (h : Estimates V) : Sieve V := by
  intro a b ha local_hyp diff B
  obtain ⟨P⟩ := h a b ha local_hyp diff B
  have cp (i : V) : (a i).Coprime (b i) := by
    apply Nat.coprime_of_dvd'
    intro p hp hpa hpb
    obtain ⟨z,hz⟩ := local_hyp p hp
    exact False.elim (hz i (dvd_add hpb (dvd_mul_of_dvd_right hpa _)))
  obtain ⟨u,hu,sq,omega_u⟩ := find P cp diff
  refine ⟨u,hu,fun i => ?_⟩
  rw [add_comm,mul_comm u]
  have sqi := Squarefree.squarefree_of_dvd (dvd_prod_of_mem (fun j => a j*u+b j)
    (mem_univ i)) sq
  have hh := Nat.clog_le_of_le_pow sz
  exact ⟨sqi,(omega_u i).1,(omega_u i).2.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hh) 24)⟩

theorem scale (m : ℕ) (h : 5 ≤ m) : 5*m^4 ≤ m^5 := by
  rw [pow_succ' m 4]
  exact Nat.mul_le_mul_right _ h

lemma regroup (b u v w : ℕ) (e : u*v=w) : (b^u)^v=b^w := by
  rw [←pow_mul,e]

theorem size : Fintype.card Node ≤ (2:ℕ)^2560 := by
  rw [shapeV]
  have h := (show 5 ≤ (2:ℕ)^3 by decide).trans (grow 3 512 (by decide))
  exact (scale _ h).trans_eq (regroup 2 512 5 2560 (by decide))

theorem result (estimates : Estimates Node) (data : ∀ n : ℕ, 0 < n → firstStage n)
    (n : ℕ) (hn : 0 < n) (b : ℕ) :
    ∃ k : ℕ, b < k ∧ (Nat.divisors n).card + (Nat.divisors k).card =
      (Nat.divisors (n+k)).card :=
  unbounded (sieve_from_estimates size estimates) n hn (data n hn) b

theorem conditional_target (estimates : Estimates Node) (data : ∀ n : ℕ, 0 < n → firstStage n) :
    ∀ n : ℕ, n ≥ 1 → ∃ k : ℕ, k ≥ 1 ∧ (Nat.divisors n).card + (Nat.divisors k).card =
      (Nat.divisors (n+k)).card := fun n hn => result estimates data n hn 0

end Pipeline

/- RootCount -/

namespace RootCount
open Finset A085044Sieve
noncomputable section
variable {F : ℕ → ℕ}

def compatible (F : ℕ → ℕ) : Prop :=
  ∀ ⦃d x y : ℕ⦄, x ≡ y [MOD d] → F x ≡ F y [MOD d]

theorem linear {V : Type} [Fintype V] (a b : V → ℕ) :
    compatible (Pipeline.combine a b) := by
  intro d x y h
  exact Nat.ModEq.prod fun i _ => (h.mul_left (a i)).add_right (b i)

def roots (F : ℕ → ℕ) (d : ℕ) : Finset ℕ := (range d).filter fun u => d ∣ F u

def joint (F : ℕ → ℕ) (q d c : ℕ) : Finset ℕ :=
  (range (q*d)).filter fun u => u ≡ c [MOD q] ∧ d ∣ F u

theorem get {d x : ℕ} (hF : compatible F) (hd : 0 < d) (h : d ∣ F x) :
    x % d ∈ roots F d :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x hd),
    ((hF (Nat.mod_modEq x d)).dvd_iff dvd_rfl).mpr h⟩

theorem roots_mul (hF : compatible F) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n) :
    (roots F (m*n)).card = (roots F m).card * (roots F n).card := by
  rw [←card_product]
  refine card_bij (fun u _ => (u % m,u % n)) ?_ ?_ ?_
  · intro u hu
    have h := (mem_filter.mp hu).2
    exact mem_product.mpr ⟨get hF hm ((dvd_mul_right _ _).trans h),
      get hF hn ((dvd_mul_left _ _).trans h)⟩
  · intro u hu v hv eq
    have h := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      (show u ≡ v [MOD m] ∧ u ≡ v [MOD n] from Prod.mk.inj eq)
    exact h.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hu).1)
      (mem_range.mp (mem_filter.mp hv).1)
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨lu,du⟩ := mem_filter.mp hu
    obtain ⟨lv,dv⟩ := mem_filter.mp hv
    let t := Nat.chineseRemainder co u v
    have a := t.property.1
    have b := t.property.2
    have h : m*n ∣ F t :=
      co.mul_dvd_of_dvd_of_dvd (((hF a).dvd_iff dvd_rfl).mpr du)
        (((hF b).dvd_iff dvd_rfl).mpr dv)
    refine ⟨t,mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul co u v hm.ne' hn.ne'),h⟩,?_⟩
    exact Prod.ext ((Nat.mod_modEq _ _).trans a |>.eq_of_lt_of_lt
      (Nat.mod_lt _ hm) (mem_range.mp lu)) ((Nat.mod_modEq _ _).trans b |>.eq_of_lt_of_lt
      (Nat.mod_lt _ hn) (mem_range.mp lv))

theorem product (hF : compatible F) (s : Finset ℕ) (pr : ∀ p ∈ s, Nat.Prime p) :
    (roots F (∏ p ∈ s, p)).card = ∏ p ∈ s, (roots F p).card := by
  induction s using Finset.induction_on with
  | empty => simp [roots]
  | @insert a s ha ih =>
    have pa := pr a (mem_insert_self _ _)
    have ps : ∀ p ∈ s, Nat.Prime p := fun p h => pr p (mem_insert_of_mem h)
    have co : a.Coprime (∏ i ∈ s, i) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro i hi
      exact (Nat.coprime_primes pa (ps i hi)).mpr (by rintro rfl;contradiction)
    rw [prod_insert ha,prod_insert ha,roots_mul hF pa.pos (prod_pos (fun i hi => (ps i hi).pos))
      co,ih ps]

def rho (F : ℕ → ℕ) (p : ℕ) : ℝ := ((roots F p).card:ℝ) / p

theorem density (hF : compatible F) {d : ℕ} (hd : Squarefree d) :
    ((roots F d).card:ℝ) = d * (∏ p ∈ d.primeFactors, rho F p) := by
  have h := product hF d.primeFactors fun _ h => (Nat.mem_primeFactors.mp h).1
  rw [Nat.prod_primeFactors_of_squarefree hd] at h
  unfold rho
  have e : (∏ p ∈ d.primeFactors, (p:ℝ)) = d := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hd]
  rw [prod_div_distrib,e,h,Nat.cast_prod]
  field_simp [show (d:ℝ) ≠ 0 by exact_mod_cast hd.ne_zero]

theorem joint_count (hF : compatible F) {q d : ℕ}
    (hq : 0 < q) (hd : 0 < d) (co : q.Coprime d) (c : ℕ) :
    (joint F q d c).card = (roots F d).card := by
  refine card_bij (fun u _ => u % d) (fun _ hu => get hF hd (mem_filter.mp hu).2.2) ?_ ?_
  · intro u hu v hv h
    obtain ⟨lu,cu,_⟩ := mem_filter.mp hu
    obtain ⟨lv,cv,_⟩ := mem_filter.mp hv
    have eq := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨cu.trans cv.symm,h⟩
    exact eq.eq_of_lt_of_lt (mem_range.mp lu) (mem_range.mp lv)
  · intro u hu
    obtain ⟨lu,du⟩ := mem_filter.mp hu
    let t := Nat.chineseRemainder co c u
    refine ⟨t,mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul co c u hq.ne' hd.ne'),
      t.property.1,((hF t.property.2).dvd_iff dvd_rfl).mpr du⟩,?_⟩
    exact Nat.ModEq.eq_of_lt_of_lt ((Nat.mod_modEq _ _).trans t.property.2)
      (Nat.mod_lt _ hd) (mem_range.mp lu)

theorem rotate {q : ℕ} (hq : 0 < q) (a : ℕ) (R : Finset ℕ)
    (hb : ∀ r ∈ R, r < q) :
    ((range q).filter (fun u => (a+u) % q ∈ R)).card = R.card := by
  refine card_bij (fun u _ => (a+u) % q) (fun _ h => (mem_filter.mp h).2) ?_ ?_
  · intro u hu v hv eq
    exact (Nat.ModEq.add_left_cancel' a eq).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hu).1) (mem_range.mp (mem_filter.mp hv).1)
  · intro r hr
    have has : r < q := hb r hr
    let s := r+q-a % q
    have h : a+s ≡ r [MOD q] := by
      have e : a % q+s = r+q := Nat.add_sub_of_le (le_trans
        (Nat.mod_lt a hq).le (Nat.le_add_left _ _))
      apply ((Nat.mod_modEq a q).symm.add_right s).trans
      rw [e]
      simp [Nat.ModEq]
    have g : (a+s % q) % q = r :=
      ((Nat.mod_modEq _ _).trans (((Nat.mod_modEq s q).add_left a).trans h)).eq_of_lt_of_lt
        (Nat.mod_lt _ hq) has
    exact ⟨s % q,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),by rw [g];exact hr⟩,g⟩

def window (X q c : ℕ) := (Ioc X (2*X)).filter fun u => u ≡ c [MOD q]

theorem discrepancy (hF : compatible F) {q d : ℕ} (hq : 0 < q) (hd : Squarefree d)
    (co : q.Coprime d) (c X : ℕ) :
    |(((window X q c).filter fun u => d ∣ F u).card:ℝ) -
      X/(q:ℝ)*(∏ p ∈ d.primeFactors, rho F p)| ≤ d := by
  let R := joint F q d c
  let A := (range (q*d)).filter fun u => (X+1+u) % (q*d) ∈ R
  have dp := Nat.pos_of_ne_zero hd.ne_zero
  have qp := Nat.mul_pos hq dp
  have ac : A.card = (roots F d).card :=
    (rotate qp (X+1) R (fun _ hr => mem_range.mp (mem_filter.mp hr).1)).trans
      (joint_count hF hq dp co c)
  have eq (u : ℕ) : u ∈ A.biUnion (row X (q*d)) ↔
      u < X ∧ X+1+u ≡ c [MOD q] ∧ d ∣ F (X+1+u) := by
    have hs : u ∈ A.biUnion (row X (q*d)) ↔ u < X ∧ u % (q*d) ∈ A := by
      simp only [mem_biUnion,row,mem_filter,mem_range]
      exact ⟨fun ⟨_,h,i,e⟩ => ⟨i,e.symm ▸ h⟩,fun ⟨i,h⟩ => ⟨_,h,i,rfl⟩⟩
    have hm := (Nat.mod_modEq _ (q*d)).trans
      ((Nat.mod_modEq u (q*d)).add_left (X+1))
    have m1 := hm.of_dvd (dvd_mul_right q d)
    have m2 := hm.of_dvd (dvd_mul_left d q)
    rw [hs]
    simp only [A,R,joint,mem_filter,mem_range,Nat.mod_lt _ qp,true_and]
    rw [(hF m2).dvd_iff dvd_rfl]
    exact and_congr_right fun _ => and_congr_left fun _ =>
      ⟨fun h => m1.symm.trans h,fun h => m1.trans h⟩
  have bij : (A.biUnion (row X (q*d))).card =
      ((window X q c).filter fun u => d ∣ F u).card := by
    refine card_bij (fun i _ => X+1+i) ?_ (fun _ _ _ _ e => Nat.add_left_cancel e) ?_
    · intro i hi
      obtain ⟨l,h,g⟩ := (eq i).mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr (by omega),h⟩,g⟩
    · intro u hu
      obtain ⟨hw,hd⟩ := mem_filter.mp hu
      obtain ⟨hl,hq⟩ := mem_filter.mp hw
      have h := mem_Ioc.mp hl
      have id : X+1+(u-(X+1)) = u := by omega
      exact ⟨u-(X+1),(eq _).mpr (by rw [id];exact ⟨by omega,hq,hd⟩),id⟩
  rw [← bij]
  have er := classes_error X (q*d) A (fun _ h => mem_range.mp (mem_filter.mp h).1)
  rw [ac] at er
  have hn : ((roots F d).card:ℝ) ≤ d := by
    exact_mod_cast (card_le_card (filter_subset _ (range d))).trans_eq (card_range d)
  have mon : ((roots F d).card:ℝ)*(X/((q*d:ℕ):ℝ)) =
      X/(q:ℝ)*(∏ p ∈ d.primeFactors, rho F p) := by
    rw [density hF hd,Nat.cast_mul,←div_div,mul_comm (d:ℝ),mul_assoc,
      mul_div_cancel₀ _ (show (d:ℝ) ≠ 0 by exact_mod_cast hd.ne_zero),mul_comm]
  rw [←mon]
  exact er.trans hn

theorem primitive {a b d x y : ℕ} (hab : a.Coprime b)
    (hx : d ∣ a*x+b) (hy : d ∣ a*y+b) : x ≡ y [MOD d] := by
  have hda : d.Coprime a := by
    apply Nat.coprime_of_dvd'
    intro p hp hd ha
    have hb : p ∣ b := (Nat.dvd_add_right (dvd_mul_of_dvd_left ha x)).mp (hd.trans hx)
    exact False.elim ((hp.coprime_iff_not_dvd.mp (hab.of_dvd_left ha)) hb)
  apply Nat.ModEq.cancel_left_of_coprime hda
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl b)
    ((Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm)

theorem restricted {a b q t X d u : ℕ} (hab : a.Coprime b) (co : q.Coprime d)
    (hu : u ∈ window X q t) (hd : d ∣ a*u+b) :
    ((window X q t).filter fun v => d ∣ a*v+b) = window X (q*d) u := by
  have h := (mem_filter.mp hu).2
  ext v
  simp only [window,mem_filter,←Nat.modEq_and_modEq_iff_modEq_mul co]
  constructor
  · rintro ⟨⟨hv,hq⟩,hf⟩
    exact ⟨hv,hq.trans h.symm,primitive hab hf hd⟩
  · rintro ⟨hv,hq,hf⟩
    exact ⟨⟨hv,hq.trans h⟩,(((hf.mul_left a).add_right b).dvd_iff dvd_rfl).mpr hd⟩

open A085044.Sieve

theorem estimates (hF : compatible F) {q X t N z D : ℕ}
    {s : Finset ℕ} {bins : ℕ → Finset ℕ}
    (hq : 0 < q) (small : ∀ p ∈ q.primeFactors, p ≤ z)
    (cop : ∀ p ∈ s.biUnion bins, q.Coprime p)
    (cap : ∀ p ∈ s.biUnion bins, p ≤ z) :
    Pipeline.estimate s bins (window X q t) F N (rho F) (X/(q:ℝ)) ∧
    ∀ a b : ℕ, a.Coprime b → ∀ d ∈ candidates z D,
      (∃ u ∈ window X q t, d ∣ a*u+b) →
      Pipeline.estimate s bins ((window X q t).filter fun u => d ∣ a*u+b)
        F N (rho F) (X / (q:ℝ) / d) := by
  have hq' {r : ℕ} (sq : Squarefree r) (sub : r.primeFactors ⊆ s.biUnion bins) :
      q.Coprime r := by
    rw [← Nat.prod_primeFactors_of_squarefree sq]
    exact Nat.coprime_prod_right_iff.mpr (fun p hp => cop p (sub hp))
  constructor
  · intro r sq _ sub
    exact discrepancy hF hq sq (hq' sq sub) t X
  intro a b hab d hd hw
  obtain ⟨u,hu,du⟩ := hw
  have pd : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have cq : q.Coprime d := by
    apply Nat.coprime_of_dvd'
    intro p hp pq pp
    exact False.elim (not_lt.mpr (small p (Nat.mem_primeFactors.mpr ⟨hp,pq,hq.ne'⟩))
      ((mem_filter.mp hd).2 p (Nat.mem_primeFactors.mpr ⟨hp,pp,pd.ne'⟩)))
  rw [restricted hab cq hu du,div_div,←Nat.cast_mul]
  intro r sq _ sub
  have cr : d.Coprime r := by
    apply Nat.coprime_of_dvd'
    intro p hp pp pr
    exact False.elim (not_lt.mpr (cap p (sub (Nat.mem_primeFactors.mpr ⟨hp,pr,sq.ne_zero⟩)))
      ((mem_filter.mp hd).2 p (Nat.mem_primeFactors.mpr ⟨hp,pp,pd.ne'⟩)))
  exact discrepancy hF (Nat.mul_pos hq pd) sq ((hq' sq sub).mul_left cr) u X

end
end RootCount

/- Bounds -/

/- Two scales suffice for the three error estimates of Pipeline.Window.
   Take z = 2^(2^m), B = z^(512h), X = B^8, D = B^5, N = 2B.
   The single numerical condition below is independent of the coefficients
   except for the product q of the primes removed before sifting. -/
namespace XmasBounds
open Finset A085044Sieve

theorem bins_lower (s : Finset ℕ) (bins : ℕ → Finset ℕ) (x : ℕ → ℝ) (h : ℝ)
    (hx : ∀ j ∈ s, ∀ p ∈ bins j, 0 ≤ x p ∧ x p ≤ 1/2)
    (hm : ∀ j ∈ s, (∑ p ∈ bins j, x p) ≤ 6*h) :
    1 ≤ survival s bins x * Real.exp (12*h*s.card) := by
  have each (j : ℕ) (hj : j ∈ s) :
      1 ≤ (∏ p ∈ bins j, (1 - x p)) * Real.exp (12*h) := by
    refine (survival_lower (bins j) x (hx j hj)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p hp => ?_)
    · exact Real.exp_le_exp.mpr (by linarith only [hm j hj])
    · linarith only [(hx j hj p hp).2]
  have t := one_le_prod₀ (s := s)
    (f := fun j => (∏ p ∈ bins j, (1-x p)) * Real.exp (12*h)) each
  rw [prod_mul_distrib, prod_const, ← Real.exp_nat_mul, mul_comm (s.card : ℝ)] at t
  exact t

theorem together {h q z B m V : ℝ}
    (hh : 1 ≤ h) (hq : 0 < q) (hz : 1 ≤ z) (hb : z ≤ B)
    (hm : 0 ≤ m) (hv : 1 ≤ V * Real.exp (12*h*m))
    (enough : 32*(m+1)*h*q*Real.exp (12*h*m) ≤ z) :
    0 < B^8/q*V ∧
    (1+2*m)*(2*B)^2 ≤ (B^8/q*V)/4 ∧
    6*h*(B^8/z+B^5) ≤ B^8/q*V ∧
    B^5*(2*B)^2 ≤ B^8/q*V*h := by
  have he := Real.exp_pos (12*h*m)
  have hp : 0 < h := by linarith
  have zp : 0 < z := by linarith
  have bp : 0 < B := by linarith
  have b1 := hz.trans hb
  have vp : 0 < V := pos_of_mul_pos_left (zero_lt_one.trans_le hv) he.le
  have key : 32*(m+1)*h*q ≤ z*V := by
    calc
      _ ≤ 32*(m+1)*h*q*(V*Real.exp (12*h*m)) :=
        le_mul_of_one_le_right (by positivity) hv
      _ = 32*(m+1)*h*q*Real.exp (12*h*m)*V := by ring
      _ ≤ z*V := mul_le_mul_of_nonneg_right enough vp.le
  let W := B^8/z
  have wp : 0 < W := by unfold W; positivity
  have seven : B^7 ≤ W := by
    apply (le_div_iff₀ zp).mpr
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ B^7)).trans_eq (by ring)
  have five : B^5 ≤ W := (pow_le_pow_right₀ b1 (by decide : 5 ≤ 7)).trans seven
  have two : B^2 ≤ W := (pow_le_pow_right₀ b1 (by decide : 2 ≤ 7)).trans seven
  have scale : 32*(m+1)*h*W ≤ B^8/q*V := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hq).mpr
    calc
      _ = 32*(m+1)*h*q*W := by ring
      _ ≤ z*V*W := mul_le_mul_of_nonneg_right key wp.le
      _ = B^8*V := by unfold W; field_simp
  have core : 32*(m+1) ≤ 32*(m+1)*h := le_mul_of_one_le_right (by positivity) hh
  have mult : 0 < B^8/q*V := by positivity
  refine ⟨mult,?_,?_,?_⟩
  · apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    refine le_trans ?_ scale
    calc
      _ = 16*(1+2*m)*B^2 := by ring
      _ ≤ 32*(m+1)*h*W :=
        mul_le_mul (by linarith only [core]) two (by positivity) (by positivity)
  · refine le_trans ?_ scale
    calc
      _ ≤ 6*h*(W+W) := mul_le_mul_of_nonneg_left (add_le_add le_rfl five) (by positivity)
      _ = 12*h*W := by ring
      _ ≤ 32*(m+1)*h*W := by
        apply mul_le_mul_of_nonneg_right _ wp.le
        apply mul_le_mul_of_nonneg_right _ hp.le
        linarith only [hm]
  · refine le_trans ?_ (le_mul_of_one_le_right mult.le hh)
    refine le_trans ?_ scale
    calc
      _ = 4*B^7 := by ring
      _ ≤ 32*(m+1)*h*W :=
        mul_le_mul (by linarith only [hm,core]) seven (by positivity) (by positivity)

theorem square_exp {m : ℕ} (hm : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n]
    nlinarith

theorem enough_for_all (h q : ℝ) (hh : 1 ≤ h) (hq : 0 < q)
    (m : ℕ) (hm : 4 ≤ m) (cut : 2*(32*h*q+1+12*h) ≤ m) :
    32*((m:ℝ)+1)*h*q*Real.exp (12*h*m) ≤ (2:ℝ)^(2^m : ℕ) := by
  have he : 32*h*q ≤ Real.exp (32*h*q) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have p : 0 < h := by linarith only [hh]
  have sq : (m:ℝ)^2 ≤ ↑(2^m : ℕ) := by exact_mod_cast square_exp hm
  calc
    _ = (32*h*q)*((m:ℝ)+1)*Real.exp (12*h*m) := by ring
    _ ≤ Real.exp (32*h*q)*Real.exp m*Real.exp (12*h*m) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul he (Real.add_one_le_exp _) (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ = Real.exp (32*h*q+m+12*h*m) := by rw [Real.exp_add,Real.exp_add]
    _ ≤ Real.exp (↑(2^m : ℕ)*(1/2)) := by
      apply Real.exp_le_exp.mpr
      have t := mul_le_mul_of_nonneg_right cut (Nat.cast_nonneg m)
      have c := le_mul_of_one_le_right (show 0 ≤ 32*h*q by positivity) m1
      linarith only [sq,t,c]
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two _

def top (m : ℕ) : ℕ := 2^(2^m : ℕ)
def base (m h : ℕ) := top m ^ (512*h)

theorem window_errors (s : Finset ℕ) (bins : ℕ → Finset ℕ) (x : ℕ → ℝ)
    (h q : ℕ) (hh : 1 ≤ h) (hq : 0 < q) (hm : 4 ≤ s.card)
    (cut : 2*(32*h*q+1+12*h) ≤ s.card)
    (hx : ∀ j ∈ s, ∀ p ∈ bins j, 0 ≤ x p ∧ x p ≤ 1/2)
    (mass_cap : ∀ j ∈ s, (∑ p ∈ bins j, x p) ≤ 6*h) :
    let B := base s.card h
    let X := B^8
    let D := B^5
    let N := 2*B
    let z := top s.card
    let A := (X : ℝ) / q
    0 < A * survival s bins x ∧
    (1+2*(s.card:ℝ))*(N:ℝ)^2 ≤ (A*survival s bins x)/4 ∧
    6 * (h : ℝ) * ((X : ℝ) / z + D) ≤ A * survival s bins x ∧
    (D : ℝ) * (N:ℝ)^2 ≤ A * survival s bins x * h := by
  have r : (1:ℝ) ≤ h := by exact_mod_cast hh
  have p : (0:ℝ) < q := by exact_mod_cast hq
  have big := enough_for_all h q r p s.card hm (by exact_mod_cast cut)
  have z1 : 1 ≤ top s.card := by unfold top; exact one_le_pow₀ (by decide)
  have bz : top s.card ≤ base s.card h := by
    exact le_self_pow₀ z1 (by omega : 512*h ≠ 0)
  have t := together (z := (top s.card : ℝ)) (B := (base s.card h : ℝ))
    r p (by exact_mod_cast z1) (by exact_mod_cast bz)
    (Nat.cast_nonneg s.card) (bins_lower s bins x h hx mass_cap)
    (by simpa only [top, Nat.cast_pow, Nat.cast_ofNat] using big)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using t

end XmasBounds

/- Blocks -/

/- Integer endpoints eliminate rounding in the successive square roots.
   The classes for primes up to 2h have been fixed separately. -/
namespace XmasBounds
open Finset A085044.Sieve

theorem top_ge (k : ℕ) : 2 ≤ top k := by
  unfold top
  exact le_self_pow₀ (by decide) (by positivity)

theorem top_step (k : ℕ) : top (k+1) = (top k)^2 := by
  unfold top
  rw [pow_succ, pow_mul]

theorem mono : Monotone top := by
  intro i j h
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

def band (m h j : ℕ) :=
  (Ioc (top (m-(j+1))) (top (m-j))).filter fun p => Nat.Prime p ∧ 2*h < p

theorem band_disjoint (m h : ℕ) :
    Set.PairwiseDisjoint (↑(range m)) (band m h) := by
  intro i _ j _ ne
  have lt : ∀ k l : ℕ, k < l → Disjoint (band m h k) (band m h l) := by
    intro k l hkl
    refine disjoint_left.mpr fun p hp hp' => ?_
    have a := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have b := (mem_Ioc.mp (mem_filter.mp hp').1).2
    exact (not_lt_of_ge (b.trans (mono (by omega)))) a
  exact (lt_or_gt_of_ne ne).elim (lt i j) (fun he => (lt j i he).symm)

theorem band_cover {m h p : ℕ} (hp : Nat.Prime p) (h0 : 2*h < p)
    (h1 : 1 ≤ h) (h2 : p ≤ top m) : p ∈ (range m).biUnion (band m h) := by
  induction m with
  | zero =>
    have : top 0 = 2 := by decide
    omega
  | succ m ih =>
    by_cases t : p ≤ top m
    · obtain ⟨j,hj,hit⟩ := mem_biUnion.mp (ih t)
      refine mem_biUnion.mpr ⟨j+1,mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hj)),?_⟩
      simpa only [band, Nat.add_sub_add_right] using hit
    · exact mem_biUnion.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨by simpa using lt_of_not_ge t,h2⟩,hp,h0⟩⟩

theorem band_estimates (m h : ℕ) (x : ℕ → ℝ)
    (hcap : ∀ p : ℕ, p.Prime → 2*h < p → 0 ≤ x p ∧ x p ≤ (h:ℝ)/p) :
    (∀ j ∈ range m, ∀ p ∈ band m h j, 0 ≤ x p ∧ x p ≤ 1/2) ∧
    (∀ j ∈ range m, (∑ p ∈ band m h j, x p) ≤ 6*h) := by
  constructor
  · intro j _ p hmem
    obtain ⟨_,hp,hh⟩ := mem_filter.mp hmem
    obtain ⟨nonneg,ub⟩ := hcap p hp hh
    refine ⟨nonneg,ub.trans ?_⟩
    apply (div_le_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr
    linarith only [show (2:ℝ)*h < p by exact_mod_cast hh]
  · intro j hj
    have jm := mem_range.mp hj
    let a := top (m-(j+1))
    let b := top (m-j)
    have bound : b ≤ (a+1)^2 := by
      unfold a b
      rw [show m-j = m-(j+1)+1 by omega,top_step]
      exact Nat.pow_le_pow_left (by omega) _
    have ab : a ≤ b := mono (by omega)
    have t := block_reciprocal ab (top_ge _) bound
    calc
      _ ≤ ∑ p ∈ band m h j, (h:ℝ)*(1/(p:ℝ)) := by
        refine sum_le_sum fun p hr => ?_
        obtain ⟨_,hp,hh⟩ := mem_filter.mp hr
        simpa only [mul_one_div] using (hcap p hp hh).2
      _ ≤ ∑ p ∈ Ioc a b with p.Prime, (h:ℝ)*(1/(p:ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
        · intro p _ _
          positivity
      _ ≤ _ := by rw [← mul_sum, mul_comm (6:ℝ)]; exact mul_le_mul_of_nonneg_left t (by positivity)

theorem numerical_errors (m h q : ℕ) (hh : 1 ≤ h) (hq : 0 < q)
    (hm : 4 ≤ m) (cut : 2*(32*h*q+1+12*h) ≤ m)
    (x : ℕ → ℝ)
    (hcap : ∀ p : ℕ, p.Prime → 2*h < p → 0 ≤ x p ∧ x p ≤ (h:ℝ)/p) :
    let B := base m h
    let X := B^8
    let D := B^5
    let N := 2*B
    let z := top m
    let A := (X : ℝ) / q
    let V := A085044Sieve.survival (range m) (band m h) x
    0 < A*V ∧
    (1+2*(m:ℝ))*(N:ℝ)^2 ≤ (A*V)/4 ∧
    6 * (h : ℝ) * ((X : ℝ) / z + D) ≤ A*V ∧
    (D : ℝ) * (N:ℝ)^2 ≤ A*V*h := by
  obtain ⟨b,c⟩ := band_estimates m h x hcap
  simpa only [card_range] using
    window_errors (range m) (band m h) x h q hh hq (by simpa using hm) (by simpa using cut) b c

end XmasBounds

/- Geometry -/

namespace XmasBounds
open Finset

theorem m_le_top (m : ℕ) : m ≤ top m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [top_step]
    nlinarith [top_ge m]

theorem le_base (m h : ℕ) (hh : 1 ≤ h) : top m ≤ base m h :=
  le_self_pow₀ (le_trans (by decide) (top_ge m)) (by omega : 512*h ≠ 0)

theorem exact_power (m h : ℕ) : base m h ^ 8 = top m ^ (4096*h) := by
  unfold base
  rw [← pow_mul, show 512*h*8 = 4096*h by omega]

theorem exact_log (m h : ℕ) (hh : 1 ≤ h) :
    Real.log ((base m h : ℝ)^8) / (4096*(h:ℝ)) = Real.log (top m) := by
  rw [← Nat.cast_pow, exact_power, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  field_simp

theorem scale_bin {m j : ℕ} (hj : j ≤ m) :
    Real.exp ((1/2:ℝ)^j*Real.log (top m)) = (top (m-j) : ℝ) := by
  have e : top m = top (m-j) ^ (2^j : ℕ) := by
    unfold top
    rw [← pow_mul,← pow_add,Nat.sub_add_cancel hj]
  have pos : (0:ℝ) < top (m-j) := by exact_mod_cast (show 0 < top (m-j) by have := top_ge (m-j); omega)
  rw [e, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow,
     ← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul,Real.exp_log pos]

theorem upper_endpoint (m h : ℕ) (hh : 1 ≤ h) :
    ∀ j ∈ range m, ∀ p ∈ band m h j, (p:ℝ) ≤
      Real.exp (((1:ℝ)/2)^j * (Real.log (((base m h ^ 8 : ℕ) : ℝ))/(4096*h))) := by
  intro j hj p hp
  rw [Nat.cast_pow,exact_log m h hh,scale_bin (mem_range.mp hj).le]
  exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2

theorem exp_bound (B : ℕ) (hb : 1 ≤ B) :
    Real.exp (Real.log ((B^8 : ℕ) : ℝ) / 8) < ((2*B:ℕ):ℝ) := by
  have pos : 0 < (B:ℝ) := by exact_mod_cast hb
  rw [Nat.cast_pow,Real.log_pow,show (↑(8:ℕ)*Real.log B:ℝ)/8 = Real.log B by push_cast; ring,
    Real.exp_log pos]
  push_cast
  linarith

theorem linear_size {B a b u : ℕ} (hb : 2 ≤ B) (ha : 0 < a) (big : 2*a+b ≤ B)
    (hu : u ∈ Ioc (B^8) (2*B^8)) :
    1 < a*u+b ∧ Nat.sqrt (a*u+b) ≤ B^5 := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hu
  have h1 : 1 ≤ B := by omega
  have b8 : 1 ≤ B^8 := one_le_pow₀ h1
  constructor
  · exact (lt_of_le_of_lt b8 lo).trans_le ((le_mul_of_one_le_left (by omega) ha).trans (Nat.le_add_right _ _))
  · have h : a*u+b ≤ (B^5)^2 := by
      calc
        _ ≤ a*(2*B^8)+b*B^8 := Nat.add_le_add (Nat.mul_le_mul_left a hi)
          (le_mul_of_one_le_right (Nat.zero_le _) b8)
        _ = (2*a+b)*B^8 := by ring
        _ ≤ B*B^8 := Nat.mul_le_mul_right _ big
        _ = B^9 := by ring
        _ ≤ B^10 := Nat.pow_le_pow_right h1 (by decide)
        _ = (B^5)^2 := by ring
    exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (lt_of_le_of_lt h (by rw [sq,sq]; exact Nat.mul_self_lt_mul_self_iff.mpr (Nat.lt_succ_self _))))

end XmasBounds

/- Density -/

namespace XmasBounds
open Finset RootCount Pipeline
variable {V : Type} [Fintype V]

theorem density_cap (a b : V → ℕ) (cp : ∀ i, (a i).Coprime (b i))
    (p : ℕ) (hp : Nat.Prime p) :
    0 ≤ rho (combine a b) p ∧ rho (combine a b) p ≤ (Fintype.card V : ℝ)/p := by
  let r := fun i => (range p).filter fun u => p ∣ a i*u+b i
  have incl : roots (combine a b) p ⊆ univ.biUnion r := by
    intro u hu
    have ⟨hx,hd⟩ := mem_filter.mp hu
    obtain ⟨i,hi,hiu⟩ := (hp.prime.dvd_finsetProd_iff (fun i => a i*u+b i)).mp hd
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hiu⟩⟩
  have one : ∀ i ∈ (univ : Finset V), (r i).card ≤ 1 := by
    intro i _
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨iu,du⟩ := mem_filter.mp hu
    obtain ⟨iv,dv⟩ := mem_filter.mp hv
    have eq : u % p = v % p := primitive (cp i) du dv
    rwa [Nat.mod_eq_of_lt (mem_range.mp iu),Nat.mod_eq_of_lt (mem_range.mp iv)] at eq
  have t : (roots (combine a b) p).card ≤ Fintype.card V := by
    simpa only [card_univ,mul_one] using
      (card_le_card incl).trans (card_biUnion_le_card_mul univ r 1 one)
  unfold rho
  exact ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast t) (by positivity)⟩

end XmasBounds

/- Small -/

namespace XmasBounds
open Finset RootCount Pipeline
variable {V : Type} [Fintype V]

theorem start (a b : V → ℕ) (h : ℕ)
    (loc : ∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ i, ¬ p ∣ b i+z*a i) :
    ∃ q t : ℕ, 0 < q ∧ (∀ p ∈ q.primeFactors, p ≤ 2*h) ∧
      ∀ u : ℕ, u ≡ t [MOD q] → ∀ p : ℕ, p.Prime → p ≤ 2*h → ¬ p ∣ combine a b u := by
  let P := (range (2*h+1)).filter Nat.Prime
  have pr (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp hp).2
  have small (p : ℕ) (hp : p ∈ P) : p ≤ 2*h :=
    Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
  have ex : ∀ p : ℕ, ∃ z : ℕ, p ∈ P → ∀ i, ¬p ∣ b i+z*a i := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨z,hz⟩ := loc p (pr p hp)
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun hp' => False.elim (hp hp')⟩
  choose z hz using ex
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset z (fun p => p) P
    (fun p hp => (pr p hp).ne_zero)
    (fun p hp r hr hn => (Nat.coprime_primes (pr p hp) (pr r hr)).mpr hn)
  refine ⟨∏ p ∈ P, p,t,prod_pos (fun p hp => (pr p hp).pos),?_,?_⟩
  · intro p hp
    have hy := Nat.mem_primeFactors.mp hp
    obtain ⟨r,hr,d⟩ := (hy.1.prime.dvd_finsetProd_iff (fun r => r)).mp hy.2.1
    exact (Nat.le_of_dvd (pr r hr).pos d).trans (small r hr)
  · intro u hu p hp sm dv
    have mem : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le sm),hp⟩
    have ue : u ≡ z p [MOD p] :=
      (hu.of_dvd (dvd_prod_of_mem (fun r => r) mem)).trans (ht p mem)
    obtain ⟨i,_,di⟩ := (hp.prime.dvd_finsetProd_iff (fun i => a i*u+b i)).mp dv
    apply hz p mem i
    rw [add_comm,mul_comm]
    exact (((ue.mul_left (a i)).add_right (b i)).dvd_iff dvd_rfl).mp di

omit [Fintype V] in
theorem primitive_inputs (a b : V → ℕ)
    (loc : ∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ i, ¬ p ∣ b i+z*a i) :
    ∀ i, (a i).Coprime (b i) := by
  intro i
  apply Nat.coprime_of_dvd'
  intro p hp hpa hpb
  obtain ⟨z,hz⟩ := loc p hp
  exact False.elim (hz i (dvd_add hpb (dvd_mul_of_dvd_right hpa _)))

end XmasBounds

/- AllEstimates -/

namespace XmasBounds
open Finset RootCount Pipeline
variable {V : Type} [Fintype V] [Nonempty V]

set_option maxHeartbeats 1500000 in
theorem estimates_all : Pipeline.Estimates V := by
  intro a b ha loc _diff B
  let h := Fintype.card V
  have hh : 1 ≤ h := Fintype.card_pos
  have cp := primitive_inputs a b loc
  obtain ⟨q,t,hq,small,free⟩ := start a b h loc
  let size := fun i => 2*a i + b i
  let det := fun p : V × V => ((a p.1 : ℤ)*b p.2-(a p.2 : ℤ)*b p.1).natAbs
  let m := B + 4 + 2*(32*h*q+1+12*h) + univ.sup size + univ.sup det
  let z := top m
  let L := base m h
  let X := L^8
  let D := L^5
  let N := 2*L
  have hm : 4 ≤ m := by unfold m; omega
  have cut : 2*(32*h*q+1+12*h) ≤ m := by unfold m; omega
  have zm : m ≤ z := m_le_top m
  have hz : 2 ≤ z := top_ge m
  have zL : z ≤ L := le_base m h hh
  have hL : 2 ≤ L := hz.trans zL
  have LL : 1 ≤ L := by omega
  have hD : L ≤ D := le_self_pow₀ LL (by decide : 5 ≠ 0)
  have DX : D ≤ X := Nat.pow_le_pow_right LL (by decide)
  have hX := hL.trans (hD.trans DX)
  have inZ : ∀ p ∈ q.primeFactors, p ≤ z := by
    intro p hp
    exact (small p hp).trans (by omega)
  have cpq : ∀ p ∈ (range m).biUnion (band m h), q.Coprime p := by
    intro p hp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    obtain ⟨_,pr,lt⟩ := mem_filter.mp hj
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    intro dv
    exact (not_le_of_gt lt) (small p (Nat.mem_primeFactors.mpr ⟨pr,dv,hq.ne'⟩))
  have cap : ∀ p ∈ (range m).biUnion (band m h), p ≤ z := by
    intro p hp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    exact (mem_Ioc.mp (mem_filter.mp hj).1).2.trans (mono (Nat.sub_le _ _))
  have den : ∀ p : ℕ, p.Prime → 2*h < p →
      0 ≤ rho (combine a b) p ∧ rho (combine a b) p ≤ (h:ℝ)/p :=
    fun p pr _ => density_cap a b cp p pr
  obtain ⟨hx,hMass⟩ := band_estimates m h _ den
  obtain ⟨pos,tiny,loss,err⟩ := numerical_errors m h q hh hq hm cut _ den
  obtain ⟨main,rest⟩ := RootCount.estimates (X := X) (t := t) (N := N) (D := D)
    (RootCount.linear a b) hq inZ cpq cap
  have sizes (i : V) : 2*a i+b i ≤ L := by
    have le : size i ≤ univ.sup size := le_sup (f := size) (mem_univ _)
    exact le.trans (le_trans (by unfold m; omega : univ.sup size ≤ m) (zm.trans zL))
  have sub : window X q t ⊆ Ioc X (2*X) := filter_subset _ _
  have good (i : V) (u : ℕ) (hu : u ∈ window X q t) :=
    linear_size hL (ha i) (sizes i) (sub hu)
  refine ⟨{
    X := X
    z := z
    D := D
    N := N
    T := Real.log X
    A := (X : ℝ)/q
    s := range m
    bins := band m h
    x := rho (combine a b)
    w := window X q t
    hb := le_trans (by unfold m; omega : B ≤ m) (zm.trans (zL.trans (hD.trans DX)))
    hint := sub
    hz := by omega
    hzD := zL.trans hD
    hDX := DX
    hd := band_disjoint m h
    hp := fun _ _ _ hp => (mem_filter.mp hp).2.1
    cover := ?_
    hT := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
    hN := exp_bound L LL
    hy := upper_endpoint m h hh
    hA := by positivity
    hx := hx
    hm := hMass
    hdets := ?_
    hl := fun i u hu => (good i u hu).1
    hs := fun i u hu => (good i u hu).2
    positive := pos
    small := by rw [card_range]; exact tiny
    loss := loss
    hX := hX
    hcut := ?_
    error := err
    full := main
    shifted := fun i => rest (a i) (b i) (cp i)
  }⟩
  · intro p pr le
    by_cases sp : p ≤ 2*h
    · exact Or.inr fun u hu => free u (mem_filter.mp hu).2 p pr sp
    · exact Or.inl (band_cover pr (by omega) hh le)
  · intro i j _
    have l : det (i,j) ≤ univ.sup det := le_sup (f := det) (mem_univ _)
    exact l.trans (le_trans (by unfold m; omega : univ.sup det ≤ m) zm)
  · unfold X L
    rw [exact_power]
    exact Nat.pow_le_pow_left (Nat.le_succ _) _

theorem remaining (data : ∀ n : ℕ, 0 < n → Reduction.firstStage n) :
    ∀ n : ℕ, n ≥ 1 → ∃ k : ℕ, k ≥ 1 ∧ (Nat.divisors n).card + (Nat.divisors k).card =
      (Nat.divisors (n+k)).card := Pipeline.conditional_target estimates_all data

end XmasBounds
